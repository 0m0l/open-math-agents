import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.R1.H2.R1.H2`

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

def rootR117 : Nat := 0x2000000000000000000000000200400000000000000000000000000
def rootB117 : Nat := 0x41ff100000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val ∈ ([104, 122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 119
(br 120
(br 98
(br 86
(br 130
(k 8 11 0x22e92d841e5f21ecc324d5341043b2cc7116b799891aa54e2bc369922ca744990ea961d64579135b889adcd34982465b45ade661fe1ee8eaf28e2845b99adca38b729a4e4a2bcb78b84fcd32ca4d4e4850b0f723292ff123ac9211b6721ec87a4adc328772c8591b672272599fa4d86910c9908f93269a3245793af99e889a086d9c88b8f44b897258cb5187b21cee499b41de422473da5a743c9236595e49c56927d)
(br 138
(k 8 12 0x31caf25a9ba1c4994248bfc6591f48d5e8b891a4aaf32cfa20cb723c8b97a7f619172669ba46c385923043a84af61c2eb27921691a2e266a3a2eff25b0bb887fa4c0a33cbfd0ecba0a24618ff3d8bd498c328d2f1334beb30b16653bfd0ea922e1664d4392355840a3e872ad2618e8b10ec350861aa41f52e795e89718c25cf2bd116449592dcff3ca1d962267120415e56247498b9471ff4d45d23929254dc8bc7d23a09e55ef9)
(k 8 11 0x4ae0689c8cff1392a54f0b2928fc5c3e8c952ac24cc528faff0ee48d470ba4d3430d5e65879818914ccc32922bc9354a9e161e41d586a9325fe4edf33d0ff4b8795b92341c2b287aec2d160eec941c326430b6191b16e31e47137d82d8ef4b28c30cf24394610e51a2617490ab8f889a46173910e898afa294ac98bcb4518a3818ab898b716f031862a4c96589369c1e5e4851325a28d4257d2c559471f8b91f1925494620461aa5493ccf483cbc534f22455227593217f8106afa58af285460f243acc3e94aa38fc5c59946275562dd422dcab498b72969cc5d2357c4df325)))
(br 131
(br 100
(k 7 12 0x934b4cb16655929579f4658908de9d5bccc59832d033d92639a756e2529d558245a6ff0fb290a559887358f62755649d1d5f2515e12da3b4d5625a85252af59c5c08196a1e90add3a29a9ea4282a4c875482a70f94a5b3d1530504ea1cfa244ee3584749c855ec3)
(k 8 12 0x732ac0a13fca5564a54ed312122690a1445ac652af145243554c5fa485259eaa48b94e498ff638ff2531757845ac41dc7549aa4af658a529c949593cabc4868a98ab29e9213fc97a5282a4c94a0b592caa5872b17a24a9357881a2c935b8a92bcbd69821d7aa107996a9490a564a521a3abca961834d26a70aac8652274f2b7398c313a51cdab744892adca90a9928af61bfc0fab1499250df335b8b72bd872965a4432caf29d26504a3c95565b854a4d861256587d4955e53a4c51e4a53aac379539289353adc5e95e4ac49d4cf24f6422a69382b0e530f))
(br 149
(k 8 14 0x4545e92658c1482c5c455f68b90314cd354882ccd170a18abed6222afb2063e62a4960aa949b3c21e4ce0a678d74150f4992e6f11543d054990567a2d521bc8f19e43a2d62cb14a20a7fcccfb0a124c24cfacb82a2d62414829ff33494fb54b1c0ce48c550f4388acbd21528819968b07ea9b4745a2e56c93829dc97a2e2f60a24e1e8754b0c87a8e51e4648c89a1e51e0a933fe823fc196871067b24e0b47928d320c8fa72638b82ae939ec3c142cb7cc5447c5c4dd270561abc828f912669c159e43c549230561855c96d330e2e414c37f90509d7c8abca61e1269182b0cff398cf105102fd69987179c9212c4246930516230e1e2f54982d0c50905a48b18fa3c1faaf898af15e4593b49829ee46a7)
(br 68
(br 158
(k 8 12 0x931153f5a697091206d767849c3c67926d76590f61aa425d2643893126876999e24c49a2c49bedae61a8c4892e12264bf516122fb30c32a2d46043658de9101b9eca37d916d710f3b88b34882c3d96c94eadc30e5282a163fd0b30c85a8e874184ba4cc30c35053b989253ee521651a4c53ab78783ea5d92b31f2828d391a164150ba3881a2685d1d0625cc312949606b787887d0489b4c0ee7d1a64a7d9869d64913113458fb4112d89a368abedaeab)
(br 126
(k 7 10 0x4a51526294c6c9ca8f1309135e2a2c63624e27410b16589cac59e4551b15f45c4d6f331399186bd2652fb028e8f1f94a8244c34d5659c7e72226b71a68293989aac25d92b316e14b2da384b68eab122b7295ae9ca8e9317)
(k 8 13 0x9aa8ca591f97849a2cd389ca443d5220d4644d0f55c9435d561170f35d264bd971528255e52928d234cb11a6a32dd23050d75894a324d75590b244619570f22ed75188ab1cb318ea5115588d78989782aac4a49119e8e42d131a7059c8c32ae1e32c9325cab6ba8eba7d1ae5986735d8e196b32ada6041d76265760aab60840d828319c8f8b389a0685a0b3916e1b49ba4a5961c3c45cfb8ab5d468d0d7a48c935d0f9893110e488f9415af498a84194b649aeab0c34c61e2adaea39a8a510341482d1d6e910619565bd2e530f07755887b2caea67035bb264a9d0794155652929519319c9173edae6488312ec90bcadb29a388ba1689ade7245cfb6ba8c28d0645cfb6b869c1592ab368a510314682d2482a07475ba448b9497db5c415035590b415135bb253b2d)))
(br 158
(br 59
(k 7 11 0x931f6b748c5bb5c5b95e53952ff15e55925152c390c0c549920b264add222aca3274a916e28e7b2dd5e919285795291619494e54f050a311b9babd2254882a52915381e54626f2957a4494a42a961c2c152935194e21d5e0fb413ecc12a45793ac955891123411224a53b25049a74a394bec94a9d6f0f)
(br 50
(k 7 12 0x1e44bac441464c3d26918c97f887a36858795b90e914590f216878b791a4586af0c3878f9608879f451d0f35cb794bed6230c6196e591ae4396e8b48a8c60882ce52958857c14505057ed2482ce45b8932be1e22687a169345ca5224e494c3d7aa712624cc3878c32bc8f64881b3c459f6936b8931868319629c8b679869119657986c911349b5dfa20c29d2661c3d7aa9)
(br 41
(k 8 13 0x16e57c4c2a5870b08751956227475796e4150b5385bc4c5796f0516e5e94f0b33ce49c92e48d0b3fd4e186a919ea32ac47dfe89abc85849abe26204a98fa9e8e830ff658a96184bc8d05292ff5789320a7fabd4e2bcbd0bd91c544997a57c4c29d265ec2d6e9109765986589050854392eff42d6620a8721697558a5a4b133fd5e13b0b09d4995f135bb249782aca93cbec48d5e29d0247d52f98a824d6f2f48c2ad0a2a52624cb723eab1567d57be6260b14995f1348e0ad715229d22282ab2de7612685acc4b9ae53aae3e24454d4748c944889da4d233ed04a714e1813c922592a68ec3578a3a4c2a68ec32dd9615e5596e792a494bec518a3ca50ec30c354a9d7b0f)
(k 8 13 0x4a926af0852c4d632d2aa32527ca9c40982305561f4c35789734d6224d1f24625e16af5385b95e5994e9510b53ac4cf3918642c69996b1186af11b7d986b729e5220ad332cb7186af0af85a9e722bc37986bd54a443c9522ccab1f2af3e8ab2de4a4ec32d1b49accab0711269594addf617ab7182ab07d246527c952935385ea8c24cb7aba74518cb5794e29e729115732ce228d4ea961c3c2a4de16ea3126a91133d8a348a55f6182a32ba49abc24679949f2ab3e91b44c91c7caf0974092254a4d4ed7091658cb30d5212643d1b65a756e12aa90fa9d558971f661aa56627448cff44d0fa09f44a48f8589d0e29187b0d5ec9))))
(br 59
(br 176
(k 7 10 0x30c91a5e7dc7c7c8f227592494a730d2227269122538794fe4b4791c1428f23489053f5ae3fcfd54851d1c51a46d77c8ab14b31a8c48d1e7230c90a0aaf11eab13ab764c5c828c9246424151f27e9c95248c854e4143c95264864cb52321618831929cb0e2f0b)
(k 8 13 0x10b43c51c5c2ae1f352469c8ad8d74e696a37da06061af54339326162b62634da5a8e1f290a9ae8b2cc48188385d269b210c3909214a497b5e3648d21055947638fce62efd13750e421922dd23499184fd39a4c8ca1c3d4e43e824dc54cbc488a964c8c17aa19c9930b619394c491a73498bc14818a730e1603cb0e530b43c30e52142c32ae731709cbe62e87c96962ad1b16f0f29247c1f4bb4b9494747c619565bd2e73175182de2efd1fb4314e8b861c2e8755021491a3b0e0645dfe30d1785d2428ef98b8c951dff25908a724e85b0d4122e284a961cdc648ff42e42919398bd249c90f948c91565b89151d2c2756e5b47d5589d53964c7a3c960b73))
(br 50
(k 8 13 0x9343a94a37ccd52d22e81a0a456264150344d2244e1e14221cb724d2224d52596b8a520a89abca964ca44a61e21e3e30e1647e2e2dd2342d1789ce446e6a47e723f4b73fc4e54f0b45e429690b10b538d32cca38bc7c28e935388b5bc4c43c42887a5c5d4607949c3d6289bee53552168b894a42fd4b46194e8ba0e8e1a440905589f67232c9314624d627d20a858b78b9f661cb42de0a2bc8badcf230cb724e9ba4d46fd4895d5348b98630d4a45d5e5bbf5934920a85a2e2c47ca9445e4245e2aa9419392a49ca342bcb728cd22bcb73c9172de732d15230cb791a2e29cb782bf5220969e5f62a5f31524e91c147e95223ea37cc5dae2bd4d41452bf59361)
(k 7 11 0x7f9e4a92928f84399f1f54be47d8591e5fe910792a5f65245594f1f1418faa5f2d7090a5ab32bd921233925a2c495146919cc7dfa146d72448fa4aa93248f90a58923397d855cec18146d1e4aaf272bd15e48d564e5464e5671f7cc5c48525489923264e244c329c2549d2468f2591848abc9697b3113a2bcbd48d262f050bd3c96245ca71633930d062f45ea5ab716ec3488c311796add930b))))))))
(br 86
(br 133
(br 97
(k 8 13 0x20a5194d3cc54669471d0a3448f23348ba3a89326ba3697b2d22a29d1590905334a38e89d18e8996d0c3e53910f119682e99a51cde3a24457a9e43552461e463c143a9124ec5c8ba8e5a8881fe0b330918294b3c9472d8a8ab1dc1fcf255a8e43492429999222cbd3c87932499a4690aa489087888ee3255e5e91e863e43b95ec915e438ee5e9e4fa11689116c93e43a90e81478c92245e9e51d13a49c856607d244ee19d4e4154d47c8c498ea5597b1d0931dca73a94729c914389155c84b33d22a9782968f579d452c5947a74f226e97c5457a9d0e4dc3b94d4640c930ee43a859b19)
(k 8 14 0x23e9345c549f25264626672a70899d516418993d926c910e2ad9212f392242c52ebd4c8ab15c8299a9321d6a284af10258af62eb32065097a25cbd14ce62449749840d36592aa40e86472068f0b2598f92a44a99ac94e85912a66b24ea255133351211d030eb1158d7516157131124e9cc5eace2e0b254a722ae47112f420a912c91e935381cc8f4088f5493b2ad052ccf444e2a4543bc8e0b491454399b195aadc8a9622ad12222b1aa9151d48912388ac6924549da6f1d0cd44cb48e87f9d4b190d55194c896a5c8f121a197a7b1423e8ea9b10e8b9988ad24a2a92895a8a4a332328622cab89a3f394cd4ec7))
(br 138
(br 140
(k 6 8 0x1274dd86931862de665388749d4caca9a4999624df32f23e6589994f494f5f3230939ba464dca713751a4e9a5365eff)
(br 164
(k 8 13 0x61c9c4988761cac908bd58c5c30e5a898b718f47998a3a4c53926c39583f94ebd30c28666b78b8b5163331867f11e5e95ea791c144896e087659e64a24c58b1c9ba46cb45810e3fcded627c3f93a873cb2c44962c73e8c75381fd521fd1228523050ca50a8c9b96656c534e92717b473f9e586ff07f57843b0d2630c4596a61a4c65913414fa7f5087f1865518e1fe9198d967d2951245c4998e65a2c49ad4a730c2de2e91c142749329d86a317a5bc4d221f4b70b7299233fcfecb1461f53a23cb328f433fb0cf2f9)
(br 158
(k 7 11 0x32c2187f2bcb2c318621df6bd08765888b0cb208761c456940a24829861fe59b0d5e8f823ce659926b730e221fc930fbac9d46196e2dc9359c15963ec2228744cea38a9d7aa909d29e225788f44cfb498579f4a75e88b10e9107d4f8fb7f9e4931f63e9775851689658891667daa46593a2bc9bb2cfe79044a1c7f29e861e5f647a4586f9)
(k 8 13 0x30c5e8fefb11107921dfe82de4b228c49c14da8923e5099644d265ea2e918a194f2317b4725689a4e0a1e49bc14b1485fe991462f62645e8a24d138e8af16e618fe7924e24c7f9ba8c49a3f210c33f9272f7faa44cc45c9952d768ea18619e457a968217a579967f2562be2693a6be413e3fd0ecb22e11743d76234b44c8891124ccbb4cbd121e51318e1e5972f25e51ccb7fc85320a3484877fa2e21e234511e89a455216650d1d4312d2bcff4b0ab50857a453a5391349adc4be5a52d2344d5ec7087979214bd261d4991537f8a1244793ee8e873fb2df325))))
(br 143
(k 8 13 0x12d29264a750e4958f031327d84c957039293d3ee332318e4f539127458c8578cd4f6769309d6595e9f2ae1e2729ed7ca3a7c2f499a3a4c2c58eab81c7415e4e98f2589824d9b3d8cbe4588cb34d122ac4990ecb1a6498ab4eb264a27e8daac55a7421d96935a8bd5385aa1c9713e4ed2e58d1b2750ecb0ea5e92625e5e27c979db4c514b1439394fd56c77dc444e9412f68a2c672968c918da61663353b2d7cc5c485922c423a7958af4318fe4f92e46d194b4b14383fa1c9749b35661eccd092a1c6698d063c8b396a24418f6b163824e77251463e526fb264938fb33a7c15e4a4cabc66962c709d4c844cf5195a806f634493a839289ca8b11465f6876587925cc70570fa674fb2c92a32cd09f929324f549485924648bd259a9d12e418974d8834f87d3ec993dac43e9f6225196697a2c4cd4ca4da6ff)
(br 153
(k 8 14 0x81a7c9302cc1526d30484b3054991741d0520a875084753e3f91c8ea0a1d99c8781b0c4f60a7d8326272d05b48e9325474899372123b19818c91528f226d711d648b6590f989a3a8cbed2625e89c94a5831a465e7da272d0f948c85050f61cc932c9371d50adc66a3a2332313e5bc7606838c91e4a4a8455642a49f48e83eda64aa49660acb1f27f85930cd382913247055ea9c4f6060d35ebfc6388b0890b65945cf56f038e82ca868b226932845e923a4b1c475234593d5253acb064a7ca73e853a4cb2d3829170cb8ebec8ec0e32b1)
(k 8 12 0x4cc0c8bd248b9ff554449094e44e82514918b899326aa48490a9d17a4c144447db2d034586714e7d9b50640d131139cbecf614e4cd0cfb0d39cc4cfe1f70313ebd3c84f8d322c879fd969919649b26ab1d066d24f2648933fc83a22d32ba48c59d1e0649adc8da1e90abacb458cb1ae659395bc0cbd1129c89d64c4421d9628c43a2c9749c65f611b146c37f8c37c8c334e0a930549030f21e82c8d86af1430e64fd270f16a4593b130e63ed271b12216d3a244554590539c8d6e0b254c1487a568761c44579f248ca2c142c9f71d54af54f3d)))))
(br 80
(br 140
(br 103
(k 8 13 0x30c9da7e7d274cd162609865d32c4e99ab5276aaa7cb38b5306965887fa16a33051a216a312f2c6167da68c12dc8ba5e85b0e5a48d172c441bfc519862c5070b66ce409d478a733d2d2f3358231c8b3044a53f46aa44394e9d2067fb3586222aca752f1fecd5a8cd4547dd35632b2965352d97962668274a35b96329818a310651b05f2d719a13f41ad48b34c41a749ba8c859f64dd3f7fb34b20699d68aa35484b91729d464eadc4cd3f4eac52b1d)
(k 8 14 0x2ad1721ea5a4ab730cb11662971148d865b8fb589ac658cd5998e25efb5b89ba8c8ea572f33586930ab19ac324cb7aba923f6960c38bcac6199b0fa2959254b13367ea70cd6196e2d422f2b43b0c499360f7138eadd3a16f2948c1826196f497ec5c66c754e20ecd16e4a596fd09d5b9964edf6276071d58ccc21d0f6190f5b887adc2b28795a1ec37c92b35e467f849d352b35e5f1519a0cb7eac66614b7ec8c63bfd4e13ec1276b327613a8758b2c559fec77d89d0d7274b19da4631e5efd3347f93e0ce4bb2c7fa5ec749c756a2aa12aa7a2a5ac10b169858bf4ff59b362f1f14e4fc47d2c54cbd862268d14e618752c4fb4d12f61cb431d62cd9c9151f49d0a72d56e4c53f1473761d3453853d3586cd878518e64e6271713f4ea9c4dd4689ad45393389845ad53358b1cc30676385961b363b0b))
(br 146
(br 103
(k 8 12 0x9d1f294b049c9f2b50d6378f6a925a668b54c83fe2a8d475525946ba57157c866b4c8b1aec12de526520616e9d8889693b110b794c0e5e2cac331c9d9090316aff6685aa0c276476520616f5d2764729829dc187474ae2240d114748ba074b518f94442dca98ec0e5e30c20d0230cc12cbfc8ec0d9a0b78e8634887f41a74c128e58e96670593e6c327286a489319ac1a3a2e0a8903ec450560882b5ca32456e9b)
(k 8 14 0x474ff08366c1c60c145a9032570519a97a0b07618485fe7ca0a9b09518d0548c1d6e9d02bb3f45c15862268291a91236a35b9072ba8ec1445c4d8e21eb3668579830f10e55883aad8e5bc4c63883b1cfa30cb78ec14918c3878c383b354e2cc599561366f48daec11123360ec329646d0f52df63794e43d1220682b5d36236912270f83add3b292528e99a19ab32d5260a72ad3ac111349b1cee4bc7f94b8b9ae9d4d8ff11143b2c51d0e4ed17a5a263fd1766acc4bd0e558cd7fb1d131f1f252497be49a3fca4be4ba3fc83abc4a4f9a3b1c245f254adc4490797a42c34688941caf2d441e42a5b0c979fe949f2c73e83d92643b2c979214be564be0ec31224d90f83add3b15))
(br 152
(br 68
(k 7 12 0x12942c8fa168a88ab1cb77e8b530c67a52b78ecbc9492985a1e0f967c5d0b968ff1870b4a62a253157e8c32de3aa310b4a58228e9321c8ea8eab23b0b6388ec548eca48ec2d6f131664753221687b0c51d0e4750f61926b3948b340b3432c66a3acf5a90b598fd4744ea3aa723a4e8cf28f0b96c5c60ccd6e23a94aa496be43349d95d258705)
(br 131
(k 7 10 0x12145cbcacb051966196e48517414d2415529d09930d7a7fa2e0c730cd34925a5ea644eaa60b1525a31ccd2f4c325a4e92161a0eaa4852d4542d4863992d48adc2665ac3a3c2c2757a66861a4e560e6a717b15a38a730e1f29)
(k 8 13 0x42c475321ae8eb3d53150fb5e96a3fd17538d32ad3a3e430e42ff0c391a2f05678832d444d3a2f49d5396ab711d308eac727e9692d308eac3858a3becfd42d0f18705949dc34c94a2ac75e8cb5a90f20a97c558632c7c92943b0d3a3ecff17a2f62e2449d2524eaa5861f29d4556b056787b19a671053362ea38cf4e91b44d17949174162b490c3949f28b841926cf126c382d5c9092966c7d4f2b0b5979fe44d053ee5235c45d1d414b27cadc919fe8bc7c7da2e23afb5bca53a0935acbd173fc94ade2a24d1d0b549b1c274755aade1620ac120a454a34c9f641469cbc418dea38baf435d3a489467dadd9e9b)))
(br 164
(br 138
(k 8 12 0x45d233e50524220ec3136b782ccc5b90761cb416e61bf4619f4489a63e8ff45c7983af6662ccb72f483b0e5a9f094d34fa31cb7252a71fdfa3ecc396822cc794d7430cb748a752d16efd4488b9872920a5b98669ccc8b9872d83d1c9194748d8e4cc99a748b9f72d5b867cdd170fb67c8c2de2e91ccd36d70b12d59648d8e51cb51f63eb4c49b1ca75e882ad43e93ab11f2949623c9451a47d82af59e33c889293e507aca1c28f117ec846394e41d3a33ca7919370f6478cf5f31d2656c6988c15872b)
(br 148
(k 7 12 0x42d86770cf2756e3e9169b22e2758653c1c8b93345d3631ccb29c4be1612e66c345e0e831863f54e45ca6bec7ea0b853b853c144458e5bbf5120a7258ef4d1868bcb60f4707dac50e49845ac59657845a4d8e19b1748d4e16303091b35625ec159e33d051261cd4f0714b1717a4e84398e9329dfb1161cac8b89333df62c4a733c58a4e564cc7ec5c5899efb4d91345cfb41421d8245d66236a75bbf512d7)
(k 8 11 0x66c8d174cc998589f499b3516112335628b8bb3c2c7233e97b0b22e45e3efd10553a1667826e6653adc33e56c34e882b3433d3382cac416663362e9b027d9b05998cd8bc1d632121613e898f895b3e0a1f6752c57a06795b3d3a16663bec2449d4393e4bd26b50ee44a56a77ec443ec8941d6e24697bec599562cd13178f90520b3325682b0cfb0b74d8913a8694e8ff28ec309131946b744c5d9e0b344848adcb337c5c67a2c3a93a0ee51c81294cf1744b0e172d)))
(br 148
(k 8 11 0x4999e99126a719e5bc5cc31264589cc4d4e304bd2de2e42d8677097a4ccf17a63c2d3218e5bc2d139985bc2e2e9b17a57917588bd3354e32c69af422e0ac749824d4e99c15036790513a09d49d5c4595f478ec0c274cd49c3c4ec45872b0b730e42548c730c61a4e5a22e5393329d22b7093a67595482c8df5924642c34e9330874eb0c7d1962c62e0d331cf2936194f451968b88761a457a2cc34e668bac463a9c53b0d9b07)
(k 8 11 0x69da55995c7432d32958cd83c843fc5896f1709d5bc4d364145ec74908c38ea748ba0a7fac65616e538cb58c860f3322e3fd17908ff45e5a3fcb12a45a93a87d663a0876587c99d8e9327e9c8ff95a9c9cc5e231f0b79689cc5d2104dac5331d7f92f1867fc842d63e2d42a68ec395c7606133acc743b93695c860a16a619dd1f14e5aa2e11f4b2f24ed1d872b88b3c908911d65a8e857a64a7096a73135bc5c97a3ab506196a428e9213ab0cee4844ccb4998b59bc7431cfa45e5a2c59a5ece5361332d1226383acb454a7586132c366c860f0b))))))
(br 74
(br 158
(br 83
(k 7 12 0x2a48b247110f645a1442b4c4f90e49b342adf282a5287929859298d894b3435e7e8daa5260759196c489ae43c87d1d3f12323458d7474918daa448cb69d88adc67a5282a1648d0b8f887578fd10e2cc6b8eb235b93e5b88b047da0a46c970cebcabc0b29357ac4c19c849abcc194891c45f2bd)
(br 125
(k 7 10 0x5588327cc97facc21c9db35661e57a0978b5168daa56e9317a558a3bfc7ca7d6651c49c3cbd01e98d032ba448c93b2f63b335ba743fd1e8d93b444c16b8bd698445928ca7443b4d9625c913043262224652476329d13943cc93489b8e9228b5bac45e9292531b4744b91b22d0e4ec444bc65620c6475271b23b191261c49d91c444e4d724622126790e2b1a2c9d8ec0d6ecf)
(k 8 12 0x2acb710f5b90f64a4c3492657887aa44ea44918d213b233b926c919a499114a4d2895bc2c48d114e43b9969135d6ecf19e5b86933c34ade220d2cf2de062dd262dd5e28e64907111ff1b1130f65ac410eff59845adc1971f54b241e5fe43d6ecd4986baac4393eaf09f7facca19ae1beae55c8da074335ccb48add3a40c889fe1524ec74d781add9f251ae19e839e4f95e88f9825eb4c5e89b3f63e22c8381b3c82b2d620b6499969d09d4998433c33d053da765a2757a19e4ec746ba6e06659bc2453a1ac48cd2539d8439ac4391cd74989123c9ca3a9b35e06474c935c9165a2d6f33)))
(br 140
(k 8 15 0xab27e87adc8b91d7dac410f5bb364a2c4b77da4c3361e2bd3f8ea9c29d8210e4fa759623ab16384ea7c4e94e2c49d818b129c9d7dc756f3309f449fe5384f94b55e72898b88ba7c4edfe09daaa8a9f4e62eb31faaf1fe4e8ff669faa76084ebecaf0fd999f6b16587fa9c58a46558b17fbed8f1f045e8a96b0422e891d56e45d66cd9c8af2dc45d66cd87855c45ac666c71579487b55cea5392d4ec9d8b39cd5e2eb78ec2c4189f9a71d54885a24929538b93b7d8859f72d24cb3c0c4eb2e671d5b8a3088a8ca79c8a7959349c9061a6a74f9dd820fa9d11132eaa22cd39cbf434e3e65888a068b858fb23e81997334ec7562cf)
(br 146
(k 8 13 0xa7041596891fe81a0a9b03764c1d3ab7182578c922647454d760ac719223687aa6ba4163ab70b787b352635cb32bcab0f21e486378cd19691a586706f3b996912063b996c94486bcfc649af4b4d88d90332e675583add3b291fe558cb31c94b35663fd5e3fc34c9b3eb04cd5382ad927727e2acd7326969b4e87fb0453956c722e21ca5a3a7689917a593b3fc4e5f71766acd131f20682911474d35484d8f93b9969112240d9a4ea246b89495637a2e3a4eaa56e272ff44494a5644c0c7ca068891140e5e82903669dd82cf)
(k 8 12 0xf68532d12224f920ac94d8973260eb71055b8b749869264f92dd7aa71175e96655883ccd171124dbed6e2dcbd539332571b1475b97b131662256f0f1fa5ec1d272904c9fe8ba8d822757a31c3ed124eb25561fe891473fd12fb15744c5d6645cbd31cc153c7c2ad1f0ce60af54e45d2d0898b88ea254f1f0c74c94e93132bd59864a2c99a2f3b22e53af4448896483a9929b22666274898bcb56f0b0fd1a71d5488ba8c8511f539dd8248d1d06ba249b7ec6c9993396c2c9d82994631a265b175b89b4a469136f908ba6d464f88595a657acf))))
(br 68
(br 158
(br 89
(k 8 16 0x929e42ea2d6e61aa4b53345b9414386f21d4ec119a5b96a0931f6853c93b458792ac6f9fadd531d12630cfe42cab24cde1bc93538cd3050e2750b0d242a9c935b8c329c1cc6f5493b445034eade3a59037929a3a758629c53a756e4983354eb730c29d825ac2e7224c4eb0c5393ab78e99c41d566190b3fd2e30c49c1451d82ab5390b3fc2d6770f0675a9825188d54d1d0e8308da4ed33e8a76687d3342ad0593b0d3a18653c45829f12949956334a93068210a8891187a36b7538ab5ab5c3351d18223693a7d0a7d16e7fa2c6099a42bed6212e9307d3ee769f1824b96aab10e4ecb54bbfe3e30c8291b4bad616c9)
(br 107
(k 8 11 0x47c7da742371140df61467d13e24d5251bed9610f416ba911564fa159202c9e4df03232fb66ac45199233c7dac4a7668214e649a9c3ca36fb23ab19154766e8b5490f40ca7207330a6198795192f1648122cce32c6efb4eadc818cf5491107b7d9169d2a56e22cfb4f846d9e8b22294bed46106439232dc454ec1206828cb4ed0e28c8d8cb45c54a727682a756e48d054ec4fe468dc447ec7d5632c8dbf5034141471f1471b7ec459eb5)
(br 101
(k 8 13 0x9f4a44649f3cb3c9d19243c1bd163ca1e8e9d422e0a9f24552244619f69f10599b253ab70a3458c616e8b8290e19c49a5c64902878f891206889fa4760a970cea36786320440a0c43a4443b253ab511d16e2ddfa9111d81a1ecda08a319a518fd4450569a7cfa091155fa50cba27d9a6b0c99b89f2069143cc95ba3c488ce20f794f9927d45818cce872dc48a1e2dd163fd0f33a3d6a15c24e362a4f20a637a4434b2516b71225187d4fa1df6b1)
(k 8 14 0x9f10a4990747d56c91564fb041ff1f12e1a68788bed62cf0751022151145b249f3587ca444091145b249f478932066f1920cd0a48e22274aec2e068b11d81ad4b20c9a4a148da469799f1111d99c0c4899233a4df6b70ab0fd88a7d82474fd0cd28e3eff23b0b12648e93050834386751c44858fd3fd0b8f8750ce2d85b45c8c8da8c831234ad1b3a8ced388ac47ea0a8587d97952647471f619cfb392db2b88b059e146157137c88f3ee92850671ce46474549d44ea44b19668621e8ed0c8ec4c39c8d1e51d2304f3a9220a29d33a8df7112162aca3c3c1661f5798854cfd1e43d332a71b7da4d6e4fcc10692c93e88a7427e9585b87a7622871824ea8c4f90b3bb3586a7))))
(br 146
(k 8 19 0x28e49adc4f90ecb11d7fa2281b3c8b89d5a91113eff60c7c81a1e26ca71a6a93062231c9f8ceb514ec13e847ccf33a7e7cad447e7ea922265b4c8fb051a14ac7244c1968c321eb71925bb2d3a09f598c131d571f166193495ba74f247ccb04fb2e8e1831f8bbec67a3e13eb3a3c448fc0c8f98247d294ec3d474b19e2d4cf6391524ccf5b8cf31c4399e33d1621ccf4ead419f63475520f29127cc94eadd972f0a760849a9cab63897ccd15222469118e93aa75b849ca4a5c7c3053e558aea1cab888c749d1d67130b56588eb2d6e5388eacc60a9c659660ee912bb1d5ba765223ab7196a93048892623a9d65ad59f05082b244fb2d6e4154e09d65adc49a9c658b78190f49ace520ff65ad49d8673262e20c9da7cc97face3e22e47dfe82a9d9ecd)
(br 140
(br 142
(k 7 9 0xb74ccc30b566935588b530c618b16796f339f91328ccd266b125e66a7eb59cd5c65a5a948b5272a709645c969bc4ca4cceb3858934bc4d92e4f96e53b36675318e2a467ad5462d59a45c65a2cb516e65a2e47d4e4d1f56345)
(k 8 14 0xb51f45396642d6a5899c51a2626c85a3ea329d8229d634516660cb447ccf5a8d31a7330a769b3d62fd0b394f353f6665145894e59cd4918d32ce2efd16a53966ff8f845d4e59cd616cd03fd1143ad58e2c59e1fa66ad466ac59644c7eac47f9f2949297e89ca36abc7e6acd53cac619961974b8a8c3182898cb305468da2885be429d868fa173566c3c609863f52d5b866adcb165866b04cb0fb9d8fd1f27ea72cd8bace3e1fa8194588b047eac59e4bcc32462de9697962cb8aa7c519622d4c14692f19ea34e91f1f681ccd9a182cf09d5bcce5a14ec11f2b70b5979498bc7c8ba2216e5ad965ecf0cda9a96294cda4ca5fa48c24697b2d2d5bd2e2ad7))
(k 8 14 0x4548fa5b0b1156191535c8ab2ccf5a90b3f43ed9f1d12665c556f2f23a87832dfb1b25b1767822d2d2756e8516e5aa4c619fecb8a8ff1267fad487b063e16a6093b4947d1d16661cb616a316a29cd76089b24ca921649a9c85a8e24e3a475924b5aeab638ab3e464927291454b63f172728e92d64c2d6623a2cc55a75fa8511a7ea3a649154750b5aa4c45e6622ec985cb56f130b71826196ea723acf16e5aa4eae244c91155abf43ba769209cc5e16b39d86badcb396899a7454d472662ab322a9989d61aa451c4996e8b2762a4759eb565c143b8cb35d0b20acf5a8cf2d467bec9325245d9ed7252cb5b9174a47ca6a33d2945c6196f05a4a148da2687a169312660c7d4e24c49a768bc7c1bd0a49c2d66cd))))
(br 140
(br 62
(k 8 11 0xd730ccf166093479e49f29d869d18e26acd272af61893275669914e21ca30abc467a40d46d767ad42cc3d90e59946d74e883091c0d46d76790b445291239494d85c4c949454d63ea3129429358fb3494a469a8ab0b2878891148df247caf19f1140cf54ec122e69887182699464ec5c6989d8bc459e21e4d5070b48c3fd0642d26c711d4e54613f45a0ca388b3c33e224ce2e91b4d4e43c8b9747f8ff45e3e0cda5956a745e173922e9f59917051b3d6a2aeb5cd6670322a9989f2ae768889b27ccf8194649bedaeb1)
(br 56
(k 8 12 0x59986474d731c7db2c65b0d5230ccd11d59b2d329315e5b866c7d0b0c32de7b1d12685a3e8ac3c8fa7d663ecb515e5bb0c5bccccd6589292f52df6b70b38b96b1f16a26ccb5bccc5356f156ba740a5aaa0c9f6096e08b27d86a92562763ab56588eaa44cdf64ce069d1fa81b047e90e66ad5aecf11f13b114f8b716e9d19eb58e94d1237eaa457a649d9092323a4453ab705ba174d13f3d4295ec122e85a22b58988d22e88a52fd1823fd115acf50e4d49ebe50b5242948760c7d9aa7)
(k 8 13 0x9eacd6a30d0b27b3b196751f635d6e61ca55222a6bb1cc316acb21694a2ab34ca4c4ac9f608a9132b5658266794fd1ea909b548835290351b04548fd4c93d12f4194b51bf502b56bb3c5791d091ade9a8b90e67bf56a1fa66a9494a7a0877ccf59a856088aa534d22a67a6694bf49fc746b93e35d1da6849adc8e946c33a887b0c879aeb79491d35d9f3d54867a16c7146c31fac127e9cabd32a72165390b5aa2e33df632cd729c659036bad46796e53887658972dd66204a9175aefb9e93320c2bcb55ba6c1d4b72d9394cd3f2be16a709b24c67a3d6a7da66cb05bcedf68bace3a11759c2c2147936c745250a5aa667dcf59ab1)))
(br 146
(br 56
(k 7 13 0xc7559133255e5ba4c5ba745b91140d055ab3c05d54b1caf2dd261056bb04b5099ca6aa8e933455aeb74e8a930433522b767a6c4f4c71fecd2265293241d054f553290d754c552635c6ba6c94c1d3ab30ff16f11549f21feafa68a967a5247c87abc54c4454cf50e22ef9264a927642156c711f8b8af0f9aec7e46c11264a622b78989d06d54a4c4e861a75531115230d2394abe0a13a692659aa7)
(k 8 16 0x26427ac955894a2a992268286bcf63ec95783ca9457a65662cc4558e65a449799a9eb256a93091a52c957849a3e082d75693dc8c9f57b24b5146c16b843b24889fe1e47fb249b8f90521cc394abd9643c67156d726c94c1d669d1560a34e90548a72d75a91135d82cf15e4e8829f2cf5a8f9226829f2b523e4a526cd4888999a28c91c4ccd34a7488cf49ece42474934ca42ae264467af9608a333491a2aaf0cd3b8cd4dc7d32a7))
(k 7 10 0x192ab126b51a645c9f67af44c91533d46454519f2cf1929d5ab2c0b59eb24994983599b074eacc10f94b366a4f5f2414a33347cad5264a49d22ab5252c1a489c92b26df2b512b43e52c18f8b525c46e7a4da8c5192966a6487b057aa7))))))))
(br 124
(br 98
(br 96
(k 8 12 0x2ad0a8f9174155e831f682b5c2732345c851571f418a72151f051c5dfaa16b8571eea70f28f073aea1c5993951886ce5571f1564a5394869a86a1448539a69fa86a86e66507b918a7698d3518a3146d329b054367248c8fa470d051ce4d252c5d0621afb1235195f056b8af34c9c91f7baac82adc51a6aa08ab2de730d879dc5995621eb32ac5196655c7cd235d05156518a369c5c5bc3cee1173790e5bacc21da6a727255cb787aad0a35c83085a2e874191b051578bc3c11b171f67287aad5f3d07b5099e2768720acf6988520a89853a670539a856e414a11168d20a9184b8ba0d5f2b)
(br 144
(br 86
(k 6 12 0x82902105920a3438f6af32cc72acc350d644c84995e9d648af32cf27d0a5aab2511525d5e65cf4f2a5)
(k 8 13 0xd734c9d99657c142760a12ecb17246abe2ec923ea1885192549b6c20ab324fa851726d19361a68b914e286662e465a962f617e99435c5b9a6c992887ae47d0b0abd4a43d7221c538de971a693549b48791a82898c3c3db5d4224aaf0c6b70f6d364a76ba186c91478bb4c49c551f64a1929d98c14214fa34ca798c3e9a1970527245d922e6ab3720b3122e30d931f7e9dc92a0a19e24d96192871dccb61aa4186a14eadc2a49d8293b24da6a71474996e7f8cb61abe9a082a4d52cb14a3eabc6493350adc2de0a24da6a70af32e0ac37ecac32d5e29cb72bc6196e9d8783dabc52b2da61a643e3e771568521e930f6af21ecb54845d4142aac558af46c3c24c8d5790f65b4d722cc42aac2755659c7c599865596e931174b8975291754b2c45d1a30d3a0852ca74fa1174b9e4a92c2615284b926855cabd933d))
(br 126
(k 8 12 0x57a0c4191722f416baac25f1328240c5d062248b95e53a06722bc4c902a795b4c8b8274af9ea7317408449531744c5395e54cae821bc44af465c8e63050a32bc82a9ee648d1f45c63a25063dcd323e8ba266711f7ba0a30caf3dcd38b9dc639a65596e899c899a5f151131325228e8228caf9cc5dae12e5796e61c8c498af29e2e61b4c2a5961ed5e1856e14f2361c1656a10ab2c2a914747c8fa56f78b8af89a8672c9)
(br 138
(k 8 12 0x7daa432da6a516e6595e2bc8bb2da72b1523eca53cab41e6461e5f682b5c8f95e1e40ceb33cc7df62bda62be0a811121948123e1e57a32a7aa91462f5525594a89418bd0ababcf61e2bc55891a5c3e83da8d0aab30ae41e47ba155616e1f5568551a246597a4392647c4d2f556a96b816e975e85ba46976595e792a55b4121e0c28d6b86198e9ca0ca2a8216f0d9cc3c5253a1e4695eb5d1206157a34499865b8a72bcb7b0a7449821ccec30f6a712639add3a548610d3b09e52ebd9594d22c1ef6934b0c45cab458a347c51b2df624e9ba8c9babd8628c31a5c9915e32d0e47b0c52a2ede79146499162bc564d28761aa55aa1)
(k 8 12 0x12b4353264cc467a9a9e9313ec5794ed386a0495869a5731a6887cc61aa11423ecd314b8ba26a19585e8c350cc61e45c85a26a10851dc89e056f3164a74928ad35e1a324d722442d13ac843b0cd2ad1066b90544e1f29508d743c8b9061be1f051424195a27b2948c579ef1f8791748c918a38faadaf0da090b4f444d561966f2ae46d7065bdcde1bc939ec3c3de2e45cee43c42a3eab91e65c5e7ac99894134c44a84698bd50cac18e8948e264ac5ecf5232245ea7acb8ba0c5855e65942217614e8b330ccb98b245093d52c89a7a6f98c3e8a1ae47ec22f5130d15a15a6b9061a436c28117a8b9561873f46cf7879171ee9e93d3dcdf0f6989311786b2cbd8294d1873d64cc414e6192f4997489a0a7b28d7a0c33d8d3519dc155568910e5592661c3c1ecee838686399efb22c47eb61dcaf21cd2c356a8672a9)))))
(br 103
(br 86
(br 144
(k 6 9 0x11f4b51124d22ab14e61a5a65c14a5aaa29cc3ac97223e96927332648366c644c849aa4287594392641a7452d0e3b906aaa4586a1)
(br 136
(k 7 10 0x22e122ab18ea161cb40799ea46720d29d0839ea465a1222853b4b27a798abec49c7bd2e4a9a9134bd1b11210687488899ad2eba4367212b49e9292d2e2a4ad2f3dc5ccd441a86c712228e3212283aad2e5ab5)
(k 8 13 0x1523cc5453a6661a0a22b1f7db3423efb8a93918628cd23dd27155a9154144563efb66a048da26272fb25e7b89d89ad64a117495129ece60a07320d6a23d870b0c37f8449cd6f1796851e5a51df7251ee2d65a82d24a3a6e7d8bd32d1f9e8ab4142dc9331ad693718aa44619137d84994613d062273320ed325127b2a67195a861c1441586435f6a911328e1a1e445d13a4a666782ad6720834bbecc31f649d869d09310e41a8c9e154694bad48b8935a91761a465a18d4927479264ac95920cf2829334e626fb093a6ea328eaca1c9bbdc794e887548349574948b0c21c8f6188f0ce8129287518349d434a0444e927d4989f41ad62aa1)))
(br 80
(br 140
(k 7 10 0x3eb04998889ff2da5ad44ccc35489dc354d25e0f28f4be972d5a8a925a6160a7c3c9152dd3a5489f2dcb2c9ca96091516f4d14db484ba0e8a564b78aa7430427d0632c676196e79a5cb56b2b0a929654a2a9d5b93344c8324e96a8d82d7)
(br 149
(k 7 11 0x1211298b85ab4e274517a4853a49c5ba2688d2d822234b4e56a2f53354c9445e8a2f67216e9d90c144960a296b530c52d6a83888c12449d0b7a49e4419964796f051725bbde2f2d09d2456e0d32d1229d0f2899f56a1ee9d0fa7916a7d9863ea457a0f719d7a9109b5e89b5ba74619a634e66a929634e5e34c837ba26b5928912927d2f47bcb57315)
(k 8 13 0x12d28699a5f1524445e5a2228bcb5235516a4952960a42445179692d0f2489a5618ad1c4a52560a4296a2ad716a699314bd3e43672908d33ec8bc1461a2f2d436ea25a8509330e5a9125a94b044350a25d2646da6b51ae9da4890b0c5aa4c3dd298ba26d34c8969059caf45ea5a4ead40c29d5e8a3c4d827b419dc09e91929255483090a830d35ea7e8a16b31494469174957b050ea2dd0a146695ac36722dc41ad42d4c38589d18635d6e851e45ba462f491222d4c32516e428a320d6b0d96a2448896a45722744e8a3378fa915b8aaa5d39454245258aa757a434bd08dbec7b1ae6f5eccd525552527c45d4642e66d714642a0d829b)))
(br 92
(k 8 14 0x16a9319a3060a485a6a71f6485a69b182548c12a60a2144d94e49b34a97d845b348ba14215821dc8524d9aa71f6a9698242d366a9d2e152930a6a4e0a66a9c3ed5549a5d6b2b089ad4fb4996e3ec4ce9305538fb34d361372d22a96a0b49082bf52d44869bf52d4153731b18cd45498a930511f2d9592903354f1b44da64b56a7719a90a5b2b08bcb4ea34d2146d2d94a6eaa08b45d363f5153054f050c342926ab2262f62e5552d88b4e7a911174b849b34c12ac978c9472044ba4e0a0c38b9138aa442f68aa922296b05f61f4733043ec4496875206329596c82a96969dc829f653632935aa7c4599a60860a9e0a09366ccc50d4f050931ce672d4b88cb34c12232d22624d9b157d9154b5211f6a912d449179ea4556d7)
(br 90
(k 6 10 0xd34892b60c4c48c1495cc45850260c3489a1a10d9cc4c45e8a86b35f64947ea5622cd39ccc60a890c14f88aa04a930444b36571904e502838692b1ee913e9112968ba3682a5a46dfb3146512cb)
(br 96
(k 7 9 0x7da0a7747c538d32bb054daf4273137d889a22a7699f49989aa7a85538429eca31f682a9d0628c42a9c968b799bedaf0d10627699aa54e11f66a9e562a4a728daf19039a72a78f81bdf669a9cb73b8834348fa2286bec8989f86b4d0a57c86ccc8b98683085245361ae735386721a88a36734fbec3dd3992a1a0b27dc950d4fb4d7a95)
(k 8 13 0x126992447d922a91214c8d3548d341522a710a889221f6cd19a82a329d1114e840c5d194c91148b4d4e11f9fbecaba22d323e3ecd348a547db2d52c32327d87d0934a912fb19a594e9524b47d8fd4b5129d0cb8c8cb445f6a96b896aac3b90a495270525a889961f48949bed22b70d74e99a22a9d1aea9335f627da63ecd312e6992d414d34290b45c46d4efb06753c14d3668d30c32d06f2dcc3054ea249fa36829a6a998896952fb12554b4e2211524ad3415367d1f61869f969250b74dcc60a890c345d25829252264b62f316992d7da5522bd))))))
(br 123
(br 86
(k 8 13 0x20acd24682c546699218657927155aa045253986882ad64a22cb530c9298621e872ad6a8924a4960a9d9689cc34a1a8f2501a686875a9370d25ec8d5682d262a22ab50b544a2a126b530e162dca58bcb44e64a8b9562d65d61917287254ac92a1b335b92705b8a442441869144c36721568906961aa4a5a46276d2b592844b0c459869113e5b98649c9749ad45b88f9cd2761a765a2d4c326ea19695869725123928b78b87961ce4639965b849add6a091a4e69c0a74911025796e4f9e587498aa8491992186a19290d0c39199245d233d9c9351865588330caba5c956a4941e6922dcc39c88d186799ec8c234799ec3e2a08f8b9873d0918b9865ac342bc61a0d424ed4b5593b50c41d2d6b2596c44a68c94e9378a830cd29d8284e956734dc31cea2dd3b059292d12eaf24ccb0f255b0c4b956b913a54b267b21)
(br 92
(br 158
(k 7 13 0x16e618bd8a9fa911265e996a930417a49a7c49c3c49a456e126a965891a2c14e1e9357a3422eb748899a468b9acaf4f8bd44493126af16e8bb2e1e25e93105979469f6ba5c91a3e4f823e22538791307da0a8c214912a682536baac24cc322290d8d2212e53c5e5612637a8cab2bea723e1ed3117a0a22126af908ab0d38ba5c24d0aaf7e847c5cc316e45d5e14d57211862be2efd4899ac9)
(k 8 17 0x12d1af291af3714628c936bc7c27e8e64d2496a524b487ca66e4b63e4b442daf29a4893d254119a5a9220de61a44d727c93308913acb437956618a92ae9149ca61a2872922294d24a28b5ae8d332d9a7ecc41bd0f52e6235d0f94c370a770b596a2246d4347e820b5488d7246232d21e4f92d488ab6bd061a12e66a7c4b52e50556d7324324b5415fa2f4ab414b58a8c32d65a91a4855bf49f25aa2c3c82a5ad7122c909332d9a16a9135dfb8598a2457893698fd22f0d123a4a83150de21acb34d265bd1d2211582adcab4fa6c9085abf622292a1c8e2a45521828a122aab17a7e89f66c15ae20acd3f4618c32164d842f4fd53896a9b0f2430545526454af4f91343d15267055b86305eb368a7ea2a45448a246196adc2a6970c2b7398c6cb12e53b4e2f2b))
(br 80
(br 134
(k 7 12 0xbd09385956c715242b0c5a98e578a361d1c6098632cc3a3a0c3a85bd25262bc49b1c1299ccdd463db0cee12655b1c10c4751b0c9cadd122ac932dd36911a6619152256e9f1869c8c32de522d420e52c13b843add130f)
(br 146
(k 7 12 0x16596ac3470c146a5a5ece4d707535d8213e615a8a90af3ab051a9684f9474735c5a92d48d246096a995e8d718e832bd3a7716a548c3419152a53e1466596f47093af69315488ab152c32dc48af6728918252d2217a912743e87d2693ac139848adc2768eb5091a974948af62a2f5529b22e25ea3c5424cc2cb5a86995e8d14e9d60891c54cb12644d154fb4d7a48c18c738bd2ca9048d24af91c556f2b)
(k 8 12 0x1825e93b110bd9cc148ba524ad398291f16b2f15661c9e22fd1922d4c3828992d494b0e1613eb52bc5a97acb10ac313a1935328c39a4512b78bcb44fa721fac3488fd2744f9ae7d16e5a98679187391234b56e1f49d61865c5cb51f44393ec35ea451211748adc96ad45a9172d4949f522bd4d8b522ebd16a1ce2eb795c541866496e7dae887add3a51d2b1070f25687a756a2349d828c726c44922256913091726c8bcad3ab7136126b795ad65a11151d0e227474993eb530c44c9b4893e44d0595addfb31)))
(br 134
(k 8 12 0x61c1454b4c88aac14688a6d6b470a3aa58e29465aa5860618bb2d6a15e5591769ce5828319641445d96b50a78bb4cee2dc69b0c69b2c829274ccc169a9e7a0a782b0cb72d512266b72971715982c2c416168bd8c5b8b75ad1d36910c35585ba6d6a49c2256f17828bd0a793b05a69f0b727ac18b860cf496a25863045e96a8908fb0cb7548c32dc83669833d5384c5475a9318b9dc30d224c5533d65c3c0a6ab638505270f25a66923051412a4448fa92a44a6ab5e893c1582d7)
(br 146
(k 7 11 0x26ca922257adc1f52226daebd15e4d8bd42d116bb048a8c34f89531cb703ea6d22bd3067226c4e94c26d22bd6baac2ad8e6182265a915e85ba54d71862bd6f214e857b0cc72f4cb5489b15ed725583050cb54888a9d861ac4d92a911f57a04dc5cfa7706b1f536bd44582d31222459628f154d94b3065605ec458e4556e2a51565d1c5b91565cad12b5)
(k 8 13 0x4887d126cb12244d9a5489155a6615266d054ed75e8a09228524c3368248af44888d53c4464a1ecb5b8d343c8a99b411230510f54b2d8613b69b0487a0ab72bc898c182ccc5e9960a387a0ac132d5e44464a66919474544d6f170c98b89117a57b060a484909f490d0e1e0c12a5063cc3c91a2ec9889112ee91c3c54b263ec34acf4224911fad7324a96384eb2469a1e8293d64aa464b2ca09a6244a915266a261e2468524e0aa76188285329e1e9d10f2af0525687cb53a891fa9689382a444a90f65aa42d90b4150a49899cf4a2c4414d3a44cb62e11766a74a961996c95b8c92452b26c44d176996e48a223f48b96f2b05bc468b0f539111931711f0f236fd65a256b31))))))
(br 133
(br 97
(k 8 13 0x252328bd44a844b57219c9ba4696a8d21508a930491aacb518228d1220ab52a486abceea19c9d44e9823054e51c3060aa71128ca84ce2d443495609433947a0c25496ae60a21b394b542254a14b450c54ca25aa12d492a624c49fc36730544815e959cc167a91172244a2a0a96833af52d66cc5123045b912790a64788f3c95c2ccf2af04888560a3d2a29c6744a0e7a13d5355223ea766cfca68a3336af370c1478cd448509828aa3d3b4b8cc3c298ce15f3d4785099cb72969ea3e2e255562a4932244ea5a952e44ea860ac9044a1e2208f349229d2224e889274f211e9d10e89489ce5a28444ad4aa8ab9e912919c93d1228887550ce55213d3ca0a910799193d50e5b1108f21e9624699d253750e0a2868f51a862a2048f95596a459a3244ea849ea449ea32a1943150ce55a9e42ad)
(br 107
(k 8 14 0x284c943c648bd4494244492a84325173154856c144152644adc3d892c15261e512bd0af2ae7ac948ce4112b72f53a888599727522412733639e41cc6192a2e99a754212aab089558531cd5ac70ad29856a4d32bd22eb90ad39933449254cd26b748cb44e9115488911a55a0aad48899a74af5088695a8ca3450d0eab414899494cd0e82a858e13d3e9120f27d56a4427479a4a857a25c57c4d055cc542ae4a276324bc67508a72755a07b50cb45595f3d122494f69d116498f6ad64887a0aa72bd7228e99a4caf091969255784dccd429d5bc844997a116ad6392d0ae5ec5d6645c64ccd6e2624c53b0f2af1924298c154ecd21a5c87513982a9cca0852f52a4eacc4a916324faaf29e7a3242f4af92a1b050f64ea85362bc668fa4cd429d0a199a9e32c1)
(br 91
(k 8 12 0x1829505ea229b5a9668914e44a8452542414b54d87d25449536a14e85250a5093f49c154e2ac9ca2aa109d2f64a52d3986ad48b95645d335096b2d2624c6c612733b890d1265ecc4a19cc1512912aa27416abd668bd8291796a2662113171231cc42a4caea79e93f142b514257a5b178cc3c2249d92895145898e6a11420f2669ccb396a262e12285122a10af3e92a50a7419b19998909f49d4b64a9382b24334fa4151608f44e2a87123055a8a933488ad54e14b43a0ab50a14467296a5c3c87324cb32228b4bc545ea2250aa445e5acd4485a9569e9150f2ab41692911490fb338a8b596a844b50f111338ca4a4ccaf9ec853aad)
(br 99
(k 8 12 0x4399b3144ad4132b33788943882ad526a110d829662230d4d8a92ac48d2d29696d1e6252c92a1b2d88ad51222444acc9b26e2d65a9304156a933b8a5c35122d53739509d4828539cca4a4d4210e49956a1448b51ec4bd6a93236ab4da4416a938292524a7d55844a32b512657c95660de752ac24d3b0550b2421d2288843c955214288ad421cab44a46722742871129966970a1444ea24a999e51273968bd44c8c88b508a14456a8712227543058a8929d4a72468c8ab92a764247c5acb42665a909dd9aad)
(k 8 13 0xb51565aa0a7d20a5aa3651c35229b13948a5424d22ad14e29e322aca74db043d87b91851d4e7b898539ecb52ad4620aa72ac9720ab549ae43d83dc16461473a9ecab45e260fa7b419212ad0549b244543050e33cb48a8afa589b2265ab5126284de5790705a38b54445aa842260a0bd20a9ba4d13315ab3426d3d9689e9d66e1d4a782b06724152d0d249b355a3048d982cd26266d745c95a1bc8723e6221ccd8cad43067a0cd96d5e3210b3b2f66317879213350505595d820ae7557c94968ea4990557898b35054bad40ca69214af9e869214a12bcea2d4cd44c5d92b3)))))
(br 138
(br 80
(br 140
(k 7 11 0x1fe5a89f16a8756b2c2adaec71463c89f938ce6390ec32c6968794b6964ad0fa292f15b371ae41a0891a6e959e6922d49f35c54ab666b710e21cab156d763856a1eb5292fb15a6bccd6e47d374cc4dd5e5650e2b56f2b43d869d26629b214158616390d05fe2dcad43ea615b411064c96b4d97a4c4ae9220a90cae8a34c8fc3c91b5e82a7)
(br 86
(k 7 11 0x31c3fd8e8714643b0c39adca90876396e2228761a4415725ac8834368218655296c2116d7a49e43c932638794bc31c8c9187b242639b8a37dbfd967f11621d8630d5230c43a0ab75aa4c18c8343852d233ee672520a1ccad98d6b495b93750c4ad3334d3425659abcaba5a43251111e6964b5234dd464ad2382d25869d)
(br 149
(k 7 13 0x20a69d842bec234e2690a9c2457229689b4ccb5a85ab2c3cb4d7a26639a4408e631ccf26b9229d13a48a9c935b8fb1223c8872dd3b4b15e24cb73c8b748c15874914745d2f126cb5a8a3cb54b485864b4a91269114799a744dabd6e51cfb34c4393e2756f4b16e499a72f44d7b25)
(k 8 12 0x494a3a645996a6198f4909122682bf692a7099a4697d8c30e6697b4d3e26e7da66930fd5ca9daf61122296c32dc34e4ebd998b54c88d1869d28248af50644c428bd3f4339f56b391665e9865b8b72f53e2dcbd6b9e46387d14e55a75861f49bbf49d5b8c710ecb043438cec312321a26b75ea46922dc31cc38fa4e8d8c323cb7a5a1c6396f130a712287618915ba8e1a89196578936385a867598b565a1caf07f19d26c73a8b5126b716abd17a1fd17251f65187f41c3672126cb31c4e8fb49add225252521c2f4ff172dd3e17a5b8b751c5c5e93b2317a4bd264dd4b3ed234ec95ae9b))))
(br 92
(k 8 15 0x4dc2be534725b4325a558937da260cb2d0cafb2d59a4b456ccd3782d248287da4d1647ec645cfb127056b893698d32d41ae570557859926970cb184a720a934b99c4990565a2c82abc53926d338d843ec3ecbd26415862dc971fd9616f1348d5e11966c6d1748c499972f0af24d4632d9aad27a0fead4353d31a46c632caf15e19a54accdf051222459a4b61a19c8bb0bec53889a4d5eb50b39eb4e8e15e66a26ad12d47c9332caf47a273d23e6595e184cd44d27198789314e489464b92f4999c5b9564bd2643d2f45d968b15a9ecb448e264b956af6bd044b96a69891a2e9734e7a5048d92fb1a5b43123492c696923559a73d51c44658b735c4ca5d262341336349a5cce1af191571121e3fb2d162467b24cab12648d4e8d5789ec3c49cada721)
(br 86
(k 8 14 0xa90cb3e81e5871f0439e5f635cfb8c88325e7acb66a246395e3c822d969f21cb724d522645b12e1ec873fb2c3191659952936689d07f659e48c8bd32df6a910e0873cbec1e5327f65899414fb49b36c27118e6192630c6196ea9578991329365c845aa722cc5e966b730c519174bb2cf214150c4e8ff4b7dc946596e618a72db1730e1e32df73d54c445793a13a831f64e9e58623489bec57c158e0874e94e6914eaf16e935a87f1867d96b1f1617d8b099cc32dd6a9366a046196a30cb6226828f23eaacc35e8c716ab725c7d96a876585eb1c828835eabc3d8c643b2c21d568288f15e5332d213cb0cfe16e21d86ab0c331d0eb501e4b58f8fb88a1d8616a82d256e5b105618b720ac321d6aaf4e843c44af53851c5b997537d9135aa1c25d9661a6444df6bd1135baac5b8b789c152691)
(br 68
(k 8 13 0x18e6587907965bed0559a0c498a9658999f6a2b4d7a9f1966697ad71666196a2650549a0427d175998633466aa496ad4b62a46198ea521ab5428a913e6badc5494ac321a4368e87ad4639865b919598b32ddaecd4984293d3c93d30a946ba4a22e9f43c4ba0cd79eaa4b5658a72ac69a7c2a67ad7152710a627e5e25c9eaa5ae411a7452362ac9f3c89f699f4418d3878d34f84f9e5ae0599853ed30b76b96635cb34f9e67acd5ed0410eab6384b67a8516a5589b7da4d6e61824df6b70f29eb5d7a2f4b503cbed6e4b5411e57b3d65a445b87911aa9274bd7d85bcbca30a1a0e5a7d859d1d2ba5a1d6a55897d2c618875a85a9523ca1d6627d7b472972b6986ba1e792a4469563c9522ac8d1e53ab70798b90e1471721d56c325a2453a3ecb31f5a60fa9f097208fab31f6d73caf67b11)
(k 7 12 0x95ad490a642dcbd7d84d9e556157134bd6a9114e2a4ab4d8ab6b8445f655a756e0fb4d9aea906396f134da457a71126658cd4c8cd069a46cb4f94748dae32c65a7d0f2b224d9ad7a0aa4e245c53b0cb72c253ad5020b72f4af6594f3d1562bd4e4dcfb49a6d230d0a0c3d265054e29c53c3cd74846b98e598c78f8b7578c735d967154887acc8f849adcc39584c9524eb0e1ea709d5bb5d0319)))))
(br 143
(br 78
(k 8 13 0x1211372d2422d4c9989f44fa7a5a992087acd1a64cc59a2d4c97e851cff59cc65a890fb43d862ccc3668cd21e44b0cf20ab24662bd3040c1abc3e7ac39689eb0cab64a54326629085a987317e8ff45c5998731968ab31c64abc96992891529b92a842d4c9226a192852522b527ac98899a22f719690f4b4a124a8b8939ed86c990ab44855e3f521638a113e64bf4534f628547216182aa1eb310e4a946c30f64f8a143946d7608c72cc3266290b0c27d6620cc961b059b19)
(br 68
(br 102
(k 7 10 0x26a45e5b490875a9870d0b58693530cfd8cd8427c995c90f8c835e3230e1f759e861cfd1b868d70cb30cb38bab46bcf424d6a0eeb56189743d666bc365b411464b57a11a27c934bae43793b51d2645cfd43ad59624d8e2373b23643e76a3a4c8794e9f25b175985acb58731)
(k 8 13 0x10f18e61cfd1b26256851e273f46e4a14ca30a3b0d0e21d473f14155c6e1ab50c99ea1a0ab56b1c28e1a56b0c5049e9e55643542bd0fa9eb25221866397b2318e61becab1964fc7961cf42ad8e0f651a85870d548236ab89c9426e932beab3fd8e14c8f10ea361c356b391862b58e196ad041b6af52e15a5b57a97186c7508b32f46bae4c717228586a3428c32aca3a2e7f847b0eb28710e4b98e15aa159cbc15a8765843ab586a35a9171fe48ca38bb2c7d8ff5ab1c51a7a4296ac348cb425c51aadae11796b5d7a2f48ca5b176598e196559671764843893a3992c72325189da8f314650ecb2224192264aad6afd))
(br 83
(k 7 13 0x111568af9ec3c508989870f3ec30d5ea15488695a9eb0d233905ea4d1748cab0ce57a468b9573989ad4638bd234b52855e28d3d8cbf431e3628e932ac56b0e1e2a449abca331c4293f54b0e33211196189109359ae4ce232ff8db344392144d56284ab4cc4a943399190d4f61e2272512b3d7d8a34345c96321d4b3d0fa9ec8430e7e28e929ebf411ec341b3632c1)
(k 8 14 0x11943cfb0c24bd327d8a34bd232d1ae558ab57a6629a974cc841af194cbf46b850c3e727e8504c2b9146a12465abd053548a959861056a1c92d1e427d57b24568a11aeb91f6ad488fd15b214bd2e43c4b9ae5e9e44bc6d52cb07d648a924a3feab213f43ccb5428cb1c192b335d72192ad2e4fa2332f32c54b1e6621e2e52ecb31d321ff1b4b48c92d56b2df6cd2765e9561fb110876598ea12688c9963355a5ca046384b9f5965ca44869fb1112f3384cc9e8725e976592f63a84ea15597a5a66c648cb2c21c96cbd964bc436bb414658ea11fa51ccd4be5ab930ad454a422465a284a08619ba8ca0b35115a857cf59221d397d8b5215210c94398efd13f7eaa4948ad4c992cd8c92b1e4af19a3357a570a1518cd47a1e1ec3))))
(br 148
(br 73
(k 7 11 0x2570505b986fd186cd958938b997bf430b35af1906196ea12467251c61a44549054890566b5e4f0d24e1aecd8c828e8354d1416f0d488bd50ce42dcc22e522cd828bd272b77dc4c449476590d21a91032d12cda3cc4244b237a857a244a927b2114e4cb357213a4f522590913e89153931245f6855b93d19b2b19a2e5224650550d4d870f)
(k 8 13 0x59bec2f4b32bd2ad31f62249569c4c5e98e579662d2955bc145e95e6189113330e0a7da556f2b15e5b8fb4645ecc5861831959c3c7d855af52d8ba1e21c6f2ac7da4ab7828b730632d70bd30cde8786baf4c721ec3918b317a6395e8717a579ecc3a384dc5d1314b8b9457d855e964b98c73998fd4850561cac4b62e99b5c3ee330f5ba844150f6090f598c16987d9a6a315ea5042b4d72524a1608cd13a60bed7a6f8b8c70c16baf4668cd5e84aaf4a1608b908550b055e3344c55260c158e7b9192122682b1c7e8a14eaf4909234e62627287c8e0ac15586699ca3146fb15769a94a492150c8c9e99b0d12b66c64939772735f91c142a49d3349eb057a25705485424f51957c3d863046090f548c328d22a11225493a29b0f21f454e533608a12a442b057afb0d7609133f4cd48d256ea7))
(br 153
(br 78
(k 8 12 0x1134142d6264860a2dcb5989f43262682853c1496a0a24d2d64adc5b936bd988c90b764c5c2de622768513e5baf583059ea542f67a16f2d122bd92829e0ac3186b51173ecc94150ab70d32d52d8b8d32d62630cb782af6628922e16f134166230cb79286b921244d75bcc45b8d754c953614b5bc4d17117619214956f0595a843ee261f71392a0a5251b12266c5e5a414b0b24a190ab42b58e2b441a9d862ae35cb7171122c8894f895649ae8520a935b84a95a6ba042c8a73e9af21578cd18e3256e5387d6ba15822bc49b1c1faa298456c9e0a29c64a3e2ec322e1365a4e74b2c83ebf5171f7056492d568736badd4319)
(k 7 10 0x335174345bc4c4f62e304953361b2313d11660a36cd868afade26fb22644c60cf4498939db361a4853119b0d4f62ed316a15f3d60a4230c8bcac609a69f1825bb5dfa304618c134e2f57132930c16bced9b1916a2b52230c95a46b79f87d8b92250ab7458336324f51986a14868959eaf45e8aabf632a16083050e3053e48d86850b5336322e4ce93698c110a871254368e9308595b0d5f05))
(k 8 12 0xea55ae445d232aca495f0534d72fd2222dc82af48cc44fd308445a6c340a742ada62bd0f34cab90845da682bf469c85864e455c856e9117a25d2316e61c3cae30d0624cc369890c650f34c2f4ad2e4f72357aa449c5ec4d177d88bd5c485673b8c861a828bd5c59cec44d3f2e4a998af61e14a54c5c55e1e8bb0cb969b3413f91c650644d2349c49d2342c3d564354924e44c93c6517ab891a4f0da4a1444d561947d43c45a624f0d46487842b4cab93cec9394592af49fa8a9cc45f6c1)))))))))
(br 136
(br 92
(br 90
(br 103
(k 8 12 0x22627dee1132f13f2b82d244ad3e899ee6d09327e6a4086baac6ba5c95a2a9f36cb44b82b863a487dd252689488a728697226ab6b965293154fbf44b889aad124f9053dc4fcb429cd389ce4eb0d14e4f8c30da3caac698e675478ab4b88120a7bd2526ad08f559262054e122932052e1af034353e23c69a9c569ae488d7458f747aac7ba5c52d23359232af033c86bc8dee9f2b845a9c40a5c4591eab12e5e5029312340d1640ce61e5269faf8a73dc35caea2a8f95c151911e175ae8f835d568f27e33a9c9742c8c5392e19d3e4ec318e67547d2e933d)
(k 8 13 0x59a7c2ccea4ae0a9308b13e26ab1a62cca37f88ba3d861dcd744c4b9aea355859a7cab5394528aad1f6698ad51a275d25e55a76fd0c64f8a73aa270d2be4b88dbfcea5167651d573d49c7c28dae7f8b1c5d8643c97036d8d4648e0ad75589f292919a6ab5385395e4bd675f2ac97a4e57d2f51e570549c5449887a9c2ccae49abcd73a87735c6b8ef1328d570b04491547d023cab68a27c6493e7d28a8aab4938d797bf69222483c5435e2b5d22a4f9aefd9882adae649b48110236cc65a49d4111235ceb3113e2149f42daf2d86844d1647aacc325e8fa4c1dd36538ab478c34fd2c19277559862ac93578318eeab6ba14558c649a5c35ebe0c55e23cd713f1fa4848d3f0545d03150d72f91e30cee30d23358ab30ce285aa67af7))
(br 125
(br 138
(k 7 11 0x162d729cf71ee5726a96ab4969af611479a8ab26c15cf2ad9cc7c28ef78b85895c6193e51d535596209135cc665519b51252c69947474dcc43284f9e448a24fa47c9aa73177e879246910f7488f34709125e46d75ed245b897679490b7498d76788b34d4f5f19e292b09e56e69d1e0a1e4d3296a9a5d632b)
(k 8 13 0xdb5d2b50d0795b9a6fd21a45c970c948addfa15c2465e9710d9c92f4ad1b7ea5ab704bcb4f24e52d48952d7498d35b50d3f48685b917057ea4434d3f82aa461a2682b054f29117698b14882a4c18b89f2b52e8929e8a27c67067599a634d631708d8f29f5993b45da697162a77ec7c69a1a1127d2b52235d1b0894a61b3909f5e87956d15522730d60853889608652252e9f0a72de0a58847cf24be0b4944a4432854cfe322a497262854d512d77e897a5c9da7ed70cf4713e52d474d94b4bac626c972d9b65acf044a530d6084a62e57e370d9c87519289136c1a292913935cc9949944f929a38679b46995d499ca6c4b9494889f24672262856b94964a25fa1af6110a26d230d12e3c90a26d614895c4b89f19e972d8911ae97389b65af7))
(br 97
(k 8 13 0x1ad3e247493f9271515a4f5494fb3c5689193997d25074fbdc3dd1f4f8b323d052f5263dc4495b1f054af4f745caf3d3fc3c13e53a45078288913e7f1054a522a791883a4c608f7369fc94a2a54a9e1e8d0cf6083ba4ccf1faa74892b27c94a2a4564691a490f83a844a52606b9ebdd3ec9045a451e20e7947cf74f8484a3a3c2c938ada8e2f1502b65aa0d6d46f73f86d27c39a0e828839cdee915380f25d1b512c12b4a188bd260a96a459eab11e0a4a8e2f153f8774550521e95a0f29498ada2ca324c5289156898c3ca4ce485519fdee4ac23d5650a442a52647ab59e08d82a14fd20b2b09354ab48691f45e7a24942912528a8579ec3d4ed3)
(br 83
(k 8 12 0x24e0a1ee4687a144ae0a91c5487a4616d212428ac3d2691105898b715e7b91890c3d2635d0520b0f59aa48690d9c846c850d489052f48cc3552435821ee82a34bd8a91744c49cac94c64549464895f237ea8415b231054851591b5cf60a9948a95ec3c549667fc15260819088b58c8c35d170567a5c3dd15484fd1397ba426d6b9150da4594c3887545a4ca18ba1760a4349ec85153f5ee734890510b23123131ee829cc458e642acd82ab1fa43d071532b82905244829eea910595bf67613d2370d9ca1422c8f2167ac102ccf50a484db0f08b25e42ad0e6458aabf52136a455646c85152ad23248bf44287d9592256847c8d272f23e91f2b3ac159ed3)
(br 139
(br 103
(k 6 9 0x55c4c514b1c569226c86a2d42304a3a2c91559631194ae96aa9b47ba8a9ca428ad252f231164883fab445a441b88b3b8fe4bcae754d8b14ac508fa910539dab52ed3)
(k 8 15 0x4354528aa5ac6fd304518ab86a8a28c977eb4c27c4ad4991a1eb7146d721eb33c8a32dc87acd2e4155669843cab5191f91abc27e0a55a1eb30c641ca355b4cff150973244f55eab15e4b88b55b4c35cb75196625da614c9ea2d56859c869a3ead09769cf6422bca112357b244793e5543ccf522ab25225629c8d5e0dac959a5c09b2ac8baaa4410aaf9eb24fe0c6324af3d0c71f4bb4dfa123a4a8c91abd0f15ea110f59a5c28d2357966ab1075589b578ad4bb4e2ab110509b4f6732325cc9318a143d466585256351c14097579ae7a989214554528448a5e932307328e630f13d28b4944d16c95b8a3147130c921a9ed052d89a2c4899223cea11e869d55e53558324a6970ad324648ea7729aada6f7))
(br 69
(k 8 14 0x414ab86883aac85156979ec8469883a4cd30b127c939ec3ebe16e2dc599fe0f4349c83cbe0a23691cf44b521a3c1d57150912a4af196d39d91348c82b5d3e25d0520e454a92bf219ec3c4867ac95b90f2433b49d1b08aa43479ec8c429529cc4d56f71214f6be4892b4f5fa4ada62465a87885256af828d343c919a66b1a635d56a329224e57058a848d5e0fa913f56ec922687a4693aac36b4c091a167ac97e8da975889db2caf196d30ad4f49b919056ba7c48ca1c3d2e214fd64adc9e8d393a360ada48c99894e4627ca0b5cad89aadee12b50cda971627b858a7d2e50c8c97a5691c143a92295b4d9f5d)
(k 7 11 0x913041ae4bcf6429328e13b9ea4c498d751a164220a4f592698d713f0755c8522b108dc367220f0d057ced264f92e0fe318ee8555cf64211e3baad82f703cd25121e55a244798389325c589eeab156d70ab4f8ab6b857a7c2b9073faac93879e487a0a1e490bdd6355a467b15)))))))
(br 100
(br 123
(k 8 13 0x4488960d143ec93b0c579de8a9d0b113aab45848ce4a97d9871d1122acee2bc3b912ab458224c649adc1cc9332aa5f61267761bf45a95211730d2a9d2d4a9b0828e9596b0e0e16e1869555ce42dcab30e3a96a444b5867daba3ecc31872d5756e9d16e1f5562baab61b04ae93a57556126cb4bad5133104895d5aaac5b89308f24eba6125d6acb448ab09d304910a635c8d138b891304a903744926857dadc5589d5b898a3b3948487a4641d7552c34acf41238fb0c30a27170c239bec47957a1869a7cab24e3eb5a28c328b17908c32d45594b8bc4e5a2462ae3a9d2a425da60a6418e74513ed34e95317123484a9079a2c9d3ac30898eaba274891128f24e79a2ad6921872d0fa2de2e7d87313e459858645cfb13ec369a7414ba493cd3a28970624f186bab516a21d868eaa67aad)
(br 133
(k 8 12 0x2422752a2dd62ad162559212c55b490ab12691add2a31c44936b758cc415d661ac9515b495b95e0a9244ae9555cf42749087b4eab44d926a9638a90573ab05662a454a5b132772107b4e8832cc7d3ad2d5e4844aa42911361f54240d2ac1079a5aba2b4a1909034aa7412a8d2b4ea2553aa95b8274b254d2c4e95296c4c4895252c54a06b74ea5422d2a568913e895116a10735b9f53b2155c941acb15b92624a2c6ba56adc1164dcbd1356b1c4f6ba96b5c25e9712f4b2b92f44d26b33a9251533d1ae5b91e55cee27a96a249f1308f6bac556b515231d4a4b483c854224296c1c4994b52b1c49add2a2244eab5211224ea5556c3)
(br 143
(k 8 13 0x136b50b141abc0dab52a506cb0795a98258acc4953b97856a74a92d67a496422d427d3b9ec5d62d32964e8a5a429d8bb0c32cad4e84fc9e87448d331d621673d60830d2a9d2c55234cad0cb10eb32ac9e69a2459956c10ad43aa427c875695225e478ff1721d8627c852a5a62b4559869563a768a2a49112a50912568ad254182b34495a4a95e7b471622cd8215a58a7da71711d599565691d2b562c79cbec2c5a634d56598b37d8cb35c4bacd6a2ccc30b5448974e9533d1ae699862369359cbc31df612e54ace2eb18c89d2c4a4952fb0874eb0d42fd)
(br 88
(k 8 12 0x2421f683aae3a4e826d17217ea849c82adf7398ecc43f98e49cb0aaa794585bc0ca2c5cfb4eab47d93145ca4a627d3eeba52d457eca413e6726a90a1cb77e810ecb2beb74a89116ec14495b5d4584f8a943b4caeadc5756e5750e54b2cd75a82d869918634ba6caf1222bc31a3c9f918af184a941b2c9cb5c4484f3e83ea7d962755ad3121428977e87d2558225552b38b94b04f4483fc5cd72dd8254d740ae9f8b90e5bbf41ae5ba44854495a09eb5112850b727a46925488d9169109f6b96ec14ace5f73d)
(k 8 12 0xfb54b1c8b88745d42af1253e8fb4a883c95173ed42ab14509581d764a1193e942fd8b91b52ccb0fd5155d42a243b8ce358f652d5d31a84ae89b10a7ba2a544a89b2ba952bc0df6b70aeadd1216e631ec4ad07ad92b41e8e8723248656839ad4208715d8eab0f628e7b81add2ac3105a4a629e94592822d5209ba2a553ab77d8a914a1c552b313a20f3d54a54525fa20e9d3f55213aa9828244fb4990a858693)))))
(br 84
(br 86
(br 138
(k 7 11 0x45c50b0c61c3c4f89f9288361b4c7b90eb527afb23e7d905a4859b4d0523efb9e81428761c3c4bd4259b4c41bee4b6b1a69192347e827d85ba2c33da682b0c5b90e67ad69223e6b9671716e4399eb5112b08b243e3e59b0c6199e5b89721d06fb9e8cb2dc1fd865bc5cbd1695661e20df687929e441487639174147da1d6e2d4fb34d9e8f)
(br 103
(k 7 10 0xc325c24c4ea1d864bc645162e123449e49d2926d61c14639458b94e1ec47eb695a4d86d308761847cfd1b398399028f11faf86da5a1d4610e89a7a5b46d054989f24c3990249a3da6b50739c892863cfe334521b393689784b8b73c9c67b452329ece63afb)
(k 8 13 0x919aebd09322d1a44c45a36875aadc91a0a1661e6991d7db0c126a327e8da1d6a69849ad4c345e72908618c3a2c648b96a61b4dfe4fd3d47424da62768ba5d9613a87638a71071721d874523669a3a9ece5f71f21e2f44f57b0f4654e48c438af5ec3e4a13d464a3a972543c3d860f33b07529e9687a1d6b0b20a8e93f52e4a276d312f1f687a1ca5ceeb248cfb27f0f186d334c946982f61f0b21e87468699d48710e30d06695acf4a494943cd39f90f23ed33ee771dae861cf4a1a7b0f29305186d390830da657d1d7dc34919a648cb7538b78b88fc3cd3415862dc877dcf672f7)))
(br 80
(br 142
(k 7 13 0x931f64bca35a8a3539d461a7e31cc33ca247d9869d21e458b72f54e5a84eaad870b12334e4a1123aa8d6a246699ac7b25e776184e4f269a364ecbc69a364ec4df6cf05ba9c4990683936b5272fb3a86b1ecc3035c8d9e5b9263ed561ad876321f0b448c3123619f74927f254ebdc34c55a249b51947505ee34c4ada691c841871f7d8ab1949b91bde9315)
(br 134
(k 7 10 0x5aa6d072bc67a167b94e3ddf657ce441d8630d2630c538935a987598f8c3858c732c94b0c85a2e61ce5ee831139ca42678b4c95274848dce5ee1825b90761bde629f0c730d4e30d1224323858fd28261c842ad13397b8af22ca70c2a9c699f6933b91283b0e5291)
(k 8 14 0x61a9c8ca4a14e6390e3b8c730633457dc7c224af41e4af718622e4b0b030cc741cc5122dcc32be5683c544da0e57467c9430d0e3ed253ac56562ac539f6c70fb49b2c4ad5e4154e41c3da0f474ad0ec341861c1c95a0f3129685a3f1918657a0f2587a74a49ee12ba4d765242caaca44ea534912910e539ed0642c8fa7e92890cf8b92933df69b061c3e5307a292b273450c394a4441a3669905958b5236519aefb4d88330c43b4e0f318a86bd75155148aa440f689a2887d754594a161e426d4b4ad2f43b4e2a832167b90ba28618f7499070f14b43b4e2b0792af4245f6246c329630cb7959aefb988a730cd78c831e32a7232c311b98ad414ec12766231cb313ac3a4bee3e1165a986910a37da0b318a87d8935a986910c72ddf62dc9f35c43a0d6a61cc5eefd)))
(br 74
(k 8 12 0x23a48adc14c7755b3c5bc3c4890686c14879ae638cf4ba9c8ca0a10b3dd1a27696b787887891a5c2cf72164e9eec7091369198eb3d572510e6588ca1f293dd6e1229705358aad9f171068b8a3b1c8ea4a9ebdc9d0ee48b3d5619f1d09d8f87721e16838c89120e0a1ee27652591131f11a82a3a95a0f3123f190792764224caf1fc8729e8a2bebb3d87b0c3f4b2489ae8c887868891ae9cca47ba8b2523e16d824e89b7bcc48f93967c64da24c7ea1aa38cb9eac4187454e9831f09b7ea4a86a7af7419470c34ec7c9ca7af710314cc3b181e67b45389454eb3e3afb)
(br 68
(br 146
(k 7 11 0x33d0b13e8793f8ebdc51da61a67d8a733e0a914767e244368b332d07471f72ba58a5ca4a5c2c34d471f196f787d742d69691853c1da67d94148cd318e438a353bed0633c1a63c8dc7f7dc7d3e19eb52ac1e63efb8e8a5ca42cc2c30d0f1f87d14418f7a58f72c74b5583ca75633de461965b9e430d0e5bd8c4f9069d28ef77d89d28c8394b659e4f7878834ac8f29c7d90695a1e8727da715)
(br 134
(k 7 11 0x8d99e30def312462d63e9124629e0a47d234c491a628314e915a93f123291fb317dd1c679ee2b6679eeb53ecabaec7433d1633c67b1df65a820d0f051863f982fb0b56798621d82d311b9ea3e85c654e23eab59ce429e4611f9cc5e3244d1746cf713955c7c9ec6433e7e8dc8d6a2768bce44388f67cfc9fc6df6d7)
(br 158
(k 8 12 0x21c4f90e20a877daf420d0eb506995e2e29491475f6cf1310e68f5a88b24c3b90ea37d828d62971228ead59e1314388746ad46790ec1699191070534c22ef721d068ebec83a3a2bc3d86a720e5b869907310d34fc7c48a1e8f8b91920e41c148fc3d861fa419228e9ad1f1228f5a8b727c4b8ca5aa447b8ee4ba0c5b9ef1d7db2c5b8fb34d39438c325ca709a874189729c8741e1e5045bbee3ab32464e446d4e8bbf63245e1e2349187320e1ebd10e33e32fd5a852c8c55a0c5e96a41a1df6d7)
(k 8 15 0xb53ec1624394ebda3a0c11a5ec7df69f06d519630f0f75a861bde1e21c30e528b97a4ad0e8317a9f28f0f6991b34cf710e21dee8d2748d9a634d62bd7dc5491861bde1e46c51c5430d412683db1cb730ccaf77d8a310f9fa36b110b49bdd6b1d0ab29e464551f33cd71228e9aef75a8a707520d0ec722aa3adc67a2ad713e488cb41851194b58e8c1156c76bbddf6fd0f7a593a27e69a8ecf4a40b28727da7155e8a72d45396e2de8e7bbedfb050c32173923e85861a1d3b0fa2821d4ed70c77d9458bc7c55d3f6bb3dfa0ab33d6a2c739515f661c7c4e56a61c2e3b19))))
(br 134
(br 56
(k 7 11 0x499d48ca0e8304fcf59e236fb2d46996a2d68e8b5885a9f7471f71d7bb2c2acd333e4a28ecf7d8cf45832cd33abdcb15aa6c2526196a6920a5ad1d062325534d3e20ac32dc3aad52234c58ad63aa722632e4244d211f6f73a8a7464fb9491f46c8d93723236fb48562d7)
(k 8 13 0x27a2d4fb9fb3d0b12685a0c588b13dc9eb3ec63dccf22e42cb0cf9fa4233e2e0d79fb3df633d161aeb142d6a9b0cf89a0a1a75d4e56233c6097a618fb48d9f3d11bae91f23f179c99eb11a649986f7b192327319858cf19f0519ed390a9c5895642cab116b720a5a9f6933a91729c9f8afa3a4d0b41829d179e963196bacc33c83919178c867cfc7ba0df63dccf08b5896c829a721658a3b3c33e7e90c945891746dee51c918eb3f67bec48cd367a2d3618f294853d186304c341c64242c741c1426d199c96321e7e8dbec1ee9ea7d8210f3d4a58627b1d0eb3967b4d4e59))
(k 8 11 0xbd1ee2744eb1c82af50627a4eb0da619e21da73d5aa9c8e85aa0c539270f4767a1a7074eacc1a6559069d63853cf41d49f69c556a1aeab2d4475eefb145679ee8ab4d7a9b22e7d90b9290b162a2b3e3a0b78e8b124e1eb31862ddf68bb2c13ec3699061a69f0d34f9756aa79e86bca431df65a8a761c7c8e9aecf7e84ecab5893985847ac59f1d1ae3ecc30b77da2eb142c2ddf682a2ea79ccf461a5213e4ed176bcf5295391d27ed767bf4cb19))))))
(br 96
(br 68
(br 107
(k 7 13 0x21ea32848b23e0a3a3c14a167c5c9e90d4f60a27b39276fd8c8fd50a9c28c4e53b43e7aa71fa87c7cf74396321c48e1a146639eac56e4352343c21d372d858414e62470d27a86ce4fd41a9c8ca5a43646a367ad48696e9e89ca530d051adec62069f2dcf56209dc35059ca7dee16222c8342a7c4c50d4f5394190539a9c58e7e4c50da38a1a4a6d9efb)
(br 83
(k 8 12 0xb53ec831faab07baae1a9ea148293d1a641bdec61236190619da6f7428d393a7c82a4a9e96986882cf44a5230d1f682c96ba0bd5ac9482cf68a47d2313598a1b4b13d419848f93d919cdfa4954924682c364f471194953da590534e4e0b59ebed05ae8b52848310ed37ecac5593a30d7a274bda28bd828a59f428cfb458c94b27420e41d2ed2bd928ab1840eb79b18b71edf6a2a167b0f23269949509133dc5acc6ba16a82cc57a43cd33ec558cf45d5357df7191070508733d021cc43acd7ab59e8619a65520a30df630c439cd5627c8769a4433e261a68294ca38b94b5063e8ca0e1b39)
(k 8 13 0x106a331c245f6b716e51b0c1e56e10ed316a3ddf6b7338cf0797d87b98d6ab719e3ed0d4958e1e48593d6eab48816a7dc7cf724b4755b1c458f731df6cf41851d9e4f50d7bbed034fa6c42e5a9292d494b21ef5f20c21d0725ae87ec7d0b13661906cf2ba565695050628af742e0f255e95d06767a167b8c35e93f451f61564fb4e3e16eb53edeefda48c30c3a5c2c5d692b485bc5cfb30e72f718663851ce59e30d0e8327222685988c38f9311f661ce5ee9f86a8445e721f517262fba38754e46196e43c3e523ec8693d7dce44662e4658619df69f43e3e16a55861a1d072d0bba320cebda5a1cc75ace4438876194b92c3e16b3)))
(br 140
(k 8 12 0x18e61a552b12b0f087508c34ac7c31cb735df627c3ece49513e87a72b309dad4fb818b51f672d79e86b843a2e559f6730d16645d2afd8fac44e93f0833e963398693f27e9d9cd271274c53e95d2dfa21f45274fd436520fd3ec34a2a360cf63a5a7c7eb5c1f681256961649542c3c22f0d428651350221cab10f173e92b399ea9c276aba0c3aaad4e16661a1c4aadc2ad1e3d90e41895157351073d4293d9ca9e1e21e21e72a76bc2c29536508792852a2764a9cc29cfa508fb30d2b4b40d062752d9584350620d367d25496a1aa19c84f946b516a3c906a511327283538834d9467d285aecf)
(br 80
(k 7 12 0x4e49c9dc90caca4a74a49364b60f0b041d3a5ec96b227cd71277e9d449c93bf68e9da490543672f721a20683274bdac85e8fa9b17b55436724347527692cf14e92a1a1fb47a4841c14819ae9cbec5ec3c5394592a1a30ca717b25435061fb4735e93733b8618e6b7206a5a0acf0c32f60a52dfaa7958cf2972519f1716e6b8b74e8d720d9efb4d8c352449e8abd10361cb441c360f29)
(k 8 14 0x69956b12750709e995f62733d41d56256b127b396987ea72695aa9c4e84f5885bbee524f434ac6729b1ee0f73eebaa5a073d091558679ee598f5a65aa76921034d8a72ce96fb43e53250a35893e13e3ee72f70fb9c8a53c88529452a2c9c9f506cf0f745cb74885ba449e48e0694905116244349f4798bb4c33e2e7b96efb0872dcf2b59cac5360a5948429a6722ab294e4fa83058ce4555a67dca4ca9110a2467a589f64f5a634c7da0b3d9c9654e0a326d9e5893d53c147ba7a58ad49e93d27f290834f947519174dce5627b8106859ea7ca713f91a6d9efb6bc348691722e6194f059e95d4b50d16e29d673d7d89ec3c35e4687bdc19f0514b85c3e4a8b87babca561a0c5b96614e5b14eb30b341de4598b72ccca46cc492fb9482dcc39ec3c16f173ec7da1ec39ebdc2529b7db3cf295))))
(br 88
(br 90
(k 8 14 0x29c9b048b2c41b5c42d6e9ea629bae8f246c6591e10ecb34e7a650924888b3e8b7194f29b9cc3486969a490743441e8a4ae2b493c91d4344557b2b17a42e1a9b9ca845157a2dc7b9397db3d0b8e8914e46d126659151ee85d756e5593567c7418c872accf9a93940bf40b648a1ca725e3633833a4c9b69af6620f30310345523490d724c45926a740ce49c93495881ab36348a7234c43b2d06fd06724d96538a726c8da5daebd9e881a0c7bc744598e69a44519277b89b28c978db5c2dcc72acd73c87db3d168d834a9da73986a2434e1a7ea3a065bace42ad265ad5f5191713f3b69c348eaaa9cbf63e27e9da731d2b6a9a970d8591d19681034cc2a5a9d3efd11b8690243443a2e813288b204539af0d44ce67b19)
(br 125
(k 8 11 0x8cc74146897bc343e9124acf44f50d449a6cf069d1d492bf198e844bdd4786b1c3e92a2248d916959e9471177b95f8dadc45ccacb8691b3dc8fd541e56f3d56a4431cd39594b4e4a9a5d3651d05448828f28908382a567a2523dc2c912d38bce42991251ccf4d9e61a4c431d062de572909b7b92986ce54225d3f13e95d2c47d8e14ecf69ce632fd1964e9464e5a612441956914142dd2231e3a6509117a978d9166991721cd72dc4baf4f33d4488fa8e95bf49d2f44e63a474bd3c86396f2b4ed25424d42f4f29ccf55b15)
(br 139
(k 8 12 0x3cc54fd21b390f75b8ad4359e1d4298a3a3b3d5616ead0b7a4c550d1965bbf5432343c455122b5212621067919e6395c569215b494c4245ef0d16657cf6730507949c41985962b59e29e721393c93941b2c41a72cf7ec642250e22a9f3e9154e5361e455a455a263155088321a7e9399e92b8a9ee22a9ccc48a9faa1a3a1c7ea728a9155168e45489019ebe7d3c923394663e9f6589c9f5194349e89cc65fa4e61aa713a8aa1aa10f20f3498a87f0f2830d2974e882aab3948ab59ed3)
(k 8 13 0x32c4989382adc3ca72ab1153c88293d879e5964148ca856ea31565250d50a32af089524798a93927291224415274f9154f547439e596d312a4495a2b58e2559e31cad5595587832c9b8695b55698c7256cf43ca4a1a7eb4d4220c4da7248c3431ccf95a848a9fa48a260a43451e068aab456a5ca3915508434f3214e448e931556b1c4353d3c89cb4d2228495b4d197e88715a4f4fb058ab2e828b21e10d7bb1d566993d4349e869c4d2786a260a4750d5088695685b1e3221aab34c56a1b054886989734c36c14d2ad19e0ca91505561a491828ab33da70d2864212e559a682a244b956829a6ad0fa5ea862a2f4cf282ab34c4a89c9233144c14639a6204bd43512a12525b88334c34e729767c65faa7))))
(br 138
(br 164
(k 8 14 0x504fb10a57912249634892756885244af16e61a745793ab513a67912348bd24b4e5619caf34e734b1227e8fb34e3a2467dadc4ea3ac31177ead5122d451df691adc9c922bd4d94134d2356a8c93a4624f1d246ad4e96a1fa5ea7c5a97ad71f693a471d24830d565e9fb411fa948bd8ba3efb0c694c8d2245c8b987230c32de3a7ebee72f722e17a914e6463f45e8fd5a93a491864e95a7e97a9195c144da5611653987238e849b0d5a0b2ad16e61cad3a256b72568b16ea730dfb2124630e561234ad6efb2d467b0e3a3ecc34752b4e87f8898baccb72d427656c37e84f8fe8b16e4e99eb51ee699274e92767b0d5a256fb1aea2ad495b0c48c9467ab421c9327dee15af78f83fab493c1d2ba59f57a79)
(k 8 13 0x90d0d2b041b0cbd4892b2f4c289256274cf40867bec67b0d7a30e427916a2756e61a5226e7210eb30fa4eadca2a8ea5b0d1209f21d66106876189d5ba2529ae8f73ed07087638c729d3ab312bae8a33de3a7e91d4ad074eb0cb209d5b9863f56a890fb5b9863f56b39408309232927219d3a13a69d2c3392e4ec145aa364e9a72f3085bad4fb1f44f90ec348a257b3116a2b5062b52b57a0e17a610b23f97a9108765887618876397a8328e408915ec1d120ada2a862b6976928ea58b22dd02186832bd074e87521cab56d645154b1af5941945564ac8fa48d2e0ebd3c859a7430d221855e1668341caf4e9644e9a62969d34d0628f0f83af65325))
(br 148
(k 8 12 0x21a5e8837d90712b1961cb42accf156fb156a7638fb29d6e0fb5d43433d072d61a1430c8b88ba1d86d316efb8694914e4fd4741d870d909173ecc396a444da0e26c61a2f1941c598fb41d8641c929e4839857b47418929f65392ab720ec312544898b0d2583af61e122c31862561f199692b22e31d4e087c0e8f0761d56429d1262ccbd2de2e2cc6998e31e5621c97488936baf44b92251d3a4c5497baddf61aeab18e2492b4e8aa6baf424d2246d2351add4e21ca714b539ee7720ca5ce47d9a64854e4ecad86fd)
(br 123
(k 8 14 0x10d18692c84618b730e4a9d10286ad44e8812f64a297251f70d9692515ac39090d0c24fd4349d4b4ec96d279031cb730d230d1871d2b6425a4474ad49e8a795a8ab07dadcb54d934908fb4d9d5fa1fb4716a6185aa6e4626df71d2d20f7230d2d308149d8679a290512ed390ab53b4917a5b98630e92236ab0c2c32f4ee0eaaf22e2447ed250d7dadcbd4d89156ce40bd39a4f253ee3a16e5ec961e45cfb30c204e693c944598749568c71f6b70973c9173ed22bd0bd435223c90ac3968812f50d0bd92a93451ae35cad12631c748330d7496a1a435065252d49496c355a24ccf2dc5b8bd498c6610a324d9e61c9c31a5e3a4b5af695a88e902b74348d91d2444ea9d7a1226ba1c935a87dc747dcbd6f497e8fd07d429fab730c30c8eadd0a2ddfb4908daad8e29d17122fb5b83daac8561c367289)
(br 103
(k 8 11 0xd356b0c2f4c77d919112c761cb4539f645cfb5b895ce49ca2586851a62dcad7d8ad2f60a24aad90820e8f173ec9c8bd44b0e5a910a4bec4ac663a30c1e46144af5061f7695243ca055a0c32545c2b4bd44a32fb05e9e63a464429e506c396892adcc304bd262e1e586ad90a744b61a245455a6921695ed5496c342b68b493c92d25a8e9455ecc4b49275ec949fa8e184a3c0eb30d06b21d0548879a289749c8ea1a851463cc0d4bb4d25124351d15a8ed148184f90681a5cb6324c519474ad20a34d055692f44e3b4915a810ee20b3144af43b90643869ab5193a869946751a6ad1468344c3672b5)
(k 8 13 0x3fc1239fa3669d651944c343ca32524ff2325e984794488e95a7dd248b94b255f7194ed142f56a2d4ad7d849912b50ce3c8a769bee3a1a68cad42d632a70b35a81dd56a316b4b618b530d1769a261b39063b4ca70a769b0e1b2108725df6242774ad4e1f65aa6c5e96a61cad3a3ec959239f95e69a9e7217aa716611d3c923495ebec9c8870977da4e92b54489d18efb29c2728127e9621c9f24e92b50a3538834eb0e32fd25a4b522465211195b97a614e88ca1c9092144ebaab458c716e912428ca754e2f49129c46672969849c8870f2bd96a249090796a329d61849adc28c51502869e56e7510f2b68a2250fae883cc51957456a065a15996a327515d4e69620e5a8986a1c13a7741cf244c96a8b4b44af56b0b))))))))))
(br 126
(br 140
(br 103
(k 8 13 0x776193653cfc619332748fcfe631d27c24c81a668b3287dcc51223b3122e815ab5c4c847da6815392327ab89c4416e28122e8d86b4599a4cd174bc853e4a482a04a9a2699cc5216bae49984bcce3a12e9529da627ea714ed341869a9c950d24aa5c9194ecd1a620ca334e2e91a7c276ff12b2369ce44b8d353867274d34ac763e4e51d8184eccc4ebec3ed174ea0c8e906b565ac40ca69cbeb249ca7918638ef2f0fb1718e19b1f53c8d062d6a32269996c1cdf6899067714682c0daec1)
(br 88
(br 143
(k 7 12 0x4740ce4b98e53a4c9394e9f8ecec7d87da5da663cbc9995e4b8fb638519d43ed8e7b27cab53c8c20d4e15e69ce53d4ed6aff1925c9461068f27c91abc27e969ca8d960979da7d1d182c919a3fd473959851ce4ab99a55a9c4859a19d574bd92970a310a3094667a58b5214af28c679c92e5554d66a7da717)
(br 153
(k 8 12 0x8340c48d1750b248b9176493eb92469790512f2f12e37864a853f17ab9171069f17250a5c498fb4fa9e76d304d4794e2d497324d63ec5a92e2d4866b0f65394e76192b957853ad4c925d262532b4748e9295844391a6e061e51b2bc4083ca4cb2b5081648b29d50adc93927499274389da472741d3e13e64d7c284eb1d11e5087e334b3051428e8a964ca56e2a48314a64a1c1656a10d4226c37a3ca164adc0f259219062723099a5969a7e2ecb)
(k 8 13 0x24d0322ecb24655e2eaf16645d5e273176592353a0c2b8b78189190669c5c93bed9645d235785baaf2f1f73b498d324d4e9f020d079dacd0a1525b9a72f498b9578b50a918c83479671724efb65b247f8fb918a124e5e0cb93bfca094f231272f4f931246fb95c547d94e32e2e31ca791866b4cc732d260d653c8d031f6935b80fb4149b1c7d9420fb499e4aba5ca11f70344adc3ed6e2de2ecb8e8509846d2a450957578a965c5c34d0e5b8a1638cb54bed9329)))
(br 83
(k 8 13 0x11b94a3f3b49acc23e7b9191f7fb1c7d835e52930d7948d799ced1a24698cf449ccd6ab727a94a3e20d3a2468357b0c61a6222b0540a420d325cfa4691f4cc847f93d4ce0a47d3d8ba06722d430b353e24f3d16f2911657c5daeb90871a71748d6a5c95f474b2c8c5793b176188ea468daa4618e69d5b8a31124f986cd166638af27586ff18e30d4630d9b230a361827cceb330cd366c5e3e4cd274acff105a2a9a59e83238a81cd3ab70a948d865bc142952361b3430cb7828c366c74638a921d17668a35bb5e52a12668b8af15f3319b1f91882a2f330ce7fa471f4f8af15f171fe91c7c1432330cb7a58c32dd9b299585bca452e521474b8f8a114a8399c5daec1)
(br 78
(k 8 11 0x99b5c9522a8fb1c224d75b9f64862ecb1960df2b25228a0d2ac30b720a7d9985bcccd790b24649172063eaddae2dc6bc0e6648c639872b0c334d2a9f3244ce5e8bb5e3ec12466492f52d6e16e6b12f5ba4df62dc5bcaca587d8294b35b258625eb524682a5ec335e2a32460967171264bd02b504aa968f8b88f4bd8e45cb1a9641cbc8ba5ec943b0e3e1a66bad4af11720cc9439211930557b0c3e8ce2ca520c2399662e1663a30c4d8d66f08f1ad521cc6b2c9847d6489b24c736bade66a1)
(br 73
(k 8 13 0x61a8c5a986cd04cb4cd75c8699aeb918ec3908d72ccc71a61858eb510e63b0d432f14d40863cbccd508770834cb1d86ff13e95854d029f35d722dc959334ad6f5f25641c974fd4d4235c4f9aeb91579ca9a2a521a0a865e1434147c067b1a648350cbcb1849e0aa1a9a7dff150fb5b8abcc4cb6189f984619c63a1f62dccb45cc49786166d05ae0a998b5d722a42950e82952716485bb5c1e4b73e9864b946276d7325161bc9fbec1ce7ec31928b54c146387d5992b152c961b3449c97186cda492a1bc4b9ae5bbec59a2c5267ec354cbd4329)
(k 7 10 0x25235e83031055ba467fb2c7f8fb5b899b2d3e4bdaeb91fe4bc4fbfd6648cff2ad8e2572948c9ca92b51af4113e4156a2727b1cd53335ba843ed8e6691722e9f22ed75c9922d4519a6598a34f9aeb998812f2f7d8a33362eb31fe378ff43ad54219b1718f2b1564bc5159b1759b242cca34ce5e2cca38bb5d831f))))))
(br 100
(br 98
(br 144
(k 8 12 0xd72dd172068b9178f9dc658876188b30d5e504c3173335bcac4b8c34e932274972bcfa2dd2245cc30de1dd869150c1c8b88b3dd175796e32c9d9feaf30c4b93a30d42b79584bc509230345d75411474be061532f82b0c5cd862ada7173bd24a3a0a286ab2de4632caf0d6b79988f9dc51cee21d422756f2b0ff9f8afa18872ae8f076184b93a30c55b4d431d1162cc40b4d2eb908725e7650916a519622c4394d5e41d861dd6e918bd844891624c9161889abcb7282ab30e462449716f3330dfe0b334d729715e9d0af438cb4b8308cacb45a94659865b8299528b34c5acc643a0c99ab6c357a462f3d)
(k 8 13 0x97c7c5b87dd2542588fb30ec2244a115e3ed565bac6470516e57c4c0d38facd2e578459ef6154861aa47b8a498c29986572eeb0a2e7aaf4887b9dc57a8e15e61957497ba2c6196e57a0455986a9508b30ab18c8322e7aaf15e5592ed358c5c5595e5288b54854b2c22d4a12345cd68b54b0c8b917438c382abc99a064155eb7488cb30cd312b41d872f16e5789161953055093d4ac2de5683ccc4396efb04294297698a965895d4c2448569ae73d57c5d632905b8a958ca45996e558855788b54cf63648e262cc3f8eeab0cb618c35ba44509962c5a627a8532d6697139589ee0814baba919eabc6193d57845b0c6f65aa62e5852b2045790765aa42bd531310230c4badc42942aba483bac283aacc354bde3b41))
(br 92
(k 8 13 0x8b9172ad22891028993d1122be7a912862ef71ee7da668f8d32be2610a8b2cccb13648cd64cd134588fcac3ecf4c623c7d29abc5095e3dc57cf418ccf1f4bb4e2eb11a61a699aa86187d244999868582d246111f8bcf5ee4f4415963585bb2c4992eaf299373314259a3eaa84fb2c4babe7b1758c844899a27a66c6c08b328913ed253dae8d7999872149845d16ab2bc24d5e1ae533ed56912568f8b72bcb20de851f68b98691a4a84285a624d5e292a114d565b8a134d87217b848d5e5bcad3d12b41d6f331a65bbec04d4bc7ca16999620e9588fa167a6357c5d6329)
(k 8 13 0x117065b4e2eb10b11665596f1b7d8b12acb7042b4d6260ace2f290b716ecb35c94ace368982d49121562cb8bd0447e7241c6393a6f0c795a2d1715e1656e1970726d633325e32cb18bc7e4216e16f2f4862e206b77d91d45c2c95293c1d862448daa454c1461a36cd166999164c98616e7332cfb2149ca415660a25322acc12762e275864a5f71f20e49c5b956126b72adf71b94824df6b704d2253220c4d226827daac93b0e3a3ecc30af2acc33bc860a15635ca430cee2de56752740ab4292e630cb5cc7da99cd6e898bbde92a1)))
(br 96
(br 148
(k 8 12 0x4147d98629da657a62950f72269283a840e6a15b90541c7dc0d561471741da6c50b729d124c4d3262fb4a8699dcaf40d7216f233ec1cd4ed36292318b0307726e931741d4220629d6e61a8413c58c0d6efb16253aae1a9111f3ec8f9f682a9d123eccf30caf4c52a41d4218f2345c3b95e63c0d8a276ab18663a8450a7681bee1a83142206c591905207235789b10ea769891a84484a548d42a76189897262c145ea06fb0c639890a9d8631606a15bcac113378b85bb160a1494db3cb710328d6f0d10651c5df6d7)
(k 8 12 0x58a7cd71ee33d6a33df627da67fc6c33da633df618a67cb49986ba259ebd82c4c99a0a8d8c50b94368ecf9688910544ac45b94e4dccd7b230c36995d52d6a7da467fc7c7b881a5426d3eb96790d0a748ae440c54c5d06c55587b90367ae414655ae455a665a5793381b160a0d33b0992e51aaac7c5c8a72e4d223ea719eb910753946c53bd2c679172aaa78fb35a625683d954947c8ba66819529d246aea82a4bdc1cd035b95621cab18e55a95162a54e0775194f4b24652b1c97a2ed74cb154321))
(br 92
(br 144
(br 105
(k 7 12 0x4cbfd234bca4c151311fb0858c7eaa0fa62a6462a069223457a067b1714e19b054ed2f499872b07fa8ecb499560ae8b265174d89326d9e22e9b18a48d177ba8cee578771965083598d2733142a48b1aac5d2e23449a8450c8c57943172929dc154e91)
(k 8 15 0xff0a3b2c99b5d265bca46bc5ca3a2e147176baac9495e32cb727cd70656b936cf4b986146c5122ab13e978bcb45395e29ccf3dd2e2c4a75085b95532d36cf29c15e65c5ccfaaa5c5899e53aac51d43b0a85222ca7b9dc8a9629b15e30cab2bdee20665a2cc36794e2ad633d4f8b718aaf15ef730c25d5e0c32be524cc5542a795c8c5192e499665b95e9881fe2f153169224c49abc58d319994eb714ec395849ca4156499f692a1c54b10f649b14262aaccd26555624c499d5499d254e147174cc1ccde49a9d8ab70ee14e8ba67494db3c142a795a0e3dc293653dcdec53bb0d22077a1b3c959434acc2f70508df334c5361967f24e0e95c542be5683ac53e45445b14cf3dc2bc9949cac28e9395a9c62c5daf05))
(br 152
(k 8 12 0xfb34c5393267c8c699ff150bd32e662dccf8985251669ccd2f8ac143dd424b8f724d6a29cb4a0a1f69797a4da620aa7618fb1058aa46971ee3ed0553962595bcac46da64adf609367ad489bec2aa978da26d397862a2aa12d4d37f896d1c29e3f130f7b1c6e4618b2d1862de66bd14e4cd6e29cb767c4c5488526c61c1c5bcae9258d7b1582a44969f61124b51f32e7acf19650ac4f791865ac45e996cf051a565af719f1329228f495085ba0f635e9531f74765c560a9f23e7b849bdca37d889bee5e049d1e5749044d262a2d59e62c4e0ad7)
(k 8 13 0x1a7170d38bcf51f06f2de2e8fa8434d053dd169d8b73ec578955bc143787949b4d6234c49b0ca72bc8d95eb71262556e61923578668c23ca4da66750cac3de2a8b8968cb2be47179e8fb12da5c5e3e22eab3ec54d4b8bb4e1a2accf22a82c8d171f68bade6e14f3d14f6124696aac8fb4c659566191519d9e5383c9ef154356efb292a18b762845b3ca7292b77dc14b689bae8c51567f16e3ba4c82a9e921862dcdec524c82a9c30cde49bdec2a1a392332c8b926d30a750b0c1eea191891b160a162499e48b2c2f746df6b795a442adee8288baac519564352640c9328d6efb2065797aa4c15220f79b8829ee9395c551b18a53c5d42d7)))
(br 88
(br 148
(k 8 13 0xc51174a8af62cac2550d3168e3163a2f62e18a988f3479185ecc50d11220e8e41e3ac5a0aac4ac9dcc63a18b1545d0632c8dcf4458cb7bc3432d164ae36c5a08cb1361064894d970d272474914f4a6245394751295b14f2fb23e6592a2832b25662136449e61a27a435127905d32e0f1d1129e825a7a8532e0f471169d93bb4cad8ad3196539f62dd3b2765ea246396e5ec8c1f5234184996f338ea56cb98843a7a9c91265d1c41e3a9593d4e4890f269b2e8e930894b891474f2b727a5853da3857adc5ba9e572362c142dd4634e0e4d883cc44598e57c350634c699370d9c8b7206499a707032cc3074996f318e85b90550526c7097499472950ed314eaf0d349a4624d235bcc656a1)
(k 7 10 0x34c69b2c6399e55867c7ccb4f5a60decb82a54a08a732c67a6e470d2568183c94d5e0af41c8d1d5581e96449a6445e3e4f6763fd17659e5a618e5ba064e4a9578932a5972b1970782b14505331fe91a9e7225e91b4c41926c74c81e4fa1fe91b2d1622d1751ce4994d898947aaa660ea1))
(k 8 11 0xb332cc329d413fc678cf658c72bd4f2323a8b90d2dd0316eaf32e4632e0a952061ed5e1bd9623683c75170ea2bc8b9dd072315e2bc936b86bc6d173ba7a83d05562bc93244988a730ca1a93738e8af489dc65c1c6589157881926659bd872b82b145b8b70c7498b77b8cb35cab62d04de1eeb7156c58b893126cb093658936b8a0b5d56c5458c71eeb70695bc8d4e3dd0718a7b931525558385ba744e95ea73165705147629ee51ca795c8d86a1))))))
(br 130
(br 100
(br 144
(br 98
(k 7 11 0x156931610ef498e8b32e65a972bc4b8b332c59956d34a9b415d3ea4ca15b8b09611deba6d07728f2bae9f55e910c33b849b0e9a25ca4abcaea2e17586778eaa41856e57861abc25cfa2845095e6b30ade561cc43b0c930999856ecb2be0e4eccb0f64950769aac8babc50cc2494e62452581adcee9d0b79992761893d1d2d9288ba661852761a763a065966aaa4a74faad)
(k 8 14 0x49e4acb2bc619965ba54838cd5663230ccb93a84a48b731c499645bc95193086193e63c9431d4231e061647d65d564ead05796f3318e5ba5e83a4ec313a16e7d2744eaa4cda4a4d424b45996ecd5cca428f2b5097255421469b3573490859d997318b840d6e579f4952aaa4ab44fc298d64da2d9a6995eb912b20c95a2d8e555192755ea11425c84eab4b9a4a3227662cb99ac42bc4ec64b32320e69d92a6cfa093598935b92c2755628681a756e774a8a1aacb730c59a2e61d6c464c23ba2d424c48bd8461c1c137335bb3572152669d4b124ca198e31caaade66274cd929ed5b0b117968a1b0d175685493a771623c93a54ab44b92215e6193422d627d42ae69231cb732c5b9971709a284b93a9274eb0e62f7))
(br 148
(k 7 11 0x2e4a10da3163a9ea4462a7a126a1315312c63aa914212ab10af2de662ddf64ad86a1a2a7461861a544aae45b8838dac357b15225245260f332924893ac350cb426d6e5993358849b4cb30165174958abab75c83788b58b1cb3032a4c9d54b0d42cd0e22dcab206b344858b1cc3037c0e16b30fb30d0a96a06b74a8cd1562666128aaebed6e5749520ea961a7542c1)
(br 140
(k 7 9 0xaf3586b24df6852d42aea4a145493acb2be2f45142186a16681ed865ba858222ecb152b7047aa47f392726389f69b3457b05633307b26f574e87b55d52162af1631d2aeb52622b54219562a99c89d60939126b30b128526c70a13bb0c2749b819394cd3f49add9b0b)
(br 152
(k 8 14 0xc332c61a8423d96b51961264b4c142a54cb9e850aa4cd7dadc1a71d9c834e3b397d8cb5a863966a124d9a069d5e2e852d44e9525ab2e7a2e4a12269331c42926d313a23d6a54b2e66b113d48952224930fa915a9821dc39a444956e7b4e8b3224b918e61a8459899a4d6f3b668cd08bb5d5626d6e59a24598971bd6e293071dd86a122e2dd9a5a922b918612e3aa449d559661868525d6e9596c2c5592d5a823ab19ca1445eae9d23a9eaa45bb0430d6f2d4a92d11730e5a9109f619a6b50935bb35721f6c722e475f6b712d48982549074e99ac3508b72c40fb693ed6e9d11eb511ea965bdc5b8939a46d06f45d2eb74e861cad1d4f552c5)
(k 8 15 0x932dc6395e19ab92b53d0fa66c956f5719a650b72be4a7b12a0fa479aeab4493d5ca441673d44b045498230d9a1dc611868945a848b8b76687d986cd5688bb34ad2444750a548c366a86922a42dd2a2bd729115ec19ebdc1f45998ecd5089122e7bcac2ddf60d37bd262e24cd399b357231cd345cfb568892927d2e41f4b3459a69316a2e42253e5a9f5a6cb1160fa6b98c8b8babe7ab1056a84b15481f51d49942b703b8f63a4f55d3e96136abd22c5)))))
(br 96
(br 140
(k 7 11 0x5bcacd71035b943331ae2dcb335d032be7a31cb72be66b110720cd79d9395782dd9b2b35e5219b390cd4f9865bd5c5baaa4e61a66a84af99a9c338cd5b93d434cd5895706543acc50972af0b957942b73a8a12bd3f55d4e2aea72bca14849bc0daf0b1062672703d9d53aa9959ae436724e49f35d3320d9a15799cac4cd73391424f8b551b5e06cf)
(br 148
(br 91
(k 8 14 0x1251f69514eb91124ab145ea844494e5c86b4c4fb4a90362933274bd50cacaaa4a15e959e88920657a54b915e48cfb968fb22e06c509d3b91283a868e15e81a54a70618e6a94ea86567518a17a81c944a85e9cd42284bd4dcccde19e629dc0cb3962abc23d554a9722c61a1e46562c0d1622450a75860ef0d53886cec99af462cb4aa96221a7b22d8a22c9b9987b22d9f037da445098a44877334bd538a161859b141b4cd4486d62c94c33cc3c2bd16314a118a799294e28462cb4519364588b67c0df6d7)
(br 145
(k 7 11 0xce9b1463dd0633b3c2f477519722747b90633b3c7750b0c588776284a943257babc43441b3d42578a324a7b142671f6835ea9c4e64a106495229505341b14a1b081c57b252853629c92a54c511ea195b1c6384343898a50d74f6af92850a6c50a8df62bca10de19a8924ea13daf54ed7)
(k 8 12 0x6b9ec284c545869ced4e8709da9d0eab1423eca748850bec50a9d06142a76bb3c47883868cf21e9d19e43d07618b36bb3487c354235c20ea761c3d7a1af0b12231d066bb3e066f0a711653a1e162ba5e88350a9cfb5584cd428b29cfb6788790669a9c7b8bd538a787aac41c5e8cd50cad0fbbb0c92a7a4c53d879af0b146539565097acf2590f0cd2e64219a5ea9c50bde1ec325a4ae06cf17283a7a4950f35d0750859cdcc735e070b37d6428cc72065e98ab30a962abc5990669a9d0e3ecb9284a7089899214b60e7520e899131630386a0c25ac5a0a4a53c3d561ae9b28c40d06ab11320c89906cd43542494a15ea9d9f47)))
(br 144
(k 7 13 0xa914e54a742761640d9e48a62951ae135ee678069335064d4c8ef3b5385399448abc4c9370358c3429c3d8d7379323354e4d1d616435ee40c668cd9c953656795f4cd0721e9593f92895b3eaaa94ea8435c2859a41e1aa71d6162ca9dc35ee4ccc318699cb461c0d9eb90d35396e2e55626455946b99686ba8c86a9c3b90683aac1dd464cca739add42116b92a55e1224b50d5ca2c63a6606c5)
(br 156
(br 98
(k 7 12 0xaf5c8b32bcd2106379566936d744dd313b8af14e579b6574d1665588b5b891a2e3d57cf420d4e51d5629cab2dcee0e6b750851cef255792581c3448d4728ed30911a469a264a8bb3d462166f5994724a8bc2d5e1130b565230ee5093244d1c86ae556224fb4c49da448990da0859d1d0b8b90d7dae56f2d)
(br 134
(k 7 10 0x15799a9c106a78bbdc2af174dcee2af174cd36cf0d7858777b877679842be2e2bd277b85e90a9b254b9679572bd4f3d1475e85ea6c1fc8327a6f5ecc62e0caa7254b393ac451c4ee8f170b3a3c9d62125a3c4d27083a3c5d9e2ae9dc5c9dc9dee4b451d072506d488a355d0717858bd4ecaba06cf206c310a5ea76818a12f50348ade6689)
(k 8 13 0x96c2ccf25a5ea44538cf96828cb748b3e0620c27ca72dcb3335e87b9e55f3d276968a7106cf2c57b3113b669172548bc2e5a22691a9c59c5c539868bb3c5a94e29d8651d538bc2c4d94e5bccd7a21703234368a32acb72ce172d3343dccf4d8694c4cd53966bd9285b94e5d08367cb433d0699a4f030a72de66bd9ea243365626c8919b25858cd0c366c95ee22e4acb4cd10699af44ce268bd544697a66c959ea119a5942565b791f71345c2850395937336788d08ba6d9e5bb35ee44c96c5c96cc61648d1714e44d6e81ccc5a87f8b9ee53abe7ab9)))
(k 8 13 0x43430cb79e887a9e1aa90a99e99a33c678b733e8f7586a245b8ab30c99add4e67ae4436ea256a9a2854a7444c346191767b36aea11723143990d42869a9cb72cd9a8921ab9256a9ba8c522e45e1f3d18a4492a20d0f54a745396e59b36d33b053ccc87c2d3213e6518e831064fa6c8599e20d3aa1549471070b49c67a173f1364f92b5389f19c911cd6f3324e67a1626c9f28e30e56a713e488ce39ade677519e919578b8cf2dc5b8ce41a9e5648c9196f134f8a742e1f4544af4214cd5b8b70895b98f4743c4493626d32d78586ba8ca3acc31e8eab15650972b7628c524635e263164e1ecc327ca32dd9a8909f16e9b99ae59f2d)))))
(br 92
(br 144
(br 102
(k 7 12 0xb7099b0b5c45d3e6b87f8d737a2d962653312e5996e6ba2d27151335b9af0b13e24dae32c42adcd70fe49a8e673792e9f84f90737b2cb745ac4216936b96e26693284499be7ea709b3a92932891d262e2469fd254e4fc8187b50a2c56cb666cf13232c975894e12f1525686ca49da9c53ccd2614e99a4d9ed3)
(k 8 13 0x1193145b8f74cd26b13c895bdc95a33151196bac50a4a41a66f629dc618b15b94e3dd2e6989f3fcb724d5f2bae9f43dccf9593e5484ce7ea92bcea257198a98a33cc5057b1523610af62d0c29ccfaa8b7276a72c2af62caeba8d133838af43c5ba2e61a44d78582352273184959ae488c297122878b7958936ba15ee25cb0a459e11b4b28c35cde970c345ec29162cb44f88b2bcea3c893186f726eada86c54890b13e85986f70519bd164c81bed69161b16e64cc99a7cd78c869bdca72dc9f16e42ed6914d845926b729c2151a3c956af093618930e649adcaba3a4499a7c29d6e29e8e3dd870f83c34679032bc57aa4ea2bc4b95f0b20665a5a40ccb4b666cf12d86bdcc220697245621a74915e1e6927d08b5b8b725d96216919fca757d0c293173cb5e2aad))
(br 140
(k 8 13 0x8115e14ed32be2eb114f3321a2050d578af22d176bc2c1a7331335b94e57c2ccf9c845b3d3e0d32be674156aa46b857966819ca6615f5729cad35e164c46592635d168121aa167ad4408d32bd4e2bd6e5342bd1a8133881162409f6560a096279a492b579f4505528d4f879214b5246af1374ad233ed25ae1a616a9329d5e8106147aa55b1516e22cd353849d3f4994ed79489313e49a8491a6e4b891ce516256fb4ccf2b116e5689396f414faa62a2dcad13245b5e1613e4552949a66a127e99c0c4a54225c8b58d259ecd)
(br 148
(br 102
(k 7 10 0xb1659ae17a6f53c8d0b2562661e19c33a9d664ad0f435a62924c90b53d848991397a166f1ee9f8f2b16ba4c9991348c4cd2691a2d3f122d353b3c18495aa420c3448d268211649a56a92c41bd524da466612691091a49bd4eb7)
(k 8 12 0xa11562f44bc356e2f4879af0d49d0415b83c34a18790d284116af9e90f5e8754f61ab19ca141ae791af2da492b186ba0a12dd2e57caca0a630f0f257b5d7b150f7678a15396e29c50a34136a19cc34ea0b71969337d0420ed32bd261eea15ba9c24c5eaae6f538a14356ec387aa489a1a30c8b14ed32be1e34caf2276118a2ba8b57cf4618d72dcd31268596eafaaa7abd15e8586f6184d96c99c2c6195f37499034dc61a670b5bc367225641cb245d245251657d745488b2beba8d19e6b850d25ee578c51f56ebd8a9614f46b8d7558fb22d9e1f69333cc55b964175af49266619f6951ae5596e4ca66618b77daf45589b41d261dd076185f26c99c2c3ba0ec518699a8289186935bc365a91))
(br 138
(k 7 11 0x91499970711f2b10254a34549973d136839472dc9395841c9b4735d2b429221398ba8cb5136519fe49b4c4b93e4db3c42922b740cb42d4d74f89b678815b883a7cd70631ee5624536cf5089b2a499a262c6574949827e0e958b71be2f4911ea965b343f8d7244de1267f1ae6fb592b13f0731883a56cd26661a445188922e7f33c936686798cc348d8cce41d330b728d22c5969174ac83c3da6bd)
(k 8 13 0x91a2f634fc9e8894f61a8b27a86bdc2067a4348ba05ee2059e1175e99d62d30ea95a1e6b93916f2b16e2ada661c3c3ed56d77b9494cd9f2d058cd399a167a12642a249b4f61a45c5b9a7335e9233ec49956d30b6b726ec3044ade2e61c2c99b3c23d8630d6e2f546c596a4410a8922e9b8690b4cc48b157a45c5b9964589332dee69cce7a4fcd320e8d27e69af68aa913b1a6939e89121ea725ad78596d1973d4344090f65a9345126216924084bc3c9f35e1b2d7b896c8d1312d2269332e7a95ccc2730d4484bcb6574967ad40ce6ba4c45a7d421168922e9b11759c1cde1175e9966f24da612e53b4cb799826d1743cde49b4c37926cb1338b8a4a1646b77b80bd4da4666b735e161ae891af134ac1eefb918fb2d6260def74b440962d38bd2427d7a95ccd9ecd)))))
(br 88
(br 140
(br 102
(k 7 12 0x10b10b599ae44d1d35c9fa668367a850309f99b2c4ce7642cc7133a4b3d4235e060de4fccd97232924dd2fa089bb2e7220d0367bfc9990b13733818b53ed290219653616d3e21a7dab5164eccd96b71fe54e4e9594155e5e10ecb106c715ab71a6a7998a714e978795bc7497a0c8aa4e0f36b9fb5e5223a56adc8eb1c53b5e1693)
(k 8 13 0x2669593d6b9f49385b9af3d9f8cb2af3d99c7449c4198596858cb67881a4e30b2e660cb67cac9e92740cfb1d5a845d964ad2a9d0cbb5aae32eaa4ac7553450a75b9962de1a11722ca78e8fab78593f22caf15e69b2e7a13b32e630d16e658da32d1245ca716f3342cca1968b196d32bd2b1d54829e167d0a79993f55e171d0439995785c3411629da64d44824d4ed33ecf56b3915a4c59613b315b8ad28a1e4fab78589d32d0367c84328fb1a657cf42bd6f2b1a657a7c6798e5a889add2357b5cfa4f46399e5b93e6b9f53a22c24ccb459a66d1f65b9967927aa2a755b15))
(br 144
(br 86
(k 7 10 0x267553eb2c1a517b0899a4ccbaa94729c6990332cf33386ce43361a1aecd50886b1e0613b1d1a6cd6589d2446bb3526990694b8591a54622e690ff27da6519f4f22671525ca333d3a16e9313245c0d2245c264a74189327d1729da74727e27c9729da73333d9b49)
(k 8 14 0xb326c09f669643dcde69a660e33536cb12b9d89d2a46f34d969527225285aa85199e85a48a3146cb0799588383b1cfa4ac25c349172b67d253a08b65a644fc8b9c88b94d5499a7e12e24d8e539172b28f072591748c339954629c28e469b1959f4966a842a662139b0869a4cafa4a46ba12b499e432c932be575d3e8911e42bc49a4453aa69229c3c92299b09942dd262a5962a55f2b0a965c1e3ac512a419221af0b48cff244cd4c8af214913354e15e20ca324dee99272246523dcaf245336132850adc4cd96cf4d831d0a66a84258c293a4c245fea3abc52e825068e99b2e0f0d))
(k 8 14 0x9ea1a2a5155e889434a166a1c2851608b66a854ecf27222552314898aa0eab066af5a66b996143073142f942489ae87af5562ccc7858cd19a8327a1f45eb361b3935d9e34cc71155e99ab332c519334d886912cd53b3c2754217ca143d7a31e06aba39bc1131d6289dc75478685e8dac51a665c361e32c639973312aa9a2848a3ac50d37d83eb15173d1474ed062263a428579a6c548c36722f44ea8435d1222c45db4fa1a6579947d8e8488f3615243c95e69d1d7ac58a86986d6ba2498883474454f2d7a4a84328d74d8a722cd31ee3cb5d130d66a4c7d85eb14678de50b36c20bd48b147dcf6732312a508b0a447d4744595f3d112224fa14e3ea4caf40d230d9c84e8798ed2424d125758a6d8a89332d3d09d2be7a9511248857c7491aec35521f47b9333c90345c359ab7)))
(br 140
(br 80
(br 138
(k 7 11 0x18e548959aec745861a9d5e8d1450b795d26da0b795dc449d8721a69f416a45952c3152b74488b4985a9867967ab45a9450fb4d618755b849d2f3ed35ae0cf3eccc99a57450fb30cd23ed355a9d0f233d162cca733867ad44790e3398e19d4ec395893a0e53b0c97acd3e19eb56b84cd3ecb13eb312719d3e1e50ec308761a7421c8361b3c9093749c864da4d5acd)
(k 8 12 0x30cb705d2bd865baa45bad461b346585d6187dab56e2b64220c53906c30876198ead66a74958b712a2ea4e3a16f1d4e8a712f41a4c49acc41a460df3f49d2b48d4e2566720d26c366ca42a55a22e53adcc313a27502b50b730d3aa98e8ab94ec316e4750d61a1486863a4cb7436ae4fd4eb59c83c9d4a718457a7e4e53f53b0c53b1c569ae9d90835d26c713f3792f4fd26b313a06763d5d264fd4ec366c2c0759cc34a2c74999f6618c39fab55216e54cac30d2a54c7440952ad13335d6e45d335688720c65cad87214e8409532b4743394d4591d5367f395a82b4839f89f4e6f228c2c99ca4952790ee4fa2d124746720e5219c4fcb28310e49ab53ac30c221c9344ad59acf))
(k 8 12 0x59c548ea248a89d454cf34ab48e99a126cd09f2dd9644d26ad8a88a88599adc5ba533f13e61863cecc349b4c7f92b0d73361abd4f4122a22cd39c89d16ea719e474833358e33ca7618c3256a75ba4eae2cc9fa72b714e4eb1e760c327cb799a742de564fc548e837d5e664eb3d973127e6995e25434cb2ad4e859ab62a29cb733429d86830b730c9329e1a59ab61613f9593f56a4c0f2c356c0c568594eb2d9f21))
(br 98
(k 8 12 0x15e53c742658f0d131868554c506878a1ad661c352214e1d5864316b9d92353b1c50e4697a0622c97bdc45955966f8e80f30da3d64579a62bca316b9cb0e1a910de6194745e9232d6b9b885b0e871db99dca6861926594c53a32c49b3c49b1ca72bc53b0e3b2b10d498a1d654d6195947486a455e30c474b29365c1c22cf64392615e7b21c9fa4c820f349093aaa763a142c334c1b50e48cf6af15e6988333caf0be3b94ed39fa4d22ad)
(br 86
(k 7 14 0x1265b9843d986919265ba750b0d313aa161a0622e95a7596cf0c3859ee30d9e31cb730ca31867f29c931a6cf19e798a87708724d86cf4ed24859ee3dcd3678d3668d3284267276199e690c79999e418cf69b353b250b730e162b2c37b869b0d9e34d9a0af639870b186f720665b3cc30d)
(k 8 14 0x5793659a744690b33cda32ccf3492216e59a4caf32c694e92b4ec7b8834eb2e629507ba7f2511657d551a0c33a88b29c4594f1532d2467861a2c5596e61abe53558e84dccc832dcb3256c34fc41d244ccc3838c33d85b987075381ce66b718e539335bb0c5b986cf95d548390787a5630ccb41c953a095b3d868b126257654a54e256c367cfc4ad8620ec341a759aa1216142b732dee2dc7bb0c5b99e42ccf159a1ad6f761a8467b2c5793b388c7186af50a9cee0934c89353b1c49b2c53b3d360a492a509d586f70af3ac2c52616618509d4a75b8a0a1f5b5543bd254749ca60f0d))))))))
(br 96
(br 148
(br 107
(k 6 9 0xaf0e64dadca319e29c67a8cb10a79dd2c8599e53b3507190b325aa38b8a39187928cb129d6f0f14e1ed462f4a76784d94e4f2a4678368f29b58c0c81a8d6efb)
(k 8 13 0x11748c48cfa528c366a42a7206284d23e92140d4a4dca766b3c3e8c7509a67d8d331cfb3791722e9db4e6b3908720e3dabcc720ec309b51b3d4220eb133c8926c4c8d29894ac5242a5a9c14f2144cf73d94683a855627296a06ab1eec32664eeba9ca5a81b3df74718a29523246c70a36294eb7043d1d12c350850bdc2de72143397ba24b1085a0927aa90750a9d561eeab30c509165194e40d624cd397baddf62acc323e286661dca193a76a714e45d362f453ceed73969a445598622eaf08350aac3ecf651adc5797250b0dee22e4396eb358843acc8babc5191352d122af173ee7a2ccd340e0eab0ee37892d2c51966819bc42a068b3c829b03a3a768b08b81946777dadd8a162ab16e3d8dea1087698a120e8511eb35591f61914a58b728d7a9dbed4f0f))
(br 140
(k 8 12 0xa3618cd8ba7c28e2ed706690e9b265af0b09dc84cd4f9ae254cd8b8ff25458e2e7fa8d2113e69906cd8f94b55c33506d785852d5741b5c46d3e15e3e86b42d35af231065251f102839c8af6b93b2be1f179ea9c06357ce62e2bca7859171176995f330d366c7d3e55caf878fb29c579073347c2be668fc5c11eb5d254d55d070b6bac466a2e29ca3284284a7a6aaf0b9c92724e9689e96266d5ca39cc5d3e20ca32669196c919dc48d6e51c0daecf)
(br 156
(k 8 14 0x3ecd31845199a89a242ccd3a58a12bc775188989b142bd5620c8926d6a4edf669ac422689136b15a84eca644a9c58a6da7330c39b851a2441946b15a88f1e4b1296abc4cb1a26a35589aa8da71f1a6ab8de43cfb34d57292ab9bd4e4dc4fd4d576785894e67ad4fb10a136cf5eb4ed649d13a384dad455b14cf21e7da9d6f3d08914c9b4888f418b9a8cc320e1e2dc5ba853b7d82936b5394ca9a8da6f727a16e9b588a731cd722eb7448b720c448b79ead420c61b34f744a866e18e5b8b74d9468922e3368e3156ea126aa385ba2522ab96c2c7d9a630cd38f8b5858fb34d621a71f1f669ac53eff)
(k 8 12 0x45d234b444a7a224c7859ee2d44dd256222ed36293f44c9f8ab89da52da3a44b2923449239e899b4c69af5623eca3cb49ea8f23678fb7ba7c4f96e4d946334afcf45eac45ba3696b3c16f2d67963177d8f719f3d1ee28d9e85a2413c8544ac56ad72ae96841af52d9193d588b727b17629ef0f1226b8c518a4fb4dfe31cd70a1b2936292ab9ea9c518a15392729d3e6bb3c4f54e4dac45292229e1e6bb164721))))
(br 140
(br 88
(br 144
(k 5 8 0x27a67a9caf89da9441b36c3331235383cb1ca513eb927e69b3682ff13b4fd4e4ee670b)
(k 8 13 0x93a668b34c8194249893368d74291d45cfc4a5176593e49c93cec6589369ccd3f8e91b6baa4a590b4a67619eb53ee7e24cfb21f179e91748d3d5244fcd435d3632cd34f96e591066bca485a4632ccf9a867a0cd794d866679123b1a1e266af6b92324632d5a87a2c48e8299abc25c9f91a52d330857c3c57b5d521239ea6ab50d791bec6ba1694ccc878a5ac6d79191f7fd04f3150d3668792bcd38f849da665ccc69c7d3e16b1f5583c9f7335b9332668b4fcd3678b52831520669b3c5994663a825a95e2774169c7dfe22c53aaed31a6cb1537fabc1428b6796e1068b658cb16ab75784295e531354f8decb69ccc5994657851ad4519728514e4f92ecd69c7e2e15e368f3331ae5b98e8526231cb78eaa4554435b881addaeb508324ca38f88ba5c839d87922e999068babb361739))
(br 80
(k 8 14 0x14b0892158629c224a751b0dfe28c898bc7ccf42c8590b3ed173ccb421c505fe9187fa24a5cb62ea38f822f398fa8d9e2dc2de72aca1c2267e41a725665aa385ad44cd4e26723678ad2664fd867585c844dd46a594115b270f22d4976995e418cf56cddfe2b64620d2126e99ab617150ad63845e3e85a1c9f598ff48c1cd1e21d471f0879fc2d8630ca0bfd151870b0b341a1e43d87294994110e3d9264fcec8e8c730c8bace3e4e6168924648e83150b330e3a30e1f2953824ca344ad4c309fc75395aa0c8ba7c2668bd248ba167fce5128aab59ecd)
(k 8 12 0xcf42e7699b351510b476728aa0424c891ff4b8f86ba1c9f1a6c31fe94a4c4cd294992330d1b34e3ea766852d636bc8c4dd1f66bfe2b410b75399e29ccf16ecd9d9392531508db1e76cd4984ab3d973115a6b8afc6e668a861ab4d76786199a8aa3ea715acf7f84aadca7186832b266ab4d785c8422ea35399e8590b96835c9f35cf445e3e0de7585a8d6a33d332671742c94c3c67a2a9f22e4b96a5184ca5c67ad59ad798851c7c4f92646cd34e54ecd1ae3c9235190332c9366c56824cc6bc54cf13947e825399eff067a5c4ba9d5a6bc2e42b9)))
(br 144
(br 92
(k 8 16 0xa96193683a841ef413b9368382be274129c44e827726c57c1e8eab10761b4c2dca1a8eb5a0ec350849adca726c81c1d5624cb5b0da69107755b5c5794e9d96b558a75b98614eb73b8a09a75b83c3c6b8ab489870b1326794126c3a8c70750877276911154996267ab5a6ff2661af4d1564bac443cab5b92e6bb168228cb719e9f6185594c46cec4b91aaf538579225761e6bb146192e69b3c5093e28d2287a9cee27c53c6d3625cab234a69e50b1a6cf27657a9c65ac55b23)
(br 84
(k 8 12 0x2dcc3186cf0c3628c367bfc3dcde45847e733f2bcf728e565ee49c1d872909b41d329287b245076181dd0762a643db0e3a10750a445196ed7061a85ee284af46c49c1d8b1da0aac32e8e6194e2bc53ceca0aac57b0d8a14eb716ecb142c37b8658cb9da4c9ea0eab14eb720ec394c3c18aa58d8cb578b71626299ecb458af1964dac45798e6b94755b16821064db1c45936cf2dc5886f6289713e8b26d9ecb99895156c511aad19e252c533ceea1618cf0cf4b91b3b0f661abc5796e33d293ba854f230f74cd8631445bdca79d91b4cd3b6788b14f3b33c518a1b5887a4e0ec39484fb2c6189799b143b942cf1464fe36a7918c730c45907a0ac4a095a4ce3ac523a56b3dfed3)
(k 8 13 0x13b1169994eb733d0b045ab67220e8b1e4af4cbfc9da166787d29c8b5bca431ccf4c94e27681c74c7a0aac35ccf8d8f215567a9cd7428798187914c4c9949b579962bc2990356b1c4c9161a50a3cb3d56214999e4cd26c25d320c2c7458f2ad50c8c11653ab67220f474c856a6646142b71466596e6541e530f133196f74f6764ed9e29caf266a1266cb9193315a2460f410ad9d831cb23cab683397f84594f3b48c50b3e52d3)))
(br 92
(br 148
(k 8 14 0x791413cc54cd28226d0750aa45b87944cf7559a615eab11737b4d622bcd32a442dee8b96e9b50ce47b889588b7508ad9ef0720ea1969312c4a09ef078a865a341de264ec777b8939ea0f4115e83a855234d231ec69a4c2c4f2b766c3c504b10f2a38a88d2269e824cdeab7bd055228258a5d9ad706292653adc9ca5a4e5eec3508934b8519bc3c94eb716e938783dd8628d27396992d0fb5b9e44b56e9708b3de82206b7454f222c6f17a49b5cc396aac30cab24e72d344849aacd343c69b34619ee45d5e45cc3878c345da739156a0862ade2e61cb67a22ab734c5096e264a7559a75722e5795629c5acdf17698999bc8b29cfb5bce5361872d2ac1e4f74b52661c3e0e91)
(k 8 13 0x10f34c85a44859eea94b4b519e85b351512e559a62891a96833d9a51b5d6a3ed0f11748b4c54a344b94612ed7428d325d9a22eab48cb48599e7ba8e8792219ecd28daeb5cba2454a1e19ad713e6bcb48bc3d2e13b55e2ea945448cb5561578bce455e2f0f6981ad1e571af331267fd5c9689f24d9a7bcec67b2d6b3d07ba85526696a4b4ff153969a7179c891aa4b54f96312d8bce48ba46cb22ed348a6c668a12d4ab34d224fa1f07))
(k 8 14 0xd740cf7a0aaca1065b5deefb11733e3ad316e2dc5e328b744a0f0f0651e4a111626c93578c77bd0556314cb2dc2de2f3d0795ba261e2446798e2cc9b5b8cf136b78194216e65659e481a7632cb7548b716ecb48a2c5b9421614899596f77d853aac37c5ccf2769326a49a3a1948934a1432ca7258ba378654995647caf26a37af4cb8ba45a739091a088b065658915b9e5f61e5420f73ed04a1103285160cacb7bbec1a62ed39c8af28240cbd08751b2c24d5251addf6796b85b9a6891a6a0c1e1f1503c9164b33d2321667a4683508539948941c9728465bdc599e61e48c99942cf1664e53650c5c9e9364eca648ccf24d4683a9da6cd))))))))))
(br 107
(br 140
(br 103
(br 84
(br 83
(k 7 12 0x112469bc8f0f34091a6b06f588fd2c4799ad0243a6c908b528511669112844bc8450a22cd9989bc85e68b12e2688ba7eb14489fad50e04ceb33f5aa1c27b3f7dac422d6a4bb3622484a99098bac596731f22d4977e891c244391b3f10246c5e3e8895345c5a91a8b658f3102f950a8c30509879274f851a423e59b2710e425470f45825de72144c60b36562842da3447bee7e93)
(br 138
(k 7 12 0x9717250a3428cbb5693650a1c3b4f95092625c9357d9c26e4deaf23869099a8a132d512bdf26313b19723868ed3edf29f11e2128f6592950c2061323212f34d9250ad4e8f3a8bb4fb15797c25272b1262e4cb4b96a8484eea2fb2d61f03136388651c596276a4996f113647a058a26a7ccbc1c52681b3425efd33667215c85cbe45cbb5428b)
(br 149
(k 7 11 0x22d2519ab516a79c3418c938788eccc90c9606f122e484f192be44fc91d45332994927e5468699c44c64fe0619b3f27f2f49bec5965e45e1a43c58d5d339a82dce2931260d693a8cbc25d1247ac63b090ee2e6223cd4225eabc251f2853644d092ae9b2268f5d93910f438979e6b93c8fb66d452118af126a3c45ca349797c2526ed)
(br 50
(k 8 12 0x9ecfc4fc3ed63518ea7a24c9ea2d9b0316a4cd964ed33243377984eea24ed9a7132df70d1333eeea0fb569e432e2ea3a88499173d2b6422dd1106f9ecccfb66be443c65c0e9a49445a06b53ee7a12628d170f22efb14638a4a22d97038ebc446c45c0c47cfd6a116f940c16cab38a6f3f25f219993f7d8a9cf435a23555362efd02059649a2f4d9792140d179980f247c8e1b5122f4d9b87ea9a9329b1724247eb29291fa6c8c58c767e15e8d116498c146d64b298a990c244aca812c66b09)
(k 8 13 0xf91130d40c1be6615b11434fd5a8fd768b51bc26a5e13491462b4d20c645a6cad57876be5433715a08145c0d432508b21a4f606889ccf221673669233cd0335ae4276064cdf24ccb5868b57e9234d52f84b2c1e68b5c8f31163c4fb25e5e44d239fd24ee28c9fad44d8b94fdfb331471727e25c9b62972ed09726e4648c40a473751c263e1f6b926c971f62a29fbed5a870cd03ab34e3335ca2c2adda7d8fb9187114b492e66651a2689888919e69b15a38972972348da861c66679a2d5e27c9b09e9e5f65aa12892667d9214d612971463ecf19ea428b65851bc4a589b4f67efb29a45cfb1bca1a6651a2e7a76be5424f)))))
(br 124
(k 8 13 0x8157bc428de2891fa57857bf4788d26d5da64788795b8ed08b4bcb4a58f315079408aaf157a84908ed2232d15976c84f2ad12e0da972428b242544c2af8a88d1024c88146abc0cb17503219988fcbdda977eae49088b8ee579e5e205d53a2d4226caf0692850ea7408711e23b902895d83b8f181a2478a848aa4a27a7eccc90c96b23eca1988fa815ba744c83c4ee895b8712655a0fb3b48f9cd1aab27ea70ab36a6446a7c445da4443193e93a889996a5c88926468a89c49ac448d5593e24c8d1c5328b5cb342bcaa28cfa1bc9366838b348299a6f14e834e84dadc49a8c628a5a0678aa2553f4faaf4686689340a9c40d4b41866a2d1a9f06f46a6572136519264f95542c1)
(br 79
(br 96
(k 7 14 0x8ba4a38899c744d56a4cc7d174188b1071727ab588c0c4185ccf56a29c55d06b579c344189b2e43093283998835391d44488c356a1025b01b521a88e49d29d4a06551d454d40a0e2efd088c356a40d212064a205118bc145c9062d443a268d206498b157a0e6625eb5a0c8125e9348e3f0927a2c622445038286324e5e52c45c0c329cc40d462efb)
(k 8 13 0x25c9d0f14c876c84f150abc20d0247d03388830fd3590e3f51140d467d26415e6b20e5e717884bcc62a2a5a0e2efb22a8bc148893d459114149ea05070350ad41329722a96a72b58683ea0c99226388a13344f6233f41ad41f4af2d49d41c5e06246434cd88ad45791e658cd88c5e0a0831f4a89c6221073f81942b5275f607541ccd1323a5192f28e471f0b525ce228e2647d570815a93b3f41c0c418834eb2c1e5364353f4d5215345265e9a9c5062747144c40a4624689d9e6a833eabe12b1086bb62a9090304d24e5f217e9211629592d29a4d2b6432f8491503f12641a3502545153889707130a0d630908ba0d02fd1fa92a2e1e4611066d84c855e44d050c21e62250884a0b2344c479053dc0ca4a7aa8bcd025b07ea131f12341a2679abd0250d3476876c24fd9791589a0a715a890a22fd0b690c0d9ab9))
(br 129
(br 69
(k 6 9 0x815b81f67a8119a895abc445d962225520493a7f055aa8420d46668a504b41a8d023594324a41cfe0ac10979089e91aa18299ab9)
(k 8 13 0x25cb52bc888fd2d4cd3889790ae445cf22254a2128ba756e2655e26a5ba74995abc4578b74e99a4144ba0d6aa110621d4a20a9d5b84fdf6a520a9d4988d2655ec10890e228d12b74e8c55284d53aa35a8af2d45187132d76f14c84c94abb2bc975c844c874156e44d055da741bd061c4831ad26a506b4c88349abc45d092d51e44d121e443ad4fa1f44ead506a360856aeccb15a415069d2648493210e895a90945d06a31094487dd4509388fb42572247092d50697589b43c54a23d624c83cae4b14b82c5e3172654624c834941e28350947171fa995793f2c441946798a38bbc53a0a33e865ce61a4eac482a844c91e4b89925d5eb915e21ca34e89d9ebc56a2745aa8c5796206311e92b508e83519f42345aa3d462bc5a8faa341a944cae58225ca6a8d0b099a6a6b1708f589468ba6a82cfe1281))
(k 8 16 0x18aa515e9920ac1065a74cd82a8412f2f7e89784ae48287eb36663ec60cf44c9825c99650c8478942cd0df05a98545e260bf42bde250d4d464149d3b4fd106106fd99d9c4d8cb196a73987893b354153d212ed276fd41d2c1e4194f3337e92382d4429e721e4cb23e967885a93a60c149facea5c26462bc84b2e274d1825a93a9d88b5089b1164d98d5e13b05424fd65d4c4ee9a09d65d445a93aa13060a544569dacb16ba5c7e1232c78cdca68cba581a56a57bc43eb0676837ea8d03171762054690822d02b50b5409e440c1479932247094b8f345c84499174c9352dc99c449345b357213b4b95f151e457891a0d464bc2446ccb2be7223c57a5c79a8ea22bccb84ad56229ca8a6c8ba8c20d3651c444ccf320cbb4d89b29c8351abc829f69309b294a388882ce55e43cfb49a2c4d932484cd529dd830d)))))
(br 143
(br 139
(br 165
(k 8 15 0x10226d9246acc53a0c3f4f95293a4c850a0d5e20e65a042a49d419dc369028d4d9371524e8ba58a0c334ee1e51a7114246b2c529322c542b959909132fd234a91e2849fa81539bcb591a16250b04b52a50632e061023c454bf465be54a835d8a932d4e5053714a50a0c6493254885528fd1e27ebb5436d1927c9323f5422851acb29d66871093f552314cd7c84ea127c99d66195414cc3786f1da675cace0eab0b91665cbf4598c7305065cbe65e1cc399c45299276a0c2bd063b4e6b98388196cb311a6b0ed578b15493a8365a7c7e8fd64840952fd768c12a47e8cb7ca9454bb4849fa2b5f2c929a425da2d61a142b5304a97ea049e07584aa4314c941883242775cbe5562cc6b1f22128960a0c2c506234d6cb07ea0cc944ae53ea3)
(br 168
(k 8 14 0xa93c448e7e182f9102fd9da8c444c97e85993e7909f41a8cb10894fb061a17264a8c44aec791929d10e4fb05f22ec9f26c81a8ca72d45da7428cbb278bb3285d98287276a353bf5024cd0314e1e59651be5533d266b196359826c9f999952baf8b1acca39b96b13f330655989d2c53e6d212a926213f6335be47ca9a8e84e84ca1d776d7ea05072f1524e9025289d64a1240c9d2eca77ec844f877559462ad2313ac90f99e8ee6f4d8325234d94663054cf536539bc6586f599469f4484494efd2a428e6e2ccab3897228d4e27ca765be51a2cd6b1fa7c8a159854a24cb818ad22546a51623e4a953c447e8897cb250ecd)
(k 8 13 0x10933486ce52126651886ce52d58a420b15792353a57392572daf90d4b521078a132320c449429095aab2794ea306f4388727d661dd114d84f2b4a7558b52845095aab51b36c74925a1fa84a075f9c8284c15196266dae7e1025894260a8c84a724e5072f1da29d3f210ab28cbe388a35c8fd53b36c74d27618af92a4a114a91b067e4452d4e488bc464c256206f60aa496b2c2a67296ae47ea72a79e878bf52d1fa1e26b7ccce5e1e2fd4b4639f221c369526f4d94e3049d26ccb4f957331469185328c99c1d573f6689889f1064393ecb1064fae42a5e6a7afccc2157227d0653d8e4355)))
(br 121
(k 8 13 0x25aed13378cd52112d59a430b0a35a860cf54e1433d1e24b542a37682a498a5d72ed9585ca7c5c982a7142284a964bb642fd132292c1284815a85898a4f4b11629f60ccc609461033d4e93d58ad5e303146908282798a9fa9704f9ad02b5029d02b5a88b54e459c5682a3133498a92bcab25659a5d4f215c8791024fabc99a8229ced8aa429708362aa4b55887d4e5212644ee7290a9c48452ac53f330b94f9468d1664f9461468114a9f58ad5830d01467d49b049da889d908a92747d15eb98a8305364b92157c0c608af2a521305729f998c52e52f1264ec853230460cf443966a31723f4a160c854ef9)
(br 133
(k 7 12 0x12eb12a4c13349699af90b366a42a70a5ace1a304b181ad4484cd7c890a0d52434f908364c84ee172b52a4ab9732d4845c9524e5627ca42cd59821c7929d522a4b50e6499e56266ce458cb42ae9253c858eed0939796220497ae4c1172b159896a9b2f50e422c416290d0ceb2d2426092d58d360709)
(br 145
(k 8 12 0xa38693a28d33609e209d14d564fccced6689f1bc66aac2e4cb4fccc66a9c9789f5194166bb62af91823353e2ecc1334b1378b132c334b11527899a58b2ebe6f9984ea8cb1162f109d5053ecd4c8c119ab119a4fe3a9ebc56b030c62e4f229ccb2e562234990b93c9622e53e7516227c2c53f4d51cfd525242aea2b1638cb1d4a68da4dc99535022829d4fa8c27cea133571759cd7e3aa6ac60632c4fae452d57a094d9f8c15053ea312e379512645c9d53e27d51558b9a6ac61b09)
(br 151
(k 8 12 0x4cc9684ba7e6735484284c10a14493ab51574b542ed598314b1ae52610254a92712e566ed958c1132b90c5548acb2566ed90bf4a193e498495445c9064b9d5662a45c8c69f1963b572b307550551524e2658812a57293958992c4a9146c90a92c58e32d66970fa5692d589631d5da9f1492e5fa96963a6a4e43090b32bcb91be2a27d324544ca4c3255e56982658a90ea935ca7e660e241b1c32e2aad115b1a5ab309d569722747ea2a2865a975998e57a4c4b49d598792755a0a1b1d3499578fd2bd2d5ca7ddaf9)
(br 157
(k 8 14 0x9ead44fb3433666304cd4c811554aec9743866c453e8310eb35ac3424c875998e0a99facc4fd6663aad9aed2660b38393d88a1c9f5a8558a4a24a11c4cb43acc07eb149b1ddaf1146142872ad4e2a451a7c21d52a79f8c12661a2a4a498e8695221a89152a788a1c4193a9f5a8a90cb17260b361a90a7e66484cd242ab142264a4a7ea15a8c9285462851b4ba1c5191b5992b498224b98dcfd2155aa42664215654a0c528976493246d52b343857a6457b24a949b1ddafd1264ea4231451ae62a24d9a24c8711a9f99824d830d2d6fd18a4e89f609e227dfaa34844f94a50526cd4c85493a60a1c3f5154fd0ea322a9ea9a7ec84558b32a4c1438cb4fb354e28ccd0f2990c73c88aae54666aac7e8a927ea362890a2aa3658fd45465c858e2a452952b366a1ddaf9)
(k 6 9 0x17244a5c3361a3366a9f1217e8cd86921242cd76acc7ea121e4a1c842fac483b35da21acd88b1c4cd925d933286ed6382950aed5982962b414cc52d2163bb4f23b49f518a718e598b94fbb59af9)))))))
(br 133
(br 135
(k 7 11 0x1630925a32439926418a1a0d4ea976c84058a9d52284bb2bd02ed41c5c3c9622bd2d9084390a49ac4669622c4a197c5c2864a2854f2176acc6099a21c5c8cd41ced6b0319a30521182cd538399025bd362e27424caf2865f15192509732d1595da5e20ca7a1c8441a5a88b35daf9)
(br 151
(k 8 13 0x9344484932305e6af17255d525884995ec12c612889250c913d52172815a85093e5aed13240962608418bb37a649310249962975cc2692b31525894d84a222a220592889514e43592f2d58bb42c56a0ee812c52f09a4b1c4c9424e9261629d12e9693c969961218a4f09ac909e45966a115e5d9668376c84a4ac6536124b4f30cab39b8730e69b12d3295eb3a58c12a43b86f42942b3081a4a5abb05295265081509636d37abd071709d4d445cf5824ed1166841cee4214a50acc579722e5826b19aad0934c8278cab376a5e5a1762156649ced2d0ed59916af1664cd8e57a862af9)
(k 8 13 0x60c3450aa29690d4b582f91525aa12425056090920a8b5bc0c8186f45858c0cf61da84aa476a12b149b1c43437b1e670715260a764ce122c53b28672434f931e5a2c49bc1606204b13042990541cec9ca844d56282c0edf1718e20c93818f9425662a48a91554916f90b5409421ad83032ce7a212b30dec70b95ad4b252b8d5c2e5db4d8abe6264242dd530d16a53613030ed49b1d62085182589b6722c692c716a132589826d2a62e4f247a0613031518abe45ac360a1da4566ab31268991582a96c71da4f4b199c3499c860e23455a3c89a2ca9a969b076dbe929d89b2948d28696831f29e89982905389514e482a9709408b54e5421568f1029b1028358db4599065467a14d60c262642539828ed90855a3c9b15283589944dc35d2d66418205074b79a9e2eaf)))
(br 118
(br 79
(br 139
(k 8 12 0xaf0b12c8f12c4aa23ca33cd03492a689c449387ea0e96cb08142889cbd5e58d138892f14623566419e74b6595c2e45b96893a5ab131e2249c9cd4c6693b4b6589cd4c41d2d5e6b0e27890220d62335422dc21592b510ab116aa12e65a44c5b25ec72e450972cd888359210fac94dd2513032cbd0764a0c64ae55e2744299aa115e4e99a8d1425c8792149d58a0d973316e66909588cd50854d173927b5122622cb3172549427366cfe2227596a7)
(k 8 14 0x1093f5110b1a9becab8a93351e4454618d6e444a724ea713090911285627320ccd998c73354f2321a7c90d13afb1115c997331f65c996a30a17ea222dca37cc4ebe0ab50d132e4cbb7a66fda994943464972f99182be813cae5e72727e24ebe27e0a958d464e93075a093255ccea649d331530d2673579c1c166fd19664be62632de61f3133ec578ad2e596f32b8f1296a9cb5112ae3ce96a9b2c45626af242788849e33548478be597833587144c9a9f2b91062de422e5f2751926388325b350e3492856a2c596871625095e1e335484f965a6432cb99a856962cb90bce6642463c1cfb0ad54972335422a497424fb5894b25c285925cbf489c24fb1fd343e55a2a56e668fb424f95c9d42a441ac58e26a25e5709256fd5cbcd272f))
(br 151
(br 73
(k 7 12 0x2bcb732c173158384b95ec9102b97e89715ec912eb912eb184acc84844e1e2bde7099a90990909212b91f6ad9f8f31fb218a8314b940bf43ceaf093ec2e5764255b0f1095ca5e56a9095aa44c95e3155258c25e62bc109a4a5ce241a2aa912ea49961951541ac60ec72ce32a2a2dcb93583795efd3c4a6c56262a42a48b5cb3432ccaf11732d7d8af19ab311166ae42cc735d9728113a4dd1378ab61ef9)
(br 93
(k 7 10 0x9b1365195e8d1364ca0c5799613309638b15987ea13492bd525252d246af1214cb2df26f13b444c7408850b331e12cb4c93b32c4ba12b331d622cc4c9cc1e279568f14b532cb7c89f8f22aa12b50851dcf241b1443e7627efb88ab5528715a11e46ab552b7)
(k 8 12 0xb54c4315e25096a810b365889a055e6f11e18e8f318c72bc4c95250accdef307eaa4f95198e16a52d3b649dc64a147e8ad5499aa159a1c548a9285667cadc5498e7c8f908b5baa4c7a18af8987eaa47e9f71718a5697265be5464ec84b2c40abd6618e59cec63b2c789629089b3f502af7995c18d5e4ec2bcdf5316f2145851adc45626af7c88988951adc6297289abd5255c4f13a5489e6f27254a96af0b932de697598b71664252118e5bbc692772ae484c51e6c7166b7a4a14438f91f6a95bc4463a2e909157cb2f066b15e5b85b95e6b222ad2124d89b32c9ca0d5e818b8a1444478fb45adc484c94d862bcd06af548cb0deaf152578a956addf24b4835242a5067ca1511106af04c90ef15a95a58b2d8f33)))
(br 135
(k 8 13 0x2cc2a58a59a9c1739faa4b9a86f94182a60e7128683a0ca759aec2e61a28ccd18a20d76877c8b14e52133445c54a724229d6266cad5219b5741d669319216278cd5215985ca4cbb548a907749946b92c61a48453bc449b2454ae44c9525caec5994339b35f2ab19a3c54e95856aec9329c49a132b54a420e290aa44991253966b1868cd484f1222a6aa452d524dde290ab5f2b716e1033b518ae1dc8f2cc9da8d762c4812bca119a9ec454f17)
(br 87
(k 8 12 0x2433324286adcf313f5482ad7df22a449a7ef95b9e71321210653a430963845502b927a90aa49fac61a48451a4278cfdf3230a931d6208358b1c49a6654d3358c35565b94b24d3379c1c52d4652d0652d3f898d6235762c52115550c4e66143130fa1bd02b10a39da263cca3a595ca59ac424f13ca2658aec204a99e8a1898509368158cceda1332113258954898de79a0452d4626b093f4f18995c9ca76a59ac485164e55140ccc78962bb3293952c58a4210309a59bd4f17)
(br 159
(k 8 12 0x86aa50613220d52bb59c1cfb0f931d4e132f95dc8c479660b98895d461f626488aa5068713b41a268f5d87dcec66c44548b366a854f1721a838a37da4c334a38ba1a44d66132bb1325cb35f228444c8d5d9dd521767717258889146b954c442cd9a54a845193a6691341d52932f85ac4c1dd7250b345ac3466be42b92344d761e5261768524c5cc44aaa947aac324f1458a329d663344691242a8ca17c8572ec5a91a50a9c4ed11448fd508a153c6c2ed0e45ab5522cc5191a4ec53c447ea850e14653c6d0a41cad49aa43f512509761dd3a2259a10e49ab55219250cc50af92f91343466be43992624e2656aa51eb7)
(k 8 14 0x1213354e63c8c84c4c434334a742942f9558ab18ca922d6e31de72713559a1a24d8f072564254e44cf30cd4590a65968b74cc4ea9d42284b129c42502294997caec285167cb344c8a758b1d97171574cd3b8387ea12b73ce5610779ac58e0f328d721035158ad41e563151338382dcf2b193aa41e6c758a0f098687e8b78ac4c334de498790c942a8ccd5584ec4ccd5bc9df254c28c83555519de0c5498e2ac839d863ac4cd65ccc999114b4cba98ab10e839daec84858a151132e7293a9c49c938b72e673114b42c4cacb3589cc4463cb463902cb5d8f931d110cd4598e1635140b2e6642440ce466b1c2ad16152b128ccda893b2753d7c9ba1222265d4c3ed462c5073b9c91354d3b93856903494ec4266242502cb99dbe2e8f))))))
(br 138
(br 151
(k 7 11 0x6b2ec49c94578bb658a91535152d270915232d6a5344f90e172932bde6a6d9c438af32de63cd4d49a2e13351265085699a935c849a85fa3f6665364b211665c85c9aeae5081858a8b6595e2bc46b2d7611659c3c2bd066588b2bd72f30b5abeaf13498798d6af1421ad5e9d0af37aecab937a6896bce969392879d9c419764fced2d2464fabc1853e15a9745b2e66f9)
(k 8 14 0x1072428b20eb31f6c70cd93be414e871adf22850382adc2ccc7a18c7093a0acc5998ea793bcc5498e31d4281c8c9d8f940e46434919e624d235bbe64e40c2adf23e4c77d84eb1cb72d6073b1434cd8e15664851a2d7263be64ef3b79074ac459622c4f31e73b2569354c3453976968bb0f2ab0c645add0a16e5cccc45a9d42f90a74987da12b191893ac5e6c71e6205055bc0ebe8f14e928f955822c9381c144a66649be56e2c5210b97c952414589ed8ea7918415265bcec4d6864ed264848198eb199bce0eaf0b186890ae5e657c50973218281f53a53a1453a84324c72e6760d654946b979a4df2484508b5425335889da66a9212b1658b1162434f2935cbce0e9f166958a3262a0aa425cb781966b18694b25b4328224e9bd0502b71f63354e33428ccd3195d2624cbb3ec56902a743cedf30f))
(br 153
(br 151
(k 8 12 0x31ca925c10f3554bec0cb4ea7c6288325d764f1762a4c749935659960e09ea97dbc42b44fa2e9da484fa4c4e98aafb38ad1969d45832d5ac515a9313279a764a274f345d5726a5462ecb8e83c49758a7c2b5e24bb1e5b0918a5c857949444af5da062e2dcc14f86096e9d149444af8baec1be9221d764b92625c6f57b1552fd0ad0af608b778cf457bf58a2dca4a6a2dcaf7ed0489d5d3a13a4b493569727309366888c5dfa3ee5a8904f7d98e8bb2d76f9)
(br 79
(k 8 12 0x2341ce2eb708bbf542b931c226a92e62250ad43e67a21e1a3cc7d9073b45dfac1088997177e84190a49cfc5ca2cc17cb342972d227032bccb8b8f308364881a0d8265c5dfa112c120691a2eb723a48d5acb789254b41ad5ac93048badc81a6a96b35f29d23a20ccb81896c5e0e0cd3e96b5f27b1727a96bec8ba6a4d65b078888bd9c4d4c90de752de2f2d11796a0665c76122123c86d1e55eb90933691124cf229c36a0d524850ac71114794e445061c440ce29b5bad41c4794d91148d3b7d8f306179c1d06c10185071183b340751b612a9215062152d2e48bc24cd3cb2e1ab1)
(br 87
(k 7 13 0x3163aa90c1629270d25af905393a5da05fa4dc9d81853a044ed173cd02c18688bc1c1066b8bbf55206b7e9764e94f177ccf43f5033e6be1fac52125adfaa71569d8bc4c1330d919e64b4f927257d96fd8bc848b8b745e0645c8bcb42062f1d8485bc0c2de7707031a0cab83c5c8bbce1ab1)
(br 159
(k 7 11 0x1629b2ec31481ac53644c835d841c454e16a419f6a72227ca1abb9da1c419f6931e245d0d668969e290aec44485538be24cbb47b35f214258c458e2ecc50c550a2241d265f29288858cec58c46628f54aac26e460a766be4a95583c50a509cc6693a54aac86840bf50d549f2932f88bcf4b112d435f28bcdc669f254aac588f966c8d1eb7)
(k 8 13 0x7eaa4c725a499970d27a8999a16efd50a5a65be45596e5d9f26385d936539530915266be45d9425494efd65c5c294b531d3a0d69b20c65aa58a45d6245d7613a7ca1c9b5bc0c3361a7c866c8e0616f031113059a58c3448d6ef9938222a91062eea2a9a05fa2a2a9305f33d10d06f60d54c75d89da2265be54ecd1538192d84a1ab18b8f9206335f2b707dc356f3b21a7c98e3149d212b181bcc358c5409422ecb18885396cab030576817ea0e762ec4f66e2c4e29b20e063342a53afd102899630965c5ede31c29d9a58c345b8ab3c90e2ae26444cb66be42a50d5885896ecb44d3a3cc3049d9ec8e6f031f2638cd29cb1888871accd063ad4d641ac51381854cf5131fa7cb3431e12b165c5ebe8f)))))
(br 148
(br 83
(k 7 9 0xcb8bbf44156631d272707ed2e2e116f9223171268bb1e4e8f22eaf0c7126a97d93d335f22cca916ea31565b8a18bb35fa14288aac6099a93166b70609ed8f2382cfc223177885ba8c2dd3d78c4c3052665b35f30f)
(br 93
(k 8 14 0x15f3b1f21dc3bbe45a9f6498b12a56f0331d1f272064aebe21a549f2b7a989920640de2b59dc3c668cd828498505529341c347c8af86aad234c8c13345b8734399af11830520b2392858c449196f030ab5cc142c4cd83887162b781bc56a445237dcfc829497e98e24a7dbc4a4a56fd548cd3f43f56b49a652516d96bedf32f182335f27e94b2da66cfde252d5316f3f2c61dea66b9695f09b3792347d4c292cd78cfe063ec8343c28d825c96254a3c304b12e49eaa49f3f88858b34fd2a49d1fa869f252d2f54d445fea6afcb5964b452e1a789e4b11ad5f17)
(br 73
(k 7 13 0x4fdfab340c878fd97be47e952669830d0a5c355220af920b0d608c740c87c3493913978a6ae67e1be1ef96690341c3e4c70d665aa51f27098aa5035185b96663a84c18285f66cfc49d664fd2b549f32f7ed0441582207056693f15e83a5e6b78c94869f2173037e87cadde216ef94e86d13f51c341ce5ef9608434cb271e2436a30f086ac556324b951cfd52fb)
(k 8 14 0x86b04639522bca928e2efd22ef113f40cc75a881c44a6a6af18bac4638f320ab7819033e48dbc64a12763952fd1055bc0c3356ef9a08b70b7478defd0de4c56ef106f2dca140caf32dfb418ba74167491470360897d05524bc98adc4b4c2cd0fac17c85196a579130da45a256f0318227a895bbe4a915eb37885cbf428c87869317eaa42dc7da8cee27e87a8e0657b044e94a28c9d295822ac8ba8d1214b2554bc58a4b447b344b606b53ec40e7e52d271f73f608b30fa44906b5206cd22ea919731a8a5b0d09963966112b523b1754bc562571969196e48c49d52588cb163035abcc7c92754adc3c56a3e56e3f4a93c58a206a958c5d1e3c47eacc5a94a23c9758b1c22317788c57eaa49699625a9d5bbe65e116b70f14e8f158c5d5e6b))))
(br 158
(br 83
(k 8 12 0x3cd2116eb516a7e9e6b912748e0a10b3b24df679b04414f31e6c186a2c7e913435115ba46a903056f3f829272bde687acc899f62851191890bf50512691c364e9f0af909239f93b1575f1424fd0ab71e24ebcc182f3599bc4e99a285829f93842a2d3f19aab1215bd4c2eca9334c143cee1ef915e27665aa4c12a6878cd9fc45f62848b2bc459669d13e508af5cad4599114f841c44af40b060a0af409429d22290aa42867e9d8a193b049d99688b35f2305512bc658599bd432715e16f1350a233f08150d2c57cedfb17)
(br 93
(k 8 12 0x10f21e3f65eb315e87c0c7ca1e1497ebe65e6f1661028d2cc81c158248cb315a40d3a8178843cdef154891cfc78a5b2f7cc9448d722c4919239fbc6065992743c7ecbc15a872ae233f54ad493a4643d3f86887a5ead19a09f2f78a242b49d78a0423d6e49b05f22a70f4fc6593a5453f43cbd52fb043a8d6a4e86f59886a34a3274a50deb30fba988f2bece446be106a5296a9a6c9e20d032bcca81608812cd7214afd10e32d6e37b34428855291ab917252b0420cb96088f1bcaf7e8af4ea05f2196819bc93aa28f111a8c3ca89fa90abc445f64edf22bdfa4f1061be062dc37d4596579955317)
(k 8 12 0x20c6f81b04b792630482a466f81d4479c8422265c1d522a483a7cf3868f32bccb22665adc0e68f5baa435a2641a7e06b50cb5a9820936093ab78190d22641c0ccb25e6b25a32de24e90d60a4d3e4bc32a4d52fb09c841a7ea2b5274c18293b0f2cb2bd2d2aa4eea3112b85a93a54cbc54a3c5496a2a4b5334f29693a9f206af35c5c86865c3df23e4a97e85bc0c9088178be64a1f29d1f2a913620d5ec115e6095223c8326d02fd8b82bd03170a35c8a32bd830d12151962609e3031fa78855ced034e89b28d824bd1757be4156f93f68210657a0665be437902fd8baa4ae45c7e8f99289d2067eaa62e8f22e3c4c14ec5bd5ccb7ccbc7c92fa08b91fac92c47eaa62eaf358c14844bdf2548af4bd16fd060c1606484f17cc943e61e9f8609e2f997bed26c5)))
(br 93
(k 8 15 0x1527cc3c504fb7cc9c49d0fa98f1095a4efb40ac4929f7111629fc16064ac47947030b558c455229ca5a4efb7cadc4c84794ef914f0593882a649fad60e3e4869f34b1325aac61f3b092c0cf941413a46a0607092127daac928a984ade7f232768888726c8381903131a9a463f656cb37841c845ba1c65ac496a7688a8e1e196b710f1120ca32232311d4b56248c6f66836860a04b6b72826f82c0d1e2cd2110613a8340ac4589330557c5c1bcfb4d8cb3991141949444cb5194945c43a22498df0506f60972fd0ad2759617265c854949c256609382ac44462ef10ad2759649c258e45c92a2307222fb13a568cba68af2a68ba56cb256938ec25522bccb096c3d26990f22e51a3790665c5c658ad96bedf32f)
(k 8 13 0x87cbc16f034e9830523a798a997c243f58e32df22dcf386d04296f35583bdcd46524af40d36414fd15f0d4190d2749dbf5971722e978f318e830eea39d9173cd5e21af31e651c5d96474f345c3dcee064751723b2f1060a53bbe4fb51cec2756e4d9470322e878c711d84aa4f997b2f065709b25e0625d9624e95bcd230b74e8cb548c951c5d1e31ca91093ee925c9dc426428b94d7cb2e5e4bd230c94592313732c0d0241c5d5e6b1523061a434a951884aa5620b94361f4113b87bedf20f94e9832727e9bc0e0a4dc7cc9c5895f2b799412a4a0b1c3f6827dbe4848b97ecae5e9307ca74c12468b9e6af40849b0479a0482a85161fa13acb24d323cc932754224d830518278a12b1638f945c47c8c86bcd52a7))))))))))
(br 134
(br 96
(br 90
(k 8 13 0xb313d8fa6c43a8c20cf3578f34d8f35194b49c5c9853ef70b79ca121c45eade523dc3d90e5bca6563dd1f273510f37ba0b294d83cd368596f391221ec872dcb32f4fb291fa2bd1f858fd4fae67a3cc811ee519ec6f07382946b711f518e64456623e735ea1d12a7103518834f89f938a727ce229c41abe162948f29c40d12a306529e7284a7d6e0f6af1bc85a8e2be52b71533789157af4424ca3c8e29f4dac494a72819628988b2655e4f439a2410e4f418b127f0539af45ba0a8b5384167261544b1079235733d4f82de724a5393ecf42dc8b94a126509da04b73488b88891d248328ea9abe4e61f1381a2546cf)
(br 125
(k 8 12 0x47ac4939514a53d9fa9c29ebe6f07751888a8d622227f5d8a725a5eaecdf17094c0cde26ca33f8478a93f91aa39da4c54cc60ef3b445464dc54c9c8d498a929c8baec4a64e8b89340edeb1478a929c2a4f2b10b1819bc3190a4ce22499febe4f41dd471727a62be4898bb8194b2c5262063bd2d472987adc898952245e85b889967a26c42a4e89136990caa915f207514487919553111054ee4e8b851a24a926c224f228ccab7a3ce451e4709589270f33b2f49389328e73052362f55f99a77117ba7c5489faa51e25729444252bd4aca60799fcad1ea94985c963510b13dd1ea91494f622fd4f87ea0a891062a57a889954e2f53726e7b1251c67e4b4939ba3c66a3a8293742646254a788c6d362548f14e7b26651e068b109095a3cb64618e669b1294ac9b3ca4d6ecf)
(br 130
(k 8 13 0x2bd6e49b14136937b8b75d8af85891936a316e49abd8b2517667a1628d8a15ea315f135b85b95ebb15e51b3cc57c8bb2a2cf88c5c2cc9f24e4e48c934da1662a6411131c5d624c9234f89949853c8c5dc5c5ae2ecf4d83ba8ca709991cb467c0c33cf340abc4c94e9362853a3c539168babc29e6ecf85a0c498c55185d926af272cf4d89f3083e546c52ec4e55ecf8b85cabd0b05cd1c9357b149889f5cb3d163dcbb1fcaf27c2bc635da17234ca3426462a16a0a4d622c499216935988bac4f70bd8bb3d361478bce44997af74f842d23292643ddf21268d10349a4652712727c8b7496529511a4752a22f391073ce8241e4b2948b146796e8589322eaea558ab95787cc2cb72ae85a1e2264e9322e918959ea564a4993e536af11254cf348d3648d6e254932648993af54e6f)
(k 8 14 0x4f49524aa3217110af62851ca59ef308f2646f5d8af62be42bd8a2dd76314cf07b57aee2629a9bb3c6793f1f51c244c94e20f4149a462c4bb3153d8b8ab9473515e5388951b159e0713b91283d04a0adccf48c15262d05269199e4956f2918a31462ade82f912ba8a7a28d9e2bd8b173c847dee9314b1bc2571349c2652b714616e4a947095dc8c24af7948a37c822552933dca384b3c4254620cb328d76212a367c5d1b0f))))
(br 124
(br 130
(k 7 11 0x5057a8902b5272715f0b5d8932bd6e0999396e8baec93bdd0b5ea44177412157a18e5ebdd0b2ed3242d722e43cd7a5cbdc45d5f0b24e43c37c5ea22be165baed232d1225c96e26cb7538b70fe37a53270ad2262e93d457614e49d17a8af44c64eb967829d27277b8990bd9bb3e16cd)
(br 125
(k 8 12 0x2a8f2bb2dcc50ed63865c5d7622d515ba4443d27458870bb43a3c62a8e7e146c522e44d8e5bc44b1a6ecb9c8889268f1335e926b712a48cf2cb1374ed2688996a3a8aa45c9762a4915e99632d4621c65a8ea22dc65a1c2dccba3c4c4292651d96a3458b70a39db141fd5a1c552cb04ad3b38d655227d22bd3cc542dd2218e65ab4bd2e62a0ab4792351cfc2dea70f5d8bd2dc992e59f2d1560cb569fd6e1fc5b97a9fa3844d56bb15649b167e31428e52b7878a90a3cc5531367c244cd274fd161722256f2d16ebd0b73fb2c87a4e2a45c3c91f271535bc3c8b92755cfd761115ccd49b17aa9116959474466696add9ecd)
(br 135
(k 8 13 0x3b912156a7272ed568bd2e43ca2e2255727b8929454ed5ba444085cceccf7b8b917281518518a55dc5ced3c82ec9730a548f92b67bdc25ce2791125c902a3848a332c7692b48e1357093b9dac2dd0e1965ca4ccf7b8cb19f1f51a04196974a8ed424f219f2b7b9c55222e77246af0e241a4c1da8babd5628d26b924649af41be2ecb0bb29c93a9a4651add23512468f8ab2dc9dce5120b94695262aacb722b4d9e86296f39958227153b4a8aed1a22b135ba442eced4551f46aa4197515d8ed5b8a54258a7912d8aa3ecd56d047b88bb16723dd222341bd8a5457667954ae94e6299e8b27667bdd524a496b3cf766891aec8989351b14f722610a89102ad51b3e1331)
(br 85
(br 160
(k 7 11 0x2eca327ecd0934ce12454fd578ed9fc4c518af15f336289fb354e23c89abd77170bd2be522969faa4cd4d498bf46286f5e8b93155f5f89bdc429225c8ad15a4caec3c8ad48af47bae51a13285244794d8224c23cc5426429a5cc2428973c87751c258a1135f0973c9ee544316267bd76fe5313f89877314b97bbcc1dd7262a8d522ae799c479a6c79a7e1e6717baa59b1f)
(k 8 12 0x18e579b44b95e2bcdaf71e4ab9e68f9573cdeea922e3ce3ecd1265e88ba3eb99e867a4c4b94663c7cbd449846797a11a9312ebd7e9394250a3150b11e37926f710a49b3d521959b310f71ef3f429261ee6f5e93d2b4bd1ee66a2649b1e3e4cced1db1726d5e9127e5184796e9528ea210a57a8ca88bd489e62a2ec5d93162a144faf45dabc3147b4a8c551c7e12132bb0b726cad9fa9d9b230f2265337b88f47d9a1765ea24448fd9eae4c227ebb3dc5c99acf98917085bdd16b9888bb0bd2ed062ed2a10b37ccd175ccf447d269b0950def75c86f5ea247b8bb478bb0c6938fab5232d))
(k 7 11 0x5d9473f2bc3c92a51d44132af8586f146995dcb448a26214cb518b711ebb26c65a8c5ea7cf22b45326ca0c4ca357c545e96e638bd47d76176950c515b153d977135791f2bd47090b919f2b7b8cf93a161ee66a645ad0949a162f5e691126112bd79d063e28c7927aaf2825195e504ed3cc542e4de4ccb49984fa263e8597653b3418e319fc5c9bebe1e695578bd4f8cb1963da54a38fc264697)))))
(br 132
(br 88
(br 90
(k 7 10 0x23c5594625d9e8913ea989f679c423d9632e0e29c3793e832063cccf65a3cca0de87af5031471f14eab9238f8a75e92381b3d12a90cb5493e2528b9bc57cde4fc8c237234fbed7a9b07d4f91e2069f23e0e1c47da7d36146aba1494c0d12b7)
(k 8 13 0xcf19ef306f07b629374757854af53e0fe7b1bc578de4fd1ebe28c2f44dca46f62d5e3e1574d91b62cdc225520bd399e58a5546d1e5374767c8c8ea6a0e22f51f44844af4cf9b88f97a8926e46a92368b9e69484dabc85a08f31be5a23ccf18f1f2be46c53a8bd0b983abc99966519731f06f5e91746d5e28d178fcdc4f89b5784495a4dd5e3f23a8aac27ebd558a9678a95b87f2ac7b854af68e9f038c0cf2b717a81b3e3a152cf0bd0b6b74f99f471368dcfe46fb22e32e4625cbb45c2ecc6ab041af52ecf9a8af25c1275348d2ebd628aba4d1f2f4a9c1c9591f2f513231065e997170e2328a344b3d521268395a449e56f0f))
(br 72
(k 8 12 0xaf2e4fb0a9abd5224c49c1d7247c99a26af63887a247ba3e9b28e99aa7075eaac899030a7af95f135a881a3c549fdf652ca3257130af5d94e2bc83aac3ba35275387adc8f857c4d6e24c83a362de26af47d5647c1dcaf94ade1eed0b714e65a1ce6196874186596ea716ebb3b626314ed0b7629daa38789695e28e3e2dc41aed7b4b17615ebb5b9db1355c5c5789bbdd7a2bc57ae44cd134ddeebd55889a9c65bb492a529592ba088f1be6e4d44b91a6f96bdd6af31122bccb7687b32d765b83dab4798f6af2dd8a1da949773113e2b4bb3d8fb5b957514a854ae4b721e8faec3d96ec55193515e518895597614eb565aa42ee524de2ab7282c589887aec65bb4578de87b164323)
(br 92
(k 8 15 0x11711a5acd4958ab27c79a46972891715a95c8d022ac3ba4c95a5e524a432e1f1715e5dc8d2a2ac28c8c8f8ee43c4555b233c8af47d6a815184dc3b9c5564dca387149cad9f2926694a569bbcdef5115648d2e2f47d9234bb2ca224c89af51a48e5a176679dccb1024fa8cf75acc44993e48c49cac91c7c3b53f5f4683baad8a23eab157173ccabc8d5222a76aa56e59c8ba1e8f9dc1e4fe23e9f24d52ad518a70ed56abc879562a883234ab4291515eed5acd411ef31bc3ba7d6a7d95687aa424d5295b143c893126af46849aa4af55ade260bd41c7754aac4f90723e7755bb44a60e95bcdef4119e12da3c1d56152932ad6e24de612ecf3164721)
(br 84
(br 145
(k 7 10 0x5d98b250c283282cb1965b9c42ed1a314bb5596e950f355cb7a39252de7e55e6227ef310f47e969fd3557a0c4c988c5a0a3e27d96156bb2dc43d7667cc432d5a81a68c547c32ea2cf9ba8c5d8af6289b678a73149bb3d2e14ebd32e1f21)
(k 8 13 0x11f52c5ebdc24ccf899ef3109b5ec845d98a226ed2ec3b8de47b150a41d13499131bc9f5e883c8438a6ef70ca3bc4d5e2ec9331441a245d98a499c41dc9b2c9134489721c899dce2758fd04518f37b9133de623b476a52b723f5108fa24ed23e6591f51d462e79a0531a58bb13eed17a4a6068711532e2e81a8c99a2a57e5255c7776c4c5e93e2f42051ecb79bdc8b8ed55c7e82b526e24c9fa389f7b871678bd2aca3a6e23c7faf8478ff0338adc51e262f4cb7bb3e52fb18a47ce244849d4e0e12a53912484505573c9c5272928290bb56e2431d0e298a4329678952f451b2e2f0f))
(k 7 12 0x3dccfa89da5995ecb12119e79bdd2ebd0ed29e46246a77d91f44c7ec844995e8fbdd56c70af31d562f59e43e2e15e8f32ca34d49b91aec449233dc7eb3c2469ba4996ed98865bb4fd408bb3b54b17713176f738ad4468bb3c83bb3c90c8d2e48c91a5cc7538a751848e3ec7097484f2930a38f847ce2973c9dc9b88b90a1556c5)))))
(br 92
(br 144
(k 7 12 0x33c83add2319e9188895a95a0f339691127d233ce829725a92879aa262bde823cc4b91622d0a48a9c79ccc8898a79d067a56885cb4116a9afd060eab0cf9284994f2933d6e24cb72465b9bc49a4a79628568af83c961705)
(br 136
(k 8 12 0x11b1c5eea93344b90b11e57bdccf0937b8fd42d9e9745cb52324e2c56e19f27156b742867c5c7b99e8b9689f93e67aac948ab67add9b051518b9ee15b4725b071765bc5cfe3b4969391463fd44f2b13dd3e1ec548e2931fa3b4f754a7c3366a215fa548cd2a4e2ab9f8ad2dc853f40f35156b34aa842a252b3caa59efb17647cf62468f0eaaf85845a9c28e6a5f24e8b9171ee854d67eafa3c76abc91c7d5647cad4f48fbdc8fbb53e20ca714e8b14a53877559334fd2b48d528f20a1dc7b2059a7ba5c9aa7d9eb5)
(br 152
(k 8 14 0x10f0cf94a2e91bec4a523ab97a126cd38887a2cbd4890aab15a33646878a919abd13e56b2df6511ee28c51a2d1b3de2a2acfb3dd9b41033d16a94a879aa4fd46c87a2e2613749aa427cab48bb50b3cdee8d19a0decd7da462ac5592ecf85cb47ba7e1bd164f88bb14ee5e8539176b3ec85a7b17428f733d0b17627dee2dd8a85a465a20eab116598ee839bc67adc67c2d9b0514629cf78799e48c5993e6f9689193f9aaac6f3b4768de4fbdc7ba5b0b25acf3b895a7aa721e9faecf742c8988b8284ace28b669eecf4285da466f0a9478f74bb3d96b5)
(br 88
(k 6 8 0x6d0935794648cb34cc5ebed2e79083cb52a0f683abc414c6ab5ea444b893a5cc61b53d41cfe1e56ecd)
(k 8 13 0x7dbf4a92d449956799233ba8c3c96a47dfa3cd521e4b53b879aa6574b0f333c9395a0e41d56cd26e838ee3ecb595bdc47d6a2d4ee126a92d6568383cd568b3f42ad172d0cf2ae1e7daa4558ab33c659bd1620cee79ad5ee7107b98a5b9dc5bcf40b3a39bd2f0716683c54f21e6f7156578de59d7d6a2dd9a1bc9fbcc1ef51449073dceeab0794591246adc41d23379e61ee8b23c5463e89558791eefb13d1dd073caad26611734aea22be2612e7da4c5ea3e44d1f3ba0eab7b9c553410af8b8ab14e8d2d5415497a414b51261ec7557aac828af55a1e5345845aad03037c3d16930f741556bd448a70a72d50579abc8795e9314e4149357ade5622f2d2d496a5428ea9abd5612ebd1f60e351a0aa526f716e87b3422d27058385791f4bc8c48cde28d261e46f5bc3c498de8586f5bc1476897216af37ad4ee91)))))
(br 88
(br 144
(k 7 12 0x13e679e43da3626de6af083ca66642cc54ccb4538b7a09db0f023ac5a0ac26521662ab49b7b89b057a64ca4daa5e642c1bd534183aac4d90a6692219a9b0853cadcfa1226518b2b15e9b18a10b1d2444db3527414c89f9645693f244cd4dd248d9ee26d0b57a7e9912266ca54f05)
(br 136
(k 8 13 0x3342ed51334e283aa68245e5aab0b72454e20cab8b85452279968524f317252a766c148d9ee5b8f74fc7ba368b9fc9b2dd220a38badcf2244cf2a6a3a7e67cd45d99e9b08ba8e7f48848a7cf2b79692d5249f89b7b98f3912623c935b899d2536796694119e6519e15632a7c9195132b3e8e136cf13343aae7f1b0874489f91eab388499c4caf709b9f88913b4ae3a669c6a211e4d9648e94a899c9e552fb08f8588f5b848ce52913e794d84fdf65b42d521a44d89b4f9e4fa25c9b12e4dca44793e4d9e44f92e3dd2b41d1e45d2347c9f1ee9fa3d36a9388419f6a926ca70ab146875497cafa46b715218d8e8f1ee91c7c44d461f7514e50225d7a0e6fb54b3d12b5)
(k 8 13 0x81c3c0da5b9e60665bec2d6bd31c5e8dac5498af5bc1411ec77d863b14d218efb5289b314c74cc3293631d8a9945c938cb31cfe4d98a0b6955bbed232d0f72be824cc245571717a63bee5a5051718a6796e5ebecf31515e554a8aba992a25e95f1720e47cbd7b8f341d5f415594111295bdc2a659aad33078780ca544e293a0bdc499062de0616e65658890938e9c6a21a45ba962a797daa433cc72ce5a3dd078786316647aa467a6d560a7918de1ee584f27d499fd0b27e67a6c3794eb782b344b95e27e895b91f1bcaf15eb74d89fbec91a0e2ad132711f44c2d8e2bcab0f744a5c7142c91857d4cde9b5e88f33d07112206894391e3cd073f0a54186f4d85b99b03479e43ce3e29c9b5e8cf65bdd52b5)))
(k 8 14 0xcb378ed4f8cb46c769e59e3cccb57851bb432e8276a4c4997676adc949dacf48e1e18a772447ba768f8f3579945799e87a2d334944fccf3b93687a2a2549b48bb441c578cd8fbcd265d8bb26cb21ee5b8ed3dd1f79a37730ed8da6c5e9762bd1f49c1ce21daf711f3ba8c5cd5b47cee4dc6c0f27723a7149c1d8b415585d9da7b91747820ca37bcee3e871767691eb7106899da1c5ee9f1122a290c1d767684d9069096489a3e89041b1d3e44d3326d5e4793b8f9c5eeab15619eb581c8c4990e4cc999e51b2663cd7d6e4cc2eced9cc5d1e4f4ed4f857e6620e7646d7a9f7b826c9f7b94ebd1da20c872adeec710e14689a1e2e11744a0e8711e839c556bb9f89dce51b099add1620689ce424c8b5b997333c92344e374704b936bd116b599bdc1e4cd5e8a710e66a3d6b3f67bee22a9))))))
(br 120
(br 98
(br 139
(br 81
(k 8 12 0x40d2d12981a5b550d25289a9fb8397d2494a82968af9c94940c819daadcb5122bd034b55b13142578ad9daf93ed033b87d294914b4a114b4dd237cabca5c0d36294912847cabd0356c940cb4d7c88516e559de920d242be456d0b0f9d8324ff090698492acf96cc455952113294e4a97e819507474dd4b8183f9064b0ed3ab3c13d12338eeab192529474ed4b768773ea1c50937448ed9891549457943375698df31f)
(k 8 13 0xb10b18f93932a9c678a98f88d44cca3cd2f20b253babc8983187f43a855a20f3310b1312a224ad89c0d6e10ea15388294c819e6ad4ac2ec1c2bb29505492e92b2b6731357a2c9190620e7f23c98a0e76294959684e94e6f0891dd0689a1e3e16e9120c89a3e063e4408c6ad47d2b41c5bc4d5ebb1060df071e725579254152114a2950ec70b119eb7488af95a565a1bc90ccc37c8cf30fe3792357d4c79909416467726e4c6664190591b3c41a46fba496b1f224294975397ed8c768de18d1a4bd9f3348c5495e58bce3e1bcfb14ba8c9479c7e069b02b5f34b1072110691c164a4844ec166222ca91bc8f1e6af838872c5212666741cf38f94111647ab4508bb9692d3f4f38fa2626ab))
(br 129
(k 7 11 0x10f1464a56f130cf9084bb3c3ce5b238f894ade273320e1471f23e47e7a829be4648c48c148393641cdf295b90528ca923eaf79848abca911f579527715211649c3d5f2b67c9489a1e13d8994d06f4ecf61f295ba460b79eca59efb13713f57c9492c7c47d626f9184164b2322692a0f295b8af082cfd5f2579857c9451c7d9f09)
(br 124
(br 137
(k 8 14 0x4155d3b49308b5494653bcc27a7e45adc28582578c12bcc628ca72ac29d4655a84cb21e9325e20abea6152ab08142a9caf9f824d56a10f3a3a5eaf28e97b2c1e6a7509966545cf47990f4997611e49aa59632c7b25e930ae5393d4bd261ee8ef357cac658ed4f52625e935d87691684a8c9d5b90f1433f18f1f55a245d94631d561daa31e655a2d42212a32748b25e79aa526146790a949c24afa5e87a2d96116b725e318a5a060a9312f8aa7a28e9fc8c498f74b92bcd5ead)
(k 8 12 0xaf4e95b2503eadaaf2db3f92c8c57845cf4ad9392f2be461bc5dcbc494a732d52cf09ea5f2392abe5648c5ba469d9fc9bb3df6154a09e492aa44ecac33d525d95e495466310ec78fc5415ead929250cb27cbdf615a57bce562ac8a9da850a947a5ecb14982895a74ad92abe461564a86351c8c43946cf15221ccf8a8274a94dd74ad92cbe3f0909da8e529785bdcccb15651cee7a15e9087751bb424cab28ddb3d8f882a9c4ed768728665b3c6595732d9e3b50932e5e939589d19e5596e51a2c5195233d054e8cb56c242d69d6789d91a9e630f))
(br 99
(k 8 11 0xf3246fb25e4aca71534179c4c2c5da12557d2c9726a909be5e4941f56289a4329559150931bcab54c95e70712f2ae264ad0715608d3ca4d5f13a092b1e71315e9fc8d4e29cab25220e933cabc559e691ab64b0520a8f9131db1f558af0af8292b4dd1f589ec578b18faae4620e7f15256a0e8f0ed5492d569633f09351e568393f15b4789abde61224dd1a93113499daa912d5251e4b91f4394949ac41db1f43ab65f09)
(br 84
(k 8 13 0xab091d253baf92b67c543ee5e4859e559e61e72b8a92f0cb95bce26fd09d893a9cf55628d211273d6789592b2833d4592b192ad929297da4c929f6cf9791f0cb55e564f59ea719e37a3e568a733e572591849ab52b08f8ab3d9f8cf2ae97a4e572912324c3ba56cf4894b2176c3c197410cb37c94fb0cb1972ba09169293d7dca49fa4a9abb5263ec8b4949ecfd2124a4966aed559153b45794b4acde4fd572579c1c979e62759e19f2b0cf15aafa3bcc55c8c4ad3a56cbe4a1e667b2c499e6558f3438f324aa4a1ccf97a766a1dd291e6498a5a5e9367cac6787783cd5db09)
(k 7 11 0x33c848cf4d9824bac443c6591f3dc2505919056782759f05425e6a712347a5e8f89387aec8992987882a4cf353887b3c93093a3a0ef392897a4ca3bce12af07944dda12b94a9c28d223b8bb95bb61e0bb2be572582855b242465f338385b95657c4c5599e19256c964e95c14a688156a7a1269da45da3b4f24f52b948914953164c3c82848abca194c1d1721))))))
(br 86
(br 91
(k 8 14 0x48489be4122f941d1396c5c8988bc4e1290a4a44e3b0310f7c854c944fd533d8889193d89a1ef965a9c4762e7da120fe998fb9ec0d2245cfb66ac48ea2248c99c4e1229ca9908334918295184d252d0a99293f4ce2711226af8b888bec1dc939f95e9993f9ec4d0f0fb96a2257c5df24b51721f1323a9690f9ebec8b84dc8e7e87c9606bb116494a71130f35b50d3b87a2e4220f3348c2a4feb38b8632ad2312f88a5a57c5c2bc87b2d162be131302dcf6222747f5090f65926fb7cc548793b8ea2244e1241c8ea4b0f599310b1319673b2134924a89c462e2ca88c96424440f32f88bed0f263170ab8883da754221cab49845cbd962448d2968b8c67957c4df2ed)
(br 84
(k 8 14 0x40c44e069f1e643c9924a97c25271f13e22e7f14659a2e5aa1c9f8f83fc5c8b578f325e44e5709276fb0f389a2d27150633cc46c554250eb328c51a7e3e27c89a4af35791343d214551d23f0949bb421c43a23092be2a4541674b92c1c2932f8fc24525254853e12f1f3ed0f1176b1c3fa3e2362a27a90c0c97c4c84c7c47d3d89a9c3cd4e227474bcf345c553e1134fccc88a1e84c7c3ee769792fb58f389c5526cb25e43cee254fe4bd235787da3f2f1158fa071722e87a4284bb4979224bc99cf4aa29292cbe13114388995e8fc24fb20e87cec262a4c26be11aed24b098788f7dcbd26bb)
(br 147
(k 8 12 0x5992655849c0cf979c7c819071328bc4ca74f91759ac429ced0592652629d153b5e68b9090f3cd660978fbce060b13c93a4bcac4e9322c49d3b4f32104cb35624ec0d3ecb10379881bcd175183fbcd664447c9dc5989d7cc7d5612a9d23ecd1163b5f281a8d2632c3ed9628d271512665bb43b60e28c9d899f6b11f31f4fb2488a3e1f6b0c752d58949324f907f8b9f72d292524fe27cd68b8a82ae4b07445dac7)
(br 77
(k 8 12 0x2c492bb48da0eab11595a062672183bcc5783364b331625d94f3d9fc8c0f97dc457618e7cc45da8a9213e5e618e5abb53e3e5272f20640d2f246af31864cb50344666324a112ba4c449194964abe2a1317c87784d249c909154b51e6931176c5c31d21889f25252112a1da8763c2449be65e31c4fd4e58dda27c63264ab848ab1969f8abe49296a4cc0e46484326828ec0c929233262af9798839474b222cd1214e6aa11a51b2511a096325a8aa8d11a4d7c25e635d8a34bd9224b033e51166d462f1f)
(k 8 12 0x558ab3cd671f0f655a74658f363a9c247114bc485564250f1f63bb45788fb1c88a1e8fbe5563e487cec878f97dcbd0ebb20e47d3e41e7623e8ad25e641d1f10527efb3dc8cf3638a3c749ec8d25099919e71f81827df7232761eccb26646455e71f7c8b34148f966b107cace3ecd12a1e45b43aec1cd3e578b12549f5993147d46c98b90341c90c3c2cdf31f0cb7c9114258f231963b47696d0747d6622b07639151671f7c8495671f81bce867f0a34985195f1715ef98a91f24c8b9257cabdda3b49f25503226879da4bd0f2bc9f8a83b5664fa5c1f4ed318ed4fa8caf8fbe5961134ca4b1f1026492f44889495f31522a42465c566220f4b1f32f92bb58e21c9310549acc4fe4648e3e44e5ec71258293d91c0c4a91f9888124a2249996a56a3171da8a8ed29e7a45d0f27b1f98891cfc55c7d2f92be5768d)))))
(br 80
(br 103
(k 7 13 0x18c92a4d1109b49e0a20ac12c52a0c649c3c3ecb52e90e8e9db1154cac4960a4ac5b845b2d533d87c844ae4a28e624c498aa33916f4982858a6c26cb7a498c837dc5c878a343c3ee7b114158227b2543c4d93151c5c4b65e4de2a87a2efb5bbe49684a9531d8f8af2d4a91115aa4e54d26562d42de2212ab72a63afb9e93d47ca18cd2a92782b0493952b51293b9279eade4b03)
(br 91
(k 8 13 0x1667ca072521e1fd0f81bec899f624c7f929257c881bed174a889c5cfb548878ff25598f922683c5c44929839370399a74908548ff251361cd52599073f8fb414a344d262e13a18c9f9ebec4f8fe26d3b257cc545a9078b84a53b3d45df6b126222af90a98ac5ec20fda4c4c59a2e7ca0b31448731527ec844fe2654e1eb324e2cc9f1573f8992354e1ef99ea9c89a1e1493ba8e2e45d3e43c1fe0e87a75664f444ac2166558c73f9ec4cfb04fa48692453d88a2a1cc9192c1d5216651c5c25b2f88a2e87bec486c29e9214a6e628c7ba3c4c558774e8a30ee9d8bcc5f2ed)
(br 99
(k 7 11 0x24679c4c5262f0522e54a1c599172224462efd4393e44d562627da1c51e93138aa2489a0e41e4a4cc54c962a26497c963e93111126558f38bbf52a12b92a3454c74485494c68efd89917668652532b82a9c7da0e41c41e9a96d264eb1)
(k 8 12 0x9f1364fbb44fa9c20b174da7a10741511a4a6c8394e4f627274fac47995644d254987f5888ebcc7991149c945891210294d25fb178f92913d55c442ae5305262958fd44c5d4e092a368e5263e24a94cfd2d3fc1d0f1e68b91d45d120f39ea931f41c3fc5e52fd76acc4e8f3538fd09ea7e3e3f626f97684ec0d6a1333ca4257a7c378af7993d2bd3f035883b5fb1f15f49d073f8275fa7ccee3e87a4c9294e3f5da9f2060fe93cf43f86f57d1e261bc7f83876bf444c0c929db078fbcd66cb2067c9253ec9b4ad5225689d7525598f908754a6c49526b308754ccd3a2a49f13e798fd8bacc5191759a74819f25989f998b340cb6a4e4dbe64a938f879acc439664a93e93c5c27e7af91114f9137c84a52b2b3e5e613e94d262efd12912979cc5fa8e91127d239eaa54ec1))))
(br 74
(br 158
(br 83
(k 7 10 0x167290af60bcc7e8bb1969fadc499e6af0b6c17cc4c93923234a3bf656305237cc149a849aa4ab12648596b7af8b70f94a56e54a4cafa988d2a4af256cb91c3c4d96e2dd9a2cc918f95b96d8221c87adc35a4243b3d5311)
(k 8 13 0x2a4b72262de1e9323688a1ecf0de40d11679075583cd9667c0d622ac819f57641cf911d1bd03035bccc21eb32dd9a192a32ccb7609475755215e9b19265956a91f211637ca606b74e848adc7cb045761e81aa59e2442ca52c11567926a43956253033e56e612a57725049b3d8243d1113a43d9f035b9110cf8d867c467ea922224d8267cac658c12756e12f114759f0358888cfc9f92d09f2f1233f8891187be46790749cac57d0f5b888a3ab12759f035dbec3c9560ab89be56e4ec83bcc89846d3f4396f2983a1e89599114d5212bc83a1ebb2dd6226c971079a936ab08f8fe42b360e87acc215f28389387add922ac49c3d072ba4391343d0755aeccf079899070ee2ad0a2ad5f132791115f1327f1b48add52ed))
(br 146
(k 8 14 0x29ccf099334c132d4e679763e56e613b487865add3a8f8499fc608f28d13a559c47c8613ca12b72a57613abb11a3893aaf1f2b720622c6f87aa59e22efb4450f7689d0b74e917a8aec7c952cf2222a626edb09dc5995e4bc76aa30f5d8a71dab31518799ebb17667abce210f499dab319eaf15e11740d44ed8799ebb46897b1ccb196a727443d0e4bd4749aec88a1eed10f48d764450f1bd96cf54cac6095241652196a910332e52b74e92f0c655c5c21cb3468b36693a55cd4a393aa922e81add7613a55aecaf192b30f264adc2ecb73494a48aa5db072224e9232a257cbc3f95f175d82dd763cc933fcfc2dd7649cbc45d038e9054beba2dd3aaf94821e2ebb222a725e4be120def3818ab29e2e9d8f92d47caf44447d9a4b5519785495f2f15f17a5c1dda2dd2d3e5110f960c159e9b)
(br 152
(k 8 12 0x22eb71faa70b73b8b30fd7cadd9644d091665bc3d272911226d3a212ab1faa76387ea9d0919a5393b17598a312684a2eb3037bcdfaa760c7c829058b9214147cc3c3e65b175bb3c5ba0e11f7ec4c95c3c49957074c91f538f931d0743df621e8fa7491cb6124d48e93a3bced1f11a559322456f2d8baec839132127708524ce30722e4263e9b6487ec4c96c5d075d9091e654dfb1312d7cc5c43917378cd4f8fe52c64b363f075984fc9d89be442c5c14689cb62e911f627e4ebe62644d178491783b256eed)
(k 8 13 0x12915e5d8795b8b754bb47ea1231cc976c7c26b174bd7616f176791145ddafb1174ce5a4cdfa2cc4cd2f88a52b776845d9f2d14e898c72de22ed1298d85da44a78b89188bf5f640c9a8917ec5c4a5117ea9c7ea22ed4263e892360ed27cbe2213ccf0de3f92f2dd9f2914eed8b816266bcca38bc0c539da3347733ca38bbf4539db1124676c263e9b2227da2e12f8ba76124ccfb1e70919e5d963179689b8291316254c4426d6225e47aed53097687da4c9d08788a528286f8b89779a9c59bb412f118f8fb978638baedfb2b13a669297e92f3ce5a334598af2dd229d2da96ac418d0655aee2e252fd081aee2f2d7d89d28e45e3f2d849090b3a38bb8bcb4579662ecaf2de5e89834accab2dd9b2918e2a5765b96666c45db07))))
(br 68
(br 158
(k 8 15 0xfd19693ac483982222ab64cd47d8379029d5d87db048ea529d5b81e5969f13e6f23a4753efb5890f12e51937233cc4a53ab711651845ca5494eb3d6b030558a8c0de71f10e55c3c25c9d65a7c5b8b787a2c197054f95623b035b89d304cd799be821fb1f0c9204669be3ef32ad6a32d1144c5a89727d9b0710e5596f0f7691b4143f6929fc4d111e71f43d4eb3032d164fa44ed0669e63e76acc89aad9244d0f47cb310e9d91f678cf819663baec89a06b74ebe42061971b55e1f291da43c44aa2ecb723645b2c2dd162de36fd16eed488879262d4a78f92b65ca45b996126b732e26f998876cfcfb0f25993a4596a2dccb7dc0e3aa9)
(k 8 13 0x10720e4a5fa7cc7c7cc3c7c89b0a1bb4fd43b1d6a0fd4ebe56e176638f357597151f71d2368aa3efd54cbc33e367d88b87a124f91b42484c7d0f5984693b0f7c85abb48acec769763e59f2d11a549da7cc7e2ea30c12ec428ed96ade2e16eed4a460bcc96a3f175991d23455a5e79bf58e13ab713afd7c824ccb97d74505e647df2fd0a7499968fc7553130b52ec43d972b525662ed4917667cb62e33c7e93abb7cc145a97652481146775b8a71dab74f88bad58e44d0f45c9d0c920a9d89a1e1bd2d8baddf210f49ca483a7679c7c3cc9f83bb44f8de3b676969078fc5d66cd))
(br 146
(br 56
(br 77
(k 7 12 0x10347ccf25a8fa071710341ea640e462745bbb49695e8faee2e7912d7da2a274ed2bc9aa971f4b60e2dc63aa45ba744e98e1f69354aeccf8485da948e9daa92d6232f037c5d762067ca756e4459f2118e305264e8c167c142662e4444ec0e661e7034463e41511678524ef07445dacd)
(k 8 14 0x29cbb1f2cf14a40d054c9535111124c5d54c544cbb45594e578c12bc8f95e9d7c85594a932bd8e2bd272971f5989345457a3e9d2768f88b88bb5525321e4e89d425490f25496a66c448bc0d7621c5ac14cd6788d0a5264a93691b5d27459b363e13f5455311768a91e6b32744e90345ea2bb0a9a885bc153acf0a98889faa626edb09dc4999e126c733d5233d6a24c82b3d5e0cf8190343d269d2942649d40abc4399e4bd26a95d85d8cd5ac4482abd4e0f349abd0f27d672b16a126c75589aa4c9d5781758e60a4c66a7466bb56620659957355d9132530310f4eacd6e24c2ad765ba745d98e598bb31e5e2eca4a4d1189bb55307))
(k 8 12 0x13d4a457932ed0a327a915a982cf14a4892b4caec7689f3059e2ac2653ab3149538c94ead4ab2719228ebb15e4eb254a2bd221dd074c8b331c67a7af9609fc32464d866a424c9408959095d89f40d9eb518e5d99a990ed57b24b231c57b2467b05f28d0ed4f85dcfc7c84ecf4a3336071f918cd15e819038fb25e62eced27f11177032528a94b76abc41d036690728e971f8b8b51924e8c749abc63aee5e274af1117cb059e9b))
(k 0 0 0x0)))))))
(br 124
(br 125
(br 138
(k 8 14 0x5c91747082a2c2265303a3adc21431a8547172465b9232de4e16f490ab51dbe2e8f1035b903568c72dd4228c5b956cd5c8c51434898a29d72bd08b5b8b762c0c1e55625681a756e638314b79ea754ea13781730315ac73d8a331c8c8893d81c5c4ce2218d422c2a4a2422c634486350cf431ab606b73fd7c4f450c4ca3143055b93d153255e84998e6597b134f44e95251c955a2c292a2d0525a49a8d7215ac912650adc448499e542bd20a51ae64e20d0516e65cf4a38ba7c4e9520f265aa58a11392a4458656929c55a2c31307b95b35722a5294144ad8a5b9e51350854b1440922ad2c28288b66ae4968972a4f220d2b4e90545a866e20c4ee7b038bb3c66879142a344d8a40d3b32d4119711102c52764ee22890879d8a38b99e57d175ba867b0f)
(br 132
(k 7 10 0x1966097a9544c4d62630449a06b72f64a9d1822a481a756e4957a21e97a4d73290b72b4fe28d2320a89aae7e2de1e13a5ecc44d9114b4e3252e45e9961e622ad97aec4b53a2756e5e8244cb98c4c97a5b11569114b50529a0ca46a24ad9ac4d7244d050b75e997370f644d6f4704eaee6a5b9532f92b3c40d513064625f419a89790320a9367b064ac5)
(br 135
(k 7 12 0x4a4254cd67cb45466a33ced968c19493519f2d56d544e8b724d825466ac506597b512752d5d856aa2a92752d2ca96b359f310a967992274cd25e33e22a95e89d1114b5224c51154ab4575515488ba5e8766943968834ea25762445493aa117a508cd65cc454939428671e59b1115a4dc98a2218d229532d1228d432d5b8bb0f6cf24c810b74994e2dd9ea1608a94e42856e25e6f49b058b3d)
(br 136
(k 7 11 0x6596e66983330cd3067b3f04e6bf3d27a969fe2e24c4f62e8704392aa99eaae7e4e42a67b3f13d4a9722a4794d55b5112a2f5125c87956cb65ebb0b731ccb56897adcb9969254bc44ce4639733f5489e9364cd2d5ba545867e96ae59aed09b4d55a112569433913d458f3330f23b5720f33d5ecfd524f58227e4fcca3ccf45ccd59a135569fca3a5eb718250a6e5acf)
(k 8 12 0x2f4ab206b724e27ac19fa9c9f8b93795f25aa8cbd6ebb05096e7f1bd82c50bd32e662853a28448e4abd9f848cbc7914e62a2c2b454cf5762a59e152a162cfe7233c2ee5e5599f351162f5334e867a4cbd9fcc59a4e45856e67ca45e96e938cf3bc949fa4e2dc4fd2f4994267b169227ccf81cf583132765e84bd7b255492517b3d6099a14f3d1424a45bcf57b13060993493b90a50a8e4e0c560cf43067b2909faeccf60c960618265cf4335124f4892b60615b5165aec2b4a95d982224c132cba982a140d6ecf10a9d8b765bb432ca15494d2073d60b16724f45c8a35bbb4a9a7e97aec448cd5c95a2f4c14d891304a1117035bb3e5b17)))))
(br 146
(br 130
(k 8 12 0x15d4f49e9364a942bd0af8599e9eab42b4b94889b7b85ba459e15e17acf2bd3aa11565d95e2f4b70e2af2ed362dd2f16e49abccf56a46172d24e50d276785ec9dee2b49d1225d93b2f12220d3acf25eaf858ad1b414cad938cf2be16142a350dee95a069d62c844092209f5c8915ebdc97aee8633c48ca56e40c4e95b314858a274ad02455b039ba3c4893a2b5772f13a2b522cf14b97838cdd474d92f2073756abe170920629cbb918a7246bb09f91bdccfa188d252679b467abd6e3dc50b3c679be4e142bd27433d0657cf4978bd678a11c55e9b8585094642d363dd394244dd755e8d109499815085ba3c6f256cf81a758ac1)
(br 100
(k 8 13 0xaf3e95b212baa915d3ab052d0ad54c244862e2a4af79859c7c79abe7a2bd1f0f25795248bcd261529b182574a957cf4484f20ff092bd52ad3ac2c175362a4b99e854a84b92564dabd1a0535789babd16792c65791684aa55b150918b8912bc8f95ea90a148c5c57c2e4224426d230b968a926c3c8752827957ab62aed10356a2a2b61212b468ad3cc55095785199645d5f3d3b4578fe15f374591e28d0e297131171542526ad54b145589b42d21578af40d6e25a81adc5bb052a2a42a63eab22a4ad0399adc4d946af50850a5620537154248b9035b9562a52b57c858a20685cb421ca350c550913f3f89b28cab8f9334f8518f74b22f3757c855a9d)
(br 85
(k 7 11 0x2452122a9313d26e2aaf284889432311742d432d057c8dee3164221296c4457a5b215c865444919ee4e8f75e9c55211196ae49b488314b79eabc5e8cf5b936911ee67829bdd7aa923e51a2642dee91a75435d0a5c7d524e9090932ecc5368bb3157aa9242485429db085ea449d13a5eaa537310e236876b1c484a38fb14bb3c8cf1e48f99ea14e85dcf488bdc88bb45da3c45d765e98f1f33d22ad)
(br 80
(k 8 12 0xc513b1f1036093d33c56a7ac59c89d3b4b715ac590c5c31cbd7b93d17a24d8ef79c87ba725511e4f54a7bd75830b0a1b3e4232cb30cb3fadcf245d2f2dccf15a51b16c619e5bccc28caac54e842d7283146c5146cf7b8518df17146cf2dc59c2d5f151139f89f7b8f742cc59c87b8f7316725509f9e89f26dee2dd475d6085ba8c5e96e28d8a7913e26d7a28d8a26d8ef714e5197a6392f5ba7451ca628d5a51d3685abe2b230cf19e91c7e063b493b3e2e2cd2715e67adc6795f2b09da38b319eb72aa6c4e91f3f8b75799e3dd2f45ab62a2cc59abc2dcbd488bd2bd3a275829b09d5b83f9e44ea1d8e5789b67ab6172d)
(k 7 11 0x1763155e5cc54315462657629cbb314409851157c245b89b5e876a2a7ba7c899eeaf5c8bb23ea71fc29e2a455daaf56a44958ee2f4af4d90962a745b8f71417bc55095c88f28c8fa7ea72dc9f2bd5aa91764e8b728caf6287f23c6f17ab7206a306f418c529abc9f9e8c53dc57aee562f438aec9d22e5855d8fb1536c1)))))
(br 152
(br 130
(k 8 13 0x13ac509d5dc3c4bd262ccdf0b13f5d89d13a30b15fa87d0443d7a215139c893a7eb921648a72a8a259a27222c5e9429d93a7f137e85e9b42f59e629769d172cd3f642a727a4f463ab42dd9e25576bd48862af6420b748b3c5c9322acb71bd22bb9693b112bd17b210418de895dcb53a1bc44d44a497acf17b0b66c5c5996e216915e89112f7ea657610ab71fa1fa774b53abb13a43d2e22641a759e24487a5e1624485a143799e9d5daf51203791ebb226172d08996a341861642d22bd0c24690a42cbb44a52fd5c84ba246585ea5e166d19e6492e9d5692322687a4c3255acb0594c29d4485d92e3fc8c9313a6f4caf58b09)
(br 135
(k 8 14 0xab62a7491bdc2adef2d0b344b3433c1b4a97bae4369135e8b72f53a89216ad0cb5489d11349996a99a827c84873dd13142a342b16ba8b25a4e99a2f4b32e4a113ac50a30eecd67daee6958678cf3355650a4c55977230cf5493a32ca0a4cab66cd55a9908d5d96e0b750cf47b90b9eb150a5345ccf442af425cdaad27aa190867890c2caecf50a8b0c54390b37bdd52214629671f15144af46796e90a853a2ccad4ac21c9342ccf1968d2cd1224cab56cd42dc9faf4b34493f2cd7247c831bd533d66a9c2769a314a6c2c2dcc5aaabaaf896acca3adcf50a4852d25acd0b3adcf4df1710b24d765e83de9b0b33d72628b713a96aec2f45d256161759e7bae44eb14ee33d2d95851956c527488a34518b97bcb512156f742c65b3c42d265b818d9e934b91f469934d1237b94d85cb55b09)
(br 100
(k 8 12 0x3352d0ab7b85ba4457dee57e7aa916e9d16ecd99c4c5552d45c2c19ab33a91f558f71573f1222b53b2189bb49690a2cd9a4ed1f244cd4b61627628cab8fcf45191e4393e26d0b5596f2d4e84f642852ba9d23e5593b47d4665aa58a14228e7296a145b896a849ea15569112d5b95a9d08996896a55662147755972cd76c5c3aa5e4b43f8eaad8592d25ab911fa892d3aab5ee2dcad4e89112238a14b30ee42926ab1024b92b1467748ae425e3e4eab5da15acb03892b1f5588551bb58b09)
(br 80
(k 7 12 0x42c53a664dd171309bc4e669fc5c85a2f390ed91a161da4ec8e2f21099cfcf7898f711631dee17a9db08574dea931cb313abd2dd13139bbf4768c77b82456eed1335b946cf1275e96e9d8b8b731c2658f1f08b4b97a5bb3e172d)
(k 8 14 0x7b8cb76a44859eea927485a2e0cb4fae5dacd066946bb2762e85cb45c9769a85da54ad2e65b091da3b4f733e5a264bd15a2e5da2e59f2d8585cbdd0b0b967a171f0c62b48f47cf62ecbd2e4de1ee09a9976ae4bd4fc8e12970cf12a66c7e162f43b67e2f612152c50de76926b97b9948499a4e8ed48ab421535848bd47dfa89898cd18b3910aed8b8bd1523b6124459a8f088ae5ee9f0ed9c93345ced66851b16131f9191713a7bc4c9384fc9d1f4fc3babef723ead8993f49e2ecd04e8c57b9339fa2626fd14623c9f18a76cfd1f898fd2ecb92468fb15ef09a08b711f858bb2de2f3d22e76a6c33c39a762ead11f42d7624d5a992be91a2233d1f85833d6e9528e2e891ee1537ebde12254a30b767b362e2128bb3d1f85ae65aab)))))
(br 137
(br 80
(br 158
(k 8 16 0x29c7d16e62c8457d2f45c5424d724dd6e3dd1f55bf433e16628b7314295da62a1685908b706f31916c542e2a08aade6e7f08b214a6c50dea77eabc45d335e8a75b827c9333ca75c8ab24d7b2742c3b4a7ba8ed9f8ed57ade422dd031ee57a7c4fccca717a29d1a3fa168b8a8c91054994eb90fe4995d7694eb77ea44939032cc5ea2e2a0531dd6e9115e2075f2bd6e7d90a7487a2e29c5b9be821232176855bdc62a2c6299f1711112f57c7ebaed319172168b99e24d6f3715ac99991729c9183f94eaf3de826f1268b65aa42cc678cf5194e2e28cb313ab733c99a4cfa24c3d90e4995ec54586916e7d2474719e3d87b5b92691d747ec154ec1)
(k 7 11 0x16118b3916ec10a73150b51cadaac842dcb931652256a931642ed256576521828bb3c2b55e60c2cc59cc143dceda096113fb98a73168f559089326ea726ef726e42eaa8911295b167242e0afd11295ada3dc32a2c14cfaaf057cdd1676ab6c20fa7f2145e9e44598e9d0792464e2ccb751a24999db2b15e4e84fc9d162dc7976ab69315))
(br 100
(k 7 12 0xcd3045b89d8b86695321769153347eaac4e99a45d0548add133d1097e915768fd126ed2ac7b91576a7d223b45b8859ec851512676bf55e13f22d267baac24ddaa31da459ee9f66ae44e9498a89d0752764224d9a8aa2e6642c9d8b9554549d849150a9b0c85daad0cb1029d1260de40a7a8f24d96a91fa9e95aafa08cb1269d09356a7aa315a294b99eabe42c5)
(br 130
(k 7 10 0x25eaf5cc542b62a2e49d9ea045c88aab6921735d16f179ea4412f5dbf53a424cd15e93c555a4a422e52cd09f24caf97a4f155c8fd044af4c3090a36592679102af1022257a57a758b4112911653cf57227b0308d9eabd8ac1)
(k 8 15 0x6595f2918a569964e63f35282424af17a1c55eadb0c5449d15a098288cf4212eda0a424a490b3ced2b57229ac12832b0932de82891153ca42ad6289191aa70cf1e642ed049d5e5e20715112569e56f419ec3c1524e9764557a2dcbd488fd88a267a2a420cf4548c74e95d11f7347d0a4991542484d757a890a354a7b2162812653d866e9ec848489ec855224e8b8a88b3dd9b4126a4883bd5447c938490f459ee6511654dee57cf64288844d5466871548bd334c36108f27d0f45885334a97b93557cf6835d2825069219e49994891db23061668618ad06c208b19e9124ccb21093bdd9a244579862a10a48bdc9390d067a555c91519a47e1223e718ad045e8b91e63f2121266c442d9238890f33d264f5155ea455aab))))
(br 143
(br 80
(k 8 13 0xf74f50b45c2bcf74fe7b1121e22e81cf4f748eba09f99a475d88b0442d266292315685a1ea71225492360c5e7b3922e45d0baa8c576857e83110ed9d99f0f1db0b2be9b852d7677179ec8422451b162e888afcf555909174bcf722e5765e7bca459a060a757ce62f3d15512253cf62f219bbf49186793a3fc5ced9b8519ef615c92318e95a9c2db4b9c937a6c5c5c94b4162849ccfa59e45c91731966a313b3ce8231646f7a49431ee5cc9c919e6818794f94349d666f0af4fccc0ab51b14f21fc408de3f906c557879aaca32cd3b1707f3154a45dfaa79ec54519ee9582a93a3cacc939fb2b25e7b89945cee6791751a6c28e2eada487e89731e16991223f99e24459a8d13170b948bb6aa27cb343c65c0c1853e819fb3310bae8a3274799467fafc5c57966216915cbb67b2d)
(br 100
(k 8 13 0x117504c29d244519173c90a66acc55860cf62e849212cdda9513a48511669210ff152a426ca33f912cd22a90a762e24238d5612454a0c242a6c32176ab44f6424f62a07d31a7c7baad9a25c49abc8a9fa5793d4899a9f13eab99855a44af0889519ea5a897ea8e2e216a0cf496b3448bf515768932ac27c93978937babc55a5c244aaa15faa384ae43b55211754a05fa0c74115255841cf52f57947178a9154cced1564d99627aa551c5e420569c62b510611e55e4e8715487751d04196a9aac8612c5)
(br 85
(k 8 12 0x14e8baec4b92d0fb15a09220a9a0a2e7988af4336228b8ed4252e950898a828d13179e822e898ad2cf71fa848793de2b613893d45c3c9ee54c544694628c51aa5db09a09431173ba8c7eac29990b1444466d06da22284a8c96a82cd25b21aa9211524bbdc314fa7e9daa32222362acdb0890cb43b546425ee66d04ee4b4769fa96a8c549fa13f418aa5af7448850de53a444ba5448e22444673cd06f7121506867992114f1145d0a24285254911068d33b347687e952838ba8e7ab91153b4f26688bcb43cc5496a83092a245682cd38866d545189fa1ae6422aa6d22a790facd8889517ca7126b917649af496aaa5eb1d22ad)
(k 8 13 0xa914e9d0cb3789d53aec6690b45d829512d454f22ec4fb2d520fecb29d22ad1322a49937860a54f7578f73354e1c48496c769e6389cd3eb91170f36113a3cd062a147418488bcf582c513d8193319aed888504de3193ebd07b539daad0ed4f86f3b4c6b90de31b162a282b93145c98a0f2c55ec561209f2cc27d9703a0af484a5490a1624612ad14142cde42d3242dda42c57edb4148612b996a5c5491a76895a7ea712342d4ebb0cd438ed85acd122cc2a51a9313229d7a65c8c1328759c2caa8ed3c95146b3d5a554539da8d0951767737c8c9099a3b67b0b0e6235262253d41b3d721daa31325392176a4c4f6832318290c2c9092127ac151b3d8b0f))))
(br 135
(k 8 14 0xcf3b4849174259e2a50976ab47b99a0cf4b9770917691176c13351a33c57a4d524a4ed4556e1762a4cd49884a4d6f2922e84b3c5489766bb6aab90e649a4667893126cf2466f54882a14609bd6e15ef72ec4456ea7a08a70c65baec23d7653c8c2dd3a21c6f5d8b753ace2e19ab908d66acc4695a11acd5caec5d972a90a13c8b92a95ab776cf45b99e2dcc68192340c425434392e635d8a8aa48bc5453c8491c2596142a721c2854eb7398c11059d8b693471182b9152cb97d0454a42ed1538290597c2526c5)
(k 8 14 0x2e5767bcb4538bb335db1115a629725384fae5db150af5d8bb304af6285da3c7ba7caf5cc244252a445095687ba7c84a4288b3d721ee76c55110bb568ed2ec8aa5af75c85e857d44e2a0a426f62c26469713a6299e3b62227b39272fd1da67cb62e22e769e5213dcaf33d2f1da16f5f2bccf8bcb47694f238aa848885b95e629735f04fd4572ed8a82bdeeb90cb5496e11b154855ec58484f96e57a740c6b732d3e97bb4658a8c555ec58bb248a89b2dcfd19ec590a824e45b8b937aecc533c4e467d25422846297250abec3158b8f71ee678812462aad09f7b94e2bd414b51a33d6e4a5fab915ea086f4bccf126af9088195e8d60b161305)))))))
(br 132
(br 146
(br 86
(k 8 14 0x2f491c54499966397af7126bb12244552cf16e18e4fc8cf37b9212465ba458a0b781a3d2f18e909e6598b781abe162dc8a9112f5ee9f1522ed7b2f7d8c548cb7073909670b879e485830af4fba390f9a83d8af38a62c717abb918bb5c8b72ec91b1482b3c4bd1f2be46c71ee42cf72eea224c97adc5796f236284d8fe1fd5f238a8fb18b051372367af52233c499670b16e85c4412f99a1e22fb13e5b9462dd7623c7328d9f2354a342ed03388bb18d0b4089aa7d7248c57c2cf340d2221ebb206a5a7c43e224bd76b713f2310347a3e87c2cf313e4451e40c99a1f1143881a0546cf54ad431cee499212f5721268b31c42e1e8faf522ab12b4d4a9ab8f38192f207238f8f315240c8d2f8a9110a957c8488a3e1ed5ec715e4863f0385838a43031e61c52643aa58ac9)
(br 131
(k 7 9 0x4a421e9d44e5262d4c1569d5491f13ab5a58ab9689f7dd1c2a4b32f69613a2a58b4b648c52225e96ebb18a2f4b35d94d19246d4552938789f14949aa4629762eca949af5f72f02a696f75a91527454b1592f3)
(br 149
(k 8 15 0xa93044898254af64620abd79bdc12705a381ec93a5d1de61e6454c53d9774718a1c42f52260a6d6a3051af791abca5992829f615ec52d44e98ac97984aa9c254bd3049d5b95e53b144684a97a548e28d152b55baec478c111a54af53ef791cfc6289f182af7b8bd5d91517a27e9654bdc91aed6a4545495ec5648126c14dbdc5baec5b88d17a6f5d89111ac13255ec58285eb140e631a7d7af72225eaec5c8b95d952937dcbc2f4bb0a93ca4e522ec5b9ee274c12bd8a315515d92911a3898a5cd455293978f70cb5487b1bd7aa71525eaee470f0912756e09b5ea458a244c12e4a97d8c51363eaf45da644f9764155eb921e91aa440ce25c98a43e6ac1468a597681cd42f522b72a56acf)
(br 77
(k 8 15 0x16f03156c71054bd8e41606b50b724c49b1d03829f6c5035aec5dbdd6a33c35ca60a2747b976fb1ee5d86f4ec152a15e48d063dd371772f37c142de5efb62af4579765e842e46c72cc7baf4c521691a5ebb828bd7d85791f49b1d5616681aed6a9918a6797a1eec59192352d6a2ec7bb1cc52f5f6a92062ec9d5e8bd46c2757b2318e2bd7b0b21703828a72069d5a93f18e5ed1c2f646f717acf0f733d292757b2f7db040faaf2a45495e90890c7e06758589130447d033e91aaf12f4aaa52610557c0c2ae3e954e92f2acaf09157c0c145214eaa58ac9)
(br 176
(k 8 12 0x2dc578ab85b1c85acc176b742cab48932bd0992758e47d661266d2755271057a228d5490b59848d6eaf1f6a95eae4548a72bcfb2ad8e4142a65efb1322bd23235eb1464a5e8f8bb31cbd919031239fa5ebb246818e25cb3d6e47c23a97c7d934b3ec4a8e27b871678954ec8d522a4af12f5d83eaf55e2cd320bd30abd730513248572ab166578955493ac98582de0b3f1931f0bda58a9648992a5f72f0325462dccf82cfe062bcab6389915e5ba457b23629dc5e8c720a4ac0cbd4694b19e79cdc9fa8e67a5efb14e5d9ee8186d2367e2357b23548a72bc184a9af5211270357c144996640d212422460b5d57b2447d8e51d1f90aae1665)
(k 7 11 0x5bc14fb48c930b991aec7d96a82b3c8596a1324e97b0b8282a56acf17b0b918b72a5f72f05cc2e0a1532f7d82bd32c716aa91224a972bd91bdc8590b64854ad4c991c7c4a92f42d3a275661266d12b1d27552244a912254ae57b0f))))))
(br 98
(br 94
(br 88
(k 7 9 0x85a4c1bd36256936381e5272b57c143792619e9b24d5263bec1bd3641d3f1271f639072549b57aac83a3e31c87d4d5643c958639bc7495c159e47e1619e7320c3787da6f356798c95a4e5e4bc18e931f10f47cabaa6cf31cc426e869799e1729babd1f3dcae4697)
(k 8 12 0x6f1ac1bd12830bb3c83cc84858cb679852ead067c852e7d895cc61e1fc1849d8b9bc919270f82a9c484ca4c5211e4ab91841d439086598cd61e26b2f7d8919270f09b9b90610f37a2626ab24697bee82a91564852625f4120b3115641d2691a6b214b84b891a5cc34126a25e5a1e60b2157ae49791f85857ae53744c1ec63578636792f9887926e638fa5e4645c4bc8c97a4c85adc5da0e24c4aaee6289cd61e21eb729689b3c44e6a96cbc0f231a5d9e12f2f3796f237d90f1bc9b19e12f2324e6e24e26ad1492e4de2e5262926f2b626af123a494724d4928e95126b99586f988a498c6f89ade0a91))
(br 84
(k 8 11 0x31a524c8ea6f23e659624ad313ab3c4e90b7e8a0bf445926898993f173350ba7b97289abe0e45c526471d09bac451d063a1363bd05da758faac4999689a5621c95a0e932ad3a24d5a54c9347e3a15b4126b071272b47ddb0f0cb679492264399f359786f13a81996cf918cb1972f2ac87a5e9325e65a06cf8ebec839313b9365192b44d0f26295a2765499071be061dc484eeab07548e7e81a2ea38f8558ea8324c559270712638cac24e57371163b52656c4d5e4d490a571d48c478479171d226fd37c5c98a6a7ebcd96c9)
(br 99
(k 7 11 0x95c14fb48c4dd23829f64bd2ead11a23f2365926a70f73786144cf74863eab06f829f632c935391340cfb0f643a5c81a3e8d569130f6379262569389c155e9112613644e0a8d57b049791f9192d4c4ad28e4bcde4bd272b828931324a9234b9271f20e4aabd562adf6b1)
(k 8 12 0x414415135b95620cab32442c4d472d09ca44c189abc283134c592cb09325ab95592d304911564999699878912644bcae0a2564da147724c5bb2c89abd93212463fa7e414c99795e8f8829932f43c55a1e64c7cee16ec923aab83864b2c136b72ed232d197130a3559931f193078b8768c14d92eb10b14b8938291aa725a43d962ecc609d82c3d26b704e4bb82adcc679858c1526af95a542c61647d9e25c1ed5e4a8913054628d631f9184bac41632327eafc5e3ea30de3fadc244da5190712e49cad6216e45d864226aaac5e26af6491d0b13f84ad7e3ab70953fa7f2309758b3df64742b4feb70b73fa7f2333c09d4dd6e8994c4c2ed6e2bde608b0b645a556e6f12679abe8e22c5792e499174767cae0b03))))
(br 92
(br 149
(k 8 13 0x25cbb1931303eabd924bac47d8cf2ed6b2f0f7454ed79882c5423e97589ef2d079d2d6aed4f8bb29ccf1da8aa7c76b242d59e2d497769772f0cf21eb31da2ab5f96a7d2eb19a9c45e8bd4b8cf12e81255762f54e10545b3c3192abb0f74157a4aa4d5e44cf340c4465e23e5edb5ee731f66491582a4d3e20a9f1da49cbc2ee1e57c5c4162a76bcd668d14e24c97a1e8d5d8b523487c4d9e15b4b0a727caf4692f233ee2a1671f24687c449376aa41da5d905539be2e17a57a9de625e3dd5ec912957c152625f1f1f679a0af709723f4b5a8b0cb592ed4fbf42c4a733e0a24cb14bccf0b1a38254bd94a2aaf49849abd9f0519e76c3cf22bc82a9c57c5449bb44590549b3d1a3b43e87b4a926b112949abd92b7)
(br 131
(k 7 12 0x55a627990f47e5e4fe520af64ac62e2dd0f326434d2664a60625f4b2c62f151927dbf48a889ad4c943dda4bd172ad762bcb32f425d7a25d3efb43c3b53e27d2e45d5ec958cd45ea422cc598fd90aac525da9fa39293b56e1cd15242972dc90a92939784fabc5993eb507747cafa5aae2f2d)
(br 152
(k 8 14 0x19696c842362265c5c4994e24297a5d9ebd1da88a3e54864c7d2d9092d153118b885c152f0fd30c84a95e896c2cfd22c859e622d9e33d5621e8b1fb3f49aa47990f47e16b3146889152c50b1710b9090f58879a9c9333d52bdb999487a3e152b315249aac4bd2697858ab2cc91a1ea911b175d896c8427d6a2a5571313f05678969fb217b82d6262d65eb325a28e4717769dc455f6918ab042e1f119aa3433d6a28e2ac939fc45f6fd5493f20b2f2171f2170f598ab10588a34ed0ab5b89585cb62e4bc878dab110b0513e27d2e2c51341556911f62e88d89aa57a891234b9115a89122cc90e23088fa7d6297908bb28c5a91a5bc4455946234ab5d9dccb8b849a5c8fa228d22e2059e4453eb5548ab11346aa41b51248935414c213e499fd6233d1f31a5d7aad)
(br 143
(k 7 12 0x1670b1562a64667cfd0314e5995651c5c45d2a519ee40d1712d85c86aa7724648e060815aa5b4b545418b9232170315717aa8ed1da7ead47e89785cb6928904891251c5dfa2cd1740c97c861642d1727e4be2eb522e122fd90b248b917a697b23a8d84918b0c8c42e5a55d257a42e421270b818c90c639946b52ae2ead)
(k 8 12 0xf73b57330a83122549bca08bd216952a6e6ab25a7e911205dab51fa549062a4de48d414152d5590b2a459952ed222fd5aa244556e8595242d0311e67aa4548e29f5a845cd4b742d56ad111769fa33ced43c76cfcee42d2109176a163f50b90a542dd9f03252768cf5a88d3b6463b61ea9b982d66b47197331522d66aed22f0b56d5497a2e267177e9372cd174be1645c8aaf43f59e858b315ebd27e2b0511a1db177e8cf27d52b52164b5dac9b388929c54bb4859dac922a22eaf85c144a52d5ea7e224ed8b89329d0b90aad162528a9294551a37c1476b249f85ea4d5e1dd9eab5bd8425d9e8a8b132c8a99f115684499f114a44f95611b294bd2621f13678cf56cd55226a9689791ab43dccf918cf94893978a99fd844999e3f4b724697aa513495e85bca415aa33f8519fd6e4fc8c24c8b5b9139fb3e06fb)))))
(br 86
(br 152
(k 8 15 0x88b1c5d952bd176485051da87638bb5e8f318e5ec8ced25e909ef3512196c2c918bd85c153227c87acc8f92342e5ac724633c67c8d3648d0f9a91f33c59c3e16bd5884857a6522b4154a5c47d8e31d7622690adc8fb1c42e1e8faf52223e49aec26b114f92d8fb1c8798e5d91f43d22bd58aac1671f5d98e2ec44e6a829857a0a744e2244e3ec708b2de26bd489111764390f89af467a2e44c8bc7e474d455528d20a8988f47c44c5d8c6cb43cbd8e42ccf2472d1023dd1376c7c4d4ed978bb8b99ecb4c8bb33d0b48c102758f8cf65c5c858877b8874491132d9f352168b99f1554ad41c65e95a1e8986387f27e8eb11e691bdc79a2f1521f0b9683abdc3dd2f38c5410f38a5cdab18885a9468d22e908e24aa6c6392f0b2468b9178aaa63e1464b917210b797acc4ec5c1c52e4ea7c8f8f37b9178aaa596c9)
(br 164
(k 8 11 0x5d99e9b19eb722a5d867c556e1772f85c4c24cf35793e3b4f72ed05978711629b2a59e3cd2f83848a222f5627913f410b150e5e2c6462cc7733e172d8fa5c2f53e96867cd50b19eb7898c70cf588c748a6c33e6e2c65b0b8faac47d0b3dca5bb425e5e8faec9ab3ce20ee3b6832f47c9f10ecf0873a88aa1ce22dc9f91c4489a3e44c4f99f2b47e9628c3ba7c8f9188b28c8f33e6e815488aa3caf22ab722e2ee5e7bc1c5596e0eebb40d3a8ac4c4bd8e548ee88c7c81843a271554b3d22b5)
(br 170
(k 8 12 0x2ec91a2e8f192445da3249758a7c6492341576af22216f1176c3c588cb8190332d1148552cf2422ad1145d7609fa3cb51132d622232b15e65cd5db0724621f1d445235d89f0919233fd1e2248d96c75891132ca940d9efb067cd68e2ed03192cb999114d5da23c4696a48592af33e171311716289b1d562456a6489118eb1162c9ae8910e2c91668b91748d0b63ac4da11b2315163aad0f0e2c94a88d2464fd1388ad43ab2467a570f5483d92264c2e431f)
(k 8 13 0x91b1c122cf9baf48a891c566f030914d95214f43196a95a915468ed6484550e49cbc768ed649529f13632d52cf198f73b515458c9079a38cb2d65f151f65a8f764c76a22ec38996cf20a768a98aa3496a2a768cb54ad4c95bcac5492d3b45e87f1ad5315469922f43b5154fd0c4695664c2c8a923a6aa4663b51512f8a9da8d1927daa44b60a64c2d1620696ccc4695664c2c64bb44b51a5aa07155bc4c6488daf889cb537272c985845d0288ad43c853c551a2a56b2307ba5e718eb26a31f))))
(br 152
(br 74
(k 8 13 0xb12ecbd0ed8f8ed42c935b97a0ed8fb1c4eadcbd91aac2eccb4e92345d0ba684fd4b545761766585cd57b0f18e5da9a445fa25efd5ebec48d762ed7a222a6c3c91b1cb75491f2f45ebec59976a6c3d828d0ab5d8bb21f0b5e85d9da85aad6e22493126ed2ccbd24655a1ebb4c891c7c2de2ebb42d8212e55c44a3c8d0f1e6919fc4b9f69b23e45e1f0b2dd632d17631c7eaed322165bcb495a756229a7ea4c4ad3f20dfb111365b97643e172d6089b1173fa1ebb1fb2925e45e1f0b5ec147b8a949894a4c859ee4ad626dae824ccb83ac449996f72428bc7e9a16e59c2c5ba0e30536b196879a1647d36b111f4daac8f9964d6ae43e56a921654add3a22f072a72b26c3b92622d0aab25642acc5189e4852b25b1742adddac9)
(br 94
(k 8 12 0x67c7d0f23e87c2c6797633d0b87832aa44393abb0bb24c9a41bf5f64d441bf48896e8a84d9aa1d6b2f1358784e9768d19efd116a92ddf65046526a3f68296a455642d1525e9f92f29d9e87917350a7678cf85bf496a2ab75ac4c54556545f65450b4fc4b9372f0ca26b3d6a4a4cf2870b879413ec8ba1625c9b97ad62a43c2e8ca9b11754d9e87c2e5ab121e48d17a890f5451a25e67cac949765459f231515da2b174d92f19f137e85d99f1348d2b28ea8c5c67a3453ad4ab5b821c932dc97a4cbc45a6e20e2ecf43e1705)
(k 8 11 0xcb4ec1428ddab5105608cb16f2d22651bb56a8b08d5b891a22fb1ee8bc15829f10b96a1e4b60a1da87cd59625c6d3b5621fb1f2970b2170f22285c1582b304be469d5d98223e9d25a11a36c8e3e47d3af755885a1cab1fa48e5a42e2af71fa76876a1c21ddacb9b8ed91cbd6a0db2d12248c85cb4da4d439c2d6aed58b1caa832e6b415553a44d0f47c26af728d0610ef753a2711468a33dd1319e8fa16948f788ad444c67cbc2d65ef788bedfaa9)))
(k 7 10 0x256b10f2bd11f42d7a4ad0758cb44b512444770ee88a6d518f8b125e0eab18228f231365b92baac7426cb7a3cb56248c27cbd760b1304bd97c7413ebd97c442aca96398225a31a6d7b237bbec8592b5d84adeebd22695aed223ec9b103214af5bcad6305))))))
(br 136
(br 92
(br 125
(k 8 14 0x49adc66b3c7699e1fb478a9629f2728a92f3348aa5a66ac6a22268b0cd769495862aa35b96109542a252b7ec5c7e8a324c6688951adc8b94982a7e2a24d763344f89fa889f2b4cd3cc54a196f2d58866915334e34307b24d5a608ad66adc94912fd67c0c5593e5b92e1627ba7c978a89333c8925e977e855bdc9fa9cb11fa5bb3d9abd10f23d6e22d9e4cd2f0e32b498669ef510aea4af728c49b367eed0f79992b19f311ef299fbf4256cf669ef15b089f9ef5d04999e654ae52fd2721fa66d85259f8cf27c9395bb47e95a33d9a7bc54b21168d8f2cf3dd1542aa42c4bb8b87f15266cfd0f17b2f499170cd539762f5633f22b0f55896ac424563154f8a911e4b83296a96ccd3e4b5272f028a24657e9522a49f5a95596c4c2465ab12a2968a95ab359f35)
(br 130
(k 7 11 0xa7095abd164ad4e9312b8aa7c4fc5c14ebd485562c48aa9c49642f74f88aa427167d0c42982252cdb091533e561663357aa7166b522b17988759285ebdcb54960f272428a89592183c54cf458cf9292d25b3d334b194795a0f15156cf8b890a4492a2695b34c153adc13e57a4e5627ccf5a822b5f4fcad4e33d2b13e27d0655cf62efd)
(k 8 15 0x1171ee9f076a4a7127b215482cd627bc5456a4a2dc45aa67b2183aac8588bc7dfa48459c548ac0cf7a0866a2b172d46691758a2b0313349a2622e5aa7e3efd13e45bdebec9156928cd15eab25d7a01fe7abd3360f1510757c2c4ac9781b3c4b95612f0749642f74586799a4bcac5593dafaa27ec5dda19f032067ba166d12f5d99f355acb447d3d157254844953e5392555af5ee2d4678cf9fc96072312509392af433d0b92c85ee2ec2dd169333c1d61642d175d9262949ea84b567c96061663dd165e8a94d64a2a5da93121a1966486a6ab093928a976ade0f0f)))
(br 80
(br 125
(k 8 14 0x182a733c5aac45b962950a4936b52ddda588b12dcfe13e60bf425546b75384dd248367c5c3f848982b74987913eb511e3fb35622c4588ad38d0c5a89360add9f030cd3f92d25a669fd623f4ab5382bf5d3f66292a929f7bb1c29d9a29c936092225c9b122ab2c45a982a712d4fd0f4889b60a4e523dc933c85bad44d96ec10f287c549792244d2f98bf51222c1ed6a2068924d82b718266a6d9ebd0c7438c72dccd3f8bd27f3d13197bf487c552624c3f50e89a24398b749cac0735ecfd0f3d53849a36b776824cab9eb242ac9b4388e9366323a734f92f4944cd2fa4a4a7149af420e8311d99a46734f841cc639a7d56c77b91d1478ecc44fe664cd37252061273f40d0f3d0c6608635e93d6595630499a7e8aaf5263343a8ee3dce2bd4dd259ea9)
(br 131
(k 7 13 0x2f431cb13dcf32117a26c5eadd12b524217a871e62a17aab7b8ab76aa47b91d4f5821174290b4b89154cf51d9092527b178a91566b243356224acd24b217b82de92b5292a8c5e2b05076cfd66182938190b638ed0cd8a9fe2e2ad253b44f68f172c885c951719aed4a83362eb13dc92c2e42555591168b96a8922f295ecb41fd0e2ccbd244c12a5262872119abd1daa9559252d454bb56f0f)
(br 130
(k 7 13 0x15b32d490cd8b9495aac49311a938913056e13eb324dfaa715e48c93539495a89ca6e2ecf04ae7a5ece5151234ad272cb34fd538cf1fa815244d9fa5b99ebd5a85a92d4e59ab11639cb3caf89b41a93158bcc44b4cd17ab55889ea4ec1334fd2529ece54e33449e0615f3dadd7ab527293c5d9f1310f6694e48527123a492363b35ee304b5252a4b359f25)
(k 8 13 0x16f2121e4cc57e92b55883d96e2f91f5f43d264cc2c596b567822f3d96ac45aa2ecf8981d454cf61f0b27e87a4c28e4650d3d87b3e4b0308724c9f2ac90cf6828793f136558ed13631b353f4991899cb450552335db49139304b53357a2434109f2ae432354cf6261931d0a926e468a8b596b1e622bcc11568789f2ac5a99a9b91af455a5a22a27d9aab91b1c5593f8789b09b4f956c709f228ab38cfe46a992bdc2a5da2a42a59b2b17a27c8754c4d4e4c4bd1364190ea97b8f71523dd7a63c4d5644d31968930a97bc4c4f5558bc7d92fd))))
(br 100
(k 8 13 0x40cc72cca92ae162a4598fb54b3440cb36099a7d49c94519161f6b1639393ed0a1568bcb5224148b0c78eabafb608b32167bb1d6a1394288b8a9fa22afb2acb7156fd4888b08558bed829f08fc5dfa575823f50f0a57ec7d0b5aace7a8904d96e54cf562026cb78bcf56291166c11eecd3e887c0d0b3dd1626c9eaa420f494f552f705bcf5221571d2373d54831c741cc7f4d90f45d6f3d60ac5f69511713e8ba4a2cd6b0724b0311624d524f53e4958efb8a84fbec971f6c72660fe4fa6c8f8b9f6cd5890316a96a1f3b2ae16121336665a8b57da7c0ea38d75134589f5a89326a9f7daa41571345866953317db1deead)
(br 84
(br 125
(k 8 13 0x10f2a32f44c545768a9da790938a89b678c776b345d98e5e89f24e0e27ccf17b2f48d36f708da7e7bad48a8c77ba36ba4fc67c6d155e90f51d3345463bde3a14689cfc4fd9f2f0b59f98ef77e82ab0498af4a4aac32ca787adc40d96a4b3c2a2879e4f714f3f5d91b226795b853a34b53dc89c6c795ea1e7a891761c5262ed562068f1fc40e7b0f5b84bdeebb2dc9f9eec743898a7aa891d3f6aa651e4870ca1fb49449362a26324e567167a545d9133b451c543988b1cd7af74f8478f2bb089c5dda3362a8b5b88b4fc714993f27f3312527241d6b3d9f9253c93d1255a8f32fa8aec5e88d226b59a95131c9dcfe4af725e959398b90f45d6e63bb431d3e1fcf7af93b87c550e26b1b3dcc78cbb191519b513dce2650f74fec227c46ce6879aad48e91daa8879e9e59ead)
(k 7 12 0x3dc3dc7bbf441cf797a3f3d4387ea7b5f5ba24545154389faee06ad1da58d137b81c5498f93d89bdc8a8b39ec1d12ab11f5584fd6b258182d626ad4f53115627c4daad8e156719fc95ef2320e8f90711629d1a5905976a2e9516a8f8b53b60e899e8b508ba182b6bab59fbde6220f3123ead25250dee41e3e711063ca569e95383883a1c5b90e79569664b0f))
(br 96
(k 7 11 0x2072343c2c85eca536fb1ee26e164961e29c94c948bcc60a04dbf6927914e3dcb14f8932c56e1629f4d96df6950a78788b29c3f54e8bcc60a3f48328c7ea9c598bd4d8bd2cd4f3d5a8790f2fd11d4b4bd4d8c746851e5a46c5c4cd36bd5b84bd7a9b31dfb3112a234fd8b89526cfd8189b5e8b7206cf0a498c835ea069fb1cf5f689)
(k 8 14 0x1564c61e081a456e63994797d842cf498af60a0c732bed050792f60a2f5f73d8a848becb31f6bd18e8b8c77d8fb5ecc65a3b45bcf50324e9a92d85b1c4c50b4b94e0ae31cbd1f23e9fcc536bd5aa24539562adda1da4e50b3d878b727a917d8914c4bd10b3d4860a41cab2628390755c5c41d2b4b956ed16e136b71365bcc522fb96a546689131ccd9c8bb31c6793345cfb5e91f63a44598a4a458ecd55890b3d032cc969f6c71032f496b1d22894b9052ac9f2f42f4c755ccc27c9b44c8a99b0782c5c63bb44f93d8198e5ebecf2ad))))))
(br 130
(br 100
(br 144
(k 7 10 0x454b13dc9516e15e4fbddfab912f43d6e24d5ec514939a5a16641cbe168a98a26c428e6b749c3354226d3a56c541431559c2c51b1663171662465a25e936683fb355a12681add3a1f4ad2755e2b45b881adc18ebaaf3ea442ad2a4fd1681a758b25)
(k 8 13 0x3ec3fc5c23c9f1727f8bd241568f2be2e31c60acc818af63a4e4b0b1fa7dbdc4f49ec9c57c2d2b8b8950a35ba4e284ff171274f8ff030fec77dac413f7da4aa303ec956e9103ea464aaf818a12c45088f26d02af14628d6e03d9e98c899bd5e918bb14126b76087e982992d466c95662750b25433692ae9f642e4aa163857a1e5acac378fe0fea34981dd3a7f5bbec5a9826690b0ef514ec96072922a7b84fac4933dc49c55f649485ad56648c9b22b2724a2b56b0b63856d2b2d19a27e60ade729692d32e4f47093a565a0a340b354265d442dcab9c873968a8ace1f0b13ac5102166b7066acd42659bc5ba0e65a7e8e27681a88519fc51a3c9fa4c562f31))
(br 96
(br 152
(k 8 13 0x89a5341177252d44996ea71323ec49a9d1233d722ecb50b787a9d6643cfd246fb4acac2c4a74a8fd3dc4ca0f0b50899126a762b1c9fa4e11659c2ccf314959c8c5216544b95bc3ca88836288385ce676314ad8b327e8e892e458842adc37ac45baed1242cc55c90b4ca565b1713b42e4a3152d8b8b909f5ccb4de335170d23f572a70fd7b8fd62a65432125245c95a7f2909b58865235764bd0f85a652a4e424d330b0699cb3c958b724ccf9fca5423ed0b25a9cc4d2316b2721e1265bca4bba085bc3d13538cf226b75a9f73f27e3ee5e29d3e14e5dade1e67cac13e599366f5886f5d85da0d276790f33e1626cbb2cc735bc5d12bd)
(br 144
(k 6 9 0x24ca733c459320defd53ae4206af2e51624cbb2e5320e6a124d4ec50af24d8a5cc1c9c84da0f0bac89d1ee79388bd27467b35422753915e67d658a42cc53357325)
(br 148
(k 8 11 0x5758a7e96ea123a5ca72ae9fa93093929fa1e6499bebaaf049ade4a3cc33539af9fa9310f49942b795acc2355e11d49abd2a2275d2172550837a4c49a9c9c837caebaaf62b1c628cf509722dd123ed2544cee49566113458cf7db14b913b25228b733c932265764a33df6c53686f44c2e51d95a64919263786f67887a2c679bd6f2508f5b845adcb167bed2b0314e7d81bd6e8b1035bbec4dad42de569fa9d122dc87a0e89a4ccf256a70cf45897a6c4e99eb75a89b0cf81addf64fd4f3d5094326d0b0f2b70fe246cf4d893858611e56ea1049a47519fa0648c678cf91a6c9fadc97a6f0bae9c64abd)
(k 8 12 0x29d668b913818b523aa75e85a9f68b8b353964bd5090b0b795a9c538de8ec5cafa2e2ec5bb3e06fb4acf485867c0df6234f795857c8d2debb2b16b0316e85c5e7ab917a2dd272e57631c49a46bd7b8832351d24e136bd34a8446ae59e28457994284af8b8af81cf467a6e172514e6795e3ed222bd7228c951f695cec3792aa11254dd132e51a1bd2a44d02af8b849a9c8988d24e4aaf6389927b1716e24e7e67bec4d8b79e8af26e161425cabca367c9606c5))))
(br 92
(br 144
(k 7 11 0xcd3f445ab4968ab5e99a56c5c3dcbb7e98a454579faf724e5bb3c5b86f57b151649cb716e2bd26c5a08b313e8b49cc52dc0deaf79bf54f2b0b124d6e0634b926bd62857c2cc58bc1c3352767827cfa5697b277b849abc9697a56a4429d32489265d916cd858ae9f448cb45b89157af58b25)
(k 8 13 0x63ae926b73f4234cd928fd3353233d6a42ccf0fe8799e4ad5e9310f3c95eb74585ba44fd4ac0c3f4f21c4a15a85383ccad26a12c59ab31167d84b917494ae2a126a17e8fb25c1272bae84ad8a93a0a4aaf049abea624e7eab0fe494fb4983ea4c308c68b1bd5e4fd56b7488b709355a440ff134ad2611a858ff534fd2b538a767a8493a16b166af47e99a5a83f522fb29240ad62a4a8a74b4a4c5453bf48a90b2ee4a4fd4ecd13e85ad56649d0b4b51522afd0c515a7db3d0b969fa06f5bc1c33e56fb8aa4444d2344a0e4a4cf19f0ba9887a9ccf958cf9fb357a2f45ea7a8524e22e16b50955d99e2f58a2d45ba46172d1275899e4b48b85b345e94719a9da04bd5251620466d24bdb1c562f31))
(k 8 14 0x24c6f2dccf7d833cb74ebed2b030f20fab74e9490932dd12a766acc2752a1549d1f52b12707508574db154b58ac7103679031fc46ea695a069b20659c9c8a8cf48b14a495149cc5a9a076b37883a6c9ea63271134acf2c510ba48cd9898a9919aa727e4b65efb498a727a98ad4538de2369b67bee46bd0af99e9b2dc5b9be921434712266a6d274c84a926af25c9133466a6d272dd4e2bc4aa8224d4e91628ad2865bd2463b14628b7a4c5e0e1b4f73345d99a2ad5a58d53839634fe721966f09b3793f234cc5e6321))))
(br 126
(br 100
(br 98
(k 7 11 0xaf2be42d5f1316e558a112142943135188f65939273135784eadc9b91332e824ad3744e72af40c5c89894bec94a268fc5d460af26d6f331071373757c5e430311d508a332d220cb8bd8485a264fcaf8ba449992f7d91314655cfcaf8ba867241c8ecac21c6f50850c4d560fea15193d44d5e2268f2bd9717a089791f5595e65ccc4995697d042be26ed1561231f51907578af1166f65c5e42a9)
(br 92
(k 6 11 0x818f31db2f95c544d63e81c2c8fa7a28c063afc7d468113e914488f851a7d9657a4432d3e47d4657a05db1727a33449a3ea3819074ac7109366a85672925297a3e7b8af2568b27e662cc9f47e2f21)
(k 8 14 0xa3113a4adca4aac57d6ecb11f51a042acc18ba7c44e8247d82b30a97690b9c92b22c97a2f1f1178f93389c2e42237290fb97a8246e532b0cd8a8af0891fd9ab3037dcd1f2f90665aa6521fe73171263ce82998832bc8a9fc2e8e665a762e1671f19a22d5657d6e57d3e2a55e49c4ddb219e815628d82898f9138589f07755b1dee992064f937216949bd533311b0a912e9390c1e52112f323b078a89f156c70f31571d37aa5ef410e619a9ec545993e51c7cfe44c1fd9b151562ad471f448b72ac5b9568744ca34ec5c40cc72a6524a44e8ff178a894b1c8eaa5eefb0cd2dcaf8b93e47424e2683a3ecd5982ec74cd54bb692a1)))
(br 92
(k 8 12 0x22e10b37956b3156a98fca447ca4a3f0b5991f4fcc42d497c549aa070b19a224a922d6a18a53cac6294e3fcf543179485ec4c5aa7e27f1f599135e9945991b27e45c4d7a42c2926f85acd6a899891f4a467c5c1bdee53a5e94894a9e2ea190cdc2cc5ac0c5995651c5c4f52f59a064be2f07948b317b0b9889f24c25683af5266793e9720eab18a314bb55c5e432d067cbc76c4d159887baf4679470305396ecf5ec6c539425b94697c5e52fb)
(k 8 13 0x23e6515e9113645cca2bd07a0b149e8f731462c760e24cc50c5498c53dcdf411564a56e79ccc4a56e79a9c4d857a9c9d316c29ec5c5b98aed9ba845b9264f839c5cde42cc54c8a4d1e0647cf342e6240c4a97b1727a1ce93079491f0a97993d8ba9c2663a264a98bb14f716e47cf797854a2463bdde614ebd1665ea66173123e12f4f692b325e7bb1d038584a9533d08718cba4bccd1533d3796e898bca66e26f2f07728e3f4b17af724e8188959cf4948c78581be16c70b7978cf2de26bd44cc56a33ca344c378f75092f31cbd33d131d07baf5262dccf8185eb3e3628c95106978b751b1481853a84a5548a140d2b3d8bca5f6c1)))
(br 100
(k 8 14 0x58c2c146cb163498bbec2a6267d854cec2d56663952ab83d04273177d89516ea8ad42acb72152b2d08bac53e2be9f598715596ecd8391f23ec708f5a99b1785cc449c4fd2d5a41d2a549079681dd473b32d0f09531d2212a9154c2e721395262efb0ab6384dce62f0b09d5587f59c1d9b2521e142274b565c5cc71494a98a4995d50aa5f616663cb459ad42ccee0feb350b344a8af6295947439a54f707355b3542a983ca48b929959514ae4a41c9d04bc1d664fae42ccc72a60e7bab459952a1a48cd15aa325e7da2ca3a5e46cfb15af79a8fb8ba7c26c89a7d2f5a83fa859a4be16b30f742c4b51ab32ac24deeb14495ac798c54262ad43c2ac4fab64e0af45aad8a0ab9ea8449ab4c554c4dee2472f15e2aca92b456952af3cc942ad2a5498e52d2d59c7ca5952598a131454cf43da46ad57c4e1721)
(k 7 12 0x4ac1e5a42c599f707668fb1f73525a335f7170b13360eb38a847c126a18aa1f2b54bdc28454d1345b2e2e45489a2a9309395a8552fb06692b2d8b8b5142cd59849bec5b91549c3d530794ae42a4a118a315520ab54b15431317619e4f55621ccf2ad42a962c3dee2bc4acb50f08fc961ea916654a861721))))))))))
(br 101
(br 140
(br 103
(br 84
(br 139
(k 8 13 0x15b1f751097578fba8ab47f889a97457da74878a39c9397dc349990d07956837a357652c6f87cf6a227698d344590f408a7176ff46cf6425445da1f3d0ea4f8815da368af90a5aae284aaaf9c95355e8a0531cd0237d4d5707322c975ba462bc8b37d56665145163a8b088cccc3a2a76b62845ae6662cc43ee469f1123eccabb222a58814dab4a59621635352dfe177532ff3337c76a30515e224a508b9eae53e2bd760fb45ac63afd09b449162c5514788b23c51c3cf20979c6a28b23c40a2429c894591eb15a8730e661cbcaa98a274ad98903051126295aa321e56c852f09)
(br 155
(k 7 12 0x8dc14849394261b1d0c3788ff90a1a2d451a868b13d45b0df30f09996a619375114e61a4b218285b9464d9e4486a69784854cc3578f32126661d45f2ad082d449aa42a8c24ee4352f4147e8afd461b2145bcc848ff11a56be48a89d90c15422b4f1243050f24855a8ec258a2c4acc861b2b)
(k 8 14 0x1232132f21a928935a9e24349384c3c30d21828f37c847cae1215156be5f604a9d63a48d5a485e7032666192f476132b2424c9f628e1216d869f8f87da134b1f295cbc7ca1a5a986436135787a5c434f942656484b14f88fc745a92146ab4f34adfe08ba1a96f142489caca69469ea26f914658c343166a5791622ca330dfe21a7722de72187a9c0fba9ab5f2495054265624249cec2ed1e3b91d45c8c92a132b7f88da12476870d28645be4499f24be132b1f643458d0d170387adc7f9251165153b33828f325679bfc6194e45bf42764a25d8627cf345895a7462a2d4f05909332644bb0c27a8f5a98627c7ea3c39905444f697999e44f9332651e4149918a50a3ec34ba7427c82bcd1e2fa2e0620b3311a4bb0cb50b582c6c5460a48cff4c8930b781a568f5a9e42d542589052c4e243c9f90a2e1b27)))
(br 124
(k 8 12 0x9531487adc8b89f1b62a0c38fa7cf37eae490876c55213cab41e55aa321e7e95a11338c544692f214c8aaa5c4c91b1512a46bf5722b4ed13330cf34b93347e072d10e9b92f25c97d5d3e4bd37459332ae22e6ec33b4f31550879a049912f4de4a539376189f76a85e2af0f255c20438a428d7ec5d7245476bc43ee5e3c5218fa5c1e643174caec25abb448234fda8a24c2146769fa5455a898889793751a25e23b4af40cf125c40d1f45d4621a969731f4baeca6a5a86c3c22497a3d2e44d4ef32369683490f4b14643aeea2ad4090d2b4ed21e958838b8a5cad0f5b92d2be6e21a76cac81a2aad12f4deb2f34398c43a6e40cf12aa2d42b5)
(br 120
(k 7 10 0x1470f23e29e1e9d14eb1109264a157976425622ec43d2f92abd2b2b13a48d2a588c315e588a74ebce1e16e53a74bb1daa2abc58857cdca750a2dff212beaba5613ab74ac12b1d5b92f438784e9765ad5c2553a5796a978f84c916b11629e93d4ead64f03)
(br 88
(k 8 11 0xa71053c8c50c59da6e837ec5c3149f2b50f3c89f2064de1a6111f8ba6e6d41c24416428a84a907177e84f9e44091645d3e8384abc414fd2dd27999f68488f3ec4a8af36a0c23d02415094f9e62ebb09f569214ac426af0308e479453089fa597655e0717418fb40c28dfe8288b81c5d429d25a82a12176834e847aedfa20a7ec9d39458a314a84a3c9ca842de7249d4221f152a32738a2e1a112a32bc93a3c408f350a1c44887508a547adc38887509172572747a2e06b5)
(br 80
(k 7 11 0x43486abc3b64224e9bc861a8b0a5cb6064561a15b053b6425192140d1726e8bc348aa42ed579e476825d27959e70522e421e47520c8b08b29e4e43d2e818b85b903173ecc322e069d1f6828a5cf52d256ed15b05408a3075829179ece479a5c12e8310ef39e826ce60a8b8692d2227f9e687cf44392e9d0f39e92782a2e06b5)
(k 8 13 0x2bcbb2d4970b598cd49b90f13f1f4dd470d40c3b53e408c39782ee3e814c4c551a27170ee2b4bb4184e9da7113e3bab456b152f210769e43ca7e4e12a4d88d4fbf441c244d9094853e798b88ba0420e2e9f2647e88bbf50218b1790a347e87ecdd1790a555e1161da714fc549e91f8188319c205064f9e48884f9e5033d0fb31503058bbf44f8ed4089f2065e2b48182c247986130d178291f30c62a3f177e81dc8b30a943598a9921a8184c852e2bc33a565da3c9727a82a2c579162951e4152f0308b408933c89782c356ab9))))))
(br 143
(br 99
(br 139
(k 7 13 0xfd29a27dfa2065af9029566fd3149d4387ea253ea11fa2aa21d66fd5084498c2aa7d531112d7c89734c4e912813b6132f08720d3215abb1069d4089f276a97e852aecc57c8f976c845693e246bb2b5321129f5488950b3441857a0c8e9068f3186144496a06fb43903246630b2830c62ae5f41b4d3eb1)
(br 127
(k 8 12 0xa726c8314e908a7589ec19ab54255224d434d04eac44ea350620cd31a7211a641ac4f61ecd320d3e16b4b19a2d4aa8316ad349cec15af95a9da4d4f997856bb64227c936698c3098a2b5e207956bc44a95a4f86141ac5da1e21c562bb16250a0c50ab56a14258acdf6870ad2ecc64987b2ec9f2d85692a66a36461363dab49f6988adbd631524ec84b10aacd13a21d024bc952c5213355a28a794bc56c84a8b34aa610aa4e92a66a35063e49aac441b35f699)
(k 8 14 0x1063f4cd315665895afb424454c5568226224094ab526576f912b59818612991094cad4af12a4eac50612f0915e3cbc55aed0bb4760e47448562ed7e8cd087112cd5a8cd4caedf24844196357e3ab184a4c3c59a3c4fb20c849fad3588a7162fb888993eca77ca7c5da3a3b53e1daad16a49aec76a7df22b496aec5dc8420ddb2b0b169876a0c76c84c29f0974c8bb5296a475629384cbc78876ab5f21f688aa45d95af14a90321b1115afb5884493a769e44ca545393276b3481a220ab5f7dac53f23)))
(br 79
(br 139
(k 8 13 0x3f498a4266a12992a47ea124bd3d389094ab2464890a7afd25d0225cf21ac79484cd46ae46999a30cd354a9c25e5a266619e4d30aaf954825cd351cb45192f1d848a3142970a564aeca906b2cd3d4b864d2d46b97e82d9664bbe59a8915b52cad212b9518fd424ad0b396a12b94b8849fa812847c94321578b966bb44b8631125b1e4ab95e40cf34b9accd548bb2544f4c240d0e44902ad64a7440cb33c8fd2155e1122cca340bf440a77096489c8a39dbf40eb4b56d472d7d90914a84aa49d0d6af418426aa18e776f10214709136fd3383c8daa5418c74b19a86a120be817ed5da6b1)
(k 8 13 0x1330f122a78abccd7cbb50913a5d8a384846a8dda3e47f9f29942464b0c649494d5e220cf17c92121a7cc54fd3c542ed57a1c64972848799c48d4c89912a97a43094e87894275264f3768225f2c3186f387a5c7d98609da5b0c3369669bb4fb7fc9c8489d3358625ebb0ce9d7d93d4bd4b7682c62a66bb42ecb37d9daf19a8893ce062e4af21252d32bb22230e7aa9334334bb3c8f357ac61a14b58e9b09186ff3ce430714215449c6d6261879ac5a63c4668aa84a657624679bc53a1f2c305534de7211e669ac469b3552a7))
(br 83
(k 8 14 0x3e47ca4c908b1485527cbcc15ea190879ad56248449b35f22467f8d379ac4619fecd5489334c3f50937c8c49a46508a946bfc788a590869ac5faf3037aa4549faaf1fa9d5087eca4335f2753cd2ec34acac90899097578af0ea9d61a84b14a8519f2544519e669ce562b52743cdf321176578972d6a23cc61d2d2115e8ea8d4228caf0ded358bf42ecad51c25020969190951909699bc90bcc5091a204754bb0d531708d54854942cd5a921142cd4b92b16abb43909142af1f227295a84339a6b17ea126f8b8afc84cd19b1d24e579d44f521334debb7f897334991fa454fd579214e91d43d9aa10cd8ea1e11d4a4f937a547cb34eaa9618fd3c45096a870f97886b25c7e9e243abc9d50cf44c8154de8d5488521ca925c40a7543212c5e6b3)
(br 87
(k 8 13 0x1da84c34f94bc18e6e3e50e4344cc85a6ff242242ed868c57cbcc204798a1242c561aa427586954b8f31869526679986f943cac3e532628f1264a11fa849093f642c97688abe5099788f2770718a2847ca42c976a1dfe1214b90e992d44a8954b830a84f143a42ed79824261508c962a1c50895a42a14e8408eaa962a5d86b30c9588de57c6f4b9092d49921dfe41c379214c93a977989721c378f68397757d2ec561c0c11a83318991364bae48d3782cd4ac92650e1844291b212e425c8f30a42a9012efd3cb0d2a106c31bd52a125a548a6c85f20418cb5f55cdf3d7ea058a14b7fd144850325d4254bf451c253a14b25e5aa1212324f396a9657d4d55c84d2e728115b649e7217680de8334d2a549ac4d94611eb51848e992a3318f3192a3438951fa2ed729b284a337a056317)
(br 75
(k 7 13 0x8193d2d43cc55214b444b35f2c31664aa42f321a698ed7991d0b578bce061e464a12425da2aa6a86a1c5ae5a9aa432f11d326d64bec6c31212d5e2055a4cb5daf359c1c09d22506b51e6b91e6bb40909284618deb94a8889da648c937d2d3b59820eb6c3192799bd5317)
(k 8 14 0xcd05090739276c98b8c981a8c4e876be503121335f240c5d46ad0c9284418a364a2478ab5f24ac633e42262e81881a259256a8d02b51328487ea24ad3ce2e45cfb4252a58df2046cd54166a7b5781aec155420aa892c4c5418f14255a1db2d1da550ad5898b09648c9294978c29928456a4c7c9179ea256a08378a2441ac415506a10f97d96aad66866a429696264c5c4499278ad44687941a64b1bec979467dc2576b3058c26061465a952669630d3e44ee7a66acc5056279c0e6e16a205630d16af916b03146668bb326aeb3438c3066aa56a769872b1da176555a98669c342056a61c0e4e18aa913aa10bb0b928502b5274a9afaaf3d09d4a841ad49daa2aba8d021fb5723a9ed4552b10bb325524e8a92d6062e4a12a4b117621c6758a0546275874b2225096261b362e8f))))))
(br 127
(br 118
(br 144
(k 7 11 0x14abb2b4176c52b502f11762ed3e2b7375788698aad25e95acc468af97c9ddfd06bb638b34c49899a8d53a6411663ab44595e56d8ef327da62bc5195e4fc5c84a6266b1d06b109d568b75d85da7c57cecb74dd662ecb72bd8ac912a324f34589d56937598cd4f852cdd5e166ad32457a7d6e3349f3cd4ea1)
(br 102
(k 6 10 0x13f410715da645996e4fae431c9f087959064ad3eb3448c718ebb4cbc42c9a606543aec835984e5164396449aec4ca0d8e4ad351a69945d3eb10a78b92b29d6645d3ea1)
(br 88
(k 8 12 0x21c4245bce65e9b8a71a62133b5da1e6ab316e5a97627e4f2b0b734c40ad67215a8b24e9f8a9072d42de769bb4e130d0478f345cf56a54449d024acf5fa4ec5dd44a88b74a93f4b848a59ac2ccfb23d024a96e9daee5a15c699ac23d024aa765baec2056aa79cc5c79932498bb388593cd4e08f5514f43126c52cde222cad27cbb7d8ada544cc74f30f145516ad12f22eb69f24e97a7693698ada868b2465fe5697d4418612184d25fe633b1324e97d06c7)
(k 8 14 0x47856ced6649e1a811f2f122e53a845094e1465db2496a850e2768716a772e4a1868bb22e1432b4e976b709d509e2a7172509e2af4a8c90d620e8d5d946b90bb95bc4a14f91722e870b57e8af2b5e27705088149a1d6a57cddf215e568ad176994a8af2ecad3cbc58f4b042976f99685088f146c914ea140c5c579430d5a8037aed1e815c8af29c29e96939ad431705198485648a748c40c5d76f97e89aacc56be5e33d27234e121e64f976b93c66a177093c65620cb3315310b52ed3213e43cad5af1638649772d1725d992568b71926b0f2ad50c545556a568c75dbc5f32f))))
(br 138
(br 99
(k 7 10 0xd3263530a169c9c448a92c50624ca750cec22433512835488da4ca7508fd58ce420c874c93a10643cbccd4488b5894348d4ead1054c84e94f210fd4994f055489da4c82a9d424ecb5282fd58bcc2d45893a5fd3283236762c64e41e5ebb)
(k 8 14 0x9dbe4818b18687c96693879933714d2ee1b27045932ad32445823df29acf52159d6e6e0999d9ec8322c5dace0eaf15a15ab186a062d47d96a45ab497aedf214258cdc4c88924de224d4233562ad0935abcc5a86162962c924ebb59a1c848b15a856a1c5d8935698df24841ac93568fb5dd4c47c0d522c4909630f11258b244c6427c8b186ab5162844796356d270f10e3c4b145ab4c959adc9a88f285f2274a0a12b12ed0e50ca1c9432687090ea44b0c246f99e90d58a0afb5b82656624d43211724ed62619330d9392729697c844bd4b849f73514266883588c393c360e9f03d92646ab4bb548b128458c3c484a33350554ab4f3458485055d99a99284b124258a0a234a166aa53e4eca1c3c5da1e485e72706f87cdd66a7))
(br 98
(br 158
(k 7 10 0x5dc5c2b55e5dc842ee2e324bb90a1481a747c937598c961857bcc5793a2cc57a050ac917213a8164aee2e2854efd0ad2eca77c8c38187920c57ab4f32ed66f11053c64a2b70f2ecc98b837c944788337c5c8ba8620eb6c35790f2b43daed4ea9)
(k 8 14 0x41d170a92c506c7081a7592b70f1a6a1a3ccc97e83f4f147a8c78a748baa42c44caa506c7c195c52e2e6384bd5e47aa63a14b8baa44eb1de62bc8ba069d13a47aa5926b0f9518b34e93726495c2552494991070963a4c7891d518f363845d2b4a98ea14e90f075a5a0b1d3cd52a709993a2e45d5e2ccf91fa45d3ac913a99438fb3c44e92ac95b8379f6a90835493a996389d2043d902a953aec6392f41423e4f0d5155252d0518e30a0cc92b44158e4bca0c15531d13229c8f54c34598a723c43d1f1d548569073b63ac61231c8498653cac61c5c45cb34e9766386f22e8f29d53050a995941638f320e2eb17e92b4d4549f263cbcb178827592bb1925dadc5090f2b55211ab35da9c9288321e124dd8615ac35394d3f62eaf21233917425063c4498dea913a9942576295452348734c4c90e0aa99424c68356b1e435b))
(br 158
(br 83
(k 7 11 0x121112b319a1e6b378851c5c8b5aac45993e19b17338952cd5e21a90a2eb13cd162ccb522e4fbf42cc8b7993f212ea847e9769a931176b32864210f2ec9fa89549c93e49d5a53458e3b4387a2c4750f59986af8689f2b4378e6bb16657e4661c9c29751519870f1765696661abe2ea909da2ebba2891a2ebb19aad2864215ea9286f13361ef9)
(k 8 13 0xdea921acd14a66c8427cf3868cd90bf40e28b8682048b3aadc8781ad483a4e9a8b727cb54e493b345299b2d86bec21e64a2d6e4f8952ccaf2ae9f055254a921e81a5a76aba3cae54c6693a871164a952af0fd4092a54a3ca5aa69f3594548454a0c21e8f5489f4eaccf3adc5c55d071f254a3c93a0eb392893c0c43acd6a15293c34f97d9232621e61a7d9535992a2559215a797ca1c20e0eaf1f68797f41d1a9f0fd2d5024a87ea04956489f56d722e4fd12acd7c87327c570a9956a26f54a3e2ebb))
(k 8 13 0x1525291ac7097a4ea9829e32508727d034364e4850d838b34358e991528690f4aa0e21a9921aa92947ea5441a758f09097a1c98addf22a4b30e2b724e8786838cc497acc2829938c358eb526210f5f5990d4c4f310f4f84743aceb61066b10e4690620d8f311070dbfa0e54c9190d3f696a9cac4156679d6d1f1720e4364e48c58d4d4b8b84fd4d2748d8efb07cb35121464aa1b09274cd0cd95bc5322543786f46a8c5992a49d3b32c1552a7)))))
(br 135
(br 83
(k 7 11 0xd3445292be6694d4f4cd94be44f61a8893d335f225495aa4f994b0c27aa99a866bec4fa845a9a634d6e4fac61a8492133466a7df33b1e216ab1869f210d428a12c51646c54589433d90bcc69861d2e222c5e64f5211a6cd7c8c52c61317)
(k 8 13 0x4d44a56ef918640d6e09581bccc326eb77887996f2113f358aa7408379c5d5e1f7270a941879c36b70709d7d8f3adc5d3e0b58889594c0c4596a2d45496a8b94c3422eb7175bac4212424852a5e71757854a8c5291d4f552c34b89d3e44edbc7cd6d6ec50b321a59bcc509f659be43c66a1f6f14ad522cc79ae4619e6a9868b328c59cbccd7cca484854bc66a86896c26424ec7dcbdf2c54b9073ec7c92579c553e213210b5425622a2a92844596ab194c343c4a92d4cd94be56e9304bc869ee0ef3578f94252f212424f24abcd2e2129aa427ccbc5ca4a21b074c90d84bcd3e2067993a4a9dc58a3c5995b79a5c296fba8864be5090cd7ca12b30774094af3ada7e2e2132109358c3425e797d96af92862d6bf0345d6ebb))
(br 151
(br 99
(k 8 14 0x9492d2866616a9313e6695ab13145aaede205dcb51533506b1176568632653e525e6f176c1c10647ccc8aa4c94a2a2b6a24eaec3cc6f4089d47526c55485ac74cd0a922d1a66c54476668aa7424d528a9214553ac550890a2a9d0d2ad2a25aa671d06fad9761bcb54988313e49a84196928f99b3563051520e29d08349aa44d55a898a85acc44c56a8f14a1e75b24d1eb30995a94956bc5da102ad08321d5a4e89720e865991d3b49d47a6430aa220d3a136812dd5aa95d8ad126a913a25dda8e91d54830a0c37a5d761e48756a658a27cad20d310834f88b1069f79841a7d5a6b106b325a8e95a41b1437906bb032bc53e4ac5a8ed78d25e62dd231da5b9bd760a93c5e7494ad1741a3d63090235422b512f38a8f3099549e28aab58a27c78ab5da099669152ad445a88f668ed78a427908f8bcb576f9)
(br 91
(k 8 12 0x3ec9cc147dbb50919a9c8a98a876a4c8e95a76aee132b0cd768974465a2c489aec4b626599a6ed7d939314bb0b15491d5a93a10e4f8de1bd1eb166cce0a2ec4751e62ccc1b438a55922d45693ed358bb613171335697631464bb6122744e95a0e28b1bd9ab115a4eb140f2ad84aee0b2115a21c2855a64c15294988ab248a9e2ad62866844b362e9f079788895aab48a9154296ac97683360a45626335218b866bc5f67924278a2aaf266334a57dcb576f9)
(k 8 13 0x415090cd1515493ac98289d34c4ea3e12b1066c444eb260a08da8c84cd4b5f213b514b5f608f8ed4612bb05cb35f217634cbb589732d7d86992eb31661ad5ac91925d92eb9116b184bb42266b242c52ed338292d48490b141e65a90aedf208ea055147aec2e4d3598a8a04b147bb4545924b51d58b1612af18a8a9e609345ab42b5171515ac52ee420a92054333172568b52e44aa85e6ed10969986c51e6bb8b864b14ed042592c53b4de6b129a491590a4c9a909a4a42bb598438b32ec78b15e73516a548ed2ee5a166bb3b4c584c5c2ce2a58861ab58a2cc3b92ef35dc855e2126b3ec13a6b20a669bc33542336aa833ee66b106b11ab34ce962cd2e4cdf6bb0af25c4293e5a15e324fb5d8f32cd2f2d334579762cd2f098b8b1424cd176f19abb4798b32853190c553f07)))
(br 139
(br 87
(br 118
(k 7 11 0x1071730d3e53d4444b431479acd72fd9e9070b396be48689534d6709a592d25a99bf49aa670989a04267070f2f99693d1e6977ea845a899c1e5a9c84acf4bb4e5fa2ec8323c64906c50c927e969c9766b84ac4508a134ca77c8b13261321)
(br 98
(k 8 14 0xf3509632d272a9064b0c6f475522c4c30da6f9ca430513782a7aa28215925dcf4ad90be414a42b26424acf32669eaa42435399ab69eb24419920c93cede5dcf55b4ccdeb940832539a9a764e454cdec9b79ac324f39ea435b079a1d164f58620d0325c9ea1464aa4df3327a51a9d4210e37ccd0312164864a2c831bd722567a242c95186f53a141073d37aa562fd10530a425c95113a42c85924745b90e20cdf330a964d6d6309)
(k 8 12 0x3f4324d62a51e2044095543331e656847a1b094c8469bd2923a56cf5523f49e8750eb3d7ece44ce0a7ec743f67af350a9c868a97e82568a9cc144abf429e0a255fa8f1faad90327305272fd3594ea11e6969fb0d9e864a3a7e841c1eaa6b1e6415068f11d2760a27a5ca1437c0dfaa10b71bcea4f8871bd060b68179c3666b10649dca712e41c1c3b94e20e0f5535909485051fb290a92e4ee8394f3d598990813cae4a917220d533d41441ac61a162830324b74b2c6b6f31134155258add1ebb)))
(br 79
(br 118
(k 7 11 0x9cc8c0859c99ad35385cbf44bc25775324f5b2463cd2e418b169ccc4c642668d31a73911e34d43337e88f163554e53524289cc6136f03cc1c2ce96f996931908fb4e8b11625516658942a506b4b88123576b97e851ac4b90aa5ca5c5c86b4c48f51b2612172f91337ea859b5f)
(k 8 13 0x164831ad5ac908f0639868d20c97a09ad12a91521fa82a424eaa51a2268284591305aaa1aa96988291669aa4cd508cd19aa11162188d275863e4fb69aa67aa70fd20693a74cd04f2242a996beabaa4d6ad90d13b050a9334f24e9a6fdb78a90fd428fb54b4d4e0bf5f44466c8c5499a6f21a4286f21411cb6439e59aa1152c91053f4869fa9b29552831557e8aac2426ccdaac1433542fd1527e883529094399b0dbfb4e66b108d479533588919a4e9925929c3ca5a4ea34661d44b642f9798812c4c91529099a792ae444f9afcb45899253a767a22499152166554c9126f1324c50d222b35ca5c424fdaf843912479335f1fb247ca0a95a0e28c47c0cf3bfa342759232491a0651aa4b12a94b5cbeea2bb))
(k 8 14 0x3ccb3166c51424a936668c9548b128426d62cd16697768c96288125c82a127ca6ca95dadc284a962866a728b142672a217c6945a0d625db1c1fac54096227285335420c55d897102a350962fd08e9e73d28d02589f2b50a133976cd20a4157679aa6a2314b126662aa612a70f3999da081419e6a9628b50ed5a99a4161299082d44dea95d8889dabb20c41855335766f059d6e3a4198c919512854a76bcd6219ab116661a672b0ed22682a75421675b0595accd631d0b15a8fd42552152fd28a30ea299c15094eb245496248d13218b120aa939aed6e186a10fd37ac450952588b55ba2c4148ebf4f3508f354a7458851ac5fa668b133858bf65618658bf45b987058e80aa6f82aa5764f45aac5e75117630d2e1bc812dd521e6b558c254e8f)))
(br 131
(k 8 14 0xed18a76cdca712d4266e2a592b70b331dda12163cdd4ef31da539762c4ad12a4caee1a1da27b1d3b52935d4d3b20a76993332ed6e115486a6ad8f14754f371035095220aa964ccd86058c5458c261b3b2421074b8187b20c629bd8f3379abc29c25d3284c3676484fd3ecbb0f37894244c93b0d52a79e92105c94258c367693bce2a15f9ac6c86c9dda4d419b0d9dc440be2a99b0d9d825efe93a9c143894281a422c458c55092a45ca2a908a92c4b984d061a9abce669f)
(k 8 14 0x3b50540c474839986753c8c82854c158a76bcc5b8272b182ccca79181530599a7482a26a707e9e2a15394b2121546d276a30544d52c53b4afa924ce064e52d424548f25ad461a76ac5e68f10528450b1482a3ab13b56e2b42c60b3311d23b0537a9e46af1867d8ed04593b33afc16562c476cac54c743ed52bb8684756219a58a0b1d4eccc82962bb81905162ed0fd41526162ed13a82ccd6f1d0931f682add52246b53ed62bb2067ea4a13b05999daf363899bf45dc0c58c347e8b186c7440c34d630d99c445894290a1aed0cd30c5fafa2a05f4eccc7daee0614e58aa41e562cd869150b12f8b153cce430509929e0a7d8f38a95f48cfb3c4f30d3455522a53a19a790bed358c16662aa48df6435a6b176b1d3f27))))))))
(br 134
(br 124
(br 135
(br 86
(k 7 11 0xc61fe865bc548a8cf1227f969153dccf0f2c59ca844b8cd4f54e29caf27ab75d825cfe53d0c6689729de7352de2a4258b41084aa59e16a8baec5ac4dee5750962cc40cf318b523576a9989090cf518f22568baec797baa428d9e1e4bb7bad502424529e4988974a9ee424f2a9388f724c3dde68b96ebb16e79a9d2351)
(br 149
(k 7 13 0x1099da5c94adca88a8951409431730d5e5b8c324d2ec512e4256e2a2b38baec314a934e2e10631926a90a9a8ad431abdfe5bbdcaf85490250ce60a45c49bfdee34c9111b45cc31868b9bea2a9186205a7094a8a9122d366a9c16a54bdc54a56a227284a144cad45a92a2567284aa66245d42cf)
(k 8 12 0x6196ef70bb33c96bdd0216ef716ebb488425769514a54bdce3512527b9296793962a84388c534cc25a8f766894a4741109948829ef29a09c4628f7414e331548a92d4919ee62d0433c42572f7548755a98b31408a72a244e52bb28e799fe8bbdd22334b70b7948b5a8aec15f2d7f8af13154652a979894a62a934d26f715e5b96a12682ca482a264acc552cf0fb45c4d4e309a887ba0aa998b16e6771f6528a0941a1ae46196e67a842dcfb45d433942834cc341045b14d3308fb45cf2a18a8bb29469a2eb966891d74a192312f3b11a3aae4a58a8f766d0429c91b0e3f510459ef43aea7331548972dc4b96e931725b8f3579290fe63618af15e758bbdc1dd723cc832bce22ddf6247518baec186a157a9d233d)))
(br 123
(br 105
(k 4 6 0x89add174ac10f2b47bcc4de72ff)
(br 130
(k 6 8 0x67a0c22d36f32b454a8e19e7956c6c678cf5692d4c5761029b314b706f98aa6731716e0c717152f32dd5e143392d498aa59f2b)
(k 8 13 0x5ba4445cc32dd229516e12b4cbcd5e7111748ab467917489765689333e56b90cf56929798f330cff1fe6198a8506f2bd864ade63ccad6792b7faa672052b150f3b30c9595a54b3c9c95aff8a8a0bfc3f8c74acdef37e8b70fd578af30d061fa5bc5d222bde73d28e2bd0645d2225c99abde69b12e25d7a5b8fd57cac358fe2dcf2ad96a84998ff47c7fa3ebb23ef35ccca45cff3b8bb15e7fd1c99a3ef34d83f55e8fccc408bb2a497208975cd465626c48902ad28ea08991e67fa4481a8cac2a32b4092b4892b26d4219a791fe8faed5a879688f09b1de8e44d5a79a56af22e11e43a0c3b69a9395bfc1fe9b5d8a92355a95c7e962a47f9dc9b1867fa4447d36f315e50449907517f850aa59f2b15e285714c5fe12ea967ab66eb5)))
(br 127
(k 8 12 0x34c69bf5090fb5dcb48f91521e5a4548f8ad8aa866e3b5092769bc545dcb5f63b4bb13f159188aa468bbb5a622b2d050c565b1747c2ee2e4554f23baa8c31d6a10e63c7c4d87d9e55a7f8a8990b73c8ad43ad4fb5d8bb0fb3ca12ad4ad8a3eca134c3b8ad284f20ef2b102ad2850eb576d2c14ebb7e9173f491c5445d9f2d5082ed232d7d84fc55a73d10e6394e4d52d1225cd45765845492d5bab62a2ec5d8969c55a14e5bcf4538793fab523157d9a6cd)
(br 143
(k 7 12 0x254ed26e3f4a8ac251c562eaf1463f451c555ea731ca88955781c53f153c89528e122443cd17265767122eb90e245d22ad33e5a9723618667c6c6299e3162eaf9c91b15a7922eaf15e2bc973cc8e2a14e94c8dfa24c5792ecf96a842355a4d856a1c43bb4a3a4d8e13656c4c56a8ccd538ad22650cdd9eb5)
(k 8 13 0x1e68f16e4d8629da8a9c48a9da912855a7f20a89a46af050d663644c4e542a8c6e0a07956c6c4e4f3137d815ab515b058d854ab5f75120a5195244d6a2d55b310b58d895c6e720f29b2de5a23657c4e2aa19bb3c628669a6849d4f327a91538f33b44d839aa56ebb16a828b7458b584a9d1e19b053ec4ab4c99a769589591951829f6bb0a5ce5f6285a6ed4f85192a8d1524ac91cf5faa12d505256799291433d48b4c256462e4a982aec23479b4d0538882ce469bf5020abcf54195bf456961959e7152da4dcd21e54b3950b14469422269b2dd6a2d4a12729169bb55e2360df134f6728aa844b8a19e89e95b3751cb42a67a89bec26cb79696a4c44ce635154c159f17)))))
(br 132
(br 90
(br 88
(k 7 12 0x2a4872bc47bdc54b3c579fe47b1c1bd5e5b8bb438915386547857bdd0f2588f2bc2055ef71da7bbfea611540eae712dc5391ea967cac53879a9da631c538f34990ed312648adcfa3ccbb2644c94e8b38c1c2be2e4c5fe1065dc5c8fa6e98bfd469b)
(k 8 14 0xa37fbb43bbdc98a6c7f88725cc75d913678771e633d171525c3fd3b63aedee71087adc8ba1e8fa9ccf89824e3e8b9fea715acf518c326c679298792b7f95b3109dc751f2c3174ac79cdea256a0414e8b25e1e2dd1e0753bd45fe11e4ad1737679c5eea912e5799e0eb3112e5288f7f88f25dda71050656ff0ee95c5ea276a05eeb915e21ebb5b876c1c76c5d1f1261dd4e2f576ff4391743d1f15e8fbb6261aca72f4770b74994e4f11e1a52653aa48ba5c1c67695aec5b92b2e5e611e651a67726695a626f2de2e0713b97341177317f9d4358879de9626cb75d83790ea71ac8b98ebb388935c853927610932dd4e5916e7134ca43cd5e8f91f4b54b4ddff150973893612e7126cb7a0877a588569bb5ee91))
(br 105
(k 8 14 0x4a8ff45d1f1fe8b9acca5bbb445d0e21f2b41d6ea70a37baf48f90f1fc799fe617b8f722eaf2768bc7c3b98e5bbfddaad0c725d5a24c8ba1d4e25c7b0a53b62e7fa1d5ec50b7879fe2b63e1e70743c4ac5c4f9271f5390f0c71be3e87c8cf30df17146a5a42a0bfd8a08fce52b43cdf1702bcdd1e87bcc47a1eb70c78f8779da6ea0bfdeea90ff498af0eeff628b723e5bc5c26d2b47bcc2e73b5193624cb756bfdeeb909da6eff43843c5d5e12a489273b63848a9c53c7c5bc3c41853c5d0eaf0a9cce2e18f3b45e3e9f9588f86f5793f173dc3de2e8f8af21e6eff4d83cbfc45bcc79a9c8f89da2dfec71ee879150e6911e5feb71fe31e3e22ca32668f9e62e9f568256a7292528f86354d5f1713352cfe4ac40ccd5ef326e8fbfe0eb1)
(br 125
(k 7 10 0x91ab4cf18a5899e0915b9de530f06199ea932867aa4ee0c3328df5f1869dc3c54962cf8ebdc58887cedee13757d6e7f2770f94c1c0bb4cd4448ea2916299e13e912a49ba8e2a143194798aab48ac1d62ff)
(br 135
(k 8 14 0x8baec2455ec526e51b3c6792b2b4cf8ba0eb115e588af388ad2c4fe264b1186379fe52a458a22e8f077a88f345d629099483a574154bdc48d3b24679d0cb75d81746549aa4b7948b715a95aa59e4a5236284a586a916e79972bb14b6196ec54a824e5267aa490a825c93245d22c5519374ec3ba572908b1325c9dce25049da86a0c852954bcc4d69695c5dee9705992154a5c54ade520ad4aea3171e7071e61e75150ce2972461de8694add7615e569c4569fc4b8ee276a1c85e60a89de77210b9a8cadfe4ad418baa495a86b77b87107ba5ea2b915a3b8e215a56cef3b90aa59e1e67f8976792633c8f25c4b9c532145295cd447b9462bca3ada3648c932dd2e56d04578772b56e0df230df174ba458a16e710812cd1e4f8a327d9e3f9945b87f27de70713e5bab56279)
(k 7 9 0x10720eb920e8fa448399e7bbcc10647d8651a458a67852b1438ae41d5fa4d98a57d6e917bc5c3f94e1325496e7f90879a5656c859e3b462976245da9519ea38b84ed51489729508327d52489362a49156a8e3f23)))))
(br 92
(br 144
(k 8 13 0x2b49f47c2beb5a2cc35ba462c44f95ebb0959bd2e5bb160a1dcb127c5da5de70f1a643c24e1ec315e969a687ade5230c5898ab71769f8288fc3c506a25da5c46962af23e57b4de70720e7e858c3d059381e47787a0b472720c6c592cdc62a0a47da70757849c3c15ad345ac430d22c55bbfc2a61e4ae3e25aa0d7cd34141dcafa2e770f3f887a5d8625c56b4d051624ae530f5b90747c22d1a30ca0a2d530f1524691616230d0ca982abde615f37257411069ba4e2de57052762b516544c53ba570f23e126ad9d96ed37fbdc4acff256f39b89bcccc316e93a8646234991ff2508d4caec798f3458a161aa61e2dd2715e4da144695a4dd363dcb71dc5b9ee6f95aa60a454419e72b24679a644ade6968bd918ad24f2b82ccc43d1148c9bbce7a20af395b0d2ecf)
(br 136
(k 7 11 0x69ac4ed47c3c90534d5e1faad9e53e1f69f5d9db1716a27d9a1165da7caf96c1c414fb34d622d4fb5dbfc4195e1fa69a3c22cfe479c5266189120a2be5a69ab56e1c4459522b59b052d445e7212d45add5ad37fbdc7b84da5e2e7d89b48cfb7e856a5c2d87525ebb053ed5222c8ba4e7ba3c9320a7ba5d6acf)
(br 152
(k 8 12 0xed19b0512b478911f696aec7dbb53f171e65b8a3adcfe3ec2ed9b054fc1c08b94a4cc52468b9e6bb4b83fac483aed3e34ccd454c50cd245a6b15bc3c5483bc3ca151846c3cfb5d8bb5a83fa8ced0a18a9fab1458a331448ac445cb59e9364faee5a28cb1315a6ff0915ba2e799472b44895ab730cfe20a95adc3ee7295c5c8bbcd1e1163bcec94b0c9da5641516b716f17049ca5521267747bce1e2a48b34c12554c14d39c877879fc8b8a943c54b4cb53b9174d837aa431926b595a3dfef70fb27a7ba5dfa27a4b60a45496cadee97428f722615a972852b2322624c8b7bc3c7bbec31475459170df2b7bc155244c9683aaa5170512e43d5225c87aa4ee21e990de972a65656bdd6acf)
(k 8 13 0x499763f88bcb63e0489bc7161b1479aec4ad5233479598f33b90545a4e1e9722e4ae3e1e6284912567149aa61e4ac7710f3790f20d4a76c5c529da2a32b5492b4a8eef34790f10743d163bd1c87b0cfef71a6162cd0e250aa4ea2c4769fc7714b25513628d358c5c1f7514b4ff070fe2c47fafbdd2209548b14488912a5429322e45a56f71225988541c9145ac61eb721e25c629dd1f16282c1c22c77a390f41541379daf77987bad44aa267ba34698fd41cdeb18b8549d434e0e7ba441bc7722d8a7b9630f5babc43cb526c1c56b2b7b84b52e7913d414f745a14b50972dc24c6f9bbde56a9508959faaf20a4ad1587a2d62cf))))
(br 136
(br 84
(k 8 12 0x9320a2c4bb47adc999a615b3382a7c4f8832bc38a7d6227caf5dc5c5b95e4ccfb4fc1c829f608338ad4fb34d622d4fb5dbfc24d8e1ec935392e91823d6aff69c7c2bd1f61869c7dfe2bcff34e42106ff0837f91f4b1264195b050b74788b7fb4c488e64192647bece2f724e27cad26d1f4b881a3c8b5a811e664ad4e5ad7c4d8999c52145a2e2b64f2324e13e3aa6681a2e8e5b26656a564da5e0a12a46d2646c794b96327a7145d1c46d3338bddf6cf)
(k 8 12 0x7bb348f99eb513d41d4e29c48bddfa063a5bdc63c7ccf5a834e0e9ea9c2d4bd4895af766d2482a2e2bca5bfe7a31c7ea9cd38f99e33422ebd698c77da45ef3908bcad4e2f4af20dee3dd9a20e699ef1f2bc839ee67a0d6a45d0747c83abc26d8e2dda62be5a1fdf6f748ca483a3e2d5da2d4933fc7f94b57d1c9e95e0eb1718efb5bce41467f4388131d6ead7b8ed22e7dcb493ad59e79040d5ea5969234e5fa10ef745cff48d9a3dc3fcaf2dc9f3e9e45693e3dd063dcff23c8ba7cf2cd82867a943dd073f8f74b4569e56e911ee1e4f73f9fecd22e7bbf5f62bc83a4e49dff2123e94bf4539075b9277f93ecd11f7b8af27e2e45c8bc7dff3969833d167520c910c78f99f5923e4ad9e0fa912ee9279081abccf4592b1c58f29076abe2e8f8a16789eadcd31474597a9b7fce56ab1))
(br 88
(br 148
(k 8 13 0x87895a0f0f4584892b171e71f08b49c3da6a70a712b54a3c879fc22cff4749853b4c8794e2d51ea90a787a2de60d337a1c8793643d523ed2a8f8bbdcaf9238f85acdd0512637a2f5f16a69c7e56284b50df173ce0ec70832d4d35290f31e4657463c8c7ba0e87a94548b56392343d174779935146a99bc4acde79c8c7e9a654a962eaf0244f2fb939372a2fb34e0e16a7dc9c7dc5c829f6f7478fb34ccd116b50f269cac7d89569849e068f5a9d481a0e7b8f77d89569a46be34c9e98eb557859bec599521c5173d0de5396a1e4b545cac4982465afb4a9660fa7934cb545c1e1eb70a1459fa3ecaf2f4509068b4287d28c29a564da2cf222c254df05116fb548a329c47aa493a7a2a4b795a2d6acf)
(k 8 14 0x4dd07282f70a9798ad7f89f3dc54c1cb7a09e47f8cf9b8a9152ff6389915ea98387faa5ee1644d9a441cf74da645ba147f84da660ecd0cf9ba1e7f89b4adee13f5383aa4de147136f7136ff126b7a08af31cb727e667d3cc144595e9c9fa28299abc8b0f79398a99428c70ff41cf72dc7eb1cfa3fd4b411e648d8f333b4f222c83a7c45a9c3f9fa22e4ec766a843cd4e768454f39bbfc8e9e6f71e70749c7fa0e3fd1f39a4e9120e7fb36920cab733448bb5050a78f8a787bcc11f48966822829176bfe7216f0f47c8a9e69cbfc79c1c4dbdc918f731de7331ee3cc4d95b397fbb4f227c839fe6f10f4a93e8b27691a0a1cc8b79a9d52d3))
(br 105
(k 5 8 0x43c79c7c8fbfc1bdfec518e1bde67f96ef71263dc1de5237c3d6e4f90715b0f47de6a7)
(br 130
(k 8 14 0x2bd2713f070c243c83936ffa8849483473fd0757aec18653ab49ba89474dc3c95ead1478d8acd1d5f2b30b3c3fcc32769bbccee3ccff4d8bb958ad2630f2761dc6f1fccf9ba62f30c71d1364aaeea224cc70fe5795a15f47838af33e56f30b9d1d4310679cdcee28ef383a566f30bdc9385b9fe0e1e48b2dcbb29e1e43cf32ed5e23a7f43c51d5ef330ca1a56b77b93726c9ba8f2b67ca487853c3d262bc37c3d8615e137374adef1d1ef317f943126590af3de566f0de56a6d9ec5)
(k 8 12 0x2bd86f7186cf20e1fdee3dcaf618af5b99f2915e494c32bdee15ec36794eff14e3fc639bc2b516639fdee4ac4da2d9ef30993f94e14e9f938619dc79a9ca11034f95a1547922de6970551329b08d2aa9c8b79cdc4595b27678c52ec61b3ca8a2a2be7a4ad42a77fc8c12b4bb0d8a2dcaf5d9294759e2ecc50a75b8af61ca60e15e3c9fc57aecc5132618b71647745b3c4595ea77f89728f070838ee79a891545a4c0ef4741d5ebb04ba64c356b3ca889e1dc12cee95579072b516a77984c91345d1d3b14ea399e4ad6e61ca412677a388b9d837d3656ff1434b8c641c4dd3b50cc2ad45845a4aa09410cb25a8d1c22ea3433bbcdef0f))))))))
(br 131
(br 120
(br 98
(k 8 12 0x14d0af92bb4979257fab4263097f856c55099783f893212b797a4652bd13b3ce3e30e1e2a4ed0a949c24c31253b50949b1e5e4bc1ee9621da655c4ad6d4737bcc4a68e4bd0554b0d5e1bd051932d13a6392a1bd532525a92c25ff2b23e8785995f3b438a9212bd21e5e0cf090bd8495291166bb7f8a929c54abd860bd54b1c54a9c2353d3c90e4aabde73513317a4ad1e5216e57ca5860d6af24a4961255495949095eade5e25ea3925a5abde7030c95b837aa4c9618b32a448a1ea7032a2d229989153adc649524889ba6a2c8df475795f51e1ec3948a90bd48976c708b3c9928717a2448b948255232564adc244c94b8431226b57b0e5e1221bd4e24586a90a92ce4a61b25ff21)
(br 86
(k 8 13 0x8892f92bb441663152629e8a91fe978ff318aaf43b52a47c53cf4edaf849cbc57a3ef31daff4d91f2b24ce0a8889d25dda9f23eff93857bcda615e1e5134f8a14c49397c5484c7c57aec21f053fe628fa9d532b2120b2b70bb3b69af31518f8872dd7649d5176cbe4a3b44bd7676c94409533d88c0c1164ec9c23e7f2bde67fb4d3227a7d0c34ecc592126f311fa2bfc9294d98a74a2891a6a63150a77fcf5532125e152834f90524a90bccff538939a67d20a79a5e222939f53f3320a69a9c97c25621e6af3fca88c75a9513ecbd762dc99a8ef30619e62225ca979a7c958b730e0a1fde6af14b4dd52187375b88b6988b29cc393bfe2a14e930fa53a7c4f951499a72f1118494e425a6ff1154b9a65a8d353bce3e4952f0f3818979e58e9b0b38a87992adc25d3e8187963c9ddb49)
(br 80
(br 164
(k 7 12 0x12f1daff0af6187f5ba22096b1d272947e5e454a77fa442f5160eab7818d359d1c29e527693b8f85494ec3578c33b65e3b43b5faa77fcac2f5f616661cf50517b118a87d334fb588fd0a95e99b110fd54c154e16259b3497abdda9f0b58f82ce7a5d1667d0febd8a893b1c3fb4cb55892734c45952bd5395149ddaf3)
(k 8 13 0x9f2224bcd30fd34e8f318a822a93cbd263fa4652bd1da888c33b4769e427d02899e9333b43f60a799fea7988b32bc469a6a79286995e5931c57a5453af65227c252bd3f437a3f3d4b92563a4c4bd8630d5e9d0f3898ff3cc9f82a9d532b0bd8f9e6768ed928b113e4cd475bbb62230c255dab71865789128e3fc3d6f3d10f5bc96530318613af30bd79b4cb79986996f333c82f4fd8aa7a9324a61a745e89f82947535e6a754869af43cda7151e669a9c938f369ac53226cd31a69316ea71a65bccc54848a756ec316e79887abe5e952a761cf65321))
(br 74
(k 8 12 0x59ca51f16e7986f0deb7978a71627d4f8bd4ecf38fccc998ff4463f092122c4bd0b12ce3eff9685ecbe222dd2f94bec2be3e325093365a2cc59adcaf9485d9fcaf24e9f2de22ed129598f38f864a7c9d9e71f99844ac45d96ec91122de524b592b37684be932d14e43d6f292063266a40d6e2dd53117dcf41fc53952ff04c9932fa889d4244ebce6a9f5d83fbcc768a9538bb43bfc4e8891e59a9f598a3bcc7f8a94d5e6bb3b4798d3438794fa755e51cc934c669db55206fb252b35bc947e87f9e6a75e84193e6484e9532579c7c4989743de7291927984cd1d3e7fbb566192326a7293b56e44c979fe798ff7dc7c1f71f3390f4ea133525e3b53e7fcac51e4a99c857731)
(k 8 14 0x2a29f5d84faed5e324a713e40ddaaf4889b5a8619e6af2cc177351667f3c8bb64a7d3a1354faec13e8d5d93a69acc9a9a6af4c826a90a649aa42c94faec4152949ad43fc9f4e99234c8a93b214cacc42529265264a49926b095d879a0a66a654ebd989f44d5762d4cd63876c4ca389da4c1430e5276b356644d0512b82bf5520fb97a1e9d07dbb56e19b355da7c1fe79b356ac708d5a863a34d34c889a0a9f4e89d2929aa7d9ab326e1cc55598b70be61a7d3aa9928b52dc3257626cfd58888aec88ac6060f34e93364aec2448564ac66a9f0f321e7f93f2b325021fa971e65da9c9d0834ea7e9203b5933b3ce3e87a5c8797679a9c6499a4ea7e6ab310f6185dbfd4e09194c0d6e22ca73ecc31f62a9869d4faa67a89)))))
(br 132
(br 100
(k 8 15 0xbb12eb30b776917485355da7c3dc5b8b727d2254ac427cb742aec5489f5d96e9da68b72ee5a10a9f2ccbb22eb776a542dd3a26a9f20690add761335ba742753e4cd3b5baed2b2515e4453e4bd118a897c863e2bc9f2068b96290c7ca0a6aedaa8b516e4d5154fa748fa2a7baa48fa2a7b9da9798ab42ed5e4b87b3cc971224bade0629a76add2a12f49a423b52a9759890a5d151174c522b111f4c6964b5355789acbc954bbb4a68eda882a9f4ed9a88bc85fabb4fae44893a54ca8aa73752d5e4bc97a2e6d4b8275768713318e961be063f9761fd3ab717240d6e974a8bb0c2af1354384ccd65e25e9990897a2e6f4aa5d6613648abc8ea6a9d9354765e1fa6f8ba5d52c5)
(br 105
(k 7 11 0x474476a695ca42a6ad5e856aa46295abd4b92b0b162c758e17b2b4391d494535233121e95ae47ba2aad5bcbc29d8a2b45bac41bd2ec59785cac43790ec55783152e52d4e6f8fc5c126b16389788b31d62ad8a8a918eb113649ab4485175790e9162bfc2552153931262a98a9312d4bd25e87ab5ee0a7358fb490fe8794b7fcc5624544865ef72bd724c452e6e43a4421e5e21d5f2b14e43c5d8af3)
(k 8 12 0x1264c96ead22e4865e2dd3b2072f1871748b148b8ed2ed660bb8bbf63e244bb62ae497a4a3dc4e97b295b8928a92f52f2f629312cc9895af3131979554c5e6a91ee94adc61a3a12d49a5e5ec590825f253cbcc2e5e661ca452de6618a998bdc25697b0d2ec59ac3c4f9fe1ee9122a8ea4aa923afd1fe12f2f8eb157a11d58acc48a3a5dadcfd17a455fe97a3aa9a489f1ee4f9870f11b6289bac62aff21e544b34cd772f9a84957a9f47c0fe4bc7cc58e89f2dd772f81bec5e9da8b87eced178f84d96ebd3b65e2ec4ad26a9ac5fe2de1e14d5bcbc5e8b763ac4fa18e5ea4497a065eadc4dd4b5eaa64a1ec8715e8a976769ee990c74ca6c3992f818bb8badc25cb79785bcbdeea9568ed2bc7ebdd72b5)))
(br 136
(br 100
(k 8 11 0x6d03e943215253ab70638b83d8c67d5b986af25a30d2e4f42de2e61cb5223fc971fc819fe40e1eb74ea541f49524a8ba35760978baee5a2dc7f2bc61a5e2a26a6191a9724d6ab30488c3175d8b117222e45ebf3d3eaee42184c318625493a074910331cd4fb5118656893d253d24e5dc94fb214e89d13b171224867a6109744843906ad4eb0e2a9f09724a4889d61add2a1ee4c431a462b3d4745788e9ec7f5ba75422669d09f4189f498ff1512661bdd5aa9)
(br 92
(k 8 11 0x54c879a643d532107d96ab327a3ed5aa922a999f6bd499352447dc7c4d5130f61a5c5d9a67f8f6af0a97d8a9698a92bc97126d39581f4f30507b965162c45ec54cd3eb4c3fbed5a2841633d9091796b4c8a91796bed2252cb112658cac45529499632187adc589864ac59c5dda266cd0fabb0509e516126939e4fa1e587158282f4f3153348b126c38789aaec4ed172f5353cc545897624c632c62a912a28aaa5f69f)
(br 84
(br 80
(k 7 13 0x8babc6994e7b10f2755e43d4ec324229290a572f43d1f4b8ff43d4e122bd11f69c758e93098a4aaaa74a28aabd14b8aa573d3a8bd48890bdc2d6962d5176987f7dc555a0fb35c5490bde3a40d2187adc7d986116359554e24266dac61a1e7d98c5697a669e62a9f)
(k 8 12 0x828b3879635443ca749abddf63fca721eb7698829054b8f74691d3dd6a12e8369c542d487b4d7a34c9d46d166252c970bb0aa9f35c145bb4c61a3f0f1ee69a8a13461976a240ec627d3afb10f5b94a61ace7a890bb20d3a0bb20e2f459e851d6f252a24ae7aa3b0e1e1e44f4e3510f63490f61a747b83dd1d0f4eb35f69525e2dd1f3fe9631c59117a8a435522ab32668a9ef3182859adc599ee8b12149a9c5bad47ba3ea3b0e1e15eff23e93045acd318a9eeb729da647c1263ca743f93f152c87325e55245132512f47d35449334bc8aaa33513f1f38cf44ced24cd1fa29538acc5f6ad))
(k 8 15 0x8b2cd6e4d87d3353ead22e45d36830f253c3c4f844a53353f891334ca2dc5b8c727e6aad3cbec2f45ea9cc72dd12b513d2f5122f43fd16c729c22d8e90a2eb756b4c8a99a2dd8e09d5bc3e061672543c61c16421db552562bcb327c52d6ebd8a85bc5dda7bc944952d162cd454ed9589d15e1656eed8188b30c7b90f8aadc2de2ad35e85693a34c87add7b2530e43593c8c725a7922e2de0616ead63a44b52568189eb4d6a812aa2768a4ccf7968792b3270c23cb4e2abd448b331c9699a5913a51d179699a95093b0d3a34c61c3e7b210fb5b88bcb6be5144b8ff47698c3206b787af65218631e5f2714b5eadc3c89da889d909518a85693f5166c145989d2a28aa456efb28a668ff334ad45d1607f5ba7443b35662d5152b47f8975b9269d6388e96b450f3210fecd0631e5ff155eb4e92a1))))
(br 100
(k 8 13 0x5dcb416aad98c5409d4fc5469ad4a998cac25c4faee5a2a49f8ac5c5d9522ed6615251da6b12ee2e2dca9057a85529d13154bdd862b4b92842b5524fd54274a92ed3f31998af27c5485b9f53abb928bb1a697061add3a9513230d2eb311730d2e57aa58b2113156925509274a52a4a56a3fc4b9769aa7c6296ab305ba452a25cbb98c5c4be4a31448a5653039689a8a9a5e61cd4a9a5f1798a7c1514fcc4b19aace2aed0ff598579629f1dab313d8a9eea9508ff12e21dfe204a957c5d8a04d6767f47d2e25ca157acc1bdee186af62aa65227c27ab72ce527f9bc4fccc25ca9498a94eb0c58c5c25d8627c4faee2eb90b37fa66091579bc51d5e8fa5d8626c3b8a92149137abc59a1c4393356d8621e3e40cd32ccde978bb1642fd)
(br 144
(k 8 14 0xc345c949473fd175c84756f2914e5551d57c5c20e2e53bfe6ea125218b175cb4c136939a613645b35429924e1bd9a5bca6aa26421e933e9e58a0ff3fa0c27d9a6f0c74986d334de7fb4e622eca74cc99b344e97666a6c2b4f2474cd37adc3fd3a2752a4bcff56853ab59ad3a4824c9f2de4e9d0c2bb13e4e8f330cb723a930de8791d79a9e52a10c34e86f58933b39295987ba669d1373587f59c555a14e569154fd4d434913e18cfd8a8a8aa6c37b8d3275513dd334a8f70fe1fcc65dc555b3113e2b4617b9515d8690ee30a0c4996ed30d2950f33f95e51deea14ec943d917379254c5fe0ef0f18f2f3fd261bd86c554856adc9f1fa69845952a11fab32de52931862a4879fd262b56ef71334f89f34d6e3f55eb10b34b92545d334faec4b95e2dcc3878975db157305)
(k 8 12 0x975993f151f6cd2d48b818a699852ebd8a96a176972dc9988d5da7d9a09f1fd162dda7153dd53051864ad6e7f8fb03fd4d478ac153efd22e2bd179b8a118f315a837a06b745df612b4aadc4a98b17698b31bca9a5616a95a92474df2f63a4c4a854c75662549e92aa995ade0a334bd093878a957850aa4cd5bcac2cc3de3ec319b174b89b9a61fdf6915b858c5d5efd25a97a2666897163968a19babe0622f2d4a8fd2d4cd59bb57329))))))
(br 125
(br 86
(br 124
(k 8 13 0x21c8aadc16e798a91554c5c2235105988cb509212c5048c45e25abb56f2f12e26351548c345c9f5384548d1fc84b1676871e23b4f289a7d8f1f062cbd2628e931175499ac35384ed2e54c7c14654c7e7b154f85dcf4c54556f0f21e45c4b62f3d5d812266a267296cd43358e53aa63e2dc98aaa4c56a78c6dda4258a22e0797887950b150e53a8c29c9ac7ec2cd10e244ce2465a4d51606351b149f2469badcf33d8abfc4f52d3c91125e82aaa3c9c6121324bc2576204319028d10224c4b539454c68725d42b75a91f26b2f44c47e7a25e6a0e6978a9e41dca725e6b1b1373b92f4dd6e44d4e2ab114c52f095491b42418d6b3516f2d25a43d179888bd2c88a2e81cbeab5111b9aa6245d1b9cbb418ca3c4e4b1511747e7223e638a91145d1f96cf522cf)
(br 132
(k 7 11 0xbb3dc126a923a91a5e6e25e5ecf03150e798abfc9196e7b8d348e3e45434d631f7fb1c25ca912e1dc975493f2f6789da9c3c962cf87858b14b3a6f157f861c3d2f09325d52cf7bcd42ec2dcce5e4959e12f4bb3e3f03)
(k 8 15 0x9f33e2f052625a88ba7e2a1397f9154fc5e0ac90a97b8a9455fe13ea922a4e9522f52e13ea953c3c21e8f97a9330d52f722a548a3a3e794385199aa953bfc25d7212747226a712697126f754b3e6a3b4b12ec4f4ed319fc52cbb2c56f0f2962728725c1fcc6b79783c972710f63badc5b8754baa68ecf8189c95134d129a9531f0892a62a1a7392a63eff6386793f3505b9a691968838a8792dc7f93ed3b4a248f843916b716e4fb4d63390ed226f70f2b15b92e0e2794fae47b8455169d5b8a31628b2a221c838aa753ec913e0e6a727c4fa5cda23e4ea7d06a98bc445d85d9631d16e5390f157f89f1a611254c44d39d89f91c7c3b63a8f8b18abfd8e11f4fb1c13d2c4ff1d9391d879330eebb0a91e4c67f97ade06f1)))
(br 158
(br 124
(k 8 13 0x2ee8a9c891459a713177110c92be44a45da6297606f9cd7d4e2bebb0917694e14a79226915dadc25b477694ed317653aa53f1707954862ce462c554f1f17617a59bc4cd2a63e0889e576a90b77694e2a577391da5dcb62e091649430f2b710e5bb4d4a5e8a72dd52890a52a59210f1f5db145b98a69a862aff16e115509e4f15e9760b198d6ea1488bb12f6312e1c48fb0d3e22e715d9e4a3a2a8ba2d52cf17a5b99e53825c96adcf2bb152cf0cd4895278a9d2a17a2b8ee2ee2e9f07754b3c5e8669e48b54a5c459a6a70f13268e9ba22a186f1a696a165eb744854a5cb71521e56ecf11669a9d42097449431525ea92765399e5ba3e97bc58b0f)
(br 120
(k 8 13 0x47c28f274f97664869c7e221e4c98dbfc4f8b10e228e9bc6d224f976a9678bb09daccbb2c5129f1225d93b4f8bb67aa5fe4ecc33fc4b8c3538499867167aa41769d449522ecc364a7e1f3509d314bb9789f8f80f2a9508e262d1c488e23c953116782ec910d2a18a8b788d245b94e62aa5fe2a46194e2559f2987af43158615288d1d3e1631d1762ec44ac62222c9d8ecbc2ee3a08997ac62228415512a9256530f5b858adc2a52e5bc745e96a508955b9525882752ab72a63b4716ea185489d4a96329a38b3a5cb797c3c27e8e2f494a3aa94bc7d9f03)
(br 100
(k 7 10 0x25e8525ea90858a91154bfc4568e7bcd44465e8f869c45fe275272a4518635a952f747821512628fd40a74769224453a950f72cd1ea95b93913a54aec2a5625d85d9f4954ec4427430d6f5b44c542ed12fd0d3246727ebb53f17)
(k 8 14 0x81cbc81b3c2dc41b3e2efd1fa2056a21e9d11e912049f5b85ab3c2559eb78189d45cff14f0f0d33f54e27e2f1f5991f33c40d3b0f19e5ba4443d1d4e96a2dd228909727da62068aa449f43d6e795e8bd03caed7a51e064b413e59c7e2b494e5fe87048a7e3e4e5fe87a9c139319172f1024ac3e06b7176244bb43e5213e2dcd340916a1256720d34396e154a54f9e45396eb50fd34d0e5ba451317588cf11d2ee929d14e5bacc40d9e5384753b2f3fd0f5b8917b8838ba84819ee4d61e7f8a78f88303cc5e3e9f13e5b94ebb4e90f45cff21eb759a2451d9e10f61b3d2e1664fc7c8dbfcafc3d4e1632f23aff43d6e33d2f47c6199f357b8a725c8f1a69f0cf489474f9774911e2c53e838b9c55311))))
(br 68
(br 176
(br 139
(k 7 10 0x5e84fa45da3ddfab91ee5a93a116699ef397688f2dc76a7dfac90fd678a9aa9153f496d55224b447d72fd131a3c545e9fa4bd3aa94f84b93f51153252dd761ee5bad44f96e9d16e4fbf59311151152cf314eda28d318a6d2a269a34ed9c8339db391febb27e2af9)
(k 8 13 0x1111114265eb708778a2247612ff22a455e225e4bd52cf16297bfc6199ef788cd42e60a2a4fd152244bb5bcbc7e94f1f25eff2668f89aa44bb97bde224744756f2f12e4f94f1f11f4f976ff1762de3af784af42c491c4c588cd8ebfde210e4cd2344cd34fc7c8fbfe2247cff16ef784b1c4f8f14247885093a5eca60b2725282925475e212329122ed2c4bb888bb84cbd6e2128722297176284978eadc7889728623470a92c5e284c7d9f0303ca12bb9782d4a9152bd97c445a95284c4d9e2ec46ad4a919a84a9c4250e2f4a94fb1e3e47c5dcbc92c244f93743a9666c55fef9))
(br 152
(k 8 13 0x3c5111293b65eb713a8e9da82bfc7e8b147e221facf3fd0f21e8296ab784af4788bd30c61a9c5ea7e1e424f17f85ac44a3bf42a56b0909554bc59e4bcc333def352222c64621288dbc88d7d6e1e244cd3889db1f4f884ac5fec71a633d6e23e8799e11b8fa8dfeb523e44ebaf146882c24339a625ebb43d6eb512e5ba2682aa57a43d1f6688b34c7899b1b76be4334de5885aae48ab25da2a71516e29da6b5888a8b34544ed5a99ab7145575dad37cc5c89a4e7b92722284ac42ed7b057f866c9c2a495335e34712da3be61e23c9f324638d32a5629ac4467be413ed39689f8a88d19ab713ed39cbb62f73)
(br 146
(k 8 13 0x4e8ff13ab776b24819233fd2f4157a3dc7bc14ff13a3de0a1525daf56b514091f3dcff1fe978a92d63a4e8792d57b5148c2407fb4cc31517aa9a084fb1c6396e792d427d7aa9508a74d4a922ed31138b9fe97add22f918e31ea23fcf731c2d49d8b98f51468879eeb51fe879ef099a90f3fcf70a5c553f171fe4fb1da61f25ead464a744b5f24be0643d173e4bda5a4448887c0d3a591ee7fb1c4bd0f3c8ff1772f43d6b095b869a127bd6c5396e639ee8d0aa23c775288384a7433cee4254e4256e638bb43c917baf443d1f5396e6386199f357bc7553110b327d0f5389f14e4250e2ed9ab314e47d0943a5ef97f821e06b509d9794ea96787f90997be48785da1c1fd3b299792f67c0d6e19ab727c2a53f1f09966bfd8ef1)
(br 164
(k 8 11 0x3dc5b9eeb113a455da16e4fc5dfac91425a9225e83cc55da2459af91ee8fa3a4bd232f48f92f7bc756233cff3dd153f431e3e7bc7523092363b65227612274ed8a9297ebc47b96e3dd1f45da62dcd32a4da424978cfa3a3e7baa63a2128aadc4b9154fb4c47dee3dcb797aa57a1e25aadc8bb4dda44d0317a63bdc9dc5c6793e63a2f1f7ec4444496c1646898c93f44fbc64e222cf31dee3f5390f73b6728e9928f1038a939445da9f12d7c935889facf8b92d0c98aa3b4320b1b11d9ac45ff73)
(k 7 11 0x4265eb731c2a526cf05bc257a084c765e87ade063fd0f7c98f43033dfab19488799f3516ec740e1242487c55f23b487c0cc77887eca443e2af91223f51d58c247ea2af1c2cdc45dfa82a1233484d0425a9f4b96e917c881952cf0a967891122fd2a53f1723e27ca967a5c54a1258ade223b45bb24679fe819232dd1f162ff63c242f55284be47f96e2a59e47cff63bc58b55)))))
(br 59
(k 8 13 0x1669d3e49492f3de1229ccf3b5f29119a69a1233de2991da13b175d9eec90bb33cf72661219e76a45f23fcc716acf7885baec5b8b74ebb5932512f43cbb25ef78485d9da4b59e917c85ba44c92a62213a325da67adc978cf87aede242484a442eccf3dd22649531124e3b65e7f99ef11e28b9ee7f89d3e4a3bc59f73a4867bc47c8ed4a4cf78a44990ed2756ec921e5d9ee67aa43fd0f7883356f171770f7c88bc3cff33d523fd173dd937398a547fa0a7e8cf3fd0f19e7fa1ea9324878c77f90321ebd97a461221e8d90f5eaa4979fe87c25f24bc5392f54b3c32612ff0ff152cf9a9297cc3de2c5)
(br 50
(br 176
(k 7 13 0xf124431de299084aed3e5bb241faa90f254a7c4bd512469233c99a7697bdd531d888c722647c7ed1e228ad25e23c51520a2362b397c854adcf764a844b87c9624b5393f5db174f88ba447eb248a91776a7d6e45cbd2a440cbd4b85bc0d221fa972a53f114244f8a95dbe59eb919e589523f5920c72a5ff15789171529c843c7d77157c84754eff152cf3dc7fb1e12c5)
(k 8 11 0xcf25c829f276adcf71095e90f7c98e8185bc3ccf89b147c8f916663bfe1249cff0b19ac3de2272272ed4fc5c2c6230f3fc96a1245e5216f2d0a94f9674bcd622cf5cd5422e2a968ed2528abc64e31dee4a47bce476962325428f111455622c51176a7c4a53588b3e2e09531e122a49f31e2b230bb3b5f278cb5277fd24788ed8b9ee0f153cd517878f92a4c73348492378aec254cd31de2ed7f8206b748c442dd22f94244abc44d61ea39518b9177baa59f25))
(k 7 12 0x12ebd45c768a1588f1424f962bfc4a4c9978848a13163a5dcbcff5e9234bdf22448b0c548976978badc173114b8b9458bb548a9116a112e830993eaed7a142b52a425ca95caedf2cf0ff3e4f12c4fa45cff10e58c7d8a11d5b9fd1f16262bfd42c7))))))
(br 143
(br 120
(br 86
(k 8 13 0x7ca4c90bcc27af93e87d25d1a265522652593a7c54a062129d132ed4f92b046bb65f0313b3f93d768ed13b51c258af94388787f3162af90f643c0de6af09f7c89f918f979a9c819034a9621db111da25e2309226236063b6221da9b09776b16132f4380aa7976c451325e264a98e9259192776c0c5493b6989da5ed33093348d1314997b4e23094fb1c818315f2633382348151be43faccae2127687d3b49990b4c24a76c85a7274f8c503ca8d8ab30c559a4a76933211325a9da84cacaf8b31fc51bb68628d253b451c258af90b528d362d5252c292bb51a93c0d0e48c26cc516a4ec9eaa91cad4e0ccb133481c8418e8681d2c54897c258a1ec6352e868311b2313e4c92a2cd62424eda489990b4d8eff)
(br 68
(k 8 12 0xcd59a4c2d67af3262929034967a9f0ea64864acca9938ce334b112566962671a61259db4d67274f89f1467ea13031f24953d81aec4ea1226c81262637cad4212c54196a2128316b3d5d81cc7f76cb52566acd0eff13e7ca0643884a7c3392f034e88d3f48493b035a87e98b03588570915aa5d52cf13d588f32c53e1a6b12a47e976959596744ccd1fa9e99abb7c84fbe46693e5dbfc58a26f359a9c58911424445095a9632f438fd424a4a4b114991312381b34a92c53e09941acc49aa45496b4b16a4748d54cbc62ac4a489992b35fec7)
(br 77
(k 7 11 0x1391ec9781c8c9f0812552ef305ea553e79a9c2f49eac6063e4a91f218c671925781abe6e20651ac449606bb0994257a7cad50e3cc3cd234acac91a7d4eff1fe29e224f84ad4eff0c553bf50954853bf453bfc94858cad8b095e8488f35495f3718a57a9c5088362a5df2cf1da3b50e18b0346a222ecc544646254c52344ac45fec7)
(br 149
(k 7 11 0x13ebb1266793ab529c4399ab30cf998c72c5da15ed32a6123e48d2a50f07b24c49b3d531115269c242a5fe919e6fd53a5433e6610ecf19e7fc9ca91f231d9a58bf56a2c4b37684a6470f19f112aaff1262cc48952937f9e633646fd53a84998b3768af25e971521da7fa1c9358b1c54b3e123f50f3fc3fd2358c254ec5)
(br 158
(k 8 12 0x679fe79abc1a59e79a52a715e7f8b567843d9f6753aa47f99e3cc79a227fd9d4ebd2421da5d963212f4f21f535648a754a7c29d2624a793253e0794f92e1a52953c3de60f32ecd2494f3492a44792a4f890b149543b25feb30c96294233d522f53e10eff598411f425552254409668d12a7d62c942449f1224fbf54262bb55e18a5e93e5999c919e6142f359abd4ef90793e4a91f2877f85e9e425576f92a53e07148a1c4e66f231399bbfc1fa873149576d1c2568ef35785d93a7d494ed2d59e0f27c9521a4793e50eff1761e56254a7c508955898a54abc548fa768a95ab3ccb03)
(k 7 11 0x67c44ff14e67aa48484392f674259e14262d9d4ebd0a1315462d4a92ed9e1daa131495578f353be425de61e6a721dfeb31f2212939789591862a444397a9512643a8493a65fec7212589da4847e8cf3ce2a27ddb490a98e92d76c0c8a9daf9508af244b5254638cf819f2a111a938c769a6433cf346867c0e3aa9928a91e6f919e2bddb0312254c258a65))))))
(br 124
(br 100
(k 8 13 0x126ad186c51e61e5873d0f228c9b8482d4c6a3338632ccc3067afaae9d8c5a5a8e2e15ab52063149559aec1fb173b498ad5121fc42696426beed568fd283154258aa343bfc28cbb338ad1873d4b8ed2b4bb4392d172fd1095c95aed07eae6a22be999fb3d26e5a2e612bb8ba7c284b99e90930d5a09706f7ec5e7a0df174dae5762440ea914dae4215364853d7ea8484a42ad76845d1321d0250ce41471750bf456a7a4f4c2618612a49b2b68245c8ba82872a54315056c56a2a0c247f9861f44127aa5061c54f236ab4a143846a6cad0fa20c7d52cf62f2162abc44d0e2a52625d864f4ad79935142fd3b45aa24769873d3193b3fcf395895a7a56a0c5d95e568a17e850abca362a1c28d8a548fd9688318e968f0a651854d0456a7b5f798448a74b61a5e2ef7)
(br 90
(k 8 13 0xf34ac9894e31d269b06794ebd549114d92d46c814451a27296a6a43ea28d0f74697a66aa431e2610ec73de2225aed8b843a8dfe9b03de96879da4614e52d0ea33ddfe09ea344d9efd98a2431ca725d7a18e969115ea24445ee4458e9315eed4d8c71314398f112629c9e71315e53a8c3ce92f77ea8467879bdc54b3c549fa97448cd0f34792e29aa949bde5612679bdc79a5c1e6f73aabd36b914628d5e638874dd9e142ff25c3aabca7222c74d851922cf14176abc9891221d22c712e6395eb314e4c451a2f5167a051a15152d4d7ba4c26cc63db1c3cd263da9c11a5751913538732aaa34bb3d52ad)
(br 135
(k 7 11 0x25ab919b311ee4bb1414e61b347baa66219a973dd720954852ec362cac508f230d5e3344caa53e30d096792133424d213357267a65094b8a32aacf1528d53ab44b95e01e686b34b94755d5ef33785ed1c579f53e19a71314a919a488af54a343150a48952a153889143908f229cf74899a7111225d72669221eead3c9fc508f72bd0a3dcaf25cf2c51215452e27c973c8792a2955794b7baa5873d)
(br 80
(k 8 12 0x4687baf53610352cf50a3cd033fc9ec5d53390ad5498a15a917684195aaf2442bcf748aa4c59ec844b95e63857a0d521f454a34bd9c876a2e6797a9b1533d4888733c62abc970ed30e869112667986a956c549d848bb5fe48490aaa059a9e7aa59cabe2e79bf415262abe722bc7915ea950c578af25cf2c58a89f25ca731c9c8ed18b1729e7aaf7ec8c22eaf9e8ed48848a1ccf3dc9731e862e43f9da6787f33d5a790af1eebd3788933e2e2bdda914d8598a3cf55eed30c30e7a12eb90792467aaf768b344c5dfb2d)
(k 8 11 0x2ec19a3ca54ad0795d9c62e9f12a45d2b1da9b5c98a244a956abc4a94627d9a254a3244cd3393928c952b52b57a9c4d87913ea9335126291325a7956b1c3b6723b453aa476b362227aa98184a97a5c99c791114aabdfa19c5c98aaf038a7d5a629e62a2b451b145058aed0a398bf6121c49b19e488a5136918bcf43f57a19b3d4c5668911733d3619f031664d9fb179e92330c7ec5c90b3e56b90b938a061228d8b94384ab65a97)))))
(br 132
(br 86
(k 7 12 0x4f99e206316432f45e5a07938a7cc72545d8f2bd0a3aa96113f412c3113caa6469718e819361ec49a5c8ba9c5392ecf54ad47b8b327d2e314a97f84e95e872762a49591a5e5621c314ce43bfe06274af98aa315221d8aaf08354a7c5498a978bb2425c90a9d2629c769624bd2330a22c74f8af27c90848cee22535552434130b1dfe0a35798c15530b2479769122aa79106a358a7e2ed3)
(br 149
(k 7 10 0x12d12325b4c12aa94b8f7162bd162fd1faa95a8a964853c5c5892a31e5e9312a2548b98e7d58a7da73122e17a549e42a26f48a56460954bc8e1e29c12aa71669737c5c6394e9369854bdc59a1c43abc5992f484f75486f4aa5d92c50cf2bc4f95ec9162d38b8952a4d30deaf7b8cf106598e7171a6326ba5e9db2f48448d8a76a5449bdd2eb9)
(k 8 12 0x265a6649f429da664a542f51731d2245cc791863a0c9712e53a6425e2e63a45a62cc1bd2e43c5d92c51513b5a61665e8912658ed392896af463a4451aa46391d54922d3028d1f175488759b258a20626476a062eaf33c3b62e9f25a97895919da48ea20e64fc5e76975c9941fa9f5c8832447527d522a4c7628102b98bbf459b165a878fd0a725ccf5e9faa95a89f058a5f11498937f9114fb1c5392e25aaacc53f1769a248b99e0df175c8cf18abd0cf62aa4b991824aa988b1c28c57897aaae4de4fc5da622291b1d031da5e8fa5cc5d6a01d5dab97fc0c62837abc972541e5769f5cc5d929b)))
(br 136
(k 8 12 0x166b90ad63aa42258e272895e8a731d534b08795841c94c3908c315eb309d4795ea98bb2415d665e92113b93c953e162b56385755aaaa7c57889106224c6ad4fd2e2ed31663fccf5e853a84b98b85250e4c54949a858e2cc9f15e57c2c6a24ed2d3f1764850b1c7681fe76a153a7cff0635097209131863af891aaa853f176983357a5485ea852aa70b558942c70a8a7c12a9b58abd721123eb248115e4eaa42bcf2959ec5e46fd21e10f24a53c8676933fcc3548972ec489774b0ad4992ed316a61c3d7a142525134b152ad0a1225267f95ad363856d2cd308f54b262ef7)
(k 8 15 0x62bfc26d5e63c0cb504aabcc71329f7fb4c7f8af81ae48b88a89b14b4fb4e73171460aed35785891756b4d3e15ec5057578fed359c85fe4b53909d5698b210ad123259c84eab6429f1259ca4224b2127d3622b411e72156abe06c90af8b87995513ea18bb4c27b175096b2958867c0c5459e57c5c95cc42be2e0614bc5e5a1624bc5da7215c876a7cb30769e6b91e6c557c0c598ed4f85482bcf5022a4a358abd8a1ee22658a6c4d9473d578f74ba0428c9176912244af58a7d721629f1464b8c527ab157a04a950c5c1ef1754ca42cdda25cf76189d1635512e5793f3d8b8ed0af61bfc2a67a519362bcb3438a92cd2f1762837a7a4d8b326d2e2c53f175cc8592fd)))))
(br 137
(br 103
(k 8 13 0x2e4629354853115222aad48a9c797cc3c408f9425171f245d3e4aabd720df0329c26c8f88c5c8193e5ec256214eb14c44f62f1118a22f3137c25530505e9532982845d3b0515a49e5b0312524b27256a713b1782aa6220f2bd2b49b92142a2aaf15e90a2a87a442bd4e4e62e8781233d57a9c244ad57c5e6ea97ca840fd54cc5723f45091f4b0a12b4509732d28f4b408ef031272067badd42bd12647a3623deea9888ad4c4fd2dc2b56f03262bd0fd449721dca756aa612494ad0579dd724492556a442a64a4953556c4423d72152f70b65e9fb754487ba728d0ed48adc849eea956cc44991e539ee0af3de969bcac98c3c9b90f4dd2652d0ead5ba85f2b5)
(br 135
(k 8 12 0x32434d4e14ea12beb15bca414258ca56f030f35384a8794e8b95ecad6e242f37bc244864615a9e8ef4779854a4f3d24f154f862ca44553d5498a1533d316432324a5695f9ebcd4e4f422ca1abe50a9e7a57d8b2314e508a722d8b2918a51ca3c144151e1fcc6315172f9e85acf4c549653035bbc456a6212648cf398a9c4997229c5a9429398ade528a819244aa4ad79cc5ee131ab842a2d262b5e6a72125395e45add8a112b724c5bb145b9e6f72ae1e6c557893116c52ed6e0a157bcdef411439089313549a2c459a69fa3a4621457bc422d1a9179a9e7af9)
(br 123
(k 7 11 0x45c79a2eaf17a8bd7c3b47ebe5e7372123cdf2212a29db1713752df2f3479113cc52e222b6131725652de62dd5af957ad40952a4a18e95b5f5bb4c2a56e1527cbcc2c4b52d8dea5c5d1e2a4a593dafbe41daa1909f2f31fa234b72a55a3e420672fd2a5424f495a7a4f6429cbf454d1709242f962c5d5ec9)
(br 139
(br 118
(k 7 11 0x50a42c919250bf4649a6f9193090d37c8b0a62c934e132f1093e56a1770964a3c122d37c8b584a9c7c8fd2232d50961494f93f4b095a2ee6309648525431132466a423348559be42c6621847956c25a69f0c5285921e6a115a92851d258a315fac9908b5172fd88888ad4fd18a24542245a61233d64c85f207ea06c25689162b2462864a049156b4e12af)
(br 132
(k 6 10 0xc504b47adcafa7c5c94e153312e5624c541629bc2b56e2e4deb50b92b56215e4fab53a1bc8f2bd8ac915e4f84b13ead538af62b4c2ee623145492a5d93a4b58ab764857b15a729)
(k 8 13 0x1625d8bb5b8b157ad44cd3e2b55ec91524cca94f8bb4cc49c99b4d3a54a7c266d34f95e12ab75d98b39649454e454834e6345263274e5629f17629d6a1a6c94e85ba3c9f28a9cabd533d116a588faf95f34d0e4fcce23050b96985793eb10672455ec529d422e4a11429f09d509a627d73330a72eebe29c9c952b12ed5e17305284d34fcf622142af0b958a7c47858ae55e4fccc1768faf869a8ab12ed3e2c4bb57cf44cd1e485394cc5bd5f90cf55ec564bf4509295a91615a8d2d49093d548379e73d7ea855e4c53d2520fa50a467aaf1129ea7da6414b532423d6e4f9e4478b98281233d7eae592af5d86f31ca71524f5fa8f14ed313da28a19c84cd433909bce5433d7e8bb2b456a7ac990abd8af9)))
(br 99
(k 7 10 0x414828ad7cc542d6a13155f290c58482bd8a6f8ac8c31612f3133889233cc48e2a9f78c9c50a0a1e5e26985494305123539a6f14f8f13e4828b1315e2315f2b757d1c9582c5a705888a9314959e6247315d843c555ab515a5892b2b58ad384891a0abb246698b52855b1514269b15f226f290a12a64a0ff234dd5b150a113ead58b4c54a562452b2ed3626e699fc8756b15e32f)
(k 8 14 0x7684c6bf3314240c44a7de227a9f64bb427e43237e89f0c99893388d7d03828c54a45d9722ede2bd0b1a2a2a498c95dcac1a6ad1e2bb5e857d925aa4cbb95c24445095a8b11771116a37c260a4cced4dc848b13160a6f6485897651dda951252c86f47a24a10ed9bab4378ed1bd36244ad45b15e3031233c42bd4278a44c90fe91ab62a2d52515aaf0955e95b095d9154240f29b5d88b56bc58a14256ad49b9094550eafb24489922b66e12abb262c91223c8feadafbc5da13e892844f87f48835a1d92ed69be65eb7))))))
(br 120
(br 135
(k 8 13 0x4a4cf3143cd761529567867aa58a7702eb15533d05195c7767879acd4e0a779aed3e890ad9387f5796e01dde6a9a3abca1add76414455fe99152f3538a72dc54bfd8a1533d67c8412f9ba2445a556e13d7f864bfceeaf25e2267a0ee9ea749594add8a13f2f047cbe86b75d8a91525b9942764e5ba242655e5b9dd9f030a962811e4a95dfe61b14bb578a8aed3e1533d314668a93152b235389d2d4a13142c8499dca7628471bca750aa43155e0deaf54a559f2b)
(br 127
(br 98
(k 7 10 0x15e21cf251da6f92549a8cf918f99d8a8cad2b090c92b5f228c9d2a421df2ad84cbc2a4bb0faad3187c9e4a90879ba25660af3ccae373d1024ed274ad224ad3b21cf21764a95a7915aa17c9371dcc729ccf549474dc4a936b712a1e49559a1d93210af9586496e3266eaf2ee062127913d4ab2489598a1212796388da9c958a71dd3a56c255305)
(k 8 13 0x4a8a1599a44f966893e48e86b3aa0aa915241831d076797935153470952a509b3d465620663a5631c892128293295b3d4646bb09d4495a15a649e7279e98e48c549362127f56cdca3b4c54a469d8a9285a6a1cf451d422ecb74494356cbdf20f35089f2dcc756b4c16e63ab5a72f03cadcd356cdc3cd4213e794dc49b4d5b2790c54568953cd22508a333493a7512648c7254a3335320b72b65ef98aa36264284c91e66eb713756c9c31c774c93a4a9425b937598a28fac913e7918e9956b4e42ed0848b744a749924e5ba86062d45ba85f227481a56a49f24cabc819f2b74a85dcf45dc141d67a82a42a112224431c7490bcd5e5da5552cf))
(k 8 13 0x2a54e62c143b5e703206af0cd5699241464bb6064158e0a953c153f27064ab4f911e4de5230cad76894a458a10962c8d435dc0d6e1425851256bcd1107f2bc795698a23d675dc0c545762b58b050ad8a84da648eaa44396ead5d83cd22af2a4ad62c258f2f057b152718a50c8479a4e23ab695f474dd2795aa60a4141dd52316572f8485a9522a50557d1c3162a84cbc12ba3c166f1b7c8958caaf26ab52a4c50c55796a549dc8e922b716a54c9e06cf)))
(br 124
(br 127
(k 8 12 0xbb3b51516e4b5ee629210cf3dd6f2d488c72bcb73144d8ad6295e7907bce563a1a462a18b211222f50656c552354a846789b2a62a087a38872dd5b159791b4545ba872d0ad8acddeeb51524d9422855a2dd1251ca9246b75d9214542bd6e917689ba8cbb08d5784dc84f31515b091214d9154251ea962b24909475c93d27610f473265f11449372367f25e8da6e930bd2c98e6b0594393e63d1d4222b4708928431a362a54b258a13d48ce415e919cc8451c7950c55da4253926e8b8ee63d1deed3)
(k 8 12 0x10516e91abc8a8bb81884a0abb3144b542225a715799091763f8bb324d6244a13cc55051923f848b25da142ad3258a2d4c941577035bcbc5aa2a1da5dadcc53c8c534c7698a4b57669ade5e22a76976b70c98aaa45389176b4d3e2d41bd42a9142d30a982992bb0a18a8c95b83ea4448a2aa169bb44bd3d415024f4ad50811b3d30852ab4f2a18a8ad4140f28d8ab2423592d390b155f170b716e54837aa58b0516e619e628ca5b0cf38ba855e286b18af959e71512d52e223ccbb2a61215aa111ea92dc7995a95d0e2ab50c5908c52de122dd6a18b2154c14425220a18aa3de62dc8f95b4e5ef7062abe6e1478abdd171ef4322e37adc8acdd2215af73cc30d5f175485b98b092629087995b211e75d50aa60a13784a23352128291b9b94311f4b0ad84cddeea90a12b65e2860a28450cb48ba574b7badd6acf))
(br 132
(br 135
(k 7 9 0x3cca74bc3ccee53b152916a51b3c2a66e0eea9a584c97a79ab45ea2686f725e5396e4bd8a2b59e1162a4c53bcbc9781e5527779d0def2114e4bd6e17a4aade5212a7fa5f514858a2a490b159e15a5e88f5494390cbca1bfdef2b)
(k 8 13 0x6169d652115305152256a982b3c08f91a6ea95a895aa42b55217667a4606b5256d3099a529d0fabb122c581b256e4a51516791aec5d86f628bb0dec554c148a85495af362b4d8f2f137548bb978ad0955baec5465e2a32f8193b0a9adcde42c56489b98f2f26a91a762cec797863cbc54cde42c56986396f2f0106996394f3b4de421e72f17a648a754d0c6495337a8b1448d2b2a33754b3e0aff14b9aa563fd2f4dd8e2ce95b3c7f99e95cdd521e72f1fe798ff4d98a4bd3754b1c41a661e6a99b8bb1721bd52f397c84132c518aa1aa6432b828548913157a0f35495b37638913148f95cbc638c72f4a91675b8912658ead9d9219bbfda6f7))
(br 136
(k 8 12 0x31c13b235096a2ed2964adc5d9da67c9c5d99e2eccf5a8af33d4264c5c0f34b4bd6e296a1ade2a5d85ba859f0f0c94e9762a58e2566389f69cce4e11e4f95ebb8b85796ebb24252d52a78791740c99c9c5ead4b9172568ad22e93a7542a967c14638832c97a67867ae42ee2ea95a893b3cb919e485515d906a982850e2a5922e45d762d59eb919e28715243472caa61e4843caf45693a5e99b490b731d1249d172bcb731d5aa917a8bae5a640c4ed5a4ec844d88b5685bd9d13171123e917113275992d2444d96e9d4a952bb64bfc2bc21cf2ad15f0f459474754b093a8f497fb4d0f5e94b34c20d9e57d1d0f8b94325ed36387fb4c828ff69a1f2110630e96879a7175c94b2422b6964bcff1871741c14978ad31c8f7fb4c20e9650e4219f4b19f439ac3d52f7)
(k 8 13 0x8aa42ff24245d2150c0c0a15053a274bb90cbd6e4844894590c5d5e14298c5c0bb408bb2dd2b398ba069122e81a744fa0659a5f150d34f9662073722ad3206c55783f98a9112740cb24da742c98a795b8b725448b1577217fb24263512bd76262617b89b2566f67841aed730cf2c9672b26d3a23467af4cd07b1fd9e4da75423dcbb33c3488b34c5dbde6266984284d37b99e1e6af33ca73487fa0cd39899a9d568bb12f3fd769b4ac678cf31e62ad62887adc95bdc67ad4cd0c533c66bde2f3115e15e5b985ee678a326cb72bca962c85722ec5dad42ee629d14215e7f96f0345ea298aa45b8a909b25e7fa1eb73ea75762ec43cff4eadc1f516af62c859305)))))))))))
(br 98
(br 131
(br 120
(br 68
(k 8 12 0x214a14bc5c56aa429481478978189e9229754b0c1dd521de2e4bd1325e4aa5e06bb12a6495a3ed764d5050fe7f94724e1e82cdc42a552e22f4b22f05103187359e91782cdc4d5e67fa764d517a593b82c94859038bc4d1eb315a648254c659cec61a26598c92ed022ec914acb62e49484a4b2f0b144c9596a4b170da25cb6d1c9e89daaa452b2981adc8c9173ce4a2b45d95a1e648a4ddaa99784d4d649cbc7997d6245c49966ff0b776a442ae5a2c4b32addaf32129aa4a3ee5a7eaed2a4bd0b2062365b1710a5088d49bce26c7)
(br 57
(k 8 13 0x30c87adca7079a9e5629d215da5410956c7d2e10e49a3d7625d8627ec31053ccde8790f9a81be0ac31a70b9fd5c859e71f53aa476a123fe4a0ed47a547f91f25348478ad2ecc97fc94959690f254a7428ed25c56aad0b12156bfe3eb30fa242b79688f9a458a4dda42d2f16e559dc8c9167d8ff92a855a1dc8d3ec4891a2cd2b3b08d7fc7cab1524d956935d88f24a424ed8fcbc47d521671f84bfe5642476a4b4b14e6f0b14994ed31259faade6c712a9290f4bc8f618496572f11e55bcd8e48497c956f03)
(br 46
(br 87
(k 8 11 0x4d5210b2908795eca4c92524f6428f92143cad3cd16a920a8a885cf52f4d632152bd13d54a324f5933790b0c484ee2569bc54296ab216496d948ad8cc5c284516262867aa913d5b552959493f45d358cbb44a5375492a15aa92f4952329587726c6b8bcdc71a28a92f62a4dc798b28ca54b69c66b0921e52de63cc6b27a4aca54227a9aca463c24f22cc4ea05922d3355049da6a5a696a0df489db430c84a2ea63bab4348aa21e8aed0aa43cbb324d24ed29a2cf55325)
(k 8 13 0xfb23e49c9552b30d24997a256962cc3ca4df6bb01bced799173b59245d5aa959879aa5351872b69864acc811929513d499174969624e1e4253f45d0355aa5768f0fb3b61e568256631764854894cf57a750795e8ff17b2f45d52ad1178fb25a612b425527521254c3cc961890838c0cbd94a12790ee81b257697252569921e4a1908319673b8b879177294257a485191924ed2f5dc9412b3d494ed87992274952aa9e9c5772981adc7f8ed425251d52607d4694a7911e49aa576484aac2454c944d8634ecee818a2c5c8b50c655a4544591e89a2b094a45995a1533576c648192624d5250c95e6c7))
(br 178
(k 8 13 0x4b479425293248490996a52929641db2d4c52564a043ceb23ccbb948ed24af33fe1223cd364a549e93a465da1029524a7914e92a1d7609d929e5e6097215da9549593350f3266539870554c79cd6b216654d6e284a761c3c30e6abb948b32c52d4d612bd24a22c6f94a124b429dfe57c655a4649125a84a5292a6a795d9134a5090f32512a1db19167253ccd5e6c70ed3cd131dac99691384897840cbd5ec9928578de958c8f332484a4a6f1e6578915ba2c2c487992955bbec1b51e598d6c394c0c97891378bd2ec97b1cb79985f20b37618c347c61cbc5dbfe32142a730cbb0b745986919485bccc2456e57c944bcee3589759b0d9321)
(br 35
(br 189
(k 8 13 0x2b6af0bb638bb284bd5b92f42d5f1308f1dd525e84a43bc944acd5daa92f55e11ebb2de8592a58a2c4aaad8ef316e12af3276b75d8799922be8e9555c0c23ea94784895a4b593174b896bcc495428fab58e12945b1c5487da4652975e9293ccc70dea918e3cd2d9a9355ec255ed316e25b2912b3551de67f8ff7d8ff1ff471ff3b16e79c0c0ad43d1dfe0df3f14a469034b12b4779abe4a192495522149daa66a4ee56872c496a0657c4c818f33250a57a55dab312f45966117212a5421768f1353ca5e061fe2ee6a975e88d8d651d3743a5f3525f0325e4f65282cac0d7479b86badc855ec3)
(k 8 13 0x94bb48ca4aad10915e5b9870f94af43ce52648c94a56615e8b0ff51eae8f9bd5231df62b459af43cd8e15f474a56725226599e72d84cfc42464bb526255e61daa91f676a5476bcd7615e97b24f3212bd698929da9342cbb2122bcab76bcd8e3fc7fa1f092328d849a561eed0ff9d89d57c956610eaf035a755ea915e43af58735147578c98f84baf4a9981516b6af61c84639095b86b6185796e5d9930918e12e4e9170f5bbec87a4297b0e5225e2be9725425e605d98cab296f35499325424548a9978bb2bca9898559c4b33252b2976c0c618b70975eb4c47b0d222065ec2421d6661aa55a23c479564fd16c77985694a7921291206950fe4791f4ed0ea95d825c7f23d673b47c4d5214bc0d9317))
(k 8 14 0xaf29cab698a1619170bd3b4a550b0e5617ab72ac3b68e2cacc5b57a57942c3878d311624a79598ed4aabc69956c77989516e768d212f473b4fa26c77529e5772915661852d5f1740c53956c779822d8e5155e815693508d2ac873e9e4438ad47879d2d5e45ca6cfd355393b4ba05771910e379fe7988ca62753cc98ab455aee2e45d2f4d443957297d882a9c82a7a8b25c98a7a4fd2b37a6a87618878b330cd323e819bde623c875da743ccc3409453fd0ead928379862eca3accc343c94619562aec34bd1343ca434c65daa910e4d956529134d51a16f2d4a8ab1e65da9444ee2ad2f42f46f578bb5b956953c8bd10e31cb330cde55bb5523cc94a6a2ccc796d5456c656309098aa5665d881a756e34cb31530930c2ad7661c5d1e40cb68ab98b4c98bb42ce5a81b0d2e4a49eb0ced26b091365291a2d2a94ec955ec9))))))
(br 132
(br 100
(k 8 12 0x30c4bc4965f213badc49861cbd213babc07796a9481aad2e0b142c74429174bcb5a612f2108f55a1423ca29d14a21d3a915d88ecec7f8949de422ed478bcb44d92e25cde3fc0d6e9523a8f8871564983d926559de768f5d847cee9761826c6b58d544891e43d44908875689ba2735768ab8e91ca0a2a5b490d84718e88bac513486aa23c90a764a5d23a90823d57531de6af757aa42a6622c451dff21aa8a911a2a50eafa888511ebb13b47aa43b51d9da5c4b4e20da1847154d465e8992d90abc8e09547aec10ea51729390abc4b6424b503051969da854aa5eca0954950ea925c5d92f2d12a23ce28540ce6b3)
(br 105
(k 8 12 0x7bcd54f0f1868f15259bfc3054e589529090f474f33fe1a266ff1632f63a4c16297a5d162ac58a5d2a28eff5991563cb42565e12f4ba5586187413fe1a0eec351d2f0599d52eff9083b9724aa5c588fd90a9e2f1f1664852a1fe75061aac5c96aab2b434c7588a5c752d31c9aa6ea08f3a5c35221dc7b1e68f2149112b38a425d126ad137a891d3ce962b4379267f9d50f3ce830d54abc4b9662bc24e5e975c81ac773cc841d52e43d0e24d5f415487fa1e8711545926c712a1d536af22e45c3acbe56137372563a1272f0d64dbfd5a97588c70852a68e5950da09472266ba5abc7f8af4bcff3a9355c86328f294aa5d22bd)
(br 85
(k 8 13 0x2cc47d6647d8f2110363c4c1e67763bdc63a543090d42a0621b2121a90abe1e505e63dd21242955dae4378fe08e554a686d055e25423c619c682f70459275b4dd5f218e8871fc498eeaf2828f5d87f23c0f7869c682af798ada3e5cd053117b1311fa0a62f711d578775ec861ea90935798e538ed22422c9b57976262ec8791379a2c25a76a1b0f3cd0ab3076a1aafa0aa50e0a9abe82a931deec111f4297a1f50d4990f2a51e15a4363b1f0bd4850da38932f6a70f4b849a9c952068fab4f36390314c0a68b3892b1d15386c3c2830d94a5a12b2da3bcd5eb1)
(br 125
(k 7 10 0x97087ac5662c54e9318240c1bd2287c356221e792066f8eadc2f52212e914a853af5eec30bd439352f443d1d58a4d662a454966246064ac915ea5d862542563b03122bd5bcbc434c321abb4a9522a454a1c2eea29525a56ac566166b1639612c57aff)
(br 75
(k 8 12 0xe2c32ec909352970d484e2b310324d5e5b98630c5d95e5bc0c5bb1ce2206b7063a1a0651d4361abd2a9121aa1a064990d136448e30328681a556e25e4b6389792c8f8757f98566b11666189330c45c634a89b5eadd224352112690acc955dae447dfe2cca7308c72cca7588a712a97aa424e6e4a94e29d66b18e85992a166ff45e42b95dc64434bd5b85497ab91dca749896a6b2f25eed071978a925eb9908a71da86ae562931262f572b75984397b3523a9abdc4c57b2f11f59848a14af2f52a474bd53c85870f)
(k 7 12 0x12156b1c63aec5dae42cd0d0937fa5576c114b49852e1a5ea4c735b853af5863cc3cc9360a5448af57608543aecb908742849d1e9621d76c1598a915154bcc22cbd2c50a54a4c24e1a5eadc3f8a94784aadc9314114a918697af33baec5791ec3186378a92c52621a932422946f24ea286aa55e5baccf30f))))))
(br 140
(br 134
(k 8 15 0x186af22cc71a66390b4855e5f21e6188b698ad3cd8e3f51534d3345ced22ac357cdc2bde6909fa95045bce2a7ea9c8e8b387842a9da60da3cab429e2af36388abcd1d57ac45596e61a2a9089986d58abde60af25dfa950977fc848ba2a909e576b915e2cd2a30c9da4d4e30c61b4c699864855f3709369a9d5a24c2c51549acc47c93a09f676aac47d0e90b0e1e2168b9fe790934792157aad76282872e469a9c4793343869a3e6e2668f5c843d0ea123ed353d45e6a91f62bea20a743acc1b443a154eab1f653a3ab7878c708b87a9ca0a661bca7a5abde62bd0f1175288f5ca345caacfb29d76c1)
(k 8 14 0xc71431711e23d8e538c729cee0bb4798e2b54f3f49853cfcc75085d95a17649c94a78ecfc2ec5d5ea91175d8508b318e53aa5262555f3f8eb0450c5456863ab5422663e972bb0faad57c844a9622ccaf172bb8b8793cd8e0c99d9422ccc30a78795a649755f3f45d52ed0a760850964ed0ed35ab63b52753638ab22658abc12a8525d6222669cdd425d2262e25230e3e95818a730c3d926c71374bcde619562ac8bcdcbaaf5484aa2e45e42ab22e90a5d7634c619a69711e4baec619a65d8c34babc45cc357c0c4b95e2be2615e4ba0430d174bc8572b311e4b8c314155455e273d8b9da25d865d57aa592fd))
(br 144
(br 130
(k 8 13 0xb72ec8b9862ee4ac916e5d843cde7faccc34bae43ea622dcc729d2222c639bc991227ea9d8212b93a74b36489582a8eaa7489770d12b45bf572264bb2c492b242cd2eb996a4c609020f24ea4d2a2ac630997f93f5596e7323a29ca948a4d8e13a3252e9522c2b66f9faa586a113221c97698792649124d8e29c4363a48d0455987591862b4bb2ed555225e7fa5c1bd865bc3c17d2e0a66f61837a6d6e915caf460849cdc5992549976c13c8546f2aac747e94730e1a568ab5dd6492937619ee42cff12637b0e1a91549256490f3f4a3a86a59772d22f611525e8bb96c941674b2a4ea2667f94cd30a62fa4c63488ff0c2ab5dc3572af)
(k 8 13 0x619cc39ca459a6430d2230d173dd76b909594837a45175c86f22d5e126996387fa3a2f8a6976191731c2e62e53ade6ea115218e57982792069915ea98e81dd5ea912ab95daac2beb225c50a9e5260853a4d1f26248af43fe3aa14c92f0f74ba4572d312e619765b95e30c1dc9b8badcaf8182852ec30f7a09558b85f61abd5215f4145d131868bae566c90bb5c8a094eb715295857cdd22c350860972bb558a91532b698af1a659aa64caac59972b728ea714e0da254de975cb0e1e2bca7142b70c1116a13c8b99bca3abd5253932ab1031ef0f4b8ab0aba3a855ec38e8ab0c34bc7c94ab251cbb5cabc538a78f93f24b4b57b4e161865dae463892a8263578972a586a1061c755214c975cb4dff0d))
(br 148
(br 134
(k 7 10 0xb189759d04fd1fa15e5b9869196a542bcc32dd23051a6879f6504fb34c34df6a0c3e2a13f95922fb34dfa1667dc3c639a6f31174b98e3ed0f5b89769a465ab10a7879a612287addf63ccab049a854ed316e9fbec285da53947b4c3c2dd22799772d9e90f3cc3cd5f4724e21ea8bcd52930538de7348a1eb70ab5783baacfb49aee0ac1)
(k 8 13 0x81c3cbb1862556e2ee2e911760b0a556e57a460659b24a09f615f518790f30d420e2930c397c0ca12bd92a90b726e87abe063ecab5998e2ecfb2845050e89aad52c11f64bda65d84bcb45bbec1bd2ad34889e953372ac0de955b98efb34d8210312b9ba555e4dd8ea11418eaac45d534ad2e167035b8819fd1f16f2b63bec12f535e897d4d8e0bb1d1124f4bb478b84bcbc5ea5e9395b4d622bcb72c425ce222e9758acc10e71599036193d0ed2ecdd5ea964bf41bc3f582938e830d2287c557a3f4398935db041422ade67360976c72f414e92a4e3a14e24cafb6857b264b1da891d325faa99f81a637c749d5d526a906395e9330d52fd093284af5486f584b15ec565705))
(k 8 14 0x15e2ae3aa9166284733dc7babd52fd20a29cfd3b58e1764b5171266f59c1486a8463966d3166638f32ee1aab4484ada6fd16624c969bc8163c143794243d665d8bb10ab13dd570d4c88eaac3ce1e6986394ef350c343b85d98eab21a87b4d261d54305548508d31a655bdd8234c23de6f78a85dbfd171a6b13de5b0d21a30d425585ea45a6fd0c30ee49ade1a136b75e84b8b748af62a1225dcadfa1fa96acc378468deb7489e65dc35821270d176fd1a6bd54c157218659a2f2d24a61a2ea9089aee2e59bb4142a98bc559331))))))
(br 143
(br 99
(br 120
(br 86
(k 7 12 0x92c0c7dac47c9f626c8f5287ccbc3b5f32121226c8f167579cc4d1a23cfb58c5c25d664d9212c4f70b25a26c31a0e5e2cc8312f3b91a630f27b9088314e7b58bfc226264248bcb4919f3251f242d0390bb4f20be9758aac4d85d419130aace626fb8b8a5a27174bc4beb22254a112832ce8f157c859a2709858b33ec3991222612837f857a0cb33ec8cbfc23ce62bd670b079268e22a4f941c25da87)
(br 93
(k 6 9 0x9312e8d1269529c4852f318f624a849dd263ecb31dd0ea517a7e9093b9f6a9095298fb424ee3ec775494b44d12ab)
(br 149
(k 6 9 0x2c506cf1238c9ec7d854b3ddb031f625e9327687768ed2ce2efd0a97693b48d174a87b20c930ed41a1cb35884a8a938a4c24ced41a1e5f0925e909523ec4b50633bb6322c441cbe12ff)
(k 8 13 0x21d1ea509333d1eb108f6988d49abc43a2e424ed85a6c2f6168b885a54b167a9c319263f4fb212295da7d9950eb310e3b6324843ec849da79a3a54ee226c128536ab14e5488f14e93aa8a912ad3076a129581aac84a4c55943393b8b109544e46498fda39daab448811da12eed559e47da8536751f608943bb6123b5034259e40e5e3ec224a1ae92e5d11258bb62e2cc8917aa10ed8c88984ac5fe0af3b50e58c2455c8c76a124250f2f0b1818b184b3c2055e5394214c89558691f43099efd3ed0958c5e723e4fd4244252653952650a92adda15295849dc498ed54909589093f4ed55a268e8310e8b8fb5e91510957cb42c4a784bb4ca3b50307b4a8af43c24ee3b4498fa76ac51222e67cdc769ff2114e76c2d3691))))
(br 124
(k 8 14 0x42c63132cf1174399e8314e9302cd0e89c2d5f45e72274792843cc855a4247b8834385999c76a0ebe8ba27392e6a1abe8ba26bb242899093cab682ab0611dcf218d4220c304a19cbdc27283308ee79558c1109306262adee8322a4be12bb2b51b2307d908974c5fa45439a6e45ced4194f2156841a65171e499a2e53c857719139338f62b4bb14c731529c89d8aa128322a84a36b3438872ac22a9ca84c14db3e26fb)
(br 132
(br 125
(k 5 8 0x226588b5a8eb18eaac899628eb3c2b5ee58c8c5990e3d962ff)
(br 105
(k 7 11 0x4bc844c5417b8959cc97909542ae262adee4a984a492a5e856a5e42791061ecea3b8ad9888312f49cac4c8f6ad388972543da0c67a3cc21d47f9263da0c1d52e1cd3226cf6ad90aa433d32498ff59913558930ce9b23d4a474831124a9267554b041cc973c8a77b87b4aa4425556679261fc975987b0f6ff11997a4c4bb3d06b1)
(k 8 11 0x1da7fa1c15b2f308ed3fe429924649b04919fe8b891bf436bb6621846d5689967ac45994e768a720dfe2548360847aeca707babd0644d3644d4e9108357b06468d05d92d59d24bd9783aacc978ea770734194f199089512a1ec875687b21c9341c65522544855b2d4883da3c8311e24506cf0399d41ccf2488da8367cb4678f63c8a75694319e7341c6562970c248c3ad062650420eae5244ed74ef237b881ac3471daad2ee4219e9b1da51ced48d1930a0c389ee50519909dd524943b9d4830773ac84224eb1328247646f7608a720c41a248e89341c644b90653ab562ab)))
(k 8 11 0x1daab0858a5869e5dad3020d9f1711295bedfa2949122e95bf4194ad5592b2b5a6ed90ac42865228241aacd39c894abc25b39858b148606ab058ce521859fed315694bedda14aac932d3246265da0f74c962ed698499fe91a6543312467689b7d9173b44abee5a1576b15717242a73ed43297eb0448e664854e8b81664b40c746999cbb1423fd621844b33d028319e1ee768ba46fb7e8813ec41bf4568ff41c8412d0a1ed1b7d8fb968ad3fe42093699564bc744b8d34fcc254a4210f3b48cb2afb2f45e72837eac5db19))))
(br 103
(br 124
(br 120
(k 7 12 0x97077274973c83e91287a5d2aab03b9cd2a1e6812553a3f53d27a9560a9c1da77558a714d1b4982b35576c653149429e633d3a84aa9de6a9043e7e95a9d264bc5b47d8b95916dda849749290376a2e84ce506495e6af0f34d81d5524f45d4e12a6928484af506a3)
(k 8 15 0x30430a4260ce43cab44c55a28d13435e66084d8f651c349fbccad21a8510d3bb06724f48322ead9089b2b62aa10972bdfa609212bc9d1daa9306560a740c54548c326e6e2650653c855a204a128c57bf48aa74a90a799b05e719146305da13a60890bb490c2552932428492176aacee17aa3274c108aa855e4c53ac30ab28d82ed155608c151c25062a4c115260a545493d5ca13210a94990713232549824f5395088ca867ea353c3c284569e62a84838d44a895a812853a46c9ca12a89d40f36112e555275138843c553950ab5520793baa441a6c89aac3993d1433989a9d82fb))
(br 120
(br 84
(k 7 11 0xed4c5254241f6849dd2612afb4253624d2353881a32ed25e2929b76c24eb2b0de53a1634df6849093ed7a3ec918e6a77e925207291033b93721425da910955592684890aac4d6ae8da4dda1298da4df648c9326aa353c3c10f21e7127f37499dc9b76819547354ad4ef3)
(k 8 11 0xceaf29c2c4ea1634948a6c578ba272af3c95d4b4fd58a0c769fe28cd324616252a73b61e43c2528ca5d6253bee5626c578750eafd5587524536d307ea5d62559292aa91c648c8a57ece55e8312214c3aa6e727f834c6448ce5faa38ba541e648a8c812729492e959178ca551e28d47146aa8ca08aa344c5c8c92a123173ed0958a5d061c44be2e849da3b4f6af07176943908878ea974aaacef030b112394a72af0caa32529ca6e2e4a4ac83390648a8652971494a5229b7d834d2445dfb3914648c7320c8ba8d63295384ea0ca324425d06538914dac612bd))
(br 132
(k 8 13 0x2524652d4c8d3215832112e2451e51c55a33171723ed2d4656297418fb15a5c8af4b4fb489e424495ae52e8cc84ef0312e43c34d23b0a0c9b5184dabc9790f90a5d720879592514645e2690cb4909e55a8312e30d2334d5e7722622e31a5d469b488a4896ab5464b53121a8ba068925a3cab45246396cad2e831464ba9c0cb2311218ceb2d4b86d1cc2ba444492948a5da69b58af4698a3097d2536b18e84bbecd3958778792b48d1d16290a5c4b91e162754d90f3baac136b128e2e4a48bab642d3aa83aa8c8eac48eaac2c52f8eb4c0e63bcbe3afb43cca25c8f126699dc23da651ab4435214d9d43bc3cf2121499dc519a68f2562c63a56d2486a3a4788e9d537372e44994623d624388723a933aa9e32a9)
(k 8 13 0x4b4a921a12efb8192325a83106d38bbf440d220499de1ea15489ca84790f343d42a98687912e69ac448cd38b8fb81a444d92e54cc5fab9029c937dca5521565188f2855214b559e4ef2981869953171f7037e881a0c919a696bcc499034194e3bc3c45e5a699250f251bb61f3986b040975ccb4d37f89b136b9106ab09b8b94e1328ba0ca722e9b5888322e7725e8ba6d72d37e8771062acef0309b6987787aa5db211174d91522e25506fd0837ec852e0ed45d2f3cdfa814855e22e485da792754222e7922e539b43ce1a28c978b84ba0e06fd58855d1741c0c798f3476662054e8bc35823cc79a9c4e54225487a8a42c34cd170fb45e3a79bf47d9fa90bb55319))))
(br 87
(br 120
(br 139
(k 8 13 0xa2b25371334c69956f303b4a53bca519799921f32556a8c11453418812551e4acad1071930929424f9059c55f3610837c9360b3b0a82f956c9519468872521bd368cbcc29566c9092b2483b0d1c508a2accbd3cab546484426535525e948ad8c8d3192a384d14948f38ccd44be3255642fd1922a4c9485fe484b6d2df3253b974254ee1dd362ad132c28ca54b14184a962632ad1e2c5e60ef471194ebcc1e5f2ad136585493bb25472310647840a0e5e909191fa534a8799a6a709555a3c7697a8311e21d4a4652ab3309250f34d85d41a04bd0613050e3cacc95879a053628a818ca540c35d55e5a2b64b134683251eb3083ab8b3479e414a83ab91e20d4779a552113612252d8cf341cbcee15cab21c32863092489bd36244ef5d1f27e896accca3f43c94a7ed84969fb733bd1c0ee2c97a792450e0f2f931ab54739)
(br 83
(k 7 12 0x3f42b50e4f4ea5ebe4519265489327f1328df21628328c935e884c3c9ebe5192f487ca44397b3959c2c598ea2cc2ce8e95be50e2a4f94257aff2122c47b5489528df21466f1627b5ec8c4e53d20d6628c85a1e959aa5650451cd47ece4508951068740cf5f2f3)
(br 118
(k 8 12 0x10b28e85b4cff10b9ca44b3a7e43d21083a388f20e173f9e90f276918d38589579cfc42da7213baa4439564e49b0879ba8e83083438754995767278ab24c4650e839f832546918ad89a3c4bd0e830ff48e6e9b3187b08343a1664a8c56a1e28d93233bbe4479493288f20d5a15c48cae97a5d3620ca31fe63075a39ec1e4a9153213268eab1464e50664bccef0312a85818e42c97f84099c777990b52456be47fc64c115ac906f1a67a3baa50eb3)
(k 8 12 0x2563bca4958939e9e6b30ee9eaa4ff27a3ce2a2cc9b89890a96abc4c87cd47995a40967153ebe459859d479e95ab37984a9de46292b30875999254c85fe25e166ada3c4c2b4534395651de618e464ed67157c8ff12f799fe7781c944d92f3fd239592b12e9b2b5f221c3d90ead5486513b3fd0f2b051a1cf248ab485a6e9b5e846ca44a90f3b0792b8de43c2c325465950eff5985697a7c90b3fd668717a51e06275f2a327651e160de970bd379574791841d1d2b7fa548183cd252d5ecbcef09))))
(br 124
(br 100
(k 8 14 0x1251ee8c9354ed444291a2a50250ce445cf3b082a94a1a4a71727a7bb0d424f42cc8343a0632fd010659a948d9e95a71079a0c8f40b0ea210687494c327aa489ebcca59cc5d421068c98420d4a569371708d13d38a94bab3a0c5443838c56a20eeeda0c2412f41ccced0ee51a6ec30b35693640cef25ac820e6f5d5544693b25848439ee9d234fa27a7509726ca37f98c428faab0ba26e5e29a9ea1547175c861cdc4ec942b47d4391ab320d4b21)
(br 80
(k 8 12 0x529e48ba541153ca962e6321691a2e799bc7688ad643ca9496870de9b09d318ac8de7f9da7743a8c4e6167f90b3fc2054ef38c81dc81bcebac123294bf4958c679c549291353ce6467b1393ce7a8c8a50a63bc8e4a4e44a8eef31e6a58b8434fd9c9e6551237e8f34ed74de43ddaab0851ec539ea322427b9591521a7e95b394782961f3d2563f44ace5218b92d0621a5690b3915b2127e28f3d4a53991bf4eec3)
(k 8 14 0x5548122e61a1279176568a9aa91730d093cd443b4533ca5f4114184826cad31a2f150a7276a2f34088326c5d9e67760a340774f6a3233c8424ee9e9c521aa83090938a0c22e8323e7a30ceebb1ee4d8eef3a088ba135148484a425d8a979d057222f41053419552ed1f3d08d9c9e69b0a39192328cf3a09dd82ab03cc844795a9e8f33bd048215a9eaba52d04a0c24e215295d05215c8c348491926619e741408873cca0aac49cac7993976cf5830f01e65998653a1c87a5c61a462561a83a89855221d4d4f49d0de618832ce5e29de60f386a0d0f1514e5465654506fd40876a2e9b26e4ad2ab30c34ba9c52a0c504ed30ca7ac87720d4aa91023e897308979994e8bae64248cf32cc7d08343ccc26de65d8f355886a95071729d8319)))
(br 132
(br 100
(k 7 12 0x9745c569c4978296ba61a454628697cdc2aebab925f25909dc4b92b439ee21d2b227174781ec6395a5c95a1cf710e3dc8795a3c55a6efe49445d868720645d872f1418bbdc769557ea4b213baa48b91743895a1c438ad51a2717a088f24c8738856d555d13ba38b94b93b3fd2f43d9642b3)
(br 84
(k 7 11 0x11d7b92a3cd447ba5f4120695936b11061768ea3cca51c3aae53628e8328f031ee90b0d2310623af79189761d04eeab21a42d232acee505215682c50661c8e570f136478b34ad2e538418f69723cc22428ba6d2b5c830cf2950ff51e37213bb4c978974bc30e3a9521cc246d822b4fd3b50d9090f1d430a0d1b11e538870ff869da6141a5d6319)
(k 8 12 0x2f4234ee24d667107726d7a1bcff24d674121e12f0b2572f49859d05fe43c469264a8c2254bd4bb4c25b0334ca33b936aba3c848b84d8ef21818b91849b286619dd7a10e8326c1d4eec34a8a3147030ea0e32b14d4a951363b8954baf6461233bc3442d233baf61e1e4958770ef172432b61a549593642c952967912f213baf5a6912568c85ca5d3634c25a755ca6c30a3626c834bc652a24c5ca5ca710e53cac2e4da48a6d7ab112a439264ec8745e322067725e49a5487acd1a24651947819dd56c1)))
(br 118
(k 8 14 0x419e6778689b9de06ab0598a33bbce1a51c651de070f0fd2167eacc27a41a3c9b17241a444dac5fb1702e5613ba8d2226d63039cb243f5174344b81ec5c9d4c3519dd930348845dfaa91221ecc97e87b54c0d4243cb32461de1f0d136549663cc7b26eab3bc0d832911758a5a25e439630b54848e7ea90975c95225d4212b392a563177ec64878792450f283391fa87c65622ac2ae8f032073907781c3d8234d0f1fe87d04a29065655a8787721c7b9ed22a115a87c655226c3dd0642cff45d3650cc31fed31ee913baa4244ee28d370311a1bc9724c8754acd9321)
(k 8 12 0x1534127296c5ca712d8bac42e5ff2124a8b8f3878ff21d17252a0bcd4222e3ce82a924a8b9dd56c1087798f3998588b18a8952c55260bcd4e23a8510e90aa58628c284c12c67296bce2f19054a84c308328ea3508b16989eac4b9968c10a158582a30835c946b191c5e5245c28e2e4a51753a8461a2f2d14e8b89cc5d72d39090312f818875987790b0cae8da5492f1e6a9509622cc9b1868f14257d1e4dbcd02048cdcef2f12354cf6521dc52acc5308330cef2f1373b966a390c5d924bd2310e919fe304b1256a179a9c9087fc855212a970be4bd064bd234752a7715290a9d42c30b9294a36490310e37a5c548a548d2ac35085d9462a506a5608a958897a0c8f29c90a5e770ce2a5065d99225481a0ca779cf49e8ce47837accd3979454bca6cf5e6b940c5e32fd)))))
(br 83
(br 89
(br 120
(k 7 12 0xa3a170f2527faeca3894a424a67a3b6330f10ebb85843aedff6517a2ec83438bd10987a1e162c50f559cc4f5820ed58b05561094b88751ac49e9dac18589521cc10fb7683e9bc81295fab18bce4304aba493d7c88712ac12c6ca2c41da7ccf50a4ab0672f3)
(k 8 13 0x2e484ac49d27a090bb67286a64ca3e458c2682c109cb05da0a976a1c5492e932434709390c2e1224244c5cc863651e12850ed84aa49ea742152655b05f30f182147152a49d0939eb05f22c295d1d3b146ff84bec4e5fa08da592a8996339848c11822c6aafd077a4c2616172fd08d9092a58c2556d310a4e842a544b93a5dc844c64242c76c5c86bfe12a34c8aaad67ea5cbb090c350aa35c8ed262850d398a540ee614c5068705541a04379398b9fe6190e49c855242cf33fc8121c43aac4187ca1a8555a4d8211e799f654a42ed042a8dda55c4794a49ce63b0909312eab9d8977f8a925c4b9a616d0633a162e79bf56319))
(br 105
(k 8 10 0x4642c632fd12144cfd9c9e6f11e69090b1177e9e6b18c8a1146b9126559e6c13bc34285297e88bc8449ca50d608c112b9192b798c31826f8bbf63242ced2330d13211f3b4989161cac1bd46589821bd2317849230eb0b0b19c9365193955c5c2529cc5dfaf378a544d8a325909918991daa3232849e26f8584852b84cec484f10ef1976c2d2610b90bb44ac8bc652a45d4646e4309619193c423e3294c35e6a9)
(br 97
(k 8 12 0x11b2049508bbf52aa312a9d17a7b92b3f47ec6642b910d509ee1db0f90828de6a1484ed24246c9d50bf632a92425182ee82f710f32a8d215e88caed2a2f5721f6954888ca1cf717a8b917292753ba564ae1e0ed3f4eb218ca5c48e7e95bed5309242849ee425464ac48533091025da1ef74b83dd034108740c653a0618ca1c56a7af713d4ae1e2432b276329713d50546fb548a30909dd2b8d8f343dee8521e4191910f90cae3643deea921e22af38c9234552195a7542f9)
(k 8 12 0x1ef4186ae42ae1ac12422550d608873fcfb54c648b956918ab4a848cff5190f193ed520f7231f6a95ec243dc775c877608a30f78aa121a53a8d182ab918f728c51c2c20e8651a16872264c4c191aac152777b93a60bce1e44c4e90e60a8df621c10e819ea751508798902fd1fa40b0430556859fe8bc8632f907ec8479a1e7221e3210efd4f41a47743a7444e2e79837bcd0e817c84acf63fd1743b0479a052a45cf31234a9467b17350ce67f8a38b87779a1d52247494e428c8343aa57af1))))
(br 123
(k 8 12 0x2f4799dc7f86f8b90d79a6c5c9e64250d3baac425520ee7fc261a8f0ff1fb17908fd6492b45c8baa4919fe2e4ab8b9dc122fd4d848c8cff3baf612971f6106479213bc5d9221ec186864a1c7fa464ad92971927d84762e1ee56c947aa44d92ebd25e8b8bd919de120da8f15b799dc4e841c5d5645c389fb094bc8c1dde61e68723d3284c3c7f915798871fa770818aa3e2e84b25f2bb0a97e8bd848c908984a540a18bbf5924f4ad9093f10f1784aa421e649429d0c92b49a50aa50e0a6a9294b92852ef941921090c5d92fd1ff0d1215487fa4691505215e8a0bfe1a48ca0b262f090f32ee822ed2e28291aa4fd508a94849cbf44b9fb0964be4eec3)
(br 127
(br 89
(br 75
(k 8 12 0x2565dbf42b5325490d2ed732110656a3a1fa90aed721728ea0cad58c644c972144466a298a6495d065e0ea5694186a64b990893112872767310d4386f16d3623b193ece6750aa8681fcece6ad58c248a8bb7e9372e642455097dbe48c8bd21ce621d12087a49e4a48797ccf521212b15685ea7a45e4279225095dbc44b5da848fd3e509978fd3c4f99e8aea8aed0fd618428db311f498955da25b475053b84d949e8c37e91b7697642c9)
(k 8 12 0xbb3042a4a32c45d8ba0c163174187724b271631779bc422ea3968f13e4f21467745e12c90f1568f164b4c5d9820c299212b1212bb2824362e76a12a94188abe44bd762b55258c25f62a43b6320f2a32a4def3013613373ecf23ed52ad0ad3c884d14694492b51d5722552830839289da8e127daede23f496bc50906d214929e5e3490929e51b7888d21612f90ad92909b29253b4bb2122a7e9e24be12bb1498aa4245519486c64f6a28d92b1f76584aa59287))
(k 8 13 0xeea384c3408dbb4ef21548f10ee90c257a2e5190ef0986957152832424a98c484f14257a1dc8354841aa592a38ba5c3e4f219250a44b94a879ae4c91512970964be54611912b09484eea908b9e48aa42f950915232fd12b094857227af9257192552154a0c7e8699dc3bae6420ee9512aa912124286ae496a5486cdceea384a4481877909f215184c0c8aa429ebe54a4ad3d1fa505314bc7ec86127754b252ec30c99388130ca32562e090c5df245c434c30954a0c20c958488328df2c91f295a2e2f47d1e7174d884be4bd1131741bc45497a28e2e2f6121471525f097cbed0e1fb1921a8cc84c925a7d87b18c319f696a444b64297b252b091174260645c97c252a3ed095ebc4464fb8a9fa295e225f511928cbf4f12a91515449a94f24bc418e2a510f312553a20c9b1e23c692bd21a9584be52ebb))
(k 7 10 0x3c414b413ecf2264fb4ebe49190e90885ae5467c843a0d7a2ad2b0915d7c9f6484f176a1246c426374749857df3413ec4a521a3c24849095888dcf5e227b1b90bb5562327c9e290bb4596430985acc4a572206599532946521768a3254b31724a52b2b16721848b33ec4191e790f24ea1295119a0a6250a8c5495117a29543153c9150a647d453b3d27a5c9092e51b59c85f2c3)))))))
(br 125
(br 103
(br 120
(k 8 13 0x4e9524dd7b2f0a997c94489f21364bc953ba457a29228f493b92ea9212bd29e571b02c58e651f33da3843aa4b1246a74de571525e9c8a90a9438cf6725c7fb1c919fea795c6414c630ab3392303050ce54ed320d2a30cb72945494b2b08352ce65e232969d42251634cbd4da444eca614a9797a0d63172529aa5e465f214f292532b45c8ca7af95088b1cc55a0c7c952939d90909794e939584bb0ca725e29e36930791c49149ade7b295e8958254eeb79eca44ac645bc96070f)
(br 124
(k 8 12 0x2a54b4bc549730325e8aaf427681c96122b62a29cad454424f282a7495a5e2acd24552f4988722c935e92f81aa6a27123254a721e4a395b038a8549dc5492b8aa4c4e92f54c0ea28122646d1995a1e49446e4aad12f94c3c46d2f4661f455492b1174de5687925569741e67a43e270d8a87911544e7a86a1445ee681a1a2369326d5aa99ca842554e559094350a29cab9d89baac43ceea921e8da268c91b4fd3782a9c4de7287add264348ca3686caca28932de7b0f06926d1a44d179e8a72de1b395084e62eab25687ade06c1)
(br 132
(k 8 15 0x1eec725ea920a97c0c5389722ca7548995caf463897cac439ee4ae5f3b549614fc568546569754cbe067125e1ef1d3f6920b7a4c14f70b7969a58e21cf72930509fc1513136f7928415264dc96d65244d8ee9344d6f7109b15a4dadcd3610b7a484996f2516f1db0cbd7a0a92b44a6aaa4ade0a89d1c2b4ee1c52e5bcbe069109b1133da9c4ae0a93549391564ec1420e76f763854a274716f2f81b0496853ced521ccd320c449375685b41cb58e25cb70418e32b4bcbe06276a3a5634c97a0e6e25e8925f2ba4a5c5484bcaf373dd2225e1eda641cdc48d252e9b1498da9d7ab1)
(br 140
(k 7 10 0x25f2b43d0297086a5cc73c93aa112e43e2a12f17276c740dfab118e8184b8ee53c3c4394ead408a740d621db2b27a21ddb0f1431ed2fa893b1d12e3fd2f43ab542a9034c839da5f178e89ca848bc0e0a1065ccac9e9630f14387c761ac1)
(k 8 12 0xf718e2927981c747b896a76838b81dd561dd364989b2556e790a79e89b8989b2ddeea18ec3445ca931d0d508a3c342e53655c5c558b74db1e5a22eab31c2f8eeb781c147e853cad5217a86a5c851daa95091712e5bc0c8bbf48186725cb75ec15224dc4549592d7a0de9781d1c6395248c8c81adc17a974b4f221f2d1066384ba0e5a31d4339428a8c750f54c348b84b5ea064b469c5cc70f2bd12f034184b96f17136bd16f0348bf56225b1707745d2f8ec0c0eeb78198e40d2f117172264994f0f54bb454827952a1638ab31c3d9263b91697ade070503b916b781a2e4f5138791720a7728e82962c720aa741c358329)))))
(br 127
(br 120
(k 7 14 0x25e8729c5b96216e0d3495dcb45dc652b1712e4f5865d8bb53aa44b853a8d8625e875d92524a632329e95aa1193495bbe44f636455191624dd2751c5c64c6e9221c13d34c55254650943a8cb79d851a0cad2ee5ab3276918b7968b721e320835697653c66964544b85317d0e599072d58b1c48c2dd231b969234dc699f23cd845485b9e4bb7ccf4489764cd37498a92323735293151498acb612bd)
(k 8 14 0x2c4b90a12156e5998e5dbb65a2ecb31425db1e2a081a4aec34cb349a5c20cd65db1c5acbba8855435055167e2853a8da9d5221e5dc3583192362864a2849d927518c9354954121e46e4a4f633450d331e765ed45522ec619765b9e45da7634d4216e7912e5396ea15ecf44ed0a4997a2b42b4f2bd2766350a8e2a46c879770d21e5dc6582f914e1224bd456e29cb75d93b1768729cb714e5196e778683b8b72ece260d253b7c90d292bb28e499371dda69713f51892cfe0a5da9d524bc416561d44292f2b2ec2c52f1d97d242c458a1e8f2d10a54947519255392f4b9155bced660b748c140f6a92dcad82841c34ad58cec3060a20d632d638bb0a75dd8441aa42ecb341a244bae44bd761dc8eb4cbb4b8a4c158e24b612674912652577515ba44a490f698a392ba888d9d692b34b94e29c8363ac57b09))
(br 135
(br 91
(k 8 12 0x12581ce44889164ca4284b196c644e56628cb324a7708951ca606c10774f6520a35eca5254662e0ef2f0ca44895194275228923851cdca5a5f25122953bca412b3d94c6606f109394896a4a911232b5ec24518a3244599e42cd128b588b110a24cf2b98c850c7451c5c538953bced190a74a92d215034589329d6625426e91a5a8cef29608f70bd9b8932c65628cef2984c3411329788632ad8213a60a4c29c69154eea350844c550928494a7af15e84dd124f4eef1077a68779eb044ae8a9ec64a3897274a323c5606f9)
(k 8 11 0x17655987092062f6122a27928697a75097c88ba5f032523ca12bd78858973190de2f50e5586746c276a32f49be42c4bd12b465629397c24558a32c62e2c526f1599034ad0d143190a38193d27b415e9434dd3d13a9350be426e894ad7b091665089ba8d2f8184de527ccf57af161a5c608548ce51cd5e2305f224c2a5e21daa98c851cf5f2c35089493d8abe4a0963091097c91b186a394bc57a2127b99c285f2848ed8c83bc34f949a8e76a7))
(br 99
(k 8 13 0x849f31341440cf72310531a062b566b70f647513415563c486ac4609f3055bc9c284a61059cb04f13e56f1722a86a3a24483449150b191c255a12986b04f93c50a22e8723a86aacb75082de0af93c45bc260616f2745cf715653906a112b7e9057c9e20c641cde12bd16e4662e425059bc0cdf5f0bb05f5895a2f5363c4f72128cac505539ee462c4f71665d95a7f1514a5e27c848ac441922a92fa1c2ccce2eca68c9be2e435053c5092128282c5530d153050ef09226f1a3a0c86a323065a1eec13c4ee2c486b04f14292344c86d643f54e6929543390bd84844af5f22f5e2bb058cb61278ab5573f)
(br 123
(k 6 10 0x105176558489fd6f0d1498b95227617c559fcb714677a4c5dfa1dc2dd2254a860ac903fc8d1d25e774ed524ee1a24648e7e6f0875d849552489dd864ac4ae4a915bcbd7b09)
(br 91
(br 151
(k 8 13 0x41519127090b984a762c4c911d58c2484b0692b325a6094214258cb491305da0b33bb0448835a8e76c918651a85fa2929da8cad13b51b24619fc3baede3171fa09baaa460a1225cc1582244a38da2269b226a3aeb045d891112c112b2b8ebf4275922456222c771366d1362f8de9560c16520ee24ac94d93c1029b8999444e522764a26cad2531796a45e22452b116ad27256837b0656b320a4a505378c1105368fa37a44c69b0e2495e209594a0a6f6084aca451ec2a4851a8c15227784c0c0a149b06561e29d6483bbc48bb05095d895aa29d17692bc482882a4a9b5da56c1060db52b9495111ac182c2606f91fa2edf2282bb256b915a2353617681a6cde918491352446d225dca456c25e2bd)
(k 7 13 0xf943460acc95a842edf278af4274bb1e24889125582a32fc0c13982b24f181845ac45088b489764ec509235f9cb061a43464d25037c9fc274c6599461194aa8d421455dbe4f15e84d9172912260ce44daee0609121ac19c92578cec60851a84b124448bc4598a151b06722ec454fd3c5464553ac92451349122589f2555371232578c0c328951e264acd125083c4912fce4244bf2981d7cff17))
(k 6 9 0x1e27ca32a328420a677c9e2bd182305f24e5e23c4ee9d9427f04158278accc3338d320ac38d850c64f9232304ee508f95e9bc5e8910ef3950b0d473f)))))))
(br 137
(br 103
(br 124
(k 8 14 0x1396989d156a94989d1524ec14d35ecc415aaf8c857a0c5e95ea78788c93681136bd69c844e5562ac95a72a76990f27279a5629e7b0507b4acfa53c655e4ac41c3c95a1f1981b042355e10d2b55e69ccd173b4f20a795abc53c3c9591729e72d34292b2b449e3215e47cada72525690c5c8c91595a9d3a26c6392b939ee574d3a3c94559474bd3626d4751c5c95bb49ca6e8c9a6a709353c3c2f6728c94ef308f8b9daad5491923224cb795c944793651d07172649ea322753d4e6e6a725687bb582a1)
(k 8 17 0xfd1fa85045e0a9b5ea44509fa45e0a284d353aa45788b94e76a85522f4ed4892d081d1cde5b857aa54f0558ca4574a779a520a779a848bcb49294f0f34e727e8a94b42a4c753ca427ea9a8f0d2a503136c7928d328c8f0a68314257a6e2e2e6a153ce60a2a487c0ddac10998ea0629c9b0b9578995eb4dfa40c26d5669812b18eb3374dbdd42a976c84414fd4e55e41457bf52a304fd6390514e8b91729dfa76abc8e95a9289d2733f53840ce62e76a85520c193c1447865519071781c648c841b045ba460a244589231508f588a52ad8216e9b48ce43060a9308d60826eba0c69b9ca9305272d348abc97a8f03638af24cab09795a76a455ed343d5205ba453615a9151cc42bc56a8ca741c3c28c9b588c721c4488756a0c8b98e3796e9b48c142b522122ad51854ab454c844bd233aac48ba6e45e964168e914db4d7b09))
(br 87
(br 123
(k 7 11 0x8baad0f09b55a162e53d1729b12d8b92b1233d91a85fa1e426d5626cad50aa5db211823ce1e23c182c7a39e69b55c2440a4260879d04609e69b5593d2472b87848cc70f246f3091a97179c9e69b22e79cac8a8919ed52ad50be423c837e84ac5319672fd272a0c24769151728510aed9ec85165049ec5c08548cf642ed25656c25524247ed05212b4a089d1728515242a2d7390cf5f2c9)
(br 139
(br 156
(k 8 13 0x1052dafd43429aaea84c97e8a1102609428d7c85756b9b9be0a9b20a78846a6d6ead2ae4255a2aeaac16322bb050c629cdefd11e5bc35721830911960c14b3aaaf946ccc34cc91925192d1a75d5cac455b0612042a3536a17c84b4bd4da8c55eda8d78ca4509e23c50520d8220c8f5586f2ac555fa235f2c911a558b1244df050dea5896db51a1bea6f14d8c9284a4a8a97bc55a1e35506f22c8f3294f531828488178d5e330b0409233182eaa55622d6ec1829210d340ae455e32b114a2af331aca78ca84ab85cd03571fb25fa1932126e42a06296e6ab94ea124682b05f33d)
(k 8 14 0x24aa0a52f91a627af93f5932108b2449b23d92515412af5569c24908ed928649e69b4ae52f107ec74671e2ad2ecf3408798ad43a9dda22c8f0fd424d6876486b08b215925f176a737c648ca42828a113d4ad42153418cd148292b3ce32c10d33267a34e4b217c97127a64d042a4b9559a65d44dd5454cf593212aa514a2a82a9ada661429090255d2f23d52c93ce7b197e8aa9e69b4142c6aad328a152fda0b24a0841cceaa1ac54ab68a2b66b1984921136a2ca44a4ed4d9212b7415255b25095d6d2925f0baac65e25d145157a2b048c8b6d155d92bc5217c8c94a5478492d147410a3aac85190852de433d7e87ebe44a562a0c247688d94bc5e72325a176959e6c112ba0bf5f21a74917679cb42ade626cadabd06130d))
(br 135
(k 7 13 0xb3097bb526f9023256be682848a940c8cbc5db2f49cdc3c4458f359d04484b378c9479956ed9e88b1f2495e284a4d5b472a68c8c90ed5497af123256c2459c569158cd5e822b6122b51976be65e1f27895ab3a39191416498278acc94a130d084a6aad46682f979a1c252ed8192907994c261a18c8b3b5097cadc4260a2a4c17c92927af97887c8b13c57aa3918a3be4609e28cacde6a7)
(k 8 12 0x109058ca41e4589bd3709829921da9b78c0c8484895a8b425e2bd139338c124637bc5761093cbc55a15f35d04f164be42b442653535b86746cf10f135936b71094daae8e1066f2de464247ca122dde29b23b191f284884a1de2ad85885c1454c8485c649ca322a55af92568c885c1522136ab235822ac9ca4b05464c210e37c1441aad530912579853c8c3cd5b25a382b65b0985bc67e20ac11422855af90358c149cacad828b169c24829e65893360915414fda08b184c643588b4246f2347e91a8349a3213984cdcb72130b4d88f141424d73734c8356bc65ec7))))
(br 99
(br 151
(k 8 12 0xb79ca6d8305041af46086f58a4c5492260a6c918bd41ab60a15a4daf5a7091a617b0534c41a853612554a2aa156be42c45dbe50a2343f515589bc2a58258a0d2630454c54f90831beb620e2efd50c642568cc242f72b50895a4d2d52a2e6e284a569895a32932a48ca850624c8d3f424d067997719037a86b65d85494b2511b0949cad1e2baa128eb7acabd34c244875e942831a681a3d5a48cd31273725656893418a9295a68715a91c2d36f1)
(br 159
(k 8 13 0x10b1560a18bce450d05e6c1152282a160bf45490b24c95936a19cc14508a1609fb1906f559a68c84dc1519498a9098aacbe8910a5d8bb20d529b2b57a48c499074710624649a3c4396e5597ee622ea92153739112f313a45c7f0c68f54ab542f91562aea6216c14686f245763cd19182589222451a5d92554c1526162ab15256937051e64154e6f5ec243796e8285d95b5b8ba462cca71125697e8e0df4108996a4b170a0a4b732fd1de62b533040cb49caf55a8b16e4594e9b0f396a326f1262ee32116a156a3e16f1)
(k 7 13 0x1095ec8c48d053c5095592747078af42b5f22b5e2a129c5c4158215aa17c937848a4c9d3778bcc5b8d324c60a84609a67547491142ad858f9284f14b509798699225d95b0b48c8c8a17c88b4b5e2f39382b491bcdf2a17b8306071913981c1414b1934829e334d3f45bcb50a1766f18e06f11f2788632dd36464ad418f915af11e68e8f1569fb19b7a862e8f)))
(br 91
(br 135
(k 7 9 0x41449c2484c34508ed42526f904eca5e2252f1458c13e494bc5db03192589e28c9034484997b4142492a12f14e8849da932132d09376c0d82b321a2adf209146c24f92427cbc5262528ca5451be5420438fe9d50be5091f284bc57aa7)
(br 151
(k 7 12 0x10532527091fa8485dc6464a729b788205fa55e12c91464dbc50a205431708564acc274a0a8d921929d0f164a8eae414f120ac949864a8d42f90589832908b60be4468df098285f0ed2f85dd4cde9b64844a8cad1225d95a8f1929b840aecde9b78c0c3e448ae60a508bb06f489769b1594e50948ab5e2bd)
(k 8 13 0x60c343250a50be437c0c869f2f7040bf592574bb849e212ac93c4ab0de9195757428955087f2ee07171037890d1e23c4c92fc0dda2850d2f49ea528cc0e0a284c12b41bd3a3c982bb16647b25f21925dc24648955dbc43055611efd11f096484db25e2850fd3c52a15a9d305f2a10bb7c92b2b4bb2461278af4a389b6489b4897622cbb4793d2b478a24ff038b8f92ac474ad909f2a122e28c5f10aa17cb25ef5f216434b30a74aa85032f60a0bb37c94649768f2565d95aa77c8954350317628c8f64be5da17af9182ab21a769f2a10ed2fb25ee4e51909b7eb246099211a9b48c2426d2264976f12322127cb0556245e21568f2cc84a6d92850c18285db05f2848afcce324cd4778c0c849f226de2bd13a1929d24536464bd06f21592f951a862f3f)))
(k 7 11 0x13f2ec2ccf960aac9cbc44e6d62c4f151b4c162838c9561f26f6991978d5c3fa84246f90fef14e87f848f120a50a8e7ebd01031959be5e63e55655cf30f93c67a8cb05265087c9e284c8cab1e284bcd7b0f08f5588ba3d92256f98790912ac99682acde87c2455a1ef95e82fc5c9b2ac8b8f91f22b612bd45d46559fc2af0d6090f84840cfd2b43df245c87aad42a71521d4c97c90d192f985a3da6f7)))))
(br 134
(br 149
(br 103
(br 96
(k 7 12 0x918b99ba6c4994f0f023cde93548955781bd73390f337aa53615754a4d4f051032469b9daf345890a0b2526eed4991e4848bce49baba76bcd3645d3743d231162a55d49c149cbcd4ea11524795726e7bbcd3613f82aa43cd0ea12142a60a21d422c50b571623cd0f3b53b4c5090930882ca55e4a5213e458c250a424ed27a82cdc53c3c9dbdc47905abc5e7231e0683)
(k 8 12 0x1630f053be54258b4c7ba332d12946562464d310a3ca85f31505763aaf2949b29d6224a4d8f74194eaf14e3fc7f9ec7bd0d06975cc84172d37b846d2e9990814e8b8c8479a4af63a0c123aba0e5a15741abd038ca5c53936d358c2484a42564b11ff218c83c94d034c52121298a429329e1e4c45c8814995b5ea072182884cc49e92a7bd449da3721109ab931116b179a6c4167e204f39d88725505232b1aba9c56a3da6117829ef311a687a6e8abe48292b1913f4dd864164a769253b5361263dcfd2953c8542a9))
(br 135
(k 8 12 0x5ca1261a5c30d2e3fd0e8b884bfdeeaf07ca12a52a484972975d9091575dc8c426a28dc5c425eeff5784252260a2c295822949584aec50a4d6e7705490960a1c2aea93050e93578849291e5729321224d72bb4b85ca4c49b056eb31863fcd31feb32deb60b184abc57aa4579095bb052615298be4499863c86f82ae43790e5bb0421cc32dc934ac25760f94246341c5c84bfc425da8b9febb34c424c639addee8f10a3dd52849233fd15a196e12a7b963512362856f211fe5b8ff49b047f986438b15e92709b285989ea95a71716282c8eae07fa6aa9418835d8a93048d59854d5c4e58254a128f69a1c42505ab882aa436b051e93049a461250ade76a7)
(br 127
(k 7 11 0x304177514ac2453c84545f2848bb0aa5e95ea790890ae412a8fa5943a386320cbb12ab77bc265a9712e549820b92a55e7b0c329d72b7908fd7ca842cca7126bb608910a760a6420d5e53aa44ed2e1ed4e0c69125c795bae643051417e85cd064212f3b296af848b1485da16e53a5c2a6125c8a953abc6394ef312e28440cc2b12a58e424c324c90962a757a0c29cb99094d20c974aaeea319)
(k 8 14 0x1a757091304a72ce2eb70f3598f316282d5d4ec709b1828d182a105ca44c1829426f5b8b70bb3b94f2314254966f363cfc7c8c1829194eca11099d909968c150ade2e0f7231514b56284bcc9dc9c9d8b146509919e73f12d58942266c182c5d8e31c82adc425e6d37ba3c5ba460b1539522a613231395058284bce7e3e43065b09266a8c644b4a7509821e5720d33c88f50c54c17c951504b912e69a44c184d2c6087ea2a9ca85f33d0a134cf3948d3848d320c5cbce32b11339cc162e284798b95b879b05f290c15eeaf))))
(br 155
(br 77
(k 8 13 0xa33cc568b12854660850b0446c2522b71e6f7123af92345d1d22e85ce67e2dca10a950ab45ba451ec710948890aad056094251c285f30b7b85898c2666382c6c318a12129137a8c8ea72082ae6726399a462129151ade2eaf22a2664225c48b4e1212e751093c8a17eabe8e30469c844cd213dda7098e860c146090a54b4de6ff08daa4a19083f87b54aacd30ed9c9e49ca846994285608f907ec8d532114658c24236a99088dac6131d1329090534d0242d17414d358885aa49945d43393a851a64b906d1e572811164c9da264ed42a8422e8a92e8b3c8dab123a3dd0a42e72c141858c2434e4250aa55a0a769bf434d63091428512d69a0a4b4a19c899424a742b04304de29c7ba2da62bb0524af710e7ba2ced50aa5e6cf)
(br 89
(k 8 12 0x4249ea3212eb15b8a91dc58a258e2e4a95792142490a131d7f9d4046b055ea327a8ca3e2e09951c85197fa0c7f8a596319119549191dd830563bcc7ca12608c1828933fcb79083cc2453b0429d522a499152a760c14a396e7fc84ee12f093045498305448a92823c9523fe42b914154a2af916e798af8b9da3e4f32e54ec19e8b7182af1823b5093069658a42931725498242479b06960da932128558a42a78cc3c8a8ff909f243c82abc7f95f191ff2154887d2c7fc8463a1e7fac612ad)
(br 65
(br 140
(k 7 10 0x11730c54982f353c3c25d521269769bfc4398642490bb4c313f54909484fd3ba9dfe272a38babc476468b84252d58a3de6c72127e8af204b1286721ff213f490963094b88128484ac62a2bd052168bce582cf)
(k 8 14 0x54b0c484f7548ed45c7ba2f0958982af17a7c84bc256221582cf0f78486921582122c15792345d523cd62c70f73fd4612e54bfd862a58e2847bb059e3fc42cf7378c176a13430a930e0a7b0a114ac18b9fe7ba8d5e14682ca445e72285faf914645e0a4e5eec10ff519ef092467b99e2accf879ff21c29dc7f92e3fc54942f76187baacb16392908558ce458bf425d63091467b93982b059e8916b7f8ff10f5391757845bf59f295888b98679c3c7eb3c5adff215c88ba9c878fd4e62eaf121428ed29e72cf6088baa48bbf42bd4a2e4a550c548b9175795d4e51767b05f33d099678c70d3b5bfd523dc50b1c544e21866915542af0d257943157c8c718e6187b57aa44c8c31864990eaf549c443c5ebfda60c6ff45d5e21d8e9107f23ccf63ac612ad))
(br 83
(k 8 13 0x9330ca3182ab11d43c67bcd5221cf728cf348b4c8d12224ca330cf3549830509cc16521e6878699caa4fd7c90534c4a61e48a8c1560a7bbcd8246cf748cff1470f90a849c8fd94857c14d30912d68dc754269c85521223f542a3484488d3909ad724e424d429105ba85470f21e24d22d30ee9493967bcd82272a93f46097252c3c285fa60bcdf33d0a982a16142a38b82be0aa92d2c1163098e857952c323647b4c2862a608a8a2b437f95b84a8e1e2c450bf421ed39ca128506d4981ad9e8b508d342b040d6cf69861a54ada8c33cff98ab28711e7f99e6b50aa5e7192427c8972c423da6918489308f4092149b4d52ad)
(k 8 12 0x579a6b91f2819ee34caf31e168ba84578c651a06b1162549823dcc1232b184c7494a123b50922d6e414a16390961885bdc1de12ff69a4445c84bfd46206ed55854a1260962ed49882d0d0321260a4d6e2123b5eeab1da3de12ff6982be2af9425870f0b92a47c9723e50954bdda61a650aa59e464a0aa293284424ed8cb4c50ac58ef30b18a8c733c76b4d5218e57aa5f22a4518f33fdee610f728d2e3dda6912c612ad)))))
(br 89
(k 8 12 0x414f320a69a330b06f15260a4e0a183055bc9c215624265a10a3ce5a6f1fa84a5a8f12d4088d23a8160abe32276a917696b060b170ab8b147a0e7e484bb106f39d8bb93927212ad699270b99dc849db060aff2625062a4b5150b77fc8572172972528ca9d623cc544d398a3c49a5c798aba373d46526a714179a7a90abd5224222f1998a1c3b50e21e2eaf24e428690de3bae47ab70f35490a3e5312e67a3ce32a76088f1dc909827fa1ca5a4224d62971578ca9e130f21646460c164e42425d5a79853ac50719098c9d5260c15fe2127f9dc3e4496628cb05097fa1c5c9f27f8f925affa098651cff84a5c414ed5c9f22e4b1848448ed42aac84a5582b720a4ee421fea93e47ca6290ae67a1622a5da21e133b1e6af8ca9e1f43)
(br 161
(k 8 13 0x2330b48c575258291941616183253b646cf0b98584e67eb72bc22e4292b3e0af71827c92384884c74f38cbfc4660691858c8d8e22cc32ec82a44414ab8e976c116e91b1c7ca0a2a4c18e8a956b3e4e1e7234143b55e2bc9761c65fe1f22ed2760c15ee3cc870ed8c8973dc8ca1e12af1f284b0c9c845cc5728c885305f23de12b787a3c2131d0bb2b5f32718290b3c84bfe463dc1ee775cc843e45dc85ee46d274c52915b21679fea9079906cf508f73fd5ec182923272cf27e2859f2723a2bcc779bfe324ec79a8443a42a90f798a42b9182f913b9090f0918254898a42775c85ca62a9305f33d0a97c8909dcaf162bd84ab47987328c8b146909de763fcf3579150f33b8dec114159586a950c661ea7)
(k 8 12 0x638ee8dbdc6090910ac17b963170b133e161871d3cc9fc2dee18233e431d2b64ed31ee24e775c87fa443dcff3bae6422368b8bb2b64ef924f290d31bcc37b9472b59e7fc855233cff49c419e6a10d393a2e7fced83050a33dc60c167228c60c165234c4996ea3908c114633da649aa44a5215ea7614679cc451ca5213bae4304d393837aa662f99e8a93e492a4251c46cee622c521a0c255b0f15a4e616152ad182bb4748eb3e4e47457a0cf30af5d9e6c10af79bf42bd0e3cd63098b9092b4bb276830839dbcdfe14210a771b48160898a84d354a1c90a1234c93548931e6d360a546991779ac49887745de63b49384a8e1f19)))))
(br 83
(br 127
(k 8 13 0x46c63967271523cd83370b14b98228aa5bf5532b0f354890aa44155281152b1418992a482a04b14b89d21c9512a51b04a289528e121fa76bccd2a912b3cddab178d2428c63c8d325c851accc7176b913a8108563ac48286111e734394642562a941882946992425d966b912b49aa4b14bcec454bb20c979092b2b4f34f441a1c3393d79a55e210a36c840da8d90acc908837ea05724acbb3cc569054ac95c84ea971e691a0c4ad212873d4388f3cd2af1548811faf160895106c712679847c8d06a958abc20d3a27420c7387861bf4ed95c8487a8df228c931cd1d3cc57873608358f639b0d3b2b4a8931cc8327a76a8c1fb059fc7420d3a8e9da7ecac52dfa8bbcd521fa8ea4c534e6f30aa588f382a0d8ea1)
(br 135
(k 8 11 0x79ac45790a50c8458a4279aa413260acc499daa9518c14a8af2b459552ed9084a89354c7442885598974a8af25cda236d320d52ed58c24534a6aa4a6acb21858b11daa91632b948f3152c30c33cc54b3e6e95a4c43946a1986254812a59e50de6af9a859ac4a32849cabe2ef126a544a93069a3c5da126a93c440b04508af285e24c44ee63570de9ad0d5214a8160a1e7a5151513142926a93c40de7d49b04a6898ade7a76a85462a43ea4ec10a59ea9a4f4edb2a844ded68dabc4991b4093d4544092745294b24de6a2ac8715ba6a4ced42cee42f9)
(br 139
(k 8 12 0xb92a481304f11526089578b3c7c9fa2a60a1630910e58aa51e0a958c2476be4fd67cec7ca12474146831f2bb37d6e7e3c4788831073b58bf4609523b563091e260be51e85051bc5217c89cc74c12562063a9d8289ca0c41883adcfc25c8161a3dfaa10975d8c395884d2de61674f68a90be490c1434d5260883589e709121508812c52e30cf354bf4ba2a32b918549e26096309041a3d521bc8160c142e420d533d40848573334f5421466f58bf672af)
(k 8 11 0x2be12485fa11e8382c8c474ad23ab10939cc155f0b0f12851e3f5623f484a725492650a3e0af312115ab1106fd416463b476a548e95ab106f84c16173f0a982a722a4fd91857942a9152f915309272f18592308124d2354c16563f484a370542c42505549f2ad0fd4150b54c742c5218492130454c260b2b024d8250bc5f22127eac4509830563849bc44d612d328552f39bb3c9592b478ab2867e31d9e2dc1b5620f340b3d5219ed32566f60a4c274cf9091d1e69d54849a471d19ef363a860a0854788537aec82cac2851ef3030d3a30527059587e9527886f60a4ca179b3df327))))
(br 89
(br 127
(br 155
(k 7 12 0x15710b2f3cca32dc9728630e5e51abc1e656a3d524e8c113d78a7447aa4ee4b8c930464b4c4eadc2a4f19ea3c64a5d0a1fa3262a23d5278cf43b5fa84a2b2f1251db6597c855f5b076a4b5b132b8d5d4d87a3a425930b15e2c456bc67a163425063caa45c88154982af09990895ac683475021e56297979254bc415827516283152ad478f13047688984a5d6e212545daa9305e693)
(br 173
(k 8 12 0x5f2dc871093b5175493a22e79274f1425768f03ca658e608834e89923d524b88334c9d304648ed6984ca1d06a93c478a5e92770de5b89b21e69a6476a1269a550e22e76aa4619da84cbc8b864a1e12950ed54ac51e2c490bb4f116290c252e8510f5492593879106a93050e3c492b056e3b5251bc4ede697a0d8e2e4c31213f65e8dbb45cc252e93102609e2324b91517691ba0a2ea90f392bc67a424b90c910ea93e6a2610358972ebb5528a9fa813065e4ec3bc6c929dab28b9a6cbe42af)
(k 8 14 0x1626097c238b65d92779bc45190a23d5257b245791e4388764b4c5da3a7991a2bc47aa5923cc6391ebb08f54b24b624caf12687878af23c2a5928769c94494c317717478f36396e10942b24d343a542ed0f34c5d90ac94796eb9087858af152579dcc797877034985150d2f15186924d52212695d9152a4f108e6157a1c1631579b1e768318e5b83252a852bd0e21f252e4833b87996c6f32497206832b86396e5b1bc2c58e8325cd625c5b90e5ca4b0f1094b8a93c5092bd0e8385d0c84a2e1dd062ecf1928bb2a4b72bc975c84abc447aec638eea925ddb2b)))
(br 87
(k 7 11 0x1db0b1263c50585cdc798ed1070954905425832f115979e2849da798848f376a1d7630ced0ed4265f210fa84b0443a7679bc5262b721212c112a3b6b621d093b66ef185c3c20b51548f93b6422a49599254972817e8a2a0a8d6089a93532d6d374ade23c5093f4a09093f5a7371fb2b1fb3d05cbf5023f5e2ed2a669c2e7317)
(k 8 14 0xb98baec848f119255e6b092b6abbb50b0b18703078a123c8ed425635746c454ed7c8b184cbe6e3b572931fa325f240c9382817cb97ea1503105ad8f14de173f2b61e29d23ac185a3e2e3e5091924e982770b906b4bb25fa325f24ad1d32612850f94245f19295ae52e2358293978f940d5b0ed5353d78a063c4c17cc2c769f29792d90a4c60c9481ab62ae8540e16305269510a608abcb61276ae61eb70f9415038b8933cc7995b0b20a4164b2710342d6282c5d1e45d09127050ab9be122c45d8b12551ef11a6a976c2e7e3e45488358c242b641ac5fa20df28511a3f509419dc3ce1211a8120ac1929054a87eb050941a4e5ec7)))
(br 149
(br 103
(k 8 12 0x27481b0469a2e61aa49091d45d830515e2be4a11aaf2a586f115a274a578823526a52bd820f29325c4b926ad475524b573090ad2e52e1e27f8f12cb2187a4c78a1243e429754bb47895230d258189d2a4c17c8ad3c4b930463a3a56aa445952b1849314550914281b060a8f097242a9769253b5177c8485532545e0a162f11e2c7121919a6798c71e33755d262b55ea984a6c7890940d821f29d0a17ca5c50b1d5a1093ba2ec110976a5d7245c25d161a58f095892123a99a2ec10a1a289740e428a982f9162234a560c2461a1255d2f8bbc55e83)
(br 87
(k 7 10 0x42449c153f20a30dfa31e132f04a8812ed06c37ca130f0f91870325c84986a912f92bc5262a4955d94548441bf4908f378c9431d2631de7091522a52ac3adbfc20cb9255763e4fd9487e8a98488f4bde2c3106f3ad882bf66717)
(k 8 13 0x45c4991ec3020d52934b876a4c34926830832e5f24084d2148ba6d2a972062b50245c495265950687548c11da3b64e8baa52a8f5dbfc7ca0a24e5e082b05772545d093b5fe0de812a290a0a7ea12c9284ad92542526c10f9978f92561ebb3b82c516fd425033e430dfa84a543c992bb20621295648514c6f922e9984b325869550a748ba127ca0a87917274955db051eb726e12705087788fd4249ca1305548ed42562f30fd799334960b27058a0dfa1faa182c5d1e425059f83ccb7ada84930ed41850a0d621dc4aa854a5b97615258bb526fd1062ecee30441aa4b149c265e24a4c96e12f09264ed54a4c3c57621293ad8968a949bc5da9b0f12855a3cc4ea3b5108149bb5521da9358a0dfec7)))
(br 155
(br 65
(k 8 14 0x484f945d2e1175289354a5d86ff156618f11da61be503499038584fd264d6b691aa4929213f452bc5da4fc7718d86f920a84c0dfe162c928c416a2414ed90982505452e4b130612515e27e97499840bf43c5030b69ce62eaf21e09cabe5e51b4e2e485151565689d305424bd5e51c3c609e2f37cb3c9999e2bccf69921242fd0f70520b3323acf918ab0af416672345e06414509e225487415521530958a3c54962424b149cbc58b3de6c7)
(br 77
(k 7 13 0xf324c3ea1276a3a1daf92a59210254994d319c2a5624ccd340c7440ab42b7213b837a84b1458ed27447bf5020c68f4bd52c98babc829fe192fd424474c97e994ff8b8f11154e8fd45476c850ac97c8ad32606b722e82876a4e1622efd425058e9151e3090a191c144095224715509e30b2424260b0356b1c3f4ed548af8b8d3182c71fa82a12a98e8c722af924240942a9568abc2454be5e6cf)
(k 8 12 0x56a7eff1093b48b568d324e1eaf15a79b3c414c6678325fa8298d5e2a50520a633cd563fc9523a7fb3d464249a9fef161c5c548a18a8b722eaf788c30a11853ab71174ea8a45dfa48cc322e2aaf648af0ed57a4ca325e9e9dad31e249b0e1e34de6f901e5e24eab5fe0f17fab47fc3d5e0c3a59630f21282962ad5bc0c2bc636990b498fd42431a4649c163a247051f2425238298d0334d5a2844387b3cbc4a09053d9333b50969aa41ede250ac5e6c7)))
(k 7 11 0xed425053e4919098584b95b0b97b1c2a60a3e4f18591d3ce5ecf12e3e59e24b035b8830ed54942424ed78ab58eff079a1735135849daff5799e1e2ad3252715a79b3c3c55a2744eb0d92ff0a16189d304855bc3df21059997687adc5b892c74ad3ce4ecf1095b99eff81856c2c40cf979c9c84891bc5763e485a1250d25e64252341cbd8e8f))))))))))
(br 125
(br 92
(br 103
(br 140
(k 8 12 0x50a2238a7c9ca132b0934459a4465af91f20eda6cb656ff1a64993e1524ad9e568182a52641b35f31f09ac46965352d9789ac4496cbecf0f20a33458888a0d9b3f43d163053e2224fd16cd7c91f09abb52610d3ac460a2b59b3f19b0f54a9c334a9958969f2ad14b6094b5499b2b7f8d324c8b40e1eb727e1fa8fa58b152c92b36a252ccd19ab10b140cb4204c1a58d39796266c7c52d396089c98d6a66a869a21aa140c9fb349d89f9fbf44450389a0a22d1f66d147e8a91764fbf65e2ed62116692850366d44e317)
(br 124
(br 102
(k 7 11 0x2071346c33a36b0aa31f434a491f22e8fcaea223f2bb0c542dc892b48ba6c26e3771489734ac48a6c40ab6a221a8ba6d832d0d317b3f89856cde3627e894ae1e46e3e1a624536bd8bcc49595a545454fd36454ca2b422d4e2b52ea912b53b4d6a16ead22e4cc83a3a6e5b11)
(k 8 14 0x698d3a289b2b65b1104d54c5b92f2b498b725c9b4ada70909754897224ad38c0c4992d698a8a36445a6a916e23481cd52f09136c13897446d2245ca71265b94f1b5488da9c51e6a675a8bb2449b12681a233514ea90a3d75495554d23522b784844a9c48a6da624a650912ee52514a92edda9b60c4c4d96e698d322e9b2dc42cdd22545524945bcb434cce22287a4d0d5bcac92a22868931a641a165a9b60a54609a6495295489595ab7978d322a24cd38da5c699454565634d4399854a4cd38da9c4b5124d9154b55a458609524ba4cd39589322e06b7a38a930448d244251548af4569362b56f2d9b9494b42dcd3a4c562f05))
(br 136
(br 56
(k 8 12 0x499170f093549169116a47d527e8b19aa7c818935484bc0cbd418b12f4ed20a7bbf53e45cbb29d842a53e2ad6a76822d6e5393ea95e8b586881a1a9714f5514e25ca7a389729eaa9120629cf75492e9f2edfa8909fa9c92bdd522dc4953e28522f75e8a1bdd3f1fa66d1e1a27f1348cd312f7ea0e2e9b08ba6d9a5a8672dc9781909041cbe6ab54f97a13e49bdc49adc9aa2e24c769ee7ea725e9a90d99a5d52ad13e828974155216e2b52f2f2d6a204bd1e6b2f28f05848ed414b18a8a3cd45888122ca976d74ac94745e931524686886a5ca75ad459b2b)
(br 45
(k 7 10 0x9dbdd474fc4bcac4d93f16f4795a2c45822e8efd4b8ad5bc0c8690d1b4ad9a8f74d93526c4ba1a81a25fa9f13629c9b6684dbdcb7488b70a8cbcc69b09b13e4da268efd4baf41ee7e257470e63d8eb3f8288b6683f68f0525645b352e194ad20a24c8f3c84991e7966cad6ea9)
(br 177
(k 8 13 0xa706b14e2e81a5c618d63da7c91a0669a2c8191612f032f5061067f10348bf4a94f85d9531729d844d4b717621506fd116d38b85acd45dbf44bb4e1a27ca71a6975e89a88f7ec5ca1a5cb78191f23c9522f050d634d1ef754a244192e12f0327cfe5b84cd1f4baf5a62dc9f0d69729c298c64fda68f54ab445d1f0a7674b8194f631903358a6975489723da61164b98c2928b69c5d0f5bcac1ed9a15218d7a978f84b9a641af420d2f0da386324abd435ee27ea498c334ea5694cd320e2e9b)
(k 8 12 0x23c9710321a935b86692f472a2a5c5d36810fd91866d1da62de064e48bcac5b9374786a2c3dd3619436a25fa9f122669a64ce923347e99b5d13e6988b24d6e4dcb68e2847ea5c4bd2e7909f26cb725e5e7ba44cda8af45699a2b4cd4b9171942f52e29d225d89712e794fa25fa435030f24ba4c29cca8b5b8974344ee2e95a2c498ad4ad2ebd6987699a4bcac6690a5552295af47b8999679caa279a3c34247392471ba38c134e97174d846d364fd4b47c5c4f89b27ea4aa4d347bdc4150632866a0d3630c73549a6a729666ace1943990631a25fa1945313e890f6ad548cd18ca185694e8f234d8ad2a2aacada6971173186521aa110d959e4f64ad3340d164cd3928f2b69adf1e45))))
(br 132
(k 7 11 0xf708dd7d27050a8a049b49cbc25d27351822dc97256855892b7bc347b84da5681a493f434979ee86cac12f2b9790d7bcec8da1b494992f8faa42b4e215a5b26a714690547c11b2b2b6a32f4b856cbd6f031363dc14c56a566b49916b720aa75492f21e812562e8b782cc44d9fa0f2ad69ac52e25c8313e4d4fd4b96e890d34d52e5bab48d96e2dc9797a6d22bd)
(k 8 13 0x8bbdc2dcf795a2e2de070522e4edee4146f448ff25a50c5d370d04a9a4a18b85d92f1f2268fa2aa911391af5fa1fa66a9c515ee96a2b2b033b368a7ea5a2449faa62651c56d4d2b8aaf44553622d6e214bd698d341c5e0a334548bd669bc66ac45b8f75a93982a14879053367e5b9535362ea38970a68b0be9320c8f7bcac415fe9b9ee106a12f4858b90521420d9abd0f75499aa11822ec459d48366cb68e9b25a334a9498a95eab61b3104da85ee4a90f45c47e96978937bcad5222d1712a97a5c6092f44d22b78191b09b48af40ca978fc0c5ea3e2dd2f0bd48bde93177e8286567eaa451d6f030a14b8a9958972dc1bdee4b96e9b48af60a2a481adc9db4c5ea0cbb1163dd8245d769b1520f269c556216a549833f8282a4b241a84499073b152bd7bcae1b29)))))
(br 91
(br 123
(k 8 15 0x318a3c15269f049c6dfa48cd324e0a24e132f1a63b5270f1da7e8fd9d8fd968454894ad92851365199250bb450842a44c994bf692115516635f25a09f23ea6a3c552d15b4598828e8ea58fe4a6d0751168926e72334204633f912fd48847a2d921da3b62a4bdfa650c69b4fd2623172565252b7ea1e127532b415349499464da7d0f88896ab497d8422e5e26d3f4909b0be5e87cae12bd1163fa72136a12f424e0e7f24e54e2e8f48a5644449a228f56846b04a125a548894e5830545c8389c9e49ca4537114f830cd314e631717a3893b8389395ca61f0d)
(br 118
(k 8 12 0x8b152632322559286a8c5499a60acc43d2a44c9528e2e0eacd304a49fd66304669225b7ccb44665e21ecd1625265e9f2541e63294aa656244a0aa44a4f2c1868a6bfc96cbd292adf29309f7e89f3c8b351917434f94883facc89946f96084be0e43c46d272f95ca497a1e1e53f1954a844550d489825499a44c9ca26519667f16652d4689a7e2e30c6092a54a4c89947170c644ca38bbe49594b609521272b668609f4549d47f9cace5e2761e69633479afa4c6688946547170a324e5e96be61f11092a5696c4529838459464a52d599fe2e4945492d4888f22c9309348a6d83291474488b1365188927d17473a8c12448b51c18d22972b8669c49ca567915a754988941cad3fc465e07b22e534712e51844ca4f6495294989320e7f59d2c4e5526683ca4d82592c61f03)
(br 138
(k 8 11 0x2632b12211e932f55a648a341489946bd4fbe4af97a525031230d1664b6071158853cac7f6689f3244faf44453f2b82c1c5894e1d4915e853c1440d1659ac429e2281b351e18659a070528c50a06b14f831a449f11a7e99ac910348859c45034fd844f8d364c1c1a6b188a06ad3fc5c7c97a3e522292444ff171361d6330d9c9313e466986699f31124cbd5681ac369fe231719af964bfc1672949a224c445a448cbe6264347c8792161a89518f926224e57116688ca2e2068b0f225cdab394c35630f)
(k 8 16 0xfd207054650d2566490d4ae0b070304912a51a2565b11193093f606424449362f911aaa457a5549b7c87cb05090c14abf4bd17a7eaa6572f1664a9524b57a4ae12212bd4b5f230457212255824e55259d7c54c1e1b0f0c17c99a2728cc34f92f4609a7078291118245a57057f8f943486a57070fe89c5c22d7a435470f94a9c2c32f43e0643c910db478b85762e81a44ad266a4cb412f9cd256651e06cd82899a8e56a5b2b08395b2f96c0e120b394cbc94a330309f88881a4481b2653177e907122669a6ff10f968358b33fc5e2284d1c69a5645d0748836a325454756e0f2d0d34287949c2422e069187ca61ab1))))
(br 83
(k 8 14 0x204a937c5c45546ff1ee8995244d3e29aa30de55b35f31f1560e70544d3f111f223f670ed3a86594cfd522b57a23e54c64888817e994a18b8a90fd488ad5497b15829112227ec5c445223f4939130d60a7c88a5248d1107383ca456a0f059f8fd11256c462ea91fa4452954af5eec31028790d10f669ef1141552335f22524fe0aa93e58622a813e51f20a7b8f750881414f788840a8e3ec38bb4c3e57a1dacd28e76156cd8887ec45353e433947610a94d4fd768b128e22335f2890673e51166cac26a7c99c7caad9b198f88289caad9a6746c198ed9ca8c4150d3f50a3e4fd8f97a13e7f1cc5719e228922a5899b2b1119485499aa1768b13363f198b837c6484ac449d198ac1426b1b7c92b8888d23e6f1512da36938cb35fe3f42a437a4ec13f6521a654d1c234afbf4d398a2254cae2b051117f90f55b360eb3)
(br 79
(br 93
(k 8 13 0x4550525f192564be330f20a28647c264686bdc7fa7e1ef234be5648d350952c633177e844cce4252d97935f31f20a8790fa390d26dee28d2f16da2a2a22497c652b7ec7c4788d4d43591efd4491f11e97d46322d433a34794d8fe2e41433acc3aa2e5592d4560a731123e8a95451a63097d0cc62d5664bd863f83c444b9053e43052d8892d7ca2a7ea24544496a6ed97a6d198b9111113f8c6b10638886384cbe0f031da3a8a308e29af9339d493c15fe25f2b2568f26dee1fa4d6132f212888797f98c96a9a5343cc35fe25b197684b50d3cace22751119594786c160e93)
(k 8 12 0x12e4352d83c2457582305f229660c1c44962162ff8ca5e123044ae12972224452e6091925d63177ec7c8290709383c14444889b43caf60eb14b8889fb1710226b1749cfd44934bd51c5411f32a5b358b8654c5190cb117e89aa32b108fc462efd4b8839d48fc5d1328d6a0fe1962651c5d0760bb43e4ea15311153093f57a1568b97aa93e42f5194bc251245c43d1fa38bd9384d622898ba8c2a47f8b895a4e0f058a88c94b93c7c0a9a4a4c5b2864e751f28884ba4d1f8cc3c8ca223f4914ac1dda08988c5c22623432224952d4461b070a9888fd23e549fb118b917869ac3051a7e8869fb31113115497deec3))
(br 75
(br 93
(k 7 10 0x24cc30a8d2566426072f1864bc7ec7d662a32f81c5c5251147e2e86bdc25a84cbd663e44ca0494a5586286f90be4ac0d5630cb340c56a568cc462f0f06366905256cd8691730c8ca228498d2a031c7e96a322218e5a84cbc4c8de44433aa31f1518fcb4c62a66349b35f24e466d446691f49e2a791f219a63b19070cd7c9bc82a4e8e4148ccbea72d25e8fc2566ff)
(k 8 12 0x3363eed24c7696251c96a127ea572f49a0c8a9154b5da213510799dc656245466bb4c64251546496aa30749bfc769fe232b1558ed2528a9e47ca2a76b348392f8cac5270f03f8deb11fb1f8b8bd1095ecbd2621288af50d25637a3f177b90912d8b97a23696af612262bd8291186ac445cf92f4931268916244a6a8ba1b3941898af55b157fb4c2f4a387851a0aff1470f8a85992b5ea4c4a8bd418f92f522898f895cbc20e3228df2ff2222a4a31229594859a4d1f8cc3dda43c87c3447ec223e87c450d44c5deec3))
(k 8 13 0x2147eb25471712a222ad8696122488ab552c30f9126cd8a91561849a0b1547d664548a89576b0c24e1a24df2bb23e15b49aecc98aace4e19ab11fced47c4162ac30ed968c388a3ebb8b8930649fe2a2c488b35da32433592ff2ae3e3b4a925e2a51582ad4436528a8c176c3cc949acc8284a5829549903255dac304bea311598a4a56b340c4a95254566ff4990345d5611a7ea5586bb8390d10549956a921a7e88196a3e88c5c86b4dee8f))))))
(br 80
(br 103
(br 140
(br 99
(k 7 11 0xa93c52d152ad03361b11a88f194cac82ce49fa9620a29d9a672468194b6194b41a3ca5adea22b496c76b7172469c8ad7ca222bea5c463b1f1a66185330e568e89b5689da969f99c18d6a3e53a3cd0d06ff)
(br 139
(k 7 12 0x1161072d4bbc4cd136458534b91e9d13e19c89a0a66a3d564bccd415160f29f4d84f4acd329d06c10c68182aa9c974188b20c334cea769ad41654b338c12d4a914a97978b52743c438d2d6a4e99a6708318e969747b0c4e95212e9d4d9a6b7)
(k 8 14 0xa911f8e903222a9436721265587b044fc33c7d2f4983899cd34fad43e53a2565313988c7c9c9253b6572f25e5149eaa2a2a3f6729c3d5222c9d588c322c819528692d7cc3c9e9da8f87c9533f4bd5a28b1f20a8f9033c4a994cfe5640c88a5ea9434a6a8af987ddd6a870f266a068692a2972f23b1f43d522a441be4ff14b41c3c8194b525f31f5a88313a9540d0d58a5c3b5055a89d334789a6c14a84fd16cd19ac127e879a6b5868b5305f22363b53d3367e930cd9fb4c6990d474cd49b049ca568f87b8784b0829750e5b1ee7ec354a9c96a467c94b095a5b049d25ca5aa6562749caa4f997876a54318f11e34b499a6f9143319262a5a70d16a4ec0e1eb7)))
(br 124
(br 91
(k 7 11 0x23689d1d172da69cbc4bd17699833d1825a8ff14b4553a60a4c52c858ba2ad333cac8ba0a89897c0c959366327220b6fa3a4c8ba26d39292b2272920a45e5a8913715a48ada2f2d1038a9741f6228ba2645da7399ea448d9255a831c6e721223ccce5a267250c649cde2a262b526f1525e8dce626ad22652d261133ba15a62569bb4c98c4e1a07b89860904c649844e8e9bce5a64a5e27729e7b0f)
(k 8 13 0x31c5a8ab106a760886b0497618b546d152234b28e4555b1363d0c4555a10e20d2e175e29d2457a20c419e29cdb51731d829b1314955a27f1324e1a51ca710d9ba5c9e9224c5254f53e8b286979378d8ad2989f246269b15a878f64450f9793151636935e83c441b69dc49a9d8241444d059889d2b64a4e54786a6d8e13943ab443c3c4e8f227ea7af9ec4e61a8a93187d0c86895c34ad43a0b1b61aa421e4a868954f44fc4ace61a9eaa58627a9f0778988f9ea9d8227b17051d53314fc4c6088927e8a2972596848aa4f122e97a5c97a7e7b1143d0d21ea589b89a7b155e89fc35152630f25692a2a8bd2c29292a1e228bcbc27f390cf4753892a62774fc4d6ad3))
(br 120
(k 8 12 0xbd31c254cd5398f2b1a618cc326cd366c5c1a72b1514d89b5b8b1162891629f69cb62e2f4cd22e8192f4f8c32d469a94cd95bb62218e6513e9b0a9a3917a589734d632b8ad242de066390f3b511548a952c549a6c721e8b917b3add2a304b516a21d86a92de5e136619a71740c19ea2c766c94588b14a846d2f499870f0e24e8c3438c353c44276225389729c8da22875a8975244b94f1161cad521ff1510fac8a91e6571d017c773cb4cb7a48712dc9729c4f9228754c444886725ca79580ee7117d2653aa449ade1f295e87719d4725c50e8e187114391d43d1f4baa48e83c97c2fc768e2552587ade073d)
(br 136
(br 84
(k 8 13 0x4fc9ca8f0d0d314ec39fa073d25e30e8e4a8438d6d353caca288acac4794f3f988a716e53cac5bc0e7a4c4ad253472369fcac958b731ca73de373986d7c9f84fd8463a6e4a27cf71263da9c9cc0e7a1374702fbde629f8691f24a18266a4d4e63cfc98a4b479588707b38a5c9fa4c7b98e8f10d3dd0e14c9298d8e9b56ccc349318688717a86cc49e9a421a5363a6e8e575310b530cb79e8b72d5da690c34394e63b365630c8fa2e97bb431cbe21d36bd10e7b9364557b314f8f730c1d46b1de5ebd027bde4a1a6b53de7a22c47bde2acd48d2422c9d9795b2549ca374913b13a38619c447cbd3588f668f3492552e23d13538a3a5e6b13a9505f9e93d9585f1dcff4be923fe1a795b91b4ec4d8be3bcbc544298bf4799a770d7b8a49e44d8b64ec4c31bfc47c7c3b93647bdd8f1d)
(br 105
(k 8 11 0x7925e1db493cad4c12c44f562272594f84f4f24f56a8340897ac44293a20d6a66a043e9da9fa4c5c2b45913b7ba7f5d13a8198859928914ac58a267bc7692c727a5153d15130c95121e4b50968908792a7b0f24a9ea4452e4a1e62b2b94844b04338675a93a48d2c9708fcf52b3cc54475eecda4af49987bd44cd4b6764cc15a5bd7e66f719a9dc5e720c2b5256c12143b90e305ee44d8e3054f3915a3dc7721ca79cb367f0d)
(k 8 11 0x292975ac0ca888b1e59b0d0439e56a488a745af448866c3506495159595ac712e3361a20e2e608cd49466c34418b13355621a8356d0d8e7f13a0f245c359a11320e8e27def0d45d82286274274b2cda48853361aab13a434f2ad63866a5244a74c1226525ee1dd8219a7725e5e915ea6c43e7227526227498b813ceeb5031c750a9cb061a25244a6c87895d2d26b515d52d264db041dd260c64f4da4449936975e8899dc4ccc651cf7919172ba9cd1e269b6386093a77254449133ba1e7b16a9ca1e0f289a9277a3a4e06b7)))
(k 8 15 0xc713a639641fc9ba38bd31e4683116698c714ad33c8c72dc5bb4d0a22cd32dd6b0d1133dccd8b85bc0c8b842cf61ea9948bd22e3357a891174fa568eaa43dc671073f5e89b20d1d638952f4a9958c72de07292064958e2dd2a19b252073d54ce60a44cf733466d2466a64a9975a3a7a43d1da890f34aa4638771263bade068b840e8e771a6a731c3bbdd062dca3c4cf787ca45b83ca26a926c9ea26b7a385b9a73d9b8a3a6ca92dc9bb4dee29d373dc81d1c51e3ab7828cd7f85bd1c5b9a73d0b76988f41d462e0a92de8e4b22e539ee51d8e8394ce61ac1)))))
(br 99
(br 123
(k 8 13 0x5bbf43190e5596f0d0de23d6e23ab748e622acc32dd390de23e465bcc60a51c3f912b711282a7620c2e8de5ba262f3906f5596f2986b042dcab8e8c111f298eeab2a65204f9ac7f275525bd24668cd0c38ac1d525bcc60ac913620c58d251e47c4fcbe8f87320d1f17438a487e83886a9ebe7f08314e2e4c549afc7d560a93f50f1f618531a68f5b92d454a911a7e936568c1455924752d574aebf51222aad2a71d06344bf5533105eb0515448ad055aeccd07266a3a771d54c94999fa4cea2968fd262c121512123250831128398ec6a3cc49dc755244cad1568b9133aa6c51e26899cc340c6a3aa6624c444a467254d5f136ab1125460f3b8e844a4515112a95e8226771f4742ad13317ed253f11)
(br 88
(k 8 12 0x838aa5b1108bc7e5a5662a4dcd32dc45e262de6e7f8ebc4325395b81fd9a4ad3b151fe8fc76224ac0a6d32de2e83cb43f9a65b9074fa571578d24668c9939395b93f25a8abfc4eadc9c89d2b4bd8a94796b4e2247c2268e47d232de57297ecc419a7f3f4b7a381065341cfe14c8f41cc7172568727e51dfa3faac69ade530d192479234f84b50599a7e0e10664a3e2e12366a0a4ee5b339f9fe25c5689d41a3c41a2e873fc4b51d7891748dfa9f0831ce0e8daae3f19)
(br 83
(k 7 9 0x8299ab320d233fc609a622ed30b6894662620ea9304f918254a2b1982a7c7e9e28c93f49cfd46626305273f5071828aa7f198289f87ed263e4fd1f9cc448fc659aab11d4a6324a62249c464df5f1529ccfc549273fe3315828ff4642a51988c7d9ac3)
(k 8 15 0xc311d222fda48f94464a9f16a46d5296892c5cff78925888529928cc5c59907117ea1c698aeaa5f234de216b8bd25fb132322ccff1fe8778b340d37ca23594dd174786b20d1145d3e7f92d2327e99c33a3646e23598f94747e263fcc96688d3f4f124a86be47eb24889f278ab49185bd1c93a3ead7cc4c7e9921f441d92fda48c93e55b052725488ba48ab1665599ca4a2d92cd3fc54494fd8b845d1eb78c87f888ab23e2651c2dd23a39bc12b619ad6e8f107559075b891919fe0a2ac335573f226f91075596e4fe33050cd889315260aff99895a0e8cc14cd20e226ad7c841e9305156cd649fc8b917439134156e0c94660a6b61a3c5259a52464c660aff8a889b24618338b52a51e8330d0e2acc34a887147aea8a7eaae262a454d251948d9b1110e618ab89be63e9d))))
(br 91
(br 123
(k 8 13 0xfd41448b244a5fa1229cb04c982a544bd0f948937e8a3a5e9382aa4524525fa951da7e84798c3f94e3aa96084086b1fd1d5492b3d0a382cc454835aa5da28c9f04297d46a97ed25921024acf44dcc42d8d644d253190214d2a411924f4fd9c8a8a733d0a6fd4890227ac90fe91548c327a23d12631ac31a6d3f4988c5c37a0a11da4a4c9b1538e97c8ba4a53c3c498592f9611547d35845692914da7e22bd1392442146192631d2e529cc3c449521870516e729f60856a3a24c5318d22a923c3584dccd3b13739318969e4358c6a9388791228da2f392da7e230d)
(br 118
(br 124
(k 7 11 0x64a3c27a568186b1fcc75f29aafa7c305924f52247892a7a98b24ad3f8a3a96d34fc5c6092d8c94b8aa3627ab30d6d328e2eff23281945262a2ad48ba7e2296cbca0a525052d8c8889a6a914e4468a29eeac10773c982f14b67b0f)
(k 8 13 0x23a7f3fc2529d2a4498fec18ecbc24a798899225cb58c8852d4c125e889e6922149d3056644493c6443c4e90aff8ccb44be32fd4a84551baf94546e5e87ca48e95152e1e7fa5f190b6c6e5e10ea787c45532b091324879198e92246592a9518c946498a928cbc43fcd6a9078a54b12da7da625c87d1ca712e43e8e19d4e4f5254c5493fa244643fd250a4b9829f59c5c8ea4a051cbd0f3b92a9d0519272f25eb3a48c354b06521174fd24488592561f2912f9ec74474a6aa6a5c3d263fc95e224a7f0f231a7c56a8f1713dae8c1a485f548a95a85698d174fcbc4aa4b0f88c0c34c798c90f2323ca7d6a22e7fcaca8c7424ca7a8c3d115482ce531d2529120e93a2e9f14651e261664994677a5c3d830d))
(br 88
(k 7 14 0x26616d271925cd30d3429113f53a9507f23a649aca7518789fc3c4fe6b29c475e2950b69f69c5c1e49d4989d0712da7d370311d4b50a4653a05b18c5f69cf51d0f32d2762222ea334c94a74698f23fd3b498a9070fe4fc5c3267b2f7e91924e87cf54978acc43d1b2329487fa1f194a672d34290f11b0b6d38ca7d6a3fd191fe87acc8b88a9c44b96669a665f8ca7cf30d)
(br 138
(k 8 12 0x2cc29e332b4341235f958a5acc31a3d5a13a8f1fd9244c4998cbd4153ef910d2f6522cca92f425c7f2f4f29f8885e87f5991925c7f4fd260b070b326d3e13ec32cca3ad8b328c8f4e88f27cd630cb334ca35382534b3c856be4c982acc0a6791ae96d30ea8e8854f592a33fc5c4f9922929f2728113e4894b1ad5aa9296f12925250a4db262e18c8914949526790d63ca92f15e83ca7e1a3242b4c94e8853f8675395349cf45264e52666244c92b66f4b7cbfc9e8b3928d31253cacc59a8eb68987c86f59d1d3a1673d28d0343469a5a4b67af93f8b34dc47c4d262cc2db4c465f31328d4f0f)
(br 83
(k 8 13 0x414f98ca7c82cac82c1c5252b82bfc23ac18684650560a7df28382725b60acc608b6c30b635b4ca38b92b21a7890d8c8d32748c9392460ac17cc9c24f1d183398c81db05451a660ce5f24ac6994610a6759ce62317af89d11d5455246c679cc444ebe47cbc5fe23ac13c425656214a930cd328e2f1104b16c88a44a96993a4ad276091949de2f987cf420a9ea45f23061a4ac2a5a660c360e12ad30ce4e4feb327a8c91d3fa8e2e2a4215669512651af48bbc41dd4d4662608569859dcd83399ebe424cc344ca360c361f29)
(k 8 13 0x40cf91830d0954363a64a3c5a91d325521830d3fc1c608c947552254236223051b7eaa65630417d82fd1258ebc44f4a4bf5524ac46060bef109e3ac448293d78c752b5e88dcac917ccbc5492a25a2d68b075e87711e16a4b3bc0de22968c8599ebc5f22a49e8598bc4aa3c77a5b061b0f20628dfa78a0e2cc6b93881c9d17479033e481c1c48854cf4fd648f18ec5cfe54cb33e488c0c1fa24e0a7781b2412a91818893c57b1d1fa82a06888c312ed335846511a5a54a2aa50311b54a065f49cae5e2a49ea4abd25429be48c94b40e4a3e4498ff039ebc61e2a488bfc978f1445febd25e0c7117fbe425f1d2f87cab494a4f1d47c0e669d))))))
(br 97
(br 83
(br 140
(k 7 11 0x21b2727c415533f27219a5355f51ce67e94c5c7893a45d0d6692746c9ccfd522a4cd76a2aff13a4a4ed2233d54888a5276aa4c113d52e2276a752a4fc88c5d4612a54bb59b0f27222294aa67e1da7eaa47ea5454b365628aa58d39ca7efd8b9f31f)
(k 8 13 0xa904a97b293889fcf52954c1413e9fa1f3d5493d9c927122f71470f94c348f859a56868952a67f0711f1709ec5d2b4a89520d531f94bf44e99a17a9d2451a48d3f12b4f67294c5c2f49595a724f4a599b2ba4c7dfa4344e49d215024fc5da645c8ba5620e7eff22e9f8a3ac71b95c7c44a561ed1d9ec3c47c9f8a91727e8a878438714193c869ee9ea0a1da9ea1e8fa1d9a739fc1d5311088a1e7fb356609ec3e5288a1d524a49490f54cf57a152a33362ef1093cf53a27b27608ff43c46d394fd2792c7c8fa1e6090f23e879ec48a1ea39fcf5524f428e1a2e6a9a3c2f8cea39ec3da6f9))
(br 123
(k 7 11 0x9cc1424d524c85b44a730d1fa8284f692a913ea4bf62ec912a868ad11f2fc3d7a41c4195a64a732f27a4f60f0f27e20e2f1f548bd22ea49068fa1ea94b85ed0c6486ba4bf42262e2257ad31269285ea4cbe0c244cc51d4184e62f2f35aa53f11)
(k 8 12 0xa9464465664753d435529328e478950b32f4a997a5d270711e2a43e51913aa94ba4e1e45c8bbe41a6bd2a4b349a5dfe4150f0ce47c5c4bc1c8788f93919325112a70583a4d3f1512611b9eaa42cce3194b89f1f26723a3061a066d34d653527278c9dc5481c6972b8c8937ca5dfe09581a1a8f232971497887ed2582262a4b05922d6329f04997c499e4a3a1c3c9ad3e25f1909d97ca52ea983bb412a8cc0d1724ef94787c9dc97a230708754917699f2891273b9194388cad4c12a60eed4f89323a9ea248e95195a2e9d3f48b8895eb4c41e3a4fa568189d8bc642449da483c93b3d5496325b4b8cbe52f1f)))
(br 105
(k 8 13 0x17a5885a962a78788692f43d7b117ba1c096c465ebd83843d1f88a1a7cad43f483c7488a76a98f8f987b054e12588aa44948ed2622bd22260c35ee93043d622628cbb488cf448907291470f5aa9c21eb521ebd88992f743c5c868b57c8a943452e2a76be426e2abd07c93e8e0f99e99ac93f947232669318ab25dab30ed4556611287c457a19b3986ac50e45c58c3454912868cd51515a488ad4d49789157caf52eff182232ed0ee1fced4394e29d63111da44cc153be61e1e2bd07f43c5421cf95a92f60bb48a9493c57a86ac5fe1fc324649135999d131f0c13f8c1324304c9a2a972f8fbb47ca3223e6711b9ea5582a714917ca78d87e9e31f97ac62e293173f4277398ea2f0d3244ce1a2449ea2b31475524344c5251db4933a5f1760897c5d921526522496a3a8f9dc30512548a3d265e9b5ec45ee9f)
(k 8 11 0x1dab52a43e476d262a2b48abb552c90c98a878c9c8fc65622371976b344ac97a8f491fa8cc5e3e47c8ccbd26119589da8725e1da86c659a93878f123e9b09d24d52788a4906938cb35fe971153c64e8c9fa23e4dbe56a41c525fa890fda49f20ce3fc5e26ed60a7c4e96a0ff8aa528ec9de24448bca5fa0b2ff45c8bc74469fa2368724d531110f4389e9da86c3d564fc2accf1f43e2e12b4396495a7e837fc659a2f4378a98787e99ca98fa4c8f93f82893ce487a3f1966aac49bfc139829f33d9393d8c89ec5d1f7ea7d82a7))))))
(br 86
(br 120
(br 143
(k 8 12 0x4ec2ac5899a93a3a5c5197a9f19a2a2a32f53f171465e849c659aff103978a9464ab8b8a8a33174b9131f25eaad4e147173e426acc57ca5c5cf94398c2a50e4b8a3a1df2930a93e50ebd7faec5e8bd29c4a94628a5b9797a9f8bb4c8ea2234c6b2065897a69a0c3fa224450376aae8e1ac8f0d61351e7307fa88b13b63283162465da0fd56b334e7622658a3c7b9188334c4d8b61f98c4b429c96d624a8947a1c8e9a623b3b8cac48188959936254a78cb3469c4e2e51439919419a74b1a6b11458cb35fec7)
(br 94
(k 6 9 0x3e56f0f2629ebfc3fc8ba7da613ed363ac41094a90989ade5e10998ade1e2629ea2a8727ab77faec54889a7aa94f884aecb722a4467aa98791d15251cc49ba631506b54cf5fea7)
(k 8 13 0x1a6b7232c708badcc78a891a2ec75893f16e45df32f3fd772d20e465da46d192a5fe176ff959152332f0b72ca130f176265863352d115a9915a5a1d6eff7ca4c2edfe07fc950ebb2322ee4ab3838bb30d4e1868f1869f1865d94f0f0438c621d269527aa95dbfe564f40ef1322663768ed49a1c95a5e4be328a8a74be7b0f043c957619a21d26bb9e89d9273d8abfdf216e0a992d2d2f336a2bb029e4b3f515395d9391a72f5bbb4044adcfe478c32dcd34fd2e4b158b892ccd2b25a4f8ed4551f1719a4b55546466c957658919495db3f0a7496668abfd8f1111e23a96a32c723a4763247493a1f199eadd6212583b0c127139792f25e9ea5497c4e3a4bc488c94ea4ca892f52ca59653a7f92adc24e958e87f92b1dda4648b9092a32597c1c47b1c28725878446aa950ef131daa8a124d91f2597add7703)))
(br 124
(br 103
(br 72
(k 8 11 0x4d5110cd2d65b791c42271f40c978b589c466a20c950c3419fc4aade5a8923e89a3620e22ed12d8b8bd2de2a2a63e26f1527696a07170c34a94e38c7ea24e5551e426d072d88cf4969da44d3a47d138a85e974ed27e9312681add43b89091365bcb4549435bad6232521e8b8aeaa2512364d89354d548d11a548ed89ad63e4e5091db5d2135515d8993a76ad62220b095e91746c2c91163d0c4192a9b26e49ade5b31)
(br 64
(k 7 12 0x25a849e444d05848f2c7046cc6ba47e362c339544f20e68d1e612a905dc65054b66221d0584961424f29d23222a92c2449c6d525b854a325bc94468798ca0e9621325176819514b63246a0e5e1069340e0a1533140c4ec4419c4f9a91a46d095496e9389ad48f96b46c9b8689b10623cb726cf33d8889ac44a3a6f150b59aa2b1fb0849aa4b513a33a0e62cd)
(k 8 12 0x12d11fa5a5e8291f89ad48f8b796a74969198f96e49b3444d6a4e84dc7c7724d9a992369d91b4257a22684a366b0aa7b12a539ce3e13a732a2bd1862369fcd6271f28aa4828795462a2a31f2a30384840cf315424b6824cc38cc7eb24bd1584d449d84bd763f315488a8a998849c6515a8c7c8fa328a9151265bc66a303669c416f2d1e6121e50927b514e92529ca3adc2deb64264b4b4bc9cc4d6a31c6308738c0c8da129fc4c539cc4241c526cd9a909929b43288910d49512875a84f54f518c90d4f4f224c9727a7938ccd5311)))
(br 99
(k 7 11 0x1ecff33466c4454af49688cb34ff8892581a744b62e2a688a07174791722666c448f9f9112f5febb25a496068892d0c32de073719b17478bd45d3e222cd7fc5445d194550e81843cfe22ed2128aa8e1067b1252cd128f9d876a448f6189dad49d244549224e9ec4dd254493a8f24a2a3173fd19969e69648c54a73178992345cff1fe2224d1127120d0e264915599c29d871b13b439314451961a3d9b1f)
(br 91
(k 7 12 0x2a43fd0e82a04212891fc3f96c40922938a8465094091748cbc8b8c64cc99aa66349bfc49a130f5dcb4478929fd0f8a9da2be8f11f1722e4f6268490992cbd0f5dc0c1fe49a462a4243c8531dd230f0a998922ff5daf4454cd3f95123d153689cbb53d0799ec56be3b51552ccd0793892d4a94f3d879394b492c543193d52d27337f8a8a724264a4cd17112bd96aec57d525abb65f11)
(k 8 13 0xab19a9312f319262ac914a9431272f38aec28e2a5a93a222ed1531708f4e95213a9551c7d869f1da4462a5e91124c318b0a250e204712a5271f66849a74a90ee4aa8c889267684e9613cc9e3e8f6191111f93b0c4ca4c09b1f318792457a067669c5269711998897946631415352f319363e18cb328c8325e4d8889125ea95e8471226524ab515259e6a56d3f52e328349a1d76ff08999b3f8b8cd7f8a95e8334ceab8f8bd0cd17aa94661e2a62f1111b425224653a4659a212336366554c7d86a7))))
(br 136
(br 100
(k 8 12 0x3363e4962ab3009aa934cff1519a43ac566ff030c5e2a5a89a9529d24b156182763e4948324a7f8ac5da69f020e2e20d57354f841a7c9e8719aa1d5207320d139a8838ba7da6f707f81881a7459a06cd5888b9b41348f988e2a98a84d1869523d137badc4f8cd9f9fe4fcff12a4e88b20d9b475887f22e7fa0c66c962a2749292b4b1064aac42a4d34ec4c588ab10ec34eb363e2274523e89cd44f84a9fc52d4341a7c9a1069f8987b34e7e54d1747cc5eec7)
(br 84
(br 103
(k 8 12 0xcb5d26221e729ac4c61832cfce669a9c4789f26cb2a3cca2248f2129fa66875ac943d92643919126cd27ab78982758e7b1fc870639ee8f69aa26d928f43dd1e4d92a5389fa9c46e8e26c8f9fc4cb63dc53d445393189d7c8992a53ccd0f0d10e5392e0e635a7dee10ef7868449fe5ea1c494e6f708dad4e624cd330cb6a79f8c38bd6c4f8b5438438e69f2468fa6d8e5b8919cc9334d4e1a69ad74a5a7e9ac2492ab60f24bda6890f29d8fd149aa4b1522a9aaaa86897b4c4f90eb5928439265533633513689b09326e37470ee187354fbdc4ae36a712b40cf6147869ee6549adc40d6e978e89318e9707318d2e1ed6e499764707b09a732465318d8e9b18e16e261cc7b9fa9e6671)
(br 99
(k 7 12 0x6b18c7f30c9f08fa89da414cd8ac5c4153e21c9f4e88730d7621c9576cfc24b053366615382cc5258abfc45e4a2d4790aa4eeb2830a0db4918bab3254387b30caa91a54632874a84ea1c9f898c366c7c44e6a1944393e8313a3d09f8a9c6622771f16e43a2e8f117a5a860e27320e762266b20e8e9f1860e2734f8911ed0f3f928c311e8714e5ea7e1af7)
(k 8 14 0x797fa1c7fa4c7b8bd4b94e45ca7169424aa25bdc25e9b7baf53ed314e28c28a31cfc9fa3e47e3231d462e97c1c838499064f4fd539791320e2ef713d418c643c989d482c9441a0f3d9f9455b50f28b253c93a414b6aba8d2d5612b682c9612ff43aec8b90704f97a3e834388723e4e5071709d39c1c43a4a1a6733889ac948b8bd9a934d64151741bdd3e27f0712b41c3c95a7f1f1fe41cf79fc1446d3f7f828ecf518fa1e235eebd146455514fe0f1753b0c2575f478794f823e5681aec9c82d8c67981bb65e21c8a8635d94f2b0f22ed2a66c0e1e2ec13c6395a1b33455fe34c2db4ba8aec9c9254be8aed24a4ad3db0c562e25f3d16198c5c4789f38c35eeb7)))
(k 8 14 0x151438635baec2552f5b95151c44e8eb767c0c21ebb4b9ee0f23baecf75b84bb4cb767af411543c7ccfac92524aaa93a8abfd3f829471254d68ecf47e2611f531359895192cfdeec716e20735434bd6788f3dcff17acf10e4b91f0f20686add760d2831ef13638f73fd0f34c7fb1c18e7f4193669b3c4aadc25e2e7b84ac5d036791729c955b844c7e29cd27f226b714ed363ce52219e63cd440d175b98e12b551074b56d9e18e67a0434a56a3194e833e6a5e9e46386d448cf2f4f28319e5e98ea78a90d11329e1a18f1320aa72cce40b2b7598b31139ab1ec219e7144e1a7923a21c9729ccf31e6a18f3f3fc63b3e1b1966863a7e3fd1551e57050f7a9cb45b8f763d745d98e28ec77b91320c6567cd45996e34d9e19e91cfc2accf9a896a475d227353f96e091226bacf69d1d1f63d5612b1)))
(br 132
(br 88
(k 7 11 0xb322a1e61ab733c33e3a11f2398923194798693f3fe32c712f838957b8957f8ff43c4cdff0d5b820d2e69a7d9e2473f1a6cf106ff1479f869d1d376796d8f2d097678cf698ff598d309591c658f1f12f5d9474bd6e47d8e2dc9fc659f0320e63897678ff12ecf4d92f3fcc71fe51cc798a7c4dc97a77314bb3da6bd)
(br 72
(k 7 11 0x5baec7fc347f9131a59ec713f679153dc7bc356e33c10723475ee8a9a58f3b0cf29c959588992b233fd8f1f0495772f5b91547d8e20a979c410f512de5f2525f1367c0c31c49add1221e7fa5c8f9fec725e7fadd7608fb1c97ade4b511a64fe4a89d85ee4bc2de5a2de2b370b796c4c5365e82a2731097d451a18d1369c959ebd)
(k 8 13 0x7bb0c838957b8957faec34d02cf0d34359f3b0d31a6c31feb308f21d769595c7c25e7167c0c4c59e1fe971fea710e4be624db3d761fe973dc988f2cf69af42ec11f51919ff1f4a91f8987f1773f0bd8abfe0a1c49a93669a04254a71c4e6184712050669cec40af4546471f7bb1c27dee1ff150d286bdd6e27482c542dcd2f7638639cc7ba5ed31024bcf74356e936784c5ff1521e08d43cc5febb09f2de4a53843d2fa8c9497d8502f724a538a8c9497d850226b2f089309030598b3d7a0496a2bb97adc5da2ac728e4965ecf818cf4946187b6399f2316795bfc2776109f09797b3ce3515065630cc709738b3e071d8faa431e2a2dd1d0c791a2b317b87f31d15818618f769cad0313a2c3237bb1e3ec9)))
(k 8 12 0x14176c3c97b3c20d02ff14e598d34cd1516134bb56e4547fbb58e0e25393f639cc29e7e930f218e694a99ad367cec8a97603bd460b3f67c0c638c331ca2409418ac7c5d98e31ccf10f5ba4d1f18e67c0d2d4e8b31ff0d07f9a6768fb1d038a849841bfe5a31cb733e070d66ac44bd6e7b88bc544fd1798bdc45e2a66ac48a89fcc5ee23d62c79d8b731e0616f191ee5bc542328abfd662821a632a95b85493b194558f3b09f2cd461194c62a9f4e8b3232226811c6629f5a91910f4154854ce4276631563c7c5464a475528a8b70f2c79cc0ddac9)))))
(br 89
(br 140
(br 143
(br 83
(k 7 11 0x2d48b986a90c18b9fea302ae228bcf4a4a2f1d22efd60ac44292626aab26a95a72ff08f2cc5d6230c9310e46d26715487ca4c7cb0c46e5646e6a7cbfcb59fa0c1164aea31828f19e731744b344e99a21cc35486f21c6091769a7c1bd5260b0c278de33aad0a236ff08f46d829f13ec32d816e36a93052695)
(br 74
(k 6 11 0xcd2ec30e2e3e64e45c3fd764e9a45d90f58a149383a3c4e893a0eff0e62d8ce98c5d764747fa770723a98c5d829f15166856dfebb78889275523fd62970ce5598616261a3e2e10e64c6dfec7)
(br 56
(k 7 13 0xa2aa454b2497aec9aa2e5a8c92e93b40c9d8b12ecc966cd45d96266c5eda182750c164cec55986cda484f49dfe8f0990ea4eaa5864bcff5d887be44994945ceaa9668a920d0f22e7faed62970898b92d7c8f93067a2d4789febb4387ea12c93065e1177ea12bb20e8bb05629f08d98464a24bb4389d2247faec5d912c9668732ac18d1f173fd62c7)
(k 8 12 0x4ba049910e4b93ebb0bb31d0e2153e176cd4bac44c8c925e993057627d3a23c9f11ec7589f430cbb324cd0ea5d992ff4791d25e7faed2e1868f19287638608794e96c8b92e33a153e8908d648c74c926182ff5d88745c9731d6249c649768713264a7c789329731c4393e63ac4fa5f0cd2c45899b49838b5438c92c53e274994b847ac58e2d4c92648b8c725dfebb0875a99a548a94ba4c4393e23d8e4b4979ff0934d2eb1328a32a4cd20e1dd469f22e56dfe2a5861f2ff66a5c2c4cd83b1d1283))))
(br 83
(k 8 12 0x41c46d52608c1a9c3c5496260bfc25249d7e4e23b271da94cfe0e1e29d30493939b7a3c3067a9f2533f066b0451ad6a99f9de2e4e51b27b3f23a5dc9c335db2b7fd248e92b434f993a2e30517183074f841d0e58bb67e33499106a908366ac4c17f86099a8f28c4358216d62b70ed66c1e1f3b13e1829f8b85d93d4fc1c2bf3d9c9763b44c67ac12c53f179f93f27f3d7f8b51464abc4619464f48ba76ed43aa494a7ac10ab24c9faa67acd18266ac61f11)
(br 93
(k 7 13 0x3b92d444f94b9351323aa0a2c52e4b5514250e3b53f4983cbc8798e4b50310a96a0688a1d1e2741da815ab24f1304609da8509796d023e67a26432ac5db2d16b9ec0c58a7a5143b9f6a3114fc5c33487388651c4954082ace515425626093f13d8bd4c4392f2f9684f90f3f13e0e23f439174bd2e63d462225c57d5b47c9c9fc1d26ff)
(k 8 13 0x2de7a66bfc6090f21f1544a744c8996495245d0f10e66bfd1144bb427e2e10a9f19a877f896c5cff63896c5c4fc34939fe2145b97d256eb120e7f893a5eb71ff154e80c947ca56f2741c47888b053f171114f8848b7495bcbc93a769793b348f112ecd88bfd6213f1720e2c56f2f25a106f1106b19dbfdda5711d549296093a2c53e25446d52ed1da649824149758d24f9978c12363e4b197a5ca5a5e1da87334b1388f9898274c147ca4548f166bb52ab787893a3c4bcbc60c3c54b244ba7c10f534be1e6493f2529613c979790d27c5a93ec99da0c4589e43c5484ee3a87c35828f948a976a560e1e441b344ee72162b787c541c487255525884750f38aa4b166bb5fe93))))
(br 134
(br 88
(k 7 11 0x608794b4eb2913f5593751d6ec714e5d89697b314f91511e5bcb4bd9485b9fc8f20cbb0d39c9823ca7e2317212222a72127f16f473a8478ff3b14e3fc5c3fd1d0611f175d826662c14253f0703b4ca4ed1744ade728488723c304a949c1c1e4d281a5a12e4994e6d0954b95351d830725ade530f17628f2d9c895aa44f62ea3ce49ea8f2d889152d62ecbd83d1e12ff)
(k 8 13 0x4fc5dc1c5dc3cff27e2ee0e2ee1e7f8bb14e5dc5c19aa72ee7f0713f5dbfe22a911227cbb938ed22a5a9115499aa72ec3b50a3b56a2f62a9f8b93b49c49d3b20cbb2f62a2ed533d22a2a240c9d76cd7f91b12b28f315da647694e45d475d8a926526811c425ca323cb796a368987be44aa0a2264ac3d6e16e89c3c41e0a83094cfc7e9319fc5d0609d9562e93a253e0949bd6ebd20f3b87cf54e09f8b9fea3768a395183a7c53898af5114fc5c1112f62f05336a22f49393bfd76c1))
(br 74
(br 158
(k 8 13 0x13ab712b5bbf4548a9262cd76b242de5229c5e92949c1c979398ba06b782b045b8b77e93a09ccc62e83a7c7ea9c8ba5e24ca787add820bb47c1c8392e43bfc4990761a9c8b81e49e931fe5e7f8a787add52304cd0589771760a7c21d5266bfc879520fec158add931105dcb50f19b1fa885ea5b171526693a96c3c29d9a9692d4ec7e6213e53c5c25d76274cd2a54f0f079a28cda8a7296bfc12e799cc7e2245c8ba4f1f27293a1e19a658fa9c27d3922e82c9d0f53add82f91468d956152932ac25d4788a369f878932ac1f559326229f8383f93f072524451d1074e68f29819f30f5b837c7c969768f98c88cec49a1e8f844b34a9326361772d22d1b88a1c1e6227caf5fef1)
(br 152
(k 8 12 0x8392d5bb0496c4443e5e43d6e0b796c460f09084c1e5e415097f8f93fc789f2bd8b887a7c51a5eff0877f8c9214bd4f89f49c1e8ebb1e22a6224251d0a949a2f2b0a94252749b256e3c53b0fd9fc458e4ec5396ebd17af917af10a75496f11878789fa852123068b1120a849e27ea4c2dd8278af60f29192638854b4f11127c992cd8b8c93c5fe32466bc60eed2227f93b51e7e1fef19a85dbc485334a97c8b1272cd8b8a3be48ba7c2795661b1c8d89333a9c97bfd1212eff1fe32556c74d843b1c7e9264fa2e6746c639867fa2e8f084ac4a94bcbe5618219aa9a2c4415997a7c46a4d82fd1fe97c243b6767f8c98bbc60f1f)
(br 146
(k 8 11 0x3e41c420707979febb23a979ff1fa8c242de521035bca43fd3669c7e12212ff4a51f7cb04848b74e854576cd6489f20e4d913510c997a1eb76088fa1ca727e2ac878f9fec725644adc8f9095168e26c7321c9314e479a6a30754c442dd0749840d3f1722e41e8eff5d83f91e4fc5c40e2ea396f0f2569fa76a38a927696224c966c1c49a5a52441a24c966bfdda19a5da1c2da7c66a4c891fe9b18e4f8a8c5e961574966c1e3ef1)
(k 8 13 0xf112b8da5e5bc444bc3ac6dfe5bc2429c8f05ed4536546569f8b8f947509084a5c8797c45febb2227e9e23f4444fd3c54e3fc5c88864a6c49cad8213a96c15632f5b829cfd8bbc4479fa9fc458f29040cb466b24b126a94847cae5af18b8ab2571716f2f88bb41e4c9889e27f8ab638f91fb091824755231c977ec44a393514afd8b9fef14484e87166982f918e7fc2434d5f8b9fa8dbc43c59a31d3629c87548a7186c77ec46571f12d589820ff2dc5ba7d622eea31d12f4ee3a4ad3b1a72d7fc7e1209d2249f9dc7d090693b427d2b40c7e2e34c439267f2de8f2d2b3297892b20a4bcbc9a84fc263b471e2ed0bda2ca48e99a515369a855a5cc354c7e2307))))
(br 68
(br 146
(k 8 13 0xa366bb45b9073fd764ecbd538325fea33345199ad376b041fe9340c7fc7d5225e7faee6a4b51f2f5a64148d2068fc7451a0a9d2f6a228c7fc143fe3ed360c244564e3248f1153c92734d3a9f8b8b797854a9c898a943b1e3e4bc193278acf5fef923e17709455fe1e434c43a6dfe63ad5923b45b93ed323e5d97a1fe698289f2dd47516085dc1c0f284aedfe8710943a9c898ed43b1c4765e7f884a1e1eb754c448a9762d4a98f8d323e87aa5da11f8ba0e9f31c87a2ab73c89dbfc83a068ea1e7fadc3fd6a1a65d15552879e81f49a9a6a58ba7c1a687a389f9d893a1d3b9ebfc4f9fe87add4609f69c5c87ade262dd3b103a89da504a718e53cd4d38fc5c47d4e26a9dc1d0610e5254b1f64896c5d355dbfd9af1)
(br 158
(br 83
(k 6 10 0x1fa45e0ac11fa10f69a1cc35493f0fe3f4d39fc5c54c3c34cfd3296b1f60c44948ffa48ab3fe3e4ac43c3cff1571f88bc42f5118b9117fa1e33466a763ef9)
(k 8 13 0x529e43c9fa34d0ac91314e60a7e889a6e22c110a1a6a58a8a4c9cd30fb514ebe41a75b88897aeca3275f246d2778854c442a506f92228dbc52f0f11154887d1de2304f14f8c912949bc66e1fac928a47e2a25ebb1931fa8c4451e3e24cc3324bb4793ef1a4c1c8288aa5a790f24296ac914920d0ea98885192d6698c64cec8a94988a1de20cdb5cb497c3c25c695184d21e714dd1f151a64bd5b2692f38854a1ca341c45f2ff0f94287c9e30f8197a1fe97d6c4f8c18e885649fc4e95278a5f47a4882b04c93c48abe44a4c9193118b90f445f35b23a3262e4551d9392919260c75171fb27af8b1304a8a7311979113c4c97fd249a304a4b24a4bc44e90f54c443f8ff8aa224461ef938903445270fd3b5822069cabac12a6227c89364cbc7cc3e26b7))
(k 8 14 0x935bb345bcb4608d396c448796e34d7b090a4c1e5e4251d415fe4b47caf62e25a9f31c9794f0f3fc84a2307a3aec8790f7890f8489fc5d0f88882a13072127cc3c4e90560add7a8e88ea4cc70a48cb2f8eaddfb290f13264e3244454e2c4cda4a3c668832ed62649fc2ed629f83911414cd11e214bd4fac62e05bb4d631187896d1d5b2928bc15ff15226306222c4cd6385bb0496c4c8a820c9f88d752d60ac49a86f1dc649fd6e3e54ecd8b87eb045aa1c4b4fd60ac478992cd83896a2ab17fbb42a6227e9f231c78a127eaec8487ec2576bd1e2c92227c8f9ac8fd97ad4889f24be120c729e2355ae92f7eaa50e19260a7c88a127cbfd4634c8eaa4c1064c55a660bb496c241a73b4beaafd588889f278c5c4e62ea731e263f48bbc48bbe59b1f)))
(br 146
(k 8 14 0x27420612990b5438ff5199a2ec6193e9d3c8bb1767918f1328d32f11075a85ac4428f074f9117fc245462e7fbc5761a6871e2cd76b245d9da668cd7f98e49cd353866a9c3e54666a72ed5bb0433592324cd5484fb047f85d4556ea949882b1c1e5055490f78adc2dcf266c543e4f13c99b1f4e84e9525d192788d33e449bc447c932ab2552871522a592cd76888a128713254c5c21e3e8984db259ac71099782d622c9226f112d3064ef98b87911164a12444f347135546132f83a7c09fac70754c44f9152f1439070a988a12879799aff5d89fa3f13414cd19b730ed5493f47e268299a7716e608a9789277ccf4548a9305098299b2b1113b55282821e22a966c1d4e71)
(k 7 12 0x5199a9d2f4768a33353af918e10f4a60f2f23eff5d89d7c85ec4c5da8de29916e3353a5d92942511222fd5385bc4c6385d5bca488ce49976b048396e4249331ca4932ff20a7890784a7d7623e89bc4c1335dac9111608fd4c86396f153f65214e1956f119c8d30a3ade22cd126126b788b059205ea1e8eff28e879fea731cb70e64fc1e12b1))))))
(br 140
(br 143
(k 8 12 0x69b04bb182c316a24661a657634d62474fd1117e8d38ea55829f04a99a51aede2588fd14d0d3269871d51a0423ce6519a63f5869560c5c4fa2e475232369f9829327e47b4d9e48c21e2ea35d8cd2527e8ed336372b0a2b05fb1714176a228b8ed11b114a917518cf45d9b3f61aa4409526686710e4aa74a31234cb357613da8a744eaa446d3f54b358628ccd0c3878a5335773d60be40ab33bc4a915709304e6182cf6988ec243daa4c16183fcf68e8a8c8d3e7334c27e0e1829f182cf47a0d6211e339cc4c95667a0c54b0d9ac7)
(br 136
(k 8 13 0x94b0cab04ea54b113b05999da9f0f14e8cd3c56a254cd10d4496c4aaaa9d6089cc34b53c49cbf445b35621a652d6a1ccacb4d627513d2766208f69a2463986589c4652aa7d52cf18e52d334f87689ea0aa961a7cbb9fc1c588a9aee8aa58afcf4ed9c81a6b19cbb40b7549836fa28a9abec19ccf53e4e4205a661840b05074b678c12c461aa476a7b391052553a2c5da2d4c118254b0e7a9f16a788899468711ac35490d4f58266aee7f17256236a922ea3152c304198651aa67ebb9e827ea95a9829318254b0c58a0d9eff076a056a4e9466692a0bb3c67a9d2d4cd7c8668959ec5cf96089d3b45d9861a641ad4e33d16e5d9869518643a8c499da45d3f9eb355245c9a906cf22e6693b45ccf54b4d630f)
(br 157
(k 7 10 0x28d05262cd19e51a0a815abe428e1e21e8713f499a6cd678ff43d0921ea313e8ba1ed35b833506ff0e669b3c9f63aa443d1645d4621e9fa2e73116836784f9ec8e93e7311e27cff428ff84a0d8e21ab745d3f33c8b886a4c86a2d6f0f69ac424e7f8cd87c35261ec7f93e73162836384153f2745d0f69869a542dda641b3466a4d9ec1)
(k 8 12 0x20a9f33c4fc1c2c4a5b061a2c5da30cb727ac17cc3c256b75492b58982ff186544ed4a64624c54963051532915323678f94a47ca7c2a494b0526252c123a94aa4f961d7caf847aec58a7d8f239384fd86bb18630e4f1d23a82a7e0e24ec10c360a3c4e5627892760a7c28e473f145608a5cade329066b1cb778869ce466cfd62ed0c130cb5aee7e19c33b041533969add9e778b89d33420576990c32ed3a2ed9af11265193d5ac76a7b3f6198e5daa420d8e49ac43349367b05ff49))))
(br 134
(br 136
(br 96
(k 8 11 0xfd08bce52b42b4c99a724089f30c4fb4d0a18651adcfd22ed3489944d861946655b9173ddfa0d31769a245b861a44618e69f328f71231733c7b9129f6991413ea9122fd2ad8651861c1c27e76f70b13dea24a5fb170cd7eb3d0630d1733da7630b227c4ac5c3eb3e7a13f1713f69b3cff958ff33c9519e5b926594d8ff33c26d9e830ff5ba447c8245a7179c9529f328c327c69a0a898fda3b3c244554fc5c5893382bfc61869c5d054fbdd125b)
(k 8 11 0x6396e9111348867c4ca344ad44f62e7fb343dc913299e2456e16ef711248c5ccf698b731ccf7e86913632ce59a112712a28d8897eb3c1a53945adc8b93e4fd9ed35aac420cd34f9fe27f2914641c5d8630cd36789527cc31168d9052c67ecf23613ed35bc5c22e6619eb1186959fbfcb622e83b4c1873f3fcee83a34950ff5d9861873f3b4aa33e362edee1ee8bbb5a6894385445ba2dfe22cd383ccc9ea564ad3d8bc6c1cd8e618cf2ec5d9cd6a19ac331d0645cc720ec3256cf69cfc45d3e6988ba7d865d8bd1335bd7d3b8ebdce2a9))
(br 96
(k 8 14 0x67be44ae630513108569a4e54a261f2924e948898b77bca51213e41b3c94a54cd16ef74d95f27cf716e30e4e69c5c4dd1b8eb3e7a475174a60e4a527129679fe9b2522371d67cf44fe5307498b708d9473d61c5c11d9ea562e24f1d45dee9f2469484fb4e2f3f3fc4e53f8991d6684de371d9eb3cef490f61ee82aac58a5683a7ce62ac7ba7d062a494bf59e2524e4b213d12b5094c3ccaa35b88f11e28e1e9319acf022562669a5160bf2b2252633c66c3cee45c4e53ef743cb6b769cec8386797633cbba8a6cfd4c8cd0cf4299a5da6c21f132ed0ab73f51212671224a390583a2e45e1e83256414418e6b14f8ff878a8c5c51bfd76655489b2dc67c8c5256251976ff848cf20a66ccd5113f49d0f66cf5f220a1bd773f082a6cfd41b3c30d5224ca35bc3e52bd)
(k 8 11 0xcf2dc4756e67b4c20f3f5596e1525ba2d9e25643d16b769cec2a49591669c3d6e930a99f85a9fa54a2d9ebd0ff5496e588f733c4a8bb51962ff1ee7fc1e9211ef733c399a67bb1c4a94643da61eed328d22b70d35b8fd34d9e638cf2dcd3958c783ac67621ea32467faec1466522443c1eb6164d2a90cf225524dac57b0910946d525b84253285176cd102b522e7f869ade7a91a488299a20546d307320d9ac79d89b1515a88d2de1266a245451b22d9a71212586a2227093366244887906cd38aa57af9)))
(br 74
(br 120
(k 7 13 0x13510f5bbe47fa26848ff12729839291251db394a56e5d9de2f491fa6987324c67a3a16c7323a81294a3a728392e2ed36082da7c83aad7648c496467319ed363c7c399822acff0e651c5d7643c51c5d6e1fb4909f3fd172d9567363c442de1294867ca5fa9a8fd0e24256e7e9dca191a7ecac679fe28d298b860a7cbb4763e9b41e621365bc45293e67abd)
(k 8 13 0x19e2dda6a90c72f60afd19e33cbd378ca91841d7b319493b0b79d86f5eca422ed39d84d96e939fa6f5ecc60ac111f4a5053fd0761841cf7a4b0e6a20a932461cdfebb10f69adc474fd8fb0e560ff399a73b05b6995651c95c75861fa549ec32892995868f918329ccc37fc7d8e0c348cff98aecb11234f9fe7e96ec15ec243348119a91a48ff13b174244ea131f5d8d34241a6858ba0a84d245499a4ea131f61882d4498c2467a3e87b357a19e49a3e2dd275ec9467a3e49d398ba1e33d1782cf582f90bb7f8b1678912a58621e9d0c3aaa0a910c77eac5560cd5ba444d96e84ac427e7f99e7b63825a4d6e4745924586a92ba6692b1296187367d25fa3f4b720a5e9fa22e9f43e7ac32db04ca18e21d7661aa51b11))
(br 68
(br 158
(k 8 12 0x1298b92b4a5177e867cad3b093b0cb7af883cc67e4fc9fca59ebd82b042ad822c56e16a698b54eb050234c33cca41e0a30c8310a4eb4e2ec14f86790f24d6ec15e8b733cc305dd160a9d0b16797624cd35b88bbdd86710a30eebb30d1a45d3f3b56a2dc9fa1f170c32d67e8bbb5a68754c445890f1298399e455ff490ff5d99f1f0c32de526785d9874543c4552f119a4e843c4451c7d5233467046c5e228fa75763c4829dc93087a2ed35491743ca34ec456e22c3488d19f05a2a7443cf65baa4878b78ab357af9)
(br 146
(k 8 12 0x19495a2e9dc14619766089fb3c67cec46a3a9347d5211f91a76f763c247691f8b8bb23f175188fb1c5ba3f178988fb1d9af12122dc8faed462dccf09fad59e9327e6390928e9d5dc7e265750982be421de2146f90b78991751bc53a31c47ccf898bb51be56a1ee51a6c63d0cb71054fb4d82146418fc9310e5b1462d8b7146bb28a3fb0d0e8d1862dccf899ee4260a9d13b7bc746198e5b8a32dda6ed54c448e913a28bb2a61216a28a9f20d525dc4d057c85bbdc7bc24a1a4e66aba19e8327c7faeea250cb784c1582bd)
(br 94
(k 7 10 0xa5a8aa93e4505525a9075dc2446d9e5b846eaaa97c85bd1d0f8485496f1128e8ebf5831315260a1209a8dc8c4d53f5ab3dfab124633d1719f0f7cb348ba7e22b1713360c1d3e2dc84982bb7f8f913ea91527e96f0922e4fe568e89b3f4cd41b059f05)
(k 8 15 0x40a0ac122666bc44e8b745844ddab715d40b4d831105d9869d849137885bb4d624451d0d38bbb4fd23a7ea2f0560a7c9a91a30ccf2dd23162ffae85dc7ca344de2126cd82857d26b727ecf7e8f741411751aecc3439357ba347b9fe21e2e698f7619175b843d553a2ecb713f45deec346d7467c7416b3f67bf622a91fa156f1246fd8f9172ac51dfacf88891bf45748fbf64709027d7d56618c11063daa53f117b855c4454c741ee91399114550669bb4418ab08388b3d6afd5899ac716a518b52744f99e5d96e4e846b3d6b5d16aed898cf8284fc63d1d9f1319e2ddda9dc5c54a770f0fe87a3646cc376c7d9af9))))
(br 146
(k 8 15 0x18e5e8d32dcbb31d230916a4c889946bb30ccd8b8cd63bc4126b75a882b1d3219e82ad449a22b748be41a67224e699de928f9e288884bdd8e2522d56f095e85ba8c8ba3e2dc4e68ed367c4df2c104fe52a913f94af60a3dc3358e0eef76196e512a30520a08ed453e48b0dee30cb766994439224d91619f5122ce641ad48b99e4f98e127076196ed38893b47d1123e5da64c11238f888a3f231564fcedee82b1c20a9f1067b6396e618b7499058e8f74153aa9848cf4a467aa45d96a4445acf45b986ed54a1c2de2e157111571f63c4c3489963b35e22a42ecb72f53a0ff41c451f5491f789833d0915b97649d8245c54b3e2227e67aa4c15e893b0447aee3f1304eaf58284c15f271)
(k 7 10 0xc13c469902102b7102d360c4444cf75a844e92b57888faed322d4d319e69c25629f132264cd78848dfa45ddaf76088520a83a127ea0cd358b1c444cd45562609291468999a9978851a6483858c8e3e146bb7f8853059e9b2de12bd0b72f448ad62627467ad4bd828c707f3bb0c3ba22b718e5ea659af9))))))))))
(br 92
(br 131
(br 89
(br 118
(k 8 14 0xc92bcbb1314455146879c651140ad450a1ec12228caa42129f648468a71863309232fd5789f2ac1273594c3d821bd0f2062326149a3c204409bde621e79a0526af0389034984a220ea4f2ee6207520527151263baee329f5a94128447ad484c3c2bde687c65531315e4652d30828656972edfa28484a230f126799771954a5424e3223d924d52b0f32ee328192d889b4fd11f8192d269194d527094bac4648c94b4ee3cca723e4543fcb68e57e2e79a7d42324f319287aac96a1e64ade5227c5b8752ec329fd3f2d07f4f83fa34975bc3e2223c5892d2ba5c4b91e25dfebb16f0f09ecfd514b62250a7e32cd)
(br 132
(k 8 14 0xbd4b4fd4851310f89a9c192fd4652625a970a2a5b7114a4368f418b84baf6234b12ea58c92329797a4cf225a87a5c57952934ac7c324fe22e5ec7e22798bd1a6205927f13546a5a5ea4e5e51c49cbc5e9353251957bce27150ff12f8ca4d0625e930795a91f24aa69fb510f31564a7c5796a64bce96464a4cb424c81869351e70d46d2c7ea324a65b211027f99218e5a954b897d444eea29f0eef387aec4989f8789327d9247c3688fc650b0d192fd21ebd17a64a565da5232437993173fe3e2ac6f1567109a8690d3fcd49b21eb7a3cb52e21eab28e64a5cff12e25b4742adda6b1)
(br 136
(k 8 15 0x972c482aec6990f2ec5597a9f3cc545db040da1b65a97a38b72bc5b93149c3e2a8b013e55d1cfe7921e4fb362a19ac98594b4548295687b0487aa52642cff0a920a7949abc82a7d772503251e4f9e44f9927f8a82f62a1fe4fd1e5a970979588f25d921f53ecd5886486346abc3351a0facd64a7cb1aa28a94b58d5f0f351969635452d66a5d7717087af5058a95260896a1e972f4549532a62b0549b0c42c974490b1d52921e52d5e4f9e5130678ac15263fc931fe49a5c398cd338968eb47067afcf42b8cf153c92f232afa96cda8a7d76b5069d1e8a34d620469d56e55b4c58d5f9ec3e421a73d2a44a61ac110d94c844595e2dda65a9531582823c7569adca5a0aab28ea9abe5bc3c3f87f46a7d9aa7)
(br 130
(br 148
(k 7 11 0x64c2c7f2c4bb2925ea1651d623f8f35da5c648fe494995dabc21af3ac8d33ce8e51c57bccdea724221a711fa86ac486c850a242868c943d86973c96a2552121e939770d6088d176fd0ea93a1e90c355293066d24de4850d3f9259f84788537a9c93958c351ca0d7c4ed4f598792d3f52133592b7)
(k 8 12 0x15227d9a6089f96cc427e8654c846986f5b8f25ac4f9454b4df1766885069d254ecd90ac4a09fa28aa93f48cb054e1fe5253e4c433c6526b53f457cfd8b89f5acb453b05773d28a93a5a19279a3c6095266976a79f8f38c8b70c92ecb14bcbc214ea5254e6f1623a976649fc29de66497620c931524350a6f3aabe430b0b533424d6a214a3cb4cd8ba049daa4498b723cff2d65a13e937e8a71fd9b4903ea5d0a66af6623f47e8a766a8422cb71e4a0a7cfa27dfa93067538fe0e23e9fc794faf434d0b3f6ca4fabe4315))
(k 8 13 0x216c14b42edfe79c547995e2ed3eb525a85a2a5dc5c25b175d8bb3ce174b087d1d8251cbb96ca4958c3879760a5a5e2ebb9685dc652960a544a68227cbb8b88b86118e82851e68b885a09b43caecd38aac41fd3e5d9e6858bb42c5dc5e3225c43d56a721eb794b3434d4e5592b43d6e29d8629c752ee165450b4ac28eaf509a6752329f2edfe0c1499769f03cd4519a088b58976972869ba1e0978fd0d378ca9de72111f968ff066a24b18fc5e32484499a7299592145c979fe0c68325e2f192628cad5764bc5d94d4f55158c5c9799a2a6aba5d6329176293151364f53e4bac452d3e4baee2e61c8592fd)))))
(br 105
(br 134
(k 8 13 0x23ca715e1872d8f8a79fc2c909625363eff063588b15794f172323de4257c53a66b714e7bb0e223352119b15049a2d2eb17f85ea3e5bac44459aa78b8ff25b3f23c47d2e5383cd451e57c645a8ab6688b2d4cd96c448f95e20aa79fc8616ad22294888a9c9541586031ac52f1f15e8fa9e2f2b15314ec308b29eb629ea6b794c3c3351f4489faaca54c5097b8a8aa4b54252623c127338abfc2c62a506431f4b9334a5211418aa124ac24aa09bd533f90a4c25c3692f41908505033384ac55e47c57a3e4f243051163ba565063ef70af90a1245ac54ef3)
(br 94
(k 7 11 0xcd3f8c28a96225def212422c47f24e2a18649cbe16256935bcc42dd422bc9712ea1908894acb798bf496a428a8fe45d624b456c551225a8aa256e4551f2428a9f55e25c45adcc37bc441f5138a893112978f8a4d1d1547c3f8f324e5e22dfe45d2b8fa5d6225e7d47def09)
(k 8 15 0x1ef2d0ad4b8f73b898c150f53a4c5596e57cafa1eab0a766c14fb110f34b887aacf353a8450850b2466a248883f59279a6c838f8fd50ac52e1fc41936b157888cc4a10fd2e8fd58c7d4e20a66885285629710a1627d27ecd88942a745c5c6092d24caf908b13dc449631716e6191f8bcadfa12657ac497a42f712e958af8bc7e12950f7429312568f498a757894d144bdef4d25f2b14f178f8a70ea53d242349fab6624ad1e932be0a1ee1ef3d50adc8f96e1095bab51e8921690883242adc3c8aa432b9e88ac155a9324221690a344ad26619767a21661a2f1f0e685a3d5a66a9e22a9)))
(br 93
(br 79
(br 100
(k 7 10 0x26ced3f4afa3e3fe5a9dc246199b1112d848c30c6932bdda42455a26b530c2ad6acd88cd41868f8895e1fac33bc5c84866ad4669f62276c0c3198630dfa20b2542455a0ac327a23ec3a8c5cee2653721)
(k 8 13 0xa1c45211328bc349a8a1c861a40dda14e619c4868a74695b50d5f3ec862244cc326aa1c4450e2298bb65aab03aa4dda26c7723ef744c89cb426d274b848ab2bf2f2bf133dc47903a1a6a3361b2d2c638d2e22b508d50e427689d926773cced84857cab9ad0cc30ababf3d2c4e3031572188c3ca38c31fa54936b54984cd9b2b45c66a5b0d888869e47d2a43b94e8d18699bf64305222828479e5da2347d44425c792c531a68e2ed9a91358caf0adb0cf3a89da77162619e6b1c7e2e2863ec46060da82a34388aa334da19b353b4c2ab095334ee9720647de64993622240ad4ed2f88b9e684d04ee79868f330d050ee53a34ab0fa1e70945c1e682c33ba5e4319))
(br 134
(k 8 12 0xc1498499e74b46877126a91274b5a88ca0aa9214828f24152a4650554a4d062a48d2127929ab530c54893a88a8aa4f21535146bce1e464a6a16950f39fa068baa442d2681905618cd425e67755a3c0eef38796a41485105619dd063dccd55a9c24c63a587b24e1e24222e638cd2c1dde70f4688583acfc637fa2f192167fa2f054183f25b0542c254be3d921424eef345c20a30a0c5f5484717d2a242953bd1d56af0f3908c325a8c857c860b0b079426322074790bcc4165629aa0c84cd414c6ff0f252e1209bb198cc39684198d5f17408559e72121245cc396934969864b62e1846384a1417d5621296c5cc6af4a8ed4250b212f3121a0a0a424c3968499e7091e72187d1c61c5cee97)
(k 8 13 0x5391f4b11e57a0c1a506119b1c7cc6425e64bd2161a5c878fd30e0a3b44bc25921fe8f8ff3ce124b51f61a5c415267f919415e64147ed1d56af908848ff96cc43198630dfa30e131f119324ae7998655c9155a3c82956af8ba54414b527642c61d0e228fa354e1e649c3d0514784a2e50ddaab578930ed9fa2e8d095bb526235e70f13f46a2f051e63cd1a1dcf61e40f3197693182a233f4ad26b51133ccee0bb05424ed9f9134162eab47aa40f649a0d921e6ed8793b50c3b6822565b47558b525f0910f979194a91943e427d061a2f21969178c9191218b8afa866397cb6131f4b91122709212b509341909446be4b89f8da7155cb416aa93885aabeab30e230f05ac45562558679889aac838bc651f03)))
(br 97
(br 83
(k 7 10 0x27d0d04b952ff86cdc23e774b91f23e50bcd5319084aa57a88c3c4f879aa66e2f4769531da86cfe5288aa61ef7079a1f213f57a1fa9f4887ea7d8244460827a0c5e9be7f312230d061419fa3f67a242fd4a6567991587a855305)
(k 8 14 0xb586a3c8484bc7c81952087cf52f1f4f90f5ec44f243d2d4244b52f0d4a84faf447c2e0a891525e884a2a88a7c7eaa4879114faf4f210f54a8420d0f548838aa7c8aa164c88b2a50d948859fb2d21b0f5ea5e424453746494c3c87aa52a2546096e4bc34859fabd1222b52b43d6ea92563f48390a7e0a9311e4b8b51e6974f8975483b927350a15b850c653ea913e3cd1f4b92f25a64c7cee16a8fcbd1f033c8a125647e064c5197e847a1a8f9de12972328790f4baa52aed10f42487c4420cc917a6197a3e2a53d87c8447de6485312a72987c352e0fd868fd90a5c3b511879214460aa90b59395223e8294796c3482c852e7712e8a9fa20a7ea5e42484869db414441d54249a230554a0d3ef7))
(br 91
(br 100
(k 6 10 0x1113f515127090c6ed1da25e12950ab3364a84857ac488a0a934fc8425c910fd4b502af588854495625ca127ce7170b1849fa2862a12a66ca43bc25db03)
(br 135
(k 7 11 0x206b1242f70f7548933de5690c1440c45a4e530d182549118a89592b434a6937bc942772b434bd21a5eca521828bd4ac559432188a9c254a6aa449af449c365244cab24a98a5654c4bcae1a93222737bc243992624c73508a142449c46563342c9628f142244a9334b3298182a54273151505528489d8a995bdc9594a4c4ac0e1aed)
(br 130
(k 8 13 0x8b1cc66c344a916399272112645d214699a0e64594e49c861aa909fc4c4fca7331162ae7e935e92527f334b499ca61a44e2e434a70a74d8a90febd21aaf29ccc2a67e3b9169390826d12bd04594c9b99c85170a14fd7a22d2512e7d90a4ec69122a0dea724af74ce7e29c2f59b33869331fa66ac5158b87314e2c537331ee8aa669390a7c17b1548952668cd8c8912a48b94e7bb35158887318c30a4e42ad03fd2e2549f4355f3358813e4bc8542737b88b142735389494f5f21a45653370fa29a5d272b)
(k 8 11 0xa73b49308b24c7354ab4242b1256f7848ad1da9f98856c0c3de12889db2b4785313e89047a2d5a4fac49386876a4c44503589da49ab632971523dc4ba4ca73b65629c3f94e485270d2527ea2a86bb45ea2e378c2255db2d4886122e57d1788bb425d62538972364baa5db194fa843b55e4445ec543c9ef0d206eda09174fd0396866c34ed0a9509295e9bc5497a818cd869fc96a122a5037681e62a530a62fa4c76c0e1aaf3a890a1240dda4b6229114e88b355aab))))
(br 73
(k 8 14 0x87c242aced87c448a90976cd48a915818a5c444fc564216a64a1f092826496787c466a4861648490c15fa266f3255031da8aa7e327d076c3d1925e79ad6063cc41c14ab21240ddb0f54a3c889923b44da6a64a7cbd2a6822d4ed1fb0996935212a9878849da9faa49aa4279a7d038cc7ca39fe85909485032064a825ce28a94d172d05f4592954d0445bcd5652c949367ea16f75a92107926ab14592a28254d2ba8bdd2154ca61e153290a5c96430b828970c241552832d48291f7fa769f1db0f296455099d90b20a710791be832199bce330d)
(br 88
(k 8 12 0x6489f87c845e99287c5443ca3aac4fa5d172d09f8b885a867d909150388c715888f327e43435ec142331740e5a32517193038abb44f9e626e96d1cf35591727c47d430e24dc0e8e79aac26e061f53ec9b68c91daf31333e88340e3e9f8cc241fe8bc854240c84a4297969218290327d9227e32fd085a164222c9b3c8f327c43e2a7e8f342a2c27cf33ca6d4213e631218cbcd2e48488a523fe82848978bcb479c3c85a430505d22e6d1853e4cd092672179c650642521075298fd52c96a831541830a132d0ba4a4e24dd0607470ed81c3c466122834790bcd570d)
(k 8 13 0x1171364588b799072116b110f65591108b99c850646422e0b2179c3486a2205d1bd07218299213e20d5627e1e27d927922e22c4fbf44fd0e43058a9fc418838689b2421d6224860a834f8c90a9949432866190c1406f54c860a22e1e21e8b30c35e61113cea28583ed1dfb210531293a8c283a394b4cc1864294d1de70d55bdc44e2a464c2282ab1564948fcd5e70f15a798a6c7d3f19549132234b16a4fcb4c92125a952424b52a4c3198b858e3287aa43184f89f849845093e7541885a671979d2c5591984a540a9456534743d5621f2979bde1a2847b22226e8296a1e9f3cc88a828794152de623e96d2d37253131fa96a568eab1064d88397a26c981bb446486c144162e4650585a0cde44c5e8b586953053d90d52c8685491b0d22e430f22e09f0d90c6486886d1c50a1b4b21a435174390c15e6a7))))))))
(br 137
(br 103
(br 83
(k 8 14 0x16a1fb116095e8316e4460a7eb4c609115a92b2b482a6d5e04f90a34a1156509a6c12ba3f48d34e72b516a3ce4616ec182a1e26e9fce50f69a1427f115260acd3bc348783f5093bc14419270f4891912287aaca16084f50d4551b0f09b42cfd40c148ac655e1e70b2aa79bf457a622627748a356a12960d5448abc465553ac4420c6ba3a1e810b746e6e2de7e18446e9285292cda39dda6f91055095623e88aac4f632a1608849f31f0f98ca84829fa4d63227f197ca4c418fd66a4f115aa7c878838290911b0f088a0d0b0557af410987af4af4691f13f115a89ea143047582cad0f27c5ea1a76bcd422bd362bd1910f465f2a11f21f331446362049144612b521a42488c6e567e86f16cc1938af8790921aaf3066e24af924b09143191129e925b2cc421a752dc467f054983e4de4fc50d1cef1b11ab723da6a9)
(br 59
(br 118
(k 7 10 0xa912240d826693754a84849fa54886b04cd2a66e40c9f2ee5aab1f22cf090919bbe66a3e50924711549550f69f25abb22298a45fab5126488609c56e285522a49ac3612285430af27cab24d83357cc3c296f95a9094b484c5d763e59a205112855319)
(br 132
(k 7 12 0x26cc107aaf136852a49fa8e95922bb10b4bd175d96554c644a55e8c886a3ebb24d5224d6f0f04890af92f5364f8489ac7d578bd5d435abc1d4df4954c144d4754893e2443daa4a527d76464fd26ea949ad4a3947216591533147d0d2787e99d1b328569298687554cdc7ed1cf6ab2b62dd1f3de962b491a529b0ba9192240abc48a52b79b8485321ed22af2ac214a93da6e8ed3)
(k 8 11 0x85b34c10bd69bf4558669833587a323dda6f90f34d529879a63de222a4c1091304a9a3b4df227e292d3a38d3222afaeaa497a7ea3b345ba5e34e1ea3b060b25060952f950850a1aaf828918df055d8f915f05030a8583190b286bf506112b71fa5b995565ac9b28e5693951cceab15a254a11fa915787ed1cad55adda7170c1948d3988a942c8ba571915ed38285493f317e8a94342dc0c24c1c4f648a7dfb470ab3f4d338c5c549a6f7888a3a1e304af9bcd48ba6f190ad9fc2c51e6248bf42849157b4df2b5)))
(br 71
(k 7 13 0xfd4b454a2f0522ef918254854ab56b110f345d6a60c640f2cd24a465daa90da2a8f215b030f98ca7c6eb50ab5d93ec193854ab56e7b0f93ce4e152ad9b8f97bc542d5f214982c5cf9429051523dd3eb588893ad416e4e5bc16063b5113e476a6d42910a95ba2e222305f2a113f305f288ad498a0650925182b54985b88c164e0937c952b51f2a17bcac14288cacad86911212912b552143374adf2d3)
(k 8 13 0x54c14294956987b50adc698d34a88bb4d2250abc609521eea94654249c2f55e2f4b754c260a2323ce962be6ef926e7baa56a9322e2648cbb5174684164f2524e7bbb51722f1950898a227c8f98c8fd4448f8912dbe4cf272227cbdd175aa7c4d4fd818af1fb051fab534df24d5191f2ab21a4548acbdf2af9b8c11fa912064092abb1829f25e1027ca443e5a67ea548ca84ceaf8b8932bc859a676a2210a57c5dfa9511155926508f357be4a1a7dee83079a1a1bc817ca646982ba14af7c87547c434eaaf54879c1495b4d7b0921a548af285f2ed9b876b04424ea56abc2f60a2bdf2849da915b9212f47c8a998888cb61aab10b4de1a7c8f926ea976a84d37b8bb0bd699fc96a722855f6b14223e50b04af418af1fda72f0750f2ad0d637ce4284d685578a11426f48ade2e9b))))
(br 91
(br 135
(k 7 12 0x3b9f4af8579f60622c7d86c14f9152598ab28ca93bc2422cb382a12b1256828117032f51249d05f31525286845ca5f2f7024c5591a7786ca6124ac42c360a2ac4541ecc1afcf60a2bf3d55a15f20c195a1b05091304a994860d5e7a8abe542253050a1548ab24298a359af90ab23653095ea9c4352d0a3ca61aaf84877252af03bca5828aa85f2057942a925a91304ee2a4c159ca606ed)
(br 123
(k 7 10 0x27ca72bc4795e9b1239c9224fa5615e812f49f4da84578bd434a72bc444fd8b94186a3e7256aac0fe45cfd4e2170d4ac88ab51ed3088b353e27a8b1029f1f29357833622848817ec5c8499a8abe51ec9)
(br 151
(k 7 11 0x54bb50b24c85c8c45dfa153191824ad5248cdddaa11394b5099b8235270940c498d650848af4af37be62a45c1d5464986f4da444995ead8592b45d032bc42863818b324d9b492845092b579bd63052063e4278a3284de57c5e1614635c5c84acc2cd1703588a128c3bb34af40dda4a4b0c1482882ca515252ed81a135f49b247c86f1fc2b6127ca2e6b166325f28f858849fb1710a3facd62d3)
(k 8 14 0x1928f09f23df21429f4ae0b150818cd59d0422d1f3382ac44151692c2c5e95614269cac55ab491a7df222cc128e85cfc244a9498b3436222a4b313d60a7d4227cad5ed7e0aa70c10eaa911eafa448ca7d4211e912b5563f4cd27c22df28f64bb4998a1608ab116509573d9f8ab13f9ea85fa1220dea32cd522ae673f3060a2ad2984856c444f6ae6f043692770fea11211c4ff119ecfda623c4ce069f146599bc1ae8eaf15ea10af24499cb499b360a0d6af848a12669f23c35abdfac90b3166a74288514e2b6bf11284fe57b4d6255d2d14da490941469ab4c9b08849fb4907f598913b91f2d2727c9faa1b8cfc3791e21a753b8d32b47e9053f48b9cb24d6af858a92bc6095248a844895aab21240d224b5036689157b25db17))))
(br 87
(br 123
(k 7 12 0x4f9e7231e70f10d22af922a79c8479a9e7a22294bb5154342aca73d5488493d4b6231715650c843cd56123155a879cf542f913e559e70d4dd7c90911243234f92108d3b8a0a7d06459295ac35e7431f245c22e859ebe5920b19c97717969114545dcb42868ea1c848a91758ce457e2229e42455f33d91bf44b6421dd2322b377c93715b2d86847cb62f0b)
(br 139
(k 8 13 0x47a44ad13996919a6891aa93d2d5f21be0a869d4157409ada6204a915d5a8a9a294790be41a69121739518d342d19abc2450854922f99ebf4de424fd2127e8deb527b1979a9c7e9e63cc4f5666f1669f8c947445230813ea1a599be0a2127ebcc1e48fa44fd4d9bc4d91a9e848cf5fa9f6483f4ce9511a4a9dc444f99e8f93f5058ca3d56bb2328689e90d69853a1a6f85ce52d8290b23e1b6aa86a6c4e5554a9395e92b86b4d19848bb1426989b1765355881a2c9f64c442867b2127a2acd3326ce1bcab0d6c945831b4ca750ce434ca79ec65fab10ab81850956a914255b0494ad4fd7c92d2a45da46fd888478754d89ab04eeab1e681ad426a9b4892d246c2c98492d25aa688322d63091e64b5335dbf632ed)
(k 8 13 0x3f4f33e4559a61db0327c499dab364894c0c2cda7092523b67a2d66af913e819f2fd33d1c132572c5217e86b126b325e91a169b216ad8492910328f0d4d95b09768a12ac8ab245596a3b5929b1925aab5f33707ca43093a90913e3f5e6c92ad764bc1ed53231f30b13e6490d2a4a0c0e8eab3cdda770fd2f43b95b0d0def991837a84b510937b4e163e52379a9c2b5f21f294a2b35105436528aa12a922b19498799f2828f34164a51e12775d88cc256216686c24f9103948b31353bc36120ef357ca34156f9282246ab093baa4849768a95319769351f282aa4849f22350528552424f937c8c908b59a90d3e521468949da869dcad548b3484f98cbcd4f0f)))
(br 83
(k 8 13 0xab48df2f71528689e840a3e33177ccfc3ce1a262f7305f30f105102f99f855cfcee1e65593eb57bd244f8ab91f5f2d44793eab8bc448693f455f222e812a49f8490d3e49f24286bce1e112568eef90669f55879aa4799570d246858f67987755be4426460ce2e559e69f5ac7c1429f60a12424fd29288c1455e16285da3f623199f90b3cc1fa7c9433d0ea8927b4160aac3f5563e5e622efd182f39ead63e46c2d4c17ca0a9f2324168e46ebeab1122d44d526c19e93d8cbce1eb310f3ba3e3e50d2cc48905424fd10248be50b4903ad350d84859ce5217ec7e2e2af17077a68b326410339abc5dfa56c7e16434f90ff171671f1578688cca53d7cc3d56d3)
(k 8 13 0x818ed609053b65b270cd304b57ca0a8490925b19769dc4b47ca0a799dd763e63e4b4678a83363660be44d4ef090cd3bc65dab30fd42464a3282a5acd5887eb24cd23240e1240e5ab5305da14dafc24f918296bf426cb3338648f3232ad1e1da8d212c92d47f110d62324665a6b199570308c9fb3d3b48c92cf3a583e4fd8f9da6d23e76d26464451f55c608c13f5134912d56775dc5c3cc79c8c92aad0f5482d65b0b86864c2c5a8fd64bcc1de829186fa99fa85aadf20851467737ad4859fac91da7ca22859394f52d7eaae2e5051748c919417996c9322f1123e8891f4456a2228d25a88bf5926b1091e6ed264b61e65b24d115aa6c879560ab98a5aeda987e9db4d2ae461fac91527ec8cab8b92343de6774f88ba16a3086a22ad51ceeab0ab7c81d556222ab56c34f985a3da6f7)))))
(br 143
(br 83
(br 140
(k 8 14 0x11713e59c5425de64f87120576fd22e3b96648d174f9e6b50b345d0645d5a3fd175d91b4faa43e4814f839a4c5aa048579b041edfe2bc2055e85141469a6a906995f413b88312d669729a25cb5a0e762a4bb12f1b12e41abc206ced3126c1a093c419825d840926a9698774b9ade721212598799b48493979a15a620c7ebcd5eb10c3106ff16a4188f69bcc858419a7677993c20cae37cfc16a6b20cd39c8bb1639caa2a6a0dfa58d4d84c5d02097618f369d9c859873f1a661c5d52284833cc3d88b9e68137aec4986f3f49379b4c4b8ad3cda6c33b9392ec90a725dc2c58c2ad7d5541976ff02ba0c6f1213f4ee812a9494dd52f359a8c2b48355867a4d5212630506cf34cee24cab59861284889fe550da44b0459c6d3ecd)
(k 8 13 0x2f46993d171564696a698ec9fa2e305025ea0c55a7c3ce1e6996ab3186799665450b1e6fd418fd282c1282cd558fd9193b48ccf11af38783069691bf4cd286f72162edfaa35a891a768b906fd13b9093921582f3699dc5d9e6468cd558f728ccd5a92315651c5c7b8519ee779494190bcda69b1fa2bd626689330ccf48e1e4a4f31e6f71114f94133d26cd5a858c5cc333c3dcb19495515294d0642f369cac90851c268224284d55414b8f74851a244cd558cd0aaaa4aa9dde721425a612634d02a3081a69517ca22f709327cab88b356aad))
(br 103
(br 59
(k 7 10 0x1428518676aa45092334e22b51a67696ac10a9a8a22608a1544c14456a10f60ce5da7925a1846997751233117e88cd9c8b9da61a8491c455248c4dd868bc650f1e6d360a54948f31f32d34cb5a2f19a8896aad0f34d196084b926b588b34879a6252ab232c12bc8ca5d321531934c968f33fe3269a5d8634c56a5c9ba1e69ca61321)
(k 8 15 0x15e2d49eb04cd15caf418a90c14a96266cfd1e079409425892990abcc12128514237aa479932cd4dcdc1f288ad4d33a8d32d55a1db191f2b54f861cb49491166ad46096a254b15d93312688ad59b1934d1f270fd304579a6b12af3d41820e323364619a4519a6f69d5d362a4c11526084fa0cf33d2c4318e6cd47c5c5463269858cb42dc65761a7112c55a2ec9f21290a4669cac5d93e89117425763b5094fc642d6224256290ab4d62c4484e2425a72b246698fa0ab21619da3356b3d2224249990ab45a8ed3c857bf52a26436c25622d59a424c3266431941855c8f9e99b17243093b53697))
(br 87
(k 8 14 0x2ac26d46b505aa44d64ccb53b5068c90b3fc7fce481d1d36232468ff6996a93569391acb31fe87c647fa8e234d32d5229b0a35a9a6ad2bcdc9ca5a9087fa8ea35a884c8c46bcc9092aab5d8a91325595d79b048c90b216a35a8c155ce450c7ba591951c25da77141426322cc466825a9ae7a1ac59c6c59bce42223233cc9d9567f9e650c8cbce43410d6992864aa43095d87b0919ccf42467284a55da099424e27e9a72b1327689dbfd2384c643fd2384891769e69b58a5c768ed4a84192e5aaccd39e88ca0c4b8914db4d6212a631194a8839eaac2aca125cc6b1478a39da48d773d232b17984da7a569fc26d6a42632ed0f32853627e32b151c5c51a360c71b4d895a4c88a7e7626431a848892ba0ad5fe09b558ab41a3c4da5aa38b8ad9dc76879378f95aa6c1da8d106a93bc3de6f7)
(br 123
(k 6 9 0x9f45c47bfca189b7987755d052d13e50c46a827779c3c4f87f9122d55a9f16a2252ef3419431ff3722f2d1e646cf3a88972d687413bb0c0eeff2c71751888aac31bfd1e4a43ba53410de5aa3de6d3)
(k 8 13 0x8ba0c20d4624d9ab50569dca151b0c28d6a16ac31578c9be2ebb2128c8c6598912b64e2b4232b59ca12669d4f33bb4c08951a42774892141849963190f28493d4ae5a22479a4c84ac632835990933484c8c485321f271256b38bcb4167515199a55c66c5cf245e5a84c6576424c345c449635509b8b893224ee910fa1de12444b18bab41dcb190bcda603ba8ea2f90eef307749a47092124660625656c32363b55661846cf4a0a241e68276c65e6b387a5c5a982424913052a909171dc49ad4465212aa12975190f1ff1912b4646b1e691a6c9b1708d22f1926a5c1e4c10df21335e62d4ab213230f23052a5199b198b9dd762d45ac9c5199a424cd3b4f3879dc335212a8f22772b8483cbcc66a423ca12ff8ca5c6099a1fa76d2d6a27a5199af94265a0791e6c19e88325d46669dca18cc5d669f)))))
(br 149
(br 103
(br 65
(k 7 12 0x117969099ba5c213578796a4847cc3c668a76084f9dc94a9c9790c168671121578a1c850a4142eea2f75a890a0a7720af760a34484f76099a3fd1796853c85099188b94e851ee8b88553b041dd1653b360a9b1093b4ee2bd153354e3b5094b8b1273058bc64538a6a5e2e7b92920a7bce4849ee8525ccdab9294ed1e21266d5c84a429715d334ef3f05ad5d2655d429dbdde6d3)
(br 83
(k 7 13 0x2d479b052327643d23578852a4f3509092464ee32f34bc844bac4508a1142934456acd088c6e4211b14237cfecb2111b99a464bc4552214a912697668f32629315f54c456a2142667b42a8449a22b56084d91b21222b530460a225964294aa55f052ae8889dbce424256224d116693f16a5499a2668560d5c22c779fc460ad3)
(br 59
(k 8 12 0x60abc55caf60a42a924676a12792124c55240c91aec466124dd86a99089320a9189b9bbcc87a7c55e46424ed87aed828d1daae89b4c89b66879d452145ced5d55224248ea2a945c908f394d755ea12062a4af828936686324deeb520a968c33b488d744a9ef5154857c14f75a8632235d45c82bcd9a848f32644dde6c313b8cc2642970cd4252179882a4266c946099a82d767e2dc93879054f62e10979a6c79a4deed3)
(k 8 13 0x4dd172432324a222798b8bb2ba5db042bcbd7baa4df052ae414a3a522a5e7377b8c12156ea10857980df5794a9af37b837d5e2ed30ed3d8ed3c97626f331153cbb451d5e5ec25e6970bb3dd822228bb344fb040f737a4d0360a22a9828792545ba2f053dc4ddee8bb3482a2e5b894cddeea9508889e48bc142627ca225b93a2ecd25a2a66ef75a8b70ad82c9c54df2266a1949e69dbdda64b51130d0325a818cd1e52d34e22ad050d45099b85466ea17bbcd2e8f))))
(br 123
(k 7 12 0x21e4146396a7cff2ae28282a1f3b14d5a93182bfd1e9313b4186309647a0e2e20c20d1ea198dfe43c8788f26cfd5abe451d53051fa43cb547bfd26504909574d9291072154c15e6af15e45cff4b8af0e63fcc7330c12d92e938289d9cc609423ca4ca787adc47a2e1429da3de61bc9dc3c28652215099da3d6ed3)
(k 8 13 0x14e5dbe4af9625d81bd82a799c148cbb458834d6282d5d4e4eca14441632d2866609758cb44692f11162a1afadd1e29c5098c285627330c668ed5a8b13b52eb3222bb4f8256468ca0abb0de508631194dbcd2e2ae633cd0629da6b157c5c166b7589da2cc7690561a5caf0851e4a9212b31de522c5dab7499032cc8b917a8903769dc3793e1be2eaf1055989f9da46618b38ba5d76153052c4cd0c1668c10d35bca60b570b734d626682a4d34996f2982ced4f0f1fa46457a84970ea5e89779976421533f09ece62290abc88b060a284b76683ca124d9fa3f479425e69723290a1214ea125dfa45ca71e6974dabc5090922c45acd2eb7589032cc1270f3c92e50addda043d2da89fab3bfa5c1ad055791941622a721e828a8b34795a8af4462e414cd5383da0d0330cb34ba3d76ff)))
(br 155
(br 103
(br 65
(k 8 13 0x23c9092a7b8f3142a758a2c4a5179ca2a790f750962851ee30845e7319425022143dd0b394554226d0927319588ff48c3b9ec7bd0e42af07940879c65422172d0818cce60a24af90ee56cc455cee1dcc250ca5157bad4579368c87ca1479ce67a9088596a4f45c48e868c9dca78289b1dc278ef2925357126d37bb047e88116a3ca867a233391372d828142f33b9a729287157b8fd0c64b5153f5168bca496c644655e428795ec256213b7e877b5bfc2f6aaa1c8c2f4c61425ea6d194590934c368f3513bbce42971294850a4994226ca75e8a1102932f4a79f92329c7b88134c714b8ff48d4f3d464859e617af391a6d164d4d346469ca450a321ef2992c2c90bfceecd)
(k 8 12 0x142b534c3b8cd50a323d909465fe2941dea28caa45a99aa169bcc0f749ad479a12d34089720a69aa47bad469b366233562ad0ff90a0a242a10af9cc1552273055a99a6990520a66a4cc30cd3bb4e1e035a5e42829dc34c8ca36424641c5fa608d390cf4d63f51934d628b7992120a23642af20a23642a90934b9a6cd20a66ad55aa7054a85fe2a449b360a0a645bfda6242850f31520a4cced45d42a909382b368e3342bcbd298ed424c6971097fa2ed356837c843c90ac10bd1dcde45b3442a3490931117214250a48d21163095ea5c90a4a9f8f7242a73b891af516d310a215823dd212427bc948b3b55213237a2c7766a85e69b))
(br 87
(k 8 13 0x11740c7facc54a5284a42771523ca522c61290a6c55a16204a108a9e5366996eb18b824a99a84d390a6c8a9da85c65ff391ee8b890bfd17538a73b47fbdcee2c4a32dc8ac941bd465b9db3946c92a124567290bfc51d56858a324c637fbdd36911159e8b184853bf6423b63224b554e4769631921627a6f5389b46562a38b94742c484c6ff7ba0c2de528b9473fd17419473fd1753853bfca39217fa4d6612aed1fef73b8b320cb112159a12254b176a4c2c4a37fa2ea78cc3c3c8ff45d4645e1616aa34154e2544094b849e5da09384bfdee08d53bfe42ad)
(br 91
(k 7 12 0x10b14f0520a42a5a5e9a650c5c1e4a950885acda6ff0fe84d1c4f5153f9da4496212614d433d1a650e0a77538852f4a120a4b8933b542ff4da44559a6105549a666a9e7e2a296c2d153b4b145d1e1528d0b14da5cd37fab4368519d47f11222562769b5664ec9d9b54f0f)
(k 8 12 0x831153b4833f820e522c4798cbcd26b3242828609da9507585a8d054780935ece62a3cd1758a0c4e55a3a8499e43a8fe49a8ccd8aa3da641410258ce4ea79849c65073d1da589263b5e610b24e5a90cf43cd271941a5d66ff1e63fcfe2ac2bc2c4989394bcca68ad9d875498c679bfd1e12e3bd0cf361bdc3b8ad1fe777b84fe0a45cff1e71950aa47b83dd0a3cd52a1415fe77a49093dc4b942a31057fa1e285eea95e8379173f1fc8ca7a833cc5096a848772433d465062733d27a8cc85e6ff146669da2c4cd4151255d3b182f39e828d323cd073b8cc3d662c4cd19b3f4ec55986859e6f70579da2e1ee770b1484af3b79c3da6a7))))
(br 89
(k 8 13 0x1294550b51c8aa7cbb0890f35acf4419770513f5d9e719538b51e7191065d9e73d57866a7ab51f25d9632d16a6698288c145397676c653f1722e938939d5a64c5394852782812ef35389f5bcec214af5dc5c25d3e5dc9e320759e99a1d61613e9758cb50519a25d6220e167688349d4f19a1bfc5ba8e30c66bfc4b5f2b73f83fa5c82a12b758892addda1053b92c82d4d3b1094bbcd760ed263159d97a89079d5c799073b9893b90cf43ce7a0d33b284af8a9db195385199aa70f9415268b890a35e6bb3b4212769dd3e1e72929658c252e41449b3469ac54e3e5295ba2451de6829f23ccb79484f9e6bb1fe485e694a5ca72beb7a08544a941cc45bca62e76cf43fcf3aba1215f3d3341beae79aec96ac62e22b2976c66b70f)
(br 161
(br 83
(k 8 12 0x4452127290a233f8dc14588b1336aa2622d622fd079a5cee4d95b21a3c8c2b632829052469f2b59f271e63cca489f88b0caf93e56ade0af7088c9e0a554f39188895ead27c58bcc414b157a0e32ff15e48422a4d98a428b9d8668f390b3c13de651d44f73b47c883988a0bce433d3b8b733c22cd219af942426977313bcec66af512212988f3909dc2428d20d52bd04191af390abd5a1465899b3b0b179abe330f)
(k 8 12 0x10b155abc8cb71627684455691a7c4f90a81aeca6ab59f271da4b8182a176c9c97618ed30c61a8456a5d055b8ad20c418b156a5d9eff058ade2a2bc212914a962b7769512aeed0ee81c9c9198679a5d770f1fe216bba587115a5dc2e5a0df0b1e67fabc4455ab70de4b906cf828f31feaf0e6b787bdc9196e24b0524a76c8e8e2468cbb4b10ee20b334bb3c849dab77f8af16e679fe2dc5aabccf85cb442cff5786f13957a2c6099a9f5b8418f337ccc334c1379072567c15ee9b))
(k 8 12 0x3342de2ef71175199a505eeb5066939afcfe3616f3346dee2be5bc85fe3051114666cc433623338b888a241f29cb06673d1526696aad93c140eead8d93f16e79ccdee1dc9e9053ba444860a23e2267ab64ed3162668b1336161526699ead2ec82a7e4e20c2d4975693e799073b0c161c9dfe2d45d9e6fd183052c430d1e4fd2755cde57a8c3ba221bc775d93ecd8bc6493a42949093357a0b751ca4518d379c86760b1458cd28cef2950466af42d48d416622dd0533445ac6533b44834df32722e79cc4519a6146c134d6e79ca47f8d379c867a24b0920a34e765ecc48293b79c855a19a6785ba8e2e79d5c2dd4611685146699b56266cee330f))))))))
(br 89
(br 134
(br 88
(br 135
(k 8 13 0x45ca7264a8aa48b9da45ced959170d2ed329050fa66d05170caed44ce45688725d072dc3887183aa68225d323cca94ac4c95307538b7285db2114e7981fd8266893549a6a783853b347d12b45c0c53c1d6f291fe24e6e8392e24d5b5b84b58266d6cbb8b915242852a5da23ec13354f1912d8b89f8394341d2e4aca9c1c51d0755d0c3289543aa51960856912839fd7a276a76992951c06d538ff37698f33b4b44ba4d6f09)
(br 127
(k 7 12 0x117133213348a8fd26e3f0916e66a5aa108722e53a7d9a15749a1c4ee0ea19e688b1c4998e4388b4fd4ecd4191716e8b0d2790bba9c245385dd448fcb62ecd4bc648ca5a41c3cd1e4206537aed522429c91154d1d9a13f471766f60c149084396f3747e728485190f3b41884af53b31c26e9da5cd250add5a49c4648bce541426ae45d099dc7d3ed3)
(br 131
(k 8 13 0x45c45e5a0b73ce828bcb58e66a8414ecd948a790894a23179683fa3ec728e4f9e65463ac1a0aac3ccbb9485bca434a9c3793e99909214455213e4c953314444c8de27e831bc6953ca5822428893f94a9d9b0507f5b8b723b0b5391112d4fd07298bb4c334ad5b93f18266c74de24c8ba0c45d764b59a970c18e9e6a78f842c5c79977153f420d76a908524cfa42d175d8ba9f48ba163ac123a2ee2ecd478bb08553b341bc3350aa79e91d3363ec14fc6423c9f2771f30830c7c8fcb52e31c8f1829f04bc66771f55852c7da709)
(k 8 11 0x652828960aac13e8eaac55bcd831915647616d3212669116981bda68287d8cb0506304a1465e63f43cb3469a0ac125a1471f69c24668cd8fc653f1720a69847582475524459b0553888c14a127e3fb4c668d384ab43349cb060a8c895b4e129f8badc22484ab66e93881927211e66145c9595b27af9171e685a4e8bc6485a2e42d1793c151e1128c95a1fde6ab07f79a842a4cd4990b2588c9952b29e4e88c142b616d39f88ba843b6164462f19216d322222289465064263a1db0956aae3ec7))))
(br 96
(br 93
(k 7 11 0x22285a9d2712a24d0b41c1cff15e2bd2a10ea712aaf41c5c1069929e0e28e88a7c579be2e1126f7fc143b50e079214bdada1dfe24a4c929464fa768611961287119adc5d5e2243fe4a2335b8b9e492898d6e2e7691751d0784a353e1db3b1bd4f0f)
(br 118
(k 7 11 0x14ef307128489242c78f94b8393d31d0723e63bce6eab1399b94629d178993f47c8fb1c79abc848f98f90983a7e96b51174184ae27093fd1f4fb4c47d2b7c91f4ae122dcf394853dd43ebe444ce67a13957a068f994a111f9c95b13f1f84a25460a953bccf911295c26261dc870a149adc429520d2a950a9e430f)
(br 83
(k 8 15 0x296b511e578df0522e93a0e8faac8fb4c23d3d44d05069ca4ca9e9124de32a38b83b8a19e91344aac85ad4d311d9ea4223a84c5d0b5199b198f919224a90e654cfc42d0f4b0d394a1721088a14992a6628c9479490b90c14859195591961b360e8320a11182a25193e62e24f050e63350b19838a1264892d484b4c8ea2290a7a25442a848966c663e9f0de10eab2d457c662e29654c860e7f8379273d27a1127fa0aac9cad43f4854e67a90c663ef30852a5398287d335f25e4f94e4155271979841e7655d07a3a1c3360e41e8eab20ec311e465272a60e9315b8e8da4ee0eb726a56c30e6f4b8c8871bc379429354bce5213e46d0749cec7cb0c4f5f283d1c4e4fe8c92154bce3f0f)
(k 7 11 0x24e4193f79b1c2bde62d4c34842bf3f545530541c1c3c92a8283e8e28ca1c54c1d5e1b507494c311346c256f0f0c7558c729647633074193d46484a5307878509dc5ac9c84c1d3e0875088cabcfa66d04232af9ead5e63fc6192688a26c71fe2acd38ba2230c254a38ec5c8bb36321a71784a7d131f10745e3241c47a246f829a645c47c1d06045cdea13f8ae96b3f49b1de70b))))
(br 80
(br 124
(k 8 14 0x579a70b2165b9a6a703fc9945d8e798f84c9e434e2eaf3fe172d24e2831b226af8f91f2bca71a6b78782bd871f15f0b029abcd2a79caa41e693878a70ad43cf329a24639274b44ca38f8ad29c8ba3eaf3fe1643ddab52522bcff85896a5c96a0c9f2bc89b1c8ca9e3efd0c72be3e50c3c95f1f4ae1e43c8fcb4d31e6af13e5790f5b9e6960538b986972bc579a6a71a6b79e834d0eff2bc69a9cb75192747c5bc3e2715)
(br 140
(k 8 13 0x10761abc61bfc8badc93a2e7f87fc2e6e31c66a7e3e3fd0b13e19ac34b861c44ff63c7d068907ea2a4863ec71fecda087ea5c63b347fa1e237418faa5863ccff41c7fa3ec75aa4c878977f96e4dcb78a90f3fd0727e7f89387add5222e839fe4de1e875abb445e7a20eff1e71f27e3ce3f0b1e6879feed9092942c4595e9e946ff15e63946f38a91f4ac8fa0e8b93f155fe830af6196f1d43c3fd0f0af156431f61bcd5247d2911f90a7aff14620c9f9ec5c4f5fe25e3ef37e883a1ca34156a47c8385524cab30d0b8f88f8939d955fe831ff0f0c222a493988920f3d42a7d9aa7)
(k 7 12 0x3cc938c3839a70b0c72de4a3fc8aa3ec72de8227f0747c5bc3cff61a4c30cb74a50b839274ac94c1e0a20ec32de1e1d50543dfe2bc8783bd663ec379a9c25ca78796eed0a93f5073fc8b8b53360f2953857c1c69bfe167681264f9e4afa5ad445ca7559fe4fb4e3f11)))
(br 84
(br 136
(k 7 11 0x83c7c3360e6391719b07478126a721855b1cf34b8f853b35feb51da31c76adc21d6a41d06a79f9071da5dc5d5e1070b27abb7f8a73b421cff5aa2ebb0ab25c834a90ec30c34987520d4ecd8fc64838af3fc839fe83539271270745c5abfd770507fad61620e870eab7539dad3)
(br 144
(k 7 12 0x42c929869329c1e71512679a9cedaf8a71e6bb1a70b1a6ed9fb1c5393f34ca72ecee0c337d7c54529829573f4987f81c1c768c39b882bcc30e0a69c2e0eaf0a7858af29de61dac755876c2da71f256418933b55a256234779da6eed799761bca78289ba3eed69bfc4595e21c970569c4feb7769071e68db341c5dab74983ce8e28e46bce0eaf5d841d867f9e6af0854256e79cec4a58679c7d4f0f)
(br 140
(k 8 14 0x6f61adc8ba0eaf23a98bfc638f383a1e7f9171175b98f3f23aff8588f0cd61a5cc78fa24938f320e0e3361e3cd3f0839fc1cff85879c1cff19b0f8a840ad4a8b0d0927a3fd9b418fa4c23e9731d061466110e8156843c8ba3e7fa1f093ba7a8738841d0f3fd261b55f514abb443d0e13f9da0c79c3d2620e56e2f3d414505319ea0a877f8f31178fd2d05638ff3b4849db0712a11e81185071757aec5460a9ea3e20d9a28c1d526cd308bb41434a3ea3409053344998487926812963fc8751887a728dd059b1f0b7879fe42887335273144861c7c438de7fabc9316e42927314a9173cc79c3c0cd9fc5d278e976799ff4920e8ba4e20d2b41e7e3cdfe1a6873361f3b0878790722b0fa5a7a3ce0aaf21230eb25a92a2ed1d9e8c31069366c7ce2a7)
(k 7 11 0x89a362ee4ec72624788f9dc5c69bfc4c54e3b4bb29e762ae5b9e75146d270f0505767187abc4e4f3a0866a97510a752c4494ecda8a37415a866c6c4ad4b61abc2bca761d461f1f113638ed83844e82c78f907226c72964ed4b44ca3a0c7cff5a8ff22e7fc7da615e41e3e438f35d98424cbb3c9c428dda12b50d86878fd0453a3e505da10e79a9c4a8f2af5dd2c24ced5bc4e1f09))))
(br 124
(k 8 14 0x27ca599a8988aab4bb93b1c53906798bb2b4fe19aad1da88ad51e454bb1a6cd4fc5c19a97968cd8c8cd1468999ab553911222830875aaec3c8b58999aad63c7c7e82166297969a650456851d455741c6441a82b534d9aff0618aa121a6a752d6a44d372b72d2f42deb6898852d4cd5385aa9c9712ecd8fd7c4f6b629d9a898b513e4b94ecda1946335e683a08cd2d434d9a5aa9c6696a2274784aee630f042aee1e0b5478f2c722eaf08caeeda849da1c55e17661176499e58f1f052d448fc253111f849c5770fa582bd1f63ad42ee630f8982172d98a1431d0f98ad60a9907f0b553a3c415195d8d376a7c34e16539da3cc8ca3d76af8b84b91729d771915e53ad63e0bb8c9a73d0834dd6a69b35fe15b1510a2b7173c8f31e615b4743d0e12bb14e11b5b08b9dea3195d8a344ddab50fe498b545d768fb361e81)
(k 7 11 0x12f073fd0f0ff90b1c4b87fc858e28cac9469731d131f08ca5d4b838a38b913639ff150891c61e18e51c7e32a70712563246642ed0f38388fd2d138b9fe13e47a3f1707143c1cff5a89fc1c57c5c485fe8bc7e3211245d473fe628d0ff45d1e44de63ce86839c43ce0e2bd1f53c661ebb))))))
(br 140
(br 83
(br 80
(k 7 13 0x28a5923ea923f4913d3b4b21bc9319aed54cfc4fe167fc8447d0549c76a3efda48af3fd1f23efd8b837a5494aa2254c2fd2d49ea0a1cc6f4ab045582ca0c89254decd1061cd6e498498c34193c431ccdea99fc744f4ed7893d3b62a8b8af3fd1f90bcc335864f461b3622186a915f61b35da90c3c4a9494fd171fe88cf498bb50a5a88ebf4445174a91d3ce9290cf5829f)
(k 8 14 0x21c76c5d7114b8baec43c3c1ad3a4a96af316a4e9492767a54d174445a93b49898bb4a91721f352534922f1f66a247688b9e67fa357615ebb44c859551947d8fc842bd769578a645a93f47d1225cd30976196e379cc4b8cd41a2449ad63a0cd88adc76a3e0df3d24c0ecdeaf446a6c387840a224d51716b3f76a1c41bfd7652ca5c5c1dddb49485e6a91a63fc54cec1573b7e91f84c747fbcd8e08b12e55a3c898ea1e691fe2263a3b61e45c891953d11232bb53e8566ac422249a3c1dc5aa4e3b3f1faaf26b0f948888b557c761612a9d0ab4250a4992b1d1294ee2e8ebf40de893b93588b363e5243cde28513e525178f96b58e7e4d55387c445a8deaf09fa244490a5d1f506224429f5561e67d5aa4e7ac1))
(br 118
(br 164
(k 8 13 0x4baec1de1214b848bb9f8bb3fea2773885aaec892b50220e22a9038ad5fa226818a99a12666cfd155485a9947d2542a4cd3b92671a8b240bb9ea165a13a932d28547e2a20c8fc555212e692d285668ab1fe4790a49a3e4bd769784ac49fa3e579fe52d3f47d3e4fc3fcee57cdd1f56858b1de610e49a3caf276ff2969f5dbc42bd52115aca1c429529512d4288ed45532f6182b4739faa43fe3a9d5b82752d8fa5c22f2d35a7d9aa1)
(br 154
(k 7 11 0xbb07115e618a8418e28709f5d94157c4c958499ac922a42489c5502a0aa4649761865a4ec27d768525e7f8978790f4fa4e1225c4792e4fa159ab10b1334c39fa964fa1e255e64942a50e669c44793f7f93b52d2657a5576f1)
(k 8 15 0x1251c4951115892aad16292835a14933892ac916a4e94210a30b247889ba048f9c592b50b56492578aed0e09342d5ec919285aee262848326e41b1c215921cd06bb588c90c920cab478834fac44fa859a2bc8910a175268f9c49ecdc15c9315abb4399b2522242d5f135489692642aec5499a498bb19ac942a3c5489344adc3788f1926f428f13fd26c719a5da7c1768720c6f5494278abd2b3f031e3e57d2cd68996266888d44da1ac4b93eb1408fd15f094a8851e223c9f66c942ee7e4f94b57c4c4b842b1cde1bc97192854789ea153e57a56ae27ef142433509544af648a6a15626d1622d48564896a7d76811421926f109589928f27d0a57a54ca09720e76b10c97e96a4fd5154cf49da6e1429596b35ff17)))
(br 93
(k 8 13 0x44c830ff2bdfac915ec112f578c93c53e0af978e3494b84792e42bfd062bc7fbf68299088a3cff08e4191146abd5227e8d25e9fa0c7fa430560846aa496b044fb359210eaf27c9aa76f3276ff78c9424c49a3c7e8e227aa8c455a87548f33fc9319a8f0a8cbe92972924fd251fa719d9e67fa1c898a4d44e29f64847e929a9299fa1c9fc2c4950e89bccff78ad423e954f9490ee57a93514542be1e5252e9f10687858d252e939793b2932f15e97c55e64fc2c5064acedff0911e22281cf51f4f83c66a64a228f2bc4099257a223267a3c48d0e24ab25118fa7e96276691fec7069398875aa3caf4185899452c7e4450a8907fa64c95a81fa1cff44a0c264b14089ecedfe19ab188854676fd16309649c47f8ff448af4f51f4fa552f17)
(br 133
(k 7 9 0x26f494ec2969313b4990cbc568b78e8a92d4cd648c92d6773f0ba50849c75822a4c14552118290a4d92af1fe8fa3a324c3968c915266ab433506c39fc444fd8613243bfca4a2e8f126af5684eabde6f1)
(br 143
(k 8 14 0x609927d2121568f27cfab10d32ad1e0fc854b9927983352e854fa2425c9f358f12a4f26691722e61cf454a6b2f0fd648c95a9524d582873351230d0949842c5c8ba5f0958860a7c4b99a1a6af126975693e9d13e648874bd5a45cc32d67a1931730d9a8922e84ac6927118230cba2932f182789533d5a850b0c2bd6a4f9ac30d425d3353a183410c725cba4fc5c1853f0958813d8266a7c1fac98ba6a19ab5424c3a4a5c559fe2ac578b8cd61b1d128304fbf58227c49c744493b116187327c4b8ad12f1d398c14fac4648de34864a5c3392e9f42a262e45d2f09f8b8c14bd3b8e9848b92f49a361295)
(k 8 12 0x7d49b05213f4668ff4b89dbfc6f5b8c133481dbd1e1fa97304cd4fc5c7996e474f32b88e9e66f186af3585b86496f037ed0416e4bc7442942c93790319b1147c5d621fac90f320d52608c920dfb4113f21f1154905609e32514982a7e1fb499792f4fc4ad4c9ebc61ec30afced3f41841cfd49978a1828f189ad527290ff3ce92818f32dd42578ff3243fe92f340cae18e5095eff0cd2d54257a7c6195e4fa5e525fec912e3fd8e4fbccd630c50ad4414b1485fe97ab449497abe839d94b89bcd0f056a64c325f094b95220a89a056a25e81484408c2ad13e7157b252715))))))
(br 120
(br 146
(br 118
(k 7 10 0x4d53264aec5ba6ac1182112559f95ea9112509921127d13e6b6086b10ead21e569765d08756955533d0993257623e57d2d8e4e8c92dca554a546095e1e68babd5230487aa56f131352dcd250a5227cb718ea4cd51226c4fa3440ce63fa5592cd)
(k 8 12 0xc33ccaf206b728e5b96d828950aaa90f39f94755d5387cd67a931a62dc8f5498e15d4716e579e4579ad3a324a58a921eb7a3c44568f363a840c2ad64abcfe1e72b27a5b8f393d243fe4f2149c54276a5ab5922d4a593b9eb04c7498c729231ca934e2f4b18269cf5122553a27c7f95114b649bcd38b93528eb19bd0f79a259b1f12a264a912a9d90857a1f2989a0a274609a67d12a50ca41f5825a93a891fe30d062dcc387aa67a1a48911f449432966a9c4553e2bcc6499e67f85793f2bd0f3b15e47c8aabe971721e45696f309fcf506ff548f30498c72b7fa0d0f20a4441fe8ea0c7c5487d2553eaf8b896c5d4979d2ea24847f90e4fb3421e768b9fe8343c9d8af8b887a4c9e93aaf79d2e6abb))
(br 86
(k 8 13 0x12747c13654bb65645e3f09054bb6561c4958fc446185899a4c9924ad462e22f1f84cb458a3e1fe57a661721112324fa41511126c910ea95a8ff20c88a5a90c2d8676cf442521799fe8b87f20a90a4cbd8a88ba3c90bfe162d50945c7fa168ba0c8ba563e0bb43a0513255db310fa20ab7a38969fe2e84888ad44b6a3175d82c4d37fc24b529658a4288869a265b178f91127e9083f91e8996c5c2bcffa2956c38588b2d47d176790b723ce63e8c723caf458935a8f4799fe21c9f24d6a152936184795ebb23eb18bd148faac9d96e164579e489284fa2f4932bd167f8a84fc451547ca592a89cc5db49)
(br 80
(k 8 12 0x23e45e16255db2d16e698a745e3e4fc30e7e8385c843b4a78f91f14e76abde613a76abc7699a90c7d0630c5bd34bd3344aa2666bb61f29041a4e5209394a173712685a0d862b32d15e5bca5da4fc2a6232b48430e5606749d7ca9ade1e485e72953cf425d2624d0b3fc9f5a887ca50b6190b455298b895c549fc2c485064fbfc2a642f322b1704a97a8f9be56798b74ae1f29538cd19a81255db310935a9da0a7829da6f2bd860c637c7caf8b89ea9ced7f8b54ec43a8eed0a9a3b0c90a5a242c3aac2c1be3e5785397aa39bc633fc5c42d8622afd8b9daff4183fac442e5a8930c94a2ab51155e87f9ea9c2bc669fe7f96a2aed7986196b152c46099aa70fd958fd9885996bb53f49)
(br 74
(k 8 13 0x1131f18e4795f0b242bb02f693217fa0a88a521499ec85e64453ea7066c466a9692da387f23caf85813512348696689d224972d4463e5445ea2cb70c939912cd9495111f0b11264c7c32464c7d9a5eca663172522363e4a57a13a5ed1d299a834e2f1f96c248f866c5d0b11f8b8c93ce16a392e5a06f448b734b3513949294ae222ec4a576a907d4288596b247f93e7987996f294485ba140e6ff27e572d64b367a0ff959e6c72ec42b344b8fe0ae6388d5d9a4933687f6691b424958972d42b2662ed)
(k 8 13 0x34ad49d0ed89c2484847a1f1333652c117a14e4ec7e42990691dd76252b5499dac923e2ecb5859da4a50b15349a93153f52d1021e61953ec132692ed89885a2a4562f3b22e64cb43f56a4acbb27d554ed260a45c64c2c5386f42ca4538a71932d8bc7c27d0a29c9f3bbb59a40cc319aed2d44b511305db1320c4a63e88a9c828ee3052688a064ad03b48b512f2b64a0443e523359221f2918643d2ec99b83b63e879fe9727d0655c5899b2953cd47f98653876adcc3126a7878ff222c3418a75daa44988f618cd7f93f47cff418c1335e625c43926b51e61f4cd43a9d763b41a52eb513b4792e7d12ecd6484e99aa711140d3ac307ec7d82ed4fd267a89)))))
(br 132
(br 86
(k 7 11 0xb51e643c3c24d3b3ce1f511565a9362ecff469a652d0f34d522d5931f09b1fe715a9a65054b23ed354888c946116a2d454c965e89a4d9315043a26a987854cbd135a889ad461097cd52e4bd135acc592ed26a3fe864bcff5b9498aa3e0634baecb78791f23ec75586d1fe76a3f5531d9211f559fe9709788adda6b1)
(k 8 15 0x11f23eab12d979fe113173fe3ed30fd2f506a5a6e6988ac4452d0f54c7d2d0ff8fbf452d6aed14b6096a34d0f4b90f5daf50e15669a1e43d7b2925a5ec545abb62617b1117b0f1fa768975eaac215fa25d7ad3588235770f34c2d50f898fd8f97676b042d6525b5135d88fcbc42c4ddac9079a1ec131d5627d9229da6b13e8ff1ff4747c47a3e4faaca689347c88926bb46a5a1fc60a34b75ec3c43d7a2f6528fb4c42929498bb24d1fa68b725cd32ed1f96897215dac94acc4455526089d23ec1126276228faa45465e1e5e6bb8788aa3e43d4b5d9c4c121e89a96a95a895c54a76986095f032a4b52062d6a254c7c46c545aa5a51e1e21c2351d446a29aa7cf3a5aed9325))
(br 136
(br 100
(k 8 13 0xbb1768fa7ac10ba95227c9790cf49a93f13f4b9eb34a3a7a3052b2d58860a244867a1574fabf3d66819a9f22cf65a955d8a10f234cc2891a654cc41e5125699b498ac5c21f3d4b6528290b45485b0512c317649855c4c9acf49ed2512524a4c7ca4aaa96c2d5ab521645d7614a8ed45524747d6082254a4aaee5a24ca5c2c4faeca8aa56a4b48d2b53114b6395e5a95229656abcf2a58a85254a711a627ea2a142c4f94a21c9f4aaed9b25)
(br 84
(k 8 12 0xff471da4789730cb18fc74a599a142cd4188713d43a257624cc321c479264fd0f4b56ad4486529ea2a2db474f4cd3a89d1873d24acd4191713d43a257627aa8ad45a88361c555b05087418539d43190e839e88f8872be7a66c5cb516ea75091d0c629d0b43a0c5b92f3fd0e579d64a23eff42c85add5ad3087538ab24ca75a84ba749309d39a9d8614e8710ead2529528a286a33d76857a8ea9a4cab07353b0c0e6a12adda53881aa666ca4ed2cade4b0f)
(k 8 12 0x1da94a543ca2476ab425cb77694f0f0fa17666d443cade2e53c1443e2a9693a638ad66aac455122dd5a2241fd6e1a52ead8b94ed30f25a894c961e13a1ccb553d25a6187292524a64b0f4a8a7296939175dc143fa8e1e47f47e3a49c769fd3eab0b75385ba9e6249ca5ade4b0f2922ae4a21d0521f3d53b4d12c11862dc4560ac34e8ed29d8229d256682d617551873d04fc9cb70fed38a8a5c8617253c8d344c69a9c60c944f4ed6096434d6a810a74e96a47d0b6092529e2abd449130bdaaa0c4192195c148996a3354e92b4c2dd8619a95768cd243554f54e3364b0f948a3a3f210f31509f4da16b509da8a420f2bd8a9290ff1514e3f8b14fd459b051175894e2ac9294eb74e91f42c5590ea76096a47caf24eff8a8a766b4e92a1)))
(br 100
(k 8 14 0xc1334b50c13352d8bd1c26ca91f56a8baec30cc12d4cd9fa5b0b12d4f4cd2b4a1a48932256a52586214af19a54a862f150a18aa5a2849699b3f1828915227b3f60a4d8611249cc56a2a4cd92ca424cbb988932ee922ed152930b8b94922a93618a9334bb92c8418349a088aa52618b124e833d12130d178f889c74ff126991533353d3fc5cc38a91730e174950bf4286268a85aab44294960952a10fd2a56224d6f3b142304a958aae3a2a2c10499c4aaa9928c1097d455254582112c166c949522a7e8fd578428e749609514544292b1d5494966a865246d510bb3b92644d0a50a361267d286a2c113e4a9428d83cd2a85286d20fea1a8b342162622495a059a142cd928aba56cd4acb454d694492f44d5a12c4b8fecd50c5662ed)
(br 96
(k 8 13 0x216a10bb9e866a5e4996f1d50ca44de169488f986a0c75564a50b6991f42d295acc428f0b92866a5a3357a8922e224a953cf44c906bb25e3cc8eadc5d8bd2863aa79f91f0b9890f152475269ecfc43c328de9ecfd4ebd14e2f4af24d869518630d6e2dcf3858a94991d4ad210bd2544a9be3a9ecfc9385d5499b0f53a84126a9334bb9fc9653050f30ea79a1d562a61e33440ccd44c3e4a12d39a0666d243f4cd9b9254f4cd87aa5422145d1128712642ac4cd22629c87a5ad4a599a4fd4519b2d3f4b24bd1311d5b88f9cd3f4b13ecda4a8662ed)
(k 7 14 0xa0aad0f27a4b52ad32828b8d343d4ea114e10a66d244e9fa66a8453af4de25cbb0fac729d260ea8e99b49142a75bc1445ca74a4aaa6542066ca543551265e965334bd53cc417666a6cd32deca12a8519a5ba84e645c9929d3f498281cd4e61a82a1186929553f4cd27e7fa1e5d53885c955e08b9167f8a8c3858fd334154ea799754ea115a931862b4baaf0c329c3ccbb0b5095a77a4c155321))))))))
(br 120
(br 99
(br 118
(k 7 11 0x4f9374927699a6e41c643ba7e4f8831ad5e8fc94929192a28cc948ca0d022442bcd61dcaf41c64479362bcd641c95521928f1929b192830774451220d02649ac29a799de329288ba7d0b889e6932f2328191952622b10294f34908fcec52cbcee57d563298a4a95)
(k 8 13 0x5b9a7214445b9a7052232d07f34d7b5508f8ba5e4b6231922e4f9fe30cd32ac7e5ea9c8ba5e7fa32464526328f50e225957a08f8b92597c0c45cfe16e619ae5e47c46a2bb125558839783e94f4910669c85fe2ac35936632322365a819cc27c635488132511a892d8ca0c31956d38bc7c978892a4c91a7212434988820a58d25164c9fd4217653a64a909720c8b7f88b3f8a94fd257a3ccff0d390a2622c7da49fd5f150a93262eac92d888888baa93244d94e2f8b239a664230c458c30f28b1f4ea29d63211fe4795f150f23a9624488923d872da48459a65aa04539862056aa912a34d027fa6412b2d409fe890eec9988a112d55557111372f1a71f14e4c9a661bfc999a6799862862e8f2be330b))
(br 94
(k 7 10 0x2ecaf15ed31a65d8b14598615e859628b30e92790bb34e4234caf2ee5a2cabb98a6414f1f42e8a88a0a176c30c34fa9e7a2bc9915e4fb0c9893ea78aaa44c54d4b576588af34c5d9a72d8f91315e1ad6e2c461a1c8e4fd262b09)
(br 129
(k 7 12 0x1171214251941bcc9307d92bb40a997c95dac30592f91e4251723d6244c9e8448ea32947274f238cbe931113a3c9920ab4b548549545055345152912cc95dab71864c8990b744d262e25f4947c4bd5576c4e120892a65f551862c9124cd533d8889eaa461d264222e20e5f5122e7993d54497bb55ea927626d094793b4bcb2b792899c4423e668fc5e32bb)
(br 139
(k 7 13 0xf312c612828d08353a04418c618d1aa914ed3133318e644c23e328308f41aa576618b12dca76989729c8f14e47a044388747aa411c893193339adc538892051ec303f9ad6e53b4c9b1103992d69adc9791ec3858a4c4dda4bc7f1868f47d7677047c550b61869a0452ce634cd6a95ba845d9da0d664bb4bb3184baede623e525da85b25062ec9bc2d861ad1f2168f975a6af)
(k 8 14 0x79c7c92bb4d32124454e222a7296b58587324c0aa77498a139d2d19126318e649697112330976adc232af858a11dc837690553b0c1de623fd2f3b63211c9ea3c978ed9d9e6770ba478f323abe4a2ab2f08747c96224ed0b3ce3ebb106319e68f92653864bcda63b4849db2f15e933fc3b5114392f578ed4bcaf4991f24a9ec44af7faa57613a7694f27097a0a9310676a8484c453e127054454e4f497c555ea961cac4c99229c5392657a6457aa5760d7330d3358b14995e3ba2c2a5262aca988a9d6e06b5086b498bb3badca70a2c54498ee244d65d54abc4e8a953a7d8721)))))
(br 132
(br 100
(k 8 12 0x3b4f711e455034fa7408d8fa22834faa44f92a5a8954b8631cc49656932ab11549153b606b704bc7cb14a87ba4d52d308ca5d3e495558192554895aa51740c4ea5a20eab21207258f840c0c2eaa4a59358ca7e2a10689aa427e6a5462e81769eeaf15e4bca8a9aaac86068888310692c8461a563e0c33cd1e6b44e2a25c4ba7c1cd2e4fa0c88a3e8f588389ac834c498a541cd1e8fa06b17688aceca9c45eec7)
(br 105
(k 7 9 0x22e79abc8696a5e890c5d4e3fd1711f2f44c7c4c57a2dc8f93188cbd1354c543cd5247d864456e3cd2f47d1163852553210c291122a4c457af707fc352612d4551717888999337fa5f1114e55c7d8e116c705d1fe8b2266247cff86a5d7ab1)
(br 90
(k 7 11 0x811131063bbdd8e711135b82ddda7716e458eef786899a2a2275576ade06274ed106bb16e8ac4c30d5e23e5a57d4d5dbdd8e91043a0d76538282ff43aecc38f85bbb4bb8192f44cf730c545317ba268d4988ba2643e5ebb25e6392661bdc5d8875b98621ebb30d0250522ed3b94b28a8acc423cb7a5d245d8ed89d5622a9)
(k 8 14 0x11547d62c7106638ee4a8c71dce2318b14d91a4bcf3a1aec0e6499ac456068f43562b71da454ed4b876a3e53827c7c484c2af41aa5862bc5792f4ba7425d3a20d131f079a0e2715054a928fa5c15f5154a0e5eed638a723caf31c4792a1a58e8325c14f4b44d0290815e4f868691dce681186499fe5798506a95d90311e40d2ebb11e22e7f9ce3e47e061ff1f11e4edfe6941b1d6319039bdc46a561dcaf24e1aed5b88697a91111222ed23e88bdd06a961830eab113cc18e232b0c620d26141475db3b25af33bc34899e66191e1846347c98a569aa1b3b12b486ab1141895ced1f23f214451aa91264894e43506bd5dc3c177213dc90c7d8e40cbb206b722281a267ba3ec70febd4882f488a9cfe232838fb1d62ab))))
(br 136
(br 100
(k 8 13 0x15e5baa466883579569f13541b1c2747b42c9311e49add52274cd106af4f89d3351563c949aa0613a9f9089f669f413e639a6cd58847d3e8331c25b3339adcab11f63b4d3a0d647adc47aac3f92ed315e838ac5c8a915578524e6b724cf74f8f71ee93082a4d6ed3548699ac8345466c7c44ccd3a9570b10620e92f763ad45a8a94152619a9f20aa9106c77b8671cc8f414871524ac3cd323e63aac4f89f54905286ab63a0d3ac3)
(br 84
(br 105
(k 7 12 0x26d168ba5c49526af1157f831c7d158b9252d616c71474fcf64783dc8e35c852623c6b998999651623c35bdd0b5a86b8badc274935b835a0a9357b0c498399650d0e70f20a8f5b921334878839fc1586a7)
(k 8 13 0x2bf6316e5d9e44f9265b9865dcbc6396f131da618a8a0c9fd7d76870f620c3dce29b1cd3e4392640d1306b43a4c3b4cd9f8f2735b898a1c39926b71315550635cbd1f21a98bfc58e8a8a88324ea28f5dd2c52d7605390e699fd55da2768bc7c3dc2c99a16b722ec314b44e2e29cc323f174194b44d6abba28af90c1adda53d2c4ea1620dda2dd2a1cc6313e8397b1c76a2e5389fa2f4b4bd6a21b0b45d2f41aec47d2f41b0ea216e61a744592e30d06a766c647ba2a13b1322a63266732964cc8e4b86117d6a935b95127c41a751512539906f76388d12621aff53a2e8316e4554521b514388f43526b55d8434f757827e6697d451513e9d63a0d8705106498b518c2a2b53b50e830b543c0c235da5aa4d7649449ad44565625606ed0b549a9d6e20a9f1ee9aa3e8726a4f89591cf747d5e8311f41a9d870f))
(k 8 12 0x3ca5d7ad315e24af70d35ec54ed3c88aaf5224e89f296815aadc34cf24b51548903435174156a2bc8f22ca4a33034e89d66b0c448b5a492f41513336321869d2d5213363e4942dcab20ac34ed262a2ac2f5a655c948b06b5bad4c3858b534c39adcab1a6c37bb1c11d3a29c318e71766a1e508950e64b4c7173b44492d8ca2d2e45d0f20a8ca0c82a3240c638b9da9711eab5d842d2e8b04bade9305133459da22d173b50653aac28417cc6972ac999da8ba0d3a1568b1171712e41a9d9b196387f8f2116795ea5c1e50d4588b8badc4b9068b83f9fe3fcbf332931545b1c122ab6391966a9da6b1)))
(br 100
(k 8 13 0x699332655e106a161aa40d64dabea23354258c5c2bd1515e47c2cf7a880c333419869d508a145d62c713a668935a8cd4562e2d449b4c7b93a49b0d5225a338eecd2d4508ee9d0a9334b5a886196a39cfe5b0b18715186f763cc42a5424987724da645d3309d98cb44b9564cd3615230ccd06a1638a4bdc50a741dc9f54a4d8622e832160c28399c648b835926a961d2485c955f212924a8c740e4a0ee57b1e324744fd6e0d28ba1c6b578951ad8f19548a4d44548831026b63c656a1268198657a7c24caf40e82a9162a08589ee6998b1e2aed)
(br 140
(k 8 13 0x4549d22a4eb0c3fc43a0a9310eed34cb786ad421a8f27d86cd0ff66a16335058a8484d6b713641a053ac710d48445b4c9d335035b88fc5d0d40d761ff210c31522ecd09d335430522aed63ac41fea76396e2dd7622e7998652d6ebb0c74096f0b3b839adc20e2a2de16c3508164beb708f30aec2c942c314e14241cfd865dc852631c35942c3186a70c730cbb0b4544848ebb5786388761c7c22d6e3fd1f61841b0d5f0b057c2d1561a4c4196e2dcc342cee20cc334e3e41469adc69b0d2620c1544f41b0d5ea7081186b73b82aa0d262b3514855ebb8684fcd261a8424cafa0943151263cd1e4355e284579431d077a58498f653cfc86695b85f29c8315f0d6192f27623d15979a43d92f27d06af63d45daa9)
(k 8 12 0x2dca114e5bc3c4d58eab18e5ba8218e5b9ff494594ed30bd13669bfc4b94e5da4d32106813fc931fe3fd7a25d26bb0975e926d3126b7a4c142dc9f2bca761853aecb714ec38790b3fcb715ec315e5b88e9d485abd869311f2be162bd1f79a9da614e813fcc32ecb7176930615b8a496ef716e4fa929361a845da167b9498aaf41aca12e8c3239ee0d29d04998506699ac4ea864a3dcbb2167b9d430cd650a74418be239451a45d3594315a48349d45d8da6186abe0aa9)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [106] [104, 122] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3) h3 h15
