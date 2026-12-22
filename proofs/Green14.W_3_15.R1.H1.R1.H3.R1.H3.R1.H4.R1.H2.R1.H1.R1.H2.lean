import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.R1.H1.R1.H2`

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

def rootR118 : Nat := 0x2000000000000000000000000c00200000000000000000000000000
def rootB118 : Nat := 0x3ff100000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val = 217 ∨ x.val ∈ ([105, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 96
(br 122
(br 124
(br 141
(br 67
(k 6 9 0xa5ce53522290cdca794f55496c059a244c927296c06972313563a4eff1928789b80a4e136599fd336392149d4f3b21a9584fc545496a539473927311aa84b136599426149d932f)
(k 7 11 0x202971014ca9c13339166c9979ec202a33b85098b4f132264bd5094a51d552e1465ec04c963bfc4d9424e58a49d461427716662b1c97272a718abb9093b4d626ab15753d3790935898a7c8d9a49c4cd4259a5c93a9e5e9f))
(br 137
(k 7 13 0xaba8a5144bc365f0911e95895a9c7f93347d1e4a28a505ff474ae5f150cf1761427ba3d853a14e4bd5d5610e284ee33d1dfe0870b393ccea12ce8f4b019d0e7550aa4598cf27d4ecd6ac845152f438629ab471435b29a14d3296ac5286b68b4acbb4f8a3177696794d48d5727)
(br 135
(k 6 9 0x26c534874db0c29c87558871423351ea761cac1ee423149b9aa6399c509667b24e88a728f43cec5594621d661dc874d86a99c66a3ca35383dafc4da8c4d90e53cf62323)
(br 138
(k 7 10 0x674bc50c9c5193e5d941176ff50997331665391e65843acc55a9c5e87f91e9b4c99e721423dd6cab12d3f88f2b94e23c992f4ce9b0a3528b32675523d32cb4fc8c338a299d2f538730873993b2f508ab6586790f2f13e67b351f2b)
(k 7 13 0x4893ed50594d98a50cdc0cea19b8a731433a85ab2b2562028709da5b3c9f5f833c9f5f8a723ca54394b51d244fcdd2b6282ae9725243374ad432703d957234f9922fd764ee730d21a2848f4f94b2ed9e142cf14a47a1e76484a355897a9c6199f4519e2950e0a532b1497a853f3710e66a3c9391e4450e90aae5709)))))
(br 132
(br 97
(k 7 11 0x2268f19b3710a26e81669dc6694a2f51e6710d8992b10b3347a1c9ba3e4366697bdc4091221d6a25f2b52b1c52e3e2951356d4b9788110aab31c5246d5290a8f95a9c18e89caeaa1532f86855a7c3f857429029b0c799a8e3e139516570525699a5f1347ab49b8ce20c8b15c9b99cf74f91347d2b243373b92f4ac8925e95a154e1e72f4cd2b44d0e11f66ccd2b2664d68f13226b594595cbd1ea1)
(br 79
(br 141
(k 5 7 0x12144d5309b2b2c52b2a14399af314e4b89b21e6f2f)
(k 7 13 0x12f1572726e08f66a6e3e20ccb93c0ca38a50cb93d55310cd3dd371f4083bb34f721c5d99727478f733cf34be1b330a74bc6732c1ceae93a1e8f8295719ca76688323dee1523990f47c1439bdc51d1e87a28cb334528f339b1421eb23cce6a119a18dee8f9b823ccba99e7053dc47a1d572b12b454a9a39152a4979784ae8b4716b55e8b2f478a0cbe1a2568fd7c54d1d5713))
(br 103
(br 151
(k 6 9 0x12735a9c5694e2b431a26a740d144d92d9da568f12b5095a5f88f2b47ba9537370a156813d4e4b90ea5798ad285930d0f35183ea054e25c8f26d5a4ac959ac4b50562a2c95a6d4ac7)
(k 7 10 0x13347c23d572722614e8114e22d4ac720a88a3e5608763cac22d8f27798a74cc4da771f49c478a72958f2bb29a495833537578f8ab0829aeaea71762ee0a66a3ca393d4c44d3647c54d8b2744d4647c4795686c9c55a1b1350850c8482a771f11e519354ed220d32150c9d5a7b))
(br 85
(br 61
(k 6 9 0x1ef270a59b8bb93bcc21e1e8f8c79393549e2747051c9e9b3b84895a2795d2e23f056392108f48c9d1f7b94743c47c9d0f3b)
(k 7 11 0x8fa4f050ee294fe49d1ef724e29e7649eee5ad572268fa384d9dca723c899219da5ebe18f2b2d647d1c87a733b4391324e89a1f5710ef324e11ef731c77ab8a1799b493a2687887a267279b148b4113d8da3e4f54793823e4e8723ef79d893c0c2730f4391f7bcec4848793bcc49ed64781f68f1fabc4e8246c1228f93bdea657))
(br 121
(k 7 11 0x12f090a7aa7284ae284f631453a865f1b082ab466a852e49c8da854619b1b4bd36bd15a46d0d2ed4210f1b4d92710f1b21b2f53b2431e76a394735a0a5197e2fc874344b90f1b18a5fb1cf61461ac35b2d2e4386b45b1c5398a50c6c1ad2e13c6b52d4e43c365ea5)
(k 7 13 0x8f16651ce419c9131c8f4d8b32868e1223ea5c88a6c8f21a63a8c3f91ea118e47c155abd0bf63a0a2fc4db1e8ea509a8993b46d1315b2747b2431e4e43d2731e3629c50af493a5687a96825153731c4cd1b4ed1f3926e2d44da84a78d84d98aa563cac9388dacca789b265e87))))))
(br 136
(br 141
(k 7 11 0xae9705725d332f12e25eb225e4229c50a5d3213d53a64ae09b265467731c4ca5cf6f30c52ecee6386394e4bd7daa26353354aba6e3ccf425e6f2144caeab10143e4614299799214ecf33490f2a49ba7f014ec62936f33d9374e4509365995553cedaa17a142594c95253cac488b329ceb3997a1c9c850bce6e8981e55337908aa953450790b3553ace65e0daa926417c8744932652d44d90f539e67a9f)
(br 147
(br 121
(k 6 9 0x28c2ad0e07da4a3eab9095c50835b1d4e18a8b51862b1d4a4c9a4515219b8ad14ac56389ba934b559eca2945829469f)
(br 85
(k 6 9 0x533a8b28751c5ac80b2e961ef3b48e8232cf7a995c80a8e89880d2e4647e760fa7718ac7a99ec82947899538fa7c23d121e4a9509390eaa90a39ca258ad5)
(k 7 12 0x2fc2b64248a5cada8c23d7a4c8a563cbc29355a587b52c52b2e460b2a54bc548a912d4ed59da1c5143db568e9588f32ea62b4c5284a29122ca2c828912cb2e469f0833552b25831d4e478c7519a52f14e52d46d535882a1495b1c225ab4b0b528c9fa4932bf0d527ed24ca8428c34ad6920d2b59cb15162b4a127c4fa3d7628ca4ab46aa84a2c4c18f555696950cecf6cf)))
(br 135
(k 7 10 0x139043aa5ab2115663a7a1f42b8fa50aa66e13a9ba6cab8fbcc45a7623c770fe3b91ef711e79a9c54a1d562934514a9d0f73daaca393d28b47439450fa54d25ee8f4dc8c31ca76a8c729d8626f212722a53953c153e29d0f2b)
(br 123
(k 7 10 0xc311f3b09b21e8e292759c86795253ce6772f027d77459289da5c9daa486956bb90c4c55898a6e4dd2f69242994886a952ab242a2a6d3e24a9bda4a909f4d8793d957495683f922909469b0f61ec8f28d56750a76acee7323)
(br 138
(k 6 10 0x31d7a4c956618c76784dd14ab79c7c978a751a4a29d45a48a9292bf13e2ad5a658674d943219bc8c558999790e26f2f21d6a143379082b49b34b3cab10244a5ec321d8f2b)
(k 7 12 0x558671372f1367b3559e20d8629c97354ab1ee761ecab26d3b79c7c4f9561d43ca7daa2ac54b567a29679a9c79aa42ad5a4f95f14b494fde6978689c87d285e6970ce4f89b1e4a179aa66f232ae30c4fb145592e54a866e2ac25cd262b3cc36383ca94a90d254a9cc509e398ce4b952a16acac09f4b2eca92824fa5d5615667a5c9f2ee1a2574b10e4faa5ab13))))))
(br 128
(br 141
(k 7 10 0x4f426d7a6a93ea30894f92ecd14254a1c354f225d9a15c22a9c18c6d53966d543cec4c8995190e21e5a9c825d932d4e59a90bfc5597a4c8f21a47b438549274ca8c2a4ae4fa1c549e67a0794f97b3910e4f92e53b259a18c1aa97aea7a794fe4323)
(br 135
(k 7 11 0x1664e54ed5136334a321c4d9ed3a146599edab2317e2ec959368f828439ec20b5347a6e8e26c9d14666b56469f14e3545386a9f4ef6b0779da467b9088f27c7b828d52467b24a356436b27691a568f43946ab090a6e8e26e4390563a6cbb9988729ca10cd4e60a8f9584394eab354668bd9ca3e46c3)
(k 7 10 0x2a567054d1d1e671565bd1e9fa1c1a6ee53d3e971fe555561465ab2cab9cc9c6792349ccf1fe993d9331572b48d3e18f2b48d8612e93aac2b8f33728ec718a598ac9e542d581c842724c92354cb5463cd2507b27d3226d9223d532d828cf2f453b0c9c9369f6693b1aa29ca367cfc4eef251d3b9c863b0cd526e9fac9e6431f)))
(br 144
(br 76
(br 106
(k 6 9 0x1429714a5f8ab27d8a1ad1f51d661e6a51f47551d430305593e79a3c4c5597e48d1f4d4f3538a721d66335430f)
(k 7 11 0x1ec9f91a5f051770344c3ce068789ddf4f644d3eab07b4bc348a13d8509e4aef318a5093665a7e060af3b02b9f53649ccd50bce1f3710f9185729ca113653c0de648d3e0d68fa5ca797c6c4889749d1b5d84d95de627ea4a6a9dbccbb0a1678ef473d893d1c4d9673917e52546f3978999774f07991d2419e0689d1d3eff))
(br 84
(k 7 10 0xa3a5e8710ef310ec525e4dc359770d79afc5d9e651c4d94750c3cf32ecf6ab0ea3d8757f89755831e1f3b2732f21e286274743835c0d0d29ca179b543cd0520ac721d361d497a1c97bcd05538f31d4a725e79a1d42c311f28e97b165a28f1f1e697c34f24bc44e47450bb2ac733ad1d424e5475160a9f)
(br 68
(br 79
(k 6 8 0x53a6ecd25e79c9c9726e5c49998b053cdfe6710f236ff66a0655e272d2269b93720a8acad0344d5644e3759)
(k 7 11 0xacdac9696b44cfa51cf3ac9ec8795a1eca33a89dc150328f1343eae0f66598a7d9c84b94e3b90e2b9f4a5a4eac881a1a8a914fa7979d0481867272a30ff82a1af3348a32b251ab4f640d0d97b3c6787731d4621cc72ac43ad536206cf0abab90d799dd4244d052ac504799e606c725e79c354ec3))
(br 60
(br 172
(k 6 10 0x30c16536ab1568da7c638c761889a5d5623eab46d3ead27640e6e47d2b3cd0f1e643937036394743c62c0daa8da9440e6e28d573cd5652d0f2769799ea391f79c0daa3ccab1e68727e36a1)
(br 156
(k 4 6 0x31d36b50975590d67ab418b41559f4d5)
(k 7 12 0x31d0d13e1ade63fd76bf2262ec53bce0687887d5d2f14ef386a6c6a92b97b143ccbb51e063ce1acb0ab4d93eb521a25d2728dfe435e628d8618a868fb4155886a6d2f6789749d0d4fab49182bab547282bb7f89da8e7b7987b3cd9e0b24355a6294244c65c0d0f3ed055640cbb3cd8614151e0a7997eff05fbce830d46d3e10f62a9421af3ae94743cf3a0a85ab69)))
(br 156
(k 6 7 0x2b9aaab19627d669d09f2ae8230c672575982ab4618915583ba74674fad42ed365384153b594f820a9c8fa1aad678a72cdaa69)
(br 52
(k 7 10 0x44d0f439e6a10d54dc45b1de6a51370ee9da39e69f07d4e8c72747d4d8f34155a21e871aaf350b0c81a264d94e26c8b20d4a4155a08b6ac0c6ac4d42cf1464f92b43c599969f19ebb4e8a313686b3c86a7d5a29c4185dbfd2f5f0f62edff3b0d58986b22c8381a1acf1aa1ad8e31e1e5a52d7f89788b9da9c9786bcd4b49)
(k 6 10 0xfa408cf4b8750735fa053ead14748d3e619036a9960c70397a745f833d3641afcae1e69b3389b22d8e21a95cbc3583dbfd7ef34b835bcc95a1e79a6cc525679b2d0ea5)))))))
(br 156
(br 135
(br 67
(k 6 12 0x4e9641522ca82ab3ea1a792469d9ee0e22cabe434ed23999252473da3a3c46d3e1aa790f254a3d56c50ab918c79dacc4ed2ba281f6469da568f55a1a6aa36a7)
(k 7 12 0x46c3dd36bd14e51b543dd367b0869dd363554ef312718ac75183d98ac78284b11f3b1232b8f69b7baac958f72cca7258cd414f72f8a30d22acbb628f353c145db364e1474cd1e868ce53c1419c77478f39ba36cd246f74da7c31e0a7b8bb2a4112bd4799cf720ac74d91f1572319a82cad4ec3))
(br 134
(k 7 13 0x14e27d962f4cf4d90f2f0f6978bd33e663fe9629de71f048a3ca3a986b32e5f270599467d2a65e56c61a5f4b8f93520aff09f82947531972f938f313e43cbe365f0873cc3eb3e5e13382bfc99cbe4e8b2360a949d7a49d9267a5c1ed9232c8f26d7a67b1c67a9c93a1e5e1527b21cab8289147def3b)
(k 7 11 0x11f96cbccd12f4f5225a98e12f358a7296ab3c9ee9125ab51ee97b1e3f030b54cca399d1e1868f09b4799ea67f8ab146cb156f7b78c5097488c53facca30ee43ad65a16ca354c144dcae5390e26cc333c876389713687132548995ecbc4f966cd0a4ab52e23f4b4cd8ea37f830cab27ea667d144da8ca0b1def15)))
(br 152
(br 138
(k 5 6 0x51c5f976ff0bd17b59418a3067a5ad5332f0ff31e8e4cd2728e822665ef3)
(br 134
(k 6 7 0xf31562d7694f8b49e5772706ada5e71b09f1f46a88797a9c97a864e29c6aa1d3d13e5095f53cbe36c9)
(k 7 12 0x26450bcc4baecc91932f17a559e627cf3ac82d8daa106dae9e4b519b2d4c863cbcf7136cd64879a7b6913e10e6d31de7592467989127cf3438bb2b2f327cf23cc9f668913cc9f29e5e990a7a58a79782ba7ca766b2637031323268a13e55a244f9e699166c9968673cc4f9e72d0891a5e76926693a5a991965a42054f45338b596b264705)))
(k 6 9 0x4b42ae4e08f43acc7fa8493aaeab96c4c3542baae2640c1655685438872f4d566855a1c4388166a6c6690ea196c3c97a1e4bdef0d))))))))
(br 98
(br 102
(br 79
(k 7 10 0x45df20cb9cc16a6812021971f828bb87893d4e1289a3c19c8f3ccb622e79c250345893c24f63f50311732c2597370a4c24508ef213d850c8446a2e93c25761f245d121dd332123e93c2596ff0997ea7240cff90834a433910e47aa60227b172729ecbc4ad43352be79d06120ca3bb2df31b)
(br 103
(k 7 9 0xf7013cc2132b50881a0d7ea51164e43a92146cf7014baa48f843c05424251347889884a42a135d2dfe4e4f312e43c0636a310342455e132b47881d549121282ce484a072b406520f3392127ccac9c93b43c0636a7)
(k 7 12 0x799febf041a1e79ca4ff5faa42927724291292f37fa8c2768794843e76878da9c7d9fe79a5623c8ba9c848f31070996afcd229e0607faecf39483faee1265212439e72b0f33f9093d90f43afd421f26520a2572f84a2e97147949f284905426568f65a9420a19e2e97408a722e80a5c53996878d8244eea325dfeb1)))
(br 127
(br 132
(k 7 15 0x45d3720a43cec32cab938b19b882a427b998bf2c46b0a13d9964b8eea320a2c4a365a7c25c3e9dd5aaba59050914bac4bf9dd5c2ee6625cbb9d8cb14643d262e13b3dab458a4432c77a5a7e3efd1279d95b2ce8e244d621c9f2b5962429713f275dcbc5193b43843aaccb8b8892d6770ab3ba8caaa929f156359968793bccaa8b116243a7cbb14643bce620879488798d2c9dc86031b)
(br 144
(k 7 12 0xa12cca5a8c1fc871dcf61f51aab046ceeab398b30ee7d4c865a8c49d96990a3a5a843b942a9438650a92acfa7710ea14bc043d88d5581fc77468774baacfa196791429752ab41dc8f99727518571ec35c0c26546589dc3da852e9107732d0e28493b2c65a0691448cb0ee730ee914c873294cb7c816d4287295529f03e54a8d19650a64fe17ea52453e5354f13b52d2418c7b52a852ebb)
(br 124
(k 4 6 0x348ab4f8bf5dc3489bf444d760a343ca6031b)
(br 148
(k 7 9 0xf679aa4468f6ad11b4694b4b48da84f6a30a334834aa60228de612e46d0eb34885facd76990f34058e25a8d8291311b010f64b51af343aac4b8cb518ab32cbfa39031464bb1c8156863a3435a3ea321de61427f25d76a5)
(k 7 12 0x22459a645f865c9d031fa93a07474492d29655bf51b4ca7c07749cf62dac4bf4f94b46d4609996c1556f30f213ebf4caec18e779a952b48a31461a57e58d5e924c63613e4c88d9a552a32fc54c165b01)))))
(br 132
(br 67
(br 101
(k 6 11 0x1394052b0f924e7bce501559271ef2b5292746d633b24e4f848ac49f9c8f795cbc4f8977c9ee559554ecaaa034b2bc5c4353e28556f3)
(br 157
(k 7 12 0x509525d4e48925e79c34539671b12f5094a256a14b8f3127215172f0f92c4b71b53869215666514e29cf7978a5484b59382c952406e6a72ce36731668f1063b91b598891f4319947725d620ee7b11e5b5494ac70ee43ca647846963018d858c460a1f4891dc538ef55113290ee54a3e72ab)
(br 136
(k 7 13 0x45d37262aac9c4794755c4c3da5e799550f3458f737328a4cbce644d173cd574b1459ba6261517aa8799558ba5e7543e7b1b0b6aaaa1294970b69f9b94b8d894cbc9bbcce633d1e33c54d1d8e4dd171f2ad93953d7c63d1d572b)
(k 7 9 0x9f0e72b44c8f22e31c4e6d6ab23e5615663c9c55c5d0f799dc67a2e56d4b9784f9947331de6224a5ce427e2e87bcd572d12b55a2e2970d2274706b9b9293991f2b9792b2fc2fcae39ca50d24e95aade615995bcc95cd495cbca2a6a296f3a083d8c6f397dce36a1))))
(br 82
(br 101
(k 5 9 0x22c1d5294155a8b83dab5569723c20d6251841ac447a8e4e9f)
(br 80
(k 6 8 0x45cab256cf22e678a79fc8f55c4c5599e7988f3cc90b3e566b0ad3d88f55bdc398cf3ccfe3ccf6bf)
(k 7 11 0x4ad1b25e9d9ec5f955bca624dc95b1c2fe6f45a492717f371771346c1fc8b558e64dd3f2b1063985591f3d7bcec7f1108f56845a9e2e262a4a1aa714619458cad16c77988f28c32a568b6788da8cb14f9295153726e63cb43f8f3418f73b5f9a44f9562ac4592f4f4d6cf18ef327cca0978db3c9f2ac3ccd655b1e5655427e433d24263d255a13e8d10d4de5e79a0d7f03)))
(br 57
(k 7 15 0x11f639eeb32ec53bcc23623e3b9b9d49ba665e1332b7b97e0bb16ea72b8289ba850341495afde69f1272b91a7c8ab9972b080a34ad2ecee5392f1b207474ee422aea3cac81846bccee22597271969dc7e0a49cab9972b7baac8184464e8f9ecf315a4f94f2fa588d15a53cbc55bdc46afe7629c6b13b80c8636cf)
(br 72
(k 6 9 0x5396651c5cf313b6384b98e2e31de6b10cb58851a0b2744d1e57c87ac41dceaa38d8f308ba599689a3f1786a7c4f94e7b897a9cd628546cf)
(k 7 11 0x1392ed170a363bcc29e364ec22e4ef363ac46391e23d5246d4e23ec746d46cf22e4f6368f8b1484659faf79590f45d1f0d658917235417bcaec612b3bc3c428a33ccee25d97172831ba788b116a718e90946971bc518f79ba427723e4e18e2b4ee53ac4958fd8f81dd1b494c672f79d8549765b2af0315a87a1626ab)))))
(br 82
(br 152
(k 7 11 0x3cd1b14220596fd1fa8694f4ad967902ecf332a85fa4860a9912d82891a274717e9f18e888a78dbcc222a731de64fcac95a268daedfa869a490996122368bc7e9c6524c8c70d6a719e5da5c8327e9e19e9792e33ccf290d655b1e562ecf327d7f03)
(br 137
(k 7 11 0x10303dafe1a4ac3dafdaa4ee36a10bf17f0d1256aa372150be41b54281825cbf7ca1aa140e9620c7b15aab8fca4968ab3550da589f33d295d4fd13f2d228cf504b11529fa687b106cf25656aac515f254a7e421641ed7e292fd95a850f11)
(br 147
(k 7 9 0x21aa108727e1acb06f1ee76a38a4c365f0311f1e6cb828f348c7998ecb81a1e1775743e1b2907b5f92543ca297f0d50be421cb2c8479d16922c428e8a695689f21c918879d8ad639ed7e0d632d0ec74b43559e1ac8755c865711)
(k 7 12 0x10d43d0318e10e732eca4a5d964dd1b434d521b41509e48192b979036aa6420e06a9097242bf21e87a485552b2fe6e8d98f2f4c8874ac4190ebf54c4486a1e31ca7818a725a17e421ecab38b1e0a206cf14e41bcc48e22869ed7e22287a1aa112182a1acb43ca49592b909ee8693d514fd1965dc862e8d8a92ee1ef9))))
(br 137
(k 7 11 0x3546a9ec2a48dab622236a728df2cf1039087ecac7baec1fc9744ab6227caac2c52e25cf625e6aa9c8d9aaa367899105aba3e81a25211325154b51d13114fa445994e4a5521a65a2568789f4ad0fa4be50a21ef925248529329574f28e2ae1e8909f2a51e6a91b55cac43e1a16c8b0fda39edaabf5094b2523dcfd6a89f55d1c3e67a1fad55fd543f5aa3f5568dcae2287)
(k 7 11 0x13b40c51977170d551820b3b90b1c1de7697589ec5d8c7518990459cac54ef30c714288b54cb5184ae2222e76d55390d4043ba5644c4480a1acb58a1c0593da5d5a11b43a4301242484d70313934c154e1a48fc14908db1151b3c88a1a47ad24049bc45214c882a6b014849b91754cf33b88795879a8d1311ac85dbdc1ed2b88996871163dac432d1e45d5386a8e729f))))))
(br 86
(br 132
(br 164
(br 88
(k 6 10 0x2ec7b1668faaa8a91a4542ce6a2ceaa8ac5d029b1558f88d1948586b0c32cbb18e2e5148ac34c77988b7f85da2a7f2148b559f445c9bbccff31cfa27ccb8f93b4bcf32aa46c5e1aa5)
(br 95
(k 6 8 0x1171eca58a1959cc4bcf625ebb4693b39945214b534b3c25c852c93b2ec429ec4bb2cfa2ec97ceccb86873214971fc799ed42a5)
(br 81
(k 6 9 0xd34b9ac5ca5c7c3fe972f10d23effa583b9d48907d5e8ee509855665c9c50a824f8a59a450a6d9e1ecbd32d4a2a4adc9c63c558733)
(k 7 12 0x50b3c79a3497b0c5588b26d86b503cccf4d9172f3291f4368213655c7d0d468869fe9750a9430d1e33c27eaf174be1a24e5729c529276193d57130b326cf625c39a3c15d429b6792711e8d11a73256938a1234e753558479432b22e2045ea865e9b4f88fa6c4dad48d13655a8586f7))))
(br 153
(br 143
(k 6 10 0x44d052aa82b3c82bfcf6971fe1ed9ea320a32c7f9ed4a9f08f3db0c638b0d044de2aa15e88f31cff8286f27c812aa578b89731c63cec90a859e9b)
(k 7 14 0x10294d9c30e268f1170d2421ff019a8679ec9f16a692961aa127a404fa28d053dd1e04bed33525f453289726d92a0d9c5358679a2f0f869355151550af4478b18087ba3e7a2c513aa83b98e33cbd4b974678f6f714abf176528309dd362f469294a6abea0a152eb186cec434f625e5d2fc22d8e86ac5e60b35528452c353ecb))
(br 65
(br 134
(k 6 10 0x89a3ec333c52e3e27d971712e679455ea3e47e9624e4b9ee639eccf81cbc8b9039b853d2e5ef313932d622965e25cf731cf6485e610263cbd9f3b)
(k 7 11 0x89b0cf333c8f137a5897d862628656bd27a4a62619e9bd56571109f8ba5649d2b1273ecdde6cb08f4f92b1ec9ecbd9e28455656c74dde70326e2cd024f4f612f4531ca1799530819ecbd9f3b04b30e562050f0aea14d8329034b3d89f658639ec908c797b3e771f))
(br 43
(br 137
(k 6 10 0x3dcb30c9a294b1f0b322aa194a5e22a4ee8a9b12eab13b4d9563dd2c61957418fd8423e9db3cc30eeab2e89ec7d3f550c39491b9a9578b88f9f51733e765054555e5f0d)
(br 143
(k 6 10 0x1ee58d5d2f0cf97a8450aac4b93e55b2c678973a92f509ec679fe1365d978ab58c6c4d96a2d45091aa5908ab7b885136a507f4d9224bd55633b)
(k 7 12 0x4d4b543d1b49c17a65aab358b9218d8f74e64e23629cf7a5d845494d504fb5b9786791a5a8a12354b2104bcbd4abf11e46a5ef72b646d27aaac6770d2762223991132d374b54c86a433b8ba5e2f42d61a55cec4fb2e4e4bca5a7717163578dcf455d425ea220feff6588889727d97212aab1196bf7982853721136b18d85fd0426d9e4f54b2f1664d48512ea586927aaac67737)))
(br 32
(br 175
(k 5 7 0x13645b1c7b8ce19cf739a7c2c4ab3e8554b26f1864f9ce3ea711f0ce63cae0a1a44f99e268f)
(k 7 11 0x9da0b1f22a23e0b2b0cb4ec54c7e8a1626491a7d23e6b010b59c93ba287b0e69f1ee6f22e8da267f9ac344789392933c4d4219e2dcad378891381d549aa524a5274be1a2972f25297c4c55cad4227b272972f11f2b5e9274bd2b658aa8b59ec9c94a8f2b0c786cbe064347b09b23d9226c8f5ecbc5fa2e7b98e8d2aa86ac6762ad3b1422ad6b4b28a2f677050c74687f5593e478c718f3b3dd563f75))
(k 7 9 0x8aa8490863d062a52d21a6c7c13e5fa866b010ab3e86193e730b23baae3f3d0c795a364884a4ef1350855cac89c6cfa2c4589468d0ee918fd54186775593e12e8b9bc429dd6231c486369da5c9da367767897c7c5888597ced4f0d))))))
(br 97
(br 136
(k 7 11 0x4a489a729f867242c7959219bd648a959908bd4a5218793d484fb1593dd2e3e3de46938fd24b2149c51def298995c51e4a1eefb9b8fb52e3e2427bbee5e1ee90cdc7dcbc7da971f22a90caeb224a516022ab2986d2d2b938a2a9b0d252f73f486c86268312947de6485159587bcbc8fbcc09b3c9f5ef23a2879aec3d9175b24a28d421dd174b4ae4e16b272425ac0ca2bf45ad23a2bde2749)
(br 128
(k 6 9 0x49c49d4690a8418e93a8e1e31c4191f2782af4589352932790c0c1e7210f3909dc3cc3dd2e8aa93c8819dd623ec638ef4b519270c7acccc54d160b1f)
(br 144
(k 7 12 0x494f33ec342b89b28d8e5389b244ee21aa72567da4e7fb1c899dcfa0e69f1fa7da1e57e0ac712752d56829deb21ec4f906fb1923ca0a9b54c7c244ee0fa4db1c9f1223ea9c821371f18e538cea50ee2ac9d26d4e7da4c0c19c573d936418791ee7319d3e3fcab24b03434eea1)
(br 148
(k 7 9 0x1272a49bc54409525ec3c509f63ee1e1dcff1423bc9e1aa3038b1d275e90d49e062b2fd515278fc145386729e1e3ee4e29c8f818a6a3c7710fa4a06a786c4c5592fa592744e1a1dd42145408a354c7c4dc0c1bc7b204574daf5f6f7)
(k 6 11 0x21e156a781c9481c347b9565e91f23eb13de062f4a5c7cac9fefb18f030798f9f6f78a8939530324a21e91aa91ebd8284dcc73de6697a4ebd136a5c7c7ba3e5264e18e7d97c0e1b39)))))
(br 127
(br 164
(br 144
(k 7 11 0x1a5431507740e4a8a9f427ca333c4691f67a6cbb3496b04dac6770d089aaebea5c7cee1e44a62a5da3493b259625ccf0eeab0d29f50d144b8ab18e2c8f29b8f8c71366723e97818a322cbb13e576589f26c8b0cf8a9767f0ae67a5e799273da5d42a5)
(k 6 10 0xfa8fc049788b1ecab588cb5f94b32d470d14a1372517e58c358f031331434b8ba26fd07f2ac9779a265f8a5196695183f98eb12461f48b98e69a5a8e7315))
(br 128
(k 6 9 0x2533521a8fd15252ce518999a60b391631b09b245f62c4fa324b13484d9924f95d421529b1927b1362acee4f9e41dcf61dd1b298f87f324b127d9721)
(br 148
(k 7 10 0x18d4b410d233d224854a8d17a6785f91c6721a8fb1cf65548f997170cb868549ee3ec74685e99caa936c7979043ec34c36760f6cf10d2fcc6a55089b18d7b3312e2961a4365e47c52c36421ecc921aa5136bd89886a957e57)
(k 7 12 0x20a2ee4a19f5f19e5720a86a4b694483d936cf549250ab26e4a7d0a124ecb2bd1593210918f85e9973712128d3647c7c28d9e5e9a40fb2f2c4a35ed562a485558283fa6c40ece9122f3513e4daf42a63e4cd7aa31363b846a6c798f93b658bb33e07210ee818b15e93334c164a0a331d627d19e6911f33c9f93a2e40c979633b639042f65e455620facb1633b9095c1ee3e1a4cf2c6765ecce1b39))))
(br 137
(br 148
(k 6 9 0xa912f4bb2446c3bd3df68687da967b7bb3ca08973dcf63dcaeab0f62048f9428d20a819ee7b6788d1ee7b24e7b95d569124622a90a5ca745e1a1edeea5)
(k 7 10 0x2ac2acfafd0972acfb0d29286a2e21aa54f91b13b52c359e2843ec0c8f9435910325cfac91453c94a25c773ed2557212465164e9794daa89d19e26d4b4fc340aa7d448b2ab9292727467c6c448f7484b2abac826caecf28a9f5490d2ac939fa7bd143f52155a1a246f7a2a6c49d2186a969311))
(br 147
(br 82
(k 7 10 0x3d93e2b90d419e431cab1973d434f32117655832d2ec70f2ab8193b8682ad164bc84878979088f63946692424dcab31de619ec728d21869e623490714090528d7a40ccb15c65a07212f67a484a343c9092131d9703a48639eca715c2a6792baad171565db3cb4cbe1b29)
(k 6 10 0x25ca31e6bb10d404f74b8f75d95caaa4a436420fb434c71728af3808aaa03230fb2eccb31c5e72b10829ed1e2c54e15345e7294c343c91f58c04aeab12582925888a1121414f6c72f602cf))
(k 7 10 0x2367b94546d372c8165ef25b49e44beba5161e4ddfb491f6508ab31e4a18e5d92ecb28425e6e8d98e69ac863c450f07d63c0c5383ca6c8b6387908d7999e694bc36932120687a0a43d7e25ebd2c2817b87311a4f25cb0bec3cccf4ba864231cbf3dc5770a5fc861b29))))))
(br 80
(br 132
(br 134
(br 82
(k 5 8 0x2468a799772f1e65d93f2122e3cd2e2ed0f7b90f3cc8b9650e9b07b4f92f5d84bd7de6bf)
(k 7 11 0x26c772fc2ed9e40cbb49d567d08da353e2348da6633e5e7d5d9174bc2350f3379c542ed9e3ccc9438510f6c93e5564a45fcd44bd1b3992f5dd1479c551a1772f21e4bd77455e9943cc79a353643c8b97626e1ef75589b44cf72fd3e4bcf3618f343d0e850f33488f1dd863dcbf4f86520279944939064fa1e799a50eb5))
(br 170
(br 95
(k 5 8 0x32e2e194574f99e444529cde7370f3468871ecf352ca42349f2ec5dbce2e2ee4eff)
(br 102
(k 5 6 0x5911b23e66a90b245cda2ae8f10f1b95a944a6ba4a4da3cc4b6e6959a69265)
(k 7 12 0x49d2b46c4a61e16619536673cc18666cb8b85596a771574f93865a525591f1126e5ecb539956f3958a2d7c8a953338dd643ce361dc9721dfe23c26e2e8fa4e1b4878d9959e0ef1f14b32c9d861dc3f8ea8755a8c3a8a54d8cf30cca2c295b3cb5256b0a7d1e2ee4d64ecf8d851eaf2b0ee43a2a5d0ea9f0ee53845454fe43d3d5713)))
(br 128
(k 6 10 0x525296697e8512e46cbf5d87325c1ce3687061ca552a33a90b4517649c79a073735899c5c9dc3c94bcc32bf50e45d0f0cb2751843994730f346bfd7f3511b4388da1c39afd3e21d86b5)
(br 152
(br 50
(k 7 15 0x40d2f19e21d8655d8c96a66a5a261214ca22672432d45d134d93344d7e25e3de3e8ba6cabb1a7c33a3633c5ea1e5e2ac6723e5a236478cecf1178da7cc32ac55a528da1ebf2b25245c978b290b3cc30ff46e42a5348fd12f1edfe8dc85323343d91e3fcbd7abb12121c9ba52bf3354a46c5fcdd299a9491474b8abcc10aa5c7d5722643af68a1ef632369bcbe6ac9)
(br 90
(k 5 10 0x479ff47081a663de3e97a2e574da369f22e4387b98c8747a372b)
(k 7 12 0xff5fa346d1567d1567f8871f4cd8d91f45d472ec6190e3dd572b076c9a292f3cc97c6c2ae4e94d3c4f90e478f755cac7fafe6a8508f25e8da7c55cacbb1474cd7ef34692b0e6439fd334291b3fccf1fef32acfa1a43d8734192b439743d9063f91e3993495976799f57b1504d4f87b9cca3a2e7b95d76335e61867b99a3cd3b9090e7313e4386721ebe96a3c7b90eab9584f9e6731e65dbfd7ea5)))
(br 85
(k 6 12 0xf744c8f28c939277ba269f226bb1274850e2eca9214a71fc8726dee89c3c4dd2743bcc1fd4a1f452a3e2632c731f5ee1ac8f1ee3fb2c90bcd0f2b)
(br 127
(k 6 10 0xb328c4bd4b3287b32d9a4cd7e9f08ba4e65668971fc750cf27c9734932659092145d275faec0d2bf5282fd4b2d4d62e076658d6891de4e1465059a1ed415fcce2af3)
(k 7 11 0x671ed2f32c5993626d3f470f661a770f12f4399e3f4a510e459376b18d3e21d872b186978875aa6af303de2e9f30c87959470cb438f74f9872b0bf5a8cd1acbf52bce6e7319a7b84ce2b612269ba392744d7644ca9b348719a89b0e1e03a9cd7af72be1957acd2260cebd66b0c899ee4b53766b3c3f52f9b92fa2a1e568f)))))))
(br 152
(br 100
(k 7 13 0x12144c97bdccd1034390308a772069b89830cffa78c33b9367d18689a4e819769d909174851b22efb2d290c0d9b2523646e0649c5a50f0397836c0c93d16264bdee04f19e274b157272264be4b0322622e9f4d89f7faee4224a7bc4c9088f29c8727e370107b21e5292c0d9a651039788ba370140d9a7b935112584ee4b5034dc9626851212361367d19642cd809fe3ecf74862612797a427bd761ad5)
(br 76
(br 127
(k 7 11 0x454b51cc89a42484ce44cae9b16a7ea66448fe32c3f8ce9b2ba1c2d85b308454ce9b2bafc2d4a4b56430111f7e95752d69294d59083193e2ca1ca4c862af32424bc52c869e27c8987f9095d3625a7e8f71309b9294b2114a3ec557ebb)
(br 102
(k 5 8 0x44c3f521528bb26e9f92c0c33d764f9e71b22e40e5e4f84f92e43c6de7151f627c8dbcdfad5)
(k 7 16 0x3544789f8d92b3ddaa871ee27e061471144c3ccee1b4ae43c6cf717a15cdb032065dc8448d2f439565d8877993efd32843c6c4386d2265fd5caf033dd0a46c3992f5acae206574784395e369f5a84fd1c4f99c81a1c2bc5c438aef313752d3ef78a8485ef13404278e6fd05fa7d177d89f7b9e7156aa6c33d3619e43cbc21e2a909fad5958bf45ccf2ad76237212fc439ec40cfd9b8878dcbc7eb55e6a5)))
(br 148
(br 82
(k 6 12 0x10ef32ec45d0d5d87f29c8779d3c2baaa2367bb3d7621de69b14e30cce3f4538cf0317b1545e5e66a2622e637b84be2a8899d17354bd43cac4387f2150d0f66d5d844692fd4cc819b5e6bf)
(k 7 11 0x9b2148ab34799156690a8721a8d9ee8a9013cd7e22acd1ee9b5da343cd0e4d88191445e267ba1522ab1fe21e0622ebba28879a90140cfd92867a6c43cacbb8aaf4869ee55e06176f7157809770392880d1488bf43ca261772566c0c5dbdc7992780a1cca0cf033dd0a0d246aec5386743bcc4788f224ce43af62ac30f73f68e156f710efd9589b30cbf23687236cd80866c6d0d3f466c55e6d5))
(br 164
(br 52
(k 7 11 0xa78eec30a321cf76aa6c3ed865285ea1dfe1e45e96a873dd3622337434ff5fa7c27c90aaeff146c3328a59864dc85ab0114f618c32267bb3d174d9172268ba6c52afdfebb0c37ea2a33d17a2852b3c8729a6790ec36acac3288b8fd88afd4a22f158693511725d7ea5455fe24f014352d3f43fc9b51c55aaf3)
(br 68
(k 6 9 0x30c43b54468d5439572b17a4d51a44586335ab010ce2acd57b8853545e9e4f761893a2a7eaf4d54388aa3c7eb559a9f0fd9a9173fe2a3f42359a43c55aaf3)
(br 60
(k 6 11 0xc316a53d2b61847ad5364559a9f20279aac4569e2ae56bd21a0e67f99c971fe55a1d360f70d0f6ff09b2ec5db2c7b868577fa7c4fbcd7e45c43aae56a5)
(k 7 12 0x17e5a86566a7c3dd0aab0f64ad0ac3092aad0a4ea1c1cc3dd3626d9a7f328bf334f74287ba6d5626c853d8889948543b540f69b898fd4559a454929fb4f4ac6543af427cae22e571ecce1ed2e4cd213f50e1ec832067e9e687a78cd0e3134846aa1e56434799ec39885b6a1d7ea5))))
(br 172
(k 7 11 0x3ecb4c0c0d52d53343a6ccd8dc042c97a2248da6cda08795c6c27e36b5256939eed5ae893a6f25294b526e8bbecf396c4446d4a46cd589879a4b371365ac6cd58087b30c618a395d3e79cdc3cd3e4d4b50f2a567c6c1dc9f368c327e4a52aae07210b5a5a562f45eb0ccf45df68182baac99c6c51b55e715)
(br 68
(k 7 11 0x1565ec94851135e90eb51ee7eb546791144d863dcfd6aa0c40d862751b23cd5438f755cac19cbd40ccd928cd0febd8a8ab428f74542acbafd6aa7c428559ff4f1ff4b8a8fd6abcc888ab21e1a2ae064448b9aa83a3840e5ebd334819fe44cbf888ab45cbf86a14899ee5f90d44d1b4450e66b553e2470d19690c5c57d0e90c6c28c24a1e965fc460233486cd486b55e769)
(k 7 11 0x27c4fb3488b0c3de2e14a7fa7c874bc2ed4b218d9174bc21edf0386d3c19de6618a5678f31ee8dc5d3e1e6afa666523d0e3cc909ef5f1b5569b1fe438ff435e64452f1fe86bcd9e05788cdc4d8874cd4b0d2665d8852bbfd3ebf)))))))
(br 128
(br 102
(k 7 13 0x11f46c6486924ec9a48c93687b30d7b2907b33cc39483db249f908c90571b59f298dd146488d9ee52851fe4389b3d823dfe571ec875e9034843b90e2347b3689b2bc6d9e5141929b1ee9e93ab33746c99bfd3e05721d370f1f64dc7d87250b217ca291f10f1bae91449e2f49948c3276cf3cc276a79a443d34cb290439954f4ad4ec90b2195921dc3cd0e3dafd2b34d2642d5)
(br 97
(k 7 10 0x1fa354b51134593c4416aa2c464e40d2b87a1c07fd2e5a778f8a987826e1e879988711e43a249987d1a6927793a8c354ce798f30ce51c94798ce519d4b544867206874d83fcfb25156752d439a4e81b54ef21)
(k 7 10 0x33cab22296a4a9aa7c7c8ab2f6521ab294d47c97b25aca1c4f8f3559ab210ca6aa8ca2a3646d0e2a47725d1b1455251247ca48d58fd2cef2751819686d14d3275f9350bb9a89726daa7d2447c9aa7d86499e4fd5d4da584f90ea92ec978dd1642ff)))
(br 134
(br 82
(k 7 10 0x12f17f272823ccbb7f92f93c84176bf9392732d0f03dafcb2bb12e29e76f390d2426d0653c4ed0e9b2fe1e2424bd173c9949b11a3f90a3dafd762767921cbf79ca44f8ab4389ba6697a7d0f22697a2ebb328439ee9f1ee15e2ebb43d3643d7ef9)
(br 97
(k 6 8 0x7725ea713e799298184ce272987a1c5189113e5dd162212f6aa46532724aa08a2c9e220ee439eca3948bb3265ef72926488d1f62a5a8f31f494a45ab21)
(k 7 13 0xa2a2464c8414f97da427c87a7dc68a276872ae6af91569a90a2adab291760eeab87897648f74f8d526644497a36f9a28bd2d4d29f09b91a770f24249e8a6ab250e10e3e5570f2ec3ba6a484ca6ab24fa48c55c442adab2913e438ee2ac7ba78974dbe49a9453292740daac948c4c514772fc2b92f3f89b999454cd77157c8c90d28abcc93a465210e5a8696abcc46aec7996a6aa7c5d84d9f64a6ab2642ff)))
(br 146
(br 124
(br 137
(br 77
(k 5 8 0x1232669f24299b24a589f19c4f95e2a90d1ca5a43171224fa5623d76f7)
(k 7 12 0xbb13ed50f721cf6ab067538674f95649ca530ca3abe8747cac5391e43893cbd3e1767f29c33a7c33a1e9e30ca5a1c909ee46d4b43a7c2154b43b246187f52aeec227ca719c5292761a3c8d933478ce879599446e427e946428959924fa168a1b47521442d158619295b0c7fa369f2ecd222f270f767aec85488a3192ab3e9dc3f946294f64388795927294a3bfd3e29576bf))
(k 7 11 0xbb908bb7bc44156f75397e354733dc672de7bb2d1b43c5c5d8654f89f21e565f84f9dd2b1564f9ee19d1b2ad0e51c5d232712b49d0e0fa67909ee519274ae22c304cd3e9b978651dc8aa6c45c6732936bb9087da7c8baed7eff))
(br 136
(k 6 9 0x4397f0317e4d976f70774ac4297a8948c9c33c9f8185f93747136bb7bc4c4be2626c1b66f4bac8674dca39dc95912a77d887176a39dc23ea5d65f655a244bd3752eb252cbba2a6deec3)
(br 144
(k 7 12 0x8daec4399f030d58193713ed52ad4b2719e8d8a3a24f70fa1f491448f74dd049f558cf1478aa0626d52f76ac4c40d0e3562e46d034f91b2366ac0d9ecd1f61477baacd5898fb4ae1e19e7b13a4ac9b6acbe06c31561d5694887f2c71f1533351d3e099b49944cafca39474c89933a6d760fe439d4cd152195760ae5d9959b6113f1f07d548675da6d92ff)
(k 7 12 0x1fe87a1c438874d83eaacd53fcef130d546e0646cd5879fecd04399f2b12b46d0e53e2efd0f61372343c3c4ed9f03668891569799f03296152872ae823342ae566319aa96abde262aebb14e51d377d8bb7bc540c92ec573bd5e27030cd448a35388953d2b1ee9b43c3d862449791b66b2433a2e22c2ba347b5faedff29))))
(br 164
(br 136
(k 7 11 0x3f47ea1c2acd59590f3ccbb28a6a965372121e16642bf0f227d0f439e621d21958870e66aa7d7f271364a449d0e48536d5a3849d4ad524f454f89b5d852aac81a422ac9f21dfad595c4c27c43bce4e485130b5348fb271274f977453b83de8a9f1f70f24ef344887a4651def2910e7bcbc43e8b374d8f34bc558676ac8423c67354b581a427ec4c7ea1e56c3)
(br 144
(br 127
(k 7 11 0xa513749d962968e9f065b1b4b09f33cd20f69752964ca0f7150f67507b4ba957e267150fe4b83b33a9536bb065a28651dc3ea6daac90cd6a86904b93e6932b344ca822267e7d8a8870ff7312e9b10e4bafd4af3)
(k 7 12 0x79ca4ab35606256f393a947e9e63ce1e3cc9bad495936a514a192799dc79a6c79845b3ccf2bac8fad581b0c8b8fb0f394c0d0f529294dcfb3f4f38a8f3277170674bc35bcd0e4ac8b20d9e1953f036ab3455d4a10ec34e8a55587d0cf0319afd0a721c9f33ccf2b07727cf61949b33b25ab13))
(br 148
(br 102
(k 6 11 0x1e69b4ac798d57ec5c195761863dd5e060cf95992d57bc4c3dc61bf6561a47f99e619957606943a3412e939ec8d12e694586198c4543995e7150fd438f621d862fc61995e70f)
(k 7 12 0x1923dd9e43d564cc81d54a2cacc943d0f1322a25ec9a2851c548aaec8abccd2ff1fa1fa79a1c79a8cf78a899906959155d99241115a3a5645576690f7aba5f458995729ca33dc7e9e68787b0c7e9e645e5e43d0e51ca7aed2b29a43c3e264ac8987f9ce2ebb1fef343d7ea5))
(k 6 11 0x1ab130bf28dfe256519eec38784ae8af71ef3343d27898999aa28e95b559e55a471308726d2b6a8873d92b24633e5693c4d1e43d46c31465f8bf4f8bf5dbfe2af9))))
(br 136
(k 6 9 0x1857a2ca56870b2bf2565f92b79c9c25a8a92d81a6e6e25e43d6656c3096a56ab35421e564dc6c9dca606256d546df313)
(k 7 13 0x3bc4c12e43a771b898ff08761c3d1b969372c29797eff07d4da562372fb9c4e2af90439866a9a4a524448c6e2618643936549768ac4c21d862fd4a66bce1e17f272b2c30cf8fb3467c4e0619b2d4544384b90f734d42ee5a8ad84ca4d4ee0f6bb5f82ba94c912e81a4537130919689719d3644ca5a8ccd3bc7dff29))))))))
(br 128
(br 77
(br 102
(br 106
(k 5 7 0x13b3f4850589de771b1924684e4eef358889234c91e53f1f13b92a520fac94a64303)
(k 7 13 0x192234da2344eb26422c481a669db25520f64f9cc649528f4a411e872ca748b251e66793e3ee1e32e2e22e79ac49f8f8a733c8fb0c9f0879d91f8bac427d1230c874eaf64a27446d1f23f1784917649f28d23e2771747e1e45c4eceef3196878dac48d86f21cc94eaf6aa6510e4dc3cc6ca3aa691a3d3e85129a388d30c9f8f89d0c38fca6420b29d0de3d93e43a3e1f05))
(br 132
(k 7 10 0x2c43ba068d0bd2344d5557fac6762c48d2f61e551621169722ebb4684397e4c50d58cec9c9770f9a8a310e5f9468d0779d85d8db3b8da3eb1aa99443d0e11b1743d7e8522e4ac65c5d162161e2fc46a1c8f90d81ac676b5)
(br 127
(k 6 10 0xc712582c7ca285562e3e58f3910e63cc463cb6971b18e2d4ee19c6a96ac716a77a58b54a479398770c91e64a7d54855a527720a6a9352e25c65c5d7721)
(br 97
(k 6 10 0x4ac51cc796c8c2a4ee2d4a963851d2ca992c7c4a6b216c47eb2829a44aeb2bd9c94523f05549770f21e4364a19e42194a5a43252d6624dc1f66f2128f0f21e1e4b192c7eb303)
(k 7 12 0x13755c3db1c31e5651cc791c44132c782c7c35656356462d467a8c3552eb18fbf41e73716b47888b5496462c63f030c71b5566793e05a90b174f9e67a32c4e66f1140d3b0b53562f3d24631ebe1b6774b4389924abd2664c8dad55186597a9da1c8baec43a4b030ca224776aa5d631b28e1cc658b91f26f039a8b2ce44f9cc8baed0392845d769d828ab11b4f9cc9dc0d6a45c9c87325cd33b11a7ec7dab21)))))
(br 95
(k 7 12 0x14b79a7665c345896a6531c5488b9e68d2153e7304fd5c4eed325429962635726292da427d767d99686d14d21533b1aa1769d11aa99d9a449d324f834a3576cb908919a65a276692d42d533458a92ccb19da1612ff13b0eb2d40d5211242a9ca36a89ea425565a590852c8f2274d544cc491acd3ecd)
(br 101
(br 102
(k 6 11 0xa3057a98f69d10e7f828e2e7721d3ab110548e4e48d1f45c1dc9ca92652c92541513274e923166aac5e360ee49c7923cb32971f41513390ee15d4944cb5fe9f)
(k 7 11 0x43a8c6390eb111e0da6b43aac8693a564e228c7947888a3eab1e512267392675913a90a64ca9f127485564f9462ac21a778ba769158893bcc939633b07e96b4b4ccaf1743c2426a3b94643c5c51c7e1210eb328cab08751d2c5988d559ccbb9089c9772104ca8cee438a363d2e3627c3ea1c4f95627cab58947519dc23c87558875194523f4b485054fa264eff))
(br 89
(k 7 10 0x11b08781d1c43c9bc6d0f3b276518bd4ed1b43c5c12e53cee4613f032f445d1b4fa1446d0ad59e82b9ecd512e5897a235ab1727c356064157a8744b3447d23026a352f3b908b5336364150903dc7df60d2979dc8431e3e66c6d12ff)
(br 102
(k 7 10 0x93bec3f5ab2b10e1f31b1558d9a59e33c87a36876a889089194b68711246d0ed558cec224a99aa75678fb1224e91f2b6183c8cb2b46d3f1f11b4390946d9e1772746d3e850c347832b3c44b0e5221c1b4d2224aecf27e3703)
(k 7 12 0x9f1059591227ccf20c4eeba90a64ca69276274573e4d54c91721cf35891b3ecbb4f9dc438368d6ab588b127e0a850c7909216789e95d564f486c853e46c318d6ab58c0c558f347d1b3585ce771b438c933c95a3646e768734895a36874f88199448ad48558c24089a590595c9e2214793a72fb1474b0a2c14eb2b8f92515695cd48923c2572743a74555224493d479d606c3))))))
(br 134
(br 95
(br 121
(k 6 10 0x163031154cd961064914e6d0d6c7819110a72c89734953214a676a522a40d3310ea5948cb4bd374cc2ed2f3b90bfc2ee5e2959626f03097a5c8752b2c92878b52c45a8693291a94a967709)
(k 7 15 0x44c4399e94c9c2959e32e2f090f60a51f2652269b3b43c3c45d362127d2749791a9b6792725f031521ed2f2ca147f8838bb2d4abb0bb81841a5f03266cb2c8819e481a2224299a06a52d485a4964894d8cb19731053d2d07111115d9f619597493e64e0b2448ee34d2497c0c2ee4ea5c462649c5722e5264ebb293337f899a5eaba1497c0c36a6649d2f0878bcccca42b2e129f))
(br 77
(br 132
(br 139
(k 6 11 0x8717a2d4ee4eccab10cf2c67626aa29957a531ee3253158d5c2f50648a8c5545aaf5631b05e9944fa344fad6720cabd5d91f2f4b564cbc588a34b9553250e21cb14fb2c17a5722e5e1968b43d62f3)
(br 62
(k 6 9 0x4b98ec9272326363265e8712164bfc9c9f22bf1b44d1f648a92368587aac5d825e8b1364b3c296421633b8d8bb2965ef3)
(k 7 13 0x13e5d99287d351b0655d9932f10a3b93b53bcc4893b4cd1b14e7bcbd762ee1e4ec5390f2f799922ec42c3c458a59da1ef3324e214b3b4cc9dc7c52cbcb2510c943cf394843e773d8d8f32771f1e71b588cf19f3b7b8cf19267cee276f087087879e6515283de67393cc4393b7bc3d0aa9)))
(br 152
(k 7 14 0x2ad1710355a2f691177b846d4e439ef6f45cf21ee852f5034490326697bdd17b1a7c8aa667ba2e1eecf45cb21bccf14e7b9338ba7cf2bb14e4552122a6922a891498a9e4fa455aa8bbcc4bc97c541eeb19dc94fa29611a5a9a6427bcec4395f8dc45aa276f78bce44bc3d9f44dd5757ceed59d9963cc8733c21cfa5ab2c92af63610e6396b6f055a9c97b1c87929f606c9)
(br 127
(k 7 11 0x4e49ca1c8baec4b897b2d0ef31aa5a95718ec92ec638ee9194897a971f9cc0c3e9aa4f97618e6518e438eeb53549d9963b8c70f62c4ab1527bab9de4a6a9f5922a49da6e8709db56ae7720635413cb2a5a48a9354a59da5de721)
(k 7 12 0x484137278f24394ef390d2425e6aaaf2179a1f2921ef912f7b8ee43c99a5ef75e8f31ee63cbe064cd234bc9793348df2bd24256d4b9cc7c5491f4bdef11a2b0c4cdf2454819f29f1f21572981a46aa22a88a4246df2cf30d762ad5748c43aae54cec4ed0e55d5610f4f4cd87292669da36f9878bd4ecf914e4eeaf0f25e55e530310e46d4e4b93babc859313))))
(br 101
(k 7 11 0x1171628727aab1929c899ce62e9f0ca21d6a27d0a13e58a14b548843a8c45df2162919daacfb0909f28ce219248aaca324e439098ba7cca09d64aaca326e5be4e4262e9f3bbfc8b92310f3310f3b0a384c5ce2035bccbb90d249dbe479ca47997611743ccca2cbd21b0c24ca21c9f1219d8bb93ca4f91225d91722e654f88779c267aa5)
(br 83
(br 68
(k 6 8 0xb121c45a7c8190aab081a7687878d523e4be067d64c4c22b4179879ac50a1e6b15ac243548f3cd5649c81cbdf6c3)
(br 50
(k 7 13 0x1214bd3d1f2649b4830f929647a5f494f949879036484be06c9222f9489490ab87be498a92c93ec4c81858cec9da5f03488cf27cb11e69da1d0a1f2ab1e6b13ec244a5e64a49dc263e4862213b4bcf39ec254981a9449d234bcf343d0a49e221094e51e79aad4b8f8849b443d0a3ed2606c3)
(k 7 12 0x3ca9491087294e68514a30c9125e79a950a7114a29606186bb08797ce50f212f3429f448a2214a67cec4190f4f3491b44d3b13e44c87a4a774f12243d865294943cf50a094a729d6194a488c3244a59ec7c9d99e24f4919f3ba78f94e42ed0f9da3679c267a853894c554c943d1b4250e24e856189f30c58c5cd5488a346c45d6b0930c61a2e6aa44e218691116c93ccfa77)))
(k 7 10 0x449569745c3252e7d13e8799243cc93e92921ef9324ca2f5128713e27c1ac8b8197a8797858b1c1f46564a1e879d8589469723e329129f17a878bc245e8b1848652260614c9c9f28499443a253e23f2103da7cca44c0d92276abc5d76ff)))))
(br 68
(br 152
(br 101
(br 90
(k 5 8 0x4dc5c325363dcb148aac4ad3923cc94d88f4e49184a1c588872c52222e9392743c1592ff)
(k 7 12 0xb11fe8d32493a36334318ab3c99b2181866c7d1b7ea1335066a7c7baae12851f67e864aac8fa7e0616339236484bf81a7c5890390b25ff250b18b9fe55893a5aa5aade611e45d569b17a3cd1a1fd2d4cbfc7eb353f1515627cab43819d1e9f10e7b93245cdaab4d8f3156c92420fe874c94b49ca3c0cda9f7f8a32c42466721d2747a7d9b05))
(br 77
(br 94
(k 7 13 0x4b5033353e40e7264881a7c89b248b250674f855a5de63351396c54978978990966a14898c9192fb3ce3615c439b4c7819134bc9f2c458bcccd84840d0e9f3cccd7e9942b8ce6387e99cc943ad4559e60f613d1f2d438619474cd3e8f0b1439573f53eff3392f55e2f05)
(br 129
(k 6 9 0x18e43b244159a9f10e4f92f335864a51b79a9c7990221cf38d88719dfeb1044cf72ba451e193258d85f79aac46cde6188f5590eb5)
(br 66
(k 5 6 0x19e2ba64639ec53a7c9e84fc2626828aba229122e92a7deeab)
(br 45
(k 7 12 0x4251b273253547fa2e43ad5050de4f8c92d45a992ff24a66a7d321fa66a9d9e23c63c6d56455e64bcf314e8b8cecd82c7c3cdfa2d6123ce3616779994d52d48b903059c92b30cab27ca3bce2b1120a33c9c9e6875188f46cf35587fa64c318eab21d6b2d)
(k 7 11 0x33a7cc722a7d19e7e9397bb54b51464f96619d8e45464c94fa0de4c93f251331506d3793e45d0305668a31ee66a2b4119b2d325aa162570ce649bd6b1f1fe82a268d8a346e2e798c333c51a37173ce224151b45d1318667a2e4f905959e711ab917264cf414f31625a97c27cce7b9053254f258f8c94147eb5441592b31aab1139325fe4e4c943ad67669)))))
(br 95
(k 6 7 0x27709276cd1093354e2c467a9ccf2b0b63d845a4a697f87721282a1445c0d9a9f0b13e90a9d85b1ec52cd2a37f88b9dd9af3)
(br 83
(k 7 10 0x13e4395711105458cf2ae4b030d54f9564946acec93c45034386a9572b24249606c93ec4c48834b3cab5a887256b4b3c8daaca0bccfb0911542492c150a4550924b058f879aad2b25e4a5053ce2afb888490674bdf72581b0c6499e3ed864f8829bc9f2d8fb13e55414d53b88dc245899e6193f0542833ca44fa3c4f92564c6e06cd)
(k 6 10 0x20651a1c3e91b8b9564ed0e21d052f59a7fce44389721d7a1ed5f1b48195d56910a3928bd21481c952240d0e226819ed1b66a7c27e0a81855a5c46d9a9f206878984bc844b51f90c6c46c0dfec9)))))
(br 146
(br 127
(k 6 9 0x166a9226ab28c3356255a529122a54a06236b366a7c8aa0647ccb5189f2cd9a09a34a069b13b3393ecb908cf104994ce0b39081a6d624151307749d97215590333466ca53920666d2466c8566c9)
(br 102
(k 6 10 0x2f45ea7c3561e81a36a7043cad0f54843cad0f32464c7d4e43c53b25672917a6589b13f2b8785994e51c5df616665a7493a768f82ce4818a7828cf30e8a21cc333c81a7e6e45e3721)
(k 7 12 0xa32ac5589d2ae0a2ae067da9c558d61aa5b4792f276819a4bd5992b43c4850353b24fa08733cab88c9c8519e55c0c4289f81acd223f51548440daa6794757d5755cac55c3c96a8a40daa90a7c1a4bda590a25e8729e06c94dc4c478a9438c77d882c7ca59531121e8a9059caf5ee19c43ece873dc43b1e062ad4b1278894b8fc144be5618f2f4d95703226939054792713b219787551bed4ec3)))
(br 132
(k 7 12 0x8d2c446aac5186796c852f4f34d8f31d5566b09b27d6221d6a1365b40c8baf47993ecb409033ce53670ca2ad0a204ab8296a2c4cf27c4a656c346cab5383aaac9f65c7c2d4bd438428992da9d9e0a3bdd3643c3c439d45ea45562d4852f4a76183357a651d466a144d8cb43c153e8f08d91346e5ebd32d0e2c4588b58dce50f8b843d1c40c5aaf4ae9114e43c3d560ce9b45d0311e55c4c8bc6d3eb3)
(k 7 12 0x94c3d0325305090d1d0f324a2a1ebd599212434715647cac7eb242f50e4f903215570f4d867c6c3d93e8f0571ec9f8f89740c8559aac40e22d548855c84a2c444ae22d53ec4c1453aa9d217d8ab12b5391e10aa77dca61e29c5ac860611f3917a0eb1f53ca60a27c6a96a5720687a1ca28a96abdc428ab21daa87a9e22c30a30c98fa9c818d587ace520ee658b381cd47dd1642cd))))
(br 146
(br 62
(br 77
(br 124
(k 5 6 0xf746d171ee0cf2b8ab0c48863c6d92ff29690a3610ebd8a8d54adef13)
(br 100
(k 6 8 0x11711b90bf4227575588daad4e48d2f438874bc9790ec363c0c8191ba08a99c88fc0c0f7573b98ea92ee42ff)
(k 7 13 0xcd7ea2681a1e871ab17054bde26ab1473de2687863cbe06c304c95d76ff121818bb7b8bd33c97c0d2325e9b949a2bdd8640c90a8a5dbde271114e638cf32d137e852965ee4be060e681aac1aacf258cd40cde3d87333491c0cf72ba65221625722e6f1e47f9863dd9e690577fa6577312565164687853952cf7d87bc8c9aaa691b0e0619c40cce45d76b10ee5acce5dc85ff39)))
(br 95
(k 6 8 0x52b54879769d11721d4a790c79090331cbb98a64529114e98ea922e4467618e8765841a56d589be4548fb4eccb7c976ff)
(br 101
(k 5 10 0x1172ac454fb3f4f9a39763dcf995a9410e9d588bb4cb342ee4212155946c719287a789ca8ceeff)
(k 7 13 0x45c873dc558d52ad0f4f22e43b347c881b24bba4864a1cc7a7bfc2662240d56679211fa878bb2ae074f1692ca42988fda499481a232b3e54a3548bb243562e991fa87a3681a1c9c992cf6687bb5428df24793b445aa8da1c649aa2374f7cb3c2c91b4c903649aa1e481b2682215f2ab8990f18e325570323e3e4a91e6220b2ab81cf47ca3e8196921f493e62265103489dc3e50a25ec7818ab88cad86a7))))
(br 77
(br 124
(k 6 8 0x45cc317a27e4618e43af66619ca38b9218dbfc27cab8a94b1772146cf79d845d47a5bf5153dd7b13)
(br 100
(k 5 8 0xcd20643c63c0e928d043e92875985721f4955a143fe8a66aa4228cd54889a0b313350abd)
(br 156
(k 5 8 0xb18bbed032069097b0521e48e06c31177d8bd8785497b5382b34589034ce0a23642ff)
(k 7 12 0x81a2a20cbb1cc9f7eaf42ac9f8fa2a819e42ed1a30d3a529033cc8428a62429625052d1454a1768d0a731e06a51feb13c8f740c7b8f7479fe9f0ff8992d3de2ebb067aed3a6a833aedff2134d244e8b16687da0d4aa910f8f88d296061ef4542852a0c455173dd1a52aec61c3e921572b3f51b19e61aed0f40cda35487b0c4197687a955210f2f30c819fa879ee829a45168282aa57b29))))
(k 7 12 0x81aa49d1f2850d2679394f9f2649aa9114b13a54bee3e3dd050fb9cc3d0a2429111e9d21606c313a549aa214a4a74a961962244a964b3420c48c7d03908fb40e922074910a819b652215f2a50f9429034a4c93e52210a872444e4a38aef94f8b15d99221d22657f85891b4917b392a4c966acc13abb042aecfb349527ca7dfe274a96685dcc43fd0a21e066b081a7d1a42bed4abf)))
(br 95
(k 7 11 0x227113f452e2265a769b98f0919f03097996a528ab122ad58b8d531d0e2748ab559f2b1155162e20434a5e9d6788bac48aa2e45c9784a944b8f6997faec4bcff4dd4a8b88ba94790cb7fa662a29545888265fea30859dac4444cb24a6e196494edfe40ccb63a9612f3)
(br 77
(br 132
(k 7 12 0xcf0ae3594e51a64ab0ff8fa22334eeb111733d766487faf45dc5c5eb3cf3b39174520655d2b3ce2e8986488acd8dcd44c90e21d7a3dd1355a142f4ce2f51733d063fccf5d8cd79c540bd2bcdd0e3dd9e18e871eecf2ae5612e2bbfc7bb3d7616534c84afcbc65ac5e6a5)
(br 100
(k 4 7 0x1172963992e5d9aaff17703)
(br 76
(k 6 9 0x1152ecf72263f4f78882ba96068ad9c819ee9690a528bb294d5908a72eca996335176a50e6d57ecec46dfa8190a2072f12d43bce2a0cf3ce3efd455aacd)
(k 7 12 0x35511454fd1fb5510e21d4a4556255cac8b99ebb10e6691558bcc2ac32ac481a1cf7888cf21cab2f43ecffaaac62b391aa0d558a1cc333e5614e4392e4edee811fa4edeed531d061febd1ee2c5ff1733d7625c4b62e888ff8aa2c8d8d590cede6690f7a28ab2c479a95fa4d4639962acf381a96422947f956b11e67fa2e2a79))))
(br 83
(k 7 11 0x46e133b0ab32a469092f3ce2a22a418dc0c8d846cd54cbf455c263e3f4a091b3cccb0988890a12a526a46d5332a66073d2760dec78191b356223f51140d090c752956619e4c92088fc5434bf44ed624ecd3092127ec443ce360d6f333cab2c4c363c0ccb2b1177d8c381879d162223735514a489db3532d57e91b2c4c921ccf2ac9d8d258bce1277)
(k 7 11 0x11540c25d7664bfc9da2a2ae2e26637090d54c9922371712e2b8439ee8ba1592ab84cf425cab28c5da96123fcf38a84c94a1bd4642556c70ff519095593a52a1c822c4a3212ab1322ecf384a967a122a321242592ab3b8b11e631d0ea5212505ee58aae56cb))))))))))))
(br 100
(br 126
(br 128
(br 102
(k 7 11 0x10a46912af2d42242cc8d5e24a892157a1124b8af47e46d5588f30b25ea3e47c8d6a9b2466784496267214d58b8356768dc5d234b93d2373748d3eb32521c4b112144ad63646c67ced2b277232d51e13b59a468d2c491a3e896aa9c2ed7a0f6466475507b5797745328a2abcbb1374f90eb34288e87f25e42b11e69d92e91abc91a2e4493b8cacdaaa1)
(br 88
(k 6 9 0x22e55a5c9f84dc76465d87d314a12250a51485142d523ac54babc428bb215662b48510ec54bc2440e46c3)
(k 7 12 0xf38d8b38bb5c4690a5ac246aa8a4292e619170fb1b6b8cf0858da5e1219e4eccb8da3f09a59e425daa29ea11e45092e5999e9b8e862936cf1370e73b62a5e120f6ab1174ed66612367325dae18a50c8d87212368b92146c1a6328da43652328da7b412328da7a40e42d59d86294323618216770f13b59c5c25cb39dc6dae2cc9db3c32e969da562f4b3284c58da5e1287)))
(br 80
(br 140
(k 7 12 0x1330c25dc4c7c96643cbc919664cd233db344885d92eff978911665597661899d43e6262745ea469613a48be576276af0cab348d9b251669792327cff30c872ae262adee425622bcab2cd23122f992a1461825c8730acc90ac5fe18485899132c63a07b59d245995e32c859ad5)
(br 132
(k 5 7 0x10a9722644ccd32d548b87356a56505210cb13282428876594147cadf2c5)
(br 144
(k 6 10 0x7511d3d840d133ccf6af0ce3dacd9ad51867f8971ae4b9863a19c5d9ed22c507b668912367fb35662ccc32ac8d8677faedf325)
(k 7 10 0xf73344fd2366c944952f6b85ec959b1b0ce929250af2ad12c596855cd5ab1316619a7ba4e761aa1dcd742c4cf755c744894524459c765e7b85999459b545e8bd91897a1c525fe979ed672566ca4a48339aa1f50b498ba362c52f1ff1b9291718a42ac430d0a62bde3a28a85314478ce6a8b7a3ca299cd5a4cd45bcc21dd1719d762d31d1f49142c9626f9))))
(br 98
(br 88
(k 6 11 0x40c89842be61212343b2d031f2857f89193d7ca149ca255e9f1394f433a255e6191b84a4c3090a8486589ec8cf659a067246cd53fc8990a4449917425133fc6a8f73b488ab0ee7b27a44c6d5e97)
(br 144
(k 7 10 0xce9313e19d268109199e814f8cf4991b2acff0c2750732acffa49e52ead1fe13e49ab425d96ab6b93b27c2766732caa9757a2421cd5898b333e1227c9721c1f556777f87f94e1dc9355a5dae990cba7a7a2ccaf0ce8d9aaa72083dabd12276b31875b13ecb14ed510348cfb579eec291)
(k 7 11 0x30c7cb5d1d4246b8ff35cc39489ca36873dc45dae7fc151db0a0447d2345ee21ee82d850220aaf5e86b21c3587b828d543abc4b96667a9e5212f3590eb314ecf84a4435c4ad56f7878af27aff112204bd4bb5e361c49109121e36b33e612043956852f53e53d2c48aec56956578615ea5e2741)))
(br 86
(br 88
(k 5 8 0x4f90313e8555c4c4b89caac55a7cfaff11d65a068f87f5989ca471f4ba6c4983dc7e46c3)
(br 144
(k 7 10 0x26c9740c7fb2c8192eaf0ff44a464d5054b9f457a7e227351ff054b89c92e3ca6d9f1f11744d1267bec1dcaf4e9262ac9314e1dd5649d6d120ea9ecd452e5e0d249cbe7695c152ed709b3f92e44c4d92eff818d76583da649727d5eb3)
(k 7 9 0x1a4d730d0912e84c4c4a51d6bbdc2bcc3a2867c5e721ae7f95f058c8f71398cb3e1213f2473934a130518684bdec28111227b1b4b8c33fd1d26a7d918d71fe35ca755d2d0311b0aeab0eaff30a5e2741)))
(br 140
(br 88
(k 5 10 0x3d8af919f27d0ee9d112b52726692ed519a19a895a8976aa9c2244f9f50ab310a10a48bfd12cb)
(br 72
(k 7 11 0x772bcbd0ce3bc144b8f95a95e3ed7a5d1213e4ee40889a257a6b17acd0af358af439eecb14122442a3d5610aaf27aa9aadf2d70cd449054b91b7c91f19ab567a9c658874284fd4cfb24a336aacf5e8cd0eaaf16acb16a828573364abd0f6558cd4fa151254d1f0ea82abc369f2853e9393344793e43a1454cae4393eaf13e43b2ccab3)
(k 7 13 0x1364f99a8509f59912b51551135da962cf029c994aa33cb384859b5482a74fa20a9b2bd092745393e14f133dcca1853944ad6c28112544842acc7f9ae21ca724d9a895ad0412ed75586b9ed5e0eaaf598b36a88f8656b86b9dcfaab2724babc3eaed3a3e4cf132b30cd24e5e3fc59b5d960e6af11ba6b5c1bc874dbfc2bc938d9fecd33a256b21)))
(br 146
(k 7 11 0x15e53c8c5594ecf2cc35a3689be415e53c8cb3226f948d041cd567c89159c84197399185326d6624caf1fecb215f2b109cac4bd29e462f4a767858ce54152448af5662345586b21d6653a4442ac5f2710f948962908b12cca72829090353aae260f948a42af28290aac8190ab1162206559088748acdfe2c4a71492f68246cff90acd9a89)
(k 7 10 0xfa42bfc0f675415222450ad70cd488910ea6ab34b635d9613e9142acc32dfe6b9414852250426ca7339272166ad44291f32c7ca15fe272d566ac4669393e52222e2063f39588cd44c9ac6e821f4752d43a81277b55e36675ab3642af)))))))
(br 101
(br 132
(br 124
(k 7 10 0xb10c59dbfc2c67610ec590cbc4993e2c4f7485572b1ea2c4ab27e6e2421ad2aab4b84a98a50a5c204955a90a35155629ea6143c6c4294d554215621e46d215573d4a885087488db5550848994750b3399334b8915da544c46ab5868b51fe27b3148556950854f88749ac42bcda42a858b17)
(br 89
(k 7 10 0x9f0976b810a636bac53f1b090ca66e1224acf49ea1e36ff09f2b9ee4152e25c4ba7dae40d1b43cbc5be6ea79579e9314f6a643501121629844895e1bc5739d4c4b92a489620dad721c338c6914fcf697170ce4b8978b88d9fd0f3b)
(br 75
(k 7 13 0x1230d13625632a11224d89125e3ca0a7d23640a553ebb13e244a13162e0fa91285e6af132388484f72a90a82a7731236f53e87d21c4ee42996292122e6b2433b1d52aab04ad34e25088bcd44fc360218a611e642ad)
(k 7 11 0x11eb510338a9a3fd0a29b2721526b11324283ea64952c492504b19d8b13dcd750aac4794224e9f5d897a54c5215622a71f1e6a9c9c1feae7bced5606197af43a88f9fe76ab202af1164290d2ad2ab10e6579ae938c24bd0aa123e163274588f9fcaf3092113f271025793e35d5680c7cf22671f42ab69a7b))))
(br 144
(br 127
(br 93
(k 4 5 0x13b0cf471f218b4b4fc5c4c53f27)
(br 89
(k 5 7 0x9943cec468734a9335d0952250f0303fa1d2a1aa874cad481a728b8b56b83151b172c50e91)
(k 7 12 0x35c9d20a929aa790fa4a98a929aa46cf948e2e2732382a7c1fe460f74d48c9391251646794fab410e79918438ae4cb5d120af317cad43fa2e12a629222256b3d2467c985ae1f4b53145a92b3d43826512b52744e9ac48cf99b9fcee18c5f1e44aa4a911dc8793aacad89d9d89d2864e15d411eca5a3681a4e9f10119d6b5b4485691367286462345aa247d28450b15f2af)))
(br 107
(k 7 10 0x21a9118a791253ca748689122e48a7d8a2467b27d3aaf21a4352ab3099c084ac352251d294e89521ac513e1f462cc563053caac2767b82a5225e9d92e91c344bd2386c14f2ad10143536435661e62ce769195b0d40556b5)
(k 7 11 0x4c6061dcf7156978682ecab98c0c97a470d93a4450855a5e1a0ee9d0774e84f9f27d254f2ab12a4eaec82a06356022467721e1ab598a6c4b9564350e10f014342d61b410c221e1ad50d58bbe4822ac80a1b231f6315f3178e8949aa86d3480a1b239391723693a1b5b079a5e3e938fb8bd3426ec54043e98b3d8bbe4286068292786c8e8aaf)))
(br 90
(br 124
(k 4 6 0x7fc644ac5c9ba2e3fc98a02f543c6cf7)
(br 152
(k 7 10 0xef0d10346d273dd56f520a8da069b25a8d88e962ab3b92724f1b47bfc8b89b23cb3a961be0b2d7f92705f3c873216d31b1ee82cb42c60a86ce556d725e588b14062e4b4126812fce6320e3031ab274e61a56d2f45c23cda1ad664921b3b08f4089d3697e3687)
(k 7 9 0x8dc04308f59c848c9cf5272ffadc643d606314d7102f5829034368211f278c823d56d710547abc8da6c81a4e8d91b7aa1e03230877f9ae12b1d236f5408953d50d12f86a1d224e44acb4439ee918c8873dc7ac0c4a90effa08d725a8da1e02b3)))
(br 150
(k 7 12 0x35c80a62ff20a7a882a7dfebb1ae131abbfd2a1ed034048da2ef9439ee40436cc60aab04f4fe877f882aad1b2d2256ae4f4feff6b92f48c6b90f1b7aacc809012850e4060aaf0ff508ff4147f9ee82aacbb988af0fb0580a7424aab6b887578b31eeab2ee622cc2ae7a2be966b0f98d8b33e632871275597610a27eaf3d59a55fe3d457c8c7aacc5590e7bcc60691)
(br 156
(br 72
(k 7 11 0x4aac6627c966fb0ab4a832c656245c58966d70952f5127c966878dbfc438877c857c5c4fb5c875988713e55a552e254871633193c348e92f868ff3d56615e59bd6462ec43acc43a3aab12a62ac6630310d5888745d662770d3e556f7)
(k 7 10 0x1232ccf91ee464f538d04475055698a8c8919f2ab1f282abc21e36b37aa043fd2a829055e8ff2068dbd5661ea6ba54829ee5b20a7f55cc4579056b88ba0a7ca7c957fac407d35e470556a3225e1a4351924a8ca0a81c8d6220a1ae4396d2a10305434faab2ec4d84d9ae7b4aac6629d))
(k 7 11 0x1fea120628482aacbb1421e4fab17fcc425e362b5052c4872be4f010b3818f78e88725cf78682ce36ff24b0394827cab2c4878dbfc4bdea2f64b032368b89b92c366215e21abb978af4390d58c6df291))))))
(br 121
(br 132
(br 103
(k 6 10 0x438eea920286a6c9d836a34a92369162880a1b0321a69256f55aa9c25cbb8ca1a136bd2ecba9090e11b989eabb66a8480a0a2770d286422a48121b212865ead)
(br 75
(k 7 12 0x12fa6bd4af1413eaacb108ca1a915797a202869eb4d549629b0fa8288da7697c35013a8a915c8d857a5a352f7aa9c1ad3b0f5ada767b5487b55886c0c9886d86ced629510e6688517448a547ab35761ac951eacd5e88ca1562a11523c84a92f86d34e24d53d2370d21a95809421f4d70f24ac34a1908d743562ad)
(k 7 11 0x126b10b2cad1622dea1cd275091b18e8dac67615753e366b1628b81a9c5885710ab145842ac542ab0cd2f480a1a43deaa94d87911e266714058ea923686893d558eb14a8950ee6ba6c6ba4c54905266f530a3d5a17a3699a652548510e4a51b66a5ef55083baec256362ee4e50aac24c9da06c74a88ca15421e4cd4dac6627b)))
(br 144
(br 86
(k 7 13 0x4d893448a3b1cf6434d54b87b3ee4e0732b926891033ba4e31d277d8573c8c71dc8695d527b1058f856d1f468f62b9e61a97a2abc5587733d36020d34869f7454e82e9dc92a8a57549ed5e3551f19e2b875284f6690f27d0afad8a9149ad9e63f454bbfc3ed8e9384ec150d9f850d2c3b94e3ed5f270ee2ad4f0344b0c23eab26c977f854a5434ad47d0b54492f59868274ee57d2d272b68fa924ea5e0ad7)
(br 80
(k 7 14 0x194cd24933350cd5d830ccd0db7380a1a770ff5dc647fa1b613d86baac9fb0cbb2e9329519a5597618657a7457b35120cd57d342a4cd57cfc3baecf626c7fb359f2515e2bc3fd0349d5e7b1fe974c53a0ee579ec975489185d3fd2eb12069289b80abd9ad5)
(br 74
(k 7 11 0x7dcf51923225d6210e9b5a91f558cf25d76ff1034488731c4fd52773db0c4056a5db340f6ab2c5fe9288f9ec3db0c4b952b1808b12a47b86b5c1fe6aa3e9740c8f9268192e9d2064b9aa6d5892d0f24bc7c3d93303559032ac25d371b4344bbfd7731)
(k 7 12 0xffa3abcf64b9f4335625a87da4acd57a242bd123d85d3552e224335aa9733e3e7dc0433c7b3b8b12d4a94383a9455797454b552f0d2064b8f24e905668970eecd6a89d35556275773123240cd5988990993ea449d355362770d26c86a5c3e95b8fa1a1753b49df6895788192740cba8961a9c232af13b019a84e95652d5e7b92847cf6ab0a39f4893dabc14956e727b3eac60a4344cc04538af4ca256ad7))))
(br 102
(k 7 10 0x4c44a636ff0a192a522c6630313647a82508b10891ed4248d37419282ed0a92a86530f1297a8b198c1430c972bc44844abca92d65a9b8f85da5e2e2ec5d95228562971761e497589525aa6c4b912478d54952d5082ba247b266974dabe3701)
(br 150
(k 7 12 0x3d448891a095e5acf44f5573145c4a9421774b988a92d59f1918a3d54243831e83250b58fbd5314ac0c7a8adaad8a508f54ac3c6289d558f53156a35d5213abb2acb51eaa94a8b59ec047a855cf43dc944a98a47deb29488c50ab48b5d1fb0891aa447d5635d3a29eff26cf5549ecc3808246b656e4661aae6305)
(br 156
(br 88
(k 6 9 0x12aff09598a470343cada6226c2ee768fa55fe87c6426262c0e4629f253161f0512a2bd8a6b92e56c14e6938ad51240c81a76630d)
(br 152
(k 5 7 0x4ba54868954150d8184cc0d3aa70629367b30e06ab)
(k 7 11 0x12333c33cd212af53d9863eccf97aa440dea3fd0f8c8629eb2f0c34aa743891e67ad61a0f5919ed2f82a04254c528a6a8ff8ca5d52097a3c7186a256b410af628af7a86bc941ed5ec509b255ff1916a1ec9b578d75592f3554ef591881a0af520b19097c6dea4ac352e4943dc14314f5438af2ae0b3515b5395f0d05392f1f55a544aa3212b414be1a2ae0abd4490318a7ac147fc659e91)))
(k 7 12 0xd78dd04809018d8954161f291fe7a8f515a4a9227a9432333e4e87c648d843bfcd71ae5390ef591867a47270f59ec6e0211e2fc9ccf8cad4226068790f548ad1c440e4a9108f1dd8a26cf64baa61a20aad30c25d5a62d0492903415ea21ca710f43abd8a919488198ab123617486c9606a72062c482c0d369d9891716233d528fc0c2bd3d3c8a9438af1529b58c6e0345))))))
(br 106
(br 144
(br 89
(k 7 9 0x80a06435529b16a2768189b50a1d53130549ee7646c15d527b9188ea77018babc40d2a4c89d94d2e10e9918e43a6d6a21c9d8fc4653d43c6c4c9474398e7b54bfc206b13e823e9b3eac446e7a4da36021ff2d47d034a8a4a1c4dc04524ca8cbfd42cd)
(br 80
(k 7 11 0x244cd25e26eaf2b69f29e372315e03b9371392a32a933be43fd5a40cff26cce464ad10e9b8da5c3fd034d89b3fd5a61893a1c43936775591912e39a470128e91c0c9289b1de9aff579251363bc34ab48847d29a6a470311d918af21e770d15651d5e4f919149a39dc9b43c4c25e7615e4b9a69a27f5b26d0eff54891a067fac49193b30d23808a4a4aad9dd612b7197fabd9a7b)
(br 98
(k 6 8 0x1ed520f6ad4bbfc1dd2e23f311fe81a5d6247c9353a44489565689340c7fa067754b0c3fc3b95b014b8970828d3683da04818f99da4c4ee1a819fe975484106b7f92381d8522af)
(br 86
(k 6 9 0x57949819f429c9b9da0657c3481857bfd0140cfa44c4d95f3b29aadb0c4fbfe3e2bc7f8af918af9daa61a7b10d5781d4f60d27b9dc345353b3dc7dfe97)
(k 7 11 0x12e57a062bdf27d066ac4b5988978fc041dc1e56a54b1e462a4f62acb12a52f0d0579f5f213af915e619b49707ca46594693a2c4facd80861a469783f2ac8da1e766d86a9c4f431dfe49c6461c7c4ed2e91c355225c81a6c4ba069123e48e1aa912240d0e7f9b56223e86c4c8fb0c434da7d2069121b1d1134e87747c9336cc55695)))))
(br 102
(br 89
(k 6 10 0x3e446676ff1f27d93921c9ea32977f9374ec7f9374f53f5710e3fd2e21d4e47d3f45089538812153eb580c6c929ea9488780c0c13d53c6c50bee2e14e8bc6d3e2028cced0f0f)
(k 7 11 0x1031f243a5421cf6a11f246e02b52027ba1e8d91221cf60818dc052e12f01203034dac48192346e0226c8f0bf1b1fe9728e8788724729819197f90f46d23809ed42af1f24c4f9465f6124a593d24c879d9f7698084a53161c4dee3ec98be425cf91b55e0da8d2256b018d9012829489dbee325a6028911b80c8c80be61ea7))
(br 150
(k 7 11 0x1194c56a54bfc8bbe4558ab4889ebfc8744d52f518e4768247c6b4891d282f5227311f244dea81a4556951867a844cd691578f55c47b9ff6111b7fd0552c523a988f70f7137a889a36874e925226f54c48bbe5221fe7b236f91fe91c4d5e1ef412067f8ff252f5898f57b9ec7fa5c8c90f7abe552a115e24a9b81889a6c186333b27b1b7f87fa5cc721e8744c4388750aa5eab3)
(br 156
(k 7 10 0x3d4c50ff3d65ead0ff8c8551feb58689dcbcf78e887acc439eea97aa045993a224ff3e444c356b311f2538af29cfa2ac87a9dea206ab21e1761aa74483da463e586a910d8f9272eb1b10d44c3dea3d51d81aad2a21a7b06b81a5ca710eaf62a448ea1e3154924725818952d49da7e4ee62918689d92243a5cad27643a2e81a6c42acdfeb1)
(br 90
(k 6 10 0x8ba26f92068d8ff48d1d23b1bae85323df249c915a6630d46457891b0caf2069b3c96240c4c53659c6d0f01)
(k 7 11 0x11d23b0f10e8ec6e830d050c9e1a11f4aa447ba861f291f60f6af818a17c82ad43139888dab42861e8da1c3b95a4dac602276c516325112206ab7a9234942ae26f550881abd8b291ee7acc424f254c4f55390f0f59390b1350be5220ff43c5095b033d90f40d67251421c4a18dbe4919f6879232ccf52b4c51473da5e1ed2f46d0ea181ca55345))))))
(br 141
(br 86
(br 144
(k 7 10 0x10d24ca7c0ca10cf539034bc4c6389db1d17599032766924c62a852e0a7629673b1268f9429b67c244b91f4960627c33d8e9b25cd226c92c5c62a5d42ff1fe2132f0d2ff8f89d2a542d705727e462cc978b8b325c3151f4b925639edfeaf)
(k 7 13 0x2046ba3a7aa546bac444d422c60206f2ad1f6bac6729d2c250a32254819c84fabcd713f130c74d96631cf6ffa0857cf49580aa4818d72be1a52d2f7a87aa06324745595e6ba270da084d95f3d80ad4285369b8af9387a9e4856b8b1152956393b075214f52569a7110d2a49fa2a7a23d2b012846bac52e4bc10a81404fe95276819555087f4b90ab15984da84137454f6027944d9f09))
(br 76
(br 128
(k 7 8 0x1314743ccf47a9239eaa448d315a8cf2558e4c421d66f516a48d52d79ecb419e59a1e761e4b5a58ab1ae7b14e9710a5ab3c5a92a43d0eb39ec2448c57942ff3d909142ff166af468a148c55e4a50bfd3e40c932bd3b2863b21)
(br 144
(k 6 10 0x5ab344988926e0619b035acc424cfb9a897a24b35ac644d99e27ecd44832a4567250a93363e16a53b350949a0695057c64da15f2566a846b8918184bc7ca17f898c0ca10a967a4e12c5)
(br 132
(k 7 11 0x166f51ea9127617a42ace5e31c9798eb34a847a5c9d89197acdea24443acc4890ecf62d841b4cdaa92f4d5ea4be32a1063accb5978215667d3148fa06952962ce5ef5248b316633c8753a345388759cbe764bc97a154227cbb2d59b31)
(k 7 11 0x4f46684d98a7b18acf10eb348c94a58b597891878972769299ad77fbd44aa4a2a44b8cf5391321d6691628cd508910a997bfc1672f7f89715287246272d0a78185da85fecd7aca44ed9a898244a197b35f61f45496af52844d86b90f3d0ca7acbd66910af2ed42cd7fc648f8598b342bd5fe3d60652c276859ebfc55dff139691f276ff40c6b90e1668781bd56a27c7aaec4aa067aad59b31))))
(br 66
(br 128
(br 102
(k 6 10 0x9b35c8f10f4cd3e33c974d8cf19e8ba7d42bb13e0b69f6bac419e954f89f21d36b513e48d174d8452baa2964811fe4fa2e6d50abc1ec6f6b9450da6f4b95317b5b47cbb4f86b4384f6ae6721d9eb3)
(k 7 10 0x5098a59d143d5664dad44db1c2a58e5a9e431e5a5a84bcee129522e4f8ae4b90e42484aecab2a4849ea8ead52a1ea5f12b1d2bc57a1d662ccaf2a6ab15659c24474575593eb5166a96bcf435d2a6286bcc56a284b3a2895284d712a50a5c9eace12b1))
(br 122
(k 7 11 0x2bc4facc559fe44e527ca3244ccd156d7226afb8a44918ab4b88f7c8931f2b52ec63aad2a2ad096b884a1d8a25c3fa1cd731c2ad2e425ae638469ad2f43a4567610c51769513e43a6d6a27aff19a9f21d6618af94f557310ff424f94385dd4f3da1c4fc64afa6af9277098986b93e43ace5e27c7fabc3d94d4faed9aa1)
(br 140
(k 6 11 0x11e59b342d48735e5efb0a12a4da06b256a72d15f394884daa58e15e915a835d66589b450abc4fad59aff17a35d56254a13d8af12a6d12a50ccd2e1ae4390d1f1ac43abd6709)
(br 152
(k 7 11 0x4ed6243844a5c87898b3668c725e6695d370307d25a9516a96b14a64e4ca4482baecab2f4b54dbfc4d92d2849b3152f1225950eb17f957898b366be49e8bd4d85a963330b16b9b52a17655cac55a6d420e23ea7cab28424a773d08735d561f2b14f994249f29d94d8b09)
(k 7 11 0x598915791d4aca42ac8f9aeb14b8b106f9dc7567091364488926cb3669f612a509ec63acc897f821d22b328450b3652122ff52c5e966cd0e227aff48a544a966b19c8579feb144df3251257f91d40e721fe872bc7f87b4a8ff43a4652162af3fd137c82c5f267cac21ccf25cb397d8427d225884f99c48a5d1721d6667cf612c5)))))
(br 102
(br 128
(k 7 11 0x13b1451b542cf1524652d47d2a2769729c877aacc29a5721e4655dfeaf12d5948c8cb5516667c953d142f524895848cf2aaa6a7af554af4113414fc59cf5fe2bc4fd0ef52f646246599f3619d91d47cbd4b44dca7b0ced9eb5)
(k 7 10 0xa94aca44b96709059a45ff2516a1669512aa925a5ead4e21f33b47c33df6bd48c642f5f62f449ad61331019f5792836af6ab197f94d4c4cf84a844f8a9a45193e61e1f259a04a1166998da4ec49cbd6b31848509575356154ca4f914d50c65fef5))
(br 137
(k 6 10 0x24ea12ae314f54ba4e910d25797a5098a435297aaa42a6ae0f64faa5eb2d1f217aa949e8233cbb98ad44ba76152870915d9575154d549ee5e47c4baf4a2a859f09)
(br 151
(k 7 10 0x35c13ebd9c89caf53a1aec5145b0a3224672f55484c536931aebd2720e35d1273998bd56b0d1425985865a13ef59ca449d5e8c523eb0a32f55491917b315abfc4a98a3144dad63e2ec62aa44dad526232256c281232b0a445acc57a1f2a92d4b37a8a912e9387336952bd09548aed4309)
(br 158
(k 7 10 0x1ea5ea522ae256a6ff968cf48c8f8ab7a95e54d7aff9ca447fa023fd1d4a9410afa0bfd8a43cff4a49da47017aaa4475f64e541277318691d5047acc448c65fe3fc2a57ad74741e46aaf1fe5755391a76f580ad42f5ae2f53e2d493aaeaf2a6bd7f94d166950bd3da1e760e64d90e9315248af59f09)
(k 6 9 0x1093d4d7091938a13d5aeab2326b8a6c6612424a92d5eb3b33c4c61a809f2849ea1ec5aa1a84d0453a344664ef99d84997a50c259e87))))))))
(br 86
(br 156
(br 144
(k 7 11 0x13b67bec4991748cfb4f93b48cf6af20a86a0619c49cbdf62970d0c799c142755efb21aa4c0cf691b0c9d93b2767b7d92f1263dcee1a1494e9f55982b5c35d2e0fed70f2c725ccf4d90d0b11ee76d73ecee2ccab16667a6c51525549ee3e51d1f33e0619cb31664ba6c9284fd2556c9e7d4e87541525549ed5eff)
(k 7 12 0x23aa911f7aa3a9541421b331eac754bdd0921a3fc4f8af1f4f7273d60a23254bd5ee4647bacc8290d7bb3e1247486a3b2f4142d50567c248e905475ae123458f6a97a842b3e12f7b0a048487f99c9321e81a1ab51867faa4a592e59c252a4647ac348c94d1c52e59c265f4120682863c1455c3dae20a7b2adfe1fe434fb206c761831e770d4149da470f6b9ec4d9ae974e91f1362adae972069dace12b1))
(br 151
(br 144
(k 7 10 0x4646191f24daf050639ed236183dc7c4ba4daf0d21a47c9da4c86a52a14b91f4ed6623e9b67c2425d362967b3ec59882a8a7b4bcecd213ea925d42ff062a1a734b87b5999e12e599edfe18e53c8c63acc378f6974d87da2495c8d8703)
(k 7 12 0x1454654240e82a9282b50fe1e46bc4d3e276612a51e56c1851f3b6387f8933d61b3331c0ea7ba684ad36c2711ee514baa118eb14b84d902a09626f2969f1ae52cfe0c303639ed66434a913b398a92153681042cd5453e82baa4854da859f09))
(k 6 12 0x2c480815cf74189aa4619fe30d3a31d27136579ae63ced472d68193b4cd52ff1f62bcd79d945a38a97fcfcf60f6ff5982267b4dbfd9f21)))
(br 146
(br 71
(k 7 10 0x12298c34548f948c4d010a9a0a030f21a4c60a03d90e1af5355a45eb2387ce48ca022f512988ff415016787db0ca99ecb30f528541405372387b34668b33e44a99acf48895274a925699a3ecd8082029b66c8e1e147585232310a4e8599572348cc42aea64f8bb4e8b4af59a3fccd246f554c060a4bcabbfc5dd041250a4ecff48cc6272d)
(k 7 10 0x1233d99e59a442f463a5607311421ec62b3c82a32b34882acbb3dc145593a48c4e623d4611fe5999e2cdeaa980cb427caf4489f2bc50aecf6253033fd9ecd15e6692f0ff4693e3fe5e91599133349dbfd9e2ccaf2749da2681aac5595e59b1c8fa66a3a762ccbb97bfcf721))
(br 144
(k 6 9 0x2443e92b035990331cff09b819fe895acc44258e2ec8fad5ff192127f976a11226b8b38485a86559c266e12eb32edfec5)
(br 152
(k 6 9 0x1fe7aad42ccc72d4cd82bdc59a3e3d63a14253936bb668c73146391343acc63a6d6b030479ec24ef536a857a1fc915d88f33d6a2761b4912d6971f10f1744d6709)
(k 7 11 0x7fbd44b4f79e9eb2907b2ce0a7d8d72cdee0cab37fc640b348b142269159bd65a6684899b0510362c742d60a2a4b5122b381bd6721665dbfc6b8fb66bde32102b312e67865255671914b227572d4478f794a269159bd44884397a9159839aa4bd67b16136105dc659a0bd7aa5c3d4c55e976cf113ab9297aace12a1))))))))))
(br 88
(br 132
(br 141
(br 98
(br 124
(k 6 10 0x874dd4f0ee24cab12667a7c745595b5554f4994f5550f0f25e9f09cab2a2aab174987f29d56295554f94b194ab5550f2b)
(br 152
(k 6 9 0xf322ed713b4888bd553e1dc93a7ca721de622e49196cd6bcf48ba5e81aca24410e534bc04f39dd3c1426d7992e1ae631125b4f8a7cbd210ee2652ecd4995626485142bd25ecb4450f2b)
(k 7 10 0x27b1d10f552f250b5c9b8ad9dc0410f9ea4e2e5153d799114393715b550cb2b67679cf6d2a522e4f5fe25e762033b43acc6b84fabc4fa1c38b5d5624e9317a6b9ec35d4287978a2a830123a25daf3d7f8c729c8728a254bd9e94186a25e75b)))
(br 86
(k 7 12 0x9b31c4a90ad70a1434d79a92a21e7d2ac50b2ca7156d742a2426e1a26d422f4a16ba5c6b91727c9717ad750c542ba3e4ec9dc7ca18c89db1c63b2eaa1432f0af3b18ef345e1aa518e35d2f4f8bd4edfe35c48b1c975589d9bc509fc9e93baa95e2eb3)
(br 80
(br 140
(k 6 10 0x4d4bd2648a90a9aaac538bd4b90e5d85196a42a1c5d9edaf2f19a42955809773b0aba0aaa35e6aff04bc557a294a0c556af3)
(k 7 12 0x1fc971dc8ba6c12f5f4f90e559358bcac6685390f4f8abcc959155969e52cab3fede53d4d8bb5c879175d8a0d6d150853bd353179c3411295d05314294113bb2cc56a089578b343a168b0126a1eccd2d4ee4dd334ed41079a2e8166cc69e454a522ebb0da3cd1740a6acd08a9b4fe3b90eb54d85daac10ecb8ac5c4bbce5755))
(br 74
(k 7 10 0x14b4dd0129e468d720665a1d6b311312ccd7b49315acf44395e8f88765d54405662ec21e1af34069a31c9ca445ac04f32ee633b08bb5c548d714e6bd6d0b0d4494a4ed1759c3c5a8870bb246aa77659652342450a5dad4498bb65d5662f9)
(br 68
(k 7 12 0x32c6b10fa6c7c21d1787acc4d49aa82cd43d0a0c71721eab3cc18de62a5575b5ab5c29cfa24466a7c9dc3e3e33448ce50f5990f06595e5e7fb35af1917a668a74289b5a9179588517a2f50a5ace5220aa1e62a3e50a52b2c214fa498cb26cb3a99158bb353e335e6196b5214bd1e66745c79a2ecd6bcc46589db2cd72cd0a14e4dcc47fa2ed75ac0435d6a156a721ed7428b529c2d54f3b16a42c3de70d)
(br 128
(k 5 9 0x1654283ba1d6acb19aa720666a6c195367b19a2aa6699536970873fd3b1fe9dc650ab3)
(k 7 12 0x2aa910da52a7cbb14b3d1564f90f2b132489761044c9953d4facc27d9aa70bb9d8cb7c89f3cd9a9b0266773114a4bc7c66b5d364bcf34ed4e2f4cb26487a76855989347c1e7319da9cd710ab31fe1fe87668bb9db2ce20f735454a522a52a9c6690a8ab5c4286b90e855e8a79daccfb19052bcc3e50a21ca538ad54e10f6ba15660b54c676f34d83892421d4b3b0774889127d174dbe5970d)))))))
(br 121
(br 134
(k 7 11 0x25d332433b2430f2724285da152f2f087ced33908952d428d0a5ac665e4bd338bd349b8979987b21e768b8cb12f5b14532891514d230ab48ea3285979374cc3c96a508831b6332f25e5257199c5e9aa509b2fe5e29455e5e998a79da16325255732e2f310a48cbaaabf17998bb136bd32ca59964914b8188ca1cc765a2c3f94e1fd0e4ba865f15)
(br 99
(k 7 9 0x9708b528d74bcac528a5454fa26695c55af4925693c043593322b2b32d16116a58782569a2a54a7d9dc6451422e3a49d2b88d254ac51961ec2264eab20aaacac52893d552acb2491922457d272b4442264e99a56cb458cb22429d2f192aaaec467731)
(br 127
(k 7 11 0xa14ec579425499b2112a2fcad256aa335ae555429711daa8c51173f92eada487d1126b0f621d96c59e88b284aacee32a501ee8ea0a86662b64e49e33150f64f90e08544afc81a54c50a54498a4ab2c9220695089a5b2d1624f5524e49eca6d3f449eca8510a16c874cc55424140b6855f9764bc667731)
(br 85
(k 6 10 0x979ba631713d6baaa62889254c5989311f4c545937454538ee32d0f3150c9c215451866b9059090e6d9892e5162b2b1424deb70f)
(k 7 12 0xad22f0111210ecb45cc4214953d8951aeb5448852552e284cb0fb3d09753543490970fead88d5419c87658855fcc54a0cd4da7c314f27b1ae2229327d8a4c68a27c7f49d0fa6a24338444f63711949e9a26c7b8899d3e3145a9974d1429898b11438a140c2869681c44fea51425e8a166a5ccb37)))))
(br 101
(br 127
(k 6 9 0x9cc5c9cc7c80c9c9384f976bd2b90e26c9f21daf2f24e49c5e95c2650648b1c8797c0c438c7569761670114a59ab6ae47d3108759a62aac65fa22e31e33313e6733b)
(br 85
(k 6 10 0x11226c9babcd7a9c7c35cee8a89f244f627d1250c9c62888df5ae508c7122245ae24f1136d4e628a87f1dcf721ca9b5df32b1f203c90a571ad0ea13e697170af49e022cd5a1bc32a1d233b)
(br 99
(k 5 8 0x46522958f96ba4c40d226ba568715a4888307d8ea944c4fa4498a91498576632b49d0f3b)
(br 134
(k 7 10 0x29b1f29b2724e49d0f3b0f7488f74d849c9d7e2c70307b5ec9d3e24c9f6b842a441962a8cce4d743cbc5354a10f558a95f555f215a5dd343786d4f95535d3943c542450eb302d4ca9b9cbe696106578de43a949c9555d922f92ce7717)
(k 7 11 0x1dc7f256870f9455265f89135d0f2f11557836b5d260c55ace436967552726716691266d743c5c294629b5158886bd5c818dc439fe5e10c33c7d2b4ce2e9f09e8f798a1e5e21d2b4ec9eaaa80d2e2e21c5f93e6b9114650f2f139536660ce48a1c9f35d55a5c5e6e35c1dcd73d9127ca4c1b64e35d2782a7c4f9122aad72bdf21069f528d759c5ea681)))))
(br 126
(br 99
(k 5 6 0x11f07b41cc45692a256724bc6421d1221c935292f2b)
(k 7 11 0x1771388a3f3122f010872f52b9786692e9313659a1e76294972ce2f37232878a11dc9f1866725e56294892cc971666187725d37318f86b2b4a6aaaa112e9b06f15d36b38bd4c28c62cee2e15e4b8f73b8f91f07d4897731898f717a6290a8925c62be656ab062cee7a98a3a314224c52ce773d8b945167554f44b87725d2207b3bd2d3e224556769b33cc63e2f51f262a108719cbb9892e59cee32ff))
(br 136
(br 99
(k 4 7 0x12b1313d88eaaa7b9da56c50a4aaa7b9da56ad)
(k 7 11 0x4f512b50914bb1435cbf9894221c4ee5e630b635a576b62a1427d4a5993b4bab4a3aaa818a523ac5556767b17e5187b4c51214a5ea767b0ee5f8c321e562ec61cacd798a154249d45414852248b93eb303fafe6e5268aa512ba4c555a811665391f2ccd71226bcc5124c5552571526285508f943c89a569f09795b5d8a0b631c14c5127a69ec6ba5c42acc95c555aab))
(br 151
(br 86
(k 7 10 0xa4a95152cc4494a8a86baed67531662fd4a8a87b09b3fa943facc4da56316769732cdc8a9662ec8b8282852e59aed7a1765fa94b320aaea8a979dbfc95916059a96928c9ee76c71421eca5458509ec8b2ecc62ee2e26c2452ebb22a509ed7a56c639ec1ed224da5c8b8914b98eb30931a5220fe63d74c20c6bf42a96770d)
(k 7 11 0xa127a988a18cd4c2152226c26e2f4b9ca3a52daf0d1362f48723e43b5e96ff18ac70854557e206872fc4da7d6a27c6b9229710eb31ed8a2551d2968318a91136142c53da7ca58a13e53647cf6d7085a49274566235c978caedfe043ce44ed671d35d2ba4b149d84a98a249169395cc46bc658e99))
(k 7 11 0x6198f272771f1566391f618c318f3b4ac4287962a0b270ab3cc7eb6892764ed1f7f917a6a5c3fd3b8f93b8bacc3fc5dc5c7f9eece30d0345c544c463be58a1875b4555a17a8bc348a9f2ff4d8a99153e61a7f9571721a559157fc7e96a3)))))))
(br 124
(br 101
(br 138
(k 7 10 0x4387d55c8c5593986c5c1333713657c5cab50c7426e8732b344f8929e555439252162e4bc3ec8e1a48d8e1114e4fb2355b5c52d1b48e721aebd21a8caaa87978670fa508c29f0fed70a1554ce0aea11853e1fdaf4b2c292bee6eff)
(br 126
(k 6 9 0x1572b0c64c5194391d5598f230cd4758a3367a8c9571711d5589ba7d1d91849c74bb9d8c52768e977258bc6c26f23131554b33b8c9190bb9dc941f5225dcf448e4b398b8bb4d43b98e43cc636ff)
(br 144
(k 7 11 0x1110c54f8b0a1e0248bfcd71013e98a3fd6b3908babe728e9397f8ff18e559fe796b93c1af4b1af5d8b9175598e22f31476364f44a96b3909f2658b5d7f9848b84dc5e364ec9dd1cd72764f697177faec16a4f50132d162e18a2d603178d82367ac52770127a9ac65fecd)
(k 7 11 0xb5048d153997c344c51d5a93907786d152266c5c809014283bc5d7624a80bfc8693b53e02af0af8b90e2028563a46722028724498a3a610a58ea028510d4d9013fc2b90131c5d5e4050f3922ebb5a84990e5553ec509f9892b5544fcc45a89b24eab398b8a2c5c314b55145a8cb558bce50f010ce3fcee43c659b1b))))
(br 126
(br 98
(k 6 10 0x44c61cac2bcf649cec2991133a1c2993b14a66caccf1721ec712b8992b8ea1eab02b90f471569f898931ecab8ebfc8785793b669dc3d93e45d274f8e8a521c49b36571b)
(br 80
(k 6 10 0x89891a5f134ae8b1512a137373fd6b1d08ad54fa2d63a52c6430c15d3eff8a92b4289d22eaf30c214ae4754533bfc45dfea55dc946190e186832ed3a5585dcec19d7713475fe1371d16a9f2ee3731)
(k 7 11 0x17abf17a9b2cc6697a294cd538a55f843a156719033bfd363d85e90b25464d610a19c855acecbd09b2456a52c46622328559a2422a9311b8aabc8592863ced119884cd5f1511b53a16327d17614ec34282ad0b3112e3baee762acff13d465557f99caac6d5e1231907b2ae268dcc57a95)))
(br 81
(k 7 12 0x4646bd24932844649b8aaf49394b908ff27c4995e50b5e2b251f61dc2167a7d126656b887a468b994bd598af0cabd4d87da4c3c91aaf1fe32b34938d78a90d87a2e852d5122ac215ae49d8657c358b39043a856a297278686190143a8443a6d3a48d8e43c89a4e87b142151531646d755c44579014659a44443af56606543af5360a2c050eb5508879452b7394f93f4e603731014755e405fe66d858b1b)
(br 76
(br 141
(k 6 10 0x2724fbfc9d89cc049f7fa1c2d47d1fefb1198ad552a2d542af1528a9134ec50c748b90e5dcc56a9b16a5388559a4453a3229c9f2aa87a4d8acd)
(k 7 11 0x1ef170c79da264de2e0bb338f62a4bba7cec939525dd5dff210579543d8ce7d7fc5422a93a1cb34e98e2bc9b0c59ca42d75584d9af21454c733891a4e49d8b3928e62c85153dc44474d790a2a1153eafc24e32d74e83db5d8e16b1914321043d855550c55ff2f))
(br 136
(k 7 11 0x1f48cc346393955b5c439454e556c51226b8faf74544398622aa128a9cb15026399c177175292218b39455ae35cc531d0f2f13e5590e27c8759880d1542080d868a9cabd8b1b080afc5098a80c6c48bdc80c3e8a1943e96644a1430c87328ab21d1a54b167218e6b9772514246b16421e42ae474924e6bc962a7b)
(k 7 11 0xcb392ec868af8ea62b51265593b294af276875a88727c9dc644993e43c059aa723a4e51d988a727d1d92a0221e32b314a2bca2a62875aa845852b43c43845d3b5a9dc5357c068a117b088bd153b53e02af9c9314e44e52e18d27012724c5395aa7d9ac5))))))
(br 140
(br 126
(br 127
(br 157
(k 6 9 0x9cacc4398e4b9773110a30863985e619a592cd225d8b310e3b86720d8e59a56724118e4289920caf1129b2ce72669765b)
(k 7 11 0x6b0da1e65f4acc4b31579784bd5e6e25e98d5e369328e9b8d65d84de2a7d4d8bb46c6b4aabc4fe4a26c6b2ce7255662bd13faa891bccaba08338ee4bd5662a11669c8a1142f39b855d063627298b1c9cc5c21ec73791b2ca58f39b84893f4b9884b97ccd9e95b48c8a93266d2e731f))
(br 102
(k 6 10 0x2f44f9324397b2f48c4854f3b1170a543cecb222eaf14d8bc7d3b2cc97a465362e16d699da9c8b93b43b2cda04bcae9aa1142499464f86d53923579f642d5)
(br 97
(k 5 7 0x2f47b88543a74284aba54ee254a14394eab08b5689cc7c8f95f151847da628ea152ac7)
(br 137
(k 6 8 0x5390f2f2de27d0a21e2a20c9f2b52e27c7b5da7412e915e9172b457a8576ab050afcc20dabf2550a2be2ad5)
(br 142
(k 5 9 0xb51765992e2ed3a55a542ec974e9566aa6c2552e25d3991abc9189712ac79da2e274d531de6a5)
(k 7 12 0x2247d1e69514e4a8957d8fa50a14bb25c10ad55388ba8e876587d284975d90f1f6f32b58ea522250a464acbb49865c8d472c646d2bab8612751b88d346593b054f92b1434728ecb4388547c5fc44a11aa355374388b63b2de629c970cb29de6c72ee76112b50915ea043d93b4990e21c5090e2ba5de69d097799225aaac908cb8aa724bb553731))))))
(br 138
(br 121
(k 7 11 0x51c32e5e8fa8e9b0559e5121f68720d2a2366ad65422ecfa3544995e65b1d4b2715629e1a2bd8ec324e4bd2b2df4b2f895a66c746df64bc32e5e5f86b5caa863d3c50d2e5e31d274c68210ecb2851f11616a8750c9e8eff)
(br 101
(k 7 10 0x18f0521c4bdee9b1594f92310d4fd3497a8e874154b271f67bb344ad5610e4998f0509d31d0e31d26f7978c743646d70bb98a6a21cb531e720874f9256ba94bb208830aab364e51d0e9f246d72ecb6ff)
(k 7 14 0xc728e91b5c63bfc87a3e9191f7fa8c2745e9426b946ab31e8e274ab31c2adaea3918a331df631c91a6493913a39236ba8dff2510d132ff5083360aa32663e3fc9998ead1424d95aa35ecbc2b64e6b9f625c8731c5eb5dff1b12f9385290f477d850a7c50d1c2866a8f8cda4a65fed5)))
(br 144
(br 101
(br 102
(k 5 7 0x11b246d53ec38c1482887598a3a1d174ed4a29646ff)
(k 7 11 0x4349cabc4e855aba895ab5c48cf2246b51e4d2185224e4a5d1c113395a9e662ff1ae1f66aa1b4d48cd23549935e624348b112b5495232721a4c5225789d6b89105f5a92b317faeca684f6b8ad7f8f335c22c8763c14639176bbec3895a1e7654f5aaffa587146d0d0419273b6b89ea4b3ba3892cee2eff5d879bec97a470d15a5d9e635525a3bfe4ea5))
(br 106
(k 6 9 0x5490d93abc3ce1aa544c3e8266ae8fa7cf3988b527cad2a42869654bcd4aff0972ce768b94d9188327c1433b43acdfecd)
(br 121
(k 7 13 0x152579546d2769d05f94f3b35e1a2edfe27657c8d8e5685fcc53b050a97f98e2bd860db3125d76950937f854b5d27a68af28646b5116418bf17ebb3d89f29c978f88698f4d524495fe3d89d3895b3b4990d3fc6d10633ad5424ec1ee774d276a3c955ea5)
(k 7 10 0x3daac59a749db1ccd0d75d8abaed66ff049b5d3a0f649b5d8e15c66a851f1f6930ce24dae4baedff2f19a6b85acee022af3529e2eeaf3b7fc6c639237f93a0b382bfd9a1fe895a8a131c2d5af0d296498a5b5d42ff978ab25ec7226ff9292f11f4cbfe36a31fe92a0a236a152834bfc3d9564b8971ed76d730d3a3fcc31fe61c7c558ab22c8325dfe1dc975dced22ad))))
(br 156
(br 102
(k 6 9 0x3d9460e3053dd969d2469d9f71b16607719d26b513e21d47232cd96ff22e9d9662cc5a946a77d8892cdfe2ce1ed5)
(br 135
(k 4 6 0xc31869526c9db5c9da249da3ab3)
(br 123
(k 6 9 0x98a6c0ab4e8f2c75681e6467dab546c30931f5254153a4cc4ea8c91b1ca3a472542b5c416ae8f92735d7a24f05888ab45d9691)
(br 147
(br 72
(k 6 9 0xcb414918f34a95a6597c4ed233e9962144ec155a30cbb32c4ed0ec74a9ec539114ec9db1c31cab82af55a0c72ae76ad2aef34aa5c7fa1a559253fc42aad7a1e6952158e0a79da156a404fb3fd9689)
(k 7 11 0x254d50fb618ab6ba1432cbe1f482b5cf69d11298d5c15a65a1502869aa4c53b3306ba74ab618d721c9d65a8c25e79c752a35c659af3112b1d4e844a465d5059f9f4419af3124635d2f1d42b1c5186bcc5964a86bcc512b5))
(k 6 9 0x2fc453b15691a5e2d525798195225d50a5ac345ac0676d712e28c9283792ebb9da4444ad5ae56c9347d8eff)))))
(br 102
(k 6 10 0x274ff0879ec87a8d3a7fc94404328e3054e82450ea548dfe0294cb2f43a2e9d7bb2c489762f4cb6b89dc8e020ee43b2cb317a439234cb5dff1b19629df632d69808ff406362d2a72ce1ed5)
(br 90
(br 180
(k 7 11 0x26497a6e2ed4b98c4498a66cb0a17f865051aadae89286222848910653942a5798ff4c4559229897c2adae48a249b98e7fa95961425f2247da95ab270cb7f9e63fc896b8bb3cd01136538a744b5e762ecd7404939ae52bcc2ee6235cbb9abfd431b)
(k 7 10 0xa17b91d35e1a7fa8c1774b988ab21a8b0a386a864e87c445da3a4754a6b8af14a871228b13a4990d439567f97e4ecb0be2854a4de1ef310a2ac870d743bfd9679a1e0a542a7c6ba468708752bcd431b))
(k 5 8 0x993dc8ea5e21a852964e18ea587c44538ab3fcc74a863a961ef31663cd4a4bcf33fd2b1b)))))))
(br 128
(br 126
(k 7 12 0x1236ac446a8b53c85ac0c97448b5355331b0ae53a064bc7c25e9e13f3bc0c97ac879264bb0f2974dc742ac44a72f38f889112f38d8978b879a2e978e865939629ec486d245d219ca5c8d91f55a267625c85196629373910a4b9331d91abc4e63e1369cc7e6218b3991b0c14e4d98a791315aa26b248d1716a25d8b3940825d234d9e44ecf38f8b38bce495a364e63e8ba25aacd)
(br 144
(br 101
(k 7 12 0x8731e4618e9998bfc1b532314f2d710e8b86aa0a2256b3118f237f8c520a9d05944ad5af391569d84cc15fe3cd17296ff9893d5253991c9c23f4d798b34c68e28f1d49e47031e62ce2e20a4e4995acc5febb10538a462356626cb30654ac9b9cc8cb24ccb31614e9ab23348b522f1b24a5a96b82bfd12cd)
(br 121
(k 7 14 0x11d3fc44abc4ab5c1423ed3b34bfc50a6ca2abd2e0d53ca6e0628aaf28a92a76ff54afca694d928a6c0ca94aa0ac30952fc9b988779f89b13656c1448a552ebb0a96b8af35c4ed535b448a191ad49192e1ec975485acdc514ca5ac6d1213f7fc142bd12b56b846cff44c941ec97a4b5542cd)
(br 106
(k 6 9 0xb2b547451a72ff0ff988a5bfd3b3d8af91c9c46c7b91c0c5a4a14e8ff3152213b7fafc489232373b5793b46dfec53ca5c8ba76919365a5664ec9587ba7a462cd2542cd)
(k 7 10 0x869573b45c62c8c8f976ff11291b0c82a8e2d5057f9452ac5a966ff8b8b52be46a30819e5862edfe2743daacc7152167575dbfd3231c3bb146d22e7faa4a3a2e3edfecd51c94919252d49c952c58b8629e44ee72ff5693b3fc951ae48b14988a19190344ad5331b))))
(br 156
(br 141
(br 102
(k 6 10 0xc52cc6a94e6598a790b36aa249d95e7989b0f29f2668765964515e61e5aa214b56b96625d8a45c892cd968105aa6c3cb15e6a90a22cc89428a332849a256abd)
(k 7 11 0x24a32cbeab05f62bcc2f92f1715b9ec8d3b27621c974e88bcec5f5aa6c2249fc9de628a978b95b91927247179dabc2ed222158e4c56a23ebd5689dc5c5ea5d360beaac8c5a90a3ca25961fc9721c8fb1d66ff0bd928974a81e9ec9da5d8a494954e89512ec5549610be87a2444d3ca68be596764ed4f92d2c54e4a87cf50a52c5ecf49ea625f1fe136577985654f56cb6771bd5643a256ad7))
(k 7 13 0xd528c62bcc54d338ba0a45e7a95b2c4894663a627b0a73155e3cdae15aff45c4abcc56ced2245d9a9720a798f3638ad12a82bcd7a2b4bd194d5658f3548ff1e6ab0d779b1c8bb2d0a19cd528cf308798b2d6a1973b1971766a2482a7a56c2b67b48b155a2b46a8b555cf597230f34ed2e3cccb44a4632cf3274b54d91f48d5e1ec98bcd870312b18e6ad6d232ccce22efb2cd235194730c8fcec66c8cf70f))
(br 102
(k 7 11 0x24a47d2381b2c12f1d9b9254e8774f4897f91d81bccac8f3a4925449491493ee2e895384fa2596474b4c8e061663d9468987b542445a836e064a1313690f3b3cdaa892626a8d52d44f92ed73146aa6de679ac9172f40f27b62bcd531b)
(br 162
(k 7 10 0x40d275a432903628972cd5a9124e40daa49d965ad243fe366a9e64450346e6215a4dc0c6595a5fc9cf6207113cc5694262c6d2e791960458fa1b27569aa40c65c9c32e62215671bb4851c9c81b5493b2cf30a1b4c6d6a8903d8639ee4b0307b5f913278889b10e2ad3b21cf64bb14b38d8af2fc0ee5fcfd8a7b25cb3a3e47d1b86a25e6a9)
(k 7 12 0x1ae5fc9c88a3af314e5991d4a93b2771d62c6c8892727b1b35eb235e3a45cff3544ac5f3c87981c44889331b9888ea2279093b2cf336881c451b3c922991e64f49b8daa646262639572724ed513188a06cb0fb0992b956d79e911246631b448659236ac742471d79850c74896a91d4c491a625f29230c65a1e628988c9c9ea3a4742a5af3d91a621fe2a4856bcf46a90b3144c6ed2b5))))))
(br 136
(br 84
(br 98
(k 6 13 0x273550852bcd72940fe3a224af9c9ee7630c9c9ed7a2046ba76c7044ce676d54391d35cf743d561ec4964e87a25e74112763c144990e21c519de461e6c335d12b5)
(k 7 10 0x1ab030b3559ab0f46cd70993cd7e1ec8ab5cb35589b2cc9f94a59c84256c76bc54e228af32ccd510e3ede6c744c945f84853620b215f9ec6b936a3a48242a55f9ecd52c8c32cc908eed720a6a94a2956a9b388415873910a28d6ad71052d4a59093b8dbcd130d))
(br 156
(br 134
(k 6 11 0x35c5aa6c215ae2bcc31a43ba458a4ec82a9ac310ad7568d54d9ec6b8d70b29162848b5d5a4da5c6bacc20a32b14d5488af20ad70a797b0d0a28c42a44f30a38bb5d6a89)
(k 7 9 0x95b2cb31025e8913d9669b0fd8f9052d485618852d5ae454d521482af42f53645daeb598a242ad3615663c15156b8a49e448e8a8aaf45268aaa835cf3498aaac24745a4c1586ad186578619948d0af27ad746a04449866baf50a4f4a49866ba256a4c456a3e95a7a46cc744c8456a569ea6244af522c5))
(br 68
(br 144
(k 7 10 0x29457b151315e6b8d73cd8621eaf30cd7629b431e4a47cf3a2855b0d5a46d0d1464151579996ab3e8b4a92cb46d0d20679a1a49ca3c0e92c7529e492a0a49c1958e86c0d4a49c975a50562a4419e6e2bcc335c916284f1964cc0e7a3ce1ab5)
(k 7 11 0x12740c46d8a79c3462879c9c5997b03928f398da48190d48833d261e435e62068dcad0f21e2ac51c364e8db5c81a3686a6291ae8818f393d2493a06489276bcc6d2b5043d1f57b148dcf6762ac315566ad1c354ab62cae2615643cac4d8923ca7c8288152bcc6aa4662fd06390a3caf64a0f3619ae491aa30d2735d5679a48799af690f3619496b9242f636186f30da3ce92d7559e66315))
(br 76
(k 6 9 0x27f1d4c4628c598bf46b96a0c79d91335e7e7b2ce4a1664ed2e9113b4bb5d8b21137aa82ae6e9ba4a4e0a5a86361fcb555a6e6315)
(br 60
(br 164
(br 138
(k 6 8 0xd7256274ab355361969d3557e7d24e61923197374d8cb1ecf35f8cb3ce56a124e2ac9d4dd862adaead)
(k 7 12 0x24ecb17687a6c5d996bf186ad23a26e062fe4e49d0305f9371d7b8f321e4e5f0f393a06a550ad43d8d531d4a0f32ed2752b2c5a94ad725e47d3779a469b0f679afe1a32c3dc94b50f64bb549b87b3ce1a23a95a8f036aa954226d05354415866b9ec9723e28af39b8bf27cf3869aa25c8b63a955b21))
(k 7 11 0x27a7ea42ad0ab31e43250f64b92f4ed173cd4a09b388f350a956a10f2f1766b87b56cec5a93b4dd4af390c343891b509fb311270f755b0c95b5e4a1e71b1961966d4daae6315137356428a89b2fe6217f370d590c945a8559e7152d5363cc79c757f31508fd0bd9bc544dc7b09f9b98ea590c955b69))
(br 164
(br 144
(k 6 10 0x56aac25d5ac70af2959624e91b2c2ed4af3868628fa7b15ecb558a56a9b430d5a2bca565a741af0527438ad61a21a6d0cb9ba1a454a56aad4879769d50861a755a69)
(k 7 10 0x5d85d92ef749d5b6912740d9625d5a5912740d965087114acb5f9241470d5085f8ee43a84919864392379b168a29681a4ec5b4ad426d2b3e89b4acf3508f349c3cd8ed718ec356861ab430d424913613acb3e843a74ab5090f1ae619fc6b986c756984b315))
(k 6 8 0x18a46d4525715509b44e9ab5d1421662b4f32ed429d92c844886d2956a35c6ba1cc315a2d5af3b14a5abce430d)))))))
(br 101
(br 68
(br 127
(k 7 11 0x11f137bcb1427c3cb5caa2d4d75290316b394889127cd766cf42b4f266d2411733ad6722d5af3119a3e893988a50a249b35061e55a15f270a19187998c0c51d4b9886da4c543d926cd79a3426f7962903334a3c564a4543389f8b94acd20a92a064962a79a48799fa6d244494fd4e4fa529e424e724cad66259)
(k 6 9 0x334af35c6bc6e2efb12b8da2a46d9afd24e66879abc3cb5d5705246798a3a1c4094755a6e6231c48aae4e1e73746d9b03))
(br 76
(k 7 13 0x2629b2bc6ab349294f52e62a4bfc8e99a21c9b98a0a4c53d5245698a797fc8c7f8ff928d71fea1918fb13a26d57031570523a2853e126772fc9f21de6255ae244a3a6c15ed27d126d75dbfe626d1271373113d93a9e98c8e060faab31e0a20b5b28e97d2d3b23a40e8f6b1e44aa0abb29ea59314968f15296a7ab7237f9ec0ae7d2443e922c7122877f895494bb415aeb3)
(br 60
(br 152
(k 6 9 0x525592fc710b51fea54d8ff1fea55fa849285dd3c9ca9e770bb51e4abf7f87f9571520a798b26d4d8f34ac9f21a495febf256c7529f4529034890d3fdaec5)
(k 7 10 0x2bcd703ed25fe6b9423fcd720691628ad1fea2bccd786c8c799aa7f87fb5d5a2bc55b5ca792751e92ff9292710eff1234bd3626d5ad786c549ba7a106ad2847f9664a11b8ba2a81c944394d6b92f7982b64f5b9dc36b218f051473ce4f030f32ee7648e4e24a9b2b5af0d15b48cf33888ba7cf36a9034564a26c8b28e8b9e69f56bfe92a5))
(br 52
(br 164
(k 6 9 0x2b49f17e56a844f90e9d103414fa1b4b52761a45457c0d0d19ad55095a631174153a22aa122e4ed272d3173ec94ad7faec6aa0a0c2ff1ae9d92819de7030ce57916ff5089f3ccd78695aa5)
(k 7 9 0x284b38b852bce06284593562b250fa4a8c75a90350cc4939ae438ad16ad79d89894a6140c97c55e70d22e828f30b31720a6b9612b5feb3928b30d7799ff158684d89b4153a7d12221d3a82a5426c934aad66339))
(br 44
(k 7 11 0xd73342362e53dff251fe97c352309d33491328cd6287fa44d756acc2d4ee4a846a0a7d2569e455059584a93a511fa5da346693b0521ab54dcc42755b7f90545d9a0fa5fbfc4960a9b20acd989473fc438a157c5e2a35c81abc4153acd3184562e9d434454fa5a4a166bfd7613a22c9363c1497a4651d0e10ed531de7031422c2af628f34ed0317681a6e4a56bfc1e68735cda1ae9327c874ec354b49)
(k 5 6 0x2b4669c43895a9d0b35698a910d7598d78a88735d0598a54315225799a8d))))))
(br 121
(br 134
(k 7 12 0x11512f4fd3761a841064dcedaa38ad4354ee5693b454bb4d97e7918e6b8bb2fcd5136508d55f9a4da059529038eb542953635c9b349c56a29cd711d389aa5da6c47491a2aff6aafc2ecc752834b1dfe6bab4f34923e5784babcca9e8913b94e22a7d2548fad5ae2ec4b9e46bad537391034554a40d22206c3368a735c4ecd2819c56a8914e4a8953b84a94a5ab5d12414a52ec4ed0eb54d8af4ed7ea9)
(br 80
(k 6 8 0x2944c91b3fd4a8a89d335ab312067f87fc54a6c0d8646cff5d9151fe6aa648d9fe8966c94668712656a455562d43d86752b35aa103929b44d95a5f8bf2b587150b23b92544b35ff49)
(br 86
(k 5 8 0x1f7273fcd70bb3e8c77d9af3b0fb030ab44c7c7f98e0c781a9481b0c206773ea3eff35cf349)
(br 74
(k 7 10 0x8eaad1b354d70da2496aff0da2ad6a990d755a36206b57fa2440e9613b49cf6a92269a49cff20ad79f8939aec73fe2b2513b47dfa4ed1f1262a892449328d7f89322499828ab907390da8917663a660731)
(k 7 10 0x20641576454d54159a9b0bb49a761c47fa6606bf19a5294e23e6baa5151497da0a4de07314d87fbec3fe9252d3781cc57e2571512b82a2ad712f51e2a5254a10e4fd9d473da6c9da8a4149bc0e62455febf3ec943297e669030ff6bb354a3f446d9b0f3fd035a90308381a942d8ff49a07151567fc166240cff18629b03454fa24d4ac70af6387dc54a97fafc8db364a89)))))
(br 106
(br 80
(k 6 9 0x2072f21a878f73b25687a1c4ad4a4564a4ee1a79056a56a507e3fcce3dcff3dafcf24550d40d6a21c4399c7b0eeff66d243fc7fa5cf27e96a1f59a99)
(k 7 9 0x9da657eff1032067d5f89f13f0359c94928fd3fe6295226292a58189d964790f349166997fab4255523c854a55221e4915682c9b4474ada49e57e48c52cec4ed4abf097a763f2c91d38a6d6b0d0a97f8a513b4ba46062442449dc761a4ac77878777faa68221c911264889dc752eaf12e106871ed5e21a3290343d7f3b49a94f2c5))
(br 126
(br 98
(k 5 7 0x11723aab2269589719a998ec6c24d4a57b1c568ab207632ba28d9a81d1d125a55d12266cf532ff)
(k 7 12 0xab46c5291f5abfc8d8997fa544c819cf3035284d97f038a85fbfe0a31c19d6a19e0b3915663a652a18e559477fc7c19d6a46d9b3b0f6454952950533c0d13310bbac859bfccd9c861b1c2065dacd3226e72ff3e81ee0a5598e2ec7b22a677fce4558af63a652a1fec7335132517e294b54485abfd3209f7fb347faee4aa109dbeca18ea2647ca10bb3e96650a735f0abc953d81a3f797f882bfcab31d86ad))
(br 86
(br 60
(k 7 9 0x7fc152511b91882b5d5626cab25dfe29482a1a7fd24d33b1fe558415aeab3fd8e2ad4b4548acbd3961c7c7f8a586845cff4bb16361ae619fe7b1ae619ff151864fa2e7fa964aa11234893618e7b27d4a26cab0bb26cce7b7f84d99c7f98f2f1ed8703)
(k 7 11 0x46d2449b5e72c30d230e06c70ee499865a50522a8294745cb3928a2c165f492c8d74c87fd1459c947da921ee4b690f661a844c8bb35cc3a4c14d29d07b6392e5d8b310d3da5c8b9257faecd2414a520a315fe18b3986a5c3fd0562a25261054b9669925ea0a0a891669fce63e1feb348caf863d7cc5b4a0a8924659a660691))
(br 81
(k 7 12 0x8da9c9b0cd82a1e5598e0b598ce5fe1aeff43e36891568d9052370f35d8e0fba4b5dff2509d112a56b843cda48a9c293393e87d9294a4e48982b5d8621ca725e9c9524bd12d75ac3482a1e246d743d8e0899cb0d230d71aefb49cbe1a24c35df7257f8d73ec6bbfc48d1744c3e36c521a7f90f1fed79287fb5e36a1)
(br 141
(k 6 9 0x10343cda1266d50866b5d12b50d74a8ff48c3fd9a6ba256b3d2768b82cd77577fc9427c9da44cd818cd23e50b5dfec5)
(k 7 12 0x27436912599033daac5783dc15aec728e2aebb4545d9af3f368cd448c7276530de4fd5d661766bcec5256182d1cf6ff1ae3ec66c0e6e0936bc142cc95b15230363831cbb4a91224cbb4d8bb5fcc42ecd79d9f62ee072512a8a8d75a8bb3364aa4a8459926244a935881de4a93db15ff2f)))))))))))))
(br 84
(br 106
(br 136
(br 98
(k 7 12 0x7b27cab5193b43bd4244559264fbd427dea87aac6c236879ec3c899131dd3d35c0c5190d4395e112ab21ccf6180f4eb557ace45852224d5f2568713d43cec958ee294e2aba0856d151d244948b09d67e22675a2bd5432118630d13126a54483de6ec3476c2958872bc106879fa465288967b0c7bc4e7b2d)
(br 97
(k 7 11 0x21a7ab1c3d8ee4faaca3856512fb9ba5e224f595a1c4493986b3c3d4894694b4ac28d12fb4390d4659ea70832bd1a498c715c3cabcf61454089b3cd2449c759ead11a4855a454895388d1ea7b5787a9ec2163a7727d5621e95d644d913451f244a4487bd50e2b3374fc4f95b450ad348ada2d243b8f2429371ef473dc759ea1)
(k 6 9 0x11347426e1a49d134485552b89a1c5550e9b5089f126cf56ad48c9270cf4dc761a49d123dc2767b4db3d5a2361e4f79da4c5563659a1c46d0f59aadeac7)))
(br 144
(br 98
(br 122
(k 6 9 0x264870de3d90e9111b4bcd64edfe8993b2471b87cb413b52b1c774992b2770f439234ec1ee470323aff4b9e424e52113a2be4aeac251c8caccfceaa1)
(k 7 11 0x25657848a85ef131457c94b0f23e498c30913dc8d5e2bca515710f1b15a7b578af3bd0676246910f648d3b4b99f1d50c349193d49d13678ab2467b579230ce9e95a3b84599e56cf6187b0833ccf52b52c0c49942244d61acb5ab616cafa3a3a7b46e7a51d1d3b824e822868a2863a489ed5aff))
(br 89
(k 7 12 0x43c7fa1f1910344d3647416caf7fa06cd9e8cd2bc2bd9a41bfe32951363fd0f8ca8410f3b878cf8ec346795e1368d95ccf18e7b7fab47f8f646d0343d0e09dd1e0687a1c43d1aab1398d87b9dbfd8ef5)
(br 80
(br 97
(k 7 12 0x12f28c2936b0f24ad1a26ceb25338a72068797887a1d4679c543aa4a7a90f51be48e82b652558ad3d5493ac4d03a393f798ff43cb5c743590615a3ac4d033bd1c3bbcd5e1ee7ac4c7ac0c53cf589c3c7abcd0e7b20623b1323a7989b56bfc3ccee568f319e5703a48f31ec7512b97c0ca3c4e4a3fe3226e9fbcc3dc761acf)
(k 6 7 0x8727c4dbcc495197f9ea0779fc95e67b12626cf33e50e19a4dc54f94f83ba4ccd2443394679a1d9eb5))
(br 86
(k 6 9 0x4d95f1533c678af639ec0793dbfd8e2963fcf3ad9ed860794dbfd9f1f09b4f9263fc2bde61a4af26e767b63923252a69374fde67b61889a76292798ea6d9f0d)
(k 7 12 0x3e4cf1fec706198f473cdff190439ad1f61835a3eff63bd43b8f3439374cd2f7b9390cf2cc758e31c771c56b0d10f61a3244d1d19f3b31caf1e6a591f4db0e1a31c7cb0deaa706b46d0e4991f798919dca3c4c9193d67c0c89a069e867bfd0f3ce3243cf37ad9c3b94e40d9f1f10f3d9e70d6187fb3c7fa943cc837fc643d8a53fcd68fbd455933ad8f3a58ada9f1d8d85b19e7b9dc358e95)))))
(br 124
(k 7 11 0x4650d21ac725a87acc30e4a25ac33363231cc38688559a242bd9a10d9cc3d2d61a544350f63966f510d15f132764f55f0fa0b142830d0878989f7fc656a24a8da1f4562915266832450f092d2cf78aa1e495293d6266712287a8d86a1)
(k 7 11 0xc30cd21dfeb531c2d4c77f99b151132951d2728eb0df631cb32b5fe1fea344dea30d1347431c9a59bfc59bd428c63cbdfe89c56c28115e43cfb618557fa3a2bc4fa1ea58a88dabcb3186fb66d048e8ff3ed0f13f7da267b33c176b210ea334c558619f130ea79834ab3154399ec30d2a0a5aff5a88e93eff096a1d6afb1863dc3d9aa1))))
(br 136
(br 98
(br 150
(br 95
(k 6 8 0x4bcf32267b0cf4393e27c52a1de630ca516cf673087528cf4291d405132265b3d91d79a041e6a53d879a950ec7)
(br 158
(k 6 11 0x3da76af2065187d9ac8728e8ac31568d8899491b2aeab2cc4c2ad464790ad70f627d2f25ecf1ece612e5999e531eca355824c9f21e5689a1f5b2cc9da2695b3d1f09)
(k 7 11 0x13b08ec8d47010d797a76fb0c3518c3828fb1867da8eaa0f61e67361cfd2333e4a3cc7b1e7590f7210f64ed1ef79b9dc4f9e61ac873ddae1e621d1eaf156c311e43d8e21de6a544e4a8923a4fa262028f31e0a1ae89c6cab19ea395979b1c5299e31e0a89a3d0f2b)))
(br 132
(br 103
(k 6 8 0x2771d3cc43cac95a6e1cc8fa48ab1cc8f9ead423737a2a841cc95aae7a256c7a4c1444e520f74b4ee3e2fe4e28c1ed5b1327a878d88b21cab31c82a2643a3e5755)
(k 7 12 0x7b12e4397e7309395b1c45a568da3c8294a52d3b46d0e55acc3d986aa94212643cbcf38d89f24cc325e2fc879da367b26e95bcce63cc3da1c46d1293050a1d0544a7d1e0f68723c43acc28ea6958f715e1e4dde630c47d05ae43ca14153e8924235d469755d6c479125f9ea2feaa5162613b51d0e8f9583d946ab15795a3e7af9))
(br 144
(k 7 12 0x67b0c579ae1226b90539cbd1b4b833a56c367a4c8692333d028da7c4990e20caa27e0a4751b31c3e5ea6bd856a9909321d8652d3e1ea932269f21cd78d87da1d8e13ec34741de46d72965153d52e46f555a8c7a9768e937a3861d3452ceca3a3a448eeaba087ab1c4e64e7a8879dc360a0bb25267ab587450ee56a4412275a2c749da6e94923a2bd5427b)
(br 162
(br 141
(k 6 9 0x448937a848cf6af15667c767a6b27a12e9327c5f7a95b554a51564fbd64ea30f54b91d5591d14e4bab59e4bd274fc4c11e3dabcee4351344a7a48d3b2ab2f123ada7c4fbcdea87)
(k 7 10 0x123276f352ca5a8c868b7da46190f4979a2489831cf69130d46ad14a2953e6795b2034b619011ed0ebf0a10a3693d926226519ecf955891c4cf34fbd4478ab518c3112f35fc3c15e33d873d3584a68e8913e25cf6ad89842916c33cd7f03))
(k 7 13 0xf54bc679571d23b0312f6b9ea89c6ca4a6e4395a21d7e44827e6f4d09f428da44d25eb2710e4148284fa261a28eaa919388919f2f47d2b0a333d5a44a572761895be428d3e31d0e970f7436825aa25ae4bcf719f3d8e89790f0f6c74381ed57271564f9263d90e1ec6d475513255849c6cab518535557cc6d0eb518e91a1e12e54cf75521a55d6d2b93c15eb39)))))
(br 90
(br 86
(k 6 9 0x8f1ea6b847a6cd71ea5f8aa7c4bdea26c519eef58aa4c4192b117232b90d31e0a225e6c323e5991e0734ca3c9348840a7c8ea4d86cf)
(br 80
(k 6 10 0x86a1c43b0ca288744e365161a7a90d67a7c7a986436425f8cf2127ac6d0d43bccaa9ea24c878d893b0c93a1e1aa3097a6d2626cf533d1313667bdd3e35d452448dc244ed23a289fa6bd50e8f)
(br 68
(k 7 9 0xa50ce2bb0c3d54e9307b95daeab09bafd866b843b5dea30e1af30c335e7a7a88735e3624f013cc61b5e1a1dc2367e8755a8c6789da5e9b4982ba6c910f34251a3dcaed755884c3c4267a46d2b1f33b7a99c2ba447985b44cf591838a6c5b9d83d536bd97b5d0e8f)
(br 56
(k 7 12 0x48c43c43cb51b4d86b3ed7e21c9f15d1ea511ecf0ae5299e55acc618bf4f63b01087599211ef191ddae243232068da42a54dc3427c554ae872fca709b4393e15d568f91879a5e871362fa7c4388747aae2a18e15d0e9b0f335afc4d9e64f85755a3d4af5)
(k 6 10 0x30c26e4659b5c4398e31e3e28e1a1e70d5f93b3cc79a7d4e2ac9f25643e469da1ca720dae2ad6627697a4c3b8f2ab0f29f10f2ae4644d3d2332f8d92f4f6569da1d1ef5)))))
(br 122
(br 61
(k 7 11 0x11348c91a5f1510e489464bd8f1b091d1d0e48e0b0f1239ca1ef7093a5e7bb1cb24bcf348cd686882d14fabf23e3dc93408f716993d161a414793dd1e23d1f3dd8e18ef72fc479e4aead27e49e9a06d9bd36124bc87cde2a49d0f24f1312e4f9b489a4e4be368795e8aa1)
(k 6 9 0x7baac15d1e4991b28ca394791a768f43be4514c74d94622b2b0c74d95b1b49cbc9392f49e263dc51aae464149ba0b0945443a0b0f9592f4f48728e369f09f24d5a2049321d46c3))
(br 86
(k 6 9 0xf6678af93987051235d4246188f31cf64242ee4e63b0e9230c9f28e5f8bb3ca0a7b5783995e619e4bf2128dc4caf45082d155e56493a6e2bd144db1d866b91f28431e4e95d261315)
(br 80
(k 6 10 0x89946910a348cb43b83b90e4bc4d365f90d51d143cc79946ab3e88f226772fc81a1e9ba2c940bf3d9467d619ae4ae1315)
(br 107
(k 6 9 0x23696c04ac9254889b0f74dcb50d21e7b8f796c654a7110a23c79aae4a2ac4f9ef1952855a6e2a7d0919e887cf4439ee23e7b2d52a2a89)
(k 7 13 0x91a570f46d3924a809123ecb51525a828799ac872468aa06879c421d567d9290546e1b4507b829ee1ef0f4bc4661ef943cec8da8a15647c951996c4c8791f42a0a2950547c2430eb2a29272aa7dcb4359457dc954a1ec92bcc1ecc7528879ecf3a2bed12808c309b3ee4b452aa8aa12a2cdcfa3ce1abf)))))))
(br 121
(br 128
(br 103
(k 7 11 0x10949c84afd05272a288715dfe49c43acb3b848918e82850f4724e9bc7586b5252828a2c6c1ee0a5197f2d7f92d49d868e828e534b2fe12c524a2549ba6d8623a955a890cdc4aca57e26f1d47c94c0c9bc25270ee5194d4fc6d8acd)
(br 75
(k 4 6 0x46d9a29a5fc65ea49e0abd)
(k 7 12 0x414ab1eab52f44791b49b3466c7435c9b8e88f21c572ac9f7a82da7d8a28d4127d7a11e4da7d9b232127a97e82843abc8dbfcf54748f8a5bfc51bd6374d24e7fa3a0d65f94643cb451ce5eb2362823d7a27d8b1b18a5797f3f08f629425ec8d9a7b17e4386baae8235d1a4ad1f618bf5e815d1e3dabc49682414f6bd1395047ad264620b7711ef5a6a7c90a4e0ef4d8fb0d9a89)))
(br 144
(br 102
(k 6 10 0x5fbfcb51129f94a3d827e872bd429d0eeff619454dc7dbfd7f251ae4f84da647b5783dbfd3727d7e28f150ee43cfd86f5)
(k 7 10 0xab31c6b8cf9b8d73fe3e4dcd731e92ad1f66b85fa947db3e762247fb3c4da963e136670cf7fa54448ff4ed9ead498679af1b1864f99eff50c64438559aca135e461aeab21ec73fe2a2b4ab10ec3448872fcd752bd4538f56b8ab31ca71868714a9f14e2850ecf38915224398a749b3d5b0d))
(br 132
(br 80
(k 7 11 0x314b586d0487cb462ca4971ea3d57a24c8710ec35ad349792b66823e5e93af5460711edff490ae338574b94d21b4147af6660ff46e3286cbc11ea333ccd2b49d6b1522a267496692d2923367623e6f1d137668f6434d24350f2962845b0c47902cd0674992b459a4535492d88f35a1d6acf)
(k 7 12 0x4b496a94cf09f8a94a10f0367ad44758acd099a5715a48c319e44ad63208f4494ab523694a2a49d1ba6b35ea4644665ef519e86823e1b2f449ea276cf56ad4cdb0a044e52d465294487a92db0b154a46421d0595b159e9119a524c54642f6370d4494905ea3d6b1916b0da684bc56c9d7b192660d726d2ebd97c362b41))
(k 7 10 0x28cfb52cb47a9af1517e828f53d8bf24e87d35861ff1522af597a04494f53593951a0a9112735e2b4124a7a8ff35c97bd62aa124e142c328250b5c4bd024bd42f58a83d5032f1ae8ad042fcae504de438f540b0d122249112f8a86b91ea321c7dafe5a715291d21ac303490ea196bfd9eb5))))
(br 141
(br 128
(br 102
(k 7 9 0x314b51231f2368f74d62a7c9fa4629b1929aa17a9233e56abd122a2867ab84dd5d7a4ad8a4ed2d51438881b0cf40b727a9a77395ab3c29a7710e8f6291714d7fa2ec54991710e3da857a29c872f45153d3688f8ead4a7b159ea3)
(br 98
(k 7 10 0x4a54127d092829292d5069eff35c4a4f67cbd455863aac993c867a449fad45599ec718e994389f33c43c241dd3ed723eff05f5590ef551d2c25a7aa5d564992d4f87fcb491bd50e24c9f5691d3e43d5f2b50ee6b9ea8ecb53321)
(k 7 14 0x3fd093d47f956d710a7aaaa224976ba96870ad285fe848a17aa8c7f90d23a7aa3c7a97a06b55bd50a4cb5e460adb5d1eab4486baac429234ed32875990912a9121d9e09b3b98e4edaeab1fe84b3c91966514f57c99e870849cd9ead1f235c9da1d6699a589f1fe8eb3c7c8932559e31c9b21d66999089b21229dea8713e17c8955b5d46b5)))
(br 144
(br 86
(k 6 9 0x2cc971ec282af2129da2e142a0c75fe9762a4c12e6ba8d172651362a7c9d92624d2224dfe42451a458acf)
(k 7 12 0xcf0ff3d6723d63a2ae1e12aab6bad424c9f8783d52eab27c584a13a8f214a67d3ce2938e8a0aac3ba7daec50d77a8934a87c91d9ea544d96648cff6bbd56a31c2b93e3dc7c638735392e4fc0c6390e5387b4767a474f995a4c22e933fc9f4b866c759e3d93b7c9dc6b96a25c7c9dca7498f93cbd58a99))
(br 124
(k 7 12 0x10f2450d0bb558ab48a545196648bd4979461367acbd1321c8f4f8b089fa6a1ca32159ea10e251a2626e639c489a4632554917a89127287d061a4ec21d6a7acbc4d92743d0e49523131ea87a8d42bd21e4f8e2167554885e966917ab344399a2ed1d288cd5a8af2f410e71849fe9321e1dd76ab10e559134257a9fa0929494959fe43c9f57d14f52c242c7497a2627d0f4394621e8742c2542c5)
(br 132
(br 80
(k 6 9 0x16a35c8762d0428cad5ea5c5e96b4d099b5c99ab4a35e89321c45ea693a7d6b152cc5e82059a43947555a895ca44888f66c758a1372f44c4752933a8d5acf)
(br 160
(k 7 10 0x294b3059aace30d25428c8f49887a3cd755a248792f535158c9150f70f8691516a42a25aebd047c3c5eb5d123888f8cb34449661ec9718e51c557aad08724c5197a43a7c4990eff0ea2261eabad842aad66c5)
(k 7 10 0x2cca510ecf4ed550cf62b341af2f4391d5593e21466a3c876782ed1e43b3e76b5066cedea2273b8c82b4a6b5e5f1913b8c8d77a912224b333d5ab50b335deacdb0a042257a62a1e528872ad66047ad67719226ad3159e91)))
(k 7 12 0x12f4345d8c79c93948bfc9c90248bd4245fe44ca37aab448c869f72f4388f55891a453e31c6d20497a7a917fb5c3fe4a35cff8a92f26651c55eaa112f4ec1d53e5597a9dd05ae7d88748c2f5432f7a94125a5d6829edc4224cf9398f390a38f8ab5d8bb4c87921caed77fad44f821d6a35d7b2f7d848ce45186b4cb5dfecd)))))
(br 146
(br 128
(k 7 12 0xc30b498f0599bfc558ab09990bfcf73f0a323e5b23156b328a90be4a5a72818ff30e423fe5acf10e48ccf829461f291b5cff20a8f0ab938fb48dfea396af47d895b1495a7c3da7e1bc9f1ee46bd2569da4e18b4581b3d1ecd)
(br 144
(k 6 9 0x1f6bf17f3709f5fbfc818d755881926a535d8e3e4a39ec9f7fb144fca56199e2726bbec27cd77db15fe558d71f6ff63a8c618c713e49932ff3d8829053db0e7e5984ad26c3073619053da459ead)
(k 7 11 0x1c4829ee7fa4667a447d851a95fe488fb25e67c4cff1147fa8d432d1ae31ca37f88f35dea28cfba08f53fc35eb2585ea8f1fea350c545f922161a3bed464ecf533c87942af0d743d36488f73fcfb25a27e2a87a6d42bd47b3421c5191eff35c479aef58a87fa2f2d35d2218e9b21a35e2a89a3e823d47aa5aa28f599a6c939fe47956a3509412858af9)))
(br 151
(br 86
(br 144
(k 7 10 0x26cb3136102d73fcbe9f1164186ba2c9f3988b083509d50263b0c7d90d8aa4c4990d3ece6cf0ff1ec9f07b48b3cc3818ff30c9f7a87b33c418f645ccf40a7d421af0d3fd031ae67ced2b0977f8cf61886a5d3f6bbed26c5)
(k 7 11 0x33d6aa11ff410a15abdc5657a146bd7a899af6823dc34bfc28d7af550c5422b191260ea45a062a5988f2767367ad6c24ec618c54997b5b0bd62a9a7b0a3498915ea5c18f0d35c3d863984a34dd9d7b152ce8213e2526761d6c628f5a69ec7a98a9713e4984d8b6584f7330f6a35ec54b310226cae47b3d4309))
(br 76
(br 144
(k 6 10 0xf94d9666bb1c9da3e49bfd6b1928e05759887296ab95cd74dbfd6af525a2460610595a4c95c0c4ad3982bd65212b84a4d03206f59b8bf23a56d4b35bd5fec5)
(k 7 11 0x44c9498e2d5fe3e8ff7ac642d62a17a20449a3d6af507348a528e8f911ecf5a84bd6c21d6a6388748acc35b3e5ac584824536bd0bf2cd02b52547d9fe4b4f51fe7a847a6d9b155e84fa3c7aa1c21d7e4d819a6d1ea51feb3212cf5a9c63361))
(k 7 12 0xcfb0a3c348d7a0942142c33d4d740c34284ce6b90eff0937fb344088319a7aa823fcf540ce4914d94d22a7ad8542bd2262161a8ca5a5092921a89a1dea1fe71434f521ac50877fa857af918a6bad62327a942bd122cf4d8d71426ba048f18ac7ad88ca0461b5e263fc2ccff8c89caf61a7aa0697091457a939474d71264754248d4b7ab161a52c6bbec3390e6bad4a5849b5df6c57f8ada4d8f21)))
(br 81
(k 7 12 0xa699e7cb147f8ad35d863e58a67a2c6287cb14d7204c76191947c61c3456c259f5b07cbfd7a1aeff2048ab1d86232bd67a6c2f61a1fe55ad4c515a62af62e212cf0c56baac1128133e1280b0c618f68a8ad67bfe3f4b1f20c5559ff217a8f519e35a3eff8c8c718aab35c4d8bd47b345ea3eff17a4791f7f86bad4c555bd603230818b849ad5fe5ad471f32727e8ac7d86fb)
(k 7 13 0x50461a547a923050f5409053d522f704f8bd4152961d6d122f4c72452e1ee82a0440ad62a3fd661ee82a049167c24679864ccc719eb5a58c333d2a246f530c4993e6192e3d84593e618bd3dd6e4667c9e0b0109b2cdfe3fd263fd234f9572466b9f667618ff20649b0d9e1ec4150da0a3a3da2e9322eb58f691a7c3db3c449053d89367b0d8b21))))))))
(br 124
(br 106
(br 72
(k 7 13 0x9b3d4cb086887809eb1b0fa4a9431765abc156af4a895c3d1324f115391343c4955588cb488a26fd11392c8542c31ee8988da2ecb43917668fd0fd95a4e873dc43c6c2da5d4fc5c21e57131174465e0cf1146e9612f46d0e6189d5542089286368721e26e3665b342e8a132ccb21809274bd130a197a368724ef70d643ce61ab5)
(br 80
(br 90
(br 82
(k 5 7 0x8788f9598c90a5e7fa644acc71710a136790f27ba162e9f2366584f9851e5543cd6426a24ce87)
(k 7 10 0x11b43c2ee4b67cac23c67198974711baaa562161f3b1134ed0e1d48510b314fa6c87a024c8cb11e8d9973b4389b28b1b4fabc15ccf8c91933c52e6287297554194513643cc53e46c49c8d9474ba2c8602ff256878cf21e32aa90f12ba4c56da43c90cacd244513486623ec8acacab88a9d68e4cd2b4386b93c4d1e4644c64f0143d46c3))
(br 126
(k 6 8 0xff232af1567f94a4855ec52624bd1545d237f88713d1513e4389aa63473d98626bf21e48d334d531898a599e56c3)
(br 78
(k 5 7 0x9590151afc4862641a5624f2180945115acc6490bd61ec3)
(k 7 13 0x1130fa7f94abf10f5fabc4788f5788cc3d46c3232808a5156f562851e324d90143dea7b202a36190f51d3509fa3c944441d4f713a393b87bd4186c5a28ff2bcd248deb015f88da4699a7c51cf6978a4d1d3624b457f90f5789f3e890a7d0f52afcb9a9a19ca39287b24e9b933a39339599ca3a4b0e2a791193d56643d8628c7fa26b305b2330f899ee51b0e2a85))))
(br 76
(k 7 13 0x2be2a810af668cb2fc7fa26b3928af334669ac53936638af15e4994f3b5f9f421f3b3499609f4e9f55eb38c89b28ecb22687afcb37a8ff196a510f55bd58b2111746d665fa721661f4f55fa76424b521668bf46c3b90b137e89b1fa8ba263f65619b179ca256b310f55596643d1b5789391b7fce5315a85a8b565bfc32cb5359663eabc4ed235f98a59bd64301)
(br 64
(br 90
(k 6 7 0x10e52acc4294aa713e8aa7232ca72cc34619212fd5e1966566c0453939405fe28d8632d4a44d172368bc059a89)
(k 7 10 0xce33c7f8b906b32428ba1e43dea06b595559cc6e02af1ea137013d44059a95578f51ea5307d4fa1e80a8d7e13f31121a3a1f1911b7f91b5792146d9b0123687a26f559a7457a4229caf7eb1430e56878c525a27e22bf2768dabc7ea56484cd4fb2e2e2142fe42f5236af1fa29666d1d2b90b2d0ea5))
(br 90
(k 6 9 0xa524c872ac9cc348992730e5a86c446790e888cf21e264b62e17e7e9845292643b365628c26cce870878bb3673311fe618a71270f14e59c6d9b01)
(k 7 11 0x12d3ed46bf1fa4e4abc0636214f52770187acc2328317e61a7e622ccbf14e55b0e222acc32fc5f84fc6d66cd80a74429176689f33416685166cdb89245f9967938824dfabf0cb5f9869f1574ed662fcc3499eb0f3088a9fa490fd5f9845f9e622a51115587bc4586214ff19688a95fac5))))))
(br 102
(br 101
(br 76
(k 6 9 0x21c9f95a5f092431516a254c5948bb112b531503171264393e2d44393ec58bc6c51902236f5488a51766bc645796a5d9aef50bb5ab1642ff)
(k 7 10 0x22e95a02b50d72cdfe45d1b62a7c4f9ae1aeb33890945d1b9888ba7d2b1fed790a9422a7ec651ba090916b172561853f1b9885ac6e02bd06f8c9174f91711e43c648b95b2ee369f59843c64935a9314049988f3fdfb190878b96d556321c4852d6024c5397ac6d7a9120227cb5256a5848bb2d4f50874fb144fc063625417671528955acc44f8296bbb6a34b590b145ac062e81))
(br 126
(k 7 11 0x28290abc9d889a2e8157a542ae9da3cbd8982648949ad4b30935dcec48912bd8dcc4578af528cf11e935a9315e847a36b50bb8d8d77fc85321ae4789b29c5923d6a59cecb696a23d2a11e95aaaf5231913e45d1b43d2646d214c8651dca52cc4c8774f91b49ad4478f68dabd02c5)
(br 141
(br 98
(k 6 7 0x12b43c4295e9f0935a901578b31eaaf262a08f59ca7d0a810bb27e62484bb2621de42b5498bb26290a9e76242b526290a9dea99)
(br 89
(k 6 8 0x216629f43c5a93e2d48567c0421442b3e027aa04405199683a8875ac05195e8ada6f014650a27242a7dea91)
(k 7 12 0x4fa54a70cf48a3c29d2a29dea991360873d5233109344c054e33c33e0289518890cf48c644990e4b53b67c0443bd51e0574f89f43bd43ee4233c9f2ec33cce5da4e62954cad43ed32264817a849a149b11e8980abc4e49f988b58087a96b314c84296b01464f5489312028c9659893728eaa910b51768f98a652abd)))
(k 7 10 0x49d0f101a5c5c2d90a09540cf5015789b5e89b455eb231867fa2efb0cf27d0a3ed2635dea25a852fc52512b519e5f96af54092d3d4bd4883d62a3d4c584d84126c53d49bad6133113717e1f6955dbfe3226eb5628b57ac85332f))))
(br 98
(br 126
(br 80
(k 7 12 0x156af242ff14b94a42d717e51c3c4854b2ee6257897a42bb7fc6c579864adae0bf9bcbd1b98c441969e10aa5bfd0f35d122ad1b958bb5fc4c6b94a22ea530dee4ed4f4ae262af3126f5d0ab24e769bd864212e795fc74514ff9791b9884baf4af296ab2fe6e46cab898a50653391e6b8672fce69f1ae4bce69310a1ccce658a2aab178d91e8711ec310e3dd1e0ff4b65aae5709)
(br 64
(k 6 10 0x45cc31feb30d744d0aa709f2edfe61a262431127a95c3d1710b136baac9e912af176578909947965a947fa265863a23aff44e62b5)
(br 76
(k 6 10 0x9ea15ff132aa17695cbd13ab8bb9dc6c6b94e5a85acdd272114a4bcaaa7b3b46c2d5264f9565551b43cae122ab1b898c744c55cadaf11)
(k 7 12 0x10f1294c556d7044d1b98af53e32ccf24d4614b43a7d2b43c4dd3b9091398b5d562224f222731854a650bd5285124d5608bb2daeab12646ce64ba72af909e4236af498af24c65a96399e45e9854a07a4bc6cff4f825cf784a272b12b849fe89a7c9d92b84a270f10f95a26d755d0422684c3d5643d26b5))))
(br 132
(br 76
(k 7 11 0x1171267a87f1fea331cb598a424d53126f490bb7f9848510e39ad5432f0f75089dbfc9da972f1572b908a3284aba673127b218bb2c4ad39554aa4a44385d9e4857acd5420879773baed3d4b90849cac97a7cb2966909eabb98c6c2376598895d941f5ee5fc769246d1311b89caeaa2cca523c95921898d78baae7b11)
(br 80
(k 7 11 0x8735c438bb9789f2ee2651887a1d0b1b1fe4765e10f3b08732cce2e10b1d2ee3612f484e66ba4c9f21c3dd0aab95b2c399962bc9f21ca38d8cb28d561fd0f478a3a1f455552b368cb13e6798643a3d6a4c452d0f2b4748da2697d150b11)
(k 7 10 0x13e6ba15390e2988ab27c55a165628d2187c6c95825c8755caca0a7e364e4d72d62ecb08da4d5e1974b23c5788f43c6d3e46d4612b43e7a615289393752e2e9f35c55d1e42cac51c3d560a387aad6b11)))
(br 90
(k 7 11 0x13e55c4d2f186f715e2850e7a8f597850a7c8789c6c43d39448f527ccf21d423d43d64f133dc1771b1eb27b4a848988a3c87887b0c87a36f59c87fa4c8730d42a322214b4ee6221e431b7f811f494e64e90c443b92f4f9210b380ce50f1b7aa642031b5781dc874cc6dea263010bb49839c04bb4cc85fecb)
(k 7 11 0x2acaf1ae61a8d171470f25e7b8c32468dbd547111ae087aae7ad73d62210f46d46f580a641328b90ea722e87aadae6195e25f1b43dea810bb35cf55091b21e6baac6b9fe404d755a854622ea522e4acd755a246b95e45d4aa1658978a58da4c8da84177358dbd42ad4231d5e2031b7aa8c2ae02176a5156af8bb2cf321))))
(br 94
(br 80
(br 126
(br 132
(k 5 8 0x44d2b2ec95226a50e65dad495a1e5d8ea0cf2b2fc95cbd135286723d6b49)
(k 7 12 0x25c4ba54f70cb46e4a52e328711991a56c3021d9717a58156a5a9c65ee455194465ed729294a4a8d82fec225e51d1537255262a2fcaaa932f087c08f2555234b8cbfcaaa8a257498a8479334bd478115646ca3a592e8a94a79117aaa46320f251c541ecb26122ebb92c4c1e4914a879529234bca5976ff5a94b16a28a6725d4b23888ff0f29f13e95a1c5dcbe3603b984974f8775d9af6f2fe2731))
(br 101
(k 6 10 0x19c9721cf72321c4ff8d8a58889b0bb47956d73fe4b2d1174984c6232d2031b4388b8bb8ccb5feb5087a3887978b0ad4799b8f70fe61296999e5af1525e45d764cdae264a2a2b614465709)
(br 81
(k 6 10 0x10f21a9289749dea91136232aac6d11495232d25a938870ff30a6e5e202878dad47f8f510eff418f587c54a3a1f09)
(br 76
(k 6 9 0x11b898bb0ce9b2c32f46dfe25e6d1e5eb1511e12b35e52f59794d177318dc248491e4b51542489a2a2ee128f25a8a9195dbfe5e1fc98a7c1fd7626d3f2f0ef1325a4553684898a7d01a5a1e36b5)
(k 7 12 0x2ed0f1ee1f5254364e3b9364bd0f49dea91075295232d0a5d264e14b3ccddeb1525e98887cdd137ac247ba262465a5a47a8bb35d369d1e62a2d50924e9127649d9e8709b48909456564249126d772f13a21cf22ee1249d23138d86d1ea3d56a3d62a79127ae8971dc9b226f5a282ee4b2f24af796a4497a5644e622b32b28f137ac26228f)))))
(br 72
(br 101
(k 7 11 0x2573125ed70ff928abcf4732deab98c5c4a88bc466221d2f6b84acbdff1922e8ca1af70d78b8a59eed72aaff8cbf41398ba54aea1c4f90f4b28a9ccbe62087a5cc421e9719405fe1768692f88d142ac87a589731e5f397ac6c14b11448b510a7d22e959891b8695352c21e9697c6deb09)
(br 126
(k 6 9 0x89a6c4292555566214359eebb6bc645296a0e6a511eb52163244cf72ce4a892260e65dd5636095d7eda9689719eab1b9894111b23d77591334b88f5dd563295)
(k 7 12 0x21a712628091786a5491bd44648ca1a9b27284a54f551cbc28d179c8a9a5ed710f3b1ae54d1f27047a1c959dbfd1796c94848ab9688743cf72630944d122772d8c9ea2ac9b98f2f21cf74e47ac25ae42447a5e849ac4bdeb1319ea321a9292d8cbdd371121a31c977aa2625d46435193d51312ea312d2d5128c855d2dea8759898c248092792aaa98cb4988ff92aaa7a8a33d666214a357ce52b1b)))
(br 76
(k 7 10 0x23652d179c83fd97171ff1b968791765292f4dc6c6b89f8d89f2ecd77fc4dfa25a950822ec514aad48dbd613310849faa52d66214afd12d5554a98ad63235d159280ce8727e36b529697c542fe4e95a5e44d1e4c637097ac4444451c6d0a21c951fea3276722373113188a372d1fe26e622971b7ace56b01)
(br 101
(k 6 9 0x1ff1b1fe6b94b2d1196b8610ab3cc45eb152362568dcc54a4c5fe2967bc65aefd08512f9593f1b989172631b0ff2b88c2412b43c45ea10aa5cac21d373998a02b5)
(k 7 11 0x12d4548ace50112b43e3227d0f8692b2269f9884fcc4714789580c6c61a121fcc752931424a5213134d8a527c7baadae10f5293e6b9e42949f6b90f31d368515e4050f4da74f64b5151e427b454c50a7a96b390d789887a56859e92b44deb0947c448c9ae1aca9a3c87acc8cb5e821aea5888a5a269b4e40cebf529572b1252550e254854d8851854a9f0a589b5e62fd)))))
(br 101
(br 85
(k 6 8 0x1ea4a87ac84f740c744492121dea4a88bcc5ef2b0a308f44a1e3622e9990c044858e40485232fd297110b37a9124ace50e45d19435ee91)
(br 73
(k 7 10 0x4dcc726288a1af71ee8da1c7a94a4788aa64ae0bb4da3d0d7b90d3d58e22a8698e8318e9143cbc455219b9574bcfd23280c8676177194048731e36ff13648901257155f93143448943551432b4050f17)
(br 76
(k 7 10 0xc7101578df172123de764262e236f54889dc6e02870ee4058e0ef2111f15a390131cfe5d8a397719121a3977310a38d9471fcbb90c04de1ea9123701438bf17e44cc44bcbb96a2a90c6441976f50878d839cecadd2d4790c04aeff)
(k 6 9 0xbb2427ed1e761d4ae1e4a308941afcc6ff14244826257a3a257f1725641a1a7a8fd444f52233111f2b4487e86788d1c296fd444ce42cad4246c8cbf48c931449eb112152287))))
(br 76
(br 122
(k 6 8 0x167233fc5f850c9d4617f373392747c4419c5f91f27a99159b8908a18aa2c454ae9b7fcbc5593e3fcce09f50c852f9b8b2cc42b9764993ea19388094d4fa848092f5353e9b2cd0f1b)
(br 128
(k 5 8 0x2628e8bf93c444e49110e54d114ed3731a58ff4ec5dc76431b)
(br 80
(k 7 9 0x28c93a3a988a5d56133726284a268f15e475314266e10ef744d1e1774d23a5dcc5557fbf48aa121368fa9898a944dc74a5c266e25b474742fcaebb1768ecc410f1996a2b557fcbc7f90e21d4a464a526f1d26f09aa84dc741fc573990e4da7c485093994a4daee631b)
(k 7 11 0x1212442465a2453149cbc9b98f1b25a7ba3a3f4f798a269399f111024392f4891b34830cc443a450a4c53b44e22b3096a952744e2246e421366728cfd2232f11b4dcac1350e31c27a1d373998a2457897cdd1b28e1a576ff9087f8f7426772f13684a26177571dc20e76877fbf427d7627c96aec5d927093989f45d3645c9dce49f43c6e6295))))
(br 81
(k 7 11 0x215392731110e53c650119e43887598cf53bd44048b95667c665a2adea4e58645cab57a541faff8ca62247111ea6192641cc4889070d9c88dc6455bd49cc361e15f1714b93c445599e4fd5b52d0f1b80a247f90e3d48da1d9e51ccf2028723a87bf586a1)
(br 71
(br 136
(k 7 11 0x4f90949e26f524e7b87bcb4938ef598ca0227689b3cab2369d956877aa444ad26899ee21a7504f4e536670c62d8ee57632869ea9124e4ee370143a2426e5e1ee8998d3e6184fa4493b0d9e4053b2132b2028da566b21e8abec1ea98ab2614fa6d0ea1)
(k 7 10 0x9f2accf0af3d4854884ed9e5d5348550a1c4c50a22526204917a88e9769310e26cf5a6a7c4250ecf50cbc505312450a2ad5e7a89f21c43b3d4313077215224ecc32bc27ccf3b8872a6ab33e32914a88124433842aad2331448a6a7c89b0c4d89b4edee932568d89f4da1d42fd))
(br 126
(k 7 10 0xce91122a7122b30af338674892d23a89d5c43c6c33d026798a542ae3214e63a36932ae621ac67acc6792b46d273133a2452d2b22e9b4f9fe2629f8d8c31094ed0e4989b52d2b4fcdc4391310f314f8849372f49c6c214b630cbf4589327c2ba1d3644cbf5dbfccea1)
(k 7 10 0x9b156b31230d40419c9f2465e4d9134bd66f518610d5398f2f4991355a2421ce622a84bd50221c43b3c136653d68a86a7e5ea1035922f51eb135386509f43bd47aa2643a45660a749cbc55c4d12404ab11db0a027a939426628110e435318b99e1bcaf29c8755a452a21e80a1c3c97343a2657c871eb4d4b498c5e5e9f10143b3d431b))))))))))
(br 128
(br 102
(br 80
(br 106
(br 89
(k 5 7 0xfd4843d90f29121a487b94afc9091b94bd48d91b92a52a4a2491a76878878da4319)
(k 7 14 0x24ecf10f486572309f918f34ec812623b902874491b2931d4851967ad4a49fa1294ecf6790f76933c67c0c498f6fd8e9574ecb4ccd492568ba46fd8c89d946892667b8785352633d1a3dca5190f645c95bcd2e11d23679a642bf02fca51a5250226d3e2368727d2e4ed2523a4ecf390d643ce3b4924628f4f3b8f348cb3292422cc64f6af))
(br 121
(k 7 12 0x18725474525fa8b9653f5259084bc5e1227c8eb3d6a4b4b4c95095ecdca0a9247c89969499085ea5c8eb3d4d84bfc11e6d484909a4b516a4c5769f24a9096acf24abdac85e913411765ed343d57b3116acf84c6c49d173b93624e8b9de9e49dea4ed3340d2b29a7ea4299c5d7e26d4f27e93bd44de3abf6794d4958729)
(br 126
(k 6 9 0x9196545cae2552534a1c919ec5d9252557a23c4099d6a2aa62a5e2e9316646e9a46d7a4c68e0cf3746e2e4dc8dc66469f094a132b14f1f98a46c3)
(k 7 11 0x91b0c4dca4ff13e12a43cdb4d48d862ed9e4ac87a6d1f5ea3c5a9762d4bb4f8929eb292462b8db19153a6c257a12548af426d19ab89ba2aec849128cad59e2d43fd1ebd17a5a86d62b3d46087a087faee9b1929a17659d3487a0c2428abb2ce5253612cf42c6c4b9255f96a2134d514a6a46ff29a5d9671b4f894d3423c878dad48ca069388f27c878dc957acb))))
(br 68
(br 94
(k 7 9 0x7dacc245369f15e4f9f62cc9f136b547c6c3d8850f6955988ba6c8ca4624e37415a8d72831b23d3efd08f9418d95cc32367b578ff2d647892995fb371fa9ca5a4dc5ba0c6d3ef31ae15d1e2468ba5d6617cd749c3d632911054e52593a749693993bfc3f4f549c6d3ecb)
(k 7 11 0x7da8c48cfb87b540cb8bcc47fa2efb51afc0813e9056ba3ecb4f846d3efd0fb61a8c6b9f64f986f34aabc7e9171394ec8d9623e7ea54f58d87fa8cfd0a34a90b1b6784d9f69dc7d031f621e770f09ea6e9dc649d99739bec6daab311e7f8cb2b99e19e14ecf47c6c49bcccb08f9da2e47d1727b1b67bf51a3cd86236ff3cccf14959c5c45d96870578fa3643a2e9b22e49c9dc6d9e3ed0e2373b49a9daab5))
(br 89
(k 6 9 0x236ff0d2871fa5711b3f45b4e519919ec13665c8c54ebe8bc6e7248ca9a471b8ca7c8ba4a4a415d3f4ed7b197e84a90b2926c9dc6636cf)
(k 7 12 0xfd46c9f08eca5fa2773914642ca636cf20640e4640ca325291bf4257398fb559ec3196618f345c316367991765a5d3e23d9ebb14e1fa6a9191364a98b3991a7cbe2369523c4e5198d9aaa767ad45a87991e3da373908f99c653e21e8ba37394a49192e67c6546139466369f6b8fd3cd1b4a4928cf7e84fc8ccf8dc65361a47b0ff46e7211f238ca7d96bd))))
(br 90
(br 68
(br 106
(k 5 8 0xab1ac9ca7a9aa1a8726c5f9463eccb438878dbfc28c43a8451afe4e48e06c3)
(br 97
(k 6 8 0x434fb20a8f23e938872bc1d5567791a8c9390520687a4e874790f2972751c44998a1959214e63e28c90a5a93a859ef3)
(br 70
(br 132
(k 5 7 0x9528ca591f45ce6fd09923d0e2b49923ce619e43cee071b11b3999ef3)
(k 7 12 0x132519973910f113f48da7232d1bac88724caa15759939172ac56a2249ed29cbce8aaf24293886da5e60b356da6360b38d9e6ab21c9b12655abc9e946828b34c6422cd3143b2e72ff1597ea5a32e622cc5910e770e6959c92711132e7b1b2227e93b47c8f9974b8dcc556d723e23eff10323518ff157236592147de62a6a5ce49cbfc35d2a2650f3b8d840ce51b29682c9e22f5))
(br 43
(k 7 11 0x16621556d7156af103478992adfa9b133210af3d4d71ae35d1e65d4d56499e44c58e43d2740d1e4ec4de7759276998d92146c8db5c8dc25fa14e631b5e64ad1b11e50a63272627ac8d965849b4242cc9b9dd6455c443391efd0ce55bcc48d1b49d56cba0a1c3fc67c25e64247f917444fd4dcc596bf)
(k 7 11 0x9b35d5629e7a2ad2a852b4558d73591182a3c2fcde4983b98e6b9e46bc1556cb1362771b1368f142cb438631bde619c889fa82a3ccb09b479968715e5398e23d0ef3127659e68dbfd262626b91efd1236ba4e43b2c91a3e93bcc26caf15ed73c8af4a8cb23d0f1b1fa3f47a9ae49d0f11479275191f49d9631c57b5c65946479ae878d8cd5741)))))
(br 76
(br 103
(k 6 8 0x8dc247a98a7913b7d91b628f559c848e9ea950ce8d877314813c93b3144ee36b390a4463a361e6ff46d1a11193cdd1b4f9aa87)
(br 89
(k 6 9 0x354f535c5788db5cdf1706f6baac48d3b909aa15e721af3d8dbfc4e68e52e2e474ff4266e45d378d92346dae9f1fe8d8fb46d3e22efd2071127a48e969dc6cae2728dbfdaa87)
(br 54
(k 7 11 0x1173fc90b5496c4445cff4a9174389eab2496b93613ed713e9b5085da54d711d3ca6c879dc6c3cd2a35450c755e4387fc6c7a88f8ebcdaf3f11e6a9fe939ae15d595ae4dc6e622fd3d0a15793632daf218e85721cd72c2908d78e9494f850c84aef34443cc6deb23)
(k 6 9 0xa5bf47ecd4a5cb426ce651e3a49d4b2b8af26dab210c2818f5474d7908f5476223d47a95c90c75e6137216ad24478ee2550e164956b86b90ecb26cae2b498a6dab39))))
(br 80
(k 7 11 0x1eaf30d530d7e0854fc6d11186fd3ca13310c32227994b8da7cf21b46a93ef3484fd1eb1b8cc8c7f97a3f48cc6cd54389bbf45f90ed511943c6d3eb3122439864dc7fa447f893c65ea27e128710906b22e97279bb0de61594fa5456c84566324ee12878d849eb291206464458f34993b0daacf)
(br 103
(k 6 10 0x1e4465fa8dacc23e4e27a858d89e9199dc6dfa4f51927709474a2a721747190bd5e66aa9c45d594fa3a2331d7e88e9769f79a5408f93ce60a474c34a8bb2ac4a85b40a3cf2ad)
(k 7 12 0x15a47996ab30c56b5415a8d15a5755823d5a791adaa20a8f61ce42553e12a8f32d5635455a3ccb2c865c44fd1fa88a7cf2206d52071113611ead26daa10ecb1aa2ba3d5623679a548db5cc50d74cc579e91182a3d3f3911d11e5755893a3d3f199197c2b90e32cfd2be43c6c6b94e43a348491e5695d1d5585ecf48722ea590e850878cc44465094a94b43bf53eb3)))))
(br 106
(br 126
(k 6 9 0x2644c942b3142bf0976296616691a2e4ba857f1d03b9ed230879da5d8a48cbf4c88192f212fd42af2466793347c95a3f310bf338ee53c8d42c3)
(br 144
(br 80
(k 7 11 0x67b0c4b9963d4ad6788fa06cf61ca4a6891a4eaf0f548d5ec530c7f94d9194748e4ebf3d81ed5ec51fe51434bfe9a474adbd5e6bf4b8438871a5ea25d36bf157a592b818bf93b0d9e790b325d5e2cc91a8c918874bb2c32d2ef35f87b48d869d)
(k 7 10 0x2467955b1cc30f21972918e799187aa3eab32d2e20caf9a5291867967ab46784babc4b99ea712e67a46a39489733c8191723f3b4babcf2c51361ff1f5689b1ed5e12ead12e1f43e8d76791abd961234ed2e4ed9ea70f53fd2e559e58a40c9706b51bfc8726c1ac7b9192eaf5f87f95ebf0e681a6c7fc648cbd42fdfe7aa756699))
(br 156
(k 7 10 0xcb579669913e4d92e5790e10e8951826c8755bd459bfc7fa658e28d113d50361a741e4a391923246a35684ac9cf509591abc3d55649cf567ab58e2069515a7b23e81a248fb3d8629c21cf6254874babc67a8d8a91)
(k 7 9 0x2cc3db0c5189765afc51843936ab639660a38fa232740d8640d0f5fa2411161a846795ec5438cb18a3152eaf26a40ab4f221462a5d0f15a6291225c639868933eb20eec523e87cd43d47ad3d8a6d94c9d4691))))
(br 98
(br 72
(br 81
(k 7 11 0x19f273f446d9e19f1b4b8cf30e427e9e41b47b9392e0fd919ed7a11f3dd2d2315a484bda7c6d9e223232232761ca40ee7fcb57a2ce429914b46d9e2cca5a36cf428a2a96a0c6d2f0917a598972cd1a48c971eab34f8bd1e70d0bd79a46c73d9860f6c70bd56c6d9f39)
(br 130
(k 5 7 0xa7bcc59a644cc847a8f54ad1e2cd321eccf7981ee4ecf30d5b39)
(k 7 11 0x7b0f640a5ca711b799fa1ed5acf30c888a79c8f3849fa11e4ed9ea72bcb38d87ea844250a247251eb113dabc48ccf7983993242b3e36a71eab3a5a1c33c9f8d8c32bca707b33e729f7987b33c47b0cac8b384a7dfa950c39489f8d8c30c346d4ecf338b327691abcf66587b30d5a0c73d8ff11b474ef3b4b99ead11b4b8c72771b67a9c43acd3321)))
(br 76
(k 7 11 0x1ec51bd41edae4383490eff0c635b5cf5518875fcb40973bdb55d7f88735cf53da3b21055c7c559771b2a69da5daefd0aba59469097e1ff573f49d9968dc84bf1fea3236874b89db2cfd10e9dc6d660799da2efd0c728e4ef30875e93b90c6d9f09)
(k 6 9 0xa32fc474c33c95a65c845783c94643ca4a5a42776b91f23f3113194c8d86fd1e6216361ae43c6c90cacbf7e89f13e43c6c1cd264f90efd4b88714649d8643bcd9f09)))
(br 132
(k 7 12 0xb30cf479fa2cd968708cc6c9da2efd25a5653b8ca82f34b88bbf428a331b59a5446d662cccf429334ba8c4f89dd34f628cad2ce9d9944ed7e85276f54b8bf6784d62e9dc648cc6d66990559b51e1b5e63d48bacd96504af2cd0a276f51eacb3f50e10d79a157e15a42c6c9690af32a646cab4f90f46e82fd4aa2428e6a49cbf1755352e9579851bd4506ea4ca563622f3509f4ba55faa1)
(br 126
(k 6 11 0x28c26636952362468da66aa9a91b92d2cbf12aaf10e33d2a48c94cc542c322e8d932449172771ba5889262156f3acc7d1713222499acc6d2ad7)
(br 150
(br 72
(k 7 10 0x30c46c856baacb309d9ec8f888b31434b8d8222ab939ec7fa7d968709db3e322bcbb167292a63d93e8f8d91f22467c65e6950a113e67a564e52d1b27dfe33d86a3044a3c3d966999283dced2709f28ead9ee46d78884ba6c91b5de705)
(k 6 9 0x1311e69dabc28cd2246f332d1b4fbfc46d2a23e0ad713b5786927dfe1a4639ecb327dae991fe4651b6b9861323fd2751c9451c6c5fa0af334892861c460a8920a6ba66629d))
(br 72
(k 7 13 0xb315e599ea7b30c4790f2969e94b7ac6d662cc23e669f65a1c569e613e892cc7b33d3d52e362ac3fd5a2bde6479a47b12347b0ca2127478ab2bc8379d9e32951fe27a774649e855d9e32952b64e1538d88725d2791d5454e46a5c6449e47417a84dc8ccf61a8c67a224c89f2ade62ad4626455bcdae0f70d17667a3d5a2242b64e2aca9a3dea6bc8cad8879dace1f05)
(k 6 9 0x2bcd721c7f91b6b95e9528c35e1f050b3439462cc59a1c939fe9528e3231cff82a644c4ca7a89b2ceb24a9461ec63a1ed72ce0a4946591ef509f30de6950b6998f587c15129d)))))))))
(br 132
(br 80
(br 102
(br 141
(k 7 12 0x3d4575eb5c6baec266bd6ba76872aa2ecd798c5c2cdae5dbfc5e8b58ea1e0777ea5d76930992951e4395e12f315d84b9414789723cf623c972bcc57af32664766e25d152ce6a15b629668711e7eaf4f3a083bd05352669ba6af525f19a695f1fabd5342ccbba687a974fd5ed4ca690b17176f302bbd57a5a9769998a7c90a6a4fa3a264f35e96621c9926b2b3cd1d5a91712f211263b91e42ad576cf)
(br 121
(k 7 13 0x17a5da3b2f4ac579760cf25c87aaafe5624e8b9eabb09721ec28bafe63291122f4bb4b92767825cd2bf47499c5d275292d49c328c34486b1ed7f338abfc4f8ce45c7b224358ee3d49925a5c0867b0e64b1ad0e10c6b1964b4b8a4c841aed31d33a941fec290b3d7e4d45354193bd57a11daaa945263a90b3d6b37)
(br 101
(k 7 11 0x2d4ce4bcac93aec2fd2f1d12795a1c49d766b85fc744baec4cd7ad7498bd2d42d5eed743cbc6ba3a4ae5212e93a9c5c2ccbd26695c5e6e2f48a9768f1328ba06a69f23a49d762ab3724eaad2d3e2f5aeff)
(k 7 13 0x13e6b898bd45b9583fcc4a50fef54daf46785b6632b9487b475febf04d4f92b23d9e2a68f4dad416b2b22e9b16b199882d59e3da3ec29485292f197faec479fe8e9aea30a59589f30e620c3b78f721cd72ed2733099262bda9cac2d4a72ed273b4782ce1f3b2572f14a5f8a55aa4c4bd17a5a569f21e7b9b8438a0cad3b49986c5948d72ed4155462a3e8ba3b4906b92ebb978bb9dc65fefd))))
(br 98
(br 103
(k 7 11 0x11d52c2f4b59b92b94a6461929434960f242b0c913dab422c972165e3d9474ae524ac43d2451522bd47842b0d571106b1e54a1e4429ac5ea8d222148f16b5543c6c6184a4cec31eaa7358528d2a726e94b0cf246c8dc9d464a49dc34ff5f886a36611495ac9c51a150ef3)
(br 152
(br 121
(k 5 9 0x49c1dc5719cf246c55c9d462ad0f4b07f28d7a46d0d21a3891b7a9b54e195772f05d2161abf)
(br 126
(k 6 10 0x931ec2f5761b4bd6b93e6507b8fa367ba427728e4f889af48fa3689aadae890bb7fa26bf0bf2f65e0d73997646d2f2f4988f08797c6d3e23c43867a5ca58644d21276a0bdd572b)
(k 7 10 0x29691296d705f9ed3e484b552e561edae2d5215da6425e932ae562653e1c4f5485760f699132bd2adaf1b09f2adae14b55b5d1212e6ba429327c872ae56cb1129597e24c8ba7cc30a4c4daeab3692d24465a26519b57b11)))
(br 82
(br 173
(k 7 11 0x5fc74bb0f64f91e5fab4979214c83fd2e559e55b1b1213dc87b091227c87958559e4f756b2c4f929538792fcce43bcc4b9164390f4bd1321e798978ecded23dea61fe9717e8730bf44497e52496a3655c84c217a6b21d223dd2112f2b3d4db11)
(k 7 11 0x6b2fc92f32c2cb11d8d91d7988ed265e9912d1ee3d50e911ea6d9b94989c443fe5e3cc9f242892fe6e48626fd07f308ab89921515ee4ec7f2427b5f825dfe55d2490994f2ad1762fd1352c47a8b2b568a2ab4556267b23e2244c9490e2fca721c7e25d1f2b7e890cdc3c8ad9090f4511e0ff4b9567956d0636292a71373f94e7925494a6e95afc0b27394a92877983da5c579e495156f71e695a1d9777))
(k 7 11 0xbf2f42464e2fce66ba4c3dd131ee4d54650642776b851c3cf311f51a4289b5d5eab0ce4a4bd47894957134ae2279b0c44d5e488f725e88c4cbf42a7c28c792e93217a912d6222427715e5913c48af5fa870d70aeff5e82fcad9d9cc51a452635d0e4bc5e90ecb12a8990f1b4f8ff1226b9febd0da2fc8dc85fa1ac86a8d229322265a369f07e9ac95b2d7a5fa1eb697))))
(br 94
(br 126
(k 7 12 0x256bf50489a3e95d144ed2f21d664b91744e6a25cb308f89cd4ea13eb35a83f92e33cac2ec8f25cd72f11e4bc4c4ae6e7fafc9794127d2f95a1d4b4914d4a8bb256535e697528a5d3443a5aa6a949da5eb35ac643ca5e8983dd1c7325d2b2ee8a2ecb30f2974a8a584f1cc612ee5e5f99c2fd2f79a5c4acc2875293746cff09f32c6193e5999e96732ed6b31)
(br 121
(br 95
(k 5 9 0x931ec529fc7314d4b54a9a9ea970e6b52929887325e3212f2f263338abfc4ba2e297174ce2b0d)
(k 7 12 0xae3baaca6a824650d26e86bd4f6971357fa32456624d66e1de1a9f19e3d4b54f8cf1ea67ad51e1ea6d1ea914b9760ce93a3c318f6679fc536367f8a59b849869277aa5cd6232ff14d9892725deb1b0fe67933267154bc34f32f0f2262675292723c27c8f9996a671fe2a2443d666494ba549899e236cf93893a3c7f8a8ff0f598c6c8ac352ea3))
(br 101
(k 7 11 0x13b4cc49d3e28a489ed2e3dcff2f21a21c43a5e3288893bfc25d272f5688187f8a92f2f12a25e5f1f14a4b8bf3691948c9d3f6309197848a5c9f93a2e23deebb02bafcf70fe28a732452f2f4987f559174444566e4bcbc952fd3e4c497c5419d6a48a9448a8a9743cac11530d2d0e52d2b4a9ee255350da99c5443ad65ed7)
(br 136
(k 6 9 0x51c54912761e4a34564e177459791595d243c85d9ec8f5287928e2a0bba2a268f28d6b3114b9b819e8f4b8f87b21c9f4be364a52f25e93d062652d574c447d0656f5)
(br 141
(k 6 8 0x13b27667a1c9d99f132a66794d5d8bb6bcbc8ba8c0f6d7979354f9358c91352c5aaeca58b597b5e62990972443d976605414f9e65e0aeab0f29f33e262829745546ad)
(k 7 11 0x25d4b13620d19a5d1c4d89b9ec9b4f8678a53d52f572628a9fc52e624c5618a99eb5958950daf50e6b56b83fcc519093cc519a99feb55da648683fca5ea4366a0f74da567f1363d9fea38a8cf19e5b12e20c8f67aec6194a16c7f28dea6b9ecf20f667bd43ca9522ad))))))
(br 103
(k 7 10 0xad17643946584418cec356a042ed5b0d122359165da3c9d8f52b4bb9788a881526972f9b93b21c95976c31ea619b44ad0e40d2b2ed874947c44959032ee5e27cbf1168710e8510e56643279b821e77197f9374ee1af314627ca724c4991e6b5282ed1e4295b35485224453521af30d24d49ac0d114fd550f1b)
(br 82
(k 7 13 0x43cdc8f176ff1ea4c8f510e999784acbfa4a433708795a04ce44cf721d1f1108753541408991fe6790a624dc8fa4bf44987aa153e19d173592b43c4da7d0f1b1fe4785dbfc95a4d7e2835524e8b85797cad0ecb29a27eaa19c7fa4a1a10d97a9c8f358674dd0d5f94927d0ef3)
(br 89
(k 6 10 0xaf3fc7f9374d50f4ee36296d797a1ca59312971754d3788852e2e3a90e4ca6c4caee5e2a68b9329521e369f)
(br 138
(k 7 10 0xbf1372f2bbfc8ea5e2fcaef325e79a1c538f31e6bf22e9394f2f399173dd3626a999615365e49e82f343a4c4ae224acd726d138d92f445277989b1ae43a2f1b3cc3ce968d84d90f4b95c44869f1ae1766311e339d55a25e9ba5687888b0a1b2f49de6c3)
(k 6 11 0x1ee9b2bb5c32e56931ae888d78da7cc31fe46cf3b2aa61fc8f1febf21e5e12f45d1bb4a22f31965355a21de72715a79c0d2619c8f21d1126652e6e9392badbcd8689))))))))
(br 72
(br 98
(br 103
(k 7 12 0x3dbdca318e31d6a5753529681c85661ec6b5e88f31d461ec1667b90ced5b2f22616651cb51f2f69612e539e4879dbf44acd65192b4dc22d4e5ecc64ef32764bcf325e3d9e6739b8c30f6b312f39a9cad28e524dc3d91695a766d15b3da569daf51e10f3b0d643cad8f1113d27a51d857a57d3752e421b4bd4845aaab113a87914e59a1e771b)
(br 89
(k 6 9 0xa51ee8f0a7a6606c71762969da36974cc5c1963da567631c4ca5e36ff04599717a5a36444a0a5e3dbf51b32e76871130f689cbd7626f1126e86cbe9645d960873acbc88c5e369f)
(br 82
(br 152
(k 5 8 0xf332c4ede6659c49098e458f310f2f1ac8f5ea648f97a65849a9cbb9dbf411e8b4ecda4ed7b11)
(br 173
(k 6 10 0x97242990f65d916ad093979217fc6c1acc231ca721c6b39976f311f4dec229caf9ebf423c6f979e62bc8f7f8a34f90ecb097518f326ec324cd64150f11)
(k 7 10 0x484799218dd849e89090f1bb0a64197213c89751ab4aa8871ea6b9bc44585321ecbb1ea8b56849cadfa27a9bd2c6190f2b8893d2973713e478f55386b6390f2b799374452127aaa871a09d50f8d84fd1495d0445d2e4fcf44a8d73723695a1d9777)))
(k 7 11 0x42abc21c930879d9e67b57af4899e64e4f35184dd1e7b22d5ac3226085a0c6ccb11f115ea7c7f89f29cbb17a49ab65e2b67611b5395a21a8da7cad5ecbc7e9218dbfc3d92632d0f3bada5c4784ac9cf725d7622e975196a40c42cec46d3b49a5d4f31))))
(br 94
(br 152
(k 6 10 0x135112a5112b52727ea5465a229792779bd42d497bd4f22250e44c559eb054d83f5127aa1d661674bd964792d3dce445d1b59a14aebf52b3b)
(br 122
(k 6 10 0xaf2ac9ca22f31564fb2c49956ad0a32b65e4d51124f414bde6113ada5ead9da5c829119e888b2c97ab682a50a9c463e8d8879d8d727c8797acc2b65e7984ee3e7b2569d8b3a5cbe22cf)
(br 134
(k 6 11 0x4bca98ad97c6c8da5ef30f24d6321d49523679a14a2ab68209214197d155a5522e9523697a16d2971964648da5f4156a945191f4ed176589f4ed178d88315e5eb3)
(k 7 12 0x3cc4fd8432c7bb0a9421f418dacc5a8b335c6bd050a294b508da7cab6bd059635d17505e611e414b56bd6ca50ab27d0a5aa0a25e7b3587b23d0eb388a2425eb3828852769723e2ad1ea52ce820954b94a2ad67410d797a568f96705b0ab4398b5a269f2bc9ea3d0a4bd1b296f311f3b1466595a27caf4ad6d2e1fa952b54a26aad6793b276fd277390adb0cbc9aa7697c6d6719))))
(k 7 11 0x8f32c1a52f15ce642d6c2beb61aecb23ea63f51b3cc40e7a7ba3caeab0672268fada5e889e6c30e242a224f5fa464f525f0d798f71e68ba5e6b21d96a51964c8957f91b32c7aa650e3f51112b1b4f8871974b1fa888f58d887659cc47a264ca3a852228d9970355acc46dfa7993b4bc9dc6d6619cf32148f44881d845993b47c4447bcdea08fcf5036117767093554b218eab8f8ab2051e59ced5acf)))
(br 98
(br 152
(br 79
(k 6 10 0x7313752e2297d2446c8f2aaf42aec63dcbf9b87d236735987390924478b324e8f9edff6711755a2c2d636cd)
(k 7 11 0xcf24231d9ea723618f7d4165ea5063a54cf5a8cf5389dc6d1759ce48ba722d4a32cc7b7e8c72f62249c8b2db4b26e63ce45396b2b97a0c2acbd888ff19a90c5e361c52116ab397aec1fe8bb2d6a2d521235563fd2f4b865a268daacf6d715618ea76788b574bd0cb2eece9d916695291b444a324e8daacf6f3))
(br 136
(br 103
(k 6 8 0x1673746c89aacc71654b69623687236739ec843592d4f4f64b53ebd13724e97da4638bf9bd54c22ad0a18e871cd6b49)
(k 7 12 0x54ce6479ae2153eab156a30ab90ad41ee9f2ae6e2ac879d9212f439a76930b235d3b90aac90a7c87ada5c25b4b23b3bb091d1ee7a12d2c28ecec49cf642972aac72c8978f73d5e85fcdc3d827c84a38eaac978bf21e7695b1e92a507363a2e1f49da8e73558429f47b91b979cd3e25f4b4ec87c6d0eb3))
(k 7 10 0x1649523a8d9848db34b514a2a8a36696a25c6ba8cb53363e154b516acd8dd6c4ed960e6b5978ff1cc874ee36b30aa6696acf1498e8b333cff4f9130ee99bfd3b3d87b22e9dc74558b37fa7d9619f2b2066588ed267695b1c52d3bb095b2ecb3a4bfc5a52e678cf5a8cf15b695283992e30b2d0359cde5e4cc659eb2f067cbe574b066c759e8bcf45da1e24ccf8ecee3721)))
(br 102
(k 7 10 0x99aec8d88f9788aa3de60af197f99eb50af5291b23e6bcbd6a2d4a51ed2a2fc4f9e6af19eb57aa04294af25435d12b59e89d8bf2ee5e65bfc6bc6e32176971e6cf7ac84232574d91e5183cc6c8f4f827e5e27de6815f8cb12a3cdea8f4a47ea427ac6d7632c6589333cd79793f3719e33c9397a3c45e565d9ae4fc6d6b31)
(br 90
(br 152
(k 7 13 0x909ef3b46c2cc8ba6c44966d79e8d77bd4c679962cb3b33d8e0959dbf45d9aecb7f8494ee36690897e9170896baae2235ccf3fd171773b8da34a597e2769301457a9b4499e33d66679c821d268f095499371b1126788925526c7958cf2557623c4d95c52cae5dacc3391b8ba25af2f13688a363f897a36bb5999e9f)
(br 136
(k 6 10 0x12b47d1b1662adaf532064d90e39839a1daf2f1ae59a344997e5791e6b839aac338e69f599211672f67ab42cc569ae5995d56455e667895b3d3e47c67a3c8dacc59b5e5ef5)
(br 144
(k 6 11 0xf325eff31c87aee979474ec933fd2fadc7ca39e652eee3d65ed71e665a5e8fa941571f56b3c65a5e4bcab1af1ba587acbc9ec6e0646d76b3)
(k 7 12 0x7323e6bd6c22d2a22cdb1523e7a88723d96a527681a3e10f3b6593b8d847d2419c8f5da565eb305fcee32569eacf0cf5688735c7b97ea509ca5b538ba768dacc4fb3e3227dea1ef5316667a7c4ed671d0874488cb2cf55299e3d4639cc4fa7287598cb29619d76b36bcbec281))))
(k 7 11 0x7f9e62ce763dea7193d426acf4ecf38c9197a9ec9d9192b4f5a993b3ccf60bb59a54b39ae5193935cbb59c64ad15a23de66bbd65f6114a27e0a1e5150f64fc155a1e6a99ec33906569af2f0799b8b387a7deb112565d9ae0793ec55050f2f54f94b1673935c7ea5ebb0f551bcc3c8bb479fe9fb38498feab9fa10f2f63cac46e5ef32ec5dace7731))))))
(br 136
(br 76
(br 94
(br 79
(k 6 9 0x82bf5152067ea2b370b543c6c31523270914e9274be37130f79c87bcde5a25e7bcddfa4bd3d8db5c8d9371969d1670f9c89d1ef3746e2af5)
(br 151
(k 7 12 0x3f49da4e7a99c44dfaad0cf52936bb05298a8714a937e88d98e875ab5c244bb96896c65497e9152565dbf49ca2a10eb5285fa9b98a4e244bb3f6261672d2d42d5122ed4a59bf5ae46c4896b390fe5ac55ea571fa455394d87ea9676938fd8989da44aac55ea13b829ea910c54898f2d089528ad82865aa856a5cbb62bf5ae7b)
(k 6 9 0x35cf57ba4c44cf56788aa84d7050cb6972722af579949123311fb1335c0f3498abd6461222464e4b4f76b89d1e4339ef157ac8ea67b)))
(br 98
(br 144
(k 6 9 0x256972ecc7032d258f1d44c5594a4bd3b2ecf64ac9ba568dcbca4a3b3b4bb5c25e896b93b0ab4499f3711259c6deab511f44cf697867ad425e3ab39b9131ea899ae7543d3b8d9270f6d74758e91)
(k 7 10 0xfaf755976d70b346bd47b859a1cf741502911132edae27c9da3a55d1b89acd232d1ea8ea96818891eacf93a7219e9116667bd425f3944b5d02b512f408f72932f9d82fe92a58e88ea9421d031b8988115613eabb78b59cd245da949c8ab2ed022ecb27b12f499564f90e4bc7b21c9f2ca5daefd))
(br 122
(k 7 14 0x45a7647d74852ec6795697d2c27c77558bf35c8f17e47a9455a24cfa488933d023ccd7284db272a626c8f35cb3558b39cc3c438ee4f887598892cd022842ecf243cec13ea19390e4bdaf5d36c6c8d95621cf31eeaba485726e673dc879e6873694b4bcbf3dc4e65e2ccbf4fa1d031523e52e5e9d9670cf5693f1f2cc8e93ed7558673cc27d371f1564fb5ca19b8a5976a12cc9da725db5e3721)
(br 86
(k 5 7 0x2cd531232715619d3e67c4c9189f5999f1d2429c822e42f3073acaad1227d66d7)
(br 80
(k 6 8 0x89879a24b36bd6449d3b2b8f72fc93a9844dfb4926f5597a9440a6e46c814deaa2267ba3c3ce423dcbf8acde931d1033f66e1ee9b35c3ddae9f368871ee7eb5d0331)
(k 7 10 0x98a6caea469fb5c5f91e4bd0ea515615d0e4748dc4cd74facc7e93b8d97ecf0cb4088d9ee87a6c96abad73699e1032d0c752c8540bf48ea266bbdd666525e2964e4ae2621c7b95c5750f2f6b95325ea52362ad1b131564bd4a21caea72ab3ceb2d79e8438c74da0c2733725ec722e97a771b438771ee5755b5e6289))))))
(br 90
(br 140
(k 7 12 0x52c13ef59ba7627cd72ee631b21a0ad28d864fc369630c5fa2ea6a7c87428a5cdde72726218643a7443a3e7e879530c327e970d9384f99f3117a6790f2f8dd741247952821e7689a949d9e71d18652d0f314095d24452cf3315ebf46a92f102d54393b4993752d2f17e7bd4c2fcf752967474f8631aa872965d90e81112bd618aea4e5da3cd5678a50a393b3de72d)
(br 68
(k 7 11 0x205872119e4b5212074561b1447897b0d5a485e70d137b49274568230c93a289318649a8c9b99e42f525a8a9fa1aa6710ecb28d0630c930c347af4338452f51e874886597a8711ec36bcc46792628c98a8acb26235e5e8f256d5438851374bcd57e99c4392149cce6bb2c1accb26d0e8f3cd4a11ed719c67ab493bcd8749)
(br 60
(br 164
(k 7 11 0x35c91a6e95b0c4391d1af2b49ca2c8c4097b314f879a0432af5865f04da3d3e498f3619b45fa567983b97e56d149592b93b547d9e73761b3c176cba288519c8ebcc578f35fb2e6e24ecb868cf20c3f50349e5e9f13b7e99daaa5)
(k 7 10 0x13b4bcfd3cc49d1d5fcdc9192f4de3a27c8727ecf8988727c6d29452b3e4f0d09f33cf39389f242cf8992113e23d9f273cd1b9bbd421d36146f746dea196bb27667c757f311e66788dcae2a368f35e88da9490b3c46e57157a9031eb1b47447843bd6375d0f526e37159884f9b421d9679a94528f343b3e1b59))
(k 7 12 0x93519b44f92621ccf26ef37ac84ae8cba589f24c878d8cb1c606294cf938c3146cf26ef390c3430cf3459064990349cf343a2a7e8569470d454fd3088e89b569ae5dbdc569e665c0c97bf4a59e727b4833d4665d14798f3338c326d5a295973715a79c346798630d5a33e3a95b564349))))
(br 94
(br 126
(k 7 9 0x2fd2f51430c54514c54391931523130791123cc5430b1662252c548b5c296b79e66229279a2a2a62b0c98892488d74ec5fcc65210e19d126125e5fa2649a4849246322acc327c98afc9d8679884bd3f45a499427c97a4ab4f2a5)
(br 138
(k 7 9 0x1ea9d0c312b949b5ea490a5939ae1fca39882468d9fcf651ca5ea6112b1e6bf9888f3cd2b10647ab443cf6519e6bf618a5257594c5ae52c48cf69792b61ca48f87f958d78dd649194b8d94b9bda5ea79)
(k 7 11 0x43cbb26c21e5d9e4f6f51065db0c4d891a5ef719e9793e24c7d3dc9dea12f1f4bd2549eb246d27098d1e072f44c479962967340d273dbdc44d8a21f039291b1ec93a3e1b5944893913819ee7b113568f74dcbc21e067bb0c4bd2e1ec49cbe4e1edeef594a444d8f3195860870f727478ea2cccf8cc9454d1220e32a50439ec3dea68f44b15232d)))
(br 98
(k 7 9 0x56443ca4449b47b90e3dca321c479475944c3426e89ca421d5e8948cb4a294a35cc3294a2bd65215661a8d1215e7b2b4a325a47e8b2948c84262899250235e4230c48b5d319484bd874512f1d1ae4acbf61cc48990e1aa5922642224615fa9692fd)
(br 97
(k 7 12 0x42922a51ed6b14b7ec64528f67913a3c922214911e53e8909088a2cd1cf64ac7924e95d262a2747924512870b24292d51441a74a4bf492454fd3090f2b4a4c54fd3c8f72067b9fa5943522434f50571eb473dab4459223d4f2a590ca41127ba44439ef152c8569232909f2b6927a9e642ab24e8190640d222065a2d29d0bf3de928528c5f9ee519e62a15a41a749114b7a9e642cf)
(k 7 11 0x1ea9d1127aa141e62a0f2a5909660872ca452d28e9bc54fd07927d3645d5b2157b2c33e3a33d5a878af47485969274c48ea741ed4a49262610518f667c7692798a89288eb3dea9d115294cf81a4a8683dced232269bb3dea799084fcc43d8879587913142d253f130794fc75fabf))))))
(br 102
(br 126
(br 106
(k 6 9 0x2fcc39599c5a98683266456569f14730d3b98821d1799a5771a4964498f6658876186b5788727d66952562653e30c95a0c3289930a7e9b21)
(br 127
(k 6 11 0x5797f470af1d166d717e9929632e3e32d1b2ba7c9790e3588f25cae4faf43393f2bb0c5aa3693252214339ae4bd2e5e2643db5c8f25e76bb)
(k 7 11 0x4ed172645f92ebd0f6a0a5e872769797e4bd6a932d691917a594d264b52f65665a7c4754a3d93b43caf2fc3b946bd4388baec8aaf5260ee7b2569199c8761ca448d7a4bcaf2f50e22697a462c667a9af53e2f452aae48d7a67618bb2f4c316a5d87db5d7b2f087a256a5dced268f17635d7a4ed0e09197af4bb4994d2f44c86724d7b2f48d3f1b)))
(br 106
(k 7 10 0x93a429f14633d6a8a85799f4b0ce57cee428e859c6c8d96c45a36b515e4187d2b9264cc853eff11d5f96610e96b3c4998619d0e46c9699d9f2b24f1d5abec5787b6196621c9313b43926bf2cca6b0df70f)
(br 141
(k 6 9 0x9f17a5d8bd6b92f2d4bb67bec15d7a2bcb521c5aa6496a6abd4f94d33c4793f27242975d89f13eb304ca7c8f2baf43daedaeff)
(br 101
(k 6 11 0x12f0d75e8bd51d0e2ed2621c5da4d3afb17a4f8f608f20cb2b517a91529662951d15e5d9ec9f5064e52c93aec9f0bda5b5e2a2bc3daecd7176931769926a91a7e42ff)
(k 7 12 0xfb126ff0a9ad5ee06bcb6c2b57d9212d48aa42bf24e25d4b8a8d725e42bb7fa647d85f889b3d76f79489d518c327c9593633d76f713e61c3c25f6154d7a49d4761933176f767bed1e2bcbb17a579768f1765915e5993e619768528c2ecb3271761768f2cc54679860f6bb4cc85ff25)))))
(br 90
(br 126
(br 82
(k 7 10 0xd54dc5c6923dc49a653b988cb23cb898d3ba09649789f2ec5db5ca7899177b897a964b1aafb43a045f93e32d0e4784fa1cbf3dc619f64d9772f33af49d9176b9e64f835cae8727e3635c5f1ae4f1326595c535478a8611ae57a58d75d99dfe19443985ab21)
(k 7 11 0x7bb0cd710e1aa878988da1dae6912f5ecc47fa8221cd79784fb5c97a1cd215e46d3e27d0e6913e91476460d731b0c7ba4c15e9a9f1028713e61a5e15cbb7faf6625f06bbcc2bbfd320ff2ba6d7a04f4d8ff5faf44c502d543897a42ff49a248e9aa17e577f835e367fcbc87b550e297372af312631b13241a3a48cbd3eb3))
(br 121
(k 7 10 0x3fc33a5ac31326a9028724e564f59687fa4ec390d347fa4e2b6ff90c8c9795d43a1e1e46aa1e4e0816a8677fafc879684190e712649d9fe93b5642a508b7f91b3ec90bfcc25d92d4864ecf1471f72761833cbdfe46cc33fdae1ab4749c8db5c2bc87a3a82ff3492d4cc102bf484876ad1c21dff2f5294709b33cbc25e99a1e1a48d277fd05eb15)
(br 106
(k 7 11 0x3bc9c4f9866790f1512797a4619ead9dc8422a87c4c4fcc50e4bc4bd27a6a7d1722acf1154b68e87a1d4a2ce33e8f2d21e10287a3c5452c9d86fb11d4c64e44c8913e51d0eb309f24d7e43a9493a96cf9694b49c872b4238ce2b8836790f478a8a52b44399e19e8352d1e42ff)
(br 141
(k 6 9 0x132959af2f056c34f597a4c4a92735d0d22a93bd65e91a7c89a1acf04c90b5749d3e24e9f33c93568cf49d7627c90a96572edaeff)
(k 7 10 0x22a8f54d3708711e9b4cbdc569271af2d4792da9bec1ea9f17ec333d5b0d132a6a6235cad11615d365da662a14b1aebb9a89f35cbba6a664235c870934582b89f4b4d8d77d8b317ea55da665aff087978930d797a1df61ee93a4c878682b90f4b10e49cbc4757e10ea5a582050ea597cb42645fa94a0a1e960aebf35c6ba1e5f1513249c85fecb)))))
(br 106
(br 126
(k 7 11 0x21c25e42af13e7980f67d0f6a54fd1c2153f178983d82ba6ca54fa14978e83dd1d230f64fd2c9ba5e9187b0b26ba5bcdfebf24610e5f0ce3b90e7b2950a28e799eca5a58a4afc90abc2ae263ce425727e979492bca3a3a1c428fa40a9652a9e2ac3)
(br 144
(k 7 11 0xaf11643b0cf30f645a962bd962fca3abde6ff05054d51d4aaf7f90d10f9d99e79bd44d6b62949ab3e8eff079a95ff155f90f0ea52e9a7993567bfc93a8e6792779c55867924651d27679158787a89b32cd2ad14b454975f89757bcdfe9d)
(k 7 11 0x2cc93b0c4cca37d8f313b7996c79a8dfe87afc7f89f254f3146ff1477fa1e79bd57e224a5bfcfb11252c3d8685127569e60f6b5c4c5fbfe8e25e13643d1df679afc21d0ac3998ff24e6186725dfead08fa9d2761bcd4617e51e2629d47acb0e1f15)))
(br 126
(k 7 12 0x22a9d1247907b4e8f24b89d22a792369743c4c2ec972549793f15988a3e044ad2c43c542b8d69712ebb34bfc44d2f1e6623aa4a3fc507032f2260d65f318ab5caaaca399764b8bb1fe974aa443683d8d7439252e2acbf2367fa7cb8913959ae79a5cf227c21e967b9cc12a4b9b90e2ba5cbb48a941af2f3dce6262791ae43a7491a59315d94b244732ed4a2629d262529e62ac3)
(br 138
(k 7 10 0x1ee8f1fe4acbb4ccbc25e271b1ee7fb2c4b97ef30f37a834d1c977fa8cac95351dea25ed78d8830ea41a1d463fc979eed7658c317e5735ca6a5de69d1fe52e4a35d13296ff8d87a9fe6d1eb330ff4195aa39784bdff271337a9fe9735de679)
(k 7 11 0x4cd0f28c4cd0f28e4a56933811fe8da5e43e4a17e732ec9779da47f8d730e6a4a87db0cff9294a7a9247912f44ca38d85da96ff6584ad85e6568fb3fc9f99f270fb97a967b9cc9f9661ee8f67aee4a91))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [105, 119] [104] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
