import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.R1.H2`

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

def rootR118 : Nat := 0x2000000000000000000000000400800000000000000000000000000
def rootB118 : Nat := 0x3ff200000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val ∈ ([105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 120
(br 121
(br 99
(br 101
(k 9 13 0x254f7484af12ab320e38a02213234ac38c1d2a20e952255e1fe83a5566cd11998a4641c839129f5791146446c1c7f90d3fe468391941d1a792967ba2556c511a4f81e43cc85ff191217b8f744c543c9ee23279a4c1c2048c9e6924bcf795c25aaad0ad316563160e80a324343dd1b194882bece9515f213dd1245507424488cd44c0453913196a92110f0111a8ea5f0d05713e4215d0e41def194cad47f8712a2545ee8d2228e92f3de335d2a28cc342251e57cff598b357cd5324ac7e91166a0b3724e2241e4c6459b65e571194565e939ac8392e1e48911a97978414f26f25e5619a82a5c88a266e932a23361222283b35164452521a8d464f3334fae4569114564a8089922a83d2495a6e4cab44295a20b23454fb0da891520f254044aa1211e5b8a89383d264e20a8aae441e7223d732512a5c95a15f2388a0e15a7d22457ae62b491398396623cafa8c351a4ac95c3488a244067296a228692b2930d84c8c4f89fa683fa4c9f86c1d8a1e41fa9c5f089266aa3cbfc4c886d347bc85224852f48d4eaf2aa4bd2b41c6ac8cf29f0916296a44818ec6a74ce462148d8aa3e32b1)
(br 87
(k 8 13 0x1526493b3dd73151562ae2e2ae4711296528a59784c97264d843dab54f91c145291d1fb213d8ab0f655a2490a964e065b9a2cab2cc51943458a32a556898b8a7a54890c63f905629ec2558aab91c04116899a854916890b59c95222d8aa5192629ee5e2347f16220d533b0c99a8b1629ec589521e48962aae470d0892965e16290c9c908c51f5ef23558295172f25e25e9329d4a598a791c048aa46f7a592110686cbc6a87b20d634722a4351597a4e771912317256c5490858c854f199382c52a56973150a7a928d3154645a245295a449067f08d51962a78bbec1351bcbf629ec2258aabad8fb14940456c96967b09fa5a2cfe4bc1be7624a8cb5492b244151ab921ac5a59ec52d8a5c90537a2ca092549d6249daa64aad265248b135a49572321aa494b45cbc4bd165250d3dcedef07)
(br 136
(k 9 13 0x2129f26e9589fa12952feaa0bf4165709a4ab47baa22fd213dd530d1335f9ef1921229495c251a3ed2b54a4e2a2fb2a21fe132b2761e50914b5195d255a214a51179ca92476a28d02cc5b9dcfd2aa9868939e41552a56a641dd072fd2aa9929250a7a1e66fb0a54788fa797f2b05a87b52d251e5fcee32b11565f8ab17ea527eb395a0e204792647192b3407b529868f1195264e9ba669f45892a0f3f07b91a0e8f2fe762473924b3f14a46962294b13188b28cae4fcbf438550d67922d3f337d8294b6931874f1165992e28e7b162c30a52da4d1f3f14e9985467e5b25d269f23251dfa1c4fd49afe56b91563dd3e3ed2b5892b3d88f2ac9f9185589f45c9c55c5c22e670d25afb11a588a72ae9e1ec8b4f92d5fcad4a22c932564cdf69f286998939dafc4f89f38aae0e12b2d97e458b92fcf6a505b0b72b256bf3d93b149544b656509292895fcad26b112541d162c4bf4ce56565f69f162549122c452a24be292812a4894faae7ec5)
(br 73
(br 157
(k 7 11 0x58c14988a92c4bf928fd2fc4497e7bcad731511e978b317e629a2a5083225aa62aa4296caa8a2ab90aa52a428aac5ff190c92e4a90953fac4bf9f88aaa5ee08f9fa2ab117258c649591268a328aaa452a7ec597c346892a0de436821b65e6a9ad522328abfc8f12549d15829bd7225c8f24a57e1a7f08392a32ff588d50fe8c98a12daaa518a8cac48c9921e58aa30798cae57f07)
(k 9 16 0x4aac45fae431519588ff549b46292727d72465623fd528920a8b9192a486a2ab9979197f88ccbc96c5d7ea52cc405259691542501436ae2c4b92128918a5cafe6e11259ae47e91762a9423d073fe4a62ac422f0d44841bfc8bc050d68892a360ea99f824b2f3351ab924ab120e86b144860286890c35126889783aa66629420b2546ac483852c050d41da2a90d51732f529662032725b0714a4050d4494983cbd526f1625489115493ac486a2ab9448f70b93895483a327952a7c5491252a628c919232a983bfc4488558855172fd5283ca958abfa59ac0b97ec743f5731518b0d18b09979353154312558cfe0e0fd8ea2a8681e54ac529292ac492aa2b98ccbc808b12e60a2e4b127e3327086ac4b9a88ea13f3f4d4589734992c1e967b20a20e7f3fd664bc52d240ab4b3d8e2112839d48d0a6a5a4a7c9988ac1c52c6696ff5ca2c8b91941c83b464e23262c1d175f91d1196293347517465a28d0c580a3220f3f92ac5feab23a5996229a8aa0e84b54de2544aaa4b19f90922a868c584aa462ac429b518ca1a8a91d435091531537ae65e2a4b10f63352e1ee3cd44de23a9ac250d0f738c54b6b94f8c51aa68a1a0e2a58c9848ca1a77119475fa38ae57e344c5233371926698a415a2951628288291b5f7fc965a2cc41d56d11aa53966c91124250525e7f9e54ec51aa628cd4488c91aff415a2a50f78a864a54d1838d58488d7faa456d5f49e4a4492715293c952a4158ab12b6af97e16652bf62e296a8bfe324d5058494d20a58d7cbf8aae6932b))
(br 150
(k 9 14 0x15b3ee2e894fb14c920292a0e98a64235aa15c22ca32bb5532264a18fe95092c1d9a263157ba3592b312a92a322544aa34425074a9327166901224a185793a55922648d22e83a55a222e53cff91a0e29291a628ca0eff469e495a624c632838bf3de128962aac41d2a809071f693c0512464951174a883a5692896a92720e8922e839fc52c99d260e80c65a2117348f245d12a307bc641c5fe6a9dcf246512ab62a9415635c1e4a41e024ad0941c8a859d2cf783c9423cd644c65aa3ec528952963b011561ab514ec529232535c1da20b6a50fb2465b51a7c10b07a086f6a8854faad8aa920e3ec2c87741e928d20f2713f7f8bf16e2a16749166559de0ea907d2951a41e4e3ed1541d5295928a9156a4c9e021f4264a4a16963fe560fb477d97c598fb455072ccfa0f6959f67d52c953b8c92b0ef490559252b91c2420c44a8df7170f613efba6c6455c1d8ab1)
(br 66
(k 9 15 0x107053b44ad82a3a12ac98acc43da421ee3b011ee4d4a7558f795c642c4d6234b195935544465eeb505f8cac43dd3ec53d8bf18a7555c34485a218aa30c9358953facc45592ad9889cac468a641ed5a11a6b1fd6625562c922a5060ea9928b526635a942656a4cc689ad4a20c599ad52d5242b18c8b3116b50d146a3254a9415262a0cf220c478be41a8deeb186cec2cd5217e7b528b1235274b82c506fb1ed3e485050ae35c545897e82d444f97e7520acd55858bec52917599ac48e962769bc6642939ec2fe4a82a1a48d274ce32ab05fa254a12ac95690512b15588c922a86a428955835c1d214344f91e438ab2b8d71554cfc3454a569924bc59afd52454839671958d44aa0b13facc59986a918659a9420ec92c4cd4aaac8ba5e3fd2f3d88d959567da9cce09f18d46fb0835f93e1cc537faac558ff518839fea32f89f28c98aad12262a33d95c478b14b83dd34a54c5075194f2fd3f22e8cbfd566b21a536321eda21ed8aa73c8c52b48cb4456b24478de2fa242254a2256a4348abfd5b33107192ff5695c5a91530d5a2354a6b0d17f8794fa9d160fb230b12a64b0712558c3416255c8dfe83c6450d3b83a461848d95c55ef49)
(k 9 14 0x30d72a305592a1a829254158612e45c1c95c25aaad24a4961a3fd07425aa25d86a911e414d50fb91b1546232d54b92ab1084b552a1aa79a785711a62cce7e4ad7e18a9515ac32328299a4258a8d20a90a321ee9fa668d2564ab17faac146c51fe46071998ff258394b0fb519567912b35d442265e7fa2e321533f0b11ee475186a942b462ac45cacd3115a5994a3152758c960a2fcb11aa51d4afd28eff8c8f725c830b94654a8b25e588f62ba8c45ace0e2a445acc46ae454b243dd1a978992a4979eeb98ea94548c520cf20f6a54145191ec5a88629edeeb18684a8b9435195fa5c7b8b92fd2ea51495ca1a4358a25c8f8cac4435194b84cc34c511f195888ac6429b334551e48d330d0d535c1d528308cc1d320f7479197f9053dc6b37ae54a8b0bf988ff4560e14ab931420d52d50ff62a42b18c8c514d48d8ab111ea929a64932bf86a8c9585891a54cfc9fc8e1a4c422daa29563197f91921a7f83accd33b)))))))
(br 104
(br 81
(k 9 16 0x20e82c8d13045cbcd613f173fd2c1e55645895314a57dc9c52a2e14b5122e0f33226f70a9204c91a6963d92f45d3349cf22332f4cc506268399e53c9d162b70724293c4dee41c97a0f192470d0f71320213f3513ec52de1b1baba148b82ae4a8cc1d1799880a2686d5c8b3ec41ca93f43294b195c84fc650d45d8a5fd2e5e19e5b25e224a541d3e67d2cab1724c507a0907a4bee4e9323645c4b98a5fcbe3216723293258282fcc52fc644a8bea4c5df62cd31296bf2372f89893aaf29085a4a271924ea5c960ea1098a0ec529a9890d83adc6aa0e0a986d3e36b33f90724e8d8f791a0ec511d52ae51e41d3120e7d9521dd4ac51321ec7e97c97498a90d649c654ab99788b10680a362360eb723606992d2e0eb36788ec0462c351341c8693583893264a5356329d24a83a26f75fcec52453d4952bee3209164c960a19f1b23691d3c242a56185ec9f52c651d5fcbd278087b1ad1b13f27166314b34f87b5fbde26414508fb54a146496e9529627cc32aeae464f6a516653d3b8ccd60e14ab7266bf0694f91ac523a224a54f94b3ed7e46d666509f6287da7d6e27d66918bcb42e4b72cc5996e022761a2dd3521a82a6c82aae4218a7b1414756e2de0a9b0c52dc9f82aae5a1725fa7427d721fb5b5f96e6b21a2de028ba6c16e62d051d3b8b93153e8baae6620eab938b91aa3d931a0afc48d079d8bf2722fcf6c5ad9dc5fa7c4d6b6b37b8cf0b7318a52dcee504b92830159859d05354f96c2949f5c880b549aa7d66970c53542258b413b8c54faae371f)
(br 75
(k 8 13 0x932369b0ea1dd2a47cf623f0124f076aaac4851354913528465076aaa489907465137ba965a0869a4999ef1927a950a11d6aaa489a1c89a32f750b0c4162620286a328ea2c7b9d89d21ccd1fa3c99a89897cccf78c99486a26439197ba9444d1a7e87ea2e4f054993f0ca529273f60b2b4ec528fd4a9273f60a14182c9c24d1a38cd44fa7efd66aac8c89dcfdfa7b8fae44ee26959190f71396826d4aa08f66acec529528ccae422269592b3ecd520e899ed427f186a923a8fa26fd9f9191732b1524650d5291d1732b4f9ac7ea32fb12a3a8d5509194354a9b99afc8f91f908fe44ccd126358ff0546890c0507434d55491d20b1f13f137e90d2571921b3509f9189b8fc15ee1868535513132559134693e47cab8a3a649f90bfdaa6b28e47e6af725a27c8d3f63f0523e4fb3636b3)
(k 9 16 0x2e412ab97ec749dc3461c842ad925cc4c2858624d7224cc32857f330551268fb555619e935c889a1483a26a161c9c4d9565c852cb47ea26a1618ff24b351ff190ab2e93e44932fd23223f25282a6ab2d57ec4d671b044c4fc66ae852858612713226869fd1926d7e24d1f1270d08b49c65724844a44ccb62686a944c91f5cc944960e86cd4214be9294233d160a57f99e7b25ac326a8d29aa5a7cb71959bdc22eb730e961f6b730e4230d7e31441ca5359f6b730c8399e2ad0733d2a2dccf909ce4e21a7fa9428efb8c93b86b3c33e7696c1c528d531490c059e33c5b9fc9aa5aa6a460f270a50b6cf2ce0216e3f93f4b8393b8685bced2d2760ab65489fa8e88959642ff1aa25434a956e4b5867f05d1ad121ad4a9f89cfd160948c550cfd56619b42ad8a2556e17586890ab6288b5b81fe272d61a941fa80cb480a1b3b45880cb586cf24a1fec34291d30d4a6a8ff1bc9288d529aa7f89ace364942fcc35289b24cc36788b46d671917e4993f46d864843fcb490a5296a947fa3e5f86b3fc956625ac32947f8feb345c4c8c8c32ce5a30c23696b39289dc94599872d45c1c468cf4d8b34984d967418f8bf116cf9dc35eea903ca34a139907458f722c9392613e19d1b1b8faad720fb8ea941ec9f838931ee26f75f852a7e2949fa58a57d9fc4d91f39c6c9f9137f91d2029f4491d13f899a54a10a8d1a49f83a2d6e0ff071125cc4c2ae3e45c6c0ff2524a9f838949732507f92a7c1ee52a58986d0e24d91a9123e7f82bdd66cd)))
(br 84
(br 98
(k 9 16 0xee830ee46d133dd3ec313e29647eb2778d895a3f0d13e47cef117baac4250d7bafc3ed5e2bd1b3dd3603bcbe1ac90774292d8bac54625623e7ef72bc479093ba8d561ee9f1620a184cadeeab12f8d91944495c25ee9b0ee559aa58847907191dd3ea336c8c3deb62e51b24f1311b5897f11a69550a3adcb444e5a88d362e1472d3dc8cc6c8ca36fb2b7099a83de662be47490a32acc327dee16d5e27e362c49f91d047b9135788b3de6630c2da7caf8dd361a1497da272d4a496a270914155889aad622fcf7293134f83fc4cbf61c4427cc39a84f95e754ec6193e8ba08af22e930d9fa248fa2230c92a7e4e495ee24a24c35a8e5b4b08b0d6a396cce2e49c9da4e8b1925586b4f92761a8ca6992af2324ee4af79a8af3dc9d8932ad5f4b0f2849093f89b2228faadee45cce1a0f74fb0c618f25aa2c24a4965a8890c4d5595063e1c53e737b92d57916ab9fc1c4da4e2ae363549f459274cd1f2671120e8994f4894b7fcb54611641a446a91b97bf55e22f2d4945fc448b49c3ed114d98655c6c96a32f79593b24c5f9571f07dd85227eabc5f95e2bd266195645c44c4d172d25e6a9872916220c8b4f89f22d87119f845cfc7bccc55c6c30dee7111b5883c8dab130c418b69f9991b97a8e1aa511b2367bbfe32808a32bc4dbdc8b839191ee519ac9b46c83a6e8b8491130c84a228b9f87da1c4f909445867f20e0f34b4be12256228b1254649bc2536f79589dc6c8d95e4fd334593722dee519a47b95e4584f51cbc8894628cb65fa7c2573f17f3388b0e1acf)
(br 92
(k 9 16 0x579ef2347c7bc9424d2a5a844d5d4a91f5ad049384497efd157658fd2493a3f558885f86192655a5c8b89d544a8ba7ec063a11691d84568af91d249184fd64bf99bec5aa5e25eaca2e67072b21565bd86821273b17eaba4c7e2a4bcbf0298ef1155bdc7fa26276f736da444e3628489a4d114587d1dc3b9d55e2228b07550926ab7ba4441e5e5f84587755c45077bcccb491347c46ceec244e92fd92cfc5a92f22d4a2d55588a3a117494bcfb47e2a3ecab46c8b122af0a5a5a8e4b17055c8d2f47c4dea31b11f24e5f331273b4b85aa771b049c95225acfc9792fa4a7688ccd1623e52e5e24e669d9ac9b91f59c6ca4a224891124aa68e27724e66ab13349a7619f3388a2dee47cb341c8f93f23092a94d224e828ecec24d1e16c8bd357e1dc3a94a930bb110da16d4a4b9a53f330694f88b46cf747d4a2949749cbd4624624ccf9792fab96c4aa4a9157c344a8cf44443acc88a3eab8d849c4c49cbcbf07149a9427cd69797e1ad0eb5156954b8b522a22a695a8a5c64afa7f157ed2493cec559864791b4fd334f89567c451608aa4acf50a2c16b418f9250da59c7542ab23a8686f8a8a54966648a4def2b107998cf47e3633c9f99e8ba58cf0cf12e5d50b0c22d9e2745d4ba4caf978249fa83abc3b88d4960e46c970779fa0e7eabcba12e7741d1eab1163f526cf4a850b0caf5f8a147c41d42c327c449073aa4d4735)
(br 100
(k 8 12 0x3ec28e5b131365f8f795c546a8a32de5a0aa85146698ac1c488518a35f9a441e7e59a450a2cdaa33c4ac9b8dbfc3f947074a91b33c3f82ae7ea5a455f073ec9441c898a32d60f49948971fe35626b3908af47c6a9864683c8ead530eb3498a9150fe57947070a0abcfab392ab451a7e2bc34a12a315f171573f8385f9573ba544d9274ecee45cd48397f3f4b88d4bd3f2da97842a6c9534c859e4848fcd4af17e57d2c9290a8397f3f1371b59c04458cf4d867c6d6612f5a9c467a55464ccf724b3f09d22e6622e7e33def3b3b883a8c7f25c9592f4ae2af7084ab4fe47cfccf498bf26c4e8b12367e9728c505354b84ba6cad51c6c4ee921c4a3a08ab28d3b9abde3e12f56c54484d23e923254d55f0d)
(k 9 15 0x45656f70af3e889428af3dd4b0d0972bd4b010af1360ee6d55bdcfb25111a4a4a2770d223491f69dcfd2e4b53b49452a2a9fc855e5042ac9288a77491361b557257ba544650d4b511528892930d428592569f92b2fd3f8884dbdc4d9fc7fa8e927d92b0c9fa1221c634ac9f222358967dcfd2e52c5299c978b799c25464443494a4f9ac8893e4dd334ae322561a9b7b895c544ae2b091ee95a6a25ea325e8b166f7a4c649ba5e99c349582ba7c8d9ee9f9fe1a2fd1227cbf166449fd5b1117e5188728c8627d3f0bb2b4b88728c9fafd1222c872fca32b88ca929b22deea16189da8c46d0eb32228b0a38da22890a4a148ec451213388a768b236a32229d916f738c3493a7e4a5218d8bf524519173542c048d91b59907069a4a151145a5419d0e7b87ba1c8c9f621cbf95a5d8618cb3518671c44652b52612811868e9bc109a49749595a0e1c44d29e326945a859eb5083a328728d4224b1b11b92a332124aa320e95598898f783cb45993329d2e67c649a93328e928920e4ae12ad12e8aa0e16614f2b4bc64fb44d0720ef73788941c3a8ba974f88ea24b3232977f83dca3928a38cbfc8dbed0767a8586d5))))
(br 89
(br 123
(k 9 14 0x49519232972324d89b257194eafc3fa32cb04b946ad254fe43451916959a9351234ad5a98c5422e6b0d46b2421a4ae4a5b0da9723e9291f46e1aaf24a9591f86a451a1232b2932529632b911f9f88eb2e5647c5051b2b5c9234751f23e33c9b5095165cac4dc8464a1223acb47d1241d0950cd67a50ca5c8c8289f8aa132b0b92f9431f1863f8ad224b946c4e9247c9b17232e575117ea495e65a3f3586891a1a46d23069a3c4e433d13e9089f33cbf86cdc5fa3e106cf5799613d2bb2c9f236c31163d9968db3d433523e10e4fae4459493db3d4208d438f6cf65cae32b5089a4a8b3f842cf41c48589cc45cc951a424928a15ad442e60a84d0e5624a8292a58a6c22295495052d905494da8d14223ea182891a969fa563d9fea19292944d094452a7f14391a3e28652b5a490747c84cf447e0a84cc41079cc7d2241c83ad32950c966acd)
(br 87
(k 8 15 0x105404a7c351916a86c1c3253633446c556a4642556b398685197f0141464973159a85f9f49d9bc2260a5f9ec8299a810414f6b98acd5fa3541124896d925f9ec8c87b27dfacb067c05aa3543ec95922248166a6e431f0c913ecd1012bb55371705fcee6a20233e324ee1aa348480b364607f5fa467b08cc868ecb898bf09552490c059a9b1fa86a2627a56a32d59089aa7d9acb8fd5c4862628292a467f19f192330d2468ccd60e1923242fe02d52d9fc519724052566a362f4b1016a8a13d87b33c2fe0250b5450916cd24a48b24fe2e4b503dc7d73050f647c9315d9313116203233db351a17e9dc7c5c8f615d17137ecfc86a028c9016a84d63e9f26a9908fcd60a4aa35724051324a11aa386cd43792efd64892c5c9b24b35142235925c90126b1f44bf59b1b)
(k 9 13 0x909749503bc151a5b889aca93285fab92227f9134acbe15b11284fe09546cad9eb5135488692264233d6a126ff33c89a22912d51a0ff44c8434a22915b8529dc6924c1ec69426ca3556a35512a13f88511d5c9129312b5cc44252b5224fea17eb3414256ac4b595886a2a89b24444d649ae41268b89a3a88b3444d922468ec059a0d6b55cd451a11d5c99aff0c92e62b0704fc15731f9a83262a88a3a4451d5ccac668896493b09f49d2511277311271d5cc4c2e4cd4693b16cab6a93f1f7ea5c17e4366b5b2b632480b365a435354ea6e3e43467cd4a899a67a6e464648ec046791b0706acc5197fc842fd3b0d9d8cf26a4d6128ca1b4f17f1317e4b52548cfe678bf8683db3c9f2366b0709f212459fc2e53f35a487ec951996c5e96a30fe4848c8fd4ab3daa28450a2c5b99e33d428f96d7214246642d509f2de1a9aae48f90a33c9ac7cb6c951843a84a8a32b1098a02859f82167afd7f83e91b0d3f63ec91427f9350d6fd9f90d4144f91a58c649a91afd8fae52e26b093f50126b0d4644650d5c90d4659f3b0fd5ca324659f111211121ed733d7e90d08d9dae66a25d3d484a38cc7c2569eae5fa07b5cc7e6a565130cf51cd467c8632a15a84b9b4b524a98a8c4f99e415218fa6c8889122e7e12242c0434992952028990adc112b98f93119ea184816d731f2b72b7fcd44aa02255254052211f6a95d422ca8510b01648889ac95a6a46c7ccf5c885252a113d9489f3566b1f44bf59b1b)))
(br 134
(br 90
(k 9 14 0x12b84932bf30c95b2c15a4498d17518af3dd9632c659c4ada8a349c8a36493241453996f7132bf2c8af44882a5cf719ea312b7bb2ce33514618d9628caf1da2e3eca3256f729620e76af5fc6429cab8d853a45ee23c418f69157b14518f7658634fd17578cb2643fa36c94d8cb2bc8f8ab5797c33e3b3b9a8a32bc8d95f231ee14b9cc5d5f0715e7ba36cf15f3f6288da8c8399e44abd6e9509fd663627f597b8c56784acf64dbdd7e27e7b2ac1c5464bc245fbde922822e67299a744bcfca0867d666a8c935465731b2b2233595c89b5fbde3e0bfa8ccc4bcfc2458a2dc33eb2c534932545720979bd66331b02e6a21ee331b9ba66f7888950c648e261627b9fb14418c53dae55e9f19e628cf4483f9361fd3f5b9a444851564d2cf9d87f087b7a7d1711247d1c8ba0f330acc6d519ba7699bdc6196e0695ca7d8b3f23a26f1b27f2bacb3e2246c4d62e83d2c8992a90cfca0a3b3b19223519678c933d8b2f57867cbc83d2c8aa0e97838a1c9567ccc4ba2a67837d7d2f2a2cf28bdd968b)
(br 98
(k 8 12 0x133425572122fdee324cf8d98c449925fa124f23697c5c5c8b3e1c5f8ff4b25e8fd5cf245cabc8e1213650557332b25fcedee2772f0fe478f25754b4f47e367714b348a55c889d5e1247dee224b7a2e27299ae69f1147e369f2367ba2e8391b6793352c67cec9397a2c19e9f658770de9f3d93f11a4a8a5409131b48c8d9354e4225573f8fa47572d852ce44960e919494e54ab113f22cf6679494e54a7914b8ba241ee7e3b93f45d16c93f8773244aae48399e294ee19f2f459e4459354e62e895187d8a322c93a5a465f27249a2497a4a1f645cbe72a511a418de07780c6d2347cb622c77649ed22af)
(k 9 14 0x44536f72567d8f622a52cce32255369723225536af10a1ef2f5196f2fd3f28e22c32728483ba6d197b9231368cc54489233fc1d5ecb07dc1d968d94657adc27c498ef197b93f25e4a9ef331335bcec2332f19ef799b2d162669f20a9d2544f9164cd3a0ad659272f2669f8a8f70e24f9173352c648f8cf9f9ee25ecbb48f70ee26a9f49cfd2223eab32c4fa4eae2748b4f44adeea5454569969599a352e11b050ea46cd495022e5e933a8b74e92a52c8ad6d23105679ef1b24b134687b99e8d1264489346a7c8fa6a5ba56ae5b12e4948ac7d6e2541ee0a8d9a9158ca455e1269f13a7711b24d2a2562a3698c4e8ae9dc9f18cea1272f11f9a89399a5e9f8a94b2231b29652d3b3c93a7b91f8d9dc24e5e8b52c6446c88ccd3e24b4b14a4a93b335f88da255e4cc8ac6e3eb751ae453916255154b89da3e6345c8b519251dc8b5782556256a369711b274958f9573ba8c8ba5e5ee7648cee45abd3611e9fa3eab1565ca745f91b2ac4eafd2a459093dc9d3ba8c0ee7b4c9221ee913e89b0fe519dd3a46c44916a346abe6a32c65a551b11b67a7e8b1261948933d1645d0755c4249d5fcccee8fa8c9fa4252e4a224cf45abd6ec9)))
(br 139
(k 9 13 0xa4ad427d6a0fb58b245fb35260a4c256a5250158b35367f0cd96895b3622324b5335371b1925c87731498a0e4453eb926252a0e8e8b9292894fadd9a3246aa245393f12b66d253ea111a22b2720e89cfc8cccd3f115aa2c47c418d55fd253618b314644fc1ca4c7d564c51147c8489f2fe2b49ad85a9495696c830c52351e4553eab26213e91b165a46477135c18b9538b98aa2692fb9381fe9f31044d6d8a988c53264b2d446362028ca0f350bf80a3283cbc3b86b44a0e3fd153c907848589fcff0fec90e23fafd022e42e4da16d1309172794f92f3fd151730745d24668956485b9fa3fa557e044c4d077fa54232a541d622b6fb41c35c4d129f62cb696a304dc04a11368966855c1c20e72a4a9441a921562dd26268962826a8949bec9ca6aab5c8631fc9b24a26c4dc1c9aa2602c920e2ac9ba48a11964a52cfb24cab26e02cd1264d8893f556c5408c540492c6c4487f234b713ec551844b34b931526fb14a5f91344a0e24a9aae52224a7eae62aab0cd9192d4e60e2c6c5335129b4a8a4aaafb44c17262a4e5e226c54fd343f444a547da8c44c4d8a2265353980a4a6514d80a259aa5051ae5f7151aa28cd5a3897a97254d515122c54984b696c512d49696cd3fc1d16af)
(br 144
(k 9 14 0xaf1fe2649b808af069509cdfabf1152255e1494b92f57a6d7e2bd6eb10af4483fa24a4a6d622bd3208988a6c57a7e995f8634553f5b8bf07b1a6228ecf4224c69fc0449cf72b67ad46789b2ac51b3e362ae7e44452a5c7ea8d7e08eaca8352e7e7f0d2679314c834c4d1d46d12a35b82948d936cf4fe3e92c44206924c89344c4c137574087744c055ecd16a29c67a8c4b892b2d4e525565593865ad41ee2a49e0aad2c4fe40499a5e4063ea346d3622a4564e8d94b46e7e7f23e157b2bfe624962a67a8d6ec907b899320f2a1c54ff568a51192f9fe67a843fd4265ab5860898893f25e7b9bc52e32ff50b0c6188991361a24939ef19a6844d2497c662acb093a86564151223a99222a1222899e859264a5a86a4a260225c8914e44abc2693324e7bd0cc6a10e2284912649a50cc610257d23277eb2e32cf5a833e9265a2467a8450a7e44844a859f0112a52834a559e3fc7fa268095c44e7a809a512b7050a664a29a1aa599fa849928e9fa26260f65289b67a846791d5b89fa8efd3da2602af668ab2c2af06595eb58988aa0ab798a2444e9244d9655833cd2a0bfd6e950cb27f494960a25c7e96e15cd557cfe261fe57c4d258a8b727e97c549fa5f05196ff98ab4558a6bfccf5b93f33ccb5a832ad497a255f0164a2c3ed2e23e48d1593abd9644cff033e4eaf658a16197f010a1618a35fbf4679160cf50b0ccb4b8b15191f33d5f196a8bf524ad02fe3b3d4c829a564d97e69a4a844295e566922fc9b116a12bd33011468a99e3dd0a5789712f49d9e8b2bc5fbdd43195a85f95f3f07ea04b23f4b7348bf2bd32951254164e4d897524bf2bdfaa116e2bcbf7e93182a24589273f4b213d93abcbf2dcd22724d9faaf196ada36b744c059a9f)
(br 79
(k 9 14 0x196c32fc24f2565ac4469fa3de3e4cd96b913384986232fd5f93358882a4c5291d4452a5254d8a95782c9caba6655c88ccd4a1ef4d8ac648f8d65f88993f5fa945fc54af95f5c5119fc1526fd5ca5c4254221262bdd7e32c65a848394a8d9257ba6c14d659fd421fe4b27092c1d0514a9987b9fc449fa47093f9257bb156220a970b64152e5512e928932460a8d111398cb27f1145b1432c3da4d11458416226b13f82a4d2efd5cb342567a3de32454459ef1912a38c26923f5492b45260ac546417e7b2dae63e4cc2dc6c6692b270718d95a6297222b274ad64bf88839cfc5c84fe7b0518b11ac94d8cc6c93888a2a67d64fe33cbf4bc244267aa4a324f536f720a336224549ec145264e3147f9fc46b2525aa8b50ad44a8cb285862329728d7e1374d92ea1067bf63e0fea10ff2583abd9a10950aac4b51f23ebf44a8c1ed0734a3216e1247d0141c7bc650224a8fc14a6c1c83c247bc652241d0542512af628c512748e130114645a362fdef190c53a8c566c7c6287da0e80a04994aabc4fe3e8a91f4569246d074142fe3b014c856692cf41c93c061233d01084b3e36872fc1ec9b5fbde32a15a83dd5d1f2362b28fc6d42b523ecd19a13f32a1c33e364c4cf95a0ecd5087ec1483b3466ccd968b266117332364c8862fd011cb3d42236a13363e124451fa4eafc4ce565d12b8fb352627b6b554fd212809fb3365a5c8488cd5c8aa0f3308adccb64ba0e7dc9d2656c8ac6e3ea31013ee3a534cf8ca2a4064e3ec18d4701918fb8d81226367c9c49cfe0e22afd1969d0cb8293f455fa5b8fabd7335)
(k 8 12 0x26c7f3f42ac9b7bafc3f9365fac41ab31495564d849cf6ad0cb92ac4fec912632dfab917e4cd6224e49cf66aaac5264eb110993ab59207b2c4aa67c9c1accfab91132e668d156fd5ca5c7b88ea12f73d88ea52f7528cb2fc7e91a975c84d483c9d927126cab89799a3484a221eeae11e8d99b1445a36524889cd399fbf556cd0a18da4e33d4e5f84285c8d3151331d5092788b3d1647d112128abdd1b4d866d2493a36315ee41d9b1f062cfd0e46c5891227a8d5ccfcb71155884ccc8388b67c9c33e3a8485899f498abdd96b5)))))))))
(br 125
(br 99
(br 101
(k 7 12 0xb1162a7a8c1e4a315b4f4c845572808798ca3c1fc999bcf35f588b157c8c919ee8382649166c64c5a79230d727246b512acd24e91b155eab2a610d4568ea39383cab44a9463caa6b911954e5a3cac66628c15d46b931418b2d319271ab193cac6469f0ad2ac988577ca0e2c62aa39d92d0d59cc6646ff)
(br 136
(k 9 13 0xbf172cd234f90c56697e21e5fbe546a5096a957e66b5423d0651ac457a7e7b9ec0f76aaa4b1418525ef0f518458635dd0c58a0ca78bb87a8e2e53c5dcfc6688c95333588254aab15d9197ba3e468712d10741c5ec61ee531ed07a9845a3c2654d83d4e6623262a2eb14848ca0e08f54d2536f79192d12514a7cc654f96d1c969497bc8c2b4892e4c53194f91ccd469f07baa47b8f786ad45295d5356a6a89992b34e22147bad452a3ad54487ea246aaa47ec846a925669c52a0e229e3292c3c958f7918928fe669f1434cce2bf5689fc649994ef92467c90e8d0f6952327c9293e6da2fcf752895a9eb6ce4f966a0483a7e1c483db4aa1468752aa41ed43418af22ca352a258aab0895492113f8c912f75a88d2a429e7e47c644fd0f8ca256241ca8cdc5d94f0f125a189f9bbdc495ee4deb33f56847923518891fdef4d1251ef15568f75aa1d72c3)
(k 9 15 0x2467f98a48cff528ff92a8c54e1e61bf49f8c39389fac6467fb541ee7128c998f787d4c7bc8d562c53f27ef7618668e2a52a4b17fc1c8ca1e7f8f73fe462c62e09551952c918614b1951ac64a45419b1993a1eab1a2c3152519562253e52c5dfa08b44cd453656918f948c28cf228d174d9394729e7e3348799c645f9121467baa5a22c4fb156a851a94689525aa7c7bb0c5a99aab0d12562a1f49592b260e851ee21f634cc839aaf70f73890d4644dc945f9ef3342aac232d55a97217eab2d45fab50a8b31841d323dc43c65aab520e22e92a328aa1daaa91aa25e0eb11aa3de0e3f4d51ff0742aad0610e2e4ae6921e5f8577fa2c18dfe314d54950e1aabf0855faac92a424e632ff3582b5625c921628f96ac3c6a98abf0d58c92162bfcae7920e4354922a8787bdd473b13b3fe324c4f948e2e146a93e4b902c5f2a31f299a388f28e7628dff1916247829632b151c5e4a0c314661a95722ac9f62c642ad1227d8a5c94b177e8928a317f4309aa968c546697e254c558891a629513e2957ed12461fe6952b1547170ab2ed32177434cc7fa8cc3528871468927ebb1ad5209a894947fa0d63196a8a316738ccc3586327ec7170bf52952232a524a8caad9a465621c525628519c572ff015d3eb9315462e4c55886f176ff669ef2304fbdda23dd722ac5cd3562c383cb48384f9cc4fa0c838c59683e58a6b9ca8e2e50ca18d6fd0e67bc1c4e46b9382c489629ae2e0f28aa5462a24f70529e4b12258a6b9da8d56334f72b42ac7b4e52d7bc1c9398a5389ca87197ba8e46af)))
(br 104
(br 87
(k 9 14 0x1ec5dc8d1309b48a4c5583db249f45ca18e6cf4287bb3c4fa2e1ef3524295679cd1313648c8d331b0f645d2344d3e2328a94390ced17232226c5488c590cbd26ad2461ecab33d062e464aa4c549894a5ecf87894b3c4b527173fc1c4ed2f4993e1394d53f173f93611664cbc22e5e294893e62e93085979211133510b3905f4891234cb62e9f12a44aad8aa30fe12f4761e90a2d9e5d8a541d532ec50922122c5214f24b51d4550f23a9ca5f214ab3c12b4b273218ba5e4864e6b41887a2c6b1163da3649c8ba69fcbb8991722a1231997a0e33c890ad62a45158bd2c3e50715b15a59212450b27498242cd44b14a59174bdf28aa0e95097c6ec229a6505145d124c9ae96a529a9786b9da2e8551adc28cf620c359ed920a335cbc214c541d1551c5d3e11b4ed175192721e93d6e268925a9786b51c1c9b9139dc556e23687a2e1be26891464aa2715051cd64e224910e7359f9ac8baed5623a4ba0e4845bd7e2a1d53e535158bc9c276c58c92f89a2a454898bcfd260f6499194744ec3d072f13a58d1b428852249162c848e8486a71721f2f4750649a559efd)
(br 150
(k 9 14 0x10709f24d9efd0a0cbd264fa8c4993e46c8da6c9367b542a5fa46c976a89f51aac127334b8cf2ae3627c48a669383825d3e65156957e895294ab22e45d352548ca965e9322ea69264e8ca4a88bc654a9f51ae44cd2e1fc25d2655cce0e1fc8cccc49d2646666976a89324eab13e5599ea913e67926977e91944d0713555d1ca08994f8f72f0d6455264bc55b564f1751afc2ae36355ee0917bc1c5fb544d572fd4b83dd230720e46d9efd12e8d91b678917b9133fb555229f1b41c3e53f271274f9ef2322a91a0e27e37471591a49398a8ca9452ae69a314a559e532f51b0c4cc24cc38aaa4fe46d3310a6a94a839478a9194544292b1b67aa51610a9dc9c9dc1c27c83afe96524f94551b42d1c10a6b24d7e2966b296934f94b215153fc5c8dac2465070d717a584f4d85260e529f31944c35c5c8bc6d0b2f51adc1263f92335156718389745ca3a2eab29e4d4c597b0d4645c97a0ec320eab0ca4ab3dfa142c522a45e0e0ff177c9393f59e955b845d269a99428cfd25e33e96b73290795a55321a43c8a334a54519fa30c872d9269d22e9186d3f47f83a2a0d3492559ea920e9199e51926990cf1de368a94b4bc5ba544ab3e2e89a45aabb)
(br 157
(k 8 11 0x67a6c5b86ac55074fd522e411599c1d26bf4e9fc3557ef70e2429fa2adaa56841d2f99a4d72071838f71ef336aa4d7e970d524d5641cd52b49f99e41e1eab6287ea4d724cd0f22a3f8ab33e1e21ccf2ae66275270707f4cd0f50b557e24c8391525ecf22b0754ccd0f5ba2c1dd6e20ebf498c52dd3621ec50be87adc455315b917498f6bf4288bae445d26bf4e93341ca5cbc5f95641c855bc9c2e4af0f45821e1ac51aabf2e5eea3)
(k 9 15 0x27290cbc0a58ea8e5f4b19e5b84eb3d158391919e4bc745292f139785495b1d1072dd17157fccc8aa261731997bdc6a8fd97a4215a7f2a4fd8acfc4f96e2dc7ea9b150b73f62a83d06be12e21a854d5466597c9c30cc54b96e4bd3d117355f92f4fc5191b4fd773511a7e96f3123628e1f3d10f6a9177e84c96ebb8ddb4be14729484838937e92f45d46bf11b51adc236ab5196e7e83f4bf214caed2a11b3ddab3110a46d8a28dab3d1fa8dcfc87a369f9772f8990f0b789cc52126687899979fb1d0bf2ded21a5527cc549990f3dc51b14b718abb4194d1162fd465dd0c87a665dcbe2719b2a84267155c87b2144b9173fa4d7e0cf42c3d864541c5525089315661c3d3b355d89330c9fa4e8788b6692eab22ab913641d154f93318aa1558c522ab94989ac1c42c5586465211871567aa4508a125e9d6191749845aa44bd1749a759ebb7e8938939994a14a49d333ea862a24c33d1345cfe7ea853abf049bf64e9992eab0458794bc658a0ff2722af761aa444cfd0f2934e84cd9e9fc651554aedaa2871541d3307f419870f10a3fb348c8a0a964e242a533c94c1ca3c55528b08ba2a9b4a9524a5214c44ac5542bb5b93525e13b2f48daa52d4a52c4ecce6b190c57e9276a894cce5f131295b98630c7b97c3c7e939b694a4e58a52daa24c5594249a766b1707d2ed5618d865b92724f1749c5424e90a1e3dcbd7e11593a1e7909f8abdd8649d0f454a391397a1e8b5b87916f158ba154749))))
(br 124
(br 87
(k 8 12 0x9318b1111364864cbd1749ab4cb126b722e45e4e41c9f94f17a993f9194b24b3f15a45e4b27899fc49d565b8b967883b24cb2ee4632492a3258ae5262333f11792d2c929932789a442de2232cc992897adc66b2e3216f135692f45d1325e8b857e4f4d89adccb117b187b9fc458b2122e2431155907678cf062aeccfa9add0622c1dd763dcbe264bc4298a4a89556d4c9d99e3165f3f16e466222fc9556c5c888b9838955b862cbcb756a2d270f049cee1e17262a4c1ad8aab1722ad8a9f14d4a4d6b7938c518a9306b4aadc9f9784ed5ac912acd2e45c92ab727613c3cdb4a79cb162ea3)
(br 93
(k 9 14 0x22e9511744d2ad510f5b946c52c44a8a5255aa25e9fc4cb728d8a16e955885292b075c89295b3326707272a19533fe670f2a667892a3d077fcfeca9302fe7e8f28e4a2969fa1f3527ea5c960e14a792756215661a8c52ab443d33484f2b762a84928a54954245c8badc8ea652a1321dd4a7120e9566919048cbe3299119979198ba8c31a2e2ca9926a718ca4b075c8bf246244a34c62e950e24be6626547196acb46785ca1c5cb3d52294c3628999dc6295a8b5b8cf1434bd8b2119e15246b16a217250b3c50cbd1733038a1c936295a132479b449ccd72315433fb083fab49510e11f3343c7f4aa3427ab74ab341e49156b545c95a2ac9999d42c52c843d6ea4a54b1813e5e8733e66d512f90a6687b15364fcad15b1507956a945b87f26443a3cb72aa55631113353d075b84c9634f9184aac43152e264b112ab7279e42b4995b8a12b5268b12a6a972255632d9785193c22e336f09314256a2e9713146354c7237f84aae59ecb)
(br 81
(k 9 15 0x2fc9f277070c52e4cb8c93b83921196275ab314a626ff2aa4ee0e314b72fc2b8c532c196aa52ae5268b16e4f087264935ca920eab92b5969f8c893192629e49d86cbc5b9626290a5084953eb913ebf2de5a0fe879d87f25a9f17262bfc22a92d0ce22e4cd5b93b4b4fe4a56d1a47962afd271704f4796e4b45888c9e55acb17262c453e23c9f8386297c27562495355c9116293c0c6b9314be930225171123b2d27adc445164e8b996a7e5e33422495a4b248ea2a2b64a4960eb9226c57fccc5098624c4b4a127ade5e0eec309996942b725e495158ba4d7e274931124a917265732d4f86293b0d18a27ca124d7257d87079a94918a9328450a745c89f30e4b2d588633144ea5ab718a4b56e4f0b730d3a7f0ab649868f1865259262a7d0b2712f88855b14b73b93b1724e58b498b8630952856e61b5486a92c912f31897bfc5590f3b3b92f23290ced398bb14f22770d1724ceca9dc64979864e62e334ef494e8c925e9db1424e5e9aae464a04648a5629115cab5170f)
(k 9 14 0x2acb9242c31563547149afc559076192f49aa44f96e15b171498badd2616e569aa9d6185cc1c67a4c5898a9b111969114b4ff548336deff49adc5bb2e667f0fe2b59244c49a64ad0fe49c1cb0c45722227f22321628a720e31622ab668d5126ad156c51564bd26b90569aa9d49afc1fe264659a9685fcbd26b79385bb245bae427cd541c4f9565659f11629072b5722325ccb4464e24f51244c8725573115baa4445075589ec7465c4c33e9265c64478fe2929567c456ecd99a2c15a6aa4d7e41c549428cb5586465070919fea229633115c8d541c4bc4999f7b369233fa431162849cbc3f92707186d59386a89f33c6799d2f888335567183b145691931622444ab24e0eb90c52ac8b2269f5c92f0932a8f29f56b2e669719a588c3428952c4b930c42b356e2fc6296256a6c18acf6a84bb150aab9d8b7186948cf8cc1c0fe8b5f98a0bf9ac653d61b55422e462a5e2fd2e324b94eab419d9a5944ad253a2b4c521516b70f2338e62e52e1515354993c35192e53a1536d095868559aae517070a99e89aaa58a2fc5393f6196ea916e08b9ddb57e9d33632d5498c32c44a8b18cae41273b43a5e67b1497a7a4f58630d7210b3d628c558aa4266b19e499d256e2dcb18c97210a5b9542ad026762b36230f))))
(br 84
(br 103
(k 9 16 0x11ebb0fa2fcf75c8b6afd8a4fd1b2dd6a1124746950ad43887ea229f42b143f65a494fd9d89f1a45b9d622b9998c911d99a1ebf18b210712e60e1c4b988a4af7558852bcc54d8a10714588d47ae5765303ba55218d92e46d07445ee12f7bb15362dcfd31483a847e88abf51b5a8694bd8a850e24a92f628f72fd2f20e1d57e595c92f2431da1c4516172fd2dd766320e2676d7e845d2f87bf5074281a50ac5968991359ea4297bf55e2fc4f50d42ad42ace22429fa7d0ac5889cc41d258693f43e02495074a888bdc87a66b71338aa5a52e4a9ac1c8a93a5292afd5c81c66687c1c8b88bdb67efd62a4c8d9358792f43c88c6c14f11629115c84858b1138cfdfa284486224461e05f29e7b11091566432d8db150ac325e30dee4fc53cbc49d2e3229d4b16e46d0f61cf5121ee43ad48aa3210eb5246364fd4b4943c93f43cf61e43c87cfdeec350896a2245d11a4aed2a1612868b8888b29e333f045a1e3212b2b88ccc9d9562329ecfd35499294d49fc45870f0915665a27b3f0c3accae231b24a88bdd8ad5)
(br 131
(k 9 14 0x115236126b98ccd42ad254a6a624e5e49c55c36464552949452d27358babc2670d5b8f710e21e1b332667b98d36246f708b3de6a86ccd5610d57b24b94185b87f3dd0f0d51894a3249d4b4fe4a28c7186b141eea386b2492a6ab949cec8c8c3929254a87fa4a4aaec50b0daa21c7109f21cab24cc392cfc51d234ee4b2b0b12969f51c5d8a5649dd844f959558ff499872b0bf126a309399a1ec3351761a54649c5d732d09f30e7e14628d729f2dc4a67ec3b18499870f45c13f5199c3422d3e27cd5558b9499873f3882ec9330cb9a8c3d170f75054f18a5cd46670d133559335f862a4b6112a92ac5760fe99927615c896ae52561cfd0f111332bd5610b0f10ea361811588a4aa3439f443d0e5ba55761469f2ac1a516b70bb9f8b69c5eec35a824d0e939eec30f252d334fd0e92845d06872ac3b8d26324d2abb6a8a321e578fe7d0f7558733dd2651a543f9ee5796e1fcf7389470d648bb28c7b87f459469f11651adc28666225ee50576ab1ee21d76c314628c5d946a5388f70c3929753a25cc343a4d7349)
(br 82
(k 8 11 0x23c1dd0e4b62e61a8c619460ee955dadc2572f27e44bf6921772b1ee44a570d88ad426d7627ebb8c91225a1fe95c5e92bb4ab5422d6e518b72c2a33f65a28c8aa56fd498c324c8da5621cf72fe7f6188ae4968c38d849a5c619fe7e177172acb2a4ca7a7ec3338ff0ff8d9dc97a4ca193b87a5e30cb698c9fa7c448da4a266f746e230d25e4b5624b53f175193b13695c94526571923643e56584b19fc440897bd84b144d199f87f1fe3faeca38bcb5aac5)
(k 9 16 0x22e7e8f731622315aa9f2366a862972fd4443250b1b11b62b54e6444d57baac13efd21e8cb558a93126444934c838c9444d26c5127196aaec8d892ae410f118db15fa22644cf788b15aac3127222f746d862145598627d467d12628d3e4451b61a458a5051b15f1d4b48dcd45598649c45721462aca362c5daa27c2455e931aaab156bf156444fd49ae4568858882aa9ea1cf788a45aac39fa244f8a324c7ea22ab5c83de5e88ad45abf58630c8727c9313f49ab51b10f4fd2f4989f4bc2c6764ed4913f4f97c85471113f979564fd3e25233cfd86fd6292d2530f4642ae7f1121e4a50f4451d5089fc458a46c21d2653cfe32c36aa5c7ba7e10b274b4f715ead2665e4cc559861b5773f928ab156c324a45d7222ea362cb45d92155abe36585192ac21cfa5a92ab114628d56b908d9ee8751956156f746c8d9eea34fb1421c97c86364bdee16a871ee538fe55a167ec3888952b43dd36558ab27d46c523625ca71fe7e157117bb0c9f87f956953165a0e247aae22bb6ac8c9da2e1271d234c356843a2ebb28cb70c34d97e56b244ed174985fc5d6e17f175189356ae64a30c4d5568bae48c9352ad175ccb44f96e8babe3613e61a8456b242bc930932bd57499a849d262e112939dae5fa30c61d5434d245b86197e7d92ac42fe6691926558ad6184f986bf9595913ea32fe2eb98889b0935d913190a33dca5cac14e87ac867899ef3f61a84186f788ab5ab15))))
(br 134
(br 90
(k 8 13 0xf73dcbc6194628cf71864f388f70714d939318b88b97adc0bf34adc67c1d161ec6797f077ba143f92f41d2e7b86788997f0fa6adc5f99e4cccf5bcbc5f907074582dd92773dc838872dc7b97a2d473b03a932770c93a9328b9795917275264838a548d47174f93b45c8bc6c8bc1d56276224a51ee5ea325f135b84aa64b767abc4ad2f4595e2ecbf17e9b13e6789f33d7e8b998349325cd442bc8b428af2268b3db144590a22d0e5f8af2ed63199f8992e43493244adc564d22451344972c517219f2facc663623b5125e30cbf44972c527e99c65ef1116249d8630d2341ebe18c939dc8b3dd1e07793aacb75783dc9cb72bc61bdc478be7b98c5b8b732897488f73d9dc5649e3d9075ba2e5e2ec2668e9ba5e4bd0e1cc634ac6c4392b3318699bdd9ecb)
(br 98
(k 8 12 0x9dab42673b49c1c8d8892a82c4f64952861cfc61c6c61bdd221ed73110f227d225cb2c2dd262acad2de2265aec5fa0e2791b48c7bcbcc641d2f8b8b11a4890a59d889112b12943db265ef710a22e919fc8d9ef2f14d41e770f589e4ee53d2f45c4ba0ecb1334be22f74f842cbc8b9268911224cf25cc1c97abaa545a8c4988122422642225468512621546914f8914849394aa9adc41a261ed46244a314a44d128b49cbd233a852a42519ec8987751adc41d0241d274fc52a0f0f112529d516939d8892950f0779da46a35588941c49ab4a6a264e51352a0eb70ab27c5f8387944d124bd3952a8e2e126b712acb08990a159eaf)
(k 9 17 0xe623c7b444b741cfe93222267070852967e4ecbd269707f25526af10a3dcad92f7b9dd464eb0c5196e4fd0745c8ccbcb74985ba944c96e95888b757aec7b95e1763fccc8cc6c18c9f5187b57c9e460a3a3a4e49e329f8a84f9fc3f93ea30f797aec519233fabe0ecb0fe7b9076591132d2e4cc528eb4b22e9d3dd1102768f151d63222a7983b2d461965b9d44d6a691889899fc2dd269122e91a5e9aa8d5e4ec33d26464b72327b33d5f2f46ccb44421f1328d5a49cb75f8cb2bc2aa4ca383c94518b72770749851ced5e1469f4eccf65c54658cb4388f126995f8ab24c9d23618e5e839d547351462b5070fea349a22a54588da8c2ad5e27d96498c7270ad28e4a8392333d075786d88824ccf4ec1d967f0ab889960db0724ccb5d856a0f0f57a3420e7f43d2644c44a4d5e15e49c1d46b74aae419e89a2d6e2b489adcee23c3fa642767b93ab4297274ccfe1eccf45add263dc4fc9c499278999eb720e67a367b89348cc3939fd9616e951355c97e5b89b13b351164eadcef3b12729b0f11a2634b5bcbd1611a5bd2c23e6b0f29a83c9d3a4cc83ced2f7ba4c8389f22ab19389f57d2f13f079ab2d460fe28d1a5b97c979159383fa644fa8e6a1d5155ba249da460ab2f48e4e4bc8dd4d23246a39a8459d56e7b1354c88d6588b5bb3d5ec9)))
(br 139
(br 69
(k 9 15 0x8721ea595eb715c2b55e2bd1155aec87a425f87ec6d3f66b3c9f86ac457619e2fdaaa12369fac7115a848cb5114fc50a2233d0ab52eea6631722ad9a12a539128514ea114f115a86b29d5e41cad06d5095e9925a88b5576334c92e42550ab51732d16b1116a2544aae532af679cc5c8cf1122459eb70951126b5bae447848b3d6ec9578af4444ac1c52b1496a22d55d857b3c8895e6b0ab27c22692cf7ea2233c895bc8467834add1258e0e955aa0c5f8d55a85b96a6ac9c5393e233115acfcda2dc4727c15e658c9420cb115cad54a0b72acb529dab491ab2d14e5593f3f18a7e87f5babd131316e8388399f2545535488b717e4aab61e33d2517f3517f1522a67912951124c95aa57e8b70894c95a5babd922dc7e87948c1cbb62833a22a1a5e9917e18b395285797253cfd9e2fcaf44bf452d12b766a4c8393141c5089f5c95cda0ba52cd2b727d12334bf314b94444c56a225aaa11115256a628bf234d685318b93249f43c44abd560b93154a5714a649565bc748398a64a342b62a314b55290f44b567618a891925c98a15ac93150b270b74485ba259212a9aa244fc543fa957256c5c91234a950762d2d26a3)
(k 9 15 0x5595ac9126bf24a8890a6a8935f833e1e7355b3446c8555ad444962247010ab4ea2498ab444d259235449a757ea30fd6794a164a15a98a20e1f62a52a8d6219e9d4fdaa314629648da6c29542568a58cac622bb1265d96a1130164852c947e9470166841ad449b359e20c83a4d8aaf0bf558c92e4cd499110b53182f8dacd33ce6ab8d89b066c45562ad9e731565b8b567a0c445393c85f9ce7e1731516ecf4ea4e1e264ab15610a4cb34b9679cc6296e58c8509ca4ac527292ae6964e5251fa5aa36c6b767a0c5289b678fd8385b98b2116ca9a922e4cdaabf512935785c8e691d0d3f1333516e48532589514c5aa5c8b7122d562852b1467ae5fb2d18a4e4c515b252c9552c68dd0d3616ea516e6d58c444699a5a9621fc88a2ab58390719acf2942965683ae5fa41c9b22a4b60eb15b92d163693f5ab495d89b14ac50c93898a9309925a57a259a26d072258a24d928d07fd3e364c5122e4c98a8af2e54b1d14a10727aec4d912a75b8b929d272f1362958a2ecbf324c6314c92fd56295315bb5546951261fac92e4b5398738d8bf2d4b1112c92e45f895649625c9e51117e5881fd4a8a852ac53531a46690a5a5a4d720fa6d294910d249ae4b8a9a1fe32a4e96254b91735b8da258b2d5184d602890a32f88aa0c9308a52d2a8aa6aa344ae402dac54ab7418a541d2641ca4a72a524252e5a2e4959ca6a60e928951b141fa8324d8a4849b4cb3d5e9f))
(br 79
(k 9 14 0x324b92fcc31073f4c316d732d19e931fa285865891b4649b92a489fa30e3699c458a22b07126fd236998c34cc97a4dfb115ca5c8a8d58c8285ab190a16ac569222d3315962a325cc6e22b517e2ad9246507324cb588c316c67a4c20f331871b3fb2d72232bf2368cb1423a896a98ab10a124e0e4551b7e9331871b65ae52e4544a973072321338ccbd07458d541dee33c9b10e67b0e36a15a84593b191194569211541d729d6588cb14979fa83ae65b3309d4b60e4c47eae62b270c58383ea5ac58cbdc2aa4e9945b5c8c93142258ab125e5851941e8e2c283d1cfeb965c6d462375323608951b1465946b93a8b9192a34ccbc9fc8c7e8f78393f1925c9ce36cf57cd44b849d1944a8c44a2a91abd963f4b72bc20319979fa30e36a11423f533115a8a316a5b89551d2433cfe15b273f546cb2025691310b014499eaf6487e867d6636a14449788927f2f7e8448912ccfc44d233da5ef7888b10c344c44a18d8ab65a5c1ce5e9193f89891c644991b44626893a893a7f1348d562471b32d9eaf0a512e918971969a918c889a459220ccb24697c447fa9f1b24646dff1344a8d8b21)
(br 144
(br 69
(k 9 13 0x2640a1c65969997a1c2ed96ff2ac3d8a54c8af4bcff2264be9288afd12b71322dcfd4c45b9fb494484c8e2444cb31d0d4216e7e92f65d4c2c9124c997438089d901b2cbc4eca1abe5efd27657adc4c44cd224cd665ecb8cb3c444fd6796e2fcaf1fea52dc16aa1889fa5bb3cd219eb52dccb14a5599ea18c8ff0fd57a4c236af7eb3c18c8dc4cfd4a828bf47fc4c6598d6a33ca4bfc379a485202af52add1244c7f8b55095357d3f33cff4acf4388af509115fc941765bd4dfe32d2597c6532cd07b28e5e146bf15a518f6af0f62852e1e54a2bd132f4988911341052ab61e089569142255a579fd4c29e7e7b9ed5609348cbc9c8af3ca94126af19689d352244d9a06b4192d89abd4a895b87922443d6e65d4c2c644c466e287119f9ec5a87b204932455e528b732d1112ba9c6eb32f67b143155e1fa62a247b5690e27efd1ee851fa49d0f51a4c4498aaf558af29a98a2b270ad8a8a6d250144c3d6e18b0f16a5794d5b94e28c9329cf701978569122248aa569265addfe3f4cb065a656b011961270f46d6e9511b57b159ec9)
(k 8 12 0x1434bc0ff234caec579235db2c5dadc225962632f48cff4c8cb5583fd2f5d92f3fe3731293155b842c442ecaba1a64a18c6cb17631adc5d873578cb8dbf59eb514a4096e33d5e15efd196ab19eb72c8a51facf19eb7348a332c67bf4899fa46cc6b7448fd0bb4fd9f11067a6ea71b15e95857b3d364fd7f25237314cb342d53224d5a24c49c3d1b5b9271fc8dadd9648cff1fe9b1ee22aabafa467f98c43e7292a5e8dadd46c924a2ee863984ee8689418af4994114b2f518cb4944ed12fd89923192ff1462bd4ab721e07b20a167e919417faac5087357996cf8d87b214b11569192e2bd9e5912d08328d6f3d48a2622c5))
(k 7 11 0x13f0b567883a22c517ecd246b54d8b53dc8d90a88a5c3250a8b55858c1c7e932a11fa33cff83cb44be4667c45766317e48cff4d841d42990b136a1d76454669923350b071fa83cb46a866c3dfa19b4917687d660ea117e214b19f858a2a83d7e1f11559cc87962648839fcfd5c87ec3c33e1f116685299f0f14987c1c5899f1511541e1e9f8d567c457693)))))))))
(br 137
(br 93
(br 104
(k 9 15 0x87a34c521e7121ea3149879258c90f46942ad0a93e54257a5a23a57c5457ae4bafd1255495a05f83aa418a872349797a8e5a29a9fb14a31521ec8b62ab4378308daab416ca414a93e4bafd50b0c25c8a98abf9788d1fcc522ea324a628abc95154b4ba4b445ccc494c548cfeca7b9c60e4bc1fe0e4cd3f41dfe97d943f93f46915549073e58a5d25f0d0a99d9577fbdd5a09d37cbc274deff2bc9d845ced337f88b97d947fa5e3fd2f45859ae4a9968bf17e37cbc4c5f254972ff4e95e5d7ea4c21e5e8b843aa492ace761fe7f12536a341bcbab2bf5421657e8a91fcfd0be5f973573ac945f8fe5487fd2dfa951254c52f4b5fb054983a8ab2522e7f0b39292aa9105494defd57a645493211c3dc3c9fa0c2a67f2d4a841e4aa90439fa5e293073e61e953b852e2e12b4b45bfc4a9224c89554848d2c48aad5b3f4986d41d153e44b4fe4cd1b7f883978831fc3e6ca919fd347fa1e0d24c9b47b9fc85420eaa9284990791bc7b5687b62a448a9f290a555eb7046acd32106b722a234838388d59a1d522445ba542631940a745590f4fd0e2ae3aa917e10ea99f8a9242aba5e9d37d24ee1522743faa4ef0706f54bde5a276bf0b77c8a916e54cec5bbe6cb3f13f368832f8c55f95737cbc1bd5a4fd5211cfd2a48d4e9574fd66ff11a3fd52f74984cc8c7b0fd4e883aa52a1f5323f522ab276314fd97a4c5485f1ecf9488f94aadd5ed5)
(br 84
(k 9 15 0x1d48395483a2a255070df1528ab43e51543845526ad21e7fc1ceac322a3e622072889f26d9284abe5467e93d4b43395e1dcdb254560eab0fd0ee8724ce22ac4bcee8724d46a52024544ac578b73f55a2e2428ba1a870eeab519112bd33253e8256691de4a41e22871119fa563baac92a0f17092a22875f843c952d83a64838833badd2ab108321ce24ec83a1d46147232950710257a22f9558978ff1110745a8586222f922ea307fc64abcadf2fd0ea3887137ab48b9174ad3f2ec1d26c50de438955b8871fa83aac435019f93f83adc438a6ac4fd558fd27f0761890cfd6f493b8a31d4106691d67eb75093b27f2314b2f2c494848c5f56cfd0ec30b147aac46483a54a12b67eb788ad4445f29589fc460e20cab43c7c9bcee1fe8321c8f11f2d13f47c441564f45887a950e55d3f479dc9f965879fe938c8f92cc43888a3d5649cac5290f9193d7c9dc5b88343926558ab2569fa1cb39e8930f741a1caba4c1d2a3e44590e4451e23d272b08f22caf24df221c8352a47191864392624c3cabd57076290916f3b0b691c4410cb3919212346f5babc7c96646897be4b337a4d5ad5)
(br 89
(k 8 13 0x2749522ea517e37a6443d4a5a9aa8717e87a4c3d9115a95a10e247513dc1d72255aa196870a15187fa559610f2345d5b515885cc1c5c962cb2b487a2f43499fc1de1e5786ac3cde4b4f74fd0f15a2c46faf8b19f8ad3561f3b438af1aa56a0f3f1ab0f49883abc83cfe2e2b4a3354cb25a0ff499fc1c4c8998d8b12660e2e45264ab165d45fe8d222659254c8ff43d4a32c5089124ce2a566843c441ed4288996995a89dab47fb2c51a221555aa519656c549fa1e122ad28d170ae9908d65a1dfe2b57f25588ad29424c7738a742be768ba344e843cab3b49ac42390f7ca5a1ed5e2aeff6590f27eabbfd26996ac645782e5266acae1e1972b16a07f1bd26f95c8f9464996acedfe27696d2e2efd)
(br 124
(k 9 16 0x2849912549a742450e4c90f4990f45ab499a1e21cdaa512a4454a12a99087b28951de46a5a19fc12355956ea4454a32e2a4f4ad1111dccb438f72bd56264cb37d7e4a8d12210f499c4915693a4693343ca35288f32c3fcafa59254bccb37a4483c3d1649432e4a990a39293288a94db1908d26443a95162ae2fe97250774e95f458509268b7fcceca10e952e996fd032d0e2962ead3f91a2fccb2e43f83fc951a5ba84da2dc50a22119439555aa50908ad43a942b48f2aa76324fcab21d1a5bc94ee32c84d0c2be4a32e2a8d09332c879dd0e4362eb74aac4659325883dcee71528659fb555c8ab17e931267f22252d968d3f448531b289965add2acd06d1dd4a24cab9dd3a10e499c449a742ca714995e65a6632424559267127a8d0cb3cadcfd4a89911684a04659e4a999643c65c84ee55d214ce22711021fecb438ff43ce28d2ca5799632cf240c6488921579960f237abc7729637b2d22b756b5449996578929aa931aa8b528cb568af21a931265bb2d2a2ac45a9455847c44fd32e561968783a5572106ab24a79117499864850f3f5568b0c32ad1629b0744455ade7e30c92a22ab7b9b54211749abc7ea22ab0ea8b8fd619073f556a10cb24e62ad1073f5422527b5784388a9502c5)
(k 9 15 0x4c962ff1415c91132d628724c91925879231270f9789293265ae4b508792932b17f8cb41c5a8cb2d5721332520e84c44cb58a1c47a0eab0da52a4ebe8d0f65591141ccb49843926a50fa84aadaac50a1498932c8b54c87b21c2e996932ad72fd04e932d50de87ab4e22d4ad1fecb21e24c5693a4cb2dfed58c8ab15e990cb8c8a14cbfdfa2644e94ad52d487ab56e24ccb07b32c57ade32911861ee9f9ed56a11aa5b996796283b90f5697e7108ab2c997fbf41eccb35656444fd3557ec51654767e25265196ad7f8a4cf41e5aa5a96277292ad87add2b211aa2ac82ae446b1448932d5292b52524fd259da22162b5a485bb34c5292d52c65a9509d2bdaa465622aaa6c643b9574913faac456a81838ad354fd16e569aa889fb5d5245b95a6ac84525115c942b516e7ea0e888992e65a2bc6a95b3f91a543f5322d63241d3f142b5a48b188a054a20f510d598a4ab724ac53f46694a629aa2656a354b540c64494d53f45bcbf92c1e9641cd53f66641cb73567f4926641d199fc442360e7e8b7588a4a55aa2845fa558b2d36c5c32d3212a7b294930a588b0d7227691a54499dc88c5d622648895a2652a444ad32ceeb115e8d9236584b8da58cfe22b946865a64328da14a79424eeb15b8b74952f24d1132c65a7a5fa542b4cb3ca058b0d)))))
(br 101
(k 9 18 0xff27c48d3eaf1238f93e27d5f4b0b56195628c2c65a55b35fef712e979073ddfe1512d5eeff598a8ab5251518da4eb933449d5a28e41ebf274cd728b0fe8d84aae45ca12c599a5d3f2b0b76496230cb35a8b72bc98a469f0af8cacdaa5349f6283f8c30c52d512b71bd162acc34b9675f2a6325671f0b7314ad4595f22a31512ab518c93152e9f12a28f4d4f8c52544fa2556af7e8930b52cebec318655c9d1915f61956c57b855bf45998b5716f5a98a354c52a645ad662192fd465671b18af77fc84849234c915146b348d6224c496bec315a48d2b8a9159b92e9f5c9232ccf713e27d66af0c92e52f330ab48d323dca32bd62166f713e37a5c91abd73514684baac48d461269f4bab427d5aaf14d156af3d81e55a9f2ae2a22a9f2bc4f53e7f9189330cab1314f60a9f4bae45789f292a6a7aaf13e7f91a2ab108b9788f2bd56097af9fcafa8e1669a8f61ad64e454b30eeb92d44cd2764893cbd6a8b24e17248ab62aaf5b88b13e2b522af15a214ad51cc457c8c4f8ca2d4ab27cb99588724c9f56a5d8b0d09f5b8b74589327c499514fab48faad2e06327d5a5898a7916248d2f5c92f56d443f89f4bd8b092764998654509212974f957330b92b516919261e45ca2d86212b324c2faae3e30d2307d2b5160ae872c4f3474f8932c4278933b99c5698a7912956a2dff4b518a324c3fb0c3151eab0c6558b9464c566bfdee18c993548c98a979ecab05b9e8316433da38c5356463165e9f095242c5ac89ea843ba5448ab5aab73dc3d9372324951a9948d3e0ee8d11a4a93ec5558ab121a3a3f3d13337095245ab295bd2d5ef9)
(br 81
(br 104
(k 9 15 0x5fadcc53f50f18af713e24d7e7b8a4cce1e8b083a2d1727e664ce1eab12f96c6c979470af91d3487c15170b7ab9ee2de1f77ad8a9a7d2f1865ba86362bc438d55bc3e764328e9190597a7627d5630c4591796a7c5ba7645cbc4b47ea755641c9dd1d16bf9989f16f2f8d89688348d529f14361a8e9dafdee4ec51d56fd055a2636b757d84439174998624cb730ebe12a6a9e445e4a9d22e9320a24e0e1ac48c162f2d4f88bccc1868b0897e98a7b50d1c2856e4a5867f2be22c9f838658ba4d7e2662dcff3b15608799a2d861dcb35ba861e51c9327c1332519b274f9fc45d2622556254912253ec51aa05da6a258a3e5214a87b1fc34a0c96a424b529a6a254ab757d2c13f2d8b824d8a415865bcbc4994b5babcd624aaf28e91c1c2fc5fc9521a3a47571254868e91bdc92a470f0bf5b98a87cbcf63dc5b9054fc9c415870f093add5e30d7f470b6418c318c935f95f2fe6654482d261f2f4584b90eab8fe87b14b306291d2648d0f3dabc22d263dafc52d5e5fa1eb79d897a1ec328e9792f4ee1eb714b16c62a5e9a25d3282a7e36850871f2938b8b313f271aa92aa4fd1f2b73585c98a8724cb711a2e4b37ea74af10ef79d8b92fcb317e4b4afa58792be1eb71239684f27e9648d3b7bb1487bf4f64144165aa548cf945454d23878a95061a18b4b4cd277cc943e6a6469524b47c9e44aabd6e1e47d62b5422f2d448c513a8927e62495f28abf55613216e0a9f262416962ce1eb722aa38b735444d04ee504a54c6a64faae371f)
(br 124
(br 85
(k 8 12 0x109ad93e57c9c48d1d9e95e2b52948e9216242ab6770f0afa589f27aaf939ac8b95eab95345e4e2535310b3b8790f4ec3164244d2dfe930f22151684862a85494ee1e09daba15114f8669724e9268b13a45a24263513150a9f7fccc668952b4755c98a13ebf324319338bb14f218aad267111125688962b56123247eafc355124aadd3a2dcfd13d3193ec557c7c4644ac45255c9922fc8d2a5aa4ec57d7cff2768b15e1133d5053142a7d8af7)
(k 9 16 0x932dc61a3c5bc7c4bd23ab8c57b8b122ab93148d93a7c0fa44a7d8a5babc47d2f849254a5ee878bf2128f93c2fd6e631329ea9a9f939474bc4fc9c5793e7ba0c4698a315ee27e4f230c5a3a5e47c97c264e315eebf0cd15ac92e65e4a56f0fad9ec5f9fe24a90b14bfa395f2bf495345397f5b15e2bc9f2d9062236b115314f64f8d5315875b24d7f0918a314c32d8b741a164e09f05b4fae4b788d7c3153e5ba0e6610b43056d25873318a1ecb5a4d5e424c915ac5a4cbe1e8b0c98396e4c5fa22eb93264a3fdaa57c8745c98bfc6196e275fe4253f574284a4995bafc5350e9488b5bc3c9f45c1728b99a6231652ff498c52dc2528b6196f0f2523c8b94e8b945bfc3d88b6196e1dc7fa2d1749afd422e4c50d6b717e64917629e42e4bf929aa32498ae5fa1ad6e9d0ad10ec56ac263e354c524c4691762a7c2667a354c594add5f4b05724e3222519112d514a4653249afc24d2a44abc55632b1668711fa89047cea631ec935fa5423487bf4f616c98a150e25cbf43d26ad6494b43cf70b751264b11514c82dcccf7529626321e43e324bea243dfa7b21e54a3252d0f7e8751113f4b6a5456a28721e107989fea218c8b1170f8c8975494b12a8ac3dfa935c84399c3d90f49d44af07f3fd0e495263fe671707fd4666878873fdee6310a0bf8ba1e9320e2b61e87a5a2d8b3b))
(br 134
(k 8 13 0x162c317e8d8b348e22b912f1fcee27c88b0d6a1ed1b0f652d1b4fd348d9114bcb62d48aac69a6310f3b91b4f9c5724c51b11f24d5a7164c9c5890946d2564a3422d1b9792f8893b24d111264f9571f5c845a36b52543b884c5526ad64845a7c45516c322aab5faa45491111145afd125890f15b879dc979575f91587a4c8aa122cc898dc7c22d12af6483d96627d2f43d1f529dc8d8af46e9649caf419564be1e891121e49d52a2a49511534f6bf5cadc2151124d1744892cc57e3dd252132f25e61887a25571b5494b0ab9392749696af0f70907b2ae22f728225e7a988af15244a169b1b4f8932bc852771b49457a122248742cbc44c4516c5)
(k 9 16 0x11f1930f10f9da1c7ba969f1163f676ff17e20b1fa593b87adc7f845a7c1a516b715a46c5fa1e8b4451246c7fa2d42c35a81e519529f48c952a10f28c952ad1863d8c32ac9f9387fa65fa13f47296ff8cafc588a5a36b35089da521ed426929279166a94aaddaa43c932ac57c9c27d122fcaf4cbf4388994a8fd12d52acc951fe8b21f1b44adc1ecafa38b57f8ff2dd6651d3f19668952b52505faac55bfd2a3dd1b56aa446d0f16b014491f2ae8dbfd0f4aadc51c2cd0a3fd6b3d449473fd3b4755afd64887cec25b4b4ed4a438c6ff0ff8db0c43e767fa4c46cf787919225fe2257eab0932ac3c9ee7b5f88dadc932a6ab17e8f9fe7b44a5455a9aaf81434b3dafc3dabe8e30c3d95eab7b84996e61d349da961e8b1624b4f710b1b548489ec214932469a6d648fd0a6d6c3eaadef111fe47e8f1b44a7d8b2110614a2dc6abfd1283a0cbf9d862c445b0b93153e5ba0c0d26aa26764b5114f89f29a98b54c62247f8cb55112c549afd1641ca51aa8927c2254a226124f0896a93e911122354a4b60eff5585c9dcad0849532d4469aa4a242e54a126c5355122257e29a6529d0a27cbf16e4f8bf6aa26128b2122b4a6a2522ab938932acd53f457a760da54d55053545493ec596d346284fc960a2fc92c7d3b18a5ccb5fa4ed2904fb15fa0d6c56acb5fea512d6a89f92c8c9d8d52dcfd1fa9196acc9286497262c144a89564857a7d8a6b96c1e9717))))
(br 85
(br 87
(k 8 13 0x55c41c895c9929124a2dd1291c3c3250a27c898fbf4254a56a8b946488a25075a844cfdfa41c8948c5c4c8c549c9fa4e314f65b888991ec893243d912c58d85c9227b29446e3e93a256f0d27e3162218aa16a8838c56a96f4b0952851927a8cb15aa5bab888a4ab920e6aa4ac948894c1c62a7a8cb561e494226829ec9c9fa7b1f7ebe42258a494c92448fc3d322244a91f44c3c448832254a4aa456e12a3ec9c3e52a49d5c2556e910778fc3daa0eb25097282f92264e20e44d4e366f2769f93f8dc7dfad128e529f2112c58d82844593e893db16221ec4767e8b08942a3e3143db444f5922158a89a3c6dfa2029e9f4a12545092afd2a433542045d1cf6cd3ec64264952889fbf4f652b447c8a13d82557e7952b15aa284c51f29512a244f621a7552b442d5161fa95295a21268b62a256f21)
(br 75
(k 8 13 0x8796af7119a39ff331197c92d266f962a145c9a2266d1153879657fbe58a931196682a5192d9222570947d6b3f058a3d1f0f69f2dc9c21a7cd7d1e4fccd7222cf71f33347c2e61a9088f54858a3ebe47d2b43cfc2b47b2d8ad07d44a16669f62c444ac3465a3453b2716a3250a8fcfcb621453c9c49c3d162e4c51a2215f224c955c842be58a8907fa2e4222d52b525a8883f8f856912c933438b145342a7e66fd0a943572415a227c90bfe5a0b38cb342b5017eb24968ff27e4243e1ac5428a9a8e9f16a6688923c870fc58a7d72434a927d8b3f88832642fd0854495ac509f7eb463f1b)
(br 69
(k 9 14 0x850f77ca8487adc464fd2dd264cd123e499a1f191f2fd50afc23519112fd9fa1e10f6aa858624d0710f8c89393b5499926fd5fb443b8ad498ad4950f4290f2145fa4d6e22a7cab43b926d1147414ee42a25fac9044a15fa10afd9390746d421132718b3f8889f0fda3a3c18a894fc6c478a1488d52de42143771124fd2c61a15fb3f0b730e92316770f2b8d5284851724ed8b0727631622f908f5c98aa516e16c7144572186856282db1442addaa8999852a3cc913b4b60e88b14449922258ad57b838b146f0c57ea0e315aa5bc3cff49aa47f9071f28f0f63e526bf0b9888a75087b41cf942a7e4e2cc5bb242e5422dd269118a3e56e4fc84889215085f172ff498f9428990ae53a153efd9f8fd2563449f9f9b4a51aab293f072761feb741cb916ed1316ca23c9f88be66623291232b310a6a93388be5eecd1122a5ee2a47ea742669fb0c7b8396e7e9aa89a4862bdc5687b6294e23c61c3d13494291720e9f1125382b4e2a709e89848c529c8942cfe22b5)
(k 8 13 0x5acfcff4ac4e96a2dcfd1217ead63eb30a14453b9f83bace3e11e508ee35cfd2b7faa47f8a0bfc54923538fb441dca10a759a1493a584251942accd18d923246f92325ba46b323e50b453a48d3b1fa6a9868da841deca4fe773317268a4a3e5fa345aa346371f0c9316ca935482a69253a144fcb39e8b356c7d6a0f2fd1667cb551b23249c7156846a32b33e48f9199db45aa23aa0a7644b45fa9d064a14b19f862a163631489274959a244c6dfa2564fd12c50b38fb45aaa92dc3c0f96aafc4aa9286b264e0ad92afe32314354b69f222838a52222c692858cacc429193162249daaf966862c848fc350735410a3163e4f23e1a5988c96d3f115a8c518b1108923d8ad517223d8a59c6c24d72628852566f18a8f27650afe0e266bf888a127a95b15aa1ff2b8d99d52f7))))
(br 97
(br 69
(k 9 15 0x294a91a23e43dcfd72fd0bf5c952b7115548b91434bcde87aa69aad05bae53a4fcb73552f5490f1f283a7e87d0487a7f2f56a1c5c95b0521e20aa6cfe0e24f47415fa3dc7ca5e8714d4f54b879ef296a8891fa6a9478dc84d120e4cdfa569436abe45490f3f5a246e421436a9477ed2df287416caa108d2957218aa1294b97e8d11a22dd92ad10f1c47f5693343d6e5c4870679fc15fab9043d6e3e5faad648c9225a2851725693321daaa14e887acc94925598ff43e2b4321f2f27e99a4e2ccba14aff338c510aa597bf49f9fe3dd3f3fcce4fe5ed514a8a92f22a52bfe6643490bfc52bf67e87adc929aa4e8938a8832fd0a878bdcfd2729b337ec1d522b4a51fa4fd6e9792b4a60ea921a1acc9212a9568bf2b58a4bc83a8697d7c99a7e7ba1e2a57f4d415128525e4bd0e828d594a856b4901b4e2b9838b71659fbf4c93556631450b564241cfd085838f76a9fa9d6886290a315230709292299cfd72295a2b715f838ea3450a5290762bf48ca0e123075098a267072bef768825a7b3324512d554cb42948290eb96285ba944fa7e97a5241d0e4a4875fb144f8879fb555213f374bc21b4d9b9fc908a3d361b33089a6a13271214a57ef7089bb8712fc5f071569fc6b4385c9130d82cfd6b11)
(k 9 14 0x7cbf572568b33e5aa0b37e8f96aa4c8568d2c2e5fb2b1f221cfd355a224c49b54fd59829d42d10ad49accf614ed11a259a8459a4c7e9fe570f050926d127c1ee323facd5a2849f08d49cb6d16abdc2c566535a2172b33465a20a7b07b53b45431b11b3de224ad1b1aa83a36f74f8444ff1b2922da0e286362fe22f759ad44452d8383fd6e77214429261fed16abdc9289fa1c932ce1e4fd2d43dfa1ff493453f3e459a7f0f6a96e9624c4fe2213e5ad5dfa7f95844885112d550a9c42a7c4ac50a233f3393f2da1c87a4a629152cd5a16da23fe5a2562dd122cd5b37889fe36a90c521838a4c4b99882972232435a98b3f04b5a98b3388812d0b330a9628c5415725d05092d0f21833aa666b57e8f7173512227ebe47b9fad13d88caccc514a82b4490972628fd5985a98afd5488568a84598fd5484150a9f4bda32d21a4360a285191130d5a8a94357212b43aa49f62c463697))
(k 9 15 0x46cedaa4c95c41e763554341d6a870ffa18bf83a4c1fcbf9d87ecddfe7b1aa3f552193211925c89344bf4916689dd2c9e12688cdc8325a49d2c41cecfe24c6aa74a95fadc4993e21cff27dfa21c9322c22dff2b83a5c35696296d52d8247436aa0f4b8b850d5a83d2c888d155d5a52e0e41c2dd5dfa0d12dd5d071a2fd6aced261aa83d2d3e3544993f5114b91a349185c91a939d8838d1265ab4ba3c6416e76fd3dabc0f97ea5c863f87f45854b24b93348ca3a293056492b4659afd2022a67a568af33632d541d2641cd51436a96c14eaf468b92b4d53f9ee4609da75aa5b22c16d3a276fd459edfe033cecfe2529da0b4b4e9ec252a9a48354d27f1aa939da2d6f0f0af5c85495f23116ff68854b44458a5c8cff3dd0d5a119669ee221254b69695a7ca5c8e0ef70979f856aa5921a290abc4c8c6971fc345215792f190994b55e3dc57a6505a589fd344296a994152f534f8b51a2a9334a9a768b16c3f953535295087f9dc3c1a2fd648c95686893d7eb250a2150523eb54ca5dfe10a6b29c6f0ba448899b8df1f23e9dc3c4357213d22542d511ad1549fc9d9fe87a2d6f1b))))))
(br 101
(br 123
(k 9 15 0x2128aaac07383d4d571f0c649cbc2d662ff09318d7218d6acf02a71f55d6c2aea63265f318285a9923258b317f8c91926350d2b8a895aecc9256b512b82a22c567862b242873197a1c12e37a332f56a4c4be2a5ab0c569195abfc6498a4cd1b50d2b287195ab3d17211626498a314ad2c65615ec909d2469ab1a996328c4592f3305dac4b54191541d473b4388f25612a97a98c71f12e41c83a2a5c9927d9dabd5612f1f12f93ab417c6f1fe0e8aac44bc37a2c3fa560e0fe45cee2a4bae5260be3bd7c1364bad4ee324b512e314be37ae51631cbd8614695274af1464ed5ec52324ae121169da8d3364932b507f2d5163b831d4cc38d89d2d66612f3313a9395ae59f0d156192af19aab2e42461a92ac41fe1ac541883aed261629b10d58cd46490d495628d24a90a3ec55184551948a42bb22a2e4b18c99ea3232ff1471fa193b33cc313662a32ab0c55c95a4bd462ad9a7718667849cbd5a8b998cf0cf55b144395649ab462ae4232c5588ff55b342c4d50ad378ad4ba4e5e485fe2e59ebb95be42d632324a3334b58f91930c2661a4d5538c97243592cf04659aab9abfe362ac5c97624c46522ab6695150d6aff08d5d99226e476973550c52cf62967b509564cc64436a2436b2a1a356acf95acca1846613435a8c546462a335322a84a33435884cad43e6661ecf945686ad03dd0e3286a2a50df2b102b64af98885cd6256be61a146b18aced0e1073e44d60f3b9287ca343f8acc1cf946cee1a0de3e51e6522632b1046d7e0e235192265eb9499150b54c963191668a88c98ab12e4a5ab5f31f2622c62b3b0c51aaad2c4e6499672b7f8988d52b4c57ca2b1f15f0723e24c46acdff2b119af9313e5078fccd56c7)
(br 127
(br 99
(k 8 12 0x11d05b58d4ba6849d2df319163150cd84866c25668a8c512d1e63262ac44994b4cae458a9655ab5f31f0b392a6224ab12e62a58c518b949d2c07946ac67296c945897315838b3166cd3144cae4167214cad46aab43e58a3e59aab0ab3e5155189a914264852abe515498550aa46aed66b18ccec35446532b521252d216aab4b12ace614e2248d55b143160eb1162b9498494b966963514b47e8b18c9724651b6359cac6293e4d833a8c5c8f29f0b12d83cae4b10f984b1546878f8568f29f2ccfe26c9511943ac4a89254c65a995d8b52b456a028cac4b916a58972948952c4995dd4458972172992c5772d1625c8ad6a853ac42f94eab629e69640447d3eb923e1732d8385d94ecd20ab12e4ad92a341e6422acbb2e65a40424603351134984b1421d6a62899668929e44d532bb58846a8c9f2421566a996ac66c723)
(k 9 13 0x465f29088cbe5573b16247c7f0c66516d721926a98ccf09f3f9093559f355993531462c0467c664249462c1d191094b60e7f0875992d1e53f1f7cc8c454cf23256a2c80a33239082557256c742c4ab3b9169188ba1c645c95a628629e647071722793f1f7cd2c20e9191f2dae418c715c8892c58aab518a335451ac41fc2da8c959e85ccf60ab5055cf6324f44f957192db35660cf5a8539568941ce69520a12a7f2867e8ff055a85891aab66ace5640461a035b16a2d4ab6185b18aab51cc46a96a62a028cc8c2ddaa6287328c30e328b5ab3c988cd5b85aa24c97e8cd06351916d51aa518a9cf53b7ead632b390c6c8d8938399e4247f212b591896a4616a56a6637311269199f2b11967880d4d326691919f1b4adaa8b9091514628490ab4c62b517190c66689aa1c96c9519588c52544250248ab48ca65ab231623553221c993564646521498c5284b11faadb1cadf24d4fd48441d726a9631511a9e99a26a911b562354652b4b516f41a76431920e9a84cb56322b5314041632d3fa6b0713b19abc8c2360a84a427e8cd2c6332b13b438874d646284466429937c6d66bb))
(br 99
(k 8 11 0xf2b9132a68f333126297538f8cd0c53c99a7199aac5893e2c6b14982e4ea9f99cbc2d50620d62166999bc3cc7caf558953143f8deb906711a8c98a798f95f3f82cd6392a335f37ac5273b15e4a857c156a2bd9a15ecd6a94d2ccaf58933354ad2cc52cfeaf3788c98aaf9bc62a4eaf079a5c7d562b41fe0ab903ea5b635cb341fe4e4e462cb6c6b107d2555649c80c65621d5055c84aaac8cac45269aad6a9e53f23)
(br 124
(k 8 12 0x96accfe4b53f230c524afd67851b3eae0c6b13344fa8c3793e31d8e46af10e4999e9585f2bc3fd5e46bb119679195988ca443793e7f09f649e64621c93023567255cb3c67cac469321fd0f235d897a3e8723eab24a62b3c5593f2351d2c27d921bc9f62822e5e932ac45a1c3c9fa9f56887156955c8fd2b43b89e4fac43f89f7eae48f827a1e5e678fd4fb15464bc1626a98a4f97a1c27adccf5d8464c558a1c3f5729f13148adc4baad9b33)
(k 9 16 0x19258896d5d72a32bc25d722e5fb3302299219e3fd5e46af067d5e4655c8f99e3ed4d4755a8cc67e82258a5ca8d871b046cceab13355a5e3e09ebb978b516abb678b1246b93348b133629333f55a20a7926a82bf572974fcac11a64b3d461facf578af16a49572cf5d83fa32a5abc4f846b259ea309557d6211ab53559ebb9181267faf864a8d9e57d2c3f93e13e4b51ac967976192cf2bc3559ebba5c8c47d0e559474f8d5584a5cc46497248cf59e61c6e6a23e0feb567c6c20a8d2d4d567aee56b302cd6e4fd2d5f13e83082a7cf3233f92310f2f17c43a467f0af9e4fe2b4c69f5191b2325b8f22de132f5d8b72ac4a851aacfb3b0c64ca13235788b1fc27e4e8316e24c91a3699a7cfe7912f8a87f8292a9713e67859c7d2219e59cec31c8cfeaf1199789d2549aa359ebb11f27ce227c0eb1b4f95eab318a9a469f3fa8d72266cf09f5c89f5896e7f25e30c9f8d8ad2ac2acf29f93a5c0eb1b1369d9a87f0c69f33e4e09f569e51aa308d11aa34f96628cb39d88da973549e46af6489327cab13eb907f18ea691abc97926bb084b0c8da7d22156955c891c244fc6d9224cab33cf2a3628af1671f14628e4e99b3c2ce3e1474b1173314645c9e5e2749925446a8d9e5118617645adcc3146cf99dbd6b0d)))))
(br 141
(br 89
(br 123
(k 8 13 0xc91368cb4492c3c9aa3220a98a1b356489914786c65722b2851374955e41e5b4d1079aa6496935a9a470568a7c42a3e5490f09583a3e87cd45393543ce3196688ca6572ab09f2330f9a9a227c9488ca166b0f509079685a8a9a7c3622c3152449074452a2866223a88aa61a13337222718c844a144a8e242cd59a0a942a542553542cc50d6484751a8ca1a995c8a32644954628d32a124a274f60bf3549532af0a3a8953a18993266a26a8d54a15a2cf192928d18c8494a914f199ec852b15228ea1c94a78c8b54ccd54225466c94b9968a090527a9aa66a6972829aaae3eff)
(br 127
(k 9 14 0xcd24a8c8a99e99b3f1aa589a24659b3501a5a2a9928b727aa9809471ae33211a2354b18c8d14c466c64e2152d13364a35490a0ad10979ca5212f53354b18cb360208d9acf433c8a33d1acd1a29ac14518feb15c8bb1196aa5c5d916404b94e93543d4641121678b9344955b9314f490c65aa5b0a3928345326acd67a0df2516a6ac6642a9349211aa58c646499a58c9426d92669a3010c92a64a2a602162cd8cd1c334d1324b6549ac242a96882464aa9649fc324a9929214f602cf42cec2a64a4f52a232bb588950712427d54c95016482dd220a383a55932540490a0319669254c47ecac8299a1de0e28ccd8ccd5732d1525a99a2e49d2a694a76a93f8b1484cd27a4a45bc1682344b90c6cd9a84a9733548677732d8d10e28c9a2cd5589ebf44c9fa828a32666ab90853564282b445ca3210a225ab3d7eb352f1f0d52e66a4b5254645dcd5621aa16e4cae4d54a9633f21e2a56a7ecac688a30ba4fbf57208751b3c995a8a924a53c65ab359e84267ab50bb4c84c91abb24652d125a9fa560bb1fd225ad866ab9829011a32916a4d4fd5da645a9256aaa4678bb16acf2f85733cbb928d5808a32c54f19908a3214d51355c9c45c935848a394a345ca52fd0a77e8e22c43d90e58cd5462ac9f47c4393d55a9d0a21d1f2765729aa713551916cf6ac659aa1)
(br 131
(k 9 17 0x17667ad45d85d9dccf5489ac359359034c359e13b9ac35922946947c4f99e8568a8c64861a5da30511f26acf98a322dcab68b34142d5548a903f59e5590ea93e922c99e8b733c57a623495a3450ac951848b260a0faa9142bb588fd19e4fa444ed9e57de52b66c9442855c7c9f66a0a4145796a4bd1c8faac6695250adc334872dca922cee7e08966b3caf0cd6794257a462f011fa5593e5ba1a1fb2d1faaf8b89cb3cb1176d522e9a9358482adfa6acf55594b3451867a8cd2c9208852842523552e33aad9b1f23e334d53250a2645aca542cf9587f2ec9d86f0919d9fd0a4343fadcab8fb249aa529e88527a96a7669649252573d6ab3d529517667821e1ebb1fc21e8b86b3cd227c959158b9fc4acd2cf9695345c378974fd1cbb13b45e2a7f25a2344a9fca9958391775919a712666acf508990fe9f1353db3d5e2a4b0ab3352b254c34439323f60a9f20a2a4fe51adc9d93d8290f9ab3c669533356a1539a942912a4ce1fa4d4baae3eb9)
(k 9 15 0x285110a917c6725c549354bae46a90acd1f92916a3f52e54cf4215534119a2c5523370b3537c7c4a54288855cf492839b35574112a5186aa259b298fadc10e53aa64a16282a9d4220ab929e22c323e4650d23254c7c26d3d809727f0ee1ab214d63286aed0e4050d0a9869fc33c7d6f3b17221cd1538a15d93d1a29ea9c4da7a68aee0232457a9c1529957aee1b231298084caeca71925d94e63578589fcbb1aa2c523019d8b988c5c29c28cc654a84469fa5495395a567a4248926451aa61a48494a72892469dcf60214259676872a61a676a38c8566229dad49a93b9e87ecf52baca3a4ae229513527b538fa23055c854848cd5471f12a2451d9293d80a142160a4350151abd9223e9da943d93561a1457c14495424f5355789ad4e3e0f65f40676a36892540422d524e932d1277191192b2a9508990678ca84a99da1c8089aa84899e9358c8af2849ac7c80ceda2a30852a67a116a995a55aa4a4b91fa5b8d210b35468a1225aa214d595cf424464a54b92867a4da572511a509224a53944a7a4e53d15e7b4dc04246229a9352bca1a98d59dc659acf))))
(br 97
(k 9 15 0x92bfc4959241d8b350c54bcac8395a090b3e1f2b6287fd1c17e6af721ea78c92316251aac3e95a4d94e67c3c519622ac9b90bfc90bde4aa90cf8784daa4ba13e43d3653a7492a0e87aa4f243d4626c9f21ea3136a97b8a382b44355367e98a43cff8c919314b90ea829354160e4d5eeb54f89e9fe7bb3c67867a8dfe7bc643fc2fb3d467bc1c48c9eb3e1e405257fc845ca4a29c9719e878788783cfc27e7a6785ee5e43d34bb10a6ab3e1f2b10f156ff33c878ab7f99f199a867a4b0f0971aacf8cbfd0190d9552252bb17719121549215dc94495764fd235389724a8528d9f0f12567867a8cbb82c1c18c774d94e4dd3ef768a84232a1242c532420a56d47079aae53e0c52e4cf9ac1c8c8c519f25908ab2e656ff5490517282a0ef768cb43c90e588c5085a68b9528c52daa127a892159ea99581525c98d2e529fc173054bcbc4b89b52a7c5496a5cb3e1b11)
(br 81
(br 139
(k 8 13 0x6acec5594f918a7c8e5a1734387c945365e98867ce55e17268ce51d494a7a724bcb1355134d4c418b213fdaa495632316a3fcc94a8b5409254755268b3e770116d44a46678a52b6cf57c344c454c35251a59e2028107d92aa56210254bfc689fc6898acf16a628a9649a51a16e4959f5318a8d2c54219267b14b912a64864ac295628ab2dda28d05649164a1469628acab656ec2695ca7c5c98a54ac65a4349534496a6a9f26a3153e408b53152a2dcc568b3c205624b5354f83258a9f2359f232524f9620becf46aad5f07)
(br 134
(k 8 15 0x10e5b9a45ab3c11e872b29f62855952c52d59e850a9629721dd561a48513d4d5415c98a3490b534f8a993f4b2ad6e4ec629924faad9f1f063234c5558c51fc192ab9ac7c3f91a628c555d1d234f8ab23e55d1d3b5b84a8faab48d9eaf07725e8b439110ef3b47c5cabd56048a5c71ac8ab54b1458a3eb94f8448a94aad4c90c94a9165653e4446954b159ef71199792307722d8a22d733b438344c911fa0b14af5315262d6d560629733b4bd162025cdccef4d25f5b0950d23bae677075b84d93d0b5accd63e428c918a953455f5326a2d4c5978b50d2c59da2d9f0f)
(k 9 14 0x2470f0b19dc1c172648ef078f91947c2b8a9c7c5ca84bf0787aac83a3210eb120e92962ab62972ff192143195a826e4a8cc3c8fa32ff1570762b3c62a6292a3224a8ca3ec505b8a8ab16e3eb97f8579122bd2acd056cc6ab4ab24224ee254c92255e2a469214a6a3244992af2fb14b0ab68f8951d4fd57ae60e9f1258281c686ab0c91fe7a32536cf24ab70895595367b148ca0297a4627a44a33530a5629dd565b8a1c05251aa8e8a147ea73d23e245431967aa42ad8a14a44c0462c656e2770115e2d4c59dc659e8b87825532b53245593e3c992c504fd3d6e2d55213e294eea962c0413d67a861e1534f55c945d848ac43ba958a6789dad5163345590ac54fc642ad6e4a4ab62854c9f62b26622dcc5097a9aa59f1f7fc848c89ac964648caf4ec18b41adc7d560ef0124a1de3ea55b93512f57a768b13d4950a50925579294ec4a94f3d0851f553358fd4d9e43c8795f230a15d92557b3c47e0a9f7b8508ee57aac649763155e2ecc946b3c33cab629610ef5b47d7248c5caacc957a7c57850c3c2b84d1dcbf1f0c67e98aaf55898a4a172ab9ac7c9ca6aaf4f90f28494a4aaf094a56aa2eaab52e4b1f5b83490a2ad42c523e42942b72529c85f9a9294aa4aaf67d4e0ed1)))
(br 93
(k 9 13 0x7fb4457c34285fe8b0a17fcad1716e43c40642a14445095e2be1a68d34f63fc265fea1988a909d6890d4a972af6790d15eab33c26d524b8a91bc4ca5d42ff10126e7688890a9c485430115f0db99214f5251224a93256c36b614aad314950a9a699ea195c3cc75316e4aca5b459e0634a9633509567a7ed105ca859f2b55895a421bda2cf7b855abe2e1a27b11990a941424a9ec92a9642b710152a0f3b1aa4ad2a2e431b55524d5594749a9ab3b68b3c405255293b4459f1787d0c405193461e14a6794c668a658c1cee12a54bfe5a08f66962ab04c98d2e335212c556ff0e2404a6b2c3d420e28b99f2b88ccc26d32354c5808b4c946ac042450f92a02af444878af808d5989254d4b0cb418d22af83a562e162b944446499588678c6955cabe1a22e4d942ff0ee4d95a4e9430f22e4cc04285ff190ad57c34508b1354ee2be1a4d52d24a96ac62f075489b10f6a9dc33e0f2d09d20e9520283a45aa3544852aa919e9b26a3dd22879019098d32af21e8399e21e485ee83cd5052c7254ca85a323)
(br 145
(k 7 11 0x24a8cbdc173575791f070c580a3321085649115a9014c49b142284cf0766887c9448c055f1719e9e9622c5fe7b8f78c862a153d2c51718b21808c52e49f1ee5898c3395f1783aa410f54b150a888a90a94790ac52e4cf57c34404d52e52e3365a5086ab3c6a98a4a8cf0f6c58289f66c1d5ed1)
(br 153
(k 8 14 0x152c540441d52b90d18fa561a24d5414b552c52e44b92b45d3542b260e9512e6494d9d8b92559e31450ae48709f95739aa49f42b260e16b2b23a13ec511eb99aa56a91428fb45ff3d20e2e44d972444b562a56568b8c5868d512a80a1496a226a84f8cf072250ac554ac447da224a4aadcfd64885262b510aa962c848f8a183883ae48fa1e4b5fe95958b7316424ac1ce5b078b84bc7c25e3eff0969cc8b3b9430768b3492a32314508eecf119388c592a7e0e1fec5908314b97fcb51f958c91163bae4649727d23e2e4cf888cf42aa61af7)
(k 9 15 0x9f088b164210ac52e61acf11f0c645cf59f0f18a22c8fa329f18acf908a16891f53656ff1428895f1714e6782550acf9582c467a561aaf446b62a4af25c4a9533f0a72567a2daa92566acf8f820a711fa38ae47e90ac98fa5c688953452e19ea145b34688b96488d24495678669927d3145293248b449535abe0e33420e854a8af86b245491f4c507434e25392b10b0d4c464c1d2ac520e23e57a661ab97b8af4443354288a9c4d53d4652557b3c549a29ea6a18a953445656d90aa67e4a53d1a24a9533567c7c678c52e49d3354221a68a4a2752a6b16d2fa4a19b355c92acf578c52e4628775ca7c2e52e4899ad11fa6696a9512aa90a92d52a2e4a0a52b58299a711a266a763f0719a1533d4c4af648549b454a1b0f1314a84a95a972a49a12f0f2bccf3cc858a4150f15f0d5cbdce7530234d5669ce3e678cf8792d0cf1f7f8629924494a9514b3b112508d5628c93151d3552acf90822d9acf0cf66a8511044902c52e49549466902909230167abe2e294242739fc7c62962ff1921aa87628fd11a875c8b9314c91413558a649cd2a404428ce57b1563071fa878ff32495a0f5924a9a8857f86acd60e734a8b53151d12ad590b3d520b97e91f878ff23f0f23e679cd2a47c8e9aacf90aa423d42294234e7078fb348f8829ed1d12ad567917173053346a8c69583abda343)))))))
(br 97
(br 131
(br 149
(k 8 14 0x8f0ab929725a8b582a7c1c4da27cd17e88507142a7d525aafc24a5ca4c92a845988568d253a2ac9e97788a6c444a1559cc588b939a4d530f12510aab15213aa124d72bf7e9494456a2d5050b92a5fa292cf5aafe4e1573d085548a15a8a92e65a172b588afe660428e2a98885496b4950b3c21d721e45ca1d529387a2c689262c4c588854a842fd051115faa4e2c520a5a93f58c345fb46b60855896a892667e898a128724e84afd055a8b358a8443d7e82b46924fc8aa234714296a233310f454a5162c5a68c5439573f459c3e0a935ca5c12efd19f57498c52e4d1968629e4aba7f052c542424974bc5c96acf888a9524b918a2b45655a871c553110d12e6b2a187aec9ca1e4967e8890d24e56b44214d649b245d81bce27e9f47ea941bd3e59a3526b9829252e4495492e60a55a3455aa562c7)
(k 9 16 0x4455228da2bf10e2e59e232d124af95085aa0ca104fa690e679fe770bf5495a1c56a3fd15509276b0ff92a522fe2b5ba48a5112a908733d52a1152c51065f98e2b2879a87bc95f2b912e21d29152cf5fb465a4a427dee4357f4d33c4357e8788a2c17e71455250d54393a64919494e3490ee679472d5485aa5f4917e4bc461a3dc355ee8343c7fa5df20e2a92b47bad44b65ec963a6c969428886aaa67a142d10d519c7e4449ea99785bd35623e451b450d21b114b8c73e45cd24689297ca84639f31187aec56851ae4e264a827f8a3c95413fe5a4641ef35548f77c98f2526a7ccb47c98e548715a8f92a4c758856c545494663c9593494287f851ae4d59aaa43893a48919496ae7fbe451b45422e4b526c5a90aa91f2c51254294f869f28725a9298e315f2869c622ab0b54f868aa5ee3e467aa442b447c9a2549dc314d134a7d461a2a33dc58946c73d92f3550d3e467c3caba1e67a1a7ca8c0cf26a52a99a89f7cbdc9988551a0a43c9f7bb1d3620a9f266971670f038be4a94287d1c53e13f2713e7fccceea310a2156282b1c292c78799e214b924ad54fbdd56314b9146a14342e4c534942f90f741542d112d9799e19f09868509532d3dda27c9dc4d91e4bcf7388d107538ae65a53d2f88b1d7723))
(br 123
(k 8 12 0x4da73192930d1498688b31e1f250f98c8f943e4a4bd4986ab492a1e84b5455855a958e146c57c82ac9b678ab9faa452b1c459364393e67956f992838aad2f17e2d59ea386c4484842b460a1fe7727e323e4464fa5cb1c4fb464a2a4a342505242689f252cab8c8f99288a9f459c25311523ea6325a4a14465a25484daa426b44b3a184d976d1146f92a64aa156863c243e455aa543256a82ae7ea931c18a9f55be4639522a55631e5e0a354aad3e67c662323)
(k 9 17 0x116f931c458bb9f98f2524b0d1aa9f85fcfe4a25f152946ab3c528a367c95a23f5f2a115a1f245d356e7e9159294197d24488b1928529aaab33c877c843a5f1963c446395a6a8b331c569561e536a90a733d521523ca9ccf4db464a0a32b49b548a32ec51aa5a325508a915a4db1e23231193142cca92750e2ce0ab97e84ea2cb30c92e50ea9568bb2cc19e716295a4f512a96a96d16654a4ccf15a628d53146acf5524d53d415a2a7153250c510553b45fa0b32964a9ea2b5f14eab27b4d1666898f0556d250a29297a4a25f4949576ad22a4bd2e29315689664f44d57287126bf7cbf47c89719d522a438a5d9e244854f48753821d16930f93d92f45b3ca7b9b5542314232cf5aacc4f542588a55c887628a5354c55dbe45a91958857122408d5294f238aec4165ea75687e91a870937ec1572c71561fc7e4399e15ad50fe67afcb1b588729ccf2127f0f22b2ad43aeeae18b212fcb10494c5a68b18a9136b9985aa2cfe49a1c42b3cce24c53976871424490acf97aa6232b1f22fda21fa2757ed18a8a318ad53f4b7909212dc90b5602274c74d458cfc58be45fa5f1517e9f98e33da222c9b17e97b44c7a4c3c568a15b99e51c864a1a2bb09b6390f10592a32c742868952bb50ab40ee9b2ec2ee5f19495524642eeaf257c892a6cbb63a8c518d628c3c946c74d8a95d85498e791aca32ee9a24aa32cc5db459ed5918879fa971057eaec1fad15d846a14fd638d50a52e5214b976fd14a568ad2c50a4852f6ab1e3218ed58485d8a94990aad0c52e497a94f224d7e2ce0afd87d2423a82ae5fa2a497152bb242c76acb656ff)))
(br 93
(br 145
(br 131
(k 9 15 0x338f27f0b143a3c3e50f0f172668c72cd6231c6399843c5c15d06c7a5bfc68a2e346ca12aa93443facdaacf0a31f24a9522a5a2994385cbe4d12cc2e4c597b1cf608d4ab544aac41c58e1fd66b918ec512a45e4a2a2236929ea55aa3558a5caa5fe1aab32a435552d167cb40f743ac4ab47858895405ab3526a9ebe4545530d8784eb4441a341e6967bb559e16243d1a7b10f1723ea8c2fa1ead20a4696a8f58a1c2a51e23486972689c446962a987aac5494a4a88d4e9a22a47b92a715a9571524a93b4b6ab3e921f263ae4ab1723d8b92551eb1156d51a2345aacf969dc0e30f43458932f92cca1887a5ab1292cda794f58e5ec73d866a544aa2e86ad4a7896be50d9792b3e61ea521e2ae87a56564942f91e878ee957c8a491a951fe2e86ac50e22e8f15112b6d426562a4c518a717cc3d562d44a952b9166549494ab559f110f6b193a4952d388b510246cd4ab5488d18c96a1eab0a320d1acf6894b4b44c9ec425fe9698c4789d2faadf2033cd696234f92c65aff2664ea1296b3e2e4b50943cff1024c8cd264334aea346b3d66a121a688d1678f9344ab33cee09954c344ca1e4d522d125ef93194d0639c89a89596b54aba5a462e1322e4cd469ec152956ab3d66af)
(k 9 14 0x2da50e7a50ca520ab1a4852d250950ab4629a2d5109588b13da7a54479425424f56d568589fc2567a559054f56d3da34a95c86a91eab62c441529957c3445cb316d9c93b42556589dca1518d114658921344f27712a598c568abdab01079275462955a12a6890c6895279046b454656a7542314d545c4c972c70b18b943638b15495433447932b1a785ca54b3568b154cfc8b89b638b1549e6222e4ad2645691f171aa56aa46a93ad10956a9323dacd5f2510542497a855a0ef0f293096a82429950cbc9799e4b5ab09988a32e47c952d52b43559ed115a57a3b0f21e678a32b5664b58e284a315e96a65a30527e4fdf311928978cf23cad92a84af23a5993f6388ecfdf3118cbdc8c8a92c47c8a958a6459a2ea392826e2b2509b8b9a259c044d854a0c9b33863966993d8b1478f92a441b1cb351c65aa152639332f08d589f226c58c5d522a49b51933251365493d4c5254a9092a58ad596831931465f268a64549a21eed1679623e51726cb3518f925ab3345320fe51be43db44a927eb356c9542ff))
(br 149
(br 131
(k 9 14 0x4797f170b14a942ff0acc3cf621f1117e15b491514acee1e634385cc3c2861e636789dc3c2550e21e63afccd38c441ceae87a8557430d5318a155863156a17f81167155b34669aa6367ccc10d4951a54ac67e24a5a9a57e0d16a9c4952e61e8b92d285fe3e48d11a335f2710715092a285a22556a2af0f5c9ec68a4a55d0f4ab559eb308f5b61a1f36d21e3fd255a2844c9f457e76a49327cab64a11f5f2fc7fcccc70995f91757cff599fc2ea611b42ce92559da124ec3d2a0f233dee5f8813ec9443df254ab452ada11cab2fe224a5114953d87a55aa0f282a345fc4497879468bf889c42a50e8294b2ad0f3c97f251633c8ab549422770f11e7f93b5b61e8d1568797f1138a558a1c4569fc9c9f2fd11e25e5e415fe8d0992449d3891a0cf4b125a5bdd522fc469f34b3fb3da23fc548fecf03fd2d2f7e833bfc7f23d8eabd7c548fd478677f83893333a359eab0c73f65e7fa5c344c73895745ccf3f8f945d2f7eafc314a4cd44693554d665e25e7ca6a711ed9e3dc5e60b3926a5cea30d9dc3d7293)
(k 9 19 0x55bf42cc31a962e09d294f929d4d56ad15a255aa34915156f91aacf15a8a8d52a2ad7c98e863f443899274953db55673b15616a1ece65650931cbd321c48d16622d4b172a6294a4be686ab56822d4b170f67caadfaa110d254b94953214a1c5f2c51154162e41452a2b2f3e676b97e84ed244688b8c952b91f22ccf98bdb43e65f091213894a1c5f2524308aa4ea556214b0d1fb054542c46f8abe5733b56867db42f82b49d5f99b1938852b153d4acedaa931fa8c9f2426864544a98a56be45687b4a87b5cacc3e6132f439332a2b30d52a284962ad7c89b2c54a42566638b94d29458c54a89624f612f904ab54f92c6bf3308b18e7ba6921212717cd4d562b519314668ad58d243e58a668294c2549f28a87b36d447c95562950b26388d588b3166959c9551e4bab90b1508f92a48b568b14a8a51fc52a2a82a34a95cd6431cc53557e1552a2bf431ed1614a7cb344ab54f36d12e2aa95315f259c25261272f3e42cd725a9ec389524ab559f1112f43c6897254b3d264bccf10f97a845c8cf92a4d32156a10589f33b8782a29587a349b24b1922aa997a4d5a24c928932a5a2cf424314d13192549c3daaf710f4c9aa04c93b193db55661bc99afc8f0b35cbf4628a511ea92ce4a1f27306731cccb34ab565a0c69921e1ecf939a6648490cb4ad59c94878f93985ccb66620a879ed66fd508ad3549290f6a9fa7b06899a6d4cd0f9293343daa3e5fa8f0fd4a8952a5721731912a465730f9d84fee7192a7212a70fa4cbd26ff))
(br 131
(k 9 15 0x16e67a2c20d0e162835bcfc9a94610e67d9d3f10f3554b443564a8c8a93550e67be4c7087978fe7f91e679194d57e555154d4688992957267d345a94a3459e711625a8b533a1d07171f2688c7152d10832e632f99d85cb1cf97f8f913254b456e2e44c952d1678952e4588cf6885898ccf21d728313258863528d567afe2f2d12f13f9da0c2b6770f4389dcbc6896254a5a1633f9da0c9dc3d6e1f258cec8cc3c58858cb50951a3d562544694a54956b9038a55f2cd0ab548832ad3ad1679dc678ab12fa6adc8a96792a6acf688b112e631feab25ab709d928955cb3df2455354c4528b7294f92c6aa2c4cf9a88d2c62b490f92c68e3e6632d8ba8443e5e7f99e3fd2f12ab19f90f2fc571521c66aa4cbc8abfd8e0d52fcec9da6acf19f4b1fe67972bf1065fcbc4797e3559e2465f1917e7f99e4d53f97c55a223d3f27f3b1072f13168972cf3fc478b93559f1913b8cc3df233c5fa1e6788cac67f3b2c63154984cbe1a344c50714a838b3e968d14a4b4ff4a98af90b941cbc3fc833f91eb10ad978ad58afe2e93071558d54396e12543a556227a92909a48b52fec287978a4cbc38aad8e12538cbc20e5e31492a0d0f9da1cb70879daac668956ab3df20a53cac4cf10ebf10e16a6292697b1cbe1a14ab119e97ad4d52b267aaca684ad862a2c4d5b6afe2f11)
(k 8 13 0xfd35632454a592aacb724a86b3c31d173e6324952f86a4c22e3459e9d19f09518f90cf38a2c68a75fa495154bc8a94b1756854a1aa519a68b3cf94556f4905aa64a4ab63e526ad978cf3e6721164ebe5fa0e2530f24593a8356c63ab6936a86ab4452c5e020a516e9d58ce4629658ccbe1b3b071639f229eb6a1c712db1727e38b1c53d0e294d538be633110fd355a23462a8b8fd25ad590852aa490a2e4b58ea30a952adc2962e49b56020da528a9679f3650cf6889d7ca8424d522dca51a2cfa4c3c639a21072f7c8f9146a990c564aff))))
(br 89
(br 145
(k 9 16 0x20a155624fd0956957242669edaac712533eae19e9d9da8c6699e0649adf2ff21a46b3e7628c9db3447ccf4dd8d5e0b19c8b196c7c0cdab9eef67f6387b096a94d143c7c68a7c2d4c92a48d268851a54a68b3c1ecfe25a990fcab8fb1c295053d87b8f8a5344d61ab494d46aaa4d11192a4d6a567abe9707057a12a39c8cd26ca5a7a829ecab8384151a54ae6223344acf5aa2d45ca5457a124250ea309b43833c1d566ab34c241455b353a146b199c4c95a2ae0e31cf651a3466a6c27eab92aa5624acd10f6a307b958cd235571106f958ff3d889254a119a7123556d553856880cedaa5b14a64a6c28d4a14b0728711668952b484a8c8294656abd922552513d9dc05aa7b3f8cd09592a6419d5626cd22bd1b0711d2367610157b242764ad14da8c958cd28e0228da214244b34a312aa99eb559f0f1925c9a24d919324d109b4388cac4d11095a94657b24f7435690f4149595e63ae48287b87b442928d3d95615e7b27da2ad17241467a6da2a39287b33c27c7b6699e9b27a4f5494d952136cd2a64a8caae220914fb442a6922a5a2cf1326486399b0f2bc9a52882a4b0f689ec4946493a50d24f626b570e24a9ee3e345514b53e4b4a11524f91a8567cac2bc3fa1c9f6687167a6cab8a9a586319229271669736d878cd4f885085286a66767aae0ef7)
(k 9 16 0x2b48ca3afd0fd66a42d511d7e9aa972429693f27e8547d5a4751f4b49fd0c45a7e96a3e7b7e846a7f430b1334bf8ca127b6ab1c5f926559fe354932acff11a414bf33692711626a93e7f956951fab94b8b1c7c829626f116bf0b18f8934b4de2152d132429a258a4d7f171aa58824a6b42916935f8a92342b4675f99a7113f52cae52cce958faac2e65a06f2fec6939292d8fbfd8f0718e218ce4587b22cfe27483b1c8692a7e88b56b248c8a11c4957eb3411b0583833b3446c15fab90716695a4a8cd2a67a1c44e916bf0e2cd8cb552610aa70ad41d62335aa9313d6a8f92c4d53393b1f16a46852b35f26a94341c4d9526758c444454e25c8b19a5c8b92e99d26444d53f54b1aa7ea75090fd9ea6b638fd4c7e93f17558d62671fa83a763e15ac9232255facd132335fab90be3892ad549ced5619a58c443352719162235fa2c55a2848296266c454e19b110cd7cbf4ad49d0e2e1aaa1192569fc335fa5688b6aa4c335fa2854e31c9d8557eb35267b7f85a9f22d4f7110f938909274f61a466be47b33838888c15724aad5170712517ed108b5f99b194e8a110245c656a2049322c345168725552d567c3c7fa5a51c928bf43e86ff568a5c7ca48b91c6db0f27c5484b96b514fd1c1c5a20e292b44b95484150b492a29ac959a2545ca841350a4a4e3495ab3e0ef7))
(br 131
(k 9 16 0x3c89168a7c4294213b1f42656424588c5354f22c612a919e68a74ee3342e59af917258aa466b44cf0f0de3453e334d127cd6434d12822766a3e4d19cc7e1e192854b45c92d64cf48698a254c55cac412a38a15f268b3666970cd369225a864db4429aac5878436783696ac516a142cd19ac931cd53e2da84b144258a4952d5ccad520a54b952b90714295154d2e2148f16d9a9c552c511e0c6854fb25f2f712d318798692d68833a5b4b8b862863425928f21267c340c68f648ff0c68f62be447c5c254a90f72b9c5921c41c6ae8f62a7d0a18af9344a5c5d420f92c4794249acb66643cae1e5094b63e1d4a57bae43a8794a90a3dc410ea5aae42b5f286c24e242552c922e6885cac4a594187aaf1f3c8aba1f7552e1227c4fbe5eec53ba8c68868b34b93187cb34b9469523e435cd50f2d47c93e6883cd052aa3628b11ee9f45c2a57262c343160a518753159ad1a690d254cd3453a45c3e96a43d4b9a98a93c343e9125c86b172f71e4a362be449e0a62b448792534522a964abc3161e414a3ab86a9f4892b4c5254719381c6a284d242935187a144fcb4ae2149f2925450a19a7188c3c7c9622c47919b2d42bfe6612558d5c20cb52b4d1469534b19a1e5052dacd4d892a5b4b54b245d448d956d4c4f20f284dd5462634b4b60a292596727942446cb59a718f8951c44a9921ec7738c7c0ee71b6a4a256930f0929e4629ab3142a7c08d2a5627d92a324949562abdeec7)
(k 9 15 0x8ccfc6696221458a4a0713cd2e871f56b1c52df252d096385c98f010c746a6b1f18f199c93345c6498af90a63b98a56a66c792a8c6398a9e8c518aaf688c718ad18f819d8e62a151f14e146f9344a4a3a84b1e3f435684ea8c1e4a9628cf64a1454866a6c773458e286c75683b95ac70f24eb45471f0c54a8a3688b954a84172629de1a3152a638b15489918aa368abe4a19f3b28663862abda3010d157c944d52510951b158e315f24953d54929505392bb3d68c7daa19a5698ac70a95c99a27f3d62be42c58e668a95c8a931c4a95a6a9cc970954b9528f62cac4a8cd254ad3158e18ab154c96230f0956497247d8a31e3231498a3e8cb1d5a21ecd19a5c8a362a7c62be42bca35c90f62aa43e8e21c59a1dd1931546234c556b1e4a2e456b1ca907d7c838d053d54b14628c52b58e2e4c57cc945c8a53349eb15f24cd394fd8f1988864be4a921256b1c3e622272f91533f84b142a4c5878ad1575487963b16132b18a256c94a8ad315f21dc62c7d8f310a96291515b1163c95aaf7))))))))))
(br 102
(br 121
(br 104
(br 123
(k 8 12 0x27c9b0b6428c788acc26c5993ea916259cb6229704fcdc524b63f90b46d37255884dc9491852a7e6f115e824a94fd12d9ba37111fe94a372559a8431cf6948a524cb3094acd26528fd4f96c7f81674b529fe527b8985cc96160f73f09f35a1627d37331529ba5263cb622bf13e4d90b4fd2626e63cc44acf7295289b9eca526e8da6c929119b9373fe929f5e85b1fc9ba369b12644506c75888911f7f98f4907b52ca56612eb31225251146a1623f317ea7d7305)
(k 9 15 0x26cfb2522953abf0fb5b8a15985b9533f55a2c2f4b139a5247c5893ef544d3a2a4bd2fcb37f8a955a5c1f6995f83da6a7aa0abf9482957ea91059fadd56a322212d54c051112659c2d7e1eaff12b54c442665b0b558a52c4889eaab7d877a16a52c48594642d5620d629982b1c5f83bd6efb2ac5984dd7a445729f829f60937fc744993f1355cfd16088cfe26475117d94b1113dcfd7eb923e1723693f1320b1f9faad4609327e6e7fafc1cd1f44d119b9febd0899e57aab226194958ea224c44c67f1f12b4c67f1182ae52e45c45d0b49a227da0ab92a4b310b45d262aeb1cdc256573f88aad8efd0971055ea1683085a22a14157a8b9b91125d7211e8b4a4b90a545972fb5b85bca420c5b22e0a24df6b951888a5cfb13e49ae441c95c452e1324fa0c5ca4e0a25a1f8aea37dac58e20e8ea3c8e85f26e6d2bcfc2661683a7c8294a83941282b794888d044fc1572a311d2349f20a935c8f51330558a5c257112f9414750b3784ac44f54fb1d572703d552a380851a3c59a7e2229452adc5c8892f488ae5169f1629b28c529722e51ab382885ac45ea2c5e93726e9199d629b0894152358a8c89a6eaca5254acd4222c2657a58a6c1122f8f72d27f1113f2fbd562a30891fea545946b77d84453eb92cc3f5662653ebd080a5b392a54a0a99f93977c06aa4049bc45ea2660ab14b94f0a980a7c588992a47fca58aa11257e836c0672414fd5caf423491c742bd0446a9446c144a91a4e4bec59f92329505152c5478859ec9727e3db15054fc44918b3a78639e4a911191a653e11b294e5fef51664f894a9b0112214a9990c2e5a2655927f2982899a5cb3a0c7d571b))
(br 100
(br 144
(k 9 15 0xab1fe2acff7ec547f9361f67b7e8af77c147f8af89b5422b3f7d83fd46b749cd589a541faaf42cea0b7898b12bddf1b146ff4283be36fd44d0b146ff5a82ad163fcb142d668511b3fd0b1464595f1359b554246c598a322c45c6d6eff0bf2d4ab4b91b14657598ef3dc248da270b4acf44166e8d8b11670b6393731d1b26a9791bb2c245589b59b548da270b4a9132ac89cdc4d9de85c6cd550cc40ee5ecfd5644c7da0b3f5791b10542d26c72bd6633ca32dc282b77fcfc1fe9faacb34596551c4d2a1fc414ff6782fcfd564f44edfe7720b2b59a2c559aa3f4a97fa8c51936679671b07b9f9566a87b8dabd432516e9791b3da162a449c5bcfd5625c5ba8dfe1fa7796f3d2249b8d98e85b285d0b3408af25ca344bf459849cf685cf52a2cb1b16eff31d1246d36855a84e89d328b13e93f44d843491b274f63bcc758d3418d3f328ff275122dd0b5f9368582863a364fdfeb309526e36cf10b968952748228d062751b579ee4a1de9b136b527e25e3eab142bf12e3bcf63be46af13d4d8a326d6216c4595f5f508ef2fc9b4aacdab01)
(br 128
(k 8 12 0x48c988a32d65a2ae473f3bc1ea6d998d5948998d55190b2c58ef52f6631727e4ce2e8f81434b8bb56520ab8fcfe4afd282246ab07b505573f5e85595e2adea652f62e1729727e91abdde07b84cfc216931ed6255cc43ed463d9572341d8f271fea78558b531cf62adfa5baf47a96e2bca1225fab31eaa99f8a3045cf4caaf0da579232245190b559b4ca4f5fef513692a62bd8b8b52a4b70ae9fabc5889693a57579ec31cf6214f52a444a8516578f526296a2436cf52eb3092af4af7e8a0cb53d5a84b56a5e95e890af46a7a9799a6ddf1b)
(br 152
(k 8 12 0x3dd0912e5fae4948cf45adc3dcae49cf6425aa4ce16ab1f62dcab4590b14645b56661f6a30509ea8b6aaae4e156a11561b56ef58dc5c84962254f51ea4dc6d6eef27e5593f9485ca5ca36a8a127e971723d5aaa38492911a85ae4ab7b842d4242cef7a9b636b322a0ff099f845caf0942e662dc97117370ae3da169baae4e1ea4ca445988f42d566d1de5ba17338daf425471848498ae951aa1447ba7a7e5f9c44c92b0b5588dbd4354a34490946dea8d20e24cf58494b1ea8d85a556624c49a2485a2a13720daa8184a36f55884ae123be16931097787b85af572c7)
(k 9 14 0x7fa549392b8d8448af59c5dfa2bc57b1c2cd631f0af63a930712618e932aabda884bacc49b1d632b8aae42bdfa2f58e216ab2cd2a10b45d26af0f649daaa35c8a90f685af417a578dacc9697a42ec2952768f90b5eae52216628d9f1b2564dc54518ab63c1c838c759c2ce220ec72cd4915e7783dced8e59a042cd0738aa563250c7838c78584bcacc71feb31533f216ef27e5995c2cca348a263646c2a67eff0a323d522e28d3ed021533f48b1e2af502f4ef31cf631d0b59c6e4a14b49d3f50c4c2cd3f50c6c5594242c5e95f1b59c95fa44cfb1fe3fcbd2ce3e2f44ab1df7491662fe7e63c941173f7f97a49c99a4f4963bd62b41046dfab35a9aa11b5994157bf64a09aacdee8112d839aa92a452a3f4f72264ae2a931ee8dc7c3f566639deaf5c82cdde122b382c6c2a28d4092b48a83157a8f746c1faaf469ab1712b8a93f3f51b9292f7a91525d076aaa44b85d4955e495466a92b4d6364d5ee49492c5505355fab30ab9fb1b598fd57bbd43290b30971fd66bd409152cc83cd5170971fd662fc7f4acac4a51b59bbc9a844e36b342885afc85acc4ad667f4acf5422ae23cbf63cac2cd166392eef0818ba0e25cb32364f64e7b77abc7ea6a8b867a2c7ea5e5625505167410ee95cd5dea11321de9a9ec4bc2d024f5355085992eefa0af57248c6ac1c8daf491a36b306aaccf645851aa4b38dcfc4b847aa4a19b87f25ce222c971fd2b2b1362c4815186d9b8a31463fa852a455071566d38c5c30855953370ab93a0c9ba829540883589172ac4bad44ba0e25697d462aa911e838f64bac4e2c726e2cca19483dc9d8e162971627b0b52c67ab38dbbdeb09))))
(br 128
(br 144
(k 9 15 0x123558b77d8b70ff46cee4d9eab38291f32c27cc627e7ef55ace48296e559272dc9b3f4d55aca49e8ca7a8ef4da5a1c49b558329372518ea57d87d09dae73f4199457a367726c639564b93f31cab3b9ea4dd260a09727cb28314a9b5aac45f9567f87f1668b09b91abdaa0af7dc6cd517f370ef7f8b32bc3dafdab49348ff1665e97e9509f7e9364f6365453d7fad49fbd61216afd17e4596677b5652a109b27d7a3d56213eaf216bd2c65a13777ac445a3657a942c50af5508930a232adc46c4bb1d6226d7a17aaf2dd2b6508b5e851916655b95e15e6563a95f6144651fe63d94274ff5195e42d8ea55f8ef19e8b116730b733d16398fd2dcaf29057a6d7a56c58a8dde33d163bcb72c44d96ebd398b1116b716e4daf4af1b0a52c5deff04b9476d9c885cf5fa8116223a85a2c42d5e7b52b1d6a0f67d9173f0b32bcf72915e5b97a4fa745196a5896eff2171b82a2418efb2ac7eafd4a929ea29459aac6397a14a4fa24c77fafc33cab4a89f0e2b17aa5e5a1363fd7f253d5420528ff589c65a5b1024fa845f8a525d1b4d88da6c67a2cc744af45949f9c8a492eb138bd56aa9)
(br 119
(k 8 13 0x26f1d4945a949475f6d514b4fa5d3123b3f1725ab3c638af3d842a72529aaaf25c9f65929172285aafb51c8c5993627b17093a668b4fe6f1d5a899c75f6fd17a28d3331d524a4ff1124d8b12f5eb375093f1124bccd1719f275ac242c4a95195b4cd5e1339caf499abc5e96254bd42453328cc754cb52e22cb31523d6129b1464955257653230cf2cd532d5095510926d2e5985ec25134109f5c8bd216133d0a5dc47f97b611674154cb4448af28e7e2a48117a895992f4ecbd6786b15e7aa8cada6e47395a853d4a67aa42c5464da842babc578a94daf5f71b)
(k 9 14 0x4cc1529f4b95f2323efd083aa5572726e898a32be4625223aa16acbd1f7eacc5f95650d6a4b62691857ae4b78d88923e4f4898dad4286368faac44afdfa48c55c6c3ecf61f6b94589713e5096a8b9b848a5c8b12e57916b58d87155c9c3ed722e5564466e2acfb8dbf57a1ac4dd6a8b3ec368ee83aac5a85ead51625caa9b462a8cb555c242526b22d6a5f8bf559f6fd07aa8d1a2bdf633ca32cd4215e5094c2ce82775585994c94a728909f9cbd56b1b54cfc2fcfb7e8b109f5c87b58a0ca5a5c4a4f627cbd45ad49cbec24d8a38952ab938fb25caaad4ab057a256afd1f627d6a55b142bc7755aa63642c2bcbd55997231eaaa8fb0ae328eeab9f8b1216ab988659563dd3e47272166290b14655b15620ca82af5722ac7aa5cb354c6eba06292aa955997230b597bf4549627d84fb14a093ea95587b294f50e30711665816e3aa53da256b27a4b1c4fd1631d5622c9b52cb313f458a3a5a256a18f4b0af44ccc2f58e2a5573f5f9392246acfdf61fa2245ebd666a111231d6628cab27307224b697ab3a5ad41eb3325e3d6534b51883913335790b2ad8ebf0a13d54626c6aca55e63c8e122253f156638cb525aa4e5492f67e156d598bec6397a4f8f51aafb5184e6aa6515f3d15ef555c8e4e2bcbd3d45893e7a89f5e8b9112f5112bd5a8ab2cc4ea6c88bf5433702a5628f27e222c4b33144faa5ea11eb127d7a314a92b6999662cd468d1aa99a7a9ca6d5f2303694a8f88844a6d7a1125757bee3717)))
(br 132
(br 80
(k 9 16 0xbf46c58c8413f37588654555628d7f1707ecbd3f4b891b3d4648dee27ccf8dacc82ac22167f3f53527e93c166e25636bd17a8b8ab33cee243290c545cdc98a6a90c6d124b52f4842bc7f5997a4144fd2d162a63627caf55cfec246d3708da7d6b210ab32c5c4b89fa5d6a13f5acdcfebd0fea0a5a234fd27e7f9bace7a2f49327d0b0f79aa424dcb99f9ec1ee7e1fb354fdee4fd46ab5fc4c1ff2d8a96a4b47fc8d6617b4b17a27d6a8b15262aae7e2ac93a3a91ae43dca465916ff9a84fad455abc52d56a313628caf55997338bc1c2fcab8b95224f211462f5173f4192925290a2eab059cc6471b4a88b27d2113e8d9173f0fe2f517179bbd417a5acdcb94f94b4dd6611e4fbf5563fc5ca629f26ecf16a57d9633e6e19e8126d7e7f9989f1161054fa2d9f372ae4e0da1b5feab2cc3d937369169f11626c4fcd4c5829054d4c5152b59bb3e3648c3887b4aafc9d0955fca45997e2ce46ff2468285b0b69faba6627e6296741415faab08298aab9f8b6a364627afd598c5116b567cdc4c838c8e2a0daab62a0a27d6a20ab37eae5ee0a99ba7c9513e0d2711ed9eb527e7f93eb327e9993a26ca942c85a64194733fc44fd9b92f27ccf8d9febd13e59a367fac4938e2858934ccb55484fc15fab94bcacb0a424ae6a25cb32c48daf6822573f4cc5997a9d0f559ca428e9665a56ff968a327eb1a96a4a5d0b14b948af2534b15e45cfec3130b933c5acfd2f2b0a69ec9733c4ccc573278282c6632717a2e43fc9cf622d129f26c5a8b545b3c4f84320d9e0f5a0c9d7a26cf55881ed9e49d84b99619591d4a596655ca5c4b90b15ccf8dace6eef)
(br 92
(k 8 12 0xaf1aa9a8bd32e2632e0e33cc795a5c1de6a8b9351ef3748e7e29e9facd1726a4aaf66245e0e1fa1b49799a3c7ea66ff1415e99631523506229f95aac33c8941cef4084aaac22e2e4dd8e25dde99658b0a7b3f45d070ab4784bd05234f89767cae22b50f789a5612f2b45c8588d3f47195b1d2645d07579412833528298c557a41d2b42c42d8e7b45495ad622bf1494083f6933f599495e95732c4467e28e92b304bc4d277eaf465a1649d262467b42d7ec7988ab2fc85a5c3d99e49d3542d2e9f0894f96625eb31029f4bbf433c6b4f996b507b4c8992c52e2167b4f85996cbf1272a94946899524e29749b1e564a424d4657c4c4558e19649d5d2f2b01ec9757a06aa12e9998c9ddf05)
(k 9 17 0xbf046cd285bbc2bdde571968190ad4519215a8958639572b3d96115e63c8490a0c5bcdd12b5156088b1d6a7b2ae56bf9f888ad488afe0e146bf2bc6595eab0712432b63961485119bad6469510b5b851a7cbd31d7e0969bc9f63aac638d531d46bf4acc428cc75f8ef31ccb1074a90763c456a28d111473122c444f69f20e13ecb98b1d56c50ef8289f5b888a6220e43055e84cd36af2423562ea35f92b0db1748556252b0a041c455d26568bc4415c81948ef8d957215abd45596a24e711ab13a08d51ab2d2d64211d20e8d55c8c5fcde2220e4f99f1120e4453e67afc89a6e91a0eab629214a4812ac949214a696bf0890ab939c52129b114bcdc8592b90cb40ae9b5f8a326d6a26d7a4691b4f9aa27c7111a4fc452155c8deaa904daf4a58cb7f8cb9bbbd6a46c8ab1cd517a77a43059884c4daab14641d56a90895abbc0f6b52ac4f95665c8e560db052ae6248cab83b1d8a095b55525992742d8e27cb326ea4aa6469709f25e6e8d85b4dc832cc38a5d8f051364f92e11ea92f49f3be360f69f25d8eb5093d258e8b828cfa3287d204bb551e53e20f1747aadeab1)))
(br 136
(br 92
(k 8 13 0xf7246a0c9c549373c8b7456833320afd1fa15646d5cb53f5eeb304153e55a464e5b8fb13f057e9234dc33e2afb2823edfa3ee36246fb8ad84505565f9f7255490548c24aa955bdc8f89722e6efd26e989239ec6d673f15216afb458bd27c27e0a9309f829f68b7e9150cf7da2e6627eab4149f8b567cdc5aa6e82a5e4e3144a95225d3eb51564b9662d53e67cdc5993e315564bc14a79474fc7b67bee372b23649d1b919152631b7dc5c9b8cb4ad2746cf791893cc427dee93c1c4b92622a934fcae0a4fd4f08d58c54fd7d895a62fd10224d1a54c557ec7)
(k 9 15 0x5ea6e17a795587963c942ac46b1c2d4979fc844f98e2355727a48bd1572746c9ba0a8db1cf2f511b8b82956d95a63391565a9ef4963b1426f3f4a83d516b525c26e9545aae4e3d45a956c50fb4b49f5596a958d827f2d558a32bd7e236cf4fc67a47495aa545f9560832fe7e9f8289f95c7b27e67a2c8da7d6af5908629277aad4bf24e254f53153e58aac235314a84faacb5629237ac6e2e0bf9289f4a9277acdc25deb1b5e8b12acbf0a4abdf64fc83abc83a7d5648d075a92142c98bf57e9510648d075a84b4ee5f0f69f55895cfd310f6f75fb158e9911d558ab6392b1a455c756a256ab3ec3dd7f37468b3a08b331c9f89563bec9fa4e2833f7b92d5055e4ccc70b39fd0447cb4e21473f49cf731c4565aa0abd2aab04dcab9690ccf999337b8a326e55ccc18556c727e2ad8ef74a933266f7216c738afe4a12b9192d42d4a83aac958f733e92b5055cfdeebf6284fe364fe429724e2bd2113f2755a372327e0af99aac5791e9fb1e2a4fe36fb7aaa4918f79992d22e5622c1ec8b3f9fabd11633df6a99f8af48457ccd273dc939ee525fa7913f90a64a09f61668d4a857ccd273dc5f963b0cfe4a7a90720e36cfd8aa95592b45c95a5c8b0fe2d5253d5520f6971661532b4fa2dfb3f09325e5632c329ec7aa5d3e1494f99f2b13f4f99ef545c9c5456617a54aae7ef79b9370b39fcac59b2c33cbf2be424fcaf26e9fbdd667b0bf54891abe2e2bcf759a365222e9b42c8bb1419f3725d3e1eaaf27e2e9089b27d7a9915e45d8a235672927e679377aaa636a1))
(k 9 14 0x679564b9ab2d25263956b51562fdfe63bec7f96a17e579f6ab3fe2a26d2b3fdaaa10a4a3eb3a08b3969150639ff2d4aa94cf7d89b156af15ecf14657a36b3508af23e89a16ab217614dcff14a2ccfa38b1d7f252968aa7e48e364549717f3f0998dcbdf6f518e5193628cc726df63fc54cfd5621654cb4fb0ab9f967053e83fd1b7798e28d1b2bcc752a2afb051bbe36146ef7fad49fc15122368910b4153e1371b77a64578ab8289fbbdff495093f089578a39fc5c548a99fbfc25caf31c31d064bcfe922ac632933f4cc15eab120e0a34cbbc22d22bd09f5e89f49b1e0a3ee3648cbf055cfe4ab331c4fd6642d8f057b87baccbd0915e851cd4ef2f6c213abd2163289795a4d8f0509332ca38b8afa7e67a2c975e899a4c99b2c50a8dde12ebd63bec28d2a24ca14f97a42c4eaf58ebf8a8bd166778caa10a14f91542d7a42d8ebf0a132dde4550b46d7a63bec5192b2f4ef938a31464baccbd22695a3e9f9f90b63823692b331def057e9354fd1731c63c94ef23e0a362aad431b41c5998e41c45956b5257151425f92b55c9423eab95b5552f702a5431545d7e285179bbf408d48c6e6a5b84b95e8d4bdfa2bc579472714657bf5de245312569363c1652b9))))))
(br 101
(br 124
(k 9 15 0x1465d95ef513e57ae4488a331dfe8590b18e29a9125a45a6576ff90829696ff7e90716e5e96257bbe6625e7f832a461699ac447a66858917fa95ee2ecaf18f0b0915d90b48d290e26aced8eff0a528ce22ccbb31cb91c52221d62ef15e2cc7faed225cbf40c7a1a668724e5e2e431532c785818d22a52644ad43438c74cac5fef746c649897221c9f8388aa032f77859b5459b1c6aa2a8fae6161fb3b22b2f2670713f1326649bdc17a657b9aa25e9912315638f75cc2e321325ecbcef1765797a5c9666385cc55de6f052a3ec7859de87102639aa10262a17095ca7e46970fd4263e109102431e53f4f858fd47c3793f338393347d092129694b4cd3f071ea8ca4247e5a84820495338bf171fa84a5a7712162a7e96ff51862c8d3312da9a6e8b896c7d06485579194f1113ca2b37466670b18a205fa8a8c5466423151523321a588bcf45cd045cc6667135791926657cdc628a58cc7c84a5b0720e809ea29b3b123153f438cb632ff6384082da6647dfa81226919ea629522247daa8a88ad052d858951feb34adfab922663a5647c4ccfd40c4e82c51662cc579fe59d2e261fa48bfe564d448a9428b1667197baac44d462dcab9982332f45a5aff5d896ac47faac50e028c98aa5638b12048c9ea991194caad5e15e638d5162c7a385352244b1dff1915e638ab13355b1d2225a99b1d62f515626a4ee32a1bfc49bbd4608958d351157ae62afb)
(br 92
(br 119
(k 8 14 0xfd11546d42ff11259a2a91c140898bc55f646c3684baf66715858fb7e88ba571524648d8b2711549a16f782cc48fa2e15e7b2729f9188ebedfa25cbd10eb50635351216e8998bec4091e4b90e25d3f238dc04126714065e2f499858b0c54c504cc2c9f24d2e8acac25caaace82475154a6c22f65a6550859994588de892628a89f4bcac3faae63c2e0a1ff6107385a5c97a17315ac2497a763de16146d5147052d47ea4e7b2164f8fd49a5e9a42c2dc634793e4bd4c48905639fa930937da8c7d96a1b5ab339885ec2c85a4c7f9f6a328e25e5e12ebd85cce2a2bc6397621def0b13e5785d9ef2f25e2866aff10f0b4ecdb1b5987fd2c4b95f630af31cf64153f271fe4066627c8785c6e4719)
(br 99
(k 8 13 0xb38fc2c3153e1014c55529a7e163fc94c1d1b2309f838fd3dcb34542c62b3b26a8ac8dfe27c4c9155557a4fc2d2e22a9ac2c2c49f8a89da528ba7566ff18a8b8b1456929ac1d1b190a327e4609346c662a2749359849acdee13ab11fe3d8de992469f838970e63792e990405029729a7c9b8de25f2b4ba4e1705041c8c919ee0e28691c2445c65fe48caf23e9785ad4479fe42d1744485a2e235ff194c82fa1c8310e9d132af23244a3c7fa8d62fb)
(k 9 14 0x10b21683c9c20e8b82bf483c6c829422ac972862683c247f84491a3a8daaf858891d4589426d848a11fe83a46371912310b8aa4d4248d6a0969ce0e505ef1f3fd5624e84a8483c14424ff26707509571fe83bf60a8b1052128ccce161fb1924e8dc443f60a4cc2626974fcac11f8ccee0e091d5e32bb7f90b958a5c1c5dbfd0b9a84fabd1f2af2f2561ab192ae5dcd647072464ad76ff42e12415194ac4f96e55c4d0b1195dbfdfa3fc25ca12c4de41cff43897285054f88591983c7cff55cd636284465137f9050fe7ea8497a5e569304bbf6a67faadeeb320e44d158c88fc4dfa233073ec48e16839fc8c88ca0e9f7e94f4bc95a6a9f85a5e662dc9310689a4654e0e9f03da469f8592383a8422a9f5089f839f68b2169781fc2d265583fc8c24e6288a030b0fe8ca6280a23134fa5e4e27cfb10e4793ea1166369538390b39aac8c89f7e84fd4e16978d84ae2a93126465fe85acc4988ccae1697091838915990b4baadeebd21216a10ea113eab51c242ac9f51bf69616a55a8c44a0e8b22aaf9990b15f3710796aac519074c93141cb355ad480c1427d462b62d4a3b6c1cce54431db55f230898088f2ee6210740a1c2c502ab51bee36414b53ec5aa0a5588b162a37dcc47dc542055e2ad1e4fc8e4f17)))
(br 88
(br 132
(k 8 14 0xa30ff5daf47f9467bacc7ba66ef15d4c533979fe3fe46c71ee2cc24c833693ac7236478a37fa24518bb5e94d28dde28d664e54d639963249cf742c519ee85a368913f231ee63a36b37a8ef10b3688f0f29991b1d8b050ff4483dd1b44a9c3dd1b44a6d7a4545788f46d363fd4689778918c6890f636831cc51262a658eb509b838b544889cdcff26e8dabd3e46c41e32f711e7faec4de1641d37919fe7f5e83f9febb07f859fef710e31c6d664153728c466a69ba374d05d94705466a63de6e8dcc428e367fc54a99fe9ba36b377a8415ea13687b27a808658c98a6d0c5464daa34f83692383c6c8c9eaf75e893a17011073c8ff38c6483bd44983cc8d074cb158e27431a14f70ff4eb1d66ab)
(k 9 14 0x20a55c9d1b237171eeb310b41cf5938a13d63624e9bc5455c947d96a55bd5eebd046d24938f6839e5ea25683ce4995258ac70a12d4ab2eea61e49d246af8b90522efb1176ac8dde10791ce485ad49c94983aac4e64685a2efb63823d6b390c5828a7ce5563ec38a1662ce47da26bac7044beeb248c2f6aa2cd23aec143198a1b4af31502fb9cc5c98a7228df6136b591bbe370111b36a668b93520d4613a7faec42e628a95327e4654e0f1b16a5592b8a8ab83bdd7a13546bfc7fa8c2248d369462ad231b08d9b4919789155850956499b49aa45fef7598ff0f6479febb216af0af4789327d3a6ac9c23caf9196621cff51c6c3293a4cd1547966498832cc9346c4cd269d85bddde127050a39ee46fb057d4d564fc1c8290b2269a42e620deab27c389133583862a148d10e711f64393e3ed468923e460de3fd0e8d2ad671b0ef488599651a106ef32893216525fe77a34919f68f38846c2cff0ff5195efb44c542cc456867b07982a4e5e2cc4bd4e6f21c7792f37a4e162be41acdfe23663262839e556f763c645596a10aaf8c89da371913d6a9421471b31d6b2312329441aed3a1673b1464e9332363c15de18e892ac31e6244cb4638af2ae723bcc74cc8c20caf808c76291b448bb262c74cc145295e0834ecbcb33bd7626457ad4ab63c66161de4faaf23043c8d7a24c9d778f54aca116f4188550c6566bb1ea959565a89cc0646038a0e4627566bb16aa58cb1c5993d1564f912294bb43c66471b7f844a8cbb112af11227576bd01dd26bb4ea361ed5eef13a107199188bcc48cc8cbe2649d3d89c994591c4c507143c654a4b51b22eaf44b1df721))
(br 80
(k 9 14 0x3f53313f2746c9189f85897a2df7211eeb32163f50b99892c2c55c1e4e42e3613397957497baf499a4e8dc5c4a411707a9c9c94c6d7a52c7d90b44a531b0654f54a23c9f918af2f513278b89b0af52a46829a47e9ab29136296163edfa8990890a375915e5ea47292527e9298da6c8d95e46c8db556a49d1b5ea25df01051d0518d4a29532bb7f84c94ab50ff52aecaf8b91b1078d899bf62e3541ab4d4568efd08355c2e42af4f87b92e45a949390b8d9ee99216243233d831c6cd54fabc859fe46c48490cb506ff5289da668b1217f9b47fc5526bb7790742c5dbfcb1a16ef1aa27ad5898a52ee16126bb7fc844f9463fd7657bf437837a2d4a16a5195d07438974f8872167f9cd571b10e8592d7f836cbcef3fd260e75325646e6aff55bdd663f47da0e21c9f42c932752f3307b4e91e0d28314b97c54fd7faec1f72f3bcf63bd264f957271f6779231f72f4388723d56116919672f0571766f4586347d4dfe1cc9716677a1e16194a9a0e4f5537fa2d3f1b059d05562cdfe22b434cc8aa4cb4a22b397836acd2b16649bbe162a2ab9fb0512f3dad4598ab31836a66489c4fd49a96a6f75ec643fd170a34ce2a4bbbd761de7faec415fef759891891ad41fe46bb95a541fe8b28d6a5d86357c5c216975d844c5c25ce70b3fd6aef4c8416a68dacc8283f98b1326659bbe6e14c6320a31ace36af4f8919078b8f795a54454da3da0e9f10b39895bfdeeb35584de1642d2e42cef2167f3f5661fe46135919fcfd83a54919fe3fdde98a33150ff5d92f4adee264a9bf63222ebb0ef4793a55c9e63050f74d8c67787f91843bbc39a6e2e1ee4b8ff3710f1b858a8a9a350638cd4c8da0e46d673d7fad57b09)
(br 128
(k 9 14 0x16a55c9c2cd6a1198399d5627d2f1b1567d84faae1611942cdea527c5a90b4baf48f93eab216464b37fd7636c7083c666605f23df6a548e4e2532314a295239cbee37170b38b88ca4d1727e4e1f68ca944fa5c5a92eb316a2d4975ec8e36ef236948ef969294b556294ab157234a56a294c52d418e65529a5f620cff2ac2ae4ac710b63a5c176ff2ad1b1f6c75289f62d3418eab529ea2ad6ab307b638f55e863c2d564fc8e332122e7790b6390512182c6cc74f9052367ebec3fc9d7dc847da3620cfb57bbd6e2bcc715e8dc142be368d21677a5d663fc578fd10ed5518fd18c9995c8da3ab71273196e37b5517171027f9391ff218d91b6aacc7fa360c6529f71b5b91749c1b50e8c8819cc6daaef0ff42cf6438ff1671742c94a728122f492468b9fe85c854ac75a8c709f8dc14938a529e3624ea763bec598b73fd1663885b1c2ba171b5381cd2377c6c85b1d36b51de3bd0e4988dbbe163bc77c6c24e16c74fa5d7a89)
(k 8 13 0x46c8dc5c83a1642dea216b57b84c52397a16b525e36bd21622cbb25f1b12aaf7dc84828972ad4a2baa9bdd6a4dc92c8cf725b0710b3ba0efb4a91b4b4fb1570716a55bdd8ac71761ff2363885bd57a48c5d97a63cc42bcbb48e429888cc8d8e6f16e1fcc75ea0e0a042ce3196391942ddebb1deaf11282a3220a8cc2deabd4b85195e9507b41d5e242c54ba7c8390b989053563207b3cc8d0725d8ac755897a4628dff6108b83c5c83a4648c91c1d8a3fd0b41cb0c8e32c725e7fbbc41d234a8ef45dea8111791917292c7629177ac443fd0b44c859ff5b4490b4b8c5464f591c842aea68b8c791863c8cf60e3230c744c5daa06f63c8c5dc4c8ba86ef286f79787b9231cd7695236bd0978dbbca9a8654e324a8ee25e7b1b5362d74d55512c785cc56b09))))))
(br 125
(br 81
(br 99
(k 8 13 0x27f15121ad91199c3c2fcaf2b8af3bd4e4fd1546ca7901344c52e67f1143c8c214891f28ca3d622e4892140559fa368958bd5922147c87168cb4628c538c447c8a74493f2fbd51a1f2a52647aa228d1924cb557e1125c95c388cabb43c5c8ca4a8a8a949642233150a592c8676404b911a43aa48088728e7b0d73b8c891a4b2162ac65a232f9044a763dcfe327cac41531599b25eaff147939434ce1e40454c642c4f954bfe5a4847fc6413b3968a330f9d8c527e9693fa4c648cc041c6328090f62be41c52ac94286898a264a94acfc295a22674914a4bd3d8a264a94ac3c688951f2714c952bf888973444e54310333878bf93be41c52ac913b3585557cff99aa5ea1194e92ad108d628c57c815e7e8523632b11a24aa647ab255eab)
(br 124
(k 8 12 0x930689eb2f5890e43d1715e345624d57f2f499151dc953d56e9d057a1f2f3d9114390f2bc535178a94b4acb56e4ec88c5c58a6a2c53587cbd26b91158b857c567e15e42c1c3162f399394323a96c1d11090c467e8b9cc314d13d6be9da2f3987aac406925252d0ab98bd62e3bc64a1632224204d24cd3f8893b49ae62a4b4b946448902f54449da230187b540b18ccfc8ca765e9c85ca32933d62a4ec9cbd6421564ca544c952bf2664cd4342a96b70d52d94b11287d0d26b91ea28749287013bac65aff)
(br 104
(k 8 12 0x91c5426562438af45c296332f49a74549fa9a88aaa457c644ed334b61e242c54567f1111e18b214567e18a778789aa2b193155f395890711554ccc315321631554cfec2ab1624bd39878af23a8ba4dfa1174996f4b4a855c3cfd9a9312972f16e49c9e0a21d1708157aac4ce2216c690b6b1968951de8ba255eb727e49d6e49c889fb3f9d89cc7488ac62e938aae45291a1129c99477a85624fcef1054843bcd53f3bd632f3d89514a7aa448c8d28522e892356e2e4969eaa929ea3a7f611427a91757cd44467e27f11a388d0be8f8bac5571b)
(k 9 15 0x7ac6c559fe6a8ff25ad587851cc6ff28eab8dc646487fa37011ea91a763fcb9354b1a38a13d54f192365c9aa3551b58c450e354232979dae425cc511ab18cbfd2640511222d50d58ccd41c4938ca021f4c518a92a2a7188ac5573f25e12f64a2d6e1533f19218a954c8b5324a7ab653aa50e112a7c05193d5315bcbe36284b123a3d9629914226b3f43d1b2dd2ac92369a90f8e83e98b3f58aa55614d44adc44d155bb2429ab7449424c8465133b214a164a2c458933d67e0c958cfe4a2652d48ca50a149cfe5e48c7acfe36a97fc84588955b841d928ac74b15589314b4396e20298a25272f20e8aa631d09ca264eb15c919404292b19c8b192c85fe22a2c5ea5ccc414ea1648a5224225eaa958c8457c044c4a5978992a51a202a958c4636163490b17aa2a0a7368bef58d8939fd73310b1285531927a989318e8879fa6d9d88914f27a4c0458972284b954c45ab170b724dfe28445d431b27e5093f28692ff5883fc9d22e8ab5692b109faedfe3fd1b589352c526266872c5aaa18c843d6e9d12f5890e8b8892a56f1b10e46d175896ed50a5cbd4a5b93f588a928636ff808a1099a7e8989a2a8ba4c47531508b75792f21eb796c04354f64554951d33438b757851d0e3db54b79693f22ca949c6572ef))))
(br 73
(br 126
(k 8 12 0x132bb2a42259245da2af0bd2a61e2a5ee5d8894448ea328bb455e068ccddeaf4fc688cf54bdec28f15211701344c913f90a222833f80aa57a1fc8b5b911112c90815e8cf4fd524853f3bd1744c043bd174492e9f88b9de8911ea98ab455f3702a6f75ec654209b4ac453227e67a2c8aaf59222c459158babc54e32f712ea9a0250833d058a9acfd522bc57c9c628a99acfda2ab1de46552d517619489579110679fb3c894592b4a961404898cf8acc49f9ee4ec97a773f45c65de4943567e4049167a2b1919e8a92b1ab199fc45521254cea64055197c645862b1107925f3f4b92725f3f45cc57a2bc448f69511b352969fc1449d3f558ef4fd1757c55a2b9)
(k 9 14 0x1331622bd5264973271533be322a6bd45cef80c3c2f4cf7796233d525cbdc43d9219ef71df0f8c8bb0ff50a2c3be169b90f4fea74307fa961667116399ee423447ca3248ae417a689b468a74b98cbdc07325d42bd8c84bac5f30f0af4085d9c47d15e4bb453a0f59f97e4fd8a970c6294e21433f4b58abb7fc865e9922e979430732ae863e455a658a2ad53219f8ab0af55d0c57cbc7ca6e26467be5568515f2a67e8f998af0f947ac445c8bdf5f28518a2bd02132af4a83d5f30b26d7a0f2f53149f8b18ba3d53370528f6994a81ed62791ea995e8a525c8f54880cb4af1195788162a143d9190bb8cbd51eb17cd4c5e9522f562b98787aac49985cb3e5e2e4509565cc64979627aaa67e2a43d65e99c66a6bd2662947b456162049fa3cb997b45ef111f26885cb462e276423fc589175593b215d8cf1f2ff0f94eaec7f8cf3e53a7f1deaf0d13f95e2bccf3fd1622c23da253572af77c56662bc8ca621fcaf7c87cabda2b90bd649a2274ab7ca142e5a2173177c97657ac64e445011932112b08958c5e2a4454b67aa413a918c8c99085cb3e022a4a9a92b988af444a2aef07929a9d2d95e13af5162c515e5e8ab31a16ba1564ea6c54d2a3fcc6850c53687f3b8c6b12a89d15eb111e4ea15def987adc878b98891524e1cc9f9629787c642c61e2329711999b3c7aac67f115490f21e7bac433e66939157ba1eb97793327e16e8b99ae429c53c665e13255cc50185c9c2e52246455bd6828892713b1980c3df2d5))
(br 65
(k 9 15 0xbd3be1f010c78abd45293f49d0f5e85d95ebd15eb133dde48d8f190ef0cf87af43dcf6c78c8a518e7b21e5db3e421a22c4b52a4d18cbdc1773f5e8b17c8bb68c3c3fc9d33d2e23268bfd772197a64344f94c97a2e47b89fbe5768f43818aa56889b2e57aaf3d89923243d325caf48795e5cbe59e34499be4548a968cfc57822d32c52a67f213dc5483c9727b5e8a521715688cf14a42848c85eb5d08f5d99e817cc3d563dc266a94783dd528f91a1c578f91538c9ee1eab63c44142ab2be32888b927e2c47199a4e19f5387c645c867ae55387c457a13a873fcaf24e23caf9995387aada22ac558cfa9c3df22bcf70be5784eac499b24f9344deab266ff63c1c5395e3dc971195a952c74bd0e484d121e57af45eae61612eb52ecaf3bc2bd923248980af457ae59e33c19ec945cfcaf0a14467e1ad5ea90f24051942d524fc80abd92057a9c6572bd1075490764b1c9391e17663c561e4d42fb1e7e2171523a85c1c7b57b4556fd0f57b93343e324448c8b188aae7e09921ccf50c6487c047bac5de2e41732d5dc3df222a8caa4b11ef2323219254963198abfc2f8f5378f587aad8ed51fe0ef2d7c8991e52d68a4e484d11aa968aaf90a9969a24452d155f27f0ee2a4226025caf44b54ad123a3d51197a422a65af9a999c354b6ef878992a64caf4ef077c3d273c8ab266ff3565af90997f8671e45f1226d55b45763444bdff211a2355de3fc7fb44f93be2a222a52aca4a4a152a58093d14b014491568bfe43331f22f4d13e5563e4bd5c907344f947c9d1625464af42428980992ef1124e54ad1087d4da22c445666d177a3c3e5211f28a8eb331ad523e4a9295a2ab0d14a8f91f28a8da3f512d145ae55eb7)
(br 57
(br 85
(k 9 14 0x2bd8f1943c286b11fea99ee7f211172f602162bd8c85e92a7b2326d33d921eb311631915e7ab442555e16262cfcbb508bb7a84aa844aabca9bd5a3214cc6c2c48cc3caf3699e0ce12a81a1c3df20d190a2e7cabc468a1a365f589f33f24a8c92e50df30f23a2870f7cb3d3231c67c6cf70cfa1a324858b3f1434ae163dc122bd344f98c8d18595ea70f3dc442ee7e6384a952c9464d18d891a7ec77b911256f9474cf2324adf24ae235387831deac90969c58f190589c5521ea0fce35363c447a8f5444e2d12a6f999c1c43d9288864a0288c6c88c3e2e1431921e678b92c67f1154858953110c987bd58e0b9888917ac3df2d527e6790a3dc9992b7bafc58cf7a4c3c909011a319486c62e6633f508a1142c90cf8bc042859245d3f54c844a92e4dd3f2e4f61ed32d1579532322e5a31525c4fd733115387850c64c92e67e7b5e9331539ba2eaf12e8ac3c2647b4298e214c7ac88531e633f0d554b3e22fd)
(k 9 13 0x88a6422ea17e85ca2efd5e88ba85aabf1724456a649151ef1146c97bf57aa71fa2f49990a2e0fd5e9ec83890a24f69985abc222975a921222324b95ebf41fab91fac95ec6d4e2432d2362a697c65fabd17e5ac45522148ca2290a64908b98887b80bf55ecf0af64863ad4919f2af4c8fd1f2995e85494ec719229d631b318bd1623dd7a8f14e3e56250921344f957898d4cf9237235ea6458b54de18eb521eb118e77abc87a42889fabd1de053cc6361f2a787d4d7b2f0ef8d888af448b44ef31def233d832464a6636bd080a145ebf5923e5214cabc5e899a36bd4789524abd222c54c9aaa967a6c11937a3d423f5a27c89b1428523d622e4b13e5aa254c72167fb44889ea2bd722e58e688c72f4d1919446386f859fe5f172688d1378953d4b95a88dc5c545ef0b242ff509b48b9fe4465e90be53213af916a7ca644e89957ae59ebb))
(br 49
(br 93
(k 7 11 0x17aa12c48c97258933689f2ab1112f5a22ad425cbf44054a46cff222cf5091b58888a32a12c483be556850bd5299e2adf22ada258adc19f398b9625c87aa44b97cb542e450bbc96b1cbd8c87fcbc55a36b19091b17c9710e558ff4be6707688b92dc8daa7171621a297a9aae222f4f52327a9113d4f22565b0f0ab4a98a50cff7ac85f21ead51a263bdc3fe5f210bd8c9178889b6891990c6e4699)
(k 9 16 0x19e8f19ed543c1c63217b2333d11549332c5de48da26abdc344ef58867c657a1df2333cb616a262f52f54f530ef5ac8cce15223ca95e8bd77c8c2a57acf4bc6c237473dcbf3be464b464a02b52a4a78bb1c678571f2a733ec615c324b95ea9c242a9968a988b3e36236c90a1246f58c88f88aa4162850fd41ea6918c84790b532c622bd7b90f1117b9119fc8c87888aa4f96ad8c33e223f434468ac68e67c451e3e496b44889c47cbd60f3304fce290c44f554911162f56886888558c64a90f6b95ec6d2e43d231fa464f56a84d94f0f88d8c139add4e1e14f119f8997fc6c4b9533e52250c589931b1927cc1d0a1f47f9dc244e3114c871232526028515248bd5ab3363aac8b9152e44456ad567890c4517558b57f8b72ac5b8fe2854ed5938465114cad47fa949f9feab17a88a9d8e16a63bfc4462e7fa9c2d54245e225957acf8d92f1aa44572cf7b87ec5c143018b8cf8ca2218e5599efd18e55a66433f20e4462e2227aa9c8897aab9f88897a2d5eab70b7295212d6225ea9e5e242f52f4c729dfe2e4465224656a90a8429c712e6324b53d15c979b602bd67c6c4bccf8d88daac508712e57acf8c8ab88bdea635455c848b93521556fd0bd5b95645cab2ddab271fe17b473fd5617a68cbd475bc6c1537ec6496a7f115ebde261ab074bc68a4263bfc11ebd509113256a2048f35552284711428f5cb3c7f8d53e51e1ff0717a689f28f9daac9d95f779214451b9788aaf4857f8b94447fa5ed13e60e1727ccb47c9195caf424a71255522a5731167ade668b))
(br 41
(br 85
(k 9 14 0x454f91f2c7b1c3c4290214288aa6362355e111909fb3f16a286431b45b3c31cf9428a12f4f9488589a27ca747ca34ee2371749c7c8b96acfd162f44748d36b44f947aec33e7e33d5e1ac2d52154b3e362569fc6438c444fe324fe22bd7b87fc2c24b193e899628bf4fce2f763c8c9f8bd7b93f27e7bd4e360f93ba2f430f9879ef531aa47cfd7607e9aa7caeebf27242484b55dcfc232fd5ebdd171319e0f28f34423d4223da223df2775d91118a10ec533e2223deaa92a64467e479fed1232428f9344b983887889fabd4b89927e8f11e23d921e48558858a3d72bd20e1dc5c9ea8f88be454c7ecfd1ed1578509a2494e2771420e321688cf648bd5c9074fc47622cf549f361081508d113f679fe71404ee4848eb4488a2af9579644659e4fe3627ed17e87fb44f9838679c4a16acd4509927ca151612e3f2a67f9dc8889fb15620e3077c84dc1d92851493b95e2be7788a64526328089b888a97ab558f33)
(k 9 14 0x15e5707babe5e7f9ec2e4d53fe66216b52958e870a97ea367b8b9578c90d51c55235543191327ec84f90bd508d5548f91023aaa5731199b3c4797245c9695f139388aae444b54689fe5ca646a8d17f8f934480ad51ea50f94ecd2324f9404ee2257a9d1013451e1d4995cabe66b708127443d0ec7858bd31c438c73db45ee43c8c8d554bdc54d7b1b6792133cc70d5549de638c768bdc8b98e1eebd778a9242bd67c6e461162658eb51de45af45e88daf5de6f0d12d48d9aaa92f49e4bd160fd46cb64baf5de264d548d8e8713a1a31108947af516112bd344f922aef57adc64838a22a108ccbd16c95e89d23cd55484eaf4af7c9decf99a6c8d8d58a8d57c8993554a26c50a94bd0d13e4fe45a64344c73e5326a9be161428b099779a25e89d7ca3c264d54b8ef479bdfe264b112231532f909947b456e1f299102266421329b5ea844085aa653345ae59ebb))
(k 9 14 0xaf266c7099355de293113458ef708b9de995783daf4af63c6c4d826e92284b18c9f2bd0a15eb3d1e274346c28f22eb908723e22c722268a321eb1731cbd438c74dc6d3231c479364cbe5aabb0fd2bcae26690a645cbf4d52361a27cae51b4cabcde27e355eea11425c8fd484a16497aa726e5ca5eaf3d8325197788aae4ff6893724aff908979157faf5f3332422634d7c8af688bd2bc1a34d3f55e1bd7a895c9313e5ab2711146531979017f8a9abcff688ff9092f77c6d6e3fc3f435a652e354fecf162355f268adc6a9325b8b73f885a6468add1607ed4e32bd0bd509b4778995eb3c88be51e335d93f1dc689ec9727ef70d63f4d52dceebb06b1ee7e2a4d13bc6c3e4d5938fd9f9213f5273dcf63e56e3fe368b05e9a31b3d857aa4f9152409623e5764449ac65eebd478549a31b19e5ebdc2de664fccf8dabcee2dc8f28e485ff1b17e57c9c938d13e6664451b24eb79093349c2955219c7b68cfdfb650c95e95e88ad41fb194457af7458cd5713)))))))
(br 133
(br 89
(br 106
(k 9 13 0x1572627c9df151318fbf4ab8a14650197c841d4972d5723f5215092122a96a4275648b9284408b580c24549921ec378c93dc4c8ca954321a5abc91848632975891912eb516b2d5caec0b584c051242444cb4ab58844c65524c48ca4a8092b212328088d7a91f3d52b093f592c7111548bb2bd720dab11d44d5218ca1d2e4251924a8c9eaa92e55647d3b1118caa4468ef4595e4c4ef4bae56a157355c50144480a32b53f454a332150898bd490abc4584dd8eef142af3dcec2f921778a12355e3d47a94280abcdf171ea428972163eab64c6c3d6124944e86d4b97652c6425b558c8a720deb0958844cb49719c9d2bc49aa4a550896aa433b24a115264c942a54a2bd4319908f50f54b956b124a4b6327aaa44665a57a847cae6222ab190f9325199dc8445d5f252364847b0b93a9bd5f3d11a12e77465625c85121c8dced1744ce6030f)
(br 91
(k 7 12 0x244d108d68973051525c8a0a2c45a347f85f19e3e9168aac1ecab4884d95685122f50fd29d12465254c477bd522bd398ff276429eaef45b24688c9425fe554d112a82c25725553a09126d931b038a4d521927c95d8cdd480a3268c6d22ab2028ea74ce20b0946c58a6c559113d5522a5391532d68a3495a4a214bd444f52347ab263654c3d686a9a0e5a91274e70f)
(k 9 15 0x9ea241b43790e55c854a1de410ab38897779b5631909f25c9eaac8d1564b91ab19c89f2349706752aac368ab20ac4a18c8a127c529bd130112143d5721ef55888720a8ba7cab50c244f91a232a5232a1234ded11194c5de808ef2bc8ba7ed61370127280a62f515e284973793e65d573d26b247b9098790f1a220df2f79b9193e4465091fc3d5643c87a4c87aad8e2c4a1484909a29f162848a58caae3626eaf15e5a9563457ec705fbe496a72d19b8bf63956f70d1485422bd6a27d571b0b1639092bd72688673dd092028cb1eba172af425022e53916a469435d14b193d446b46370f3dc443fcb95d95e2e41ff3b8ca2271639234b44a8af5c9553889f98b2455a0ad10c758922509a20c737d4ce24d446b4421dfe379c5731926225dfe4f8af8bc0636143192264ab244697e41b444452af91396889f28463b463244d9248d2d465f2850f95c98e3f855d454b18f2d5f9c5ef070af445522ac9aa5624c8745c7ba1eab9e8bb3dc5ec6e62a184840c3c24d1f3390aab22455cc5f22f45a88bc261e8110987aac2d50f448ab54c6c2957e2bd6a2ad52c78089141444952bf1ee8d952a11f211646c6d52ab68857cdc8d95f0510184880a4d5f0f0bd2367baae6e4260a42511879c57245d2146c9e93d9a92ba0a42a12569ea6a45455cd5f223e4ad265e9c672b90b94090f3891b07154942ab2f68290c944ee3a46e7a21e8dc5e4a47d2f90c0592fd)))
(br 73
(br 106
(k 8 12 0x4244b857a2e2b1905fcc572848939ef3164919324ab25c112b18c89788c3d532b192465522fc97b244c9431945c845f8f54655e21eb7232bb17687afd0e1730f4643dcbb22dfe4c5193d9273dd0f95afd3222c6715e5c8b98cd5c5d85c9561f4308b21e578bf534691f2bd0f2b8bf2bd0f22add56f908c99321579ee24280abc8ca42226021e5f2b787bbc64844afc25e895891f55b266210f2ad63090ab98b242be5a4389155be5ea534bf32450d92ab8083eac438aa42427c91c5592e7338a6422a6d588b154a2632c7)
(br 91
(k 8 12 0x2c4d10ef87ae4172bf45868bf47eae55e4052112a7aaa48ca4280af4398735cbbe1e891092e5375f9de3f9763449d1a245ae45f8beab93cc453d729b9562e57e879091925ccc62e32454c66422671943c57a1eb97785cabc2bd73052fc7f95eab68c542e5332bc9b9014c4fe274b93d64e2249d2e55ebd6489d5f92b1dc1e656870f53ba56990bf80a32445397a8953d4ee3fc9d2e656bd2024053a4f52d5cc5c1e4e6272a6c053a5cbbe1e2e4d14052712b7faec214d63691612d28d35398babc5c8717a8244969c5eb170717aa0277aec3d56f9)
(k 9 14 0x638bf68bdc2e4815e98e77c3d21142908af31c7f98ef768a945d98e3d4d10f6bf31e4e20a1ed7ed17bcc42fce23e8bf688af1def743e6e04ba8577190bb25e42bf2122c5f290c3dfe22477a5d313444b97e87be57217f210bf4b5f2b912b90a0ad114b2518a689722e5924257f311ee4250f3c99214a895f88929c712e52f1963cbc0f2a125c3d532f9878f743d3125ca517e2a43ca12bd87cac2fdeed10995890f25d7a578995fbe66e25cf922a2fcbd3e64e2a6bd3e61e7b5c884a32bd0aef90d111633be4ae995585ca329721257aac7aa02404589947c9c4952e6b20aea53e6a6294809ea46501528952e4f67918a5ca5e9b0f07b9eda227d72232969eea524a98a6e8c9ed32bf63c445d95e112af648bb2be1e344a910f5388b3dc9ac25422853ebd14a45cbd34542bf192205f288a0268abe6e1f30f1427c9a2bf7f879424991424447fc858a80aa4c923e8ab4433a624ac959c4298ce8122298a658a1fe8b19caf68be55622268c54974c44ae2a2ae6a98be44b8d14ae6226a98d55f2991318290543e560c94f97f2726aaf22280c3d7a6890f7c9ed72445090c943e7288ae45fb4490a22445217c9113e57268c7c64c949ba1e32449e82bf4494a4bd2f0104cb44b9828892e4449ee995fcc58efd)))
(br 85
(br 137
(k 8 12 0x3e6ae5341c5ba2a83afc80899192b790842bf4b77cbfc888fd1415358b113d8f983925354809f307107b295d5ebf45a475a6a83115fc9c8ca5a8f8ff18a9f7ea0e970fd688fd4464e354fd8b88b838f916f211f2fd7faec3e5aa3e6ae354f98a89ac1d1113d7c8969f29968d5c88a02b59393545c55d6ef99993545c62be45c9524c9f2d17e83d92d4cc44fd0fa4c899458464f68b509234ab5422c955489534532b790abc849078c8bf0a17ea0e9f959533f48cc457a2671917262a62fd3542147b4fc45f2f7)
(br 65
(k 8 13 0x2e48c8a1245ea79879ec4c64e87adc88a629cc1c928b998bf42bd156a9317e9270b95789f7bb24579ef1983cd47f8b747d5e8789924a8c8ee4595ea9528939fe8b192af7e9094645f916995dc842964e8793349c2bcf70f888bb06d45c9c8a88aaa642af0ef0f5b85d85ba2c6793cc5fa3f44595f332662bea72783b44879ee23e1ea68d4e1e5733a863dc2a9030f3d8bb2bcf70b93d4aaa1c3daa1118795f1f7e8a921ebb23e8cabc2ee4e4f52d4e5434ce1e770bf939fe8b5b8989eaa9c9c91a5a8cbde0ef9)
(br 57
(k 9 14 0x4947ba1f192333512588b1c2548b27d538db445e85dc65423455e87a232104cc44b987cac7aa32908c748487cae224852b31daa0c588a125cc7c8fc05fa9711b8b8f7099639ef110d125a7ac5d331b1ee2f5119bbf53e24296a12c706d5e89968c6e3f310b1284c91e53e3d4556369f4ad2131c579214648cabc9cbd636d14c895484d107ac24b987cac7b90a95a420f71b68a7c8c9a257a3e50e1ec78884851187cac43e56a921e0fa4ac263ec76ac8c285925c8792a457ae5a2172bd2a43d4b948b456e172af285aa05cd355987cae231507a972989fa9f6488b0a12149a9f8c864bde564c447ce2a9c65114058e47c8c93380abe2e2629c9b496ccc7aa4488973153f5a30704aa161e1ecae50c2ba647b9ed3e0d15eaaf0f4c418b1126ad187c7dfa1118ca02405eb0f21e63c7c4a97280abdaa2ec8fa664ce6eaf1ea8b9013b8d12e4ab0f5b8af3f60ef9)
(k 9 15 0x8f9fe7745c8ba0e2e4bd345fe8b1217c9175faec2f46287780aa49cb454a2f4a9222d18a89d2148d26462899388996897255222817cc3c1a26abe5078f90732483c048098af942880bf5075e90716248b55ea29483a744b4e22953192a64ee264870f69f88b1c4c9aa095439ead56395e2149915ed545888b1c8b29e6b12e4fa6e364542f602689f28b3dc24f017ad545ec644f98e45aaa4acf93c9a32d101464f93788535abe0e2bc444bd5f8d157a2d6e20268a947e9aa1dd6ef920e1fa6aae5f2f71f21f2853baec21c48bd5aa4c88ca030729480be50ac70a1429073e5fe2646d1aa4c56f1541d7e8b0e20f9445ea7d9ba024ac88be4bd5ca5ca73307b689ee13e68bd44fa163627cbd0cef909f3592b3e4d131cce992422bd7a43df21324dc3da21434ab44af2fd8e24af7095639e4d14f9ee221353e4d14fc9c2e47c9e53ef715e8fa5a8895b93b1e0e2647aa4464a0215e37d4df243e56950f2a92221327d57a3ec76a8d5103111110ce4bbd5322e4a16aaa42ce95a1e2283af487b44404fa445720a14453242935ee9f17a1f2c50ffaba3f191932517e7fa1e8fc050a4951f202629a29f1521ed32bf88b1ca723))))
(br 93
(k 9 14 0x18e779ec852223be32a1119638bf4652d839faf91a2778d131c63a1e223e41ed42d131e0eb11067e8f92c441b450a2d489a5c4ea0c3dd1b8ca12a13daf443d8e8b9625c8bf43c49d215fa1e95246404f587a440de20cf68d57ae5f2d510545a2e295de5e9f2106ef588469ccff68adc3bd0f2fcf6172ef31c2fd2d98b443de32f9378bf43c6a9732d21e37a6c5a9425fa2c97999214c5071ea838952e4ef98ad49598e778af3bcb520e77a869631cef0ef50cc4f937c64639a2959de3460e29cb92a6a198c14639de9589514e3892a797cc3ce63fcd50a15787b779ff4b2129085cbbe327c92d415a26f2224e9197f972971aa4b857be4d13d89d3543dae490bfd16bf898979fe8b07aa330fa99febd2422e553988ff83b449692d87897bfcd53dca99ab0f8cbe417a87b44f54e9191f32d7fbbd0617f31236a99febd1fe6a8ff1ead5278f5446a6f90ff2786fa9b444e92d285726a84a97287142731ea7b7fcac429195e89b4ad4343ca9a8650cf6bf88b1e4699)
(k 9 15 0x10722c972bd0910557bf41e488a4aaf4c8b10fd84af492abcf70f1ee2f66643cf6099c05de7cc3d6e45c4c6124051264af45b97af97e8f74243e5ee344f94ae1f1108b3dc975e8991ed5efd4083da7c3daf47ba1e21e7b3ca6427d6a2655e21f5315f331ec3da7d7afd22a7e8ef22a7cabe663e44c99240512bd0f94565a454f93cb461eb739cdc3e5ee0ef64877b255f331de5e9432f54d267013d5f30f5ba74378a1324b54f8ef22e77cdc345173bd4b0f1de9799825d7b0f0954cabc6895e9f17a648672bd32ef91917142648ef5aa642656a3bd3145592bd15e1deb50ef5aa84909a2af4c9bc2bda243d7a192bd779ec3685a9426d4c8af1e4485625ea845eb242866a90ad4f69f192808c99088922a98b257a2d4bd24499262c9779052628d68adce71b1235a8b52f5925f84f9cdfa1127caf44fb244f9cd0a2d4a51f244af426280c1d6a4050548d5e24707202fd5eb24f626262ad43dd2d68911388889ee4abf1375a8f987888cc5075fccc4693164919223315a83455e7b879cc3e4d1429252d4237313db257a464465253d87b5fb455e23499afc5752ab588c8d32c72122a6427c9157787aaa47abbc9795209796c65010978ca85deb50c977adc4a8a12dd16bf998c946464a3291c845a87a9bd93171235885887350c6444a47015a899cc49748d92ef8d8f97b91924a808992a633212028ac5c22aa18c9231424cc66422432380bbc409ea8ca02f9579191eac9132464f540592af043a3e779c6321ec8780ad4324879984295e9991afd8ed5)))))
(br 137
(br 85
(br 123
(k 9 12 0xc541cd53f47eacc495524c9ab29127959294c66a4d450aa5318384acd450aa5aa2cdfac92922f64e22aa15493d4b58a29298a5457b1499a1ea19a89aa54a96a9311524c4b350d04a4a624c543357ec24282714de664dd165245cbf438aa5660e2a95ec44aba361f4910da8aa85fa244b1236a19a8324b1429494d48b50c1ca494950bf45293f4297258c45662bc284afa3a3c50c6c5794307282475414995e454c550bf450462964b19fc4552244b116252a2a166b142c6c2a69aa2d4254d220e33558c1c54d1e3d90a4fcb558c442868e88aa624452aa4a1a0bf57b19232879193155e4657a4d53131487a6648c650a13d46a5452c649b8b60b69fab91999b16222127115248ad33d0abc259248cc49e9314f51a4c64eb96a8888838ce81a49412fe6295088a36929e846b5662b90bf1962298a82c528217a715290a2228562c65faf9)
(br 126
(k 9 15 0x99142c900aea1649733f45acc10b0109f99516a164972bd0a1405928783eafcb329682a926624c9117e7fa2e96444af9b94b2124595f3315f3faa899282a91764595e8162be452d2743d51049d7d473f338548554cafc99bfc828917c93254cfd160daa92655ed102ce7b216493f41cb3848a962859c457208b8daccbd48602324256551952622e2b550991e4a9205264285f95f3745b15f211a82ae4a93e43e58a82a65a23111a23284a8490a644549095ca750b251606746c8b50b24464ce8d93f46d2eb95988ca02c90f28482bb25165da845792eb95e8809d4909418cc54585418ca43251072cd422ab195cb5488a4214249d4e324ae82c55488f94228636672362e67ea311a4caec2a44f9f89928ea95f846d2519153417fa2c22d521ed424cabda25d1662457a445522a43d953094a8958f7112a58a2f4459665eb24504ee25d7aa98093116667a63492631f19eaf19e19f1b59c4572b50b940899689333c83aa0501848889f4a940431532d18d8c921242c446887b5caf49f85f3166646d072b86d1ed4ea14585c9a33f173091214c99285152648c98d9214c6131f21299a362151f4867f115185483c8793dcdd7311153012024a98a0f66b5ca04454aea10f60eb054cb455e9f)
(br 141
(k 8 14 0xd14851f1aa59b3c8ca560f69155da2214c526642ff09745488942cf2421dca18cbfd0115e2333550c1d5241c479626d21e579ec5c8a9244b18ca5d7a3244bae480aa42c4a1429162152e12eff33d2319598508b74891a4cc1457c1c82a32a0bfda25d05ecc592888bd064a82a39faa60214151a673f0da67cad35067a866b0f8484b602a90955ba02c927a9aa1ea094162c264365084a645bb2496a232b4a85b19f1112a41ccf5ca0277548912a4b110719254cfd1f01192955e8c92a4889aab9088ae51a429231959ad4889158c8c5105464c5509b61251c8890b3f80901345197f862a8454a32bd8391123262a145c92162a652e41c84a0254e333f13d41d1984cd441532d14855e1922e6124b633350fa548a92658a8cc848c89982b45469f)
(br 135
(k 7 11 0x59c0480c8480be44c88d264bad10bd2cc84aa682908a92ce027cd3464921344ba17b29346464a42669294b460b2510128442be59e33d5e2a5334b87710af91653bb45464fc94a127ccac2c57a7c8a4d95a2775dc1c80849c645b5988cc255248df2d5)
(k 9 14 0x27eb94649f891abb44464d15bbfc0a95fb45465d84cd728ca2cbb5e9351626a97a4fc649991951b455f0708b2bd728c845af51f2bda21464592257ae5aaf91a23d8bb0f65893ea3928a6cfc3256e0b12867f4d8cb560215e315019fd945b94162c442a55e116c998864ade020faaf8cb55f3211f22d67e45ca907d21464a82778fbe5465d89faf51719f213e55e13748d322474954a544685dc8d2a28e0aa1046952b59f87cabca3ab85196e952568b99eb599ae43e6ae2569733c9bbe666243654b49bcf67ec58882153f4b0c55aa2c22b35a5923ab91945c58cd56aaf27e5eaec6793557aae4d52d9fa8c3b8775d8f927d1627d2e13f353e4588ca5ec5d5f338388524c90a62809724f877444a75acfc3e85bb24a94a8bf47d3355c47cee49cfd72a312abb07cadca94d572486020b13699e9f2a632af6ac24596628a8f621467c64d1808d1829f20b9988e22d6430907124682909a298be69a2f4cf325191694c946d1928d11a2464e35d1a32d0429469f0dab18b9192e57a2644cda44fd62a368c145a9234a90516ab916ab2a5662152bf12e67cad8b0914a3142bc58a8d8a9fa6868abc42a2c68c8c8f90b41b2be6220935f895d959331111a488b2569598ae4908b10d6539eccf4f9531929288a430129215ea4d05115c8b2b24326cb0904aa8e12b998921057a35735d4f6024445c94d3eabe32f96a83e51e4453ea315e1f28f2bca9a7d466b4cc5e8b1689f291aec28d524f8af7cb3e0f27)))))
(br 93
(k 9 15 0x7ca6447972fd17e5a95e96b543453215ef911ab36ac8c4a5ee34484a1f2b15e2f61287ace0e49c93862bdd27a9a047c8f749c466c33f5ea3c93ae6220af5c8bf2352af9057a3572b36a929404f91a27c9de464d121ef93be760de8d11b46b4484bbe0ab121e21305465de48df2236fd0e24ec3da299202264b58c891c6446602b5119809f30f38909779192331b7eaf65e7b08387868c3c68c651a28d7e132d121ef91621069968c650a2e4992c65a4657a1a223e32b111947af4948f748e3248e429950877859a16331b091af63246e4248da27ca6426497af6326889da64bd7cbf42e5667cb54de4048cb5443d197ca4268a644c96677ac45c9632d037ace328090f1fa6ac65f211990a65a2850ef8c919344ef58919344878ef9688b7ea37214ca84f6ff1095f8b94642e52f0977840afdf22fc5cc15a20e2d13e5090c57cc3d322e50f1a22cc77c85158cbfc465fef792884c14849ef2922e5e9f28f2127bae622424849f30f119425428f1ee46499688bf465f2ff1a2778ef3462a4c5193452e43d197c8f725e9dc3c204cf0559ae5fa1015cacc2057280be51904abe53210257932f95cafdaa930f743d2a232bd232b3202222a38cbe52217b191f4126bf7ca553222f0746c49e528dc448887f20e8da356612347c1d7a77c2446c9d525113d82ba35461153dd1e23e36715e8b54951b77c65420a15ac24fd20e7ba6280a227ea5421e778395ef916a232a18d9faef046a8426aa12d6965261e7b8388ca4dfa12d46a55aab35cb3c7c9a235506264b1236265fed182820d7b012c48098a4abe457a3620c7b7fb461e2f44798a4452a992c56ab7)
(br 81
(br 141
(k 8 13 0x9f1de152b5325059fadc9f9decf1a233c9f2cc4fa14af8c85488c9ed66cf5084ca7c808449ac7b8488154b3d6a116b715211a6b59b3c9f64d2c7785cad490b25054f84fc64284b18cbbc5356a64c85fe1425493f191664fb248c859a256a2844fa259321142ef6796c2c5a224299242c91edfe4452d089649118c92f41c90a02ff96d348c8ff96a649a8b9315a3054f89f112224a18caa48cbbc7792d13f1954b159e9726a8c935688b323262953217f8b3344779a2891dc778c9909a27b5b850c644d54309233012322861246602a90c94a88150a3212a7b44c859f0f)
(br 69
(k 8 12 0xd11f4712bcc52cc354af3fd6e2a4b92653e830f62e5fe1deb949a84808a1848816880b72f77a4c5b93e835cc147f8f62a44250288ae53e264a95bad45ca2e0f95cabd261125cabd6e2247ea2e45df2b94f93320c2e5fa5bd2dfec9042513336a890ccdfe2047ea1264ae42974790bfcf6112c93447f89d354b9ad8d145cff99cb46a973114f8404d29d354b913a3e4c96a9275cd6c484f94e8c96a9091a5115cd1c113014e9111a572225aa7fccd6e0b98b8b9688d18ac1445572fd2421962f0922aff0896a897a2f275c89d212b9132d59891542497a2f2740be526bf)
(k 9 14 0x12325ad50b97e9172127c8892e4a9919d5aa9f0911094b566892a4a16ab3c7f85ca0aff4f8ff8ba4c27c6aadccf5a9330b745e0e7ecfd9211e4e8b72229f5ccfc27d722e5a3278282d5aa346232791884c147eb24b508d4f89f6496e9d0f93456f291929288fa7c937eae40cf84acd1a13e67c25015a89f64b548c97232642325faffa59ac838c926b197f84fe32ff5485fadda234458c648cb55f22fc8cb542fdaaf91196a8bf92bfe42192b922eb52323e592af0d56791948464be5ff4b1422246b1dd92105325726aadc2ce3220592cf418cf3fd2f3f7e8d13e4b70d5548d52e5f268cfc419012048367acc3b86a9facf5996e1f3b0bf3bc2fcf949cbe124248c8b984bbc579295f8d513ab18cbe64e28294a6a97be4d1878d13e521246979df0905fb56129088098a9eabdf21730577c9c5f8bfa38f942413b0997cb5322742ccef3465eb98289d3559f3f12d80a5284a420d544cf44e8b733daa94c044f64e7e96eb97c9de3bc829fb2f252b768c3eb609716e62afdff211922c632689f2354ff3e6424145c9f268c6442a6a7cb24977ecfc081a4b24b9149429fb014656619e6acd4fd0ee4bc65f24bcb73f5a30f9d9270b567c2464c94fd04d5093e566cf8396e9d0f93456e1a2b777ca4344b39184fd2d68afd6e17e5a9d4849fa99247054f9deb9091c257e3f4265925fc253e4842dd19a6a5267c24fd59867c3c57a34c90ee8493b9f95ebf7c8f977b542dc49c54fd7c87784ca7e32d5192fd90bfe967b)))
(k 9 16 0x7b212485096a8a5a6ea1324bf7ea4c22446ae60a274d12427eaa57e2127eb549095253bfd92b720e25e8113f33a5eb927c41cd641d16ff7ea5c8485c94b849ee0e324d1116142449a27b9ba04277373dae5fa4ec6488d5c9427b0c949a2c4694248d7245cfc465f246464be64211a8cae4a984d2daaaf19e257412027ca128107ccecceb933cff7e8934ac7f890921ab9014f51933cec426572f4992f6796daa224934ad6e0d5539262dcfd142d56785cc1c7cb54fe3f4d557dec3f52629c935b88ca74a1678b9202949724a5aaa12926a9733f20e9d0955e92650c24fe33c9199ed557d2c33d022bc57ceccf5c9fe4ec4653aff142cf6a96cf70f1024dd290cb193d94b0f69f02853b4b3db3e0e1025cb3c95916232f9324f6ff7ebdc7e82b94f19234648c953bf66e0b97ea9e1e2ae9d9ec82868a14d52f632485926f08ca14de29c5363294bdcf70f031c650a977f8851aa18d0aaf1928c8b6974f891224469123b9c45788d2256a202236330f50b54849928516a4888d15eb55c90f1c443e128d3bc579122a2a5a8e9aaa6f72226748c65422443bd428513e5093546abd927b678c920a4853b214bd64a2d6f1b))))
(br 141
(br 89
(br 131
(k 9 14 0x64cc4988b12a67e18eb19ac6410b3b2f632d10ab25a9d97ab10a3e047fd5d3b9a8a99fa863223254a8454aac43e7248d0f948f78c855add528d68851a0458a143995e1c5468d21e7e946a10ae27e8e4d63e45d2b08b3567a441aaa10e2a3438a14687106767a84f548aa5932512350854dea92a4428cc7928577ad84679c416e915e9237a8a350ca4585ea50c243793e8f85b8e2912d4a367cc592951464696e494e243c46cb5a20ff4eec33509131d1a7e96f05153559356796f0f26b239488f942b50b733ea70f48e124ec4d56acf22f2d48e623fd3b12e3549f2c55747142284d5494da35552689255ed4c4595e5d99e2e2cf5854227d466a8a3976ff47c50b3ce3358cae416a4899c9731d561bcb747e1e1054598e6f272977f8974f85aa2d9e1395491aaaa0a1536d16246a463287aac87adc82a7c0854896a63aac978c84bce60aff9f828cbdaab2419d9e2355f230bd9cc162f01)
(br 119
(k 8 13 0x22f091465789d9b4af87c044d4d55c93b588731bccf548911faa92b867c7c588a97e88580cecf53695f1917a2c4d5378d520221632b14388cac46ac053e970cf8ca1233d192a4428855e85b2148fa5aa36789cc7daa8980847d02a30892be02d55cad43fc67aa64235652354a910a4a5aa8915294bd60245cbd27ccf8483f47eaecf73dcbc7bc8c54d0a6aa7c4f8f6214de4ed5513f4d368d52bbfc4d4f61ecda405aacf8ca842d8958484f52a5b80a1e1b4911230f7a84f5ff1909f2863245deb0929a25c9f9ec044059f1d13eaf4289fa829d8af9e93d2489f30894a7b0f31c879ed57c0857cf643012821b6324653d809194f642ff6a8a92444b93e6d2028ea144a6025563292af44fabc4d91914e2bc94ca47cf7429012ab196aa85fac9)
(br 127
(k 9 15 0xd12e4849aa4a42b9761568d53c25faa14b41aa4b956a990a1264909485424a5415c90568c7c548b75c8ab12246ca4b911aa968842947512dcfd146a925b2110f5e85796cad93250d554a526886aaa487add2964bd43b912688f51ea84992852767ac5cd14689092f2d43c449427ac8d521212da1ec92ad6f0108d2ac978f8a92c453a45ea25cab32455ac4d1428bb29c5353f175355399ed50d12aea9cd5ee5d95353a154234458952215a33b14642a845894223552f50d14287b27c6fc5c043b89f28d122ecaea6a5b4686f2ad16b9208912c46a946a9344488a335552b51012da3e28dea5eb2438837a2daa4d49a9532351a84ae17a23676b12a451855bdcbb2c50aa11a22c50a1532112e55a4455ac446b463e2c57a54ca316e6aaa5ea0ab9e89d9575146a1458a8d42a70978f8c97a9424949cd7427d46a9d3468957c58a55d6e73d428896ac04469aa588a325cd227c8d1bcab1466aa5e3e5e8a72eca350ae4db19)
(k 9 14 0x4042c48d3b95f5b1254051a57aec4491aa70a52f48d8087e91b0142880bd5aa4242a5ead5919bc325097a9438082f602fd1fa8085ac0632bb094a84d1405fa2ba9a95e892528d8ca9e5e7b053d76322f4a17e93d495199aa463262e14f1917a8ca43012b653bd4888d57ac5c7ac8c8c8fd2431980cecda8710a6a90110b09a1a6a29c4050b1f4ee3256c24632849731f13d88c5c8ccedfa2c4d50b11f8853788d2c4d59dc7c4290e354fd2362ea736a3aab09155895245922e4d149464883010892a6022a446d65396890164bd6b6048ae55753156d12522f45ca46766d8f911192bd11af51eb1724268a32809217acec2167a8c8852448932602192671a26f7ad4d4eb7021543099e895ca50944572272c94864a25ea9a45098c8254e61cd6a891fa5b9368c91955a44a12caaa81cd7a89246ea4113d4693654892a7a8d325fa4ec51d4cd58c9b45189b4289b3d9aa2247b10a3d9dc35485b6c5d1aaf80b3c688236bab110546b4632344c9068a9e5e2c4a71b49ac8d0e444d14f8a9a9cc913e87ac5571942898c7c9f12964972989a2284bd17250d742f5427b27e332f33dfaf7))))
(br 81
(br 119
(k 8 12 0x1632f15e2a4d19488516cf597adc589522dbfc809522db3c2c4af80c8c688a9346822a501346524b4a58b858c06470f1ea4b4f5978b1162f54b42c5eb234383d632b125ab94f85c843ae4a980cb427d72588bb2c533197f896b159e9709531491bd5525c85493258bfe3216eaf14152e5e535ff1f162a59154c62ef5232cf8483aa7cb7040952974fe5e3d6468713d4c5eb1725a47c8ecb512cf80ad4465324c519425014389488143c064624684a644269a91ac44050958a1e2e10f414b43d96225d33191194a54f237f91918b0110e8cc259ea1)
(br 135
(k 8 14 0x3d42858b0111109544c25ea2345c912fd11b4315e1b489294cfa19117ea0603171fe55884bd6460eeab8391923284a859e1fe55a5c18cab7ac8ca50892867a286a6cf9090114ef51ea808b18ccec4cca78c901465eb2f1424e5197abfc4a912255922251ab71018f919888c550b3c2560246622494b94042b963193b85733c43b1542ab9f85299e888b531543012229092114f093685891a6ac2512f58baa4838b17a891a1cff808873fe32494f510e7fc651a1ec438f67ec047fc64808878cbd5921531923258953012b6485321ea712827d54b14424c9406869555b1c48d1a5289b2343f6028ccbcf645c444e24e5eb3f5b8c54fd23057a9c1c8fa2e83a47430ee272a0b14fd2b84c9dd6e404f58bd6d56d1)
(k 9 14 0x2dc9d943193248c9193b91950aac9188ca8448d428f25a0ae91234b18cc7d5608b55a859e03eaad631925a4b9315aae4102ab4a834c7caf5cb253f3515e4144295f234f8a9c7caf1013e92a9f55b1c28f194ba0a5b846a7e460b18f8f54784e65a8cd1d5e1397ac8d3f351ea142579eb298291f284a693aaf8cd4d56d109f33d92284579ea15f3980ad45c8f5848a892a54c9602c9a588f262425ea9f1015a99250b3c4693e42446c059eaf91885192cf4b44a454b2509479093259ea116f4793ef5252246b9849296889f2c48d80abd57172020ec6b1de32464c919e62aad4248c52e02c912e15e9658c65ea09718aab588972ad1f5c8588e2b51223896297284a0962ab54c666a32496ae4a109596a53253d49292320f059c88d314a9508c9193254a5eb018b82ba5b5882d9f553190b92a602264b90b6b114e18cd6a98ca5c18a38ac4a98c9193147aaa602ab23e15295928a9808a70b6b92a63214ea97ab258e192951422c4a94b956c5096aa5562859325091ad4c9285524a45596a50aa58b0120a0a75aaa646f518a45862aad8e224c913262a5c62aac62956a154c6642ff)))
(br 93
(k 9 16 0x1dc8f18e6f8790f8baac43d423bd72cf19e33cde1faaf33d562028c9ed0713952c5c50b3e1e202a51365c942cf20a1faef8c99e3450110a5e890a6543197fa5c98a32ab0911ea9921280a5477a84488a7255323bd434d3d8a1143190a13d90a4dc054a1433d3442869a264e3192323698b014b8bd2859f0fa998c679a23bd17077a64bd8cbfd423fc7f8b967d2c5e9a26f8284a8bd50bfc5b99eef5a8cf1a3071ea4ad423d5a28a99eff55899234a12028caac2028c96ebd344ef132559253d519404b75e9df4da99ed072022bd72cf879cc404b92aca17f9072642de03291017f88ba6a68aae0eb99685eaad3510967bbe321bc5e9a2ab33c55877a552e4d87ac45322027aa6d621df09132f50cf84a3233e2271508976898c948f58ca0e679ce1f3315e26e223d4559aa50c0426e022be0e212997ac5d2a3d4b124e45d3649e53010b109b87a65ea28603092022c67e132ffa9c657a4949398a4dc0411eb15ea2319222b963829cf618d2f390f71912e4d8bd2e51947ac445e0e43d1eab056d1b397a89798c7ac3c87b1dee31d178386291af52ae1f6e7197fa65a323)
(br 145
(k 8 13 0x88a6cd1424254bd31ce2688d162952222d117a8890b171334b6a688b1d37012125e8a91526390827b5b90a653968856d3321445098bbd4548a9648bd688bd18e4698a858086893ea12f6322c4133219ea7c8d7abfc3d6323d43ec653e49418d622fe8fa993f195e91963bdc47a1e2c55e425014653e5b48cd5c6aa8484bd458af43d53164a32284b984a7e6a11aff43caf17a7a95f531ea4b93357a7da22bc495013e92a1bce2bd0d10ff8cc94fa4a8ff38cd58e284f52b66799c8097ac72529ca125e909272d111f01b6abe2f07)
(br 153
(k 8 13 0x7acd4d12f48b22e9a9a229abc405aa428e2c726a68a2e731925c8b93465280cb422e760e3536389297238d4d7a54ca99c5a23445786d2157b25116b919e688d14b8d12f5162db1f639c66b19098b1e224c411e719ac1c9ab3e32f716e24b214065a2125bc7c9fc0682ff111809ea4f49b3d43d5923d4a18484bc24f588cad2a19e5b202a0abc6292a8088ca232b38a5c33cb640541578b918a714052e5314246622465011eaff4b87ad4e0e232914459e73549294251940480a0e5295c4650152d044b9014660eb15e888b14f51364ece3190a094d0a465ab0163844559389cc7fa5ca78ad9c672a5139a9c1da30f)
(k 9 16 0x5e9a2ff14a4060e344264eec77fc7c6898e0fd5097a8b31dfea70b53f5214590108d33c3d52cf067cd51757916465053690517b1922ecf19e674889f415197e98e41c7a91153c5c5099211aaf54b3e1e29445ca93451a4b63a346826712a8097217a50a44fd308fd2f54e67a2c234993e868a658a53b1dfe1015292f1f17a7aa9c3d4e24aa4a8092b2b880a944aa5e3e08f3692ebd53d3495a7a62854c864a3f539688a531c97809eb5b12a12f0154b3c17b293d522405fa1f58e12e91135ab922a923e26a92d5cfd57b44ab922494717eaf40859a9c63ec78c892a025c9a263ca412f1f1faaf6897a47d8f190bd48864a026b63ce60a1522de715e9290e33568c649a92b092530117aad99f3987c1c255926287ecad075c911253077aa6233d3531c83af43d98e5ea9c5eae632f7a998c95a1e4252167822c9fa699f210b17aa3211a50a65a33507eb269b2b7f9253d53133e2e4648c9a27722c96a329f23f2b0c911983aa66a90b3c3d4af83854c051167c5c2861229c5099295958f58b91f05acb60e679dcf518aa15497a1ed152330768bfe8609a9c492a024ac84db1f0855ea9ca1a56444f5143809eabd538a912a5ca02978fd3468a5692a027a8809eabd344f64bd6c94a1290a3280b3c19f1982919879194c5faf71ea4143d42fa84b99a9fac914248c653e0e3094050f071509eac94a94b0912865280c3c9aaae285231954891284af253052529aa730f68c1ea673))))))
(br 93
(br 145
(k 9 16 0xa1a4c24848c74f49b156d19c899345eaa317208da488d6898aab2e5f2286b929231956c58485e8c5688c57caacb91463dca4a188f1ee9ec78081e5a25053d50df224e2be867912b09a9aadeb11096d25397a855bd4c72e6224e4c722263ae6020f70194c9411b115ca4a103172ccc710a8882ce7a8d57be6022cc558418e3214cbe5ead50a16898e84905143099584eaf4c78c82c57a63c6463ae45e92931d0f4cb464a143479562aea6f513f28753479571911e5f8b98cbe494972314a1ca5533db4494972b31a25fa4a8cb1e22222c71119892b5cbe5aaf70f97a8b38c8f948450c25011621eed14c8d1508d11c4635ec665e22e59a85010bd7bc644e9ee8a88c97ef74cb464a23509212b94944e50946c047cbd425c99639f3196abfc508c70b99ca5b2b888c78089692d63d2450d55314c755ce446ca5a23d4c7355292029d2bc468872acaa57d2f2d7c87caf42acd52e5f26898c17d062c501222b93e4f6c79388caf45cacc9c8634c97223652d11aa23d0f438c518d56f9119588bf315f211eb1688bf55b1dee15eb926aa11634c9fe1fdaa222b52e41ec633f956a195a5438962156716287a95e994a8af5cbe425c8d2bd720ce9aa05423fd62b307fad5325888f11e7f9fd42bd1623142c6993dae622404955eb1e1307)
(br 149
(k 9 16 0x4cc14486325ac242d6123460ab70b55b89925d0926284ae419d424bc6526fd0d596849ae60a354fd848ab09325e5e9912e4382cd72a125d2655bf632f714233e122dc4ce7eab1422d499aad72cf969111665b956d110e3d99e55ae60a44488be488ae455b445c8f618cb3678fd4cd56a15fc1c49632083d257e82b44f91425c8a1598932142e5274b7cc65fa142fd133051aa2fdf2598a13e6a667c664216a5f92d62a32992c43f526b90932cdfa4ccb383a8612ff0f65b896a848cac69a67911156fd14ed50713caddf223277a84b908f7f8f61a2ef18a795b956f9398d12e4a1172cf1aab7172849151eda223df2ab0995c87129c952e4f96a9112e4f9424f63556e4fc6ac543552d88c1d0907721502f9559cc7c99e344b14244c902f955884a55aa63a187e8f947bfc3e60e2e6226ab3c889fa1aa7c9ce861f2771a2445729729a0e344f947aac589a2b79982f4c70f29588a642432f4c9097e87a9e5092132988a8450863bd622848c73be32b11023f4d5425114a87b1fa9763ae41e4973bce22acb7355ea2058a2ac55a052a3549522258a0572f94992d1425cc240b946cbcf60a13dae59f071726887b7f8b928612fd0975cb55670f)
(k 8 14 0x3e65e22ab97ec6442632cf0fd8c901424b95ac5c4f65a7a85b9ab2180a4aff06ac5e1211aab689254541fc40afe1317a58ff13550af42f54231d625c8b768c565a26ab935455b1c4b9420e2ab58af42c50e5b88f2c556d112e2dccf41956f98cc1c1ab117a95d2044e502a58091128488c942ae22f50f5a987ad4d2223c715090758c64479fa2ae0e2956f015e91904b9e5494251958bd43d5462ac970e2a588a0e1c458bd5ab01638c52761dd5667ae455448cb4529ab11524e224cd54452d2bc9d5cc64968ab83863a4c8714a4a98aab8896e1e49d444af6ac048383caf41e48d58b1c48932ab889aaf57c82656224a23622c74a44bcb5464bc9dc1d3a8709d2664a7ebfc4564a25cf915ef5889fa21e0eab0831c44298a4ac05f23e52983adda21fb172521f3014eadddf0f)))
(br 89
(br 145
(k 9 15 0x162404f57c8f584aac538ab31cb9a19ec4d939143093e5195588d2ac286924a4c7689f29b18e55c64f6f70ab38842a052909d2e4f74b5787b2ad8e26c0de714b84252da48d12c6727133aac21d36425012752926a94ae4f67f2025591140455c24e2cf8789d13a638cf38cac31ce29b0e21fd2a3453a2fcaf948688c9a4c3cbf2bd8e7b0714b92d1093e5199aa935719f513395710a38d4ce6214215f24d1197ca9696ab7bc1c26acfab8cf13e67a74b9a58a14a4c71727cc55de464f51528cc95217f8ff1f26397231d368728677907495113f9353bd4e7b1299d84051b294db3e1ea315e494f912f197f85794e3dc04107195181ee771963bfe421d4ab0c92e4a9a5abc55b1cff84825a33bd4b69598c9e8f97a9bc4a54280b3c1554e276f51213e677433f90114115f01649f2f5779ec50925404e225ca14684bae467a54a1222f554aae1ed5)
(k 9 15 0x1925592f2109790b54509922f482a866e14f192930947556464465272f4bbf48c8b98491914e92b2464ae49f92e8297e55b45fac720a2e56a354b75f9560c9a4b54b925a2ae9709071649721aa9f2ae96fd4b8689fe192958faad8f0712667a6e6388cac47aa32f955853cbccf1368c99c9799f093d84a9722dab9292d138aac849569487f5cb3e0e0fe81324b9156d10c74995631c63cbc6494268bfcf73f12f3e50e4bcf6172a1498a934427293a9ae4206c6f95599c156a914955a052a24c49c457224c42a3424ca7978a71fdfe7b50c25fa2a4a0a224a542fd0a115264a5446ae5571f1563d8b1444a143a9c549294851950b3c589928492d425522c4a14e8558b6a9638b12e4a133a4c1ea444712c632509732f499fe2a4712c483ae556976a8731f284839c65621aab9888b91cda28d0f52e4fe39b248c9a21eaa912a48ae4d1559193f46aa22589115cc251a4b4fd12b091aaf564d74589296888d25a33a449d5cc156f0f12f878c7142ab4290f3e487b242adf231cab64a152a17e46b464a5c8c72e48717e87aac43d3a558a12ad0f5cb3ce2464a5c7d0f2128ca7c82a1e3254121250632a1105469425eb466e244a9324499494dd0f3da8652344c96389f19249632878d14c438d260a935ccbca0a0a34455d261e47c97a4c41692a125ebd8c8c93e4d1192489a22ad43194294909fd260aa13dbfdfaf7))
(br 131
(k 9 13 0x7fcac9f08f5e9354fccc318854f89f08f7a98a857c87a9434b8ba8c67a662c57a7c89ca5af913331cd53e2046b15b5e8a92e488a548097281b6cce2eaf266103012555e5eb1c4797e678cf5187c92a6897a6b19e3d4d13e4bd99abc7a9f268a8cc61ea6b0aac266a1e5f24cda2af1f20fa40abda2a34f86f2bc2147137ccc4295d8f2704bd4cb15e851a048fa5df22752d68929424426a63d5494047ac2562bd1493888125c4d52d589bc577abe425e5a57b44c61624a9531134440be41435552503092221c5f24e911292d196a12972527c9a21f3758891125af97a8812e450a56127395888c9488b149c8aace52d7c89b2a43d9c69301139388719693a2755ed163c3c588a13d6a66a9532128cac57a262a4a54b917e478ae43cde717c854c4492c64286122a4d523c464fa4192a6364cd42bd2a6290a2e5aaf94f8a5c7d0f0f5285525c8c6670f2292a3c24f99696d43e72122a1a890c488285526d172914f8852857e3156d879ce56083496327d31464a5415cd52347e49549878c925a98be57e379c58ef7)
(k 9 16 0x20218a80b1e3e7a850a327aaa64aa308d1c4c52a6022bc8f95e4b4af62c05a2102f92a4d17a8b15045c9522a543291325e84c9534915f397a896d6d1f4a60ad11172d95e1a2c525aa951c064a18ac73444e4ce51a925c9a227a8528d8af9152a49095088d2a57220497293056887ca1425e128f62cac31cc529d1a58c942051a5897a2c58e2c458a8c58caf1e5367b6885727e63962a3548950814da14c57cc044a83dac57a282a49e5a20beb115d525053d15e102638485729cf3497c85f2123e4d12a562671463e51f3347c3d95f49ccea709b4c94123c797c84aabc796888f28d5257a9bd62221250592f522f0107180b1c244717a88d80be42e6562e67a929092729ec45217aaa5ab0f12b5c8b10959b57ea131c58af42f446962f52bd1ea98c827cb1b097f252ae295252a6a0b151d2c51f191422e4a94f84dc94f511e3dc6562bd1720a757628c59882a51ec58cbe426cbf988a99287b628b12645f9c45f9ee32c78885cc244c4b9162f584a229f24a959eaa922298a4ac7222446622575711f3193f115cbe5aaf7))))))))))
(br 99
(br 132
(br 121
(br 69
(k 8 11 0xa34cc644c93e57aac4883b996998290722556c52022544aa455618a9924632465311ea8c8ad98a460abd12a1ac95938894ad0711a41e233920283c9c8090e974c9071ea88ce45692a5351283c9c2361a2666323e331548ad47b95e6588d2d45e9269712e8718a7928c4ae2af78c888cdc24e4e85cc44bd960de4bcbd37858bd8dc641265b9f96627c6f8a93f55c5e9f427e7e27eae934bcae0ab91013bc955984aacc4a90b82bbd723fcef2cc38c645996b01969311f501262951ee82ae4308614b8958aab57a147010615985ca04918ac655e0b5479272829777a549fa8c15aef959372634785c14988839f8838a877cfd662d4ad4bcbdeac9)
(br 58
(k 8 12 0xaf314b90485eaa9969012a4809532d5ea5c25a9332caf4c857c34f554854c84f75e87b94699038d051144a4620238cb54183aa58aab222202af2f425d32cb978652250d2b6422e50d222a97bad4a491124f310f691629270b3455266589f88cac8889f6582365685c5420d4d3dc9d27315cc14355562ccab26a54cae1a8092b1de7b42d722430d147015792f0ab8392f4142c80972568a0bbd2a7b5e877aac85acc9787790c065a2cca904bc052b5928c5395e25a6aa35663544b9c5521e55f4dc9756cbc42d2256c15eac9)
(br 168
(br 75
(k 8 12 0x58b548ca0221a715890112f85a57196a92f12f95c648588a9c656bf5ca4c958234652d57f2b5cc445685aa448ccbcd63c85c95b1958880d6c16b2f4ce329bc2c8c87b5ccad7e13785a371982af42ad194c92f2455a4157a4bc8725e43a656a2d572cb097c65055e96a17f3712f8d92f9583ccbcbf85c65522ac1ac79979335fc2c4dd5d979594167f1b0b32d4ad29c5696a7197cad92464b5234889196a9942fe928ca6e53ab42a8555691a4e855ccc85a372f49d2b5a9c562f5)
(k 9 17 0xc92569bafc195626aa1a2458b232323d66e1eb191967acde620cb6aab42356223522c5919ec4c87aac4b94e8c92e4b1468f548acc5590d4dc6ac64f5598bf32cab838ab162bf12b5f8f564a0b3f1466586a9c4c555c8c3d4c58c9374bd7e1565fcac55c6e7e0cab12e4bd17e2f66aad196d51624688d488bd32d32c5919ec7a9726487ab25aab3ae9841932b32c2b5920aa715898aab1960e2ab32d625fad60e2630b17f2f19685cdc6496a5583e8e21c51a88ac4b95fcac468c5888314f28f2445aa657b233d8bd16a9912b8c851a660229cab28deac90af6496a5fae4868c54166229b5d8cac4da731355c8579ed8a1aa48c6d62ac43157215ec558a36321ee992f4c521a465aa4fc579e50709f919b58ab155849996a4c647aaf491b160a1565995e5ec64b90a34891af564880a64b10b1629ea8d1eb112e56b390c558a0a4dd2b2ae7e2ac55cac9b8a712648b2cb920c8f8cd3441956162f5648cb82cc4f6414b128c80a42828af58aac909198284788f53c6562cb918cb14958aae0f2724620d7a434f55a92b4c495a470d24e5fbd4568cb24ce2122cb318bf46ca48e32b0e232b2d1f19588af10b469c45eab4518a348939468a72355a146ad38bd5924ac4bd3a236af46c64b513a4655e5eb242f66227c4693a939589f24e16bf5cc54405922acbf9b8444e23e888a1c9962aae460bf28e470d097a0cad15a369c592f52164be3624c8f95c662a32446afc49cac388fa2fdea62aae0e2b4469928cc5424e3225e8d56b545197e4ad2f8cbd47aad566a9))
(br 36
(br 179
(k 8 12 0x2fcc55244ba2abd18a77bd45e9315f84bc8e0e1925aa0b2f4ddea7b0bf5c98a12eb17a8505354b954c55e89fa669761829d1af55980974fc1573271625c9c44d5115c8a0bd5628d17ec549cac2d51e4f864a4cf537859d75279b8aeacc25698a54f649c557e4bc7b24c5c97a24d7e891115c9195ea7c3d93349dea3d54988ad52f0b17a6a85065613a9326662b924641ac60a41cb90a791c9c2928f58c544153243a5d6acb)
(k 9 15 0x17f154144ae0ab1037b24bf8a9274652b82ae45f92b8cb545f93182b142fd235885597e992c5aa2c491aad8a17e82ac44692a4ae0ab92325fa0ac549d242fe028691b8c85898aab2330ba4abc648fda090143447913195a8ef123198a85ccad490918a86b4bc660a4154962af420b311df554a97a4ad6a12a42c7b46afc5fad424e57055c844aac95c8cbf09f95c158b1117a5a8ab18a0d6975ec152224e49d2f85d042d5122930b222a6bbd2f3724e5990b2d52f055888d853cbe57192572720a5893197bbc98955263379c92ba0c2d92f51ea628b1aa8b1a08c5918f78c891264f7282b15a862cad194c427e6249e82b925691ac60acb0972fd275a849e02b50aba4a022ad2617f0157890c6596d519632c7b97e7b9bb15321eb051ead51ea86ad42bc9cad4f6c54885e98a5acbc5abdc2f62abf2324e656a4a2232d4998c15724048aae446e1a80a32af2032d22a2e5013daf4a08975a8975682d4f659cbc5994d3da1705488a0cbcbf46bd5923d455838c54f549cac20ab995a9215b0535662196d52d6024154126e41a934d4bdeb27095a7e4e4ac5a97e414f54bd265e5744495b49292f59bc2c8a84bcddea3d59225ca4a9a0ab93bd50da0a256a2b493bd60aef25a0db555766223695cfc95c1caeaab239c8939e48d111469b44ace693a2446912388cb4dcdb23a4b15637d))
(k 7 11 0xbd2423262af50f564a0a404f55fa0e3d66e1015797b352342bcc29cb16467b17e14ec912eb17a92717e4bbf45fb157a2625497a6f1335ea5d862fc4fd1af559cac2d5122f4f54b8b527c2d5ea6f09f93cdc30858ad62abf162127a4ac5ea0c23c96b495ea5cf617ef559c2c29e4e5253131413241a7662b926291906b18292320f1149c2245251e7158c546a8874ca5d6acb)))))
(br 133
(br 89
(k 8 14 0xf525556b12d423eab8088d2d412e9338c15724149797f0164bf4554ca8288d222ab06788afd2a26ab13dc1b4969ce22950889956297098a334d0bb37d265e8dc1572194750755cc1449a55922568fae51925a8fcc43d95e43cbf3bc043dc95a56924bcbf98c456a990994b8950ff3beaaab5889110e1d4e6414874b895a332f5da656acb1561d44dd0fa4a1d5243caf27298a431f17621d2e414e6cb21e988bfaac45322223b9ea8d0c23d576bf09119c7319661aaaac7aa2297588992549726e77abc4b9397792af564ab42a56a648b52228790f7aa32a925a0cb97aee3287a650e404a3a8654d4712f2f43ca95dc66420ea96a5cab1ea80c3c809ea54b252a47d0f1129912f55e5a87a1cc915587aad6225f4d4dd431314b68e454989868621c9997849a266f6f0952647aa6261aea2b7b09d0c2955892d4caed7ed5)
(br 97
(k 7 9 0x9aac458a0abd03d562975e9492cf313d56b110c98084aa5c98c1572fd0c97a8ab888ab1eac97c8bd5342a50e8d139454a4aaaa943ad4ab9210e63cac686ab44ab42a52a2d6025692d7a8ad07aa555297112b5a68ad23287aa44c54940512b5438a1bd44394d449f290c7d56d5)
(br 73
(k 8 13 0xca5e8555cafc98b24750b95f9929508ca5b494bb145c8b94b8b12f4c52e663050bf2ad2a7a898a540f27b878810f6795fbd57a43c4aa2abf5c8ab21e3da5e972fd8b11097a5c49d12bf8099217ef925c2867155a247c9214bd2ea96290f324f712a405319aafc4b91f98c1572fd17a18b3122a369bd621bd72132a70c54665e82af447d192c72b82ae52e3fcef2421e532c504944a2a7cac556cb11f5887aac61e06d44ac57e0f554c3cc93a84baa42252e2257eb1438f9324465629708925d623e576bf4c88aafca48eaa6a62484bf7cc7c3d45f96289a1c3d56d5)
(k 9 14 0x87548872f62ab522ac90c54c5323e552bf0f60f2993e61e13ab12657ebb0c544887b55523e43bd8a89908ad2247ad446295af95883ba22715faac225155a8b53e61e153113557e0a96aa1d2e43cbf1325ea5d7644443e224dc954557a1f2791f30f2fdeaad0971ee532fdea57b55564dc4f88777a5e970b12195eab65ccc5e854b144a98abd88880abcc50c25faf482ad44457e648aaa55015aaa5321926145464aa42a4915ea5d5a1ec15a954b9527527254a65aa17e2f5554a8bf62c448f8bf8891f20a62af48f97f113cab480a3e578af1dd7ed55592f354262956acb49790f10e4ccbe57110b54c899628ff4bd5a18a5687b4ccbe620f72f8c92f80af5762f51f06aa655a26572079ab8c5b19ecab8a6875ecbc90843c057a4844b9675dcbd3212f5e9327b1326f21d62b51272bc9ca86abbfc9caaf1f58aac3d93e8f8ad4c5195a91f6289d26421a7d724dca48b1c66a32f47d630565c8c246995a92115a2b57a4ccbd92192af1323d592ad1114cad40c2ad3f5924456abd3d83da2a7ccdc468c9234f9568b588c8d3e0c588a644cb546ac547a9313d51af90f51debd5683d56a95588b50ad8796b1112a2556abd4c9ed7623e98a5425562f516243cef4cb14778b18f8797a8795e91f17b2123e47c44bd61eb1a187a9e48a9f3550ea555f31f0a1a6f4d1fc3c7c921a1bbe22ad2328892b56d437a8b129a7ca0243d2a798f89557b54534f98f8c512d7ba0a999885aa252180bf5560de9909537ac45e89b931a8a55621ec23e62449bc44897a3e63374cad410eb54c92f1de8fa5e875ea5c13762be512354b555522414d512e989f2c54c91f4c44ac548f9fe8923ef958aad9673))))
(br 141
(k 8 14 0xa345c2c52ec32822a4c95185e95e31597412a71958aac13ecb196af58c8c5897a2cd6a64854a8c316828cac556ef0b31012e49564a8cb61d4648638ca0ab3282828b535632c34b8b148505558ab30c5582d65e634cc8c8cc157a166b92c459a462c62a0fe43937235dad4629355041c4c591d0d1515538ce562ab65bfc6487ad6d1f3087798ab118a4351910ec558a348c9eac99c891a1c8d1eac954818b5b7aa46873fd2e22ef50f637a227aa9d1f59851a867b48c7aa02629116a862a327ad0d62892227aacc2cd2a315463d60a20e91d0c7798b5b2cd633917a7aa5c3d6b21eb5b27f1f90aa5562e48685ad0e022d632bd0b112a26ca344aa66629b2f53bd4a6887549fa1ec97a9c7d8620e2b72386a3212e991ee02bd04aac5868bbd5770f)
(br 145
(k 9 15 0x324879ee3de729915e8fab487b54254f68891145d0512ac956887cbd07111ae83292ac91ee8292a8d23eb59c9ed321327b6acac569fe0b538cbd1f2f60e3546a8a988c3c5e88d47cbd4a8bd58897255530795b0c83a227b8959c8771d55212aa32b48092b076488f8c92a44a9d499abbfdaa47c518a94ac1c1ed2a7b89588ad46488732552ad0955489528c3252a3cd34549d5fe4c5eed511e56af5869b1015891f43d8a43cf70c57b812b7558c3e871f1223156243e86bd56887a5450caacae1ead146958a97bb16220e228d112c58b1f435010a9a49412a5396287795888a7c3bafc62c7e62f76a84cdfe5261e3e4afc3e3e12aad5e899ab7012555eb10bd938c554afc5692a254c59c8578f2950e2c554bde0eab082ac55a10558ab495b55ee25497956b50f725552d5095618c655ac60e31416262c3e02a318a25662d52022a4916a85ac043b87b1de1e9558828ce2996297307968c54644da1a95c3c3793131bfc3da623dcb18c8791223ea5e5e43e86ad15a318c53d9ee0cab55883bb0cab0ad8fe5e3f98a7b4ac1d7a4bcbf16254882d255a30c469ed722ad8b2b16a6a85ad252a2558a1627b30d730788aec2f53e27cc5518314f637a5c4bccc4fc9cbb978ab156b509f55c9cbb588c528297984356333916a21a809015cad66a6283d90e9d10e4bcd541897d44f6991063da4632bb17228d623143cac55654d155ad5dfecb)
(k 9 16 0x1725e962ff22a77a2e17258c55feb50ea315f258a4e2c5feab20e23ead41d9210f51ae44bc3a9c60e6aad45a99287ab51612ea92f4878958387a92b076a91521e83bd55ac91213ddaa3dc4ba1f2f83ad5363247c912ad1ea152f57bb54254b1388a9c7c1fc3dea47cff3b8955ec1d563fc25f0d11158bd61ef907ab551114986a332f878a32b4d57fa5c144b2a74809734d5261e2c4398992bae57e2c4b93152e13225ab92c526bf8b956162bbc3c5345ed261e2c4b94bcbd86292bf2f48097262cb5ff075d90713e77a5c25dde8bad4519195887cd7c62a33397baad973310e7f82c4b987c4487af4ff3d8878bd2c5de7f9ec3b9fe5fc1d5617262a5c55a1f110975cbf425e1e162977fb5418a5ccbe1e0889c47f0e2612752ab10e24eae57f0749837a64b11622c4de934541635ca4dde9722e7fad4909ee20f535a9aa20a909cc4b8ef3fce6c51eed54c87309377cc51515f3fce70758aad964bcab12997c1c889ea1724a94f113d42e6227aa1c435194c992415115c90d3d5aa9397c3c5252d5f8fd1ead510f1187c5c5c8c94b4e232441526b97e95541496a5496b241c4958fad48792eb94c8ab56c9521f495691f5242352b2d6a81766f4cad458aad96ff5990547cbd19212e98c1572fd16a0eb1f64b545596a7e8ab156894555aef15a6a8b97e9434bc54572fd23e7ab544bcb541692234972a5eb119fc3c5c87a9c4b9649492e61e2f4ab055b55525ccb45e84b956731266f548bd445730f071548f547d0f948ad0e2a93a87755b252a11e2ed2e712f443d2a1dc87bd4e2ab58c1d872b)))))
(br 144
(br 100
(br 121
(br 152
(k 7 11 0x8910b3bb4566750f65196696a54bd0859deab4a844a9d7a49d0b569e41ec97588d22554b216979684a9a27f3bcab2fd2642d7a9d0d18c85f994519054bb44859de49cef9f9273bd0b68a5451885a4e768958877a54859de8955841c644a9fcef1330b598551466312e7f42d5a85)
(k 9 15 0x22d5a217494a885ab4d108556c645692b0d4b868aa43a96a6aa16992542b6323dda280a15664650d1017e9df2f0fb4296ab11564987557c2d12274952b43a8ad2752a156af5aa244590d06541c653a4a91944c54569525a92ab320d6420a49df695a486aa0b496888513242ab491a2a898c85aa24264f620c774b875215662d5124d1dea194993a56023bca9274569e477a545aa261a07b42d0abf16a4e83dafd0a59051c050a4e85f9ecb34c9949597eb08fb2a50ba4a54a4a2e2642ba667ba163245616ad07b202970d63f9ee85acd0ad110142c5ad2c8cc555e4ac4ec9a319fb192170142a26da5510a4e89d868852a49d8084b946851157ea1a4d6029d12e53a1ab54483f9de5192e85086a5cea2cd0aa9688a942c5fa164eddf0d0ef428f254c043bd6253952d14a81e49d53886a329d579ec54acc95a32868a88ef9f90d42cf27ba4a5c5241ae922254f3b8ca8d5a69093428fd3fcef1ee93abd3a293051a30115e56bf42bdfa435de9d9f93b3ec215de3bc57a74beab0af2b9ee2bc4655eef4e9ee461194053b3509348e3280a15124fcff132a4bbc5ea9c538fd4165686a6e2927777ab49a92aa94b897184689053f50b928938c8773448980a143b92e2fd2aa9599f4454b3958b3b089515e97857975130b0b3328af3b912ef868b52140f6af919f45783dc8cfa16b390939da145195f4d4493429dfe8d9f6638c886aa4ab085cecea1fc92bfd0b42acda291))
(br 125
(k 7 11 0x2249b1126330c5e885af4af3d9230f6bd8da644d95661a862369b918854c44eccf2508b3197b437c822a635ed0c559871b4485398c8589f91af485a46af3dab4215a25693f1ee9f4ed0b30cf615e9b2aca9a2e29e76630a1abe1654c53a1743559cca9a7614c678ba0d12fd091b447ea250a26ca94a85692a4649b4289554ce45f9192a5ff253f67626c45d1256a7c3287b455a2276fd44aad5ea3)
(k 9 15 0x3fe3277a86ad1010af80a1a7b779eed50ef3dcf620285255463fc4295eef3dd5a3bc3d936ff6a82a55a7ebdc978a95689b2a5aa1dc4c9edfaff95acc1f29b3bc25d36d514b202974da8dfe214950f73fcefa4ab4465fe778ff3bcf60689a479a68eaff4d8ef55b564613a7b43c116ef166a997bfc7fb546895a2b5defd95b0c3fe6625c4892e308975a8ef1fea9c050a8931854c051907b5790142bbe461f44ab544c4976a8894c55b1f21e255257fa15860af809fe9b08114e4d9ec894e90b1912e465014495afd0855692aa9518ff3bc405532d1fe1fa7b12eff4cc7c0f6995a87b48952af08fc9519829fa3453149492c65fe232ff80a15671b10144898c05254d92561898934d159846d6a5fcc450e0286a32989311315a9de5f232028c91f988af6883bb464aab0a94ba4c49486a4a98c6c9a057a3f4b929d4a907b1bd1b494ea49a15a2b34c827c879ee871525ea1a4a3cbe49720a5e95e174951e4ef2306726a36214b54568624a82cc4989df233c8919dda2ab20a49d561deab3b8f98fb0c22b43a49437794b15f394bd2511b42cc49a15242a6c9968acd5a29c8c9f4989de52e92ad0fb011492543b8f6995987d20298a65564044cad440a1a4aaa53623280a14a94993448d5a92923868559dcbf26e02791265589d2149124e2a0ea9b0ee2455eab9184ca1566d16a91f085598429124cace3ed10a92bc55a96ad7c852d36ad1565f8bfa5a65672512e4b52f59c05fb0b)))
(br 104
(br 125
(k 9 13 0x3dabc5595f4326e99aa62ac2ae469911655986a53384758a990f54f9328911661956a5a1819686a507fa1923628c377a168516242d2a42cef569e4f7110738589fd4c4195f431ed3e26e9fc443dabd56274a92b586fd22e7f899294bb91891abc8ba47113d55653d0f14a50d370ff4f4ac444150af561c6c15b58ce511878779499fbdc9f91177a1e46294b18b8a517c3c8a9968c5578c51eea988c8d3e4fd5f10f9c9fb3b0a53bcc59c89da25faaf11243c87d7e72f50990aa896293f1534f1123dd0d2a2a54b115593f49ca1a230f2232361a8c4c84c9ec4ca5d5a1063d47a9d586890ea3d53e61a5d5212b274fc4dd3f4ac444e952f55587d09754a5420c77a8cbe1dea34483fbfcef3d9273bd2e8503fcfcf64b8854489754bd5623d44ecee4e4891c5ea9d16225d861ed7e850f51dd560ce96d253b0ce35a5b3f51aa54af3)
(br 121
(k 9 13 0xff589ec24e5eb310a4e8b3549633b07b77a023561a3be2207bad8fd3be3701257119693329c9312f529ab3b0b14292d5289d6a92d8dc044ca4e9da5614e9d2a5aafd0d64986b8da562945686b5494ed514a42ac676ff8ca5c1ecf2244970fd97a16855990b10a49d195252ec3528910d2851493d93e4ca5c4ae226187b4c9e55a1de9711b4bc643be764ad1b4ba6428c9f2f93142cef3d89dc64ef4b931568fa7958c14859fe0f2952169d216a910546c54c2dde779692745c8cbfc809fe82a16ef498fd15a1e52a54a7c3a9374a92d52bbe2229482c9c272953c93aef14a96aa5eaab1fa18455216795585592e790f73da1648d46854c84c9264bb54a187b24d2b12f3b8c89f2cc9385a156250c51e0a1ee7b96c2c358ce969ef195287f3f49692655a563fe771914b21566295270b4e94b4eca310a1d4854cacc59912ab2969da163f90b439564ed2d2771951a9552bf)
(k 9 13 0xad04e922af77b5477c440f72f2ae1e4643f60b537f8a70850f69d6abfcf791acc2adfe12644556ef1663d9570f1aa415262c42cd0a992323f60a93a9bfe56096cbd326ac049888526632f70c65685992e3da15aaff91aec445235583cab488c8e0a223057b9191fb051560f2976ac8dfe50d1123e3d5aa1e6232b87b0c9187b5198609b91a64264f64fa8c4cacc48919428f2c3828a31df2327c6a90a7a891a3282a6566ff1ea87b0d2e152274a95dcb4af444adc7c3c8ada8d1224444a8d52f5246ef059986778f9eaff55c6c2664646430d222cd0aad12afd10a9192f10aa54984961e11e5e8559a643f4979fa933d8a4ab45da664679828992226a9114950aa51620f7234caec1aab110a993d9113f5121329d2c24452596a154a9314a7e842a94276938ca75aa0ee0cb4b49a74a90ca339264bcde1dd113da1532b35f87b0ee2a526a50829d526274eeb315e48c43d1f59a74a93bc6c46499489313c9232cc919e4eead07b3c95220ab34c94111f62cb512fd1323c91f878ef286af91852926a907d579262cd234c4ee9d8c879153530a5ab84ca74f67796b547e8919d495295520b6cad2b233cc45570b)))
(br 88
(br 121
(k 9 14 0x16b0d0f52b67efb20a2b50a5ad245683e95b052d67e991ea928a5a48fb1ff4b9892315b3121a92a622b692a53080f6a5a4c34959f6f54b9e44ad7e196b580855c94f5889172228acfc52a2e1eb112b3159f9fdf7431377a89b9ee4a19617e96b58082d67e2255f4926292c5d017d87ac044ca9a4e54b250f2418cb24d333182c9c1e52d2bd562bc4ca92970a586a0298949569e60a1130d4056a24aa4a7c2943ca253e57c5df61f45aa2444844d256a4d25a2d6924b4b544a942969280851cf742a967b929e57f0b2928690d6aa025a5412229190d526833f03bc050d6a8ad929111114352f417a9e55613f889961955e912924c9010aa57d2512850659cad29d20253531435495287b2964a797d8489f4851069d2bc42d245793a3188315a972ae7e9913a52a564053132852d24fa2768532dea0a3428ab4bd255a7982832c4fec28332c342bccb32c043ed11868cb80a24528a5a0d2e2568dc4512f55abbc2953f7d8852545fa944492a2fe2a6ad046a94a790e29597e44ad61a254a52d60212b1dd66ab07d5994abf9282ce96bf071a8a76b51257fcb44492e28d4a12e83112a39fbedeaa90bf24e9f429222fcb54484ed0a839884197e852d6464cc7fd44a6ced2d46d2e122428a75ac14112a75ab2d1b15193a665f91b77becc620c49daa5a8652b50b592443ee765aa24ac8918288593b4ae1b596a9471ff3b7aa5c17d0a2bd3b24eb548c8c5f9f651d3b7f849a64a5a0e0a24c4192e9d10651cbe20e76850ae99ab5eb313c8af1464f94b4988727c93a487d57899a8ca727caf7d9e421d1210a579ed4eb507911280a16924ed5e10a87598389848549afc3d8e2079a49ed4e2927b56a5d4b19)
(br 101
(k 9 16 0x7924491926851ea9d3dc27662488a310a91275ea2ee46ff10b3bc1dcad8589377d2449c64918ef59a650a4643bd3af510a177314ec8d061270b15a2b532628f54187fa8c832fcc427c9da1d464653903e8ef2b7797385d249cb1526a525e315fe77c8cf3051fe48c5987b1cc77968af3fe469925af915ea08c596a261649c448fa5692b69202655042cd3305779231231b236f73182464f0b20a429ea42cf54155a17d8b310ef7a98a89080a16c50fa48b550577877c14c57fc8c15b19929ea1ff1962be4f2ab12a156a327c8bbe4779fe8ba24405314c9238c841a7df245cf54051944934519634b51b4f98c20d32246ff51aec998c6a5428af49c55bbcc513e3e439a25562bcf741934b1a5a18b178d95f4edee630419be462faec4ccc54385318cdea54887b10643aeca54e9192b505122c513950e022458a49c9ca875f8c8464e28509f3fd0af59897c859fe464652b4c5919ec4647fab64a1f4a3629177abe48ca6250dea1fea362a249397629858d1ba1a4e9f3188724e9f3fd46a53cbec86a3243519859f63ec97c2c106bba9bfc2ed3a1de7faad325f98857c641ff1941a745da562a2ec4e60215e7b1de7f97ca78c8a762a44779fe5784ae62715da643bf023fd76959192345c9dc2c579337b8aa319113caac3fd0b3988cbfe4631a9d1242c77a168906344a9c2471938a1d4ab5)
(br 125
(k 8 12 0xbf0bda1be485a76a192ba99ec55841b162e85862aad0b998c33e47aa94618c53d556891f2156c52d51299a18928f77ad0cef24b0b13f55a7685a46c53dc44998975d888c8c889cc2449d1e64a88b0cf62144c912731f28ca233f2741ee4a629ea7913f275563d4f2c31f252aee86ad1fe18e4654cada9e4467e8b98c7b93f53cc723558494fa4a8a97a8a78c853c3d12851ea9fa1e14f197f8fead61c6c1c519428ef328a97a83d98719186f553879276f71deaf28677c44919fe8bc6c1c5013bcf2a5448ff1533b4044295e29e77192023fe3246455aa5eb1b1f222b5f61a2e525337f9199d87b2948bbe5eb253e83d54e928f2631eb19087879fe8884f9fe797a9c4afbbd5a2228921e2255e2b70f43cec46d0a9692d14ea988815d3f55a149157c8c3c8893594f1713b92bfd8aa3)
(k 9 14 0x4051921e77b14879197f87ba8ddea1ab4579462be024061e7bb541227b18a56a8ddf111ee77882bbe961fed5444a39d94335477c45562a449956f7125356324665eff95acc5689707982ab6961253ea8c43cff10a88bbe46ad558f53bc07b53c3cf21ea713fcef55ab656c3101918a19c4a9959313d448daa7f1255f9eaa912f10ad591838cbcd549657197f854855ab6332b2620fb498cc8dee22204e9ed56c356caddebb21e405199187fc64ef4b923246c51ea549de1ea876292f3fe3240452c64a1952f52b6c544c3c629ea80a324644493240632c52a5fe3fdde9751880a0a2650e2028ca65fe975984ba0aff1013d6863d55225e330f61828d23629238c9ec628a354a24b30b392a1a808a1a2454acdea50cb38cc3c449322cc59a6632495193d55248cb9a3ea362bfc44566504a37f8af44646ef55c6c1e60a41496b152e0793dc957e43c224a5428f2bf8880f2c58ca5c3ca327bafdaa2364ea6497843a66369712620aa5a644caa49a444d552afd661e4b510d466369720aad618991323e50ac505fc95326a9f44050a88a244961ea0a0aad0c588859c95322a41f4ee5fa65aa4155a4d1197c8f631448d33198d92588812ec58e8993e923236a86a8f93ea62711aa2664a5511b4bb155a7955846d0a6aa5c4989196699828d5559f43bd565a8d5264ca4bd0f95a545a8b324e4a24b2d0b22d4e21e49d3e92b496a92543622bf10d4c44e8a5354f3499184a94a92d261e13b49a08990fe77a5f498293b2f44e94a2952f4912eef8cab5770b))))
(br 84
(br 90
(k 9 14 0x21aa514abb1ee5da5643616b3186558bb13efb1238eaad8a3ec859f6f71f648e169986887b0c5593e4fd86fb7ac443fd66619018590b19c439564fd0cc37dbf48593e293115d8f72ec7fcac888ef0b5990b3ed3f1f6f710ba4877d854988c8c859f68925652616b361ab44acc32edfe29443acc97859232ac859eebb1eec313b7fa16b38689748c91aec4d922c3216b356b54087859c50d3d4216874cc054a2f49f08580a964653d0d40519246869ea21602a55d93321a216027aa9423a6342a247789b224712561a2f6024ee33235590d3d50122442a5488912ad618ff03ba1daa10e35429322655b19156568876a8952169da1d330d10a2144b5fe774cc04439566195af559c6c86844a0d7a294859feb3083222b338c3452885598852f57f01166ada884297abf10a890e29597e52477c45130d222ad3a84b9131915a264a58c838a9441a661ab39d861a1c186714b88da1567514edeaf3)
(k 9 14 0x42cfb224859f70d086a4a80a6d4a21a80aad131b125529265d91b495f6990bf5291b0c352912fb8c852bee02fd11b50df65d846d12fb61ab43d4fb2fc5584341c662a5293b14e3d506fb2fc8a94a1d61a214a5809eaab4487d435013d4ad4bbcc1ea873fd4a1eaa0a1c9f4b8990674cafc9712d3f52e93858146a53cc3c44646264a352afd76132a5286f90ff27e37231328d9f252aec3f53e3e532830f93fd4a3e50e283113d48ba472d4fa8df63e51b2d296a469f8638da24859f624d4a48ca18cefb4b6220f28ca5a771333ba5c1f677a5a3cc74ef238da640ce92d0425ce651e872d8593f19d437d818d13438dbf41413ba541c682871ea8ca5c465fe50d5b879de898d89dda52d3fc9f1fe4e6762be892773f888ff4ed0b41222f97d81de80c74ef1b11d7d9df1191a8d56c518605dcad2aa5498ad246955181fe7ad2d865d8b31673b79c650642cad3148587779a363cc9b3c93b46e1f0d23630d1b87bd44ad8630e3630c938589d294ad12b4edfef579c652e14a4d1f2598f752c947993652885d5c3bd4a59c6cf338c342964a46cf30ef2386a54859f23be461dc1de56a09c43de362569385a467952b1479a2212661a561e43d2e7c90f59bd556d5))
(br 124
(k 8 12 0x97216bf0bf808859f6327aa745d8f53cab4928ab43e0232dea2ad5a9126212d5fc2e4a48ccb0f25fc2e024ed4b2acbb1fecb1565f89326ccb3cc2e329909156899246ad5d8ff43d8615b194045fc961613e0aeab2ed22f506f48c54379fe578bf26cad4cc94928a1a45eb117d88fa5c4b6167b9193dc92a330b48aac8c84c94b19a79232871742d3e4c441cedfefb65af48c8bf85923132cb19622c9385a5c9192324b69196518cb7bc653228cf742c232fd57899c65eecb44aac2f450e222bd9651aad12143c0aaca72ec5da8d32fb42943232d507fcc646bb0214bb9dbfe32cb09b32d4a26ccb4c90f132bf498d5262fd2832524647e82cb0cb77889283391ce3f4355c2c928f52f6862f53250c9951844aac3beba45e7292a948ba329965becf2c5)
(br 128
(br 90
(k 9 16 0x2cd190ca29c9729457ace32294ab27c7b7abcc18d4a558428e2a59788cbccf64e51985b2c578f348d96d51665e8ef2167543d562a68bbec1cd7a47d5659c2dfa2942fcf655abc3d8c338bd41ee7e7e92f0f73f3597ebd0f64585f9ec85a8e35a2d4a1597da2d5685798ff48d0b0f6f3216799aca590b1fe79a17659ca1c43af4a587fc2ece1e4ef2a67123aa9bf4beab65a244b5fe15e9b2ac8797abb918852bc7fc7c2469b5eaec4da327792d47dfeb38d8891fa29686772ec23296ccd4a51d4355d531fe878a5979de469b037a2c37c6c23e87a6cbf2692a67428731855e1fe5b5594c63f1b14b2146152cbc96bf4eeb38591742c7f89ca6cbb91c6df6116892167dafc4a87b5faf422d2a59abde646d4b1fe7990b968a51ec3bc2e0a25c7b225f75b1fe4161645ca9bfdf7311de1bc7f2969cbfc4e8f2ef2bece29e7f0ee4d9e72f0f2af10a21c9b5dbfea21ab5f23a6abbc35672ff2fc8d9699)
(k 9 14 0x79a160f2cb91aac91a170f1e62ac13665a92ef559e64646c3cc2e1e177233cc1ed267996687a470b5f8970a32fd0a2acbb176793ec8c12ea33eacc4b87d0ca795590b3cd235fa96329905d9f6a527d461770f6a92346445cffa9a1612f194fbed964b48ca5a43d2d91aec5d8a39fe790f32d0ff96a15571b1760a52867348cf2772321ec9796a155612243487ce4f2a549c2c7e90b48c8dbfe5afb2461de7f9e54a2170522e1e646fb5392d2160ef0b779fe7955b2d32c51195590510669465e64b425ca5a793efb0c5918c54b94b19658fb21631aac4192e4655617ea54e8ab216fb0c652c6485afd0af312e4b5560c685295f6cb17e2ac93a3652c6485afde614b1722e9abcc5264f0b7dbf51210f97c8c27e46cb19603bcbd4a935fc2c4652e1eccb46d274650b8294b48ca58f70b5fbcc42d4a42cf62467faee3627c4fa16ff65852c5d0b7e87fa9c3dabc3d9124ba7cbf79bed32bd))
(k 7 11 0xfb2b47da170d10b43cfb2fd4b250fb8e90b1e691a16ef21679cac91c744fde64dca1b2df648c8ebcddf61568afbec8e8e2f30878d9f69191d79bbc526470b86ad427691bbc96c2d2e5f896c2c25aef8ec8c85bf5562167b4fc4597645d46a5216972461124baae160ca89146974f90b1473b48d3f3da148593e917d8cb2a68eaad0b13f7d9ec27df685a5c42d962933f256bb8ec8d6ac5)))))))
(br 126
(br 104
(br 121
(k 8 13 0xb92acbf037a6496a96c997898a657eb3263270ef3fd264edf61573c92ba8a7e935f8ab2cca996c742acfb4492512564a1566112ab08d95ace5b172762b2a5bbcb324a80aa65b1b17225a5448b978a724e6f4b1525ccad1b2733b4b8c518aa708d559729309955cb53b9887ba347b9dc2e65e2364a828a908d9797f2b6aa4c2628d95a768d897a6498a354e3fc4e95246cbcbf4992b0e24c51a41cbdee8559c643165a49c77cb48dc649fbed4627e2169f2363d932ef98aac2a65a53d478d8b7d667efb4a9ee23227cab98c9d1b12a569312cd3224d732b829370a9968992e4a99fcad7f11)
(k 9 14 0x2fce62a477c45562ad0513a4c9075cafd261325cc14649325589949afc3d888cbc82ced0e27682c7d1155c3c2d93f4b99221e1e02fa1533515fa0aff10a4988724d922fd0543dfef7598c92ac4be32ff097649570723e4aa5f0f0ab4a8c9092324c23cd255a4b51111a935cc15872b12e46897202c945c9f5184ba647ba2e415fe8d22e215fec95989511f8389959c14459522747932483a643eaa4ba2bd3e44447ddf3144a8d5615b0512f4c44ed36331f29a1529555a0a2e4a97bcb44fe1f1161c6c3dc875988fa1d862629909957907455315ca4c5390723e3cd255a15a3c90746d2572c310f23f3125a989bd32b3828730b90a99d9ae5e4edee82a4c4555a54a0ac3152429174ee962349ca64ba7b836a648582acd9207b4caec9892d283274555e2bc7ca2a9d5ca4c24d3a5483dd244953142d448e892a16632d1378e85592a5a3de634b4cacd7e4b4aca927c8c39c8c398c7c7fa4c92a6225af94c63e0614e95b2cd531faca1c8f9074c65a23f3141eb241c96c7c98a0e7fd2d264c496c1d86950774c847d2da5a649d13a96aa56620e7932483a629922526bf1418389f989920e6b30e7314cc15570b099378f61129b1ed0e0b944a2c7b97e7b4f81ed3238afd5627c5d97eab3185489957c2c9685c9ee221ed5e9f21e9fa4e969154c53f88885a555eab3985495f171ee45d115c90545d5e9f03dc44af4a87b82aad0610a5f46c87a7e2be4e46d11a3aac1592bc3c1125793a3aaf55cec4e44fcb53b8389dcd457ce46a91d356732d4451208ea2557494453b8ac5d4649c4653a26b0745552851564e8a32749512b055c90754cb496a62416562a495a62ad20ab99fc4586fb))
(br 100
(k 9 14 0x992356641cf92ccfb19232466763dcc342c45632f3a48fb3cd7aad18679a1628e7642c8abcc61a16799f5263ccfb5eae445e7217b1b9487da3661ca43ee2e85ce57246c309529cacc4690a54c1cf9928f730c2f451cee7efb09359bcc829ee214c2215531b8c88abec42e93070b34695a4297b2515a2157a17aad17a852a84bad47d98679ab4d218679a4c7ca14fb190f32ccfb41e6a2f4b312707928932b62a4ec59cb56ab9a89c49c88bce482ca47d8b37bc76c2414f730c9791d7ba0b0b3ce92474978f315657c1cb3829f64a09395acc49b0c8aa0a4564af3082bcd5efb20a7b89361915798f74161628c51abdf7393e57220aff25e215fef725ec30fa1eeff4bd663dd861a4b951c6c9d93b5193f2748ba766b29e0a187291572b7bbec24caf94893214af979519d8a925628e4e9ddc45a9ab51a689d857926b997d462af38ca043e50a2cc7caac79ad5122aca93e8552d4d525e5191d7b9942ccaf6a9f5022a446cf754a14618a7215e6b50a7225f679af4e217a7120e42df218566136559870710b5f90eb3549f64a0bd3dc947da2a30e1e17b598da1c42d66525864651579cbc428b3859f6455e6bf0af8d9e64edf6a356d042a71f2f6b24bd666191f2bc852a5462f449cbda39867b094c3d1b14727475562bcbd8ba25f622449c1c45d266191759cbc4d52d4488ea5a8559afe16149a5cbc2cc45a265e28cab2bdab1725e5fc2c4b50e2bd464b51997c6de701)
(br 92
(br 128
(k 7 11 0x878b35a897c3d871b2a61e61e037a5532b330d6a0bb4a9315ed4c5e8cb355fc2c49c9bc6c5797b2f8c9190895ec5c24e970b5fbcc46d46a9a1613a5292a7b618bf31425cca17e7325cf69512a5f93f51a96222fc4fde6a31469f578a30a5c5d0e45d46a565841c5d0b30c3cc834488ba0c9aa4af330cca952fd7afb)
(br 136
(k 8 13 0x1ef3b105498936598607152a4c4bcf641526b304b91a3cd260a0f2a724e5ec387cac45c54ace6e21d2e2cc4bd767b8790f61c6c4ad2e08759ad66e08ad465f2b8784a92d529438aa4d7f0b12a7b91b28cf78c91909f45cc51b11616d6a24cf213e934bcae0a27ea88f21e55149cad7ef30a58b852a2c7b9ce1622af717e7b84ba2ea66317e829437b9cca9889455058ba0c8ba8d3e263394549ba8f1b07b448ae11a25cf6a527cd73f7990f2631b20b2b0989fe360ff0595cfd86fb)
(k 9 14 0x3eccb3cc7daf45fa4d5320a8d1075a9f647d1b82b0c92be43fd662ce3616aff28c2f67705126f7658cb1969f0ad274a7458a941af5f60bd24e0a5f89f7bcaca597a65cdca6cede623e96c6c4b96a47c9382cad871923e9b87b9feb332c25d671b24af38282d48d59cac24e56c387857bccc37d9f22eccb2cc9330cf32764191b4ba8c7fa2e498cb2ce56166ff8d93b7d91b14e4f9272b79c144f92b7f9864ade6f713e6188fb0c4fb2c62a4cf21f72523e65a954646cfb08d24c9f95bce0a287294fc7dce4799672b7bdc63281079afe568392512659cac95b0e1e2f4c37d92d7c87ba4c24deeb30bd979fec31665d9865ec6c7f8ff7bb2c4f9155e986fb06593d4a13d664ad3b4b85fcac5ecbe2af31e628c599e6a59d8871e4a565861996799f29d1e67ca95266114a32cf3368cb5a84b93ef330c4fb2c933c849aec8db0c455065a92ef39788da5cfb5191b12b7fb2cfb14b97a3695bcdee818cd44838c38d8c321c95858618c37fcad1b17a9dbcc3cc87196f7468875ec5465966618cb79849b2cc3196f34ba9424d76658cb79b16323fd0b0f746e5e25af77f88fa6616b310b7b90b43b2c8f89596b0d6a093468de41bfd0704e9ef2f09da993ecb4987ba4cff598308f238a92ef0978fc1d872b132204314f2bd958bd11a93049a349795d244a91a4ea0e2af30b39d8c35e89f659074dc41d3f272932f499070e28f27e5a2c69309f26526599872d8fc2e0a1fe7ba4c21ca4c1413e9d38af4449ee9949c2c474276571542d262571542d7af35f842e9682bcc8328c4f873858a52550561cb442de63cc3090b3cd6485c153ecb020e2b474f8952fc3d93f057983ca0a9f116bf8584ea1c56a5453d3b0561af5f731)))
(br 128
(k 9 14 0x43cfb2fc85a363ce4e42d1b43d0a42e3e52d96ab0a32555642cf35fa94659f6524a514b17166878581ab1749c45cbc93a5b0ba4a95e632c79d2487a7e8d91f23e8bb2c8d91f859de96871f61431ed0facc7caf859e69555ad4a999646c49d7eab0b594a6b177d8b52ac7324c98afe1614ab50a535c64888b53ee2e2ae369522ebf79af428cb34b897acd6a254a35584389b3cc3c41d2a23e956aaac83897cc5073983ba1c8fa1e3795e9559ad44c44d61e5466ea58bb96ad566bf8586aaac59c64294f24388ea252ab512d4dd4b85afde646c2acbf88cfca9a169722296a72a52168b9278cb5442cf34397e1e685a24889ed2ab52162d4ac99446cf6f320d2a5faf5f69912e282a355849a5c41e82ab2fe1625c27d1751a95f617ea57990b186fb12f2f0737d9e6bf5e83cd3e2555661c7442d66798c33c8b330cf3978f35fa956aa9)
(k 9 13 0x3dc5f9eefb1ee5fc2c2ec97ace36225f62cde71916646cfb0bf59c2e62951f613efb26e4fbce3213efb17e4fbcc5fc2e62bd1760739bcc61618c829cdf617e972933f20a5fcc5e63cd0b1ef1d2173159ab4415de1ee4aaae361eeab25c49afe162628309f9889f9faac95afde642c9f2aca30ef9690a9ca367b1769ca948d946970bd1ec97ac94b3f7db145f8d21eeab2fd4a1866917e2ccc33cdeea54ed6a3ed3b6a87da36798d59da1ca324a62a3af71fe7d8c38d93b7994620c62aac4a53752a3ab57bd850212f618ff3dd672b14b3dd562ad66494bd619471b0bd4f89f9074295ec520e5291262af5562f586fb0d55991b4ee2af3a092b23a4fd4afb0895a8fb1f6890878dacdaa2372f28c79afc2ae364fdf6f70a32ae367d9e68952c6459861ad4bf3ee2aad047556f30abacbee7e42c51c6d2e28c3892a282fb47d19519197baac4fdf68593f4b5e6bf52b1622a90a5c644c519a59eebd26ea5820479a5bfcf78cb1596166bf08faacbf44af44c5565fab47ba1e262935fb1616f9)))))
(br 138
(br 104
(k 9 15 0x3250504edb4e2bf49911162a955c1cf711155905172bf3dcef4983d53ab124c43926970ff5888ca74ff49afc43c54afe0e7faae66bb04d85896d3ad57f8b110ac93fdee1a493946854447bb5576414d52869292d2bddea31df1155c8c166ff4b8568f72c50aff1eea36487f9eab11ea579dea3415571b0f555842b24d52328f9eb1b7f8ab46446cab58a5ec9838ab17650d5644656b10a97acbc8f9eb4b8784b49ac7cf58db25ee44449cef88a0f2b0858c91f2160f1b82b0c568c3061a48715ca4e0e25459926f707b1bcb159837c1c3791f2f06b97b55273b16625442ac527170855685454952d0a9383c15921aa9d10ea91335284b666a588842a22a56aa6c52843a96220874295ea5275aab3149998529844c5128c9928523264a743d8e21c53ab98388588864a333b21c4b50ea51920e235ced4d8ca75aa935f82957e7a9c4ad09358857a9449a757ed509f2bd62254a52a57f1155c2c9189f2c50a17e9f2ec2a57e57aac0f54ebfd624f9568383864abd5a1eebf22c41ac45295a26c834288354a7c2fd4a1ed2a56952ab8888309da468354bdc1c4ab52afc2a51e4b9563dc42a7506b16a84fbdd051eed508583854bddab2d12a83bd45489fbbe0a10a9f26ca97bc458617ea511eb127e2fcaf3bdee7b1ea88a5a4b47b94b11919432a4c90548e2859c8a988ac48c95a4b4f754b56768706ac9d1b428a98892d153112bd05292f7918d510a8da5a631ea969c496aa62e9f0a9648254d2bb172779965a889eac311b779522be8dc9c45d3b96aa5ea464ef57aad46fb)
(br 100
(br 121
(k 9 15 0xaf604ab19276234c394851a350b9cbd42564a1ee932f446dee51abe1a4bd0b7a8af11a97bd6522969dbfc1068d51abc859868f0b91c5599d8892e4969ee71a38f7a1e0632911f610a7192857e5685a4c44abe1a06d57a35721eb1b4b49d11a2350644abc106af9d98c578af216929690b46dea2e4a4984911ea38aa6768f8cac42a8bd48847ac49110a5e8bd2a847ac453ad44991ea9348a9214932f522718c88d20422c852c4712a828e774934c655a2172b17a2fd5efb15e49c1ca489d49856d255e2457b195c823d5256a3420c8f5495a871525692f2f68d2b5024e465465221fe20c8f97aa4ad38a8c42d52568811c51abf15a3191eb17ad442bdf610a2a9529516254bee92214932f4122655797a9da0c5e95ea70c23dce256d263215a6105ec1ce29192846676499a4255522b48930897bdc5ec6ce3591124fd262557a23c85a255e918688ca170d10d489194353a9313abd1620a34093b25146ad30922af5c8ad2c4a329ca892da1c1c22e868cccc538e246cbc4797e23e5f0b14e4192a28c57ac693270d628c939d8a32bdf649471a8858946fb93cfdeb411724490b4a8a325e7ba9cb1468f51625597e931267aa3455af4e22cca712d448891c526b16a8ad15ad512b2d0b14197e4a972930bf92af53a25471162d50b3388d54489d1bd729314628c85a555627e9558bd40e29555af5221c41c489518931fd0b4aacc5f9124a93f38aac17d024e44992e3dd4647d44e24490b49d2ab12864e9434593b7b9338dab50b31)
(k 9 14 0x1ff190853892b251ee8eab4d502a50f2f7b892a926115197a2e8d2e60e435250b16a8a725a9b51bfcf791acc7fa66464f79185688d3da4655bdc988b17a8b98cbfd660af55c5c7aa1a2ad238cbdc254b99282aebb439889514e4ad44a97a8853d4539735d8cbfd471b15a6aa0a2b4a34bdea26c8c9372323e2c5ea91ab4d52628c840a8cb17ac6dfe2e4ad0ab56c649aa1a216324650d7ac6dee25e9b1461fe8558aac5465e58a0b2b23e4950a7ac6e0ec3166928c32cdea8c8ab12a5c97e93075469222626d2452ab305f935ea17d1212659987314aa1425d6a548a95f84d558971bc37a15662964b8b32a4df2f17a9f0552e6a2bf499c60e2346b54531246954142f4c2ab0fe4b825cc4a89162adef4942846a04b12aa3aa2e617a8a91855eb30f72c505a492f2adeac35685fc6450d7f4922f6b2a23de624d6a93b2f4bf414274855f8952c4bf928f72fc4293ab16aa4c979315260ac347c2c5688315a872c5aa354409122aab47f9ec4e6667ba1d4646458c9445ab43dd5658a0c7c892be45590f3f8c96f10e9d2726acfcf798a8c8385551a4a28cb14484da8c558b1419462c587074ad250a4c45f95b251ee9989b1ee471b2664d907075e92515641c1c99a46ad27e4fd4e7b9174f88ca2556a3578ad23683a6c8d8b183aac318952fcf72c51e17e4aaae0e1c4951021ece24aa6c3897e4a962ab56d0c2aca92c4f783a0c56854cfc1fe631b4a90708598ab5ee10aad23d62c3286998f721e7650d1b1533f619434ec45ccc539533f27f1b7f92511b2912258a7e2c637318ba8deafb))
(br 92
(br 136
(k 8 13 0xf33dc7790716661c2e5a9708d5d82cd1a7b8590b235870f04ac2cef4b89f0f6b121677a94ca1969f15e1e6cb4fa541de57bccf665ac44f986f746bec28d3e618bd4192712d95c2cef4b81f74f41c49cae0af315e7b162cb15d61ab51a911862ecad3cd1a1270b3cd2e30c8325441bdc4b53ea37d845d3efb2ecf35faa41ed762167b598f71ee8592377a1d963dd05216bf7987bd0c83a0c99a0e29d0b22e56f34f8fb3cc8593f46df6874bc262a4a1c9f22d5af714977c1586b5)
(k 9 15 0x9330c0a2388c2935fc2c5784eac4f713abf5ebec5d858bec7daf5871b0478e26f8289d05338c657e2bc31af45895e5ea0df62c44ee1e4b833a350b82815e929a9c57e935d8829ec0df0b82a4c4b90512e37c2d26b15985eac423657050bd5893f17b1b4ad0b82a3d87071435e8b15d846d3eb52367b89182af586ad09f9193b1197f9df231197f88c952ff83c6d2e24d7e2c4988e2588712a49f30c4e4dab12dcb44653eaf7da8c579274ac95bbc388c2bf49858af40e241a757a4ad0b21677ce4234bd489354e9c527050e2858aea6a714e86d0e29d5eafe6228c5291eb12924ae1a489164adee2a30d2a54a037c1516339ee9146886d5430a3d2521625cbf958a5a59c55708f1c61b3b4ea4c4e91a2fe7685841a8d3e20ca4a1a8f234234f64191e9d58abc828489ac4eac52e4143693ab14184b9066d07141a757ebd8cbcca1897235de1e67fd7479a17490f34ea4c22d0e7989d82a7cbd8c919146fb3ddf23ec28d3b1911e2167bc650eb51f65a89310e3cd2ea58c986a211b1921a20b351e6519ef0d2f6327110786ad49389777851bedf22b4799269d087869f2a58c986822f48d1332b4a37dbe44f97a2b441a754b099a7df685d650e519ef1948843c2c798ff0a5234adacc2d0e5185295a8d7bc6451d3e1d48d294adac9072b52a28e8ba7d467bbec7b885ce47ba16a1a667143ad49595a1d456a7485a544b926712360e24e8ca75070598824e9d41c1496a3629e83a0d3a7b892cb4af7cbec07b9b54a4ea1c8f7d8246839fe575e7514ece29d419390e2b3272829399d838d548f79a743dde69146c6562cb))
(br 88
(br 124
(k 8 10 0xc30935fc2c5e89dcccc37a95efb17e7d90f17e55c2c9da4a99bedeb110f58793b8c855c943dd0a57c66464b44ee32852324e512af2664b48d27e6592bd5f6a31860972dacc2364abb11d0c67d428bd44522ab918972341ee8d42accc311a88aae162328524a88aa2551ea9d7dab47f9ee3fd0b1517fcec15a877f9de8bc8d1a4652d286999434edfe57c2cef3dd5648c53cff8c9330ab437acb49d88d8babdf6cb)
(br 140
(br 121
(k 8 13 0xaf3ea4c970a325dea57a3446ad4568fa3d5061ea832b47d778e29d12e1c506690af5aa240ce41ced122bcbf1deab0ce833e8692f4930faf538aa4919234b5f651c4f94e92d3cef8d8bf2bc57c36766307f97c4293b7aa8ca70ad428b665a1c224ce93126224f6af468cb0af3da9d6a216850f74295e7b0e2935f85453b3d92b499c4ad4ba9424e5e99a564ac51df7271f620d973346cbe57d233ec275f6832fe4a14ea4c9c91b2ca4a5e3ec38afe870b0714369f1b0fb2fd23a7abf2ba895f0ce1f55f490e257854a0c49ade999c53a8dc36768f)
(k 9 13 0xff24af71562adfe2adee3de56b30ff3de463fcef0a57b87b2addeada5856bbe56c321e83897bdcef9584989338c1cff9d88d35434a8c51bde46bb0bd9193b1de57c8c29cb6ff1de975187b48d3b12e25d0e82bfd664945f29d0724a53bfd864943894e92bdc38a4a2354eff3bd571b054a4ce22cc5eb0d5a0bf15a8d42a1c4bb0c4ee9221daa935285f0ef3ea142ac9717e93839c44392e2fd26d513a4b9221c4f546ab57648d33085276615f8abc1d0546a4c55d0a4988d535ea5eb0d1f0b10e51c5ec8d1e4941f4894288538c1c4493b3eb54544915e9437aab55648c9d9ff0713ad54185388383a1485a4a3d6368f1227aab586224559f418cc32ae8e7fcb49f86d4d4a99688f0ae4396c694ecec5393e1f48955abc929fe49676f551bec55d337794f50dfe11aa524646236fb3dc93a0a7dc8c2ac8dab86f20a8d2ae8f0b08728c8d9191ba3923a58a5a1bfcbe42c91bfc4bdef2b11e14659a1d1a5593348d06ef9284fbec1b68695cbd230bd0de46d765e48d1f0b2365268620d4397865087529c646ffa88932bc95857c34df2f0f6499564189337c1c5793328d1efb10624ca321aa520bfe76cb))
(k 8 14 0x42c42deb0f2d442897568ef4abec45de67d8fb83a5641cf71eefba1a1646d2b7789720a7d9655b39053ad43cd0f12efb46965ea24e2fe16aa9850515f838cb1e63ed0f27ef3958fb43e0e6d2ca3442cd2b54a85f8a8bcd2e559855b492167b9f6aa8ab32c9697ef30cb9da36f716a3bd56564f75fc2c45cef8d95d0a355bbdeefb988859deb51f63ed0f858fb46e2e42d1b77da5ea4e4579ef6921e146f72bdf68d1867d9397995e3ecc33cd0b48deeb5a4a249da1623df630c8eaae0e17e55c1c99a7efb79855c1c52afc2957e719282ed0b2ae1e23ca37da3410e715d956618fb79ad5eaa9)))
(k 8 13 0x2165dbd426cc32cd0e2ecab2ccc37ba14619570708761ab44ee36106872fea20479ac8329ea2857bbcc5d956224a761891bdc5fc2c2fe4afb478bb2ac9330c832167d9c60e30d5a25c83040ced06bf156f779af424ce23ce823fd0b2a25a92e41bccd61513fde64edf76d1123ece2a50f342cfb38d650e3cd1b3ec34ab546d520e30df625a519eeab21679afc959286aa1c9f1ee28cf77da34bf0fb4393e4bc48e92f761ad55a3ecbf061cfd1b7d89fa1ec34a8c39790b3cd7e42c41986fb7bad5eb11061658559f6f5888fb44461ab552434893d47dab4494cb7dc648c95a85877a5d972f15a65bdd2220471166618bf28d5640c647d9562ecb328caf5f87dd046594f46a461a0fb32e826110e818ca947b9f65043ecf7a0a261a504859f6718caa4a0902146971661a5468d548fb2bc559f6cb48ab5aaf9)))))
(br 123
(br 84
(br 136
(k 8 13 0xa330c9b21691aec6aa765da0c8d8b38591b12621d670b8791b42c92aee468d02f53f332ecb385896c2de6bf10f4de66526467991b3cc26f0d3d54b0b59843cdc43d3759c6c41a6e41cad224f55261e526469b61897a5b0b23a47633235dad428ca5047a0ca39f8b520ca377c8d0e2870716b2327e14c3c97e5f91a8c83844c742fdb646834f89f28c4397a21ca394cfc77a7f2313f0761bec3560e3554a0b348ad4aea5a26d6aa526e47e822d4a58cc3485a66919334ed2396c94e24fc42a947791b87ad45a90b46dab0d44859a6f1d2162950799a3641e770d2169189196c952a4749d8fb0a543c66662966e24a9bdb51d91d442263a52a33391333ce7e91a0f2d6291b2729d89330e6e35666a52cc99c1deaab)
(k 9 15 0x41c61966ad10b5990b0939d9571d83bd4598b341c23ca348bd4d59cc342acfb83895a36b3568f341c95ace1a2cc619567dc1dea2fc30cb328d4a2ecc392c3c5d90761ad42f586fb5cca4618d5858c342e0e11b64a4630df7070c346d079a8a35288fb0dab0f9490b04689996ace16bf096aee462ce1611af511ba08879caa28561c3e4a16652c6c6aca43cd7e41df7510b37f98614661966f564861bd53b7dce61ad121e12355b1418a38aae472583864cce1a1074b5561c57f2585be4324b5958b524c68ace1624c59c2d235d855c8c91bed46246bb1512245f4d4b5919f2c3216618c9176b543acd5a0ab59cac5450a5ec8c166994689b2cd7e48cb3315570b14a162852bcbd91bee4a0ef51aac55887a4a9b618ff234ab51a941564daf5ff2309931887648870ee995a89ba4a77a1556b38d8fb1365dc8c0e3537da36106544e36d49646ab17613e8fc8d5626c92aae362a2854b450e5abd7db0c0ae9b24d325597b0b838b54e43450a2ad8a4b56a4b49ca5a712e54a4906311a4197ed110ab55985ac2c62aae0e24c5e98a6b156712e54b5125628ea7aae362ce1642c53e66ab83c95e719))
(br 90
(k 9 14 0x4288383aacc301851e5392d389ec292969ed07a5a0ea225a7b46d2b2fbcc1069925e8f079a951e6125e23e628386352a16a2cb23620e0e20d96bb14341d7643495a1aff659e62b58611b42d32b315ac30c342d5a30e0e8da5abb12f86943286b37f8bb85b2e62043c6d0b4caccf315ac3151278a8accc22a2f314b2166143acc8b52b2c2665a41c42d0eb310ea565aee32b92166190d6a89196719798435aa83aac435aac310d464f685a364c55a244954bc97c2cab83acc86820ea2af4b632f3a586ac3479986558ad3d5672915679899599230ab57c1c2bd32b3a8c64c2186f521618659d460e2ac4ab0cb38dcc441841c1d56157072b58641d1b5989179c650ac91e68591d1e72919661cbea20f33cc345294342cf6f512f2acef42d96891861ec8955852d4597191de48cefa4a1a1564d9670b32c4d93f55885cbd664cd96618c91b2ac559670b25acb98a643cd96b9ae84b63282a7c868969ee32f3083a469fd463244aac4492ac30ef20cb38c88590b3ce5b194488ed25314a841becab3cd8a994285291e712548da7643c96a0e5e4b496cc6164c42563a98d264699050d672f42c8cc8d0e61ae57711)
(br 150
(br 72
(k 8 13 0x83996b91eac91e61e6b38384ccc616d1216f92163ec85acd322c4f96588d79c643d59230c2651ab36890b7c8ab2cd071fe55b2cf38c93c64972146b16282cdeac99a97a7c87d96679987070b34c9e70b146599870f688919e70724b0b20e659e7191366184cb444ab2566232b112ac955c6c9f390f56487ab2566324ab5e83eccb62c4442e4af90fa329963e64a7a90b3eccb62c6562036c45074f986fb0c54cc2c85b2d727309558a4a3ed8a0fb4182fd4d96b18c86597b197c895089558ab3ec64518255471b41d5610e55c6d66f5648265f6af0932326b2651a3cd1b42d92b368a141664190b1fe6565c6562465f2414c50c39298a6d2542364af95c843d46c321624aa387b548d93b87931918b385a65a2bb)
(k 9 15 0x1250cb4957af903ccef55a566210b6aaaca37ab24127052f53e09385a7d1e10e46526a5658a531412ac37d9cc4989561aed46b911b8c88ca8d8a3e519a589298a41bcc47b2cc311a62aac9e17a32d0b7cc94d53d415665a6632c53983e51a524f985c94f508d6188d7a865a4c65a1d4b195dac409385a655e27c39a8d7213ef330c415e63d4d585a4c3ece6a358824d2a46c98c8d1aa313191a64494f54690b6aac576d103be0a7ca327109323e168d885a4cc3838fb518ff21c46a168ca4d9619647c2d1924a715dcc57212a5ccc59242cb924a83a861074988f5d996b985cc41562ed7f0b92be424a79a5892a96721c4a53d4a1987255dc65620b34cc2c4996707232f30d54d8995998624b197993c48c7ad0c8d91b61cd479c660e246a3246b31eac387864a4cc32ccf385ce448cc38789325249b0e0e24d071f2d526616bb68a742ec4aaacbd628bd7c82acbf85a55251312648955b140ca62cc4ff9c8f21ed3f295071868dce61e41ca514b39928f50ff314db3141c2fd76b3126519862fde659996a5a8c6441c55c2e4a32c494cb55c2e32f95890742c415073bc559670b4acc4388f3236799f56319098c2d1b41d565990b12a61871519671b58bd59248c9f2362fe46b30f94c646bb1114653e2a2a4c1646fb0b1399050a58891183afd260f697a64c907b4cafd670b0b12bea58c95f1628787852c6458a1df6236b1649491e4c982b0c16699858a52a285ac60a2728d2fe2205f98a0eb11062f90b4ad7eb317ea58cbcda285))
(br 156
(br 66
(k 9 16 0x2ed1a232919ed56c521e46e0a24683b14225059dc3485a4682cc5565250d1de59686225ab317d85d9f452b2c2ce16a19268d07d23e9253996fb1263fcfaab1663693386a0c524fa48cfb9f895cfd6652c2ef233ed253f838cb52c94858ce256ff3e8c32cccb468bb32d0626343051c8d07a49f5f65f07d2958642e3a7fc3e32b10a32cd5a629250d58698b3326f0b083c94fa4c5ab235588d3150d87be48384cc2e4a88891a0e50c9359a443cd4e1270bb2cc421d6618d864dca7495e6a5176262b179a0e3228c7c92591aec264918f585a1d1ab30c626c59a350ec38785b4a591c445785b6467d4c5624f98652c65f6d121e85858c8c9183ec8e92ad4c60a20f0b059c2d2b3127655ab63a14642cef4fd86ad20e7788dcc50785aac254ef8d8ab85acdea1237d87d20de6af20a49986246fb5188311e5f79ac4518d161ab43cd3148ca48e3072691b318fb9faac1c692779263192b9f8911acb12169368ace32c9)
(k 9 17 0x1f288aac88bec32e4a7a87b62c64217072cd73050d54997a7ab243d5664d996236320f6b12e60a2cd92444f511958b2df62327ac44f95593c88a46445f62e60a2cc97c1d238caec688f58c8b9828bb30c6191191bed0512362c650644492be43ec65562c424cc5116499770583886c1566b914ad11a2f94683ec1486b549510755966f564dd40cac986832b263215e7d2b4649f665688b343446b44bd9287d232c910786859c351ab92b48695a41d72bd8285596651b25ea464bd3e4569467db454a28cfb286cb146799965eae420c3dbee1b110af7d9e6d16291103e9ee1ac90f652b446890b86be5aa3d1f2434f588885a0f25446463e5112e442d5e7ab461e15e7ab45117d886ac60a0ca2bcbd92828d5e499f60a5287da8d8a0caa51e6c565ac428ccb62ae449b46321f423d5e6513b47ccb0d0ef86a542f6330513542cef86b545190b28c77a16d555966f5649b49290f6a88395b2343c166619765f23e831f647976ef32cca11eaf2f4b329ea5a93071265ecfe4a2b465cc4579f60a49442cf3499c43cc93328e2cb52c65624950f15e65bec368a3ac6925e879a354b1924a91a0e24e1648dde3cc59c2c658c35e99c7d29695a16938cc15720bd47a7e651463e89328cc315e4194ef332c3461ab485a54869234c61648dde0ce4999447a7e7d8cc1442d5a12a4ed5b0b98b559247d350ef25354838c33ce1a43616c915e30d1b42deafb1864a49ac35253b90b57843b0deb0f0af24d223bc833e8af1e685a4e4a24cfb52c65a29d))
(k 0 0 0x0)))))
(br 135
(br 150
(br 104
(k 8 13 0x25e7b1aa0c59cd6d46236a38bbec47e46b3082a6449646b13784bd3282c8cf61eb3b24b2343aec2644bcbf4caa42a4855fa9536265235d89909d10a993dac44cafc46d2f4cc14529322a5aa8759c2c42c91aed2a48ca1a662fd05919c60e48ca924a25e0e2ce36b112314aa988a0ebf24648c153211b1f685a375323733aca544a8b320d3a247073d52eb11431ea79aeafdaa139444ae8bbec838a945eb71b107496ce2460b2351aac2a5aa889112164e5292a576d50712a557070ab6a8bb42e222d2ab8d8a52a4444e20e67154aae0f594a91f13655ccc8d8973e507998f9a1a46bb5189723c8510b532575f24a88a1cac9ea3d87a9f546ab58829537332ed0b97883a371f42c9fa924894942aee0ac3)
(k 9 15 0x9311a54b0e0e24aa951ae45190b3ec51c6eee4b9668390725e5f843aa5ead57c85fa642ecf62ed2661c1c1ed4a3e52646cfb61a8d721aa5ac652515630c935496af50ab838a32ac852a64a7ad0592711f68392342c3da0e24d67410a38da16a0bd592020df6a36abd5f20b985c6c619762e6172f11b237256487b24cc35ca8e329120e1ec4ad8648d570712254ace4a30d0b7a83ec7db0e0ef57c8c325641e66bb07b41d564ed46998ff5dbec194c52e526598a52ce4a1cc2247ba692e932cdab0b1532e5764bcff5194d41d862baa9c2cbb59c6e32b11768596230c7d8ab2fe1671548850bf52af47d92f5d94d2ce16b50bf2b92f3552615661ccc9316a6ac2d12a9176071a9aad1730df629aaca24528f92a6b27185ac632256b50974994647556b117685a444ad567d8934bcbf85aa58a3ec18a9995a3248cf6bb1525da4c92879529074a96a82b0c498a56188717659ad5320932f54a7912ab53dc2d731118611254b0d0b8881ed77230e254b0e0e0995d957231528dbfc315763d8c51f6a97f84e94b191f6ef2a586b9125918a9a1636c95183ea8c44438c1d867faec2455653cafa9f075dc8c2ed8628dfefb2322ad8a2ecc5466a71b11e53553888ab30cb315659d4e370b588fb11141d77231764295288c2d7e2735b20ebb17654d8b1b08fa9a370b8281529b99b0c294b141458952bd264ff91aecadc6c3e51e4154d126bd42826e4755534166777fd242eca95f9635552ef94cc2e5f01))
(br 156
(br 88
(k 9 16 0x494c542c4ee0e85c643162230e32b51013d94647c8c892a350a215532b5982e54988a332b5d886a4a8ca232b619111aa49546a922e8ca4a857dcfc4888d2a63a29d1f20b2b598ab2232b618f948c5ea22c32329323248901464d142ace166715a82922315258e9232467b0fa48a3b430a588a4a315aa938587320f3311e83a0c475199d8a78b9fea37d85a83ecac56bfd0b4907ca0ea949cef8694d4fca541e333b13f41e32bd0692445aa3e02689722928556c457640519232449a24048e94b1932c4468a025c9655550538c1c14b190fa388be20a7d474774942ab441d265e9230e3072950b25619e48388946468aae162648318a8ba8df6af23a47d2b5984050791a574923248e0ebd11d688a93be1a41cef8cced762925e883c7d573315a83cad8641cc31867fa2e1c5199da8df624cb324659c94808499667d8c8ab2cda2d51563e5861ec7759ab6169d125406464644650aad25cc615ba988941e86632b7235588c8b580a0b1110780a32bd6188ca34ef314389de9d24a316024ecff8ca148fa22a95190d2161568553c648c90e85c7c8ca024050a54c45671b)
(br 81
(k 8 14 0x89869eaf90932bcca449ea77c042948724e02c5082c4586b90fb4650e8f83c9ecab5788daadead10ca30e1a68a4a1130d345aa47d2a1571b7ab24449ea8c9192660213301132f9628fb2767b0795da1c318f943b0da2474568e248c94568fb8e91b48c641c5563fcab8d87161bd4489ead164a143be0230c61bbc5292647d86715c88687b92a6c46cfb9fc659211a77c8c3d57687246276a52471f0ae7cbd4e23d51aab07ca1d0a1073e4e2ab7ab0da29d13b2acbb91842aeca77d861aac998c353becce3e4ff1fef520234557230873d5235d956214f5a5b0c4cd3b558a7618a78b8f57fbecf21ff1947d1114d61889314c943842885244e24a95c99ab68955bd636a9)
(k 9 16 0x3e5012032324c5ca222648d688852a49d1074c883a457ab580aec21480ad532232b5216f564868a7468aa5aab3222274b57a85ac057ac3132216a52649b1aa4c9cc837d8f93fc6f2767a97a7b5d90b236294f985d0c6a8f956a0f330a92b471929f235525688b5132c5356032355907202d50f9405ab0b498c9344649a27cab48f846aac41aa5ead56189907aaf622405aa9320e3e61a1c452aa449ae63210685355a22942d6229918a9380aec2e4d183893444528a55caf63280895a9aa92f5eac3979e48587ab2461ae45c9927cd4430d727ca448f9524292323ec34eb455a30cb31667c8bb30cb368a34c523e9d88324551345eaa96a92323e5d97740616b31eac38d8688a95cc4446d661734d0a92e526a517268ace17192761673b489a30d18608568ae6bb9191714a5ad261613661af637010a949868c2c80c6d6616ac934480a22a961bd65e30c30e1a7ab24f91f2548b55c897a562ac44b0cb38daa5eb1117a5c91b3ecc342d6b012661aa56a66ab85842c44f55d842c2d660da4ebd48fa2292a1586d1aca1c41d767d98652410ac32ae46246ab126c383967250c35a8c348c34858711cd5649844aacb52a5862049159bd5921f656616b50ef4acfb41eaa20f2fa48870f29311b43b0c8d9aaab7aaa4618c37d861ad616b988861a7420d7626d0761956911de54ae424c54e0eab3cb14329127a8af2ccab7794f62b543da164bcff1ec2ceb30b4c9232b31b41c8dbd5562f4f51eb0761ad60232441bec8591a438f6106854caec7a907a190646c97294a9c1e6659e46ab11b888ab0872adaaa97a88742b0da29518a42c5da3685a44c52b617699316363d616b58088d3bc1ee2227526bb42c5e895bbe22c35c892c8c48acc49b0c7ac2d9305)))
(br 90
(k 8 14 0xf52366ac3447e366aca49f9662ed0b978c3216874bc1ea8f61ac63719055a4659a1682948ab30d0b2bdab0104cab69230d722531730c99a5f0b8c855cfc48973238081ed762167b5588f2163d9568961ac458a5e3c899d652f8d843aecc39faa5eb111077a84ac1c8d92f30e0eb9948b314d4397e2ed62d518630c43ace172f0a55485597661966a92e50e14d7ab0d631b0b155987078c923217190c94292f8cc6c4155661c1cd58090b2167b0f6c34745486195707a4ab47d8992a556c520e14a59c2d0e3ed0b5f883aec9fa0eab11ec358c6441d564649511e3dd25762548f6189b10ebb2cc83aac10f2b4aa5ec354bd421e3248d2f2470b4c8bf17661cbd530112f21d767d891aecb38588761ae62351)
(k 9 16 0x1aafb15e276bb49c1c15b07a49071372392b244a60e869070b385c9692428fb42d5e24a797ab4448c7ab55079a89b0c368bd64b01028caf68a1a2c5eafb17605568a8cb12bc8555c8c7ab0e0e4d5013d5aaf91667c9ea1a22ecc34b8d1599f28529432617650b356bd65e0bb9daac42b0e0e4bc5d95e2657aa513b6899258a141c562f58d8f53ec8595e7a9263d49f4b187271924cc9342d6268a141feb1a497a27e59ac5eabb928712bc56859906813899217e717c8a3156b368cec599f2f56ac6421621d86f92ce32344f92572913f5d8b312659a661719978d116668c34629ea48d2f86be427657c352fa09a3296a8d14ec68c35011a280ca430d0e2cd6230cff518bb28cc32ce5f198d9231f655ac52f0bf5d9567dcfc7d90b4697e40452b44f5246955599c294f948d763d52325f2b618bb157337d86192689112ac9cca4a87234be16791567d93b16749247432332f85abc555a28c8897a8d146430cf255bd6b24665f1b888858876196719099326020c57c96652aecc314a56c2e332f1f2949a2146f9869ea42c45cff9f8a37c92b59d0c6197624cc32ce172f8cb547a9f66186accc7fa8c559270b0f526d46c352851bfc852bc56986bd918bb1eb2b0ada49ea57c2d672509daed2652499a56f521b3b0f94050a2c55f2355892a5e95bd587071236488d12f31901919e5761aa872548cac5563d5862ac809bc7aa1c8c9eab15984be32f551c6c558ab2ce163d42ed0642e6e45d4f19588afbec4a9367d8b11e48795b0c558971f28761895499670b1254055685c8ece294f522e8588d1e587250bd2346d7a871126b95286d6a830d1b589c4ad42c66b220ebb0bd7ab0c4b8737ca46235670b97c46a2a9))))
(br 90
(br 88
(k 8 13 0x9fc04f510a4cb143b8de3bc779530124883a23392a4be8907120e9fc043fce21c4a980888ce4a92fa24a7330a72247717e0229e323bc989c42a602778af444be89222a729c8c2153e43444c444492e91c05de6303dc06460992a603234aaec55844aaca6112ab3ecc6434988ab18d124c5322ad1712260d135d9cc041bd565390e18d1f1991b2c4ac9bbd41c6a30d8893f24e44d052d18a3290d44ce60226e8f10a3fd2ea74ec23ca7aea1a5f8c827f59869eb112822f5119ca5a3bcbf010a7224bf1955bcc9b85592e54c44e2465112f897808f51319c9123d553111273dc052a44488c3485885a94e2214bf1910d576221257b012228089b92f518cbd51ec3)
(k 9 14 0xfb07acc61610b7ab0ca0bce1ac90ab5983f952fb618992a5e7111861de9749c93a9e9f844aaddf3979c04648549dec90a9a79df197982a5df19859294c42444bd468f197d9372bb1f1ea29f39868c50f5a8aa66e8cbcc79a8e8b8c30f6f3a79330a962bcc2ed72c39fbec1694e66eb38589cc2de6ef8889fa5c9faec4fe324665242e635d10d45d1f8590b779174fcef32df73980a1ca089b29ea23fc79966ef438cb216b315ef323ec35c91d252b920e8e861bfe52f50f330d2223f0b1662bde6efa0c347d9ff1903caae4642d6612aff61cc5923fc9f0857faac5d92d55877aad972309ca255e1de54a255621516f330c5d8991deab5991d3d477acc93927449ea7b11d9fa2de661a54858ab2ec77b2e461ea91bbd666192d2529cbd5e68780d2c598778e253ace762cc53bfea24c42a566658cb5dc650b27679859b2e630d5c8872722f4afa0bcc545ea30e621ecc30a953ace32ff21a8c84caccc398c2d920998c85550eb37795957421c9959d561b0b8881d61b231aa444a9cb5324cd235eaec10d3ca6486a1e46cb22e3bd0e26c7721a96aa28725532b330ca89394648ca2c95578434f645ce57a7aa5af380cbc869230f6f3628f38c86598b2b16661c1c658af7996661c6448cf362851d4f79d7633115c8b917b0d2524fd074a6a2f51020b357ae49c9c5220d67129ea3196483dcfc3fc88bccf661d7425cb3ae8f330d734113717659cfe335105cd3e465994fa9cb42ec869ed0b52856d764dc8ca7a327abcc2be1620632b321ac348911166af1fe85932cb5cce60305))
(br 84
(k 9 14 0x4bd6641d46d10b328e1b111e624687618799ac9d8851dde64cac49786b7791f141a5bbe162c5fe8759877bcc4fc1c19c633e9122f8d61f4a72dbfd471920e86a023be221aa870876aacc6ab0c3bde6838d53145366aaec7c5398af57fa8e320b14c883b45aab31e6345aac320283818c5ba78c58fc0427cd7197fa8e5a970633fc31c8d762f44468e48e9e173119fa1c1293f90f3f88a543fd3f7988742ac58653ca39a280a7cef12325e02ff099a8323a793314f599fc449f94f4fde68b9fef551bec4be464644ba0f1f20283cb48384ab552ef5618fb0ad8cbfc4b51d17d0b0109534847c6b2fc950142c1c29df64048cbfd2e30c9f272ff83bd5460d658c649286f4ac1c68a4a354858cbfc41cd510f1f2be730d0ea4a897bfc37c750b0109712a6f21e5e2156215a4692a6f30c4a90d404d6f321e96202f32028cbfd46f559b248689fbed0b8c82ce1ad50d577bd4779e6c588883d44a89233950447e1683b4459877cddea3cd8a3cda3114a847d2b072830d3d461925798ff43c64839e63cd2ad11ea96896c8c954c8792cd0a14c871ea96a543bdea3be5a6b79c06961de3d52b111eac90953be223fc1f65a42d0602c511105f448faf54f93b8f901445ded1518ff0853e92b070959cc34f524a8f95e968d549457c747d9cb446a82fa24774a8859de890fb3ba55a21f73f48c95cb58a7ac446a8a8a5b071fe2160f6d3d4e242e6e1ff2308552d514b4fb072ce4a48c42acddf190858e9ea0b3282a5c1e4a7d12542a46723d4a7a3f5396c0562ab)
(br 150
(k 9 15 0x5e89542b1420b535287f90aab4c8a5a9485153828874ba6421c9518b054b84dc1556915ec04598c32cdfe8393116661c644c51951bfc4a8c351c1c62aa677c052e30c3d90e3fc8cd1d3545d3e4d586a37d87f9870744462a170182ae48c9de1def54665e2e6961ea49e62ab2cc919e6619674b1668ccbe1618659a5427d722162ea38382f60e8517a41d2a9110bb0ae428cb348bd60a2e449cef55a543ce9642d2726e0a51a744155651877a55668580b2455877c444f9df0b7981c557071570b61885bccc315e5d923558225df0b798ab619e69604c93a48aaddf0118627c4faac5da362f070f3a7842a7e8e2bc9f8b9defb51877c0459842acd930b978ab27c5da345da6485ae454461c2cc5a58c32ae4e3cd07264c54b9769115e599768582b444f9966188d224c5558cb11aab30c62a32a3a5883c95053544491aa519623d462bd1f55b167227c4fb2cc31aa2567d4c8af46aaca3938a50b91fecb52a343ea6483a3d761f683a1682ae482b45011ab193d41ff5d51b152e254b9117839fe85cc42773545e0e23eab85b44a992354e4e3d55385c047d9312cc47a5e164c455acc5ca5dfe83c653a095929eac912a5c89762c442ae161e691c9c82c2c4bb16bb011fe18ab914acba88ab15659c2cf33fcbe3fc839ff359d95392c65221e655b14f518a85b444a98a255ea1e6859ff5d54e3226f0b6897c186957a8c9415a241d372162acb37fb2e33510ff989073fe333b1562f63241cb3166956484cc1451966c968c950ab1)
(br 156
(br 66
(k 8 15 0x1191f655b147d85192a995589f2644ca5c4a946ab629233cc4aaac3fcc6265e7055ec047da0a1e6ab2dafb628d54dc618c5799aa8bbed05868fb18a316baab217050ef315f642e0a5f20a18a7b48cb318b0755c9602196ff18ad517a7d1f627efb91986858997f9e65747d3fe0a5f1072cca56587fc8c61c1d7b2511a224c54b8ff0fa7798c29e7eb355cee32b106196679cbc79a8c4bac63248d1714745d461de5f58c4479bd5f6d12623ecaf828a34153725e2cd62ef8c87fa6ca31465f15a4a8bd2c4fa7b0c61c45898d5651987072768face4a26ca30897da0e82b0c5188979abc568ef187074a912ab055c1e9682acdeac9)
(k 9 15 0xb330e96b91468fb443fd4661937599112bde6b11fe8387f95e65c6562688f33be23230ef2ba77b2c26c839ed2abd8088fb44c52f4f51ea32cbd1473f5298b018ca5c42c9b3be025e851abcf56886abbc3561617c36c95df0117a65846b2ccb1958aac5c845d469f2ada22ac79a2ea3588a32ac4393ec505328c634fae422e8714e465590751d232031731ac5963547993f45d46c53064a919529aa1b4a32349762ac6227abec868ff42c4ac1e3e21683a1a650fb253555e1e6955e879abc79aacb32866aa8deac910d2762bcfb195884358a8cc444b986bd1463d966af5c879966af15679af45985595ef32ccfaf564857ac40f342cf6af3c8f54bb1441d861febb30cf34b8951c43da6d56bd80c147d89b15e7aa555621ca53d4950714aaac1870726d564cc157a3ec65c142ad967112355bbc928a550c69388bb2acb37789a9aaab8f8a32ad5e5e8791fe519668d2ad9719588619970120e8d0b330cf346c640ef91a1d96fb20e20ec35e891a7d961ecb357c15721ab191de7faac519861870b296ff2167fc1d571f077a8d56af1e65661628df6f56884650d5cbcc83a8c5190b41d871f123414f6494ef5592543444aade611792c1d46af0f655889254b979af5929d))
(k 8 12 0x65aac994648c9054caf425c9faacaa4683d6bb0b9b879abcf52f64a3fd071e70d08f86cec3ce1af5246bd3884fbed0b14659bfc8590d839feab65ac45d865c052e2167faccc33cc7f8bd32d4a978c861af44653ecb7dae483a1a2ac2cd6251a94d58c859946993ec4c9e642cff3ce771942893c1c28d56fb57894bedead12628c931465254050a07d8c9a226e02ab119404f6f312345df626e022ae0ea3578ab26c5cbcd7ac9)))))))))))
(br 123
(br 84
(br 85
(br 136
(br 92
(k 8 14 0x1f69bd848fcf4bf0fb9f826cfd6a3e53f33d8b190619f3195293726e9fc642e89b495a8fb4dd2d62848a1e754b4aba1e25e6696a9443e8296b1485c544569286ad60e7111985877a7a86a947da1691a5b25247152c93f42d1b1227e96b1314a9f9f3331223e53fab93f4b55d99838bbc775ac8ec218a5ac4e128f1232473f2364b51591bbec248c91c4e1246d130ae4f9f21dddf238fa8c89a3e33d094f43f5332d4e23e4cf3a88f244db6129899a46246ef96d85091158da471f4489fa5b1323f1b42c89a3e92a17233b92321e99d052d22627e668725b0b83b544de164f9153f4b55993711fa0d84a09238ac967e49483ccca8cdc9ba7299c661af3)
(br 98
(k 9 16 0x4e433e6e91d25251f242d6b4d2a24cd377e91b48c46dde19c5fa1e58a8e433b243331de339e61f51f37b4889c8446ca390c8c44e42cf26ef950db4464ce19c3e6668f85850afc8927f2d10b1989889a66974fcac9478eb3df64648c9b4a9bbc7d9479ba5b218d896cfde646cf32a24b5de475099fa3e464f13d8d8a51139f8b5a6a2485a26f910d8db3e6e2436d3d5251378e96d7ad264648c48cf3a893f9c9fb374949fc4e321e68ca4a89cfc8da26ef96d5c4291e3cc8fb48f550879a4636a3d2544c3688f2966f393f63244c09fb0cfdf67110a47bbe5abd1218ea123bd13226779f48991b28e42147218691b23c89a8ddf5b24214687a3ddf230fb1c4ef44ca61ab233ec7e3bd134790d7988ec34fb21e418734ac7c91bbd1351cfd1243c38a2692cfc51a670d838b090f839c44a9124ccfd43ce2d526691a268f04ee431f4a90d3ece2899dea34b86a9472123289bf4214a23a8e3091071dea3918853f6167321611e38db6470f7c9191fa710b24487738b544353f1f9fa87a3c3bec28fa8d4b41)
(k 9 14 0x21e7cc644fc8abbcfb253d44fe0e95028c7e3b9f64a1f4894283ba5a712152a4cdeac322a3d51a18c9990cb32250a10c890e6b311259a352d4aafc3bd466791d2170911e33a4487891a0ebb2267db3e3b494a8a52cc44d239faec48b3c7799e898c8a32827111ebb23acf8693b48c43d239ea6619e6ec37aad426f3d4493f1f70d3d42c236c8c38b3ca5424ee4353f839237aa557626d414b438c343593621e0e47cef33cee95096be4ab946ef9e8fb23699d061a89051224388eecf8e8cf0857c91267cf522a11de7da1e146ef91bd586d511324696a36ef4288f5a8799f54211f1311eef06d43c27cceba1f65a3e4c37e9c48388f528ef06326a3d12b58c8a50e2b58687111ea11e69192d839154b5f22bcef27c859f28f369f43ccfa47887d047c9de61cb4e2a592825d0727e6685907a98ef0c6b127c0daef298c75391a3deabd)))
(br 144
(k 9 16 0x1f2bf226b31136794ac51868c8fb6489da46fb6281dd867d2667d867a14a189b164aa315747d3b23b494a8a525cb333c898c8256a9a66a538889c54b526c647c8bf52943255e8518f92cd0a8aa859242ca9c4c99a56858215126f21c4494e27571f63fe1661867a14a18999c999f654d3b504ff89a8d8afd12a14abd3891f23e6799d8a1193e92ac909748dea29496b3d233bb153256d130fd398c689a9ac52b6c307114144c4d7a0fbad9dd86a527a315ea4dcef8cc8c64acc4aa1a12289a859227c96b0c8984f9ba562a64f4adf71d62b3d0a224f523e678773d52ab513d4ab2433d0a2467f9c4ef7a8cf508a39fe9728f5b1fe77c8ceec551c6c1dd8626c7186885a1a15e46e1e679de2643c87a5acf95aec4347c99f3d428a346ceec327a25e1ac94a87ccf48a9f2c3226cf508a7c3c8dcdd2310a438a510a6b2867a33d234d90b48cef5710944df248c8fc6d2e0ef4951f8d9dd4b4112325acf4284252b233b889b3d432b6284ee1ea521f237ab548a8c96a91f0eebf0a389b252a26c770969f54abd1668a94abf928bf14abd0ee5f8972257b410fa4ab261a4948510a224b347d6ac30b35089710ab33eb2444e2a529155084d10aa6c4d124544fc8ca538af632f3)
(br 140
(br 121
(k 7 12 0x7191a3c9729a4568258a246196253e167715e5050b479fe8b1fa1b48938951495629f0b93691f7e96ab309a0ee7522c7d20e8a966a1649251424d22a10c8b479c5135e889c8d0762cd48da3e16a97294b39b8bd0bda8a944f9170799c34214da1152cd0a5a9c42c4ee429f48aa85922c436a46529dca09625353f275e91348ca5628c51fe932822fe164faf43ac7c36aae59885d5cfd11f478aa85732b)
(k 9 16 0xee314ef429eb231414d67e91bec2cd2d3d57e4b448cef57628cf3ec8a9270b10b529f267ccc4fe2a7c899af54a67c4c2f6a2272a8af5222a2bd99857ae44ae72c52a28a85327cf936af6af234793f4cc2858a30cc558c4c30cc5429427ac8d472505eae442d7aa533e6613750cd42d69aa9bbe462bca12a65768254d2d14b5da69578aaf62615e2cdeac924692a26c54c91331489b0c18d135e90d61a94488b589987151379a9df232cd0a494a9c4c5cc342857267bbd471b1f23ed1b30d13878af4b64a8a899a1ebf0b387b0d0a08344d227d113849d47c854eae1550951843489c484a866a8510f28e928da16297354fe27156488314642a248493523b4942a5a2668db0e3e715a89fd5cab95e4fc9ed4d43136291b1f31348d0b23e4fe827c93e48e9aa325a23689d050b8a91f4b54a5052d2471f5a9c57245491c948da1642646b91574fe9a2e6c2a9c4c91a664d5154b6268522644c4fec2c396885a46a9a449aa4b3343e72715ec1c4cd2b5a8c94292525699be4c9499153e49290449a2630cf992ae4999f21f28f1f293a9986a55e9334ac5ea951d23ac514a2568f62ae42d4bd388a5495723e8b920d8b61408851f42250ab516ab92a616b5344972bd48885454448b3224eeb50b54951524a4ad1b4cedaa538af441cf94291357852c9447c4d7ac5a0841cf95ec948528e1f683151414767e7cb1542fd))
(br 124
(k 8 11 0x13d43444ca33a90b44d0a142954557214187cad1f283134758afd0fd18685508a14a88325425592718694d4b4fd25aa55c88fccd0b4ac4f63a9a8fda0c4c9a8952da719cc8d8b07061a152244895d044ce82c30e2c98684891b291233d0918795185cb449891c3cee20f2344d5f415c891d449187127284c3ca38fd058a12383a1624626c331496a2ab950b54285fa1fb0b9b8abc2c6297b0705fd5d1e51c564620e30daa912462fe26a318650861c2d1362bf68248c9198707266a58b9358bd778d561c2e5b25)
(k 9 15 0x21e8abbc50cac95a2a2bcbd2670d5244997a1b5432ba8c949c891ba94a1265095f51929138a96a0eb514b449a8296a9448a1f151494b4eeb538c1c869de46d238fa8c41e7e2829347c8aa865615f5186bcc5296a254b5488514b4b5b0819d669529295c5542fd10fa092241d2b25a710ef51889bbd2b87d044b9de41d9e914988986f47e0e47d4644d2387d044356a25751879fa713b9375043a90645a448989191bbd5e257151f63f6570726687b3d42d508eb54f32a28a843d27512c487d063b07a484aca507252fd20ed523a8a907455e66a842acc44e6a8e9ab07455fb495087141c2da7183ce43f477ce52e67823ce24a93b47caf4bd060f1d628f3122d51e61c5aa59a0e1c438a462b410e28a883a4c79946774a85184b9c61f0733c6d62836a55ab3986854d064a8c354d2b38c1c1064aa452b83b546292341e6623e1e51861a469989f5195387c1ce254c1c60e47a7c42887c8d1f0b12ad548ce5eac91ea9190b0b959cac21f414a97227e8962826f4162a2433acd43137e83150a50c7d2d43c2d61a7a98a4a838acd732b0bd2156a32443e8258d252a4d5422d5155c9414b53562c4c2d57225b2b4d58a52450cd5eb238390730c919418992d43d2350467a829395ae4919238f844d062641d232a70f33c919de56c520e9591511f5aa1e10f51c7d57a0a24cf89c3485a46f56a8b52c4a122648d13a48d524cbd1295052a8aa8656b9071286560ee50c746d113139f85096b2b9192b4d60ec522647666214bd9b8a099293282bd95c35e709)))))
(br 125
(br 103
(k 9 16 0x17a7117a8f3545095ebb14225d7ac31155690d4ae0e455fa24443e56a16aa4c252ad43526c911e2e423d7649c4d02192932c2ae9292929fc95fa16b1b4bd25a8af4e2314b923caf11b4f8929c4b94acef4d65e4b4fda9892a6a7161af52222a08b99af64a2ed6a8f13649ab5431918689a3644d1b049a34c39ac1c2269196942d5948d50939dce61a0c59695e49a6462ab4fd8c9290c99aa469f15a5250ac30b9969493c942d58ab44345190bd399270d978af4ec9dc9494a774310d4990d5d88ca1abd39cbd5a0bb24d3b134bdfa15e5ed4c4a8af56942bb12f48d7a9b04da1542112851364fab57ac38dc846296a315aa314b5354755c97a14479398bf2d46aa84688a16297e5917e853184857e690bd2d51e1423c96a715ca7c5096ad5a183897231a2c2e56a871255e91d5aa3c8796ad55d8c518c1334598d7a8f13e6297a7318ad54d8508d54893f4ec68cde2ab924a23c99ae53ebd498b916a7109b6297239ab4143218da1a852c24d877cf4d1524f22b4895a86324c9b50b558711)
(br 97
(k 9 14 0xa341e1a7722a4854222afd35692ef236172a17e85ca8468bd60e4dc68c6c4b5259fae62222ad126e4967f116a88a9eb0d172fd0f5869730711568b56be6322a0d58ad25a22e45a8b95189d7ed245ccb4f58c8ad13afd1eb1b909d48a844dfa839ab2d4343565b156884b62a778a14b67eb909fa8e5e83c34969ea86c6e322473f4bd370a397c3497a471b9087318b1b12e2d67e4960f0d1de41cad2cae486915779259fb5622871422233f5c82963288cfc9692d489fa4fd6b07388899369a9dc32450ae45cad6c23d66b3f14268bbd461df150ee4fd0f1120e9fbd55a0a14452e49d4c9191b839dc3465a10e4192e2fc550f5090d7a8872a24196a50d845988cfc5090f4452322250c54e621ca151bbdab2909fc95157e95a25a46ce30722a44a0ead0a4a0492a7443926b98394a2932f4bbf6320e7434bc2968697bf4878a525e5e25d3f1b908b91c4ad17e5aa1622bd)
(k 9 16 0x107354b92bc20e92a37194857a6aa6c4be32264d53692f46e42bb1aa344c99d8c510d62c84c925a9094a83b45330b11e4c8f5225aa50d162468383fc45aac50fd2d60e4b847c1cc623cef91af53641c445aa6320c8792ba794a20e0f0b1214465e2b42f4f58ca3c47c467f235d8629621623454a9fc45aa25307649dc13f4b53988b550d629115cbbc464d5434d15d90d222d5629726319222ac99488a91583b261a44d1143445c5496a4a455924451544da33f6a9733b25e3b864ca4b99f8b977c8d46871072968646e2620ec52e446d8b211ead10b985853a9c44ea31488896b15a3074c8c905acbd0786a3644cc9445aac514216622b931854dfa1fa89296862965e2963612d5cd0d5383c64a190d97a372120e528b94b90b115e85ed0ca517a8682d6670d88c1c444d1222bd478bd8d8d16ac8d361fa12f88a5d32286919693f65f116ab146a9fa3685aa2a869ab493d60ec91fa688d11d41fe0e6896622b9418c91930d1a2d52e4628d5689732d1a2648d119268c6cd591bd409297c344bb558a18d235cc45469f10d3562a4ae0e1aa9110d1fad568c1c21b116aa965e12541e163d4569fa9711ea51fb0797c649291527d0b7e8a523286cfe5f2114a4488f7a8ad4b89793e41ea654d1ef550c457a3552f2727e9ab1515e51c1d9221e2774186a22d521a4bd3b88a5c8c8a3a09a24cd3f88a94518ad1dea7a76d517a8f85c548e896a949fa5725222d597a764acbd85c1d7293)))
(br 93
(br 145
(k 8 14 0x8f0ad2648f958ee9b28c83826672d127aa1c85ea354486da849217aa6656730ff629ea3fda26a98c44461b464a7aa0e1f288a433d41c37a4a83b4488a42f56a88f0f548a647fa8e328308f5895324a6f3fd322a6d167afc92a32445ea44484a22ad3d5aa122ad35484c45721511de0f353543fd0b190a8bfd0a1b4cf2ccef2511e5c9ab111aa9488f0daff11e6ac3e72f568a343d525478850eead05f3ba8d8606f5690a9b08121a3ca367a84908a194867a3c67ae622222ad6a90921242652ad2425cb56561726ac245cca60e2372123683ca48d8163619fa1d1f117a867ab427ec356ca45b59f1b14288ae45e8b38dbfc3ba227a89fbd5322da7aa1c979bd7a2f4a127f1167a3e32b5)
(k 9 16 0x23cff12a3aae47f92647af48a9f246e0ec311e51b3c1dd6647847c1c979feb314b92a6acf6894b22a67ab48f5c91342c3e5157e9153fd5a2b6262f616930a389a36045d7cff7e947137ca0ec31254789115f49c855a51b3d421fac31faff11e07e43a460e1ff2f14a7ca0e914cc2d071922686883222b9528b959841a1c9fb0e0e46c8f5246199ea13148d859c85fef50d533e1244cef88ae65a4344bd668391367c269612b898b38dbfc5c9fe295078db0c3fcce2cd0e294de25f1108acbe1b0741c2c4d4e25c9de142ad9584b5115ca1c50a3e26cf8cad47e88f28c4b532fd8983390aa512d27a563f5fe9985883acc4452d47c4d9ebf17a319668d8f51a27ab54a320c6a91b18a56b564222ad541da20b93bb55072b5f3139d8869aa712b4952e45ca345ca84569ea3e507868ad1213c91b0d3d5aa294d5257155cced261fa6a98c12a5cbe51e93142b31264647ebe51e51c4c464c65186359c6dfe0d192b54778d52e526a50ff2e4d59e91128649ab632f91262e51b43ace163f4ad242689ead507cd0d5a3e4d17e8f92b4d16aa0f131164d88b83c6d8605196b21868a19294b4d52f173538cc6c509724d8c610e2b4eeb50c6a1598b9355272b08d2990e5188d24aa149c4d9f0f))
(br 97
(br 141
(k 8 13 0x4b9eb1114253887c4d164bc6423ead2533d0c694bd5920c551a5c2cd0a25cb38f9eac90852b66e47cbd5b52d388bd89ad49190f598ff67a0e4dca78a867a1c9710787a2e26a18ccd438a6e2cc3d4e23d546971377a93788ad6324548ac6431ce4f564c3467867a469f28c3f88539acc5999e33e1e8b468c541c678ef131fa878a38cc7c52a2a4358a6ac44445296abd52e117190fa4a9672d0634b91525d3e59c7c0fa9f22e9a94bd59210a505aa3adc44652e4d52559bcc92a22cf0ad599362b52525489b54f545ca542d113607d2250aa533d162cc50e1e9bb3c4a5eb235094108b89c644d96613dabc4d4345c3ca1a33230cf4f966294cf45cdd6a1424a95a42acd9246496a3e4ccc58cbf48ca3e7aa8c314adb463e4dd5b7ab552f21)
(br 133
(k 8 16 0x2e4a0c348ca6e22b194de927a9422665ac652149507b8ab4688d1495fefd2424b5f2d5166779f2868b94360e246d107ca1357245159ba8486ad4459670f5690f25a879f2b97e877cdc978f977cb43d51677c3daa871065f8715a89bad4bf86848c6486ad488a5abf838d125ab97e890a228b2fc8c8ff9085262b3788ad55a121779eb0f2d5ab4d10d5a97e27c972fe0e21e13e45a757f2517eb97e81e51945afc4551622e6ea156af45ca5a4b62614190972bf928a12f44ccb5a4ae63226a295a29f1a2b39b88c921649dc5faf427e6e4dd335fc461af3)
(k 9 17 0x1113546a84fbcca3869115cd044251179cdc88a0e47c47e83252233779afc7c868a1b4183896c1ca389868c7c10ca38fc35e6c91021a28d09290b24b55681f99e9f6a89d3560e2e4648c9a699ed551c8c465a25f9334bd924356a464f92324e8b0ad5727fc4dfa34484ad484a268a91347df2c96a864c4c5ec342f53e1fa5acbd671979d2c5fa1e16b0943ca197b1908cd5d9250be55a0d187c942e54a2e45a9c59e494ef20c41ae5f3197e892c3d0d21a84a1ef56a833d7e41c650f1f243daa43cbf4288567cde22038ae4d588cb4204b92757e41c6441c3e0e0bd17a2f6a71910ad14e8c54957224a42c64d17f854da29d1f24b622b91213e5428c97268bfccefd0a14e8bd4457213c5717c8a9f26fa18ff0c94ea6e3e4d1485fe851929323a4391594a851133ab4508a14490f688ad19250be4a51115a8d196a26861dcad14252b443e5114a5425aa24ced5096b55de142d5af8931a2438ae852861e3fc811f28aae57ea309d13e9fae468a7ed5968a9a049d0deb98c8bd10a24a715ea7488a5a5eae57e14168a74b93552987c1e263441bcff89a6ea11fe56911839212f49bc461ab50d17fa1ac921a2529b9722f61b4b978b943452cdd3e0e337678a1d2c295225aad7372869b935a5c4dff1979a2c8c8ce5694643cbf83838ad4a3869072b45f9078cc353740894c3c33ce31914268bf4ad4e8ad28dfe3d44960e19f3788a848891186ad5aa0d5a4c1c28c859991147d6b0d0d5a4a3e92cb420622222b586cdc40850a6f214e93717e4192f33869ff197985aab42b6528127419d425a85751bfc9499e28d2541c90bd4ee4f91177b56469b)))
(br 121
(br 140
(k 8 12 0x7721a3fcb96897a9f1721fab9689375f8b967acc11f15648975c897af45092eb9678c912eb947c5ab3c24ab13bafc4696a15c81648975c9ad672b0ee4f8d12e443a844445ca859eb50a143b24689729759c6c2bc9f4b99225d7211abf44464972af17e7717262888c356a9f418358776494210a4f41b44af10d3b8990fc5741afd670b17a21440a957e4dc83628c50e2bd5a856af451b14958cf6897a2153ebf14a4f97ab53a890867cad8a44452a15a23143f4e28f1f490a057abf92841d8a9f18acf0cf9b8e24bd1b4ad0722a4ec8ccf92af5429b0ae15dfe22aff2bc2d60e8a92e9f1a288a95721730721aa5628b50ad57c5415d5e1a4577facd920577f95e470b98a94a839bc1bc9f9b921898b553972975e8b517a5c98a5a91a2d63a6f1215e8134d2a15a915142b55ca5d9e8b)
(k 9 13 0x2e446d66d117a0d535d252b5c86aced1f4845cc452d68a5c213351233fe931513767a23255e87f8cf9bc258a22c7ea132b5c89f33c4e9fe44c7fa372567acda2a122208b67cdd2935692284ff1171162845d2445cac19ea12ce572913745845a7e93115c91f19e26d7b091165ec844f88b16647a6e6f1186ad468a4286a228a92945511435461de563450d1725061a772964950d99a6e9f26e4861ab3858714dd2524242e230d26e86a22c52e44a60e23d292e4ff92a1ad13581c64288af43fd6295222c510b4dcff90c9433c859095148622425212c49fa0c344de2219e5290b215061ad14dafc1ab1342e424546ac2d4222a97845a85ab2923e9b86b28c9322e260ae6ac4d0ba4c855a257096282ce83131ab2921612645a751b116ff356272168894a72356428acec3bc2c3552e8a92b67a4c4844a96a6aa0e8ad06768da8c3f9158f95e4a4d125f2111538d04a0a430b3aacc15f214b8932bd6667a2e1ac9))
(k 9 18 0x5a9925fa7e4999e09f4bae45c99eb519e33e76c9358c90c5345aa5cc3c931194b4c9a98b9445535fa7c2b5925fbfd161233fccf9083d64288c3c3bc9f33c89bfe4220e89a7da32d4652e2428cb3d42c5077a1c2a71f8ca5a9f4b942b91fe435213bcff589234f848dde8727d724344f5de86c44889431967ad4214a1678cf458ad246f54fb2636a31232c44191ea5090a94f9419075aa644188f2190f11e7fc8e5643d16871321fa875096a9f62847a7695a9445a567fa64298f913386c1d329f5f8569de87099a3d3ebf11b3fe32237190ef1c51f117aa1ab509f22a5756949495fa4dd251f3330868704f91a7d1ea15e87ca8456c64355de465f30f1727a8f5224b90918cab52e21e23d5a7ec550750af47e9aa27268cdd0d3f468b562a1d4bd7ca0ec949c2c509724343b9422b5eb296484a5eac98d846ca44255a94919284879def58db2451ae64612f192e4264ad868a13d4ad40b25261eac926c3f4a345c4c688856484583f4d72f43b255a1ea5f91f3d51ad125e4e5eac94ccac1328d688ad10a53c64d110f4c9a2f564c6dfe2fcb11a24ba4c5f96a1213d55a525fa576487f10741942d1325267508d285a287121444ae15e09a917a95c7aa1a93648ff43c2765e48dfe87a34969febf0ea429eac968a66162d4c9212888ad41e964dc8c435925a8a10b984ad486b260e10a49b24524eeb52855b2b1a211ad150850a5b2108b50c643be7a8ca1b115a868a142355a68abc3f916a164c6d9eb3))))))
(br 90
(br 100
(br 89
(k 9 17 0x1332b2630b216fd0ff9689985b2c42d3211b19434e2f313e32c869eb1b519614a42bccb8cd448c87b56a1b214c8ab156f312f8ca8648626cb12d8c919436430b13d435193d8fd3bcb9435193d50f1bb798413e9ea06123d48d97232caf25e7990ea727d0319a884fae4ab1727a8ce81a08ad24689a1686a3e9915689b2e62282b93d53126e8d97319071659314cc352215a838ef65cc42648495e5219ecb559098690b292fd41cf31dea8b2d727121a838b94650d79855c649ac4c77a5f0d6583297b192e5fa9127856a7c21acb8c8b9103197ea44b09fa25e85ae4ab968af32ea22bccb21e869c48d1e6fd94a64c34b20e7a90d464172f328e327aa0417319798cf2e59691a688da1655c1c28cab8c9725061af31314352a24556cb38833cca912e5fa3d4388f540d44434ff2111a46d0b7a83fa548d65cc55b1525630d968584fd418f9c5e61c4913d44f92343cc63642c859fa512367e9e72d7f8869c49891f33a24953d44650d79986cb408ad0e30711f56bf45e8c38fbcc8c8897e9decb55895a169946c55a17071224090ba4bf48c9fa57bcc959566192f4ade64b55185b2d72972127e95a27e32988ad0fe9525685a46f512a4c51d56cdd02067c76433d12ba8a42196b248c64f5216678cf89cc63610b3f642256133d3d418491a1a5b19196233218dcc5fe12a9727c879de679074f92c7e9de20e8dcc4e28720e44838c1e62196327aa455685)
(br 119
(k 7 11 0x9f33c6aa0c4754111e9725acf898a4c4d0d48425a8f10b5789cc5aa12f414c454d1223298d4d2e67c4c90a628cc8e36ab2427e84353e55cc5aac30ab90a3230ca990b61aae624bc41a1cab4b899c3425e671908ea5e67094859ecb)
(br 94
(k 7 11 0x4f99f1b0a73d91267bf45789392f2b538a4a54448e22247153c641193dd35151c54f0d45bcc22522868918c838c65ea44c951c60e1227115348a25fa292954341c51e0e29144c65e6ab11342e4212f0b19e6310b90d252a22aa711e448a989e8948aac48a5e3241ccf12238c5442d2a9786855ccc33e4e8a98deacb)
(k 9 14 0xab8a99eaf22a67b2c29cd25792751889abd322ad2d1e655abc4bcf5fa2bcc32267fa8c799faab428ff19e7fcc4619157f8fd67c6596890978985f42889bcd5e25e6abccc3232ff65ab420a89b2d0228caf33c978d8af33d1b55b144248b7992d1ea8a884b150b0710996bcd5627a9b8ff27af3a5c2433e27512128ad0c98a2a678cf3cd2e44cf318d572d6583150aab07fcc51650d5ac31f63ee863153125e36a31134250b9e885aae92f32167f862a1527a687f87fb15568525e55c9e620ab89a152767885a74ab1864399e559ff318a895ca48f99f134bb2e42951318d91f4b60e46d076288d913a491b8fcc55a454618fb46d46215174311b2ace32d8c8c53d441c628e218d2a5c88589c6e5a1c4b96aaae560858d946950ab0651dd5699244817e8858db1410a2ac4c8fc6cd55591b3ed135185f61ab6429f0711eaad618a0a631b518519a44184198cf6af07b8fa5490890ced1357a2de625c8f0f33d906950f6678cf4a98c6191949cf61c4ad8a88c9ea81186799c52e2a7215847167a2d960ee56b0c49c71518f5618cf2bc38bd5171b22a67a4242c8aa455ef311330cf630d2e6787b0f72f187270e29708d1c65f1524228c9738b3d16cbac845bcc90a0e79aac389e622d5ac32421e6638f893beceea324e52c97c9d15989271614bd4c93d3425ce225d2a2ac97a5cee45d2e125344bc2c5364e4bb1642cb288f328c44d5651986770ff27d1b3cd46558971dc359568da7d871f12755a1618c4ba2a8b79abc24e8f98a0e4b94b1566194727186973b88acd52745b2dab0d))))
(br 92
(br 119
(k 8 13 0x2cca31762a72d5589f2ad465a52d4cc6c25e5aae830e9677868b0a3eab1f655a8c28e3e50b0e2ad5037a973d8688daac5599e21d876114661b562acb2761f6a32cd3e45489aecb323acb6791f46c8f93b96c4d5644d86fd10b599865184f94155abc4c99ea114659a172d8d83ed4659a7ccf23e57a5aab2624887da1c8b50902c37e8974552d1670b11b5189759aac5d88b99966cf14652d3343916c365c642ecc397867aec4b59ec37e8ab24e50e2ac3266cf65c242cc96c2d23438b36788b22a87618599961c48155a5c988cf2ae5abb21691c548630c61957133ec7da46146fb2771316655c8e5a2ac9f15665b3c918da5c30e5e1f6cf8d8cf30c9196aecae9f626ea1b3e36146c308f8eaae4715b091b236b330c8a986cb2764ee4e46d2e8aaae3e30c938c333cab2ee5b131378a89796c2e1311)
(k 9 14 0x79b3c4399e264c6bb031cc59ecb07747dfa79913282f319e8a98d96ab153236635091b1fa8da863250d09798799ab1f0a9cc6361de0e1fa93cc5ab2d55a7c23b317e8ab156972ee22177119191f1fa25e7b117991917655c1cfd176454bb88867aee0f230c38f88fb0ca5a2acf89b2c45951425114691f7e88faac185325092f4bb2c9ba463f65f4b8cbcc88879997374bc839972d8c8a8a5a8ac1c388eefd32e630ba4896cc50920a85850d465241d4384845a8452c973b9431b8ca6442c4592f1950bcc13e55cc45b8f90f42cff12e4be969f292ab3b885a1c43a644c9029f50bf42328a8bb84cbd0e7f956297510468ccaba5cc5090ae2ac199574b3b90f1967b2e56b316630d5a518ab28cb347d318d8c30ee282ab8f94485986bf838af424599418a8b325e99a2d5f19798466624a6a2a09c44399ead12ba88b31668a92b4dea27112f59a463242cab236c316661cbc45966cf98d6493895a0e7120e9919eada887fb0c25f4b3ba0e1ff4ba8a643b916ad9894d23a97a6612516592712218667b2ce23bd44a4a8208b99a56cba8c2415661d2cee49c634ac33cffa8a4e8b0ab30e967765cc5aa12f133318da67190d555987272321c66e0cb30d2f33bb8998ad2fe6e4ce329779d46230d))
(br 88
(k 9 15 0x93a24939774da98938bb91a3caba4bd48ea9a186659568904acded34d26f597a8449b44ca546a9575d1562ae1661c56621eaab354559762ae4f690d54d90b30cab449237ac5692ef24e46d2727efbac9aa42d275f899c7527a8c3432d1b7a8c328cf30ee21dde4db2e1a136cb22226daa5192b1dc9ba6d9679c343bd4665b14216362ecc32ae223bd3145596f53c861976812ac0fb979c61a62a8c4d85197731408c32265d9ed3a1364a96556cb12a5589b2fe1af31961661ad5a48c31364358618c7b55c443ed1b6288daaddea31562830b86bcc1fe833cd132365598e7624e8abd57a2169daaddecb44841bcc4bc77c6cee46d3ea32363ce1a4353146cf37f9aa9b09f3d87725e36ab1fe558c54369a1fea31de3baae62cb1237a891a1c834a9debb4cc842ecf313747b2d7a30c8ab2dde10765d4c4ade645597371e62575383aad2a107445762ec7fcad9695055c458642cc32ad96ef988659e6ff0f395aac7990755a7c658cb55bbd8a23cbb1dec3292909de83aac49d155e92725f1577b2dea41cd529a8a907456824bc418f7531867fa5e77a5b2c4d897d258a4cd2ba8bce1b090fb518859dc635d8439467718d96798bb236a332c8d996c3ac8c310695bcd7e26c8da0eab1062365f42a8cf303c8e28f4d90b256869ec47a6de6bf4f92f07147c2c1c51f2322a2452e43d0a5455d4b62283aaca185f2da719184fe0e8f89aec2449b25e2244c851c60ec30544e28f558894d88f0a18d98c3291e23d429f24f2b3dbcc4788f2f9094b60e11e6311f2b8ab2d7a2ec51a8419d862ad77111771b1336184e902c350b2ddf19)
(br 132
(br 80
(k 8 13 0x77c2cf32167facc959de21d662cde62ce162cdfecb08f8592b2cdfebb19679879cad4b296cb1531c60e52de652c388c73765cd42665683838d2de644c43cad97195984bd1d99b2ddecf065a322ba2dfe069389fa8b4e82fe268b12e67b2c8ca26a1aed023ccfd1358a8f33f6967b09d389fa8b2929b1ff0b23e7f9372334b67b2d662b44d50ecb2165d8cf65a0416743569fa24e6721d969d77b0c24695b3d662b442cea67a0425dfaff618679232cc62b3d0a16b95b3e4e4b4814bcdc9ebfde69f1fa44d11216fd2524092e99599110f6fd618ef11f1141c8996630e0efd5d885a5c3facc13f2714b8ca56979b9ec7f92725e6e8b22a9b798bb1674b25c9d2268f1668a8c367cdc938cf5d90b4bcf4099a3e5ecfb08b326a97b3e6e4d5fe1ec8f19e8b18697a9c6596bd)
(k 9 15 0xd52545f99e2ac970e34b91acc25d3e6789f434f60813dd2c9f09890307a5b3d662bd1109f88b14d555c4c26285328852f5fe6a91155888cdcff13788af5670b08692a814290d22721579215262244c3287b40c6490c342156645a557af32329b9de82851966ff15395a1689aae624dc59c65022ac2bd567b1de45b3e4e3bc5465e2569ba5f1967acc5788b1deaf59a04354ef55843cbc89b3d6731a5911166711e63bc79a2c43ace6e4bcf3a59444e91942d667797b2d0a59c61ad54bb2c12e630cb7f8cb67ace562f4972a64b4cb7face161df0b0cb4456623d7acf898f54ac4a6224a5eab312abd91aec464f55e8ef0f588a0ebd5588b13ec54344d84d9573d43512256ab22d0d4aaf5e62147990742a5477c64465e70d2224cbd47e86541cfd3ce32568ef7a84acf6ad8a8813fc7aaad0acf598cf4b426cab27d0a444f33552f2110a4a90798890bcc4bbf483a163241c8ac451f56acc2167a1ec854aaf452ccf7e91156bbc215e641c89b563f0d6188b1dcbd3bc95a3e97acc5ea5677b3c1deab44879a270d3d8f325ec323eab599352f4ef6793c30cab448a9aac86cbcf64dcbd186ef67c9c5ea1a2ae62156ef13d55af51230cab8392f21cc30b641bfc779feab598b33bd9e85232958c32accf77a1b1518625477868892a7193d4619e70d5e88730cab59885a1ccf2adde9765897bbc4caccc52544aaf43148f33e2677c4448e2283bd43d8d5859fe2cd1367b2d7691))
(br 136
(k 9 15 0x30c46d37679868b0c33ca369f2521eb296188db3cc345867c6d3e5713e27e3a32d4a252fb30dea811866793ed52166597610ba4c566e3d467a26362ec8a9195db3c4ba2ac394acc26eb294a923cc9b2ed2d2528d879a9d1323ecb52d76322362ecb330c9b949ec5d9368f7aaf45999621c9b22d8646428ccbb4cc4456628ed25021968727c5851965976cf4785ea1c5ea7c1a6c2226628cb3e361155748144cc421ccf658891f6cf61d25aaef1294dcf645956205762ec65a165da0467aae92176fb3d422c9f629ea3d5771b13632ccf4a67a44c67cdc8984292efb9ba7d8a09ba7d8afb32dea651373ee9232cfd42e7a32cbb628fb32dea8111d4a8cf27d5a19f1d19e8b19e4ba7d8a13ec549deaab9086593646d3785cf412338aeccb2ce5e4fa16216b332cbba9c6432cb326e5e2bb1949cf64f95d85bd57a2cc90b2c5994649d965da0449d964d8cf5da3c16697978bb26c43ace16146972cd3e2ec91a8cb32159f1b12e67848e433d2d3311ea8ed24a223f5d1b47ac86b20bb4acc51910ac596aadde19f310b34bcbd0b3cc79c14899e625d67371462a31328d2e33d3f4bd76fb1e633c9b1134bb2cb3216f39b851a1477a1642ccfa8a5c85a5ebb7d94419f3313f137d89b4ede64653785afe1a99)
(k 9 14 0xfd3cc7988544cf37fb2c2ee3632cbb3cd0b408cb42cf32b8cb226bb7fa643cd3a3cdfe2ec7faa6978db0c619468d8ff256a19c5e627499a87371771b256ff65b3c7ea0e4191e8d897cdcff46d362562967b22e6e1c4ac9ee36cf12b7f8692966e4dafde63eca18cf79cdc79bfc5690a3892d8988125e431b61a7c8391b2564ad76ff7e9e642cf321c4590643bfc7992d7fc859642cf31e69ba26ff25e46e167faec3d9e6858612edfecb4c8fd3cc814f816e274312989c1c7fbf44bd1f0f6bf949fe2164d697699bbcc15cbe9b8ff89c6c21c978f88725e5e7fb2d8644c89aec03daece2ad95cbc52cbb89c1c958949ec20cb6459c696f31329b89918ca5aa64ccb6264c42648115ecb51091d9577211233538c6c4582b88123d2c27cdcf64dd4b4382762a7fd0d06cb67acc5d89bab586266a9b0dfa1670b266a9a6ec312b4cec29b84cec28318ea6cf65885a649f0b397a46a9b3e36ef1234d9231ff0b598713bd761c477a6cbb097599133bd76998d8969c430d0b96c4e0e27c44c634bacc8a89f9384dd1367cad2e7b26c8aa7a27ca7938489c59e8b798b310e4591ecf18667a5c438aca86cf4590748827a1c27a3d4a71186a986312ec37d8439164f11647aec959de9767d843fccf49d1642cff33c9e41cb30f6cf5d90b1ed2e996584d97646d672f12b54d9654d66ff22a4b84fa2c7b93bcc45a0e524f644ccb4bada1968b5289750d2d48b0dfabd))))))
(br 78
(br 104
(br 126
(k 8 14 0x16661c6c33d762f5e661c4ca48bb2f485b0df2a11868a8679e62e498a6af96196c17af92e5868b12d67aee264d47cc944c943311498aa63371860a2f9499e65ed047997a24c42acca4a4a21662bb4ccb616bf20e2e62a0a09550a27d418ac4d460f6859aa2fe83137988dc1c282a128285909499a8b996c4ca5a371f61b245d8bb132b397850626bb2cdfe0b32ee93136789ca927caec5eace1622692d044b4fa17b255cd245ece5870f10b4a9aa0af649f66a30cbd1925ecd6821766195f0f9c8bb30c5f9765cc4d1b988c31865db3c4f99e61c6c44a630b9083254961a84678bf324b985a4caf4ec12661ae692a0af62afb03d9f4a9c1c9591f4bd2b4dde6b31fe61be50a1f2bb1feb3236cf2967fa36c325e67bce4a2372f236ff1768d9f6cf1252af317f9f68db0e2b19)
(br 138
(k 8 13 0x49afc24ccf5fa1e33e46bb1f633c9f398ef91864d5d0b1b07f4988724c8cb3d7624c8ca7c465425fb3d661578dc658612224507193243989f4192661bec3fafe170718619e91aecb324d2e2724a5722870b8ca4df6166931367787b12b7c9fc9b59b3c859364644dcfb490fb2977b0d420fe85a4c22c7f4294249b0d92ad0b488b49afe161494a526bf7d8874943ea14af10b4ad7e7da4d7613f1f214859f69311622d36a10ad7d8f94a54929d42ef61b54042a2d92252ef5097ec314351d76cf4ee268d82059eb327c4da3650bbe4617238a4c1432977b0c5c9de8710a7aa7df6a3)
(br 144
(k 8 13 0x11b1072f7d897bee4f0d17e215f62ec52bece23cca114645976bf3ecc99a82ed7e64b55253ce4e33cc348cfb2366ab25df1318644d767d85eb0ccfa1859b3c8db0cfe1672f3fd231432cd5a51b3c918cf8db0d36246c377c3c2bdf63ed763ed4611348d0ea6d9444d767dcd55a1fe33d77139285893e28d924b51f61d345d9669916692af428c8b17a579ee6a92b3e3619ec92fc9aaf430d2e5f9c42148dcd4a5495fe9b79c6487a32649232ccc9568930fb2fe6291aec1de5e87a5a5facd320f24cafcc96a82cd071914ec917a2df4351cc2294b342afde70b)
(k 9 13 0x7aa349a848cd525176f546c1c42885928bb7ac2c3ccc31873583853bce1a43616c90c37aa162e44999eaf19e61bd61afb0fb51883ccc7da8eca216af1538390b4ad6717a5ca2de651d954a50cff17a5790b3cedf6d2ae42ccf578c93ecff0f64b99eef3b9f44196620d9e2f459976932fa466a187571667719e79a16931767f8af85a0e4b190af7d88733d463fd0b0f546a32cf256929eb235d88584bcff7aa651a7b0853d51acf59892923246f94399e8520ebd0cf2349f9de7992bd5870f0a514aa39785ea7ccf30e361665dc8c2e51a0a3a4bd4e3431e60bb38bd6462ccc38dcd44f926256cf5d8cf519e620c9f22d872712f33df63ed1b619e719838a330c116c39ac1c59bcc5f976d5172a0a922e549a1a4e2eddf2502ee6acf83a4a17f4d0b348cd5e7198987aaec465662cc3d66abb919ec519235da1c519662fc959358dacc929eabb468a34d91b1665d947138cb3c8c8e22728b3bd4641c8cc6d0a282f56ab0e1e2fcbb17b1b1f65f8f99d8bb438c93ec49916bf5ec1c5f85fbd47ca4a7aa450f5d84fa1e8d2fd669917e61925133491322657f31262f95db54618a120d6614b195fbce172d))))
(br 100
(br 119
(k 7 10 0xd513f4c429a9dc855acf49bec49a464648987d8ca1444d2390ab6362267b13589935a4ab4216268dc65fa2423f52150d2489cc5aaab10b3ec82a167dd0e4215645a14939c88ca84b9045ccc50957357cab5fa1133128490ab5aac31095692186a3241490c2d19448569728715a5ca4c24e42ab4b88f12a24cc382ae47d8ee4baae6210542526b904ee42fd49ab439aad9ecb)
(k 9 15 0x959f72142490c2c4fc2fd3f89a5c8292e67a7e4208b4dc979ac4df2fd1262169324e85b2d2a216933cca6a529ca82cb5e8fd7cae465a0e12a56947154862622a90bec838bd8a895c5642cb3f91a10f9c90f8acac8aaf46aa0ef915a6a9967d891b5627218586199642c2141971d9bc56268b90ab46aa0a226ad2acbf8a88b42c2fd16c3027c4e3aab7c8932ac8ab2d7aa17ed245f879c2d565085f32d3f44d5a28cf3226cb19e4151b79cac79a367d8cf1e59624c49b2c5f92758bce567f19625cbf798bf4995618655ab479c4e430b4a91b22a82bec8d9aa4855a1ab2151c4c618937d9fc5ca348da0e4ca0b0b4f8c31073561313156838c317eab6ac2df33101f50a3fde7130ca379137f99efd558c35f90b29c536ca9a8558ac4c455fecb56844e36ab0fb30cab83a364cd5a3ec7da365f25a46e2b1351cd444e36195135187dcfd1356c8424556236534cf7dc1455a567dc5642fd4f830d0b44e42ad41c14315112508613ea15562a655c9c419733361bf5f20914f99efd21693085838657eaac7ea6e257154d62622d4e5cbcc4d55383849a859e3fcf31432b22e2acb5ec641861fd2149ab484a8c559864999ecb1e69cc2d2a3ecc32c4534cf65c8428e367d9e6658cf4fe431913e9d88f458659e67990c2e0a30cf309153907590af559862bde67d10b5689923cf3418810feb14aa4c4ba0e1f59ecb0af2f45ea2de6262551e67f07d2b502cf65c266a30c42d268f1863ed132ae90c2d26ad1357da36a317e4990b4a84a9fd7a232bd15a9345bcc8597a14b4aa4e560918cae47f8fead45b2e2b0d))
(br 92
(k 9 14 0x5b3cc3a9073f60a1fb0533df64145299e4b957aec65e693176658285967f22b0b115949051e6bf3ee62fd49a544b5165d9960b18a893849c5424ac87d2492a644166245656f30929fd3182b2d1a41465c543fd3265cb4285e665c261610995a930510b09749cae0b31095ca44acc49492b42e0b4949a85fa3f52548c4b897285e60be3ba3497658f324c9f7ecac13ea33f43aa5267b2e2a28cfd82838a0c49a842eccb41ac64b498cacc5998641495c559622acb41e4e24ccb2cc83a3629305658488e33f7db0dfa197270f312ecb95c2c32d0b30e5a4ae0afd848679c4990914f99efd25e4560e19e717e89941e169308b3f542b308b9c88b244459c5fac327255c918a94d7ebcc22df619e8f24c1b62a67a2cb35088a9faa14bb2e32bd0fb839e6658fb4164e19649c145fc5616196518b327c8b798fa2567da169f122b3216799dc8b49c14498934795a518b322d9614b41acc48cac989228b79c56330d1f622a9333c91b0e0a19e3ed0d61c152222acb11561bf542030ccfb0cb5967ea850f089618cb9588ad2617058487eb0c4791649bec6793e3f5269705ece60a8aa4433e3619e6192715658c37ea84167398284990ea310e49b2e2ab18c87da0a9920a918937da8c7d94a15f49bee2a30e0afd0fb4a84bbf54a42c4a5f6c32928eb3e2a524954360acb98bbc1665d97e2ed1f0b92861aec5f92e5d8e24cc2e0e15a9584858aec43c45c6526ad13e24c9f5f942a38a867987190c32ee3291232126bb116c342d7f3105da1651498bb115286496966533a2d0b61a85faf9)
(br 88
(k 9 15 0xad17a3cd66a11aa42de6bf059afd5a6a83be1e26cef82ab4d55d877c54b3658ab14282b0c7aa4682aec5db543ec77c15763be2a2ad66cb2cd2448d415587f98685c950d8785195abb0ee77b2df615ac309b3bd5abb1315d84dc354acb82ce48297e049a94ef05658f34f8a13d57a24c8daacfb25e56c144d9ea3d55ac31157d836cc4a51ea7b82b2dde790ab4f8859253d61e1660abb7797a32c659ea4baec1772585afd66990b365a0e284558975fb545f95650a1f074a88a8cb30c9782bbc9194250d0b3be0ab35685597e82acc5d99632e4e2acbf859de30cf31aa839e6bf1e665c16ce951e62a72b65865c149fbcd6620acb77a86621e6bf20f0f8692f18691c1c5db54598ef55b2deb0912d4aa1a2ae4a2cc59893ab5564842cd332d85c948592d55c1d7e4950710b92cb44251d5692b86c3c839614a88ea922ae6285156a156850d845fa5aff92c8d762aca1077a155621d2550ab48790b96c1d86f910b598ab1569f0ab8a92b42e42b3928f927c55a16b38383896c185092dacd0d0ee25926858b355937217993f1f64993655946ef089aad5a25e36485e6b3618831c485883878be7720e44d1556885a572121661cb64af91059792f43e1629a829332f499050f64bd26997facc8589594789aacc315737921a3c2e4a8d8599ecc3036a66160bf217da4e5eef5d9153d4498ef5d844cee851ed6623d366520e79847da52192a847aa723ccf5909c57a1fe799267708f7d95645542bd2a66187a97ca198897d3441d1d4a2c70b28c85a4c20e16c38abbc3b87f9dc52a0e4a508930b651a34166424bd76832facd9719)
(k 8 14 0x196f50bb32d56950f55fa7c5084fa2c568fd98942ab898a11422b5329326241d42ab8592d24a4b662950772ae4687ab5760ab849c48117e47c83a172d44cc5250f2ad1fa1ecab42c9b27841dfb0b15a2bf213f57f1345848e2aad2169b77a8586f90a73bd073cc1966a82a2acbb0865c847ac54e257d2f51ca39de30d479fa4559087b0d2b28e97bbeb226c4dbbdea49ccf4fc51d96ef48c544d966678cf79c864a24b6d20a5062a917e81e65da9ccb32c850d10565bd4196ab868cb7aa44466267984aa2a82882d4c82b3e33616580c383cd52a82d25faa1848fd20f0d004fa99c5faab48c645fc94255157e889a46bb41c2ee8e24586fd92a85f2bd)))))
(br 93
(br 104
(br 126
(k 8 11 0x4150f0fb4998667c6424e1624ccf1f220a96a66630ba9a3c2f4de4b91a11a54d422f52ec306f25d5a46b3e321dea32cc879670b2a63bd2e46b3d331b2261667ccae1e04bc85332b828a10b39ea63131535097a23492d3d272b8cbfc1f66912b87be52a11396c3cfb4cb545698612f8c9f526928679870f3ec619332d4a8fb0af4890b4ccb5aa3fd0b33ca986f978611be169315ac3829254148ca0aa72cd1ab9)
(k 9 15 0x1111aa83a8c7f9471918617cc677bec8c9ea4ad3b868929eb2330c46b3e362327d7f867c6d234adab0f1aa85867a360e7d89a9ab290c39a98a2bdab0d15e5ec941670b3fd0d4c92333daaf58789199eaf12ebd095bfe4a3fd0a938ca44aba1e518a8a65190cf34932a32728c87a9672342ccf4cc3e3655c7ca26a31f24cc3daa2170f28c19e654c91e142bd1eab12469912acf878a9b0ccf19eef51c6c0ef4ab0cb151ae421689a655e495621f30b44cb68790f19f1351b54f228c48d064a85091a30ccb3589c1c4c99e8f09351932b90a13d96625e7b1670b4c8976188526a77a8c44e6a92a644d51ab367c6c8984a98caf87b55232d1195f8cf50919272ff3561e23663518ad29c8da841ff234795a24c9b6a96c30d5a869257f8976ac3c49a1a6a91b354c630d1b77a8cf223c7910247a5c498a361a541aa931dea33e89598ac4858779ec930fa7ab3cc3949fe13677ca5198da846a946b9369273ec46c56ca54228e5ac3105286520aead2843dabe32226a323cb90ef3dc6e5a15a2b4de4182b9ed43291431b2e686cf17218cef51897173053ed5a9321e7db5523150679869551913414f5245320fb8aa0a9156858a8c4bd3b8790b8292f33df6ad11967849c6426d0a62bee5e414fb2fe16998691342c4b88385a0a8791928431a16472f0c53c89728646132c58285e9e48995395a468511349a4632ad7f88cc8cb30f6971464d92a23277a152eb10912549b3c9421b446492c54bb0c24a82ab5221e52a42b3c33e5a828cf879537d88ca5e879fe6306342ace462448286342c641edfec519eef4ba6636223231224c8c54b84cb14f30f2523c81e67685a4c970f29b5890f44d0b4cafdab21))
(br 92
(k 9 13 0x679962acc351bbc32e5623288c15de3ecab494c50c38895e11aad49c147db561a08d92a0a4aacc46d11559862659eef10b41c51c452a48d072571913255c2e4a12355c1d0f08f55c2daaf996a444995a65895a4ccb1f7271970b12b22d2665c661a33c21d62a3043ac4918cb2d661970d17f251516a9972b1462c5971910b2b64a43e1a2b4d532e5628cad12b67b2e32917c8cf24c55986a3126284509b49167b2c8889318649ca522ad77c547c9de254cf658f96a87c96677c4c3b967235192b42c88bbc77c1430e0e88b1486b561e20eab0cb95acc619564bd0b4b96632d9eef15e65c342ad2a8a90f48d2d6abe523090c643884a85564247d97f31499131054cc2c8990585a3411a4ba4c49c165e7f846aa69387cad664644c4df0514afb20b3b12b23298c4e8e263139d84992b3ba5c3ba96a6ab2328aa624b45087755cc626c314a2cca5aa6a3c4e324bdf649e0acf77898a569308d55926a125e94825465236a293286570f27614a6acc45f957258587fa64a510f859fe9321c47aae43ea6ab95cb419f271564398b3189899234870a8cbd4a932a6ab95c65f2fd)
(br 88
(k 9 15 0x123414468ff2d92b3bd5719123599f218655bed1b77a8c4ac8ebbd5a92a1a1dec342d1d3fe330f24a3ed0f4161a20c4294acb196bd10665acc9fa62ef8ca4425f191964c89921d0aff5984c9264786521e559f50a49523195e9192628c9314a92342e4aab26232e3242e4aff7ccb42ad1b77895a4c23cad8790a284cb3689fa268f2564fe26ad32d22bd05f2fe164be3611acb11348d0ea37facc4890b8692b07b488db2555a36ef8c817e552464aab05ecbe321395251a4dc8c9fc664aff12f87895b2e330d7cc5446c9598887b551b9291121f1b355ea196254bf4cc161a21e7da5a6d04ba54b3348ff4b50f7ca14494f55e9e4e21f68297f0d17e9504ca84ad7c87d28482ab57a21c39aac7da1e5fa4d2b2b0d5a48a59287da0b2f2fe624bc42d0498c161a2adf2770ff5091b4352e1fe995face16414fb43c4bdf6878792660b0d24648d1b59891a64cb95bfc1e57ed54d81e49997bec2924ccbd4785c151b044cf67d254f5888971ed5a51a36ab7789fa466d17e48acc3e882a4aff36922bd1ea2ccef3ea8c3692225f0d28685a0459bfd4acb0872ac811324baf455bbcf232c9b156ef48ab46580be63a9cbc65cac65a5f0b86842cf6369f325558bd32c43acdfe262919dc633bc4bace36858cc842b61e21f2b82856c1662166ad32e3221eef3e44661ebd478ef4c443ddf1924625627110ee91a57075585692b2f32c32d664acc409938cbccb59c65fe25a1ec972ae47212570f6a854d2b0f44e1b09)
(br 80
(k 9 14 0xff2ac3f4459233dc6c3dbfd32205862230927e61919898da2b49952a2d57211865587eaae12ef1234c98609198d0a997f8a32271155891996ff30c91a0eab848418c621ea5cac8798d32ff1137fb0c54e8217e22ccf13a585fd045fa1f539590f9daadfaf9087a95323fe4a32d07495f24962211f2524af92362467b39956494c547c452219626d1f2525e6795927ef5479976108f9288b569e43889f9df254787323cff658a1a5e9a95d5a912325688f11e6d12347a464af916126e4a7a8779572514177bd4f24a48d847d0e52ef3e523118a91311b48cf2f50f59492f7f88cc8ccf8d88dc9446e3292a948dbd4da9902b9c446cae9b315224951b50c459c4558dec53cab43ec8dc665e0978dc659e116498933c8a99bd23197fb2e425244a61e96be4454d211b979ec32a2d4a1567fa94da4bc96d1c4795649d04978de47d0d23197e92315a44e2233d97210ad97a2283c3c88891a2711479133bd5a65a444a459d4cab166ff958ab89bf612bd)
(k 8 13 0x21b0f083c3c4ad2a976ab141de87ab4f2434ff2468f4b90723c7a9fa48e0e9522625ddead55af4a995642cab45a1a42cab7787da472f14a1eb0f3dd4c90a1f0b2324660a6291318b233d87ac3c42c652d85a5d7a25689aac7f91155a543f51155bbc878bf0bf2bca1bd6432343d2a43e1ad50f528648c664610b3d99e798784665f21232fd2a70f25a8cc4c8c98b2311e7fc2d2ebd84a6442cef4a84362a91568ad0ff4a8ff8c91986a452e1134786383a548cab5564552d21f0d25a43e1a9912d43cab4890b48c849fa42d090c33196afd0f4ca542230f3c88d2ac86c3d22ad6a86ac3c6a956354cb52c84294d58792b14b412571955bf43561e17e632230f848355fe850d542c3c3fd971990895c3c4ad564adff197ea658af9)))))
(br 87
(br 104
(k 9 15 0x33ca119e2e53ec90629de854b5156a8c94993e18a8a90ac967c4c4b4a5c64fd4f887a6e7b0f696d2d9e2525cc642b62a266529b918429fa991377e8f591b247e8fd829320992f66a8aa44318fe853f5924642e6a6fd4ba7c4890a8a84291348cd44593245523193f592cf8dacc5e87ea84834f9aa22a7eae46a8ad3562ac9222839fa6aafc214ad648fd82a7c35592ef4985f94a50c549117afd0fd64ab44e5224ddfa991422f47ea657e46d922323f17e814352646d3707f3f66ea120d3e8559c2c378c53d88ca8d3e498c94659e42d2327cc933d0a28c829ea99146414b94ca44314ef8891e27ccf8da165a24c498e60e69f33c934285718a77994919ccf71112e5292624d9e194733dab43da1aa3089d4d3e9188526d9f1b908ad33c5c849c4489ab61667a2c49bbc46d0a1fc9ba8721568b951a7e2a146c92f44597a1cd3254cf70b17244d1177a4c44513a6a2a8d819481428e67b13788a3289a369741ea625b05455729f07343c328e7110f7134566e22e365cb3dfafb)
(br 100
(br 144
(k 8 13 0x1e6659b425d22fd0fd5590b3f4ef8da14369fa32c811157eaad0a44d156a8cb3cc4c9d43abf4859e62adfa44c8b2ce36851137cb567aa11fa519969b81f28545626fd08aa2e26f310b44df2cb5584ba84368aa892440e64bacd32799f4898f33bcfa91891a6e7b27d66858dc643ed0b236b328ccb216f382885bce2a3bd0b6ac342ce6e26e7da4c97b08b333e0a42ccb0ff153089f21679a2cef3c87da6f3526e4ee1b1511345b54aa42cfb44ccb1f665cdc3cd1621e9b9ed662cd3f1b42ab433e3656889c6c54e5e67bf4f63bd130a1a98978990b44c50c6d0afd2264b942d5558559dc55a2c89855c4d1219f1348a7d464344b9f30b1423e5124baac4494248b3d96c5)
(k 9 15 0x46d0b236fb0ad2468dbd502b3232bd2768c923828932ae1eef21e85be48c9ea13e4a51b59bd432d1b59c666a24719779f21944c91e798f30c761659f43ec59c2c8ca16f33ec14559f68590b6590742d26f51e6c51e632cf34b9f2d586a44355de7c82f455bbd8a3bdea611f2b122646d66465de41ccb355f2a142855c4c7aacc07d9ac4e325c98abd1ea216f5599aa65bbc42885ae5aa32e32f948cb44a5ea8c95a2f462be5560f63e48ccd42a6854fb15570721a7cb562608126e6159ab4d58588c9193148b97a270d7988ca848ca440db535599e4bde70d11362a16f9216ef65c244291b5191b509aa568b93d442cf345ab57a204a108532a443ccad94973495986ac4d197c89c9aa8d11e4650b1fc8d799463cd0b568f36aa043ccc64fac428ccb3ce9a21679a4e7232cf342cb96aa461b1515a50889a373d10b5091d40973495981e7194e58a22a62d25728117262a457a18b1933d3b42c27a81628ab1431d13355c650a42c42a7a9aa82ab938b91519bc662b137c8931197d88cd4e3610a8925cf989aaddefd))
(br 92
(k 8 13 0x2169541465c546591525f0579a16fd10b2b62a42c62a0a3146d8cbce123ed0b2161272f1e5f7117e85586b8598b1916623288aad1f2d21641d5709166465564644bc45f6fda9af45992a28cb313efb232f31270b8298a6a855b2c8cbce123ec122d5559f7271622b5228d42c28ccf2ae362731b798ad85c662b0d1666588dacc455f6a34f89c9fa8abec848d58ac2d262270915356e22fd1966a91b44dfa971aa3551196c8c48ca665891a2485a4719478a49398cc8d471555bbc4b48ac448ac94848ef8ab555611155a54c5062d0556d51462adab151191aa47cdd56fd8988f27ad525e6ac243bc9347c5492a1e96bf61646437cb49689145632cf050666c5849334b4509021bd23377e93b8aaad96f9)
(k 9 16 0x859e721156a1079508454fd50aae2628616f913212590837a5522ab7c8cf25a55bbc89a16217377e9378a90742e5af950b2c448ab7ea3233cab19e26d3e2b6fd44d5689156678fb46cab4fc664227c44cfd32e421fb1377aac435aa9184867b550b2326a87ec659ecb10732c91a2711848a3113a0a32cb9088cccd0b11990a83137e844e42cb2768588589bf50210ad50da42b2c10b3765c24214a0a6f538982bd06169dbf542ab7cb1448d1b5992327de6292fd7d87e8f2fb0799ec93529ea971fabf8584ba46b321af32a612e932ce6f0b0978590d7992320f131124abcd569184891acc4348f4b849a3d7f0b25a8488f48c62a43138888cc4dfa41c49646899ec91a268f48aadf2bd1326a885b55e63ec54d1390c2c4ee42f38684aa0e4564aab7c886a427b11e6aa6c21afb4fa8c869de7ca5a112919f289919226898da143cb54466467c8ef44d12a39084a9f3230f983c4e12ab23284bcd8a24a8cbbcfb1f6466364c89147a6c1134bc6636455052428aafe1af3077c4448c9646246262269292511b31c4e324e5de7d22677a24495134fb1431a268d88498e0e95428f9464445254e5de791114e5de2471931a4489c251e3150d2271923290c95e6ab5e8f32268aaac83a2a0ef217d852c860a3cc52a0e778cc3442e322266324b2d10a8ac6556f922a11321424f91471555bbd96b1))))
(br 104
(k 9 18 0xc579c343161b1b0ee7ac8c8dc6461c3c2e61a7abec44488c6e460be18662a5e231b8c8c312f5998667c6e1e3240f631cee1ab121ac37da143d43baa6c58d87dc45132c5aa2c44f8c961a5444e4e77b55721f687867afe26d504c55b4bb0d572b29c993410be7b0fb618c53d9dc4b9929f58844e6af327c46992cf59c6d0a3ec8da5c3cc6492e9f26acf8dacc3ed2a6aae5232d1e643d0561a2614ac37d8c944c829928cbcc2fc9cac67606d5890ac597bee1a48d0d43c678cf879270c53da157e17e8505f9ec9f42b152764c4daa03da15322159e4bacc2660a8c9f69192f132974f99ec520a3ed0f48ccf5081ab2f51ccf6298c9f4bb0c4a87f4650a0c6c333c9f62b2637211864790f21e649e67d8c3186fb2869faa6a39212632d429ee26bf6a84fb14c30cf25d3221592b38d89f21f3b0bf43d0545b0c4b882a5d871b1118284ee631346c4bc45aafb12746e0af35cbf42e4d591843d23324bf6a9ec13eafb250f172bf61a2c6a8d5588d55f8fd17e935ccee2622c9f1234edaab1126232a54fafc3bd621aab0a23234f87f3f526b90b97e95f3f92751cc60be89a92d52c2b94f849d261e622b915a5c9493c942d577b0df60b9ab6a1d350564a7c59b3c4d65a82a327d9161eafb4fb0e3715)
(br 92
(k 8 12 0x8d9974323665c642924fc14c979bf432daa7da0a3ed1b8c8658f345a1c7da7d8a1f727097c7e3647de7198a91f44c8cbcc315928cb2e130d24e8c8bf24e8b22691a2248ca0c4daa283132226ac8d8aab15623f436492ecb84846557230a1458932855650e77131138cb2e2a17e8b09f21e3e969424251f3baac8a91f22b3b879152ae331323a3fd1f968ff47e32cb7ebe42849f8d884a2aa125c5092e93659274550f1fa84a2a4651565a85864151522a50c6e4625c4bcb4a4a2298c547e850b0c88943238ad8462a0a0dac30f22d943238aac5f62124f4a9cc496a45fa28298b562b131fa13e7196c6c0c54ad044452a6aac29196888943611431906d889ab498ac8d56ef)
(br 100
(k 9 13 0x23a8fa2a8caac4b4d555c8c7e92d3f556425156ac4c8c9fa8a9156abec4665a2ae3e0e339245eb1b055a15121b45fa154225e7fb2c7f927454852ac4d5a30ccf10f2fe26d50bf89aad8a1198d8fd55a242ae468d9f646d4335626ad0ab91a367d88d9571f1fe17daa2b6368589b153e2fc45626ab0d5558d55fcc43cd562acd5899099e879aac89b56632718665a361fecb46e627d9fc7f8ff47c2157f136a8ff46c8dc7cfb0892fd0b1355b152b2112a32d1b47c8d0f57d997276a83dcecfb32c65a3f590ee7a87b8f996d562847ccf4ab2c65b55190245632f7d84fc6e3e1b49733d96c59088fd6c8cbcc93c4c3692e4599e89b2e1244c6abec799f69514e5f8f52acbf4a98c9a9198d9f69f17e3d4cb56a2e2b0d23228496a160e2fc9f4550f18b1f6a8ff3555b10dadaac55a544e46aa55572361884a151512710ac555c1c9398a8488d284ad8ab5444835516bf508a1628ff5688546442b14498ee27c712050aad282a489ea6a57a9a8556fd8987fc651f1865599f3322a86cec3fcab4292e8ac4d96f9109215153da527f8972147fc544b5fefd89845bfc8fc35e633c8aa3eff22a67c4d9625e679e71504fbd67210f7ace50a4662b35033e1f3d4c66a32c27cff89a163321042942919e84fa5e858cbf636b3)
(k 9 14 0xef44aadf222c33d23909fa20491d262aef22696a1e91be542c31133d8fd559367d9134593212b313d513436120ee45543230992864e49e12264a17e82927d31916a18ac4df2bf0cf558ab19e5252d27e216832155bbc1393dcb489a36fd55848cee2152a33d163ed234faae4286a662235443cbf89aac8b09fc8d13559229f17e48c3455bbe1210aab2847e888aae1206327e828caad0a1faff1fad50da428877e95384aad431323e156fd8cb2c4844cc25aa1136a91388c8427d0a1e4ee50c2557237cb1410efb2acf39c84bc6c2b67b97bec879f689aae4284843cc6ab07755c8df20a1c86471b1aa4352390bec3ec3bc8e4284aadde25a4b505466431b1aa1131120e97a328586a5a4bd0d90bec889ea2265a50519233210fb44e432d42841c8c505194b50b1384aad3e2130f3ed1911b8c90955817e5f217d9dc87a464d83fcef2321f1355be43ee1a1b484a727755bbd863ed19097c85f64860a272a541e3277232f911e8da0a12661c85157d91546d56ef043c65057facd96b1)))))))))
(br 126
(br 93
(br 104
(br 125
(k 9 14 0x2e455c6c85a2230d2f8dd5455c145fa264bd13a4a22d510ba390b93893a5ed59c97c8c8579269d9c86a9a412675255571d548ab2bc3bd174e92745a4d72172354b9a4cac8ca9333173310ef45d264855f39368c318655c3c6a96e85c9c509525c8a96a8bd4ea37472fc548d855cb4619264392b237355597d52988ab0d596c5e3215eab9c895a2e932bd7210e499869d26aab08b2752657ae44b52f5489d2a51a558932ad7ed5a4c1c465116a843a744eb54329aa82ae5265589d25eb9095479aa8d843c653a10e31a8d734f0b9968874ece586972328e94b51e264d4469ab3908d356c616e912f6a72d8b9354b61e48421cd58cd1c579471326596c74255722a5ab1199857a0489a320a677878752548ba148ba4ede9d0911952624c8357ae44b48b548854b4934eb565e244af2f51112a255874f08d4a895908b9829ce36cf)
(br 135
(k 9 16 0x42c5c8997fc4c7f9aa5597e50cac5585fb54226b34c92aff428cf0b34cbfc6791ab9172ab13251b5676414953fc8caad7a550ee464f95e8f944c226ab7c99e7142c0baa13d99eb3a982733b559dc0e72b82c457244c8992a25d0f3b2322fe57116a87ccac4ed415262a1427b598bd2fcd57cc4dfe8b1f226467aa44d4779cd2af9558a319f3504cc4d2ba4c141566a82a34559073e4cf9aa55720974a8bf5ccac2cccf54932a0c4dab2d156678b38589933c1759eb919ed50baab89abc2cd01858a48ab8cc549d9562f5870720e2ac356b2878cbe47ca925264a4ecbf28e32cf998285860e6f955a547c91a5ca1c55afe561327b21c43b0cac8469ee92cf18633c42a6692276872a6c322aab2762f65eff286a5a922f6a6354eecf8c91950448cd51d7cd94aca8219e4cc744aa4ab9a4976269d12e45d460cf96a22a3414e616e55aa4b324a54e5b0111a67c44bb1b)
(k 9 16 0xef15ea5c1c3fcaf8991b7791b3fc9aace89abe0ea920e2bcff858329aa9189be42cf314be1683885a2ef94e8b726237a663619f1b41d134b849d2a4ccc44abe5130c30eea3b393346eb25642ec4d5e236950ef1367c1c22f3d48656131a99cca907b4aae636444a92e42e59e5d89bbd572d0cf2844999e5c9aa8310e972ae668d813aa37c92e67ccc90cac33ce62dccf2ad471b7787c8b94c443be6972b05eaac9790c6dfe4bccf54c61a2a46ae4428670f6599166f50bfc7f92d6792d37b544e88b7f85c8774e9aacf46824c87b78228836f67a745789d67ae497b544388b27696ff4194312b7cd5d271de4b59e7fd2d5624ccf1063788367d4c3799e1bccf46ae44e8cf468bd50bfc3fd664b59ed50776784cb54deab18d96271910b25683883a0e168f46c52e562b626ff3492b19f130af33ca118457a4626ab12f17a50d4456942a5a2e2652e56ff095a85ff1b8c8970f7132624c51f0b0af898af85aac8ca422ae8b54626ff0b341ce71b4c89912657a444b6262ae5624d3b1cc33a364bd5e399be3244e227d12e2227b222c315f0b55a5485a0e4b99e59896cc5228d5cc146a949558ab1f29d2e5262ac96a32cf25b17998b32848ea4225ea252d3a9317245693337f8930f62751749ae443a2ed50f62629d49bfc9692d4eb3c24d72265aa2e43b9269d67849a74a9285fe28e1c5f29d1f2a106d46ae42bcaa36a648aaa55765142142ff2ad162ad5e52449be531157414e8b917254aacd596976264b4af3fc7ca74b91724eb54155314e9420af4b4ba95235724450754aac7f8654986d3fd4222c9d08ba4aa23fe62a123a80a4aaf446aa2acb9828f92cc5c8f94c5aa310b9958ca5d96a6616bf)))
(br 92
(br 124
(k 8 13 0x55cad1145c8e855cad3d8bbfc928ff9ea570b0ca529471ff31106c34a8955590b4bc1c4551a32d4a25d464ec4b9473325e67d2e0e10659a1c21d06a32972b7f8a5a3467a0c24caf469426f15710e5589d67ccec22a24eb3c95bfe962a24e9dc7fa4c48abc328da5293aa137d94508cf0af2462e6f46b2e27190ab50926296937f8831ec9321ca5a4a24c3da855795a4f652ae24ca1a59762649495a63631564d5254c5262ac9950d2c26462264bb2d85afc2129aa2a6aa4c17626af0ca6a87b2ad2b2d4889313cbf25e9da5a87099d2459cec61cb50e4ad7f4f2324b49515a55afe5673a89550c34ec5451b1496a943d899398c32ea55420afa561297909156735fcae230f)
(br 119
(k 8 14 0xc31871346d0114265c244ed334ad2f8e855cae22444a12ae2e1fe971317f8a7c065ea512ecf07b4a8a151aae361eccf0ba0eecf0eeab5acc4a692e558cf5ac46272d12e55a2a12ecb5291b1872f5a855c6d462cccf166679563119e4b48b55942a50a1a3a5f1519e55869284de33cee3fcc32ac46e76cf40ad62719101284a344d2628d1355850a5488a944a54288c55870f0a3528a51275292f2f498a326313558671298a91549a744a94b2d618cb44488cbc88c4d9efb25687893a5e2c29196c4c49cae122bd3b05287b3e91b2b4be92a113b29b539394d95a5e818c8fb24e12b614f65b1304bd431529497499564545aa95872b889270f60f72d50d562a7572af5f05fb1cbd263154961cac3d8ee1ec993784acb43ba74ba1867f204775ac4e6305)
(k 9 15 0x5092e5597f07142fb1860ca46d452624c5349d47b0d430f0c38387f89a9e227053ee5e197050b532e2625cab8dcb5fe42c4e8c2932264cdfe4cc3fd8d5185a842ae262661630cb57f3125e7f95644d7e2ac1ed4296b0d2e24cab43ca3cb60f0925e4bd7e2fe162fd2f7d8c312628586594261f110c37d9133ed9e17e8d35496942c314309838a5aacc3226cf80894a845fc4443c6194755cb455a8613071f6878938c8fb43cbf88a9656a927a959314460a2d4286925a9be321019acb5052bc95cbc82889a0c89ad505a4b3e0e4bc4395e97cb44ad3197c16164ad13226959098dc14234de898829bc9795c65fe12f89c0416b2f0615ac662749099508a54b425612a125f113d8468b525dab114389512f54e1288c1488975272b87acc8789332df608693256fb888af17e4aa0217e635095e9911352cc58ca0a52df62557e930a13383b8db2d4797e4cd5eab8390f0bf50bec7dcb4cb2c222cde4cd2b21f3b4b4ee4988b5084590f4b0ff459bd971923228e1e1ac45a1d970107f7d8388da878792d5fc454a2672d1262555e46d4b65bec5f88189c2438905488915490516a23d971340c644aa7665c0420c45afe5e14a832fc89aadab1167846d2d1b2269587f1bc65b3e96b510619713378285966f06b65b3e9719296266561968d4be3288c141bc7780a3221c499426f95c3d6717)))
(br 84
(k 9 13 0x11352c0410f07998a9a3c38a74ff89c646790641ccf8c890b3d5a106a580bec7c89141c90a26f9272a58c887a9602ab24a83a2a1f7159092541c48c5626a10ff8c8af46df6242ff5f92b4044ae223fd1b9090f3fe33650a387ce55630cbf142ab0fb4997e40457ce55717839132267fc6444d1e7f91343c94c252621f293fd86a10ff52afc5f9417f889d7cbf2321c6270f226ef45883ccd135793d1434b5541fe879c447bbe5689d0612ab7cb148885061307559f61f243e5683aacfb6284ed0e879fe7d8b389a0c47aac55889be506c58cb5419efbb18959feef44c67bed16226cf284c596833cad2867a62d2cfb8d8bf2925994b0f062aae36ef0ad67c4c50d33459338d94a13d8dab59efb888d533c8b8ab6297a21eab2b692256a4adc87b0d4307848ff0ab2f9fe8b1df1b13b7fa5a8da9452d634b45fccc55c4e2f0721e226d546e5e4a4d58b83790e85285feb310284a362448da1c8da128f17e8b38b3e32204ab46c859178dacc30e525588730cab9a8ab46e2f0711711f2f7d8ab899170b39ea14ab9294bd3b489dcbd8db3e02b5)
(br 80
(k 9 14 0x52a64249232917e7f92e46d293fcab83c2461a36558c318646d4b2f7d89912f09858bf12f2b7fc8432e921f6952fccb948cb8c865c650983c5c23cab8887d916969318dc448dc853220a49146910cb52c86522552125e12ef113242ff8c885a26ab5f885a2e4651387d4d2922677a1e5faad1626689adcab5787fa530f17e4a8772551342aae12f908ca5dfe17e87cac3dc2c83bfd2a4262e464977791346c4bd2b4a51b37c5c1be370b2264ae12ff59844e2290d2419c8b8bc652922e90c6c22721459137791b0de8b59bfd4a25efb44cff20f174ac486328a88352bbd6e4a44a60e10f3fca27b18d2f090fb97931465ff21022cd24b4819897c7fa963284bbd86b52624a448a631b8092543df2202651013bd2b4ba0eb5316125052d29e4c4a597bec4965a46e32ff908ef3ec94cac4a4ee24531236a5a791746c87ca60f01052e0eaabfe5a2563fcab83cb52207fd2e630b1254c65aa5c1d0f4ebe447a9e9792d7f94f12e59c3e0223731778ef52c2cdff2d04ebe4b3a4c3e564b47fd2ca4c3e0f094a86920e88a6443d3af909d246ca3fd9627498d4cff5a848cb41bdfe8b1161dc7b1bd231b16a6596e3da7483190989966a1492ec3d2a46cab62883b0cb7032cb5199788cd4e1e7b5ac26261f677ca43da643bd073fcce30c94cbc59bfd1624493a5e83a267f92777cc53a4bcff8dc6497a16778c346d0b13a85c4d2e06326d0232cbcff59c260abd)
(k 9 15 0x1fecb52c644b8a521689abe1e42d0744c4ad074aa270f20e7fa271955b144a4cf19efb8b84654afb1f68cc5c252a57dbbd8a21633df633e332123233d9633e231715667a32ef5a8fb08bc1d6a558872a655a561f39156282958789514b417d90f41c87a0e955aca44196a55889a2f4d41c5ab3cd645d0f195e83d99e33dde598ef8087b2acb74a8b31df312568ba2677ab62245cb729699a26cf65ad445e0e30cef4bb142a7131356a12e55cb483ad4558938ef4b4b56a82cc52a12f05568479fe9762af6123fd0f10f41d2a5055aab0a59493a7f92e44c22e26ad55c648790f44d0755b55f2910b34a9213bcb3166838ff98a565a3bcb30cf4a967531de5992d4ac6e022cc77967011de4a51b59ab47792b3d8ef6782fc6d6695889314443fd6a3fd7e42cfb46d1721055c454b170934b824d2f4f808ab15697a5e22ef01c63b131272ba88ab8882148b55c4c95a76ff8c8631568b157115fbe58a2fcc507fa565b3124245d0244d67190bf858b519efb20f194ec5fabe2e46455e26bf13b8bc3d670117e8790f628ab20cb69021269d97f5138c3c24d7eff0814990a57c4e32f96a8f94442754a5999e4a60f011f28399e244853fc9d89c644458a80885994c5968cf54c52cbcad2428990e652267fb1632970b38c8ff44d0b98856a5e230514a858a5a992e29ea5216971174be3619432a56a6cf80bec3ec5b91b859ff09988978cfa9c4c718c82559f5319e7b08bbee5219efb23313a991726353232b38dcbc47a36256a70b80ad57a99)))))
(br 81
(br 125
(br 104
(k 9 15 0x47515193170225158ba7d5e10a9f24d7e24c8ca85869d13122f219fa669a84b6268b95944d3188cfc4fcbe50c9de618a3155264cfc838a98accec2ab077a24974f88951c9fbcd561fc214f64062eaf648a38fea929e978959f93f54c458608597abc6292a1e50a4c9212151254cb422a9fa38952151510a7ba783cccb4f51d13115bc6c939264fd4210e9709dc451945d0e4f919445273f1de87896bce7eab628939199fa849ca2243d1b4ba2aa96184b67f1926613b31938ab25a3cd0a4997c22662a19fc4d0f09aaad431527f11149445128ac5d7e23a8da1e43d1b475de8b92745d1ba6a248d9424451b44cc4225521df334c543155bb546496e264891e48b45c46515438f73f6a887a5e8727c3dadc43a0ac31aa4a8793287f1ac613d9a65a2728ad8445d3e1ec3da455735578b730c43b544b67e9995361266236954167ef38884fe3288a2e44d179a9945691945e9693c1417cca3da548982a62688a2488a5e6622497939194467ed524e9f9274fcc39a86acfe762971d8bc5526b9)
(k 9 15 0x2427793f559218db143562e354485129f92ec5778628816ac5c30cb76abbe32a109d4c92f032d6e3b17156ef44813e4aa256e29288a257f1722e61842c6d335bbbdaa24448a9445d294892913f1b4cc841b4d213f94b5522254284858d957214cbbd8b010b79489689528692445492867f2920290a231b618778f39fa4c778a094e48c65119fb0c485871b13e779179096d121444853e9214454b419faad8a30c8ba9289186a11422db3f61c6414b170d2126895852252cfe22c56aaa4afa525053b14256bce7e9793909397a3a23b016aa2450c54284ad8a857c64a12b60e1215a893579a45595f1d44a062e2449cb2c2ace3491130115a80cd41ee026295a4044febeab46d13214f824e32a72443548b46d4315055d067e2ae924fd1b50c1d52c9029e8ca1d42d506918c8121ca724d42c39492f27e0230c931265593e4a58761252f3888d514296b0d0120e32e6212d2a67f1380a7e6a454892b5610e248a7c2be2a5860e811154b5262055e2059616152e3a2a5ab1525f0750ca427c54a4e7e354b71969f1612f97e2453e408a554a4e96295e71911d12a9aabc5a89f6aa6acb4486913ecb52c04549263552db09e7118b94f5248dd849fa66186cb16e61a8696266af0d599a85e7190f61432f948c34d61e4d62e49d338e93314a6a8f64f9874b12fa6bce330129e9693346d97311318a92e4bd2d2dcc327e935482a5873fb093f79c45deb9))
(br 141
(br 135
(k 8 13 0x40480b54978d54bd0e5bae447e32928cf2329ecbe024bccf9ab2411f9ea865214e355731f8c842c6682276ab16652912b7276cf4be021733d14f19406224942e63e50a4b294266aa90af53d250a95c86d204a964cf4628e6429531180c5c4650196a2220288a263e2830940511629112e62e4642152b011015291144b144b6024a5424f622b95bbbc41592202b38b9860da5b0cac92822a677070d5508a946932b311f88a256e153072221359fd663e732768091f88a25562152515264cb49dc64a18972b2799ec459ed1)
(br 85
(k 8 13 0x1430919301226928c580d0418a859d8c327e3f192268cc44425315c8ad24b0710750aa593352268c93e678c92828c95228593139f92d16a64bce3e31414216ca144c4d1962aa44f45095b6189a4ac97fc8464a0214265c2464c060f17089232a1232a95b9412831d12d80a32992028caa56a212a112196a644fe82a9628a1aa688a023fe632d2a647e962227b3567f195cbbc9f88920e9f33c2a49922e896299eef9684497c44a3c1134162bbd4225aa097264d8422692a75933557867bbca3895315059fbce2222499122a92e44c97290c141ec8990b241f4913543eb16025c94d77c663ed1)
(k 9 15 0xd516ed12a477ae42cda216e61aa46ac8479b444be9a355214bd6eef50c64485425c867b14b968c143bd9e464b71fe9fb0d424d44fbbd722034114a51d3b678cf779111ff3b9fc6552b50a7cec4fc7e7e27c808814fe32a9276d16791747d4353c3ce3e42cfd664d4d14842a4b99fc644be428b85f9fc043fe4227c6793ea99fc4ee6c9077c7c5bceda22e46291347c5b5b9865cb460a232b31de54b1421e7e599018b961405311ab1977ae42324cacde661890a62892a498a64539df195bb454202bc8415e428b20495678774cc042ccef8c8b730e12a11668b84ca85deb911967890a32ff968b750815e7a33d8b211fe33dde1ff3b9fc64528a767c04b6a95a8a132c1e661a867e679fe8ba2c5ca3e4d490ab5969f24a809172773f62890c7d5a464a0a331541d42a90b733e764863e10f3b19f35203178386aa24851092267e97a9ea179acc5b83f1ecb711d2db3e761fc9f33e5a2dc19ea6cf27e3ed164d2c1e71f2859244494a830118a8093d50b243fccf9d8c38f8b5316231954883a1298ae425eb31729f8989f83b266a13d4051954932b528e1428f8a78caa5fec504fab4891fea19e8c52849f2ce3227e02c9908222a92659eb51114f9322642034d4f99ea996b143fcf38c92d4649950ae5de05c9ab1f64bcc2658acf23ea7b0c1e65f8c9218284caccb996879a0a5f88a7da297)))
(br 121
(k 9 15 0x3bca9628d56888a9aab9344b38ca84509a215d456262cc9f3463f3f1de68c9d73050c33554247d1340499a77195491f13377c6572b524a80a264548910144a2a8b8b90114256c546295acf5489d3548c93f8fae5a248517112455031f0b580828523257f9721031347dab3f59b2423246602cf5a8b5bbc8caa58a355a23444bc9f3467f055c88b2a4d115b8b9198a8d167ccc22f0144d16404ff202d511f6aae566284c5405520a96ac4da33f64a0c1524f9df332033f5a9a2405191aab33459208fc167f5b1a234468c167f3b5ca5c4863e8b8949721aab30aec4daad13dd6e7e24b292e445daad11324a492bfd522748bb55a29b99afc8f9010d16486895298a3b019686193eb9324acaba4bb460b1f25a4b4d616c57498b92a435552d111a891722e52a54ad6b7139f850b544754226484a85de50552c51554f531778142d5a3bbe32b922e54b2453489cfede263190be50513136ab464e404404c906580a3a98b46aa2a4d196c7c8bc6666ab0d12e66292833c4f9954f5a85c8d16a9dc9f2cd7f1d808a12e48090250b54324a9285ab2117219e1ad67496ab44285aa5cbbe323bc4655277ca44f919688a177ae468972778c9808d117250bbe32d59385a9922d4c99dc64848b98cbbdfe07f6497f0116719172355662e56a4646ac057e3fcb916d80b5593491663464a345df2d8b8c90cf6497ed118a2fd9227e6b1de4fcef35cb4a117e9368aac3bc96aa6322a4569432164bfc314b52fe122acb52fe023fcbf648ab324bf688b523264bfc4b5318cbbc6893159afd42d51fe2fc1ed7e9f49854afc8ca62ef508ff9dae6274b)
(br 137
(br 85
(br 104
(k 8 14 0x9292650cfca086ad0693330c54b836b55532d282968d5113054546aaa67f610afa0a5a4550519254d045c9924b94154cb67e192a0a4c0ce4e9f57ea120a32489a0abca0cb64e54d3b2764b9498a861a75f2525133315ecf87cd4455f23e64e4c416e620c27b88cfe0a2a44fa5c649124b89154cfd279684fcaf48cd53d13f1224ed4e6b0109f984f62be898ad261f1f0c249848c3d1f33aa20eebf4ea5a13ac92e4309224ebe43390e3b89e6d2a67e13254cb4936788ea5a5263e36cfc878935fc1c49a3ef90f648926cf1889d26635cb44867e4e898afe66a124c8a8c92e4f71f1526483e99c5f3c8c91927b968b749b3cba41495262a0b5411d6297e7e930bf328c92fdaa62a843b9172a67e4ec7c6a835cfcef47ccf19e8f93cf64fcefa0cb512154a0ccc3583da259f2d1921eccf92864a74797cc7d3f4b)
(k 9 15 0xcb47e6280ae4a0902489093894b4fd2780b246a87f93f4b5c85ca7cd58892709f33d6a5cd2c1aa8599a4f1980927234629123159e9f1114489167b56122028924e4fe3a8110a9f8cf10a849c48126a42c0491a589193a7d93171324654210922516a103dafd16464a592f2d4fa658a33c9fade4b827d9f01a589f35632995a91d0b59f8a18a893abc17eef3f266ff44a2c329122243c93f449555a25a579168962a7d932108918a9949e2208950b16124b44b43dc7e964b891126a193c25112228fa5a22d6a51e4e0d72d47e97315cbbc3fe428ba4e19f1940696465014445051999a97213c880cd52124c9ac3ca08574294288927272023fe4288ccd1644477d045ca4452e3206762d2e42ff9684994214ab52828942c641265090a89628953156b210c98e9223168301122a0c467e2e4c52849f18a24e1e9725b0718a4fdaa890fa4450f62b3e12a913f49d330ae4eb0cbf5087110927e8495d0a30c814ea84126712a83fe9687a7f1d42ab59227e93b244890247cff3b857508ff49d2c938af99c6572222b926488926a913254a1424e99a2cca4750a424daa162887ccc2869a4ec9d3f26216c9d93afc4c696878af8cae4939195067e214932128ea86965061ec5135a5a7e504216329199849d064e0ea3290b1910b3d27e57916c590b2512465412223259e8fcfc09962a1632214af2ab1f64ccc2b49d64838b250a48446cc48493ac98fd2d3e47d5f057a1633171424093d46522192cf172ffa88c515ac93c91f84d2d96f9))
(br 101
(k 6 9 0x529f31733c6188ab24b94f99f271f23e4a16a8ff33d6a24cc31f2ff27d72172f92cc4e9aa3e5729f15a4eb3c33e424edf2ff64d2c4785466a7ca7d7297)
(br 165
(k 9 14 0x30cb51098fa1e24d1f4f8692447b67b241dec3508cf27c3e542c301e59e5b4fafda22fc44c5c2dd124855a9f142144a12049f56be421ccf27d5a0f23ba7c935fb45929d16a484c52763165aa98c9192fc33a7ea17c92d0cf96c5c2d5125087b22d5a27d8b2108b5092147d3b5688ea14a162be592ff16e59854adc6885290eff27d52c5418f91f3194042de76d1878a909faa453bbe327cb0c21e7b6890f7cadc328c28b9195bacd421522ddf2a11f2c516e1b54e4547b3e63e14ec3282b787b44878a110ed18facc21ed15b91f59a242cda2628b744a7d923248ca628922e4f88167c048ca856a45c4246198be424df23e48b9088b80a648098a22f0144b241ec937fa2e4a966485354c5f2a1126265164fd47264254999fa5acf3db457ed510f829317f8265f2bf43c82a7c2fdf2ff1925fc5d2608743cbf7c91977b0c465de30c8724df2ff1324384c5f2ff4983b97e43be5868b0bf3fdf2465de7b5082a67b454f3054045f992f914218a32a85f3091326895330c9f8296b318f9052dc9a85f9ec97689dec309f48c5c779521ee62ff968813fd0111f3550e4c56eb316e879fe80aa48292e3551f6488e9aab787b44648b7a1c9387be676b9)
(k 9 15 0x20254972b52be8b8cf18cc3454a99fb249719e1a30513a6ab3d0633c4ca0ab95f8b94b864a74285de7cae4a399e3e57ed5938b90cf9aa5ef90968d59ab3e86274b997b448092f849de354b97c842cbc6ab3da35b879ec5a854cfd9211977b0c61ad49f8f927e4ec922a27e4f055c8618c38ca845cad4456be22468c54a99f92f1875f45e4ec96a88caa482ae4c97f84b5055ca7c41572464c94cdaab7418c327c9d22e829522be938aae41eeb6506ba344a18ab54324d14e834adc34b0c9f1ec344f932a2a935c87cd1c3e6d6931865b9263da2b5b6ac9c4e8b724c9f30d155c9311a28ba24509a3156a8c97fccd7e56c54a4c534994156e498c35aae4689334d5f23e50940496831adc87a0b46b6d53fe1e8b0d562824df3194157240467aa4548a96aae56a1a315126439fef90ad4095268b3c2b51a2d50a17256be4b33462a3fc629a2d554cfd920a95bc64679aa5bb444650a21d52c50a98c8d182ae44646aa84b9224d18a8b742952c90d5808858c88aa05921ed721aa8754ad422b195c85baa56a16e851a3151fea964ccd0623c3e58a2ccf964bfc15293126892d67eb94b86ac041ee02b9232808b9a4a6ac923280aa4214216323567aa12244e9fead648d53fd8a47d35232895cbe419e854553a21c82a2ab75c8cf26a21682812835d6ab461f3b))))
(k 8 13 0x26c1728b68afc3b88f2fd429688cd4e3eab0b9355162fd0713d466233f559294d88fa5464d24b97c88399e8b19e9b2228f850be4cfa1aada30f0c9425522a4a13264252c9743c92b24648ee2e65a1dc8f17c4f1253b945428faadf2ff07fa6d192334b5085b115509155cd2d6a142afa2c9b87bbc558c333e961aab52ae2e16b0118655a8455ae64e14319232b918667ad66609f64cd4102c9678b51262bd564fae415a6716d4195a576793ec999c5c33c3259eab23eb9a58ab09f559172bc9f8cae45c8af102cf27d56c999be60e1198b9dea108388152c662e77ae440845b3e42c908727d721194398649ae5422333b06133c7c9db155641d1f64be5fecb)))))
(br 87
(br 121
(k 9 15 0x2b495232bd17a4158a224bd354ad316262cc8d9ab2110533d7a62a46330914a5f90946482a12ef62859c5cef1025297f216aa843148989844d56c59692115689b15f62f455a366ac4c8d95a6ac86321174fd8aab5faa46a8ab22cb35a89924e895e8ab315523bccf15277b14484ef8cb54f2112bd10924421512ab5ecb45592e46d6646d9eb52361dc9b62825f4d50636895ebed2a35425e9fa65aab309d2ad12bd09d5e836cfd56a95fc04a088ac5c8cacd4211317282ef22e45c4492f1b77c04f227e8b88c9edde9d03da834d4564e285015067eab0ef599019fa2ad515a549474596615a44d05019f91927f4177c6e264bd1b14985a5e48af42448fa4ea13dbbe0a0d559a844b9174495211f42b5567015f850c54cf1967da2a1364193d9e3dc643bd124b8f70122e9fa724b93549553611494f5f62d603291013293f3e84fe4e7b455423bc8b23289d048f9194f64e7b1170b44aac569194f525399194052542919495520ad67c6444cef2cceb3d4bc6c9e89713d3eacd158c8792fe02d590b24779019789ea03274562616a6a8d54bbbc8bcbc4546a94288d364f138c88bca48bc650124e9fc4c24e2e19e6523a9aa260245c4995a4a5133f88a55f64549faa42247b9aa4a88af57e2329f42c4553f8f9358da17612729491b47ec242494d85259a9130f71f4651577a4449d1577966a113e47d660ab9fc7c3d92e465572777c460ab9)
(br 125
(br 104
(k 9 13 0x27c7b22aab1122753646cb945b3c83a2a4d91b2e49b4f9372e49b678bf26a8ac8557331534f89391bada249dc556e267151378d91742e4e6f2668dcd5571320e4562e1ec9920ac92f61645c2bd0c9fade45d1b4749fa2f21add4c93c2c85abf33558a9cb51d0f73d0c54d4958d888cdd17b191d99917a9c84a98b9a1a7e5643dd8d539bc159e731078590b3d90b5e8859ed3e26b3f49c456bf331178aa0f0b55843d274cd56255728920b0724e9b9274de2623cab2e667155b84283caf52e10ab74a922652044752a48aac8aa5e4fe0a4aae48e9198989f4747b908971928597a759e8319e9da5e18a8525f392a62e4be328a82d95339d0e424bc9796e2627d173bcab2168aa424860a22e27370ca4d5074aa0a4662ab99392f16e9793e4467e77a2488a762e65e971214bcca4845ccbe3289b3c8cc1c486762dd162dcafc4d3e77c566693)
(k 9 15 0x9515a415134be32bd16e4fa3229c44ddf1113e25d4a295572162a84908ab4888344d4a245111124b89367c855a22246e429f2229089fc8502931028891b90b3c4fe8227e67a162246d3f33c67a7e6790aad8aa90a58b9de5f8831cc3996390a2c9f0e6956784192ea52261ecb724ccf27e4277a44528a55592f4851367aa58a4cc26d324fc41d3d5214a6544c84316324c84fcfccf549354fca92368508ba3d379fa366b44c4c1cd322dc6725cac9cc0cb599ba368544a54548ab44c9344afd7b01226489428091b2fd1533c44d262274127d564652f44c89c059f3f5488324c62cbc24ccf8cc1513139449296292f1030544e32911053990689a841cc854482167a7944d9f018b819e49c660a22a67c6626812262de99a37190f72962a448d854a4f35898891273f5fc057a4a51916f1b45d0527e2268313779272372f26645d2f8d88ca7aab939270ab2790a8322e8590b45d567311619c7b2dcc5215de93ada244193518a8511b42a255619c851323390a8949829ce649cbcf73f13a5589bab64a2ae3315062912569ce868991545ec604f97c65159988517a4f916738d839926ad23a978918db1552cf90b24809011119793e203355591367cfd524152f27e416a64fe5e9113f828c59792f1619fc1523190bf87927899131272f9fc049993397844b148997f4da98679ed2f0b297a7e7f115e8cf2ac5584064e8945c4c8097e33e5e464a14460a7322a1fe0e129464de910b74ac05114493f1155ba0b6367a0c939524452f2fd05399118aa4e2e117399270526688c4ddeb9))
(br 137
(br 101
(k 7 10 0x8b8b367ad445cb35ac045b91941c5588caae9b21629114848b88545643196aa8450a0259867c9e2eb90b9489428089713f152becf908cf19f278b9374549759b244495a5c8536a84557262cdc4557262a8333558b93545c8a16a842b144890246ae557338c88f2e48ab54ab26e27e2a33d2e25c8555ccd92f9)
(br 85
(k 9 13 0x80a64a9119549f25fa8444a3211d4ab3e02b50a980821452a2b1b548857cc640de5115c534287b27c4267f4142e4f0144af4444a0a3321448894644fa0e1219fa7d130927e47e6e4f6664264e4250af95083e9026723c465f267a14a09412fe22908a0c1c9733e325d10a9f22226615c6b8dd0435c448dc850a8954b144089f4890742a2a1232719ea90ef488cf549743e45490b1948a7cfa10abd10a9f10a4faa60212e8120240a144790a484ba4faa58a3bca90da42be41b515909de455525d08562a7d422845ea442de6693a1ef90a9a457a49dde4cc9a90b277cd0449d7a49e2f010b53153593a2a46c8b17a14cee4f9175f42c8512c919e24c914b8ef8a95245cde2d48bcf5350f6a11de1b4cf2262e5466a91848a913e4b9533506acf53593c5e0208977a2f2d10b27e4e4b8f74d24e15cc536846cd69f4b8196c30916f1f44cfc6aa2ecf888a1232509f462a049ea32911338c8245aa539ba7c48a22897cae4488a10fa9927483935355f20f296b559e91938408f29d2847ca3267a4446522b98a92e22a7d077999b5521eccf0a0c2c5ccd60e122d567c9c46446cdf41838932459ea929224632245921f553152e9070f248be454922cf12e67a64628b91f4c54b8b98a9ed3e314525731523e127a49566a9909ea826f938a0a55522661bd174924f418aadd12d1)
(k 8 13 0x3141957ab911245cbd5c9a2bf0812e5a30509ba2d177ca2a49c5ca2d12172bd4153ec904bc4532509156489333c890918ab2445a65a212e54a2c3d90115b0919e3dc657a42c858f68b648852162459f1568cdd021197c89780af44b97e87b453a0b69310b4ba644648289164b462a7b5c850b4440532509012859210b5fa64a168a1428572284b968c545c90b5086b68aa5aa2f44650142b2421592d10689ad2e4048fa32b93248a90a1ad2ed197a7c4841ed92d19b901344809a2a987b3e36b3)))
(k 9 15 0x1df1122e77c04a090f4b54139b441aa40484c461e64cfd52425111aa64c062e0ba44aa48b92a73688d11925c8976898c46541689928b9cddf3d22e2e57a0cfa993e6320e7368c1431444b26872120213d485058fa5d2f4f85cad50f242c94162e1114052a82c3d9eb3064cce2e236c95981926b55ccdf22cc55a2f090b996be52a82890992324b982c9c4493d2264eab45c8b85097264aae4f3b0ea242a11f2c98b8f92542456a20caf9cd4256c6abe593215bccc528a550992193174f890cdd6e2e425d7264cf52155c6ddecb12e5a92f485925f890ad490b25963e445d2a9097f010c90d6f99e8d15fc1d5625a829f2c52024baf490a1e4560ad124a344bd4851780b243262e325f2cb0b968892b246490f80c5c47d8a5cbe44491f7cb467a22a5054383b460a1126294268cb52528f0190aace61a2b717a6499481202689929d19241e5a99b548b8c920ab94f88fa2e90b25f2cb24216e65c5e02445210cb8ba4301a6890aa48bc054a3462a17e2dda32721e4844fcf4bfb1c7df210568d4c5f915a0a5b3383aad06242a9242bd0c53267a326425fbe4485922157e41e0ad1035cdcab2fdf22f4d148497afe021565fbe44bd2782b460e8b07948592324b926e5cb460a9f2123e58a12192be5076490f4bd0511582a45721730f17abf20ec98084ccd6c924e8aafc8ac15a3174985c897ae52f2d0d597a42c907c9a31f4967a2927cae492a02c93465f371015e88297e80cdd922fc205921cd33056890508ab460a7b5c9016ac3c5a8549bc9764901979014aa0a2a4b5414c92029790c6d670b))))
(br 90
(br 135
(k 9 13 0x2a4bd17b1132454d7a2962f011195e880af59e224cf232bd3bd6e354c92324be02bd06a98e2e85afc2f6322162222602b70a911b38af632314b918a858888da149492f8d8bfa9af602cf458ef2a44bd42bd17ac912a5485fa5f195ec45014dbec33d1b8088d35622202854450242467c04544ee80839cae22b94a911101044d4d2b1139c6ca0c4dde18b41237011114498a5ccf444512808d52230b5c90b62a1c33e0209b426669733e22950c9464c5a088399f3550603135484cd0e29e271927e8b9f68585663685a252a2b68941ca0aa69789c057aab0919489712950c1e1208f94a848a92f115c84254297202cf25a222c58d8b9528a1173118a884a151f1162e52984a860f2b11942919a09090714b9164cd1f43ca54225e5f9c484843c6cab8fae412f1b2ae3e9588cfd5223280a95de0a533d531904bd1383d4e1247c5f92f2fea68dcce32a10a9a2e0e67c057ac3132508a12267a4ae9233c245865ea54a4a3e33e22ad033c2d7a1ec8112e4a50e7561a8612282910aba4ab59233cab42cc31074acc394a127b10b8f9294255195a267706a853cbcd53dcac95b0e52a101cc679ec6e3e0a7979ec9791f4267a17467a4a1e57115c817b2f53cac6783be771f29c5ea22cf43c6c2f54e2459f138c81eeb6538996789fced2f27b17438cf27a25ebd33d1375042cf59e9941d2b1b0ce378ee25b851733d4385ec24b94a97f0b055a365c9356aa1c33a36cf9d87b46c429528b97c4e02b3)
(br 141
(br 75
(k 9 15 0xa926c3be02f308ca84c52e501549015eb0c266322f60220572b31520bd61c254213b7793b59cc42ad53115c92d2cc55bbc3b8b931622266c350aa429d42bd8c83baac55acc559662848cacea6bd80c4c4d5720c92e4c589aac84a228c8c9809115cbcdde1326f09977aac4884cc7d115ca7d661a42ae329118b410f34fcb62acb33bc04558f34f99f11549094647999e4f8b3a98f326c4cace5f015e9ac4458a42542445722b484a844cc644894288ae5662857b05142205722e66a212b9284558ad798b92528493347e32a161cfc8ca3e23284b0d4215661a5f1388cad5205ccee3f07196508ff4bd732b08fb2c84a62a15ccd566166894045996d4c5096190946626a15e88f97a2f622b31364ed973315665b15de8716647c8f996c39589993b47e26ab20eb323e65a5ac39886787161aa47d8c33ce5633cf377ae622186cb4445e9de32cbda8a44a917a4ac14656c561a86122828eaacb311250612bd1664755619f1d79bbe029509515689186a19e93b23e65a76912863280937464619962ad130119646586a1136255564051961aa4116cb4495ac9999311422ad12328c34ac063a15af315aab2025eacd3233c9b32c0d69f4c89f22c81649090ef1d54aac649095087da567154850c24a94ab0d8b21)
(br 69
(k 9 14 0x2cc599133cd3e61a849099e22e67acddecb053bfc9f11238b3e321fd1950859986cf80af42e66e27df64057a3fccf658ef11267bee223bc67b2477ae44fd574f92f3fd3f61a844f9fe1124cc059ebd1fe243192e4a72559ecba59cc0cb448cb9ec062e25f3111e97c649fa5f015e91120aa114e4654280af53e27cab14e52bcdde32cc323280bcd9f270c39894a1de3ed9e998888925433e42c513e61a861227c4f9de25429bec9ebcc21307a5acd9e9913d8b94b4bdde5e88eb3d2a33e428980890b14226429f9671912f4f6120cacf2cc8926e3b0164a142f6320bd48c65920c394a32a113167986cb1f682c4573151073ee52504bd20e59a86122f444d568941cb333c62a765ea04968cf226895ea445e93e61966a18c84a91250cf467b145296616679cecbd67c66422acb71725ea9477a7eb30ab9fc1c8e8b33ce764865a4bd215eb3e023bc61c4c77c6419eef9e8478be8989899c4e32ab089558a5799662cc90bcd9f3722a2254a14a9f2acf39f96146442cf4f367bee22a9)
(br 57
(k 8 13 0x256bd13284a328091f445729f12141d3e5b854cb5921428092a7b1e65ba0a4aa257a9b19e4a86491e43a24ff05948512b733dde2847fa168914ecf5eb2c908cf4a8a92542f99e9fa59010feb9142bd13f67aa451cbe222b967a7df6c308d67a221132117228321449dc33c899ea42817780bf2162a641c50ac925a41622b94f9012623be02895e89f99ec511a48ae446501a594140477ab284c467a90a25523bccf11f32e0e44c2488aa41de895e91147d9f011516589f3bc7797ccf88ae52aab25e414957f8a9232c91179ea5f01196b9119908b9978b982a84de19f5345cef1430ba59214bc98a2f0b9b88917281172a913e8f9de324a9196892a2b99e91f3beb2872323255a23f0b80c84569078c891205115cc14133518495247cbd809112a2cb5ca5556b3)
(k 9 14 0x12b0cf44c45d4a6798d1e53b2c808f34c84298c52e0250a951512a52a2af37784394c7f9f6631128abcd7a4550729452bcd529b20220a8f20e875082fcfccf1fe9b54b0c2e50165a2225667a648886195ae52a20f013257a294cf14a67c048988f67b1444e76b920e4851167a5552ab1928c88cc7d561930b262326428cc7e6e32cbd172a11192e4c92650f37132245925caaede1326f19242d3337132ab42897c64c90f643ae62a4bcf330c47cbd4c8bd30d43091535e855d4e3e9f89da1dde14e4aa243b90a5ea659f01043bbd3627b2121480af53219f1948b2410ecf658774045b9d87b18697a3e8750ae696172f330c12277a5b3c4a9bc47c5ca86963550b9ba1c67a025c92aab54acc425014f93315252a2af34d92133c2970950a02bd19eef6590549c67d2c90c04c913eb9202898b9404de314952e501a589fc45f6a961850a964dc8552d130126e19642a44a1a5c245684dc853d80b2496a6e54430cec4393ea1a58aca77314462ab914b33c90b255a508c325a9db3e02405372034b5caa5667f))))
(br 75
(br 153
(k 8 14 0xc929298a02bd10b1aa5ccbd0e2e4888d55494226271285115ca2d3e0bd1c6322a4b988a2d9efb1de284b94f8b927a48632cf458405524051977b24425428c8ef80af536f318a648899e65b1dd72084cb51f1f679c4656b94a82224d5ca1c47e023ee229513f8c91f80a221727784c4d523fc64c743255a62a7c7fc2c4f99efb3ce4212232c04951e62128f898ff85a257aab1722ae0232484a84839e6b99584b657090839e72b84a849592d47ae52a1133fd2f3ce129518ac92523cc95bfe128ca8642256b91fe898f3958b983a7e3fd1341d16256f33fc55c4d07849c44ad1941d721e72b41d1950b54898c52e501969014662242c84c1d13242ff5099d5208f48c0442c5fc1cff339094651ea15eb0c12b23ea161c2496956b94a91932479a1623f0946586a122622d0f015e8354de3550ef32326491d84b3ddecb)
(br 159
(k 8 12 0x27cab2e483bfc4a9426492d4157228495142b97fb0c4bd724f853b25fe23223c1fa7612a12a4c9077285119593144516b9618bd1664a9525ec1c244389131d64840cc51119d721c45cd242252a54b16125b0bd4468e2e50153a2d571305592d2f59f1908b4f95711a984e9115ca7c5cb3cab8992917b192422849531622a9152465422a622b961bec88861956a94a91123e2ae92c95694926e94a3b1107f56e2630c526c294afe570950894c7ca4a3a8fa12a113d2fd058f826ea9a4c7d1d8984a89f549ae564adf7115c85e973130bd4c91f5c994204c92e6273d1565e8ab4a8ab43a242f4f610a50c745cc4e967dafe02f3)
(k 9 15 0x13e23b376788ca7c8cb3d06fb0bd8f880af52141c2c13e47d572b838356032109d4b6020a2408bf808ea21d4349848a9a7b0990c7e16b318a464adc25424a91f5c82f4cf8ccbdf6324b9404525423fd8a356032185b0c17e33d4997c76020d52e5672f8c82cc4596667cdc50b565e27c41a2dff190d51aa4ea7cb499e8b97c06422132126e2025c9aa6b97c65de4545c88b549aa274d52e57e7fc648c9731d25e13240cf4779fe5fa84b9adc2656f30c5558ab9684fdbcff29c45a5aa98c9533bcff0e24097a959df191fe55845aac9d5684588996aaccb62c85920ce45a049090b48483cd44f987535ea748393e67a3eab8092d1ff2b25aef14225aab3fe5647d662addf3120f015c879a7ccf080af53230d429d1e66598632d9e81256186a132e6ab906b4f99e29c4297af377898a03494863eab84c4c47ccb20e167d85c8b94ea7c2a6bd67b2c5491f13f0b33e5a3253a3bc7797a90df44faa67584916ab89884c7c64956424c92a4a122ea60ff2b5cc4c17aa12e4a9968a14ebec152c5255566a9051172b5cc2d860cf778d590c643251654ab448a22b9067bbd212a4e20bd41a7665916cf8084fcb48b2744e94f09508ef5c97446522354ad548a911622e5222daacf8089f222ef5c9ac5262228612112bd33e02445015ca55e727)))
(br 147
(k 9 13 0x27c4499e1429f3dbcc2f4ef7999e4248091341d42bd5bb2c809923555219e9f14a67bbd72c30bd44a0e424c92e50141d3e192415732b3bc83c2d8617b0b45c679432135317ccf55bbd9627c4c5015e9964050aab08f288f6c37d88caf484a025c8b9a6a7c5e8bd5396e47c6abbc20288a54bd2fcfd56890a1326925c921156ef1de9d8cc544644653f01a58ef65b3de6731195e8bf2e65619ed5778618a567bbd962dc4c60a1ac5f9ec50972a5a994d0a92894b5f6ab0c4fea62e4896a85ea235f99864af54eab8986297280a0e9f0a252b0e1618aab152285ab191224f51990b245089f2ad0b98ae442cb71deab448bd484bf25f133d8b727c659e45ea2f1352c05f62e52f0c92f54e5b88f222ef55a244455a5097227e020aeab44cfca4972142d52e63315088a263213753c65422849ba0b115c9211566ad2453bbc35c642f4cb909942864277cf435cfe02a524288877a423592a891973d808ef1ab218cb3de68b)
(k 9 17 0x64972ff0d52e4ab778ab0a94a9732d2f5fec30ff17250b550e3fcf60d58ca12a110ac92968aae42f632445726a9197faa5864454b454a91128522216ebda5a2a2f511548c52250b4710aa755c4c90a2227b211561527f59913091569b9055cc465609e42953090859ec844289f1fd6154c46262225ec5c429531380bcc4a450b54b943842a64b93d84291a6ac5c79a2747202214f388a4257558a99e67f107b18968714057b19446a64bd3189d1d3e4bc4465e294898bd0c399ec3389f47a5e3dc4d4e1925c8b6a144a4e6bd80c5d1525a9d838a03535ec6417f152a6c24bc992a50a79c459efb13e5f85291167a7df6324a48b3a57099890780af44fbec3262a52bcd363fd130b98abbc77a6c648ef26288c4d732b14b0b6188090950af48a99eef65855c4c4453efb3fc979de7f8f3658fb42d7e4c49ea322f64280a22f31decb1315ea424648ec05defb5b91308f89d7c7d88516e478bea989cfc4c6421532189bfd568906a8ab7d9e6a98c861c654210b90a2f390ab44a142caa6021e665c648bce477d2c44cfb3ce22a95ca941571384854c4d17809293ecab12f2fea6bd197178cc1c32c77a26c325ef313efb8c8fb1f711226798d54a53b7dc6552196559e67dc659213e61a842fdf71132d731520e41d96465e617a4eccb908912052154c642fd725ea43117db3d1733)))))
(br 141
(br 85
(k 9 14 0x245090c564d044ecbda08b94893b77c649b9f68f89fbec3cd0eef6286abbe331123e3ec9fcdd1f88b4492828656c50e7259485084bcac9fc1e82c58492b41d25688ff47c9dcfc79bbc24a77af4c5a087330cc511ab9689e6324a492db45ca44688ef4fd8b4108939986bd80d2c0ef39a24c32ce22125404b628301429f43a9aa1d48535566a1648286128090b88a548ca0288a9441d428ca22d55c89490784a847f9df4127e1cddf116281f58a11ab96ac643152e59d04254c53e867b55731168cf484a028c9a21dd9e28319404d14489fb244688d6a94a67ae495b14445019f8679dda25d3385b1dc4a9a262c4408a62a251ebd4b911404d11726897a890ff28288a033f316ca17d3e2e4bd0bda0a22c544d1c17a689130f4fe828889f0895ea233fa395c4ee1e7f94146484d953b161a0a33119fccd17131422863214259a4a7519e449869512a4dd418e922d56886ab448f90a7d08535566a1648a5405255e87327c27cef45a2445912a512d3ecff399433ed16cf1fe3ee223ed193b97a14d5665a8c9d53b8fa5d8b21)
(k 9 14 0x1925e98c28443a2f115c8971078ba858a113489115ca24a55ea7c242bd4484857a8989adc6898a5c84aae4c58891944501113215eb3c648b9344a22dc4f96efb4484fc654a1212f6321a48568b24485119ba8e9fbed9e0a3c45f68cae48c97280af52ef30cf7d89f5092e4850115531515978c590a84465012032179a5d7a203070aa9d515355e6970c6484e6085b2c84459df2f79b3d929b1a2344a733d1620288ae46a91633ca0b5626d187825a8ca1e2268b552e24b2144c8a8469fd2ab923a23443c4446c6572d55082bc948d141928e2809d4d510e4893d484fe4052e4bcd5234b71f08eb3c6f908d11f4ba202cf2dc6f3590e8513da08a78ca021d48ea14d59088b8987525e798f39b95ca58574590f52d0939a34d543a8592b31a24fcb647ca705b22da2cfa591920268a42599132270729e97a3eb38c9bc25f2b4fe2a53d1f59d2d4244c68a0e47c3a9aaa1215666f14234489a3aa18a880cbc92d3d1f59d2d9231440462c84ba4387531626a12524ae2223e89b164241d13688a7c86032d107389a25e85397289a84bd8a8b9528a74cc509a3076a853bfc50c4d8b194b8c54945e8918f895b15254f5432923e5e895a5cb32ab0750c248f8975e853acc6a98a9750c650111918a4a94f3d9f825ce69529a43ae52f95c4459a0e5048547cea0f31167b461e45462a5c4d4d1838d5232809a3474b8fe12148b459f2d13e4393f53921679012e490b152ebd14a53c354c550d1d2e678cf1fca727a6d11910f554f443d852ec59fc45f6c3))
(br 135
(br 97
(k 9 15 0x4a5de9d1de59c253f0bf33879409fe4942857a68d9c46525404cf533bd3a9b0e24290e4b8cf3386725cba2fd1922a9fb441ce7f4341c27e7cc65074392d20ea14467a27e8720c54e0e9b5f83e98a8527ea18999e66ab1f21a325278d14048fc241ce872d59c2c9aa5254d114a467b44a0a5252bbcf220e5c88568d244be3280af53a3554f54ca541c6aa6aa4a86346a6cf9688cd0467b444999e97c441c541399494f623299fbec157331ab0b439365383fcb9354ba43a8414b4162972794984a98b293fc489a288ae4fe2e42ad8b09274688ab3fd8a24d72670e25388709a499e572223094ab552e071255f259c24468f9509114a67e1aa952e65a2845cc1c5ca5cf214e29d42c5256133d0958491122294a12a153919095508f3295051112e83c25272f2327c94168a2212a4bb165218a71256124a4d144572bf39cac45438b3c68c9501978835b88897ca53e4cfa18bf0b9346b32d253498382fc954e9aa284bd445727fccc888bf5e9fc284795c86aa84b99e8a106750ae44b966710ba5f978a14452a939587c94d524a252ccc7c94a21d669317a498f946442b45fe31450c6459b45ab651263e519345fe28450c642f966d16a976261ff492aaa6a92b90b368c9468c06168b)
(k 9 16 0xd12e46a972a70d55ca4c1f4ad45a122ada22948d5c919284d122223542b96aa1c2ac6aa127ca848f8fe49c4572951563fc8faada2bf0a5628445014250687222848a580afd7a15a62be497648d11015e9a25c98a871aa64925628a525d733d2babf17a3e58a68916831a284ab23e4979e9cd563e497af497a1214a506133d7cb14c912d4f5f210914a7995cf622b914a4bc05262e4d11a325404808bf68a74254d55c8bf40592214d5688d54bcb45c9ab0959c2c3185ca1d0b5f88394a44ccd6e1a2972fc631535f9cd9e20ec9097ccd0e85af43c96317b531e52d398d14eb3d3610ebd1a2254a55c911464ef08b44b45aab7418d14b5112e45e8d5649115c9a35922233da24458a18a50c1ccf64cf467916222cf39afd56112ef232a5891295110bb0197af421e22a593f97b14aca5e348c56a8c5404f2c9232294d52562212e8393567a2c80cfe5ea5ae526fb16e14a404d144add161ab1940526192674ac5c9fe6796c6a9fe3fcd52156e1aac92e5268b598324bd38c64849f245485649aaa11f28ca12c517a62c046a98a7792ed118a2f4c52e4214fa5ca44a10c549a669fd063233cb34fc8b3bda25045b1668b172978089733e125d2328491d4b5a24fd09204efa18b9212c52987918b094784aae484af4c54b835666314b749c642a741629ab092a65cc048e8ae3bdaad145a255713))
(br 75
(k 9 14 0x9323e9faac2e5096abfc26e5a4cc42519a5cbe563fd1d18a3552b0912a5fc9c4d9565fa823fc9b2ae5a1aa9b0bd43aae333383b0c5c8d1325fe0932f60e8b1166293a315197f88ccad725d6187d404952f4b914b4fe8222d3f8c849d0612c51725e888a3d8a891090e32d62a7d57132268097e193074068244489af66e1ff1341c978bd5fa0f019689b9aac52e441d922129f25b1f62889cb572ab202314955597227b2d6ab0e4e31447e27091391425ccb63e3fd1f89be4285aa4252d628b0a7462aac33bfe27210ea6297217e675ec06970b17a67a2617a9f41897c650112d97a0ec520e2571997ae52623a274d58ccbd86088a1d3e4459e559074bd26b90f29688b9792f33cce83b1467a162e65e2ac88ae4f233d071732f45919404b94eaf66627cab25e4bd8a14e5ecbd729302e57b2f3384ab45aac393854c88b558a28444d0f115c89d2e57a9f2765ea2a4ee22cf14256a024bc21e22d56294b44c88cbd729318a5eaac455a29091529453e52c5102688e29687928e8750b5632314d525e6788b0e7efb222849214255a12315296321d4a514abf809010ad40519399d45688b8cc5592156888bf8e91d157139a9d4956888d095afe222863315088cadf65f895a7447a2e32a5055c75a21495567efb88942955c8959f684b0c64a84285f684ae4d112f59899c84a5a66d10a7a5a66a1618d125f33276689434b5cc65aaf3)
(br 69
(br 159
(k 9 15 0xbf1563548564bfc296a1324ab959414b4649572b29655c65fe46446666ab0a1949295e9721733368afe0ec306ab44b7468d55097e3fcd5648ff35419d726a8937f86721d1a418871727f9076aa845ea0d3f191614e91511d28a14757f8476323ba848cb1459b45aac90676897a284bda98a12f515222f92ca515cafd86324b93443e8bd355425c9115045f62be4498aeb3111405722034b62a9418c57838d52f43eb14be9f08f5e919628c507749addde4445e98b411415e98b190d1a08c512129af63377a3a2557130d559901344959a287077a261280a2268a544057a68c845291313558a12b48a8ff1a2d589acccf64bcc44844af4448be3cd4ac51116a88989ae5561422ad1252b1441cbe156914494abd05660f474be328094344d2f3ce22b94f85ca1c2251e226a634501445729f089478b93460eab5f84a58ac918b212763257b011a3152da49a5a0ce939d89f17f532032f5ec642552f5c8b95fc459efb)
(k 9 15 0x7c99e2e4833e4cf7788383b0c2e4bd8a99ef30f321679a7d8a25e485fe4fc2c8abcd7a3cd2f25e3ceaeef3fc89913779fef913e1aaff464df0761a8449497c65e64de262b4d17f87fc945ecdc4fc4c898d5778286bf257fb0df267b245e8bd8aa0e67817b195cc4c68a9292bfccf0b9508b9969194048aa5ab95ec1d86bf17e484a5455e6464d1172bf13ef9294ab96e0a7574f8b921288a0245632bd3151e0b98ad1d7e89898cf08ca1268d5d86bf838a10fa45542c90a19ba5ab920e8ab45feab090cbcef5b8b92f54a51c4f8d15bd7cbf16eef8a897c645fa2ad183828f4968c552110217f613468e2e5df191020b93c97ed1a3c459efb0ba44883974465015e98a894788941d3e113475f8c92e5de1f2c90f9225074faacbf858ab1f2bf1565f85cafdf23e4a56ac4c325196aa525599eef106226979bc5c9aa9f5089f33d564a4852a694a6685a8455a525caf57f07618629ab1911e4f9deab1de2dcc327e32a5192354b98cc545c9a2484d164b3de624cab202909a26aadc6297227d7aa509f11e4fc657a464ad649722ac5c9aab768851d56a12525caf57f1517268c1df727))
(k 8 12 0x26eb71155bbcc9b1153e53633de64547f9def961b2441d7a4054a6788a94a67a6de62565cc2d86bf0bf126b78a8c93460e22ad1127210f31167bec4ddaa629375e9721a2629e59233c8317a4f93f4556ea10ad8a87967b25e60d15ca7cb705c87968c556e2f4b939a4df63cd2b1ab0b0b985afc354b9528d52e4d18abec284c99585fcae0e09f20e331533de63e46ab2616253151726a89394c1df6736188ca02688ef44bcc3e63f0b12b8393f41df61f31f85cf49ea0e4550733da24453f3e4cf25707628859f6d519d7295092d06164fdf63441f6331517a8979c84465414285063290a02857dafd5727)))))))))
(br 93
(br 132
(br 135
(br 106
(k 8 14 0x41c132589c4839f259a565689c3490c044ac44e5eb15995319054ae66a7c891ae47cb162633c3d99e59c6c5f8a9a0a42255221064a98d63232469799f138691711718c2c52e779199f0d20e4ba5423532b38085fa2681226b3166b90b333e26a92c632af16289897153076294309738acca92c6332d038aa4952fcb13141e459a36da2feaab995c444851624253ab5f21f2ab1ec974a85992b01287214c89ac8c4ad238390b48cf648d2e952464d616b35892122258c1c2558626aab30e0e2c5219194441acd52f5)
(br 92
(k 8 13 0x3e686ad0c58ca26266572f14122cb39aa570707b25d265587b3e4cf0979792355d041ecf92a92a1ee0ab15684692a9348c95a46ab16acf839dc8c98a548b54c859a64cf8d86199f3553461d260ea10ab33e0e19505216954c90b22685a4c2350254b3d5aaf119598f9132b3518cf30c5a99e91accf92bf2b83cb4598c57c896c2dde33c43b1433cb31ee7ab51f24b8975693248d0b54d2f3da544b8ef3d99e59c165711)
(br 88
(k 9 15 0x1432dc226b38ca032f1f25e89aa932f89c1c257490f57cd0d5a1c4ef26611ef995854d2646f58893f1233b8c6bd0f591be41c5eb2b83aac8091907b7787ca3c7b416574912a52455bd57a2f489a57493d5f245c524f54e9bd67435694d1134ac9d4a92b7abe56e2b44155b2b1662ce273d12e44d67191521bd6625d7b0197825cf92cd4214223c7b55be43d8c655a5c4bacd2b2b246236564acf61ed56f588d4c254b3292bd56a328084155a4ad245e86f59c0459c665eff08bd24974ae721664aa644a8ff1ed0a18c3d9dd6b490954cabc4b89b56af65e14938b0c2f6932f0c34bd2a186f538cac5e9ea555514a94138941ad85e93cb3156549dc2a52a7a95156d0a63a4c8e0f0d095286bd809ea1dc8990b80af480a1a4d5ea50e56950af4d69a7a96e85bbcf630caaa1b23838466262a71980af48692f958e2318618c73d434f54ae6a85a54ef4b83ba840eef52862e630ca38891bd51a871322b72b42880a32995e8997a9bd671b)
(br 94
(k 9 17 0x809ea157274a90b0ef55bd62222643c6d0d1567d3140c6b31ec3daac3b8c6978d8919870d2ae0e9542820b5348dea7b2324061648dea972463150161957072167798a0ef55cf5eb114790d03cc352a7abe440626226ab3e90620ca9c4d2a7b2027ab3d6e12330e0e143bad4d0b435053d4f6679e4839de50d13222ef3daac628b34ccf54352a77a268ca5d5a9111e3d5f2186b50ee47aae0e67aa446cc648cfe2ad3d10b3be36f5888629ea5d27a9792f89d34314ba46d23a6c1c4ae0a9e9054f5eb11478cf0c53d5f246d9e46e0e5d0cf95a0e4ad1b7ac4441cef0f7135a91341d2a7ad356e15b82d2482bbc918ba8289748d8b1356a848883ca5483b14b522644e3641622599e9354e48da6691d341ee37514861a23711485ea4348128618a4acae5f2120a48c7b7ac469221d0b16b2f0b597c4c67a167792f89a440cb0b97a37218c93d524f510b8284bc2d8a2471b7a9e42565689a1644c798c91b7a92fa4ad54207b5ac6c678319ee4707085254c5968ca19e878c9423152e19e731bc43a164d994630deb35acbe0299)
(k 8 12 0x8120eab20e89a470d16e28307559dc8692b1ed2a9920e4c922242899de59a46322dc67aa47fa66032d16677a0e20eaba4819f5f1675b9e867aa4bf256ab2b3bd5b110f64ba0e41d6e678ef20e21b2342cf69521a216871be36b34c91b41c8dacd52f5246858952ccf64be5245d0b12a7b8d89525eb37f84ad2a9741d864a54d09595c1d6e44c38cac41ce25ba7489a57293fc465165987f22d531b67a84157114a855c45524351146c88a36a94c8c32849790b77a652e236992aca125e4991b61861cad56a909548891bd4e30d8392f41d1130c1c622ab0a9cad21499ea0e638aae22991135b8ad55a5e256ab8892983a85f2c5)))))
(br 90
(br 119
(k 7 11 0x12b12f7f9722de970b10d5bc4c26c8f5e94b5b9571b1ea1fc37a3d423fd62142a36188f558cb16286a544291ea1236f55b94446d327f9131eb1b55a5c2366f3fc37c2d32b30a39c850c64465425ccb65e10613d47174748ca5b2f65888b0e5617a133b0aa7195083ba865b2f12f5cc46260a3a9b2c97a842cca3658a350d2e36cf)
(br 131
(k 9 16 0x1231292e6468709939a46ff2dc48e524a6be7fb0c3b9feab106a18cf0fe7f99f4b19ebf2ae6622299284ab898889ea8d4bc6590623646ff2367fac43fe96b72ad2a2ac2ad7220c7f50b3c91c448c843c8dfe1467167b2d03170955888bac4ee16317117589de460bf45e962fe46992828ba4624f233bac5ea11952d234396f2f3fc26646cf65c344ac80c8e5a2fd1b234296f586ac4a5a2296b5495a2696a232f3fc4051a9787ac3563234392d2934b46ca492b2b0ad6ac4d6e09f2311341cfcff619174ac99cf43bc4c95bfd5648ca5a46774b45cc4447916a167aa4978bf0715ca1b2f096a64a997b550e4ad237f85fcac2fd2f142a4aa6c7232920e240943498c949548a9214389225cb2c8da866b4b67acc40962264a91527904ca6d6265868990772e9672a4992dcd65910a23c9b4c99602091a64fe67d2c23e46b17a8ab1012c51ec31867fa6c7f9fc3d835cbc694cadd2a48cc3152cf29691a32ff08f898ff41add42bd)
(k 9 15 0xbf404f52a4bd4ac5e8d59585fcc48dbd62f1525e5f8a9a37312472b4a893a3c8ca964191146e474f2328dcbd7a7b11b2366acbe422374f2372f5ea5c978bf2025bd72405198dcbd32119a78388cb4c973194065e872fdaab3054b56be5f8a6c365e23c8717255c442aceed59f92f1970d0b93565a50aa4658a15baf62a1573f2fc2751b2ae7e5f88dcfc9197f2f95a5449e9a1de5e65c34b78286224ca3e4e12ab12329904f50ade5e25e992de7ebd3d82f68e2f67f1b27eafa422857b11236264cb86847ac48ca650b5ecbd2e2fc6acfc6ac5c21daa17e8da1c969bd332f5981072f146cb0fe38c462e8111b5091a2648da5ea19a86acb448a5ecb25ea18cacc4041965e2ce37194c88d9fc5351e4eadd42bd091d852d6aa362f5234b65e2e6222042468197a3d42a967c4c2a44ccac40632b397921257051358ca56cf25654967738d8b325454967190b397c052b969192cc4192a80c8c4a89598a32466031b21a67add7a434959ec22cbda9a56cf2324d54b869171332b1630d4a826cc65133d7b2310109937c66364050d466463543786a93d0e9995acd96ff)))
(br 106
(k 9 15 0x99c1c909ea95c2c59895cb5fe3e4b30c348a54b18390d3e4a904b5fe637c90d549672f1324cc7f2bcf24cd529516686a02a30a92886f7c8af4fcf64fd6615e812cc5c94956aa59f1346c8c45c9733cb9485162c4ff15e2c467a7597171324e8b14bc850215a4eb3c97c2c96996ff1fe9719e7fa8c89946b910a4bcff4e843bfd2eb15990733ca32260ff9094651918ff28d664b4af83a0d531916212191aa490be69e3e50124319578a933c5052a58abc549230c6af4aa460e3e451922b78f999a3c96a2215248be50d48d1f3f05ca451641d2a41d522545052a46ae4c57cabc2e552cf89aac4995e2147f9ec2152d99c1d2a20e90cad0b0f713459132322565b0b226a359889a2e8112385a2624c9b25a6322e7f83a548991723296a232185acd6215e7fa270d13328e2220f3357c5d721ff232627ac2c56890abd321fca35cc4df2bf)
(br 92
(k 9 14 0x4165eef113679decb2263fc4ac2d136592b44e0e41d1119697046b3e2641d2a1329558a86461f21ee271119e91c1d7e3fd172cc44e2242d96ef829fc859de82a0e2ac1766a3e6cb075090b2263e616ad12e3d99e59c6c8c85898e4707578b33bcf9059c4e6a2ad238b8a1959f3079692b41d13226ef12f8589589cb48393f89c8c8b96619e5b1269719e59c4ddf05889173146292667a5c7c9de3bcf967a85969111948d423bd1b17e4ba4c85abd3233c3bc4acbd2f49568bf3e47c8cf96c4e221dcff2bc57838c5d2621a932ae82bf0cf9a82fe5e67a4caf869493162f19142578c326ab10879ab3cef230714688d314994a8ab33cc354861a464b9564ca55f32d8387c92a588f93bd26a11269708b2063277b3d973318655855be6be25a828ad58647119f859c1454a843b9f259a5e5e1f28ba4c7caad7e25c919868ba848b8a9508869f3413baac152955591749afe0e20e4b97e9320e2cc59c1e468da842c646cb7f87b16244d262331361a84499fe972228daaddea3)
(br 88
(k 9 16 0x8cc5e67070bf15a4a99677c16622fe027a865a5eb38cc2c4665e46517839971306f918b328ebd45e3232e0a48d0516719246ad0a1919965bd345784ac8d1e82c44918972cca38c8bd2ce0b2f898b325c9ca5e2062265c15df531497c97a4a895a54959237cbd6220a9a5c7b4ac462614739095a84f64ba0b11778bd1eaf9057c5e676f83aac2472f898578af25e8bd24f55f87122a2dd0b4925ecb8cccc579962ac632f4cb328bd32caf4a9172f4af2fc5f9fd0a17f4b14954ccd277ac8e0f0d086cfc54abe262be0e285de20ea92cc8095650af4286165596eef8c85e96713828a91ea54e02bd2424865eb308f2be1a2862f0791c6c2dccb95a661f259ab498a32bd32e4623291d252d32c96a46215524b5234aa642864625e32bd065ace3216f2195c165e25c910bd8a84acb62f3308532e2e2155221566214cb28459a352a4d47f5ec8e0e4151932c599052ad2a26c7f5ea8636ff)
(k 9 14 0x9712e5590d5fc1c5597e4ac8d222ab0ab88afe462ac45e2296afe0e9515632dfe3d455c457ef903dc860aef15685a2e24cab8392125c55a572311b9597f1312f46e62264cb12f1b95bfc949567f891bfcfe48c7fcb62f074a92128c55cb496a421572144e7f051fe49a5dde42d1321689c4489c1c7fa162ae26bf098cbd077f9864450755c8df2a1018cc34aa860e12b20e7fb0d429543423cff82bbcf625a88a5428d26ef4ba44889563d51b445322fc2274148e22ab7c91b3fd2330c869febf1863fdf250442afcff51aae0ea920e41ccf1ff214c8cf214c51328a90b0713acb226869feb7488809ea629133f8f53164212132c04c5968cf13b2f42c8dc8632991ea6295a3d4a21bc7b3e907808c53fe5a41c7a98b1b32c77a26ad8ca452e1f22bc8f838b790aa47a93d44c77bd51e3d50723683c04ef2224556e8391b41e33133e9412164c4f54b5df1141c4adde838831ee264ac99a270796add2a5049fa468cc4c44df28cbbd5a91558919ec56a5c466362473112e91c665e4be17212628c8b746c41cbe162b50b13f3da16b77788896e9523719236c50de48d1e8d956ad89a460a11e2de7f132568da26ef227071327f88f2748a98a9189883b14f50cb3bcff56c54f3190b0cad2a233339792f32dfe12b4d1de7fb2d1113a3e4b325dff2f8584acac4192e32cf21fcc5106b74acce0e41c62a2ab70de47b2c1fccacf89cb43fe0e3fc1ecff074a87b46c4a98b07136568a9314de26a6131bfe5e0c59795a31596ff9092f33c6f18a8f0cf948cf479fe272319644e2244e362572f46c4c65f0b908ef07b2cddf4321633e26b70f54a8b389c6c23cab1ee271148c1542bd))))))
(br 138
(br 104
(br 106
(k 8 12 0x4ec1c40952588932bd730b13a678935cbfc17258c8e322e421cc399c660e9704791367a4c4e9521b56248abe0e2be16ab09313349c660e464937f8f94643e44dc65023cda61607fa0e7da49e436969859ff1958885abc1fd267f8a4a4e16795cafc5492b4652e163513c8a3043c64fa9d2a50a28c5192eb125e89aa49d9692b07954c9622275230b38cc2c1ed3a45c4d5f0f2665187d5884ad234cd3f2899f6d5492b1164e9413c94f3fe933316223cf25fc9c1b491388b11e4fe5047954cfd2627444c5590ea326aa4b19689faa4bf0c695a2e9f9493cac622fb)
(br 141
(k 7 11 0x45cef4a45baa42c6167fc65232267f8ff5899e11383c6586971298387f252b78986d0af6796e5e8af56a44ab92251a16330522e7f9134759e1171328d6e45c5ebfc51add6228c4acac3d4fe3d5473f61bec44e3a8384ac143bed31312ab136854a3c45c4e6641c4ae522bcad8cc149f9de6192d2e4f713489170a950cfc475427abbd46ab)
(k 9 14 0x21616267c8dfea10b9858ef2a562ab156978f52e5630f0f54cdfe274a12327cac4a9126b985afc7a861c3dde0a124d3a55be50d89896c5c9f90a7ab0cab24df6a3156828ab25215eb94a6270577844e5e92ca497c361e4150d2e4ab859051199cc3c43cef99919496463bca989da441526b924627ea189b3dfe3fd3f126af08f266ef1533f2bca24147cc4d9e2f653437dab42e6562a5ea07961c3c186735cc15de4bcbf2e4256b187854d3d7e485deab858f919ea90a377952ab19e43d3f61ca458952568a93bd46b97dc447f8fb42e1a25ca10a17d87dc2cf2ffa489799e61c3c0f29528d2645d0b13f1e526ff58bec19e87d0ce285aae721569524ea105fa4cbd38a7461a0a30d2e33cc3508cf28d2755856c14a330df691948b106d58cfc4e8a344d23292262844fe267dac4da3ec67c4d22ff10a2f45e9628541848af4518f228d229338c36320c35195a791562c4ab28cf31107b67885a3d56af0b13f863255462fc38ccca34e8ad28d22935c8579eb0d3fc931fec314630d0d266ff7d886b3cc3879e40fb4aa3cad498a361a8410a7aa1d62bf10f2fdea254ff33d260519992695478a10c347542499ea9551aad530715282933415f60bd489530f227052668393387a26a11211754215e51bd47c9872d48952fb9490b0f55493344cf30f17a2a5ea4cd5efb868b12a491092ccd133cc3c25e7989c1499a1e44c9da1e79b489fa971367a844e6962843c98c338f2ef1268b99bedfe12d7abe48c8957ca84479421fe7d90b3fe97394a9e41d4bda090f3ed0b266519f7419c87b1f70b1f7418c9133ec899ee5224e5692b4b287137ca447a89150877a8d133e87dd047d85d89c7419c5f419263be270b4aaa556b7)))
(br 92
(br 136
(k 8 14 0xc316a5597f612c25f86aaac6ab3c83b0eb2fb20eb315a3d8972acbf16a24cff05073468ff0f838ad7d92f1622c51e56c3cbf85858c3c2c61f0b5990b10e42cc33c8298e6619267997c3c33d5a24c56b0d0efb15667a0e85afd532b0a94160e17e10f4324d052fcb28d3545292a36ac5f7172465597e4b4bf11a1ed2a5f86d58c3e562b49595a8712d8b854d867ea3146bf0cb36ac5f6f92164fdf621f0b0932acc32c546fba790b10f94bed5a15afb43d2f0c387ac4678b1559494994961c1656ef)
(k 9 17 0x32d5a59c4c2fd5232e2e898ad2fccb86bfc568af24ecb868ad28cd512acb8b8a117f2514249a8cad35552fb1426593317e2452a51bee2e544af15e65bed418689719eb516a48c1495c3d661870f3eca092b44e1e254a37da4c6794135556af08b9f68f678a355986a154c1c24c3ee9ea1518912bd5a12667bed0565bbc0be5f91ea124d3932c65926ad83882b2cad8590b1466abec569470511e6a9074cd0b28d2b2d1f6cb8b8bf1aa52e0efb29641df6cb8693b57d17226cf0519ab5f89bfd0b087071a5b3e0e25cff2970b6aad44e60e65c15660fb9c92d414fbb0a8c4e5f63ed05b0a56cb77cc43c88f2b4d5578ad35448a16af25e7fb2d161bd2b50442c69b0cb46a95a354f223cd52b62651a4c5595a42daaaf11a44e3617f358394124cc351a855222644e929a962a119e439627110743d627fa8c135a5b3e0e21c43d5e1624c8290eb17fb2c12eb5126a9388a324caf40962d5598b112f5092f49a8c5895ead21612f2f4992f4159e58b2ddf191524092212395a5436afd42275624b4a117e9315624df61237fc65422857f255183896254897c3cfb48a4c40922af568af08728e322bec21f61c626932be82a90ad44ca34995e916a83fea2a511367a84438fb4a91746ac49186795ead1634f7d92f3fc89b3cb18ca4596f9))
(br 88
(k 9 16 0x216828b732df632e1a3eca1246cb7f8b53fdab4904365e87a74af858ab435de4950d3bdfe16e3bd969d2bdf739149568ff2b57a21e7d9570d20a7dbfdde790bf43c4fdfefb9287dadc3ea8e1a7aaa48b9de17f0b3ecf55489ccac7d92783a16bd45c4acbf42c43e569fa2f0792823e1f2b45deaa91392a4799594f51e16ef55820e792acfb54c94ad6a82a67e2bc6d8bbecef8dc44354e23fc9dcfc9d1e52623cd557836b5410eb5348a32563ecff9fa3d0a42c85bec9fbfd26711fe3fcd218651a1c6306383aad0a2acb7579f47f8ff5b87fcfe36f554895c2cfb21e9fbfc4fe4a2d6271b02161a245fe8311eab3e94224c8d9567f9b50f2d4e30703b4792e26687a3c973c91b2371348ab44365e4ad1e7fb2d7a46d0f10f2fe7697c1c6aa36434d546e5e3557e87c2c5691312f3b6a9968d8abc4c48ab51b10ecb46891a368751bfd6644c6189d5bbec5b87b20d9647c2c859135195aab25e2dcaf4cc5ecbe170d12f8592589bfc97933858ab7fc6ddf190a78efa1bd62227efb111a7c2cef9282dc65d1d2f898ad2dccb10e5ecbe17192226589d7a8f55e9562752f17a55cfe272311e5794f16e56cac9295aef1eb174e8ad28c1532589ab27aa3e7efbb089fbec46a323ed194893a3d4bd3cab40c6ad87a32499eaa31334ad174be1e3d4af7dadc3be327db2e1a43456a1a4ecbd8ccbc4ee3212f56943691425253f7aa347a942a39188d246a39693311e51d1c51919292f547cfdf72508ba364625ebd1673b8c84f2f5177db2dfef9)
(k 9 16 0x8b87977c6c4bd9e5b987291fe3fc839058da5ecf5992f25eff16e67c6ddf1910f21e8dbbc77b0c4fe0f2f948ef0c316f2f839f64acfb77ca442e627ac6cf23ec65bfc3bd1e6591b1b49d5b8618f65b91f07106cf15a5b9968dbec4191e1bd16ff27c4c8396e6595b0523697877adc7fb2c77c6e9a1f67f9bc3be374b9291330d2f1139f9df1b09722cfaff569e632bd2264a4ff7d8ad0e21e55aab92893a22ab0a3a0d435b8ff65bedea1133fc77aace2b71fecb03cd0df67fab63216f0f25f1912f87a33271335b996fb8687fc85132223bd6e25eef24afb44e5232d2f25a9fc95fe911ea30cb2ab2ef4887ac85132556e9d12b46477b2c2ddf677c9452ab4f5948ad1de4bd4b8cb2c56addfe79509192322be1aa51f614e65a34659c4659961a9111121689abcf248c8991357c3cfb48ab5aaf91ea3fd0d1fe47ab490a22f53c888a0e7d43488a42f5558ad123251f261c44434f55b95b217d889aac1fe832ace30720e8d87f87d24616839786f2ad1b2af2389a3c3ecab3887928285aacfa27e77a1e712447da16869ff2141adc8d90f23cf2ad8c8b71255bbe446d6188a332f11b48d1e46d6e23d5a58420c7fb0adc47ab5f3131ea7f87aca4ff5bc85420ef97c347fbd42f495868fb7aadc30c48adcf58690d3d5fead1fe50861bfdea28297a16711fea15b842d564bd135e8ff349c4a18389113b2773f7f9a446bd55a0ff53d2c9fa8c7fcbc505462dccf11ebd97bbc5597a3493b5688f1bd43138dc645854246c67d855a4a4879deab27f1b7ac456a444ab222fb0830cf458fb43ad4d243d2710f4fd0efb4287da1c7949c64106932be424843c95643c643ecf243caba1e798ca4ce30d15e88a320f289a42af4461e4456a465117dab5aaa9))))
(br 144
(br 106
(k 9 15 0x12d04ccb5670b92a1a10689a9424d3a89ace32b10ff3c8b55692b6288da572d10659c2e4a082569e61a2cccf096bfd06a58caa48c9134344bc650a2644e92d24abf4cace16d1096b0d52529222a49156879628ad132569a496a9632f90419e8f93b9a24fd1b22cca42e3248d7e2656a4bd1342d233c84f53f3cd5c439562cd330b49899081418c63e4ee912d4244815acfc215324896a8b0a1a14c69f8a5458b114a5a962913b9e48c95d2334d3896e9d16a3c8c54c8b38c82dd2a793483cd0d19122c53bc6e760d24eb441ec655fa646886d32a32b1077919068992344cca910a512acfa185bcec4ab3e261327f2a2a198c48b16467957c04289163c895a86ad7c8af274792cc62a331b26a4d69e9e9579595d2b686f94c85b932951328cacd6216e67a544893b39146559624e98a79286316364d54346d2d1e4710833cb164699688a1c8c418e27c84ac6c41a752d91aac6188d9869520d4a7c8619569528683919e552f5)
(br 141
(k 9 14 0xa5389dc8ca141056ebd16ec5053936599bc97808a510a97628953142cc71a19def5122529361ed6625459a469b5e87b7ac056a9920216f0194852c045bbd5320c67930cb71de9f9669933e321e52915b191ea464f55a889c64f2995e85bca452c644b94a9962a8414325246f53689a8f2ad2859e1e4ab26c3c9564d9c54a1eb23146a528436843a8d4aab6295947486c8c214de2326943acc5b9463ed2a8684c8ee9180a322455acf21a21442a6e02a50ff52843a65662ac38a1cad1868510e3795b2f87fa549b2ba6646f55aaa45085096a99156a94a8992dca93be1a1943daac529e4ac94aa1928952a48596e77994388b3859de2956e2d5527716e2cd329b8084a9deb517a45dde7924605ade687234a9de3bd669909b4c8992f8a352966a97a8319dea50ef9d8b5899253be9f4d2761cd0d2d6aeb99357acfc7a89950ace32b10730e6a15b89529c5ba85862448b12a77558ff30c4aadc2ea912156ea126a778915baacf618a4c89942c043d90a284a1aac539bc7b0f237a6d32f5918a12c4858c63d49d2a4319528537a65662b47b1fe91ac48ca462267a9ec637fa6451a46ab055a55464d49b464c542b0d2e3ec4c89948c4d250ad48c14899365493b1cd2324699a8882d4c61d651da18912a4999aa542652214250cf2571ecc3ac84da64a9101494e75934a159ed1)
(br 91
(k 8 12 0x152509a2588b5285872b034587257fc4c09da9a52bd508a9a54ff1064ae9b0d58905434ab10a50bfda27b0ee428955e92962841ad489906bd4c9534a44192aff508404f555919494f57fa1a832021661a7aad55227220d52ff0839f8774e95f0d58a944a97a2544a901464f541af4ad4c824a837f93abd508b50ee952b55250c214f59ca86fb44da2cf14a32a025092a294955883ca94854655a2a72b0a1254b14ed0dea0ff4295ea12a644d2b9488ca572f7f9e58af9)
(br 81
(k 8 13 0x3e48c956495fe86ac455b448c9624cad4619325589d9eb1958849987292658a548a113255b448c9a232942b1368a12ac62952ff2323453254c350a30c8cac4429427aa22992a56b3f1326194230cab0f56195723295522adf23d51118667a843d54a678509eb4b156869fe859faa56a4043e925414ef568a97aaac465253d552ff25e91c35624bd2333c9ca4a7aa22ab689e48098a6892555919227257fcb4508b307aaacee711233e50e9b0be8b986ef588fb0ef55a546199e8549433cab9c8ef4cbd5a29d)
(k 9 15 0x1433d4947cb14f5344494f5589a27b1a3291620e2f5315f23144a9433d19f251f257bd5522d49ea4a1f3533bdeab11ded13daac54e2e0f6813459e226abd4cb10d1899edfe20a40d4ca1a941bcbf4e9feb38593d07985c944aad47da1649b152903d9f32ba98f59187cb146788b3686d3db44929eab1a1aae224642fe028cad41e4de49b142fe0207132af459ad6322152568a7468893628b5344c595ca4628d10c639926c5958689372314d62d6e022ccfb2932b928932ccc514b391255e98a7316da694d41966b58cbfc5e9262a6bd2bc5898a937d93f137492f44dabe470d97a644ad231f34355a1a1437caad0d4296a3fcab049c65fe0e2bd5592950dd4a9142344a986897285fe2c4f955a144c952b59f87fc6529344157115aa643d522f92527f966a9458cf42d1321689889a56f96190d91d5c858f961a463fc7a9fe85d4e4a48c93a1753889ec678cf3e4c633c6798df63fd0d9188c93662952ff61cbc2c54a678c57c8316a6a10f667b44829eab11517a8a53d58af955d0cf23e4a9227290cf54c355e2a4530b53d4e230dde7b216679131670b3dc946887ca4c8eacd62186d106f59ac4f94d850b0d532f19e1de7b2cd62689f22467c966b17ad0d3aad)))))
(br 90
(br 136
(k 8 13 0x7a96694a56a6bd14a67967172323cbbc1e56e1ea795e9191e5023bc5ba548b8a5778f55e9e5198d91707b4894abd19eb394a843490b33eb246dea40481254f58b9292028cc6d6654c4a82ba6e02136718ccbc8dc2c3d90b8dbd57a12a51c6dde991427aa022fca323c809ea628f54aaacd51421673d296022ce322b73f1872b2bb3d7ac6d0a12f43987291ea598a352c6d36a91528b9de187559591709585cac61bbc86b91075497a7781c6a61c67ebd45cef808811df1b5088f10b959ec4fe0277a5683aac3be7a80c6d2a0a9918a9a8aac5e9524ac6deab1)
(k 9 16 0x2567da0e86d4483cb489a567d8599534926b2d839dc958b77d8a92ce0ea12f46787aadd2f9f859d063641ccf16667a0e8b2833f0a5a0c6e723bd13968214e27a8f552cfc8d9aab333c4a69214659cee1b07a885484b5aa871fea359d44166d58588726aab26acf839dd7214b2a4ef28d13a6adc226bda88ff9f8b767896bfd672f19e0f73f33cf219eb33bd471b19e5e8cf59c1d4245d0d286a9a1b490f5a99aa86a0d133bc7aa92236bd898b777cfc8d9565e8979dcbd0833bcee1b0758c64172949ddaa1eaa92e5590b354d05190995eca63641c5e942b713f41e327102ce373f41e324bd0713f8c8a53d67b1b54a1446d0d43a161ff2f46d662cd42045e36879e8878ccbd7a9916626ab93bb56a2166911e4a92e4232912c57a1570714b2f549c42ce3214aff46d52851ea4bd1b59885c6dde22677c6c3dc1c7f8b3a99221954b2f5ea665a1de86adca335477ac45188728daab914a58907478ab2c5465baa4918872cca9458a53c877aac9fa4659bfe5a1de8691959cee36851361ed0b828464634193659cbd0b438ff5652a14a87548b324659a6d070b342e7a136478ef1b26c143b91e41ce28711e5b93f83a552248c4787b3b8efacc6c8dc1d62bd11b5e91b216ef13f54e36bd4c8ff07fd967e52ea71b54bd67301))
(br 150
(br 104
(k 9 15 0x82c8c7b17a82b0c255f2b720a2ddf30b24a3e56ef50f90ca1f50a99978c39287b226cf10e2159e1c57ac383a742547aa8e72414cf0a9518f54cc8e4a48c7c895bd51d2cf233c952c305d3c9494cc160e2a6acc1420e9558aa622ab16e4c891c0433d6e51bee7288821a542dcc348b144cc14266465599e61cd60f290679869d444f612525505a1a6641646ab0d2c34788720a1527796d2aab2c546414398f69d4cae40e3535594f618772dcc38390513226672f59184e9ec850a942ac44bcf644d2f414de99598a344d35414952268513948952429144c88546acc466269d67c6c5589d26566146558b961a5c255524eb3df655489ca5192271b13b4395659e4697038a2c38a1c42a0d52c38381ed06852449d12bac855bed2b4b9591a5869515eb97c891a5c4ab0c20cb343859aa4995192312b3cb3d2b391465f8a1afd3a19e7b21c5599e91a5c4e956c34abe5ead5)
(k 9 15 0x1134bd4a839c442cf28ca4a4bd2554c444bce23bc55a0e3bd6e914abe49284cb3e2614b2f09d83a55f24bc7c9254f4f29541622a10652165b89b59bfc2a28352a75322cca141c9aa6c9a8b39ea1c21632465074cc4c26c55cf5072c95b16f3d94859cf47d4cc147fa364b90755877a3c9a9ec26ea6b7948b713a55c1df29548820e5e870cf4288352c4d530116e41461a8dde3bc8b9df110795ec65422f44152277c044ad2a5ec4532146a541c5f855a3ca3368ab8387f95699156a352c0455849986a1978ab5fc4552c5020e952ccf42b28744ce31954861aa461a442a4e319030d2aa93889ea0c9548bd5f2d503493241d52959e817d0754aacd59288d9fe6aa946aa37070f61952e2ad1b83af42272f28dfe496361944e952716aace3241d3f0ab4893f7f9b4a50a99a50a41d522547b2a63ba3c3ea6522bd07b4e8a9cbca346dfeb3808852947f96e157111feb77d861aae0e9510a214ca083aac65aca14a538c641dd224e95627aa9a9213291aacbdff0109da181c586ab83bd5f2b11622c577858f21ab1912236c462e26a7b33c58a029928c42cb14d4f6519050af8c88d80cd53291598ab28c51a0a1469541451a94f311778b1232991864a93350d3b48ccf0e2c34ec1c30ca31ed2b1127ad57c897a4cab30c8392524a88a5489b15568f0c3aa94a4053d45cef6281de0eab9aa8c8c93d7ca564bce241cf9488f9a092f2173d88b5552b9))
(br 156
(br 84
(k 9 13 0xb115e7abe4cf1254bd239f95e132d14e842c1cb329e2e50d83a96821aab91074a9aa4350ad11a2f5288b129a2c67ea52cc3ee5e9d987078ca0c5ba36445aa4452a3e491cfc8887d7ac6d460faa312b4388d9dd46a5a089512a6aae420e774ab444abd4a22950714b2167e21636a31aa5193b83ac632ab0cf8c89ec45ea0879ac1c8399ead222d55c88d9ea21448d0ef59f9b4428b70daab30deb0710a7a843bd5aab31aa1dd0acf6888316e95203233e457a1a4ea370721a7f93a8dacc5b946a558a3430da21feb1928a3629aa30c68bfdea085688db250b1265a226525314db01055b5428cbe18cda9968bd646186d12c461a47252764991d55986c515646d86f58390d10d4748238b1441d8b010d588a02f57c87d1ea1274b8c9c43e841adca380849a74ff1270d38ac42ac814053251b143d5060597ac452ad51116a8404ef4b51ae54a222d1294852224a97268b559e79)
(br 78
(k 8 12 0x6abd43284cc64654392a2dc23c837a90b32a660a45c4abe4f56ac0428e3292a0a434b3256a221b3ba084a946551668d3be02b903c8ca779f71d5691d2961a13b8394b0d2f4a6a7eef2167face324652748c3d9197fd247c90b77a2eaf0f920c7ca469b8b9de17c771bd673b132464658d89b83af602b10a341e76524712b41f3359da8d5641d9e10e2a91b016a8991e4951868718667a8c186878c93b869f48093b86a4b5942877956679aa79156950d53795642cef3dac55e0cf41d072f25e3c83cc1d2a9120e4d9df595e8859de9911ad50a26a8793da5408d26cf2c392a1c48d0e6188d67826a571ecee71234ef55a8dead1)
(k 9 16 0x20af51de4157ac514a25dde28caf24cc386899a76af2767727688c5daa0b34b956870559ecb728a541fe9923e462ae1654d5b2ac7a9be37055ec0483a7a77a1a8088bca4ff25c54e56ab0f33d0b799a570d16e4b957014a895a46797a8ad12657c342cbd411b3d1dcf52c88724c519dcf5328f54ac05aaf9105958629aa82a4e761aa22ed5869de790d555a547787b59c155e28cd5186678b3438ef3d9569525677c1622b9052a4cbd1e4af8684a9dead1668b9deb9889173e4ef4fc5c8b7869176aabc1b4a58b83ba356642d7a2cddf1b80832c349fbbcbd0659d91b7facc86966a58cac441ccf5b9aa12e55a1c55a544358a41c6d929e57a1945ba4a6289986391c05256a9e43199e42c31b555618d6e9557826e469911b48d334b16e869566aa1c5596e1f2ab6aa54928d5918a9aae36a37ab448c8ab6288692a465669910e434ef20e954cb144387f8638da5c83aad2a10e59a171b82885c1532bd8083fcab4ac0448c34808794348eaad02c5052a0491869ea3149ea9e7aa6602d57c8829574912a474475567fab6922bc7986be41de1a7c9de3fd239f95e2550d216bd11ab314659bbe3701107868974fd075e88dd353f7787f8ef9dc6d6719589070caf933c435322bc994a94627e9958a0c679233d98633c99518c3166ff3550e4055958a5c2cd322cc599870d0c353b550e3e47c9333f0b33d5331b51841a65628d1fe6a883c647fc06ca2f4d53161a9291731525202ff1470d356da46c80b54929ab0dac8ff04bc05aa7fd94589ab0d3e8859fe46e46997a9e5a285)))
(br 84
(k 9 16 0x19f1927e4e9355cbe4464f57c919528d167adc2b4d1948a52cccf8c8ad1722bd8b130b9314e71914a5898b0d7ccbc4d45c93b2bd2386d05f211b3f226af27657d04d194b5428450b465207ac8d0b3d06d62ca602264853d4b73fd2f17238a9450acc52a6acf8cc6c9da561c4952e54a6787acf6461ead50f54a972a50d595a5eb31723442e4953ccf5aacf4590146458aad290594a94ab91f6d50796abd67e246979e45b956678cf5c9aa95156bf0f5559aab15784a9ea919b45ca949ea02cf172529668d0f5369662559ea110a17d62ab8dc44535255195a6a8928ab0f29330ce25696430d423551b35839294948d8ff9292536c8c4a50d15f254c9aab30fb3565286a4acf2965898a2accf9a9ea6a8c34bd23928af4ee1a1dcaf24aa194c1da23d47f8ff58c947a90a58b545190b4c90d428b920daa17f2b22e9591c95c369a1aa7fd3c6aa370d9fa9442c51bfe4a9790b10a4cbfe361dc97a0daab325e52851bfe4a2e4439c5aacf0b730d2f156a7cee7e4ed2fa486acee1b078c85b90a0c539c65332f25e91a6b072322167b1b0c342d1bab88130d1b4657a22f1b7ac96020679e46fa9973191193892a44d5a4adeab72025c889a569d9195ea658a2e462c655b2f062aad0a156c50e2b91355cab6762accf2dc678c6ad5782767155c749dc35eb0720e256567a92b94883aaf2b254428ee7aa8c95a4652ce279868a1a5e831ea6f0e2850853887fa15067910aa38cb55f24cc80a0f2f1723c86199f1b48d433d24a7a92346e7a234951e65e2e57e592369b125117a78f933ce621e473d2fd5628c951e63607143947196aa142ae9254cd59292529441d0aab46cd58c883aacd51671b7aac62351)
(k 8 13 0x8989333e0eb32f42349b2dd579293b276772be0f0d16e56a0e2793f33d073c97e5184c946b35c88d83bcee0f0d2361ea7b92af446e563fc95c5e4a0ee930be7b1be5eb358c649a8b345e4a2cd3245daa2331b2dc8ca657b012323d4955b848d1356c7450e3af512b48e0f0d15a226ad8e871528ad7ac656213256cbc33c9799e931c4679268d9ac1d721c50110214b499eabf38c65aaf91f267a463ee3a1f33526a9905e932b333e336523a80c8e5e435014a458a5e42c64f58d850d4938aac1e49538b3ca12bc8c8c333e1a8512b46e6a19e619c63af58384adeaf9475290839f50a2fcb157c65aa20f191fe598c3838994a4b99199f572162bd73491073cbd64ad1))))))))
(br 90
(br 135
(br 89
(br 133
(k 7 11 0x101324a52128c8338de9521e0290829573194845c83daf48bae6aa3fc9d2e54b0197a6446d862fe3229a47d2221d42c384826c8592ad0bd30ca59b8c38d92111254a1d561553992e995cc44485115682950f1150827aef43c4572054c44a14397f55242a58c89e889264a1aa94a8712197afe02d5)
(k 9 14 0xd56790d1726a9019ac7c889aaa721235602286ad25286c1c80b559241cd5445727f3d886a647fa1ac91115e8ff43592445867f11194a1b1f4d81ea73a1b2464a128086767c1cd5172398992e467aa4ce84c4557230f60a980d6d1622c7b0f6cf518a8b2455a5f09568c30b93d9fc52cf652556cf839290cf50c6454c2486a332113542850cf64250ebb016ac4c546522a6420eea4c84a9546120b933c259e0a1c7e12c323e1ed433fb2484b3d5a3d5090c333e13372132919eab12f50ca984ae62225a50c652121a08b54b3e3247d7288c25aa20a5f9c4618f64255695156b9109324b93d83dae50e7f139143512a652284388949c54351116a98487f0b925516a988b3e0f2b0890c695428ab156850fe8c9ec18cab42891d0d193da26022227b50830a1d191018cab72f1ed322b68fa64d508d4c91f0fe53a3f3b6aa1c57a224bce61fcc27b043203538f89541622ab5c92912f3fe13410a74a973511ff212122f4af47e82246ef90c344390a5ea3e53c641ecef9ca321fe8ba54a7a8bd45e8979ed5e4250a4b431a7f3d7ac059221c6493d50973350de4650e2328510ed54bc7c2550d4291f4455a44c952b50d0ad4abd55210a95434f5649115c888b56027f618a15444a52286aa2c921b2144444d5e8894244d728688510aa19ac2410a952b451916a190a0e23e88ab4b9146a18492186aa417b539c8c3356422646a9321050b3d41ea223445cbca307319c5342897a2cee9941d530116f112a93392f484ba0c254a8450a761c67254a2c444d25e9cd0e0d2c94051107134aa430952a151c659f1b))
(br 97
(k 9 17 0x10a6295ac94042b91b356163548cc6d9ea106921440a82f5648b72b47f93d8da1439c8c4388555a5307848565150f5a6c6d0e8288912f0955ac44dd1baca5284a84468fe42d094788a9fc3fa167356ae6223245251f64ab43d53a535feb70b13250a424c58f884cf542809eb1b27aa488127f1b2adeb1190a5483a122734b20e6aaac83a6c4e44ac260f2b10a48441edb094052b1b8f91b4648d88dd352b09146479165052ac97ac348399e142d54b84dccccf5190711b8fa5c1431b51b3ea6172d508767bec12384d361a41d112b6529b0f5888b96aaac9e4346aaac4459efb212908973d61a146a11431922242901425468924251ab59f1b3184ba84f519e0e31f33ce6214950f53897250a1c3892a50b3d464448ca8438bd52e3b11b90a5288850b5442c459efb08719d0a1f6891133d41d1988aae7e4a42b4a167c6c33d42d52e4ab2365692983a6c236952e63e2e4d585885559cc8d91119f1b26d5a1ea4f4f55262289096955b9fc23e88ae4252875ca85aa97958853d511090c2486a950a225421732b8884ac45eb4d133429422262242521237117acfc4288cb5542526224652125e90957117ac542d68799c1c1c52142907232d55081c6132b88b3d16a91f691921424325094284ab25eb39568a523315242485923d5622170950d356e4652104869b0b8ca85016a85c9fc3fbec58d572312a5888f5c95619c479cca7973231eb1543c2e22ef2121629fc252a2264a9370986858a263216319232869eb094051e11b5089158c648c8a12c53654c245492e2a53945c060e42c47bbc0f689526129525e9e847d254aac93d84a8419f2d2a68dd754258c64296a677c044dcab0ae224ff1b3d884873454f2b103cccd398c88b859de8947bd622bd)
(br 81
(k 9 15 0x5ca0295077849ab0d18a5ca7a8691180843501425622b9de0e40511485eaa92225cbbc869522dc2b7099783bc0467c25ab0d3d88690d35676871928095290bfc8695b908a980add161de90d0d071de5496290a02d555c4c2256e5599e649013d42658a6499e85459114248894390921324f59e8852bca1a9f119cc062e1eb3916267c6464c844a8b93b8b133d0a48d2f33d2f0911748ccf52c67ce55e19f5914a67ce467c250a132c53bc061a4444cc04b920284853ce623172028492d080a1277a0c7c8fa13115caac425012731144addde3d47a94b010f511a58c067e0ef0d4fe5e4345b60229deb3f242ef9190120284a42f55b4889eaa78ba1c908b2a7b3f296021426314a578c901465217abfc4a88fa2309090a250742a231d2028895b90bd58a4b51147d72ab1ea52a0e2270944adc42519a891f4f48fc3434c6642889214648ca2709508968ff9ca944293f4f5430980b3d531b1564a4b92ae0e0a78cb545c929406da405114a54f2f25218e3218e02ff10142a22ab9f8b93243b95e2773329e32b12767f8af1de5f018683254e1368cb24f72f11d2c58aab22aad90d0f74d21aa53b8c9089ad8c9a69551b45adc9fa72978c9a6bfe422ddde1946a9627f085444f5438a12c4c6a71015894e485112c47f29e9a40496c445596321ada242e4aea50b19c8f5908b988c562efb)
(br 85
(br 137
(k 7 12 0x45c848ca1280853a2e420f6c90f667c269ab71522a4848ada24a580a15161848c91285578851df1f11254a0229e32bd4b880a544a8ee4baa59f1b2122e4cf236855492912b0916319213015ec1c5c864a4280a1516435010ee77ae55ed5)
(k 9 16 0x6a88ea14af3d672c913343c64678973bdab011524d8d54383da3a854ac442b667ade7222cada189b88c8411273a191e3d98a6a88ca227383ac45c84ac5592326424e41e687212429cc0480a951521290d356e4f5091631940456a03216a9210ef1ea84af521449cc5c8734a8438f6b15e873778c590d345cc56230b27e4059e4057a2434d7782b880c859e8b54880af4a917a215164fc2fa2d522f4a925c8b43cf43d59225c85849178092b88a542152a23d7ab19990d2f461202852a4869ea8895b0f644a14a925e1245d534fcacb3e02950d58b9016788494eb6d3462a1a809eb5b21280b3ea721212424f521a7ad4d922a75b2a6cf80c14254f6579534bac4c61df0b4cd5317aa0a5217b4117ab1848b72730d0f2ef45e021ea5ba16bd13d3cbbcacc5e22095a9b142a5014456e5693d22f4323a7ad4d0a7990a2444a422f6122bc86af43dbd5923162256486c2488bd5621df1f2bc8bc45734d089254b957880a1290953538f884a24908b784c3453c644496f015e8a9254b915a8ca025cd651d426233f0d50852bcf584a02951eaa9a9c1c4455286880c360a1128ca2c4c9dc3b88544aa6424a454c84acc05114ab3ce71b1024a8775c9170ef3d4e74364862c8484c34848b12a642f50bd9c92e3d4b15492d12a77abc90bd5323bc9b0efb2a5a4152129d3c306f5ae8bdb68bd3becb4325a0b144ce57a7ad6d0b018d8f521421612730b184c341c59254c718090958af40cf6780a12256733c8959cd2a4050958aa60e2a4ef1df0121a80ac5216a81330962a54448974cbbc22602113018588942444c04a494d52612f558af46a92a24309628b1808b116290b15eaa92e62323))
(k 8 13 0xb93d9014454343afc4559290a2280adc64972465421aa5caa62280a42cf05729cf629e2e1927b7f8ad444d5858c91ea38923194842bc858d9ab0110b11679cc56a226a880cbd11202d55f856ca988a02855b8d51922a62280a159e631aa14f1910a3dc065e4646ac05217f919236a6c85015bc4c3d8a1445aa5790117b1941c2863280b543550b116789520ea90ff19f014457a5499c5e92f2c61aaf0cf809528b14a8abbd6e830ef0bd2662e17e571ed6f112421ce22b1162264b79090d0734ac84f6c9a682c666b722e4cd6f118a899a1cb783845add1112a4b84caa646c51213bc4ca551212145a2ead8a8ff1df1b91b24398a548dfe454909cc50c24464f58ab2452c056e48509212f50f65284c9dcef91c04909624854b198d8730a92c6a68f162909df1b88af6169b)))))
(br 141
(br 75
(k 9 15 0x26ca942c285624aa27312722a50b9ec042e89ec04d6588a6cbe27192026190130c809eaf39388930e322e4f529c6b2546a9868ea0e7f0754389f35c65662f53d27b1909f5195661c1c4ddeaf32825e8f330d424f462d56231354cfc22e323ccb3578af2272f65858a253111348963195e89f3149916651bfc598995e8f31e68728d531913e2a58707116519663ccbd33d8665c4d4335129153418f8b34f94123eb1618ab2ee5de22c3132619972f15654d96cf89854b1459c6425586a1232bd7f826d7a545eb2f1725ebfc2f4b9359629382ea8458bd5533f2224d5192a430d528750b3de72b20225680a3267b0d422657a2a4c5186174a31464ca84c7198f93d27e4dea2f50634fea3010cf4594729c20542cf31c65e61dc80acc8b858f330ccf1129893f4dd4256cd450956146a16795aa90af47d56c5079a853e3cd5e5959f1989c8430d23438512a52a30c8707154a7d462ac8fb0d622bc6192742932bd24297a831f1273165ecb8988b2bc2889f489522a6024a962bd043a2e322c6a2f579c340d69959946296a0c05960d7531325ca8d3e21ca37f8bd15543b2c4f92a2650eb38585067a519637d17a65a222226b899467510e908cb59c2c5ebfd561ad132661aea6cb101448cb8c9314d443c6542a3678af1124a96280af497a9af50b912aa0a267b111011757a889d48095e7a8cf88a2c1629b5e91921c4d632a367a85e6ef)
(br 84
(k 9 14 0x2c5e647af48b9de79c550713e3f99225e589cc8f5ec8c95a3e67a7e10e6d1574455acf4f89f93f50b3c405fe9b33844cfc2dd2a2b627151119bb3d233fb0c4c8e22e442a24ea0b91c4da9f17aff1724acfc88b3ea25b889a3c8c9eb2311f5c9eb1512a8f97a11f177ac1c5ca26cf33aac4fd57678a14a8ad1fe67a227ad44a14387a9bcef21655c7c5088ca64d6246a143b3cce26e8894b7ad443895a2b4718fa227506943a84feb32828ca6e30d2a46537978ab0b928656f31724ab0e96284bd8980f2a779af49fadc26e89cbcde2ae5ed2dfec31de2f5fe3bd014445ea231347aad1217a7aaae0e30c44e5e6f097bd59255bbcff598b997b1918a8097a30c8c85d95bcd434b0a6aaea1112bd445e73767a2c3bc7f4fde65b99e21a30d1259d0477a2a3fe7e5989aa859f192d8f50ff3bd1247e0f411de2de3e7ac655627cef33c7f90167a2c33e4286adc7f93e679861dd56224955bc7c979def508fcfd86102349fc40a2c9f9079aa1d9ea1a590143486a0275444f51192530167a8646a3)
(br 138
(k 8 13 0x226b730c61c64f522652e0e7aa8629c57ae5138cacc12b0719ea132cbd988a332caf27cbd0cf598b92bd3ea11132455e658cf508a15ea2e333529651c5ea7cab937a8cbc5eb3e262e433d435507fa5bd46793e5ec65e72b2aa0a1519974b8392f9882dccba5af498857d2d2f28ea2c90cb4a97ab17ac5c5588bacc2c5358ba8e9614e5892abd15158bd45c92a48962af7991f2f46788b97b2c3cd2258abe270d1124453659831adcab658cb25ead67855abd1132d722dc478874d8cb59af421d660db4b51b3d4226c1bc874bd17998c621c6351b2d62ef)
(br 66
(k 9 16 0x88a7c7f9de6791ecb0954793ec30c54d53e32e2e5e8cf52ddeab04393e5399f7541d224c50144532b3089314950771ac3c9cd12ef559173bd96254778c66b59abc8690d629dea30bd80a1a32c5593e45d4628cab30d2ac90cb868cb30d2a28cc33cc4faad8ab13685195661a542acf362a7c4d92abd3d848e2ea31fe28e2ecb21a44d3e22e95b244ad92c54aaac86a3291b0e0e20a89aacc321a29d7acb13ea3678cf0d6af15e67a64569464dd2a2b59e0e27f33caf35b2567510e210e9f6289b0b2b313ec54c89b0b2b31c4c51de28d66ad648b3156ef17a5999c5e835aadde0d6bd33d66af16652ddea3449d46594b898589b47b4f83dcf4f545d0d1563fd8651cc45185b618af55cfc51c1d2a19297a27012541cc63658af55a257a324b114b4d956399468915651b3ddeb70955e937678bd5590b3bc599bcab4148599e33dde1fe9532c67bbca3c4e421fe7799f573d4cb98885af47fb2c77b3e034b065bbcaf449663159f374c8c51ea9512a7b0d6b318acf64a2c4ca2e4fd2379917296ef5182b8c6ff48d0b22e77ac4b76583b9ea95a5436a7c43acd8627c3898a8b2969b94b18ca5cc66ab30b30b6a3a5bbd9ea1)
(br 147
(k 8 12 0x4055ebd26a594cf95a7c5e8f64f43dd54b70f536a7e7e1432b202bd3bd9e8b0ef399173bc77a562241d0d13f17116ef7a8489628f24683a54478735ba257a4051317ab1162c50ea67899244d6b91135ea2e23dde891519191348e0e44a555eab1135b88f55857aad0b45d122ae0e9188b3bc5ec4d9ecb050caccf4f8cb86858a3c23d568924683a5442c5733d16a15eb0c838a6a7af58b91911f83d2c4fc8e1a27c5c962ab14155a2432d3250b3ddea3)
(br 57
(k 9 14 0x13d4bd2120e21677a0e8759d0433d964852f59c642ce33051126788f1de8ba24cf659863bde6255665b1e6284bd6185ed4c8b45d9628485a645693295415666f26a7792a4fd3545c98a320f289a0bbe7a2f5623bc33cf3199089fc660aab1662ce2e3d43d87f1628f4488967af5e61565ba24b333c4499e265668716617a89798479131167cf432d9f2177cdc2f4efa0a32828cf2cc519673f16629c8f659bc921decb0b244af56e45cef112838ef67b2c2dccf77a8c8b92f25e77a1c6f8599eb3b99174fcef2bcf50b31de89ac901435634110d3bc6597b019e87158c642f6327ac155616ebd1ea5ecac7ac345e997170874490b5999e0cf48d654d9ea5eef9b84fe5e82acc88c5c8c9532c602bd91ce45b9563cc519ea33d9717408a132c2250765bfccf11a508cb80a1a90abd1647c7fb2caf1862ad5e1fe8bc1d9751061bfd962ad5e8b19661a852a12b5cbcc80972404da67abc36a0e67c7d3e45d23196ab26acf1ea9aa430b599012ccb711267b2c2dd424a90b1fcb74499ef35e8a30a179cfc17aab9f8a9a9aa0aacbd3ca2455acc5597a1121e5235365b3ddf4b)
(k 8 13 0x23e5ea7c9b2ac89b2c9f8ee5e93ec31aa569325e8ad7a861a44996582b4ae4d60e4ca1d42b319677865986a11423bd129b2657a2244397a9919e2e4cf43a85666724626a869deab8987b798569fc6f1ec9ac1433d1227d022b5226b59abc21c9795f0b156ef1decf5985097a7acfc579deb31424057acf798bd3d4cb6193f27c3ce6aaf3be268b16677a1a3be227a82650eb365880d2d05112b15e8449328289943acc4486522562bd3380f691599ac7ac148ca02628bd1e6ef44ac55e3d4bd33c599e66b0b3296cf65877a050d7a8812457a87172628bd8c92b4fdeb0545880accbd0f54f9234d8bd6190d2f596196b917a65a456751186b7117658994144ca2e9aa1c955987a8998092b511e6b75e99c45e4643517799050fe9559abc9ba2e1e697c35ea658f30f6b357880a649b9074aa448889548a02895ea2c5739)))))))
(br 121
(br 87
(k 9 15 0x22c7b42e5e3560e49e263548125e02b925e25eb96a90144c1d43dc2c8da5ae489ca45c85fd2e02d59a86a9fc8985c8eb4b3d92f44d168d9facc8085bcfec22c422627352033f55af45ba5e26c6ac2c4dc8e0222cb348c33cf222dab2f8c84666a2ae7b4b1573f8984a88b44aac0b733d174b9eca44655ad593c84b5ab6315561ea8cc8c7aa328913a6a916354b165957070b1aa8a12c5eb15999231ea55a2a919b42059651c8155a264e17a4f88d40a0ccb147418b7448b74a902ab0ad205128aa0e8b17215c5b095409bd1a2b529354feb3a5c5c42c9b0b199a4ecb4e8a5c2c8accc27d1665c9d7245490d2c09e8344c5c8a92e14c5b44c4c448893a915296892bc9d56ef141979294fc4698b2f89859936d508525d37014fe461028325c348da3bd122c52e9b24258aac22a6d33cf24a8811de6d58b2e663bc97a641ec972cc894698a77c04979513f8c9469de811124b89f15d661e4f6910831fcca25c89398b72accb368c53dac6970d)
(br 147
(k 8 15 0xb733c1ea9d3553e7b13e809de95b0c2567acdd7a77b2c779375e8bd3bccf658cb1eccf5389baf56e1ad2b42c2f4d6cf19e6a97285850ae6567b4f8952f53f18a4a9723d50129cf69f22a29d12ef559cc5493d464f55e8c619f4b17aab9f80a15ea0e6e3d8bd35d2c5cc2c588ea35aad3e1726ac553f1aa5ca7c549726ab3e5619ecb0ea53aadde970808a97aca427e3280b569623c629727aa7c1eb7d35bbd56a307ad257a27e422746b29dde1ab172332126ebd13761bbc142bda49199089f77a5c5ea427ba68449135cc446193ea1061956ef44937356574917a50cf44dcd5429424dd7b0116e2d7374fbd67e4ac44572ef0ef44d726ad251925255bd62a5255510a50997351ab2b09555af60e4a427b055089765ae48ca02d50bd808a6d2cf21ea5ca7c4fa860a405194f4f590cdd9e8b)
(br 81
(k 8 14 0x2264d935203213bd0dadcbc0a1215664fc066a1524dc0519908a90c5a084dc066a8586c8c23c7f33ee641a26b58f52228f2e5291177ac348692d2866a629eeb615313404899df110efa49133be7a80a1a8555cfc2062e3d61a4e51525d3e22329354b94050d3d55225dde10d3550a41d52435193d62a83458d5119979ff2108f3fcd554c5c2fe92192712c5eb0d3bd3621a8ca151122ef555ccc7f8448cb016a9230bf278ff1741c91cfc628ea45cbc13f236297f57868ef254898ff77b14448ff389631913e59885458ff77c065a484ef0bf918bf3bc8b97c344048120329468c997963177a8a922c4a59eb345c5c85b7fbbd434b)
(k 9 15 0x27cb722b0b216454cf95b0c41a7a2857e27e469b0cf958cf77b2c22ebd869de1df590f5434fe4f9fe142c3196b977d2c354b93be32296f555ccb86cbe2a1968315742aac2e53f4b8381e6be21428642a99b8892e4438f2a1a5cac434ef3c94b90a0c909323bd42cb678532cd7308aa7ebe2a4ff1321a7aa0e27c7f89a0c404f52b6b2223374b67a82dacaf8ff5b93e15c4a92254adc679729f2d84f92b112824453250aa2851664859ea99bcac5c9ea5e9de2f4fe4b454bd4a119c5497a7a9fd863141b6568386d7aa54ad0695057a895b8bd284b94f8f5112629722a5432b67d2c62a0244e224f4ad4350122488b150a255015eaae7e8b19e5252d2f43fa1620d9e5ca853e1bc8711985a0e9f0d585850a930b9bafca4a1a94cbd660b989a7c2e6320d5b4c6642354b9a485cc64a92361b2f2428694eff050c644de332104d8c9eb4997b3d161fd2f07f50afca8cf44492a4350a57dea8d2e42853e4657a1728b54b3e561070b484868cf8c865c3446542b926cbc17250a2d9f2b0a19a8ab958ab96c4dde11ebd13665c343550d4d98c97867c65019a838a032f196872029586832e1b2f27aff196cf90a2c4645cc066a354639088b2acbd3d61a9f22a2e85ea3d624a8bd21c889425cb0d7e12aa12e5fe0e214b38a850e8b32d9f2b0a12c490ad2a6b253624250a2d9e13240cbc4bd7a485926f21697a1c97b3d96ef9984acacab22c1ad663d61a1427a9135ed2c58966508f5436b22857f2b3fd4480a5a2264a97f0d4057a19e38a970150cd4899ea2e4d62e44a942c39585cd2c38a264a9732b0b995b3d1644444af556a925e4382e4a195a2d9e214bd55bbe7e97))))
(br 133
(k 8 16 0x2e459ab44bcff15b1f5488753d2f2fc8092f90c7d66d51aa4acbd3bd860a154d2b9baf4988872c62aef658b2a154d4e4d544426285444bd5b9211de979aa96aae752f5862deabc4cff55a24509ea45cef524bd5b9aa4ae2315458ad1376188f55c4454b5453d2f5e89921ddecb4bccc4f91e5b8b144c89af521889aa2aca4af41d4ab45ab4b7355862262dea655a568ba545ba5e27b374785730c39906b73f87acbd2ebd65c9c3255a5b9112dce64e87aa02bd3bd1e6a89e9ea4f4c59094344ddf113555644c5b9028ac5c4556e45666ef659372928bae45cc4464ab4292a9a426f4cb2c908995685fa66025cb5566af)
(br 137
(br 81
(k 9 15 0x869aaa94546aa9c0c71733d1e869aa30c1df615ca1b2f8a87b41d114b88b90e67a3d0d13eb9355535b1073551124296d6c889ac3bcc53a96f1f222cf42858abe2a19f2d47cb9c4552ab11525d3e6190d112d50bf61a0ea90b94f96e2fca161c551630ccf45497658589950722e8933c90a1a9745445e5a8f94188aa557330896aa1a11319314b7434ef558ab21acb4b8ef1aa5fc362a48c9f11597877a1b1541ebe4a50d5fa2c5c98a4fd1f3bd12ab54d5c25d3e13f236199e2e4d54846a8af91c34f645cc32dc4fd7c832d630cd5adafd1621ac321acf6583a912851aaaf08f2bcef44c444f88957ccc2a51e4355e35456c453e779acaf8a90eeef27cea5bc7c568a96aa0e88b3d572707b5ca52558a1152ab07b8fc356e47c8faac8fb0c59b3d9615e658f6cf19e8ba742bd3eb910a45d5e27ca967aae0e09ab3e2e810ca5687f5ca7c3a8b92653e8b99eb324245d0280a2cb70b78f99e2057256aa5ab4b)
(k 9 14 0x4450710a54b548384ca2e5e971162351921a6ad5c6ac54f60f667c1c8b8f62e53e67b5696af095c9e225b84f8752dd534b6a85e89684b9bcce57114b8206ae8510293a66a10ee42adc1533faf81c4675caa69a4b6522a57b071414fd5205127e839c572a996886912a942b546aa6e4b8b935552152bf12962a5c2255337999372e5292f45cc164f1145b0c226664fcef1332720ea9274839aa893b8712b4c51aa8929d0a27e89113075e844aa423d13330caaa95a2e4a96285ea3cef4488953c9e224fc5cd244f98a85152bd1de236be254b92a58a29d162425f656568892b6925b22e4e51c5cd7ccf0ad90b1667114b91533c82a2a5069a891726289faa6b75e862a162f0712a5c84a912b162c4433e028690d5cb555eab16e6188aadc8ab0d16434ab33c9595f4bd16c32be8f99f4b4b92333c4d59eb316e678b797c342de971757817aa7979ec47ebe45d5eab11e47d2e12f5f3fb0c868bd434fe57c7f29d16b70c63f92e0b63d8d6975eb3e4ecb))
(k 9 16 0x809eb4b8ba4286952a324e27d175791713e2a4ee578a8aa61a8bdd54628caf1467a89557d545190d579e69707067d5d46192a312a1ab013581c61a6a9acab4b8c9434b933d474b838d515610e5f9c4b914b55a552f0795acc33e6a8689f2f50d11e4f99eab9393d2ac54afc388bf5c885252559c52a12a5f9635f0e2a925286b16b68fa5c2ad624a90d2f57e172bf67c9e562ad2b1272a61a5f85497f0d4d89f21a549dd56a308f5e8771ea8f9c61a4fc9f558952c4bf95a5c25ece2f488aae7a6788697a96a32979785ca1a872227a93596ca41c552cf2f57e8b99833dab4b0952a536a305ccb4bd12d4a9626aa5e7f2b0a32f53e14675285011ab2110151c34bd4d89aa4286a86a3559352f50d1ab214588fb548fa5b0795ccdfe19d434bc36adc33e6e55c44458ab33d1e20a8b2accf56c9c3d51622d126783feaea6a256e13626dff5f09b7f91f1d48723e93d3512434b90a14dbfe2a67d2d473377b0c19ec3939172acb733e960cf435475716613e1a5599e156b32f497a3f0d4b90d2cd5f4b12e578fe6797b2791812e7722e5e102a367848962b733c4592f4bb0ede25c8b6ac344d96e10e465872f4b8cf2dcfebd16e6784646740b3d4619258956c509d4aadd5f1799890a1b2301c5031f29ccf8b8770eab39fe1b4b7f82b4b31865ba263f4b16e8babc1b4a9a25860e65755c9c2ac55b0c61b3e4f2b0894562e4c48ba5f155b88f94693a6226f27a6a24a5a5f156187f23a9792f285868b12d97a5c8691523c40d4d42a367ccddecb))))))
(br 121
(br 100
(k 9 15 0x22c4593cbf2328097e2462613a36afc52d23135c84f517138daf45c8a344daa1731944e36b311b1aa837a89a9aa8da3462af4b0a3622cba5691b62aa62648d1b1235faf489ac294a36a980cfc3d501205aa50e2a20440b546aaaccb838b9315074641168d42cd54194e65bd435455d3c589ce7e91c04da2fca59018da8d671710a3555a44cab2e689c6c2a4ad59b56324a49d1467517e8da146593645966d580c8458516558b0aae262ae3613b4b44c56d56a5c6c2ac9eae5618982458a5095a7a95e373f3d95f4b85cc4c89c6d66ef0c557e5e0f72918b2f1526288b9aa433f8993512497a6a1dcb3a09d53f91877a43131aa040a8d16d59ac5c658f60f68d314924d4468ad54d04eb2326a2ccea465154588322d521ec6d62cbe960ea5b9de6d25c205064859e20d013bd2e9b06d4556eab1014b99e8aa2c08125d3662cbcba314ef3c8811b562cb998629de7b12251acc808ef146b3a0a42752dcaba965ca020f34b7792f89a2e370d)
(k 9 15 0x12145cef2428baad1b0f510a8aaae66266ab1ee968dc34465de3d49545cef558ab86b2c8c84852e9926643556b16585593690a5490c344051a8c93685acc254ab26e2e26e1ab15fb5442c7aac53a244b10f34b868a91ea86a424a9629b27a80cb42274b46e422268123721236912e877c6cf2454f558c652e0ca42dea9d27a4fd4f7a8a78cc6e0a2a426e029d0fe549334dc357e3d48512142a54bf08ac65053e8ef16e505de85c4d05448779e5ea2dcef27c570f289c2d2a912261f642214bf8089f22690d061a2fc797aaa47a9de22665434f5a8ac556bd04b4dad546c12a4492556bd156ef17e8c93f4cd4111a42d46470d5891917a77c15222271b2361955717089aae5a2ae7eef508a12fc44e4641e662c4f542cdaab54b147788abbe4e4a52789a0e44d0d12789aa48da4eefa69353be162a51725e51cd48b89528e6b07106598f66584fb14a955c4c0ba6aaad52628d5404558f69122ab146c364621a8d06d4cd56a942d7e46c2ce8e9cc8c2d9625362e5342b4b71577c9c14d36b562e0eb4b0eb1b86cbc4045fa84da132278bb13488ab2854648d0b1424599685cbeae2274709f50cbe373526a778ef26a77c56164545fcd53b338c91533d23115abc2d1b10b48af48da5eb30c24893f48c9aa457a59c4c9494b8589f32c7b2969729aab16b498ab1ee8e5b93bbe0ab9))
(br 133
(k 9 14 0x82a2e23df2c522a1329f9188bab5f2c910f2fe2225d5a3256e48c39a5e362c497b2491c14bf47af4466423d5f28bb540dab93147797a3bd8a4c9e4e622623d2a26691a3deabd1137c9deb922625a91c4e427787b23df2c58882251e2e4953c891266aba2626bd22e2e5df150f29094b41a662e4c526e8989be56e44c8c88b80a272145c7aa26f96aaac25d7a649175c81231582ae445e2a7cb248bafd5a1deab1de3dae48b93377c544a9ea629723d5391eabd649411e430a552144d56f95b862972f921e079a9c3dea2ad374b626bd08aae4c55592d3148fa5ab987bbe22156f91014664217f137ca2daa931014ba2a41646173334181ed4255c9e2644c448c54b862c051391a7e422845c98aab193158b882ae4c920c8a92f3377896c7c156b17ac8c2e54264957130ad3bd4227aaac5d92314b144d57337cb2c5691146c43e5e88afd3245d2110f227579bab44dd32cb22e0da992467a216424849128465bd4ad82c6d9207564a264aa0a9920a415321227564b2d7210f4a91989ae455e264650190b24484404f70f4cafdaab3)
(br 137
(br 101
(k 8 15 0x1f259c8d17075254c648cfe4b87f82a7c09a9f2754898c4d53e7c9fd424bb3c4344d5229f20e953e4c6ab20a8aa1a29695285f2b71f22551523646cc6854fa2e4548545e0a10793a2a20f274a90d2548ca0ea13e50a6355ac44653223c915c8f941d2ad524226a8521a4fa2e10a9f67c9cc61b4cf4848ac3448a2a42be56ec912341d2a54d2f0a156c8c55a2f071122249ba154246cb935522cf4f82151144aac21556214892b66ea10ad4b85091f3d42b25f2c5)
(k 9 16 0x4656e0f6995fb542fd32588f622ebf498a5a363da2b054f90f29a832856eb90b7355168d867c6cd5a587b33c498575ba2c9f0931ed164fa4422652869728d923416226a9b64e1aab727ccf308d546c8dc850ac524e8a8d5a58854563609fa39ed2333e4206b4fd2c8b8b8b71168dc9c9391a5b98a7b33c5f95b15868b7434d516eb92b48395a429aac57cb2446d0a568ef0978dc653252c8cc551128c464ef5092e22c97c6d1a995c84351a54a64949730710d9a90d8a90a43552ad21a28c82a648aab4854f89121a8aa6a8d2a42866a8567c6d9212322d7e99030a06324651ab910a8c91715a28f7145e326110b0146b2467849ab592a96aacc315123be2a1ecf909d508f93e92b654348912a5488a9f495489212329ea4499c0512bd017682894a854d047b3a8a12462ab9a685b9524290d3bcf64f4ef4652e7d0ef27ca99f9358aa84a39418685bd05de51e6a21b478aae4a68a94668e2250d46428289549158cd1d0a20aa0a241f487a250a5052b4d0918cc556ebd121508da4b912243531128cd1d0ac513e27d424357262b3e360a94a897184a99aa2ab910a143355489f8b9f2c913343e6a15348962858c8459f287a15521f33322ea9a456ebd26a8b9f24d4b117a54d04ba4d47c93ec942b160e1dea1254828b74aaf45b9559384bcb44492f057785ba5552b920e4b84f9ed49242a10f99ba4289309411179ba427cac42fe42a1428a0a5b332372154b16222c4a906d33d3f0116e2fd32588cf54c342c57e9506d08d2dcda67a0e918b85ba6a6d33e1a122b71228d7c907266879451120e9154ae44349aa226d185722556248ccf2830754b15aaab))
(k 9 15 0x6aa6c86a5243592264a9202c933daa5cd2c6786a9fc86a025ca0a3557e8d3d886a02c9146cf4dc3c152b93145e98af588854ae45c8b9a797f0d1524abd43152b016a8c511a1e58a54ae47aa1a80901152f52557a628d50f2c55cac4869f28bafc5ea1a7c93e26a811ae2e20254b24c5aa90d3e43561a9f2929ca5b173cd2e0eab0a16497a242a92c58a0a0aa5922a58a794848b8855e92345d8ab18082c4c641d6ebd1624b9129190f83b152a19e2a6b67314c298a0b167a48d2a17a4a8dac52329198d63075c9171ea4a92208b3d25572628a086b48cf5921223689cd6e1e6358d4dde156c509510d308dac545556b91018b8ad2e53ec9044a558a2556e17262aac97ade1a1925c90d48d5b629b45b98a898b862a2c629930d67c3c5b8b75085052a8929a6d4555615b50512ab62bbd464bcd527c3bd3e82af4cf12f0a731c5c80a0acf8791777b25671b1530952158aa3558a345c0c681246a70d3e467a5e51acd9222f190c5354b1868c57ca2eab067a0c67d2cab208ea1bc830de818b8b116248a7c3f8979d53681868cf18b177cb26661473525425d724c9229792ad51f29a84d566cf0ad42a7d4633c4fccd2797b243e49f55a2e49c9ca6b1b31ac4509566493952e2e2c43559291869331574b7cb164612f2746c18a894563e324978daac3e51599a36b720a27cb71f2c5115a1a66b15090552cc5031c5686b155885244b364c5ddecb)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [107] [105] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
