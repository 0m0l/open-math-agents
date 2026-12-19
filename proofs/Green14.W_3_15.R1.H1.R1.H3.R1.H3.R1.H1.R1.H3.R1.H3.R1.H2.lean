import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2`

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

def rootR111 : Nat := 0x2000000000000000000000000408000100000000000000000000000
def rootB111 : Nat := 0x4107100000000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([92, 118] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 ≤ x.val ∧ x.val < 111) ∨ x.val ∈ ([104, 116, 122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 140
(br 114
(br 101
(br 97
(k 7 13 0x9bc4c44d36f72267bd5c89a46fd0f91f27e9eeb34a88910e7bbe536b50de4392b1f24f5591f44c77aacf60f96ba3e871ce7ba6c3bd0eab1f285a7d1228f1b44d1f3dd669121626a97c24f717efd9887bcdc7ba0c99afe2a23c7ea1c869fa47bbc9f1fa8b91913106f759a7499a3e3dd1589851d57153e61650c8b1faef91a8c17af938c46e6a97a57752e8b5388952d4a39c92344dfa97)
(br 85
(br 123
(k 5 6 0x12b13195a0c8ba8c4c4f99587ccc62f33039d1e56b3)
(br 133
(k 6 10 0x8338c5a95b33276a190799a5451d5725c914f923779432af338bcf41cf434f93951dde42496d662ea32864c94322a99906d748843994791b542cd)
(k 7 10 0x1c695893927a5bf646ef2122ce0225d230b380d1d3e738cd7cc6c519c648c91b8c868eb334f8988a350c8c50b8dde4ec48b35670711235d31839c6424fd919311fa89a19318e8212a344d0c27b3183ccdce27635e96a1bf4262a32467a22495246b266ccdf317)))
(br 79
(br 161
(k 6 10 0x859173f6624e44e871418a39cc2449d5752ee2fd919b45c4fd91a16146e72127ea0e2e8911373acc8d8d7858e720c6bbf62ef9)
(br 174
(k 6 9 0x50a6248be667172027c9c659c6c77a2e5bc6745e127c93d2966745dfb2325e918978ba0227a9bc8dfb13)
(k 7 11 0x14223d06f98b8791bc3c8df1720ce783ccc51e3614298cce2ee31339a90197839e66a5c1c978bc4c7186b0e23c95ee226648947713a90d27b854c8fd18e999fb855e8245ce509d4bd266a597afd3395726aaa92250d2c7e93949440bf4864bd462f232360db2f28ce38592f12e9ad3ca89fb3752e2631cfd28e3bd073f697851226394b849fa672127ec5e463f)))
(br 76
(br 115
(k 6 11 0x2469d1229b12343aec919f2c713d336461233b89a5c839073e4891b47c9334ee0e6f25e2e50d0d3b91f12f0b21286c8d8ea309ecee0e4ee127b89ea52f715d97c2626b3)
(br 133
(k 7 11 0x38c7328e7b050c54f94396c898af7185790f552ec8f3989dbe5466f122519075d91e830a377957266ababca33b8a363c8c3365620ca3256e3b581dc6d9e9ac71a1ccd18e3ba8eaa1b4f7478abcae2697)
(k 7 11 0x89c1c83be48091b3dd134b91f434f78a91f7c812f5184c4cf72f14b4f5de474b7a869c897a8cbc4bd57899ee1218d1305d8c645cd4d28719a899ee0e2a3077cc8c44d2e9191329689c760e29699a8631c7496cedf317)))
(br 94
(k 7 12 0x70a24914bab4478369bc7b10b9e9ee899d43aacd223e483c8c7b21c3e62efd4589192345e26fd4ba8422691c24b2a83070989a542fd4388399a89c8d2f3d87bbf5071eeb37391327263a5e169d20e44d3b13523f41839f32343821e7a9cc1cfd4bc4ce629d90ef98b88f93991c249da46fd07548be484a7289a7621c7799c1dce25c4bb9c3be6a968978ba1e16a3)
(br 100
(br 67
(k 6 9 0x12312f146e798a2af70f644e5e8b9ce55ca391c24738a311e8fa74a191bf43d8efa08771427ebbe4652d338b91f13151aec51ccdcf07266286462671798a76f9)
(k 7 9 0x51c1c4dbe41027751870c8d1e44ce14bc2c7ba1244ca38394314733266a1cedf22ecaf26c3e62ea31c68987751a5e166f11e245364e87ba26814b8288c63a9dc4a9434ecaa9b5024cd092a3130ef3b3ac5d46e71424b89797891a17710e74d92f3b216e14a8384da3aa857e296abc24fd41e267b))
(k 5 8 0x973bd172969ea8256c8c8b92f011574cc9ea729aa82a391c1c91851ce533418a35092f0b)))))))
(br 115
(br 97
(k 6 9 0x131404f743c28e3ef91f24bd297ea1f2b12a4b91e424f93dd371b21217ebd7ec8c28d123de4656cf74b897c250f3dd6713)
(br 89
(k 5 8 0x354c743c6aa1e950914cbdc4bc957e9ee28d8e6ac8c4b9225e84da453243dab13)
(br 93
(k 6 9 0xde6d31c85a9cbf12b7bcc45fbe41fa9d284d55fc8c3151b48d3343933424a1a6d2a4cd7e2470d12b310f63ba854707)
(k 7 11 0x25c48c1c5792e354da3252287c4c7b89f4bd3548e1209ed6e132f4ccf62670743c35a2e3b9354c54f099d896a12c9355362f49b27ea70c79ca5a918a720c6b9fc7c50e5a4b93591c4c3b89f2a2818b89b4c8831dc8f5e841cfc4d91f17226a79dcea4fc77544912859b0785a8c25c2a6670728e164c4398c648d0c4893550c2d9aab))))
(br 94
(br 97
(k 7 10 0x5f8813ca2c5faac1c6f90e13ca25169f106449091fb2317e42d0f6bbe516a910e2250620c895693e59885b5c85cf477912873dd569123e2adde246f18988b5fa8c1164e50ee32cc8f7880bf2f6bc2c878d748dfb134184190efd0fd41891bf51f2b1ee8b5fa748989a9f52d858f710e51c2ec23dd0b9c889a042ba45fa97)
(br 85
(k 7 10 0x384da8f22c449029708f3f4da42d02a324679a0e276a371a443e6623dd0742d4224b0748b3427b473dc59c1e36335073e44f9f2f7918f91224590e2459b077184cc8383a46791421e5c252d35425233d26691bdc4956148b3616d7)
(br 89
(k 6 8 0x3844fbc44c912970b74b8518d6f341a443f50f97853a852327e2646deed72462452e2467b27d42cd)
(br 113
(k 7 11 0x22e2af30bfa3a764fc5193e5f94331978bf91bf448d163d835e8e7b1ae66a268b4fc1c31e5e29cd713ac74393b518a313a45947175fbe4578c7539461e5ae14e4fb248310e0f636cd54e4fa859a54453cfe270b)
(br 121
(k 6 11 0x4c6267b22c2ea5cb708b1ee26af1358a91791a62a313b4b946c7089a0d5e1faa7226285faa398889abc89a8e46c511e1ad2e3f435d2c7ecad0623c7ea5cf6bf)
(k 7 12 0x45c359ee1ee87b2c8c438df2f08b3692e22c979786b3de469f0fd27a4eea24f44cd46b709978abc1e467b2869da1227423e72817083bd2c83a0d230e248a7c4b4ee539ec1ad3297898419c48392e41a3e91091c4c89bbcf625aef43a859a2770763850d2c832272328f070478ef5b8f94f4ee0e89a5d8b0b))))))
(br 80
(br 106
(br 121
(k 6 10 0x3f44bdfaa31274ec93cf5514c5fb231de4f889a1c79458ef28e9da2d47151464bdfa146fd9da5c51a1e0953dced2f7e85729e26b3)
(k 7 11 0x45c918f6a30a9998f9267070a398bf646ab10f2d63641c23e952b8d6fd9181bdfb2316a9f89acc9d93b4b90f5993b46c998a39ea5b177c89521ecd1e5172272307326d0f3b15243d161df593caae0e23f3d4bc4c92755c8c25d6e5590725d0f3b7eb8c334f622c73439154fd5e25d6e4ccb54d84ccabcfd2aaf0eaa919a8b2e241eb2795593f48c8ad3c9f84bcfdc73b2468ac4d470b))
(br 100
(br 81
(k 7 10 0x11741d572322e919099782fe132f2ae9fc8cf71323e8b9177c91783b8c99a7697897c25339884be133148cee247134592f8bbcc29c9120cda29d022dcb0ab296cfc9e0da994943e4d640d0c36cb4ee29ce344d1625b6115140c1cf912a36a5e2f0b)
(k 7 11 0x33485c4c99895266f73361622c57ccc4c9b49117e36bf646ab17e0daa7459223bc899eeaf2fe462452b036a9e268b8a8910d65f9b50f13a36bf52ef305b9b5332164fcda83926c244c36916bf14ecd3888b25d32e312338c85c4e7e1bcf39386f3ce2a48c4551641cfa217133ccf6490f78588ac2e2641dc691915799b6ae1ed0b3e44a97f079989dbe45fc8dfabb))
(br 102
(k 6 8 0x1171235189f13f077182d9467d1464d9b6169914151d3b8d90f1474fc1dc63dd07919071c73f0f32526616ab)
(br 107
(k 7 11 0x14b16642d23216f75d89d909919ed46992268d889a2c4cc6c3cc2dc69f039cac3dc6d0b71966b713e22d0e5f9462cc99c2c266a3237b8bf216f728c8392385885a4651aa5022ce3725264ea38d0b48cbf2669192d1333d85bdc718ef91a8cdaab)
(k 6 10 0xa307b1d43b9234599546246839ed76991e61fb1371839a55130e7231fa44d0b9f91783889a3e466d20e7192f48e267b5da7c23f3f518fd799412644ca7f0b3f5c6b7)))))
(br 87
(br 133
(k 7 11 0x29c45c9789a0e41c9771a7c38d2eb70997188bbe523266f755b5c4fd0e4b8a1c1c1f6ae9fb8c45932d755b347188f20e665a8f91c69712e21c21d33553692b3f8093f3cc51c5c971c60f73f51ad502d503da66263ce820f3a7bdc99899c1d3fb08f326ea31304f8ef4323e0e5855554626a34092f12347bdca188123e0ea3708833cd1322627e0e13277a19354ecab14e3ba667e47d078ba8d22c9)
(br 121
(k 6 9 0x91841bdd669f25e204774b8bf1fb1f44cf62ecab12f89a2c7e97e899de7b9181ec9f672268b8ab244cc38cb3abc245fc54c24bc5f90da0c8c5197e89c5502d5)
(k 7 12 0x45c5593b45d7f0713e6a86bbc483b246aafd7608f7bafc3dcc64f84cd2b416a99b071fa6abbc7c9de2ee0e7bb5d57230b548cf6668a8c5c5dc8c2047b2ee132f648a34bd1748c45e0e598f7016a87b2ccbb1365dc5c358f63c5165dc8d3f130cd4c87ca76d54389744c354cd45977234f91f5b8668cd6bc1d56e3)))
(br 143
(br 97
(k 7 12 0x634490221cb34a8f928e94cc536b50894193659a443e4514186143966282aabe4b38087b2cc5b8569450e83488b33e536a916e1e5364789aa72e14c50e4c495a3c9b5fa7435c773a90e52e464555b799233e616a3062c6c26cac638b59fc2d0e404f7256fd949e64050f18e9fc2dc297)
(br 89
(k 5 7 0x5a8b528c4a9467b91891355e6991223cd062367991d356767d0e13cd3b3e9a52eb7)
(k 7 11 0x3345ba0c96a720d6979f9f212e772c2cd12ec74c87ca7f016a87127e8ba443a84b26e2e9da0592a316e25c4ba9c31a2ea364840a62a36a89d276a321e25e2ad55fbcc669322746aa5d7e21d363cc379e66a85b1bc974c87cd550f3b081969f22056135427681aa975b0a667f0b5193b4f4bf276a3276fd09e9cd2f0b2771514617e9d245fb310d531d06274916492e13b2b5fbe56ee3)))
(br 150
(br 45
(k 7 11 0x95bf41f2c3276b380c6c4ad335591b61bdc405664cd86112ab71c3c28cb39785dacd3e1eea312f519ec549013dd464da242556ab32022969fd85ee4bdfa9761c4c8a87bb851e958a3112c37789fc74518874d95651cb8d5cb4ae29cac33f4bcedc628c43a6d1513e3856151cfc708774c93f61a5e26112ab18655a5daf0b)
(br 59
(k 7 12 0x9b226a31760f7135191359cbc107abb24d5518a37183e546c9146d55dc5c46d6644d1b718b35d89b2ec5db8e2e9f0a928dc6b71fa8d9ee16694bdcafa5efd89b0c2d5864c8bb30d3e31cf94d94b07b379073f3e464c1d4618a4f8f6a330d2f0b)
(k 7 12 0x20e4bc5c1ae879d93f3f4ada77078ba8c44c264d589ced0e41c64932f98b864c4d3ebb05ac6d3e5bacc4388ba6e6226ca364863a548da5c9b5b825d0fa3a1c89a375f0bb839f3174fb8c6a8a36498e265ae2cee344c63a3cd74b89727c99809e211e9f26c32497899dea370c2c4063646dee1f259c04e1878b325c6f4a535898b72027892e8738616c3)))
(br 59
(k 7 12 0x13642c3db5c6bbc46b98a975185a9ecc725ec559a6451a162fc1c6a340a5de628cbf2265f946b50a35f95cf6146b52fd0ed5131538972164c4f643a9dc612ef321cc74d8378f61ed073e53143a749b2557638cf942c37d0c978de79a168b9ac25e6ac4c8bb8e1221e0f311e61c73f858e342e0ec551b241edc638cfd98966b7)
(k 7 9 0x8b1aea326c798e33cca33da5c35dc22cc51b5de231cd72cd2e9918e2fce34b8c74d8a1a62c725d46c91c65f9362629b32435de2995d91341c6290735662e31e244daad751a1c43d66718fd7987909771cfe16b7)))))))))
(br 154
(br 132
(br 80
(br 76
(k 6 9 0x194952345189f6292a6112338eae87946cd0354b9010f327e2a3cc6bace5f81578cb35c3248e4b9ae324b1335132b8d516404f3324d71d5466d)
(br 166
(k 6 10 0x19e3686d4f96701051af4b1328eaf10f30cb36c2e02ef0ca3aa6c879762741a9b5ae1d436ac5e36916623d9a325164d8513249b4889b3bc85a2f635754648c4f98697bceaf31)
(k 7 13 0x21e519172f41cca338c9e33506ab3684fa1c4f9deab22661946bd3d89f45c4ad9631586bd4b92318a4893ac31964dc4c43c6d4fb8d9e157958911b53f230ee30dde1b53f0712b548899e74b4fb3eea5d0328a3274eb899888d2ac4bd4b6797e8106b29d16c90ab6b93e335935720e21c79276a5c4ccd67c3c4098664a8f0219aab3cc2cd222a4b3519d68271)))
(br 115
(k 7 12 0x146a1b2c65907a194332d0761c6c27f63418bf25d315193fa1c2c4bec63554615647cdcadc6d86146d5146c32aca90c69db1c3aa7e86eb2762eccb9797e13ecb66c8c7594648875b3cd5548aeab57a33ccb28ceb4fc4c3aa2e5d67630c58a5ed575858ced2f91887b5626b3)
(br 101
(br 72
(k 7 13 0x45c45ceb310eb0d1fe8ba3c58acc1635f4be3648c27e466d1eceb2cdfe2c4a1cbc289d64ed2e59d2e2e52c97899ac3153227d6625ec7247073daec63a4615675368d731cf60da8bb152f0b09f4be462f58627e2644d66cf)
(br 99
(k 5 8 0x9d2b456d43979c666a7c2ee5e2746d38d7e66a644a8f21b4a18ad91a2c91a3d7eb1)
(k 7 12 0x2c44fa5eaf0b14a93e324bf4ca2c719136490645d0b5fa744c99a3c8f112e4fa04b10f14f9ae9936da43c84bc2d9a1324aabc8b0ca388f24aa5c43a5e1c52e9d2488ba174312eb30b12055e45d2e458791172f2c4bf4ec8c3a89764931315434fb8cdb570a7a5d5785887246d77f859ced238393148cff38e2ea319e27586264b130d2a13ac35981b46f45ac62e1e4328e29d38c83907789d53eeb)))
(br 94
(k 7 12 0x2b67f8bf78c2c2c6861aeb19181b51ed785aac18e518a345a66621172f0aa9d91345a1e7b0972a8c7116d736c2d021ae629b4639136b9ec35a5c89b3d221172f1ec2665ecf0cf9cb144cafde2f30cf489e235d62254f12c436a04248cf28a467212e51cc42a92e912c4f14cacc78832a740aa8f8795a7958897286a312e519e44baa50219ca925c2a8eab333d22c3)
(br 87
(br 117
(k 6 8 0x9f1c62a49f89b3c3cce322642e5e8b3288d42c89a7c3c53f2f3ab5c0f6a967962c52ce3fcf34ee9629e261564f9e497a34af9e681a088b35c71a7d62d5)
(k 7 12 0x1e4b113e5992af10d72ce4621cbf2549797ea919e791ae59925e6276918cd35e165b71d5c354f2324ab16621c9f7195625f5779b568244c33cf233cb397bcc354f2e3808ab0794fb8d626d22e2cde656e468591541cb37184fb15e2a322a0b345994369233cd133d966756b859ce58a48cf344c89acd9e91))
(br 59
(k 7 10 0x19ab3176166cf879471327ea1917ad8cf95b8c13243c05463d8ada8cc34bc2c3a92a31ca32a8f227c3ab0ccf808a5a56ada7c67a65e2eb0a3334bf638a32b421eca3ad311466f85b1d921c68d314b331c31de6599c71d678bb28cb30a325c87718ff59b1d620da9b0cf87aeceb0bf56e2ea32cdab3b)
(k 6 10 0x1130f67599e790794ab1c44d3e3acc308785b8d8e44cff59ac435cf644cc338d2e38d13678ff13f13598b327dd619f2b14313e6da69330b63c0431c58acdd617e71b1e16f1)))))))
(br 150
(br 128
(br 137
(k 6 10 0x3d92e35dd61ec973adc21ecada5ccf1aeeb3856a32ccf3ca7c4f9fe65986142cf124678cf30a656ab30d74f8a6a5cb310fa69ed8643d9ea9)
(br 127
(k 7 9 0x67b1c41c2c63b2c1cec72c656b30b531e564aca1c1cf985b0c2c6762cccf8792f5ab8c4f8c338cb31324fd0e5e264c70c7a19c6cf0694e94d3cb0d2a2cc8b2747958bac718839cf43758cb9d8cb0ee458eb41d3e63d0e16a3)
(k 6 10 0x9dc1c2ae0ec313b83b2c87b8ca1828e86c3286e74ee0e1ce61a74b31ce6789d61b1e3eeb099296ab8a3b0c1e3a1c6ef9d87735c6ba7c61932c775c2c61a1e638e330d2e7c99e599d72b)))
(br 127
(br 137
(k 6 12 0x166b51522eca1a7cda2969f2ed4613e79878bb5aa04a58972cccfaa90b4acbb32c9f50c8797650d0f4f9e6e228c678cf27cc35dad6c2a113e27d4687ac413ea316ab36b8b35d85aacd9ee1)
(br 113
(k 6 9 0x4bb349da86a30f25a8d5518b597a0466a5e27cd7a186acbeaa13e792ec6aa8c6a9634fb36e24bc4fb3465a8c9dad6c2a113e4e8bb27cf2b1)
(br 89
(k 5 7 0xb7cbc9ba86eb1ae05565ac5773b06bd0caad1d9a97c6c6386b98ebb5899b2b)
(k 7 11 0x3393e334b16baac2acea4fbac22cea6b8eb4fb2c33c3699a5a98f436589799b4752c285ae65d8c3355665d0e164accd13765d8c62d2c978858ae7919e55bc52a66d0dd6830c7314418814fd0e0e7585d8f96bcec7c9066b93f4365a8c32c3c96a954bca34085aa5425d7b2f28d4231c4fbac639d72f0d7a18839d616a37884e946458d74baf562c3))))
(br 133
(br 120
(k 5 9 0xbb13ecb1074fa3ac308d1073988ed0d469930d764753ec70c75d93eeb)
(br 176
(k 6 13 0x21c9731c5886d50b5c12ecb176d738cc3ab8bb32c5eb0e6627cc930d46758618bf6b93e7163a74284d728dde2ac971923aa8d7a28c971c58e1f43992e2da853ecd083a8e7218f0725d3ea9)
(k 7 13 0x5197f3f17e28e0f4b196286bf298e62fdc632c3cb8d0751cec5f8bf638d531c9f3cbac5342bca341976d53cc4c6a94bb286d25c6a9aef9aa89f1c43da2a8da642351635d52d5ac93f25c66b5c1dc8735cf635d2e83cec1064fa1cd73d812a5d6a9ecc327e3ca7d2e0f29f83d649f92e83c4ee2a105dced13a691d2ec9f2aed7b4ab22347d0f630d2e75a745d8654f9e6e2b1)))
(br 131
(br 120
(k 6 8 0x1cebb99d3c28cea1333318aa331d773b0e331c6595733156a39d93361b5c6398639cc35d8ab6b8c335d3eeb)
(br 88
(k 6 8 0x13b1842a91a2cca3272ab1164fbacfacd1ce2f5860c79dce6c29d18663861af4c7339763ad1322675a3d3e79)
(k 7 11 0x1aea90c335e6630e869da8c2ee76bf1562f5cecd44c1c6792fca39d8a32fc619ce1cf434f9e5d62f4e713e2bcbd4789b2eccb629e62614375a76a3276bf1528ac4ec2811c68d91b4cd86a78b319222cb36b8f2cb38c67aee761ae5d93f171922cc9b8787b16a3ca7d76cf2c243cbb3cb0e26a1)))
(k 4 6 0x23635c6bcee1e58875c6de2f9)))))
(br 138
(br 87
(k 7 13 0x97c6c759af23176789c2759aef31d63ac568cd6ab5e462c459cbccd8dbe419aab998b39d846c55ccd3e9533459c4d9f070b38982c48e43a2c1626d244759e513a1a7c97a26b365879b8ca344cb16a838ccb2ae869f66bfc719024a9615e866a274343516286cb0a166c1d3e44ccd778eb55c9119a89bbc719626694389a7daf0b)
(br 101
(br 131
(k 6 9 0x21c8b47d0d2cc59933418cd2fe8e2f5920cea14f88b28e9f6b9045e898c2dde46d13599474ed1646c509af3344d3e7516a45875ac4a30eabf29f134e95944d2247cf2c3)
(k 7 12 0x10f4d97c6c91bbc7892229f2315667c7cce048d5dd72345836922b14bc58d4748b3636f919a11f5753c4ecacef0da9f43850a544eaf4ef27d2e11b4888325d3abd14348a7dae17625cbf47a758f0b11e245662c6912b5164f822e8666d1cae51cce1434895aa398ca3a2c3386da1a7d0e2f446922b3041a76869f226a1a2dae3c422c63a18d7245668d20d8eff))
(br 94
(br 133
(k 6 10 0x116a120c9712e35d134588b20d9aa712a71b1c07145b8cd766aac4b8551e56289b0c3349891ec7288b0cfcfa13a3ca7c8b4fcc7a1a8c51a7e3c4b1a76899ae6d458b08e2754e8f2bf)
(k 7 10 0x48d1b236458d722d1b48863a5441a46a32fd3a3cbcc38de21176353d134ede70f1ae5899a33467a44d759a2635c8d89f45b3d3b719332b31b0f222d1b48c4d8707186166b19d9130e32c51361d6c899633b458c355866aac6692222c916bacc89b0e36ff))
(br 80
(br 106
(k 6 8 0x28c898fa8b0fa235663fca345b3418655c3c45bcdde33cab3cd3e790c328c8a2048359843c6c679e53eb5)
(k 7 11 0xda3bcb34e8cf66861bbc44d8667acc44dae6799a9f24d849d8d7858cf334d71074fa4483c7ec21ae9da2cb32b25659e6ba7de227ccf3244e8952056a41cf2c370d3467902156d7778ab324cd1e671b3d162c4cd19acf59846c8b43962d711baca26cf4f9c430841d1336aec27cb38dad41b52a8b6781b5361175771a7d9a99))
(k 7 10 0x1aab3192254a3789c21673f23cbb58b1c63861bbde630c2375979d042552e3c93ae119ef1868cf1599f96663b0e0e19a51c8c8730c488e39f8cf2acc38d96c3d99e718952d4cd19a915589161935f31f)))))
(br 120
(br 135
(k 7 13 0x1768f146c5146d7176b31e635d462c5762ed662cd9e7720e1f2bb38cb36b87ca0e4f05d1e52f2b27c8b2cd8621c79384ff4ed9ea10c7859e6558abdd48712a5498e7967c7c619c617ec34b8e3236c38389f30d66071d64f2c367af4598b363825487a1aec25686eb2cd9e20e95af4c72cd86e7)
(br 141
(k 7 11 0x3ace33cc759e6a71cebb162b3166858e1838b37fa7c27dc21e71f39dd62cdfe1d4910af70a7c1e542579cebb83b3c71a6e27e0e0cf48a3cb338c48c1d7a4345dc1dcec31224f8ee0f29f4b9474384fbadce39c7727e1651c4bd22e77f8b31d4a3a44739333c9d69f059b3d2a5893e4350ebb83b2c0ee9127d622cc59a8459b2dfe27c51d968709f65cbe1ad7)
(br 159
(k 7 10 0xff2ac6b93b39e0e434ff1fe43962d791aec7f8bd39e0ec320230c1b4c758cee0ee31f27fa0e246d71c6cf5791717eab1f280b3e3e1075da3458a445895667a549f73bac5393e5d89127cbb38d8e2a44eaf5870b)
(br 153
(k 6 7 0x31c63bac658cb918cb75c3439dd70b06392ecb85be4548ee4f90d41d9e41c54b9c83af5860cf3bc3483af483a7d969d)
(br 156
(k 7 12 0xcf9797a33e3ef322e8fbac8b82c676b38f839d6663c7dd701276918cb0b19db1cc34b85893e45b1dd70b0af6793b59858acdae23c5e98f4335c1ce3da748b58acd96ff1c62f49f2745e93e9751cc351871d0c6b9ff230bb32c65acd225198f3b276a1bac2457ac358863a8c5dacc91966af2f491b2e9707)
(k 7 11 0x1861549d30d7a578eb15ecf4ae02f3166758cf80c5c75857bccc3678bb30c2f69aba9e475abd8a13145bccc32edae256870d6629dc62b1d3713e45b5c2457a244a37c8d74588b63d0d96ff0af5d9ae2bdd628ea32cc6bc8d970717a4f9071463cd16bd6385eafd870b))))))
(br 156
(br 102
(br 127
(k 6 9 0xe7196ab1ce659c45e94373875d0c8f35c27c95919d66b13a35acd9691035d7aab18e1553ecb918d732d4671855b2c4baf566b1)
(k 7 10 0xb1af49faacd73ac38e7e3bcbd31e46758c73adae711462ae3e5e9ce25c4f98f2365a449f84fa9cc735ce79191f35cc54b853b1c9f75ac42ccc78f9962ad0b5e8ab3acbd7390b063c2ec31f2361d616bd2168d9d6e718acb488ab1968d39c5e99650dcf5f2361a4e775a3d6307))
(br 88
(k 7 11 0xcb10f4b966c319632ce759cec2ccc78fbac3d8d7918ab18aa330d2e47c6395ed775c2c2ccee35d5e18d96314b3738bd1d6e71ae2ace759b2ebe39c64a54858b38d9d6c51551e39cbd61c1c0a6cb918cb51845b2d6661bfc6199673871b1c91b2cc312ed7858bb38c38cb39db1c5db5c468f273b2c738675eb0e0e2bc61af423d66cb1966193b59b9dfe9d)
(br 151
(k 6 9 0x59a7e3ce830d061a5c549c7236b88b98f1f75c2c2ccbd718836b86bc8cb7acc59bad96ff1c6196834fcf63ccc332d2e16ae1256ff598f338d9e35c5998ecb10619e61d9d2f1f39dd701)
(br 81
(k 7 12 0x21e859562ce87a5d871f13b839febd0ebb3b9c5e9ce3fd0b65830e3e73bac18b3b39eeb0b9f8c31077f9d6cb3c8bd32d161d70118a2ace73a94f070c5bac2cff57a447090142c793b82061680cfc405aa619e63e204619e59642d07047c2d072a8b341c83a16eb20a0421c7b4c8d740c0448e0e7fb855eb50835e9ce16a9927dae0e1439074fa0ce76592342c32d0b489c3076487b19673c1d869d)
(k 7 11 0x23ef33ac7589d5ec3c30e3e19f1f758d59dc044edc627cc375c1c2457a19e8d35676ff1de8396627cd51432ecb383b3d5e2acc32cc2cd2270a757a06f18cb562867a4567070c73accfa1bfd962ec6b9def30d74889d61af4798f37786498abb83abc21a6bad49d83867a354327467ad5fecb439073bc3bdaa41d9eaf18e5399e55986bd22e83a1a20cc34343b8be7599f437fb2cf34b)))))
(br 102
(br 135
(k 6 11 0x28cb3216bd20e50dd6e70eb3c88f8c727dce9b2ac8f97ab38de045e9cf4113627cbd55873a75467197547cbd59ac4858e34b99e26ce31571b8393b0cf3da74b1abe83c6d66a1)
(br 141
(k 7 9 0x4bb2d2218ee3648cb38d3e47c919d7816bc2c50dce285922848f996916b84cd429f1564cd42d72667598ec90ab157432ceb239ebe91c0c1c17ad75587535c55a44489d69f65850a7c6396ad71422ad965ea4566ff)
(k 7 14 0xc90a3649dc2ac8385c7c41d064fb9c4fc50abc7593a578e71dea1bab24758af55996d751e0e1dea127e4ea4427cb157da4a198a32daf75142d51ce27c122972fe765e8bf73a8c5faae7e2845faf44bb2c41d462f49f65b9d3a1073f1dc659ae83a7cef57d861733)))
(br 90
(br 180
(k 7 12 0x146ff42c6bc1c42ee26b8d7489c2af0cf3b94358d964350b1af0744d5e33c67abc35e0e7cb2d22708679865d58435ce32ee7e35d5e991e6205ae44d3ed550ccc0ff59b3cc32e8cf166d74c8d73cdaa1764dde69f354599e65db3c5990ed7b989f2267191359b3cd5226d75788d1ec43b548998e59bfcf91aa638c76bc2c59a16f39d897a2623dfe812842adde63883b3cab19ec359a45971b)
(k 5 8 0xf947c8f8bb2ae7e47dd67cccc18e59b2dff1b1f244d9e1d68db0c75bce3f0f))
(k 5 8 0x89cfcf91ceeb99c0439e36ff0cf8f97a3151f13ea123f01a68f33e4eb33d5b0f))))))))
(br 134
(br 90
(br 101
(br 97
(k 5 10 0xf10832b52a518ad5f8ff41c87510d2319de59a74378ee18d0f1b0ee5fa86f7)
(br 103
(k 5 7 0x12710e3b9671b28693917476668dcf48fcbc59a66176b32665da0e86f7)
(k 7 12 0x4cd5e4ccf9a884c6676912e4c5f259d45ef1712246ed28a93d78883a7a8715a5da54a32fea3232865566651e2a0eea39c88715a6f1ec5f9ee8112e3d9dc5fb1ea30b0bba894348d0e48c41d0d46048be4c618d67437bbfc7ba2a45cbe15e7b9dc51a04ea3dd157cb2493a6610f2b2ce86444598f9a5d462e42c4a8c659c6eb22cc998b3a8c5deeab)))
(br 136
(br 121
(k 6 10 0x9191b3dd669f2462fd32c72729989581e6a29f9bd6636d7236448bf4b91b3dd66c312b4cc4394f1b266f7a7a3acf061c7e7231cd72fe66eb)
(k 7 13 0x67c1d2b029f4b17c55a8c1d7655c8c918d555867cbc9519ef759c6c27cea2fd322464331d0e20c4c90f334d83d93943b55461b4d755c2c8597e20c91a553e146ab27dae24e85a8daa2569567bac3dd2218c6b9ec3da441ad568d2a89c8cfa89dc3d96c3d851ca4cf3b955020eb40a8ca888614c5f8da1c0ee43c6eb2f73884a97e55216f71072372b4392b67a7c4f92e51b5cd2c3))
(br 143
(k 6 10 0xc30b60eb51c2d6757ce479966254f72ee85b5d565647bdc58691075b5d563dc7bc6d863ae2a42cab3cc4e92f8db0c51bae73410f36a8f32cd9e22b4d35586a11235998e558ab2b2f30834abad9ef1)
(k 7 9 0x3cc2043da7d769910648c835d91b59897cac75a7c7bacde6cf12b2753fa68a327e871e6f738b0c858b37990b3ae7e8d8eb26c75a8cf2d50cf35cd55592319eb38d8754bd331aa48d336baac2059229ab8a05aaa38582566eff26717055d06670b14e5f9af237591b11b9ec8c5f9de244816bccc35d024f8d5244a159cbde6af))))
(br 138
(br 101
(k 7 13 0x93d0ca1a1613e63c2c8d90f2ba3d64599166384590e5b08b3a92a6f48c4392a3ca5c760ef4ea1ca325c8d8519be468b09d5e93246b1ca216661c6c4392e4194625d8663c2eb206f48cdd271162fa3e8731e872f12ba3a5e9189741c4a8db4731e16bf15659837a458609998bbe161675715685a4656244324837f99e28c9161a2c67ace86f7)
(br 94
(k 7 13 0x999e47ba4431e16a30f795a46b30639467d1463aab5e228cbf4e53a564f74e43dcd644ab522c312e22d8eac9234cd4625c4e8a735d162748b224911f52e6b18e53a8c538976b9e65e47c5196645cbc48cadee07997a670b1514b8994ecad7ef3)
(k 7 11 0x4bc79bdd9e711863a8b9b0cf34ad342ed2a990bf459461d445bccf2d51e670a4646e5e9c82552e3c93ae1a68558c72b29161c6c8d9ee2cd3af317eeba0c7c859e6999223cc9cc2d4617f231231b42c9bbac859e675ce47588b79ab5ae46d234cceb678eb216a3504518eb053cbd33b3bce82810b37989f1def33ca85aaaf)))
(br 106
(k 7 13 0x236f312f3ade6af39c56e1675c4485a3642d17999117590f20e4d977333cc839ae419334d89710679a043cd2e41a8511a5bacf246d0b21ec33cc1770735e2257ccd0e0eb2cd0750d2c49d234add620f1199dd52a43c99bcc91a1711246e751d44519232ccc33ac48dd6a3a09233cceb12f799d74112f799412972375a055e28c51aed1b12351badcf09)
(br 98
(br 120
(k 7 10 0x5189ec8c48cf351cbeea5d296246362a5719984fa5479a66519d48da8c445c55da393328cf397895d44799d75d8b94f45e23390679e4ba33cc307b489529f3a88b1d45493e5d067cbde675abc48b2eba0eb459d44fa245993e1664bbdd86912a8cf216b721679a369f13ea132cdb4d)
(k 7 11 0x59c6d0b3cc2cd07a39074c61641cb38ed0c17c9741d9606d41d36164c5e659c5c61a1673baca094239c99bcc4f9865ed36a20f7a89ce810c35e9cf419c8adc2cadbcce7216175869718633c999ee8379d4622a9091a5d3218646de739a0848d2f4cb2e6208ba5c7b64ce41ad668f91748c3acbd969948897a62a8a825d09fa8a654309))
(br 74
(br 120
(k 7 11 0x1231cebb22e91bac2f55a4f8e75dc2c9c97af324627d6625699a6c73b1d764e5332671148dd613657c748da6663d3c4f622eb79b3c4f94b0f7472ec75a7c9188851a7c91a6697aed3241c99c2c43a4f233ad5a4e44892375cf475a4667d0eea25f1b42eaacb)
(br 132
(k 7 11 0x1771b17647d47230f61ec971465f96e6d50bcc7597a46ceb73b1c75aea48d1b3ac97a6e919234ddd773a68811069d2457a50487a8424659d0ee2a0a44eb8f8eb091a1dd4449d6ad73b0c9793122eb3958c927c6195673ace8645dd6324ad286bb26249e864c53256d2d2f09128493aaf51a1dd646cb)
(k 7 13 0xeb4b93f112f4c927e3b9d62cc975e8b32ac973ae22c30f657e0e4b96612ec375b2c142c32eccb3ae4e87861b2d5a3ac4399f3388832c65b0ccfa1c9c27ee74458667cac658c333e2333ba848b2c3cd9e618659873331d2f112a2a089788d56729d0b33acf35b8e7284759764e5e711679391419ca4424495a467599eada8b9c2cb51a6a842ae6675863a35761dc6b10e5d48875ce53379c4586a9)))
(k 7 12 0x12333c7916675888d2e46a317a75afc46ccf888bd17ee717a73ab42fdd711a8aa430cb397aa20f37fcbe8288ce48f9ce48d9621e8f9cec332ccf23e7399723438f323eeb9e8eb27ea0c8d4709133758959eceb7992b1f2bd25697b9d86236f91ceeb6592b4cc47de63ccc38da673d2666589b6189d22caf79cbd9ef1))))))
(br 124
(br 138
(br 101
(br 123
(k 5 9 0xc30c318e8eb31371fab4aba837f8c333d674312f77c2c6b96633e872b)
(br 151
(k 7 12 0x22caf27c2ecb55993e3fd4657850e6eff3ad165714f4f91b1ff234589177a56a18af28c912d5422be3e8728e1674f3aeaa284b395a5c7f91b8f9665d84fa2456906991628daab1c4b94d123514f8a325e5a286ff4595ed7)
(k 7 12 0xc94ae769706f27c61a5e364ee174704ccf161d1e3628f7b4ae1651d3b8fa1c5584fd1e1655e464b63ea32169192399a6e3fc30e3685d668e2441bd1648ab43086721d229519221d766ba566d15e4598e564da565228d9dac42c6bacee3e142ef0c74aeae9bbae4625c63d1e16bf1fe283234ed3310e4bd8d2248d334dd3e083a8a64b10998da44a1a7e8e48c9dbfc4b9230b6b86bc2ca8ac258d1e56cd)))
(br 80
(k 7 9 0x2cca3091ac9413de46534d58586ad6666c3266488a6d652a23ec951895b5422c9fa0b265ee30ab7589da8e160c2c971a463250f03ea2cc21f4754e96b2b61afc42d86718eb4ec55a771f1672351885a2c4edc638e16919b57e1572b282b0c2dee246ab28cbb274613c562d7)
(br 87
(k 5 7 0x858ab2eceb91afc97a762edaae31d61deab13eeb9192f4ec77cce16d7)
(br 94
(k 6 8 0xd725c22ce2cd0f76ba447793b3be16a304bac4916bacc879ae5890b78895a375910b6bbdd22c3141544e24ade227c4f91faca1c37a3e9528d22e3)
(k 7 9 0x2ec43946c919a38d0e32546d70e26a9326b8c71eed7788d51c485a646bac45d90b5f8f76bbc4b72d1d6619ae1c6b712a5a93ac3a09e248ccf0f791aac4ed2e26cab48b8c4b8873dd22c3268d719a4b8d730ac42491b3dcc3410e3638a36bbc49fa3635de2a6871adc3ddaeab1eec3a0a44b71f)))))
(br 90
(br 101
(br 123
(k 6 9 0x11f286c72b28c8db0c1deb2186ef4ae5a4762f331225d8ff33c4b8ceab95acc12d54536ff33e561ff512635d8b831bfc3fd06cf30d6743)
(br 150
(k 7 12 0x21c23e2e50e5659a643a94b4ccc44ac632867731cb34cc0430cab449172cd1a0f6c745c4cd1f2b14697acd3311045ea29528e9607318455599432cd769911d2ecc98b90ea325e5e20ca3256c35fa0420e2e779666792b2cd86a1)
(k 7 11 0x142988a321e86ff41c4ed5e2ac9d8abb199e9613b59c1c669464abfc2cd2250cb340c5ea2fd20e19a43cac6190eef31ec6216839dcc72628e84c9dc30a5481aac5ea21dcef097d5c91aac5d5f330ee1666b33d2e18cc308f2ecee598c6cf0ceab4a835977232869898cc34bc3bc7747ce63186361d650e0c69109159aad9b1b)))
(br 80
(k 6 9 0xb320cbf13f21e3acb502264969d4f6a3146871064cc835d84ed023dc6d660af27cd63d9072f71b3c2fcf620cd23dd023dcea46c30cb4f767877d2c4fa6ca5c8d2b2665554d7896396c2c83c6d0ec3)
(br 87
(k 6 10 0x47caa8638fc6c19a51bbcbfaa92d8fc2c6797eeb11a1ad020d68fcbd9ee30816a83349580c6d9eb3)
(br 143
(k 7 10 0x28c3d90ec71c638d46c90e35f875a173f2632d5184c62f2d59b544b50646d662769771b3c648e33252a7b891668969eec9334cf2daac20e2246e0225c80a8675a8c51aa50246d2227428e7e7ba042750e7ba45fa0954189728d03314065ac3)
(br 136
(k 6 9 0x21c63a7ceb17e2fdaa67aec9999e23d9aab1322fcef6aa8c10ebf10eef358aea24a58677b97e8124662224489027747b0c958f791867cbc678eacd3de36b3)
(k 7 12 0x12ee306f518874dd0c28d0233de2354cf7ecc46a99eb31d6354cf5d89b254bf7189fb54839c6c951887a36d5236cf599dca1966264b630cfd354993b89f28c6b2cc28dc630d7e7717e5b40859b3c21d2ac30be5b0b328c9f2edaa38d9e619dc49d4630cb328e967b8c35fa06620cf2ce5e11e81639742cd8e990a333cc318667a76b32e8b34c9de032d))))))
(br 106
(br 102
(k 6 9 0x4cc77a1e1d4ef96a8c919230674a9ce3e42d1b2d93346c4cdaf2357aac95a5a8788d25e36b30a32ae3e42c4ccc65a13e8325c8fa3622eb)
(br 126
(br 87
(k 4 6 0x9d93b7fb8c4f62e8f88197bac97a7b23)
(k 7 12 0xd74bb8c6b992a32ec35d2e649dc12e8d0734193e5da5481a88ef41c95906ff98cb4248ab25ab33081d69db5e626151851a05531f2467592748dc65447598647dc62554b599252e43c9db5d461666ba3576186d72ac83176759664f51f71a3553111c6255864b566174954fd461572312991b0ceb12f3993e91b8d164f4a7a5410ec338e5a10ee310ec33397552a1))
(k 6 8 0x519666ba5cab2aa4796620c8d6bc448d8d79988335dd6af10250885b0c8fb8eae12ac32ec438ab27a56d7998832ec2e92ac30891d4bb4aace1e1af110d72ea85472d)))
(br 146
(br 120
(k 7 10 0xe723615575cbdc6cf083a8cfa4e8f73ac9d888a924443a74549d5422449d73b0c2748ba357645dc612da5c5cb77587fcb4a12bd563dd86d70d758845ac4872acd6448ab1dc4898c61a2c9f3a9234cd1b2855513b9689dc1e968dacc7f99e3fd1b55d0d2a25e35cb3a5d8427cb35d95e45cf51acb)
(br 126
(k 7 11 0xbd39cacb2c35cdf3b0f765d0c35d7a41cf765d2c4f55630ce3286cb0cb4ee7a50deed7378f74ddc46b88b9228d0c248a55961527d122951fe94a7586a12569ba761971748c8390791cee963ac91b0ce39f830d4228daf0718665bde6761091afd767198622f430bf5d9849da8699a4596b1)
(k 6 9 0x2ecd730c6190b3acc36bdc422ebb42daeb10832ed8e39c8361c44518bf59dd66b98e618c710b46e9ac3b4c045d966718b72f4ab176599c68d6b84ddc47fc04aaa7f776198ea9)))
(br 74
(br 102
(k 7 10 0x8d8fd91aac4b616a310196a2273bac8da6630922144911064f95661988eb28c4fbf42adfa91a1b2c878eb9692d1d75188830a96cb7eacc3ac9186124666cb478a32ad3b39c27cc248b2e86444185570116e46d56918f91b1d72d43c87a3711048aad96fd59dd45dd4128843e1675afce7309222bd1f1ff2d1671b0ee2ae3eeb8086720c418e74f8e745d566108b7ea459755)
(br 126
(br 101
(k 7 9 0x4c495a76b350c59d2c4b8a3a0d1639ccf27c3de86875d984ac8b350ea222cf7a5a448f87fdc563918a6d0e565442ae3a61143a8ab291998508b3285cebb2b4559ce919ddd4a38a3cadfe55d471633197a2453333b9e4625a970ce912be3e2bd4b257514b457cce2f55)
(k 6 10 0x17510613faac7d224fb8c47ca38919ea8727718aad1d1d999510ff57cee73c74a88e72f6ab47030afce74d95888a3e73a1c8f88b3dd42ab2f646c3))
(br 120
(k 6 11 0x4b666bb0752467647e3a13b8bd55d6e313b4c5331167ba366d056cdea29889f99956ca123a5cf6ea0ab3327699a5f1baa86716645a0c2cd32bb1d65d92e51a7c1ce43a65764bcae5acb)
(k 7 12 0x59c87d55432cca1966e70e35784d9574330cb373b3c5d8ee5797a444af13361b9eea0ee5eb2475afc99a36e7b2a742c4a1b28eb33c28ceb98a025e843c832ec6a6150b0e9a2c421f4d61a86ea30e222ec87acce305b80887a8420cbb7fc069a0d30f88b0d532d))))
(br 58
(br 102
(k 6 10 0xb3027ceea39689128d7a28c6bccd5f0b0a75590f59c6c0e691558d72d8cf27cee73bacab89f7587fa65461544fa2eaf998ab39e36cb)
(k 7 11 0x3adc628c8f880d3e5a8739d8610621d5628547331470f25e2ecc34389f51cb5ae1870f1c68590b61cb57ea90cb85a3e2bc5d85095eeb4fb5c2453e1dc71a7d5e45b2e5e11f71986d704fc6d2227d5e45b2d0e2967fa1e8fb5c4bdfe85b2d4645c55c3d0b08b85b0d7ef1))
(k 7 12 0x1336592361923246ff186658cb4897638d2345a1e7a35cc713eeb2ec8f99e63b8e5e38c75a669da3ed727acb51bf49798647d2f6388328c97a2d7a21ec323ee325e5893e5bbadae12b7fd2c8fcf44fa5a8d851bfd172f65bc4558ab1622cd1a55cb4b613eeb1d6a313e75accee5e9ce2028da667ea7c808e22ad628d0b127cab8da4596cd)))))))
(br 119
(br 138
(br 94
(k 7 12 0x25685b0c1fa871fa8f618876584fb2cb3668cb30c3ccf6b34889798691a169143cf351a848585bc6d235983ecbc16e5e95d344ccf7417992b3dd23099a1c5739c2d969707b798f330e561e66b1e67b85850cacad65afc85a46798b157898c2d2351891a82b11e695a37591239c923a0bdd22ab)
(br 101
(k 6 10 0x4bca3a46fd186f7266978aaac64625621c9f97d3470d1c25c3aa1ca25fd3c2ac28e6299a3e16166d12ba3a5e536461e461244b1384a3a3c4c92ba6a84a3a669c8a34ccc61695)
(br 87
(k 4 8 0x354d789add471ef23162898816abcc2067f0b)
(k 7 13 0x2ed02c351c7bcbc51e62708994a93f51c70d35030b166559c69187bc8d331024acad862bac329aa094d50502d579c7c5d95622de622c7b2ad1b3cd2359822def6113a5ad34fd6184f96e91a1628cb17994742d2328cb155b5cda2cc51d4d85aeca31416a9e442cf36a8a323d86b540827c95a5ea3a66f316abb0f691b08f30b52bc2d0f41e9a51d4d7eb0d2aa1))))
(br 90
(br 89
(k 6 10 0xfd19632d1a4b5ab172764ecfd46dae1fa9ca36816abcc899013de362343cd13a5a36816a92d66a7c3cd1b246f76b8f765aac47d0f79855bf4f7918f74b626c3)
(br 131
(k 6 10 0x43a6cbb2ad1108727d365d95661cb44c8c9438e35588125586cb1862ecc33b95e8f14621c9f4d976659654b4659365dd3586a1)
(br 75
(k 6 9 0x10f0b3cc10243b5616a306b7986b18e6f8593ee322e0e328c7340c2d324050b3f50ecb0873de3e1b481578519b4a0a22a96a843c7c85cb491bdcaf6b896c2ca348c7eb8d96ab)
(k 7 10 0x4cd86fd0c3102cb0952b8c943aadfb23071c6c9994671ce4b388121cca95cb616066a1d470b1c632616ab9f8658d755c2e466d10b3cd360f325b0b43b55460a331c5c7ea4687071a6cde43c2d961e671c7c85abc4b4da5051154b544ece37e82b90f2d859eecb1462a4f7919e6d75590b4049ca02cb1ee9ca1f1106baa45591e8185cb58689))))
(br 106
(br 126
(k 7 12 0x1464451638cf34b9f42bd3e64a2622257c8d6612e7b21c4badc45946ab2229f71846a9c9747c58abde66d1114f88d539421623cbcd2e3cc91c4d5e44d231475363ef351a042ac57cedc6618578975bb8c50accce4b4af4f87912350a2c5988b24eab91abde695097166619e68d408e3226b309f55c8e2213b4fee35525a14f232ceaa8d0b31ed4d79a5542a9)
(k 6 9 0x50a544ba04619430723e28e164748f554d7888559427518651c3cd7055c3d4259c1e5aa916627e2569aa10b34a94d36cedc638c50ace0e143330a15395ee314296a8e16cd))
(br 74
(br 102
(k 6 10 0x2633344c4f8bd2649f85a8c9da163e891406aa8f84ecf625e167348c9f50b8c988ce489310fd919c6a14fb2c3d9135b848cd63da853eb3)
(br 126
(k 7 10 0x97a76e348c589312ce221ac7b5ebcc284aba3a2e2ae7608b4e51ab1276ad23a58a4450a7e46cb05fccde614255a4450956bb2668e850a3e57a6bccf68388fbcc96c4c2856e63cbd6627c8f85150a4646c3)
(br 132
(k 7 11 0xbb177130da1b52ef323e27685cfd4153542e30b638c55c2e3e2457a4bcb341c98a6e978f259a0f4d50b0c55a1645c975190b6191f27627775a0a85c61233b59b2c09143b8e76132a312264b8e164ad0b6194d5553108f3daf5e6c7)
(k 7 14 0x2670143d4249d0f47622c309f96691a0f112167ba0ebd5593a40455c45521230b09d8897af32228d0f35b91f6197a796390b13661c7c71af44fcbd1c661c7e162f60e9164859c1c5593a3dede8bc2d973922616ea17197607b27e6613e79509670713e2ec9f3cc2d9616f011930b6390b43d01262bf2168093364a1e5da848384ccf75580976a92164c4a6a860e5360231c9f889e5872d))))
(br 58
(k 6 11 0x186b348c42d7a42d9617a9125e6d64ce43d9660879467b4eaf4a92269fa626d85cb45991f2bccb2a427ca348af616cd21e2854630d52156d70a129dc655b242adc651b2cda44c89b0ccd32d6709)
(br 102
(k 5 9 0x7b0cb8ba5cb3197230b316e9b28e3e2c458a355e2c48d1ec9f508b1659b42861642d2ebd)
(k 7 12 0x1b448ce328cdb0b10b43d624452fae8a5c2d7a9d0bd8588113a4f92ebd3ccb42ce2ea38cb23e65d748a25c58a26b3408af2ac89a16285e6d7162c732cdb090cb1972325eb3468c90ab30d2231cc930ee31f1ae275871127acb2285b93f131564eca14452ef31c6798a34bd32c714b55b2c79a4689b24da24ef34cc919e66593361d2c48d92285871319261cbd0209d2f879284f687079a5a2697a5d7afd)))))))
(br 139
(br 106
(br 84
(k 7 13 0x39c89bf4a5a272d0973484b906e342d07969331feeb57875c1dce1a435cb383cb4e738d447593618b0735d765989742485d465e4b47ea131f39d462c32d04f579cf5553626810eba5885cfc59947515a89f43d9a44c71bfd0b9688b26cab102b33ac27dd6599adfaa10bb3aea2276e344e5a106eb27a1768d29683aac4dfb11)
(br 74
(br 102
(k 6 9 0x9f0a38989b2aceb838ab28e173113e7ea721fab3a8c44879d60e6ab28d922ccab0e6eb4fa8455c9cc7d46898286a32b59911285c701)
(k 7 10 0xbb176eb0a3409430b0a1718a338dd6ff2aa1c689a8c579ceeb1462bdd67996838ed2b0cb428cee28dce57d5451880a8e3e4055f4d36c2422d2b59841a8c4192335a2e264ac73a2228caf409428327dd60b345a84459d6af798b31ac5f96711059ac50973984739164e55e969b576fd))
(br 64
(k 7 10 0x11312ee313ebb1764fbac75875b8dfea3075a5c3c92d2aa8cee17e0db5589a8dce25aeb16679a160c74d758f344d2f4d9b55f090a15984aceb58acd2e1d72f09b22eaa3acada2c9ba6c4d5e4bc4fc4cb15d852dd6d70a1aa891cec41cb69b1351bf45789f25a44d2fa6abdd625a9f718f33ac6b0eb9fa5b135984b4ee9f5d8af0ee57ce4758f359d44359762768fd35d6fd1fe0cb5b85cb546b5)
(k 7 11 0x28c9728433475bf4f226c59936b5508cd73a7c7599a7e8b15184fbf6223ad428b15e5567242d691fe26d1f2be03550ee8f95f4d6683c8eb9f889c451644d11116b157d549d8ababd1f58d35fa1364b94628e3e73913116b157d548f845ac55f4d8484f92e771fe8597e2d6273104fa362683c4415638d2e891ae794f871a27571c689bfc629672b45ac65a6d))))
(br 98
(br 174
(br 101
(k 6 9 0x1334e46687996bfc668815abdc2459208336a8432672914f939588971064ba4533090a364a3a285ce24481246a14f8912468b39ca11e562fd)
(k 7 13 0x8fb8c668e789acc1129f579425e8a37994b3cc5797a73c4c5e9cf2b59909719ac7b9fa449231fb13598f718e57c8c7e9e257acde61430971a2c2d4ee1be3e73867a8433dfaa6abce7898adc25c63c5092cde69b0c92348995e44e5a9f369132bd6648cb373aec6488367857bfc50923094682dc8157a3efd0b33ccee5789917543099791f14645a8444d16af5882049925506244b159bf5ceeb))
(br 94
(k 7 11 0x9f2bc7e89131e6227e468b1222a4914f8c745b8c15536a2c1069f3692e6b898f1117077190743c4b6628323e89a5e16a316225ca3255e228c9da569710258a2dfa13e6b20ce748acc7b8a396a1239c48ac4589421b46f48a7dfacb)
(br 84
(k 5 8 0x44e5e73bace308f5a9ceb31162270733d36445462051111696a85c62272341d769f)
(br 74
(br 150
(k 7 10 0x15b564849fa88d543ae976113f41e162ee262235b718831968b1925ba8dd64f0b35791621eb7518b56484db8ccb1c651c2d3e43c65966e75dd5c28cbb89851b2cbb7188d2c5d6ff15b38ccb448e313ecb4b8e36784592eb139dd61168d2d49739d672b)
(k 7 11 0x16e8313e58a5c858a38f996c90aba7e9a2ec33cec7bb2d3244e2241d0b2a33d2174d20285d5672b527aaa89f1cf2511651a647bc46a211b1140488996919cb344fcaf2e885c7caf9c8e33ce2227e3ae97610ee5095e73d547fa2675d464af10cba8a7a1466d2569713e46d85390aa66a66ab091d6658b32ec8328459b9d321671d5b8cb166659bca11d659a5d6228c95acc9b2ec4194244d2b4bb2d3efd))
(br 64
(k 7 9 0x1164d9073ad9625ce759ac4f70cb4b83ae274d4dcb4898cb3ce5e27d2fa6a3a166772bccb4be7238c899c683aec4c92ecb12b7bace5ab50972ce3a53475967519785dbddce4bc59bdcaa8cf106b319697a8c4d3e26c5791622c91378f21e542cb0774bacd62fd)
(br 54
(br 79
(k 7 11 0x27e52d3faa893c469af10799231132e9aaa879a16af2165db9ccbb8ce4ab89cd5597091464ad66459133cd3639ca15d8849169128596fd0bb162b3959093fdc6564b7d36261968344c45b8c89a8e172d)
(k 7 9 0x894393942432e96accb51a9b16e32d62a319e42450bf5921e248c2d6e272912123865a3ae729b21296a851a22679abc89adc48992a31239c9423f592cb58a2c5b89b2448787748a5d624247ba7aaace4899ee58cb51ab3))
(k 6 9 0x4390946a6ca316e0ee915885a87748a5d1ab310b51a224e5093f59650a2c2a9fa25d9a5a87b9dd22176b5335422ccbb738fd425969f)))))))
(br 90
(br 101
(k 7 11 0x47a5a6d089bfe5a2568998dee13246cb4fd083a5bdd9e4b4f755acc7f92d858b37b87ba45922648d67898a0e7e9ef1d26248c2d56951551ff273f442e5f395785997e89a3459a0f1d42d2fa89071565997e89a352f2270b9692d0b3a5a875d0ff44d9e44d1d59d4485d35ee81)
(br 103
(k 5 8 0xaf15eab20e48c6b23c889428389aec95888bf49594b5dcb626b30d64f93b59956e3)
(k 7 12 0x759c6284959d71159a7c8589557aac38c50aec9d97675a8c75abd0213b3b95f1d0817e9e72f1d65d89d3b95e8d5990b2bd5610639bac55a164cdd6af0f35589990c9ea66f375c448392b5986d75cb53ed7136598eb2ece32ce5a21d0b8f8bb2ccf30d775a7e22c70a34088ea16a32ecee12b3113ed707fbac4c5c70b518eb41d76779689b10b40a8cab8f86d10b5190b5583f52f6ba8d1375a055ec9)))
(br 146
(br 102
(br 74
(k 5 9 0x73a7c5e99626ea18d75173a4427d962cccb42e8e3fd0b35a8431ceb4f9ef111424e616445c701)
(k 7 12 0x28d1114675a84cb196c72729f886444a1758a167a7c2767732d1a1168d27d42b302bd9e9b4696e2cca31669b588a11428b558b10719670146b2c44d62e74441276595c6b46936a14f9b4458a32cd6e1c68d2853e42c6b246af55aa4438d727d1633d2233c48acd0ba8a2232ca32cc1c51e458f248aad62bd))
(br 126
(k 7 12 0x1aeeb09b679af3b06baccbb89895205d632426cb346b3e76770816ba841d65d937136789dbadaeaf1d6e7156798d759af4166b14e8a1d5c589ef39468599432ce023dd1352d428d0d650848a3566b1368a59ee50d4b546268d408e727c2d3439189159ac57a1695c551918915459f431fe8994344d9e75a3c839d6a11564688f5893d4ad3750d4b4facd2acb)
(br 120
(k 5 8 0x4443b8eb9689f88858d1d426d0a59b44fe22eb4faa473b1c719ee48ceb38d2acf)
(k 7 11 0x1d69f8897ad71767594255b3c1feeb938eb87a7420e85b5d5e7387fa2ca1a173d1ae80d2cf7658ff3dd0742d7a075c2daeaf1c655a16bd54883b2d6710b579965ed2c59bdd3b39028d1ecb4491328cc713e5897ad78389f0e34fb1cd775844d9ea11ef1110b6bac4899133ae0e2c5fe143073ae169516671913658a3c1e16bd4e8e30b32ed1b1342d532d))))
(br 74
(br 170
(br 101
(k 7 9 0xcd16246ce43ccb4668979c898a2455e569796c2c44d112851a0eba8ccd3b739331d625e2751334a14f837bac246a25788d1bd172313e4591eb358bf41568925e1650c4ccedce2644ad2e64a44812853e44d4348c8f0eb71cad6309)
(k 7 12 0x8933c9c9e71f2cc75a5a284e78485e9324250b6490b4fa8c73a6c2f5fab36687597644536fd67c4ca8a7242d2228cab48c3692251a5c2dd42eb8490b277112f58e153012764be1ef167901132a166b8c2adc65d90b3ce622669b1564192d51c2cf3096c2e3ee34489b38cf312d9597b0b4b8589cf093f646bf))
(br 126
(k 6 9 0x4fa6cab3ac889425eacc919e6a1966c71767584b506bb8982ed071359b3c9ea76a389eaba2eea3230a8b9d22cfa194211abb47457c83a8cad66cb)
(k 7 11 0x4ee1f4d14373889af4e726511aebc4ae827c63659cf5db089e9b53231c6497658a173b22679a16bd25e5d93ecba6c2428ceb508bd146e713ecb988bd21243e173b13ecba687bd74839ef5188b345d94d719d638c67aeca313e38dfe95bac678c9759aece4ac83c2d1332c65bad1e20ea319ebb26651b2ce31c665bad4217f0b3ac99b2c586a2a6c4e6238d131d6cb2f49dbfc63cad672d)))
(br 58
(k 7 12 0x3c509196212cb0f2cf4f8911470959d749c8a32fd324e491578d788901425961fecb4b4488e7899470933566425130f12865a88b5ccd2729689128612cb4f9b432d220af6b89128d974b0834f8a373c4e12812168088921287acceb23a85aac57a5a3cd238891175a7dae13e6684dc3e5ee3176599371367aa47f85fa8c4b465ce6626d0a99693166a2616bd)
(br 94
(k 5 8 0xcb42c8996244de625a9ccae169d1395889785b344c99ef116628c4face262271139d96fd)
(br 64
(k 6 8 0x196ff42d2d1ae65acea588b2bccb15e739969128e27090cba585db5e5e2bc59b5ccf08b25c9146b2e26fd)
(br 54
(k 7 11 0x284af89bf457850b8d47091c62129f89b3c13b97b8e2273b1c2dc58acc58a8c9f3b89f13e8b508b72ac991329f234b1578579568d15675a7cb188b5c859fe96852d0e89a35fa2c612cb0559970938865ac6725c50106b46a85facd)
(k 7 10 0xb175b5c46b2ccf0e29c8a17eb341d71338d9a222eb6b89719258a22eb6599e9f13e5890925e22e26fd46848bfc50bf59ab309d9ce65c24f14e86ba7c679dce713a46b2dfa196911761968744c59ac5228d1ce8890965a76ba45))))))))))
(br 149
(br 94
(br 138
(br 133
(k 7 10 0x13312f572629103ca5c9d798bf29c48b5c9758d547884bd5de63c50f2446b9966d58d342d8f14ba1e12ec32ac6195641df4e348d44558832fd3a35c55d5d161f5331ae659b52e21cc32ac972dc3dd564bb5d23610e36492e0da7b22d7ec7)
(k 6 10 0xc771cbc978792c463aa2bf798b2d5c26565246a32f091a8cee2709163978c38786bcbc2a32f98afde60976196e5109727437a2e5ebf89bf428427dae975994728ef30d758c8d564bd96f7))
(br 98
(br 84
(k 5 6 0x9f29c8b1fa63a0ce32264f87b33d0e1fa7921e7e92f3b9752ec3)
(k 7 10 0x10b42442d4ef11670f03da9de6658a161966fd1c679a1229cf207b3ca9c38cfa9f78b1c85858cb6120daa110f3cb0c4aacde244c4492a4089db9cff58acc4a90219cb13cb0dfa9713e1421ecde9f7188f1eea125c4a86d58a269f6583d99ea127c0eeb178a1219dfa97618878950a233ac5fa3f5eee708499c28add2a830ce39877588ff359391ff4d7ba5d6691))
(br 146
(k 7 10 0x33c998c743dfe4ce169d1fe859ef3921e27d8e42d3a42cc354cb41ce4fa44c716655ac5fe25b4d48e16cd11e30e7e2c45f95639d866b2a25599661855a447958a3c2759651d86a19181ee9795d4258a2c20c95509629d19a588834aa4566fd)
(br 74
(br 126
(k 6 9 0xc312e50e47511962449761d3432cf3a3cc49685b9ee91a68cd0a29d162358ae91a8acc1624fb1dc60f72f59858bfc91b9d960b12aa5c8b13e145069d06f1dca25992e910c73da46226574b9e58755)
(k 7 10 0x13319f0f31c878f343d2e1625563c244b898a46cb38d8ef10ff4247f8cb33cb378d54aa43c35966ff426ba91063c250bb08c743e9a18eff25b0b0cb2cd2263c247fa1739b289c98eff0c796a730b0cf619670faaa748489ca9a917f89cd5616cd))
(k 7 11 0x2c52e25e1618eff27244e5b0b18659c3d3a2c438d8f2f10f32d2f13788c3097619e4a89865989f21e41a748b71cbc6596621d8629d161249d186794bc4dfa28455966b12c22c6730b09722d42fd668a927433461bc53948bfc96a662453366c2c669c661878b8d9e59c3ceb55)))))
(br 74
(br 101
(br 126
(k 7 13 0x2ab1f284b30638cea39ec3b98c879188f1dc19d1a51cdf3b246877f89dbac43c8c48acdceb10b38e88b9188ea5ebe25c93a0e9aa3b0c3aebea39470cea1c8d0e12f133fe9a9f0ce4b9474c5ce19ce351dfe51deeab)
(br 132
(k 6 9 0x4c5151eeb31132ce5e38e4625e175718a3de624bd3b8a850d0f57918c54b8f759a445990b5f89748d3e27cbb2fc834cb1c30c9faf84fb1d3206f63ac67613ec725e5eeb)
(k 7 11 0xe7166ab1319795189b3c51cf19993150e7251d3b18f4d28f31968873dcc7061afe8ea7cc42ac877b92ea12ae2c359a39137ba3e2b0b1664c52333ca10cf78b142c4ab7bacd225352324e7bcc4938ab7bb3c1028f7bacd6a3153148c9c8b196acd8e1673749dd6ff)))
(br 115
(k 7 11 0xc73ac57d3b759670142c7fa167b9133ac5998aff3debaa91aa618eb5d8cf27d8e2c475967014453a13331ec301226619671154cb4226f74db34758eb4c5235d9662cd9e26c4faec7b8b1236be2c67667acd8af106318e994edd63dceb48d763fc4bcfd313ad23618af824655a8aed320cf554b5519db1566fd)
(br 80
(br 91
(k 6 9 0x859ef1521e75c24599091e58679bf433c17592e33d89721e7b6187b59a7453441a5c7eacc79bad861e6e32cd9ea919e55867d74ab718cf41966106973ac2e9ec3dacd8691)
(br 97
(k 7 10 0x7b3accf0ff3d8ff678ff2024561759a38ff5645491548917139b95c4cd0f0a2fd4e90f20d5219e835a884c8c23efd424ba7b202cf48a1c5752d4cceb54a1233ce15a92357cf30f6758691445d54d35fa7725a8a88312241a1c2463f4d28ea6bcdfa0de9121299bcc116692b8c2835487910b968517e9845aa127e9758a97)
(k 7 10 0x1069712e41916f3080ced133fd2ee309199c85a5c4b90b8a8fd91a1dc61ede6bf21e369237e922244731fa3985736a359a42cf748c91b5471b3d52ab10b3b9ee133230ce3b9eca68f691a7d8a44cf767aec2ad3e0ce27cf34bbf5aa3fc48c4c673dd9eb3)))
(br 136
(br 121
(k 6 7 0x63c6d330cf99a36b5131a3898d1d8e62bf4236b36299ef116a4b9d663875a5cb567845a0c8d2d58b39)
(k 7 13 0xcf0c55d8bb899c625c6392287d35860774896a87b0ce316b136791312e6396b1b2770f598c727cb730c1dd064bb3dd70129a30c9dace1e4bc9f2dcc3758bb4bc871769f12f4dadc4fd2325d0ea6b0e26fd09f1225ab0cee545393c45a90fa68bf9fa632d438e32724c487d365ac325a6a8e366aad2e1c6974cc4b9870f5b891a62bb30c91b8d8f0b))
(br 143
(k 7 11 0x1632dc73084afe464059eeb09125c835b97ef312e334d59fa9a67891b357eab098cb6161d677848ad1d69113af37e95d4b479a5c25e72969fb4d236cf09797bae02c31aa6384b922b76285b98e3cd2f0134acc0cd4b96f3929b2d85891a1c43906bf12ec32cc58922b72aeab8496125f5d09719aab9d8aba3831cceb1918f197d544b9221d69758d35fae3)
(br 150
(br 59
(k 5 7 0x7eb0ccf06a99ebb89cec718cf18e5ad3586ff10f9d871c3e9a988bf0c963b8c6396a4bb0e7f0b)
(k 7 11 0x1013dccf51c2cc5dbf62687cec1ef135d8837582b96e1e58e4bd35865954d0df5116e4bd84b17189743cb51065db1d66ff1062de1e4fd315f93138c98b0d2e27e0d7674ba1ee32fd8f0b28e0b55dc4e7626275a0c7bc4c438cd5596ee312e6a99a20cbb63acdfe21cab0be9b2fc2fe6333098a1c3cadd36831771309721d7e25d565bb8e165b))
(k 6 10 0xbf17ef307ecc4c58993979a6c478ce59c8f22687a6cbf4398ebb0bb439391e23d9f52ee327280a1eb310949c67ce5e618a4e59e97718919ec87a468733d7677)))))))
(br 84
(br 106
(k 7 10 0x10f5353f96c2c4d83bb0d2e12ec32acf36b8f343d2c88873bfdd68789dc2c73bfc4dc467247e121233ae73117ecbc48d562dcab598a125d1106ba5d2d7fd8496c240e29755c7dc6cd07ea367e23ccf2cc775865a73820c9fa968daabf6222769fa9afd4b54313)
(br 98
(k 7 11 0x89d3442e2644cf61ce873dd1391aec4452e10d0950b8c419273f51b48d42f314e458970e789a9c8b758e71373dd4273c4c21cf750bcd362269721289a7dc612244cf747ad47bb9d66cf1361dca14b83d99ef319f0f2175943887ad42ea5c4385d4bc7c21cf643d09679d61e43b9752ea121e4e5fae79791106721cf60d68726d9e1e43d9752ea139e26c3)
(br 90
(k 7 9 0xc735c8890b8f8fd3fd0b1418f8f388935aeab1124b9661d76712ed72ce224bcbf29a9fa468706315d7e978f89f26c89a0c9714d48d0f3d90f15d2e8750b0c0eec32cc47566cd09dce6cb2f809113cc5da3c25d86a114eb3899eecf)
(k 7 11 0x35cbf33461c3c48dae4ed418988fd059b090ee48dae1ceab66c2c9c9fa78863bfc638c743e9b0b9690b19e9988375bcc31e172d13e6789d23586f1216cd888eb2cc7593f1eeb348d56cd166798f789b3c3f646599d644d9e2eccf4685fa2c9b0ce83106878fd9199e874e8eb29ab8bc52d3ab0d4325))))
(br 64
(br 99
(k 7 10 0x3cce37ecbc27c9784ac42c5967389b9684d9dccb0cb30cb358b9dfb251625fc543cce7808978589b9680aeb373cbc19723439e69f0eb4bac5fac52022ecc37f9e6658cf27c971c65996c4c94e2656619eeb4b9dccb9790b3cd7eb5)
(br 89
(k 7 12 0x14267bdc35d426590f5d92e25abb1e6976ac24314d527e26589ee2c42658af7738a11ae53c4c2854eb1196f745847d8b2f09f62bdc18cf36a83f39c9d8c27762ac52efd0cf2c4f78f8fd889ce2c4f7658b13dc2c52e0979dac5cefd62a447ea3e1a4a17983cccefd358d71322ed3e26f2d679dc9706750a9e26284cf25ac512d2b9136786755b2deeb5)
(k 7 11 0x3accf1d6679d4d525a659ab0921619e6b9b5431506b98a6d508c58899644c62cc5150aa39cf736c8c58a5eeb5d91535444d96c54bbf4629ce1137eb1596910d6629c6177132d90b3b862d2c6797661c4cf3888873cc19e5e2173f4b6262edef811860d66bcbdd625ceb79889bcd9f511e542b5)))
(br 54
(br 89
(br 102
(k 6 9 0x1fe87a34970b14b9a4808975b88d245571f19e46d3e46d5613ec57ec4412e47bdd56cb1557f88d678fd2367e9ef25455562353ea1)
(k 7 12 0xe77fce51511125dae6288b6abf425cee50c247f8ff3167231cc5355fa5d1652d532244a15b92d4f8bb658969ce9f212b7628b56a89126e53ad59f1312e739393c4a3c2478923250a184c55ae4547e9397fc959614e8b03f6caaac2512976a846a2c4e51a3f5ce911123fe5a3f4f1888ff3b880ce4fd1399dcb5ce9762ac47385aa64b11429f25a50aadae39c52d1acf08d5aaad962dd2d32c7eb9d8af7))
(br 99
(k 7 13 0xf31e6788f3132e37ecbc4fb3479976445c665ac46796e538872dccf4d843b8c8b27691aece71aecb1e6a7588669e311123a1b2ce74fc947190f1c70b968cf38e3e2770942d97150cf3fdd62fd761330b71835d0f11798ff65ad453887216b719e8d4d838cf3889ce38d968704ba448d65b353e3cc9f1ce48c96c2d3b71a5d62c5)
(br 101
(k 6 10 0x8996250ceb6692d286969d6ff227093ad54919fa50e171508d508eb6b90b3fe87250a5bc4fd12f09438a6bc4fd4262638c91a2d6248c4bd359ac5)
(k 7 12 0x33c7bd1c5d9c675bfc7198a29a972adaf0b07590e55b54c57e8d522671b3cc5808f14b4d72729fb36162d49c96ad71e25ab15e71122a2132f3dc8496b13678ab25c8b0f6b56b892a349b66829e2648deebb0b19699ee311b5a9093f516f362a8444d9e669aa4c4cf1237baed8ae7))))
(br 174
(br 89
(k 7 11 0x58a447fa2658a74899d43dd423dd971519e3cc66a7cc3202cf888c3106cf508ab65ad425cb544865ad51a2c4cb162e748b144e9fa898cb588ff11d55bf59a25a3dd968b25c65a449d8a91f132d732c4c93e6586b618a767c4c678cf2ad96f71560ee8d4fb356a08b25d6289101668975aa345b9622c59644cb173a458a31)
(k 7 11 0x12e9192f75b5c89b3c3adfacd197152024c4d77f879b3c75b34d7888c333c5352f2e8f2f350ad46199621e8b33479ad491678e71fe2c5facb44b143c87531522669013dcf35a8eb1e67533433d86334cf758cf35de6b5888c57387f9fa4bcb175d547ec547e8972267b33d22c565914244792765e588cb8a8cf30c4397ef31871f32d6a13ecb0fd4db9d8ac7))
(br 89
(k 7 10 0x10f09762bc5091164b8c5488c332d3a4eccb46bf43fe7221f251164b922c57889db14d584839c9762a44245ce7d2768d7eac413965c95227e8658fd73a458a5abdc4692e11ab727e22122ab28e9f6587bc9542cd)
(k 7 12 0x2027fd2cb144cf716af118a3ae4acd062a5de23ac62bce961ae62bc44bbf62633c21b8c91bad9b111e27e8eb66b9c788c53ae1225ceb7e8973ad9acb0797e9621ce65ac4788fd4eafc42e22738d765b364a13e7923442d1a4399e619dccb5a81e53639d3e8711a32d3ecd0eb8f9ce65ac58ac7))))))))
(br 159
(br 94
(br 98
(k 7 11 0x1ec3d9fe8327c7eb244188da7c46d234fa55e220c91a7dfa39c358b178c6d1348acc28e120fa3ca5de222c5b4cca35492321278c4c16dfe84c6d221af130d7899ac20cd7899ec35e268b7eb0c619fe1163d9429135c50a7c89a0dfae3286619c620d5284841b8de222671a7cc911151a0e5b0b)
(br 138
(k 7 11 0x2c4d77baac1b491589336686689158b5d671b1227e87b20c976b84265e7fa469db2547132b21aef79182b6b3078d8ad236d789b0c27cd78989f30e0e1172f156c312f48d1655a7dfee31615590620caaaa2c91064bb0e260a3aaa0ca8b2451ab57e5dc20c9166d845fb1dc70b)
(br 146
(k 6 9 0x48d13276335567392d61c1c2cce39d866c4c4f962e325ac345a361c72d048b8d62cd55bfc5444fac52f719232c56111697d4626fd)
(k 7 11 0x9d3c4839c6cd111969e230ca31c6c74e91166a7c71883a16a366b243262671a44718e3488e34fbf44edc69188327c59b3c91b0c9193e1166f9788b61996262c4b330c669e2489fa518d71169761c4c48d1630c339aeb155b8dfe334f125a669e27525a6689761c4c9c8772de5a788a7668bf63b8e1755))))
(br 84
(br 106
(k 7 10 0xe72ac55b8c71a2757226a324647e9aeb0ab4edc627c9d902d77589199e9da0448d163db0e26fd06bb8d3e2eceb73859c6c5d9aeeb142e35591f2668722250a551361c1c28c4bb8dae25d66106eb106e3106b35791313b71d865a2cdce38c71d1c8d916d750bfc20c8fa892f21ca6c4c8fa8d021568f47e2238c30ca75aa0d430b)
(br 98
(k 7 10 0x48d4e838b50d63da8626bb15e0d67550b8c1133dad4e75987b27dc6cf1333f5e220c7b90e51a463e11227d025445f43ad42edee85a0c3d8f74091b1ecba978883aa444b9d68320ebb02ea052ed719e9f5092346cbb3adcec3)
(br 90
(k 7 10 0x3ace331c75b5c858b323a85c7e22101a0c7c48d1d2363f116baac1fe475eebb89825f1180a3b135988fa449f25e89c04ff71b3c3fec21554399f132cc8db5e221d6245c6fd23675957071c70b8f87b1e4830f741ca4cf1223dd067520e85a1d42c3)
(br 146
(k 6 9 0x6bc4ce31feeb11175875c458e236e3246eb6ba7c38d5e16683c6d421d4246a14453e436baac598bb2cca189880a34ab71b3c899fe245411d689bf46bbfc7fa8f075089199f1341e22c3)
(k 7 11 0xcf75c7d231d71b061a864713099b5c4f99e66b8cb38d8518f659adccf8988f9cf41444cf75c048f95e1c6af559ce4b51f61c2c2fd133ac34acd6e504a0a02af12280a841d683b09fae717e839664051d8fc45561664edc6b7638eb17713226b31fe80b8d9e10b8fd045590673a443f5061fe83dd423e5db8bf5221dd76a11137e98e759225dc458695)))))
(br 99
(br 74
(k 6 9 0x1018dacc8d93b39dfe83aec5992f3d8b39d8bf1071f91bac8f88fadc91bf5079db8c8f91f7ea0ec30a38f87328cc3838bb1154ca8d7e47c64cedc70b)
(br 64
(k 6 10 0x84c6d0b051c7e124b6167eb8c839ce968eb4ece77ec94518ff1c70b968e330e3f1520e14ce385a5a38ceb7eb1435d075d96661827dd6d71feb338e5e42d7eb5)
(k 7 10 0x41c59bfc71c2c789fa3ad0b628cf30c875ac7c20e9f75861ad617110bf9298ae716a8d92333cc38f9cf5d06b99a58c6d661ceff41d761e4cd2c47394e39d3f2519ec513a4693220ccd4fad5d62367ea0f3b16e67c7dc614c5a9cc5faec8a89f62a8c9d91f4cb8e166d)))
(br 74
(k 7 12 0x1ec4ba5a57bfc16b1346e2212e5ac6c5dc8d5e9f1134591b4ed2e47d22b7111284f644636445d64451b3ad6e0ce46d234fa8556cd04bcbd5e16e48cce8b13eaf25dfa2dc509ed1b3ac28f0750aad9ad523616e9116a57bf62616ea12bdfe44deecf0a1849117e82dc244fbf52e20ca14e8f741c5090788a7d6a1137ba0f1116ea148b0c1770747dd6e7)
(br 64
(k 7 11 0xda83ac420ebb35cdb13226f709735daaa314630ccf8986d28e2a2bc4ecb673ac489a464ed2e73a8dab091ee8991357897618f7277136b8b144c4edfe919cea36a8af0b19d88b4ee269762bf44f9113dd561fb1139d8611b13678e744cf712e73ac58a910cf1760216dfe48cff0eb4edfed5518264f70148c5dbfcc314e5d896cbe02cf1ae6a8a767cee262851f1866b8cf5dc4deeb5)
(br 54
(br 106
(k 5 8 0x9f25c91a8c25cee8f880a355e88b348896a505114051b131167393b27645c8c88c6d2eb1)
(k 7 11 0x48d1b2464f9835bc4c3b8b150bfc4f89f469562749158c94559133dd1a46d3e46d234ed63150f64694b46ceb4f8f755ad44b942236af23675c453e46d135b83de4a8aa8556cd25e4bd6a11ab5668ff4bc48942cd719110919da3492a2aa123a7b93729e02b589b3c4889723e889ce915b875a0cbb2270122697222914684bc04276b78fa2273a45623fd23246358f6235771346d3ec5))
(br 174
(k 7 11 0x2acaf956cd25e66a26cf1134e8ab6b99e14689c24ea452468d9ee35e27151fe2274b3ac97a231b4f8f7558911d68d1d4ab6687fb8c4065a404f788c4d9e47cff22313113a5956f761ad4898912268d57880c6ceb8f848badcec5)
(k 6 11 0x35489a347e922b10c5356127884b8b71ed22c5355fa3dd6b1f13a44d1b3ad9a48c97235fa49489b15e223691a7cc35ac442ad1b3acd5668459224ec95e230c41a7c7b5aa8428dd6e7))))))))
(br 98
(k 6 10 0x3cc5b99e79c6c3ae3e79881081a89548b08b799e646fd2367984cb2c20c8b79af64709078b3dc679c3c2ce5e798b38da4646c5d84caed460db434fc8d96ff)
(br 74
(k 7 10 0x2132f75c7c2cd1f71c3c2cc61c7c30e3e719671180c6c46d663ad312cc4188359d0d96ff23e1769927c8724e7591d9632c5db9c75c7dfa2ecad9773113e22caf432cdff2310f3d9168d9c638c8dace22f3)
(k 7 12 0x75c7d2728f1b4cc7f8cb849fb23127759e61e70f99d9ca38fd91d2c679ce32dfe13e3fd62cb9197acd21e3adfa2f45eb2dff2f21e7f88d9fb2f1d7238f9232364be8635e46ff65891a5e45bcc71c6c20dfecb5ec5430d2f8d8b37f8e348c71b3c33ceb80b0e3e46c59e5eeb17ef388866bfd96b5)))))))))))
(br 134
(br 95
(br 96
(br 85
(br 54
(k 7 12 0x12316e87bcc91a02246bb3cc79b54e5948f384885a6691aecf339682af0592ecf3529312474172a849aa4a16483528f10573c943311de7bd05cacb15f8e8a7809294753584872d4d1d1df2342e6243c5908d6abcc529aa831de5bb968303)
(k 7 12 0x72a241e60665ab407f8ea165125691a661ce3e8199741408cb2224c60665a1c72a84f2a50eb2bc22a7f4cb2d03318af1cd02294a154891a851121703459f43c8eb398fe2065f1032a9ad524cc83bac2ee6675abc49cfecb1d703319168d))
(br 121
(k 7 12 0x2de062d622234e12dc5491a29d6f0344656444a0c0e162d42be8a5aa34a575a0c1aa774691143aec528992dd061b4b744843c5dcccf2a5274b5131506066d438889113ca94d5409332068895e810a12be12948a1a09b51a9b141b392987878a9431e16b58888aa345aa6484a66d5578772a48aa268486d98bbd427b)
(br 91
(k 5 7 0x13344c2da1e29cda43c731e48ea12396626d4dc0c2343ba960240e1eeb)
(br 133
(k 6 9 0x65906a51e317266a0941a2a2a44463a82cb52b8422e02444a15d90623a7b22c45a0c36916bb9188378a6465a0640cf18095a12b99c4436b2d034188d1f46d08199c4436b2d7687)
(k 7 11 0x878ad404e5658469dd761b4b543d3323a809cacb14a1b532bb3dc4c6584c6970143d3703057a0c2d53243c83529edd60aa0aa31a0d6a990e13bcf61c2791b49d1850ea565857142a71dc3b9bc41d96875dc8c348c60992aa89a468dababc91a664ccc7115d88a87b98c18e4e835aa644d90e24f47106f7246bb31a941be66176639387ccae8a8aa359717)))))
(br 120
(br 97
(k 7 12 0x1eceaa91e6959dc8b045a0c2672b4bbcc45ab4fa1464bd2b548eb5151556a2cea22c518ff0b3ad2b075cae6a5d4eaf47ba0e9388b508839ee8b3e8e51ee41cf7459d42567f3aaf485a0e8724e7ba0e49dd6634eb2c0bd4ec9dd6146394ff318985a88f75a74a91fe56e714a3cc3b952a524eb54485193a54c94515524ea94fb11)
(br 101
(k 7 10 0x1b4970e522dc27b0755193a26a93a8c4d5d69d12751ab57a44c98a5e544f795a6c1fc9d75c9d32e72ac9585e9f44d87baf5467523e97a5699a292f06db1a272b8a851aac871ee4e25c1ee4e83d444c52a8a9e45e8bd43a7455bde670b)
(k 7 12 0x136e72233311647d315ac70cbce73d8af39d361ed175dc4c518a357849d46957389aa2a1e662a35e9331ce0eb6349d7aa363c2c93a3e5b85ecce161069973bac4ba2a42ce55781e617151335161697216709ed7a2dc57b844454a2833327f1f4ad56a96b885a94859d61c223d532b3daf58ef3)))
(br 132
(br 80
(k 5 9 0x559b4611d69d2ed2a5d22e758b789a460f695798a516e54a55874d1313694a99)
(br 128
(k 6 9 0x3ac3d9367595e4bc52b0d9645cabcc4eb73c4cf32564ae6a4fe3a394a50b79fb56521173f2245055f95996a5a5c6a9325ba965f03)
(br 152
(k 6 9 0xf71315a4eb0c3d9de5bbcca098648cfe5bbac79935918992de5e2b587030559867f568c3081619fdca1ac9d25e919fd9213252c8d76cb1d63941b5321fc9b40b25463ac4cc8d76e7)
(br 160
(k 7 10 0x43a745e956950aa4a92b48dca810b72962679a3e21e6b977133ce5e2f42957aa991d34798892557a254896187f528952248b558a5073bad073f9de612a502ad123519233cd5e48dce2ae8b1164d96e6d16ea318645936559fe06d5)
(k 7 11 0x993546a8e735533550cba68a3255aa1ecf9354e74c9446a9e436923a1a5213677a5c8b4ae8a1e440e0e919d65515e659ce40daa6d9a9371371ce65c8cfe4a439e27271465d8a52b4ff2330da44b8659ce99354a355035b0e0673a34659ce40cf36a9e6a281)))))
(br 114
(br 112
(k 6 7 0x12e36bcc2ee464a44d8f67579abc6184bd05e71f14a4ce2610f330a394a83237788ba83330a5a8887a0c8e0ecb)
(k 7 12 0x79a6cef15641d3677a04184ea36a84918cb40ce719630e0673a06a21031d11f79d3e83291de4d89b6196e1464db24ab0a1a267f29a92a6dee24e99d35dec3659272dc95a069b739331564d96f2522679b55433110f6185288730ddecb99865c5cd539c73b0e264944c5864c56f291865bcbe0701))
(br 138
(br 112
(k 6 10 0xa1116cb125a0abc0833cd2a45a8d7a28c3aa94a8a54993248b658d73ccc9579841565dbcd0b3ad5e10f4ce4a95bcc799470b3ad7a51cef12ba6c2d9679)
(br 152
(k 6 9 0xad1865ba16c90f7368f24e90b56bcc75a164c8eb2ac8595b413090b3cc85ab4f2bd10ba099242d5a4c94126485ab4c2cb1925d95f1b5e64c9aaa1)
(k 7 10 0x1d685a47690f26a8a1c94d5c0ca445902206d5206c330818646af1379189995b2df351061b2ca14e8759ab03368cb3c88b3dc9b3bcc223eeb1d677c8c978cb2be4b0b7c9032bc26de68189b89925859e43a8daa10fe18679a75362048b1165e98f25859859341)))
(br 90
(br 136
(k 7 10 0x3dc3dd96759e75f25e91bbc438f632ceb246bb7384ea0d8727106132773a91a40873c0d230eb0b12375cfd8e7983490254a0cf361d1495a263ad13738eb919274ac1ed8f23858631a48ea568161834b0c4ad86810eb46b1de751)
(k 7 12 0x9918656903185ab411aaa115e30d9673d4473a1675842ce795bdd96504cb15ae713a6aa8586f92565d885bdc2755ac310b4e83fc8d0ba89ee996589930e06042e569ba2a7e2eceba8826e56637ba64859365db55cf3104add6c3568ef24f45093b9c73c2ee21e6c7ac984798989f317659cf514c8c315e73c2c57bcc9fc0dab01))
(br 84
(br 168
(k 7 11 0x41ceb20e758508eb28b0e07252942eb2324f0b24e9597591bad7a15a93badcef912b758eb57895badce3ae0701052ccd2724675c944bbcd7a3cd5ee11462ae664ccb742d2375852ccc99bade607b999d68d04dccceb419ae4cceb2ca5440aaa1fd1aa5618bd10b48e822ec9b28cf2a5083758f3297335da358f11)
(k 7 13 0x7cd04e11e67591d5052b011d62673f48c99a4eeb4a9331d73f266f752c444968242cf324e95a3eeb0798c33ce56bd08d61c7e7e1d51657d05c21d68d5a48f95a40e4b418088097679a34408bda09012ec75bcd1a551d64d97620c46bccbb9fa945189b4e9d62345))
(br 168
(k 7 9 0xf32ddd6bd2167990b818f342d7a246bb40c264bd41badcec7157819338b8a52f4a085931e468785880badcecb1ce49483b2c1d55a2dd0792c0c468d3114594132c75b9c1fc8328c4442ceaa14a850cc4f94457ac3)
(k 7 12 0x10b3ac3aa4692a56c324a0f34da166164d047992364861c2c41bad2b10b3aed2f3216c95e9416586490e5b88f619d5433115e3cceb8f8f30ea5293243c2c45ade0640ceb7388b47c75c0c2eb2b75b9d861032fa1cc325c2364aa51ceeb65c049fa46758618f35e90f0b2de8250879b0c91a6620e0679b1d1b11)))))))))
(br 120
(br 101
(br 131
(br 123
(k 5 6 0x1532cc49ea66325699b3c1344d98d2299b0c98a4e25c871bc4d90e1b49539aae570b)
(br 81
(k 5 7 0x9f0e5559873323e93c2c6197a18d561f53e27d0f23063c9e1673)
(br 74
(k 7 10 0x236759fc3cccc6b8638da661ec830de4198dd74728e0df1f15ea699aacb18839389ed4e3699b3c1ce3651c5e93f3575b9c58e5627a799384393d708c74c957593993d99c2ca0a6a1336d988889f67b23)
(k 7 10 0x11b49ceb48d3313eba9d44b8e733d36c51334f9234cd56e51ce4d4e55587f20ca3ccc4d4fb234fd2c1cb0bac81cb59b1cad4b4191b28a5a836a2c91276b32b618ab52e6608b37a3f631175f1160fe7d4fd2e4687))))
(br 86
(br 133
(k 6 9 0x264ab2665455995a1c44c3ed152ebd06f21ece21c9795a54939f221c796085151599d9d2e9f0954c97a254794f923438bd51b1c49d579192f55d2e4c5f277)
(k 7 11 0x2fd0d1b1823852f131464ce363ac3fa5c469c23852f2f89a7c18e8e4adeeab0878d84d90e45dadee11ac189b0c12ba8c4d2e47c2356a489433fc6df21473fc6d1f49dd6e70aba6ee72ae1f66f131474f932eb1ce4f5d64de268da887731c87157438bd51b9e8621ceb1e44f8ff131225157ae7938bb10e4bc4dc323))
(br 77
(k 7 10 0x950634a98673cdc678cf31a6661cbc21c438eb4ba559e212f912a51badcf1f2563e63e27c97236770f2c797c2c4f8c342cee2af0b22a608f72f43843c2cc34b885cc4eb73c4c10f2b26277858f905a98e62997391f4ccab89773cad564e45a8f93ac744b89748b958650d3314397cad9ef7)
(br 59
(k 7 10 0xc30bd51b9c33e6624ee795bdc4f4f7679863ac990cf4fd4cc37384bcccc397c6c1fea270a4e304a325d8627cc109d709ec97978a312ba8a5c4951ab33adcf131279e89113ee535e5e1472f2a2a98a3adc9dce28dd651473aaf4326e4aeaf5138427cff2789c8c5bcde4e44b9ee57d165e3e489a5d23ab8a327cabc8c4e913579ee4f0b)
(br 149
(br 41
(k 6 9 0x25c9f0cf4b897559e4a39ce2849f276168708718abd4b9592848a92e7d4fc4c4e8e742d2e23556f71374f92e3990e33e4e898e733dd695)
(br 32
(k 7 9 0x7ba34919233e50e7ba443a8b362859c4c60c04eb46a7c738c51d50e39c873de8639dd62265716a72b9c3d99e873deb2a125e1fca0a6e73a3e2624ecf7b91533cabc8d0e9d19e559663e441b3c89aceb22ac7349c67a1e8617641b3cafa464968e2449d2ce7f9aa7dd695)
(k 6 10 0x975e93a25c42ce74892ee555885a0d2735c9196731906eb4f9e4264b33f90b1324eb9d1e0fb372662c8e2454fad739d3e3150b4bc4c3792e25c46acdce25d276790b49d56f7)))
(k 7 11 0x46d1f598c11d7410c189d5d3e8d1864395e3e4b3558b324eeb4fa443a8bd22cb348976222759d491a26c54f8c172a847ca461ceb333e869c8cf3e523888cf24e9f75a5427d2f859371093d872a129f22d2f2f8986789f4bcbc70a6b471160fae14d53f378d9471c289cdc3eb5c4fb9c22e8e6bbae46156910cf9ca5467a2c488e73d99e60a7e4e53))))))
(br 115
(br 97
(k 7 11 0x147270d62f54643c8c0f731cdd3683c6c6792e236cf4d93f3949d358c71fc56ad4a918e5acfc16a7726d762a454ad59f1b24a41e6a9d246e543cac358fe5d4ad494ee256b34c4c626ca9122549314d87b26d46773a93148d0e4bd0f13b2b2b57b13)
(br 103
(k 6 11 0x26c4e9454d98ca2a1e638c7256a22766a5150f3dd36830a923a9b7bacc9583bcad075dc8c4aea6a189b27b075dc6c4493626c9aa0e5643d4749c319072b47d110e288c8e7aeb)
(br 99
(k 5 7 0xb3099518b35dc8c14a98d0d3615b1f2629b51c2c1cc8ba0cb348d2aeb)
(k 7 11 0x4ad1722292a631317a579135bbac9188324a955281de9f233ac75a0e6313683c5d1a50d2b28707098d2e0f2343aec0f74b4ac92a2eeb4a8a594a46c5cbd7b88912e729ef2b89acc4a89712331899270f6b712e396629b12a5e9354c62e41d234c4eb0b5180f34f919dc7ca6c4f87521d4e4c88dbe5372b043d0e3695898d2d3d91c1d76c9))))
(br 94
(br 97
(k 7 10 0x15a6b0919e9468f0917bacc4790e166919e83da1cf723685a5ca625c3d9d428de6a53b848c5445a955b1312e2441552257122285167731cd626e5714a7718a97898971564ba443d99e25d8aa926a8aa750f2b11643c459d545549354e92b42d221454d6eb235181dc6f48c6def07)
(br 117
(k 6 10 0x41a7c5696e41d3e9522e878a3255e615e53c2c48adc4a8a32bcb348bce7a16651c5e0e2cc3c87979a9e56c523e1069727e5613e0aaa73ca2c314f2970ee41a567acf)
(br 89
(k 5 9 0x22c0e63fc6d2b4f9e695077798551c53e3da444592a4adeecf)
(br 121
(k 6 11 0x8b1ec45cf74792eab098b8626a307d4b93a43d163c8ad51a9c47c41c4d2e116ad8aadc2f895a2c3ba8d4a0f2a73db14919234bd0b5687ba788b29e7918a70a5656c711625e7ba788b29f1b3ba56cf)
(k 7 10 0x9f2470f2b44b94b14e8b918773db24a784bce4ee247470f24ba449f8394f22a91d0c98c4c9394b989279ac1c9ca8b1f6488fab44c4f30763c2c8f923a789723f0b48d5a21cf725c3590e7ba442a9c295958a322a912560eab)))))
(br 136
(br 97
(br 90
(k 6 10 0x10f3f3dd1b1133ce7e7b84f8fe3bbdc878db1443a4621e5610f1b48c898cf48d0743cace22ac91a1c8988795bcd1b5125e24687123439de26838a7ab28795c2c20c9f4ac77a598f27)
(k 7 10 0xab1ee89a349794554626266f37b9131d72753483d147b947513e9331d72710e79d2d3b250d24ac9b3688327cd7319457991335cf35188322507296799dc9ba6697a6deea514a4689b294a13683dcdaa52851621cf744c43cad2e35cf35187b98c83a3645a1c5091222cf63dd66f34886d24495b3c6ba562ed2b35cba46cda8726e9988395bcd52c5))
(br 103
(k 5 8 0x4ac5aa662d5671b48c9584fcac70c7e7aeb09fa671d16e62ce52a2dc5092ac59e91d46deef3)
(br 107
(k 7 13 0x27e5627cb78dacc70a2e1ec4f6a28da1e46bb11795a46245332d636ab22e2564cc774ae2e4f647512475f18f274f91f24e99c1d3d559274cd6eeb26624636298255d73f4e5333b899d0462ce51227d5f11b3ad2ab711b4cd2ae113ec59e846acca716a3c8b69f0a52551a9715270aae56f3)
(br 99
(k 5 6 0x1231334d9470b16e4f89b5287b2dc95a7d2aeb26e52e9e294aca1c5667e75a5656f3)
(br 98
(k 7 10 0x9ccbd334ac99a571314a4fa26a322e5b92b48ca69c31b23695c5d3eb31174691342d170a6ab32b36a1d4a25645e2683d2c83a9e89c8d3ebb0da4f545468bb0f721cda45a9ca3528b326685a8c8d8c199a6c89a2d6e515134cc52e9e5143d9175189c8c2845b244a9a7cac998a721d135ac6d3ef3)
(k 7 11 0x1d69f25ebb226f31f44696e11746aec26d1b1304aea2a0a3626eb4f8eb10e7d3dd57251134d8ab3ad0644c3fa6d3e2368fa6e3ae56a77992b11795a0e792564dcbc4bd36f7043a6cda48d2f45cf33bc4d76a51d659956798759b47590b7986b4d9a53eb5))))))
(br 143
(br 85
(k 6 10 0x1f4b5494ad112384b73589cc1c9a25d369527a7b941295521e6f759b042d4971d6af4ab3c918b72a5e64ad3d2256620e9e89a9c49995d643dce34116f39268a91238393944a555ed7)
(br 89
(k 6 8 0x89a96e126449539528d74cc5c3dcd74c94af3141609ae314a0b5e36077a0c6c47446d05829b79adc95a7acf)
(k 7 11 0x2b4a299f2b1823068a9fc2c3b855cf32b1dd4e139aba8a77579ec306161dde65787b63895a0c4187b2354e4bcf59eeb087609138b8c53056e4e4438729b56ec128a89b249cb1e1629452bac2552e8ab245296ec17983d93335117468f7394f4ac91a1333b96e4ba563a4e4a2d665ef367a6c505251d7395288aadc5bbcc4cbadae29448e8ae56392f45c62c8c3d9154dbcc638af274ee72c2d92a3)))
(br 87
(br 137
(k 6 10 0xf659936505129f1125696a26c7928277468759e68d5b8e5136b54cb04245163d966519d649d323ad6ed72164d885a8c42de68b1164fa6d1226d2e25ec52dc9b04dcbd330b07785bccf6c9)
(k 7 11 0x35c28d4733d560c548d2d455dc1c45cf74da0e3ddae50c6bc8d7626435d2a7ba7c5ab3d671b09ba7845451a25163bb2426cab54916c1a19271472383c2c85a461ef1b0ee7b92e3dc9767cbd360cf4192f2f46c45c8d4e1ef1b48d6652c458e13dcbc3d8a955c8c4a94e2cdef1b6bbcc09fb99dc51c1c9b8c535e97258b88599f3919f3528e859477993767cf63629c7719f372969eb5e46eb))
(br 97
(k 7 11 0x8f1e64fc4cb30b89e71362cf4459225d9234dd8a176f7529dc22af37ba16122f78d87b29515496269b13e274c5489770725e43cf741e4a2168f21677217079393d1dd07918831ac7b1833d12e25f0b52cbb4f94c21c9797a6c918bb9792f929de2615c609dc3bcbc294b53b92f1320e8794725d221c4c15aa1e5773)
(br 103
(k 6 10 0x4cd2311a1bcab20e7ba0e5627b0799a46bb12322e83cad2a2124dcadeeb32461de564ad239ebac459662ec9f2ce9e48c9b87ba7c6c91bacee26f1b22b2f4d8eb12e598f721c974dd5e56f3)
(k 7 11 0x798f6bb10b51a1c53497a2e79c9576a51312947b7989b0e645e472b25e919ee8bc4d075da7c898a3799d649536b722627c89addd62941dd0744d3f171ee1f5ca995d8991ef17599514d453d134f87d7289f5acf452841a7d8a1dd6e314a54dcc5e64ac3cc1d3d28a92a629983fd4d1795bdd56c1)))))))))
(br 115
(br 132
(br 106
(k 7 10 0x15295152a30ee83aec41d561074c4c6914bd371b12f28d6616683ca483c6d370307b1663dcd464cc41d4b7358f7415193514a59d04369ca1ed23314dc4c8f92a48c2b452cea9ba0c7d4650c52d23354c44895f4493656d0626eb)
(br 101
(k 7 11 0x64a8cea4e9412a279529dc52ab42ed462ed224e8eb33d5a41c14707489d49d0f2ad38cd4518751b44e9ec1e4e2a53b8cf56c9c2849f3a9ca3e45d93eeb4a89f246e51329513e48c51519d4ee46d23838c319f130759a9074dea32324613f1b9abac0f275255d743569fc54e2e8f829487171d6245f31fa19451b47f2453d1f250cbe362947b8ff3113eeb33e269b)
(br 97
(k 7 13 0x6d25ceb4a9422a4a13b931226cf4d83aa8c75a560e5148092f50cf448867c4d0750cd6ea5d0a313651542a9274518519d6a154907224b348dd4ea3dc2ae82a3528a522452cf498a6dca710a3294e54488d146a59e91b4da0f39081aa89d648a94687f2027584495686a30c63a90e9d20e75912a9a0922ad)
(k 7 10 0x20e7b2964d52e49d35919274d4f713131147078184a531afa6a9789a6c9194348e0ebb17626e068d9d6c717697a462ce064dd1f7589d2a448e8a9abac20345978319e4469025529e43e5e7b9aa6e26cf))))
(br 114
(br 152
(k 7 11 0xc332cbb14b2ed9261996a322630e5630c83aec56b2caba19fc30d565d855cac772b597270c331e56b709ca5c9f65891a0e9f5d89761b1445c50d966abde561ab5722f438985ab0c8990e94b260618af741c55c7418def5f1437bc5e369b)
(k 7 10 0x85d6c47d47070cb28e0e9192b15e51c8c4a90b47d2351c1cea30c83a6d0f4113f0c7979eeb395897038b0ea2b3898bb28e460d530ceeb32ac30cc559cac9b81ca416a93b0c4bdfeb3959254ac65c9e1635497a56c38192f49c97d143550f59ca62701))
(br 90
(br 156
(k 7 11 0xa727cc32cc6195e8d937031862cc9b81cbc858ab2ec27ce6eb09b3b8eb31b2ea62ac539361ce0ebb09f3989b31bac3ad36cba1853cacab12b758ab98a6e0679107658ab27e6787785a0ebb19ecba18b492f98a0e9b81881a7483c6d8687098d0d5b27f1f859270773ac7dd6093d6d074c4eb0b6489b47c47dd6a1c1d861273bc2ceb1023bc1d96a3)
(br 168
(k 7 13 0x12b44c65a5689c9c3c907438ad4aa271b22eafa3a2cc59b3c3b89b18cb395b2d3233cc3568bb28daaf7089b3c4cbae563ac5d9d661cac439466389928ceecb03d9dd9667c4e4f0104dca1cadeecb4c85d9d6cf0ee3f90e7bb2c3dc878da461fc34a1e56c356be420ec343856a0ec332d46898ad15b130cf5d83bab410eb1be4c6996588d33c9959cadef29236918659de4e49c61c6e5711)
(br 162
(k 7 10 0x2b428cf74cbe49f8ad21e364bd170ee2acb3958914da648ba86ad7bcc419681a1d130ee4d996a34c865a5c89b3c2348135bad5b010bb62a161eeb330c25c8762a4ecba587719675186918f8876392f3ac48bdc5493148c6d3711)
(br 174
(k 7 11 0x2b4d5488d550ca4236f9a19522a44be068da6dab41089ca41e67aa0cae1e2272927e505d72b818eb32d1393c0481a7e8d8cb49c27d2b59976c526dee1223ac6c7b848b2e3646d37431466187f21ca365c9d5a26c5d947276acc446c4c4cb4dc4c26e072baf8cb4ae4f11)
(k 7 11 0x2164dc0c3a9ab1b0ad9aa82f91137b91332e4e41c9b226598ee838914db5455936ad81ca44a60632d1393c044da4e3150b9f8ad40ca58ad659371342dee2ec83a7acb0f648a6c5d8bb27d36d5136318afa6ca73aab63731)))))
(br 84
(br 136
(k 7 11 0x46c89b3c52b0cd52268390744e529390346d139b8b313648b545d9664db3c628953fb0c6785d9e5aaeb0f245ccf4ab1e57511d640d9e33cc3528876280ea29d3d5b51c2c4d8a359c0c47d46eb6ace40eaa323e87638bb26c87137136789b1371321d8b45)
(k 7 11 0x22751083a1ca33dd867509593713a88799cb14469033de825088728cf7a8b548d8bb2cc3de367596751678a150446d0e7b86790e289225d2b52b5161be48992b474c5a88eb40c81a4ec312b81a26cf26a94b16ea40ceb1d6c31865d93575b3d5a146a525675b0c40e5ecf10e2eceb3cb167301))
(br 78
(br 156
(k 6 9 0x40c26e16a30b795acc41c83c2d46283075db24cf12b18e9b5299e598a383b2c56ccf959365d90743907518b326deec3)
(k 7 11 0x2b442cf7251366484db25861c42cd9e26d8725508eb2369ba0be497a4e95859937030c93b86345d36a32168198687928659dc64cad3232ceb56c042343ad1ac733cee8386199e89cdd2f4dc4440d3641c839d66365863a6c48e4ecb11b4da0ec3438b3256c3186f91232cd8e6785b8513fcac9b41d87114a92313683b0c2b64ecb51875cac75a6cad17a59b0c94b3e2751))
(br 156
(k 7 12 0x314d52ac83aec6abaccb176659071772b47c8fd0dd663135314d54dc0c27f2b18b075d8ad41d968191b61a1c4fd8659a3626a62ace072f0cb2f4f257a6a41c9b2bcea47d0713683c0c83b0c599d642e0ecb2a823f4f26cda1e4553bc2ca1a3eeb6aa8c4b92b5988926cb332e4a1369f9b44da2461a5cb36286d46c5193628cef0b1564dc0daaf7)
(k 7 10 0x30cc5206444f9504c95187b25cb3899543e592af18a55996618c5ac89b09b65be65e4c6271b0659361368fa358ab3888c30eac92561bcee1dd66444994db166222e9b0c34dc6c26d432a28d65cadf2f7)))))))
(br 100
(br 132
(br 80
(k 7 11 0x913d99e41dde1dd3628298add2a5154119645cc34b94b32c949ed466d629744d92f779ca0ee83bbc89add2b4d0da51a2a28c913a92b1165313f071dc798f3619961ed466d628f32264392351cc428de741729c497879a272f9e86d9aa5228e6299)
(br 101
(k 7 13 0x25ccf48c6d2867f13591a8c369394d60e26a9f30d2e20f2b44c9ac8cf67ca448b8ad07b3f99e9b979ee2b49b89867a5f5746c45e7a45e5e7bd0c4b99f13af96f1f2ab0da1b4c548b0c62bfc21cc34b8f72fa592f1335725e25f85519dd0728aad91cc491907a586d1ec388fe979791f4bc41c8761a5f1b48ede3e4244713b9b6874113244c4ccbcf622644e2f353152e4d4753159f01)
(br 129
(k 7 13 0x123519566b0f667956831864f9562acc716751e628a99eb74192f234629ec9c91321c9155ce28b2ad4f2b1061c54e3bc6a9c44a906538d7014b99ead0a336862a8cc34b847d8a7796f4b3d92f50d3748c98c4d160f6f318b2331c3dadcc3116cf959dc558ab51c1c948d5978c50ea629327b9884ccc41855a1d4e212e81245ab418aa0e9b)
(k 7 10 0x9733c91aac2dc5b9ec4ba2a9b89a8c25c9d286a3a083ba56978096f07736d0c3bb5522c32964893d558bb28e465051548c9196e629ec4bcf667aec45d2e3d99e9b8995712f170812466b1b07b3b9134598a4dcbc4588d314ef2379abc288c52dd2e1aca71dcf6244246ea56c8d561232b4bd4122695891628a7c6d2f779ede6bd))))
(br 114
(br 152
(k 7 10 0x28c41d33488da52ca391aac4f9337f9565369691aec3d90e558775d89125d6e4d89b51bcc5b94e14ef31de3854f4b448c3146619294ad6f4b1464ac7b53bccee1de70aae0e50c9bd651309f2dea67fa8f4b4dc0c558ab2469777855bde5630c9d25e91a2ea327cee25ca30b5245de7088728cfeab24e43a7e0e087a3c0d1313355a8f0745d36cb)
(br 160
(k 7 13 0x3cc8728c99abc8da0ecb25e2764b030f346e3e10651c2c91aee9e42d033b90b142bb8391f25c47d3379a17150e185c1d3648c4b8ee9e89521ca383b85976f2569c88da6c2ae170792d6431c77878af40d1f2167f8c7206b74aa6e2a0e185a8c91aec81942ab83d0c26d861def3578ef4ac5192e7741c8aa0e9b8184d95e519d542d5)
(k 6 13 0x57a248fa5c859ff070f640ccb618f318679c7c4fd430c5519865bd2cee95937030be3d92ecb48ca49793f958b4a667a49d2b0af79cbe9a32e4a26c9192f79abccb1434493638c0e52e1)))
(br 138
(br 112
(k 7 10 0x5a49d196790f340e5e29a8b276272920e1e536266f325444895275372f44c7620685a8c4d89d2bc8b44cbc4d8aba2d1313a1d0424895a0e9920665924da26428d5e10699819969d308af12b1569595ca7a567b79af44da0ecb08d38c0cf359)
(br 152
(k 6 9 0x4aa7416e9114e5b9e5e615a0bf4383c2d1351af489871a1913568a1aae0e0f69141cad1c5361eeab2269b9bc0c4d95a09f3cab42068bd9d2a89a6e6ecb)
(br 160
(br 137
(k 6 7 0x16f25176519c48194257b54a18a31aa915ba1689236858af14f034589765ab48d93a458972dd5e9b)
(k 7 10 0xcb09b5bc0c9994f8fbcc50e4b0b14e8f9ae29d1f0bd85b5ccb5690b40cf3206658f357bfd363cc4dc0c7983ca6e06d51360439e53703b4d0e9f2f02560eab23e65b0e3623e8915612f4fafa6c4d55661c1e0615b350892b63eb726de631c6f2dc81bcc92aae17591e647d6e53d2f8590330d0753e86f7))
(k 6 10 0x95d34d50aa32ce26aca42f503a190b6ba3e47d3640cf795a0f3909d4d830ebe87caeb21ee713541b4e26ae0652a1))))
(br 90
(br 101
(k 7 11 0x41e4e819ee813e441c978d9ee41cef46d43a689712f031564b90f1b56d041e49d938ad81848a1c798d89924ead7b89d46c48bde8a1534bd0b3ba0ef71433f936adb4cc44c4cf4c843a043c9dd5b01107a584aa5c5590e4ac1d22236972cf07a0881a16b19e44da969d46e6339)
(k 7 11 0x3e4798f746d87411e7010770c33bab603450a0a8e164fd07618a692e9fd05e7390a39c88587b79ce4f94890b2168da6c85848b5636ab15a21d1377bce8213f3e5470b3cc559371b80abc3552228c9fa0e919c8a7a573f41c28cab9fa0e712dea1ab427c976193f44d4610e7bbbd564db56820c542d463bd573f33e0222683d2c89a0e77b0c10e7b9c4ad53a0e2650777aac4a93a1c5393c8758da6e6303))
(br 78
(br 156
(k 6 9 0x2bd032a92a892073f09f42cc39ac1c564f628c81a5457a06554490b187358390720e9b24a5e9073ac2c216a321e0f4330d0479a0626d9632d0319681d6485d2e4b31)
(k 7 11 0x1812f426cba92a849385ebcd0319ecb47e5e4fc8795b8453525a590317a81caccb97a2648d1f2468fa8c8fcbcf7b792b1e632dc2ad1f325acd042f4cb40e962f4cb27f03978a132d0389895a270332def3113f818976591f32c9fc0cd632c61a06659d50e2171f32c9fc0d4621616e859dcf67515e2de066584bab54d3b9562701))
(br 156
(br 131
(k 6 7 0x186870c342ceaa310e42c85af54725216618a35e89b8185dc947565a5481996146cb8b8a5a8e1640c7bb2d86c5)
(k 7 12 0x18a4dbcc3549b15ec57988d9eef330c79abc858f72bde6bdada2456caa1e681996793dc819971b4a8c322ecb40d8a1dc79abc4dc0daa972163cd5e3cc3bb0e3e47e06254c5958819de8590b3cd8a6aa2447e160d51b5471f2bde681d3c6acae833f0d78590b79862cf462cac62a6d9646c3abdd2509f2dcc3a59e64db160731))
(k 6 9 0x2068b2271b2bd3f3dc3a98b4d11640e7e40c45c872f92ecb8d9ef310ea48c4dc6c26e4b0b578873dca35e88babc4f90f1b12b3abdd96f9)))))))
(br 135
(br 129
(br 112
(k 6 10 0xad514142a3a28839ec9b20ec32564d626cfa8a741294d517076784acf64da758f1525261b9430c792572f13661c4eaa14e4d9e494a3a20c799ac4ea20f2e51064dcbc5296e61c4e82c1)
(k 7 12 0x1e60be97106570b6a755d2c79986a0a8e7fa1c95cbc3053622c3d99e5bbac20eeb6a8eb0ff53d2d82ab0f625ca7558c51d6c15ba6cf226c51ea30719eff4390720f1d3fceb51826d82ff1aa22c9b60adc1ec9b13aa15b84cd36c14392ec32a2cf89ca44f96e44cb7628e56a84da26a525e4be26b3618c3053cd4f2ab0c32de531360844d6ec1256c37591f25f2b15195c4d9f01))
(br 94
(k 7 10 0xeb2a2a9274619d689c544e8c328250a7428d8691a2830e82a8a54a38abe45198630e8a051c1e8ac34e8ab20ea311322d2b619d69d1e62ae111328c89a4448d4689d44a226a9126a62d44f214697a27451d63ae7256cd42cc83b0cf33ae72c5a08ef27a51626cf1467585d61b154309)
(br 143
(br 97
(br 80
(k 5 9 0x254873e6baa92d48389595945455369d10ec110729a9b4ae5220f45294953168309)
(k 7 12 0x9ea9b0921252d2b94b9414ac19e8c712ab344883569093949110ec14d8c120260a5c9b550e1549224e891253018482ccf6405371360a3410ec1949f24a602b51093967a2cc25566639df0910ec1448ef20d5a2a42969b0912ee506d43b05362baa92d44384dd352f0925625d36e53049a2d43d9d621d134da748089770b941cb6743b04d341))
(k 7 10 0x424849093dacc51bac13a77609461ed414ac5352984c4d66b72121e438506972269b75884c4d66cf2a61e5099191b425aa12a79678ef0ef91a1d82ab0773c82adaa679e49d1aae5226c1948a0b05c2f3))
(k 7 11 0xf30f2bb1465bbac91966137297983b8f6b32ec978b794a6e26c11e63cd563ad13518eb4ac94c4d66d51d69196627b2979b3c44d9e2a495aa29d6186099e59cac5b98220d9eeb0c133e6a2ec60a6e5f1312f898678b7a6a548795b0e0210e4d54d21d3ac31d68db3cc17c89916e43b041ec3baec1ee5e9b89b3c28aa6c4e5e9181d50ecf95b0e1373))))
(br 145
(br 137
(k 7 10 0x1e66bc542a495a74e550d442bc6baf4cb8aca42864f311513b94e6b8f3a29450eea1296b593c44758ad12b4fd5d965455222ceb2f4cb9a855d972b628b33ac1aaf33d8ad458770b6ad5d8679dc458c6244eead75abd1a27ca32ccbb0cf30eaa33de6729dc4dc77b98a7b28a7ba8c5abcad4309)
(br 158
(br 90
(k 6 9 0x2841dd97271827fc0c959661567928c545329506d608918d9ca876592f29d472c70781cc4659767592b216a741c32ceaefa5a3e2cc3aea2d728a0a735cd29fa8b148dbbde711)
(br 114
(k 6 9 0x3bcc581cc430e062947b65b842b435b04d581927075778ad3f9270eaef3ccc44c92a28cfa3cb8596ab141658bb20ecb10ec135662a1)
(k 7 11 0xa10a8a3596f91565091f30d1a22e43a358b1105ed44a17c881856c0d862f5af51708eb12b29e3a4ce0e6b9d75112e176c5508e121d1b4588aa41327d358f9558f23e4444cb7cd151a1744f8daa11174f96675a358a106ab0eebb20699a4ecb103b4a9ceb23e1e45a32cda47c36b2e8a87528f928488a064de669387727c5d93e8d759ac758eb889e5aac1)))
(br 151
(br 132
(k 6 9 0x65cc58a9a944791aa5e8bd5498b4111f608609aa35d5ef3a0a3415b53e6acf262a0b14e53b83f88b1445da658b3108760d0656a1)
(k 7 11 0xc332c2b48361abaa92d244c545692b116ad46b042b52ee51422cccb608d7354304b565a1cbda0be42b59630c52a74c11c2e58189d256c10bb3bb95422561e55acb19f035acc41dd2b354a90c332ddeb5ae8911c27789185d546597632cc3358bb32d0e8d0eea10a9a798e8fad68b11))
(br 165
(br 60
(k 7 11 0x4ad9681c1c29582196971966baac28e0e8772d045e8c14acef157078192b2b421cab6096a1c36972c1d973115e5ea3e2b59647c539ab2b81ca418e25ca775cad07a88bb25683a7ccb25677a0e3bb556a4ac49ea3070ef41ca7559075dd3d83111765e8bd6b84fcaca092b9ac1cad65881d44578ab8fd05ab09)
(br 81
(k 7 11 0x28241ea253e22a912232d021aa6bd3d0728907a0c2498907a0b94658ef35d075490735c2454156b2e1232dcaab0e5778a9275093969e21255a44bb21298b960ea11aa659432248fa86ad2af4f948cb1cb039889394f4f41e22b5)
(br 74
(k 6 9 0x512ab1115ae1186a1081d45c20bb2ae0f5188aa4658cb40e6253cef25683d4622b50ada09031aaa198b94354a22b479b56822a355153415591a4ac65c1d4309)
(k 7 11 0x1aef31aec30c5394a0a960e394a556b2c32cea32c718488f9d44257ad75485da5725206ad0b636a958220f0332dcaab222544e1197114e892d0430d5a92b8511548778bb83c451f24b0314a41e4acb6091f40e128d1e639472a955618b091824893a72c1d961234f4ad86a123e65a0632e6230c8db2df22a2545534f177074ae22b5))))
(k 6 9 0x2a4e5196ab1e461a8431ee25a8a2c1d422d4ad41ea2f927e939123fd5a186b583ca44fd33548a1a29453cd6b1108197a65aaca235543197353c84cb1451cbb83b0d4309)))))
(br 90
(br 165
(br 136
(br 97
(k 6 10 0x2367bb1421e3e18f1f3587ca7260a1d3621cef0b10644ca2a0e9e182913ba572709197a4eef21653c4acde36938f31e68789843bce5751)
(br 106
(k 7 12 0xbb22675c5c959de9390e1d644d66752264da9e9598ebe8ba7c29c519dcf62a2a32ed0f0b11a3dd121667ca34893584c5334da9e40e575d4e4da3dc7b9d68396751388875445190e7b96c4da0eaf3a875a6cef09fa8c1cf2ab)
(k 7 11 0x49d3eeb043c2d173ad3e9b22e799510d6ef4facc3188736842cdb0135853a0479bbc9f3caac5d8f35987b41c89b043da0ebb28c4c9133aa2eb322ea7a56f34fb145d89f7590b3ae065994f13e43cade6c70bb2629b4ad0e1d69b4ac4194689a1e2e5444aa6cef49d56cb)))
(br 101
(br 97
(k 6 10 0x11ba89ca3ae52711ae44d1b72a56136f79491f46d2b7cd347fa3e8d897a1e57390ee4b8910fe9b1ca777b83ba4436c044b936e543b04439ee1dc4e8fe87609d612a48bddf2ad)
(k 7 12 0x11a20d3620cc7171390c6f74dbfc319f24ad274e5fe4ac5da6e5e8720246d034ae627c8f640529252f910651d4c949f28712b26e528084dc75457c98e2e10e5198329404136637bcc45184adf2637bd4451ce5fe990ffa18878b84b982f740cb3949271073de569395f8d94457e3695d65439888ba564dce49390e3cb046092ead8091746c45cff95bddf2ab))
(br 129
(k 7 11 0x1ac874ac8f8ab1ae3b6712b9c8b34c8a52658e2b475ce5862276913542d063bcfc35a26b36a84add7394d4b4c7583010639d53e31d0e27e8d9ee9f30443b1d321e487558ad10ec116621d3677ce58731146638b326c9a93629c87a1aad82166f32adaa25644acc489424b8a943913519dc21d823065e9ca6d8729)
(k 7 11 0x12904faee6294a641ee89a7d66c10e55191b59b5493b0c899e60ab9c8a31ed33016b9132cc94bac4e5063dbcc3dd368392777aad8245d1b0a3858ef798c18991359c04f922679ca5aaaf09b2cc7cbae2e20c9ca6ca3858f9202d71f2c15580ee759ca524a58275c046a941569414a48760be5871f))))
(br 155
(br 123
(k 6 9 0x1570319e618c38395a23aab30d36cb09b1aaab0ad4db0e061869b49c30ccf56d0c7fd45972919e559861871b4ac56d0d96f923e30c9f4d8c526de613e9b0811d49f8dbcea311)
(br 137
(k 5 7 0xcb07b7f987032073109bb98eb57867bacaea8a9b8f84da7c8db0e07011367989b09f35bcea311)
(br 74
(k 6 9 0xc320ecb40c679d6508ad1e675987398f89f2ac4c4eb9cb0e07011562b4837598615b1b4548dd4596f90d733de64ac95bcd1b618ab1dec30c377bccbe46ea311)
(k 7 11 0x23e546226591159c6ceb1564a51161c0c8f9298188da2ec5236ef117629df450d78d846c6d675188bcc888cf2add62ad961df11798ab3fe067903c9829b79888a3e678f632c80c7ca2c44c6b33cc798d8659ec798c69f0c14d93ec31e63d931354c14f9e6072f))))
(br 85
(k 7 11 0x1864aeb33f0876a9af1b3dcc1216999073ce56254a71de8735cf78d90b1e68dbbe3f111464b8e543a0e1294c536839c5ee20e7923ea311f4aeb2873ddaa15ca70aed1cbe6b21c4d8ef6abdd83031d67b877c6c779371f41daa4cc77c6c88c2daeaf20e4a843c6c43caeb220f3323e83c6e7a46d1f4cc4d8e260cadeecb)
(br 97
(br 143
(k 7 12 0x514609d7390fe3b87b9dd4631cf74d8f93dce50d7394ee4495b3f0e54d95ac14396c8992a41d4630485cfc898f9acc6d0e7b9bc44c874e91322685a1d8242dca32dee8311b0e230a6d0e7b8f762a6a10f454e61697)
(k 7 9 0x12b21695a362267bc6d2ba68a7c6d330954bcade7112261829b9791b2cd131e6ef2d860cbceb46c83caebe2cc7292b2b1ef072bf134bc0c304e53b93346dae29a94cbd2e46ca383889b04e525eafa0f1b4389721c6f23699c1c99a5e7714797a66a1a6deecb))
(k 7 10 0x35ccb1761ee5da6c6bbbd9687039536c18192f4ad96ff18e658d731c1d51e4b906cba68c70de4b90630543a6b2d0f0b0eb3cd821d6c15784dcbcc1818959d75f1ee3ad829b31c35d4f95bce229f256446363de2646d2b8191b15f13137031034d97687978eb2bd037f84d9bc9709b5196c4bc0c8d9d61ee754dabc4da85e6d5)))))
(br 85
(br 160
(br 123
(k 7 13 0x11512a9289b3bd0747e2a913945eb5c84a2a42cef72b2c45426cd63fc951a1970711e65cac8ea6c42cda8352b0432e8a4e48da3f258a9cb5903fc454a728b341e4a8f857a068f9b44da3e81a94e560879a3699c44af2f5aea923e47de63049984db9662a10633bd37111af1f8d8a1958418d71f14f224d6ef13341c1c84cac8488d1b48960a6e06d5)
(br 81
(k 6 12 0x65c0c77915395970b0a140d528aa126b93365c1c75821d07548a93bcb76a8f36bcfc83abe72a2a2a40c6bbae131f)
(br 158
(k 7 9 0x40c4b90e83c6c889118db5c81b5441d330eb53c0c9986d81a1d4a15f1b40daac120e8190341e5630483a84bd2bccb8d8abd0ceb8fc24958af32e663541fd3383b2e362b48d96683b54474914ccf24cd1b11f4336b0606e5)
(br 165
(br 60
(k 6 10 0x83c2483b9424abd79a6672b5c35e36838a7a6cef213078185bc263ed50d62a88d1b50b3ac3595b039294320c29cdb034cc83a3eeb5290347cef26675c1daa0a74cd3629e564ce0f0332dcac1)
(k 7 11 0x19620ecba29d4d50bd40d1f3a9332f5ae46d036aaa43a94a20f036ac244acda1b64a2dc99a8427cd638a348fa066d6a895ccc8190332d066d52b044ac6ac1e063bd960ead550b949291f40caf6a881a3e8723e9706d8da0ed523ed754895a3e9111f6a9b61224a4ad076ac0c25e3683b2dca95))
(k 7 11 0x476062465640c48bce3f391254ae06e5206a1c5447d07354d754a2a1370341dcb3306b9862a40dca45465b94da47d2b2728ac2c4dc88a5d07619ab031aa659ca3552e5ba0e6bc6d220a1b2e2b0b15e3ce7f1f06abce7e839cb2b23e2a49fa0ee595c0c2bd0730945548af41d2220ec320ecb368cb72c6d0f59)))))
(br 123
(k 7 12 0x8da075115351e07311e6818f340cfa40dab0919632e6250b944551a3bc5128b1f2530344492a22a161841cfeb311a970f9a29cb590a9d462a4a5ca5165888942c33cc54613036aa4440cef56888c7465c9c61d44ef5291122acb40cf3468b30c695c9ca88c659a34569caef3e8f944488942c33cd036ab04354f920729a88a11479c8e594c0d82354818911fe3679d4622a9)
(br 74
(k 7 9 0x15a6bbac2a8f240d01284da47dd7090d581951236e1659071ab0357b948191f40e02545c233cd550840d1b289b53354622a922242484c7c425ab031866aaa3111f28491e4bb2ca247d1126288b2c4263e26b0981a22d53c925444cb3554291)
(k 7 11 0x103849822371118232cc188a368a551113691b2bd354242cd97454891b40d527513346d035491b3cd0360b544a60635542e505ec94a59ca127290709727cad9ac244bb959613ecb3ad0319681cd440cae3cc36c0d4ea502bca606e5608a147c9a85ba0c9b94c0d116a865c24c110380a227522284879c44cb40d82a510388911a8903aeb54304e165b967a79))))
(br 97
(k 7 11 0xc53885d1d6954bc2435a2a0ea4ad36121ab157ba448488b18b093584d97484d3425ccf4db14d589824622c5252aeb55ee4246aa9b5d4aaa440e8a84a2a09ba69d5158988b0ea9b7b87b12e4cceb7096f2b41d2a9d1aa11627cda451d697b54d62446d27d152949984f9ad22d5898911aaf327deec1)
(br 101
(k 6 9 0x12b4b95e25d370312b8498248909385cb1703fcae1226e2aff13a4cceb41888a74c107ba8c2656cf25e8a92b40e127292f6090926270ccc8897a70c0cf2394958cf4dc26269f)
(br 121
(k 7 12 0x15d1d70939472adc72b541d67bd45523ac948c597d5e12cf0539e4f75284a4da3c9dc41a7c849d68b06d3d916a72263cadd8a11a531ee8d9d67711b678d67b9293ca6c3c89b7bd44898b344ceb94a635d6a8b726dcac1)
(k 7 10 0x13e5bb04609ca8ab548493e446565149f28a62aa4b9c2602cf1821aa7b7f860a6d3e394d518a3ca26c15bc0c455135b93e7295d0ff8182ed7626c145498a26e56a909152f70a2aa49d3a93f1b1364ad3a12b0154c4d9eb31156a8d55994b4f5fe2270910394a2ad527a40626c15b93d27a8344d9eeb))))))))))))
(br 128
(br 115
(br 137
(br 114
(k 7 9 0x9926a94a62d512f9ea529a93598a8c4d5aa16a2d65a9962acc968439ed2b9782ea5cb312ec19a8a92b454b0652c312e306522ccc19a9274c52d133838791d583354f89ea5b0b52859a0f3d4a426cb35a84fb04fe25635b150b4b90b51cb532cb)
(br 129
(k 7 12 0x7b1acb735462a6a26a8799a5e19e3d9dc6ba58c133c3b8b5304cf4792c3151e7b135609ae56c30629aa60cecb627491304c53589928aa8b3c54aa29a98b3b0cf5498b4b3d89d12d5459ea915262ad4314d6c195acc5a9313f8d612f09274b5648a8aa4992a296c458a2d49ac25aa9b07b96a82514b5948492b66a2658a4b4579665bcbc2cd1a5bca415c6b46cd5824bc97891a1a0d9eeb)
(br 139
(k 6 9 0x26a408f14252b0b13151535131a2a6b0b84b542368a6286b84acca28970ca5153548b3c4c5454d54633d22d584a6c608b5274c19385192236d5485d1448cd612cb)
(br 149
(k 7 10 0x3c52d0bacd59eeb1e23ad224e885d14a2a5ac511e6285350cd582cb17e4b59e25b313153641c4399eb513156ccf5acb5869528a9a98a22351678c54d92909aa527b99c1c4d5453e942c1136cf61aa42d58a2648d608a908633ad49d27a9ab061e32c5ab04c5788b532c1326b5ab149a8d6c111154b3e5ab3)
(k 6 10 0x999ee0e0ee7b60b0c1ddd64b4ad4db3c4252d838d551899c1c49d33439274cceac16592757c48971609d5d6122cb24eeb67a7c608cf354c18781ec6b46b044d91ad5848b0b2ccf3065ab3)))))
(br 129
(br 149
(k 7 10 0xc12834526a55e52eb0b1599373b42c2a59e5658231cc54d87ca3d8612acf59860a9c41b3dd70f16a608a90c567b0c9ba78c12d4c514a1e4c75a98afd988bf2a4b706baf8b3a3b1c1fab594b0c1dc8f54b3dd7111510eeb55993624459a5ab51869d11ac1358b52a4a5b04d50b73b91ec31fa18b4b83a6cf21869d27e67ad418665234559e6a2fd1866798f2d4a818d3a8f07360aac98a6d7f1d)
(br 95
(k 6 9 0x4c9ac35cec9d86ba7c2c35b0c1b6121b5fa45dca548894cc1ad1a54925859b582ab1314cc418d72f888618d641a7494bf423506c192bac8ea4a4748ea8a92c5df24ddd68390912afd3944cad6629b)
(br 131
(k 6 11 0x67986325467b12da3a662a54b11d495fa4ed4396a559e2d50907f9aa4ae52528ebf5aa2a43696d54a1d82ab22228e52304c592bac52d0e315174956225472b54c53f858b154e9b)
(br 89
(k 6 12 0x4eceb0996291a6b28c9dac4758ee23a9daa49dbf4b628c953d8fd359259b9171571da1a243da5e9b93b39446ad5aa26a369ad82276fd11ab512aa967cf44dcd69b)
(k 7 10 0x87cf58267aac87bac354c1559d6212c13ad07370cf314488f242cda13e7975b064a1e436b044e89da056a36a8e3aa70f918ea58b8f925a31dfb31888356771d10e4951e508969e58aa52224bc6b8ebe4316221fb3b8ea1731a790b354c50992d58a42d8f3128a45d1d5a98ef912585bae869b)))))
(br 133
(br 81
(k 7 10 0x98a0ecb2a45141de733f8f996e51092d5022d4f112f094a89b27284c7c84afc98a6a4d53d7ea540db458fb95aa49c16b07296a24d4a584a049c9023ba1225ca5a2b9597170a54c53625c8b9caa522f316589922ea50898b87b4ccc57e26d2714572a6a8710e5f8d73f15a2657e54d4b4dcc63ec7)
(br 65
(k 6 9 0x12d2ecab0aca1d82304872ae6a9f0ea4a895b050e5faa49392743d3f9592a24a93a56ab0ee95b5493b2e7ae50cb728bb5652a054cad82ab20ebb09772b2e7a2a57f17)
(k 7 10 0xe520f2b45c8b90ec71ca4a87726e2ebb1257286b1528760aac5f82562e4fc1c8bafd761ac4394ca911e35b9441d2b72b54bf558874d460c5c3050ec7035b053e3050ee565ccc14acb639ca1173960ebb22e9b2ad2a12b2b0bb6a99717196c720e4c9176a9764ad56e55891726ac11aa9520e958bb6087765b967a73)))
(br 117
(br 143
(k 7 11 0x26a96b3c96b0c678792fd862fca39f8c34bca3186bf9aaa44e45493a60d142458ab125656122b132c5153a1632b96b0cc19aacc5992d1eccf28a7518aa2ca6561ecc344428e834cafc194c662ac6ba2fcb14a44b92d4db3e6ac717e4d5274fcbf5a849d06bf60935132b53065af9)
(k 6 9 0x2ec96b0c4aa6a9f12ab34243e4c75fa0e304b3254a90c74a962132c7254a95fc9e5711067a7e86162c5305662cc3065b437c8832a426576b308330d5279166b1135628756188367a56570f))
(br 101
(br 139
(k 7 11 0x47cbb24e7e9cc273512a2fd0a57ea6b09408fd72a8c9aa1228c4eac5fab30fd17e58c9ea62c5672b13a608a372852a7440d44e57e85994afd15752a6e12244a331c81176e593d0c10e9741d8a146815a8a520e52a05fa24e9f4e84393e8d315822949f20e21ca34f54afd315cb33)
(k 6 11 0xc73e52b4242c56626af90874fb966621c96be4e513ab395c1c2c65630460cb5f252c5190e4c884a06529ad6c628bf21cb195cc4f96395318cb317e1374b43cac9393b7ea9451a65cb1f))
(br 97
(k 7 14 0x5d831c7d570721e2752d3063e23ea983be4152519dc3ba1c638fb94153714d4988e57c9826b8fb1c60a6678895968a2d8c4e53626d0e2a4fd558a2bf6534b10e55ccc1e67296b3c9c8957e8fd969824a5cb310c196be63e27416a9b96be45157ea913323eb5968a38bba8c75fa958385923cb341c4465a4b56228aa943be4598a9438f24ab3e1f2b)
(br 93
(k 7 15 0x29428552c124e7ecc47c9ca4966a4d53d15a40d1462cc62f070639f25d419664cc9d962b318b1112a5f9fb1d8384d94c14528a98ccd82873b8f93044acc57e4c4f933d36631365f9f2838439dcbf609cc24f5f2e8e5131a8a8b073e4c13990733e728315113e39d153b7e86b2c672b38b81528d26cf20fe3b8f7512a72d4a94c7c9cc4e9823c87d50cc5438cf19e792752d4aa0c4693a6092a58ace1f2b)
(k 7 10 0x9d264b511f46b0446b142358226c8d5ab544695211a7b5ab3c47d179c85ab55fa3067a6b1fa4895245d1f27c96a656a6a8f14b4fd25ab704dbc662474ff96a658e23af11521ed3b5acb59e9509dcb446bc4e511f43ce6276f12367291628789ca9945d8eb1))))))))
(br 150
(br 149
(br 137
(br 91
(k 6 10 0x1e4304a53153e31566590bf2cd4aa9152324bf4e85f9928945842d17571864dccc2ce9b0f3aca798afd4b875d35113f4f295)
(br 103
(k 7 10 0xb327d42cd0bb26d2a43d3e7913521ec54fb04304255434d87aa4528419fceb26d2a1d6799a89529567548eb62a5c284eb2ec88b0d2a142bb548774dd071c3354453e21f532c28893337151afc1d66b5)
(k 7 12 0x18262aeccb11aa89fa9386719697628972ecf232cc570a7c5a8a12d60e3050f176b5598b565bfc93860d4d070ee43d9d575d9572ae9712ee565c2c41c85a5d2a12a9d2be9731911534abc2d0e3f4609d41024abf4c18ed7c56d5785a1c8594a25cb1629ca1fca7bf50f4ad36fa3f47ecc4adaae26afda8c1c9ab047eaae12a8f284c587d34f256c7296b312cdc2c3)))
(br 95
(br 133
(k 6 10 0x9b152ab262938cbb18a5224b5385524aa0c9f887b3aa3031566596a0ca3a96b67358b50b2a59892721d42e3107b1822d4247c1ea211727ad821ecf0fa69331fa70a2e8ec3)
(k 7 11 0x40ce32a63f511475c613b88cde0623c2ba861e8f898b2d3340e0eab15f47e06475c6b709d7c9d616a7ec74274794a8873856b11988afc0c2d49b0743d1e494a98a93869b0f13a5a95311508f90fd4bb9483a9aa92c24d5477e8eba6a563ec3))
(br 102
(br 85
(k 6 9 0x1d63b1b41d1f09a25c8b1ce7f0b2164390b8382da3e954b89b47d6f331024454d4e52a535ca0f2819289785c3c4d8659fd0b4090b26d2a1665b166cb4683a8f24d1f25996d52b5)
(k 7 11 0x973fc8732cb30c13ad07928656292e16a9b3ac5a8b562bfd6638ceb12f0b63a7c23e9718b0f40d3628e87abe62a6dd6234348afa54e5314a2224c69759adc28424f1141a7c41a6dd61529721e75a7dc607f5093e46ad566cf))
(br 88
(br 99
(k 6 9 0x29aa50eb30cb3315fe1be16f113a1867f42cb74ab2438c4ab0dfa38cb35b847b0c43b8e162cd8a97)
(k 7 11 0x27cb710338ceb4e95641c7721d76950f92cd3a4b89b0ee973e4ca0fd0cf5f36accf952824a72972ec558ab5d8494bbf423d2e25c872dd429d4a8f12ac8fa1e8590f7ea5dcac30c94f91a4e8a113e9d3289f0ce8b13e439e54acb1d66587b295073ad865983ca6c0f34f4e536478ff42c793bb0c318a24c91a40acd2ec5))
(br 158
(br 74
(k 5 9 0xf2bb2d42dcf987892c3e82494fda388792e872b6a3aae1688b0c51e362d4eb889534ee1ecf)
(br 67
(k 7 10 0x10b1824d8c333cc14f9432515627d822accf28a8790f50b0d527528e9d87191e5b286162068d27d9e0ef42e62973e596a50a12ecb2aae161565092f0b6590b43d86e504fb05565d842dde6d3959609b36a3c88a173105d54a8586b5)
(k 7 11 0x33c5b8ef3e5563e42229f759b59e06736aac234da19d16a16199427cab2dd8230ccf549d485986e50cfa38cf30e2230e16b51565b99e28e6d618a577851dd621eeb41dff251422ca941aca123d863ad2767ad53e29441d4a5ab0c43d4a5ab3d5206355b2c98b0dca79)))
(br 165
(br 67
(k 5 10 0x4cc831830313365a074717632e06cf3fc888778d816a631e4ba249827ed1e3ec3)
(k 7 10 0x8384ca0d8ebb0bb6290363a7c23e9712e9396d6aab0835d9117584bbae061525ac7566cf13e2d45d916a12acae28475abe67ad4ee33cc96391d18f1b0927ec7d2ec31962670731d7640ca9aec20e4e49e8e7fb2d3e3ac5d89f75a0c4bc0d9e2d43392ec110320d6acf11a4f88d5a92ecb5585a98e18eff3bc6d1d16a819d677c44638ee4bc7d8679))
(k 7 11 0x216b520e3b90f43aec75adc2168727d7627d66c50e32ed035a85dbfe1e43d1f75b3c5d899598a90c55a897549ec599771d678e30d28eacd6e05b41bace34f843b8e16c71429b87ea8485ad4de26a2d63e84a85062a4438bb83bf48390eb555851e071d0eb62a6a7ec7ca6c2d2e222f93aca8c1c152c7a7d361ec3)))))))
(br 127
(br 114
(k 7 12 0x4d94d305c70f19a6b9760b731d3743286d7618b725c3f96e70b5ccd4bd671b0ee31d361574320ca38384590699aaca688b55b0dae2ac9735c4f9074fd56cd116c171c2c284974f89741cb34c99a0f6a312e1c2a3142bba6a94b10b338d0ba69c29f16a43c3f8d697518a15da65ae12e5aacc43a945988719479285769f6084f8674d8f145cdcb08f1a6b5c770ae3f9c685a5d8713)
(br 124
(k 6 11 0xc14d9762d59625eb5305c71d0d726d8611e3b8cf4dd0c2dd9ab375c3c54cc350d36335662d4c7658cd83c6c2dcc74d85594c8328cc31424195725838c308361957256b996495c70b)
(k 7 10 0x83c2c628a12d577130bb89a16e323a758e12ee26b318641e1630ccf71883982c3176cf8984bd831d1d70f0d73d92e838b525c7960c4d3e075d0dc70f13683c4d673521e8d8eb42e860a961c6d0b6b85ac6d663ac51c2c85cd60e26a990874cad596c7)))
(br 61
(br 129
(br 85
(k 7 11 0x2169dd9ca79de324cb11d9db8ece32c9b8fa5c42d9626287778306173d718efa786510e891629b8fd1c8f9de19e60d1dc6b728e2b85aa55923bc9dcf583370b56494f16a548ef544f3476184ed529567c1c46d11a3a6e1d7114960e5ba16cd)
(br 75
(k 7 12 0x14a72adc4e8fa5a93b4ab243c870bad6226d6e07775c7d1323ea7a6d0751b1426ce3a387729e8fa6e5e1371f38e16c728e85836a6d29216778d63ba6472b865ecb070c7cee3845de9e9ba3f4b4d8709e472a1d96c303bd2dd652ca592fa9bae2647c97aa713658b52769544dc6cf)
(br 135
(k 5 8 0x29f0729ee31076199e5bc4c70c2c649866796eeb13633d673b)
(br 100
(k 6 11 0x53c5bcfc5b98f2f23f471962ddc64fc519172f3b96c28d8e899de225962176731cee0f2c74d8cf83d2c59e5e4bdc619f1da7a0e1d72f8f875cbccf2de26830ae38d1737)
(k 7 12 0x33c8718ab741c2a68a75a3f4710ea396e5b27a47d36186ef22289a3ecb28e9b4391359cee28acf83d2c21e5e858c5678e347e8e44d6e83a0c3855e4f96e4a454b85873710e83826e9f2f6390ba387731c65a1cb619e772268fa1ca789b8fb1c0574aacd9f07a58384ee47d0e47d8f2f222838958f90721e26cf0878fc2d064eca52bcc727c70b0e6eb5)))))
(br 119
(k 7 10 0x2c2c38f94f2ee1f330bf4bc51d4d3b27628ea6ab93815c9755d4e1ee32966685b9aeab254cda98e32ce5f1b19a18f554c4bb32e660651ac774bb14cd19abf5185f9d4ab28e874248dcc51d16e5f85b55cedc70b)
(br 114
(br 137
(k 7 11 0x284b525d3258cec535c225c31916799ab0c838871dcd7116a5c1ee67896a1dc93a7d3f418b8aa75747d3f4bc2c7093d56d3508771d9ea24fc419dcbf16435e16629fa22d3f709bc628a12fc97709fab1b487f12f3542c30ccb4b8d75fb86c32f)
(k 7 9 0xe31573b47cb398e25e9a9fb4549dc70f047d2ec3628ab30c50b8e4e2cc9e962c34bdc31b14663850aad9a0f163a8e3e49c4b89f41cbccd65866d4c27e4eb1aa6836b8b732c43a4ec70754f92755b344f92e55b5dc70b))
(br 124
(k 7 11 0x38cb18ab28cc393c7c71893b8e77070c72ee6635d3747dd70f20e16ab338e5e41cb3668719672f166cd5b8ab30c58b8e4f1b1566399a658c741ccb35c6bb34e625f453ac5dc9c32ecf3327f630b55f8ab66d4d0631c648ab4c59b0716a47e1ebf5184b97f3b1466393e5f9d418f474ed2e2957e8727e93aadc70b)
(br 99
(k 7 10 0x9b2ed07030e522a4fda699f5387b8c2657e8385fd8c4db3c4d52ec38fbac51dc616b4b61838586d723e9b19ab3a9c6c838bf6588f9633554ce612e9b1924bc1c3a8849546d4c9c2bf518a3a7e972fc8797e7521dc70b)
(k 7 14 0x8397f0b0e133d77130cf898bf2ae16e306299efd38626b3059e9f0761859c8b6199f0f71a1604bd9d37a68a1608a183875384eec31c64d976cf89833dc70f051c9e0e6bc2c60871a04c96786bd6cbb17675b3dc2384cb21ecf3045a8a341a1e8729e304ef274dc1ddd665a5c519c675b5e5f134f90f06199eb53b94b83c4d6735))))))
(br 160
(br 85
(br 102
(k 5 6 0x42c4a9d6254b759c0c2ce1ee5085a5465a692726e22f9)
(br 101
(k 6 10 0x7ca06778f920f030f2ef519d4778ef51a9449e168db941318f9028729e8fa5d078196621c40a8c47d0e6ba4e839e5deb5)
(k 7 11 0x1b4f93bc2070b3bcda40cf2951f212f0b38dde1e483a8c26d072ea5606b51662860e24f1120e93aa5f243dca49c4c4a5a3a0f0b778ef53c3e50e1952f1f28e99c1e06c313578851a54f20893590f4ccde3ca54378f2a511b47e664f4bf87946755489faa4b303cd4e3622616ef5a91b24f0b0734a8ea3cc3dcad7)))
(br 97
(br 114
(k 5 8 0x25cbf14a4bc2c2be9521d6a0f2c54f4b14bd2f1b14fa6a4b0f)
(k 7 14 0x6d52ac42ee1e8da545a91b4ad7449d0f7184dc7d0f998952d429a794a96b3141c43cbfa6a9616ef14a1d683c94f242c65bbd6a5852509ec1cba92a6c3ae3f0b14a57c875abbc53d1f44d6ae13684dc1c358e189acd521370716683a275f4ac0c47c4dac3135985193b1f7591f44c458cb43d465fa267523e85a268783cd44a92e2554242d7e0929525c8fa16bf07554a853a53d1f4456af9))
(br 91
(k 7 12 0x3bc5284bb8d3ac718ab303ca6e1671817e7551c2ce37784dd7c66cee0640d1318f1b20687ced669510319a5fc2d4631dc631c25e36cd59aa413671b2485b5c85afd3a3bc9b08785a369566be481866ace361aea528a9da5e16e5)
(br 79
(br 133
(k 6 10 0xef3953f1d60ee2d60ea36299620e9b38ccb638b56b9d481a262ec5aa8e9632cd744cb632cd7418779c76756e1e56d094c5134ba1c294f23bcda549cae1)
(k 7 10 0x1aee33ac8db2c32ce38d94f81b1c3ae1e40e36e12362cceb87a2624f1b44cc61d70f09b32d8f1b44ebe18f4f29f0f44e9a1631b43c5aa6a62c4dc3531d60976598f1181875acce3878b33e465967038d8e131465c0c1c76735dd635d664bcd6272f))
(k 7 11 0x11b236e344c136a36489b5f87ca6d8e394a53e5970310f7290f1971b7c9de0a383a4ac981cec548cb284af18ea30c736b85920a32fd8f534fc5f99651cec3695272b854a3149520e1752ee508f7c98e9db24638d71decb9d8e517e51bbc4799643d46c7a6a9426ca52a4a3778a572b84de12e4ac0ce505196d8e3bd0365a941b5de8193f5489772b850f0b)))))
(br 50
(br 129
(br 85
(k 7 9 0x3bcbf29e8fa66a3c1c7c95f51e0ecb08fbf52a384b73f4f2cf1073ae2233ceb0ff07a88878587ccdd1f5bb34305de10f0b5f8bf33466a853642c4ab3c4da16cd71947658671828719697359072dc6712a58a5c9a93f85907a3a1e3f83)
(br 97
(k 7 9 0x3bc62a6c1ad3e20e7529536216a30d69f2969b43ad4609464d8f933c4fb046593707439474dd0745a8485a0e46c8b898f94c485a843cb140fdfa608bb1f4d85d0c547d027929eb3a0e1fa818fa1d969711fa9abe2dd073a91123efd94885a5cf941d0ebf)
(br 103
(k 5 8 0x41a5d131422d4c73ad3e46d2ee312e83a2c25e8b509074f89aaa7131c2629139acbd2ecb)
(k 7 12 0x2946597e99060a6d7e26d8e10236ddc72a6ac1036a3496972228fbe5962fe7616a38d2ec723e3e4a597a8e28ab3cbd474bb2c59c7cd565e9fa3ebf85a1c4ba0e5198218283a1d9a12f75b8c41ca55aa6d8e51d0727a3853d0e152d3e5e54e269765a7c26cf2162977287191f4da5d8e04b96dc73b3ac4d9171360860a6ceb6690b27685a6c4abac85a2d7eb7))))
(br 119
(k 7 10 0xd755c6c469f246d1f9791b4f91b47d56cb25e4f96e49d0f55b8c5f8b74d8bb0874bb2cab29855b5cb996a10ecb4bcbccd3988719a9f2dc5faadc627c668eab70972fe3a84a644dac2888cd87a1c8faad470b23e284ab41c5dc3dc61371f1770f9988714b88a849ec3c708792769abf0d78f939a3aae16c3)
(br 99
(k 7 11 0x2eccb0c327c97aec97a6e1ee317e838c38fbac6188727c4da5ec35a8a998ccb38c4bd365b8e570b0d2f1b1c64d89b27c26d86875a843b8ccb47de219acb25e669cc8389921e3ea307726e3e254792c4e121daec3077205626694743b8d2e06f51a6471a1d7f0b)
(br 114
(k 7 11 0x1573b47c2adc70f1965b92f4f8cd35c3853ecb558a59e4b10c13ca5e9f0b59396e2ddae952625b98a70a5d871b0c119697978448cb4b8bb60cbd3e29a8926a4db04629c21e66a32c8b97a5d87131565b92e21cc32dc83aac5591f61a5ece28cbb2ae7e41c50932f902eb8586973b8e3157071324ed56d712e619c313458cb38d0720f27045d2c6f20e0e21c83609574fc519172f4bc4d3f0b)
(k 7 11 0x35d0793c2c859d6839c70f20e758d70f270b0c70b2d2e25c75ad4205fa79678b5186a125c7960c4c2aeb66b8ab7183bb0e3e14699b2c5599ee309b99b0e0e30c5f9aeb39164f8cf3bbae1e16ac32c416ec1718b565cbc2dd366590732d56cd8d8bb1164fb0c2fe2265ad427caba689f27eab88b3420d7e4fd0e38d072fd1641ccb4fb0616f9)))))
(br 171
(br 133
(br 124
(k 5 7 0x7310ec308d2d6e2891de30dae65cf4658b53248fa5d461467521d870713e4590e2d92ee3)
(br 114
(k 7 11 0x49c30d0ea9a7e3b89f9825b1bd3f13060c4d762269f6584cc1d46305c6a12265189b28d4a4f8c16191f20e9fc4d0eb514661c3c718b093345167448eec38f862a8c4393ecb29ac313e45a3f710cd51cfc589c232d324fd4e2697)
(k 7 10 0x16a4ba8ce3097838c13accb35ce324f074fcd427cc51324f9d66a47c9b41ce34a89913f41d467509b41d329564883aeccb26cc338d6a41ce32a626487519871f4bb1c4d9c630ca38388941d9232c9eaec70b0c8ea7c28c9b8f9bd6a12ab7062c2546990f251b852e2544db344ba8e1eef)))
(k 7 11 0x17e8b71b0c16ebf7cbac32c97a6d8626a7cb0dd71f1ca32df23ac88b8d3e1f2e36785d996f923ea1a673561c1c27c4bd363bd76c333dc62869f0cf4696ef975c3c5d84b8eeb7598c52f26918ab10c5519766592e2ee7f2f1165d9969f1c22a6bf18a97a69822ec8b1969797b0dcb13))
(br 129
(br 85
(k 6 12 0x51d3b53d8253df222285afe7e8710b7794753d964edc6970c34a9626697f3717e4d9c6b7147546764448897e9e75c1c5154f9a8cd20ec32c68f1f)
(k 7 11 0x8b1964f96e2a41dceac1618cb22d9ea1039a549b63843b2c9b5788916e95518e344d3745b240cba3b0c65b3d1e1368f18e6b4f844a0ec312f77a6a85b2c42e3e9b43ad431c44a16cb4386b38c9791ba3b2d3e26c3eb8d6e12a5091e62a3e9b1022e88943b2d862268fb2c9db8d9e9708fa6c9ab2c71cec9dc2d0e11f5f4a4839d47ca0e876190b27eeb4ed6ebf))
(br 119
(k 6 10 0xc12ec8d8ab8fb2c49d565b8ab2de7697b8c12abb22c93d6dc641e66c309928c9f146ab4b837ced1d8389930d8e18a6086d5ac44a6a770f0a3449371f438a1c2497d153b4fd6f0b)
(br 99
(k 5 8 0x32c56cbb87b8c25c9b30e3eeb043ad5f238ebb1b12f0bf9ac9d3fad90fa18a328aa5b0e3f0b)
(br 124
(k 6 8 0x38c318ef1f0a37189f6593361c1c6187775c3c186a125cee26ccb38d164bd3f1b17e21cb745866a1cb73b843d1451c9d3f0b)
(k 7 10 0x27ccf5dc4c8397e71c2c55877305076184d97713679071c70f12e93a0f0b19e315821dce3758cf3adc3134fcd45b889b14ab2dd622ece332cb79791b17665c4d3e46d1f14a2d5824d52f4bc4d8625c9796e44d2e9392783a7c1bc9717c83839c73f0c378942174994b9de16e5)))))))))))
(br 135
(br 129
(br 146
(k 7 12 0x26c40aac97aa685cf455d044399e4ac7b42cab1ca9b1f89f1ec4ab3caa4ac23e8760a6cbf0ab4a8ab58acc6093347d364cdfb0761d645198e2fd3a28cbf548b730cab59895b0c3f6a6afaae0e116873359f450afa6d860f250c1c2fe6ac15588715943b06174f0c12fd6e2ccbf61854adc5197ec39482fd8266d4d5616e53b359eeb)
(br 148
(br 114
(k 6 8 0x77b55465fa1c45a561ed3659adc3f4b72569dbbdaa66aac47d2b43860a6cf221c97899693e57ec3)
(k 7 12 0x2fca5a56971424d956cd1664d8fd1faa94397e444fd5544db1459b54549365566d8c7e89b2ae0e2ad9e758959c75d1564dbf6c60eb618a767ad44d956cdba9e45486aa6f69187070f2cf7ea2c3e536324cd3d8a2bacf92cd6e51495bf44da0f3961a7459952779361b4f918e4d8a944da539aa8619e461ad443ce66ac1))
(br 154
(k 6 10 0xeb10e385d63044cbae161e48397ec15591367c7c5998e14f3b438e3182a74f8f985883b5417f4f1df593cb05562cc43be4eb41d862cc832a245a54872a260c4c719aa7967cac6099f17)
(k 7 10 0x458c54d844acc9b2fce3aacbc5a9ab2b075b8ca29d737978708f2c31564da0e75d1d0b8f9073ae57392766698242c6199eeb0b37e99a2cdcab119a1b450a94b560a6e5e30c618c3589372f19a565830b0e5609ab3b0a8cbd3b2cb3e573d))))
(br 136
(br 149
(br 89
(k 5 8 0xb53f4629524e93d5a9fa9511a7eac45a892aad522ac9f4689550492a356e628a12d5facd)
(k 7 14 0x46d9a11e9f2a582ab2ec1f2b766850a3ecd558c731576759cc31536284c55d8cf75a0c6794a6a85da1c77952ab33460b543f952cf3e867a5467982d550b8c6a8795289d3f52a21c19f4b419de49552792c44685bd34f2953e8b50c1439a51e02dc573cce4fd4ad363e5358a21c2752a1a45a97c5a99c7954d44fd1d667d7542c3))
(k 7 13 0x13ee31fa0aaa6d4a5a9e6522550770b0c8f87992c2c9988fb0ce32ce375d0d725e9b8b1aaa7a336dab38d827cb3a2a346099a9b0a12368aa91572771c5c858c3157277193d27a58acce38dbbc29f2717e6bcbe162ccd749d1f7586baecc39994d163450a6c7d3659b3636f9))
(br 143
(k 7 11 0x5bb347c8b795a0d131f24ac66be59eeb1ca7589ab944d69a7cb1cef85a8c216a695da0a6a959587928ddeab1076b8d5589074ad9a276b1335134ad6e12995b351367acc41ece5f8c17c8bf26c85d9dca44c89163075996b10e9b05b4b91e384f62ba7ca6d0f1b135a69f30b6390b7784e8eb84d044382de9ae55fca42ace1588575f90733c839f29d394c143cd656c3)
(br 80
(br 157
(k 6 11 0x49c8b45d2b558792fc8ba5576530d533556758ef45d76731ca20f2b5dc4c7ca2ea3072cf6365148dcf65e28ccd948d5254b115667b3656b3)
(br 171
(k 7 9 0x85b8e2f3d0f945e7b27217350c35f87933d173bdc689ca445ce585c945d8bb3985dcbe261ec53a1c9f10e10f353db3dc645c60a7cb719acf598570a94b90ee3060a1e9b0b09b3c85338c9b43b3d872b)
(k 7 10 0x4ac49c132b397c6dca42e2e3ac67aec6a99a3345a9525d67accaf8b7a690e2a49b67b0e573d1d6384cf5d8b733d662dc8761895acd0b8b83d96e4facd0b72c94938cf19f2f8983053e7f95349c89c1d9ebb19eb31075d89518245a1c419367967b0e5630c7b1caf91761dec33cb061735)))
(k 7 11 0x8f3143066a72c4c39bac29c89a1e567793d11e43d0e2ebb1ca395162fcd78ba8c3556e16ec1272cd468959633578acc19f35396261cdd61bccf22e7ccbc5299e954cc41cf94399e7326b135d89ea52f939485c5d46132334c5589766f16a29d2f469ec18b2b46adc5aa2666b3d6677)))))
(br 120
(br 143
(k 7 11 0x4d59232616a32262af317999e9b2ac678b533d572b0f35f9465b9254d49fd045fb05563ac9abcd9ea916e4c425663095184d5330b6584ccd50b26a97b3dd6c714a5b8b72631789865c941392da45e626e2ec54d5624ecb733cc719e63a6d0718a4d51d67cad2ab30c131e160778394563c2d465990b217394d596e5)
(br 101
(k 7 13 0x12f989d6839824bc4c49e362ce592860f25099c6d0e5893189b14475fe142793fd332664cd0e518a14c4f3278381e60e1e5832785cd40fd92a6a62c1c2656a25d8b1395acc4960e49d1d7f84cc9e16c71363193e13e31aae4e0f34127c25e8ec313e51d868713f2f8d81ec979e89718a93a7e632f8992f4f49ea5f1b1073053e13f3d55c9e16e5)
(br 87
(k 6 11 0x35c9f18a44ce39ec6c9ea8b2712b1d1c679c940c54f99e958da26b31d69d8f393824e9567bce3a49e173524a38e1604fb067b2f89b945a96626b07858d72fde616660c762717)
(br 80
(k 7 12 0xe51c633cc179cd41833d95883b0c619074fb066a1569eb05cb0b12f0756192a5acac27d82e59e84f92b2b09b6093ee598c4c316563142de7697b05ca2a52b1525b89f2acb71c68760b967b1b04acf566536562c5ca3fc75a7c1b57e4edaeab33ca3a6ac383c9418a2dcc572d345a8bf5752a990b72ae9f898bb38c9b9785596ee55fb06620b371b5c1e69f3c90e5fb044bdc6cf9a8b31631b3ce4b17)
(k 7 11 0x1133142fd7651cd45f91d6784bb8c5faec6b992a38ba54518a36b8d75f8d75b8f338d9ea919e8e8958d86d28cb18b8c589acc5b85fa9471a16b760828dc71717659c6d136bb945f99e475254ac7188b6badc46ca5c752f799c6cf5491323a314bf85a8c5b97e33d3651b8c8391d898de2957ebb8b8a323646d8ab1183135982c5c7171ae2c57659c6c58c4c51c2dca77)))))
(br 100
(br 132
(br 129
(k 7 12 0x47d2b19e33e269fcbc3ae5e41e36156eb8fd041c65fd56762ae4ea54559327b1326a9b67e07f95a5541838c567c7444dd62be992b68a174a32658a41c97156519b5ab2906d44d1b45eaa5694552c8587726e9626e2622f0b5fd5533310a5c1ccf8e8e32fd3125ccf2aea5c1e2e19f4507b9fa0ea313e67bae2735)
(br 99
(k 3 4 0xa33ac3a877d352ac3)
(br 119
(k 6 8 0x32cc314265b8c3f54257bcc618a1718a5cd597072164bd964d49579832cab35255c69715e17ea124eaf79845d7ea17198622ca28bf52e6a9d25e71a5d966d)
(k 7 10 0x42d2712f33ceb5792f52d2765c4c1d6fd3286d62852e273512e36b15960ae3ba0e6d0f39891f4ba0f571428fbad2b2b1c65d86d5181b6aaa293185a8e3e4d44a98a9733cfd09f719563150b519b54233c519b4799cc0da4bcd55789a7d5e0fd13e409566a27d8a971facf28a09925dc75f1fa31d2e6a629b59717))))
(br 126
(br 154
(k 7 12 0x1030bf9f8bf49dd70b17e26cab30ccb7785f936eb63c7c5f8abb2d2e40d9f1719e4b9514fd2728493b2d3e4fe07130cb40e0e12ef340c4cd2ecb8b8cb1d61e49765a7c4192b4bc0c4aca74b9d68b89d7c44d1713f075084fc1c8399f132264cca344d2e67c5d962fc55a2694a9c89b3ceb24aa189d50c1e074b1e622e2641c55bae0737)
(k 7 11 0x143133bc678579966d33eaa5a8af6ac5c3ad45819039b90332c81ad4c514581b562f2910b639511465d9dd1f2161b4aba0626af19ecb8b8cb778b51564bb544ad2ec516a27c9741daa2647922c1e52e8162d2c26e761173b6786d2968b2acbf9fd56071d1d632e0e1969f8b98e053a359e839660631c859e652d97171565194e29d9e4ddd652d3b83c0d0325))
(br 102
(br 129
(k 7 11 0x11a4ac742ad2a469243e46d206aa2ac46ad63a16e4dca6ea5d14655a0e28d0794b541d68b3e9073accf468eb3c842cfa9f0fea11d69d19e75a343ca0e75a6cb20feab0fe85a7ca31d65460e9b4085b9e418d169f8b726235a6cf3690ab3d917839d62567f67d452b25)
(k 6 9 0xa728c3e54626ca3999d67724a42d2a2544b89b83b5451c962e06d8db8ddea109741daa929f224e1ee36f377abc3bcc74cd3651895236f9558c719e55be5d71f))
(br 90
(br 129
(k 7 11 0x12919f3123e1334b98c6c98c5c678ab9f8af4fd4613e15ca755cfc56b3cf31d13f8989b2b6362629b46d13948a727c9b1c657a8d13276988a31deab9fa5420f4b519075594e4d9e63b6912b418ee38d3e1ed4e4d91b2bc71a5640ca45794f3f35898c6c98a7f1f4389fc751715e9fc7d4631457e2e9bcd62745)
(k 7 9 0x93c2d131465dc5c798eb61941ac94618e7c9dec3a58ef31e8b1f2163ae2644c51a062e3aca37c8ab3cddeaf296b4a8a41c97b3c97a88103518bccd1b7c91721c43957270639e897979414bcf943c6ddecb))
(br 162
(k 7 11 0x32c17675cd6262274b2273545d969f1d6c70e32eccb8ba163ccc3296cb8f8af32e36ef17e5191b4390b3b9175091b42d5ef92368991b45d1326b2f42d329289f116419414dcf64910b41916bf14e4d4ef42d7e6d06da0a8e7e21628cbf799871f16f137591b45c5b95f31c95f303)
(k 6 9 0x9998c0c3ba3a5088bd545baaf1d81a540cb4fc4d17998a12bc4fb2e4e41d5726283c5c29d07519d71381cd48b8eb578eb07983cd5176589531c8b98c7b4fc2be6361a2f073ae0725))))))
(br 95
(br 160
(br 132
(k 6 9 0x1e6d51deaf0e342e4e4fe2695a8419436a95de72b2c30e56639cb1f0c3262b78985596f3f8e855adc55c2e3f03)
(br 114
(k 3 3 0x157032064c5871f)
(k 7 12 0x4451f61be432e16c71868596e26a85b0cb73083e51641d2ac3a8c0c88a26446661117cc2c0f6a161c1c88bae4e10792a3a89b0e0649c93a7f131d71fae88fa16a50929d5428f822d1a551d6839d4a581b0e8aa9031ea31152879c0daa075a85532b11f4464ef93bc44d5d3c90721d3b0361ad442c4a91154bcc4fe227cbad6e1d71f27f2b216f955885a7e47df275aac7c895988f98fade06cd)))
(br 170
(br 129
(br 83
(k 5 7 0x26c6352bcc85a1c3acf9468ef60aac449d67c845a765b3ad82b7)
(br 50
(k 7 13 0x28c60a6c26d6a849fa26d8299196a50a35289720d330b077a1681518eb42d0645c974dbcc3f62232e2626de611acb23e99a6e2e0fe99a6ce39d8fd26a98c5c98c7d2585a1c22cee26e6e23b5f23ef311b294b8359164d8b527617313e50ec30c13f63e47c579b8e53f47cb34c18baac4c4eb7e8951314aa24eb3e59a22d333ad823e53147dcab7)
(br 171
(k 6 10 0x26c4d996a513665a6444d163053644d961aa8b26c4d9f246b2e2e11a6aa6ce39da1c35546182d523e874dbcc8e8cb52892cd4ef2229b222fd989f226b1f75b0c1cdc61ddd6458999e4669d536b7)
(k 7 11 0x30d0b11f7992f4cd86970e54258655cdc4d84db54c7172524ee4a44c35ad4fd97a664fe3e8711639875b3445b04eab711db3a6613b5bc767e0976196f1d4465e32d0b3cc3e50e4c5354bd334bb0c54aacb78f83567e8908d6aa5c6696a334b546be472a962f6d))))
(br 139
(k 7 12 0x6d57a3f092165dbf4859365dccc84897a2509798a1445c61dd1f10b44abe676d0cd42616305762ec5ba8dc626c84c2c7ebce3e177133cc2361293b8c2acbb60ccd423043550651c2c18d365dc4c8fbcd5e3f622651820de3fa3e286669b182bb898d525e9aa12286669b2ede621cb71831117645a85c75709d528872ad8218eae28a93c2e127e88d2945792f729826f09d394c19796285a1c72aae66cb)
(k 7 11 0x266872ad9610f3b222ab7198631dd727099bbc88cfe3a31cf99289dcfc3d996c793c2c619113841d62250ade7e26ad51962bc70a84cb3dcbc97a4ec372c4c759fa42ceb1d6518f6f32ae7e7c8c37293342d8f1f)))
(br 155
(k 7 10 0x2baa29963f170b7898ab8fbac778b7898ab4ed118bb8c29aa989a123bc5a9f351888f93963ec3109959de2571345d421524ad170f73f4abf6224fd178fbcc3f5165a4b54d88b26cca0d6959d68322e8fa6de623e1949598a6c266628b3ad6e22c98a22928b78fa6c54bad2b6184dcc439a847ea8b110c19ac7c3fc5d5703)
(br 80
(k 7 10 0x859bc65a1c7b1ca958438baac8b8669fad58591f1170742c859971755a8c8584d60e529bc878bc4c1749922c8bb2d0e4951f0da60a9c4c48192c1c9ea4b1755c0c2a6567783050eab81843aae2ef308777913459134a489cd511495522071347c3b8f240c456a0f625ceb54cac234ee25d0f033bc8b7e8ef0da295fa75cae12c3)
(br 143
(k 6 9 0x21c7e8a2a4b034d883106519bc709fa6365c5c818f940d06102819f2d551c2c8b9f25490b28b1781aac1d5520794bbf4eb819f24c44bca5cac3)
(k 7 12 0x3cc4392ec34a485c9c859e62acc381c744583fc0d564ed7620d0308337ccd971710b93a2e9591722e95c0e4a0c354bcc2a64a30e3b031038e90392c2c65865a1d2e40df317b39ac898ef1aa4abf455b3477b047914585986b58883bce555c1d136587e946f311d83aac4469e978fd424e51cab5abb0c8e83050e53d3e4b0b81cc4519e63962642cf31335594679c5d5ed7))))))
(br 90
(br 155
(br 137
(k 7 10 0xa712b4192b88a7c2a59eeb0e540d4e4ad1b40d3e57b8c528e56a8a53053e9b0de819fe4444dc7de623ef33d9570817ec45034f8e54d43ce7e72bf5aa0ef11223512bc1ee2295c6d9eb3165446564a5ca25c599fc8f0e57092b46ebe771ca609ae06c3)
(br 102
(k 7 10 0xf322e8d84bbccff408f6b323618b1b88a0638d038b81ee7e59c45e69f0c54ec629ee3675823cf6c72229f07b8dacde62bdc6cf09b8f8fd0d71f29b2a6662a49b59c6c59a7ef38891f46d1125298bf606ab)
(br 74
(k 7 10 0x45e723cc839ed322a3114facc3ccf640d3ec722e2256627a45d3f9cc45e647dd671b5c475c60f69cc45e64e5d618ef315ee323a2a3114ee7ab38db3c4e6060abb3ab4e5077b3ce63e4ad1b0f28dd948da075554622c3)
(br 60
(k 6 8 0xeb18e81888a0d3ef323e8893535606ab1398f8ef54622c31e6719d645d65476363cc7b26260a7cc381cbc508ef57877b0cf3888ab27c55b548db0e073d)
(k 7 13 0xe323ef33ac26ca1719864f55509f489321bd1a3d9341dc9b8898d671b0a7798f61e71b4f8599fd111371f61c0c40e2216627dde38606f3166cf8d8b32bc4492b59b544ed6671b3e2e30c8bb8c3f63ef31459abac2826ba7ccf1ec63598a12bdc6285e71b0a7798f61e71b4f91f61c0e5e6b)))))
(br 165
(br 143
(br 156
(k 6 9 0x958759ee072f19717136418409cad551c2c5783db1d0640d964ac46d1acd25566cf0eb42d52958d542e2e2cacf304d581931354d7305deab0a3cc44b8eeeb818679de56c3)
(k 7 11 0x1273bd575d22e77d1440d9e83881aae7e182acc0d277cc7472881d1c77c2c63a0677cbc97b968a24e54d6b77aac3c9562b49b2ac87b5b0ca998acfae8639e4246aa952775d395fb3104dbe461b96aa45d0319e888cf56aa432d0e30586e5a2867986c515631d8727ae875dd433c679e60661d75fb29))
(br 136
(br 149
(k 7 11 0x679d66d204f918667a5427ca7799863cd576727a1575faecc427ccf0ee4b90643b0eba27c9519e61aa67aa12ca1ec7f22f13ae820cba3a9135d19ea927e33d52709b67a0ceab0f6c70aec333d2ab31518e8cf27e8d306cac5)
(k 7 11 0x1f221cc798c0c4bc4ed3655cc606a712981a2e25c7745e36b312f7c91b4be0624f554f62ecb131598c3262cf8192708d354cfaeca62f1324e51663070d6629662b7391827cd165e5164e27d0b036a9e36ab30e62ef))
(br 129
(br 137
(k 5 6 0x23a9a89721e53172be4b90ec31318e9759aa52cf)
(k 7 13 0x7c9294d53d598628cfa1d15960b250cf53583c5c1e46394e6b13f35a1c83cee72384c507f8bd0e5210b3bd321ed8a970cb2ccef97b1c2ae1662a9d0798c6c2acc34b98e42c989829f3cc1b582ab13555906cf538ab12f9898245df29ba181fcc22d8d64fcc19e8ef675991722eab12e3bb0c4b87ea5cd6cf6592f3e44b8ab53cfe561369f33ca196698aae0f1d))
(br 101
(k 6 12 0x3bcf931cc65983c90ee53e5871b0c372c4c11b599ad13102a33788d3e50e22643b04f9318790fd378c6a3146418c687528832727eacd9e23440a0ca319e7c98c66acd5717)
(k 7 13 0x26c354cf89aec45dae838d589a8c8d8cf89acc6b88328e0e19e4fc793053e59cd435662e5186678a7799ff2b89851977334ac6b982678a32cdab354a62e26c67932bb13e1dc7f678d727b073daccc38da843be2e3e40d739778836bc5c8bc76163cc1eca70f6cf668cf45cd6b38d833e4e59cd4e50b3358d54dc5e26af)))))
(br 136
(k 7 12 0xc740d3b0579dc2c899de196f93be7632cc785a0687066ace3689859a0e9b818d7256c775a7c8388dc9df2c3236998d73ae4e31e5640cef12f2b61bcc8fa4e4ad1f2ce3640c8d8f2ef3e5aa10346d2741cf240bbcf965875a3679aa43ce4e4f636ef6b893be49f8b37994749ca78dcac53c0d9aab)
(br 143
(k 7 10 0x13935c859e687042dcaa3196879ca94438ef136b379b5420707146eb9c90351441e07394e89b21c6f10331cf943a5e363844c60699a8c4391b4bcbdcac30f330dde262794fe061ded74a89c90e83c0cef1af3f08977abd4627ea92cc4394f033e59aab)
(k 7 13 0x196ba97465ab4578e565a07390b31e685bbd5e6583bd2b41cf2c335427cab9fb36071d1365d8cd5989f30c61966d5508cd0cd21de635d56ef3e55e21c4bcba972cc2868f2b41c0d697978ef20e9b43b54438ef38cb397b1c7c9666a83ca9d56cd818978e53e50ec3036bbc31b94b39e8b366aad971b15e658619aaa132e560799753e6aa846aabe7e57ca732c41d3e43b548391b4bb0e0713)))))
(br 85
(br 160
(br 102
(br 129
(k 6 9 0x1314fc85a7e7cc7c95a3e988a923e7f26d6647dd7472861524d9b6363e5458889b2a459d7c2cebe4715e4b3713658511328791b64a42dcaa714e262954da3e1ca912343aa5566b7)
(k 7 13 0x11b47c46d0ba7a3e42dc6a910b3695224e9fbcc47c6c23cb7334a84a9ab1b5986aacc339274fd1b48a66958f9332a499a541533f929b4b3508989b4972cd972b1278593f8f84dc8f47cb326c448fabccb8dbe41c67cc9e164cc6d21693b2e36e5))
(br 114
(k 6 8 0x83a671b1074ce36d512583a16af13711f2b2ce360d62cd073fc6dab03038d230793836a441b52e791de2174f51d0781a1e36cb)
(br 132
(k 6 8 0x9592b8fa8495a6e838651d4a18fc0c0958dbbd5e1de958fb5c5781b6870746d1f81b545991f26b07818519d451a95decb)
(k 7 10 0xef4ac44599d683c0c9a88da3eef4ab5c59a06779079ab2c236ef8889fbbe3e81b5488a3e41c8b46e061f247d2777a06af206779631b6588dbe48dbbc28cb19f9f22c60f036ad148d8a5256224e51b8f87596628e0e75146a52560606b3a91d46d2aaf14a4a8eb1127e77895aec7daea9))))
(br 102
(k 7 9 0x95c1c9dc6c9ea4a495fa46cfd9dc5c7ca2e71abc355fa45dc63e45bccc5151ab38d8a924aa2c5c939fb2b79c441829b8b9671f27aa29318f84d96f311fb3d8b899a54d53f4234ea3e4cb45888e52bad59485d1cc9f9073ca8b111faaf8a75b8af3b0c14da0e7189b32c5e4b03)
(br 88
(k 6 9 0x11147d0320745207093947791f849cad722e47c8f95f4577883a7f458191f26b038481fe361fd358bc0dca45d1147c8fc0dfad5)
(br 74
(k 6 9 0x1171df1f1ab0324e77c4447d119c93b46d1d47ebaa92062bd1f6b8af40dab091c646daa5792523692b5606e5276888af8fa0645c79c451f6b99efd)
(k 7 11 0x117182549cb1b236af1f2778f93bd8246d527ec44848fd395aa444a3c6d83030fd4f8a5549de7289f45c71bbd5e153391e6fd889353948d8a588b0c609ca7eb5606204fd1827e95e304fd88a7c8f9fe44656a91117991147d86ef3944d95215dde9a89b3bdca12e9b6189720c8392e9b6ac0e9679)))))
(br 97
(k 6 9 0x11b1ac57e069ac4c88966445258191f49511a2a7440e361e470c0e224d62646c9ac4eba46c6b19f13a2aa48d91f3591b2a4ef2a29aabb033c9452530313e81cd626c129a1d5351758309)
(br 89
(k 7 11 0x28a75494e509f3a9ca6b26a72c4c12a72c6dc6d728a2e83fc6c3fc4dca25717117137eb5426cba4f5252274554a12cf0771feafcad072a67e7e8ef1e6fd33d2a2369f72846a6cef1fc7992b8bbf5aacd)
(k 7 13 0x1829f2dc84b3c3855e45c60a6d3e1cad50e53cb056f031097f8f940d6e4acf967bac9592b1830353825656835b889b3c8da224d626c12af090f64ad9ecd2563d8d745bf53e212cf4dbcc2067c9dc89a7aa93956e08da06b73b916c108b89bf489a2ee56a8952369f45dae39457b548d9e68ba7d9a23688a553524e4f636c111b45cd626aa989d144f8a927e270909f9589b8bb359ee3)))))))))))
(br 137
(br 152
(br 114
(br 115
(k 7 12 0x9a9ad2247ab44792b3fa9416a71a8a5c27d82244b5494c162acc9d8a74ec449ac7fa194b14b3895a1fdab099aa8c9aa663f8972451f0bd5193e25d5a7f8489712ec9295eecb0fe204891d5463256a14681c5d292e8f710341d6ac92a226aa2a44b53ab0cab90964b34e2129a58c3388f7ada44a1a967b90765a8e4a28c910ff070da16a4898ebef709a9b432d7d461b47b48c25aa30d5a9b)
(br 120
(k 7 13 0x7fa2f2d4ec5db0465a7cbd1965eb0c28dfe799925e88b1eea31eecb07f3baf587430d232d3e45c51bfd1d1ec9f6483c869afbfccb61a6c7989f6585353a4fb2c3faf587270695194e48d2f658a332d86284cb4f94d5eb1428d9248d0e2853e28c9b619234ee0e146c91aea109f598a52a69f5d89f10e3d93ed7325472d2f5fee1)
(br 100
(br 132
(k 7 10 0x9d07d38a5c3bd3a40ccb07b3898aa14592426c9f29d1632ca15d8811f4714b96c275c6142e3458e30ef4b8bd45bcd4e18a97275861c69f275966d1368184d93ee36589f142f353a4441c83a5ebf28b172961de474338845d2f5f41d3620f231063792e91c5d8aa3)
(k 7 12 0x4553e21e7650aec8b9e69185398c771bc879da8c4b94622d1596b0c8b862a8c9761b2c5e996176b135676146659764dcb62e91c1c52d46142bb14b5ea5aa362850aecb4a8dc2454a10b61626a8f68725d465acb536ff1c21029b25e61bbc24b86c2545531373709761d2c7f90e3d93e61d54e220f3514ec51fe9d8bf8ba6e4b03))
(br 95
(k 7 13 0x28c50aec51b2c51af44d996838b12f61226c9593628d96a52c4c7170a128e1212a5199650d34e12f5fa979ec6a8cb176fd97909034a6dab079d9092aefd91a1c51a3e3f5425ebcc4b9362c49b3851665845a3e22cfe275c6cb2f61248d4b0b13c89770cb41469a22c34a5ebe2750e25dc2cb1464b9554eaf5fa52c45838d5d37a8ca49f92e9bcd49bcbe06c3)
(br 90
(k 7 10 0x1fe25aff0f643cedfa6089b18c871ecfd65a9428c9b378bb28c9b7f8a313b7ebfcf612f0b73b7ea8c3f676bb43b54708e196a069f1967084da6e13757afb2e527f929087a5b860632c3ccb43c852a3cb31c69765d7c91a1c96b85fac3)
(br 80
(k 7 11 0x51bdce113670c5c314d57b93e176d770bfc849fa8b87eb8c83acc9b7f87e936b3798f307f384ca83acccb06ba2ccb3898a7eb8c45d9660a6d3f371ee2ee0e2eccb0b3588e34f9c61241cbb0ee83946d517a3d92b438e34fb2dfb23)
(k 6 11 0x19632e6a32d8b0918617ab48f455ed2512965beae7965bf42ce766189f658ff07b9c6ffafb0d363058a7793b186f73fdc248cbd27c4fb5c5e90e3d93ecb1c227ee33cb0dfb2d)))))))
(br 94
(br 120
(k 7 10 0x8b1fa9709fbf516c31966184fcb471c5c25d873f858772b461a0c859c69f09122c85a5d873f7ed5422d6e22dc62748b05b51616976592d0775b98b090c596909a2c5d46c91d67e8b327d221dcb327c85add1628b0b3f52e8bbcca288b6288b5f8915987f3f48a98a9111e5f9158390e9d21662862975fa9761891a5e951674fb153338c4bc2d972b)
(br 100
(k 7 11 0x14b57d6e85c9442e4a11227cb771c0d234505b84fbac999ee175192b3442d3a2dc9f2063160ea33ccb427c3ccdaa745883a7d225189d13e2dcbf41d467906f4f96e919287f9e75f2175510b5f9c7512453212eeb28d5b1513a369222fca73d84c9b45ba451625c9d12767a1662a459618a972169f116b7758af9cea72a68aa6b270772fe3e4554eb7091a2832d153256965516c30b0654cb154709)
(br 115
(k 4 5 0x11b4b48589f28e06cd09115d3ca8d5b09)
(br 95
(k 7 11 0x19b0b02aa665e85986fd0f622d6e0ff07424fd12e4ec2d9603cac4a17ea5c38a1655cfe23c7f21c83a0dfa9d61cac858f227ea322c85a46797e8610ae8588b619e612ad070bf52e1d69d12e7b2123ac41c2c7b9fa8d9af303dbac849fac34b90b216c34e896a2b0b2163f90b75c246194b85bf516d7)
(br 80
(k 7 10 0x3f47eb8c7ea129f1093f4ca116fd71b5c7ebcca2871a0c9f12e4f94ef31d72b7e8c53cc83965515573f8d741ca762cae132321642cee30cb7718848c28b20e719e4194fecd4f8599fc21d861fa7f5996e9d085c1d3e8b216778cb7e8611e58a97958b318620e959fd669d1de555fa30e160a66d1866562a5c32cfe45d0b75871bfc9f30d0b7ea2daf2d)
(k 7 9 0x2565553a544eb45957257513cbf485856a56a50cb457e86b994184ca3cab66a28aaeaaf2b35d8b0915330dfa30e164247e984e1095889fa790fd708fd3cd553e3bc26612c51870b05d27d864cd0b65bf65618b093fc999d70b13e8589d184628ca7961bf5af2d))))))
(br 129
(br 100
(k 7 12 0x26d5b15116cd16e9d2d448a5a51525669450eab720e4cbbcc584dc41174be8ab7386c211762c2515388a33bc45adc8ab85326d12e518da4b4f23bcc54887393e9b6696a812aa33e4a5a89b4959a274b51e65a22e9dd5428e77658485fadce18aa5433c3da8c8b99eeb5153a5a853b9ccf19e9f6684c93e61cde2a22c9714e27d9e9128c27d06ad25e679374fa661335)
(br 115
(k 6 9 0x15a4ab0c5393e51b3412a9927d9a9b0c1599464dd0c4887b20d8228c3686d7ba6d9ab70ad8488eb3d6a27d9a16ac31d69f60cd4538b56184adeeb514b4c94b4fb05662445b93ecd13e4cad536c5)
(br 95
(k 6 9 0x5ac744da94b113665a1c4ac60c75362e20c72b36a3aa73dd16b70b713a52bf4a8ca63a4d4fd2dd5ac3)
(k 7 10 0xb733cb5a82a99fe8ba7c9dcac678c333e2a30ccf32d4a33d2a304409e58b1d0a54948b89ba9b165a1d4e32dc678cf2ddc62dd36830e18b89b196e39ba7eaa4ee56a122e07b4cb2dfe4381adc2b326c979c28bb14cd4f89f47414e959ed664453e2ce3b4b679290c5a5b3c3293652e3a52d5a95b8586b5))))
(br 119
(br 100
(k 6 9 0x136cd09d1e52a5acb448850a745d96c2d91fa5a44f64d4953152e284275165396e4fb8c4e82569aa145b0cdb09)
(br 95
(k 6 10 0x25c6a9328b25a42d093f622216592667b93385995429b08b50b0c286a32669da6e5b1d01b453d5cf651c24fd50a22f30f3142969ed32bb)
(k 7 11 0x4458afd0b73363a38d09384449665b334c14f8b36bcb48589b2bec39583f986519952b6b84cc2c9f079a6abe70b0d765152d1e695bf646a10b3216bb3790e236918c1356971110b5183f995075993620e815dcb53e384873f48ec7c91a971107f2168f12b4f9ae87368bb10e70a569f4088729695a16d72bebb4acb586b5)))
(br 139
(br 132
(br 115
(k 5 8 0xc1244ab922cb26c6498226d3548bac488d5568cd32d3e1b442eaa1b68a8128b35122aba5592a3)
(k 7 10 0xf13245b84592a4fd558a28c8b5fc4426aeb678a322cbb5f89f35de25149a92a6aa3e911160da8b3ad4613e6abac974dd5d92770c54f8ad2ed7e3ad450971b68a4a98b5728a2646d9a98a4aa4592cb1628593e1825da7cea0c14f9d68a32c8b0813faed4a1fc519d6b74a865b250b2c49f9a858933355742ee5683a54574daa2922aba7d8aa1))
(br 120
(k 6 10 0x1d4e70694750b9681a4e762a94b759945314609dca139d3e6d1664f92d6b85d9369f62d7464a3e738459d65dcfd5192828cbb7fb5c3ad365d95751b265a95)
(br 150
(k 7 11 0x2be9b1594f957545020f3574ab145863a649664ad3618b1d65927384791c2629b42fd618ead576f70e74f851c749f052d4d7ebb4084cd362c35351c74669829f116d71535faecca1334a96b5195c2c26c3160e4daed4209b4a9e5922eccb26d6aff)
(k 6 11 0x146458c55da85ef232163dd9626c519363dd16992dd9a14abb26c8b60afc4d45099695217454e84dc7ca166b247fa1619259977237bad419b51306162d495acc2cd822cd6a4889151b2ca2a6deee7))))
(br 89
(br 149
(k 7 11 0xabc243162265bf4af8957e87b995152556e2dc810b61fac49962cb44d8f75b89d708c31865da9495355fa4bc849fce11865292a6abf646a112d4f92d6792d7f9233fc96b3dee30ca8abaabc8c4087b3549f2ccb5fab50ca8a96a116d74a8449163f87f4ab5d4a2be628d770cb46292acb4f95f384cb0d63fd5d86f125a7885a8c560d5deee7)
(k 7 10 0x70b0c8eadcff4ec4edfa274fd70a7a2dce114a6abf4ee83a8441d8a30ccf3fd07709111fed705b3da0f1d4edfab511d5b8e161870b5d1d7f9e635ca52de76f11968486abf4355fa770fd79a6c91c1d421371523a8f996fd0cf9d8cf65c1d6a09f608a36ac25cf35))
(br 149
(br 74
(br 174
(k 6 11 0x3f462cb4849faa11fab50619165da841fd86cb7e87f25ebb848f37bafc3f4eb132bb6b89f25e4d9c29965bc426deee7)
(br 44
(k 7 11 0x454fd3c442cfd5d89f2d4f74dcb49683cbf49eaab095fc443f8eb6783fb5ccf5d891bf58620d6e1fa6696a3f9ec8b2ed7ea105aa6e5a78b9c3dd6a49cafa6cb3c2e5a265e2555358484caaf3b8a891a84b521655d0b4395761afc4fbc5facb)
(k 7 11 0x246bb2fc859aa2ec5f96a9b4c84cd4d234edfb2d16a1e643bf5095fc4442cfd2649f33d761c2b8bf586a1123ab8c93c4bf2d5323f4f17094b67b2c19e5318d96619511aa4ccb536e70bf8a8cb284bf848cb78827c9965bc4fe0cb356128ab24e73c5220509ac7f84b0c324bf849e29b22a78aeeae32d2d1965d90791a846b89f65bc46193645a167b8afaae875dafdfa3f)))
(br 115
(k 4 6 0x41cf7669e29b266678a2b04b3cb616cb)
(br 150
(k 7 11 0x3fc1f49d65982648609d445b545d982a55094545465a952e38c9b2ed6a591ee7f98a54e4e2ceb5d355314d529e5fa59c37907272e33f85957177070c332cbb5298a6abf6be182c522a62a84c91feb5709b4454c55d8a53c87f42cc5668439ee5d9b479648fd42c65b152e18a70b0c939ee838433baed6a81)
(k 6 10 0xeb91c246a9d648ceb355fb730f1978fd91d5c7e8fd5ac443f60eab84d5d61323aebf353e8da62c25921d449e1697c54aeb15e2cb))))
(k 6 10 0x10764a6f15123679e64cc24325378a82d8f645b5c7d11545b55fb73107849fa424fd509150e341cc53893256c2592cb02d59f078d9273ad821b453c1c519d75f03cc1d9675b3e12e7))))))))
(br 136
(br 170
(br 129
(k 7 12 0x5b8c3bb9d67f38c3b8c53843cbf5964bdd671b3c5b9172dc75b3d0627e2f5d7174f89d245094b4fd16e61cfc54b066ea114e8b8cb438c53053e384876189f1527520c9fa2f4b67ad420d0e3056e61afc9b8d5314a75992b52cc3608b5244a916e54b05d625e61a745a982c525e95aa59ee7)
(br 119
(k 6 10 0x59aa50913f3d8bb529e4c104fa16a338d8a6ba5ca2a5a25cd524ec37ec8c4b896a7d66618d71ae8725e1649d2379ad425c5491d3ccf27b7e8a5848bb3cd82bf)
(br 139
(k 7 12 0xb3a88d74fad49fa8a246eb2ed3ec126e31562f116638d2b5d8cf32c4ace391b152e27c48cdc3f91a27d5262c8d4204b9b58ab12569f7888b26cbb2c44d946d55f89ebac3692267a6ccb73c2432cd55985da7dd60ca9f09f5988344b15e22647583f98d668d21c59a7c4fb3d6a11252e56b309158a6c97936cf12d4fb2d2e065b7a7c16697588834fb14cf11a2848b4fb564609b5b9168925d7efd)
(br 149
(br 126
(k 7 13 0x4fcb33ad37042c9f659867996a5c2cc9726ecb35d3e2cc9f96675a7ca71963acf2975e879b5d2a12eb11525993f4bb0c59a7e9f62bc43d986186954384a902b33ad3eb51165b854d353f3d861996bd2b630e7e954b8f32ddd6bf05e97b438eec3356af23)
(k 7 9 0x2ae2d67f2d15255ceb6089bc6c67841aa54f275abcc2a497ab89f29d6a35dd603ba5d873f85bc4508c327de22fd233f8cf48c61bc5222ccc110b96a5c5993e61bc479afc5493b23ab9231e6678bf5bcfdd709))
(br 159
(br 94
(k 5 7 0x2fd2d0bf54bcc35c8396897918d75fbf422de625efd12d4bc2d86f1)
(k 7 11 0xb50cf7598649d2d1d72384861a0c53c8c61a5e162ec7b20c91d85e6531d6618c34b86aa8ccf30d6a3cc35cb6c378a242ede62ec78bcdae42daa2ed9e19e9719e6aa84f108738616b5619dc2346315c871ede628ceb5b8799ec8b10e3bc2d86bf0a93856a116448eeb71d65ab843291f44b15e216f1f4b45498b23848f10b7ad99f2d1aa67c8dfab3))
(k 4 5 0x3c52d12f48e8a30c9f35e5afd))))))
(br 146
(br 120
(k 6 8 0x10e4faec3adae5fbcc45976a58891dcbf79b0c315e61e69f2dcd648d4b61acc9194b48d3e13ecb2cdce15cbb4cd861af3f14e61c9de72b27e2c49fa687f28ceba88bb3ce8b17)
(k 7 10 0x20eeb42c99a6c41e2ebb35c6796e27c3fb3cc3839573050785cac55e0e5443dd7679d162e0eebb09f66bce7e13f7bd4413e27e2ef7b8d1475883c5d7622e792a5ae42e572d50c8c958bd6b879af53a1ecb70eb1ede6bd66881608bb3cc5d9e6a113f79c7c146a52dc95b0e5ad754afc26c515371d8184cceb4a8cf30e5a9d13627c33c9fa8c0dd6cd0cb4fa060d70359b0656e7))
(br 158
(br 149
(br 90
(k 7 11 0x1b4950da4a89f33c67aed528f1c254a846588761b5ca89524fd1b4b5c227cc37eacc3692a2545d986a95085d98695186a9628af9c29f39d1733d674b13e738eb3586d2a5423050320e952a58a30d1739d669b1864fd1b22e6bd753e4fd1b22f5d5984b86b6bcfc9bc6d2af3)
(br 98
(k 7 11 0x1b47e2cbf55796a5c5495f55e127e93f918c1212609b4a996a8427d966092d54b9c29c97589860b34bac52a20eaba1d5221c65a5ca75e9332b3372a32f4fc2ccc11b6f62cdfa9992f5f122549ce5644daa4b64bd5d3ef1)
(k 7 13 0x4b59e17e4bcb4849fa66a34f13e854afcf139d1e2172d4244f91a20ec3549fa5bdd54222efd20ea12122dd9a30dfa9739c73bc5660eb2cebe9ba46a109f21c4fd7e5a9719a849fabf10e7987ea5d3ef16ba5441d0b509ae1ceb335d525d52d23c1fd3ea16084f996a11d6bf8492326ecb35dfaa51528594b4cd8239eba116c10959989b2ddd6790a199aa65a4dc3cafc8bc8dfad5)))
(br 121
(k 5 7 0xb58dcdc3de965dc8c91848b15e2bd246ef26e2345151aeb11662bf64717)
(br 107
(k 6 11 0x46d094b416eb330c61aeceb968224875ab0c5aacde291cfc234c52a65a0eb32cb5fa316131712d918599865dcb56aef)
(k 7 11 0x39c45e8a78cdc1b5421d4a53c8c138432cfa509e4ca19e85cfcf62a44fd8af10794a8a15287d2a46d62a5d7b2d0fd45a16658a11eeb3316963dd0b22efd419d7230e142e5a919de13eb520cbf48e2e09f2fe2e1df073dcb427c8d8bc8c62bc6e2bb1525f8a8aa56a788912a5de39e071d))))
(br 176
(br 90
(k 7 11 0x91a5afd24696b84838eb176871c2c36b86b1e2a0c7c679af2379aa41868eaa6a25465a30caf8d6d729ccf7984aa1c439e670a7dfb2b13e48d9e3f52d959e64fd2d6bc5c19ee196896c1c70952cf8ec0c4b5ae52c95c8c70cb586ef)
(br 120
(k 6 9 0x59cac799763cd2b256bd52b0c1fa8b11717045996ba4b445cfcdab31571d7419f8872fe56a95284fcb5170eb2dcfd96cfd2ad7)
(br 115
(k 4 4 0x19f1d1523ad9a2765b2b)
(k 7 10 0xb2c2441d666b8d775cb430cd596bf42ed6632e2e77d14849fa235414a866ace8a38433d2a77c747e9672b09f30cb14ab5e5a971faa295d544a692bb2c24fd0cf5dd1646152bb12a6acac17b0b668da1869520e59b5552d796a845d8a36b86aa2cef2f49991d9b92b2ecd796a55fa40cef2f461a553a42cb740c6b87b79af59a23eb714a3cd2ac313f504519772d5285196e61cb5414ab5d52bf))))
(k 7 10 0x1fa22efd5088dcad6a26f170da5ecade34d11b6698217b2b78d047e94628dae5d860a848e9ae972d5de8196b29b5f1423c4e73f8c12ecda212b74bd5c22c22e9a6d5094d0b330e474b4bbf433e964dad6572d)))))
(br 132
(br 158
(br 114
(br 120
(k 5 7 0x1271cf3b24e8fc2c2ec6bd34f61cec31ae62ac465a65120ff510e2c542d2f2f)
(k 7 11 0x2947b0b30f6cb97a64599e68bac412f2f4ca7c8f8b3244328f2b15e81fd672f0a797bcc97a7d430f1424bd4a14a71618c347d62bf1c66194b14e8bc2d4649c794bc4d5e629e1697cfcf64ec77c5e0e2bc48af4798a397a168b93ea12a6cb47d2ec90a3ada0e25cb314a599c6a220ea32cc59a0ecb5091f25e8fa8cc32cd62e7))
(br 154
(k 7 13 0xc313e1b4c16199e33cc1959af7b1ae79da46b996fd0c3aa907304eb958af284bd7983d986a12f5aebf0c2185464883aa8d9a13227ce2a129ab1504da2bccb142657e82b5ae9f15f4fb2cbd75b24599620c326cbb67aa4b327d4241cb7acceb0b350b3d7b0f060ab6aa6484db3c75af475a7c60ace1ee7)
(br 74
(k 7 13 0x45d2b43c8bb9c4ad6164a442ed1a35d6e39c758f6b730c5dcbcba4ad177e842cb7369d72b45d924ec95c2d1714a28cbb3d9672f4ca845f8974f9e629a976b8958f6bf5d92f879222fc975684ad2e459b592b121e4be7e1972f42e56f112d6b91f878c92fc8fc3dde81883974ad43e5741)
(br 94
(k 6 9 0x5f9ce4acb187851a45924ad0f5092f15285cade345056c3e822dc7f50a9425c3ad2e4fd1751b2451c3c95bc4ba14648b2497c3d32c5)
(br 84
(k 6 9 0x4a447d1a73b0473b3c33cc3aa861cade23be1e45dce7521e7886792ec327d42c517e73aa2256879c68217695afce743d82a5)
(k 7 13 0x2bc78a8273a7c25e5a73acc5f8c173c0c9689da52454bd6628273d5425eeb508c32dd7f2b818c5304d70a5316830f18252afdde14a27d8a0cb52a2c65a7e6ea118252afc306aae78bd7450485a82a125e85b2c5098a4edfab3958b10cb316566b955196a53166ea12fc32d3e3a865ac4a162b2464b9e2e23e2ce770f12d2beaabf0939ed5e27c9771986c9778a12fc60b9c508a530cb75fcae066d))))))
(br 170
(br 154
(br 86
(k 6 9 0x3046ab3c7587ea049167982af18267c0c5f885a1c991829f4bb2c608419fd0f2459e1068d2be41a7dd6e7)
(br 60
(k 7 12 0x4394e28e9e28cc33b9c6c911661afc5799622c7eb8c648776aa8cc31fa4fb2cdb230ca719425f8cb28458942bfa6838cbf5095e65c9d37919ec28c81b0ccb38851b24c3122cba68a12bc4fb2dfa9715e10332d2317649621038bb2471b2d3eeb103389fa35471bf41dd3f0f1fb51408325969f40d2221ea90ea9f09ba6a0542cf)
(k 7 13 0x972fc7e94636b24679ae609fa75871bf4c1468e513e6d15148bf5920dad53057eaf09f8b99e30d7f030eb3f5922c57ecb0da678519626193e679b4e243c9b2fe9a2a4c32829f60a842ccda7599e26ca928c67a45aa30cb327d82e7)))
(br 148
(k 7 11 0x354b315754a84cb13696875c7c5d9d6af08aa1468c147c48abdaa2cc5999e9b059a6522cb3adcf170c35091714a469aab715ac35f91512e5bbaccf648519dcbf26c6787b234757591c3ad7e1aaeb4d95a5d0ea56a25cf0304d97659a362e4ede612e45d0459936305168d21e5f9ed6e2fca161bbc528971bd921af0f2fcc93d9aa48d03192204715fb2d862a2972a2618a32b451a6597231866aacdcee5)
(br 150
(k 6 11 0x9fc2d2b2b19f03132469571aa65cacda2b675cacabbc52a1955716665cad031710b8b9de27c752e9176a83bb0ccb33dfa19e815084acda40c5d624ac5893f17789e495a06285df15)
(br 160
(k 6 11 0x5bc7d23085a864e146b742cc38f87713eaf13ea191aa425d92142f393bbc38c7f5b9ce2de3f0319222d7e48d764fd6e5980db0bb0cfcc126f231e6eb508bf30c9fa6eafade06305233ad972b)
(k 7 12 0x3940bf9faa464bbc17ea39fb94b0ace771f06497ecb8b867b2460afc285033d8c133d365d97442d7e8932e772b0a8abd1f2855219650d5e563f51f16221c4e9dd92544b14b9435739dca1465d8ebababcaba842c54675c7c3f562cb146659d6e78bc8c4ae1647c14e5bb24596aebf32ea32b9d8a8a34ab88d42d432b07126485abc4ad32cba8b964715)))))
(br 176
(br 150
(k 7 10 0xd50a354823503453562e12ac32fddebb11719f033bcea1b4839d6a1a2e816a885a8ceb12e519d70321717176ef4ab24142ef8a8a96a85ba4697cfc50bbd174ab5c32a166a8c32dcfd42d2a2ae759faa50fd5d916d5bea2b2b)
(br 162
(k 7 11 0xc91cae709b3accb8b851af4ef192e50cf4d94665ab6771f064b54f19d850adcef42e832b1d6679ca1432b395415f9171972b256bd196e5788b37384f94e8b28c1f4a19f9ec3bdca970469ae062dd7aeb1025eb3d932f23e508bb598ad13e50bf427d930b5e89da3446992d514675996e78b8a92cc64966cb11e3e8fd59af427d7a859fa54a865723)
(k 7 12 0x1ca1464acff515ecbc04c9fd96e50a15e9cb03a8cdc9f8cb0a13c4febd95c8c9589f32e5e50e4648e9a48c77ab4bb14265cad4a2ed2b24640c649766bcfe5e1fc50a964995a56ca2072b6a8c32dc2f5e63bdaf2f10b5ec8e2b410c97281c5ca6aafc355532339eba16f2b1de30e06bf12b5ec8e2b29)))
(k 7 13 0x324a13041d64ed174bb250f22e9dbc6562850f94854a8432597170c9658b150b94192910da32a85fabd918a145cef40c33d42a921e78af65f4519e27d82194792345e93e3956227d82a1918c333c9f14228ccf30cf2bd8783688b27d9629c9f25e067109f81b5593352566b8bd8784b93e6d25592107779164f9527122efd5093b45de243c9191a6a95785cacae94bb8a7d832d))))
(br 148
(br 129
(br 170
(br 96
(k 7 10 0x4bc4d90733196a110e384f65983da9d9e2a56e2248fa669b61c3c26ccb43836a6c8b5bafc7189b7f82d94ee112e53bfcf615e771029729d9e1367725d862353530c369ca9b43ad4538a9418b526a8f1ad862976f1ac5ba9d66e7)
(br 112
(k 5 8 0xcf324b51926596645cb775859ad59e5d22a5a8c37282ddd72d0b25ec54e53c9c44b99ead)
(br 168
(k 7 10 0x19f0f09728dc64db24bf19e0e2630e27b75966e70e3116bf1869b8a8c35982b91a3dadc38b9dd62cc3acca2a9dcb3b8d9e471661363dadc6692254b9dd64ac95acc549222a52ee3679742f66e33d921367b45ccf30d2e0fe9745c4bb0d7ecb)
(k 7 13 0x18639596a52cc6690f54b3c4e9ca5159213647225ce910977299a4d56a4b4b5548c332c8a9d6bf3245499a72b9c3fce721ccfa1a6a54ad4c232cb3354c333cc92ba669cae748d845a94a26cb093769598a9244b50775ab0c4bb2c6690f5496ae36785392ecf0f6e707b4baddd60b79bd862aa10a2a4461aa566152e709b66addd6196873fc77b0c6497e324bf5eade2b41))))
(br 176
(k 7 10 0x11511561afc548eb6693560b9c575cea0a96b5060adc54b0d7e33448952d57396b1d0618a9827384390261b0432c83a5b3d6aad0a3618c35f81ed3643b0443b549ba96c35a854b042d5aa1ec3dd2d86b373b949aa5a1362f56f2519f3566870a8640cb4a1cd56a1f5cac9)
(br 146
(k 7 9 0x872dc5453a549cac30cf52ea241ceba0b243d83dd45577f87b151a5acd9e152552b56e0fe9b1ca1e5828961c3c2bcf7599363ac59a6c67967514e83d9029b2ae206d2206a2eb669ca1ac811425b91ec306b1eeaea88a7a5acd82e7)
(k 7 11 0x26aae84db9e8a910e326e1e2974595a84ae89772b84a58e772a1ec1050b559a1cf5752d5f5a8b58e88399eb5568669e48b2bea9cb61e43ce1728ab867d7e972b16b1d175a59364b4a5da552297699ac3c4d8f63552f43843ad45aa1e97618c373b95833d))))
(br 123
(k 7 11 0x1151826a873aa56a8acac968e74b56a5752d6ac5c608d72ee5a6a92d48e2aef0d5798cb22d86276d513765b0d6a1c34d64917192ff3542fc8b51936544e14bb0e5a3045e89b61acdcee50a9958911cec1182a512239d52d509b2ed52b58b8972fcc97792d0c35a89764a44439922f586e11e64398630dcec172cf428576959ca48c61b9432cbd28697175f89b0c159cac4db95cf25)
(br 127
(k 7 11 0x1872d39c32e2a186d7968e787acc6ba1e22aa111697618b332dcebd02d586a9738e79995d2bab3186bd15130566e787cac5797a16abb1164d99652cabc8d768d26ea5c765b170b3879923255e1465987925d870f146c95e87b071264f75116a64d8425d46598d235cc93db844bb04b08b325ce22d49760b0e5a28c9192e25d82c31326098696acdcee5)
(k 7 13 0x3bc7c6794f8facc5994e30c5198659a449e8549367baab04aab863ee51763488b5b83c93a60a77555084d8438b6384f69b60d553d8fbbc43e769690f738bb28421ecf4d8a12d54531586e79592d25ac321ecf13587b9d660c533c116a154b0e1e12b50aa446d429173d1443d87150f235ec32d5e9332ae0812a56b51b08c59ecb62e45c28cc996c8c5e8bb96b0ddf07))))
(br 120
(br 146
(br 114
(k 7 10 0x2c4c9186a925a9d93b1aeff2d91b50996e10b39d9ce61873b0c449ce58987434d8c35484da7c91a5eaf32c28cb326d633b1864ed36e762da450996146951369d6485da543fa75622eccb17665a2a431ce41d8a6b9967b1c2b30cb3a95ac14f87d32c4eb9d8751)
(br 139
(k 7 10 0x324e19dcb4af8c97e8a9708e13f6774b183451d613e469ad66459773f16e4da867e8d226cd75089f13ed71122eceb26d3ec9579cf691665492a27ca9254ee5cc6b50907136c12cc5b85d48d1a32496b5d3eeb578a32cdcf51)
(br 149
(br 84
(k 5 6 0x59c8c2cdaeff282294e13bb0c5997f3b0d73053e0c13ad34abc8d86a1)
(k 7 12 0x1d6d72be6b83f887073acc1b3b2c1fd96e71761eebb2d95348d42182ff0c1abc8d96266cb73dc4385423f499a96e1658c3314e70c583b2e826d13e6589173870d9d5f0cb7e88b30ccb305c36136846982618d72dcb461a844f8d741c4ed5d627bb2c62b9ee2b31fe2ecb3918b32ecbf9d87093b3facc62aecbf509ce41c8393efd3849795791d4459862a4e9183d059695))
(k 6 9 0x1070835b93ec10f64f96e83845a949f2dc274d68d3bb5c50b0c2edfe5b8439c2bb4f8f30de43aec5d9e69f628b329487106b71d69f6b8a5a7cd70b6bb07b247713a9c21b47b79a8586a9))))
(br 142
(k 7 14 0xbb30c9eacc5f9ae5983855f304c3598b335e468ad865a4548595735e46950b545495545fab3658c10c17bacdcf2b12a2eca51619d84a94afd96acdae294b55558317097a893e6183ea5ce247caf39c5464670b5c85b2d321e629c3ea5e1673a6459a7d8230cb3186a912e598752647d60a2b511e64f8b31f586e10c34daa228cb30c63ab0e86578c10c63ab0dceff04ca5d966185b39c4ecfa9760c2ec2e5)
(br 138
(k 7 11 0x246d73cd550d7555420de4bc2c41c9785d859619696c8d3b5993b4b421c9785ac2cb4acac21727a08bf38c25e16c39f819697978979dd46564fc12f3f85d54f30368d297859070509166d1a6169761caec2bd0bd97a7625f517f8c312b4392f2af2b4bb2e1615313ed7136c396bfca1851b5dc32f16725d9695a6610e9593ea9b2cc327e9796c2ec2e5)
(br 114
(k 7 13 0x312710eb4d1462eca36b90765a641d53e4c94ac10e745e0e0da1966daad3465a641369930c9f9eb0617590f6588a37389f8b8e745dee17a7f14a588f660952bb26c16daea32be25d7aa694397b0dfe1660f6294b6d7305760b6d751bfdc228c971764fb0428e0e1ce9927d824bb2c4493f7b8abb053f4393f4bb0e1761)
(br 149
(k 7 10 0x1fab30c3599b41952ebd2a41c2b327c4f96642d2ebd3289fc2ceb550da5e9c2aaa94ba9321d63f9767fd7ec220ecb8589f21658646cb7ea542cc4b9769f09f5d96661aa4e20b1598491b53e27c75a5d7a54de69a06758a544baf49f7e8a92cc564da70a7d82c5)
(k 7 9 0x3fd0b0c59e90baaa7c9188b758953152ec90bd42eaa35cc31867095735cb6bb070a7d863f5aeb313e64af6c33f0a36489f5d8a33acfd6b8d7176759466ba542f59345b088b26c70aec2f65e5889b2eceb4fbf44f83692a5ea5c369574a97aeb64c2eab17))))))
(br 112
(br 146
(br 168
(k 7 10 0xf2609029f13e4d9031710b3fd1a26e1e8baa427c9b28cea27c5fa8cfae50a37295230cf215275a2c8a9ca3da8d7e1faa73ac8a9fa72a8d92bd12a3f62e22a7e9ca9f0ad7ea2c5e9fa8a91541dcaa3648bd45ce55fb2c2f51625a4acac3ae5b1714a17efd3d9d6bd3c8b316648d0f83b0c4ce5a87b3d5228c65976145472314622d970710ba5a5a3ce1e2ec5fa0ea3919ec91acdcaa1)
(k 6 9 0x8bbf4aa942e509aa2cbd7e8bb0f2a372b248b9ca7b89f2a41b542e585cb49a8f372c3c32cda28d7a14a59b5d5210f4590f3ca7ebd8a90f2fd8341))
(br 138
(br 176
(k 7 10 0x5b99e61a745e8d73690b216d77291d35c85996618a560b952f2d11f32c32a56a1599de1ae975ec8c77a56679353bd2b618ef8f859b3cc3166ff9684da7c47682c333e06b50a1778f3728799b472a8c72a2d7abf)
(k 6 9 0x45afdfabd0c17fa16e509526ecb0eb3caf5fb2b12f4ecca9593b4dc0c47dde32e567290f5e8972fd3b3965b5903ca85de3242d4b2c18189d10b61996791163253a3250f3ca243cafd7b41))
(br 142
(k 7 12 0x2a46497e4bb94b321e1ec79b057e649233047b33cb35a8c9729dc8b91716ab37e8b50ea0b6973eb96c32d1ca13b352545f992e57eb2c1cb6132907304cf878fd0cfaa92a9d12ee564c0c2553a1d49512ac3548ef2cd1f4b425d0761c0d6a27c878c35ac0d8341)
(br 150
(k 7 13 0x11a5ac5d0316a8112ebd1921dd2e5f83d93e61a5c2ccae3d93e61a74ca186b327d6b3507d5987d186834bb944ad4a2cd6a12e7d0972fcfaa572cf43b97e27c6787b46aa56a0f679166890f67d728d72d425cb3ab9534fcf6e59ed64274975e89d2fc4e87b27cfa9704f986d74b93a659a92b35d4a1661c4692853f35204a95a87d2d4bf3246b90b65a5c5982ba167d4bb0dcb61)
(k 7 10 0x5eafc13a7b6588b8189d5eb244b87740d9f0f19213a25ceb33eaac98190f2fc1953ac95e8394fa3cafc0f29f3e8691e4459953ac965845994348ca9d1662cd074bcf6d720e2cc4fc1e2e2ece591b2c4b8b34e86ba752a27cb35ab0d4351)))))
(k 7 11 0x96cacef20f0320e1366f1ecb77789fade073b13a669514889d3352d4d53e2463349116e9d27dd70b41d7a2dc20cbd5b9ec143514e9230713e7396eeb81c944957a17a40ab43690227c45a9cb75e9c45388729d1a29c4ea1d3647cbd5bc960715)))))))
(br 131
(br 152
(br 95
(br 97
(br 94
(k 6 10 0x3848a9e30b0833092b51cf2fd070bacfda38f13f6168b0e18a9e21e448d0b30a2d5aa31964d5d621c8b20e1642dae1e43f4968f0b287216514e22c74d54d5f1e3677ea0c389fa85a2e569d)
(k 7 9 0x455090c64b5369d25a73bf44d83da85c2b50fd1fa8b918f12742763efd136b595843cb4b525afd3c616f912b888c90fd42d172b5083aa8c45896a2b4743a7443ad596ef13a5a8872568b77843916ad2472b7e8c94ad3703))
(br 129
(k 7 11 0x22ccb2669b0c94da2e0fd324e55de964d4fdabb2e46870849fd921173f8a12ba8dca246f91352b9f2c90fe3e536e526a4d8fe7ec759a2b436c741b536e560aac7591d0a13fb948e8a19ab05562d433592729fc6696a72a9d36e7)
(br 101
(br 145
(k 6 11 0x19abd45cef1df2722e2550b958648c63ca54b52568ea95df2d2569ac24528ab116877c9de2943bd4a5a8594aa1e562aeb1cac3cab57afd26a779c29387b12e4e87b22d42bd2ac959de45a1dfae5)
(k 7 10 0x8b9cf2b28f0b1de1367ecadce1415352a5157b2b85d8c1f21fdcaab22ee79d877d8e16a30bd1fa95394779cac11ee72a8d563f5ce16a7e9f21e49d5ed8c73a8e17530f110f2d859ce1bc7b2749693b2b5e98e0ea5dc2dde26ce74b62e2a695aad1739dcb33))
(br 117
(k 5 7 0x34b1c5191622ca39f88ba987b22ca313aa18579fa0e1620c4953564a8dcebd)
(br 93
(k 7 10 0x13243843cae4642d3348e2e0a396c2d238883be5a631ca7b12d8b9f226dca879d9a44c91e109394fd95c8cf603f9171585d0c8b9cb3322e514fd959cb2355a8460a125a9091fb2b4a9f209b8ecac4ac8dcae7)
(k 7 10 0xef0c935e2e778a28ff090fe77cb4fd95877916a9a567f3f5caa11ca26a7e9ec4a9faf966af44a8fe6086b8a1b5dfabd458c94743e65a889ce8319250ccd3612d41af47e9cf1d2b49694273892cb5155eb25470b))))))
(br 115
(br 102
(br 81
(k 6 9 0x4d5d612b2d85c5c6587ecfd2d7592d85af44b596f91fa9aa764b4a1a0d5629d514b5d629d37030a1cec3faac9b8189b4d596e5)
(k 7 11 0x41a6a9f13f41af4758b127c871ec3c9226318a9981a6c494fd09ba296b1b0634f97aeba982d53f1d3ac438912d53e33c4fa9ce633ca731c6e861fabd3e459d2d85cace59992524ae523a7291d38d0c3c891284fe244a12d4e3350da5a8b52454e24a811b42eb94fe9b0952d63afd81aac7c97a3e4e51f23e533534d89c8fd46e561fdcb5325672ccd5648c919fc91c2c859257e91762ccd3ecb))
(br 81
(k 6 9 0x9ad2c96a1272a6c254b58b92548dcabb24a4266aeb12d8bc2c818bd758999dd764db0c7ea1242e2e4b41fd6b512a29694b919514b666fd7c83cd4491c266a4b55912d7eccc52e6a7ec8dcacb)
(br 88
(k 6 9 0x18e069b1caab1fa728e562acc4adfac31034d9174ace55589b3ad663149b6187ec95352834565a444883fbe491cd61248cf94adfa26c26d0248cfe43b55cabb)
(br 74
(k 7 12 0xff0912b65bc43fb94558ab8e51e696a8cad964ad1d61bf46593352e4a0ff3584862b2dca2241674b5595dfa911921ecab678531ca731fab3658fd1fb6761ad4495e24cdca395fa26c6d1e4a19fd2545e5a848316564acf32d23631666e53f6b22d491bc42c98a4db9475c2458e56fd9e85293e5594c3c5093f5f23c4fd959ca630cf3dace96bb)
(k 7 11 0x2accf0c5479353152e4db0c26d6a2d4fd9aa7c62af4559763f596e50c54d4e527d960c69f5d9352f4e5183035585d996e512564c0d374b13340d563944d4cf4fc8d9648c1e64735246f9246e55d91148c1b577174d4618a55dbe43159661af45a93560c0c5583fc8d3365852c8d76e59e8c526a81b04f1103528bd62cb47ca06fd206659335db96b287)))))
(br 120
(br 123
(k 6 8 0x1ae6599e2172d4f855ced231970b4acac28d234393e282a9b2d56e51562ecab648bb6789b14b0b13685a8586156679869b42d96f9)
(br 74
(br 101
(k 7 10 0x10bb3c54fd15a4c8794fb1c438939c34115d564cd4748d3ee513e9d89dc5527858b38da473526a47cacc6d3646d2d858a8ac645c8dfaf92beb9ac2045a1dfb23b68a0cb5350ab1bc6798ea715b38f91568dd4d4125b0b043a7dfb239e862a172d19e9d8e1a389985c56b32b)
(k 7 12 0x2cebeff48c62c5c6491763c2c3f576cf1663261631c1ed8ea5325762ed9f3b09f758c925ac78590b19267cec67a97235d9dc4d90b51899256cf59899a4651b241fb6d95b5d571f14a22ebb4c8ab7e83daccab7088b93ebb628b31327caed9ea1091558456a68bbac8aa5b0b5189f2447eb3d66bd))
(br 81
(k 7 12 0xcb0d24fa16456b31710b8f8c54f646127659d69f13f0b5662a42e2ebd1666381e4ea3ec8d3e45484b257b350bb6188ba46bb14b3b6b892a75922765db5c3a96ac93b83b916c35094510b4f95aa55e84d4ea5ac8c3a9172565be48b855c5c17a3bb24c5439573b7189a9c22ed8b4b918ab4ec5be6a385359ec8d96e5)
(k 7 12 0x11b48c7565cd462af446d234f91b48d56e50c54958e0a3a0d2365a7e6a1474fb2c3f66aab5e84faec3692299aadcb4b02ecee6d28462a2acb45c919c6216c338d2365cd53e2ac0a6a1628e39ab2c1fb154d6b2c35e8651d447d1b9a94b590919dd7649491cd4b565d2df226691aec8b89b9d93b48e7ae328e27ab3b8e760795da7d3d91b2dca87))))
(br 100
(br 102
(k 7 10 0x1ec48cf685a9c85a7c2be7320d3eeb29625ae342cee5089f81a6c9d94b819359184fc5dd64b44fe5abd85a8c4a9f2254398fe9f0fee5508813e4e522a7291538d0c92932284fe24a538bf4b38cd41e5d65a85f19d4b48881394fe9b819151fc928e3351c6244a31fea6596472709728c7f96c2d7aab)
(br 123
(k 6 8 0x25b0b1f285b0c7c891454e5508e522ae11ca5abbe06ab13e518879d90b0b57c9cb233b8ef3151539542bb21655a062d5f218655a54c52d5de24e77aadcacb)
(br 165
(k 7 10 0x5ec949a867c0c5ece64a9d2067cad442e824fe4a49451b14f24ac4a946f95acb4919aa2eca362865c6c2f4c62f4f2658cb5d947239ac241072351851af48ea4b0355848e3e99a1c4d933559334f9e427e46a36589f28ca132c43cec3b99650c8d76e5)
(br 158
(k 6 9 0xc328c9a9deab1d665d7cdb090a34a98a314953ccb477a5ab511b276a37189dd7d7645c8da669f658bd1c699b2d2d558ab2ec2857665a8e46e5)
(br 172
(k 7 10 0x19681cd4950952f49d92ce43e64a2065ec945eb14f32d081cd53e2746d28d8e12ecb2ac489252b4f2a35e92b49c4ccae95a7f0b20656d04759875f4ac545195f5d8bb32d3e276a3146cb0cbafaee2e0e136c0cbb196496069126a4568670a8d56e5)
(k 7 10 0xbb544559772d15685c9c1225ac0d564ec85d8d0322b3365909618ab4eccb22aa15dd047193657c9d1c699a7d9621ca1d7d762748fc2462cb5864546a92b2d08719c7f81b9556b127e4cdca27685cfce58a9433ae123ac75d0c2f62b3baf9512be8ba76c542c51e177713b2ae3a3ac5eaac4ccee2a85d0e5aa3))))))
(br 90
(br 165
(k 7 11 0x103558e51ab2b5d866a7cd51ed6621ccf16672aad972309f4ed76518cf4ed6613e67aeca319eb33b8bb2943f566ab13559b3d9627c6599aab0f29a92acf81c7463966354eb4f8a32067b21c77aac598c73165a6a88375a7cda534858ab27ddf2d207451665db150229b390f685956678c54fcb52b1104190ebb2cdaa13ea32cc26aad9a1fab3106bb6783d9de7fa649d8ef91a1c4d9de7eaac7eb3d96f9)
(br 123
(k 7 10 0x2ec7cc2c5da169f099b2dde8190b7cb0c818ef19d96ab18655881aac81b0d973717632cbb679334ad035591b40d862eca3206ab9d8ab3bc106bbb292ba8be6172d1031df0b6191b599111c3035587739427c7713ea121cad7723)
(br 102
(k 7 10 0x59b3c40d369f0b36594781aac4c9564f8cf206ab24e7798a4fe169f4090b0f6cf216ab103a38eb8ba2285a7d2a28c9b09b95aac55b2df32d13e5187b5987b65838c5c96cad03558ab157033bc55acc88a7e7b23)
(k 7 11 0x88a5345197153942ae2a951ca6286f21c99aad9610e37bbc4f976f9618eb10ebb2ac5da56c32a30b0c53bd0b618d732d57410cb67956618c32ae17274acb472862a164adde6d3944ed034ad0b18655bbc9b88a565a45cb30da2cc0c6192d5190355996ef2a33513e558cb5190ee516318a77cb62233c8192b96b0c28586cb7ea56473d))))
(br 85
(br 150
(br 102
(k 6 10 0x12b256f9142e5133729f24ce561027c9ca7f818eb38ebe9b11d8197a474f922a91b948ecacff4325691c9c4092a959f21e451cfd7b0b)
(k 7 14 0x85a76f93952b40c35cda728d57ea1c35cda7592330ccf12b85b5dfa950e56aac4778bd2c4f72562a294659ae9512ad57e83dce365bbc659fc32e46fd72a5c45cef3686d2c47792b7ea54e550aec42e2e3f60622ac377899cad0317665bbcfd4a87eb0c52e167eb5d7a3f4cb729e47ca06778e56b89f45d03246ef12377b9596a30ef52899d2dca40cef0fe77b950ec1))
(br 160
(k 7 13 0x32cd51aaf708b0f24ac6e6a50c7946dde32d478190b4cd0328e7e27ed7b39037bc5477a06246f735d421d6d75e8a52543dcea4aa449a9dea365c2477a068a8cb3bc8ac0d0e2cd033bca51ded57bb0426dee43849cef7b8a543b04488b13dcfed550838e4e915e8574cce31fc3054af70ef48a5499a46a322a3dce126cb39ee7f929e596e5)
(br 145
(br 102
(k 6 10 0x17a75256d51fa950e53f9fa254e5659093957b6912788824433a2e8a4abf60649d1b424e53f57a65081bf52a16981c752b9a86598c819967f729e4254657e903a39176b87f12a6abf656425caa1)
(k 7 10 0x32943451039a90343b0428ec3818d5508a52a29565bf42a67965865bf542e51514aa12445032f4ca3bce52127e9cabd212609ca7ec0ed228b09304fd176588c143946e550832e6b0930440cef4ac9f65bf46b9475bd96e53cd2c7ca2233c72b06060d548983451de6abf46ab9542f7))
(k 7 10 0x65bbc7eaf503196e5196678aa32dca7e8cb33e969507965ac4508a9b94ef65872c553b0cb3062b4781bdc45c9f11549dc6e5508272eb49d1649dcae35e89ab8cb313717658544544f2710aa9b3f62b4724a3fb9606cd))))
(br 80
(br 145
(k 7 13 0x4b4c126a5d87952895c2c8b2ed2a27c8b13e48a5596255036288b6abf413ecb7eb946783c9ec3f5f23f5ca871ca3054a4d4e53c8a3af5fa9f65909394fd1ca395fab1598753f491122c535c65b95463e44fb95774b16628e160ef21d22c327d2b3951633c0ef450eefd61be4e55dbdc4393e0f27ea7dc6395461353d9c4ef13efd5983da16bd2c41ca7f3c892a1c677ea7d96cd)
(br 155
(k 6 10 0x71966cf1eec3058c5d9632d9e1034d916f761d1c125a3b2e96236c37b9031161228ac5d368db8c4568e26e2ecb66a7c718cd5984a8bd1371766a7d96e5)
(br 114
(k 4 6 0x196314fd51cec7196651bfc5d899a7d9717)
(br 149
(k 6 11 0x39bac9b1172cf0b4b83dd0b52a5ce68187f14a9b12a3c94b0b3f506cb03fb3d06bb0cd4d86091766a7c66b3cfe7eacc628a3bf52a21cc518a95ac879304afbf67ac3)
(k 7 11 0x32d0b43b0c9b2cc3bd86a30fe40d3617ac37e830cc2f945e1683296589ee3bcc542cfd4b851e06cb1dec33c83adc465a1d82197471964dc5d0b3ad9a9f186758cb1fb0b7c851996c542e2ed71de196ff27c41abec333df246c85a0e2ebb)))))
(br 150
(br 133
(k 6 10 0x11716216795a95965909921df232e2e83095618a57cb5c659f221c794544cccc61caece9f9158ba7c59ccd659676183ca7d46bd)
(k 7 10 0x1cae33ac6aacc4aa2a72c0c4fb2c8a92a728c722ecb529aa4ad869b1032f4e5a3895b0e3a30c4f54a72b2e46fd099b2e2e13e5eacca312a72879254a352b2e46ef1965994661a2e2f4b32065eb0cce30c58b1c61af5ae2ccc3236e30cd91a2ecb4f8818c7276fd71ac48d8fd91a7dcac5))
(k 7 11 0x61d14c116651b9461a7681bf41e4818f2fd424e5518bd27c633f5674b1661c30361bdc2c56627c4facd0b8887eacd7acd0fd1ca7ea952a28aa53f50e0f64fbf4b7cd4f2304e50a526a9f13ee53cbf67a17a511354f9e59acb)))))))))
(br 146
(br 120
(br 97
(k 7 10 0x8896465a226d1eeb3222c7266246692fe561e4bf4fd421d73f0f26297f2b88aa417645a8cbf548a3122b3659cf352be738ab39e663f4a9919454f533518e749c2adce65942fd23699a6d6213a735f93346c9b49deef9)
(br 101
(br 114
(k 5 7 0xa3918a373b24a389b504f21ee9128cc61fdceab079a99ce12a43b14e1a38d71af35316469f)
(br 124
(k 6 8 0x4aa7c3faace70cebb13356a369b0bb3fe373512a1568d2fcb19aeb8a54aa2bca307d35ec69fa395afd)
(br 154
(k 6 9 0x2ac55964939c2a1314d7162c70e167956518a5a733b1ff2b46d62b32363c8794e8d73a8a1314b333895ce54b4cc99c9c939c23cc6cfa28c41d1d3335c70acdd69f)
(k 7 11 0x1feb114b38d333ca7c282590c5918c1419b449cb220d4248dae790a3ccc7e98b232cac53e2ac509224e8ab46ac56613e55d4c3fe8e9da825909dbf4e1b08e11fe7fa8a844fa4655b5c33ce74d94718c7fc8d3ec51d658cc754c3fd05477f939505479dacd2b2b))))
(br 117
(k 6 10 0xa9a6a9f0a135d56638630a9385422862e834fd2c4f89f52e2ea32a673afc63992324a3863a5a362e285560aba3a2ed731d3e13b45d7651b25ce95)
(br 113
(k 6 10 0x13b0d71f272a1e4621e7615ed75591f13b72a2ec513b3d88ba357655b5f06b10876b851b95920bb1ee8e8db148db5d3e1aeaf5587ebe59f3d)
(br 141
(k 6 8 0x45c7c93b35e6a8bc8c9d93b3b942315cf330d75793d3dccf22ea98a999b5d42ab07f6b93b4ad531c34b67846922384fed7588cf2adeeb3)
(k 7 10 0xd71ee27d922559e1cb476babc3c9ee116549c295679476ba84708729aea3ac67619e8b18e6b8d7395c27ba584a9eea1558509fc2adaf47276cf3dc2451a7383ba447f6b8a763ac656b327614273bfd064ece73dc6bac56619e50d1cff1f226dca5f9573b1ca9a8e562b9e662c4a913ec5142598a96bbe46b93b35e97172a2b08d7a58a9315ee0a146b5d632b18e628cf2c56639ca17f8b39d8b16bcd646bb))))))
(br 112
(k 7 14 0xa39aebd4dc217415ea566bafc5eb241867975a570f03caf4658cb8b85892acb63a364631c479aebd5f861af61e1664f92b51508c70f251af592fd21e5597ec12363f6967b98617ac3878af0793f5aebd55835e830b3ac8f97ac35f8ab33c43d2a4fcea0bf94cad3fa29fac350aa40c791a96c9519661af23284505aebd559411e47e8f2a112350542bf0c551b2596e5)
(br 136
(br 150
(k 7 11 0xeb0ab1569f156d72aebb918ab7194b75c5c719712a6469385ea0c47a7c30542bb35e16f927eaf8a1b18eb87c0c45d0b30d1a30d4245ccf196e7095a88d754aac99c2c5498a1573331e16c3ac8b31425f83cd7d567f31e762ecab30e4e27cc339dd72b)
(br 138
(k 5 7 0x85af503206ab0cb256ab669037b97f3718630e5623461a6e070f)
(br 102
(k 6 11 0x216bd11e6baac81b9c8ba564ac8f819664ad0335d7e26658d2b476a2314b3a2c0e462ae1e32ceb45c25481558a74dc0dce8d2169fa2e43d27296939d75195895d454528aa8a0606a1)
(br 96
(k 6 10 0x9f40c91a1ea91ce4f8564fa8f942a955d2c1530391855c0dce1370387a1c2a5562ad237c89b23aab81bdc514c77c88f94a3e8eaab5484d8eb40d1f4154431d178fd1502bf)
(k 7 11 0x792846197e0fd5630c87b5cf22cc878ab91b5c4eb0c5fb1d1a2cc5d9d69f24e759236baaccf12b9b90387a46c350aa439c61afdf21f25eaac8f98a31d0345cf9589037ba3461a0630d4640c61be5eea148881c8ca5c3c50a8c61afd5345)))))
(br 124
(br 96
(k 6 9 0x1f552468a565aac659562accb9192d48d86a120632cc32ece59ab9c09f5dc8cc350881d04cb0da276e5167458d8bb61a8556f7050c8d7649d2d8584da172d6588739c2d31d36aae06bf)
(br 126
(k 7 11 0x8d17651b24558a373992811ce64a4428896b2d5630c729772d5f8bb0adb48a29cf7148b2d1a1968d274245967d64ac4b885197661b09ae29ea2a0c8d16172a0457c3688b20cc32d09f22e8b23b881fe466d14645986c3476588b2444aaa4b12ec9597a48d0e1ef2394a7586a1)
(k 7 12 0x61afce710b61a84599962367bb2d560ab7bc6d2742c4da16c3509ce9112328d422857ea90d72ed7e49d0b50895b0c719872717e50c2e820c746d04599762168f07525586bbbba85532d1762cdaa6584097a50b5c31b2d5648ccb10e55c0d7e47c51cfc8d8a385a3c2bd1e2547f28d42bb648bb32c81a6dcee5)))
(br 148
(br 115
(k 6 10 0x51b345f8a1275860bf9ab0428502cd55836902fd4d5461027f29c1fd02cd4dc0cb313a2fc48942a37e850bf59abd)
(br 95
(k 6 9 0xeb17acb0d7256a15497a2bca15d850bf5972313b438ad09b9da8a8ea0557031fa3f4da1b53a142fd5e875a56a10674dc0d52c3)
(br 100
(k 5 7 0xcd0c320546146545368166c0c3ac4dc0d9ac71564ea2a7e83dbf5462ac7e9ed9abd)
(k 7 11 0x3ac59b2d0330c9c9fa28430566cb142bd40d9a40dee142a9186bd09dbdd223dd8228cf754c0e82ab040d1aa99c8c1142a9a2848a34a17e9032f42a50361a85462cc5eaaca8953037b9032f4a91962cd2b81a345e96646e2e818ab95a859b2318e1872b2cd422cca333c548a166aac958f251b0d7a0876099aab156cf15926d0e3ac9b51b0e070f))))
(br 156
(br 100
(br 114
(k 6 8 0x7d5d9414ea1c5d98e950e74d956cd1365d956b122e919ce45e161772317a2f5030b4782aac58aa3)
(k 7 12 0xa31623147b33d2239d9a9f1865d94666b1c4389b30d625184e9228728c489174eac473b353e33cc316251c0d8f350c53c87eabc61976c70ab3da45620ca790c381a2e479d5461564d88f51c5cc766a044e97645d4626c42e2ea3122c31224eaecee46c9d1e44e9ae62cad176584dc7c15d22c581a544f89f7183ea45960ae3f9273f4ce57831a3e3691559273f50b2168f31546bd))
(k 7 12 0x1774b22e81a1c81bdc45d96cd0bb6788761826d868781c3c538a7a593b439ee27d030752ecda75aa45490346a1c4fa06f73355e33436c0c99a7ce519ab365aac819ca23d3e0c565a7ce508d55c0d0e18acb13e72aad9ae7))
(k 7 9 0x2be46d0f3531c50c0c65a0650a54958bd63a060a181a5485af53b2d055d4d0b5e89d9564dd7e07151566597687827ca13daecfe48ce32f58e1ce9b32cab103659567b489350e79da6c96c2c1e65a9fb1546e5)))))))
(br 158
(br 136
(br 119
(k 6 10 0x8d24691095b0e1e316473925640d7e4e446d164627ca79aa48e8aab30e1ec10cb8ea565f8e330e1f09276858c5958b391ad42adc66189f2ee8a0f29f2ed4648cab30e1e30c5d986c52469dacd6b2d)
(br 97
(k 7 11 0xa538491a1e78b14152e74b5d617b2d85cfc998295565dc8d5228b233c45d9af2d85be44e66e26e1e8e8c59682cd52514b570aaccb91c0c6085722444afd5212343e72a94b496a1f094a887aa2c14b5aa08b78897849b478a4484c3d8a27c6d10e4da3ea910e75a3a70a556b2b)
(br 75
(k 7 14 0x4a52d47c42cfa2f49f50a3e08d5593ecd599948489f7890b4888fa57091519189f2ae56f10cb38cb34695285cb5ae25a3c8b346a165710b32ceb4f9fd9a9512d6b90313e5f87f43be41e556a960a944f859b5cda2cd0b32cd74a859aacd754ad42568bb352a15621d3685b0485b35f228438d571f35cb354b543c5964b67e0da27ca54a9335eb2cb3958e31cecb8b8489ec959969f39e06c5)
(br 163
(k 7 12 0x2ad0b0c5788c59c8f1a2c8cafa5a474419472d85cfc38e5a234b54b6471712d71878aeccb0d535d76a99185f9072d85be478878956b384a5b2b1064799608f4fb34c15985ab049b9ce87b34254f32d4d88326c26dce43c95d2d414b5576712d718559d6d5418ab4da846a9ce558969ed9eb3548c12d5c209b4f92d48cf6a10f64dad44db9d8b03)
(k 7 11 0x4fc4ddc691c5c75a4621296a55672b1ce4ad5621ecf48ce7598b50b54db9d8b030bb3adce43d3f5e8e31af0b2171f0a7a3d3e4b44fd45af237c90f39c4f9ce2a59e39d8b2d08f5590665c8e061964dc0d2325aeb18abb0c5738eb5ace496b5e2e276ab0bb2ad2a335aa7d0e74d9571f1234cc70c0d565d8e775a3c43cbf12a54c8d764f9234cd56d71ce33c9f5ab165655)))))
(br 132
(br 141
(k 7 12 0x10317b353949a9cb693ac32d664ed47818a3c0c65b954337075abccb9a9de15661a8436b2d2a141a1aad7a142ab38ca9b2dcac91479f9471965ed06561e4b4a4457996186795ebac35ed26d9a93b32c65aadcaf119661935396d24d4e554d033fa8a45c61cd5d6e70e58f867acca9b0d7a18735395cf0f)
(br 129
(k 5 7 0x4b4e58ba8466836c768296aac55836c75863962ebf1ca3943f9475150452b063ae7)
(k 7 13 0x1de4751fa98f90ad73a3b17395463951d59b2c28e7320d42073558c512a97649e3536584aa5cbd285411fb2d19ef113e9d99f0f598cb282bd4b51f15357d4219f5f5ec3d872b02ae76cb8e861a84cb1ca77cee4e166558a131597378b89dbe49dc5e5a0aba09e2f93963ee318a9a8c3958e74ae3e1632d12ac92725d98264b9e2eeb)))
(br 148
(br 96
(k 7 11 0x12d2cc2acc34d88fa34e11869b5a98b0321eef2ea39ed213bb4c0cb387cd4619362372b2955648ce75d91b47ca139d2d3f8a14b4619565db9e8a17641b9dd630c679567391f61cacb4cd49a8c34dc0e1ea927e939032cca187840e1ed5b48356470f9689b1c639d86659be8af9)
(br 72
(k 6 10 0xbd187412727ecdc2ccf98f858e56c32ccf9508ab30d7a30ccf0fd61d8e070f2062f499206d5669031f277c9dfa2a458d968197ac59c90317a2f5966f0f7a98cbb1c7e8b23)
(k 7 12 0x39d52b5246fd1035a97a16abb54cb426cc23545a9ab0318a6a86ac3d52ef96d04356065e8d533cc32cd6a0dab54d4c52061fc8d59b559a48c18a6da390f61c0c4b986b3043cbb619aea50c345b54c2f97e8515867519e21d86c5083206516568761ad44d92340ceb41945958c3166619ec2ce36ab22e1e30c3caadaed554a8415281c8dfa095c8e3ec31eeb319e2b53510ea961c0d6ae1)))
(br 124
(br 150
(br 143
(k 4 5 0x10b49c93d0410f6328e1759)
(br 135
(k 5 8 0xe71aac351c2accf819773b07f599862074f0a1b8aa35f56d562c57723)
(k 7 12 0x28c3f5165494660b0c658f7598b11425898369368bb545693f861a8430ea295186b17e865d8d5f1af4b1ca6bd0d4630460d04598b34b987513495b2a35f3fc61c9d4f2166588b2cd77771826b8bb5087f3f5676341c8c8595228a7fdc5fa0e372c2c529cafd588ff2ec335672b0fa2ad1ee51aa7eb5c2ce566487d72a5ea21aa72cec32cbb918bb7192b59d158317)))
(k 7 9 0x39c598b3a8cec519c65788b3f4c150c9c78865a06ab728ff49c56ceed23f49da3c65a9e9daccd7a8c8c39682157410ab5978c7c32d1a18751548579cf2332c73c0d9a28a56a3455a958239cc910f6b871659511c5921f4a560a5dcb1d))
(br 120
(k 6 10 0x5a873a7d8a4acac93859b2c59b0e4627eb38fcd448c588919b53e1669ca5d7a2cc7eb0d52c5216999d648dfa95958132a3b8c8c32cc1a2a662b6ab93e9751c2dcb2d)
(k 7 10 0x3bc25c950f6919d956e512a39c73d44b1728e71cf1710f5298a26d6b030cb40d562adcee56088bb14ef1231967da8962e57ece44aa8a608a32acb32731f1de46d66af04d8cf419e696a0c0d6a206a332c5193eb52fc28d96c92462d6061f596ab72839593171927282d587030519f5cacb9cc8dfae1))))))
(br 176
(br 150
(br 136
(k 7 15 0x314518832ad865dc2ca5aa232d4b628cb18b4b4ee3b0309b2adc665a9675862d2ca5a05764edaf17023cb33fb3502548eb4753b4a8bb1fcb51ceeb17667b1ebe30c619769989f13e976387393e67c753b30c735aa5461ac439d9633d66cd6295704e9e2952a6b33306ba54cd4b97ec785cac53e463dcbf9d8bf9594b16a953dc91a8d3e30cb50daab2fd76ef)
(br 120
(br 139
(k 6 10 0x99aac99aec8593ee31774b2662ccbb9d8734fc1ce173bac855c8c85a0cb3a5a544a9ca2c675916b362895accbb16671a2d8e2cc31aec57aadaeb1216bf13e1cb3b192eb13e6493b72c2d2ea3)
(k 7 13 0x454298e6719064b9870b025d7aeb73a1625cc30be12abb63ac6463ae36186d78acd4558c518abd65976454c5618bd1941f46563cd461a9485c545991663b15621870b5f92342dee3fd3b42c2ec9db2dfa23e67accafaed8f234acac7f8cb8f9431ce55cce3625463ac4f728e16e5))
(br 132
(k 6 11 0xb31facb30e3a3dca18b330d8b5719ac70a15f9eefd91cac2ad2b8e9459188e8cd8aaac3fb9e8629ea5c8d8b0317665a064ec7ed2d2a519033f57f1712b61a7638e2eef)
(k 7 12 0x4a89b28c9572cecab05db1c9d956ef40d174a86d1567d1565da543894340a8dca2d447a3e40cf73eb9425d6251b15fa15675b35833923677a064cd862ac99a7eff23b1748c64b9ca18d799a46c35188ec0c5592361bbdee206e745d3b48c9f97a77a06c35f864c0cef11a3ad237387b2f4ef31d926bcd59b29))))
(br 148
(br 95
(k 6 9 0x3e4a9305090cb2ee46fd19a40cda30c8ec0dfad52467399675873aa32b3e58647606b51031af3391cd45ea0620699b2e2e1426ba56bd40d8715)
(k 7 11 0xfd0c340dfae71861475ec555618b032f5921925ace44897640d92fd918c94744e8912ed86143032f5933573a8c424c12d481b544760715558cb16ac313b95a06ab9b992206b51863bd2b55976d591bdc2ae061c6cf116959353accb22b2b5982eebda3c5606ab9b92b3e5033143e5563f56681b5464a0635e6632cb532465a3672234c935e3735918f940c316071d0912d4eb8dcd5cecd))
(br 142
(br 115
(k 6 9 0x274b53943959661bf440e830926a72881ad495040d0e76e56494361a8c619178483fcac3fcee06bf08d997397288fb2d1b7c9512ad1b9589b1464da133b4d606cd)
(br 100
(k 7 9 0x28cbf254519eeb513581b348d855cd455cec55d0606e50819d93b728cb2ad519a89db953570bf4658e5256761deab4ee83090c54085da7430d3aa33366a1de8baed1f13a77a2ecb061a74c7034a8519c71f2bc5193e3d8951f557031467bb2dcb39)
(br 95
(k 6 10 0x959de848af7e8af44577232230b222c30b1a0cc395a765140c69b95d2c639cb418f94b4ed371c3353eb2c4d53b505565058703)
(br 90
(k 5 7 0x1030cb7e9774b103a5870bf50391a8c5586765a068d90388b34157239d8f99b881aae82f7)
(k 7 11 0x2cc2ccd730d3a7eac4a316661bdc354a227cd532b342cdfa14a9d3f56211e7eacc9c9facb66a34384da7e8659aafd5883eb2d4640d2b51425607397b92b111a2c0c46cd59a19b2338d1107eb34f759b2e6e454e510335457b2cda44481b54cb48a54354cb779ca1827511ed519647a5606f71033bce565a8e82ab)))))
(br 138
(br 120
(k 7 12 0x1426392a186912169728c65d1d7a32dcb330a30b365ac432ceb5eafe8e1c6166b18da848babc27e66cb6b91b4cc2edaeb11c685996a32fdcb3521651d0b659352f5860b36188d6bc4455986a107d61af43f4de55b2d620cb7297aab42c3a8fac35f8bd42dee42c599ae75c44cb1425e95965cd52b2b)
(k 6 8 0x5e94381aac394d758cd440d3555c7c32cbd1c303395561ae72b857f3315612b55c25116687294595aacc35f8a3c0c70cadef37))
(br 136
(k 6 10 0x1334fd092464ad23a8854c8e123147ba2f231625f96a14b4fcdab162cade34d0549c262abe9645e3e3bc5885ab154640d9a7ba7c22c9f2cdf2245de3dc5491acd196c581d1c1eeb37caee4745)
(br 132
(k 7 10 0x5144e52aa299b1b1ce25672cede2277652ca3968e8bbc472a2ee79c8c312ba1aaca1b9e831f051be4c74ae86628c531c7b99a4acac4698b030cd3decafd9c8bb14262b2c31606a5a8c2ac285facb17a19542c395850be52b5dafc5597630cab142bb7c8c581bde8b23)
(br 154
(k 7 11 0x11e3eac4a347d231625f9928fa46e10b31763e91ac73245997ac35882adae950bd63ac413a8f6493b6ba8cbf8b863ac4a32fc33e724ee566ba563ef11455987ececcd64866d5c2857e668a143d16561769d335ae246fd186858d755cfc35e47338f8739927293378a1c176cb276c9788c772ac47396a15eab64b3636f9)
(k 6 11 0x1373c462b9c629ca4a8c958cac2f5e34508131485b95922f451b95ce42d2b17a3ad0b4aa8b1778c7c3258a1174531414a7d6598a8728a62a8c95a599a325ef23))))))))
(br 182
(br 148
(br 95
(k 7 10 0x32c325370319622ccb81c5c2f5d63f4a34cd96184cd2a45499a810672a48b87b0606ab1355142f503a2c7d9628b2b50c88b5d761ab093043066acd3f47e881669523bd834555c8c0ab609d4b55497a33466983451d681ad502e70bd518cb40d16207153f4f21cef92f5114e96a4d481a22a51ce81ad552c3)
(br 102
(k 7 11 0x40c648356a260c0d1155cdc11ab3679112f44890260c0d570f14e46c7b22dc6518cf314d52d460a228d59935314b51168d658409f2652343e5034090354ad42349154b5417a819e48b46d2260cd557231d63f4d5818cb17a54aae3640e222ad822accb0a326cca5ad1460cd465b1502e7)
(k 7 14 0xef719353bcbd6184d6564db0e070f0bb18ac354a06e71862f55614340c0ca0af592206ab30e1e324cb09d879927e8c584af465bbd033e470cd6461d465166cb0c3489933515250cc932d02b573a8c679036182cc0c60be4bd2665aaa481b5499a5681cdd563bcbd648ab28af93bd031665d8bd55cae46f7)))
(br 136
(br 149
(k 7 12 0x11519a1f44de2a43ce74aa3cd73c8bf39d4b0cd9bc551a1d7471669b87f3ae8e9578d449ba1e4dd0f66827cc33cc3e2a0c75f962a5315e34d0c3878913044ab355673873b3466a551a43c4ad9427c4ab3cc387c54f2315e3391525e9aa43884a04bd5888f14a54b5d4b4cd7e274558c32ad524ece4f14252b41)
(k 7 10 0x40d3b4dc43e8a9cc7c4f8c35e83c88f565370f81855cdce71d65dbc62f331173350926e8bbc69a1f3513c481c268245e721eef117e22dee66a343dccd55a3c669eeb322e335ce3c4cd43c5e9e2914b87ba44cd2051ac50a3d057a32cab8bc7e8b23))
(br 142
(br 160
(k 7 12 0x206e12a4378f6558a32ccab47caf1530370ad47bb042d52a5493b32dde31c54a5454ad60646d230b557a0640d5673d0c65a0673d2e6b3923e35606658d57390f26a81b9cea354819ce65a973555c24649ce12a5197ee73a828dce38ccb28cde3db267609528d930b1969f708cb39c9c9826ac0d56e5)
(k 7 13 0xa598248c8b94b55c0ccb58c247288d60d640fd72c8c7b8e7a1be67640c7b99651e072312216a5923d7ee795d448b839e873545ce55584d4812a4e573d0d761ce9b1922d582ab818812441570f81891acc3dc0c7eb2e96e14a8e7156792068b88172b2448cf230d6a2074364b85461ca81c8c72b25ee1cb23206628e39a89d4a885977174ecab72b256339))
(br 138
(k 7 10 0x27681c3c4090332d2aa8962c926a26acb22f039bc244e6062fc7bce66e47c4ed35acc0e1ee10accad961765986b9d7474ed972b4a8af26695b2c5999751728325465d88f2447d2655e65da45d946598b32563e3ad5e47d2b65d666af1)
(br 132
(br 154
(k 7 12 0x30c588cb40d7e32ce340d920cd4da97033adce0b35e9ceeb38de317162668b31aeaf2f43cb2e82878d752c5596661af4a5b2de223c2ac31aee9666d0dcf1b2b653d6f1565ed6c5797a65e0d625142ae866bd5d7e2ccaf40c2fcc9146f12694f31b2c65aec2de63a194665966e728632d8a79a58579ce8d0d746992b13059b23)
(k 7 12 0x10339c2fe8e2fe2e17b1778cac40dee2eccb0cb7891ab117af711abf95c8c15661af51f95865b5c6591a6aacc2adcb430a3728a32fe8aa90cb959ca5eb164741072a07478f94117b0f12a72bc472b9e361cac917af139e2e264cf21cab30c548c559986bd1fa2c58acb18b1711aa288d3258b030c5a29fa286813c5462059a3f4c51165d9574358b964739))
(k 7 11 0x73a6e18a72b242cd7af119ae795c5c22e812f485b9592878bd395ce1673b42c59cac2c5662cca35e8eb42d2b1778c7c2c4cd4097a628b11633b72862ac49511f39c952f697177885e966818e565d2cf770c8c819ce2830320673c3e460aba0cfe3e3c450d596096a1cf4347de2871ca0b348b2de2b13363735))))))
(br 148
(k 5 10 0x1872d39c17a61a849796992878778c39ad6e46a314681903678cf9b823566cf878cb40dcecd)
(br 136
(k 6 8 0xcd95ce466866cad6a49d1706d58cade34d16a206e766c74176b57b94638e2e334658e74dd3e061421866d4b98eb120659b36572d)
(br 132
(k 7 10 0x13b0f11622f68723b28c98ece44ee1e78850a8c818cb8b9ca116a15eac45d8632860622d7af791d14818c12842cccb918975eac65652c58d5c5189f58d162f2d2a61472333e9627cb119a8d638c910328e9691284719fe196c98b8e328c64b2e4632d0321ebd61ac4f335)
(k 6 10 0x17af143d2708b1b4bd394c9589ef230e55891b16213ea3adc8c4d8bb30d0e2cc85a2c85b1d622cdef2b10e1d622e56b3589471778cb4146b17284896aef276e5a08f7079519237bb95c31d)))))))))
(br 119
(br 152
(br 95
(br 136
(k 6 12 0x12d95b8c55c8cf31c612e3cbf461ad461a74295c661c265625c55b049d799765718248c85c0c7e98284b8e5628c84b8d7642463b05e6991e62dcc396896925fa30d6a246fd4542169b61cb4f31d)
(k 7 11 0x1450a32d5962d5c65dcb43cd7a65861b2def15050aae8628c2eca38bd0d960db2b618c318727036ac542294b165c5dc61b52b2f51779c2416acb8ea120991644393295aab2c25de613a3c9d43dbceaabd8a9230dae3163959d4c926651aec38e76a1c765b0b12f09bbdd861b65ee521626e5e13f859b533a0bce2a3cc45936c325a729faab15566a2a728e558ade3b03))
(br 100
(br 132
(k 7 10 0x8b24463c6c85996619c6571561224eb0cf3a589799b030bb9798ef338d32154791c637a6e3ccc3a5a458a7b17a858f758d9642c65cbc7726e061331b45de61cb3d33458b15c69716e14c5ecf439c2c3dccb035584f8f739d4c7b8ef4340d962c4b7077588f6a72169e962ab79855c7ca594b55cad8647c2ad2223ee53152f3d10b53b35c66d)
(k 6 10 0xbd32c65ad4cd16b2d0cb2f68a32d398e8b51334db347996c2c2659a244a5936717287296ae12648593e12d4da54e55ba5c61c8c2c444bddca112f75aaae3b03))
(br 90
(br 133
(k 7 10 0x1ae9f1469fa1c8a9bc4393e970c14462a8d8cb40deeab0c388d2c27d46445569e9399799a2adef230bb28d4a25cbb26c3ba8d3228c52b5d0e102e11027521d862ecb7acec338c21d869b4f87ba3c872044a9ee4b96447aec7bace60a7c4ac4ca24da0f244b0c734ab5d572d)
(k 7 11 0x25a9f2ad6623aab65c6d2b06baaccb09b4f956b38d9862cc35b0c6a92d6baae47110b3122ab6a88d9eeab6587bc8d863dccd12b2463638d2b96b2e2ef9055cacc3087618794f4f755c8e22fd14648d96236b338c9b4f9114752329691a1c4451d4db858614788a469f06d8895c1ef15445232b9473de3acb10e7b9594f488bdcae246f78eb0d5703))
(br 85
(br 150
(k 7 11 0xdb0b40cfd1867186d819fa40cfd4ad64859458491147d0348dfb4b2061c71712a99196609ae6d848cb40c17695294d595a47117ecf4959ca2cd236b90b4ad236a9232ed86f71119187bb0e060f761a7cbb8589f355c6354d74c9032c30b38e3aa3)
(br 145
(k 6 9 0x12a6ac450311140d1635637451116a911222d5a2bdc0fa6ad2e221f60628b11355eec123ae520640cf213e796588b6a9ca13e194a148b55eefd)
(k 7 11 0x19679987090892bc0c4560625c911866b9b61223ef340dfa951f27e8c33ce1230e06b113b8d93b07d8ad1e06f71aa1033dd45354db1160865c75ca1e4c149d1b06d8897a50d1b305970b0573c9ca61983030cba9836c4436b2e160dacb30606f78a91f2872b24e8fcf465bdc4451f49e7a7b982394488ea72cf4f7659b61341)))
(br 80
(br 145
(k 5 10 0x1030d548a5b0b0c10c54397a28c87a59ee91a2a5b110c39589f3ccf70a5619e44a98a6aa4622fd)
(k 7 13 0x32c959c652e061e4cd3dea69f09b8188771adc4ae128a92b88b0c3dd2e4d8f9999765994671c5c5d861aecee25cf712ecd9587f1b5334d9c61363baed470b03d92f3353f093dc4f99b030b1336127ebcd6609188a2a6b1ec8b6183ce2284b0cee33445e66cb0cd4f96f03266c31fa2c61266bcd36222fd1170922a445157ecbc425e6425154fb35c737))
(k 7 13 0x335970b1ee17a3cce34f90e588b37ba468a42cf338e731118a65843b2d3a7287d60c0c3dd8a6a89f658c732e06fd04fbdc4c8fd4f97b235987ec8c8e9f3170fd91a7d961ca8728cd50da2c9cab70cb8ba7dc62768713647676b719691a7e0656c66997631961b546668cb334b31d0a38b8b0a8ce3b3a7c52b5e172d))))))
(br 158
(br 136
(br 90
(k 7 10 0x12342c519031af2365a1c859365d81aef73aa1f1b59a7c10f0f25691a7cda47cb31668eaa5aa42c914759648d1b0b1ce6471f6baac1ae879191d25b0bb392b2f9234ac6baac42cab91a1e1ec312b6188fb0cd7ae89f30cd711f43b04609236b92b61ce4da21c2c6ab48e722ae36d72568fa6e87b0d2af3)
(br 95
(k 5 8 0x43ca905d9f4594a8591f54b090f3354d64acf33ebf438d033ceae2ecf3a28bb2ac7ca661ec1)
(br 85
(br 106
(k 6 9 0xd72465924648cf9a2a4448e72a288f2ccd7969458e8e30ea3c8d72357aa49c92bab9755752225b0b3de8a38d031752c9e61ec120635e563e4a94ee46fd)
(k 7 11 0xf711e570da3c86d3e522651ee424fd4b4ae2a491a450e950aea508ba7c75849237e9375548d9eeb33e40faaf46d17a288d194957ec8d22cb08785f43e46959ca5a1b4f90b3549f275036cad1b9b90b9695b2ce1e958484a94a1e50f61cac4abcdfad70a22466b4687f1ac7c9f4359668f90f3ccfb4532879a126d0e34393ea924643be43e50b9693729c873de468fd14ea1ee6d1ef575143cc3d4ac1))
(br 75
(k 7 14 0x2fb5ce3018c7b36a2eb12f58a6ad1428d3e27daa6baa44889f3ce8ac11224f87b27daa27d96fd04facc42616a362851966a90f238d16fd6a87960c3c918c532e560a362ade1e38c48e968dacc848c1a29facb4f8cb42daf2d)
(k 7 10 0x246c31e64d93e61b0461a544d8672dc4595d866ba9442d4661b54619820be8ece5223144fb2cc32cc32cb33cd3ec11c659986a9a28b330c4888745d3ecb7e891166d50b759b5c59a46c314a548c343b061e8d)))))
(br 132
(br 96
(k 5 9 0x4ac0fa651d4d632caf47e8228a752965aab0e396a3f0f040d1b551e687a64ca3cd0332d4abf)
(br 160
(k 7 10 0x4a91f7c88da3ee33cd2ec91f24b859c0c2b63ebd618f94b447d1b48af48dabdae1469512e529e44b9f259a4452966e524e554a58f9b596ab0e30dac393afc798c59691b186f91c642d874d8f94328cf3256c32cd7b0f)
(k 7 9 0x85b144fb2c65aac4fc65be4ca728cb52afc3692e47df2c923e8e88fb0d528b91f1ec7292a9764a44245966b8d73e83cb2e2e45d275f879abc619c62bde67b12af91c6976487b2ec71966535871f1860cb1b598c33caf61eb1)))
(k 7 11 0x2ae470b217412820c39cc7ccb918b50cb9cc8e06e1097658af798cb91a1efd0c919723488e509db06368eaacbf06aaac8d3868a9dc8e0609779b940f230dcb238f97a246e581a442ed8a5993b8f8c313659cee06c187ca42468a668cb7e9824acbb968294559d49f2ed832d858bd2a459b34fd1ab2d23e2acb330cbb96b061ef9)))
(br 170
(br 136
(br 149
(br 95
(k 6 10 0xa9123638c35a87b1c2c3548a3a7f0b3ccb48798e5a83f96ac33cc543c8c39387cd1d3f8ebf44b5c629ce38187b79b045b93f858a0b04f9455c60f6c7799152958709)
(k 7 11 0x2d42d5573f2b69fa5c63cb463a1f1505b5a871cb52e1b4c128f2d12a3ccdab55590338cc387a1c81a4618e7b16aab79896a842b90eab13e3f8ee439f2b518f2361d2c22a30e724bb1cfd919032ec43b2c48d0ec35acbc8aa1212e7cc24fd455561398ab0e1e18e55963658ab61c54639c66595661bf646b1))
(br 143
(k 6 10 0x2469142446c7b598f35190b6194b55dcc28de628485ad586770b74be3628e166187926e9d305e69b12279884be51530556516463cd0b30c43aae1ee3)
(k 7 12 0x25a284ab84a54b106b61895122b1246818b5305e66b5594b4bc84ac56630c55a46b14bc8d9453f6465365d3c7989cc8d96212a1206b5619dc0d63face3625430cfe35cbe0679a6c4ee5a938fd18f2dac891bf48bc256225a2449fa2a865ee30fd918a2c750f718ab30e06425e6bf)))
(br 132
(br 95
(k 7 10 0x85c3c456171d4a49a8e39492965c5c19717182ab718e361c9c6192d32c4ba4f3b7193b79a0737099305c616171986813065a217153060645d031f28a83faacb760b8c94a2af31f25862ac35088ab0d0b0b09826d71c5d972b)
(br 100
(k 6 10 0x3cce3296c3065a5aac719033cce3b399a30cf3a5831dc71fa69ec4a53b42c95818588fa8bcade647c8fac447d8ecd71a5c4ed2d8b82c66ecb8d81b54235c8745d96b133656162e330e3ef9)
(k 7 10 0x38d031c72b0cd40c2c27cc393a1638c85b5e3e30ccd95865b8c5989f799874b0cb7198679ac47991b265173cd3ecd9ba8493a3e11b3cd5e50b5c46e6ecb58885cb4256a1938d715c878fb0cc113b8f8c193a2ecba5aac305e630ccd3065a136a3276b3156e30e62db0e3e2ec970b159b5c4d8b171a56c33045189f59b35430f)))
(br 124
(br 138
(k 7 12 0x5a92ba69fa42d231632b6b8e34bc43e4671afd82a112e30d7e24556bd24671abc2d65e2acb55683050e63cbdc64bc60c5d7e0d75092260cbc55923b0ac458646cd246bf9b89125e870c14bb341b46150982bf2465588b5fac656cb1ae2d4ab8e8cb38c6096ac32aeb31f)
(k 6 10 0x2bc65bf4335971b8e85c4c2256d5548cb5aa84719762c6bf33656c196c5c6686b9aa30d6aa196c2c30542334c18f8a93348fb06528e8256c34a94625685b0d7ea119a5fb065b0f))
(k 7 12 0x4be0648c79a47177ece4548298ca5f92d17ecb4e6570b1339c946136972d432cca4dd065e21e9b4aeb3038ab8466a76136c128ccd8f8394e6395960f251c3dc2a519a12f2f335362dcab71acc10e972ad966199a2bf2b5fc5430d0e5197e4acbf66c8c9d8bf08d4d8bf21d561c29ca6ce33d89ccad870facb060729))))
(br 176
(br 155
(br 132
(k 7 11 0x1031e6628e56591531586a112ec923a45d3b9692da590309f6583d9171561a844bb265e950456a72b22b035584f95664c0d86f71c63cc2662a9f50879b9592cd1e6718c3658f35e515102e535861a2c81aac22e2ecba1881915719872b3cd42bf)
(br 136
(k 7 11 0xbf13e619ee5fad45faa41e68d588ab246c37ba4435cc72d52a40d6230cab2d5ee5f832ac4950d73555628586f748c545f93e30c81a7def2d12b3ce7ea5a3a474d79694528aa158855c8dee2471d3cd7efd)
(k 7 13 0x32c252af35e46ab05e942ab22e46c316335d1d23b1b050afc6bbde46ab11d4ad7ee317e2ac8b7bb0c4a9ee5891d5f96a48c9f668a127d2b47450b5cc23dcbf33582cb8abe432e4635d5632e523cc4548aa2df2cb8bbf40c358a5e7bb862a4565303)))
(br 143
(k 7 10 0x25661c4445dfb394a440c7bb0c21d36f38a8f3888335c661c2592444799ef1512a35d464552b4edef0955d0432dfa26cab1562aeeec312e3862b2f81a162dcc314661966d72067191d35e16970f638d2ec90ca1aea34aaae132d0fd9c8f71622adef1570a5223b157c8fd454245fa798ab7bd162323)
(br 149
(k 7 11 0x3f4f927e25e730925222f4512e5fca6122d6234b09799b3f3e46b9eeab2fe122d45fc26234105fc2cf7708b552c548fd1aea9558d74b96a95142bf888c14fc558976697f1584cb43dc2acc35096365be62a0d76587bd1543154b6164a60627f154b45891d5fbf62323)
(k 6 9 0x4a48e90394a12475f2c91098d855c0e3a40c5d8a3116bb85afc8daae2b4122a47455c560640e120bf8ab8435cbf2ae2b0985cb40d765c55f23851d3e616455fb23))))
(br 182
(br 155
(br 136
(k 6 10 0x972ac794242ae72294d53c942fd079256bfa6855a56731513e4b94750855a7c18d1a1f461994d555a44f3588c31fa6091b48d22ab7b90f3cd7f45)
(k 7 12 0x4bdc3038a8cb40dfb3906ba8458b2e2af904adaea11eecb8a8c11e6cd8790f4560729135a599a1ed7e254f74890347c8f95ed70af1fcca4d4f2cb12b4759681afc8b8e38fb256240c40ce35b98655c7e8225f451174ba9a4ccd52912e1ca79c6e9b41508ab1ee2cc94c0cc33ce5ea120679afd8309))
(br 143
(k 7 12 0xa2c251107bc54fd9c8f70cda9c0e521561aa71aacf252d1b391e67b9421573918655a44f3329c74588c8c183357ca1214b91a128aa4426e2ae119a84b067238cc330450a8c71936cd948e32729528c9d8e3256a5b0e727988c3c244a9a284db361e2167bce4e58e8669830f7c8ab2bb231ef450f755a1ea90f7559e687b06221c67b1c6971667194b61c3c2a68a50ca94aaae1341)
(k 7 12 0x87a0741117919238e90f8ace42770f21f1b9aa3af91928791704ca856660c3e6a97c241968abf647291fa7ca1226b09446961fb392072922a9cc464619a8ace49abe49ac2417671a0661a857e38d9b2929a11a9514b6a9ae799cc461e43c81ca4396071d097628a19f9f260c2435cc59193943d52608c584c46832b)))
(k 7 11 0x47481ca4284b33061f0905ac45862129f65827e22b5598f320691b2c2d622c33b85b93ef321288b0c94a121fa2f65a972d622b30b588a12cb449290a17ec44889355899b0971cdc43e5225a4ba861225cb58885ac469a1430916b1143d82163394a47ea7296c46472b))))))
(br 113
(br 152
(br 95
(br 129
(k 7 11 0x589328b151394fe4566a265fa26acb8b9514d6768723a4745d8b872a771547517a1845cdd179a9faab17a20d4a28c7e99a5aa0d32125aac5d565152d2b4266ce1b4fda795a41d550f0b22a848959d6734e895a74977292b3ac419b44bb9582b7)
(br 133
(br 94
(k 6 10 0x10e41d141e64e9fb344e9163ca7e4ad1725f3faac54958a31128b1163f90643a74275069f9e6aafd14a5188b11612c8b43a74a33689d41cb42a90e518874e91715a5398e43c5516f1)
(k 7 11 0x1091472d06d96a2c25a895193a10e9d58836a1ca31174b90ecb5282ab093dc7caac4478915426aacb4cb1ca296a08752d04418ab294992a8a132cdb5584951156509114cd55fa2d43a992295ae6d16a4ea0e5a28c8722c8316b2b196ad12e4eb25e2f9))
(k 7 12 0x514b5091a864ee514a4e88718cab9396f2d13a4c94a5b8a5264b73b9421fc8b5ebc62ef926a8f8a2a6a52c8c88bcd8e48c4ed6f1f729451961c4b750b94a50e51dc8ba298e2ac8b32cdab10a52649da8ceed58bc244bd7a5562231cabc26463944ae5e88af5e61ab0912343b1c3c92f8aaf491b963efd)))
(br 102
(br 129
(k 7 11 0x1153944fb145e932265174fcdc4b5374fad41ee5e8b99e12f51cf6a727e1618e1327b53c2ccf2d897cd49b092af54f0b4191b31c9b22e9f9bb2422e994966a4da160e58aa3b434d4455474386d51d3f53c2e822234724a85c5e5a2648b244489324d4ae4453e9d89f8b9fc3393e9da8e24a9f8ba6c4fa76a3bf66eab)
(k 7 12 0x2f557273144d435d624fb16460c558c5c264fe45d8a9f13ee55091f0fe728e565c5d561464d9624f8776ac5c1c5428fb948fb1d9309024566ab8f8d518f0991bf451956156819691748d111239aa2ecb05a9d6818bcb53e47c18a814fcb4b523ec96388348c5191524a7b539234fb2448ea2454fd3c8fd45ca0a4727459419f8939ae95a7e8396aad7b0b))
(br 151
(br 120
(k 6 10 0x19ea11461ad6ebd041bcd7afd13e1b5356388b31c5b48c5194e4f96395a2e29e7e835e93b2f448d7a8fb1c8db2df30b)
(k 7 12 0x72c544f98a1cab760c0c88bf45162214e4fc2ce57ec8c939fe47dfa8588327c4c93f3781ad417b454e89b5a927236b77283ca7e28451af5cb157f9450bda2be48b98e14e4f9e4a314627ca33ca0d7b158589f2dc871155e9eccf14628c9b3c8a726c3697ab74889b5a84ed22b77296c5b8b7858e50e50babd5ba44b52b85733c9f4590b16f154a6828308da9c9b3d93e274795bcde06c9))
(br 158
(br 120
(k 5 6 0x9db96363963f090a3b2e6a4b4c932df228d7b0b)
(br 145
(k 4 4 0x3e4ff17a7cc2c4b5f23e622fd)
(br 150
(k 7 10 0x22e85a7ca313eb508ba169f2067297aa54393624e6bc2c85c5d16ab22e39472b050e46c6bc2d174587ec7c7c97b0b217111113cc5d06a11660b127d8b090db0b8b865196609faa52d45893ec58190b3f4d50d77ea95f21966ac5dca97)
(k 6 10 0x294db033943e5353a8f95288fb0c8fa56cb369cb090c181ad42be9172827d7a50b951d7fa160ea36b2c18acb8ba7c3a8daf9079a771b45d420f24889136c5d9625ca38fb9612c9))))
(br 172
(k 7 13 0x45405e9969164b94b507f31cb116ea3728cb5acb41a4bd5296a728a513695a369db950ef18bbe488a3efd0b73f54a305ca6285b98b2d5096a4b4b5394cf305560bd8a93a26d3b72adc8a9ca96c5c4e98a315cab113a1d49d8a91772a1d930309f19664c0cc72c821e2b4118e4fbc66a3f41dc9f21d072d24e9687525aa543bc5f30b)
(br 88
(k 7 10 0x18b0310362c5c35cca529aa27d8b0b0fd888d7316122ecd7176a5354e513e72b165aa11aa7e8d59690345dcaab1ca475fe23ae5316068588749c42d46658555ca6aade3e18e7b32c8b939b44892e45b1612c9)
(br 120
(k 5 7 0x5b93e276772f4508eed77cc5c3262e4d58e47d277c8a6c9c41c54649474fcb57b0b)
(k 7 11 0x81c54e51157fa0685ad4629ca395aa17a8335c8fb956e0ef0b0d537c5c8ba7d6a40c425aa27d8b170873690245d3f0b4b91722e6f17b1f55cb4a8a8a555ca55e5a16f1f0de0da776a87732c6d7c92d4fc5e1227672c551d06fa9a869da5b177f855d0c8ba6cc523a2f62a585391c5cab78194518e93a2f09103408da5ec54b091da1cb616c9))))))))
(br 158
(br 136
(br 124
(k 7 11 0x40d230545af2399937142aac8e8aa9123999372fe06c10abcad7e1565545c296c71f9bc248fa5e2122adaf1f9b8872ac9f09543b0c9d956d591bf4234559f45935caa249521769b609171aea3c2e132d28e6b8cf2dd33041b3cd74abf63e47d2b2469792afd28a9692b61d5616f1)
(br 129
(k 6 12 0x1fb373349743c3f59aab1422a421d525b91d4da166d558595f90b2ac55a6e1ec121ecf018283a88970bd3ca7ebf1716e0bd3e90b2c9e5564bd1e5a5f89b2c61eeb)
(k 7 11 0x3c63e35e4651e5b0b095469526284bcb44b986334a96bc3e1618acd3041ae9f62bc5e613e62bc487d8c2cde296a473b246eb7e8c521ea518acf3ac3a94a62acc2ad9e09f5090f4bb3d8a2ad0f0ab43d9e792fd4aa917e878fd55c55c3d2e21ed75995f75a56132b08d142c5669820da48a8b3705893e4abaebe25d8b2d1534d9524688733c5292e9f62c3e1317)))
(br 132
(br 135
(k 6 10 0x3044fd04af88d60c5ca990b72c7c33ea659a4e8d95f094b3d525d1cca0aae9f958519dc8b5cc4f962798b91b11f589324fa5c2ad9ab3295caa1)
(br 120
(k 6 9 0x1829fc2c534c1549ca7c83db95e7270d74dd6928eeb9a8a132dcb1b0ab256cf548cf59885cfdca2167521642d6e2b4cb55a545b8cb85b95f31f)
(br 150
(k 6 10 0x54a1625c67aa495958cf1d70b818a942ca9bf4a3ac4528eac1505f31f09595821d82a5282957cc9c14643a5d8a18b89585421e475ce5621530b23452be58317)
(br 100
(k 7 9 0x46c65836cfceb4acac2459e32c9aa7dd609f62b2c6288aa136848a5c36bad2b170a132e2e938958fbe4244a35088da84cb47cf649c509971713651c7df2236a106d18a918bb2c45d375056e85c7d2ee5)
(k 7 11 0x958a5728a17cc9c4ac4ab5df31f24e45d9632e060fdaa996f9183038f92b394f3186678e54d5e69dc6c3f4a57c9cb1f0c5394d620c75a5c249d68b2448a2c4f31750cdc8ea56282a93e64e14195aa503085b5cb1306aa25456a9682f909761b963e1c4b112a7292e528d736a84234ca0fef92a4399966d52b062ebf)))))
(br 124
(k 7 12 0xbf609fa72a5a8ec0c91992143455455224ebf60881996ab48c5093b81a4ebf26693b25ca49c38d44a905d90ebf52956509364bb065b1714148d5249d236092372865c8dfa49de20a36aa846aa5c8faa46b92e2850e27cd755bf44a8ea389faf10a54188b21cea25c8772b065b0b)
(br 120
(k 6 9 0xa915667acce58f97b0f25612a4fcac75af491821d42b72ad82e596865a7c9d9866589fa647960b963b0b)
(k 7 11 0xff0bd66a5a25dcb0b0ab549ca2ae0617a254bd32e2eff17a29c9f91c2d92197172a67fb942acf24dc0e3a7ece418335599ca1aa59a85fa0c325aa15ec3c3354296c5dfe4b4355563ac58e3ecf87a443ae6e3ae5a1ab2d8ba362ac35556eb156175d6cf87a843552e3356647dd74117e55a760a9a3aac22c8355c5dd68e8eb045bae6aab14754d569b87b060729)))))
(br 146
(br 120
(k 6 9 0xf947d0f24e9d9ae7e9173e6222568bc461eb11f223ef98884396ef98b84a9531187afc8f9691a62e7e95f1af278892b45e1f2f)
(br 100
(br 124
(k 6 7 0x2f50b25e58c0c162638190b2c65a9d0a3274c232c35af523152b2b0895204a18d68fa468222e859dd1f1224ec0d62e5)
(br 129
(k 7 10 0x3ac3889daf49548d645396e55ac428d0228dca146816692f1caa3136cd48ca42451f5b8c74dc5e86b488672fd03551361649b2f95914ecd2190b0c73b63d0d1f8a8a31e49109f13ec72dd7a9d0815193e5589f63b35d741)
(k 6 10 0xbd1233362e4552f117a8b357a454a0cb4bd72bfc919d68a895a2e9128c91ac4244815eb367222e6397aeb48c6584f956cd5ed4491ac44ed8e29f23454eb5e8a71572372d04f30b)))
(br 95
(k 7 12 0xfd13b4396e1ac8108d44996c155c0ca3a1e4b5ae47cd7638c71af0f9591779821cab42cb78a9d62a5835581c44454fd46857c55022172d394fd5886b9cb1f1565bc0c35e2a51c8314ad796c2e824b51f2a62223f2d15b0322c4396e9d096a8a36956cb8ba163acc7157558191542ccb3acab8fa3582f9)
(br 85
(k 7 9 0x1ca7e8c396be41772d7c9033e44b5f288a1ed751dd4488e545e1617aff17b0f2829b93765c0e520f26b9e72b45c9b9670388b342bd524b5ca8185ec3e5221e4cde72b45c87a2e9bc0e223948bd14fd21649d1f8a88a982729ae074123e8896260cb5f359)
(k 6 10 0x19a85c448aa1688abe30511438cb1af2d196fd58be48199a0c329cf2668eb51af426d0e7f866a359f0394829e570b0a9978fa33d8b030cd7989798ac72ce068d0bd1af2b85875a7d0b819e6230f)))))
(br 143
(br 170
(br 124
(br 95
(k 6 10 0x132f14742dd8303222fd16e8ba172d0a11464c98455bc4c13f8c32adfa5bc54558ab3f9462ad5230cab7e881aac21c73a3cad6e50443cb61709)
(br 151
(k 6 9 0x216af182729fa50cb73f62a3065aa11cac9096c5cde2bcc632cc73d91b2bd9eb52162a4fd42d4633d1721c5290ec74d92d4756ef1)
(k 7 12 0xfd277151e260cb416acf8a91d96878cb61288909a085a8c232523154b42456e1527eaacb76b843aad96455113f59ef1aca5435d42216d55a91726a96c2cb77884b5371725ab70f196c2d9222ecb25a84b24549fad755a8c4d5e27e8a19fb1d848a1c2425d8f0b3f65ab1)))
(br 132
(br 95
(k 6 10 0x10b4ecab0874e94742c8aadd2e25460a95532b0469533b43a16c7217030d6659465596e5493f85c5c8b8fd32e4649e76e5)
(br 102
(k 6 8 0x4b937170839fa461bd2f0b22e8a982162c791a1c7e8a96088d50b3c5489514260a82a995a2e284c10ce43d0606ab)
(k 7 11 0x45c63c2c5084567685b1de24ed4d02dcee831564adc9fa9a25dd6c322e3c50f3261613b42cda535154ab256e18f0b2dc21cc28a9d6abbaa8c558eb4b8c312eab0b72ad2230cb71123bb152f2b598a2a5c4d9564b9669110b40a8c25d2aeb8b83ba34324f6b728c8712a7e8eb6286b22e731ae4083f4a9ee16976393b1e3392762dd0ba694d43d046288785c8dcab1)))
(k 7 13 0x4544be067ece460941305ca1ca2acbf54923453342ad9acf17e2a49b33c36952ab66b041e4a950939488ab60bae072923a1562ad7a63bac63c761618e75c2c33c996392f5ec55faf11fa7885fbf49daa6f16389caa491c2c62952f10bfa6891a7672fd95a2f11)))
(br 176
(br 120
(k 6 9 0x286a08ab33e6b15266454c5a0a8b1116e4ed462ac55aa4b75fc249c8a939511a293f9a8e58e92322eeb4fe5b0b1f228b2d4d57a2f48763a2217b4509567cd62afd)
(k 7 11 0x19b2919afd4449a9ca7e8951d6bf8abe4668d53954d22e9dd157f09095bf6223f4142d75fc55f21ab291924ad534509712a879588d3258ecd84c8c1ca2adaf157c9454e61616f1547529818859d655a8c2a49fa5556cd1862555618e95a1c95aae864ad3b5ba16bf84d04286eb94a167e96b2ad0b45c42e0642d8e27f0b8bafc4095263b345b8c32aea64acc7918a6b1d3f8590b8ba56132d))
(br 182
(br 120
(k 6 9 0x2a4e518e5497b114d4878a9254bd3e6222dc91a1c4aaae134119e75946444628c56393f3ad2a4fd2372c2425d8efd58ce49f83157a3ad2b39888a53e4958e8f99a93312b3f0c787cd62b59)
(br 160
(k 6 9 0x54e072913379c4455a7e2d636f90f6858b112ebf618a692e7cb24948c6bf5b8c13e47295d63c8d0e2ccf90ea27ecd6aaa49fa555709)
(k 7 11 0x4a4949fa8abe45154d5899a5357f091098b94d7cc447c84ae9afd1e74515645d573cce62218e72d143f475b152e64ce4324a93968abf0d59492b2acc99cb36132323a60881a44a38b333ec68d8cf3f4f2a11474e606c19494528b2b29ae5848a2aad0b19e91aa685b1c156799ccae230f)))
(k 0 0 0x0))))
(br 149
(br 170
(br 136
(br 95
(k 7 13 0x41c3d2d456169d1024598e06755a347f2dd2a2944b94a810b74bbe4589565ba54aa31c639645ba553b0908b254aa3f90f31e16f10439d7093ccc746a4e07d2cbe56ec11513c61e3c64e31c2ca961255d0f0f6c796aa42dcf39b84eaf4c73543e88b2a4f63c9e630cb775a568efd)
(br 88
(k 6 11 0x43c4b9573909731d0f85cb4339173b94e438c55088d3161e35cb725a6ac2c2a92343cdac54b88d55c24558ab18697354c59184bb14d587bf4558c7858c77e8c722cb312a36a5d8af1)
(k 7 12 0x18f2d067c9d1b2955262bc446a160eac754c3c316127e8cf8193b859090c384cb5424b51523a9dbf4f3558cf12e870c579a1675a7cab7890b30c4f987098790f45427cb742d8f2d12275a1e58d2d4558ef1aca548a9fa18efd9186bb1e1e2a50b18633ceb4f96485b1de32f)))
(br 132
(br 95
(k 7 10 0x204971324e92e591324b9aceb0ab1028785843c2cb09aa60c5cef2d0c15596e4fe17031579189710f278586342e2ecb1164aa1e7588b368c10872eb0d522a497304eb5b885a468bd84c10818aa64fe25b234d5faa1)
(k 7 12 0x12e63885a7de32d40c204916490b78b2c3f66a8aa82a118e10ec74a95635c87a16c74b853b2462a5c4590f5d98e4d50b3f47ea72c54bcb4ee2dcfd175264fd4bb15423e4eb10ec9284ab65ac41622ccab60c3c58b1e5a33c2062a60aae060aa7e8fe6092eab658a906d166455235396d1a62d5d0f2c260923217154c9fc91bf542cd))
(br 124
(k 6 9 0x10b03c6b2952c6bf29ab196c5c2d4c13f65a25b17162fd658bf81c7432e2e10b7896b611e3594a8f1193030f143b2c859fa32cb735cdea197852a5c9920425e16f110b2dec24c9faa13057f15)
(k 7 11 0x103066a0491859fb3907f5e8619564b97e2949f25d8f2d043b949531d964bc638febf5ec561617af305faf62b0b1155ec3dfaf11fe0c76487731ca75a8c787cbc19ea15985d264c15391555b348a9565bafe0729))))
(br 176
(br 95
(k 6 10 0xf1142f90cb8ac5c8ac0c4548bcb5e30b0d64a9453e941818ad27442e82a5254324f1a8a8a7d65891d14516462346d94c554248d0b45e5b091fa84a2a3f646a0884a9485c55e240cfd42e5b11)
(br 102
(k 6 9 0x2f6467f9372ae0729103324a19b8c92acc7a0862a2aa191a5b091fa968ab98f09142fd91833e06859fa9519e85a46d54555711)
(k 7 12 0x25245622a1206b51f2c913e85a22f110b9691125b0b788f922b230bd216cb8aa22f197a1c123a89fb1d0cb5a94291c55f24dd4122b2d8487ea85235043ae12858eb7ecb6221971523a969e70905db5cc74695262c44fd0b3a5d962ce9763c2de2950729fb1d7c88e89713e164c54bb1e5b0b788fd216284ab12a6a98a977ecb4858c77e8c735d4a31c9762bc622b1)))
(br 182
(br 136
(k 7 10 0x3f5092c48189579b3499aa2425aebf1e68a8f37ea12a10f340d094cd564cd7f411e618ef38a862b1c79285fa1aea3d44abce46a98b4184c8c2f57e6687eb5cc5638668f3390b36ad06130f17e1f487b5c7987b63afc7cac54a4e4a133c8a8cf59b1c469527eb5d2a2c58af1)
(k 7 12 0x2067ece465827cc39aa16a112acb8a9397ebc416650937659be2a9abe4142bf8a9fa7f8315fabd87866a5f3710e559fe3359f0f81ca451646a0891a645fd148aa1e1aecd91cd446860cd4c566ca6ae4d539253371562acd659943418184a932bf12aab1575f8b13c8799b885afc75ac59210f0b789f49aa827e89aa82953fa846692358b159709))
(k 6 10 0x13ec725d6242dfaf120640e1f2914278878b1c8199650a2c598ee8193550a5d6243c67a859b0919a4684252a06da7bf56242d9b2d4b8cd424a6bf48498266cb54209758cb422c4ecda9758d35e311))))
(br 136
(k 7 10 0x2551525e5fd54c51274b6aa62a2a25b557eaf409127e8aa13c65e1e35558be42c54a62a5a35c5f8409fd9b6d8a8b12fc469e2234f1599436d19ac5a285f9532d12a5fc54f31164da361fc9b9dbc41b50f31c4b956915887335d7f09aac5c196a13d8639972f10f8ab353e162a12fd6e304f910f66c555703)
(br 132
(k 7 12 0xcb11765c749d9972714278cb45162e12e799a88da2ea11f28bb2d03b691d197230c79dc6c4da5a65c5eaa1963d917270c54d91665c5eceb10e54b61e3acaf116a119263b2e4615645a84cb8b8b707f55c5e06bf0e555a36236e5454b6cd48783db964e1aeb327c45b9647575083bb94c7143179d8679570f2be62c5e5a09baa98f17658ab13f1b0f62853e5556155c5606cd)
(br 124
(k 7 11 0x60cb53b25a7eb2c9792f96c6c1dd450bf609cacb8e854d345465e5fb542dd7ec196c5c27d962cd179d93b22f637584f8b327d1a1832d4d96f558d865a7c4fb26063c5515047fd844ec5bc6d9e15d9627cb76bcbd2a08b6595e50c8c4593b5088d65c5c305565bc0d7f15)
(k 6 11 0x12f81c5405e9fd9b157f826cb764cbe067ece443dfa43c21f355997a2648eaadca8bb35fe43c1e5d62d4c99dc54bf16665853937153d91710260ada396c31555b36072908aaf61ef1)))))))))
(br 107
(br 149
(br 136
(br 121
(k 7 11 0x12aa90b72a40e4b61dccd2a911277592e2161ec5f93a542daa556b52722561214a7913d47556957e84ccfd4aa4aab66856eab392a33d15659b356b3716a18f1507b6392b09315620d739097598eb4fd44a93159b231564b8b51fa9f9e84958e8d18ec55887b22c18b5b3da7c4f9163dacc27ab54693d7e9c24754154aad2af114a0fd4aaad9a42cfd4b8810fd3da556a0a599aad52bf)
(br 133
(k 7 10 0xbb079a083592f5796aac334b55585ea5ca38bd22a953e6aeab968f9162668cd7c8974aaae1e7318e5a88d294992722562a51e5a849ec8497e3c96a875d83cc5487aaf392ae87cb4488da5f87966c25572308b2a5fa5a9092d68216b2f55ca3a5f1525ea3aaf09919092124267af92aa256a2acc542a8c72a439a54f245d361e2125898f470952c4875593d2c52f571f225ca55e9522ac8b162734ac3e5ac3)
(br 132
(k 7 10 0x3c4bf43ccb22e097a9bc53e5bbac8b83a8fd43d2b3d336a6ab08d5899621e952a5562c45f96218d2a4fa34a975c8c4be1e8b8919e27f25cfd4f93d33466bf4a95581ec7f4aa842559aab5bacc2ae6e789230959ebe61ec3)
(k 7 11 0x1e64612b233daecb31661668d3852a54aac22c7f21d52c324e5b9230b1a8c3d223ad0f4b55209f9189f4b97eeb25a87aad9a17ea50b191a2e4fa548b84392a591d655a2eb1a8a3461c9c5995661aa5e2f917e6593d558b53c466aad6613ef12fdd64cc335565bacc1e67a97b0e1efd))))
(br 132
(br 101
(k 7 10 0x42c336172304bc2ce62c47f3f5663f5863ac5e9624c9fcab9d6c591a843190e166ff48d322cd234f87f61bc4254b12751e30d162166d45461be41ed23233ad3e48cc34bb24858da7e8fd4b91f28258c2c59bdd22ab)
(br 80
(k 7 12 0x3f98b231234f96e731f28a8cd2dc8d0f30b3f4e61228d0ea21aa646ab10f1ca3fc8d323f556bb22a4f53136897455161c4c53f4f62c49f1ec8b75bcc1565d2477512b613687107ba0a625d488a90e2f98787ccd4174519693587a5498b15fac304f9fca9282b7b08ab26a72ac4cd38845a34b74c89a85dc3e5e8ba55fab3)
(br 94
(k 7 10 0x1355990b619350b13db15d612a1966a62b0e1e0f2628c51852a21ec558b0e5a9724679897028cc5fa9d2a586bf22a18a7e8f2a73d89713a4c92ab72469f75b2448d15af9613682268258cf61e255654d4b13dc18d922ce833d489354c5faab)
(k 6 10 0x10f91952bb21625487aa646ab2463dd56b3087a556245dd63dc7ba642c51b175990b619dc5384a9532355843d224e9528715262a5cab61891c3c9722ef112e2dd222829554aad671f))))
(br 133
(br 124
(k 6 10 0xfd17f150e530e4e99d045462b231865462b0f11f4b80fe6f589314ca84bf5d8abc8c5492f3310f55d9a47d2e989cd5614255a54548fd4b8b1acefd50a1c545317ea1ebf12e4eac5872d)
(k 7 11 0xab96a732325a255962acf35ec5443dfa156a5969514e52d9190f21efd4943c99672a1e96d6496a462f61f390a12acbf96d862ae11398a85097afd17b154cd7ea0a4616a9f14ac70c34f8bf639b46193355af42ecab9185ea5cbb0f77eaace649c7ed1d6761a565b31))
(br 135
(k 7 10 0x1ec4552d5b9cc48cf6f10f119a4b51a54be646ab0f12a2f99192922af13e542055afcb12abe65abb04ea85fa12250bf59a0f62c4de55cd4669631512e668bb1fc9758cb5f21ec3f63eab0feb178acc7c9c20972449af98f9293c438843ca5fa8a843aa65af9508a90792fe52fd0bf548a996a2a4b5297ebe57ac3)
(br 127
(k 6 9 0x55bc40e17bbc56698cb42472d285763c47896b2d598fd4cc7caf5561667cbf4989f32d65c5c2ac7bacde23f5f22d4c31eeb31faab98898ad4fd0264ab4aad6632d12a919f22c4f759bc5971d)
(k 7 12 0xcb2ac3865a788e155acc10ee15d8b116ae155c8c47c45a85e2f32466592d3c56648d5604792e4fb2c2fcfebda8c8dd615658942b0855af4cba8c5450a3ef10bb2ae661e32575cb62ef91e65e9c27c84e57af364a6e23e2fd42f378817a8b2856e4b53eeb0f996aec5a89f64b2c32e52789f2ab2a2509514a56a2565a2a2a178ace2efd))))))
(br 143
(br 124
(k 7 11 0x21e6f1ec489469a84a9ee51a2451a1ebf54aac424ab4d455aa646c31098ba6a2ac5599296c5dfacb05fa8dfa1ec8498e4613d418f159946fd8b86f2122a54331c8c399124f5531755bac2ae1e7294b43dfa2ca72aab412aaa5cc445d53419873d848cb2ac32d2e559cc54e8298a0c63b0e5b0b)
(br 139
(k 6 10 0x3ac46aac6497e789112b2f15594b4b4c9222ab658a30b52ae97294445994655bc5d6fd06aaa556395153f4c5658832cca32add7090a5aae7206daaaaceb848ab0ab75a0e5b0b)
(k 7 13 0xc33f50b0f31eeaa9233ad7e9eaac55a36c3888eb84cfc42cf330dfa25b0b3f418cfd4ac24849fa424fd55b2c18a9784b0ea6247093f4c31fa1fabf141489557eaae22f31fa84bae7ebd087ade127e92313d558ab3c56e2a47bbc49e9eeb570c4461a463c56f0905a9ec9ebc5e6fd9f8fd9aacc3f5d643909618cb30e16c70788f187add235999612387c258612f2d48c4b5094bb0e16e5)))
(br 146
(br 124
(k 7 11 0x2fe4ef117e91c54153230afa44a955ccde248e2af70bb4eca1c8c0ff411e2ada1b2e2aff1e28aa5a3f49ecb49d95e52cee56bc5d6296fd65c5c22caf5f84595eab2fe822bcc7918bb0a12548115a91a0aadca098af696bf7e84ecc4c32222eca903aaed52c3509633d0f7458ab9194354d0620c872748b61afe5b0b)
(br 133
(k 6 12 0x2ed1132c48d92878cd4197e0e15faa470a625f9532d262fd22220c7322e62cd55af47585597ecd13afd98cd47592d455c232cbf0bf41cb663170ab43e2a2ac3ba8646e5)
(k 7 12 0x1232f48d8e191b9499854aae462fc9197f150eb91b346383bbdcbf54bc48a9e31779c442fcf179817b396489da54a59dcad78bac70851bad92cb8bbf49185ba862cdc32d123b0a84799862c4ad55af49d8e191b962a142bb3cc8a9239ca5acb8b8c90c332cb337bc42f586285764b4a127a7bbc5664d51731d972306694d4f15272a673d5093565848953234b57aab8dbfc1cae19688daccc33ad7a45e230f)))
(br 133
(k 7 11 0x12d444cb116419114b927648cd9197e3350924efd55af41b5153f54224709454fd31d9625e5f99b230bf41c5493bf57b350ab5097a244b54cd96266a12f57e2fc4a97aab1425a86d254bd559cc1952a254bd5fa0e5b1712717a65c8d9a16550c9d110eb4f8ee2fd8f23849fa11612a8b368954ea846593361a5c7e8daab0774e8eb6694749dfa830c79198624efd41afe5af9)
(br 139
(k 6 9 0xcd166558ab2ee4617f1118abd7982c58aa116e62af5d62ac369d65189128d8ac965c24a19e6212c92d52d9ebfc28c91558f148d76424f116f2d0bd4456f5519ad575996f9)
(br 141
(k 7 10 0xf34ec335e7111922f4954bccd5082dd7aab26a65b24728fe5ba84da3acc90f330d7a72a858a26430d2f72b2de3091863c5962852d1eeb51eef1598c92d4cb4b58e2ccab097599572d053558f159a85ca18b09196c94b57aff)
(k 7 11 0xb74b1caab2ec55c8cf312d91b2c1924d556bd798a1be4335661d67f7c9caa118a9a9d6cb0759fd2a728eb9a8f332ceb62af647091ee15a9aced337f87ebc43c4bf9aa843fd923f47ea0d7ebd79c545f98e4b5f2918619567ebe5ee0f77e96566cdcbf31de711)))))))
(br 143
(br 101
(br 129
(br 145
(br 112
(k 6 8 0x9ca536d0e594844d065f5507ea1cc79595b311394a8b1255fa17a872c49ca553a21d83611ca12a72a5dfb3d)
(k 7 11 0x495394c42c532182575585a98f4f1cb5758d0ef90c7a98728f260afeaf29031ec7394b6627c95317f4555ca7939ab957a2a1c43b1e130b08f28c979893d28ccd948a11321e4953da5e12c512d4f425cce53d474f55f617c89ea449ea845189166d865225cab21c8912e43ab455b342546da3cf4558ad2eee543afe62fd))
(br 160
(k 7 9 0x1294d45798e4bb847ca864c4f99a8e504da5d931570a1c574ce7b84ac752e12e60c744bb24ae305294c4255c315a3aac989827c85722a7c8acaad82870f95597a979a8c11ca9770b0c2134528f2d988e5424accb5f30b)
(br 150
(k 7 12 0x58917b0bac75b04205365fac2678cf12e979ecc375861bad832911730ccf62a1709212ac962b88aca349b42d82f90f213729438972c48a98287b08e59eb848b9177091d0e12f52e6792b55d1dfa0b5516ce8731c106bd5fd4c4a97a95d1e1731)
(br 155
(k 6 8 0x84b144c9929b22ae1262649315fc5c454fd98a120674d9fb31a3931137098baacac97e4a58a25c9e95c72afe6a455c2c3)
(k 7 10 0x97a1c26e2e13670cbd0e831463e50eab1394a8bd256b21cb291caf997a5c7598242e12454e5424669ca84a0472a12a1156c17c92f0ab668c372983353f427509a2c2e62bf0b594a121fb394243d99e61ca5d64f5251098bd0c94bf5f23844ea1272a6c33d8a12e43b0c43b3dfab52fe634b)))))
(br 124
(br 133
(k 5 9 0x1354f44f5e210e63cc4abcf6aa4f6830918f1b095b0eb25561254d1731c7e9635acae632d)
(br 126
(k 6 9 0x1292f46331c4bb0c4bb3c4ed5661bdc1572b33931489314f6664ed292ab3115a649cb3d2ab2d84b9c2d6964cc99d5523579ca27ae514b8e87328caf20e7b558484d97e95d5484cf65b17)
(k 7 12 0xaaf145c669e31b26f152360aae775c243c49ba4678d843dd8655d062a21ceb10ec710e55a442af5552e2e52d63738c92b50ea311751917252a0b9d2214ae721d8e9b0b39b9ee4398e136c7739fe13430eb5052309567bc6c335)))
(br 132
(br 114
(k 6 10 0xc31435f94328d9291c5c25de210f2b31e470b216a089ca52a0a8cc3ad8fd598a31fd0b2aa48942fd9189dbf662e7)
(br 99
(k 6 9 0x872470b04ca5d2385bc48592d21658d562ebf12a26cad4754a194295469b0a551ab421d5abfa2820ccabf33498a545fa94488a356ac6aae7)
(k 7 11 0x2253d27a5592e246e725d46c92b497a1624497558ada2a8714297618629fa9791891a3c21d3a454febf122454feab28a919863992d107237e885a0d23142c362a5d7a25cf759cac508336aaa340943255361625e8c928473d850345162335024744895ab14ad55fa2a74509551cb425ca54c546272aba8d2b55858831665ea5c4394625ca34ab258b17)))
(br 133
(k 7 11 0x3c439e624c5e2fd1566190e3c52f390c316b6398cb439e72262a396c5c4453a6692b45e722fc17f6398b9c4e657237e8e127a28d7e28e2e59e573196825e572315a28d7f3178af40cd98a5e5a25de20cdb1cc5ce2fc1e52d98b9c96a62f15188710ea391b1c2d4c939d239c89915e4b98e51cb5e2e5)
(k 7 13 0xbd14161b951145c989e204e6bb2373b1c4b98e51c97618b30ab1e66219a7599e7a9573cae22146bd0eb588eb51a040b3508e548d151da5851b9440abe46234a5b9dd72909b2957e23c83246874e9232fd5e1395857a4acccb327b234bb849b95d5152b4e646515ce1069d246afaac462efd)))))
(br 77
(k 7 12 0x2a5e23c62ef32220c32ccc194b95e70f0262e73cccf11959ca3c4649e2f314b4b4e79489ca94b178bae2efd21e788f18d98633c378c93c4c71775c2425a9721225e5ab702ea5d86a9958f31e2a38b8f143cb719ae70b74c5e2a3638a0a730953478b05cb0b0cd949291ec4a61eb76092916a649e663129384c9979e67b758b73851718266922729e661a5aa1186b51225aa123cd4b72b266303)
(br 89
(k 7 12 0x4ad1b0953da2e95a36b53dc0b13dcfd2b0b695c6de6f111178c3c43ce72d5229890f13f95b9c4ad323ccf661ad62212b738f6951e63ae2eb178bf42d5c230475a8ccd94895adc334956789561ad663030992f4c345e562c4c37585899b2b4ec7b99a8d9192b1dcb733cc3878b72562c5d71733de309)
(br 97
(k 7 11 0x879cefd4245a94224494cad2f0309cc0d0b4892b7e8a143e12bd0e71317e8bd84a5d6251b94445099f90b4257a7290b12d2f66216a952a622fd17a25ceb05d4baf4a950c265683073cfc73cadfa3f4b512d4baf45aaa470b9616296919d6a3384a59d652e5651ca4519423f497b952e25c94a8d6b318188197a15279254b1959ca9707b3ace551b248199225ca995a861277)
(br 81
(k 7 12 0x11143c52c84a9696cc498c8cf70327a2a4e54492317a72887a19954e28491ab63968284b24f125c649e217ac9adcc4ee2c23252384923212c94b663030f152aa4325238490978b9484a5a07598c25113c4ca444f15143d94b0925c96cc4eebd41c2c27e3bc2d095e8f10bd9492d78bf4324ee2f507098b83d87bb09dc649424b4c9b0ca427e77648b1324bd96cc4418839187764c2606eb)
(k 7 9 0x445031923f5e2771fa48e06a70e5206c185878c2d6e1e30b57a0c7ea12818cf39873b1d1e57895c24f325658c0c5e8b142c58bcccf819cd4e3f43f4f3030795ec2433e0684b1c212bd9e881b3d9aa727e848f125278bf5098b8a10bd9e9e49581abd06eb))))))
(br 129
(br 100
(k 6 9 0x67a163f49899e9d216e5ab9dc678ff48c469372f8aa1c395f2918bf2c42527f2bcbe2b371628a89f15dd6679153accf948e52449ba86fd7c8791369d0c542cee4da466317)
(br 95
(k 6 10 0x4dc552b2b4e548c72a3b1717a13a8313a60ab50f0b22a7e9316688bcc44d9fa518fef9728e52668123a989b582ab1fa23b314e8f91fa4dcc5cac3)
(br 85
(k 7 10 0x12322291936262793f92385d3c2163fc8dca2830b60d5c858469363fd3d2ba0bdc54d4b96c5c339ee27c88a626715d9a06735857668ff7ba342059a3fdee9b608999ee4e4ae8d2667ba6c254b17cbf55e1e467394afbdc546461b4e58ab34ff37)
(k 6 9 0x4a44886b60be4a78cd9b8eb8b8a599a478cd62a7d8f1110e8bac472a567b8a5a7c98b962e07faa9cb4f0ca95d5c9ec5e460ae979fe7b18a4d91ec31223c8c56087f5e8fd2629b8ba7e6ea1))))
(br 133
(br 115
(k 6 8 0x39472836b94c708745d9a9f60ce499a5a49cb3ccd8f1112d13ecd5e896a6767638c1334a9a869119a96a8e2f31)
(br 145
(k 5 7 0x70b94f91319a87cd147cd5e568705e9c2c9ab9dc7088f21c51cbd7ec7)
(br 100
(k 6 9 0x45ce51ca7712a385415e84ab85cb1501dece5fa74795e896a8c918bcc44552245dfa4bc951413ba8dcaf9)
(k 7 10 0x1470cd60c9cf71273dd832b22a669eebd22a4adeef92ae28c873068e9387ccadeee50ae21c9f72843d9c43a7df21bc5da0ca38b88738460be6563344fbe441947170813e5832b1173ddf21476770b95572d25a7092d3862e117aaa8c99a6222f3141a757a2ab3317aa363845d5e31e83151823050645c875dcb5f2bf))))
(br 127
(k 7 12 0x1353e49a9834bd3d7ca7323027cfa468b14e92af1a8cac2c5e2146c95e89dbf4509622ac4d98491a092d58de2608f17bd0df3151ce63860a5aab32460b9c156f7598eb2cd2af1958e7075a7cb39ebc66a45473bc496848d0de2f77cc6c8a84da7b534ac51b844ed537ebe65a4e451cb5563e5391517e8369228d9ccf49cb3646272911fb3d0c508b7cbf646b12464e551a1a8d9317)
(br 126
(k 7 12 0x4c4f11293c6567cc8cf70bd489021029dc8d621d65fd2d370912759e5989d28dd6e710239c8d48881509d7239494b3dc2bd565f88b2bd1a2bd921933b96ac49d84fa2c9daec9b368c92ec43a2c36a6cc2a11594f6ae21ca33dc54d232cd1ab1a2959a5a45f227a5892a56a2caf1d69b88791a8415f23438f251b242ed4a255378a81e50e2555f5191afdc317)
(k 6 10 0xf1444136a1bc586e545c4cdee28cbf064d1d0e31d474dd631b1427889b4acbf3c686f78a858d0c7ba2a9130411b437b98246dca4de2a96a6e2ef9))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [92, 118] [104, 116, 122] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4) h3 h15
