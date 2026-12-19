import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2`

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

def rootR115 : Nat := 0x2000000000000000000000000080101000000000000000000000000
def rootB115 : Nat := 0x107f440000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([104, 96] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 118
(br 117
(br 98
(br 85
(br 137
(k 5 7 0xf92a4908992a63a80a525d2064590640d4b4b48daaf5d8e94b2af490ff414a61e89)
(br 95
(k 5 9 0x42c94c1c18e865988d3982795343859258187340e0f1d07347e8aa394a4c8a92660f01)
(k 7 11 0x8f9cc2d0321687bd4fb2927c853c2e731f1fe87a02a187324a8f92739538a727247e023fe3a879de0f4b2729488d1e6b24e62e0af928b38fce411b1f9ca5a92c06162cd1f25a92d0e1e2668d2b494c04808a0ce64b4b83a1c4066e43c5994f01a19393fd0f03c9dd32264792cd1b018f8678658bce4468f2a1c05f721)))
(br 89
(k 7 11 0xf9226a58c72247fa0e80ca489be50a4752123a3e489979d5170ba44ca6064a52154885b1c634a517216879ca4c81848c85fe40d8e13c2ac0c94a15124c4b4903baabb2918e7f8c7a1c84ba4bc85cc5257b86531c6b05722cca4050342d8f211026391ef725a4690742cca879c91f24b0b206859ff213dce699)
(br 83
(k 6 11 0x734950108b1ce3a40e4b491033aa2e43be422c872cce48d892a430b45d1b1393cc1c8dc4d5e93246899065ac87d5c8f46da6991137c839c7d0f44e0223c9097e89ca606cf)
(k 7 11 0x1030ad8fc0448636fb103130f9404f74790125647e02935486b3ec80a5e7ba3d4ac71139588f26e738e847c0480906995490b0a991c051310740cf98e8969034ae3a8f809cc89a16496068352afc40c8b20df61069189881c95012fcfb44c8388789a2c50d1e40c85a2f399ba0d4a1e485a068312f8ea2e4de36fb10e11f39404f3070ad8d91d40c4d26af))))
(br 122
(br 84
(k 7 10 0x554790eb39055d1c5793f1b898a71669d09f89a3eab87c8491a4248d1f28cbfaa8286754f91f619a4a2a72993cc04a483aaae72113a2a0ca1c3c428f721ceb3928893aac8fa56c70faa325e91a4ebfaa87523c4fc6c21d869d1332424397f3d3aaad422ac31e729e8c324c8fa9e8a850fbb6a7aa487da0ca7a29d4f311)
(br 105
(k 7 12 0x979d5322728f529274fb2c242a78d98f2b12627ca73a9395584fa9d331f27e8d8a723e6e495662642653f5913b51ce63f0b09f918b3858559e44c8999ca8e3f0104ca8cadaac51a3e3e0f31f294445397b83c90e8f9ea154e12d515328513214753409573959c3c5e9322756647c9ba654e28e50c6c59a753e1325d20287a2493a7d5713)
(br 133
(k 7 10 0xa713953c6c41cdc35ae4a1a3c4489f9c89ccf54b3c88323ea1a3d4647c9f89aac3dd1ec726247d1d9f91d087a590b2587a5a18e8728cf747428e831f4b672b30839d90e2745c9d53e14988c9d56494aecc41ccb532bf)
(br 147
(k 7 9 0x898f747a7c2427324d4ac712b4994a18f210ca18c6b5cc4d3ecb1325091d11f0120d4a173130ea214c7114fafc4ea3e47d1e44d110fe1953e6791f0165888a7d1d133015fa8c9b850e4243d01519de3e7d82929d2a9433fc457e2025d19e46d11404fe8926a8fa7e26ab)
(br 154
(k 7 10 0x11e59a443fa9c7ca72449135ca7c50e1e2fe0e2364f89aac44ccf48893102cf5187320f39559f45188da9cab448a32bc52e0e89aad22bd11243d137c880ae487a26f93088fc045fc1ce69d20e41c891e489be55e11e8fce4f91fd4e85)
(k 7 11 0xc307310e7bce51ea510a18c839c90739a7c47ce62f48733e962f4cf9ca8c1dd123988fc1c3b91f47c3e72ab2369791341e9627c3591ea5284c217f0739852c1d0f9c9131574b1465089f52984a3a368fa56808bf839cc20c8f578772428323d565188da8c991ee51ae54b3917e619422249957a16867f))))))
(br 146
(br 133
(br 156
(k 6 9 0x41c7fa9c28e0e9ba3c40c7bb1c9e946ab479030ab9cd3e7faad4f4308f4f89334d5614a6b6388ba3d471f09f47cff358968ca9111a368aa892650e5184c9724d5ff434ddeeb3)
(br 92
(k 6 8 0x126a5a067511ec7099808832653ebf13e296f73a8f746acc8fa96398834f89f8988f5190127d7eab)
(k 7 12 0x912a7310aa2cd433588d3cc0455881d0d4e50d4b59c3c519664057e528a524c9f8b856cdc9d31d0e0aaba88f46a7c5197e20c2aa7d1a895585395e5f96663d1c47ce70143c1ce8ea1a96266551953a0e6419674718e8dd0d0a9f4cd64b7850dbd273a8a18e9432676f52c28d7f274f855a3ca7089264ea146554eace1e2068f3fc4f9e55b49)))
(br 105
(k 6 10 0x1669f2b42cd3f1313a4ad1f0f10627d965391b5089f59897b2cb34ae221fc4ea369f89be44f91e23e4e29c95a3cb3878792969da7294a8e3f0105593f218f921659212929cbdd66ff)
(br 147
(k 7 12 0x95c4c899069f0f923a3ea310e7b91140d1f51a3c23d4a20d5ac70a33b90621ca347b0c40cff9b80ef5943a420ca7751c04ff8f847d3ef989aac51a2213e9d31cb923d1f809217fb2c27e224ac519069d13e8f89d50c4df22adfe14a50cac2853b1d8195506551c7e02bf)
(br 154
(k 7 12 0x11e1e5264fae45794e559663dce60f2a72ac909eeb39ca442245795659a447abd0489263d15643956960e23d122478ff4395672ad2d220ea320ebf484f73987bc4d0143c5cc1e969d202949f227c8720f4113e5794e799c8ff0b39cc1ca191e539670fb4a1483a1e41c2ae4301ac8a5aac808b387a8e521cd72297137c843ab42e661a1e0eab11e8f86b2768f83a8c7f8f78793b52ca383ace728d)
(br 161
(k 7 12 0x1414a54715aa3c44518a761846ae5670f08fa96cb10e20d3abf2ccab4685991b4fa145f99e4f8ff4b89be41e442d65392e61e2b3392ca4a5473f4863f011661670f7b97eff17e598bd5390f3fc8eafc8f55835d559e11eab0aeb305655139ca63abf12b5f8c747b3d1b03)
(k 7 11 0x196ff1962fce628e72274b9226aba5c1c23cf232cff3de521465fc1ce62e50f4044c97307a58b316701166ff0b3439311acb323d47079c850c1c8f20e6b20e8991eab33c95b1c989424a4b935afc9792f4dcae4bcd649ace068d))))))
(br 82
(br 128
(k 7 12 0x51c7e73550a31adf32d0e69c896a1451899909cc888a38fa4339a19fc5fa764759e12d8fb2c2fe3a8faadf219e6b206bf5ca34659562ac47b1c4cb2d0e23cb91f647a3ec3172a99fecb242c7358fb32c5c865a2c7d461ac3994635d5c4b5457cc457f2727290a3a2fe7a18e6b96c2c1072347c7da0e2ae3ea32feaa0ee47aac47b3c23a8fa891f9dafd1aa9)
(br 144
(k 6 9 0x196ff21e575fe2fcaea7a9ca9e171f20619495a64a97bc4c6397e4ad3d4f8bd106cf524994e6864e64e28cbf1138e9dc55a0d52fb)
(k 7 12 0xcb2fcfb22f1f23e265037da0e3e48bbec4b6929cc1d46106a90732a60e8587381d2493a06f95f855aa4a2d242ad1af989c74a28cb9c8639275c94e7f1568d7c9494f539858bf17ec71535fbe6564bd2d4e48d25b0b1465faa60e1eec72147c9728d1461d47b4ad7ea97d8af90e55d051d1728d8b9bacf52d13e3e51a9384fbe5a627cfb54d162711)))
(br 66
(br 128
(k 7 10 0x5995f2d10e4dcff152c73c82a51a8f9e89f264a990a5b650693e53e24c639fe9f3c8af27e5a23c5faa41cc8f34acd1b3504f9a499328af27c9996854a645791f53a4c88a1e8987324cd38fa7cf232c3c90e9f106bf11f4391f5f89935acd1b45)
(br 124
(k 5 7 0x5948ba1f450a787cd450e22fb25a29e6b1f0b329caf27e8a2cca7236af2868da7e6b13)
(k 7 11 0x10b1529cbfc7f8bf11a54acca1a9e072b13a29caf8dc4ca1a569c8639ff3918e8dcad52fb1455491f4c49114f2b7f92b81859bdd032072b89854cbd13041d1656bf8385b5eeb327aa747c57967130c343a270787ca429e3e9589d8987dcaeda23d299e824c98a7ca7af9335312b41b1eca30cd31a6a715a4fc4c2fc34acd1a126792fd1354bec2cd1a1cd6d54c1e8b11)))
(br 154
(br 128
(br 70
(k 7 9 0x2fc67a7c1867947972ad13a19e9f18d1e44d1f41e52a30a39c889ca4ff3090742d1f39acc4a4c247ce62cc909471f9c94b4e60eab25650e2630e0e1de3e4791328c85a3e87598751550711e59d5d7ea9)
(k 7 9 0x47c89122549d47d17e83a3e87a742455624c9f2ad3b2d1520ee47aacfa514439272a5394789cd0d1f24e8f4f9555a79030a7ca344890a26ab113ae9d52213747c9c9cc7d1356889157290a38fa26f92e53a65))
(k 7 12 0x3fc59856be54f0f1fe15739273218589cc3df31f17a2a51d558754f90f236a921e46ca5ee14e598b355a44519567d11b4f94b49d9e55ab433d1b93a742fc5f98d2921c20caa11d223eb3d4613e6152d6655a35f31313a4684ed2e9214741235521265055656a8c599468d9c84e50f55a34a9065a367211b5987a8cbf08d54c4e5307))
(br 58
(br 170
(k 7 10 0xd34050311f7ca0e47d23297298092b47c41d5269a4f4b88a1c2a493952b949841bed5e2f469a645ca4d66444a111681ab483a06b32bcd616657953073e434ca95999663c4454c050f2f0f946a4e264cf29cfb8182cc3dcbd531d8083988d818732ad531d8393f52c8fa7ea5a068d23e247457d9458392b81aa480c9e22bf)
(br 84
(k 6 10 0x11d2372147c2885f20d1a27d422bcb327cab899494845598f113c91328f115fbeca491311f39afe5244ca3afe23070fa30e3e47d662cd1f5f853d0c88bec53c7cf301)
(k 7 11 0xfb44d1b17f0720e7313a13e652724e53220d3e7909f5591144d9639a84ff430b94f96641d1f11e795588fc451313e599574b166242fb55ce49e15b3915729166f93087daac4050e3fe42445eeb32221734b83afce68d1ee80a3e14e1565f4fc7cf20cb29e231f44c9e1117bc7d0139b4c11180ae53e4443590e3cc055a33cc332c39afd4208fa1a3e5fc049097efb11f4fc4d5727)))
(br 50
(br 162
(k 7 11 0x8394a743988f28480a749fa19fc41d3e20c9f4c89f5c92b44df232cab106b313e95a2644cab80be4c220e831114adf29f23f0139843a7c43aac46d177da3e2660ea39ca348784e51a4c93f113fe3e8987928c7380b4c3e6568991744df6242898872fd1aab13244d1f46a8c19627e3e99519132fc3bd0d569d08788ab60327)
(k 6 9 0x50e53070c38fc0483cb48091f43e5288a4f4b043c455a5789ca3e87ca431d1b1159cbc88a1e25a9cc5c46c45f64b48188d9cca60e25a94c3d2349c4fa7e4e5a693c7e02a320e23480c9e22bf))
(br 70
(k 7 12 0x11313e559665189f898b6a7e22fb09cc753e56bfc5b62244ca394c1c59a262ce3e5b60f0f0ab17e9f196a37d8b32ac9ea7e26f90ad2a5865f92724e99a3ebf0e6cf34d3e21cbf226572266b13f1f5991311f0f13b270b39dc7d4701)
(k 6 9 0x2a4a31a628e4e15663a0cf299044d66d349d32bd10e478c720e4ad2747e02870d32a5278887b21c9f80a3cf2ad1a654a4e49ca9a08fb153070a983ca4549f71110e4cc06aa9d))))))))))
(br 105
(br 137
(br 127
(k 7 11 0x2028728a90a5c3dd1ba288b90a7c5590325eb34050e4056e2b5014b88da5c4d5318da14a94fda4458a13f90e1fc77ccd2e237354c53e610cb558a2acd0f4056e438ef1218ea02569acb34b92523aa3cc48dcd53e8d1ee21e85277039284d5453eaac44a5c52e6aa0a8e54a7e3677)
(br 85
(br 79
(k 6 11 0xf28b2042da248894b49ca920850af43fa4a9aa3490a1688a8243e6a75a492d4850f628892a444cc43aa8444952c599a1c929f2828754b8a147e4e91)
(k 7 13 0xb61acce870d6538829eae999a5c55ce94bc7481ab44bc044b52e1ae4e81a4423696d2deab78c24044b6ce3d656cb4b8cb1467cd7e2a7f115a28aeac2f590a3a4155a48a031f07d3d83e9ac87236a71fe5649d034882454f0356bbc438ee53890a528ea5a8aba4ba15b1df598dc7c4867a416b2a0964b79598dcd5130f))
(br 78
(k 7 10 0x2cc5987f519f4818995194e9114e808938831f62aa387a1c3f8475d2cb2568e9ac1646b978f774a0d2e4ad0f2566b47ce953a941ad462846b20d0e40497a0d2e2526b46d4ec325a1327b8f8915994124e912949692da0a1dd29f)
(br 141
(k 6 9 0x2b41df27489dc4acd647d0f3badc2b4ee2b47ca829135877cac914492b65a5c24532214896185b1accb52a9c828754154a091a8cd4564c63dd1c96a05ea9f)
(k 7 11 0xa52cc4c94ab7222a71f2ab9214b443c55d224e42d16229f166539520caa387a0212eb328c3b94e51a64598ee45adcad89740e76574885692b43d426561ca41ee975289912d3de8a32d229759915414244ad8f9de878ad3fd15461471540c45c3d4e3dd2d454526ae3d622315f24b4659d50574d153e81)))))
(br 127
(br 119
(k 5 8 0x1fc879cc5498c6c25e3614a549d4ad8acbc4b9165294724501558cb46d3f211012948faa64305)
(k 7 12 0x11522af711b8287b7b84ed4b909ef39048ca52182c6cee27256a4c9c89cab6369727280adc16f4b9c9218daacd71f15331e2a87a0a277492732512285c7c47e7685c06422067b09c9464b0b7bacc82859c2dee90890a6424263ce5264151ea511b90aac9f7a89c95a9312163aac7ba42b320a4149990a7e3e03bced275593959c8602cb))
(br 122
(br 135
(k 7 11 0xa31324ad3eb322a9ca8a4eedea70a91533d49e561de8fcec28e3e17d670b1862a60a455397b8b720a9f74caea68f146484a37793b5382fc2c979d33b598b314f2f1d28f95a7447882a944ccf754a0e5677966c709cced66444e92b7398f939779152a415345438c529c8f3cce43a91ee995aac909595555b9c85597e564ec95b0d4e27ca313b54c85df1b)
(br 133
(k 7 13 0x829d251b2c20367658f73a66e22a8da4ecb0e94598f3724e7bcaefe8f16613230a1d1b51d963dcc795896a2a879b87b9d33727a829d2cb93a7c4f4f73a4b79b851c551b53895a74c759cfc9c8a313e559468f10528ce94fb2e4e3a49c8a0b2d3ea38ad3c4158e23d4627c3cce6364149ca8e5b1f)
(br 130
(k 6 8 0x18e445572124295bdc2a4264d6ab77c9c90a4a52d2b88855cb5d31f0a9244b8a2290a7e3e27d962945391f110c553c86571b)
(k 7 13 0x53a663f98f2f0a78dba427d3977a8c599964f92318f3b9c95317a54d274cd14c795bdc4dccb7b81ed3231c2958e7b3ad2c9c93927e66ab8f8a51de991331d14b53996751969f9187f31c77c9c398994e98e1423ebbd57219580d69723d4a5b8b74c92b32cef559649792b47e421cc3c9525f9e9d41dea147e429f8dc440f251aae964864617a55a76a32560f339558799dc863f01))))
(br 97
(br 119
(k 7 9 0x14727051a84a574c5495c3c5390f49d5628a755490f29655c7d4701080aacd6112a32ae3e15a54b1c8f99874a94a911ea714e49d1547aae570511614a6b4786b0d67b0da48a1e8f55835cac47aad4f03)
(k 7 10 0x2032309fc95570346c29dd27b91b1d28f8190380cdc2ae2223ca78783698e930da4898e6b27a1ae5256556a781881a9c496068f043aad1e53c3e020e95290349d0f53d568f25223e3687a9e0b2b14e56a228788f1dd0f0e92ad1f2b0a36391b3b92547ab48d90f48656a7829050775190547aac3b8559dd474b4ae031f))
(br 82
(br 119
(k 6 8 0x4446b0d646d4f2121e53a2a2ae42e90cb96a1e2ac2ad1ea322ae91ae4ef911e43d21639210c72ae57314c888a3d522821ae8b2711543cc5d305)
(br 143
(k 6 9 0x994e52735c844ca724951e49d3965a8c9ca3a2ae42e90a15062a32e22f70738d8cb639272633b478cb26290a9d324455208f93d053111e5389f65d15d305)
(br 149
(k 7 10 0x496b2870cb5598f211969d956e901ad8e873a51e10f112629dcf54f0324e45527438a9a4f1574be443e4245d279284ed1741932651d2a18abdc639114c51e11f111064854e20d97314c95211b5164e8f22a8db2dd305)
(k 7 9 0x871ef3b1ee8793985905274ab81d3c8789f8d855c5c55c3c9d9570311f0ba7ba440cf94393b27ca7216837b88bbe449e2a2ad178ec2c4e64a8a94e4ed070374cdc478874f8c7273177ba0a45d1b7c89da2ef90de4788bc75274fc2c27e4e8dc15d2cb))))
(k 7 10 0x1d241c2c5b8f72b2809d30547cac13f25858e91464f95725828ab146559ac51ce6031f15a4f86b51823e4b0111e8f8d70555bbc23c519d29f92851d5447c2c92c7e02cb11b9292127222f3992a8c8b88d5588d9289f62939584eae9858a318b2180897cae071d))))))
(br 129
(br 97
(br 119
(br 53
(k 6 8 0x4543ec84495463ace4596424a62a456aa0af3ec55259ca44252875088f5288723cc75594f2b05ca76223a8a72ac9ca764a2e54b01)
(k 7 12 0x2a489ab467a8ca722a3fd2f4ce4a274ff9084a61ea7a590f22b47129879214c529a3d2e267b13a4543ac85057f84e90c87a8f1313acfa5a2c4c62a4e64a51e6e93a1e43c8ad1e26ab1564591e2e48b1524e92950a1c43915749315660a8f99894972639ec63aac2853a55a2c82a3d9e2ac48a427353cac455462849d2448f2b897a3d9efb))
(br 91
(k 6 9 0x29c1233f9294b9bacc8dc1c7f90f3fe962cd160a13ac76371311e9983aa847f98eb323d262423fe0a7353cac554519944b926b99783ea4d5e31d1efb)
(br 84
(k 7 12 0x10f2b60a0d28ea84a48f296a827d8a85599ea5414ef132aa748e928e364551629474c5557070e90e98aa0b133d874c1c8ec4e3610aa195a9c18f2b4288ecac51d4b94a5aa0c4e2a4ae0ab3146454ad15e757b92922a8e9d49597305498499b4448ab3bc8495b1d9efb)
(k 7 12 0xfb41d3744c89c14284d628d1e3dc6b59c944392567a0a28c89ab652691561acfb24a8ea0a8f569e451d562ccab928919ff554965282ba43591e598fb25eb3a592b3ed8eb91d2359f6495664a4409fe46d1ee9429374ac4ae428ebed8f5f2363a5059588d9de2625cc7071405466f0d6af23a82a3df727))))
(br 85
(br 99
(k 7 12 0x24e878fb67921415de910cf7d83e8ee3586b39c842b8be3b8d7274c5de19d010fa46c757ea508ec9462c057e24462a2448a0df6264484d69110e1ad232777abc0469ac89a1afe4a24b21414a188d33afe5651c46cea489ac92c2ddeff)
(br 44
(br 82
(k 7 12 0x4ad073bc43906bf3a52128241d0e4ad7e455d24ace990dec50ce24855744525858aec4cbf12e99628b90f7217788a91196a1c445014391e41afc4190f2154931455250caa0c85d34f1de8d92b41cef438fb222ef0a79f957779ff2b8292b3ec4cbbe422dc8ea434309395d5c8ec1d7e26315495211ff2b749cc38a162a495c2c93cdcff4392b19e879fea73ee42495313fdd339)
(k 7 12 0x2022e6228ed542b2b4bbc274aaff438755785bdde4b33c90a27274889cab573251d21f67d3fc3c9075fc74a08fb13548a0c4cff77c5456a1e4c5fe224ad4895d2b5730525a0fb217f89720c8e92d90a248ea855ec5))
(br 165
(br 137
(k 6 9 0x18b1d404910779f4918a8af62974909019688d2a63a4ae0a23a3eaa62a23448bbe4a2021e4672be3a9327a90a3a96a5d8b4f12227b298791d43e4a16e57c750f12d77a462a22c87a5c87abd8a89)
(k 7 11 0x2fc398ee2fce92fc1c92a42ef20e779ac1226b77a9e4ac95d3dd209153cfccf9ccc4778c58090724249522ef35abc77a0e9283be232b10188cb42fc6b2cd1a2ce1725a7888d5477c149cc9662b90cf43e865985f33e56838c51f254a942354a55ceab95fc7494a42484a1a9e56454988ee48c85deff))
(br 176
(k 7 11 0x778bf33cb73ec4c3a5213a90e08d909d4ad2a9153e895afd138ebfc44921629213a889a427525a8aa428324289c04fa1d4c58eabc474ea42cad2364a1d4ad82ae43a517476aa28d210ef44a9f13929211df13077d1e26e98a877c4c242ef3aa6444cef3aabe0a91)
(br 33
(k 7 11 0x53d0f3bc4969e9b8ff958c529531122ff77c84244992e69e2e490bfe56485293fcb97794f3fcb90da41bbe63050b9989fe53c92d0e3abf10ba797e245de4a5210ce3a923257fba4879de42caf43cef929431ff2519e7fcac939feef908b329c43d727fcacac931aba86ef82848bbc4894e245deff7487f9732b40499898ccd21a1c757f77)
(k 7 11 0xe91d3659092144cbf96a948e852913133a65ac51f67f85fadcef98931545491df41898a3c4dd31525a9092b55d1b2663bcd653d0e8224448a2499ae44497357081529463bd22e998c14389de20d8a141565f274a44414eab9238ff4051d39887a3b4924e77d0450e0287a5759448ef28c33ddf213a67325))))))
(br 89
(br 127
(k 6 11 0xa1c94a3a3b1314789a2c908c510f2465298c1515898912b64b3b1574ed371ee43c9174d0e4b0b24a3ea3a4951d30882a4b2143c1d6428ea0a92b1c21e8649a451a5543d8d62352725415732b)
(k 7 13 0xeaa93142643ee42755b92531d1a18f21628a912263b155f1d1314b5228a8af2458a4acbf43c28ea5aaeb78a844cb58a7d22a2050a3161e912be5211a914ec4c5b8870b223ab721c931ae960d72b63cbcea0873dceb0b1eeb711e87887a58f763a364a122b7126a91224c58e87a360ab9))
(br 81
(k 7 11 0x1013bc809deaf1de5bae42dc8d1df2713b52d9f134888f216ad57863c9c5fc2cb75cc943ee3a43c35a4443ab446d6e157a5ca51b779f443a7627150c77d8c7778fb3bd5e2530f15ead0cf8da46265cc1433cd65f89dafc202bf41e775320e77c6cde19e6b2625cbbc80afe9642d012fc4e4e280bec96a4e98bbd8ea5)
(br 73
(br 99
(k 6 8 0xa52168dabd0120241cdc40616bf0f7263055289d13a7525e7ba945291b055c882ae5064944687362a957f2b)
(br 87
(k 6 10 0x11644e3623c5f20b371b5217daa4479062144797275415f6b710120ae99b88e8bf7fc96870b2023a48ebfe66253014764241c90a0a8ebeca8ab294c4d22c5)
(k 7 10 0x46c8991d44cbe91089c14eab911b414a7a18c5236758983aa0a8f172a795bfc2763a18a4863a93c6d4a24421c9156a0446d4a9d89888cacfb0715691b4e91b2514b46a94899f6234a995c1572cf1051315bc8428498adceb1d7f816d4e75275723fc2e6570519e2e60a8d1fe4ad1d39b154abf)))
(k 7 12 0x1055cb1c22a5723cc7488f7528a541572b70b918a8148a6663913272f79b8a531e42af0ef52913152236428ebfd7e0772fc8f34882cad135492b21e6953bfc3b91e1059bc9d136294e911fe29d050919b87fc2e56e93989b8a77fba672a55b843c1c46e42fb2528d8b746e42939feef10b4189c96f2799853c0483908fb24274c9d233707d3146548841adcc52e8a397a20d6f2144c4d5e8b))))))
(br 141
(br 97
(br 86
(k 7 12 0x95cbc54a621fe5313256898a794ba43a4a32be8a2862229495d163a44c47952475293fba62afb28a8ea4a0f3392a66a1de2647454c55d30726a9288ac7c9ac1d255188394f3513793c55d2049b3cba65cd4454ba4d485455967f89be463888d143e627351ff253bbdca8a6a5052911a3d5169611357d164e3dccb428749fe2a2142148bb6c542348b23d155305)
(br 72
(br 130
(k 6 9 0x25c3792e578fe23bec1ce6e770714dce61c438d053715e51d0d128f20e0eb358fa269b929486864a490d6656a7)
(k 7 10 0x94a4a1de6b13197150cb29dd21fc50cfea719e7789be4958e91de3e4ac7b9d34353895cbd213dc53956e9658ab0c6a724a29e6a25e3a7789bfca294a11b399281bd3a631439c9c66a0719aa5d15898a72aa2ae5a710ee8d74c1c968518af285d32918e95c743e9423bc868a28c658ab38ba6aa0f73a66e65a27272de2afb))
(br 58
(k 7 14 0x7d8f553d2c958794c5ea475f72f1fe4adf72114e2a5f60fea511e1fdf665aac7daa44b8fea77f84baaca7045d163aa983ba450d0f538a7659f6f7029cb93291a7f25cc625cee4584b98c4b9dc2a4ee8b8e87f25c8b87865a5c32cfa7f95c4c8389722e262e4e914f290892f9454a52153aa65705)
(k 7 11 0x11107f89be48abec7ca4a90bfc2a5d30701feb2a7429272dd4a214a754c14899110ab57cff137a8f52563f93b15294c77d8e90639aa7ea38384591eab2421fe269d1133a55667a94b31d04b916a93e88b25d4220a9722c4ba8e0e2ac7aa3e4e60ea307acb513054790544c9fc7c24b394491e20b3f42d0c429521393ccd4a94bcad4f0f))))
(br 101
(br 79
(k 7 10 0xe9264899d290af45053550cc649c1442927242895e85b31cbef51fe3d52751849bfe422bef51f285c743a956ff7491522afb286ff1324d51d74bd48a8ab9abe6269112751a2649e0a9c9137c88288d89d7c46a171d74a9442e7a1f24b49d463e446a5c7ca6a929ea7f8992712e3fd060ab9)
(br 86
(k 7 12 0x5a44b99e3fca4f925e4550b126f793811a937bca410249b3c4b8feab9aa2af989a44031ca4f9899fd560a13e626285ee829fd26ff12633cef51a723bdf2a511a5185160a7f498931ee89a341ad1aa513b46c152eb9)
(br 72
(k 7 11 0x24c4ba840e6f70e6e94788d1d2ef4b88d06f8b99e7149a945299e44cff2267a9fe7149a16a712e3f9f23d5157f8fb12b49bfe424748ebed0b11aff748a9893c94f54545088d74cd6567f89aac18c9d2accf1eabd9a839c1c8ba5d1a22afb26247bd64e4951f858f549ddea3)
(br 58
(k 7 10 0x1cc971262869924ce61f2749cc9924deaa709abe4fe256a703fd15d27d7f8ef1fd3d0ff134143fba5eaab1ee2571324af7499051432829382893899fd56b90734792e24c9ca5ce20e939a9c63a4c4f50522ee93998e8f859dea5)
(k 6 10 0x4c926a707f23dea12e3a4fef50ff133eaac24d3ab91fe23e4e77a9423ccf518f523c3e66a8ab3c3fbfd5614e990f549572931393a5ea679393a5feab4e8b94692742c28c85ba51e6792d4b1d)))))
(br 81
(br 86
(k 6 10 0xfb22b070714963e1c5f677c9c9389cc1cfb388f9929dea523e7d9de47cfb41cef55ae4286814f874a94779f59f132867d831cd50b8387f13f358988127c631ec9a9fddeaf)
(br 72
(k 7 14 0x20a7cc9c9c9f2f53884e6e2f520a272aca3e1727929731f0ee15e6b1dc8f9282accfaa91e555d31d1f274bd4e22ad730707d1ac77938aac9ce22dd72fb29c42e6224af99381ae5a9abe41f46b559325ea5f39485eaef15e778ee0ef254d53e24af93bc3b9273520a7ad749e1de4e1dcef0d69f4b89f3bc5796e779f62b13)
(k 6 9 0x44c5b99e4e91a1ac8f52c1c2e60e2e63e23c838a577ae4538a52f5def5258a727307272ef57844bbc7787d294ee3d89c3c4e95e07167a3d4a4147da75729f)))
(br 85
(br 137
(br 79
(k 6 9 0x8b25c23446cd49e0d67f938a0cb62a4ba443b8ad3f838ab52eb9035ae449cd689a1889285523a57a27a156829a91daea5a1d47b17c6b90a258aaf)
(k 7 10 0x3b9fc8b08a9fcfb2b0fa5c95e15ee945c748ea5a3e66a3e696938e98aa441327d2e43be6a8aa44fe25a8a9f41f4e93f91553a45164750f26a252a09f62a91579744584852e3f9f6564d4cf2e4166b2f501de827d90bfc5758aaf8e95314e9aa4e8b08a9f4ff2b3bd22297250c594cd450e6a629eb2d26a4f56912f597ac861e89))
(br 116
(k 7 11 0x14342c67873a1c1cfb0fb49a7642c41d261fe871d2873b9c9071230b1233b27e67c74e6a512e63a1e50cfe23ca7b189ca3ca79d88f92b87ccc4acfe932f87729c959231f0ea8398a9f39bd4a394e779074ac0eb6d2f8e2fb99822e6b07077a0877a2c7cfb0be514e292cad2624a7f0e69f13e4a535314feef0e692873779dc5a4bba7f45244e6a7a1bfc1ad371353e89f6297e0e2a4c57d831a45deaf)
(br 130
(k 7 10 0x38a6efb0771ad262452b39a945160e4ddf6af23e7d81f76d2fcad5223e7da4414aa9a089194cad262a4a5244398a748ca686ff0778f92b50c27eb3377d94e28b371529398a5f29e22f50738f9f625c47e8a738390724efb5788fd1527888fb43c3f8fb578fb47ce6752b652b9)
(k 7 10 0x11f3bcf91255c8a2c551d4955f0723a8a94398bfc4c922499114491d4ac53a44e654c53cac0fe91a1bbe72f514e8f84f9cdde7d9110ef9c93e7d8779d6224e61e797acf48f9de2568fa9c9ca56ef077a1c3dea1de27cef1f7f83eabcff2724de3a0e72b7fb149ca9415e564fe739bbd5f721))))
(br 73
(k 7 10 0xc71ee829175798e8f0e94155f071fe474914ca0a122f50f2909d31d57a9c4743a9f5fe1331d272750a13aa0a9f7a85f3fd13489050f744d053f9d5720730e6e98ea943de8a5288d2b47582ae4528970ee7f56915314a58ec4d9e20a89ab427ceab91224282fa248f13ea9ae4eab7090c74ea4155551572478899455c9d55aa90798ea723d53922f1d2f8cf4149ca3a5f9b857e971d89b155efb)
(k 6 9 0xe277bfc2963a4886b4fc4c7f95a4154ac70a62f8909d282cce6e4cd23778ad15257d8b1d89abc314ef528474bea91378eb155ecf))))))
(br 123
(br 101
(br 86
(k 7 11 0x11522b051332452e4987751c9c09327a865229ca310e792864a30d278884993cc78a895a4cc312eb9829fc94825c9149ae62e0eeabca45190e59c9626069a29943fa04b931e228d0de1bd723f9494e5ff0b)
(k 7 11 0x18e4e85c54929424451331d4a2948aa45461ff1342d674708d1d572529ea8a84964e4951aa58b820492a3d4a12251a3d731708ba3d4a51b1c9294353dea495feb385ce4898bf24dfe11ef5049c86a6ff5388d0c785bd4829218588f0ea8746bfd6642c4392e8d09cc2e4a9d5c890c148aa0a24b054192727093898b982a345385f673254151547882a4c90a0d7e2a29cc95217fc2d4b2b))
(br 125
(br 138
(k 6 10 0x525374f93741bd45bb0c13f0b276b73286195f37514f209330e6f510fb4916f4507d5bca542e916e2ccb77a937578418fe5198ea92dd8739)
(k 7 11 0x4e56663c2c0b346ae68a2874589ca42bca59c8c785a272116e638b713941b155e2944f88d3155b45898a0a943c8ca2cd1a0eab35bd15722dc33d0a52a0ca2ab5861455992f5b98e83146638b73168a33e661529e8c7a1a6e8390a7c57859b150b2f8c70c741abc54accea47d6f397ac448b89b89f419ce4216e28ab959cae5e234b716eaf05f4dd3e51457cdcc741bd4c3129ae8b72da8da2ae62305))
(br 97
(k 6 8 0xf6414d71f0a98a90f152a747e972311a50e1e28c46843a347fa5ab4d64447ccd45091a32ca47f8b3b58ff33e974712959c3cf713)
(br 89
(br 133
(k 7 11 0x8d9cc9418e8d92a0b3124a9084c9962b1313998965316568a82f493236a28545426487a1835a651a2e4a3390919c8a27392bfc4e9254d5314893112263c968e4d48aa9642c961e55d0f2e4ff31e5624a2761e4958e5110e5e9254c99672f5)
(k 7 11 0x22aff18af51255ca6243deb4b15e22a912e53e173254a61e515150b998a522be8f4b35854a4a9aa7492a622466aff147929379adac579354a5222be8e11b2987d2cf71318a5b9354951a3148d4093a20ab73148aa0b5320ac77a92507d5b8b63dd145b91a54c840fb394787d4b854a34f70f1322ba8d94953057f8234b794d14f50c72274b46c945493146c15732b))
(k 7 13 0x1312bc910279fcc74792735a62b91fe5c97e578bf63bd463a1c31e72286569911e17331639254557f1718e4c572495ea2fcc724eb995c146789d2e53e4d49d4a4f62b50f9d9251eaa7093bd53ebf0bf4fc4e16a3)))))
(br 135
(br 97
(br 149
(k 7 13 0x41adc0be7d284f2970a12a49731d06286a9252a17789d2a454aac2352e54ae60e871ea04330aacc74385ca526122a8982a3c1ecab2cd0e479274e42260b074bc7c3e8b91720fb2945a74ab778b91169d0b2ab418ab4151e7f142558509528b838ad172a51392caac7a9f246956a141b3c2b2f99c90a54a2a20a1e603352a52ea7)
(k 7 13 0x2b282bbc5ec9e4d5df13041507338394720b3377850ca49493a832cc549415142766b493e843a75436b89a2c3d9294951644d43143319ed4e47c92a87135984ea1c43a668fa8c21d724ea9c1f288a1ca74e88741572638abc4e527b2661432924a9d89a2ddf4b04ba2b352a5430a982a0e0e20c2bbbcb310e4ba9c24e54d060a5262a2a454c1e6a5d1ea8292792845cd60e2bc2da1c7fa1a2626ab))
(br 89
(br 133
(k 6 10 0x24a2add31d20ab91726393924a2f6823295496a0546505354b442c960a2f4752049d25633aadd2f525621e4a495d2ff)
(k 7 11 0x7fa34c507aaf66a62952a72763d50f1f20a638414eaab548ab6282a60b018f882adc43b14a9538468753d5528716e5489746c15723a454c14908a982a9dff2b1463d95625c8511a55d4355aa45592e51adeb609f4093a5c92c9a89f628974696c4698a5ba2c8616c7b09f2daac3d96f16d57258f88509d3fd295e94355cd4b70ff2050ac513a5caa54f13))
(br 85
(br 137
(br 68
(k 7 12 0x14101e9f6af3d908a5c863a18a9796bd4baa7a47e5250474d665b0517293949287414a43a51f77d6697252d2416b207d3bd2c154eea9a18612a428cfa62a5e0f350a9a0a927481fe929ac1c9a907a0bbcfb15)
(k 7 12 0x25c8715c439074b8c65f14b286a92d8e94b83ecd51f519dc2be664d546831224ba9c4851d49dea0b993953414a52d8294b2a4308b91f553079a83be827d149508fb07129a8ba62a5d24a2a66a55cacc949391d49521a587554d0cb2244ef23430a2a7f0eaa9508af152876288aa97254b5d20cf25105184a92dd0c3ba8e3e9f))
(k 7 8 0x415114e4e9043ae4ff30d0c82a229c9d211f3b1d2ff1fe152ef7aa1e865324a4066a4e430a7e3e77a8c2e6564adea3bc8f2a6c59c9052b33328e4a139455eb2b7485ca3a53c877a8ef57ce48e9394b5ea9aaa68683))
(k 6 11 0x33cfa8fd24f924e77ba55315a33d222855e33c33e8a1123fade2a653eca4a594e9d0ef3dae454c9c84090ef5a1b1d1e3d4b95384e5024e97263bd5df0b))))
(br 138
(br 133
(br 99
(k 5 9 0xb3073558ab778779f44fa95963fd67210f56584fd25f677a8c449324c4f5888752964abf26305)
(br 81
(k 6 9 0x265491673920ae90fa4e57a2a53920ae952a3c4ca7274a747aa4a13c9f658af4c427e72f52961c4839fc760e057a7e669fd85f6262f57785fa2cef26274a7e26ab)
(k 7 12 0x55ba455cc51d1d2f5242ff11e7f8935f93117ef54449c9d289bed560871f57eab2269f6587dbfc74a563fe0e3a5f689aac43820e9274aacfabf45ccc3a489a65054989322d7e2fc8f4455755874a3c569563a53e7f65c9c898914cc8123d063a43e8bf44d057d9d2810abc4cd644c997dbfc4ce2e8f4989c9d29159892afca99224e667073bc4e642fb20e284a49f6af131397d9491337d9df393eba556af)))
(br 125
(br 147
(k 6 9 0x24c9db2c6188b5b95f3715e5b8a3146ad61ca4116a5659054a52628eaf9fc52952509cd8625282a766f2771f5183f95e9308f4b8fec31867328ed7452465b8a91460c73747ab586c7)
(br 119
(k 6 9 0x63c14bf1114ca8c9991751ba49ba4699abc2447f9b85791ee9638e947d46c30c316e55987219cbfd13)
(br 91
(k 6 9 0x3f9873714612661ce5ff4b0a30eae944d2222d4a44c9ba0c9f5783ea43397fccc6186b20e6630e0a47d4630c5192b619f5d2c7)
(k 7 11 0x1fe61cfca313e9c95a26f634e50aaf10661b1c47d6617ef5166ff20a74b0e7e2ac8f33c93127210ab9f8e952e6e899fd5e23d130757a9133e882ba54aab0f545afc20ce6106751f55641455926e947abe661867d0835591ea551841abc44906c33d4295473903eaadea25c8961ba58ea9))))
(br 137
(br 81
(k 6 9 0xa09f29d1de4fa66a58409f44fa75f22960b470af1fd5717e8b55845aad4a3e43e9fd3b1d1529a933a08e92a696156e90b32e99729828e94bca5cd455c9c9493a55bbdf2ad)
(k 7 11 0xb311d7fadc988faef14e599053d556e90fecb13e27cfe4896665c1c5496e77894aa4b73bd2e32c77841e6ae927d562ac9f659fd9f332663bcf6474ad4cd16194749de81a587faa5664cc295423e87d74d1c509d241d9f1d55abc9583f9ac77a2df22b4a53d596292a0bd4f91417cc955727))
(br 101
(k 6 10 0xff1ff350f5518ff63823dd3050cf5288f1fc4889d56a1d46c30f952946f599bbc4e9325594a2b49580d355999073174a960a244ad48dff27)
(k 7 11 0x25ca931dea3fe46b302dd8e6b8f8a33a4b710620d16a9838910f645ab44e45f45851ce51f5b0a12bca3488a39c9ac33e0e837781d5eaa90ff979d222c244d6af28e96ef918294ab2a58eef1de49c7f15a22d4252bbdd2f908b16e4a5df3374c1c3be521455694aef74842d14a52acc754c1656c3)))))
(br 133
(k 6 11 0xab28c1ad4a29431672296867355946fb1435592b40526202a551afc2627f9cd5651bbc489273e87d5189da0a694e49952b2c4955e099428eb391329cc95feb3)
(k 7 12 0x54c82a35fe91acc82855c7d23808ff4042a5670595b0c7794a1572722ef51dea58084ca960a24c91a9446acdfecb20a528998a941c45ea7f9434152211a4e94a3141fd06a97ac465614ac30895599e314b70f2a93abd45794b179c94349c7d246619669b906751565b9522dc912a4ea2a53af50d6a51434cd565991141b163a0a53163b434e602fb)))))))))
(br 130
(br 94
(br 103
(br 141
(k 7 11 0xa713e53b5c4894a5791924a10252a9e330311953bcdae8b12744c7352b2c44c8493793a3d2222b0732c848714de4e8f5289111535c1c45a9d5ea323235cfe41c53abd1d28729378af196a3232a708cb5d4e730a39b8e28fac8484c69722cad03fab5962b51ea32bc1e4893188f38a9e6a11e1ae7fa8ba42448f38c654ac3)
(br 71
(k 5 8 0xcb3ec26f2751c2c7d8349338ca959614b3361c5440596f710b45885d0cef5184a6566f2958703)
(k 7 10 0x1969f12779a2caf0a530a8c28d96f710965913518a76b8fb28d5e43c7ba06879631467125d647b92b142cb87cd5872910635e067989f1e6a70839aa8c79a96161ee9f2bdf611aa30e91a48799a4e20e6ea5659cc43d963cc87b2d6a4250f40d4e10941bed5e2b50f1df0321e74a3244d3784bcc20e121d284ab50fa985786b48a12ad43e530b21287b2d4681)))
(br 83
(br 129
(k 7 12 0x3dabcd73fc529feab26694855ab4d7a983d916810b335e768f1af1b23a2955a79aae7a21cc310956abd471921250d47474a3c255e21e53d1eab5283dabc94c3daf0b1fe22c835287313747a1e7fa2daeb711e7f90f4ad2555883212ad35e52ef)
(br 141
(k 7 12 0x97286ff1164b897a1874a2e26a523a4f9cc99a262a7350b7437f89dccd13528af9ff1d39b2c4b8a89193a67a8b528e60e73d22daef310f1cdea07b0f22a4591ead57a8c26ef374856d663e27b5945dae23a878996b95b593fc90a94328e64a51e475122946f1ae7492d0a71a18ad1d250bccd72124251294c3e6a23ef335e32c3)
(br 123
(k 5 8 0x7a880a86ff95acc39a127a92b2770120287d0dfecb2327f8ff878cb0ca7fd0e02c32121cd86f3)
(br 135
(k 7 11 0x9596e85acccb0cb9ab0c4a6167985ba2cf32532b42d6665a0457885455298584d4872b618c365a3c959864d54365bfc6189a9df1343852a1c3bcda89094a1c8489e8989889619fc598b78991379a2e9641e2a3cc61d0c3d626618f530cc7353bd2eab)
(k 6 8 0x32c35e9713296f30f32b54650e7e2bc7995aa3a5c2c32d5aa38cb42e3a79ccc858c344d2e42cc3579072021ce321cddec31353fb2e662128ec2d1330d4715)))))
(br 68
(br 85
(k 7 13 0xc32375d10f899874b22679987271338d9cc17de661a26425964250f4685f5b9de972b225cff348e63cd0f6187325d2748b4c4196e46d0f49c8797c737a89f43d0e4242ea4f351f652d0349cbab74890f123030e950dde479f70957c2c8984bc1e4225e6611f339383b95e30d2caca87270d24d60e9787c043fc61cad0f9885bc748da0e919489ba271b55c4fcf61315)
(br 87
(k 5 8 0x256123376bc2c203335ba162130b41bec3edee2048f85acc7b88f3f9dec3)
(k 7 10 0x4a43491a31c6cff10e455fe4d4f71ee8d22aef61a8420c996b8f3132d3398a148adc22d2246dae23d1b0698abfd961af1b27698889d5d1b99bfda69f10f4b885c9d03212f79b8c324281a1ed707bc7ce6a121e35d0f469a65ba5e523dcb512e9110e489870f47865b4c65a267d8d383c54f750c6985b7b9518785b4f9434bc05feb3)))
(br 63
(k 7 12 0x2bcf535c4788f32cd78da642bcd732e36e9091559ae23aa357869a44d75bca49495634e3e4dc9baad0605d41aadde6b8a127d9626f2728cd31cccb47c2447dae89a3a2647fa5e4230c7caacff11330e3e2bcff30d1e6bca61f0111f51835c7da6618a12b4405867aa8d96f720e8da2611f1b15a50c4d5609584c7cef44c52c1cd7698730a541aac99a361f2a595a3d8615ac309f4cbfd9715)
(k 7 11 0xab2ae30d22998c32cd32ff1ae89a4e42cd7475150cb5196a5bc9d1e0d28d24e915593f4cdfed31a630df610ea3146469a69765840c4fbed5ea307aa3e56d31e6c312b948f52bd0223294cadfeb310e619fe79b2c1224cd658634d1e07325e56b311ecb7fc04d6f7)))))
(br 86
(br 138
(br 82
(br 116
(k 7 9 0x22c3fb0c3fa8c29d16216cf518a327da681256859f612651c2ca9946d3a7851b4d3e8f19e538499a481194fe22c499fcba0fea31132db4d3f1b0a7458d344d2e10e978b86949867c2cd3314ce1a4650cf3ecea3bcca4723645974feab)
(br 124
(k 5 8 0x18b033ec47b0c1fd867db1c77a26ab1193bd8ecb12624e3224d8a14661c7cfb44cff1b)
(k 7 11 0x4dcff1a665b1c9596d898d72829ebbcc581863c4cd78585598f3365d5c6190b3ed5e30cfb25c32d0ba99f68b9989351847ccda7070a74590334ca3b78ff0af38a6f451fe15f53a2de409275214a36d49c6c3ecb8c4e4e55ca9c6c8dd148dd563246c89d861632c2765b4785b539971f2c313698832a67f4d5451a655869a7d1f3d26e99d55df09)))
(br 97
(k 7 11 0x2a44668a6f14e47916ff0d342a4c4388b21cf23fc35b1c8d898aa5fe4258e7f4a81ad9e53cd4546023fd27193bc748c746df27f489747b8438875191eef2a59e21eef34ca9538638c72ad1b9a9fe9123cfe1fcd3499a44a8ab31d0e4591b116c71de69a3cde2ac43906c726e8d841aa58e950cb35cfe8b23634e9e8f9a832cfb3fa543fa3c8b7f87f057d1533549a63fbfc3fa3d2675)
(br 73
(k 7 12 0xab42ccb10747c7f55c4c1f6cf409074fd1f11b4652740b3c7da3644e0e2e9fd5691045c2e6e46e3283894c748cd16562ccb69f28cb142dba62646d6124ef90f993ba519237097d88ea12811f642616751462d9a51eaf157579461a67f55c7da8e521fca347b5c65a2215e2f8d301a291d1f6659a6823ec7b9a6cb9888dc1c30c4c26f3f57bee5247c8dbee1215f4524632ff)
(k 7 11 0x18ab32224458ecb0810a988b1d063a488bed4618a8159abc1f6a39b83fb4ca38db5c5788765966236659a5a6ff0c7122815783d9031324e8991357840d45af1b10221ea8a05223bd0744d0f0b5190965b3c19d0147874a0e7520e74ad65d13e51a04ff14e44cff0943849cfb99906134849d25d899fc20313a9a9c779193a49aca4ba3bcf949c5aa9f1340b3d22ab))))
(br 123
(br 97
(k 7 11 0x4951947c548b37f91f639194cc99a8b1f49cd75b1661fe5c9dcc734e3f4b1458fc6c4dc1a4a1dd6b284ca48cd14ca0da3fa8a8da4dfe28a19e679991f3fa4c43a8d72cb1310fe51ca48c91a3fa4f453288327e98a8a7f5c9294c58efb)
(br 92
(k 7 10 0xea63a5246527a2bec3ce56445197d838c950b21223271a2bed5e9323620725859f6a31065391f4ad1e2568f46897c7c28b4f5391f2b49b4c34d4a1fc6b469465a509093d6687252a693869ad4af9fe960eecf1fe673126284cf43f85f46899c5d2b8c898cad1f6987593d1526cb)
(k 7 10 0xcf126b31a659a3e7d90b3cc798a5c9616b332d0f091262168f518837d8a705b8fa568f6991b12751a059612b47b4c81a8d8ea521285a362130b4790b2868cc0d4610992c2c9ea8b2b5984250247cf449ca438a4e49e33457dabc35a4a0915151a49d4535cad6652d451acb3698b32324c6d250e124ad090db19a2a4d96ff)))
(br 129
(br 103
(br 85
(k 6 8 0x4647da27511432e96b291263b90618f75a795522677cf612a511a47b0caaa9eba833a0c8f93a162527123298a53752172da19deb9)
(k 7 9 0x29cd718e31c31d8a38abdf683091538889ec6b22263a532b4392b3eca7b1d1ec314a53d4e25246e7aa89ae2627b094a5de1df292331b6ba8c16b298982dca5ae3ee12296d73ed2b47838a12fb16194a7aa8c4e3650c35c4c488b6d708f9992246447aa4b62356b2b05b54a322872938bed7293))
(br 98
(k 6 12 0x28ec73fd22b31022cdfe14b1bcda5a9a51d0b594a455e2bc36a3cff6ba4c98a52ab04f6d2a8be429e62e9a78831fe55a4c55a2cbaa5)
(br 83
(k 7 11 0x4ad86a91372e55e30d1e23d57190ffa0bbc24c8b7f8ffb4a122a51934cab2e96b291ae6195629e1aeaf89a4d723bc36b4d4a2948123c618b557c6c34d1e77aae133d0a50932dae68221eb9988d794892d849f95f3d84c2c5788f6b90b34d4a23d1b61874a94c344d5751)
(k 7 10 0x157372cc7f91d57cac618914750957bec579fed71563fc91598ff6b848accd70e2fb5797423c48acd1a69ad45995e2e4779095451ea5558b329e28d4a28d728f35c50d7284a324a561959d26babd270b))))
(br 132
(br 103
(k 7 11 0x13747cef0baa587b2534b5190f12f331d277d2d2755c4c8fa4e49d358991f44c93b5d4610aa735c8f61c6c44d0f3d84d67a1dc939ae53130f6efa59194dd1335e36f30814f98e4194b107275584dd0647c9ca951c2c898c32a6364dd332a58e2369fa671910699bbd2e1338ca4c8357bec20d463bd2e1fc49cfe9314a975c88da4d8628c8fa5c9ec9d0ecb)
(br 133
(k 7 12 0x52d271272d1ae53d5e28cc74942acfe6994624d5f2db08cb2acc723c49b5c5193e23d26afac98426b275594e11f4f1671f1673f2a69fabd27290a5a9eab8afb6a166a18485b09d4659a611d5e5c8b334d1e23c5391eab2e48735c59926afa596355c5591f595864e2e5533d)
(br 83
(k 7 10 0xef465310b616da616d2e2e5527511b2e5a634d960ff4346489b4d5611c5c9565d32d866111b25d5652d1b61871464a96588da5f45047a9676a296da71f19669821696c3126d35c91e32c16d4ad330e361fcd322c7788f9c5a74b25d573d1e635e3624e263cd1b12eab30c4bb2e8630dde30c8fa4da630d5329)
(k 6 10 0xf346c3fc8db0cd72be8630c8d97ba78baaf548b0be64efb0cb3f8b335d5f13049daea32ae2628df628d3349d9624e7f25cc332e362e4a5c9416d1e54cd75b46c3fd4a45d535cb2da71f))))
(br 141
(br 98
(k 5 8 0x1ae9f1135295e3cdae8b24e898389134de96fb57a4c52c3e4ff2725d4aab12227d4a27daed3)
(br 103
(k 7 11 0x15116aa8c4c55c9c2ac89a8dd249e32a512e3ed2644d2723a93a269755841d1349d267f24e89a5d96b92325494523b513881fc7135c4d46af0e94645aca41a56a4fd4546d70e9a2a7a52c3a91a1734549aa44dd3d47c9c8e4f4938c29ecb429d22468fe1dd27512e8a31534ae867d9fd96c3)
(br 83
(k 7 10 0xaa9d44adff791fe2e4ff558cb61ca42e48c9a6a52d8c344ce33d113558659a73b0cb559a7135295e244932148f618c327daf510e99ea529a9a630c47d7252986d34285c9feab2952e2bc9f12a49b0d5345)
(k 7 9 0xcb24465c4c69bfc25ca09f27f6582f8eb4569ae496996c30c327eaf7d85caac2a5277dabcba2444ba4eb91fed31f6af5a87f0de3fb0c379460d2851c52e58c959c4feb965ca43a54a47d075c883a4d5e2e59634daf0b))))
(br 135
(br 103
(k 6 8 0x2267b216a30bdae4c73d82a4f6b931e56c305d286b9296261068d61aac12946aad8649c549133fa7c95a4e5a55989a5d72cb)
(k 7 11 0x5cb2c23d72d3069515feb3030a3e668fb0c2e5a647ca1a568f618c30b68fae5967f15e6b893a7d962e48fc9d562e42ad1f2914a6bd44eb0b074972a5698a565877ccc9f92977877ae4b74b1532b1fecb618b9294389132275122661d0cfe12247a52c3778f385d2c23e7189a5d56a7226244ff1530b598b327ca56988f127409292e9fe8709774a9556c5))
(k 7 14 0x30c8fae447d7215642ae6167f14a47d2b6182f91f0b12b83a4a061174fe338df632c65f65c7d7212b8fa16b96ba4c53cc727d4a6bb1461855a3d7211eb912247aac47b0cd62ac5c94a758592b2b623c4cd7277558ab0f32fae48f958a52e5971f1d2489726bc2d2635c998da63a947492e5994a49a458b27)))))))
(br 70
(br 123
(br 158
(k 7 11 0x1462dcbf32de7191a665be49ba361f665c64f9a29cc678f91f6cf499035188bc050f1f32b659a68f1a6419033ecd31a6874790b2ccd3222fb3cce709143659667d8cb79b0c4acbf8589992639afde661835c7da625c54d5c8fb4c405313e51f2b6590f06b79a164f21ed328a87cad66b9)
(br 174
(k 7 11 0x32cb321642d662e4ff65c644657225e9bca51984bec24b09859a623290ae4a1c25f69f137848b361897acd72464cb0b3a2b0c484d6b98fbcc24ccb8c832e3e3cc49b4cd67d8a90be9327d67210fb499961d567195c89485c9d632b312149966cb7fcac659f64dcca598c3256b314359b2dfe47c6b30c1ae3ed312154b2c88bec1a7458fa4e7f8a1c852595acd7301)
(k 7 11 0x2a4f918a8c953311666391e11e27d670b398c72523a9cdf709063cbd0f599334dc7346d967db0c4ad7511e27cd659c944acd64ad66405f721ac921464658d62dc8ca4d672b23288a36fba294b4ec5f9670b1e687b2c489473abec1666b24ca39d63254d5990a1f2b98ae4619a640c8794f54e432b5990f07347875499672b14a5492b59c0596ff)))
(br 103
(br 129
(k 7 10 0x44cfb08b94b5ca111644c45bbcfb618fb0757dae51349aa4424d74798e2a2799af198d88da56935ca942948ca457e0d72920c4a542f37791b89877a4a89ca51b6ba8c3ed0644c24e3a0d73f84afca8898d5d4394a0d226185f43c43e662450f41a0450d2244d438e8b2a526795a4c4c5213aa1f475c8c72a4b9256a3a3a63c649ec254aab)
(br 141
(k 7 11 0xab20e7d9cc2ac8ea8d7f2705866e73748f332c79c664ea51f62fe4e24abf13e3ac7c9bbece70911f08e9d4e6fb49893a7d9614347cfb39ccc49c7556b916a27d962947c8eab94990f29449a52a892e915586b3a49151c4c839961bc242a8c7552933a877488459dca128c7da95e6c31166193d4252911f1925b0747546d7)
(k 7 12 0xef20c295df2b42c42dde20e56f33ec8f9de14b6ba8cab8991d053e67254f963419258ea8e164cc96a3ac71af2f7d8a9226a31162fc8351cdc14b337d9cc22d4a51a0435cfb4bae442dde42e264dd3f51df6c779c244591335d462a4c70f652ae586146c31e63cc98a3ec34bae5961527493350d72cb14365b0c17c77a58a952e0e54cb4871accd68674c4d570f)))
(br 98
(br 85
(k 6 8 0x25a232d1695466b0f132748739490343e622270f28e94c0c46e535d3491926440d1baeca49f9138188dca6ba698ebfc8d8c78191b23a639e7038c8ef23b1b0f39e88f99c0d0f7c8959e70343dd2a5)
(k 7 12 0x1262daff474f339916039a4526a1216244799cd26a581afc0e6f38d85292239a0c528996ba2c488736ba4e06b72362460612641a456e3cc359fe89a4d6a081a26933cebb19119475e6f952b1c8d91e7c9d246cc723663be447a36e952b4c6392940c3a5030f10f40cbe40d0f899133cc2fade4ec7488d31a72743c8e8d248c0dfeb3))
(br 128
(br 135
(k 6 9 0x6ba8c32d868f0b347e265284ba24479fd86ab0d76988f6188f658972a48959bfc548cb0b6b35a67a2d296aa44b58659a5d1234c4ad52c31564f83dccd1330d2e4f42ecb54554b2cfeb9)
(k 7 11 0xb311f55b0c77883a173f598f38fae4999668fbfc47835a3eab898ab23c55c7d861cc8f6b9110b3a5c1c6bc2d130b085f1def2b8a4e0e92c7d732d1566b91e5147fa456632c47aad7251459ae67a2ccab166b923cff8e855d6499ae5121971f35d26484b50c347a8cb312e25d66b90975c9224c93d51491368ff47e661feb38eaacd727))
(br 133
(br 73
(k 7 12 0x74c6c4657f0344cac8fb4c65274c9c20cbf55903479136395240d1b8c91b74a944748355913638bf20c24e81ca57eab166c7488fb0b8c953e31e3a8f39c242dcfe23d1f41d1d8d8b7494751273591f1d6381bc5f83cc4484bf1f23da617c8ea568f06b48afe06b909f3f9a62fe06d7)
(br 68
(k 6 9 0x11e2673555851adc7d9deab2cce7090ab998cb8d841aaccb2ce1e2fc5f85b47aac47a1eb3818879e6ab1339eaa5a6b90b7819a643d66d7)
(br 58
(k 7 10 0xcb2cc11b7491384b4d3e22cd331c63c3d662e45ca13711722cc8323e123955cd45995631c63acc20c8f1caae1227cb36b831d52b30a93f97eab0e632cde9f5cd1c479de58d062aca1acc55afd2209981cdc87a072946dae21e81cc439ca4b08d340ecb1d21e818a984cf572b7)
(k 6 9 0x32c8ea62f3122798e98e9af1b05ca0d56659af0f11e7488f8ea2627dae1aeb72ad72d313e8f9de0a550aadf64cd1d18e2a67ef35f91e2dc9f6b84dd6e7316e8f2e450ec62ff3f7daad0709))))
(br 73
(br 143
(k 7 12 0x478d648851b5e2627c9124e99c75f7090b97984791d6391d55c944888f17c6b8e9aeb9a591d1ac619726bcb48e847aac9f35e4b09ad861a3c3a54a6ba5488a5a1ae42b9959211d2a50be4765a90ae596d30d25158612a738497244c2de8ab9799131a70928e99bfc4484f16cea9eae53e0beb926e5598ea1121268b5948ea771d27c92744cb994cb5231b)
(br 107
(k 4 6 0x22628df7090e65f8734896623d4703)
(br 72
(k 6 10 0x731254dce7035f98ea10fb0e693c6d035fa8c4fcbe1f65f20cfe1aca17f8fb46c8dd747da37270832789fbccbf035faac4b98e27e4268692bfca1a7ebf25e7997e06b3)
(k 7 12 0x2fc7997efb08193f51e376d4242ae36818c732cab18e81ace8e693a8bf3ecd32accb0cb2ccab226c7c1abe2acce698ebfc15259c0e5631c839f6658cb7f98ea918e47a8c44d8eb38eb0c69a36818c734c339f703418d30e654c6c2f9fe16cc72d51e5fc0e5608d9d586698c7658cb0bab77daa481903b092b40d133fe9640c81bee12ab18e4bace3a31cb31075bcfc639666f07dcfd565997c81afde6b9))))
(k 7 10 0x1e6c30aea5b5951b5c6b96a99a5a90ae43cd8646c5996e8dcb5ae4cc6bcb479c8572d3054e268da8c54d2eb36b88ea5a8f10e3f91d4baad862aa9748494ae232c4bb0cb334eb32d5cc3c46dae475563ed664ccd71568dc3d8628cab4cda709)))))))
(br 142
(br 98
(br 85
(br 82
(k 7 11 0x1410c21fc9322c83938e98a91c1dd26418774b87720d174f23245499d45f2749cc484a92a2f93a4ea14e3ba4c8b20c4990640d1e23c7720d174f1264590673348f45043b8ff59498a93a4576b2694583b9fc4860687a0d325d)
(k 7 10 0x1f31b1d27cc3c449521753321266938a9284499d481a248113740481a9cba99398a8a531b43c7dc541cc6794c0cd2ff0970f2933591e1067520e899265d5487512941975423a4949d26915d94a4275206ae9298a92b41cfb9097512af))
(br 105
(k 6 8 0x11e39a9c639feb30ff5489123d1b53a4c48a1663847cad1335e3646dfe9f24e1cc39a9c8f14e47a7e364649f7f82332795a3d8ea5)
(br 89
(k 6 8 0x3ed2e93a443a4b540abc09b2948890cadff0316e7fc3c0f254abc268ea91498a78e64c5514a481a4f5926a4532c7)
(br 121
(k 6 8 0xb56bc0c4f8a52069149852adca7252d7458749f33717efb4ace71b1425489f106b74889322d4ac7)
(k 7 12 0x731d294abc5f9074a55948490d855f1b24ec71262dcaf14b49ca5d22dcbf2bc3d4a0cdebb130bf999334dd9e7315948848a2cb09cd7e14a73678711133712a22522908955ad2d5e938d8afa6e4de271b63bec638678af29d6f291222dd615656a4ae431b4585b873538a714b5b94f576b89114e7da2692ad55f290bf29caf9589128638a42af7da271b11335e528cbfc294bf20e5689b1d2703)))))
(br 82
(br 138
(k 7 12 0x8f3ee169511e11ecb69a4c42ce6a723e7d847d26d36593434d263594e419311ac55c7cfb3f97446cff31d2aa9065d85a626f1b7dc248991b3ee4e236176267d9fc81a9d6e11f6144da6f9038b4e7a1f75524e69cf6123ed130619fc8d9f6939bc9c4ae8a2067ad31064984191e9334cfe51c2ec216e69851d8616ab0cf9993f51cde62e9)
(br 128
(k 3 4 0x12b0d6cb03fc9de6fb)
(br 103
(k 6 12 0x42c92c241fd0b9095274a3215d9bc9d1942e127524e87a3208385a36659f67311b32c7149ae48da165662e81aac8590b8ba068f84cf46389523d5231e3351)
(br 133
(k 6 9 0x10f40c7d85391f5d92c2439a3624d5645d0347ac33d21e819258d91f44d8e206ab19683c6c49b1d328c86590632d1e9354d44486c223e7dc26ba3a4a93ec81ae6829e93d46441a3663aa6a275)
(k 7 10 0x1fca911e559c4fb15238b2c638c71c596212755c8849d43accd2b47b4c4652e818819cd723e509464c2266c3276d343e3e1fe55c3d1b2327fc0ea218669a3cb905ba19a6ab46c6594b46d8679874a3f1769c242b30938c0e7aa7)))))
(br 90
(br 91
(k 6 11 0xa74046ba24488fb578a320669946a76b8912847d9e6558899f6932fe06893a8a12446b95e952eca46986ba9e0685a3e11249cdc17526957dc24174fe08f57a04508af4a975261cc2ea454ef9)
(br 73
(k 7 11 0xbf4ac849435cb2c95acc8abec4a63649e12236770737ca1249d72952e9fc81a361f6599253591e40cfb4aabe5249612425211074c6434b0ea4264b2724a98c0d730b25240d721023aae51e2452942484a4e3aae63ed3)
(k 7 11 0x1747529c519e67f18e8d93d848a32cd730b0ea1f28f53b4c49c4891ed30b94f8b947c2cea23c245725d3f84792e46d0f40d23430b94889ec24b940c2c45881ae51e3d49892c5d48b4d4e49c751e640d09a1895c7e4e0e6a724e81a3caf85a0442686ff44aac3cccba1847b2c8b28e160d78da8ccb05d94aae8e17446d03a188f254489126912a5d859ec93891a18912eaaeb2cf)))
(br 73
(br 138
(k 6 10 0x11f3ec6591b7dbfc28da618e75236505fe63975521163f8b644d8e751fe639756ec324e2de066990344cfb51b5c818c78988f1d2c7959072568f24ee98d89bc1ca59095066f1b7d92b35cfb3a616af)
(br 129
(k 6 9 0x11b3fc2be866b8c789a5635cbf0e290abc57c6c1c55f2f7dca48c8a32bce244c46e42fb54b3c5c92b25628c6d47d0d5e2e5af0b)
(k 7 12 0x32d0b0cb29ce606b8fd2c54cad864b5216b91f4accb51442daf211ae83a568fcb572d305b18e6b8f91f6982e66669c7d96798af47c90c9c518e657ccdf607554b2ca71a6d72e4749f645d3fa1abe17090cf23cc70c7549d5860fe9f0fb44c92d752718652a30ba3aaa5724ac424bb433ec42e8652d5d545f6751f69f578749f2cf20e65c2c929437d8909be0e0fb379e6a995ca4e71b)))
(br 103
(k 6 8 0xc72e428d8e9f09f5c89f639747d9961f31b3eccb4f91b32c8da8c5c98f033dd1c23cc7819962a4c72e5e6519190ba94aa42a58e26ec72ed65866f)
(br 91
(k 7 10 0x2663ee062bd1b518ff6191320c6ba8cd30bac33fc547d81d49963b0e2a0fed727695c7c2e5326b69c0415e831aed328d024cd031aed3478d31a67515e6b6386b06b5186b185a72d5cc2c518911ae8f69881a3d86a7)
(k 7 11 0x7f225726ba8c81a161fd0b51abc35d4669a9c5798e42ca77988d972891f66b9fc84a364b5726391f0b5192742d9612b2571b39a9da69f07faa489895a6ec77d94631d527f8a81fcba1acdea30fb8aabe0222a286365d256818a950e366f119256d337a3c426868c881a367754bfd4ec3)))))))
(br 150
(br 98
(br 82
(k 7 10 0x798c749a7c730e70309f4798e36b4c8d88b1ed8e5581bd163db1c34aae9e2acd323e779f6c73991b2fcd311649b1c49c8e1dc6b20e9eab26a64478879e6ab3b863d3c9f3d8ab418d318e9329e49879b4d0f43aacdaa9)
(k 7 12 0x12608326a656e09a8102f8d68131c9a9909f4098f1359a44102e92253e4c81cd26c75481b5a687a2436926a911bac9d28126556f50aca4d2a24c9f548f52d244cfb94849c0c95bedd2914082251eab1227d92595a0254cab31d1b40626931f62acc7898fb44e369f34abc24d5e4f91b123031cd32d7))
(br 82
(br 103
(k 6 11 0x5444191f0b3bc0cb3eea69ba0c8f858f30cb42c4592efb1ca0ddf090e6418ab778809aec30d7619565d3fae423d0a46cc743cee12643ae4459dc22ccb879e680a54ba101499dc8f9f69523cdaa9)
(br 73
(k 7 11 0x19648c241327fac89f5c85f545522a2f50e3277cc6c31d2a4f49f4793d256d75cb4c6386d4791b2acc70da8f4c8cb20c6593e8f5488188f69cac9f35d7228692d1cf384c2c31d11959ae1967d9c463a548f20e1235c8d9f72734df31523e174a93e62b01)
(k 7 12 0xf92e41ccab31d322fd5220e1227cd71066bcf57207331d2a47a642fde641aa4879e70936835e365598e990f39b98f091aeb92686b9f655a0c7d9ae8d98e9510635cfb7c91f44cfb849362a3e461ae45598e6d0c35c95663976027f)))
(br 90
(k 7 12 0x3e469ae4518f312afb34c8131c85ae53e11e6d1722e53e24e6b405225d559fc51d110d26d55a24489015784aabcb92890b1e6890b32be4e698b32fe16913481ce127abcd01368590c71cdea579729f095848b37abcc5cc0442cd35c85cc2d66912ea4c2be16173114f85f997274989324495a1e8955821e3ea191e46daea311247aacda1dc778d64f92749ae4489f25ca54bacf)
(br 74
(br 103
(k 6 10 0xfb32c0f70346dae06b77bcc4a4f68db5d861ac40d133d916ef11394c2d22a310711b74cad8646c95a026b8991b6b9f61eb433ecd785abc3ed5e41ccb40431cbaf36190143d72a9)
(br 73
(k 6 8 0x46cc335c6390161aa442cf38498640cfb23daea32160baa9958cb2dc93c2d3e28d03146d36b88fb4e02b920e42e560fb84c2d3e2dafb1f7151575cc2dae45602af)
(br 63
(k 7 9 0x132c3186af042e12a35790b216cb5ca7c4c85ca65121f6af35cb94fadc0de5bc2d014c9b42e54657887ae43ed5f150a35cc0586236d710951abc8590b405f642d96b94f8814a51b15e61b1c698d3808d385ae56e5d)
(k 7 10 0x992bcb709969ae430d4628cfb30c2dd470b5786b92257adc6b92257a7e3603d8d70b51a7c6983d8d70b0d71f51add7234c216b75ca8c4266644cfb1de3d509a19f70b51abd0215e46d6ef523e15e4f96ea3858b769ae53289))))
(k 6 8 0xb32dc2de36638a92e5a6930b72253223647a253e34c999a657c25270b21e2a44cae5a701085bed5ecf)))))
(br 158
(br 54
(br 141
(br 107
(k 6 8 0x284b719eaf0c53d8fe478cf45a945b88f254a567a8c519033d50b458519a6b54781a58b594242fbd4e6a7)
(k 7 11 0x49a9c9ba26af2268182b6b4a4d4f0985a942ac69a9e12f517e678fe5064e18b13578a561834d4f117acac314a95592b29d13578a744ca334c34d0b47b2d4a1128f61c3c2fc39adcab25639a9dea255862546798b1319efb1f624d567711695a0612695c7ce6a70849feba42a064251939afd4af3))
(br 85
(k 7 9 0x3d47a95f0f08f57c0c498ef50d278789329de70912b818af2de54bd61ec511e14e992568fa4ef9196a987851cb28319e4954f0f157aca6f2b0bf3be32f38189ba165391340d0b41d1c28669dbd4f0f3ce12a5)
(br 71
(k 7 11 0x7d9012d32b7a865c0450df62a527659a72b52bdc295a61ee53a95964accb61c3c9390f6193752821e6f94a9ccf0af4996ec52d49b96aa56bc0c81a2e93824cea73216af20654e16a5a3854da665a94c38785396b033ec5b9a6206af49c2daf09)
(br 57
(k 7 10 0xcb49d143cd86404539665796f2b7a84652b79cdc49e0247de632cd395d154af70b74198620c9585bb14a74185fc65e737529372166296a2af0bb4ca5af031f61270b53966254819964de167da950619f033ec2bd270b6b840d4b3714632d272714e5aca5e709)
(k 6 9 0x879eeb321243cf734dea43cd340daea710e206cf6ba8c2ccfb7b8938490914b49b1606af0f72075335881a2ccb06b9aea6d3538f71ee9bc9c7bc0d06a5)))))
(br 46
(br 92
(br 90
(k 6 9 0x156699468725428e1679a1e7b8a1aacb315635bce4e15eab1eea38da7c46cfe2ce4e11b1fd7f330eaaf858cb14f2b47da693)
(br 82
(k 7 12 0x99a2e93a56f71060bf35c65e644e5642daf031563d853c0d064c5e630ca32accb156a720693a0e864acd729ccb97c3c958f327e326bc6c6599e43d4e23e930f669a5453a1e859990b45c51c0c518ff272150709236698818d76996c7f5391b40d9e0d7194ac95c7def5d)
(k 7 11 0x80bdd0f266931ee8d8f30d68fb4e662ce1ea712b32dee20e1e52c93c2c33e1e7bb2c89c6c8e3dd032571b35867a17031470f46dae34c5193f0b17e8f8d665bdc4f9e634d0b6ba4e123dd0332c24e36818b77b96c6989f35e367f236358f734e3f331ae8f86b35c46e7f1f5ba8eba95)))
(br 85
(k 7 12 0x21e7521f1540499a9c33cee2027991587ccd4e8b0cf2fc7f404f39995e9315e3b91614f1b43d153fa6433e4e22d331fca38a8cf25679ccca38192b49c74c561e830799fc89a2c27e26af2bab4bd6360ee930ee8b11699a0caf81844d3e1fd06af1331fd06a58a8939de5a626af1321ea4ef510e3bd1345906a587b14424797a90f4a4629e4f510f53c250e5790f3a44cd4e8b1a63ba4d4ab5)
(br 141
(k 7 12 0x14ef314e9f13e951265b85f4f8b72643157e34d4e9f39bd42fcf632d1613e6b2fcfe4ac67893254c55f8b547d2b53bcc3f853c26669f39a9423ea779b0c3d65644e1e0be2b2939bbed3eaf12a45845c2ca74c85ba170314e29ccf4aa8d5e0b54fb4c2269f29ede2d6b25fa2d8ad7)
(k 7 11 0x11f46527186939af032567d986255ae2167d997271973b52c5499899bcc65893bce167da0d4a32cfb3cc7da16d74a8d73cd6b0904a96ad7818b5938d72bc6bad6132920687887a1c7994e1e67d9cd3eb5848f743c49cd35a93343d4e2d547097a8539034251551a542128b34d4eb513e1170353b15ae42cfb1664dd2b7dbdd0f10f35d466286bca56b0320621f433a4d78584bd2ad77dc255e81))))
(br 82
(br 85
(k 6 9 0x24c578cf132a79593f13249c7cbf79c6c49d0620c732d65629e98a9de7032163f8836788b28677a5d4f0f14e405264595e24c7f29c95a026b4c88cd5c9dba50715)
(br 92
(k 6 10 0x14e3f887c7cd74bb0c3dc87b3d2ecb12e1ae6b1fc6ba5d4ed306b7b90121f1f35cfea311f28b2b38879a66f740d1b8c91b1accb938d7426163cccb47c35a3f2b35da693)
(br 141
(k 6 8 0xcb0f35f9ec67a168b1e61c53e32cbf3aa4c6994628c519a7334f85fa8dee43c9f65a04b1a5647cfb4ade627d5e73)
(k 7 10 0x40d4e8b28c43d4553b4c459a65199e3cc4cd2f45b4d4f4f12743de61e622b5385b3d4669a7c69946938cf87b2c5796e7987990697658a732da647c819e6bf32cfb51bdc4cd063ecd34f9159583e4b734def2b2567d9963dde7330cb3ed0632cfb38c9e8a42cf913b41ba4939f232e32f70a779c0c40cfba39331f72779c266e73))))
(br 90
(k 6 11 0x498eaaf034a7e3627c3aaddae14e4cd3e49a144f8f3499a41e6a75b93e29d26758489f24c4f92669252849d55e7313e1e4690af859a67549ae42e6662255e266932bceaab)
(k 7 11 0x2127ba1e8da7c46d0f539d49910f5990f4cd4e3ecb357a043cc579d52646c80bdc619961ec6f59c3d32b903ecea93578d314e51b5ca19453d416daf094984f90987d0cfb25284b5d46af4086b9ea84a9c236f55150949abc424d75194335c8ca52848d78dbed5e813994b46c99c2ccb22633dde27d973120249d1b7a8af27e166b0f321ecb4f8aebcd0f51c7c33d0b818a387a3640d1bae90b84b5d7295)))))
(br 82
(br 98
(k 6 9 0x85c0cd31aef91ee2452b8dd0422c499165d11f7f9ce36257474cc24ebea991ba3cde067bc646b8d37f95321)
(k 7 12 0x232779974716e77a332b232f30c2d322677a33030545e67f8d8f54243fc85a62acc718e47b2c3ce367f1966b83ac6d4e4252b47b4d271f2369991b46509929272323ac6e821fca724e751ae4ecd78fc6e430b0a988925849473cc959e66bc6c35ea3038c87dcdc48a8e95aac489e6959af1b90b3c859a67d893658fb24b3741945465e60e67fc8441c6656f7))
(br 98
(k 6 10 0x206bf2a481a9c8da52639f6af15e6b9ea4652911981a0522b70af18f131199b8a5d5cf394b5c4652195bfe061a463abc95bd43fd4e57a463693025234cae4b0346d5e154697f8f312b8dc85eaab)
(br 90
(k 6 11 0x9355894aae5634cab80bfc898479d559242893a529958f780abc2264246de680bd44dcff908a340c2b31b2b30353ade52d7)
(br 74
(br 76
(k 5 8 0x18669c0461bcc94b5c578d339921444679591b799ae34e02f5)
(k 7 12 0x20cf37badc31d0679a02930935794e872523dc7b94e3dd6f29798f749e02c31214654e678d749a3629d017f9416388db5c4acfb579ae35e12931064884494f1b6bade525d07f9ae34c8fa271b61ca47f9e4699ea891a63fd8642cd349c254e11967bec7da1616e7bbeca3c2e12932428091b94a12c35791b0c334e42f50e6093899f72963c255275))
(k 5 7 0x404b72a4a2c252116e49893858d3266c31a69353c6c5493249865aa4b711341958cb34e02f7)))))))))))
(br 122
(br 94
(br 138
(br 124
(k 6 9 0x8fc4c89c6c3ed4655897a2651a75672706b899667d853c6d46b710f12a47abc91a8d8644d1b5590f0a547ccd1b246a365bbc5a847ccd0f2d4a34e92f25f0f44c658cb97bfc659de47c6cfed3)
(br 160
(k 7 12 0x16eab2262dcd383d4c32c61996ef09128d0f598a565c2c28e167dadc41cef41a1e4fb4f1299186559133bd96699f623a87a8cfb061a3c5bace1f53a587dc9cef21e83b4cde20e659f434c34a8e168f11393a46b314699bec859f6d7b0d244eda665a1644cf71e434e267bd147bdbc9641d2144cf7a98d31030b2dc204711e5a67786b3be176f1f54739)
(br 142
(k 6 9 0x16e69947551462ac89c6c1aca3558a38d9a56a44c6bc6d27156599470b11b3fcfed33cd24899a642cd33594644c859a66b28d4210f599470b0ab204ff3fb4cf339)
(br 184
(k 6 10 0xf71539cc4c658b31095ab2c84a8e4e44cb3236a35b8899ee51ce4659af1b69cec47d462ae8dd264e147397785ad253969c8c14743e7a899ee51ce54209f28cd34915e439473924a8da629cc256b0b)
(k 7 9 0x1491fe28dde2ac9d28da7391394ca84a48cb42c40b4c9da4685a8e720e49c9ae8184ad4a4869cbc69bde724be12510b33ec7fb2e4e10f519ee43cd7a5d242cdee205234dd47398587fa47490ab27ea651ce5a679)))))
(br 123
(br 128
(k 6 8 0xcb2cc4e8d3479449a9d650d390d735619132731f2568f6988ba3c25c87a3e6a9d6599432c59b4d1249e12b5)
(br 132
(k 6 11 0x1451f65991e0eb34e7685c96e29f1a644c47c9567472a62dcd3a2c3c69885a9c699d75950ce49b9a613ed330c4e942a3898c353889d148583da7e269d59808f31dbc974ec3d9735)
(k 7 10 0x34d3b1329274c2c2ce16122b31a659a7e27471a659cac6596643847b2c53b0cb3a5c3c2cca30fe4fb4d3a8d8a0d1430ccb9ac6e1e34c4d54e1a70f59b2dfe0d347a7c244ebb08917face173909ac6c47e824e66a9d899fe3fc69a746196665a5e1f21)))
(br 128
(br 132
(k 6 9 0x2bd2a5115d928d39c89fa752f4de6a13b2509f2ad123accb30ca34ecd6fa6512785a462970b47d2111235c9d56b887d2544e964578871ace64ba26b2b5)
(br 117
(k 6 10 0x89abca30738f89cc2daea7146092b4eb28910f69be4c242c9aa431f39890b5ccb23e65a8c1dc9fa388937a6ab393a7447ce61131f9c91f44c4face4eab)
(k 7 11 0x5a47c912b513e097aca24bea653a27c839fd1f5584ba24997fc84518b330c4d5672708b618a742d6651ce444d0b5993d4d539698a72cc9aa2d865649ccd5976f4e93549c90a6a97146439594d4f9a9ce5564d444d5629d8622d6616ab343ce5ff0f)))
(br 133
(br 132
(k 7 10 0x2d5310e9448a1a73231d3474ec949c8e911e74ce6460816bd2d390a33289c9cd6a399294b4f64f650897488f11e9512a9d2882bd2b4b13e578fee944c30a8c35cb3a587f3ae269d3283fa9cb31d289aac59a26d307f34a8d4335)
(br 156
(k 6 11 0x11328c23ccb3bc9d519d2a9822d66e97fc3c28457ad4799e8cb29c8f5189f0ffb8a6aab14ea313ecb74c6c1cd4e59953558204f2a727ca3aae7a20cb31024ca9d464dc9aaae26eb)
(k 7 10 0x4acd743c599ae2ccd775a3649c28d1e6b851a05674b87d2432d3e6b94b28f5124f4187ba41e4a32d49ba4eeb0f30f29635cf31ba48d732d0f74c7414e44d2ce92962cdd2ff878a7147370fe53853d2d12ab758a329cb4cf4558735390f2ba7f28cb54fba63731)))
(br 103
(k 7 9 0x30c9b8a391a26f332c4dde61e6b565c9c619e61472765bbc29d8644d462ce8ba6aa3658c3a98518f645bcc5246bc2450ce66ac32aa106a3a19d2cb4ec3c28d3a4e6261ae4ec3c50c4cfe2969d292484f29cc4c6ba263ccd79bc266a1470f0f951c4e4eeb)
(br 143
(k 7 12 0x30c9991393aac48e72a30b75992b618ef1fc3f9473914644c9c1e6a73f96e77a5d570f0ac9f29ac4c53a2626b1377a5c7c9cd561d243eb27c8799a9fd8626a9d51c6c112ab29ce22127310939a7c2730f4d54ec30893b879c4c9ccd54eab3fbac908ab1ad0743c17cef139c887cc47f91b89ce446e267fc8455ae22ac9facc2512d3)
(br 83
(k 7 13 0x44c57a5e77c6c3ce2e2862635cef0f36b8d750cd637091967593a26a8b28cc38d86b9d7571ae7493a479572513a22d56f316e779494266b1ba591b54cb73be722728dd2c619bcaca2ef31562946918c558dcd455bbd2f0f0a9ce4619974b3ce1e1ae95b0d0744c89bac142799cc3c799463988f4b8d78795e3a479b5ca13fc266a2720d74b84b0ddf33)
(k 7 11 0x4d612f324eeb0978989ca7cff43ce241c4bc4cfe3ec9ac4e4eab109478e220c8f35cfe0e70977b0c23c9f4d6124850f3884d64e74c3c1466b093f90f24e3cd0fac8971cca39ac25decb0d78d81dd2f218383bd4697c9c32d4739878774e44ad394752e6b1599c9397ca8626d3))))))))
(br 142
(br 138
(br 116
(k 7 12 0x102a32a434e5aab0938d87dce58e26e41cf53955a8428c7533e161a65bd24699d4579172772d51a066e28cc3296a4a4e3663a542cd6e498af29c63acd0222556c501fcd331d26a13a869cb451a4c34e5aab40a7446cab0ab62875698f49daa8b742c3f8ea55b4d42a5)
(br 124
(k 7 10 0x952369d1f689ad45f9562752b598bf28df7270935092a3ed6a4b4a14c92b46c5ac4d56b70cf24d6a998bf8d9136389d265661e4bf1518d8a11e6731355b145a92a23d0f9e850a949cac29997835d3b2346d461e44f9664a8358feab3ead42747d9ca8626d3)
(br 156
(k 7 12 0x9333c3c912ab02ad46b744889aac698d396a8d3a4b47905b898f2ab62852d1b699f75f1473b2367d8b389913b3aad6a8114b46da634ca346c899f651b1e76314a95599ea5089898919074dda67dc84b0acf13508f27507f8af99bee265187d99f1311b3ea8e5a42cd316655b14f243ca30fe51a16699f54299)
(br 164
(br 141
(k 6 11 0x4fcbf13241c8f35d4627d5f8984fa657f2d0c314757cfa3aaac9f3f8af2ad222644ca55467912a8991335d4627cab3c84fcf44fa8c4fc4cd2b5)
(k 7 13 0x11396c1d112268894b44e0eab0a5bed5e3ed4669885a8c939a6431a6858a37dd2e2244c23d470babcdc7d8fb1a74b888cb42d13abbfc9b95728e162cca303f96ab73e9f659d2e262bc4c99ea39191348da60a359c2c5f9fe2d51e59b2c3a94a4cbee4f61127348204695054713ab85fc2cfb4ae22c7))
(k 6 8 0xd3316427918a6992728cd380d5469a4e0fecb44c899470bab8d33ec85a8e0f4106926299444f203993f314c8d73a9e712a9)))))
(br 141
(br 98
(br 85
(k 6 9 0x2b6771f69ccf41de0e26f3d4cdf62654f210ee4cdf643e7ae9045d74ba4f88b39afc3f86b578970be35a258e29c5668e3aabcbf43d162648128454aba96a253f13)
(k 7 11 0xa516e5fa6444d3e11352b1cb729d16f314e44d5e5f845afd32eb06ba0e89a952e1fc971cc35cc639a654e35ca73a44094f134fb4c4cd5b286b256e9241d13444fb319072bcbf31c1e6929cd7c7d97e3ee275d3a890922b7122bf4c827a5f7dabc93afe2e29c63c4c39afde693))
(br 133
(k 6 11 0x24c6bbcc9915e31cab34d1e4c54e6bd2c56d4e658af27daf3d0ab45e861ac27d568ba3e0e45c9953996a31262754624ca322251d749e1466bd264e32d52bf0ab29542296bae9)
(k 7 10 0x639a6f93a4143113e4e93f9cc4a850d64f98993d295d2970aba18c32ad43392267489927cab5faa461956798e92942ad429d9a889d749713b396984ca755252c972a450ce49cc4c6998645e964b9525bc9713aa99095b9cc3e7aa7)))
(br 117
(br 99
(k 7 10 0x24e62be4548fb67a3f1115224e3e1e68b1521427f9caac5fe7293628a8a727f126c567c4c294d23c852cac96c4e9247d137c8ab2945fbe64e54c041e6935988f4a879225492a44993e67ce62624f492a57f0b)
(br 85
(k 7 11 0x5aa4c790f3493e48598a8919e8fa16216895a88788989d2d8a4f23e7da5a33c7cc7d4619e62beca198b0790852c04c55f9cc90a022868f242b33ec88afe9219e80a8cbf7cc9c6987f4488fc4d4e43c9ac4d9e23c7d2cd350892951ea3167138590705d2648187a0e7919e22c7fb7c4d8b3918a1e49aa22bf3a85fd554aa9)
(k 7 11 0x29ccf3145398b070994a8993e91733d4b0b1f22a45133d4a49d33010a32425192342d7f274c869c4d277c9521028914390859c84a310ba0afe4e9905997f2734d6a2269350be4294995faa6de9d0b55197e33ca313267afe168984cc045797e67c2c33e17590c380be65a41c5190753c0429ca349d322fd529d90862c4c5794628ca567c2e7337)))
(br 135
(br 127
(k 4 5 0x89b0c89aac44d56c50d34a9d30b)
(br 99
(k 5 9 0x226ab0a93a5962ae2630cd38fa74599970b074aad662cc8322c2f906ab89b1431626cf)
(k 7 11 0x14e83216a31164c9134fb4c44c8b42d32b316645b0c748b320c3f92ea77982254674a3cb3858cf29d862929d1425aa9cac94a1f4a59ab3c9caa2a4b1626226cf42cc514e32d9e8598a3d01c686cb6795162a5c85aa6faab18630c9f6588f2cd4e2ccd330c619a67b22644aae3e30cab12e274953fb2d9e196950a50ab45d1eb540a8e16b9)))
(br 105
(k 7 10 0x14b23e9d3148f98aff1462649f2acf2166f95ac046b96615679479332d67a23e6b1724ca75463147514650a75d30b12b2ad3a3a58a1571f12e4f98e1fc8155b16262e4a88b347d3aa311f3f8c54fc4e1607d4ca8d1380cb43a62648d0713d5593b13539070a94f98f131524c91355bfd8a0f2a91a44f82ea7c839bd3a27d565c8797fa660321)
(k 6 9 0x25c4b9fc959967dc9c44cfb3aaa41d42827588aae2603ac455652ccdf6c509d45cc57d82ae863cea27f08955b1626cf196958348ea972a62614a7f2dc5999695c9c34aa5e701))))))
(br 124
(br 78
(br 105
(k 7 12 0x97a730f095a1e1e21c9f272ab8988728f134f622c50799572d8392f11b779af2d49d3987874a94272875291b28d3e4e55735898f34e537157070f341c8f43cac95a724fc4e2333051c9e222229ca0e8724ea387848e730f49e270112a439d2167232724fa0287c4cf60fe5398ea5978a11572b08f29dd29f8d9371861f48343bbc97a7227e462e87d52c4c43b5d4715)
(br 117
(k 7 11 0xbec945193e47d573d4b411f84a3647d2b88d0ce67f25a848a0c7e222fe362cc959ae59d2c85878cf19e6119e8589cd443c8d85d48de7139ab140ab33c9f79cd6260f34054151c7c3f8655053e67c4ca38559326580afe2233cf34aca0a7d1743c95c067a43c8fc065b27)
(br 141
(k 6 10 0x226f324c315e6bf0998f8990995fa7e2aa313e27d2e294fe2722725f9ab149e44d1526b1f22aef5191f454c57484b693154d439a7cf35faac4d54e518a71fe26c3)
(k 7 12 0x55ccc79a464ce27351391ae9cccd864cde6ef1f63cd9e968ab3ec55bce7b272564e58e998a099e4e204c7256264ab89c9d6626663bbd8627e19e664e58ec514b277d913101899f72714b91a26ef51c549d8814d59e28c7b22c1eddec779927314995988b1436b8a308f91a3e7b2668b779674b0cf9a9de1727b3fcad8623ef328ce90e94e47b28e2a27d399ac4d570f))))
(br 150
(k 7 12 0x3ad1b1f62fe363ed1b5b89f698952945f9f632cfb9b8cb3ed8e256365d0cb34cc39b98e558918d9f4ff150559fe3e28c69cdcc72ae2a30ca319661ae4ab87c0414655c3e6a2a3170cb5c9570f1f7153f8f3455decf)
(br 158
(br 138
(k 6 10 0x2567f34cfb0ef52b2c24cfa1fd4aa35146990f598fb34d2a34d4a2649f21e43da6a71f669a54a32e8b71f6af2cca33ea0434d0f598fb5794a51a3c1e46996ea113343c49a8c7a50a94faab)
(k 7 12 0x8f9fc48d4ed38889ca9c539464fb3c47caf4993e67ae44fa72ab89a2eeb24e5b875c7c55c5d4e14e8567c24538b333c75a72a7a985b94a519fc659d69ca9cc5478511d442a9ccf5c82a73949cdaa524e32d2e9c9f5570f))
(k 7 11 0x4e626202d30a167c9e22eb1115398b1b19f092122ae6a5b9130af28e268fa4f096783cd4b13628a344c938a38f8ab89bae0224c49acc80a8c80aac8da4689adc89a36ef11b4992f3fb4c2cd32558d752b162a7d))))
(br 136
(br 78
(br 76
(br 50
(k 7 11 0x14511f7b8a990d9487a3633c779a71f90d544bd2b87a661a675a28a34bd2b8a891a5669c54f74ce42242d313e3ac6cf70d37f8f7618d343c3e736d23623eeb5f8cb3adee2cc7bb2c5faaca315252e92eb939de46c28dee75d061607580d2cf30eb1f25680a3f5569d74266eb5f9ee3dd1b1570f62890c3dde4051526ef728a2034ba4ccda77d)
(k 7 14 0xcb3148ac2c17d6665c9c4f87d3a92b3acf341b4c13f33908f327e365149f3cd2b758878789ca4a8319659c3c9f7b830cb332dee27da627dd74724275cacf3156659670f24e8584fd9d0f69ce68249c619964f8bf79c6c93bac2f88b1fc97a7a832e8c343c3eaa51))
(br 82
(k 7 10 0x10e6795631c87aad8a32c89aa69ba0c658879ba3da65910e5599e14e418d65107d4195532924fe44c87c2c9a91b9ebcddf0919e28cc32d428cc3329241cdd661944fe32c87b0c43a8dde21e870f747851539d48fbcda6b924e8d91f1965599451908d330c4990647b2dee1a68f20d0e194cb0809e6653faac7b86575a0d7ea9)
(br 58
(k 7 10 0xd31cd3e1433d10634e6e77c8469a371355ce442d9642dd65991f3bc43ceb43cf420cfe939df2110e3e9431355c2434ccb2f8d3439133dc41afc874f87da3e5f44c17c83273133bd42871d693a36236f31434799afd56a9085b1de612741afdd65991b43ceb49c54ccd9631c47b4c7b9d642d8e69945263ec879eecb21693bad9eb9)
(br 64
(k 6 10 0xf36987f34c43a7c8aa1eaba084389752efa8ac3cf35aa243590e47ccf5188721ef322a87aae8243d6b3908dcd48dbbd27aa88793e79c2d2713e79bbd6b09)
(k 7 10 0x7f34c8fbbc53972cf21242c7f34d72930459ce1249c5f4487f4e48d87f759cd275ca7c21ea3186a1448eb0ef50bcc61c3e121063bd42a30a144a9e7242527216f7101aab4c52d2b61c3d72870398ee8b20c7f22a879c8a71de939dc1fd0f99a4e8310e419dea1849270c77794e3fb0c699178da1e1fe2a939277597c8aa1d12ab)))))
(br 158
(br 46
(br 92
(k 6 9 0x11bae90a504a521465ad6867f10a47cb3a58b59cc2c2d5468d8ab30ca787bbc21d4a5192b47d26126b513279a154ed3)
(br 85
(k 6 9 0x24c890d3849d63161e316364f2362861246d1f759cc29e362268fb4dd73907d2263627295a1f5323747859332570f13f1b6291b3bd0f47da715)
(k 7 10 0x1091a7391f634dd665a7c43dde2cd8b1727214f39878af2ccd328e2a990859a6b5848c334caa9aea38a81f6a19cbdc85c247789328e162d4a769c54e7370a72bd260fec327c938b8a30c539a7c144b528612286ba0e69f43cef9ca9de61447909328e160e6a769a85331b)))
(br 62
(br 85
(k 6 9 0x21667aae69c243bde63ac6c9c8b73bcc54b87954c3c1cd398591f6987554bac878879a499be87f0b2872fc6b528972bc8590f69a1c54afceb15)
(k 7 13 0x11f3eccb1d4508d33dd3219f0917e51c54f752cdc45451c3eaa43c2bc8b8794715a08cf16665c3c84b5c52bcd6a8119e0d24cdf485a66519a6216af28cd3a9a94579a6758a834d97017b83fb0cd342ccb878af1a634a8c69a94a975a3c284a9294938b862b5d3228cb70d34998aa579817f373bd6e24d5f5516e49a84eb1b))
(br 54
(k 7 10 0x1ef3746c43cd731503650d6438aba0824e96af3c82bdf6759a68f16e73272ab509d42a5d621e1e20c7b88343a9c879ee34ca975a3c29dd6aba98a9142aac2484a72f79b8558a7619970f0feeb196f708f7b88723d4ed35c8c50d6a70a779ad442cd34c90b29e1242cb7314a79ca8636a5)
(k 6 11 0x79a9c9f0d78d972991d68d83bcd33ca9ca93988d9a619e8fa9dd6935c9d4538d73cd463cd6e4c8b72a4549cc1d6734f96eb93aa544ca6e43d5609f3abacf743d72a50ab4489322c7f0d35ca154ab5))))
(br 62
(k 7 11 0x4c87f55c2cf733c3fc5b97ef3859397b99e610997f8eb46e562365f236ef6ba244cd562ae566bc548d8ab3f9a6758b72a46996c7d8ab699967f8a8af15f3346c69a365b12a8997e7f0ab898a95fbae16226ab678899f6af2dcd31fe75acccb0cf2ddf62bdd66999659d1dee7523e4544a946eb196f7478d316665bddfe28c47e6695c54a2a7293bad5701)
(k 7 12 0x6ba24759ee6b875c04d73cd33650c20ff339ae9921ccf2ad124e6025d0ab3f9a6858f335d4e7b89cb1d9e30a942125111f8d9d6951e6961d624da71f0a175b3e5e2168fb1c93a6680b4c8f93919ec750bac8fc6e260935b9666989355c7c55b3e42126fb18e44d5e53bacb332c638af759a62ddf62a5962856747405ee75))))
(br 82
(br 160
(br 138
(k 6 9 0x44ca31572d11e43d573d062a7522197274b42accb909133ed0b3fcf68e05d32d573d18629da665a761e991f6584c751862c4ea739)
(br 150
(k 7 9 0x27d72eb34c83895bae261fe1e0ab8fc1d1369a749e869ae50e4f53243c89ce5561ac8f35c2568f47d56d3498d71470f0fa8f9ae4792b35cd6d34ec2c17f0b0e707273137590718f1369863b4c43a269caae1ec5)
(k 7 10 0x23e1d5ee3acd33fcab31d8a3de175d032d470b87885a1eb925687da469ba489a17397b8b6c4d1f226f720e89a3e21eeb3edee7f1d643d56c50e94e6264cd1f83b4e429d12748626256f71a675c9e1629c8f1214c9d29d24a52dd2ab0f7a18a71869d92ae61f3d)))
(br 154
(br 78
(br 132
(k 7 12 0x20e99d2c8dcf430cf30bacb7792123675afeaa3d0bf758bf5590f3cc58cf348d9e31b6f46e67556591b23c55871659e66b5394428cbfab8a21e6ef6783ceb2b4afb571ee6623d672274385cb455996798cb30c35bce5e1df3342d461d72349d7e30ccb7b83f9de6b89967133a597f552bb432e8286eb32def5d0cf55997559091b26691a268da2c42ccba7a26a1c3c7ba175d0f31970f9993785cb6b265)
(k 7 10 0x4ae2685a1e808559dcd71176195683156bf0bf9993b45deecb90aa41add623da632895c4d0b2161fd9f0f968eb8088d99e21cf333eb26590ae42163162654da47a2ac44e1e7bb2c85a1e89b4ca2484f746c7b90e518b928edb0f3288fc4c89c6c9791f89c3e5b39))
(k 7 12 0x22f0910a19653a14938b87379c6c0eb09aeaac28ae487a363a64221442cf724d96678e9559a63d8487b9d4c50ea62c4d0b1133a9e632c837b8f348c74c4d9f09ae9f49c91b172d3839172acf31fc9d8a38b8bf79986161d7132730b1730f2af09678f32ad3921ea92e455a4e91a1e0f344d16ab9469243d2344ee3098088997e6915244d0fa481fc595598f139c9f58b2d))
(br 150
(k 7 12 0xa90b983b4c779a689843aa61e10f6590f79bbe1221ea93bc2fa1e89b4e3e9d04cd86659e70977b3c4f9ae8b8a92e50e35c834c93921283558d31ae5fc6c3eaac7db1de61ae35bac4ad5679b4d1b49847ce4f31e64191e6b8d735bad0f6790f35cb91aea92560d6d38f9af391063cd7e43d962fccb47c253b0b0eb246d3838871d6bf85863a372b3cc1fcc76988375ce626c5)
(br 158
(k 7 12 0x13f9cc2c92a268bbdc1a6d78588b9ae79c2e631b10b9c84ca9c53aae630f2167b89d1863bd96b9272ab87c044e90f077cdc2ca750e43d9e1b43d55c2e4a2669f1570f8f8a1ccc9dc0439942f343e2e1969d196699568ba9c8ba7c698bf8597977bce3709)
(k 7 14 0x1e751316424e463bdd1b0f38dcc61633c90a4af742e135d10b8795d1fca92bb0b8488517297041a64b9a19fc1cdd6c514747c9e32c0872cdf666f346ce61ec44e76ab07b1c666cb4bbbcbe9398991f87b4c32dee10651899073defa4cd1faaaa64243c8da1f7d117328b5a19fc8793b84bbc41a0e4e61ed308dce50928835dd663d7446d0f74a137d328b93a487c25395ac2e4a9d)))))
(br 76
(br 138
(k 7 12 0x9f1670f2ac4fa1e27e6e559740beab62cb42167d99763488b334c7b1670b3eccb22693a5a9eaae8e2447f28e7228c3fe16b332c51aae1e7d0fb59887c4d562450f28c2e9267f9fd960f72d92244e1eb313989a1eab62893a453315651d7e7f166f743c9c8b34fa1ea38588310e9f0fb0f10e2a8833ea8da69d)
(k 7 10 0x174758f87d0fa757b98a1e6eb3de175d04ad73132c292c2dee05f1f58aab0f729e42b987cf47591f1470b8785bceb87b4c4f94e518ff59c2dee17e65bdc89a1f270eb11675c3d6655b149c92787a0ed390a746991243d2721e89b4d3a2e4175a73d2de1cc85a9a2428e1e1665d69a7616216eb1024ec3cb72267591387aad8b2d))
(k 7 11 0x10f2ab09030a7e1667879a8c9395e3cd470b14657a1687b3d2a62cb421684a4c75a12cf57847cbf79a4c2265acf5190921642de6216a325e1e43d8b2d559f41d70742d0f96833e0e27e1633cab2ce1f2da4820e8fa8e16314d38988fc4cb3216a387cb672266798cf0bf558a365cce2e33e464f637550799cc89aae663bc87b2ca1a26ab2fcb385cb6129d)))))))
(br 138
(br 124
(br 94
(br 105
(k 6 9 0xb5146559fe6b06b7f8ff598ff658529fecb1ad1ef7047b0cffa2a3a226a30519c65a8f52897ccdae9d1fe418ff65847a94c3959092668da5eff77847cf5ae202419acd70a5b7a84559f6267f)
(br 91
(k 5 6 0x2ac3fd66f711e16aab899fc2ccab7f8ab52845c0daea7)
(k 7 11 0xcb256c30ff3c8ab5ac4c47c274d7133ed4644c47cacfb0fb4ad3747c6d8621c7da8d133fd5625e51a7495bdd67271032be2632dee2073b49d13518a32073d24695996f713a558cb54dff13ab8cb1477d8fb138d91309d899feb314a2448b7fb2e5f1911b44d562ac8f0ff5795643c3fcf27f47d2c578ff13619093fd96246c31568d9f727142659f62447d8dc244ec4d46ef)))
(br 78
(br 97
(k 7 11 0x3bcd723c45846cbb2d3fa5499aae2af193bcd32d8ef1a739257578786b8d73325b2b3ecff3d1666b87f116ef9c90343cd33d88786b7fc6449dae7f3beae1fc1fd5a5f29e371316635850c4d1f2ccf629e36f714e0fea72323f9ae3e8988f1fdf6464899f67f07f89a2ed36b8ad8d73329723050d24999cbec2ea4610ea19cc4ddea3)
(br 105
(k 6 10 0x80a5e5189aaacfb1322659bfc519d2418e945d4e1264ca7643a3e5622ca31acab3fdde0fe6391b55887519f626a503aa2e438e921d1f3343d4a23a9f10e8ba9546d7)
(br 85
(k 7 11 0x206a521c7d903abafc7da3ae926a359d22964a0e241a44316726bb586b2329accc7fc0c779d30f3d88721e7797e7d24cff0c53bcfa272c533a96af130638fe7d358fb27c89cac7da271d5f9132768ea95d31b23e23b1b5f87d244a57789117e77a95f62724fa445aa727d16a9ca9626a3)
(k 7 13 0x4894abf19ed71267f9ae31d4ac52661271335d9e46c83122e9638cf23c4fc6c1f50916b1d0ea3fa9438a4636935fbec294a70e94653e8eafc3594a84c7c27e1252bbe361de24e4e91276a57d8830f641b3c4f926bf0f64c8bf499f4539de8717ea58984388724ca59ed9e21ccf23a514fc4cfb6ba8c18e75899ae2327518d2235c518519ae4e914f8919f727232464fb130fb8cbfd32b3))))
(br 86
(br 85
(k 7 10 0x659fcef3148e87f619fe791034388b1fd8625c7f21d4b3d2123ee3a1de6591ecf1fd861f67f52a8c3f98646cc58eba43aa3a475267f899a1e1fccfa5ce48798e99b2c3bd1f9ca8c25c7f3ec6e6a19d570a13f90f0ca7f62ce48cb2d4b13)
(br 97
(k 7 10 0x19f2b46c1e4a167c4c33d1e18e6b438a323c8db3cc72714e29c93948a724d0e22c89a365b23e4795f3322695c3cea20c8723c5192baba367d25232ea632e6e44e369167c642bca35391328d9eef1f63ee3656d1b32c94cac51beec64a4c72271b2d89522741146205d32d14649dd27b88b28d6d899942e9968b88f6788ea5493a3a7fa3cea799b89abbc4d4ca3cc4c4d4cb2b32d0e7f)
(k 7 11 0x7f89874b1d06af226d72266b91b3fa8c9b9feb318e7fb2c2bcc77d9464ec43a77193bd96a508f9b919818570918c96a81899271d5177d89498b033edae1ae7fc0c949ff1315e21d8ab5063409fe915983fc4c8487f89c6c8cbfd969315e44d8e464579138d91efb4981ee6e21d8e0ff3b1af4b40c4c47a3e1f527778779f6271b518a308724e272909389c6d96cf)))
(br 98
(k 7 12 0xd71a6a516a0b74abec33d177da4d5e0aba1e269302d92f5743cc789a65663fc43d2b5a8999cc4d5631cbf35c45d5e5f98efb22623e566b98ed310e4e6264ad7e74aad4a7d18e2953312647ad6563fd1b0fac722e26142cf264a515e63a0c2656e5288d9455e12aaf059579f56a937d8a722ea56987d27c3fcf299598bf44c3ecbf44d42af0f25a9f4748bf50a95571d)
(br 90
(k 7 14 0x3bd131278f8e97d9de24ccf89a443de4e3ddfe55e27012562366394657a4c51b3e2619e5191b28d57133f92b126fb0ab3f927135b92b0fe51c4da64bc559fc89b3ddf6d0fe69895aacd30bf4989374becb39385bbec33df6ef84cb491855c6e562cc95126679f6264acfb0fb49ace4e0ab3eb2c5f946fb0ab3ec4cfe2568987d7d98c518a789aad6e4ac1567f3ec4da71d)
(br 150
(k 5 7 0x9da4eab10e55835a36ab3888f32d2b35da69308dc5d863bcd769893a65f61f5567f)
(k 7 12 0x14e41b0cd33ec5f9decb27634ccb3ec69c5d43452764c8c334e2e5fa048f069a267f50aac5b93d28dde4f52f8c835a8ccb19643ca331e2695b4dee11b4c90e46d571910665a566bb4d264f422da622d86439133a556652723989cc4d561571335da6a13f9f41e9563ecab5b93d4bca31561fca38bba5a60ab74a1e63b4c49df62372b26f13699fd431d)))))))
(br 116
(br 142
(k 7 10 0xb318651c6ca918655b4c559430b2162ada69d156204af599a6c51860ff1b6988d87f89aacc367946a518e24e4e2be1624e2ad8ea1216814e8c70c7598d2911224cd2627cab29699a4d02af6283f93a5b839abd1b4cd8a0fe51292909d51793d542be161ccab3fa854afb)
(br 148
(k 7 11 0x40cfb96abc0cf3bc8c9df0f559f45396655a46266ba742ea0e2bcc37d91322634d870724efb96849abcc31ae24cf761cc4558cf5186ba2ca30b6af499f46195615e5d4992735c45b0ef2918cab424d8e1fd0f559ae05f1fd271335d3a0feab21cd71a6464ef819f67bb0d5a75)
(k 7 12 0xab89a3628e16186af16661a2c559fc61b4cb39161fe76a383885a26a3226b334c69b0caf851c4d9f197bab4558ab858d332d1b7b851c2c1a67533e3228cd35a8d330ca333e7219f1b6bc1c42d068999644e7295bdcfa34d1346c3f8ab33d470b08b1fd5622d8654c7f6993723649c654707035c4d4646d861d53b1fca369bdd5aa5)))
(br 128
(br 94
(br 127
(k 6 11 0x119aba5e6b3dd132ac49cefaa9138cb0c3590720f13458448fa8755b4c9a9197b9354eda625f19212b593b2cfb)
(k 7 12 0x13ed3083529464654ec31467baccfb0cb2bce214acb30e5e49c3995ec332cd3438fb2124be32c3212d34a92721252b2cd37b88ca444894a7102898cfe7d14a849a5468f14a4b4ef848a518644cf754d3d65c266a26430d2a51c24d38ea740a384d1c84adc8ca96764ed270a383c240fa519c89f0fb0f2bc244a5358b53e9fe0f139a90928e3aab))
(br 136
(k 6 12 0x2062969528ca4b1d457d8b555abc116ab3c8a93488724e47c8f6992f0faa377a653ac32067db5c13a1e55a5ad2da64cdf6ff13a9ea5a348cb0fe63946fb23b0316e93a732d4c82fd3a654b552a5)
(k 7 12 0x4e98f092a455e7667c64274388fe7d2b4a323ca254ccf0c267cb445a1e9d2b4144693e95aa383aac548cf96895b3cab8cb0c1965a13d38c24146ef32964a94e8c747d5a16a63c24ef2a4facb09baae790ab3cad4a52261e55a44c96a8d4a69a48818cb97ad4618a32a445a7727658b7819f6a5848548cb9392340cfb5bd5455a6e63cb49695248cfb32d2d9390728da69d091accd39399e7db15331d)))
(br 94
(br 140
(k 6 9 0x4bd1328c6581ceaea3858ab34e2634ca38dbbc59a1689996f7139518ff9792f51cada1665ce5ef65)
(br 90
(k 6 13 0x1666591b7dc9c29ccb206579467bacc59b5e4a899f70b2265594612a891adf6b708f3aa3a4f9aed322613943ccd962ac9f69946ef)
(k 7 13 0x6b8a3b5e16698b77d857b0c5693ed313e52b2c9e9571fe26ab1022052a3e86b32c5288340c2d9e23c52a0d3aa377cb44cd0b779f642cd31a67f1f6a38e8d328d13146ef9a8a320e44c3fa8ddf3534843ab442d16d70b344cfb5b9de69d1444e4e858fb5b9a644c65a1c69b5d4777ccc44e4e166ff23ccf85843b0cab779133dd6e910ff659a67f077c5d220fe6745cd233cef3ea8e52a1)))
(br 82
(k 7 12 0x2fccb1a665bdd1315b070fa9e86793acb34d3e34d1308351c2e8e1f432d9f2d0ea67c64a156bbc418ef3ec93d553a42d0313e40d1baabbc133419d56e858830d6b577bee7a20c2a68385bbc67bee5a3bc28dde69d547d9df2d2169790b32d0e31deea156c4469845b4d038396740c63a76554ea950a253cc740d56a304ea8d3e1fd8e81afdf71d)
(br 142
(k 6 8 0x16ad304995669ad607070932aca151893a8c40afd3a40c558cb4996ea309dd2502bf5a85ba045496e509d52afb)
(br 136
(k 7 12 0x9f1a651b5c0d3779f65d4f903216fb156658ab819a6ef3a8fb206519a71b6bcf47d99630dde3bc42dde7d975062acb30bf67956fb21665a1d3e2ac7b9cc40d563bd96873aa7441cef9a83bd433534834cfe409069f24c871ae94956206ef43a2c4190342ccb3bd0ea12e83bc7f43d2d2f3dc57893978fb32dee206ab0fe63b2d0ea110b3bcd39ead4eaad)
(k 7 12 0x23cb311334cab779f427dde46cd36bcf444c67a168dbbd4644d566191341d66464b56ba7444dee35c85a36cf34ca5a26c32addead0a3c4cfb3a8fb6b848bee5a14e599133ed073bcd69120c3beaa40ca35ab5c3bcfba58c3978fb7b86b9fcef899d53a146ef0cf779f72d0d383a267dad430c32cfe93508899f6935a9d55b29))))))))
(br 142
(br 128
(br 129
(br 90
(br 148
(k 7 11 0x1665197e8d1664b943558d7519432866f5ed6423d5623c6f15e5596651c9cd35e8378bab32aca346d1c629a625e4792142d5e6b10b35afcea2cc6f1468f0912e4d63b8be47b3c5c922bf46a4c2fd1a3a8d7244bab7)
(k 7 10 0x1ad7a2fca346c2475be40debd1128d598f9698f91468912293146a55fa7488851444f211a8911a79ac88f28d137c847a8c47907579ae12ab097d24ea2448997e937c90b2dd4ac71265584991f3d14b5985844cb6930f335afc41d9e1e51eab12f2f91eb3468932969ea3da6b9))
(br 98
(k 7 10 0x42ceb4ca54998cf26522759e42652275afc2954e2340de5d75a656612299106a51d648a357e9d15e8993f3cc24567575f84a97e932de5a1ae758e696a645ba36432917e44cbf7594714a57d0e42ab0fb266bfaa841c4c99afe3212ab7264525594cc842652257d74f22444aa265fa64a4a965ac7)
(br 82
(k 7 11 0x11ec329c4790626546bf09129d9e478aaa0c8f11a6b5f8bf256f325628e77070d61e7335f88d2a50b51d3c28d216791f43beaac8593a4797e2fcab36835d86a906bd5d9e8d2dc41afcb62dc5586b5f8349ad9e8d9088f51ae450df619e359269528d1e1ad7ec7)
(k 7 10 0x11f192352f18e2cd0b479e41d632518ab3c91b250b93d8c73ec8f61857ae48c8a28f498b946a541561bcaf94d54d623c1bd4e9d2ac4e94e2748d47a8e4a14351be50908ca9cde9d15e46555a384b5474334d19378a314e8f5bca52abd))))
(br 117
(br 84
(k 6 9 0x4a9d43a9e459851b3d1e8d05f9cd1647869175561e52617f2317e978a79097497a2648d7f190c7246ffa8a8a794cb141468f0bf3db1c7a13af32ac55884d9d2b47b3d1a08323c77a8a6632a5)
(br 147
(br 90
(k 6 9 0x2acbd11e23cc74f9262455679055926753cd2459926558bd51ca44f95619f37518a35f848a7c518ae274d68d24d66f9)
(k 7 11 0xd72f2aebf25e3c8ba9325e5f9fe478e6992425faac25e6f4e9fe554ff4f92a1548f9f69551af451851a35f20ff469ac6798663a5446a8e3211eb333c3ab0cab11e23cff59a7cf2ad11a3fc5197f2da48cb31c9528cbf48462cb53217e63a6f2d7c84e9fe639ac23d8663a54559574ea6ea309d41946398ff27e95a74c735afe32a5))
(br 57
(k 7 12 0x274a70a2469fe9f28c5194e951f2485320ee990794ab3d4e234790ff46afd56c5085a353e2341d48f4f9262ad1b4b3c86797aa71f29f4a90b09342d1f4799e4fa7e8d5183a8e29f0f9256894e91f4ad668d5fad43fcee538fb29ede33c8f28683c84d63e51931ccf08f63a652a23e7727d3f51895a429ba3462d24b38679e7679ac2447c6b79be42be79ccd3b3593b2473f0ab3cecf33b7c657ea5)
(br 48
(br 165
(k 6 9 0x23d4a28d3a294bd34d2b550ab23d4a27c8f4acb40ea8f569e444a5234c951a68f7cad427ca34e8a52b433d2669a7c56acc48d0bab91f69a8d1e17c8f2cd568d)
(k 7 11 0x5ea54a511e8d2329d2b27cad43ca3230d3a30d2a3e44594719528a31fe47aac47acd1a1e48d46451a26a54f88f1663e53e8d5ad142346393a47a94d64648d4ac242bcc733cf38ca1211e8d13abdac89da34bd17a9521646ad54627495314b515694cb45a89f46d16275d))
(k 6 8 0x2bca72ac4692aa30f946a944984e9dd4e33d5e235661747955b14235124fc46d765223c629a69311e55a35f224c2fd669d14a4a88d34cd68f2ae12b5)))))
(br 132
(br 82
(k 7 13 0x7daac5b98655997270f3539964bdf68b196c711620e7dc84e622c7da16afa582dcaba1bec1c666cb17255bcd2e1227f8ab3fe42fb116cb938fb25ef3639ac1feaf31df631de611f4b20e47a2cc712e578f363bed8695093b1d961cdf631de6bf2c62871f9990b9f8cb0cf479970bab85fbcccb157431f65f91747c2e9632d430ab38c647dadd2e2ac32cfa47b3d522ac9d2e4ab922c7156858bd7dcde4ea3)
(br 94
(k 6 10 0x4f9568d0d730d3a1972f7fcd40e6b330cd346c945789d2ae4e24ecb3ccb32ad2e3ece6b508f46847a364a2343f8d67d5aa8c28c5ba16af7d84eb5de64648d6186bbfc35a3da695)
(k 7 10 0x4b8979792b190d30d3a2a5cd608f3fb0d2a23cab51a342ac6ba2c65a4e4e398af18e2cd5e69c9c8589f909cc9a8f393857bed6e97358d30d7459461ada72712a2acb334cd63ed7e24ccf216599ac1670b3ec7289519cc2cc5cb5de650c3fe43277da5d1ab5)))
(br 105
(k 7 12 0x8f885b5d1f17307a5a544a8b95a899222ab27d8b130b956846ae56a05cd2d1e7508f2cd3e0d68f5588f49ad449956c53c90b11f2b2165c9e71f2ae5ab5d2a2cc46c7c42d1e1bd3a61af446972b551c9c4a4ea554d74a8791af290b346ae56a0b393a643fd668d1322ad2e54c1d8b21)
(k 6 12 0xcb4b8cb3ecee44cfb32cf33587dd56b2690fb398cb1dd2e93a644bae43e8fb3b87d96aa4558899fe9959839a64a57db141565ba26525c94ab5)))))
(br 116
(br 98
(k 7 13 0x256b344c7f8ff46bec0a51cd9e252512c2ae8e6cf45d5e937d91331ca712639afde61f2af1f224d13216738388b272971cdf6a520e5f89f89897121469cca6ff55c6c29d163ccff1027fc2d660fe45a43131398994af916623626ff11607746ce54af355c3c14aa787887a95f229c8d2ac3991b4b95646a960ed3)
(br 82
(br 78
(k 7 11 0x67bec21693a0d9e42d335f94ef3133939178cb2c7d81cdf683b3c54cceaa2acf31f67991e3cce2cf4686591e8d85c6c25d06518899dc54a0c899e6a7558ff65c3c8b828e171714eab83853c3c90a728cc2de6d3)
(k 7 13 0x3abec25ceacb2acd321e43c42455c3de62adff333b820445aade70f0fe458ab4b91b39c267aa726e5e9e643d562f4ab10f558bf8dbce7a212d31a62aea1a9ccb39c6d0f15646ce73d3ec8dac3273ac2c3ee321f73d9b91e1d556879550ab3fa16a121611aa97dcf636cf))
(k 7 11 0x4267b3510b878cf24c8d8f993b0e5235d3a950619f630dff458d8ff1a6d787824c83679f425de6599a6d70c767b0e12751ae0cb30e86ff538c344cfb0af519870767853a4a65bfe1635c1fcb799a32a718651c7c30d233aa4a0aa3a91b1b9ab3c998a107f558cb7f9d66a49caf4ce4a1cca32bd2b0b84867a8ccb2ac8da16af35c32cb385bfe1ebd)))
(br 124
(br 98
(br 117
(br 137
(k 6 9 0xb3116a70f649d2c5994e55a9618e5d81d44499322ad1a1ec8324c8b9b89323499598cf1fc6b2fd3b5d11a2bd0222c57a4d8e22c509fc5091f4693c9a902499e55739)
(k 7 9 0x13749459a644c99e3fd2555a3c7d8ff9b857c5e4a930cf47849903395585993b0335cf44e91f63841a946b8b57da4d5e0f24ea4c1555d2e91f9ca65672f103538cf24d5e9514b49c4688d559cdfe25f2904a9cc39a9e867d8a795d4606bf))
(br 129
(k 7 13 0x2bcd716b070935a98efb21e33caf99a36948932941e526af63c4c568ff0f339afd4a558a72fccf19ed71ff1917e7fc4cb6254a744e663fcab878fb10713638bf44c29626204c75fc653b512862fe4a286bf4bdf64ccb514b948cf9996c598b31f47f99e579ad264a4af41b1e275d)
(k 7 12 0x12b266d70735f8bf95839afcd38381452d5274b57a5416a9357cbc57a4e4a54739afdf613eab24c25d6a5b8b54e5567d15179942a50ea49835ad4a155abe271b08b2ade6598d741da634c4bacc35d3a59a2c27e962cca75452e2bca59caae270f)))
(br 103
(br 90
(k 7 12 0xa11f6361f49d75c4c21f0779883c6d0f6587324cf3425f6185295449d13b0f899fc659460e6937d827d7e7328e0e31c97898f33ee1228d1f44e1e28f071732b126fb127138190309da3926fb252b0c7d251564ec4dd68d26e40ceb5f8bf95a3f27)
(k 7 12 0x26e7912e24c9740e5f550a38d939465d6236a39386f23438a4e8ca4e072508d2a8559e913113639d62ad1a4993c89a5cea049a863675c4c114faa34ecd45463646d2e1ae0da9347bae4e2e48f0fb8c86f96a7606950e628d1e28d3a23423d469d9288f4dca8c6c81a36285d69d4a830e36256068f236819cc30ceb4a91b44c47b0ceb51a768ebd))
(br 78
(br 143
(k 6 9 0x61d0d271861ed6611a5b04ad0e961f6727b51852a6b1355c3c4951a147190b3359468d3083894e92a8c2acf352afc1ff435ea54e625459afc929225ea8e4eeb)
(br 153
(k 6 9 0x69a327d8eb15653c0cd39e9ac206aec654a5a8afaac7fc0ceb34cd71309f35da629c5ea3d8695119a188f9b8a5495ae0ee9f0ee30a06295359cc3e261fc50d2784a7df6a3)
(k 7 11 0xf325e330f3ac2eaa58cc0c3ad66518ff898a344d428c889a8497a265fc64ea284599468d15d81c64d392869af440c7dc9c3fd2c8e4648cbfce6c34a88da4cab1133b875c4cd6478759aca321f135997e8d293270933fd1e598b389b4d6b29)))
(br 83
(k 7 10 0x46c3abacf33925c55c0c3fd2930cab81c6475a06207192063fa84ea43d1b0e6eb16f034aaf443ceb8f90943c55c0e7a236f30ea30a7aeb21e8da06b72264de7ad3508d325caea669ebac9ec0e32a5089c3c94c6cfe43c94c6d035b883a5f2944da6b5)
(k 7 12 0x479fe55bac55489c660646c46a3303929271864655f034aca432c8f3fcc71371c546ab75a943a8aeaaa75157517582eb2c7d8bf44e871b1465fa265991375889c6c639664797f03a1a342bcbf2cdf7271073ee368992b3ed13819132fc9579adc359375089547b4e52b5)))))
(br 90
(br 143
(k 6 9 0xcb34c5196e85a4efb0e6275464983aa7cab0ea8da18ab2cc9328c4a5473909528e9222e95ac9ce161969329da6eb)
(br 125
(k 6 12 0x1031fc9ba432726eb720615649c0e862cb3d5564e31ca32fc12e39a7c7fb3a074349e669d1e64993317f1b398ab24e06cf2864de969ca7a26f4b0e6c749e930b)
(k 7 12 0x9d29ccf42c1fe4cd7e734e8752ad4e678d70e6bf29c478d60e68d5f9aecf9a887a9da609fa5a544dd1e59a8cbf85bac8584a94743538d30d669ca451c2d662745ea9ccf6b824d6f29069458a3294d649c2c46e4e85b3d7f031e63ae865b9a61465fa34ab1555ba9c5b9a6a1a4e060d6a322c24cab35c0d9f07)))
(br 82
(br 143
(k 7 10 0x99a96c309363b2cab0ea97b4c938cb998930bda5a4e9d518a363bec509462ac639569323285a9c8595246b3eca2aa953a8389cc49cdc29e763a99e8ba3c4797e53aae7a196539ac1574339afc8c91a08f46cec23d1b2539a8d3aeb)
(br 103
(k 6 9 0x28cbf0ab46d2742d7f0320631ceb978eb23ccb51851a1655c0c9b87340d3aeb5fc6445946594a9466070721622e5e4890b3584cce681a457efb)
(k 7 11 0x8f32c40c92b38799d76756ccb9d8ab15fb3a8655c0e4abf0cb3592723c7f518934ecf32ad7efb2aa5089ba5481afe321a6879d62aceb81c667aa717a5592a11e8d51903206ab5f90311e23d9653a5447a8c8b8a7c0d56275e6bf8c89395e2f5469f15628d5e8b1e63ab1df70b)))
(br 94
(k 7 10 0xcf29c8599efb16e6991a8c869c666a3ec20df634ceb8fa34a2a5f193a90b27430cd74ec0c53881b0d3b2f929ac8f9f647c50beccf468cf8c9199a894a8467a343998675a764aa31330e71f35c8f9428cb0d3a1d67f2dc79a0719538819d6d7284699d71f1ff193ee1695)
(k 7 11 0x8b1d6938c9d42364a4e8cf47d0b235193a87589333ceb819d43aceaa120623dd68d9e9ac2329d9a86919e8d92a8c24e69ca4a71ae61a75023a842df68fa065a206a70a761a746990b5793347d86758c8fb3ac6bca4638756bc2d1a95)))))))
(br 98
(br 124
(br 158
(br 117
(k 7 10 0x1131ee43cf34eacc8ba3e11e4ecbc9cc7d6640c4e503132731757a4c2755a11949a055e5747309d92a53034e54ecf2268b8aea06d73ce32207192328f57840de7195fa943ce3223ef34e62e47e1e14a1fccf46ce626ab)
(k 7 9 0x12b2ccab1664f89f55c4c14f17698a2acc4fb4c5f94e699669d89bdc0fa4ec4d661f4d72722d96f45a95a61d2a528622de64d53e2de731355c3c5f95621eab156bf9d87da569bccd0f578b32dc8790f33e72ab09340956af0bf4e857a1f3955a96262ae878a72dca44788b2954e2944e4da9357895a4d7f3714e1e71952a75af03))
(br 146
(br 117
(k 7 9 0x10ea72aca11564650ea514735d4245c1850ebf5288fa1d1310380afd5617e8faad668d0a72cc398aa52afe5611b451545fa960217ea56ba7447d5633e5e31cb346517438832cdee2bcc7126cf11f9caae26ad)
(k 7 9 0xff0874693b1301a53e4eba5fe2b457a7c52ce6271b15635d135288091b4fbfcd70c743a2e55a951a2268da02ff35c2269f8d9eea54eb4c4ccd256844d26ad5781ad0155a3455ab4639569d5284cd4a8d2b45fa75af03))
(br 117
(k 7 10 0xbf3dd1a4ed746393955966ad2571b1560f7a2c053a5688d1f4a5aec645389d599570f09cabd265584e50e558ab2fde75d5285fa942d5e647e72ab4688dabcc7126cf1263cd0e2df1f9caad5a0cf9781cd15e65f0ad978aba1a1c559f479a953b13)
(k 7 13 0x8b226b302727d2952e4a6da8d14a3ea7452cd23e94aad89aac95a26274c71f4a579bdc4f94e09d49c4c89afd4a09d3993e79afc13e8d0efaeab5fee915a4e84595e3f92eb515e4592e275df393ec4d571b089d754a55883bfcd711b4f9664050f14a43c7f3ece55713469011f4838fb1335c439ee0f68721eab89a953ad3))))
(br 128
(k 7 10 0x15aeb13b03103acc44438ae97ed781840c872fd660e6bf55a35d7291665b8b748e266b839acdd62fc40d6f1335c55bad1a14b270bf819a6d70ab31d4a69c4e232d16a55887c4d5a1e6f71ee0d29f89b4e2221e43e26ab3cc17ea94e95a4653996bad4a07d3c8d3131feb30ff59bdc4887facc4e626ab3c8b3226ab34b4c2957e1593ca3c9d59844cbf30c64899a4aca727955bad1b35)
(k 7 10 0x2be160ab69c1cf309f56863b4c4facd1af789825685a35eeb304fa34ad8daadff351033ee5a1a7073cc236072516655855c3cf346cb62625b073ec96c0d5e46d03046a460687acc46d033aa1e56aadff291f6818ab20ed39a893bcc8dbec378bf79c0c8d889b4def358c887aac21e8f13aa77bb4c2fd1a4ed17368bf4e85b55c0e4aa5)))
(br 94
(br 128
(br 154
(br 132
(br 127
(k 6 8 0xa1a4e90aac358d74595675b0c41c8f5584a9ee8f2424ab5d3ed306baba0e978d311aeb7bacc9387d296939ae423ae5e286a7119a1acdeecb)
(br 85
(k 6 10 0x50c49cd3479170eb0b41d0f599171d70b097b7c3e868724215f4b85a4e6b0cb3bcfa2348ba4e7d4793a3bc90c1d2735a8c9392e1dc9750cb329e1e1ad5e3cc5ac1ccb1e6839ac75a9687d0cff13)
(br 155
(k 6 9 0x296a313e5991ed32262cc39a8de627da67b1a635cb3798839fe268b0ababd660e69f698af52c29367aba96731672751c2c33d4620c4ab5d5e0ff4335d4e2bd66eb)
(k 7 12 0xf730c458d6d306b0d6a3919197bb2c6990e4a87349d470b0759169f798770fe779274f9ac3f9de4fd0c439ee8f659862b30f27c939d66b0e61ddd6f759843c8bacb0c9388c96a59ac8833ac85a4e7328b2c1d46387891bdd1e1d75b49d3e28cdeb3a9a741ae895393a2754630c61abcb30c24e9434aa8e5a30c3bc8f41d9ea32cd1a28cd314e5192ecb0aa1d47d24acd6b29))))
(br 117
(k 7 9 0x14e578b330d3a1755619447ccaab34d643fcaba58e627cab9394b1cd270a344d572d34d2432d3e57966538aca1ca31131355ce41bd661ae83a555e23f4324307287135584e6b3552d54e5646919e47cd6911f54729)
(br 123
(k 6 10 0x27329274f309f13aa389b4c294a33b8a1d2d4e1fe4ec4d1f35b0c46a4e27626464123392dcadfeb324e0b32ba5ca728c8f92252a7626234519944654e59a75860774eacc90a1e216325aa9dfecb)
(br 135
(k 7 12 0xacb4cd730c16665c9d2244c3ba8d4a216b36b96f2df5961a744e54a4e64e25d3949ca582750e65a9d658625c18c7f4bc1c528a2acce626ab16665885a8cb35789ccac539674b0efa5899a96711f596a329695618b36b8559ae59a5ca7aa615eb5acce6272908b618a1c4d564ed0b2572f116a1c4d664bc214ee3fc4d96ff)
(k 6 8 0x12ad723e4f8a4c1d393fc4c2ad2e2268faad860deb325c2253a9f6b8b30eeab2729f16683a5dff2104fc2eae27c89aae662749f2ae4227c42d0e89aad6a23c48a754727)))))
(br 146
(br 132
(br 148
(k 6 8 0x2dc34cad479464e99434d6634e8e146d32dcd6b516e21cf7598819fe87558819a48f8d659985468d)
(k 7 11 0x4ec36c2c858a3818699869514aa3a99448f9219386b818b714635a9616ab1eea1a7e50e4e3dc9528bfc75873698938e65bc2c81c8d4651c7588f699973b7bdc43f87f779d623c4a9471f6988f2cc2acaf2551eef08d479de6b818449961ae068f10361a765e1d673065a155d40e325b86b69a3c3dd038ca764759))
(br 127
(k 5 6 0x24eb375cbd21035cad662cdd614f43069a1acd96f7)
(br 117
(k 5 9 0x55ce429ca32ce3e2ccc311a48da6994e91f55d64ac8c32acb328e4ef9059c3d1f69a1729)
(k 7 12 0x379ace27796f03085816d1e71559acef81a9423d46565665585ba64819a6f91662746b6985923d960b2871ad575948885a8c1ae06ab32d4b2714b879ee3988ca9c97a466b1a68ca3e061460fe8f0a377a7443aae970f137328e629cb34ebdc7782cbbd4e3bcd626e8b2ac5390f2b1ad1e59c0eb22946587f55a5f591668fbe64ec3053b0c950918b39dd653a52c6f566526b8189d13a6b09daca55a6d7))))
(br 148
(k 7 11 0x246af2dc40dd6a309d59823cd7235783592f132bd6e851d60de698d33599ea30deaf2dd2230c18586a31d691abc57ade12952266b824a8dd616e69a545587240cd3249ac55975222dc4a9474712e5595e5b9222bd0b0ded30e6b7249ae12b5)
(k 7 11 0x225192645292a2946195e3fa54a3091273ad0f9c86b8c8952945194a4a946135305bb5cc369899295d7370449470e63eadcd7095a8164f381c642dc93a073b35c254aab12712ad73ae161ac52a76468992311a3e8b73bd4aa314b13092246493593a295472de6e9584dc42a6529ae3235da62ac4a8c352a761e2ac97c7dd6f9))))
(br 124
(br 146
(br 123
(k 7 9 0x1ad1b13b131465794eeb0a321c7f89821686ad53b0c3ad2b5092b3591ed314e0ff395191e0b5319a68f29dfecb15e619d62b49109f48a762624627dd68d13ed3122b784909514a1a44516872b286cb14746badfeb3)
(k 7 10 0x1966196e77ccc3a6531b14a1af3d8c8ff35d6f0310a819fe424feeb0a55592759899bbd2761891294c38d884ca46b987338192b21347226d71138fc9dd61d69104b3fca527e266bccda69d24e44d8665827522a30a344d3ac38d849d86519be0628f132266bc9dd6cf))
(k 6 9 0x8fbac34d2a59b5c0de914cc48c7d2ac31277d8958f8c377c2428ce235e32698d377875aacc38fa946186598651bbe1220c3ce32958191f758eb08f32d46c32be36cf))
(br 132
(br 154
(br 123
(k 7 11 0x34c758569e75b3ad86a707f8e70b1e61ce1719538d3122286ff4389f3995f0b03191b437f8af9bbae4ab309fa187f79856b0caf10f3ba8c879e6a71d61ac7b57acd0228cb316621e65285473915f4394835b0c758914facd3b130ff9c94b1ff43879d22524e9dc5192ecf0ca5a94243cf34e9fe2621e81087a5d02488e45396654d2e43d33479d444ca9cce721dc8525e1e29c9779a7632cb)
(br 103
(k 7 11 0x8db0c8d839a1ce999986065938e6cb24e27697130ad308e64a6730b07d5689d48c6d46ef0d625dd21f546398a123289b5d3a1d28b14e2175749d06a39b8618e6e918651c4c4f94e29d16d714e51bbe36f314e4e50f6589f29dae20ca72369f27220c8d30a8e26eb)
(br 133
(k 7 10 0xa715e10f4387acc2ad3e16b4757c4c54d4e2555e46d3ed70ab29cfe44c3ad2789a7469883518831ce4f3704ad25af1b4fbcc65a9624ab335ccb908a724e57acc93b2dd2ff027ce6e943c89abd564f4e9658734a4a70e69d18546ef)
(k 7 12 0x65906359666bbac28e26ef1068990723c5187b47bbd8623c9f1fc1e66b5290e618f33987351bbd963acc36bccc8d9d644d0f2269d4dc398fe2858622c39a7c7f6b89d77c6de625c73156286ff619e663236928eb32e0e3ae267f02266b4e8652dd2d86ef998a5d0ceb089a1f4b61bbe52a7))))
(br 146
(br 148
(k 7 13 0x10b23996ef24703047ace1623da6f711e3bc9d518af103859a68728c89a456a1eeb31033590eab186488b330a8d1a1fccf2dc65966f728c166eb32dee7330c216779a667328c28750ce4a196e30dde166f7698d375d1c2cd0b32dee75828626ab32c51c2ddf0f1de5985399e35d2c4a94b35c2e06698af08992a8185a9dd6d7)
(br 172
(k 6 10 0x27d0f32cc335cef0b73be66a709d7789f234d375c7c81a329389db2ddecf091accd332d1e186699eceb32e6e30c619d6b332d3af7)
(br 184
(k 7 13 0x206b73bc748cb77a742ccab34c69bad12186ff234ef4ec7c939decf047b4ceb918cb23e47b4e76f71a6758812069d518a3bae263fc819d41cd5657a247f82acb37f9648127d47398b36ba75d21a68f32ca3a9e0d6438e6ffa19479bacdef0b)
(k 7 11 0x55c2cd718635c73858d77590b55d1c679ee2bc34ccb3aa94d78583bcaf5b83a4ea8f0ea8352c2d561870f059c2dd74728e91b5d3a511de6b881bbc81c654e30cb328ceb8f9033ad9e32c91acdee3dd1f146ef1467b91f75d1c3bd56a9c3c7590f2bd66d785a0430ceb5392734ceb8f8d743c2ce8e4cdaf2128e6b8cb2ce1ee9858c321611b4375acc9cb2deeff))))
(k 7 10 0xcb30cd32cc9f2ac23d3e5581ad6eab5a87dabd2a44cd73cc559964a546ef3fc2c659ae469133f88b9e687b2dde3ec65bbceb43e3e47cd744ca39af431f727196619aeef948295decb2cc59b5e169d12e3ce3225c3ce96a37792713f0b0cb9493eef42851cdd1332c51bbd6a46465c2c7d98625d9632d0b51bbd4acf)))
(k 7 12 0x6bc84a30a735e42c3061c854eff1fe5788b6bc2c2cc9f236f389825ceb131453a9862727565bfe32f715640cd74e861c1c8d9e70f67cb46ba1e294399aea72169f2bc14e733a8af4faac1fcd753b0c85859c2d5642d970f7f84e93f130af899134ac4d53f0b7facc2cdfe28d4acb30dee11e778ef5b8b37f95f0b3dc2ad4a2950644c45956ff87a9c529664e88b1df3d297291170b53b5e0725))))
(br 90
(br 150
(br 124
(k 7 11 0x45c49e2e1235b84bec84c1c24efb849d71f0b93ad097d90934e0e3bc839f674aac75972d39992742495922eb8fa745785992655946d35c8498d7030d6d39385997f2743c97a1e8f9965585ca3e6b5fa34d375c044b8cb4bc39afe368195e0bfa1a570393835bcccb3ec49de6ef84887cac9597f270bf959f623c9f2ac93a4ca38fa35d6cf)
(br 128
(k 7 12 0x272eb07213ad7146359cca309039bac89b4c4bc3ca2b906b25ca33e8898d6ab488bf0b739a8c48ab42aca39d8911cd165b9ac1acfb5b86b558872456622cfb6ba5e12156599acbf1b459974499135596643d2e515cca443ceb5c8a32fc0a377b2cbf4e9945192e15651bccabb2dde7d07988b65d5ca26b84a942ac28cab44a34fa5289f24e759a69321ea51662ccab818bf13eb32add621d1369a357311)
(br 132
(br 148
(k 6 10 0x7995a93226690af19ead43c8bbce262867f2dc40d26d383822651abe7279c2c48addf68110f35cad8daf38993b2068b2ac49bae0e0cf568cf2fd233b0cf2fe168b1226baddf68d)
(k 7 9 0x11e498f335c2c44ccb93a16244f377b3c89a4e2fccb23e162ac87b2cf377a74778f3055a35121cd3aef8589c89d31de71312729596798ab89bbd9f3509740e869a91340cef13e1746956aac4f54377839bbe6ef38591349c7da269bc2c28e1689a060fa8b79bbd9f11))
(k 3 4 0x7d7992329))))
(br 124
(br 78
(k 7 10 0x2cc31c52a8e7293c4c49c95a3566f70a58f9d247cb9295471b1567ba02679334ad0146c0c4795644d9e5f9661ac95a3cb3059a44ee256bf35d0d1a1015f96624cb3222a38fa275d93bac2cd3e3fceb24e89a44b93a83589f1ddeeb31d65ca3d1a3a4899ac47bdd4ad3)
(k 7 11 0x1de699d4559261d50f011092465240c4fbad9e0ff2bab959a7dee0ff2e59659bdc5cc0c23c4f9ad0e598ab0d6a32ce3eeb80a345c867c0c32ca346bde263dd298490147c55d0dd61fe84b2c49c0c5592618c9328d9eeb9b82ac9394c4c9a8eacb08d65bdc939273a87fc7c8fc9e02eb0f733d1b034390349c122eb93c043acff46bdd66ad))
(br 136
(k 7 11 0xff1a675d1475ca42ac439575d448ab3c9af5929424d3a56849b4d27ae90b24e9d5284786b59b4c32dee23c9f2acb32fdd62fe075d46ae43dd3e6b8a5c4d0b216eb14b858b334c0ceb3a5c2dd70f1d633e06d79e8b33ac1ce161cdd69f10e75a4f0f4e88d0872bc51e7aaabae96939495553d819d47f956948ab9e9a55b09)
(br 116
(k 7 10 0xff40c42c47bdc24cab95a1e6bc0e7a19645da6f710b4f5a642d57030cb24ed37b8f717e6bc2e07414ea948590b818699969d7b835e367fc2c84a36639fef79a8878918de9d6bc0c2ae1e2ae362cc9318eab81bfe528d)
(br 128
(br 82
(k 6 9 0x13b0913a40cd640c35c2c276979ae06ef1d61568f859431de8f1566b81cf61242c858fe9d1961add62fcab81a357359)
(k 7 12 0x216eb0d7090ad43aacb70a37582a8f2ebac8ab2cc23c6b55966d31565992a3597eeb5c8a306b5f8cf28daeeb11e35aac3990e359aed30e65c60eb3848d70cb2fcb344865966b6a8caaa2922eb0bf758cb2cdee2ac9381ae42cd0e3acd75190b1ae59df6964286b254bf216a33988f2fc4397eb335c1bd665f9ae6b81c26528d))
(br 148
(k 6 10 0x43c81b5c879ae9d065bde6aad1034993a51c93126f71af039e9d45f94b7b8559dc6b21e8f2fc3a922b313ad77586b08725e6b5997e910a32cdee6786949ab416645afca34e8a367b5e068d)
(k 7 11 0xf733c4d10b4f88733cab87cf4a1a4e23e162accb77a747b8f71d6cf9e93311355d0c559463dd9659196759566b2167bacc99abe1cca367b5c99a862ac7bb2ca32c8eb1decb2acd60cf39bac9ca1ecb47a953a0a19cdd6bf2acd710e5197e2fcb39d8b31d68f11eef55c2c28ceb5f9a659bdc1ccd75191355835c4c4fafc4f93a27546d775b3d1b35)))))))
(br 124
(br 129
(k 6 9 0x3fcd74648c893b0c7faae669d0ab4a53d8ca9c31caf8c8a7c652747a861ac9359c04499862329307b7fa3566f70d75187ba7313146d73ae863acd744c50e26f78c850a0c48a568f12651b5e4ecf)
(br 123
(k 6 11 0x2758e67a4f1314311a8363841cac50c4c4189f51d0d9eeb06b8991350843b1c3f9dc75a0c2367fce4e24e4853fa9e862863ec3063a1cfe4dca346b2c3ae7227e968c9093fc7fbad1a13a7fbae4eb3)
(br 117
(k 7 11 0x30cab35c55a261fe868c9430d79fc667aa727a25a9f4e95d4e66a1864f9569d93c7c9ca2210aa5a73139aa3223d1f13f1322627546d793b3ca181475d47d0c34ace4e1ac8f2cc6793e27aac90a63d0d1e4bcff27d67278c846d75394d451c9e3f01)
(k 6 10 0x24e26a8728e733313b230a59fcaf948ab538c32ac3a994778fe3aa853a4cc51d2d2767c4c5198e52c42cccfe77b2c30e964245c9869d5192913acf093678c34ea84aec7e271b))))
(br 128
(br 82
(k 6 9 0x19685ae485c248c98e42d72eb40c618cf758c332dee32cab438ef10ecb5185cbad0940cd74310f49d860cf146abacc26160a385ae42366b09085288a330c65d681a3d1f)
(k 7 10 0x47e4ec33fc23cab34a724e632eb186698479e42159e6b75ae4358ab30c7bb4c30a8d1e28d67090cb34dee8188755903618d340c7ba06c30b37bbfc34d035195652d036188728cf759c251b29081b0c47966eb0aa57986321d74511e759fe3aceb691d7593c8619d68f1ff2918621ccf2add759349031ee215d632e4e81d0c7b8ff698cf52dd69394f49e068f127aec7d7311))
(br 148
(k 7 10 0x4d50b196ef067c0cc314652d0ecb77d5430d4e7b881a8d9e650ab21d4e0a365bbd9e40d26196a17b9a440d0e3dd864983f9a693509d421d56599462546b91328e7303498c328c49a4703678a30d6c308f85acdee8d)
(k 7 11 0x19e7b91933cf79d877a068719651b3c4f9de81aae173d274619a6659fe43dd64f4439d43bd866ba76664f49d21c898a59e93aab08d759d61632c52a8c3aa7a21ca31966b35d0244c51b5d1aeb678469033d27430cd332c59bae6e30cb30eecb7f84f1858e757bcd442d9e156a110e42d568d9e8874e834dd71f20675b3c468a4a1d430b196598fe698eb32c49b4d4231cb346bdceb11))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [104, 96] [102, 106, 120] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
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
