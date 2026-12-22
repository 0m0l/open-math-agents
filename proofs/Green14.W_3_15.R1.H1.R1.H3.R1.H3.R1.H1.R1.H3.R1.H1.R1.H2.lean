import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H1.R1.H2`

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

def rootR111 : Nat := 0x2000000000000000000000000008500000000000000000000000000
def rootB111 : Nat := 0x400007000000000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([104, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 ≤ x.val ∧ x.val < 111) ∨ x.val ∈ ([130] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 137
(br 93
(br 120
(br 73
(br 127
(k 6 11 0x3ecb3054cfd0627e4ee2a4f4d9254743953731448468b69b609676709f3e9665053141c1c7b93f2cd06379f65f0be2a4b6378ad14d98aa6ca52c5996e76d7)
(br 151
(k 6 11 0x13f17e1f4ef571f6b70379b4893b8895fb1c10e6396c6f16efb4d844b1d064b5014c4549223ea24c13acee2325498a87232859dcb72fd9c9693f456025752d45454d36124e4abcc457d75fad7)
(br 121
(k 6 8 0x18a54cfc8586f8f91f43d9c5fb1c2f8728ea7717cde314fd5fd5c4c5222f97e2630b3e8a6a24c14c536f7)
(k 7 13 0x833ec3b9af5f1ae1ef31a585f3dcc735cb32d8c51ee9b5fcec31c7eb5e7647c41b5cfb5bc74a1a4296a6217f4316796a634b83827a753bbac31d67a59094b6a7318f86396c6f17c772a6b38ee83ab91d03ad3a9ed6509969011f63b5d23a5b65a8112dac896a3a6d9ca12535598cab4b29654388eafe762dc995ecc67f0b))))
(br 91
(br 94
(k 5 8 0x204a327c246a734a3420c6b578f6246792f8af60a5420d5a20cf63dcaf23a8a9e4be91)
(k 7 11 0x1ac45b5c7ba12a3131454488da8923a6c4fd3123931878d7919dc549ae305360c14692a9b2524a50ea934cb45193f45d1a0ee3dced174a8a08f6a9216a7096a2662a3438a3252a727e919dd2213f56d121e5834b122449bca9bed371f10628c9b628a726d1a213230db294891d0d71712234c8d2a4852d23b1f11a7f8758ecf444a472954bd4484fd4589b5686b22c8ba0ca2b052a48c419ed22af))
(br 127
(k 7 11 0x5f27a6b43aa416b3143a6c5493d8c9fa1fa4dc54c1b3860c6483bf49b3e84e87b48d3448d0456d14455ee1ed4f3d6289d27a9959abc90a623f62a42e7a3f67227c4591aa71318aa7a878caf44753d13e27d3643d051223a9b27afd4c88e8b39ec855221c9da343eace59bf672f5)
(br 145
(k 7 11 0x5350245abc458bd1fa810fa1b5228d3bbcc18af716707578a32327ea54859fa8ca7459a3e98aa4ee3149fc7c47d527e88d62bd44cabd4e4b51909157b15ae7b17a42cfd314d75789123e1adea8d5491715b2fbdc978f745eb68c9dc3b89157b5d3a0fa8d22e45dea3dd7a915191f1eef50d659abcd74c9bc212c51073dcd6bd1dd222126291741e32bd0a2c258a7ebd4fa1fa6b20ec52cd5e9f)
(br 100
(k 7 11 0xc71ec45536870f64fd074387ea449b1fa7d4f89b13e4f50ea9989dc4f8fd31498aa50e4bc9f0c575a63173cc7591798c2d372d14e1363f3b83ba4455de65152d3f4eb8ba6cde3f453c2cf6454a91e68bb1497a2efd43c7c31443bf4eb97862bae2e1d66f1224c9ee16af)
(br 172
(k 7 11 0x2f50110f98a0f3b1fa3690143d8254c4b758772bc9b3ad3f2f1329d95e1dd2d47c48932af3d9312ae7b18eeb3789b20e989dcbf13f4bdd683abc9ec7c5493a568eb3789d2a4ad4c4ba2b4c52569d40cb50f0b08b639312050e26c98a04ee0817ba6c4c6aea78c59fa1e5a0b61fa9126c7e81077488fa7b1ee6f276b393d4b58250d677593b9fa1e3e4f4a73dd7af3)
(br 64
(k 7 11 0xaf0e2405364e58a1d698d954d8c898ce49cacaa6c65fa1dcaf4fcbc5697a9287bb169a3de5a0cc7596c837e8c50b6af0b6774f896bdca0a727ec7cdf1725a809251314dcb5ee4c5410a7629fb398fbcc8c859d4675c265a47457b043abac84a3a23eeb4891d3edf67227ebd4ec1de774b17b53536630b)
(k 6 11 0x2bd0e47caf4c817c6b4ca1d7b2f2123d5123d6024b496a25ee2c2abce44da248e9fa998fc5c2750e27484a34894d93250c50d574d93a48ce43acb3a1a663e45cf75ebcc568abbac48cc63e2455f0b))))))))
(br 125
(br 136
(k 7 10 0x3f433e6b094b496a824257b3f10e21dfe4fc4e8834a89aa5a794dd3d9ec705ecfd264387748d3e52c5ad3c4e9525a97b3f67bdc2a63fe7e875494654c54cfd26d7272a592d4e44db069e2732f47d4b0b5a28c1a09233067b5f1fe9184db1d9e26d834fae858ce52d10723051549096496b312525eb06a6b7)
(br 122
(k 6 11 0x4d491cb448dfa16f2324e63bce5b4111d679274743cd6467cd5e656c4c9466793ef72de467fce413e67bdc9cade47091537b884d9de63dc9d678a324491aa56f29)
(br 94
(k 6 9 0x12d27e59c644a62a16a3cd652996c34488b7988d71af314c8188c32d3deb28cbf45993e27dee48cf342c26a8d48b3cee25e936b92f2168926a85b3d0e27c91a8d6f09)
(br 143
(k 6 12 0x3f4244ef0b01bd3a6092301122fd3bbcc3bb3c79875404fd1fa6d1c31d3b9ee9309cc2d12679011e685ce4a9cc5fa18b2f42e128aa1c8498e24541456ce2447ea128aa4c8aa6ea6b7)
(br 150
(br 91
(k 5 8 0x1674a4948cf97a6ca98cf978a6d9d5385a1c868919e4655895a54d6a224cf48d52e1)
(k 7 12 0x4743b9c24644fe1a84a247ea12eb43cbc204879789b234548f299212852a6254be779ab3c385024c893cc5152124c9c33f3788318e9b6788ad9c8ca12535538acfd0f0b08b17dc221ecf11684cfd0ef30fd31d323dd3e20c27e6f4ca8cbe3f47eb85172313f6b92f1674f10b70cfc6b9ef532f886a2a6b8f7709b43dd0298bf5163841830d424ad94cbc8aa32849c30b252849334a51d70b3ece93))
(k 6 10 0x12759b9449cf72733f5a89fcbcff72c04949419893172c34938d71ca8197bf497a5298893bcd2f5986bcbdd609e9d67c249396e54c8cd3c84cfe164cdff15))))))
(br 100
(br 126
(br 53
(k 6 10 0x47caf2ce4fbac672f0959ed5e88bfc378a58afadaaeeb19c5c839071988aa7cb73b12d4492d47dd6f308b7982bd4f2b0ea773d88b4ed3e2bd6f23)
(br 64
(k 6 12 0x83a2b3b106af1132d0a721c779d8b4c552357a5a26c839d691922771ad0c274ee4991948d5e7d1724d9154991548d5f0d12613a5f20c9b9686f20c9157b1448e1222f4b43c3bc8e731f)
(k 7 11 0x4ec4c94144a470d09f26d121072348b14449d6878a791c7c8a9231e66f14e5b9ee3e132af2461a1a4af16e9b272a0a458a40457a77150a75c8773dd09489371f0775c8f72bd230d1364c89b4e93927a93d0522c51fdccafa822de5a3ccb721c799de724653915f418a9354b462d060e17c4391737a6c7722e85a0dd61ec28c993d8994597c3d916a72868689c9ecb78f9dc1d4993d9175ba0e4655)))
(br 121
(k 6 9 0x26d190fa7581dd3aa69ee763ac9b96c244d53d9f89b0a746937214269b010872d95b37a1e4fe42728a90b544a6e5a2d4a926d270d)
(br 117
(k 5 9 0x42c1068fa1c7797a4685888d2c8fd148fd344e89fb389f71cb62f09)
(k 7 13 0x22b2f45c2d887afced11145429394862221490abc85931afc45caff25a3e91a13d5cc2e2a2342bcf69d0314f69d91d151508d2de474d12a13a7ba2931909472d848b745c4f642ff80821d8a9d22e9f96d91a34838874e8af9ecfb3527e9894591cf45b8876288b87717ea68798cb6224449cc5c57bfc47d22849173fd0b7284fc44935ad2c94a1621cad972898bcb61af7))))
(br 95
(br 121
(k 7 11 0x4c490a626f0f72321a810fe1319fbdcf6212c743842662a72327090940a8c84a74ef3b1c221e1e3f6471f0b34c87ea750e0def721cb345d372d09d265661e490d0443cb6b23044cace6a28c3ba9e46f51c227498a133f43870a62609dc80a1a84cfdee2033f1fa84a5a8913f709193eacd8e93)
(br 122
(k 6 8 0x849824ec4427566305ee4d60e9309b6085f4e14caccdf1713a28ca0bf4adc85454c896a128d13248b142665ae111a4892a4cbf4f723)
(k 7 12 0x12643cec35e771909d28e122449922284a3484b145191f4cb84f647caf4b62e2770929711136368999096a50d5351cb6162349b090a2a6d588775ab84888918490d4245ab865b0b49bdc47d1198827499599be2e4441be9a5655398cb61611f1732d2bd326f04263ef723298d5e9a2bcea29dc24b4af4c9ee4622509465312622a73196c2d26fd)))
(br 90
(br 126
(br 150
(k 7 12 0x16745e3234a8c8ca7c2052b45e329d1ae35d0e49859ca6a635345d6ed72628751a2411ae135843a2662a913b48ccf3586b9ec44a1d4609a48e7a8d4fae418e8b9c68d215d62356624cb7282989bd129b)
(k 7 12 0x112549274107d2cd31889318fd2c0ef21a19599aa7a27e624f454cd46bcc6961ac2c50a3acc44d9226ba2682f704499e59a625b9d8b333c98a26221129b1f4989a5262049319f118c85ca7e46e528247cbd9887b21e2252c359661de1e91cbc9991141d6c5eb5e7248c3d90ebd22f1124e329d))
(br 128
(k 7 12 0xf72ba9e8ee3dcb73b22e1ec871666f79c7c5cc449489b2cde6164b370a4c47d9e47c79a52252b370a4ece47c3d93e4d893d150e33cb370c444d89ca52b370a4c92474b31663dceecf26b079dd2c9a96e40859cf50a396222ce7d1c2b349c650f)
(br 121
(k 5 9 0x3acb34b449c744b49390a32e52429494b498439ee6f43d238f853ce57a12637a6e5b0d)
(k 7 12 0x10b13527e8d93b4d17a49cf427d0a0fb194984fc657a2f53b1570890a1a9372841936538b741cfa86d2c9ec6622ff13e4d92646a4625a20e472913eb98a849ca494cb44b62e24dff418688926244a6c4fae4d71362e53e136892e4a9988b9868876bcb44fe3e4d4fa8691f13670cc43b9364f9f494c35cb4b14e4197227cfa6bc8e22f7))))
(br 135
(br 60
(k 6 11 0x13584bac13f15429395ebfc8f92d31c4d4e14f887549de1a1de12f3276273356794113e4e966549c3590777599e1dcc759cd5e627d070de4f99e77918830a99cb1dfef5)
(k 7 12 0xcf48d0117a968bd4756e099276a72d678bd19e70cb646fd0994648ca757aff0a71bccf18a425464a952b79189ca75fef51290ef230ef2f8489091f9c8e1969830d27629c77918cf9ac25e61830d7f8ff808b311f19e779ca32244d79ea7420d9e91923a2a6b091c26b9032d7e83accf9abcc31d66ff2720ef394ea5a47c274eecf84c8dea8d))
(br 140
(br 70
(k 7 11 0x13f170adc5c52ecf0b96c244b5d67291716c6f0ee9322ea7abe3ad8b3548e12f303169a9ec85c2ff14d6094d8493d0da3ccff429274d9089d27cc107749bce8a28c9da2f4572c047fa0e0d788c5cf37582decf2f17b173fd9e4ed2d4048bcf5660fae34f646fd)
(k 6 11 0x8745c8ba1622e9d919172cf0b9692709067a04b75793913ae58889d2b5270109dab8932f515485c2ff2226791115b9ca04cf256b724e5e4ac9ed3c5e95f397fa2e3948bc44bd1174e8b74aabe46fd))
(br 122
(k 7 11 0x909fa29d22f7123090a95b90947d4f7328296852d2251d6c698483ca6a779c89d2a46796e3ea0ca7212b3a29542a4997e848d15394e8913f49ace4ab9394d545316b628a9fa1c85ee04b54946e113eb9146549a65a5bc5665b3b2574b0de4f96f435353920e7b8f790a561464fd6d5f8bd16126b)
(k 7 12 0x1f42f6424b4abc85e70d05494653b847d35def1124a53642a29394d44194e4f95b4519e3d9074d4886b20cd75188b9c6243793b87b53d7c4f94ec57988310677146d729dd70902467284af45ccb45396e4fc44d61dc359067514e3b8d68ba185193e5b9ac6396e8312d395527729e1a29e3e2731f1173d1f44267645ae566fd)))))))))
(br 81
(br 133
(br 115
(br 128
(k 4 5 0x1394f44ee6a9ea949aa7a5a9354e58ecf)
(br 121
(k 6 8 0x90d9eb2abcec848779cd3c22d214b61a21b3919f217285697b354b492a5a989b6124f52d4c5e34b)
(k 7 13 0x47e72ad1358bb2492a2a868b94192d4e515123294cf92a2a4c54396c255a13a4ee5b0927715115949398bc35924e42c673114844a5931572bdc4e62249d2d048a2eb73986852ab43d94b3584845d3e2a11d9ca12a527323455cafb27a4f48ca5315568568af3593b45e632d2633d648459332329515728aea2f43131565618facf4b0c72394eb3d5c8ad3e3af1)))
(br 125
(k 7 12 0x1094b49aa5b3f12615b4d378b92f4af270be0eee5324f617a772b8c915a72cb4def7122106a9294b52e5e62e4b580894a5a8908b409deb97292d29b190ef314545ca955a87111778ee48896c7c45d3e3a11586ca59222e02b72223965a15b2d9389115c878f8570f3969bc799ca488a52331556a1e7ec7)
(br 120
(br 145
(k 5 9 0xa115e56b1472b1c8eadc1f4a5569ca22c3ba947b648c95bca45398e9914e8e96ebd)
(k 7 11 0xb59795355e72192eb9e88ea5aa53ad15a19bc5b98a27a96a3b1f988c51cab5324475221dd92b7448ad474538eef30eec97586396e9b0e55a98a4756e4716a5b9dd4b4b15e10ea110eaf1ee5794a1526f2950f2d628af1e6438f6a15a8a114d62abc7794d4c62f2d5b898a1c81272b75ea0c968f723a96a269a8a91d19279cb54a4b5170f72752da9a2ec9276a5bce62bf))
(br 145
(k 6 9 0xad3248897a384915095a16f53265920c957a2d3f162889ddcaf70b7418b78e939648a131dcafd1119c93f31cb78e9caef)
(br 140
(k 5 8 0xad32416e7d9f8cf72c0472a42296bd2cf3b55e1245e5af32422867224e5a0b741ce6228a9caef)
(br 150
(k 7 11 0x4543798ee527637877a5bcc5b8ee7795a1dc438ee37bdc52912ef728871426f79ad47e9e63dcfd2aef3378759ac3d8fd758a5799de96c905e9dd3f2b62869717798871319fadc5b943177e8bd0ee43ad4b77789c9bd1127eb71e6224cf72ad42b4b99faa6c97ba0c22662778a9a6240bdd924fd4b3f426cc59fc24a58a114289212c59fb85e6bf)
(k 6 9 0x1e501212f31171124ec75fa27f0d7984394f3f15f171de021bc2850677a1c4ee027e9dca772ad44243bc35e64753914e7b1119ea72897e9172127e9ddd6c9)))))))
(br 125
(br 121
(k 7 12 0xf53945766e93bf44b66e4664e3f52d6b84fc6b96b1c7ea122133f96b5eb6c50f64e870accad1c2b12767aa5aadb14ae25a728c984ac4d61bd35296ada767aa94fe1de894c44b5ae324eea549ca445a123f4b59f939166fd0ee9bc247ecfe76167390b39aa8b0973c0496a8a39e7217262ce449c8762cb5ea27ea6ce60249de20b39395c5f9925e9dca6a7e98a1dfb1f)
(br 145
(k 7 11 0x27ce725a84adc35cf6394de284bd232e78aa747ea5a384999c9ca4b46b993093965224e7396e6bd6c5b9ae6b8aac413f2735eb627c64adc27eb6d735b145b92d2763a1bd5a6495d31ce772c7c384889ea9da7c458ef4fae4b79c93b3f43dcfd922233f25a84a229f6b84fe5a98a72fd13977c55caf7)
(br 115
(k 7 11 0x4e4e50a54e9cb331ca1927b4e8c939472cc4eb49ca424672326222b4c98493572c7ca09398890d42511529092870d98bdc16f395061a9e8993849ea3a9aced4a2b65747d6701139a794509d2b4c74f2322fe135f232bd9a84996f4f948649329ca9491a087f57c40993192bab7139999ee3fcd67715)
(br 157
(br 91
(k 6 11 0x1294047ea3b1f4cc96bdc7bc5494a0249a668a9157bc0c17a49bc652476028a91123f1d405153c835e227aac478b151596848c7d15406121128ac05ef5d)
(k 7 11 0x2522d602202649de6e2523f6627717dee0be8aa7ec52623865a8aa5e314e19fafdae9323a3952d405159b98e40444ccc80cfd156b862a945ccc45291298b85ee9f20256e521fa89222809caa599a3e8a93347d8e222b131497c04788f19693572ca5156b89fb5c22ad7af915a7ca5ee87))
(k 7 12 0x47ca697a70a2b2d2675f26299c448a8f145526455ee35c49b2612324a6a34ada2a3590f126a9aecb440e0264bded7290b32958a8087f47d0e25a89202b35b8bd3153340413a72a96668fa1c9ea660f33362848c763e2cd4d80adcc617c2658a9499280c9c2f63e25b1d324e5948a5809dc7299280a1c8483cc74c940484a4512b71621e49d4fc3c69b2d4258a2654d8089d395091132d94b5d272f)))))
(br 117
(br 115
(k 7 12 0x87bd479a1ea70d65086b5a97a598c9588774989bbcc84c3d4f291392741626f59cb5ea24e9d78894d0e131f11da19067992d2429caf5ea194a714b54d290d75b9aaf612cf141709e20e1abce4568ad64d161315)
(br 121
(k 7 11 0x96c5c324df3f14e49d3716a50cfecacf02b27962cb4b586858cb453a85fa11a484f30f16262a85eb3d21a8490d21e7899309ab8adaccb59682c65aa17aca4246a99f8acb165a1413cc3ca09524e58aa17a8649433727f237e89d3f5e31f)
(br 145
(k 6 9 0x1151ea359aeb115e1168345c6b37b147a9fa324779fa9d3b864d862e18a779edaf1f09d4261e2d63a425aea713f4185ebd64e8b89fa0d4ecf)
(k 7 11 0x11538c18a87418c51de6e0eeb50935ebc63a0d66f1dc9f2127ea1d9210e83107096b88a9623c4f5629c68787cbc7aa22425038c841a3afd5a89cbd42f50653c261ecf056e127eb15064347ece4d7509114348f99efd5a84ec7c528dec5788948c58f89f1bdc70915b6286f8fbf59317))))
(br 77
(br 121
(k 7 12 0x3c4e79c9fa84cbc949428f8cf73d3c719ee1dd1f64cfc78a5a2851f4b467b9e9e45c3fb9c5398c718e3989666f33e6f6b1191621b58a44d050e45c774183c4c94e9c67718a71c5cf7378a0a2ef729d7e5143b87759ce48b87759cb5cf5b10e3254e3c5ee19e8716a78bdcb625a84d3464cc4b333e6e29c18b4d4c4c6f75f84b5093c5ef3110147ceeb333dcf3b)
(br 115
(k 7 12 0x1290ff1522e326520ff3b8abc467896c7ccf8ebd45c96e294cf4555a22b3519f114a4528a590852afe2b3b72bdc9ea529c92f4d62a0af5693a812644e9ed66132b32c59e2944d61b152cd1623ae14a56e0b53ea3ea533c5a96e1e4b73ea3f150979deb61de3e1ecaf2dcd667ace7701)
(br 103
(k 3 4 0xf511141a0319)
(br 91
(k 7 11 0x6d62bc422efd3c58a3d54e14d97bf5c67ba0c3f47eb14a75f844bf56a78c743144b6b699888cfe3e8925f157eb240d6890d6795a8b5454fd5f8c50539131f315fac92d66e22f5b38e320d2598798fa247eabac51ade301)
(k 7 10 0x2d478ab4404f75a9e2e51fac922a5a87198afd8c9e23c60214e1a58af164cbc204a57896a0eea52259231472a251f3dd7e2d41125b5ab9458ab44e9c63c58a8314a079a0bf4f144b250e2c47a9e2c50d7012ae48a821669d14a98b15e31f0da52bdc52b8cdf17)))))
(br 69
(br 115
(k 7 11 0x40c59bd44e5ea1a5e2a70b77887d2c4509214261aa7919093c6620dee11e6b115e11af3395c2a759ca4a28a78789dc64e181c547090d5288cd053526a1ae82e10d63ecee2a15a3ec6453a34b72720a79ece51597a4ee159c049d9c21dd4a1c3414ec5f90d274ad64cd62a13e5b97e3b9f4549c2a1919230ad5497e5bcee62f7)
(br 145
(k 7 12 0x3c45e9e6f50b77e879a85ea94ac42dde216f5b7ec543ccf1638d63c44fbd4789fac70c97e9397aadeb6c50879933d27250993157e9e243d1d7a8fd3c4509099d9eb2979a9c14e2fb14f128462837d34b718abd7885e9c26f50d6e7215e96896b16770944490a222be9a4c9379dbf5922bcb92fdca1faa121257dfa78cede6f7)
(br 121
(k 7 10 0x4ee02b30a56294e4b53b9485ecc5c70f0e129ce33dd7a25b0d3d498bf58a1ea708d2a71eb2959a84405665e929262f70fa1b47d1ee699896652d758af118a5c8fd449090c59dc067e14b84ca484a1ae3276f798849ca449c0496a76f738c9db154ac9)
(br 157
(k 7 10 0x1c3152325fc0416f015f859c043165a90d6e1ef513d1af15508a74f49fd6c53a6f156490116f5b14f1587bf407f98a1cb724e52314b316652ade02127371fa62b5c62b1c87ade2af10b778931314b718a7e96d376489fa34e12dd7ef7)
(k 7 11 0x7bb24f11ea2f5e280864bf4f18a857dfb3d098d7d92f74062211564bdc5e926244bd57531a98bd4b4f5b5bc652b7064a24a70c949c55fa225290fd4997b15789193c45fa4e023247aa02f12cc7e887ca5e3311fa8090116e5ebf61e3f54264843a52c525ab72f5e315b587291564bf47e9155f849c5633012524e58a3962a45602f10877e9e218b392bb417ac3eb72f)))))
(br 61
(br 157
(br 115
(k 6 9 0x13ebd2bcb91ea325ee80adc4ea022d4a9385ee771018aa62404e517a64c242d5ca84b84eea71ea384c9395ee80afc8f87acd5193853a384f55390938470bd59e275352dc84b8602b3)
(br 123
(k 7 12 0xd71cab53c44f6628ab246b8e535c35dfa70d056a25a7729c8d2bec53f5927896c3cd42384e53ccd75a87727d93370c92f94e57dae35e7e1e2f308972ad47eb24ee1dcd74fc8c5b98a9a9c23c5010554c58ac91c2e522ad73186b9cae13b8f51ca64c4509404b708925a576ba62e1282426ba98b167ebf)
(k 7 11 0x2a4e119f190b764a324dc87b84234815a97f1972c041c259a9dca80859a3462afc152777194e29d8ac984bcc1670f46896bcc33e5b0f50862cb48098b095fbd4508b727ea7648a714238d6a404c547d92d72d872a8433dca47d158e95eb50ee53b266e11d3263eb7192a7918b7166a72022762ad787bf48c98a4042bdfb1f0a93ba4cc59b884c551f13e64b15015b9192dcfd315aef1)))
(br 165
(k 7 13 0x64878ccc2f5fa78c7e3a3d484bc652b7070ad60221ea723ab77e8a72dd0f7ab3c7a8f52b6c50917a9fa78c7d6e23e62bc5ae21e8ebd48495ef117270bf54f231094b5ae3d4a721d9e1dc8735c385caa79e814ee172a1249d5ca13d450cb652475351267a92602f3072a9e7a8f8a94d449adc2fcb379a06e194884bcc38566f567846acc59b8602e7)
(br 173
(k 7 10 0x3dd931125a5f87eb26be1eb2d94adc0b588a0dee27f018ca1ecf0f79aa5221cf79687eafd0f8f86bcb443862c34fd6b8c92d47eafdef419fbcc394c94e5ee808a79dcb39484e8f596d9c3865b0da090121a50884bcd674f0e54b5671f9ab9c35dde39cb735e3e434f10c59cbd6ae454a71de7eac47e9de9d87864939509521aebf284b5709dc6296e9f0c52dca19cbbdef23)
(k 7 10 0x4dcf738d0f1155e95e47d153c4f5968f14b478c2464bde52b71ea7b87acdc2d6030f9484b5074f27272a033788b3c8aa02405152a5325e915405c22628733c9c8a19eb86221ee406674523e7ba024059e8ad3e6a152872648aaf48aa027bb8682e7))))
(br 53
(br 165
(br 103
(k 6 8 0x3d45b909394e146c644b5eaa111a79a022dce17ead423ae1819397a93924eaf26a70b96021c2b113579af612e7)
(k 7 12 0x2dc94bcce70f14f8c91e29f8b8b5325e62d4b9738f13f5095ba24202b5284f5252629294e44fced4180bc62e3d4f15b894c74e524e468a770c05ce14e37a6b3d1354c935468df2916a4ede2385cf0179acc7e9ea2754e212a71bc6ba7cadadd8a0de5bbc4f50de53bce524745496ef13bc5bbf63f23))
(br 157
(k 7 11 0xf320279c64809e6b51ee4c5e6c91667993e2bcd75bbc4638ae35ca731d260f3152253e45cf722f196796c788b72b7177e8a72dd177a8770b92c2ababcb76495b55dcb171fa5495f6ba7def231095ca6267880acd1519e7f9a90908513a81598811f59f018c8424fa48b3c404fab3468f51661f62b015b88a95967c0c33e5af52728485bd3e2b0113e5c97a5bbddc2e7)
(br 145
(k 6 9 0x1eee109f78b14ef079c5c77bdcde45cf76797c315e24e5ea2049f13e8d7bc943d4f79c992728e54b4f779a847e8f5969eeb7)
(k 7 12 0x404f50bd8abc437a4c64a029487e9e280cbd06b70f11ea96a24b7418f73c47e8c57894180accdf171fa7a888a2efd8cb3c8f8f72af193c4c91ee639af2d41896a3eb333cdef31325e99e19f018c8b93f9114d51a22af7405c24645a9723c57a7f1668d252b72828b9397a909167354f53926b1522a9cd0602e125880a12cf3852619f352131913d16644d065a9cb85e6e7))))
(br 157
(br 45
(br 59
(k 6 9 0x91142b11128107bcc4b37087ba02e152b9c80a3e12309538c935c70a947ea25ee630e38c8b129ce35485a99289044b956b317ea1c7e889808fd385ee9f)
(k 7 10 0x8922a80acc101395c2bf7b8c5638855384fdc2f70e55f99301192fd13e578c55f8bef16ba4c7ea322a4c56485a8c564bdc5c8895a98b010c92d512fd1124b4f762bc5ae1e2a91e6788ad80c645a9922c48987bf48ca1e3f5923dde2c52f90121e64bf45a9ce22a9fc04fd649b54e87))
(k 7 10 0x22a809f5330faf703de625f9b82625f7b9f4729e2385ee895fa4c368b7314fd4499e16a3f5926d538455e27eb5c36a9e1e2326d73a1c798f35a9e2262a716ed787884cc47ba1315739013c5090f1425123ea94499cf1503ec25e2126e57bcc57e7f))
(k 7 12 0x1171eaf310d4f64e70b9c39d0f1f073accde3f479d6c73c7cee3f4f33bcd7192509cf3347d0eb10f316717378d71bd3e11252c5c779aef343b1410e7773a9c2953173898b14d779a4c0e14696439eda4257a7d3783f6ce870e556b1d0608d84bd487bf54ecf)))))))))
(br 89
(br 128
(br 90
(br 73
(k 7 12 0xa5a37272349dbf42da0eb3a77190b27f1e473a768d8cf4edfaaf046c6cb244a942c8f20825f964890f38d9e66e639292243a9e5ce9b11b3e93d4d6323951b94829e769ace5022bb29236728cf392c88124e19e966b27b1b11b3bcecf2e1)
(k 7 11 0xe172a368d09d96d9e4a5ca4f63644a94294afa592b378fb7f9e61f6771adce3fc70b9cf69d1122be78c5d1a0ff3fcdcf61e48f9d437a249aa76ababea591a6b73a6c888f1738cf296205ce6b57816e7e8da0453a14708cf1acfb110751f416e768135abe321f47395e8111b304b68d5c85053541d1d3bcec24f1b3f94b3599f112bc70a6a4d64e60b9cf29f))
(br 120
(br 157
(k 7 11 0x795b95e9b27c8b09f609168908d3b877878817ea742053a13a77469173fce74c96e0fd40abd3e6b0d74e90a3f51623a8c9b5213f4f223aaf22d7e2bcd72da4c8b87d2353e568ff0773d6728ea043ca4d3a16c4eafd4a7f)
(k 7 10 0x5694ab714a5688b468a542ca425689466be16f392af19a687aaae6b4cbfc3f899358514d69f579453f63e13f2b1123fa6c4c93a6b7ac5c3ca7e2951626c2747935d2c4a5825b2527e9290d72ba6a7a85ab8fd8fbcc4c8a54984c9e5364a53d42899608992941ad3e205364a526ad579414e50f4e91d2828ea64f311a4c96e11b4b49ca516e7))
(br 115
(br 78
(k 7 10 0xa0c5494d744da4e8c87b22dc33d0e1a0846cac47e835d283159c9b452e6aa08630793e94ac514b3585146516e10753ca6e72c70a715d3bcec963d8a745c3c2891a2346f24e32116570f6a7232849326b239194f8c509935907412b71915b8c8811ed36512b20da9b35a367345)
(k 7 12 0x931ca84a6c4e5322b5367927a4d44cc54f24d43ca333d72846d749ac36128513613967a0418506408f29f115394b6935694a232e50db394849c8ff24d59909e532af0c52ba6d1e61b5c2930daa7588792126b1c246a4d5a394891c3394254a0ae35927212728c90f3cc542b9262351935b95328b1124f4894993e315194c91ac1))
(br 95
(k 6 10 0x10317182b708942a943f62e1357ea14c179a644ed1f3d5e69d0e19da5e27a9abcd2f137aea433b3c894a129d4688126c4eabce18c9153f68293)
(k 7 12 0x42a7c42a6457a062bc7740d1140911214a5a4caf35a7457ab415f538b2c866e6bcec5153a24d8357799ca22c4f5ae9d7ea344ec52b3c4ec8b40bf4a08f24e50946bd65e26a7926a8d11a31cf2f57fc3c8c840a762233ca0cbe062328b47c67a5f03378e54247ea2ca29fa132779ca129d1e6499458896e4e5fec1468772dc67c0c4ec444e8c72dd371f0b78d89b40a4cf2fb)))))
(br 138
(br 120
(k 7 12 0x126992dc2668218a4da0462a944d916b79db9c10aa52649f4485095ce7294d74e94e14a4ca244ca9cb6274a52646b29d172307398c728a51f53e4c5af3b4489f43c24e76a6b5e321ca931e48e9ca6b4cbfc569ca6b89d1aca791893738d707145ab56f29)
(br 126
(k 7 9 0x4744cc8c5f9f65096b3109b0aad74490f4cd044e89d7d845bfd0f3ec4e91629d5f235084f9264dcfc4d9234ddc24edae9d0ea3e8f212667cdd02af5ace42d8de41a1e27c936b857a04b79585791622d073943c4e89d28516d77f853abc5095e5ccae4719)
(k 7 12 0x8ca4ccf13a4998a24d6e1572d4f69d24c9da2dc22766b23a72a4d36e725e1270326a386a70973bac4da4687831ce50f6d74ea846394e275aeb570899137390264ea8b10653a7672e11311423cce5362d24ca728b275c2e573bfc4e9264259e424fe33d364a49dc258a0b69f9389dbfc4db3d8e2849b2144db0449a2d6e13a24d16ad47426d032768ba7aa7392a63689b63b95cefb)))
(br 143
(br 120
(k 7 11 0x18ee51fb1d35c49854ced124750f2b454b5e52b715a5049d29c7b879ca26c44aa63ae705b529322a4fd4e94e39435d12b713afd314f72313a2b58a1364ece5fb1724e1263fa95524b52562835d3b3913a99262a913235ceb4ed65faf3)
(br 125
(k 7 12 0x28294bcc60844cb48d548c74ece49e836aa4b7ae87b33caeb9d3b110a9498aea9a794d91a19c7b4ea1e2749b12d54a4d5a48c9372c248485b9ec9326cf24e85bcbd2333a1e48dca0ee2dce45c9325493b3179bf472873aa53207f2265aa9304b5296968cf39cb79c9e53616f2d0f2c1167338e173ad5262727925252e725a939574f33731caea96a2b9d3b1d)
(br 126
(k 7 11 0x1170def3262729179c9e7370e5474f335cde33c9313a4d9271d9b8d71271da5ad43cd3626e5a45e96bf0a72d88d28446a9cd656d1d1574ebcc2bd424c93ae53dc8c1e45b1fe760fa6ba75091324ecc4f70f)
(k 7 10 0x54a1e56b9c72c0c564e5252acc848789b50b04758939a890a5ae74dad41be5a9ba464852d738a587aa61af319e918a91e449b043698e9d15226c7b4e99dce1821324e912eb96b9e3a55cab9bcbf0b72312da28c19092d1454ed05d6e77983189d4696e23499549dc1bde67f1397391d5b89d9a9ee1ef5))))
(br 148
(br 120
(k 7 10 0xf34696e9b034adcf34595e2b496bccfea51e67387b22ceb2b83d9746f1ae5ac8cd614af33fa747aa72878af6b9e623523738f535d6ea7107569ca6b8ad35d6e474e52b5ce52d5d05b9dd5c9094db3c9de693)
(br 122
(k 7 11 0xe711a2353af3055d4ef3458f35f81a54e2c5e68ea2dcf2113a5389d3ec4eb9c739f691a35e70914e5788d549274e849aa49d7d884a2caf2a42848da2a75cf391ce39cb7418a92763a13a5481bc934c93685275ce2a49d509ade72d)
(br 121
(k 7 10 0x274b524eab849ad6769689d29c9b28aa5a4dcee50a116a93ab834aa449b95ce17e37a6ca533c2a5420e7359a4a5385169396c347d89b24c9d5f89d15a657395726a33c45a9e473b14e29e6a1acad49b9d1a17e4d51b3b43c498d658a2e5b09)
(k 7 10 0x1164e95c386560f74b889ac9d95f4ec70d2cf6cf0d6a58e18e84b5525ab84a5c255a930b52fd2f4990f678464d69d0f6cf08d386969373b945a9424252640c2ae939cc4449c3446a1f0973bac25aa90e749ad63a4e440d26c10cf878a956cb61a16f1b1ce0fa7b67ad4c12369d8889d1943aa342759f0f12645906328a946ab612162e725e93969514b573a4dcafb))))
(br 103
(br 158
(k 6 10 0x1ca2d5c24ae22e71395a9caff2425a890a32a1232b516ae772bcc25e8eaa67223aa92d5c24745ace622fb24212b919ce1e61f21429110fe87ce53af509d418f22751a2e49d27c70a9c9cabd6afd)
(br 178
(br 125
(k 6 10 0x232fd23288cb4738274a9a2b9c9fb1de616f2f87c24979354bcb728ae731e1252d3f88863cfd2f25b377e897a75eb39)
(k 7 12 0x13b398c90f4452172bfc13e4bd071915b4189d57ad67211b1909ba97393e84f926792a5c2b572a1efd01ee729d87bd472a5a43cb521ef59c8c72a46b0fe54a849dc3cb59089dc3e121263956a24d3a7d26e32f321a26b4b0d63dcec9b8494b4ad2f1ca394f73b818af1e421f358492f9ca75eae7))
(k 7 11 0x20e731943c4b61a48c9dc3e124349da6b0973bcc27262a6a70cb61a1125a8aeb9d3b398892d28ae731e12fb04ea0e3220c4eabd6a4b44ec45f64b5e612d4687d4995eb57293b4b61efd057c8e423ec4d5e6e78492318efb0c531cf248d4b4eb9e7218f2d1e4a2c243c94b4ece61ef5)))
(br 158
(br 83
(k 7 11 0x45c850f16a2d642e121e4e470c85cee5050b04b5868a10e149ad4e772bcc2a49d9c845c851a1834124e5b952a112f26b218da361e0a95091b390aa428a92648560c85cef528212faba15112be320e12e517230f52e4ab0f4689943ceb05d1d6622dcff2ab5c2728b91b84af50888b5c88a76b910646926e12bd6afd16e475ce24de60d2f50f6af9184293a7b46c90a568d9adfef1)
(br 88
(k 6 10 0x484a92744adce7f9397dc445482baf343cf3419692739c1ff0f3cd32852a642f507f14273bfe42e521e7290f3c89d09379a649b5f824e335f0e1119799f5165726542fd)
(k 7 11 0x1e65a60bcc3ce5a9cbec90a724e5213c88b4b4af54b9c799194eb847f91d4e5f71113a4e4b77d8b787843e8290a657e30443e8290a735d0c1a0a429c9545065a908799c9adcef5272919377983e95f3713f172dd062dcf23cc9d1e6995fbf45b82b8d72b4e50f738b739dfe27c9b26e9339de6f1)))
(k 7 11 0x4249291796bc44b5197da1222f0978ab4425ea15efd8c97e25af5738aba9c4fc5ce714e73bfde32b0f591853af5e21c2b77d90d3c40b675a64e196bd5cf390a77f89687929e72f53c5cf0f1194247e9e284af4f50be5f91b2d8b85ec644297af113a7892384a354e132468a53fcb42053a4251af511a4b5e24257e936380be79a0a72f504c97ca90de2f9e65b0d3c5cef3)))))))
(br 77
(br 95
(br 121
(k 7 10 0x932831f438a0c7e2e295ce3f5212630953850bc4e77bdec7b9623dcb1126b53683f5429128a968939fad51225a891ee93252808939088978ad54a102891093c52d52b144feae55d3b4fca17ba4d825b11f539ce4adef1b)
(br 128
(k 7 13 0xfd3c411a36a9d2643ceca2a82a6c5c475e30b22ae70f22356a1e2fd4288948adc5a9ee6388dd4c9da67035b91573bec222891d62e56449b048b075819269126e45682855b90926a4be831573c343792616e852bc5b92257cfcf60da2fa4c43cecb728a4ed2fa0a6ae78a86d0b240a754a21c53a4c468694288d489593cadd82c5)
(br 114
(k 6 9 0xafbdc819f6871e20c7331e31f4e888a5303112fd589ef1713194a3e22ea50b5a5a562c5168bcc5ee4a47dcd49a8a764878a747f52cee2ae7)
(br 100
(k 6 7 0x454ef1ce848b739e2afb18a4e9f62c31d18f2d09d5389fa456f3d85bc42832f42c8895ba0c5d1242e2afd)
(k 7 11 0x4548893b2d85bbc314b716ea7979338ba16fd14e45ce785bc43c6168b931262f11319da6a94c55cef70f1276c7498f11fa47de2c7858f5112fd0898fa16f18b8fd3c47ec2c7a88978b0449893a09e29110b1e27ec7d120f2fd5887e9a54e3ec94a44779fa8a9e526b55b9213c5312067dc55cf1d)))))
(br 103
(br 115
(k 7 11 0x7aa741ef0148ab448447523397a84e4f29180abc908a123a1ed2bac9e67227cf788aa43686d3e92b404f20f395cb552212f3394368ff394547acad3ab104083937a0c7b3687b3c81e6430111a9e9374f61a3d65b2b4287dc4496c241b6723ca5b0d5492111b4523a46bd4568b3cd51b0948ae413541c549184919424435359c9e60243448c2552c7)
(br 125
(k 7 12 0x1094441fd4ac111a4351d454f24765ab92c43c9524f52940582771e6212ad4e89f2127ebcc84ab552870c1888a12c4b9222c19c9095692980bdc3690a18c7a93d22b704b63a475113fe727923a915b850ce488c755240494a3e9dc255ac7)
(k 6 10 0x10a4ad530d13f113949589d1e672f51eef30a2c45217290d0a99c9ca27ce560c45ee24294cac2755e44583397a898a52c13d458c85e73716e56982314ad4e8c5404ff18afd5785bb049d4694319)))
(br 91
(br 96
(k 7 11 0x7b89cb15eaa11ee4de02b50c58b8448a147d1a6727a639e48f9ea3d5066d9c841a263a1073d11f3cc7462a3e8d80bc427a8aa4c4567642c6da6a249db140ba89111449f4ce21a8936923299c894ad4444f242d1f4a56a890f2c58e89ea8b5f54c2369b1f1173b2ba23479a6879235120f246a44b549c0e02fb)
(br 90
(br 68
(k 6 11 0x2074139def0d2664c506fd1f622a85bee1a2163188a794cdfa4953d3f5e3390fb9ea5a3ee1a20c7dccdfa3f5e2c91f61f67d7e8e778c74738fd4763e1ee832223de075f4dce78688ac0df701)
(k 7 12 0x1f67bc34648af9ca3afd11d859eef11190eac94e43ac75fa7891d10eafc36021398fa1a752728eac4db3f03a93f99c2d29498f121491538fd718fd58894cadef3111d4e442c054e4750158a94488f73c47bbee524b46d1fa80a16321d4988d68515e8da459239cc91699ec043ee9aadce470c64405c28ed04f315))
(br 72
(k 7 11 0xfd2367bbc424c9cb15e26d1c2326523c4c939d3b3847d9e28da632962847cf250bc440cf298bece70fb869fac93a9ec2521e6768fb14937d9394a43ecf794d0494a844e58a499e5ce1268eca5e20e73eceb0d14e5d126539373eceafd64c543788fc74933c91521a8a9e5ce0f73ee730d1419cbf54224c4a67a5d3f51d789033ec7dc542ebc42e8933cbf59289)
(br 66
(k 6 10 0x2248a9157ec647ba2ae711562bc46287e8d6c542cf750898b1521455cf2b11a3f5157d921455ce314a578c04405093c48598afd3d8f125afd4492d4f4629067dbf62ac9)
(k 7 11 0x952b58a83078b16728d18a1f688a3a3c4fd64c7c39e3a3c5930b40512790fd58942314e736878954739b44666639cda39d62508c95c9e62aaf085c55f618ea2c55ce1922c489738c939e43153c8a52252122a3d4e7628e785b1de21063c99278a25fa3f485a2afb097b14f77abc42c4c55290b3de6214ea52c4ad8ab9cda8b)))))
(br 99
(br 115
(k 7 11 0x3143c60262a9462862cb4628eb390eb0985bac2166d3a86d2458a4ec7514264a1d3a3949da524cbc4830991d67294a84ff1512612d7ad6d8a4c4324c647526eb8f8a5c74474c94ad4a98cb616a911124cfb3c65208ea1a6d9cbfceb3c616112a58095b54d2d2762ab5)
(br 90
(k 7 10 0x3f49d4044e84eb24fb8aa02ff1117287ebc5923fcfd1fefb4e92f3fc4eb262a1d4508fb3ace478ab452912e58587d4351f3ee028722a446029f10b77919455fe7e885cfcc1788fd216f16489dc7c1d6970b0fa44993151e3298e84752978c2c999e2ff728e122a1ad0d449d60293)
(k 7 11 0xc513efb1ca8093e16ca14990127d8af111a0c149cbc2dc2cff78992a718a3150b18a3ace44e8ba3aa4c7ea7d4223aff42df609f3fd8a85cac4f82dc7d271d78875a4ca714a75a127ea7592a920220319202c92024b54d2951585bc48a8a185bed0e1f678c55014f850bc450bedfead)))
(br 87
(br 115
(k 7 9 0x21b0120281ce449ca44065653e063fd03b3942484b52461ac910146428b26be2024fc65391023c90a48b26763c652c51ea538c929cb116a86a4e5228aa9c250d8a894c349ea3a1ec93949299cbd58a2521d6735345e16eb)
(k 7 10 0x14e49b04859fe8bb1445dd64f8f63143dd8a9f60a847f89327e2a42d17758ff1ec62a7c5389f395ee9360bc488a02404de7f8a73dc2c4ee7b90d53bfcf61ac75ac475b8c8a982f74f8164eaa718239652f749ad42c5293b8ff9b8a6bfd4e1ff3712f7e90b788810aa4e9edfea78a849cbc274df0b11f23e6f4e83793e7d5885067a6f62c5dd6c9))
(br 115
(k 7 9 0xe5262f12a45150247cea9d24495a12728849ef31212eb5490919289212eb48ae41530d7b836ab53d7889d5290d11d90846a2e72f5272f17587ba4446602789928b0818ca72245929d8ab144a53978a2a3c63612138843ce4daa51e33172872a0257cf386a948683d9d46d225cb31455eeb5)
(br 100
(k 6 8 0xfd112348eab5112911e67fa12276024554313a488f6c57ecec4ddfa2748723a9e8b70b7893779c7c7e9523bc44bf56a3bcff3f53b11)
(k 7 11 0x809e688b043f50a3f622c510a3ad8a8d05b499ea42e3e3cc859fe305062451a9313d859e71f1014e65e7fbd58af121642e027992f2963c5192dc2cf30e535d952622af740447519728897ed9cafa6f430e57f9ee52d377ecc6763dcfd3ac7f9ee29675225fb3110ba5a6e3debf0d889013f47e89378cbc24de30b3ce3eb5))))))))
(br 73
(br 95
(br 121
(k 7 12 0x1fab107798b1b4fd429127442cc548872b85621c27ea024953b84ac67e6d1ae539225a9ec1ca5b588fd4b4a13c90929d0a434fd1faa14890d3bd3f5aa2442cf518a85a454e25af1242988911f6530d3d542c110948498cfef64251d49446872ca5099a9c23f11d495e290a1261525286535d1c262a1731a587ba4a9d98c709ae122c543cfc4d4e19da0262a16c72d8a726a70bdca2a7ae725280b1e36a5)
(br 133
(k 7 10 0x25aef25a2d662fd2965667ef11de425157b8a5789093c42965aef948789fa911faaf3a896a3af13f532c91154264e1dc84a2a50a2dee54d4b09950cc5fad72424cc60a0f4b1f9094094d1ce8fa4ec1ae878a067f01)
(k 7 11 0x2947b919728e577919314ef2dcec97a9647501142e51cad79da2c7a9ce3dd156488ea52c580907252e772c6c808a12d4a572894b9501938a1109395625096c8b6b8f14251522ae51c301131456be4ce5e3867ed79d88a992385cab122a72a84475014c9c2a5738d711d5a87eb251d45ac56efb)))
(br 125
(br 91
(br 69
(k 5 7 0x58b24196627b1fa4883ebf4913ca243e8894895a23a9c9f4c958c54c1)
(k 7 13 0x46d429123a99a0647636b512d425ae648a1488f15a9114a4792672d1231bada246488725ae135c4351d285c31b0833250e285c24b5af335491b1faf74252252d2d192f723b1b5acc45888d9f56a3dd1b425231506770a1a489292370123ae12028aa1291569090f23f5c23f5233912d46d6a3cc7552cf1ae24499a228ab5d420ff3320284a453ec1))
(k 7 12 0x22b3b1122748b52b141eefd425128a9d6bd088911476773354911425195eb04425221e656a1c88b9d5225a830fea113b84a342967284a1a8eaa58208d84a44873dd7a22226b11436ce1fc8dacea93863a19c7f809dc8ca52386723f5e680a1c274fa488f246d010b23ccd4fe4051a4b51b23b11549354049c929aec75c2e7252296aea8b2980bdd6acf))
(br 115
(br 117
(k 7 11 0x515574dc14b8ec7c50ca55238478ca56a77216708c91eaf3589ac8e98a3d454c25825696acf19e568634650b3e8a598cabc650b35a1a13759e72f54358aaf09cabc8b628435531b5a8c507a9d67279cf442de25ac7582a7)
(k 7 11 0x183192a43a90794b14c720217e2ab72662522d63a6ba595352c97cf5438db3c5a850d2d1b608c5305160a9449832914b016387b04753580ad4d74b2131b67bcc3cc52b956a2964f6081b49162983391834b4582fd4c3054f35a2d5e22b394c4608c1579691e34b48ca56e52c4c6968926a96a723ce62a5096ac512609ad8f0b))
(br 100
(br 91
(k 5 7 0x2369d91d1fa890ef949ee9a20e2b030f13dcef9489dbf457bc6970b)
(k 7 11 0x13b15a438f1162629b54a0f74fcdad7548434f3469de3ce16a55a885bc479c34fd10d3f452c25e6c548a9c7e81adfb2f759298590928b013f5e63bcf30f352c2c47dfa859e6eb5a90b41c789dea52523f616eb54b1c35911454fd6ba5e167418839b8c53f5af2f7587b96c3f0eb4595a77ca429d0735dde1d68acf5e23ae96750f729cb637a6616af))
(br 120
(br 121
(k 6 8 0x52b1427c8b629825a884b1452ad485b049bbad06a709652909538a52a652116a58082cf4d75aa44c4de7729e16c7)
(k 7 11 0x57854b1e3a152c71534f58aaf6bcbc458a6a467222d7a1ca8e96c9ca0d82122592141669a5ea525b29a5ea534b5a852dd6609ac3797c50d1f272c52da9c97aa61f4c59f9de835781b47748ce41dc8948c74535313b9de15e7521cbd9fa0d6e14b3913f3956a6f14e808b52a4a58e8a572d2d8f0b))
(br 90
(br 165
(k 7 11 0xff14e1070b449d667bf40a798c2d1f33dfa18f0b11f7eb3dd71d0439ac88a52776787fa9c90843a25fac785b94949072944667ea7708a79d8b3ca51d67c047b967358c13accf0c1808fd67a0d8e3dcc1232246421ad6594b954ef3)
(k 7 11 0xeb39475ab43f4e53cd423dcaf5696c1c2778e95a14a57c2dca799bcada1633c679e6c775a0c0e18abf6723f4ff8e846d4a4346b57b8e02798a716d7ecbcf375d041ae068d9d621c3eabc284fac71fe474e57ea02a72d8859f4729e6a111ba191d9fb3c8395aaf3787b1825b8ef57c2c9fa5e79bad07191013cc5396e7621af38d833dfb1d3cdd737))
(k 7 12 0xad18aeb15ae11f41ee7e838ad758a927d82d7182678af2dc5f1e6c115ecf358c12dcaf3d8c12dc9f9deaf85854b1c4fb0427dae33d8aaf75a0c6087a9e6c1678fd27cd71faf3394348eec11c26b90b304cf79aa58e384f51317eb5d6e272a2a1a8abfcf50bd2ddaefd0fd97bac2a64218ea911a5498a3ae52c1868c77ebce6e0f37e9caa72747e8ef3f56ea907eb5ce58399e42cf375b1c759ca79b0632a1)))))))
(br 69
(br 91
(k 7 14 0xc51dc64b5c39d4a8a9fc39d065fbdc7ea1e809921097b9b515568fd0fd3c51260888a24c1adb1439d12245830103ca246b5e87f245cf1522242488ae68a173237e8e748bdd3e3f51d25a4e61a849e28e88948898cedfb0b26248923224837ebdd5213b8a92a39d11385294ed5b62873c5562570f11e3294258a305093c602276e78a9fc2890e4b515476770b12242d314a52341bdd4afb)
(br 95
(k 5 6 0x29d2f050b95ef232322458a1eee519272ac5f6e70c95887eb5d430b)
(br 99
(k 7 11 0x45473c047d9ce50c2c255f673942c513e4ecf5252a179a9c3ecf1859151e6c5062bc4fb438c552c2e5a0ff151e6c51ca4b5154a475ce45287943b15e30b5081ac7f7dc5452c048a9e280b14394f1a58ff55e730b73ab448ca573873c050b649295092342c7a9faf3216c92127ab9dd6212a0ca50113fb69ff0b27654d4f738531ac7d50c55f6b1)
(br 87
(k 6 9 0x3f62a3fdeec923220e8ad148894a64c844e52980a458ae713d738c9192e75883d4ae53c8c7892914e35ce5eae76292d4647e9aec93c4e785bac3790735d3e3fc7e8e58cc2c728de4fc8d42e3)
(br 83
(br 121
(k 7 10 0x18af50c19e8c18caf4758f7918853d58a2323167284c8d7a8d3c41e33d75872c2c2766b014f5823acc1294788a9294919c994788eb296728d62b9c4e5197e8eb7887a8a986ce49ebc475a46fd6289ebc4f5216296530d60a8491909988fd348e53f5424f4910f162a95cec9)
(k 6 8 0x35dfabd1ae5ea3455d4598a46c91821ae464d2fd5ea843c49ca1ea10b95ea7e4610650c645ebc61623b294f494a7242d3584af44a5ea48de2252f59cb15ceeb))
(k 5 7 0xc511260a14608fd3dce35cc442227ebec789faf362a8438dfa38e32225153ddf6bd))))))
(br 65
(br 117
(br 87
(k 7 13 0x7eb2491c64918c99ac24ae9de48c18e2e28b1950dcec935ca41117ead62e73ccc6b9424f486cadcea71929c8d727aa791814248b25fb3d8b81432b9ea72f573b14141465ae9f7e89f91b8caba7e41c3bd5c3acfc5a9e227a9cd5d9317379ce13faba2e73ce50f0b09cbd58a272fd5a90913efd8c84e58af507d849098c98b4550dcecf)
(br 83
(k 7 10 0x13d315091095e98a9d2529eb042d67a8486baf53a3d5829f222445fa12950cdd0f7ab3c779334f43bd8339ab888943232231917af19fc2c4a6121fa9d27a86b05423c49d21e78c257a13d87c3460a842866e87b15eaf32864d57a3c5093153a42cc526a85af4425114a68a9d12978c74315ea78cf582e7)
(k 6 9 0x444f52f4e713b150a0bf56ae30e7848fd22e73c2488a129d5e97210f9abd49ac2519608e118f1111943a2e63bf56acf)))
(br 125
(br 91
(k 7 11 0x26294d2ca2a7281cbc31e22738a981ccc3f54285a021119ca859e2849f8a9e4529293f94b8588562842a84a567cb4809298a94f52e16122a567c242546d2447aa2281b3c848f5446967f5293d2233307d88b3d0b1e22450f86ca440e53155087f4544ce23014fb049189cc454a3f52d445de07f98c45234f857d535294254ca606f7)
(k 6 9 0x25a89294b92661fd3388b043d982b522a224c199af439e2a549334491160b1c5e97239c444e73fa95824b5111dc5e919232e196a2287222f75a8e72d58ecf))
(br 113
(k 7 11 0x7b4ac918c1888b5508fd5e91113a60af486a222f5faa1958fd3050929aab8a19fc6616a7103203293fc445fe7ea035b3d81faa98897a122fd508ac5494a4a51112d43039589fbf5192ae9fcb616b7129294c133c6786b5bad41b450b056e7f90128aff67c647e9ef239585bbf52d2ae314a19fc6616af)
(k 7 13 0x35d2c358f6212d72dd6c73c04608a14b56af70b5358f6284bda58b52e45aa94b6cf07a9cec509d2165a4adcef708596c2d4abf0fe5a98e3d84068a2a4c190b9c62bd46093abd0cf304439c8f74a47ecf642a1958909e2a139e1648c3da9472a7a3bd124354a678f13f58a6389ebc50d60a8467884b853a60af48690f62894a74c150bd696a7))))
(br 61
(br 113
(k 7 10 0x2458a5ea84909d64e922c926e8395f203193f5aeb50d7428fd5e9921fb233cc809fa988fd6bcec6baf56a4643bd831116b0d16afd50a9c54a4627ca9245923dc4f922fd13b4a50a26f2981c056a0a535e5a851aec10c948dff0d0a995a7250523488796bbf542b7)
(br 121
(br 83
(k 7 11 0x84af4c51095e91b425728d28462bc44685090e56395debf08db9c7ea858a26a91a357221d92a91191af0946939465425141c2819ca128d272789faa1628a139d929d12310a4a9094ecd4aea6a65739294f51f0fe36b147ac357e3c4f51523fc3542c123e5e8e1738aba144e912bd13a406ce17252a348786b9c8ca1a7e9c24f5e2a1958b921d3eb5)
(k 6 9 0xc564ac45a8c52ea6a64a842d562628ef3fa943c4a16285acee022d5ee464fd3151d1fa0fb193169a810bd7d9424dcf75a8b5091acaf4c51225496ab973cd59e9f))
(k 7 11 0x3b82d4b9a28b53067b110b916a6bafcd5cecf02b8ef3723ed79199e4749132464c1ca5b5e1610b5097c4893a8ca166b10d508c94e9410d73948b15ceaf21e85862c24a91ae62a76460af9cc2c8fa169e8952357a4acd762c8de21af0b13a35d5e216f1434f560c8d4233c475397ec8c449ae0893a9433f9cc2d6a47487a3b4b0c518aa97a919315e32b26a998b58a8f19ea7dcea7)))
(k 6 11 0x43a846796e33d2202ccacad3950f2d2ae3f65672c642ddfa869cb2350abc8d9d61d72f3784895f1b16a64baebe1fb571fa3f56b3b0fdabbae469f)))))))))
(br 81
(br 125
(br 138
(br 115
(k 6 10 0x216324bf3f96ea53ac5b9222dd4a0c97bc264e75864adc9d2c4f71fd373718e5997a2441574f44a949b5ba0c4cc1fec65b937378e975325414764e10ead136b52cc3ea3ab74e67701)
(br 133
(k 7 10 0x2629d94cbf15b0913f51e6231e3a25a3266222cc79da96b65f10e5b9ee2de3a2225ed1d3f84a0c17ab78ebbc7288cd9cf7458879f842d1c9390d3de8e8b3bc9384c9bdee102bb2b50f3f9694716e3f50f4f888872dc56bdd7ab9)
(br 145
(k 7 11 0x35c6b97c939ae49cb735eba2ddca25cd71aeb781ae48e9ae72bbc72888a94be245de11f64adcbb5c88190ab96bafc17cef938c53bcb749d4a11681cdc5ebbdd627eab1114ed8a9f26e630894fa06b718a2256eef6bcf42f8bd7793717d2752888bf45bced275c86326e41b1481ade123bc888b99da7daef7)
(br 157
(br 92
(k 7 10 0x2067f1673fcdc45a7eb3c9c40e8e4d6ce970b1224d2d7116818c91033fd1c7e8793fb5eea2668fac47ea24648593ca12729fece445ee870790f27d1372a9ee3cbf6222327d222795ea7c47f0622284d3d1fba9ee50d37818791931f4b48491f9c91fa0c741f5ca48ca6ceb7)
(k 7 10 0x7e98b3f1af3524e315ae49cd731d561fcfd222c54396e3dcd713f6b98eab18a5a992870e5a79eeb7b697c7e852b24fe1ae630f7649fc2f9aec5498e54f4326223965284d9d6e244449093dccaa52127c9f53f3724e27aa58884fa649396e40d67575516bb24b3c263b01))
(br 163
(k 7 12 0x8716a5c877cc53343c44849277c8793dd72bd0b92848fa5a42942872f5f226687172bd8892d2669b9333dc44849af0394adc348b73bd7a426061df1f172bd1515c9fa7796f038e8459f4a11429d1ae22c3f9e572fd1d60f2875c9aeef089529726ba12b788aac0d74e9cb3308b93d6cbe23a5f3ac3f8531f4a117d6e62b5e6e35d111564cc76021f327474eb35dde93)
(k 7 10 0x13735c0aa77cd5aea126e2e64ebd1434de528ec0c35e66294b91fa77b5e6f1123e2f54d938a7927a6c7d030898fa06ab2f63a25b274de521af3349c9997b1d1422e493a457a50e072913d6b86b9727999c46beb7))))))
(br 132
(br 128
(k 7 10 0x12259cd44ece79a859cd44fe774d97c6411b3f858529130d978ad27e59d767651c2dd0f2f8189711a64cfcb373ca459e9a2cdce28aa8cbe071d0a6a7f398589c92243a074d979450c99f9675d059a356f4d949450f6b313b7e92f8ca165bd363b1f)
(br 92
(br 123
(k 6 8 0xc9a6a3f2f42c989374ed3f96c44224a59693f295932919229a9da7cca27d7a17a9f2523f57a6f9fa0723)
(k 7 14 0xab21cb710ee511623e88bf443cb51d44c2c44ab649cb7358b715a64ced2f39cfe1933b3cc1e46d648cb1125a48e3b0325ae708526a5525aa69b632bda384ba471916e1e5fae514d438d64d91ec98f88e8da8b0e73790f3f85ac427cab47c91bd64e6b92d47d110ba3290af943aec599164f91d819474ec96c9c2ac87a3a771fba89391f1072d94adc15a41cb50f0b14d5b8f957c56922649b50f3b3cecee3))
(br 74
(br 143
(k 6 9 0x112bf126b70735eab462854a4c7f3154a5151d53536c91562dd7abb0b77e8fd9887ec8d2fa28aa98f0b0f2b73269a27723112f118ac90e72dcab9b8eb16f679dd563a91)
(k 7 12 0x12717b2f48c1d70f2dcf9968ab888b75ed1c88a329389ac9d114665e3ae3a1ac4dd233b2f49d9375e9114667e35e074713b12ebd9ad6e46c521e8c85bcec5bcde3a4ecb2bce4ee325a9a8e79885b97b2f888399ae9f4fd3517b371925bcc646f70f69391d73a222b4f3176731e69b968ad23ac9246761227b3e57b0b))
(br 65
(k 7 13 0x4a4948b718a6917662c445d8b33ad8abda3c3c3ce8e719ee38e3a18a7abcc40e8e3f9c6b71eee794cdc5e8892f5112dd762f4d71c22ce525eadca38529dcf52f511ada1c4386bbd4bdadbcd8a16f117bcbc1ac6bd6c888972dd7a1bcb781d1d8a2dd761ccd77bc8c1dc2967e876296e2ac7c98a872de227386d3e4b39ec43cfd7b0b)
(br 155
(br 98
(k 6 9 0x4b46ba4c8e8a52ce52b70c93b96e4753f3b12e26d4a27d661ddd72f09f448fa27d6656d1f3dcee1edaf2311d0571fd6691cd6764a5ea24c7f38c1bd663b9af5b0a53f8f637d1e5af3)
(k 7 13 0x3ad110e7aec8c9da224997b1d08d1e6819ce6f599922457a1bca90de26cf7470c92a8897096e571fd62244489aeb71224ed4ac949ca44e87b1caa52756627592136c958848bf473c9d7a122771f45283cc9d22891629b5bc7c4b5e626c9dab59225b2914b1d5bb8c4789da955a122478fa9f2b57af7))
(k 7 12 0x247455352d119a6a8a2b49f96d9c918eb8ccd479a5285862a5c5d98aeb2ce5e12f3591db42952342e9a13556b9c6495a931ee7198a9f9d83bb24d725a73ab6520eea52ce7335de62ecc5036d9e5a39d3b9aab50e651926b8c55991f4b53f19291cd5627b1235d84bc8de626a790f27d1668d4f846d143ccd55abd))))))
(br 136
(br 150
(br 107
(k 6 9 0xab1ee6e1c2932629faae67471764486d5896d948bb3148970cbc948b71edc323131112b97187b2fcb97b854a14791366d173190b9428f73558854a543dcdc42a7e9ad6d8b3b)
(k 7 11 0x1330f347162b9216ef4dc2c4c7558b9858b93856e42ca398eab2dc62ab6315de2c572872cc3c5c8c53dd0b3d8b97382a652b928e62b856e1734739c71adcc7559333dc5cb8cc50b99f8ef70c2d0e8302a66a62ced4a38dd617af710a44b15c20d64d224548f2e32c5729f1d613f4397cb7708793dc9fa1d72bb))
(br 126
(k 7 11 0x35e7f3326e22485a2c9d989d71d09fae443bae8e13f5ccc6162e45c9645cc045c9d6c99dc7c4fdc22769fb5d26276b91013de76e135c71bad3e17ab935ce111259a2c7a9c298bdd6e504809ee97192809af3f2b6779065ccc458976eb43cbc4b96e27dee2ec459393ca7eb128af75c9d6274f72edc323)
(br 156
(k 7 11 0x86a24738ee439b45da3418a553d8db3f09b4a86ba5e8986a3a42d1a8b0f5aea1a3acf53867a17658c8c8fbae3a7908d7aa7a4a61af711fae87593c3e9127b9ea1a2c4898e90d4f67e1d61edc33d4351d3cad44d464db5014c54a3bd238e8bb315ea1373dad4405ce4facc2faedc29d)
(br 162
(k 6 11 0x73c04bb126809773f101324e13d97af70b77197662893314bb9f88eb1516a924618eab21cbb06116a49439233da0c3dc065210e73b8473bae3227d0f12f43aed017c8b698aa514720d0e73bad929d)
(k 7 9 0x41cf46d47448cbead97256c9ec8cf3331265888717d773f1762e666f72665e885a5280cfcf7869354f480a7b330e19e899c8e3a792522530faa8c99ea743bce19e880cce6b3f2622033f4c66a404bd9ebdebab5)))))
(br 140
(br 92
(k 6 10 0x7e9ca973e4a6a3a5e94727cd79692f276f37e897cc44fd2f969558f95c35e7e3cd3b4b935cae313f4388742c9f9f259d1e5abb0bb35c85a8e799689725a81a76b710e5ecbc9390e4bbcc9fc8dfab1)
(br 112
(k 7 11 0x1031474d602e759850a06b32ec21d02bd10159b9e8a9d0b12ec3dc067e5343dcf45daf48192624cf7393c88126693a4c4985f438d73da8491c0ca2af53ab51d61dcf62b32f4fc5dd3c5a93a5887921577471e64bc59d1cb75dd6cbe2cc2156ec525e3e4b3a3a750628e4bd7a9d77cb425c3d97f3f498a11ceb34e82fcb576e5)
(k 7 11 0x16e4ed1f3d9015992f13a5da0c2dd7695162ef98a6c18a939793b1922f90677cbd0e18b2f4b8176fd4b65e6517695246ef939ceeb063ccd03a39239f85aa74e310abb2c65e31497b8c5a9c6629763e56f2d16f034189d2c5de29a7c94d3f67f3b2765bc0e02d7)))
(br 134
(br 150
(k 7 12 0x1764a4f362bd4eb0995d87962b849184b94b2f48cee4bcf348cb744b5c4a6663845dbacd7a38e118ad7978bb9190b49c48d7679bd4eb18a16ea926576e10932657648d6a2256e1265bcbcf30f72362b5eb65f1ae7b89796e79ca58b3728e79862b84d79789a98aa52dc5496ef50a7add0a54b84eb948709aebb0b7708f34bcb76bb16468311235c8593f3e65e875d85290b9fca5eeb9)
(k 7 13 0x6292f7bbd42ddea75a3b032162e5ee49e02e7048ce4b997a161d7395463a3145dd4646127371ae5d9925f2e47390339e723ccf540ce7a8954438d7498937a9ce50d2381a2c5b972f794aa439e521cf292062e50173ce43ad7a73d44aa17b271d680c74f21cf297bad44c5392e50197a161eac591bf4266d71c3031512dd7270b9e520b771c0e3ae5))
(br 142
(br 128
(k 5 10 0xc97ed34192892ccf22cc78a953b1f39c3854731ce7325514e96a16f3b14d5bcbdfb03)
(k 7 12 0x47cf51ca395727aacc2c48fa25fa7a8e345a5a0c99d9dc70af4f54e85cac52d47dcb3123e2f5c22ecc57abac5ca3e384b9968a3ced2d0b972c7cf64b5390a3bbe5a8fbc54a47ce73c4e1918fd14f45adce712ac725aef98c2c97a464b56e16ee329e3ad238fce5fa13351e725cac49cb145496a968d739d3b297091f287290d7384ef499475583ccf51f5bd345bacc4f5628fc8dcb03))
(br 135
(br 150
(k 6 9 0x10b35c98b842c4c550535798a0ac4c597bd41deb5709723cc5cc2d121ae5bccd4310e709726bcbc708875cd1d764bc4f90f4735c9da5e47e6af517a5db845a9665fa953af9)
(k 7 11 0x4d4598e342ca39c685a2c9d98bf459a6b0113d5da024f498a7aa12f4f54ebe410badce42766a85cc5fa809510bb48ce4790ef9e9519aa75f31f28a4e5034591f40d3a1769128ab513b47e6a295399ea75f218a14b353fcec0779da94eb35e6a9d7889d47c70a3e9dc05cb29))
(k 7 10 0x325d7233e45454594bd43c47293a7bce66a135529f291939334fc9fa9b3907d2b4aa39def4525e28a9dcd5ce5356ee529a4fde625cb39abf5730115b2b65217c96a964e252f724e7bcd4ef9882fce49393f8fae496b8412a918f821e3f3f5ccc5fa1c29dca49cc7c2e66a534bd9884ea567b270f34ec56c9d4a20cef708ad2ed732d7c89fb9c9fcec9a87727eb99cc7c9f8912966a1f2919ec9e030b))))))))
(br 133
(br 119
(br 112
(k 7 11 0x484759f3255ad2c1ef155ea06474e588c8c4767250d399284eaf454a2a5a93b1198c3c111988f691a767212658d353d908a3c3e2a455cb19089ac83fad45abccad7c861454c59c88a8a541ad479afcc59e8c74cd470872f5061848156a7632087a3c3c5fbcc99a9622ab52f68e8398837bdc39b1c5690618a838aa1e872d)
(br 117
(k 6 9 0x14752d55439391e57a830830f2bd43c3c4b49694e4ec3d7a21c49ab4449354c53b0f5abe44c5f252e324e55e4a51723e4188343e86876291d4c487ca457ce48ecb57af1)
(k 7 9 0x40e1f011cb191571522b110bf106b52e42d5069b96863aac96ae45a887968b54da0e2218a4dcb4bd43c9178cc44464239488c561e4851191890d0c18eaba3cc65a4b455a46e58c89cc7c5b841add4b2d22e5babc48d1557af5e31d)))
(br 113
(br 135
(k 5 8 0x28f2d84bcc5ca1221c7729c458eeb998bf42957284c042634725b4347e12eb)
(k 7 12 0x9dcc612f31215c94a474a584c044c67284be47c87745e12eb0f92e56a3cc5b972f964892972b505cbe4eb8b9e6c93794722ea3cf42f68f0d0b721c5caf68e1f3172de7f31418324ad20df2a5106af092a24a12559211e7922e7f21d5a4c486d1d06eb28e1ae7aa18fd3e63e20c8998ae5572d10110eb955883106b93ce624b4aca033f8e8cf27e67c042ae8ef38482067e83055cb437957098bb25d719))
(br 143
(br 83
(k 7 11 0x3e51901b532c97e9d74b1f21b47b131369092bcf7557eafc798cf16b317e9097c90975c3c425f227eb911aeb23a64abc46c25fb231ca23b3f809d633c5ea3aeb84b9c4d5d6102649de622047b8e9ca3ac2664667c755e24667c7612f1)
(br 128
(k 7 11 0x56d4d17e73cfc7385f95e5299478a462e3f4af0f156a94ef3b0f10cf739e291638e7224a53e4ef2713f5a81de7e67d2dfa0d6cf78c745f9ce0e74d97f3f3d81b64a8eb9cf14481b64a45e3ae73c54a3c45695d58b9d9f09)
(br 92
(k 7 11 0x10f4fd230c92ac2246b26c8f96b9e12eb2324e5ce43c9fb9dcaf30d62ad4b48d6a14b2ad133f0eeeb48d9224621e6277878879175ba257efd15a86891877aaafcb50989dea30f0859eb25fa23c77224ad1128bb244daee5a5552d1ac488775dafc96b2612f9)
(br 74
(k 7 10 0x8eb9416e91918915fa1efd1272bc9d9c8ac94aeb13b319690f136bb21e917ebe44854a25aa527a9193896c5c649765e9ddd63f43ba2e529372d2322f5f264a766229445d1e3acef430e5528bd7594c6795e759ac8b9ce6396e9b8ebc4122bf18e5bc8c638bd3bc3dfa2ac5dafd0f325f22ac8bb25d609cc5dd691c745d8bd56cb5e24b45ebadcf09)
(k 7 9 0x2f5ceeb31c788326132d73a6c7e9e6bf10f7e9352627295b2d788eb799dc31de29193131e1e5f212395e648ce71599ccb5111ce818e713b4eb24ef09759270afa5a473910345c5a9927775889276632d17a5597e64c25f325)))))
(br 95
(br 128
(k 6 10 0x1cf3f3e4112e79f9f2b922273b842a93b4e91d53612a51094867681840d55192ba206aa86b9e7e0f63bb9d4b4f122708c751d3f49e1249c9ec5d5e8890914af19d84ee4b0949dcf5b)
(br 146
(k 7 11 0x3251d12d70862a8e9db1c39cbda38358ee3d9b677670ee4c5ce81d3e12f314396a220bb5ccb5c217679cb612f724e3849b32470bcc45cf770a0e5a23296b85278a896cc55529648907672063265a5ed0e12f9)
(k 7 10 0x4d9c32d04dcb47bb9e6245ce770a0c4d95e089aaa46fd70a9c88a063f6aa738f93dc98b247caee5a262fd25af725af9a1848e227b2dcf33dce7a7ae491a2a25a53c6d84cc5e64ec639ce8ba6caf788af2e4969478ab85f319)))
(br 83
(k 7 10 0x67bccfd3c50f1e3231ee1c323868af4460219ef30bd8495ef18ca0c324cf849ee3de1a33c4257af18c91d2328ed550d33e02e702d5c2f9918f38785e8ca46993097394b0e12bdfb2339e1a2e4e110673c242f612f121ef913b87a7eeb8cd6c1fb4b648f91fb0d91901879e223a2f612f111570be422c4d50e7787a7eeb8c82426d98c34474da67bc4474da4fd9f01046af51984badcf43)
(br 77
(k 7 11 0x1f3250ef011724c5061c284bdc5d8f741be64b2d11737b249091dab93b8bbc48a99e1071523acf7884cd5c5d95741a1dd61772d176f127441c55f31905cac5d6678832e61a40c489ca84bde4a24a8ea244ee422d30992a3aa512158b3e02e716e788f33c5038c85bbf41de02f1a58832e467c641ddee21d1581c944251d4854a9f92167c05cf4f)
(k 7 11 0x21d173dce70de438a3cb556648f773ae445de24b5f239dd63c4f91ceeb4a8eb25af95cc64848cf72884d5c84b9dd642523212e77b875a7415a87758bb2b5c2a3cb470a46f715664c25f325081b862e648cf3e63219f1d788f98792526a2750992a3aa51c28eb3dcf01)))))))
(br 129
(br 117
(br 113
(k 6 10 0x11f4dc8fa7e232a9be66e4351d4468eab21ecf24a8c88cbe66f3b0c99b99e3250f2f1924d84dd3db6cb51a4b525889378486bc251117584b263317)
(br 143
(k 7 11 0xf933c569425a9932f0ad284aba892d6292d4ddfa102ad35e3213752cc69b14b319ad93170b9172f53e6a24dcf5629378c83dcddfaf3162425522acb11ddfa778a13249762884aa51907cd1d72fd3bcd723)
(k 7 12 0x24ae71192c5ce67d0c4553a588f343c919e6833258a21220de6c5a38b1092a530d798f58bb14568e7109a3aad0664c54fe49cdc5996a4984f573195891748c938a92345c869378cbcd8ad71214651d9e81c33d90c8d8a2c4c524e5251d2f48e2aef)))
(br 157
(br 113
(k 7 11 0x485114551d22a35df32d1ca10e5bd7d922dd572512e2dd562d51523a4e91d84d5593010fd9092d45e1219225ac9394d74bda6222123265a7ec45177c8c51ecab094a15ca84ade2b3719e7ca7e4262e172e522a7cb245cb5ebe454932121cab76b9ee6e4045911e474fb09558b942484b242dc874da12e50b943b5d2f19)
(br 128
(k 7 13 0x384fd464c526e5aa1e3e4cf8c8cf73d0c4b9157388ca5c484a536b9e861cef7115739fc3d87b45592c59ba6c4751e1ea72a128ed556e24e32629365448ab1473c64d6bf0fd2c4b7879151155cbf5923949723a8ccfc4e9ef155a88ca42f318a45632932dd7ed70bf465e618abf5b8b543d9e1ec8c96e455c2a195c5791570a866b11a0d74370b3dceb3)
(k 7 12 0x474628cf59d3c87d0cd7121628d748e527bcdc6b8bf0f649b5d3a678c533d2a22b431ce79accd75c92d0af151ae22c599367ba3ac46b94779b143e5156ba4e6f19109798f9a18f33dc8a9ef434dc3262ae74d85a95d4e86b849cb2909b72c54f71e6c55f87988d2ddcb290b772c545096a4251973b3d663947293b3313a2d52372ca4c51262fdcb151115a97e91bddaf25)))
(br 85
(br 113
(k 6 9 0x9bc44f922e888597ca9eb923e9ba227c8878bc241df4f4ba2e2244f5552ab779f9554668e5f0fa41abd6f1d)
(br 119
(k 6 10 0x4752324291a3b4711972a3a27f1d465c248deb29222274e54fe522de3b0113f25291abe8a03fa0e6ea1ca523709438ec54579237a844ade3b1f)
(k 7 9 0x7f0e5424ff0107d3f9150bf19709ea39d5e9d1155c8e79294739d17808e11ea80a2b4f2be6e8f29e0fd9f9f2b94395e192fd2bc48dfa7cae50919e3f646f535c7c8c9ea4fc32613372327aa76523d4fd212f98f8a799272ae40ff3772c251d8a93747c212895bd743f87e96f3f8fdcc999ae02bf)))
(br 77
(br 115
(k 5 9 0x2c48490986bdc1fe6e4264b1504365f4f4dd437b9372128ed0cfe53c59d0cd701)
(br 121
(k 6 9 0x1924bc04f70de909ef370a53269a7cc7c9b97e232b14bccc2827f3de5e3bc435256bb24435026490d4854abf46666232b33e63f7b)
(br 139
(k 7 9 0xdee347c809558fafc9291d5563ec90a2a75f3190c5224be38509379453d47a9f28ac7cc737162628f99285fc74d77a81bd7e64d45250fe359454ebe60216f1d12e52912e50978e9ae80bd484be63f4b)
(k 7 9 0x10115a80ae43855a38602b5212c92228e89726f7b9490944448c74e11eb296291d394a11c24a5ae8ead4474f2c95883de530d0d7968e14266f1512d70a126bc443d5097c8f5426531f23e5f9923bd015ac7512b7))))
(br 165
(k 7 13 0x424f50b93d525406ce9bacc8c9ea3d58a80afcef062a5cc79187726680b1de6405ce0e53590680a5ce767d3c404b98f88cac5013d490a32e177a1c678b33d87c99f1739cd648ddeaf1014494a7c85b12e7c892accf98b892a34ef314b1919ade610eb114a91b156e12c5b1f26b499293e46b05cc7c41cdcef94adc4643fca43f6428cd1e6ef30b1314d68fc8cf6d7)
(k 6 9 0x8686bc36524b4c939e3a39cef126d71296bb8e333f11d71ccc8485bbd5097c84bade3b1f2861925fca4649cf1d0935b9ce20d9f199f838602e7202bf23ae33be5e8b))))))
(br 117
(br 135
(br 119
(k 5 8 0x14e4ebe48aa5a47deab914e589c623af14a494a62246f120e7af94eaf43d62ec5)
(br 132
(k 7 12 0x5882b6bd79a0d8a21aa886962af59f371623cc43519adc5d761bc3b93737bcd8ab313728f5b7987ab1446af59e00968da3c36535b50dcea722e2b71762a52d705eb9cee274a72a51959c7c9ba3e4dd1f9491f8889a93762a332d4462ee3)
(br 122
(k 7 11 0x1fca9adaccd71ce235e6a70f345d665383d90e7922e8d11a54aadae1e68bacc9dd0c55a2ed7a8aec8b8b153b3c2ec3e53abd3b863152468c73b23a93a6af359c7c4b5323c9e212345aa66225a48cf299246a9908cf0f2f348e72c5)
(k 7 12 0x4641dd8a56d4e56ca3aec96b15662b67728e316b6b38fc344e822eb335e5abb14ecf1721665ccb50a508a75ec561a2d4b329c2ccd79688aa7445d666bcb50a2872d0aa9d3baeccf8c84b49d799dc37ace3ef90fe5393a5d89aced8a246c5166e7928b329ccf1666baec4ee6ac58c9251ce799dcb3079aecc53b9667902f66ae748c3f98af33b8319dce759a763ef1))))
(br 139
(br 132
(k 7 12 0x39c834351925a86a32d718a4ec62cb59286896d6c559933b8cb8c8c9e2739922b4bb13a62b252a54464bf453563195cc7c5e83fb5d622f5471ea5e883324912f4df5b6287f8a8890775ea7464ac454491528c937b163e1cead26c5ea0d9e4b5c737)
(br 126
(k 7 10 0x4343ccbbadc642d52d86a32d70f33256248c8c9bd47106adb258a2448f10d5ea0d9f3717a2be7a27d623c53962bbc1ad7a2ad2316a48d2dde2a2f32d44ba96798dec90feab5c862d5551064d16c611ec9a8c5413a7779af4314899ca42224c5a8a466e156d71e296a32f324423cde329378a92148b26b71f)
(br 124
(k 7 12 0x7896b511725a99227d0a508a108596ae4c923e77af4ff1512d79a6e20dde6b857a6c9b8a15ebbe2a1e25a8af648f35ed463e9d106092a332d37ad4f1ad8f1222ab6b9198faec5e89b4663ecf06f5e88aa72bd9b8a111abd4dd6a0de9b2349ec9d9219345192b58c86f47c4f537afa34324bb37a6c2395656cdf2716a5c837906815d8b91569d13ab564c645e89f5abbe5ae3)
(k 5 9 0x77ca4cf47c9f2ecd71af210cf314bb9684756b5123e96aec2847996b15e70d))))
(br 143
(br 132
(k 7 11 0x6bcbc2ce9797c641dc9721e760ee6bb143baf65e2ed9ef109724a879d8928c5499de5ec913f7193f6baac6b94e35cc63246f3b8d729e7f2314a5e8b94897b4e446a333b4745ec8d5a21cb909b5cac592e7)
(br 134
(k 6 10 0x7ead4ab0a78ca6ecf11a54a2a968bb7ec8c48b9c39d37464aa2b6e718b373c82cea3377e95b4de422ac4499e1bd8b3748c2ccb954b9e7e0fd3baf49fad43f512b323250b165af3)
(k 7 11 0xef2333b0b93bd2f2f1e28ca6ecf1ae15f3b479deab1df2323a2d65e6491d324a8be5e223a64a5ca7272ef9185c97664ced1d10e4ddae35cc94bcbc29ea22a2972b74d0b34bcee422aca8a5ecef315929e7f238cbf41aeef919ce32539455f22e449cd755c642e5934b12e53c8dfb11)))
(br 145
(k 7 12 0x1151770918a5dc34869cea713a5883cd4786a0d8a18b090bd8490917b2186a0d9e106c533cf34547e8739a44fd067b9e82f506fd9092179c342f5064687b236430953cdc3d62229c7aaecc58688cac446956bb137496523d5e6c584b5c2c62225ca713a53be62aef)
(k 7 11 0x19f3735c8c8b131456d8a832ce6e2c492a32c56bc249d992156499933b9e849aeccf17277cbcf3b2937325190c93be7a35cc99b8f126e35d5637cb64a214931c6c98cbe62a4b45a99235d57251c64ec6435d560b155b8e32fd3d6222d49f14e9bb3c6797624cbb6b8f9495c6ab39e1b27)))))
(br 121
(br 132
(br 155
(k 7 11 0x19eb308959c9cd728e948bd4a47b98a6bc8eb67b0a7a58a70e780acce3938f1325ae8b0e717e6b906f59488bbd6024b5c6ab0379deb61ea7f38e2e9b0f733cc5488cf3dd7a25c8d3254e385013dc3db157e294bf2c4cf32431b1536719290f651d8a67c6490a4f0138d673b)
(br 113
(k 5 8 0x9db249dc6498a3218a26cc586a335b96c5c56e5b0f)
(br 107
(k 6 9 0x1e24352596d6c386523c4c9167198088962d2c314b3789924a50155c9ca3931ad862afdeb172328690d4965a274b1315eb23)
(br 95
(k 7 10 0x246c54a47b98a18b47878c5918c52ec9b97c349d93148c918bd8bd6d8b190b31361b51b291369db165e14e8d25a7aaecada62f70915eb16472525259c739375b9a83d4e725a9f4b2ec73a6c0db19a68a58ecee5f01)
(k 7 10 0xe71067899233dce9394b4ee1e39cbb4ecf519e3dcd44a6970d918f112586b9c4bc6494890c66770f2628ca1a6298f23ada9c39d2780893c3e4a45d2f17b274ee3220cf11e229d1b230929a4b95dc3c928a927448d4e8d24ab19484dc959ee7a7826e4ae70e725a7625d371912d39c9639d371709723c6f259199dc3c2369e629518ca4a49453af43864ae714e4bbd4969dc8eb6b3)))))
(br 134
(br 107
(k 6 9 0x48c18ac92fe5e9318af50b51fac9ad8b50899fb242835180a4abf4d89c889a8c5c7e9533f55c7cad9fa47d2627eb52fdee3248ba7e4bd17adad5c60a51b552c92d612c7ba5afd8b2d)
(br 122
(k 6 9 0x2468792318b0fadacc1072d62afc458bb56c8b8788b91a9c22d4e3f59e17d8a31537371564d8b595351538a9156fd1e5721772d1663f9375110f5d94f26d66a9272fd09b9ba4687b16b71f)
(k 7 12 0x2fd0f465231eebd246809eee7054b9cf62d47eb247eafd7639d360d235aa5571f0bf324fe2cd524b58a2a4bd2a272b9cbb3dd7218a7ba663962e0f6c59ba8427a7bd6e2f2d22ee74dcc42457a4a50133dce232b518a5394a156895caa4e58f8b523e67b9d371d0f65da6624645a9e422f5fa21e99a9c5fa46bb72826d7e2fc8ba46b33cb14598995faee5ae1)))
(br 135
(br 122
(k 7 11 0x2c4c519e52d8a830f627aa120d165da9c3e53a5d98abf18a99bbc29e7a678a733e7652d3b139468f2a8d3d76b30fd5448ba7662274a992833cf254d46421315d98abf1766798ab33be5b5b276b381d9f33b1f291aec4e58a7ed6cee2835b778a0d6c4d52173ced671f)
(k 7 10 0x28662fd0bb8fbe47187913af13963f1d11f9083b9671f7884ec7df2a523e47cef13d3d9c719728b138d3b246ad8f28c832a325515b3db96621769dd45f31f7eae4ad8b52f4b1314bf0f94e87b72a9e3217a96ccc50a5b29315dee1))
(br 128
(br 143
(k 7 11 0x1ce7888bd54bf99dec778fd9faac8c9e299aec3f5928c9e23d57e1925a97ed724273bd4a8a7f1d4d88b9df4d272f9141779fb3f55daca8a32778a8c65fa2fca8cdc566a34109d9abc478a6e3c537a8bf5ae282909377eafc2ce72e77ad6c2fc5abe4c64e4f1484fd17e172fd64d34f93b85a97f41136e79f8e70ba4e4f140d045f919739ed673b)
(k 6 8 0x3f4b539c7ebc4789cf272421f2d749939485ce4e4fd3e47e8d7a6c86760b73b39ccf3e64f19136939c21c2bf26eada6c49cd64dacdce224f913b4509726ab33cc842e4995fbf5eb17))
(k 7 11 0xef1254ea845c8bb70af44e4f198c7c17f454ebd4778ef6b8f770a960bf7aa74e3558bf38c5f96a891665a97e9d4d8f5385772d18a3149aa473d7a855b5d1d3d63e0979d84b9eca78f825d4f1f8ea6c589c625d4e544429563cac4e35e8206769710ebb12e3cac448d922157e2044c902e54ba9e3eb913b5398a4ed2771853a6c29d673b1deab8fb5e32fd)))))
(br 113
(br 123
(k 7 11 0x434529731716b3704fb5e5e25c9f9d9274a52f868d713e9788a120568b772cc509ada6c5caec7c825e227cdb44bae66292cee2f2d045cbc4fcee2a25ed78691f23f3b8489f2dc5bca445a1c3d93d4c50e18a873b9374fcee2212d84972bb21209735add7280cee2ec9)
(br 119
(k 5 8 0x465111571d24e4b49ca5b3149e2ef9156173118bc045ca3a8b806d3e8b35b88ae5570f)
(br 124
(k 7 10 0x35c324d75b99e9b0d74256ebb1928c867c55099bcec6782e62b414dc6bc66762dcbb10ec91fad7a9aac8c9275a8a13245ead42ae4e9da2864c9c2dd562ad92d709d6496a9b9c85caf4a109b9d9af3727626d3b6b90d4f64ec98a893aac1929d2d6629b24e22493a056a136c92ed0ab91725d835a6cbb5b88d2dd56d7968569572d12a5c8adcb506bab261317)
(k 7 10 0xab2e423aab5cc6433d3635c972848ead67624488b5d57370b921e221725da1e5e47509678bd47c454a3cc5722e5af1155c3c849098c91511ae5424b52428481a4ff378ab24678854748ec252f199d893a7515396221772f45c454fd5c8ab6bc461f01))))
(br 145
(br 93
(k 7 11 0x4ea4a2de3ed708bd6e3f0917225a5eb8420c915ec24b986853c241de2eb98fbf41fab90bd2fe2ee1ad90925ab90e62f62ee1a18b98f92d25b0d47c4689525a9e9a5564b56f176bbe42fc27eb6b39396e538b705fa9aadae1dc1e67a4f51f432522127c9beb6bf0ee1e26b5bc7c5588d1214b6529ea0d6ed78bbd445511708bf84884d0c84afdea1eb091394f5c3116b8fd222f52b656de30935e3ef7)
(br 85
(k 7 9 0x23f0f0285aeb78f8bf47c8b95ed74ebe49b97e43c22572c91098ba463efd16e084b5e2ebf4e90f35d62106b767bd450a223d51d1157ca22d78f85ec3d1117a5095e6bc546385f3e5af1f4e83c97a8f9ea57bf562ef)
(k 7 10 0x2771f2bc53b5c33ca9316b64967629c92b3c9294f1fa5c2435e3e24a6b43cd747d3a2dd4ef913b4fa1e56c539ccaf0b787ae63efd1216784eb84cf888a727d1f33e1218a4259f5b0c5ada7c8fb5e2e1bc8d3f4b7034a2c4e88d2a9ee7aa72962de771f2761bcb729c5fadb3e1ef5)))
(k 7 12 0xb7adcb5ae5fa3235c952e63efd23e23ef18a93b4443f57f1f44c048f8896b9e25fbd42e4f5478b93d63e20cf12adaef917e445ae8f91f35d3a384d733d319688fb5de22e4a71731f0f24e85ca1c98aacb796b5df2445171ae9d841a262f310f235c55c7d3a35e5af933deb0f))))))))
(br 95
(br 121
(br 132
(br 78
(br 123
(k 4 6 0x1372b10b52852c2d265d89339d3725)
(br 128
(k 6 9 0x4651d28a39ca7a4e3b2f4a4858738bcd4438e6476072b14a599ea2cdcf250b3ab8735382ca95233b)
(k 7 12 0x930d78c8feb31ccaf8e736a6c4b53b8c838966939291b45c7e91b237aaec4ad4a256a559821d773b10e852368ba46f5166bd06d1ae4a8da4eb621c5990e4b54af524a8da4cbda3b144dc2cd233e51b6d1f32d7a89309e4b44bbd4e7b68e7489c5f64ed03958234ef3b2469bc0c48d1af524659b9e4b2909da5a73ca51d7d853b063213624d1ea514796be439d3647a264a2f6570b)))
(br 83
(k 7 11 0x4d8a6a3ac19d8f55d98c306b63d92931636859235d9193048e92546a444b9ec2451abb9d9dc466764d9762ee1e304536328509339e4a9185d9c51e1611a62a4c46c66760916291b1b0c546cedeac709b1ec5c9cd3b428409cc39a157b2b)
(br 88
(k 7 12 0x969ed1e4b50ea52761cd56952029b8951f66292a763990118a8ecdc3dc94f24c53b10b3d90b32c94da932769194a2367d9247b90f3b49a147a821d123dced2a4b4b34d88ec947b2cd26bb1c212dae4bd1b2373708e9c68670a333b499014c470cdc9dc649697a7ecacf6474fd12b9d919819b53697)
(br 82
(k 7 11 0x10d1f75b207371232510a47525092b84da8eced2621b374bc8dc948da42a6a3b3b3fc04428c7404fb3f90114348c95270b2562167f4188b9fd364352549bdc4ecfe11b3fcecf624a6d49843a0c7a92d24a769b24d823d4859ea8323609e29a364a4961a8ea4d22c5)
(k 6 9 0x46a5cc13dc8690a73a247aaec46a022ed0111ac54dacc609374892512260a4c4b65639cc751e4a89858c1182918084acb49198e8bbd576ab)))))
(br 122
(br 126
(k 6 10 0x48c43d632d22e25cc59188fa1e9d081a5e428ea1eb1ac9e44745997717a091d80880acc499633f909351765ed3a4b4366225cc529c9885f55a748baee46992a2589170f626d2f1f80976b9)
(br 96
(k 6 10 0x18b03055cd49ebbd4e0fe43d0c4e933355d89688398a658b0f048536a72ba96a62c54c84daed730d08dcd44e92b2d5d887cd445cff2d8fbe49aa3e3be36908a7a644dae63b01)
(br 144
(k 6 9 0x13d0ad9ed2e42ac45c8874caec2cca548d63030a5122ab26e6e5d94f0d14a3d8f226cb32463a3bcda25ca52cd1b01)
(k 7 10 0x5597b1b17b4109fc7d1b8088daeca7237017ca3420c6318a4b87a0246c59a4703948406d246c6d0f7c846e0287acc294b381ca44c63687be6a29d0995d91740d627c870ac487d645d887acd8a58a6446c9b81899294a186ca50a12e59c3c1df3187a6448e07290afaa2779ae2e2acbb87be53b2d))))
(br 112
(br 126
(k 7 11 0x1ef1712d9584c9432d98c2c509722e5764ac2f646553954f0d22e8ec042866215737246a74847d879aac05314c92d25a990ea879e6b21129b136b526229e46bb136975c93717287cd487cc49bcb5f31f)
(k 7 12 0x11f46c0418ab328462a6f69868978c813576992167ba85f22c462a6e106890b241ca54b0d42cb45d89311f4fd267b15626c93589b4a58589909b5dae4a712653a961b2109fa4e5212e5d92d46d26fb42e3224c9ac3cf709b10e63a4e167b9772d7c847e368c8e70f29392a348d9cf3d0939fc7602b517629c157238eac61e11999a9c8f899a1e8fa9e52a5099a154e23e9b5dae61ae5))
(br 107
(br 126
(k 6 8 0x10d2031d09bc0e0262c6480c5c449f24b6630b12e0f7371f2955083dcdc4fd330159844cdc5991298935565317ca75562ad731f)
(k 7 12 0x94a947b8b9122a585c84498933144d896b15060da8d4b5272952972c107b7b8949fc8952892c2c2367b9ba4af74dad48c90b13b1921af76090b23e1fc3fa9616c122e8c8989fcc785a765af923e47e3626c44ace0609b9f9671f16613dac94b694dc0d6a2768f91f49ccc2ce771b10b948a509baaa4e3a2ccaca6c938cc0d822334d2170d1663d94d36cec9d9271d90c047d81271d5287b59cec8ec7e02f1))
(br 92
(br 126
(k 6 11 0x86c044b8bb91c642c633311622d48553821d3246491d454546a9d7621c672455612e44d452112f190858ccc4466a2f94dc7c25d622a27b0f68553af4474978096303)
(br 114
(k 5 8 0xa79da3f0f40c11b73a3ea73dc8b8c18faed370d)
(br 128
(k 7 10 0x1f68f9b4ef23e8d156435361ce9111a9da14f64ed4a0d68d4748fced2f21044a1c7b9f9037c94e1b50d1ec8d2052e27a1cd5186a3a891cea752ad426d19a6890ced351ce8fd151a4648ba361ad1b559e9294d61a46453c2c81a6e3ac1)
(k 7 9 0x14e5da6c24616215373112e1193dc7ce7538971773f29536b51367b88ba6d7614e558731ad37511371d8f8f781b04818f726a4d50da891b4dc7c08d92a6def035a8bb10f0b4648d85dcf61f1f40d82f9))))
(br 142
(k 7 11 0x80a4c4987e9de934bad43c4d27390d394c149a9c7889348d321fa39e02792624067ef1ac83be063bd27413c652ab0a78082ecccfb27f0b968809f6f11f6fd232e58f85ab94c14991710140a5e0613b3f202b308921686a02939fad5ce9b16a1263fc05e216b013942d616f144848a4260c043ee160eee747c60cee02f14c92118240d6b0d25a4dd2d3ee8677b947d93b85bc652a5)
(br 82
(k 7 11 0x13d2423dc874852d85bc427b1f8789d2d49ea4a1fe5a7b0ef94a5a4b64a9385be43c63e5b43dca74e96a78c953d8d89347cb390c049e847d3a62c3ca68c996c2de2216f112d49a75f208573c2c4a542c11ee3254ee5041a161662cb61b31)
(k 6 10 0x1764ec644ace73dc96c5ca785bc4488f72853af90a78fa5a2569d3952d09d3954f1f8cbf473a5a24472a1542418c53de6e1ce919286d24446ed272a1490b9d4f0d))))))))
(br 129
(br 73
(br 142
(k 7 11 0x1071e52d3043169e83c8453e028c897c063e83bf494a3e4b9ae83848c351f5b93b8cb942d67699a5e122c11af151519dc1ce2305074a897a5c48adc60b5e02fb27e4a53342e4a1373f809337d9151d4994090722b2f08cb055f3335894c94fb25262c1e36e71295b891448c752894a031b0d73b3ed2e3ee2a50c1129180cee0eef)
(br 107
(k 6 11 0x162e53ec4d9f7112529ba3ef92427a9ca8a9191368cc55f22323c9f27bcb4428f3151337d9eec108d92a32e588cec4249ea5b1f7c89d8f9a5c95ef0b)
(br 122
(k 5 8 0x10986ca451509107a29079093784d56529123690a127c88fa452105292e9146c265301)
(k 7 11 0x1253ec7d9157cb2483a22e518a4d966455f70120e41e227c87ec065e4544a58b0122b197387b9f2c90b58c9364dd07779ef010ef88a5225d078cb9676af2528588aa533711f1adf3250b73ec83b9e5285d552242c41e52e73ec8f90b92be59213f738fb9dca47dcbd0b8088f8b78acbc59a02869f68f85b9cf25a1ca5cb09))))
(br 85
(br 133
(k 5 6 0x3051539c608c18091731df33b1017e8b729460a7f1173c749589fc05cf09)
(br 128
(k 7 10 0x779b47790648a74fd22a889ce1b4fd16e91a2ae414a8daf96e8bc2492835a449d9489bc6c999ae2ef508fa46829e8e747e56274913bcfd9f81826bafa6d1739c60ade671d1224251a4391e26c738e6fb99873a751b20eef3f8c12742eb9d170871fd3a48c1cd73b)
(br 88
(k 6 8 0xfd2e5091237ac3c275ea7784a9cc8918f237ec7431e12779231174dc75fac9045b2529579721fe12e5)
(k 7 13 0x2dcf93f40ae5b8fd64a45725b47e96eb9122ef8e91d244e584864a9e9dae472993091f65c9df1d3fc543ed25998f9454fe4cc514a2ab23ecce32e528af91927ca221073741d1f91bf55e3bd330e74d9de4ce32e5266fd8e899c74f90ef91a5a2ccf923b07a8ca5ea24a9b4647f286959553ec7dd0d2b3884dacc73d0e4a26c7d1fe6f2947e129d))))
(br 77
(br 133
(k 6 8 0x40519424f71fa7c8f9a18f99eb5c8092b405728482754af96ba1c8e9ee2571d7e8912d5f2b725624480ad67e4fc9dd3e2ae7)
(br 115
(k 6 8 0xda59ca4c524294a3a4ecfe35c0486a121ca80ced4af706494b019d92f4fc31cdc808b392cee122569ec063b15)
(br 91
(k 7 10 0x1291ea46e032f10d5c92e4ecd71de7dc746b9f7014487dc7425e3a6b9cab55888ebf58b330b58e88bc247ec75121ca6d1ca1e5fb1d1018ead5621eb171232962c7c7c8639491f42480bd62e4ace540676f7)
(k 7 10 0xb98fcac3ee12c921a455fa47dea84c0499872c456255c2d63290b5e021f2d71f6c940449622e58acec2529ebd49ec04fe35c52bd4245ea84be44963a29612e58f8e523f017b9191aef510972c7c2d5ae464fd8fc050e4947cc0435e027accc2a2e5528e58a9097cc7c80bdcc717))))
(k 7 12 0x5895e7b85888abf6026b1fc325622c49d80907143153fced0e1018cc245147ba458aaf738871ea975b827721245ceaf16eb910e39d5e4ec244ad4f7c9eed785a2c8d8fb1ad1f9189d9cc8ca0262abc8090162a95ce31473202f51aea10fb3fa956eb3))))
(br 125
(br 73
(br 128
(k 7 11 0x4751b0a2d34fd70a3a5150904894536c269ae116784a2b1d9dc7c3f63a3f5ae27eb1294b384cbca08d721e2a274609f2ab4889ea3b3b3e54a4f43bd231513af908b48b042da97061fb412d45aa9567270918e860c7515183116b8e512eb57091d444e72228e9118aced4b33)
(br 119
(k 5 8 0x1151278aa44889e27eb248ab9416a48ade62529334b8972de2b1d)
(br 74
(k 6 8 0x7ec45194747888e9b49d84b248ca1247d338eb947c87ccd50b849073f5338e92d3f460cce22d71ca41d197e8898491942426e8af94e87cc2488b5d56bb)
(br 56
(br 182
(k 6 9 0x10925a166fd9789d99c4424483aedea0e748ca6131b1ca6492d8484fe872913f94ccdaf150bb395c222a4b9824be7f336bc64999094cd8251c84d3e2a276913f60f1d)
(k 7 12 0x4b5290a9ca5eb1b099b5e5b1114f50daf151820e735ef34f8a93b54e0f1d1153f43ea3b336b8bd395c3191f24a4f98a893a36f927b1522a8db248ab954a4a41ce531b445ea4b488bf4e5708b12944554a58b9421e8e97aec4a51a4a53a4a48394b3555a4612253090fd4ce5b1113b49d169fc55af5b))
(br 173
(k 6 9 0x3c4fd048ca5ea395c31b1f2738c93954a49d3f6bc545d9924fc42cb49fbf499b05af111cb191093857616252c25922529dc248cb85ca1630906090a3ccce5b111169fc55ae4d)
(k 7 10 0x22e2b310e15dcb44c6173f12d88a322d63a233078acec35d1d9691d7ecbc3dd0739ea64765e0753f922f525ae1a3c6c306228e86b9cf1d4c8f521a7aa442233143a0ebb0915b9cf1d13a60ace9fb5e521475a9cae12ce9fb5e3333))))))
(br 89
(k 7 12 0x4ec74e54fd2f25e7f0889eaab39d3a23b2d395155890f62d1cbb10f7a8bb708e521ef538473c249b5b16e739113c4a28b787c551d11594b954a09b5b9cf2918a395624ecec5893aab848c52edc27101ce3a70d1d5626d6e2ad2f3862224eab14ab79d849dca2662aa53845894a4ec25cf01)
(br 57
(br 85
(br 115
(k 5 7 0x1294544653b33122711098fa54b924e12a5d183112966701)
(br 145
(k 6 7 0x12735cc718f1f12a45ac41b4fd5c85cbd5224251f1fa84bd4849fb114aaec338f5938f5838bd3d5ae9d)
(k 7 11 0x4a48aa66bd266f54449983fd7c325f28793a0e2c4269431563cec1231f11a245724f22c8f9ea80b1e5222cef23ec78e91d1ea3f8bd20ef54892d63ca68612b2d12aa118ef50f54753abd22a7e93a202c760c46674725a86a368a88acec86cb486a2abd3d6521624ebd4bd8e9152669fbf483a7463b062221c4a9730726a7e92a80b1e3f53)))
(k 6 10 0x2c407ea2a91395eea1458b1070bf542f73dc8c245ee5892b1627bcc47b8b92bb018fcfc38a02a9c5536e7))
(br 49
(k 7 10 0x1093f6464ed2f39cfe444e71fb237bac44c93a3d646bb0f75b9ce2ee5e22ab922b018f8809116bcbc4565a0b58ec063e25a851e42247980ad42158a27b0144b0622b799a6c274d60c74da763e47d433f953083bd517235d8b122452c04bb1765c91139e02c114a4da7666ab)
(k 7 13 0x1bc1b44cbf5ea099255fab1709221fab15ca2c314e721d422e4e121c39612639472ddfb23589762dc84a2a508d74765b0b27e52b9c6390b1cb0d12e3dc64428f25a9014e98f111ae9dc550e54c96bbd6f334d88ea448b0fd1b516b107d244de4388745a744a8d749deabb0bd48863a2d621ea911ea8b4ec8c4a98239c73c052235d7651c3d622874eccd5653)))))
(br 133
(br 73
(br 119
(k 6 9 0x3e5194852d1ee8390152bc426cb51369d41896936f16484553a4f6765ebc523312428aa5a29448a2444ad5e31d1214563216b474765ae1)
(br 120
(k 6 8 0x44b249aa4464a3a9527a24662848b58ea9c57a128ec645a894a5ac95289125ac998894d5496b264f0724283929528fd4f64e8492714b671823f4b59fc7e3b01)
(br 124
(k 7 12 0x48c053120224a4360291939aec11471c2bb928e180ad42449d1226b9b64b0923e20e62fd15e4c5fa0db2584d54708d728ee18ac647089b0997eabc167929e56ae15d863a959225e41e763dd07a188c9b68f6917a709163589d98bf483907464e20daa52849d92b1daf2d)
(k 7 10 0x5289fc750d48c9c94b844767f09036b865a25b11838e113150d224b5766bc264a0913254a2653f4dcc496b5e1af7212908e14253f3d91d4b49fc251222ad722a96b861a47c8911d386221c284d563f3f8095532501055d6642d7127aaa5b1d0d71164ccf35590b860e0ca50b5c5aa0c45a3a48a9c9f91635c53c7d32446135517641844933536bcb662fd))))
(br 65
(br 77
(k 7 12 0x45cd73dcab1ae7b9ec2261270a1a12b34d1cb79892b10e8bcc5e228ee105aa1cb73105b8bb5df21124ecc5de2664ccc4d72862d68ee17bcb4989f27b92b1564fea7317e8f799c444ac44cc5e24adeee7)
(k 7 12 0x2744393b110f74886ba44f63f5093850eaf022e62fd5c887849c2116fd6b9091c2ef10e6bbf6223c4fd35c849de7c9e2912126ba757a0757ea5448d073e4f15da447e917849ae9d5788eb052142484bc5ceab))
(k 7 10 0x274a708f20e8b9d847916f96b87535c43df278a450eab25a73896cc5fa0eab53f43fcb43f63e35e5a6d7c91f78a6c2ba8f1ad822f5114b464a5aaf7e891295e24b4f15d92d08ecb5c2ef2aa4ac4a9733196bf412a77cc65a233679dbc537330b908b5ca6453b844ad32af7e8a726495abdf22bc4595e48b84968d7878e135d8e43c5ea44d729be408b98ae483b84be25b079386749c959170757bf55723)))
(br 93
(br 145
(br 122
(k 7 9 0x9d2644253a4b50d3f5326f1fa7090f0c590c1c4c52183bf5324a862a14c14244692a4cbf54e7b0b4c9d1623ea72124eb5e1e2548d2527ca74908fda3a2e0e23c2e51a4a9cc4e91a5792d4249d6ba0e2eab)
(k 7 11 0x5795b8fa65c3151ae70c442455e5388fa4a6f4ec2407996b5d320da2356ab93854e35d3a3844eb5c11f46ae5828488798e8d1b65a695584b4da992541b4aa84855c1c5991f19a2a74939c29157be442496a3e99378b9172990995c9c2a73d85cc1c4acc51108f234915c8950ceb939c7d56385090df1f1194253a4c9224ac5c264f60c699274910e631a548b55c1d5efd))
(br 141
(k 7 11 0x2023e65a0e69b2cdeb17222424d72bde208d47d2d34a22579cdf24cc20f47458912548d8b9cdeaab0b37a8f53e64e13670be486a127cbd58e09d84bc457be49a9f24fce686bd60e1ea7126c80b85ee93)
(br 153
(k 7 9 0x2e42766a516221129b275031723e47e1e13a9383bc44b46b93b1155a0e1929d282af1af070b93265a18cab88a262efd099274c155849ca488cee0e2740f2734ea1c39aac1732d2e9b42ad724cb062ef5)
(k 7 11 0x88a7615ef90af7c9ce0e871f23e6a6444af1fa47df34383aac57aa62bc7ea649d438fd3e4455452632d7c8f97ed4d36026c250e9d26c3e47cbf53a10ec13e52aaf095789117c85ca3491255faab39839909438fd3dcf94dcb51109d244de3850e3e44e922fd55abd060817c9fa80a6c424fd4063e16a4e932f996899579bd6717))))
(br 89
(br 141
(k 7 11 0x156d718a6bc3ca38e59d89d8bc249ea5248484b5c62c3eb64a50992bd44ad0f4e815e70a4d6a7543e3e126e113b2b8abe47a8f63845886b2348960a6c78a956e234a51c31f11a2953b1114a4c93a2751af55588e9299386d2147f1122cad676a516aaf1824a5e2f51ca1022c8f33b5ab852701)
(k 7 11 0x84c5ce747c35e5245e1245e1e9d212528a573b144f42f6a288c546b9c284d6e2e1c2a2a13178fbf45aa1e8f8bd47caf23e5798c0e717ada3eab4ebe443d179d8a53862214a4cc5d5e2349d1e284a6c5a9ca78a943f62eaf15e5ab863e13a4cabc448f14ca943c9ca5ab85cf0122a5a85155e84cad0f11f55b5d3a49d0943c276122de1eb110941a1ec57a856dea2755ec521226497708e657c7dfb23))
(br 145
(br 122
(k 6 9 0x23e434fd3e67a46e524a6129111d7e92142407590c1e8efd45ac428f451af2d83927888993e61e05f98a65fa1226bca446c7e129d)
(k 7 11 0xaf72ac4889cb294548490f35cc717a918a85ec244c942c127a8f942915388fa950910648a3eaf212968d68a836a1e738fb5d3af923e2c421e9539c7dc202f8e707a3ac42e57a50a9d160e6a721abd109142a739c7d2247c1ce3f094e883a0d1f12a479de2543c8b92aa3c8b83ac55efd))
(br 73
(k 6 11 0x11f1163fc1c245e272a2aef006f779cce183ca52212d94c1e3af51ea838639c486a9e3e4de2a21a9131d1564be463883bd460c4441ca577c74f91aeaa24e7a9c3531c2c78fa1b01)
(k 7 11 0x39d4e910f94e9bc53a2c8895e35c9b788639ec7f2228690d8ba6deb3311f0d7448a52bc8fb5d3b070bd8aa3f0978894a44b107791616523079491784a75ea21e9d10729cb748c7c5ea3e27491958a115f0d64c55f22bc4ec441f24edde912348baabd495c7e0273)))))))))
(br 123
(br 93
(br 125
(k 7 11 0x1b4b5969077a85f404835b92d3d59f290931271f848d71ae5ccb4bd86cbc2dc931364fd14b58d82fa4e3e2126ba4ca9a0c3f5726bb8e5f11067a6e5a4a47ecb5113986f21ccf2dc849c26bd4d114184dcc47ea2a88b5d09262e149c2c1af152127e9c4849fa7aae4de6783892b0921288b847ea22b90e6f545909384d7444379525bbd506071254e7090733892af5096a8b097a8fd88ae53f23)
(br 120
(br 145
(k 7 11 0xa7a29cc5e8a78fa442f656ff03162b453fc47c265626a9142467d160e11545d324ad145b8a731a463eaf2629582bd2a5396c47cf667a46122da9686da6aa44f94ec50af27c4eb3d233511a629532183bd48489d13a57c1c2bd23093d9fed7)
(k 6 10 0x2127fa9c8baa63fee67327623c438de9b8b89b67d0c19e84c5cff579173fdea83107578a77f8a1c5c53bfdea06f7abfdaf1b13629ce641a0f0b1fe4ee1280a3ef3))
(br 100
(k 7 13 0x20e8fbf50d0e34f848e0e9f10d48aa4e227c8aa3e9d80896cad1f246e3247074a848cf69d41883d7c83c8c83c451f53c24958a713191a149e862a7441aa6631171bfc96a164c92b07e9de4707222e34f86d4f484a3483a5691bf44351b1147d4eb92020adc24f7238f91514ef9091275f28309d7c9457e84ea0ca784c8e5642c3f420d23093d86b4fc8e0eaf)
(br 90
(k 7 12 0x14f2b08da6cd731d0c930ff869014363ef30b98f8d75eb8c8310ba18adc5dc62870b4190b2869b0f94dcac79c7c3e51742e568370843d0ce314354e16836b84188343aa48590e9b28671a7d732d10d538b742c4042dd36f98d98e864052645d01434a77988bcb4928e135e5a88c2d074b0e37f81ddf2445528f1317e91146a9c71a2283a7d7229c2f51e53cad1f70853c544953d53c45af23)
(k 7 12 0x14524612425eb430fd445727fa12e31fa0a97ea3ca7709ea1fa8f29cbd1faf57f8831224795a4f94ec584cac7c9113f572244cf1229f84884a444ae12fd287217ac1c0e2e12e51e4254f1f0da3d50644448c254ed7)))))
(br 113
(br 125
(k 6 9 0x4ed2f24618a5caa45c9fc5cbf6229f026d73298a92786880906a509f968c1a289b27dfab98888aced1f13641c0c569072d23f1148e12b7)
(br 100
(k 6 9 0x40491c245cc550d11b4ee5a5c91b4ed53111423e5010b29ac543d8b7099d8b988a9c8684b96c6b5c87ca0286cac445159d9ac90a56919edfe47c2d92e91cec398a9106439729796cae12b7)
(br 90
(k 7 10 0x6b1ec13b52c6d2609f8acec9dbfc91b5cf6a71154ec4351595a0d4a2467b7fadc919fe0a71f5f31b4984fbe49489f4ad3b7cd047ea2b2335abc3e6360f94fcbc4ed03b49727cbfe2a2368bbe49d9036ba2f013f44f8af15f3b2e6026bc5457a069891f6bc36820f95bab4455177ca7ce53cc27f0d79b5e5a9b)
(br 145
(k 7 10 0x42488ae488af43da221aebd4687b2f542a70ff2d84549dc467a95a7cd62570913efd212c5458f918b1544427e76fd50abc2b4e50a18aa132b1fe84a0cb612b57a8427cad10a8fb967695a5cd6277113fc2768d95c24f6b7)
(k 7 11 0x88a94ff0bd3f6222f62ad72227fabc8897a20c77906a55b88acec8a9f2b75793b13b88ae44ac7cc6d3e2b4931f235a7e76af15a729113e488ced4a3e53b57898a77153f48dbe44ee63115c93b22f2b84add2f2d)))))
(br 121
(k 7 11 0xbd96c245ac34305e223e4852581c044a6060f703a09514fca52a28996c356a9b045c249bc351e0bd78c245a972839582373160c3458cb446d82f1054ae61a2e612e74db3c7885097af124ae7858c90b51ed92305e273c7e02085117256288b5ea349598a5ebc434926c924ae7848c53fc2831f2f5ae7fad4849ae5082d4f6d78fb244194a122c505150536b99888b84b9e1aa7)
(br 125
(br 91
(br 65
(k 6 10 0xfd25a91c2425b31859093d65e39d3125a81c245a656f594c344260673845cc496a570985a471505b65217dc243d4d03978434fd4b69e98ae47e89f96b86663f53d1397097e4711)
(k 7 13 0xda4892f43a7647052ca61a2962a1eb0d454a74315f77a4f231159dc0c88927869278aa3e445094a90923ee1809de255011114abd48493b4ce22e135881a72f5236809014e622e12fa4c4a61a8a8369225aca5152531b3191b42d0d079304b531c4666182710f295404ef499290851e4912d5c28fc05090da48848ca6130d444849010dab99dc56069b))
(br 103
(k 7 10 0xe72384af43f53e3850980ac43f60208d276fd84c8d114fae44b6122129f60827e22e15a895c35151fb111237a9ce246fd88a7d7283109469525e90108340622e15aa4c849521eb0d2772942c41c458226711455621297392996c3442e5b150f296c45729b)
(k 6 8 0x938489386cbc8aa13231725e9fa0c199af52648cb909ed7e66c11fa3865a9ea6ab541c448da2a2a6228592f13b4993f1142d824544fc4441c2d6a9b)))
(br 129
(br 77
(k 7 10 0x1069585c9cb1f5892b62adc6087f9ed5e384853956ea10ff3d901183591828fa6f2923ef94988aca4f92033b10d3e656ff1de959018fb856e24a77c443848aa1ca59067b96c2c4ae1a88a425064aff6bad44f6021d61a3849d90170ce4a792b94ad62a40484c3480a1a4ec9ca5ea3a52e18acad6ee7)
(k 7 12 0x12b222445ca4ad2d39c95b26124acef1de2470962cb4e72566b9dec9368d71de3165723106569aea139c42e1a809dec9908e711586b2522af16757873d9dfe485113147aa7a3858b2322280b25deb716a2d4cf479070e13bd6a41d1f404ef649ceaf358d7445251de6bc2d0693))
(k 7 11 0x12986a9c3bd5e6bcb42454e3bd5e1deaf6bb2477bc44354ee713135e1a444d73964a0cf959dee116f31106d71ca95844cc5064cc43a0daeb59685bcc4106c167867a0d5f2b788931cb4307327e45a0e9e4a439c84ff0a75acc6870d2626781d52972adc86ae4e6485153c494adc2253133e1ab941cadce9b))))))
(br 88
(br 125
(br 132
(br 99
(br 74
(k 7 9 0xf539c0d2754ed1655c8c55c0c8ca3a459ea738ab2ec5290e8b96bcc8e897308ab28e51d4d85a2c4652e559933b3684765625e32610f339d0b458531ac8591d566dac88e9d48ca6a96a1c42d173b2328ebcece73)
(k 7 13 0x1cc7b96a7c971ea9692d29a2c4e9163ccff4bacc4fd3b8c9555756d948a198d2315a731ceb39a84491e458d74bca4ad966568ad9cd3f3b206276971e4e68712e448ad4390745aaca1a569fbce5a7112d3d5e62255611e3ccfea5599233cc599e67f0e791862a95663153b79b3d173701ce8f1d598a1c760622b394a459cd5cf01))
(br 126
(br 75
(k 7 10 0x96a228b0e2b30f3978b3d1e3a51d394de224b451e235d4fe476d23e2731f8891f2033b23e4989b71cde3a4651d798b7919ec80873a385b956b38f8f347c5bcec55c45c72b1125c839d1d2a23b1f59839c8c1ad7239bcd9ebd)
(k 7 11 0x13709bc759e49e4649e5eb31522cd164dadc5ba4e2e49e51cb721e565eaec79a464ed37719364045ca032713e3b8af3713567a470759859a7c9b202935b9e421dd6839235bb2424cfa4492a478758fa8b9b86b22449acc5ea3e4e1c6a9c7d0e12a4997b1d1ea5ec8e0eab))
(br 117
(k 7 13 0x2ec4b5c69f2cc8a825e56aad1d432ab3b8e867957473d464b9c5d8f539d3e2ecd74e859b9d5b5b9a89da5e24e8e73870d1d3eb312f6ba0e21cab24e8ebb969c497a461534747d561ff0735c97a1d76950b33f8ab839ce6b89f35c6b9b46baf43889595c633cab52eb90e312d71a6d9e1ea819ec45af55612e25d5a933fc56b9d6737)
(br 135
(k 7 11 0xbb33c5d897559cc25d9ef315619e1f49d55cd622172ab26e5cb3e5ae308e9fe7688a5a1567f1fe8f0bd5d8fe9f938a3aac9ba761ce6acf8392d1117fcdd013b89f19e8b5b87f9cc4d4b7969355eae52eb3)
(br 63
(k 7 11 0x4ec9d85cc1e872928e26b3b83cb439e869c8e79ac6c5d8f3458954052655567272a6799534992d4456681cdc4dd56225762ae0e26a98c6c32cbd376788f9119ba4e7fd548fa6a938b99791d40d119b9e49a9729b995677b16628e6b9ea73cd63612659cd64e5b41c53a7b12e59d3b4999652287294d47392981cdd318a85dc2d074bc8acdc5597659c9e5b69)
(k 7 11 0x27c5ba4c4facc3849ba869dadcae4dd8a8b12f16e70cdcae1ae9bcb58a970d79f867a1cb735e5e2f47196f2d93aec1bcb74989b09b378eeb310eab4e8809dc11d0eab0774db3c48d294de9a1c4b98aadd1650c8a92db6adc35e5ac525ae112f96c652e2ac54a6c405371dd66324795ba4c1c294a32e737838a1d5626d9e22ae7192935ba2ef66d))))))
(br 126
(br 112
(k 7 9 0xe50bd2ee4e1772796c2c5665a2ed079887716391c0e724cd3f166679e44e8754b96a25cf33980c7c33e6a1ea9733e5a15673156f398c3c545013c9552d52d28f415492d20241cb7a8a2c4b4da9712e795c91f40e731d)
(br 92
(k 7 12 0x10e839075985ec549193b88cdc40e461fe3a1b47388d1c98c1c4aa1d5626c91a556e8b1164f9e6445561bc3d516ab27e4e147969eaab839313d5114b50ebb1031395596679103a3a2cda1cce32765bace1e4641c6cf16d554db3b3cc442accf3cc76020f2bd4f9310f31d2a2216765457b197990f27698c7c9693936c75ca97)
(br 122
(k 5 8 0x17698c1c98c3c2a66e12e22557475442ae8e79a0c74548a95594231cb313e879598eb3cf311)
(k 7 11 0x254ef3ce328a895d1c953bc4fcde2226eb326ecf1564b51167a5c4596a124692252e47c8fa074d12e59a2b3b202cf3cade3a9b08725e3225c9cc543bd1f63c66462d52d1074dd265e855c1c63bbe074112631e07390e241cc725d2a77c663a2ac38d3e47c3a9934755871d1d76870b306ba3b3cea3bd3e9702fc8c43cae8e48cb38fb1e22eb))))
(br 114
(k 7 12 0x13d16e73ca459870ca6070f12f27ab770c6c2cd7216735535c31f09eced4a13d2fce49ecc473c05fe4c4819273925a81927296b89da5a6d05b96a3e2ac45ade06ad5cc5416ec998a521670f3b9332d5261c226cdc5a85f1c49b368c726db425cca25c9ab9262959690f172bb31c172b34b9262d536b78f870972b30975caac528b94b92635d2a25cb54dade071d)
(br 138
(k 7 12 0x2ad0b31459adc5d9ae1434f9c8a7ce4f20da8b1369d64db494929326da9e9c45a6762cdfe24dae4b531263291ff39474c935d37370a9a8ec775825d572324c796bbbc16e879ae973695d25b610fb6d3cae41b5721f43ccf5ae4e527738a989ea6e671111959b9c1f4f243932937f87927a27449a0679a0b263b01)
(br 122
(k 6 11 0x20f2901bdff1b1670f4a457c9ea8eab8da1e1e667114e90f51c98cccb692b518eaa48e9ae1d71d48c639ae2ad7729838f315b2e4f3410f3b48bb33eb219e735cb861f2d)
(br 128
(k 6 11 0x22273bfcd718ea511947d66e119e23f5d9f89fce53a03a99eff88cfc9f8e1679e44b94a9d0a56ba071b9ea3ab5)
(br 136
(br 150
(k 7 10 0x5d9b5332d44ad9e43c9a832db5529f9da945488b678ab07999b3d371d1761564f9773313e2b2aac652f0f3cae425679a39394a43cae66a09f83cecb3cbc4cd3e5dcfe32eb06da3871d1e16097719ec5aa6c8c89716d523ca4e760f6b5948792d4bb5e84ad3f8c92341e167911e4486d43aa556d7)
(k 7 11 0xd71d69d1b435c7594ac99eccc98a1e5b49599c745e867a7f3516e9ad6c2372340d5647526efaead41fe6b89575c6452b246b855759e46b87324dfe9b9deb59e8c933c9899e9b35c639aeeb0eb77ad63a32531024cbebb438732cce367bfc55a4667c753b39))
(k 7 11 0xef4cd0314d9da073f1039ec6c2ee6a11e4996f5b2665f3be7a7910325ca6a6a938d88f26c77a4cf21769339d330932f9deb543d3b391164396e1ed3e1ecee55499cfc99d3c99d1c2cd7679d6cbe28e739269d2142edd6599844b9664edd67938887a5c855ccb443d2e5b6723ae321265b6332d1365990f21e9719e793b92681ce53a43c4e8f2a8c7d034b5520ee5ea068f25a81a6c77a4d6b1d))))))))
(br 85
(br 126
(br 145
(br 71
(k 7 12 0x1112ec5d888a067d2f516b90ce5382f99cbb8f88b23a790795ea06673960ee114281a8605b5acdd1729c978f903454648f31f778973bca771bac4b93d25b4745a1233d4725cf254bd4a091f9c94747c3a8f27acde220e23cd060e28eef50c19e8e1e488896754bc7c206578fa8f371de40d53a3c1eb21d4af8c92bcdd271190eb392a95238d033cd1ca89523e8b5154ea3cc5e7aaf)
(br 62
(k 6 9 0x671ea84c5c5093a15ccf45acc22c45abcae3ac95444a12bccee30958fa06508797a9590be254d72157c1c4e8c715d1610771a7d5eef)
(k 7 11 0x8f9ea5cacca70849d54e06d2fc7c4ecbd8f9ac2f57217deab33ca5c6392e2a4be39836a5d72950692bd2a53851dde950693aa9e620759ea5fa3bbce329d4220ee10a7368e2b959a2c8fa0e53850931474c98fbbc988978fb8dd641c53a2c324da1b4795ea5d720e6a70f34b94f1f23a285cb077084b9e425d664754e83a2d2d1665387383c25ea89)))
(br 121
(k 7 11 0x4dd0f49c87a3223c8921c9796c7c3398e538e126ceb226822cc9b8b898c3c8ca3b3749c4dcce53c7eb25d10f4264e424f58b9033d4a1908e39690917b318c877cc4b19d737097225c275cb425d73198fd1c3ae6e8ea3229cb338cef9394747425e072d1d7198fa4c8488f1379e97247c7dd6c9)
(br 133
(k 6 10 0x14f1f26a989214c5270711e134710e6952ee3e28e2564e677184acc4b983cb45388fc245ccc5c70f0c729e56126eb8f890a4e0ec9)
(br 139
(k 7 11 0x172505eb071128f11241c89358a1c1d15479093d4b92121f43792e897ad6c5cc7d672b1ea4783aa6c5311ec91ce3e11e2988f64cce0e7793d1378ec7d66eb1ea3d4b93263e4dc5cc7d1111d3acb98fb2536119a1c74f522b114796703)
(br 136
(k 6 8 0x2e5672b049b242cca79dc663eeb262232eb93867a8f198f89b90f091314592eb987b8c0cfa3c65c6778e351d1d9588f2cc8aabe6f03)
(k 7 12 0x4d54143c4560eeb12b8aa430305c95e3991e47d67079588a943a3c1c24e32648539de93a38a767c7dd651c449d72725b0f0a3ae57a28296d0d5e174939dc1c33d5e213531d695d1cce254b98392b4bc7dc608fa3b8cef11e38cb33bca3a3d2e63d0c6389b6486b12e9b2328fa3cac33d2e6393943c5ccb45c93719a3c7c11f479685055f47958a3c64c99dc1e071d))))))
(br 122
(br 78
(k 6 9 0xb316711087cc4919671154859c1c83d04598fb2394d14598794a60e1c254b5cb387d4459a1e4a60f2d063c1cd648dae26a7d5993709)
(k 7 10 0x43d1148c2cc9b2e8fb3d1072cc9ba6eb225d731d0a12e60e0e15ca5d66bd05538646385236b9661c28f1c2b326e06247692e467a4e23d725d83cb4117373e9279689b9f423cb3938b39aaf49a9264781fe8e8f26cbb2d3cc24818b387899a43231670f8e887b5c8f24a2facc798d791a565aa9))
(br 128
(br 114
(k 6 8 0x59c3c3863685a4c85abd1113645d0b5c88ba6e1226f1b4ad2970c0c70859a2a9b386062121e5c2cf41e16e7)
(br 78
(k 6 9 0x3bc49a2a35ca2b852779c7d110c94ba123bc9b096b370c0c45526444c9819c6af20e4fd154d90924e8fa568ab8566e7)
(k 7 11 0x11b5ca3a97059c0d728b1ce64abc819cf1508cc0d2e4650b5781273759c0de6126b312759bcd0b73c24579591f5ae1de9aa5c9b5c871abd038e890c7414d9bace06f315a9ab9e1240c27ae181b9e2a791ae70826b867a04ee2a599c9153cb84d7085a4dde71abcfa4fd111370324c8aa0e4d87d22a7947abe3ab5)))
(br 132
(br 121
(k 6 11 0xbd4b44b6164dc2757a8190336d352da3c642f54e4d8bd6b8e717a22c9b24cdb4759c944595951e1606da2a5b4781836c6429d16e142d7b2b10e23c872ec8b25cd249d26e3)
(br 117
(br 143
(k 6 11 0x7924cad1f48922e8195257a3c67a6c4dd23ae93b2b3378e8ad5565a71123a68c98e94d11f1d4b4c242e229508924d8ea7091d0d194b9032cd1e2b536b9)
(k 7 11 0x11748d0322e918a925a499b61625a49c85c7310cf9b8859ce81d0d1e539662bc936b89fc2c25d5f2345dc7190c6324a635c51d2a3894ca749a06103a3c748e9ce23e5a64ca6864b453d549da869bc544489722493709725391d5b449d552d38d1d664dc4de6a56d43969c4a922e9dc65c707))
(k 5 6 0x8f2cd252da51d5b07064a5656166e7928e3136b323e6ee5)))
(br 129
(br 112
(k 7 10 0xa398e152952e63e3960e1529ea3e15f07136eba3d049ea3f2377c744ace59b8e55c825a7a72d04a1c3c3e9424dd1f2377c542768a0f2b396847cde2a1e4b526c8eacdd623c9b0f24eacde64f431d239ca7421cfa47ad487c55df19)
(k 6 9 0x1074ac4b4f2b916aa2945649155c8a3c8c2be8f070975cc563aef1474b50f12d8bc65c64743e91f3d7791d83bac4de2226e4a7784dced721de9b04ba6e5671a0e1fd072469777ae63ae5))
(k 7 12 0x12126a49937a3a1f150af2f6862f5664a519232b349c740e32ce329d23aa9a2885c764227529324b98a89556c4c567858d78cccc0b94fcec85d1cf2e328e1e572b396c448e92324e4224d238891d72849bae2a23ae571890a2a9323e2757a57c8c4e52164921718af35c3d8b5478eb2bd174791c4487888b5c3dabe46e585bbc23f1d29c8fbbdc24e406735cda93a6c852d25b1d1c28eb9616f3))))))
(br 115
(br 89
(br 117
(k 6 9 0x1fe96a744f838cae0626e9d83c542a6568184293b29464a983c444b61e0eaa988bd48793b4be3227453c3c9f22aad838ae9d454c3c70ab63f09)
(br 129
(k 6 9 0x1091378ab840e2e18acac9d8e195845c244e926e127649a6e6e25a9ea5d731913a0d2ff295164241bcda9d4dc94395722869b2771984919256274979dc55c301)
(k 7 10 0x3942b612729ac15b198a90772a2c90a124f85b22e1ef50aea43472433d88883c841e65a4e9530f7a88cc544f51990a148a9e443e7a1c28b1e55ae5139465fe7a9364647970a76032b0a97a81e5c339119428f32180927246939ac709238ca4e8b23222cae1dc53a2c9736cec9083bc94da8ba6e12f3)))
(br 77
(k 7 9 0x9350d1927290cac4a56a27436ad6721b61290c048c94347e1213f097abac4860229e16c791b66ecf84bcc9295d80911465014b92b759370db2525632677018a91940452cdc2d6172b18a3e92695c556f03)
(k 7 11 0x107264265fe84c048393d80b840629b4d6af839150e135c1d27031094792b678f540443c8c9b452cdd170953bcc4988aa5a4ec648fc449b8c78fc2447e12f54790324e0e4544ae7b11152f52164993147d7a56c254eeb)))
(br 100
(br 121
(k 7 10 0xb926d0b136ff12e24f454f56a24ca726c29a6d53936a506d9d9fe1b5ae9790c044b896a3c4b52e4dd2549b5d8e26c96b8d7612ead04b9171936d3425cda9353c244aceb479de26d011d71f5d88cbfcb91264bc254efd)
(br 117
(br 126
(k 6 8 0x3fd3722e9b18e45d235d818d5f174dcac639761ad264bd0b0b931a07174dc7c4993724d5e0cd770723e47d2647e22266638b87b9191f13b8fa4d8eef)
(k 7 12 0x11f331525153ae309b95c0c2762a1764988cccc9ab8d3f3b1763994b31c5c49c2e5b0708b23a936390357bbc498bb24c4b93e499ae0e48d0b47c45e568fa0ebb13791abc9ba4d1e0af8bcad3710b45d5f1f4d888a7c4b4e28f23e9b7188f0369c49d91abc39a4671a7cb48afa98a3cad1f88a6c83a3e9ba4daf09))
(br 113
(k 7 10 0x1b48ea5c41d038e8e52a4b788bbc9d9428e8b712f03125aecee12152a72dc3944da74a998a0ebb23a4e5219ea5e22ff1fe26ca5206d75a93f1270723a7f86d475ae97908930975bc0c41d764bcee1301)
(k 7 11 0xef16e80a3efd11f41dfa778ef94a4c23a7eae4909237eabdde20e6b15eef35d264dc9bc5447e2e7fa5c26e8fbf51247c7ecde2a26efd4cc848e58ec7d2eb7222d74dc0c23d2395923839232170122a45e46455372b22a91c7c4e9334f88f27e4649c1dfabb))))
(br 90
(br 121
(k 7 11 0x12f232069320629e4623c9b27aa77584dc0cff4bc6426e167f881a3ca714e4ba6e9b8eb947591f7092b3bd1f8e84f92e4788e9ed4eff26c12d2d9c537479364dd1f4ad4eeb8cbf42967a33e3e19e8f35c9fad29ea6e061c24dcfc53a5d2701)
(br 117
(k 7 13 0x10720f291df390ef8189383c7414f3d7f87323a938389b9de8f26e071908f95a3e27e0e12707ad839cac8ec1d4e23a4fa4ddf1124671a0e40c9b2b31f38ca0c1c22e6796caf479174dc64e2119718938fce52b13641d26bbad84655e67a3c9303e98e2e9b9b843926af1238ca7dde42c1ce571111e409261a5131d13f3991f27b2b3dc8c4f9266787312b27e76e324dfe0819f9cc71a3e60e567b91c654efd)
(br 113
(k 7 10 0x5b9de1df414dc0c40e3aff1038e9594e413f239d89733e3b1957887a3b390fb2110fada6e2f53b53cc45d9363d87512e9f2ee765e87b67c65fefd04f9f67642d214652627f3b40d3613db4ca481ce54a2be428b63fd2f3b09b5bc0dae33d390fb2911d4989f24e0e3fd2e67c655f01)
(k 7 11 0x3854efd07fa1ca72be9611e53d2dc30115e16dc2ef0e12bd1977847abc50cee4ed1e35b860241cef72c0c8c835dcb4b80880d2dfa24c98d2dde1ed151197fa5c51d2b7e88cb848fa331d7789b9f60247c8f9eca523e9772adc23ab742dde4f496c4492c75cad781a6c7084eb5c8894b49a6dfe24617a8f24e0eff11ee111744a6dfabb))))
(br 80
(br 126
(br 140
(k 6 9 0x12f3b2772371abc4fa5626cb3818458f64ba9c25cbe53acde6256b7116578f34dcdc950f6a771bfc3fd236391714e71bfc1ed4f239593e4dc4dcbeb312e459232aa9de6eb)
(k 7 15 0x21f310f53cc4420ee12e9ca4c479bd4eb3850a1672b0f338ceb1f459b86562cdea83d6c4d92b759e6599c7371e671bbcf36911649966167171670f4568242d23123116ff59c3e624c4f522e256b37f9e73714e579672390a64799d620679cdd3656c2b9325f29d661e648d66e12bc6395eeb8f8eb77891839ace1eff3ac7f9d691abdc739))
(k 7 11 0x166f3969e43fcf39c826e6ef33bc2cde72d3ca749c9038c84dc0dde40c9bc1c81926ef75c549090f4e86bc0ce37790726c83c2c96c6448e2aef75c443c867966799e8cf2cd7a3ac799670f07b9b84dcdcf30396843dc32d0ef2ce0e4dcef81ca53af502b5119585bcf51591acc90b8dfe3bc579ae2bd3b118190b3fde6e5))
(br 75
(br 140
(br 121
(k 7 12 0x12d1de6b8969c4b959c0c9ebfc63a7210a3ccec9da7ad73fe43011036787759859ace95ced03568b311ecf5e8791d663a74599aebd14e1369dc056651dae48dc66da689dc04e38e8d72cccf22e33cd795b8e5b0909da567384835a56a77f840d9e8f29dd640c35c7c3ba3ee30815e87b04b91a2d0aa75c88f9fecf4d8554f49b23e5e92342ae566fd)
(br 117
(k 7 11 0x2cd3a2b699a7e5b11223170b335d26273118b86b35e4615a8f38d9f0327a2cce34e622ff23a6b89347c8f35d8e24cff1fe9d9c56623b2323aff538d722f2d2b57240c9693a4dd3b8eb8d9f090a72ccda4a84d29cb3246819c6af3a859c5c3995f71bfc53c8e56185110a79192c479365390371b3e3a1ac38acd3efd)
(k 7 10 0x9e97b1b0b98b9fe23a95ae646fd09b35e2a2b4d79e893779232e467c74ff24cb311d5b9477fa6dfb0309d13b391038ec25fe2151d2128e9b46b93b7fa760243d034ac3a93f3b12b5b99e2dc9327e771d1721ac8b4ad5f231034acce4fc9bc0c888b3b2cacea4ad3b4fbfdfae3)))
(br 150
(br 121
(k 5 8 0x474e11ae5988f2ce1ef519e26ceb59bf41675b35e629b8d7096b333e564adc709)
(br 117
(k 7 10 0x38427d730722e246d78185cace1ef50c547cd633d1e4d91f21e6f1c2930b983a8670a7d6619e41c95c5d673501e59ead8ba6c57856cdd9ec57185992671d1c8fcbc3168e8f9c7236bc2440d178f8b348e5623eb333e3a41c8bacd3efd)
(k 6 9 0x8f93616e8bc7d732b2464760e10e5cb3e1ee31170fd314b791c3eb64ad0f5cbd48784dc7e3a1731d958e1166b91af1123e95c7447a3e475c64d8b938566fd7284a9731d1670f27691b5deb03)))
(br 135
(k 7 12 0x1fb5b538a78f91d3f4f522ddef30f35384268679a9d1622a3cccf84a9cd739bac889ae0c57fc443ad8b09404fd67b8c47e761c656808f30f3459094c54f9589f9dbf5726b8e340471cadfe2a51d091b1612bd2029d15b918a7959721ff2b2fbf5ea18abd47c54c4479bd5d6b3)
(br 89
(k 6 8 0x2dc35ce184bcc396428a8e384bfc8192b56e120b79dc7dc20f2aac7c3ce3ebd063729e6855cbf416e122a51d062d6cf2bd90845e5679cf44265679c7dfaf5)
(k 7 14 0x8aa8eaf7ecad073bc729217a8f547dfa0fd3fc7353cacd784bcc2bc84b3c14788a2a7b3cdfa33cf31cc5e8bd51dfa7b84a9e561ad110afaa8f2fd14e40c7ecacf7098f91d27c8f8d70314e23e7b5793efd77818a7b5384ad7a7ba3a3f096bbac16f217fa2213a56cecf30a19af353895262bae1247c1a676ff0849ae7688a3eb911f23f1167bac23c84b15161dc8b27cef2132b35abdfae3)))))
(k 7 11 0x8f3ace31de4787d71a2c5e9ae35c41ce68f7587712d426468f22e7fa46d77a8849ea8f79811f2d75c250171aec7a8eb1fead4783f8c639c243d9fed73ac80bd53a232ff4041de4280bd5322027d23a2ecfaff0fd80bd4849eaeb25a7aae53eb3))))))))
(br 74
(br 93
(br 125
(br 136
(k 7 11 0x7ea1c428da1b5f21e59e33c0db4f23a799998d82b720e26d0705f99b5d261ea5f27ad75b8936793d20e41dc68d11a369fa8486d17284a265a8343aa431840a0d9e3247c99e759e5074987a94484cb424c64759457fa12c943a7448d5b38e12424b96081450e9d648759f47323a9ea5a9b3ca7ca29d67e8fd10ea9639073ac95a26121faf523eeb35e7aab)
(br 122
(k 6 10 0x2ac969fb2326aa396e4c5fe4b455cc5e70f12d7cc6c9683ccb44c972c1112fda084f8eb5599e5bc3cff9c84f9356796f0f1522de72ff78c7424d3e5592d5b92779a4709)
(br 143
(k 6 8 0x808ab7cc9c1ca87808cf21c33aadfab91fa7cbac1dde626d9e3ad2618267a6d6e2f49318e7355c74534bd4989b5b849c2d2f438eb18e7321d5709)
(k 7 12 0x424515fe8492f75c642169b8e92324e98c2c5cc3c41e8e67a5e79c65fa474d7232eb7889795351e1eeb0ab858b787b5cb97c8798eb91b8c4996e3e50e21de63ad574716e799563e50f0b84cb41c50b2de3a0c1a2bfe3243d0b1331d465fa514f1085a2c642de1e75cb5f227ca291d4491d48dd7511e64990e465561f2609cd3e4c5235bd1c9a96796a3298c2e12bd))))
(br 120
(br 143
(br 145
(k 6 9 0x1091567d0b784a4453bac43d095bb5c5b956232849f27731abd2f02da9cf62bd9e35caf5b8a735c95c1c839ad5759053bae1629c5bb5e1f3d)
(k 7 11 0x42c5d19e425f219f0f0baab39d4c8ba1626caf1cd9e5b8f925eeb11723a1ecf3188ba3c630c27c9092e9cd574325e67843936638b96e87867c7439c5d57330fd8e8d73ad097c85790e8f26e1610e4dc2cb621d0735d56930b633c9b8e84396c85a2eab09d3bc3dd6f3))
(br 131
(k 7 9 0x13b2bcd707a98e963d42bce743558c91ea57975071711b49a664d52b4cd06ff2429889320c8cbac41abe6a19224e32eb96c2c489fe1f5ea2adae28a4320c6357884d14f51af2d2765e9ea6b89f33d5f35ac86bbd43a9ae62abe4323)
(br 107
(k 6 8 0x266f58e8f591bfc4be0229691bd5ff1b1353188f1de462dc30666ff0a92de7b237ac3c2026348e761f3312127ca472b9684497460a62ff2dc5bc8deb17)
(br 149
(k 7 10 0x9b0eb0d24dbe62e858c73ae132d09ac3dd621648e2e8f07391a9e124643e50e9d27a67a3c439233488496ce6a77faf420e1623c424f92ea0e2e29c730877c99e837f8a745e46af0849762e45e464e4fd234133315398e8ba6c2473d98aa5fef5)
(k 6 12 0x12d99c6c2de330b1fe48d5e1318dbfc7fa1e84931adc8deaa710f4be1243c8e887b3a8e63c2c57c5c42d5ea70b720cab96e162be2e9b8c9094ec8dabe0248c2e91291c5deb43)))))
(br 100
(k 7 12 0x2752111795895c5dc628f1125b1712671cee0e23aa92744790eab8fc2483923719072133b7284ce7e988a9275d72b13372c1c2744ecf5d683b8e22ff0eb26ca7246e384bcc838da28a88bfd3a41e130113d4894d84810e5bcad368509591771a7dd6799688521e47d0f091c64263eeb23e9122e2871747d0e49a6d3af9)
(br 85
(br 122
(k 7 10 0xfd449f317088a766647642225fb0707c9ad310f335c7c849f2d78b8791b43acf3511f29d83cb44c5073e879a9e3e51d314787cadd53223336bc3c8b8a3d0c8bcf51e2630f3f5095388f2bc849fb592cb2183835c5cacc1ca72de3e21f3927b2d0f2968a99ec84a3c25af23)
(br 126
(k 7 10 0x2468bc6448ceb8ca9c988f98ba1e2e5092be472b13d9192387b8c1ccf910639a4f31858f94062e2673187b5c1765a3ac17d12d74257a4b5192825d2833557884cecbd127424d623c6bacabe464652149c1c3993a38e12444931314395e75ce4a39ce320be891d66b9ec798f3a38f335a1c2a73151dae3ccd67396857cf4538ce5baa663d66471f)
(k 7 11 0x12d123a192312d85cc5ae465c651d174460e0e671d1c93445238fc2429ce384bcc88911719e70117a23eeb23eaf216d74e91f41d1b1c68fbac48e0e8b91f52d3d2dd5ad711f579ae9d968ad1ae9d28abd17a8fc3c4c4c24ecb612f9)))
(br 135
(k 7 11 0x7a97222daefd1c611e6921d4e0fe47bad5b093047592d7e883bf43d8c6eb3ce121e71f23c91b5deaa906bb8dfe11e4fbae1280884c1d1f0ff568914fa3c56b5df21fe919e6a927dea7909d043a76222b57b0975a020d79688744612a9087849112f5fe4b5ae9d7e817a9d4396f2b41c4eb5df221c91bf46b88f35e4635dfea92626baddea83)
(br 140
(k 7 11 0x7716df24051f799237eae423f237e871b04539c72379c2448dfa42491bf5c6ff07723e9b6084db04a98887fa2249d2c4096c889e67fdcc53c8dfa41c34a9c91b8c71cb4932471f84bac445098ba16718b925a48e8aaf7c923247177e8c742c7c9c688c5c8bc1dd648c6797a88cac3ae7216eaf91b8dfe83)
(k 6 9 0xd26b8d720eb960be44ad1f758e341d1f5cbf4719d63adae4b47e9d71114e6baf656484c72765ebf60e29e3f0921247d097e90950d1f35d52f5)))))))
(br 113
(br 132
(br 144
(k 6 9 0x2e53e9729c9187fa3675a7d2eaf1824b89dbfe46b715e8893f25d235baac5495a4ed4e4fc4ddfe9748d6e3cc4463e28f1124daeeb40556c9)
(k 7 12 0x8cabc9689757b143e4f33ad5a538792a4911269d55b249ba32808c923f2d7c8ab42c2ae3f237e825a56a5e3e4dcb74507b5290e7f12efd055c763e9da45f6b712d5697223ac95387fc655e0f64b92d7cb24808418b74d7f9fb190fd5363e9393b42cf99684b69a9da5cc18ebed6f67))
(br 126
(br 92
(k 7 10 0x11947c87c4447e32465117da6c5e83ed9e7988a7c1ad1f9188fa5e324449f1122459e9b7dadc2de0683a3e5453d9192339435a7c9dc0448cd6838cabc2331f79835939a3cb6161164b9844b85d83d449da070116eaca263a12767c045791635d523acf33d0f28fa26223ed07445190611e52e579231f22235c8457a2249cd61d6972bc918fcf646ab)
(k 7 10 0x4bb3c4454233c9f9188327e32af13e2854e23a4ebac1a63a4eb5c93a3e91849e0f598e92390a45561214660e47df223223e7983d6646ab57af48f8ff2bcfb4b61635c4ad1f4b93d4ac832ae46af888679e4911129199efb2068f89b7da5e3a08327d0a4dbfc2d8d63fd3640d1f558959acab91abe32b7))
(br 128
(k 7 10 0x26c88a7c3949181a22ab222a087fc84e58cabc2bdca22e90a3b03488e51fe4ba9a858c88ec0c85232e57dadc8194e23a9b5b93d4755e87867a948c86bcf6221e5198eaddf6c10da13b9ea9ab74286baad3ac9)
(br 124
(k 7 11 0x119055af4af4ed141deab0d755b253b390a1bacd71d66ba75562acd75e8d75b97228483a16d71cd5f2d057d1622106af16e4bb5e5a27aa12bc419aeb7918a72bc4f437d155e751d6833ce3233c419226baddf6c1)
(br 136
(k 7 11 0x8cd1455cb4878ab9da3a1394852da3aadd624275abc3ae5a90aae0eef23a5c8a116e67a5cab579ae33c8cabcab75c0c15260d163227c60a9e1e12e72add92ff0b74d834adcb9428ab4e875cf44b5aec50cf35eba2ac33b3e5ab9236294d79e8d796add522a4418a54b936cf172528856b8368f244c7418e66d74dadd82fb)
(k 6 9 0x819397dadc40df63fc55c0c81bee82b904dc0d563fd035bb245c8b90af8ebbe162e4af83850adcb90a15bb25ff210b73063a23b0b23b03578f341c12ec9175564ed1d5bc0c9691d5bbed7319))))))
(br 85
(br 103
(br 99
(k 7 11 0x20e4b426e561ce3f1d85bc4444e785c04838738f91f91849c7dd6fd3d42752170a3e3d60f0310126681c6481ce63a274759eafd1d72d889011d6fd08fbadfb111fa1e27e9ce3e1e4a9888a9738fd81c74789113cbd6b2fb)
(k 7 9 0x26d1944447e068092d0d6797ac84739f226dea91111818514eb117daa43d48cc0d1e48e6e2070119c91a463e15f2308fa3c0e0e23e9723e88cdc48c1c3d5038e8678f899a5e23677dbf47a91f7e901122f98d8fd23ef185872a42a3abe063c4fd40c8b1115c9112cf1d70aa48d86340e3e3d4aca73038ea45f6b7))
(br 128
(br 99
(k 6 12 0x1cb1124e0b3c75e2731e2938f8fd8888ea6dcf0b11d424e63f622425cefb1ce49deaf31fa5291f26c4ebbc99bee9a23aef38470bf60f03)
(k 7 11 0x1e6f540d1111f378fb889332231b23ef340cd697212729faaf0f32bd0339eb27c89b2368fa3aefa0a4450d4e23b0b40dde7d91b6b95e1129b2666b0c63f666fb26ea19123f63e779f7034b8af3d51f23e47de227f1d73c2c8ea3e73bec8e91d4b88fbf5130348adc40d3b778f34588ea6c79b5cf21f69340c9784849cec8fa5de226d0935d3ac9))
(br 133
(br 99
(br 144
(k 5 9 0x4ad311e27e9d71f1fad71caef0fd50a23070ef528e535e0e931ca142731e2a51fa6945922a7)
(k 7 10 0x41c891d69d96c441132d88a32e513f8892d98bf4294eb2265a4b6620c33114eeb23e98a263af1119539ae11d9ca62fd0938ebc63e39436c4498bc5de14c3f63a729ae9383d2c474779d69d0eb4e8796bcb6224b496c7441dc3197292b35c48d194b5d71f12d23f1d44bee124d4738938fc748fa0f2d7892d3ed070a73391d4e5313a92d6bc7dfb59))
(br 100
(k 6 9 0x7cb5d210d74994f0912696bc45c8a752b943e4f19e872a263a910a535e5a4c507294eb8ea7a1d73d3aaa4223331e298c753629e123bd1f41c8399dd614249ce52d425ae9d)
(br 91
(k 6 10 0xa70e55cbbc7891d729fa24e12fb0fd968f949b5c7d872bbc8ea5a7ebed7252891c4484bec24d12fd6baa47788fbf4ef9191f1aef949abc425f6778ef818f11e3093e54e1f70923af123e81bf51291)
(k 7 10 0xeb3be43111ce57c248ea9a8390391b948886baa4f9968d7849097291f41c8fa22fb25a88b5dfa890a735cfb848fb247077e8eb78911212789fb231d67ca4d5e1f3232252244435dfa889c3391c319091384d791a22f923e47d316bc253abd))))
(br 143
(br 78
(k 7 15 0x7c912124938e225ddf0f3f4bef521e19dfa1f6fd1233e4f244c3ce6e10ea8720684a0e7c9237eabc449f284bac4b5f27ea12d70fdac8ef40c91bf6724e4f13f5237c8f184a441f63ae22f599926819111ee46c720e878969e2eb245f23ae2224e12c9)
(k 7 13 0x759f27535c35df2b70ea8e9ae4247d884d75d71164aa40e788a6cd775b1c848d77e90903cd65e66bbf57a3f5095b88ebc59225a8ebc43c9af091113984dc74f2849aefd63884a1c8ea229b10eb722284ae47ebcc849fa24d8e3f56ed7548f13e51d09caf481adcf2fd29a31cb78e891addfa14cb75ec2522891fa48e123c5096488da0e7ca12c948891bc44edd623af191c2491bf58ea7))
(k 7 12 0x4647ccac7a9e27e9f28c8f9465c307111449f28cbec709f245dfad7081b86323ee2241cfb1f7117ab1c819e21f6eb35c9b7c8eb136fb88b247c8e7789ea1ea9d8890f4648ca74b77e8c91e27ab1e0e3ac4e9f21eb237884eaf5e70f3f67aa7)))))
(br 117
(br 103
(br 125
(k 6 9 0x96af4b987be49cbf43f57a56863bc5531d0c13a95a40ce75cc642a582119969fa975c84fbf57b11)
(k 7 11 0x39d0f0fd4989d305e7191e27a8ad0e7859fe9b15e4d8e6a78cd0c07b79a9de20c12bde3197f9ea1071743d197c85c95f197ecdc4660617a5c94f0f7a834c8c831425797aff788385071713541c3c2bd83197c8a726c4b5724e57a15f1926d828388cac2e52e18a60bcd4e15a97232465ce18a9778a9ce6464f139d261e71939c7e8f385bc5371f))
(br 83
(k 7 11 0x212bd919ec4257af30bd1e691b16127e9528d0733ce1e054c4582629ee463048724c9f091bf58a60bce32a10bd0c14397a73858732bc314e6bd7f87b0c7314f6752641e9093a93ebd91884c7462bfc9c8ad474b70b498c109ec6542c52121f2731a63ebd79bc421e85c75e21268faa62212639c763227424e3f1d8489ec6509798f53c48fc257a13b1915227af38cbc58ae7)
(k 7 12 0x4250b1e2c11030ee9ec7cfb1e68bbc552c527c789ce47d260f3789f70962873a471f42c79b1421e223f50962a0c858833250e42dce9b2228c8f14658a49507466163c44de1288b248eb9e3e935487392d47ce778c2d5ac70445f2834e89b0de3bd1943a0c17b1f41de273a4e1620e7fc6491a32fd20e48441c65fe24c8385bc443a4621649a0e3218d2324685a0c9378c258aaf)))
(br 121
(br 83
(k 7 12 0x25cf128446487be53a117197889d22dfa39e12bd09d8ca0248d197e8a9465e248e12c507f9ae7aa129d10f8fc74399aebd4b87a9ed0b23b012170973887bd487be51950b04859ca7c8f1276023149339e12c9)
(k 7 10 0x1f6bd40484b1484884bc58a2028ebec62a028fbc5829b0ff2167fa6de211d78a6c26dea78a02a5608f13e47ebfc4fbd57a1f6c12028c9fa970f58e9fa47ca90978fb0445bf63207980c85ce9b5cb3c808fb8484e98a8f18a83119233096299e3bc64b5e16935483c66252c2ccf04b94b0973c055ac7))
(br 125
(br 91
(br 73
(k 6 8 0x1191933125af933d36850f5384d7888873846b90f0b9888ebfc8eb859ea923e3e84b66711475ae133338da8307f99e660c618ccf338e9e43c8799d9013196d36c1)
(br 65
(k 7 9 0x11d1c31909b35d831122296a3a17a81d1e47091038c87ea1260c0e3a09b21512fd08ccce3ac188c04384ff8c84dcb5038e84dcb4fd14a0db334db0622cf2323c4fd4257a738c118339136fd426222949b1371d17ad717a43c265b0b)
(k 7 12 0x18d0320288a12c525a2f6470b0c7298fd2464681b3c0c6970afcf622c19989991d81a5d0b3a8609fb1126681c748ec2c808849b4fd20264a147ea1291318fd42436922f90da488f2649c31d81c7d124748ea3e6311d8fa229690146431c4583332228e8968d760c4460c76663863f03628428da7e922630758c8631e63a88ccd9e9b)))
(k 7 11 0x40426a96c257ac510142d8208724e22a962a6c475262231d4d84b51d7884d926a988a02a560878bfc43d3e0e6797ebd57a1117e9829f1527ea2c888fd43880c7426c644ccfd41c452e73a6d72cf1096293926d9e39d0b23acf10e21d8a8354878a124dc2ccf109475ce67c055ac7))
(br 129
(k 7 12 0x73c0473b144189dc75de1f30f6b8833bcd7808ef35d8ab70a50e173abcb723e561f4c528496a76e783b3c6396e2ddae31cb72bc848cf2ddc2579fe85a0e321aeb76493708eb155f0773a4c23ab78f98a314ff1bc9315ac70fd3952e858834998ab78c84ec0449b944e842922895bbe592495190af2a622c525690a7e52c05ce9b)
(br 73
(k 7 12 0x7e9f2d71fe7c8ff3e4ef2d8de3bc839deaf41c64294d7779f2c90c153853a6ca52be3e31caf8388f10947632a71314251d5391d276a563c7cef2d8af37877a0eaf41bc4465fe988c1394f18ea122b483abcc743898a3af123b014c9c2e7)
(k 6 8 0xe531c5cb045b98a2dc5babd9e8305bb95de2ddf2c90cf6392d47d6e3be6633c6f39896adc5b99eaf41bc43c58a5b99e294cf6392d262f142467c850619eaf2e4e6e7)))))))))
(br 144
(br 53
(br 113
(br 145
(k 6 12 0x27c3fceb4fa347eaac798eb2bdfa27b3b2bdfe972122bdfa758a113ebd2bdfe831e612ee57f80eeb34696ea92645b8ee9f2aca39314aeaea7a5dfab903f65a88ae55641c55bf55eef)
(br 140
(k 7 9 0x5c9defd4042148494d9da5e03170b7192b91aeb54d93b424eb5785a95f0155c2c0979dc0493ab29dbf5720ab25d72fd0979dc05ae11a55b0492906a92e612f3041d5f0b40e8e282a2a9a41d9c29b034bd1e560a98495f4d0a926c26602b3469425b0c1808fd11b4d5ca5e76ff)
(k 7 11 0x779e6fd206799073bdfaab13e41ceb5d8ff4c4809fe975b9093bd0140c6bc1d5640d073ac5d8975bbfe82c910d0c542e8e9da87097586bc348bc25e61e6972ac426568313e27c8d55833e8f034bae5fa3f45092eaf13657846c2d035caaddf2d)))
(br 121
(br 128
(k 7 12 0x64ae414e7fb255a10b593fc53cec47d5653b24e75c8a8a76b935d6a9708b2764ee3e970852354e4ad36e75c88fa4453ae56acf11a25d0a2768d1368573849bfc4dbc55a1fe791b4851163c90d42b9c7f88b215aef14c84b8854dae48190ad75aacc4ed726b825e774510909759bfd1b4d276939af3d8c88faac7a89926a8d5cacc8ea9dcec1)
(br 83
(br 132
(k 5 9 0x25c8692b7aa34569511a4934688d4288d2157b19060c2e86e7246499cec9)
(k 7 12 0x17af13d42cd421a57a70c6425625e76d723e91bac324979d9421a57aff05ea76974c87fa77514687fa35162d4919fe9720d0ab98cbf46484296ae18c91d17b313ade2385cf0b2363063e4756a17a49ab2d73ace13fe321433164875a847088d2b28522cd22157225cc121532bd182f59184650ab9474f50975c966e117a11a915cbadcf0d))
(k 7 11 0x3bc97c3425cc1559031c251dd656daf0d59c7c638d70b9548f148cc484b05570b22e2d47a8e2434f55c8ff92a35661326f2ac649570d8faec8582a6b719142f51ce9b054a36325a9ceb95983acb98c9fe9727c26434a85fe2d4e75caccab92e21ab973a6e5606f4d89b5cc64f10e25ca5c12eb986b9e3ecf)))
(br 129
(br 85
(k 6 9 0x2cc3859f2b21270c1c19f078e899244837091f5cbf44949692246ae59ef5083b263a7a82463a46b044dad44d88d59ae5cf0120e8a8b9474e1858b52e426592af30602ef)
(k 7 11 0x5cbad1f15a5aa4c568e110692907276973addea949b1c4b992569015a875b24ad2d5ae9b062b2522256b93bd2e18aef508751eccf19e739929107b628c567a8506324e70de73b1464c04122e783b3d162d46287b80b2462864c5602e74d8ff1de8ca5c25ddeb520e7589777b24122c583b9d26af07fc643fd2f23132e7628831cf254982e4a991a34b528438532e7679190af4988cabd321333b4db9e02b3))
(br 89
(br 117
(k 6 10 0x1478fa4c9786f3162e0c52cb2749d6d2b05da9d1a4bcedff19092ab69daecc58b91b4ac126ad628995dcedfef108d2658a11b0708da3c7c83a227fcad4ee7)
(br 145
(k 7 10 0xcf314a735c848cf83bf413f5b2e51a20eada6446ae59e11a4bd6d8a12b42c350910a46c6ca385daf6530753bd45792b45a362662a1e2990b94f86953a357610956952972128d2a23d6b699628a913d56de299106a113ba7a561fa70a1319434f5ada359eff)
(k 6 8 0xf51364690d4cc045599e18a70abdcf0718a67a0229ccf3145693b3d533017884cb1451d1a4cc05ceff27625dfe7a87a8998ec042a58a2b49980bfde31b)))
(br 117
(br 145
(k 5 7 0x67a5c57b9c5792e4fb5c42d5eef1ae3f5091fa84d7c1a67aff9590b11ab9305dea7)
(k 7 11 0x3daec4254e57b15ff2b42c3fd5a1fead2e5364f850a3273992c5579073c48fa0ec90af7fa0d763c42beff958bd83b9d4f332129d864aed3e3f59e0c12f60ea773873a6caf11f51de259dcea785d0c192c75495a578a58e713ec999abe0e217193c48590742d5241d0b56b25ae192af7782b676ff42c267077f94b85bc460b9d4e93))
(br 93
(k 7 12 0x20eff1018d8cf20c26491579eaab83d0c23eab809018b895b25fe0af64bfc7a9fe831117aaae0f330d711aa77a8459324291a869ea95a9cd77f85ea7caf0c95787eabcf52349155846bd53f5b2126b9fe234a97a87ea455e8315e7888d7aa9e0f23)
(k 7 13 0x3d4cf1de9303ea5c77a64915788b94f4335d1f3be767a8ef3d477c7527010a123491838f53bd4f230c97e9ce4c4cf7893110177b066645c424e72b11a305222a4913050e2f4871deaf41883982e7192fd23a41ccf57bc496bbce743048a9d077392d7e93141de333057d1c84d5e5678848abddf23558f12d447c8d916a7789df311e277c54738a96395e3bcc755c1c8c9fe14f0173b05270b)))))))
(br 67
(br 113
(br 135
(k 6 8 0x2e475a7c4457221aa1608ff5ea9c469421473cc457a244a12a5922f511223035caac44612425e6132bd153117fa02bb)
(br 100
(k 6 9 0xff2e484ab4a720216c286767b2669b27695a5dfeb71323fd06212a9404f31313147d9dbfee6bb1de81a02425e6ab)
(k 7 10 0x1cb071525c8ef50c0d0d3f420c9b5495a3f5724244daa435d317eae43ae1a84ab5561fa3f5d6831075791175bbd432d0bb5493e2dc75aed362e47faecbd538af1feb9a9c2bd6eef508a11269b29cbb0ff50abc7e92b7faa5061764250160a3460a84869faa955880adc47d72f325618a7527cd79dbfd2f19)))
(br 121
(k 7 11 0x3aad456b1c77931206305434720630543593aaac0f23aa6d6a2b58e26cef17260c7c7ab5d57011828f8c9778a5638ab10d55b24c16ba4c2b4b92d50623e425ceb94db3c788c93c50f54941131306af430f116a64c35018fdcd36bb10622c838795621b31295ce3c4ab5d91f21239e1b3110d0db0145a9592192a521acf23e50b956a404989eb0f0e7809b45a90647d5647d4387c3582a7)
(br 129
(k 6 10 0x26c759c2ef0833bd562b4b92d537011164042d4b94b616ef558ad32477ad4b90b96496b014d9fc324d72b53650c46616d741d0639e022ac4ed2eb71c2b5202c977a4c3b85e96757cad06cf)
(br 117
(br 83
(k 6 10 0x3047320c93859ff1905ea84e6424c141c3c17a8b2be1620c5ecadfef1046c64a99e92b50e1a2566d609353fd7ae7)
(k 7 12 0x1762ad27070ad2ee3e9b2169d849aae6642e86d703fd5a64a6cab2987717662a16d739888b247715664864aacbe3bc1c41d0b55992d749d6c5d92624c49aacbb83854a4cbb216ab6b9432167fccc4250b8fa4d37251761117faeccf9590b6b8af10d57a4c235564c88cbfc9356888c3552bb83a0c156c7858c949885abd8aef))
(br 133
(k 7 10 0x3c4839823054eab0fd404f13bd3614c80a6c80b5c348e748a9d57330f153850bbc50b5c508f152a9d56731821ec6d29d6a15eb74444456a60a9d5621e8cbfc96bf42bdfef15da0c29dfa80841cc4295caef968ff3be3214a98c7c5390649d570714a98bbde221aa7182aec05ce93)
(k 6 9 0x60a623054e6b8ad192a739bfd43111838bd1e2f5445fe831013d5363f5016b8ab1ae988ab7aa0e0e0b972d2c2a5ae72bc42bd4e83b25ff33))))))
(br 60
(br 113
(br 128
(k 6 10 0xaf22f3b40c2767fa3a9b288f3476b2b509b24d6a1669b25d723fd321e6fdacc64132ff4fa070f09f26d7622a9b276975b93b40d56c9)
(br 126
(k 7 12 0x27d72b304d93f375995e54973190bd4ed6e26566a1166578ff2bd2623b2b4ed3e3fd1d3cc4766f3b4dad433d5e3fc7f93f3b136f35989b02fa6e6e77ced6e2dc9f0d2f30f38fb3d72970fa28450a464e8ea122cdd624ca12a4b72f448ad5ae3cc4b9f4d711926d64918b347cd79bc4572ab)
(br 119
(k 5 6 0xfb1d2dcb909b6096e2855e2dc9f11a8f8973eaad7311)
(k 7 10 0x9e893d044d57a96d1e0e43d111570b48e1a2acb324486aa43265ab919e4f95664ab612eb0ab8589192e24751465668eb5e1a1aeab0f6bb15ab32e612f309727e1e2dca9649355555d1731d2b6125551d2b425e76498b32dd433d72825e1e8ccf479d048c8a113ebd8784b9233d91a835b19287c94a096e13323506a216f238593f5045799f478ca0e1aff))))
(br 93
(br 128
(k 5 7 0x132ff18283c2c2d48d59bcc4adfe8591f79d743ce3e35e761ff0f7ac6c489362bd32ad)
(k 7 12 0x2cd2b13659c7c49b5c85883498a3acd3e4454324c88a0d57071324352b325194d90f2572315a2bc932f5c319598b5465ae1928ca0d2383bfc8b87f8ad2f4b984c6448e8e2658f0d598b93850d43e3ef3077759ae3ac8385831e561a632b335dfe1232308385bac5ebfe0ef10b9598830d74c9532313254bfde202facc834c87746aa42e5669f8785f12246ae421aa91734383a0c4c92354b5d56f5))
(br 73
(br 89
(k 7 9 0x3fc9b0d786c7c23a9b5a89b3fd330123e3866e4dd3b8088313b70cdc5a9cf01a38831ae70cdc9dc052f031fe23b374b90d41e8e25c83d1e2a3cc6b84de830d79a5c848e22a5099290d4266f478fbac9b8f1629093c4f5394ac9ea70bce3e3fe031b)
(br 119
(k 6 9 0x4045595e62bac26ceb12f3b578d73856e23b1555c0c5abcc5a96e16a70a0d5e0fa7095e6b9b464bad570b)
(k 7 12 0x1570b07d578a155bac7984c9c3078583263ea9759dc30460aac474f5385562ad5f0781870abe163fc5e98b032170775a0c7aa024044ed6e639ed153061647c26ee75796f153060626ec1798c71c4325563b9ce63c946390d50515558c539d5f3775a6c305367f8979d8c1798c72bcab156bd45497b15d63ad0715e509531909957952c9096bf60e2f4c775aae16d7)))
(br 103
(br 89
(k 7 15 0x1033cd1f15b4cbd4799e226dfe2e5eb2b16a3fd1a257594cc04509323d53e3d5563fc73bd50745839e768ec04284992e50173a46f51063d4a92851646536ff95895a028d284384ff41a0299819371433d13250bd4b911d424ff9b90973a6de6552028388b20dfe1424c91a45bd64622c3f932f52e49b79855a34a11ea18e8370a6607471e6ad09b799e280907405ff1b)
(k 7 11 0x8d245725088d29aacad9167712286942142ab1c25c9ea579ff2b819093d4ff798ab07fa5e1aad0bd315ea7fa844f8a139c48cff62a5d5e25cc74255b2b75a0c18e5bbc480b9e160c725e3e474ff9bccc39e17437588f95973ae5e69b))
(br 98
(k 7 10 0x39c73c2c419de6badc5686ba44a124685a2c3fce71af0b3da0d5eeb0e73d8ff6b8eb569030c6eb20639e167b578f11c223a70c55cf035ba6c1bce710656bfcb71fe3fd017a9c23fdd68d4b8b71e2ff14781b9d363ac56e46f528e386067a91d80b9c808ae15c7ba38f5adbfd32b3)
(br 63
(k 7 10 0x3cc4fbac42c60bcd6a0b53dc2d8e9b266406060c785c0c182f580bcdde40c70c542e4e183c2ca3a66a19de4dcb93262aeb418c71721df1163bac79b042e52e1e6f560c0432607154daac2b434a85d63fc5abcc4dc0e02b3)
(k 7 11 0xd726c3bd5625d064bc3252f1739d370306ba0d3e35d562d536f311a27c9b5a89b568f547493a3a7ad1c79d648cbfd32b315e2b5161e6d73bc8d22cad15935cef48a85561ae50adc50abd062dc5b9ce31c8c9e2b7a69ec779e22dcb573c545697224aab63bad370b)))))))
(br 46
(br 73
(br 84
(k 7 12 0x3ac3fc7f9e64a43b94ef39bbae1a0ef1d5af3b3cdfaa1085bbdc224453a0ee126dfab51e635dfe47cef858bb3ad0b83bc431dd66b8868eac74d875c1cfd40c35e1af359aac86a3e3ae0e0ff4d8ff59bac59c0c59936f39b88499e70bac86bcd4ee7)
(br 140
(k 6 9 0x4ecf32f41570960a348595e1a5fe42d033cdc2b51fe6b9d642dc21d685a0d5e081a173d70964819fe33de6695aab41f46915a79bac9d9e678b5d160d2ff5a982a1)
(br 132
(k 5 9 0xad059798e33ad03aa8ca911828d14a3ad5b2d0771d685a0c85a9d82e7)
(br 148
(k 6 11 0x26eeb3d481836bd60e4348fc0d073d4ef968569b47985ebae0e2be0691081a45d679b066eab041ce348c9c2cc7602b523614a75c7cef8588dbd42f6aaeb83bc4868e181a1647c83cddd641e36e7)
(k 7 10 0x1e2a12067ead43be224760e476064b4e73c61629c40dce78a4602ab1fa83a063c602cf25a304b3739e2435423f56af314139c4d906f14887e9e28b216a0a454224488915a0aac81881a16af7e9273fe02b510185bc4182eb418af202b54d8f35390359b9cb339)))))
(br 77
(br 115
(k 6 11 0x2cc50952495015a8af5cc2c54892c2d033cd015a8a1c2d035c9fc5994a3c4eb40d423fd0354b1438452c061650c83315d6234c92d5e6a71d650e165980f48d4288d48ae5e6cf)
(br 85
(k 7 10 0xb5244639154c56a54857bc45793d758bec948c2c11a676087d5a95214240e8240d92913ab8c2be1631d1a1ea8fc04fd3c522cf1ea23eb54687e9d679c7c305e68dbd522a7117649177891738c719df0b968ef8885c9231b7a8a731c88a2f332cc779fae30c13267af38f845522c925ab52028ab1e067f)
(br 100
(k 6 11 0x2528b9bce61ee661df2914b1741c2c2462b031fe0e59dbfe6210a48bfe2ae30f629d4af315e3f9c60fa42abd8a42d173cd76eb)
(k 7 10 0x1173cc53ae46299ead14e1013cd72c167875a14c162a341bcef20d37718ff206f5152fd62860bcc79bd59ea11c68190b206d747423ae39bcee0240d1714b3dc2dfa404464eb0b1c2a726259aec929174ee6e8cb8dfe059809fc7f9aee3166bb182a779ad418aeb8b91b808c5152bb166cf7f8b32022a5fecf202bb798bb33c67b1c6291f4059e244a1142833aade16f1))))
(br 69
(br 83
(k 7 12 0xad1e6a50d2bd09e9a57a3ad5b19075d0c75b147ea02b39d8eb1d723888f318b237aa3420e77a962212243582a57a97aab0a58591d3d53d2f483b15d63d42a5ff2b13b7fa0e1528ca1656eb599014acbd1c252acde6e70ab8697a7793b33cbd7f9297a8ab7e87a95f758a97fc34fd79a84488a1559c63fd0921a56a7b31295e6c9)
(br 113
(k 6 8 0xd2ff59992a91765797a64a7c6b9375995ea110949d2249c81cdc54891609295ec1dd62855e43ca9c1d0b10b5ebcdaeab)
(k 7 12 0xa52b455c0c5b8324bd75a0d561deab1aea93ac2c5295a39d03182f535d57010e752864a94a157852b249da8441ade06c5103508ee1d69f0f548aac799d6859035b90362a947f8c71e67fcddd6a141b3c5595a23483122578917aaae0e152ab6baec0d3013142ace71ca8d2c88090d72a34f134b3d4a3c4af0d2ff11af5508bb1e23f55e708e1284f17fb3d52b3)))
(br 72
(br 93
(k 6 8 0x27c4f95e48cbeab16a2b457ae556d716a6487ec7c7eaf4af55b8c75a465a87e9e71f12360bd5563f4f364a9c3d5821077eb24184cf83bc55e83)
(k 7 12 0x73c2d82a7050b3d5e194c1284678c746a0d4eeb15a20d422f4a14f8851e633d06a1538cf57b8c3bd72284a9324b9142d7142ef859030f579a06ef1078590b75a0cfe2e4ad142739237a9431828495f2b81a0d9e1fb1f2f420dfa77abc679d66088357a1303285c60b2730eb504e679c7c799faa10e6418b9425d63acc179b9c9191b4258e6088da4679c351f5cbd54eab))
(br 70
(br 93
(k 6 8 0x59b84598fd3cceeb90c93e880982b341d729f1721073fae5c63acf541aac87a463fceb3d4d23cc4fcdaab1e6c9094bae123ce370f1fa9ea1a7ac8d72a7)
(k 7 11 0x1c69f01650a54ae4f62229dae5c62a4c531c8375a9c9590179903406760fb1914e697f850b3cc50d2a77a83cd6aa770880a36cf1c667a7c959e64043ce76fd5a8f58da9d721e6b907996c7b6787b71bfce15485693ee31ce2a5e6a775acc569721f481ae5de42d0659848d034acbeb91e2808fd5c9c27aacc849c27a9d683678549013fae44f884a0d82eb718404fd5c8fd70ad54eab))
(k 7 12 0x1596299e71abc759e64acd73046bb8c60bccf6a716e678f33d4fd53acc1fae342dae3cc42adcb37f860aacf331442b3dea166850f553b05d619eab1fee3192539c6246f52958a3159eeb57a0c2be561fa7a99f23558d71cd0133de62843bd56af7185099ec11c6af758b50d73da9ccf18a1e6d753acc41884992732896635d09258ff16a64b5cf6e310164aec38d06779192848c952e753bad0a9f))))))
(br 83
(br 121
(k 7 11 0x6491d73b948e91f528a52f66275bc4528bd7584c93eb9295ca294eb7084c922ab20c8f91f59a35eb0f1e264898966b935c8fbae32fd0c1758bd8c8f5246eb468c111abd0a54889960bd448982935591d5a8f5384418e6b91725aa944ad1620d725ebadce4c5930d1d624cbd8c8935586790d26aa3bd5d70f1d6a38b349c649d9ea5ec8d1a1d68d3041d4a545875c350a3ac8522d1ab310d42af5ce2959309)
(br 117
(k 7 11 0x2448b1c68d20c48936459422468b468528f5468c14cc8d06cf11d17a7ad1d114ee1e22c731095e9828391a7c8c90742de29311a0a191a16c14191b4244cb04fe1095e9728d10d349eaa50d2a14590924ca10f1399271f0c191bd522ab05ecdd1621a4357a8523a86a44e650c5ec1c1d484a349921aa5a1c2c60c8d0643d2b22c2661a41d0f5ea14429168d59886a3b071c260c2d26e7)
(k 7 13 0x60bd47e9de28484a449eb05eb2314a2dc12deae74291a43c215eae7459073f44c91a4ad0a2147512b94a7a690d28d45bd64648cab1234a5eaf18dacc7e8f12ac20cab1b52246c8deabb10715e48c8dfae311a4d91d2346d5592629a6d2f5271271d788cf20ec91564d95ef108d718a155c8dfb0b)))
(br 113
(br 85
(k 6 9 0x5c9361266d84a1a15e8b24c9b7eaa47e8af77a843f43066f097584ddd709166fd5ca344695a79a1a093a3a6eeb40e1248dfa91)
(k 7 13 0x9b126af17a5ca7c1d67f8ff5caec7fadc758f35cacd523fcb91665cbad3e1fe798ff5bb04b94da342a56e10ab74d8853ad3ec903bacd722bd221fa85abd262bce53cc4193b9b972fd4f8f340c436828ca6eff1fe858b723b379d8d779bf536b513e678759d55e18272bfc5ea76fd9b9dea1))
(br 93
(br 92
(k 6 9 0x911668d11a4fc1c6490623566ff11a2349b27d6a41d92122d755bf420cb346956f507aa356611946a6e3ef3)
(k 7 11 0x26c918b626cd737a444d9ae1a47d59a64b52ac384ff598799ff194da3485849abe0e4acd745c57c1dfa1224cb5c88cac859270775893132bd09183abdfe45cff2ac305330f0ab4888d548c1182d74cc8dea831074983fde27a9e68b16620e0e930da9b5483d5aeab2d4c90932bd5af1488499e6839dc7f90775a0c3acf33fcd2b31ea325e653cb37fa6d1b25))
(br 73
(k 7 11 0xa1c0d0b1d685c1c42cf3a190b3cce71cecf0ee63a6e3e39ceb15f0b8382acf139e3eeb15b031528fbcd67251071fe8326c849fa7facdd616e77070bad5e1eb2955a0c8a9822add69b0eb3fe723fd0921aeb16ae1a395ab3818182ab8699e8326c7fa1215975c363e1c30d94acde7372167590b5a841c0d0b5790b5b82be2b03075a858e5bc2d56ef)
(br 103
(k 7 12 0xe7103738a52866eeb57870a13033d473abc246f575cdd56831fe2ae3e1feeb9b8fd42e86234f179a6c22c5ca15ea1525a9427b20c8c9e287a2dfe4ac55a342bcff95956830f53fe5614a83838fd13252942ff9ba2e461fef18d8b90ff424a3bd51aa52843f50a99818993d41ce854c87fa3552b90a93b90a277373f92b4188d3c49bb9d16a50ff78a6de6b3)
(k 7 12 0x11621aa141abc2448d22d7277850b5d06ab0b7458ef558c93c536106ab2ccc915626eab59a2dd607299275a8450a0ddeab0379e6a51ed6a1731f31d569b859fc5283bd22c91eaa157864886a4685508a1c2d160e781a467b07b50ccc51daf0b41abdd63fc1fa7fb5d0678c2c1fe7b2dd4215eeb64c0d363fc759ea8d0af3d6467fbc4548eb4cb9d66c5))))))))))
(br 67
(br 158
(br 125
(br 93
(k 7 11 0x4443d61e8aa3288b3c87a2a4fd338c899aa4648f29d8897c2f42d526ff938f91f32d3d61e1dd2d13a5aaf632232ff8a8e309d71cbc5a93f5493a4fcce235b1338c90d13b191ff155e90f2332f1c30b96896c3dea2ac22536b513f448794fdd6a925e54d3f4ae8e9d88a0c2d64e22ab52762301)
(br 91
(k 7 11 0x222a5232cf3e5150a91e442cb62240d338c94f51e2a5f1164650b4547ca2b274cd264cc3b1ddc75b06340d334498a1f299c651145526ef0c6999274553371852b8c5acce221225ab8444a960624e8aad5270125a309152a9ca0bd99b84f243444c3c81c552220688c051511252c2c709117fb3d6a2324c4a588b8c52c2d5283)
(br 85
(k 7 12 0x3acf3153c4126f98aa447c8e12f8ef449154451941a744ce224a449c2c2574742d0699c45362f4e713f41a671110193a4e6a39de61d7113c63eb510d465155091909b4ec56763c63e13347dd652aa499926b526275a7622c9)
(k 6 11 0x88a0cef54b143be2abd22a42c8abbc445128ac0536b508cbacff54848a0c41922ad1f286a2a8ca229f5e81c4e6eb1353fe1a8aa32126221e53e83111466b64bce14187980a4d6acf))))
(br 113
(br 135
(k 6 8 0x116b91d69f1112f51a50992a71d62032720686bad823cd9244488c0cf32070126a1f622fd5caac6085cc45fa7981e62abd08d5395228aeb193314ec45febb)
(br 140
(k 7 11 0x11540439572f30b76bc0c276722dcbb8abfc3fe5e455039d8ff3ce4e45501156f32722bca18abfc6bc0eae5b1177c897152ab0f9a3abe0609d648b64bcedff4511780855c7c60c5df213a60aade635e07331e6818558f34bae63e2ec5096c6f20c977fbf44e8af6293935d8222e9d3f4938a29fa8d9dbfd76eb)
(k 7 10 0xc17ca03172032706bc7c48c9df3152228a848c5486b05d629f155cc0cfd0f38689b234bd0ab75bbe2242c9899e758975cc45fa16e7ea168315a5291a2b4f222e834eaac6b96e2346ba1572977ccb40eb4ed153913b1588872bfe1a21a911565d93388a74176851769d8bcb4244852762e444a1215fe244b98fc55f213a266857fc5602c9)))
(br 121
(br 93
(k 6 9 0x8cc2d171eb0f12f8ca6c52cab8c8853d61ea71e2324b5868f916a60a5b0d25a8cbf485bc55659c4e9dc3e53a60a9e1f1f)
(br 85
(k 7 9 0x8b394a0a443946bbf5422765a2750d3c41ded73ad3afd8fb243ae161ae77c2e5a2568bc050d73885cfc8cb84eb8189f8a76b834a9dd70d21e3ae32fd10b75bc63eb521646496a330b45d362e63e43d1923e3d61f0d5391f40c87bd5dec1)
(k 7 10 0x304b90fd207194348cc2c81c0536b510d4058212e60c657247d6acf08b8c85ac344e90a5a886a858319a5878c2c4e8a160c65061e30b435ce232b50c175a0c47d195a8f54650d609ec3151a464c1508f964a2e1ea7)))
(br 129
(k 7 10 0x11921692888a330b7787922602b511f49b3c95a3e2330b3ac3859f2b41888a16b577abc6b8ef35d261af0b41849c64808798a8691e4c1498d744ad536b703aae6321ceb99291546456c9460c047aa329288aad460a46028fa18e10e751d069d0e173941a3c04a393639dc30b958304917cae63e21e394c1276332916a609d64ae2b110eb87841c465a0eab9384eb8cc2ddeab)
(br 117
(br 119
(k 6 8 0x64a7451de3150af8bbf42ad8224c835a9931108fd0c835587320d4f0f14e8791914752d07115a92d14a28e8388b0420e22b5558732f4931824994724d7aab14741abde30b)
(br 83
(k 6 9 0x11f23e257112230d7fad425711455fee71f21cc60a4e16f11f23e4e78f83c55b3f8589320c4187320d6b437fc643c516274a38a1a766a7fbc44d5e2b53994b21a3fe324d5f3431117fcad070f)
(k 7 11 0x16a569770b0e743e1a2ee3242d0f92a3c878ab9ff1924a8cd9c7785a0c6784e95a735d84b4f58ba1a32622bb4d91722a86b148b8bd445febb02f66b6739e1ecf41cac5495a5a90f5d89357864a6d5612d558ab649e2f992c7c8788bccd561cd0b43eb632485aac2ee1ef53c64a1fa7ac5c5a9564b5115dc2d06d7)))
(br 133
(br 73
(k 6 9 0x3f49888f9aeab7c8bd22ab577cb42d5fe454b577870d5c6b9c31509d55ccdf3190b57fb9c2d4a798830662a78f9def1)
(k 7 12 0xb539c7fbc4182e780847d226093b0f7c9fa78aac45c96bbd361199fa2f43098be65a7392778cac43d2d7e9f2d755ccc8c83b9ae53be61e1dca7788f11ce7c9fa78a9c284891732d7e8bd284b913b1913a5ccb5f2d72728a872ae4d78788913aad969e2ef559cc5492d3c5823f4f10efa5c452d5a88abe44b5fa77cc47e9dee112d7e85a922bd77b5d562321324eb5e5af925afd21e8cbfc7fbc57683))
(k 7 10 0x41a2afd08364be44e6221fb11649e2ff0c17a846a9dae172f90ad7cbfc3c4c97c9fea7056d4df27fb5ce6222ff16e30622262c18b89d7fbd5070f055992897e8c17a8831ae5baac5c89d98b25f225a8aa62d73c4305722e4a72b4836bbe46b841b066a1063cb0622f587888b5c88d2c888a5c469e44656c93c41e49d4189d538f91e49d6bc3dff33)))))))
(br 151
(br 93
(br 125
(k 7 10 0x2130d0be6796775c647e8fd85a1a2d4f13f63213a8384af47591970a123e50d46441c26b610684b3c6ba12f92121c7678cbaeda19f0d4644d9528338d732d212267193f5095c8fd2667eb850980c7c3f5721e52d4fd6a0f2e34f87fada931d6e31ae9893156d123f5d683548b697d01112679097c9772f9553ba0d3b11)
(br 65
(k 6 9 0x1e25ecac4b5f2e30a92765a88b5c8a92b1ae95ad6220fd8897b2b1fa9cb8e32ff0f94b5113adae29c4c9674e8ff4254ebd95901262fd71c3c2cf2da183ae4a98c3d2d1f275c65ae1f3193c6570b)
(k 7 13 0x7584d9aefd136f93fc6b8ff92bad6a45d1f788212bd44656a72569992529d01a1b5e1e631d642ceb4d9ae932324b4de5383c4eea92b4649e29b1c23e4fd7590d3f5726f8fbcc809f27e8f93f5d614e4ebe501222ff6489caf45393b113ccfd18227c9d88c061ee3)))
(br 113
(k 7 14 0xef25a4b47fce50629cbd2e44e58254adcaf2d88b216799157fa0c6b8d77fa027996eae9985096c5b95e6f12b7fa0dfa2bdd7191365387c96c6b26d6ec90bd3043fcfd50a2d4f0f22231536222bd1114dae59e4e4e54b4fd2223961b3340d6efb)
(br 125
(br 91
(k 7 10 0x80bc452b146798d0316a202cf318fd21444ad48ca22791af2d9988096a8981a6c5a8e142606119968f284a5d8a2f5114b6162a681cb45ea07091c2b52459e8323288a068485095311272968c984ca6da4cc86ce445bf52d396b623288b5dde16a48ab60293)
(k 7 10 0x25dfac50fd88c043ad0162888c04445130b5aa6c8490d40449c255a40d11070c665a88a7c88856c65d6935a89f1114fa0c1c68e935e886a323f6223f612970bd4453e8b10d54a5a47c44c45fa1fa7390af384a6d72cf))
(br 117
(k 7 11 0x19f1919f2503c51957c543f50957b1487a124560688b3d072b18e31c3c553253590930449b1c2d59233d5b254dc7c1127113a4258b254d9153145ac2d0618f1f15b1949b5c7ea228aa164651116a8c89378c2c7889d5ac558eef)
(br 121
(k 7 10 0x85a3212f1942d52d729c4b61a8ca2e21a8cb5c30632a7a590131442632cf212a7958608c150a9e16831de21286b150142dae3c50f21286b9d4e8b06d628f113b196088cc2c8fc056a3c5091ea83212e753880a12f1212e70c1424fd5cc659e9b)
(k 7 10 0x2d4f14cc445823f4ef969e24452d5aa0c3f5ae18ed777860be4305f277a0e321fa465fe80a6c8ca9cef5a8a72530110953c7c98bbde2930b5359de45864aa484ab4929de80ad45a847cf2c91feb5448b549add3703))))))
(br 165
(br 121
(k 7 15 0x84a32c540440c938c8929de419c31921a939487e95b19049a0d530d62841926b58087d96ad70a545bbe16c707fa0d099590f15a5a973197db3c51cf580846470c956b0b1035ac051e1ea80c5c96c2dae40d0125b0b77aac93a5a43dea3d52d7daec9292549d2b848f5109739eb258790f0add5c9a992e787ca42d4c1509ea73cae1a2d46496a60a4c759925acec43475bf58a21aeb33d6a2750d60a8632a7)
(br 129
(br 128
(k 6 10 0x13b8ca5292ad424d6acf1173856ac71ce6490747d26af0e79285a9828fa18f94446b39c8c9c288d1e561eaf98f8386671909d8c86b46c960e4944e9ca60ca5deab)
(k 7 11 0xe183c4441e2f193bc465f226e23250e71cf43136d7929190e18caadde1af2549ca424d6e09d7abbd56156b97c8b91ea3f572ab8bc7c35e52173430b741972d78c8ab8f8304eb4ec65de212425f20eaab26dd7430ab2bdd71f3bc729d613b197cb5e4b0b2325c88b11e2d4d693929110fd385f72d04ec25f7294943fe56838b709d70ad4b97dc6506cf))
(br 125
(br 65
(k 7 10 0x10d19e86af45d99ef54b416ebd87878a12bd4b6172918a2de166785d96e67ccd261764c53567ad43fd7667a757a0e16297649d1c41df294b3c778cf5ac2e5b1928e3156e107a3aa47fa757643d2b678b7232bb858b511a7eaa48c9e40f254db68f2d17a4655b5da766711)
(k 6 8 0x7fb150125a639370b04ec651147d373318a2de3e8088c8ad8fae501679331fe4459eb940576632725690d1af2d3956e5d8ad0ad7c92eb70795484a4da6556aece22d48ca4e8faee0293))
(br 117
(br 65
(k 7 12 0x384a92ee230712b67c3c868bb33e220af95b1495b3e32ff1191925b65711998c71deaf628f507e9f284a365a7aa232b17a7a95196a23075dc5c8c92512d9f8bb3bc668649496c35196b9251314d56a2630d60c6430a2257919445772d838f14644655e2746155cb44e9254c56a4c52560c45df0b)
(br 73
(k 6 10 0x1fb0b6390b39cef1f41c8c92d4660e51d0b21ae78f9c48c8f1324e74345a993111ce5ac2e3e23c384a6ab2ee0f2510d739072171f788a1306321fb1f1fb0715b190a94660e8fc356aa7)
(k 7 9 0x12b3bc435113fe56a722e216f16099245cff42d115aa6c8f8893260e6b8b53054eab11f558ad35c4fcef46935294c2ab8591f41cef1fe3be1688a6c8888bc7d1220f254eaac8587fad61a16b2b8890b8ca9e66530bb9685dc1e66177071925d9371f92894a3e9d315de63)))
(br 133
(br 73
(k 6 12 0xc7176275ae2755aab1ae2ae3e83bf4569827f8c12626b9c32d7cc644e4ad1362bce18fa0f2528683a0df247d077e8fd20e7cb8602b50c127294ad602e709abfe32405198387ec063ef1)
(k 7 10 0x39c7eb14f111f4b5f24c5fa8390112287cc5e2ab14e3f4f96b9171012e94a8894e0e5d94353c609195a9e25093196bbd37331099a9013be523e443d56ef9284eabcff17a57bc46089b5a9114ebe46097a57bbe322aef93f42edf2d72625dc1c223193e4895abbe5a83))
(k 7 10 0x1f3173fc3262f071f27fa6c43511405fea70b77ca2233dea51d118382f52d7cb850912d7c90f4b4b4bc58283bd62e1454ec6484a1a33e32bd1524e9e2f50a92761e1a56a8cc45fe831ea20e024058226c8f35c7aa0df23d47ca221f29d445ea838783d61e3d61a32498ad6232b7f87fbc47fb247fa9c93119678f5888d7222f58b9117fa0e0f33))))))
(br 133
(br 150
(br 149
(k 7 10 0x56a2c20dc6b72bc31c9a2ae99bcd8a304c726641a1a7cad5123c4c131cb54ea6c3e572608b9133548f336b1c84b043bcd720e227cad51242481b1c20cad7cad53aab07cb5c7da3ce6424f115a4ebe506bb)
(br 61
(k 6 9 0x71c7c7d8ab779c70f0a52d58e55bcc5cb945a8a15b879ad450a7556d72ec778ab2ed5321b031822a56e57bbe8e41c75bbe7e83)
(k 7 12 0xa8d9c41c73c96cf3b07f3f452912c740d562ecef38e1f4720e7dcfc3e6322664ebe64a465c6172ab17355aec9fa0e0e1f3251567e9c6b98fd5c55a0e285f67188b26c7d90d47dae71aac79aece23e507266d7156e39287dccd0313651d56e35c93b1e73f11649936444f155d1dde0cf5a9776716a435565d8ef57d1c2bdde83cfd064f)))
(br 140
(k 7 10 0x2af430ab5a9cb3b13b2b47c94375a766b0f16a28641aecad7584195aeb7889d4353572cfc27582788c127551928b52e4609c28d20e67a748399ead72ccc9585590338d1b3b92853a344fdd69d2b66b09)
(br 120
(k 6 9 0x4ac9f9f27594f1f20e7d880c9c57c26561de9d13b012022ad4efd8fcd48f82d9571f7ecc4aa8ab2ecaf2d4426da8d10647d4e2ecaf809de9d9aa9b29)
(k 7 12 0x40414e559764ec7df22ace380cd4306028493340ca172c9440d358f8b598bf415a60c96120f2468b95acd4274ad3c8ab46829cdaab26d6b25808819ca29d6b3f0935a85aae5e68185ac7dd73986b9c9a8b59c879234b580a22127278692924f0d728569e42b4ab399c641a361209155cec5c879235522e55633c7b5ac7dfafb))))
(br 121
(br 135
(k 6 9 0xef1fa3e4e13d53b1f21260972e30b9718b97db3c2858222c8faad921f27ec7c75c652511f75c356aa71670f25695b1e53a778f8f52b72d7d909718f53243e63e86ad54ebb)
(br 143
(k 7 9 0x4b4558ef5a8bb5c94efd0b955c0c2e4ad2d59e12b5ab9d4e15b3f324f107cab522fb5d89d232c11c29386dae95ab5119a68b59fbf557010b59f836ae4c91d6e71ce759aeb59c93f465fa33cb50d75aaac55aee5b0d)
(k 7 12 0xe70a7808ab718ab959017dc9c3ec152cf31672314cf9fb9c9c9ca84b249fa06b50ab8daa931d8b2d95c348099e33ca1aac3955a4edfa53e5afb998968e74b6674f2129994d2745cb3e06314cf96d1c9998a809c616a5ca0c5ca6d9e4254f57958a715b011f2fb1f655bf64f19)))
(br 129
(br 148
(br 85
(k 6 11 0x10d46439d0627ee743d1980cac2f4c9a39199f8e5244b580bec4657a648f52569dc94849c27aa0d3a80c1c13b01878932769fa7632ef20e758eb26d828091972a1a3250784b8c5c8fb466031f)
(k 7 10 0x1192d412b73a74935488fbad6ac70718e34bc6676101359270773abc8f8e783886b9c41c665615319718b911938506b57db3c6b93623293779094352d1824bc65c60be4184736d1c47dc6a523f4d1728090941b3df6b7))
(k 7 10 0x679190ab26e772580b9c969018f89d0fd5cb8c7595e5cb3c9d96a2ad3b018c88cb8c8cc053347e4af92564ac9b9284192d99bec459330b73865b4741cad9e24b3b20e35cb98ca4b3317257884b05565bcadc60ab2d6772524a86cae0311))
(br 125
(br 136
(k 7 13 0xbd87a7f292129c83997671a3484af68a33ceb4c5394fdfb1f27e38cb59ca132b00da83912a941927475d895a0d9e28f2b6282ee8f0f71cb40a9339012ee7e8d2f68a0ceb5464794fdfa2e438c55aed724d0bd2ddc651d9e53c54d1d776d10a54b165b33)
(br 148
(k 6 11 0x8d4896a78c0467a030f1524ecbd789634cce19692d72c6418f2d2ecb71c649aac73a5aad388a50d239c78c7d22ad809070927e72a1219f3f4257a425ea4ac679273f49dce20ce31c7274fe5b0d)
(k 7 11 0x10d12d67c3c42499cb59f192024650116afd67c7c679098f93f49d191224d56a84c7e02e71092a616a83679c72d203278685b84b96a8396b3c5e93354e5abb87899b3cf1147718ad2d4b967cb6324d4f10ad2d603394245b99e24ccf56838972ad5dcb63ef9)))
(br 113
(k 7 10 0x1110809faab88855c4455c35d7272122132d465f212e2e5f3197ec7c404e5939fa1259dc259215733276eb17a12e615cbf6324cc3ad3e649424452e2229f3bd573b96c1c2ae1277a022ec2e5facf212808b9779317eaae230f)
(br 117
(k 7 10 0x14e3be224aca786c9c29e764b43f632cf868f13e478a333b84899aac7ec66224349dc25cf1f23e16a734a54e16a4ba0c2d4e64ad06a76792b07116aa77cd0c835dc3c156c1156bb8890f20c284714b906af19241aec99919a18f1326a6ab9491149420c9357ca51f1e247e122851960a9c86a4a4348d53b15cf07)
(k 6 8 0x8ef1276c919e95a0c78a8625b1199aac445ea18c16aa731d4c2759e59ea6837c8f10468f29d88bd4479ae538f513b2d41be6670f))))))))))
(br 151
(br 53
(br 89
(br 115
(k 7 10 0x3862b013fc848adc55ff2309b3865a4ed278094b1014ec9d3b2ae9b84bcc33e221362849941b862a3149b18ee12e61a31484a2a9b9289db84314e13696aaf11595a6e030322a455fe40e227a91523a56c7e12eb)
(br 90
(k 7 10 0x4e63eb923e2f672136e396b5c7597233d1f70c0c8d853c65275785f20c45507257592d4950319e4953f1570853a3446d9e71a2a9f5cbe426c978c89325cbe3ac709aef3ad8eb35d06538719364b94e8d1515d99e8a9c69f5cbf4709365793b718cf22257a7c938d8cf24e0613e2352e53ae481b8442b5de701)
(br 140
(br 117
(k 5 7 0x71a2aff18224c9d9689f1ae938abe48a98a8fc2425cbe0ee4faed7231506fd)
(k 7 11 0x234e312d454b663be438c4c97b1555cb6454da3858eff1c22f572405ae203394252d4d89b2025eae496b8424c964dc24da0d72e61a1f46d1fe6ba7603394b46293580c26ae202424d2ff142e135d8ef30b920d76628b92be0220cc57f95b4acbb9182ed0127ece95ae5c613250bfc53a02d70de4ba6c5e95113b45cf501469014bae5e6fd))
(k 7 11 0x38dfaaf20679b8492a3eeb12579906f522e3ce1a3ccb98fa5c4e5ea455fe23ef91114253962bd52e24e579aef93d46bbcc7a90a5da2a71bfcb62dc819fe4b5397a8cf84a34da384af29c33ce32ed7223f0953a3479a2a40d8a8fa5dfb23))))
(br 113
(k 7 10 0x49c7dbac8c9f61e67ea02b56ba6c4d8b575880ad488bed722b488ae44e9223edfabd2d5ae9f1524c8c91ff231726bbed161f3172225ebfd063ac3e62eb511737b243b9aefb4d8fb45c7f9d6bd1365c9d6774faec6b9421065cbf42e68e3b92593be440d2667c056aaf1fe48cfd5c87db5caf498d70fb889fab92bd3e50899b04fd2844550ac91f27e91780ad44296a2e50160bed36b7)
(br 93
(k 7 11 0x84bac465f245e021af173fc5bc7e973315e4b5114cdae3ac78cadfe831f24add60f12357aa735dff2302d5c2bd53875c5c1d71737a6ca78fbcc2dcc618cb717a9f99893b84ff17c912e42f4e25ca7e4635cb7419271dde6fb)
(br 77
(k 7 11 0xf914efd14ef119e23a7eb3d7280bec49473ae4c6eb0c735c9731a1627c202634b85ac05f240582b77dccc3e4ee3e48fa02f1639de1255ab1c4651f2172564b5cef75860b5c4056a16d332d50160addf69303e64a809bc93648326571509392badce324b5202e763c0c7d8e2778fb6299225cc55690b4056a39c84a1ac110973ae59e324b50fd2d51a64a5c46e1a84b9d4ef3)
(br 73
(k 7 11 0xff31c3c522a70f9648c178a3eaf0bd305f215ef964b5c778f518246d0d4b9ce915387c8bd4b8a760c64628a760bc425d5256b25aef3097579df0316a25d5e4947ea4aa9638424f12cf1963aa4ad2bdae1e28c89cc550b5ab1ddeeb18a6097a09dc2522ad2122f85f7590948af43f6024650375ad59e20c6798259d2f0109730602ff11142483a29faf515260b5d6efb)
(k 7 12 0xcf1fe18abd6ba7c3d5391cee586a123fe56858a10fd8ca1a84af484bd696a70ad2d59e4545e9ea88b3d3e13e73c547f90373b14849424b93ecf1194fa16d757bac5c96a40ceb5e8972223157ad74f83bdc27a9fe84a5c80a7c709fea15bbec4259e6b9de19e9f07d4053e1a441ae4cf54addf61ceaf8186ba7cc705eae4da638977e9093f6463fcbd789924350973a9de68b))))))
(br 60
(br 89
(br 128
(br 90
(k 5 8 0x4f51ae12bc3b8e737a6c6b88da3a779d89b3ec3e8e1475371b88871c6d5e9f0acc753646d5e93)
(k 7 11 0xf31093951a26caf5696c7f9c6798f3499b48d9e6c7172579c635cb979bf419e5f4d8992b51619e9b1029915ead2d9095045b65739369273fc9b63b9c88a828ea9a49cff3f8ff21ab91114eb8509b493b26c4eb842256e4f8854bae5fafb1fe6b8ff204b79d92b46c7d35d3a4e47ab5c7a8c6ff4c8ff3d49dae53f0f))
(br 92
(k 6 9 0x5bb3c7199e21af35d87eb3d163ec67c3cbb3fa348a9c63fcf33ed7639cfb67a6c3f56e1fe2a971fa758ff3cc88bed763d4fb679113f5c69f)
(br 146
(k 6 8 0x1032d245632ff3d41c7275a8eb1ae75b8d1f968d72d42abac5ab862af91ce39dd639e3e3cceb43d76136f33ad8b09)
(br 155
(k 7 12 0xfb222fd1197c9faaf045dc72d0b71543df21e687b8dfad709cc451d0fa8ebf5c62649b4ee2aff25a2b32d8f8ff1ae938a89923a8a9598fa5c8fa2a8ca3a817ebac545fa968fb25af90de79bf53a27675a747f2369f8a87dcb5156284fc6cfd25a445fafb67b8424d7a4e873a74937584da243acde3adce9d0ea9d8eb5ea4e3e13a4b1ce7987f3f5f69b2bd9e1264dbcc46926eb25a9abed8b09)
(br 173
(br 132
(k 6 11 0x3cc4351f3b93e3152f2323ee721a96c3c2f63e13e4b6793562bec679e64b5354693e710ea4092633d3e83)
(br 122
(k 5 6 0x4b4a8a229cbf4a0ab243e72c525a7e83f5f71143e72cf)
(k 7 12 0x4b5c30d1ce5e8b51764e98b2d13ae51cb0d25a276731170bec45471ce61a1f6bd3862221e9cc34e109f70c5632ff0eb8c8fb177191d71b608ff385275a93d8789ec450d43e722bc8ba3e86a1ed711945dc68fbac8ca1a2749b1fe3ee1969233ad191174d89f70ad4759af0f8abe438dfe3ec49c65d638dae23eeb23ed7ac8990eb4c8eb8f90f62a5cfa2467dc7c7db3dc2fd)))
(k 7 11 0x10f13e5d9c638daf0d1364b90f4fcac4984ea2af91aeff5d99e1aefd28eff71c64848e3758e32127eb3d3628ebb136cf70bec958fe23a869fafb628fb5d895b8446e3287be4fd11b4b44dce4fd70bec7e88b87bd59e1fe8d1023ecfe37a7443dfe7d9fa991f69b7197c1e6c5132cf4597618a2657649c65d63ac73b14bb1c284939425eacf9589310f7a9fa24e12c51ea13afd2d45f70b3df683))))))
(br 77
(br 103
(k 6 9 0x84a02f11099583ba4cb98fbac232771e2b741c2c3ae32e31578c8b99b92e212b973bcc1fb1d9b909569825d89125c9c922e75c888ce49ca5a84da48ea225ccccfd11f8493b8ea456efb)
(br 91
(k 7 14 0x23f1526e959de324e78091d3863e892028f9de9313b405fa1c31573b141c28ec0c5051d3f460cf6233311d3860631c7d123e446e02c14991d21270a3e18e669723286a02c162bec9da2e0bf3b107174485b498404fd425f678a25153ac2c1c2b57c91f4949da3e5351d8bc05e24b460db47c93360c05f6bb1fa4662a222d71825ac76be25af94762e1f6c10b523afb60a2b0127e8abf676e3)
(br 93
(k 7 10 0x3fcf30ee8b9336b84ecb58ef90f33b893639aeeb1ae8091779877286868938fb1c70c5df2b51fe31d177c88ba3ef923f0975901425e6c90ee494770ce3b8eb37c7e2e1ff194950147d8e1d709404ff6bbc47ca12888ee24c83405aefb)
(k 7 10 0x38c7d9e67587d9b44bbf449bad52c518a71888becf149b044e9123ccfd405c6b50938f8ff6286339c8f91f4056a938188ca1a929de4ed6a9385b1c649ce85885b253a0dec939c8fbad0b62873c0c62a3e42daeeb4987e8fd7593b7fc6446df249ad5c6af))))
(br 93
(k 7 11 0x10978891bc55e912469d24c276225e95e5ba0c21ea0c351921f117f8ff0919dd3eeb2bdf22641dd729f2be02e31264197220c5f2b89327e4e4244fb8449a03271264fbacee2a4244e13ba7d6efb0549330f0c6fb38d1627499418f93acf10c11b4eb54bed26d7)
(br 73
(k 6 9 0x3ed3e38c8ebed22bd08375ad44183f5d6b577b1c418fa142e321225ccf8ebed22b7088bac8cc2d8e38ceb1c6fb5e850c2c889f25a4910c73360bed6ed71c61039b9aeeb42d06af)
(br 69
(k 6 9 0xeb0ad5ba0679c045787d9aea95bc2c7590b57870a0cef3ed6ec50af3cc2844babe56eb418bd2e4b77db3c1d63edfabd6b89f2855ee3)
(k 7 10 0x33e569f07eae4ff0d750c2d6e19f0b57b8c2e42d4c1808bd2d4fd71b5d3e1c69f119445ae27296b3dc2a118a67a5d6efb18a424425117d8c595af4b9678e322e4dd1971888c0c4bc2656cf578fb05ebbdaf151ea888971515e9ddf6cf17a2d4bd7c88c9dcd77eb8d3eeb))))))
(br 77
(br 115
(k 6 9 0x405150e17f94347e12eb1225a8a92d49d405662cc3fae59efb21a16cb580845c351b13136993095381fd530d4050967bcc59875c25264358a2945aace0232470d1c5a9fc4266ea7a4e2b03)
(br 125
(k 7 10 0xe13cc2d602b319e2ec3ae5a849facfb69dc4450d476724451d9691f475fa3ac789fc911665a4eb609dd9f370a53ad8a27499b14e30de27cb6404ce93608e35a88340576d70fd4588488396da42e65b3319efd428cf2728eca48da5a2eccf1b61b6910d4050a2d88cca51d33ccd823e440526c15a841a245f0f594be440e52c1236848f18eb3d22b7)
(br 120
(k 6 9 0x7ea131f49433e3f011764f93347c3fe4abb318c735d2645d2520c57cdd9eeb202999013bd261dd172aa809deb741c2c2133760845e3e6f5d8c12d484a027eb15aef3)
(br 100
(k 6 9 0x8ac5c4ed318bbe47ea663e52912d7cc5d070b11742d064fbac47d0b378428fd48a256f0305ac56022768ba4496ad5f211f8baec9f75b8c96a1a848eb7e883258b52128faecdef3)
(br 90
(k 7 10 0x40cff1de7fc4427b3923eb95289ece5662766bcf51d609198ac044662a38c8d20679a4d66274e31c69f24dd6fd2228f9c2799330f381d764a2da51ebb375062a444a0c549bc7c719e7197e8719762ece137a3449976851727f0f3758bb70a0e5af9)
(k 7 10 0xaf21442ae4102eb57a741aef93be16759e6c111629ce33150a2027f98e759fab34e8f93acff424679c6b70f367ae5828d0ce33c933b8f5182eb3f4de2dc7ab050638c63a7475b04859d671bfc60bcc3056eef13b719e6fd8c8e30c186860c365a8dbcc2143862a915b87aa4d8f0304999ec17ca2aeb0e35b89db8d5e3acf362bf66ea1))))))
(br 73
(br 125
(k 7 11 0x75a0c5e96a5f0eb54854bad825e854bad6a7711142475aa5824056ae710117e4e3aceebb16a3ccd27a854ce4e50e586da488a02b55288cbe4a39cf113f5d6b30f91a5fe7a85f142892127a9095ebe450b0484b3d22b71095e90160884a24f915250b056e4251d06f0ca5f94aa475ab576d7)
(k 7 12 0x608304b6f359b5c3f566eb0af858799de6ba74af2b5d68313a35cff3d5823fd521e659bd479a16d77e90346d2226ecf1ae77906c711947dfa23efd54acdd6a11fa808ef7c88dc04f30ef9dc0c53c2d4a3e4fd5785dacce37f925232e324b1f232464475671f7ecdc41bbdd6b5052c2c9bbae3e152eb7788aa12eb08caa58ef36bbc42ce061ea84a9c86a02435eab3798af2131f2cdd6e7))
(br 89
(br 79
(k 7 10 0xeb0c12d89dbfcf5879fa465d68d0ff3d42dbe4eb14e71bf50aa103fa754a2edd65cbec1067d7e8d7808af1fa46e02d73ae32057d4502fd17667c4488c057222e7987f9da9496ae42147771bac71abdf2b5)
(br 69
(k 7 11 0x35ceb1d66ba74679e6a51d62f5e63ad3b1919e17cde548c5404e30e196b3d4afb087c05ca5391119ef521f290f587be5194e8ff3ace13f5528d22a629523ac88a2a3ee3223602e122a80a953a2347db84395121448d9ca947da0687aa59e13987bd4456d287bfc87bcd4ee71c235cf53853a0fd5e8fd70bfc879faf3538ff1faf3718f31e65b1eac743d9ea1)
(br 65
(k 6 8 0x6bc3c72a344b515428a733d6aa512b5387aa1470ad59ea115e40dc243dea0bd91bfd762228cb841ff3988a1ea57d888ca487a2af90862bc65d69d)
(k 7 11 0x248fb23eeb8c9f25087190d3e4f56794ea14282d9d6e713a548a77ea851211b53ad446d4e851ae3cd4e678ff35ceb71aa479a363d4e17d9d69d1ae3edc275aed1a771373293a3ed6a23e92be4fd3fc5d89bcf637011727f9ea3d5d70f0e5528a92f97249cff80bed1a7f))))
(br 93
(k 7 10 0x7db8c8b1e27da1283106af05cbec2e51ae33f8fb35d16a91ae2bcee2f4af0f9759fee317a2b8eefb17a1f27e9f6bd37b5d069d05e9f4b91d6777d8324faff2bc3bbac40487bf4eeb971a7c7f9e64ad0d47dfa09d5ebfc446467ca361e3f46b88398bfcf317247d22f95a89dbf49dbe488a76ff3cd92a7)
(br 69
(k 7 10 0x38c75901798758fb7eaf5c6d70f3778c542c7790b6bbcd5ac7042d066bbad8a1ce83678a171abc295067783fa943c50952b1452c2c29e8352b3df6b71423f47e942ff5e9922f414b0962a344e61a1ff0d3d61e315faa121e84b9c3f54273b25e6a7)
(k 7 10 0x3fcd72127fa9c2e45ebfd4e215035b95ee314a244fd5085ebfcd7232259196bbcd4e1ff1957c2c212c12d54a5c89d30460ad5ae3043f96a4a5094b50aa51fa384d7968cf5a8d73d582a12063f89ea1aa1449034259e915bbec1f423a332b6798a7187eb14e30e1819f2858f98cb3d42554a13143e44658b0967cac8cb8c85b5d3a35c2d4bd6bc544458e7db3c3f56a464fd57b8d3eeb))))))))
(br 158
(br 53
(br 125
(br 91
(k 7 10 0x79214e50e54b9423c511549a48ea36304a93f64616cfd49853dfb2341bd425ca1729fa23e970ef8d8f2935a95b3bc91a0d52e10c122c895488338d3e49cfd1833349b5c4692b4286793b8aab4c122ab5388a3c6d2b0c188cce021824750b5accdde9b)
(br 93
(k 6 9 0x45a4646c7a9d62acbf23b683d4de55c8d07471561ea9f9184657a9f7fa0327071d1cad90723559234cdfed7)
(k 7 10 0x16aef0a9629234458213380c456a09d306668322aef5ea7c3fd52608eb24448ab4759229f5e9011ce4f91f4bbac4b90647c51e3b1b49b856acf22a78933266e135d3a3d50d3e4f11277cc552223647d3b8aa4448b5d9225c47ce749e663fbd48f88089b81c74f5a390193a45822f51f40c1a5de9723e5ec9c44440e3b474b9ce9b0be3d8ef47c8dc052e47d47206e767b844557a0798ac048988b5d6aab)))
(br 129
(br 85
(k 7 13 0x608e15a9150b5305df234884ec8c245df15122c15791d07f59b843f646f52563f63e71ae4cf470f51671938e8e1668fb84f5388474b3a091d8cd1e02454709158ead4c123f237791f33c80a2a11b01456568f9c74715f51e031123f235ca5c8f9c657872a5ae39d85ab8c8c9c6e58e87eacc48d731f7ac5c136b5578b322280b04405115ab3d722cc5ab3c95c55c2e7)
(br 89
(k 7 13 0x41d1c759c27ac5c7994747d269714f4052e083579c345a38af2a59e51c4eb5c55e028fa5de635d1b7f88325ca29fe7ea642a49da29fa275d68d8bc643868e3859e2323851d80a3e970fd4e91b80b5de6404cf1c2759be2eb50f5385424696a8b94f47d2e0e14ead5af23276419d65ca1a9290d19f111c3159588cabc9da3a9b1ca4e92b5ab8602e7)
(k 7 12 0x21649501799013dad42a5425a9ce2a4708f9465d6ad1c24452d75ad4958a3a46eb8f9c6b94bb3c24dae1074745d4233d171de47cfda391f67a2e7fc6447c316beef75c8d2e38ca39ae7b0e34bb3c47cef4ba4d6a0b58a9d69b1154d8e121ac575cadceaf)))
(br 133
(br 85
(k 7 10 0x29cc92e63efd1227184ea463e19291275aef909d3052d7c864c7c419af2d7e87ca45e3671e24c5fa3c40e7317ecb68e3f44b5aef90a78ebc6ae3cc79b9c2f522f193cac39e027e82be76c97cc5c152b935c2649d7ca2aafab8e12e4fe3c5220d7889e2891014457257b0496a3278c556aef)
(k 7 13 0x509e2738c90f638cdeb56ba6c798eb498ff3ac8d26675a0c779d6b58c8f96488fa3a9b3fc3cc60a4e3e24ddeeb788ef11b1f918c52d472982b9384ff07759d6a4653a60916eb73a9c73a661df2314335d168b9de83758b5718c93c4e70d7649ce8b08cd5d4735d06ef49abc7e9423e4c11af4b20c94b9d263c4649ce3bde3574cc98933649e2fd1317e9e277ad536b7))
(br 121
(br 134
(k 7 12 0x5aacc8fa46772460eb42cb42ed1a50bf427dd6b55991d1faf555c5c71a3e256b51fab9679011731f59a5c3d4eb428b97291d19eeb5ab9c569724b4fd598fd245564056ad71ce39c75c663e3d51f2a3237e891bf46b92375a3ab53942851f91b06661ce8cc7e36a7)
(k 7 11 0x9110a384855dcb47092d7a92d758b31aeab5e87ac8cab5d8ab64a74257397a91d78859bac29c970eb53a149d59976f18cbfc29e4e0972ad3aa78f8b97785c94e55c9c26cab25d7251cab53c7ee22eca714e14f3b5c8a77fc9c5389929cab276975cc7ece2cc7aaac969ea8faee2efd0c17396a4ece778813a2d52642d9d6639c9360c9e3216ab31faf5166e78b85ab5c973d63701))
(br 117
(br 127
(k 6 10 0xc533c3f4f16299e222c93c5772b17a4693e959ce4ade224c4693f438ca9c284ada4e4e27e76277157391b47427e771978acc57849d1abb11a4ed3eb98c84ec4592e3)
(k 7 11 0x1aea93bc60b9c29e46215cf0d11524e4e8f84fc567646478c7d9e28eaf28ea71828a915a3a4e9f9182753e2ec27c834eacd1b2d13a57835d3a8d5dc8c26c4da75761de9d57b262ef909393a3e2332716a64c7e761725ac7d9e13a4faec4fa3e13ee347cefa3abc51d5f958b9778b511ab94f99ea79189f3244f97613f3357a0c8f9df231114face2efd))
(br 113
(k 7 12 0x25a8aa4e1155ca5c579ae5c922ab8f8b949cd79189d17664a441368596ae4a88c92ad3a2149d96b5e2ef924e0979dad4c98d8c94445a91564cee2f0102ac979dc663e05baaddeaf0ef8c88d88ae646fd027d2f150b64bbf676042ade771516e13ed74bccd9215ebb22a7ecee46ff)
(br 93
(k 7 11 0x10d559e2f516e93c0425b237a91507aaad13332cc7a88d5993b2be562c2b98fc8dfa324274b75589695eb964ccc265c23f5722ac996b899578af35d3a23e41a74af48c8df31701f3117ecac95ccd921671b2566bccde245c276fd8bcac7887ec3519468af64a9c998f148b5e46ff)
(k 7 11 0x11f35c578cf47d72fd25a7ebd415e48a75f223e53ae4f5192af7ebbc183117a8b751d171eaa711799b5c8bbbe031b0a2a748a88d93ad496bd41e48528a9d96be4968b911146b856afd8b9453c5fe21af512b4ebe472a2a46492a333b4ae8aff27272a769587aa96834e4a5cae2efd91845e22f516a1eb4778c04729397aa3206ba02693d6d27f78bfe36b3))))))))
(br 89
(br 141
(k 7 12 0xe13cc70becff3d457c04798f5969013d5564dcf522280b8488bfdf6272ff789fc7086bc35e6222e17d849c65117f835de68b846b868f0326ea39ff3b09b70c444d95e51d3770a4e02b51e66b867bc501445fe0a96baecc51fe8bc05eb0f1267094788a2e3150d7987dc55feeb)
(br 75
(br 117
(k 6 9 0x11d4650f1ea7ec5cff24c7e85593f112231796b8c878a3c3d3e4adce4ace38b89aa7dfe23a70cdd27151e6445564991551c7c9fb171353857af39b8e73cd731f)
(k 7 11 0x47c8fbcc4993655a3f031ae47d17445eb2b22e7f9e60e13d63e8eaae061159bc751f7d9fc0f39dc66064ecf5958e1314e39186b8f370cdc559e6b98f8e1202f58b9231c72b7fbf49591d7d83ed3b2fb1423657017a8ff24671aadae47c7f2570107ec450355b8d730f))
(br 86
(k 6 8 0x404f3202fb40c7ca0281abc40c5dc3df279b5c8c9e23ecf13f88ece5191cf015a81dce6fb1c68b17abb87bfc739e60e727e8f0f788ab0fe71a7df2127464e74fc544fbc5feeb)
(br 163
(br 117
(k 6 12 0x23f1112b49e1b6913e509267397227c938e90f9288ea6c8d26e938fce48b862d04e18689d2349f1c2937c846db4e188cb44961ef109d558f90e241bed3e3e48fb852715)
(k 7 12 0x21a2e632f340c4b62e22a8eaad2d8191d47c8aa03277d9fc5c9c223288ae4d70712e5cb1d2328ab86064351544424ef35dc65fe4dc88bfc2eccf24c838c93988b85f622f394543ed3e558e149c9c95a3b0380ad45d880c9df619c7f18a316b65f13962a0c5dc95017a9011e67aa028d1eaa927d730f))
(br 128
(k 6 8 0x2dc852343f5e673a1eb920673ad4739f6878e743d722bc67b9d6a9f0f3789ce3cd177e8e745cd713b5dbfe1e99)
(br 127
(k 6 11 0x15b40cfb3ac7f10f3f532c52463c50f9589cc3df64e50f3ce32cf22a7e84dad4a92f4a11f687a66721ae7ea72a17c9154e49b9aefd8cb8c4c9233ed0f4653e4644fc3e2e265aebb)
(k 7 12 0x39d233c4eb1179ca5a3f8d75a850c7dd6f30d779870d5e2e49d150e350c5dd6f91c25a89f22ae775bec2768ba3aab19f1922a67b9eae1c2cf5a8474df173cc8ab9dd7030cf8c93b8f85cc65e613eb9385272de463149cb3e2efd0996289f5d8f912791ce59e1c6ab11724a775d9c69f75826577232ddae33c7f23c7aaa47e8cf7aa7d730f)))))))
(br 93
(br 107
(k 7 11 0x8ac3c5ec8c91c6448d11558a922291aae1ef501de470d2471513354c46b64748acb42a6671113f559332341bec48e1e3d5fef10ee4d8ab2649d2f84da764a2f4991368c9c29d4192321e8ba475b25a7890b55c955af922e878ab2dc93938b71fe85a235d998f13d4879573b16a55c463701)
(br 125
(k 6 9 0x8ec3d1f23696a2a3856a25b111364f92715758ff3e4c113a385565f3acaf470937c8f5246463d4937fa03270be80a3e47d369385a953112f5fe2d441aa5c2b7)
(br 113
(k 5 7 0x9d9e63062e87c0419291a464e48c2ad5b1775be4445922d493bae323e519918bd4461eff)
(k 7 11 0x2ae3e68f0b0f351deb0f11943df280925405e7271f248c60c3deb1726655cb71e216ab78cd3e161e2445feb78d8f93d62e9b07c9d6c98b96e21e8590f7fc9c4b50f7a8ab43df2808f591c5d1e1d63c5ff471fe7ac5c43dfeb741cac7882b4ee4dbac93a44e17c8ab3c50f7a81de1ef5117559e2f9928ab1564dbcd731f))))
(br 85
(br 113
(k 7 12 0x6791e5bbf49dc045e82faf55a508bd47be4809110b75ac0d371d10342e0225c508fa48c9df2af08f20d0b7e833d1d172f4c988877a4414241ce4aa7792356af447d5ac97cbac42e2a20e328e8eb888b5798b77e8ad4549d244c92ddf22d602d711d818b70fb03889034651f35c4ba3e47daf117e84567681915889f44bb5e02b9)
(br 107
(k 7 11 0xb52e42d5371b3cc919d64462a7cc2c508ef8882456efb1f2ef5e82d66711808b9285111f288af6163e4fd22e7ebcc8e9e2ef1e6445fab98fa243f55e384708f977a2485a0d7a0faf93f47e877a0e16af64a74276ef8f9e617b157d901454f93ac3ae5a8abbe1693)
(br 119
(k 7 14 0x8f4047f15e93a3a405ea48c8375c5c418b9808f912270973150f54497301a191d45c649f260c0440d1191a168b8f13e687153e8e13adf613240cbe7f0fa9d0c97ca4c709723fa263e48cf340c91a07151727095e8bc2c79a07011127c9d6934795c11224cfaeb5e972324b9808f511e3851d4495abd0f13f5d6c911d44ae63e971365c91f23e5ec74e14488ac747db8526b7)
(br 125
(k 6 10 0x5f22b37404324b79996a26e932f45bc0d0148c744e91124c7f21e88b3d82f51522669d5e839d3a7b0be40d1e16f1140d06cf5ab84a39ce2068ad1cbe19e5324eb648ce74190d3f464c566eeb)
(br 77
(k 7 10 0xf50f58bbcc444f580c6c0e173ad4b72e62a0ea4761b470f58b9cf431cf4f15a454fa46eaa86cde030311d3ae2e47478d3d6e2e475a02b573c2c2dde27a9fa2ddf21fa7cbad031fa3f4e14756a60bce6e3c4f516ef992819dd6fd075a396f0304bc34fd44bcd731f)
(k 7 11 0x3cd0b1e71d02d4b31581b8481a46f51ea464fa384fd42cf54654233e1aeb19e404cf5c95e2742d606cf708cf7acac3d63e678f53848685b7eae47ac05e6394af3d439e2a22ae75ab843842fbf6464fcc18083fa8ee18a895b9d9eb9818f11e72710649abc7392739d6ae1147819277e85ea25e64051173ae61619f2710d4d616e71f27e9038acdc1fa5324cf340e6e154ad928449faf35cc7dd68f))))))
(br 91
(br 113
(k 7 9 0x9709f25d7224426b5d427b10b13efb6b881a463a2844b9432b1430b0bd99bedfe83060c2cf96b842cfb418fab58e88aced0b3edfe931173e5ae3f501444809f7159d9393f4b516b25137276fb173418a9378bccdfe0cf7da44405828aad63a9b)
(br 125
(k 7 12 0x384910970cf4b9a4917f92d2f4a922aa16b850b3dc2830419a48ea2a917f88ca3a8db3c7e9f277c7dc223a8913388b04f9091448fa50c55ae9312e5b4914762a23b1523b0b47c40622859fe709038eccd1247481cdc85a3a836291d46c8ea248e85b9dc54f909f18e66244b58eb05264cce14759e9b)
(k 7 11 0x1fa7ca02419ded71fa778e53f5153e5923e65a3e4ef8c8ff15b1d7891d4edce9b08599f2b41887c74e1779ae142d71de465ae8349873c2c5056a42e3273c5438542106fd3fd1d5a9ce891824748ab856a93070c55ce7eb153703)))
(br 87
(br 113
(k 6 9 0x1f32d1f27ec8c8089924cbd7c88a96dfe20c60a4c9f758ff7ec64919fe216eb48c49b3dfa33e02b5)
(k 7 12 0x1ae6f33c67b9c739ae39cea83296738e74d9063e5ae77a4c7e8b5274465fe73b153635c73a3c73a6c8c96a73a0d27030e74186311e6b9ec3e4fd3bd925e87b85a0d3a42c9b0e74d9ae779ec40dce7f87b85a0d8a0e73a8e731a6c3fc86c8e6e4544b9cf0d12e73c4656836790323c8c8e781a0c51d371f216d720685bbd26eb))
(br 103
(k 7 11 0x465e288bac3fcf13f51d4db1475936ad1371197fa0df63ec8375891498fb3d471878a228a9c4837dbad3ebd111708fb38c8ca0dd63ac75875a77197fb8c889fe2a63a107114651d70bed26b51d67192b1fa39e028cbcc808fd88b8d3e1fa7f8fd79c6479b9d36b9)
(k 7 10 0x10b1fa8e77a4c42d1741a4ac5085be51564ab47f83063280a35e638cff23b0b1d6f33791d20c85a0671bfc20e1a8ea02f33dad4498419debd8a9118089320c1237cbbd7a5cc55d6106bd405e61fe455fa80ad4455fe7d8fb465f2bd0fd88ae5c69f))))))))
(br 128
(br 89
(br 149
(k 6 9 0x888977ac5c888f59a8b58eb3c2d5c2e707aaacde3cccf172e728e56aad1e0c15cb9c5cc453f2707ad1d566788ec7d111e2f58b8e54e4f5475ce9b0b58b8b56786b26a8eb3dceaf)
(k 7 10 0x11d1564f9273b444444d79c9119b88ec1cd79d9ec579ae5c9c3411ae8f8e745e6e1ea55c5ce79287ec74499cf2524b379dc0c9d84266f1d4d82d63ae75c91b47c8ecdd2724e4bcec8eb9dc2fb17222ee726f03709ea3ed379d8e126e7ec651d13b256b91d4d48ea6b5716a7e91d3d5ae5cd064ef3))
(br 85
(br 107
(k 4 5 0x15e3e492b25270b1eaf3)
(br 77
(k 6 9 0x444f547c8e98e3d62f430f54758e931ce63c2c638fd1ceb59f8e1475112768ea22b93252e3d51d608e13d5f303)
(k 7 11 0x49cde4ba44af286b90de4b9f431a6631d26384b92be064ad3524c7a9c3332127a8b57095f03839ac2069d26ab5709ea27c819fc3cdea81a224ee3e975c90357bbc2e622474678190745c677a877c5c4e96b0757a0c8ba0e444931c260972e7126af8585cb9cf5798f54745791d70ad4a38ba304fd88ae6068f)))
(k 7 12 0x67bcc2229739df681a6c3cd3e1e667a444651d67b852647440df2e1206d74dad433d36ad0f6678c116b3f499333244892549892da536e70e749ad606af078c5d1f4d9f62bc304f94d98d0b23a9ab3e861324d98c839ec7da0e9f99883bfc95a167b0af3ee6a2be56cf4184e99241de23856b0b0ee83c6c6bbed263ede6bb)))
(br 133
(br 119
(k 6 9 0x5788355bac5784cd36b513b399288915e9d96be4a689b2bd3b1901d75541a755e5b84db1c5cadd5711)
(br 146
(k 6 9 0x1366bb94709aef31ae7092d88857956d784bac84847aadd60deab708819271f5785a95f1f4d8ab09396a841bcab96ab44b542611d45797655a75aef9)
(br 92
(k 5 7 0x41bec3b88f1dd5abb1d6af1ae8f9194460eab25a738eb8ca3e11267addf69b)
(k 7 11 0x1aeab1d623f394d4fa7095e4b5ae9310935e5a4d46bcb5269b25a4d87ccb5ae24c3e65ad78c83daec7595e6baac4d52d4755693838937d841d56579194dcd42adc25782adf2936b870a4d372dad9c45b87ccb5ae4b5f6474759af2d8387f90775aecab0cf3ba6c3c496bae0eaf1332132d4dadca89ca305233ae723e4eb96b5e3283))))
(br 103
(br 92
(k 7 10 0x257512069cbec4750f9cbd412f03136fb8e8ab43cfb06b55936475671f9cbf49b8f309b4bbd6562ecab1fab3838ab48cb340e3e47d354b43fa071d7dc2440d237589f25de61f72d7089b12e4f9844b93e4d935fb1912e4f93626d663ec9b09b7da0c849fa8f8fd9c8fb96acd1211e4dc74eb11)
(br 155
(k 7 11 0x4784b4c7171fe84c748e95b194d84265a7ac5c7ac747fc6506eb11d445364445e96e5ac75260e196c447aa231d41bec849097c82d55e849354b5c2f98d8314fd1fd3a474fd4dc244b6228eb85f6b3047906bd2ce128e8bd3fc41bae32f3)
(br 65
(k 7 11 0x22f431434e42f52e6396f338ebec3ec788ab84c8e6a2be5b0707ac5e5a0f1579565ecd475cb6123d4758fb70cb45096a5e8eb38475c24f54ecd622564489d61d703a8c263b2b05bbedc2266fb4d9035787dce43c69b2b17a5796b357f899bec40d1111196a858e4bcadd719)
(k 7 11 0x25a9a9ac9b1118fa0e1d67fce5f6931f6f30fd7084f8ce9acacfb84891ce488a2f354b5eab30bd3f495a676daa88ccec598b381cac4d89b7dccc2ce324edf6838f595d463a4647f9d64d9672b1093d4ff2bd7638478abd670721224cfe1c2b324e32fb1075d9f67593620f1b10731d3a5ec65261fae11f70959d6e6a71))))
(br 98
(br 89
(k 7 10 0x3f4af22e20739738991a5e645cf37e8f324a879fb1778bac8790f919e68b90f48d1741bd48c8f323275c0c464e775bee5ae10eb23e3adf6e1a396e1c26f2de461fa25a9aa35d66f2de2e2a4468f69d23693a6e49537a3a4de709)
(k 7 11 0x8ea32ff07b758eb1d6465e6d74988eb9c8cbfd363cc7f9e673bacf156b1c919fe738ff39d2621a8cbfce71fe83077c8e8e4650d99a3e7b1fe1cf2583a3e9375abc7790639c7fa3afd4d8e13fc4b9831d7dadc3ae1243dea4b5e224df61ea3d50978c5c86a32ff0ff425e27ac8c7dbceb645c87bc4f510995a32ff1197fbed06247092128bbc475bce4abb))
(br 93
(br 146
(k 7 10 0x11124647d0735e8f0920e6b93a1ae8ba346ba2e9d8791f22e8f11f0720e274a923646d755bd42a4ab7a9d648dae35c2cdd6235eb178391f1ae48855b5dd72384bc46b8af35e0e1ae7ac1e661c34745cb78fbe493a2e38484a1e692e566f3)
(br 92
(k 5 9 0x23f514b496c4447d2d8b8d791c24959ae4651183bfc7fbecf31234b49b4688f0ce47c1d56f5)
(br 65
(k 6 8 0xb716f0f23255c1c6b9d62bcd711155bd60f2321238496b5df241cab75891a5a9aa22ab7ac5c3ee6a919071af0d9990718e7b2de56ff)
(br 173
(k 7 13 0x48edb390839f47726e334d29a1365ba0e48dae3bd443bb96823ce730d0fa4d8f53ed663b8af0fe499f47783cd42ce8e2ce2e1c2f90eef591870c34f51c2fb79cb422f331c223c776bc8e1a1fe8ba46a3a8248cffa8c3632425193ecf521a7ab1c7a9dc918ff49c1e6a1d63e4fb59d1c3e56717212385f27ac8c75bce5a71)
(k 6 8 0x123247191079d8f5446571d20e4ac75c1c49bed67351177c8f92be0e7d87dbe5d72d0ff48e1a8c92b3d53b8e8fb1aef922ef520eeb96d4445dea4adfe444c17d87ad047acb46b9d7194460f33)))))
(br 143
(br 73
(k 6 9 0xfb272968e2eb1d7110e188b9c2a6b71d62ddf7477c87ace62217a59c250d2761d7093a8c15bbee3b370ab2dce17c8359ae4d911212e159d1c7094755b9dd63e60725)
(br 85
(k 7 10 0x4cca3a2e4e622b31c225dea435096bc8c868b38492d7ca228ecdc479c21ac81a3d2222e8ec0d37251f27e8f588875c952d78bbc3acc60ef31a5cd79192d4244bbd46bbf56623a972de06b92660cf115989c966f59187c9197ea12eb40c3860675ace6e2bcd71f288a6e4a15337be4379194bc8c91c45de9d)
(k 6 10 0x2bc3184498e067388ec0d6e9b1726b8f61ae759be2e07b54ae4e13ac8ea6dce142e1142d71f625dfab91f6788b97ea6d6e1af251c2849257a9094dd25758c71723a4b5ea92b9d3ab3)))
(k 7 11 0x465f64751175af435de67d91d465114b5d63fd360e13dbcc83a4c7c9f69b1f288bad6a56b1c7c9363e51910792c45d6af0e13d4eb9b83e63292c0d362847d119709ea929ac7a91175a0e0e45d0f0f992c1daeab)))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [104, 106] [130] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
