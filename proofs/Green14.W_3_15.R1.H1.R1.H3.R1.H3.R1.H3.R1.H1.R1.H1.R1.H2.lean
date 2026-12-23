import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.R1.H2`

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

def rootR115 : Nat := 0x2000000000000000000000000180040000000000000000000000000
def rootB115 : Nat := 0x7f100000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([102, 116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 93
(br 119
(br 94
(br 80
(br 148
(k 6 8 0x192c118651bfd0d1461f67e20ca360c3c2264a8688960c0c4d5457698699c1c1f68a1f4a79aa4b0b)
(k 7 10 0x3b9131b2827691b9ac2411347938a5212cf2263f0d10d5284e87b8dbb6aa1e4c12768a3b4899ac643f8c33ed021e26742441d0230cfb32d949a1fc3fe0e8310946e0e95308186677f9338da951219e3da553b1d10f768ce42e123b4898d90f4243f98e890ce3da747fa0687bb67e21a85c6c2053b0967844c6c44bfc4486f41a758325))
(br 120
(k 7 11 0x133528f29712e4cd4a9d262991094e932cb083528752747d648a54c83e90b8498675186849948da164ea95029b03ba063a26695c7519bc90d51499cd4465823c84dd05318da9c9690b9ac24ea42c96a6ac1216cf25a9ac1cc22671d04bc26672d4e867a648ca9c9aa573307b3061e28e174f133a7c1e5295)
(br 96
(k 7 11 0x2944950941a7421681518ff4f841c949e90f9688392c253acb12e3fc21a0639c6d0a46cfd1fe3f637352367fc951214a4ce8b1911264a33254ea9c49e320971ce37311ff197e8fd237099a91b13b1913a7fc265a42451c2d452cb1b232ff25a32ae240eb29d9283eccc42d5e51c94c31073e8fda1a9e5295)
(br 152
(k 7 10 0x43c0fd5293642d4709a9a0485992206a73cca43e8e62d4f22d5121dd021da732665aa2432c9b51a044f873539e6160ee950ed3296a28cde9b0f25a87939a9ce216a9b0fb39a9d931b13344844a54b54c887a12812648493238a554607151c6d0f09ac6ec70916a44c0d36c7)
(br 160
(k 7 11 0x4365b0f087bce1a63c245393e3cd371b2163f5096391f42d1b8683cd5e96c3cb1c248589587a1b6940a5c42d09409034261a58cc9073538a3378ee7126626d475b8da9431e128688dc345393703649451370f40c46d130d3890d21a8ea524263295a548e91b86a529b1458ca52869f6173f04db1d2987812a44cb5e70f86842a9c38a6c388ed30a5486a2636f9)
(k 6 10 0x18727868c33ecb4cce3a29485b3e4a2173f216cf193079491d1464dcd413b3342ed32584885a0f1d2d296816e524dc0d870d10d578edb1992fd2722967a8e89b23e9596c26c281))))))
(br 76
(br 138
(k 7 12 0x4344e931584a140a1b2f25698c2c14e33d371b31e6290895a6c486c29d19628d7e4c5214db1e8e263532631b85bb45a479409494b52290be41ce665192f4ce4251d49489311091e5033d136409223ca5a50d2636109b0c9c99bec7d91ba4a453125699c8490a858f1d0f21e43cc2e621b4790573c9149fc2d4224e7946c1e6964667f0b0a7398cf28e9e3ce4e9d48842cd3a7a8499d564329)
(br 142
(br 98
(k 6 10 0x15b499410f296d865699c9c4b9074898f1b11ba091b31cb998c3c639166993150636fd21e2751b8592d27495cfca4a7b1b7f8aad0cc334e0f21)
(br 74
(k 7 11 0xb4a76a19559f8a1c6c83cb4529f327b0a043fcc79f8fd959594a60ea11fa31cb9878969447932637311fe858f643d1b988939d54a1f6b490b16cc247c8316e12810a256cb664b1d134103fe5683d1c5c98f431334fdfe63d3f0a4ad3f20e95d1c1ed726396f4fb29472367f8ff95ccc95a7f0b19e83ca6ab2110f25624e324dc2e62529652dcff06693217691438590999a36a34491b43464c2d9ef1)
(br 82
(k 7 10 0x121242ff086d05211d8a139c6cf1126224a13990b2aa3ee83332433d7f9272169ec861a4e885a36cf78a2c85a3632c892fe664853346df621a8347c4497e9d9383cc6c8dc3c28d33b0c244488328c867a81)
(br 146
(k 5 7 0x3fd0f424b486d9ebc429c8926e1e46e17312369891b434c7509e2cf)
(br 66
(k 6 10 0x585410b987cc42e5f226d033d4348684d96931485924a543651464844b98c810da408fd3197d721a69f5392d4fd1b192354d84eb1d062370b41c4261a90d9490ca54355)
(k 7 12 0xf9484ad2122668da873d8793133e1646e1af12c246c4dc3e6243c7fccc4dc6f0250531604fd21b194b4c22e4a7126bf25a8da6d222770d206124cd0b0a6b92668d93fa1a0ea71027fafc7da5685a369b9088da670b10b36cfc56a5c85b3de355))))))
(br 118
(k 7 11 0x49d1b52d552250c64465fe3fd1b5299f251fa4fd033f4f98d8f9878c583ca41fac78c863c9e128592f4ec16b3d5965e0e6a71fa638671bd6a9b9d9c483b248cc2e373124a94885cc5434fc26cc267cec9dcf6361ec9733c62be58e24a16ac59ecfcf90a1a4919ae8a3c64b59ea95ff21)
(br 148
(k 7 11 0x20f213c483cb48391b7cbf49fa5a4fe430d1f286a5a41de226626e9f0790d541f240c3e7a40e1a41c87a433d0a7c1d92fd436ca4b493c346794f83c86aa8521e29f21838cf4c5fa1e54128483a7f2186a548792d909fac510f21ef16490f23687c2e6242d9f25)
(br 124
(k 6 10 0x43c5c9334ac75232a5315ff210b51c6364acc746e321164cd5eff276a0c6e42fd28e28eb946e0e1e6c718f3b54c2d4755c98e8dd061e2831b12a2256b217fcb406179a772d46e830d)
(br 160
(k 7 12 0x75294ff081449490ea814b88da054b0914b2112181a1e1d418f0f0e31f4aa42891213a96a9784cb47f98e8790990a3205d84d6c44a7a62cc636fd0f187a3685a7e07142f0290c6c81a3646d3f90bfc8dbc54b2510f9688525437ad63623f651129ead458e36754b88d88b46e433d52858e42f327679c7c2c67590c2e7f0d)
(k 7 12 0x4c63678bf48490f4e90b8dc9497a322067a92c3443d3b11bb2c2c5a94aff9092146490c3c29699cbe42485e3073fe5a069a37659788db3e77217e92725e2fe4f491e33d1e32d09fc2cf3a3a5e14acf9dc861a07b40e77651133116950a62274ff909e2a511b7e8f38691b85b3e4ac9)))))))
(br 100
(br 121
(k 7 10 0x9596c3ca2a7a4f56a4c60647d311722bd373d16a15e4dcfdf74585a0f2107b252892961e142cf26290a96172523e4a883ca60612b4109ba0c7d294961e19f251361c52eb504bad5364a943418d8a525ea0d8c5793667cee430d)
(br 103
(k 6 10 0xa2d4d371b0a5081215722148b52a6e36fd050c96370d26626a4dc6ddb071572464a9994f0cefb50c4ecce4222c52ccde30b)
(br 148
(br 131
(k 6 9 0x12125aaaa6b3312a21a9ed9448d5448839a249560cd4eaa70a78d8aaa86664d55581bb426a754892b4d88694390a9d2a242999ed42c3)
(br 96
(k 6 11 0x45a4a40d0b5fa748788350d354961681861bfcaaa4a9ac0d0b28a92c3cf6a1092a449d228892a87fa1e85d1481d5481a173527a42e8a9d10b40e6a893a829c2d0f40d2aa7)
(k 7 11 0x4cc8c85094e898dbf48da6644844cccd33dc3c1eda70d23650d33858898191d21a750ff42d2f45103252e90b40cce40ca718681a556e10249c77489e25ca744e8a7bc52aa71337f93385a1e0bb452bb25286b0cd606a13dcfc5391b12aa78585d22444a9e0731)))
(br 157
(br 58
(k 6 9 0x4592d9992176a743c50d5a8458ee6f52837c6df22d4ed83a6c7e8ff1cc60a76324d53d5149abe448c3444922fd8d8952669128a868c19e9ccb913d6093d7ca7642a7)
(br 49
(k 6 9 0x43d0d10316f0d44887ccc81bb4f73f08dd94ed81cc4465fe4cc509214ebb6062561ec121a1da958784a912a71da9b8dbe446d4e13b199989d46ddb07)
(br 40
(k 6 9 0x16521683cd441a069ea2c8187347d3d8d87390a9c1bd363e48dc1d3e4352152ad416a892554e0f71941d422436523a3c66a894f54b330915388141d364c5214a91d46460c8542ed)
(k 7 10 0x183250da60bb41dc53a253d25a94448814d92ab70536090f40d1b5388dbe5075aa7c27c9b275f2285824f490a754a18f251e2a52d42d54e52ccd126f2324cc9ac0d121da9d1a6a1206a73d8f146d0f0c7449db0398903434ff47c44a325fccc98cf54a1070b3f499bfc27c9d3b57e2754f036091b25ab525b330a1274953d91b40bb60e3f))))
(br 58
(k 7 12 0x9ea0641a67211553b6421ff558ca1b2f24214f192ab217cd1c29c85a6e428c90b46e1b412324649c93199c6df23f51b27b214650da08306064f60f2113b19a3848c644cc833053a41ca19073f09d9eb054e41d37218581373f306162e60f214351904a912731736310b398c691539071da354dc6e6b711314b61e26af93f63612669c3d0720e4cd4b0314eff9089b14eff27aa2a76335f)
(br 49
(k 7 11 0xff0f97ed048d91b83cd41131b7f88dad68246d079acf41424eb1c338f6ff8ca1a40d338793329c90b0e0f4704fe56ff8ca0e31c7cd4e1e1fa83cd4a9bfc4890a4c5214abe636ed05bcac3dccdfe4660630ced8389b54c7ca3a9d31c4aa3af1878fd3fcf91fe2e55f3312e27d2a305075094e41cf94dbb6375f)
(k 6 9 0x7cc3c224f99aa5a98c6c4d5e2639333b6367fc84768a1638a57fc643fe5634c938d90f1863dbfe662672146df71d)))))))
(br 82
(br 103
(br 118
(k 5 7 0x1153f50922b07232b0a62908399c48cc8536425431b)
(k 7 13 0x2321c636fd13a102c397c543893a7893d236286672540c24284f197871284f19dc348692b103338a93d849334251b92c2c2562a186998677dc550940841e427ea3333494489fa8ca42fb10a4095a4d91250c263611b84a0461a12a186899a250d12b4cd87072670911999a130b78cd448a4220e8492f7dc853a4244493b42d43218687da12711167da444cd167d92184a86362871b4350926684c2de31d))
(br 121
(k 7 10 0x2fd222fc95608b5126fb38c546196a7dc848ea4a3ec9b2fc7db2e4225426ce7591f6bf8aa044cc4ce7af98a87da4484a063a2b281928425333ee3a6590a7443e66204a19283c943357d88ecfd0f27b211422b4bf28473aacce121c4a14856b1b04be2ac349451e6b094091d0b58acd5254891d4951f25e27ec39ac55424f6430d)
(br 157
(br 40
(k 7 11 0x11b2373103bbb662236819e899c6e6b0928a5067a28b1b3c478ccc78c266a116489ccff76c6483a1616f85cc636424b4c2de31d0912d5273f6c27893d4d51d848d34fe830d28a868b4c2d0d8e898a3e8cc6c8193385bc48cbfe6a1022d51245cc41127320c8bb1da67a23226e7a4fcef1b2569ebfddb21)
(br 58
(k 6 9 0x389823068278a0c9e87186ad4849fa908ed81903425a6670a0c6d215391b09d32c85da244895a85ad8ca0c9d2184d0c86885d0486ad5338d8a0c66062d5e243441c2d3340e42bf)
(br 22
(k 7 13 0x712369113337a043c63e2568fcd53113342d0325a9891236869e27126620e12813bd94a0a420ef418688dc2c86a1759929334343894220d3390bfc50a04298de5abc66a892429a903282b4c2e4ac524242d0392a741be423c93110d3bd04e260840d2746d0f486822fe666f121afc25033d24214248c644a8a141c85fe0f2952628ca443ca6e36465254853a2172513d41c8502ed)
(k 7 10 0x81a9c90ad5091fe18b317ea1a5051d84c7c62acaa2909465079a9098e90313b0941d7f3309d196424c4e25a4a0c842633343d21afc250229c8da2c84a75833d20e1226091412b314d9c433a87218d909464368e2348833397f217f88ea329130432c853a11b83c74b4a067fc8433a865fc2502ed))))
(br 58
(br 184
(k 7 11 0x4ce3a9aa448db049abc48aa3a0fda0c9e1221327868226132725699c75197f899c243b5098e995190fd9e86f25c8599d0454ceeb58d9c48aa327c92b4ce3a9d1865a9454f5da0ff76cad1b27b4309fbfd09aacce3a40c5aa0e78ccc9f883d551999c6e6a424d33e4c11f73f13f3e6669ec6e8321)
(br 175
(k 7 13 0x4648dd048ebc498a8284884a671d21281c65fe465490a324df6849557696b3107eb044dc24ef418d88ccd4424ef1d789c48aa321f6818e9197ca744748cbb53a20735475e24d5333b63623699a8c49bec314bf4088b44cf5ff21)
(k 7 9 0x109465310b5a2c848a8918c94590cbc8a9338c93d515552d642465152ab2197be44349513a81b0a62161769498499446ca20ee4a9c613559093342ca378c7490885c75e21c50b2c62544da0489b6c86361c49fc861b41)))
(k 7 11 0x22b532623f45a8817dc5499c266a585318e91d3f4389121dddb09a088fcd51d28a8e8499de82ed90c6ca088941d034266a42499c3e3af123e113358c91b10645a365a4a61ad47338e8958fb4f6668b0cea3076cfe561133d27b3f99a0c4593341b0c8da4e42ff)))))
(br 118
(br 103
(k 6 9 0x17e46d369d09127e569505ca6c50d2a195729f8dbf40cea18a8a99269b126a18dbec4e9422e4a18dc2416361a849d9588aa8420c7b8aa76664d44f9469526c9aa6651a863707)
(br 79
(k 7 10 0x14324f0320e3e53a5c8c17fcac509226089126aa1838791414c6c690994424f2b9276bf1b0d39392748515818c12a681274b923230642ff958913049a8918a935609148ea744d5417c983218d9072428dcc4a9c561675)
(br 97
(k 6 10 0x12b1154ab1c146952863a8aa041fea748825b197ca0eff4a88124260a0eff5098c84845656c74d94e75081a0e9b29d223f4ff22b0341d2a207152070712b8ac854329)
(br 91
(k 7 11 0x81a1341485fe2064c6121d62a7163a542547da33153e64260a7413b2b8a8c72329da393f8e9fe41cf9206c73fc8aa427f946be4c498a544ad318aa3250e3b711fe3149ba2c84ea4c453b044ec1e7609d95c3c4ec1c455074a94e22a5d4dc0e5291)
(k 7 12 0x475194848ca431b0a326e373112fa998e2849b8dc5423a84a32a1ad82e448ad636fd40d099892b46c93a568dcd52f8a895a66a189b8da443fcb94a88548945f2630770ee952e54618e246369b2e56a1390df3385a5f1525a8cbe53a7517250a622749123690a06a18a88121e20636b90ee4da44a28918aa75f329)))))
(br 124
(br 103
(k 5 8 0x4ae2a9d045cb44ac553a13a409231556ccc45491252c156b0c4e841a0493099d851b40ab62afb)
(br 97
(k 6 10 0x12b8aa042669590bfc4ae2a6384cd2b217f9150918ab1d0d09595848c7666ffb898c2047fb055a3fd4e75091115569154ab06f2244c52569590ca49089526e2a47e1af3)
(br 91
(k 6 9 0x4650f18f1507fad656257157d94522a9d15ac73fc908c78a8c73fe3b719998c244ad1822d8ff476429525a9d99ca418ea2a53338a84a93b332d61ef3)
(k 7 11 0x475157dc9c7f9f65acad1b0ff299462ca44a3a8ad5e37330c7999f6435154856a22afb1f65acac9cc6c3c90a4558e2b48ca74df33b89d48d91b458950534aabc48ab42b65a8ca7667290ad11b5693a274c33328290ad61e15b332668dbec31d1b48ad62af31158d84e96b2b16aa0c6cc61fe4e8ff5acac5aa831b3a85391b5ad0c2761e86a36d39d90d22c90ad5e69f))))
(br 142
(br 64
(br 97
(k 6 10 0x1ff2b2628abed430897f84a942ff95851d8df61130941e8663028a554645507569d441e572908984a2a243454a52f50e0ef3)
(k 7 11 0x611e615ef37d8a145a5c216613ed473114f8591b84815aafa294f93bccafc6df7150fd95a764f4a314729106a1a133b8583b9129d10b4267e8aab425c84a252aa3998b7a4c17cff9998df624a8a9254553a9b13ac52123ee2aad12e9579adc42484c2cea20e7334e7618b0f42c8b4948ac25e69f))
(br 58
(k 7 11 0x3c43ec61a08cf78a549d077499093fcf15b879a548aa4c7d86f2127da4eaa425e2cf4e9c4109ad96d0ba08ff434e2194849f72d504c59084cd0b5b92667a55e2890485270967ae4798938589d33cb79994334cb75389d22ab713acf7d8959f69b29d8691)
(k 7 11 0x9544944849f628512633cc798a1458a18489d46df715092bc5214e883b14519f715488fb266ff0b8a2666f128699a17291099fa0f3b4a891224ad1099fa2a83a55e6b71fe0f144a561213b4f636a7424f383879a751b8aa7c458de8383692b59858a127612495094f892c6c9993d8dc244e8a18dbed26cf)))
(br 148
(br 64
(k 7 11 0x29e99c3ca7c3485cc4858a128e4a54d2725a29a8e671521a3ce1e3ce2a484f1456160b70f434799832127f0ba090743d0b147159985b22b0b1828aa764ab720e3c6161424553b0726a2862b0b99850c2e4acf1278692b49c509162a207152d86092b1070757a549b0858392720e9599ca38aa8642c3)
(k 7 10 0x13385cc44889199c544552229c53a5582266969169114ec19081b5e2ad145454f2950a79f8a745a444ab061620e29e7d8aa445388cccc519e74f4ab053ab7119214ad25582123151fe81b04b614f0712d83a2a890ff53b0642c3))
(br 103
(k 6 8 0x24309216928b984a7c26e16838896090b41d2aa321a3ee2a84ab413345c861646e1a8490b14f83ccc83b0d0912b53cce8dbee2aa1)
(k 7 11 0x974c4999f7150fd4c6364cd1b849090a2fb8ad7c4b8fb426628a9d4426b6988ad212a79f6a18abcc81a2a8490b1fa86a0685d0485c24ea48485a0640d8325243099d890c2d0723f0d21709455e69f1428f8a190a2a43450c843c94315b891518237a8cea21aad0dea326c28cc78aa85e6c3))))))))))
(br 94
(br 101
(br 96
(k 7 10 0x630be8fa948d9bc48de29484b90f1f12a44a7e36fd0a38d91f27e4e54d358c88fc6dfa3fc24538a70817ea5c878f890a5278d9d2b3f92146cf14fc2c25c3b8c69f28e361f2a39492b7892b424a74ec3c5287f50863538a714e8489f3e63263a984b50e9d0fea10c6a70638d91f3b4d69f9189d8ca7a9fc3ea1d46ff)
(br 124
(k 7 10 0x7ac6c3cc3c8684fd8e3643c4f9eb1b9894425a8da6c94add318791b7e9842529b2561e22d2d7f8ed26e3631c458ce96bfc29cb57e86f4dc6d132121e43d8e12d878a57bd061a14e7bc64458ce96c85fe1dc4384ce328537a8c428f21bcff28a9e3671)
(br 145
(br 127
(k 7 10 0x86a569927a95a2428ca77e9c45192a21d4a4e94f3ec29df65acf51210c83161b78edab9ac4f6331b4cc844e9193d53d4cbc419c6f458849fc4499c9a9f4c65189d31d06a10894e88b1fd4221c7ea2d4a1da7dcf47ed3d4681)
(k 7 11 0x97c844d9217a93d5444fa5e1374b8fd05e30d09d9084326de23fa3e46cf14fc2c868a731c32a4a76a853e20440bc42858e78c669e1f65ad8c2d5e26392586d463efd17f4f8d5266f1142c71aa7893163a7e9e4d51909b9ad4418e9bb2a6aed9787ed4c205368cc363f0904ebd4fda0a120de434f131a6d0b3f6ce1363c9e250c34a7a13214f84869eb749cfd26d8e1329d216f13f6570f))
(br 152
(k 6 9 0x529471b354c714a4482d5131f27e36fd2369391b3ce5e5063f092ce3f52714a3ccce9e3c52b1fa2649717de3538f93f0b23612a7978844c6ca39e5ea31de70f)
(br 82
(k 7 10 0x10b4348c8ff46dfa3fd41869c48591f43cff8e84c916f786822e726524e92a576921f417e899ac36916e4dd06128108f93f0ba286f27e3620dfe24f511e73d86a84848811c53a25ef386844c249da2c22e764eea76f0891c6769599dff21)
(k 7 10 0x46c50b1c20e4e46636ff1fe29e36fd1424f96e4da570f28646cff1fe4fc9c9b136fda991b236a12066b0921e43d8e16e9986a360fda0c343f937094090f1e70d1da5a93349d1b9ac24fd5091f1fb1b1e699a570f788fb0f39783b9fc9f93c250d0f14fc2ca1a6649c9b79c3ed297))))))
(br 83
(br 129
(br 161
(k 6 9 0xc141c44abc94cfc46490cf54a51d1b4493d4852983c344d6322be4225e9fa6c5ac1e52f10a351652555459093f106c192a74214879e852a74858c89ac641fe6b214a60eab)
(k 7 10 0x27f2514a51d130d12392a1b1913f8d9234fe1a43d3a46c90addff3d1e23c61a26c9a9f6422ad0d21afd42c4493a9b928accf47893a7b27e4e982a38cd3c26b1b4941b63627547199f89b2765efb0f199a4251ced9892128f19a28f12dc2967691c667a594869fb592b29dd55450752d56f3d9484cc9f559e31910e4f95f1b27f2928ea7c866b07))
(br 141
(br 161
(k 7 10 0x4d4948c19abf47cc3c3e63e43545113215788721292b044493723232435214dbe61f531fa4d88526ca612c30a6c2d4c260a1cc6182f73e460942fd39a7c839217d84866b311234d5f745182789f7598c85290991c84890617c9f6c94d88ec1c4866afb26676be4e214c2949e48519769ce173f)
(br 126
(k 4 6 0xa49479ac7c2249e1c489579fe8b142186469f)
(br 133
(k 4 7 0x1446e27d4e3e7323ea3)
(br 140
(k 7 11 0x20f332469f1873f1fe8f90dad8c383cf43e666839dc84a1e43dfe5747aa6a6ac853321a7fd163e5c47fd1425cc1224c70fadd4c51c36cfce60db3f918b79ce660da6325e5867e54d23b79ce42fb10f21b1fa990d1f31f21b070509b4c110a513988791bee7ea3)
(k 7 10 0x20e3fd0760a543b87fa2c951f5ea2547d83a84838ff3ed07998ff5a8fb41e4289112789ea3d4897f82148751cfc99a2e0e7107d3790f4841bc7390944318deb54483b8c6511126f3888fc34fb41d929b)))))
(br 133
(br 161
(k 7 12 0x788e63b2130f0a5a2a667ea427b9078fa1e771ee21260c852587d4c28ec14c4e69f0356421546d788fc294ed4393d060691d66a52bc444932d50beab2989ac651d084cd6328ea52551da2549978cc4e73f)
(k 7 12 0x8fd8c8fa1f531e283c8d330a9a6b19475215591d0a39fc65217fa1a2653328c3dc8c9aa424d647070fe3c89941c7de2511e21ed0741923305312e67b398c121247cfb9f98273519f4918e22650f9893f48c9189941c1e424c4838f72313f7f87b91a65e2d5))
(br 125
(k 6 9 0x1453f45593a2869d838b7adc2146f1f67f197fc8441ca38c96e496865582de665aa25aa41cb726a9fc65ff09)
(br 145
(k 7 13 0x1453c428e6a24a897e9535449e93d9abc4fd484a9a7e90adc9fa8e32ff1e21e33d3d5315b84853af9136f1a19fb0f0b77a830e4a89465fe4d48ca6af578919282a99319aa25ab091ea5091927e2de9ef590851184a18487128458e8e8907a8ecc2997e9450e33513222ce29b0b78fbd5e30d21a7e8d54d50d848b7bfcd51aaa1a764221e99ca44ec84aca8a5167b0d10e305093193e3547145cd5e307)
(k 7 11 0xf1515822327eb04a5112b784953252fd1458c85ba7a799888ca752960be484982465439fbc61e16f3d24a4f63b5b146848a37e87d22484a2d6f4f0c71f7f8f93f5351fb291457c822ce2f19ac64948f10beab3fcd59ac860f33))))))
(br 77
(br 56
(br 129
(k 7 10 0x46c9594153e470d1f21bd23a890778cb4a7a1e2655e48cdf19087cacfb0be37d3e4653d55286a7d15f215f4f29f3d83c841ae6f8d90f5445aa36ed6394f78cc43de1a4ea365467e5c47d9ae27a5f1be9f4127ea7d464646ca8b1e6325)
(br 135
(k 7 11 0x31e628924298a5a610a3438a54486f3ed3c262f5308a59e852d0c3d512f313b23378fb412b2a0aa60ef1d8d82059f5385837bf42f8def79189d0a1b3e1a8d98c4ea367728a8dcfde72514786898d94accf5e23ce5a31cf17b831a1c771be36b518e48d194b41be47214e8773e41f277a9cac958f9a1c8636ed)
(br 131
(k 6 11 0x57c344595e0c23fcfc85a468b2be1a3ed3a2d5ab2106321c776795f1b1e628cf305f45c8e9e28cf30ff235a88db3d86f1)
(br 133
(k 6 9 0xf1287214c5231e2909fc909e2544a8a82f1918fd0fa5abc51b98c7caf057d4c8b7e83cd174f789258d9354adeecf23a8ca423dc3ebc69e1f6825a828681a2c85f73f)
(k 7 9 0x28297a469d246c70a1c8e8af727e7c94567a471b0ed958c7918ed48c6f2bc289ae1bc77a1b3c90a6222428b3c449be6a7cc7e36fd0f1485e624233de2f38f8f10af17ccfa1bde561bcaf0ee4fcdea50def911f618a192b3e3646ca09168d8cf24b1f19e51d3ea2fd0fe6792f2f9418f83f1166f1165fa7bc6470d)))))
(br 80
(br 146
(k 6 10 0x3dd0943d1b1ee79a067d879c3d0336cfc4fc9d3791b2253e424fe42d29434c7274812fc8c84881a2889868898da94858fb8d840c2dee3d491bdc4ebce1e28c40a74aca6a611fe12cf)
(k 7 10 0x12346cfd43c4d6470920640e5e958611947898e949b6463c50d20691a64fe246fd1e70f1230db1f7adb5124844f61a8ea5255242654097c40d099a92142d0f0c637c7c909077ea1f2b03ee7e6f3993f185097893b237a884a42813c42ec354a83))
(br 64
(br 146
(k 7 10 0xed3dd0b1fa286f3878fb859234fc76a173181d546a895354be124d54494b4105b355122467dc259f2d262448fb3f50b67b24818af3de1e84884a8d0e43c91bf503648b29db311f73f1f679b3e422bc7b97e1665)
(br 74
(k 7 10 0xaf33c5192967896a3a90944c29920e7ea067bb0c91a3694852c0d0b90bb42bd1b7e85f236968bf1f33c9fa0eaf90bec918b72bc7f4488f9fd4a28290cbd31237350b21fcca47ced31c8c7d83f43c7f91cb52f09)
(br 65
(k 6 9 0x1fb2307ec7e47090ed14b0991c3c4245f91c1c90897c852314a6ac7e12fb15e47ede33eae47c84d0d2b8784c85f29bc509242fb9fc2c9090d9f92f43e620be8795e638385b8fc5f1be4703)
(k 7 10 0x46c78c8c79c3c186cf8dbf433e3647ced91c24918ed64876d0cb732c1c909e2649233ce1e1e32386879c3c2c6fd13af19192d4fd0f79c36b648c9192390c1c7889fd0e430b145435e676c3c53cde619da485f703b68fb242f348c3f61a87d6cca5f))))
(br 68
(k 7 12 0xf7adc348faa631df6951f68321e03fc8e1287bd50627c7d8af276868f92cb74a879c34fd07ed4e8f0f27f031fa819f71b92891c2491923adc351b2168489d31e06192c78dc96a26121e81830a5636425aa2467da36fd2470f26a91c249aa4b0363cc485a068f83b2760e264c32d686282650e70d0c22ea74c7418751844587f8487d99e3643d1b48d033ed8e514a81bedefb40c97c351b1f681b1e4b21)
(k 7 11 0x2556af1081b1d1b428fa46c5a9f676c84f14a94420c4859f254288390781a0c67c953a6107324a41a147d236425aa2128dbb58e5198895073418a24948520c825d1b43560e7d9086395b8697c63a362c881cc43998f232f92d3259f2510943ce61be1a4958e830b72b83fc8d8e48cf933ce6953088718679a0630e467f0ba3e94a8310733e5230a55e299)))))
(br 107
(br 80
(k 7 10 0x48c8790f8d84ea370f76c2c465358d9334d643072568c88b0a631a5e3625c99a2c999fc9190799a0e42ff1352a8ff1ff3316b1b3184bbfccf859233fc2446ec62368b25c8fa0ea646c87a128dd6c9a8ef0712e3f8ff1171b37b066606f60a0f292ac2252f1ba1bf4a0a5220e7a20e5f1fc7fa0e6a4fc831fe4b03)
(br 74
(k 7 11 0x16f0f16b1b0ed878b58dd0c7fa1e2bcc17e935182fd8d8cf306167321e58d0d54d437e88941e42831fe8391242430bfd6a3d490c1c3190b4856e894190f26a7f9fa8914387be47ea16cf15ec139ccc20e163b54a21a7fa647b212835b886bd50712eff5ac8c5aa622961a1ee4a13b270fe57986564b5351325ad0d3115f0d44890d1d354a60f03)
(k 7 10 0x8130483a16818f55ba643192320e7e9ff3321a7f93b032675b2f9032d4379169d1ea6a96a9938a248584fe46f54c892c0c85bf487aac282fd85941496070d1fa465258193f2668b1da6790bfd4a4cd0318319206306663061e226430b076c2e422870b879214960650cf51da37c6507999c53a83)))
(br 80
(br 131
(br 65
(k 6 9 0x30c3b5567f2430b13d52aaa294ffa2c64424ed1da849fe7647d8619d097fbf41292b8ed559fccf9d8fd485864fd0924284ccdff35)
(k 7 11 0x2aa22e8b190fefd1933526a22c7f7ed249a9338c8999fc8b7e935286fda497c3b9214d4774590d4848b3f9c442d1f2748da127ed261a4250b3f63a2169d59642514ed8c8fd0b43f52161c7e521dc7f27c4253eab0c38da1230d3329f1f90d947f89f186778dbb4a79da1dc5f9992161ca66a95))
(br 125
(k 7 10 0x678e23bc6c40ce3212422264f1d12e3b8f5418f54941352e20d1229ec767cd4c70924a4d612106cf25e430b1464bccf25e8d9bc67a46c74583d4c65f0d231a552e1fe7aa2463c8c3989d31e46711ea9a955071908da5e5e18e83102978f8c711644c6cdefd)
(br 143
(k 7 11 0x12144a7ca323293a5c7f186518a391bfc51a323d5233fc24257233f92544bf479a1643509182fda48e20fe899285330c61a944fb0431a6679986cf4a9dc8ca1a85885a96124cc84a6633a95237f861c342664f0b06f48e82466b30f15391c25ea545091e230d56c125230ec2424c3a8c8dfa83)
(k 6 8 0x92bdc27e36fd1fa3dd3da1a6610ddb0f0534aa4b0b07f1e2cf8587f81852a4a7690c40a46c78789713f29b1c465256399dfe83))))
(br 125
(br 144
(k 7 14 0x1cceea511b52a0e9f9824d4b7968811a4634b852d0483cd4cf1f0ab9a855cd44bd16162765e42cc920f358f93ca288125cb74e885a67350cf1f2173f55891c658e5f153339198d8a2c2d3acf09a9c43e6a6b799aa2768a1a7e7316e44a0e8385abc9a883cd4e2545454d63214ca319c20e8b07858a320d2329e83ccd6eff)
(k 7 12 0x474928af9ac249685ba24cf9289aa261219f3511b3fcaf4499f252463d5457c99f1938d444492e2131f528f914f40a5c3896e892787ec2c638ab274e3192f885d1533112fd57d045a8519dc5aa1c40a5c4bb1e3e2d52f16a518ab7ec7c9e10345354c72acbe67cc43fd25999fa16f1d3f519a29094b4678bf3325a18e33454e94512585a055e2371f27e96bfd46c1))
(br 131
(br 144
(k 6 9 0x35906611e6b51461ac4a4d68b91a074f0358c3651e735a3c248f88d9dcaf0c697a3a52c31eab2aaa4bd2928f19077186ca94ade5a585552863fe976d0612fd3e6b33)
(k 7 10 0xa79868e8ed948c3252ed7e85b9fb4916f2d4d6128105a95c3254681948772d4678b53ba8c9f8d9aa204a796a769c557310fd4592d4d44ec6457947299983bc6c21e4694bf5864744cdff2d1ff3584b0448c91d161a8c92b1d448deb6598859612a316548d6f33969092125a8ab99984458a399a12759a851a474f0b228cb59acce52f1))
(br 143
(br 65
(k 6 8 0x132f124e8c96f0f24278bfc51a1e908a2a7e9978c2c3c6a2494ce494c360bf40fea50ff44ade6654c7acfe16294b728e4709)
(k 7 11 0x1330fec3246a30fe4b6820fe51a66a2908a533c4c96b2378c34339ee264b58d8c360bf429428b06763d6828e8fd2dc7aa8e4709182528f95596a2125ac6c679f343318fd4746094af1398c142d463c45abf460acaa0a3b099989998490a16869f5e60b58d91960bf460c258677))
(k 7 10 0x14afd1193f430ade4221ab793bfc4c921449822dcc21fe894364f032423f8a5102c1579231e290cfdfe3c59f0b04ea52c1928fd3fca52de660f2b74c87ea0496c85db0f09f8d8cf0a527ce62d4c6f78687ea32f716f291fa7ca5333236288c240a42ed8783cc3ca1cfc4494a730ed9fa0e1677)))))))))
(br 124
(br 83
(br 161
(br 141
(k 7 11 0xbf43c5f91926c9cc354587d4c439570304c956711326498cbe324ab0e262a64e6294994d8a2c64aac844ab25864cd0d26a2d4ee56632ed20e5f9514a5364a5338cd150f3f2062988ca44891da4866a952d4c657d3f1930f12242ad4a89db214d8992244ab043b47a1d4de9115664885254755a985fa12a4c90aab2d4429458a9f)
(k 7 11 0x2745153d9f8c94ec449f8514a4b92ad823151d5153b0713e83a3e47c9497255c1d82fd09e89fa2c8e224be1af709ecc4f27b8793de1a1ee995c88e9e4c15591d435450638e911a2ccd3b0f09ea664ce6aab8c860aac2967aa2a76424665303))
(br 95
(k 7 10 0xf725e18ca39fa2afb12286a524e87fa947f9729918a8ca76427b822d92750ad60916871ee997ec8c2ad1626d3e294439573526cc5a982658a9f18a8b3ee461369951c6c4d6329492120f199d89aa77079188a955454c531a665e1299fa6cc545421e6297bf441d0e0e29155cd63703)
(br 40
(br 141
(k 7 11 0x1da7fc6469a7c8793f4bd3534e1a4348922c9aa7c3a986558ed4c9331d5355150f538cd6c4d899628ab26e622249527ec30852467eab22aa29da998cbec579fe17cff2aa8cb0c76a644489b4d52ac99f89b10ac54fc1c6198a8c9198685a947518a88710e631334a922ab27e6b1f)
(k 7 13 0x3dd0f21eff21a1da4490b3d4653187b4c2ae7e8abec83a5208520e95609176f4fdfe1458cbfdee1334f4a448c362a27cc513294adc65a0ea7a62d387c8c16f0f26b079497241c5bc7c1e4d3888955bc3d5612ac12bc5ba2c9ec3dff330c50759ea6b197f8912657253c948a7cd6669dc1d5703))
(br 172
(k 7 10 0x9d46cc1232710964651f46cdec923e41e4641d1f8da7c86899c653a40c5c93b231122d5231b4f81bd2244c6d861230d23eb922a9d12247c971bd131b6498c7da0e45491a06122a599c653a5c88ac8e1a063ad8f4296326f1ea244715292ac911f48ad636872069d90341c42c3e6613a60cce3e182850a5215826910a6120e8ca44879c44390a48c7e36ab)
(br 183
(br 29
(k 7 11 0x112b7222909034651b608c1236796189b236d31fd9248d3e7511232426e36798888db145292afd0f254d352cc6582872060ff0799aac466068d8358df1946e821a72312369c3c8cc0d1b9884f90f191363f9a67988891a067da37551239e93346e3f4120699aa627eff46c9d91c664299)
(k 7 12 0x2d49ea8b190fe37b248da7c464fd9988b9189d8190746da63fc3784fa0c6d86244891a63fa543f9fe8b64903236d34f9d49093127e8dc86aa46c69c449ea3f21a093f0ae3d4df1b27e81bfc9d8ca643ec879f71d466664ce3e485395049dc648fcd636ab))
(k 7 12 0x1214bc7e84389d25c7f4c8b93fceb63908791a6750f28787c8c3fe4621c88a429997c0c2e4ff3a8b93fc3cc448fa0e8cb050e274b93fd3214f9ac1d57330f230cc92469f3a869224790f2c1439314bca3c65411e5331b))))))
(br 101
(br 76
(br 141
(k 6 10 0x21c6f2fc3797e47cbf31d4618d3f1908f8894adfeb54385f4b93ec513ed30c72f953379113b487c8cd34f8a322a45ad44356a8ab1d7e9b)
(k 7 12 0x1172f25a9e863a2e9f2314f5ccad1f889234ac5ba328b2332d7fc848c92f13ba8c7c50e8a8f81c526b77f89b5fcae1a2971f88bdc868959e72f47ce64cd2f25b1f63c54639194a9454d8ff7a8ff31ce24641bcc69582bc8d8e3cd234fa6c3fe564f891a6c8963ade5a23293136f31451132d63d0dee4ac814a42789395ae5a70f))
(br 82
(k 7 9 0x103211c5331feed2d42fe363f5fe4347ebfc7ea1e812d846cef411feed236fb389d4959f64085aa3ef786860c64f725630646fd7f8771363ba2c4563262bec8c9119595f3bbb448ad636870b587a1af3)
(k 7 10 0xed1da7d91f43e66a30ee4489118a894b92b0c75fc6caea362550d949e71f0914865279c3d36b50c74488f83cad61e632568fa4648e1f290b58fa1ef34dadc6097229f233fd1b4585c9197fc8caf857d22f53a8319a634d8b571475f43c6dda9f)))
(br 92
(br 125
(k 7 11 0x5244cca8a674f0ce8ea5b2b067a08b199e6b1f8889acc44ca5c9a98a8183c8449824d5a519573531965555453d451957353882052eab15ea2a425aa4c2d6222649390a1d8a132439033f1272b0de6798c67a3ec74dc6c25e878d897d44c5888992ac31b264246c1fd6b117689b286544474da4e992a2ab9685198c57857c6dda2bca32b6a28711bafa7ea7aae6b03)
(br 90
(br 131
(k 6 8 0x79a5c3aa6c438909da88a54eeab033a369b34e8a21d2a991213387ecc4a3c852d4c8fd4b44dc6d229f)
(k 7 10 0x21eed4452aab0911d61e930f6288d29f12b7b92b88921818874fc6f12a1dc7548a7e361e69327c30a1c27ce6378fe9928a24531486da7587a6c569ea49c7f8682ad0a43c6dfa11b31a769f07588aac3aa4cee18c7b8ce931fa96c8c4f86f4c863439290de9921a7549c6c3dd1b5461a9aa42f34dc7c1dc3a8877ea7d220c69321a9b1fa7b10346d3646dfa87246819fd32bf))
(br 118
(k 7 9 0x305fb2b04cafdee50c3aafc62cae071111d2232da19ae4b450e5a9b95c3c1953e37a1e24c3f4ca9f12aab043d549f7e9455061e9b95c6cb493d4754513e4892afd3293124613e918dcd592091558953fd0c1fca3a88cf27d229b11b48cd65b07)
(br 76
(k 7 10 0x15195a468e93d90da481834e629b1a6d7878bf8d8a7a6c87a06d72fe435517e1370f9592f48c47d8b21243032aa13e9b62c3e7a1a72143dea1697ba374325626e375186d044ad078190713e2ec0c18cea7a9c68617f45256953d64e4450743c8790743e9f2317e4a4551d4df1b030d3d2a4285fd3ceb034d8b5a9e9b35c26cea429ea4ac1da72d)
(k 6 9 0x11f7b89b8dc347a98a6b8814dc3c4a87ab24d707f9ac1d4607b83cb46ba4c69b253a23e7fa142990a932448fa0e95558930eea318a9d35cdf33)))))
(br 74
(br 125
(br 127
(k 6 11 0x28b1904991c2ac9323ccd5e28b19122a8cd52d43c6c4ad192c8992ad0a4adea52e5a2ae6a26b190cf4f7696516f4f05f8da0f55998a0cb433cd63f21)
(k 7 10 0x2bc90c0c26b213396f1509b5783397e4627f1539d142dcbe3a88ad15e6193454388cc859e9d0a2a6b1514557c0e563ccb733ca79e64860eaf9991913583c8495a3279a6b159f9111235128254ccf218faac43a5e2ac97056cd48e878f82450ea52ac439564cad4be1cc83907628af91e33330ed8cc855e484498715595b352b24495547d3539c64399222253f90a6d9f1b))
(br 107
(k 7 12 0x47483abc67a8c28a52b721e1a65bcb490cd60eab111999fe2dc9d3fe068b10f21e81add231cc819484b667070d339c3d5615147e5ab7242fd7f828bf52d25b2386a645055525c8134c1cea694cae1e24287cadfe3fe46ed)
(br 131
(br 118
(k 6 8 0x55cb52923a465fe1cd232d652fd22294c0c4a5354091923294dc52248c48ca426d2238cb438cd6a217c9f1464fb3e631b)
(br 153
(k 6 8 0x14324294b4c47e322acffaabf443d2394a2248e33450ab1fe86444c98c8b2a049d2ada62acff2cb295bcb4408af33e5247caf15ecf8d9fe25a8fd45111fea7c855735)
(k 7 10 0xb733cfd2472140c8ca3a33e62889514465a2acff9090326288c3c28bf4818ab69c869e992068da6a1fe992ac87309351fe55cb4a8c6c5bca5223ccab1a74f9087348cf340e22b510d95a4610f237e8a2a5b2b48d4390929818a321c279471435596b358f9dc4d72a1cc8730abca3838aac799ab3e36c3)))
(br 143
(k 7 12 0x2dc96a743baac21a8ad46322630f4ccf2267514865a1369396e7fcb50da0a641a652435e618c136c98dcec8dbcd3e21e595358d94488bcd263250e444733fd322dc5ba227755ad47e87f93a7e1513ddfb0da1877518ff21a504a8cb5fe994a56e1417ba5b0d798872425f1565a9ea2461a434b57e9de36c3)
(br 77
(br 167
(k 6 8 0x8abcc8a85799e9386cac909fa2d4998a8994353f232423b53b0316e4389d4a5da18473434288c23ca05330f)
(k 7 12 0xb53b65e9f93f230773b59e1321e4a2b53b53f1b13e13f1b5a91b76c0c398794085953e43c6d6a0aaacb2d3b92d4853f1b76c3c5b846d0246d2643d6e6121b11033e8b0f408cf43e1a24e376b4c8184949461e9321eb711b28a7c43d1b434c243622995a881a373f33d864bcf707f94c0c5a93e67c6c25b598dc3ddb2b))
(k 7 10 0xab2dc6794a5b9568b09f97d6e434fe678671fc3c8f730a42a8addfe9916e1ec2be42b77fb0c33d3a43d561ec53242671eeb77fbb45a8ab76864926b5868ab09ec316b2f222289da9f10d61b3e3627c5593f2113555c44619da5a82488eed4fc6e0616e64ad44a6965955942bb61e77))))))
(br 65
(br 125
(k 7 10 0x20e54e3f6318e4ecfc958c78f8a518e999fc5457857d153a63c0c639197f8ab31e0616e8116f5323e93a7ec78aab431e3210247d2f4fd33110a544933199093f24e18e90d4e3e6715663ade2a2949d1454850263a649faae06c5)
(br 76
(br 99
(k 5 6 0x10f40c429334ee2a4cd8b1f18a4c543769234c488d0e06bf)
(k 7 12 0xb72462bc3447d8a4449156bfc3fdae40d7e44487a4299ade3eab1338f9222431f62838a23451da81a47215fa743f99e7f84e9ff036b8318aa628918ca7495aad7e2469dbf455c0c9799e7fcce0e8b07e921aab5c37a6c93afcea49c6ba0e8f99c939fa49d0f40cfd6b8794dd0c1564ebf52867a6c96c7cbf8a90f14387921445ff2b090c8e228a92181afc43cf2a0c7d8a81))
(k 7 11 0x15a21a5150d9da054b230a55f89d6bc0c819036ba0e294ab95a2c1029d0ff83a2d5a156911fea5102389a622e329d6bccc1feab12b5b99e9b48887cad070bf3a8bf43a046b9215fbfc1fed7998ff43cbf95aad4a4648799e1c493d157f2b11181867a6e1f431368cc1d3aed0ab5289fc8d3610d31d0e246532322a45652558812461a0fe917fcad5ac3)))
(br 56
(br 95
(k 7 11 0x3a83a93f8a88b9abed56911163b48b55895a368b206475458d86393bec9794595bb5269d20628b1b28a55c0c9ec8419503157d8752ac81a1ddaa508ada445503a9a37214088124c3b4f50df458ca2d3a12676a2c90a05560c7231114be563d6369311227a8fd0646a328a44692146599ec0dfe1034465aaa9d42874588b148c9277dc558e99)
(br 77
(k 7 11 0x33c1de366f0fb1bcca515e6b70aac862a1152edb40eb6d90a068a0f237abe361bc7922a518683eca31563a643281fc6f699ee81a289930e1a1f6971dc3b9be36a522a7a845d15e61d47dbcd2621eed276799bd4a121a191b49bec8cbb59e9d)
(k 6 9 0x33d3a6f22c86941545fe990c35293a2763e12e2ac88a1ddaa50ab45a742ae62207458895590a660e242ab1156382fccc3f9172155a6446d0e24265408eea50974c88eccd215588b18c7749a75f6c5)))
(br 47
(br 77
(br 182
(k 7 12 0x5687331e6208b3b50ea5889e446cc7988c746e42890499b47f23691a2cae4550f445213ec98a2290c8c8892f47d3f90c6ce60ed3cc6c7d94388c8d8e9913e275f6175da1e6949756a1f62533f7a8fb5a9cc8d94391b1d322d45311b63a64ea911f68f87dc860e48483bf4264fb5b9e715918a194579a64ed87876c1d431f6b729ead8189d14c61ab490922378a23ca663681)
(br 164
(k 7 9 0x27430d5a18c7521d6a2368721a8dbcd4a790c216a612b83cc4487a36613991b2872363a646290f46c873cd4a40c8b0b63cb0d5a1fb414b42098a794ca043cd9246c5bc55f6094975ea228eb2d4c8949742291b4a4baf30e663a64329d56a91)
(k 7 11 0x10723e4348131e46fd0b74be4647de71513a8698ef70b510a40bb431e8696a66466989d10299252b579c3c16a61428c713e7a9921851143ad4f22d4614486110a458da1266d3095c91a62c74c843a9431d86ad2a61bc51308c53ca6476a75020f34f8eab513e2159eed10263a65231b)))
(br 95
(k 7 13 0x8dad51240ab45aa7c559f65aa4440d234f8fb46d261123c92240c8d1b1fe8dc0d0e5588aa36fb79a944988122ac131845b063224681a2c6090290bed8a9d08c98a7ea4e3646de60c6ff204c718e48a764640c185fe4093a63c9c81a36fd23688b169211597bcc4c521629fb1b090c64fda789d205da7dc8eda99)
(k 7 10 0x116a52744093a991865a83ca949d16a8912390a644c88b27c998d86144d6e0e18222c8740a94609029d27e4551b99a4e4fe42990c74c93a897db145a8409569911155ad4c326624cab5a986778f93324679a064f47acb666990ab2dd2288ad4444814cb0e0e0b7949ff3326681a2c2054a43d337aa65aead)))
(br 164
(br 77
(k 6 9 0xc29d0755a8b530861ab479a948791f8dad622790ea3c83aad48698e8d9e62212b48d1f3fad431e1e31e367930a643cd4a1bcc3569414b4454fe879e53281)
(k 7 10 0x21d0260a945590e9d0ff1fe229911b2758221c379f69d409dc3f4cf8da228787f0b548902871862456a778f933264c32d4998915a986778384eb049120481a2c2ac9da1a063d64e435fa996bab4294ad3c83b90ea518a9d6085694b2722a27606c5408c53f481a472710328e4e49d8a7e9ad321844eb042964e475114558a811024342764f1111562a04d69916a3ecb53fa449abf))
(k 7 13 0x27c40a743f93e7fa644f9fb0714a4c93a890fe2650e3fc67c6e0e31cff13a40aa62458f150af244b54984591cc518cb531c31a450f1b7d90f274ab1337ebfdaead22248e3228a304914e98f1910222d3b11939237e8933ec5293e4e8814cc8c7dbce2a48cf30fd3291944a4e36bf)))))))))
(br 99
(br 101
(br 76
(k 7 10 0x2bb0911b7fa1e1be13250ffaec748491f7d9e6970f3236f788838bde1e24e8f9d51125ad53b6133121e2fc90c65f62372512162c7493a3690c65fe4b51d24e2fe8625632ed849413cc8c85554536f10d5a8c261b23095a4d1118a3b633537b91104fd3e93277991948448e4ebf0c599a4e90d3df715)
(k 7 11 0x1351471d0fd4263e8792743de697028bf54644509222b53a9db311225aa3a2862276c5476888c7c91c3d364549092240c748a92f1122aed4eadc23645bf4ff22b093ce3a4543ac8c1431593bce2215f98a2b1b1197f89584c8dda9f14621ef13fcf33b49191f44c253e23a91bfcf33b444a8c7ba6d22212890ea439e6711157ba6d6a43c4b503094647d9e697127465fe7d9e7230e28cc553ad5))
(br 125
(br 103
(k 7 10 0x8c89b8dbb4508a3c6d3626dda26dab231faa1c748d826719769c414c678aa055624484a2a815682b52b2369b0cf4f8aa054335143465565c84a88348cd55a1ea3fd0d19106388f753d033550829c7d2350c1d5724d4e22558691c6d3711)
(br 138
(k 7 12 0x30cf3143274cc2055a5089199c446669192a4dadc2866af32fd3c2866a30d233ccfe2ac23295558ab50cd462937110ce4644dc6d33231355098af32fcfc4d536419466184d95a51cd51143817d428116a19c7f50c44489431d55888a3a4452a51485331f122275020c679a847990e9d64817d02a122217c719aa455629f0327e26e372324e48d36a33cd32bf)
(br 145
(k 7 11 0x518b72fd36c913626d86137113f5922b48fa6d6e751364455a2427ed3ced47ca185f2fe369d28d928717ef3172147194a95a25525448ff1fe8fc645ba86ad1fe4b5253f63e894193f1fa84c7d362865b9fb2b24a8ea2450d2d4967e8fa6cb8a422dd2b192f8872368b28651e369b1211c64e24a634da8d7e99)
(br 75
(k 7 10 0x49c4c9aa2ac997686a932a326b3384a234f1aa9a8d53b6324847aa6a5449a98b659097e233f23223b338485bccd3f9083d489464c6465865f8dbfc21341475321aa4ce228ea54444e22648129b15571f)
(k 7 11 0x648ed4cc649a9ef110ea4890346d463b4754d9191db111371d4c88c87ea04758fa9e951023b50e46cea9b0ed8c9218e87516e2fcb929e4da568765236ed88a64bf312427e9033fe4a3f4819e67fc959225a2664b0910e49533196a8a10a343b540c75f3cd424645fc6d46c99a89916e146c39ad6e3a89)))))
(br 95
(br 138
(k 7 10 0x6aa743dc716aa24494b58884dbdca7a4b036aa44116ab38a841db35315ee18b253b6064d6128114610340bb53a48d3320679c9542c9028ea290c8c51c6dfa24d1b137237b92f315e609ba7cbc4d94641cec0e28725e9ba292f4469e4846d9dc945194f88d260699)
(br 145
(k 7 10 0x40d090b9a0a4a84c74426e279c444088720572ed09b5a95a0f32fa053ad510d4e942464f72851640cfda790399899887a8c0cfd929dac914379a1a23690c64318f641b15fe53d2d2a2a7c3498bb453d3653d678c98b2581850ce2ed11950c9b418e2d51aa88c96121daa0a4a6d1421b682212ed31663712a220e830d16a62c85fa99)
(k 7 9 0x24f1d4642ba9aa4e36fd0d59ac244f9ee798f746cf38688da4e9902064af36aa26133f1da0b549a66363dcf3888991324d512d53b612056bde6a810fac90be5a92962921444ea4452524b51316ca99049e225f4cbb60731)))
(br 77
(br 129
(k 6 10 0x674f8bf4f252445293a8c32d5924bc7f27c8797c87cac318ce2fd3d3214319c992fd3ddb311924ed32265da55d478883397c264a133a7e9f15)
(br 145
(k 7 11 0x3e96a67b24b28952d4558f925a8a6453ea22645cad63e7511d0f3454c96a20467b243ca664b0f19e494b511da094392a64ed87876d24a4c7e22f71ee1fdda33e9e444d512540a1aa48610b6339452a998fc242648787881324a9a644cbb53e3244cb0c5c932ed67876c3e5610e224ce4a9729f2861d4873396e5f099a891684b3e9e18684a04254a8c365299135a8b263efd)
(k 7 11 0x88a2a0cf4cc35e24a48ab2498a2a997e929286454cf49b247ac4467bb61e3b4354a1a64b79fc3476c3d150993b526cf7bcac8aa1e1dd9e618c30ed4455f98a7e9f28e7b9db0f0a2a5a9ab0e227688126492b244c6a69aa42ed7eb3e864c51519230e22f50cf4c8cf22a9964bf63f1b)))
(br 143
(br 65
(k 7 12 0x16e869fe4641c4b786a2af724eff2a28aa62fd4c9113fcfd61cac9f8678a661c45ea4748a99f112de127fccc86a6620487928b733e120fda196ead61862a3212b414956ef723286bc45b8958cc24434cf496a284bf53323)
(k 6 9 0x1925b9473b2ac0754ab0d5a3d43abf46ac25462b43f5029555cc44ccc388933222a178a122b5facf22a4947ead5098d8ab21d3f33e86192fd3fd09518ab3fc8ec26661465599e95285866b))
(k 7 11 0x16e8abdc316067bcbc819fc1db197bb3c7e96e07927666f5888b76a896cc5153c46296ef73f53218aab24e8ca75db0f1aa5093a494a8c351d4c85b97d2e49c3d9561ed33193144455a17d32b79f8c307b4be3250545545fa62a64a08a0bdd2954532b791bfc15703266324755ac3e621ef0d26676c3e7e23276c3c8cbdd9e77))))))
(br 129
(br 131
(br 148
(br 118
(k 6 10 0x1232d4539433509b4c96a30d434921e2930f238a12e879244a15a9dc4c9424184f6aeb18a1aa95d4e265726d1232f89b41935315728121e222af2ab0f2390f918c9292aaa1c438f63fd8d6a95)
(k 7 13 0x2c6324db4705d36d0c5156e64cec4389b2f89b21d7253844922b7136d514ec93b84893250d245ba9d163252ab529224299204c916e3f9d4b0a87114a8833144ac662a54457c64c50a74eade8a3048b2bdfa12b2d2c2b6cfc55902bf142354814aabe6b3312a5389526c86a9e5e2d45387525a814dcbcbe17ca711143a555ec3))
(br 118
(k 7 13 0x5cc8c19250a7e6b1b2a23566a4d6370912a4c5364246aa6e76204d5978872bc9f14281040a0d422bc871c52aab3566b1505113d525454d9e44ca846aad65e13662d14a787fb1cf64652426d733d95862ae4ab988c52e462a04a3a9e15671a1a565b11)
(br 136
(br 158
(k 7 11 0xab2949d13a30d368113a5f88122c775094f2d5361169db69c45f84e9e4f156895a46879e4b54d89b50d244e9424254a48d0d20532830ea4c8a14e875265e2295351173348556a7109409aa424a72d53e0dab531532b9)
(br 138
(k 6 9 0xc33ed4f4cc96933a2a740d343cc67e17f619995712b59958a11c440916c5a7aac123355f949568a798d36d5)
(br 153
(k 6 10 0x2323cc87278ff5116e62a328b10e8cabc8ca745c94f909025b43ce876118a4ed65511568c98b4f4acb4649aa408ea79852bc4d52e50e2fc11d2aaf55863119b8a1cf31224589557aae9f35)
(k 7 11 0x978409c663450f31e2a5354ab3899290cd44e84eb144ea6ce22650620451936752ac9f265723cc434f1a1a6438aac5b6127da9e7517278956c52127da752b2d0fb30ca1a92a7a665e8689113a4c9c4832e42aca7a64c3a3899a1a565a4ae6b51))))
(br 154
(k 7 10 0x29d3e49151488f350c3417d162434f2bd2aab2368ca42a8844c652199bc44ce463ed098d94353c8498747155848aba7cce4253ca7a2c434fe285470910ec327ea3a9efb8aa04455222048aa448a46448c550e1029b12aab1f65aa94e22449b20c5461299a545aae642d527648cf146c5c9aafb1e2c3a88d5242f1998fb29cb529f0d3562ac9)
(k 7 11 0x42413f4591c64a2a37151095453d918f197c3490853d0ab92663c4b94c98695172b59692112a5acb61a4bc96ced1b8ab2499a124b53d10991d461a0834accc4fc8e3226c4189b38cec206c2a8cbe2a26ca7a672307720d2a5c9474dcbe42d5)))))
(br 125
(br 145
(k 7 10 0x1464d96ec911b2754a17c51936bf1727f648a31021fd2a36a929b6a89b2fc48a74b913a5185f1fd3624ea35fa06e2750b9a79462a6a51369d2e65e4bd3f8da1c4d89b5f92717e914e8438de830fe9b18a5b91b4d97c62afd021fc3b4dabf29e49cfd5f9365f5c836a6d27465aa99)
(br 138
(k 6 9 0x7f26c137499594599a8e13a9ba78afa6c4c956c59fc44568ce5186717ea35586728daa0ab4a90217c459c4815fd7c294e2649562d49143cfe3735)
(k 7 12 0x264c924a26aa38cb549a9da324a3b563221c4da6a62a045450eb915a4db56226d095768a7255925c8b728cad4082fa042fc9b36ae5320912d4954d6228ccfc8cd3d5731145a09317e86a8ab9ac96121ee6a957358c94f49d1b4d4275db2f908af53c5fcaca293a21ced6acbc5fc6c2d63626cc54e876a7a876a89e9c5193144f4e262cd5573f88a941fb1b23290a4a7eaae8249592085a789d97c85dac1)))
(br 107
(br 106
(k 7 10 0x10d117191325a88145c844387142c9b4cc9490a1a42c85a664b7705acf622868a5266321fe990da4f54a87929414cd251464dad49994cfc4d94626e7a1fc99a4a8326e7628c9b24a959488ca8c929fc928fe37a6d332314f495225a84dc4471222914583cd25354f44ed3f4dc950315)
(br 82
(k 7 12 0xf11e33513a29ea1a050f2524a939214967a24e90d3c4ec3cef4127a21e7fa7e3c69ea1a1e224d42da249b4aa9c4d871438794fcf146ceeb523678890cf5fe8686f1fc4666aff3a94f0ff3f25629e32ff43a2c46e624652109b91a367fc467a2fc9b4f45fa7f1b13d88bfca8bc45fa764a544f127b4127e29f239ec461a99)
(k 7 10 0x954c451ccc4a89d256959987d50d4e112a75aadc183333a90d4aa2a50c9b136b7928a32bd314566a811728a91522aad252434ea9512a26ceab55bc4486a4a4b5254f4928b59e9b6222549e8b786ad47fc965211b7ea4a811731116a92ca6624ac222813a96b3d10a4f5295a92d25a8926d2b0d1024aca79371136c964699)))
(br 95
(br 82
(br 64
(k 7 10 0x15f3326aa1a170d18aa7c544d851a6e9e5a68659c4dd3d4343842e9ea1d653579c949e93d243434189aa4f3d456924fd6714693a164dd3c42d0e5a533799574392c244867a21218a6790cf42ac35064f54349cc5a489ed0c44667270a1ac94f50e22a0c2cc592a644ee92919274f462cc52b889318a898a7aa19c49b0cac5908ff2ab5318b45216a19bc5056993a168513a7ba6e4aed)
(br 79
(k 5 6 0x48c90d0c3a90f4918a4d844a6de6112fd26d0f2513613b43438c526e76a7)
(k 7 11 0x12510ea72d416a46e473d9088520c990e260a1e4a10e41c8e32ff1358ca4af122a24454d32769c64ad51429296a538a1494a74cc3443438c8438c66824f50d1219e9c438d26125246aa36715a838c446a93b2176855d0c9dc852f46d4e1bc4b0711e2c5418fc3c5124898227ed546ce28707f3c94238aac508f1388789c4c537bce4a77)))
(br 96
(k 7 11 0x3f4989573329c858a1ccd2562899a43432b4a1921a7922ab29ea318a9f9aa045194250d3a45495a864d49a98a81a7c855627492a1462a053eed2665190a768539d5fa3c66a274818a88b1468127c40ca44653a4fa1c40a52788a37f98e4ac9)
(br 138
(k 7 10 0x768a1649944c89b64a749a899285da2af2b53e22ab0b53ca42274b53894f5244dc9522d51da29ca33b53210ea72845261a996484954990a64916a9b44967e1da6aa23259589d12b88aac4da32d5a7a7c4467a3551b22353928c93550925eed14688d3eda14695cfc799474f8585095a51d3e6a2232505188d3d8a81)
(br 145
(k 7 11 0x24e85a8c4ea6c4e8da274a310b929da9b40b245a8b586892a453a435216a8a2925448bf0b315024a429e33451295cbf429cb9a0c345461ad50b1d1642ed129173513b50e53e172536a6488a1a7e9da55d3f9289e9da6ba7a569f)
(k 7 13 0x86a648ca4a86a6ad51359289928e1ac921a1fd3328e4a8113d85a4a12594a6424499a8b5493935506164d652c9868d521a9a9aac98c9b44f8c55589f3a84fae5da27d922ac31622ad27d0210b2eaac22275558755ca7c2154588a4292a4e2aa7521525859114858a814c84d5e2c918a9aa4a8144818a9f9aa04928b549652992529ab244a532133255cbb4db31)))))
(br 149
(br 59
(br 82
(k 6 10 0x62a16919f93c3c8a24d4fd5597c7f07538942b50f146d0d3a9352149518b5955b0c558fd3149b8d911485aaed)
(k 7 11 0xb70fa61a04253458c9654a64a16b2986b24869162ac9b9289b5ab544e9424b69e8790d495222849f5a89f4950d25292b54db1109d27ca19285ca7c9d156a188bb44897221e27e6a7d25290b0d024a4b927e879353169eab888b527d924bc4fd2aab27ddb3113f43e522759225227e3655a844fae5dac1))
(br 77
(br 92
(k 5 7 0x3545061a92a229929e4f86d1fc4ca7d6a4bc7f2229f76cc42d4ed4385f0da7f4c93f23)
(br 136
(k 6 10 0x3fa9457e931516aa0cfc50525918a146c76a7427d22d5186818a8711e29952d642d4ed94cc424a99296a23a935545e216b153b4756a9152953b4f)
(k 7 9 0x264a514af11154cabc17e52455216aadc4d5e248d156aa7c455924d4c97890d48427d13250b538923156ada448532768ed3886a92f76c8d15242a5a48d52366a9e29922a9fa0427daaa592cf4928aca64812de5249592099204bf2909f8dbb662102c910d3c4813fa649f19294ade4661)))
(k 6 12 0x13276cfd0f3fcab2944eae41fa814cab4649564c84ca548b529fc0894cd86764364e1328109fa053255a54be26440861a09aa88ab42ca95feb7081929821031512a4566a64b04fa276a52ad16af)))
(br 83
(br 161
(k 7 12 0x92bb455cd49a864a1e4a4bc36c953212a8755c4417d2a24ac9448a2a64c936ca464899325e2264265369f5c84892b1113e990953bbb5573109f09f8da1e2ae42777684ee4a9d3c43b9124aca592c109b4f9119f88724a90a64484ad464ea4489f9b67a498689a9b436a65e210e9d9dd3a444a7a7e27485879dd56a5)
(k 7 12 0x13527b234c51528a1c91a628a9d490a4a98a2aab0b94f9311823dc9556ed25e21b2f2892109fdae6b194447bb78144e21c4a1246770d3c48c8eeabaca943d9234c44cd3b193a897bf44561b3524697a6c9aa4699c650e11524c3492a2a9d136b99db242762a919193c4b99891122428e82ac9234352588c6490a469792378a6d2a4447f9e289051c8c7648d3f7f9e31925e5c92f78a6cda99))
(br 167
(k 7 16 0x4b44099288c943b475274be8c92f1ab3b9081c5113c4812fa1c9f1bc79cbc789ab3b2773f92a9412b3b44525a9892a94c9788649da42d325f1327686d88a7d733114a6493a15f531e62be5f1109d4b4dea34089797c9fa76979c490922888651e4859bd03256ac5487845a9478a645293224aa551a04d5378f32044abc4d52e53f23)
(k 7 10 0x119445292d52507f6ac244f9093a86f1ee94c950940894ad59216e950fe4f837a264a12b41494be810be3f83a97d3eb94c92f0be1b5729f76cc47696a4c85f2626f8d9098c8992d43790d3f93f090814fbb6421fc9f08927481979bc3c912225e21da773886f2d2ed40a1c9f96a4bd0f4fcdef31e26a8791fc6f2a65f40a664aa5))))))))
(br 134
(br 64
(br 131
(br 97
(k 6 9 0x5f1fa69a0c46d3f9e88d9c66a4d4b1ca5fa4a495a52af23e949dc4d68a90b3da6a112f53d2e09230d1479a53219f88dd6d6f67a6c4fcaf90a127e94951490cfda615e67cd63695)
(k 7 12 0xa190c2cfd21683145789fa96963276434308ecfe42564a1c465af3252254c9355299084f25a4e98c9f91850c542866af179890b54558776790f35699290a32d0f227e5b232524465a91adc255e22549d90d0cfd1e22bc299373f90c2d3234c33e2af31213f4be2427e97d372345d3c8fa5e918f321e90d0c4867ad38e92f48d2d43c4bda6a1c85aa1471b45451bc66b09))
(br 101
(k 7 10 0x1d52921ef31e66f22c79c24938712dd2742e7a3c6569923627da64e8a13791626d0f3fcf14c90b595291e29d9289984c8c8d9a64ec8754c777ba4a24e908ff7ecf51617f273cc4892b49ed2f74c90f49d2f0bf93a1ef724627e764cc7e12a5)
(br 107
(k 6 7 0x4850991adc4ec2c4266a9491b1329713d69a9682fd051cd45299efd27e52b4e362124f532b734c52cd646f1)
(br 95
(k 7 10 0x23ef1247090f73c50950909519093fcd424acf8d85ca4b4346dee0be52d248d96d47c9d9fc9490a464850967ae5e69b0c67fc9c90a529191526d06242f348c3dd21a7b3d7222af3145a19155156979bde4b0b)
(br 77
(br 143
(k 7 11 0x9952d0cd31293294219f1b34d92fd044cfc51c8c37a9676141ad9d45051295146a54c895495092b29967bc49a9aa254fa2468a98c429aa1e52a8aa7c438fe2446128450e22792f8b90c23b37cfd3229496b3d150e2484be245214acfd8613a7bd9c771157ba7c88a8244541ada924a511aecfe4af3)
(br 167
(k 6 12 0x1574592f699414d6124d44c94a17c7128d3a2652b652933d78c8c49516579e30b125858772e4cf95bdc929e28a8cf4565e27af14251591892a24378be4fc8d152961ef3)
(k 7 11 0x84a427b9094867ef312564889a0a3b0f24233e4b0b10f2f90f52a7e0f19ab0c78c959f1b13e0754c92a6327e1e0befd3c64a46d3f61a13231359e84acfe1622aaf2472f43dfa0be4a973410b94f88350cbe991723bc944a5321074392b3def2b)))
(k 7 12 0x34c5799f0b16e698992a90b12e52b4cb74d68224e9aabc50e169ab3cb792bdc2ddee4751193861c9e6aff21e282f77f8c357bf49f99e3dca533e4a619dc1c467a12fd2dd462b471236fd438f3246fd4f8f308991c2479b4cfe12aab186f30f14aa242ae4a84986284c379a9490a1e49495788f17eb3cee286631e293a867142c7ba12fd19ed31222563ba948925c7ba7e5f4aadd071f))))))
(br 79
(br 76
(br 145
(k 7 11 0xb712b193f42f90f4b46ba7a13070378f6b94961628b417ea32bf0f546d0f1eaf1a089da871984b2c7e9e216e8cbc4fd28709a3921232f1424fd3590b061a1bf636a72de5061e2de7e1cc6a9ad16142a0c3c9292af13c915184751726b242b796e83d1e122fc318e74321f5b41e369b)
(k 7 10 0x216b9142888c29529c8fa562434783864c1e369b14e4553622b2b28225e231b31d4c5f996a32824b90b9f91d3247bc459e2a2b946c90c2c8da1242d3d90c74276d71183d0c4460e47c27f418fc6c8dc45364fd1d24b5924a9fc461632d6ef3))
(br 100
(k 7 12 0x11553a0f1b2b68aa0f2b1165a90727af153c8c88943a08f741e6a1fb4110731947358d92b699252d43595b41e36a791a1c14cb528d2a5c92b3b8952e5362e5255f869cfca99a7151fa8dc8d4e23650a9cb583cec4ad23788bf4584e92a48cd344bc64acf)
(br 106
(k 6 8 0x44536b522232ccf41cc295030a568289246838614a935223273eae48891191935247517f8b72369b34dee0b58fcd4d32469b798b51358da9e0e91)
(k 7 10 0x892e4286919a65153a44538bf26c55a9d22246a71f57241c92b3c7aa6a92bcd4229c53936b517e4d89b5a94e9110b78a0e48d4e41d6ab93ac441ee5fad48da9e2226cbf29de2474a0c844a89b2fe4a48d4ef1448bf0f392b2c34d234392334e76a748884c1c368ca90c8c908a7859cc53996d324a1fe12cf23e0fe8dd8c88c853632da61ee8aa372585bcd42a5))))
(br 69
(br 131
(k 7 12 0x30cab085a548990922484919485ac845599ef1889d4489423c4768892110e0ee67a84a7bc617351e3112883f94f85a8430cd33ce7e978fe91aca94123a8c8448d4e55a22b538848ea285c8479c545fc6d22d50fd46c3892a41c2ec62dcfd46d864752925b3b4bde617c978fd67b0ca283596e9519e9b908a5d65fb4f4264699)
(br 149
(k 7 11 0x222285926a90b4ccfc64932af11193a42cf27aa884a9073f85bc44a65e3255e264c95fbf434e7e1dc4c92621da65f97852a0d5e24cc95f87114a509b59ef71322cefd49cd55296e13252bf5ae5f996ff)
(k 7 11 0x4bc14f2f33da67fcec45596f31539f9a62dc94a2a92bcd365f84c99f276bc2c24b151facf5f915295964fccf1cdaf1b04cbf4f32f81d47699294d5378fd6792f3fc1ed926a8875289793cff3ad3d4e1332f1aa5293d4cbfd9613a50b24859417a9417e941245216a88cc84914ea657f23)))
(br 59
(br 82
(k 7 11 0x13b4d63f514251b25647c2ace661cfc22586cf8d8a7a3e14f388f2ab9fa9e16f114e5050929d0632ccf49986f72428d8448f28d9cca35aa123f53f0ab33e6b1b61c1c659361118fcfca61259fc848fbdd1b618a79c4bf32c90c1e12f3)
(br 100
(k 6 8 0x12b3cc8783ac2de2284b5216a1a9dee254a1146bf26de73f1420d378a764acf10f7989f9d49fa96d3538d35a84acac4abcd8707)
(k 7 10 0x1fd573f14e61c1c4e895a36c349542cf216958ab122c39f85bb4d09122c3838b930d9e12290d3c146b744d0434d4e5a85ba4587079481570b46e7e34e0ea727e83ad6227521e43d567989126ca32168da9c2229543956f71565f936f39f8b92b59e05bc852b092364fd4b69a9c2dd11a192969ad60ed5)))
(br 76
(br 149
(k 6 11 0x10f1550649878d5d0f3dc574db3c43d361cc619b4b59f9411fb512a2f12a9418d8f114b417ba1c3690f26c933cadc939fa8a92d308ffa89517894141cff2a2f13c9fc444b724d363f60eaf)
(br 159
(k 6 11 0x1113c490a2285a3691d8491d3c28e162dca39191bad8f7a1a9c28d6e0c6399b444a8d4e136b543885a86f53ccff1f03fab493bd4b695178a6e46d7129509e216ef342e4242e2307)
(br 169
(k 6 7 0x46c93a5e9da9465a3f151ae42d1b4db3c2dd0632d0e3c47946ca0c254e1e32f47ccf11b4268278c3d3723)
(k 7 9 0x23e6788383cec519ae4b497aa3098387f29c88a1ca38fc8c25e9b2dde61e6164555121e7910e50d413fc243f8c333d365bcb646106519e73b1964b52983d0c3c9432de5a1c46128e132327d9c46e826a9e28a85bbcd1b838fd2232d544a8bc443c6c43d4e3d5073f9e4137652891247d438e9516ac264663))))
(br 82
(k 7 9 0x2accf3cc5599f2b07f288871fde23c4f24749fa6c27b2d073887f50c248d890bce3e48484a373512179cfe0e46cd32accf95b0c9d9079190b217434ec26a7578c8ece2232334ca19d434d4348aad3b9f8ab0e73b0e669a1ea6a7)
(br 106
(k 6 10 0x3dd210f39fa462be1e8d9694fdef4119ea79122be5627e67bdd37250ab2dca241cc22bc83aace309069bdd1bad8d38392146c113413ac26462527b1a64a54120f21649d469a1c48aae7ea7)
(br 100
(k 7 10 0x12530c519063a92643c7c8fa1e6792121e6316a47d873f798b533de29b25a34e425a91527e69c851b61c1c9d9213c64628729087d6e468d8f7a198cf6236f518647d2f69bdc26d4f91bc49d8c334e7f071ee2474f78d0cea46c8dc8cd31ee83d0d0ea7)
(k 6 11 0x5ba45213c441d5612f3f4b4f75b92b1c47967c44558971e4895bd04282715bc2448e22286919489ab4d4355a9c908e229c4dadc53bfd221ee909c42dda68d93f7ba463ac3)))))))))
(br 79
(br 149
(br 118
(k 7 12 0x24596455371b0cf888b946d370f2326293649c46d9e9b8abdc50a1e43d02182bf559724c51510e45450b04c6cb0509574324d82778dbf424ecb196871214c515a9a65022428ab2d3a2627507bd456191a62995c85ccfcbf55c2c484fd919820c6c148d96ff0b98ea22091236fd8ea22951353192d87832c75fab9a1819cc15cbf64707)
(br 146
(k 6 10 0x42c43d728db24d522a49d7227b0f6ac444452387bc487826e3b4585bdc409e29a90b8e869aa278a2a9b1828dafd9252bf449a4648d7eff)
(br 90
(k 7 10 0x10719241e6a6ac547f93578c44559aa136f53c61e46dfa4d60e3d44d98af188d2496a2a41e6a42cfd3fcb2a5a8ac45323fcf1455929509b87a164b4d54d60e20ec97e9353fc3b936f51239ea6a96c1e22b9)
(br 76
(k 7 10 0x1154450f48cd3107508ff1fec53f57e474839537ea043f4e622afd1dc6c83b5537491fe7e87ea047ec6cd510b3f64654622f14d830a227383a54136f5889fe19e3de629b859317e8859fa629214451d4b536738389b2167ed3e46b90b9879aa2e62243c69c2de248dfecb)
(k 6 9 0x454d50cf85b242428aa6a9513acb7ac442375b8ca1617265b561e3fc93850d761e90bd62242cc97ed04889197fa0e444fd1fe7eafd07a488dbf4182638dbfd968b)))))
(br 144
(br 131
(k 7 12 0x1fa62c7451cd4156a78e8b929eab9a8b2a649ec444c94f1d0becf62215628a9e3a0ab60a36a72d66b4339814e9eb951c2c4a8752d41ea6572314953589e93a789aa4f43d4e4b50f13d789aa5c99d3653d4754613230952e63a26e22254f12ac4dae5353556a2e612f3)
(br 101
(k 7 11 0x2869dc3c29582ff0fd52a3a768fd424ed98c6c769a62631d06f519a6a59d9154cc2c6a8f5888d53d4ff4c89e94a88a1c1ab3d7fcec11b62cf5fe1a70f445ea99a0a122749ebfc53d0218b4f7fa1c858d58487a98b3d7fa65db230d59391f8891d22b1124e4eda6d5878305725051d4ed0c4094b3b49e16f3)
(br 95
(k 6 10 0x424ff2821b4759aa3a67a62fd1366289e9dac5465fe2e5fa2e56f26caaaa276d0e132311f46d094dbcca78ed9f94e1f4652228e8c13c66a752d57224ca33ce4b0b)
(br 143
(k 6 10 0x88b149b222f5223093fc9d8a59abf4505e26793f13229b3d36264a194d4f0b1926a8cf888489131b2367d3554e46d36d3282506164fca12e49fa6e22f3)
(k 7 12 0xb97ec8c495020ea91a55e21cc535cc2c33d723f4ed1aa5cc26464444766291925678cf48e8e12b23294cf76bf452c263626440bb42bd023b636951028dc943ccda67ae6174313f4c47d0fad3858f1354359ec1adfe265e26aade4648c4745ab2424582ed0e6a58dbf45c95646c305564c42fcfd32ed39c2e86a7)))))
(br 131
(k 7 12 0xb90b976c6c8e88ca44fd2d4408b52ac79488a70f2b960842922633f51950bb47ec2637430faa5864a9dfa0eafd5a8ff2e426cb93a9574389b67c6dda84c8c204fa11f3ec45e210f1f1566ac556a2e612f3)
(br 143
(k 7 12 0x9b48c6c245aab50508f248a9c4d87726cc6b53d6360b9939458da2a4fde27d0b9314b1bc67e1ccab8aad5e711172494f58d85153fa79f4a72d5e30b14528cb58da46ff1a648c8dbc430636c9928f1236c953878b256afd)
(br 101
(k 7 11 0x4543c613230c1144a12e443a04f11db5f7ec6c3a9da182fd4251b14f299a73b3cd020c19287976c9c1e48776c6c48e9f095c898a474f78c2c146c18d8c13c48c944ed2048488c9d4638d93d40dc64628c84c8e76ff)
(k 7 10 0x2552540895788cf4c5235cc2c2d4ed85a12192cf7ec6c1e33f454d30fd3dce743858d51ec7ea134391836bd5093fc7fc8cd313f85a1214a912844892a44b05fb438da9c464fd4545cc26460f388a129b0b57fb145599e2ac3eae686fd8d91b3c4a710946d02245572513f3e8911d63a78875102a314cf336ae616bf))))))
(br 144
(br 69
(br 131
(br 106
(k 6 9 0x48d324eafc79a46256d33cc489024cc8e929b26683212216d319f23a788896f2d4d666952469993a48d335a841c2cd348c53e6aaaccd22a7)
(br 148
(k 6 7 0x46d2b09ba4923419234ad2f4ab0c19e9529c26d325f91d3c595ea9a88329e951a65bd265a3fc812dc40cd6ab33)
(k 7 11 0x733fcf1122508d2ab0ec348ab5099c1ce361f69ec8dfe113337889520d5651156389232ab3341a049f8699325094b3d0994d9425fc56922947dc547d875a7c2d2a2466990b34ca2a52ad4f1d1567d89934e16524a4a6cb0a1695798a73ee5e0b7a4aa28316ad309ba4b0e564b4a7d1458d6f3c69f3d918a14b4a7adeab27a96817e9eab9abfca493d4b535a7bc66711)))
(br 125
(br 141
(k 6 8 0x1191e64c532137535bd9f2f262474c93b582232a12244453538afc9b67d7c2fd562acc629429cc6c90a7a9abeed8c89933d232a2f34d98b3f)
(k 7 11 0x52c8c21662a94ce14a9b79cfc67cbc53e4649c2de9f238a8f385867cd49ac54629364557f110bf4c99f0ba9a0493899858bf9189948d276596e1d48717e999788597de642cf32332f67a74a0a3a888f39982ff5385bb453d3d858972958b114d485bce7eab24e42ec62dd2f4fd0ba98992de6612a670ce65a94b711d3b65e4f4ed658955ba6646ff))
(br 127
(k 7 11 0x1f92e978c1294d514a6b5bccc35c8c85a66284a70d641a6646bf09ecd460bf497897298a51ad6f4f99b5c8c88ca95821db1914a59d4f4ccf646cb12e529235b850c9446ea688a55ae1424e956c15f87694ac148d972b)
(k 7 10 0x256314b7a7c8cf30d59784448cbb5ea9d17ed5918afb2c9fb5e370913665a52788af32c678a533e5ed71929899e91afe36fd053788d348c536a93f33c5bc8d3659d4f5f84ca4a8cabccf26292c9d4f6b841abcbf12a4197eed09b4a9559fbc6570b))))
(br 149
(br 118
(k 6 8 0x974ea370f3f44ea1e1ab652cb61055b4eca779fc2c19ccf22285cfd561565f136cf4e93f2cacf8dbec2cafb9f84ba74b299e46ff)
(br 125
(k 6 10 0x99a16ff06785c8c8da9446ea2b2a16182ff92a2ac909192eb7b28ff9288faae2a53c83bfccf96c4419f63339821265b9565f33d3a51442aad5e28aa792633c2dfe165225264dd7e371d)
(k 7 12 0x24667a7e6995e2663b0b05449d67d74265362acd55bd9622f52369491b2be3afd055abce6418d5475a65a8595ea5865b114a6661565799f1d4452961c1c6195e8d84c90b314b7998d55964a61a0e7e30d820ce992d4c3918830b0aa31196ccc5452d88b0e0eff)))
(br 131
(br 159
(k 7 12 0xe65a9330b1aa5a91d4cb4c47636c315626c531ac8ea22734c9355abcc9a91d4d4294814d91d15735a19cc7f89ea30e63b87529b4e174f26a4d5e70912d6a9615b565948316c32d88909156b8d3c5282faacea2ac31a8d6961db66b3305096b454b6223247fa94a78af25c5569e5f4086752aae6afb)
(br 59
(k 6 9 0x4e9a70b2364d5a6a7192b523679c2419f358db0c8fa5e8dbec1026496f2d9484bec225e9f2d889091924094a618d355d3e6b33)
(br 49
(k 6 11 0x9950c9494e4cc8c8db0c9a91f6ac24a1a968dbec919fe595550b725c7f3a94fb2cb65205bd3ecb2d8882de52b2cb5aa33c40a84649aaa70732f8d36792eab1aa40abe6b33)
(k 7 10 0xf3264b53ec34e9e21c971fe664d5f60ff356467f849d48e8ff0d2ab9a867c8d3394b0c51d438587328cc342646425e67d93525b2909996b56664d497bec97a8ef31fe849f72312d8895516e79cb652075618f643d3e6a4d44ccb5556accef64f))))
(br 125
(br 159
(k 7 11 0x5ca37233fca519e216ab33cee4493618a53146299454323229eab2999d4b3506713745859358c95327485a324daa6678ab2426aab4b8526c6ab5cc679574f3b92522b4947c9aa2a4b59f4f4d8cf1d4997ac443b867a7414e16ab3fe9e1331b7a9511568514f55cd632ed)
(k 7 10 0x11f4bc99d3c99a464665e1e72f0cf4e9733327d9c4457233d1526a26c9d88c7e8a267237f897089afb3e3663266444ed97935444c90ab4b8732accea58f8c10674cc8dfe304a793544a95155789b25eed0ce2055e8dcd59f5329e23731192c1978608675589719e36a58f833aac85a749aa3a88c6d9e77))
(br 143
(k 6 13 0x19e9f9a605f33d363bc6ca0cfc53b4e6b0b1aa33d1b88bd4236b0a0455a3646de2a59abf48d875282a532582ff1aa9484ca6cc1a089fa6c778591b2743d4a4a6ecab0cfe22f3)
(br 107
(k 6 8 0x4a44c636132d591c24989364c4ef0b29e50d5e6792f1dacf8dbf460bfc21e7fa6426612d527ea7a871191843e86d5286988d39fa6636f5)
(k 7 11 0x9930ced67c6c46dfa1fe132308dc8ddb0f09d4261e57899679099fc2c3f487c264613a8495f5321e679dd3f85d3c69a664cdfe1e3311a67d12e5167e98b56161ff191a64a56e2dd0934d32f51ea4ea1269b564646c3b647091db0f11d246ed878559323a94ced9fc2e86a7026646ed84884c8c60c2cfe1326abd45b8a53bbce1e0d5264ed8cc8dfecb)))))))
(br 127
(k 7 12 0x29452c6c61c1c8da0f2d2a2314b53f68221e6a10b418794554617251fa8da1e41c3056e7d182933090f46cfd24d732915e3f96e1566724dfa42cc5132fd5c8c57d89f89330d8341049a64c3529836193c746190f49ca2861a0bdc93cfc16f457b9517ec8d061ee8da4ea5246b7658c11231b7dc64999865a9652ca6ac951d2672d9f9274cd2524e8da673552a0f11)
(br 126
(k 7 13 0x85a1e8dcc478c8c26e168784f43caf8da9441d233088db0c838af60a2a454088aa4cab23e43d0b48d073068a54e2ab73aca415e8930494c2d1515ec322a454673dc978faad02454810a31b3c4ab52cd41e2a525293252b7a791b3c461ca42e66278a665e156fb156c326278a663e0a255a947da049957c74949723f9292e4a8a822d6631b979295248dd061eed)
(br 131
(k 7 9 0x9a99276ca430d5e3b4529dac367c743b6230f1339abc448daa3c66a76867922c33eced8e94356499bc6232d1862dd32648c37684e956ed4cc57956c38889accc9a936ed67815e738ea6b4523a9ac6df715)
(br 125
(k 7 10 0x24cbed523a92c2c8ea4a2649d0cf48aae32f727e0c943c7c9e1db3f2f95e263356789f95e1264767ccc9fad6231b23e2bf115799e474a516ec90af1e50299135bfad6cfa2829cd46702fc463eb755911156156b588c7c9aa22af1332466a4db3e3715)
(br 133
(k 7 11 0x44498b54929920eaab2762209969cc5ab0f09b649292ae231527e274ab2c33f8a94187bb40a2934d850652769325f9f83068b292ba4dd0469926356bb318782964a83578d326c2948192a0d9ef70cf889191363b99e65ca68a53caf33ca7a2cb54ce6a19e9fa6467cce3af1)
(k 7 12 0x1b497266cf48d1512e67a46f113324e4dad4be0ee4bccc4b9512fad63e57c6c4a5325a89497dda2bed2264b525eeda991f2be4e14b253b44c9da9b67bdc5a849a46614ca5a16b298a8a53546aca64a505da2e448d414db2448e621c45b98682d5097a0bb433c6a946ca4fc5f1eccf5955d76a2b117a91104dca633452824ce2248cc924cd594c95e30f))))))))))))))
(br 103
(br 97
(br 86
(br 124
(k 7 12 0x44c44d0260bbc44cfb40abc89a8c4c8fb44d0226efb44d22c7156fd226ad8bf115899ac35a3e9620c26b154466e869fe572726624c3fa6aab26e26f7146224448ea51548f20953d8fa0fa4acb45143aa4525378a9e6221293cc5426c953ccd450e5a9ac44b28799a9fb314084aabc2554e49d1947a8d820ee439347ea149508b3512a9ba2653c55231b)
(br 136
(k 7 11 0xd33ec89bdc849eef51ea7d9464acfb46d5e26cab7ba54938d38d85b1366d1e625a81899fdef0d07721cfb22ef78d92746c3fbde1a4fd350be9bc5426e8a9aa5a839f67bb1502a911b8992d4d5159581fd571304ac6e8689a6dee1654acb49f9ef450f740cd42a66f157d84d9e4691094da05eac7)
(br 142
(k 6 10 0x1a63f9463dcd34891b29582951333f4a3304998da1aa91f6518fd69942ef09b2a5f67e898d1c4dc8d32c7)
(k 7 13 0x8a89ea72817ec5c2062aef1372365b40c34464c14a8a1435de18f131564dc5c698874de3644dee22ef72bc96942c77dc541e62a272ab8b8798dbf446c2d8ef44d2b3f8ef51cb6c212795a36af28d430d22e63843a6e79b891b4dd13146ef60c2503350c21fe1a7787ec8d8e0c789bdc455a68dc1c8b9defd15e44dee1fc9ca8cfd69c350329))))
(br 121
(br 82
(k 7 9 0x24b09077c96123be2b590f1838811428f12b4ac6e2a23c8b1365fc6cf184cd4848e64251e424fb44e3678c7446d214a8c52fc9b54c441df2f3dc97cfd362432f45890a2c8aa421fe7ed395869a3cbf0973b916448f13aa6e370d)
(br 84
(k 7 10 0x12d486ca97c345165a8689526e2af90ea255f22369b314950a132af462a66b31d0af1131b12ac77d88722c7c91a95314ee46c8da8d7e454409430d1131c57a4b4797c8712ab1340c6d373510214e2a0998da8d7e46d454553614f7dc541dca28aa652a28a511166527e95cb58b11)
(k 7 10 0x339094352e41d1643477c744b9173563af44d57a6392a44d0d41ca177889d2c8b46d1e27e89c6d3646c8dbe48d91b9aaf4ef5fa8c25622142d38688389834d334acac41a2e0e2429512b4ac6c8893550b1df6af)))
(br 142
(br 125
(k 7 11 0x23c22b171966e55abc8bbdc7e839a95222be5625caf908952449a98a4ba9c62abdf22341c54e50cd42852e9b07353bf57a0c5244ee9718b3909724c9162893245425392b4a93d531b122222792452a57846e6288a4295549094851511a4dc6d42c7)
(br 141
(br 131
(k 7 12 0x4c8ab2aaa748be42348f51af42851a28d1229c9b48aa45395655f0e0de4d54945cf2a7286abaace655c76e1c3991f1751860a427357839abca327a5424521af89acf49511e48d3749ab890922c59b89aa844a91247b044d91e914e6b68b)
(k 7 10 0xf90a93b8c57cc4c869f289a3c3b91256e120788f2733bd0dfa2869b9dc3ca25f2a727e8b8869bc485f27ea5c7eb1e8695890d5498a4248d7cf789a6c869ee0a7294e24caf413c73a1aa5fa29c49a22992a41d4e253a45f2bf))
(k 7 11 0x45d1f14e3d8bf1425490952bbd1611ef90f9acc5c5fbdd573321a21ad377a962948f0a586bbc254a123da7072fd161def12422caf19fc341d552c74dc8c45cef4860e136910c525557217c8549ec8698e9b095284ee8b98eab7bc4c5282ae918aa42ab7c854957559638a8ab90b4e0f2b)))
(br 149
(br 87
(k 5 6 0x3e42958a455214ac1c28622284958a87cb1443a5636fb2667c911455f64d4484814ab4e0e83)
(br 84
(k 7 9 0x22aa5915639451da9148444521a499c255da2849588b1e36fb1da21e6a4d49aa23334584593686cd4559574dc45a7071074592e14d076989b22c28f4548536978d89720e8b1454d60ed312e5f92b1b488ab0ef1b2fccef9)
(k 7 12 0x9aa3686a2c44d0d4b845c358e33af4264817a819d02d38384892a3ed8e8d0ab8ced383a1a819a8638c78dbed07768629a68118a8b31c63a844591b63a447a9074588aa6ab2c6cf563a56221134551b62953698c54546998b6588a64909161c44ba052169a544a87f26e2a23cbf26e3646c9b255a6917caac4cd1648422ccf156985e8954bc6df634c93a3669bc61aa5)))
(br 72
(br 124
(k 7 9 0x46e0e8ca3caaafc7d8459de361164d4e31b5f91331c898574ac6d36a92721db1b44d360e31b5f91b34c4dd8d2aab26644da622a58e6a7906f3a85f8ee759a84ba6ca35522a51d353a889034d5686734ac6636a7)
(k 7 13 0x9b2228bafc4d5522ad8f130a98f9de48422c9b91bbe324e42fde33514e55ca62e23ca71529b2fe36fd2422b641a2e6614e55ca51114e5494a44d5735698459020a12294a46dc5591368154cd456e6b178dc1c90a2e45c76c8453c567e22a7e8819aa23170529029717e679a84f19d210e63bcfdda88aa6362ac8ba5a8a839c6c4da045faae6aa97b88122a8dbb44dc447689588aa58efb))
(br 65
(k 6 9 0x15e12152c1d16222f72423e55f0755ccc41c3f60ea5458c74dc8c17aaf3d8f731d363e4f731d571308cbf57a242bd27ef9579ee222952bc2f66a88a858efb)
(br 156
(br 51
(k 6 8 0xf92ac12efb8ba949a9077690744df2a90f98990746d7a558899f71752a3c15663bdcf5898af2529ab4c8b97a44e6b1b83845521409151568d63cd5f6a1)
(k 7 12 0xf52a4a50f53f50d3890278a6c7a9fa8692e8da9c409073f50991d9431d121de8ba9c897891b31cab0c72ad1b7120ef1388bd3bc839ea78a9d8215652a3c44d7a484a1bc54a44d712272154a6d033513646e0e41dde31d56136bd52907084c8d02639218da6d5234c9097b1b53bb4609561e4c15391346c1269ad5636a70f78982891741ce3558da6d52f9))
(br 124
(k 6 10 0x1132324d97f1b26669890d541cc99a2c6636a710744cf6243134d9f6232930899f6973ba5444afc8ca9c9092196a6e36a9)
(br 118
(k 6 8 0x18226d022fcfb9f88dbf642a907ba6d024cd274791948636bd069a951e11348d36811368f51bbc55884a6d52c7)
(k 7 11 0x90a944dc8c86a1290c6c4da042fd462131b5387ea1286b1d377117a2f54e1cc4db1d521de8f3c54a21a639c45591363cc4639135584ac1e372111e23e3655b0483853af636f11c907232fb11e254849eea95598f1308d464e20e6478ef07608bd78c6ee223c89a3e90a369b1134843de2683a36714daa441c9b8989687b073c636a311341c90c6d36479214aaad0335))))))))))
(br 105
(br 92
(br 119
(k 7 9 0x1173f50d26b091fa868a4a7b1b4d612931092d9133593520e91246259271d2b414cad9a90d3ab2636a7242234c97e8f18689aa34356427583896c1c8ebf532242f91e30d2523267afd8b878a42751213a92140cd6129b)
(br 124
(k 7 10 0x11b96c46560f6af11eab8988311a7b2ae0f3321e4c521242f50df1d89896a6cab83895cb6229925646d2641c6b5793319d1b44d07558879fa8eb143f52197a37554dc5c8b9078993b8784290d3ad543ab2636a7)
(br 84
(k 6 8 0x40c1d0d11a26ceb090ca4a895a4c9b29ceb1d1ee4345593653c860e43440cd44dc8612d526a3aa2e25ad5079a6e0f358494f11)
(k 7 10 0xfd0509233555c1c969219a9ee315357ea6c13af13a91729e22445210ab24e1ea16a89722e9b276a76484b935355371709bad89b6ac25030d129476664b529475323dd0f42e4a44d071aa64c940ef071fd3626d0757a66421aa64c961a1ef2b1571325655c1c13a64cb521839fa474d57ba6e2e95))))
(br 87
(br 83
(k 5 7 0x42d0d41cad43c43d179d88d43cc98dbe441e1ea9)
(k 7 10 0x7d4343cdf23cc799e29592cac242f93f62e4543e61e991114fc94255f31795a6c1ab214d53e424234992428195a5449e223543ea066a9f7a841a7420d029f0d6558359072140a54879929591b4fa2e9b7cc4c204f19a9f212af909535cad32030a05072b1353daa41ed3a558812ad2af99981ab214daa6122ac8d8955594c192a1146ad4092b4a9ac4c88a9fd028e89493a81569352424ae931564a6e2f07))
(br 96
(br 83
(k 7 11 0x13e1533508b83c84aa8aac6e0e555e3173ac7442d1b7e90790841ce6951fa4760e8b8b8f113e35c6c78a3646e1222e0f5977a9423717236ef7e88f2ac3a9de27a6d0daa14fc6e12ed2163f63641e422528dbf423a738dc1c9a8897ea0ef18b81ac738dcd48b8a50fb450b73b8dbf5dec91569d93b2ae260ef370ef13079a2a720f275244c99ac1c4a89f2a6a39d68a3262a254919ac6636f9)
(br 85
(k 6 8 0x26b071079a9daa90779a890a6b1376a7c3b61e8f8f927e26102f91f28d23a95a2e0ec5041d139aa062ead1da4ad1b47c2fc1c7b8f74fc4e6a46ca7c1c76c4df28f)
(k 7 11 0x22e953bc24e2e77ab43e4ed898f97787ccad2647aa44de160a68323cef928fd3e5131f2ef8b82055b351061132dcd51ea58491b2848d85b89a3dda9f21627c6b8f8f98984752945c84f9237178390941c4fc4c89be51e2671524a8bbf5091e241c45a951e41c8911b7ea12ad40cd422e0e15b3345d0329212ed2264abe5dea3)))
(br 98
(br 84
(k 7 11 0x7b890a060f3512b44d377b8a71571783c7495a268394e41e66157078bc4489bb48991347519267318d88994f511de818a89ec5c95bb425e2647ccc8da9e2211b77a0e44d3646d4e751de4992b44d56671de1da8989a7e422aca71139094598a6e1ef9)
(br 83
(k 6 8 0x4c91b49c84245fa2448e9228b8389127de317091949e2476361cc489ac8ea2e0eef27683a1e23c9d21e4faae264dc46c1c8ea1e274734fa64879e636f9)
(k 7 10 0x7ea6c13b114c8fd8ba7cef1e28f9368987719cac9fe0e11f2b22e95c1d162431d10790c3c22c6783840cd4ed7bcad2a42d1345d113b443d137689b44e22994f93710f33a362553647cac8888bce50f40c1c2429527dda12133cad0f2429f40c4df2ab)))
(k 6 8 0xf54c94e9f09f50a2253c3428e2653936205fa1714c502a30fd1fd024b5154aa6e0f171172861a46c1fd294dc5dfaef)))))
(br 121
(br 69
(br 94
(k 7 10 0x136a8c942469b78d3c1fca947863a85f612590cfc92d3d3609baccbc4d93e46d334dd5250cd5af0910d4d6129093599c1c8686bb56425292129f25649251f64fe564ce0f21b284ac84c10caa1136f18e8af28c839f6a11aa4de36d724295a7e8da6e6b0b)
(br 87
(k 7 11 0x434f121a85b546a8e24458a81222c7216435114544464a4569f3f1e215daa40bdcaca8b1b95a6c4089590857204102f9486be5f8d8b3a9f35254c563bec94a1a485e22844ac85aa31438a929b2668340c1c7c899284959081c5531542483c85aa2571141de2485254ae362433b42c90a4b2b1219f909abc6e1ad7)
(k 6 9 0x136839f6474f977c545253732c443ed2b90a0e3ecef8aa121096ba0f3509d6bc7483be55241cef1358493383b5d46c1)))
(br 125
(br 99
(k 6 9 0x11126a0ca8f8a89522a4a8ca8f88aa49a91d4d6123be2aad09988abc5c850903352669d9359fc555a0818aa233309d88cfd5e83)
(k 7 11 0x2a4ad21254afc7c89d267095e9353d54b26a88cfc99a7e77c257297056cd43baa4ef4b856be44b8891dce6a91455c92e39bbd2651c51521549733f0724e97a974dc6c5e895a7ea912b40be62a2044d90739a5417a42d1140cfd3627e9b4aa741074695333b394b95885a6e7eb99082547b2429bafcac515214dcfe36af))
(br 132
(br 119
(k 7 10 0x267251471b27ac123628d422055a28c102bf225471b6089f26c4f89ec6d2625d36815ccd4049936a58dafc4d89ec6d26b99089ba36a32e435b1d431d13e5093331d06135abc6d3626a813049aa8546bd)
(br 99
(k 6 7 0x5ec94f512756952d51638dcd44d5423d5355c9274d55a8308f3d5462a5aa888a1236b91725095a8328e6b13)
(br 94
(k 7 11 0xa913589a5c225aeaf24a1fc449466a9f0af468af9aa4e4fc6b97e9bcd61683093a6a812851e0d72346ca7a6f0b5fa8c968f1286729e923a88f12843aa047a986924bd3b0832269d2e51bb29ab47908af3dc89c6e6a1aa8dc94a7ae67e9b)
(k 7 11 0x1aeaf40cd42bdaa3c66a4d47bb54ee9b11d4d89b3048dafc26e2226c8d6aae64220c40942d72369b08d9ba3651afc2fd46418e62fc85a0de22fc5fcdd138db046a8ea8d87585836902af4d8392367546ae66a9f1354b91b498b98391e236a36b9150ff35236868a50aa5291b359ba8d7e1aaaf21a9a9aa5f9c46ac4c204759a9216aae536a9))))
(br 146
(k 7 11 0x46cf71468dbbc1dea38d8f1285ef0d07bc352621b0f0409e27386bdd3646c4dc3c6aa22f74f88da4c86a223251149a749aa229f63ae42370d43c9ac2d3e42c8d9214ec3ca8ad22861ef74d81de9fa6e370d09d4dc3c4f9df0b51af44a8a13d89f31c1930d4458e446672b41895c450b435ae236632372b2229a9ab3f21e43de288911356429511ba8895c6e42bd2569fa1e485358da7d36af)
(br 76
(br 77
(k 7 9 0x85a2b3f10d5693f434f15e82a9cd730f13e17a5cc7cef39837bbd471b11d5e90f44df225e4a686b916c7f869154345697a4750d5c96e56f712f4ee4214388cb49dc853e48487a375d53e7e3c43f8f72122a7b96c36a42a2c6e56af)
(br 61
(k 7 10 0x28b1b484f71eb0f12164c2c2fcc98591b7792154c34958f5938bf85953110bf7b90735d5e2fcef5190d12d456571163d3c95a4277a1e15f218392b17e53d5aef8a862be45faa415262c752d95b1e2333)
(k 7 12 0x1725ea7c7bafc7b9ac45511939ee4344555b116391199cac5e97e56481173114fc2c44d8e359273dc5495e204952a5ee63c542a58e7bc345492e2a4b9938d7578a963c46563e4c71f263b144ad8e314eea921aef8da4c41c90a3aa15e8ef1df1b06b9f93e77c2d7ea3)))
(k 7 12 0x435264dbdc4551195883d14f621af1111a2c5536af21a1de7b8ab1c8890b4445ec35e22a4409430d31c60bbe2aa320e2bc57c5409530a04c757c465615595abc4855ebd3be1604ecadaeaf236959dead43c8d8ad2a44aabc579f657114991d4445ea8425df26384b98f1577ab4455de18f11479115faa48a8c7888bd2a60eaf3d90708dc457ea920e22a7d6bbe423e0e42d7ebd31c6095a8388385bbd4733))))))
(br 125
(br 99
(br 85
(k 7 11 0x889118ea54a12b48b890a54a18e8338ea951424852b1d2b62343286474389536aa463644440ce499c758a22291475425698c3a9222431d6281d622465da6aa44a1c752a73266445354742863a0be38a6e6b478dc4c143478e88aa05f214d3326743455da232951c48a95a4aa04286ed8ca2a9108190a125ae2aa19a93326e95d8c50d0e2283)
(br 77
(br 86
(k 6 8 0x11d25b11222b922e4d6361619ac6dde6323a5466a46dde46d2b230f6a1a0c326628888acc52d4c9314b451e368acd50313)
(k 7 11 0xc91071d1138e91b151a19cd136487b0f68141abc1d62e2369123675a984d5ef170c71ba191d244889478d9d6462644cc74318aad1e36299d626a909ab262e50ca14b4c9888266a2c97e84b5314e5db1726296c451d7b9110eb354761251d130ea57d9253088a4aed4887557c88d1e3a244a2a6a8e9e49d6498e36b9))
(k 7 11 0x26b092567a9094453ab923a454759a9f28889ac646a87524689a066b091134ce6b151324d59240bf51ead1927ca3a0e27b20622484814452a204156328ab248ea3542af23228a9ac6592267198e895284c920d5e8b)))
(br 123
(k 7 12 0x11d055d450649c5426d5a579571915e5691d4449ca05722971d324ad24a7ea6a81498c53f53507348a555646c912ac64abd17171fa1cd5e3b51d5f84d51d7e89aafd2273048cd632246220e24acd63b3344d56474912227ed0c628ed475732326b134d88cc748a94f52e3b1715b3549aa48ca3a4659244d2b47536bd)
(br 141
(br 73
(br 87
(k 6 10 0x8b0f2448e2a922290a549aa3a7ca562062e1532b5c890cad2a67088a56563f62e2329bccdf2ad1161029bcd5f2c9)
(br 51
(k 6 9 0x1fa1c642223453f444a4457e3b2154b147c92a3e6262849177ab43e51723aef328f945c48bbd5a1529148656b9)
(k 7 11 0xb931432a54a915252bbc9a9f2232f9a391713750ec2486aaef8e9d42fc4d8c6b97c9522fdde910b97c8bf12ab98b9dec91fa2aca76297e29c29e3ac52fcea1f288a3a354a12ae6abf31522254a7142bf64a2c5c921628f91524452153b14ea1de54b15224d443a26f904392c5b48bbd5a97)))
(br 69
(k 7 12 0x2bc751561fb3757c74c909b5489127e8bb254e4742fb155663076a9d824d58a484fd15e5398a2bcda13dfb371553f47cb14ef9bcce3a29cc52c6bf4884d66626b19a9a9c908a553abd927318a18ab1c84ef1379aaf63a3044863a58e6a9fafd2226abf0c12ca6a4da9d9323)
(k 7 12 0x7ea42bd27eb91522a4ef5f8ef5e945485727518a548f91db172a6ef2233f5ca443bc8116590a55723f49f93d8bc857ac9152242a92454e1031135448be44ae8f1d0c548bb5721d450c757a9727e7e91d326421218b91754d7ac939a26af1fa31921899333f44ac84909534d89aa8f3348491b198c7ca43134b83d936a923a95578b90b9549f24a9d4235524852b1d1524fd362fe6a6aa44e6ab)))
(br 87
(k 7 10 0x15a81153409b420e6e24c73a5a7e7f15a7ca7e27e8395d149a88329cad7c8559033583ccc8e97b091194757a081649cc938bbf4409da7c91124e561cc398851cd2aab20e99a2ca18ce938e84d95562a04b192b52a542948d1c66610307b1af49796354e0e8b4181553a5288527442e7e8b9cd36bd14324d5345d134da0426ce640a2d9321)
(br 153
(br 69
(k 6 10 0x23a889948ea748120e4453aa708f8e90723d4a3e42764277b254ec125609d3565ea71fa8f8e992bd08f3545564247a763a11f1d13b113552227592bf1113a922478f94d47ca6b394ae0eab)
(k 7 11 0x1725688f8a8b92b62615aef84a4c88a3a3b51d444b223e6a849072e447c55f2ab0f9444812953a1daef15af9608f95c897a86552323be3b0923a8cbf57a13aa923a7cb04ad135475f277ae52614cb92268f0ad298e69514e26ab9254a68abe55697))
(k 7 10 0x22e97a869b2123b5114765b131824757a45c5ea428bc757273090aa4a76295a5ca4c4257a445095c8ad2981724ac86c653558c50fd30521539d491398a51f2c12e442e421ccb97eaf5062732f0da4858a2fd2229d92730a56088ca17213f57a55a0c3155226d7a324a288148aa57e3f50953c8d173f))))))
(br 133
(br 81
(br 119
(k 7 10 0x2124852978a662b4459231d9fd3ca9a9606f48a131d9fa6c485aa2124ca963a11ad50834ce4219de284a066b631021e28d15a819a8bf2b54ac1092a86722863a14e4dce44d6c71d7892547440cd612bd)
(br 94
(br 100
(k 6 10 0x47c78bd50710645d1b83a844584d4ae3f9c478a55138ba6c2c2817a90d53c496a290995fa0ff17106474e2990e29ba2de2bf13a8d9ea235fa23445a55e2a7)
(k 7 12 0x10d20ea7a1a8b29e84cfc29e7287d4c5fa7c3c542236789c48d9e26091b54a9c33a867229c6a9e31722c4d97e0eaf153d8e3a4fcd422c99418f10eb218381fe2e71265361fc4ca0d7ea527e4dd0724ebf99a4a24ebf45845a128322e8993f41a6e723d48ba6e1e81))
(k 7 11 0x44d03171254d90613989ab492a269b8b89b192a726e834591d2b429e8689a0f2114e4dc5d2a226812222066a9520d3eaf064a3b174a921359214184a9527503ac5d2ac953b0441a4a212ad22a7a93578b262e3553529f1d26e4e902475314d5e2c911d3269e4ce0f2123a275930d459352b4449162ac4891245c6ce253c755206b9f93593cdc4d64f2508d93a0d3ebf)))
(br 85
(br 154
(k 6 11 0x971229c91b6b82e69e9b236a711757b5ec609f8dc943f5214a8fd3c5731709f8da9e867308b579ee8308d90a1252def130e6898bf1070720ed74ad1612e5315e831ae734a9072fcd744d5333)
(k 7 11 0x4ae6648964a18f795a7c509aa284f14cc34398b9998b96aaa47ba6622e423f441bde1a0d79994c7aaaa41d2a4d8b96b9cc7bc4e2e8110dc48952a6a611721436ca13626e1226c774caa44ad1798a4220d5e95266485068b8e8bf1172b09722ca6254e717436b2a510f0af22d2b339593314e45a66f19092146c89bde1b11))
(br 87
(k 6 10 0x9aa223da7c4593e8baa6c90fd4851ba9b5c9093519321a98c90819cd8e2f071525e90f17ac99f90f35c78b24495926ba062e4d5210c3254fd0c83a869f8879ef2595a0c9092b45def13)
(br 123
(k 6 7 0x11712a89aa491906bf04fc961a0a68110291a66564a4a19cd138bae494a6a25c7f21e4f9ce8627ca8a8b2b426460994fd1626bd)
(k 7 12 0x20d230a75e97e531177e91d23abd848bd22c29c5c908b92f4c97e8bd78a9c8e91d5ec267e9709f53a4a8b89fc26460a29f2a492881324f18ba3e27d17838c945d0977ae429dfa8f93522f436b8b0cf52524b4577af4e71b22e45d5a495210fe1eac939c5d725491b25c294862da0c84c8c989ea54d5d14f43789cd7b0f)))))
(br 85
(br 137
(br 123
(k 7 11 0x119314999233511d76848c966a9f23a9aaa48790f8d840a6cb70d11e11f4b3f84d6a28f48894a3e671729e99aa68ba3a409370c58ecce220a7aef2b3ecce6a26a9b26ac128ab921e1374b4cd458e95151656c576be43147720cce2222b66b6b2984d96b143473bc9636c7)
(br 124
(k 7 11 0x993b4c70f513a11a9526d5e990d757bb6972118e959ae3153a4e453a5ca36089535c83578813151912b2b583358accc29e72868534cd0227ddb0f0c7232afc55353e95522a86a3a9328a57cc58ec45322a6975392b21e316576513750e3a9aa7ddb1b)
(k 7 11 0x1214d5ae87aa419642136af28c51c6e6a9f1da3b61e48454cccfe48490a5411b354acf643d393faa44266a909218da7d5e2a411e4ac6dda9f090d2e6b1751c1c4a857a56663b61e20484cd490a12d54458ef5)))
(br 124
(k 7 12 0x8e98abf13b29a224ad312324b451b2c452918b1d49a642fd07398bf518246a262cac5fa2a62cdd262535531687170ad2985dc96c52e65608b565452fa049595b358393756c4bcad1f33095214a218c8fa0ea1ccc4292a46522739a9198888fa5c3a922731228b49a9c4e52b0739b8734a88b21e7338c1d8a4ac43ce7075c8a317d3b4788d10fa19dc39c1d195390721e63c7c25d732b21e63d0d36ed)
(br 126
(k 7 11 0x92c5c26d8e2874735e4209f60cf4ac9af251af218bbb450d2a35d029098f2917e4d8254a9a1a6f592e224ca560d262e638288d22957f37126529db4341e431d17e2a4958e8b91da9b07d54afd222fd1f20f5317ea309b2fd1a8b94e254a726ddb434f8a521299a055a1da2bd035509112b513985c92a73548912e53e8d1025cbc5af35)
(k 7 11 0x29cd74ac8ba6c4acd78889b8ea6b0d1ae5fa2e4d61a18f1f13e63cdc4d572d776c241473ba6e5613292c341cd23174cd7ef72520d790c266a2bdda14c1c572ed24227d1776abe86434488914fbb448a43170aac55228689f514919a93590d4ce6048cd5521226bcd52a730adcd672959212422bce3356ba2e660c64a916152459c6133510d4754a4dc9515e6b9c66b170e24abb54707))))
(br 137
(br 81
(br 99
(k 6 8 0x99424465558d88cc6d7a4d8779bd1756be45690923cad9d88bab45090264abc56c24d62f51742536f5)
(br 94
(k 7 9 0x839ea831ea41d4253d2c4d67227e97090c1286124348c993457c850ce49f325eb270c13d9075091953c3c9a9de2148c99276a5438982649da8f7c8a398cef4d5091356493eed83c6c274ea274f96481f4f540ce612424ed1df1d26a7cb263648d290af5324a849297698e1e9b)
(k 7 10 0x6399be5170ad35c9b8b9213d52a0ed8dc1c888819abd53e2250d1364495a2352b1b09b256428888d38a74569064d5ae4da05f2af13e1ac4fc6e0e22ec93b5ea294752128108f83c6d29135a391b83bb5de11e6328e1ee6aef45c1ec32672758da9c8d91b47bb5f2c1)))
(br 123
(k 7 11 0xf945ca921a4e92a434d5548d54f8959ed0228f2b135929da9f8dabc8e95192951769294461a51494a62ed7c89caa28f50e2eb9135a88a13f89fa29254a4a2925a493ea187af48b8fa10c714c9110bd1d47aa06573550ca62e47c9aa5e9024caa44085b4cab51e24d4708d28519a3c9636c7)
(k 7 13 0x1db2115a90be5090817c89aa7e12192f92564f9930790abc64864d1491485f2193454849176a123b416c205dac97cd143b5f283c855f1b22a9094e2f5ea14290bd6122e484942bd09d46d7a4a51b57c85da46cb92bc287214e947435458da9c4885497b1b2be42ed7cc3c8d89883b8f31d25ea3d16365164225ea92be2a9945df22e487abd177a89da8ef5355111472a4ea4f88156cd612c7)))
(br 119
(br 96
(k 7 10 0x4a4ed26a8b9da9f26a94ab41128194856912812949e9128d9ab5c2b6522df339a88ad64accd62e2529aa449f76c1c5289f7689f27a44902d72b66b0911e539da2fec61d48f9c8954f88bcb437903154d55af9)
(k 7 13 0x3e4449371d2b494a6ab19fa26b637c917354f90b19f52258d13354f884c9d5a073b1c5c1a5222a424d1656cde913284cd0de2fd14e4c9158bbe4509e30d1324693d34c263abf2128394e1c484a05365093e136991c486a12f120e84a863abd))
(br 131
(br 139
(k 7 10 0x4344ac744f92a31831c76868d17e6baa494937256a20c19bc7521aa86f22a94a048ea9427d1a4891ec9a488d3267afd14a35cad4099211a489bcc95391d192af1dabd388bd2bd2a9b0409c5ae2944fa3456a72234a16ba055e12a4f9cc204e24b08138a2c4a8d73898d825e93108125d64abcec408c14a98d9335)
(k 7 10 0x2a4378ea648912b4a98c6c99abe415a2348b6baa66a246751fac9193355e8a715e952b4c90a7255826495b357cccc5f95a4863a3f49ba7a9cc3450c757a1828b1ae2348b60aa42fd1a9f11e4d90260942bd9ac2447875539294c52a272752629cb25369a88f3045e98264a9c57a55f2ed))
(br 124
(k 7 11 0x12a4e4957684658f3322b179ba3c192ed5e82557aed8fa6c10a26ceabd304adaa8bd46945304911454ac3cad8c88d15b1517a569d44495a21b3b1ce324da5592a726e1124d8eca29c5324dcad9d47126f158b8912344c99246c5458e6e51c86b267698857152739a9d54ebf)
(br 126
(br 95
(k 6 8 0x35d1d24a9ba4286b2445d928ea6a26b3726a90c951a9f1ae0ece60ca752363a23c891c54aa90ea4c91d3892548442bc449535a89c592bd)
(k 7 10 0xbd2b427d7a638929dabd31d922f464b1e6e8f0948c2bd92887af487b1dda8b856992c721e2a32564af63e9b11d78875152ed608548e278a6c87c657a4dcbd64a9c4d4528514ac845293e4abc4b0a124a5e225642815791d19321051235524953f350e62b53e3253544c5d82d7))
(k 6 8 0x464d717a9b14e26a716b84ab5d3629c56e2e9b5e892a6d7f0d0bd17b37478bd4d83aaa4878eabd5397e183353b5af09))))))))))))
(br 118
(br 85
(br 124
(br 135
(br 141
(k 7 11 0x2e48ea5a94a544a89f282958997c4aa0e24c712544b63eb9a18aca5449ae6562e626772725063e0e3590d338ce469d16565154189a3c54cd3062d052a5ca4e564ec9da83538f8c725463a728f8874997c5663e9fa185aca424d6a4fc86269b1395063e899190e7214e686a7)
(k 7 9 0x88a429b0931fe5a24c5a9fca790d0c4088194c1c28aaaae488b15032b2761e4915384796f336b860a3c628a4b051e8195b4c9da320ef338e87918a81244a7b065209b29c779dd745ad1434ce229d822bcc540d064313))
(br 141
(br 79
(k 7 12 0x26ecb1368988f518cb23c9b698b90f54dcfacb13769a3c639a69b21d6c234fd3144a98b438e879204c5a084db1d13226a3ad9ac9b93515262cde26f7060d0e6aa0c7c4c9822348c91a75489391f431d0cf2a7)
(br 72
(k 6 10 0x2e4a712a5389ca6d8e12b3f43c7c21d7231d9650d3f53bfc07532cff27d44a9d16562324f10218ceacb2d6aa1375330cd328e728f)
(k 7 14 0xb6c7c50d4eff12e5a9468f2625482fb14cb4089b41ce2671720b2b52e4be2e422298ad4fda5a822d6b297163a1a822d6b2878f8659354a97287135b0aaa25ebe770979a96414130ad52a0ef4162972677f89755c60952629a7451fea2aae5b3f48886730ad51f2b2aa839075390731c5165630561a1aaa7729dfe41c9b579134ac899a7374e51f1d)))
(br 129
(k 7 11 0x4a533040afe6f150b929c8fa79130ff434d91783a4450d079685aeaa4dcb91848162c5c5466f139894317e53cdca0c4e429f252545459a89f1fc7f93e95314bf9089b0c253df6469828f0c14796ebf8a8a796a5f0ce9f29e4553daba3c49afc5f98a4fce62e53e26c8f5a9fe232b)
(br 137
(k 7 11 0xd71ae4f87fa4d1f4b92b3fd2c3f8ff53e3a22daf3309b8e9aeaf08d8e8cb3f95e29d3ed311d35d5e0be579354fa544fb2c8f95e9ba589f4ada620c47996a7c743f88d47cacd799c5452e622d246d25351363bd2c1de9f330c63b8c54593f458e84d6a2164c1a2a3ca2a96aba7ca5935a88c5a2bfe56f7)
(br 105
(k 5 7 0x13e23e2b2b18a0ff2b4d94e255ae2434b27d9717)
(k 7 13 0x8f11f1f41c47d2e12e9523e672b22a2325d56195a5c7f16a8c8f29693e664558e31dfe28c5fa86c711d4b98e1aea347cce2e47418f1d88823e3b1f8bccc96a8a2668f2fe2e154958a8b091f33246332b7bb2c8b84dcfe4e63f636389529e7e2871d0af5ba868323a9527253e3acb9984e63e9bb1c4b95e5397e2fd473f0c76588b12e3fb04af47cce2afb))))))
(br 96
(br 129
(k 7 12 0x18a7729ca79ee8f22a899154868e8311ea793526a8f83a4449515242839b93d22f4f085928912164343539374b5314543c91a4290b40c9485c857e4d47ec5ca394f158388a915316634724b4108d3594f3589a7c858be242777f8fd1ac92ae441b153e267253f47dc551e10b2673546c5449a17215fcac486860a790d3e261063b91e819592d040a0c8653ca60f0f)
(br 94
(k 6 9 0x495357bc4c3a9527ec6c548e283a5689c3c85a7e27dee4d4fd27e3646d1387a9c0ff3341889bdd1b4f94746e1ea11f67f9ee4d6124e4834ac9f8588327c7b92e3fcadfacb)
(br 84
(k 7 11 0x7d8833ee5627c4cd1a8383c54f511346e6a3dd1b11b3bc24ea10f969d5eab9022ce31d2272d8388e87190a5df63dc4f92e459271b34cee4851306795c3d06c514f27c47666f789937272fb44e2e46c50666f743c7bbf4309337d87d46c56568f099cae2a909338e81fc8b3accc4fa8c9992b7ba0e16bf)
(br 79
(k 7 12 0xea4288f2e4cb469591ee53c5c5c9962454f437e88520e87a428d62c6c95a421257bc5d214687ba1f2b4858a1470911a62c6cf79ac4cae873ac892a72989144566275b88bf40841bdd0f958911d4850912ea845091328cd641a366a314cb1969590fa1a0c9ea9cbf90c2c0ff13508fd4250b6587bc4c44dee8794747dfb2b47889a15210ea42c5d4ed3)
(k 7 11 0xfd42c752267dc943ba0f35212f509ca5c7f83890a5c7f7d87bbecd33bb144e52b8fb2c7b94695afc44e128791b3de6a43d8a14699b2dfa8f12b3162615e9fb15f63ed13226ff5391d2570b5f857c6c838fd1fdf6c50fea72728f21695afe2e8b)))))
(br 131
(br 129
(k 7 11 0x40cd42454e45d113fcc44d636284812462a284814c4918b857a848116e4d4813fa46535513e3f9094b63615e5ac4e524a41c4835486713aaf4acb62223c7f0a8985524093550abc9f8ad1c5f8b722a88a7c4d6662b33388afce6455452448abf4ce0815fc54454b254a6289c44ff2b29295a5a4ac2e495a7ab32d888951faa12441fd3662a06530f)
(br 94
(k 6 8 0x4e5fa4b53584a0494a120fd33b5c45a7e361463fca61ea111647d0b9f9138489728c51a3c3ca7e3731)
(br 139
(k 6 9 0x25caf424fd0817ed0c4e51585a8d13256489af330e64c56a272a347939217311315a8cf4328d3e12ad71ae4fa84b8aaa9ca055f1b)
(br 149
(k 6 10 0x30d173f12a14315444fe0b25657f1545ccc5663e17250d85517f89719d13479331135a99c245860a3315aa5c8e9598f843d85517f9cd2a50c4a9475c9cd134fc6d0f)
(k 7 11 0x28d1f46451c5484c4c309424887ed0d1328d031b28e88a3a0b3151469cc7df62731d1424a91d41c561612a62c646bc5462ce51d8d81fe2afb22b0b15e84c4c8c8b0a728324457b5e2b3323a0eeff17cea2bcb56b8ff17c8f48831ae45f102530fd409234328d134fc6e6aa9)))))
(br 138
(br 99
(k 7 10 0x21f2b2371f0978f95e0e71f464f509199a074f2fbec2229aaa71f8d91f1538fc6df613e87d3c4d49fa7a1f2b81a6c51833cae06bf23e10699d1d394ad3a4a91b03fd442c92a6195bdc5fbed321354663efb3dd22cb)
(br 129
(k 7 12 0x6996e43c9f50c4cfb086206c258626165f6a7a3c4193e5b9422849a9fa9104acd4a9488e22a622b52dd1f2b1559da8e27c4f95f472530f8989124a98a7d0fa787f13f4f43e569b15228d024dd3e29eab99c5494a8f2de56bf)
(br 84
(k 7 10 0x15f0b0f789a568313f2f9218f95efb089a3ec3418af7da848da267e92b8592b7ab5c8c8f58b87ba45110c21ee69d44e288ad6568f1f62be760fe5793f132367bc7e6a3ed1b34e2e23d47226972bf1b23e3fb0e569b08328e164747bcadf6bf)
(k 7 13 0x4c91e9b2fc899f629c95a3e2e4ad7e8b13f1aeaf8593f2bdf619c9fa5cd38fa1e2168dd8d3305f69b5d0f14f7d8a36babe2e34c165f73f0ce699ee46d211e4814445ba452f1f1161023c923334b9a67ba3c5bc3e5695047b4e564dc4acad358d87bcd626135899356b936af2fe169f))))
(br 82
(br 129
(k 6 10 0x9ec849289bcf6428311ea7a4450d1390840d3e4b0f0508fd5150f3c8bf40d064a1fd0f0eeff2a24e8cebf908164ee5f9ccb558d4f4c6232b)
(br 139
(k 6 9 0xa11228f12b389313c8d757a544889b2545a9c6424ac6bcf622a90f72566bbf46ba1f214c4e22370f50af48d8be8b4c96a72185931495ee52462ce5fa23ccb2fe1281)
(br 94
(k 7 11 0x3fd0b3dc506170f2167f838ce5332672b7b8712861f1913935c7bcae4a4961e4ac95cc63628487a5620cf74e67e718cbf43c8cb10fa0c7c87c4d0243d43090ff0cafd1062fc9b20c952885317ea320ccb0b4087f508a34fc35e7e7fc6c9590b9fc3ce321)
(br 144
(k 7 13 0x2167dcfc95c7cff2570f16e4fd0f3ba8c98861d965647d2b3ee7e2268fa56c540a5c8da7e69a4441902af21699a1e44cfb4a9364cd0f3b87111342d066b97e4f0ea2d4e239d4c42ec61070b8789b2563669cac8590999a1e254c58d9deee0fb41b1485afc398fb4aeca959faa489a162bc42cb33f7d8a1216d729dfe8b)
(k 7 10 0x1498891d43e831f087d063e7dc64466163f5118f9197db14d71ee1ef0b8e9093f63ebf1fe2831d123197b8a5bfc46e631f7e941123194461e1490e7417e889a667ed05ef1d0fd3889523d2319445532b)))))
(br 75
(br 152
(k 7 11 0x1fa0bd6bcce131f45c4adea132d7848d723c1235d9a9af1f23e9f7ec6c7b88f44666133484914ac663e09595c7c53cfe3616af746e2efb04aa45ee213173889f3ee43131162573f04895e431f4a80ea81659726bccd7a2e44853232d1340b153f0b)
(br 159
(k 6 8 0x7142c28e16b90752171d3ba5447cd38591f8da9c3f53d46636d70a49c47fa16952e4ee23afd6bcac8b8a912a7112a918c8914ae221c4408e3392569529e42fb)
(k 7 12 0x3ec9a89ac645388165cf6430b21645d9611da7c85f7330812466a1226bcce4313113879098f89cc7d2d4a5024648cc2c99c7c27c917bc4c26d5223cd73891f35d0226cf5465222053f1b9a8505358dc7c23aff8dbed8e4f44250248cd465cce2e46c47bdd0b122478c526a5498b1d46636ff252506330f21e47e3a23cd77fbf487c46575b)))
(br 152
(br 47
(k 7 11 0x48c5cc71162c7176389526a8b0918fb1e36fb095cfd166993f24248a7e370b1a67d8d38588f88fcad6a950995ab1c4d54e859358fa7e36fd1574892b3f96a122a7122fb2165a90b4acae7e1474d89124a7953d0d1328e85cad3e444909215a8f2751724850b4c96a42cf29f0c588a42670a788a1691a788d07919d3eb92564fa657f03)
(k 6 9 0x1fa9f04fb5dfb3f13f1327e63a36fb17e29c9512a41af67e27f1b18ad34fc2c4792b44d3e27cbf63bdc1732b3b889a6cfe227474ac88d3d1e4dc85d3c4a97241cac9b909a3c4d3f03))
(k 7 10 0xbf4acff43c619fe13f435384329c2e53e4aa8cd36bc6c4851911139d0d4e50c628eaa9464a1c857e1ee8395c2c889434a44fa1f25539112227e94f2d6167795c0c2449abf6362570b9085492563d1c85cae222c69512a909645392a751ee832442c90648b1e32fb))))))))
(br 101
(br 124
(br 141
(br 79
(k 5 7 0x3b8d35386551b0444d2e638653d54626aa09d47ac5d26b90632664231c98bbcfd30982bd)
(br 83
(k 5 7 0x11118c770b5288e260ce4628a560c74529ea11a6322c7f9dd6a1fe7726c18c77afc658691)
(k 7 11 0x514fd25c8eb1c4686f49a44468ef47d393388f47c30a23470a3393a8932629c87e9df2b90a252e1de970c28f26223e22754c8c318e9311a1dc9377a5c3bcee1dc8f31d369948ad43063a2f43893677ae446b04ea11f32a4c3b9eac148a8c266428888b1de774886509347cac3a9dd824dd1f3fd5f619390c147cad7aa5)))
(br 123
(k 7 10 0x45c3f9221968b1318e45656246262671d2268ca2b2b24532b722626a98c4d15959171331525a1374598c4522b51179c9454ee3aa712f8888f93c8e9bc95afe6e2228bccc24e2e8acac3898248c4d1e45d0212319475fea5)
(k 7 12 0x1fa81121899132456b292e48b86ba2cc18988cc8c60c4e2a45c35cfe4fc4c5444fb0626ff23e4a62efd25315a5a8c8a8ef1fc3a92d48a5d6a3bc8f2048aa2ec111e45dde8b5287f0d78ba3c5c91760c7c8b8c18abbd473317a2656e5a88cc8c28c9fb1c7c8e93f177e93b2dc26d22b58ab1c7e895a945294f1714a4fc4d824a56e23cef11f110a79bc5c47c4d6ad3)))
(br 94
(br 132
(k 7 10 0x28cc713593a366393321089a08cac11fe0ff9ea6327859410799894260cd6364b45c98f3118e5c92e4de373591d8c46cc72e6b69188da24c72e66248c918753d52ea3295020fe9f0a21ea6540a8d83392364cc224795393e22447a656b1b98836a3c7f9191b1433344c4f91942c9ba9c8d2ed7)
(br 126
(k 7 9 0x9888b90a247124e998f79292a3dd4aa11395293913f519184fcad83170832c660a8e4e1fcbf999391364bcadef0b2323066a2629b11ea526661a5e5614f3129447e66976b890a6261246a114244b053f1b)
(k 7 11 0x12730430656f713328e3241bec2529c98cc38d855ca38d9ef194854a2432713a5194e3bdae285214fc6e460ea147354853f1b60bfc51827d82a3928a99cc9728c1d546ff0976bbbc305469f8d87fcac7fc65ee1fe55146672469d14649d3ec11ae48ca34fc6e430b)))
(br 99
(k 7 9 0x1024fa2427e129911b7ea12236f713efd13f099891b3fc4fbf48e8750fe950ff354fc2646b90fd8c8fb4b8953ec266997bc4427d2a4cc26624cc49a669d1ee910a9cadee276837da662ab724648e12236fd4248aa2299236849f6973a84bbf51112e4a9124cc56562ba4a92e91c447bc5522b5)
(br 119
(br 132
(k 6 10 0x28c3fd469f2dc388596e25198812f1b23e62996bad44c93e27d461271b0996bccd2eb924e4f8a32dc99b0e3aa5099ced4a06551c9d0b09e995471b06d8db4d3ec1)
(br 126
(k 7 11 0x22b4b16a5cc9c4b9e42864e1fe5cc9d3316a5f9732351d8c45e962fcb5938b522ea599a2c51d17529274cd1751b044fa2e45d4a4556ad312b528b79b4c54f9233044fcc572277314848aa624c522930911dc9d9666290a956b1b)
(k 6 10 0x9351c9c3564f1922e0eab52fcc1998a3ad4bf14ac193c5452972273155ac6c2b628e33230c38ca94c1938a32d41d5464fb0636ff0b51829d0f24e98315998a327c5192eb92d6370b)))
(br 139
(k 7 10 0xc542447bf54ac11391ef2b35e5e35c4d9faa547ad43f4f73aafc8d847cac39a36478a323d32d75a8a31472311146a5d729527aaa8ee3f51e0ee6f2127ea3d461ee9b25c1af093691d2452e60a8d72212a33dd7e810425aaa35f9271fa85a8c4eb4c50d372de62cf5fa85c6d82424fd2122166560a8c4261648c954d4c57ea5d729f)
(br 144
(k 7 9 0x918d88da5d4ac307f25cff958a36bad42762a3549d6992eb713b7d8c1af9093ee5e3ed2b5f9270a75a97f231275291324546c17fa2c3fd6e2757e46c93a36ff60846e127f8a334e16c14388a9feb707fc8d0b51afd329f)
(k 7 11 0x2fc859fa246a325e1228c36cc4978dae484893bd6262e61610e3aa8dfe3d442bfc849eb5f041235465c8fdaf9d451a1e36c11fa48c975c90b26225c47cc636fd2371123e4a4fe2651f155a82831f859ff271fefd1fe5054a42e62f723e122f747c556e236b913a3057269c2cff1153064e305a68dbf53f2b)))))))
(br 97
(br 94
(k 7 13 0x778ee5fa8c23284c9d0346d4a48c2d63671305468f1fa8488f41c8981895242972428923e36a71fa23e127b88123e0640d8e1026f23e369b14a18238d6d4614a51d6e665388131d361467106783a6c50dfe28e0ea78dce44264e63850a3c529430911945c1e6649e262bd2731df68301c51f1b4d91b4951913619d1e5fbf45fc854a1fe83a2c8d98e9b5484bc9c20e8f3fe368199d432b)
(br 148
(br 80
(k 6 10 0xd31157e889a2dff2111311f2b14f074892b0ee8ac4c8aafc8a88da26639a8a77e9370764c0c4ae424acc148c95c55fa10f452671583853d2c9b4ac83b2606ef)
(br 83
(k 6 10 0xff46c4a982488953044d8a198d3f1de32918dbe4a59133f5a6ef1126086b2271b26d22057449ec6b44c83c6c48a6d9303)
(k 7 12 0x1133dcc7121449923bc51cae7bc4d230309147883b2483a56914a846e569520e8983ac7c8f8d91b44d22f909595a0e1fc8f89c0c0c92452b1f8d89581b1d36b51134582d5f3138d8f931c89c0cef4d8c95f8750ef3d9164da4481a0ec94aa8c5a9823bd032d57e62889be4c71fe83bbd0344907089ada0d2aaf)))
(br 67
(br 141
(k 7 10 0xc716a53be41c4c74d9213e4425473f53aa488a5e444a09d63e26c8f11e675acac11f54a54a17d841d3f4aaa4a13b91e4843ed533f1199fbe50353a4411663a6c83a556a23d5e1224abe427f3583c0d4ec9)
(k 7 11 0x4cc99bbd2b40c3be464fcef7d8a11067c9f6a995851c8c77a5715838fb888a71155f936c9077c554254cae07451de3bcf648d1681877abc538a764c0df63ed0712233c0c88a0e2fe06a995cdc07191a563ec97c0d929b5a848bec7da068a88388cac9191522b0395a6d52c7))
(br 58
(br 184
(br 84
(k 7 10 0x40d0720e81903958f77dcdc89a0e22d7e14c3bc7f91a8d36810770fb4b9462548d2449e144e6a79fc6c779f622b2b256ef4db1c89a3641e1229ca2a7a512d64231431495a0944609e63a3f44e535519c4958a78dc849aa4632ff)
(br 83
(k 6 8 0x27eff0fb9f9a63fdeef918269bbca3a26908489fe479b647030fb9f9fe23cff23250dfa69cfdf21133f3fe071b)
(k 7 12 0x8ab1c4788194f3bd8f2307147c6d36b50819c43ed138192744d2377b051e5f8ff4aa8c8e8fb8a8ff46dfa3f4fb12aff908378fe5fcdc9988c9c4913064e8f0c18e8f78c91990bfc1c51f1b7c89b8715a90932a3c8da569b2fe0649c28c9b40d8c898d38e8d38c955476127112754c3fbee2a47613372067d902514b59173d7fc85dea5)))
(br 175
(k 7 12 0x951de8b2268397e34d0312f534d881a429b2fd4a1de3fa6cbf51a04212d3778294b5899f7274cdf212260c56068f206193210ef1d8990329c4aa8cd6147277d88ecdcef40c52cac5191f1345bfc116a5116a914a51a54ee0ef1f081485525a97d361f2a51f2b54788915c3068290897272a39faa423e973193f3b91ef953c6c40d3647448c552a0ef8aa6d6a4ad1b3ec47d2b8aa6d52c7)
(br 142
(k 6 12 0x45a363fe4217f3f2aab0cac770972f8651ccff3f8714797f6b7c88b1cc51916ff23c4d9f68177a943ed1b7c9dea725640a36254c57f8a0a558ea9)
(br 163
(k 7 12 0x12b1154788da3d4623d3646c9ec854f031194794e34d3622b451f6ff51bbc46d362548da6cbf0d319e4e818678da3d4a3fc47c6d4640c9cc6d4ef92069589b4093f1dca326c819f29fa9e364ad21204f97faa42562a2128aa6d6a485152128aa6d52c7)
(k 6 8 0x31d2124223cc74dad4819dea7206455197792b90a9481a564fc4bcae364e52b7f91522a9b639554e502a92122572181852a047ca068f8992b2570323e4dd5747be63741)))))
(br 49
(br 184
(k 7 12 0x13308aa86072b24e3be662d4a195925125818af89c843391e51c542a6571140d4c7d8a1958fb4ac29d230347840e7e4ce0e3d62aa113f41d8aa940d147db1c0a92863b33ad890c4e9612a2a4c18ec9df62844852e458fea995bfc5792a4d91e20f3f15251bfc5aa3d122a49fa544852ac927e0e73f2293f4aa454f1b)
(k 7 11 0x5fa8c81a42a11ea40d0762aa42fd523bcbf5191357d4c34d337781f6267dc9c89ccdf21f7154ae068f17e5384aabc51d2cd644d16284a995851c9df6ff1f6455034db1c3e51e0ee9726c98a3d6a12b2f8ee9726d5223d5e2a44489548be54f1b))
(k 7 12 0x1dc6995eef3e457a54425428b0a92f9365793f3e54e3ec8ec8415d532b40cf93bc6c27ea349d1b7d89540cef3e4b615e51c0c24546ef14e3f95e51a54d641c90c4c1656f2b284778a19599516ff08b1fa839ff2b3bd035289722c9b12b4b8fb33a0d5213cff1fc8ebbcbf5188ebecbf1463ecceef115485f68357a04779093fcd681a362a65628df64ad1b40d36c7))))))
(br 105
(br 91
(k 7 12 0x3dc27b1d4654f0b1ae10f539064fd2b3b8f845894c552af58994f099539ae9d1522268fced2ad585c843f88f9fa7ba3d3e2748a9157ba3d5249c94c550f11e8788f8abdc2451efd13b4e93b6ac2d2b2b0951292651f1595894cae1e28a4843294f454e98c359161ac8b4ea644aca626f910624b0b22b3b5381933b52d128b2769493b479ee262749fb548a9312ca3e5703)
(br 87
(br 119
(k 7 9 0x4ed17137465422c2a0cf5024fe431b13b4788ba95159b94113d8ea949aa73158dc249091b9f87b46c94a6e2b0321e8990f27cc98d94b0a64d90f3dcec1ed3b130f69ba331b908c52362534189a24486268da6d02f9)
(k 7 11 0x13722a42d4b13132d71ae89a7c6b89fc6e1e27e2635d13486124fd1327ea735e16a910f5493689812640d3c899bc544dd3d8da16a56bc5c4ed36276839b88909d844a3652a13d9291933b4dc5627032068b90346d4e40c53c6e6e54c9b9214e903176b88d98ca521e6ba64274c6c907b4ea7c359291932125341448c927dea4da0626f9))
(br 90
(br 79
(k 7 11 0x1eca131442d1f5390f7789523e91a2e8aa8442ca6a79b9cc9b9de24443932614a91524d422548b932ef4d89ea628514c3a9313b9119e9254f1b1de11577a2703227094d90946d4ed526e26c7b8988b1323bcea9b918f91514c4c31520651df31195923133311431544477a56898489d4999bbe6368f)
(br 83
(k 7 11 0x11721ef940c878819de8b14a9b97877b24a67322e48d1543d3f54891326063249fcdc3bc4df2484a0c24a0c4c6b993311fa1b4a584cf5df1b116324779f2a59d8a9be5031121c67aef8da3c2444f6430f549ded5)
(k 7 13 0x9511f130ea87bbc254ef8d8ef47b5c88a1281a2e126a93e61e8f82a4a1438ea2a6b72b47cbe11e8d8f76aaa412c8795c0ce207b81894a6288a65f28f064c5606d589881a1e43e3e7323f1b4a9152770f21e848998aa3c4993248d153e443933312bc6c1fe468ab55de9b)))
(br 96
(k 7 11 0x8b3e47ea1222efd95bbc8fa267791ea910245e6e1de3622f3746d4240d1322c8aa1eafcac3a884d6d0f1b47a7c13e27df28f8981d48fa7e368f77a8c40e52478752450f8d88dbbd4f106879f246dde45cf54a52c29c2c85a748f2b62581e67a7545ce64dc9ed6d0e89c6d3e4d47725290a6a3b9d4f524a8a9eaa10ef40e523bd1e27c92bbe3689115449033ba7592a7)
(k 7 10 0x23e899de811df1b23e44d031f2a9c3d0247e369b2568f9de9b88326c448f72d4087ccdc9b44cef8da7c2961e8190f7c896cae228f1034893213f0343c4dcbc4fa3e7794ce6295390777c9df1d246529f30f152819de911521cd229f8d889a1e1c5118dbe4444719ec0d1ea7)))))
(br 81
(br 125
(br 100
(k 7 11 0x1ff211727fbe43fc0c4e9fe22ad58b93f13591c9c3dc857a4544693a44973277c9210812768a6ac54449832581afc5c9121131b818a70a7225f2ff23d164951310ef91159d87ca0eb99ac0c5cc5d0227485242815eabc5f92a102bf9191b47d190fd5c8fd5fc8c8ca068dcc44a88d5fc54da2bc8f2fc204878dae5f21fe9509b8dae4234998c8998aafcf612192afd12c7)
(br 72
(k 5 7 0x7fbe50323a5c9156a9feef08fa6cea449334ec4ea5b1f5b972c7)
(k 7 11 0x45cc718e548e29b22eb90997c9de3e521132ef5f8f912a40c5c8b932ef578225214aa344492a9963c74304ff90a0622b47475de1172145cf9242a08a948666ef0b99f97a4fc514e25cc9df22c260c55df475f84d17e54bbc5ba54b90898d8892a44eafe2a2e4bf88d1c5497339639d440daa7f881cec8710b40af55e112b7089549725116e7521c1d55226d72991238caf58e83)))
(br 133
(br 95
(k 7 10 0xb9242bd28a8abbc908b99f915265de48d7a22a1529991c0c9392791af6aa8309abfcb9548d58b8909333f4cddf1d106354818b8224c140c960649cfd08391c857ac92c620d259392549d3a20690a6490af5fe4fcc140c9fc244093f3d8991d66260c9d729f)
(k 7 10 0x7723e832768fa9c1aaa95384fe76d53fd2b2124b031154644fd3348c74418952263b21b889d262b94cbbc41cc14e8c1242957f9094944f8eb315caf4204958a94f22c9524260af54e13f212f51789814f398dc5e0e22e8ea4a8aa0420e2a9aa4aa122a92b0419c9f8b89f4cc85deaf))
(br 129
(br 95
(k 6 9 0x125040c1e77152762f53b2312748d170efa5dc4d69f0c1909234d53b45c4da77159892313140a428911a4ed3a4ed02c192896a5298a6c4d65226a818acee0ec9)
(k 7 11 0x64a1e57a6c8795e3f9211d49123690b244ea4b0f53d0c129879ecee43cff44892a5a456530f4d89b224455370f0b9224d69f14e448813e536c957c4c5c9122531348c94c551b26eaa4251548489d2c98a469ba38306424f48994d2c2265291a6e1eef2764f92d4a61e06b29e37354b4538a1224d64dca59209ba3a772d09d9d93664ca56f07))
(br 141
(br 107
(k 6 11 0x14b210a79e9ea8a9125289583c5c50a424fd1584bbc479fe20e8d242994a93e2648743c909439fbfc8f27d5248c90a62fd1330977ad45493d4c4fd13f078b9234c5deb9)
(k 7 12 0x17a7ca86a704a913354f88926c8cc3c4793644b249aa7df3131353057a12a6b192a78b835a0446b05f30710229429513211074a91e50d5b27aa1d85124da0444a0ea18e8894cc468c6438f6a71f29387890d0d3550460ae53eef17a5c95e0ea950f947931272f94daf49f8fd98896bd5f2b98f88ac24ff1727514344952205315cc747fa444a8655ca324491f4dc3ddec7))
(k 7 14 0x4250f1ea7fc8423aff9982229fa29eab99391d1fe9109d4dc3e52f921255484d1e96354ff2e6662e52909d94a6e1eef1277c9de49d7a3e5218e860af44d8c6f90634d915465254851d505293dbbe1e2f44690a23c9b4091744be592107a59ac4b5273dae53eaf045ad6428385aa3c9d16a48e42112b58bb544c5de8bae61211544ca49aa1eb924e8a82d8a28990abdf2d7)))))
(br 125
(br 99
(br 77
(k 7 11 0x8b9fa22eb92ddee47cef1ee8fae637310718b9473bd1f50e36f916f2374709d64c7ea71529ea38c98b8a3c6d177c91716f3b276c92772b0a246d6a4ad315bd1e2b031495f88aa3e3e0f296a64fe4c49127298a42710ea3c911485326494f47ce34923e95236ef5a851e22f711f0346d7323)
(k 6 11 0x1de7fccc3a912484485125fc5495c4532b513222592af11511962be48ca5c90a256e18c7b0f58a912b701ed3243c565649d153dc9d8c843c55ea8f5484a944872f55e83))
(br 87
(br 100
(k 7 12 0x11b8ba4c90a2b031214667e1364993b217c982ef1033bc5f93947c5d26127153bc8ac0d36812328a915608c107b4fd5f909dea12888aa850e2844da044854253c6c8f8b915113214ca2c53921418a2c8536bd)
(k 7 11 0x1de23689172c129e818ba4c409de4dc909377ecec991de294a24cccc28a2e485331345845c84242898dbbc485de99089338a199d1b9088f225831749c743e5217f97212cb0912a51de81a4d02284c114420512fd48477adc465f281919475de3bd3f90a9676465152673f4845566645521b1be48cbbd03439254657a83))
(br 95
(k 7 10 0x45c548a2c8d7b2b1ee107b79cc9099c7f64c0c7b877c9cf722a88c0cea3dc9aa6213ac190a2b0364a4c858a2c8dee166661334528a9d16ad58189d49955524a924cf703abbd53338e87fa647c9829d24a4ce328b85f2672590a064fc97ccd0377a846a9ee81a9d928b)
(k 7 11 0x18c9311548552106997c8549f25e8ff77a0d2e1de9d3547cbfc8ca3a8aa3d1733121548997c8a9132f907fcad527c8895ea5d06274d53fc5e9137ca3d17270838a9724552a5ebdc3bd3a6a889a229da451e0b9989df2b25e77b25261de8b19c7f0a3c45157ba3c83ae4d54191522c8abdc3e531979157799d3703))))
(br 129
(br 77
(br 91
(k 7 12 0x125257111ab210a2a652d4a521a1a56242555232989be47793b0914846d25653478990b13e1cc4893aaca8a677795f3bd8f4795c542562a88a564443e52288d1e5a44445a465307122216a51de913a97a42c2fcbd322fc5b0ef4896ac99483bd233b1137bcad1e144c92342d9fa1d4da790474fa5e77a457211597cac9d91595bbd8f31)
(br 99
(k 7 10 0x5256a54a22445732b1492d642ef13b648a92d5de1de35041c465a4456a1263520ca2a995c540ea7124283548318f65f5a82d47588a1f2d4a572f90834493220cc2257110c5a789f326871713e77c6d7229e9107ba7a868da7c46e86c913e438f64bcbf27c6b2b22a848938dbbd6b31)
(k 7 12 0x41d4322b2f20f230d5262b98b95719d0791a7c24ca50f740a0e8a3bcb5949211518aa2290a941c642b56a82f4a525a227f4e8f90ff075ccac1fe2e909720e75725e7f19e46485f225e33a862a1027f83b2453c64cee4a43c87a752114240a42c98992122243e5227cc99a91b90c4df214796a7c88a5a1434794c3c9688194b260eaf)))
(br 69
(br 95
(k 7 10 0x29c8aaa49d1155bc2c98931939079f8ef4dc2754f07a584e9033785a7c48c9dc54409214cd3a42dfec1928a7988539272f22ab71155094f3b09dc556f0b9bb2423c909656a24cf742d3e112608c1485deb74e84793a7f95490a2aef24288a2a9aa055223cc919c93a164566a810ce83bbd432b)
(k 7 11 0x8941d0b0629962610e65225de1fe0e9f1de0f6a744cef44b242249f2428ab254e3053145488a2b0b418262913b89d44d5453b26261154792a65226649dc4951364a25de4c52d27715123294460e2173f1fcff09f3fcb2831310ff112ca3c4a4ff999264851585bbe56b7))
(k 7 9 0x8ba7d0f14e44b2477898d0c94c4e964c498a64ef8584793f310b94ca528abbe56b711b77877ad45a843a3d531595b1c50c6b648608c11025ccc62e9f24a8a89998b26164c44ea622649d7c92960c84294b5275f3110a12765e57cfd4d51e09eef5bc5656bf)))
(br 133
(k 7 12 0x7789f8b9314c9cc8d9ded509728290a761e2470f0e69f246ef8daf44857a27dee484bd11539bbe1eb708395afc23646d02bd9a822e27159091b45521779434549aa7307243138babc5f84a8f7b0936b70c17bafe5613e879feb7116bf909311335b97f157786bc852b06757bbd0e0ff5b97e116d757c848d93d848b4cf6424de2a46e62ef4c8455021369d46e42192a760abc7b840abcf7a1afe2e93)
(k 7 10 0x252f91f3214244a5f23e6821f29d90894c8427652f9252ef2f52f0f1292e4d54a97a21e27c8f43e8b2b1162453b297cbdc77a428b845e3af742454e8277c3eb63be2a4549ac6c4a5df0f8388ebdc2047d2d5931b129a0c3c52d1a3253a408324ae27cc940d7d478dc85f2af)))))))))
(br 98
(br 124
(br 85
(br 135
(br 136
(k 6 8 0x2d5335048dcc432dea95c551d0d33de622328da9d071ea8cb2e67451e665854d1a6199879d3ccb8b84ec0cd353898a6481486833d)
(br 64
(k 7 9 0x4a446c853125218663330a21dd3d3ca42992aa478ad9ef314d87ba671d3d479a666992960a433d65c5c53d960a69b8987d1ee4994e5632c479333dcee1f45365cadfa1dd217a88f3cc7b9a6114f21f475114c2948d390b2e7b41)
(k 7 13 0x2dcc3192264f5fe5bca41dcad2291d4693d1dd32265521365390627acb19cee7923a3aaa4a20ee54d049cc5ce208330a644f49e916828e9e444d324aa3a715b8790f21e6793b9c42833d3893d8baa54b3112611ab70ea935c94145c8da9ce24f481a26b727aa5077958cb9ea4d33211fe5153d07749d3c24cc63cccb3bd04fa23c53d26cb8b84b9651f2154ec1)))
(br 144
(br 79
(k 6 9 0x16a4594f0344c89c7c3f91b8f91b235721a681cf5414cc448d84cb1d1b898a714f3d81bfc2648b45e062570344e2a5063e81)
(br 142
(k 6 9 0x31df68989ea56a7bfe67690bf8d9f61274f898931f7337f9130af99bfd061f6811331ea656f5516e7f9138a8d39e93f1f6af0e6a7bfe668d)
(k 7 11 0x99bec2be67130ff9e97ea18ff99c0c14a5960893126752942795e8fa34e222efb0fe99c1c578ff130f5a091b1f40ce43392e1c46b1f6186813599c835793f40cfe222fb0cbaf9fc7d8d62dd06af0ee29a362c8af1fc7341bfe662bcbf0cb4188dd04ceff498974544b8f58dd963f2b)))
(br 126
(k 7 11 0x12b1434ed37818ad999293dc819eeff95c644fa7258e57171ee63a663dd871f26e20662116c120e8fa6e815692917f4113fa0d148f91e4f8bf47d2652cc44a996196772e652ff95c6c26e83a2cc340822c99ae8cb3dd871b1ee8fcce6212e498a569c5c4aeaa8cccd831d)
(br 138
(br 96
(k 6 8 0x44c56a56799f455e26818a58da9c3dc93958ff1713f3fbec3cc8354955408a99f7554654a1165f1168f1fd5a23c65bcc2bd0245a0d1b33)
(k 7 11 0xb71e7351173ee72799171fe56712369991b9b87b91b4f0d63fb0c5794f47cce564ce3e23ec726e9f9fc8e95a41843cd5e7337da043cc6396b358f91b2b48d8c77dc766e27aa7bed1f04e91657d3df61fe3ef32b66613528da44b8b64dc8332cfe1067353ccb99a3446a929aad65711))
(br 129
(k 6 10 0x4a495a6319267110f327e6213346cae223049f266831114fcde333d1824dc61afd074aeae13360ab44cd82a8cae262a445816d5a42d5d4e99b06322b4f30619fea299cae2335)
(br 123
(k 7 10 0x4c53379c44264c195c64699e699879cce228ccf48d89b9332d63ef38889bab52b89cd4235823894a5253911f332b2becc502052cdebb3122ec18991b28b1330c584a3337f823337a2c4d1b10222c53906659851a226a7da4a226e89a9f6954cce231d)
(k 7 11 0x10754c56dfe4fc641ddff290478ee5fcdd3379c449da5699a5224c27e2e81989372b498a66f34ae22f50ea9f8ff9593f798a74f88b30ca7ab88b0ad8fbed8e15e47cac4fdf68fbcc608f2ad998256ff3c89f98895bfea2512b68f8af2a2ff47e56799848f9e65451f4f858e3e7554c456b352be9f95b63847d7c55656ff4fe66444aecc460865c5d032908f95cceaf1d)))))))
(br 97
(br 64
(br 86
(k 6 11 0x24c369fa8f24e998bf8da2c46cfda08f22af1b49c1e62a88a833323695bf6b6af0794c90e2fd1345936f727a988bf4ae92899159bc0ca0889ce4ca3d4872068acdcf27f)
(br 87
(k 5 9 0x514a5170238d72b4a96444e367d89491c971e44494656671f6253154465689a0c0e641cad2af3)
(k 7 12 0x3dcf3028cacce2669fa5c8b22a89a3af74188b0a27f7988322af310633c74f29917e3dd1ba19215043cc770609790d048a915958458e9e5324543fce43cc762e07f9c9948d91d4d66e7979a948b81dc7f95a64498ff170ef95a1cce2871d0a2a6cf246eab3113f22cd340d1baac84a2a2e51637413a8d31ee5324e459a7454191b17f031167f10e1fd361df3345d15e6a9)))
(br 56
(k 7 10 0xa2c440cf557fc84266ff90c744d428c74f34aabc3dd1b8e87b9078dc752aa720e8185141cf740c3a926659b84999c21c8b5f9d45fbce3618c8ea6425e42a09d5fea9046d264baa4ca474794c91b23e2e5151b23de6a5)
(br 84
(k 7 9 0x1030fb3a907234acf310740cea7981fde68b22e9332cdc3ecada6cbe097279d54e29c39a1c978f91721cf35789b0ea8b26491a6a88a1d7f1b23a106973183f6328dd043383ba5e37213a89ec449586741c8490c7532ff)
(k 7 11 0x236571cc3cd2a6114e46c8d9d56a23d5a52cc49996a16b3115e4556b51288af30825eca3aad428abca590a24568ad4992740c19e57215b8a52d4a747cbf8d90346d15444484eea50fe8f9deb72428d90632cfb46e3aa7398819eea724e7b8ad8dd049e899bde3b1112e27e8307f9599d6e23b1b5381de8b2b5ac85fe185110b730bf43d461988a8c554588ad51e99))))
(br 101
(br 135
(br 83
(k 5 9 0x9f2869d9cc0a26324ec62648d6998329182ff0398f2634c831bd51a3d51749860a153f1b)
(k 7 11 0xee50c93144e6144fe9911f24e361271760a7ca08fe4ccf323663c5d260e73111ed31eeff0f27bb1c486aaae933a2c6d32a90ff3a9e68b839a4c970b68f4ca94949e6224513ccfa998279cc7f1459593163bdc98a2a1dc819e9e532b71477a8f54b898a228f06f90a229b4c83ca6c3f8ee3c8e6995b81d43ad16c6145eb31075a2c44549122a4a24cc8526b5))
(br 123
(k 6 9 0x22ab523aa723229cb5889119e8f38a8a72a63a990ea439e64ca2e4591d53a9429cc64ad1d4c899c4495c55e6b7)
(br 141
(k 7 11 0xe64758e990c78f91e484b94b939262889d5261d532b511d5152e2ab1d26447d2e45d8e7549aa425c8b4684f47c7aa3cff3aa9c2663a33838a5c23d16c12323ca9ceaa5075548a9458a94c9152475b23a7aa4e2e07d54b4d4e9f)
(k 7 9 0x992531323b17126fd253151155b879a4d525385c9547911752b052e20c7511ef345ccc3f5154491d1e63cd17154c8fd5c8f35a9150ea455328b91379a4c0fa409271733a7d52c70a727e2617227d031d8b89f13f177e9170f32651ea913ea72562228f79ad62ad3))))
(br 105
(br 83
(k 7 10 0xeb2341d1308d8e87323cea23d3e8b0b92665e1d43fa1e9983a6c579174f9292e61e21e45d0f46ae4a60deaca344ea965e22a9f0ef27cdf0f47cec4788d9c831a64932221dc7190a363a222871cc7aa34a524cada6e1e11e6d1f4499d407a28cdce6991ea3b93b8cb053f1b)
(br 87
(k 6 9 0x11b212361032b3be1e89d048e88724c8f878ef0a53dc4c47cad0611f1122aef41de73308f8aa428890f3cd264fad48385b24dde23640a94d624c9f2053717)
(k 7 11 0x43a2d17088a66568eae4116a5c55de266263be3623cef95aa4899172f91e22e9311e998789920e5f2369544d6a121a792146c5c43e564d51ab50b54790f484de144fe995ca6c8b823d1badcac26c7d23e8a8dc4c87a2a8dbbc3a9117991611e5b4ca2f375493709b95a2677c6c4de220c33126f114ca3d6a9f)))
(br 121
(br 99
(k 6 8 0x1154ccecfb0b523a993ee223bcfb8a9ec2b6227782b533157d9274545795af789a2c88a2681a1e44e2a2a4b515e5ac4c5496aef2fe3693)
(br 91
(k 6 11 0x1033dd322be6608f938af3be671522b0349cac939134adee6b1335791593bec16b1525689d15ee8191124741173311032987a6c89a3a4ccf78884194f47cacfb44c4ae7e204c199bbe2a8b)
(k 7 12 0x10343c234b58a88d2d44696ab988840a54b94d811b6140c54409731141cac49cb62d6364187bd04b53d84456b1b4d87ba05171321f072264a61e24e3613345a044cd16c18abbc12749a0493a5699a8a9d8a9332b6a296a99a4e36fb16a8b849cadf612b57d5c24df74522a88ad636455171114a4b626cfe992d6062369b20deebf)))
(br 125
(k 7 11 0x4552714e458ad49c6c4995b0322a908834692b24299a0c9328856a3a938b84e42a4a240ab63693119908818aa0d0eaf15e173034d8275173309bafc0cc64844b889a051733115475264748145c9c49e7aa2c0d32b71034d96a20d5e51c56c54a19164dc753213a4d98c266838a9218ea656ec7)
(br 129
(k 7 10 0x13522457ab62645cad5fd2c8994e45c9aab57f1b15e2fd6a16abf4ccac15b1341c47cacc607723e5683a26995b84ea3645c9da666e9f09ea662224d822d33d40ab4a78ad2d4ea274814ccad7e8b11111b212fcc7a789d2a4b95382e4a29f236639d5111264f96f215a8b748c812464f48a53d0f2dcc48aa7b1109f398ce4598e5fc8532173214a42355e539733d17e53c562e9b)
(k 7 11 0x94c842432933c3c2768af723613ef746e828889d13e46c6c27d6a46ae6424848b09f8da534145d02af0af908b727e822dd164c52126290a3428819ca30f4991b2924224293a29d56a8b8f746d211ee233414c61e43e434510290c5532c7))))))))
(br 136
(br 129
(br 138
(br 167
(k 7 10 0x15afb15a8b10f27cad40a6c4dbcc11a5abccf67d8810f6994db1c4da1624d5a13e56a4e562049b79afc14a8f4888f26e815685aa3de6c320e164f63e8bf1ec7d5490f20e5fbcce211e5f99d0f11e4d87142c9d5fbcc8589935a7c45ab502ab)
(k 7 11 0x5594e9f0ca83116116815584ca2d865393341ab49fa6e4cd31568814c452d032579afc3d85aab49f266f34583fa049f08b9992af32630f5589513e48a9d37071362dcbf48858cfe57cdd5afb2ae17e71a48a5a924dad42acfefb1492551ec3b18ab31c4dadc5b9562ad868f14a54afc3fa6663abc9f08da469223d2a31cab38ad6b32b))
(br 82
(k 7 13 0xf31574f08b5b97e991564ca9c56a32559e6c3099a055a48d19a3bec26e1e16e5f9fe9916940aae562fc144ee5fcdc8f2ac5157e4da045466e8d2564d97ef179c943a8f18b88b1e23c53746b0de60f319c95bc58681186a922d573522e55836b0de62472140841aa6333d)
(br 131
(br 158
(k 6 11 0xf11564fa34a916e57840bcca7c3d5671079a2d6e116996188b4f84c9fc8b204a916a9f1f627cd74f55cdc53ca7a3c9f13eb507f2fa6556264b54dae4559a62ae1e56890aad3ea7)
(k 7 11 0x7dadc5f9a6992522fc8f4c95a79b0c98a429489d99aac26d7e43d473cd5e4f89b1f699a2d6e244ad29ea38af4a952f36181ce66810aca9ef399843cbe4f9cca799c53cfa6191aafa38e5572d04dbcd5e4f92b2b44d95ef36182496a3ecff3713f2125653c8d14f57a548b799c55735))
(br 145
(k 6 9 0x9b14f3ec4c96b254db1c548409328f56b0c30e564d9f6b71194ca9e7da4a2329921e8d27e7aa71254d88330d5a9584ea6de6bf)
(br 152
(k 7 11 0x56b0c69a7cb71a645a9c8588d98645a055a126ad2169f79afc968549035754e7a43d0b928f752d0ba7a6c4692a254e24949689b30a55322fc309fc5fa2d0227d0f54aac2ae5611e23e9eab79845a9e8156855a04994f94511e4fcb55253cb529f2509f288ca5aa9f45b88b529c53d3e7a7b1174f89f136b5638a92b5864956e1d448a354e6d)
(k 6 9 0x3ec9b2d49ba9e15aab30df7450a7a1a6e3ccaba7cd47993395c944d94e7d8fb3f8f39988b27ca95acf429e9b5792521f3d53892a6cd329d3e0fe9b29d862564dc956e6d))))))
(br 99
(br 125
(k 7 11 0x7fccc319062667b9ed323dc3a90656ccc97558a29ea7b79cfc5a88f8fe9b1454b536b511f1fd36a92b446d36bf4c8998ff215bc8c2bc9b0e6ab9589509b4cc8e3a568b7256ab23ead266af41851d56bf14b95a66af1251324ad65573f28e21c8b1ee66266ab35d3de715)
(k 7 12 0xea4ca2e91bdc2d4f798a2a1ea9789aac237311522456b157a91707b1d50f4cad44cd32b72a4ab455eecb07b959252d4995f84cd1c0f6995684797e7b32d5255ccc8d9562ad96f7988a78f695a3c830f6bf13a5b96a54b2e4616a459b45496a7b08d9289f4ca0c4cd568d846984b510638a6656bf1ea51e562d44caac4f91ea9a7b2e2af3))
(br 84
(br 121
(k 7 12 0x8dc7491a0f2d0ca2bcd34ccb5478d325b3355947545492d637151374f8832955e26cfb4dc3b9371b61826c777dc6c87a671d4b42bc7f7d9363ed07155589d266af1364cd56f70f64d8912d4e71b5fcfc16b49237318a8bf32c5141e5b1708f47da630cbf8d9ee20cbf102c31f6ab9fa0e17f1b2ac5599638a3c83a9e45c57beca2818a94b35)
(br 125
(k 6 9 0x7fb0c2ad164bccc25aab95cfc968ab8eabc618cb0833faae6608340b0c41aae7e4744cd572b57c5447d8630d5aa38ab4863a2bc2ae7b3f15e5fc56571b061a0452aae6a26ec32ae7ef7)
(k 7 10 0x44c2d6429987f27caf89aac4ac56a2e6624296cad5ec308f29c9b4c88b26d2b61896cad1d43d56d3083c4d0f27f1b5589ec3d9612e32e4e14f3f8da648d9061fc9795aad86ff0ab30c61865c3e7b173288790f46d3ecb27e99b4c4ccfa45aacea1572b4fcd346432c47b4cc2244e2b54cbd4116a726da617e8b26d8617f33558cb10247b4cc316a2953f99aae6a0ad8db0c52b2c87aae2ef7)))
(br 79
(br 121
(k 6 8 0x52c9c9695b92bc44c96a20557152824556b1b0afa78f192841abcab458b95acd43dc52bc64a46c83bc66a1970f26e2beb71b9e85fc8d0796814502ab46e2b17)
(k 7 12 0x3dd4e4590e4cc2c454e6a1892907152969fa2a29cb58d9ef3511f4ba2a264b522caf83c861620e78d2d1b3de26ab09904cbd52eb99392129d178d8b92ac7fa648aa472123648d3b1787b2c409568b92127ea72d443cb58a8a790a65ea4942966aa745de2d3))
(br 139
(k 7 10 0x13552b0c103155591557857c55f630caf0fe57b4e0f2b12d455321f67bcb4f140ab47a9a6156f565c3c30c4db4d5a32c26af13fb0d4a22a9d05d8a9e27b9fd560feab24c6191541d568f26d5e30c5a9ee4561eab1159593683abd2a0be478813fb0c41d8665861a651eb509ab0de2a513347915227073faac3ee2a528f183abd16f3)
(br 144
(k 7 12 0x15e9b14587aaccb18612d95b0e7eff14a0c3a79569746caf8e8b711f4baac8a94aaf95bec5792b4750f16a7da66af5581ae56af61c1c246cb7a9f630e0e0cb4c94a1656e5593c41d6e529567f2fc55852a0d02af958bf2bc4ce9eab0b74c90b55c1e3a8b)
(k 6 8 0x79ad47983fbcd6ac3196295e63ec274fef38aa1eb712d16a7dc552e23e47bcc4b96aff8d883cb51587aac3ec7da052e3ce2a16a99aacc3838c31e2878fb8aaac78bcd4aaf)))))))
(br 142
(br 144
(br 125
(k 7 11 0x30cb72e56f4bcff1265f9861328b5bc9c29ca52e5963fc275de9716118d3a8b5b89717ea7a2d5733156305235fc6c41d2a30516156951561125141aa455a2d4a24c4be66831073b11549c5c85832add4399849cdc839eaad02af04cadcab2be2ac7)
(br 131
(k 6 8 0x2bc1168d57c4c46d3246d4e29c57c5c53a2e26ab1365794a1fca78fe8b5589b14b44cfeab4c83ba6455a2e8d53b4c4ad5e2a4af29c57aada62a45faacaf12a46a9e36c3)
(k 7 10 0x43d1b22eaf04ea652e24e36cb0c3958cb26ed38ba46123a18d32ae6e2965741186558c32ad0248d33558d8bf17e2fd5657d0c559732b85bf44c831c49a5ca54ccac5394a60c4d5610b91a6448e36a76589725677abc9b9de8d8af2a4ef95cfc4cc8d86ff)))
(br 119
(br 105
(k 6 9 0x2bccb15e24427e2a91a055a5c9415851b1036952bf453d325788b11b1b5394515a910af95bf58707)
(k 7 13 0x8babc45d5f1b13257c3c998938d8975b828a9445d263f51541a055e2dc5b8b745a658efb216206668797e16f1543d8e27f4110b1ecc2294468276c33341927157d83fa67152662968b0b41d168157bcc2470f46d3e4b846d2f1711b989d47fa1e8da7c93a1e3ec8b8da94878732169731e3699548fd31c4ec3d6ecb09f8f245bf6662048b1027faa47f916a5938455f625228cacfb7ea055ec3))
(br 99
(k 7 12 0x2628ab2c5b91724531469410b92d96f314c99655c4c498b92aca965bf411b47d332365bfc20d0245e62081a7c55312828989855c4c099b1d3e6244b2e1ef31124b95648d322dc79abc5c96e55a5c5495a5bc8c3f8b72ae9e5f933272f35792320c4ebcec3154083789b9192e99246137498aadd22fb)
(br 139
(br 126
(k 6 10 0x1a69f30c932945287daac95a0e7db0c4e60ed314acbb8a042bd26658814b91b152ab1a661a054b4108b23c9f65840a7da63ec46d4ed30a928b2d2624c49916a51072f8a624d1f3b93347a0556c1)
(k 7 11 0x8b13ed3136af03c85f40c5489102a54d860ae4528999dd82ab65c3c579862ac48b0e3622a206727f245a70715e2e64e8dbec29c9b698adb0e3634d7208f21a049893340a5c9c879c3c45d5e62226815bd1ba0a944788d4f8cb2fc999dc8f40b0556f7))
(br 149
(br 79
(k 6 10 0x15661a092234d82f724652982fd0610832fe163ccab89a04917b83ac2c40aadfa8b11b839fe7e8989fe1133ced225e825140aadee22af73f5a699)
(br 84
(k 7 13 0x8a9e6fb0ea2bde61064cd1b79abdf6a512a3fd1e0974094af741cfd458499fb1b1faf714a2e583337daac839f67e8ff8d81fcf62892e810eea5106ff7b8f741da60914b891478fef71eeff6587baacfb3cd7e9922a8d857c542fd231b838712048faac27c6dfa12e658addc4f7272c2a0c6dfec3)
(k 7 10 0x26ccb19641c3991e8dbf44b8978dbfd86a50fd9fa0e3ddfe3dd1e3ec529fe711f6814baac3fe6641c55bf51630c55bed2e44c8fbcc12f33559e72d7badc1562aca2a5a0829507456e2fb1fa83b0d0210649bec2e51b7dbcd82af)))
(k 7 10 0xff2260ad60c4d5642c55c4da6f7226838732e446d232522e16f326644d1634c8db0e0e236c32adfe32c699968b1a69f2367fb0c44e66ab7b91546c79abc7ba363cd02c31027fa36a51ee8d845a948f90238a5e66ab7d88397ef313e4d9377b84da660ed31074590b0eef33f5073fd32ab11b7e8f346e0e46cab7fb0e7ea9))))))
(br 148
(br 64
(br 85
(k 7 11 0x3fc7ac4d0b1e27ec5c638f18bc3c7ea062fc909fb2b858ff42c8fc3d2b4bcfc4ce1642dfa0cb789e6c71e7178787f26e89a1e11af32b57e5f81cc49089922c90b0e0607f78ab41fd3378bcd398bc1c3f45fc0c486ab07a9830e565fc0c1fd2133a1f070c38198e4e62e45c5fb1e9ef346c548384e92b2fce7331fa23cbf99a2e0641c789fb2b1d4819faad1970f15e5f8af998fe87bce2ec1)
(br 87
(k 6 10 0x8bbd50722e22c8abbc339153055b1749c2c56a2e8a92b43d174d883266ad45c0c26d078bb4c87a2e22cbf3bc85a1e9b9f8bf609270ef9c9828d8a84dc5e0ef322e9f856c0e2a1e2ad2560ec3)
(k 7 9 0x3f62ed3206c70f30c145527035f98e13345c1c2fbf441da645bbc83a2a4493791c0d86ad1e67e89b87845c2c87916cb22a83b0e4225c799970f77825e1ecb0cb87bcd8e1269930c4493a44c5f9df0b56a2c21e9d42e4a61a6e06b7)))
(br 76
(k 7 12 0x1fa79b1c9fa46951fa0ab45a66f343e2e144311565ba2c5596e95818832370f2ddde3f4a88ae944f218c0d8f3120e16f3141c48d865f96e8b818a722a65916b77785bb2cff0f64dc0d8e9121630dfe1035ba362a31c34cc74d9965fad47798e2fd16b71dea79185396ec313653b4c4ad6e8b095a38338e69587aae0f21)
(br 70
(k 7 12 0x2d4818f54550395863aade62dca72ae1e792e4638b530d6e40c61bbc61c1d5e10787a9d732118e45c98a0f0321e89b1d564fd07579031970f538cb0cec71de818b563adc6384dad47994d2aaf44bc46387a8f540d36c75a836a6cef11340d36c7085c0d368b5b90718641da6ef12341da626c8b5bc0d4e91045c0c41d2af357839ccc8188341d1379a2d56c1)
(k 7 11 0x1173bcc70c717f035a94f3117e45d0353b048188d9fe7e9de26d1b81a454e40c77836c8d1644bc55ac31fa30c89a168b9089743dde32c7ac4d8e2264851361a6c4d982244c145a9e06b718e1fb3141c2990b83bc52a5c982ab))))
(br 154
(br 82
(br 144
(k 7 10 0x489971b11729da646d870726e9d8d322cc3408a746637030ce45842d02835788fa4636fb2168d840abdf6658fb46d86ff029d22d383a0634e16f108b30e0e205f622c3f917073fd033ecea15e45bec45c0d06ab)
(br 138
(k 6 10 0x45c4cd562ac4095717698ab61c1c5398630cd38bbdc18248a9e7613e48cde2e1872b55c0c2bccb2ad160f246aae2e11e9108a5851a8161bcc2fc77c6d22051a2abcbf0673faac2fcc377d8502fb)
(k 7 9 0x9f25645aac8dbec2449f8dbfc7f8ff2adee1829f3ce370b0c3216bf48891304f14f878982ab95898aad1b3c5e70318629cc37f8917d9311a66598691305ee186913060634cff0d38bc2c29e1629e8e99c0de319)))
(br 64
(br 85
(k 7 11 0xf399a73072264c63620ef18bbd43dc42d3e79c0e623fc27e26f713e217574ce570360c94858bf8189f3d814e3e65c2d1327efb4b88b3fc5fc0d820fe2348b33ce48b9169f83c844d97e4dd1353d5a2fcc311b4f958672b51715a5fb0dee16419d1b3907f81a269f0fead8384cd068992a794b44ac4792b0799da461ac68993331e9e8d7984a9e44e58e8d1064695a2358f61485f715)
(br 87
(k 7 10 0x44c30626306172510b4190342d074fc8469a1631d2181903998f741c876186707b19d6195a0c14526ad7dc5424df68389b24cd31e2c395915568ef44c4dc0cd34fc5c8391b3c53f92846b1ca2b04a298e41d2b6190799857d4f49cccc77dd862af3)
(k 7 11 0x1f681b1cd32060c18bc848bc6d969f22e8d846d2f1790903639a642c41d0396d3d41081a6d8e69997174f848907215c43fd0341e42750672460e870be5fa6f170bf26c838abcd86a91f62269f6998e6189f0fb49afcc70fb438f396b0e2aad)))
(br 85
(k 7 10 0x3dc5fc0e5622c92c0c89b1de65ccc44fc8453e062570342cf642d2e1fc2d47f4fae60ef1057c54f195879c54f11f683c85164c50717f1517e83c86060bf81cc47fa5c5fc558e710673e890c1c4197f03458859137f8f742d2181c943bc5d3ec1)
(k 7 13 0x206d31f6c71e644d0b090bd52e63c5d969f2363c5ee6988f242d32fe0644c8abed036387d9ee78b2cc74b8ff1e681b1c8db4d3eb52424193e0f169a7c69bbc5c915b1a762e6e30348a9c7788ba2681a0e31e2b512168b90b4ba0ef13065631c85cfc3ed8f15305061a64d9732108985a0ef13053e2365c98f5130483bc5e6af))))
(br 160
(br 82
(br 126
(k 6 12 0x2acc33eca59364f88ca36fb2fc8daaccb0a28db0d532b0d332cf13fc95aae161ff2b14e9f8dc844ad96698cb87bbc236fb4985324d561df2b2369f43d962c72b2b5862ac9ba5677bc49ea05a717)
(k 7 10 0x7f956793052a1bcc3256fb54d1422c713be162accb11b95b0dfe11657c2df63ec3ed56619967793eff9ec84186818b90b236ff3de563dc4fdf67fc8469a16ef418ff0ef45d02102c190c2d3e3fc6593655cac43a7d173be1f25))
(br 144
(k 6 9 0x10b43c46dfa236c37fa162664baacc31fe837dcfc4d98626ca7698fb44cff1170b31d0632e1e10f31d1b7fb2c53b4d3f23)
(k 7 10 0x2471319655a630f21e274812e4ab96c5c1fe9f3ce3645c1fe9f31e472b7b8891ee9f45c32cab7b8cb79b1c65bbe1f251fe3fe3628b2b7b8612547faa61e32c5b898add9655bdc2372354a4afb63c644b854c667e204c716e53a54a99192b31d0f18e77855a045f9de9395c6c95c2e62fd)))
(br 126
(k 6 8 0xfb10b41aacc3069c8e2a8dbbc8c93b4f9153c430ca748c668f030814f92292a7223cab1969ba463218626e8169ce5e317)
(br 138
(k 7 11 0x3dd070ab4185f95e81305e648bec6995e2bd1612ac38388b7b94915657a0c3f95e957dcac5f88b17e4d996a91a661a05ee156f313340b0c6093340b4e0e304917dc5c4ada64f5e645c8dbce16182f318657a051b7dbbc20c5fbcce20f35fcec26d7e7dc8c5f9e7330fba2cac2ad0646de64fcc5022aca722c5fa5679ccd824acfb2fc5f94e47b0d2303)
(k 6 8 0xfb1f72b1ef170459f68329d822469da468b030f71231b8b834d23173be1626f1709d4885fa4617550bf30d222ad832b262b4bce0725)))))))))
(br 123
(br 101
(br 124
(br 90
(br 72
(k 6 11 0x53e531306996f2998c3c97c44526368782aec70f98bf47f853898f388cd48ba224ae1f2d075a8896a523fe57514c85fae729087b99845fae675a4c347988f4c85bd3c4d53b8fa6cbf0fe49cae9315)
(k 7 11 0x1374351528298c4c4dd27110ab9aa5a8691744e621527ec6ca2a5a194ab14769a3e2a86d447ecc4c32b25a4b44dc34c23f45296e558754984996e61a2d8e624ccd350e230f26a0eb692e61a4b4549454d89b23ea30d23e97a571530818e3f352869bcb622f3))
(br 82
(k 7 11 0x5b97e4f21e464bd999dc5f93d24d82273151e649cf48b172828e88d90d46656bfa2a2a20c445173cbcd0f9ea6411a71232c18e8712329eb061e2a68bc64bf1dd22a71e65ea2c2f4f3378915f84d5398ec4c9cc6dfe54e3e1394f52f1f2fe2ec3)
(br 83
(k 6 11 0x2f49ab04515358c8bf3fd4511b358d89bb0e1a2fd3b8a8791448d9ca442fd222649ba44952884f50a4aa8b338c855a451b1d11b5e88f11e932ad830f)
(br 84
(k 7 9 0x2570d23f3d27b1d22224dfe31e1e29f119bcb498895d061a5963a10fa79feb710d79b0e5a950fa458c7498bf1fd560ef1b44cab2261fe1af361cd44898e265370faab22679b1e9e0f347a3488aac96a729ea4e2e44d1b4dd8715)
(br 85
(k 7 10 0x21442a3c8d18e9111e23c7787a545c97a4acff43d2a26b1318248c5496a8a8ac3e9e26b134447e8774ae8a1de7b0f999f44898e8791e23d2a25488926918ac5c5e92a2fc7f48b0c34d264f52d8887f0fe810fe3bbfd0a0e71d43d2a3fc2ddfe87a5443d2643e227f9d68a22695adc9bc462a99)
(k 6 9 0x25a4352d4287f4a9134ac88a1f2da2a6496c5c5c97a8a92b22d2a2228c90f9692b8692d8ea548fa5e8989195c5532b7))))))
(br 94
(br 96
(k 7 11 0xce4ad175288cbd53554a3ca2a6a2569abd5521fa6f30d4a97232475250eb351e70f4690e4b91d1ff25113618fb350fb2b3f88bccc3ec4d1eab22ea29ea11247c666a0ea23e7a44cd494c5e3a2a54313d99c5e1ea7)
(br 82
(k 7 12 0x752248ba5629cc325679ad61a4ae324d54521e3abf430ceb0d236898673990d61c7682711fa30e1a8488ec2493a570d43ed21870d085a12f34ccc3b4c7444986fdb091f4ad3d0bf8e9fa879cc3aa1f1310d3f4eac3a0a0430cce435e6a1)
(k 7 11 0x2571910929e7226e1f430a79aa5623c8da9cb78e91b87ccc9c8ff8eb0c4d612f323a3c61e11725c748bc3ca61fa86ce440942435e31d6191d4352b13d26e1226ca18ec5de6464858d58bce48ba1af30f34be1b2b1860811d61b2f799179988b266571d2862872d79a6650ca18b87ed04f195c3ed297)))
(br 99
(br 138
(k 7 10 0x9326af313646879a85263cc9b4cad495a3a354992628d4461e1368ca6a915f889c7cfeab13a0fe45a528ec4cf348895d4d1321e95bcd32b70ab899e624c98a34998e841d4c4d91e3fc4c849329312f53d2612c8d47bcdaa3ce22a9)
(k 7 11 0x3cc1e7256aa6ab511d6aaa44ccf38eadc2274724d114c91d4448d354849d48ea8a92a656e12689a3444b542871148a5626c9387a656a444fd0512252b1d3d41fc6f3a9511d48946cd49aa3a4450f45dead5549192671143d5731))
(br 134
(k 7 10 0x264459274cadc355e6b5054cd454c74eac309d255022d5322a488a3ab7222b53a9171e72f0eb270b597a1f2b6ada44888b4c8f32dcbf0f3a88f351ec25baa5ab1511d244f3278839593b44d2b3cd160eb2b077a0c3c3ba4444516f35a83ba0c2a4773889e8ef41409d43796e8c83abfcee910eaf36187924448aa4a2917399174ad27b4a057ea5)
(br 139
(k 7 10 0x3546aafcc30d55c89ab55294456a971866a8f535552559251364bb55721a649c3d6b31046a857e24c53daaf35a89aa22b510f8895123e6aab4a855c75111a679b5553151aa4f5e623c3baad524749aa626abcd7e17f1b0812552e5faad86a5054a4cab8e84a8ab9aaa51a0759aaa411b25948772fc8f8e87d0fa759aaad0218643d1d49c6c23d52ab11d54a754ac1)
(k 7 13 0x60ae48e9aa4a51d4b8fd1fb291331d3566252818491a7ca62ab71e244d0f456524c5154cad47fa366a8528c1498937f9026a946be4c51511ec13545aa967630c5397e51d6a3f5871b14a60852dc49130586ff17e44d86813a8ff23c8ea2a7f16a7f8fe4cd7e7555840913559ab0917f1115647dab157985a8fd40cd42dd171d1414556aa523a45879a5c8f5ab5417ea58e93d474d58aa6656a9))))))
(br 85
(br 124
(br 137
(k 7 12 0x4dc5761e5465741282a581fcb693a8ca445d4b3914b23488b4d19428b4d252a4e54b1d047a1f314a52b5b85ba9c88a3da62771d4c44096f294ad364cd31088a548f99c74428b21f4934794f4dcae33452569c869cdd398e85aa96761f460a4c8194c5447a32204714d95a23c5683eb04ad47ccc7f31c4d91e23de656ad4ab35)
(br 149
(br 90
(k 6 10 0xc24566e8f26c262a8c7c9f2bcd6488f319c8aadcff4d4c29515134e5a54447b4e1a1ff294c5fab9)
(k 7 12 0x54b0442883488851d51eb91fe3fcee5796e47a54a2846b062a3066a1fb6523345183359988da1f2d0d34ac34698c18cd14fd12a60cd6827d0af3fd4f4788cc0d7e8b2322fcd3a98bf8e8d33f50223a9511e389062052b155b93b0d39ec74516a7195291d7f869c3c79c345fbf6829911e388bf11e5f9c62a2bc814a8f30f34797e712554b17))
(k 7 12 0x57bcd03098c5de70f21e4750f21f1999a0621f3126b198da9c7991945e060fd514e3310c398d6e36bf2228c9a628a2b66b194560611e5fc45e60b54cd0e57a3c819e661afe3737056535525faa715a87d4c14ec631e962b6a69311e3584d26aa7254a656ccc26d2256b0e364dd631864b5418bd6c53d32619154b62e9129e26d330f25a2de3a9accc478b94dad5e71f)))
(br 96
(br 94
(k 6 8 0x27d3510f8fa1c899fc999337d935496061fca29ea9a9d6268f28a7aa6a1fc9d24a8ca153e4cd1387842e7a47a949d1338c93330d139aa163aa7)
(k 7 11 0x1131eab91e61fe169aafc7ea3c929339a84a57f15217250454fb2b2b51e1c4834957f3540c0c44cd31a62e88f40c5e3a1fc6b06b46c4cad1a689a3c8310692afc69a26a79aa7c45cbf5292b3ecbf0fb5fc544191ea58e8831134694a8f0fe4253341afe6aa9))
(br 82
(br 94
(k 6 9 0x26ca7254f111649536187255f8fb30d2a8127a7d879c35251e69b5a85f8fe9b61889c3c61a263a93344de31d539c409bc75259e9fde61fccea1)
(br 84
(k 6 9 0x831dc3b92b388246265d1069ba26652823cd2b5a9c4fe8f0fe1fc3fc4d6a9b0fe0ee990eec39b87340cf330ce25053327e81c2499b0d06bf)
(k 7 12 0x12b46488a333d13744d318887316c798ccd45a89aafde72524a3ce6e8983fa64b5958c30fe61bce7f0d0ee418a12566924475478ad53a2c4d8d320cc3ac892bcc8330d7e4dc8acac98a829ac4c4dc9495a2a14faf835c2eb25653153e6af392afe0613579afc8f07f4d91e4551d4d57e7109ea624f54baca6abf7983fa6cbf61c948ea8223c759ac4e2e81206504d59589729d1761917464418fb35cad5e95)))
(br 75
(k 7 11 0x2b411b130fabd5c84f9f4b515efb0d3958538e8889f4b579c7d2a6b09d186754a93f29e3f9267fcac98c4d7277186898c32d5e644e1e45c5e95240cad5e44c2f626f33fa6c1525ebee662822f6a299c5c38a2b2b799a623a88a530d223174d4bd89a3c4a90b23f1b26b138690f23a42d1387bc57aa7)
(br 138
(br 61
(k 7 10 0x20695d6463952b717e54c2c4d9a60e29b2fd8e2269b23c8354d1c6389b2fd0217ec746ca4638fb95c743a838aa42fdf691285aa1c4911524aa851a42489b0c425e661afc4797e26cbf2b4fefb40cd45f9f646c5f8a74fc2e6a3ed8e1073708fa393f56bee0711)
(br 40
(k 7 12 0x9f226a111d8fa542bc22735204d6c75091d2bd2afb21e3f84758f13ab91f798955ba0c638b78f879c5d031325492a2dd032b578a126479a0441a26a93f8831e71f26b134fa6c3f91d4a9114fa9c8192595894a229aa5703ab895c0d6e2a4911f69ba5703116c3102938d87f18e549c49fa3e95a0c40c95e6bf)
(k 6 9 0x204a120c5b9036387f5493e9b0a96989f45de60e2b59592b26a88d3e068f0639c5114c89f3cd424ac9f23679b1d22474859e71154afc8da06a7)))
(k 7 11 0x2b479a548309f1fe569b2322b622fb186252ad81a9c4cd86798a9245333ce16bf1365f83cd7f0b46d132269f9a87120c9516b139583f91f2911a40cd452d4789847d1df623e9f1181841cacfb26c8ca3688afd8f31))))))
(br 97
(br 77
(br 99
(k 6 10 0xeaa92d44c8813aab44a48ed04da445293e522b71f640c8ea2a7cc4e9e16f1d0813088dcc4eaad8f97c3d502439323a97a3e5111eabd1f689c74a21c450d1f889f2915a943106fb44d5a7f)
(k 7 14 0x89be489c0c26248a22ad4a852d231fb4344cbead4097a48c79c5c2b903137ca07290a52047597a062526f47c7f8991329e9f97c2f8ea30cbc4b922185115ac7cbf286898772c73f8f9fde70d09cc762644d7a23a79a94529eaad2d4a1a267f2fe2e2b4a7bce06f122e7d8fb378f98f88117d0322d7f1b))
(br 125
(k 7 11 0x11107521d033522a7e88725c7ea9c1cd4eaf126bf8dc5c5b91114f354886526a81568b710f3528b1905797f1b15a819aa6f1564c0c25c4494539a9e3abd1521d4995b95e474c94449107f2d8f641a655a45489035a3b3722f358aabd42c7)
(br 95
(k 7 10 0x813fa64a524c8197aa712653879be4bdad9ac86891c74f35e84cc8df27b0ea22a7aadd0216f5b1524c97b238e840ab481a85928b103143529434dd5af9498c90b6911f25e8912347b54924489cd4e15a54856c5cbd32d6d171b)
(br 83
(k 7 12 0x326870d11364c0c8b89ac4d178eaf43e4bd7f9e203fbd592568a53bc35030fd2363abda59ac27f1d7f891a271d5e84762691bfdf215277869113c489b26067b2065e83bbe5037f8a91131d0de1f3192da44245f23d44bc652ac90777e952ad2483fd2264d0ce71b)
(br 137
(k 7 11 0x3ccc90c9278653fd161c52e22f1d3ccfea512e1fcff3d8991c4f345aa4325fe4750d31cd63fcc745adc1ac838e84196c8b79abc25caf3d864abcd64a4bd12263c7486a2e434c745d5ec91358abcd16a118e40cf620c819ec509174a83fa05326b5790d3e42fc0c770812dca92f8ef4b11d3e5522627caa4ef1b4987f0c73e69eb73cc9ba0c9887f7c9dc2658e3f9a645c995497d16ad)
(k 5 9 0x31c18ead2a64679a2c2dca51e6a121a0ff4b7c94b4a98ead3587cab6371f))))))
(br 105
(br 91
(k 7 12 0x95a588a91216d4a839dc344a5414a88ca3e87ccc204b93552b4114b2509f40972994193b4a48a94af312652a642d4998a84cc55f2869ac529fa48a761869e4347996b1593a2d1f2b0c9474ad3d8d64ac8b13b7888b6aa7d063550d3e4819ec26475a0a521aa94cad1d3e4c256d4b88a2d1f132225c911475156a894c4c3251d388a548cee1a8192329e89a2df2a7)
(br 92
(k 6 9 0x3261a7c9ac21af345cfa4ccac3260623485b555221e8e93164cedf2a704cc3e5625e1a2528ea544ba621fe46d58b888cc523819174ac8d07f428969d68a44d2a99096a8b0f95a2686ad5f29b)
(br 90
(k 7 11 0x2b4324f93b99450b5444c8a9f32b0f9436b681a267b3087b3aa3c358c91ac5291144d928b4791322222e2aa90c944d171721627e8ab251635c35aaa704697d1f2b8a9227032562652989be51e13ef914138a22a5868f30ef0d24a17e5689c0c8b94e456561d6261dd118faa41d62653a7daa9b)
(k 7 10 0x11322e9511e23e268b08ea0e760b72b4c855cb7138ba7c81886bc52a2633b4f88bb543aa3d16a712a7c88f5491707b89917959dc44c42c7b9acde12830899ec44e6b3b84a3d3e1374fd1785a7cf911e8b9192b53d819f2a521623a8aa74f18ba067cb254ec1))))
(br 121
(br 95
(br 77
(br 129
(k 7 10 0xb50918b91b5adb47c911a29095b66a224a2be65a4ac6ad3e2a710a92668248e12832529893148cf99ea1ab90612448a2d8aca9f152ceafa9e5f2244e8fea5408b4a94a8c8d7a4d5292625296ca29e2455aa8d9c459e76a7c2cdb25)
(k 7 10 0x14b252e452aa49293f86a12bd095a0ca2ae61a8a91b2e56af908aa12731258ac6c8ab1a1621b4346c9296a5cc7c455325acacb69f22a292b57c8b184695c93389b440a44e656c9f2f4f9294b62a412d9eb54e24fe4a811aa78af4ff17))
(br 61
(k 6 10 0x2a44d4a91c656b508d63c942d5f254c444dd524957a1524fc8d8f09052c94fe54c345497a4dc8316952c961b0b)
(k 7 13 0x4dcd70304a64a5ca34529c4d71721a0fb352dc8b9c413246ca6a3258acac609f25295e4c4f946c6c49492c354a0e229448b564a4c66f033685cab49ab042e34f5664b154093f0b1151524d44c4f152c9515818992358f0922a7c878c954b0d9d8928b72a5330d45656454a514a51452d744e89d52d65022a2aca94db0305b9da7ca0a3a8aaa61683)))
(br 99
(k 7 10 0x4d612ad1725a95a2b66a23a86a227b54a3c2a48316f3f8685acd4a9192b712c1ae9e2a4b53da34838acac5b8d62b4b62a494a3a2d66b1508f8dbe5262f4a12b453cf92255e52d5b3509fb391ea7add1713)
(br 91
(br 77
(k 7 11 0x5163b0b0998e8af94c548488128b413c63a2e4309034592af4408ea12a849d4b54b8b51169544a2a16b2b2b3254751152c348688689fd3e1f2d4a89fa5645d3e2a48d1314186a2b2ba29154b489ca488c356af913f9290d0e3154965703)
(k 6 10 0x23e254b9959ac24a5ac548ea1aa2a2a5abe65629f154344aece3e69f1345a3c89a1a22a4494b0d40e76859161452e6171d13f5c94b254542964a0eab928a95a0c365683))
(br 77
(k 7 10 0x8bd0c5acac468815e88e88192c5c27d1d4c9250deb55ec3446d7a40cd5135b0818684aa344ea062e3560610335898a2a528135440cd4469ab5195c545aa2a88a06879152d62e4e52911b35898a0cd443449c55328b8b95ad4656f9)
(k 7 10 0xaa3fab44ac9f569ec6a8ca455424487f56a2c42e1a7c9165053322a52c9656831262f4a91525048d3e96af93d89ac54a5a9ef94581530d3dd6c8e83fd461aa525a939419a91327b17132458c25ac36a2f90a15a8a15864e1aa6d22d45116b5a8c56568f)))))
(br 125
(br 99
(br 77
(k 7 10 0x2871723f110755c8b9474308631eceb114c951226408a9889d48996a896a93b23c89a065f5bcc44ac0ea4c9c51f478191d4d627152c65256e16a5c97b3f2f83da86993f85ca93635bd4747847573631aa4c97a234994896d3a9c45ea757f23)
(k 7 10 0x23c1131564ad464abc4757e4651d5e92205ecd6268906117d7f2313548d7f1564a848e93f88895918991fc4ee9eb789ab44d511276d51198aa65520f68f5689dc555e11a1fc896a8893aaa43248fb5676454c9475113aab44c4be4ee2a44a656e83))
(br 95
(k 7 10 0x9112560a2a930c94787eb248aa4c64c8e3613564c8daa8b13295a3a4daa4354264a592d046a94b359595a46449cd49a853cc53545c55930309fc965628b238e91927f2514914f45276471d23a23c9d8cb2516bd)
(k 7 10 0x23c8d10656a04a504ac654a608c920c9a932938acac1fac944d1618288ab4c949c5c8a852c455a26b1564c0c12c81294c18e992bd1aa5c88ca2ac91265cc74d54a891cac64847c8e3a8b5e856c2447c649283aa3e6226e47110c911ed59dc5606b7)))
(br 77
(br 129
(br 91
(k 6 9 0x4c875969454b63209585ad65242e4b432969da8f1323204aa64c31909952c368215a98c556a48c892955d0beb893fa0a064b2b)
(k 7 12 0x1aaad0b56a95142d332b056cd626504b595be4264fe4f89aa228ca2e9f7c83e5155a972912b69e4c5352b43e66a2d663478984cc652301c6a2af4c96b1595b1c8d91a435154c8b94088aa173127f252328da5a5c45cc5e624c4a52264b434f88a9c4831f286ae41593690329469291033b6a91548d3248d7a52c9656bf))
(br 137
(br 99
(k 7 12 0x27696a72d50b54c8929857a4090d4b5255bd042756f1d0b5468144c6468c29f5ecd4a58812644f932b52e4b62a488932b52dce33104cab4b52125aa4ab92d85ec7c5ec3ce217d3b2311a8e9710915b8af46cedaa11aaf29eb711ab5949470615796f29475331527224cb794a3a2e4b70ca28af68a2662a9a89aa8b4728298c3d6af9)
(k 7 11 0x11722e2057a26a8d23a9921e4faf5135b046ca4d5958819ac544456a8e8818a8834ac5c9029fa2840a7e6af9129879155788f2e4d54f887c8ca296a878c32b5e87110f4b52ba08752663b692e494c461a2530d09d94c54bd93e26430ad65645d15f2b7))
(k 6 10 0x45c126992f4f72b23a919438682f4e617a739fa6416d025cc3c5eabc4c90224a738684949fd053139a65729f95adc173314f9354ac95af6461728ba7d2613fa1c34929161168127ca94ccad06bf)))
(br 129
(br 69
(k 7 12 0x119107153e66e22a7ccde26ad2262251953b24358f916a3f952a5478a541cac5699225259296294f92ca3e56b710b92a6222aa926a8a93b92a366e0b5455322d5155bca4409459193753e2b11119a788aa666ef9115a49064566ed55688892915a759889d8cd148c8af29ca12b66f3516f0d22ea7c55924648ca1b0b0a12764b232333126a8cbe411b35a7c5656bf)
(k 7 10 0x15235ab48f0465f28aca65683094ab6260af948ff4ca0c2d6524ca3e56b7047c6e260b52651f1595b1c4f94b46c4452957c2d5a0516871b36abd92a71922b48ba2ac93588b929495820ca6d15a8198d0e1613164a644f9175691764925609357cd0e360f95a9d43e5153e82dd0315928f95aca43e50d24b19a08f92a28cc56524c51585a6656bf))
(k 6 9 0x2b5330d45c8b97c25652832521313052b290be419724c52a9995adc4561a1e2ad3262ea726a24b4346c9f0d52053294c561a30515092b050343049502c1a1c6e2ebf)))))))))
(br 133
(br 94
(br 83
(br 81
(br 100
(k 5 7 0x86a5481a7e2355f4311b1707f4c8ea27e831fe0e0ae8d3685c8992528d2bcfcf6bf)
(k 7 12 0x144713c4c11e23686b1fe0e0575fcfcf64b983471235f95e40dfe1f7219f8af11948e133f9c8b2c8455642fd2470d0c13ad1460c945fcd4909e2d5a3a0c788ea17f3f3bc961836317e7b2342e57e759a899a369fafe462fcef0715f91b3f3056e22c90a370725cc11833f7fc742596e2dcf64b82e4d59f8b935612b7988871ec90cf4f526e461e33d28a92c648bbd5830f))
(br 129
(k 7 9 0x2e9353d96f3114387921464bf41a94879252153ec11125f878907370f74f4f91953c4eafd923fd4f14a55e6b19225ae8b0f18ca524652517e87c854a3bd0f22c7f0513d96e739194f51c45cfc154e70f1093d9fe629b)
(br 65
(k 6 8 0x51e0f2120f5711d4a4555f7215787dc845fbf48ec25173f1fe41cfe3fcef13fa1a0eaf7dccc13d27d0d4a48c4fd6e50d4a919cc90a5248ca578d8d370f)
(k 7 12 0x87a6c8b24222d5e0feab1fe8b99c4c558cb3f8ef21ecb10a608d243cf2ab4b93f1fe6b93eab4594c2bc1ed925bcfc4c53f1b27e3be469092946e6278c3d363fd3313e7fc6c255e225d1750cb91358b8faa1b04ea46d434fcfc4b878d0d4a2dc595e34398c3d5635d1b24298c3d9673))))
(br 68
(br 101
(k 6 8 0x1de970ff4f92927479b552f270ef4d85a9ae8ebbd2e2ae534fc6c778fe13139cac6a8e6ef5b877c6d29142424b598b552e182a0c951b3fd3f0f)
(br 77
(k 7 9 0x23e7785f3be7e9706d2d5df0321219e524ec3c27ef38d86721a5a9fb3f81afc2544c56aef8d87f2128313e9516a84bbe0645c4ec0c8ebbe1ed711b21e4752b9fd04c2434a0c6ce2282fd494879fa84a547e92587bd502254389093ed064acfc436c64193589c1e42af)
(k 6 8 0xa516a84a4246d7eaf057cccc22dd322dc81afe122667ea42af7da0c40d214e8ff24286a06d75b883236f30a5408954de362430d79b5d5e49d3f1210cafd3387ecde36205315bc0d7e8b)))
(br 78
(k 7 12 0x3ec810fb41936af136b70779169526d6e13620d3f0f1ea849fca3659035fc8c32e7a11d99c2432d0679c85f621e3ba423d4d578b2d321fed745a5c51899ca5e222e99ca445a2e7dc74999f7650839eb554590c1c45878a82811c536475095047110238a472165879a06ab26c8313238892c848ebc441d0502a35fa941ec849ad46458ff5588b6b841a7c1df337da5c4f884cf441c95de8ba8d96c1)
(br 58
(br 101
(k 7 11 0x8da6c84a7ca98f1779094fa8c5b90f559091df632a62d5de8bc6d361730f2471b4f884a7c3c572409b5473104fc24b58d884d061e15146cee439c47d8879de128151a948d909212d546c9e9f679989e22364f535849f5029707d4b89a92741c253e27c20d3f531099e9099abbc9ac5d46c1)
(br 95
(k 7 10 0xa581aac45cb581a6c41ce24f9564cc832670754a2c81a4e3c441973212b727b18999f7230f13897331a89332b7170e2b58d86494a40c5c485e6a3ac67d0e2b5242fb9f898994c91567123a36a0516a3)
(k 7 12 0xa307f0ff7da5d063fd161193d5827d22cfb1417aa3b0951a5477946424b51dea322e7e212ef818972d4a99de5cc261e9b16e98851c24fb22d4a13ea322e0e2052e3ec849f640cbf3111b51c1d7246c3fc0c5b9024254b0f4daac434ff4585ca1b0346c49d068b4f825dff331337f93141d3f1b12f0f558ef1df1b10977c0c948ce54d173be362628184c3d36d7)))
(br 101
(k 7 11 0x48d32264b54b87aa4a790f54c90d3e1dc9f51c9c2d6629492550440cc4ce4943d4b595cc4f30f06acc52925691d44aa4acef3cccc77a6a4754111f77cf493cd52e4c5432a24fcd647090fa54933559094f93d3d546c1)
(br 85
(k 6 9 0x2267784a5d0707acd4ff60889a2d4a4ce0ea10c2389421e238a147d9a90940838ad440c254a9b1e6176624ce0e4254abf)
(k 7 10 0xca98b5c508a95bafc41881c348b5b84a883c861aaf27dae1ed7ef31067984367ef38190f1254264652c0dae3bc90a53430b53dcac45c89ad642227214a5e30757a6c4191f298837a8ee4ce0e4fc28c25723d49ba0cef24294973071de1031783a6d5e132a524a84c8c295e23c61a426471d0d590937849e24fe1af324e788fd40d3349646264a586b257ea3)))))))
(br 85
(br 129
(br 95
(k 7 9 0x5144f9032507f4087f19d1b3509f2a6828b8f319e9e75106958a7c453e4455249453e23371359ba9e5f40c5422a92a065213753de656a0499a2ea79d66ac1092d65e6494ad20e122573d12b9fa0c8690d455022627f20d5337103254c94ea5)
(k 7 11 0xb507b5ccc45aa941fc9f9894a495822bc9f2b62a07f0ff415ccc457a4b15116a5102204c245b0656832522d65627c53cc229e754c97c495093d96a7f98857d3e2a1fd4a9b2868ca5227cb70fe4453e879ee6227d4f8a883244ad2424ac3d4a29582a7))
(br 84
(br 58
(k 7 11 0x41d4112f3520c699315061e41e4217e7e86a5487a269b266698ff8d9412828ec5e1ecb2367d89fc251b43e621eb3527b1d60821982a334c8ec6e0eb91211f63ee2a7ecfd4645d3f1119ba2c659fe661e7414ce36bf)
(br 78
(k 6 9 0x117197332228ec3c4767f090a16a8999f72b183178e88326cbf1f72b88c5420e7dc54958e84fdf71588857a0c7d932cb528a7c1dab21)
(k 7 13 0x13f41cc11074fe3a8899465ad4a51964ce0ed514a2fccb0c28320441a966a194a58ebf45289b1dcbf9a89b1e6bf8b87726cbf9fc245c9063cca54d860cad970f111419134d90f658f3197335fc5421e7123e3b86514c5f489aeb94b89b1216b906af528cb21e836087f2570f10645c45eaf2b4dabe2a93)))
(br 79
(k 7 11 0x810eaff07540cc43c61a2e642971a68690929e4222b2b436b2196854951524a8a92a9d24225cc18b9fa754090d27e83983217fc74568b932d1a1828ac5c8b19709408d31a68d538b50a35fa444c5078dae45ca045c88345d09568d353b04eb350bf53cb5424ea538b543c3ac266216a952e4cb4b92b16b3515e538a75ac860e2d429e0f2116a53cd62b11)
(br 74
(k 7 11 0x8383ac76422dde2d3077959f61a6b753829da6b72fcfc518a511729cbf0769890a745b9d52f1f1215292b14622e672183841a2c731228e8e69728e7eff23ea18a72fe92a8677a78a1bcd365063222a932962e28b150ce515413c9a675276570f2428c8673ce561f7211af1707da056e102a3ccc40a4288d5de72b8a83ed174ce0e444fb4ba0483b553aaf)
(br 69
(k 7 10 0x7f099c1d0d41abc434fe7fab47f95ed724226669c74a7a3234e0e9120c86ab67e1f73f304a7a9707435fea720e498ad29f1d0eb3511d60a054624c3a9267120ca714623afb4ad079991c29d2599d3e424fe1abf)
(k 7 12 0xff0705ac1e3e7fa5c5a88b96a4cc1ca55189d6982b54eb94bcfc78897a085ca5c45656af1e2a78f31d6833f27ea0c6d322be4a25c7a87aae52e236f517f558398217cad35c4ca6c1ad46bf8aca46090707f5ca5eaa17ec19284dabc51afe2b1d0c18f97e17ec15782e5224b97cbf3a883ae420f3379946bf304ff351e64d95a5f8bf0a35fddc78d65414e85fddc24278a8d7f3517f413aa962e81))))))
(br 87
(br 121
(br 68
(br 134
(k 6 9 0x1213c48a9e24d49abc62e9293fa0a041862a5064278a644193f53c4d947174950224b2177877cfc8ad3d16c908b5093578a42a5)
(k 7 11 0x819df2513395a2e4e499d85df1d04f92b5512a77d863a3bd932124a22f5b6b9151269a94a40c2521495df1b24a4552517e8993717408649028344d1622e81304b088d60c5489a0f214a84852b1d4d52511a9fa9617d40a8c60a369f1577ca42d6422569f2268b256958e895a9e9b2fc8bc1e6af1))
(br 78
(k 7 12 0x505250936b97e0bb1525d371714a266d74ad4f8ac0c2f897409076aa544b91d3560e4aca7a5711106d58a94aa90f683892cad074191d505216ba7c136970f22fca3a6d1b152123ec28c7b1748d41cce2b614092922a92b54c95089314281234994a41ed4246b54a50974d8fb3db2642ef)
(br 73
(k 7 11 0x5697c56bbc2e642d7051e4278cad2a5697ea522e909f6475214a5ae53d035f9212e5293c656c12663e90d2a4ef2263ed0614f99a535577a055a4841df33a7899bbe8e815f89927ca7a7235656a9117ab95743d4540e9e4ae8e814d85869f3514f959f6898999f68177d1488879234b59ad1d2b15)
(k 7 12 0x234a508b2fc4cfb2527d886a5278a648195894a64c925689a04d58aa6c90921869824ad1719245d4b0d1134f516d58ab5c419521365d11592c3502bf27e26681958953562e26b178692926b1778889a84bf13e4c84cd5d6340a6c8326a948fba2a5643071924854a132649654f54b214561a494b09354e543152869e8bf4f54a1333d8a9454f60f216a8a112a20e8b1168150a341ed42c913f8aa6652ef))))
(br 76
(br 73
(k 6 8 0x3f4f11e240c5c46c4abc63aef1fa78c347d94e6b94316b411ae5a9ab3d77a5c27ad753912568d722278ab43fd0d3c682894aa94549370e640cad2a2055a0d55fa2c4da059315)
(br 105
(k 5 8 0x40c2de569520e40cf62550335b5c3588a912839bc39a952a1cd52a7)
(k 7 13 0x3fc569ae5fc0c398ad24ac922a9ebbcd781a24959214a686474c95392b448fd23a444c90efb1ad43fb567aa2c860e45c53c84ef1df2b19253d4e2a3c507456262242de5729125a79de2de571581a6c839163c61a1368397e812962e2128926c44a54103152d965de2548b91581a6c45536ef8789b27ebf45c7d8894d8895fa2c13735c557e4dc0d924550722a44bbd3ea3)))
(br 139
(br 73
(k 7 10 0x2528d25286a36c92123f47ac268281252286a0a563a3266af10ad7791d2b42373545b254e97094c851a236714859240c546b9920a944c6c5488da252a71a0a4213544a55e2a51f614aad08d9e33545b254e1524a889254f540973436b8a79122ea057ec1)
(k 7 11 0x14e1fb376bc0c20e44a7d9222a2e60ec9354a1c0c83c4d021af1541c892870320f1346a6c2049f234a56b88d0ad4aa954e1354694a951ae81044a949ea8494a6a95409ae0ed304acd5022fca746813656bbd03156a828503072240ff0740a6c4688940afca76491325440afd4aa3))
(br 67
(k 7 10 0x4550722430515568894550693157958c1a197e15b1577ca4819de4ac9f1de3fcf144a0e6a8d1038788aa4e564fc447d849ab5de41c9aa0677c241129595915485defb4197e3bc81ab50f53a9486a7e8186195a0e09356a2d7e2a54e1062055aa30ad8aa4dded5)
(br 148
(k 7 10 0x8326ca71125092529d1b15126c107acfe8292817f2549b049ba4b1581a0420441a8c4ad0340a6d6e16e8929c53a8c9b4685acac81c5435e061f4a7a3656c149a544696e1030720f130818ac3546485263252b1555466f151926ba56c181a2c5096e1167b64892913a79f43ea8c5b9468b40925106a721e8e90f3e87b53a8c5183d8daa13254e8b46843d4ef1056ccd4f40c5526ef)
(br 40
(k 6 10 0x12b08d27d0651b0422d424ad2a5fa95070bf26d0240e6e6ac542068b649154688b52a9c12b3540820d5228c7da0d2a28d3f35468909e28b1e29f1034862a81648ef10653b4c4fa06a316e51a2d4a89)
(k 7 11 0x44a5445a7c84916146895b90922c4aa266a81039bee567790722aa727e3c4814d89f51a266a8d1362329b779f61f68334e561425f94e8b206a360877a1a9b8388b27c5f9254d94f038ab2477a5683841937038ab5426a8d295524fdde20ea9a7e950c95f88acdd070311d485252870941a7d46454a52749ba248a9032d54ad729da6494fb13e778b529e6a8d3548387da4a8124a9f44b25362d)))))))
(br 95
(br 129
(br 81
(br 121
(k 5 7 0x4cd0620e533f27eef094b05319dcdc9a8813be2a1aa892764b4f)
(br 100
(k 6 10 0x4d8d699116750d54593753d031526ea790d46486ca67e4a4754d6624dc45d3e2a6d21a9a93192820c6b9bcec9b53e2a890ea4dd258b8389b532a5041cdc9b9034f8a8819a832a2c41a064ac1)
(k 7 12 0x1022e4eb3544444a64182933a83691260cd515408816a94aad22a5b9171d48aca50222e81036c9646266838aca51a1293a9b489455324251913253ceb236a892898a2b37494bdace838496b3b09f4566e92c5c247413551541a654b55)))
(br 69
(k 7 12 0x44a0464b04649aa2b6522750e3a84552544a0444a744495ad54c99c1d49998927b98489933f77931304468a7649aa6d11291a628aa666f1b12526f156482062a896a8650ca4e8ba4689b40c54b51369fa2ad5948d522b1116a99ca4368fd44983413a8498ea6d2424861a7e96a92a249d8814dc5532b7)
(k 7 12 0x2249da669d1779297784982496633721a266528acfc7890254d6753ca79136f9891753e2a2949590977cfcfe23295d0477c246a93b4f33a6c4c8f18ba362570d06a9b6a32544521798750f14c9922b4b5949b456a04296364a56e20c8da44c94c8991e2a57993c568f15296a7f98827cdc2666eb715599a9613e9ef38a8f345c2967a3fc9bc6c78bce6a929b42b66a928793262a27a058293)))
(br 81
(br 119
(k 7 13 0x4ea6494bfc9a898a65aa1b49994c550924294bc40c1908d509d1949e1bd862a7501ad029d3062af3a783ac8525475297fccc5063a2d5aa1554ec74b1b55329489b7984dde71d848d5135408fb6abcc1d4812369f290ea5093a29e6f1edaa998acfc41d6f19c2663a1bde73f4d92541dff1b)
(br 139
(k 7 10 0x10724284a9440c54354c945952409fc9dccc8393620f3b27c6c274d52a51a26e4e9aa8b6483faa54a14a9d02bc569e869d438a25021fa8acdc7aa3a3aae53f3f24a5c89f659f63545caa44a4c17a9e28127eb727)
(br 134
(k 6 9 0x41c5053294bf483bc422d4e92c544de2a83c6c275325444fae64653d258ac9ca08a22d54f504ea14e45b265224e90b251d1417ea43634553228321455e73f)
(k 7 10 0x112f10759d90946de68111b3c4eab914a8e9e64c8fd14f8ac44a7932a0c74ea11b2b88940a342d512a511b2b91b4550246d727509b22636f39aaa46aa3a29c7fc959220d07948a7c744ea9c833a92520e44a74d54c88d2943fd063fd4e5c9d47f902993cd5216ab918278cec46d724553a991259dbcd3f21))))
(k 7 10 0x9f27eef32c798a5265523cdde9b0a96592630426a8d13a9965aa4529061e715498a922a9d65bbe667f192438ef46c93becea1123aa0490b549d4c88d2dca09d410cea44a65063050715a5095281274d5998c10ea4c9ec86a524cadc608753bcf6264ef5bccc8b9de26f173be2a26f1760917adc6d268b)))
(br 91
(br 121
(br 119
(k 7 9 0x22a92a7486d041459fa6c225164da7642c91459090f9284092b3308d45860a55474f8aca48a8812754a485411369d0caa0a267e454a18819ea63671164ca8284cfd2e27f1526f09518751324987944ca4b909b4494390a761f1d)
(k 7 12 0x145888898ea2a8324a888585024ea953f08b4ab063a12b3f23a4ea7e2b2b24a9f8cb0ea5068ab9548d741c515a71f0ef0f03fa0c8b95a0e23ea322d373f4a93f27e60d046592a2129522acb4e9e218341425731d4fc848a83ba8c8ba589b1368aa8c83890a56561c4954da2e7e16b3f0958f90745bc494c55a70d27e4fc86a4b3741929494504b59fcad36454939259ba7daf03))
(br 76
(br 129
(k 6 10 0x22c52a2a295155688b4493f3fe568304262a739f9fe28e86a7262419261fea545b5c92a2a51852a2aad2c20dd061da2516ef0b998a2a4a43acae7e485254ac39b5e1e3c52943444c9494c55de9b)
(br 119
(k 6 10 0x8688ea467578cfc84a428aa5c224e61e26722a3a912734d894cc497455270f10943525a09151370f9484bd54a50ff9fa550f4244093b1512e4a89b52bc63aa3)
(k 7 11 0x1cda6a727e7e829b2c7fa0c7fa4e4e1727fa54445fecb26e1e2228a9452e61ef53f5a72b0ff538ff6584987fc25967f1f6839093b8812e4ff9fa8c839073f9721fde2d34a85ca8c255e2d34f841cf19fa6c41de21f7234fc8ea8b077fa551721027e468ed2c92a52fd24683c844593f155189712e9322ca3938752428aa8e7f0d)))
(br 148
(br 119
(k 7 11 0x4cc91892c8cce0da754951539a6c22aa73c93a93049c3d153ea5c538a2a2a7922a9d4fd37030a71d44ac567e22507103154e89560a8c28cea6a9264fde24fc21ccc4fd36a38a88aab492a8ac92344fd153c512d5161a58c1ab915aa9d6068b)
(k 7 10 0x4cc9f9fad3126699370f083cfcff5393f3fcfd14569c1d2b2107d2d52e24e8aa741d4fa5396b3f5183f9ff4b1af2711d14ec951cfd164547ea0f4f24293c7c5a848b554f3f69c349f83fd2b45ab50624c8b12645a75ae4943c93b2b4fd363043c9a66092b0f4fd4f03))
(br 157
(br 106
(k 5 10 0x8ca3a8a9a6a721f2b27e29d4a8ac84519a70d1066b9370320640d16ef)
(br 100
(k 6 11 0x1de35ca724aef81a2c448fe20cd710248491869e2894f8d74e90322b0d53b4c24aff1fefb4a883a5490a2a8922a9fa9e1a286a781a8c4188aa433f518ef8790d4c492c56069b)
(k 7 10 0x959de26c8ca9e0616aa340cd38690d788fd40c779cc84a4a8aa04f1116699e30d288831fe8b14e4a9fc54a424adfa4ae4a86a248489b4f6424adfa34c95cfe1a75a0a944f93f549de1a69f14695348a31469520e60a744d90d51a250222a911468914645a749fa0e9513f549de8d1965192a3053a32c9b22c86a8d12811f9071a72b1e3211e30d26687bbceb1d)))
(br 184
(br 142
(k 7 12 0x41c7f9a6a713a4d8fb2129f5c8519a6a90f13567e7fa2d4e29e89d05334c53f21e51a7f434ac841649b45cac69883b4d4e3c52745c34245164246f0ff549aa0ca46c55268b998930e69b8793f12b1543cf11559fc2546ef)
(k 7 11 0x20e454d35383eec24dc565620e7dd141fea953869c1ca75ccf64229c4dad5451ae4dc560624f4f24293ad61b1122a27e7fa9c7d8a7bee2a959087fa2c29c6fa7b4e1a35c5aa6ca1a62a78184e92e4cd3f45a8b21435dec92328aa124449fc550f9593d454255a7079092149e1a1af158184cde3190a39f8b1a2e0f2107149946418a33ed024c47d91b3345c55ded5))
(k 7 12 0x77a1a1dcef1f699a54a7a7e25489304977f93f4cdde8b90d9486a7e819614c5217787fa2d0324298bbc7da1281be9090ef4fe6240c98bbd03154344a8a73bd4628d034d8ff27e99bbd1721b2b544f6429594f8689b818a720c1ae8b9ec8445a430d09522e6687cac4f5ae95c0ecb1109b958d726e06425de27af109f9bd2a3bc77cfd37459092324695c0c27cd791b4c47da653d4644495c0ca34dcfe1b41))))))
(br 101
(br 96
(k 7 11 0x29c8ba8c51a048b88f8fe379ff353aaa412b1712a1d66aef5192b12b170ea7f9e60de938bcd5528d2561e69724d522549d11d4a93aa311b4aa4ca78b89d0eaa377a9414e4ec5c9590977a2f41528f324e69a372506f3c5125289ec9ca32e4eb09051a26365cc5ca79a8893c44653d8494e959d44f52184bcc8dc5e3a9f)
(br 90
(k 7 10 0x21f1712f2b468a31a6934ca5425de62e51b3fc79c451a25c46cd353a3425715485e6936a89b21e43d468924d4a26c3ba4c959fd32a904499ca325e362368948c974c85161e9321a282758da5c125a0a431b87a8d4a12f331463cd270f0ea518754b89949c6daaef)
(k 6 10 0x1fcd31de2646f24c7f87a6c3aa8c1d61e1d5469f0fe13243bbd461d4849fc23741424ea4ca8d3f232667da12948ef4c843e2e43d1b425de811de3d62ea922e9f4988d1de4fa653a97)))
(br 105
(br 83
(k 7 13 0x3ab24b51079fa2c789079f8f109a9d48ebc59246c8ebc54ac12d52b171072d5aa5287524245de26f2964ac7c5192a528a32548b3acfd930d06b20c8d9cd9287835916c907322c86a4292a326b64d5e9f030b94688d2d5aa4caa48d93a45de214d0d0a539c6d6a14c9d0da64a3b1b26a0a54292a3ac74308ea44a33358bbc5829f)
(br 79
(k 6 12 0x53d411e24ea643f5ae89c5c3cc798df4113b2523e08144856d5ceb359bc25061e60ad40c266a24a6d20e06424fd4562f3712a44c6c8aa4a8ea75aec12624546514b0d1d5aeb5)
(k 7 12 0x22e41d2b45cea9510647daea92268695245c608a0c35e2c94aab449841ca66b9fd0220f1712137a752a54ae4438fe434a092e44aa48b91d3cc7996a4ccfd174a9ac8b8c95a8994c572778f81bd930d45e2615a5cd3c3261ab50952e4de12a5c94c6b3fc5e0ea3)))
(k 7 13 0x22aad106c108ea764e20c651cc9d4360626e8b8d90d22b1b5a84c9064d5830325d72f312149d0360a2e49c86c0c306064bae5e6930f63255a1fea513e779fec960877a2c4bae42a52e45e1e4a606c149a9c3be36818953be1e4a43b93e32475264a0a7af348ddf1b0e65492577c3c1ee1e3be3632477a6488a961a1fcef6ac0d6a9b))))))))
(br 138
(br 83
(br 129
(br 100
(br 78
(k 5 8 0x11651afc5f9fc22d7f1914b45adc8d916d32ae518bf45e42496222dd229b)
(k 7 11 0x98a264d97f4b0d723244b0c9b9f89bc6436a255e28d7e11a499b497a549f2fc931b0fd26d198d9162fcc35092909b2fc773b90c346991b121a7c342dd17374488b46c8da766118257a8e321867b18669c6e0e4ec28e3224ca37ec6c97a365ba2d7e1fa44a333f1374ed3583a32af1358dafdf646c5ba2c41d224ca7c38a553673))
(br 136
(k 6 12 0x46d3cad41c4f90fa78b78397e2d49d56d2c4c8d752e522353a9b08f2fd2256bec5f95a34caf6bc6c9fa8e09116f339f8ba5fa9e7908b9a9a6b556a1e0ff072fd3eab)
(br 124
(k 6 9 0x20c5fa7c5bb5c419ae7113d4dcfb398bf2dd3a2dd57211164d88f7d88f2dd5630c4d5f61c4a92366ebf8da442fcad44cfb11e55cf4f21225d294549a675aa9290d352cec4d4ea52aae32c1)
(br 148
(k 7 10 0x12a610b74596a116b751a245f95661836a6c4da2d6e910b74d51624c8cadd2ac109b5b9a60f29b77890a6c2b586699552b5366d1268795a95308bf2bd46991865a8a14187b2ac90a6e1e12a89285ae2751b2ac2ad7e5ba2d228d)
(k 6 11 0x6d419ae711ae4f956a113e4592ac10ab468c146c8b7da449d956186609d4ad11b50982d711e34d829f2ae7a51c48ab5f627c4f662b087b1c55ed71ae6195e8f0bf4faad1b35)))))
(br 125
(br 119
(k 5 6 0x11d28c57a3c99a3a9d0917ca3b1b091518a4a463622d6ed5)
(k 7 11 0xeb1d3257e9d27eab0d5294c92c89d3553615f1b354ab9ac5c4fe222be3a64861a949aab48dc748db262e9508d0af2dc4b95e994ec844ea37178e89911a8ba3c9fa669d23a4895b1b889aaa926e1fc9d0c6c10adafa2caf998ab05fb253aa39f81468d1c5935123a5693564c4449a32c1186558a9236a62731f31a2e2fd1628c4d8e6ab0c6c39fa4636f9))
(br 124
(br 141
(k 7 10 0x16a9f11a26ed35ab2445cbf649c44c9264ed378b91f23c24ce6bf6584fa7e25e3eb52fd562a49fa6c44d1f2791f319379fc658691266186a90af2fd468d1ead39b89b5444fcd63f110ab184f2244ad254a5051cdcde75aa8d36487d1d4914cc4f9842ad5a648cb48d4c2289d2559247d3f24cc93aa8e32c1)
(k 7 11 0x11723eab10f22c1d5528cb0666cb04793ac19d8578df3b8bb4c5193653c53eb613ec177a2d3b14661a6da608b3051f331830f0992d4c147b4d9723196698d311a2bcfa15f5b22ccb49ca4ae2bcd31c49107d318eac14785ba8c5b982d34e87f22d0f0c19ab4d5713))
(br 119
(k 6 10 0x6ba3a8d23a993542655e23d1d4a49ab554713060ca54644d5ec3296286360718691e2843cb5e36a51421d60ed55a90d2964dca5861168da9582d3)
(br 131
(k 6 9 0x4797e8b27c9aa2e4c992a3057a6c45aae43130a9998c914a64c5c45e3aa98db0c8e9924d91d55a1a2948dc744e8e64d9594c636c98b91d1aa4ca6d520c19aa533913a5296f1d111559aa52ab516d3)
(k 7 11 0x23446a2d1724622cd389c3444cc334e1ac92360eb1b6990f09f69c8e4232c9b8c94a93e2549f4d89f35d531b8bc4455a2e4750f12999c5d960ab436769f43c64a52192a1868cb55c5da613f3508b94c842348b94c5c488d35293264c36460bf32cc34685087960b4d3f350a1528a164c349e8569a66e58e922948daca528e8af26e9f64c5e36fd))))))
(br 73
(br 125
(br 129
(k 6 9 0x11e5bcdc5bd1c23d865b94f1075f324ad5792b5fc444790e28c13e375f5f864a0464a1d5e2375f53cad51d573517e4d55a4dd9317)
(br 141
(k 7 10 0xab23a88abc57855c7c8f0ad28abe6aa9055bf433ad493a8d1e204a92555e52d351369394b56e6a815fc5c6595632c5aaac319278ba8d1e4d44d65656cdca4a729bc5d5e4ad3528f275fbe44882563a798651455a815795f54d7eef)
(br 147
(k 6 10 0x4788f5b88f28d7ef915e2bd2a17e57a046597e9d908bf18c9929e57bcdf208f51b0c6a93abf1e6af77c74568a35f8873cd5e15277a8c6496179abd1e2fdab3519717)
(k 7 10 0x11d4d48fbe430d1e5fc5ca78cb8fa5c3ce6a4766e11dafa64f39588f22c9511ea9139afa6a818babc6591d5f8b715a79a3a9aabd2a23a23e22b726acb1e64863a256833ccad88abd520fe3cd1960b2c1fe3eb715a2ae3a8ca6aaf7c86abcc5191d4badc514a31fc738e84e9fde6bf0812663a514b08a7a068b1d79abddf33))))
(br 129
(br 77
(k 7 11 0x1032f35c4d63616b3524292b552997bbc30cb5948c351e6a2d4b730caf97c4cac8ab2bcb79486b206224a42375fa4c4488c9489a638715eb75a94713294cbc9a8b52b4b794d7d872b13589835cad43e233d4d5318b8af15ef915e61cd46a87b6393b119585f2b4c31027792264afc2fd2264b1c56abe5f4f)
(br 149
(br 136
(k 6 9 0x2dc92abc578b792869abcfa4c8af2dcacb4d6a2b5868f0514a4a7bcd5e5bb5c544a485f40d7eb20d61e65f40d7c2d4c61f48b38cd69ebf)
(br 154
(k 6 8 0x3055abf2c2af29e2fd5a29ebf55899b055e7d156182950a2ad5792f4cd7e8b08f2fca9192ad3a8a92b4a143b0c2b57e3cc639a6d5508bf23e62b5)
(k 7 12 0x31daa8f0836aab2af090abdaaef17e18631ecaacafd92077d157f211065fd45ab2f16a30cea2bd327982d51e41abcbf97be45b97e15e2fd432505fb255ac31637e9a6b5258ab2dcaf0ef5f860a3cbf3bd6e464afbbd5f3315e509633255ac31a67ead4c22ac4eadc2556e3d91eaf16e5594b57c94c308f4aad51b29)))
(k 7 12 0x619ac9f236558fd34cd6ad23256a0c08179ccc5693579d3c4888156cdd562049ba9ec9135a78b79bab44962e9a9353f66e6ba584266a6b8dafc17f353cd2915b1713745d7e34d5e6ba5b5c4585f9ae36ef1924cd2f7c8d718253d5e5a95a6318e6b95a752ae6a30cb516e8916ed715e55c6455916325865aab65313)))
(br 121
(br 119
(k 6 10 0x4a51f18f2f15f171aa2d66b1b14215a812866a46e3b091294d894adc485aab565c3c2b4a3a64132955786b22d6e116af56ccd022d44a666b731cbf4893d51547267552d642f9)
(br 99
(k 7 11 0x1fc9f2bc94a3a9a943130af2d6962d636545111924e93288adc4462e4caa45088dd249588ad6568f046cd484c9d6a28f1314f88c9ca7c3d6e1117accc97cac4d56a84c4c8ba6652613270aa1f288a3c6fa3851236634f54b2c958ab32d1b2a32b4bd1a28ca7a128d23684a8450ad66abf)
(br 124
(br 139
(k 6 10 0x46cc2b5a8838d45568f15e53da69b13d4a44a95240aaca8c355ed7018e97515785b51b498dafc549a6cb)
(k 7 13 0x47c5b92757cac26cab32e1e1294d6971343d2704095a7dab94593cad5e0da578fb2b305a612b2f49c2b55f1332d174f1a610288a3d5e8f81fd6e0c2950c246ca55f2b29e8b2adae2a445add97330ab8992b15f131568d8af34e57114790f256af14753e56d34d8af46d7e2230f28e9794795b4d96b5))
(br 134
(k 6 8 0x11f15e69cac69cbc579214ad6e45da6c912b548a929ed397b544d91343d6e1971753da72915a28d7e22684a2e815789119669a856b35)
(k 7 11 0x5ac7c8dc4c8fa262fe369f0ab2dc9996a4a51b28abc11e41ccd5e23d6aa916a5249511f273d6369f88cac0d75797f2b0b569c7e2244c9b16acb87c844d99615269c75350bf408cb5492b11558af017e228d27a306933540afe361366b94f4d57e810af4d9ae65a565317)))))
(br 124
(br 137
(k 7 10 0xc732ca3ccc6598e5a91f1fcef23cc7619d4578ad13ab705156abe662bcad619212456b2907f23d861969722ca31370f5b89b2b55e32c5465e9b63a642be6e9c88cccc4ce3246d3e528e8b518e3392256d3e6aab)
(br 141
(k 7 12 0x56aac5aa2e61852b0c88ad5a630c61a1c992acaaaa3179b8c32ae3e8f0c34793e25eb545d5e30cc78fa6c45cb569bbc26d5222c7ac5d82294a96181d63e47c4431e3e77a456acb1221228b205862a32b0e2489827787ea4f4b26e574908da8cde2ebf)
(k 7 10 0x638c147c7c2055aef11e4d8978f8479fc5495a5a91727028d8502af77cac2a63e4f877ad61e2dcb51328b956a909177a2c88916c710f5195611f1754b0666cb0c328ea2ad6561deb50ab6b9de658df3387895851abcc1a5b5c9b12b60b2e2ed3)))
(br 119
(k 7 10 0x475290a18ec245796a5685795a8123e12d31178ea5247612cb16a18e8b45e3a94863c744598e57ca58611eaf10294ab4b569cac9a845adc5693690abe5231e13130919a9358b82457e5696b354a428d7e57848943498b9331d7e82d53e56cd4136af2fd0250c76131b)
(br 126
(k 7 11 0x11f1524a98e4345f95f29142c78bcac4ce3a9492918f1d08b60cce2ecb09a9618ea549f8f856956d726ccb8bb4c63a2e34c4ab0e5618e8f27c40abd360ab5a95f61cd63e5251d32455cd4285930d22e9f31d7e054b04b53a9224fcd52905fd25378bc75971b)
(k 6 9 0x31d0d45c11657c843f95e93c34479565a8813255ec789ca42a596698286a2c724e878ab2d48baa58ecb152d39584ac7c5fd242049f5f9971712a4795e619a665cae3711)))))))
(br 63
(br 125
(br 99
(br 100
(k 5 7 0x8b4dad44493ab712330e6e4a8459b4f941ab41373b81856a658645d27798f31ec79a0e66af)
(br 136
(k 6 8 0x22d5b3715f95d2495d4457a062b5864ac2b5871779d2c48cc320d5a13255afde73f1565f8ab399034d89b0999bab58747)
(br 106
(k 6 10 0x11265d1d324dad44d8f35faac2a265225964744c4e3474daa4558992ae8e2ae3a2acbf79a844d551309133bd224b46540942ad)
(k 7 10 0x50aacad12a50879abd1215650bcd7e8d06f2dd3227446932af9085ba2c5ba75222a4af15e951569b0ab79afc1de7b968caad408bf15e990699a902ab50c74a38897984eaa44feaa999083cd7e9938879afc9b4087aaa49b2ac55a2c9d488833bd1308322ea337065b0a055af9))))
(br 85
(k 6 9 0x13914679cfc2fe6a8b083958f38b88ea232b20e135475fcd66626c888654453579afe7ea916f15e60d7ccb26aad99840bcc9b26ead9fbe46a8ad2a32b09b54d1e222fcad26df226f2b2b440d1e6b03)
(br 106
(k 5 8 0x1e6ef09d8da8356adc262c92754645899a4ac9818ad0a151a671d1474714799bcddebf)
(br 78
(k 6 10 0xef658f94454632c3e64ea34c8a952851a04479468b64afc0f395a2e811e6ef8e917649173ce22af0c92fccb908f37ca06b7)
(br 155
(k 7 10 0x22245d4aad23a56a8c9d94a83206458a340b242263a20e5610651a65f22768381adc5a8995496ecb08ea25464c8f92655a224a511e9926288ab4da15f1727e81899779358bab502194cb5491716f2b3d47ca3a9aa228bab52ac3)
(k 7 11 0x1e6b7222af4d4afa8e2675f51e23030af8e8af2c6c39a840b0e8eef256818af9984595e813064ef90f9478c3959de30e7e28c47b0cb78189b206b71decb20640b0cf20ad28592bf11eb7458b7256458bf549dea50f35b8bf52be47cb25820f393cad033bc81a569f9de7312b8e84aa1e6a40c9ca8c739d9354ac39cfcef79a055f45))))))
(br 101
(k 7 12 0xab31c4691663ca45496e559871d0995a96e4a98e48d3331d2b88bd4153474ce226a869a4f11958559aaa927e6a264d58684c8a4c9d1184aa44c9aa88ad48ea22b711a44532bf63bcc8e85aa3a266c128652fd4693210f79ad5aaef08fa8ef35b8a908f1ccc74cadcab9984c95130626a31520caa977ccd863cd2b1e6338c74589969c84798ab95c44292f344d8e1e48b99a456af9)
(br 97
(br 119
(k 7 11 0x56d4b14a519948e95b79a8e1462055e52bce9689152528c157cac3055e5a96f264f345d4a8f095be55215e51a05322448152afc4c90e7993716e5229416d378ea526513940e6e79b885b1ec4c94a8b488a54a449e6ef960ab44c94a434c790863be4994884bcf32dab481a8d029b)
(br 95
(k 6 9 0x9bc5c549177c83e5328f20517230ab489326495210626c9caf7ccac0a93e5573f8f9292970d8b841aa420ea240952af95bcc4099222c9faac9a11e56aae6e4dc244afa06b32528aac9365703)
(br 77
(k 6 8 0x45c64a22f527ef9095205a6f313288c0c2ad0d79a2e34e5663c7c7a9f24d52f51e06204993e58f13)
(br 71
(k 7 11 0xf931d170ab488349ad5b0318e2234b8b9173e5571f14b3d61a15b298188b26aab1f5f31329669a22325117a82acaf40983177e8814a42ad02264a548d644dda711818185114cad448a2260a064de4ead22ea509ed7cd340a22ab1324a9028892760abdf32b)
(k 7 10 0x55be4c715a3e50d21b2b31d6e45d4b51a5494848a245296e57cadf24adea434c779840bd494c0c48982f9129818c17c9ea5f56c4c9ba1a6383298f1345956116a92bc8690d79a943e6528695663ab65683)))))
(br 105
(br 90
(k 6 10 0xa12dc8f1aa9b2561572b88936f914225286a8dae4451e324990f383b55368b142868f344d369f13211e617c87164a54508a19a9f22843cce22649f50a6daaef)
(br 96
(k 6 9 0x8b91345df23cc7b295de44c8bc1c52bbd16a312b4a895916d77cadc1f3179b9353e5de41a7c8b94244d1eab)
(k 7 12 0x8388b27dae1025f255371720627c959591341d2b0ab18e263cc319568f95be6662229f14a64a23039289dc3497a6f038489f2042b2569aca4a6d024ac1c2551a5290d4dd3e4ed2b26d02d78b8529332122e4de12254892b46aa529b4ca048491d4a53226a529ab4b8ba85deaf040a660644c997c8a511640a75ae0d536c0d0d10d84a055a107909134adf3332524ad033d593254252ab7)))
(br 121
(br 85
(k 7 9 0xc73d495a6b1347c409530702fa060e2063e4d626ad15f213078192b8b9334ad1345888ccd1f13357cad1354a3c44d2b5493f4ad1740888aa56a9b10392a6621b5f292176b7358b8ada93170819a895abc7388ccd5226a889114ccad8ebf)
(br 95
(k 7 9 0x40cc710331e77091de54ccc778f924b031031711a52932efa58f908135c0e76a31f21c5522b4a9276ada569963826697091aa84ccdde7b22e1119290d84a0484aa67e4fcaf778355326d2a457e4a84a06069b)
(br 99
(k 6 8 0x1524456a7b16e2dd32830d584932264812dc50ad4ad45c4c424f6264a1578995a830a127b22d5aef)
(br 91
(k 6 7 0x86c7d07252868f916b0d35b5c40c64c3676435252533395a0c436be8994b23a94cfc94cce0e2750d16a99ca5ae8b)
(br 87
(br 119
(k 6 8 0x12b266a29076a929958d50a16acd44cca6968b04ca051e3055a267294d4296124a53347509ec355022533f1aa94d1d329b)
(k 7 11 0x2528d2942951649d5f4947cad4a93da3c958812568f3d8a597c8f45c4c81a560b581a3cf620452a3c44d5150b5517070839da5613e81c24b53d864ca452c344965689a04408a12051356b5516d7206648d54f8d52064f9454352995a27512276d4c96d192889ab254249593d27a9dadc5d029b))
(k 5 6 0x8b1174a546c10ef528c986845b249b948a1142a30e277a6daab5))))))
(br 129
(br 85
(k 7 12 0x94a6b1309f9ac1c2d4af32a260af4c8af8496b471134c96b0f838f94444094288abc7ca22b595a3c4250626683959112060e16b3589ab42dab5838f9103294d6269b040ca6aa45d33568b744447cd42065288c9656bf)
(br 77
(k 6 9 0x31c50840c959245d09529254253b4cafc8892545daa27c276969586aa867725648d54cabc31d3244cd73bdaa32448822a1c5150b56dab5)
(k 7 13 0x2b4c9192bf117529094093ed71de42435612b56b9ec1aa52ab626285512de0e112af192ad2d5ae2b4d7324294816b8631bc99649ad7f3b1463546a94a64a22a35a8ad0b6aa2d556c1c56a52ef1aa8322e8687b146c9948ad277076ab5c4ca3d5e0916aab489888ab6128f0c93567652e52d75b83a92c6498c234b74453599cac2b56e7c8b76489d264d5324b284899a0456942d59aced7e8b)))
(k 6 10 0x9a9ea2bc994a5de2bc23451579833315eb57c877b54959f251dde9913e424f94cb1d3609f5aa673518ef52665abe55713)))))))
(br 78
(br 125
(br 99
(k 7 11 0x4845f95aef2a4ab0631edde26c89908ad26d02b703ce9eef9c850996921368126721aaa34388ab2e2b7488ab5089b2dc418f677ab44d946bf40b5428ea35f951568af14679afd1a4e55626c55902ad3cd6ef92a2232a311a439e68326d5e26ca35f8ad1228f0ea9b5bb24578a32ad7e2fc81aad3623c83107330ab41c7d5226c99abc319e68f13651c7d6f11)
(k 7 11 0xab12123ef93bde61e6f92663cdf28f079c7666ef458f9136ef518ef81adc3bde62ace6102c924448aae0624248c8d031218ea2264ccd163253309b49d0317193032461e681a392716140a43338ebbc409274ed473888ecf48ed248ed142664f4777be546bf1067984199279be4959df1d4468a1def3106326066b909031371715695035a063aef5182a4959085296ef377c742556e1e68354c4666af))
(br 121
(br 153
(k 7 9 0x35c63afc1072b57997271164a857982d77cb4c63a4223df241c3e9172b4a996b7063c46560e24aaadae5f91147c8ea232b4192b65aa451996638830834096c3568e35502529ed5e0d6a35f86b9ac35cd68b32d6eef)
(br 139
(k 6 10 0x12d494ef4ac55d6c6097e55b2c63a226b0ab6b8ab5f8bf358bf0a3adabd373f1ae4d9de65ce4568057ada053677a8d7e2b6a30d556d029b5788b1a64da05573d)
(br 132
(k 4 6 0x4bbbd031de5b0bf92a1a2371d77a8c4fe22c7)
(k 7 11 0x2dcc716e699de34e22ad32c608b73bd02305f2205aa3e5272a47cade223bcc71ded32ac3e5a663a3c3bd46bf18ecb4c9133bccb1563bd6e3bd8e5718212b2dd14a3226c75b9ad174f095a0c3258e8f10351a42d70d540a6cef5788111e40d36c912226d03295b88132451a94324a586a421deaf9ad03035f895abc65936b71565b996c718e4848181afe2325))))
(br 129
(br 153
(k 6 8 0x23450b55113247797e6badc6b97e31c9dabcbf8c8d75b82bcd744e972977a8c5b90f5095a20eaf4182de53550814696e88cad7eab)
(br 53
(k 6 11 0x8d3bd46c12ac2451a0b6814d9164950953c84b5c9b13264a527cc6494bbd46bf22e4c8c91aa52c64ef51abc12564ced7e77864c950945d3629e9b26e95afd56c7)
(k 7 12 0x16c5bc3c5b97e8b1115faac888889aa64b1c8192a122be2e122b745a6c43cd7578bf22e84b5d46458bf5592131c5596e91040abd4690b5c2be2ec94d88c8d75ba8c8b17eab12287840cedae10f2545d929bb795c445562ad322ac205aa88a8c4db1e1347)))
(br 105
(k 6 10 0x86a4227ca988bd4458ef4c88b2422bddf290ad54c46662bc1024a9ad5e2bd57331de378449ad5ea38bc1c2049911e2adaf330a36b85d28d371757887a3cd75b8b716e51b5c0c6b7192a399a3d82f9)
(k 7 11 0xef3e50f129779f2af1ea7ca12c72221824dc5e0e23c9b2b69bafdf22127c94aaf21a4ddf284afc7cb05de434c723a30420536b794bbc2bc7d99be626a30bf888d54a53328e0e2fdf220f290b72b49ba79192de66f989aac5f8c75b849d3e63afc91adc4f93246aa6222dca5425decb)))))
(br 97
(br 124
(k 7 10 0xc64cd1c19cd32bd6b2b152f33242bca99998e15f132fcef518a92b4a3254a22a45f93377a8cca8118e44c8332c9fa6cde06333c4c5bb2d1e22c8d8328af519baa57e26e8b10e47a8c56539b8b1dde910bfaa99217e8b17ea32be6e2aa99254a32bc4ad7eb59485f3bd8f21)
(br 100
(k 7 12 0x4b95e51cd4d326c5195efb22c0e6d325ca3839f6950a312e459a6578af2fd4681246e23ce430d0af358af898b72bdf61bc15e4248a54814d82dd032511a5bcdd7f03050aa3137aa060918d8ce9b14619d1ead2dc2362e9aabdf6c7)
(br 142
(k 6 8 0x2be562549caa637072568b850cd48faa4b72722866a90abd8efb02066f3345894adc8f519134ac1475b9bbed5e4dc4da5a0e6a14855ea3bed8eef)
(br 148
(k 7 11 0x16e69cac63c4c22d5a48cf344d463cc90c4d5eef24631caf9585195e69c342048d57c842349ba39024856ec789bd4579134cd4616ed325ca3051ce68d95abd2a4849a90d4856e75458485334592eb72b445cef99a42af11e5f8adbcddea340c1cac8f34ac40ab66a52c4c88b99cac9fa6d6e22677abc95ac68f26e8f03)
(k 7 11 0xef2a49522e40cb68112223ef32dc34839f6819e617e659e6a90a36095e958d8a106d57bbd1e40c20d42fb121578fb50bcd8e22cbf1168f15e1428b47c5c8d8a186bcd4a2a4a12b43065a750ad3065a50a1c2af07958a156c5c5295a3bc77d855e17ea92b4a33065a12b1b31d1a28cc721d2150bcd0335)))))
(br 101
(br 91
(k 6 9 0x3f41aa94a2e6687bbc7aa3a152fb6ab1c63895266532126e21e994ce524a4a7a8e99bcc27cf3a8a658ef9)
(k 7 11 0x1518b9f6f922e485f623efb9a9517ca344c6127db547788ba5c8f5493ec10a331d1a52852bbe1226ac7132a32945194aa97d87d91ac714a4edf6a37cafc9998e2a4c711e3be3663bee6a26ca325c99a3cc71a663c85f22423cdde8b04c62e79a3e66a9122f952825de6a90a979b1c4e54712e45bcdf6ef6a89514779b1cef1a646c79b1c9b11ed3a8be532b5))
(br 105
(br 91
(k 6 7 0x40d0d2424de0686b2416b4781b544086f23d164ac95ccc959ad2b29094c4cd6264f347828cd645ccdaef9)
(k 7 12 0x22e9f05492a47cd42048f9abbd462053e27c45a2ea364b042944aa1ac96b88777852c3421d4aef3e51e3e4d513137a2c388753cdaaa91924ca542bf5914335529324c5aaef4dad451c4cd431b23c8d91ef9142778a3c852b29468ef2547791ef94c8a14854a40c45e1a8da7d920f63e8c930ccc4de6b0903b779ae17c7128d3635c5c186062527b7792922690b25362b4c935a6502af))
(br 81
(br 125
(k 7 11 0x46c8f26426f173be3a9aa0420d3940a944590345d024ddf2c902bc5cf926a8e93252bbe3607b9a94f51c9eef6aafc7788ea8eef6aadca389551c4abce6a2fcaf12a579863a28e3be3abf4c843cd51912d40bbc51dde204878faa4929debf6a890c74f95b8a14c4508c3512dcada4abf2724d54253d5590835ced35a8abd92c7)
(br 141
(k 7 12 0x9f9a9df091df174684fc5d92c10c9478d5295deb519227e264d4f93263e2b5dec719245df243484a67350d7178390311a1035b6494b176b894c0ca8be41ae4f9e68d84a67358988d04790e3dccd1b350d626666812c2a577abc7e95223a9ac242b8e635c5e6e40c52993173e4e227c27e9b40bccc99288b91d4d6135b13f79a3a6b0e6358af3dccddebf)
(br 129
(k 7 11 0x136c79a9ab091092d4264a55f96e763d8af458b724abf11a4c935409252531364abd365715e89913355ae14a64afcb63bcf608340abc8f192bf45ccc234c96096a638648e226a94bcddf4b084a350638ced7e242a50c716b359d8814db255e6b)
(k 7 11 0x1deb509f9a9dec11298688b7c8d518290ca5deb70f590a1a0f729778b50f7337cabc4ca124a5ea7cb1c779f244c9292b173e4a597e608bf4c9215bbbe5224a77afc32536204a577abc18d361df4b2433f3592944d2345ade1a1debf6a88b1ac358b745bbcadafd8ef3))))
(br 121
(br 99
(k 6 9 0xaf424994cc2fe124c96c5696e6b16e4cd5efb04cafd6a29e6abbcfb5486491a8f11abf1929abec4cbbd5e7b053e6b2789899324ad13564abdf629e2d4ae99778a7c4cef1f264bed6e8b)
(k 7 11 0x45a064a8d577ad4778f90da54a7aef152779cd361533b1525a8a7bbcd69b81afc4a64a234a93bd2b999f649c4ae068d27c7da66a912987a4251c9929666ef3d9133bc6495c548a577ccd164d4c921e810da4a9294d50246cef2053248490a0592570ef949f22da77ca53264d1d36af1090e6992064b95e9b1928b8682429557ccc990ef8792125490a055e51e069b0c92469e4856a41cef99a2e52b7))
(br 125
(k 7 12 0x45dde731f2648ef6ac0ca9a664cdaa4ccad64a2c4d877b552e17e77a04818997ca3c4ce0677b5516b711d4ed17528f92b490c753226f3b1fb1711f3564890902f92271d09da6b0344d02c94d89aa7616f33a9a0506af15a2b5322d489ab49993b89abd922644aa271d29e77c8d3b5b82566ab52644d56a54b544762681adc2468197d1323e955a88f99c8b5b90344d5ec94d8d52b464abc7793b57add06c7)
(br 129
(k 7 12 0x304b51f23f4ef4c92152913236d764abc27daa3e55926677b55320ce8d9ac97ccd92bf1f26aa52252ef20cd7324ae3e49bb2490856afd932914a54b5666b70c9356da4a9de35477a6a2668e46d92b56388d2646a9332313f35132a53246a992529521c4ef5a95cb68e2779ad7e1ecf90e29a8b5a3a349922e11aa9a77254c96ac9579253bc6493b3bc94cc56a8495c578d584d1d6e9b)
(k 6 8 0xf53bc5abe51b0f93be530f0c97a9f284952234c91f2995ab1c40877ca4f9468b5648545f33b1517c92194d1d32af))))))))))))
(br 83
(br 148
(br 129
(br 131
(k 7 12 0x30c3faac2ae8a9a82eaf4609d42fd5733aaa0c22eca868246754db0caba28ab9a91b22c5b8d361a6c5faaeaa911364c9234d486a6d860ba8b16a7f55ab41a67517ab54d9112ab4710b5955c3c4ed6a4fc4a96a9b868618871ad471b15e7b0bf518fe57a6e6ac9)
(br 124
(k 6 9 0x1212142b68242860d0d2a184a4a86915abf42150626e1e26d19232bf48d14305860af46c8442b05061e42ae3289b055a44d4328651a36bf489af35)
(br 96
(k 6 9 0x77c84a190f486cafd1fe5f9133bd8622d57352861163b9143bc5544a32959293750c44abc24c8a3aafc22e363dbbe6ac90b73f51628e324850f1de7535e7abd)
(br 145
(k 6 10 0x56a2ca58ff8d86b698bd17a86a4b0f4db5c4d90687992568c30c33db26b2064c956e9b136c33e8c30a2a6cf245adc3268aad28bbc192a33589117ac94d8912b41764a15b1b2dca33ab2516bf)
(br 152
(k 7 11 0xb72b41368d6b86d3aad45faf43a85a9451a26d7ab906d3aaca7e91343d1ba290f35e4a991362ac8d45892a342fcea7316e5691b5f974da9110f92861cd4ea2546bad51a0868da6c8b5ea24a5a3617e44a8c3f9de7b9a81fc793da6c8dafc5e877c6c699df4b2b94b1df1b78a264ac9)
(k 6 10 0x286c917a4690e6191b649ac569190eb0d64a2c5b8b75c94549532495229b0a3648bd10d3ab25162865bd8c8ca1a92b2536891922553527a86ad5256b8c9192a13c5de2d492b5c8db26867b))))))
(br 141
(br 124
(k 7 13 0x49b0633471de306324dc3c30c87a4d360ff4ab0e329103e90a4ac648d2d52216b312444ab061e594b556bf4184773c91a11a913043be8721aac741a7211856a5c91960861b055a2fc779fe930c6458879faac1dcf2114758cb0d23350d3a395a4649b1568d34d22f5)
(br 119
(k 6 8 0x4d49348dfa17e8d2f60e41d234fdfea309924c449453688921c7560b25fa4d4af26456b54234759a9354a8378e7350eb3d6ab260ed3)
(k 7 10 0x8f93f46bfcfd3d4244a1c74c961c1c7f93d7ea261feab83a2c26c98cd5ea182ab2468d13d3ab24474d7928afa1a55fa2ac7ea6a8e827a3ad364a560f171367a845c8c8cb0428e873f7f88b23245d1aa3242609468eb0c3262e9b8395b1cc4bd0c50921448879dd82cb13141e3ac304ad0d2541e3a878992347564a8dfabd)))
(br 105
(k 7 10 0x2dd17070ab22e0e41c325834b12b237ec5c838910899da46c97ec3456d2387898ced4b08987d6c43d1764b04469321d593237e8c1266c922c4e50f486469b83bbc8b923247177e8b91729b32c5c96a8d2dcab24e1ef9)
(br 101
(k 6 9 0x1233e444d7af1117a5bf424660c5dfa44d177cccc4c47ec8d2a4c445dfb235e8247177eaf5820bd7e89e319333bd8c214958cb05f30f)
(k 7 11 0x60860aad2e2e4839f29d28a9ab05463547ca0eab4589b41d5e13655c5c838c97aaf483936ef788bd4348cbe413a60d2cf6ef1824860e2ddf2ab20e2bdf219249abdde9b87c4c4367e5583be46ffa587ac4c2be0eef7881926b0ae9b9fa8dfa4748cbe48ea32ef45c325823d57af11fe44d7a3d62e77d2c5e8ff7caae66c3)))))
(br 143
(br 105
(k 7 12 0x83cd4c921287a0ed5078cd478c75fb17060c85ea047a94c960ced230c929452b066b1b7ea7c242d51364fe37117aaa45588d9fa78b251245c6a86d64cec8daae7e3f42b53e1d592f191852d6e55bc54a1175284ab24ea9b46cab83c348c8c9a58988c9449825b9d8908b93c5fa296132f132a34d8d521e60a94224754ee1a1833b7eb2636ef)
(br 141
(br 81
(k 6 11 0xd526444b243267e83c341393a9af35469326aaa44cbbc9a90726ac1a3a1e64af490a62282752d4c9868ad43cc94e5ea30c8d21c61947469d43ab266af9)
(k 7 10 0x3043f4f555be43e4bd659114d486a6a950796b8633aaf456a1e4d672f95592118290cd5412427ebe4869197ca447cb2586970a92a6bd0fd4d6c6246a6f965895222839829f14a60af4444a4cd53e4d6723d4fd87be5561fabd3e4436223f5197ca458673))
(br 135
(k 5 6 0x7ca6c86a3a7a8c17caac9084dc8e1a1833d435f2cb)
(k 7 11 0x3e47aa0e8e9f2ab11e3bdfe11ef955b0c3f57a4f5f2cb03d57a7cccd562127e9930d0c9a5a6c1f33947666ab6189cc84478bd55bf5f623b0917a6b9178ebf455be47ed2d96971828393117acb1de5ec8cc178864af43257ac17e90d1aaa0ce4ad35c50a1a8bc7612192c13e4a5b0c444c9908c95e9f277bec548fd22f1d5e8c17cb2e662130d1321d5866a97a64bee7ea3))))
(br 158
(br 129
(br 124
(k 7 12 0xd72b44d95621eab0ff8caf5063053e1455a2e4c12f5ae8515617e57c650f38917136992ae221ae9913b2f4ab419c6420e3191f634e773727487aad82a5045cc64634cbf888ab0c3479fe27d567934c3fd7a56a2c9d1562768f2aea64d66ec18c8bf11a9d34c9d9194e97255b064275)
(br 94
(k 7 13 0x78c8c60846cd5e3190fe7fc842669fcd4ff20f3b20f238c85fc8cff90857c647f90757c868e8313b5b83aae4f14d8464f33141c8cb05569f121246f14d84854a60890a96634341d570f2428b89fcd4ff8d8850f646d83358c93f4c48dc8d36d7)
(br 136
(k 7 12 0x27c5aa34752868ca644faac4c8b51729f4684d9a6b52dcea6d1194290f35c9f1aeb54683ec8b5ba3d1b236b90beab3acc45b89f494b54684fa153246cd315a8b3ec5a96e9b3ac8c558ab878ab2655a2ad3e16a56a2cfb0b543d6e9b0fe1fd3e2b516ab3ac1c2dcea8789b6b95a1d50f2b4ee4589b1cc9d2853ea5)
(br 82
(k 7 10 0x46daea12361c557310f6838d78d9fe20d572111722c69cee6e232ad35c69a7e3653c8b55b0420ce243cd727d420e319069a7e77372329d1af1b2ad83591821cd234350626e1e3fd1b237234355a46c60a0c86982ad43cee48523182ad0ea8bb5d161fe8d96e5117ea11174793a3bcd38db053f41)
(k 6 9 0x2430748c44a468311e9f1e2579231ed72d7054c251b3a86ba1f251463d9637da360ff631e51b4d921699d64699)))))
(br 141
(br 119
(k 7 9 0x8e9214c4c1649cc8b8ea569929305fc751a35c5fc753224690c349fbfdaa28278c750f5ea8c425074d51a475321130d23b076a93148426e1e710e6c15283692e4492152c344492e52839a9582fd0f19aa628ec1d92d3)
(br 94
(k 7 11 0x26ce71d09b39b2426b334797e4f91950e1e25dfeab2461d49ab5c9f848757d84fc8dfe14c631cd2387b2c48e1a235f64d60e7f87d94783afcff3a8cb1e27fd0c839ff198789b1ea5a9c47523592a31f67f8f246846cd5e2234853ec5091b072583991e9fc248ebec9091e23d47071214b8739fbfceac3)
(k 7 11 0x1466984cc75873f11d61a1f070ab8e8ff6b8ff1197fbed922949fb249f97eab8688d3244d557071218e891cd592fb0af4fc224c1279599fbed92fd8ba2c1aef588865b5e6a4c8ff0a335039b0e0e7fc747fc44ea196ff3ed076aaa4a19310b59ac1cc1398c16587ead43d5921d47952b05a69f)))
(br 105
(k 7 9 0x13f213e427c3ab25e30d1de13ea5182757c83190e1c4f13ab261afd0cb528c1296123e4c91f2ab2e42859252c35fb170ef64890b262e45c2dd17218e8f926b2144456993179983a93329f4b64bbc54864bc4326972177a6c1e37145cea8b91c1c658b511a3bd32b921a435f2cb918529313051eef1de988c9296421d455a14a560be6770f)
(br 125
(k 7 10 0x11945c60822d6eff0f92f60eaf0ff7ca6a88cfd06274ff09d22dff3326e2f53a0ef3dccdfeaf8e88ba0eaf0bd3bd5e16aa32dd16ff1165785f9d5469d64c843fcab8e9214443ac75524949d242ff0ff99c75de0ef99c757b09)
(k 7 11 0x78877c3477bfc4ca2efd3c69652c5e8b0c25de8f13f8e9217c909485de4757aff1098e88ebfd075ebc48b9fe41cff5eaae66c322e17af13f6463e48e8fd6bc5e662469f45d0d0c1518f1a1a663fca18ea4853ef191af415731a1a662f64660be61ecb)))))
(br 129
(br 154
(k 6 11 0xc122c17eb9468f1529073ed7a830ea5ed1c889fe5cab48c857a8c839ed723bd4f41de2c908d1933b518f123d16d727e6093f41d0653cc141c9f98319a3860c655aab)
(k 7 12 0x20e276964585bb25f655c447ca223e4bd15e4ea95063e5113a87d9573f14a7c97a9d2be8e157115693b13aab8782dd167514a7ca75931917a7c883d9420d7a2adf355112d71e25c9fec9908f94dc5294743cfb5e99222df3453c4528755e9f2ab8cbf4419ae87891c6491afd0f2327fb5d7a0ee8caacd78891148c4a8ee7b0bf88bec464bf43a2c91af47f972232c14eced9325))
(br 124
(br 126
(k 7 13 0x51c6517479211831d7f956c320e4ec618c91741d7243d0755b4c2328f8b8ab87b2c0ab234798ea1f434dcee26ed321ecb4494347531568156ffaac846495735838ad1964697a9515a44a94569634eeaa3bd3fa29d6331b)
(br 141
(k 7 11 0x1a6779dc2d5a70713f3bd221f73f2bcef648cb87c6465aa24853921f3124355549552227543c2be8998e22c96989128eaaab457a6e22e26235f6c92b70f8cbd446a86698d37788d0cb1ce86699df553b88d2bc54b0d1256c74ab869c1ede3ec4687b30cea1128d112c331c4d43af8d332e763ed1341cff4fd5735)
(k 6 9 0x7f956a52545c9563edff551f63edfe0ff0720eff55cd46987fc4c55c1c17aafaabed061feab488cb6bbd44e88ca7498ae5a6274c107718662d3559190ab3bd15970f)))
(br 119
(k 7 12 0x2133547427e8bb5e6a35d254c97a6a93f4c5238ec6c1174660e8f7ea1223b0978883c85090569fc226b6af3dc75fec3046d4b35476124643062ef12e42251a4c94a465931b7e8c9354484ea22d1b438f12271b64cd60ed309ab25fa15e2fe36c9908752b61215e8f0b1ade7364c6c9d0e6d58c87b2946aa2444a8c35516518bd39afc09949d6d1223d1b52abe3afb)
(br 94
(br 125
(k 6 9 0x8dbf5090e651a6b1907fc1e422be328309aa2e3213f22e6b1b0e7197e9250a38dcd642c915e4ba463fc31c6d1215e7fa24aaafe431d)
(k 7 11 0x3fcf526b07232325ea1d448dfac95f8c94d60f1b11e5f89fb5dfa233438789fd0dfe8381fe6b0728e1fe6af523a41e42ff43e26ab1213c66a46dfe147078490744d414242acf184851c1d138dcd5ea4652345ca1c6dfa1e3133fd074188ba7e5fd0d192468dbf460912304ee53e7eff8eb0c1e335246d7476122be5fc6c4de3a6bc5dfa3f4f51317ac5e1ecb))
(br 84
(k 6 10 0xfd1721f7217f87f9ea22e0e911ead78dcd43ed079a86b9e5191228791b32dae8d1a6659d5eb1111b3fcaa1131b3fc9fa652a1871b242fb2429fbfceb1d11144d0f07545c1da6659f6d5)
(br 139
(k 6 9 0x11b2acd30d5698c9619570710f35e22648c99abd40eea5a08ad35c8d20eab3c66a4648932e3afd23a15aab839112b4d7325ea1931b0bf8daac5590769bc5fa8b)
(k 7 12 0x41d86788c37f95735354839fe7d8c312eab889aa911fe445ead70d5699fe7db242871b7e9fe15e7fa25f71d07f9e335528f535e221a6a51fe931f6af2dc05bbfcea4ed55f6bf8e91b44cff1fe1feb744852abe323fc9d5fbed923fd076a8898bf7da0f351af111fe7d8fb5fc75568b))))))))))
(br 78
(br 153
(br 101
(k 7 12 0xbd24a2de3aef13d8b8b8c7529305de2569729622f31822f61e48e22f50d50efa3af6324845ebbe3a474f3246c788bec919ae2fe3a0ab609fcbf7987acbc3f952c12947ac8c79a3a91c8448daf535e8445ea8ea5c92c8d8e17f5514b3d088c3d2e60bd62e3c460cb5250b92f4b74bc74879e69282feaa818ea95df09)
(br 85
(br 95
(k 6 7 0x2a4ff1e7090a35ebec44656445e7031f64251d5491d8b92581b04486528887aca452c45020e71928e515e7115492925a9497490d957b07)
(k 7 13 0x3ecbd088b55524647f5ec1c2a63a43c871fd7ac10ff40c63c46567d888c7c4ad1d88c4c1eb2b3ce228ebed2e0ff43ceab7017ceb655156f1128e43e224ad0f5bb54515558c909465294856ebd838af43c8889143e3345083abc8fade564461e16f4f79cb44655e3ed6f1d7ca544762e306063ec4ca5d8e1eb192ddf2ad1094a97a528d5242bd2425e9eb29838b743c8787d57b4df2d7))
(br 105
(k 7 10 0xaf305de14b2b88bcc89857aa622f503cd174acb5922dc8bc645bc85aa15eef06f6496e9516e8b948578f645aa6230714a32489a3c8e8ef9e9ead7518649ea611453e82ca65eb1114a7ab5c95579133cca535c04b79c1e5a8ea556e53c8bcac1bc993dc1cb2cf49ba9e9e89995c7489a0e44d0788d143092d4cbd572f9)
(br 81
(br 125
(k 7 11 0x64afc5b992951aa4959288c0c08d2657e5ba240de595fa963aef1723255a17e2decac924a8cb54798ef319331d44b1c7991964919a38a5a08b714abf9185fa94c18eaf43d5725692146479c4477a331d5788ea556ef9)
(br 141
(k 6 8 0x14b1731cf90ee5faf4479ae31cbd22d7e8d18e41d7a20e89abdf3191fe3fd122fd4a4a582918a2ca60e2b43295b1d515f2ef)
(k 7 11 0x3bca51dec11de4a57b07112584ca56a32a28bd43deaf90bd4861223e6b56e2e4dd1f7c890ade0e1253dc3c90c1c4957a2963b0977bcc4497e9185fa94c11aef941c91bbcd608d7ca3292b5d1325a948bd17a6b8cc1e761f31341c91a52ef3d883982bf20e529f22fcef60b5d1703)))
(br 121
(k 7 12 0x9722c2128ea228f3d87dc251141aa41ea8f23aef3d87abe526b923a8488f888fb4590944506425dead14a11b11256d73bcfb7c9110f92a62290c1c31ca988bec408c920440c75423246a992a190bbcf621e84bbc484f70720e1f26188cac2a622fb41abc31cef84852c9488cae0630526bf1036090f21e957c9113ed0720e6b35c3e62283a3c84bbd16b7)
(k 7 13 0x1925fb0423288a3e566396e6bbe43264632582232d54460e15a6bc4c486829488f2fe232b5ba2c1fc997c92e2f50940c1a63a245aa30592474ea474c95ea5444606779f2ad458264bd4491d325824460e8b5f8f9192528f91531143921204715ea0d5e2f43d8ef8dab4324bd3546ac75127cadc4b9f23bcaf3d888a5c8c9eaf947a0d8efb))))))
(br 143
(br 105
(k 6 10 0x2a52145d2e528a97ac446091118321799df0f0f11f5255b89722ead04b9f52579add9245d4b0d136558a31729b2ae2f07)
(br 81
(k 7 11 0x22ef31eb1b17afb109102fb6a992264c90f34c890bed93250a0a06128bb557e31c9921af324277bed6e89087bd626504f543d27798998d91d1132d15a4b5e69cbd5f6f903ecf340a6d6e1e67d9e284c5c919e70d236f95f87dd04192f35f9972123af15ea94a0a5232cfb8b87faacfb2127db2d7a3d5171659fa3693bedf22f5293e5dec1)
(br 99
(k 6 8 0x3d499197091068ebec7d9253ec18e3b0965a2420df73f08ebed362c70965c8c43c899331b558559072d15641bd5f6f9)
(k 7 11 0x4247d89555997210c13e56e1f2b77987da5c7da9484b0597270f31f2935f8849f6c1658a912efb099528953d5f23ec7d60c84529827ca45571b03bd2e12b417c84aa7e7cd052579add360c13e6867735c9b1821eb417cc4c3e4fa4cbcd56264f317a891524ad3e4ad6e5e9df2329477b05970f))))
(br 139
(k 7 12 0x2fc12a7aabdf293092c0d7e3cc79a06892423fc1c3cd02f957a6c7c94b608938c177d2c77d6c43eb69b79844a274b26e061dec13e44a8efaa9eb078da8c4a883b2483a6c9724d5a236a309591a0e7ca6d72136254d7073e55ed3025d72f33d64660b2c899960a34aabcbf1a6819fe0e24446dea817c91341cad32c81afd82ab)
(br 146
(k 7 10 0x8692b5b98e5ec3c28dfe69877c3de63bc43d6e9b15e5bb5c5789b5b97e8981cfc40c9b6390f40d7a0814d91651c0d7e1eccb1e69b0f645851cfd575bd37030d726e06f15bc8c2ac77a8e3611b32d46ef87835e1eb7146c908a2fd1640a3451af606c1)
(br 160
(k 7 11 0x5ec8c26ccb5e8c779c3c0955b97f2390a1e44c2fc79adcd390c8deb0d23631e463055608b31d6f2330596ff12b35cbf868d707b6b92b4dadc4d87f45afe4644c5fcf5830321e96826e7b0f06187c36ca1038c9a72b16e13679adcfa2bcb726d2713a282dcab1e6af90c4deaf9)
(k 7 11 0xd522479a06a29036acfca2be47fa0640d1221af30bf2ddaa518ff039f877c6c9097b1314703608a2c4df28b0af31c5b9aaa321a43df263aae2643d962232713677c3de61f2639def3226ab0b97cb4c31c77c3e46cb4c87fb2cd318e83a1af315618321518cb938b7698f963c4d174f))))))
(br 143
(br 68
(br 101
(br 124
(k 6 7 0x12d25b3331c998b563bf45a896a42b563c3c5e89554890a4c33922ff5a87d2fc18d46c327295922b59a8948a524e621269190ad5fb1b)
(br 126
(k 7 9 0x8ba54bf2dc95a2e1d58eb509f5f95212a5486763a356b352125f831d2b635b8a922e9f60c74548d35b82373b45eb2a95aa945493121e8db053e2728ea1f255087352846d0f31d6c9aaa73148c4bccd6abd)
(k 7 9 0xb54a5210b1bbd215b96af118e306423bd2117b358dbec908b54858e56c51b064e28d2518e5a98631e4b5b061cd546c18dbfc12ab56b89f4954a4cd0f12a5ab1c6ba1f3d18e87c957a2bac745daa099af6b6ef17a2049f24d5291b1e3b09)))
(br 105
(k 7 11 0x41cfd1e30d22ea3117869fa9f1925493545c9aa348bb25461fb3522ec94fb04294c94788f1dcef2d86498c9335ad426b1b83a1215a8116a51b2479a961ac30c9296428681d6822d65279c34d6253073f46186b5ac3656b7242295524846a9b45061a6aaa43793246a556a9b)
(br 97
(br 141
(k 6 9 0xa12944d4f943aa40f39a92b21548950764daf44abe40ec9b4ab256a970ee1e7355493529423cc6c98685fcfc4798ca39e6898e24a9ddf2a30ea569922be5ecd5f67f8b52a44da444db2447ab5f2c7)
(k 7 11 0x10907fa1a95958f941d0d4d9f62f51d84a5c7a9fe7c889ca49fc35363fdf62b48b9df1d84a8c3e5461f25ba58971f23fc365623c4cbfc475357fa5c4d6429f9370e24abfdf21e7414d51d77a8df72715b7f8569ac9b7c89a9f31d1465bc85f62b458d36bd1417dc7612c7))
(br 81
(k 7 12 0x10d358c6b526ac10f543435529a5bbc93be4d6434f93bc869f277c3d36b709f3255a192632dcd610f4852d4ca12b74db1c4d487c84f9436761df0f4dbcc32535608952a452bbd6a4d452aa50d0e2f95f892984504ea469aa4cdf27d4244f8ff64a658f1b24a1514b5fef91aaef5b85fcd45fc744393f46d0940b549923a10f1b9a9394d5fa4957ec91fa90a5a84add8efb)
(k 7 10 0x4cd0f259274ccd6b72fc1ab33126975b8bd15a4cadd8efb16a8d9255f844d7afb16b3f1e225b534b85aa5c7379c3d6e3c46ac24548a0c257a5abd43d47aad61e12664ad636f90649073f5e889cd484c8c8db256a21c8e906bd5483d5f3212c7095bbed8e9b)))))
(br 124
(br 141
(k 7 11 0x7e9d44dae43f656948a93a86348ad43ed4a5a8753cc489e69951afc1f572548969d5324a4991222da9b0534dd8ceacb5ab1c6495a2b5322b6524ac23ccb5192f5331ceac321e1dc973e899aa6f51e6568bf488ce4bcd5f64c8670671d656a918c3a897569dd6a0752456a9b2fd8eab)
(k 7 12 0x32d1317265a5c0cf1712b8ba5d96fd1466b9721ea9abcc9535d5622f2d07f55cd59622ecb7eccc8993516afd65b1c5a93218f4b4ad86798a8982a37dc9c4a5362d47a9e4c15582a49e50ceeab798a90ceb72e4c12525061a58d2196ad5970f))
(br 96
(k 6 10 0x21c51a6a753ccc91fe7eca4475297e9f687caca08ff156fd8e865956ff0ad8dbf66aa911b7ea123a9e69f2127d8977e90911d65bf66608165bf5a717)
(br 82
(k 7 10 0xfd424971fe7888bb0c8bb2dfa1df1d84ccc43477a1a991de869d5861322d50d3bceaa365c9c65c3c0eac34a8cb121435353ab0d521d4f34f8872647577c6c78a1230c5aa7c957e82d53f111115ac35e6d3)
(br 152
(k 7 12 0x1de992543bcc7488639d4c94a869a1f2b3bc65b1d32b71ea9a9aa424d30eb1b6190944d1b1facb63aa443c4fb4e568bab4849ea132ad1d4c97dad4888cb9383f552ab8d87796acb152ab878a93cc79c3c8ea52fd6997c2a55a424fd23687bcc2ad5277bed721aa4cadc95ae41d5061e6d50519ea327538aa454ad59697)
(k 7 10 0x3d4fb6196aa10fb9aa1a3bcca21af395935153514a5eab91a634cda34d3e1f679b54992227554ab45a8a78fd95ae5022e53e16afd16b09638d51d41d63a8899479a843aa0d6326a3cdaa4ad193a9c552cb))))))
(br 124
(br 90
(k 7 12 0x32c9ba2665a24798f34cae45b9a646c34e570f4d91b5f91b43d9649c4dc3c4d95aaf434f58991725656c4c34d360eb7565c3e6226c4dbcc4d97e8990f65a26425108f3fc4aabe3646c4dc4c2fe36819a72b3a8b734d1320653da689a6c698fd98a42cb879271ead32268dd4444d3643d965fc85e66105bab6261dc89b1d3640c63c6d7e1a71744c699fe5fc6c4d833a6d8e3f4d33bc3d9691)
(br 86
(k 6 9 0x8d9753d6829c8bf2bea25115e40d1b618af46c86a2e89a36c39ca0481a362fd16214aa99586910f326b135791b22f035f91746d3953d5640d1b44d86c1)
(br 87
(k 7 12 0xb907d30d1e4d9121f572551064d8ef44c9b1415591b2b256485de4dbcc4ce56835ca1424f1379933485ae20c8989b8bbcd72f522e4cd0640dae5548d908d73cc5b9a72b26d1b1ae87d944d9168223255cb723657330f58994595d0443e266b90f79d3c35ea223a3ce6b1323b2b90a24a221b4b46d131aef5236879fa214f390caca7a2e9b4091313589c6479cad8295)
(br 85
(k 7 10 0x23613260c4e068f11981a36bf2274f08b898bf4652b257138184c9d4918dbfc3f91e23675236f55fc5c214428facb60823da72b26c69d3c4da9e775c8d723269b2c4294f3aa6d3214f989844da052b0f)
(k 7 9 0xce3f91b58e1ecb12143e268d8753d62ec70ef8d877a56a7a661e2447f8bb4c8784d90343de6951a63ce4ef54cadc1def34a89ba268f1ae956090334c3b8ca7ac4c8986577c6d721ff1b1de7ac5c69c3c8b91346d197f93d4661ec1659173cc45c0c7e9de46c6d7ea3)))))
(br 96
(k 7 10 0x3f50f12b0ab45c4dff211e634c5fc6c5195665a044797e6b997351ae21ea365a55fb1717e2fd2bb28bf559655689eabd0a44c6ba56fd4a92b44ca32264ad1347aac6ba26af26e999438bafe6a2bcbf1aefd2dc17eab2be564adae8d15e205315fb264b03)
(br 152
(k 7 12 0x1968f2fe3631d1b79c44196f38b89b0b5b1b2c5bbcd8e256b777c3c1565c9a631d6b2b878b52ac43d6ac73be36fd0c98d84ca2e9b5c8bf44c515553a92b2b0369d4954c8752558621f4b92a6d6e257454d45fa6a5d26a895688d916bf5590f1724487f2dd5b1315a898fd34e568f04acbe5689869cae1e9b0ad8dafd6b03)
(k 7 12 0x32c3f4f565a0469a2634dae43d9635ccb45c34418a7ac70f65b1c0cb8dbf50d5c886b4d5aef15e7e9fe878af43c5f996fd8b8325e2af02bd371332de30f2265f996ff17e2d596fd63865a2669bc51b15e5bc3c5784aabe362bda6fd7783255e87c4c57bcc87b4e1a89))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [102, 116] [104] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
