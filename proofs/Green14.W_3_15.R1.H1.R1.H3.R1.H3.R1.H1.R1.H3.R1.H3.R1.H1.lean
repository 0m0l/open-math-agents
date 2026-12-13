import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H3.R1.H1`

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

def rootR111 : Nat := 0x2000000000000000000000004008000100000000000000000000000
def rootB111 : Nat := 0x107100000000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([92, 122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 ≤ x.val ∧ x.val < 111) ∨ x.val ∈ ([104, 116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 103
(br 144
(br 75
(br 125
(br 161
(k 7 12 0x56a7e464ad15798f74ad1552879cbc8aab7235ed649192332b84a8a1e8187339e76f910f27cfd2b4bd308e71c648a7cbd6289f2b50f58cd42c4ad18e3cd168d15a41af62a3cc46c54bd08b26ece22c83a7cae1a0bdaacbe072929615eab17a1f29f2e94a8326e6612a5ed9c5662a9f182c73992f0d612d07778185ed3d3743c9195d9b95987c55171d)
(br 172
(br 121
(k 7 11 0x5ec4c5089ab35024a858a3b674dc66ced169b0c117a8b9badc4fc8baa852a7c538f6815a881295151ec14e7e979131ce6e9daf4f2fd15a58a6a15f2f5ec642f5f20d23daf63e17b19978bd2951d14a5ec466ed3)
(br 105
(k 6 10 0x7b19b2f17af912f4088b21b2f5292a6691b3912f5e86d46840b34bd889117ccac234795eab42f4990d68d16e45a969f1d)
(k 7 12 0x4fcbd2b23b150c526e5653d372a2798ec4497841a3a8b1353f5169da7e6e27c9aaf44fa2e7e13e47516bd11641cae9f2323a23ac75388ea549a8b188a3a9f3d8cb15e9f90f3ca0d7b131157ca3a4cc9d8c722c4aa7e6efd33622e3266a5a761431f0bb9ecbd29e97552d72b21e95d9e5e3e49f4e52b26695a5e91c769f03)))
(br 117
(k 6 8 0x2d6f911723122959038fca491a26207554e63e87cd49a9fa4d61f112aa4fa464ac9485d7cd56072f)
(br 150
(k 6 9 0x27d234bcb590f97be431cba529033fcd356ca440932528ada64fd4f92f3fcd356a1f352664eea222615e67351a6a53fd23a7881d86971d)
(br 51
(k 7 10 0x1172f267510aa9a76b97d14ad913b3887c0c9f56d6fa8cec9588fb4cc647c1f2bbd55a72f818ff45d2c3e4aa95591af5062349aa5255622fd79846be5c73f1095c64634c81cbd237092f7c8ad1fa8b2664ada6bd948e133438d3efd2f622246296ef334bc3f4c58888b5b88b34d4b3b8e8cd22c529e4a13c481a366b4f)
(k 7 11 0x2dbcd029b1025ea0c4fd06999374ce3a0bda8c4d33948739db1c4449dc758a544a8cedfa70a7c47491bdd519b8c199a5e38c5ea0e7e6313b7987993f0d334bd476468b1354ee1e55523256296ab03296ada76d397929384ad93e446aafd12b88b34699c2ad9f86687956cd491adc4091d2c522162953dbf47fb847c9324091d52b4e9e13f41c4c9c92faa870b04aa9e63b331559f88b1fa9fa7c8ede3b))))))
(br 101
(br 98
(k 7 11 0x29440d1a304f74c87921f03529dc43d1721f3548d1a4c90343c564f32352a2c7ba26404918b897cb5238191187a042963a24689d54f1889137084b5026d11a919aa7c39cca43cf2207614d491c253ebd)
(br 134
(k 5 7 0x12b115476870f25a94a3b030e7a895a889438ec4ca192b248e1878ab89fa3bf4e150d1723)
(br 161
(k 7 10 0x4549b3f480a2a8d206878999e85291b1780cd430dfa4b60645ca413ee78ba262244695b514561e2528d4be06e11fa8994a44d0f4f90f4584b25a5d296071d0ba45873975822b4c11512c9761e43d191029aa8f2d81be44191340cd61e5513dc8e20c4f9adfabd)
(k 7 10 0x23b17256c338c96c0c879299692d738a527c3f8f6958ec4c53e464b51948e063855f52c4fd3c969cf67899ac27e1e898911e62e45d2f0f936903478192340d135e84d9c2a526a70896c0e528d135898e12352381a1c2463ae27354f9334adf24052981974b21c645c8c97a470323a26a8d4f8795ec4cd755))))
(br 113
(br 106
(k 7 11 0x47c3ad23173fc7f93b81b4c1962e1064f8d356d1c8ed3e062b53b4adff2d1e627c66c062e56d2b18b3b7fc64a194755d4353cd64454227d8b232d64d5478c93747d2ba88eb11d3891a8ba18eb22d8b0f)
(br 124
(k 6 8 0x1550daa122e75c7c2ac8b8bd0c9d93b81b4c50e062d640a55822076b2d73520743428ff28651d6f2b56cb43065a404b52451b19)
(br 142
(k 5 7 0x11325b3b4ac4d903558b795d549194728f119591345d039d9ac31c96a7e7695b148ba0626e1f43)
(k 7 12 0xf322f0131456a1e80d645688d335162b4c524687b353e992023ccf6404f3468fd1ed3e1fa3f6b6ff61a04335160699a47b9ba46cd2032d4088ba468b31ca3a5b0346ca48c9197f8fd3164643d1722687c8eb218acd3f4ad48c56cb6523f4789fa8d214a1ad70f19a9f24696ab66ab102eb1487887a8eeb78a567a2aa62c8c8fbc5fa22f3718b0f11789a4687a859b11))))
(br 77
(br 137
(k 7 11 0x2564b5fea52528ea344dd3950e525553739e22404918ba043f56215a87a72a51cef39a90f7094b888544b2a5d9d43256a1c363a95222b2888a54a561866a04a573933122c5468328fe428f2a50f248a363ac7)
(br 121
(k 7 10 0x778c9513048ea2e1f4309dc050d739114d61e234b121ad5266a1a76f98cc7c25486dae7e304d327e13582698d584be48ea224a5ab0d3b8529aa46a3b3b45cdc66a1a06186a948ec0484836ca48186b55a60d71d12b11066a06528ea22205ab0d73856be45684d86b56332b)
(k 6 8 0x4d5293e50f2228bccc45e6e8f8ff45d438e8566230f0d5b58d59cbfe56c327615b294748492f86b565625441a02812024edaa7722dfe52c88cae3ed3)))
(br 83
(k 7 12 0x91b147c9ff199586b47d2b55c0c868d64645abf45c5593563223f3b7eaf444d027fa34f611b1921a35cdd16f31038f8b13e4cd10d79a46d58c93726ea3c3444c8cbccee63a071f7e8799ec8b1ad1a1cf290a52f481419172362bac156234d703368ee079b561b2b2ad023cd16d3)
(br 65
(br 117
(k 7 10 0x57c35632a198b2f286264424baa5212d562d1c958aaaf62e87c4c2e8799edaa4248b4c850d45353f44cb157a434a1315021c486bf43ca127f0bd3cb154b370f6142c55e862af5320c2d53e494a85023f45e9e23cb154b1f)
(k 7 11 0x7fc8c22dfed31421ff5b3d8ff3587330c19aa1435aaff45bcc6995b79c7c2f58617ac727cd3358950c588a3b3f2970327c8c9423f5113caf4f7131190a562c8e9e7f81f2a19badc2bd7a2b4564c30d3fdab19798a19fc435aa5ec644f9095e916c5618529aa4b2aa9484b8e955285f303137b5a3a2d73788c4c5ed595f5aa94a231f0cd2b4bd15a5e94b0d4045095786b549635bcda72b))
(br 59
(k 7 11 0x1631914ac52348f9fa468ff44d1f8c86a97a3fd1b1945bcc50c62af54a3d87cc6494a5e91b15439591189bac7988e962509ee263ac48d1d4a61b431aa5ec64589d645a34465aa919034365240e3a889fec595b0c2648d3582f543393d8d50cd4c88d56903435ab2914281be434c746697a6ac46561e63ccd75b4ac3ccd7350d6a5a57114ee3ed3)
(k 6 8 0x58b1cf92324a53526af955c0c738952f632f312f12ba3a97294d606d30bda5911759354748ea5448d1d56af5a713))))))))
(br 86
(br 125
(br 79
(k 6 11 0x1866a8323a9a9f2708f9384aa41cf7384c246abc8e82ea0c817c88120dc2c1039cec5e96323ac8a1ab2f39a9232c48983aa0d5e234e626f534cc8398f434dd663a7920e1fc7ea648dac8817c9c2b5)
(br 99
(k 6 7 0x9a9febb1768708d2de3a474f948a0c10291399063fc6b46a9c1e4848f28d948529e63a204750aa39a35f29b)
(br 94
(k 4 6 0xa1a0ca70e66983ca544396e9123506af)
(br 74
(k 6 9 0x4b48e9e43ca6c868aeaf1065587523a919cd5e34d430f35318d370709b70883294a99be3af711a70936163234d47fbe5768708d4d956244709f2af4188e9fda6b7)
(k 7 10 0x38429da61fd5699294699234bdc210e3fa6ca72de524bc8d25a339eeab106b72529aa5ea781a044c8915590e27f19538a721d364b56e1cc83234b72128396eab0e6545532333f41a9c79a6d0220e2a337558835ba445b90e9b182a9867a88b59fa9cc6f9)))))
(br 105
(k 7 10 0x55a04e129424759558ee8d1c6418831326b5786b38d562ac469ad4f031220d69157af42de1a44c464ac9e5aa8eabcd6354990ee8d20e7f1fe835d8e31ad569511a2b32f2aa96ca5021aaff23af710d7fa3b0711347e6a8e9dd2a9b)
(br 85
(k 7 11 0x3fa643063222f434d4b7aa8692665a23e96ccc95a0e8fd2c2c8d6212918fcdc2dd3548d0cc6f90c348e524d444b8491a5b298188d30cb12464266e96ca42456261cd62e214a8ad450c6b60c6446cb47fa1e2dca7818a8ccd438bd55f2812468c842923371f3191f270ad6a2465237b8bb11a8ead41a63a859689590d34c74d53ca543562e276a1aaa817c8b58e87f204c19a9352c6469f)
(br 90
(k 6 7 0xa795be42466b4fb8c358f90d6e19592b4fb0c7c846a3a9915546be55ecb0917c9c20fe7ca551a1fc3fa5532bb)
(br 70
(k 6 10 0x2bc45eb219689d554347e6a7917a404b19a955545f29118620dd66587910263a147ca4536136c70f33c8799bd22775dc3c38cd60eaaf29dd62064f9134568686abd9606b3ca557723)
(k 7 12 0x30ccb0febb1620ff61a04b19a8e344c34963438ea6c176e13e68612351075cdd2b7cc247c9c2c1aa8cb0e3a991da1a269b26a47dc20def9a1aee5a4745d98e4f89f3f886a871d4dd64a1a3f353c8cb09f3e59640cf3958a7899ac619960eac12edc2136af2edaa2444f9d479923019a875b344f936c12ec5da45f3430f214379abcbb6a9c30d04c8c124502f975a06304bb6187cb04af79c7e3283))))))
(br 97
(br 77
(br 66
(k 6 10 0x3b98e831f32b0eebb18e7b9134352b21af33bcdcab0a593d8e1e50f0f25610e8b879173de3af111f4dd43798a1c747b89821e1b3f25288a3a794b656e7)
(br 60
(k 7 11 0x588ea40a2c8e887b04fd708a5c3e229511345eb28888bc467a22f594a65a18b371a71318e3b91173cac738b187d0e3a20e8fb4dfaa525a558ff3f63241c89a0e3f63e9569b544ade2474878791939c8fa870f5d9010eed569935385291fe2ec758e8d)
(k 6 10 0x951560994a94b2d699421eef139c4acbe70cb40ee8d4ab4d766d15644d2b739a62ac95b4e5a1a6a5789fc256323ccff45d0f4688d1ee6d5088bb8c83cade23dc2348779caca3c1da68b)))
(br 79
(k 7 11 0x5e9821eec51e2bd295168312aab1761c4c545a848e95b8ba464d44d5371fb2335a2caa2466b21e44d0791aecda8d081385821c4fd528e341c839c659d5c70cadaa32c919acb34683886b63d644d5e291a1f115e9e491a26247075d9072cce355841c749bbce56b5)
(br 85
(k 7 11 0x13246b2c47d2b35942f912d3f50d5a9421facb20d4a10194ad43599c7f46a043dcfe0837e88370a643fa356ab30d33f54a4687bcdd0741846a85c62867ea948d59a2c5a8e142935444e13c90d3f4e32cd161a66d088c7ce6b51a6791432662e1fb0d2474383a2cbe4dcf7079709237e88ead47969c1cde95)
(br 80
(k 7 13 0x1ed0a8d16a0f72da151a435191f220ef94ab4c4a98e8d5da0c2f626226b5214d62f4f60ceb50d68517a7995a1c315aa52888b143150ad51a6a586852b4c9a8494454ac5368791374187fa2f3748d0f71a0e7121e2471741b146a8571de5620e0ed35e87fa2e834acf3106214be1b458a14eea512383aec25679cdc95977234283fcee6b36ca51a8b)
(br 82
(k 6 11 0x1ee4351f9691f699b4c11a6794aa0c4690643d133fa562340867746ad596b3106628b320c33b2c378f72f858a14ee33c8d1a50c771ee3f61a62a0ca7a0e95acde24ac83a0da68b)
(k 7 11 0x17648d168d119418f741c3cb1d1a0f6790f68573845e96834ac41cf741b2c7c8fd889c27b5aacc59842acde26985ec64f13f44be5a7ea150626e17e1e1dc5f12455166468b1233b80da5913449919dd16b34683fa541dc86a0652888a3cb5f2871ee1752b3389590f8999cf647446c04218cf2b3bacd6a99))))))
(br 64
(br 70
(br 72
(br 106
(k 4 7 0x3ad06e70f6d31c69f226799a69b0d6a7)
(k 7 13 0x1230ee41af422c6b26ec229c59a26799f69b136539f6598d6ab429071a7032f469b36721e6819ac55d0d1f0e752e02a1accfb7eca4358d33ed164d89b3d88fc0445c0c45c1d0f2f4cd9c89fa129b2acaf42859c650f3ec50d13759967d9662970179b9e4a28659c8c47dd665923599e6e710344e02d31d633bedfb351ce69a1e3ec739f75116671a07554283cdcf0128e9f9ce7dd164af9))
(br 79
(k 6 9 0xf935457916fd0fb48cd61064d93c629755e6d26a3f5c226c8b6a9e4708fb27f25175f2b518a7c8e7405aacd)
(br 121
(k 7 10 0x2dc16c7b4287b3c8c729516b31623559a3ed2aaf15e1e46734cd62bd4b10ad521e4a4f94d5f6673d8851e457a0dd626e7dce46ac34b0aab2345a9c699f62bdce1b48510acd7c8879a67729c6695ee79a91906d53b4c80b9daa9b)
(br 128
(k 7 11 0x3ace334c398fe1aa8b21e738be85509134ac8796acb21e8b52acc34d9a4aabc898af959c6699d652d3743cd345a9c7e86d1e55e668e344ce743d0a69a6c8b819dfa791d671a06859a86999b392da96a148f966fd949f2ab)
(br 135
(k 6 11 0x79156b513650cb3555517ca6a544599564ed4345937150e6b1aca1445eb2709519ac94ac9c29ace41ec8b5994ed5)
(k 7 12 0x3e5164dbec9cc8c7cbad2d116578f22ad6a12345a943d916af2ac83a269b42d645787962b54578d353891b8529558719a6b72bc22c6b7d9a6a7162709f21ac7f8be35dd53994aae566702adfa4f458894a48a9133923f475786b1565387d9d6a721ac502f949557ca24ba3e421a84a71121caac9eaf3684589490d5ea11f689a6c166fd94aad9a2bc33a9c7c81748eaf3dc6794aad6a83))))))
(br 102
(br 80
(k 7 13 0x1374051541bcc3150679bec4f9233ed5ee32cc799f69b0da45b4c1ed113550618a831ed3e1aa889fcd35989bc45174dc4c3150655813e7f216a3133cd3626da6e70f3246e3578831fd561fd661fcb3132af698e344d2d34ce73cd3729)
(br 90
(k 5 7 0x1ec42be47c87d8d6d34cabc3ec7ca22d3488d34caac799f29f)
(k 7 11 0x9f1f29b13213579be536fb094a6b130e644d5ef34db9c3e435abd3221ef9226d54db4c15f2345d6234cfb7c8fb73aac3ec355a6b34a8588c134df2915591743c44d6525f556ab4c3cca1d55f2fb1d62be26699e6e74d8889f2ab156759e6e74f9944d44c936f97d89b7384ad5ed51aa9b12b3edf25791343d3699699351824cbe44cca5572d)))
(br 94
(k 7 12 0x22c4595f19032a948c8eb3f4caa74582dd3241d549796ef357bec1e6992555ee7099255660d72b3cc9557b4c6981adaad3578699ceb312f419a63edceaf8ca4403d8ced569a556639c88bec3a8c51adaad31a67d9ce4aceb0d6d36aa555e21e8b539e4354671fd66638d335494962354f2551a6539b516a1)
(br 126
(br 90
(k 6 9 0x979ce254f6991e6a51f671879beccb4a87dc4522af0e7358f624497bcdf6a70f620329a9869c05ceab1f63edc244cf33ee229f)
(k 7 12 0x26c919fe8b94e8b0f21c6459e555419114888b276e10f3114f894a6a65136790f295295e6fb1068f89ba1848a6c63a0df627d962444e65e9dbec9dc8d6612aaf29ca59199dacc57a6de6e713e4d5223ed4a25250cb373c050aab12241d0380955888809e7354a833ce429cf2f3528af12ab310745a9c489e680a6daad3))
(br 134
(br 106
(k 6 9 0x3fd2308bac947a8bce328302d87957cad6626de6246af75b9c62889a6cb32a2f342a845092a20ca129d164e497cac97bcd36d3)
(k 7 12 0xd325e739a6f348c2844db9cab4296a272a11421a6a19c9e4a50a19c932b5418d31f6142a1a6dce851a6b579ca43c88328e91a5f0f27d820f2fb22665b9c87aad0ae108b34c39e5679a154244cf348c9f93f70aa2fb0cb2acb326ceb959e6e706dacb4cf231452942d327c53bcd6b11))
(br 150
(br 79
(k 6 8 0x4d98aa5132315833505d5abe4759c6598eb3f86d6291339d36d510f7d8cb4acfb818659f6c12d626e1)
(k 7 11 0x1b45d15e458e344d36d5136739563045991620e6d4db55a614a691ec83b9c5abe4578e334d36d541d1c295ce226e7708ff0835788b59c8daa2bc5aacc9928473a0eab20e9b7ccaca99ce13640cb322681b8d4255a1489a06166b569a66521ce55a14284bab57cc0420c458f941bed6e3546aa943e4d53f8f69511699598e12c432cb342be459b9d564d4899a6e114342be5370f))
(k 7 11 0x39c39e6a1964db9cfb7cd5473a84699ce45ce7508fb39cd3538e74d8e74f8e727dc2c50b34c8f9539613cd3eb50e7284b534c9e3ecb5438599f68b26c4aeb2d3304f2a50f222679a6cb373853937011664d9e42655e4ad4e47d134dd55a6d5)))))))
(br 163
(br 89
(br 70
(br 150
(k 6 10 0x1071c32321ee30fe45c0c4f22e839079190f71d5c718b7819ec879ee5ba0ed31aa709078e9f32b2763e656ff)
(k 7 11 0xf709b52da7072770f11fa5a569dc0c53e068687383c8c3e6322d217eeb2b41dce43439c1e460fe39b2cbb07326eb2790be8b87d0c9a8d339e527c8f94a59a39cd38ec0478903a5845aa3434961e1c33d91c5c3f86b1ce556470d3692312b86b9d0a2464721e91c1c4d9564f8de3db9cf24fc91ca59ad5))
(br 105
(k 7 11 0x20ef112d339b46a9e516a50693699a1f2889ab2b418bd0bd34a9516a114e2f52d52a24969595e90753c959763a4945d7c9254f51d708a7a571d0d32d0f697b34156671ee3a5e9e5aa9505a99cf619cb77c8cd3e51d3a8795ea447088b1ee5e404d59e8adcbe5a0b719d166d24453d073d92b41ad63a0a7cbcce8b2457a99)
(br 145
(k 6 10 0x5f1ee7310dada9e4a51da1c9c295e2244529fd4225a7bc74d55592753d16b70915394a2453e2d532c51ce264af22eca5890d335ab1908b52858a2cb54c8b1474d5116af2d52ae1)
(k 7 13 0x70cf4488d27cb3483c744ad3b529fe4d81ee06855b8c53856a2d46a9e4e155cb41ff2b40dc22643cb565a1e6d5868d56688b19a3c8f948a0d7b1911147656445c6f1111448b54c92222c45a5aab2d49a136852d450e0679a2d4a1fcf35d871c742a98a3fb55113cc3c10a488f30fa192d4751116a3c8c526d0b0d15f079583da7a5ec9c5ec6457a6de6e7))))
(br 113
(br 99
(k 5 6 0x2845888d7cc648ba22f109b8ba3f37116475370f)
(k 7 12 0x69abc6a9321063599cb746aac94a3aa712d4dd4211aa75a89b06b5794f0369be41e4319fa468ff6999d560c67e91aab156d30d33599687578f1284889faab07b81b4d6e95156264d52c491a34a13384d51187a6d0e334878ff66a468d53a2c6987b50848d0f46516a1538354f941c64f1035c0e56d357af411d55a44b51e62e3f50991884a228ea44b523a9a89b889e61e9f))
(br 101
(k 7 12 0x2868d58a544392345a942d5f2589233e491c0d1a12346a2d321537093250d62f12d4a186f86a352aaf11746a1e255ce9b14a2bc3599d1a22e7311a58a3aaf1c2358e11231da199d2aab11708f0fa191725b0720ee79988b9f31943e060fd3151a8b1163cac6469f)
(br 77
(k 7 11 0x1190c686aa6e720e8cccc31dce50e1eeb0d5236322548b878509748d15ecd12b57a55cef30355324693e6e958a18396538418b1d95bdca725a0f31d0ca968f2d52358a50c1d1627a96c1c3ce566b20e73c7d2ad3)
(br 83
(k 7 11 0x9f08c9c32b91a1e4d5290d686c74e155c0c1f33d2350d2f65611a6d31c3caf4f621a8326e91a1a8d17a46a8516f30e718e5ebc45e9e4e61e6e71e4f1284f643c3f66f2345848d9a5e9f32723efd1cec54185e98e7b1e64ae468b2527c895c8e2a63a0d1aeb256234d61adf23548d101354cd46a843a8d50f31d52883d64d546b1516d3)
(k 7 13 0x1a6af06781aac698c7798af31dd62dc57b4c468f95b87c9aaa157bcc7389f63bac34c8d4a9323fc95528e731d4205f4ab9e1abb1ee7f8579fe672de06ab9581aa915e92ad305e9f319798f175abc69aec3552916ee181aae3e830a1418819eda605f45d0cfd1160f28b86b8445b4ca78e62355e435c243d2323a2548b6acb4bf03558e7041cd47ed665b3305fa190d1165f7ec8c458a14ab4d7707))))))
(br 53
(br 145
(br 79
(br 88
(k 5 8 0x11230abc7f0bd50a2c788fd73956910715e9e450956cd)
(k 7 12 0x3ac4dd163cd64899d644eb3391f6244af89a07710673aee309050dc4eb48916f329e26efd89a8649c45bf4b508ba1a35e71d26ea7909ad9554f4aacdc84d3dfa19a994258b1111a15ba2a6e24461156869edf4465e64ee13654c8a1888a11e481a268d106508f2f3acb54244a11e57a565aa3349eab6390fd4599a3cd651a1c6fd0cd2451a50c4c9bbed3335))
(br 83
(k 6 9 0x264a7a34235a6772f45e9aa354b142879a3a854c91a1a6889d4992c48d48acc384bd97a3a285aa1e679285622b6a799c9fbac79b551a8b)
(br 85
(k 5 7 0x53cada862648ba348ba44bea7acc889624adaa50d4f4de3a95)
(br 80
(k 6 11 0x751ce990ee45b54b10b14fd2a5eadc4bc8b96e8d16ed539d0656c7722de61d4cd25e73af4d509189a367239c2c4d542ade56b308b4c899739621f6a7a2c4d55942acd1abb)
(br 76
(k 7 10 0x21c7f11a8b071a457a4a8e334cee3dc3ee7e7e976f145abc1fa8e91ae334d2a34c833cd7a11af334ca7bed16b70e749c48976491d439e5a50c7ed6dee5f2dd0611a851ce6991a9127671ad4ee3f48ebc44beb63552baba9ed32b62aeff3b9173dcbea7a3516b3)
(k 6 9 0x3543f516b123a6a8fb73962bd08d5d81e5ab3917a708ab9bdaa58caca7a1a7d8e72de871d5792b16a3396f5b14bb08bba18f31ef39ad91c958f7a19273dd17ad97c7391d5bd3d6695))))))
(br 121
(br 105
(k 5 10 0x1f68f88795942b723e0f91f299234d5ad9de6e4755926e7390ed595a6c22daa4d51aa7)
(br 115
(k 6 9 0xdb3546889d2d2a1bd114cacc429224d51aa71599d860c4e6a44d2b88a7c435119f89bc4e121bd35444f29b)
(k 7 11 0x2f4b713f434ee9b31c44e6a2447988a7c49c9b88a2c7c92f3f5aa24450c9a9fe5bcdd068b5e88b1b45e9f2911e52f0da26f09488f33546c644c8b327ca78e94b46437a35f213b4fbf622b51594d47e8bda8c453e254b3a2c9a89aa3488ad67e9f4382f51622d1aa126a445359ba7d8e1cc9da2c11aff45d2d4e304a5a143fd3b9ba2d6efb)))
(br 105
(br 149
(k 6 11 0x1132730d73d644c91ab717a4c85b9330119d1a7c8a7bdd376adac9faaf1d0af26c4c92eb21fc8712aaf5bcbc4f497d2cce3346d17475266b2284995e9ab11)
(k 7 13 0x2223563a1de03377fd2c12b394765e17a45c451d4b66efb0246aaaf296a797c0c27b5b0b34697b6116648a036b0b74699a2457b3994848a64708bb4e5327b14e5da3450895234799c895809225db542f495b5b9e6a1421ce7548932b32f62253c4dcfc468752dd322f5224ad2e3b13))
(br 129
(k 7 9 0x564ff2024fcd420e2e1233b7f88091f48a34a7a868fa0e6b1911a7084193f2d7c93b2569d9975f15e53d2eb2b50ff5392b7b94b233438baac4c93e14ef915620c9153ca4a1c74ba31c52d5597a9e6afb)
(br 137
(br 115
(k 7 9 0x88a6a9f0915e94e24f114d53eeb046cd51148b2c2bd012232b2228ea452a444cd222914f8c54758e9b11da5a761234b1c33bb5850ca4a1c745a90b3bac8792144251a5ea466a122629c34f27a8ed2e22b3)
(k 7 9 0x6ac5c3699a5ecd42ec918b8bb245fe1e48ba466a8d17a20cbb9a89120e2e3545dcd48088d5dca65a31c336229f17a6393ee317a63a2eeb9ba842ee761669994859a65598e8599767b0b34cc749f88ad44888d26d8e19a9512963a367231d760bd9f8bd5666e9dc453e15e7b96e9508d4db1c4b5599ba869da7e3afb))
(k 7 11 0x3dc27c7caae2ecb0af8fbac9785bcbd157c85ba34bd116959770d94a6a544b716f158ebec738ab7f82f49aa36322549f2649173c5e862a296a350d4441362650b5973bdc96bfe56b30913c5372ae2e4749f0b38093f1922ef125a8fa2eab077808889e53f379d847e325bbe511156ff9589f1114f95c4ad5e4fa1c8e92b4ee22c723a2f49595addf6e3))))))
(br 174
(br 80
(br 136
(k 6 11 0x12320df6599c62ccbb899fc4ad0620cbb8991348d6656d2371c9c3ccfb419663ee26b71664ce1a15e7b9d4da1e6e766a6c2cc8b86867564da6687b2dd7a334599e45ea4487a2daad3)
(br 124
(k 4 6 0x1433ec419664dbccd309b34cbabb)
(k 7 14 0x9f39c8aa866998ab29ce4fc8c8791350d374fc5c599e622da72f10a214ba48d9ab115945d234196648cb7565a61a73b16671c5c9c8714e6b213ec552c8d16bd226879a61a65993713738d33cc69c0c71c3e5e404628ba66dc62e0f795c0c539662148b1e6570d0eb4187959c4e46d50f2429593689f2cccd6a8d314a8b5e90f40c598f645d371322ebb4c8852f487b356335)))
(br 82
(br 31
(br 60
(k 6 8 0x3f87d9fd2abb12aab1f65d9969f1274dd062b2d35399631c2fbdc2fa9df68b19639cc77d865c3cfba18c718f0f39e2629d0f39de622da69b)
(k 7 12 0xbb22ce11434dd1629c60cdcf741bec305063f8b342b9c2ccfb4592aab34c6288322dc239ca8a6a40cbb3edc2831c2ab4288b13747c9e831f61cf2b475a69560cb41fcda12a4fa0d82651664b4f75d8a1bac248d21bd62fb26f23166a1bdd160d28b69bc434d66176f74493eb5))
(k 7 12 0x10922c2c516609eefb10a60b9c4a916ab34c62976354996988b2edc22ac22df6b1136419567db850a2ac2ec9b4a8fb45b4d832d11621cda39c45b4cfb609943fca1bdd76092589ee53e46fb24695a76b30b187a2e3edef434587d9fc7f9ee8b69bc40f741acd32438f734d12b5))
(br 76
(br 90
(k 6 9 0x2568fb4ce31f2cb0834aaac4aaec419c69f23a476b2384d3889fe474e14a87723a837b845cce17dee8318a709dcbab3)
(br 120
(k 6 7 0x3f50d16e7eacc9196648dc6af1668fb4c1cd365990669aec2bdc615f1f6987b10669a448ba2d66bd)
(k 7 12 0x116599aa3e59aab1f22cc9b57b9c8e9aa2457a25ef966b4c4891f26a7ca3b43122b33f5562ccfd2229b315ce22c6d080b54dac11aa91699940ee9b2dce14299a22e7ba6cb738556136385666f19659c8dce1dc4a8f745a6c384dab369cb41a6e1368e76088b628b3256d31068b10669a457a23e62b4c9a962ab0ea62a0d9b19)))
(br 74
(br 88
(k 6 10 0x11112357b8c57b2c3facc9a9fe91aec2453659b9c5d95e4883dcfe5bc750afb13621ecb1fae378845bc5663f48523a917d9bc3ecb3458f1475224752d428bb11948acc9bbedfaab)
(br 112
(k 6 9 0x1a69b32c214794d95627cab65d0c1373cc4d3627d9650d570d23248c7bcade2445231ab2b0eb393c8ab1fe7b5aacc27d8230632134fd16ed32bde20b242aac9f5a8739eeab2229f182889d4f2fb)
(k 7 11 0x50de3391f6c104fbedfa2147f9e445a86f14d8ab2cda61f655a1445bc56e691f647c458e72dd06fb5788cb34791a6910d2f159af42bc57bacbb1d61e5e61bd594d6269b15e5dacdce21a8fa6c368f2b36988ea2e91994739772d0e7ac9e556d521e296b37384fccd4b7d88fc3c559964d966e709b3a97afb3c8b312b55996598fb7e9a56a0af8f84db1cb77db8c7b97a34acde311)))
(br 72
(k 7 11 0x5c41fe39e3278dc55ebd09b739566984f936e7136d32ac7a2ace718a8fb4ee2d5069aad662d53e2ccea1ce9f6a83cb4cf11e27da7d7b110d5559a6174739f669b34ca336323345d5abe46a9191944445f5e9e5f63f43b966bd7881dd7acb17ab326dce2cc71936d523245b3556b1)
(br 79
(k 6 9 0xf1156cd0e74d96607145becb35e9113856a791f22273b0c12ea0cab1f679ac86299a2ac797eac6463ee2289)
(k 7 12 0xab038d54657da1434a22708fb246c55890f3ed7a7912b43cb5889c2335f21663f516fb0fd45aacb58e87fa46cd15e458cd41bec57b9c888b32569bbeeb2795ea243c5160fb43d8a8b3c887b847e9831d3351244c969d4639ec2ce2279096a86b734a227092d195f2fb1596a879975f2708f39a91352d2b88b9c6691d59aad0a9b)))))))
(br 79
(k 7 12 0x1170f241af446906d5106879ce7dbe440cf343cfb979438b92d1667db9c791567dbf677590b3116a122e89a0e3278871a87175584d95575c4dce2a6e31d69dc4c398f2559d645d0e1e15b15f331fb511ca34bd7dcd429f131973373a1e4bc7ececa8ccdf7110ee849098893d5943cd65aa112af1fc2ae7a911f683a2d6215b55c1c8bb8c1e556b33ee6b23)
(br 77
(k 7 10 0x628ba669179aa643d8f33488b4c90d334eb111114592d3f52a66ac4699ce508284ba85968a1bac8794341bec83b4c5b9cef366be420e321ee99245a610ab373b54809e621f17ac92f45cf323269bfdaa34c698b741df68b11350d0695b1e523cd010f6911ce8b9bca5a669dbfc79addf222cc728631e268ba4445ce471a27011f2639170f1a68794e73bce6a8d)
(br 85
(k 7 10 0x1f68b26ab3103599321168d949c245ccd7ca0c4887ba34d5418d55989eb85114a8fb20f2345ce49486ac1e462c4f97f8d3254719a66aa2e232b0e6419f206f42be43cb556626a46934889e469b9d2a2cca1a7a2bb8cadab30729c70a2215ca8ab3076a9e5170f)
(br 83
(k 7 10 0x89244a5a768d1224d51ad307dc4512731c24acfbac8fb5b92b3ac5ebecb79492b266fb7f85e9593ad1afb9aa0c7e99a2ccbd4c879c7c5e93563bec6aab2b3469ec4edfe38de2235a62f49aa361e4ac5bcbc7e8e146cedf68b)
(br 87
(k 7 9 0x207294682ea35f2830e33cd233ed1a8b16665873accf6284f10ea79c8c3a9e6fb45a6439837c04f3458f9272bd1123f4728d41a547887b355a6264b1355fa16c3b9ec7ca0c3d9f2b31178c9077d841cbeb191a2d1a0b3788f77da2c3ecbe34cee7b22e3ed2b738f125efb5ba0d7a91)
(k 7 10 0xe32869dbec71a84459f61037da0c8b4c84a5f68350adc27a5d3d9c222c459bd6206737a2c7b0f19ca0d7a1cc79256809fccb10f968f9809ec3c8f37ea2d1a234247132d9f67f2563e5f68322d424d47cad47ca6a9106739e769a9fe7b1fe329a6468919e287c9d17378f31e68d0fb799bc97a2e9195b54dfe837ea2d32b3)))))))))))))
(br 124
(br 102
(br 105
(k 7 10 0x20c8ca2ab30b38c8c126a2ce8f1995c0c0d647c543591e5ac442896b0d95bcc9383296b1103f96b51515030d95c1c4d6a2266a8cae221554189779ccc2dc81608b588cae2a25e584539d667472a210e9ba3cac51e66918cbec20c9d7d90d55839a6afb1dd4e4b52b26a8c87796934409013bd5495b9d362570144448d55670f)
(br 125
(br 140
(k 6 9 0x115958831ce1f4314795a5a87acc4b68e51e6b030b1306b218eb113a919aa221695853a972c2a71226092a1c4c113a60aa291318489ec8d63a6e8f33)
(k 7 10 0x42d44a396ec1051a88244a246c0c318ab1aa8d81d463f350850ff3520e9ba88c11d6638c783d463e166b1136c187cb4a292b2d6a23cc9fa466b110f32cd37a8848983552c28d27e4e9834399860d351111a16f4f488fe097a398dd65ad465650c565365bb0456d465b15))
(br 121
(k 4 5 0x4448491f49e22e711f4196647d370f)
(k 7 10 0x20c2065aab0a8a065ab50aa555030f16628e7f96f2b41a1e4b5195a89ea6b0f0ad2b2a8a060e5bcb48b93b5396f1955c0c43c8ca1b3321a87a0e6e10196c5481c6412e205ce3bcb5370fa190322c4b9ce9b26a2d62a1ac8f8c88f888c12051186a0e5629c51d0f406869710347aac39d474050f39856cb44895b1999a6c4652e4d5192354e39c6f1ce8c98d3618d0355a0e3eeb))))
(br 88
(br 132
(k 7 10 0x38c75ab427dc631ceb79a8459a564f97640ce34b88d0d647a3ead55cb4619277989ea5a9acad670f26a4dd1f7592779b9c4ae2a2de4a15a7f15ac71364696e9106b46976eb94887a7495bae6a1035351cb74d65afb)
(br 78
(br 125
(k 6 9 0x1432c34707fa3ca4878eb94a2243cc75bc99a1f438e91f28f2b0e7378a89db1d0f25e9dbac8887b26c888e2bba3cce3351119ae9152671941c39c3ed243c5da1e8509739ab6a32d)
(k 7 10 0x38cf31664d8eb9591718f075d895c0ceb23e8bb8d2f2d1e65d8e326cb3489d64acf308f639d6bb508e326c799c6c70f34ad1eeb4bc6430cf34d96626c1dd1ab35dc3c4b51e5983fcac79c3d3623e959dc87a6c1bc7787acd764ad1126dd6e7))
(k 7 12 0x55bfcfb0ab12ec726aeb81c7c545f61fd1f55c1c2ecfe38e4e5b88faeccb70c5c285763b99611c737d87f1768d2dd670f1ce4ccf340e323cc4d51ab387a443fd96235d61765992e20675a3ccb2cd568596829c2dde69b32cb34695a918c8cb03f8de8d59aee1e2f45e95a5342495b5146a44a195a54459ade5a555612be22d3fa1d648ea5b5146a15f715)))
(br 74
(br 150
(br 96
(k 7 12 0x15b52cbb1598fbaccb073a3bec4ad0338d2e20ebb32c8bbadce38ceb32d6a39df6631d6718ff41d0f6590f39d8639ca15d9fc8f89d10ebb878a3ab2a8c1df632c8fb8cfb4ba6c23f4f7188eb8c630c6837dadc71a0614286cac9b8788b186a3aec86a6e0e41c9723a87addf6d3)
(k 7 12 0x8f2ecbab50832ecba853540fead5a8ad43d0a810858aa2e8791743c7da2e30cd347986e22d49d0e334cc3368d35a8b775cfc41a066188acada675a3f021f62161e8b8a3b4e0f691322e87f20ed3b898576a10eb379fe38d0334ceb308ff2cc83b4ce30b7b4c0c699770f14387a3eeb42859c3d1914781a0f6905d428e323eeb56d456b01))
(br 138
(k 7 12 0x12b2a22d5fecb1512bcb5b38b58f942e3101b0aa2eb0a2bce8e256eb182f3a68b5284c11025bc0c9da671fac8eb060d3502f397c64658c33cc708c1a1b2c808b588acc9a18359276a1a57515dc3c4bc5bcae060de4096f2b7992b2ce1ed328e60a224469a28e9721c48adcbb4fd37a8911222971428891d60d1c51d4f95adeb2fb)
(br 96
(br 140
(k 7 10 0x13b4cc87a7e1cf1d99d644061e93d3443e9a40c9bc3c28efb8ecceb240c50a1a4ec3e6b6924e8b8a1879f61c6a123ca3bed3a86d149391f3ee7e23c619365dc7c2e8eafb4e8cb08f39d02eb40c40bed5a11f9f9ce5d1ce7d9a6758e8fb34e1b51)
(k 7 10 0x86bac799c6659d6187251871da5ad44cd7641e3a1e72b86b4c4960e8b93549e22177278eb9c516222764a5442ece7a8cce3afb03d9370da2a6a2d34d51469cf49a3acd313d4d656c3286cb7389389b9e9439aa0c47e6a651f686b4c1a65d9e83bcad1f9aa85770f))
(br 90
(k 6 13 0x1272b31d22eacc944e9478389d536328891186d141234d1da0839593e8798447a7e91a6974558cb3ed02ad8c8719a619cd35dc9c7d91e5dccc6991f5dcfe3a3ac8eccc2cd7675c9c659767d9fe2351)
(k 7 10 0xbb87cd48393373873ccdf626c69a86bb87c747dc4451ceaba8ba48887946231923245d0f465c245d1922e86a332b20e8ba32bb43d42464fb2862245c2849d9ac3c5092f7dc44879e6496062f56651df6125a3a74379e6bdb3c652345)))))
(br 67
(br 125
(k 7 13 0x41c4dc3c444da0f52d28450a350b15070ccd5e1772b4cea24667e233334ada634ce196ad48ca1e889251255868ea8c6499aa3114e82746734e8e7f8af34d031923269c456a18e106319a74728eff10656a056b1941e5a2232b2071f4b6134b11121e8ca23514e8a8c650d4456a2d51914770c350f9695114e4da06245062352d69d1cf343e132f)
(br 135
(k 6 10 0x3ccc334c618c38f83d916f334d4e4acf3256d34dd5447cf64d84e9372b6184dcada6e7159698ad3b8ad0234e199d663e26ae1a1a75064cc5453a849831f16739d872b182384c1accb536bb)
(k 7 11 0x3ce4f111fe838e352c3f96a4bcac5ab2e072d13a489fe2229d30452cbb5a93b270812b49d9584ed648197c55e63044b9069d2d420e568f9974b81c6496a664ce0e435960c1274bb99c1d8624f11425e6e713340d4e40dc613a5ac44b491a4e96b1527b092b30d09d8c8b751e2b03958435773313a4d828a5a9b479454252d5095986cae0ed3)))
(br 151
(br 53
(k 7 10 0x8690370aa280cb440c50bae5a286eb0834592ef38c8a73cda715111465d6455197992d7d8d381b04819ce7d92b15195beda626ce7136d310248a349e875a36529aa85e70912d34d321a6811a6464d340a448c9c269a655e11aeb11a70c0cf34b90321a4551ad3539033ac9f91996aa2fb3cd3eb5)
(br 132
(k 6 8 0x9b5089b8fbac40d2e73b2c73894a0c9b50bcc9594e43d36d3094a0c9b50887cb58288879a744ad2e4f99487a36a2fb)
(br 150
(k 6 10 0x15527c6143c2ce066584b937474750f7db845092e4d8a1598cb27c50acd6b0113627d6a3ed0f4ed4434c4f96e837d9c627c9765838ceb41c5cfb1f669c3d36c1)
(k 7 11 0x39cd33ed0f1f71121a878fb888e726a8e92b88bec4ad670f09f14e4b9d6637d84da570f59c66a29d23234e221672943d11a287b0f61ed3aaf29c6588898df6465e6971d6445f69fa8ad487a6a3ece734c972d4aa96b518ea1a136fb38cd38894d2755d07da0d3a1ec2ddf66327d2240d4632c1))))
(k 6 10 0x84b8c6191522e75c25c61d70979a84456567f8aba8f2b81b4c3acf384b9c2069917501384da12b86bfd1740c9396eeb1d7014290347d832d))))))
(br 134
(br 120
(br 123
(k 5 10 0x59d36571709f45e671101d48d296a28303fd450a4dacc4feb2d395861a6cfb32e671d)
(br 151
(k 6 10 0x26ca2a2e17e1f2b11f95b4c0969703b91743aca6a9b0f29f87b2c4f9334d843d3d3713aa728e4392e5ba543f5554eaf50654d4317a53a568ec8d164e52b475a6fb)
(br 158
(k 6 10 0x1274ac3f53375836966619a6e73ae57110a1b2e1f1d17643d964ac73aee868892b32c4caec5791669a5b071fa4388d3f4f30fac84a8f2bd14e5bc45d723)
(k 7 10 0x3ec8fa232b25669827e8e8b7d9962949aa7d7723075c5c6590f4add669b9e6a0ea3ed3f33888a1b2ca18c725e66fb8e857c744463e26a83107378bbac21e69cde3afb0eb214998ba3a19675a75512a2b388cac879762ed1d27cc221f1d38475af53a0bbaba65113a84ccac9f8ac8eb295))))
(br 136
(br 90
(k 7 11 0x4ccf71176583db4e262accb91917959332149ba56c77d87b232c375a0c5092a1fa69a0c7f246875288ca5532bb266918c5466563ac95a66fb63a7c4ac4acf73719a43bee724ce32335a61a61673f73c7d230c7254f64fcdc5352a4fccdfaf3)
(br 126
(k 7 11 0x9bd448fa4648d0e3ee5e3ec5450a4eb4e27550fb978fb7b99a5452a4e8a893a66ccd3e5d899a55e7191d689855d564625f39247477d8eb44d2326645aa2fb4f91926e26e3ed324699bec12a7b13faca6c53bae3e91b9de679)
(br 102
(k 7 13 0x1232a2fb34c9184dbcc26e7e9cbadce4e5517d8979ce6acacf3699e426e26918d5698a8bec948d33ece7a8cac23e89a56eb739331cf2b2667b6989d25e63b15f7394184dc4c93bad234f89b8314da639d72b73ce43d9361eda73379a84919a618f3913a544eb337d899ce4998aeab33f41cadd719)
(k 7 13 0x24e28e79a54f78c9133eceb2ed421a71323333095a5513739137dbaea208b3db0c25de719176598c76186d0f32b79826c7b509b44d9fcc789b9c25f2bab92f20f2b3f87799b4c26cda9998e44c4dcbedefb9ca749989c93e9b89939798ab143333ac3acbb50d1646267133dc2aa9b9ccbdf62952f13997a676f06d5293a510979fe7299b55a63ec99bcc4cdf72f1174749f99bde32c1))))
(br 112
(br 172
(br 126
(k 6 9 0x10669a1f030ad94bec4f9514bdf62ed2f69a1f1311a4092a2547914e8d45845a3485276aa3eccb2acd3568ab32e1e21d7723)
(k 7 12 0x12b46495c8c0f634d3665a54958bb91a1e8b0f196197034392b2ec7f31c3b9329bc3e2632c87bec9192b819234ad0f7da1c2b52b2ec6db4a1e63c4d0a1970325e51e1efb18e5da1e43cf71310f31d0a55dab2b3ccb489a320a72de572f69834e561e59689cbe1e1968325e45d1a61cac45956255970f2ee4715))
(k 7 12 0x4d8fd6191d4d5970f34c4ce3afb099c5e5a22e8e9753a23ad360827d965dc5dfb3d0bb96899cb62e21e9d0831e61e69b0417683879f61ecc3698f2fd9a9433ecd32869d8ec4c4dd8e998d32565dc4e2a1aa79065c0cfbaacbc3f98f131aa89aec34e26ad969034bcad0a527646bb7eca426cfb56a2a30cd33ed824cca3a1efb1a715061c3d96699337db065f19))
(br 96
(br 140
(k 6 8 0x798c587cbc7fa4697875b366a991ef1d0eb4f976798d30819cbcc9993229d025bbee5e1a73513e895459ad5)
(k 7 12 0x75bcc898a9c4d2f13a62a648984dc4cc262a061e25e66a5a8169cd4629a6a3a6a34cfb19a89c3dfe4b445c3c40b4c629365bbee5ed525e1e461cbe1eed113878956985bbddf61e68189b89c3c52b4c52becf232c52bed6b1d11748d2f5289694269cbc4b94269c4c8792f3364696a648999a819a850a5f2325e1434589c3dda0d38999b3519a97cb5ab09))
(br 80
(br 148
(br 93
(k 5 6 0x256e725b2314ad30ee1f68d63c4c4e4da2656af7)
(br 121
(k 6 9 0x18f3925e89c545291a4292f44cda4bc8d6392b44dd7090813d881264d630cd331d0eb507b354408dae74d884a1539355a6cd)
(br 65
(br 156
(k 6 10 0x4e9dcc74dc4c66a26eb18e8191375cb46197b1fcc78991375b9c294d53c8bd206662948d3f8a55ab4c4dd4f899337b84d96e6d2d65efb)
(k 7 12 0x25a8aa126698655c8ca1c0c3559aeb212968969b4b54ccf64ccc74d95175c4c7b8eb6686acb4f20eb5acf4f71d6cdb490325efb206eb848355d6cd1f6f7a8d1c34c995456a0e775a049926675b559a17a3698e712267b94a852662a0da638c09b49d3893251247173ae132b))
(k 6 9 0x455093343699a5d22a99a7e8522b4d1867395f11a7f2d5a64bdf7390b51a6cd9cdc426e263ddf644dce1ef5339da618e5ac4d8751))))
(k 7 10 0x13a751869f26abb3cc8b9e69189abcd2343d64f725a9ccbc09d54506fb2ccd35e9516ab349192321e799f72fa695b257514bc91dbd2d16661a462ee27179a8b330d033cd2313679a5626e1e48d771312389baddb09))
(br 168
(br 148
(br 64
(k 7 12 0xf340c7f2067dbf4799f6b50eb4b8ad3f8e712b39dd6833ccad3c9334293926e73cac7396f9bbcc53ab56b131f6738ab5a8fd1967d87195ad506095a6da6791ce7d92d69a14b556bdc5584da0cf32b5a6256ab1e675a6dcecd)
(k 7 10 0x4b936ad0ad6a8699fa975ea246aa148199a31cb589a7430d6a256f744da6a51033edfa3ed6a0d395a665b1fc34e662f5f6fd13350d965dad5ee2145e98e75a7410a4ea358efb0fe99b4c234a5659d66997663ad62671))
(k 6 9 0x45cac9fa66b5430e569990f10f4e8c31c56b2bac85da6695ad5eeed28695a66266f75ac7446656798759ab2b9a88ca1f2b44e2f09))
(k 6 10 0x12707dbde86a3bf41366156cb4969ee25224ef730d0dfb1907dbde523b5295a8eb2d59b3911a96834e5a469b55e429452dc9ac3d2e26e96ca495c5dee137abd553912e4fcd487cb59b09)))))))
(br 94
(br 120
(br 142
(k 7 11 0x8b1fe88cac2ce960f258bfe56c30ff59a3e95b4c2cc9f9da56e308b166958788b11e458fd4aa75fe4adeecb1665794e24422d4e5452e799789a96f1107326e8b2bea6a89519abf52a13a4598c8798e8d14e6392efd58869cadeefb)
(br 136
(br 97
(k 6 9 0x1c72f034cf2a14199647ccc9fc8c21cb1458b14b8fe3ac671ec7f0feb120e874e875a2e9d11e9725e274ff3513b1934cf32b)
(k 7 12 0x38c9abeceb119accac26afb71996758658797dccd230eb38d8f2bac92b48c91bae7a7ba7c4d50607318d2e25c4e95f3541c7cfb758830f27d831cd5d69f65822df627dd7351171726a316721d69d2947598e3f9e6a32b718aabec57cada72f0a898a47cad9647c3fcadd648c1944e9e4ff2b598af10e9d22c9127a21e8b9a9e5c6b1))
(k 7 12 0x1968fc2425f2b619a64d597191338a93520ccb256b334c95b0e32ff08b83851ec23de574d28e87943314d31a6f795d662a0fb3ae7e95d148fa5697895acdef398494b22c1167ba5e58d368efb27252cb11a659bde9b2b8c8b13ec619630725e3ed2b3ad630943e6b230f72c69a9a89aa648cd365626a8b2324bc4b8fe45ac66b2b6188ca6a8b7189b9c68fc5420e568fcd5d717)))
(br 132
(br 80
(br 117
(k 5 7 0x44c58a2691a344ddda4e64644c6185d41cdc539164bd06fb94b1443e26b7)
(br 105
(k 6 8 0x1f73b52c47ccf3920e8fd1c9185d12359ce54794d4c798b33ee5e669072cc97a1f13b7cd4516464be6a2a646a5e6199e5244c8730e232b)
(k 7 11 0x4d51908d13ec59191133416e9143a1f2f44d06fb29e9393f1232b222a6a6ac789889a448d22248b14f625e91b143cc644787953c9d16f308b91828a44488b1459563245d1a2456e1e5131079a94f93c8cfeb313a4ac95a468b2a89d24694a2d1a22643e569722e8390f95a2d8ac3)))
(br 88
(k 7 10 0x47a3efd31416d661ac8bacd1629dd68d0b3256c332e2e30ccb2ce462052315195a5de7191e66199648d3545c9ea6a7959c3c1234d4b63ccd691599d613548acc48a3d96e7056ca5fa252eb4689da5f5127f4d8c87914443d1648b5444d2b3d8e6246a745bae6afb)
(br 136
(k 6 9 0x8fbf461b1466887334ca12b3faccf30f07b3dd2fa28cd4be6a264958f74f8f69d32897cd4f2fb097294f2122af30c4bb5656d3)
(br 72
(k 7 11 0x43c9abec20cb31ae5ed31f69e891becd37bda473873ca6464a5a63acf30b39ac4c59c3c94a6afb26a2cc0bb2f35656af94b4ea2790eb18a8fb4cee3ec7d96f13418e728b234d517598206b8c8df69f24673accd68d22e53535798d332cfb2c2b397897b4c4ae468bacdee4bc919daa8839cd735b8dbc76a5e91835dbe6a5145e2719)
(k 7 14 0x4ae5265066a0d3a45cbecbd12512729a9132ccd325656bee527907b8f343e5e8b2bdf67381ad328b2bda61e695d44874b87da5d9a15b292473911e4bd44f225c3ee5e10f36a0c3c9ec6b3ae26a746825e267b9174bcf3b09b479a721e6a7a89e63281)))))
(br 136
(br 105
(k 7 9 0x1432f25e35627392743ee5e27626fd1422cca19782ea85aacd23a619661ae3e4e41ed3b1d23a3da462625c874bdf6245ab3f25e43c876188fb8c1ad5ed51164387921d869d9c92f8a8b32bc9728450b559b2b)
(br 125
(k 7 11 0x4f9ef191eea118e4b92f33a1e25c89a0c792ddd616e8ca55132267ba7d2fa2a7458a564ad6f150c64b9423c92b5b827507334ac3cc3e32cd23a18e5452e5115e4593a6509f6a84e93f51979e66a544599e44b91e59a443285893f593cbcc335aa97a0e7efd)
(br 80
(k 6 9 0x3cc3d93e45b8c3c9ee48cfe3dd6eb316658887b8cf33acf621c8ca1e7b61a744adc63ac719872b87893a2ceb4ae471524649de612b41916a72268ca7dc61ec919fd66cd)
(k 7 11 0xb34bc1e5515987b57c4c97a26638f332c8fb0e6652d13a292f133ae98f139ca74659c679848d449d89bf444c48cad66cd1fa12ab3488fd1967590f554e8b3668eb30ce332c20ce332d3e590eb53c7c7e9351872b3faccf30f020e3eeb1554fb2dfa4accb6291f3ac95b0c7e98acb8792b23e31489a568f4eb0c3f50faa89d62b2e3297))))
(br 140
(br 72
(br 139
(k 5 8 0x41d2cd64752345887d4656b3166418cd45b8c7b8f7166b17e88311b4b1bc59ac6a2cb)
(br 129
(k 6 10 0x12b1673b05b1ac8b9dbfc3dd3e3deca58c8c468ffb2a265899b351ee22ccb3dc71b3465a267b99b43469453f4cd44cf61faa89e49758ca4a5a262cccb7b87fa5cb77e8459134192eff2dea31d)
(k 7 12 0x44ce33ec335f632c06badb9d66658979cf6f69c4e7232c73accd387cd445a964ec5b52d1d898a5bfc5463b1369858bfc3d8d71371841cd416667a3ca41ee58c8dfb717dcfc8a9133fe7229658acc89962e39f871967133ed5e32ca5acdee0e7a2a731343da63fc9f2c47da1f2f1fe44e7644c89bb65e8e9444a51d4bdf638dfe67083799961f68b7190f59d0ea32b)))
(br 102
(k 6 10 0x97d45f6a710f6990f4d5f69d13e4188a93a837d8959237da0c356469ca2c9f7188d1293ca0c8b598949fe831133fd06356569769a84539f64ad0f27dc627cfd43d66b1)
(br 78
(k 7 10 0xf64790713091a5e8ea2df6f710f3ee5e50cfb18e8f89d448987da0e8e1666991361c965644c89c55e65461e2967b92389dc41ee27359ca84619967d879bec3db0c8b6389ad1492d461e196671670f3cc3ca7dfab1)
(k 7 10 0x23440cf7458f37da0434e2622deea115a29c9f388f330c79a1e8b29aacb4d4243d62790a727d8e1f6a74586b27efb579711134bcdb810a725ee33912a4bd4429d067988f568af2b4819e6a7a89e50222c7d95e235163cd2f510e32cc48d3779a2d4e3ec12d1ec3206f34b91d1f65d117234f9e562fd))))
(br 80
(k 7 10 0xfb2068386189a0c75a2e3ac929d72b89d447196644d0341883a272b69b3440da6759f63ac7bbec379632320e7b8b2d395c54246b3246c334e0e1669d34c1fceb3c9a634c69cad3a83898e33ac759872310733a56d38ace444dd62a30344d157d897a26b7718a59ed0744da611f81a0e899ed6691)
(br 105
(k 6 8 0x8b2567d9fa972747e8794e9c43c99a3dcfb4dd070f31f7ea043ed2b27a1e69666c7e068384b96e4e4f23b0174d73957b562691)
(k 7 10 0x1fac31d6b115e3c93a1e4cd408eb0f3151d6cd3f4ad588e320689baccb0d617c731ae2eb348a34658cb838cb2cc30c3f922cb12b41baea29d33626e71ee83881abcf78990744c12eeb4760625e27514e8a5aa2a2a44a39e50704bac6071d7e8569e5130f2468a8a3522f712e3f4ad3c84ae470346ac62afb)))))))
(br 129
(br 140
(br 154
(br 102
(k 5 8 0x2524fa642528327d424fc4f9669d22d228d252d509f719562456651d16b1)
(k 7 11 0x7b256c31063ca7dc29d1434a8874eb04272e14e847d0d8214546a4456b043ecf6618a14687b30dc29d4386aa846aa730109d9cb843560262b04f34b1333ad0f6a95a2b522848a10974c95b2d4253ab10eb4b88d2c58e848ad13fa2a128d4884faba6d18a4ac7447ab5822cc7592e699f6630e17d9d683129384ff4b9333ad0f539ed3b13))
(br 64
(k 6 9 0x7ec8c235fa3cd648b92345e126088b9a691abc719f6977eb5456a2a60856ced239c865c5c18eb389cee5ae1080a9c4bac5fa52c2e85d41cb56a1017e9e444cf7a286b28b4b7ea451a2d4792455b29)
(br 74
(k 7 12 0x3fd2307b25d3a3cd237ed64405fa3fd8248cff66b54276764acad919239cb847b88f6385ac044ed444f92ec10fb60a5aa8a72404b17ed1cba1f68fb04fd23f399192d07b26583392863f491478c724567517f8244f645acc51d434193b3dbed6f1d)
(k 7 11 0x9495a8ea447bad4246262a28d08d3ba4562fd048d4652cd22e7f9471f7334fe4625b171632370959175233fc4e8c11323da45fe25c9d2456f130959f69f609334e8990d2891e48f5abdc1dd3ab18ed7456a02488a128f011fa66a451a2b3010c17f96f13182968c11233fca2919cbde3a3342775951dfa4a59b01132c16a8a3ce52d57494a1c8e9615665a3febb131064a6ca4f923272ff469398ebddc26d))))
(br 112
(br 150
(br 54
(k 6 9 0x47d1323b6911376a6b612868f91f7d85a5424bc04ad89ca421e3e47e5e9e859a57157b82866ac31f6a5acc4bb2e2739196a794b2ac5b8794b90efb8f89da2a25cb73dce50f89a5759)
(k 7 11 0x8f4e9a427e661de1e5a9e4419134accb3ba1453c5add494d567245d2313e234ed4bc4ec212e52c4c20e270fa88cb2ac25cf30f31c4f67244d2bacad6ba09789c3cc714a429012c51afd2d6e25923e50e964ad4347d622cccb08b4bbee5e45c1953e9731e273510f1871f438cb3eca58b725df71f9792b7b8fd1a6c11e45b91e850c34790e4ed3eb50fb41842a84f665a5e2681))
(br 148
(k 6 8 0x1132044e53d838ab8f915186b595c8c4e51d10b159587ed2e3e2967f1b49da96b589b4c08d9c9b53a2056a47420cad40c7dfafb)
(k 7 11 0x23efb48c2ac8ba18fb2ae3f0f7ecd41a72f898555f72f1f7358f9070f24ec7c839973d91ce416689a77559788d4be5628625441cbe568fd649588332e5f510cb20e2620ccb3b52b398784ac7ccb1865891b2b04aaae3f3991c544d5fa1db4b5a91f50ca19e51316e2149d9a9471fa5d23eb74ab4c9a92a2dc95608b712b357ebeea21a67da544d5f64a9e47688f99e468d07b4a8eda1ad6731d)))
(br 128
(br 105
(k 6 10 0x296cd8f95f4ec2d66d2ea6a40d2e272911f4ad354f5593c92b7b8489fb352de2608f4712e4ed662d4fd559748fadd2b1d)
(k 7 10 0xed08da18ed3358a1031f7eca41b4954684cd758a1e5fb1d29625dd655883276a5a5c4d4b75092e7b89862a6b1f16e3f88d21d075a93b0c565cbd2f13768c71c6a5996fd11a38d4b32dfa6d0957eaac50cc57694ab58ecb44599632e4a16645cbdaa22c7187e9e597179a897ce5250e37587ba39072ce772d1823052d3ccd5db0f))
(br 132
(br 105
(k 6 10 0x48c5699a1fc6d5286d28489a6a914692f3dd130f246ab459e76a391347e9611b4755eaacd28b2d40ca494935a892d26a6d6092f16695c8d024bc3b8d68d1ee978b789ab522d5)
(k 7 11 0x226b740ca444d2b40895a856e1064fa56a162bb4304b1256a189cd423e0e2cd1f5b8a1256f71832d4e47bb55292c58a16665d3c3144bb5529abcac2b52b66c1e6b230b3106b716f236a9239a8831354894a58a742842e8d63ca04ce2847595e63a050648c36adcb6a0489cd5228d0b76a98e2c48d40ab652fb))
(br 148
(br 64
(k 7 11 0x1137699ac519b4323efd0912d458bf455b363e3f455b360e3dc2b62ab111a58b36572315a19b2b838b53f4a5956cd8f92b15a2dd9b5552e26d322a9c9155b52251469ad51556858c1c58a5e3ae971f7ebec528790f3134694316a3c99b1f16a2d6731341858aac89b4d5b2d)
(br 154
(k 6 8 0x2854b1233d11f2b5fa7da5ab10ab41d2b918245571f69b345087fa8672569f6272a119a52d1a6aa45a713)
(br 184
(k 7 11 0xee359068ed0d1f0cd62858c1d1f7ec8c4696a7ebec7e96a3dccd44d22d31424e4c73ad3a21c38d234b9f6b17e8ab34c69a46a1668529863da856a47c658f73351a11afd58c8c1ee89a367252dfafb2a6aaa3a4f4f73351346889addaad348964236721eeb51133dcb444da6cd4e5422648fa34235eefb11f44d1a6a9fa2971366b4d226d)
(k 6 10 0x48c89b4c4691d3b4d52268db0a441ee8d8a846d0d0796a842364611a3cbedfa96ac455a0e89848c4da62b48996e8d7dd44919136986a8b746becd348896cbc95bdd426d))))
(k 6 9 0x69c8c50a5b350698955bc3e5ad50c596a4621c7987bb45583ed4a79156b53892d14a792d58a3ec4acb56e25c8f22c7da55a71d))))))
(br 99
(br 137
(br 154
(br 125
(k 5 7 0x4b49d204b108da89454e53a96ca466a7e3f4f275c444089d2b522969d709)
(k 7 12 0x405370907091a83598e1619390db0118646a0c9f4d8b12344e8c342b85762351d38ceb1c2809fe95b0d2f2d0c56099a4e8619769d7089d244795886d0c162cb4ad40875b35390bb58cb4adc251b191861dc835988720d76465014753625a3158221d3a9b09b42861a0d3abb70c3c4044693b39958aaa869f758478d72b6192d42446a444e6569d5989ca745ae0270cb4404e196a126527284a4536e7))
(br 112
(k 7 12 0x1a48d4745748d5a93b1913a23495a0d432d09d96b9c1ae9627c36a5aa11299ca229d95b0c2333f8a88e9e5fa4750f60841c64e715d9ca3b0f4e8608ff2954b4cd0a294ff3c964315333ca04a9a9618753b482dc3d3f14a7fcae9a13ea5b094d47539406ba27d0f22f2bac9b65a9b13a234aea76324ed1d8782950a5a9646191a4f88d528a17f9b65abb)
(br 136
(k 7 11 0x2cb2b0cd35b8cc30da4e99a9b166799768e98630e6eb519a1069f1865da1c3c906cdae84d93f75a7c3c95d4e9a4da2ec9b0cd5092e6b2cc50966834a88318ac10b330ceba6ad43152e3c8eb4ed6afd40c641fb1d9d89b17719999199fbec9c9f66194b599d642448ce536e7)
(k 7 10 0x4dd348bc248aa9a26cbb30e5b0125a39d4d8493b1665bab32f12e4aeb3173fe32b11f66296e0ee3ca95362548d0914aac63209b9bbf409752a6e965dcb6031d162a882ea75ce968bb2956a404da4e446b349ca75094b6e2464e715a790912d51a3ecb55699b511f7094b50329))))
(br 125
(br 136
(k 7 13 0x1d48125626e675d4d4274fd7984ceba6d3f6b2872728fa4a9a96e8c89b11552adc87a7e2267319a688b0ce719e6999d67b0ea349193acf74b4e93b4cc9ba761ee667f296a88c1133959e6b29b14ab78e87187b5993541c7d377ea543c4798e879a5c797e89abad3ab11398f858c666616641c7d254667e232eb9a83f9e53f16a1fcf27b0c59c9a41fd423ca32b11e64fd3941b9e56cd)
(k 7 11 0xf14243ce1204ec550995bccff8cac4848c52744eb3484a04999feb18ccd426c52add2a2667e87b26a7996ac63226ca52d21d4ff9c8fd2eea2232b3a59152667b22b534aeb2950e64b90a1fb353c8929377ea547e90b3545ac5e31d0969fa818c8914550922aa516a2455a1067995b3f54e2a84a050e41c4e91b152137108d2b62a84a0420ead969fa84cd56329))
(br 121
(k 7 10 0x1010c595c444a61218b2b24e4e893a7d9aa188cdc848478e23358b2b88b9c19b3788c3c4cc9bd2e3a49ca5cdd337681e687270f248a3b374cd621224e8f2b13b65e52c46a2c88a7431502c10f3099a8ed44481234276227691a872723b6132f08f3053988a544ea2a84ac65719)
(br 113
(k 7 10 0x4441631d8c852a6de28489d89795c641371d3f52a58bc6231f1e246426c8ef122a78cde5e213194b410a469ad2e23516f15888089b22e233712e469114fc659b172b24bccd9a89a88da6a2d6209578a6e3a4bc4889a18b513cc65091438c83db343ccbd37017682750e4a99a13b513ca6ca8a9a3894d62cae230f)
(br 117
(k 7 10 0x4a4ed4542748c9cecd41c444d90630c4652f52e228395c5c232445e21da9ac05ce9b3189712e4db9ce6222a12d488a6ae709aa3e02976185a99a8112f80cd426b2f25a5aa5497b3602ed0b54083aa6c9aa765e39c7ebc43d89d61c652a0eae766c45071f)
(br 97
(br 149
(k 7 10 0x139404889114aa5e22c509e273a3c9758c5c50a5a235e307078c743588d50c645a9e311a592d12e46bc562ff11112aed4193509d41bb4e213a545da830f6b3468954bc8ca127883ca9603352021e582ed10a10f4d369da564874ec453622c47d3a12b594bd4283096a149aa750e4a93913b114d52d3ca6dc30f)
(k 6 9 0x9a8575354ea0e231f41c12a20d3b118fa0ebb11d7fa0e11f2f91f3d9e4386864d63e9502fb866a8fa1e1e9b))
(br 93
(k 7 9 0xb12228791d1c2889ec87d4e963b43a8f7114aa0c949c22366a20e878cd4a1ee2214b0113546a3af11e273c452a25470a7478a12878f14b5fe8d58acc3c536464789d5062868fc3d0e3b49aa3af120e52ce78fc452a43c8f41d6333)
(k 6 8 0x3848e9c2a5ad4848b1335ff190e14747fa352a12b2d12b1d1fe8d58bc44b51d939394b53612a58bc44ece622e725e4044091b399a90916b017684dcbc4db9e221e335445630f))))))))
(br 139
(br 74
(br 140
(br 89
(k 6 9 0x2742ae02cd3c466a5a2ede26d2a21cf11a28b178a444ec41cac864ad0125689c76963988d5dad4355113c9770f05da0e269190113246aec5bc7676fd)
(k 7 11 0x669fa54522619771325ae31764cd362745896a475235110f70a3ac165901176f123a76962910bb30e027bad4588832edaa30e3afd35d0c1237ed0d767587ed0c4e880aa34b5acad8630c50d06bb899273f4a3d148eccc999ee2c5fb4365a3c20dd620c469db435d8b5275863ac41aee2620c4b9acab2468b71a84419c63f586544ad759350b1ae9871148d771f))
(br 120
(k 7 12 0x12d4453524a96a6a38413a7f5889d4fcd4429322965ad464b1d44656b30a89fcfd96899bf6220fe4dcac2ed0e3a20c4facc95a861cd598fccc47d63239aaec2ee3e9591f8a92b07720d771f9a9514d44d8bb20dfb1f88bac1ac8b16eab2869b8e89aa7622e3)
(k 7 11 0x7e9ce4ad6ab314b5a9ce4ae1e3f487c56b2c30ad7e8476a2fd73915115476875187b2c95956475764758630c8eb8e6e3048ead4fd73883106c313554656b307f235162d47955936e387c043f5861575118671c54fd9b850adc4ad86e1065cdd134796616abb8fbf6462ac9b0e19e8eb257339ad747585589d61cacbb99d443ac9b89a474526691bf5ce32ce30a8cad0671a8493a6a5b9faa8ace1f11)))
(br 64
(br 140
(k 7 11 0x4acad1b4eb18a59c3c44c6a95ab1095bb6a279758a692fb0bb426e26d536c2430d066a858b2cb346858b2ceb44d5e18675996c54bbf427c1b50687a6d8a25e61a6c8f56b0411acb08da2acdee1da56b9c4193659a36264cceb32ce32ce5e0cb2ce8a8d1662cd8afd2b562911662858632ce330c32e9695ace5e256b308399897a196625d86cb7b8e332c9593eb32966592d95b0e26b5)
(br 132
(k 7 11 0xc641baccb196b311195b0c43ca147dd618659c3e572f12b59846a1f2b6190f3f59623ca11432b1371f758eb29a9171ac495bdc3f51e08555a1f2b599550ab2866e7f1370f71b343fa8a7592b2449abae461fcfd256eb968aacd44d9fceb1663b420eb7354da45cf13)
(br 148
(k 7 10 0x32c65906ab0ab95accc319a8a9fb3712b7b855ac5228a8b3162ab66855996ad1ee2cc59aad62917ec8c44d36558f7658359562adda56d156a2ad9a196ad196917eb9c979ee8989b32c4296a3caad5b2d)
(k 7 11 0x95b0c879facb04dcccfd2d65b131357e8cb18626c9e95c4e5a256c38ad646599a7e96a14b65a26fd9a8c338e2b0116a44d150f287855996c1738e15ad74da454899ee13f4d3cb0439d562a2c56595159ad5da1670f2471f4dc5ac4dfa162ab13695a26eb09f91acc99a462847987b8d9b11))))
(br 89
(br 154
(k 7 11 0x2564f895aad6309384369011426d8491348c643f9627e858dfab148a327088999aa12563f9fa23522b184c8c3865a089c050a6d8488d2c4329e5fa227093f522e72564647ec0495a97113c8fd24695c249d5891166c3c30d4a4ad1a2940fe551e57648d228d1fa48a149188b879234892b3fa7562f1)
(br 54
(k 7 13 0x8acacbb07722cab1ad1a3f5ce9112d768cd23a94bf5231908d949da3b52950c244c94a9387987862a4eb5424fd7385151a4cad44bddb093f412b4da34ab6ab36330124e315273f6463f4cd1e61e24f453f5ce1ef45122cd132fd8cc442362a7ea3214a4e93d468f2fd7391339c235772314a3f91f4b5a9234ac9596a132469ff615dc4e5ae123a8888e846a6431506a5a6cadeef1)
(br 174
(k 7 11 0x122b71fddaa112343e9ab10793361e3545ac74ed73c044e8fd7389925a8e9e56ae11fa3847f244fd1fa70ad64624493ad4fd7392b2661f111fa1e4a16683cc3d3a2848f22420e261dc2f942837ba656a23b131db2f33473956b148c644b51d4ad4a1321fd4b2b7b83f8fd24a95c3d16a51222232b3fa7562f1)
(br 44
(k 7 11 0x8ec05297bad44464687b3411b2991a1e4a4f711b3d73bf439e53090b1928f78ebc4559427e96a8483fac5e211afd2d5c32d0fd91a1e8a8f18e90f19b1116ae10911fc9d58bc64a246fd0f79188d3b44cbf52ba5ad6521faf11fa5ab865b85)
(k 6 9 0x87a3442a3a2ecf743d1af107bc25da3c47ba270946a444690a8892329642cadeeb510a46878a14879235d9228d588a548dee23626fd11a48a9627c9191a1ecd)))))
(br 79
(br 154
(k 7 12 0x109099c450f608ab7e92b222e3849e443c3691a4ebc65675836b049d2028d0d697186a190f999e59607988a7421eeb4ebc5c72f087ccc83c8d7675891a66796587591679275c6b11d609950c245594243cf31171b3425c4bb865a5bc5dd6e464ccbb24441bae3226648b2c5162284badcf13)
(br 54
(k 7 11 0x5651d052c3d8643d964f4cd718e789c049189b89826cbb89d663a44ccd6a91338d2d1d671936cd76c6471a26336463f54a48c898cd71c652d6a896a7ae332d27041c4e9b1976c24565866591909b2eeb32d89b842ad07919d62133d336564bc91a6679659555153d0f2cd7193d5743f6464fe334d0bb26e33451fa93d562711)
(br 44
(k 6 9 0x7eb9c6199671c3c96a46529aa1832d0eb899c73d76c2458a3af1159618fd65b84488cd999fa314fd9184add73d7389d13ab126e9e9e471b361e1d671a75e311)
(k 7 12 0xfd21248dfab10b595bdc7e91911b0948c4c7590971b34294f24ace37884b23a5d3b60244c6293a2ea64e1079244bab119a7bbb63248ce344c5a9ac95a268f888994443c99aed0d647b54939faa50cb122e376b161243cb511d2e9db0123af1091588cda38b1918f714248b35db1914a6a8e33ac8998a9176c249e996718c13f49117641ad62626ce366c448b5d))))
(br 113
(k 6 9 0x2843c50f52887a5c91aaca19e9e44ea5a28446b161225680a349a8b30f11195bac9178ac42aa50c8d56cd)
(k 7 11 0x23447a7ad53dc122d547b345089119a7547ac423d568783854a7908d295e2f74187eac4478d615ee17b88f58cac3f5630791aec418831632395bac7b9629b8b18386b2c5d606d46a8425ad55589b3851a3c5113054a790c54d65a1ad233851a2853ab195b0c7087b8b17ed0c4eb0e3214a791fab19184bdc28889ac051161a949187961ac61ecb))))))
(br 89
(br 154
(br 135
(k 7 10 0x58a7448962cd1225088d206a2204f227c76a859a48d630912224473bf52a10afd42473a456207b9692b32e5e850ed0b63da34aa918982aa34469ab094b434dcefd3cc04368654250a2c433a55224e89d23efd3c86a9e59b1114b5651a1fd4a41c5299c5d93ae74a845a549ea3a1dc9da466599dfa851091fa8b488775da343b86f1ed2a1dce78c927256673fa7562f1)
(br 126
(k 7 9 0x47de21c313699dc559e32721270870a0313699e215588cbcac9ab137da9c2c5093864610270c8c38697136991d48d1f7d93b52d1f12a9e8bb58c8de3071117da4e918255e669c063e048cee8d5dac448de280a560ee7)
(br 132
(k 7 12 0x12748c958ff074f409d234f3190da4e87b1ad1ae7799f72f0e74ac53d7695c8e0e09d839fc917dac44e52b919e629d077db343f82da349d1b446a44236962ef5b41a9e32244b10b693a0ea1918adcbdf620e939ec96a028d22280b5495cbda61394e90142d1488942216026d11a76a45cf13)
(k 7 12 0x336272909166c45011a6111474f307a5847dcf014465e1f6739b51d2028d8992f3fd0744414b3db9d860fee1aec4d3a48c4688d205a7130ed48c646a8d57d8758cc459b39066c65fe47e020f301838e70bb36ca44eb8439e03451a625280a864e4060e7f89cb458a22254b1445f613288cf45d92748ac5fe444294e192a4688a54544ba4693a96ac60ef1))))
(br 149
(br 74
(br 136
(k 6 10 0x464e722a2af192de726d1157d9fc7d9ce16f398ca4419cfe2756f0f0a8d2ca8b9e4e3f8a8a734b70ad4aea7a1c24db9eb22d43db84939fccef1)
(k 7 12 0x739ee83a3ab511d33a471524624715708f70feff8ebc4768e74b6268fa2a3fc839ce5bbb61e28e7f0ff2d0d3545eef10f641cf719d063f8f11fce19290a4cad63b011fe474354e17dd1cce1c258bfd230da4896aed1221574b5ac75ee09287a7476a45ce0a13da7422dda8ea456f19))
(br 64
(br 102
(k 6 8 0xb576cb47f9db0f0fb34d0f6ac242ac19cfea19190914f7ba5f132730769ca40ff072ddf62452f355a625ed32972727d6a0774d9e61f11)
(k 7 12 0x10744cf794ad494a3212933ad6721a670a3280c4cf78a911465391118aa72849ac3867242515889e42d63284bdeba6d04dc665246448aa3295a894a02b59c858923465ef29385018a894c04d584a347b90f39c879cf13232f74891143d1314b8cbdd6aed1017f8b5768f71e43fdee49ce789ad5c32d))
(br 54
(br 136
(k 6 9 0x78d74699ce5a9e234cf33d22a18aa72dce79c8d384cbc464e71cea5ad67234e131312234d42284b7979aa4653ecd)
(br 112
(k 6 8 0xfb3fd0705bb4e2a246a5a767224e73da4b596c4c529193c64a475194c92f3fe724bc8ec048ec1c1fd6b13a588cce48ecb4f111e558a569c5536f7)
(k 7 12 0x4747ba2a3fcf79cbb48cc248a844d1b39426e3291153dd2d76a123dc8ca737194a84212d339c66c665228e8d264f7132b5055bddff2d8e9090ff8c9a6cd6a88ea7a9cad48ecb54a4e50911396a72b514d57632cd76c047b8f7529011ff3d10a26d322960226dfe2b28d2ae998cbde3af1)))
(br 174
(k 7 10 0x3349fc4dda9119a43d3ab10cd6a89176c2422af7529233fd623fc294fe1fd6af78ebc4878ff589aa244b523287b35da1aa7925a852444cad63b0108e96c8a9fcf2107191fd3a27419c739be2699115a6a72795ab84294f248897b4cb74250a1fc739e43f8b11e61f590b13f99d3a101a5c9c7f296e114a20c774cb4d6a1f67f09b8c858c664e9109f93ad43cc3d9b11)
(br 44
(k 7 12 0x8d3351d19a508f70ba7ba6ca142870c55392467fbc51a22ab13c53a7f09d15189a2a8d948f18e8c53362276a448091508da8bde5241c4cc4dc2b50f1589aa425da0f2cd88c3c8884b51d4693af158876c2470cb6264a496c4c4056a3fde31d101469db097b92d43d091a62c6472910f4f89f50c459b71)
(k 6 8 0x3b4474af46bc4475e28523a2dd434690923284bddda910a5c65eeb50835090116b2946894a84b54292944522cd))))))
(br 137
(k 7 12 0x4eb8452c913588d444e12d8e15dc8c8887ec45234755e4e51d4e8d52748d2547b9b576234b124697bb4a593658c451d48c641fb11aa8819c8e1445eefb1aa8e91d8086d23afd7083345dae8cd40a444c879246ba0ae97a4502fd88b4c76a3a4760223a76a3c27ca735a349512d80819c82a79ca05c227c7ba54c307b27ca5c754e7b87b93d74698861dcf72d87b29c8c9fa62a453933a0622b5)
(br 125
(k 7 10 0x3dd291364a58a33453ac491bddfb091ee3dc70d74da1a648dc35d4e8d3669234bc294b18fd7497a3e817ec44979fe39cf7918669b40e6917eb9c91a72f7888e10ea58c46ba244b516a7e9e4b10b148b9c9cbdd021225acbcf708d48ac488b3433a568f19)
(k 7 10 0x24f09445cef323a789294451d698e31633b8cbfc8c9e669848a127e89b3ce227910a48888bcdfab10d380a229573c7c1e27ed3e221fa48d3e121fab133442919488e15a91f399ac20446a45625b9d86696309444ff3dd1639c58c24ff3dd7723)))))
(br 149
(br 74
(br 136
(br 125
(k 6 9 0x26a9710e9ad1ce72dc2d6b22d479a7cce2ddd74d0544cf4715978aa2979984ba6cb78ac7426ebaa889a98c7f384b7338b74d4419c75175a743f8eb4cc9d1d6325b825e6675d94e735536cd)
(br 80
(k 5 8 0x20c6d3349d1765591639d072712e7387b27dc63b5767f0a88f2b51069d61b84369c6559d6b7)
(k 7 11 0x30cf30f2baa8b9c4d9c6f11351d75173893bade23acab39c7589779ad4f1b39ac38556739571e6911e7332ae7392eeb8c84c9965598649dd74b232f35a83faeccb1ceeb78a3c136cd0c3999d751738e12dc1e5869b87843d86e15a8832ace313343d8675a747998625d3671b0461956b51c6cd8c8318e74daec418276a29731936eb1562ac9731b8de31f)))
(br 140
(br 125
(k 6 10 0x1353fc8abcc4ce3a4cd1579a5c699764583d22cf333848ac4d54bd1c1aac1384da489d687adc9194753e3af728a9695175866cd666e7)
(k 7 12 0x60a2a5abcc38d22ff26a34cc11a6e136876a5dd62c51d3b5224744bbb56b130475825abcc3c92e769ceeb809ff432460b569bce021a6799d73722aa8d7c25cb5619a65dd9e261514e5da8e9629123a4b5390865dd45da70ad5fe8f08375986698af1aac11326aa3ad379a1f1f0c37f866a6466a366a3c49d58880b35aa1b4b513961a75c238448adddaa1))
(br 128
(k 7 13 0xc334c69a3c69a8469875cdce734d425166a4bce12d4d39c93516aed96c4c136d370c5429878a7335718c30be9b156e31ce83a0e861358394c5d9a67712d769399ab8c2dce197873aecab30e6a8350c3c7896a1e2e3b3859d433faaf2d3c4b5358468ff2d156234e141ad4f125a559471bd6ad347c744d5ce1ce8375896a1e793048e9c2b5619e610f4b6cf3528eacc75a71f)
(k 7 9 0x1153fc96a94919a6838a187cd4698b787b542a307187135a8e73ec7dad63a48c559073f9239c907acb4c3b6721368741cb7acc3e2ae12464f5c227491cb66a2ece73861e234d3246e18a8f704bbecbb3fbfe3af1))))
(br 154
(br 137
(k 6 9 0x2ce9bc6496a6e970a8c2446c04e1b389726e8362c3c488b69c9394b5361da9127288a749991e25a650e25b62b05962736775b9c5d95d1b4ed6084cc3e12668793865aa1)
(k 7 11 0xfb1e307107619f671c3c1d6c1888a14461e41d0f788f12230f84cf43ee328888ca46f31d6fb848c3244c11d661a7471a1c50ceb3ed06444f1718cb26d37619e61f2f087c665a315e215b238490f21ecb3ac87b8c71bed3ab123218a50b8cf384873bcc1e5ce8cbae22cd))
(br 64
(k 7 10 0x9b3cc4b62613797b0e2ae10f339d2d89a2a44c26e732f87c044bced4d8792456235489bb5e7191231e6fb6a92325f1976c243cd2f1cf130b589d34da16a84c4dda1568f20c899c67f21e1e73973a6c738e77990f71b159b11)
(br 54
(k 7 13 0x22a8ebc4768d5474ed4d9134548e9aac13b5e719226978454f14b51a591ee9b8e9134650f7688eb9c609db1979c047da5e91862c8c97a8f1976c241ce7bc65f619661cbe1e32cbb26e26e12467d986465e63ece3978e743cf138479b167a49c93d745aa467394d5763339426263acf314273a1e9b1134dc6439de671b159b11)
(br 44
(k 7 11 0x91a9aa5354ed22a1e4c18790f44d6ae11c28ebc4899c243e5e7990f768f30f27f24479ad63b0124648ddb09044d8a9907f76a85821dac548884a72d5294f27889143c3edc67f3ad3a43ce70e74d9e43f89cb9d363cce362a859b11)
(k 7 13 0xb10eb43e26c123288a4479ad4809238c89b27293bce22cd091bddda66c241e5c21231976878bde3a3362221ef1404334913ae47190ab4789d7dc456216a8e9cf0116276c6426dce8c9f71179891b549194248d0f62bb47dc46122d4f14e48e90f76c0419a489d723589c28e8cd0d2388f2b5245db19119122c5285db0921e73899a1e7d9e54a39d0f3edaa3cd6a14247906285c71921e9b66c448b5d))))))
(br 137
(br 125
(k 5 7 0xb1544e113f9caa2912a2fd07b4896220cbb7093f88a7429dfa4e82da0ceb2eeb63aea309)
(br 115
(k 6 10 0x1226693aad9ec669229b0204da769944a9ed821c27b4e876b049d42522cb2860918cd0ebe0f248a3e4eeb)
(k 7 12 0x5b4cd36709761ec3f6025bd3370b2ceb4bcb40b75b32cbb3ae1323041c26f657d761764bc243a98a28602c1334b60b69b272cb2ed2224461976a120c65a5e66106a725dd7191c2808eb2eea61c32d1e48da889b2348325cb39dcb8aa2545c280cdc7091a3c84ece55197883938e1183019b91eaa4645db845d98301a181026d609229b0811c52ecb62848a6c3baed430f)))
(br 125
(k 7 10 0x495e30f1e27e93b111113853b1912d87a3214e83c8d1d78d6407999c665a43d117e92d3f48ca2291a75e238c3f69f2384ac47e9514e9e20e14ecb48e91a4fcda96865ccceb4ebc6323c471bf49d888adbce132f)
(k 7 9 0x73850c2632f30cd84c8c156f124a5db9e66335091565d8c32ed4262bc647071e630d23839332464cece9bd5458b15963149ea5e66d544be7a13b338cd9d37718cd38458922196e14e98266c642c52f96c06870f))))))))))))
(br 97
(br 93
(br 131
(br 145
(k 7 11 0x4844185f43aa417e1a34cfd47a544a9522a4ce1fa9547c5c7b943909353e478c345090f212f8791fa951fab147a2c7c88d314fd4d6b24d626434f94d67a9f1e2508a13c552284534f243aa450a56560c54b5e27ed6488cf62e1e359254a3868a11465a8a350aa4d37c8a9294792d424a34a7c343c91ac511a41a569ca864277)
(br 115
(k 7 11 0x14313650c8495a2e5a88326c8d90aa4769213066a234a8a1b2b88846a671123644656ed54890a5a9b0474345d9689d32cd499c448692d14729a1bb5f287046a84a50f29b909623b4f90ac9b61b2b0852d5f34322276aa50e2534313554ccd4621260cd4304bb21121aca3a4866a8889b34e831f22ea11f2a0a4288c352a77)
(br 105
(k 6 9 0x4344b48d90aa490a2626b01486571d21a20c8b90bfc2430d9988748490d1e571105d4f54212d8d92526a42cb6668f4a93327496828a74b595a368f4350ef9)
(br 135
(k 6 10 0xa1c844cdde26701287099a84191e3050f5f162ac88318e4aa3c4aa1ebf4195bb495c44a1a6a47ca8887b38a1accb66627c2c53d47d7c9a8a976a1e56f9)
(br 120
(k 6 10 0x90a1a48447aac834c92158d649695648506a512b50d1a23d562872141cd44ce2e1071318f412c65618b419092b46e6aff226284a943454aae66132a12430d08f46aae5711)
(k 7 12 0x22695d7c22e6926486a1d3631d0d45d2146a0c22e90d44c199813e31cd5833348656ab11d3b463ca5213e6be0ed4f87792aed45c31e36f94791b3bd7d423fd173b4a1be42e9132554a4ac2358f137f9217c9353e5daa14189a96a90c6c28642868a927e6a4d5f3331da25476a1df3430f943847c0414d1e2fa852a588ff90cad572d))))))
(br 137
(br 99
(k 6 9 0x3842363a889c2f104eb84de5446927f1910d46bc6220d686d4446c65fe890949bdc21be3a535297fc5494a2e2528ba6c5dcff94a2e7f5a911142ff45de2534ff3ce1ea5)
(br 139
(br 145
(k 7 10 0x33a2c871e27f09d09d36a34a1238b516a7f8f9ac54878952473f89d284a53944694aa933a0c9e8e594a3c2c4a5789093f521152484fd52a0c70a426d2f2f1468a0a528d384a55a8952947e8da8d2d54277)
(k 7 10 0x1fe891c24c942c105aa34ee4b44dc8496bc4fea50a908d88bc456e22b54484ca85820f2b51e28b12d549162a56a7f05465a9291de224a892356a7752d2c889e20feff2322a5e31144838633354458219c284ce13cfeb508e2a4ce2840bb513f8db0d3bbc54a83))
(br 123
(k 7 10 0x434779cb152944588d3b93e45470a333f378f152c7412950bbe5a8cbb4869de504f1a982d8a941bc51934e7f11037cfd364fd064847ea426f4589694d475e28ccfd3eff11f284ee15723a2c9f0e1a194277908f11063bb85cb23)
(br 67
(k 7 8 0x454505295abcc384f63842a53ad360cd4183358792b4356aed10da694b9fa3255c8688d54cfde215554cfda7111c276869b866a1c27790854b850f8683bcf5354e48fa2b3f7284f92b2111a709daa912947b96af23)
(k 6 11 0x36b84ed5094d29494bb44fcdee15a8afa95e20549426d9ab85a64a4e12224b4e59487b70ad4549423cd1d4451260c649f98252a22f123a2a622d323e3b4e14a6564a642146e172c8eae77)))))
(br 143
(br 99
(k 7 11 0x1071723a41811a4ed2e22838bc6421eb21c27ca22839087c9749f9f275c4494a2ea5a5ad427428cb1a9a8e0da9b2a50f4d88890c55c21335aa1df30f0e513a54cb5c252843b85091c23b88d0d61c3592fa750f119f89aa1c26a9d43ccdf20a190a0dd6e7)
(br 59
(br 115
(k 7 10 0x12111d3aa8c3850a46a8448d46e513548d1d3a9c24453f0f770c8ceb46aa458a3a484c19a94126a8ccfc549fb230f33dbacc188a5440511799354850925711121424fe62937418ba9405d36c85360da871528c96a8911d8ca15462d44f666c1395214248bcb52af9)
(k 7 11 0x7cb842953541c5c8e9c212d506026f7c8f90404ba83a5c5d4a45c2a27ea0e2f4b88ad443860c74f93786f79846c4423622838bc64439ee1fa254b18493d385528d2844b5f2888a170ad62f2323a708a12a6222552179a46d3))
(br 67
(br 124
(k 7 11 0x2b499a745695254d3b0f12a54aac25b194d52a464e14e8952a41c35999a75060cb1b13a7287f1b65a90cad36e711718e3214336921545012ed6490d1c4cea3114d896c85115489b2a4991592ea75c2b5)
(k 7 11 0x141464e716a73a331727e60cd4425632315626cfd7386d4689d306324cc8b9cf2b246fd22f195ac446094d4fe524a54770870cfc87a3270b066a4fd0f1174ae9a266839f9831908317e7e60b9e2206b46c44e191aa48b8e15a8505c25d4d4233414c962272fd70c8dcee5))
(k 7 9 0x52c424c1a086d3e460aa65aab1ca28c6b5484c9626b11d2b2306d255563ae96394284d623a56468f14a9fa3a91bdc15236a25363dc385532141870a6490a6c4d8f948d3222f2113d4ae509b3c946a91f2848f9318f91fb11109a192169d05324844cd642ea949b1d6919f26b8ba54fee7))))
(br 119
(br 139
(k 7 10 0x469fa4ae5aa124223dc22b32d485f252ad44853e3b9124cd2b47bc47588b1dc759828f50847bac3b8fea578896be4a55ad2c4cd2d4d4b52344b6b29a88acae22794784865a84a34b51119ea56a19e4ff0f15396a6a958470e38a9f26b3f89aa534b50c4462aa5884983119ecad1eab)
(k 6 11 0x1a68c95388858a431542452d15425561fda711078ac5218a8ed848b50334ca8490b4e2267a38484df1d0a1a3c458f2b143305112852a5883f917439094b1174303db853a96ccc535da88cad8f0f))
(br 113
(br 123
(k 5 7 0x16a7895b96a32a1c5c3f49fc65421332113e54c658a08e3bc5e8723)
(k 7 12 0x4ae5a8cbfca391963c6c1528c9fa67a38ee43c8c27e424449189eaa476d9d833522291c850e44458bb499a6a90bcd8f0f1062229aa75e22b5562251546891a1f4309d8c91a4b4eea14a8ab31c7ca46872467758843c3d2321288b1433a8491923212889e53e48d0e4716a44646779e8a9aae2ac448da8d11ac5286b648e864718a4454211b43919de420fe4391c1b642338a1c84fe43aac484fe43c3ecf17))
(br 149
(br 59
(k 6 9 0x2bf1b10d314a188abe21b654a476a534f91b9c3ad1a3ad421425d12a52c8d50c445092aa5418c13ac50be5351d67c983110b17c9333f622a573858ca47ecf64717)
(br 71
(k 7 10 0x464f116af91f211d78b94f97f99c7684aad6220a26d1a670ad5f248c88a545a8de455511c48089d9eb4eaef987a1c22aedaf886b8511a5813a878ac461ec721e5580db5787c462a21c956088caaca11c24aad5f211b3513d87a97117592d4a4629c223563150889b436bf4ce22c7ea54789b4ae94d2c70969385f288cf64717)
(br 77
(k 7 10 0x1215a9218cbfc44486be56a69951182ed4445a8de76be61e8701d4bf4b14b217f87f97e1ec710621e1f1722259e1a254554bf111112c4994a4beff9f8c70ea8b9e4b12554a2c450907211bc17642588991d4514a9fc2865f87ace2eb6786a1df2e7)
(k 7 10 0x1524aa42ff0f9485fe6712a48d5287050cf4ce2550f171111db0f21e8d5489d39443d0d4450ea99e8a514ae511a52aa642242592848894f51e430d4ab9c4861a1fe76a22955490f27e75d2d3a3ad42c7))))
(br 161
(br 71
(k 6 12 0x10d3e68e1f3192d58f1b091a1e1a2c4369064b56a877c88e9db15162f963c3c3e56243e7a40460c64274c1509561756af922a609f32522b29ac83cb066a4a47c9c258c547ca828acf64717)
(k 7 10 0x1f260890a956a21aa57892125478974a5418893e433a95cf170c751e32454ed47452c5c4a94b43be56a26b177891d4d52922490a12a52b24a9622d642f973c6c26ae145ced0b3cb56af943821cbef97388e9da2427516a877c89a9da877097d8f0f))
(k 0 0 0x0))))))))
(br 123
(br 114
(br 112
(k 7 10 0x2328fc042d6868f97e47d432fe2a1e31559c6c7789b11d50536978f84b96b2d2531959c0c9094b92a5a1129fc9428dce4ba7f2d4089b25ca5897b59bc4591939d36818e8b322a52c8b5ea5e531309d28e2a1de6b0fd59a0c59a5e962ce362cc5f9fb4315b52e7a52d57a1c4d162cd5723)
(br 142
(k 7 11 0xa54daace706b25a8ad850210abf39c40ad6a24cc4d96677a3f03a091f136bf2ad6329156136c1999378d937918bf39c739e41174f4bcb43f90226d32b589c844d89fc0d134b90344d6650646132851d455932b560c649186092e3fd3f304d713b38a7c6c549de8c8ff135994f0754dcdc26d4b3327e4cd3f27c4e1af1)
(br 115
(k 5 7 0x46c89c8c90c5c80a42b1065a5e4225e32bd22e86d0489a7e9184dc4d6729)
(br 127
(k 6 10 0x1210fd45a3650cb126e09aa52c687294dcb422e4ca6e8244d1b1fa434e21fd329b94ad44d9237192359aac2ce2a53425b4f13343a6ace361065993625a9b4cd3490af626f1)
(k 7 10 0x21af10a6c35e2a52421164dd0de2b10ab25e3278af471a3ea191f26e7e26cab588bf2ac975e91f13665d0d4b410815a9155f9562dc50e8250e2a810bf32e868faf52e14b50536b50a1a5c83658831fd36bf21aab5291f1168dd0e4729)))))
(br 142
(br 134
(k 7 10 0x99a229d2664ce322351988aa40c238da6828888cccc2147199ca6a2b504dcce825a89b2ada61964dcce32c11ce1244fda66d2151a13f89a669b156c115685a089fc4d3326f1b5ac8414d4dcde3627e2ce7fa5ce426ebe1d48b69cde261369730426475b5a233f226419374da9666f1)
(br 89
(k 7 10 0x2ac384da90a3252d1f559414fc4b925b4d2d6b03136418909fe8b4fd2e7387ec64e70b7368fef124a8b87725e7eb5a5c4c3864a12e5aa434f969394f5e31b1593f4f19f93d9091fa5870a43078d83391f3f9e4a53f55723)
(br 98
(k 7 10 0x5a92f191029189ca5e32699013856b0304e94ad345bbc81a7e27efd4084d8d345cfe2225ca580aa4274d34590744c8cb2d2ebd1a61c2792364612d4b96b078d8b508b4c97a976589fc4c8dc1c4593e998b58dcdd3721)
(k 7 12 0xbf9fc0c4da7e9b8c127e97789cf131362ad1a2accb26d2e9f8cb16a78a6d83330f18994f0d345c4e2a3bd139187896b1305a86d2a5e29b1e2ff89a073f0ab44e4281b06ce6b08ba0cd6246ef0d70345d563bc4666612efd4fe971740d371f))))
(br 128
(k 7 11 0x6abfc8394a458e759ca470850cbd1f88bbc1a7211b65225b150b58389d2d5672970c0c8c826cdaa5789ce544789cf451fa78d365e29b4b4848892e60c666652c2d567452334d948a12941faa594ad48894ae79e88d27a46c241fd1af10b32e835a5465a051ab50b51fd664452a9d052c95455756a4951f8a9e22c247e9aa5849b68317)
(br 86
(br 134
(k 5 8 0x232294bd78c5c90bfc8cbb496a0e29ed39085a90aab26665a8c3f90a3b9529b17e69a2ea329)
(k 7 13 0x48481a2e89a0f2922648e424a523818e3465138b9ac48e4a84a3241e5222c20e8b94afce715245c6445bc57a22b2308aa2d7f29779230ab97a8b91b86420b13864af12470918291c65210fd8c851b2c8aa2d7e196815a9cf298bd0c77a061df4d1373f41e522074b0709ae0677aae464648ca520ff2370d2c73a6c52e5a99aae2f1f))
(br 79
(k 7 13 0x76a2eef25a9cc4c4de26444ff25b174191145dc68b1c2549112a4c19b8709db153f4a93063245c7fa6f131833378899534468a541c5ced22e465dae1086cde67115aa6c4b5c61ff039b9194450d2230738e66ab089acdc22267741de238c778c92143486bb486c466f1b17a44e2e0f2b1a731516e50c45de2844866e2235b779ac90862c4d438ba0d161432dace361de7ea843bcf27eacd5723)
(br 156
(br 65
(k 6 9 0x14b22236929445faa92222cca918aa191370a2cda226a1a2c48d1669aa51a4642ad17237ec849ba3ea19112972989863182549de670d)
(br 58
(k 7 9 0x4a434e2a2a4d394b8489889d052986b9c548ef2cca93055673bb41e28b5e919286061a68b38c50a6e4222ccb0da99a6e1a464ab39d66ff1de3bcb3a58b38d8438feef2cd564845ebc45494ac51c255acd1723)
(k 7 9 0x23273a46fd08b22a817eacc6595646ca1c8d1648d669faf43fe263b59638436a66ff26eed4d923156ed59c0c48cd64c891a34cb4e848d0e6b508699432f0549ad1a2353b234589d0d33593a8d4dbbc889c22aca16a8629b43c88b50bf54a2461328b8a9ac89116c54688b196972aca12cd7b21)))
(br 65
(k 6 11 0x1072cca1841dfb3334d5250c8390750e828a9157ec8d1620f2359c842f97e658a1232c5718cba1c5c8ca4294a2e26e9b20eab32e670d)
(k 7 15 0x2ccef2fc779bc1ac91aadde275968709099e0622e81a2a86ca499c645f9cf211de870da39d66674293a0db2925a83b84ab9fe69c85529b22a83a1a4552d369232cd158c8ab34c59c8e121672334c83afdc21c65fc5d0d788b3166ab3c4d320ebf14aa19672390a2c4848abbc5f93717a19096285f9e2a586891aad667f))))))))
(br 113
(br 137
(br 80
(br 69
(k 7 11 0x4a413b398c92f4ade22574d9bc44959358093e4bc95d34bd87bb43f6562347ea66424dd0f5ebfcab92f8789ac6c63cac60c866ef313a52982222c526e958bd90a5b3536c5c5e88d2f6427e86d2aefd4f8629b4fd274bd9ca1e2f73745c3bd5e5723)
(k 7 15 0x3a9e64452912e53d2343d7b4cd0f351e73f5497a2670f19cb7779ec4184e9ec834b92318291a1c97218c70ed60a1c76a2e2a4f69799cac9093e2a51515263b050e4a53513b111114a65627e6aed4bc6c4f8874fc43b04975487996d0f779014458e9b))
(br 98
(k 7 11 0x22c16d0ea92229d0791bd164f8ce43c3c2429f3689b429114ea3421e5621c8b7784ea1d7a13e52cac72a6c8894a8b8bbc445d3eb523a44444656ed548abacf2b10e4ca2c476422a49d9ab2d3e26ccb1113691190a2e2e4a42d6428cc7447642990fd4b64278ac5ca97)
(br 143
(k 4 6 0xb724272a5c25cc7879215aa6ca8879a5e6b1b)
(br 53
(k 5 8 0x27e8a89f2af2b1171fb57aaa2e468d22a9189fc74ed4dad49b89b6396e48e2e45cc148e22f1)
(br 170
(br 44
(k 7 11 0x549ec4c93a832464c8cb4ea1c788b53c4863c636234f165a7c4d612104872c64226a3b5533728297a3ac7246878788ba74a95f87ec751178a2c3390e6388bc05294856a1829fc751178a6c409da31d174851a395174d89f31d6e4a446c44ed5491d257117e8728daa52148d2364d99645a766a97)
(k 7 11 0x4d4bd3944ebbc395359b890a6b374f89f25d8f1b07f25d3e25ceecb2529b90991872a2ea522e9d236a22735718f2f8c891995de2a4a525c9190f528814b9826514a4b89d60a0e6a8b26e18337908b52b6f114a4b983338b83066e97c74adc5d8e252ff1825292da6c5dca9b))
(k 6 7 0x48529202949de25e43410ce438c75288b21d822431d4bc3c9085352f2b8884db044588d95a5e3af1))))))
(br 95
(br 139
(k 6 8 0x2750e0766511b154bc6c438591cb434bb2c43952294feab0812b7114b84ca05118a84c95b550da568ad65d0df20a9aaa0c9086d84ab49090258b94446aa1b509a1c3e468b)
(k 7 12 0x8b7cd551d3962a0ab90c762214745ab61323054a6b474588d222a927eb72c851d16f9a18424eef3405431b123232eb7684d294eb8889d54c3c66a8b5e8a9222758ab9535550e468b2224c9e6979084bc75ca12350a147f28691a2c91a1ddf0f29a4767e729f212e3f96af98d84469a919f2a95591110656be5d71f))
(br 144
(br 75
(br 70
(k 6 9 0x48cb3113fc8bc74287412ab118b9fe9f0b74562e4cd2b7fc0422b1129f2323b435589f1fe8b4c8268f28ad0e2f0f1fe88a3a8c9354761e1e4b5a08426db412871d26f114491943d62f3)
(k 7 11 0x265113e41e58ad51354292312b0f6a834c4499368b1062ace1ed512a62c4491be4bb3d062bfd6225472a148d90e8b975f2257093fc91c3dab2d2561fc9b2deaa46d2b598a0c5c12a4d15679a0a2b0fa188522e7922e5d62c748f9197f855bfe46fd))
(br 85
(k 7 13 0xa92467f9fc8b0ef4a93e3f955285162549f21e91a2e8e571fe3acb30b38ed0e1e464fd919511ac0f246cd5512c8d755247430bd3ca866e6728e779434461e222c125af98f8a3bbe46871353bd1945a6e4dca3d8557918b6aa4475113cd46a61f275d4421c7f42b948faaa50b06660b521442b95f260ccc44a2e8717)
(br 80
(k 7 12 0xf2c10d53e4ea0f28dd1d5543e2e94cb4888f345df20eb2d949b47f89ba7c838b9e63fd010da8a9d73710e1dc6721d164ac8754c8e528d123465fe314759c61e3e58e10f75a7c8754af4889fe7982c5325e99c2a652b721e46fd)
(br 90
(k 6 8 0xf31371711b4f88aa7f174dc74235372908ba54814f9293cc20cd22ec5d36f90608837c974ce3fcee1dd66136ff27f1d22e95a468dbe53e99)
(br 120
(k 6 8 0x2f49b058cbd163fa6448d0e2c46b0834586759a153227ca95ec444d9d617a9f2229b3c88b0b3acc6c87bac87a6d1b17)
(k 7 10 0x15ad5444bd08eb1d66951438b97a8a9172f5d659a7c314a1c762e2226d2871d79a6c4d9d605d60a6c6a8eb5eaa6aa13679628d53e491bf454af632831d63ae2e15263acde6214a97f821c62a87174d9e426d8eb30444fe1e55531517538bbae1e2cc4386b0fd33ac456a1d3245c8b9e436a1d3e8b0d54462e256b325611667a39ae521ad7a43aa6468d))))))
(br 88
(br 75
(k 7 13 0x405114248c92388bf47e9e610a48d564cc3e6a06f4698b0f3ac889fe91bf656b3080bc48093595c249218a4acbe791cc95204849e2528f28b878f142484a22446330f75c5c46517808a6c4484bb453657178791925709256fd79b1c75a1248c79aa31922e80cb53af92468d92d63896a3a9b3161e48dfae5)
(k 7 13 0x46acc8721e2ac9bc6c9b9571748c52891d75353cc3e1224680c3dca1e695c644696652c3c338ee43c8dfa0a59b88d1d4ce63c3c0cf0f0b32b4697b1111a3ae6a888ad52a471778a2c44519167094683fcf996a6e3f6472b3cc439670f5080bf0f45d1643c6759cd487b95e21f23f566671f28755a1443d8e12a7ca84f15b859a353622eeb22e43cfd5ec8ca11fa879bc50a1ec74590943cfd3e50e9d))
(br 151
(br 120
(k 6 9 0x10146c5e9ca63c3c63a56779353bd322747f3ac8b12b91a1cc75ec4446a3a9a91d4d45d529153ac27dd73515145936a58789ba7caaa0c5289f75c3e2317)
(br 135
(k 6 10 0x22c9f1161648aa04a54d4469153cc44ff170a1598bd1d64dc5cf26711645d3646d2b59b1c5ac45cacbe044aa49b3cb06ce87)
(k 7 13 0x549fabd11522b1780863c544389d5ec8e22a11179488ac748da2a469154094b1780ad421d42254a9395062d83bce543a2e9d246a9306664e501758609d7116384fd4477c044396e638c78f98a830811aa95246a995875b5461275de19d7a4458ea17e8c70e54c9dc7798e8ba6c8ba3675a7d6b19)))
(br 158
(br 67
(k 6 9 0x11f23f094cc4a62e1431747df32d236f122a0db154e42a6ab454ce220c5788f2ef7ec8c9a8ba849e691909305da3051509b8bccc77c8d1b18a536aeb3cae230f)
(br 60
(k 7 12 0x14a549428b2228aa469f12a43c5498a50cdd162462a62250cdd3e572462f61e2f4a11ca77a6c91a2a9f9b99c1cb295a9e2424ff4466e44646770a53b51128488abab311a7ea547f901769019492388aa656405091e3110b279c3e6a1fa87a95ca9725a26a8d17494871a0a961222a99aac52ad452966609ab0f80860ccc8aa673748c5989f1365491a974e8a9284ae23695a47552aeb33fc3e2317)
(k 7 10 0x4cc789112d4a19b9572b1f29b96a55c7c36888cadd62147f559155ac5c3e62e3e62a5552b13f454e533256fd88c8c54a1e15d5623a2662f015a91d48c91a2e95d048b888cae1f67117968fd8787ec4646b31093e58225709a092343e231f4b827e7b4baa495a3645e5a91adc88bf54295)))
(br 74
(br 179
(k 7 11 0x45d1f22e4253388880a23334e63b3723e2ac974262f2d0c72d60230666849fa2d4fd7f92d2d425e56eb1564bcce2e39425e667ebce3f191161ec9f1bd8e3f4c14391d4448eb948e84d275e735266a1c5c535021e66a5294d7694d88cad2f0f)
(k 7 10 0x47479a46304639354ad2eb30ed3ca861f191231e71f4b88cc7d235b896a5cab0a26083fd44ba4fd02b508596a862ef91151828abce328d8ab2851946c92c562e4d4b50f24554b1787c040838fcce32272a2a866e22e793f6462a6c70f2ef4ac6392eb31524ea861f11))
(k 7 11 0x834ebcd154444ae224cd2d7cc7c257113e479c7e3278c6c609337287ca747cb94c18c93312e8acade225c5690aab2865b1725a5562a1528d1394cd52bd28a9991f9ca76223bdfb230f1454c1a19353c92d05d60cd6aa26b1979a46454c17692317a48d3b3909d1528d6391f5eccc5e91a429154ecae230f))))))))
(br 143
(br 117
(br 75
(br 65
(k 6 9 0x4aad4790f2a90f2848b529a958ca6a6108bc2479529fc232634a8f28922e90917849294d521242bd45cf2c51da7c8f9528b34c88a8c584d043e4bb511faa8c457a9d)
(k 7 11 0x4858a4453a274fd58b9c284f23f563230ed26aa3be60623e560fe4cbe44e9523fc44505124e888a6a8d5898ae759c3c9aa3246c909e41e51a1e57b5144846c851905e9e5ce8cbf56218c31a54bf0f25051931acd3af30639669d9a8fd2765625a7e9294ecd52113294cadce25262c0c1e58a8ccac9693b357692b40c234951e49d8c89d2c479a0acde61daa92d43696b2d1625fa75f301))
(br 71
(k 7 11 0x16a7ca067795c28ced31542253015a87cc057e7713576a230731c5a9562d55a14252d3d5ac8e56255071712909d79c44a5d062e2a32944442686316974186896a147eaa2790f6a0a74c19a896cd440555969824a54184d0c5a9431ec5197f414ed45f22967915188a6a950851e5fa1ccc7254f94eac656e7)
(k 7 10 0x515092233f76aa473911868e715e7e9d20e3049d73876a549d638e7294a1232739825aa64ee3facc2152a40c76aa57e0af471071739cfeab1234bdde1e6bf2ba2e838809fc3f9e618e02bf7383b56a73ab473bcc4c8995f8f95a852c84f973c04eea3)))
(br 85
(br 88
(k 6 9 0x95a5c212bd25a84a552efd12e778fd1fb354856610e5f1174244a656fd4790f1e72126afd59a5d7a7911545d2e0c68f838974a856cb41fce118e5a8f7c879425de41ce723a79a5d6685)
(br 118
(k 7 12 0x3bd47091095e935386061b5de792229c8878d8839690739c70c0c4a90eef3cad44b8958e799c447790141d0f9590781ce4f226c9503acad36878d903464f93849a91b40cf612657019686d1fca6a46888bf38c3ca384aa47384bcad033bcf22a470953030b3c3cf2a5bbd0ec1)
(br 68
(k 7 12 0x15c84c5c7cb9c3551d44566444e140c8bbbcda1ce7f25d52213411173f90f45d2f113857a791827c9c2778b54097a1b4b508388a34bd54a1c384ae3e4548f2e1839112a50e444e11c288bcc234922ec052e950c6212818ba064b42056b51425f254821341444da8777a8c4ae0e12ee112f4179859c6c79d6d07948569e7414a4bd8b90f12ef38886d2f4236815aab45a90a3a95a52cb5f321)
(k 7 10 0x4397e8eb844ad7a10f2b77c4443be44098288a43171153e5463e48d5488bc5496be56a2a46d60869a8c43b0411d7e43aa4ea06d2a4af372067091b10f2d7cddc4ad2e2a50e5fa434708aad4f284983171522b45acb4c17cb9cff01))))
(br 77
(br 115
(br 124
(k 6 8 0x43c36c842749ab961e16243c3c809c2b59685a9c32d90cac9692da592d4a97e12a2ecb642275631b)
(br 131
(k 5 7 0xe1548812a50e3f5014452a12a9d3f562214a925e432b)
(k 7 12 0x13279c851712179acc86a22394569cae108728e521fc2eb1dc30d1ca63a5701968a30b53ccacb30a5cae02c7226e50da2e888ad4c743941265470d9c9413951725276b1e125153518b3934c44529a5cadfb5b1462fc2dd12a3948c770879a5729504c5908564da8eb8421e5290b14b17ea1209d484b5ac89521d532b097908fd5898a12afd4ebce233f)))
(br 105
(k 6 8 0x11e474e137c1c5191160a0e3cd07629dc8892b8e92b4348ec0ce59493f4850d2030326aa3b95c2394a9254204be37a25e697)
(br 90
(br 118
(k 6 12 0x41ce25095b0343486c6459a0e5690f9cc042bb1b8c9df1121e21f4d45507959de2731581b8481a1a8090d31e86266877797170b04a6a522b50ef9)
(br 136
(k 6 9 0x7f0a995a36870fd5762e2ba7ec5e268d87cd2d0f95c044c83c90f51448a96283d8c6469073e4bac74ea0c0b687a2487a750e0f6952252ef3)
(k 7 13 0x2342d91af31ca46ca51d10a418fe5950ee10bf3d836ab48343be4809324049979a3a12f51e72ac9394651d4a9ca9d24272b15c221c7f14708e41cb4a0a972543a75f25d2028e83ba0f2b48480bbc8ea9a25e8ee57087f0e18392e54d4b5654743a7490a25f26f2022a2e54848ea5292aa2a0c062e25de613a27602a32fdf2a5)))
(br 95
(k 7 10 0x84bb4848a38ac5c52a0e3b51d8a90136c0c3b5463f84062e7f212385fab14ba541fcda42546f91f245dc23e4e18091d58b944b5f245d4a20f5345dc2515091f270cb50376aa4808f345d2a2955245494a95ca27e8aa0f4127e83c461a28c43c3df29d)
(br 135
(k 7 12 0x1153050e1e463c24a910ec1a6bb48d8b79593246c6093a3049d809532b43c44256974a8ea4c842d544ea3d0ef928e112a9223150954e87954c1cc13e50e5b8b7089a6a1c3c96e2247ca750f531827ca2b47638869f33313a44a8ec740d2ee116e454f90794493ac14392ef3)
(br 140
(k 7 13 0x2a4a30ea628874ec045490a454f95193af310d4850a2ccc74ea3418a3a9dc3aa1d522667ea1d3a2258e830f322e10e4ac34ed79ccc2e8ed4aa0c3c8f340cc70df334a9471d448c7152729e472906870f39987b8e906954e9331fa4cd3af31fb1d588832061dc2e9e4818bc0470b958a97)
(k 7 10 0x484c74e431e2683117574da468c17686d2a43c906c74ec0454828e7e9d9c98290bcc16e6d4e887549463e58e314709f29d1f2c7418c11665d13a274baf90b33e53a54b86024a458be440cf258a26e10f98b917958e123b1789a0c9a94781a5640d2b4d5da10e5d7c9353e5c30123a225f246d130ba89314b170b952f2d)))))))
(br 141
(br 89
(k 6 8 0x2521fdc2c725c638e13956a3e4ed16e7cb952f2d1215b877639474bd2112a3c9f2e5242f34bc6425d7aa684c97a978882c69a4ccb5357c9e70f)
(br 71
(k 7 10 0xe523296cd469a1e10f70a1d6a40480d550f163194bbcc5aa5a2d4c78c8c787bb418a8c9a6b586825e7e8aa750f5e90f63c4414763cb56218443a748498eb15091952c4e8fe955a8a39fcb55fbe4888c7395824a470a5b35838a1a754b26a96a54bf21296ac5f2e7)
(k 7 11 0x87a5c508a9304f9738996987cc04548f93054319222628ad76ad44295a2d532509293e51131456bb552e743858b9c2c5217c92197c042c5f2e511258bcd2e771153e4fe1ec7ca067f2c49d438e51e7031dd2ebf)))
(br 149
(br 53
(br 115
(k 6 11 0xff01444fd07f80a2333088d2ca5ac5fb231621dab50b5a1dc29d8684a8c74ed66233f0c10a8d9d353850e5d5113fa7666202e15aa42f9)
(k 7 11 0x7ea7422f333f53a87152b72b659b1c2750e5b8ad20d8e21cb71154262e5b9fc4e9625bbf6468d266182c7808fd378872dcc7418f9107179684ed146d0b70b2874ebf646a122e1fa83638c7096d653d91c5d1e13af90e57cd2d23142369523f48d1f2e14e8e6831158b9c276a461fce125aa97cab50eb516ed3))
(br 61
(br 75
(k 6 8 0x72b14b118e72862a857a1fa9d1fd2a1fb0f0f34ea03191f32d58a3c1552a3c88721e79308630c65ec644452afd14a4457aa94e98a83)
(k 7 12 0x21cb7152274a94396e639071907741cb7378ed3149d4183b96e6d3f646a1107918384de3864695479234390741ad4384b54798e0f25f0f25aa3c224ed5493a83438835bc3c23a9d1fd454a8792d4c11e6095889f333419073e61e9dac8e13e4a52644e9ca3aa565a0a5be53a871e46089aa0e63384b73f53a3fa56021e43a9e628aa5addc2950ee13b1141a1d52e7))
(br 29
(br 65
(k 7 11 0x30462ad4a9088aa4bd26a96a32f999a744b487a5aa92d5da23296aa4b544851304970c6305c2874ea541ce83a752a34d6e2d4a906d889c260a750e3b44ea1c308b7448bd4ea552f3d04ebf6464bcbc2a4a51f25ea5d1225d8b21)
(k 7 10 0x1524eb9c4c8ef4ead43149d77a84254874e87125280bf562224405213cb14465297ea021ce91bf5cab13ba5c3154243ce74e8a8be4c1132b5284444e14e88aaf542799e8d33b47e9a616a8741ce7708d339cc69d4a8850bd839f29d12d3f50a43d233e53aa112341d3a790e2212bd3958a31c455095ec3e3212d464e7171194a4e7237ea5d628f))
(br 88
(k 6 11 0x39d0ab30c74689d31d423e4e51f32d17a83bf5ce8f12d42462b94405ce8ca5afd3b90f17a46c84c70ee3c8bd234e6fd598729f2395154257a7f22a96a128d3148798f1922279923949195ebf51e97)
(k 7 10 0x1fc275fa63a0c84a8a45d8e445017ea5c11ae7598b70fea518aa12a5061f25ea24c54bc84638ee4842858a7709d1fcc552884a22909757a83242878bd1fa8798e8d4e8490bda8bf50f4858ab34b843d7a9d10f5ea8422270bf6462b4a1a6d2d1e79)))))
(br 165
(br 53
(k 7 12 0x39cc73bc205115ac5c2dce173acc5a8ed424e5405de16a898bd3481a3a889da174e12d4b12262e28d1173cfc8090370a3a888a1768c7395cec10a12027293ab58b88bd44e17384e95270a8443843ab63270ad606f90ad868b77c9ca1fae759939395de16a878185a93a83013b6d36952e1969fa14636d0612ad16a588e15053a51b962f23)
(br 61
(k 7 11 0x39d4d3e47cc0c77c8c425ca31e023950177d6c778efa691d1013b90e5bd36a656dce23a729dcef91c4c284b53b8a9274a15b98e0ea72a5479242314e172c4dceb318e0ae3b90e5bd4c3f52e5bc8e2683)
(k 7 11 0x5aa24f9142c12465f43bbc439034bafc568978e9237287ca1a72c8e861ca80b9eb60978e8ef76d349fd4d23246e7899dc404a9469422d5321528d0b58ea54fe4b4c143d010f938512e54bacc31d5312e43c8e2683)))
(br 173
(br 61
(k 6 10 0x404728a0a6ae51c2f931e02e71393a8435c32f2c4bf72c8c7396e34d2339e722cce74860227e9726ae772c4c9b8bf10d3f546d33b83b97ea373854afc549cae74392ef3)
(k 7 11 0x8090aa11ce5aa6434ce74a8469b5334e8d345d327f1ce5b889adce7598b78b873c4d8e83080d056a7391506d4e8e13bd6b411ca4e983191fae7798831df3922ead0ef4e96ae59190120c45d072d11741c648aafd2316a265ca3e4c76091731d3ae799a1c31c91c5e2a1427520299204da3ccbf2d484a5ae77c87715c40c5c8c8fe5bb9c444ee739011214461af35bb4d12a3))
(k 7 11 0x8777c3c3a9ca80b9cbf0c725c87878e541cf94fdce3b142405ce6b0953b60e17a9d2a5ce12f70a74a963a0ca68b5a090945460c8470b966e1da2a5c2754051d09770b965a24272b0490acdce5355326aef87c4c2a4b616c384ed43c05423956a0fd3165ae54b883a1c9727270c744d602306829cbb49abe61f03))))))))
(br 98
(br 53
(br 145
(k 7 11 0x870437ea844eadc549321dd428b26e3b9ce5bc7442836a154220739518a322c87549d42267eadd162f48b5084e4fd7391743af42ba2e8b4e85745c8754a0c1173714d3c96b172dd460e721c8b4e5e2bd16e45b853a242d312d107213f50a4eb9ca0a4270ad532e50f14e9175a878aa4ea06d46a756e2d5421e2ef27a8a957438f15bc4c88a1244de20da8d90c5d169f)
(br 117
(k 5 7 0x435193b4e70a195a2a425031424e9532b8cbcc4dd0625f1923284cdde61fb193c450c265717)
(br 138
(k 7 10 0x2d62337222d316a9b8f15ba3b130b5a38d38ec0c7792f16f2b8c8ef20250a232b69bcc3c4a134e8e2f4e540c9f9b890c4d6eff04acda40a1488a2ca39b83beb665a57592568112b9bc456a4dc88cade317)
(br 89
(k 6 9 0x1fa90c5c5bc4c8d2068995b4ac4d87ea42674cd2e2eb51137f815246d2cef2b8bbc44691342888bf52109599e2e89ad53245c5bcac4c8de4e46d5bc4d3ae7)
(br 68
(k 7 10 0x16af3444729e2ff1e3171523fd11699115a8ff0a995c45e3130a5cdc79a869b7fa2e34e0622d1716a671525aa1cb78988308388bc488b4c4eb9c79a3a7686788ad6573f222233091a65ac45e6444549a7217f845a0cf125220e22b5222e78b86996a870f12d48e22d0717088a7de2b709b72b9e275b)
(k 7 11 0x4de06102d339de6143293b4e1136e795c342845ba0cd339e5711094d854d4466f170ae222445db373390e5bc4c999377990d10ea9152b59585a952872de2626f333cc2d5e62a5fe1430d2d49d73caca59a7030ce34d0e5bc4e7e7b))))))
(br 63
(br 137
(k 7 11 0x870f145c5c17a2f4f29795878a95168322e7383ca04bd4b831a5ce78d872a5c72b9cf6246d31e51745a3c256f18b88d116f15b8afa463fe365b4bacc0e172a241e29f7fc5445c8e6e2d44fc8d0e2cc5ea065993f5114d76929bb85397d9c27dc30f4b89773b2c43478a94294818e9ff159b9154391112da6a9459ad62e394a908170c0c40acc52903174b8e52a5ce9b)
(br 149
(k 7 12 0x1ca7395b5ac042d6724e5fb112470917a45d3e4dbc4294ee5b9ce47511073a22894baf41cb414b91a5aa64e12ec8445878a2d522f43f62eb34e859a3459a0412d173ba94a0883908ff78af52e3b494a42ff21ee714a40c5c5361ee14d9e439d9629a8ac3d368709b789ce1dc445093baf488a02246792cacc5e8ee5985d4db952eb1)
(br 101
(k 6 8 0x4544756b0310e3fd117887921d2e435cf1b28e1d48b9b8b327c395c3034b89f222ef4387773c8c588792c4ce1fe88c54eb9b890c443c93ee14b9cf0f)
(k 7 13 0x24229478a425d8bbac48d161cab18d9d613a395631b3ae868f03b93f2143c52a22394409e4b1a6c5e6643452c8424280a95158b9e48b9cab18d84b9a6a5456061e317202589e225c4b9ce78a96431ba1a6c8b8b1117a5ad4485fe8bbc6361164dc84908b1486871b22eeb8785289772c844ba2e7908792172c6d2eb191acc4c843c8cf634c58a6e4450f438909e28d8bc8d1645dd6ef))))
(br 153
(br 75
(br 79
(k 4 6 0x13541cac338de3c5212e94619d0ecb)
(br 94
(k 6 10 0x23a889ff211e2b1959dc44e361ec6f11950a82789e478ac6568f1193c65628e3a0df1328c70a327987b2c7fa1e32e2e46487486561ec25cae2683)
(k 7 10 0x41c8c8ef2b3ac908f2cb1198ea024648787a6c242b52e9214b4da7ea0c4e626214b52c865cbd134850623b2128cef0d23a32e02959174049592d80ca44050f4d996e1368808ce9cc4c7e90ab12566592d4650f4d9e50303102354ed0d58c9449090317123528836a889c0d2b76ca4f22954621a9f91195bb487b550ea9)))
(br 81
(k 6 8 0x7707721dde4060e7b11740d073b879a1e875487721c7896b1772a6c41c3cc8d117891721c3ba656acb)
(br 67
(k 7 10 0x2f49b0810f6ef509193c4d343c70b95368521a19dde19723728813bd4211370b953620f1b22a3b60e9b4fad4419960f665b85de16a73a1e91b85ca1e248d0f88c6c729067b106cb5ea7441e3695923202ed22648e0f113d929232d53b4a59a687c44445a687c1d36a9)
(k 7 11 0x41c508709742d50f709e4b1728851aa7690f3c54a795499c2c438642889b67e52890cdcd3839dc4097a4d8bd4e89b1ca205428508ba05423947299d32b51ca39d7a9d898813ad628f065a34834e9114552313690c1d6a9f))))
(br 163
(br 88
(k 6 11 0x8723cb30919fb2b26c48dfaef26e91a1f0750a2c3ac9b8b9212064b4f13f6568f26d161fb2b1168d8a122e5675c1d7a2132b43c9b728849e32b4b48d96c81a36266572143c879da8bbad6697)
(br 67
(k 6 9 0x26c2d62f2b12e5a87ea5c72ad62ecb2561525b08e2fa2e46ef1117891b5a829cad1b4ba1e445a6164549d6470703d87b26517237788b8383c5172365850bbc32d2e69c1e5657)
(br 60
(k 7 11 0xb543ceb1c278cf4959df4b22e1fad39497a70c847097a4d887af54211267a5a3c8a901396368b8d52031d4a440c5ca5af5fa759173842045d9a8cba5af61e2951d102a0c5c46ca42f996598cb4ad06bd136e190a5c4e8850f195a4687a94a145836a2c52dc252d7a9d4792b3f4eb43c14b17659039b84a5fa8f95d2c32c65a962e3f4d5196a5948cb21e95a0d7a70c852e57)
(k 7 10 0x9d26c9f1093c4e142adc598b321f034d99c40d364ad1b3ad662f4e12d4f121ee565a5c4585494a4a51750a2dde22c8d5992b41943132469c25bcac69c1d3628433a6c10a46acd3626d3eb508332c72acd3246c72d062e395c20e559a244de969aa12835ea5cbb21))))
(br 173
(br 43
(k 7 11 0x2430702d5074b6588375c5c22e2e3f642484ef9c9214f83c947413c5211cee12c5cb231174590745d2e222fd22245eb2a5ad50e2841fa7750a2c5e966975884bc1c83c8c508a183c44ff90cac21c97299664184ba0cb610e3aaa425d7a0ea8754a0cef0e74eaccf622ef134c9c9ca4712eb320d1713)
(br 137
(k 6 10 0x9712e7b27c3d8d32d4a14389191d16ef11617433a046f1e52eb316e0f240c0440b952e0e79c9d495a2f0116a9f25a948e134ce79ab950e39c9f0699cf113b50e3c521405393caa48bb94ce9b)
(k 7 11 0x41d1713626cee4b9074384bb9562223392530116a3fd2ee590c6c28e0e197214f82062e9727cef72c8c22e9b3382962e8b22e9b3b88ba52fd4b87f99c7f8bd384f2772227fa5e4207ec5cee8b101425115997a909233fd177ea5d6216aa13bc548fd5089f5a9dc222d321ae783852e22b58ba6d0f2b)))
(br 43
(br 193
(k 7 11 0x4e9e29692173a6f1308cd3d37097a7a6f6b89a2c20e6e599df4b04d5c2979b8e723a94870c3d2d9aa5c4588b40d174bcde2625d1d39c8ec3cff14a8ac5e86cb094d0e0e20e2eeb1070ee419ed4227c87548739ec830e12f51e79222874e82051e7909d88a1d6a0f33722a75c5d16474bd43c8ea22fd2022f6425d1fe4863a3f62e484eb232fd949e4870bd3951e224811fa7959ac52f2b)
(k 7 12 0xbd2a626833bc44d2eb31e681883cf477d2e463c4d3284969e2b325a40511698851b542788d3252bd3ca3c76a0e268b2063b50f10e45d2ee73c62648539222909e29f1e29089d28dc2e51119ec3e46cb0f1918a32c6523c44bb9c2f66a25c8ba0c3e42eb))
(k 7 12 0x8b9218dacc21c8ba468ba591775bbc395018ba360ef4f0ee73888c3d2f3d91b2c9188ea1f3d8dc1c46d234588b96290c6c8ba53034d876c6d031ca4fc8d9737065c1d1621441e7a3fe969f8a59b9e4ce11acb45c9b99d3e27c8aa2c8dc1d1709b6999c599ca5eb9d1e1671b0e53c93940a6c2053e8bb2c47523378f28b4b847c6cab9a68aa6d0f13)))))))
(br 118
(br 90
(br 124
(k 7 11 0x4fd1b50495a374d10d8d8a1c76660e78d98cab236879ce7f95d4423227e36632ea9b2d0ef99a4615b2983a8c9492991afc156555370f9991913f2d4a636282ef1df4b91840c4dc6e8e445cf5925287a328891b86d2e5687)
(br 134
(k 6 9 0x2568da5e87050ecf39a09422b451a2671a8ca40c3151d739a094d1c54225699c3c51d0f1ba8c642a30744d06227514f821ea32b46de711)
(br 119
(k 6 12 0x43c878b348d078e84dd367923495266306575921e97ce62ae12564b63b0104ab84a12062a23d1244d67192269794b9191521e8f2865711)
(br 129
(k 7 9 0x16743ca089b96860a5b5f8986596683d1e3628e306676925b078ec0444c6bb390726e5f2853617c96a2767285532908ed3d6646c8aa6c6b9b8c10ef232b315958599827728294a1c4e8fe978989cc748990e51ca60ee1)
(br 99
(k 6 11 0x1398c8a7a8e9ba966b88cac4796650c8f2cc4bd672b80c6c46d664a51d46656ff41c4dd430f2e122a874d90723cb38d847a1c47b86570f)
(k 7 11 0x8cc4d0711335c448d91b7fa0e23ae189acc8791b1831343e023ce2225e324544de2687b0489c1dc22042352e9d21e7f1ce6b0ce4b9ce3584bd44e13fc4d6620e671fc80964a125a286662ccff1320e4652921e8395d42870f388a266b5488711e59a04a121e4e62a83b8456d073acba5691b3ad079cc04285064d84795c9779c452b2b))))))
(br 96
(br 137
(k 6 9 0x9f2cc4396f0d16e99cac9a8a9709e426a86a1d3a9729a439417989f2dcef2a4ea888b70eaa925a87a673580a8443a561ec549d566e7)
(k 7 10 0x63a74e721a598c7434418feb34ea5c43506a11034485ba0c8f509ce6b18e31cab8183aaa60e26c8387f4daa4ef8791d206639531b1364ad52779599ac3e0212b87bbe22709e499a560758ac0c99c1c284eb1b96865c0d073be4612b54c1dce2370740d2b13e4d942ef39c26a79568da3bc9b4ea3e1e87))
(br 84
(br 80
(br 53
(k 5 9 0x4a61a889194ae12f33fd0323288a132312d4dcf64b5664264713)
(br 43
(k 6 9 0x43c92a530310755896c1cef2fcf7330954a5119e84aaad7e1df471df0fa5c8c5992e2f51648d2d21e80cccf71321e3693343d0e10725d07338986d43c4443ad452d3dccd2b2b)
(k 7 12 0x89a0e5284af4379067990e952268da4641c36a0f1b2264052948ca383cb44b60e91c26b61b4559363dc1c8321e8e21c5f95146c466ba794b50e7b1ce3b90ea313e4d89197d0e67999d441c831066d106ebad87b12e7913645afc87a383da5c2468797c673da1e669d)))
(br 53
(k 6 8 0xef43c4481a26e122699859bcd8e758ff167131e67fb1c31cb795bad1b191fe81896bbe46ab21275909918f940606bf)
(br 89
(k 5 8 0x212e743c7f111384919fd1a273011ec4feb643e8e83202758c88314d448528c6699cc065a95)
(br 134
(k 6 9 0x8d88795a270f08795a26e7252bf26e43c41a56565fc64a8889b9cbfaa887266bf468eb1065fcce331124653551878a8ccd7ee1)
(br 161
(k 6 10 0x5fc1d13146899235fc242b9d71913983a264751b7c91b27e7cc8e123e4eb8cd848490f7585fca60e46d0f7cd444d9d683a6a46c8ca5b0f7c9de41ceb95c044b5238788ec3c9cc8e0ee1)
(k 7 9 0xbf226e703cc960221c7f8887970c3c88877c46464ac9b246ef87895c3c3be232343901384e711184c8e2644487b84849c24fe23235f875c3c87a6c878794de46ef2064bd338790944646bf077cb69a4d6b643c8b91c4c8f55))))))
(br 78
(br 95
(k 7 10 0x1d71914156a2d1104d6670780891a6e7f26a404a1928e26d94c0c4fc94cde062528b91be448d0e24687659372dc8741c94a03334d9032231348c9fa2651e0e91ca516ef1193bc75c1e8e3ade63ae1ebd)
(br 115
(k 6 10 0x43ceb151839d70120e75c44848eb88c3426d0e1fc4d9d44da1d2a2a32b41c58c6cc6f910d50c8f8d85461b5b3ae56c70d62032d2470943d2a5890943e26b324a546529c87f8490f4e632bd)
(br 80
(k 7 12 0x83c04f31c23857b452264bc88a5313849138a88d252ef386463e529236899df01226e1969b4a30e112e9b818e14a841b857a1014a51995a3c91a1c9b77ccc8391a254b38c96eeb25a9b883c6e6a2b8830bd58870a2d2a8f0e15e89b779e68e0bd899ec3860f2b080a3c873dbbc709de7ca6e670f)
(br 135
(k 7 10 0x2aa9b2cc48d1b708f3384bd58a3c70919384e3131621ed0e404e189a345981863270a3d2a4ad0e465012565ea1ae189a0c7093e26c0f66d2551ee18189b2be70c1d8e1fc8391ce10fe3892b70a3d7a13351d1e7b1392ca6dde79)
(k 7 10 0x4d4899c28f1014a91b4ace15887f38626b3065bbc58a2c9f3388b7089ca222cbbc238d64e4be8b27d0e1633508f81a1a59b852f231d60d63cd0f0d6391312aeb25e27f2b7fb1d062cc22b2b79a36c73ac25489af51e86ccd2f19)))))
(br 132
(br 63
(k 6 9 0x2fd374ac73c6c9a9374bd7e73c4ca1a5e1672f8988f2ce3611eeb95c3c959134dc89a04b19a84697e8b43c7cd8443d174105ea2d5a87ac68723)
(br 81
(k 4 6 0x97a2639e466b17e83877afce7898e741e475b)
(br 99
(k 5 6 0x8ca1f2b23625e56b11ce26cb33be8e0f2f339cd72f)
(k 7 11 0x10346cab8579bc4c89c8c2deae44cae44d0624713839244be3251e462845720e6e48d7e4dd2d2fe0eeb10e5ba0e2fcb33bc8313d8da4707a38b73bcaf0f0478ef3c90f4715e1e5f93510eef15d561c4469ac57509b48da4648e1e2c4610e2434b3469249abac6dad887a6cb74643c907438830ba9b2cc8f4a8eb48d7e6112b43ceb83ac68e205131c495adc899d687c64ae97))))
(br 138
(k 7 11 0xf913940d047ca8443d2377c44878972865e4b4a15188d1e645a84978990d3bd7ee1063c655a26e5b93f63c652a11679a8d4212a56a2d7e384a504352b4fd074d8c88f43672954b9847090725d2a2232b22643e571920e44d072fe7e41e56e15e9510bf40a6ca108f9cb860621c43eb28995c2fcda87c1c83a8dde79)
(k 6 10 0x1d70f44d07202708a11d625e9b014acac9a90757d35809c30310744e827090f41e02ef20e8c87f4648da06958a5a1a0e9b3be0243dc2c7)))))))
(br 88
(br 153
(br 78
(k 7 10 0x3d9de6b32c4ad7a2467b7797e3e4729df23358952f59687202166561d6bd5fa5c285f210ef12fdca1fc974aa6c788f12c929574878eb73cd58e3f4ef4d51115a2b62e3ac977991739ceb194a848e52bf39c9291548cfef1728bf39d230f35fa1e91c447e87fa2f1548cfef10b4cad2e8aa47195e92312a63cb431cc238c641fca250c45cc72b9692b8cb9c43e862f475d0d2b8c895d15de4da85f28f)
(br 114
(k 5 9 0x1ce8f1563c42867f7caad1e850e14d81ddc31322eef1fe2962e9b789137388bd0d56a3)
(br 66
(k 6 10 0x31cef12a39d463e5566b2563587ebccee25a46a0479a557e28ddea11fa48ccb8b9de3f491ab66a1fa9748c639df153ae32256fd254c788875b1de212e509512546355cb5f28f)
(k 7 10 0x2844a97a970f3508812341ed424451947a544acee11a592857e4a51947af52efd02f8ee4787723d1a46d2b50a5d7a15a4691d4457a8f17a0b32b46a5d8ef11364551a5686593650a95fa11e136a152a5e062b5de234ad0974688f56bc4358814d51f2d63820ef14551ea31fa758e107795bf54207f95bc44452946656fd47a5d7a79))))
(br 163
(br 78
(br 89
(k 6 9 0x469c323246e729e70812e56978c9cec73ac3a8eb3785e9bd16234e626a8d3d91b23735494870f0f938636918eb17a8d222798791d18c95a46bd38475c5de27f)
(br 71
(k 7 11 0x4ac70c8c45656266363864646c7ca46739c32b83d1439e568187cafc729f2971f2e78d8ef1c29522a81a1278af48b919fc83a0603caf52f191de41d155ebc4e7958950678eaf484b9646fd04b5e89baf48ea46ef3d8e54d891af59648c3abe41c4e183a8491bc48ca5a91a6a4d5c29745c3c9ba063e45350e3611979a2e8ea5d3f25a8cc5656c7)
(k 7 10 0x759964dc3c3f91775bc4728eb5e8eb22e8b12345bbc9b10e48cbf3c516cb2cd544385f25d160f98d9d6bf26c2f62acb3fd0c438ef3d891bf47ca2ebf28a94a6aef45936a10464f177cad038a8bf7c88722c8ba0640cf1779fc5e87896428af484b9516fd91878909444f191a2dd66b)))
(br 66
(br 89
(k 6 10 0xf10ab778e721290c3d6e3f888c84e50ff3578cf42d98e87907318f13f8973c56f2d07f2469592d8dadd2e3bc7f558ab1ca7f78c741ae1243cf340883a3239e12759a8799ac265178e97e428d)
(k 7 12 0x156ef2fccb0e539c45a34bf4c895a071548d566b08122e2e3f4950fd2fa2e0e2ac4385f1ad168d2560ce8b9192979bf5dea10f19a9c24249aa3af17792a7c878cadca1ca48ddeab32c3e63248c78c75de4b5c28b87872aac18e3612e5697234fe40c29a2aa1c6d2b6392352c83aac25646cb21273a5a45418cba978c8c726a8b78cadfa8f))
(br 75
(br 94
(k 7 10 0x384a1942fd116799431c2a18d9d6bf2063c4e53f64641c31c96318a73750e361e28d04b46b1c848f9728ff46de27f22223479788551e632fd95a3c2e92343d198a93550c4cc661248c469113fcade21fdcab3)
(k 7 9 0x8f2ec244b51d2eb9441d421cb232332b47bf4388f91e68db957e1c4396567f4791d3953613743136a12463c6568f7ea94959d6a193623a8b0fd45c5d7e3f4951fb0304b95b1d1e1e74d26443e2a9691d909e491a3695bc5668d))
(br 69
(br 120
(k 6 10 0x23c3f4cba19421656625691a64d68d123246754783599ce54c84699d42bd044d0c3fe428e9646b4c87f1178aa0f2b21e3f85e9e5fb2347ab424647285de0cf175987f3f51ea5)
(k 7 11 0x17a56afc2fd5a4657a1e691acc8391c2fdd6919ad1a17a56afcc30923a22e63c850746870a128f20ea15e891cb44da8677c5443d1e571d687a4307569e48ba0e456325f8404e1a1c5465a9507878591ac83a8444490b84b28ea544790750a944389917ea133890a860ebd0bfa18bf3587947ab646fd13643ca19c3151c32322e8aa3a2b51d3f646ef17ab355823cfd4ac8d7ee5))
(k 4 7 0x12a46acc1e63608d8aa847eb9c8bbc6568f)))))
(br 63
(br 128
(k 7 12 0xe712d2fc95b9d2a45c89a5e8b82c9670f39e564946bf421e96acd2e21e73d0cb35288aa05214d55a790709e61e3fd172b55644d1b5f92b73b9418f1346e3a4d4c711ab315ae57f844ab445a34a5167358bbc4739174d4e51cef93187cafd1623cbf1d6e74a91b26c7fa23153ac43d1746d7e73be4b24bcff43caf9fe8bbc5669d)
(br 138
(br 161
(k 6 9 0x18e779ca4ad235ebc432e1f21055a36f172bfc448ab46c9092178a2e471711b72a5622ee50d65991e8555877c8d175f92b3accb2944ba3e1ef9)
(k 7 10 0x8bcf54f18f131564bcac3e4468e578c5d4a3bce1918f93c5fe4ae233707ccde3645c5f9968b0ab22e2eef918fd2f4c712f48dc2e5246ef898bd3c4ab1119b98e246bd4b8e5204bd8ba3c445e245d1187897276465995d5412ee5968ab1ca979192b246e5788972dc444f195c5e1eb3))
(br 148
(k 7 11 0xb2ab8511662efd22f0913a9717a7eaac3e53a48ceb7eb9c9091340cf9969fb1d1fe7394a212811fa8495550e428b2f6462068bcb491a2e48dce5fc25f2ad2364acb39191b26a7fc5c50d2b8b9de59c8d564bc7ccdc52c4c2962f1b1fa5697a4ec8d7e48c3e65645c4dbfe871b1c22f51291c4dcee5)
(k 7 10 0x4452142490a5c4257a42aac5e9f2e7075c45de3fd661d7115ebc412f2316685908ff2425ec4de31d13a2752a44ceb32d7a3e49521248de2bd47891bf52112377bc4f92c8a697a2155675a5c4452a909f2b71fa3ad1a558f31759c3c8b91b4adfe22f0317e73c4dc217ea539e120972ce3b132562ce36ff789371175588f8784dc3dcf2b7c9033f487be48d873c3d17a19fb2108f8794389bc646e5))))
(br 53
(br 128
(k 6 10 0x28473a5422ef156855d2f45dfb153ad1a8b0759f2e722ef156a8c45ce77e98e44d0323a88cac5fc5e2a40d2b7c873cadd69d)
(br 138
(k 7 11 0xf1254709fabd22e8e9e68d24645de25fab4474ad19e6e234bf1faab0f17e9d68f8b88d1e6fd438e51668d2fca15ba1440d235f895bc4bf11795c8dfa3cc9b96f2b75a748e9ca8b96ea31e64bc4466f2b50888cade2c7)
(k 7 12 0x226e50ef91a2681913729092272179a1439d664464639de62fce748dcafd1098b8f139e22445e6eb1e22ace7799173c4e772a8c48d5a968eb31cbd0aa5b9f2ad8481332345cac22e56bd2b5fa22e44dcea372846bac9194273956fd11a46495b9dfaf3242919f2ad1f2908b37ec74519325f9173f556e542873acc11a592f65672c8ca3166509cec705bc8ce795bad3b29)))
(br 173
(br 43
(k 7 10 0x11672c8c45c4c4b8ad4588b4e96455880c5d1341d463952e3fd171cb2345d0c9693a458ef454fd17b217989d2f45ec8438516c720e21c8b778a5a468b3bbf656a1123033bf5015095717458fd39495af52e2268b8fd91a2d3ab3)
(br 33
(k 7 12 0x73bf45fc84f124607145b962646c90a53134ac3be2a264ad236427ec8c8da56f12cd5421c9726a7e9c25f8388d3f4ee22dde2753645cef25290c4c3f49d4392f2b79878a2e8d0959589522e2efd12a41d174598e9d80a8412e9b0f172a2e261caf18d82151a789dcc70eee71363c52131d1a39cff0e7177ea5e56b3)
(k 7 10 0x12b73bf446c8448c26517178493a45d2312f1372822d1afd1164bb949d2cd548b96e63956215ce485114248bbf4425ce8cbcc3f51a22e734ec048da2691b952eb3073ca5fa6388525ebe2f4fd0fd3ba145ea5d322468b1fa978386392f0912b4bbf48aa124bd2b7ea1425cf69d7988b88b95bf426a8b83a7602a1)))
(br 43
(br 183
(k 6 10 0xbf3bc4bacc23cb312d70c4d2e4b4ef5090f45470c4de28b22e23cb38187ea5477ab422ddee591aac91a8616645a760222c819de246798ba3e1ecb08bcf53f4dc22e1f43909379495550e46eb)
(k 7 11 0xef849ca90cdceb072a3e6e4dd964fd670309d8e859a759627a96bc487a84974fc4651e3cd0150cdd171311343d1622d5645c45c3d9675d0c5083c9568f1faa1428b321c3f4eb789423adce8f4e88f3c447aac639de45dc245dfaa1458a197c879177585d53dfa8f0c65b8732049493a797eacd2f2b))
(br 128
(k 5 7 0x297170e19684b9674b9ac4c2dce19ec6c45de246dca1d7353bce13c89b22d3b37)
(k 7 11 0x65b84ef91d044da373f22e919138ecdc1deab32e468d8e7899134dde644c90afc8ba6eab8e881cdc2fd162fd371372ca451879156859088dafc25c8b90cdde613a42a544e88f32e6a23ddebd1964d96e485093c66a23dde8b1538d82dd0b211ce4b8cf35a5ace1e44c89c8c77c3c5f8bf39c973c6269b20691aac87c6dcb3d))))))))
(br 128
(br 53
(br 137
(k 7 11 0x46aa469b94789528b98e0997fb4dca31d1716a469dc638b539e2e2d472b9cef431e231ce57392b69a5b67ada24394c77f8818a12d58e72cbdc24dcb731e3b1511a234b3a7470cb54245c45d1b1d788889dcc728295881a5c5d6a11ab5275ceb326a34daa1e25656a699ce991ce699d4b78e93529b2b1ce39e6a1ce8763cce22c1)
(br 139
(k 7 11 0x8d152ab09994a22b53c4729e284b9c849e34d1964cd5610288ad44e91aa19b8e54dcef4ade240c40ccd7f150a12acbf5496a484ab13352d2156ad456b9cbf72817696b514b47a842e95188b9c4de06bf4ebe4ada0608d2656acba188b1dc7f1e219d6a392127896b41a58ab2d4f139c175fa788fd5ad2e56b3)
(br 149
(br 115
(k 5 8 0x16a475114eacc254998e89588b042b5825a91146488a1d3a968b590be44ea22eb)
(k 7 14 0x2aef918f1d16b2f1c23049d2d44551ed37c85731e3b4709d7884cc74a5c4443be56a444a3be5a610f47558e1242f91fb1150bbc8486abf4479fa9d16675a342349d2a4ce4396e3f42a502ad1c29d63a0e32305560aba599c8a89d7c982870a9409c2c71d660cdd6a24337088a1cb7609f3571827cd9c7c8876088f8ad1da6f325a3f850cde66464f163a42ff))
(k 6 9 0x139424fd475151d68e8599d7098ccd4a588d758bf16afd236b72103bbe43bc8490bce6e1f28ad0c27df290cde66ff0b52ad967797e23ab52fe5e232eb354e10bf568bf4ea2a90be66f03))))
(br 63
(br 89
(k 7 12 0x47495bfc8dc5c709178784dc5c8db856b2f16a2ace13fe5638451e3a70cb4f18d8818aba5ad42574b52bc62e35455c440be1748629a94a5c443c4bb3595c5e1e791f27f83e6bf1b236e105d95c5d6a25651256b70b5236571787a544adfe708ff8783bacf1d4a517296a0b856a4ac9591b4d45c5b94d7f8a52debe8bc75e313)
(br 71
(k 7 12 0x26b031568bbbc46dc2e50ef45cb245cff444da40d179a8ef45ceb40d2c7c8ef87a064cd438ba8c77916759111a6f945d438d90f0977c91b8ed7d4712eff45c75b9e569504b68e9bbe63647457e6ef98193322270c6e2ebf12e7395f8193526ae708b94a6aff72977256e76385aa5c4c94a3a9029b22e2f13)
(br 161
(k 7 11 0xc74863a2ac4a90eb57cc6c1d72b7392b2ce9ecb41b6aa9696b2109595b9df30f10f1de561aa7928c95087cd4f243d1b4a91d363e596ff12e0952fcad062adde0f94cad4559ce7887ca643e4baa55a91d37170395fe8bbc51618eff8d83c58eff14ae70f1adc5c474d5609653639d9713)
(br 170
(br 44
(k 6 10 0xeb1172231b40cf24cd0f45d0351a6c11787a6e664760675bbc43e6621e3624272a069739e5ecb26626e2e23b153acf9819033e48ac5e36bf0b527465a352e18f1d18e72b862a1ca9aa649aa758313)
(k 7 10 0xeb0a59091722f1b40cf245d0351a6c8d8f981b2c51e1e97a2eef2669792f8183e517478d9330ef1b8bafc8b98e1c2c745d0214d8ba951154869ca41d5828ac76424a47fa2ea513ae17292d42452b94738bf8bd6c264da4eb066b13))
(k 6 8 0x4cd033ac819d6bf11d8193387b2c4b89f3c8971567392e7921d972b1162345b4b8972228eb059713)))))
(br 78
(br 153
(br 71
(k 7 10 0x4691d4458e779644458e475de45d29476066d0fd88a5422aa0c5d4a94b948b888a1c50c4d82095b3cae0e2571175cd418cd39592b34e361a65d4d88c98cd346c4b9ceeb12e418d23bca27b4a8a11bd46f9)
(k 7 12 0x1969721c8b9de4a4e1548e122ea57289b32c0dacb8bd6ceb9a8528ef46a6c0ce4f92e8d21c838bb2cb35510e518eb7784392b2b418e53bc2e88352c5c4b90e41cd59614ae53e42562e970f21e54a3ab1c175f2874dd0c1527c9ec8d4d91b135779ec4458e549f29b438708e14acad1710ef91f22565d70b1d06a1))
(br 163
(br 95
(k 4 6 0xf3106459de7cbac8b869a3df31b)
(br 67
(k 5 10 0x41e6b171354ae2e878cb8da2a4d60ee12568dc448389b87a3611ed323696ad656f9)
(k 7 14 0xe125a7ec744f8834b8799d687a0c9759cd4e505d10394a2e70aa470b952e20d3e19c2ea5cb53ac88c3d662568db853511b70b951e19c4691b70a5e5e29440d36959969723c9590f46c47cac86b3a59e43ae6a1cc831ecba22a87cf42365d3190715c69a3c39b9ceb2d7c91b45c699ce758e84550747cac59a6c43d1947a2dc295)))
(br 173
(k 7 11 0x9521e0f2b1971744c252e518f3589a3617f1b1294d6262fe36659662f55022e96cb8ba274308d9484392b2b117171163d94b43bbe2246c41c5d133bc8d88795a6b077092d46df2a10f27fa3639c9aa7a20e96798b87eb849aa228ba365d9788926a6f20c7fa2e2dc6f70a2c739ee26b3)
(k 7 13 0x75cdc32e2f4b23a20672b84d39494b32e6b130e554d179e9179bc6c26a8f65823e268b9b92545d37a593744c4a5358bb2ceba189521c4a83f622e725cc607b7ca54aa2d4e770a3c4562241dc27ca8408f3cd2e2e14a709e470a56beb39593750c59d2c708a134e6b1303ccd626a1b2ca193794baede57))))
(br 68
(br 89
(k 7 10 0x152a525a549b48e94a4cad45495b4ba3435582354e54b9748d8671de5625c95b9c52c5e9614a8bd2c52a0e7f8a58bd0c54cacae38487b5454a94549214ba368e792962dc8c92ba0a5a9739eb621e2dd4341e3622c43959bc8da5e8e90f21eb72825d9e8f99685491a5b94c6395a5e8e045c765b1311d96a324b5ce5acacae95)
(br 71
(k 6 10 0x1aa0a6ef40d1a709b4e51de729822b58e4a477c443bd5af95aa1c4b8794588d22a96b8472b4ede16b0331c94b96671322e34e2645d131c269cdc8bd0cae1de699b48116af90d37cb9666a3)
(k 7 12 0x69c84549e43e6420db17484e52b3033c93351a6c4588b2969ba6ede20c8e8ff72a0663a2e9b99870b9470b1c9991717adc4c4d91715b45c4ceb2b91d394f945c75b1cef11d909f23fd21146f96385f52a97d8c60921304e52e875234a5174cf690ba518f272db62e9b998cb3bc4bc8463a1c8b92121e5621ca3778a599c6f65ccc4b89715a8b898f9384ef2a50e5195c6b43)))
(br 153
(k 7 11 0xeea327c609a654a1c8d1324390618ea54d875aa51b550529e4f14d841a7c52a6c56a54875482b51d8ca7c9521d820be794b4e551d0c1dec12e8709a6953694d46a84729de3c479638e534c729079ca6c52b2d4606f43be469c742547944cda4647956cd5828f)
(br 163
(k 7 14 0x8e9b1158188a9b6568f2842548e34d0f3c50e658eb5f83cbbccb26c4d8474cafeaa1f226e0e8710f20cae95a19661de8c9a60da26a5a4715e1e950e18dafd1e8b0f223c9b739e21b52d50b1c41852a2c8f3c90e1df0f12d7796ea11d695b9c4391ed34ab044d8de4d51d3853e3388323ab710f709bd2a11a45d54a15f92938450be50ea9)
(br 43
(k 7 10 0x8b26a8f28481847a2e273708b31cef878cb8bd2c5590f11651c5d9675d0c598a1638eb0e74aacca154cac40c5091f4b3ae6e41e86304b326acb1a68b89dbc8385498ea1958b31667b18e549672b0d37fa2e264853531c4190ea928c78a2e2f5b)
(k 7 10 0x297170bf32e9e22ca92cc4790ec1a5c4c9c90745e7b1b2262fd1313e2f8ee23a6eaa0ee952354222f4b3ac7ca2f1b1174d9171347cdc5f9ce698a94692f46d1716e7388b8b98f13aa88d2ac97896b1e26e75984aaa41b52ac128d421e31744c3c5164ad1345d528d2364d4c78993d1b48d8bd542548795896be63648483cd4c7898a32343b9366d8ba848da268b91373acc875b))))))))
(br 78
(br 153
(br 136
(br 134
(k 6 9 0x43b4c4d93725e271d12e69a6ef30d69f2569b8a8d0523838c745d3789a0c8e9e6bf23a2a3174193ecb)
(k 7 12 0x79a2e34cf120e7cc3d0e9b13e468fe43b2c7ca2e3c4d31f2e7959174dc79b4c3cd0ee72fece6b10f4662e9a8879cf35639190eb95bcc9a9fa8cc5d2a2d421e56d309595c65f244c919f34b2271b1a68ccac919198bb2d7a8f043a2efd25641b852a25c4e4f343d363ccd616d53e1e5f1646b95a1d521e68f1368d0e7456568763835a3c9ba26838ce4b9ec9ca1e1f31995a1d7aa1))
(br 112
(br 53
(k 6 9 0x77c54699df0d16a8ca96465159ba47031128a8a120ce77ca47171ce8ba6a4fc1a673cd50e39d8ec12e8c739cdf13)
(k 7 10 0xef26c54b2c20d0e8d8778e78ba1c971061071727d2f356588d0f98c9742a4f94392b4720e21e1e31d0643d2f354dd0c95848d0e7b778f920f2b4181752f0306921e2e87a26a928e1b4ba21df244d1910f0f9ab1d36a1146285de41c63a6e839ed06077cb4a1c650e4ad1c508de41d0620e899752f354d88722e83a0c5e92a4fa5d970d))
(br 124
(k 7 11 0x11728c4391d464ba25ad30959bd1f194291728ce35111743e8620e3241d2b69856a548ba1e83a1d3628ce21ac41d0c5d6326991927b0d41cad0712a1bc5d43a6cc3410830de9b04ada68cb9cea8f4a9073bc21a6ba386f2325dac88f39e6b2b1074351943cde43e6a2ea6d0ec10ff45cf3478830833d8bd45e561827b8791579a3d2a3cd462370721e35bbca19e687a6c7793654cad0ea1)
(br 148
(k 7 11 0xa1c5c91c0d0714b1321a34c4ae269721c45d0d52afd52113698abc5d7ea5728fd17e715ed442953639c739b58e25cbf0714694ac78691d16a6997f0d72844dce5fa46715ed044e5de4d50d63891a1d521e69cbbc4d90ec72a51a1de46d1f39113478e743caca5a5e20f2b89a0d7aa1)
(br 120
(k 7 12 0x22b170ff21b1772d0426c4dc6d077f843cad0712335936ef1cabf8bcd41cb133bd4a11ee53bca23bc899de959136595c23dca779966708f1fdcae73a8cb11e4662665b9465bbd322272b12f3054a9b8bc74879238c86b7f886d047791e3592b41d065fcd62e48c48dce3392f2f17e4accb8a8cb919fe3abd)
(k 6 9 0x13335095479366589989c7445e1a39dca27272d04a113ec19a844e833f48c4a89f26626c18e89720c8aa3d230e7919c4638bf4b91373a2e91a857b19))))))
(br 148
(br 53
(br 137
(k 6 8 0x43446aa4e5116bd041b1d421bd115a8b72d4c773acc18e9bcacde284c77f869c356f1511656a724e557959cb23)
(br 145
(k 6 9 0xfd257037093988d6422d9622e73a3e561fd66143172731177d2c969ca7e85ed1c2e34b7ecac70b962e1474fe56fd1df3988cf48b88baf475a39033e55a50c752f5cabf)
(k 7 11 0x1ceb32a4ef2128ab9431cdf0d0f99b9e628686ff22a1ce2d57f5b1f259d2de61075b26e659df4b75c5c84a2a4558e758a8a96fd3ae321f26f2b31721b115a91522afd222ef6985ac349f96688ce47297a11746a84e144566fd2323f61a88badcf2b14b34e561b48f0da75d666e4ac285f275cde6a26ea134dff03)))
(br 63
(k 7 9 0xcb206729e481afc479662c87fce61b131435292345d4625c69a95238991b44d0314a46df20ea8b91c5d7e7124639c698871e64659958bf2731341c4439e2e1468f2cd0d91895966b534c5999723818b38d88b22a91a3c2b65a8ac345a93991ace26e1)
(br 163
(k 7 11 0x285fa5a99c50b1c3398eb313665a8641ece3ad663843daf54297136958bd396368196a7e903167351c2e518e4adfabda5a3c2d470c8cd322e83958a5c5d1b1a7034d845c8ca5a46a10fd88b4dde1c27ec8c7eb4cb58385ec8cb565a1c20e86a2a849117ec8d163f59611e45a8472ad63620dd6bf)
(br 173
(k 7 11 0x31c639ceb322e286561a48d5998e0a17ea232b5e8fd385ca970e73388b5b92e3956a26c8b0ea8363c4c7e869c8cb7a08470837ec35c20b241cacf32d4c7508e748c3f4b32b20c77bce22870e55a91341da61def350a8c238e5226838713f62f511f272d05112c875aa542bf)
(k 7 10 0x2966725c798ea37a3c838cb91a8c46e0e8720e3964641e36bf12e1a65f9ce634787f97e9b338de22c88a6d0f13135294ff6590775865cde0622ccb8983d83f57aa14b845e96fd3ad1e7913f88a1e5621c50a8c5f8bf5196acb22e79baede57)))))
(br 112
(k 7 12 0x50c65c8c968b33bccb918d348c9cc3c88a462463cda68f28478a470da3a1e575908ba23378d8fd2d4f120e2228fa3b4e561e45b9ac45cd67f3f4a312b7791725d96431be473d22e4b96e638ef2cc2cd433692a5051986a6c87b2e8e246b310f3c6b30d3f923257173cc9ba470335cbc31e5e0ef4acfe31cd72f06bb5c74de25687cbc35c756e32d2b0e54b8471ad0e23a6b5ba2e4713)
(br 136
(k 6 10 0x45d2f3cc5f9179bc6c7c85fa6e5921dde3f41e5373390eef5e85e8fd3be8e87cf62f2313734dde5e9e64f62e0a5aec5c7e9a6bd3c92343d171a687d650e48c5ec3d2b2b)
(k 7 11 0x21a72bc4092d668e7fc65423fde2bd226468a31ad3240d3f1664d8bd5fcbde617e52cbd233c62f410b54a8fd2cc584ea1fd32ef45c286518fe853a8899fd32e51320b2993f92b7eaf5e31d18223d424b897285238b96e3bc609432b4389721e28b4c87b0475a1ea19e8a15192511675c8c48ec24c98424a8f3aa857ef9)))))
(br 63
(br 139
(br 95
(k 5 8 0x5290272a069b1112064699923a1aac4ceaaa1d6c78a2270ab63c6871b)
(k 7 10 0x4aa2cab3ac264d64467a385114acac8d9213860646e1a0b535d54609c278c365643c7c94ab52b24354af1a1a6c5a946a1855be4e1445430f9609c22d479256232b9ea3c46911295211827090f88cf4f24b495c8d0f4aacc7092b888e14f5211c290c3d1a294a19433cd64a1c85e226c7ca232b5a9431832b2233d0b31ae46a1c8556ef))
(br 127
(k 6 9 0x1e296acc8691e27c90c0d373712133a6ecb028ea6bd146e578825caba0cf5f3431ca868d31a6a8c3426f5169b96520d66790921242bd047a6f4d5291d4c9515eb95e313)
(br 136
(k 6 9 0x19c9fa384fd566e23c9195609b33d1da75595bbc78aaa9b8f14de571b1d6266f947923779662f48f2ce570f)
(br 112
(k 7 10 0x5652f95c3c43dde28e9b9b947659471a72f95c0c4be1a4dd0d5fc6c95a6e10d4392e2aab53c58f2fac8a325d1d0bf4392e63cbc8ecdd0217e955bc4c46cab5f996264cb14713458b52ae5612b2b0da5e8971e546cb818a30e543aadde25d6723)
(br 124
(k 7 10 0x2d4d32dca1a569724643d3648d2b77a1c43e869ba8c879372864286199c3c264c323a09230a54ac3d833d20615594a5b474de360bd30a644c95a8191afc2fc95b4e06117431a65596aef91875a473d4dcabcac5e8752f46597e4d96a992689b52d0e1f21)
(k 6 10 0x18e5bc4c819592943966e639514ba04b789ca412365d3d2b818779972309965d0e1e17b2316e25d375f89c84486568d9371cb331215584cc859743878394bd52cdc7297a970ea5e94ac72de26f1))))))
(br 53
(k 7 12 0x22227c4fcdc6721cb791bbc6984396e63a0cab09b3396ed395bcc2d4ab34d374087cad495a3a70aac47b4e8e3864703222788672dcc7978b74dc4d99e42ff0f9485115a8814452128d56485e31707299d1d146e19b8b543919474e108d78bfd8e18ead23422e3af134d6f13)
(br 81
(k 6 8 0x72c4c65872a6e67430e1838ab16f21384f1778b51c240a5d370d1e21a66d889c23e4d3384ae205113c4ab32e668f)
(br 67
(k 6 9 0x6096a638ab2b90f3c4f318e60b845abe667431565e982639111568115af95aa3c41c830da46a6d2e13254502f33e56b0d)
(br 74
(k 6 11 0x4843862e90c1d13116ef08bb06669b2422669b44d170c745cb777a26f3a0895d45f2214c170c3410f90c74e1379192d4ae63815d16835b85b91b1d2f4a090290be491c4491b852eb3)
(k 7 9 0x2cc56d6e34cf152a2c6991d3cc675a8a563a3c385191c2f145a7c43d1a22dc22cc8d5ba5c89836c0c4466f211c2e54d89f13e8d294729563053ee112ebda186d06d70b9470af51e41d1710f46a5c5e8977095ca09e23be2270a5e19c9f11a9790d1d6679)))))))))))))))
(br 106
(br 144
(br 93
(br 115
(br 89
(k 6 10 0x119195fa19582384da30506990a51eca72866f5193d10121b478c97d3285054cacf348ca5a9efd3d95e136319e53e95152428da27cf20dae113e79a38699b44f9e4d68d)
(k 7 10 0x8d1d6a320e9b29412b41a950e3ad07489072767990e70a9536256839dca1a463fe56a3a0c3ae3ea746aa4304eba9a46294eb4d92b5385348c3bd0e0e9f0d383891cacd6246bf2470727ea38eba99a691cae1a236a3c1c4fb041369fa3bac4f9ee17e7b2320e21c7f5f91746d3640506a5a18acc347b28669c1c9a899a3622a3bacc10aba1a665192b419e641c7f69a963e95))
(br 85
(k 7 13 0x50d0d9190d22f43287234a9272461b687177cafc938f7918ad8b891d1cf749d110c1a3a470f0c19a955938c1a1c5cb222ef922f2335b8c8d89f35845c8e1aa70a9ad9827584699c222e3a99e68729c2346d4b4d656c5df31f1a68f83f507238689f45c549164fd1c2f85f28eaf41c8e8707)
(br 105
(k 6 12 0x54b142ce0e4ace30a545c4c4caccdf230f70a91b4c14d8d6878989da34549f2871825546b36a65c620c7526462a1a878385291a4c95c46d473fc1d66ff08d2550d5f8c12963ef3)
(br 95
(k 7 9 0x96ab5c6f928e21d5a44d43838996094306d56b8df20c2368e631a554b170912348b94e49c37c5d328baa83dd3215b177c9be864a4e186c8c4894a2951a15a8715a91235f245c91d0d0d1357c98252c7d2af3)
(br 135
(k 7 9 0x3da5483a2c9da2e37acc8b951166b1799dc11f799dd4a44d0738d52872568392b41e363adc608e7b59a7c37a2e45ca77f8ff43a0c10ea97191721d0641ca524679ab4ee41ce34f87987b8daa4488da9f10e435e68b538a70de4f94f4720e8b94f1b276378ee4f9e5668d)
(k 7 12 0xf71dc7b8ee116a927cd71328ea78ad07720aa47ea7eaa42517a198ae314341c1c8992b53d3d11684a37553598a1ae1aa713e1ac951893d15241cdb2d3f4821aefa46c6b22e23a0f473c86d1e451e7aa929dc2b314ea3891ab62e38d132cc53c8dfe51c47e6aa3bcc47ce37c91f315d60f26f51d67171c60d6e37c94145d4729d66ff21a2ceca1dca762c8d1b19))))))
(br 113
(br 145
(br 85
(k 7 12 0x75c243a8da4291b110d322258c9d161e53e444cd5488bc3c46c45de5922e1e456ca61208b56c248f431624ad4f28ea7d5622849558b9ac4b4bd3c8eb465faa113b0adc3e7b27be87f34c58a2cbe1165719c43cbea7a5cf2b3)
(br 89
(k 6 9 0x9527c1fabd2dd2a53c954cb4c45e5a34d7a4a59a7ea844fa5613e798783b96caf14755cae3b94e8b79a342566f12b42adcce4ad1b4f80de4d469025b15e7fa2de697)
(br 80
(k 6 11 0x9527c87a2f2d0a72dc5b93eeb89a528d0a727e2622e52cd03daa54e2a53e27c830de915baf4378bf1554e5472f4cea73d929106bd5b888af4994f8a725de6fd)
(k 7 14 0xfda3cf47e8b7abcac4f89f4b83f51b2b5bd3c4b96e24eef5393e12e8cabc4655e4254ecd12eb10a73d8debf458a72bcb78d85ea9c4badc5ea2e9f7589908d34d32af0a946adc3ad1a9f2c8bf1324babc40909208a94badc4692e9f35d5425297848588d6975b84b9ac06d8bab4de8b5fd0c25d5e25d6e1b48d2764ca5d3ec5))))
(br 85
(br 124
(k 5 10 0xef1e72715a556231f1010daad9a96f0303291a3a90a4b4db552b48e1b4914453f17)
(k 7 11 0x1032ab171e6818b78b9ad1f22e2149b22f3b0fd4590b27be84051a7f14793a2e8b2f823e9b33d1c37c9d17136a79030bad39da5cf2b31665488521e8ba2c9a134669945d11654917779d4889b6aa40c266aa48c5cc643c504bb174749ea3b113cb04142488835e93d3368296d1e06079a3c3e2216e914650f12da386d5ad11aa91c21eb3286b618eba2cea22149120d11aa974969113ca4a8ca7e2eeb))
(br 105
(k 7 9 0x169304f92561d4c560cbc3e450b04b325297958bd444a3ca459cbc48c763625c50b044691d4aace76b70a325c87166993d84c8773aacd161ec1dc673d9ee990c1a3a1d3628c9728e80acc4de02a390143a6e76ff)
(br 95
(k 6 8 0x8b28cf32dc8e9e67b08b18e2e2363da05e646d1715a8eced6e970cd97a2e19aef7996ec111b9789497b1b5b8834042f48daaa444b5553695548ab62e45c8cc6de6f9)
(br 135
(k 6 10 0x1de5098a4fd6d538bbac6094775942a70cd469173cc2650a54a349a1fe4faf446ceb378eb4fc5cadbccf2b3)
(br 140
(k 7 10 0xa39d49f0f2bd2024fb344f9663ae5e4ede6fd14e5b9013153e2dc809e6af7c88ba7dd651c51d5e3ca7c4edfa3abcc1e72f7e91766c05668d15b9792f45d022f68e2dcd63ccaf256b78f8f9304eb508ada56ff62a0ca3a7619b011d69f8b94756d2b0c533859bf53f3b7f8a393b7fbf5e697)
(k 7 10 0x3fc668ff3cdfa9716e578af4697af91175b87b66b048b8fd2f4af5bbac2de2e1feaf2de8e166ff958b33acf94f88e8b5c0e52b70ad5b875c0d3f3b0b74195a3ad3f172d621e5603cac6d27ca7cad9dbfd2f2d)))))))
(br 98
(br 105
(k 7 11 0x9b14a60a9cef136182a79590d77cbc3bd131ad225184693347598914b91341c2ccea87d6c57cacdf230f6839460f7074b841a5d664043b966839d49921d36ff11b8387b9dc8fa0c6b959130bd29c1d5e0da8d1228110643aa54e1e49112b43a047b90ea94d81475ecac8fced02970973ca3460a6566e7)
(br 89
(br 115
(k 6 10 0x9710f4bcec418a747cf627cd62bc794dc4c305024d93228e8fa052e1ac47cba9b2650a2bc97a151a23e9b23e1ad7a973ccac4ad02434c14c853a14794690d45d072a2968bd3cc3d2eeb)
(k 7 9 0x95adcff23695a7c9d82356f1b979011d68311a9f8b88525c51e56837fc641e57a7ea8e0632056e8327d2e51c95a14a392e7946c8c959d68994a0de8522e5ea04256759bc9a994b87f96e854683ae2e1d6975e9bcf30f))
(k 7 11 0x4ba7c83c5c41a572312e41adc8b96e1c26d3063241dce142c10f618dfe9705d2c52e25ca160ade069b1425281ee5a4ecffb4a5e0608b419431391a8c2854725c17a839b89125d0f77a8ca791887a8e2e26c286268322691952226835ea9dce25c818fd409291cca37797aa112b86a26e711651c3d6eeb)))
(br 83
(br 89
(br 70
(k 7 10 0xe720c5b885739d48790a4b95ef308586923668eb4ad2344d0624655246fd79ca44f88b79895b9c35c8d0f54889a468305d73a472b1168dc3c2e8d643cbef342844d6ed315e69c8c8dc3d9b3d15e428ab25c852e88510ae734cd6276f92372f3fd9b01)
(k 7 11 0x89adc79a031906d434e110657bf53216e8c9d4359063dbcc20dfa9942b9c4c83cddf3d42aac4a626558834cb4c3ccab4287e9947789ec8dfa854c84349dbf5e71f12b7389dc65e70140a5c4190a23e799d4798992acf39e91348d2b3ce52858697a0a92bc8595b9c5b956d348c4590648c5d4295140bcdfa20c10b3d4a6467b27c42aad9aa1))
(br 80
(k 7 9 0xff48c0cd949fa8b91aac4a56e4cc835589bccc7e8bd89cf4778b795a2729918949dc28ceaa91fa9e9629f02aa0d527eaf5ceeb14a296762a56e2043aaa5ce19b0755b4c4f87727ca922d1a44d7a44c42a947795329868a92f48122c58a7a94c8c45a949486ba3badfaf3)
(br 134
(k 7 11 0xe713d91a8c9992917a4f885335173d91aac559192aa970afd554735a34ab9184292346cf491a2695ca5ceeb18220d4a47d290daa5122c148d6e10e91204a52569794b12f2b94a468d73891a2d56d31a63055626451a052e34c8b1ce55bac5597e69b0440a5c7a25ce11825588b23e814bbbc438ea30502d3a08759834151c30682206a3338c8eb152bd0adabf3d9192311747759551af3)
(br 143
(k 6 9 0x2a67797a3e4c6ab07513f42506bd73bac5588d73b4c545472a33b7e8d352854c3dd64f58223420e6a9ec3df2f3)
(k 7 12 0x1f299a471b08b918b72ac631fc810f966a1e36d304da2e6e23701778ef27eb6f3073af4f387bac9185484fcf5827b22de6234bf39d3639d236988d0ea4f97ae775c4c0fd77aae4639e26405093fc25c8d45a1323212f90e78084fc063a44e7ac1798ab16e739e6c11de3cd17230cd8d9e6f969855422dfaf34b88da135546c8c899134fb9dd66b)))))
(br 88
(br 89
(k 7 10 0xa327c9687f5e8f34b44a65679c8dfa10b5f08b91c1d9aa10751e5161fc4c99d0aab0959e6fd42b9c329321fd2a232bd09dcae3efd21e9192379b350213f2d28f1d21e798f3476827f88ea6c8fbf6565d2561fce19e87f3868e43c7e8c670bce3ebd3c891bf4759ff071fa7792346cfe1951b4ad235bc750a97)
(br 85
(k 7 11 0x10350c819e6ef1e65ec7c4a9290adaaa1f5b1fb473dd161fa4897c973dddf2312d2f4cd5089b09f9a92da394c669225fa18bf0a147e6a334911e68e9b8188ecf41fc8614c3c97d1627c9539d1c958f227dfaa191c1ca18a624425b4783a7d361e4fd11f3cab5deeb)
(k 7 9 0x28435a5c83a46bf2463bd1f4b91d12ebd246fd5fbcc1ecf3669ce245033cd7e21c7b3fcb71338ca3e254815fbcd2e9b0ef39d4a28450bbe461ac9b06b7782f6a35b4fe3ef34ba8c4d89777879a5c5eb9e3e27cf312327cf37ea8420536e757894bbc24536e712b7ea856eeb)))
(br 123
(k 7 11 0x3fcb796a5c77c8cbf17e738bf81a6c39d4a1365fa960628646a302965a9b1826b9989b26e4edde6b2b28e83fa6c1b65283a3c1c16b709ae82c11362851f41a96064ac83a56a191aac508b78f8979587fc3444dfea1458e74d92311f9da46ef0de4393b06d9dbbcfe9b558a3a5e73cac4d96e47556c10ef44eb625cab95c8cd6d3)
(br 53
(k 7 12 0x2768b8aba3c0c0f7374aeb22fe8e7f88baacbf3bc9fadbcca396e7393512b4a91747799fed30bf818ef7984d8c7033bd560db353fd1d69b04a18183379aaac43956bf8189aaac2059a4891abf798a3bccff69be41dc6725de67f8972dd171e72f7e8a1a77173fd9a183430f71f1824293d3c91b130ba3991f3fd2e578b760cadce49d472dce73fda6b3)
(br 63
(k 7 11 0x458bf39d371308b8787c9574da1cb75fc0c22d7e4d9dea183f4daa50792ca3e3f4cd50c1ca89168dbe606ab0b79d8f6277137facc55822c811b5fe9b1deabaa90739e3e3f4cd509134ec46aac8d8799dbfd66d3)
(k 7 10 0xbf1ce1427b5fbcc8c9ce3e4a10f966c7d7e9b1e61425fbcdf2a322e8e9ce4760618cb73bd820cd8d9bdf2ab19a3c82faad1a3fd1d304559fef9aa94219a60bce3ed31578b9fe45cff554832ad9a4bd47226b711a44d6eff8794747c4088fa6ebb1315e51d832b739472dc8f88e9e68ee70779dbfda6b3)))))))))
(br 132
(br 85
(br 123
(k 7 9 0x10726e8fc8c1ce46fb12d145b1c8e3f1710794a2e41c516c61ac839cc7ca0a8a24672a3bee470310794a2e1b4a911e94a5ab11a74191cac08b9bca5f64a606137a8851d2e91b4ca4368c125d0748d06570d)
(br 88
(k 7 10 0xe30e244d0c919d68f1f647c0c1c55a42cd41f707959170fb4b8fd91caeba244359e4cd9aa7c19475668cd3f50a19a7919a859aacc9a8e74d90a4b423f23a2a5b2b4d5fa951f620e7d9e55a3f6560792ac6423cf2fd11e23e86599fe8e1463fa3c95224448b340c7ec8d1e79091a3ca6a466b3c927a0a463ebd)
(br 102
(k 7 11 0x2f4f90b388ca445d033696648d2a3892322e7d93991a1eb38887560b8c7ca0647d0f2556620f032a4a0be4e2091ce5418f91e505672b8886d1d49960bb441d2a43cb70db47599298192b4a459d062f01)
(br 95
(k 6 8 0x1762468b949db0d091949514a57649d1f719daf90f37683b6868b0e6955d848d2b1f71c5c8ba521c4c1768c141e0303)
(k 7 13 0x3ece3038ea7417ca071f2824a4f92537105bc0cda40cd35ed0522608a92cc46be4488832ccd33caf6225391729c4794f2b0eb8b92b146359071754851c5df31f0a93c891a45114ac1d7640c43cac9b9438ba564de069b29c3ca8243d2ba1c1ca0a2e959174ad521ac837c85bd04759f291306071f152b3768f311e14a839132b47d2b1714a4dd1f7688fbb60f0314d369fa76935234fd3cace034b)))))
(br 115
(br 89
(k 7 11 0x1d6519d48994775a0c2f6829dc3c2829da063e9792989a9c468c1505114a90d3f51151aec939a614f35899134681ae5ef37ec044649daa5461071f26a96a548fcbdd6464af30487aa44ed0246cd626ed0fb3ae8e5d8972edda224811e44d60e857e8812329aa5d7ab1)
(br 134
(k 6 9 0x519d6ed089bb66a41ca39d4b794a44759e68b8eb22ebb9a8f31465ebec4d87951bae53511367589752c9b69848adc52da675c7d4e136d33edee1ec9b01d5031f5189127e26eb768a527c91a557741)
(k 7 10 0x66a0ceb3cc4a63e252a725af77da8c48ceba59ee4a52344546bb2266688994e51badda41d675d8eb40475bb4bb4fcd414675c7d4e3ecd37b87d9d6a358af408cd5512405e66b518439355290183c4cf34d8556265550651546ed1224654156c7dd624694a6b4324626c8354c7d7717)))
(br 121
(br 95
(k 6 9 0xbb1da71a04545232a3295d9410f64da04c176c344a52376c0cbd0da1dd2249448ca57621c36cd43692948a35c6f9)
(br 105
(k 5 7 0x3e497c3424efb7ca1abb14e26c86a9e5e2470d51b1435a0701)
(br 125
(k 6 10 0x97a3accad94759b149396251d352046f25d9a0df2751b8c244a31673511a51be64e24ef943aec4a65e58852cbdf251ca3ca61a2a248902a344c52cbe6aa7)
(br 135
(k 6 8 0x20eb656d4759b1445ca3cd566ed12f4d445a358a2cc22d1b1312e21d1b0d76a9c8989aa3ca0accf2bb0bb93a6e0f652982bb2ce6ae3)
(k 7 12 0x2c44ad373366aed19ae31f23b50215e4baccc50b366b8c8992abb0adcd626a7a08c538cbb21aa748a34166ed368ed758bb3882bc89accda29dd6ed408898f208fa396c6f4aace0212b4d62ea3accada8e51d6656d0151b142ccda75946ed38c2a4bd629571fb2f51d664bc62967139a92f86a9d0612f8b859bf65629ca39ac045992f869378b8b3162eb95bb40817eac6568bb8d2f19)))))
(br 91
(br 125
(k 7 11 0x21a5eb1481a571f095b4c31a0d82f7066b04eb95c445892b40e3e719034adef230f754891071ab682489b47baa60623444a457a1164b9b4369d6711ee1c46d18d4e9186ca419b0f598aecbccd4194616651d04568519b46348ca54e49c44cb48fa4ea312948afdc6f9)
(br 105
(k 5 7 0x59c7c7b848c4e530d2024ec837b8b371c0c4b9824bd29598e33de472b1c6f9)
(k 7 12 0x12b76c4c45c95bb626404c58192b71c6420c9b8189b29c43ddb137592310f4b5da80a5443e3e76a031310f539da43e02cd5984ae47133ddc68d11f4ad06256eb1ee45cf98fc0d362770f25651b1433512469194b5414a8cd2829595bb4254cd95c044b4aa4092a43d2b42ac56625b1747c8ba8c48e56819194b62eb122e91a56f771a5c405463b452983018189dc0c8dbe5c6bf)))
(br 79
(br 125
(k 6 10 0xb30b1a3aec28cb19183f9224354615da0c361f5b24659d1e5ec52224dd461fb2358b8c4962240c17ac5a0cae46f7)
(k 7 12 0x769ef033ace31d63b458b1566334f73adc644c599d6ed0eb76aec5d9d63598a1fcfd66b8c71976f746c8c18a519671397903226a3226404809da6d95accbb0dae38b851b1422f5b51bb4bb19a7eb8e4606b2ce2ee30b39794d5462eed75c64769d64044b8fe46bb451b156644c04690e82ed8992344d1e45d66795d9111632314a4b96750dd659a473518a598bb4acebb3823656b366c5dc70f))
(br 139
(br 95
(k 6 8 0x3b5013dc7687f808358c70181a6c205da204a514b0380a8c8d8a325cd610ead20c18d23aaa869945b8c245f212a86c4c52b8d0e2534312b1f2463fb8cc6bb)
(k 7 10 0x4788771aec80962504b13ad8ab31c6598875d8eb132404ed4aacc62881769c680a8c8992a3050ebb8ca0c315d61da8322666c8c71c3ca58e32d32b37a1f01598fd3ac2ce970f1664aa267bc8d768d1362c5d62029b23eeb1369d9d6e3518b112b7698a719d70f2363f50f95c043b4e31d6b19587eaaf2b8098d6697))
(br 145
(br 55
(k 7 11 0x11f38c7bcac3b4b145afc20c4bb14b1758f72c4f971abc5e847e82bd488773adda3edee3ecad43d62a30ee2649128df244cf754aec256d32261e61e51b145192eed38cbba08951dacd6092b2ec4c9355ec3d62b3)
(k 7 11 0x89962b328c2be2612e9151895af5623ac5f962fb53ca434e261a6775191307748a8d8a2ccbd5887c9525ebac95bed4f1f0a775881a5cbf106a751866a3566ed0fb5397e08d53b3566e308f1dd3f252b3436264357e1dcb32a48d21abf5392b3e50d83aec41d762bcbb17662accf211976acc7da9d9a204951f6bd5887dcfd7f47))
(k 7 12 0xc14ad11549f251c3c71a5c3988b899c62f5033e546fb048bedc63b50138e06bf06d62976182a99597a818e312771bedf2d31462fe0608b898e61f29127e7caa506a721a81a1ea37d8f943436a1a5e8a730656c51f695bdda72f))))))))
(br 96
(br 128
(br 140
(k 6 8 0x3e5690875393e55c3d3904f93b5bc0c4fccd2a1134fccc55a8f0336c745582dd672f12b59bfc71c5d2a2ac69a55f2cd)
(br 105
(k 6 12 0x7c81225955bbc50a5493be45b956b32ecf447c73c4e6aa69b477a3e7f8a1889f2cd0ab2de061e45ba55671d)
(k 7 11 0x1da3d96f0305d106955bb8cf31de8191740d353bcf27b91740cf966aac18d76459f2157173cc15e4c9667b1b7791b16f1716f2516f1d1e61b50e55cd606bf09f06ba198a4acad761274fc7517798474db2759b9c719172269f5d8f92dc1b53571bbd5626b1309f1bcb71ee7a951e4778955bb35670f)))
(br 140
(br 98
(k 7 10 0x16e9b2267f8ff43aa44dc5c3cd174d6267da7c95a064bc4ae9aff103175489b25e89a7e6b2d09b4090f5485493f3343e5e1024fcce271d1e625c9b408ff34c53bcd0e029d03397993e6d1a6538f321d364fccc419a659c3e5f0d)
(br 113
(k 7 11 0x43c5bbec878fb9ccbc41c4c45d234c92abf16e1b4f94389521e974090345c5ad2a41976f9a891715f2f2848b9fe5ba54ea2dcff45d132d10f4085fa64da0da87accb74ac741ec872ae561572b40d0629cb32ae1e1fe990ab45aa459a54eacd)
(br 93
(k 7 10 0x43d2aff45d350ff4abe443d135493351c599ec3edce87a7d2b1d26a12ae7959f28b8872cc439ce953e5178f89fa568b9f28716639cd3b389f7da54bfa39b41b50e2ac3cd2336a657e2fc7b27c69a1d2b0d)
(k 7 12 0x9b136b710d97879a2e879bc9739c87add2a45d0f66acc1b61a56552ab08343ceb11b5fbce1a08344adc87166ab66889a7c1d5f22468321c75548ab3ad3ecd1563353e1743690a870f654502bf79c3666a7))))
(br 136
(br 118
(k 7 10 0x71875a7e46a11c61e576335670f0ef71afc20d525d91359b9c26c8b28a6d8b9661ee9b224459e46d868a119a917c83dc87509d4575518b89c9b5331c70f959e55206d87b8c0fe4bd2cf25f9397bc8ddeab)
(br 102
(k 6 8 0x329d48510e558ab7c84daad3e9110e5593ea11f6559a6f721e1ec8712e25d52ab95821d5245aae2ee3)
(br 134
(k 6 10 0x34c3c8b3a0aac558d346c55bae7a1f6699574128666a71562dcab7d8b721cab69bdc4e5f61fe7b2568769b14266875f9a62fc99a373d3dd56bb)
(k 7 12 0x2ac4f96e12a7baecb3738f7558a7699d44f96e3ac4faecb37392b2dc876994b3dd568909721ebf71853a1da6091719655638cbb7c85f9cebb4a90f39cab598ef3145dcd455a6d3e3dc6b24699a2e9593e7910af90b7718e75da549b3d27a4f5767198a2ecb30f259b4e7e2acd346c3ed3e55cce571d))))
(br 124
(k 7 11 0x6d21ecd49487cf4a883ecd3246ab66cce82256d31a655c8ceb21ef39ec34878d32fe4a43e7a254bf1a63cd1751e1e17f6991cf61a1f61eda6950a92955641da68710e45c36c8d3241c43c3d1752afe5abb0da92a7a2ad1b16e4b9562ed7f1796b8c3599a38cb396820cbb2f21d4222e4b606872361d65acd558b31768716655b361e43c21f354b532bb0a196b8c87c0d7eed)
(br 112
(k 7 10 0x102548fb04fb9e26b36284fc4c5fc5d772d14e44d0f5d899c4d8a27d17023cda8955c0dee34d0f0ab7bc0e721353fc1c3ed8a2adef0310355a5e5f92b0fa8c744cd4e43d8a24689d5d330aaa3c3d7634cab3cc7d8bf43de6a71f6c50fb43cf25faeea30d)
(br 134
(k 7 9 0x1eefb3b43ddf6699dab720614f0f598b77d8a71eeb769cbc599f626da644cfb1ee43b4d76ff27a544b77b88708326cefa59e4544f24ae82f776aac6988743dda34d8a0ef0f3ecd35d889bec972ac4092b43b4c2ea854ef3)
(k 7 11 0x2cc699f659c7438e5a314f77d89aa7c62acdce0e721cb6a91fe738feb33bda7130b33091312b1f5457612a66acdc6628ab27cb3768ed0b37698a2adc61ce3b4ff43aa5772d958c538c55bb5df0f0c538e5a2acb70f2c51561b4915bb8c20df62dca95589169bde3a16f0f24623e9baa46725cf20da3a96e77c3d0e1df237baaddb03)))))))
(br 102
(br 128
(br 124
(k 6 8 0x10346c47e06235558dafc2de068dc3c267550d74328ab38d91713f4708b47d06b781c649592b889292cd558d8ab236b73fe32d3)
(br 89
(k 7 11 0x11740c3a883428973fc959ec4b92b40d1b46a7c8188b8baacda23646d6f2f3fca8a9a25c6f2ad2ba2c5d2b192563d92b4ec7b256ab33838e569f1ec1fe2eab3c8b7276ef2721ed1253a36370f06d88885235295b93b46dfed3)
(k 7 10 0x43d194fb8cf323687888a548fbcd2e83aacd32321b57e519e60814bafdc63cc7bb8d0755c5c2fd0f27697c65177188dafde609735a3ef369bbc1164dc5e32136875f8f36988da4aab0a3cf557174a60f03)))
(br 136
(br 113
(k 6 10 0x27c4fcad170a399d565393e4e6568bc8c8b891a4e8faf40fea187c5d562568ba853eeb022e4e91aae7249c9755ceb246fd9588dc65234f8d30ab9ebf427a97558fd2347f4f9e61eb3)
(br 88
(k 6 9 0xa316eeb2ac5583ccd44b8f250cadd69f1467590708f1d62e95c8c7dbad56bd1560f3234f827c4fa5cf2fd958ab46c3f9e61eb3)
(br 118
(k 5 9 0xa313911fa2abb179191b7caac29dce2dcab27e2e1571f7c8e727cb795bac8ca4646e1eb3)
(k 7 11 0x699673d0f61a68d5b8b33e5566714242842beceba8848d668d272a11a639dd644ceb34aa652831167c9664fc91a569faf49ebe51a1d719106fb39c4650ed311f6994527f397d9668d549d427e91b4d1a1a74121cab8687d9a6870c6ab7ca445596611a4aceae743d23758ab07573a468cbae669f08fa2f235590d4fdf613675156bd1569cc35a6f7))))
(br 124
(k 7 11 0xf321c45e5aa8acc8d89b20e0643d197dadc8fa365061e48e521a7291f669d44878d399d061a4cc998eb3ec5bb4cc341020c731ee8f337d9d7518ca9c91a3611b55a46521d7171571b07155c0e5a50428cb32ae832d878ab21eb33ae32ed)
(br 140
(br 88
(k 5 7 0x4fb8c4593eeb0ea51d0ab31d68788b568794fcd412eb31faab959032cce3147334f8599e61ebd)
(k 7 12 0x51adc4d94659851b4d6f411525e82a5f73f0fba0c365e9a90d918519a617afb9f9d6e721a44c8e3e1432b25713091a0dd70d94a9c2f48b9fe3bd2b45e46954a44f89f4a89f5ea268240d171fa4193effa889f08327dff511fa7590341ca542e312b598b328dc60eb50a7c2cd432b898ab09750b8ceb0ce50ace1eed))
(br 134
(k 6 8 0x1d6e71a67b92334ceb538d330d04698ab1565bb4d4e40cd325651e0eab7ba441a61edd6e7166ab0f655c8d4ea1)
(k 7 11 0x1e62f55673ac42f68e9aa46a11de798d344850aa49ca56bd14e799a634ca151bbe461cea71ceb7758d31394ae4679a8567131d648c95aa41fab195af5561ce55a44a169895c8d67071075f8f32dda6284b103fd1e3eeb0917692d58c1d560ab478a31527baae3e911662cd522a5eea10bd4794259ac64703))))))
(br 126
(br 128
(br 89
(br 105
(k 5 6 0x47d072568f88ecee26b709aa544ad2e3e4f49ea3a9aa5656e7)
(br 115
(k 6 12 0x11907b9fc7c5155197a529ea6b170b12567e04ddf5352aa0495a8850956b12533f14e4a93d4bcd751428b1232955d8955785793b4bd6cae95152d2f1f2729ea9620511a89acf32b)
(k 7 9 0x256b71562048ea556f3b1394fe2677cbc9d93b52e4e2065e8184a9bc18479a692fa8a0656f31274bde61ac35a34a294d979bc838988152c4a9034510225cbb13e3796e6b4ad4657170ab4ec7995895ade5e2a22c68a1e67a5dcae2f0f)))
(br 129
(k 6 10 0x6d2568f1914736ca494c5c9dc745594b5f93587a948b917142255064ed2eb78c8b75f8b769cfc5f9a645c8fcd5294755707)
(k 7 11 0x10f21f131c679852b9d7639ce323af341d5623a83aacb723ae723a47d12f3698ab20e79b9c71c3c1774d8994d79c653f2b17e2fd4639d0729576116ab08b558814bc649f9354f54ae72fde71723a8ca1e116ab22ebf11223f59272814bc65e621e5363e83aac8c8892b6a38fbcda6ef)))
(br 136
(br 117
(k 7 10 0x15558bbc539772b1762ec5ea9cf645cef55c7c4e5de95b8c14e7b2de562ac55c5d0625e95b8d3e27d0d2a3175dc64256e32c53e256a3b8c4fa56b14b89f2ad4e4ad6efb1665594e28c47d2ba8a55762cc8fc5c8ba523ccad62e7)
(br 145
(k 7 13 0x9f4753921a958739eea313ea79fbec12aa916e973393b43cf219d2914246cf54e23a94a7a79588af1028b62acc5ea1a315de27aa795b4c2857e5b93e4e48b1ee69cedde23f3995b8c2551a4f9ce4a61a2fca2a7a8d8baec4ad175d9c61178fa8c22f3b8fd2d1228cbf9485d8ef71a5471aa50d9e88fc5ca2a7a9c93e8ebbdee1e4951224a5553caf562ab)
(br 159
(k 6 8 0x4a98a53962e7056d06c58c97f130e78f91f48859adc95b9d4e39c7b226778aabbe568762b4c2c4a743841a9ca323e53acdce31489962a73dd3efb)
(k 7 14 0x11321ee334cfb116434ef4ada616262cadc625687b8c45bec3165677b4cbb5282a50e86a2e879564adcebb38c5b89ba5e8b86bec39c87272b72445590ebb869ded344d6ca88af11a4b95e29cb12ed0b51162797391f177511623ccf61e8987f9570f718b74bc8fa2629ce39799c2c5ce797d9131cf1f16f2f14b4f5ce5bcada6b3))))
(br 112
(k 7 11 0x96c350f3cc5591d3cd6669d442ad7a2dd532911f899138e889ce52995844df65999489a866a21e79c7c79a57512467d8549168d79ca61aa711f8790f40e5a13e79c5c8f9f63ee5b0f083aae06798bd255f71da88b340cbd94ac44757a252ab34e568bbdc89913549660f791c4e562cc91ca62e27b2308bcb5124ad1746d4448ca3a965a5447da468b46ca61abb)
(br 140
(br 88
(k 7 12 0x1164b8971bc9959a1414eeb38c0c68ba5e56b33389da2eb387838d2f3b21c59c5d3e284599e45554d3c82eacc4d9671740ea29779a047985d8af799f747b49030ceb32eea222c1e71f4b916b32ecc2950a3aacaf1c659a7c3d85523c9f59a8c23c6b8193f4adf643c25e9d974ffa8cad6612ba8c7d3379a5cf2bd)
(br 93
(k 4 5 0xb37fa5479a8e7fc3475aa317)
(k 7 12 0x40acc3cd02a314227ee727f234bcf340875bbd61998958a979a86523acfb0f35e9032b1fe4cd47205e70da8a9c435464f845d669726c79a1c759171364f94f2b59cbc8bc4d0213eff3cc97a0639cff69a5c51c8c22de65492f3cd02eb50b148e9e64f8b313e95112bda89034fc7991362dc47f85994e4fcbe562dc59bfe075140827e7e4b966ff4a417a40d45672f48d42e3)))
(br 134
(k 6 9 0x3dc73984f32ec48d465587d8b7699e691a9c91aed1a9116e48d4639da62bca3798b721cab2464bdf6830d221ca5308b32e8b32abcd4e2945bb4deea1)
(k 7 12 0x25d5743058bad5679854cb42c6973f5b8a12c6471f12d1631d558bd2cdce17e25677aadee911eea10b395976b191c1c1ee05f5ec7ec6915588b26e5fa6c4889158aae061238fa45d6142c52c4ab12358ace5612350b1452a46b1798bf166e717e58c8d7717))))))
(br 84
(br 136
(br 156
(br 145
(k 6 9 0x3cb8d131da55d762ed2a7b91f759372caaaabb1f51cfc59946458e328d3e34c951da7918a8f9daa33d8e329651bb4f755bbc2ddc65d875a1f3d3b6962dc2bd6e950ed38d2e739e63f2b)
(br 117
(k 5 6 0x11f4345ba5eed156518e33b4f30f14e5bbec27abb3b4f23b41d61a0f6759fc7d46e7)
(k 7 11 0x1cebb38cd3069b8c8faecc5958ab3ecd3868fb14e21d8ad31dae34b834d8a34e3f2b1c621cab69bbc8da267d8e72ec9116e439467569c35135b046aece37f8e344d0f3ec2354e71b4d6e236ed27ae3558fb1772b18a53c4dceb3095b9d763b51339d661770d7d8bb226873dc2350e916989dc7c8c93b69c4c3dd2986bed473f)))
(br 162
(k 7 13 0x10f34c2acd33ad5449d2f71a3e6d15620d0f599a61ac69a1d4e21c87a55131a628e6b91a1f3d718fb0ab48ce745e3e7da551327e39d0f8bcf5768d1a655847e46eb08741946fb5388728c43b4d8a24e8d9f6f93ac4f89ea7e8f2371af4558ef45c8baaca3918a31473f738e328e1eed)
(br 168
(k 7 11 0x21d22d316610ed348c6c4f5197191f45c20e3ee75d85eb8c2350ea712a2350ebb7d8ff1c65d9e44357695a1da733099a0d7613d5d94e8769842d6dc638cbb176719e5670f21a7d8ed21ee31cebb4a8ed13ee310f8b93d73aecf2eb1c6464d3474bb9991d7d9271cf1f3edd656cb33e4eb87a8c7390d23a5dcfda64fdf6f7)
(k 6 10 0x13327f1f3de3a750f23ecab34d7a1cf2b3ed3313391a7f1f3de3a89156ed26646d3307576badce15f1b4ce461d6e31422acbb246e33cbb61f3d))))
(br 112
(br 123
(k 6 8 0x3ec9cc8d170ad81a0e16e47d3d91c0e73291076991391881a57697dc7440da65589b206d32ac919fe8baecda2acfe1a71345d472d)
(k 7 11 0x699f7290e7598831070f3cd56435a7511a60fe7944d6655cb4838fb34c7d9a733868a38782ea9fa34f6235673989a9c4f4e78b82368749df628dcf510fb94ab24ccd634c94ccd0e1cefb51cb61a23ca889abceb2870fba8a8e1e4f43fdf66987b23647391239e923ac91794cb626bb))
(br 124
(k 7 11 0x10f4950d087838e327b238b8ed87871977618cd143fd231fca30d620d0f4a8b328ceaed50cb47d8fb8d859bb42350ebb878d323e83bee521e6519770f252fb0f33fd76d3868a32ac8d8a32ce1eed2362ae2ee312a12b3eda70f43946bb9691b40d1f11e34cf35dc3c3ee8e79ccc4cd0f5dd2c5d96e9510f538b3768999d6833cc9f71cbc3fe1a7689995aa738ced40a8e3351)
(br 140
(br 168
(k 7 11 0x3ed4e21d373f10e409da97086a06f3ac8ff3b52a979244be7e2ece317671cfdfe252fb3fc43bce1a314e38196c2ec872552f449033cce34b8e32ec9559c3c86a2e2dcff8183ac344baf4ed508ad29ced27ee340a8c978bb5692b4dd292971786897c5c95a6e9492b8bc35daeb)
(k 6 10 0x9faec96b8c89bb4eb1461a69fa8d33538bd51421da659cb58a146bd12f36a1e3fd171f69f225472d7183cce37fa8c44d661663dc4d472d76a042f6669488d246bd7190d07b25d46bd629daa1))
(br 80
(k 6 10 0xab2dc3bc75cacf3899137188b2ad077ba3425ceb48e0648c5bbae2683af47bc34918ab839d61ad66146eb2cd0341c89a47451035596651cb4eaed)
(k 7 11 0x12e919d7030bb7bc1c69c4c2acb781a0e435d61f67f43a5e295071ce7d907559fdee16e3dc0c75a0ee70b651b4c28cf6146bd438f75bbecc3510e77695a1a713156f7368438f75bbec8994628c9b2edeee714648deeab1e90d15669a47032465b9ce69c4eaa3dcb732848d57031076993f41df6871233ad4e48d771312e40e463ed07a8bdd1a91))))))
(br 72
(br 156
(br 136
(k 7 10 0x4ac315f669c34bd0ab69bbc39d3e8f9de23eab34e1a5ea24256bb7385397662c35f63148923e753bc7baf5a73f18a4a9133151f13e3dd56e35e857b4c8fa96a30f78fa96ab77c8c26d354f8a727ae377847d4689b9e1a16e55b8d7aeb)
(k 7 12 0x73c8ca31a675adc69bbc51cf78d843b4c69ade7e2ad137593d28c5bbde47031a63ecd3798ed1de459a6892069729649d46eb12ef7558898eb769ddce40c39e26eb0eb45bec4bb4d6f0d071c3c47d3638d6e69a56564dcd30f369c6d0f7789486b79c6c69cfe0701))
(br 136
(k 7 11 0x1131378d827d1abb20e8faae4620e9b2ee2625c558f744d3f2371c5c23e1b5da58deeab91a2617e5091a55c8dc623e6d0f755a35a6ef1f634e7a38cbb46855c8d1b15650b8ddaf918a1637b8ef58c8d56146c57d857946c516e3bd56f76981ecaf5b86b2853e2fcf72c557233e5c6bd)
(br 128
(k 7 10 0x1365b8f3698ab39c71c3d3f2b23634e52ef2522fcd39f869aaced83c0c1769b5f88d85d5052a504daab4484dc0cf338c4a8af46cf736aad2e2265fa6c4595e8daacbb83c5c6989ea96ab0b781afe2e12946afe362ee1ef9)
(k 7 9 0x1462dd7e58a6b232460f791aacd383bbc1ef2389873b4c5892334deeab83af45ea2e23ed310efb9f85894117afb7baae0e41cad3b5351b447dee58af647031c61f669a46bb8384697ebb17ee30a39191b23691b8d7f298b85dbb61ef9))))
(br 150
(br 66
(br 124
(k 6 8 0x9720ca31033ece141adcab0af2ac83a888327b2b50b8c43cfb438fb21ed3308ab1f6a3a88ab28dc2bb)
(k 7 11 0x3bc89c5c4fd693ad6f032262cd7735136559d6598b72ac6128506185515dc344a8a1136699d644d668162871284958b3878ea81719762dc7197675c5c4cca343d2e75c0c739fe8b86321eb74aa6ab358c644488351851b161a2adde2dcab0a8add46c514655ac428e7e91bde064ad13055d1d7e43a1e24673a36a53bc3576e1))
(k 7 11 0x8ba0686d44255daa12c23aea23adda38ceb2cd8a8125681a2e22cb312e599d69f9aac441845ac55a162b35d8fb3ac528b3a38ab56d04a10e74d8eba8aee1b290b4c0d3611d48c6d7bc0d0d5587394a4bb14aba6ab15991740d351068e8fb87b1481bdd4629452889a24da9aa7c7393d7f93589acc4f89f28e7e226ff13651b9d669193d21e2fed34711b73a8f594a49988b9fe375152c3576e1))
(k 0 0 0x0)))))))))
(br 105
(br 115
(br 89
(br 137
(br 128
(k 6 8 0x13a42cac4b6524b51d90888d74a0cb4276b73d2971d95a644e65252e3a8885d2966b476422734b4ec9cd6e6a8d)
(k 7 13 0x3ace6b70d0975eb9495a727281223ad6e730d4ace53593b25a9cd6c0753dce6b70d23a948b570b963e9d0ee484b74f6562949ea768d2d8851ca992724e61a9aa428d35a9c5a922889e24b6424854a4e52d3944bc8532274af1224e5e28f1e220e42975eb14a0a2294a422973929f218e890a5a99384bd16ba0aaf1d48c2a6aeb3ca656f7))
(br 149
(br 123
(k 5 8 0x992f4465329494b2b24c96f3f12e2ad1f478ec042ae3a5657a2727ea044e952489fa42ade530d)
(k 7 11 0xac9ad0710f2a67aa70399370711a4ca9e42294bd3c8d6c50d618e0e8784a54790d662223a8ca54538ce37c85322769ea8f212554abb1292f6ea9ca1e1e495246671c32d7e959242ac9cc2acf219d2a9b83833bf46b0fd70889559e4ac87954c86231f13d27aab3c8ab0ba991fa175f28ea36422ec9a9598ec7d2b01))
(br 145
(k 7 12 0x25d2c385cb3b107a393939546244e53586b0e14a51186d2c87cee3e9d1212d91f56cd6a709729e422943f63ebd3c8fd43472d6cd6c53dc9e9ee4492a29c6f0f27b9dc3b94e6b4689092aaf1bc35a9d32bb)
(k 7 10 0x10d21b272025dc1c14b092823945ba4652244bb88c36b62f51d4a48e89b4cc04176771ee4e1dd37119f84b11d378a5484ce9b83c7c62a025d8a7c8490b1429e433d0f99ea430187890a6444af50f17b0911a409464d51d4a82e8f28d90c063f3b))))
(br 94
(br 98
(k 6 11 0xa92947e99619721839678993924641d6c3c4a12a4919cc350723290a52fd95a5c2566b1ca78a735b8993346c14e8ead9ee0eaf)
(k 7 13 0xd6fd334912a47290648cd6106a925a5c83aac44c4650697509073e51b2267b478ff26b13358972268ca3d964ac48e1acb0e53d872a573991c4c8684b95a3643597079487b10d3f9fa6b091ab739515ca272f15161a12e0e4bc94d2c41d65fa970d61067baca8e3e9d0ada466b8fa260672cf1304b2b6b30d35a5cab958436569729596f7))
(br 124
(br 128
(k 6 8 0x11d4a911474d690cac23aa34866e65bfc264871029595c3c5d8cb2ecab998951565da1e56102ab11d96d2c5590f2b47895cf42645d9ec854307)
(k 7 11 0x9b46d0d41c3594695812e569728e0f3311a1e6959ad3a4ae3a2229926a88aad9a42466c1d1b949230a195c1c4d95695c3e7aa71114c870a229d4251a1075a8da990cb4aeaa4f542a51362789e9b4a95092b35a36422570f41c8ca464cc7787a568dd5491a36959ac32e464fe3616b592a52d95c350e07fa3c1c6b13d83a845091ba8c352abb))
(br 114
(br 82
(k 6 8 0x909599ea9c4b946384894d84ddbd4f1f20e12347e82e18691f8490747c8fc6c658fd5384d99c7f83d1e42bb)
(k 7 12 0x1224eadc1ae3e539571d090c1e028e853aae52812128089ec7c4ac51c7e0262cb521838ad3350123e958ff07bb3a575b89a5c147018fcfc8483bdc52b4862723949134acc517662c8c8fcfd078ea649ea5a435563cc40ca4ff439130da7ec7d2e17680a6ca70955bc7e7e23e8988765a746590ebb91855a9d1f09521e4a8fc060ee1))
(br 84
(br 82
(k 6 8 0x3cce11471108378a1e25e669d27e86a56f713f1072b4b91110f214db141bd361c32b41888a6b0720e86862a1a8321a5f88cad0ebb)
(br 112
(k 6 9 0x9b2ed3a8723f210a743c43c464647c8f60829d36872ae0f2b043cae220f6a183816d1aa726e3f3f05b956898f887a432b5388d12395a1d770d)
(k 7 10 0xa72571f09fa8ccd8f94e95c4420e3e486261ee83959232248353ca45d843c1ceaab04b1219196d4e20f215d93f17665957078092b4fd0d48495a0e9fc063a43490a1a95a5c849214ae2686c8c8f8bb14e2d9772b86cfc5d95627443aecf7079482791343c344392f2b21a0b6a72ee57231962255621d770716e4b84b16d4e29c771074ae1a875dcfe228d)))
(br 134
(k 7 12 0x2524fd235da7456d460ea949c285244895383ac4495ca49e8891ee26e14eadc2ecf74d88dcfc3cc1c4f5e284c8d4e0d6a731495bdd2e4a44e9235db865a8d14a484fd0d63da75c20f19aa349091f78a957614b1d7ba54424fd91890cae0e2830922225dc2fd334b50912d4a248456de6fd156b5aca9e3e4b45ac445ace496c84a56284d825ca6573f23a95a95ee81)
(k 7 10 0x475ef1309aa85762ae3f071eee10e17ba3f1923e47e7e4b91f83818d7655c1cc19a88fcfd077094723c60a0f1f8ec0450895c74d64ace12471d7b883a3465a0e99142a55d85da341acbb60a0e9920eacb8441d3f4d93b20e675da963f21)))))))
(br 112
(br 91
(br 123
(k 6 10 0x11f1012271d45acc4595a8e91f3eea6bd056a3a6b8988ec4d664ee3e475f72123e46451d6660c75f70327616715a98819b682455199788317c54b04304a91fd2a4eace3b2b)
(br 128
(k 6 8 0x47c8ec4c3f52ab308ec552a1fa9559cac2cd2a0fe53cee27031665492b4292b236b34ebe4818f9878b32fe362fe3ee5)
(br 83
(k 7 10 0x8b86a9428df2728812823c487d065e8b86a141adca21f2f44d169d1f24ae1a484878189d2a43f946e521afd15b217d90d2a456c86272909d8695220c9d1d4e5818e513a45c35e73d085409662946b2fdca1ad531f)
(k 7 10 0x2b45e89786818d5a979097427efd5e9526b1e22273b4be42545217ea54434959ae2612b35906958f9474ad6647c4752b35c4c9da264743e542e58dafc50895c4d4a47c72bfc9595f8ec4d2ab33fc548e84a9d4e55986b0ea1aca372acca29fa394f93f86d1fd0e51bec1fe57139481fdcab30ee59c4c5e91d3ce1a729ac7d96623afd35939474e53da563e9d))))
(br 85
(br 83
(k 6 8 0xad2428d2431d08dacc3495a421e67911a42a1e1a8b27a2d642f90f2468812356ab303cc36564551d819218788e9e60ee5)
(br 93
(k 4 6 0x10d3e636873dc3dd1f1f)
(br 123
(k 5 7 0x13635967211233586b56a0247e3b0308e9fd3615a894788ec55233584099c4768e919fd672b)
(k 7 11 0x10743d2b02ca34f9958bd8ecf487a0ea304dc3eb22cc469accf2110e2cc8fa384c8f33d4866e83b947992b2769727b271664f51f4713642cdd07728952b45e92a25ca990bce3e8922a20479838852d5f243d1b0792867b077285ad1d07598819f23fdca8f12b1f1ca25d2ab3448b30b3a38a93e5e72b07cbce6e2cc95a3b15a3c0cd701))))
(br 121
(br 83
(k 7 9 0x25e5198d3af912e4f5f28ab9448e062a5153f61a2fc4ba46a990854cbcbf485f28d21a908e540c7e88b8aa5290c365e48487afdf2a512b43d522466b0818acae064650f13b157284cd3b192b61174720657152b651df70f7c84f6af2b0ee1a48d3e55240ccc7d9213f656adcbe1a87)
(br 93
(k 6 10 0x13d08b7d88d4dc840cef946921434f93bafc13248d0f4354af93948793386aa57e27e52b942233f46aa44ea1e86be5f687)
(k 7 12 0x10e9b1214c8a9468f61214a9527299d36206909528d236359f6bd4bc7c7d94628cee21b3328a7e84665ebd2544a61a88a3aa999bec728791fa6b5e9524ac7d2e1f228f334dcac99886a233354bed0e9d0bf47e7e15e95136879588fa5c8781826c978aa5423c9b95a1ca32fdf301)))
(br 127
(br 93
(k 6 10 0x90a6432e7a1667da648d90a26571f23ed137299c52846c4d5259bdc246cb44cfb5289d27e9b868cb0b596a42fb7c8fb2cb137281aecf132b62367e7cbed5287)
(br 128
(k 6 7 0x10722646cfc4d53a5a91346acc27b154a88ccb5155191b43be48aa364e4a693a7b8988dc1c4cd3f3dc4d0ee5)
(k 7 12 0x9b0aeb326640cb3a3a0c21d370f1461bd6621c7b4db942f43e53659d1cea54c63418cb0ce43a6e1e13b89c0ca314252acc9d833cdd073d94743a6dca7f0874d9332670f1294560e2ccae1f29b43d1cea435033e445a06599f32d1134366687aa506568af26ca0a73150ae44d2e5e835c4cfb43ca5ca9d0a32b6260ad89c85034d856d164d9d566f7)))
(br 67
(k 7 12 0x21a9b1963950f5f8f94350310d36cad367f087a6e5640d9613641ce52b1334dc3c1fcfd4bb96262a4f93947c86d548a972ca5f69d2564ae1a20d2b818a521af97d88b1f2a9879134347c94afb72a9c4e5f646454a9e56f722622d7e6592b21a81b2d0f20e1ac8f43596e54e88b1022066b5490d459d54e4adee08d54c4c44dca54a3c2a6275515b878a52a49d89c357723)
(k 7 11 0x39426c672fd4a2ce4e14ae54bc5493872c4c32cfb57cdcae22c14b1f81a0c7da268fb952e9d1662bcb349c89a5e2a072c9d663952f130f24a947074e92b47cbf0b3548e524eb34c94b135d84b9771f4852b7b85fa4e4bc54998972ce3e87889c9c9e946899dc9cc1cea1973744d0712f1f72a742a6262fc4850d4594b56d671393aecf723))))))
(br 121
(br 94
(k 7 14 0x779f623e8eaf09da2df6b71de4cd217da5c48a5e2bca915e4bc36d052f599082835b578acd052e55c86231f10d918a14b87ea5c7b0b7358f7238f8a0a5e972dc9dafe2a21aa321a9703597e494b96f157c87b0eecd266a288e91a3dccc7da56fd3c83dccd9a97046c7d9ab722a1ee3ea30fd4b857998732dc978aafe229d1093c854c9c56e462231f3d9dd46c5)
(br 82
(br 83
(k 7 11 0x22e5f0d02fd030d143035a850c0c97c35fb29102368fd1b65f0916a999fa21cbf0ce36a3b3d77c44868fb4351622d1f1374193745c36ee0dabf4687e87e9e4765fca47da3e568fb7e8adce54b86d665e14b45becac93d5fc363b210c6099becc65d9084e8a19e91586d650e1f6434da871f686a057ef9)
(k 6 10 0x4d8ef51a1cb70953396f1f0ef39472a0625e1b5194847a1b5117ec17c887266779f2bf88a740c1a3c0cce43888aa488bbd46c50fb2fcef3382233f4cd477cbed0ebb))
(br 91
(k 7 10 0x90a1a4ad477cbec484a994a223350d24295a08a946c7c8a91a8e81d4ee35c36221ad1f1cafb21a72afe522fc5165628e52fb7ca748fa3a1a48d4764247e0612b1f11d4a91d549ae5606b8dafc455453352135cadf30108b2364223495a3f414760608d8fc444f5831d11a8a8484d2469b6472986941475ca24f4126e95c045fa434712249d4690ca4458d624e6b95cf5f2a7)
(br 85
(br 83
(k 7 13 0x10e8b11a8e84251546d049ec741e48791a2b29368436828740c0c4a5019388d202949b50e23a469b67aef2828eb9486872a6511b286d15940ab68222d01468409ad0d8ec842af2b49d23368b50d6509b435a36424348d1234ad33ac9b50ef9)
(k 7 11 0x889f32b25653d0e9389ea3e8eef2229084bc85024a9531f03591f378187c84ac568e8f12a548478af3749df26b959210974acac8ac0e3e2545724e8726e93887a39415363e890ae4ac36c9d0e26a88cdd1f4b9addf0112a2424a8f99ec9ddebb))
(br 124
(k 7 10 0x12128288cf47d893bee82cd0973591e21c8a88733666977d84b8369ad0f155fa7453d558e92942436c8515468fb28c7dafd3a1432b26cada566b9ea9c5393d77887485f651ca727e875faec8ca3613b1946d224451d5a91b12a5fc651d608bf2573d8a9192848ead42e92228e6b5aa364301)
(br 114
(k 6 10 0x1211238ca1341474848a7819034e853cbd5a16548c65217e8978e90966ca4948cd476422ec8f9de4795c6699c4ea1c970ad40a9e8315)
(br 119
(k 7 10 0x9d3dc447ea4223efd3dc049092133509a09213f443d6e228911f1fb294453a62836c8428496284d6fd53c8c06b7e92d4e4453a1ac35d6e02970bb84a0247d0f17662c26824f43da7622c114240a4227e9ec04aac863a2342752e43cfd471833d8884394e9b0873588d334f75b2424aaee8315)
(k 6 8 0x15e43c042bcbf8f88d476021f6875d8fb4049faed17210809ad2e18a67087959ad3613746cd7015f81b4a135a5c8a9829b8f86b06d35a1c21e363598d4f03))))))))
(br 127
(br 94
(br 113
(k 6 7 0x43bec52a2a15c877ca8c489ca35915485f6b707f1de767d9351bd16b32329092146923554b38e890a4490b95f2ab)
(br 123
(k 6 9 0xa911d4b95cab091458a325cd623c535239c9ad5a2968b8ec4c4592355acc4854a4e51d2b4678a966cb)
(k 7 12 0x3f50f1f7210da25cab3cc4440c51d44a1484f1898ab839113c4a1102509f24f5e36f59921444f1659fc7d8fb7891128e2cd079ca8652444878cb3fd440c6834bccca209735ccd529d11d8a91d7e844bec971f6a30aeb3728a912f4ba84a694da892f7ea463221ca31f66593f35a74a9c5489996fd888e50a321ea711464418b3a392f88cd5e225c4baa642c5)))
(br 91
(br 113
(k 6 10 0x8c92f8ea26475299088abe4e5486b67b272809ca089a465303484e53dcec28d1d72859c8c59cee4223290cee06ab11d9789da8d1d728948c7374ee42fb)
(k 7 11 0xd70d22646cea4891b72acc96a727c90d46dcafb086a2c94a3a15b29869ae261fc94c343366ef906690b374ecfee57d8831fc284fe7510614a7f7291950459d4666ca4eb6f113358949f34f59cff2d59c543352119a9ec6d664745986b8ec86270108ec84297299ca3b0d3589494f8ea028b2ad66f7))
(br 85
(br 113
(k 7 10 0x1672cc286828e911235521a49bd044ba348e91a50c8d1625d67211292cf418a84cd06428eb940cd8ca43411558aca66e5043ac6455683159dc0c49d378a9460ce4b8bb43c567a4b472976aa9b49bc74508d6439554ba3642f9)
(k 7 11 0x3e521242e51662828ec86068692913659a0f4127a2ce431d7285199b377c9fc3590720f294764241dca4ed1b4cc890cb669fc6b7c89491d90d1c4bced670110d484adc8d16bb03063b371373386848a734111a19e829b282cb81966f7))
(br 93
(k 7 10 0x11348490c9c2a64286bdc22c46d667b0b3434f94a88da8f2d9098e0e7f2264a87da544a55aa3a2e423ec18e430772883d1c7da55f2671474d9f6227413ed2a22290b1446bed525043c62755282fb72921243414a454c461a41c659c7554340c32da0a2290bedf287)
(k 7 12 0x243473790e9b10ea3107379472bacc4ddf63ed034b82b6530d20e4b4f620f4143b943950ef94d907599fc869ca28df210e4bc44518874d88728df6f93966640c51be44be8eb3266a904bbec51a0b96529d12e4a60643c90c755241c7887f90d1d66c51f2598ae445033e4519f2e54388e9cb3d1cb134bb8c1071338d160ad4762721435034d837a2cc512947c0c479163a9034195b0d658831964dc7566f7)))))
(br 124
(br 91
(br 113
(k 6 9 0x4bcab142849212ccac3f90e2ab3751c48cfd7e53d45222919789514f94a3450af6431b28e4254795a4e28c236522a57b219b851d1b48c65112a31d17a94c865efb)
(k 7 10 0x17e59c0c86a3a46dca17f1b48bec0a172c6d7e46cada570f59844c9c9087f66cdca792b43895132cd44887afd3b477dc549ea562ac43cae06474e50bf484cda78a1484cd95ca6364ac3368ea0c9c66cdc4866e474e5979092fe8f297da9c5993714ea3cae0624266a9c2349d5094f4dd3f35afca3ace3701))
(br 85
(br 113
(k 5 6 0x9521d2111d8ac8c43aa691c9c1ad0e2aa52a1e764866f03)
(k 7 12 0x873940da8f43c3c778ef8792128ccd9b9fc4561e72835c7433a3642256879ca871254452124485919ae7a46c838aca6b5f8dcac4890ae51670f66a9c4694246d0f3beaa40c29d032b2a629e76ef478ef0db0751837bbc8120e4ba252a26f031219bc6cd61664788f40c3c93a6e4dcd64454f1b12b49d662051b4791b1213fa06a70766c042231b43890c6d4e485277788f11f2321e0ebb))
(br 94
(k 7 11 0xfb0fba3a1c95841cdebf489cb2310728c9791872c1d0d43c95c450f331275995e5f8ce2752e1666725c56e4e3bd2e6f91890a2250cac276b252a4650b947789d5fc3c479de7d9962367da757f4743c54338912c8de2cc6f91888a4491cac8db945fd1d0ee3)
(k 7 11 0xb343443536599fc28df615d664ba743ecaee31465f93a25dc62fc59c1d762fc5fa74bb38d0737c8c256ef09b87afc4468efb3f8fb4ace52830f22b112562669b87b053a4343ecdb471f68321a3ed0d8a88b9ec3c2867ae5538888fb84d1c4bcac8db95c643c659c686c8d7687))))
(br 91
(br 134
(k 5 8 0x4bd1d4ac8ea5e21c598da6b46c6c4ae429c9214e5f729139474d61d4918dc7c4bdf644e3af7)
(br 94
(k 6 9 0x1fa549ac8da564ae3e47c47e42fb44c547d91b3f656256fb8a91b3ec7b236358f73f0d72b8fa745986b8f835c76267dbdc8a966284b39183d9571f10efba99393f491c7e56e3)
(k 7 10 0xa73dc8a9eefb035a24aac8d1a528538fb71a1c4e91a46d0936a426b1238fb36561ac35a9c5091a3351d23603131466688d35c7c4594b35bde7ea91464059a4e51d2728ec7c4767701898459227ed2dee2373d2348da74fd2ae1b49d9495f80c4c2829110f54a354e574a94eb3656277154f51d1023f912fd0913ab342491f276a723af73699a2269d83994a9ce3226f754a3642b3)))
(br 85
(k 7 11 0x51c1e5de90ab68394b4ad21a38839e6a65713721e1e51c8777843d4e0e0a3c7cf243c3d131508723c679c8ef4886591e59ce48396691a988f1de8719c23cb33ad1c47d233596691468cb2764bbbc91a4eb328e9da3e3af70ae2451d7b8f751c66a2a7b8cd1ae468d22cce48c2cc3c2ccad0ee3)
(br 67
(k 7 11 0xf7139ca1ea31de95a5c43d154e9c6bf13a1dea92458a28eef7188b4353f0a99ca1eef468245df4722683891778cf391df0f4ae82087a8eb6ef28f2b38c22dc6bf13a51b2ea7231f63ed2b7183dbbd5543d4644cfb0679cbbc2c98a8acad2e0a571d1c8ac3d7f2f)
(k 6 10 0x6725c2455e890ee4b8b328c978fa7448a4223caf122978989151b1419d66e304fcb3489f6af2fcae13238d42b3112af3389d1674fdf67780aa6b9ca448389b152f2f)))))))))
(br 101
(br 115
(br 123
(br 89
(k 7 11 0x17a52a4286c9c1cb414861a5041654ca461b291462048698d22bd9384694a7716252c062f430949548ea72814788898c5ea9e39687192a49c9228d3b8c518abd20248a352f131061e25e8fd58a7490a942d5022451a4858a2c4858ca64ee0a92363af12828b9478ec045a9527eca45488d428a8a8a9158c651e18a7eaf47eaad2f2b)
(k 7 11 0x3944450651c5c8690d4c97a054ca51a28f0d4c97b699589b314bd3b511072d0d3246894a43435e9db698ba5c4762e43496a83178491788841aa445d06bb0a1c5c77aea8c436565e98a9790a9447552296420c550d06a523254aae2e4748ea95cac1))
(br 93
(br 79
(br 81
(k 6 9 0x1090d63ba743c886c9cee950ff9da4e919273b92745c84c8cd6891ca3e4794a9fc8389d3691224e99b854a87)
(k 7 10 0x1113b4954f462c843b62eeb22e909d645c90c6df343083a3642589673ed2b331fa9a89a98a7eccd0e26a9d3f562223551f343222c5087265e30d9e94f0c59dd1c236aa3e50fa1a1a62cf643231174488ba6a6d4688d3c8915881bd8a89244384f28d90893a466b2128c91a751e43f66a49e46464fd9d9ed2ab3))
(br 67
(k 7 11 0x10710976a948bace0ed8bc26867d884a961a9511722ea352b1c8390d21b19316463044e947237091748d1b3ec91c354ae5095296422b58222e8cab5ca1c24dc5c45d326b107466668091741ea260ab65a2871715a76a6b23848afa0e7310da98eda198e36f9)
(br 88
(k 6 8 0x1432220c6eb909fc4b5461371b48891a867f26e12f912a12d42be48951b1c37842a7420e93a1f354ea34eeb3)
(br 82
(k 6 11 0x9511a4cc84e11dc8d8436431ba98792fc95a1a6c709094462e4452a0a8983438b9c35d51e4248c42521a1c5d7e8312a4ed336390615b173844ee2e93a463f3b870a14dea3)
(k 7 10 0x9d08dd0df231cf22371741d7e9b242949c288a4620e6320e8b91145d0d91a0d7ea90fb54a424453578a543b83c9dd3a4852ab3037cb5462121fe5aa3212bf16a46d1b213183fc848ba0e91a8dca1ec435e28492b88891cf6427f4a8a3232394c16294770c856699)))))
(br 98
(br 89
(k 7 11 0x90a969ac3d171354861e8bcec608670ca6f4b9352732947c4c528b54c87b20d3a08d909744a5215e9e52e133212025e94a792c44697a0f25ece51f13b795c7289713943d2ebd294f258d6c43ce64b89f1325ea5e421c29729443d2ebd3c89158d1c21b274edfe252fd0bd7ececeb8b886a22971ca4b8754f96e46080a153246a5c4e512224816093a48a7e266b)
(br 79
(br 153
(k 7 11 0x4448b8c18c93588a1c3f522b10e545d358c84c8ea439532b10f3545e22cd14f3364614e0e384874eccd60c84709da9a8a92754a2ce7f1ca9096753e6a7b8385663ae5485172220ea6b8eb1c504da3853a4887f298438eb5f384b6275393dcd58313)
(k 7 9 0x7f23626642c123690d0c9e887b064243d2b66a0c3c5119e96221a7ec648bc459a09966a76432767f51e432314a27646224816093b4d44893b2323a9091d63a6ac13591d384ed4d490a2323135484868dc1c769c2475ca9091d638511941953ae19ab04ff13))
(k 7 11 0x10d2f4e518e385ca52d135ea743caa454982a518e04b89b1d1a48c8ba044188189841c5c7791b9532304fd0fd3ca0c3c8ef0d2568b880c5cf2a908b9e48718321999014ce26c752897c6487a7272b848d92b91bc4a1a6643c3bc6ce591c84396ea4c8958a6791ae73135ea5c7584d61f4322e3198f1356c86394872c4fe9b)))
(br 118
(br 132
(k 7 12 0x48cf931d171470d25eb30c745d3645e322269f0f2b113e9d9a87c98e20e2f551f2638a326c838bd0c48d2751c34b3ad90c8b8ad1c66a45d238c8a1a1aa39395c918eb868a0ab5f248c4f922eb1134f9c66a21b232aaa8c5e3245c518cd4fc8c63b064e6b22691907051d4e87235e98e2871b09fa1c8df23e5071358dbac5055a4fc8e1a7f)
(br 96
(k 5 9 0x11166a26592ccc709f80c5c41c89c053f350ab9a90746cfef9)
(br 102
(k 6 8 0xc722683af49192b26a4d6669f89c64479454ae2e11f2b63c448b845ea31146666257179684d92e47cac88a7c94a6a8ca4636f9)
(k 7 11 0x12b45cc720245df220eb144cce12f110871acb146be63631cb32f4839d70d9ca4416444e03354f90128b112562e22f0108375c458e41d195e844e024be228d09ac4e02227012c6332d1fe83ce5662360bd94a22eb93d4428e0f3986a744051159911638811231124f018b81fc59a46759ad23118684451b330a380a0e8bcb45452d4a94343c6df2b5))))
(br 128
(br 89
(k 7 11 0x3949d4b446846a5e7aa59e4a306f132774293ab12261573544e8646436c5c484eeff25270a6b139d92b45c8ba4ea311a1dd0a11a774eac6b6430b54c828c7954a254a25c5d1524452e794685d15244dc2a50ba3c9139aa353a11e9d5895c4ba421c2a525a4b66a90a344d51a70a74f20f28d08f42cb447a75634704693a8ed0dfe49c908a8a344d51a9d7e93584cee2e2c4276329913ae126a90a36266b)
(br 53
(k 5 7 0xa3485f2ff1463f472b848d4b8b5484e57cc5c469c226a9f609351354fb1dd713)
(br 71
(k 6 9 0x444959f2ff0f958875cd44d5334ee5af951c3c28cae1caf91522ab06671707b2054a2958213f3531dd713)
(br 161
(k 6 10 0x8326a39535708e189894a6b5b8ba5c89a2e4ac89b952114641a6717b490f10621c5eb6a513e4c94ac103fa27354f8a50c6b163bac1cb338b8b10999e9355689f276771567f96a8e1ef9)
(k 7 11 0x21ef90f9518c18bccc4f851a7e4eeb09f6089f75c4c0ef3b5189a9de262a48d11ab1276664ec58aa72b26a385ca7ca224a6422ae1f3313f133f851c3cadc5c7ca4228e4eeb07ca8cb18789d3062f3325a9a8ae3066618eeb3fc4eaa59)))))
(br 88
(br 89
(k 5 8 0x2743b89d35a441d67ecad0f4e8770f92ac3d0b3d10f428bd48839c3d3b47)
(k 7 10 0x4cc87a2ea328e4b4fd4452199a9445c4cd22bd479463c521222336434726a90ccd3f230fea38a312d9aa427f9989f7dc1c4cd8e4d94623c6b2227f223471192747f21ccd3eeb0ad3f93d2562668f87cb411799cb546ad4292146c84a36bd2b45ea43471195e91b334888dcac246a1c2546ad08f878919fd3f3d1364fd1c469354450f3f848a3c87a8c9f8cccd9af9))
(k 7 13 0x27d2335468e54c89748d7b191ca2366a4651d20f355ebc459d7a6386b8b88c94a1827b9ac4d3e41d2329546e113d44c89944873853e95a2e13e43b043aa2eeb63c4448dca1134b9134443350689cd50d75b1ca91c21ad22b3468a0a22245670d07f0fe59c9d1991b953231ca32a4fd146710f220d073ad7e518899ad4759a44a29137291341e7221ca37eb857b29)))))))
(br 127
(br 85
(br 123
(k 6 7 0x46c60b8c519c71711f2b434909414dc4368f198a91d23a9590d8cd0583032362824f1625b958589e2242b1a0cacfeb3)
(br 113
(k 7 12 0x28c468f95891107f4f91acd11a609f2236ab212c4b22427cd9c12296be5219ba7d17090be4a0c566f033599c9587cd0d4625b17466068712d7c8f98196245d0366823af93066f6708bd6e6e91d564247)
(br 88
(k 6 10 0x21e438b8cd3f4791fa911fd3f2317a7ca2ea31294793711947d1c94d0e2a10a489ac9b9fdf30308f4885452d9da568dc1cfeb3)
(k 7 11 0xf940c8d946819f33d1f721091b861a19ca320633b34877c93b48d0320667909fc0ff2b3e45191235c5e8622e6b0d61748d3fc848ba8e358fecd59c044ad0d40cb34552240cf9608869f27f5a9075184f906a19675b10659a07470b38c89bc551b7c9374a606122f94062e6b16626ef98a9fd9aed))))
(br 90
(k 7 13 0x45d0286ca4598f74b62e86c644e52d59c0421e368a85190f0196be42ce427c84790651a1b294e88f0f2b311a63a760221a28d03293e4639f30176843c0c2026320e2e86a068f202a3202479214054141acdee40cf922e7ca8dc60c69b28ca92cc4db1c4b51b7ca1d76a5)
(br 120
(br 94
(k 6 10 0x889fe8eb31214d53e484a38384466a9d13e9159b149785187d966b14595c4deaa16651d0d518e9fea64f43ccec6790c544ad66f7)
(k 7 11 0x2555d13e46c8427cb3a389f439132cd8ebb08d28d8e25a6d4849592d90a3420e6a9d4fb1421c7e9c26f5691a20f1348d2a243072a290c4c3f58b234f84f94354d3b45a0f1313b8aa8d8e1fc4d4fe9d10a1bc969fcfd4a83f8f3354e87f48423c7f1bd773546cec8c89d2ec9146a644f88d5db8566b1))
(br 125
(k 7 9 0xbd31c908fe3e5215295148445906c7129a8a229d5ec54518a3acdc210ea35e91126a60b8487aa228e77214fb142cccd14759cb66a22b194a58e0b3a3cb49da6e28e87157c814645ced8f6f2532d90ac4a3896d049ca2b113046391b43833d064f2152827e43272427ca1dc21f3152469ac8441d669090751df213b2963cb562bb)
(br 70
(br 145
(k 7 10 0xed17b293e48a98a45dda3351740e52455f3611da96848be62a66d047ea563f62e4ae0622a913f63212315335f2b125217a9d9c93922ebb43e2a13a5d963297eb84059458fe48acd6262845eaa62a7dc61532713f0727aaac5d7721)
(br 135
(k 6 10 0xc522ab12ece30c52ee422431780845ced62b3106294b14588340d1e570f2444e14e8fe50cb32429ac4e02274913358a485135d8a571a7c9d913808c75d9c611f0307731e764cacd622edc27b)
(k 7 10 0x334fd45d211c34d22629f4151c5786d47890b853f37818c73dd0386c54404b19689131cb18a90313f4310681a3d9a28ee390be43d87b9b4fd1765b478f72c436a43011da4ea44ee50c669ef2b418ed2c501162bb3785d99a6d1e49d2453eb3)))
(br 135
(k 7 12 0x101454978f69d13a28d8a71af4214a9808a9629c65d9013852f4ea9415343286cd8083f68691a8ca93358a4450125ee14e8a3484cd242c571a7c71a420e315e5e20d3f358088097671a6cc5a08e32ce220a363c04c518ebb13a276025da7dc238438d15519672f14770a22059adc45c69f5e8909217098aa522e3860623c47a8d7b150c590c8c62acd6279)
(k 6 8 0x91a8c599f29119a50e027188aa46a318ecd76a7c31d662ccf9968f9087a1c35038a8bb31642e118e59915335da28ca9628c57189f2cc439c3234553abd)))))))
(br 112
(br 85
(k 7 11 0xa320c9d89722279a3a7d0f087a5d079d89521e8e254a325c8791b944c97a21c7946839677591465f90f2317f47429fc4b90e28d1e598a9236f9236ef2ce83a8f0323628e1ee52ccfe1ca7cc6c2cd15a3c0cd701206254bf25aa3107869de1674ad1e06798a982ed17a4692a28de23c90120ef90ad99907a3a550ab1)
(br 79
(br 125
(k 6 9 0x41ca544419d4a83cd4294f24d53a14a83bf49da3ac42c68ebb16289907908b144c26f132952f219d95b3041b66a52c9c369ca87222879354ce263052152a5e5e304869ca1b66a872c68ec5)
(br 120
(k 7 10 0x95c44315159d89aac4b3cbe670f28e16715316762c50d316670710d2ee66243474ed671b0e222a8ca74f23151546915979072ec96b1425eae486de25ecf1504a91a44b1c1fece978acbcde10d31ea299b162313)
(br 135
(k 7 10 0x12fa1a022750d9992f819e440d3350d3b8aa5429606b104b92c52c9e8649d1725c8b9e666314396021bc8f8a9e676a30c1628549cb4d8093731c2754a978a8bb18f334049ba0e6383fb95214bc567713)
(k 7 8 0x14b150798ad1c2ccf31b2060f2af21e6631677171598aa024d517769011ca9da6ac59c91518e99a94ed2027696999cd53b1313b898c522ebb909212cc9dc54f21672f44c8ab1d3a1ca3158290c5d0609d9e667172024868f030ed31516243159dc4d2f19))))
(br 67
(br 145
(k 7 10 0x1ca7f0af28e2a0ae99a94ad60bb4579391e23c92ee551b142be5656ac42f4fb3c4a33a89522d5a23294c0c8b89ccce0735419334a425e82850fd94a673572a745691a50cc53ed4a484fd2fe2e49d5714a4ea2e1a0bf8bc3513282a9bedca22a8d3ec1b57e4846d46c5df2bb)
(k 7 10 0x868a58ac0c8198e315cb131de25ce589c648d8e589afc4ce364ac62b9626f113a7ca72a38c572bec3962625a72be45d98ac10ad55666768e580860a033362a5e321ac7e9cb3322a2b582ed0fd8095ab10da2b58250df221b3344c3e5834352aed7f17))
(br 139
(k 7 13 0x1210ed3e65a9085486d3f53a8f18a484fd58abc57aee468d052b0446c55da11548e8e8b2bd6228d23132484fd15f1546d0d76bf1da6282658ae50b10bb899b65a1b62a226bb908b115ebb7ea3646226469632d11a5898b218c852ccc8a982ed10a638ad7eac4454c14c8f906d4dc551a20d4abb5f8294f251c04294f251aec6093629546c51164d8bd51ac61e6f)
(br 145
(k 7 12 0x992941fd6677a5c3be2a60bb489913908e54b95e22c4b9e4c1528990f28aa5aa551b1489a8ebb0879fa8b2be8e9b890bc4fd83ac45884595d3a548791de5e9528d3f91349d0719c13a54a364e27a9d839fd662c57e1625fa643c9629d57894c4c434e52a4b389c9d760556670341a3a4561e4a5ca9d1de4e51d81bb44e899c0d062bd1372b152e7b)
(k 6 9 0xb15fc9c5797e570bf3c53389a06879dc8193387b1c4cd3a7d91d45480c3e0621f0d21e80c0c628d63fb962697))))))
(br 118
(br 85
(br 139
(k 7 11 0x88c5427d013689f0f2ad40547090f92c65611a8c8f3114f88d80b34408f92484fc45011def936b04409518c951305f23e42bcae2223436a24a8a047946602b511d3e4d65445798243529a8be48a81ad2e8d2c6a3110d671a9658c266e23452d1a2347958c44469def942646335093de3291)
(br 129
(k 6 9 0x4947cc6c5a92216b0da09f32912d41cf75a8f760c740fe66c566e0ff0d8381660f297bd4c8ea5a0cd2c65b1b8091528a8aa44b5336534725a334919489129e5f9630917ec13366a0af48ca5df23)
(k 7 10 0x12e48e6a9f2a60ff4384af44b848ac49593ecd9bbe44fa4e4b90f0d046c450119b19a3acc4ac8ad047ccb6661fd1b4cd238688d123669fd670708f9391523c424fe8cace564dd194cc9ba828ccae1af707313b84d0c3f90ee39391123c8ad0e564dd0725c872a659bde360a5a4622b5305394b43057e58c5646ef)))
(br 79
(k 7 10 0x77c546392b4be0221df31b1019ac4c7798a7cc5c7c8e228252915aabe45568b1177845d8266c448999b096288aa44cd11748a728a91766c451b2322a1d7394b421d2286c565e45e263e5131f288c8c99a5aa8c5d9a25a84c5d061552ce5f1b10d8aa127591166c8c0f35133667170cd9a875cb5338bc4d2f19)
(br 145
(br 67
(k 6 10 0x8d48ca51925e3dc243054586a2e77c444195a304b55d919234a5ad522f910d9391146884c358a0b560be51177a944643c93aef3152e2757ebd117889f22127caed7eb1)
(k 7 11 0x2fd1142452d6a2bd7ef90b588a127ca94b092211648d16228d1d64897eb1212465092128abe6c24351942466be52217f091def960828ddf151deb518b093054a12eef4644bb343bc62c64f94ba4425e8228d23095e8cd4543bd2b8ac6509589bc163151077ccb46693a238eeeb19d1a1114a99a3ba656a3e44c94b0d3bd7e3bc7ca06335de991de62af52e7b))
(br 139
(k 7 12 0x424f921a4b502554912ee222055d808cd2228ea534b1df2d7c87120460be44197711182a8c054ab525a4090d204bda88e34cc8ad548aaee22176b1848c125221c832365e305519bc550905db05df2d7c8631ac2d499b05094c893b05514254b5580afc4cd5e575ee1f291668f996a122a3095e8cd1d72d2fd6319)
(k 7 10 0xb32bcc716640d32b52fc264bd8190d133032f626971f20918dbe477a26978c888bbc50e36f95a90941d135f889c04405de456062ab1b7c8f986ad41f303aa8306270380afc959de4561a1c71b7cc665e87)))))
(br 124
(br 85
(br 113
(k 7 11 0x9721c0d6974de2b23119ab88ca1e56243539bc0c395519ba5a4dd094b454b94d6085245633b1629b1224293336a1c2c53628dde592762a28d2a6666baa8a9232852d4c117e9e936e542442889214de918ad2351d40c868717)
(br 88
(k 7 11 0x23a445233bc99c657a0ce8bd55195683fc1c57c5c2f5558da1c408c66746a4422afb40c5708f8199e6e3ed033bd0e0c7512ce0e474ad15a96a044695b238ba1481a46ab88d24499a04488fe9f9b83face0e2649b21e48a35192aa968b5d56a257cce2ecd)
(k 7 11 0x889190d6ef91a5ca89224a8ef518729ae431716a489ca87055e1f3bac8a9cde2255d3721c28cbf9b90eef919fc21e0621e362569db361e2767f2ce0e2fc5991e94b34a31460de2fd0c8d903552328f66ccc51a249d8e546e863948d232a9999ae2f01)))
(br 79
(k 7 13 0x63c6466a2e2b44bceacd87c045eb8c2ee464a888ac323438af40445646e308ba0f3d22f1591aee4224287c0448421eab1591b8c43d2390aed2238d0111171c8d522651128647a1f0166a341bd1113287d1c87cec135322f5df233f821e07432cc1759a46d54a580890c651b4ecb5aaa529218cc5c5284cc843f91a87aac8dc697242469478c92306f4ad1cfe09bced478a984a697a915890712343d1d76fb)
(br 88
(k 7 12 0x11b1232f10166821c63a1967512bd231716610ab38bc3c5796650c8f20eb396831d0c8f132b38a88da1c772cc8babd222bc95a1e3fa3d9b230914688a915a3a0f233788d25ead20ebb0914699a2ee5b4743bec5e848d2abb2b61238c2b516479772308d919ec5e8ef4655a20e8da0745206556471546a1d22bf)
(k 7 11 0x45c870bf8b90f011234b8a35a84bc8c4b9071706d60856d0d8e875fb8c5f94737851ad499a465984dad686519bc1b51a41afe2e41c86a861cce312136d0d7f1706d9a8a1c851b2320ea3bed0ebb2324191a4b90f12e4388725ddf233f851c648da4639491151489ca878bafdc6bd))))
(br 139
(br 85
(k 6 9 0x11148484a44256b38c8cd3944ccd64496691a0bdc45546225520f78aa52591bd22e31232cd1e3981e62a8f51839a25070ce39acd22b1)
(br 140
(k 6 9 0x8f18a7193338cc5ada7c998cd4f890a7dc61caa327d8a21c9f58c8c0ba7ea7e668891d1232904ba1a249d7b8a312272a1c48e4289a7d8a9706f588fd12244d3a9f629eeb3)
(k 7 12 0x27c27e229d10e22a99a8b1111126517214fb1428a7ea74a29fa24448a1c951e4cd8aa7e2218a9f90a34589c62658a504b1848b11622658a71c843c893a75065888362825ea2c59983c906eb71c453f0f242485c610790a1248dfa8b588235232950448d1aaac44b10da52b8d0ebf)))
(br 85
(k 6 10 0x23621ccd95907a9923779fc2269a3f5273be2a49d6621c679188d0b33fa669128e0eb12469389199e1ee30fe5488d20e59d4e720b3a5a3459ac5221de97112a920e8aa463af7)
(br 79
(br 113
(k 5 8 0x1330eb77d14a398b2146c8c26eef8a94775843b1646f1123aa88362833d1dd70f)
(k 7 11 0x10d83bc50f0cd86c8c21e5e89bec2cc48bac3ad3a3f995e21fceb1670f21e7dccc4844391893bc52143d67473cac4879f64843cc3c9baaa95ace1ae42f193895c3c9bbedfa4ac51cbd0f10e1fde243cf24bc8ddf15139454fd425214b89744e3228c8d242838796f24697a435b22a7ed1c438832a9134e8cf337d88aa0f5328c4e94748acc7da3683ccc3fa8e4cd474789d7ec8c83aa299c4de2c5))
(k 6 9 0x9158afcb313a44d8a970ee28e9d339471dd1e2c57e1de9d24289b152f231064b8a3a571541de2267477d8455074e9c7475f81fb47a993977a569d17e1fb533be8e95ac64687)))))))))
(br 102
(br 115
(br 117
(br 118
(k 6 9 0x9f0ab548a15e92b89ca44d53e4d51787c648fa561414d91e1572d3fd0c55c7e1ef923e2ac9f8b91f7c84fd071f6384ca7c41b1c35ade5711)
(br 88
(k 6 9 0x569e71f20e3ce3eab13511e4dcae2229d0790a7c518a794af411f2b3ee22c7286959434ad36538408c639aac87a22968ad8ca8e3e4ac51a6663c65f6f9)
(k 7 11 0x136632f4a3028d331f7c8c72dc9f1f24fa6622222c722228df2991f24ac9186adc41d0d5f96e24546bd94a740ea253350fb9fc45068d5485591348cea4852b4d667114f9330999fa370d0991d6562ae3f110ab8fc3df247c44ea21ce37210a12c64d65691c351341ca57aa704da6b136381368186ca56ec5)))
(br 121
(k 7 11 0x9b15b949f2a30a308d7c95333888a916ee516ec70c248be6529d2823965226e421cb29256899f68fc848fa57114b872a2e6b3ee4623e94a22ab2524450fa39114863e9b7cac409b86adc89b1e5227c5ba6c4cd3e7b07b4fc8c256834fb0622c5)
(br 125
(k 7 13 0x1ef0d1473dc9d136c58cb9429cc546cd44652e26b0726aa0c25cab125672a3e20c5063ee5848e551d234d491814f2328a0e6a9d12e2764644c7cf72c632bd1ee27ef74a89d2345b936519d4ab548c52c58f112324444ae2256c43d8632a709d2c632a323288921464566571158aae6613273111999354ace6ab17a5b88ca2333485095390955a0c15158c655a4b509aa90913a44aa31972a8e3ef9)
(k 7 13 0xed18e40d04549ca63ca4889da18ac7468e558a5c589da3f92153c1c395627690d3965229c8ba4215ac727e5a27e122b72972ac44fa2eed4b8b11414e57a88c7c549395e8b172ca426a6b4fbb646252bd1ec395629b83a8c22e95b0494c1c47a868f8d6f97682aa9bccd1e1acb2cce861ce3ef90e617c53998e53e47321290a7e870758894b94bd23e51446cd6a6223192aa18e3f3599be54eab))))
(br 121
(br 88
(br 125
(k 6 8 0xc7b2c947298f4d17a28d0f7298f4115e4b8974ad66494accad8f111272dc16e9195a4f518abe4286ab11aaf4388b6388d5b8fd2dc5b9fb591c699d0d2f21)
(br 85
(k 7 12 0x3e428717212bd394f9479c621567271172f5c640d17222445f2bd478358f29759a3451c9f2864a606536568125684af51e485c60794b92733c8d66fd0b395a3e2cce526657a062e286a3c95338781cd02f911740a5e6e9b)
(k 7 13 0x1011ca8b9de973ac94a2275b1c3d8e34588b5b9661297ea428b1de7b10345d1e0f72977a8c4facd4250c22c9f23ebd88a12116e390bf4485168fadc2bca394845c543d8d71390bbc88a12909de2128511390a12815b8811173cc4445c85097eacd2f2311e1ec9b24eb30e3a6c942f5da7ccf6121254dc5c46be6222842d8f64d8e34f6128da5e430f)))
(br 85
(br 113
(k 7 12 0x4b98249d671104fd5e462ce4f0912984b9454a86939414d5112689bc449ea2b237e82854391a2c25e46b394c84888a3a64b32f5fa3884dcce4392f11548fd4f893aa215c94a5d515495133c45010ce4392f0946893c4493c26832b252495110ce9b4f83cc450121e36c2442647294688b1c41d481b1a669b081948572666b3ca368317)
(br 118
(k 7 12 0x20228b1788a348093788a7c48d1f818c124e99c450995d0415293891aa51a2a5274fc44468c19b8b3a0c0509959012a31127b0927e2e2469bc243d9232cd1b29819ac49e1217e8f9668d8b891c2454a6f298190107954a6693c45154265657)
(k 6 9 0xa0a2f11129506564454106da0c562e8183cd05668d22e2066e22337549114692126f1b5b94193be49b9378ba5208b4256eb340c11a6d59c5e8247ca0c5d2722e8dab247c8f88cddf275)))
(br 91
(k 7 10 0x282992f495be51f1d69d23e26d3a768c513e7ca6d070f08fc857a316224344597b212431f1ca88b168228ea2845c8e8248447d4393d0513157cbec94881a08a37c9114a44a9ca5ed048f84da4652f94e9254a447d2b4176afc25d662cd3a4248bc458a1da6293ab313a628f98fa6e1e13a9b5f8909f315315f68d)
(br 79
(k 7 11 0xc521290a6a88b8c49d378881028395899ab67b9bc458a505c613f49e561ae6f1176ad406b59a349084e8d6977cbbe2a1470916711769090879588b8bc458a44cfd2427ec245998b1171c8c2ccef26e2a50459c458a445da242889ec88a6dc70f)
(br 94
(k 7 10 0x8f91f7dabc3f48d4b8978facc14663c9e822c251ea3150fb9383789791c551b417c8b33ad273e4152fb999ec5f9664558e8d88a7425cbfa081ee6a24e959ee82ef5083c942939ee22ed07b1fabf3ed15518bf3ed5e235660f6a32467dabc46ace22e3)
(k 7 9 0x14110efb1fa1c74177a5c45e7e8a9da3bc43a2c7762a847c92944477be67eb51de5091a2344685750a2dc64a4f93b4e35a849e831547c24f09a0a22e37dabc235f2779033bc8b87b77c25117687b45c1ac7b90851c251b94bbdc6bf))))))
(br 118
(br 85
(br 129
(k 7 11 0x48cb0a8260c7caac6c50e6623ca8d566e95c544c941544e21527560cb45063e918a0c7d154b4a0c8e8e4b49ac8d3e48cbad06570903ad1a368bb474ad421233ad072668e83141929332b4088fbad0708d45a64a89531458f9668d91a832548ca425b072523e4eba0c7ec21032d4a4ba45c54cb58220f294ec9b85da5c5e4b01)
(br 124
(k 7 11 0x182305032d07f4b86740c3c84a5ab18b8cb656287150e250d8317aa91f0c13facc25d6653d541c65a50612155828f87c8c4dd43918b38b93709f3fd0c1fe5ab32868f878c148d178fbac9492d2f821a673711799d0d3620e9ba8695ccd1e18e3e22f43117aa91f372672b47cd65551f54d235383a8913594f5f26a96c1d671b)
(br 149
(k 7 10 0x45e2a83a344791525ac13594e9f11e53d4c4cd2e8a90983ac42131743c8cc7d2e1651f213178a8a960b8c9a952948a988955143350ce3fd0c6086b23e72a98491542447e8258bde332320288854ce420673099190920e5ac065a1829cc242351f0111f118790916f0fa0845a9c5714248a7c8482aa12a7879ef4111a1746548ac632b3)
(k 7 12 0x12348c1c3ac4fc8d5223c9190671a8471c7e4e5bc440ff432a6470916638c59c6e3225a50cb391ca60e54ca1a7cb31d63ad3e59c661e21f2314e87c6e1335222145919671146848e4a8d0b3a5a3e48c91b8c91acd1a58c44999ef19488b111e38cb3468e32cd63111669192371c261e4b53348ceb0b33064617450a65c7092324f646136e39bc453e41cb303cccd2e60b8e0317))))
(br 117
(k 7 11 0x21ee331c43d7abf12e0f6f91f288af57e23258be4a912950af54f2310f51843c918cac5671712b89a4e081cbe27012368bbe65a12b3ac042ceb695a86f924a93a5711878f912b50c464638d432844bacc2854f2306b285c624a88cfd67178ca7c45d662cd2b45e2644cb38788c92b87acc8bc4d2e44c50df30f11380c0d7eb7)
(br 113
(br 79
(k 7 11 0x4b4598f68da565362f0f0a13691b1ee1f2312d8992d8da2e45c971434d1368da56b387c041ec4d1e61e2a4c591c4446e7e27f014490f44cc5284f643d662224896a63c6c4d8b33dc3e8e1ed354adfe25c4d90f95ace2e132a1444912d64719)
(k 6 9 0x22aef91ca48bc251122e244a177c6418e59a463228c1cd2e3db1c378f6b38788922e971fe8bace02b10a9264a15f8bf43c29d4259c8e22454a72ccbf2467fa0c284b33dc3e32bd))
(br 89
(br 91
(k 6 9 0x45d1b25680c4c4fc97488a5a44c707b9cd229718e839589108980a5648a5c95a0e2719119ba9829c83fcac9a276a6c6497a76a6c044d8f695d06270f)
(k 7 10 0x1ff010c79591725d23191191118ba35232312337883cecf70f1de3bd422468d8f6ef878912847fa0e32bd21e4bd358c92f45e5a81825cfe5acb4368974896b1910725d173f94f0f958f92d44b8974884691e3dd1d6b1922e41c46a3e8e53c3e3623484a7277af484a23172324e66a22ec11033984cac4b5357ca128889aa44b58cc6e469f))
(k 7 9 0x1172a61b5192d62e9f12287adc8c81ee32bd4185e9df0987917809192d46289ac65234b4d6974fa8c29c9f509015f891a122fdf35526a96c3c5bc054645c9f0bf84c5443d3ec116e4696a21e4063eb75fbe53703)))))
(br 124
(br 85
(br 83
(k 7 12 0x1370b39dc7d2b2428cccc466671b1d6545337d8aac85194a460c7e060a26d18c71464879224fa36373511f758b1c7d2b4cdf654c9593e319675f8dc444ddf621f3d25337818ad959274a5378dadc216024dd3b7da36119a8cac94cde061f6aac6e66ff0c626b55609358f8ad2454543d2b122244c62f4e22456e5d48b42448c6d1b558a95511a8f2aa8b11eaa8c6c19e92b244aaab65323)
(br 88
(k 7 11 0x103257230969299197e8648e3f07099cdeaa22e73a18738f91f7580ff07a1a3f35206069b1023a90f389032070f22a87c8d1a4cc4fbac8f93e4d4ffa7c0c3967a456564a515a18638fc8e5a1467521e711014acc68511b3aa46328f11e4592d445020ce6506732c652223c974683fa3e970cb0742acc50d2e50e4e25a8f9b88390e91cd441ea284cee3e244971219bd548aa2296a328f12d3960e9398e66fb)
(k 7 11 0x7fd3561444728e290923608a6cae22990e2ad0656086572a4450d1e43d55599d62671f137371554b55a4cd0e0623cb39588f256396c2264c1a1935f68120647c2150247e23277589ba6c8f11f432cc3989b3391e3790f1f25a11d1f4d91947cce36214458b533a042cd4393a3eeb16e23c8540c0cfe06345e864dd1799893d7d671b1599b8818bc0cd701)))
(br 125
(br 88
(k 6 11 0x25ca71674726a8898e23e6f20511518a39788b31e8e8714e2868ccfc8a93f8cd554651d672312d455195188c83adc65b4759bfc26459c66aa9689a1278ad0c51e332f0ae535474ccb4c6b7)
(k 7 10 0x8fabcb322a889473fc43c46a24bd471468c8a3ac31593c8e829d10991895c8d4710711438aac849ba67517fa9c4192d4c848512835e89a4652114690a0626c44a0ca384d0416b54d8e8344cb4c620c40a1c99106bd08b1ee060914c8915ea2e46599341fe865365a29aad2c6a1b94a1ac3479385461222537479598e2ab7))
(br 117
(k 7 10 0x29c29e4628c8cace2e9717e13abf29e46bd22e176567782b62a88c056a25f1514d59823d1ab39dc06323bc3f85897467a3acc20e8ea78788abbca791a7ca1891a56809adde46d2b0ff0f598b1404539662cd2395859c6603294690d0c6436529d27a94a9c35c057eb7)
(br 89
(k 7 10 0x2dc04910f70f11e53c8c4adfe23e729bc489ca6391a5c8b89120dfe1ee1e46437a5c126c288a3646bd09b87a321fc4bc644462a80c3c80ad6561474bc64236030f14eb58d93d08ba36221d5831591a7c8b921202c78d8634a48d253030a74189d2028910ab12af1f4bcae3209b2b87858a5c47e2e5e9348f92b8a906630e52452e41ca646b7)
(k 6 11 0x14f197f848cff8aa03194f87f29d1f5b891a9c29d3e50c9d2c4a722e87c7d6e9b4684dc056a21c45818e3ea74dadd7f03)))))
(br 127
(br 85
(br 88
(k 7 11 0x242555438bb8c395f650d19282a781c547e871c5d034ac50cfee5949032bb2b4d521122bd1ee71a7e3323053999f64a647070fd94a2222c972463221e488817e9113fcace5ba88f11e8510f14f2b4051a4a501479fc478e53dcfe912328d9199182d8d68d3f4baa227f95a5ebe245213f47d9fe0eb3)
(br 113
(k 7 12 0x29a48c45ace42bd0690812864659a7c7ea3642306333524248455643158c90306b80c5d214684c8c721183199ad0417b5548493967a1b962a25c4c88137d044b9013fa362f2911a87915465413593522f15305424adf64644bc3c4d6329f0759ad056711)
(k 7 9 0xe54843965290acc20d432ce53031ca90bec15b949ac4a5413fcad670120648cc195894c0d2b4184a6332b48c91a574159bdc236462432313d91cd53e28294a65ca4646088d8ad048aca60610195a371120281a429aa35662066724294a0c8ca6a9f222243232530333a357aa7)))
(br 94
(k 7 12 0x94c8c1c4fd5391541c6487a32485394a51543c8ac66264652991a8c284909228d2c6522371187848c5448bdc488974fac632b322a284b34a6468788b28441abca321e2c5221ad3eb38cb8c539622a5357191514622c9aa7e8353b8e322745355146c54b138e22fb)
(br 88
(k 7 12 0x7e94ea111390bec25d16123509f68b5387b4fb8c72825a6b9da7c80a52e509ac653e485cae34b89da5a43e228cb1c9aa5ae57da8c80a52113486033b46d2b4b88ba849705ba3697488b772ca6465748bc844fcd6320f27295b406562035f3dd0495a37118783d8fe4592ee51d41ed224d4eb19445f6b3)
(k 6 8 0x2572394a0c4a6262026b4ba8c43e564ae525052d10127633114b92140495a1f110a92572191ca51ab312188863d0490c462afb))))
(br 136
(br 91
(br 125
(k 6 7 0xf71538fb1c47e2a1d48d62a1f210759c81d5072f7bc341d741598b13149c883a8c55fa51c8da471f454c72b)
(k 7 12 0x2562362f1f1233594f1b15625d39504314a72c4cefd8785895628b3f46c66363dc7b86522f41628459a53a244852568158a5c4894e7baac94a4295a7e22c7313e959ac5f8ba3646b312b05495d164e48493b2b35a356625c8b98ec509c9adee8092e40480cad06b38c97f13097898214ab2be9fa36031943d664357eeb))
(br 85
(br 88
(k 7 9 0x1675f0e333d4c8f96671c5c75a469f23e7588f47e46245f6233233ec7dbad6606793acc458ce57c8ceb71d1c5391e7d8759fc8ba35661d67971c3c4ba2a839c65651929afd91907073468573fc5c464c63f99d672b)
(k 7 11 0x43c8bc8c839668fbac48cb3468fb0feb3a99072cd3ef710f4ae820da83a98794f87d8b375cd49985159a472b2367d927918b375d4d1aa7050c3c43bec8783dd22fd7d95ea60795092a3ad231f4d68245c2a6909d6463ed2375d1c3ee2a91cac3f8ce4d459cf4f30f46875c5c338eb3cc3cb0c8d3ee3))
(k 7 11 0x10f599d621eb37184bac4a714ee37d819d669d05099d66b112b435d6163477d8a123566a7067598fb2a695a854ee3919ec48c6394e8328df621f151f65f95f2371a1c236f72370f27a3f5278a9ef235985387959c3dd6237230468fe9a9e5670f1664566e3f48a9e61e454b191a85c69f)))
(k 7 11 0x8a9eebf3ac4588b5fb8c13e91a5e262fdc6285d6a3046ade52908911ee71a7c5b9fb2b8c8758deb138e1eb30e5244a194a124ac2832395a3c81872d0646bf23248d2ba0acdee4842464a2eca5c63f423e47c8e9a7ec241231f38e46244fd59c64599c67596d1073fda42a91b8191817d228d928839667f2e88f17cb3246917eca562ab)))))))
(br 99
(br 121
(br 88
(br 125
(k 7 11 0x465110a1c9d338cbe444d1d94b940971ee9b479592b8892b46652fd24a999599589d27e813965249d3316eac91b17b512768f2b8c93f4ec8cccca1c9df31523238e4a464454b3a8c968e8885296ea38e3a1c9e9a2872727f2ba08fd2352731653090731ed5b9d8fd9f873a1845a1e93cec87d0c46929445fb3f2b89d8fd2367f15af9274ec71cdc4b91545d0e3a49d192366721)
(br 115
(k 5 9 0x8f06b89a8cbb2428491114793a57191013bc95294e9274bc88cac40ca5fab3)
(br 95
(k 6 9 0x46c97097c54469377ec84a190997c65d67313a275f224294d0d4a266873ac46be51ebb115424214bd4bc649bc3ece14e8d08d8d9153f65e99a5eaa11b1b4cd1e7b)
(br 135
(k 6 11 0x478b6a30a53e4ee454f947aec5292e7c847d0ca1a7697a3290c4e2a2949771a2c2b699d55de12e46d55c61e48d479ec4b8ee2848d4587722d6e23444d172f29f3b2591d234f6b3)
(k 7 13 0x97212759cca310962a2c314474588b22a7c955759ac3d9d6c5538eb0f24e9ed1e1e49d11c5b598a8a4284a34bd14745895235664ed2f52d3775bf49d5092f06b4893a3fc9d7ecac4e97a204952f5fa411093f66e2b276a9e5e212730fd4451e7b1fab395d7c899fe948a7116ef97884a2e75a866b116a10f2b39595c50d3b13a3cd2ca1d45fb1d08546c7990a2a11e7b4eccd2f19)))))
(br 82
(br 125
(k 7 9 0x1c71d22af90e324f15a6850b8cc59ac24274f64685fa9cc52e31d408fd3e484a3543290bf4cd3a4d48abf54e10f474fc4690f335d87317c9ba8c99a1c99afdc62668762c449989da972924e46ccd4e2674b11a2355b3f10e2352945d0d7721)
(k 7 11 0x29ce31c625e7962a2c484f60f2a72cc484b33d90ebba5ad41c73b518ed08d86a9c46eaae33d88ea148d2868688dca5354ceaa875dafc18aa32cc96166ed314e32d8ed18b470f2a72124de22e34587797f150ef889c2ed07691c673c90d5fa9c4d61255622e33d92518b3526af92669aa4b1122a99a4a9a9139cb84a3843be49f47687215dc3c28c75a56b31ee022cd8a4cc485273dacd76e7))
(br 94
(br 113
(k 6 10 0x7da2449df715095bf5f62457e095a7bec9dafe2b111fa23462a0cfb448a313e5396e8d25697a0c4eafc7e88322e26a18ac64484832863246d7e2fc93c85f6f9)
(br 98
(k 6 7 0x29cf71925645841c554f2f15b44a2a7589d3ac8ca82284fb35c5517131f63ecf608b34a8499bee2aa3)
(br 118
(k 6 9 0x254a30ef888779ee12790a723cf62a2a927509455061e43bd2b3cc348f15199a7225e5184a2a6b4bc644b9114ea122333b8a9d645497c24f6bf)
(k 7 12 0x758f6791194ba8c75afc4b97e225f61eceb3cc843ed127cb9429c8f87a22445f62227b1c2954bcbf41820e6e779f6f951a7444d06107134b81fe6b898f69712b89a0d3a1168d1fe40a5c4bd4740913ada5683538ef097275171309dc4d163da9e1e28224e9dc654135a2c22d3e2868b4b89da2d4f2112e459114ea5493a66a37d88d14246a0441a757f15))))
(br 91
(k 7 12 0x35a5c7cbec738869458ca826b4bacc2ccf950a8c8da564ad064687ca5c8d4e8ef44e1e0d64aa2c93a76a3113459469d7dc543f5064747ea3a9508b41ab45191d4ba763244c274955984ba14c1274d72b73c045081ad1a8b119458c150a0e261caadc648aa8494bed46c511a4ad062ce1eed222949f20a389cec398952dcac7c87c9ad2e2cd1b1b8c91b23a22a9ccacfd88a5441a4f210f993a8df6e3)
(br 79
(br 113
(k 6 12 0x44e12909fb35444f911d909217cad420c7ba689090f2b46c88cec9da3645c4d2e3b62a4bd1b7cc64455165d8f70f1199aa3a28df2257675662223a88a5d153e48708d9fcee42fb)
(br 125
(k 6 8 0x3e456b0488a744745467f114482ec9c2754623643337caec9a8c18e87b4cc99cfcc188b149087e91b218e85686746c85f2256c53f62315)
(br 83
(k 5 7 0x97a268325e22c45a36262b72f11675c4d07191061ed6a116c150cdc3d9169083851d8aa2e270f)
(k 7 11 0x11b1904eb86331516a73c0411640a848d8ca6e73b14435da8098a45450c04ed316323144ea430173895b847092b3adce8cc043066a5453f45439d1935b065645b16262aa29a5d3f54301045b0626c525eed9ba0c39e02759762027b3ac8cc54464e795a1eb25183596a4491939dd7010818c93b87c544563287aee268f))))
(k 7 12 0x2fc5fa0c51e5e0919a9ae26b30fb9a9f288ccc4e966c51f25f92159aec314bb3bd462fce716aed1ce1b57ebb548c5508830f93792e3e507191163d9135dc3c3d8d65db9d3a22ac502fcd6975a85f9ecb354bb4a58f644d161ec76939434f92ecbc94a2b1359a742ccd61e51617454c8486a42793d8869ed7ea71de5396629e4243c90c66261297c9113b4f6a9226a75faed1ae1))))))
(br 115
(br 93
(br 82
(k 6 10 0x46d170889fdf65fccc2ba87959170f14452b2b4d9335f8909d4877d9cc5f8877da8c8fa2e7d87919c1f9dc908fd4a9ee56b3)
(k 7 12 0x2ed0ca323e9587cc7e669d0e13e4eda19111464cd0ef97da7c4fc43be4eb4acee3acf910e1add62669f13a877c98df61f31f0ba76d0c3ae42734d87b0e6f93ad7e1ec9f9337ca1c7c94775c8447dd6bf418f138511254445354eea247c7fcacd62232ba3c85668d0a38f929445f613b3328cbf11a232874e89d96bedf20c71f27dd62349d28d66b1))
(br 117
(k 7 12 0x2042a642f90ea41c44bd166a50b320e2252884a0d7a1134fc466644c95922b322651d7e831664ae26b7086afd06bd94a747e816f4394c861a083958b74889ca466a8d272a52f626c516613b2989888c4d3e0732ce3e15a96a6e267552c0425c8322e8fa6c8face5e23f0923f014452a4344d909212bd41c7d7eed1119597e2f431a3e3e425f60c71f2220c71f0fd94cae024850948a5d66b1)
(br 89
(br 125
(k 5 9 0x11307b18c675b91d528f9234a54ec7c14b1f9095b1071f89b143a922425cab1)
(br 137
(k 7 11 0x9c90a6b03ac34d6b708d386b61c24d4e14694b5b4ec7c8e88e9d4e14e84ac9b3865a8152c04112e12052e19c429ad3606f1ad6a3c89592c791ae5a972751a23d4ac52a28492b111849ad3a070d06034b0852d935394d75b4ae5ab1)
(k 7 11 0x43c6b1fb1f075808429749762c84888fd70875386024b5da95222444e121a106434d72f7eca53a4e47912f216284ece49cc45da8d0f2909211021ee8e791fa95809da11e4b2423c85f19d2a9b0ea40511709ee3ea5070cb447d6e70a760247e1e276220975b22e6b097359194a4e125c7dfab1)))
(br 125
(k 6 10 0xf916e831f24751115b4152a8c898c14189aaf4a52a284a5af91197ca233317a3fcb77cca5469d12d8fa66212ad252e5449115291113a56c65f2b110e29642899110bd4b983210bd4b91160c4d06c5)
(k 7 12 0x11f2dc8fa35011352ba3953986976b65b90256d1ac516e4685bca494a4a2de5ae1ada24a093526aad1c32d2428bc76024b5394ec86a5a8e92d809fd1f25a0f27512d3fb8429a1e735b62a947097a4cd5b2329aab4bd588e125ab102dcd72d5889d43435cb5c35b449014ecad9418fa6d4aa3)))))
(br 127
(br 125
(br 88
(k 7 11 0x4552915324294a333b8ac4c4a4fe4a48789aec9da7e998908e545652928f915b158cceede49478c747cc548ac648a9cb29a18f13e48722a99cec5d95a112c572ca65aa32429d89d948948ea7b3c48eb94a2119a3cec729762ece52eca65ab3)
(br 94
(k 6 8 0x11313b4a627151119989d396524a494c562614f3f18a19c9753cce42831198a88a9517c9ae5221c9120c8a9ac8e8d3336288b20c811164b98d4ea3)
(k 7 12 0x14e5dccc4e9335da8c4a421d3b334d8874858a0fe955d8f1444a1ca488a1c15abb99c84c611b94c85660a631a6c78937152222ee42c50fe4e94e21d365994b10f4f5dca6262871531425d8a4eccc1e4c6378a94b50ebb51a94899462cc9dc849da8c1fc3f8d68da0a3a43653138a851a27414442948da0c844b64272ca58ab7)))
(br 89
(br 88
(k 6 9 0x72ced1b2032b11337aec8091b72a569712d3c8794e87b236974883da3577191163b91b2327ecec9daecde236234fd9daecf70f25a1772d9d8771fc4a91a5b11a9705b2ecba6f095289ec7eb8656f1)
(k 7 11 0x1d444d212427b95a0c20c549be26bb08da267f808214df135d88dc041ec6f46d77211012ecdf135a92120205d449bd77137888b226bb054c8576809ee1ea52864863620d0f25480c865622c2451d8a87f11a6b62a029743e26b7))
(br 93
(k 7 11 0x12127ca556e66a72670713e1ed2141cac20d3a18b534d84ec54369fa87a253e12d3f64286952890ce54d0d96c551a13b78c55075888b26c3f8de43ad42348b5087ec852d62bc42a21e4b6874dc3d4b13)
(br 129
(k 6 9 0x2f4b14b9ac5ea9c5b84fb04f92ce43e5f151821073943e2b1316b2b708c525c4fad48a83cd0dda62c3d4a9b)
(k 7 12 0xb15390f20c58a9d1622441c546296e4657a1cb3b58a5cd618a94d6c3f98a2029d3152e243152568e9cb2928650c056a454c50a13169b0187850c5450c049094196b15e2a5087a1d3a12e9d396524b42748d41d5478b94ad94e99c3e2a43c4f90eb5075998d6aacb41ac7f9693aa180843ece8716a5352d368b560a7c95a1e8d62b853713)))))
(br 91
(br 125
(br 124
(k 6 10 0x4a48711a5697a439464a4bd15341a1c96a8e3e8923e50d2947d469d13749d461535055a6311d4693750d5b292f642e324e57d1d9b842d3442c765a2b44ea5ae508b24ea3a188596c7652b1)
(k 7 10 0x4dc5192159cec9da6f29276a9c542cd2a13ab358d1c455460674493a952c5661124e962b3a385893b5352ab3089438a6a252a83a9c7c4ec58d4e3e564b19b89c94a29b39545fa950eb7ea12b195915304eb033c54eb7ecee42e3))
(br 113
(k 7 11 0x121226456763065626e37110a38aa5290be42c61280917287032421ac7b58c6c49d1775a36a17ccb44e9522763a1627b2cc90a269b48839a6c3ae2e899ad3e236608812349f75c4427dd627c878dbe5424acaec6c8dbe4958b18dbb43951d4d9d695a77174b88bd6c444ed8f98a445432b41c647591322612f1d8acec89bae22f1)
(br 117
(k 5 8 0xed113809297c9da2370110159bb65a970b18884ec04b17ca842c622f1)
(k 7 12 0x4bac63213ab11628fbb61e404589f2a11627089d235f276c647c83da54b176c3e36b3035a6c1ad8a80c64234bd418b311d44a6e3ef18885086b4b9214e52d4051541d6c629424b8f12029720eb625a9713aa11128ebc63e9b1064b8c5276320838fc75e2b370c4c3e63e297292564ee1eed09d50b856614762b048e98a4ea5c6293aa108d8f843d1c5190f1f4ebe49ba563e63e26f472a71f87bb53703))))
(br 79
(br 112
(k 7 11 0x62a0c6bad847bc4979d81e2a59793743e771506d5086d2956b010a5235e23949ccb488bc4da2356a3c4b560b153713076a3462a8429e1e839e4a394a1e5dab50ed3161e3b56ac14dc0c8d8a7878294a8cfc52c56777308f9dc3e26bb)
(br 118
(k 6 9 0x16a0b1a9cac47cce1ebb12f0a797c3d3703232eb1018da2e10197c6c9ba03175a8c54bc99a5a84c5e322a49b1362c44dcbc8f550e6455374312e52b161ee3)
(br 124
(k 7 11 0x11e4dcb49d8788c96a87d0e36bb090a87150a197c05370308fa1bac4856a508a19b8a3a5f5517a43a86321ac174d73b2842ea42b52aa4868f19819214b44856a484b150cdc4448e56521a1943198bb8c08f8ca75622072126681ac41964e8ca8e2a44454a32a323a88a32b10f631a6e4667f2171899aec92a5a72b8c17a55849194894338dca25c7188cb8cf6654eac68efb)
(k 6 12 0x9718af189a8ceb09da2632454eb78b8c99a2a29dd6146a9cfca9c544a8eb58d1c3ac971b444cc52aaa4792750651ccdf646c8dbec8d8fd879f644de34d1e24ae1e11b3b7dc548992b7dbadc711))))
(br 139
(br 94
(k 6 8 0xa52c4379064bb1626a30a141bac464f1115248e2a14588b1f33b518295170f236358f945afd0ee3)
(br 112
(k 7 10 0x169544818ea344cc834e8e56295d3f602870b1728e53f602a3041a3441a1e898275f2838fa1d370316a7888ec6c13a5d8ec4c7ecad1a4ad190fd95bc562b309b9097e2ce262268f2fc4688d4eacd622266f26cbf5288f0f941c7c52c4c89a2a7c9253e5524cd1352afd0ebb)
(k 7 9 0x88c3c2ed0eb5136718875dafc4d8b39094611f4ba6ce343821e069b38c25ae343aed7ef908f5d9c659824632e33ad2e2ecb3232e31c68750818d1615a7343b8d7e176425c6425670f1d6425661229771c6425c8b7189d10ee35dafddab1)))
(br 67
(k 7 13 0x47d1551bec2fe9a3ecbf8ab8c5d8a185f96b018fa6e061caa10ad394455418faee76bf7183fc549d15a72b8df60a34ebec81a36244e58c8e57db8d7a2ed0323640e5a27632e314615b09395c6fb58be41f30f5d88fafc5da5f190b23058b0f718bf1f30f16a38e1e5fcbe06ed08fa74c514b1518b394ac62c3c8a93a9692d7ec044da8e2603e63f014b87cc056a44d4787a6e06e1)
(k 6 10 0xbf0bf80bac59c0c5fb8c7597e2cce346ac42069b5a97e2cc3ab8e1e4250f059a463287ced62ed0295f246e22bf3c43b6ab0f7191f076a0e3e446aabf75af446d6626c8314a4748329566b543e06e1))))))))
(br 98
(br 115
(br 89
(br 137
(br 53
(k 7 12 0x57c9cd5c55e56758852c48d21a72a4299a5cf44ec4dd2ceb9e89127c4be730d09f4e93948cd449d2d4e5354f9394cb96b6470b74e8b74c8492c49ca428d0e596a7290a6490add2e223271822d5c32d26b39183214fd3c3795e4ad354e5211822dcb53e2d43965a908bd9ca24609e4475324853546a152f670f1a594148c42ca5354be8a4d44c8f22d50246d649ac04eb9c84c91b5923b013ae42a7)
(br 75
(k 7 11 0x2f48d2422f6725d17a394f123f212e962272f123f21469bc1bc634691117490a026f4c8e558a14a0a1e3acf7a285d2bc673dc26b06422c4993065a47431c34bd9ca049589ace52126b2b132eb2ea0c4b52126b39319623ad213950f12456c9675ce57a79)
(k 7 11 0x8d0da4cb0446ad4728f14d94e85135768e58e87b5ea444e93e5889ca74915e8e52334521b3913a5acb48697b214c9540de304b6894f84c8999ca244ca1536384a0c6539214751e51e10c529325b0bd909c2fb1214e5414cbad06264489335b1359ca42a720290c7cf75d09f9085791e9b29d0a54879272af1da6704ca225ba28bd9cbdd222644e4f72da7d6a23a76a64218f72da7d8281)))
(br 88
(k 7 11 0x21f212564490f21eeb3cbc405590cad0f44887833d46571912b8c98502465292770143cf2fd11243cf2e528a45cb0933214657a7689da46bd1232333bb2c851104095632114ff48cf3297ea44394d62428d3f54e43ce51fe2027ecec7eca4972b3ec9aa4296bad2e85)
(br 123
(k 7 11 0x52c47e22bb22e23a7697b514b42057afd8c85ed44a2923410ea4c97b2117af18682d53341272e11214c899609fb1d80cac979390bd488bd90d044d8bd39cbc9fa8ea2ab6b0c8e3225e91c8491cfe22fb)
(br 144
(k 7 13 0x731fa87a865b0f64ba8e5394335d2c1e51a0bae530532bb11a47511234ea948975e8889d446ca44b922bd16a48e8a8c91d3fd829915947296a747c7f9ae5e264af11a4cad44f932c1708839fe80ca4e12944baf4f32b10720f294690d3f52d305321e54a22e83a1e43cf29728e8fa457aeb0812648d17a794b8bd0f28d12f2953889235295d89923472922bd0bd9ac1c7ec463efb)
(k 7 11 0x139223451827290d4648d9c9b4405114e9ca60c3c445014e55146ad446502296020677da6622fd0c18c91f80bac09972b842f646f18687ecac9fc8e223fc4050da5bcc4e4fd8c92b88c8c3f632eb979ac2d4919491d0f39c8eb96cd602789394b48ea2eb5709394b4fd3c496b854a23287b947593d95a32f11d6838f187ce48ca7294bf57a79)))))
(br 93
(br 79
(k 7 11 0x41d2b257172771b22323222435114392b4d84353588c6c60cac88c8d4e46e0f3d119224a523ac1958a791bdc3f43bb065610d88a6b1b7d84d9f6a53041763a9ac1e8629c5291d60bed0799895a9d070f73abee4721)
(k 7 10 0x9d13a3c9ee3cd233590756c76ab270d0e368d0f27b879ce4fdae8f148636a51213cd3648491bdd0626b010c1acc847da5678c450ea90894d87991b99cfd234e8c148c839821f683d048ca1ae191a1c21e46f705d839823ed0791c8532e5))
(br 117
(k 6 9 0x993cc4a642812a441a5222687a0e42bd2268ba42589071e62726b48c4c90921869453c5214e626835eabc504a19f6154af95ca64212d42923298990d48448c4d7ab7)
(br 121
(k 6 11 0x27c7e94a405136088948c4fb055e44d6f2b0af97a26fb16a1b58244c36a26c19a913548fd5e83cbf61a44dca11e2f54f2b10e4650d97bec5ec4d5e7b0a95286b47e7e9b)
(k 7 11 0x256549ca8b8a912d4fa1e9cc34e544d6ca51022369f23ae553c1c1829972952394fd153215e848a3486a268c9197e899cfe42bd57891242bd0979090d38491c75eee55b8918e599c65111238ca22f71514e9ca60c4c919523dd334b8e14440f4ea2ec7583214f853c1c48cfca91624860e2c67ee528e7ba7d36fb)))))
(br 121
(br 125
(br 91
(k 5 8 0x2bd06385412351622d0e4a4a0c8d3751c34a093b4dd1f28270ab32351962e5)
(br 83
(k 7 13 0x27484af4a913a15265296ada0e26518e1424f2b30a5304b3a5860c6cfd14a5ec265e3f5632b07eac6522f4418f2e123a94ac566264bd2c62a1331d60b94304a5a58c1504529e4a0a7294a865e1665298289a0c3065e6b28c545415e94a79b79414a460923091455065e9bc4c5e9e427eb6b3a1ca22f5524ac9194b3714270cbeb30d)
(k 6 8 0x2cca317aaf176396669f1094fcdc59946212bd578608b18ac9d3e570bd5785dc4d3e464529e5135999c29576548b1036a757651b85ca23243623334bc5062b2713584a32889118ad9d3e87)))
(br 90
(k 7 10 0x1033bc93a2e53acc44d1972a1c282877283bd0ee55184a472d0480c764e1ac41a8e2e6f10143e5e119506bb178999d66991c23bc36cac91c351788846a6c8c9ec869c2808fd8c9ae5e1115dc9d171373d902671024ad063b48da0472974f6a7898939ed4612b60c44869031522a435831922260c3c286324acef88c8d0e9f)
(br 135
(k 7 12 0x2cc24e8f4f96613d36102a71d620a351622cb714e5bacc9f41c4c14a46a9d164d848e1270c35175da1c4d612282b35e88a94a60a2c869debb709e44d8851e566454eb14e792128aa3516b12b628315508ef14ebd2c4f25051d2065061a77c548a8b759c6477c46de2f4a55493738c2c4a599a6cbb8b8b10adaf68258c25d6a3)
(br 140
(br 65
(k 7 10 0x1333f44386d3f487538913f5665bd2c7287b5e84cb94284da285fabd5387e88b48af4489d67ea656625645bf53f2f10e5e8408bdae89f35c9c2649f7e9d71759840a649f1d7350c14c9c2e5142459fabd53822e6efd182124fd45cad6f131ca21a8b2ba45e1a9aacc7e94270b953222d1740ce55b89ba2c89d6d3e53d2f4dc59a2f5b226245674b142489ed7aa3)
(k 7 11 0x21ae51764348b395469910339546b713a0f67e9e48ac4d165b88f22c45c543f4ee539ed46bd08b7ea0628d7ab1113369222c5fa2ec9cc4cfd918fd1b4bd8a9829f16629c3cace5e2f626214b6212b322a84cbc459669a97a8bc4cda21a95a06177458bc8c8697b15115425391e65e1ae262f562b34889a9458bc4c40ac5d68d))
(br 80
(br 145
(k 7 12 0x1fb2b25681bac4a6064e8eb609527b1024f97a7305e9e5133692244cb1758a52f4b17ea2c438870f7134f909252fd58abc21cb139872a1c6b41adc3c89f89aec22e1a549ca1623dc44adc257a4e5091632981894a234b22c29e2a454fd2a65226f39889eddea3)
(k 6 9 0x6d207332444ae22fd29422d4a1ac45c4d3ec10bd84a064e5414a61aeb1d64450d6088389962b70d222cae385114a56e2f4f6264b12f5d6a3))
(k 6 10 0x81ca444c77a1c43a262cd631748c4448881589c22c623151d7390f21d7419789a8b30b69f28a2e75d05118996309))))))
(br 112
(br 93
(br 79
(k 7 11 0x90917899b47ba260db1372a844848a966f79595f8d83dbb53b242ff1da88d7c8b9be26b50f78d887484f79589dc4490bfc5292188d7c3de768b9be26f11463fd3589c3c29511439ee44c4491b217f86d3de8efb)
(k 7 11 0x14b1345846c4d67271dc72bdc2cc45a9e267b10618d12608b5598609bc44d164195d4a12395a268b14a8abbc3c9154b4da7886f5a89990acd1b171f625a90bc47d87b5aa64899ee90a3566ff21e1e27543e4614a898a57d90d53c8d1644c25b13789137dbfc5f48b4ec8dca87))
(br 89
(br 125
(k 7 11 0x33ce51d39460a427296aa72b68384eca51f538ada8f271ca972430737c8c3a921419214b5caff0b511240b06265888951890a9c97a769aa5b27ada8e47497c45ee9f27221a89788997291309b36a3af713e1752e1750247533216086f0da891ec86929729fd3ab7)
(br 145
(k 7 11 0x1212649096e469434b5210f6995ac747504e517133fc6091345adc2de267bad82728b899bc7b1e244d82b7a591729cb19fef72de56831120bab14b841cdf3912eb74e8504ff2e9464745d90a5c3dad532e5)
(br 120
(k 6 9 0xe51fea39627b88d90a7c8b8839c9ca49c2746d60cb539096a74fe4b51246ced3f1311a58888a42837f8b54e490c4444cf744b053f2b)
(br 90
(k 6 9 0x44c40907170f641bfc81837c4d1b0df2b8b84fd2d89c0496a432b7fa3445c7b11a9b89a3627288a428d0f748466991133de5a819590328c4851a4744ba2f2d40c4e769f)
(k 7 9 0x8acec4086d51962b7276ff081474b15b8485fe634fc6c8e91b11a40ced3e404e527dfe2746d5bc4c13aff45c60946b78981b5829f16e4345d60a649d9588e962b727c909fe1b5215b8814fc4c5b93f1b4b827deeaf25c45cff96a427908ba0c9f36a751b19)))))
(br 81
(br 125
(k 6 9 0x21f2d16f1d4345bc0c21c8b878f127506bd0bd435e220d3a5aa7c41ce24481752e871139a9ee5e25e8ea52975b92d25b2121b297f858a5c87206b720f5b20e43ccc5b90ea0837a2c875ebde46e5)
(br 129
(k 6 10 0x26f2f45d4a8ca4683036c55235b91945441dcb233da842f46d8a91d428809ecf2294b10a5369ec9da7e5a13258bfc4dadc9f06d96a32919edca971fe394f64ed3eb5)
(k 7 11 0x8325b0f47425ab787c3478c5c8e82c516872de1eef22a8e891a86721de792741be2a8b8791725e4f647392762bb2345c3de2bd25e9a89d8c93b1b52e2243a8e2a525a6d0de9d7893b2756a9f26a14d9b9ae762249710e26a2ed6d2e56535539ee5e22478c1c9d97a978b84b94d789ac349629b25a7b7f86f0de4bac43792ebd11687107ad9ee46e5)))
(br 125
(k 7 11 0x20c81a667b15b3dd17233fc90883ada667ba7c22e422428b2f41c942e597845c34bd3950e242bd106e57f84ea945a93a7b113485064db053ea718250d13868637283da5cc1818a521a9098c295ef0310f81a1a25a5ea3a87cee43130a529cea2529772c8d163dcbd08b789830d1830310e7bb9491881c8d2e2266b25e8e975821417b9b4c152c8506b7)
(k 6 8 0x1fee51825aa7c1829f368a8a830d878f13048523a9790adc8ba46539191830f4f88cbdc835b88d16a7b12b4692b394f6ff0da7296a60a7c608855092f3dcb14badd3703)))))
(br 118
(br 90
(k 6 10 0x2ec46cee3392946511919014a5194b4809be2e465017facc8184ad1b59cbca325b138084ca8c508f691aec8bb8c4e522409511032d8b889a050d4cace322cc8793991aec8d91789a6e229f)
(br 96
(k 6 9 0xe3132b31c64bd1d27d6723176088c8d16bb4c9035b92d40c213133de46bb4fa842ed0e40cb35b8870bb84c4d3f0f)
(br 132
(k 7 10 0x13e5bc0c5b9174fb8c434bd5bbac519762946d4f9177592b4bc9792b5b92f4fc4c5893f174bcb427d178989f13e58c5dc651c89cec8d89989cbc106914cc5d6625e86adc4c91a245631775c64758a338cbb43858a26b314659a26eb5b82ce5f130b18bb8d3f0f1d6598875d897518bb116a307b48acd3214eeb2cc1ed225061ea35e84cacc5e87b59a45622264adee58acc89b8cbb2b64ba8d3f23)
(k 7 10 0xbb162a32061330f8088bc3c869de598b338cbb4f87ba269f2c62f238884ad66f73ac4f8e343c3c5d966a19d7239ca44889114052e232af222878e38ca8d7a2730f1472d12e48d431117644dc62224bc4ce351c653ea9))))
(br 127
(br 94
(k 7 11 0x11522b1921e8ac444d6324ce22f112e25d5f2104bd2141c6420e42fb57b8c538a725e262329748cd64a52139490c8d0f1c71911535bc67606f8392e9113e72a1c88a424867e837da8c395624ec8d9091b237218781e52e914449dc85f61332112b41bf49d1f69a835a5d62918c89ac8c3c91a13e6b48cec3c906fb07f4f83fa7c6348c6c48a9a90a6a27cb188cade2b3)
(br 88
(k 7 11 0x7e8914f8fd72c4c4ba5225e330315e0f6972453e25c4b4fd4bca5cae305452d35c4c96a42e322ef13ed3e28471a0294a5cf104f27e5afb72a8c12d3d94f2124691468e50994a5472d7d8395123ccec72a147e91a9178894c7448e3a43d0146c844853546bc442cb42229f43e7643cf1287194b656fd02ec86760bb214c91d3f44c90b2d94b952eb3)
(br 91
(k 7 11 0x4fc8494b9454e423f50d0f74bc847e8892058248a7e261ef194a6069b0994b90612f298184b52194b95f6a304e9ac9b28e2e4b450e3b198188113288a3a9f9082652f1d0814bca5cae312d9092b146fb419014b488a029d1ee91252a0923214683f906a520244e2e506428d78890889214d699121445293692d3c480c84d68d060d06421fe26257195052d7ba052eb3)
(k 7 10 0x7da069b1361c6a908390c0c9da7d2e7893f2429f7da8c07f54c85f6256f713e41c85e2b31217d889cb441cd5e24850f13f90bec44cf796a429abc5662229d48448e42a107521e42fb11396a6a25b4190bc53ebb))))
(br 94
(br 139
(br 89
(k 7 11 0x11b235221ae2a7ec4411b45889622db111fc5ba44a3a0c244691b4fc84424fd4852e4252123a41bf44ba44d622683474914587ba450909fa8962fd95c647ea122369f8891b446430f2261c68b3ae1e1e4b19589d2443dd228d5b81ad1a3fcec90c6c7bcad3ef1)
(k 6 10 0xf14196eeb1421fde241b8c3c5c64788f4b89f45427d1d1e2e589a5c4fc8cd614278c4c8c8a58791578b8d16282979bd232aa8314148bc47792171c3dd6a3))
(br 125
(k 7 10 0x25c51a42a712e20d4f2f13f48d2b57946870f7918f7a986d226919c54e4cc99cbd131524bc85063f5c61b4a8a267ba747ba45663dc6520c9187b9da5d469f083489133dd1625ef13f61a22a879588322c9da8c248aa2bd2b27cdb591c65999e42b7)
(k 7 11 0x5051948a5c4bc48c8cf65ba8445a7614a752456e2a483244f648c359de6514a8325d3ef122646d1348841c4dfa2de1e13a2450928a34234da4e91b4892b2133b12290c6d3e979189113a4691b48adc46c89cad3a1ee51469234ac4868e7bc6d229f78acc43d0e12254c8d5e598245154851a50c8d0f0f78a9661dc873de46f14f8489234ea3452a2a27646a12262469d1ee919d9218dbc56ee3)))
(br 125
(k 6 8 0x1093f47eac4b308b919c64a53b598c113b59a163a3c4650cab30a1196769f0ca50a05fb21090c8c46c4d1621c4e6b7133dd065192f51c8d85197bdd670d)
(br 113
(k 6 10 0x1092c4b308d9188d78c844fa321ad1b9184693a9f78c5c51a427e92122a9ca8a9087b7ea842462a7e87ea0672a291d236429791836a433b12290c6de2ef)
(k 7 11 0x4e4da4886b7ec3460c842b6fd8bc642461a908fd2446d4fbc43bc86a2e837894256c3dbbd2ea30369fa830da978986d4ad0d8d8b12431b8788b304f722ea313b21642424a221290a2c6b8ba3489846ce41651b21306b2123453f50928835c4c5f8ba5e464ed5914517276aa8419a48d9cc4c4f4da8688d90c6de2b3)))))))))
(br 112
(br 93
(br 82
(k 7 11 0xbf39d1744c1de270f17e48e221237cafe2e2fcef1072b878a927c76bbc96bc42a50e3bcf6bf89d545f8bf8a88b97e8727e2621c77d044b50ef939c43a7e1f4310e39517a08e53bcf615a96afdf224220e5a54c3dcf1f2428b876d04799134fd44f221d562468722e29c7791c4de220c9b0e51dcf2429213e54136a1d7f0d21a799ce8987f5f8a0c9ce7909eefb)
(k 7 11 0xbf86a1426679afd0a9b0ed3a8e742aa445de244d0d3cc1b51f175f9cead1f226aa943448eb2f98789aaa491c35e247c43e3ef973a74908de7b821cdae57888b2cc7ba2643c5d064f4475f6e50837b8ff90acdce22e3cdde855fa644485461a2fe2ae525aa914e4391b43d7e8b28e2fe2a7bbbd0a1da42a2c77a255aab21a7fa2651cf77d91339c7f9ee89beced3a9134cd0f3ec43b9d3a9f))
(br 85
(br 118
(k 5 8 0x79aa2a0c3448e1e79bbc1b68223f2d2bc0c86ab45984fc45de13e1e4af2d1ee3cc7606b5)
(k 7 12 0xef5fa142fe1aa50a0c3459c764223aa920690ab63e89040eaa7dc8472afc45642b58e83c88aa66f342afe1a48503026c84bf40ccd5a395031e681a1aa59ea9c3ed3e5991d0ff22632ad11d3fcf247502b323aa99592b48dde474475671b0ff4551e59c8c2263a22632fb72833a32ad4f423d5a4f56a429412a2a944c7606f7))
(br 89
(br 90
(k 6 9 0x4084d3f87c9a53b151133ecfe4f51d3c92b4e87dd3495c7502f711396902ed07b3e63e204837b8831ec9dc8c89cb5da99)
(k 7 10 0x73a649f0fb4f932f704fbddf627aa7226f7739d4799ce1f673d0439cdb193c56e4643fbc62a20c418b6e70814b87da56e74188ebc4899418ebecfeb70eaa6a3a7892b73947444a092ba3c75f69f7ba5439e5e899ee3deae1eee7368e71f6739b444cf77d9fd6e1f6f712b2569dc4de27d9fd3e9d))
(br 121
(k 7 11 0x2dc9586a5d0f05052a9b5bc7c359ce7da3e9d21e3bd6a21a7b1de9b5fbb48a87b8f8792fe1a4344197f15a290d14a9739c475ca86bec0f6a586afe662fc42c7452c345fab6420ed2763e7d8bf1e61a7b1062e90e2157e3ca6c869f68b8787b07972a1c810ed204d67da7d6aa7)
(k 7 11 0x3fc7f9ec505fe20c86c3e5e870f63b50ebf086a95e23b56a9f0f12fcda23a972fe42434ed21a77c7e1eb71da21a47535435db0f53814e7badd07191da2dc9f0f28753c3c4f9da21c9f53ad53703072a94a92041cb13b08b52b5369f5382a4e540d4e919ece70958184acac96c0d06b78f82565681adc4be322b6428884cea6a3aa63a9f0a8a8ea0c7606276ad15a4a96b1d4fa6deefb)))))
(br 118
(br 85
(br 123
(k 6 8 0x454b32a4ef0a51b68223a6d54c0ca09530d0e78d8a09224fbbe471124648c8394a23c6336d065709)
(br 95
(k 7 9 0x47d0f48d09081528f348cdb0d23a73c5c4464e798f343e46ef12547d1747602a0c0c4364e8f8aaa5b1f0fe36c5dc620c812b49a92d549d6060fe8f264a1127368813f92d549dea511e4d54145ab646f9)
(br 67
(k 7 12 0x6d1744f884a5b4127dde27ce7548a93bdf27521a50606256819ece75487b21f417787520640d2b999de6d7ca94819de1111d656a923f03246295e6ef3d82dd4b0320679bbe82739031df2339cbb7cd2c83a1e46cf30e788aa6568b887b8ca09394d61ef377887a66ad2366d26645dc6757c89f405413e413e794d9deb502baa672a08757ca960759)
(k 7 11 0x4448114e4d91650ca1a2e730d09720c9b52aa45395229d3626ca980c0c54e0254e222471143682ef212599524266a2830924711779237ca1a1ec9f4754148c91be6064044fa02ef11d80c0d0d5a8ef0a554c0c52c348ba069a9537795301073cac4da95521532311e54c3d1b77c44f33d))))
(br 91
(k 7 10 0xe30ff131c6a514a40c88a2ae39788693e7b0da83898719d66b21c5065627cb32a6031396a843e56620cf3439031664b9070989c3c8988e8ff359ef2b2971359b9c1b43aa2e061f2779edc6475e620686a2dd6bf)
(br 79
(k 7 11 0xb30f61fd66109899ef235d87f10989c8dd6246bb52a844d966222f33c886bcc919e6bb4384b8ca508f3350ad9a91b282ef5092f0989c3c538d645c41cd62626a87246a741d7644d66e7097be60629cef10d53a6de625697a5a9b75822e7f979ee9b25a918f725b2f8dbbd66b5)
(br 82
(k 7 11 0x87bce1a9b21e38e4616b3d79bbc137173bd0d3c90d3e50e434f93bd42095a0d0ea973aec3bcf640cef1f2266f343dde7b7190d084b9cfe21b2731be4a9758418e322e87d0d0e2468bd0cfef925a45cf94350ea93bd763e4ef25f0323a21e064cd77172664265e8ebcd36bf)
(k 7 11 0x2bcb32eddea139c819117786340c18e46eb11540ceb97a2e91b8df2bf16618cef1deb34b9ce0d6e30f941bac25a9aa1cc677aec1f32705dc8df335319234b5de8b5fa7440cf94d9de3bc38ddf0109b759c6f95f911227013e479bbd66b5)))))
(br 124
(br 85
(br 95
(k 6 11 0x17671cb448c7480881719b448c8dc04fe4f49aa82808f348c43c0cef9e9b54e1fc830da875d87f10e8488bcf51d93a5a6d71a94408e3404da4ed3545881c04bb47871a2b232033514e71a0522ad)
(br 67
(k 6 12 0x1de7514abb17652b8c79a7614b03a0a9a23359536669e88f9d452cf57671881a3ce70ef96a96026d1770d2b226a87a33599988f2962a07f96a96021fc459c576243414b5c6ad)
(k 7 11 0x3ed5a2943fb9c26c8340ab63e40c52bae7aa70835289156aec8e8913692d137aac750a5a8135029126e9b56b8c3a88526813c9a9684056e971ea14b58e88faec49cce2b9fe5bb8c3cd039a9ff013684b9a4751c62324d18c99d554e815690311f7191f2032779935818598c677c550391a167a6b)))
(br 91
(br 113
(k 7 11 0x4d9751f1ac2ea549685d48ca7a472d4a91722b239e91d06345cba4acb6429725a4e8264d64b53d2ea14919e63d85d41a5426e2e79a767e4f52d52a844e9192e8639094d0fe9909d2c9224b5ca29a978e98ca2a9a40bcc528c681a0d2afb12a46cfb3ad4a244eb23a439ad3abf)
(k 7 9 0x18d2afb0ba8d9d639d1b0e742bac8c9ce4648eb9d0af335c04285039e8b34853d0e79ebcc87428a13acfb26e2fe7af352a9c5f8637d818d7f017593d45c4ba647d98caf93d4cb9d6613645a54870874dafde69d))
(br 79
(br 93
(k 6 7 0x368bb212463f8b38c89dcb5de95073246a39fd2afb07f2464241c4cd239ea9d0e144a1142a1c1c465273dacc3fbed2ae7)
(k 7 12 0x5ac6c16a4d4ac8c134a54abec11d5a98c5d9792a9d1ce26e6b819e60bab50778ff2d4665e9d0fe4e89d8c8288c226d1cff0fe5d9686b73a556701091a1e73ccde621ef32842e9361ec9b79ad449c8c975062d45d4dbee5e09b5ac747996a0ea8aa0df6ad908a51d6a112143de675b9e7aa7))
(br 82
(k 7 11 0x1d67d9ece71f663136284b53d8b531bcc39dd67d83d86341975e7211c6508f35a9ce870a7439f608373a9c73c05d604dc7d069d13d7793523f3b4dd3d4da9de611f36a3687202455ca79a3a7b20dc6bf1f673845d065d508fb1dea103dc7cfb3fb9d2a0a98f907a1906e74387b1328b87b18c31a66467f09918e4648e2e8311746d23aa871d063e4249ec850f0c715a1a1a0c72322ee396a1d7ebb)
(k 7 12 0x16a7db8c2553d718ef12e9e98d3ab31367183acc6834eafc268972fdde4d88ca5cfb2fcc6a70859088b1ed2a439f61364ea1d7ebb17e0c6f33ad4e274358ba1d65d8cc0566050cc6bf486ba8e8b32fe5a20cbf10f2aace7b270539b6425fc6576e7)))))
(br 115
(br 93
(k 7 12 0x3ecea4e8b3242fb4aa7c41c31accfb2753f111ca8e84a9670913b110fb7292159c764e2427bacd2d1669d1667289f21eb320d2b1d8ca6427a872fe6a4b48520e4221dca13595a860e7534ec41cad178f9217da5447e0e7da3a287073ee4245e02e53f895080a13354457e8711f3ee22405119e95996a3a4447bcac5fcd5174ea0d52a5)
(br 89
(k 7 10 0x8e875a1622b71324f52d2749e8994ec4448a1f1d5bc7c9da56485560eb215b893bac4acad132ac4e92ab788895c644fe324ad215bc7533012263ecb78489d8c81ad6f2313afb889131fe216325481e9d42da64ab5bcac4e4998ca5690bee3af7)
(k 7 11 0x11d90a9c2a49d88831b944ccac505ca90a7e3af713a2dc4ad0635a7e024649ec450148490a268088321e9d9ecd4958f6a911f266fb8eb954ef31525794e5b81d66a90879c443591f359ea9c9a89ac4e23014fbac1f6f74f852c0488a3af75489ac85191f71d09588599c75f6f7405caab)))
(br 121
(br 82
(k 7 10 0x2ac549debf09acbd1d5fa7412b1d5b88abbd091df115fb8c2866a4d6061137dc75ca21f090da9a91f9ec45de1433526a2a2798ece47589b99c461a1f71f1f677a6aad08bb291f284f62853f3d1df0d26e45a1a455f71d90a9c88a423ed161df0f1217790d9aafcf61214d92177c3cfb4f823ea1a6cf30f12750e42fb1174dafe3abb)
(br 76
(br 142
(k 6 8 0x90becbf1f624285558955fa6c9091512a5fc7c4ab8e82b713722e33a24e34dad44a97e2fd761cb0f719038089f1769509b8189b8bafe6719)
(k 7 12 0x2228caec446cae309f9aa6e5596a1de7b5fc0443d7638cbb848a12fe021342fc6f77aed031425a97e38d6f130ef2cd4e5d85fb8c87aed2b09a083d93e9b2dc5597e2256aef88cf45a89512e599565bc7e8226a284eb27a8aafe82855382fd2b350bf21d0a4ad05770d2322fd6e2d4bf779194f5134f8b317644d665fa1b19035acd2e5fade822cc3bd0d31966970bb77afe6a9d))
(br 91
(k 6 8 0x719b50d2544593e284bf34a749092a4e9190d6bf8085d22b1310a3967aab13a48afd4e0d641c4c4893abf1664d88326e32958f8e52828ca5410355429414ac85c71d)
(k 7 12 0x15b0f0fb8a8fb4643ecea569e4b553899a0cb58082872193bed771d04191b3ad332ec660253886a7aa15d8438ef27b21434f24852240a9d6a1f687a0c9724e77ad53b1113d0eb539770d16629cbb86836a9c8fa4ebb77d045396613d90a1aa74f88921a0f25d9ea9ddeb58881029b5393750dc6115539c6811d6ab2111740e3210342a9d36bf08bb8c45502a74d9527913e54aee3aab))))
(br 127
(br 85
(k 7 11 0x4451d266bb15272c0424699bee3a23ab380856cd41f6ad43667412463ee6680c754e282fb20e53c8d761b4ad44456d0495aa24acb3a3935282b7a787f2669b2deab1d71c8495a2e59a1a4f90d27e2224671a06599b42ce5699c368240c283034d901465415451f2b14195b8c919514641d6a34195ace3af7)
(k 7 12 0x8718c9f3dc90c545a8b2a191e50c062681a6c509f6e31c627eaa10f1386854c4de229c3fc4ce313e9b5086344c4f936504fe9524f217daec23b011e2f740d3623b217d84ed051112144d2f1d25e89a2207f8992d95a5e3b0112e1fde2f75992d48490c745289d88a844a9ca4451d90bedc6b7))
(br 78
(k 6 8 0x25cbf284fb1135090d5fbac1239f8fb48e26755088b9fc994bacc12e7b548bf25d2a1425fcbc698b8489d7233c4972fddee3)
(k 7 12 0x7b8c75320c4354e3bdef2317e80bac7bbec1e31b3acd63c5233edeeb31d67d87dace3e1f6b326dee80c4c1ee7513450c4d4d1e33d36a3ae320247431c35ee10d41bddf67586d4351d1e27da3b154048da462648698c899d5f6f759875256284ea6d475c69510d53886a9cf714e7bc8d56759151364188390bddf60da951d636c5c2acf136bbdc6a5))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [92, 122] [104, 116] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
