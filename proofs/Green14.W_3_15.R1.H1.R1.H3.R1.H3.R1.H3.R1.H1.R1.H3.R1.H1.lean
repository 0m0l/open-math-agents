import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H3.R1.H1`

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

def rootR115 : Nat := 0x2000000000000000000000001080100000000000000000000000000
def rootB115 : Nat := 0x7f440000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([104, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 118
(br 101
(br 117
(br 131
(k 6 10 0x2fe4aa13ab04264aa28d0ead09d9287586ae4949293fc5c9472f92a1a4a459cb4a2c36be8d17e266bd4f8c353966192bf4bc9dc7c4893e64c6d4735113598a327d7212ea4cbd5a2029d27d7f19)
(br 127
(k 6 9 0x9997ab44ca4e952fc4d65e908a724d2a92c6c4da4e0c997ab5a7150b9498b99187318cc7a192159890a7a9f13d4fab4b369c7c5989d5c8c7126874f55a0a761a757f19)
(br 134
(k 7 11 0x27434d3e1254ca763eb3093a8d3226a9dc64994eafc13ed346d0a13e853c869a14917c93124f1513f454c8a72369392747da69f0854d64e0fa9f2463ea39caf44c89f3c87944d2e27d13488bd5182fe4e8dcd41fe2644e4ea5c953ab923628c51cee4e1472746ebe34d31494afa8f1b23269c8c1e513172a3a3c9d3e2261fc9f51c6c4ca329d2862329f519e4276a39cb4e3ead)
(br 128
(k 7 10 0x194ad17256c644953e28d9e24aad97c8c4f490a5b6542859a6427d1a2cd32c12e48e87d50e5eada2c4c10b4510b3913ea36093508531a8c34e724cd399aa7d7a17e51d55454943a93e2fd3a51cd5720796398218d464e5a7454955a2344694690cd4a09414eeca50cd3a285ec849da8e6a8511a69c95671f)
(k 6 11 0x11913e678ad9797f2b47c4f9725d51b292a0c555a598bf1725ea7c47d2f43931afab443931af97ac951894dd525233151255c97b1b4888ed15256089f192509314faf424b474facda713)))))
(br 127
(br 99
(k 6 10 0x277154c48ca02454f98fa8642e62992621058fd2cf74d88fd2d054fae45f92b828992348a9f58209169cc469c552aab08541441656f74cacc418f93068627c8b9191513f2342da63dd66ad)
(br 105
(k 7 11 0x91098c2d1f2f9f24d5394c5829f1229ca2a7c83ec4d82ab1373e464cc5325088ea848ea02993492524a428894acc428626f948adc2148a9e4c1a285f2769baa63ec54c13f87b48ab444cf72466b284ad45957247454284fc853a1353ec8489bdd22b3)
(k 7 9 0x92c544563e839199783fc562690c6c23335495662f448ab4b38abdc8985513e692e60a4bca1aa28ac4c4f95a5cc14fe12b559cc568da8b25e50d2b829fe4e4e429cfe29e8b2b093a285c90e94a0a933fab5eec1)))
(br 137
(br 105
(k 7 11 0x1423faac234b2b31337c8609fca782890d3c60d5e169f1055158259c0424a8d21566c91013243fa7d7a48c4365e8f8bd264fe4fc549b9933156a6c3e4a3246133618a94528f157ca7d7a47c80a567f27d5604bb261b454144cc555a41428e9ea3c54649322bd141bc9fa2d5d667d09925e5853ebd918ad21456a552598833adcb2a8abd7c84fcb47b93e1ae3f4523e4fc956691)
(br 81
(k 7 12 0x1724657a6f0998aa1a17e957cc742f50a41cb33060b010878f8839668fd2d1b3dcde065618fac141c98a2a4c6b27918283ae43891543be4fead09b2e459a1e3e18659a3422e2a9b42cde12a44ae47ca2a9b5fb242b4fe55e1625ab348925232858fe955c845c9c96947505498ac2cfa9f)
(br 75
(k 6 10 0x2b4c3262b907d2455a27c95415728d143191162e53eb713d868f94a94151d518a85b15a959c60b1b13647d6e57d1f8dbdc214569dcfe4042b67b0d9790d173054fa3f27)
(k 7 12 0x15a5393e5fa2c929278a9fc1fd5a5f966f709f49d160935fcac47d0ead7b84c4eaa124e5927d01047e0b593c84c6bf4b47e527cab456915559f44e85955843214591e4f956b0c498939d52511b055592749424f313a9314951b054fae4fec1))))
(br 97
(k 6 13 0x12e23a67c9547010cf51c3448414721a3d221fd5a1f24bd7d9267a8e1a2e450b04ad82c6c8c9270fe4e8c94b99f1b86bdc27497a5c67a8e66122cf4163707)
(br 92
(br 99
(k 6 8 0x1d43fb043a933231f21e6462644ed1b25262757bc342cc4951ac1257318fc1427e6a48d314a8f73a92d49e0b0b)
(k 7 10 0x49c86a0f1b21af709f8291f83a1647c4d4ff0b23e4689f2b4ff059381fcea5693f058d81fd5b057bb044be3e48d1b0cf26656f78689aa1c9583899c7d270ad49a771b82a5c13e9d928319963e46c9d04dc8d3b25869192664ee37358389d0bd9a99498a0e958585997a4f8c156c7d1b4960aa3))
(k 7 11 0x2dcad2630b24667c042acfe4796e28d3e2b2ab2b51548cbe3687934c569471b13b56bdd2f0d2768d834e5ead958d325ead03cab5a62b5471b095cbd5af7868ad0b1ab5a71f8282fc9f4c8f756b1e169b11b49cd32dd211328d84b966d38fa8e1a48e024545b956951155589959a8e1618e5197f0d2470109528cbf63c2d371d))))))
(br 131
(br 117
(br 95
(br 81
(k 6 10 0x50c4c97b2f21a1fd0b2a62a1fd0b96d1c5494985a3212aab2f66b01276274968952766a7155932d721646459e5b0b4d63e9f085a541a66a85969318aa4ac9)
(k 7 12 0x44a946ba84284869aa3c92a522963264a1489a8685a329912d0e249441c5533513f8c32e44a42a8fac931a1444ab294972719a841c54419672d8589dc941cd4a40445b5d564d53e7127e27ea6aca142947d1546b599062e4c6998ca74187358c91f085a0a6b2b8684fd14a288335c99a7cfb6907322cea6492b4cd3f538aaa4264a52e65a2ae521cc2e53f353164ac1))
(br 81
(br 154
(k 6 10 0x22e9f04793f0b4aaac23c834693ac121647c9f14f0f46acc4e9252155e2bc96a3566c923629e1e97b0c97857c2c7148a728091746d1f4f9922cc2b9678f94e711fe1ebd)
(k 7 12 0x28b2923f2d43421c9d9294a24a9d5c8b96482372d52ae494a5a86af494a5ac9a19fc4958223f2d083a2ca4a5a8f255992908792cbd868d22a1931594aa49791f9d88fced6610b2f61c640b32e61b1f10b199c9159888f2ce51d3e47acca386b8babe5b0b))
(br 137
(k 6 9 0x9d92ae445525314b23152987885cb460c953eab12528f29879254b53eb3119282c5928a3b15155165218485ae65aaf)
(br 151
(k 6 9 0x819ec324fe832066b2322a71945d8a9304791943ab48c98aaf0878aaa48605d8c9d52921d262b48ca943258a8cabcd6c3)
(br 74
(k 5 6 0x96a4a9aae4858715e8a962aac818c62e5064d52d31526af)
(k 7 12 0x2e449526af11f4b5255c925608bc9dca72a4af62aac25a92b05564b462c955e43c85a6a6724b3f23f2d0c592abc9a88d9688fa364ac10ad86a2aa95980ab2960aac216528cabc8588d2a68a0a960a366a2a496c654a42d6d12685cdc515358fa330121a87a32a742acc948ad21632c30306033350d561222b5533f23c1233f306771f5998627f1910b2957b16b287))))))
(br 81
(br 133
(k 6 8 0x8dc7c4b602bf0bf4a907312328a91796a36af21a27e5a4a91b4c66a2631f2633346d2d82ae49889f14b4fcc62a1662ccfb570d682c0457b265b13)
(br 141
(k 7 10 0xb70b74895b3b12a64abc2b4c93f905495358fa62b90569c44b4e2a513986a150512229e1e23c46a9d9335acb0c1755a4961e4f92564c4c1c64a276718682bd4d350e28f24a4e53538b3d86435050ff2513b355c82556f254345ca8654c5c5ccd592d7)
(br 137
(k 7 10 0x879f4a135c4f89f999ac8790f1fc9f2fe668b02ce32af3584b602569fe0635c7f2fe661f4b3464a4c146b9671587cec4946ba072d0715fccec2ab0a98a8b322ad7326621acb316635a0b0113e5797ed72622dcaf35b265a2e464a3457dae64ade4b4b)
(k 6 12 0x4d65b3b11a1aecf9a9534b08f33cbf1ae117292f505478d73257e35d9f5b2322366a0e2d76784eb5d7e87aae66c3117495564b4b72e531a5929494b712a92ae486a5a92a967703))))
(br 97
(br 141
(k 6 10 0x92bfd0f24a96abc458a0b15354b89724ccf29d5222caf569ae27f2908653d042a4a738cd61e58c22eb337053aa682556522dc8bac9c52305)
(br 69
(k 6 9 0x4349154cfc44c33e56a9a292f44d2303113a38ae13a5454554cad9f0f10e28421d57352dd8228a8ac4c89a1f05115a9afc9b905464e2cf5491923233d532f152bf10f2fe3254c4d3b33)
(k 7 10 0x87843a2682a5e664bc92a5b13819ec26b5944d3a1ec42a0a7354951564c1314a2a5a86aa6060c1a2ca52326a8a9e499a1c868c18782faa667054bcac44e1e1c44790ec12269d0871c60a1c62697998bf18a43d2e57c4e06ab)))
(br 89
(k 6 8 0x1452447fc2c2e60a9712229e8a314539ec4b58b4b8991329682a269185abc435522bd7e12645afc4b52962abe27032462a4d79584595ecf9d8b935e0a22d2b08b92845b14a995a9e270f)
(br 85
(br 137
(k 7 10 0x25a5f98aa921ec125a2249f43d824b5254e9154b49d24a8d8b999b04b27f07d3f922314bf8181f582ff27c1f49d30afe660fac110ec587a2c27cd79688927e624550528294a8a96b14b29709d464b710ec5928316070135e5aaf)
(k 6 10 0x57b0471274578acb5ce24ea542bc549f49126ab97f9ae21eb9141958b99abfcd738c143f8874589a8c1829fd724cd1b7f846d1560cd52d57c2c182872fe9649495152bf25a92a1d724a462c955f03))
(k 5 8 0x414feb924445afc89abc5f91b5c95e2fc8dabe2617f1312d21cfe4b626a2abd1703))))))
(br 141
(br 107
(br 130
(k 6 9 0x11f4d5728995eab089a254a2dc970e296a4aa55ca8c2830d5295a13ea5132accfd6ed314692a6e25e2625c44a1a9111ea3ad88aab45c912a53f897a7ed325ea35390d28d9ec3)
(br 134
(k 7 12 0xa9679135cbac9ea4225caf2dcc589aac5388f5294145d3e14e8f55826c8f27cb63fab59210a1d53b564fe48ab48aaa4898d6a55bb4c2a45494f2112e1fd53133a9564859ec3077224715285293d4d552cf6193519f2513b56c5592494478fe4943dce5418fa9572a3)
(k 7 11 0x44d5e2429b1cca0c4d8a44c735cbac4aa4218a8989aac294cf8ca4a89b0c4a452c8626214a54d6325b4a50ad2e592eb15361b3e4aa31132e4c5558465253a956794845588aaa5164bc4d8644c9f26c529364f956c51568c92192a26c32b6929252a690c7d2a89adda6ff)))
(br 137
(br 83
(k 7 15 0x27ac518a9ec3c9eb243ad224f5371828b40e3a454f96483ae7a8b878c19591c25d566991675a422dd22958b716ea1207438e8a1d046096e5ccf61e34d3150d92892524559295860cf61ef708b52972495224be5657caf2963a25698d7ca3abd1f27b2f0d32788ab4ceb3ccdd5a4c4c514657c95924944ad5a428eb92d044b9d73d87c34305567583ae82a3be49ec15a69f)
(br 77
(k 7 9 0x4349f09f56b146487f9587c9fd3ebd08aa44972755aab0a93f992878a53250f5187b9bc4ddf2989fd5ac30754c95a21b0f1159bab57a6283ecf52521b1509192a7a4355ac564abc242af28e3a21a8fa448fa8d9247e1eb7)
(br 59
(k 6 8 0x4153ebd14a414a56091d21aad20a28e4a9f21b0f5caac698c128d721f23db4c254853da8d221214361e4fa8d4ab70a192892a461a182a58e88297492bdc7cc355ac3)
(k 7 11 0x2f4ad17a64a8c2b63e2447c92e60ae53eab09f52847d3e64a8d72b71a60eb42b258a2146498242bac8eaf192324c575821592c5498af2456e192ad192af206b731e99a3eaf8ea47d3382a7da61124eabc3e98aa90fa44a941d68e2de3a4f4c187a84274fe43d3320a7f4584c652f70ff0d49ab58612ec512e5491d578a3a850d47d22b723a414c52e82d9d462c3d124fb05565f))))
(br 143
(br 105
(k 6 10 0x51c350526c51a428693b82a94ad92a5194e56d3e15b591461c6b2bd86bac5b8a511e3baad393a8bd0eeb74889554d5a2dd92484a0a430516e5e8bd64a553eff)
(k 7 12 0x9309b87849aa4bd2e61aeb1221530552899c1521274a9245fe152c575824d3382a5c0c649a3e0aa95c887cf42a54a24c735cc1582ab035b3d7a5b936254939c43e4e23e64ac113e4eceeb75283b9c4455f29529cc1136c97593b13ef90c63ad3e8f0f9568eb879dc529f298add72a3))
(br 149
(k 7 12 0x43c4bbfc2b66275b4c0f282ab4fec30bd2e5d61fc9761b3c2a5727590f0a97f931434ff43d733d07f5c9222e4c17fc15560adc1523273ada643c3ad5a528a513b355ccbc948714deb21c4c15cc15868f12648972474b917241582ff55856a6c60c75a60c58187f245217f959879e42a4e2908ad28421a719fc3eb3056187943cff19e5ea548697a43cff62c85d6a7)
(br 155
(k 7 9 0x6790357a4c24d5eeb08eabceb978f940d2ad30af868f282b0c498950579e61b1d69903414796190d25427c85d6a715e2f475abc7b8fec30f7618bd2e5d6242eb5798e1a3ac7ba4442d2a979eead27e329b)
(br 161
(k 7 10 0x2bc9a94a82867c3cad4a867a8c67a74af9291c3f99e7f85e972cf2dc7ca8e1e770ab28c32546c31ee274a551a0ab9868b92dc41582ab20ac320a8ba06af1724158615f1764a8e4a8f19218651c3c578cf51c0e3a485d63ddfe051cd5d70f15e7bbfe322b49115e33d471d1ee33d46c30f230c999089a95abd51bae1aa7)
(k 6 8 0x87bac75a0a7bbfc4e5d61d73d3ddff19091325a619e9b5189334c2b55ea38e84e8da18d22f72722466a3266218ccf8ea8d8634c791865ea8dd70d)))))))
(br 146
(br 117
(br 81
(k 7 11 0x47c2e5ae13ed359c5c4f8d31567121c8bb248217e59c74c927e8b131ae2aabf35e4e4e5211a7678fc042bc8f8b8d38f98613b1f13b275f88ba4e9d5cc345f897ab45fb262616701244c91ac3257e7f29c13b1d3257ecfa1c0c4e9ae478d75682b4e2ab5c91f23d8213e8d23c9ac7ca75987f29d870f)
(br 96
(k 6 10 0x40453967030ab30c55986875391f29d670f0712ce062345795647d66246c550d4e8787cf46398623d5f2f26693859c7e0249e06bf15e2bcbf28e4748df228662aacb38788faacb33e53f13)
(br 86
(k 7 12 0x136af3247fa06c70c7274af5c8d364864c7c7f0f99fa4461a7453abd0e21e9b2ac53b0c50e3ec721ad30d36b94eaf3cd2c30cc92cdfe1a6a193f8cbfd0310f0f57cf421d8620c8185d4ca2e9b09980a068f63903206831454ca6c40d1e206994dd0cd757cbc559662e48793eb34e9a621c8b90e4cacc50ece6987524d8ac909950cfe50d0d4dae55f13)
(br 76
(k 7 11 0x12a90c7c699372872107944e8ac9035d15928525536af15e26c4db1c25536af9792d13e9d12fa1a8eaf89ae494a764ec3fcd75351e42274af34d4515f4351e26b320226d1f50dfe868ab8196650d1313703579131fe31d0c7fc64aa9475c85555c9d3abf)
(k 6 8 0x9ba76a1abc4e95e63ae4095a1c3d5f3d19e14ac71869d5c9013fd1743d0357cbc80850d3b2786818e4e18e66117271726361a75fe4ec4ec7606bf)))))
(br 105
(br 137
(br 96
(k 5 9 0x9f0ad5194e5093ac3132067359fca70fe8322e9f7ca942ad2f14e7f27e5687)
(k 7 10 0x19e96244a50d685a28a2a7a6bab8c98aacc3e63a6b89914757a945293a9f5984d8d642abc4d8d24890ab364a8c918f652891d2428c65296189194427e8aab97c4f95e519ed9215f4510b5719252a8c949329159ab4529f21d4f635c915584fa946bc545054b6bbe4e29087b214af0f96b9fe8b28c458f69164842b5c369054ed46a523e96a4566b7))
(br 127
(k 6 9 0x7b9ec5ba2c9da0c31d5a132af2b66e9b03258e9b5683dced6e4853355c7c558c33255a22a90a2cab20b3b5bb5c3de4648490c1676b3)
(k 7 12 0x192af30cd71824ecd751c5c146a59d8d716626d5a2b5473b64864d14ad14b0c346d1592a39182bc9b64cbc1f34b5989d2b592a38bc34276a35998226c59b5e3e30c2ccc351b5c649331d91c0453966958b36b89b292a51312953b5b8852449959b5e3f051362670545c95c9c959064dced4a29d86f711e2ac9b53857cec4c55a9b9b882a76a509935a76af475661671d29423cc153b0e5703)))
(br 129
(br 77
(k 7 11 0xb32fca89ee30df259ab4474ffa1a565947cdbcf22e531968a5a5e5fcc42d97e24cab2fd32a517eb3a888f3fd2b14f4ed1e3f9fead7bb1c6489d325f210a9310a9959abc5b97e56992474c950ca5c4df229e463dcb720ac32028eafd4a20248cec6b3dd66a3)
(br 91
(k 5 7 0xab13b41cdca70a560afc878f95790f608f964c4c5590f44c53c769615e76b3)
(br 98
(k 5 7 0x47a949b8936488ba4c915989dacd1eaf15e3e54ac1)
(br 147
(k 6 9 0xc70a54e98245afc44cbf23d16af07ca3e56c319e8991d404c95fa8c898c128c4e8831c582435f860afd8eab)
(k 7 9 0xbf31c2957e17ea567a8c28e3a274918987b7f8cf9dacc5f8bf33d4609356ae4505f29ca958263aac98847b0c4c946bf256c7528a323b2b67852afcaf17e57972a315e28d4a5c98eaba19fc25689b055628cab63860c4ca70c195a3d862e49123ca892b7bb1c15d0e3fcd67bb048ea269da8d668d)))))
(br 97
(br 137
(k 7 10 0x14e4da4659c3c45966f71437c9fc5094a6489e9ec245674b0be59a2d5aaf04e91c893f8ad5789d11a3fab5ee1574310ea114eb387b04949563e63a14252a6e1e1ee2bdf26b1367ca8449df30d56857be44ec35924145c9f27f13abf15645c3daea3)
(k 6 9 0x13a35d162fd56ff0a36bc3c6098e11e9d13a4147f4796653b061f2b10f5790f33e5e14f0f21f2933e961663fd0f4dab5ee08da5a9c67b5c7b90f9489d67a6d4723))
(br 137
(br 81
(k 7 12 0x2445298298a7c5cab4b30992e54a2dcaf27d66d7057a7cd74c8a52757226c8d24e9d64c345b8c927e8a1fc27d666ba345f8af2fd929b0ab4a63a0d75f6b992b7a58b930435cfe8f93eb7998d716e579826b1ae5fa2c4f91f6baae4ef9086a6d5e2bd1513222556a55b87b26cab5c8a12522ae931f6088d09d539ec53a2c19c77ada3e9b59c3c488bf2cd474f845adc4dace1e26c27d1a4dacd5af7)
(k 7 10 0x4c8a1a65eeb308927cfe2947c9124f9fe4e11341113292944f912b987895a1cb911622d0e5cc3d66c107fa58893e452c856e21c5b29444b1582484b70f96293aad05698e462dc87a1487ab6ce274a2ab61a3e4ad62b253616cf743c7ba1ead049a14a2a949156b14878215924cd149156a6d66af))
(k 7 10 0x15e9e94552d1513a57c340d73bab8cf47e97010d73891a33d370f518af4541a58a56d370f4c42b4adc3ca226e86ff7b85399f0f13223582484a1c3c1ee1ec17fbdc8e8f7415722fd0515a24d32f77fb1e56b3))))))
(br 96
(br 137
(br 151
(k 6 10 0x5796e62a2c8aa0a568a58e835cb50514a468fb4580a3ea315e20b033d91d0b30143d1695b0c40cd629d1629d5a1f4a58e8358fe9729e56d3145164852a440526c55788ea957eeb)
(br 161
(k 6 9 0x206579470502cdef45948a31fc94abe0aad43c7f8893f8a2ca431a06215672d57c042cd1a43caf3acea0ab3fccceb43c8795e265474f48d4b1d)
(br 89
(k 6 9 0xeb33ca480cb44f95a34cfa27d1a15b292530142d1410e57ab6529890196b1410e671ec5b7b90b57a1e1f54715)
(k 7 11 0x15e930eb1ee7b18b0b4fb4c2d87d15e69a84f6c309f2b6622167b10b33a1c449fd422164ad0f93c54fa4c52d2b50f25a9f62aac8e8758eb87ca51d50843ca58a27e62a714629452cc4959f44fb15561ecc575afc61929475a61572b2b461964fe2dc56a3aab7f894ab5014755e25a415724b55eab14aa33ad3e6b))))
(br 128
(br 151
(k 5 7 0xa31ac95d654b1d21e918a2c7453c3e56c31469b8a5958a55f847cae1e2fc9328e3eeb)
(k 7 12 0x10b414819d66990561cac42e3a91887b0c8ebae56a723a09dc9d1ea575afc4ae1e8b8bf8eacc29c62cad1f3c891acc479355398a59cac599a7170c59ba564ad670b16603cd64a6ab11a62acdd71f438b31d652c7d47391d62be160ea62aac2654e55bac23e1ec33c82e4a556616ab1feb330c2473d14e95cd61e2acb38fbad0e17257c2cc38290b30c87a3eeb1038ea2e3ae3ea54154743))
(k 7 11 0x5fae41c4a95fa94252c3979275fbfc6992f75c5c61956598b3166eb1064d54ec394c3c5c97e2963b0b14a61c5450531859a67f833c7f418a1d654f0f618619670f15659c2d7305082ae47bbfd661670f28649966c71724753952a8e164142662de966b97bfda6055d0d275fbfc8e94b4f4a39cc2c1dd564e5664d49a94b3951c3dd71f)))
(br 151
(br 81
(br 137
(br 66
(k 6 8 0x2f4eb24469881dfd86ad136538a14356e61c3c5f8912956f0120a414829c56e1eceb5fb5c968f93ad1f1d67c9ae8a2a2a2be62a34e62c9)
(k 7 12 0x48cf925a9523a4b60234e1aa51ae819a70517a5b90d17af93d93345c5496856af46991ac914a3eafe8a2fe2aeb080c9cd33587722a1a70d5295c7f2066b9d8af2946b14a5b9dcbf45869af480992bf759bc6b9a675c7c98a52a2a2a206a54563a0b796a5481a96024b486c559215c7f10586a9e1e9b))
(k 7 10 0x101087a02a72029b5e86bc3426d4b0167c8c14a489af058f84dd6c832b6d729e1ad30b94d82754a67a0d7e50c9b53890a95230c3538a55fb3e030310f8c85fc563e1868f2fc5f972d711917b355fc7e02eb))
(br 91
(k 7 10 0x5790d4594f0f21e8084da5c35abc648c9998d787a2e26c31164d8c322c9b868579ec98a2c9b89c0c40d4e465ae2949d852d2cd6ff35e3e10a29c97294e2649ac488d7bda067b28e8e891649336ba2e26d3)
(br 86
(br 97
(k 6 10 0x10344c4ae1a3fe3240d13232c7989ec464a23151934d7b2321a5c8af31e32a51238687f2bca934c9b21ea98c986a2e2614f0f95c548784658e8f8090f2328aa3e56eb)
(br 105
(k 7 12 0x913ac6b94e4d9d67941448ca481a1a49cd74c60a930f78ca941aceb8fa2644d5e45d1323f0543519099a28993fc54eb4daf481a261d7313de2a0f24592ed7226a5a7644cf6af18a22e89cc523a2931227458aa6e1ac91d64dd0612a9ba94eb4787bc551908aa54717f91582c7c46c3536c7)
(k 6 9 0x10d5e88b29d930f21a1f28b899233e5361ac7f3dd8f0321e23a136c93e62b134655e1199589b8fbfd030998c8998ec058eeb)))
(k 7 10 0x1152da026493d2e4c987abc5797e898cf13a63ae4a9958af15ebf458809524055e435315cb1d370304b93ab96791923e8185d80aa58e26cd71434d9af1909b649195cc4d5e06320e32ff2328fc045148aa75f31325633d018e92d4753189c0d7eeb20611f2b1534dc7caf63864c4caf10a48875cad133f91357a6d7ad3))))
(br 156
(br 81
(br 82
(k 7 9 0x40c8cbac5e93b45d8f0b2168b99e405198790342e9e9b21e8590b8b91748e0243d232b62e4f7a7c2e32b310d4062e247014661ed7059c3cf94b5d61d68ea775b698d323a969a6c70eeb705175824bae5a4e8eb4eda6b32e6171f)
(k 7 10 0x2e45cc7c759a64690b4ec34579867592342c5c97aeb53814f0f75c35661d7171d70f6b8a5a766bb4c2cd730b16621ab32f5a6eb8f99443c1a6b375c2e3e1d70b8c867ab6759f4859d69122e938eb8fd1442ceb5ecd61a34c9194559abcd711f5ebae0285))
(br 91
(k 6 8 0x2768093b7b83deb652c7dfed30578f752c851d86c0c26c7ba44af4289b2bd8a50d1f24e1a6bd166998cbdd4b0b)
(br 123
(k 5 8 0x47c4adfe48d86698598d331d4aff18f3185c6481885a2f315998613652ceda70d)
(k 7 11 0x2ccd730ceb1ae7f88f7588fbfceb4b91f3f8eb124c942b4c93a463ae16af10b246eb578ff42ca2c8c80a1a31616eb6996509b2bc8091f86b4dd745136699566191f29c911569b75b16967907fb1c35c8d66094cfcf995a470f6188bc050d81859abc4d93159b1e160c59184bacc3cb1e3f0124e31c48ace3e15eb38bc3457c65d687))))
(br 86
(br 117
(k 6 9 0x57c8d31132549861361ed522650baca558e31caf28c63a55931d21e55457b14ba918ff0b39da4f0fb2c64246a92758627454a1c8f59885a3d1f1fc4d91e796389d1e54627a2e4571aca7a2c8d5f0d)
(k 7 11 0x87a8aaf31c6389b7bb0c8792a3de8aa32067b886bdd8e31caf40cc39f8c721e7bb0c43d0da2a8e467b10f3dd8630d8e1136ba540ff1361a1546f91ee559864655e44c40e3a98a46673dc2ae3a86be46391348d0b3390b579ef1951a944e91d2760611962a0aa97b90b52c98bdd8e474174f789ca47b90d40697235794523e8c87bc4e5298a147bc148ca9546b3))
(k 7 12 0x10f03fa95563dd66579294b494a15050d7829ef310793dd2a3250af92c242899d44f720b2d3892d2bcf790a9482aae5461e43deeb351c4c2963a2bc55c9c4c4ea2654b1d8684a9224d83fcb4f752a8caf89c0c9f96640cf71eeb35292d474428b982acc82cc44ce3290a3a2fd1f9694f3de62a55191947c64cc42449b4a8ab1469952c748ebfd8e23a892955f0b)))))))))
(br 94
(br 78
(br 116
(br 122
(k 7 10 0x12344c27294b3d232725063aa585a8c436b28ea521471f2828eccd2989899ca4408ff8eb048e899d048ece502a585aacad95b9398a2b70f4d8485279cbdd2989887b3c86bde5613949d465061f1d1472985acc8493387a2643c7bc9c87c2d6642c85c7582242979598ec3c4a5030b678cf50c8ec9c51c2e46cb)
(k 7 10 0xb385a06af2465592143d66ff1035783cdee9b1eeaf8988fa2626e4679d96132d09190f59a6e2615421eb37b99f5957879cb4659e72f25b2327ab584885a0cf313b13641d66722269b42e82812764e6b244e827152c34658cb4a8a1b2cb37f92333c9fa4667a55361fe85acd5e2ccf30ae3dc2c0cf0f559460feab99855ce44dd0426882a385a0446d9e7f8cf8792b2ad1916655ce45195741859c54b1d))
(br 96
(br 122
(k 7 9 0x2cca316669a265f24689a36c315669996870971867f89c74779a648e7a196859a7418a8d344ca38ea643bd2719661cbd0b9e832ecb27186ef12347ecb0b9c8eb286ab1dec310b4f63693b2c5190f7bace6b09)
(br 142
(k 6 9 0x8ca56c316665891c050361897a3f093e5d73d084c056a6182171938a3c47c7d4aa321223ef975a546187729c69c7c8c8717c9ad4b13)
(k 7 14 0x10ac312b09089bcd5623285a266b418c321238a8d1ea510f61895a0e75c3c2570f619d76d94834d1ea32027b8f70b35987b0c21eb321ecb7bbfe3229d073bcf33ac21ca7236efa1aac4787b9475b50d015392f11ea3838939addec32024398648ece28d0f10f2cc0487bbe863cd0f50b2c43d017bace13351017f92f3dd13619193e54a2373d187471de32cb39ac061315)))
(br 101
(br 122
(br 76
(k 6 11 0xff46d0d4547bc3c49d2343451a1f1d5c9433bd863dc9f23a94afd223bd0b2aa86967272fd6c90a524084f90c7b97e59a39157f9fc0eea3a59062471d0774891543a8cb32f)
(k 7 11 0x86d64f21372121a8da1f355c9358484787359a4509166525d1154d486d64f21d74323c59948cf10f67c7443ceb3dd9f0d5c9c40b2f786a1e1e4f7ad86993e7fc4c539ef0f1467bc2d664bc35d1c17da64a5df593fc4cd0e97a424ec4b21cc351cd60e4d50d41c24e81519ef0b0b37b94625f594d4f30f67885a1ea322633d463d053c3ccf0969f51d6c4788788799cd4d3b3cbe4739))
(br 138
(k 7 12 0x7fa64c9149554592263fdde719482fecaaa8e40eabf949c63221a8fc9d923fd0b3bc4365a4051fa092f505473fcc91927fafeab274ca4444dfe649233244bcd65fa7aff4cc74436a29aac216428d519ac044db250b09)
(br 154
(br 117
(k 6 9 0x4a50f1721729509f4a8fea387c7c172a387897a161232442ae63f012421932180a5228c5994759146b98fc1c0cf91a3685848bf19f5b17e519fd730d)
(br 131
(k 5 8 0x51ce451a6687080a45a6ff236879a61a71f4b825c3d3b51966b912b878cf8d8a31ac84a8666c3)
(br 103
(k 6 7 0x8c9931d24e8dae4474b98f838b0d1d8cc3c3dc87c65861fc2fcff1b43d730d099bde72143271431b77887a148da5e7bce61b09)
(k 7 11 0x23e90ae48f9ef0d1865cc3c4cd0f42c247f98643d72232ff21ec321e51c24999463bd1f87ae50a173011730bb092b4643fcc3424b935947011471f9cc8c23eb980851ae61642d278492134dfe46485a3e791225ca8e1e4050d048c661f092022330fa1922ff14387b0deeb3))))
(k 7 15 0x2e426e266190775885a0f4748c85a0ec95c91f10764d9cef84a1433e162e60e3ad231e664a161295033e4e75ae5099ea8224ec32e42fd72ebaa88c932550596187975d6487a5e91c2412767a0c28ceb43c839fccf9d92eb228ceb1067f146879d64ba38cf91ae50a226c9273095ac3485a1e43d86264c9758eb7f9233ac75c4cbf3a8759c426d47395a92b1d))))
(br 121
(br 142
(k 7 10 0x2fc9ec343ac9b5a94a4abe40d3999d51e26d0b23ed33dae44d4f24f485c351f358a5898b50cf42e6e898f92e63ea551ce44a851c7d139c92313661b3c5f946a58c8754d49793328d0f47a957244cbf03992eb291a545f8a399a95f2711131866b23e59a8c8ca163fafd4a99)
(br 134
(br 117
(k 6 8 0xa31f22e66a5d1f27118a698a57c81e54e5fcd6121f234eb33d0be3797f410f25197f355ca142fcb94294a99)
(br 132
(k 5 8 0x5d0a34d8fe5ace44bd2db2a147b8b333d07518cf2e8cf3dc2e4c64da8c2c9fc3dc9b53c3d0b35)
(k 7 12 0x1ee51b4c5964226dee20c9b51b3c8c932bf17e4889b7b8f769a1e11f52a475143d46242971362cc9b8796590b3c21536bf1ee4bb4c1c54a2fd0aa39dae43dd220f79ac6546878266429ca32a511b4bd9e2e487accbf25e879f2a77ba140e2f78c89128d0f5ccd43fb16b2c319243df23e5861329caccf948843d664ba15724b4b88c57cce54b13)))
(br 150
(k 7 12 0x405071466797f1919e232c55991f25e7bc650152c9c839012b3078c9197cb0c2cc599074051f42d7ea54c84dc7ccf2168fafd927cbac2cdd66192a325195288562c4c4a94323c52ace7223d4314675acd0b09)
(k 7 12 0xacb0c939722e5d60b35cbae0e2ccc30bf75b2418d460d659c852347dd61bc4d9471f2468f69ae60220287a8cbf0a399a3623da626c33e76b387ae429f33839333dd4f87b0e321467bacd271ef23247070a3166f79c8a723cbf1ee3de1eb342c661335))))
(br 131
(br 154
(br 81
(k 7 11 0x2be3709022e468fc05a652d3985a36f523e2e45295e810c95294b579ae1625447abc64a3238a9499a3eb98dcec18cd618d7e4f86b3f86b57c94afd1f9d91629cb387bac75aaa4ce7211e8b8091b3ae1ec3)
(k 7 10 0x13302fccdea087337f95e71038aacbf3185fa143c9565f9c506eb12b4ed5e8783caadd6b312b5791622d218d84be729725e9085d5fa2e662ad210f645cbe1e2e484972851295f9c5d6c3099d65864e5017a8c9175d61fc2c8799c8ba91478c31fc5cbad0ad3))
(br 150
(k 7 12 0xb3038a1632a32061ad664650b51abc40d1b9d8a3599a6b9051cc9405468581c2423677d0c6b518a5558264c935d9da64051513e57c2d660af9c9c459a158b130d640cd318b332f894c648cb15167cb0c5c8a364864972b0c2cd32e9592e52938929287092e46297e69b250a50d0b34d32eb)
(k 7 11 0x25e8994644c3fb4ca3ac891d9613390e2157659c9721fc8fa02d34cc848da12ba8d330c4cd7eab28c59388b322690b0c3d91ed30c3ac95b91a8e721467f1a72f4cca44ee3264899c2d3ba484c9930b1323ad92d3a08ff147133ac378d32aca3388b234d32f5426531525e0c33ae8f59908c30c3628d38fd667228ceb18675b148a8b93ae3ed30c9519ea28d7275c2e830d)))
(br 141
(br 81
(k 7 11 0x29433e13350715f884afd3f151155f89cc25159b8eb22f1d2730943e86f508ac24f52731d508296871d455f24753d87bbc7c9428ac4c3ae6a7a8a53249d9417ca462b1f11e12238a946194acf1929b9b84894a8f26cb98f87cae57e3e464c56263ac50916cf3e467a4647e6a464970f2125cb254f0d)
(k 7 11 0x86a442473d2e9ee679035fa6c3244cddf234567a2e495abc4e5de4acba9b978b92452ad312287915958f51f28acacf24dc4359eb919e7c9c57ec30c933cbf25a86a2b134d818c64c4d36af0e689a9c89909434e6bf75864ae4eb22675abc958ff44d929b11e77a269f699372fc628849d489c3e1aa721a1fe5687a3d868511f1ea4f62a8f6988b0b2a70f25fa3d8699))
(br 151
(k 7 12 0x5fbac7b9019992340d1343cf64588ac050d22aefa58a52aa52c3487bd5159587aa02bf75b0c47cd61acc34191547b4c14acf869232465a91f52a1af91273597e43d37158991513626e3f0d10d7c91d3262b136990d09b23e035b11e538f71eb014dc8c539de4db3c5f94e4d8a177887a8627156190f1365fc044065a50d518e8a11ae2b130d63b90131c7dd6a3)
(k 7 11 0x44cef848578deb35c84eeb2b986a14859f2678a73bc8992377abc9b8ead477a3e67885c345ca13012171959cd442e3e276f742d1f8990b8c8b321e859ef192171f9a885c4c478d33590bb1c7e3a34d032330b07fad9f31386a9489a162031f14147529adc4d0b59833a8677c2d9e1df0f42c3dd1f89943858f42bcef47e028487729c378ce3ba6cef87d6e46f5))))))))
(br 98
(br 105
(br 121
(k 5 8 0x8f10d4151ea510d47a848f8fe0e283b0d1eab0f74154a9f21a404d64052a434c37b91b47e0a9b)
(br 131
(k 7 10 0x8f09147a8447ab43d8eb44e723e4184f6c922739528eb06b96c4d5a970ad2454a3ac4554542c4d2eb308f9588f25c7f8083fc4c3fa1c759414d5ea799c8829e55aab01e55a192eb429ad2e1fd1e2026b4a8eb42c42cbe7b25a90a329483250b354b6468682fd654f44cadd143d91ef59c9ad22af)
(k 7 10 0x3f8b342d22759acab9274ec4bc4d22f72263ae173d0f2276a57b83ac97acc5c98cec2c8f248d06270d12b478ff44ceb07d899d6c94b8758eb48c4d5e07f2e9ef370a2c4c6b1fe1ac94dcbc27ac989897245de3e47cc4d3e26e9b1364fc4c96a2aef56852a54939861c5eb2b21a9a90dac90d7ccdc4a6061933d7fbbd1f1b)))
(br 87
(br 116
(k 6 8 0xa541c33ca541c2c83c4c4b94a83c0c4ac834b847907194854ac325a4668a1a54a22623e17572064b627452321554594c3d0244d0b20689d144190b4f9932124294c3d0ab3)
(br 131
(k 7 9 0xd667cb4a189cd2e2651606ab08f22d4a43c89d155a4044fc4c87a9d0a1163db3c3d9170b2768094b899ad22b311614e854b85fd1453c3d1e56ccf17b959164b6066b48b0c4b44895b0dac8976484d5227117425a16522941e4d6970a659890db480a5a86d6455e5b1335a4672eb)
(br 86
(k 7 13 0x48a8b3725a4be8b2b44c1f482a454581896b24488c9a2a1e978f74f67323193150faf989a6c5291e29522c32167ba7a0d67bcac48c2e1a15b96a7b571227b89813652c4d0b96a1b5721b4521a82c3c7b92389a0a1e61a91a1acc4be2a10b9cc4e5a14aaccac42c63ab8f7131593cd0cac95989c6e1aeb)
(k 6 9 0x14a81aac9b1394acfe87922c3137256ff13d45593134d8a7618c317f0d2527cab264c4dd685103236ef44d562428aa470b27e9bc0c48e1e21f239c92a4e52227323454f942c4d36b7))))
(br 75
(k 7 11 0xab14ec3186852c29c889a15665845391f3921587072263bd0344d5640c878856488fa1ef79cc4d36272f71ef0308d0d6854d89b48c4d66b71134d881c141fe7943c4d561ee9120a7bbfc3e9221ef451ef0f25a91a1a0f130899e63eeb59ab4969ee26e0609f9abfcf5136485ff0313e27e5a2048d1e5eb1355887bd41ef0f7a9ff2b1ff031ee829eb135990720e3d54e899d489a0c4794a51d5b59cad86e9)
(k 4 5 0x21d5ac31e652afc4391679887159869e55ab3))))
(br 103
(br 81
(br 119
(k 6 13 0x7b08ad2e03231278e905187070810e535b1a728ec26663d50191b2d030a52aecb26ae926b3984935455094a491a53397a89c9d3352963b0b24e2449a87d4fc561250d373e63b1b)
(br 77
(br 141
(k 5 10 0x4d4389e70d054e3f0f9aa7a8ea544750da8a948490d8ec149b9098fa3a42498c359315)
(k 7 12 0x7b98d3b87b2c4bd0d1639a895a8c05093188fce48ed0c59deb2f879398bbac4b509ab845c0509b091d32486c3c10b09a987d4348f45c065e1099ac0480a942bcf7878adcd612f59c87ac3dd32308fc25311199aa3aa515b47d664dd16f59c91d1318293d4c5eb0f2628e95743deac974c2c4bc42c8d0f8492f48dee1197bcdd16f3))
(br 133
(br 82
(k 7 11 0x4c53b2624651546d2d9d8a5a4e8da563e6b10220281214d612ac93cd013fafc2448722c9a272938479d9ae0226a6b26a82c9c48c74e2b308e9c6a2193078a9350c14252d9d9ad0580a3c26693d3c8ea4f3779a724c48acee0e4756506982d45d283)
(br 100
(k 6 11 0x475964c5d229e9b8cee916743286cb39bd4eb12a8e835a566a8a8a5cc515276a1a6a84b2c53d1f3591f397aa443d442ba4359eb075994eaf)
(br 154
(k 7 12 0x29c428b346c2446bd42723910f9ea528089d1a11f012baf53ad0219683c55012126116a394f9f47aa0a43e6243d011eb3940a1c7a9074188153884a1474a728159abc20e5247c20ccb9cbd6e24e49cc046588f9cca6b64aa3291)
(k 7 13 0x425311314cbd43ce13050939d62cd1f32e13014288fbad2a3ae1a41e2a2453113174c260a23f3d0b2ba61f311074890780ca4b2a3e94ce5ea811273ad2a2d61a32d1b8a91511a4cd963a4f53120e74ca4b2929a9899234812ba7db8ce5eb23))))
(br 140
(k 6 9 0x2650d1331d20e74909658c379d144395e43d0161cd457a5479a364ed1b38a942469165838a7e3715)
(br 70
(k 7 11 0x1019aa0a911359c9d241e0610673074cdcb39a9f5e626b071054d66e8f29e3709202404f343c26f5186c6d4e51505237358390d0679ac1d0120e86c3d96c30438d30d5391d1933508591a6b0d6590d404a709f59e6a4d6020b26327e1acb8fbac424f7358e94e51641d8647ca77590514549e470d247071231673b24e9a9f4c3219214753548c3d96f5)
(br 63
(k 7 11 0x10d79a2eeb2068d845bcc82a1a20a9ac267a8ac6e6e8f101819d63263640de6bf08a9159da94af8dc1c2028526e9a9f4878490f10725ccc4560283a1f3b7a8216b28ea6b0d46c4d6cf0f7590143d86cb)
(br 56
(k 7 11 0x48b0c8d91b579863e5d70d10d7590f65bd4528f52953259d1711f034a8f5405231d2367990622af945d0d20303478f359875c04e922a8ec6d7e11d8fc3c8aa3b012a70513e4788148cc943c35972714a408912a27ba94d60c19d8f7304d6a57988f202bf1234ceb7076191d10d43e8af520e8088587b0d9622aa523e86c9d1d20ec38d82527d245971f24e91815ececb878a898c9f8fc0432d1f9cc35d735)
(k 7 10 0x3ccad88acde368f1d6bf1e6b311d08521e8705ac9014368e20491475924243ec0447c3646cb20e2035b918809f442602912b6c3798579870721261a3c2555e61a9e362fdd62544090ac31014090a8723a4f929134398782d4859c966027d10794a2a3d48580a459735))))))))
(br 96
(k 7 10 0x14b2b41c5392f23ae941474a0b0b1d23fa2d4af31434a9010f335c7d3e09580cd44e5ea2566a2872321294cd67b0b53bac1fcef8487f3bdea3bc873ad42424f53ad4e2842566687bd484a02eb4fb2c20a74a0c8292b0eb1b74a3d4a13545c1c2072b33a3c879d6831198a88d8289722d0f9ab2cef5093510e1d50774935454f3193bd4ec3)
(br 87
(k 7 10 0x406469b26e30d1920b4313630d330d53c6c2964594552e573524319035cb521a5c2d6646c0f28d9c52335071489154cc65870707ab26864ac90a1f434191910a9b23aa29ea990389070da8a944d9354293221c812154b0b59883cad86e9)
(br 90
(k 6 10 0x955397eeb2cc599018e90729c8e90193acd4a23cbf29c93ace1227a9f08b38a164aa9cbf75bcc1ee599169113984a1ceb508f510f3cd1aeb53873266799fc4050d759ea8d20a8d93384bbd2ecb)
(br 75
(br 101
(k 7 10 0x244952369a99291a141e6eb23687b0d1a19250c7ac8e1ee9085246a1ba61e954da9c43841d8d2121e4e3acfe4152110d91a1c828eae94d899c25dea124e43c2167b09416662433b49c90bade64e527202264853a61a8d3be469f)
(k 7 11 0x8fbac53b0c26ca77588f12195a9d871b13621b2b4183ac6d4ee907b8188cd9c6190d4150152a3e56090c04d6eb8f8b928673256c3242eb5390d0a54d5ee8292a4910d64a427bce447e023de1a2e4f782a1423b0f53ba536f3))
(k 6 7 0x26c4d5154dc6c4a94347d4a17ea58e8bf26c8fa029f9abcc96887a3f019a94247484bd51523e848f32135980cd53ecb))))))
(br 83
(br 87
(br 117
(k 6 9 0x45d2b44ca346c21546436369b10160851c36362524550159a1a7183cd430487a46a380881c4d018e8a3246ad4061b4327283841c1eaa2271da188eb048ac1d6613940a8cad14a91a661b0b)
(br 133
(k 6 10 0x46c82b04e9123569d22fcad3a4f69b11e45855d4387a0487a158212987a0438a9487a15d243d32b3123429158985989560cd5158489919287a029ca05ea11e5150cb345474895a1b063aa3)
(br 97
(k 7 11 0x8ec0c94a3a16c42a8e7228a713be475b09ca5f0d3a4ef42877c8d1e22743252ef4cd2c478e24291522a43e7a85295821e487568bf404a8c5456cf5332b1d21c50a2b44662a594c9053d51515a3a92b87cf51f1b)
(k 7 12 0x404c943d1b8aa648aa8648d1586ab4e911611945a0582435f21372f8a88b3bcf61ac7b22b193bc9ca6e4611382a3a7aca416b0f2b5833d0f5648ef8ec5636a30c94763620aa2a64853d93946ce9465163a4414e93dcfc97a36f912a4bd4686c8d370315143e3a95901202c141c428f243d014560f2b9a9131014f673234ae32b3))))
(br 96
(br 117
(k 5 8 0x808a589895a19397a9fc5292a4c49cc7deb0b0f245d0f47c9ec2d0e06587a05464252b35)
(br 97
(k 7 12 0xa34744b8f3405ee23695a5e1e2530f405473522a132f7399154287507ba04652156735203154b9351031551c648990f1eb13ac88ec4c8acae2e44c8eccd2b8091b45c8b8749d636f54048ba3621e1f2b9a8851bcff1ee80a94808758da1f350a54cc76867f22a818558f67f16e1e52d012b546ef)
(br 122
(k 6 9 0x83404731073a66623f0f4ce2626ae93fc3a93e732669ea73138daac43e560e645c8d6e0e987a2c87a8e16b3236898999d47b9470f2566a1d49f07f28e6b0f40616cb)
(k 7 12 0xcb1973713eb322a8288f1fcef9a9174fc2c8110b59996852168f9e69512327280a87358590b13e80cd5964cd0f25687a0480c56268708b135808f7a1cad0b598e91d28a8ef50e0a3a66a6920a50d339aa1d561fc749cc416861e66b0f12f8a83ad0d019abdd96ff045c75e611625c8b8ac4c798859d63ae9212408e21c50b34c1556a5))))
(br 81
(br 117
(k 7 11 0x12347c4ac741be1e46cf35fa6c4a40d2b5869eb3d8788ea8a7ad463e8d2364251baf87ace4f321a8a90f7ac6ea22128512b1da19fc87879a057f0b2363cebe1e70b12a45c6d7e1e6798f89511647e363c9c4406868f8f247d1b392024560e8fa161f35)
(br 97
(k 7 11 0x46c3c8a18dcc49a9eb231323cbe4409331513948d15a587ace536454216627ca47676594341d178dc3c48dea8a923246f74c9053d51b0123a4f50a263518293141e6af310a23498a3a94a366f8288da04779e62aad)
(br 77
(k 7 11 0x43d1346c43e26324f31654d6170f8490f4590d4d46489987bd6373111d879e64bd433de2681842a3a82d448eca636f91458790f2156a5143d212610e21c52ab58e9094050f9a8ef1d30f7ac8c878c91172365891a64ad1ea9895a47d2a4cb263715)
(k 7 13 0x6591e41a8481236799d264a5446c2ce7b0b8793548d15809e6850e941e1642c87b2c4dd312173d4d59287c6c9646c4f6b30f167012164753d46b262642c879372fd931b39bd48188b8990f8588390b0920e7ca2a4151584ab44d61248deac965a1c3dd1b4c90b27a80adc4c53d4056f05087ace168dcd50ab9))))
(br 90
(br 116
(k 6 10 0x1052069b045cc529879e60eaa586c4c4f894c3e0aff085cc61e799398691b1d43a91af39a8399371b9ec245451a309311973348c9613d348c30b46d3e216b313d4c52946b2d92f5)
(br 101
(k 7 10 0x4b216c97a83250e7f84ccc4a52a26c9cbd6a2192f522679a469b45839a548584c3c4b91622dfe2141c592952fd361ac7ca548a9f2bf39c6c8a89b848b37f859b25eaf71294a8bf255362527cc7cff43d1aeb)
(k 7 9 0x9b42dd6851030e3135589722d66234851169aa527175c1c7fa261cc39c6c4ac0c4e50f40517135587bc4c44d16214e71b08d22e3a2fe1b034dadc9ea727c88b1169b8991d27242cd53d8491f11a8e88b4267b1325442afdd6f3)))
(br 101
(k 7 10 0x4d42848f3a6664bdee2ce1ec304b44dea4d423f094a9ccf37591b236e926a48686f71e5867f04b99a46546263a43d4eb1b20a3cc3c9790143e6af76188dd7c59c7c3cc3dd68d11b8287ab2489a8691c3dd225f1b1d71f12b8f9d30f4a91326b434adee9b)
(k 7 11 0x4e458cff8da3c48672f314a7aa3a2c90344cf53a8a5485e6e91d63ae8e415fe20a6152ab48288aa16267583dc968526aeb79889a46a1bfc91bd5d2b313d4151e2347ba0a23e7a2265b2c87bc34eb1b10d9e90d7bbcd0a1e47b9643d9d6f34c891cfd03266ab0859ea063cdee9b1212b6f53ac6dd2c3))))))
(br 123
(br 53
(br 101
(k 6 10 0x56b4c4c95a23c6f488f564a8c5a8c344c86a26c951be4478c33d546c113586882a4e3ce8b0d5c86f2dc9396c8723ec9848f94562622701324b77aa5c12f2d898c92b4917f82dca2b262679a5e3eb3)
(br 89
(k 7 12 0x11326b011ea57cac8089ac058215f2d12989d142bce280c155b430493e48148856e2680abd462448fa02a3528a3244f91f34510b5796e27d46a586880c8d0b202c19a8c122691a16a37ace4192718187fcd494bd61610da2abcff15e2fbd65648457cac3255f2d1274ad394853ef589ba423e97899134050a44d4a2b71f045d0a5fa2a2697226b58692b47c80c9e0a09f80c9e6af3)
(k 7 13 0x48d0b44cbf3cc43521425e63cc79ad56e48c91c0c59cad919f28ac4d5e9b05ca7e261f291ae4528a53e5235ca7e3e202a526c4e4c996939919827c91b8ac4d5e13e22af564c6c969019aa767cbcd7ea307f5184b5153f92d38ab55e3cd7e50d2f48d36c325e45de6294c93d49790d799ea9b958c91372b1369590d16e51bd6b7390adc1572f38f8868c17ace626d3)))
(br 58
(k 7 10 0xa55fbcc1dd2e5797ec30ad3ccee1ea7b1e65693752a2d1ed31d24d5e643417e427aa5d6e3cce96194311386ab444e1a7ac6d5e21b2f21229495be61af369a6c5096a2569b136d38a884a3d8242449eca9a96a193431f27da2c3461a27153d52ecb)
(br 63
(br 101
(k 7 10 0x9ac045cc1461c348fc248d8d395bd4485274ae0a46c95c3dea49c61c6c939eb2b86da4519098290121e80a8deac115a2131f829514f496d9461c142e657452d61af90a12b6266187f8faad698348fb131930912f64bd54715)
(k 7 10 0xd330c519e6116a5619dc7990b20260d0d4647da68f18614a7ac6d015182272d4d54aa379afc295e644c46e26f9578f33a44047cbce6e14a9ac5e86a36184290d52ab45684351556cecf595cbc4de1a8fbcda69b))
(br 101
(k 6 9 0x515152545b88aa450e45a845a92b34e2a9b17e1eac112f86a3ef937a8c25992408a32b487a267aacd1a2040ccee3ce566f4d889d3c4e53d86cbc2729186a0a8ac7da64251341489c5459bd56e97)
(br 77
(k 7 12 0x21aaf057c6e1e808a50b37aabe72a311b2530b7a8a1c3c5c5594a5eb39898a1c4d0380adc564812dd0a4a8a352840a14a2a961a30cd3829298aab4424f94292a34c975292b0855cc7e0a20a4296af916a42a5c9c837a8c9796897a2a961a202c3203099abcc4356a7a857a14b512b59986f52f857a150d12387a56f58989aa5d2ae9)
(k 7 12 0x30c4f9825bb4c11f7aa8cf3699dc51438cb5351e689a1af90e31551afc44d3e21c4d5d279a7c4d5822d5453d535749e6979592d4ac848af89a2a34deb234a443d014ad8274891c25e7353d87aadca292b7aa6ae93cd161e7273fce94349c89f2caa596a2b132524a56e10f40a8dd260bd616b3))))))
(br 128
(br 53
(br 96
(k 7 12 0x28e32a51350c3ab8ab30e661c54719529054d48cc7509468e43bd2e04b9f613154155a1d6af2dd2a491644f956518a38290a2acc33ac9aab247d2d45692a3529a421689adcc35282dcb685a963a4b5290c334ccb2da1659c760a32cd328c57a4e51ace2a25e51d6491cf421765918d3898d32cca38fce5ea99)
(br 105
(br 131
(k 7 10 0x75894d3c57d0626850fe579d63acaf21cc984a547f852dfe9155891254aca9675a155e30ceb51cd4898a4cd5d64cd357f93584c5499933a79414cd2d26729899354a5ff0504e5fe995984e51a7f24244e72915589093991a449957845afa8accd350911ece546f5)
(k 7 12 0x9392984894a82b348e2628dd6854349196675cd425e261df2744d2347d46f509cbfd1f5995a5591f2432322a59c4d2e2125c9eb23091479df2707d8ac4c2153510b398fbad46cb04bae48ea6e7e28c9ea429b9192b13651c7dd6f3))
(br 87
(k 7 11 0x11348c96a1a4fc42acd03b2a0a47423cb5d6ad206859d6296268692324f135b90344cada1681acc528ef9a9677ac8c89bad4739045c8d1551895a9495c8d864fca548e0622a9acad43286b3c4dd72f095cd5192763fe6a829eb0b598916187f4860611396c2c908c330cd5d648497a4739415151192dd0b8996742dd6324b340e772d2164552175cd54707)
(br 81
(br 132
(k 6 9 0x4d4b729465c8d1526a47535529d70b1154283ae6a85659155bb243e91a2d486a15158f891294855facc48c91a6b27659358392326aeb059dd681a8c565e24675cbe72f5)
(br 69
(k 6 11 0x26b2349c8984f9f491226f52964ea7ce4a7bcc30c3fc4e2a5289ab2c93afdd72f0a541515899867589ccd5eb07)
(br 150
(k 7 10 0x838a591b0c8a84dcbc5bae497b26471d2168a89f91a0f3b11f40d573791516ea53f88394a7f4cc3e94a48d5d3f1304cb2e2a2dd4a14a9f2fd67271968383fa4264b2e5e59c9f10a52ace3e1949da949da157eeb)
(k 6 12 0xf522b2725e3d5154d63eeb2dc1e7358ba3e918c39784be271548eae2e4c323e89a96662e4a1a964e48c4f97f27102468ff1f0fe649eb2f758c314a5cc9c97a2b1d216f50bf93a5e455358fbaccf51))))
(k 7 11 0x212f525a84cd4c31fe32cf34facc27e0e65852c2c849733579afc40d567583fc244facc84afde622d6e49d96b514aa1a0e4251349de613575c1c1d66f4293b1732782bcd662428508559a671323e4766693bcd6e4748ac4cf50ef7a8859ac24a8a1244cf3a38f39a842ae4f55b845cbc8f09189a7a90a7cef91c9c47d3e47c9f4689f3fbad9697)))))
(br 63
(br 81
(br 71
(k 5 7 0x2068595b79a946586929616c110b7a92d15e79cd6770727715)
(br 97
(k 5 7 0x8b0f6ef1d679afc21b2f4dd4352a6c435d68a915898eb4561ecb)
(br 188
(k 7 11 0x44ca3bac255d6b91073aece3ad2b090eb8f92f4ed4189a9425b1383913528d348483cb573050f344d4a17284a14a575c344bcf3528f315b4312a52cbdd71d196267298390730494c2ceb21275982cba189b182cb12e40bae5e42c75cbd4116f299cbd4545328492f759a613b3ea648eb259715)
(k 7 11 0x2d5351d684c5465bd440d2726eebb58bf32c9ba58bf32d079d88a9ea9912d4d5d65ca14b3550a541457982f5898c129616758c112f7abad97430ee839de1d68ac4d073bd5e3bc4d5d72126af542d967d1132fd4a8a90b43c6597f274ddd70d))))
(k 7 13 0x20e60aac26582c30ab2be0ed3083839357998608e9f65840c84c4e0e79aaccb5a8c326465a7d8232c9f11f65a6c8aa6441dea41d1f7f973051564c8cb4d8c14fc4da65d182568d3182c377844cbeab0fa1f556d38393612d22a9ac2666970fa56b048aa0ed311556bad968702e507070b941d0dd65b90944c84bcc47d6e3ad5f0769a544d60e659e65a881c1d5ebf))
(k 7 11 0xd313e3261a8b1964295a60a5ca1a2a50c4dade1aaf13632cab5a9821e69b10a48a7da65d15e0eb9aaac57b0c4553555b4e0e34cc30eb11f339aaad8204fcd4ef99a5c27e1623c8aa6a9f99b4c47d365693eeb65a1c21297839e640cf315679c7cc15b8eb18283c2d5e20e8f057cd60f0b0f53ad2e475e71f69a544d5e65a9154d55ebf)))
(br 133
(br 58
(br 87
(k 6 7 0x75c34919d74312329686b726e4f51e26dde5fc6c23e7a3ae26c115644d21242eb41835a449523da707)
(br 105
(k 6 9 0x11d42491272f550915475211171352adc898eb3d47aa267f26aff8391f122ff10e456267f6591520f4b0f560cf51eab122418c13ce56244eb4863e1ea84cf5962dc8eb048ab2e269f)
(k 7 10 0x2971f44d07021aac8b8390d79afc459133a53646d073cc4dba57e2dcf31d7073bc79c4c84a1a4354ae9559393a474aac3a6369b65ad420d138e9ea47d073bc286f5478a1a1cf577cf4848838e88f21e837aba41f51675c4d564f44693347aac9aa3a7aa7d96c1)))
(br 105
(k 7 12 0x28c46d2a51a3c609e72b1e64f87f9ad6e0a5359e6eb5184e5feab28d1f1f13e0a38ea1aa514675982f59cc4c2dc5f5c90e2bc9529498a82a4a5305456262bd3515e4d5470d0c920d4657c55d6193157f9354c48fa27394ac28e669fa7329257157ac1c4d5058f9fe424ff13ef560935415133d4ff839134244cbd49ba8e9eaa64fbfe2acb)
(br 81
(br 71
(k 6 8 0x9b3d4649724a55f070d2205ea0d33745c949eaef57b049aa3a47e5a4dc1c5d2bf1e655c7ea2a50c93066e77884bbd962be0f15)
(k 7 13 0x4dc5c94a5b8774f88b45d5f1314a7a9727591757c1c5c9353e94a3a54357bbc74838c6ce98e90714ae9435921d286a94eb79afc46dde2e60e8a982cb16e9c9e63d5964243bc871deaf84c14f5608af25a82ae44a672f58385fa14954750d1139c992f5758ef26284992cb0fb078a93124e90aaa4f95a4c5e7052a30d1324f95a44e72265e62fd932d4545691347e7247d377995b74c754b79))
(k 7 11 0x107071e71321a26a8b83935435e6bf1077984fd36f35f9033bc8989147add0721289bcc3ccfa1c54ae955839c3d3346d072371565ad41071d5287fc1c733cc4f5ea3a54a8315a4f8a541c4d561fea103ecd5423fd1aab10e9f65b04095a1b042af3b82a42485d7073a5061d29b127435d2a53ae06454c1297072862872d83bae26af))))
(br 101
(br 105
(k 6 9 0xf51f27da3c4c899d684c7c8e9355096e64864a6ceb56cbc8484a946c94d8a323e9f758997ac6c849ea192a375c1c97a7626ca126e9da7cc24dc7cd1c56cbc4f9931b9e8ad26e8fa7ea6ff)
(k 7 13 0x27d351079d9d646ceba989abacf54b47ac6c64c2666619512de26970c98d9099989b46d0911d43d3634d4626b51ea7f90930e6a3fcc37787ad1c84cd4ff93b044fa1e21e97c4d1f213273bed621aa8bac77b0e8e27c1c47975c3d1d4266a10b093ac4cbd592a3))
(br 105
(k 7 11 0x20c9b15b359d62a6c94dc7c61936ef1325b946a39294355b1305d4c8994a50d56cac1fec98f91305d28c9564c7c2aaf94a947374d8ad14a4db2486cdc7acad1e2951315b0913d4fbfc94bd5df1b11e294af4a88b146eb418a5226ab11e4cabe564a51329294bfceb079255135794737568ad2dc4c91eaf14b8494b7a86b20c4775a8d9307)
(k 7 13 0xbf11e4d97e713bc8691e26c8f8fa0e0955245d1cdea86b257e2b51d77a8c434ad57a3611b77c1c5a8a14fb05561f50d2527789b1f5f31d25e83c3c2bd2a46cfa9f10e4355ead51c4c2b6265f913192bf518435469b13251afe3615652afc8693e87992a383bac579133bd4644cef5684151f2b0a526656ef0fb136089b0a32666ebf10d4dc4e36c3))))))))))
(br 130
(br 86
(br 73
(br 87
(k 7 12 0x4550721a314f72962866bd2cb384ca64b030306d72745874c553620f0125ac50e996a4f15182598f92cd6b29a5c4c86a7e7c9254352d1f33d628c11730780859c74296915997489ad6522cdee24e2a60eb330cd38acac4794e4545498aa726e6e14e9eb14f71825aca5159585aca47c936c518a4ddd3158991516b2983c6c50e7e2569bba62a1d31d11d74cdcabcac74aaf1360a0f0b)
(br 105
(br 133
(k 4 6 0xcb14a9f23c8e93f23e9fcc5725f11e8f99727)
(br 45
(k 5 8 0x8ec342e4be49cd627eb94dc7cef13693982294c15ccac27f5b8fa063048fae656d7)
(br 56
(k 7 11 0x424ff2562830d24e2fb2e3eb935c62a947f9ae23ed75b8d70bf2b3bd863dc17de68dc7d733f10923e9b65c546582f8feb99588d94e3fcd64cd452f83fcad96b98f91f4adaec105f8f9453bc6f618acc7d154a5ae267254a5ff07)
(k 7 12 0x22f3132cef0cb8ac1c4f89f339152f894cbd0732cdf2b0f355a564d87d65c7c1fd096591f315221fecb1013dcbf2b3bd07282a287b9f855a56f30fa42b2e6232cff19745838a30eb4560c7d721298dc1c5160e4a5832b618ab07b9793f8fd6c47e624951f60a0f4b07f9887f9f8c58392960cadae45))))
(br 81
(k 7 10 0x16b1320e8f0368e287609273e5731f20689bbc49cf38f89f3cd0360b5c22b1341cde22ad73f89bc6d1e0e941e668b77b0c7c9de11729424f9899293e48f9df094390730418e3e21ddef95c86f1827c9fc8abbd86cb)
(br 75
(k 7 12 0x11f8dae4d711f5c8ef4ac93a371fbd8c52e48dc7e1a1d448846cbf1f5ca356aab055c7c55c9de68186bcfcf71017991f406872795acc15f94c6ce249cef8493346d132361bc7b1947d1c499a8a5f8fd8c5b886c04ada631f2fc9d7224e44d1f426667f21293bbd0ecb)
(br 96
(k 7 12 0x3dc7fa2c3faac859163fc4ad5324cc4f9424fecb27e47ef647ce92ea9449d130ea2ec2cfe262a2bdc8f92a22643d0c959538fc9c49e830b3a82fc7d1a7f65ae41fde681b5c23695c9cde4a533196f74690744d3346d033dd520bb1308323e672b46cf708d9d48e46b2cfec3)
(br 90
(k 7 11 0x40d1b42c7b8f91df3f81a6c81846d3684cfcda23e89c6e2a46c8b8391323619c7f9fa6c3fa441d63eb912747de6877caac10f09998b90fa5c9fe3649cef21d1647d0b1fe5ccac95c545cbe5eecb0f39f9fe424ff7b8ff17c849bc84a3e06b3)
(k 6 10 0xf324e89c2c3da0eb925646e1a4ac8b257033de62117134ac116ef93ba429e564de271b8a845c6e0ec3095cc5ee3dc3bc2c9fe6f1541d863dd075cb2c9f9077f92b3a4479ff4381848d0deeb3)))))))
(br 98
(br 82
(k 5 8 0x15122e2644de6c7186af089d0556c1127698d36088f96685b4e62036d25a6812462ae9)
(br 72
(k 6 10 0x2169b22693acc8da5a26cd31ec9725ab3a494f166b511f44d8e6196644d6f2d748b329f2d13659ad6528d)
(br 62
(k 6 9 0x44d3679b1c96b4c3c93d5aacc8996618e3fba5a644cd779a7c4192925cf334dae23645ad48d8fe3e5169f236998b3a3a5e2625cc734dfeab11e459153f95e1743fa6d52c3)
(k 7 11 0x2ccd3040aad0e0f234cda810f28d4dc4c46e820da9b23652ff10e479414591ac313325d5618259ba496bcd8e31cd346d361d2b31d23fb4d5e25c46d2f1309fad516f306d948f2d36b845b4caf1f27f61d643056616a810ba7f9e55640c74ad4a905bbde060eab527e2685b1c166e940830ba47946b4d36137033cc3cb4dae08d2d9e43dc7f4d87545aa58731))))
(br 83
(br 101
(k 5 9 0x3dc46cf74caa446d0f46a5c7ca8c98b4c45881849ee51a1c3f9ee6088723546c3)
(br 97
(k 7 11 0x1a7311ff254544acd6455d26bdec608a9818c15194b4ad5e45d134ac16d6e52ccda74f09bca6062634b87852b4cc1998af34e5650d370fe94a7b2b8d877ccd1b4ae2a471465792f69a3680c348ba2a8690d2b6a5cc54392a36f7)
(k 7 11 0xf28daaca302fa5c98a8b07468974c8309fc2da154ad31a624a9885b74972d3528479d422c7f0db09409fe8710242cda42cc238a9556c11e628c45a53033cd1a27f1b0e212e711d5722871b6bd1c8186325e86ff0fe3bd0b45a0556b52367b91640dae3cca190b4a67e7cc0d365493141c4360eb910d8385b27e3e42e9e89a9440e6246e7e8ab5da6b7)))
(br 123
(br 53
(k 6 10 0x4952b63c0ca309b5bbcc5c852ae45cade3e294b94db4c8b8f397a86c30972dd7261b2c256af3fc65c7e8649c93c7de61e68ba073112252c9cff4264ab3)
(k 7 10 0x2dc459065bbcc31cb7819e69b23e2e536d3094a5ed32a536c3172097799a66f3fd3661b2c4ae165796e2e423cb63dc7da661881b1c92972d308fa5de681adca1a6ec34d86f3fcb730d96610832dde6518b913b2dc7da661829606c714a5cb4c435e68d87b3e4a5a1b0d360f3989a69b0974c8f925d6eb91153e54660b0d967f))
(br 63
(br 133
(k 7 14 0x10709b4c51541cba44c84a1d02b502ec4eb22b25d5cb0418244e0eab5cb4c83982af11379b1c265564f8c728c18e8f9e459acb04565823bd470943936159505311d53e11f9ea635946b0499a37075cb2c3da2a8395e197311a7075cadc1a71f44eb25445591369d05d2226d35b895a26f3638c728c83b4d72a5)
(br 128
(k 6 9 0xc728c5298283aac5b91363bcc31d728a9432568f60b0c89a0e26e3e18283d64f241d325cb4c8a8a1b058622a949334520f594384b4d34cc547fc1cfa21e8fa264ad1facb048391f60a1d72cb)
(k 7 11 0x579ae52a8c638305ae812954619c52b04b70e943936b555c4c26e3e779671f6266ba3683889ba4c113274a94b72db4c778ef438e91ae74c4c524ba3a54b2b14a26c8f2ec6e6ec31fe3fcab3e986438a09f29f26c548a94db0c7fa1cba44cff34cc318e8725a8d8ff699f532cb)))
(br 128
(br 53
(k 7 11 0xcb24eb31a6244b559cfc519a657c1c61b04858919393626da634dfe618af5b9246396e7f95e455862dc99b0c4d95e811664d92261a36b2791666589b30c59a45a634cc32cd5e99196799a628cc752863bccd39f843c9c8fb4c2be7a96c2d82b9)
(k 6 10 0x21c971866598e41da67d0c7619a68f21a24e89b1de622caf43495a3d8612e7d6588a9f50d6990c31d3625cc7558c7136976589b28ab969c7c3063a1a73d5c94b0b))
(k 5 9 0xa8a82a52d445adc608cecb0c1528b712b99a3d72d310930484cc5964ac98c4de6c713641da6af)))))))
(br 70
(br 96
(br 142
(br 103
(k 6 9 0x47c23ef3498935588da4e9324e8da1f5965ae4959961432bacb0c5a91b51b5c2b30b8090b2a6a2a5)
(k 7 11 0x69a261fcc76591332cceff14251966c3146d70f3558a343d662e5962665458f131274cd726bbcc5294b4adae4f572d318e49cd331d72cb49c7c65820cfec31fecba18cb34d1e1e6ab172cb09f96d72d38f91316e4f92e51bcc51b4dae28c3ce7e4ae4e7f9ac9359c0459a3e20c8f404a9424e952961296b0cc42dc3997d262acd313ecb3fd65730b))
(br 158
(k 7 12 0x62d644188fc2d1b4f9e615659c3c89bcd0f09047d269f799133cd6e2dda621ea924c809e687a5c47d2e22479b3e1e4c51f3fa7d96236cf11b5a92744cfe23e1f0b13e1cc9334e568789379c7d563dc8f96c4fad425e870f59ae4679e68087f23cb33dc4ac50cd596cf87b0c24d6e13ef35a85b2270123e9310926e698db3d462026b24d66d7)
(br 150
(k 7 10 0x639a661a946798aab21614a5cc2e56832125c91221261226162130b67869a26693a58a9f18633d1f3154af31136192724c899fd4a16689a5c61a162de267f0d6498fed35cc045296646cd3ab834d3eb71f234d72a53f844c7d0113722d258db3d46d7)
(br 174
(k 6 8 0x6b8d795880ae4ff35e3f351017f986126c32027fa1e261465ac4c5b9471b6bca446d134f849c4e5680867c0c3154a4fb4c8099ea32cdaf25)
(k 7 10 0x544932241a53e799ae87b14998f7166c587a1642cc54066b2b2566b8ff35d8b1b1013590f3f9138485596665c3d017f87f2569346c7b8fe1432b67c3d8643c286a367c6daf2922614ac54a65634cb3236cf0e97fa26c54f8b3172cb113558ff59b1432d86cf878c50a381b3dae4fd330cb7f93350d866bc3e0325)))))
(br 90
(br 116
(k 7 11 0x9b28c14b434d4879e66bd4636ab32c33a1241ccb8d88999c8b19683c6e52930f587892a6294c3e260f645c3cd78191327b097993d253133d4a199687bfc4d95645946d78da9c26e0644de60698dbfcf51074c4ce45c4d5643c87a2d66c527a98a524ad0f2133f1e687a250726aa555826e1f31659272073f22c53c3d670b)
(br 146
(k 7 12 0x629718fccc3d51f43083bd51e931ea529366ba8c8798e1eab75589329cd751c4c4798a0a196e3ab7539ee28d9e146cf6bc0c49d034790351acc33dae2dad704da4d671d9491d292a544893a37132c31d7c82cd9f3f0a735d9f1b166f75c8b313624d66f71f243d66a714e49d6629c93a36a36bb3e12f319e5989b2c8838f5678f759ca4d23d52743ca3146671eb1b1fe7abdd12475f219f1b12659bdd72cb)
(br 66
(k 7 11 0x8d91b5c93490c0442d1343d968d869839e72919632d0b12b65bde6244cf332c659e6cf4042e596126b979bde8a46c5cbcccb9ac341e6a72cc5392b29d2e67966cb34867b2cb35486bcbc6bc6cf384859bcc7bb2d733d)
(br 56
(k 7 11 0x4a489426261464dd0cd781adc206b74d91335d1f0c681a3c6bb3d5635c6bb3d471b0ff4ba661fe6bc6ce68990f2528b598f521f1335d47070d72951d4484fe3ab79496142ca733c4f566f75c8a784bcc839663d59e2c83d52ea710f7ab3cd23fcf512b8d92b33c751212ecf3dd72cb)
(k 7 12 0x5b90129d47130a75bc0c628b75399e1aecf51c6c2133da390111234b3d4a2256ef319e1af1b519030c598c4d1b226f95b81fe899af298daac87acc6ba8e0e4a5492931f41c2ce531324e8098a24e8dae5093e59f6179859c0441cf9339168da4c599f2f7069165ea49cf746d0f5cb3d965d)))))
(br 99
(k 7 12 0xcb44cab1e665aa4929e6b30a52e42cd6f13929d20e98ecc4f92cc7cae5971f1521d5725989bc749fcad1379c2c86a3e958d330cb3928a924a7cae4b3658b3186127315cc352b79bdc81895c0e4a30dd242c831532b15b87a4e8592995acde6cf14a40c2ce4b135b87ca945287959c4de61fe7a89789aac878f389acdd2c5)
(br 81
(k 7 13 0x869429295198935799ae13665cc50787a9c29de632e1ef720e43c79a0e8b4954b0121e7991b6b850bbc79a1e3a636a721ecb54879a6d073bc0e35174912d752b3c4f88f9ee85c3c9714a8f14a9f4490f21e9121e8721ed753874c2c489366b95152bcccb67acc3f8d7499311af511362cdaf3d53835ace022cc9b4b8ef1de4188b53a44224a777b0c4189f3bcd60d69f1093da16ef44a9666b7)
(br 105
(br 91
(k 7 12 0x10735c4f9e66b8a5a0ead9dc17d726bcfc65a7d271f2068d92f8991b23a489af4b1ae8dcfe3e2274723ef32264fca58fc7666a724a868f38fbdc23a6d1fdea1fd1d23e98a0ef35c89f23ef34754a4c5130ee53c7c1fe6296c1cb348c2c5c8f53f92e47cd79f92559885a272d25b3f4ce0f01)
(br 89
(k 5 7 0xa723c4951253b2c45c85cfd4e1b49162ba44ad011ae6d449012454e1e46d2458b07)
(k 7 11 0x1070e9448e949aa4a51d24c88f224e93dd4aa71123cc9174886c1c35cc33f8f28f13ee95392b0f3250794b6026bc1c989866bbcc3ce662568fbd4a3c4cfee955b143cd564d84897c489c49ea14245564dc95263cc244be3a8ff0711e3fb2e1649447d36f31f24bb2dee12ecb12e26c8fa5e7ef309990a4a24e5b078087ca0e910b63fa3c244de9924a4061a1e6f99ea154eb9)))
(br 84
(br 116
(k 6 8 0x799971f032e4ef59e89fcc63b0b10f4494e2570f67acc8ea362371d0ef32e663be7b2b14e65bcd9ec3)
(br 76
(k 5 6 0x15665986b70be48901619fc40cf75988dbdc8dadd86a7)
(k 7 11 0xab20279b0c3dde6b30f76191f0ef131e7073f88d9e71f0a1c7606ef10398c4cb341d26b70b37b87bae5262e4c3266878f37bcc45cc1cfe17d0f256809e64d61ec367b2c79877a1689a0e930fe4994ef35b877b3c7b8f786a9d8621f070a8bdc8b498f753bcd661729311e2f8ea2e4fef710f61a9c538f52e4ff0714eb316646c9ec9d2646cf314f0f61b3d9685)))
(br 89
(k 6 9 0xcb3cc256b979cfc4c8f39fa1e21e998fa243cd0132d0a930f3818e93cccb87a9c43d9628b1f4ad4716e9979bdc878711e5221c50f8389143dd2c5)
(k 7 10 0x1ae899c60e46d0f44dd2ab099c1ce9628713a4748f7a1a654e405091516798ae952b0c202c3838850e24ca242161f3d8d889266908ab1ee1ea710f3d90f4db3c42a4de610b013dc2161ecf10a9365ae48f8ef11f87a6e2644cef8188f1ee9b6191341c3a5364fc7de6186991de4fae596b7))))))))
(br 98
(br 134
(k 7 11 0x1031a6f91ea34d3e30e1e488a526e34ce2896bc6c43c87bd443ce2af35d562bc57a450f598549231b6181c6b254a445593f2248f1f27152b5da7070af27c61a270f15ed72451235d0f46df2b71561c48924af95287ca958e3e444b5d6a30c5d12d8992f4d52d619c552f3)
(br 150
(k 7 11 0x2cc41c4fba4f369982ab089b5c9fab9ea41c4fba4faaf1361d2c7559072dcc125634d134fba55e951e6205d22b30713e4999ea38cf40ba55e494e95ba44959ea1c60e1f47179824cdaf5608c324c9f74aa469a3679869c1cf31ae79869cccc74fb06b249507292f314924a4a3eabd124ad07113a48e2f309320cd20f343aac9336b0552a5)
(br 158
(k 7 12 0x38aadfe61cacd73d45995e69c941ea893e55e35d6ab71866b94e027cd3259f91b22d9ed75abcc3d4b36989f0cf4d95659c3c7d5786188daacd330cfa7509b30e5634c7fc6d3e26c7faac43ace1e5d5486d07117cef559f56ae910f3cd5611b44a7ca17a893c2d1b10f40d0659cac43c8da7e971357849a848da7dae11346d2643c43e57572571b55bd44988dbccd353b5cdac1)
(br 62
(k 7 12 0x559a695187370ab34dae619c47fc7cf521e69a6a46e524c5212369fca4f61fe89aacc311335d56b52bc6bb4cba15e7f9296b92989aaca5a7e87accc3242d338c1c19ed78d8294ff1b898c323ed70b32ec4ebaf311b34d4a294d3266ab89899bcd8643c7f9871b3b8c36791b23699c4c43d3f559a71f07f9eb1f4ac61cde37351a6618afcad4789c5444d5657ca6bae9)
(k 6 9 0x80aa4b71865994a1aeb5244a5798d71fec7294915bc944adfe7a8f3898f33fcd7948ff35c6ba964ac114e5996e21eb37f9ea22aa9618c344cd321f414954ae9)))))
(br 90
(br 134
(br 116
(k 5 9 0x6ba94cb3cea29f8ab24c55946a58dc7c8f8f58d93f958a532cb34f64f0b)
(br 146
(k 5 8 0x3cd0107520679a259e808932cca3136f332deeb911349e3649d9e0eacb3cdeef9)
(br 66
(k 6 9 0x15e458f78190185adc2be17071ae2dd3633c67a7c67b5d464ac913d51349c6c0937bae4ea87a02cb101acaa225c9b09ba2852d6642f746d7227b1b898ada7f1f4049ab3daef3)
(k 7 10 0x46c4499ef332c808f332cb77b8cb3cd9f45236518d779997352163dc40b3c7b9d597311e623c89a026ba8c26c92f3242b74488ec6c8dc4ccb11f8ea26f37cd8479996678809fc34a9c33de6659d55246d3d1073a91b52c2c52bdc839666591b21c9779b3d72206ab19e25867c6daea31ae67a170711d35d4628e165462681adc46d3f2de82a8bcd1271))))
(br 142
(br 96
(k 7 12 0x4ac8495e810eaff44aac44b3c2bcd7294ab8999679849c6cf3126cb2ae867f0fe47d121aef30a547aaccb679374ad033cccb256b349c9ca19ae26ef98986ba9e06294d779adc3d6a29e9163d53d498b327a24d2b4394a120fe175269507549a25730b)
(br 146
(k 7 11 0x27ef332ca31e622567011e61966916681558a1aa2f3529312073f424f95ba9c4a696a8a368484dbce7e32d03988b752c94d0c49c9b7989b65cddf226d669323624ca5818529af1b51893295e62e493a4d96cf)
(br 121
(k 6 10 0x9b0e2a713d9fc2c1c44f9165dac89ec9d2622d4acf02ea4e5285c4c32e4e586c6a8a7f1f1455454a52d63546b62174b15995c9d9e1f4ac9c42cd525c9767f01)
(k 7 10 0x2bc4595e9340c2ac2ea4c2b25d29556cf9595b22a7cc4d471b1679490f58471449f229e0609326e7e7b0e2892124493651a961629c7cc4e36b70d23a889112757f87140826e2a7f2e88a92e449f27326d6e28c8b25c99cc48da13151def9047aa5098a966137133bd1f7c975260fa3a92746ec3472868d9bc8d9464592a5d24e8d895c9d1b2ea4d9ecb))))
(br 158
(br 46
(k 7 11 0x26ccb05cbcd3e4a4b9809ac4d91b3cd3e109749830b559d435d4621635e36a33cd3e4fcc10a9659d315559fc2e4af85844e2a60c6d3e22b1b15657ba45797ec112774acc7f9ea5c8b93ab2e56183138089b11347d72c12cde69314642d820a38fc2455ae451b5e360a387bd44a91b49ae59623cb90fe2b29f93b5de6cf)
(br 62
(k 6 8 0x518ab33ce233c9342c6c10acf87845a4c818088d92b93d84eacb0d78d89b212bf23ed79f89fa4e6b24d6649d0923693b5d9ef32164550b109859d55605185a7cf3109659d526e9)
(br 54
(k 6 10 0x2b32b7ba12cb3cc7f9ae26cff35cd24fcb333dea1965999f0f27e24d6667bcc40cf367b5e13250f3498879a5ea24c43c3cf38488da8c3cd4eb76bb0426e1e6b9e609b659672b3cd26e9)
(k 7 10 0x4959674a24850a326cf52e5127b0cb3cce9448593a501212f342a4c1e629daf094286bc244c4e965bd512b70d75190f658d7798259fe89558c10cee90b33a61230626f3499a417284a9de6658d72849721298a6d6e3ccb73a4b955874cc485850b2ca726de7091964285f95f0b60ae52675))))
(br 62
(br 174
(k 6 8 0x11335c959ae7a8f544c67b5d471b19eb09152029333cbacb054c7c8fc0572252cf6b9011272989bcc1af414484ae82898590b24e5228c28e16af35c294a3aacfe22caf49c4e2ae9)
(k 7 13 0xf332c5cc0411b6ba8e2a25674c54227018390732d5344ca38a9755620e748d751c5479c054a7f2163cd4a1af1b3cd0a13152c2dd28905d3bd0b838b94059623646e531379885a269f3cdd2930d78792957a1612e84c3d9679828cf39ab5e36cf))
(k 6 8 0x1972b404d7089958ff35e52c109b3fcf53cd261af1552ba4598f3438ab26cb37f869404cf6b88790f40a25ea1e6e90f779be54b25)))))
(br 82
(br 134
(br 128
(k 5 7 0x28c4b532c31872514549c3fcb62685adc4b92d22d462e4a97b90b17254cac96c4d8ef3)
(br 133
(k 7 10 0xaf08324512a328e29e3a2a49128d7e1d451a7d731b23646d2b4b521578b924483518b969c1c33c8951820ceaa9146895b87f11b5466e89a8d7e1524ccec9fa6f1d15196c4d8e224c728c4fe6246e6a855cbcc958a8a4eb39a86995e51d063ae9)
(k 7 10 0x935198e96c4c2dcb387946f317e282895592e17e5ba25471b028d3e895b9661d451b5cf35cb4c838af749258184bae46ba8ca88ea3a4a36bb0e363a4b9071a8936a331c8d9162369b22ceaa8aa5e6cf0b92dcc334e5e24f03256d392827d7ea321ec38d895afc20d52b32dc5b8a928d7f3b21e8d8a92265ec30b6a16622dc51a6cd3a2ae5e6f7)))
(br 142
(br 103
(k 7 9 0x46c81a164de36a32564ae361c60623c8b20c459075985b045998e20c85a2d8247d3744a1225d7222c4d9d4599831f1214fd512e9830154bcc3bc93a6677cad8650ca32865666ec38d88d8a999b0cb3305e61473156616e9)
(br 133
(k 7 11 0xee752249fabc3f903574249323d17512a31725fc6c23d6e1fd7e599a623eb7206bf2cd464dc9fcaca5aa31363bcc50d1f26299c4ea220c8b23e021fc95a3f270d641a8d322fc8323d5284847d640c7479cc7facc0458533a09d572c118224c87acd5e4ad3f699410bf2ce82893b8bf2ce4e12698c545f9deaea2546e9)
(br 128
(k 6 9 0x92a963bd8e264c195b0c5b94326431d6eb92a5831318e49d82448c718e770b3639832728d3228c97305722429fd5447cb39fd4552f3)
(k 7 10 0x74b0c618e21c6a21d4615bb0460972d3097304c70bf31ea216f2d17e59d4512a3898a8a249712749b04a8912a3798b70b6c12e44c499c94f35c8389415c9d5829369c7c638bf31d46226b76982c28989a8c89a56996192b23e95b4c7cc4d820c12a66ec305bb5d47138d8b3236c313b3fb4c1263fcacb334ec32711b9ba2698a8dd315))))
(br 150
(br 128
(k 7 10 0x16661c1c31cbe45bcc8990b44d46890ef5190b3bd8231ca349d2649d3b0bb13226c312795bccfe991076194341e160a383a4c1865b976863e9fe2644d3b79aa44ad861827f31ca32de260fec131c6093b83a8e16b9)
(br 103
(k 6 9 0x1866bc6c8da3c216ef2a52246d3e1131b6ba8c42d3e2e6562e5aec12a28489b42cc32cd1222552f3)
(br 123
(k 4 6 0x2168da4b471a68dcac5fa4a2dc54ace3ef3)
(br 133
(k 6 9 0x1130722a147072cc58e82b744a446988311e5cb4cac9729360cac4acd61831f8d8b915e549729315e58d468983a7c5f92744ea22dcc72fc89a3f513f8bf304c247c47d46b313b51afd12f3)
(k 7 10 0x30469b5cf31466991b3cd7e1fcd360984698bf8d9ae34de751236798d713e5e4b92ddaf1b16e59bcd4604f51b5c4892b83acc46d3e2267b2ad1b6b9e6b769a2435e260ef51c4e5e0d751c4c99b0c12e56146896bb4e0e4ac16e9f519a71f2921ac7d4fc4c16ea334cc344b5e3715)))))
(br 62
(k 7 11 0x30c8ab4c34e3e44e2aa318634d7244c9f19e8ab5d4617f1f42d21455331b22628ca934e3ef310b47c8fd051228c6bb0e2ae91e63cdee6783cce987cc4485e6f717e46d72899a657c2d1235c42d1b518d359851ccc93618af186a967c1c35e3661ba62a152b3266c312b4fd3b90bce036d)
(k 7 10 0x11507f8fa5eb717e35d6f1b12f16f1b8f8d31a71f42c8fa56f79091b8aa640eb1fa0b0485a3e678b330c59b4ca316661b3e2ae9156619e653d13698a3126d38f88dba45f93677c259e30c50d3b51a6ca39e6b723e59b4def25)))))
(br 74
(br 91
(br 142
(k 7 11 0x26de665a5c60a1e999e6a311f6988b136972bc35a3ea31967f89c548f869b062622434daec179c0435d4640cf31a71f9f834dae4d9b6621e681b5cd3236af7c857c4d1b8a83ccd38fae4af23e8991f79a06d760a4c3cd822443c9329b518a91f2911f216d82264dad769a9c0ef4dd754617c891132d132749b6622bc3d8da2bd125d09b36a6469ba67e1464d95ee98a8a1a26af0359065d96ae5830b)
(br 150
(k 7 11 0x28c8332c79a6c4f9e62bcd70a334d32f52e6026b10b5c90b578cb34c5ca8d3e23ed328c859a6b9808a37984c61650dee1dea334e3e5d48851c4cf32268db4c52cf346d461ecab69c7dae89196858af4f922226d3809e6424b922b1b40c51bcc46e2a56c3dd2e3ed36b9fc6989f4d90b27c89c057227c85a27015784c515aba96a33cc84c0c8187f8fb4dae93)
(k 7 10 0x112e9879e69b23e494ea9113f3065234e2ad71a620679bdc3cd4e3ccd63d53144a8d3646c28e1e304d379c7c3f9524c4f95191b44c519a71f60975724dc81a1743216ef1421d49f404d7135791340c47d1b79b048aa6e49de629e060a3158da8c46d1f2d91347d1b4485b11faea8c89a368f9fcba22428a9c9936b4daf3d)))
(br 96
(br 142
(k 7 11 0x1ac891962bcd7519fc28d5f0b196518d769a9c7999632ca385839a9da69f21642ccb4f8ea27caf1aea32e8a332cf337b3c2fd033cd0b34c699465085d54b2ce61e633e06a334dae0ff0b1a623e16a30ba3aaa57250ca1c4c63c0ca1c2d5e93)
(br 150
(k 6 8 0x10b57a24809e628dae7f057972a3448af196b93fa7c5495e2bc3db5d46cf032cfe5d8591f44ccf32d5221680ae48185c9fe2669b5d461af131af0311e3d509a1c2d5e93)
(k 7 11 0x109126f51a6404f353a1c132d353946d70a37a9721a6a76b86ba8d5e21669997571726bbcc1ad1f35d4669c6d3e1aea3172f301fd3e5d5cb2d9e0cb89a1c21d9646c4fc7da6f517e2a447cba7f28d9647da6b923650e2625295d0c8f85abc49de68188fa9ca369b5d273d)))
(br 92
(k 7 11 0x23625b0785a8c26e027ba16f3135518a385b2c69877952699754641c0bb1f69bce020a344a0e5d85aac5195e80885abcea0baa3202d33f88fa172d196f710785abc47d365794620d0135e5ad344a6442c85a8c65aa44fe3ed33d885abc6590a4c89932e5ad311d8f8d36b8d7988bf23ed392a8d121a62bc9f858a334e032d83865bdcaf34df29320e2ae3626ca97987523679a5d96cf)
(br 95
(k 7 12 0x4948ab2c2ae16f31e6838839e65d4487b9f47ba6c175367f29d3232c26e3af367aa414e7bc0d0b4c842e3a6ba6cab0fa8ea4e3642e0eaf080a2a9b2bcd73f8af5382063a9b084975221165d2be162463eab27c46e3ed744885a371d1e68da6c1ee6985bd41a4898db5d9e4749f10346c9f3ce1273236212cb1f31b4f9e67d1f280abc939e681b5d26a3)
(k 6 10 0x7989b4c8e93cccb3a89b04cc762acb3cc4762ae94991312b69926e933d5e11342de6751e63be4a9333d56c7)))))
(br 62
(k 6 10 0x489aebf4998667a8c61ba43dd075f93f41d5e34d0759a6441d56202ab6598632cc34c91217e993a4eaa9)
(br 134
(k 6 11 0x44c4bc6c2dd1b17307519662e5a71f0c38d8752e443e7a3aaa596f717e2cdd22cc2bcd349ae60e12d4c522638fe59d1d6e12624ceaa90ea991529f65c2c85972cf)
(br 150
(k 7 9 0xaf0c7498fe2bc6944a7c499471372b147012eae45b8b73f8226564f94526a92564aca396f0b3f8911722455e42c57bdd672b1a6d74985996e8327cd74490b20e60b4c1bc935cb2c8983fd9c69cfe16b705f9746f2dcd63dcaf49ace0299)
(k 7 11 0x9b25634d1b6b889425593a61ea728c4d92e51ae443c69b5d4e518c12173f19cd7578d759c69cfd6e16ca343d66990d72fc9fa1e6badc69acd321cca1acc61a847791b858e9265a6a7608879eec310f538c33aadc699eeb58f7a1a5e6592b8da4d526d1866794627eb7216af14687acd320fe87a6c67abc59a8d7246c6995e59a642dd86a11d2ab8cb8da7d825d))))))))))
(br 142
(br 82
(br 103
(br 116
(k 7 11 0x8b61947233cc1124b14628e8ed71d5871b026d4b49d46b3918bf3bc5f851a24911d587378d8c11358dafc55d4693acde70915629de628698aa4a1a744495b4ebcd670f0799fc46e2e4f9dea35f90f22c4591e4ad4341aac4794341a8d8221e9d12293a1e8b11248abc22cd698a8d670b)
(br 81
(br 119
(k 3 4 0x12340d0b17f1b)
(br 146
(k 6 10 0x40c7f26c2cc63a6e1e35cb381ce42cf017590d8d8a8afe06c91062373549d1f478819fd7e4d52759859d5d3709123479663cd23808d72ce1e35cbf2ce0719)
(br 128
(k 6 8 0x24eeb40d0b22e81d0c459d62a2a5afe072f21297a6e24735206b38c732cbea235d4f187374590910359e12bf0d6b31ae5fb0676f3)
(k 7 11 0x8340c2ce862642ce86a7ce616f50f35f8f359838b5cb3878831e62ce727181854533a7bcca7ce43892a305074385c646196646d396b8c926c56e7256e36d71e6b3388859e6b32fd070d06f19cfa4489c982eb42cf33892b1f1e622e3630c9cbac8ca66f346e12296c146e1737))))
(br 121
(k 7 12 0x1ae22c4ebac1fc8b9bb1d1ec309d31d724058240d2b5aa4c55cfe879729b16a2d44ae02c12d849b04b5389ac16663c2e564ec75cdca1a7f0b868712642d4b9359374ad436197603210c725d7240c53c2c9594f0160a54092d44ff0d8d96747c3591f2b1522653b0d21a4d49b92a329bc244fd070b759250e63049d9589d24677190c1245070b12b213254e96a7f2a606bf)
(k 7 10 0x13310961b1c8492a4257eeb2124a852d3b84a329d5fc0c819864a90b24b0307f3ad3a5ac357f1b04cceb15675d46069d5f8959df212062a61abf8d8af2fc50d263bd8f03236256eb808af24e8b0bf80aa6961168f116ef638c74db0e5e990771ad264250681843d16d725683212819ad860719590b45c0c5490142e32eb4a90b28620eae49c0c8184ed4347c0ce62b30342c50e0685c650941bad7ec1))))
(br 133
(br 121
(br 95
(k 6 10 0x2d49104dd64e99f9fc4067eeb12d9b87f9fb1c9f89fbac891d2559fd5246c86a33033ad3a1333f639dc5493a5a98eb9113a591b2274b9b93113135cce9e1fc89212748510e53e464e925a7676a3)
(k 7 11 0x13f18e3fa1f431595567f2b1a66088f304d35b9432bb2b63a543f96614b35a7d8f1309b23e6e1679da1f5b4dc4e6334f598a5a7c226734f8987734cb71124653ab38fa8c4dd3e47d135595743d4e34c47d374feca7f10659582699d451a256e21e8b13b4ea8d66e9))
(br 85
(k 7 12 0xb3a57131122fcfe44d6a57844bbc99c4c424ea1ad1295638831ac4890941a254645cc7106a317213a8351afd8207f89b1c3be121fd72a356d0c2e445ce25cc7d460fec707f8bb042247547d8e57adc57a3ea389ce445e865f8bf8685fa42244ad51d0ddf1b18289966244af1fda616641a244cd6e75274ee2dcc11829d46857c4cef10677afd46e9)
(br 76
(k 6 10 0x1deb715e13649d0d8e23ed35ba5422cb35787f638c73b83fb4d731309b24e36bf10f598b3698b33b84eace4ee90fe878c72ce3e22d1713a35acd5e2dc578adced3ae921b1b5f83388335adddea3)
(k 7 10 0xad2265fb042cb19585828d91f2cb139ca8c28d7e11556d46bf15e51acd12e917e1094da26c756863a6cd35b8a92e45cc4cbf60869adcbf749d415e935f9373bcadafc6395e2af190d698a2567395189ca86a8a028aa8d5a2b29314ed30af418af49c4c8dafc1fc835f9012751ea36085194ec108f3bd46af126212505de8927546bf21e43d3a579a643c9d51acdd317))))
(br 128
(br 121
(br 95
(k 6 9 0x44d6c4d9513f8b95a9331fd521ad83032769f857ea32b4fcfe1fc4e9231927e3faa4eeeb0d6548449acfec71339a91f4cea24e92645d033f91f15ba8cbc9295ba8a325bccc8487f60cecd6a3)
(k 7 13 0xc18c952eb266498b730cfe0958fe8b24d1ec7021a3dd60a1c25d68f26cfec39787f2a2eb8997408947bad8623d8e25ac728aeb898b72249f93ab91665ba66426b1820d69714e8b5b8424a947a267f24c75a56466266b63a542e4c16b89329e6b37849cd6b313b52d27358c1498b530666d74f856d124316a5c9366b24d1e4bc306969db5c5bcdcfe16a6096f33167455463ea3))
(br 96
(k 7 10 0x9194b31e564ad328b91751b0c23c6b9594e564a36b88f109389ad7f0317e5584a947438485f9d45186b5fcec5faae32254a30eabf548952fca34cbac28d714668a22e8f9aea91033aa2e1fd56b913a99a888b45cab18e5b85d3fa66b313)
(br 146
(k 6 11 0x2064c98e29649d5e9935b0c9d84acd6c34cbac09b4cb1dd695133618af1578c9de3fa748f2de06157090d64ec648c8419669d93a65d6bf14b266462131f49dd60b31e8b33693a9945c77aae06a3)
(k 7 12 0x4d956c712e26c7f638610c2eb57c4ca28b955859d932d51676a3081c4cea1ac9b4c91355adc819862ceeb40c818176a35b619619dc5d4631c75856cd71761c2426d8e4ed46b91169d8c328e2ec9568aca8aa8a8c4da470324649ca34ceb6959272a4af22ca3a583ba2ca36383fb1c358fea34db0c26d8e0fe35a3d8620cc328c4da4e895fbad332f))))
(br 138
(k 7 10 0x1fd527cc4c619d61f2c1698eb212c31f23be12d330a4e0b52fdd71f3bc4c4f99d9614c5331351cbc35c77a56d330e5e49d7e518f91f2612a27ca8e271b0c38d90969a1e2aac334e4e1de5145d1f43c9da8a98c4d46e9)
(br 143
(br 121
(k 6 8 0x4cceb2a2a344c2cea25197e9f8b969c3428d361d2c127e890749dca760a75562729d13b4ea8d670f)
(br 105
(k 6 9 0x4ec3428d3b1310951a27250fe5c96e6090d45c31d724258275265261fe9928c7fb053b2f182304b7538c13a93ae9)
(k 7 11 0x424929329d51acc2b4e9286c12dc5ba5e662749b0ce608c14eaae1e13655adc338a960a4d8e2a299182a8aac45e962649998f172aea22ae5a891f2156f93be662cc9b2ae1e9d51c4c2757e2cc4ea5ebf4c95a0ff39a26bf07f89a9c1ae5e2a6269360860aac44c712a284c956624b095fa2497893be4c91570992a7546eb)))
(br 78
(k 7 10 0x2266490321e4fc4d8244cf346cef5ca8c28c9f898ff0fe4b8ef51c4d72d30e915274c4d82ab103539ae265de3ce4252c35c86c1898f90d6ef1de22c929acfed722e79a3d46c3081a36996188da4ec13a5564ec8da4aab20727759250778c8559d65cd443bc664b03799253bd1340d46bf)
(k 6 9 0x7fa12e961a5c2ad6eb503fc4ce9618bf758bf3a556c10f98992f25f253bce984b4c978952fc619825fba6124bc60afe063a61ef3)))))))
(br 90
(br 81
(br 103
(br 100
(k 6 8 0xb332c2166965bd450d1e46c449a596eb0e22254eaf11223492a54892ce8b9c5d614b46c96064944488938c3636d7)
(k 7 11 0x498ce891374796677c241665232d523051247c79accef849f443c4963679c266a1648daa43ec24ba10f9ca24a9101b3aa292c2646d714e7791a24d1232cef3e8cb0fa8d7595ef910979a3635d2a2fcb310f40eb247d0da8b5ce242c3cd43759ae8d5390943442eb2f5658711ae659fc819f229cb384a364a2364491b40d0b9ec25de69))
(br 100
(k 7 11 0x13310975c7d152269989cbae3e8a98c4bd1647d2f84897a055e197153f90f4bc9cc7c6ba2d1b089a067b8093985abd1226ccb24675b5d3b3b1663ac90c6d036b90f3ad1b0a74550fb3c4c50ecf0b21e97c0d3659d153ac44acd5f290f9538eb47893448a715e89599031128ac6c4ebadaf17)
(br 70
(k 7 11 0xef216cb2cc2590f75a9c46d0b7791f42c8fc056621e8fbad967323e47901224f977860a256647d0b18301659f4166593e53a2c64050b65a3c77add121170f3bc849f26f53a6c849822cc388eb2cca4389de2cd233ae4b0922677a253a2a20d69f1fe12f31d61d659e466b1fe1325151919d72f25244b060248ceb1d68b097bce4643dd70911e97a1e77c6d4ed7)
(br 64
(k 7 12 0x16675bcc5991b45cf342cef849f29d2263cdae7f22644e4a3e6367991322e79c2d820eb8fa026321729658f940ceb2868bc2c85c4c9ca2a7cbbd5e9310135d1e23d5e8f86b9094f95e9d08f6b8d757a24e22bc9cc7c4f91757c4ccb858c147d130697ab2cfe2369ca2531454f977aac89a1694877c6c3cd7e539df09399154a4f908d9ad12ef5790125279a9c3d91681a367990155a25aeb7)
(k 7 9 0x1150cb8a912ab109183293cd4e494c110b8f9df0944adc5c8ef84a521971523e65bacba0b7ada24eb929094a45ba1689079afccb859f5829311f1fcef4e89d5588fc9c5fa3e8991f44d967f22e55bbd2626c950af22a256ef9)))))
(br 121
(br 103
(k 6 12 0x10b434d7196404a1c0d1e59974116a727a9090938a5cea0693ecf53e4f435e1a5c8849c4c1809969712e4586975a9d1a203273ac39901939d68d499ac548935c90342cd2257037ca54ac8f99a926bf)
(br 128
(k 7 10 0xd74f9565b9741829fade5227e75cf61213ec75c9ac24e7e609d6bf0b335e7e759120eb9e9ac539ae9527e75afe12810b91d659a4c7f2e8a70fe53b5d2a16f3f304590932dd82891ae1af3f13e6bbae7a25c8b97c2423e062b4c14bae4d68d)
(k 7 11 0x84c6c89c3d030d24f8bf1a5364251aeb0eb388cb0ab84b5cbf4e85fc0e5733092a266b599132cc4aa26f9226eb53903494538ff13558f95b817459ab42e95b3f4dc0c26d2a978b72369b5fc943f97f1349ca4758a8a362627e12646d46265fbae1a182a711a3d912b31569d1822dd124ea561f1f09b2e67e758b39093f27e50d3f75c7d2a05d2e5273f2ccc13ad7e3049cbae270b)))
(br 101
(br 103
(k 6 11 0x85ccc86a1622c6b25cbf3a9351de3f9755642527270acaae1603ea4e7aef848bf86c6c2e94347d254ac3c31891a5ca735853c3d2a1f2755f884a032f25526eb)
(br 85
(k 6 8 0x85ccd271df1b22b2110f4490f42e6224e2a43d1f7ca5447c60a3e7f9988f8937fd444990b46b058e1fca70fe9d87822a5d959fe3713)
(br 73
(k 7 10 0x8fc344e63eff0eb9ec2452d8275c041d71f4a97e1830121280baebe6321275a1642531137153e44f61280bae5e4dc9d18275d7e26182b93e57e751273ae0284830656c712aeb242494ad4a88b5fc6dfe25521236bf8583f97f332a24587d60b1c305fe7cc6cafbae2729)
(k 7 10 0x136599729d1233ae022ce166b21e43d4e85a542756642d364043dc7d2e25c8b1170f1f31b21eafbad4f1322a8086921680a351250c80ccd133e65209119e3e89404a188a9a4f98da9cc61ac8da66bf08b4890b4dc4ceab71d6898a7258b34cc4ec4cf61fca7404c6113455014ba248d8a922b01999fc23e468a87b4b86325dd69d9d89721e85cc515047c953aeb2ce52c9))))
(br 91
(k 7 12 0x4046ba26a708dca6868991f2bcbf0ba569139c847abd827585a4c45489648a77ca763a88798f1f1aca718e454f957a4e522fd130bf94a9c2fe7f0181864a72890da98a2a2728d44ca444e521c48da06bf4486b44e727585a6ca19de182934cc4d94e4a89b36a620ef579ac9544983438589b29c44a62ef81845a168914b4595f6724285cc5152062becec13e626ab)
(br 96
(k 7 10 0x17e6bb3c9591a11e89abc25a2e27a8dae4eabf85a4c254bf44d3e14e6b08d7ca5481a16bf678952bc46b3ca72171349bac49ca742d0245c634990b40c4490f13eeb4e85f27d271346acc49d1b2be1611ab92be0609e57a24b3a3e24c9d29e867f1f244887c7d728d0fe2bc7fab9179cc2e26ab)
(br 86
(k 7 11 0x24ca1a16eb1d70335c27e57c0e528490b64acc1af3f8d84dcfe06ab09892380b253649857c049375cbc11a9b818a775840be52642449ae449be5569506ba7c85abc22d1aa77593914ef92344e94ec94d8c92756608b94c0c59a2a759f2af49875a9c9d1d70b1662ce4a19c9dab87f45d03a1a372905b8dae44989b4ebe55713)
(k 7 11 0x19eb3166558b34989367c0c33e0618e9b1362bd3ac915e9333e5e11b090cf4ebe4c94a97eeb15e6788a9d69335c75b3c24cd767a2aab4bcd614eeb1f293206cf1f23e59e1f4af19d26ab4a8cf2628a9f267a4d7f1b)))))))
(br 86
(br 138
(br 116
(k 5 7 0x16e98c4c3bda612645cdd8622ed30c39bc6d2340c245592228d364f464ca55f0b)
(k 7 12 0x256c342c7cc4c26675cf4a37c84ccd33fcf5321de951d63a8f93e8993e4ff13192a3abb2c95946212ef9ea271b084b5da63e43fa6c95a2729659171de95a272907f4d93135d1649a1213b13949d5863e53b1de89ca46b986848ef44e52755b82267f759a6c70b0bbdfe1de95a3c6b80b0c779a62364e9fc9734e7a93b2d320cb34d3a34cff3b25689ca4698579a69b9ea4e99093758a8c058669c5d932f))
(br 74
(br 133
(k 6 9 0x23ed331c34d6e3cd8e6d196699461fe9b3cc36b2d8f311a66395e31caf4cc8c31d3e34cc71967f468a19d29357b04578f31574363992eb)
(k 7 10 0x6994660b5c40d82af32c3059635d460cb60bfda634c69b04cb75c7c7c93e0d34fb5d821030912e4fc7d96136a334c47dd6cb64a741d55e4f8d35b88da46a334c519a69b6487f8f948e1e43e3e9b1f23fd1f3a91f798d34cbad96a71a679857d0cd30b7a1a3ef39f89b28c8fb4c0d6975b98ef3919822bc26c7f4cb1c69b25d701))
(br 58
(br 116
(k 4 5 0x27ed3304c7091b4d4ec3)
(br 137
(k 7 10 0x2668792e3fd8f312ae13645c2d8e2761f23099b0d3af91398585396d3727596eb075c7d820eb34d3e49b054e13361be41fd8669b044f632eb4ec945b8d39189f13e7fc0432e6657a4d8232d0124dd745)
(br 151
(k 6 9 0x1aec107f7fb2c758c13ada71f1a6246d3246c32d836982d325c34d23a28b6af35a9c639827999606b4991ec1618c711ec332dd701060b4d26132eb658ef29c40cd6c148c6590147bad869d)
(k 7 11 0x1d669cdc4da6f0110161a745ca730b1363ae6e246d33ac34c4d932c39196e5b5385390343c3fccdf211f3343e461a68f75b0d3a27ca70a723da6b9106af26e162bc459453ad5e304cb3ad2e7115e8f91b48c24d83035384fb0465a5caf8096c369d634ceb608eb57c2c40d86658618d769cfc81be6ae2e4cb11e7fb0e6632c29e32c375a74d73d))))
(br 146
(br 78
(k 7 12 0x991863ada6c90c6758c93ada630cf93acfe30c61891b0e067fa64ab3d0eb579a665929305233ad872f059c0caf34c7fbd8818af7ccf6ae3048face1e7583bc7f61be44fbae67130c38c9de24c77b0c5587f3bd86457c8f93ad92a3)
(k 7 10 0xeb69881abccb94cbc608b357c4c32df2325d6206c118665be652a31922bc3c93248d1ad397835e06d3132af9e8d32bc40b04c98989ea5281232779193bdf2931868d1f2c951a9c638f334cc1192eb14b2be46609d6a73c82cd23699d6c90b3698991555f3d15e6088d264c975cbcd632464bad4701))
(k 7 11 0x65b24b71d6c31968fa6632dd69321a7ca9c2049d6186192965be5264351f64a8c2cd3a2ce16e916675889acccb9493f13279c8ceb0af9e869c8c97196eb4693f48c91a27511d329649554e3247594e1d6c32dcb34692f649e4758b72d84fa32ac9e566196eb1a657acd32286b325e2be86eb649ac518f39f835946c30a340932cb0af28e8628d96c9759960345)))))
(br 122
(br 78
(br 76
(br 89
(k 6 9 0xe66ba8ceb272a1c3c5f99674aa47493d484e9959d6485972719648e4a1bc3ea7caf899137fb4c21e5f748d33ad0f558d33ad0f28d830b)
(k 7 12 0x5391e9794723698a312e51c8c85a1ecf65ae432ceb42c5cb4cd62e42a87f3eaacd38990b1a6b924e859a67d51b04918ff99a3687846d0f3fb2e422bd6197869ae41fd7254b2c69a9c34d4ed7a583e9967f060a2b4b3faac3be7aaf29c3fae62632ca70cf2cbbc67a46d751b0c44d1b5591b618899158d921939fd9642c85b04cf5191350d270a38dc2dd6bf))
(br 70
(k 6 8 0xd30d611ed325e4643d9ecb1d61725d1ad961fd233ac32e1ecf51b0c22685ce5461ac75c4d0f28d96146cf12b94bfd130acb2d9f0f1a65195987c2dd2b3)
(k 7 11 0x792fcb915227c85a1ecf5cb2c898bf5483fd133fa1ecb0fe87a26c3186d35cb046587f24da61a699a1f415581feab24e670b5fba41de758eb92ca539618bf069c4ca39cacd9621611f3fa16ab34e2644c55c2d473960851b04bf11785acc1fd0f27a51c2c95a26d360819e170f59aadd281)))
(br 70
(br 81
(k 7 12 0x22616c711b2a259cef9ca47130999ec3d4e45cef3ad2380b0c113138f91b44d23539238088da2496d9c4cbbe16b724a8989cd449c9332d8589f24b1f8089ec3d3923e4c61e489af4b53acc4ec45a5b231d21f67224ecb96c2d6643d86cf)
(k 7 11 0x2e4b32a46197259b4cc7029cdad35c8a734c46d4ea961880b4d66990ab6384cd130eb1b4b91369a9d861a6a733c879a70b59ba45589733d7234c808eb89a1e9731d6621e85ba552cb1a632cef8d8c789863c4cd38f88b44d1b0b389b4d4e24689a5cd38089fba474854ba67ed30b389b1e16b7))
(br 74
(br 96
(k 6 8 0x16e51c2c34d4e22f0b51ba4498cb34d7234dd27507d2be262a5962b301758eb0e6cb22e4fa8e164541f67a519730b0b7acc05a699)
(br 91
(k 7 11 0x499471b18e879238ab2c1af4b49a3e80b4c31c51c7c96ba51229c519a7019185d2a428cd7293241b546990c2117374ed46e98ac4c28d122ce9f9c428ece9f9765245451a255604dd2e8622e26c7112af34cea28651a24519a66d4c88b2bcd34fdd30b)
(k 6 10 0xd317264c6c24685ae4eb33d5e9917e224935c99e22a7599ebf4c91334c759a7251155fc6d92a30a9454d363ba4538bf126ab8a92715649c6d0f28cd307522556c78586743d9ecb)))
(k 7 11 0xe932ccf2cc2fd26678ab30cbf74a84518c910b5f9d59674aa428c80b4c3faa58608ab2cfea912667a8d7e216cf1a6cb5991323674c547797e749470b40475a16cf57a6451865a8d132261fe16e9558ab33c755085f946cb1d55234c69c54cf0ab2bcb39ea263ad7e1071751c2c5192b15e51c2cd3acc0532c1))))
(br 78
(br 138
(k 7 11 0x22677b0c44d3669b2469851bad7e4ac95c4c28ec2ef61a642133d518bf9583ea66271b09985d75afd526489395277b0c89946b3127619277591b28e167fafd32cb1138d865a5465a3f2f21665afc549a7139985faaccb34cc3266949f3133f91387830e26f951b042fcab2cd02253138792b0af9b8c9aeca44cca35f887946815992b57d542bcab90ae2b0cf616e9)
(br 146
(k 7 10 0x1665cbcccb4bc599d6bf12740d6627c4cabd2f9192349c9975a8c2ce1e48c3191a4d9aeb3518b9325a644ca3132bf75c7c40c659fc4cbad7e748e926c9cb0c75a36f915e48c9361a6481a3657b2546cf)
(k 7 10 0x75afc28de674acc9f857a8d9ec90c3236bf4c8cf30c67919265d6bf799d2172749275fb3c5fbad96750d35c9863ad7e25cd343c9f9d62eb0c175d687acc2e85d75afde610f2e59f2f08175afd96236c91d6678b9106cf7c974619c461846c2d667c8b332cc367ce54735)))
(k 0 0 0x0))))))
(br 134
(br 124
(br 98
(br 121
(k 6 11 0x8d9ee3fa1ec335c1757e55bac7b9d63dd0f3ac89478892e9133dce2a514116e9b7b91f33d132fdd6b50715593d4bcf753b4c7b8b32fc45c4d4a2ccbf44dd6c7)
(k 7 11 0xaf14af748cc31926b9eed32566bbac699d661875a9cc326e24c9f1d626af42c6c256af598bf61861cacc9156d769c1c61816ac94dc4c8db0cc61af1355adc2949dabd660f6af15ea504de3759579434bd8e9b11f2958e2961e43ca58daae2621cf743c7f2b2af618ab23e9287f43c53c7e868723e29e873d28631c52a5e728d8a52ae1e236ab3f892a72a557c4dd6ad))
(br 78
(br 123
(k 6 10 0x9147c9c48ab42cd5a28217263a3c95471327251e4ac3146d317e2fc5fc9d1328292ae54626aa72fc8ba6d871b0929fd7e26ca52fe2626ab32fe122154113669c95724b44d9a63fc948dcd586f3)
(k 7 11 0x42bcd090f30fea35c91308149e26ad14aa3558f30529749979bac2e6363cdd6898eb49e4aa35f827e26235ae1226393a8c28e0e14b1379c3c17e8f28e4a4f49ac3de6eb59c7c759462cceb23c75a26a39386ba8da626cd397830d1e4d94ea3061d1ea226cd3a0c4c3254646532bf8dc54618bf12515b5397f3584a8e36132bf11e51c95d630c495355fbac2d4bf8dc248d92f8793575ae5e6cf))
(br 90
(br 123
(k 6 9 0xad2764dd5e4d9731b15a0c69dc6d255196f132561367512ba8a3572192754ee1228e8d3253b1928728e469927589b2c4285288bd451a1d48d295372ba2a6a2124d89b2d90e7522684a264af3)
(k 7 12 0x2b566798ad3cdd61393aaa30965a1c658eb79afc9c85bce43f96f418d8ad136438f352ce6a31314e45cad3cc75a12a7a8939236f332512a3246127479365f94ea38d9257585fc6ceb658a3146659fc92a369b156b789c5479897bcd0e1e6eb5f83f91b1b15b9aaa2f32bc1f4899a88f29ccb46bad46cf))
(br 86
(k 7 11 0x172659d60a5a8c6e2697042d45723ad96a32262a31375946424af1960ea43c3e261d484a1dd63acc32e50979a167aa715e8d8a309193abe2632dd6464b7538a332cc3196eb13d9396e27709296a3133fc54276cb3ceca3cc6193989a36226c71fde75152a4a44d09186af18644d2579996c73a91330c9db2e2af7)
(k 7 11 0x89accb72fc970bf75a26c7151899d62ae363ad130bf75cb44f9230912744d6f1b44a8c24eeb5fa263ad131921fdaed35185196ed39784896e64c4c5789f51afe37150c95f820d5e5b8c95fa8e26272a32dd2b59939117488eb2522e14e4da14eb1b618a32dda650cb70fe44d1f4ecd617f570fe5fd45122cc92afcc2a309b8b81d50b4595b4c43d665f8b703f96e872589b1de6f7)))))
(br 100
(br 98
(br 121
(k 7 8 0x43d1ec31ae3da9c1ee3fd6586ad0f759867a2c8da7e9b6bad4899137b93144d7e22dae46d0f22c2cd16f761843e629b116d767aa49888b1fd861eec35483f9eec352848b5c3691a35c9b56cc43f90e7ba954ed3)
(br 86
(k 7 11 0x979274581abc81843cf297102565453c94548ceaaf89a6c458971e44bc4d365293b11748d3ba2a1c8128a7957acc4587f22cf743891a367b8ff594e83fd643aa941d54b4557b0c3583fced173c95711a234f225ceb458983fd644bceb45579230eb2f28a3fc5d860da07f9dd5cf33124697a2e1fe77596b89722c9d9fc459b41b52f1309da5c8b97bdd4ad3)
(k 7 11 0x1415395e6bb4c43b0c0919dabd6640c972bd862a4b310eaf699ec45d075784ed5f0759887a74a592b83abc5797f1b61806b53bd4d710eafa5c1c9dc6da68f1864d843d373b57923126618a1c4cbf4d9d447d0b4d9673b488d724c2347589a6d6ab7)))
(br 90
(br 101
(k 7 12 0x247014543fc7ccf8489ac253aa30a3808566268b1359ec254e44d3a28d9f0f093849014588f454899d243a5d3a21ca367c9c8fa164ec899d62a28cb967c6c22a28d9f3ba287d42446bd456ae67a2b4a1a16759883a9c4e9a08b34266af7)
(br 81
(k 7 11 0x7157a2457916a725e919ef031150e97bd06be283013de2e11557a249d3de7713044a2ad73186bc567608f1fdaf158bc6c26af75991b48c3fa5f0147daef313659a2e799070812266b1757c2c4ee062cc91c24d77981c52547a94af24e11aa722484ab2719ab5e36272a50e29cabe16cf)
(k 7 11 0x44d4e6badc5b99e1d256c5e16931459796e2dcad8587512342d153aabc4691242c639aceab789857c2dd29b20e15f430af89a4cf75689ac541131757c2c9aa16f774acc405662cd9e25cc70d64d50ecf3dd7212f48cd70110ecf3de1227aa0bdc45adc7b92645b1e2609b8dc7c4860626cb79fc045487b1171b9ab3daef3)))
(br 82
(br 133
(k 7 12 0xaf226c71ee132935fc6c69c1c358bf4485fa74891fca215f3b4c45797f1b0c23fab43fce62e47caf2fc1b57e7f4c93146c59ce59ea3027676bf33d4645c59ceda62649ac5ccf57ba446d3917f2d17e59859b1ca367c86764b6262fcd316647a261ed7ec719e44a8e62f3)
(br 105
(k 7 9 0x7122ead11e45d472515a898d744d471b24210f4b51c1c90923a2a6ae911e226971fd5a485e61d5d21fc1fe971728af30ff3b51c7c9d84ae2e514ea23e772f5693b11753a26c322eb37491f1455ccade6f7)
(br 121
(k 7 9 0x1fc9728c3f9524592e4d54611e6b4d4a917e7f63c044d97e4bd214b98e26d3551822d664dc84a3236bf54b3c539661869d0fe1c4d64ecf6c7a185fcec458bf9dcb426a2641cc5522fc45acc56e2e8db0e6af7)
(k 7 11 0xc725e2bd5a20cc72fdee67c0c678f7568e91ee3a59f432027b99f2757952b309b49d3249e4a8384cafd138d9350ff27748458fe578a949d332f15e4ec96022b489ba44d54e2657f1b7bb0c276268d923137131522a48b4da6b1b8a89dd152d1328ba772f13b27607258088bc4c2a6273b05c9fd7f1b7b835cec9b22c2fc8d2a4a29c6770301d9369a9fd255fc6d9ea3))))
(br 86
(br 138
(k 6 9 0x14528a752368584bda7455792346d8646c51b4dae46c5d1164b90b6392f46d5e12f4dd15a67589d0444e829d82bd366189b6584d9d5a72fa289da5f1342e6365)
(k 7 12 0xd742c13649b4e3e22634cf332e5e9dd95ee34c69bcc1372f819a64bd9647d2f79a5c15f2b47cd6b380d14518d34e8af34d2f28e03250c33cc97b4c9748e7a1f45790b6392f44da6b9a08579a684c064a42c61bde6215e69c8c12e9b69c7c1972f282938d395ab7134bc0432cd34bbde8a75))
(br 78
(k 7 10 0x991323fb2c51a72455321eccb24443d9651c264aa711e35c45552c34c90949d0733d9613b929366bb3c9aa1642d354dc5546bf115698cf1368593b69ba4f60fec310e3ab4d1e07d54a4ec34c826d2284c5434e2a67c9441ccf9ca4b3551abca089330d3d217414ca7221ef321667a3c67b2c83a8e6a4fc51c8c6594632ca369c7c43de625f2765b3e4ab9)
(k 6 10 0x166678751363fa6616af065afcea0973ab2deea92468d9236984b98eb30b389a36a31d23a4ea9db4e3e34cc71328ba8e1614ec31a6b710653a8c4d53b4bb2c43d964d5d2b37b88592765a8d9e8d))))))
(br 154
(br 82
(br 116
(k 7 11 0x9142cf3083858cf42cf779a8c29da62bc9128e1615124a16af0f324a8d9e24e4f9230b145249222462e1c4a967cacf37bacc0fe910fed78b846dae5b3a88d9d456e2e8dbcdee1af1b3cc2be5679d144ad371d4d78d9fc6ba8d9ec323603fb5d471b8a9ee14659bdde654459c9e16b5)
(br 81
(k 7 11 0x4493aeb17f1b27259972d3084bacd38389f1865fb5e37151665f8bf0e307167392369cae53e565154e5070b2162fe36f721647c5ca132575c044d966424a98089cc2c5fc6d3e2330b2fd063ac9b8e22a6b31b6bb3c6b9665f89d13ad35c8b313a69a36b91d6bf8589d2248c859d955b849942a49b42d665fd5d9e22c8fa5f392a4b924709808c323e85a369da4abf2cdeef3)
(br 121
(k 7 12 0x63c050b18a84863c2c31ce2c515143ce2cf548cf19f0f19ec734d735916a2e41ad16b567853b15a623687b3d01618426028f63cbc47ca73f85d0a2a7eb98f9198592b80a145ca132575875c044b50b0b63afc6996a2122567b54a3d8e2132513a5497454a3284a157e21434aa40d75b8bc256626ca71434dc3c1aeb64dc5c0fea7adc6d86f7)
(k 6 9 0x1011a72f1d6bf3dc629152566bb3d8621e13d1753b0dee30c3ad3ab913b251d61527b9d4cf61a157f1b10f5988cabe1642da642cc57589cc2e9643c62b4e5e4ad0b1871b0832e4ba928b942bad7f07))))
(br 70
(br 90
(k 7 11 0x1ae8532cf3053c25e72f10b216eb8389735c9cbac3ae0267c25e665a1c2cde665bdc33c7b1522c90f34a9dd604e9c53e2cde6cf40479a9e1240475a36cf1d615191c25e633e36a76ba8c848798a38da9daee9)
(k 7 13 0x196a9065bdd52196a9079996eb43a9c29de665bdc29dd63d51235d9ea34eb0c28e0e3dd96245d243ceb10f759e73d0f565887c25e6f71d66b8879e5ea3ac6bbce12a34eacc428973acd3839963ac7f10a27ccf1fceb43d960d6eb43de73d1e61a67f65a1c2367f43d8611b679fc976591f69cbd3ab91861a47923da61e68708f699e679758d30d343c1c6b89d1e5d6f3558245d7071ee75bcd66c5))
(br 90
(k 7 12 0x1e6eb35c55853bacd7518d77999759075bcccb43880c2c29d9e404cf79b5ca891f80912eb51ce451833d3e137319155455938b3daea38d8872fc6ba0215b538acc6daecf38a8dd63ac3597e48d47013dc7b9d628e4607151b5cbf8db3de6404f724e28dd62fd014f4e6404f343b3d9709)
(br 98
(k 6 10 0x5fb0ceb538d330ceb33c2fd868f579571b0d75596661848acc87b0d5e4e453a4455b5da607143abc2750ea72ac4eafdd707075a143caada62fcb3244d73ad3af3)
(k 7 10 0x106a30cf61a1453a0e1ee75a9de61ea45cf333e12a75187590f425eef3272929e62730b3ccd767a8d6610992bac799073cdd6851ae799068087589b136a779c250a11b679d70992a8d7e3d467c244653eeb2121e7096791975afc29e1e3f8eb5f9191e64be1f0967b0d969d)))))
(br 160
(br 82
(br 116
(k 6 9 0x2d636ab2464e8d78da8c35d12d312b5988997f3b11759cad0616f1313b5bb4d3e2dcd3113549a6c33abdc8fa422ccb59585acadea3dcd32be270b)
(br 92
(k 7 12 0x12324a9c98e2761f1303fd454644c4ea8e4a28e0e18e752b686eb1d625cab126eb8989f13ad751c6c44c519d6935687f2429728daed3089d0d8e9285490343d3ac39784d9532d2754648c5fc0d135bc045198e1fc96a8d5a34c90a3ea39c89d17e90bac56b4e0e28cbf8dc2c81875698b330c899869b42d3220287a6c69cec4fc2d464ec89a7c40cd39da0c699d56e1d49f24c4fa8c3ab0e36f7)
(br 76
(k 7 11 0x2cc2fd862fdd643ceb89c0446d86f715659c2c91a3640cb3236c37b8b72fc5b96646d7e9120e176906f7595e7b8f761913166f75b880c0cf720246e16eb049c6e16af5fd4c31e268d8bf7585fa5f0321e63c4c5fbae0231e162cc8db0dee7716e2fe1642c21f1380a1644d0b7badc89a02859eebf4189d13a87c05aea3)
(br 84
(k 7 9 0x899a715106f7277011032267620d1f405563dc3dd8635da72f3aadc6191f908c37b91f5183acdd7e4ecab1d6262fd1328c6995651c7cc56bc6c9091547c55c2d0e46d0342ceb5f89313e41c2c4f9ae41c554707)
(br 68
(k 7 10 0x34c87a3e5fbac6b9ee628f76192509f4da157f1b156598c542d5e245a634e5e1a67521c458e2ab908c542d7f0708b8998e35da640cb334e7631c7bc0c63b0c90a267bb4cea174bf1a64055f1355adc21f1335e369790f3dd01928b734c6996e710b78da7c46e3ed72162de5e83bc8eb16e3fc4c545d62ccb789855c4da71f2269dbdc90a3e8b8b32d50e55c2e72a3)
(k 5 7 0x28c8b8ad0fea34392144ceb0b1861d56ef71ee47d5625eb780848c1c55add8a69))))))
(k 7 10 0x61996f723e8a889accc332dee9b11332e2a11259a2b1321ecb7badc5996e1f43ea0c9f5192b1d47d57c2c4b8b9758eb4f54e18e579d61648c75c94438b38988715257c4dd745808af30ceb0a9879d66395e30cb78dc4e2aad07bae64a1d6b93a8ab7a82e9133aae45c9867a85cc7dd7433f8759aeb30ba91b0c5f9f5523dc489663aabc1f57eeb0eb2eaca3aae45f96665bd6169d))
(br 98
(k 6 8 0xd61d685a450e42d1b3cdeead1ae48838a460e2acc75b87bb4cc7799a46b87127c38b5e0e0b39d9c5e6a9)
(br 128
(k 7 11 0x256ad18651c5c1fcb79d94395bcc639462dc9981917264cf6194379cbc2e56e12e63cfcf722c7b86b9fadcb979813b2361cbc4ee864fe165bbcd33210eb519e65ba4e3ccb7979133dcc31d661b1c21442a5d36f30854badc42d3a7ba8d7212e75859c9d5e6b0af59a1c8192f618c72dde6f716e4288b3dcda216b34ea8d3339)
(br 103
(br 121
(k 7 11 0x59aa517474ec9d9168cd145ca868ca166128626c5f93659cec8b5488fa7f214b61626c9325c4c8e2a331c749328b8cd94879ee619725f887256c34b8bf10630acd46246b34ad8e4ad395ad444fdae2ce764ed7251d3f1673b42c9dd0d322a42fcb354a16999684bd729b1730b9c822dd73711630e1f2f10f28d665fcee329d)
(k 6 9 0xa72cc42c1c4d966a3246e90bf28e362cca3838b374a7c3a55e2fd464bc9090b5188ccee064ad1987c1c85ba53a8312b9788b28caf08b28e77038392b48dd212e4bd3ac30e29ba8e36d7))
(br 123
(br 121
(k 7 12 0xd69108cb1ce24b0711263fc4d8e7706b36ae4428b74b91f5188722c34a158e5a8b30e289b1cbf05f42ae52623eb731c89a6ec32fcfe2566d186972d54f512629784ccc463ce6a22fcb713b8f8bf95d468a2ccbf25ca90d63f9661fd7ec71865b97e91b293408b9baccbf0a797a6ec38c91942c4ba6c4dd2f4eecad35c98417d664ed7e4e52d13653cbd869d)
(k 6 9 0xad1a68718699119569d217e5ba0cad4cc2c89a062e48797f131454b463ce6275b5184bd5ab92dda73b09da173951861ce5d2122c38d85998669d1426d86598d35c9855b17))
(br 133
(k 7 11 0x1d657a660e74d942fd329d1395b85fbac2e50ed310e90946af839d20a35fc1c5fba53a831074e8e94385fc6c27547073a62e9f0af538e914669ae4fe0d351ae4c2ad16a27e96bac8b59898a5a8f6385c92d89b1d7e34d4e242b7226c725abf3f85191975acc4b49dc65d6bf1465f8a369ae53af3)
(k 6 8 0x34c759a717051d45d68d9a6f30f346ceb5a8f32e52e2dc4bd5a79ae5a6a70f328dae698eb3cca320e28d2179b4d72146eb13b75bcd7e21f070a387bcd669d))))))))))
(br 122
(br 100
(br 150
(br 82
(k 7 12 0x80c4c31ceb80a272509dbdc2ce770133e124ed234be2a8b869a768b9ae2633e16a313b898af0a38b932bf85c6c5790b598972bd3361862acc9718a85abdd6172992268aa1da622e9dc5417e6b9dc041ad3246c55d5e6b8bc2c2766b85b3d4707)
(br 70
(k 7 10 0x12ecb0eb808c767a6ca90a3808a7c4dee34ca385884a0e12635b1e269708989a1691a0ea3948a33dc51c042447f699470b4cadc24b1f33c28e72f784a2e34ceb0cb67a8e0e1d25bb144fbdc495465bc7e26244eb31c27c8f448d60e6cb67a8e16b3)
(br 98
(k 5 7 0x3a4b70fe44d0775875c1c67c2c22c4d22af0bf85a261de0ea9)
(br 74
(k 6 8 0x19685b3c5199649aa46399647da61ac42cd68fa2546b9196455010d6498ff07698f71471f18e9318e454abc04f7519ae261ac47d47291a651a6616b7)
(br 62
(k 5 8 0x69c4d0b1a7072267ba1641d9e1ef13083a4cd33fc2d32af10b41d96a9)
(br 46
(k 7 11 0xc706b1fd3263adc099a0a52891ada633d8eb30fe106699fe162cdee42d9eaf2028a8cb19e6b8382bcd689898358fe9933e160d64551342d66f722a7f11342e8294a248aa16cfa987f26c3f8bf8dc2e2ea3)
(k 7 12 0x46d2342d4669adc5b9a685acc1ad1b42d46639d6af0af498cf3dd2e4050b4d8b347c7ba0247e166b51ae48aa0e59aa48587ba16a32021ae2685a656e22e85a4ccf0f75ba1669a65661d74112729236f722f0b33c35a655e44ca3236f712f7b946cb0c3518a3659fd524511f146cf83859bdcbf0eb41e7641e2e1ad9ea3858cb41e0335)))))))
(br 158
(br 90
(k 7 11 0x955b9d215e4588d4bade269b11b4d95e67bac14f0f42dd2b30ee4d9ae5990b44d67948f721e8fbac495662ccafa9c4c26cd79da531b318f73ac59c4d0e1094788d6bbac57c2d9ea30eb848a1c3d131ee53bfc8090f53c8cc64bc9722a85a248585d8a9fc426b6988a38abde7622cf742c7fc6c2e8fb099489329cf70f72ec54a99df0943893c244b94e48d3b51c3c4246951c2d9ecb)
(br 81
(k 7 11 0x45475a5e91c3c8f87326d3267a530b1ee3de268791348e021121ad669985a2a21e9b13657c2d9f534d444c8f47da6454eb5f93b246b91129b236d75b90b67a5489891a9e1e46d132630b21680c8d6e0eb928cf9d8f791c3c809ee53c4c9489b4c94367c2d668d)
(br 84
(k 6 9 0x22ac334c69a2685adc34cfa468955b8eb126d330c39986bf0fe498ea9b4290b44c85cc44d8db154cc6c2cd0a264da14e7bc3c59c2d134683fbdcfacb)
(k 7 10 0x44c36c6d1ac32e4898f787895a470f74acc26c7bacd0a43d2346d132151a30c8ab2d1b44cdab7236628eb404a75c885035a650a3dca742d1acb216e959842ce69911b42cfe264da8d17246dae955bb4c0fe2cc9b87a648590b3f8b312f67a6e1e759750a04989a1e85a64faaf))))
(br 70
(br 182
(k 7 11 0x4e41470133e463a62f3506b28ab38987bc4c166a385a26b7a190b16e34cc728cff59c4e72254758a72cda71311e3f93b67a8e0e45c99c4c7b8b3698cf51c2dd32922628c83a26d353832d47070e9599470f678d31334ed4b83a1e8ba8e0325)
(k 7 10 0x75c7d130d38fa3685a2f310cb41c4fd6ae985863adcb328c74ad62645c5b996598cb75c4e8b290e218a67cbc67a8c65bdd0a236a342dd3351132cca311b519a6a79488da8ceb27ea5a8ad38f8cb3ad9e1d6a30b3a5b4e0325))
(k 6 10 0x538b332dee3a58b0f1d228d330b40428d0b9cc2419f2f51869cbd3246d0b74c541530f6590b748c33fc5fc2c85c26367d))))
(br 148
(br 70
(br 91
(k 6 10 0x41c74c2c838f746d3d89d1ca1a12838b531ca325c96a4626244b531ca385ce41a71b7fb5c939134b8cb2cdee484f7272abc4c956990725cb33bd4701)
(br 89
(k 6 9 0x12323f0129e1f59e53cd70b44c48d2b7b8f78991f22e8fc051351c9419ea7ce5467b87ba446f122639eeff89b2c4851644c9169901485137590135c40616cf51c1c34e0e2446f1eeff8989fa4616e9)
(k 7 12 0x89ba4cb2a422685698d78d883b4dd211310e89ccceb4e92144da70718e33c95c1d3ae955b14428e94b8eb41c4c9d44cc048ba36d74e94645c4bc4c4b8874e835e66cf51c1c41e2674bfd5641c53cac29e467fa6552c313646d077591b07f3fe2707216898ff46e0ee95584790b67c047588b495078db5d461aca33a433a2683a172b11b22ca71d69d3de263a4f733e1691139494594e9167bc0596b5)))
(br 76
(br 78
(k 6 10 0x1de5495623cef338a92ad061566b44cf714348e273d3a851c1d1b6bb0c555478a99e2aca3b2d1b2bc30e369fa2c48a026ba8e0e17489b2dd6bf0cb939a63acd355869c1daeb3)
(k 7 10 0x46ca30a334e0246daeb70ea809aeaf0bf61a022dc5b95f5b0f75b95f23106958f734caf80ace26083519a6b708351acc3aabe16851010ba912a57e2fd5e19e32d269120e85a0c1a65d83c05661064883fb4e025d5b848d075bc042de0ed74acb45187f196f75483f9eea9093489aea35f89325ca91ee67a8d6642c85a2644d6667a450135c1d62685cf55e7d))
(br 58
(k 6 9 0xb721644e36af15e5ba545b8c32dda62dd5ea11965baa43a4cb1332ab1b55c1ceb5f84d94e5f91f1b0da1567121642152bf75c1c7b8ef2a666454fe75b2d869d)
(br 78
(k 7 11 0x30c3ad5e16a84c4d56599333ad8607399aacc30e661bac855fc1c8087f6b8d70d755c1c92baccf5f90b59891a0e1df2350e4b0124683a36d761a8c28ccf3ad7e41ceb0a385b3d6a216cf0cf2fe66699558dc1d563fc7bb3d66cb03f99f574cd561fc91578cb0beb3d4641c2d7e19e9128cab35d66e9)
(k 6 11 0x839d2af2dd222ac74abc639220d71342c51c1e02b74acb495889a8cfa067aaceb57c2c4e56f13628af089a16af246a334e0228daeb74a889a172b0b7898cb85c048db5d6b3d)))))
(br 154
(br 70
(br 116
(k 5 9 0xf733d862b619e9127def2359c246180f55648b4d8b071670b)
(br 101
(k 6 8 0x10f10f4eaac24ea385839a8ca1a56f71567987acc202a321630e1e59bdd0aa910f678d325cb31593cc3e024f616b9)
(k 7 10 0x8790f75b0cb30b92ce12d31eec71a65589707547b4d7235cc50f2879aea73dd871b1a60d33ae72795585492eab0ab8f8ab202eb47b4d7211655a1c29d8a43e02eb6188fb4ca5a430f296314a5a430142bad670721612367a0ed713d539ee13ad767c3c918ab33e0e2accf879074962f0161892b3c3dceb92c3c21e67c264b010eb4ee0267c1c9cc2d66a3)))
(br 82
(br 78
(k 7 10 0x21eb918675c2461a427b9095fc6c6995611775b0e5e2aca92e6421871b0835cbad7f071ee5f820d7eeb30cd35c85fbacc384b046993985877c3d0161847b3c80b0c42d1b4fa0246d22bf2ce124cc8713e878c380c5d72a3)
(k 6 12 0x87a16a3212c1216e90a1967397b83ae731f8094347e1612a4e5015197f0b6085fc5cab8d8448b35cbac59956d31a6559465c9665fc2c2bd66618b97593b23eab51c049cb145790b51b3e0f2d))
(br 78
(k 7 11 0x1672b96c1cc120e65865c3d070f787ace4a0ab28e670742d0f60d241ef0f6083de1eb3658ab2cc47d0f55a1d2f8385999f0f10e55859b2d9e33d870711f609670b51ce43acb321e75b0e0e3ac48e0241d2333daec3035d5b91ce52567acd461d6bf0f76790b24e92b3cf787acd962fc87b0c6597e4190f3eb3cd711b43d9642dde5faac7bacc358eb43d6646ceb6ba9d8309)
(k 6 10 0x10930419ea35f982953144f8eb33cab23683abc678a385a12c13a52a3a58b2d0cb84907284a39c88da16ab2bdd22bc32dd2ab10f44a8d827d))))
(br 160
(br 82
(br 150
(k 7 10 0x132146eb8fc045c98295831d6e56d3b51bdc245571f9c84c82acff679ca8c264ab5198eb780c4c5191f7585cbacfe455015b9de1af151665cc7da62253962c1c31d564c92b608ab0ab6995e51a2448a02991deb98385b8af47d46990fe60a1c8f91f89aae730b)
(k 7 11 0x5196e7487badc4498ae98990f21ee98586ba8d2f8ad7461862aacb330c43b4e0e35c8baccc351883c843dd8669c9572242c315643d017591343d01619fd2742c47e0e928838ab4d322cc51d66315571334c69c95d29d))
(br 78
(k 7 14 0x6bb0c87b2cbf2bc83a1e75aac558a5c4d0f619331830f6591343c65c05d67f1d607d89b055624b1511f55c4d015990f45597271255982e4c12cdee8fce42ae43471666085c9fd9697cac65c06264b45cc7c47d464b6270183883304cb24a83ace2ad320e49d2365a2a41c83982659765b0b)
(br 62
(k 6 9 0xfe8343cd71ee858938aafc1df0142d4644da634cef10f9ec2c41a1f1560aac20e5f8592f1a677c1e2a34cef80abc89a2a34d1332dee45444cb53d85893a16a319683b4e02b3)
(k 7 15 0x1556ed32468aabc85a2ac10b342e566b86ba9e1e8084b9a6a721eb7286af3a92b09b2dcb37bc3d151668ac2d012ea14518f74050b5791522af74050b5991342d6e09f44bdc5f96e57966609073f92b9e8af4e5130b4541aca35b849baca359c04ba20c9f35c2dda7014acb42ac44a7ab321e8a89b85adcce4883ad0751afc175235192541da6b90d32ea7ab380885a1ec1202d3574ea6d))))
(k 7 11 0x226304b78fd7410b4cc8edb011d247c53bdccf2369c90f74c2ebb310999c8cf12fb2bdc519329d87830cb33bd3a992de025b499a3e33d722fcc32acb315659a0c549a6d74ca760f212462de3e13f1f3dc60b162630cbf35c599d669c7c518fe77b3c3ad821dd52c5838ab33c6926459c1c2cd33392721469954459a760e8320e8d8c143851afc758b951c1c51b062e14707146c167a7e172d)))))
(br 98
(br 124
(br 158
(k 7 12 0x15e6992335cc975c550311343d86ac8b330cab3e91310f4e626ab206d72469790f10e55c4e72eb4b90f30d03206a5929ab81f527299c89b97c4c92bad5ead13661887a6e261264593655c4d5eb721e91a066b8af12610242a7d5e43accd30ad40926579574e4faab898d714e599570f03a8baaf4993955c4dd6c118614ec1275ae305d614ec1878eb10f619565527243cf7569f43fa1e7b8ab75b0626f3)
(br 138
(k 6 10 0x6bc944f8ab609f4618eb5285fb0ca527cc98d8ab0fb1335c43d56a560a749284fc6e2630dee97830dee4dc46d373b4a6276d0c38da5e7d2e8b33ac7bc5cab0811b64a97a1d4aad)
(br 146
(br 86
(k 7 12 0x2adaf0745c2bdd72f11b4cc9693856e82a3c6c22c4f9fc9351e834b08124e5240cc73ac963ad1b39b689b2cc2ac8b43936c7988ab2668b08323f3955b04574ea43abd4b130a52dc43c4d36226c7798ff44c52c5d6627586f7)
(k 7 13 0x5fa8481a2644de6b50c19b95679879c4d0ea5182698759af171af07a58eb34e5e45c69a6cff7b8ab1eeb30f779b1c5590ad314a5b85290f39559666b8b34fb06268d0619575b4cccf958ab6b941799feae86b9d74b2068dafcf72969c982186f73ade713b68bf2268709cc4cce6baac93a3675a3e23def171ee5f8bf44c5fbdcb63f92f3de6644cbf75bcd4a9d))
(k 6 8 0xab9593f1b1862acb36089d47de70f0c32acb58d83890eab2cc6bb4d1a1fe6b9867d1564cd0f79a953b07))))
(br 100
(br 150
(br 131
(k 6 9 0x226257036b95e9312e1233b33d5eb311b54847cad1b4b95ec30f644cd75689723c3baa447ab58644d6657b4c4789d5f92f10ec35688f97e47a44975989da1d5eeb)
(k 7 10 0x34cc30b35696e13e57acdd22dcbf79c4c698a57585995e2be5f1356857c4d6e3ac75c4de70108ba5caf7485faa4b37992f3a4f713b4a56675c4d5a3bd132bd6f0317e57875b4c898a59d9d6af569135b89b17ea507b5fc4c598a55fbade70b))
(br 158
(k 7 12 0x5b9e7130d315aeb928af3dc92b4e2609f69cec618c334e63298dbfc10225cfb29252a7568af23e975b9e62d492ab4cf09b928ad89abdd650c89adc7fa26578ad75c9457ba44dbcd6623cb73cc0db2b13a4d9171394ab5870f0d37f91b43d367582af1394ab434d5b2ce5267ba55f0b)
(br 138
(k 6 12 0x2dc61ba410f3fd4a8f928215265fbac3ad5e52b4c2e8bf42b0e0e126af137131215794ad374a743ac359024990f0746e267b8a2a148174854cc45987f4dca4ba22ed32bd4aad)
(br 146
(k 7 12 0x2cc799d61e70f46c5bc0c97bad361d73f22d66b522e40513227075390759b4c75875c3d07578c326ceb28aaf3c8759033ad4aaf20ed39789b3ac43acc45b4c948b341ea624dd62cc49bae8a21c459d54aaf89ab441c7b33e0641c99c0d0f619076b85fb0c83b4dfe1036187b24d5e2bca769c1e262b45054789abcbf75841d5e7b21e83a3d223a41872f1fe83afdd68f09dccc81a26eb5fbcd4a9d)
(k 6 8 0x1e62bdd30b14a59c04599862fdd62ccc33ad5e21699c85a7070e91d2d353875c1d6635c74acd6a8d07d428529d701798d32428da1ec30af42bae0e9d)))))
(br 82
(br 154
(br 116
(k 4 7 0xff41c7998233d166995f0b0d3489828d)
(k 7 11 0x34c30e1e3fcf71d70f8ca748c91a4e8bf85a1e7bc6c1dccf5491a2bcd31c46b8e2a946443ce65a30c2e9210e6bf38aa43ad1f194ec1c2a431e16bf55854c044b52a2bccf97c640f73320c27602738cafdd635c08f9dd66570b2726bc1c8cbdda6c123e2761e2746998254a732d8392d13a96aa6023dc2fdd687d749c92f2fd832d11b266d343ceb978eb5f94f7ba7632f3))
(k 7 12 0x54bcc35d2b1ac2568324de6bf44d83030e29c95a5b895a27574e58213e6797e60cdc23c9f33cbf9dcad1f1d663c4de70b15a38889aacd33ad8223c7b1e6558ee7112645956c154867a44d727c69bcc489c424d7e89b04d3070ff41c33a1e2adfee94e8495074ea246ba0e2ad82a98a82ad830b2162fc951c455b060f590b78589d9567122644dd73983a242ac731ec59986778384193f0b60aa65b41))
(br 148
(br 70
(br 150
(k 6 9 0x1af0720e89bcce91013ce26c111322691839137991374acc41d866b92e44d8e18e8735d8241c8720e59883b4cc791c4c598c383ba522ad1ae22683ba522b7)
(br 158
(k 7 12 0x15a74a5ceb05aaae56568b56bc6cd309b8d9166989fbcdd70b1660b5749672b2b5fe2d5133fd3615b131ac539a6e961859b04f3758f32dcad3047993689ad5af0309b2acc38d8b37483ad4e8b1ae75a067991b89aac2dce934a6c74889a2de6b35a889bcce94e821e26ab2cd830f)
(k 7 12 0x50cff55966c105594e59c0696f30a77592a3ad0f90c1c5396a85860aacb37fba4609a640c6b98675c3e9640c7fb4c8393ac33ae5e1670f0b3958b316a4e982ab87bfdd231cd3304eb16a41cb33ad162b5a660d14609d21830f3cd1331156215660eb338eb45aacb35a982690c7136d35691b34ceb5388b5b8a39fed359a462725)))
(br 58
(k 7 11 0x156c1156f30b74a9033fe6e2ad0f2518630d0e20e60a1d3189ab4296af899d669875aac54b0c7495a2dcc6361d630626305e6ab15256b0e1e1d29f8e969861c8d5b450c1578a9618e9304f3559f47495a182569e6ab30c5392ab72dcc60644cff0ef8d982af0938d9e6eb16a2d4c155887a26b55bcc6173d)
(br 86
(k 7 13 0x11b0d34d95e619af0315f0b20e5b9e641c9ebfda661cbc79a1642cf355887c1c9192b83abd86870af618c12755615f034991b0b32ac59a6edb0f26303a9849c0c9624c26eda5d8a8c70af9c8af91a0f6596855966b53041fd3661b4c0f73955d435994391abe7b1318657a167fa1e44c6195f07968579762ae9)
(br 158
(k 7 11 0xb31b1d283236d71d213ac32bceb3389b3ad0614ec11825aaddae13a5ab5ceb79c0c3a6563ae7211f5597e67bade70b0875a9d2608ab0ce75abcba2d474abc55b04fa3043fd56e91135591361bcd3b0f)
(br 150
(k 6 8 0x11322675c1c3ad7e31e26f3226e90c74dadc3a58617ef312a5fc1dd63ce26ab0ef74a2644e161669133e0e216819d667c1e02af)
(k 7 10 0x2ac609d2af17eb52362bc57982ab838af74c5440d0f44c2848f5a9764a2bc5abcc4b95ee90cf57956c13ed7423f0f405e60c33aeb287236999d6bf838f30eb79afc7fba48790328f0fa98eb40c3cc6755c3c97131662bcf691928c12267591330ceb8788997f6d6b9230724e89ba62a9d))))))
(br 154
(br 70
(k 7 12 0x599d70f1ae09eb0e1eeb3fd4e21e972d5571b1561018faac87acdd66bb04619d614eeb8c9198587b8f3391d71980bcc2adae0f269a9c9989734e42ab6188cab24052eb3125a5a42404d7acaac484489e672a775c1c34d56858639eeb32561d49f304b58daadfee9)
(k 7 9 0xc30ab8d9d2ff15e609d279c2c1d71b579830f10b4044e5230720ee957cb44655e5a833e5aaf838ab2d5e610b49abcab608ff0c334c918384919e9185abdd27d272aca3235c7fa1eeb608b33fcd7133acb0c8cbae0e18675c3c6b9d707083b5d279cc04679076b8a733c2eafd0f75c65e69d))
(k 0 0 0x0))))))
(br 138
(br 86
(br 124
(br 101
(k 5 9 0x489d6a71fe465d61549189d94244a34989112b44ea277a1c75a64fe5d0639d71f84a32425de75)
(k 7 14 0x1872b0ba21c7f6185d295462955614b1949d2713095bdd663bc6bc9c99a473d28c59bdd860b2af31cab0fe49857b0cab4ea8455c7c57b5c9483de329399d3a14b2749acc35d0e558a2245266489d1fc932e89352a8e264dd3d1ff1907fa4c7f488a3226519fd4b2775c94638c92954603ab24934da32af226c775cbc5598614f3747c8494aef518c31865584d9d66ea147e271b))
(br 100
(br 82
(k 5 8 0xc314623cd76196727061a272f6387f51a6c74c2c28d138da5e262f774933126eb1327f28e0ed3)
(br 178
(k 6 10 0x4cd5789ca48f8d730e0e4ccc754e263a50722644e4a52e0e30caf74d4eda551678991f9784d9a71374d143dcd39d8a949c53b4c9b137671ef5389897a0e7f75a1731)
(k 7 13 0x20c98a148709d87859abceb1d6d39e89d898cb21e9b085378d749b4d47250930f2a798a3e4f51328daf1b1063ad26438c321cd751c1c5b9a64d8af85ba430c4c90ecb1d68bb4e620d3579ae9d14626c51b5da6659fe525d1eea091f3a49795eeb113979d2c31fe979d2d321e7f8ff47dd67b8ff1feeb69b2e8a3ac4d9d6cb25e32e267b98ec398892a0e89ca61275)))
(br 148
(br 58
(k 6 11 0x217135ba6c74884b043bcffab96ec710b3ead626ab15e1aeb784b4c499ee2ac93898932547fa1f13126f74d889a5e77a4cff43b2c918879788b0fa9d21e2634dd244c45cddeec3)
(k 7 11 0x44d365bbdc34c77a8d86a72365a92b0e957c4dee93035dff2f41da6147073a6161aeb515e5aa4c4d95e2cd22b7898ff44c74c8c91a26f761d94848ff4244dc4cfe2bc69b5c8991357ad47b84d8b65ac4d5eb3498b31a67f074c4d0957a4d6e5d1860cb97975fe46d2b7b83dd665bc4c1a67f2ebfc44deec31a883abc979d232deec30cb7b85d3fc4ea632c65bbc77c4e4e99))
(k 6 11 0x6588dc7c93c05250eb6596707a58d320e31cd377b0c3fc4d9a6ebb3869bfdde93b2e5e18625cd3659f5319e97b34cef4c48fa6e85adc4bcfec70d39895349d2249d0b2ced33eb2c2453a49ace2699))))
(br 78
(br 100
(br 116
(k 5 8 0x48b2c658a585afc09bc5d473b44e164ed1324251c1da6af)
(k 7 11 0x9b47c69c4c20289afdd64ad13619a6991ee1f284a8e3e1ae85266271b16a212bf428914cb2c5790932c419355184ca8d7eeb3f81cd7eeb186cb548a313b51abc2764ca8d7eeb858484eb28edaaf1464790a1aca34ca95a70714b08f57c245197ea5758cb938919868f122246638494aa31095ab2d360a3a96eb8391e51abc51a0e7f8ff61a95a725))
(br 124
(k 7 11 0xa525689a65d6bf1661d6bf12347b0c51a4e4eda649dd6b3a38529222fdd6b3052c9d661665517ea575927296eb61a3e5613e679135f877c4d2361a8daf250ef519374ac95c4d8630c49986991478c9de464ef0fb134fa8d7f1b0932acfa1f5fe0bf8da269f84844e56ab146d3528a31133fcac1f62695c3d860ef1fe26c312f99b4c9192921e2644d233e93b52a8daec1)
(br 82
(k 7 9 0x46477a56146bf8f9af1b0eb5f838b5d461d6bf186cf5488d94635dd6bf8ca13070ab30c5fccd0f2766ba8e3230c7d84b04899138da4a1467f42cd3839070d743e26c1548d328c83a26c31869392742d46bf0a383acd3341)
(br 76
(k 6 10 0x3fe4a83acc83a26c30cb808b38eb47197011970f89a0e7d2447b8eb678a33ac75cac3dd862accb196eb5f9d4598ff65c3cfa14b77b0c899d67b8938590b49cef7fafc74a4a42e0ea5acd2329)
(k 7 11 0x3a4911970917e74889c25823a474a450965aac23c4d9df0992982c3212146bf0a497ea330e12d78d8598716bdb438d2428d8628cb69aeeb5fc6410ab335dd661c260e30cd710f7f9af1916646daf09608bf2268d877a44779af0992a8c5185795713598b32ac899aea31aeeb5f877a8c84a1587070fa0ab99946830a38da26d784b046b8d742d7e35c44d27859369159ba65281)))))
(br 82
(br 150
(br 124
(k 6 8 0x1d72f0a33dd663dd861ac93a3c7bacc3fb5da624e8f24ebf127599ae8fa8dd72523e778c124e8ca3e77a8d7f1b)
(k 7 14 0x11b0ef40612c105250ed76986b9d619f199da8d7e35d8634c5fbac85a76a359c1c44dee1a675a240c354a165b9de89488892a53ea3838890fe2dd122367f54a8dae28c899d6892a43bd4693a6603411d6264b3bae021470189889bde36186599472718689889c25469b34e4a21657bac42dd6b330c598b330b4c548eb3f8b31268da971769898c5c57cee16a310b5190b59b3e0ec9))
(br 62
(k 7 12 0x35d0f1ee618759469f5f9af1b13e30cd3258931527f21e46cd36ba25461868daa59f0713b0feab838518d7619fc61b3d5224c3dd8685a36cf1af5d8ca12c12766797e6b956106af10627d46bf858d76989994667b5cf761ba44c828d7e9f35e363bd1320cd760d042ac713bc7f8984cbac44cd760b4e5e34d2b27e36f9)
(k 5 8 0xa31364a8c947c6c2fdf2648a3226c312251afc5fb2636990f72fca39b90e34ca36bc9469a16e9)))
(k 7 11 0x7cc94e906ba8e3642c71838d7425821aec121707196609d65218265cac4dc4c21289a8cab8d996ef7c9f44263621e7d35c1f4b36bc258219eeb0ce21dee8497d1464d9753597b2c33e6284c6c2ec94659ee85ba5933d))))
(br 90
(br 100
(br 78
(k 6 8 0x89a6c31a8c1ec899d536eb1d64d9073ac99a9546d71d629de611ea505947c2546cf10f758eb41c3ae3eff1d71348851c8c43d1eeb41ccf5c877c1c4bc8f47d36eb24e28e6a77b3e12cb)
(br 86
(k 6 8 0x11315f090878492775c7c7999623d1f0afa19add628a849ad67011368084aa6e52799962bc98a2e261c49b23546a7)
(k 7 11 0x1d66792633d463ad2b09109679745990f3acc74d8a551913424898b384ca5261d69b2dccb08fbacd6b314a1033d9d6d72ce12a3808659fc2de53031967992635e028b08789a12424b36ba8d4e14ef31264f91eeb10943de648606b332c59a3623c87b2dd622d1b6b96729cb384a8d9e8d)))
(br 124
(br 78
(k 6 9 0x7595623566c117e21293678f75992b75a3c84a2649ceb0a23acb30944d3ea309b7b9664cc46d27899d651c7d56ad1665f8a1c24fe1ac84a3ca71eeb34690947c84bdd3623e7bace4ef3)
(k 7 13 0x10344c89bcc898849fe9b44c51cdcb30872ce2651a9e5214e439671328d470ea9f27e8dbce3e2e4eb10e51c259e28c89b2c479964da6e32c65d3d5d43bcc4f84fc4d0979acdee8d0878988732cea23657c4c4dcc440caf4dc26522072f28c3a91b1311a51cdc84a3e99a1d4e1277990f131361fecb226849feb34696f29136659d5eead))
(br 148
(br 70
(br 132
(k 7 9 0xb731c799d6a708f29d9ea310e8391e3ae3e47d0f40e26ab1fe48d6e43cad63a6c3cceb5393f0d7033ad363acf344d561fc9d1d6a72ce8194ecf51b5c2fb4b2b50e29c9389875df4ad5187f91e9b52deeb3)
(k 7 11 0x3dc59c3c28e0e2ce1e13a5399f6d81b5c8384c56d6ba1c8fa626ba8c53946b387bac32ca3918959e6f743d3643dd61d6a76b923127073ac43d3a127457bacd23131d61af030f724d8f134d92344d371d23a5229d1137ba1d9621c2563bd0c98a4e3681ba44ae3663a07135588198f1320687ba489a066589195bdd66ff))
(k 7 10 0xeb2cca30ba5693aab15a40c8495acbb28ff4c4799961dc8f5599f092e9fc33e12244598bf3dd965587f9eecb3cd27094ecd46b8f724cba2133735c49abd5ab70af2362762627612cb3f9094c4eb4d8ad15a7110956a1c44e129d55820679cfe133d15e9889b84ab56e75))
(br 154
(br 70
(k 7 11 0x7bb2cb31d2ab236196b935e66519d7072425192735e92274a715665966cf5cc3c2c8cb9094649c599970f25eeb5cc047b8a33dd9e4f4e904f9cd9e33daea38d828d6615c6b6bc0455a9c5392328daecf7583ac7b6798e8f26c75a9c538f61ac9d29dd61aca728d9ed70a3808a3678711ac697bacde709)
(k 7 11 0x6ba8d9e599961aecf7585f9966b9663d94ecf79c243fceb448ab1eeb3286359666bbac5397e599334bdaef321eb3a5e80a7a7b8592847bacd9ecb8487bacc87a8c93bcc28dd635de659ae455867a3dd65992f3dcbf1acb379c254a9d))
(k 5 9 0x28cab448a32cccb5c9d244cfe47d011123cccb5c9d2f74d859996f74f64e9d)))))
(br 100
(br 78
(k 6 10 0x10721e83b0cff0d33590f28cf9a1c4c4a61e99b5c69bac45c6199743758c328c47d96eb93875c051f4d8478f7230ff4bd139987b51c1c47dfe80bada6b909b3bcf61e661ccdf226dd709)
(k 7 11 0x41d134244bd17758ff1f1072ce12af0cb8391b3accb212d38fa8c41cfe41cf221c26e47131a73d5789b34c5761e819ec30da7073e546a71e61166b6191f759660d72314335c0c13b3f9e51e35bac26cd6b35781736523f41a59e41ac839fd722cf1f75a55a62e48fc24425a7072cc0fe69d9d1e59907359678fbac30a954701))
(br 124
(br 123
(k 7 11 0x10307118e51ace8e50e77130a3166af898cb2bca35c8873ce133d1363f84db1dfe1fd86254599c55e1fcc326c61936a3988c307f638af5996f130ee46bfd2226ca193659a34b784ca4a18fe24d9630d5e13743639d45191926c49d32915982bc711fcd62fc4c1bcff1fe86a70de3f9fe9b2cd869d)
(k 7 10 0x659fceb2269e9133ac77a1d96a30cb848cb35c77b0d462268dc255f291d644c89b04a3999092bc46d861828dc4d0965a8e522065190357ae499a065788d519d7099ea9c3be12758eb28dae44d092bc89a44eb28d6640ceb103247094390346e264254729028ddf13489270ea2ebbe13336183ad2651b5c7588f3fc7f99b0d729d))
(br 148
(br 76
(k 6 8 0xd730c898b37ba44488917f91335d661ef233fc7ba45869d0c348c4d997312cdeec709ea9c61936f791a0e27493145388553dbdd66af)
(br 70
(k 6 10 0x11335c899fecb246899eec3049c1c2154f2361a8c1ed3b21ecb988c321e479fe9b91b1c10ac728c879862971f43e2653d4b849fe917bacc0fef7262a2a4d866b87bb0e12c1)
(k 7 11 0x6598eff10341d46c312648ccb4ec4c59893609fe4d87bb04609237ba8d8614ec30a1bdd26b357d145b98691844ddec32de0e15f1328c4d96ef759a44174cb3f863a6cb77bcc4639666b9862cd5e1ee3d982c33f8b34d8c30a365c1c61b05de2bd6f0906998e6b3dd86182931eec35792332cc71863fd96c1438ab092c331e6234c3bcd36198e6d0a1619a65798e7b186778c369b061275)))
(k 6 10 0x21e83a643acc728cd31a67fa4c9d5c883b4cc719634d729d4cc7c50c519a71f5c8550ee93a5e911665798ea50af918eb34c69a5487478d63acd38fae53301)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [104, 120] [102, 106] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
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
