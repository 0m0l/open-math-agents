import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.R1.H4.R1.H2`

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

def rootR115 : Nat := 0x2000000000000000000000000080040000000000000000000000000
def rootB115 : Nat := 0x400417f100000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([104, 116, 122, 134] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 124
(br 98
(br 140
(br 96
(br 101
(br 79
(k 6 9 0x4148f0ea43bc4234995c9e2972422df237f846ccde2bb0a947957898ab8b9fed30a2a6b2b1e255cccb63fe430f11e4690a34d0e1267521c9aa154e14748e8a751dd324ec9dccd1324d171b)
(br 76
(k 6 8 0x831febb1a65dc843b893514ea29d771b11e8e97647c8f3fe56f70de35d1e11f338e88f2565dbfe8aeb12e4792b18d0611f1718cde52449a8e4bd144bcf4ef0f)
(k 7 12 0x21e46d0f3a8751d6d743d0a14e378ce4b9248556846e0a6d0fd6b86f45e1e790b947cff7587fa9e363fcb9879d5529307fb4c7fbac8bc3d263dd331aeeb06353a2f0f47ac410e49916a79b88b20a3aa5c9305f53895a9e3e878d8759d4930f73ad4e877f8871bc3a92b13375b5d0f36a9c6ba0a3acea8b093759ee87c5d1ea50f725e3e7f87b9a699cad1d4791711e42a9e1eab)))
(br 93
(br 76
(k 6 10 0x21c8b27c4593e43d244fae45f888a46379235fa74ab31a0c438f23fc6f3a8a1a74871d48e873a29fe17c738da153ea724629c9f399720e71514e4f97f458d8930f639a9c42a7c7e861a2a1dfe95)
(br 83
(k 6 9 0x8b07b30a747fa1418d2ab726a32887236754a89d85f8ea74ab206ff0519ac6d0a9f1060b67545d2a4ec4ec1440e9eab45d1634c99a467b11b3fcf65925ea1a0e8d9e50ea5)
(k 7 9 0x2943ba7443a54428518f8aba54b983a7c5293e14a4e972d7999bc24d5a13a9311b493b84e93e775c89f25d2b171062549d5f8a5275ae0bf330bf91a6669a560e8b041a751a45c4ec1526515174154a0ee2fa4c22d3a46d24b915e8fa0d56fb)))
(br 105
(br 83
(k 7 12 0x8ba2635c9f91a1e33c9f9594c4adee4ad3b1249d9059596e064dd234cd2b8892b13f237e94787a3c4190a3984b98c73106438e64b9591345cbc4751643d570722623c3a89321cbacf9584993b43d55458792b12343d6c3b92b4388742d653b44d3f1b)
(k 6 9 0x12b11ea90991628b89889a2c7fcedae14a8f15258b3e569719e8990f8390f29f2b08e7ba9e7547aac254a64c8998da266b878d5c2666e7b41837916a50f6438de3aa651e9f))
(br 117
(k 7 12 0x4ac87a566baa44793aad057646834c95a21c8352afc45a5211647a94184ee165169d82839a4c959ae8b4cadc40c934790627a9aab51d2391d398bf23d1326a837baac5153f918837b8a2a0b2b35c4c8cf4ac74e60cf95a067b0cf2d89e83152174da9322681a468b23a20a67c0dae2fe5673ab8459265d1374cd1f8e89947dae5065673256f748dfa1fea98967324c559164153549ab449c3e36a7)
(br 85
(br 125
(k 5 7 0x4fe8b1b49c33c5f398ad4752e57ccc4548dd165721)
(br 137
(k 6 9 0x22a90a4e256af1e28b999554752b8188f20c42a6a9387d3c237454d65655e3af72828e8216671d8884796c42a9c99a2e6a9f)
(k 7 10 0x1452e4999642fce6514eaa7018e57457bc3c4b9ee25cf75385f23cbf45ab42832b10b35538ff0e6a7a185ca35112b65c88553cd6669f25645d4f4ad7e265070b68f5c83e916ad22a99cae6e275372560db35a79f48b2424ae6e99418471fef70834e90a0ad9aa3cdb4f0b28e9067312b3992ba7a2c7f88b9a9322653a4753542a7d4f03)))
(br 125
(k 5 7 0x33e06a72dc5cabc266b733d3a132bf33e368b2662be4e276062b63693)
(k 7 10 0x10526693a6acf19e9926a0e72933c5c85cd3ce7055387eaaf2911e7f99f474ccac1fa27e434315d9ac4cac9054d6d72b53c6c838b629c4154eb7126bf12b2db3eae0d711f2b6796f5741e664ed0541c6797e9589933dae83a749ba6b1b9084ed4f0709f9db5c2bd2aa488f4153b4a54f2b17e0de2ba94935796e45c9e9d4994fcddfa8b)))))))
(br 88
(br 101
(br 135
(k 6 8 0x1069f23c6f26669927170f2468731e51e1a69f42a9c47952c303b8b6790eed39e8d30d33ba14959ccb19e68a99)
(k 7 12 0x2267ea3c1d53e49bc422d4e4788f22c7f91e6199e5656899a2d3f1b1362154e4ad0545d2626c1e65e9325642a3cc624c8323d5215b2f07595a3d16eb2427e86f24c459321b50aa7979fe46c3aa2c8d8ab46cff7ea153ed31164782ae667722d5a10f1f26aa2bfc42863758a2d4dfa8f95bdc339161ee8aa668e0de8b0f29956891a775123e3b6476324689a2c3690a45ccc22cda42c6d3ec7))
(br 86
(k 7 11 0x47881cf5354faac31b0c5b9033dd0f0f131bad361fea721c7e91b87a6c8f61881d3c9abdd56791f635ccf29dd629e7ba9d1355a5c7d8fb1353ea7c9955b1c7883c8c6eb4791b1faf123d864dca726e83a9e5f08ea79357ba3c20e06446269f5589aa2b133ed8e8b)
(br 126
(k 7 11 0x9b23cd309b69c3c30cee0faaf4d83cb0d1f2b1173b55669847aac9b0933b936d3878ab4fae426cab34d3e0b74d8b72ad1f4595cdc46d866989911b3fc7fd150a479d6562ac8d94595b0c3c90ad38784c90342aac2565346d0ad34fa9c4dc4c96e4ed1ea726622d6e22d5e1feb72bd4f2b8188f48c4b8a2a530f339164a53351d4557cad8614f3b4dc4993e43c9f4c90f2bccf2b69833c7c3fc8f61cadd683)
(br 76
(k 7 11 0x30c9b3ec879aeeb09f2da1e1164dd1d0fa2c447d88b21e9b6989b23d0f11563a0c24e0ad775cbc2ac8b1aed3908ab87c1c34c89a6ec3a2833cff2d91f23ca775a435519e7fd16561ee256a739d161e1daab13653b4d3f1b)
(k 7 11 0x2563acc32ec6c8195663851636ab30e1f11055a7e068788720635e6630e1eab9a88b0ada9e1eaba2861a9c23d561ff4553cac76986156931dd4f0f1a6459da0b628cd456d0ed353a7e3611643d4ed330c999a6266769a6770eea787aac29d569f83a1429dd66184f9753622c8da1e9b14eeb30e52045c0c45bae525d4443ad2ba28eb76a14c618efb30e0ab7)))))
(br 76
(br 136
(br 162
(k 7 11 0x34d031ee2ad4e65c6c89a067d8cb918d332c65a353e2067db3ccb09b548cb46d4ed33ad1c7b9033de4640e4e23ccb18e25d56658cf23d867b1eea719647b4e671d09f428b609d2f93e53a142fd0646cf753a34a246d2713e5fc8c2f94e4fcccc2bb09d34e664d883ccd7629e364cd970f)
(k 7 11 0x25699d441771f156d799841956730bb7f9566195d246b88d95f47cce574126620630e4e879037e9869229eab2e4ff287270b92065dbfe5691bf440e4ec70d332d1e2269d2be8f96d5613a6b25d7244ccb1ed8f33a8c744de06226ab34ccb2ecd722614e4fa169e2e4b1aadef51998a7aeccb1764dc0e1e176b921e8f93347ec6ab1a7373fdfb3d))
(br 144
(br 141
(k 6 7 0x11328244e8e9f43c27d4e65aec48d47539721736382d547faa633c39a9d3e48cbf27c6594eff5d85f93f37093b5cae8f45)
(br 101
(k 6 10 0xb911f3fe566bbaca1a6691a8e4cd3ec713b50d8ebb1766390f1729720ac72ad8c22ebb63a2c4f945878bb27dfed3)
(k 7 13 0x2aceb2ec21e73759773f09b3eceb5c953505566399c9e923a2a745b9d66988f9cc9f55881a0d8e1569da56a8c0c95bac4accebb34dfe030a0ea226ccf03155419aeeb061a8aec679fed35cbf435cbf2dc6ba0ab97589b29da631ca0aba9d13f275fea709382ae5772f1fe1a7532065d9a74712e459a65dc8c5d9a6ff9e891c0d0f11669d1c91aee8b07)))
(br 152
(br 48
(k 7 12 0xbb196f720f03095b2dee81d145da0e2ac8f20d973308eadd561eecba2c3c5c843cde9192353a3c3de8ab9658733dc45b5cbb5bbac758a920675adca74793b1ae5396eeb34e6e1066bbac4db4c3786f4faed7233d0f47c9f11f99a56f755bf4528bb5baa69189f21e5da945fa3e9b93e5dadd237e8bb76c6c40d1b4d889add1b55876a0dd626c5ba0d7646ca2c3d96c7)
(br 40
(k 7 12 0x731daab0eb4b976b912e29c87adce6771faa2a8e5ba7c46cab428659a6b916eab13e24ced3bc6d2e16e539dc9f3992413eb92ad2e2ad0a26ccb29c5594e46ceb5b9dc7ea369f39d443ad4e32ceb5b90f2b4bb8d93710f3ba9ce611ab727a2eebaed559e43f51b32d2691853996732eaa455897a0cad758bf5d8ed8d876bdd1b43d96c7)
(k 7 10 0x3ac879d66725689996f70a797a0e43d96d316e76c6c7591b31d763f55643ceb21e4fc6d4e27aa2c3d97630d716f1d758ab1566735dfa25ca923665936798798e451ee81a1e0ab9599c4a98ebb7e8a2c3d965143ba8b0f27e365b1ae8e8f734ceb27c40cd37eb5eba51e8b37)))
(br 160
(br 48
(k 7 11 0x43c75c145da1e6385f98e5d8bb1cd6f0575cbc6998e455d628b2b2edee28b471fe47b0e1ecb1fe5f875a9cbf3a863c4d3e2fd760bb26eb72b878d331c738a85dccceb31e0b1b14e419ae6985397f1b23c53a56ff6190f35cb70f795bfd5617f1b2ac6b9235f92346d4eff13641b1d76fd)
(k 7 10 0xbf43c9f2ed14699d65d875aa4c72ec93a7e36106a91cc7965c5420c9f2ee6609d2e65e932563baddd632c5da4c418fa32cf2b763c145498e19cbb5f88d9d6ad3b92a1ccab31c699d62acbb95bfd062fc39adcd32ae6efd))
(br 126
(k 7 10 0x2dc5b94e9b0d75b87353bac4ae36256a77fb0c5389b5cb4c419fe33d1f3fce64adee3fd3eab26614e7b2467fa0c8a35c9b2fc2fcf6a71bc48d8e4ed2b7fa0ec614f2347d2b2d863a948dbb463973232469dbfd0ebb)
(k 7 10 0x4ad96f740ca393e48d771b1565da5e838ab6592b27cbb8dccc51e067b899a56f7658a728a13745a3cac32cd3a38d33fe7632e469f8d96c95a463fe3a1ae8f256ff658bb1ae2de3a5dd745d96f059791554e36eb02e506eb106bb978bb10650d76f714741c55961ec4daee36c7))))))
(br 92
(br 136
(k 7 10 0xabbdc53c0c559966b97733206699970f2065398e10a4e9ac28a5e671d11b40c558ab47c3d4e18f1b7d895c6c32ec7813c6673512a29d0a3ebf45d8d321eab3e8d312e43d0aab10abb5385b99f4746df745)
(br 126
(k 6 8 0x156950ff55a1426d6e32cbb4f83ebb556254a93b44f9f4a3310fa4a8b724c9f2ec848b8cb2edda13e49c5ced4489327c27ddaab3e90af1)
(k 7 12 0x156610eb2addaf11a65587dc853313f1b40cd311b4cddabb3dc1c26cfb21e6bbaca246d033eceb3184853a63bec6bbae0a2344ad8556b718e4a9174691b3dc87ac295559212c70f07521ddb1b4f9612369f24d52cb053a2ebb2091729de232d260bb539f7351333ee6a3edff071f6cb55826df6631e23ed1a8eaad6e85)))
(br 84
(br 136
(k 7 11 0x8b93d45c0cc3063a7c874d91611703236fb49986ad12a538ab418ff23a4193eab31cd226c4fa9c4fa0cc218e20d56ed19e639458dbec4192ac30cf8184fd1636a7289ec45ccf818999da53a1c3b49a8d3334fb3da62366910f0f55a3c45e66157337b87ea8a758d899cf499d161ecb)
(br 86
(k 5 6 0x9b11b65a7c759f60eaa78d8eb1f71b65a4c1d6ff1131b49882c6d3ac3)
(br 126
(k 7 10 0x17e4d99c8f1066bbac4d90620ca795841caccec3136478ff6188f559332671b4f84bb0c58e1e9327ca2cb0cf4594e2667b35c937585124ca555826ca2751ee83106676186d294499744591e6191b31d3e295566113e24c8da55865165cc426e6e538a74f861abd0640cc33388b08b4fc6d9721)
(k 6 10 0x43c0d39b984ed29ec21da9b11329d3730b4cba9f13e35c8e89fa2d86068789f90c1c7ba3647cff23c8ab5c22e369f2e83a93f1b3dd151864993e55c86c2cb))))
(br 68
(br 86
(k 5 9 0xc69311b61a749f13ec702eceb8b996933a94a4cc44ccb49a2c3ab0e7af1)
(k 7 11 0x9f042ccd3f073f44593b7f91b4ed234cd8e1fb3378b2c116c32ee0e46d0f31c8290e610bbb0c85960871ec82a2e31d0ecb3086778aedfaa504998735428f11132166a9ec860e18e9f23624cd39b8c71daff41c8445c3da2e0622e9da7da6f17eabc78863a6c9d13a31d364cd3f5f2888d8b1d058e9b15d768bb2123a9d3191b08b40dfa26dd73714175a7427e363ac2ea2cc39bc860ab7))
(k 7 11 0x29cab95a1e29d0b352665da1e21e859e8a743cbba2c1c0eb6ba1e859e8bba2adc24c958ee31a34855394535c42c3d56cb0eaad0ea43d9e5796e21ecb5588b45c95aac47d363b8d32f90653a1d4a1d4618c391a955afd)))))))
(br 131
(br 144
(br 93
(br 76
(k 7 12 0x50e5248d736d28651c4a6861cc63a3a349ca8ea1ad6c2236631d28e8e91d4a56e53e461d5fe0c6b92acb71732324669bfd1b3d09b8187b117889fe63b1839c44b73fdf627d173ee4632c358e634cce30a54a1a0669a46b95ad144bd4705153c8ce60bf2318245ade525588d2665f8d8c334c18c9fa7c8d337f87323aab46c2ace66192357d2f31bfdf7552d67d83f8cf4769986545552536da19315566705)
(br 92
(k 6 10 0x1172d42d49f4092aab27a27cd34cca6214a19a6675a8591048510e3d9179190350d3353c57c8cc67153943414b0cd491d15f68d)
(k 7 12 0x48c65882b2d17330a51a699aace234c91a7d971708b8c69d20699aace2235554a88b65bec1c53a778919452ac312e3bd3e19cd34aad481a460cb82986661e29f1e2a58b96a12b1b10e31bfdf60ee9e97cef2558689246275292ab052ae6604ac6d3e1171b52957558b84aa345ba744ce0aa50e2ab7d87121c43a5455a1422e8b21cca82a954ec1)))
(br 105
(br 83
(k 6 8 0x10e46c6c8b21eab21e54b2c22d6245d055291b32c99cad0e21e7d274a555b0437855a744f4fa731567f2c87346c6b2ac3fa6cea99)
(k 7 11 0x2a437833933474cdde132b52a59e8b13251c6bccd522668bb04a92654a51c61cac3fd326b0f199a2d629714a19e99c6c4b93a30d2a6b3889d234a53dabc1bd62528b53d9471fd9628e6f16a7f17254b3d329b23a94899226c39e82e48133ad4529fe993f89d2548d05fa5a568b2659e44d2b0717fb5e66ab))
(br 97
(br 135
(k 6 8 0x12a8723e970e64ba9c2550e12d2e25d4f1b11b4bb2c25ce22bc734a99623e71264be2654eab0ce9b)
(k 7 11 0x810e6459fe9911647c29e7eff4b8ab102449446794ef157cf4a388b25d623fd334511647d2f05156538a78191b4b85583ba656a59236cf458254d6812528299e8957c742654e26ca781829e5647ca77dcfc53ada5b63e3ec29eaa777fc6d2e1bcef15646d52cf132bf458851fe145027891d14b39559c55e751f60d621c97389132b5785751c89b3e3653d4717e67cae0667))
(br 101
(k 6 9 0xd709f60d148b90e4f8d727d32b92ac2664627ca72ad830f14e8e8a526cab338a78793f1b09716e52a2cab6b8ab3c455b04a3c6c2e6c6609fc32a3678a2d3f33)
(br 85
(k 7 9 0x5a90f539cc5a85bad4e74307fa7eab330c1879172d55e29c4fad63627c7f2bc4fcd66629c9accd1713081445354f8b5264a7878712148b2225296e9926a5bad439a86a7a9e3b03256415ae2a682cad1d8d87fcac9ab5e662869ec7606fb)
(k 7 10 0xd72fcaf33c274c62c4e6a719e4154e6bccc18c9927c99b5d6e2048d102b513e6bbc55e2dc38b3c2d502995f8609d460a7d4f030d79f95e19f4519f1d8d90f19f1b17e45abe262942355e7b21418d4eb717e53a66069b))))))
(br 126
(br 152
(k 7 11 0x132b7132bf23acf1da53a6c9993e2a72b43d1d3989f43d1d81aac9183cc8e1e13eed8d89f156539cc8f90f3c9538da5c4fa2e66cb11610e9f2adda27c875a88b2d51220440a7d72236610b5a8848edab5b18e2b94caec4588b9989fc760626ccb2ae1e2ac87265762dced2b2565559fc75230cb56d4e36c3027a66461558d996a713243aeca7a8e9b2ae1e156812a2aaa663ad3)
(br 142
(k 6 8 0x7f9125cd8c17299226577919630c4589b61d8c69cdec28112b0bb5393b55d56a229476aac50d4754a72c3b09c49b9051a6559e54e7684caeccb34c9baaeaac1)
(br 148
(k 7 13 0x32c4c89925c875aaecab1361650ec30c332d5a5596b170b1b0cd39c93311b40dda99aac26ec6c3959ae30c4bad577610cb5b95630d5a2dcab0b2b513640d1661ab4769873d40912f11a6265766588b1cccb55b042b54e29d363fd564cd96256af46c8b13632d176325637a468761865c8d4722f2b14e5e54f4dc3c4b9474d99da6b1)
(k 7 10 0x162388c378881266f1266cb0aa9c666c31e22da9ecac4c94b3340b4e2e276589594ece2ab26665bc63e19669ac44b93345857a1d865d89930c57c5cb569a044b84fccd162d4895d85d8a757a1d862c4a569bc64739))))
(br 135
(br 152
(k 7 14 0xcf29c3c89926ca72dc9eae45b94e4fbc426c31a9cf345b19338db2c4c83fc4c9fc0d6a14f3cc0d4e5155599aac5593e214795385c8f256a1d6a2873f46d32bb12e4d9760e29721d561cc4bb2c9b2661c48739aac43aecf232c9b27e95aacce19f458db0c12d4e096a78d8996584ca9c53932875d819e8b6321d3613d4d6af2b4fd4f4cd56d3)
(br 136
(k 6 10 0x135514186539729b09d8eaac4bb2cca1a69b0a74e8f35caec206665cb2c99933206ed40aad1a29cab0717694ebb14e99b2c40b0de33d)
(br 148
(k 7 11 0x53e6a256c316aab32c9ba296321eaa196d315665d3c5593665b0e7ab116a7694e26ca7658cb2dd764ccb715a5e56a813b55658c778ad2154e8708910a56a067a9d61bc429d9629c43a65760cba2aab3316e9ad3ca7bb556c1)
(k 7 9 0x2ac5d95676cf5831d1864d9964cd5632c539dabb0cb999daab6092b78cd421d6232c29d0e29d3abb23e999daab60829d56182a75d986871869d788a7236c307330d2ecb0a730de2bb13599935475865551d76aace339))))
(br 120
(br 154
(k 7 10 0x35e66d310ebb4ac2d57612ecb0a7608a738aee671f27634c43b0e564f8cb266d36b85f2e4a70a72d50ecb0d621d4ec115e9d9c5762bcbb4ccb579c8c0a74693ebb769863b49c976c3369371965d986875a92b27c9d90ebb14a5d95655d6f43d56671b)
(br 162
(k 6 8 0xab3cd230a745956698715dc5c4d94e34cbb3cc579772343ca426cd332c3890ebb9782bd3665a7c32d0e38aec3f91e4cc4596abb4f87157bce4711)
(k 7 11 0x449832913e157336b97626c65ce44d98665a242ed4a559c6ab310b52df338d855977338b85e56b1b4ce5222f57176b514e528cb4f8715595b3398c1434d4e25caf34e2647d230bb40dda618a723ccf1769fabc44da40c659235d87181bb4fe48c6189765861a1ccf3cd160eaa7698469029f15a609e69d5d91f53cff14e2fa269d1133fe567155c46673d)))
(br 129
(br 142
(k 7 9 0x27cab06310a6b6986327d762648539a9c4f49d888b7172af0e645a9c3b4c329ec24938d14ab8a72e6a229c539764dae6c61517dc453a2ec8b22e7d9da39aace27f0bbb18ab2ed725162255d4b58e62b5)
(br 154
(k 7 12 0x2bc4cd3abb1ae5d982588ad2ed872916a99bcc7698608b30ce2cf51c5c8e2bba297917731554da28b611764f8ad67cc56b1b28a2bc56a2cd3b48b5516624ac9f26e4ea1461956710da99ab6a22ac99a2d831308b558a23cd1a10227d73794dd6b11)
(br 158
(k 7 10 0x114458f355976710c322cbb9985d9c68b23136458ad5593f132aeb48429333112353ac68b2909f09b27ea27f0c329e57571561535145ccc2c5e74532827ca795d5c206a27f15e48d3e7992f2c6a7c8d77450ab4f9ae2ade6274b95dccd1b11)
(k 7 13 0x16a9f236bb102388bb4cd542ed02157512ed3222cbb60ca4bc96227c5493616a812644dc5d2a27cbb538d313ebb0fe9b5cd8c265172ad3e79cdc45a567984cc8d7671988f30b6a05772f1e65dccc0ab9ba2d3e4cde611a4cae4715dcc62345))))
(br 152
(k 7 12 0x30c28775215563393e5d8ab56ad45456b1d09f6598627d762ac9f2ee6623c61b3cbb0995da7c4591227d6230cbb32d03395abb430c8b27273538736784e556cf3387333d334f8ab1564dca4429371713eb91235f9234fa657745)
(br 142
(k 6 9 0xbb76987610e2b9aaa2a27160947038bb4e6919a68db0d14ada8e178d39b8af1769f3be72095618bb32c3bb0ec7612762648195de6a2b5)
(br 154
(k 7 11 0x1565dbb4b0b0c94aa2bc8c116227cbb60de4919a76146d14769237d9861868118671aa8fb20ac308d9593e56de41c6722ad5b5558869de45dbb5826d17dada8e54656235472fb2b08765a7c3c8c11fe9d9567146aeec23056f0ad9faaeb7a1ca89c6ab33156a393e1fe9727d7651cbba2865a1e721764fa145d92e4f8bb27d0a9c95a81a889bd142ad45b0cac9f06743ce562b5)
(k 6 8 0x71186b1305610cf2bd8227caf58cccb50ab3a8b533976608c3102b5087aacce0a554bcac4559795db068b29)))))))))
(br 125
(br 141
(br 142
(br 176
(k 7 11 0x970eebb0c6b712e1cc9ea725e31e9253a569babc3cc3ca65026087724c8bad8ab0ee9322ce22a48b53afc9a8c314f33a389b14e5aa2c4b89e458e6939789b22d2f29b3c4b831a1526af861a5c39a9c95a4d3216b2b4cd56ff126af932679e6ef)
(k 7 10 0x2875926e575592bb5fa1c842fe86099468995aa547f99e578af5aae44ca9e57511d6998852b497a6495a676326629e565b054d7e66132594d5d671a8899a14a8a66c115f99a6643551021ff2b1fe3acc72d57e814c8679fe97cacbf14e55bace215e5fa34c70cf2fd322fd02b58883cd5e67cac45afc5b94e55bad8349))
(br 138
(br 86
(k 7 11 0x638f22056b6116a1deb5b0ce426abf2569bb3dd61039bc158e226815ad443bcaf3fceb31ec34127e12645d1d239b849a475109bb1a26812c4c19c88b05390eef4591f4b8f357ccc45952eb0871ed3244d0221ca544b1e8355)
(br 121
(k 6 11 0x4fc52bbc6795f3327e459deb531c3bccf4590e27e5b99e77d8526651563bd6e16a93678999c460a555f2b1765b98e31d3357a242c59e4ad5e0ce5da1e7e9b27e516561025d4445586d499c66abf)
(k 7 11 0x19e5397e99156c11de38833cbf5aa66a219eacad6222646195e5b91f558af226ab358b744a045b95e5852b558b733caf499c672670e24ac8926d0211f3bc398f2ffb0ccc5f8efb0a22b508726d022fce2c74c92324c959ccaf8afb0ccd82bb)))
(br 130
(k 7 11 0x584bb04eb1ec2f3162226389eca7a8ab40af49a04ab568f32ec58d1327ab47995aaf9992b25ead0c356afdd626689ab4bb132f363d0429dd616eeb978eb1772f2f8b531c9ba9333578ad5845789356a0425d5ab122624dd6c167ce49993347e5632c990738fb057721)
(br 154
(k 7 10 0x1533916b2b0ab29c53a6cea2bc585feab222cf9589b29cc31fe8715e4adfeab5da1429ebe55b2c14f330a949d6dfe30c87af83ca6c2675515e33ad502936789cd6c2789333c7d33227510f2aaac556ad15e6388ba88559444fd5631d7e57a344aad457936b90a25aaa622f3)
(k 6 9 0x7f93f50d2b5dd4433e6e33e72246ada665ad257627f4918e2799f3779c444e4bb19e5dd868a0994ddb433a8214eff3bccfa2cac3049995aee42ed)))))
(br 138
(br 121
(br 99
(k 6 10 0x81224579568d0ad2c48952a2c338ab20c879f844d844fe4699d54239334e541778be67d3d1699089156bf08b449ac55a0e9e9d)
(br 85
(k 6 8 0xff1f4ac8fa573f08b2f8b55785691cff2702b67e872788b2f87b14c41b04299c55e4ac9fabe652b4ff33)
(k 7 11 0x48d82bb0c177abc26d526197e22d6e53cbf0ef9e8efb0a9e5fa949b5d8931829513317a0c9b12629e39a4ca229e5fc455102549d851a7157a04959765864e4f493d84fe08b5b95f3d15e2bd062dc418469ec9338abddf61998bf116b70bf388efb081467a5f9c4146576140abc26cbf408bf60aee8a9d)))
(br 136
(br 101
(k 3 4 0x1323055733116c7)
(k 7 12 0x8318e71176638c70e63faee7e31d1699176a29fe55b046192624c2ad27372069f98e83408908fe5acfc1fe562c3218faec95a6f0326ec74c846aec67a0c932ad8267091a2e7e2c68330c52ca22051a5acad235785aa6495aac2d656cf8187f15acf1062755aaf999234cc4d95b37639ec4d9061334eb044da04c631d032072b116578ad63cccb1c7cc1559330ff0329e7f8818faec5693641b1d32b7))
(k 7 11 0x49a74ab0ce3db1c63ac4458438ab9bb0c83176579d693338cf0feab20a67abc99b1cf681041a5c3394e56a4d9e33c4192681578529328109390a757615e5dc843d9fc408972bc7f2cccd56c10c14e89b2758e4cc45849a055e205d7370b199b1e0a22c2ed828131d3218f374ac2bd0263ccd1f55adc265820ca8b23eeb9b8c15584c9628b6383fdd663c8c5d9d663c7c264e6638c755ccec2cb)))
(br 144
(br 136
(k 7 9 0x99a7eab31c958af6bcdc639430b597d8577450cb2e5760f665d45336bcd44d69e50c7fccea229681cbca5cac6795f3713a1974f4585357ccec31d0af15eff1fe57b5c2beda53d635593a0ce997faee8222c5fc0c9f96e65a5c0ceab40abc4e8cb608b732d02264cb7faed1b3d)
(br 101
(k 6 8 0x18f1d0997592ed713382d8c8f9d6639175d99ca798e4166e555379785dcbec28b11f5297207f25d07059989bc14ff29dd620a7fa9576c1)
(k 7 11 0x11d116bf20ad70ff416a2475054eaec9789d13b2f4e4c623f3955845a8b3925f03256539ff1d4c9374cc5ca6f2f15f3982adc39873538a7206b74184cd036797473499330cf03266819cd5653c559da29e7b170e7055d94555415e832ed1a2e449bfd33aac744cd1618d7658457d3d06274b94991d35c29499b6aece705978558ca2ad539ec4c16e57cdcab99c1672c1)))
(br 129
(k 7 11 0x44c9d97cd42acc7a88815456e16e4ca744ea0a4cceb568b916e5f97653a753351978a72ac67ccc2924aec2eb4ecbd831d056cbc9787b919fc5d9af339e87b29eab16acf19f2f9a8234ab08d95ae4fe63d444598227aa79ed5e5453b338e8b733c9785b14e559c5165785c9328d4ec7448d2f4caee8b11)
(k 7 12 0xb0bcc5d9615455a063d0ea2995b84e9725598f51798559262ecab79d14ff60c74609412e65e0c7a8c75e62827f040ab440adcc13ccfe0ad2dd2679a056a3cd8f1db0c142accf56865a5e9928a16e9d2ac18d6e65bfea2711765692f132ff5b8ff658ad13255adccbb0a049c8bf27447e72ab8989916e6324cab7fb063a2832f13797ce452673170b7a8996978b0a06722ac24e4f6160c760aeb)))))
(br 137
(br 121
(br 69
(br 123
(k 6 11 0x58cdca78e29bd24276b1a492b11a71a894f9ca83151791c6a288c7455856d2502545133513726f574f8f127ebf310ad6196e579561f5e33d)
(k 7 12 0x38d1529056a065224d5757162608e36f061449415689c93256a047125297ac69ec705b948654158ef116b57d5d408ad98a2215f45788ab6092b4153d156a4c55632715e126af2d8b727c49abcda5449482dd262ab128ef115f115a8a3926892b58f1b0cb26cde57c589576f4796f51c5156e55d7cfeeb))
(br 117
(k 7 11 0x22552c713a4dadc63aac8a84f262c78e83de62bf11b1d416ba15a5cb2c3c8de1bcc6b72ac51656514c6bf25e454ab5fb1e82990813c444a56cb4789bd44b733c4bd12c74988ea6a8f5585598455ae45c89930d445bac482bc536b52a27b94531d265447bd153611d5aa727ba3c4f5ee2973d9c9fd5717)
(br 141
(k 7 12 0x14588972af18e4dadc5797e63a7c4f89363aac4993626d6e5f816e82516229f5589363a6409b99e5656a04d615f359ef2b478bf1515050288a7c4793eaf3d92b2fc9badc4f97e5b1ee18e8eaf4d827cef5b9116799c51c44d04b6204892225b2a285bcabc26a5b449115fb1d26b515e17e674d92b21e5a8ab3699d1ec3)
(br 123
(k 7 12 0xc31ac16a8f3c57e2829d5789b937409e2b54f9ec294a926a95ad51ecb1e21519eae4f107f40888a053b45bda6c41a2e17e578ff2b0d69fa5aac11218e9e8f658a5cc53555b1c528835789917e7b14acb4785893148d4140d145797e2059f2b172788b519eb92c68a634d863a64a2c5c072bf40936b54f8a2a9493c54544afcc5031d1394c63a27e7b114d5565b)
(br 135
(k 5 10 0x5798e2534133cc7499865b0933c982cb13eab0ce5055e4e89d2bc6795e6327cb69b)
(k 7 11 0x25610260a365230d3a5b256ab2820b6815a9862828116a8f2829d3d860cad574b186558a2a7b7b3d846927292d92b105468c39eca696f109332cab4c9515a89312655a048915699a094f2fd0578b1c4782bcb52da7c274d6c7498b70b567a4cc30a29e2932dabe562d45aa7cc30b54f94530cb595abcf622e5aa4c9e8b59589e9acad4f9fc1ae9e56b1d5727))))))
(br 136
(br 158
(br 120
(k 6 9 0x8d27c999214cd7232c65b5cad26690a7ebe6309f458a28b690abd361624fccd962c458a7da67509799865ccc4fd5e5622caf34e42ab)
(k 7 12 0xc308d4749f2faac8f93ecb09f559964b84faad17331ae13eab46abc13ecba583da7c234993f93ecbaf8af27eaed309310a3391eab26c8b23a6b91c2aeaea284eaac8b99845d2e429f328bf2bc579564708b55d3ca8b5c22d8226cab4ca7d1b032ae55d334f8ad476a21829f20445936659568da291722e40952ab23672f7))
(br 142
(k 6 10 0x13333d4353c40e5e2367b97eb52e66a24d4f99d4455cc78da73311163d8c311a992d4ce13a63aac8b5f88118e8d0ff95da497d160605fdad328d07b4c92b2b4bf40ad63749)
(k 7 12 0x26c5c9562059e2d5329f17ed72062ae4227ccf8dcac2ac9993a6698881cbc5f8f74dcc68e1967513eab1ee32cab78d3c51e3622eb1265ee9b9cd145f90314e5ac6c56bdd3614493a664cca72d6372b69829e56568634fc6c56bdd9649d034cdae484f71ee9b2665aab44797e4fa0649cfe23d0315f53c6d6a59d5f53ca7d26672b24299b5d564ac56b0c5111b958a956ad59f35)))
(br 141
(br 86
(br 152
(k 6 8 0x22c67a1ea730c24ccf54819d9e930495592b67a3c55a7d02b50c73c93243d8613e49d756a2d45aa4d9f1d)
(k 7 14 0x2ac9f4088978ad4eb31c9623e4496c71a9d046196a9cc54608c3093a9a3eadc1427e3eaba0cd4a0a3a187354e455913410c39aa72cf9b8a722c61b3c4c91625c9322d4e61ce445855a5c57a4c8ba9d04e35526e546be4a53b57e2a2042fd02f123e1e51e4fac60a8e9410f2c32d461a825ac545050230d622bcb530ca778c16a62d4c32ac55c564e0932ad6a8112e4d986b109353b059f49))
(br 149
(br 76
(k 6 10 0x9f29658a3c3d8d6318b6a72fc0c6a78794b0c62d8ceb14787698d3e30c93116595fd5c26d9e33c49c3cff5385899ca0a2a8e91433cce5b478a4aa290c75414f94c5393eef)
(br 96
(k 6 9 0x24c56e6aab15e4b86b4f8cb2ac56d5f9a9f51f3313e5fa2c32d2e3dccb4793eed0c64f86365875458f625c8b5581c45b9a9d44a90acf2e526a7)
(br 66
(k 6 12 0x5889390d14a0cd457ea31d0499868f5a9625b830d2eb56789724d3533c768fa49a3d56538cf57c934fcc43189aac5564dd9e29e5e1625cca487aac4dea290b3d2755)
(k 7 11 0x45416b5fbccd427c8f29d9617252dda93948b922424d3e8182d045060af115794a5e2af292d8c312fadabeb52becb9acc429d168295615682d05315451e116a70ea2eb418295155a3d9671155948b2ac49bd560a26eaf1029f11f0f558c32d59f39))))
(br 95
(k 5 9 0x9b31c4c9828b0674d9563d91622d8222d474ca7c38863cc422d1b214c875a2d831d)
(br 77
(k 7 10 0x545290b64293341133210be4795e4159e48445bc431916b133ce42dc9923ceb19ec79895533e431d0ca2dc99a08619da65132a72722250a4cd04c627224cab429334163c3caf941a386d116814e476b2c85102992d88526455ce66e21476a66429f)
(k 7 12 0x19649c3c408e24c55142c7414acb2dc47aad1624c9f11eab5a842ac48d21f5353ce422c9982893038aa52ecb16a8f9a8999088f25caf0cb458cb24d6a33d86679c8cb0c6699868f1966199e768f15060a938785a9329322c478c74b916cb1265792e4591ec38e8429da4cb4c4c92176b2d3e89)))))
(br 101
(br 156
(br 56
(k 7 11 0x9306f54a2c4989eaa6a94584c8a58bcf48d1d67bd4d2e8114e22e6d5286322d622ab174142661f451ee75d4d528f052c6f49c155af1045cce935894a2949925c33a4d521328b56b1cb7a3e47c959fe662567926a53b061e638409327f0fa8ba3dee11e3fa05a6ab)
(k 7 12 0x6f4cb1cab11e2a4ad4d93e1fcf755a0445845ca440aada64d5eeb10a52651e2653e2049f55b043a9560fa5a9168182bc415682cc5023dc55b4c8b116c75883faad822c4a9aad0578914608f145882bc58e049a3d2f82d4424d1ec17584c9568f1fc8aa7da614a539531d0c737a64ab7bcdc4c859a793e1943fa1eab60840a9453a34991023faac9b95678a7da721))
(br 171
(br 144
(k 5 7 0x13ec70ca4084fa05322649f63a2c3f87f27d2e156a787b044b86f5393ed3)
(k 7 13 0x1c52e1831d35cad49cbc1833d8e93395a3c6b85896a53a3c5594e7f9595a4ac339a69f2b66224c9f25656cce0af10a724c08a815a986671562c54ed308553b065215653b4c53b04156c3339a7314767b0f2568795a132408b63fce35111ec115a46cc63af7132224992b68222cc708b56d04e2525513dc31d5a8b5884ad1e5b12b47bdc5593e972669e95a7f0a547a2d8315))
(k 7 10 0x9f31c27d827889f3f91d2b58f3312e47a7a4d93356bac18f35136568c663cc4f22b44853f3d60c3c13663c3c63ab662f703f87145ab62a13258c55a626c264ff2b1831d099a88ada0c55d622d1d12e45b5c78ab666264710a9479414db4c2654e49b061f2f)))
(br 96
(br 85
(br 156
(k 7 11 0x484eb16e49a6a22c45a94b73289abdc43d2643d2e459c46791a4d6ab2129d3c2ab532362a828998a78794e6b2b1d647823cdb353e90f3dceb5393349c47bad16ad1210b3333ad169484593253c86a649d5734ceb14aa707175a3e2f3d)
(k 6 10 0x49d5a8782e6aa3b5e3299585921481845da6433d21f498ed3ca09695263af72422435526f498e9212671d7f846c75da9f13548490c76064d44b94f218785263a9ac3d034853f43))
(k 7 10 0x13d0b967cd4ad13e264ce2feaf4b2a227cbfabcac998b7126bfaba2c4ac47ce5525689ed5c4151e4cce49cb3d4e25276a3a5053982cac288c73d5b852bb4a72645393283031a756e4ca2d7eeb0f64cd16456563c44f4ed779ff21ab84c99ea9116a59c852a3c58d5c45cbd4e28b214744ea433d11e53ce53ed3))
(br 91
(br 156
(k 6 11 0x9d052d0f94bc53a630d63bd16991e30510557863414996392106340a761e7ba6c4dc31bc4c722e0a22c4db1d32eb1d6458a0abc3395ab511e8b40890a2b53266879ee45cf532ab)
(k 7 12 0x58cac4ca0a7896a8b0c71e2b5818894c4f11e4af2761e9b09d318b10a8a24b92c4ce9b1e29d9489b24c56a828915ab5102448e256a2e0a2a2891336ba2c9b4cbac8287b52d862424ec3cf740d3618cc718f3323a5ac0d562429b13a55b5c409331d131829518eab5d743))
(br 86
(br 151
(k 5 6 0x7b17e8b09d87a069b17e16b372759e22a991329b1154ca2d8eeb)
(br 156
(k 7 12 0xa9aac55b1c759ef3713a22d8e24d56711ee878f7678cf1ee53638c716acf7584f4ff2743cf722e27652af0f25ab3d862529a8c782c9c071a0dd4ce4ec3ca5aa63383f91f172d6a245bac98bdd568124e638c775887aacc73acf223c4164e75aac23dd6c7458ab09b30d9e55cd5eeb112961929558c708f63bac2748b1167f40aac1e49d3f893a3d1657b0e0af1)
(k 6 10 0x20a4f557270f11e29d4d91d4d43ccc5570f0bf33e964d9310811c63b513c4b555c0c788c39abdc58932475350634798f3109b98a059e13a8108f40ad556eb)))
(k 6 8 0x4ac58a2c3d916d31a64558e0f649b3e56246a92747b22d7eeb26e4098e8194545463ce5d611e1bd7240b4e1e9b))))))))
(br 119
(br 101
(br 141
(k 7 10 0x4cadc871521da7322d4a475328f22e8a96e3b460c5d4a475154ca5c262b58ea522c49cad50e17c8513933ac62e283154753293115a087522a874ee664c843c562e504a0bfc9088d98c5dda9f13e087413c4c1132534b9162d4b104b8ce459c62b413c526ad)
(br 135
(k 7 11 0x1172d449b0ca2878cf52b98849963453c4e2791314850216e4ca5c29a7c4ae0a4c9e6935c899a4d8e12b82a4c9727de3630f314f58ca495ae526132a92951e13d8ba053ed314a4c8a54b8b12951e099506c63c4b9a796c5cc853ec1)
(br 138
(k 7 9 0x9f13ea92c269a6427d5231d3261266638d35295a34c9718e9913d5866693549c44f8c75288b13e49b4d5218e8b1fed34cc84b19161e68b6386527cff69ac41fe9f6989f265761169f1cc414995493e6ba3e66c1)
(k 6 11 0x484295a61e294b4c1fd293c516162f169983339089598321292988f22b583338fc14408ad27aa912152b04ca4849092b2b583334b881305215d9374a42c4a99ccf43cd624f54a163374fbf5a717))))
(br 121
(br 138
(br 96
(k 6 10 0x5d916a513d99a2e45c8b95899cace64cd2b32a7c4cca44387b1cd3e194ad19f2b45c6c514bf2de562b4bf2dc45aee7a9d)
(br 88
(k 6 10 0x93699ac6187123d295789327c499332969cac11b552534949c6c91a528d9125688f9e85796e438e21c51f4546ca7ca6568b)
(k 7 12 0x8b5b91a54ccc2ec39ade6663a64938c72ec2bccf95a2e9e31c6988f6798ea9116b707b20e5645abc264a2264f246aee6647c4383b1ad3a328a32b6189aa671b11649977271771f23611ecf4584a8ca876989523d5f2b5aa0424d1210293568a28618da053e5491b0b593b1d3341)))
(k 7 12 0x47429586578b9275773d0bb8fc144093398860aee3e0b54094ac312949abc9ea528b27a94b4c94aee2efd093579764a57e8e895ccc282af2de5630693290bb9985d96f334585b96c5118e5b9e45dafd33317ec6c578c734cc32d93134e360ad264714993f4109d4fb044fcc5770f))
(br 105
(br 141
(k 7 9 0x4745863a9ca7c5c94e5a8a71029f295fa584b14c887a9c4caec328ee9f60d2425ca78ea1e264ed1524cac25356d3e29c9f26577312529a9da5acc13b51d8b85a9629917621d4e4fb062a2644b91e12d0ea52829f2524ca4dfb2b)
(k 7 10 0x10520b2125607395d84ff5dc54264a79485b1399ea2d2b27abb8b89f14f2b2ee1e48d332469f29cbb09f3391f2b0a55387f14a1d94525a9e562752b5dcbe2ac106b1ecbb999618e91d9184f96c4a676bb8784fd2c29ced3709f4ecce4a4b929cf62e25c2c6525c91778a9c2649f288f13e89f4a458ae4f18b94c5c85aa4d5e22e87a4d622c5373c53e45d3722f453c54a67102998c18a87113e5b87a3e56fd))
(br 97
(k 7 11 0x7b578bb95a6622d631543cf120a789762ee1f4304ecae0a1294088b58cae2a0e625cac4ca86bb87adc5d84caec8b5b8f62bc8ea2e8b478478ad3d9fc5bc3caf22e8b9188f11e2b4a90b2793d9fc529529c96a12e1e6714a19d32bb0418e2a9106814992a204b147abca2921204b19491778a2e56fd)
(br 141
(k 7 10 0xa70ed9da2ea52427e92160a7c5395e3048952921112852761dec690b053f3315e2756e1d54a1d47e9833b4f9cc7f93a5794e256af6089725499a745aa256e06199a828911a4d68645e56c14f98c1c5318ea42204ed94898a162e930ff3d8a0bfd3b4fa862dced252a4a8290bfcc6276a0a7c28a9ce62ab150be38cc447e2b41282aac852699)
(br 153
(k 7 11 0x12628a83152c222eab21132454e243c97c550278ab420437bc54a1727f9fc7f9bd324f8f1458b92055efd13d9083c9333147529878814a4409443fe7a3fc7349a662a31cf182adc959218f894adc258c743879430992ea722e4f14f94e2e2749f29418d1620cde2949f29a34b1a4e7fa662ac1)
(k 7 10 0x2d44ea2a24dff210ff4c8ff16b1543d021270578ab482929878b52a6998aadc29c5c8e699908a2bc62e20c204ed31d0e1e2644c9cc53933538ab044498220458cc15cd0d3e415175288319c8b292c14a4b1982b93fd32504b1bc4ed22c14c7740972b516342a6526fd)))))))
(br 143
(br 101
(br 141
(br 97
(k 5 8 0x792d51e4384a932a723c2ca1ce6242592424b4452f2b)
(br 153
(k 6 10 0x43c3990e26526bb1534990e2ac8763ab42654e29d263ac2645e734b87347949555313ac2cd642794c1e4aa9b49e1b52e9343cac2593107d2990549d8cbe08d444fa9743a769f)
(k 7 11 0x21e63aa6ab15656a4c9f242a0a2a9907e98e8627d262b521a9a9c58ce614f2121c2ecad43d8cc60675ca42439615549ad26c72b0ea224ce2ec7511267b1b1d2610533cac4b92643aec19d26ada9ad418d393a8aaca5210815ac449489798bf65624d3eed)))
(br 123
(k 7 11 0x3b4879fb2b0c74c9da83115415114c94e63053c15153f57645498bf657532223f60a4d61e45e734322231d179c8ab31e1e2ad1731e3a4d42ad0f174165733266318878baa6c30fe43887a0af14d89589e871fd561f4b52652b1325456a6313120556102aba0c5d1ef3)
(br 96
(k 7 14 0x2566b93f2112b8b9dafd0814567a568f14165619425aac82ae4f14f835d2b5295256d4c5493eab28227cca95ae44fa0af14bccc45e427f8935694e242b9266f14faec29c8f1372e67a938bbac504798f3559274f2781f55653bc65653cb9149b1bc53f0f)
(br 60
(k 6 9 0x31d333ac4c6664a5d64e58efd156798ab38ac6504b1cc60a0c3317e9411e6b1ca4999e638831a9ec6f19ec3cba8fd2ec619feeba890f1feeb588bb157331e631baec315)
(br 51
(k 7 10 0x27aa988188973211722e511a1aa6fd242242812e62e3c4b90b1a4dfa90a056abb0edb188b93988bf686c716a2acf30634d93525681445564a5311e294cad26b5b1c3c3cc5ca4d6a5694a0c69b1da8ba4d62eb)
(br 42
(k 7 10 0x1050b540972fd454204b92d5fabb03a95ab57e891a662ac723a16afd3c6573309b24c8f25d1d4f62e26458952c38abac2acc24f4638bb31d6afd18e4bbc6224cc2e53e294b55d98efd095a652e63c860a17675a64c30fe39957338a878d24888789f44d926b57ecc43f861a6c937eca4485115ca5278cf61f63)
(k 6 8 0x10545440972fd1fa788ad3c60a3c52f330b5788817e882d0e42bb22a24c8f8bbac3f68645c9991a66c7)))))))
(br 121
(br 93
(k 6 10 0x13a61129758b92525c995fa4e5e31730c558874f90543c9abad3b410fd8b8eb4c89f236955aafc8d8954e91b4c90f2747ec6d024149cc5cb57887ec5c4d51143ad4a0a65729b)
(br 117
(k 6 9 0x78bf51511d455324556a4db3c5062abf16a13f1de6b41879331320e36740d062a525394749c94199cf420683158baac12a50532775585053b15418b54545ac6c5588156962792751ec3)
(br 85
(br 135
(k 6 10 0x7f13c50e7a1c69e8f0589e288a82671fe7e9b14f9e8b526692a08b93066a1373929f310fa4c96b49136568b64ed05029f292a08399113c4b74f081144b7413e94f10288cf482d053277)
(k 7 11 0x2630511132a56fd454959053b9334e49f41c9c445297e92b2229b5a90526294bf47eafc5aa6ce71b038d04fa45499136418ee38b0d173f91d14141cf48ec5c2e6ea0ee7da4c16664d48e8819aa3d6a4e531117accf48b9862bf314f5325ad44608792d50540d25faf7))
(k 6 10 0x2d96f3305b5fbdd0f16e2de4e1322b65b5ab3cbf8da4c9389523e36c31fa2225b99d6a264fd1154453246ad47e96ab70fec37b8532829533c3fb0e1e9b))))
(br 97
(br 141
(k 6 8 0x539cc3b94e971218284b8a739cadfa75262554a5aab314792b4c5370f0fd414ee21c631317ea0a772d8870c68f1ddd6ad10e1e47ea04be53856c1425c955abf4eebb)
(k 7 12 0x43ceb21e1029b9e5d68f20a7b85593b41879d7430b548455c3e56475210a4cfd565956d4ec3cf7a193349d0f47c4490899948a8badfe095428e22fd325523a1c6727955894a6c5393f3f9272533f52d2e12e53a65772b252151a1c75214f5297fbaca609755ccc9392b99a1e790b540962474e22d4b12b4f2eb47bf443d3613a7f1064da5e562745113a445fe991fb2941576b7))
(br 117
(k 7 11 0x2edff1d10624d9e5f88d5dc540b549c762e0b540aacc78a849c5c4d92641c565e2ac7fc7686ad0bb24cab1764d4a0a727755d0e1e2ac2ac78a9e72938bb0443d5699849ab56a0a6ab21e7324d4e1570f76851e56990a749ab62b1b1514c92652499d45562aa992d4559613c96147cce2a4acad8d847aad232424a52ba8951112f1079a89e2719c82c4f138ce44d8a721aa881272f1306921e5559ea4e2efd)
(br 93
(br 141
(k 6 11 0x39aac9f2427ea2a5fa6418d6e3c863a4c8a98c734c842a4d722ad2b126ad081102f156c143c65221e62254b990bf4ee2657eb502ad82772985852b9993352b0495214993987ea64c6a7)
(br 153
(k 7 11 0xc73c422a554cc444c89938bf4789fe24d5a5593e53b045c853cf53226488ae4f17e818e229931c9d20a9ebc55a45d050964ad26b909649bc453aad83430a57e85320c93569151e48aa753229c3295a83282539dd832f10625479274c63f4b51e4c155911474fd2c249c553252463a0c4ea9e0ab7)
(k 7 11 0x4542996d102609e22e48b6349bf43f5720e6a1a1ca1a7cab15682add82a70ab8a91150e1e283112ab1525eb5c16421315c921a99ff55263057ea645c8b924288afd325688522450d3e8117e9905fa64b9a88892c6b9028d8d729b33a4dfa2ac9b29d6eb5053b048ea661e0c72e6a29914ec17e856983151fa3fcc78aa665e3f487a2a7ea656f23)))
(br 41
(k 7 12 0x21d1f331264d91eb50a1a7d0f47bb44c6c690a6423e665a8ff22b634cd24879494c41025b54a3c76b044562248682994f9332653927c40ad55a5f16a4ce2a585117689f2830f16140bb50a2624faaaed152409318793eb57e84ac9f988b5a4aaafd13f154ca54262aabf50521e63d05321ff2b2b6663f50f4e5da710ee9c93e087acccdee10a590ff38ab52e13e850ea4fa64e6a7)
(br 57
(k 6 10 0x13f73090bf4266427edcd3e879dcbf0b9429329b1824293221e7ebb4e22652a4144c96afd262ed5c9365f81e8b271090a1cb24fb04585319a9fa852654f2b)
(k 7 12 0x2b50f2b07b8ce8795a3cbf1dc9b10a568ad2144295b333e8ff5a871215da4c92b2b4b912b999da714786d0e24c87956a5d4e264b50f25b932a72c690bb53663099829da7e8ed33853cac76a6e1e25c9912ea756887a9d153b67210a4c9d42e487958ee2a4b108595ae5366705f40ab56a93))))))))
(br 149
(br 139
(k 7 10 0x10507f69c5479c9c1169f2525cabde665ccc13a9922278ab450d0e49b057614ec1445a613969aad2965c3c4150f4565e13632d2653c3c7f33c4dd360c6b12a59624d4e8f9cbac13339559292ac38912f12e5267582526749c3d962bceb79843a9c5c8cb55c3c539fc224b94989340abc4095678a7da6fd)
(br 135
(br 118
(k 4 5 0x16eeb1214c8f2bb0ab88840aadfad3)
(k 7 10 0x5baec7eaac1dc8f55b2c5b936758b9698fd558571fc9aa522b6829315733659f44e6a62ec97972932dc2727718d26cb9489b34c9c8e6ab2edfa0ab40b4c4d9435d956951a65d956b907f25ec690a66cb9ea641b52634cc6264e624c73b58bb3ac60b2d2e2eccb2ac304f136a4c5d9965598d5a196b1126c11625b8c19a98e0a1e29b2ecab1cc9e8cb7e9e4558fd94b4e62a7))
(br 138
(k 6 10 0x38996f31963f51181816d3a2bd57573f5e67d053569825b8cf19e8b19eeb4799615e4f96e9508b389968f0e208f4a8e281b0aac589832979ccc699d63065233c82a52fd44606a7)
(br 136
(k 7 11 0x12714f030ab2e4f1799ff330992d2aba9e0629e4232cd32acbeae537176ff99c742e4aba9e0617669d06422e4f14dc2ac9f78bccff99cf469bb4282994cd763c4789d451266061174f1024cccc2b499304a99b93f49d57410af294ab45bc5e6fd)
(k 6 10 0x1335dbf429c53d0d824ccaaa649da522ddfea77e87e982a4a2c5ba527fa92234515ca64a8a4248416d1e67d5d824a4ff132b97ea9e3b030a781898a64a77e86083db04b753c0e4305)))))
(k 7 12 0x44429c75a663a05cd5ceb4c8b999c75e633c994146793f3b252264a75cc75fa5acfd1773388c0c79a42444f332e6626cab136cf23c47a9c4d95b2f08f9cb2c4d93955bcdd7172062dc9916e795d89c9e2ad1294c94eb775882a64670aecf4fd94a2e7965855c4455bf42ac995c8fd94b2da70f))))))))
(br 92
(br 125
(br 118
(br 141
(br 140
(k 6 11 0x133511925d87148830976185466308f4c9b4a90da156673189e4ca44ea176994ad542acb10ea4aa46ea1925d98cc7b08959925ddd4e335)
(k 7 13 0x1374d8bbb0d141225d9c536264c195cb4ba8e21572b10246aec14663af99ec9b0cd438a6e10345ce29b4aea2608265de549361cc4f19caf17657cccc7469d428cc7a8838a3455a068a6522240ad6c31d13628cbb8388ea5cbb08164a8c46902b5b08518cb554d44da0f45388a2a34b715f515229b88826eaa750875da5455976939de4dad53331))
(k 7 11 0x27e96c5c4b65e65c64b287b5967e4665a4c43f8bf469174bd36bba2c448ea32609174748bcc51997c9c194c18e85d89b26663170e24c8679c481b08a3988519c5831d978a8cc53525b170a3265026085dd1c81b085acb6631d8382a55195a3a96a5441c5dafd1a4b5362ac3d8ce9b28cb732d1447a862453654ad62303))
(br 103
(br 141
(br 154
(br 86
(k 6 9 0x1192ac558a7498f73312e2053614c9b3db1c2995627ea894cf625c8f31838ccd26eb0631be5a828b1226329109308f29eb68f98e620eb4790e5398ea2b5)
(k 7 11 0xab0bb31a6c28f190914d839c6431a6d3ac92565fad6227b23a1cd924891d0c6914b895a4c95aacce11948a6d8e8f031cad6a122399d663a6d924acbb23431ad41ed36c9b084d9c6aa8518e498bf4e89f94c4aa252e2252b5789fc8482d141ba7e4ba4536f3))
(br 130
(k 6 9 0x244c18ea4229ebe8d12d51582126c190aa49689fbce428f945a3a6c958224c69123e9399860d168f19)
(k 7 14 0x1748d2d45a8959e65da34b5a8acb6b324978bb3cd1a648f35aacb2115225537110c199aa24ce224ae8f19103b592f2a3174986090a910af60aec99ab6b2256a1a6d19888549d6930c663a6e8f2d1764455625e4ae8e45e866305ecea5b48491aa89719c735aaa49bbbd263bc98a5e630debb09395abc4ae8e97286a3b1d371d)))
(br 136
(k 7 11 0x2d49b8a999c24429514a96b032c21314bd36c97584e9fca981851d3a63cce334502b5264da541ed36c70ce848a70ce938187b23dd663649334fc23ebe1269da3c0e3209f090872ac93568933d91f0317e4fd5156a56eb5acd4b285d9d69b0e76312b7598f4326a5954754c0eda4d54512aeb31e332d)
(br 121
(k 5 8 0x9a977072663049d26d766395f05242093aaccc90cd63b09)
(k 7 11 0x4ce6b19099c666a5463b032332d037bae3224e3a5151d11d5660b3390b04a3a3aa284dcb502484556428ccb51d4993123289cd414f519a838d463b0323b0923240ea32d5688ea0a8ca12830fe399094151941aec1c63a2fd0590a12414eb8ca4d832f0b194541c848cccd5e12ba2a62a193599c85760af40c85192332d1922ee8f1d2c227642177478ccd60707))))
(br 143
(br 130
(k 7 11 0x1772f25652d77070a39f976f31265b9331de4daee5f091564c5415dc9c319e62b52618ccb2ac5a92b5b99693338cb152246329aaace64d519126a908924d533f15aa4a8e9f98d462349b0ad9aa325196a52458d0a4cc65224d642635d8438ad46562a312e4d86351aed8f1b)
(br 154
(k 6 12 0x90b2c31956326431141c519115da4ef30e6518146c963a3ca73184ad0a56aa6bb17673192a324d0e2ede621499cacf309799ab418d2256a9c214c69586356ac418c8e29cbf398ad5aaed571b)
(k 7 10 0x9998e18c932ad6a222b5a4849cceab090b799955519d616aaaa657618e9b2ac5587fd4d32bb0ab2eea6a39cc5697617a4c98e8ea30bf3a956254b50eb5559532938d84bb2cab2662ad6abb123b1a3aa3a8e0f2d)))
(br 153
(br 93
(k 7 12 0x29e83c4488a368383fc468646ddf2d1969784ccbc57bcc5395e3fd7d1a9383897c6f2127fa188d98c425267525e8da86993cddf1d2224be36445618386589d236228dd86be4449595b1b15e7fc1d562b49179cd43bd5a485e62b65e2363683c14428de6392a4be3a10757a14c711b4c9be8a4fd1b2bc24562468ad0bf1b43d7c2fa9e41d5eab9a90710f1b4bc8d853a64ad3065e6f31e0b19)
(br 83
(k 7 9 0x11b19283c44152af3a8de20c752f50b1911988a368391344457c651b5691141c9586356c6d573515a8491960856abd093065e2b52b4662218c56d552b3be371d2126091d484ad4665e838a92565698e3705)
(k 7 12 0x3fe362ae2343132b72566385195e5ecbeab1915a5783198f193bd1b1aeff5199635c83a369120e8dcac3fab5573522641cf39093f20eaf8c9492baaac6637050992f45e92b1d23a888bd8cd14518518fe91a4c156e41d11111a2879aa66b611264a97b19579192b446622831351df1db093f57d4344632a328a9abcd8e9d)))
(br 93
(br 163
(k 7 11 0x20e8dac425a344a96a588c12d51a4468a4752746ebe63107429966090746c4d86f51cb56246d072329aa8d921971d25b1146c8ca224b63771499d44bd1b8891b8c87f42460c9c2d6571b8e9192128ccbc13675b6a33110c70716a63c6e5a991278485fcd636f32068c85bd5a63131464c72f3ce4e1624997c26d02bf14646522639be3705)
(br 154
(k 6 10 0x10744456e5e9fc6c8392f11b2b888bf08d399465108d819468708d144b54394e638dd7c838852b45fa8cafa7e731feb58daac93a36f3)
(br 162
(k 7 12 0x2151d1028ea46991822d69917e329bc8526e5e262712629b49de7170de65c6418cba3cc63266462349b136f34092310a4da0607070a7c5e5a2074f2c33f9196197c4412665192853892708539cfd5f8c88524c5f8de5aa65360e633afc1b4e6af09b8b9bd1b1b)
(k 7 10 0x855547f8feb5254a1a372b20e41e0657e3731206234c62652a52d1b40eaa25c84a369b1fc84893112999098d6b2f20ea183fc1e6246c31cbeaa1113aa2e9315a8710aab09b0eaa35f95e45c91c1d113f8318fea37fa652a45c7fc6d1109b1fd325584f43c1d6b2d))))
(k 6 9 0x84c9d1b2371918e465466590728ccb288cb46cc632e764bd0732c63c6e0b352225e899237055b8a30feeb6591111947c6d8f2d))))))
(br 107
(br 130
(br 143
(k 6 9 0x21287a4ea31fa0c6934c94ebb0fd498ef0fe9f519170892b52709242995d89925ca324e1ecb1323f54628e4ef3)
(k 7 13 0x11925e839e665c8489c243f51981921242a795a0ebb226232c117698bf6063f51775889c25e6cf1e62b4cb3cc1d6b74e9266fa08759bc3587775adc242635bac4318de4ad0740aec4850f959273be261d72740d0f2063be4287cac5764e87c4cee1d72740c90cad1331a4d3244c898fd95c3ca19fb0353893bcc52cab5197687cc424d4615e878fe3ba4c1dd26a3a59435587f65c4e1329))
(br 154
(br 118
(k 5 7 0xbb3ac8795648ca3266715dc1c52d33839d62671384b2c21eab9591f659d6fd)
(br 83
(k 6 10 0x5d9564ec3c4ec0c5dc252f0ea318eb4f82dcac1d632eb67b044ad764ada64accf8188d1069f2268faac1d632cf75c444688d7590f698648d346cae06fd)
(br 132
(k 6 10 0x304fd1de89956f321ecb20679a7444d4628da644d5655c1fc9394c3c77cccad8ef99926d365ac4819131ac2bc89a5e967b79b3c81a4611a97ccd437786333cab26691a360ebb)
(k 7 12 0xf31d6658eb79879cfd5609387b2c93bcc4659f0334e9e7d1e63cd3e075cad9ec115ef349821d3ac113b075d9134f46b08ca7d3a58cec4990ebb51895bf440c1d5619f2b04fa7626a320ef31134649d4984ebcd3eeb0a358b4c4992d34d62cb1fa12ef328ccb8f8519a64ad5f111a7075899eab3e879b4ceb119608a1c655abb0a94993e244d358b2cdf33))))
(br 170
(br 126
(k 7 10 0x45c14f2b81a2f210ab4293122e539332b5d89d977036792b12acb76c7467881a57514f54e13e891be663adda3ac55b4c31951468ff18d32bb42c64448a30aa608559266584ccd0f65824d332b2c6608a329cff84ccd760ba29d1a7693f42c65d71f)
(br 121
(k 5 8 0x15f2140c69c5c2bca389a2f0908bc850347c81ccd264259f1d)
(br 101
(k 7 11 0x44c75c5c89c249582b4c1549be5f0f26675a1e123247333fa7cb784851c248b9410fe6584ccc8bbac8ec3d271f2667591345da62b499a2e85264d387899a1f4334e124251743e5ab125a9086f1a69987869a86931dea38b92347c24ddf4384aec4c53389838d4517758919de55e86a32ec47cfe5b8b09951777cce12ed)
(k 7 10 0xa7cac8192b699d6a711981b3c95899a466f0c6858caec87a421ee124850f425564ac95a9ccf8190343c999df092122473d87a06c15d876a430f44c3043aab453a167a76c65d74312b132b112143e56a7698ef34c90c643bd19998ef909a7171331ce322569969c3d76232ed44c10aad34ca94989911e9311eb151c5dd72f))))
(br 74
(br 118
(k 6 7 0x12743c3267b092caab1328392b888959cdfabb16e7e8f15443c67a672632d88bac78852d46677e9071d711968972ec7e94177a8e12cb)
(br 126
(k 5 6 0x11d27b174249ea6490a3acf23a888bb3ae3e4451d47e6647c99aee1375)
(br 142
(k 6 9 0x55adccb3ccc11966f1e66592b69a3e67857a5a69de4779a7215da6460a42286bb67a671701276199b2e3e23469c1ca1bbd7709)
(k 7 11 0x44449cd309365c3cdf4121e1e2a343e3e07f49c0d9e25ea1c3ca1a0f21243115da64789a650cf341e4219e235769988ccc446a226449b051190c5c24e963da06275e6698d33cd5625ca3033c7d464a517252ef879a6936594326527099b2d26ef20ed31828d5dc2434d074e85190924e6687b2ceb8f91122e88bad9e2ac8d1826121e8ba1221f438f92f41e4641dfe08d9ecad3188a65772d))))
(br 66
(br 158
(br 178
(k 7 15 0x485410939deb19098216e9d07518cf35896e43956a323a89a4cc244cdf33242888bb8182ad6e69c1d119687b2accb34de2992068891f7ea9c818cb1a6bb83855bce4e5044992e51b2e3e1e6a324ca9aac8fb2e2709)
(k 6 11 0x43c1a665c3d07589821769d192a1a5aa3113464c69330ccc4ce268885da346797683818ab2ec5d926cb87a64938ab679073bd762a6bb07fa989377b2e3f091a6818c142503a18c17597aa7))
(k 6 9 0x41c4c94e84c7c4666649d03287331761770399c66a229ca89a7339886490934c9d32ccc29e0669cc6cb1d2128799626622838cb40c679331111f5197669c1eca10e4c956206b131cce332d))
(k 7 10 0x4c9a6f30af939963c55b132421332169c1c147277999649d1f60c2478a421971f848a332ceb5489929da71111f1338fb2e122642acd34ccae222ec659767f0a31965da668ed383cb44e8f349851c7d3d8492d0cb3f9de69bc53230469c454f1d))))))
(br 131
(br 93
(br 143
(k 7 12 0xfd4b44ce7a4ce5a7ec24a72128e9434243fa8651a6691a665a7ed945193e5590646c468c12b5573353cd4519354f81de67598b84d9497ea053212131c6c236b33353c1490a62247098e82ace68d13191a6e5a136f312aa32b66a1614c4cf23081338eea310e19d3e0be81559cdfab5)
(br 152
(br 90
(k 7 11 0xd34cc25c7b1fa849fc9b4c8970f6a726d1a51d3354426d32ed23a91bf53f630754699e55817cfe69a044d8bf234cc841d54633cd33db2448cce4d6121dd1a09f91d44ed4d88148cb6a36ed7e895205a687)
(br 118
(k 5 9 0x2369689b48de240c2fd1a3f53f2346ccb4511a4251b3acd45193246c677eaca32c994399295)
(k 7 11 0xa32ac96a8a7e88182a7ca8a7a444711566791a85a28ef34e0b17077cceca4448510226c8d88992759e9fa0ea38bc469879d2eda8d0f348c42b4d364f946c99ac244693508d9ac24ea091d14b28d4293334e0aa703ac8cfda8840a236312b91d467a0e24291148cd34acb6ca1e29b23491c847121413717919a695a2827e43471a699a060a99)))
(br 161
(br 26
(k 7 11 0x4897c9b1da830489cd562344698d36418ed2d4993dafc558f622427a34c6a716a3bce216aef0c705909fc948952d636254b5969193b49192d76c6e8a29d0905f8dbb66a45e0a870b5a388dd1490ad6a24b505223450be53cd6664b44391b454d5da9f)
(br 44
(k 7 11 0x88d142d4a7908ed2d4a78dcd4414b5969099a91725a82a6482a9c204caed0ba4cad68b49129a2a0a51490c1487a428dcd54e05d48e53454162e4d6124d52d1637e91b3f523291fa4c8993f6a3215a9291e2389833576db454622849174264207f99cb523b291148cef11748ea248d179083a8ca9f60a068a43cfd246f148490c266b3d)
(k 7 9 0x42cf42649b8dd145a9db35117136ed679095f98c4e9564162e4f443edb3584832a7422a45da26cab5a9dc768f6468909ed325587b64896a6a76c6c84a5a9aab50e952421833330a1210ec1769115a94524295242b5415329f)))
(k 7 9 0x99a2ca43bc4cb4e663b4b581cb47ea7a3b4a8aca992a2b5968b51517e982ed4266b230b50c95ad265a40d333b415efd40ca68a15130503459ec5c4b5452d6a228e5ad1499cd6c228f0928e7f94f91a64a799291c5e7b21))))
(br 101
(k 7 12 0x8293e151799cd2f3309939c6c2d4994b92b4d93f0f22e8484f3fd32a30559ce1e4244c90f559454d5054b53f333f83fc143faac988fe9b69843e7a43e6b091473786f8f89aab4fe21dde514fd4d4ef1de6f2623e9de1e0cb4528f054d53f3351ac447e3a13f237e909131489354c51f4fa3b4b5184c52226b1f95a5c48a8c1950e4b8fe9f999454d428c9f99cc498a5a9ac7e36ed)
(br 85
(br 118
(k 6 10 0xa28c19ac3c1490e34f40cb61e0ce60cd529446560fe818e9452d52b25b1d98c0c96a6219ea191e19e3f350ce47ce73195850edb355161e1474314e67cc63b1b)
(br 103
(k 6 9 0x4d5092bc5ac3c2d6864d626578a1c3d1d39c6c4ac5ac3d0223aa29c62215aa79f50929c9890a4795ab59ac0c2d6664449ba9ea5cc63a23c47ad656d3)
(k 7 11 0x45d090ad84cd484bfc3cd2b34cff4c8f38b869c3c88a52f384cf443d0579c7c968d34b4fdb29111e63f65669a068a34e0a11e34caf3ecae6b331353061e0c73523a244ad18e6aff10a2147d0913890b1f9a8852456e738d93d0e6b710a3e885988ff358190f23a53e1f310b595a3da6a7)))
(br 105
(k 7 11 0x3186491e638d87d25883244c93cd0f106879f4f73322e16f314c831abcfa28b331467d8d882a649aa0b314dac482a8a4ce6a2643a92c639e875414634788d2642151a4156e4b989454d4415454d4c68f28a4d48794cc636234994da9c3d88290278a227b3e88f4c420aa28c99aa3cc61f4971b53845e433d11a42cd52d28a3f47f84a3c429454c90f1fca9216128bcc536cf)
(br 77
(k 7 10 0x5f8ed98a9c849db1f242849313c5da67884ac4a726aa2bb457b3e1e21e4fa62a733c4d545478cf98bb6371324284884b3e1ef322e425624a53d2529ecc54e1ec3dabc5fd0c4696a8f05729c5e9927f5fcc5db03)
(k 7 11 0x2bc2be672b13d1927d9989a96b03078cd4faaf679ec4790940d7e0ef2dcfb3321e81a9c988c984a1e81bb4f62dcc912c20a20a7da2ade669d11e5bac43251e5bbb46496e3188291220a6f42adc9621e569f5313da9e36a3))))))
(br 119
(br 101
(br 118
(k 7 12 0x1633044ce2e4cd7650cb0cce3b0923228c931949b0eb19aa854cce9b25c2652e939584c81947151d0d3749d844c96e49cc63a58c9713347cca8ca8c58d464ba4d3e27d1907149d0c4a857dfa811d499b187538cc5771b)
(br 93
(k 7 10 0x12d46497882a66572125f0913b69852e13317984ccb53da1c3c849331b155409554992d093aac249da87219ec5c25c7f0fe4152e810ea5a919829bd3258c9685f8d87353e13431055890545c755acc52643d172771b42495c153f3306f4d89b22e4f612a35884b5093f98c9ea0a18e5a6f4c8b1a8d3321e90bcd3e20a90d8c416872d1331b26611273a1c25271f)
(k 7 10 0x12d22e8794f99b4c878c7a196153cad99c24989195048a2aa91438aad0e431b0b5879331325ac3ec621f43968ad4750f8485abfc5abf43e96b358d8a196379c3c4660a9696110e3acf443ab613331222d509568ea94863bfd331b49c7c4858e13e7f28e6613228e6763879190937ec5c519270f698a2c5caa8654668a9acce3623e43e53054d4519a64ed3587cf612b1)))
(br 93
(br 121
(k 7 11 0x45c8da2e6b1334a6368bd5424293242598785888590983451828490952e43558bcf49091d12982a3a9ec9e120999ec861e475451272913a60cf62f4323627c6f2aa82a661e55442d162e1d44ca54852aafd10f46d3646d274fcd45956193c16133116a27ca09bcaaa6490ad61e49d332664c9832182a2f1f)
(br 141
(br 143
(k 5 7 0x59467a764cd544993b90ad4379321fe995acb44f8de2354e19e49a14a32b56b35)
(k 7 12 0x1da5a98cd34cc264ea5ad248ba125a8ad99a524cced8c9290ff318f6264e614e4fbfcd649ccc319266087158d32ed95d545aa2e15f45c976325657d09b09ce6628d3521293948771272b0957ed85db431da45d29242389d5263b56212b3311a11a499c5453292aed11246902b57e8649273316a4db3d0a053999bc5aa0426eaa4a91d5aaca9312a4ac9b5abb53331))
(br 126
(k 7 11 0x1191931715e4c8edb19cc339823b4f62d51731d0c2d4999891716333a663e9309f8c8a49ac90d544f5471f121aaac34316aaa88982cc61222e8cac446a3282aab21102416427b578484ca8291948828cd52a9f12a990d629a35833322e1fe3dccc33cacd608182a64930f64cc3e62d3)
(k 7 9 0x47d2745c49c3c3d96249d2709044c163e22562126f1287095689892d1a721aac5c2fd2a5ac24484d398917257212c9214ce3f054ccbc27b174666622f559591f9784ca672110593c24a2a7b170534fc3e86c1))))
(br 105
(br 103
(k 6 11 0x4742432b53b044d853a2e5ad145acd6564249a89b98a1592127554c49923e3b1b1362d4654648ba6c2d5264dc748cb2636fd1365a921829494f4931558da6e12f3)
(br 88
(k 6 9 0x414a310a21666554554d63ea166b1b0a39a82d9f445d1995917465926b428538a633cae0afd26626e1e097359294dd162e4f6124860af3)
(k 7 10 0x9995bf426c4dc3eb62651795bcc5051e28c9b988910ba42986aa595554cc6c4153228c51b04649353e8894ad1947c6cf399a742ab1d137054c87541582087265372327a4153264cec4f62e41532649272b7e8852644ad0e930488fa44ad47547b241d48f2648549ca636a7)))
(br 121
(k 7 10 0x43d1b21e43e7e26e1243c9b2432b5794950430a1290d563643d1b8fa4c4244260b6194a3e16ec11365f87d57c867a9d131aa84d90aaf9e88dccc4dc5e8a12149a6451ccc9089b94c260ab124e1ee6689825c93999215abf63627c98b1c98a929ea5c5249ad56369314912f558da6e12cf)
(br 81
(k 7 13 0x4ccf69d15b0924e84cbc5b94e4d5dac12320758cd15358795a555318e935585194e88cd15355892d4d4b12325153598c3c5853132c744c8855b8b715b35588511745f95a5b21ca1c852755948499635526643d325acb43ecd63e47c9aa3b6109531cee2444b50ec73291f4dd5426eaa4f84a4cab78ecc443e6a1c4b127c328ea91aac65db1b)
(k 5 8 0x1090a7a2a6a16ea70b690a4eaa31d9e8f849abca2adcaa931a29c45aa65db1b))))))
(br 137
(br 158
(br 101
(k 7 11 0x47c4f9e7090993053e27cb12a260bb5e22aead84a8c5693e768ad27d4627c47d3ec111f4fc24ff331822c4932dd3584c3c515da2c44fbb6a23b582eb1564d946d312624c78a64fe256879e6ab0fe45d1e9b2b50a07998e3e9b266548ce75a4c75a3c4ce3a4c6568795a7f1338ea1e798ab2da5d2a21e79aac2151e98a6e8af7)
(br 121
(k 6 9 0x212cf0b77894b84a8c4d61255c5ba6a7d90abc579462c557270cf3b8cf4fc3ca89822dc9f4ea2eeb0b616e567592b3ad061d68122245d268d2dd5643d5151536f7)
(br 136
(br 117
(k 5 7 0x18c699d4ab33ca8a8b170478f65b4fbb433e8e33e5609d3d9d53ea7)
(k 7 12 0xcf19f4b4ac678f1578ed29e061fc53d15ee9b067a3e4fc84afa589f13e7f2be663b4a74ac5399e3fab45894e4659e3fa7e0623cad266ab895195da1d48553c75eeab0631d499a38ed11f78a663a45c31a2f096487689d484fa6345c990b63d9d53e1db1d23e58a7d56a313a5399e7b87b9fc42b3e621d44bb252b3e8f70c655a9ccf14e7b9d51ed3))
(br 151
(k 6 9 0x1c6aacf1132b0b7bd846aaaaf2de069b0b1325122fc81a9cf62250f4da8c5899e2653622e592567d10b315383dccca733d1ed315a2dccf338cf2dd3a33d8223da6eb)
(k 7 10 0x2124c89329d0a8f12b3e87514e8547d142dcaf2fc8ea78851d54e0ea9376d542744d9d6559c4ca4249d136f7146994a93340cf726629e071d09b5e9570f1d6274f75eb250a19e5fd2c9b2a243e12ab1e28490955a8c19e9d53bad5a17f4b16e274ed4fa8c5b99e29d3eeb1038e867c0c4994f0fa79354faad8343)))))
(br 118
(br 101
(k 7 10 0x23a98d2c60ccc99a6b0928a1364f96cb08752453337075a2a6a71a889aa7d82eb1313185857f3146656514a8a5446936b58ebdc519350ee18c7749d552213c4d5fe778e897063758ce49a3e561d53f1b)
(br 136
(k 6 11 0x131027cb731d7c5aa64cfa395146ca8a36b595d9414699d452a28c46e5698a6eab2067ba369b5ac7426cca8e92f0b53dcf1b391ba1c7446e6e9fb08558914dbde6345)
(br 96
(k 5 8 0x195610a93ac5fa8c8ea9e4faacea28cab32d543ad7e235551265393eeb6794f14946a7d5735)
(k 7 12 0x4a5450f798909aa9518ea542fdd62bceb43d3626ceb5b91d3250f0de9aa127b23a648a7aaa1e9b23294838d54c9a893aeb51cbc94931465356783255575820d456acf10f24652b716e8ca652618c7528a554c975922cf12aa2adcaa9225aa65362549109f0ea40ad6c28f11e7125227d2b988b58ea3299559354bc4fa529a8409266b1fe4fd0c8f8ed842de3a6493f311294beaa9ac65471b))))
(br 130
(br 103
(k 6 10 0x13aeb26c4ed0c2d5025884d9a7490ab99c652226c95a3b61428b523255ccd0956c6ca2a6a426c21529327d171d624e36a726b09aab0403dcd6362be4f615a93110f60cd612f3)
(br 143
(k 6 11 0x31d3329279c3d2710f558ad43d97091466395a798890b7bda4eaa28cc72b4f3556522ad752343c4915a94e5550f84a6c57d4611341244ceb7a48584ad184c149957412929129e6b1b)
(br 148
(br 78
(k 5 9 0x932dc43cf34990f3cd6e61075a365bc65322dd5a911a65b88ca4cb74c95ab106b23d6ec1)
(k 7 11 0x16f0934c5b9231b16ec11964d96e23e662dd4e0de53a1451d0f37a65a614f1b3cd5e554aaab612b124e8193187831e1ef3578a90a91851e2fe86136612a6f24515e2a54e184a94797e5b8d9432dcad14663bcc569e687cc41fca331e6e46c5798ef32dd561249c79c24a72b45f95e3ad1f192f69a8a72fcb6147099bd558293))
(k 7 10 0x8da6299236a70ad26e630907b579a64ac5ba6aad26a69d245693e23c9f48c663624c42adc55cd49f11e4fc65822dc9a8ad4d4fecb2bc5565ed32331b5891b50cb72365bb4c2ba9f4bcfa3ae860c2588d348c6cc147c653b33))))
(br 154
(br 103
(br 121
(k 5 8 0x24eaa25caf43cf7090eb358af0a28c3618d8ada8bacf6b5)
(k 7 12 0x27453a125a93675cbc638a746848cce3234d920c9bacc44add6559a7615a853a34c906349831cad5669ad50a2ac389312c4918c992a74240c73126e4dcf75175956b556c6c2bb0346c1d51e3ecce3234c819a6a74259215aab256a39478daa2eb14e2ad1ed35ac44698ad1d677244d30ee47cad4f3e869d56120fa5b2ac549194fbac3ab4d4ec1))
(k 7 13 0xcb14446d4e631973b06b288b131858993616989f658d332e762328f13f1b11e8d99656ac5573305597e53b0484ab68611e56ac45beaa5561e8485797f2b244aac3cad5aa4c10a60d7e560ea93a395a54e1ea78d8878af848a88c22b523492bd6a9379ca44cdd693853d56f387879a7c932ac1bd962b557330f315aab49ad45192655a9e371f))
(br 142
(br 90
(k 6 10 0x2630f2662c2cb19ef390d44af14390922184a1c84914d9522ad4e152932ad9f1b1e622279d455623d313cc98c45362a44c9561fc9b2fcb75165bdc4784d91ecb7b91b4459ed3)
(br 83
(k 6 8 0x40c51a74f734c28cadaac6c579ee608ab15e9b8d8af126c11524dc6d4625e60d548f699d446d561dda64be2e49860c3c4e9830346e8685)
(k 7 12 0x14669c6c254c65e8f755adc4a8cfaa895156858cb04232549d48faad26cb05b8e3434653a69846cea930549d526f7659bc262f747de21bd1a222cf22265bde3246487c7c698c749b3eaa1514c5ee8fbc48193a4c5ef190909ad6e4da328f89b24d9f554291f15e69b3ca4a621e3794668aa8bdd2a99143908af276668f99e3cdef17)))
(br 123
(k 7 11 0x46c2d61ecb286c10c14696e50d36f311a64855c9de64dc5a8c9156f13ec9c4fc8ec311286156c11d655c4455c6cfa4ad0f32464c5cbd2ac558cb37a54559478889b2ae364ad47659d51f1913e34c58bad9226487aacafa6e362fcd33ac539329b2ad6e1367522e2d5175fcac4995624ceb0f6594145de731)
(br 103
(k 6 10 0x9b34c69cc490a32c10ba4f84d9749faa9924cc49a8e998c87595669cc5215ac6c23457a6d32545215abcc798eb34cf35a83dc9c9b34d9229c69a364dd1e3311)
(br 148
(k 7 10 0x3ad2626d5e16e4cac5a64ecbc5d4ce4bda6cb11911f3358842add4e15e97a8e750995fa448cc3d271b10f3385d16e4da64b58d91b16a8f1f44dc855e46caf5893af317e5b850ceb4b14f5ba328549869a32855394f2bcbf275e6c1)
(k 6 10 0x4444acd3aa8f188a6246ccb8ca644455e69a36a71a68d84c93e28ccb34cea98d1c4e91b539a6c9888379d45597a4451b3aa146995e5ee36b1051a7ceb8889f43d5f8da763333)))))))))
(br 140
(br 101
(br 118
(k 7 10 0xa1a8cc70a32649f3abad3311a48bf4176714688fbf5220e255a441dce2a33ac6c27ca3075baa463735176136bb26eeba8875a7e66176ff13288bae5a4ad43157337b847cac5b91f55a44bb14347ec649a7e3695)
(br 139
(k 6 8 0x1333ac75a1e2ab333ae3e9308f27dd64ce1e25f5543da6b110e4ce424b4d3989334850fa181bd83334852d8faec23a56cce0a13388cc458d0e8af7)
(br 76
(k 7 11 0x4f47b93d87d0c43e8696a7b1f13150d1f8790f4cdee10af72ec95aa71f9693343cf78ea546997647c6392abb908758d813e7596ac427cdebb12a9387d545d8bb8d898c6c1d53e63aec4ce3669ac61e1d450d8e95c3def45099ac51f11f37aee364752b28b4347c99cc5ef05)
(k 6 10 0x20b1b2370f21f1f1058d93ebb20af70b12ee3653c8ea3dee2ab292f44993e758793b414bd0bb82a7e3e414878750ea8fc1552930958f91f23deeab10e498fd488c747ac43292a3a91b82a7cc333))))
(br 117
(k 6 8 0x51427cab8fcd47bc14968bb33eaa33c91aec5da56f7a285bbde0a990ad5591a3051b444ea16e8dca4f782a9c28e5e888bb4c5faed)
(k 7 11 0x9095a47d82888712b4a70d64163e99262ed7e94528b27484262ed4abf646bb19e7b87353856c1482a9c49a46995d8a720a99063a4e0a2ed321d54f290752ae6a126a72660b1f51c6c8d8889d4955594329c2375526cea26d2a995d828d4f3526c88935a1aee7a1829328a3051b2de0a26cbb46eba990c12de0a304eaa745e524f416d331d26c5d91e266365bd1417743609438d92b5bc15ef03)))
(br 130
(br 132
(k 6 10 0x5489f2c5faa19bc4d93b4c4a4ccdfa26c7f18cab136b12422eb33a0a7e86810ce3f91b5482b465aaa93337e8a918ca0a7e8693266b7)
(k 7 12 0x2d4a331c2c65209395ad66260bf46397660c844acbba1cb42d6564ae8658cc179c3c505e6a187ecac4096e8e89b5d98c18ca93f65693a5a5af714628c56a4cfa26cb74c82ee436d1522b4c7411563196349cad6b1b0f1a48498e4bd242a49969e46c78d247ecc656504588b778d247ecc55b33))
(br 90
(k 7 12 0x244e64ade6970fd4488898c6f5d91176a6c546123cdee1fc9b18e31d0e5a4748dcac4da45da9911d799332441fe668dcaddaab1ee8da1214984d0d518e854c6c31e6e43a43439683395b1b15a90a37110ad559e70f9a91d43d370ad2469663136568999ee7f25cb1a969099e56ab2431726a98a6648884ccd17236635694b3dc318cf1b95a1c19ec67b881a8bcdfa93)
(br 154
(k 5 7 0x99c6c07560a7de70f2662c4ad2261e16256913338d9f427c9b4ae36ed)
(br 170
(k 7 10 0x32985213b47e8ed8dbfc9692d30642305217ec5c5491d5b9fa1264f1e69f3792d3f4fa3052d46d330f0933b54648c91a6d764ed8e0a2558933aaa6668d85d22f3343c5493621cff1fd5a24c4fbb4cac7a1844a04408a2ed21499a460fe8130676768815591d2671749995fb09)
(k 7 12 0x12d3f44753d7e8c33314330563878a5aa2f78e8308e70f96a643c6c61633a9fd76879fa58d0f968f15863b0911d84933888f17ebb42873d8785da1f3d1e23c6c31d84a141f4ed7f8f73f43de7a992667ba36ed8892d4f475099d0e7a7eaec4292a4ec58d3e63d0d3332c761365)))))))))))
(br 86
(br 125
(br 138
(br 176
(br 96
(k 6 10 0x11eef1763ce7f7b49c093549df1f9c94709d779e73f91849aa42bceaef9b9374f44dd274193a8c7999e938cf778cf2ae3333)
(br 64
(br 121
(k 6 8 0x2473f0fe778c71fe4f4102bddf27519272249fc8cff3d16e1164eb1caf4191d505df331462d93a24e5b5793f4593328c7f2d4b335)
(br 141
(k 6 9 0x26655546711479c8a315667b1cb59a88f99c4c4d9562a49b6388b26c932ad6e16ac328c5196a935799f3716e4d9335d8a9a6ab54995f21d46ef)
(k 7 10 0x4fd374ac2bceb23116579df3308b77ad4638ce126671fc9195f3be668b5b87f3bd46250e218689a648f13355a8cfe18651cdc3f95f134d8c72bc8b2ecafa0aa3779642de661d63fcac63946578ff2316f3338875cac57c8c5496f334fd0623c5ba2caf13654a8cc733c30ca323a465a9fe6f11)))
(br 88
(k 7 10 0x971fc3790ea311e3ac33dd6972729aa8e362473d4d451ce53a630fe0fe9d0792d86375a3cff5b89ca6a9bbfd964d4a33fc8f1e67f55a2c0cb3fcdea208751916cb9a81c52f1b2743fc3abbca282a2e72c7)
(br 56
(k 7 10 0x7f9fc2365ba5e663fd1b275d63fd4663126157331fc5fbad328b06599e57a4e3614e3fadc3ad96937f83db3c99a4c0ff3345926b74eaa426d9e18c99bcc439e6a54489bd545d89d2eeef4122691ce532c7)
(k 7 12 0x2dc21dfe4e98c8c9de2756ec70eb8d8b74e85fbad1625c8b1069d2ed8e9903dadcc320d3a116ff32c4585b3d8eb28d0f1b5384cdde57c6c8da6e43bfc9d49aa411663d056e14f2b4fc3f98f37a888726ecf24c24d9e750fe6792612665ccceb28cb5539a4998b59ba6418c655392607b75a9c834e9455311)))))
(br 140
(k 7 12 0xaca4648ea33f031d336da88c132448d36899fe71aad1c32ca7a9a8e56563351334989329d3247ca323f3318622c7b4c90ec74483d91621d46891519391f3be669314628e4624e66a7388b70c6c321cad8ff23cbf8992a9d10e21d7ebb0e2899336588777a4c21e462beb1a1cb1aae6aa7488478de57ccd8341)
(br 158
(k 7 11 0x67baca3274ab0fe4dd464ddd6812be779fe0c67f3aca31fe8b53875a3ca32cac4479de27433e668f2acfe2be24d521d5df3751b0432cfe28d331643fb053af327e8fa6623aa3246eb4cd3a2dc3f8af998a775a3ccba985bccc4ce72919967f0b6ac7513f8b13253654a8e6e28c51bac6488b18ca9b8ccdff11)
(br 141
(k 7 11 0x43b0c1c6a26088761b3c458cf30cc64385b3d8a337a9c33c8fbd8cf2bc8123ea2930814a8af0ab9cb3c2acc7a8c7ce2204912acaf2c45798ecf9b8519c4b10de9153a6c47d265891332c4ab25122c445a454e2665fd7ca0bfc24cce4b98f1f38845889afa3d1f10549abe6eb70cf24d220a343964715888b28d8228c458a34cd02bb1523889ba8d33408a548a4e82ef)
(k 7 13 0x2667115640847bbcb211eef60d4ca0982548b22dd0215f5b9df334589b163a0aa55f16b48d6235d26ef51828cb228d8281578478b13fd44a91622c4fe8b75cdc458913245d9d671318459475f77bfc4493720cef4086795f44cdd222dcef5885195e45ccd233892307f38a6c22d62ef2cb1c27f234cd8ef3)))))
(br 158
(br 117
(k 7 11 0x5399e2ac8f8c8ab17e9d112cf899197fd0c182cf226b147a6e12360a546496267cd53a2c5ff2f1569b864a3c8faac40992cf899ff390bb32cfe5f88fabeb7ac4a733d1e11d654e8478ff3326b3f47c8f90e38ce5562a4594f32d0b752ce5ff11)
(br 129
(k 7 11 0x48d1119f1307f67857cbc3fd4c2ddbd4e8f19e40a2233c8344d622545796f130b73898288a9e6626a81186c12c5469d26a3f893a26a793c7f998bb304b151853afccf1fe0e14f27ccc9fa8c7f88aac8382d89e164feb129e2337)
(k 7 10 0x196972bcbb2965ed1f9f91d1fe55c7d767f2268e93f8fa8c32d525b8bb28ccb7792f4d6262acff20464b063a1fc7f83faad6ea54d623330b1898ef44ca08a330d8295227614e8b12ec6088f58a8c45eb6899fd563ce6e4cca31025865ebb1865d8ef51ac5ff27)))
(br 130
(br 143
(k 6 8 0x31c5197699cbc5d956544c1b0c9c14f5118f619a83052621d764245bc4d1355a089314631ea271112a726663b2e331b)
(br 103
(k 7 10 0x1034cd3918e75a0650e673104bdd75198c5c9998e9b875b06c22ac55bacc798c74565352752f41e6719099d44e226e9331c9b18e719c8214e3510eb31ac66a1c431ce33913618d6231ce335b093512644c9399d46331b)
(k 6 9 0xc727293c4d191d631e6a32eaa8cc6c638bf8d898c5d19156638c741c9c2c69117ec7aaa331ba8aec4fc6f23caf8d8c7475139889d26a47aacc7175a0ab22c6aa4fc6f23cafa8c6e3333)))
(br 154
(br 103
(k 7 14 0x9c818c93a9a74244b199d0e3247d3f0a74ea7f61226c788bac1c6c213b2f8993331d078c84cc53bad3b61226c788c0c648c92a56a2a4792258e26c9313649aa622176558af49ccca186194e49a26c29caa2eb13625d433db1ce24cc4db1c89bac19d26319deb54093312e61956c71364794eeb5882255131ad4289624a9515ad5454d4722c65231b)
(br 143
(k 7 11 0x3cc3fe7231ccb4e53f27eab88bac32cc6518cb29d2631c6358d5361913176630b13a8554a264ac4c6a316a478c7438eb31cc6c3af8bb798a313938aec9d027d4d26a893a9113644ca731825ce3559c8c765ac5571b)
(k 7 11 0x28cc746c8dd0c8dbac5118e8d98c8ccec63883b0dfe3fcbf8d91b7989d22279b1c4beaa30ebe79c6c93838afe36aba8aec559fe122ff2ad4e5888124418ebe18d56a72be55ac63629c55bfc5388f29c97a1cab75c44588ef4ec4c2ec31a9ebe7993f3fd571bb082be8758d771b31c31e2249a7447aac6388f55ac63333)))
(br 142
(br 103
(k 6 10 0xb555419319a19514b6220eac716b619cbac609614e8a7c45564c441d0d8f0309b3bd0a5a831d924a8c7b296b430a71c6ca3ad2a5ad46622f6a918238d0cef05496d2626e8e26d923ad3338d46ab1b)
(k 7 12 0x8f2be579df1b091306aaff26e57cfe555feab077b24b72ad0a8ca74a787f3be869889d305438c848b1d1b3feaa2aa8130446cc727260a62c33a90746cb731d7cb0a6246eaa99a39610bf98aaa5ac6c4189965b1caf9435faaea2bb16a4cd51306aa272a92aa2d6c351465d60a37f9e660d864f1f))
(k 7 11 0x31c18f4388a37331561bc93a228b9fcbf63aec8da0f1f0a95a8eb0fe4db1e6e4185a9371b4ab3c7f8ff5d8c72a277b3e2e25e7f9debb12219c975a98e4d9decf8d8c73fd1b8fd548f860d4e665448933c63ac4559478d9fe75aa855b04489821fec13a912bb1fe2668763ac54b19))))))
(br 119
(br 93
(br 107
(k 6 8 0x26484840c265227a8ec3de34322e26431c5e8625278c5caa90f13b0528a65272b2123049122a8194858922934e840c7428946318754a527157f84ccf56522e244812d8499d4e35506f8ea95e333)
(br 143
(br 120
(k 6 9 0x2133d4142d53331a524ce0ab72768284b8ba944a5194b6a64ce7a4644dcb53d3193d20a7ea5b5341a6410f958ff99cf5328b896d8e0a93)
(k 7 12 0x4552931cff14e4cc6c29c8d9e66f8aa74539864c89ea2a7955612236fd2663cd8628c935ac544f4ca8a9155a9330ff3b4a6aa82c25036113b2dc48a4c998d91b1145b9869d932717f851b0ca1a361fc8393a658e43ca19e72d45441465cf687091271b40d044ee364e9fe455054ca2e4e4f3619154155584ac41be3628dfe45c41546419bd6220d9e1fd430eea33cd86c1))
(br 161
(k 6 9 0x4153d1e31d13a4b58e2129ec75e30f27a55484c75e249c84d56531716a12d47458cd4c645d2763998b2885aa9099ade49aa76531b)
(k 7 10 0x42652f311520a8ac5e9245d153c67a14c449bc7b8cccc2132979865c647fc54948c378c5e662d440c5c949e27fccc38b0e560f637a44b1204244812c666146818ad8c2ca3acb6664ad334e62a718d8c124499bfc2c49199b1c4a53d958489dc831825b22e8e9c666f108b608931268ad8d221dca333c459231538c6c8f55))))
(br 101
(br 88
(k 7 10 0x23f554a44ceab192724cc8fc26530509328cc7878b1a7628d0f338dcd4465e28488b88ba8ccb093c66624ca31232dbc61f3d12608799d8d09518aaa2e527f84241f50f3351d563628c48d2f4dd33aaa2d8f15)
(k 7 13 0xff1fe3fd32910d7999fe12a51cdcff61b046b8c7294c3084bfd4699a1e4258e27ca38dd04999464258e27ca38dd845b89eccd3e41546f18fa244acf1878b0c548aa4448ca484a048fa12f1999430812450f550e2488913ec548496a253534b840a1d2951c7e3693))
(br 97
(br 69
(k 6 9 0x6090778860a3e669d1093f5271197ea6a82ccd1e246fd1179c9fa45e1333aaac431cff7e89d1fd827987f2c4c11829d4784e4f33fa0449a449b9fe47b04958ff23e66247399bac6ab15)
(br 77
(k 5 8 0x1232268f9fb4b1024e5195893a244b1948fd02cce4ff3d78c3c2762a33e26c7)
(k 7 12 0x10f455e6870a6a1955799fc4e8aaca432cf515589136785899e8131c9d8fa8c4789d2aa931e2a75785864e8f20af111547abc972b12b48de28788ebfc474fef127a2c3438e851a32c19a91982a76662128990f95a4c48882a928cc9d0f60965415e29d94889a8c23ec260c9cc7678c71e623ec28118e4e84eb1d1e1fccfaaa449b9fe274fa47b062a7b)))
(br 121
(k 7 15 0x2a4426aa46c82c26c281246529326a2136117ec19ea744cd5e2bcb704acb6af28c8b4088b48a4e5222c8fa8c47e8214681246921c451a06aa938d8999bc991ae8b28c206c260cf53a14622cff4963c542662a4561244d1b10594c248d98e5ac55020fa4cc54b54889f08dc24f6972364dd29129aac6e12a360b3c4260a43c94c267a14b53d175508b94a362aa8b63d24b0cf62ab1)
(k 7 11 0x11512f8ab1c4a6825893d78a0f0f19e0e3558a89a8a7a0c563f1b1265883dc259e24cb133ce21e293212b109ca04b184847d2d82cf2d89f1bc4f9268b26c0cb096b9ed3a274a70aac55294088145caaca57e9315584a3e26b5599ac422b355a8c10c18a9948aad6928c85a92984a0453a444391e26715409353ab040fb3345d098a8a74266ab1aab3e36a3)))))
(br 107
(br 138
(br 137
(k 7 11 0x1d7373fc51a74ab09d51956071b0cbd160c64fa8c648ff4bd262753e8b608ab65ccc4989327d960c6932ac3cd3a9f3e8949fecb3acab5383cd524083fa7d829d1194eca48c8a338992ff139519567593365cdd174112740d261c48119e82cdc16d0258ca54613e64b043192f3a9278292979a05161fc58ca5962c55709)
(k 7 11 0x1febb13e27d467f8a355b2c27451926a0cde2e2754eeb2c213e7d55bcc126eb9b8a7a4ceb13a266cf94bccab25255b2cfa1d665ccc4ddfa1273788c0c608fd10238ccec2f3458bb32cab08f75a4d2327a9493a0f31147c0d4f2b26629e462668b29dd61f451a9c9e94699a2c9b8c14788b7fbf60624651a9c8b25255ccd9719))
(br 93
(br 140
(k 6 9 0x264eb40d230f1999051e2a58b875a07054c8f13f47893b0314a9accd1749044bf455cb54a22e99bc44c916ffaa9339a9c475831a7b430c733879438194f225faa721e3f5fe133499d5e2cb)
(br 131
(k 5 8 0xfd3c42ac6399a064d48b0916e81a2c7883c62365556662553d3fc4ce7af19189d2aa9ebc60699)
(br 143
(k 7 10 0x12b3d78c444e95678899aacf18889d2ac8ebc6870f0a1c75e3171567f8a1997331332d2471d4a9330f199d0eab0910f49d3253840c24a9946f165c14409092124894e4caacffaa8cb8284453d95a64a4a731713260ccde2fd)
(k 7 10 0x12314aaa9434e4cb82c5c32e1e819fa40e0b291438b85bccc538714cadf4387aac9193d4fd098783fd452f20b438bbc43f60620699bfe22274f13fc4f5e23f5ff111439e8ab2765b0f415322071d0ab9aa523c4c19ec3c295e255c454e274a1aad2922297a86f11564f4ab27244bc52949bf62f2b))))
(br 103
(k 7 9 0x8bc9c4e60b091054d64e4d61eab226829fa41c4146551cdd1384bcc8489d52c94cad2644ca9a53170e227a6589c2446676a751c0c89a32558954c9190a989a3e2748f24e32c1538950c94795755098a044092737a8c162eeb)
(br 88
(k 7 12 0x1032069b0e29b93779a8cab1119991f8bbac4a4ab879d62531751b2c6592e4254632e1e7591329cab14627cfecb10951891b2e1e29e0629dd69b3a88b94eeb2264654ea3232ab146758a324e1ecb428a71369bc5d4b3d21221253a8c8494e9b819d609b28e530f3ad9621253a670f2131314eeb55cd445c55c2546425e642428e530f6592b28c9b819d705)
(br 83
(k 7 10 0xeac92ae6687c4c4753515628e2efd16e8c8c122e3a7ebc66625626475998c12667af120a3c61260ca61ecb07f27c55cd626475358882dc753cbc48787f8987529632c19e89d1269e8a324dfaf12ae3eeb0f12d9d626b1113e23e9efd4587ea6ac9519433f6521451116e44932f11114d5163c52652b067b03)
(br 78
(k 7 10 0x3ad03464819e622ea33ae3e0e25496f13466671d1198990343d071021fcb778c4eca3cc89a2c4098317156819e7094acf41d71f3e916849133cc93232144c989a8cab99cd424c55916b7898ab3ce3f05)
(k 7 10 0xeb0eb4f87ea7d2e1e29f51b2ca5845bf53395905424aac5de649d0343c9ace4828c19ac2420a8b93a064d613378987fa8c458ff3314b8986726ac195c3d9620b092ac5187ebc66693bcc45d4625c1d499789fe664ae1ecb22e264555fa60c5de255bae3e93)))))))
(br 131
(br 93
(br 120
(k 7 10 0x45c9930c556128b9fc5b8fe888c314b19122b71fcef330fe10e559c49b84986a31172c71faa965102b5948a1dd412cb799d563222cc3102b526662fd2668ba5226661c6c1fe671747e9222e8798c144086194f432468fbf447d027fd54ea29d0916e4cdfe47e2291a652b3d)
(br 141
(k 7 10 0x16b03136a309b828778797e1361e66ac32d59f4309acccc62d54626a8725a829dd871f266968c32b33382847eb2c39ac64408ee0ee91116b10c33b916c1b1858a6c61a671926630d099abf50e4b49ca12b114e0ba9c9dd8645b0453986458ee26ac3678a723e67b0d475138d546196a10ec39a91f2fdfa22c48a9cb530cee11f3b94ec32d54612a4db0c992d59f31)
(br 127
(k 4 5 0xaaccc99923aacd4464d648c9ecceaa3063efd)
(br 148
(k 7 10 0x26461a4616a45aacc39a87ea5b632756e9120a0fe7ed955591832d8c9d5b865c242f906c39aac45558630e4629d09232c39ab0461a1250d3545c81ad5093f861c3c196ab094d8619dd3d5b847d6b4920a545635acc5fa81)
(k 6 9 0x1355449ac445ba6a4b607494641c4fd6193543c17e3f2d7992d25629e8650d35a7cf48e9179fa864d69f51818810fe67c5c254b596c45359982d68703143a4ab6618a48e27f359194d51153ccedeab)))))
(br 103
(br 141
(k 7 10 0x11326c2ac7ea3cce57b0c26d868b96a45c37b0cb54a838d5445d93318e8a3a67290e3391374926e99c660a2765548f99c652916b317e86f13164c244d83da44815fb0c98ad4438d615c6f0e26ba986b81851112c931a9e6aa3)
(k 6 9 0xab186af0f32aa4ce6b1384a8c0f72b6190912984bccc34d8b516a8130d570f1fa4666a4e89a94e8496aa31474d5872b9487f4b4fd25b110c10ce912288c9f53a29e7d30ca738cd55703))
(br 88
(br 101
(k 6 9 0x4f5fa811faf116e9a91f7e9fc1faff45c6c4d98626cf12acff0f07f4d84fcce3221e9b4667a0a787a6c8fc660a46c414ab8db0c55ccc96c266a23e8bd2c94a6a556631b13d8c88cbc4abaaccdfaa3)
(k 7 12 0x9b20620a7f4cde68b27a44d332230f40c9993245cb4fdb291b06584916813feaa45c7ea2e0a14f0f21229c8b28e671b26653c0e6aab1561fa8f1195568e9b8d898bf4559373d0634793655cd60623f334fc4787f9dc8f1dc6c3fcee4dd1eab14e5c429e6b29414de0de32c6d0f47a6d464fc23e6b0304dd6e6a0c735a3c6c46eb646e8efd1064c4de2f8b7464fd478fd7fccd16c3))
(br 83
(br 158
(k 6 8 0xab09b51b0c2ae66cb2622ad82fd186658c155c3c0e231936a361891c3c7e88b5bccd96f126223c9d8886b22d820c6c15588b07f4ca6c88aade303)
(k 7 11 0x5b8b7aac6ca196ef10b778cc421c71aac643c6aa11f75146559e3558c91b2aca398bf45199646c4ec158655519045c6eaa8cb055735055ccd966184d99641636c351c7ca994640d1b288c328c659570f1566186f2a46598c9b51c6cb28b7aaa6b034896516f0578857cad1b10ecb0639aaad8329))
(k 7 10 0x236a330c949fe186a38d88728de2cb15647d8647e3a28c8f92d99aac8da1e8f9292ae66c39a851c6c55bc443d2278b0e0a40c8f8c199b0d1d0c147c55ccd873513347d87058c87140c2acc387c4422c84cd55628d0f61b049984dc3d3361bc67a9d)))))
(br 101
(br 143
(br 99
(k 6 9 0x4d56278d0c2247faac4c2c6262c4919992c9495614d4a5887f0a64194346cc72d133b0a82a8c55335314a5a8998ea6a8ac4418d17424a54484edfb171557ec2562a3)
(br 81
(k 7 14 0x3aa0a41453c6432bf50f1b0ea43bfc2260a3f50558bc421cc358aac4a5264a58655a54849863acc14b45aaaa82c24fe26641482d5612872127f7ea04237291030549aa43e843c6d4e2a4815a843a0494aa612558a72258613c1026f8db0c50cfdaa8a9a4e0b095898c2a526589533ac378cefd409553f65255c5c3fcab608329d414ceac122e81498ff105548fe813c5121fa7d26f172aa8aa0a7ec25629f)
(br 158
(br 117
(k 4 6 0x29c4098253c5c61bfc0a216c933aa7d4ef1)
(k 7 11 0x3f47eaac848849fde2212ff212813c5fabb102559e2444c121261a04265021134cd454b4abc4fe52d197ebdc24c60a7cfe13ea99fd0213c97132265024553e7f5582652e264813f93c279764b895a64fe951fa5b9513f4fe9f78ccca0962254936089b282619fd020ff410ff110fe810ce4d511564feb113ec1558a1a4c4c96349cac4d926538fe630b11e6891fa752da7de30f))
(br 169
(k 7 12 0x3f430526788794b47ec244c5fb2b3fccc4d90908a2448143ad52614c5ba2429d56829321d50554a4d2f1b026505368ca9316a3298e362829dc552d3f5fe3f4264c705789050b75ac6c3fc248b96a20a5acc612fd40aecbea665aa324dd198a933093409fca982a5a2ac99852c1612830fe2450ec30815a881829338ca4dfaf7)
(k 7 11 0x5f0eb49a9c670fd7fa1c559e27f1d71721e7591b2ae6246d6263099282ff132f175a7c2dde213eab20af13f840c24f15d8fd0f153cac54557177b91314e61a4425e564fccc8492b27e6661bf63645c24c9f539871b3c5d64b119528815a815649a056a2d4eb49b283a902b53c63a0c6873fc24d6a8121e8d8b57baae6a3dc18d0f1b296ff2665256aa0aae2b11)))))
(br 140
(br 161
(k 6 9 0x46c999d64f61e554a52533541636a70ff8d9d60639ebc49aaae1e4cd8eb109dc3e3621e6f265e245c9963aec4a4ca4d5fe78882a648d92d7fb0ea6266568b8a54d58ef7)
(br 152
(k 6 8 0x18efd3ac4fccc4cdfa9ac6c46cc7556663c67a46c5b9277523661cd6530f0ab4ce9e3c67a2acc39aa0af7)
(k 7 11 0x22b537fcdc4b5ff3b07ed3def331474dd2622a58a2ca75189f99c6c4ccc38d8917f88b26533638978c11169194c6c4593ea7a1f33498eb15678ccd0f15328e2a27d0f4ac38c4e671b5384981bd0f1b52a447f8389d48722aff52b0448d0f6392d7f88aa46363fde2995d81fa8b7faec91a268bb1c31e5e1173d7fbac639e30f13551d1626aa32766b5394761c6c22c9f1de3643d563f5e21c48763ccd6355)))
(br 138
(k 6 9 0xab1629b0714d6c27f16e1624cd84fe6b0ab9a85bac4910fec19b85b927411573526a5bd2455cf4e27d136548b1244a9037ac49145adc54463c2562609fe6e1567f16e6b11b5b9f4e355)
(br 123
(k 6 9 0x5ad24544b7789515acc454652499621fe5f8fe7d5584d8fe592369998f432667db081feba31e127910255ad663352860feab1365b84aa64813fbc6633d)
(k 7 10 0xa5c253346c426630f2673723655531878554e31b0e25bbc42dd5612671116b778c1438a5255cd66624cf11561fcb778ccc98816e8679789830f07578bae7aa721299943879d60fe5bccc18e7f99cc4878aaadb093f96f298284a5830f10f61c6c1fe53090ab3fcce6ab1)))))
(br 137
(br 138
(k 6 10 0x7f09d409226092f1464588b49c6c4e98ef3a08933cc459d72f0e230ca322d525bc6eaa7d1525baa2a08a33ad1b9b99253c4e8ff414887d1463fc25828f0ab3ade608927e82a324e371f)
(br 158
(k 6 10 0x4f8f33c5134b51c2422cab4ea3e28d9f2705ba2cabaad4e1fcc3276a3222ab67c0c52d561ec5ba18b707b2ae964dea2789fde650c98a54a1a62a5abbdc4e9162ad4eeb)
(k 7 12 0xb750c51c7c2ac8fa89432d6530306196aa967c6c8ca3e0ea8b2d5171525296b5d98bdc8d84f986559271b8f92914655c9c16d1e28d3a50d570316aeb212245861861f546a95ac6d9e2747513a47b3cab0a93251649956245871b18675d0c3fac298bcdef350895198e14e42527578189d93845ade3649c519271b8f9272a223f5138c6d9f05)))
(br 97
(k 6 9 0xfd57cac44556454cf95c0c81a468a8a1a2327678913f5118f93d4c51150deeeb14a8f8a57eaaa19e711561165267a466a2a27112653951679ee1de3e918291f14e4aa462b1b)
(br 117
(k 6 10 0x4e8c9359ee8b2462547ea228348e3e679ee49d1f23f238aa649199e135a1c0d239e89aa0b437b91b8a84fe868328e3ea7)
(br 129
(k 7 11 0xa1a6aab10535899112f10bac126a9149955157354154f290ab31eaa132c752943828932649a91343948fd26b570de4c8a553d0e7abb1765191e8d94f44453cd556cf2861232d4f54a2368b182ab9a85dd0e0af70fa5392b459234adfa5063715)
(k 7 9 0x14e7b89122a98aaa2466a8b49882c7c24c9f3ec541ac9ba4e2a8b26a8aa0a1d5156499ea751c6c49893458f714afd4554e3fc7ea0c8fa4c7ed0d3211647d329314ea38d8a745c18ea5555fa245418aa6646bb))))))))))
(br 140
(br 101
(br 74
(br 93
(br 127
(k 6 11 0x153132455833b09f768145231b146c1538470a260a1446d2d3092f78887609479096533550638d84fa8ceb237214cc7c909d64b4afa8f454d636fb)
(k 7 11 0xf269a9cef22ebf14e2dcc248cb751443e625116e614c8b74891f29d8329043986663f54e1c56321df607725a9426cc6b714a8706b21c63539da9f4884fccc58d3b5291f438874fa9cfb6084fcec2fcae9b1cc889da874cc6c0ea43a7e66266a1c3cbf13199a7c4f97a3dcc143c7d4e13f4509f2fe8a5913e50e1e9b27aaac7d32164bf23691a7ddaf1))
(br 123
(br 85
(k 5 7 0x1330c38d88f99c3c2a71b25e3e28a9998cac22ebf9891334d3347861c6c88cce3e91)
(k 7 11 0x9945c398fd34d22bd0e24c88b25d22c3095d15354f68630c4ca2e938f88eaa695a651747b0450d1f6193122aa2af49a91e24e3ec19588f17f3104b24cc399c7e3a0c68f86324d1ec1286c387a9c0f72b18c8ea1e71448512f450d4e634884191f2b26220d1e8b4cadc3fe7a3fe5a9a8c30e68dafe622649b29c972dc932a6c38f8932347e88d60ca51706141a651ea9))
(br 118
(k 7 11 0x1d4b72ac699d69f051d862a55dfa998bd0ceb70c29f8d812f1b8fcac9f9084fadde2890485fe78a7d462dcab1d49f8d896cc44593eb77589f13e8d91b7fadda69923623e7f8fdafc6d4e0978fc6d562ab1b2c62aeab33214556662ab1b8f8d32ab1b35bf57a2ac973ac7fa36d30a25e957330978dc7c4ddd669a9d6e91)
(br 83
(br 96
(k 7 9 0x11512e54d1e4f878a5e3f3312f27eaa44d1ed309f35895a3cff07395c7d86eb22a2fe8a9a8379d48aa1c438ea31b0d2226a8aa3c12ce621d8649c7e5634d3f1b11b3790a2ca8622a7122a2167a2be759ade51e1bc9312661a3e3f0f)
(k 7 10 0x4ad6308f47e564fbac444f19e8f13f5351179ea534598878ccc78d8e3f0f0bf75a668b1223793e878959850f10a91948879754cd2948b0e6a43c61a444f8619661f332564fc7dfa1c447a3f2b27c438b72ace247dfa918ac6c264abaa9292ae623ad1ed3))
(k 6 9 0x30c5b9acfb04bb0dd68793314699146fb0de4392ec38dc7c236a35f8995b95647c779297fa3e87b0d5221e7d9bc8b9328f08f75c7c1328bbae3ea508f22f1d43e5213e75265178fa8d8293)))))
(br 68
(br 82
(br 99
(k 6 9 0x1bc8b43c99a7c99aec4cd3e4cc57e66fb5da1c9989145899a45da1771b7daf44ce5a87a3a43d1d7ec5c8784396c388c27d9bd7699)
(br 141
(k 7 10 0x7eaa4548ee710c35885ebb44797ec333890bb41851f3330cb32b1869d9321c5215ec3c3b64223e99c1487309333b5629f0a75f87d94ebf0eec33a8bf4391f2baaabb4aac557a910bd27699c1422cde99908a73ec3b93f332650ebb)
(k 7 12 0x1de4f8d745ccceb0d7778fd4fb4c3784f8f97ef707e8b68b999153f5a634c456c27ed44549c461a44584fda8ac5d608bab9517ea672b2671d23a99a45ee87a3c768bb3b51f7584393226577571164fbae2a13c8b256eb115476a2917b8bd1c49987845aec5d9a6871763b5a6bd21e6988b34d76999093d08b5dcec5da1c90af5faff)))
(br 138
(br 76
(k 6 9 0xe6b10a723d62750e622ca37f87da3e2ad558e8311f0f058a8dfe4793323d1f63a7c4ee3647cfb63921123ab9ac8dac2b5ac71f3edfebb)
(k 7 10 0xfb29c46d3ebb14ec306b97652b71da4591b2368b3b42463663ccd3e4847153af446d4e236bd31e660eb61618b727c8d266bd479471a699af5ae51d3346df6a913735eaea8a4211e8b236479aea71066bbb45dbece2484eb31c76986a33ec23d524fccec223e47a9ced2aa47ccdfab1))
(br 130
(k 6 9 0x1762a5eea886f47c8f58bf451931549625441bd5258bde6e13eb72f44faa49593eb147ccc7592b27e672108f588a929c8f8fd47ac6561471f266b14f8612c6b11f62c49f9993b4cc85771b)
(br 154
(k 6 9 0x13ebb18642a9c638b09d586a91f627d163190e1525723caeaeaf11c41e35551a67613a88b126c727c4794e4f9d483a1e246367889327c8b9098d0ab1)
(br 170
(br 66
(k 7 9 0x23e9491b31d214cadc18d6e3fcc74f92d18f0f46c639ff214caec0515dc85323fc31d1b90c7d3e4850f46d4ebd157908539870f4cde2116ff35c61a3c7f98efb968a7c8d2b4eca745c17a5b47ccdfab1)
(k 7 11 0x2ec2890f4851b3ecfd31adc9491b43d861271763aa4236a718e8daa4e227c8da5c3f53ebb236a790af418e3eced8d9a69113e31a2ea319cba18f2d23751484e2b123646d5228ca93893343c53a3c2eca329dfaff0a74cdfa76c6d22132a330c4cd3e3fd32bb78826471a384f87134d16997fcb47891e7fbf56275))
(k 5 6 0xc74f91b23ac74caec948c646ca0b1d32b713b50e5a43e7ab1))))))
(br 50
(br 88
(br 162
(k 7 11 0x13f4712b75891a7da68da1e3ad0f619213ad0f8b87720c42a7c7116f83a1e67551ee2ecde4adfe4cd3e30cf71568bcce1f4318e45dd68d9179991b0ef5198e7bcce8e3dc99a2e61bae562372b45c95b0c88cce1e8f)
(br 138
(k 6 9 0x7da5223e765d10e10e49cce3e3b5336b8ed153334791b7d9c4488fb4190e3dca343c54ccd1e10643ccd3ec1)
(k 7 11 0x50d3b87cf4267114392143e7a0c799a3c9f11e7513e6393330d1f171ee46d464cd3e63a1e5aa51823c6662ea78a42851064691ec187838d44d30e248c6dda11e46a8ca9244418a53fd0e3ed3330d1ec108f24e2e6191b31df6852a67f93323cfb8d8a9639c65b5509f30cfb8d8389835557441976126854fd466651c468e242cce4305)))
(br 84
(k 6 9 0x41c7c829568f1ae35d167d882cce3e1ef0504f9860b332868fc5d8e554fb20a3dc973ac7d869323687a0a43c4591b1baa83aa4c8d22a918f88d9d4917d88a837a465282adc60af51e4cd29455aea7)
(br 72
(k 7 12 0xf73b9d586a5051295ee49adc638999871f23dee1fb151fb5576aac94837a3e7523ea57e8ab27e2a34c22e521faed5151531847a3f2b55c6d6e3fca18ff47d0f9598d86a70ff43843a76c73bd173787ba366f0c6ff538c71dd262c66f22a511da3f54e635b87707fa3755289848d9fe753b48dc553e0ea4b50eff0713a86f47d0f1b07143b1d4abb)
(k 6 10 0x11e25c95a3d4a45c77a2e6f27c22c878d9fea55d87717623f2b399a6870d743cda4fa3c7589f23e6623da68b0bb43d7a4f4d34fa154ec1))))
(br 88
(br 71
(k 7 11 0xc71fe8fbac45ccc0ea8b9983ed33aaa8e364cdee3dc9dc558f470ba3a844dda9996e36294853f5ee30cabaa2ed4cdd72b2664553375b5ca289ac6c8aa8b2b539458b877d1d864d49a8a9aac6c8ab1c45d4a2f517428a33ad16670f)
(br 99
(k 6 8 0x277354151524697a3e99d543ee2a46cff42899a77154c91b47d3345d2624c7f8ed3ecf222b494ccde8752aec8b9330f)
(k 7 11 0x11f3bc24e3f2b135989da24df6bb28b0f06f43d464d8994990e13649c3ca309377aec6746d545d83ed771b97875b5c7d8a795c6e3e2675522f45879cc35cee1d67b946a746875a1e7ba2a834c8a2a64a70d7769f6a34392b1ae772652628e753ec21c6f24d761bca329ceb5545bfc34cf7958d36b9171269930c42a9e1eab)))
(br 93
(k 7 12 0x45d828d08da2e7d98c8ba4c31e36870ea76a2abd518319e27fa354e911fe788538deffa2897a3f1b11b283234eeaa48df628e3eff2368f9f6c78aa64999f64c8ef8b87517e3ba1c1bd0ebd25677a66361d495a1c24e3e485de9912d4192b43af5fe46d2d22f511f71508750e5a10f1baabb490a1e8d9ee99a5a0f626aab2d7691b47cfb8aa658ea5)
(br 83
(k 7 12 0x558f74cc9723d4ac120a8aa6469945758558a547b04f1999050bd47a94857bc7451845bfd520f123e6675a15827508d23e2a2a4ea11ec152847b050b0f20a8a97a2668529582d70872ad0a0ef1b26aa2bdc479333dd563bd454a4cc23e8a9abdcea484296ab1b7688f3fc6089dd54fb5fc6c4ad538daae2a91)
(br 118
(k 6 9 0xaa96e4d447e3663c542364f3ad5556911574cd1b78956122b726e958c79daae2a990d73c8bf146bda88d79098e30c3dd1b47af42f6563dc9eab0359271baab1d22a5)
(k 7 11 0x21eab0fb45d82a518c758758d8ab87aa44cb1c18cc71f6ab48848a1eb72ac87b1d3231c2acc799c7c999328f156d73ed531508f31d2b11e8fa57154c847b048d22e61a444ae2a3aa655631c47aac5e98e6f049b051e122615598f170915f8915e82ae8a455269163a643bb0d4a23b514f535415150ab96a7a2662a8298447dfe559d552f7))))))))
(br 107
(br 68
(br 126
(k 6 11 0x15ecf15e519414d89da833716d5bca4ff45c542bd362f4b745a9c47a5278882cad6e0e6479ff155eb4c324ed518ed5294920b3720aa75bbac8a8ca0a737a6499916a578822d4b3b4adfebb)
(k 7 13 0x90a66fb09b57962d3162eb1054e92143dfe295e2bb0fb20a22e2b135f8d312c9b1da1c5138bbacfb5883b9c47dbbc3fd324ea9d76a30fb3acbb50cc6949215e8ed1626313aaaa64bd4287722c8188b698ff5daf54a44d2b4a4ef8a8d344c8abec5dc0c274a713a9994bae0ab713326c8b818b14cda64cc4ec0df611622e6a82a74909f6ff14a9abc57707))
(br 62
(br 138
(k 5 9 0xeb16e136b74893b3ad62a320616f0348bf4998b1ab8a324c33d4e4993b51d5e062c4bd699f6c1)
(k 7 12 0x4c8a360b3c4cda62dc9f75ac434ceb58855c84f14c8eb1d7293c5833d21e2ddd678bb40f13fd82755388b1e260bad9e3addafd099bed62146579569d33c5587895733266fb519a6b183855a9c2ad52cf09f5188f318a34388f6790f47c38ccd56b1888589264ed29538a30a94ea2d9f0313b58b4c518b108ecf53bad83350818539d6b77eca52249ca3c856305))
(br 50
(br 83
(k 7 10 0x69ac487a2a8289fd544a60675c1686b7069aad622dd4b1120a5e9d622d7616e9169bf45489f21cbd428d354c75cdd4a176759a69ea95fa4eccf103b5a76a32529db4cbb3ee2a2ec4a676d326e94c0c94bae0ac1)
(k 7 10 0x7d8fb76adc22d464cd3e28d9ec11d6558a32aceb768c12dc779fea37dac4156b7116fd48876c1c94a0ab758811b15414de9d1153c4de91a9582bb17a156ed2756e0a599cf5050a3999167dc543ad523ad46cf60899becab0ab8b9da49d037da8ca1911a8982549333b53eeb58a3c5e87da7475bb56e06f1fa7dbbd6e915d877bb4fb1f6b712d38c1c87c45629b))
(br 138
(k 6 9 0x176bd414276ff768d32754e45a8c5da661cca334cbb5390323c89bfc9d459f6c120626e99c0d1e14f037f92b4cd56fd)
(br 118
(k 6 11 0x69875d44f11335d9d6519a72d23a46a50a37f8899769978933266fd5590f29e3bbc54b550cf5d88758a0f35)
(k 7 12 0x918a78e9faa51fa295e2304fd29dff5504ede3037e860bad0382b3c81903539274b5f620a0f127582a79ac0cfb67829dfa265e3550f13fccf81cd5774709914e4c94afd48d763051114efd75c7c4e89d9684794f5593aa8c747895647cb54a14abb2dc7eaac15e60916752154e58a3eaa33caf1f675ac45194e29576f11469d8c141d9e9d06129d6283aae6b33))))))
(br 95
(br 74
(br 141
(br 125
(k 5 6 0x28c4dd153528e1ce8a4466acf0ab519531474796c7ca0855d04e25053224ca31cc4cc8d8315)
(k 7 12 0x1464fb3ca2bdcaaa3ebb2a214747aa84988951bf63e15551d1d430c19dc54445463acbb24c39a8d83352529b873a3d16f2a709b5392624dfa15613e994dd1449bf5ee8f826473519224f9f427d268f1473249f51c7e2a14628643cd5824c91c51c7d77411464b54538871485323ddfa28a8aa64891ce5647c2f4874499e7b9c51119e4c54347deefd489153dd92c3))
(br 126
(k 6 10 0xa2d0dee9b106304a539964304f719d331f0e6c314e22dee133293fd7723095ca5262532b5399e50c4ccc577030b5c0d23538a327cbb4c5da27f1f48c4fd4348bdd86eb)
(k 7 10 0x3c4ab27453c0c2754eeb18675bdc49df649cfb518fb1217f9e2995d8fb1125da65d72f1f67897613226652a71328e992cf2ee07070ed23a76a46bb9389eaeccf818a2c4c5d88f8ec0dee29c1cd9e5dbec4fd438ea5698bb467a3e325eec375c44274cf519f67589ebc5173ed7627ca194f91aec93bee8e3ec418e67daeddec1)))
(br 68
(br 126
(k 7 10 0x22a67a2c7893e9908ad1cc926291d54eaa712b7f8a72663629c506468da662a8292314e31d331b52aec27aff5d99e18e9eaed4a16f298289ba6cbb46cafa532b8ac0c2ed327691b5388d8d7418a85b9cc8f8283c4eaed29c51a654aeb)
(br 131
(k 5 9 0x1f63ed772118628c9092251bec45b0e6a0c33ed475124461c860b1b2529a94b03)
(br 141
(k 7 12 0x619c41c546991863dcbb4ca94619ee9499e1d529186cf51cd44f89b19f1330d2209d2ea456e18521245461ee8fa432b23e538f747d861471f7da44e209f2ee8261177514853305186415f609f28a8e8230cfb226518a3538a922d862dc3aa0aa37d9752217a9b2ec932aa3247547a2c8fa9c4d9165da264fe063992651bece21477dd445dd053315)
(k 6 8 0xeb22a1d7157f9e24558ebb1154c864c562649df633c67b2482a9418dfe3b9552ba65d6a31465e8eb8a92149cf740c4ac914ea2a7bbae0ab7))))
(br 62
(br 138
(k 7 12 0xa31414cbac27ec24c8b1bec4fdf624c5b9575f12763a09c4778ab30ca324d4e3ec91d56e218e93146a7a0a65231b236419030eb2346d3e959214c8c327e24e5703282eb09329e831b48bf422e361231b5192b2571b558a34ac45a45f6c1)
(br 130
(k 5 7 0x3dc4a54e67bf49491f51d3a13b2b7ba6440c53c6c8dbdd3214e49adcab7e84991f5ba653a91)
(k 7 12 0x28ceb0af90a070720629dd6c1246818cf3b51f75bf48f8c13f59f1b078a8caf4c9fa8898212278a648d9d6c19491b4acc91531124e30c4fa8c738dd1d9e26511122fd305ef450714e99e1493c6369151881a42a932445a460e1d71f156f70a3488f711f03256eb28d52cf888a733c9311b40d9ea30c94e94eeb11b236f795aad8335)))
(br 82
(k 7 10 0xa331c519871b23aeb1468d98e93132244937dc542ad225787dc6d3d8191b4f4a192b8dc7dd6a71235198e1564cc74399872b75bb42663646d3644d1b1fa29e372b5580e71b48a9ced106997582ae227ea0c7e8778da4586f71da8384e9dcea234913b448bed561038d8eea73eced4389d23eab12681bc4c78b8559e23de366d1ee91b1d32bb)
(br 138
(k 7 11 0x81aaa47a2c4ea9c5184cc8d762829975cbc55835a3e63a6646244a0a46997592306b64cdd2b81bf49aa8a1324692245ceeaa22c8f27417b23aa85e9563aa2d1e8fa4423ea74897699a08c127433d923aaa424e8e91a648192627f0328c9323893126a32e95358ce621c93a8e9fa64bd91a45f71b)
(br 130
(k 6 9 0x126958ab28c3ece663a4cb1b0d231b15611e8da8ca8aad221d5524eb3c819d61524ccac47e8261a4636f7)
(k 7 11 0xaf0fd76aac48d46488eb40c7eaed32ff14e5d8bb5785d5188b48bc42ea471b1f691916518a341e0675889a8c88c0c88bac958a764a8f1b6787e9f6818ab276874f48d7615e23d1699156912362ed829d7bd141d4cf518ab6083c51b5391b3dd5675488753b46191b55bdc444c123dd67ba061d636cf548ab1f6769265599e6193f20f219e9d53b35)))))))
(br 119
(br 74
(br 96
(k 7 12 0x5193ed3146c30bd5192b28c95c3d864a53b2aa9d8994796c64a2c89992959ac8a929456ab1b69a9c8d9862aa95992a727da613f1b51b3c55e5627c738d83c66a10707a294535ccece4cc2dc7b18e563c6674f13b7f9158da7c4a51799929456568d9ceaa28c4cdfa8d9cc999418da7e3e46df6bb)
(br 126
(k 6 10 0x44adc78abc4489326c289ad32262aa91e244d6ed33d7ad30af95847cace62a469a9e46c31e23c53e184ff27699bc51b398b746c3993ed3488ff2764f666f12b2a0c6d12bb)
(k 7 11 0x1a67da8c999f6b72663ed123ed4628290bfcf14caec4cd464cd0f61933186a733da61614e9451c49978ccd7707146132cf15599932ed6989d4a5151414fbb55e2469b25243d3293112878ed2653ea35b8b713e2c67dcd512a31da455455b853cd5476126a18cbd33ce645535449c424c9da7e6aa29da8509faaa65771b)))
(br 77
(k 7 12 0x2427daec96a421625d91e998ab4c5d85787d4e87d539db1387894c3d2114790c8da7072c60cabb48d86244a51e2af1223c532bb132679da45512bd07d78ac5a6fd28a9a9350bd2dcbb48963451624cd56520a35dcd4aa94efd8f818e89a0a944ed633502dcca91a08c79dd55da2ec26577411faa2ac42f58e0992f4e3551413e9f7635b8fd1c4995da462b1b)
(br 141
(k 7 10 0x1353b51533c1c59293065aa982454428cb555b9551226096294d1458cd61ea31326484294532cc442d544c9555150a7d5888f19e33e6a8a9f49d9535bd0e2769a9d59e94a2b5560b4c18c7328d224558242829522429327338842cd47dc5512bb)
(k 7 10 0x13307d23d8623da72b15e4f5a651d4713146183151e3335d84ad825dc54f169cbc90a1e0d73361858a2da61291224cbc6aa51663335dc1cada464a4af9588bcac7895e19583335d8c116232ca4609625297628b5b919551f656f1123ad861958c19da3da6fd))))
(br 141
(br 93
(k 6 10 0x1154153526a95043a45464287518d156088728abd1fe633889fd15154cc8c0c6910c695608ab20ac1429322a2a3d1455cd4306b315389ccaf9464287fa8e2a4860a89)
(k 7 11 0x2c4993052e305166307fa3ec1559cc516421cdd6c3266829da8aa8a0996198345a39d4429320decf0ab2a29338c15156094524695c544acba28c8b44c156e33c95bfc9aa575f26b4704f1633890a779a8a8ac67395c7c548ed388ed28cc1264c73f61a441169127ea3aa83aabccf9a8afabc478733887360b3e8a17423d164fd46713062ac9))
(k 7 10 0x1ff2f1567f8cf2ee8a47c95cccbb82b044f53357933489924d49d247453fd770745433c4799f0527f3d6082ae7f3511e579473259f45888bb2771d27f350bb5794767d160f031334f4ff2464ae0a9ecfd8219e47ccc9ea6b3f51622eb))))))
(br 74
(br 152
(br 101
(br 93
(br 120
(k 6 9 0x99c7c8da3f0905bc24a7389fa3bd330f0817e8fd3ccbd908813b50e424a72dced388909fc9f1a68712da89a72328a9eadc8dbb53307)
(k 7 11 0x1111df1717a34d330f126488f74250f4cca422e5add49987858eaaa32d6124248fad5fa4b47792d3f63f092aa96c5ea64450f067779ee69c5e8a811221cd3b26d024c8a31329323e3b5de4f98c5e93273b193311a732443191f9da2e810da358e6999090f16f1f1da4b8935bbbc4247545d4a4c926bf3889f10929cb57ec7c1c5119a91f7eafd0f1b))
(br 123
(k 7 10 0x13379c5c79c444d63688c3c43c99bcd2b3c92b29d1a30c33a4ca998d6afd0fe18e1e21f3d47487d156e2af2b10a24446984810c299a2c3ca5aaea8c756a2aef30b0d4656ed1e7350b53b696a8c7479d157f13)
(br 118
(k 7 11 0x22721424558fd42483bc5474b0ef3f57a3f5561fc3bcaa45c74915a88904fc4d07789fc41de28b5bccc96a2e4cd210bd388458f2b72d4bf4cd4626eb22e1af09484978aaa449f5ebc626d325e478b7778aba3c0cf4b7ec7c21c812656aef95853cbc95a3c5bbbc77a0e2aafd446571f48831a6428d32264fd3caf53f1b)
(br 83
(k 7 11 0x16f132224ae3efd04fd16265162eeb15678a6a16c7126707a292916c734cc48de247ce7637ec3c45dd616e8f99a2c6b87eca49abc61f090ab3c6263c60e16f292529eaae1ed30fd8789acad1d28a7ea6b0f948b191161cac9f2be4fbf63f1b)
(k 7 10 0x42484bf4848b57eccc8b9faeb2123f6c70f0fd2656a4cd6ef1186a98b50c643b0e6a17ab57ec6c4253316aeb89877a2f1d8d89aad4339a677adc5496afd87816f3d4acff330fd3393f1b23616b292adfb0f12b5abae3e93)))))
(br 107
(br 93
(k 7 10 0xb7213113f43b440c25463b5095b887cbd074c84c94e84a24879cdfb2921e4fd270f30f1232d267098890f1f7210e25bccc87b4e0e43c4cc7dfaab2124250f4c853a124cc3d6e28cb73b499a6a769c45b96591a7a76a660e4754f41d1f43dfaf1)
(k 7 11 0xf323d3e206fd53956bd09a9fb095188ba12a38f9033ac88a2ea367888bac84a0e889faa376afc2650951899bcc40d0f4ca128e9fb2949903266eb22cd31d669a52558ab265e33d12981bf54e08b2970978956a33ec54626eb34ddab7))
(br 119
(br 93
(br 141
(k 7 12 0x5ba6a5113e5ba44518b542a047e9da9902498cf35b8812254613e9116a814289f2d4768ed5aa04538bd5aa25fa28c40ad51d1024f91224ce6fd1263189327cbe4d87939bb533631da22e84a7cb53b5024d4853f5125549dd945aacaed4cc84264b7b296514eed399330b799cb44ed412f493babf467cd512710a73b4f63cd6e14e7da136525a893b4e218c5aa6c8ba1276a7d0ac9)
(k 6 8 0x43d1716a3f4f38793328e2e3f517a9a048482dc99799fb092dca45b89934c4c8e333838d343dfaf1))
(k 7 10 0x22626448bb636a30a38d9fa46ca367b4c2663646d4646cfd1fa1326b8db3c7e840bf44fa6636ed69ad4799093ccfb1265e49a9fb6b45d9f1b51afc33da6458cf798459a723069a9e56731dab57eb0c8d8f33ed2e46d4643c8dbcc16e1e8dca52613389a2c475471b539131134d8994984ca7c224ca9151c6ddab7))
(br 95
(br 131
(k 6 9 0x1463c45bca60647e36a7146116a713651906649fe06ed0c328ca9bec33aac4ee3a95a2e062ac8b1fa7309945b0ca38db3c64a227e8f10fb2fc8532bb)
(k 7 12 0xf10c9768eda5c2433c4f992ed51c9c5b855add4e25255adc8eaaa99213117699f030b56794e25e99445daeb16e9a91d3cd26324f38f86713ea3146b567c6c758711364fa64c94d424d6a61c76364f44fbb51d28e64d162218675d2c3c4ab9ed5c57e2f4579bdc28c5da665e212bb79876c0c9fa5a2ee8aeb88888a5b1f0735588922273548995ab3e36fb))
(k 7 10 0x1570713d4fd4588bac8e8799785b956712a2a29e60e4fc5d9934588c0c5dc242dd22648b716e5f5d8c9678428a38faec10ab548992cf9a8a48891ccb55968613685266a2cf8e89112238933210c9388bb4cd45db1b)))))
(br 158
(br 119
(br 96
(br 93
(k 6 10 0x14529f291f64a64e09f40b2c27d024bc96738fc241e294d560e204a730eae275297989d3c6870f12f4ccfba28979cccba9c546590939838a42a53244f9f681a28733253a35e5317)
(k 7 11 0xc33cc5f9865195f230798cac3959f67327c4c93e186752f49951b2c7d84fb5c5b93f133ed461e63da2e9f698b721e79a8d869d246455097d857cacc90f70f619231928b25f3b25e1ce0e4551f2b69a9c6189f11635a9da63cc4fc4d46cf))
(br 120
(k 6 10 0xaba9699add1222d092bd32a320e5eb4c24d6ecb02f56e4c93365c7e12212cb3f61e28699c860ebb)
(br 144
(k 7 12 0x2744eb0cfb2ec519a6214710e6a71a6cf6192b4cc4ed0d77070bb848b713a24df6af1867daece224caf13ebb428c34dc499760a29d5ba1461d851217648d3ab76485b8b75dca532f31525197e1270f5b87dbfc1f68596a1269a044256e2569dd8cd37fa6576cb0af40879adc4ad02af9b92b34ccb23e6baaa4ed33449554caedfefd)
(k 7 13 0xf3899fa32c5da9c799965dccc2ecf34c986818a88eb0cd31337faec99976cb13af3049adcbf518af28d862bda6275157991f65879c9c7e9971f5da06136107dafd46698267094cbfd761f64cd770943d6e1a6479ff1513e6b8ff23e811fe991fe715dc250f65816c895bc3c57c2457c54bb798bb14e4a57717069996d794c3c32cbb9986b23e4679c55fb41))))
(br 107
(br 96
(br 78
(k 6 10 0x2eca31d65389193f133ccfb519fc64926a9103b28b29465222cbb5e8a322de6b721e8b92327e262dc8baee0ed3)
(k 7 10 0x48c7d9a628c9f65cdc21d179b851b2ceb8f87353c45d46cb94a4c1f681a2c7da4d523ed5e4cc75c5d46cf21e8ba122645bbee4220e43cfd8fa6428d0317207099488fc2443a65e2bb15240dfa45da63ad0328c424ea43b4cca43c89c244251589d84758d33f6663f607374790912f0f13595c0e5243c75c7c5b89f2647569c4de2a7))
(br 136
(k 7 11 0x7dcfd462049333e060a340bb5d6bf1e62acf314687c7d26075d851f54aac22e667d99699768a31166314699116ab53adc265f61269947889bb490a6689b3d5640cf328e44cd6997885b946fb1f6ed1e2cf40abc18cab5b81ad6f2119640d1a2674f32d6e1cdfaff090c0d23838fd26e56f14c85bccc428f64c8fb519cc485325b89978c8c9085b9e666878fb16f3384b2d02bb)
(br 120
(k 7 13 0x44c5dc1c15665bb6268f9770916e65a9c326262bcab146bb838af799960f64cd17132424853329e268f98cab23ef35bd8441cf35790334c44dda6319640aac8fbcd6e85113518f341d5e11634d971341d6e10965c7c69a4648ec643a43075da64838af32cbb878b72ee3efd)
(br 64
(k 7 12 0x5790955bcccb212b7057976a332c908f38aade667685dc1c6997655adcf3176cb84d8441cf35790732d7618c7d8bb84aacf35ba14485270ff095189b41c90bcd5e28c8791f848fb3cccb90a4d6e43ca9ac2a0c246585126c57adc33b4e0f215da643ce3e3ce2a4ad5e2650923e22e7f99c8babe567323e8bb2d76fd)
(br 144
(k 7 11 0x42484bcc34d7acb2524e88b32dfeb7069caceb2ad6e65aa43cd6ec917626d073cd7a1072888b79a74ff5b83b68eb764a142de6e14abb7f8b732d52fd20e798bb65879abc41da6bb3995734c2dc91a66d35dc1cfd7f84994432c79997614995457976699ad5699)
(k 7 12 0xbb17acb15ef31fe4566e1f645d7cbd3cd3ab7084a2b615b996a93f42268fa1e93558a72edfe990ab5b8bb2dcbd4282ee3eff7e851a4e7ebb43f5febb20e7e9ad322dc5b996a92063ccb732d1f848d33cccb8ad8418cf35b8b74dd7a8524e81a1e1e665a4c55a6eb73fe12993f68261))))))
(br 101
(br 125
(k 6 8 0x17aa322a753cc8a909444c18e9e7332424083aaa62229d82eb08d5f8fe42441d1790d150244491c85febb)
(br 143
(br 96
(k 6 9 0xa327c3c61e23a87ccd4645dd69318645d29499372576152bdc849179489913284a7de2bb09f99a1e27e6e43e524cc713f5e2a7)
(br 120
(k 6 7 0xeb13e5390f3dca34caf41fe1e3cdee4cd2eb71113f53e27e1226679539092fca70aa9f13e3fadd32bb)
(k 7 10 0x4547bccc5dc242ddee43e134113e2eca33acc37fd443cdd64247ed8e522edff2116e4b44fc254621290bfd762ae1e1874123a5dd4487977117ba64759ee3dc975b9330f2eb3dd0f61aa44b90912d76bacf75f89743c879faf7558970ff0f1e695bdd6e2427ec5c99953a1c2443ca9c24fe5ba657681)))
(k 7 13 0x424848a360c3ceb10f16ed37f95626479a1e714782f4a93fa3d83151d6698b72acce424ea1a7211d6999a6f14fbb41d68f3c58242478cccd3182eb3a860b4d3e24278c24d3135aa8851e27d23eae0c6f1a1b061ea710f0bf55bccfa2c32b10238ac28898278c750f16ef347a86f71a64f8d33061e27cd61e2a313f33768f1304998f14f9237f9ad7707)))
(br 95
(br 125
(k 7 12 0x40c5d8425925da8c51a650240d27a0cbc38a1219e48d769990c1c84855a6642f317620ebb4568a2ec5d831c9d46c90c679adc93a8679a4d3ac12567991f519211e67f14564a8e7e424608f348d03215d8286a7aae4252d23a2c760647d234ac318a33a99f47182bb0c34e97667b25d711)
(k 7 13 0x13b4b90a1293a8c8ec0ceb02053645a66061130349c49d12f1519d72f13a8495e7581fd8684d84aba97411322de12f17bbcc23e67d2d092964fbc54629d2b33e0624227de2ed75957247453adef1107b7ba0645893c8c67a7d4627dd6c1084a8e26425e61faaf23a649e6a3618f111655b3c67a04798cf95b0e063b50928b1728e45c3f5db232cd543c5da8b921446134322e84c7d7707))
(k 6 8 0x1214240737faee132f23a1ff1d84881c74bb32643071094860e0cf39c8509a1b043052b2c8ea3fcc15d8ff2436f163424ff51cfc5191e5bccd9311)))))
(br 107
(br 96
(k 7 10 0xf1bac7c8f997290f38f917246ff16e69a7465ca60f2d20e7da1248cfb4adfe1d69d3fe3e4dc38a759e94c7479a5213f074e99e4ac43c1c83a2d095d833e0687cad4f351f623446ca421d267d99669cde5640cf3256bb3ed7f15)
(br 136
(k 7 8 0xf157b3c4399e47c3dcad56bb1276792740ea21febb84c744cc7f9e3515d8cb0734c9e2bb8fbf42fcaf9b9331fb2b24e99cdd563ac7d8ab95aec7dabd024ac918ab3ae4f6578bb43ed2b558fb7f833df6af09b7daae6f15)
(br 126
(k 6 10 0x4d9e775555350bb16e8932c57cd6530f0ed388ed40c742dd031505d9c63a2ec3b5175da049122ef194c1c7581cd32ff2ad761095dbfcab3892213245cce84aed022dc33cd5e31f)
(k 7 12 0xcb22ab721276a2a811f68b96e9a8f38aa4429e6a32c659355dc1ddaf1099c4c99c1e6a8e81fd6e818ad846596e226cf32cf321e848af246bb78c1e6a2f47d88bbc60ebb20eed22e5f8ab5b8ab838f12ad9622ef179c7e5a2136117e7f8bd2ad6e65a0f518e92b1fe55d84212abb0bce2a7108f3fcab075aacffa89c44263e769271d7515da063a1fe55c7c8ba3e83d4455897a0eff5d907769c65a99))))
(br 101
(br 143
(br 96
(k 6 8 0xbb1e68ba4c45d26a326a8aa9c4c887cad860debd25a9951875bfc9abc53e7f23a21ebb9689f28e2a8d11a498849867517717519092568ea2a614f851af4444f2788bfaa9d54efd)
(br 126
(k 6 9 0x12913e79cdc5197629d7a12646aec53af6a2710f34a56e45d095d90f2ecf32a288cad6a8116a3ad113c8b72ac799296191131ad5ee28c88ccc53b0cb58da443b6ea16b1b9a8753b622f1)
(k 7 12 0x50cb7968c39aa044d85b19c635b8b78a83f8c6c32d66a9125a9abc41e31b9aa3a8ad848d91b8a91b43e5a8485bc548ec26c21f62ed4e61c6d1d1093ee37151175294655cb6a24d42f5463b5572d789c48ea2a176879c45dc568216af70bb8dcb451e3715a8a64489e214f1b3dea22ad098e88ec25da0feb75442acf25aa462b11)))
(br 125
(k 5 8 0x2fe2284897c25fe3fc46a6abf8daec8ea22ed0bba789ac6d7f15)
(k 7 12 0x18335474a2a1e132812448e922a78d9e24d49aa9d8329132389823061e2dde68890f2d487922ab9a85bda4889828d13288ad63af72224ac88c75ee8491178bb405b47cac958a34fcdd414c8ff43c87adca0ac279a36bf388b716e559c5220ea7994b3534c5fa8c4fa3583150e2489e24d5296091d0f1918f199cb48bca48da669483f93f334250e26b332670938d5576176811c511102fd176aabc5db07)))
(br 125
(br 95
(k 7 12 0x19e8aa442acff1771b968f38a8f3474cf3b44d9e7150fe4551b4daed029903fe3b511770997909839e60e644cb4a28a3a8aeccf16e9387997664a8c5297a91a0935a8c5636710a3a36bb33e5a0758daeccf16e49d929d8e88d2dc93a8cf38ab04849518d82accfa8c6e6a1371b33e8a23b03768758eb2d6372b15f8dcd62b11)
(k 6 9 0x2de368aa444ae2a4bd1b8ea6484909978a8c7448d3654657158d881c7509839c440c5bc6e3a8ab043063a2369b16ec15d91d0f335454a28b78ac8cb5488cf1371b08f2de564dc559311))
(br 131
(k 7 12 0x40d0930c28e36aa90346cfaa722628cfd618811c4f123b1181bb41568130e062ac8ba8cc31c451a6c94a6afd8db3c48e124d49b8d9fa1831d445293f48bbc478c2484c6e861832d4d5234a4389fb1b2064264767145888f18492945d098dd0cb2bb1093f5761ccc325a84a8e371f)
(k 7 12 0x40993611024899233c89244c98da8c2462a2045ea2a8ea4652b71d68d91d455eef323a8a91d5b853c54cf19e8fa248ebde362128dc544d556f7799c41372b27e36799da84838d1c51a7c408e32b282f38a9033dd1b286a89511271b51a063a9923a28aeb23b0346d9e4d51d7b893d1d2b1ef1d76c447b8f394a1246cf78e88b42427e36a79a88489f8da8c51bce2ac1)))))))
(br 68
(br 158
(br 101
(br 82
(k 7 12 0x424759ef131f6618bf959ae1bc69a1d77171165191328ceb3f4ce6b8f715245c544ce2617ea38fc26c28f2725b9de7e8bf0c33ee2a272d78b88319612b151845e2ad72268f6993b22cbd17a79c4c9788f91e37ac4c39c9fb177588f09f1f7bcdc8988fc2438a7643933155185493f1f7585d8ea43c7dfa5045b35e1e2ec424fb519a65da1c5b9a6bd176778d769a6642ff)
(br 138
(k 7 11 0x51186751170de755488bac2d34fac43ecd722d621271706f589d5521615494f472dd7a730b74c879adcbd3889f35d5707545ccc1be2e539f61d51618d86eb43d628f27630cea22ca7226699de9f5e87daec3ed7687adcd311f5dbbd32132bb3ac4588b69c4c5d93975916fb17669bbd62ff)
(br 66
(k 7 11 0x2ee4234e6e7f8d778adc7f8eb43d362a27f21e9b1ae5d8ff87add4e34c8f242ff4faf451889a2ed34f90745d1f39921127171a7131463bd2709949333ad1e3f50917675c85fe16390c1c5b9a713788a329c930b68f3fc3f4ef2dbc61eb1)
(k 7 13 0x5145c28a768bc7c2de432911375a1e3fe42bd0a32ec53b4e4213ed389854bac35e5e3793ed38b871187398782a6523b62f3984ac44850909f83bf4849870f58cd45f887a04ff11f84a0e87bc57629d7a30c7ebfd3718681075c7e6e7f9c5521468fbc4147338fbf41bdd67ec5d131761944f55d467e9a637a6a7fc245391e30d4626ca31a6a72d909789137fc3d6275))))
(br 107
(br 126
(k 5 8 0x14b033ac2651795a063c5e6af22a45606455d6455e6b70ea45ca094190bfd4abb)
(br 121
(k 6 9 0x849f629532a326e3bd15242a54eaf418477c8452a2a814e875949e2af0a085190a744ebc50a2754a10245a762ab722a14a42cde2e4e4851159c90a5b1159ca6e1245442547377d9294dc4dbc532b1)
(br 131
(k 6 9 0x1e29b3ec7f9e2bb0f15db4c45da62dcfb265765f1213c53a69890a74f1266ff5d827ebb7fc85f6830b11095896e6b2127b13a8b51828c9935ac5a713)
(k 7 11 0x58b4c8ba1287aec45509212fb419094554e3ec7f9e27daedde4251550440d44f109d3c64ebf1097d9d6b1898528b6458f13dc4cfb1157791716e2608d53c5dd622e455df3722677bfdf6b11f6539debb9ca8c40d13b08a744e7227c8b18c22c459453a485fe26de29928298a42bd4290343c17741409ff211373fcc290af54a58446ce4631333aec29caf62ab7))))
(br 95
(k 7 11 0x1f7032ec40d093fdf619f0351c8a9e31d32626a3103898eb1ee819469952822e0651c4ceb8aadc22b4b5185454a7f14b577b88aa75d60a38aa75f645d09048d46fbb0c55def30a3899f6798a35d8b728c296624912d52a64518a5a8d9e5397671818997889b294579767b2dc848a5619f6a30a91f6a7aaa6a2ed4a7114626d5e3fd7628c7faed4a9990c1c22c9b4acbb819173cddefd)
(br 119
(k 7 11 0x90c54899f66992344c5b976fb8aa8c5d91717709455a72f113848a32ede230c9a94ad32ee42162d330cbb3b61f0709fa8c529fe12147618a858cff479082c6b72987bcc5788bcad76454949e2bb0c9409e2b169bf44cd866983ace51d7d8a311f7fccd76176b725298c1e1e18669977079083ecbb7fa5ea31f63ed76b78a88f1febb7e85ba8c84a268790f83b0c1d626d31433aaede2a7)
(k 6 8 0x1093fc499927fc5672a31d623b2f818bd296128aadc4d51da88bb20630ea31d8489d13f61bfe4307)))))
(br 107
(br 120
(k 6 9 0xf319e7690575909798ed89a8c758cb29c83bb476a650a22cf3528659d69947e0ab716e242fd09343c15322a651a651722e7722d4abb)
(k 7 12 0x81a944259683cd45296efd0fd2428fa6576212cb212a358c1414f038e8819fc58a8d33162eb8985eb3c89a12ed07f4cca384a0645dd6b1a9a3c8ea5a81aca116eb34c2a5d669c5c5896f0940eaa32cf39a9fa3cccb0eb5eb3c3ec799967dc2546818fb45dd6b182cdc2a4b73b6aa2ec42596b19a843ceb20675cdd6e9921e3ad037ea9c819e65d90f65c260b29))
(br 101
(br 130
(k 7 11 0x1de3fccc1e67f99c7cf71091faf78f95758c5b87ca41fe661fb338f9ee4cc7ebdc23e674991f51ac41ef61212fd8faeea616b0f09987c245abf6528102dc3e522126992b3fc4d0f999ee3f5332668e93379bdd0f8fa3c5f921242ef14628d534d91a77c7d764dc8fc856e20e87aecf70de29cc61de6f4c96e266fd49c7d6af1)
(br 90
(k 7 11 0x109175959771b2430f07518d625283fac67694a147ba3e2565dd6e2e31c8fc861e4de0f2d10f639e23dd338d90f1523f90f5bccc46e0ebb2c278a1f1faac744cd0795a3a51d2b47449cd50a55490cac5556d4d9de754c84d9a7171de78a37079cbb41771b43e6623b1b7689317a4998424e5624e1e8d17a1db2b15231a46375310f278ed31a8e3e47c2ecef43e6621e3e532769497a439fc999558dbb60efd)
(br 82
(k 7 11 0x1dad34cc8baecf73f48f8a31ce663bced699137bcdc84879c266644da644dee87a3c41cef43d1d30afd999ee54c61cd4a98a746bf63e34c8d3f44db0c4cadc4c89127d7b6516e69d55db1b21e998fb5d9ee475353f63e45ddac7)
(br 66
(k 6 10 0x13e31d32bb0c6798ed288f747d0743c78c74ed4cadc9692d3b6ca2a29b0c718f1f96adcd33f6aabd0fd13f353c887a0e7f20eb734e5a20e7dadcd323687a1335099c6d098fbf6aab1)
(k 7 12 0x3eced1fa8389f3eced8d894aee122530987ac443c77aec519de54c7e5a14ebd2ecb11761175198f2d8f89cbad1b76a6c75a1e24e3647d8ea92667687d29d093b63efdaa830e371f186a72ec1871b8f9eea9212424fb1e48d8d92f87ac66a75)))))
(br 95
(br 126
(k 5 5 0x48509252f32531b0cf3b6062d481bc481c6d7707)
(k 7 11 0x106a512789ad4bb15120a769932742626a320614a2656aed89893a0675c4cfb82adc778ef0ca5a9ee126b567c4e3a1ee9499f1323e94864c4d9ea39ac6c77852b0c5194a993ee3a11b7daa47da966a4fd033acbb3de0af3084cec76d2cfb5189b0a92d59ec311d32535679358fa8e360a9aa96a2a4b528e6acf0a53f871325465abb6064245396a969039ac6c4c8f3829099abc57707))
(br 119
(br 83
(k 6 10 0x43c87b4c4148787832aedfb290a3619a61327ecac82ccd76f116e10a51b3d6a2762dcc9294e7335d84cd76a508733da65dad5fa146cf0d328d9eb514694aee6a146b732535294215a651ad5db1b)
(k 7 9 0x1053f50f1624156f291e628c79c3c7ec6d6e4bd1b3f58f1f10997a0e58cd37e9e64d45abf5298daec79a0e596362ecc746e3a7e87dc6c7e8a38dac66a20f4b1e73f82b3c3f5a62c452adc319325e8c94e5a663ad636ed))
(k 6 9 0xa3207071d641606b708ed46068f25e99838986652144790ab56784891e5a90acf9a9434d44588527adddb1b))))))
(br 101
(br 88
(br 130
(k 6 10 0x42484c3c1a7079089b1dd074a4c787d1c9c9faa7822cd340bbe56116fd156d383cccf72665858e3f5078787ecac99bcdef1f)
(br 90
(k 6 9 0x43c48a148da1e55c441dc47a6d2b89a0e215114861f451369589b28cab83cb48d88798f4f0b215cc69b4ae3e1d4872ae0efd)
(k 7 14 0xf2ed20e43d0713e478fe2452b55c44eb2d1079693620547af91b7791f43d1b7e8849d687a3663d7cef34cfd42d5483a5a1a71341cf23f50f2671b2367ba352d3ad1484a1e8d8759ef112571b14f0f468c73c91f14e4fc6cc72888da7c8dcad0e46c7ba1e8da34ea4250f46e763dc95c6ca79fb0f21f099488fa7c7bcac20e7a7b92b8fc3d5735)))
(br 118
(k 6 9 0x4faf483adc89a0eab42846cefaaaf48d84dc6eaa9a91f7eaacea9109f2acb74281e32d51afcea99)
(k 7 11 0x26a46e5291236879fa2fd8e48848b1e3eab13d42a0a48adc14f4adfa7510f7eca50245c4d58eab11b7eca522b5043e1269c153230c8d92c9f21244494cd63675548558ea94c6cd311b3abf41864f9d431aae3646e533548a9c28a9ab0d221a693444a29fa4466a9155899515055b846956234eb351e7055481022acc6fdb1a4431d370f2c27ecad6af7)))
(br 95
(k 7 14 0x5ac6c4c96b1316e3cc915196b1f0fd424f1518a92642660f29819d607551cd42dc9916afd48ca636a70889faab236a74883f9d53220e89c0cb2a6a13e7559529a29557ec6c8d91b89bad5240c9ac6c0eb632ca710ca54bf4998dbbca584fd16371351854c4c61c1c3ac7554c44fd0ef40a8d6acf054b26225b854cd44d43ad7d574579bdc5e8559131e355519d532ed)
(br 119
(k 7 10 0xc74a48dad444d46193458d9073ccfd1fa31cc9a2c6d52cf015c49aca85489331b5bbb41e7093f54628af31073cc95bf68ac3878f341c4e546798f3415fa81699452d47e946cf28a265dad38dac47d887cfd8620e8f3c5a626c3b5222442dd22ed4d935267453b60ea30ca214fd12258992cf5ab4e36a7)
(k 6 10 0x51622eb40c4156e095d7d1f11758b728a9ac1ca2a6b1181a2c51921839454d6233f11e4e55664c244899224454936c967848992cf9a8b116e2deaa9aa445bb25db1b))))))))))
(br 120
(br 119
(br 133
(br 101
(br 153
(k 7 13 0xc51329d0992f6330913d4745ea84c5b0c8c12a5a972758e91b948a10b595ce60a2dcb56a965252b29d49685546e3a9523ab516ad507344939299093fc15320955da643e87f5ca7c8c9635be3684a8c3d8be3fa857b311764f535414f24153a4d636172569fc2449f5c85956a5c568594caec439325ea8e5b0717a12abd9684aca68a4f5199aa0ac1)
(br 132
(k 6 9 0x5a98e931322663a94a0a27e6aa30bd519264a6d297083879435d82f52b3d4148ccd546c10ea43e529a85da1f3d4d57a43e0b31)
(k 7 12 0x953144c451c8cea82ae4206523060aad24660ac44b43a97b1bad8b12f64660a620a2b0652bb0c19493182c3e9e7d17612aa32b4bb1d6360f28d982951d456b561e1ccc72ec4494256a5c5d91987a744f52e9195d98c6e3a18e5d92330546953545c8c148d313a863cc4c1147234ad065a25a41e42b90c187cc60a9918a98840ce5121131d27a91a0f2121e9c843e0a8933cc6c6122872642648998c7636b5)))
(br 81
(br 140
(k 7 10 0x4a883c5e8aa52aabd0994a907aa85dc1e8b290cfa2c74439554c4ea424a75e99e17e53d7733838adc7c6797aa19c867a54b113abd2945c9294a8fa7560cd453d7e33c9ca6d622fc95609474740eab7266bf4acf45fcd5122c6aba66831830f18267d142757b1d5089ea255ad5)
(br 152
(br 68
(k 6 10 0x7596a652905393629aee362c67560cd44c842a64b59c8a1d756322f5b8dc7445e5a15b8dafcb71334cb1e3ad51075d97e485035b94714f8bce443c3ca090e39d8d8305)
(k 7 10 0x3044e57a46c82ce4995da6c5e8c194875355054cafc2463660822f635dc6cc1848d521f1b13e504ea23741595772d1aa2c67326e371d4ca548e88b3060a26c60c1532273058490794a844b426e371d4c9392b2a3c1cc18289ca0e754243ac6d7ab9))
(k 7 12 0x23a9491d8d89b9cb3c1624cc860a2ecb12f49994c1c2ab059c91d4161241e52ad03ac1cbd9a891a545864683af65a2644c97a9716e29d7a1d533238e8973049694390c1e0ab921216e40a829aaf487ca582236cf21294b05074c8852d4849d4b14d429cea50d7687ca42735b3a94324d3267c745f8b72fe3a94b5512246589d42ee36acaca18291d04ea25d238ea6483af5722c4d51aa58ca55b3d)))
(br 93
(br 131
(k 7 10 0xb50f699182b1929a7a9c2862e5a92d41532324a52654e45cc91318bc16c673145a787d14a82a9c82a664214b358ca0c2254e4c452a6b194a52a325054d5722dc9f26aa5628c504ca565ac94a42cc145c98a5854233ce21429f14aa760cd4e64d5050aca565a82a65292aa2c54a9ac650733)
(br 96
(k 6 8 0x1191071f10553cc49aa0aa11332de5213f2b82b144a58a18b299e829cfa50cd633571319a9350e6953167b1b0c92f52a45e6a5144a98b3d949339683da84b92b446b160b43)
(k 7 11 0x4645292b3117212abf2c28926e631d19e475315a85563b3f10214d9249cc4eb3d14e2428ead51914a5a94382cc5124c42f5299f93216b3b192bd4a441a6663434a8a0cb453ca43c9319c9434c5130562adc50cea2dca7a7a81949624b447d439ec75320b2408db43828586871d2872d4654aad)))
(br 73
(k 7 12 0x7d31457d0c2267a4a6326293d465321024ccf55a27c91262c927ead09ec767e98a657f1b12d485922aab925ca1a263a22446e62215129511f9fab49c94ec59489712a0d68f9d67a0759e92a6b47e3a8909e9d4b5449720bf1b4acc53247c90ae444e72c50b94c8c59ccc60ab70bf448a5252bf5084cc75054a55a2fc44a9c5798e998c84cd16112b563a36bf12a82ade62d5)
(k 7 11 0x28433afcaaadc4893d5ac6c91913233552462258e2d52f1f0ea5a8894c97a21e8982cc56e17298a32b7232262c95cb3c2de632327a264b798c0e36414970e71b232464fa264ad466aa4d440c1542af83850c8436c65231625ba5c232b739c6c1f55a0fab12663222cb526542af15a5091244d234c844cc56ac72aa9ea9e5ac0daa9b)))))
(br 93
(br 131
(br 148
(k 7 13 0x13228d96539f48ca5425d6249532ad26a829358c95752499d1e4aa114261b144a98a2066198b0f9e8aaa93338285d095224a1518a1316661123e94262cce7661b066a40c81cec1fe5bac69228cc30fa7b9acce4a9d12a1864cd554229cb713a50b0d8b210539873d263354486729cbf07b2654e133034d9f64a4f4818bf99c952ac9)
(br 130
(k 6 10 0x4cc22c4096277292450aca7739aaa929d99c5c999339d8a4ccc99ced3b25286494aca66564c48913228c99b1a845b56344b14564f6565314cae66721)
(br 154
(k 7 14 0x9dc9492a131b2368cd6c50e4240e3233d2b4ee4b470812f66227d8a46c92cada646d214268650d2b61cf45c98a8c88c9727545ccf90853cff3183b98c7312e6b07d2b86e1fa0e7629d86c108d399fe61a8c62921466c23167233e4a7b4e84ee4a95224a1ae444867a77254ab059217e5098aa527661c5c4e8955283929484a0542cf0a78caf4e333)
(k 6 9 0x2671926262bf45698b2d22e8481168b338c9454f6424ee4ab12129ea622565a2073b1472deaa32e8a52cce32bd0b913284a668ba565a4849dc6e7a4cd170bf99cec1665e2541ae66bf9dd964ac9))))
(br 129
(br 96
(k 6 10 0x4bc94a8c25e9564a52828779accc9a9359e837cf4a4a62fd949354152992c3c1ec9f929254f444ca5460719acf5297ec6c3f54a496522c4bd53c4a9429f0ea58a266b19)
(br 103
(k 6 9 0x1724a88950c748e8b59ec6c64a5e94836a24a12563b251ae9694f84853cce84a84bf978d78da8c20d322551669858e62892e63a13e52cee324a44ccf636fd)
(br 152
(k 7 11 0x4b50946c14a64cec84a32bd24b294a98a09b8e9933b4a490c1512b723a2dc2263a9f112a59d899ae433a1e90a66898297a94bf47e88ea264a12b1d415190a52d4958e85b43c2fc860a89a385cd944f92626c5f5ba542369b8ead67a2265299)
(k 6 10 0x46c449413888964c9458a0a28e9921325464408d74ccf63a1328994ab427b1d4a55a274c91b64a8c98a52435e3b3d46441464ca68662c9512b723a264fd90a3215b433f44cc9666a5))))
(br 135
(br 141
(k 6 12 0x1314ec1f4ad28c56a4cea0eea32124ca4d2a62ca43165298bf44c68232653252620c550e7a630d731ccc1ddaea360cd456a4a9884cd545b932d70752f4953889b4ccc46497a274713ad6e7b1d)
(k 7 11 0x8ed6d311052664ac126250d833b25210292ca494c155a4a43dd6dfa13292a75962866327a94a0c50a7ac360cac65a4a4e91d2b482a524a56e1c4c94cc967e112cb2644f63aad23a8290544a63390993884ed55313d94b2584861c144acb931458c666a82ce494a324d462ca482cc5192d8a4cd4e264bf446962255920ee812dcc926a649f652112c382c958333))
(br 127
(br 141
(k 6 10 0x5048e893292fd9a884cccfd2d44cb5c94b167b5b09912264ca64a2b48ea644cb5cc59ecfc2fc9596f2f6932d26a29cbf64a53259992517335193297e92d1198fcd5254a546c1)
(k 7 12 0x7f60c7c6092505360c7c0fac19a89994c65a73b0b98293f8e88c91294a7b3f929054755a52c52d8dfa24d9660cac3063e4fcc1928324f64154a25295076a11f44e8e2892b41ecc251afd8325848ad5542256e4c88112a9956cf435ca19fc963b33))
(br 130
(br 149
(k 7 12 0xb92433111252c942c689ad889242c5529331a633c7cb189969a672198bf49986ba4c4c87f40986282a4d8d26891eeb647c9d9f94aad2668e849c7d2e4b5332665a9331f08949a664cd332198b2c2e4c54c6661cca7172994ce3ec1)
(k 7 11 0x894c9fa31444cc5824249d30452d255b3325ab1884d8d1258e6224a652c6892b5822e4486628913b44c94ad08997b041372fa5bf49084c5129f26e96cb698c12823f662a4a24565024fca5a4ab6671f))
(br 132
(k 7 11 0x2f53b22531304d3060a54a59784a97a67cbe7a92856a548913b56a4aa533e3b3309ac653951897286a55693305f92f50d13492731999cd58317044d94ea15a4c983414a89fcf63a17ec919f1d2bf29928752f489097b18e614e756bb066a4a44c46bd6d2b2f27b1d4944c4465ae2b76398cbcea285294cebf3551844c743259f252764c93b264bd4b8a367cf56b1b)
(k 7 11 0x13b608d38eccc8e94528b294983a9131d52cac1831f12e204c915a50b0d8329958cf24aa499e18ac195ca5a629289232cf1499a8a58cb066717045d72b1cd5292871dad9251634497264cd45692a62993296089dc64495364d4a56ba248ca52951928e93d13e4db24b19aae59e0a35acd51d2f45aa649a8898ec844f51d468a0a254a5e9414c9c6631b)))))))
(br 101
(br 98
(k 7 9 0x4d424d63414a42572958bf44964613ec1a08b19a8b12dcc394c3c6193e2669f58827666b794c1c5687f4f9a61335ccc41163fa7e67079082b666971724ad6b31266c18f8b125c4cd2e4eadc3049d99a7cc3163ad858d6b2b98a4e1f05)
(br 88
(br 131
(k 6 10 0x9b125919fc4d9171b06ba784ec3e4a4a636a32468488dca54792923143294db4c3f8d52324148ca4ad52cab44f9f4a1458508fa6f0fa9f58c414de4b0fa2b4eec32b284a1d4733)
(k 7 12 0x46494c3c43c94b5eca0858db5c8cce66b09232fd21e5263f0527a4a64a47e324953d2b410ea1929ab197e89497214f30e524c96d2144cf4264b64ec961f2313e1464c9865b879358489ac245053551c3c8787fa0b3943d464250f23f054fa264a12951c3d0926642494a8e3f05568a33f451c3d5921287cd632c1))
(br 78
(k 7 10 0x15b230a38db0428e4660c7c264c394860b0e6a17247d5a9930e3a2524cadc94b064b0f26a2dc4d666bd4b892ca42f6673560c24a4884c7c0939ca7d7256ccd2e27294c3c5c95b1f23e13f35206672560c14698a3426362b4a32dcc3879554945565abd1194a55a117551cd6ed508761972284c35ecd494a929093b92c166707)
(k 7 13 0x1fe82a128da84b710f4252ead172265294155a25484ad48e93282ae662354b524a475253553228d1b5abfc8e9aa929254c8b1c7492b555a475355c8d5127354756a265830f27a2b6522e4b58ec242c73110fb1d2498c256a34ca327d722c699d255a24a21d32a32c298a829f60c15131f))))
(br 105
(br 98
(br 130
(k 6 9 0x2942e54e5789733d6247d2152bf4529294e562225394f91316252cad4ec114916240ce62616e3ead272123392be962bcad3d8b114b44c4b9ca9c9c91394ab5162bc9ca9c9cb0e5707)
(k 7 10 0x13f2528290a4a94c6c29426a9f6099eb1928c30852b4938da9e53031128b921ac88945d1b588a7102ad12b8ba36b194bf496a424952158890d1d2b15b57963399a88b25619d2b45a5c16240a2d86ad06b8b835cad86af0c13a8b156a9e5307))
(br 103
(br 92
(k 6 9 0x60a36a726a46e3a0854d67b1b64c244ad4f05096246bd257354149e88f9ab2537071054748db254e45c4cc748bb2536fd)
(k 7 11 0x24a4d60ea120645d197e89b8390509994a0a9ac1e56a711b41d4626b07425422949591946dfad5095a264b0512583a12495fac953b048c8465470709b4c8758cbf52a25230e6b0726b0950af484822d2ba7a12649f64a1125b21c3aa8c990919f5fad58c8d520e35a3e3ec94838d57ec65363552523611b51cd64b0923220e6a4ac8392c1d42b1))
(br 88
(br 86
(k 7 10 0x1079eb548d91b8189b5554583ca40eac141eab0924648e520c148e268b7f929848266ca28ca794a2c94a6e0f2522e948c9284b2a5259929298c89d96c9194a9b8fbf49389cc1e4a2735520e8bd2441cfa14945c1cb3259985935e521825b26e3f05)
(br 92
(k 5 9 0x26d0509a91382d6d239ca8c42909212859ac6c519370705ece53d4291b47d179a92147e0afd)
(k 7 11 0x6aa9c919aa9b0853066a41daa48d074d851983356b84ca9c9b1ae2651f4dc8c4d497b254ec12469aa7a22e8e305924dc1e4a7d1fa829aa107a3c946acf4fa58d138f82cc944c9ab3d1257ec7d3628cc108dc254660cf5ae8910951884a8e3610b294d60e2324ac4d91625d5653076a93f0ce51c8c4ae521ac33a2e8f07929390a3c1e720cf2341e532512b949216ac65faa1)))
(br 83
(br 131
(k 6 8 0x4ad87351063ab544ad864955a5cc1424a7d4c49629e9ac94d6c90c1265aa4d498c8d933d11a51d32608accac56a6d861ab310d6952b59329)
(k 7 11 0xad30497a3646e4660a644490a4c891a648db255a325832926a192b92b65e928994d4a51139ea4ac9608c1266a51325684acf582c98dc240a54cc7449ca656264a53564611260ca60648c60c7c9192b60ca62e1133d2e427daa52b049eb2636fd0a52258612b44c95824ad131272947d5a262225fb1f3057305))
(k 7 12 0x254466b6416568dab46b97a46d2512a50c1d5e28c4e626929ed1b12561c0ca4a4b05132205870756892b04bd0c94d6368eae4355293da361ee3aad0c14954956c141353db25720f6c95688c942bd2e4ad5184965282ab5870799a742d9365e84dcbd1b1324151712a9949bf57210599a7444a7c35e964a4d54d49d8da8d831f)))))
(br 97
(br 98
(k 7 9 0x41495c0c52c3c4a6060af9cc4e0a87adc9290343e5213945d6e0aad2466794a4ad1712395c3e5227e3c917330f62674952cae0afd095cd42754f298187b121ac84696435a06532b5793f19e2c4ad94c0c2fd42589595285c672acc145a5032956ccd1707)
(br 103
(k 6 9 0x4753930525182928c195c1448e32fd04896a20a52a448350a2e670710746494c95228e850c7494c948294ec126a28aa194c1e5703)
(br 148
(br 86
(k 7 10 0x4e444d0fb2895bfd0f40e4a2b74982a2451cff3a844dfe8b5888f21281a268b648a32748940b0440c53abe5628d034d9032924166e438814eccd170710220e47a873db28c91197ea0ea1ac68a26c8b192a710345850a876540a764b23)
(br 80
(k 6 10 0xa290a82cbc28ca71469d91c9491a42fd03f4d6af958a34d8ff24aaacad162061655f2b53840d36204ff95c953b0704d4bd3dc3d3ac1)
(k 7 11 0xb120e60a9c28d3a08b28e0eb14d828e4a7ec8c4955e206732bd927b099399460b264cad5f0721e20c7512e56133252073564b054e7d041d0f4c9822071d2970f3250b3db285192b53c1c64b066a29cb7828a302c96e1e40d920b29d07f3187f2cb2656a714b5198e146a72de1e4741656ec981a6e4a89)))
(br 153
(br 83
(k 7 10 0x105495090fa4950544925424c94155ac12129f9253f64652a0e325826b2624e8c91130f608e62f4adc242b60ac15181331d0c1a1cd5052ca24324993684cc75052cab4fe7b14a8393f3f4c126b073984742cc155a7b0ad82b04ff2b)
(k 6 9 0xa510545c1c8e9355e82b29145c1c28e7292b060aa107b22e4a48c4caba409ee3a24a595260aad18e5189aa4b0720d1631c7f0a36096c7e883d964a4e52522f4982a2d5ab1))
(k 7 10 0x994ad190a33f57a49532a1089a2d2b92ab444a0e147070eafd264bd9190720f034ac4cc8d5a44c5e9fb231214d657071092b51d89a8c4c45ec8e962f55924b411fa8398244cd6570f1624c892cd44cc74aca3a9acacb230483982893a82dac51d56c0d4f3d)))))
(br 129
(br 103
(k 7 10 0x23a2d64a6acac354294d68523a2da657e14e84c757227b3527b1d5ac6c82a523143f54a64a9d821f48523c6aa8427b1b41d3ec55892f25e47bf450b5462931525122c4d52667b1b1099a9ab075a893214c1182c91aa47532b50959225d94a857e8b119609234850935e9620b274bc92a466bd2d1626a94d549ec749aa524f56a58b5e36a3)
(br 98
(k 6 9 0x828a794cac94c6c09da256f215884f8ea5fc1e6a242b7112fd0895bc960a07f929faaf16249a9c4e95a242fd496968dade528b)
(br 148
(k 7 10 0x41c48d0748adc2de4a16f2591887add0983a6c2fcad8386b60a8c83883a3d6e27a92a468db5d4616e890b792c1c7e9aa3f4d5a0847adcd792c8d36b115a08b8dab57e1367d2b47ea255e5b8a3236b798a4c3da4643c44b5cad6086bcc50748e362bc15ac99fc6d26305071fb1b16224ad75b8b724a7eb04ad64d2d16193312aea99930712635d6e0b2b73f49964a244c5fa2c45692ac992c8d36a7)
(k 7 11 0x1094d52126b1911626b071aa4cc8d36126ad20e0ea87a3e469b5b826e3692c8c91b05ae13f4996e750d75c8b98ea344d5828388b26c8db5e46b1123a58d78d93f4988dd049fc74989af234da643d919609238d8266632f41c8cc8d36bd53cf44c9aa5691e3d883c248297a58b048386b919433da754630460a0ebf2dc232fd41cea305074388ebf44996f2582a9d1733))))
(br 137
(br 81
(br 148
(k 7 9 0xf6af46c5e87b4cb04465ae5091b56ac498a4c4c8bd12a99608bf2b52648c60c64ad5888d0d760b5482a4ab109535505ada4d125b0d591a0f2116e21f259188d98c509ec4492ab7838632967b1124aadd829d)
(k 7 10 0x9d87a371d0634e982d51ae46e1e8e8c16aa6487a1246e3abd08982857e631d8d856c1612355056092d35452c7492a93054eccc8c94b9292729725829059991b4bc90d04a1c8c4b98291b5e7ab124641512415823045c98244c143068282c24d613b0f425364bc2261e6bd06371f))
(k 6 7 0x2470f21e1930748d5eb118e56d2313a495930757849b2487a756f2915b46c91c94ada36978791d4950515b9cc258f1f))
(br 103
(k 6 8 0x5acf52545d294d45e935263635f93527a9aa553e264898e8a4a24465aa948899ab05aefd25235e4a27c22582284a4a328958b5e6a17f250b544cf63b09)
(br 143
(k 5 7 0x58d2918292c24ff09594c3c6096235484d05353a898bf4ff113414c8469025b88143b0652d7)
(k 7 12 0x22484ae4ad15b84b5c2a7077fa3a5693547426e63238789aa347f9fa60b5421e467fa12b11fe996ba9c7f9623fd1d2c5722450f1131d5390720eff5f84c5494d56a8d11260b5460a649194a425829d13584ac5af330d743d09448ad14e2133dadb5d8243c9ea4a7fb5e462fc87a9e622728795a9d21e56a9e0f29))))))))))
(br 107
(br 129
(br 103
(br 140
(k 7 11 0x112a51624d5729f1321c47b889fa295351063d9b582a708ea532513b359582566d53b04b975a4c4ec928e31b5f8832126d14e38cd5820fa53cd41f4d64d6372558a8c08d2c66ac10e2a7912d54e8895286a96210e3eb066aa314238a9424e4a9936aec113496a8a12266a5394a4d4d5055929aaa15f89aa22a1294529aa895d8fd4d4285ab215783066aa512250c458a8b)
(br 146
(br 149
(k 6 9 0x3898a93c44b5aef351271c6228ea6444458cd57623a9f49ae424c8b3aea2c902866b770f75f5d8a12bc266beb545857d7c579752729)
(br 95
(k 6 9 0x931326d17649a545093b4ca2c50864cd4e262a045c84099271519292e4b29c532529acb589aaee661733531676831468d852a0c40a8dd613b29126b90fe38a657743)
(k 7 11 0x1f4d6a31ec888b5849928b0b9b287ba8aec5089aa357228cbb588b52c484aecc540cf4588af2c4b54088d16a58c9e1248c75c44935c93f12b3b1464ed174f64994758b94991b2522c573435d9dc0d7351299a9933b1fa12a3eca43ec24c99ac6d4626aa326a9498ab5276af45899a47513f42be95286524ce122c48d5ccd57707)))
(br 131
(k 6 13 0x5d8c946a54b9116c50b5426224a51a22d8b3d01bd2ab594bf4234814452a5084cc8d5195e146815aa545aa86521165d97c5a93a45ce3494484aa8d9210638a2438906a184818d1a58aed7335)
(k 7 9 0x53c744a94f291119a9114a60b4908945846aed3235549222955a94f3d23a82a36475e629c4caec29d3e9388ae414f2960845c15e62d49314e53cb5a4a2e22c524e9a98a294bb29c8ba8e8618ab5132bb0c94a8c916b433191d38a8e3626a93a8c4cafc4cae5e60a744973354145a94f291322ec4aad4a7448995cc75fb31))))
(br 93
(br 131
(k 7 11 0x4b49693b92ac42b495969232475192925133239eb5407fa8a642fea287998a7ccc459334729eacaa2a3a565a2546a92a115094698c53d094d92a751725692a8724a5a89b4252a999ec445a8d52d69241896aab171fab51439ec252a4cc99add2392ca44a5094a972296422fc51916c1112d524a849ed3a20450a1e57a345aa2ea5388519254e9f42947d2d6928914a952e50f35)
(br 146
(br 148
(k 5 8 0x7fab44650f4e9ec5fcc46297e56b048789d9fbacab953233574e957958a32decf23)
(k 7 12 0xd528cb7146418fc30546304a34696e6a8c15898c3066a88935465436a87fb0546871236a8bcaca712763a53d4388a64988b92667e4fdd615795a8699b04eb099368d5235d73f238872653108d264a331b044650e4ca943fd0e4ad327ba7875a573f0da51d3e47510469ab4f919d6304eb48cc62048d0ad60ac42349ac65824fdd6d543911474c12cea7c8d333d))
(br 152
(k 6 10 0x8752a9c409bc8ea0a992522260a28ca7232a56083692a40c74a48da45cb542503055684aa431d41533431329fc6c44a422657e4769e4a494cce1efd)
(br 140
(k 6 11 0x6f609d436c744688d88b144cdfa1b63aa50a517238bae2218a50889418e25ca34b129583351d6132c12386d2949ab069e9191742484a2f3522c9a9b512d5)
(k 7 10 0x12923688a2cb511db48d5ac8ad30491926d594875c748ea535518291cf53295062c44f62254a0898ea53550ff48d2b3d4ca9c6088d20a2266aa57e8a51366296b3d0a722c8760cd43d95b05888ad2749b2bc6094a569128b2d5ab4905396a7b889fa23a88a4d8223a88a5532b9)))))
(br 98
(br 148
(k 6 9 0x3f96aaf0f6a71823f4c1578912628130445a255a1ecad3054e9320e608b524683c95363054eb109b928fd4cc4cd3a75c951612244a2c449252ba6d6a1b49b27e60a2c12b3d609fa1368d92bad4eb7)
(k 7 11 0x22f0722e99bcc45e32fd24245e5a0839d937492e64ab122e2d48b45e3617e5cc94a3a671960889267192e60e2942bd732579cd49184cd3e8b60883cf43047517ef395d24d2137254cd170c19ea6aa709ea6a7545d822952511f3548a2e3229c9f24d73111179885f9a42955a4d9d67992844a2c5ca7c9094988a9d134c68f05))
(br 88
(k 7 10 0x4dc1c75c144ae92948a3a674996ab482851c1e6ab904fccd4a28ceb6a8eb29c499463054f4710653947339ac6436a4626a6ac658234c4d4b535a36a31aa4d6125aa6e0e27c44c834fccc88ad460a22a775cf45b8608fe9f0da5289f60a9da62366d2948d8949f4ad35c1c4ccfa56b05461e6a515ac14986a9e656a1c43c9f10e7f36c8c91a2221d194266a4fcabcee53072953725)
(br 83
(k 7 11 0x8ea4ac12124753549582a31114753560cac569193f5825ba2c2249f609432de7eeb1120f7111d6fd26ac1958b71125abf441464cd512c1988c116e649329b928b726ac18c8449d44da64a19fa1ec9592b255b290fd60848ceb4aca56e254ad0569fb295ba2488ae44e8b9256222249594b04ea1fab52521fb2944adc4296e3d9d6b9468d30c651c6c34d5a609ac7b2465ba6d333d)
(br 78
(k 7 11 0x10f20ea309b081929fe0e75afc568a39292aaf1aa8c88b568d54a81fe0e91ab4839d61fe469592adc1d6892556e12ab746546c11274655a3acc141c1833546bcd7220eb908ca7cff3588d495192d89f3fd16c15188ca942d94645b04359294d517072529aa3a4d4a58c893b253592bad7e16c39bac2b4b0a2475c950789a2d6f33)
(k 6 9 0x23c989824c546bf0eb26d12224eb26d2ab70fa255821fa8b25512af07b2dc9b92a5606d5b9752b9896560857cad12ad)))))))
(br 139
(br 74
(br 131
(k 7 11 0xeb129315e69b04e9ce66252cf0fd5cbb522ab04db253a0812266a9492564c6d9e44c96bacaa8cf98a4b1b76a8c3f8994d9352244fd4f2266b4313723318c126511246d5246304d599cd4525aa25675a67493892555532ed3984950291ca51126246e4a96a12ed067c6d233551aec64855c7c60aee6a28caf2ac469254caee52d3)
(k 7 11 0x12924a96b144d652177434d66233ced19eab0e6958ed4a646bb15a24e564dbae4b0f1235d9a61aa893b626177350bb6a8699566d146898dbb6630909344434d33a4cd57662823dd749768933ccc116aeb948a326a9494a6792b60aec629594d521aa84dbcc5a982a3a4bac2e63a524b99aa52d38f8eb1d652aeccf314132bb34d82679d7290679cca38d9a62ecb975bb64afd))
(br 79
(k 7 11 0x55b551b3cd110eb8c8a12e66b07232fd02755a46c4d46172928b99ac1c4d572538b944bf5d61fb3b1124955aa33cda71f0a12e4a38d85cc948cbf5d6cf0fd46c9ac1d4213f75c1e32226699d67d1d669a864a1353f52747bac91a36525310cb394d5d6a35cbb415f0744d560c1a497296a4b1114988bf5e624af323244850512ad52888c652560bf5a6c5)
(br 69
(br 98
(k 6 9 0x11b0ad49bac7592560b4c75c4c305762aca50a767a4dd6266ab06f8ca4aa569bf455817c889c6daab99a262ecab69c1c9a9fa20eaf16483cce222bc83aae52f3)
(k 7 10 0x41ca720e2fcaf2b5261d6fd53ca4113497e9334166214afd8c8fd094bf582d3928fd2d5290a19accc266a53fb4e0ebb1422133120f25519254ac8c93538ccd761195194ec11fab575b3c83875bf42ee5707a485ac6c2fcbb97c141c5135a97707988af2a669aec89afe4a2bc83aee32ed))
(br 146
(k 7 10 0x9b079b14ed8d862c1d5e50c3b4e27367aac41d27899e62c4ed2b64157e4db3e36a315a4e9da26d9e09ea0aad8aeb1828399e3061e14a6087726d9f4317e67a8e362565455a0fc534dd4ca5ab68395a2529d4da8dd628471252ad13294a6c3b535a5c1e46bb)
(br 98
(k 6 10 0x11141c6087999e2ed8349888579d6ab0e2bb34e0f350933057641c9375a262628fab4c169c140a55d8eb95a0f6d4de722ec50aae520d352aec56aac69a6c2ecd35289b75cae92fd)
(k 7 10 0x3545dbf43f4cf7592b5dc144d8cf5581c5fb2b5d90769cd446d4633cf34d90733d56698fd4ac3b4e3075dd548fa52529aa1a71f8289b2ac83a8c4763e94b4c829fa182fd95a0ebbaaab434d1b20aeb5181c5d689a256a236a35f9561a6a324d5a2845449b112d382ab4247099a9c57731))))))
(br 79
(br 144
(k 7 14 0xa12e492ac44a92b929355cb3c465da79879bad3f34e3e4d4758b769a9c495314c9928c912ed1dac51722e5d651889132b979b3e36fd0eb928cf8d8c534ced95812eb99fbcc2e4c5398b9799471b18ad38fc1418b2b4663646d23519960994a8ed44adc558998d996b169bfc3f925a38cb62851c6ceb8f851c6d9e3cceb32d193f4c512a5c9e675919314b9558b165cd66707)
(br 154
(br 131
(k 6 10 0x12a2c5aa6589292acf172ed51c6c2368cd4ddaeb049509589daa365c8c3f8172af92d2d9e8fbcc3155633cc579889758971fd4f6591931465946b94e84aa4a5cbad9333)
(k 7 12 0x2e45254216a755cb3c608c193a369c972c50a1053cf5d6b98f82559f493242e6eb3cd9e256eb262a376ae433e925ca2636fd1196982c543250c148e4b4911f51ae4a3a3e538ab76c6636ff0c595869d1ced1625098a3accfa48cb28cf35cc9636196c50a38dd24891e628e36b98fc14172cf798cb08926d9ef39188cac498bb422444b05a6a70b97988951b3e3709))
(br 130
(k 6 11 0x3cc899e646da6c505c94165a4ab1939fa44c8db2d8a4451b29325315a747292a099646de632c98a9c29d5b4969c7c6297289849cfeb9658fd2d4b124e24dfab9759a6ed)
(k 7 9 0x5acf52527a1b4a592ac49e92a5c8eb49e4acf11b5a8c1999399693f49cb992b143163665bfc5a9da99865ccd8a1fc444fe62ccc5c85cb2d8aed96862c44315163f9d6ed92c1c3acd38d8a48c13ae7b110c12e5971d8f830596699492e5e711628cb0955a899133115cbac55b4ddafd))))
(br 144
(br 69
(k 7 13 0x3b414f319784ca32ab156c529e7e1932546457cdd9f1b02d59ef395c44929e633e361fb293b4c595c15131a6232ed050a664a8caed4a232bb1195bb4e7eff0a54a58a132a7d8c26696d35d8a99471b3cd9e2acb717e55b3c3f5196aa223f652294ab9aaec4a55652b166707)
(br 131
(k 6 9 0x2de5a995dc8c4cb4c26d92888a37e8c99aad433e222ed724c99325041bad7e34d6e19f1b32d4635529314cf5592925b11294d50b78da5a69a657733)
(k 7 12 0x75c7c2bd325ab3c7993f7585cbae560e69909998aec52b144f6524c532ed051ada5176857bb5322bcf323ea352a244a45f9a4b9264e62ec3baaca35a8ed44b3e36fd1768d9a609395aecd39fa46ff04d87751c6e3e3245068617667a469b8da64579765bb54758c595c467a13651c6c2657662cac8dc4dda2eceb27e529d71f13575a36cf2264d497d2440d4dd68dbb64b0f)))
(br 136
(br 121
(k 5 7 0xeb1d657ca43ad7e5c95e46c8b5ab3c558695a87d22cb557849abd72c5)
(k 7 15 0x19e1cd4eeb18a1330f53b2c9f907768591a4b96299eab18a0fd5ac7c9b16b3527a2064a4d4752345794e45b54eda4964496523f4ed47c83cd69269065956a74ce7a2341651a4dca64a26dda7919632dda2356ab927a92907b093d8f93d4953699318c11a4792e457b541da7183aacb08e24960e4da64e6bb03dbfc56879389254c935608f70f5d8ad1da4caecb97590f14987bad9693))
(br 135
(k 7 11 0x1274114e8f949999db350812e4c917655cce6a13252aee822ac2467ba4932bb76c942d60e659826a8ab928ad246993b42b647254d83ae4acb3058a32c65c942757657b545d926c19a8bb32c1aaa73b5565d9cc23ec165a4dfb29)
(k 7 12 0x5d9271d0ab538ab5d9733505acc532a489924c9faad72ed1326a8af47e6a3148faed022d425e3e9faadda49ca44cc99bf5761293549931aeca0a6a8e93f94aae36ff07f9684693264ca56a19e12eab8fcd42ecab9aca6660ff48cd35d99e5ccd4c919e33c91aed0e1ccd54e993299281cd7eeb32c65929898acc7c9fa672939aac929963fc5593294c94e691aeddb07)))))))
(br 101
(br 99
(br 117
(k 6 9 0x265294143fd7676c444c9425685aa55251da4cae4ad88c7c2c5da253250a15da3e9908fa4d6254d2b48d1f4fbb5ff1905c8999fd5ab113656b160b13)
(br 152
(br 137
(k 6 9 0x5f86ac25131f04ccb509a98bd25a84b5505b789f13e49afe670b0ad496524ac27d02ad82b14798ea2dd25948992d4264894996f5d8e84dad44dab485aac44addaaf7)
(br 140
(k 5 6 0x475352f44d512d50aec7449976d585a646aa6a2776317b237e84a8bb4cafc429329ca7e16ed)
(k 7 12 0x1235d9357bc244857623505628b74cc6ad0d357bc3c11249ad5fa11a6aa24ce494f27b8b1a6cbf146a9ab492ccc5a98a569422f4a12b4f224d6d49d322d533264ed24d732b828226c626c87918b922526b5089b1896a25464b64654c27d8d26990a39687d1e45f92a9917e4e536b9226c6ed859292f4569534c90b24c85c8cb744b545849b2b6a7050893553e9cbb6131f)))
(br 145
(k 7 13 0x99426c30b07922e522b44f916b196b147ea229a911425da44476ca58a1731d12d4c896ae5db0b1dafd444356bb09b0909a4c7c1325b21dfe1fca7aecc588828c995896e1e2dd1d3544c90ebb1654495a2256e9aac6132523a9a9532b5aa4240fd37d3d1a495325ea845753284c7d7615aaea674510e518875091f250a184cd56229ebb1468f90947ae4225468f8fd47ac5da23445ac458bb58b19)
(k 7 11 0x9a9fe79c24949e70f0c64991d4a61e252931daa38589b216a31324098c9da169f13638a169384c7c6a9da9a876d2535218ff43d0b9495d2351d0ff4ab5451bb442d624fcd4a242458946ed2929acecc624aff1fe76cac879437fa175d4cc6462884c3e161dafd15a4a4796296324c4ccb573050993b5470b2922acbd1d496408b9769052e46ac6527098f90b3162697))))
(br 94
(br 140
(br 154
(k 7 12 0x3050717614333839ee8b23617671286660738faeca3858c146dfe286c17b83ccc41c66651b061ea72667f83887160a9e1e285eec303ab052a20eb150c2425e369193312f1f2fc2864626f1b98a7e1628cd32edfe27c91aec619471b12a508bb38cce0eed)
(k 7 11 0x60cf4fd2671d0f64ba0e20f4748dfaed055b05ee43c3fd428b2657624234ea7073056221683ccc48e0e859febb1830f15360bdd4f4513a7ea1612b87a9c4cc2e6247cb143cff608c31624eccc85c848d8b127667538393b3fc4b89795c2c13e8b2444e91733a9c1ddb550994e8995d8bb27d2b54c5192e87a854e116a108ba29339ec8d62d5))
(br 131
(br 92
(k 6 8 0x2667f20a4c93584a7496933a28d32643f8df338283eccd099aac499a269193911fb1a3731a984ccff05262fd9589cccc51c8c4fc6e6aed)
(br 80
(k 7 12 0x1291318f94f94c140ce3fc3cbb948ff4a6433d09994bb458a3e9492942490aee7ad32724f5554ae5213294d54948bb27d333d90c2c2428fd94b19c876d4c5d9db4994bf45397614656666a730d3a21699ce499d25629e9da2ecd343c21e36ed14faacce52253314f61335)
(k 7 10 0x12957d3527a948f3af9a6183299aaec415324ce530b20a8590913f1b9abb434d0f2eced94a1229c90a12bb0fd30667293b4539da212d51dafd4b86a4249aa9d831fa48fd4d4b2a56186424266abb1330b12342d7687a1234cfd99ca48489abf4f24cbb66295)))
(br 137
(k 6 9 0x14910f3cc69a7e7aa107f27e16425dab9129426924743fc1542c125229c2c5293b6930550899c144b53eed5cbac28ea6999a627d2b42d090ee4da570f5380f2b92660a9f1a685caddb31)
(k 7 12 0x21ea4840d2612971fa5261eeb2161fc9f8490f42692c1105426924150b3f656919354e5295256106f84cf43f50f9492982cad823b51d23b0f292fd75a849a92b949da136bb3b499933769214cd76a1829232ec9acf49b1351fb2353cae1e11ba9a572913e46ea62ec4fb4e5699858952844b94620a5a9aa97305775384cc43b49da79363b6564ac3f656ed9890b4249aa570f918fd43dd6b9))))
(br 144
(br 79
(br 131
(k 6 9 0x5c9358c91b92ac41fe1e48cf35d92353cf444505b188dc954679c7c53d768dc2c5d9139294e41516c50fdb298a6a85ccb525156c5888eb53e6a16e891763ad62a11763f93ab9102589125cb160b33)
(k 7 10 0x18b1323a768bb3161e4749915625532ed85876a8434d6e49576890bb44b1442cbb4cae60b31112285625c98a2173535462bb6332324a29c79a32b19e91399893c1495bfd13465da2329d222bf10a34d421333b8cac4889254cae63eeb))
(br 69
(k 7 13 0x2fe0a7fbac7684a942ed7fc643ade713087266664a475bcd6e11a0b7aaca5aa915388d9a7471e73303fe3669c968e414f3998f39ea24538fe1fd060ff2951cce34de6a158899ca44a522a708d94adc1fcce2227e9132948ac58a12995d8c4c92995b4c4ca53233cc284c558e5e44462ca46996e99a7ccd7707)
(k 7 12 0x44c4748fbb6361e68ea345f912ed35496a3669a66163548da661f311a6176ed8cc8c173113564a4a4ff2222edfe875391f2fc5ba52a48bb8cbfdda1dab71dabf11f7faed32eb04953a62c4499ca50229cbb16a890d35db140cec55cc440c7235da67294684893a69a9c4e869a1d4ebb6a91b34c5ba3669aed3307)))
(br 149
(br 79
(br 118
(k 7 10 0xbb1831b13531a3a4d5538cbac526222c449ae6361575dc8ca9abeeb8cbf49992e5d8871424aa6460aada70b05ca5c7f999474d6360c59c87521d722547d28533235d91320c88a6a6375c1c988d324e69ac512133312635917675d25424e4a12c49cb04a0a929ca258a08fcd58241cc2a6ac1999fcbb12742c3eb162697266126452764a89bad7305)
(br 98
(k 7 11 0x43e4660907acac41a71985a0e2672587cd43fa1e0ea89b04349730799853b05079a8914ce5a232c17e9274cc4f53360c3e4b1112542d33409621135666707102c12c9332822b249cce72c1348970fe2748d60c94304fe1fa889945d4bccd725048390fadc9425c7f3e88130ccc46e8e1271399a2d1305)
(br 133
(k 6 9 0x41c53e3a41e0b311629a8b94d6221079cab43f92eb913344cc60a7d09387976224c14c50569a9c23f4196a222ec4a93148d5ad38e85688998a060a99)
(br 143
(k 7 11 0x6ac44aca925cc147e8eb3f43ae923ad7335888ad274b1282988bf2b4b1a4a24998fe7eae60a7d1357e88cbf63a06d304eba4a54ad1d719888792624ccd3a4a260aa70ff8ca3a0c13fcf6222b4b94c60a99)
(k 7 11 0x2c8f24cc96222aaa4b4e0aad0eb4d6222347f82ae47e8fd143117584dc4535879a620f350937ea6a2b5a7050ad7589524a9aa0aa160c4666a720e4d4fd8790f3ae223047ec6ceb12582b4e8e169828aac155a8cb043fc1c8cbae66b107ec6dfe2661e3ad3382a0e43ca3bfe32bb)))))
(br 76
(k 7 10 0x11d49afc49b0494c1c2469b0ee47c66530f07369a4e1de1e4a51d3f849aec49bdd7f0b0d5928bb8c92314e5db04eb8e91b3dc60c3c92a32eb94bfc43e1646d0f24aeb5392d21e60a0f3d21f255dc44227317ba0e758eb1fd724c56a23275bfc4a5fe5f92d3fc1d76ed)
(br 106
(k 5 7 0x1fa85cc50724a24d161a68953ab447e0e7fa1e20e7fa2d5a1a7072467fa254ebb)
(k 7 10 0x1127581854e7560ca4608a78c912349731d0a73c8d25c8ad0793aa9cb50eab975c4442cfd988b52ecb91765cbfdd6ed10b23669bf5da087ca58a8118b110d38fbb52e315294443392eed83aac3acc142e523147d0fe4dbb5721db071da975583fa5c7689721d763ad263fae494a256a0c65943c3fd0f8c91976887c965288b14759fe4450743c83bfcc669aed4e8d))))
(br 131
(k 7 10 0x8d9d7530bb07d8dac64a8491b76a8ca590b29e3655c3a98b710fa84ced7687c8c8589d6292542576f312a1f4b11d5725084bb048b6294f858f315679a547d0fab927679b153a2844aaecb907d5d9729724a464eb571e67f0fe45b150f33)
(br 140
(k 6 8 0x13316299844d5d3776c6c608bb91862c8cc18d88dbb51f75bfc10ed3538a12c6123148712eab76c2c306670f)
(k 7 12 0x3fc5d9722c413a2dd9d12bb84c8c4dd723ad5b7f93328cff30444899a7572eb828c110e4ea253784c6c9984cd12bb2c4c52d879c8c53d83334ec3c17660c2d0f4a9055098a4153148c2fd2aeb0a7888a787b069214f60962a1222c59c860bf479c3c8da670521e31617394490f21ef30ea43d3344c14859fa8293113aeb5f9f4489367fa1646d3382bb5731f)))))))
(br 98
(br 131
(br 129
(br 148
(br 83
(k 6 8 0x2c6bb0b22557648bb44a8ab608a2aaab7489d448e5626e1e5d942215228d2c630e561cdd623d564d8912c72b2b516b1)
(k 7 10 0x2b446aac40a6c2b44295ac31773340a745789b1da8b5b89acac2d53657a14ad61cdc4d95611ec30b53f91eab18676a6d024ac4cd0276d542d67a76d1d171308f2344691e815587595ac32dcaf11a588b72bd029b9b85da3455e76545d6814ec945799e1228b16abb5b87b23d2108192a755695))
(br 118
(k 5 7 0x12d116958951c577111e420662496d28913613f2511e715584da348893522a7d76b9)
(br 136
(k 7 10 0x133133b692b2d1335d8799764fccd1627cbb538bb3cc6d61cf49b85dcce4a28e9196846856ccd16590bb538ab33d166d2567a1365589d5dd3e6b1904fbccf629d361b451cbf21558a3a342f94e4da7d76b9)
(k 7 9 0x1174acb52114e3f52b1909d9e73792853ae6420a74fc64968ab26d7321acac434caf90933486b2121559f457ad4485563d8c6a71564dac57243c60aecb115661835b05773314545a6661855a14c153d1e3335))))
(br 139
(br 69
(k 7 12 0x814c5213b430d233ce5a9883893f2d2464fcd4d3591d67ea2244c29dd6d382a6a2a253853dbccfaac14b6cd6663cc2cac415f5589c1434cf3aacd61629d234cddb390ad698d3588a7b4caaab7339a86d24458cbb2568a9acce222eceb76c6453875b0cd33391b1a675ce467ccc85895b1d16560b161a3d2226ac15d86186d69ac42ed336187f69a055a266c312abb0feaf27ea7aade729)
(br 79
(k 5 6 0x1e6af1da999338989aabde6ab1da9a87f29a461733517292c45e6bb)
(k 7 12 0x1e6af0529ad5e2b536d3135479a64ad3356d2e1ad5e25c2d6529aa3dd6c30e2568a7cb5e634d331a6ad157759a6f3948cf0ce55d1eeb089c2d332fa5c799fc52e261fde6af0fe3395a4450538a26d39caac04cca697b684bdb62276ce48888d186779ad64e226cc3252f392aec15ef3558f31e73514e55ca5a63cc299a62db2979a34608d28ca957695)))
(br 144
(k 7 12 0x2ec81112a5177111a642d235d96a0eaab2ee67291052d4e657a261733344d5617311414539732326a888892e60b335da7c3acab30ce22676d495020c32ad033d889250b775a9e0a30c75add620a548cd49aac63216e53a4444ccea1033a35422ad3715e5b95713408c32dd6259948cf19f350ba7e869cdd13588953aca42ea6e30c58b4c5296f33928af38c15128b)
(br 149
(k 7 10 0xc15da9c9a9da891e64d64a222ab89844e229aaac2675960aed4f391362670b1da5660a4ce6a455584d6670524699c4414e6691bb576b90d22949f2acb90eb5cc966a1764b5562acbb9285dcf5255aae6220f6bb176338e6ab0e60e6bb88d65da0d6ab1113f557331022ec9b164f346c945d9131cc8755bb65295)
(k 6 10 0x46d231570e6a78d939464b90e70b99aac889118ca4a255252e4458a76d3fc4e90ea7609252e45f29c53b0646bb21e5787d5d96a089b6aec95998b54cd720bb2bcfb3915e5dae64af3)))))
(br 137
(br 99
(k 7 10 0x55c9414b39216ad1d644bce5a2964b410af46962568eb4b5255b8ab2b523224eb79ca426cab0d28b5289294f96a2c9b91c447989c8be8127d5a2b4a4a6d6e156ad4b8ab0f29b15a1e5e68b52893294b717ef312fa4840a3d2f9cab5d705)
(br 129
(k 7 11 0x12129227682a26d325464416564b4a3d1633110a15f94e46d561566188da4d7e815696e17e4dc94a3a52b77681e4d3126bf40ab427cad3d9564d92f45ade0b3105fc155a3b4a3a1f292522b50f92c156eeb0af9572ba4a5a15f45cce7a15e559f4999d68b29e52089a8c9440cc45797e53ca60a17eab0bf55893539b444a2c2ad724942fe5711a4a7ddac1)
(br 139
(k 7 10 0xab2bc55bdceb13952a471112629da623c8b4643dd1f2b55876a22ab2163b5054454ed34fb049492546438a5b39888d34cceb15e1fda61024fb4e668592f1568175ce60aad0af948ab156f71364e54a4e54560abe22f3)
(k 7 10 0x798a760ca42ae36ed06094af357957111828d9e6114a592891957250b955b05da34ca4a731b2924cd0b9cab45c8d324e72c13ce0a15ef311b52c1ecff3360aac82b4e229f03ae1eed27ca7a2d6e48e2321))))
(br 143
(br 99
(k 6 11 0x16e21c971ce8617efd16ab7498889da1e489294cefd246ad09ccc5dab74dc2c52931294ce0a6a55692522294a0ab55baec858b116b291062ac9b1722e6c69333bb5faeb)
(br 79
(k 7 12 0x11b24c2b485105b19fe10a7f98e562144d4b6c125ca7330cf428bf10aa7609ce36ab1175294144444c156e26a88a0a29ccd2513329c5c46d0e3fa9d82bb1218888bcec76cadfa30490c4476a2e95bf4ce415112232b478ff44460a93053f5218db4c3f6222665ad24b98284c5565dc3c60a720facf5cc446085da94cfa4899aed1233cbb5cc166a1ee26da62fc9b5dc462ef3)
(k 7 12 0x9cbf5d62db113dc3b9297ebade6ab12e0a73918275bcd5625ead1117ebcd36d3053528a5568931fad3608eb2b2a579911304f35f852ab536bb11129420d5669bb5fa10649c2c88a52bb5b876a1429556ff28214abb29e6a94b04f30ab5a94e252ab76bf4798a533c5ca5d5612629d0ec15dc46563ac295fad3111295fabb0aca9452afc9b5d9312b2a5252eb55bce2e95)))
(br 118
(k 6 8 0x3fd572b13ea721e8f12a8b90b63c44758eb7f89529e1642d8eb72465fa5634cbb8b8912ec5dc5c699761fe7355cad2a48c5d91769cad3e1062c6565dbad8efd)
(br 136
(k 7 12 0x14f1b0f6998834ce9f0b092a66b95587f9ec9ab05760cf99cb4a7a67354953f2b05397ec15d8fd245864ada71712b29f235d8bf85b1c5592b4dd3e5b8a7aacad2dd4e27c928aba7a0c929869b1764f89f5ca9cf622ea7a6c5696e27cf6a722e3aa9e95a3e4608b998459d5179bd152d22e55c9447cd54a083a789f53d4e7b12d4d6568f6792d2932503a99e8b2ae9f3d2c6a7cd58303)
(br 154
(k 7 11 0x9b0eec32fc818b14fa9c8d93e27cc33ae1e0f7276569db3ceb13e494a736858b3d231b81a3c2ed1a19f0b5289ca9d0f8b90f0cf10ab153c2d3e08b53d9e495333bcac6795e4ac418eb4f55a3c42d3352afcaba8614f4ad3e1b506cf13753eaea19d54a53c67cad0f0ab16d0a9f58a9e06c1)
(k 7 11 0x22ec11830313b14f478184d9e4918bbf446d3e638b73060627cc715b4893f171065393b45e6f037eac47e90f0c1224eb49a4648d2b58bf62e1ff253f58e15a8b8c153d0c2ecad53c6c5788b5b956618c153816e8baecdc7599e36a9d62fd26e48c6192653bfe560cf2bd8229d1f2b46c960729)))))))
(br 95
(br 140
(br 94
(k 7 9 0x30c2dd4f032366ac2c6a9463f5da13f1b236a31fa5bc0d4f312368193a46e1646dee4bcfd76a94554aabb44e9750628c8b0c39aa7522226286168b1da4ea8c53c0d3f0721228e161168dc1cfd6190723a94bf451b5606cf)
(br 129
(br 106
(k 7 9 0x41d3eab22c88cac999272908b28d122552b60c2c5689f528952949927e0e09f8da558227c933fc4aa944f94b3544aec35889116a12563a20c6b4f8a50e2991438da545294f50e6a895d844943251424e9f49913a50a2e56cf)
(br 82
(k 7 12 0x4ec9f1468906d2563acf20e7e89f10a478a14f98e4acae22304a1a0e30656719a8a12544a9c44aa249d8eccc0c728d12958ea6a4d6362553588c2c2b4bb18e4da562244495c942d66b23e4a6d11e958e8c123e6af7)
(br 136
(k 6 9 0x4cd3ebb11d928bb11d2c9d52a1434a8fa759ab041749f4d66650e161d49f539432569f13e995dbac4c922174759435d89927e5645928a1172489d66a50c23e66266871d12992a3a9acad2acf)
(k 7 11 0x4184895a5d9b47f9164a4ac49ab4bb4a899304182932deaa146c19aa24a2889aa8895bab44c91b3f423b05265ba54eb2919e3ac8912acf7e84953a53bad6e1bca7126379164d424cb74ad0d4ec1044ab54e29cbb33d2afd3a828ceb172539b4ea06d5cc2c36a9d0b4317667bf43ac8a33cbb15a9315a24d125b1c4db2514e55c8f19e44d0d26286a75b8eb7fa55331d))))
(br 99
(k 6 10 0x52bdc6aa22112a57ea66bb012b5d4c89576a96221314c94abb09328c9faed3252bb45d93551a25ab0b07f91f50e22995d83f5115ca7c559764fa643989f44a95daeb)
(br 79
(k 7 10 0x11110799cd49aa8c27488a3aa399933242a376892c7460937177bc4c889ee8d9210c15ccd5470b26a26a4aa8e163f435511608c7532226a92560a4e5642c9ac448bbf46a9da8891128cc13566b0799aec85a3a4ce221712960f339a888cac1733383cd5daeb)
(br 74
(k 7 12 0x8951c6d9e089b1bae3e2bca32661620f355da941d6163fd76d50d58584fe870b5dbb42949b7b8af3dca38593b20e871fa10eed262a5839cc28daa83c2d771725214aed7589b3551d1368fa9447d8275c44ed5d88d89360aec4c89976badfe2ad137b8992942bcf749b044fd4f22e671116b9995e112935db56172b)
(k 5 7 0x11141d2b1ef130ad518ad83c2c26b0713256912d599aec3f5da256ab10b959febb285ab21))))))
(br 131
(br 94
(br 92
(k 6 9 0x1050a399cd43ad06648eb4fa9ccf083578596429a9ec90a0dd609e4fccd1751c2c26e0625a98c4c96a630b51864a572d09b28e5a9ac7dd6ed)
(k 7 10 0x7f21676a8cb51da9a8c985a7c3f4f36788fbadda217333b464c8427eeb40ddb291e7099e8649d44f992a720622e9932546cf0ab22e06216c95184f9e495a644b546c975bb6629510e3d8fe40cc33390b20a9ab3c3fa167eca5224d476bf50b4f9214f46793a84cd5e6a1))
(br 129
(br 118
(k 7 9 0x12b326772d2773112a4e89b9589b64ca47e9361ac5ca629b649552864d8d749132608b538cc577171494f5435d84a96b3d95c444ed124c949544449335519e1b4813599e56445354f894a5efd256266769b0d298cd57626d351355189d9ad311f5368117626cfa14e9b136bb98a559325)
(br 103
(k 6 11 0xd54449684ac4464c96a27f10e22d3a28d92554f3266a1aed2b17651b24c62250925ea19259d884d5666bb13b92bcd2b14e49546c938cd46aa6a94992fd)
(k 7 11 0x205362556e571366b2124d49514281929fc22caaa04fe1ccab22d6e10941c9492972f33252b9accc64a22142a53266a1354fc467a1559a8ad5556e7526428e36359254db2652a70fd98899cb5214f5256a88ba672d2772564849543510b9968b59ed0e22354aaa4a993246a895495329b3f65207140cf428e525c8819ed0c4a5093252a1f452992891927192d544093352a844094a64cc66abb)))
(br 79
(k 7 12 0x3ac485e6bb1e64cdd6b720a5191720b2b22e28eabc6e43335d90515392bb49ea6682c85d6fd05d95951cc62e0a182a649eb242667b5d8b541546b990c2c284738d8298c9304c6950956a92560a2460a8488a4a5088fa1d82b95d90b3b476d4c6487318d2a20c6098d1223ec123d7333758eb46c1ec835cc2d4623e2e616eb11250933263174252a2668fc45722249b92aede735)
(br 74
(br 149
(k 6 11 0x9b1d61dafd5d894a64295d6ed44a0c4cc9a936ed5d86a9924ce6abb4498c3d95e75bcc2ad3a4a4eb53911325da4a438c447ebb452622a508ba2276d0ce27e936d50fa2633d5392576b257673)
(k 7 11 0x1aabb32442c8b899065d842c76bb79a642ede6b50c9518bb325d6898cf064cfe6abb79c944588b858753263622c73558ab1328316e4c9d45b93ac97584493aeb7988884f1fc8b96c2c494f66a8e335236fd5dccc1cd56444a52b426e361fe16c95188fa6c51c2de612d9da8c4a50ef30c94d512631aa64a5235471292aacd4fd998aacd46aa231f13729799cd7717))
(k 7 10 0x142569fc3f9da85abc56876d553523725649e6252ad2373185a8c1127f1aa9ba4844cb535388a5bce4abb156859861499aa8666236cf1fb331356a899356630b4892942d5a0fda4ccd762444459e5da646a8d2226d5948cf4c86926576a10fd948b719ec3828b50eb552aa42e8f054ca26428b)))))
(br 117
(k 6 12 0x2428284c9fc5bc943f84fc44c92dd1655cce069d17a4448ea529bade06a709b5c8b95e8c117b2f1419293388a7c4dcac4c89bab83fa86bf1d16e51b2606ed1113cd8e444a3bce430b)
(br 96
(k 6 9 0x4a933459e70b098d15ee3de160f3988ad27e4af7558559fc4fc9c474f33fc2d46266325db2742d171711d4151b498a73b55613392bdc568ed4a6aa46d922670595a4e4e2ac99a2d6f03)
(br 152
(br 123
(k 6 8 0x94a4e85b544cbcc4764a294aba6daa216932ac4754a9b79c5c2971d9291d32636474c95bc0c4748ea64a592855c2c9b6a857616932ade6c7)
(k 7 12 0x6382251e46d3232546116849fd5a5bc0e529310951a3646c9b20a4ca4ca5136c912f8e8c994ade06a722e95916425462a29b23a64a8c5463a4f8a364c941e52f8e844a2d92b781bb490a2e2ad8e1278ba8c2264e586668b1562aca33a92626caea2ea344b1daa31de70b))
(k 7 12 0x4150b2544155a24e49e16a36a87b9472d7982053661bde4b171927983de4a991eed53253635616c71114263e2dc84b54a3a57117690331c8f18f1f568ed049936f78b87ba560663d0c4f84db1c4d9570345dee45d0376a3c136f78b98f1f928c318e3fa4c3b4e210392bdcfeab12179c2c8198e7ba6d42a5))))))
(br 131
(br 92
(br 94
(br 118
(k 6 8 0x1311534b99e1fa3fa547557a6c4d6068d87d8591f2068dcc56ea3232244957e8a31fb034389125c7f2bc14d3ea38589119c46d1ea30ea829fce2ab)
(k 7 11 0x8bb4c2cb2d4d50569ccc5193651d1f45c9ac2451e8a3f60a4866b335590926455907471425185f55ccc4194625c8517d5641535424994dc7da6b10835794626a75698a3146d313e2f8389f4feab999655145bc15320f3559a61fd47358bc2c486ca7e8eb1e485abe8a28c4847175aae6a12eab28c9c93eeb82a9c9a95e1e6af4d87d042cd6128ba6da6cf))
(br 74
(br 118
(k 6 10 0x6796e9b16ea310346e6a237357ea4a9590e45d2b85aac9aac62632b43841a870312da19114954298cacf627d464b52545c1fe5a92cad32bb)
(k 7 11 0x42c79892cacf369b3c9285a8a73d225fa24a84a84f614d82bb0ea2dd3a26d9e2d5512743043d8a6f39ea341fea21064dc0c468fe4dcae7a991619aa8a9e93d22f4521335a19358f9d5771110396a4a13a5b9174d5461bc994dc7c45e5a28e6b0b6988d9214951769a6d9e0fa95c4448cce8d9a695a64519511d498a3e81d95332d2c20b5424f74347e233511a265366987b0d2a39ac9576c9))
(br 79
(br 154
(k 7 10 0x28ceb24a9591f7595b33c47ac6361471f29d0e909330533ea8e16ab2b61f54228582224a11f47b3064630476993318191f4c4b9ab67d0fa5351aec2be1611aa10a73116b1f0534687b14e167d5d9092d43d88d5d9f59ef3)
(br 130
(k 6 8 0x2eddafd42c8599e4cd765915924aed7e8bb4d93185c5c3b5367e88f9da9b3f62f491464cd764945bccdd64cde613b5913199ade1721)
(k 7 11 0x4b41d65a45e3251d0b90d1481c9409990aee7a3ac28efd3eacabb92b2429e4226c90c2d6a968cf29d3319e5dc5ca394e5d99e8f8b585c868a2ac9d29c81b3c48d033cd1a3cd36bb92c442ec5da1ccf45c45d1f889d68a2171122691a168bcc56a2aceb28e91aec5d9362dc9b88c0c4d881a1d5648d315dc5e4aed)))
(br 54
(k 7 11 0xa30feab0ad3fa6c4cd2510623cea2ad5b3d8889b08fa393d51e1eab9a992a71112d67a2665ac468a27aa8c464a0fa5a8c953d0c64cc458a866abb0c94d6363d97628a4ae4b1111a2c54247cd556cf0b59ea8a1764ad56fd9a8ab03e9cd572b0993893143aee4aed)
(k 7 12 0x2434724359085968bb33e4ac91621d7334943a9472c95b3d5383ed14b287daf87da7c94b55d850aec90aad9f1103f94787aacc953825f0953e8e9ed0c0ab4f46a845a993315d8a1942bb07146aad9f35032cb45dc468a08da4c447ecc56a262c933cab14f97abe9daee4a256ab29e2368727433e3671a18455088d21cc998aee6aed)))))
(br 129
(br 148
(k 7 11 0x4cc7f16e518fe8b24a811093fa669527a06b618ab2de6745a488b1ac9b0feab09b3fb4c47ade4ab128a2553259450eca5acf545554ea26c1fda6953f592a7123438a720c91c948a29c6a97c4450e7f36843a4ab113628b114393a1627f3f4b5459d4b193a4396ed5a483a97c84a0c2dcbeb51fa4d96f2540888a46d5222992044cd0f4eadd2abb)
(k 7 10 0x149b2adcc908b2ad6ed51324668a425190b23692a999e992a7119a28a3d265a08f45ade4a49469d2484a3213a43c946994e75a4c44526220b28b5b87f69b567ab113b928995245b82cade922466ba8c95090b79da8e91c65aa4cd194b40fea1a8c943c84a916d58c8b58494529f252d4954ccf622bb))
(br 139
(br 93
(k 7 9 0x1191aa711aa52a9c52a2248e53251aa13c7f588f30ff3352d2457887212889aa713f8af246699fd362227109e1c4ff49494ee811234c92588931465514454a2229198c96a4a98a52f30fe5287740b4daa95)
(k 7 12 0x20a7f1ab193f445b0c6aa0a2ac4dd13aa83fc446acb505a4a2d622c4a52554ed30275367ea2d8622c8f1027f55830d165589d4d95c45956274c94d9fc9b992408954953a6b155588c94aa9da7291024b9463cdd63ac274beab162378fe9b06b24a9b64a55a71f1e607f94bcd562c440ca505325462ac4a4d6a319298a322ae5295102528fe37a2da70b))
(k 5 8 0x222829e70b0fe7ea16ab1aa6483c93264cf6222ecd317669cce52444c91a62ecd36aca64a95))))
(br 99
(k 6 9 0x12b0b192a3af721616e79c2d2e930c944882d6d235893123a8925a849de16a311d325122644ca8cb744616494495325bc74bd0eb117ba6c88a5a82a3e3cc2663e4fa6e16eb)
(br 94
(k 6 9 0x2acd321669a8c8593a4652d76adc82bcc27d6e087a1546b753881adc8da8ddb310f75b8af798b127aa73b44fc2d4645d2f0d6b769c8c69a5a0deb142ca72dc5bbb60aeb)
(br 129
(k 7 10 0x5ba645bc75053248e992f713e2252547a5e0a3449372f27d6eed11110a0db3d3ac75055384fa2325046c955624a8f69c75ee09f3dadc23e4a2353e1ee4fc94eeab76b04445054f8b7589054454e4444fc9427d3643d2f3b8afa7d0f47adddaeb)
(k 7 11 0x132889e70b132305266984bbb5572b216768c9698ed55c5c23af73b50b4d9d642de61198ebdc4452e23582ed2227993360c2d562469b1da85aae2e1d699216a3216f32164d92642de642ca775ade429f))))))))))
(br 132
(br 119
(br 80
(br 138
(br 121
(br 99
(k 6 9 0x14110ba0d541767da1747ac94f51e532508b3eccb2ee9e21ca3c2d122247f196414e24ca4c9fa9eada1d7f3124e8d858d050515b353888dcd50f49)
(k 7 11 0x5041fe82a3c9c5a8d332cff2f23a2f6833304ceb2bd92a74aa8a58c12feaf3517a58d06629285e8389748158927411ae34a731d15e28c5d5d9824d8c15f88156cd6931b040ccd47aa94b18258840a8c931fd7e45133ad8b12fe968729e56d619f8bfa5c2e6211a95133a7a8e9f8cf0bb2aa8c8da5a064b29))
(br 141
(br 81
(k 7 12 0x2bc97929ad9358cac4679368caf419f594a48ccd562ad0cf9aa52262ed296aaca4aa8bd2aaa4a06c74120840a6c4e51a4d512409ac264b1af4fa44902671ec5e97e73afaec768a499f3515e5dca51a19e8121c4d54945d1e6358b5c19e2b52737aa9170d2930d2bd33c9ba66931d)
(k 7 11 0x971cc930e62b526cb04cd263a23c4d9a699126cb4f8bd08f5eb2dae2c4cf19e94a4d5a6d1ae8e8ad498736587b474d70f649ab5a60991ed1b5b0c63ece7630c61129939d4c2bcc67d88d0e69935d7d773323a6797634d172f469b3d1e21c2244baeec2bd658a4c749f1164993639aed3219f1d56ad433c99498938e849d4c26d2749a657622c2ed325898d5ac7))
(br 101
(k 7 12 0xd75ea3ca0a6aff4a4266729b85ed053593bec264bd23ac79bc2c16b3287349ce60a8e88b1fc871ae73a08d71328297b191321af414757b61478ed15a49c14b123a9caf53a2729311d938e69923a9caf456a1d8e3b4bd126a94d65333)
(br 131
(k 6 10 0x15a7b2524a4cf41a2c76a6a27653131354752945935475294dc0c26a7fa8cb5a59130cf4a517334192956a3ad305ea6aff081aaca666bb)
(br 146
(k 6 9 0x2f5f6ff1470b17669a0619e4ccce17590a35d84da96ad35cbb818d71369d8989b99c569767b15599a6e2ecada5a8e1729)
(br 96
(k 6 10 0x97b4c5d85da34cf3ecf630cfb4788ca2cbb97ccc5f99e15e819ec56a2d875715a0d2ad35cf65d8569af032531342eae0ad99b0c4666a8d26485af672a3)
(k 7 11 0x1ee66d326a948458f69d82c4c6397667c2c8ea0afb0a4bfd761ac7b23e7fd2da64747fccc5260b377d852ea7054d40cf4b4eca62605d95a812a653550fe63cc42b6c78297b1985a8c8193989818f052f673138c9035d8c31065fa328b2069b2068caed322ed03135639054a6c313137a0a6a94b4d5b2f)))))))
(br 118
(br 101
(k 7 10 0x4cd2712746e8249e0a49d1b9a8b914a32b06aa9f11749e9225e3222e93ae52910a4dc6e624ce0ebb16a525194b8b908f42ac449e0a4aaf40db1b4d93746c99a376144ad662d716a126b94b84ee4e69cdcff1371b52a0f1d)
(br 141
(k 7 12 0x5d96a60d0467983351922d433c995aa8c15c995aa6dae2ca4157c3f4b52ba66af9dc5196a9b41d773113f12a2ed4b41ae88f28c859ac644fd0757898bf417502a35d8d30c998a52bb6084b899d8ca383aed2a2bcc111941c7799aed4a28c9899e8f176679dc1b6629b1464c5355dc1d6b55)
(k 7 9 0x40c5ab4c4869298a32bb19e40e3a44dae19f4946467c0d76a3262aa9460cac943d8629535555a64c45ca53435db045194a3fd293d982988c922c949ec8c8eebb61826c6552d2429677191294da773169bf48794619294d5416b3b459371d81899c650f4758604ad553599c651d26aaaca57707)))
(br 148
(br 146
(br 103
(k 7 9 0x1270334c40d164dc93699b43d9a64589325e4d60e835dccc819a63250b5d9fc4cd762ec89b5c5fbcc1ed02ada589a97e4513355d02ad858569af5352d3f8da8c42d46798a326d5a53c5693d7626c4daec4da8d7ac7)
(k 7 13 0xbf2b4d71ae64c0c24c5f93340ec2c93daec1768981b0c19240abcc324c5a56164aecf6f304d99685c3cd73257a35c85d3c879e68958849c2cc95d88da4c26616bb1763fb257f310af30cbf12a2fc8abb4685dbfd3230c87b2c22aed7a34c53b0c3f8bd97aed92c107b578f334cc345856a8cd38d85797e81146bd1a6b10bd89a06699fd362f4438feb1658452669d0fe97b257707))
(br 170
(k 7 10 0x1211a4ca8db3c4a93750e4307067bcd0a33e721a6c9192cf568618d332d625dce43f8691967f1b562ad838bb19e53976c960cd428e165d9e6658bb2669332e6242d1314b9ba2699bcd9e40c1ec8b67bcc56b0ccb2ed8305)
(k 7 11 0x10a7b5d9dcbfa19833521665890d0d7625cc133de70512e83921679074a8957e8931e73f176c11e6cf11267ab60b6110e46cf310f658bb79d3c35e36799fa9b19233d6d22655e367b79afc64a1e5dc1e6a43c85996d729685aec33c93548abdb5029abce0b31)))
(br 88
(br 146
(k 7 11 0x9b9acdd1b31c818ad7d8ad6194779cfc97a0a42e6a31c56b0cbb3ce7e892366589b34ccb1febb9d8699973342d0e30cbb17663b2e0a1fd1b28ec734de6a51fe978cb2ec65a1c65976bd9a8c322c4f8c3649e66b236bb0fe3cd0ecbac845b0cd32ee8f07041ccd7634c85a8c20546bba988b099d65e63ccad85a8c4db4e6e0ad9dd645d9a635d47358d88b216a3186a7844a8cca5eaed8ecf)
(br 130
(k 7 11 0x3f4f3232cb0cb3cc85a2679a5eaa15b1fa48a332c99aee335b10b3ceaa47e92217393f6333f0d75187eaec22546a9b2d02112c332d1e14679aed720fb42d47391f6fd29ef332d8f31031e330b44d4610263aeca4ab65e22731485e6cf)
(k 7 13 0x15523e90d94aa96a52d04569fa34e0e3f5079d8fd41d7a1ae5d9fa8d9dc890cb46d0e1471b8bab42ee5e65a371906b699862f5762f48765c1e662b451c6c45c875291b98b2e162ecd331c8ca8c9c9ae31d762ecd356cbc818b9698b95dc1c4cd762b5a62ecadab4338c6d751c6d9f35)))
(br 78
(br 130
(k 7 10 0x81519776111d7993318e87a669365a5c5d9864cd0b3d8c3569612672579cfc6191faf84697b1f42d060c3acc940872eab5875599b044d46b97656d265e2330b3ec6387b51c4e721464dc4d0326663bed0b14630e66bb9288ea27552423d9335ec95e6cf)
(br 154
(k 7 11 0x2f47b3cc9d9e66497ac11e65ec1c8c95a24a8d2f5122b4f315a5eb2d2e45c6187b799768d092aecc33db245d9962eccb92af60e30c7f8f6bb18629c3b9ed76c907361996465255daf5833311232c5697af34b88caf5830b27242c8caed82292bb8d9e6aa8c12fc278f6bb9288384f1ee4abb236ad408bb0fe22cbb17663998ad63ce5924643f98e51c957acf)
(k 7 9 0x79aec5f98618d76c11864ccf35dc1c818fe4598e31c60926418f7335db3c28cc9608bb8387f1e6c72eca3678a3a66bb0c32eccb99c1c619764cc7f26de6cfacaf415af3aaa4a1025ec951232cf34ba0e022e6e5d7986f32493216375512640cbb6487b0c7479466f5ec959f1d)))
(br 68
(br 130
(k 6 10 0x51c2c4c95a12598ccd4685aec2c66bcc63e49616cb23e3eccb99a3c12640a8d963ec518c145bcd9e4cd03182af13140a8e173724a32e3e13f51c65251467e92599d249293fa4c8576ff)
(br 154
(k 7 12 0xfb92bfc235471b18e485fe3fcc724a8122e8d91b8cd8c31c633ce4b2199aec8ca4a9b8bb2f456a9425c8b2ee665a946518d8bd63898c6d392b45691b519e65dc9502cf13946e3223465a9487236f318e40b3c6399660af64b0b)
(k 7 9 0x7d8a58d8bd295215dd047f90f43879b1e1647d0f27699bcc34d9e485e74715a79c2c438f39baf6b32508f89967d256a264f333d191322c6cb8f90318ef31e649c6d9f495293333c3ed1b67cdc5e8abc6cc767c2e4b1d)))
(br 48
(br 103
(k 7 10 0x266bb31c8d8f363af42433b8d91e2f58ec913731d4a52452cdde64dd3b8389bd5452d26362671b0a35eb1e4b1d1464cd1e5c8a32b43288ba795af363c1434d82649722ec5da94bd2ca4fb263655cbd2b58f35)
(br 133
(k 6 8 0x11948479cc48c8aac6ccb3cd4b1d0a54c5e62955a2371960cd40febf1e6af21e7faec79996c75291b3fd8325)
(k 7 10 0x30460c6464c1c5e93264ae47ea0e8e86b992fb92bfc5289f35e6a49483b4d928ec6c6191b69882b0546414325fa6595aa549c7c64899c95fe4d5654c63632464c95051197fa3735608266ff64c951d1ff35838fd126458f63b9192fd071dce73320e525414d5fa41d1f90897a374917f2541e66ff15a22d326586579b1d4abb)))
(br 178
(k 7 11 0x34cfb649948dafc5e9930718641526295371f24246e6a8e85c98f059885791b5f98ea5146c192c2c586369885e9944c57a9b4b8a1a62cb46cf31965e93279c954a14a5e9926524abf6082f64b332e51b83aec2ed4683828c5e9fe4a8ed851e3cc8387b79aec8eb4d722272f1472511d10e458ff2532bcd8e1a73b17a5fa0f350f642c7636cf)
(k 7 11 0x295050c18290727d1d528c328d7a4d47d8ff25648fb46e3ea714a0c779a963a1962f5e7319a8a54c4c182c2c4ce366397a183256489541c3cd8ea58e8a541c83cc66a29440cc4c182aec5e86722c7f31d4a11ea50d364a163a4652546ca7bcd0708540c866a2b45fbcc3ed5a4da3c79ae42ed46568ad79b1e0acf)))))))))
(br 92
(br 96
(br 118
(k 6 9 0x43c5b9d41ee0a414ca81a3620a6b20a6585a7c23ea349c51c6c45cea102a31fe0a1fc89274759accd3ecb0359052675532a053e16d054c84c4ca35a7d1abb)
(br 130
(k 7 12 0x5fc2c4cd2ecf099132409ac7b899e62dd1f7d844adc1ad02af06b408b29985a8c538a767b4c2249d99844c7c51c2d32cb0634ccaf468999e6a1a3498a868fa24224bf99933a1a3e814f84a68698afc484d7190a198e425b51f09b3140a2532bb)
(k 7 11 0x1d451a5428ceb0b0ea225612fd473fd2abb1a61473ab4d4e0b71bd467585846ceb2106b3aa0419c9fb1a55773d17642cbb4a9fa2645da345d9465b9d67a27b0b32cd323629da665b5c5bbcc7f92a28d02bbb2853b4ccb2eeab290a31463fb2c1d4f3b68751567a15424333299d6aabb13ecf408579333cca1a66231acff4faed1b35)))
(br 152
(br 130
(br 76
(k 7 11 0x1170b7131a71f0f399a161e765a3c841fd363ccfb42d4621e7f13e6ba8d966987f27c979e6bf5da0443d9626da6bd2167d90b799a6216891ae933b59606718c5b40a25195da5c538810bfa3c857628ef38590344dda7b)
(k 7 11 0xd31f6b710f4d93e4bb2c4d99ef310f5d9da34e3e34cf367d24205760a385a7c85c3c14f3da4e161edf7395b84b94e3d8a4a2546bb7e853d2624d130f089102909dd26bb1da0bf40aecf63f53944a7d961c4bf13e51a2467844a8c9f5dc9c518a7a4ccf54ca5e733))
(br 154
(k 7 10 0x3cc1d4ed2c596799b4879762ece30711b518a3192d3236bb8388dc2c40aec4990b51ac59655c5dc3c679769f0a2a379dd42ec588d7539b63642c40aecb16585f92f0b2eccf28de633c64aee0e851f61264fac4ed65829d1b1b5d85dc6da611abb33de6fd)
(br 118
(k 6 9 0x192993f4324bb4cd94859fa25cc718e9b2ec4a87536a8e36264264a3369d5975523646d36519071472714628ebe839331b5d85d8a34bd0b6ba6596b5)
(k 7 12 0x46ca334ccb3cd0b0d32ee762ed1b97ac43a8659b50a43cd73cd7a35cbb0f385976950bb4a8f628ccb369d48592620576b54cd042167f28cb7146932ed2a2ec36946f31a6659e70f42ca48d91b4d8932c4cf7991b2ca99c1c4d92af35d849936852548da0eb569b2412f0b2ed960b765c2ccf5e90764cb42ee52fd))))
(br 103
(br 88
(k 5 9 0x1e69723625d1b41c4b93e5399a062ab3d79aec2154e242205fabb1358d9e66b4b8f347d36d3)
(k 7 12 0x2268dbb4a4c14525762a547325a6266452a5271d10726f1b9a9079691b11b4dc1e5209b2d6727e8699e449ad55b3541692099c1652f326b1baa823f2f9685d9a7652d67ac905acf636ed24e96c142367ea6d0a3cc49936ad82ca6c2811f68e8c923a998d8bb8389313214d3f3304d6aaa7ccd26fb1364cb4dfa554aa8d79eb244d9494f5271d4d49b881a4c15e721))
(br 131
(k 7 10 0x53a52768a72c45abb636a3103768ed26ab147a6c1473558b4c13f355891b13f3376b2c3b65a94a6a4a5359092913f3509f9aac451eca94a6b213e84c9931d26a237351fb29b6ac28116d9aac42d63a9ac8686bb)
(br 159
(br 93
(k 7 10 0x44a049aac4409620814cc2d47391ae48686464589054cc85f72f1498ea6a1625328c93242638b1518c95a98c4f56a994b9652873526a768c76489990d54f71b25250e3a2434982a6a24264a6b4323a25429a6643553d9295854924e8e89d909635524258cf52ef3)
(br 121
(k 5 8 0x1f63dc84b0a7a26d1b49ca42c3054f6528e96117e4dd553d90c2c146d79e897aa894a5e0ab1)
(k 7 12 0xb711b8fbec8dc0c2d63611d2424bd55331b08fa7b65243553a91d4a5214e49782ade1613382ab51b20a58bf5f6930513d8992f45ea6a127558eccd1f4a4a0893aa89921daeed0d79a9352829aa5eaab18d87535d1f0ea415aeb17d91d20a94962ad26a56a3a0a2369d499aac6c23a75414993892d3b53d58555409194155558ce616a3)))
(br 75
(br 173
(br 88
(k 6 8 0x102a33cc2ecf323c8db5e7a8505dcbe8294849c4c7dc6673051ae44d199c92744d2f1465dd0d5a7e8408e2a33f41e4c643ab41ae6b698635da163735)
(k 7 10 0x1610ed3e9133917a2a52676b2c5d88949bcc991922eccb768659db498282ed6a990b59eb2424e3665bb682710a32c31f4491d45d1b2831f0fa3cdae195972949846daea3146266d749b2dda11276a0b4950c27a99978a1c3d1f65a3679d049491b6b9f64a5058fd857681))
(k 7 13 0x253431db6117a4ccf482a6a0b55db267a32cf3859c410f5562e94a3acb112f3858a7ac226b4344cccaaac3291fa35d9679cf5763f4cb76a04659e61aefb20a233054caec4745dc1532cb14344ac29ebce662ec9e8932ee86f310220b434cb2e5213f051438295720b434cb2c9e93da1bce17210f334cbb9e92726689cbd1917679a17214a60a1f650d772f3f66ab1))
(br 88
(k 6 8 0x12746e7b6528228e724bc23e8796d4733a4c144d849c6d7611b53ab4fd6985d98e9323699a7d960878d8878c91349e0a5b24e8d9fa1f7199c9454735)
(br 160
(k 7 12 0x1058590b9c9353b636a326a43d3382b2c4e66a82bcc8e9da5a8d382835d46ed4a939255350675d96308756ccd5743d470506756ad502931e626c9f65af423e85a7a813a86b35c2ee5f2d4752a1af1b23e28e172d11f5dc756a28cbb10b47d4658d768121e69af60a99)
(k 6 9 0x26451bb469c1410ba1a36ad9a92946e7241428d96eda48cb23aa323a96a5424d9624d76236cb76ad415a4c89365c7d7649ca4c7d2951c16c281)))))))))
(br 86
(br 88
(br 154
(br 99
(k 6 11 0x8f11e8da2c50d554cccf8d9337d83ec644bd544785a8caaa2633df6c319e528a3449434baec22d4acb)
(br 71
(k 5 9 0x828adc6d828a91b3ed2ea326c4d90309f8cc6d46cf094ccd1628df6c3)
(br 78
(k 6 8 0x35c4cd961e5770718646c3bccc85a66836583ea0d76c11ae97136619335d85b35c8591c85a0d46cf)
(k 7 11 0x30cd324a83aeccb15533d0551851b045db3dae1fcbb7d8fb32cc340c455f685a8c8bb4e6e10334dae9b20aa394a0424c8765841eaa3cb2c1d6b68ab4c4d946cf3e93310f1533df611556da69f26c4cd7669a5c10ec1ada2a4659e5552ea36bc6c5189da2da6618930fe7ea2d761a69f24c8aa5246d5785a8d96ff))))
(br 130
(k 7 11 0x6d19e36ce442d472043ee66ff6086d2059f251434954a34c99b2cbb6089b2ed294e59e14737141518a334ccba9a528118625c8b28df665bfc5191665b1cdb5524a0bba3cbd9e22492a8647a9497176cf99828d165d9e665cce2a16c9b112bb14a8ab2e3f49)
(br 146
(k 6 10 0x61b04a51a64db3c3cd02368196168717669ced821e67d1e68f8388c992204ca5d6788f065519a73746c32d0e45b1d4b591826786197665c1cc11464db3c89408db29)
(k 7 12 0xa5139504eb552822065218267a048c9414a4ea6daa80caa334e6e3ed1e1468f8dd6447d179b91f7f88f8dd054b3d05d9a6859f681a990b63919267498d8cb24ef31964991625cbb22e661f54663c6c528c1296aa30cf309f23d471ba4a049b90b18651beccb7f91f3ec65d56364648d99679d558e6da0a5315))))
(br 96
(br 100
(k 6 9 0x20c3ecea8b03ee668b5f8479ecfb09c8bb5599a2d869d08dcf52540d160b74b3ed8608b3aca447c6da6a710646c408818da7c3da3da6cf)
(br 82
(k 6 8 0x7991e8b3ec419161d54628d970b1a645a9c7d98611f1b51b3c41a9e6584b916cb8d885a6a75415febb)
(k 7 11 0x116d732c65b0c799a63f987150b26bc2cbb15b2ee5a2ec619a65197675aab3c3fec24d4ff4e47fa6acbaa850ca5d548e9d2eccb11e891764786551b3d032921634d1e34ccb7f8f31fe4ce6acb4e92915545bfc4e4ea44a3c2c822e6641d555220ca191e1bcb3339aa758628d291252c83fb0d522ee6a9d1a67da3d9e32c89c546994165c7c28e4b0b1a644c9b90344dae7b42d465db3d0305)))
(br 64
(br 176
(k 7 11 0x216c94a45da170523a9291d5a90b16abb1a65dd6e0a8923e7d8f609326ca36baa65240d0b46cf30fb799327b1ae8f9f629efb968f346cfb5aa263a3ec2c91e2bcc77d9ee0b1507f8a845b1c7f85845a663fbec41c7d76a508fcb469cf4499372564a0a0cb5509b64c951541652cf)
(k 7 11 0x11b29f252ed0b4a5072944b4b592a248988b1a67f2ee0e4753579a360a599b1d291378ea531b17707aaa4b1511744e0a2373523729aa83ed1b49936c992b3c2ed4a47cfb1e62ec938dd55498a8528cb82c7d1512a2ed6a528ff3cc2eeef1b8acf51341))
(br 56
(k 7 12 0x3ce2a9305aade2a45449c6c4492e24e2affa09d4cf065d54b78a91f455fe63c146383d8f24b8793f96aff12e67a2a9d8e89d31e0a4f45d96a2ec9334d4f152168f87da3ea59e86d1f51f0fe36bee2aff1761f68fcb51249c7d1771f07f2eeaafb8ab1e829913d116ff538639ec3aa7a9718ea58584d9271b31d9ec9)
(k 6 9 0x24e0b3f08f31c698286bca51b0a365bfcc73ac543d8a4c15122ed1f42d4a3fc4cdf68fc6c24e361e6af2da3c9b87b85b1e2a992aa23d1b47c8dc2d4ac9)))))
(br 74
(br 96
(br 93
(br 148
(k 5 9 0x13a81236b732416e42cce5fa8c1cc8aaf468a764c949a88397e8d195024555522a8d5b99331)
(k 7 11 0xfd4542f4c95063e8b8831472d3265f3d26a6487dabc32c2cc95ec941ad3e0b7accf45b92d40c948ccd57a4d44d6867992fa9ac33d13e2673b318999cd7b2564a749e8738c93d5e89ea049eadc8aa7aa5a08811cc35d2514b5546666779a8928b1cce7b650d69f09f999cd931b22a234a39a88113396dc49983fcec359f733b2b2446cd64aff))
(br 83
(k 6 8 0x2dd550b78d9fe43cd794a644fa1ea511b8790f61af41ff339293d8d9254a60624b033ed864953d25f2946da6c9)
(k 7 11 0x27cb705b9d652a319646de62dc9f1e67dabe662048ca648d91b6b8d651cd71ae528d51929106c313ed317acb3ec52d46f33fc545787fadd162fc45adc5b95f3d7989f65894cf4bf12946932890ca2c7414dca0c6d299e8a3c55358c9d5470b03aade5209f3cd46b730c28dfe9ab2d7a2fc27b3345adc9e88b5bb0d929d)))
(br 100
(br 131
(k 6 8 0xc318623da6a707361bb446d2527a71b084ea8f25266799638d96146d29a1cf64216aed21e99ca662bb)
(k 7 12 0x49c6cf32dc928bb8d8bb79885a373d1215dc956e7b17611b9eaed6e16abb79a5c11b9ea66421873d27a79aece2a5236236b794849c6c09322ecaa563bcc8d89b63836ca426ecac749ade16494b7073619a68f039ca64a116b71c4999ec6d4e2532525263adc5854a94bcc4a45acf6c31b5d863adc27d764f49b5b8975ac6ddb31))
(br 76
(br 152
(br 118
(k 6 7 0x6397e23cc75ba0c6999685a369f11328d1b5b8cb1131b5ab5c25f159483ca94939ed8e07baa9443d93e39a349dad636bb)
(k 7 12 0x31d7747063c95130b0b751e171518e51e2a46d4e4bd1b31d7625abb46c1cc7b5db1e17650cb4491e07565aecf3638cb14e8f0a52de1649851add4e2d5771b9e8bb7e8c72ec5db2c5b851cfd6349c735dc6c2ecb78d8a92dd8ef38ad045d8c32fcbb498bf2a4a72ee8e3ccbb1e665cdc31e4a2ecf38ac2d6f29))
(br 140
(k 6 9 0x4541338a8f6c75dbb47f91f1d18e4fddb210fb46d1f42c8daed4a9f865a0c9f12f6391f8daee2b41)
(br 146
(k 6 10 0x11514abb2269da668592d5da8642ca1a8ebb7da2427cf38a9262f4a5859760f2bb20f1d38d842ed8f21)
(k 7 11 0x2ec5dbb441ce67f85ac1d1f1d0c35296e41c839ac3cd125b57849d5479cb5464b48ad9c8aa0f55155288f26b22a9fc7cd75d9151ae8911d8a86b83aed6a810fb35e362d47d8d6af236bb409fe1968dc7485a0c8dc3c8f9fe8daed4a2ec4193e5db2cf31f64f8af2dde65dc6e2b410ff46eee3cc8ec6e7e236bb4a60f21))))
(k 6 10 0x83893798f345430cc78a9d56f291e6a50b741e8e6bbb43ce169ea2a4fd07236658d2930eab72823cd1f42ec2a58e8b70a35bc6c4758707769c452a3a11b3194839b0ddafd))))
(br 68
(br 146
(br 88
(k 7 12 0x42cfb1f6ff23685c3c69a7c8793e2ec51995054087da0c9f3ce6e34d0f2169f0659da16bb3ce3630cd320d0f10232aecf394a6c4146599a1634c7fa8cc7236519264a63e8599c32a3282a7e7242c85c6c32ca4a9bfc5194ac75d8a5ca61e564456b2c74a5e6cb)
(br 96
(k 6 8 0x5da3446cd45d8cb2ed320ff5393abb9782053a51dfebb7dc144d469bfd3e30c0e70b16c7da869d1eaed4ebd)
(k 7 12 0x3cd052371d10b4ce3a1e759968bb828f32ed6a13342d6e5d9543ccbb99a943ccbb1f74752cb46797685ad6e28125e4391b28ec78584094763c2ee22dc5d8f342cbb5ba36522dcbb17a659865b94e8f10b5b8f35f9470a5a9c2d768182cc48793342de631e8e21e799334ed4b50d472c33f5da74a3bfe0b21)))
(br 152
(br 130
(br 71
(k 5 8 0x40ca34e469a7d0f0c1819a6455f6d716e58bcc7d9e649dda43e528f869a7d0f3ce66cb)
(k 7 10 0xa33f44c8bb608bb51b5c998931769ccce4e3f427cd7a5d863ecb1f665927798b7818859e6bf1157db5c85b2d462946196e992069b0f3a59f665a16a339858bcc589863cd0b5fa8ccb370aba6da63f61e14351b0485addae0b651cbc99bf57649d0b162304b151b5cabc3d9607740a642fd022fd82a30c13f502b11fa60aa5e729))
(br 154
(k 6 8 0x21ecb21687b1c28cc75d89328cd3878d322ea1a8daf1b1f643d9646da6fd23669865d4c69a3c5dc6d3e2c5192364a45d93f1b5fa35464a42c5462c5a65dc6d4ec1)
(br 118
(k 6 9 0x1074c9831518f65065ac4a72168da8e2a42cc317ad30cecb5ace42fd0240c60b4d1e17b41294a0c56369f11b2371558845c998da8c26636d314645d0b4cb2d6ad7)
(br 138
(k 7 10 0x2372f18e51e162a62ecf363a372f18e8dc2ecabd20661875136bd1a6d72ee5e0bd6ba3cc7658b7264c128c5293226d025eaec34ca3549332d57ad78d827d7a146d75895f0e3575bc6c1467d2dd32c779d044ca0e608812f5762c4a332c42ccb54adc32d520ca8151b05ae0cabf26451d4b30502b116e468b72e8652968d60aa5e729)
(k 7 12 0x47c2d57a40e275310b998a542e1e216995a8b543d3b58c6c32d6a2f49f43cd73cd1e2c443d6ebd1622f5763ccd72bb0f5b9d4216d74c865936d72ed7ab51762ba5ea661ea58dd04518c187843d4e5d96e992c429cb787af50b290c75b8cb5a85da1e63b2d4a11f651763ccfe87a945b90b65ad4798a565b1d7b2d2361771b5aa52fd)))))
(br 140
(br 96
(k 6 8 0x11b10ea926699a08bb46c16c7399d057b151465d865a7c35d76a75e8d73fc46d46619968f58cd434cfba389a8fba0bfd760a37fbec8994699a3e7240cfb42daf05)
(k 7 11 0x4144754aa90bb2f54a23e8f3fe0a32c6d2f62a3fc8f23647d967ea944f8bd6b9052f6731554d04768fb7ea6a2ec5d9f6fd32e0b21146658ed294147419cc553522ad78d897a3651bec9a8bb13ea38f8bb7db2c8d99651b5dfe0ff518cb33ce4659469f19632cac99f1b51b5c65a6b0f47852cd43ec659cc558eb1))
(br 96
(k 7 12 0x32e3e8f13b5891a176fb21f1f2dc5793e16c65518a93796ed7a0c6c29ca36b86597651b5d024850b5bca428e5bd05322ca65588a713a4f8bb539bcb75e887a9c32d1e9f76a1406351c6d1a2357a1d4a90751471b6ba04699e65d8a723cd7268eabda0c54589370a32ee374321e4fa3c1d465a3c8bc6d6229d7ad7a08f32ec27da61a679d2c89d6c9999e35c6d4628c9d5db5d1b35)
(br 88
(br 107
(k 6 12 0x3cccb23d29051cd6b65062b1b0f328e367f856ccf8da2e7fa8c136bdadb2c56636f35ace415c8f3fd6a991fe25f6550467cd63685)
(k 7 11 0x3ec9c8d342e1f292167dbfc4f95b28cd387c6c839fa3f5393ce6e1ad1f4d65241c2ee7e5662b1f13f4bd7679bee3640d3927c8dc3c56e36f347a6c799fe47d1bbb92721e27c49aed0fa18bb7dc6ca195242a6b29ad9214a44fc6c4d56a329f60e46c4ca72ff13e79a3e2acb))
(br 144
(k 6 9 0x11b7694a711ae659f6fd093948fb35e3641c7dc6cd73a828c7541528f335c8e833eaf1d505af1b0fb2eccb6bbfd6a99)
(k 7 10 0x115294398f347ad42d5da19ea51d63aa91520514cc762a2ecf31e7593b41f6514cc754a0a332daeed176799f66b96956d0765c756a8114a3a9ae1967523643d96a5389fa2045ea1446cbb216d7adad493a3e146cb46e3a23e47c6e1e3fc40c6d76a51761b4bd6589f24e8faee36102b52f51b79c553341)))))))
(br 140
(br 88
(br 50
(k 7 11 0xc10cf8da8c518930ea21daea38da9c27aa3a17254e485cdc35cba22aed9cc6d469b15e40cb630e1e6389b3ec3b6724fc6d468f27a4ed33aa90b9284ea0c51a1c5188ba8e668f60843cce0e26663a0c2a54663a3c26749518da63a1e2acb)
(k 7 11 0x1529ace4932067dbfc9c867a2aa341d394ea6c4d90b7f89b8db5c2a5352e9712a53533c454cf4dc4cc30a36099efb9ca3ca0887a967a294edaa8ff31e0a12651bfc9d2662a5468f106c78a89311b49946ff0ee9d11b51a6687a3c52b1e6acb0af7d8a31464d5a70f116c927e3628d037f9390a38399e8f08a99ea39ca753611e3fc43c6d471517626b1b51b3c699765053551b05ae7d))
(br 96
(k 7 12 0x8332c5f8a347b3c4c9962657e1f5febb0d3ad8d39d8a52f50507399b25f622afb1470b40dfe0b79e9d45dc548aaf4504ea92b2469a95358da9c4eeaa00b3339db2d4b551762eccb9da172521715ac82fd7665a9429d767d9a8c328cbf32c5bb5c3ecc3266cbaa8cbaca0c999464cd762eca36b8a32ed33659960a9d)
(br 100
(k 6 9 0xcf7e842aee0e9b2364ea9c98a3c14efb2ec4cd7707908ed4d6627d15e4d54e495325482fe3647cccfd31c7ea3698cf54a71)
(k 7 11 0x14e5dc545397e45505216ed5b8c75dcc413f5dbfcc712e9d82c84176ed2ca4233e4a0cb5bbb46b92e9d828504eaaf0ea25c8b4198e36adc3fe8263aee2a30c9b09d41afc25e9d4198ebb13a4ce3a8783dd54c75db2d4a711418a9398288f1152e8a79ca8c29ccf7d986fd11549b2cca0eb15474146b731e2aed0bf31d3643c4993b1d65a947e8a79c8858c78aa4c9d65c14e2a9))))
(br 146
(br 56
(k 7 11 0x10b2174743c67a2a45536f30c74daec1fd332d50716acfb0c74858ff538a54ec1453846932a7838a76782eccf9acc41febf18f475d8c767dc54ac91765388d0b730d4e5fc153a20cbb3246489d33d76bf52b047d8c98d86d22cc97f824e1633d774f6b879c550733c4551e40d4c859e642d158197169cdc858cf9ac6d36b1)
(br 96
(k 6 8 0xcb2526597ebb17e658c94d5769d0ffb28bb5e8bb2c4bd33e6a08d5dafe52a30655897a0bb4e965352f592a7)
(k 7 12 0xbb33c4ec84b2849976c782846d4b79afc5fa9c53adcbb94cc44e976838b5678a72ec538f35dc1e4227c5d99e94a6c59636264bd94a9e62c91962051b4a53635c4a5e69b9f8cb26d590cba7937650f317acba78bd4dca62a34c69a064d6367991340cf3206bb94a6c5d9e628c9f2766643cf32ee52cb8389f3247d9761374a4d681194bb46d46d70fe5d9a642d133cc799af1b51a6d9eb1)))
(br 95
(k 6 10 0x2f4a70469032979b3c0f32ed0276867a16f32ee528d51b048a90320651bccbb94879977158d8ed22abb63a6442a6ac9)
(br 101
(k 6 8 0x97498c776adc8aa7a4d92983aec87a36638fea91154d49951b044985db4d361e69b24e522d46d305023051e0f38ad3d8eb1)
(br 77
(k 7 12 0x14663c5505129828398db0328cc78a9dab72528d98e4a60e18f153b52967aec14679a0acf5e882b3d8ea90c75e9073cd7625c73214ed5b91b177075ab24227395191e28d031074e62ad39b9073ccfd9485dcd5151da234658ace436935879fa9f0da9a8bb4e62a7ead636b1)
(k 6 9 0x519a65dcf432582651dd072068584be9e83a6577291da3048793eb121e4f976990c132869a3d6ac99e9294d45dbb44ccb5aa93569b260f1b)))))))))))
(br 107
(br 129
(br 103
(br 146
(k 7 13 0xafaaf331425c9054099288cfc5dc8c6496213a8dc75291772350894a4d235c81466bc59f73f4cebe8d0a34ce471908b88a360f7115dc9c5193a28ca71029d3895a3045194e710a32a6934093aad6481f42dab636a30714eaed621074088f7d977531772916a4fd4628eaf1b508832261dd13a59f69313a498f6bb5ccd4ab899a0c3daec4cd3a6aa2e9f0b)
(br 140
(k 6 8 0x20a8b42c64a2a17651a74b99ac1c48e2a82851d1c388a760854a9ca39c547579ac6c106a39f8bb22e6611a4e8a3274fa2ec9328d12c117651ac66ad5)
(k 7 11 0xa4ae44b5355cb544f5479ac6ca383da4c1ee6aad6a856cd53d49e3713266968a99e8c105a9931b51976ad041a2cbb1eeaa204518f622eaf1ba4a8428576b99ac1c82a224d50508b9ac1ea642e521433511757044a9c7145ad427e446aea98a8a123456a9c839c5139aa8e36111b59f69309ac1c5ac45424caed7331)))
(br 138
(br 96
(k 7 11 0x339132da4c44d3e23d4e8b0af7d85b9525b1fe5f93e57c2cfb498f317a8f13a204fa2fd2a1bc3744add1615f0713a4aadd7733038c95024dd294a9074f455e97319a87d1028922279937af88994a556e1fe0b75719e968b46cfb54846d52c9089a488954b54356bf3541632a3)
(br 80
(k 6 9 0x2fc40a6d4656ca44d89bab858a3d6a2ec53b24b151c6c46e6a28c9b24abb94c1c8d92983a4af31298391b98885ccd3f9283fa6c9323c5889328a8c1fd5e5a9ee6f11)
(br 88
(k 7 10 0xdaa315236b5428c519264d9b5aa1b48111ebd10e79d264a7d09b1464993f4d9b64a28c499366d8c9c41c51e1c546839e624c9b27c20d5236a8daa8907f499365188dc4c9b4f853a8c9326e9486f6aa6cdaad)
(k 7 11 0x16e8d041a256ebd03cd7a5ba26625d1c48e9354a502ad20e24d5a0ea40ab663111418995126651d0632d5053893549c6324a51b129519299893788c952a41c38c6424694d450325051a06528dcc55ac9))))
(br 131
(k 7 9 0xa30ad4a8a192a6c7d8bf252b723292af517330bd579a626afb119a3a4a232469ae7b1b5183563223663a4cd48d9073d23694c9536b1116439354e9114a446cd5460e3352dd6a51c3dd0c9497a132d545ccd5e266871514a54618c8799a345453350e2291a657e28525155495329524a49532d5092a65022228ea64d54aae4febb)
(br 96
(br 133
(k 6 10 0xb99e8a7254b920e6a50e0a9f27a9a94f82afc45c55d4ebd9a85ccd537828a1cb5356ac6406d49cdd5e50d7e55ca9865accdd434f816d3a8b1325eaec105322b43da7c811aa6d82a4e9f25)
(br 93
(k 6 9 0x1430265ab19a382e4c65bd0d1b9ec848ca7a949fe265295fa8c7f93a132b949492b54ff5187fc956e0b62e4d531afc6a9be8733)
(k 7 10 0x7dcc482a6b1909328df60659fa8e360bd9aa3b4b27efb13e57843a8e7f1b53cf42fcaf448bf988a315e5fa4cb734e4a224bf2bca724a2a54ea38dca49295e2fd3126a94c94b649421d2992d5c469ad464943563213e7fa8cb792a74a7458a72bc2f54e57a3c24a9d45adc8893747523928bf6aa8df733)))
(br 152
(k 7 11 0x5697f2526a94856ca64a7d844d5d3f222a1911aba7f3d8da9c7992992836c953641511495f64945193f53cf636b11e617a7b15a44adcfe2dc2b64a889e73703a93258a6d6b1b0f341879d0cf6b94f8830db372e49323624c8379a257f0b0ad09f9ed2b11496524d5054943f97f115c84c9125acfe36bb)
(k 7 10 0x285110fe5387f49ca4264a11fc38ad64abb09ec6c5c943254454e0d59ac653d2367d81fd43294dc95626d1358d9336a85d8bb4ce32d527a9ac6df68928e88858512bb6a8bd176d58c8fb1f69d0f6538a129d372915a1326b5393517a508ab9fd33374dc2c94a9ebb13626d7a26b0b2174f2b44c97a2b66a4fe529b36ac64b23))))))
(br 94
(br 92
(k 7 12 0x4cdaa33dfa970b799abc5884fa5e162624d67a9724242d06af67bcc2c4da7d88d798539621b5db1b43e621e623d5eb18386aa9c4f50a83905799356aac52eab091a3c479ce3623e1e0995b90b4d4ed4cd3f3109f76c8d073f826a9f85a249aa747e95344e0a42c839fcfd9abb52ecb0ab2bc9785883aac4d5058da0e79a5d62d3)
(br 80
(br 146
(k 6 11 0xcb1563cc9d4dc6c6589b115559369d196a78d9cc1833344d4e3ec46d36f367a2c26de64cd3d26d07659fc3cd62d319e236d348cf622d29133458feff27582bb)
(br 126
(k 6 8 0x5ab2c24f538287f9ac2c3d93526b434cd962333346df6a721611b9acc59626b3169bb44b98225cc17d93583a3211f42ea7051568dcd662bb)
(br 121
(k 6 8 0x46c8f588ff1526e26c9aa2e36cf0cf42e0a46e2b312368589f16a8f5892118265ccd3a275373f89720c9b2369ba2d9f3d)
(k 7 11 0x2e8c6a70c6cf1338aaac8a9da67a6c54ddad313d5d93d1a64fc69cf636ed5a8485198daee0a9911513545b3df6132954d5762eda7070454a98da2d4e6988cc14a4bfd76c110b112b58e91d48e2a14e99977759a93d2471522a9e91542cbb8ccd5fe2c33141d3520e10b4cd4d35988972268ba3e7ab52c315769152168ac640fe815d8bb1fe4e87cc60acb))))
(br 74
(k 7 11 0x1da7b12d48576768cb2ee3e1e73f9ea244f57625a92a7abb90c1c2de161cd4e3546abf5761448dd941cd961cd761ec5169ad5db311f6798f334e0e1f679a74a7928ed1f6a798b2422de642da6216f30651ce16d34f90b578b73f450d337eb2d4e47d3106594c942791b57bec468caa4bfd76c1)
(br 68
(br 152
(k 7 11 0x5b9764d84153d4cad59634c34dda22eb599b2d1f5309b2dda65d8a9c144c9fab565ca422b33658cb39899b2c7ebecf3459154d5a7370b71d469bb6ca13626c8f69bb4fd5a9178a90f21453a1665bf4c19ac6c20c4d5faa75d90f216fd6589fa6c9fa9c91aa69f84d9aad45da16fd27f337d90b136cf136b10fe4d59e45d2399a7de6d5)
(k 7 11 0x2ee0ed316e428b54cbec24e8d98eb63fe2a136b116b2183b2c5a962f309f8d93a29c85455f6c122a3ecbb6a9059090710b1b22acb13643d9625c9b5db556244c831aa4cd16a70976a84eb55060de31c6cff13f7db554ebb20ad310b82b2d8319))
(k 7 10 0x9d1366594e26d9ea91525393ac1196608c120e91b2c8f92925415aab10d590882a2b1b26b0709b8a8bb9ab556214ebb3ed82484c90fb53b043fd760c63fb2d4e20e8f558ab32c46ccb91b4d3e15efb27ef34dac64a7d)))))
(br 139
(br 121
(k 6 9 0x15b94a16890a5a2e7a85b044d66609b156d340cf562153334f46ad2494a562b0727e9a894d54d558834d1b9aa7cbf858a3254cb162ab08d2c54608d2c512a3adc6c458fe32ca344b562b31)
(br 118
(br 92
(k 6 10 0x25e4793e6d135adc1e36a3027c8f8da8e6246d9e2db1b83aac8c99e28421c7f5aa64a30631cd320ff6d6a9469583aec3997611243a3e4f23c48d0732a7d46cb)
(k 7 10 0x4e85db5532548a332c36b54659770758c6446ccb9084d88b28d9669ad6621aa8da8cd304fcc6369b15335546354d34fb2d6289065a37214495346d111565dd260e1aaa30a2bb1965d92f41d1bb691b69ad427e365fb26629519e5d9a62ec98a2ad344e227e84aa46bb838a316a55b4cbb658a92ec9a9c45da54cb12a65cf423c9f559762ec44cfc8f102cf518990a326d1f6d11f555acc636a1))
(k 6 8 0x11f46cd30d38c89321f4334e630b0a334d1234d0b608a5a8d9f130bb34d194484aaec4ab4c5dc658246d0b678b926a9ea8ccb13550e3612ad599aec17255cd49aa52815db4e0efd)))
(br 144
(br 74
(br 118
(k 5 8 0x32e4713085afc8d92346ca2bb26e5592f8dad532216d51325bc6d9331)
(br 106
(k 4 6 0x83aed0b1964c499c1d7626b3185bf44c616f3)
(k 7 12 0x5da841a6bb83c7449883aad7642c41d56bb176972257242c9d1a6799963ce167da4c7f9f64a56ebb60a04225075b891a0f115c90b2ecaa94346e7a83c74a48fb3ce7b11226237555bca582751fa1f7372e43ac6e7a18283c941d56560a0f3d889550a1aee0f3d9493d48c69aaa4bd4351e9250cd39ec1e3a9924a539256993f46c838756083fb054f3342df613d60a469d42de6c9)))
(br 84
(k 7 11 0x4c4888fb60ae46091d799fa3049f99f1b41c5cbcc7d91d8da16fd3ad5420e679973d889fa3cc79a2c33d4669c6c8cc2c49962cb60cd43eccb7e851b3d424d66233d72b5216658cf21642d8267a4d72d5)
(br 79
(k 7 11 0x304609aa32d0ab10a73b482c2d254c9193cd2341d627d04d996855b913578f346d0b8293d47440cd48fa17056086593d415e737196ff26a82c6d62891a665860b4c58b2c26d62f39b85a982d332dfe32c26d9e58bcc4c9e6d38d93129c988af83ac4cf55a8420a9d20ab18d82047560c16161622059f1b0974cc2d56204992c4d526225e170565911163330f68db3c9aa4a98c2de6b9)
(k 7 11 0x2d42ecaf6aa0a2eccf92a644654e4c93542d0519242daa82c653ac10f35b99e408a73a885c660a2362dceb3d07fadc94abceb5521698c1489885a36ed98ad532891fe49485c158220ac15f860c2c5f91b44d6aed1f692a5249499c1dfe2d5258daed321f679cfc89afc4a54e4eb05923ed310d35dc1d5620e9989b20b1951c6c97a0e4ce222a6638dbec24b1b578655abcd9ea1))))
(br 84
(br 159
(br 125
(k 7 10 0x4d4d50c688a322b46ac666a46d119ea9c1aaa34ce32304a39eac48da46889117e96a3cc3696a4c5fb1b9a8ad126b92667ec65aacf0e641c4592e2b55ef3998679e68b2ad6a126ad15a7fc4507354b09aaf33f9230513f9271116221d4f1b0a76496249bfc10ea78c95ad52ad4715)
(k 7 10 0x71254464da5a85399ae5da2e4951724c4e2cf7e88ac640da871196498d4e2229acc51967bf45ca7a2e60e0e2a70d543ae632ed51c6c2527f13a354fe8b2ae2a26b291aa55c5458838a6aa3252fd67c6e62f3))
(br 152
(k 6 8 0x3894ea367c6c2ae4e1ce370b051956d5938cf8dbec46cd513e931fe2a49d1b1fe163f44d9168dd5cad88ba58ad8da8d9ef3)
(k 7 12 0x1168da8ccb146cf19eab11b8a81374fab636a367bcc3ba7a1aa7fa4d5a1468d0ff50666d52c5121125f95b339184cd1b88cf62a52c3f5112e51e799ab331fa558a145c6d9efb1aa3f86587fa8557334e91b26c5ca26ab769621f679a2c919e69b26689aad9f071f64cca3a8c51957578d88da8d5742c28df665cce46156ed0ab23655a8e8e3eccb2ae66b183855c6ca31336aac59e42d8319)))
(br 121
(k 5 8 0x55a370b16a5785a9ee36cf26e44e366a92a50867c6c89a755ac10939ec5096b1b679254c616b9)
(k 7 13 0x24a5692a266b133ca750883bb4a7266cf5c9151074c572ed06b8c8b94955b41cc6b10c956912cf51c6c172ed91876a8e3646455c1e66cb02d5371b4285ccc5fa2ac2e60a93568929275cc15822e5331729765c2c42933838a333c50aae36146b9156b16a8cb3052524aad22213a7b92c9c8a9963b515112cf51c6e0b132be5588dbb5921131b15644a8c44b2c89a367fab56242c2b637053fd82d3)))))))
(br 125
(br 99
(br 92
(br 103
(k 6 10 0x41525889334de3a9a94c1195ea3e4a4d62279897265fa831e6096cd56297568734caec8285ea647b1928f9291d1030515392b253548dfa1495466e9f94c8f137b19ee2226a8eaa6369b)
(k 7 12 0x8710ebb1624ea0c254995d893a6a2f632834e892a6a8358a8c1d616264b77b8fd265769b0ea23a5ec95ee08392a6aa3589b43cc9fc469e8c935569350e6519e73f859ec20a995d87997b350c6419e7054e85d95b352725555b5685ba0e9f0558a5c3fd767992510b92bcd7a4e42ed3295a084aa64236994ad0479899554ea4b5552b4fd4a96a5c485d464a8126685c863a2ecf32f4419761fea356ac66a89))
(br 80
(br 146
(br 103
(k 6 9 0x23a5d94c8ca0c8d93f54ca69b135439761fd565753541851eb31b4dab42f50640d8626aa9ab4bd4da3c8d933419764588b2ecfef3)
(k 7 11 0x993dc7988326d7a9d19279ac427ea3648bf445e7151323ce2a4e51d1564cab5ee28f193cc454ff418ff45ab5626d09b184bd7b87f196559e65e87f7f985764e445aec5655a479e67f8a845ab43fa2af358a94a38bd265765252111abd798bb2b4f31e6a51e6bdac84195a5dbfc79af66a3fc458634789923e8f4daf63a89))
(br 138
(k 7 13 0x12314a0fe85953314660b534d49a8b1226f61931926f0b4d4a99fa8c2048d225766489b4c88e8a9c65926b47852d6499a6e9cc151d2629bcd55b1b26e207470838f8ad3f96f47d4e6229e19d3739236918cf9bc74bba4c442966a525355d891a4f498e8a4a6ab12168ca929929672cb14f083b08cfa78731fc895fcfe6249c919529aa4e870cfa787f33cca5f9c692f3)
(br 130
(k 6 10 0xf72c4799ee27265ab4f358cc4465310ad465333f5d88f3cccb4e94f2b41bc8f3fe731958a5c2724d32dee1fb4932d76282ad58a942729ac6d5a17a4dccb494c5e6cf)
(k 7 10 0x44495222b297a42cf724e91aee82a52320fd5e932b5091c7d76a506579b3e931d1237b8f317a97295235d87fac47fa94528b151ce42b5625dc6c5288f58b2e32286ad2ec2257f0b15a7ea22f7988c9111102565631bb6ab45ebcd9f35))))
(br 86
(br 88
(br 154
(k 6 8 0x13f15641bfc22d3347a241fc92bfd163fd0e4cd1ea528e1c4839f94745533a78837fa5c29e5344c834b91930d1ecf)
(k 7 11 0x11e53d2f0514a67cb5250a38a9aa678519172d2b3250a1b0cfe518b742d175552a044e44e445b2ea628d6d9fcc60a4e420e7ea99536acc62a2323fe173946cfd50c25d563cd160fc6f3fd463f4f350d073faa8872ac3fa7e7fa2c4167ea3929b44b54a0cb316a80fe8347b3c7fa964b5d))
(br 100
(k 6 9 0x88c943a946528991d4f33dc2c8e88b2947b9abdc3a89520c79a2cfe22c989fd4a5044668288cfc496ce5fa064c66b473dc549a8496ba9aa3d061071d23715237250a98acd536cf)
(br 76
(br 129
(k 5 8 0x52aec9895192bdc09b9bd85aa4dd3188a4b151516a93188a4acf)
(k 7 13 0x504a0885a32896aa232d041bfc4db3daa88c9442d2e14d4b050cb46e822a2b0a62b5081859532d5047f953196a84cca64191f390da54b2d1b82899a173188c545043888b20c9b40b5511969514c44ccf7371e61edee4e9c4838287b9ec5dbfc309764ec14a1aa31192848ec2988459064da04a9968832a632d5071152836a871256362548379d04999864193179c1442e6292c462b3f))
(k 7 10 0x3d9067507565c741067588c55051053cc9bc44fe8f91d4449fc15eec313f519362469b0714b937153f8438ea9b7b8f74cc4cce2974e8cb16e439028321621e3ea344b54618c320a1ed159a9c440c4d36cf))))
(br 101
(k 7 10 0x3f9313aa541aa838ca74474f35297a26685a3f192763a91f419e7316aa2417f15274753e88ea2a7f1d52a20c8aa16f312358e3e7ba431d448a9c5453cbf989f42fd4a9525a4b6623fe4a47493a3341a49434752590a25769922a06f23e9e7d98915246650485494d4e28752aee3226228c99aaa0c1cd0e505233fd4629f311ff254caec47bcd12b1)
(k 6 10 0x13a950d54aa4a891322662a4e8a89529ac550b44bcc0ff92a94e24c443a952a4c48e9fa6a9e7490fe43a547fc9512bb08aa6a718c82ed3538a949d92821c43a64f352aec51a752ac9)))))
(br 129
(br 86
(br 103
(k 6 10 0x11d41464899aacb936850c450540c9492b549991b354db191921253faad1b355622ac58ae4d53682eedb331b447ad45093a46d26712265c8d5929fd033513a263112268ecbc5ac6d26a9)
(br 138
(k 7 11 0x55867156b723ea60fe5ba04a9b086196e7f1864d86d5b9528f15192ac2af9bc444cc5795f544ff3788a3a2ad379ac1c5f947119a0a2282a6b3f0a99ba6b5f5193d4c5355ac6c58892a057623d6e2826d2057ed5)
(br 123
(k 6 10 0x2048f27488aacd523a4c42dd0325828b76aa248c8446a2ab17ed5928a8c964644455cd455c16626d13d495022c51e445566aa948e8408da54cc60ac1)
(k 7 11 0x9aa0a6aa24529aa0db3182883aaca79a847505609124f1028d9aa6f0d5448aab560e7f5dd1c8894a475114c840a24a523a88b057646ca50db11156529122acbb29e0f3558cf488888c1c5bc8cf62fcb744849956bf6083f9b4c112614b4141add620a9578a9b7a3c3d91260a74438c654ae49f8f652a0e60aad4e4d4d503fa057212b416aa24559aaa510255b057733))))
(br 92
(k 7 11 0x1072dc5b8b75550629c2a54ec18e82064a91a0eaf13a49afd93331055b9922dc5ba6ca494b92b063af71326a849562a3282475054950299051afc919fd02d544947123446a32525ea3c74a3aa335838bf2bd82bb236839324d51e266a7cd5478e84b622a94d4979558dc74c949899c944ce4b511aa4494783cd44d60e6ac65064d576cf)
(br 80
(k 7 12 0x4450745482a6acf18211f25444c17b85e9829d2ad1b0a512a52a64e65ac1d4e4cd0746e2a1fc908fe9d2ac4d692242892d67b1b67c7488a4a06f5eb050710560a0f2117a82a8d3a4750514f99c447bc948aa3a9ac1d5626b074f491912a319eb58daec41d1b9a9072631b8a82055e20e60d857f332b3152663fb3e4ac9)
(br 95
(k 7 12 0x275826a84e94ec1929c413a8da64c1356923054e3dc5194ec192a24998d57b91b8a89360a544486aa24711234750544c95022431b282d54a8d54944864a8d1ab190ab8e8932adaa711336aa5582bb04fe2b1b2668ab56322c212a9d6accc91a771507d4eb3e4ac9)
(k 7 12 0x1112a4993044f532889829511e2833d8da24839831908895383ac66a8291226b078c828319529254660ac1aaa0c8399e36a3227457a431b4489795f1b4a81fe0e9d10733e7b1b54882cbc4aaa5432671960c74275124a8af60aec46e2a26b072629ac6e3213b3312b1507d4eb3e4ac9)))))
(br 94
(br 92
(k 7 10 0x2aca31333f52e51a0c678972bca3b389d29cf71354db3cc71d1351335793f51c953a07b92abc27e9d92a8d4e7b892a6a26a92cfd5e9b67b2492a6a2bd6215f3f8581be7e9b1054d67e971054d41fa90dbd37259fabd9ef3)
(br 80
(br 93
(k 7 11 0x236525fe9927a929194bd25a9925a4b0454d354b8decb0958e899304cb82a6a29c6732426d9ef392c8432cc64dad43b8de5589a9dc9387d3191a495373f8d9354fc31c1cc126a31a5dfea30a71de36494a9cc43b92e1035333d263e47d234944bd478fc6cdefd)
(k 7 12 0x20e67ccc55bf4a319e2669d2929ea9ce61cc5599dee14e2d5214493ac332d2e1254493abf32ca726626e36cf4593746c3b906ff24a235829d51c7414efd45841e4a9d51846c298c73392a2d9ec909d3785192eb147892a8d7e1358da5ca491b4da2d9ef3))
(br 74
(k 6 8 0x538d57ba431d15ef315e8d9aa23b217faec4c87328d2192851c6c838a392a757ec91494663a2431b0e6d53fd761fe39aeca3648ff3cc8d90b3f6a67faed96c1)
(k 7 12 0x146b106acfd0627576c11822764ac909d60962cb0465aab13048ca7e832629093d49582bb26a484c192b254e1314f53260aed967d2929289b216af79831a2c8d9cc7ea668307ed24c29091960c749785b1cc7f98e66355fa29498c14399ff259088d9aa7f98d0b2dcfd60aed4e4f52514e8f9ef494844cd164bd2ef309d1fea731893c84ff5baed9689))))
(br 84
(br 159
(br 86
(k 7 11 0xff150f76191b67cd419f3d5a8c333e6a4c41fd5e618b51fd9f618ac44196aa55446d9eb59e9233dccf0fe9d9a8930931e68357cccb51554e8c39b9fe7f2367fa8e2ac91190938dd56665f8933fc9d618af1e69b30c4ea6e223335c87ed56369367c140ff3322a888678dad526d5)
(k 7 12 0xb54d48c8cfa4c1461888c555682a0c8a81de369bc159ef31ee4555e67b24304e62d526618ff5184d8e71b1467eb0e8e1fb196a89d3fcd54188dcc44e9fe26439b3e373d1154c9827e8733fd471935592a71126793a1cc12a8739a9c60a7592bf02fde70b03f6367b79b3e6a4b535888cf3f4498ab41b04a3090d56161494497e4dc6c4dc859ef382893136839fc4d87f19d2612e9b79b3daab9))
(br 144
(k 6 10 0x11d9b9fe8391d8da9c579725f91d3cd963cd621731d20e4f48dd558298b254f330fd142a364c7c659fa2e63a3fd9279c2c8d94e13782bcd422369312e52cb0ccd264dbcd72cf)
(br 103
(k 6 8 0xc945c6c23c649c6366aa9c8391d8899246de6a115e1d6662a64999e364cc4f1ede6b90b94b95e1fd3626e57a3681618af26e89bdc44573330af2d502465553f4b55cc6d26ad)
(k 7 13 0x2964f636a704797f1b25d6a464ab11e5fd6d461fecb2bc79c9c5095b1b4987fa8c5a9471b5389ba0f4b49cff150cb2fe4e3f55f0b0a70b1a79bc8e9e68f2be7f6591941c2ae3a649e6a120eb913a3cd1549ab55e444a52ac5cbccc92b57f3311e5f9396589ea768f2adfa2748a8c332e6281569aaf7))))
(br 74
(br 93
(k 7 12 0xb730492943110b7838bf60b245283cd119ea4a7ea9542ab156648ab4c89960d4c1dc3249953cfc9e2855e2ac609dc5466a9ecfd7e183410c19ec463f1b2228ea6a265124b8631d488a3488a829960ae492853c6d254467e46e4624a57e7b114745ccd60e49582ff)
(k 6 8 0x7fa644cae450e0e3fe3630460d54b9998ff85c745c9555f8b985bcc5b8838a30c679a4d829d5f84956e60a2c445079e93d495fea317e8f8c10e6999ec6d4ec9))
(k 7 12 0x267254e9251c55613a7fa2532bb0679964ac91825f844bcd6209d38912b11271ccff44a6576cb105295761d63a1ff075887b304608c132c6592a711b6791b41e7a2bc5a8af32b3de624ab127aa713abf1e68d8579764acf64844541afc6cab4748391d8d941799072947fad6233d2227e9318da0e679e633d0755cd49fa5e32e323cd2f98c143fd2646cff9987fa9488a0a7fb04cfa990579c9576a1))))))
(br 101
(br 99
(br 140
(br 88
(k 7 12 0x9f2b456b546a95b35159928569566a45c4fbb4a1bfc9acc5aa8926a3551f7e8711aa83146194d54fa248f76c8c23e3feaa832ece206d9cd4c9ccd5421265091f5328c98aaa8326abb131a99fe9f448d51237fd2422c8750cd55b150873894228d125251e0ee3f62e9323e1e14347d0e71116a12257624254a24829faa14f89da0a8b11f51a1d5aa5)
(br 80
(k 6 9 0x932ac2263a2ee2a991fa92a6a8aaf48ea168a849bfd76141a1a275d1133515a5dd4deea512624c49a752e24cbb5293b1769ccd4498835dd4e2b05)
(k 7 10 0x246295054988ea94d544c7c44a0b0b10620c38a4e0b1517a2249ac3d1d52bdc24a9aa2428a757a20a9aa7421cc23f4a29576ae49193b113438591d8f820ea71f8a84787120e3e9d2ee0a11d308e2a545482cc5ee12e8a8d5256469089598a0c448614aa7c38838a968614a710f69598aedda99)))
(br 146
(br 88
(k 6 10 0x9f16e7ec8d1507d23e46b9123454c67ea84529dc5262a42d4a65135354abc147990f23454da1e70b1fe8b1fa8752ab485a6a50d290a1a7cfe4856f657f87fd7cadcec87ca4bd7e927485e689)
(br 80
(k 6 10 0xf74447b95385c14bd13a5dc8c5d9ee79a3a9491d23aff4c92326a93d6c7fa4e8e9e67f2467ba6d7a891323cd7b1522a5d8bb3ddfa24c8713e43a26160e644c2d152ec89bdd36a5)
(k 7 12 0x22af30b779bdc53cbf3daec16ef31e67f3dcbb989f452885c14c22471f14b438883ba2230bdc52aee62ad1e621694d0c511ff551ee85cb493aa6b540a62216f390a245e83296b1d2f45acd50209f859773526499a1705112bd9889f0992f6168907b4caec88a7646b9)))
(br 137
(k 7 10 0xad6a90f2b54a43e6b311424a450cd55b1510b5c858ab54a1263fa7c509622c516264a4ac4a13fab62a4550b07f508bf3ea7ca4c3c2dd3213e3fd4e161fc4cd573fa7c1fede97a2d62ad98c144b93544a624c61626b317b8a794f93d262af3)
(br 152
(k 6 9 0x4d97eb0a169996328d0b2233356c14224a520a52a8e7635456c1482d56a61aa5edf45ed4e46fd25a828832c45fae45b96224685a653e89aa8a32c4b91aa529495aa2672ed)
(k 7 11 0xa4949b0926a110249ae42e50220a94ae526fd0408e3615cbb40fda4a4d422c55aa525a4b541ae8ed585721271d3b42c50649aa6ffaa8a1c741c68693bb418e7221c639dbf692891324ce22282a9c6caaccd4246c96aab534cd5b15058bf55a3f4ed5848e9fa282812c5db555c8a1bb69323)))))
(br 139
(br 140
(br 106
(k 6 9 0x4491ea92742a5122a4b94b9a71f42c4f932bb1762945d93f237eac42557627d720ca2aea34ccd344a7d62ed)
(k 7 11 0xbd25aa5475350ea5e8918eb5558850a3eab142609628f52bf45684c89f99ae4939ee2b49f999775b4482a4e2909429d11d5e93e4cd3ab94b8ad2ec23d124eaa422dee5da844788f2753eb152869c2ca1bdc8e9539c83791ea91721d53a9faaccd83051762ed422ec28d1214b39214ca9f5891d1124ba7c4aaed72ed))
(br 131
(k 6 9 0x1533334c3b9351f5314397e4faec5d8a34f8b946cbb1725fa8d36ed146698ad5f8a34cc8ea72d38f8a32ab334f8b1284409334fae576fd)
(br 143
(k 7 11 0x3f47ece48a8fd60c742e5362b5523b4d54e51d7ea5c4b91d12ead5485c8b9305129f1125295560ab456a5dfb3313d4a4d510291982b97eaec569234d9261fa95538b92b4ed17a5c95560bf52e1da671113b4b1112c17ea04305daab12a4495ad54fb4c7e8d32929ebf5762e63a30511136294c17e9a68113649aa55af7)
(k 6 9 0x99a3c47bdc2fe6225d72267318586097f3112eb91723556234d835576a7c608a9988c14c61626a529aabf7bab44b91112a5aca4bd29498cb460cd5eef3))))
(br 144
(br 131
(k 6 8 0x1334750f0a78da3e4d6669f0509fe6613f3358bcc4d636173354a6460a1a8cbde617b354a412a509fede4953597bce66bb)
(br 152
(k 7 10 0x58b549a9aa9f26a27cb16aaec87976588bf172bb2c5aaf310f03eac55653d729f85844cccd343c4d9aabb0589f49daa689112d3408aa8939293b58d4bb0a25729f8fc14828a18d882a8495559aa35576ed)
(k 7 12 0x142f321e173434fc2c2857627e1687c6479c4c0ff2942de62870543c5eaec555fa7688905544ae60a9f8f81a7058f89dd9d4f50e169f27a14e4153f4f85c3c5894a5e91f8290b7faee4a216ff10b16344c7d3e42c1953f1f5dc1632c104cd76fd1422eca14fbb63323)))
(br 94
(br 169
(br 93
(k 6 8 0x22a7ea847eb053d0814d933448a120a897ecc47e8b11faa17f844bfca1528ff3f583252621fa89588f73f4829fb1f3fd821397fbf54319)
(k 7 13 0x10720eb9028cfe69bfc67589832511e1ee8f608b13068719216829152e50776cc47fa163fd0b246147157fa163f5ef1941ccea106d0d37fa25623fc69c2d423fd821151b4890d6c17fc2ee21da58b4ca324e3b6366b29d3312e6993151c2e321423ec54608c198bb626262a346c60a6250cce0e2663fa8469a6634dfa51c652d4f4829057ecc63e9f))
(br 164
(br 80
(k 7 13 0x1351ee8dc742751e1cd4f0f2ec91a3e8e854a761e1633fa46ff5d91f13b0f3cc48dfebb1dd9c82a6a4543f8ce939a71f3de3a454f779844c7c225fef71ee9d87860912ff27576631fe454f7338f78e87ebfd764dde68b1fe46cff0d37f9fe2a3fc4dd1b99a2d4e4553521f05588fd3fd761058f8ff91d8dda9f)
(br 96
(k 6 9 0xb129e1e3fd772526a49c7f2a45493ed38a832a9c9f0653fa764a891ee3dd1f7e9fe9513a588f750c5193f1f4a89aa3cfd3fd1319)
(k 7 11 0x5d9da992363ccbb6aa243fd3247c46e0a89a3f512373144882a831f3dc91bb57261176768bb4a8f716e3faec87c4c5d9db071768796a54c7d1243c47d2ef73b5728107fc8c43ced3ccdb310ed4d663073e88fa629b12591a7c69a6b075c87b8b58fa6ca70ea8f1373f92547bcc5391e20a8f2dc3c7f83fa3ed54daec56e361fd7248cd37f869a4f1547d336aa7d12b1)))
(k 7 11 0xed42c305e610e60a860f3d1e629e1e52e0f311124e92341c23c9b878839e46d4fae41fe6a9e53e89588591f48913f056083fe4e8926d071764ddee2fc3fa7e16143319433fbfd3b1d04fd5d4f8587f26c634ec3c27e163de6e1fd3af350c949891b3fcd521e8f10f28d3eb95891b2869d23c47a86ff1fe956087bce4bb163369a65d8b999a7c858637bc3d4319)))
(br 79
(br 131
(k 5 8 0x46ca74545183eac4c1156a18dbb42e64679aec2ac9d6087d5889d2227d5c91b0feb92ad4333)
(br 137
(k 5 8 0x8d9724945cd553ac124a698aaae6670b2371522af3044b5562355722848dae582ed)
(k 7 11 0x52a470b444204a53cd0585cc434c4cd027f9727f8591b2e4ff5da841a6ab859122854a9191b0a1528d398c2e0a1122ecd350a95237fac42ac9d43d1b998a1859fe1028d9fe891022c9425c8b91653a0d240954d344c2e0ac114227582588a18a84eac444b0499a84448eab985835512b106d21636a17681ad43369722ec5da16a334d12b10a335a2ac109322cda5d9a687a85ff19)))
(k 6 10 0x3dc618ea409aa4cc98a4e0aad03bb0666949317bc3c2168a9fe4e24e1e21f317bbcc46cad99a1624d5734c8aa16a32170f7f88f2ad331830f7bc643f9334e8c35389ec3d6307))))))
(br 131
(br 92
(br 93
(br 129
(k 7 12 0x51898c850e4c4a1254ff5129c464d329f353e9294445464ac912aed0a3a88a34869f35989515253d1932529f35509dc518a728e62494a7cd54226aa128d021931915e8d1fcd34aa0c9488196a42928a8afc919fc9f9889f50a6c16a81949212d6220d5254f651a421ed6b1196840992a31ab210ee3fad63a0f69512d3fb54388713b835102713f8f6b57692f5245aa6690d3c2d47f486da242773dd7e6b43)
(k 7 12 0x1474376db4d32fc4b52e292fd4db5448d3328c4b9464dbceda69cd43b8c6355294447fcd666474d56987f9365f98e461119e96d9aa34d3262a1a6de61e64f1aa650632628890273998ed4d6461033579db423f494c5aa648f39ab4e2e9511114298bb56a4b5aa4748ba233348c496228e936f3908b53f4a32b72307ba187318c7f94ca3242889ecfa1ed43330faad852e4214c7399a34b5b68a13dbce6a9f))
(br 85
(br 118
(k 6 9 0x4d49f09f9ac3c5949eaa67e4f51d8b8a1ce51d43c508a10dab129e8619ca3ada7e6b1b0d59a93526b1b2da2d67b292cb2da38812c29e9c63b03)
(k 7 11 0x2f488a4a1fc479d49f0eaad9a8369c4a1c863b030889e725355354f867494fd4d51327287b4c90a4af35e8929331fe6aad2229492992bccb296511ed59683e9d4ad106af17a8f15a6aa7e6b4781ac4475354f9a64d48888f9aab488a5296889a3c0faa138a0e6b4713b47c7606cf))
(br 77
(k 7 10 0xa72c4ed11b9a91b4f88ba8d920e33587c4c58855ca19aa42af67bcc0f250cd55226a79ac49a8eea9b3d7a33d1f8bb4c15c90a5a6a8af9ad1c4f9a67f5891d192a395b352223264a9acc54e23aaf2fcb515ca712d4d53e8e992262c95f9fddb03)
(k 7 11 0x5f95e67c0c92888943339a827e6a54abd03679ec24a9aac464bb606076b24fea3c0c58bcd7a135474ad286c981a9c27e6a4749f32606ed3d89d192324a15ea9cb29fa2f64a324a19aac42dcc94a96a9abb636a30519dd6267847464cd4c703538f6d3))))
(br 86
(br 129
(br 148
(k 7 9 0xb510254974589922accfa98cf1625aaaeaf350a19a935a98790f2b1136c926a3697ea1a8c94af8b1ab8b11d4b720458cd51220467a856b3d09b6482e96a990fe67b26622d49d224bb1a62d552cf40854a7441aec69a6a54b3d4227487324a911e67b4d8355)
(br 106
(k 6 9 0x1a63fd24aaa4abb33c1164dc54cfa4c449289aa4a7f8a8ab6787f5dd444ce9211f519294750ca399e99d265a2f2a19331fd3e6791eab04dd25433faee6ab1)
(br 154
(k 7 11 0x2c46489f58a9cbb13e2154643b3c3589b2fcfe34d622fcb55d8a316a1ad471b67a0443a6e3f834d4ac1538304a1205471b678cf58a3c5daae33cfe33cb12aaa8b248a99e2eccfafa85469d1762059e1a4818a8bb14f4793ea711e4184ed5502cf608a3116408da1e52d2e9fc5093a47b3c8aa6628e99a2b195186b33eae51d57454fe10e7f53a7d62ab)
(k 7 10 0x4944d89b136819b9554c63715029e6e55a9467ad67a2dc9996a4cea60ea9b2ae6f3d1374089b478d355cc62a162679768119e8f07b22c9b3fa74143512eaae4b110fe4943f93b679c4518fe9d5589519260a9c28e2a67d2525182205425acf6371d))))
(k 7 10 0xa30a358a26ab22a67bcc22d1b6186ac55e630c7f045ccd869d186a718630c38a26adbccf60d579abc64a8c9bb4d36cf9aaa41622059355679562471b4a5762ac8b2ed2316a91c6d864a4951761c5373589aa52cf4da05a626aa326b3306a9fd564f5a6b11561fd360feab14b3fb4cd7151aaa486ad24559aa71408d54aaede717))
(br 129
(br 93
(k 7 10 0x9d2ac55a84525332d62a990a1559218d83ec95aa9f13d5251226a4d85acfd3b389ac5566a4d9f64a08aa6acf38d2454535359372550a041d86327e91a77554c50620c632aa98b253620c518b5438fe4b1464f8d54498e8695)
(br 100
(k 6 8 0x51b3c33d471b0719283894f551299ac954233d158c9ac53835a8c28e62a70a192a627f8a83fcc5da9b)
(br 121
(k 5 8 0x6b0d69b0d54d9562ad427f22a2244497a4aa867a1ac4097aa192a744ecd6cf)
(k 7 11 0x45467b548abb4679db2306794eab60cd4559124a8954c89b2ad5329055ccd3a2228b2ad4e2ac55a9c509adda46c91a768d9aa8b142ab67a7c2659e33e321fc22c9b2acb2a74a851c6c4c8813f94e4d4a94659e8b13a9290633d15389ac4a6429b448136a34e8d626cab3fc5422c9b2ace24abb41ae768d9861869da751655b3c27cd6458909cc7f55a9d431d))))
(br 93
(k 7 10 0x519337e8734ab048d9fea1098a64a191855a8499998a5354a70ff999e7254f8949cca326a6aa52555ff3310e3fd3294c8c5583dd1daa94bcd2b21099286669191b1313e912d54f8509c50255531262d546d2b17)
(k 7 11 0x64889254a11214d53a67a7c27c9590a7e8bb2636a313e0d53999e4ea7e36ab1154d555549161431b8e85393629e36a911b51a5592c31365186acfcbd1361c557173f82a556142814dabc4f850cd52a5ea8d3a2429aa8d9ef3)))))
(br 95
(br 137
(br 121
(k 7 12 0x6789d33d7a42ccf4fcd4224a167c8430617170938ba2b5717a9088909549c2e2eaf1358a84de6a9f67c6c9185a8b69f9a84aca52d1264d957358bbdc1271b44935262ab7b855aa498943358a87f28c52a629b91548531a3a4e16c7)
(br 100
(k 6 10 0x354055eca9551cc5ab210c1262d551c5c42d2645863c44d59abdc262f752845a75293dc98bb5822772511649c6c46d4e49cc4499362049d46d16a18a8949558da8d9f03)
(br 86
(k 7 11 0x294a1a226ac5c08b50a058618ea155cd40b999a8d1b4f98e13aab47ccf42e2f051ee4d50544855bdd4a0634152626a9d55ccc49ca455bdd8209382a6a810b79491b82a649d8938d956a53562a1ab3b1260aaaa4b75f51c6c6a927888a5a9eaab04a19aaad9f03)
(k 7 11 0x1210d57bb1c63894c9467b547693a5399e274a7458ed4548a9db4f55b060755060ccd1619e7d13ab908ab06368ba25466391135426ac15c890a64b96aa8dda2222629b6ad242accf889826acd49a9194951e444d54d46ab1e63717b8cf454d52224153560c942d9ee7699eb90f7296cf3b57249445b0455e2b1b44cc42dcc153845956c1769414162a27655b551b67d56069f))))
(br 129
(br 161
(k 7 9 0xff236474ad5593541662a73dc7b89313282a8cd58590520a9935576890bb4c992354bb4485dab4c93090b2171d2b4c918ebb3889b2ac63aed42a50ab528a7999ee484474b6951aa6d13eab192274898ea8e162de51a669d13eab2829aae499b5576c1)
(br 106
(k 6 9 0x11723294c923a64b04609231aea2bb24652835d451206b51d3d830b1062ed1d389515c8ab9131d55582cf282388831c59227d8315)
(k 7 14 0x22aa326a82a7a679053262a8b056a966a454832b60a0a7aaa763aab27e2b482aec6794223c9d60c743053a67a2ac99d8c92b28287d1ace2276cf90a647f97219e8a9ad92a308338a3c23c85a66369ae3a42e0ac10cf3397642cad06d3893a28e171d26abb0ce454cf51b24d62ecc94da869e20aad15185b266f252162645c54a24c6b4cab4a8b262b1b)))
(br 133
(k 7 11 0x7bd0c7ba366d1aa46cd59a8d58bccc7f8c96a8d557a3609982c6c82b041da7b305234ab55772124a27d254e84d52144a7d721729f8d9aa4fc8bb55da7fa8c14649c163628d439289f91291a86bb076a554649b25aac7)
(k 7 11 0xc70b97e84ab0431ad6a1946896ac5c9b8832b556c31521431d5e8ed274cf458d51fe45daa951fa6aa7c1da8aa665e9282247b4ca544aa95fa2541ed2aa4a42996ab1d772320a28e6a639334c4c14549d33c4498212144c163e26ac18a90567a8d3e116a72751533cc3648c128c9f9162c70515f3060b434fc84ad94a284718a8a54d4d54495b91b1d771b))))
(br 129
(br 103
(k 7 11 0xad32428e638da9c539294d5254446a952418d54453e1054796cb5568811dd936b3d93d28e9f2b453b26369306da79aa2629ec4447aaad5a3905494a5a8ea7c4447aaad54f84f8ee5396c71111414d52da3d5aab)
(k 7 10 0x83099539ee58ab4c9111a384ca9c88bdcb156a3c3b5932f1464d8f626a92ac4f73b4769ed560ed36a6d6e9f0af99a522acaf768a70a7bb4f755a3c3d89335876aad06afa395a29cf72aa195464f55527b3555bb53ec1))
(br 121
(k 7 9 0x1ef0f45c4d497859ee9f09f49642b706348d629a8c148e428babc56d061131b49925589ee0eea385b1c0ef0f3d88326cad93d609ed3e1aa1ee6a9f9089aa5caf13d4d61e8313587a6d7a15b9ac6c56cbd9aa0d8ecf)
(k 7 12 0x4456a6ac5cc70c75b84db1e2233dab2d12333d3655833e225ea6d8f250c155869937112aac108f26da6ad67855ccc51835a8d830b07b9289b888ad26e36cf4f842d82ab23e85b4c4cd564d8ad69b3e2e43cd310b6993e2ac9b87cc469b3d7a0569c562a326c2b536cf63c140cf559469f8d8ab1568da7d820c155c3c5599e9f6a8cf264b72ac98a46a35e86aa6c6a982ab216a33262eed)))))))))
(br 118
(br 92
(br 140
(br 99
(br 101
(k 7 12 0x2c418d3e245271b42c51bec244c631506f7162fd2167d9fa971ee1de5113b46ca3557ea6a3dc4abf58a266793de0b31095315fe018cbf433153eff8d823d63253141853e957ec8c47dfa4e60a26a83122b712b829fe934e87daec914c88f18a9a86f2728f82a4d62264fd08d4990699c153eeb)
(br 125
(k 7 11 0x9933d22649ec50e4a445439692333c67a3eeb9c848e7267325fa47c91d1e369b08d4d8971366d0e6954caec759ee1d69d2c51e1e4af3dd6e4fd2333c4cbae22494c541425c8f2649591d45274fdfa831059c8899289cc8c256bb3105ec8d0664cfdfa2449aa247b23eafa6b311df2310e3dcfe36a3)
(k 6 10 0x913f50f13227292a230f46d360918dbbd470b03de469b4c8a344409998a5646fd5f8a346c8dbf5debb1624c87fcad6e26c9912b41ac5fa26c88a0cbb3247e90588a7c3692a82a657eeb)))
(br 119
(k 7 13 0xbb17620b39355f6a30a37d93328e0acb2461b57654c5d8876bcfd460af3a932931224bb2cbb2624d5225d93f4c4eaa385828d22bd146a91629883aa46826d2824ca5425e661d4d751b541775b5193f57ccf99cd5f62444f942cb26aa326abb83c6c518a36a8a3266bb83c3c9f89fa365492a931226ba8df614299a5c91a66a32466a89da452b1b6584993f3133c57ac7052764da5576fd)
(br 94
(k 7 10 0x49d3f4b95efd0fb44dee44e1e41d2b162af0994892b7db3e369b09727e915b899a6220c4aa467efb7e90f038d4ccf1b83aac46e2622f2746c544a9324917ecfdf643c929253ee7e9ac6e0ea30979987e8a182a5e4e1b4890a333c1c82a5c4d86d47907518914b86d25d074fcd52b8d89125deecb)
(br 84
(br 117
(k 7 10 0x1051ae33cab48cd44e49a9c5570719e4789f19f2b19f3982c444889f828ab62bf44f85f9ae2563f3f0d747d3f9c89111e718dcd556a31112452a4ae0ab71f641a1e4f839906499e441d0649cfc9a9549aa5c46c6daed5)
(k 7 11 0x20ab72369b15e5b91b4d86a9fa970d77ecfc7ea36cf49bec7e9aa3162211f7ebec4ccfd245f63f5af1b9f8d527e99bf44460a3ee7e0e248bee6b1b6789ca1e55dae4f87127d2227c3550e38b5c3aa467f1b83aac8384fc1e363ed0b8b82ac876bc6c55926fb42e7ea3))
(br 79
(br 154
(k 6 10 0x32ca31470b123658d751bfc19258dd4da2acbb32d2223e44eb69151c1c99946658d78d85bcc682b2dfe2fe160a3a1a3e23ccb998a3ada446a88f9cac60eeb11b157133ae0f0f)
(k 7 10 0x2dc7ba6c398da3de623dd9e41482c44fd3552eab0da829fa9888fa37053f52ecb1326a843933237e9231fa82cc596bb0afb544cc8dfa161b898c91a65fe2669f925a0a722745ba4539ae914284b199d260aeb2163542fe46fd41d762ed3313a7ec9d963f4889fa9508399733a49639cc1442e7a9c9079fc944fd3383b55d717))
(k 7 10 0x1962acbb33df71b0a1658bf13acf2ddf6eb1565da170f19e4955658475c956e4c494bad961314daed32f70cb27e4baae3e4bd1f43c989315d8572dc9975afd36fd1d6126eb658c9518ab32caf28cbb4c85dbad0f6a8bb43e2243c759966716388aec55a45fb17))))))
(br 136
(br 129
(br 131
(br 93
(k 7 9 0x3543b90eb527aa28912565a4b44092afb286a27f098d152da18831dd621f641a87450ea4aa4b512ca34b1a8e55c914b6862a2a2bed319187d943510ce36922354f3451232d31a6c579564c85f4f936c5)
(k 7 10 0xb711d7da8c4193e21e771fc488ea4f9ec468ea244e24e9cd6eeb16e628c5408a70b27f25b470e689cae6e43d311fc87a56a9438795443f964ba88314e919f92ba89b4316a2810915aaa4e2ab0814c63a8788f2dc3696aafa388f43c87adcbf2b8812647b27cbf137a88812a65aab3f8b53ed312a257b154e9b))
(br 125
(k 7 12 0x15f233043d83698f454b522cf131558a3262aba38b748c55926cf8e9943f83c9fcda28e914bd4f2f94f2bca3899978afa7aee4623c5dcbdd69b0cf3ae5e96a4633cc13ae4a183433f6621332330454b3e3abf1255587f164f62acc72fc3f96a63a6cb707b5aa0afd9885fb1c3f50e1329b33aee461faa72dcbf6087f2bec72dc26cc65b87f26d32bf75892d445a895a89fc5594ec515620b4949aa59f2b)
(k 7 10 0xb53da3c49cf69f09b1ed3eb72fc4f95e5f85fd2d461225955b0493a364c47ba5a3a18a548cf4f0ff5152e5624e1658a5496c3c96a549227155b3c968bf998bf93898a7c53b3e8e0c69f0a723ea2cf11e4dafe56eb)))
(br 99
(k 7 13 0x4adfa8d8a1a6dee2c63cbf6463dc2d4957ec7dd6cb1063d87b5181fb4f4fca65fa645aa0a58c31d0dee47e369b13f8da8e6217e23d3663137172c446d1a5256a49462a049596a66463f48313148dfa18d238da6d9e244652fc2c49939cac2c4afa7e9933e568322e2fc9928ecf9195f12d4c8f6cf9588d256998fa6dd6fb)
(br 139
(k 7 11 0x1ee3ae4a1d6fd95b2c679fa04993f4995a7afd75b5c525d63ac9b7bc4c1c55628c9f6b899aecab4685dcb5392c69f4d953070cf958a2b3d365145f936bb0cf4da45ee25c5da72cf17695d25fa127391763fc1c5d9272b163678494aa7f5da6dd63dc26d2b75d74fd4b52a4ac8d9397b92b75db552fb)
(br 149
(br 84
(k 6 9 0x26c9f847526cf8dbec679822169733dae8993f04999d9f1b7da0eab1aa49a0e16e631d41e5392d4f649b3df60fb6789d1d4935bd260aeb)
(k 7 11 0xd72ec4b9828dc4c99b2c4c440d0549898498fecb0e649adc5ba4e7b6bbac98a4a87c2c4941cea67511a266735b937051aa2872d4e49cd260a6375c1c3ac98c15962accb13282badaefd0a1937595d85d9365bd8c9d7589996b31136cf1365bbadf62ec9704bcb5af0f85847d565db5c4fd1b98bec8da4649d3346d2ecb16e498cb09f8fb5cc64cbadfa95))
(k 5 8 0x10b27a85aac9ebac5143a9ae29d064fcf5d70720e35d7e28296b5ec2fb)))))
(br 152
(br 129
(br 131
(k 7 9 0x5fbac4744fc94e615c398f2a71514b5927f5fa6c0ea658e9256484dc745464a9ab257ea322ea38b53f65646c9298b514b43f4e65192d3f96a718eaac2668a10e5d3066a132951deb512ac5192608e3358e8a8867a2c8c679234f9575ac6dfa55c951374f5e49797191d164abb)
(br 119
(k 6 9 0xa306728e2628cb1a6c998eadc8e85197695314b54cc6c5db042449f16abb8d89933c8daeca32ae276672dec68da6e3afd)
(br 125
(k 6 9 0xc14745da26264c112ab78ecbc97c6c1fd465b864add120a1dbe3a8f1772f4d84dd444fd46c918e4d8eb5188160aed7f2512b2ee3623ccf0b54c99f2f1364993267d3e3afd)
(k 7 11 0x11d23acf0eb33d561ee6d4d89b5fc943f93e8d91b6792f5fa643f91b4f9515fa8c3f9ee06736a6c92a0a7b3ad3e4742ac9b369d7255f8a326c3cbae5eb707baad1e29c338eeab678aaa6aab23aa35f8505534748a2dc945bc14338b655b145399e5fcd53ec1))))
(br 126
(br 119
(k 6 11 0x9fa4ca31634ce56cb2665dc1c2451d4d85ea66476469723a9b2469f2521463a936595527c9fc7436932d751828a544695348ad44f84997c4993e67408b53788d33c9939d8c62a6a264815a9c5771b)
(br 99
(k 5 8 0x106eb2362a65ea6cbf10649cae3ecb10623a9b132bb28e1647636fb)
(k 7 10 0x2accb3ac17f23b1aec93a667b8ab9fc2c5b9965d9354fc399269ac7d571b2168d8eb46e3e42d1b6b89fc2d2323eeb46e0e20acb2164d636d711b5593346d9675818ec71d11a17d3243c8d770795a7c9f94658d9632c65a469727ea326a27d3f92bae0e35c93a7c35c9f2a85faac65a7cf35316393cac20e5fa8e3e95cfe1619683a549aa0e9f4ac5393e1cc9f5589f65b5e36bd)))
(br 130
(k 7 11 0x304b731c63bec4cd82226c14f97aab099bbd82bb060c5cbd898bd31df62725ebec60ccddea308328c4b947535e98e28c4f977572f62e315337792d28ac11df3995b2c42c9ab062620f0b0d74ae5b135e98e4b44fa7e97a646ba8c5193ec10a33b897a4e564e5364fb2c559635d8a35e90b4fc1e2eeb04c982fb176cb8b85bbec4e4bb4ad324db2d8ef7)
(br 131
(k 7 11 0x25ccf07107167d0d13338cf2548ba6a9f39aac7793ecb0cf4a8c526d174d53e58d3377aec1933f4d57a2be53a3c9f8b8256c71d77a8c4f8bb1ae9caac9a8c992a8c4fd2d2ba54a9a169f8b84cd1426a85a7ca73c92d3f92d51c957aeb)
(k 7 10 0x2c2cb3546aa7c495562af1d65c5c54dd67782d4a3136c7a1c6c518c729c64a8d122ec5dbdd7e4b5390c74799f1b0bba1abef74dc962efb04d94635672ef8d851aac55c6c658a9afd461e4d775a36bd14646cf765b1c5da3650d4f7b8d7758bf53cc13ad1b51c5e4b0b)))))
(br 148
(br 131
(br 129
(br 77
(k 6 9 0x16111f2507b23cc5578ab264c93f976810bb1567fa185aaad1e62a44b7a1e5797e2b8ef204fe26576a1)
(k 7 12 0xb715e7b1933514f1b18249522146c95fbac2d50220d4251d45276a9a8f354881434733a54339828d021a84ba5856a8f0ce539352d51e912292b9b87f1030f43aac6a892d4532264a324a0be3fcd6c2910879ab04fa1aa304919a97448ad68629cab2658a20cc1156a3264928b5a19fa629591fa92ac33b9a961779ed42bb))
(br 117
(k 6 8 0xbb2a26a932cb2dc51976558bb0d764a8c6baad031717e6a8734fd6e544913049bcfc23daf1755aa4559365186badb051564d94725488bac147ed1465c9542bd)
(k 7 13 0xbd3be66cb2c658c9196d99ac6818b93377aec77891285360ba6a9833555899354ef5dc3c9aa56778246a6a91174792e09131d0d133384b85f48936a9254e6450e621f6d5866687558951364baf44cd2eef6587315e4d93d2476d4ac5c1ee86ef5d93f11f48942bd2da3264b173bd471b)))
(br 137
(k 7 11 0x2aa3ae56c111b2dd2e5199e28c48adccb75af451982ef077b0636ff0679d761496a2355521564db54659564ac914dc962e0cf4d9d725122cb5ebdcb092292848c6cab4c895aac7b15255a45aa28c2a3552e8c9b096148adc192b73c848add3a4acc9a8c944781de5a915b99ed5758a92dca70eb5487714ea96790f5797e9317e1f49d5ba8c92aad8303)
(k 7 10 0x1272b8dbfc63c14919d660c5c7ea7e3f59e6088b95663bf5d62f4919d6c74145192e919d660bf5971f0cb28d3f1972b8d82de56eb8291f0739fcaca32ec5ea2ecb0bd4ae361433d14e545272b8bbadfad71226b942555fe46cc119e1470f46d82fd5d828e4628d831b41414248a5d238d982fd6591b28cbb0918d976cf48c5db0606ef)))
(br 156
(k 7 13 0xa38bbac8b97b0b176ef04962e5ec6d460819283d9f66a9f3bd7626b1714628d7a4fc95d707067a4d5e3ad3624a890ca92c8c46e4b0724aeb519de091a8e3675c94205364fd46fd63bec415962a6af9d6ab8383fa3eab20a928caa37d89582ae6a8bc961622e28e6b273ae0acb0c55d8a198a7332c12236cd58abb26aa38d84542c92c15d7074f8559d70718a4ac3aca38bd560afb548bb12b5dc3ddec1)
(k 6 8 0x1f677a771b1f677a0640e76d521618e5ec6df609fa8e46fb8193b226819134f8914d8fb51af5d725))))))
(br 140
(br 80
(br 119
(br 141
(k 7 10 0x10e4ca8c4f89333946cb1464edfad307ec8c7ea5c8a8fd4d8fd4b9cd96555352aeaeaa6aabf5a633d0f51af450592217414dd3b4d835b249dbf5a64fcd751abc9aa160e3557e8992c2ff42e7e12a3697aa32662a5653b83842d053e22a9108542cfd989292f62b414ed96bb)
(br 126
(k 6 10 0xa4a2ca35fb541ab33459463553328d625eb2c9985e99cafa9895a1c83a46c99489fcadfec31924edfebb09b5e93b579251765ec56522bc61af51e22c6b32c5786725d773b7f89187b9dabdaad3)
(k 7 12 0x1465dc145dbfc5d9f628dff25125282a4dd5fe1b4a34ce0acb0bf28df6d504ec4d465d8bb7f8ff1f68f07fcfdf685a8e4a22ca3105458bf2f53b3334c85a0a4ce527faed9613acb09d99c4c51c2c4a666bb83827d7e57ccc549aea36ac547f885a745d85dceda642d46ff9282edf682a74a49464557669bfd96276d314657c2dab2109b30cbb839ab0f)))
(br 94
(br 101
(br 126
(k 7 11 0x1431a693cec5d9164fccc9893b3fe2a3fe4721058c9d33458d727e363fd1f699ee3fd77530d36bc5c3dd1b5291b8291b8a91b23ed325815d1f3392f1b23ed31fe4faec4792ef7a98672ec972367fa2e4f2b)
(k 7 11 0x494fb41491bfc09d459c66625e9d25e2468babbfd7626a90946ff69c5448533459465d8ab7d915495551a65d947494ac91c85ff2706d244a3318afbec48bfd169089723c378a77faec538914d92e3fd160ae6d4cd1ed7a98914cc6d217534853e4853311e6d14aff95c6c36a6619c6d8a86d5d8a9c5522f7))
(br 107
(k 6 9 0x1050ff5d8ff6990f34d1f2520a24a6d4cdf61365da95054cc6c4cd76495138d8bb87c1c5381cd4f1b7d87fd3c46d2b4ce2a735d93f49411f3b46d2b1ac5444a95a6fd)
(k 7 11 0x2adef2518699c1c3388f05747b0c23d864db3d2264c6c2463622c67122f755bf44fc9faac8aa4a9d27f1b48992a31338a92546d462472727e97c84496431b4c837c6dfabb099c95071f6fd45855a7c61bf5ee4943fe4b273f43fc9d45c5546bf)))
(br 84
(k 7 10 0x3f592af0eb83855cfd464fdfa4d49a92ac91fb2b8db0c3f62ad71fe82933192a33ae0e3ac75c1622256c312b55986951864fc15fabf19e33e564fceb43e0e3dd1b2368f888839d6ab0d2338bac37eb14216ab579f6d5)
(br 79
(br 101
(k 6 9 0x20b15266504da7fc6c5063646dfeeb1623fd763fca0c6e0a34d5646c69a9ca0ccd0efd1566a836ac483a0abb2ae37350ab938874ddfb1715f8d9aa55a1646e0a23691a2c26646bb34ca9badff21)
(k 7 10 0x9b8d9a646d07355d6b115620eab414cf8d91b2372185abc99a1e908d3478f788a0e256bb0ab95b4dfa3fc36c1498bf41b5562ad1e2ecab42cd4558ab428ab2ed33218db142431342d1642c89aadee3f50b2227ea0f331fa83bfd7624b0512afd2ac2870595bfdd6bf))
(br 74
(br 101
(k 6 9 0xff61a44265febb0bf8e8bf5dc5c7b8ff8d8d33dd562371f3fd863fd7649c7faecb09fa18c931ce2a1cd4af72620c6ff61bad7f2b)
(k 7 13 0x519d67b82ace72b32636c32bc20c734c89942851c6e6abb023dfad320e7ebacf70733de571b18623da70f5388f5787ec7439c3c33dee8887f9ccf78d8f77ecad56242992168790f7e875a9dff2b132fb41d76c5099a421ccc348dfa8b0ab7ebdc274ff3dcc63983991efd61bae561aa8b3dc42cfb90a8c4ebad922acff09d7d9fea3445071fe91a2e3fcab95bf576bf))
(k 7 11 0x1af3f22623d9632cd57dc9c23e4a888bf2ed96f719231652415564f45f997496a835dd665d466efd10b44e362ac55cddfa0eb7fc9448dfe4ad56fd095c552385b557e46c57b54928af33ca38dc14519aa8dbfc7f9a6758bb27eaf8dbf5ae0e6177537f87fb2547252665789329e7efd25629d92314af6b8af9333f133235dc6df61ae5d9f72f176bf1865f915133235dbfd9721))))))
(br 88
(br 98
(br 99
(k 7 10 0xeefd25e5641aac3f51e25ea09fe26425a3e56fd41bac5b92250ca1a644badd06fb047a9475a1612144bfe56933387fbacab20a958eb7fa65063ed0b0eb49bfd222146d2168910ea51fe21d177ec8d3ecb)
(k 6 9 0xfd48b2c33aac2dca732caf8d841a65572112b6189b3ac758ff4bb4c1752eab4c844e0eab1aeeb47aa41271b858993f4ff10a4cc6da63f432c6c829fed36589908da9d0a659b442a5c87c1d569f))
(br 101
(br 68
(br 99
(k 6 11 0xff52a2c2de72908fd23ea1bfd0b1177ea1621dff2b49836c2d466710a2c6ff498ef10efd10eff51a0c242a57d893276b77f8a385a444c8bd575174ac91a0dfa21c5e932ff58e169f)
(k 7 10 0x3f4b248a3c33b543acfb7fc84479aa356661aed5518afa8c7fcac478ca91146d78d9051aeff69bbc0cb1b4d8d73dd4e46cf73f49147af40eb95a430541e3646ca31179c93554cf2eb3f51e48c2991649c6c43a8c5193282bac414998f9aed37f8872364d5d7072568bbf5aa9f))
(br 50
(k 7 11 0x20aa54549122a6d0854e60aeb24e8390575c5c85a6641a4675c84bd0d315535672a391a0e0d34193947c142751b519a6878abbc42d05518ff4152628c9310e82c6cf7bb89389d7da0c8f918bb176871ee275f6831ee4e60a8f8a84ed06ff106fb09f41899d253947c15d6c7)
(k 7 10 0x415d68f354672ec7d9ff2108f8288dcd6461399ac6e0e21c7fa2c7e9468f8aaf44e9aa20e9d9989ca754645483a2aff5d8fd3fda6455351773d273558dbbc458fd4151e22c8f0ff758da931d62348f8a89328d4b39338ef48c218fb0ff9c8d53a36c548a9f67e9fe26aa4a3e0aeb418555ff23126eb0ff4587da0d3a23487519271511a45d264ac96c854943a9576c7)))
(br 107
(br 119
(k 5 7 0xbb3fc7da3c7da1e3fd76b709d7d8fb7fa8c26e167d89fa4efb51b546993f3fd471b)
(br 94
(k 5 6 0x699770511f25176699054c91f1b13611e38c6d561068513a4d9c57707)
(k 7 11 0x75bec9f93f8d8ab46dfea30eb46d363ac3190f1b5185d2ae7f9c557071fe478d326c479fea338a943edfe5b92b4fe3626c38aac8da8c55cfe0f151264d87dc5507558918e68f20dd626c4fdf6a32568b92b8d9079fbad12d5093a8d564acff698ab26b070579f55615536a2a7d69947058d855c6c4c96ed38591b264b709fb562e1f48f106850fad59ac1c264a35592b2a72747853cfd358dc15d69f)))
(k 7 11 0x3545585ba44c98dc8423675c149fc55fe25715479aaa9106bd1213f4459473f7f89fa1ea325625c6d9db4daa15e9308958d1387a8c3550e9db4e361469d23c579a6d50a34e8af6ac8413248557958591b676d36abf45193b8391347c3c5d9469189ea7298a8e160895ed05234edfa1773b1473583c6d36ef))))
(br 100
(br 107
(k 6 10 0x3ec9f2367da167f8ff2653e46d3f77adc46ccf3544fa7642af1229a88dc5475b54e2a921e22c909229f3be361fa8b2bc578891c54e1c4ef4dc6df622ab716eff09f8abf5a6bd)
(br 95
(k 7 11 0x16e3ae0e6acc43f5524498422cfd3dd4e3fc455f61239fbedfac75183adff2f13f75c1cfd549c4759357d87fbad155b875bfc758ff31c734a83ad6e51a744fd46c744bee4a3ad157e891851cfd234ac2dab21)
(k 7 12 0x6acfcfd3dc1473f548fd28d7b1b1152548951851cfdfe4d4958dc8426424e36fb21ec35b84fc6c27e36b713a8dc1d7618e2dcbb31df62ee0f1b1aa46df7210c32ee0f0f1762f5a650467cee36fd4d9571f641d76910c32ee0f0f1fe6aa3634c9dc6d22fd07dc95fe2dc92a66366ac854eef)))
(br 84
(br 98
(br 136
(k 6 11 0x2167d8d3959cc4b905678d729e7f1b2362c73f958898e63ed5c3bb4c3b87d4b99f2b4c8fb17c2ca5485a0c0b29520e7e67cacf6ab12b559a68f09b1ee16244871ec4ca0df6c7)
(k 7 12 0x1611a6911d66387f98eeb3ed229085b3acc71369b8ff4dd1329e5642d3729e7e9119e1d677ae853bfe7b218da6430d230712bada7e0839faac33906c77d92310633cfd8617f3729c30a0c55a3dd611eeb1d6cf08329e7ec34889f98efb1fec3116eb055a6e6e539ae9ec6e42fd))
(br 107
(k 7 10 0x7fa8c858ef1a651c6e2a10b9ca2d4ab70fb3ae2a1471b52bf47d9d6d5075adc89aad2228e6a20ea31f64fe3677adc7d9d648556fd8a9f41fa83c6d363f48d917075590714634d06a527e2248f75b5428df68d8fb28ddf155b841cfda3a2c51df6a33ad7e71)
(br 95
(k 7 10 0xa33dc4a98682bac619d6146c33adfe3adf72f0a338820ce33f75c1c23cf7999479f89592327f2b3eb0c479053ebac9592b5598efba08338ab45cae42fd18e1642add71f1d6c78e830e7efd3ae5611f5598f1d156859f663d1c2ad8e75cad4a24e75cae0b11)
(k 7 11 0x3ac7ba3c9089fc1cb775bfc618a327f111d6519c49cc84ea04ba8e6a958a39fb0d231b3541c6363ec7fc860a10b3edff211168d9869108da8d6e718a8fb28caf6a915484639473921f0707d1218f99efb63bf46995e4558f1b090c2ca0bed8ed54d8fd3544cd1b7d87db5546b7090b56163f5f6c720e3fc959f6c77eb0d2aef))))
(k 7 10 0x1052eccb1d6bf1563f692c51963f4eb5f85dc6df6950d32edae658bb17651a7c95976955f88f12e458bb4aaad8b170a5959763ec7ba463de627daec50cfb5dbad2a4144193e286f73ed7695658ab26ccb1768319648d763ddf74916e19e732167b558a50e72317e7b5da558ac7)))))
(br 100
(br 107
(br 146
(k 7 12 0x41c46e0ea30fb51afc518cf4dabc57846df68587fbed131330b5fa86428b1a6485d634c75afcaf50a7c5b8fb48d5eef099c2d1675890bed4634ceb21eef0633d8ff8a90b75c856e951318d833ce71b23699a2caf7d81fdfa9b0fd8da7c21687d4d364eaddd62bc4c92a4eadcfd3fda6bd)
(k 7 11 0x51a0f29282fd16e1de850b77d8b71a69977ad63646c751f669ad5fb211aa8da2a41e521feb709b2dca34289b34ca34cc6cd590a546aa2a3bcbd7e91b0bd75c1c6abf65210b1b075afd0a4acfb8abf4859d6d590a8490a2e8a851c55aa1de8b1aa5ba9c33e2e77a6c1c49529e2ea38d82f4994f9df1b05ba564226e2e77b561612a255471b0d52853e13615d46b50c6b74a9295ebae0f31))
(br 119
(br 80
(br 144
(k 6 10 0x4da15771b3f41175d8a78dbee8a42e6ac110a2ecaf4c8fd2365f95e993d903678af2fc4cd7e1ed5efb34c7fb0c40d0b4e9614ae36236637faed83251035f8971033da4aaf305a6d5)
(k 7 12 0x5fb548d84d9773b8ebf4429aa43cbd3d84dc3c5e89b57c6e461ec81a1c87a36632f583250d321683aee361a72517707304245455dc6e07310bb8d8bb838bb87860c9448c5dc1cc192b0c609aa48c32b064ad37e89199e2bcbbb4c9442c6c2bcbf928bf91bf429d3a428af4d9550f64714992aaa5d5dc1c9a846d165d90b35116452f64ac1107579075fb560729))
(br 74
(k 7 10 0x3551b49481848aee0f2904caecb78d9aa33e4b210bb2de36126b73545dc6e161764dad52509b2656a29c9f26d771b092a6d8e2ec4ca4c19c5f639575bcae9b8dade060fe9b2ec27d332452d5dc6e0f31)
(br 146
(k 7 11 0x3ea72a0abc87a36b10b78d863c6e1613b968bd48636b781cc4cf0c39c91b98c1c81a822069f9893113ac11035ba2642bf08bb05766986097b4519e838cf388713566a9103eb0489a0bf63620eb15048d98613a4c9f576c1878b72627b26289262712369888b1168994b060627457a645a4772befb4e87d98d222ecd34cb0433e0640d137d85ba4c458e6fb8d9037fa2642a7)
(k 6 10 0xb1097c7daa47a36a769bf43066a26d0a5ac84039a2642a78d8c713653b54498c74dc6e168384744cc856e26444ade3683a6c3065216a898da9e0731))))
(br 125
(br 80
(br 144
(k 6 11 0x1312648ab042eca74693605f45936852567b1b1378abf44c89928a7fa8e2a2fc15ca71fd16af3d84eafc45abd1222ebb1fa99932bf7585d8c64dc6d9e13a7f88bafcfd42ce68da2c42c635daf58325)
(k 7 11 0x26bf62aa90d58ea2a17e871762bea35f98e4b030fd28ceb06f60aee4abd0bb8d8939eebf125a286f0dea78daee2e091a2ebf51c940cf5192a2b073045d99f1b8193f09b819d68dd44339165d94639d148389b8dc557b31))
(br 95
(k 6 10 0x953f5151022253a639150a344c0d2a40c31d13153ad7b2512a10245b04a998e4cceb7fa541d6b70c6b0a8d3a28d8e2dcafa8dfe8992c845e9aa539172f4a8b1c6a92563a246aa554731)
(k 7 11 0x3f44587ea2e37212368a91b90a54519fa2c4c18d92a4551b5e89fa24c108960af60617a1fb1b45b049b9fe9f99e950c34e9fe19f593fe368990c945192a5e88b909ee1371708b9c4d52dd2226642950c639946bd8d8b71cc5ba7e67c6e0731)))
(br 131
(k 6 9 0x206890eb40d4695146619767e8c3125519ac276a340aec619029b818a91fa9faf42662aaa95192c0dd6a1060c2d4635576284a9a7c4f92951af5d62a28aa8c9b1373714e5b8c1519514dca60731)
(k 7 11 0x45d4626222a8150a8e4213abd75c940b2cc525585428b90b540d549542a390bfc609aaf71aa3ad15304d550871204cf3ac40916c11d74308b609d67d1164d88175a864a1d64d916b71264499e94a8c284a74584d5132951b066303)))))
(br 96
(br 98
(br 119
(k 7 10 0xcf17e539e446d6e990994ed6e8dc845395e29d6f290a72fc8dade5646ca72dc41506af9cbec1fd2746d3e1332152b2c2425892b54c14fd4b8fd21f391039ba361ed1b32dff214f894c0c26652fd2424a5fb1b53b4c40a364150f46e7220a4153f3927a53d2b525fe999082932181a842454eb72924092b25b492073d90a6652bb)
(br 129
(br 131
(k 6 9 0x29ccf3c9328b2ec8e932ab0a92666e5d8959574f9533755c442dcaf29d1629d7629d3708a9b9cd5729)
(k 7 12 0xa7036aadee44a3ccf040a6556bf26e4ca7c55a6e2fd02549474ad37a4c44156814f89f2fd1627c45afd3229c4fa0c27d0645afd522bd373fd1b44c842bc54a9e7a2dc2a59ea79588b0ba835f8b723645abd132926e15253b3caf8d89db3c525614c9531d558995d8459642565fa9eab908ab2fd02990592867aa926e11620d425955d2622fb))
(br 84
(k 7 11 0x3ac0e227ce6499de361dc8f24c8375aac13f1b90a724ae22d3075ca415f0f8d87723dd73955c1c699562372b888af2fc20e9e4faac5fa36ff90c4c8e911485060ea44a2f1d20a8bce5265f839ce449882cad0239c859e4ad1d27ea4a57112868d943a491b3fec249ca1ccc4bc6e56505059cc8556fb)
(br 79
(k 7 10 0x7ea36cb236d31497ea0a34cbb21682a0eab8ba6495883a262b32d95aac82a053234cf7a4c448da162ac45da655c2e3e46c4d636bb32e0f392163f5058d9fe03b8a739a6636ab216558829fe778db4c225fa829fecb8f8992ac3195632cd34cbfe2721)
(k 7 9 0x17f130ab5086514e55c16722bd1233c8119f1b1062f91b3b97eab4cbec112fb579a60cf392929c91ea5658cb2fc772bd760ef21177312227e8654adf7494a41d66324df683ce55644c2fd3244899526222bc8da9c53926ab9cbec5d9d6888bb2ae521b4914cceb9cc1d1717)))))
(br 80
(br 119
(br 148
(k 7 10 0xd340ccb23622e0669851d2c89a067b1128b618ff41d969119e29d036983f52ebd65821ccf0361cac6aa3669844c944794f2b61c3c1a90a33cc33b92743d0346cda4ad035e90f20f1520665c948a40c456064ee0ecf26681a5687a0ec30f641af53a2668187b95c5642bb)
(k 7 11 0x1151770722b033f48a89f47883b0cbf20669a7e6e0bb83c5636790bd8a90e27e6e4ac9f8d8bf28cd36aa246a91b3565634d3e3f50b41d769911b3553246d472370f0da40cd54197b99cac5190334ca36789d256ff6191b1a6ff4fa245d8a3a7d2b1febbb0895c6c85b56b299929171a67d91581cdc4960687a7432d3e26576ff1a627c5f834a2d9f2b81b569321))
(br 125
(k 7 13 0xfd1d62ee4f3115652873065a963a45d7667d24d2448852929ea941fd1b55cac9fa7a0e65597e565faed332124a22a6ad24e20bb4cc8490d251a13331095cf533211372ad4a2ae2a6ad25fb030cb23eab156bb93a16157474ac4caedfa1572b2923fc831f532bb90af48e8cf2ae560eb95b3daa9e882cae42a9)
(br 101
(k 7 11 0x2ed1b073f42ee0a09995c95ff2126a41e2e4151e24e7f34d5620b371a6ab46c34cfd4dcf234c69a9d0f17888449331b0368cb3344cfe69aac8d9d6698d34c899a4bfe429f21642ceb25655c9e0a20e959e4897e844c944cc2c92c144ca92ff90895bfc5d8671fe570512b92bf43fa36134657ec1e52bd)
(k 6 9 0x4faec54bac2ed11358a326a4a5fa8b2eca19fa1e5299aaae630324211a38952ab1268b8187b86781aac932667589381a2e5612181aac99a063fe428b12155bad3f13))))
(br 101
(br 68
(k 7 12 0x132ff1fafb1f698c140fd94c7447a3f39518698a340ce56317023e6241d0594d1c0ceff42c7fbee4a1f6638a8fb11f3182ce546ef07e9d54ebd0eb0a393c6c75c1c69a370b0ef8d9462f5d669bfe4a22e8d8d311f4ec9ceb46e0a14669a751b85875a366b1469cc7dff259087509c956a7051de9a95f1d4bd7e8358eaa385c6c3a97a8a91328ceb1338fa26d382a3e629f)
(k 6 9 0x2721eeab9586f2fd771724e83a16bd09951bbc7f8ff34840ce43dd5653cac29ea3378815faee2e41cff20e7f1397fb4c22ea39cc2d7a0659c9769d1764e418d1a5eaecd20debb4ca8ddf25))
(br 95
(k 7 10 0x206ab28c5551581842daaa32edde990998190377899206a7033a6606ab9583ed031713a40894a8d1a20533031464e89d3fd294cbbd760d303176ef103958fb5d881a94f34938c94474539532b818539471320ea9759033ec1fe9929e561470b40ceb4fc964220675a7c16e8b8185bc0c9f75a9c40cef22641dd6496169fa990394877bed0b6aa8e6289)
(br 119
(k 7 11 0x4ae063561f294846184ca4483818bd265035d869cac61c3d1242c32912fb0489e57669865225471b2162174f5d9a64ad870f9c87f9646a93a691aa7fa64829c4388ff1ff033ec59a48fb34e72650ca3ee0a3ee367fa2643250f246e7207dce4ca594a4818b12f62a2dcb134cbb8d9e440da65da64fa34d0322a4548acae07291fad519e1aa631d5f6518fd69c6d1331)
(k 6 8 0x791155b9157ec0c42e2abd1fa2ec599092f3f4276927181842932bb5ec9416e33dfb031fabd988a0c942dd165e9943acff5665698c164289))))))
(br 136
(br 98
(br 84
(br 131
(k 5 8 0x27d4228a9eb3d6a0f6af29d374d88b19e949ed8625a9f25b2b1519590f969c55703)
(br 125
(k 7 10 0x4b99e8b18e55bdc33d3fb0a569ec6c4ad56256c312b9faad2e157414154a18f394f59e6717e2369b638bf07f95aac95956c7528c729e9f94995aad2e1cc8d98e9b1024752b8da4c9694f26e728e93327f1b6b92d95aad9e9927e818af33e6e33d0213d81a7e4cd392d656cf8d822e6ecf19f032072b1064e485a663fcacb33f5592148d2b1363dd076119e7bd258e7b)
(k 5 9 0x1570b0a18cf3f19e49cd79fc6d5646d864148f69c7c2ae167b89b2fc8f17e95b3e0713)))
(br 76
(br 99
(k 6 11 0xbba1a66f71234d84dc6d563dd971f0a797f695291f25b4f2fe462fc0673892a7395aac2faec55a0e7e4ac8191d3992d41aad9efb)
(br 129
(k 6 9 0x16317f231565fa945f94e4752b55b3c9588f1fc9f4d8ab22d7e2dc3faac9b2fd4a29cbf0b229cbf42aad9f1326e2561fd3f37558bb0b74586755cdd2a2fca9aac38aed0307)
(k 7 11 0x46cab236878ab2d672811fb490ab2ecb5176a5145fa252bb19e83aae1e14a67bee369511341d56226aba4844d2e67a0eab4f8cb1ee43d1b33916ab14a83aed2a09135d9669ad415382a95ae25df683aec4b451529134b88dbed9e83aad031708593f82cadae19f1b09f4b99ed38fa261569712ebb0ab5d87519c9fb5ccf27ebb8da544b8bf9185f1ae1ecbeab156bf9f88dad435e36ab67a2df721)))
(k 7 12 0x479971719e23e0f0319e34cbb176cb8b8fb33e0625c7da948984595f217d8cf819ec45c52cadfa7bb2c22cf77d895b3d3f81996ab2cd242371f7e8fd8b8fd90895b3c23c7b19d865596330cab5dc1e07290da83887414ab1237db1c1c5f635da648d07126919b5971707db1ce247cb6a7afb2cc867232d0f18ef708363bec52c0e92b1)))
(br 80
(br 107
(k 7 10 0x1570b20a5aa64758eb7ed246587ea2c39bad7e264879faab46ca89fb295da541f68da2d4a9481f6af408eb3ed0555a664a1aa8fbf42bcab2c87e936812ad16fba4c843ae7e456621371b41c75bf67a26c4dc5445536eb1338ac1c90a1e26dd70505d9a72b8a8cb156d352827e564da3eb575bf693171464990755907156fb8a9aa3ec26ca334c6abad0e4fcf56aa9)
(br 125
(br 84
(k 5 8 0x1865586ac0d9f1d039ccc2ad9f033ad7e0cf033ad872b236559aa07b11e9367c756b3d)
(br 129
(k 7 10 0x2547f0b28d28a176b13f9fa1565d97f31177254d9e44786188f116d55f9647e87f33d7e679586a9d6bf0fecf09650cb2ab8e82c99ca322e679469d0b2ab5dd245f95e256bf339061fc3fabca19fa5f26d1b1eea7aad7699)
(k 7 11 0xab132bb16b1b1865d8995fbac1d6bf2ecaba4bf419c4e8cf2ad1657c7475a0a67956bba488b116af1572b1568d899a5e9f97c55afd16bb4cc8419f1b3ae561367928a4867a3ac4dc864a992c61235296451a6c7b8a57e9d68ad4d023aca34e8b155d257717)))
(k 7 13 0x9899e13a632add70324e4c419d56cf819d72b0a533e0622e9b2adee40c54c150b1172175a7c95a1627c8a899129274b295a891554cadd6152ab26c92bac9e95257e2a3aea32b136a188125422ceb2ace22ad3b49a88cf2ad531d1564e943125a29d75126d02bb81c1c1fe2a49e160f3497e834d57153ad1b0ab8aa3675a64759fb494f90b22c416924ca7e42292839fb2b1ee83aee2ecb)))
(br 74
(br 84
(k 6 9 0x75c0c6788f8e9ef4911d4add623b0323a5abae93070ea2c895aad7e4745acac31e3a136558f6c795afe92fb24233e3646dd63ac6aa6c85a0eab2c91b42d07b0823cab5abac6a8bf2c8eb4dbee92d7)
(k 7 12 0x15e75156bb1d655a567b93114355c760642ceb116559768ec0e0e4ac4daec4863a95976ab29240d2350d2b339474c4ea3ac4593643947310b52fd2576c77dafc41d763ee4249c9988aca5d707958bf27d1f24af70ea41976fb63b2c4f636839fa0fe3f51675adc3f6528d8fd0e70f55aec87a3642caebf6623f692b5959252172d123a4ad642d7))
(k 7 10 0xbb13ecb0bb8187597651aac51a053ebf059818ab3541fd57052565d869c153f1765ac490a064ad962162ada69f6b8bf15e9b121758d33adae1a675cac75c85969f0bb24240a7d7f031760ce8ec0cbb1d6294a1bad76c75f9176b9c53325))))
(br 88
(br 98
(br 76
(k 6 11 0x2364598f0b09326c8b27e367f9033eccb63a24638d744d5646da618efd4bd1b7da5c46da6638ff65c8c44d2b458fb10665cad8eeb)
(k 7 9 0x1233ac24d8e4f9868916a18eef8288b20c675483fd1b77b4c7db1d12fd2063ee0a758fb1de63c2c759258d98f059c88dbbc75b1c44cef8d98c4593675cec758fb3adfe4dd258dc1512b70c782a46415d642c2361634e0b31217230c782bae7227c3ae0b371de4fc6c4fbfc7f89f85b1d12cb))
(br 107
(k 7 9 0x7fadc859fecb0cb7f8a913f51bbdf71b0d382905658eb3ee6e42e37311322244f56a82a66361a68da243ae0b490ff5aa0a99658cb42daaa10a4cae0a1f67fa654211b34d330b176519a7059887119465946a18a865a854b25)
(br 101
(k 7 11 0x22a6ac2d0522a356160ee95b1e0a992168290b415324ac9d1fe95b4e2b252160bb8a9d6ff0b275c169224675cac8d8ef7faec48e36829fe9f4ca8434e161166993f313ae0a34c45bec24e7da2e6275c166e1229590b4fcc636494fb09927e630b6388b34c418eb4fcf46989c93ed38ac95fe89)
(k 7 10 0x415128b24a911325b93127f258dcac46d3209fc95fe8da6576a107dcfe4a34cfb0fb9fc9428cd344933318d8a334daa46cd516e6a8d54cc9416f318da253612b69bf42ecca46d12a3052c0e92d50b51769fc96366aa6542ef))))
(br 98
(k 7 10 0xef3fceb19e75c0c7599e6b8e67fbec8f8d377a2635cb0a7a95936cf7d8639aefb48c23a937db3d6a31ca747e0b1b236758eb19c0a155b5eda9ec6e3e236cf19e8b07b7fb0dde19e812c2ab10240c8fcfd562accf25641cfd8e6723a2044daacc733abc5063a2accf6bc6df6fd)
(k 7 11 0x9592b67c0daa4ac4595f037ebbc7eb5c2d5ae284d74e5464bd6e2acc715e4091555a85fafb03fd1b5a94ab716afd057c0dfa27eb72d63650c9faddaa95778132952863b1b3f429d6b397d8d32acb50a18d91b7da8c116ff5289f9d71b4aadc3ae161365589551ad636fd044d46b550b55af3d))))))))
(br 126
(br 140
(br 98
(br 84
(br 101
(k 7 9 0x14a55a3c4fa2c48d1644475c15261d47958a9c4ba1e3adfec32462adf6c72b663852d0447ac4f223c55a5c4b88f75a4d824a499a3d1623ca511eab30def1706b93f3da08c146c8b5884bb0444c6c8da2e0b21)
(br 97
(k 7 12 0x3acfb40c8ecaca78eb06729d2688cace658c819ecad03d95d7e20d5e53cae4729056e825d294ea28efb28f2b56cce43cf747d06ab13f27f1d126ad7587b12e759dc75a0c18511484f6a795bfc2448a9d652cad7e223477d888a1c978f88fc85361741dc88afcbb2bad8949d487a652a1cd0307b398bb2b4854f1b)
(br 117
(k 7 14 0xff5593f305271d0ba7f88e974489bd9e33cc726e1967ea749c149191b499fe2066f0cf35ca79fa4d2331e629092b1235f88355c741ce52d7608538de4a48f49b5c35cba7b89b29c9f87bbfcc28391afc41b1e82991ae60855afc48a3ca0a6c5593647926d79b91d4a87b932bf2acc141a9426c8f6787b91e8363847a454eb1)
(br 125
(k 7 11 0x2bccf17e538d76785fa64cf4d888b3d271b11109167c1526b908891d60d244c9264b97c953a890b3cf71ee9b11d444e71f2369389b9fa3e93339112e5ae19cf723a82abd1f41aac48ccf4c895528888955299d562c47ba6506c7)
(k 7 11 0x27c17536479ae632566b9cc931374fa566ba2c9fa4214a95958269dc67a6c5f3a89b23e5f223374f9214ddae9921e2b3054453e0e67723e566bccc31d322c45f91563a64888b19490549c5d3620c20e7e23c836095f3320b175584ce229f129445059babc47932bf17e13741ccd3eab1aecf4588e8af94a0b2b46c4ca6c82a2267882cad1b4988f58a2d4f03)))))
(br 99
(br 88
(k 6 10 0x1332b04b9de56454cf41aac5751e1ef574acff2568b0f748e6e1268f3fe574141bac4955a2824c92f432dd06fb0919bd16478832148b4f86f22c75c5d26cb)
(k 7 12 0x7dc44919563ad2648c91a2cfb8890305d7d95343916ab2368188b46d9632dd6938285597649c5c5d887559262369194d3647c9423e468b09521ccefb2461e46f499253ece648d16cb52a847d9d65d8bb0bb8ed76629088346c24e563fe86eb3ec48d767d89b24c7da828375d8c569057da1c558a52832324dd73717620e0b2150817e9591aec1063daee9e9bc0c47d3f958950f68391bee2299))
(br 129
(br 88
(br 83
(k 7 10 0x1cc911229f14f47a2c53c94bfd822459e3acaf23ccf45855d653f5d1062dc419d66099e99398b727caf33d165928e246b24ec55d653f2113e27d2657522418ab5689db4c7f93eab428b91054fa1e733fd6e6d)
(k 7 9 0x1263fd3e27d56772529b25641ca533ee28f049adcee22ceb2bd1e34c4f916af4d88f11647a7d57371362dcab33cee12244a6d3eb913e08f45cacfb5b89b4ac9b91e8b3ed5e28e8b08b579b48a89960a7d563ed9e83))
(br 136
(k 7 10 0x6194e7b12b3109f53c8ca494e4aa94558a52ad162ad4f370bf4a94e176ff4185911b2ca9c4599f490be5288f91a54b61ec22d4b49156959ba64488da27ca7122999889927e462659eb91165248626f514f4b2c1)
(br 130
(k 7 10 0x8f20c47a9c4ad29a4d8c3fcf64cc8426d4a2fca74995629caf4f94715653a945fa4d173706d4994a1565b915214c88f2ad064ad3327f292367fa526d164509224cc854e133515645b8a751d1629c8b1bd261329f55d766ec114e4c9474d8994cd3eb9)
(k 7 9 0x1232769f2ec23e76d72369bd1c4595e5b9560de5ba554e244a112b1bebac1045525828b10f60a55332913e2c669cc43992233cb7514c8950a5a48a52652b635087720c750992dd24489435253245164265fe14e6f94a55831d))))
(br 79
(br 105
(k 6 8 0x48c58a8247e0b1b19682bfc305962c4cf30557170c148d323dcab588a513247956c18e88db060a294a4b0531476232b)
(k 7 10 0xdac148490ac43fd6222d42305214cc1414eb13692b110b983a4629441e370590911414a512388a64494ee222951fe995f8438e6991ff1153b044ca0a48e22b995aec2e51b306662ed4e20b1b4591b1fec12c4588bb25c8b5093322d13059090722258973231269183aa5c8b99b062ecb))
(br 74
(k 7 10 0x8bc742ed1f45e52888948e72b3ed5e750698fb3ad271d0bf49a46bb8b823eeb50983291ee44a4648c61bfdd61fe39a9cb760c742ecf623ebb60c46569923655a822ae2e3dc9b08f156671ce3e126ff1413ecea4c9cd831d0338e71fbac4656a5)
(k 7 11 0xcb0c133d4ad31424c8b1b4ccb3ad2b58ca42c59661a3c0ce6b91eeb41ca55085d609374ac750be47ab562ab0ab50846eb259236558ab46e82a15285d96e6797eacc6cab4c8eb19e539971b0ea41aad6321))))))
(br 119
(br 88
(br 106
(k 7 12 0x8927c22d420fb154f41b4fa1f55f414dc0c998c98d845a0d9e28d8efb1068f91b29f2b48cd64488922cb256d2b06da0c6c418b61932f45cecfa1929728c9313225d926b5c89da0c9314649c6c5392c5e9ac456428b5089c9f451e569da725911f95941a3aaa6d132bd23e1f62a48d3b9ec8536d321e6393346d4613f3313f17699414a53d12320d8e939a74715224ce2509455b5552cccd16cb)
(br 92
(k 5 7 0x123b88bd94a14678a37d96315f215d933658539334747c2ecde56d3149ccda705)
(br 99
(k 6 9 0x51c0c9188f28e9499e56c30a341992fb13b459461272b4ecce8daec20df63ed4620cfb2468b6188322d76ad24645447a8f23929291272b4ec94a8f23459414ec48d1541d1df6cb)
(br 71
(k 7 9 0x15acf1164d89b22d5e67c0c45a06137418d88b25d9e273154f55efb091a570333881a6cfb51864ccc5ecacfb5794740c9cccc2292964c8d16c316330c5b879173ed1b2361c5833351815eb620e8f2746cac8a58b8a554ccd16cb)
(k 7 10 0x13649942d31a6499424ed365d2064988ad05365048a94b5969a245095a087ada9da615b3d45537231339d89b08798a2a93a0b2c32516619a608aa28a98a9f5362ecd356849a4664b4c64a46c3192bb50854a4c8b2b443a8597291861f43046d3e9ae0634c619a60aec334cfa8b0b2bb568a312345b0c458bd4a4d6d310636869a0d7a45642bb50869a366b47c2eca33798651d2945a8596ff)))))
(br 93
(k 7 12 0x9918f051fe69af482882d1d455054a6114152a0a8918e3191b31d325e8ff31e0b151fe1b49549ca42551226652113631148395e24c9969c860ab92768d84accc44c6d7a1bc7fa6422636bda082074795a76ff09944ae60a2844a96e75089519424cd1f4aa341b4de990a74491f4a942bd94b04539725094a1fe63a95124ec50973331339dc6e0e2959e29423f3b8d9fe94a9c94a8582c9)
(br 103
(k 7 10 0xd51ab234a449917031238d92363bec22d0348e522b491a6d8ec311b2664fe068da4df62b482a45a6b92362a5216388b8184dae4ad69b2407dacb55296b91b192828c9948d76aa2e0623d292b58613ed51464f9054a49db554f4714aad13b4792925247cec296b29dc6d4ec96988da9481a67051ae41b54236a745b25f6c1)
(br 83
(br 105
(k 6 9 0x354a530c5693d529aac9192414c94786f2944f6b247e76c98d85092a9928ac994891a2c3995b43c6ca0a0a94cac30a529e84c96e3f3b6ab042260a12144983054c99212c4b91236b25aab9)
(br 97
(k 6 10 0x7b94cac4a5233ee7ea304162aa13268a7f83dcae53031924549586564ca542af2b227e959ce8a4adfe48c39cae52c1)
(k 7 14 0x4546bca4bd2820c197d545489960d65aed511623c27e3694a44b245265e16e891d6c2c16aa2e662e48b044c157235dab3f17a35daac151915146324a114a1cd92c14797333578909828fd6464cf4134ba324e6355129ea2b4115a64c8e36fb16e5099222caf3051e4157218252d067a133412b228e82bd11e7fc162a55cd705b5b97264984324d64d8c98d8c945a441ed0e64a8445b065303)))
(br 73
(k 7 10 0x82a2ecb117112995cb4c32d4ac32669fa36fb0d75486bcfd224cc8da6431e064cd1b65895a54cb61aa66220a9fc0cd31a612b3199b2c3550e64c6d4329082a2d033ec2b6531b5f929415860de459330328246d3394a0acb081a57294a9058f863c1542c31aa2b6362dcaf82bed5315)
(k 7 12 0xc1244ad252acb5c8d85e94754d04994d8994a44cd5e5f96f05051b5d82d545c0c4c89b5e8d5264bd60b4c2f64a1af1ba086b9bc3548f82a528b2528289f5eb04828d529516414bd37a8666cb06ba8ea918221c7535d52d52644d8c7a3893a66d52671b6baf6824cc5f9335bb560afb0c14c864a3ac77d8d54750520ac145c6391d4b8d529546fb65905294c90cb4faf427d831717227ca360a65a71f))))))
(br 101
(br 88
(br 99
(k 7 12 0x28c87a4c8f24223755a9a249091b4ed234dcdaa111b36abaad050a7cda48d7a23e5622aa1908a99272b115b888a9aaa190c8e9e4c49894a49cac95a6eeb28f23aea2c5e8934ad3b277435292b8a841964a12de8f91c9417723a791e35505555474e53b8fbec4989f2565d93e93758479cc8fa8c43e861c656935284faecbac7e4717)
(br 139
(k 6 9 0xd30e65cbdc2e4d55d9ee6f1a65d9531f14a60c3c294c1999ee16448aa5d6294c187a3c2e452a46d59e86abae3e304eb2ac48ca51bd12d52e6669f)
(br 144
(k 6 11 0x246d51726a9bc5485d9bca982c7c30ca75e8bb2be82a2459107a3976a145bfc22b534ed4747e0a509566a9729f)
(k 7 11 0x4793e4b044d1d1e4cd3e5d08b478999aa8b4fc8c2e45d89f99b564651e3634c9f839ee09f828c134eab338f9bc13f472ee4a4e586ff1058a836c6cd3a38d38f9314445c9a645c140f28f2e60aeb9987fa2c52a3c4f9fe478479ff053554e895484794e61d1c69c8c285163dd4e61bfd7b2b))))
(br 84
(br 123
(k 6 8 0xeb2944423d1f45e671d2524ad7b1518e0c34195847d05394f62ea518e4cd398b89330453929a7cc42266224d4247d065705)
(k 7 11 0x879d68d8bda98ff90d048d98efb12b828b7948c146cacaaa3553e1d57e8b5eccc5e9aa8e8b727c4b9be0a12ebd23ac77d899b062f1f121a08ff46cfb8283adfe87cac75983179491d414fb12b82a52c3095bad83178fa4c444ff4a61e4a50545dd622a94bac9ba522f51e27dab334584993f0522224e527508b1468f4a66626695ca61ebd60899a252945482a8288a532b13d6a88982c8636a7))
(br 96
(br 94
(k 7 9 0x45446c47cccde45a3e9f11e23d4a47ca11f68f55bdc8f89f142449be36286521bc50a2dfebb0ea2ec8f3885462e3922b414a5423fc37d045da1f590df290791ceb228e531f4a93b46d2b0de3a8f743cc74311b3fd77230ee7dccd12a7)
(k 7 9 0x99a3f1d4448aa3f051864f9294454e1871f46888c7d4a9514152852aec28576ff0a713337a35129f82c842229f26e47e2294a54ea3dc4dd2b1f12b4ac4447d2b294682249399a7e0a43d332ec47bdc2571126f1d4ac7d4b17))
(br 92
(k 6 8 0x354c712182a7cbd2428b9177593e4a58e93117469176a850a358e2433345d3ebb1118b81bd428d24d8e2257af7)
(br 94
(k 7 9 0x4ccd321e8d9bc6abec7d90f31ca9c6cde4ad2145c5454e2a11e7fc149586f22ea715116a544bdc8f8c71064fbfca627c54d2363bfd161ef534cc4cd23a9d8c8a9c448dfe48e372137aec2571b256f7398735d9214b933177234591722d46a7)
(k 7 10 0xad1aabf2ec3fd7629cbb829ab2111a1ef175288b91b222eb95a9c29656f75f88ba5245d2953a3495a2ea55da5422d7e2fd263ad4e4450510590bfd769f037d25aa47d4a454bf4988aaac4ad5649a95ee23a82a4c91a4a7d91645c9dc152937a341be4639844c5d2645a9576c7))))))
(br 107
(br 129
(br 103
(k 6 9 0x45aa4b0b044497a29c8b6493f8292788c6c54891264a93991329044a7c2ca8ca560860a2552d514e22264a7dd62657619c911d69f2a526b9)
(br 93
(k 5 7 0x454d50eba8a7ab914251d828a84c94ac16a89924d11355734f0658d894a82c17f8a36a97289)
(k 7 10 0x1ab591167dc1445947290d5294c9458ff9085bb54a55497b410306bb050af60c96562dcb9758a0c1529082b552945b049b88b94b243ec75cde821d73322e52a98aa4c6088b3ae6e224c13ad72182a59e845d0426f1b9d88b1473b7fb249d9febd17a56583058a8509b45cbac5eb0422582304da5ec1460992276b73248d548a15ec5652a7)))
(br 94
(k 7 12 0xa10d59990608f2bd0611f6125f1b112d545847d1d2f39ccd4e25f1b054a3c22552d545ccd9efb13e2653646d3322e2ad314e2bc8d9fe06f97bed174adaaa7448454e71b089456366f2949daa695bfd42bb)
(br 84
(k 7 10 0x444529aa14a8a9c52167845b543262a225556acfd4ea30ea1129ecfdaa0d59fd062a4cc4da231b67bec648ea08938b3d4a24c9fa2e4fd179ea5245c3990649b063ea711e4fce64993328c9313f3994649a9d82cf6a9295062aeb)
(k 7 9 0x4fd924a4d560a9c14653b05d6cf1aabb053976a15291b51c3ed4315236cf8283ad4ea16a84f636a70898db3d93210cf518355731f24c3991d4463e2e62ea720a304b98bb3dd60ff64a0b1f24c3062e958c928288a0ac18da9da69f))))
(br 95
(br 93
(br 99
(k 7 12 0xa19ec8314a758a8a1e4650cf69512a5454a7120a1fe90c9451a54714683892b310e290c5437bac38a43234c838a3438a4c48ea2852254aa123a94a0a4a51a29e7dcc454622eb2a20c29594c8d32b924a6a89f28c1646d1c6a290a6442a4aa19189f10aa10f742861544aa997584951aa18a8a4a2445ea2710e250c954ac9)
(br 129
(k 7 11 0x9f0eb429294da544adfe55a52a1099a0a228295622b417f92306d468ea89256521f4287494fa244f4b2956ab044a63610b2b45450647297f8a51f413ec1a4a25aac91822542664685356a2214889fe91b567a123429b44489b91a5652b9)
(br 139
(k 6 8 0x49c1452ca3e7360cac22d9e3260e2249f12a7360ccc609922565208d318e6955c8b91328b255ab23)
(k 7 11 0xc9075415fe23f496ab044963a8894a50d5329363828ff64a84126898291f133514cdaab91d691888a34a52ac7f95699127295089889b91a644cc741d6fba8c449186198b557223f1d0738fc448fb54469aa24e3f2960a54a09230b28f85991b05aa1ff1548c4c8ab3fd430511522b237fb2499a4664b551650c51e0aa0caca0c6c8d8b982ccc505fe5c83ea64b96ac8d3f21))))
(br 123
(k 7 11 0xc71153060a94931152c1a0cac559522857ac30b98e824e8b1d064d4d1e8b8b88f091308951c4eaab2e55222a71112b914a919238ea843991e559729111ec95e852cac4753723246c963bec88a3a5293728729829230ff4cc74264c9295434107fa8682a9c14264b794a54a08b7456524a47fd0445d4e0aa9959052ac475428d0959cd42a509f13e9b15a8b919434ac15a61aec8d069910a5062a52b258eeb)
(br 103
(k 7 11 0x1169155aa5230c92acd59fbec948733060a146758887328d9227cd513f05326420e69130ca311626ce651b257b1b0999d489828ad88a5247d238e83ec6cad6485cc14c990bac6a90535572182d50a74488f2ad525cc16aa153051571156838d0c2ae86eb08f99bee3a4a475ae494c6d9303)
(br 83
(br 129
(k 7 12 0x1d7052f4a550993451f675ae45c8a527d424151147582ab11b48ca5a0a233d0acb264646c8dbee83150b92850730556475d62b4c98d84895a60aaceba18428b2b71927fd0c1165d98a46246914c4a136899174b77591260d5e5729)
(k 7 10 0x91ca67e2527fcad5ec31922f666559aa304b922ed55185eb24b957bec1929b518649cd860a2cfca151b257a30482a4445b247fa7e424442252a4fa4c2a4ea829155e8b913ec1559cc8a8bd2628aaa4e6c395c6c445293a875112b94a60a11b3fd3e52d0427e67059087fc744ac44609525ca2b0522a828730e6c34aca656eb))
(br 73
(k 6 10 0x142950888891ce532b4a93e2528ab258f1b06ab051d2b52afb0569926d508b9256624ad0535495a55821f68dd041b48b9ba570525729256569414153e4a52ac11f694b262b03)
(k 7 10 0x31c4c84c97a649ad162ab4106ba0b25370320a414a5a09414c89f266a0c0c294a1a0b1d92eb0c7649aa206c92a6818c928e9b8daf4d512748d92c7a092b17a81c6cd582bec27d321cc91b1c415528b98ea37d8a53249190651a65d71f))))))
(br 125
(br 92
(k 7 12 0xa929c51cc963aec6a9523258ecf10a2bd7667848d0ebb33c7b97667c7467830a1d76d54a891c7441b242232b48d32bb2220c29b64b3d8e0af41992a733d7b510cf8e9aa176d54a833ca3053555213331125a891f90b258e29c67abc48d8e2bc64c6d9e474917ba6d7a891aa4acacc943dd0620e8f056388f33c519253c891c950557a0d7ab1)
(br 83
(br 106
(k 5 8 0x23ec1177171828da7ea912f51d8295a3628d2b20e7e254b1a2576bd)
(br 141
(k 6 11 0x111282294448e69fc14b127e67b25172109f9d43aac682888cf28a7515991a571564861a8e56cfd2b82aa430e5658c44b0576454891133f0e72f1599fc8d92bd0912b4acb267e27e67c8e8f03)
(k 7 11 0xaf2ed421bccf0eb1f60993170a1244c99f836b255f030c99f88eb3cc960911414991d49ea2ac957aa4454c9388a922c9923e956091f50af41928b999ee3acf7958eb3de2e5bc18639912bdb0d1e068f1621ccf74a851d8251d62cf18258cfe0622cf72ec2ed42c12c57aab)))
(br 86
(k 7 9 0x1ee47aac5799e558b147c0c40e8a444a560a54579127b89fc14c967857a4c81b3d1ea90c92963e294995d861a94a92229918645506c97b888aa441b259e0db0514a228ab22ca3369c49f99e33d1f250daaea0d62c7)
(k 7 10 0x1931535417a83a085ed05920d541af63ec723e22aa961a4c5497a14b2b3255e126a92f5561565e99c61a471d1238ea224ae0a8312b48d1661906c963bdc6184591f6d4958e15f031aabd11f889153564623e8ec741845abc529aa4ec36ce5418a94792b1d92b122e1bd7a485030ee4bcdebd8d8bd2bd5650c8b883919bc3250651888cc6a646e8e91c7d8ebb))))
(k 7 14 0x3ac94b0c459d66997655c5c5b88f0a943b3e4633d298e91b4a593030bd698eb28a34c27c8facaac47a6e4a27d2951d336ac0c23e9b69af5620d54153eeb34c47529a2864a864b0353894a3a4cdab0311e1564db552a26d7ad36790513e64a47171061f4ee51c8912b23948998e8a3a464f9f5aa3552564c0d76b9)))))))
(br 100
(br 119
(br 148
(br 146
(k 7 9 0x8d97660abc4884cb0d82a718633d36b1103102af102b14d832b049a8b2a1c0c47b4d4e8924633d021868f24c679a63ca6c8b588d330d82ad0f346da6186a73d8639a619d86b129e4614ec334ca788d9a661a4aee0e1a6a70772a8ca5eaed82a1)
(k 7 12 0xb722eaf0c141c85196ca9aaec2655e30460a3cd553b4c6085db04ca29daaa108fcfc23d1f69c8d071e669986c108b6998685b2860b0c60b4c50d268a29ec1091916b13058655d1b69cf429e37619aab4679362c487a2e8da4ccf7989909e9ad2e49867d14d54dc5c9a9072926d6aa9da614e1a71733cd42c4a16991722f5b1430757a1576b9))
(br 144
(k 7 11 0x53b04132ff5dc1c29e6646cfb6788daec8d9fed38f84d63e7d9351a7656bc6e7a890ff41d7630d1b35483aec2ecc3429076aac6664fc5db063ea11f62c5e624683ccd3d47da61439ea67075d87daec9b4fc29c3dcce6a5a965a48f32fc9baaa7b1b0a75ab4d9eb9)
(k 7 12 0x50aec26cbb92c3c91a3a45c69c6d1d56ccc6a8bb3561e08957a6cd306ba253b69a9cbb8dcf45d8d304dac67a2c5860b9355633d12e539371f69c8c2e576162b969b3e2e26c56942c30d553962d31425c9a6bb87850abc2855eb10b922e815899ed314222f3322ed35caee0f39)))
(br 107
(br 146
(k 7 10 0x811fe8b15e4daf4608b975a7c34d03a08d340dfe204bd94c541822b4b975a062e20440c54182771425ca04e7298190342c3061675973174fa4c34e2e46cff1832981860a2b03056b066e30636d34f88aa53035ea9c1c4b90b975a062e3acb95e8eb14e5c95b032f65229c9327e42cf)
(br 92
(k 5 9 0x34c0d6eb8ba8c2656e2255e4b91f4fc2c9a9d63ae064fa4c5ea9c759032f5f6cf)
(br 86
(k 7 11 0x454937590b46da72b079cae165390b19eeb1498abcd3616acf09fa1e36a75187dcd52913f7da531549aa415e933cceb040c55f6a3102d39b90b0a334e7aa7445498d8f3102d394c5c85a2a216ff8884dcea812d65303)
(k 7 13 0xfb1ff0b46c5287da04bf26ec15191b26e815794f1711b3fe429f0652be721cc9f9e84f917331464d8eb4ace64fc5c4d9aa9ebee2a2064f937458fb06f27d361473745c5e2aaf1298190b45afc8f94a22e45b4cfb283558aaf5124a4d5206bf498d308da2c8a9ee0611b4f92945b05a72b23646cd51ab2b8a88b3551b9ebed4ea1))))
(br 125
(br 92
(k 7 10 0x24cb1224f715e4da0e2564dd45d63dcaf48512bb0af485514d926cf16210a9ad45115d8af29d1167c0c5b95e112af53875a6c204894dabd9ebd1767b99e28d6207b67a6c9fa8e163ac75c7c26ca39fc2c0a6851ec3d90b1b4db3e422ecb11633f162eb1324db3e22c7)
(br 86
(k 7 12 0x2173723cbf11e4f5118da9c272a324e2a7b8b1454f7618af24d9e8123648e1646d3513704f53c6e7f558a81d55f0b26af7454a7102cf9c85799f3727e24d9f612c28f88aa4999258a8cf88c0c9287f2243f913258a851a244cc8e162c4f733c48ccf4d93f2bd470b08b2be4b159c84d506f726e9ab3e22c7)
(br 80
(br 146
(k 6 11 0x8daec859625dabc5897e17f1b5d93746e428b0eb40a668ac0c5394546d76bd01acaa5f97b411391272ad055e7f8a8a322caf8593922b4115e45ced6248c93a2445a9447d1733bad76c7)
(k 7 12 0x11b1764d55e1fd0b10a52ac423ea6f71aabf2ec8d9aaa745c5c8d87f24ca74687f24cb2a9cca6aaa4182a73de2231d079a845d16a708b0debd8daec46d1f5db1d4a22cc76a82eabc14679c5d5e1aa8dc5d7e8b17609b8b9755e46d7f030bf3f9261948f22e43c6cd553aa4478e65151b5daf44198611d49d3b5185779abd1220d033ccfe22e33d3c3f9471f089519e6bf5db1e2b49))
(k 6 11 0x11b53c5c42cbb4851609b8da257a14a2957a8591f42e428914abb63811733ccb219b91e1625291317267218da2c8a94a4dc22cc62069086360d64e71b44af54f25))))
(br 92
(k 7 12 0x28ceb14e67962d30519371f24aa1a895e69aec7591f2852545d355da7c758cf69af44d94669855e7b35247255d8bb1629b22e5a94f430a75d9f44957653a86064d4518a3488a750c957b2904f9ce361fca1578a7818588bd53c6c4957a4f5258bc2d4626692afdd62c4cf1f45894ea10d54b94e3ad462f5371f699430fe5326ca38fa508b5a1c0c3384f4fad5579354f5258da7d7721)
(k 6 11 0x759865d8eb30c8baee923fc7f8bd32a8cc353861903329ab4994a84758a13fd7612144942eb5ec94519d66190b33cb129c50cdcff6993e3acc354885a8cd311b51986a90a326d0219e81a4c0e52ad)))))
(br 92
(br 136
(br 125
(br 98
(k 6 10 0x9098f3f12e2ac9fa4d5213f67a4e06639940af9fa4d52176938b8bb0cf49abe064fd8f4f206638c76788324457bce7e9b15e15eb1d267e09950d25832b)
(k 7 12 0x31d450a73de7e1272b75d24538a4cfcc13ad26136ab24d9e126cf8185da641ed2e1947b4d932cf638cf0bb3dc5ab3e9240e629aa54237315d9317b89726c9967b1ef24d17667ada2b475a46bb33e0642cf71d6b6a56bb0ab24e2e5254f8196acf4a891bdc9588d75aec3ccbb5ab3d8f511311b456b3e0620a9ad3c4c60a9aab44188375cad8eb1))
(br 107
(k 7 12 0x2d4314eb0971dd56cf5a8eb53aa446d9e28cf39f93d4845a94f3575a7c5d9a616b494f5d71711b538eb146859960e6cf75ad55227c9ea348290b62a647589ea0576b581cc46981e6af4ab04eb45c4a60a4aa65261054c96b030c146849b062e53c734c846933313ad6a955d8eb1033ad26a91568187b24dd69f5388189f2d5e67b11b4ccc413f46d52ab5a9329722e2a49f5384f92aa14cb058b2b)
(k 7 9 0x1d7211aa829522ec60a4d2b2b246608ad4ac4a9ab3d75c5c54849aa4c79891731e462ec95a2e58d8e9375ad44f94f829492546099f211235db1d32484a95384fc8c485766589faa52155a5c69956cf5a84bb2c4db4c26e4660aee2ec5)))
(br 144
(br 131
(br 93
(k 7 13 0x8194325266a78996289e91a9514f0a3b18cf8dd0eda9ea056b2904e542996289f0a327ec69199d1b22ed35ac744096211f33c9f8d9a6815a90320667206999f6af0ab3eb0450d1f2294b7dc6c5aa2e2acfad346cd445cce29c9ea658245cca5949a917409fe91cf51a20448ea28da7d6ad51634ce92296d3132265822926357ccdde28c3054e4d62f432ae25c731fd8257ccd3f05)
(br 98
(k 6 9 0x284b51a60ced34d9569913e59542b10b53ed561564db4d331d081578818d8a91598d8ff1335999a7d560c11fd3f33658a975895bbda705)
(br 103
(k 5 7 0x1224f89f3ed5e9b15e27d1d16a82b5e363ee06ab0915586aa4536d3)
(br 88
(k 6 9 0x4fbac970fb34ccb2ae6a46c7dabd0311f5eb4e4a8d08327e6a51d2b27e4a0eb559969f6aa843ecab32c998918fb4d7a28f2b1a699b2dde2372547c3994f51c2c759312cab69f55665ccd3f05)
(br 83
(k 6 11 0x4d90320dd6559a68d24a99075add530508d10e4b26da6d507d9d73f2bd06bd07f55a0627ad50e620d6599c15d69f)
(k 7 11 0xeb16a9f1ae4f89b13382a7c4153ea3b19545b95645cb53ed473f196519564fb0428cb22f5066b87d4fabc45d252657a2f4994ab4c13eeb1064fb2cd34696a17e9f35cfb12e5191b4cd3ecb12e5186f20536d38288ec5c2551a5aca49915e69af42369734caf5e95232c9b266830a6a34fc161689))))))
(br 125
(br 130
(k 7 9 0x2bc3cd5e5fcfc5b8c554853eb2c540b0453d5e2a457af479b1e7e60c2c2eca3448959e697146899f841926a91565da05831f13f4b922a797e17a970835ea9c79aa5124cc57a0452e3a79a9ea9498f31e71b1065d8a979abd36cf)
(k 7 11 0xc5057b1e17555945595e538f38f89fd96160f64191b20c8dbcd37550a725dae27e9b79d959ebd089245764fc3dabe16112b5678798bf5dd442bca7418af29d761ede6894689b42ca70f346b3d7a2bc236369112e6795ebb58cd44c865408996386324cab246994a85e9762d5131b3066617b233061648cc118299629033041266581abc349234c869328995a85f937510935a89b24d2a8946c6d9f1d))
(br 119
(br 130
(k 7 13 0xcf16a6795e0318e74795a644091a5f9128fa56266633360aec8fa664cd82cb1628f8c15d8cf5a851cfcaf1315db0666f309b679339893b14e4caeccb11a409329b8f8af26c60a9c40a5c3ce7e4cd4798a4e56d3)
(k 7 14 0x34c67976508cfaa8994a51d35c489ae8e891475aad32ed4e1962bda65da3494a3a9aa46a11a65d853b5465ac50e24cb11fe8ea46d32ed322ecb17984b926d3162bb67d566611d98a473326b1f08ea9da65db3d6b1b26629e6a58929136b13164629d82264245a6a71a6b567c0c6993d918d332c2366abb6084f6ab1b14e49976122d54db4d9f17))
(br 107
(br 130
(k 6 8 0xa3262991765195e67869c7e2e810998599e53af4818f33ad1b67826583310996095f2b858c14fc51c6e3e9f)
(k 7 12 0x2d42858a25ccf5a8bb33c25c5349976a1176236ab67ad66a12e3cd3eb50f32ad2a6296b318ea042858a33d6a2ed1b42c42cbb4a8b48f450e8e7f926a1628bb5acae3a990b5679332d54f858bb3ac60c2c264b56794f1b8f875ccc81a644c96abb0eb4fa9e56d51a66589f758eb1333185826489a8a7e8dbad4e2bc45c994f88953bad9ebd))
(k 6 10 0x8d9a70b3ac4f84fa357627e0ac11d669aca132a12d652256ab182bb34e0a234b53548d96b3516a2d51269c142a49f45d1a94837a7e0ac109f4f49b8bbad971f)))))
(br 148
(br 119
(br 139
(k 6 9 0x4d8a126ab15dabc5b4328cf46d25224f56220e8750c6c679ae6285e9ab6d3152235535196c55890748d42d30d73153d14f2b699962fa9923576c1)
(br 83
(k 6 8 0x43a841aea18d87b46d265e482cc537030c14caec4c8ad5888d0c182a649a98ab1ac92b09167c6d2646c83a372b1431d1264ac96257312dc3daad3)
(k 7 10 0x3d996305770f18a3cc3052ad32ed1a20643e568da4d23508c1828c118b0f2ec62a46314bb24e1ed3a7a64236cf21e8da4de626258c6d464751b2bc98a8c8da4da61630f21e28e0ed32568ea6287a471b305962630f41c83abc244cf41c8b1b1054cb057733)))
(br 131
(br 129
(k 7 11 0x9b102ab0879755615c2ea467f4dac44ed56cf0812628d43aec0ba2c4c539c3d5610ec11254cabd7733156132c54d89aa24a4975235dc5c5ba922366a264496628d09b91ac42632546cd4da548830b249507312857aa72922366a2352a26cab54843aed02b5)
(br 94
(k 6 11 0x1ae610afa9c9450c5c5789b2dcd775933659a68908ba6da6cf1a625657b4ca32ac51b2e668b899aac8db2c50a8c5586d23e674153650b4e4ab115646d461259fa0dd6a7)
(k 7 12 0xbb2ac42d56d31a62aceb34d8a5dc944b95e3f9615f58a5dccc6a8d306098c9b5dc8d322ed1a26ca30b13152e518cf2851f31536d313651b2c24a912b56235d8a46cd367aac33caf398ab3b8af19ea79dcab9fe16144652d50e0ca5adb6c6bb40c5c32c33e369faaca35a8eb539053ac9599e62aac62b2e663accb26a33cc540aae2ea9)))
(br 107
(br 139
(k 6 8 0x1355b6a28911b55976cf2e692a7a1029395bac126a135424cbb46cd6929e8d3102bb126409cc49b2e4ac1)
(k 7 10 0x932acd50ab39887b05267d1763cd12182af11f98aace6992165d8bb4c84ba0419e3e7faed56b502d556cf29e360ab5a94f1b9f84696ecb16aab21e3ad4e9395aa4494998599e3ad4ebd1262ec5da64a7609d618a82a644698a82a9c2657651ad6623accf30453a3429e6228ca7489425d0b76299e3ac75cad26539cc989d62448167ad64b03))
(k 7 12 0x609d681246759828d0eb1265db051a48ceb15651b05031714218a9b26275a4d024c4a14691b23687cc451c8d62c71127b92322562bd0ab5a89326cab5489b132eb04c6569b4caed8e01036db199d2679bac539563cd36d31d653837a653660aee2e25ca931cc109b449d64c5233ad8f25049cc5514691b156237313ad272b5492326275a4d8eb514652d2e34e461e7517589511a8160c5d971f))))
(br 152
(br 130
(br 143
(k 7 10 0x26681127959e7351252d5961326133cb17db1c2ecd34d469a667da051234cfb4d8bb32cf32662d433aeec63ce7e930934c94ed395bbc658c719cc11273f3ddf62669fbec4ae964ae66cb44855bcca7a66cb62aa420ca393a9632e6619733112fbb1844bee7e1573309b44a65a6bd)
(k 7 11 0xbd13e4cc0c9f97a63bec266cb2edde34cf71330b4ce570f05e9c54e7d8819ded33dd322067db3c9fc2cf70cf2ecd377cccc24ac99af45d87999bbc7dc0d1213f2b31c4cc0c65a067985bbccbb32e6669bbd8b1d20e32cc1858d319e859a6891f6658cb69ac57a42cf73ed8e13e62c2e0725))
(br 142
(br 98
(k 6 8 0x26cf32ad03077a56f34f957330c64f92b55ad45d96e23ebb3cd3e2dc894aca8c1e06638f32eca7a5683b4dde99)
(br 68
(k 7 11 0x29e0663c943789b7da5425c9b19e9328ad431d96999f6146d72367bbecca2ec65a4d6a8104ade665b5cfb548a74f88db3dded510b658cb998d526df6236fb53af43dc95c2c6bd548d0675d946514a92b0bb28d2a516a8c7236ef40d6a99)
(k 7 11 0x26434cf750b548f89f2acb51474aa65763ecbd29f034ad3f8589f0514a96a996783dd3f2b1a667bbc5399ebd11b34ccf3dd2a24cef6a8d347d6a99bc9842ecc6288b53ed563dc8faed320d753c6c5599e79c2c538bb2ad6a2ed332b4f8cf1f69fa570b5e8b5028a6c9967bed8e264cf17a2f54e21532d709967bee0751)))
(br 154
(br 133
(k 6 11 0x156b524e0a649a44a38d951234b16390f5ec942ad7a17a614f90327cbd5387340cd35ab5c46d5224b4b4fc51c6d3e1d651a9d7b0724e3cd8e3cc6397aa30ab2f54679c9e7efb)
(br 143
(k 7 12 0x112812c4bd1de5ea9c29ce65192b4987317656a4d9e558b12252b5e8bb33c8979bec1ae9f6a824d572b34d02b514e1565eb4dae2247997a6f10249956b565c3c439561471b549234fc51bad1b4f9a61471b34d7b07)
(k 7 10 0x40dae18f5f7d9debb16a29ca4ad5ae2c4bf162ad2be8909b5eabf517db3c589de16abb10ea710e6794ed79ec3c1a725a390334c319de4f8d3468d36acf54e11a559de7116a29c81becb5a8a1d7624b0334c7d8fb468d35ac6d9f07)))
(k 7 11 0x92b2cfb18a929f703196ef0ef35e3691877c3c91925a3c1d620f37d879d65af1b1a707679493bd3f19622637552a7258f84c94ed7163250bf95a7efb85af419e53c6dae7d83ed9f1b153309074c8eb5393f7dc7c6b8d74c9f63ee7f0b5e89f8d397a471f16297a470f0873ccab7d8f75489734d7b0b21771958d309da9da622499ac5970f11248d4e4cca15884ca66f367c6dded5))))
(k 0 0 0x0)))))
(br 96
(br 148
(br 119
(br 98
(k 6 8 0xb133c4ee8e265aeb704ca6e8b5bbcc4ad620f248ac46b8d62da654ed31e61d52a2554e0f39eadc90a8532bb21ecb)
(br 80
(k 6 10 0x2665eb2c7991b11b6bb5499518bd355a622aa90debd65a242f6066990f1325ecad86a720a0d2c32f66a2f4957fa42bb)
(br 86
(k 4 7 0xbb0bb82b3c46d466988b6182da257628d96b1)
(br 74
(k 7 10 0x79539d428d9e5da3422e8da8d9e53b5410f46a246bb3d4635cbd538990b7a08cabd14657a35772517619ef330c46b2d52125469326aa24a5a36cf11b398cabb5182dc0c39a46c321e6b976991865daf469b554f31)
(k 7 9 0x176991ae26576a3132a71465d82ec0c87a56c32ed4e0c33cd1aa911554ac597310bb3cc79a06d75b8b122ea329e6a28c69a9daa2c42fde62350565aa42062a46daa1533382a8c6b9154160608795b55a62f576a798858b4c87b2c469fe17aa72daee4a89)))))
(br 107
(br 146
(k 6 8 0xd311a4c9cc46b2c28d1a4c8ad49846a8ccb40c5c4c849abc67a8c4ca9c4acbf49a84e70315e196791954e29c85aed42bd)
(br 98
(k 6 10 0x79adc499a63ca9c8f9e629ce6990bb1cd322650745c845d9962b4a149c5c569422ec9ba92b74c8123051e42ea85264ccad4f031e675853cacf312b53c2c8b92b53bad2621f2b13d75c5d96a9)
(br 152
(k 7 13 0x4ca8c50ceb12b75b557aa7075116652362a4fd2b235aaa920a469322344594ed5548cb1d6a726a32aed7aa129e65ab424ca34697a6a8de2f4d5458b74c893264bd0cad5538bb19e49aa44ca8c8da162f60647e56a73992b26ad3256f32569ac2e9e23453af59695)
(k 7 12 0x205123fd972b0933ccd517a6a8f3a7879abca7398a72f5967912b579464ad764cc5dc5d12256bba789328d968d4a82a51a5ec54659265d88fcad3229c30aed7a951123ad4e40d26d550d242069315253add1222e8d2866a28253cac39c0d1722e8d22e5094f45d1b354a8a10a750a2c42c8b94eeb44aa48b94e504a745ce6a7a55ab3d))))
(br 131
(br 98
(k 6 9 0x2accb54cac4c94e48c4aedab0c14a145c8492a7b171a65d956132954dd2545839b4cbb2ac2dcea0ba7958a2d4f03)
(k 7 11 0x55a9c928a19aaec46851adc82a651229c4caed428b0eb44942a919e11b1b42d46265d607350a34995da5454845ac4bd2568794f20b3398aa51230c90a2e6189a8df315ea8c5ea9d2a2345da5461aa45589a9fe37a545d996921d67f21c8ea1e6f92af542cb065b0d5248c8fb2e2e0c398c8e06ad))
(k 7 10 0xa1156a91d6699771714e4ad861d4c52c44ad26a709795b0d5229ea125450cac50b0d7a1533d05da367a951a675b162e2342ed1a2ed622eca34a844a8cad40c5c0de328f2a74a85dd3c42e1e891766529e879ff2b50af64acb))))
(br 152
(br 119
(br 106
(k 6 10 0x6b9425fa644fa1e265ae8914629ccf19ed78d82654ea128e2f5ae20ca382a262afb028e40bed46898a851a559e099a2547155fbcc48c16d4e952853228c8aa848aa360973b21e1e82a9d12d3)
(br 130
(k 6 7 0xc353976a11e6699964c84591ecb54b145d9463ec7da66cb14653b4d1e4cd153ec8fbcc4f93351b2e6e89)
(k 7 11 0x58c8d1b45432e0e8a84ce47074550f47881b166e22a8908b4a94e5da944953b65ac4659a6798799e54ac58dd64315524f4225a622596b10894caec548d3588d316ef34cb16362c4bd2fc5e9e6a927a5fa64205324dc8f1a65dc6d7a898ad045294e508b118669a36a73c834d7a46d769f092b3d02a32c48da9d1335)))
(br 107
(br 106
(k 6 10 0x284519763993e1d6a742d4299067a2e162367db3d0b398931f675a9d42a9236116f342c33e368fa16eb3ed522a4b72ec46e82a7958b7236a711b4fbcc47d3e0e71b47d4eeb12b53aed7a89)
(br 141
(k 7 11 0x2f429d3e29d7a7908d13e818e8a79a899a7c196b2a75ea240b78ac753510b45996bd448a313544a2d9e26a7522abd538cb1023ce2232d4a8b62aa428c3b9cd2a48541255121165d11669a7c5ba82889cd8a99)
(k 6 10 0x12b03a912cf3163a3ed2b8ac0c6293518b0590a222ec82b2e3e33cbd314ad2245b93e27d8a44a6432d8aa985d4c659d647de633c2a67f157d854cd616222c50654f88b5fc2c505124ecfb54c560737)))
(br 125
(k 7 11 0x1ef1d237110bf29e369909953b540cf8da563a1028982c84157158ea0a20aab3546aa9c41511398ab79afc88902ad9f87baac45956bf28a475118d9aaa795aa4225765253f11f23ce691cac48d16474e63550623e95b557689538792a4a995347a2596bd156569625d893156bb5f844cdc2f62b1b17e39aad4e2ac8ec6c1271b8ea0a8911b8e97655afc54ab59f03)
(br 101
(k 7 11 0x20446e92a50b144c84408b141d1f22c2b636a74acf214f350a79aa3c4ec6f22e6a24b214ae0a8144a7c50885a2aa110f4ad4e953c91b23cb11169f23e479598da9d12bd2165388da9d8609f90c16662045ea3cab26a3a9568297b5317a53a7c539868ea0a88cae3ea9)
(k 7 10 0x828a1157054ca7c75882dac82a3a95ccd56a91861164d54eab4f88d8f2cf2ad1d8195224b1d176a513e3ad530504fa2576d51562ac91b55761130575a657e177211565dc0c5293e409521a7374c9571d1322ed3e156eb54c158b07)))))
(br 136
(br 125
(k 7 12 0x459650322e79a545292b3ccd71d47b9768d4aa64294d52c95a234d550aa44dd17458539cc55c5d0316e9b8738d957214c9211433d54b14908bb3542cc56060932e87f24d1b153555226f1d2ec5dcac13273539767b8bf35441cdd9e592428b91b356571f024d7e738da6ef34a8236b72fd3254d044dcd23cd4a4ca84508f3528cf5499458cb195ea979aad8b49)
(k 7 12 0x2a44f8a71265dc5c45e2aa9508f311b1715253a2e754ad244c89eb2d5215679aa42ad4e8b8d32acbb4ca8692c506aa9d52126a11524a8f240cd314b1b3fcd550a9c4092a264ff50aee922ecd33cd414f49eaa409754b2c4cb4e8217469a1d171a61cd7699508bf2851b79d258a0c52553242c8bb2c6abad533d13e32d2a32cbb468a523439a64438eb49aa49f50d263ed7))
(br 98
(br 76
(k 7 11 0x1f7411770516e4160629c39adcbf75883a9da73711f4987733cd72fd1629c9f15977a5da627c8b13e77a5d765651d16e7d9df4120e6b9f62dcd33b94f051ae27d76a139c6c6b9d647d07282ef5d8d741cef1dda6ff11d3fc9f2860e4163eab)
(k 7 11 0x20e7d845837bed26af19622e367f86f26e8b40a7e0a1967dab3551f665d0420e959ded34b8cb498d32361bdfecb4fc156289058a0a8b818bf35dd620cbf106b111d45b3c8288920ccf40867c7636937d89f2367f883ccd0247d270512e45d2645a942053eb16588ec1c23741416568ebed56a9))
(br 80
(k 7 10 0x3bcfb8a87dc563a24c6b9dea76a9a4658cb3ee2a2570520afb1aad7499051aebd0eb6bb554ea91761771b14aab7d882a9c22c735dc6c28d4e85976ff13d53b55ae3fc69b54415febb0a0aedfe34cf36ac55de9911d46932828d75e83cccb4fc14bd329254d42ee0e8fa4b058d89909f828a726b255eb2c8297a4cb5c82bbdfe89)
(k 7 11 0xea779156bd04659de6bcd44ca6a15253bbc79a165d92642c7354b5daa474d51158e97a8fb2c17acb9b91d8dbec264cf4563aa090747daad7a4a54244bbac839c6cab4c85daf4ac8bd32c15120c3132bb7fa9dde234a527c5193e28ca727e0a89089ac95620a897fa657e2ed491648287faed1a5387fa3447dfe40c153e46c69bfc5da9d7a13f3746c82ad2ff58a25962f4a51414aa65af25))))))
(br 136
(br 125
(br 84
(br 98
(br 99
(k 5 7 0x569e73723f394ac438834d92f6125646e8e7b87327e838f84b92aab065a1a6d9f49)
(br 141
(k 6 9 0xaf9bc0d4148428e4dde7459fa5690d8440d6356a5627eab33daf3d095abc3dafe2a09b55b5c5fbcd459f8f31228e9e665067798a722ec68ead59f49)
(k 7 10 0xcf15e9313f67905578af15e33b3ca38c32fde73fa29cc0cec39f8cb33d160ad43b0dee0ca9323a127616b97c99a469596279a0c2fa6d5e811e622a6799e0627a4dcdd33057cbb498acad5e7b8a1a66d73cc3cc9b47e920fc531ec8f99e7b635167eab)))
(br 86
(k 7 10 0x3dca71d69326acf23a9a89333d031512e22aaf4fd2626c9ba4d9e7526a8288146c7b99ec73a8679d46196e2d4f73f99e8116e679328f19e8d9eec78acc423657a4ccf3a832c9e93186659fc49abc4db3d0224c81b3d1f3d)
(k 7 11 0x46c30cb5398cb3f28f034accb27e959e6bf19e31d3f8f9ee26c818a335cf39fafca9a9f2b8a85fb3cf70a732a5631c992953618e7f0878da9c5595f8db3d7f15a48830d553cac859261331b3554e2d59ed79ea54b1a3a31caf27a6b98ed51317b8bf18e99b2e2aab3f88e9231b13d8d91e8d10ed55393d11b7b91b8fb0d26a1)))
(br 76
(br 99
(k 7 10 0x1767bcc495a3a419e67b890cad760e7152c45fa9e2a66746e3ebb1764fd1541bde62a107bd4eda4fd039b905455063dd2aad14f958cf9b891a3f3929e4d95b374aeda2ec1ce7e1e73f5a9ec3f97e8fa9447e9e95a5c5ab3e92c5)
(br 74
(k 7 10 0x46d77214ac4dd2b558cf8dde44dd1f53e2a40d9e35cf304dc8d766bc0eb33d22a55a36156bb1565ab3c2c8bf4dc56073113f0eb33d371b6b9e617e591768aa6e0614ac52ec5b8735596a46d76579d66b958b51865d95e7319f1b15e798eb8faae4349)
(k 7 11 0x9322abb13f55a373d12f5d96e33e6e558d717cbf33e36c50eb295767b8818a861a56799ae22d76a59e8a519e30d4a81568cf242ab0976183fa94a7a5d7614a7f17c9715a6bb3d568162c5c3b97e1365fc545d89b2fe2b4914b3d508a7ad3315691b22b374f42acf61365f1fcbf528b567d258b03)))
(br 80
(br 164
(k 7 12 0xc3234d50b55398a8723eab22a62bcc58cd7439567988124c2ca9cc52ec8aaad17210ab628c5102bb4b8ab2342e8f3559aa2bc5946a2c558a33cd5e25d76818a846d773d15e458578ff6346d7715116c5528c307f40aedd7170c32fd263ac248bf2ca942bcbf8a97452ad54e0cec32ac1660a55a958a20a812ad7703106559e64c44198715156eb7b91d4fc8e8a3a3e67959e6a5628bf14a618eb55c7d76c7)
(k 6 9 0x115818b163cc43166e22a6ad3c91d14a2bac5143cd5f6d40b162e1ee9fc54aeac4a793f558672bc3ce6e8b52b158f39))
(k 5 6 0x41996790ab3ca0645539135989e58ead20663881242ab1164bb1e72c5))))
(br 107
(br 84
(br 98
(k 6 10 0x4fc24eab9fc6c4c8970e2735a9160e633d171b7991b17e3cd3e4a51b67a2e073114a252af14f03499361b4a579822c8f9996b1511ba0916a512aa48e29755852a2c4b93e52c6d972b)
(k 7 11 0x3ac54a72528aa4c9aa7f1f1d65694225ceb538eb3cccb19681a9c3cd5e56942938a8ab12e5095acb0b567c6c5096aeb8fd2426cab32e1626ccb53865ab4a14986aa9dd622acb14e67c6c14621ce6a75abae3f3d1d63accb3ca360e6954c8799271517f0b206cf4584a9aab75383aa070b0468eacb28e368183c8e2871d5d6a7146859d681b3d6b31))
(br 76
(k 7 10 0x1052544aa9c8296a295424aaec285764f8a51e68db3c33d6aeb4ac7c5296a1768ba06a55088fa94cf4acf4698d38b8f314f030bb4092a284ab45a944fa5e56c511b628eb176ab0e63ad6b291761cd8b1b4a894aec2eccf5aab48da5295095937754f6529b93d8db160731)
(k 7 13 0x9f5797e5ac540f23da2d7e9314a08f35692eb4f95ea71fe45c45d4b1b3fc8aaae92121a4c545a8b53d9969594aeca492629d5627c4591b4fc14811024593746d3e5d26f3908b499172d503298a89f4b8f322e53916591160f32ca2e6f3952b14629295d8eb075c5d765a8a51d71714f2b65d252a2d4a731429e36699d7494fc7c5d9164a54e5a89329c53b153e1e42fd161754e5aca60731)))
(br 98
(br 84
(k 6 11 0x19d1b24c8d89b67bcc829e61e687a571b998f78b84c61e5253e09b4b8e73195c6cf35aaac4d9560b0cfde6ab7b8711e6489cd2117e5392f2b8db0c25d6a8b8c34ce3645deecb)
(k 7 11 0x11e34cab2f99690ad48b881618659a6a730d17528c71a66196b55cfc4f98e8ba94d21a6659761fd3f29557171766596ac79c832cd34b8d391c5e52a10bb0b5b1aac97a48a54a8bb11b5589733da69f9084b9eec30814db4c799a6ab0699fd02bb8b85ae36ab0388e641cae6291aed8e99))
(k 7 12 0x9f31c63ab43ae723acbba48eb0a5439e655cac2057675c5c4b861cad1775ca52a2eca745c20a7d45d7634ceb53d253e0499e66216375a4e92b563a845f962559867993e54d292ad1b9587531c94cac7588b9e68d8a91717ea73ad2443c9746ceb95cf52a13d0f3315aa4ca718e8bbdd420c74badc53a7c5aa568ba4d5aa9))))
(br 88
(br 148
(br 119
(br 98
(k 7 11 0x2bd1b2764ad5e67a2c5b95e46c4fe36c70fa1f512af499152368aadc8da2ac733d16f304394e5ba587f19c21d42af95895c5523246286570745b0c2468b2bc41e7295a5c8bab2a71e64c6568da4cae7f84591795a5c49942c340b4c99893878792a58e23c95a1e938d86f6993148c54a4f1541d16cb)
(br 86
(k 6 8 0x850f27522e34cc332cf335099cd63682a2b610fa20491a3e821a661997353c91f33c659a7078284598665a1c69cdd4325)
(br 80
(k 6 10 0x1e46ab4d1b24646d33658d330c9b879e6871e73719624c9b8d91b32cbb838d332c69c1c6192324da634cc71fd972b2564dc3ca792bae92640bcd0e27295b4c69bce6f25)
(k 7 11 0xaba0e5703256c319e368f22365dc1c53d3f91a8f1527e8db3cb29b0598aa0ecb05d8198640cf320687a37234d90f25715267070f254c6d973129e53879a1f23a090a34c45b2c23e0669a9e6a34c9a952cb6a88dbcd031e6cf2ec8aa0a4acf36ab4c99899c6cfa46d16cb11541535355a6a7988d31761313395da67986b1027d296799773123e069b1025e8d21e651954d33fb2e4a89))))
(br 101
(k 7 12 0x63a2ec518e8bc8c44853a26562257a5144487324e56b563cc45e98e30e562a4c58bbac3791e146ada250242d0f0534ad4228d5b234542168da1e7fd6eba1ff5b9aa258e45463a667b9a647d1b48c8fa3753a3847d3cff958a787a257b251564d86f5186f16a53cff58d422458b214588790f4ce573110f4d916c554895aa7310f22a69599d1792a857b07)
(k 7 9 0x48ca7cd449542810bb9a9024c450c9647030cf7589b69879a6c4ad6a8baac8db0d521258da56ab3ad8e1a655cdca72462d4a140c5c45d33558ff19d86a91174d92b2b55630c8b2ac3ca6e9b928451b448c84a953c0e0ec5)))
(br 98
(br 130
(k 7 12 0xaf2ddf6759a61fc8b3acd365a044faac22d96c71f63acfb46d9e46c77bfda63acfb5b81fd0249a2c45a7d96891f68391b22caf958555f6af4183fd5661c1cef3389ba2d1b65aa48d8eb30cd37f8ff558ef3ec75cad8e99)
(k 7 11 0x12b1de992a46792bb49237dc0c759033ac4db4e6e26f39266467fc1c779f62ac55a7e0e41ccb3ec759a68bcdc29a5e4fc6c7589f659f6c707726e3e7d84fe1629e3699a7e0eabaa8d332c65c2c9b8fb47c65bbe36911a677a7d6b5922a15f370af54aac48c6c41b1df634cc73fc6995227f2b44c6ddf41))
(br 101
(br 68
(k 7 10 0x4951711f98c1441546759052d5a7071d623e3fbaea20fb98c144cc7382c1ec627cef1fda7371164ac9f20a8b83843c1e7a34e4aff262107151e75192b1c759554d6624145aa447fab2bb20a50a7e0f1b)
(k 7 11 0x7fb4d1b2c8ff46c7fb4e0e18f052aad51565a91b236ab9a8ab31c8b82aa6627d1153f9465d9d66389f8391f41cce4cc95c5495a7a6929e2c94748e6e51dff07458ff13f1f3bc2d5025588b7fc1da6a1))
(k 7 10 0x1f457a244c56328282cad131b2ac4c88d98e995d91b2acaf112c77993f176af1769b9568b11657b1e72a10fa7f9aa236132d36a9f5361a6573fc819465793d69892c7c9aa833d8da6d1246cff1762831579b1c24e4aaa915555fe22af34ac8aaed8e555aa990b56992b0d6d320ebb7f895c558e6ace542ef))))
(br 98
(br 141
(k 6 9 0xa5959de3ac29a95af410cb30e3ea38eb95865a04996bca43ecb641cef3ed2e4c4ef41cfb458c332c67bec9e11639b5c5055558666fb75c742931d12699d559e5b46199f558f8204a655d560f05)
(k 7 12 0x106839aeab12995b0c30e0e6bbac61852b2c67bed8e106aaa0a9945cc319efb818ab41c20d8e414414e6a5558ab49bec2adf6c39f99c839416b905658cf1aeeb40ccb9b8b0bec8ea0b075584ad8665bbca392319e81b6a7b0794a2c5594a0f68b256c37781432995b0c81a6661aae0e1ae35e6e5598f411260e3614dd56294cf63c7433c4da4e6e26d5626c8363c15f6af))
(br 80
(k 7 11 0x6ab5cfb1053566283b2c5f9967d85eb5c5eb2c5e956bf458d73ee7e1aad712b79bbc55bed5f151ae65a0a3ec20df6af146bf18e8db2d1a2fc33b5c4591f8db2d7a8911b22a94b0dde082a5279bbe2a8b46d966ba4c498ff46c579760a2527fa2c41546618a322d971b1f6af4686ba2c6bc6d7a11b75b5c8db2daaa7)
(br 74
(k 7 9 0x4d4a3a932921667c744cd29458a72531f8db2c6a8658cf63a371d35662ef11d6796e23b1533d5e33d5647d0b33d8e4f49ac7c9aa3acf8dbec498cb3ed4624cb781a7e3fcab4a4d545828d4a890a35ba9c39851a656acf8d852a24732ac39b555ed7)
(k 7 11 0x4c8eabf23640b2c32c998da9c42d7e6594f051fe8188b758a3253038d833e374915e47636a77d91531d1b0f38ac745fc153d778fb0fe4d926b516aa331c8b23e13f1f29c6d960a585a2a8b14665ad49fcdc5ea6a52867a94bd5ac6c0eb5bca4ea32d4152cf5ae89))))))))))
(br 130
(br 92
(br 144
(br 131
(br 79
(br 153
(k 7 13 0x2fca1a630b25a28c7f18a736095e09925caf62d6636ab0a3ac49d1dcaca9ce61d4398fea705f4cac5562c47f418732757eeb0fe234a3a6a266b2c539853b04d518a182c5ac9740e6c162c4462bfc60cd4c6595350fe0fec12bd123091b62d64a6bb06f53c87518bb27414c7ba7b152e3146123e7d21ceb3fb2c9a8610c2cf1822ec379ed5e89276b2f3)
(k 7 9 0x62c6cf301f4e71b53a9e0e651c6e4b471961369a9ccb5147258d9e71f0995a8bb075609cc9a861274a1a26b2a38b8b132c4d906af262a18af274fa32cb7b1a8e9e09b579d7533ccaba964c6a6a7a8e4b0b))
(br 94
(k 7 12 0x26d4f29c519e62ac9b69c9529156698af15e4ada6b1275062bc9d79ccc419564cd9613a977989143cf35187f25ca312eab1322db4b3ccde9b69c7c559966b93f419e620c3d906bf7584eadc1f69e8fa5da647c3dafd460f6f335c29cfa6b94553d537da0d5e136559a6911320bb319995392a0cd73fc2c106af798af4d88ba6da6cf)
(br 119
(k 7 10 0x5868e48a3aa307b99bcc7984ebce66cb026ca798d1e962d451cc635496a79583b1ec51b2e66d31a6799430634cb4d4e3cccf0e6698ce995a839d0e2e11a1ec5798d33591021624b3f84b3b881398c1214a3ab29931d8ca4bfe66bb)
(k 7 11 0xbb09b5d8ab6bb4c48898b4cb687facb1577330971fd564d9335d86baacaf2c6bb398af1224caac5da5da61d4304fe5faed470b14e3acd32766614ed326c1e6974696ecb2ae3e2449aa8a7525a1d4899f88929d8269cc6162bcfb1f624666ab04dbed5ef3131539564db4d9e136d31360ba714baad8aa9))))
(br 103
(k 7 11 0x53b4c1d54e5493e6ac642ee1613f2545dd645cb512b60a9e061224ea7c95abc4fad5e6d726629da616b0312e1224990f2b539171232b4db4daa2fd2b13f5d9a6b579bbc24ce25f8814d84db1c02cd26cb2b5489b639ee2224c62aacef15629f1d0be33a3f2b49aa5821361073fb0a5c41936af13a9fa662249326d76ef12612f1b4d87b5249b13f4cd264dcad5ea92162bc8395b1de6fb)
(br 117
(k 6 11 0xc113e9d09f4eccc2758ec50c118eb732c539564c8755bafc60a365b89d65a7e671904fac4c518a9929e569284b97e9929e524645f841a753f2585b5c24424dff2b5b84eadd8e5d855aed7efb)
(br 96
(br 125
(k 6 8 0x47c51c2cc515e23e3ce16a30fe28d0250d2f31aed3223e1d49d22666a35bbbc498932dd3a0feab6291d27e8327ea7ce4f38589320c4995544bce3ea9)
(br 119
(k 7 11 0xa795e1d46b4cc2c9983dc2d32f30998f98a5189d85b1aca398e569953b4c9989f628225470b1464f89fa39fe9d13ec54cb2c50829ccd438b8a728717232959194aeae24e6f20687334f83ce668f82fa7ca39279998e86890ea204939be86bf033358e6164f61cc29a72abccd3e3fc586bb471595b57dab95949d63a1cccc72b10a2bb473ac6532bb)
(k 7 10 0x34cbb05da7e3627e06a71522acbb4f9030379d53ebb5fccc29c3aafd3f0b0755d853aac29d3ebb34d8b1f23e274c509337c7d521332513b3306f4489d92c2c1be662064ac506b1fd3222499b14df1f4fb2c4c84ae16994081fd9679c7c6591729d2549c2d3ed7)))
(br 152
(br 105
(k 6 9 0x53e16037a6d12bd2a63ecb17a45d021131f4cb5c5a8bb1ed32538cb093659aa52d332f3ce3e272cb14ed509758bce66ef)
(br 159
(k 5 10 0x4cc46431c9749946ef5b849946ef6ac2c5d93351bec928bb0c74cc2df6176ef2fe66f3)
(k 7 11 0x5f9589927d12cb112f312b9989cd95321df3318e99498d52644c9ecea1e7331966b89728d3e9944c2c519ae31c639474f6591f7d8fb13ecb99ac453d335b863a64b51434fccd96c50cb132bb778b0b2cf38f99c42dae23ebb7d9330d792c2cfb5b9aa43c53d6b95c7c224bfb798e2655987c2c77a9e958bb13e895fccd972d)))
(br 159
(br 68
(k 6 9 0xa38c893286a377c2c4cca347d3e28ddebb1ae18abb35c6bcaca377b4c42cbba1869a663e4a44c96b1f6bbcc1ae42d76812f532272ef2a5462ec5dc7cb0c2de6fb)
(k 7 11 0x69a365bc7c95869c6c4c96af38fb5c5b946256995d92b28cd56992b2c4b0824da699959ac9b2c2bb79bbc4cd32136bb2c5461771f2562c49db0c2de6fb2562fe662646aafe166b933057947435b8a317e936ac2c6aa66d32162fd2b99bcdde46d25444f30ea55431d3b6179c2df67b))
(k 7 10 0xcb3cc65a6653e17190f30934cb4e563548c946bb232274c595b2c27656f399849b5453ec699b2ca319631499968cb4e95f4309d95bce16ef05ba74af9c8ef7989d2be5e0af2769f3909d2be9e32ca377d0c77bce16fb)))))))
(br 152
(br 129
(br 125
(k 6 10 0x4bd1122297aec474bf3bd6e126a92ed829293f2ecb188ccc126a9569334d5192a62214399aa582cf09b8896e16e5f9365dd0d0244552f7)
(br 119
(k 6 9 0x12b14e4cc2c85a8c519363d99e6985da663b2f0b72eeea2dcbb28e7e09f28eeb0b3e9474cc5f936bb0a32ee7f0b4cbcc5d94e42c40aed32c1)
(br 107
(k 6 10 0xb529c6297607788aed6a14b2d9d6c14454f471a65b8a33acd31a6628c534d76812f532132bb28d6a53ca452d4f3d96e0a75b9e44fb044ccb68627c4fa65e70b)
(k 7 12 0x33d7e4aceb53aa45b851cfc54b05293dc5b8b75497b335fd0c549ee2a6524cd8b111a624a6396e5f9829316e2a58269a9e5231c56a22a72dd2d09f13e49aa54ec199860aaca731c4d98eb71829f628d3069ad4a7a3c4429cf2968a769ab49994b53b059f13))))
(br 123
(k 7 11 0xe657d2616348a8a9b2ee86fb10b49a1e75a6669b2c4cde63ae329f10b266234932de568bbae3209330cccb5089469562b52717658d5126ad0c6475393991d2b527170ab609aa07fb1a0d6f2b7daa45d9e645c8896f337584c953332325bcac4ce32eb659251364651f1111ecb12b41addf6c7)
(br 117
(br 94
(k 6 8 0x9f43cb713383cfc1a7133ee8e1a70799ac45f88ba65ae45cbf22e9f4fe0f0b1176989f29dae7d9e6cf)
(br 99
(k 5 9 0x2324ce2ecb18a4cd0b2c4cf272c53c8cf3145bc2e5b1313216e99c44cb5892527e99c459efb)
(k 7 11 0x196c515769996156d383ccc24d396b93f83c2c89889ad52545d9e2bf1346483c5e6644cc11aef30d793c950715983c5e169f0c1899192bf1345c2672b43d3f83ca54e4fc79a2f130751e7299fa2f0785826d5a7983da9d17608a726c8f69c4c8b8ad3c893355119f9174ad82fb6784e62ecb10f83aac79b3d8aa9)))
(br 135
(br 119
(k 7 13 0x1ec9b035d4fa1add2613644ce4a7b54c151c2c998accce0e4cc4ca8d82bb04c8c54bc2e8651838a24a7c2c4c862ad499b1cad2618a589c539304b186f389aa9c9828917a3d87b49d3cac8c1af95f9c81aa4b17d2763306d72b1770799b2c4d93353d8e093a799ca789727c93999e4c1658772049b2c49f13e9fccc99132c15dbcc4c817e9f331532b49844b2d465d824d332947d363544cb0495c1d4ed3)
(k 7 11 0xab24e16d720e4cc678ab29d83358988fd048fa17250938fa161145b42e672b45d969f1e6314cf0a795b4e0e34c33cc55584db3da72b898c513b58d3f1f42c56d8a8fa1624c34daa89316672b45d96a9053aaca3898b133de61368904ca57074dac4cf6984fa561329726c9f85a2427d4334e8e2aca327e6a23f3534cdeb165af48988fa16932ecb113695b1596c7))
(br 147
(br 119
(k 6 9 0x34d291a64ad9679c7c1e71f40aec24d965d85d8ba204a949b2cf203297ea340aed820f6913cc3b92ebb69ccc13ec13cd764ac99c5d96c5)
(k 7 12 0x1ae5bc2cf311f3f8893147f99b2c65aec49626147258594518aa7a4b0b79cd479a161a6b5060ccd5633da72b898b51332d63e27d8b2b6582dcbf85cad3f7daa4658d312b659fe16146d332d6267af47989328e264cc89aa64ce56792572d658cb28cb1196519e6bb7db1c0c155c4c609a6cb99835d82931aed317e2fdf6a317e205254fb2e1717))
(k 6 8 0x10b0e24fe170747c13707678cb41d8aa9136264519845ba261635ccb21642d2ba3c1d6241d9ebd133898bb8ba3eef))))))
(br 136
(br 99
(k 6 10 0x8f8c53d9eefb023d6a46de69326e263142c63262a0c8caec7ba6df6cf1ee4e89912f65bdd338c897adeaba3c23d329d0fe4f91eb116acf89895ac42363da6e8ecf3dc6789d928b7a489d8cccdf6eb)
(br 84
(br 98
(k 6 8 0x1133ecd30b595b2c29c4cd56fb3dcfc34d4e7db0487c1c5249b898a729313818a4c4d0714e5acada62d5e646d494b44dce44dbcdf6cf)
(k 7 10 0xeb53c1c4cceb09381b3cf73abec275133ed2e29c99a744e9397bbedd63ac13f3375a760e14e34d6a4cd474ae061d51b34c9d75c4c2aca7a56931ee9b3a8999d72b4ebed9f4911b4aceb538f729c7d2371f23e12703126eb678eb7bbecea32ca71f48f849ab48399bec539f63ebad3b19))
(br 79
(br 98
(k 7 12 0xcb1971323e93bcc4da2624489cce331b0cb4b99e3053233c5db064a3cd6a2eca712e67ad6362931f87847b3d07304f320ebb20e25c7f60b2e672b15641d7625d971712514f356091944ca794e5a88f99cad9f03)
(k 7 12 0xeb09929dd624ef302da4c7f95c0c92bad9ed70a78da063ad03679ee1965c5d69d1033ad3b352c667191d61354eb04589195253aeb9991927214775a764b270b54964e11e274f7338cc0d170ad58855c0d1b3ac3dcccea1f4f307b3e94eeb4ecd59f1313365a2e9aa7e45c53cd5820b529e6b1b67c7c659e6958466e24fe929a9192f3355d935589190fb354eccdd707))
(k 7 11 0xd3bca3ebb3dc3eceb49956699394d8930eb43e929b3ab3c83949758bb12ed31a6898c69b2ad9eb120e26cd36783fa1eab60b1409929cb595ca5ae7d8bb13335e4a4ccf78ca64aea26a70ab2bd8afb60913162fb0bf898bf7dccc5d847adca72fe262d49929daf29759250fa53c642855613b1913a29ce33549c4c5a94316549cfe4a2ac93898871c456a9ea3cd448926c57da059f03))))
(br 140
(br 94
(k 6 9 0x29c859f62852e14623da69183a74b48f70f7659a733a088d9ee9b07b9bd365bb4d228900c6fb48c6d36245a6cf19628cd51ae7dc6d2e1a6d567899ce60eb1)
(br 84
(br 96
(k 7 11 0x20c8723c23c93959de4319669c7c3ad070f695c6d574f8aba7c519a68724ceb350eb13ecb18aabac90b11eeb9a847ceaab42c3b91eeb1d6cb49c5c16e0624c8f9d5a640d4618a751069f25262a4dd6a728220c9328e3efb0a37d8cb7b89fccca38d89327e830cb99a7dd66f)
(k 7 11 0xd33dcc508d9a67bab667291ee3dd5a4a45b9a733838379d4a719efb8d87d11b3acf7a19f675316737109127e363ad963ae0e32c32ceb34b167219e3ad4f296aa840fb28ab53a629127b89312644a8c8d8f718f0b3ea3eb73567e0a75699628e167ba7c5195a4a4f731596930c211e37975122b53a50c6f3aadc94b55d741))
(br 99
(k 7 12 0xfb2525d98a7dc6c3bd76274c57d8c51429365913126cb162fb8da5c819337da361f6912c55acf19e176991264c83ca4d96a194841a6419e8f4996e4cd3f132668dbec7b8a199b2d3a13949a84911334e54246b2c48adc7b9063eccb5d922996284de728f237133ec2665227247a4dee0de8f0f29f99b2d62eb)
(br 79
(br 154
(k 7 11 0x47d0b1565d996525475b30460976a72165d8e6304cf498c533cbb42d222c50b51c940c248962a3ad99e314b117611d469183844984659769d0bac51d583330d7518ad678abad28b8c553c2c2892bab862aad0b2ee873360c0c8b8a3286107576bb050785846d2258a3c4796307162cb0ea5545d8cbab9ac8f4eb0666eb)
(k 7 14 0x81a7f2527e3ddd7412367b9d739125488973ae823bc49c5ceb9cccc5188f86f99b057625c62a668fb0596126c17b899099316b66789960924314cb24d825b099559769118a5d996264c1a38c14996f338d83dadccf2569ba861565da668e2acbb99b06061821cd6ef7092a751e1bd8245d9618460a829d2c56f3375d749987faec97ad858ccd9e19f1b7b9474cc99b3e0624a5bbdc4e96e378b758ccdd749))
(k 7 10 0x42d33122c510b35d468914e244a3949ee2fcbb9985faeca712b2ed7f339ab041766bcfe4a15a479356096ebf998bf85bac8d94e949431273f928ad30666162ad14e50e66c19ab3c3ecbb518bb608c1658a31265899ed3182cb09733e7265982bb228b1126cf1769ab0606ef)))))
(br 148
(br 119
(k 7 11 0x4cc7c41ccf37907305331312e3d899608679ede63cc304a33586f28e993dc4da64cc8147d7625cc165c9c29d61858a767835a1699226a760c0c28cd365889d5672524ada5c24e933f7996d0bb408d332d5355608d31974f1a628d962da81163495dcce0f0f)
(br 99
(k 6 11 0x46d9667c7c4ea5a0ee9326e3623646de6932369b6781ae5617525264ee9318a33de683132678932dd35b0a568f0c59799e9b0994eafdd713)
(br 94
(k 7 11 0x2570f25c2853aeb196265256985ba9c4e92b53c95d6d716e8d9a610f4d8915bb4d1243cd367834cbf3786ba756f4109d5fccc43e36a71a62dd3b2575c4c75869c3e9e4ac911970f0eb34d236d99826d22d3272a3146275962c5a70f1ae50bae4b07)
(k 7 11 0x2dcad354c10f6609d69929c33e3633de66aad4609d616e9aa767e176c1126cf3ad03251266992509334d6aad408d50914eadc1e64a8175824e4e6996f5d24a53cd4498c54ca0583130cb4ba7e6798216ed315a14f1b95a5c4889b24d5a1564da85aa79b3ca091b3ce9219e6996f2b9c847cadaaeb2569a89316e3ad275553b0626284c10d33ac99c6d2229d836d0cf1d6a7488d550d260ea9))))
(k 7 12 0x6bc2c4993355b1489865a34859545da169d0d21231b43c8ac592875a17138b91726a32c9d92cccf714e44ccb929af0b093348591544540899b2c938b865976812dd322ed4ec595a7c0759accc49b154e45e0e15649cac67d55f6a9051b4c69b14cf1351bc81aaaee4e1a665a74bb079a7d964ad275db161eef))))))
(br 140
(br 84
(br 98
(br 101
(k 7 11 0x4ac7fa3e8bc9c23c47aacdaf714e30c60caeaf1b25e24d4e26b2f1571f4b8de20d1e0ca4ea2cd30ea3bc6d3f33136144c1498a524d2e3791e127a091e53cadfeeb16222c931568308b4e9fe8da7d820eb7fa0d33210b127d1e2c50645d2627cad0de7fa72888f7aba0d32c7)
(br 96
(k 7 10 0x8daac55926eb20ed317e4984588b1d4e6bf758bf1267713e8f55cdc264f60ea5f4989f2bcbf4587926a7b47c4c7d8eb5f89d23da62c4528ea8b1628f95efb1ee81a4275aae9955a0c24df62ae8b11e8daae9381843a748f09fcad0e49c6da621c752c4379fe9924dd6a7)
(br 86
(k 7 10 0x11b81a2ceb11149abc7d935539133dd1b0baeb4d87dc0d1b14eeb49b3c2369f24cbe444931fe99418cf1fe8da7e261329d25675a3c4f9271b53b4c2bc8b126eb9b8819ef571373dccc5397eeb4e824cd49accc91159539269abae360f6910a7a4a82eb7fb0c4189f26536c7)
(br 76
(k 7 11 0x4dc6d031062e9eeeb12b3ae6e20d3a23e5f8eb53cac918d91d24275cadfec323e47cff445061fe8326c8f898839d69d23c4b9d71b53b4c3ad629089bcfd218389b2065b05f3a85f4f90341cce22ab07fa0dd63ee222ac81a269b24e36c7)
(k 6 9 0x18e26b1399a7c910c73ad6253ce48d9223ecc329c48cd5211a675a3e73070fb7b8b1cd48994f2b8d863bec61a6c55a667da0c4fa9e0646c29e3619f3395b4c9993329e6244d2b67c0d1f11)))))
(br 101
(br 86
(k 7 12 0x1328326c8b23625c8b7b9d44b83ab5516a70a13ecf60b7153acf70ef4d4f66193e5bccd1611199a7cc32229941a748d91f7f96e16e1ecba9d6188fc9d1b3ac262509753e5b8df336aa244ae3e26a8fa66891339ab06360ff9ab05317b88da66a12671f3ec978a74f8c18fcac7d8a322d42ef8a89f3fdd693)
(br 50
(br 96
(k 6 10 0x11eb104bccdde7509d2c642162a51bdde831168b8eb53847d3a44963211124e962ef09d2946faac5e669f0891d51f4b844963334f88b224612c51e1d6c32c475a7d4f2b)
(k 7 12 0xc288a3c4ae371f42c9388f99ac447c8f9988f63bdc8b8c324c8950845e669d88847a8c51a25624e458b1c6188f1124bc7e672b8d895d5c58a229ccccc77bd6c2370b16222d3f3390c1c419334f84598634d633377823d4eb130e5623c8313b33106fb63c5411e4fccd3a31c90a57154a5264ac90a7d4e4e4479432b7b89b24c37a0c8f08f99a7d62eb))
(br 68
(k 7 12 0x4547f93b2146c9989f2c51e49cf722a7bbac4193f334e87594258cae377512646d3e24c4f8c395c6ca0bfcea256c31d64adee13a8327e668dd651a29c8f1bc8da7d7a14f4724c3a9bc9593eff2668f58b04759ee5553a06f99af41bdd61be66b14787d9d46f2668f11653a7e3629cfb1427dc54f77fce49988b7791b08b5b88b4f8df335e8d346d271261b53e37ccc8bbad62d5)
(br 80
(k 6 9 0x831861468f22d7a256eb3dc8b4693ea70f7256c11eeeb3093130441bae5218f3918e8327e2a931333acc7418458e65918e6720eaa9d)
(k 7 10 0x12b0967f9aa4ad514551ea710631ea213363a0e2a9311e50d5547c8b18e999d68f958c734c6d11ea541ac431c95ccd1e2672b8f89915625ccc30e665ba2c75c7449d154999c3ed8e1f71547e4e758931867da966683aaa7495849bfc8d9a64cdeeab256d51a9331df2717eeb24eab1d6d509395c6eaa75)))))
(br 95
(br 86
(k 6 10 0x2667ba3622b1b81a2c679ee7f98e3dcff2167b84fc44b799a75164550b3dd06eb11b4488f67a8c6786f4491f29cf77f88d91175a1c83107446667ba2d3ac3)
(br 68
(k 6 13 0x3fc7f93a0914add729baadc42d3375c1c28d3e174a52de560c38f91e7d86f136518e6fb29c8b30eaa9111661cace31b116518459f6ff3a8eb3ed1ac1)
(k 7 12 0x914ac8a88f0ab28d4a176229130b3c2dcbd21c83244e6a71fe3ad0746c8891145b3cf7559d44bc4cccf95c6d07aa8cf26c4ce56eb47883d55069d1820a322e0e235820714597622ab236759554ac9f30a3d9e10e3ad3e489cd4e19e75a3c23556c14ea8414f150eaeb0e2cf8d87b9d4a72756e2aca733c9d838ab29c485d69d4c8958ab3ab3c6792b75a76227d)))
(br 119
(k 7 13 0x63a6d2715e3047335546638af3049d1462bd3650b54c790c2c978af33cc79cbec19ec119ead938c715b270c12b4b7458a1578ad63cac63bee2a1cc8392b60a8424e8b4e98ead99b0c9ca0e12d3b0b225cad8209649a3e47cac1651f95c85aa23ed520e1632b6ac55364542758623d9ec156b4c23d9e10656ca54e3041274156c5427d167db3dab03)
(br 125
(br 86
(k 7 9 0x63a0c750ff619aa89083639035b91f3dd869d23e5b885cfc7fb0499a371557a4c30d364cceb35427f4557c6d261358da6c81a369389b3c819ee4ccf740c67bad3a7f89330d031153ad2661cac4984f61cfe363adaaa7)
(k 7 11 0x3043dd1f61a246095e47cf76198e9d051c7d869320625c8b3acc72c88da0745484c7338712acc723d22cf13f2be0e88875609073ad033dd1e4cd2118299a07451825bbad3a7f8631cc75b0c484eb28cfa329d424c8b5b8650e27361a46364e53f2571b07324cb167badaaa7))
(k 6 9 0x10b08b99b0c459360d529cde2fcfe16d30a71ec9b6994627451922a747c21c8b609233561c6c6196e23d4e8aa16eb))))))
(br 96
(br 94
(br 101
(br 68
(k 6 8 0x46c27495a3def690bb938bb0c669a7e3629c4acc669a3def5722a8fa3618d1b3fd762367fa3e9f69c8425c8b5088b4e94e46c8f9de9d5d837a348db4d3f33)
(k 7 11 0x14abb2367ba6642a9c21c8f1de362ed1f1f683939ee1593ba3e47c5e669d0fb30ca77f89f28cdeb108f2154e29c33a8d6223cc322c35e36999eea74e9c4a989722c4b9164fcccf728d4e46c33bdc41a8c41ccd3a1ec1b6a699a2c8313e37a3576a1))
(k 7 12 0x898f9eec312e45b3c929062acbe7f85f1472520cdebb1038e9214cd034184590a3fd3a650b7378ff31a2576a710b51867a670326667a8d860df29146ff0fb318f624f3337a75762eca3155998bbabc0d4eef04fc2d1255d695388da9c896790b33c8da9df640c90a9c3fe72484e6a101bd3a6ac0cfb4184cc0dde2b27fc851b13a7fc0d4e895d8b10e29d1168b9214ca25a6d7))
(br 119
(br 144
(k 7 11 0x6f3ecc350aeccf256859f6a71862c597371a62ecc319653b4e5613b53d1e067d81f7635da0ca3a77030fb9fa9ea3858aac0c4ed4e50aecfb0771ed764fb2c65cde669d1a6659035da2a34e3eff142286064eda6d5)
(k 7 10 0x1761cd13518af44d862b5a62841d55a9d08b619a665a3e6735058b2c58b4c2fdfe34c834eaec4e91f7da8c2c4cf4793b33ae869996b11a6cf1febb36c9c9fa1653cbb13b559986d6a822c53cae8e4ae6627e93a74ff5d8a126ed785d74225762ed7e2ed0b51856a753e1ae9d5393329ccf47cd6af03))
(br 129
(br 107
(br 54
(k 6 10 0x12646d9e35577431ab3f4ec445162227b53927372ae8d9aa4c851b55f64dca1bfc486aaae921acc6d4f47143aeaae2bb378d9ab0b14e14e4c9427314e8da26bb29)
(k 7 11 0x4c485a2b5922e7d89ba869f92d4428ceba18913ae7e858489469d14f2ba39474fc5393f759128b9490b0b77591255ceb629573ae168b9bd7403dc94834e8e70b2ae489d6a74f91b26e284a72088f419370eaa762d5d173528e24d9e18a275066f21699062a64e64ea9d3e49485a56274a79da6f5728e9bc6d1721))
(br 98
(br 54
(k 6 11 0xfb1fe55afc8f0fb55a0c2acb624c9f26a8f2285faac52a3d17130bf2aea227caf11b55d16b715745aaebb371425acb72faa9a529bd5cacc6d1627cad4995d2869b93f8d9ccff488912951ea7)
(k 7 12 0x993ec252eb9f8bb99a6a90c94498eb5b82ca6557370529329d4192613224e365b9cd22a72269ba2e0c28d224919283fe565f9062ae269bd7441c85321cc26695a6f5d4c96c4c8834ec84699769153a7c4ac328a74e92b75cfc4ad4f53a2606f308b29d92ccc2fe36abcdeba2572515723c9da7a9c29eaf37237139a8a7a7695a9c95c949dc6c8dcde428b))
(br 95
(br 44
(k 6 10 0x1373546a9843dd565dc5c5187ba3c9155bec20ce64ccbb28c834e87324483115958a1cceaa8755a9c2acb713b11999578aa161223aaac9aa759e6aa2ca88a1aee4242d3f4cd37ae9152ec55a9eaa99)
(k 7 12 0x912ec33cce4889d5d9dc4ccc29f10b4f8ff5d91a24c9ba16b73fcea89266234912aa9d4587510a459064798453c6b459c55a1773308aa469e8b5093303ac6d268b27d13351225d93e33c42e568b3884f94e7513a7fa6513211227b87da959e1569153837a4c495769950814e6b50c72ab23d5a28cb71ee67a3c7b846cad76ff0de4c94e7d916519771b355126d))
(k 6 9 0x15ef727e4869e8e88ba3b3c17e36bb2b451e5623c9f8eb44ede9d998a3a66cf0eb4ecfcb29089faac9fc6cdaa7))))
(br 79
(br 144
(k 7 10 0x3ac3fd3246a2abb17650dd67f8a38da248590b758a714e7fa368969b5c29c8324a2648b53c6d5641c439329889d46e767fa9d7620c133598da9da6c514e5da2a14e9d106b13285d92e45a8445a741bc928d0ee379fe996281bccb1b1329d1764994646d3b51d1f69bfd12cb)
(br 154
(k 7 9 0x2eceb1471b08b29e36d713a8a88b29d338db2c448897b865cce2aa1196518cb999ee24c44a8c6598e362870b0cb23ccdd623eff46c9d0dad769ab4ab907998bb08f95b4dee1cc911a6499b44dce649a268b08b23c93368bb0b2d348a9c257599293b538751166d6595f89cce36c5)
(k 7 12 0x1af251598d97e2b31b3ad97332367b87322576106f70c244ccdd634ceb6b91f46c8dccceb659331a6911a6f72b216465d8ca0c4e6629cd348c6d8b5d1761febb7b8ff7587319e53aacbb24c5d926898d88db4ceb6b8bb3ac5da668fc6d9634c8b14ef7155a0ab229cb112244d0559aec6d8a6d06f4957e6984ea2cab898c50a34782c9dd3b33658d32acbf7b80b3334eb2dd717)))
(br 144
(k 7 12 0x33c978ff92aec3acaf9993b3fe7223733958b75da9c2ecab34e0e274ab7d85bbed06284750ba9d091acc6d4e16e5399eeb9bb147da36274ab20e6642ec642e8e0598dccc6ac2e562ac9d08d39a8427532895dafc3fda633dd624ccf22aff7d839aecb6946cf8d8cf142d546e16d70935894e1426291b1b5d8a53292b4cc6b85f5dcbc49afd3a1af15063a992669aedfecb)
(k 6 8 0x17667afcd70fbada26c50bb0be2cccd3acb1968589d23c8391eab628a71564793953a6ec535d9eeb))))))
(br 88
(br 119
(br 129
(k 5 8 0x51a244eccc6391e85a942753f5191ecf1ae136b728d124ac50a2c9b3eca0b5e2a22d9ed5)
(br 144
(k 6 9 0x518a36b885a8c42e72b74d84c8e31541d969d16e619a67d8a310649aecd365bfc42d4613241a671529596c7041d1d4629d2631ca3083a85173365849cad3b2769b32da6d5)
(br 138
(br 106
(k 6 8 0x89275468b15e1b526515314e5470b18e5184ea8c3796e49a2e66cb1314bd394d8b59b65651d2b4e45ad16ad126cb99b4c16f3345844e728b639274cd3f2669fce546fb)
(k 7 15 0x256c3266bb1366b93256b4c12f699862ee667dab4b7133899f6a34e9fe2167da8c30d0e4191342cfb45ab58e4cc63851a2e671316399bed1f3909d698bb28e1613b0b15a47a2c4eaee67070fb5d8fb5189d6985bd168f0e256a76662667da7499a2d8ecb))
(k 6 8 0x5d9f66ba8c4e5864e5f68f0ad99f39998d33ecdaad0a37d9a6d50c73549398892ccc7f893639b54acb))))
(br 101
(br 99
(k 7 11 0x3551708b24e566d11651d3299c848b837a849924cdaf70a65754615a5145847cce2e27d2651d0b4cd5b2ba3fe4a938d84e6a695a6673176937b893126c513f3390a9456906478ad1b53218a568e31b15b13458a320d1f4ac284c50e236ab51713a78ad08f20ce29d0c31b9984d516ad20df7150672b5163fd061bc5098aff499171272b1f61be668347893a271512641ccd3eeb)
(br 94
(k 6 9 0x3fc7fc9c4f869bfcd536c6d33099a98892acd590cc44ce7228f1b216d313f3390c1c1b445a8d339c890aa6ff4c9aa1a6d544837a0c47cacd71537fd54e315)
(k 7 13 0xeb1aa47ccc3ad3a47bdc6a8bb978d53782ee767dc55ff212622668b5289934c8b368932962e1166d2673511f314ff354da23c899ad6d078d9531aa6d1a651a67358a93111699c5428e3622e67079091745422e9a9e49aa151e57d17485aa4eccdd69f)))
(br 107
(k 7 13 0xd5146a533c5b94694a3624a9919e57a8c2be6eb719f1b3989328cbb7f890a8c57a4c4d89944d45aa6d15e2bc39c6c6ac0d3607d8aabd2707129cda8aa0f1b558379037fa643e89b44b557626c8511b379fe9969af4133218585bc8515698455272b0735b91e6aa6c569375bc2e061aaaf1327310726acf9294e4caac06d929334747ca79fa2ad322a4ca4aa38d88dc548dc2dd69f)
(br 98
(k 7 11 0x41ca78dadc2f85f56aac899ee26f3975a3c16c67a44eb4789586f2be6e730ee41bfc489d68f5b847ccc91136539566d1153ad1e8b56c0c3dc49c6e160993987729e367fadc8f8184cc6da612e22cdaad1fe9955a7c7584baac4ba4c24d1e24d06eb4c885a4cfb08f9cbad6e3ec4bdd7130794b916ab2062ddf675a0d5ac7)
(k 7 10 0x47ccd0b11b5189accdd69f1566191b2728f638bd11f031aa44475ce51e51b1d0640c25c5f8db1c7f91b63a644b8ee1cc7fce58ea35d85593b7fc849f91ba3c0c40d06bd538368ee538d5378eb479514d46d67c0c928f78d8cf146999667227f2516e51ce49cc6cda14647ce47ba7223dd71b9ab1d5afb)))))
(br 80
(br 99
(br 101
(k 7 11 0x9317649c6c24d7615b3324dee0da8b1e44590e49c6cf74858aa50791b5761b58a11a42aecc5908a9bec49cac55927337bcc49588b89856a1c830bb28c938d89389a2e820ad30a742b4c31b99843ab5390994191abb7dc544adee14a43b1443bdd5a13e852347f91a8325e3fe5699a4d76eb)
(br 98
(k 6 8 0x11b23692c0c92bac4f8791a4871d68b5588f21c89a2d4aad11ba8a72294419769cbaeba10f1b25d1510e3dc939bbae920ceeb1d72f46e4299)
(br 119
(k 6 8 0x51afc44d39272ad266459397db562a9d1463edaa3ec4d9f6c356b3c22a7397898a649d10b51c5672bb)
(k 7 13 0x1370322b1b09f1225698430c951199bac519aa2ad5a2add69d1223553e932365195a46d492365f4c8a50671bd32eb92aec2951e24aa530d5a1d68327f2515b1b308569069cb54106d55e98697236999eeeb4e82a299aa6eb4fd332513f7bc448a9ef1b13f9ca8d76545250cf3912e4d93526d0f1b08b20d5620d7ad5088d3e0699a362b5ee9ca3d9efb))))
(br 94
(br 101
(k 7 11 0x12e45ccc1f71542cda90a671b26622c9728e36a712e25e3646e0e22c7d86761c6d3328e2a9d133838ff9391f0ef9ca747dbfe2a47c18ca353bfc99a7cb187da67638a9be36bb044a2a7325e5614a8ad146d338ff45576f7)
(k 7 13 0x40c7dbdc44845a253330e2a22d9e45467a45f61f71529c45b3daf1b044c6d3e6b91b1f6f76183ece6c35386bc6c4e5de7dbfd7699045c55f66187da2e662ac5f94e679ae8b045b3d22c38d9770708193345afc7d8bf45aad3a4cc45c6d4e1f6971337d8d781a2d9ed506abecbf8a8fb06f48afe0e5388f0de9d47440c9b42d3aef6790722a73115b19394ebbd76a3))
(br 119
(k 7 12 0x4993b33032d3a165216accd1622b133ec6ac2d462533f33c28e2a67b5606bf1155191533ca39381ed3a27596a30ad1cc8f8a99e2b53a8b9992933e06c31079986ac861630ca309d85c1cd58aabc83899c1c45b2e2a4cd0322b0b94861d6d0319681c548ac85fe40d33139378a334b0c51996931034cccf92a7242d338391565a353abb)
(br 79
(br 98
(k 7 11 0x3daec731769945c658cb939ee137a8c460623c5311332e8244d0324e4a8b1266591ea78d9b47fa3614f0347a44819962228b32d1e32d0724a65a0f4715a65a0f3511f3688b2c9639ac4556444bb32d1307322d565d88b65cd637330a78d91b2acff4c8bb22d9721)
(k 7 12 0x11b8583d9171b40d2167b5c20e8aa9ccf1ee898e69b116938d88dc2c92a6226d4a22c9b44bdccf1ab15819334444953356e364ce0e850de559fe995d89b222ab1ee22d9e8f206ff1ee539cdd6bf08b999158d915758894548acd5211d649bfd76cb))
(br 129
(br 95
(k 7 10 0x49a8c88cc4558e648976a50ad278ce559225db3c10a67216a32a29999e8f928bb27622eb14613595a3d9e3fdd633ceb888a31461ac93abc5448656cf6a851c546b89ad5d5f95b3e368b11e558544f756946ab1ee545d6ff0de4a59e8f9290b15a1272b4cc5447b3e366d)
(k 7 10 0x4fccf22a678f733cdaaf1253394633c90a2636bb22a1aa8b67817ca726636895db5c9993f33ea20be7faacbb4c9331ae6d24436bad1e33cc30a8aae8647ccca1bac489d68b15e5d9266788b559b55ac5))
(k 7 12 0x7dd6c2758b1318a5db2c65a16678ad061cde728f11e4eb2d8aeb11e5f88f7d88f27596f70559fe995d8cf11b3fd32bb6b86bc94399127599f1b073389ae10b335dc1c20eab5da6467a16d55f8ab30ca74dc17cbf55a658a2fc53b144ea367faed9721))))))
(k 6 9 0x15af70bb2757e13aeb3dd5a11b4bd258a9f15a1d7293dcbb5f87faedae12252d258b031ee274f75f8f72ed5a4fd392367d94a4bd258ac7)))))
(br 96
(br 98
(br 119
(br 148
(k 7 11 0x69996494a12dd766f16e6984191ea96592124e815da642c490a64a969a9c4866620e93ccd9655d3385a2613b5b65e33c4b8acac21d4f99c1c53c4da629e53d554c6671579867d5c55c9796f2195a275d16e5fa5e2dde733496068b)
(br 156
(k 7 12 0x196799a67da26266cb34cf344cfbaa8cb28649e66bb26ad3928cb3cc7d8fb2869990a4ebb12149d324ad4ed3b0a7449d9626493a7c266534f893a1e8913f2b4ca05761965d9bc2569d5da6499a1ea769d4c5b9e649d9737)
(k 7 13 0x25c9f09f93b2c45cabccd3e0e635a7d32bb0a9699274cd0f65a3c116bf8192765cdc495435d899a8699659f622cfb196256a3a76830fb398c7435d8a1aee06257474eda699b08bf2dc3d8835bbec99b2e6e0aba7ca7333ec1cc9298e6681a64cb1254f952112bb4cb4dff21)))
(br 84
(br 125
(k 6 12 0x1d693679372671b5787f3ad3f26e1fd072b55ce422c256534b916ab08dabe56933894f033a2526af12b39926ab9b83a9628b24d4e475960939babc95a9e8faad0721)
(br 137
(k 7 12 0x13a2c469a7d1ea71273f8ab23d554451b2ab29998a723cbf75a2c2368b2f2a79488f27c46e66af26423e6a88926a79c9273ac446672998cac458bca9e5217f3311ea798c0c2acd315647bae721d73726675aae6317)
(k 7 10 0x3cc4ce36265e6ab11e4192f46d4ed314e4c52995a2e20c9f4ae42cb10b22c4391e45a9da626490ab6484e20e72b9bccc48636999d64e5a7175589711b99a7c0ef334b8feab05f1fc6f27e667589f90a2d9707)))
(br 129
(k 7 11 0x2429909319e8b94a9c5f8ee8885f95a811b40a136a9e562857e7394c942b50245d12176814c836a9e53310891125fa666210649a9c2bcb744a2e531305593259ac8bb2dc4dd26af176538a75fa6642fb)
(br 79
(br 144
(k 6 8 0x34c588cb40c94495764cd970723641d255d8d76989d1171b13b92bfc8d9fe194de45ac596890738d85f3fc8d9ce0e29c39a67075d92546c53b5da62ac83a229d176813fd9699)
(k 7 11 0x494bca4b2b02acf3bca06569911e1172b17643d9717408ab1ee93aae99d4c65957174ccc429e6916596858d78d92524a53c6e0e32c29cb29d24e5be6687893a2cb2ab20e44c6e262b24085b49c6c85937839964dd538986d227338da2c3dc48c6eb250c8dd649334a9c888bb5b88786babaac65aed029995899aacbb34c87a66cb0abccd5669c4e2f39))
(br 139
(k 7 12 0x57a4c5d956991a609344c957641c7bc944ccc55625c9323eab1568f65d643ed5e698d7126775d93334cfb0ad3f8eb47c4d5608794d4a971628f15a9311e87aad97391262ad11197214c91b0938dbec2ac53aee6629da70711ecbac8eb34c16faaa9e662ac908fe7593aa769c1c4bc57c6d26fb1a649a66cb0a74e91e578af2668f55c4e728b)
(k 7 11 0x16e65925858af2fccf49636d70cb14eeba992b0ca5592b5f94eeb32c929560b3598da52bb9989d29ca799eab69c1c49d760df33659626789d5b93f53cacaa6a7b3d5624c9b93ab7126b14481bd76730bf1bd769d07f2caad32fb))))))
(br 86
(br 119
(k 7 11 0xd395a26618817dc5445d6227465976818799e13a47aa44cccf699335d9f6818ad54588c32043791e40d4d373fe6654e1611ed367c9429c8b69933495761339aa8d9629d256782755359152ff0754e90f1ec8b4784ea2e9e0d3254489d65cd58729)
(br 84
(k 6 9 0x11533c5398614647b4cc367c1c2bcc38a91b3ad9efb0a3116c38381d66ac365ca46798647889afcfb21649b2d0331)
(br 129
(k 5 8 0x4a4085a2d028998889a0450cdaa749652d7051a04e2fb)
(br 139
(k 7 10 0x27cf73f9a75904093f3389818e373513333cbb40b4e0e7d88db5cfb1133acfb40b3c65bdc1a649b5d3e17645926d740c2e4b391d619eeb30d1e21669c1c3acd3839967955822d7e931f62fe16a30eb839273acf77daac92aec999767b89328e16cb0b12ec930de8965b4d0331)
(k 6 9 0x35ccb1566b9252229cccd967f15632e730b099a06629c91146d396bb4c2acd332c6991e89988a72ab13267071d62c434e669d2370b658d313b0b6bc967335)))))
(br 80
(br 152
(br 119
(k 6 11 0xf38aafc2662a94b2c132a35f8265471517b3322a8f6584d1948f47d86892663ed0b519298190343d86a704bccde6618c32526abcd164a6062526505fbce66d551b3c8a85ec2e52bb)
(k 7 10 0x85a8c90aec54bac1172b27e4e758cf0da9381c4c8a8730934caae422245da660626446a16895e853926c333c22e6675b541e68d3f8f349aad52fb11e3ac3faad3e2ac55a6a5562e1fc675152995a355226a85c54eb08993a1e8f1073faad7acb1d69093e3ad7a42e062f4819d6cf47917217211e629dd6bd6a86d1d643ceb6590b5daf652d7))
(br 146
(br 148
(k 6 11 0x2349314e2fd26d71d63ad035d846d333ae8e7fa35531ee87cd596bd0cf30e566b97613ac3146cb2ee1eef)
(br 156
(k 6 10 0xbb0a9bfd762ae169f15321e9d3f8ff5d85da35ee27d0f85af4355d617aff27576176bd0e69f85b5c8592733cb7c2e42fb0ff619f6146c34e99e43e160eea98e46f10799bfd76ef)
(k 7 12 0x35dd63ad0f65a7d0309f3bd4e156a524e1608b1b6a2ff5d893b2cfb0694ebbc0992f4c646b2ca8beca3bbd76ff449271f6659fc4fc2cef1de85d9432d3e3ec8397f1b5d8679771b355af510bb32e663bc4cd968b83a744cd3e126bb176bd27d964ddde7da26b321)))
(br 119
(k 7 10 0x1ccd51e6838f32ee6641d869d0f332c45b0d3aa914e4ad7699045845c1d46c34e8ff25683a75764ac619766ac859e1765d1e66f226ff8ace42fcf629e062744cd16cf7987b28c8b20687a9c1ed464d516cf618459869d65833e66619335ea7422d1a4acff4c8691b4ff61c857729)
(k 7 11 0x4589f2a54f2109381c4c4ae668a93509f99977178390715629d8649cac87a268383f9feeb43e56bd9488911a93a65290bb468ff3fa7c27d122252b49906a91164fa3e5d899ca49fa893353cff9a91f2747f29d530790b2c45ca78f883a2c47d965d94353af5121965dc7d3245446d168bb3e720bb4c91653c0c7587f21e75a9d9641c6594f2b5daf652d7))))
(br 146
(br 68
(br 101
(k 7 10 0xb113abb13a23e85a8d0317132589271f7392ed0f51bbc23e8e7f93a1d65d8ff879fc8d9ee4d61e6353af48b9de1df334793534cef13a28c9334dfebb2a69ba37331024ea370b9c85be66810d3206a634e365f23eff0aa8d91f7fa4e429f)
(k 6 10 0x40c2ddd62dc5baee42bd0bb9489d4a4d5878fb3fe42ef14e3bc42cbb40a6b03519031030b2ec40bad3e0a724d6e77c0e523ac3fe66266ff77aec48851a0446d335924cff5dbee42bf))
(k 5 7 0x95c8442e433909d9cbbc33ca7ac87789d53c2c75946cf9cb5c35ea235d3abf))
(br 107
(k 7 10 0x77a07292422f5d681cdc8b92124df60bb37af532b1116819a642d15a08d332e2e9f0bb77a06454cf4588abbdf647c75cdc3ad02d58ba8c3ad7a11320d7aeb40e6e10b5ebaca1c0ce634ceb43c75a1e44d15abc0d1e28d0f038d0d0b27eb75ebadaaa7)
(br 101
(k 6 10 0x4dcea22f3746aa453af49997628e8d26546ef037a5c9322ca9bed5245c1364e87bbd4649c9992720f33859078fd4d3e8110f9a8469a69f11a4594ea9958f74cd378b827e671543dde8f)
(k 7 12 0x24c6f11620d525e9945e94381a3c22eeb5489fbad7ad52165da064550f328d340c43c3d1e43c5189d96c4b87b4daaef1de3ac8b1debb4f89bccceb19e75a2cfb5492145c8bc4c7997640d3f58d33194d585bbc3bdaafb51828d6e2a4ba651de7bb554ebf)))))))
(br 136
(br 98
(br 84
(br 152
(k 6 9 0x12b15a43c33c9e56cb15665a661573f878ab7bbcc4cea63cc8f1363eb2c43e567155b4c4cd566190f6587129ccb10f38aada7071174acc79389b2fc69a5aad15794cae0713)
(br 164
(k 7 13 0x32cf343c4b8d32acc31e69b9f8f358d9f1b1a65299721133658ad8d91b7996323663dd46598e23da68ddb657152366798e4cd0346e8e1dc67a6c9f99e4855e7ba664cd8f4f9c8bf31c7fa365598e53a5c31e06a3863bfcbf2bccf4fe661fcaf46c41b1e2a7b9585f88395b1c6198e578a55f853116499dcbf26d9f1b79bec4b84dce4f327cc7147bacad9e4ac9492946e8e95b3e0713)
(k 7 12 0x11b13261a9490b3c9ac548ba561e7350cf94cae361263d87d29d1ecf81c4c45d2b19eadcd63633e064acc71ee32c79afe660f7333dc7f63a942b66e63b3e5a0c799a6e51c20d8f4f95cb42b6a64ae96a7cd62a33c47d4a8a94f67cae42fb26695a6a1e63cd566187f65ccc4accb99b4e5a4d61e2b32b21ec326687b2c95b4e4307)))
(br 76
(br 144
(k 6 10 0x29440cc752c9431e5631d4a4cc2acc7a4cae2b1f25e6385905fa797ec747d4a17655a2cc79f8559765fa2c9c89fd6656c78abec69976266cb4f8c30fed326e5664ab6ccd1707)
(br 99
(k 6 10 0x96a72fb44c98841aeccb8f8a5133b69069bc553f7d8b4a72a50bf45a073189a04818fb3d91b3ed134b90f40d4a4ac65977333ee2b49)
(k 7 12 0x1392360eecb20d2e838838aa0411f6bc6d2e54d1b8ad243f8a525c4fc56922fc5a92ecb20ed30876597e46d3634dae83aec34d135292e28689d4453d2b4ba2b49b59514e48ad26a625d0724d4323ed34ceb2ab40c5c3ed1314b251366bcc50204daadf6989ec4bd2b4ceeaa54569303)))
(br 88
(k 7 13 0x8dc5c7db1c67c0c0ff5299f0331e4a19f0395da47d997210cb4f98e32df63cc63b2e57150cb13f1b2567dc0d4a18e55ab481a3d9e1969f196c7196fb0e25688b27d1e65cae2a691f62269b226ab226d332c658ad5591e8b8b869cacadc6d0711722d56698cf2935b8dc4d3e116a54c4cf19e898cfa7bed8f39029dae6d33e0619f1332d8f29)
(br 156
(k 5 8 0xfb41c44d565d8bb25d9641cfb18699b2d1345c5c56e36266cb3ce0e46e269f19e08379b3df6c7)
(k 7 14 0x3ec9ba671740d2b22e33e07250cb8b9133ed8e45cc78d93f226cf8193313e63c7c1fc672fe06638f32c6cb4fcae2a40c35d16fb256cb9090f267030f73f25e2fe6627c99c0d0f95b3c19ec78d892b3e075126e9985d9969f0ad4cd96c78f82eca723c936bc0c65a2c15f4f7d996c71e622f1b6b9969f95c54d34922645596455518188b41c83b2e4329)))))
(br 80
(br 107
(k 7 11 0x29c799f68db3c95aec46e928f8fb49c67c6c9fa5e2ee4aeba893903fa8df68d9d658d2b3ad1b45d262b170f3162cb93831936b108b79936cf8d91b484526571511b95a2ecf75a7c24d4a989d63fd515d84d6374924b516789889b9b9570f649cdd1b35657498a895a9c679d72514e2567b22d9e4957652531177254dad65303)
(br 125
(br 84
(k 7 11 0x2fd07a8a9c9f92f75bdc4ba0e75a7430cc718e75cac834e84e8fa3cc5932aac3cd5e5fa34fe187072fc6acad4e1fe95b0d27151864e89330cc724263cacce1944acbf8198649c55221212d4ce57c6c43b1de6cf14e40d9e185ee2b430cf34392b4fd033d86755b3c479aaa70cf4090e2fd1a559fc618cb56a4e2b31)
(br 99
(k 7 10 0x24a98bdc9889b92aeccf162454fe2a290c9576994e44fd378a8f367933758eb5f93f2949b8a320cbb2febf15468619e6cf1e64ccbb3cca619ef39597f159a8204a5264ff151634e6624e62a75bdccf1214caed3749)
(k 6 9 0x33c9912b3ce2a6788d26d774919e1d715959514e55a1362fd4665d2490c957633c9c8912ee93151319cbdd171722a679762b492aed321865fa44998578fe9b0b547cd62b2b13651aee9303)))
(br 101
(k 7 12 0x9d15a9ca1eb13dcbb2563dd5a5d84add6798b129cbf1fe665dc1e428b14e1fe2a43c95bac93a2c8a933839d67f589074951b24aff5da7c999767b899d262a13b491ee2432b5dc95d657c949625dc3c2c4bb2b4f20f31f95c9d153de62c70ad4993e0feab0a71fe568d27c56a4e2a7593313ea726630dd687a760e2520b5b1cacad8aa4ca73de62a9)
(k 6 8 0x4a6073123646cab81b3c2a59e2a5494ebac959760a799aec5dbae2e3cc99aec5dbad3e19ef319e43d3ac30c34e89f53bac678eb53cc55307))))
(br 86
(br 84
(k 7 10 0x4d92e41858cc34ecccfe49c5427cbf7591b67c4c948d330d3a2fa9d75822da6759973312b75a3c4e9371f8ac1c1d669a9c69b3e0e14e8bb54c76591f27e81b3c2fccf408a74793f6a8cf63c5432d02479aa26ccb13f308ea8363bddf731)
(br 76
(k 7 12 0xeb0b783893a5a69aaca4a75973347c5b997150a8d4c3fd6556286939a692aacda1567f0f755a6c35d3e3ad074eb4e920f78faaccb0fb35d1f3faec1fcaf32d7632dee9b15e5d89f659aed340c5c454eb1767bcc4a8c95f6102bb24a2ee63296bc0c49425727589767bcc40ff338ac7d964945da6c9291f95addf6c7)
(k 7 10 0x12513e408dad71d67b8ab3548f818b71973563beca793365899bad3f070166a6ab355458b98f390da5398f2922a759162630f147153ad3e294eb22a758f798a2d8e32cc334c659a64e516eb266798ab8783f96f3375a7e0e1970f09b3cbad1b22ad303ccad17758a745e369f2a28d9a622a9b3cc0daf49)))
(k 7 11 0x133030e647aa44fa063ccfb1f6819d6a72263ae8e958eb79b3cf754afc5da2e1a72b2ed0f2722ad322668788769aacf29f58855cac3abdc878ea47a9c3ad3e8793343e2e0d3999d7534a656b154b2c7ba0645c90a1f0765869a7c67c0dae1ee275d65d87faecb10bb75a75966ba7c3ad7e6bc0c31d2b0f763bcd7e6b9c53325))))
(br 88
(br 144
(br 98
(k 7 11 0xd322cc31a6618d322d57390976998645956a90d331caba38d72acc746d261d72f46c6998655c1dfe990977d91b619d63ec7dc0ceb1f675bfc839ae7da4b1b449073be523bcc33ac8d88363bee7240c839d71b1de4fbfc7db1d32b7045cad8e1163fda6ef3ec4ca7222cc7b0cae2a21eb0893a2cd39ca0454aac3ba56c7989d61564daa49f0ce4fa2e0ecb)
(br 80
(br 101
(k 7 13 0xef1332b1e6959f6113334addf490b53eec6998e65198e1aaef27cc74cc8b93e63d44864e449502893389b4ac77ce46a98e99225173125635df6eb17626c7f176518ff0b4d57a266a32edde2ec7f4f8bb27c1fe8f5f2673509d35666ef2a661bfd1707)
(br 119
(k 6 8 0x2ec2ee5ec30bb97b1c5d9f6224cf92898c2c8abee72a312620d4681b5413a8351929274ff5d895bfd870718622d9e2065218692ce53a1dc2651649cad8e4544ae726bcc50714945b3daaf3)
(k 7 11 0x18e99272832721374951893292ff4caec4c86395e67c967246cab31e92f310a14679c5446e4b470838394e4c441b3d0792c2e72949073547dbcc40d463adaa51ce3431d68d881518af19d1b798819d667965aa9ba48eb1d626c41d3eeb6a9560de9b8dd1c933fd32d7)))
(br 146
(k 7 10 0x6546cab116ff13f7da0629695a76d36a89f95e81cdc47da667b5536ef0d33b93634d322174f3fc69a9e46cd37fd247f9a4a396e7fa660e42cff0bb28c79a1f2d22d033126e8d8bb46cd37fc1d12cb149a394742cf3838519264da9507136cf09b24e173926283a64e2d7)
(k 7 11 0xab04ccada64e53709cd1c9969b55363cd12ef1f65387da8d6a4c8eb3ee6ed709f6389f0a377a2c519364fb4daa1dea326c9f1334096e8b1aa55b4e7226c4f881458812ada7395487793ed52acc718f2d0ee13e3b9bc936a956d34c91f22eeb4cc7da2c69a6628e8b34e722d4fbb0a0512cb))))
(br 119
(br 138
(k 7 11 0xcb0c3249322dccb22cd36aa245d889ce54614645b0cbb838a7a4de630c8b4cd961bc44d2b3ce92936aa8434e0e1170b30d6e22c45a044ca4c4c916b77986734c8b65b1429e814d6c2196ff1b46991681aa91334c22d8622da65dc1ca790ef325699b2e92ad)
(k 6 9 0xcf2b4699e665b14619a67997665cc43ccd526b252b59e16c98c2d13030ad3cd2e525129290b103a5a6cd51124dbcc69b2e6230c4b1e6619a69b09d3eaec61a6626da61fca14eb2e0f0f))
(br 98
(k 6 9 0x11309ad567307089ce656f30ff95895bfe0e9920e117079c90f14e47bae56cb0b75a94e4fccf928cf2dc44a64ad89c0c24e363cc4796e929332b09755916ad8990f15b153ad96c7)
(k 7 11 0x2ddab2b4490f45412cfeeb10f53d33aac1c939d64ae1f310f72170f448ff26b0f83c957a43c4ad4222d5b1512b50bad8ecb1323e8bb0b58da4e4d61ecb20e958a72ac9b6a889d4d2b65bad4241c4db3c899a70f928d514ead1e73115a2b67e15b3567c9606d7))))
(br 98
(br 101
(k 7 10 0x13a8db0cab0c777a3e9323e83a7c27d123f91f49c3c7f8de52907558ef1f68323f0f4ad26712627589f8393330c37a1649bed4b390fb4b8fb8a8ab31e623ac6994a98bbcee4d85593a63c55313ae562aca725c8b2667f43c99a7e0e99)
(k 7 9 0x34c638ff619a6ef1d63ad7efb0d32acee5f93626d4a47ca72fcaaa573f18e5397eeb7dc6c7794e4f8cf2acc33bca79c88d9fed32364e9fec314a878fb34d379caace23ac4e94a29dfec31de4d94ed313321f6d2f8bf1dc7f38aad3307))
(br 80
(k 7 11 0x619d679d25552360ff1529e7233cab2668f9391754e19d9f49838c712615e33c6cc767d25e6fb2067d867b1cc39c82747b99b0e0e02e9eccf61a744ad264ad9ec7798a32568b02d5272b79a164db1c79abdaaef23e1ded514777ce6927587d88b999fc61a669d1864fa9c1fc9d29e72275ab55838798ce932043387149b1cab12653b5662cb)
(k 5 8 0x16e6518e3554eef1f63ed6e79a0e3acab31c7f29d32bf0c231e2a539391f640a668fcdd12cb))))))))
(br 125
(br 129
(br 103
(k 6 10 0xad08344e6a1feb22fcb51625a88b5f9c45f96a7fa4a844a88f588eb26a91a2c54506c750c642557623c955587f4d48c8fe9549ae40c795aac5aa4d4224d5a0ea9123c569518ea5a9aa4d72a9)
(k 7 11 0x4d8519d68f8cac49fa324aaec1fca3588f71371563875ac447bdd56a11350db2558847ac63213d3fc54f754875a4a7f64ab48383f927498a88aa471d7b83dd6f494658222c951514aaec30692f714592c5592bf0da12d839fc27f07438eb41cff33026cda48c1d0e20e9b5f90748cff515d82dd3723305eeb9))
(br 99
(br 80
(k 7 9 0x12eb113944d234db3c558ab999621571d2332567bac549629183fa2c9b2ad4a2b455c7455c95d609c9de26ab05356a6c58a0d9ef70468ff5f27f0b9c859123356489b1fc6498c959928733c4d467cacd22caae921069d0f798a927f33d5315)
(k 6 9 0x8358c64475497b99e64a543ad35494f24d6320838a9fc4191f758eb8ca741fd362627521d06f707518d2344d36cf5482be8f9988f58bac41c5444d161d48741bdd92ad))
(br 84
(k 7 11 0x33ca320e9e867a5e573313d12e14d17496784d8ca9887f9eb5d473f27e4fc65a5c65a2e664fd46ad23e9996232c60ae5260e72b45c4ccb5458e621d473f538951494f4935aa84ad1224b80beb533cad2625d36b967c6c45d5a46d2b47d262dccb4e9621ec9f9d48722a9ec5d4e2545592624d6aa1126ad15a24e6ab967bac0fe47aac48a3acf5084dd26cf56972f7)
(k 7 11 0x55a750b18218d231cd92a72320c6a7648ab5caec5cb3c464c92e5762e59eeb292988c12c422d4e28d7ec99e8ab22c1cd729b6784d8fed711960a9d1f15a25c9b5c91f4fc649fd2abb0a4ac49faa2b94d95156e32cf7584e55ab10af965359c83f99e9135e92a103fafd4256b24568bf28d42818a8ad52432d4339176122cf1d6bb4d89b4aae417e955db25ef17))))
(br 131
(br 129
(k 7 12 0xfa45a7427d42232a145b3c4a992bb09b50841a7c5aa2e54d234ad3f92a6d622845253d5092aa9678464fa5aa6c955db5c9488b2d6921ae8b54992156611f48b4e8929fc45adc1fd36d307f4f89f3688f1fd16ab58853d62ab6783ca327d09e3fa2d76ad1474d84fbac9994fa3aacfa0e223d6aab6788727c9b13e4d9aeb51222bd2a51c95a873d4f9f576b9)
(k 7 13 0x256192952b4b999aec4cd52d31422ec558b95d9973329d2a2b4a7304652847913358c64998b16bb244ccb55d8754d52153ae53e15645516d707f4593ecb2d43d9161d487b5843ab666a754889ab425c3fa6d5ad315313f4faac486a69b58b5c4f831a7d62cb054b4d5aa70b90e63fa549f99aee2eeb))
(br 129
(br 107
(br 146
(k 7 10 0x409929b1164dc2c2de56759362fcc12e50e216c10b72e67eeb94a4c165294a8952b4a32d572bb22a43a5285860a4c0c6c13e95a9115aa55d8a527e6d4dac44a84f96aeb12b5f9295aa328b50848aed621427d2d572cf)
(k 7 12 0x24ca4aec54b3c2d53645875ac445afd2624c1c4a926ab5a4a2d9ea109eaa4c9499764a427cf224d4349324fa5a8548b764a4cbb45ab426acf49857a4d765aae412d4fbad621d7431333e96a11e3fad5533d1351c4fa5ad259f1326a36856a4c8354835a8c9b33c2e5464daee2e1d6b10b92c5d62ec93608b12859f353e8a7c2cbb14254b3d1719))
(k 7 9 0xf7162eb04a922ab24c9f3e8931d69f126771564add64ada68f5ab3c1173325293156f76084ad6ab928c2842dae4faab6790b2ec2ecc250a94117334e83aa8ca7a2e1626a519f576c10a34a84f9f5722aca313e8b50b3e32bf))
(k 7 11 0x34c3062622cc7858c15dafc9098e232875897254a2a24263a8429d5aa92e42a54f1918e5cc95d6cb11911954a9e3627a8caa616658955db5c948a563a2e609920a29b537233042453669b3c4789b6793eeb5c91325494ab42b5d689894a845aaa66229452a2a75a864ac715a4ce7228447ae417d3645ab62634d432ed0f92c5d96f7))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [102] [104, 116, 122, 134] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
