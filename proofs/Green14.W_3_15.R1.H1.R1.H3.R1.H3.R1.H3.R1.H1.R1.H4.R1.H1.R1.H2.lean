import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H4.R1.H1.R1.H2`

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

def rootR115 : Nat := 0x2000000000000000000000000080010000000000000000000000000
def rootB115 : Nat := 0x4007f540000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106, 104, 126] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 118
(br 96
(br 122
(br 99
(k 7 13 0xc334c2bca38abec1d315418184f6298c68f22e84a0dd611546cfe77a3d860833be5e74a5c74a7c849d220c8597dee8f6990b11b1073b69a1621d871f13b8ea3645d0b2a62afb51ab41d54622aa37d90b23aa927dd6bf13b84895aa49da56d38a8979d33b1a654cae1e10975aa62e47d252fc95bdc5256222549495473b20292c5e16b3)
(br 141
(br 101
(k 7 12 0x9729c47a8ce925e1473d47c240a347cd6128b1437f85d95a879a8ad117093a62e9f2624b95a42c39a27355381c6632f3fc54e62749fc4253545c874094345d228f5193d44ce94faf428d1e4f851cbc51a3c43a7c23d4628cbb4fd0ce225b074dc74cac28e0f3513f433f81e4815aa9c47a8c9f69be44251e1ac87212ad4b8b14f53eef)
(br 83
(k 7 10 0x10b459771723e3e8f77d94623ea345c284ea3ecd612a907348d764253916f311533f45d3551af410e9a84b97c25a6ef1135b92626ae95d8749d457e6a87619154752516e54ce4438c644ceb355192f3a4a28ef9d89f9ac4da6f9)
(k 7 11 0x51af49ab0c2d53ed30d32ed3e23d1354847a26d32ed7a1d24be13374745d947350bb34dd208fa2af5472509f92824d1f7b27e8a2bc9f9ac4df20874c53584b4ddea107cbae6e28e0e4753912737495f63e451cd626778871fc4d4c68f1264591343aa58627c44d1ebd3bda6ad)))
(br 127
(k 7 10 0x2cccb51c2c59c7477c4c10b9facd2b8ebdc1f2a1898d33e52b47925538a4c748990ba4cb43a6172559c3c29c28da7254e485cc45190f28ceb49598cb0b332da72f10b5994e2975365a8c6996642c4c946d365ce57a226c32ec89b4c2a3135489dcbda6b324e15aa39cbec69b2df315)
(br 71
(br 117
(k 7 10 0x11348c44ebe4c99f530d333d5b3517e113579015fcd55aa921e89a160c685d0c8fa173b9a892a030f44e561ef0f42d13a9acc599134dccf216b332e13171371531f848b387842a4e54a0626166a98b90f44c89a15270bf938b142a727f0bf44e6a9caa55af9)
(br 105
(k 7 12 0x27617b459592f10ae97cc5493a3e4ec97b2e470911f27aef9d8f73a4439ee74d16570f25a3e5d225b2b212f9ab8f9425350752f5f29aa2c5a9ef3b1d233d0b2b1152156625d157c9095eb2e8a01f68b2f7cc242a66a77cb6c313089cac4ad5b39548e928c526269914643dd33b59834a8c8aa56f72128ac4d7b0b)
(br 123
(k 6 8 0x102e98b884a631751c2c5e9318bbec15315958a97d91d226a4c8d2b22a4c9438bcc616b30a39893d51535848958b0cc62f0b5992721693c557acb)
(k 7 10 0x5ec2c549f62f51785abc8b8a35e93954ccc22ee98588b83ad15f2e97d889946bd65c9c5498628c49cefaba2e2625ab31535e8a7a8689d5e2ea38588bc2c1fd7a7c90b8b9df3322e28d7a77c9d970914616e549df3b16e54caca48811d54610b254add30b598779f2a9cad870f))))
(br 155
(k 6 10 0x1170b13a55efb152c332c5f8a122d8613f2765c242bdf661996f70654f90b44d6e0be9f5685ea7d960fe5ac554ed31f622eaf22ecf498bd16e73508b12b59608b8490939aa57eeb)
(br 64
(br 169
(k 7 11 0x45d5e3e59e930f734ceb67a7c6998624aeb838c32be26a310b5790b5190b848c3879ee23e97c251569a9c7d94611785a4ca37b87cc4dd6bf05f95ea385889abc2be16a3848a9123578bf0b7b8a33bc51916a908b2bdd21bd470b87851c3d1325a2fe4b0b2a5d642451c5451a5e74c3da6b31137582fe17177b87f27c27e1677c5c4fc4c33d464fc9e12cb)
(k 7 11 0x898af8ba4c3ad9e69a7c9aa2e928d3419f64d626a321621f2b618a33ddf60f9226ef97c2474a5f1569a9c45ca3859f62a4f975afc3ae268790f45475a270954857c5474c3c91a5698bdc9ebac56861454caa38584bc4c439630f7784394653c3c439ee7492f51c54454a90ae9729e5e455d31369acc7b87cbac7cb4e261438bbde164bca1be49ac4c3de868589777c5e12cb))
(k 6 9 0x3ac759ef0b17e539433bc778a3a1b2e2f092462f61648c28e4b0b599235f8bd45d9629c53b2c8b952b3958b32a45fc947cba5f715)))))))
(br 116
(br 97
(br 129
(k 7 10 0x5f26b073ec44e527f9dc9285dcd642ef20244e52204c78aab4498af48846c558e24a757f82bcf64855f978fb83a345092146adc48542ef94acc77883c6c838ee77ca66a568ff226d324aef2528dcd4eaa7)
(k 7 9 0x478f90ad8fb1cef80b4c428a595f3523a2066af989bdc638479432b26b071139aab5f31b00cb35899f6f75989488d51893a3d5afb6382bd1e5989a98d428514e18d427511311f27319374acfb3fab5f315))
(br 127
(br 89
(k 6 8 0x858858ebdc1ec8b898f72ee564745ec96170f0a8a5b1394877a1477a16b590846a8c3b91a235466908d42d473110b46a464b03)
(k 7 10 0x11311394bbd5e53c6c7796e226b50ef255392127695a17255fc0c24b1b7c8a12b487a36a75e8fb11abf638a1a4aa710b92afe06a320e12995d14a2c942464b037788792581d3d075381de8590843a749f28e4b035faec5393e27e42195f2224a2a845ea7dde2849f959213e5eecb))
(br 87
(br 129
(k 7 9 0x1062168d59844a357ea324a8a88d2dcef94890bbe36a1116488815192145525859250ab2977a9c4953577894bbd5a4d55510263c957f2722a4d525455020b7a585540a24ad13551996524d4a726a8aab63713)
(k 7 10 0x41c3e54e7789aa9cbb83c6c46e9693840be62a11b1525211a7b9abdd671304091b155988146c92a2a8f17e22a8147a8c7ba2ab38b8515672128b255ec2c22e89c8431c47c5d0b1d7b889a34949f245e4b273be362fc9f07f2351640c5c4dd2756be42bf4b1be5285acc1473b4696e2b456a8c8393b1e2afb))
(br 137
(br 62
(k 4 7 0x81adc5b890a37351f277d154ed309abdd4ecb)
(k 7 10 0x4d493af446e6af93bc5161e2433514f9ac55ee11a77ca606b305bc4f25e6b1b7c82052f35167157bb2c2b885408a2a7c8aa8cca4d47baccef16a428752d4858abe51e24af928b014eb4c3e5463bc90a2af913b035b92126a85c5cef14e10b2524f3547be453c0da642cf708f7b92b8dbe59628cd32521953e5141d4659ac551ef728a94c3c8a88143cef94c0d6691))
(k 6 8 0x8322a9291549576fb13581bbc85820ca38ab1df68f1f627e16cb08bc2c5dc1e6a2ccaa25263acc9d8a8631dc9f11e63acd0b1d)))))
(br 128
(br 117
(br 95
(br 146
(k 6 10 0x216b340c22cc72cd32216854f8732a6ff508652853b2111a4f8c75688b31c43a7d3b350b318ca127d1a568a11953af9)
(k 7 11 0x16654ab47c89f31cf9a29944be068f8a98391307b54d5e8a75059adc136baa9948b396850aa4f123e7a0c79fa5681c746392f55e07310a12a65f21b285992b1ec3dab5532f22757a2a145691647d3e18e44d1659ab423d52cf9781ce56a911f43a7e0e11e4f8a323c9d9d99f1d2aa2749f35a6226f0947c8eaf35))
(br 101
(k 6 9 0xa30a3479fef913a22c7f99e8fa1c424ca3a9fd46bd12997843946f18f8a321d217f91325669c7d1eb315a51521328bb3c527928789fe4768b2b27a7fbe4939ff2142893a744963e83bc66a9f)
(br 89
(k 7 13 0x73959f41dd1a43ab41a6893e8731472921e21f2b8398c39a1d1b35054cbe8a2a48e21622d53452e903448e67504d1f5325093e3fc4bd327331cd621e6311647ced622b4a2a7aa913d3fd2b2b68ab2d0cd311e3988f3c53f3543a149788d23e2656c931e3130a1a5f2b3e53546c7d0e1c48387556a3489a1e8f9fe859a63c66a8951ad4485324f94313f3534d0e1a4552f439912752b54725)
(k 6 10 0x13d59451a274527ab2835be42eaa68b2f16e2f5472515e3b831b0c47b3df208f42cf48fa57450cf47cd5525e8d324ecf4f843a7420e3e7da7c4d56297a3d8ead))))
(br 132
(br 101
(k 7 10 0x4b489cf48593d27c652f64e69c5c2756a42d2742c8417e2755b578b8399aca30fe1f4a19492f41de2875e96624e9d3c53f350a2c5c4e8fb215d843c5d1f6988f10a4ba1cc313a2fd427399847ac4bf4bc568e65dd0e4eef)
(br 95
(k 5 7 0x478a13995a4ecd426a8b819355149d5d994216af599453fd7619445d5e0685)
(k 7 12 0x1772117661cbc5d9866541c4e897aecfa34c4d53abb25e8b32877b0c459ded30ef9495725ea1c8450a8e6b0326a45e7b0b3a96aa71a65a8d331c61bbc69a1634e26a9a2831d5ea30d6d309d5498e44d16c39aab4919460e6751fe851f64251489a76b74d48789f81977433b90f15e3bce70b11e428f15ac4e7a13b45e1669953450abc8c85c3d1e2ae97c8d8f355683be0626af1a59ac42aee0eb3)))
(br 97
(k 7 11 0x29cef14e63c845698e15f1359bc44598e4d55213551656a9538939528722c2ed3aa71295150ea112b93a3dde26a9298f4b12e45cad670f26a2bc8728c9d9291d49421d3a63cd55a4d4928a39aa1c43d2144e6a7503d9470f9aca54e11b213c44ad26c72264be92a38a94d4efa5ca56703)
(br 87
(k 6 10 0x146fb08985acc518a75d87fc4d670f08ba9cbf85a261ac46a8c5197f0b22f1359bc45397e12f45c84ca1deb341cad14e1d485b6afc659492529c8988d51accbf788b32fd8f03)
(k 7 10 0x19652d661e2b38785fd544ecd60640cf111eb313e3c52747b2da61e30f167031e25153347878a5ca743c59a567ca3eaed33ec4c4ac4cc2d662565faec28d275eb2c42d8e9facde22ec9587d96897cae8a4ae4ab387889a4aad226226424864ab307d96a4e2d52590b2da6ff)))))
(br 86
(br 119
(k 7 10 0x43b0d1b0cb34e368790b1fea71867fce6072520640d66438fb22703579031a665c6dfe227030f645c3d872911b0c332d0f1f25f13a28cb30c117276191b2672765a1c49d96bf28a9aa528dc4eaa52d0f15f0b236236874bb2c47a36d325247b0e7b09)
(br 125
(k 7 10 0xf740c7c98e1f2a38abfc8b9557ca062271714e89c6c8992716b13aac0e5244c7ca8c252a331d1b039287ca8d130bd51a26565277cc962aaf115548988a99ca4b1563925146548ff157c863cc52518e127559395554ca606c312b40c514b59cc5c89a7a33d275abe63a4e463c0c89a074318e6194640cf95fc9e4aeb)
(br 131
(k 7 12 0xbf2bc57c2c46d0e40ca19139ac6c5ec2d5ea3137849e21093c546819ae7616b0343e562bcf185acc7f9e24cca38484397a24df27f09889f89cd50ea38db2c46df246e0646d52c322e40d1715e51aa6aa45c619971b9a82a90a6320659cec419394799659c5e3a1030345c2ccbdb7a964dc9d81a733513e59c2e4aeb)
(k 7 11 0x45c8494516deeb30f121278acc93be55ea30b65188aa4a3ed5c3eccd17030cf13378c96068493524f257cbac0c326a8794acc1468794af626858a33ac7b9d72b22a34ceb28e4abd7f87d146859a71712708525da7451033d8b9172f4cf2fc063afa1e369f9ac4e123fd0911a9abac8a8ff8d91775c9409f42bac1163c90a9f31c6e6a3dc92c6cf108dd450f1546c4df2cb))))
(br 80
(br 119
(k 7 10 0x43c2aaff44e3612232d5489cd60687ca446c46e8aff98c844ee428d87711b6992f5d99465976bfa2897d3d070ca40ce6bf9a90724e81a36516966520e8d93a41d1b3a8d322ccb131962eccb9388b89afeab090d31a7138d889ccc22c8a08b294697a2450b698183d9171387830e07370d38990361a745155f1b0bf0ce1773b3dd3d4910b4181bfe4325)
(br 125
(k 7 10 0x2364a4f975a422372198a148e92742d13908b092f98c5c484cb1375845c849396ebd0bd9491390cf6374514628c81a2e5ec6e63150b33e4bd518af5f89f146bd23aac96189be636113132fc3795e61a8e0624f172cc5453b0324e28d6ebd1455197e2f56e28aa328abf93be5d63ac30e2a81a16730bf8986b759869d13e449274cd7e75bfc45d5f458734f8fe2f42ecca9f5bc6e4325)
(br 101
(k 7 12 0xca4a42447d94cd5155ec4c928f74851589c2c8a8eb95945494a4c557a44c854542cd1a85a4e27da72590bfc2f6360ff51accbd8ac1c4f93542c32a3ed35991544d072269a8d344d353acf57b09051c963644c8dc96864550922644e4b1b9a88dbfc8d8eb47921147157fc4da6f9)
(k 7 11 0x1030a3c84f60fa579edee81acc81a2c26a909f27b57a8c3e6aa4ad210eaf9a28f992bac11a6b2ee52878a59acbb84811b0335873958af5dca4ff8a909084996ab292a325758bb2cc28d664d5770917626b0935c0c81a3a40e1292bad7f07))))
(br 146
(br 101
(k 6 9 0x16245d472711793bac4d54613f353be3627c9cacdd7071665ec2c3ac2ab4d667797a1df1b13f273ac5e89f5191559b4e42ff17e908ff779173bcf9588485fed33ad660f99aa171b1137cb4d4e7d)
(br 95
(k 7 10 0x40c4f90351bfc1ce0e7ca0621ccf19e854fbac0c790bed5e2cc63a42a37f84c5de59946ff0aa469deaf8190b14942d3559c1c42d664f8ff4a4a5a6a75519431acfb4ec0dd6891e218eaf0811ff2159a642ec8bab9133fe42a71fe24c77a2e269d81885acc5ba75d67d)
(br 89
(k 7 10 0x15f0b1fe2bc58b1c7fa8d13151625191330d6f0311328d6eeb0ff297131ff0b5189d8bb52e62a37888d12f2be529111aa381a1e3c442c39add324f9ac9aa1c4889c9e3354693526a7544a8dd70710b10b44bfe42878489acbb0ff90994297139498e0a79da5f217fa2606ef)
(k 6 10 0x3fcc32bc9d2f4890f92f6860bb7fc843ebe4bd5bc6c30d6f0307faee3687889244bd27444e1e2271b0c344ca4ffb48c33fe7229eff909f606ef))))
(br 152
(br 62
(k 7 9 0x2c45150922e2ecb1352162e31c69d54699f632cd31e2f789d15321ef0b20610b3d84bbc77a6a40d23074bacc1130db1b84bbeaa11377c0c83bc42fe2677c8446dde40d1b32cbb83c266a34c698b37bc4c5e96e45deefb2362ecd384bbe8aa7)
(k 7 10 0xf740c2f56f15206ef04b5ff21819031135bbac7fc55f62968590b51c549a96e77c0c42d6a4a4f19abae0eb308aa8dfe10742a7c9aa8dd6bf2168397a2cca33a87b93575acd0a1fe9f2163fda6b30d37faf62a1d645c5c859febd14641cff75889cd54342dee3fda6b33bd6acb))
(k 6 9 0x7b9e22f4b342d971312b94a362cde232c26aa3949e2b375c1c166b58e827d96852d51b90bec89986ef))))))))
(br 116
(br 105
(br 138
(br 122
(k 7 12 0x6395e59ce431d2a31d6a15ef931c9498eb313e26d8e4bd0b44d2b23566b51295992b63ab4c35109f5a92b1330b598ad256b363cc44a61a7c8f92cc29e1a15f137c9295992ba8d2d1f368bb2521ce56b3181a2be50aa1)
(br 124
(k 7 11 0x2d433946659452765e27e36b108d10aa15994e47847a763214e2d5673b0819dc4d12af1622bd422851e2554ec32262ccaf2c66e12f4ed2b3693ab186b5c21e468d886b5e2e2c431e1e8dc64102af8bc36762ccb12d6562048b2a32f1465ac6c9ac345a88b4ed16269b)
(k 7 11 0x45c9f14223642485374c9378bacc29c8f4ad2a4590d5988b2ccea2ccaf21a8d96d475319ba7e2ed713e4ad0d589370819ad3d6614e89c34c761bdc25f4f2b54e2845095b455994f6192b0c761d3c18f2b978c7a7cc53629ca7acc5095a53b0c284f619494a24ad35abc51cf612a9d4348197947514b58da6e2703)))
(br 90
(br 124
(k 6 9 0xf74f4ac5b8f73746c2769b80a564adeb0f2464dd454ecf58d880a3e4f0d12747827ea2698d88f13f1b5166249e1a276431314e5993693a2626e6317)
(br 134
(k 6 9 0x10f46d2718e46ddf390ee778f5538b72768da8c28e02909b49d9edaf3f2027a9221468a35ccb1aea70a280a6e4323071a0a0251539488449233b44c1ed1248b5e42b3)
(k 7 10 0x915989d90c4c65a265995e6bc2c98a261de538c74dcc46392a1ccc7489134c5454c9133dace430316611e63ace1e4a496cae26f513f2ce5244d2931e5a13a63c86da4a50327f27ac8b3a286188f6bc9c3988fa6d8f2109498f574dc0e6301)))
(br 78
(k 7 11 0x32c47996b709577996bb0f932c859f267cac86bbd7612390c04f94dc744b82868a7d7c89f25cf9588436464359f4556c4c4861680892cbca32ddf2d710dad87b29cd72364ec4ee4f0140cf6ef9f99e226cf23285139449174dc95f2af)
(br 72
(br 144
(k 7 10 0x21689abc89acc3d8c77c99e434c759c9442e6246cc77c885aec44df2af9a8cb196b7136af0b73ba9e8a7d135227455389a90f3bccfa2c4d667520633c89a1686a5d0359903434c75b9291de95c6d0d5da54a9a3642d035395e057338af3dc0ca2c2d66c5)
(br 150
(k 6 9 0x9f33d0247acc11eb0cd566f5059b1deb0f15b3bc958c88f2dd1b958d710acb2549b93763accaf8bbe477a264acef44d3644d6703)
(k 7 11 0xb363bd427c5392e812ce2f0b09f2bc44a9c9b2ce4b0315523663c962ef912e29c8745df220695cd481c94f545d664d457bd4fa1eaa721eb33ac3412e1950ab31672b7b8a746c7ac9df231cb33bcf9878b385895a27290f61d5667cc960648c4b91b49df35f09b5887753cec3b96e25cf95384ba0713599d61b45)))
(k 7 13 0x6392b599de58d747aa048b9670b1664c537030d72bcb18bbe419e9b87844e0281a1e63a6cd708189bd5661f2611ea4da0440e27015790318f011aef958cb44b8ea26c8d925868c340a9d1a30c40a6c89936991134ddf277abd8a26cc318eb711b43536bb4a8af23a15f3746cfaa10af08fa5ceac350d142de2642d0d2ddae46d0d61a54236c353846e268957b14db21)))))
(br 99
(br 129
(br 77
(k 7 12 0x4b4ef24a117a8c950d48857ca457c352d5a897b0c5acec546562be76ff90acc5f92d778912d4fba294509d92d4480cb69e53cef6184ec8427495a9e4aa464b51242ef7fc8c9a85aae50f4065a50d019092d5149d9fe2be9f2192be41e52d5a832bbc952ec97a76b72862ccaa33a145b9e41fc5f3bec63be5ab5909173fd2f16aef8dcc47d892bee764ed2f0919dc969e53d861c4bf1769122f2d46e6315)
(k 7 9 0x5bbfcb941cac4548aab5864555e13f2316a4ebe572fb21a90a361731b988c391bbc2ecf94e89d28caf908fb8aafc4365e2a325879de2628d3bd6a53c3dd1a4ad6f2f3bd86494a28ef5ac345dcb49d96e77c85fe3ed3b13b90bbd5eb3))
(br 125
(br 138
(k 7 12 0x5a96e2c4bb28c4ed46b74a8a7bdd669105ba450616e834f83090e835688ba55662a258cec4fe528b8bf2c6767316656a1c948679da2e9151bd423e662344e91abf2b5463d4ad4185186147a6e8d59abc9d88325495c863a16a45c5a95b2b30d4495a76917a88bd445a9471b98a6c2266e235464dcaf26f1b28d5a2c48c8fe3dd6e912323f8f75b9452a1fc6746d36c3)
(k 7 11 0x47418685122f59cc643bd5a4d87aae433d76262755ca6d45488ef2ec9b11d24a8eae5366312a1f29b2264aa34e85c8e22249548ca4255fe7a8955d92318d362be9b61cc56b1b0b728cbb7f986091a65769f2bc57a8d7e2148daec8d85f8bad43fc8d97d77232768d851a7480ad4858f9258bbe45d95ecf4d88ba6c7f936bb3dcb513b8c8af136cf8ba456721))
(br 97
(k 6 9 0xb5091a6c98a556b011664d84dad4b395bfcf707cc7d6a2d4568929f2915c8afcc4989f31f2627cd0d6aff4dc6c26d1b2371f7c9ef15)
(br 93
(k 7 9 0x3d45bbfc87ae47f90d12f0f5cbbc7f8f53fc33dea7fa563246487ae490bfe46b307fa76428aafc23b0191897aae25547237fa2a1eacf122429435aacc2034f51843d151da1c8e1e0389730f7cd0c49bbe369b)
(k 7 14 0x3e4ff1fe4786b5c83fd0abd1f2b94dc7c2ddfe3fc4e52d5451a1d5365b8f629223ea31721d262149167bd61e10a5a9264886791a5bc552af516ab90854a8b521532ff7b84dc04ff1510eb2d4d99f0f45450d197fbde46b3)))))
(br 123
(br 90
(br 89
(k 6 12 0x2bcca2451f130ca47986245727f9c49a87f9732b45c2e65313456a244d1598a428d0a2cc52d8982465ab98b85d9963dbfe42c509aa462a9882b8ee3dbfe430b)
(k 7 12 0x3ed131f623e26af089847cd445cddf7153e55e9314e1f28f29d5ea318a435721294abd4b97d846d2198bfc86ae54ebb21a2b43287b22dfe952e6262422b653037db0c243132430d4b814630cae957fc843d51e5cc5e622269130cf50a8a1dea48986958a89114648994469228f23686b0c8ba1ab914e4b53151bfdf2cb))
(br 78
(k 7 11 0xfb17657a0ccb44c2fc5797e7d9085fc863b650b72ed22588cb23a4652b7faec7f922b790a54819962427cc4c57972568f95fc0c2fd4620c67afd7633d970d93865a5c4ae26f95b891c843d8754bc361745032e4ebb19651e26b7488a713e8bc2c8bbec7c93f131f689c0d5f15)
(br 93
(br 138
(k 5 7 0xa10f96594e59a4427df62bcf5598af5f867acd968512b4b5223ed864ad1b435ea95)
(k 7 11 0x13e4acad0343c216ff599961670f1234ad661f2a365bfe5a850754c90b2dc61cd54229c99628ff12b7f9b52a2842fd66ff15e4adfe831fe9532d0b2111d8590b9a8b9314516164b5feb32c287a565681887cac3fd2b197c8cb29c428cab32544194e6592946cff4a98c256ff4aadc2999620ccb0e6a7a28a78d8cb4654f1672b7fb16423d521097a9c42e56b33ad161a91))
(br 87
(br 138
(k 7 10 0x14f3d502a7206bf14e47c4c5f93e4a53b4de068bbec22ca59ee26227354ddf64d53785acc465f63ed03216b39b88199481051a466a4d50b26b1940acc7ca3e268522e4f93759889a2cb326e4f9668550859c2c8d1f69b9fd02ad)
(k 7 9 0x1eb1317a8b99e42c1ea8189cb5667ca148b94586a0644df24b47a8cb3507b899f685a1445d1342e6ac559a44316260834298afb67881afc314bf81cdc23519428c362c4df22268d226227357da1665122c508b8992f44d377d9453fd1385a156721))
(br 138
(k 6 8 0x2b4a4935a7acc5f8b18690b44d2359bd440d133ed6e21691bd44668e17147cd69f1359a44899f61b49fa549fa054e22d9640d7ec3)
(k 7 10 0xbf2e45ca54f51965985997e29ccb5ed1439a55fe26a8d2068d9fe4348fbfcda9561c846588f4b56610f132430b2fc599190ef437cb2dfe24685a26b37a889c0d868514e3fd66085d0e72b37a903434b92dc44e5a2dd0ba2847c4e6ab33a8cb21628b0b7a8cb7f93511f2d13532d1626b34284d6267facc4ba06b7023d0b1340d665bcb52a91))))))
(br 129
(br 90
(br 89
(k 7 10 0x86a52c312eb912e438f6ff0c59490d26a1ed8a2ba9146ca572505297fcfc30ce61ec2ba6c77aedfe4ac438f70718a772268b90187a6d732d077924629de658988689b316532f3bd8626c4be42ef12b90c2dfe8b0b944e524b4b6ca60221a949ac26e527b488234e6428f69b051abf3b869fe891373bc85a668a4899642af)
(br 97
(k 6 10 0x2bc5697c5c92b07172568872367f4abec91a7e314f65b9f64b60e3fcb9899dc86a0eef21a2e498bfcf2226ff226b99687fcac32c4d160ff4c52a5ccad070de43c4e369b)
(k 7 10 0x53a2c4c54e226a745bfc55cef4e8f97f8ef4a4ff98a6c4ad2a254a77f8a1a0e979df1b2467c877cb662ff4d89ad3cfb3bc7784e9ecef2b10191a622631b7ca6c96843cd44d90e3bcb6764b51b98c1d72bb1133bd12195075c8ef26a94a8b0156818cf23691a44a8c3bd128b539130b996a530711b9a90196a42f929e89c5536af)))
(br 93
(br 138
(k 5 7 0x97d4d2946c29e9b102bf928bf13b40a6d3aaf0b71fd074a94e53d36c3)
(br 144
(k 7 11 0x53c18b2b7f8a761851a56ff4dc8c097a6d3b4f5792b53d8629c9da6d220ce9b2fc4d97f2b7fbe406b4d8ca85a28c525e1a6568513662a45feb312d214794d8979de9b8d89509b4c98a26d2a791665f828a8d368514e598a34da45ff31)
(br 78
(k 6 9 0x12909177c947794e4952b1de5fc9e8b0d2565f8bf7f84368a106b9aaafe4e06792a1aff4dc8c12b50e1e9b2fe5a92be44b57307)
(k 7 10 0x814da643fd36952565f8a3838954dae41fe40c95314d89b186515314da044f9254c5365fbfe5a851fe29e3641e521ecf91727face4a13659a0e758691b09b9889ba1a57290f6598b3409f3252463ac368a2cc9b04aa6e369495c4953677a0e810c52553646e56254c583ae65a91))))
(br 138
(k 7 11 0x9fbed0753c53886a0ca78386b29c40ab5f60da1e45540a8d7e51ca726f0b598509621a45540a8d0f24a4953a53e1b210a7a064a41d4f86a45373b0a3568a14849114f508fb4495b5f09132d451a2b56e4d440ca4546530f0559490a1033b4ec849490215d0a4a521545353293a914dc4c2ccca0a12bc4c53ee250c949d4d885c944bd3685a757e26b134dc3f91b4da16812855b45)
(br 144
(k 7 11 0x62c4c4d6269b145628650ae3db152228e92a6eff26ea190b5f9434d839a6c24d0b92a26779970b4542acc54df6214c59b88dcd62612fb3d1418e6a236631ee77134d84ed15375f86b18afb27617b4597a6c5158a4d9ee9ef9)
(k 6 10 0x21eb326b079489120e4d8ca3ecd61a2244dbe448ace4b390a1ca5259f82146592a52915984dc95f3451662cd122e48d972c58387c96683947175f8b329ef90c55cc1c4961e8d848cec8583bbd372d)))))
(br 93
(br 138
(k 7 13 0xbf93bec7d8cf07f8396efb21e67d4c67899926619fccf7dc6e569521626c679cc9d7d857becf5a9826c87262cf9abec137319ac1e369f216246fb1364fdea4955f0ba284dc1c9f95efb94acc9392319e93cac48942fba28fb29cbf2569b4e9191868e9517aa54cb29c4f99e978fb1872bafa6e36f919642d5e4ad07619292c44592a49a45eb0d)
(br 89
(k 6 11 0x12a62bfc14f50e422f64b45579ea25ac514f90c2c1a60296cadfe8512d4d98a1254b53662ae496bfe56494a29257fc8616912524ee5a0915ccb5ea27ac542ca8a5a4bc7b80cadfeb5)
(br 119
(k 5 7 0x13350c7cc9c9b0f9a994553832d15422458aaf0f92768a5050196895c0480cb56ab9)
(k 7 12 0x3144aa1af51394b52225d6a4eae421aff3d656146a1c845193a486870d1fe4b5eb2b9199e10d514c62e50e21cbd4f86323a9f8dd0ca289596a029190d46c8dcb5ea0a72d5ccadf29b0a31728ed0e7e7c8314b59ebfcf521a274b57ca429b91a9c7ca1a09dad65af9435723e63a12b2d3e41364acb5f31b0919cc35eb07))))
(k 7 11 0x4543fe424ae2a2429688b94a5c29d171525a94a42af89a6c8a951505f25161a35ca71f29b908f941cd78d84dc8616a304b9545c99d36458551726722eb61ec8b538a8c5486ca423e9277cb47f88b32c862610c47a2c9395895c54489017fc8616b3))))))
(br 101
(br 105
(br 124
(br 94
(k 7 12 0x212852d447a44f110a23d0d489e297262455ea80a1a9b0f12130d91a2e2629c92a9ea43237f88924a86a634b21a7a9e4489e295486362428a9e34711e78cce269f086a44e22444bdd61226f7f9ac7f4a88d9fe917aa8c46cff4964224a618a93d58612a1)
(br 139
(k 6 11 0x6d2121acf74290d3bc9f48acc21a95849214d9194949ca130d48aeca283ec947594e4db14f235e2a256122548dc95224244fcdd1b22675d150ab1202584439224dce61a25486a6ddeb5)
(br 67
(k 7 14 0x89bc43c6468d84f52b237faec242bb9d89dbfe5e958215fe7ac54868917ac264624284a447ba144890a216c229e4af189acc4354f1027890986a7cef9186f27e2657caf9099ba7cef8d90d21b0944e5e0d627a955d849212494efa2a72651c8614f4a3168bb16ca23149518a85b8c8c3bcfe7b886a4a955dcedfeb108f7aa2a8d9152020d6953166285899452128dd848dce61ab5)
(br 58
(k 4 6 0x3d61250aec8aa121eb0944d22b313986a02b5)
(br 49
(k 7 10 0x10ab322ab16b9d64342ed2af584c8c5a85da7e46176a11125aa8e76ff0a324284a7e964250a8a82354649522b313eb10911f64a0fb25afa9de3131ea2d51328d1e3ad3e7789f28dfe28495a3c47a8c89a7c849ea89a9ebf1b)
(k 7 10 0xef1465a9625d94e810fe7785f176ef17628d6a7f4092c5988d922a72268da6c808ff7aa8d6a6f0a15d851a149c8f691598a707f539464b1ec899137fa364e61a6f5a8ff3bc3f9de4b1ee788ef8d83fa6dfe6f588c52d48dac489a3621b1b44d024b10d3d63689adebe51))))))
(br 134
(br 138
(k 7 10 0xaccac2556250a330924a27443a8e32ff2728ca56d7038ad5fe4f8ff2c4b54a8a11768f8713fa557a9b2721c51a282714abd43f93b3fc41cbc97d05ea3fc5392e3fa541bd46254febd27d3652422c933087551d043fac4a0a5e9dbc5aead)
(br 89
(k 7 12 0xfb3112f7a9ff39296b512a5a8ef12f2af3bb0bfd1f48c8452e3e2349512e7d11e9294b516c2918992313948c7daef12769184ac653d9794b5148c8952d67b57388a10773e9ea329414ed2f3aa4452c4bd773b24a545192f488438df4b4ed2ab5b08a32c445cfa91122b59c841a8c8b0d2308a33aa5d5b09)
(br 145
(k 7 11 0x17645d2e912d423cad5ac9c13757ba83fd764ba54c52d6c321075508a5a76979552a0a1a2dd57a255623d49b1464bd77615a89f23e97a5d5b09157898916b89f4bd764953b24a875884d90ea32ae256c29f5e89f13ed70bd3fa6d5af1)
(k 7 13 0x8d2f44db141dcf53e97a27692c84498f78bce58a91089a5ea76297a136791fd5af11395393624d5ab516e1e493a4444d3ef15e8791fcf15696a7b22e16221d6b093c4e26d1ae789210ef394890927445c95979de4fa45761d448a54f55b898a442629d956c24ed354f6ea244a1a2c2442e63212563b913b0936f1122628fb395e880d143e8ea46cfe1e498955461e68b0903ac4e8a46d1f4d93b6bbc55a97))))
(br 127
(br 119
(k 6 9 0x9cc6c4f88da7d760bb9dc85095889905f8da6d6b3103cce53e5689ca42875891d40480c856b2325e4a89523c87848bb48e42b3)
(br 144
(k 7 11 0x1154944eadc92aec80ad449cf15b86d5d9194962a2c4bb91892addd6951422d5365189b9184d92a44c962a404519372575af44e92a5d891aed0e3ac91aed3218a6d2251528e8fbac4a87f62c8d7a9f17a466ea22b1f18a8ac64848df574c822de22ed2295122c522628e02b5b087d9c812aa3898a39dbc485a464ab3)
(k 6 11 0x28c6d06d4a9252b49551bc448ceb4e91f15791a63137883c8c3258a816b1b7acc49cc950109e93656c7e624f6030921216636c252d979ef1912f9882b4f3319287ba8e322961b65f317ac56a6bd)))
(br 132
(br 119
(k 5 7 0x2ec42ac4b52362857a46d5a970b095a4acf6960f6d74ee3eb3)
(br 139
(k 6 8 0x970ae46d536bcc4599d71915a15ad798a3225e026f09715aeb0859b8bba9acd028da7c13eeb122b3328b33ac9715b391d610a6f27d662f4954bd85031f)
(k 7 10 0x9791b3fa547592f9193d0ff2f98bd491c0446e7a23dee23cb711e571be5f1927a09b2bcc65e12a9716ab3b0c7c80a320eb43ac48c8a380af49191997acd0a9c89b25cb3050a14bd8da7d5b350584999891f80d14fa3acb3328b35a8b33ac938e68dcc475a6e4bd1f8dc652b21)))
(br 128
(k 6 10 0x12511e77ad42c66a5e91f5abac2c53a42c47c4cb0c7d6628c4ec4d7a77cb422f4598a4648ceb23e91ad6c22764b210d71615895aeb1d690a64874f842c4c42a4b1f598eb1d62568f18a9fabc4d7af1)
(k 7 14 0x2cd2b94ad42de8159cb45997b1504a8a9cbd67197593125eb32f5ea1bc429e28f0b58b97a08c9ea812f91e9111eb559895908b32f44ac85e36189bdc2765a9084faf490acde2243130f146e3f311214a9315e9672512a7b92189c652217a8bc6c09d89a7d7a59cb42c53e5997b152624e898a7e37216b848a7c47a2a1224ca3deeb316a16a8f8aaf5eb0b))))))
(br 117
(br 124
(br 90
(k 7 12 0x5c912a319e8fa543c52a44d7228b13476021bcb7abe4393111558d462e8f33dea8d2027a87ac6d134aadc8f88f8b9314752a4c50128a789318dc4d2ec51132f51797831c6d1712713479fe404216136118b398fa6c8d9e22dc9e204f125e3e0c6b72128aa1dfe25cb94044266a51a059ead)
(br 72
(k 7 11 0x5bc541469b4d4ea4d489a6a7d428b726c44de2712ca9aa152b311099891f969139aae49a8a33a9751664b9772d4a89d974599c62a3fc3de6e7fc547fcb43288f27d2a18d6f1b42c6459899ac51e2c66e227095c889adc46515ba93142ac636f50b78d9fe9c91996859c644a97ab78a89b2dde325)
(k 7 12 0x1135eadc3150940812d537ba151e47de2b30f525612b922a8497247c8ea128ac4de2ad0bd8b8652564223c8ba27451eb1b092c6c3fc7686ff0ff90c650a4944bea2f51fe8da5e0d22abfe77198a85851b4a89ac6d5a5cc4c8b8c6216871f2864be268b85ecc4afd0e36f584850dff251252b62a0c69b84c7c5e91f4d8ad46c4de2a31175890950896c6492a3262c5d0940972789254ac8a92d42c65febb)))
(br 139
(br 132
(k 7 10 0x1139ea0e952e427d62f508167ab42e49f839071574f99ead98851ac4ad7a9c45e95a5a86f27e0e2aa61214970972157acf8986f27c8f15a5eb3dea2e4a28a1a5c4d238fa6c2850a2a6974a88f4897609f23ea685588815684d53ebb26aad4e8ab9d4a8aaaf50eb350e65d8814ba557319)
(k 7 13 0x589295ca44a892d546c2b5093cc5ea23c4b8858cd8626f709f568b12f64223e2a06546a3262c85155d8a98bb92a322cd8b211622a719599255c87bacd8b394887ad451b584938f52b561a8848a3e373117210258a4d8a2055b395a92558492c8490c653afb1150972562a2525ca34952056b5115b9484f40824c9e9116662a5d732d2765e0975ccb49d8f89cc6c2969196ae499a753f07))
(br 94
(br 132
(k 6 10 0x3d5431314f63633e4613a4892e42b3e269b2624f63612f2f3de26b7044ebe854a87fa56622dd4380c84898bb1fc7d989135c9ea12f9189d89a1602226814055b35)
(br 128
(k 6 9 0x24eb51fe146ff5a849e4ab94ecb425ca326a9d1472d8f89b28c9722c9d18b2d89bc42858a788a342832cd44dc953b21)
(k 7 11 0x92bec256f739a36f5093a765216e5fa762a12aa324a9d9089e9425cca42ccb74a94262c85ee2d494c55eb1324a2a6a3c94c59084bcbf9882b546792769226e9b90c962aff16a4ea564e515a99393c43c525a4cb4948f11429da48971fea7155b8914b42ce5af16293917f2d45499a368abc66b07)))
(br 89
(k 7 12 0x212b93c53e3c5154b509135b7bdd1f130b90bb95bc53f070558084bbd65a8a913465217d919253154b60e1298cc55ee84cbc90a2a3c60e4ac94a6a58946f118a5190b2180862a6af126a6289795c065a10a4bc851929256a33157ba131f1467888cce4475194acb424632f7958b71222be4dd33534292f1773b4ac6426443d852548b1642ff)
(br 144
(k 7 11 0x4c4fb1f66509da829ec650a2669d92a844c8fb4043ed7e30dff254eadc10e85508fa62ac42fe2613ab719ebb1254eafdf644c5fc7c8f97f19848b11253f87f27586b724a7d8638fa8c4be324bcb3ced2b92aedfe9515f2de36494afc653a10b1f848b12ec42a4af107d24e65a285f976659aa4a9d808b72ec232bb91a1c5b9235da65fe9f)
(br 149
(k 7 10 0x33d6b513d42fd3a96c1ca882c53a5dc665aff11e14248c6455e528dcc5ee0bb2d4a1a897f2983c543f9768d84a526b52ec8fa5c92962569767f0319fd3abf83bc42e5220b148c6c92a5ab925a9d24a9abc60e2ec8f2e4544879aa4a147abc4d1fa2a74428bf23eb19aa4af18088310699172465013c53a5d98dfe9f)
(k 6 11 0xbb23c47d2744e029d20e2269d8091b44e12b920283bc44063e146b920eb18d858a16275f084c6c48d1347d2780a755a51451c6c8ca029d202f158880a0e9d3c576871157da123c602cf)))))))
(br 123
(br 90
(br 122
(k 6 8 0x454859ff3112b89a16b30cf89a121c62abd0b3a8a4e17651b3e8650e1212b1b0be67a04598b34389548a3e631716194871a088dd7d0b12f49947270a3938715dd0e630d)
(br 134
(k 7 11 0x1094a495a7af107778ae484847a2d663c5151fe84acd4e3c487454b3212cf5192e712427886f98a12286a2acc3bcc52228729077a28b39ebc4279433b867a5ef195cc572990ee4b81de8671315662cc38c4d0e31430d0dfe3144b9c5876110940889926518c550d66871464bae4459433fb0e6225ec32869da1de2ad)
(k 7 12 0x24284a2e8aa54bd12a62861a54c52e6c2204f156be4a1acc5c85cc5e3a8a89130e42fb2427883e56e8522e9916f6198890a1278acccf1f28a9e261d24789179e848a3cffab92b8d8a8cd4959f2b7b0cc52a1ff3145c21d09409fe78acc78be55a3fccf45c5392e67c84909e2b30852b50ef96285859e98c5c4b9e2b309762be57313)))
(br 78
(k 6 9 0x45489a2a951e28bab44257ab905ca43134259e2429524250922bd8ac645ca266192b186849ff1907f3fd16ad2fe2a227092e59f0d)
(br 81
(br 89
(k 6 11 0x11f1194367290cbc5163e7a89aaea42c652f47e1228b1f465ff4304798c31a1d0a788215158ca3eae11e3d45692d0e8512a21d0af1a1c4c84a264b57a262f52e49c94353e62918b83bd1c96d0dff0b)
(k 7 11 0x13110a8a99f1909130c31bfe622fcc38a99e95067c661212b1948884923312925248dcc52b1512a40b3dea3d425e12955cc5c49e121dcbf78a722545c9861c522774b93b2fc849231715a5fa2e2a2fcad67c34898244ee5586a3245dea4347fa1254d231908f48bd62a434509231308ba06124d438c5d22f567af450cb93188dcd48bd0e1a28af10c73517e56a3626286ff1ff211fe89c5632f9))
(k 7 13 0xb315a3e58a17a4aadec3130c35391f59897d147f56c342564267a2a09590a2a25b2b7cbfcb90c52429598a2a7c8b96792b25a95be5fe918c8a1c2478ae4369f28abfc4b92b22cbe50d4e2c4ee42ca2cadfe91868bd0958a8da4351748a9c2562ab17a87ac2c3d656cf21a43572246132f08795bfd66bb))))
(br 120
(br 93
(k 7 12 0x12118af98dbfc4d49ac26460997facc3fe42bd85c0409a97eaf2b12fa59dd721de1233c1e49aa2e628e88b1de132f4d8b923b57859094c4476ae9f0b99a936cf09b45a572f8dc348d87718c9f918b59584acac6792b4ee4ab325a4b64a09f4acc636f912fa589f8dc357248c91a76b304ad44c591a36f91223f96b2b7f82a29598c8c9c8b5254e3351412973591c361307)
(br 81
(br 134
(k 7 11 0xa1c25f259c7c9a87fa1c8c4d5726b93584c1c2349b8981c50e405ae4dcd467d0e4627e17570ad4b8651173d2b6461ae43ab4bf8a99f2709b35c5eae4fe172568b94a9fc2457a4a9c49e35c91a2a7ca3c47d7c839092e5f31f10e6b97acf3184dcbc3f91f2708f1867f7cd7c1c5ae4db3d162f4ad2e53f1b)
(br 124
(k 7 9 0x1fe3fe3725056bfcb98d8b92b450d1b31a6e131f266173512969dcd6460679dd2d334b64a494a9aa22e66b318dc1c4769699a36848af9ae4898c4c5124c55a8746884c7c29e62a19254c51e8fc6d3713)
(k 7 12 0x404bf20eb91fe83896a36264051f21247c46b3e77079aa16b308dcc5157f84ba6cad262a2ae6120974dcc498ab41d662b92628ad2626115426a71f10946ea73109126e625cc2c4c5365ccd60e1234c4cf4dc7c4dc4c96c2c2e6a727091a16125ccd602bd08dad6622ce4a2ae44d1bafa4f312cd2a23e9512b3185827cb344a1426d16b51ae679960321)))
(br 75
(k 7 10 0x8fc250b17b012425e8b7315f31309aa1d3e12a62ad4ad7c91311362ae57b07242848bd8989099e43a7c2b626bd808275721c4955acac5c96a7710e91a5e1272f89ab61b2722617289af60e12a30d8b0723a4ecb7aa89b2de625952162c4df222667b144da26bd2dc10e9f6285326d2ab907122d0e0e64910e679c52ab525e21d2657c4fd5cb589ab61b1b)
(k 7 12 0x1011af072268b24a808ad0ca30d7e56c54cf86c9c8a92b20ebd5c92b4864a2b48b0ca22c7f4d87f56c5426b093fc1c5cb3e1b1b20e3e61244d1609980af42b5093fc3480a1a8b9390d19c58898c1c49c352a7f2625e8b92b5137c8569fe1a6320e23df27f898c1d0d10d98a3a7fbe4ff2b12b7f9211315698af9898c549c84a629391347dbc7c927289272f0be23c619fdf35f1aecf86a2e36b5))))
(br 93
(br 132
(br 131
(k 6 10 0x45d0d2cc1672f2fe1a25cb51fddf631417ca72262f92630da585cbe6a22830d8c86796b5b53c5ca1b4b9ac8c2a3234d53e24ddf1b05193a50af49f9a8b97c91b4a4a7ae44e955509cddf33)
(br 119
(k 6 9 0x4cc4ee168d87d12ab93d6669708350d338b88699454d5f98a6cf58dbe44187d4c4a199921137314645acf636cf21652e2e1326f25e5eb3)
(k 7 11 0x4090aa312a9105ecbe4627e37350ea4292a33d3a1d4955cc5c48cb34a87fc8c7facd0b2112333e423fd662c297c8c59bfd7a10a5aa5e9711997acc4296acf8bc041f2b991a4e4cc33a4f438b8bd45c50c9fafbe636f50255676f8c9438b9191670ae8b1dd372f087b7d0e4633c4d96e246332f8d92313d4c4973f93e4f59f1b4e41dcfe5f89f3dd0e4f0d)))
(k 7 10 0x8dc1e623ee4a8c89f86a444ad1b8396342d1b86a6c2ce0e2c5212447c93a48a864a26248af448be498931428694e923218c84e8aa4a52298a72511162ae9b3c9210a192d14554eafe1aff02cd1a4c904869277fa36959884a97b2946c4c5462768d255f2ff12a5a9413cc34e215146e2ea31296790d7fd2d2243450646254b39dbfd62f5))
(br 147
(k 7 10 0x54c6bcf4a98ef01146f507fcc52b212624b889a7b312464bc04589263692ef5478ad2027aa3d9f171264f456a4d9e10e4a9cc934bbbc3fa2a678adaab2325cee204714c5397a87b0ee4a8e29711347847a8ce2cf9e851b3c38a5d5b0d)
(br 141
(k 7 11 0x7fcc41b4fe4b99f0d07f288ea67be445440a5e621fc9b869eabd0f55e92326b1533e1a2e498ab4398ff0d3d5f2631213e6264c42dd1e3fbe5ea4d4b7a3c2b5534f56f2f09b1fdf24bd7ccf86a2c26cde07345497389370d10a8a89b4bbd51e1470d67c5c58a964f4ad1f29ebd50a262f90934ac1c5cb3ce62e4ad4f49ebd4205721ac98a7a87388911c52a7324d2eef)
(br 153
(k 6 10 0x25c7398a54838839fe627a87f23e02bd23e5bbe41314551e67a8c438e69738c5c7ca0e678f933d160d6389cc873d4ad16139a5412a7321e2e8fae52eef)
(k 7 11 0x59c1c0ad9ac34fe67c8d1f0b78f99f130b38ba3eef0b383867cd43e4389373147d0e2e26b073d44792f011354bc36468987face1611341d9e1726f33e2e16743869c4436464360e8f9fc838fe4c4458973bc365e484f910748cff0d7f8bd10a3f92e958fa6e96a3)))))))))
(br 131
(br 117
(br 89
(br 120
(br 146
(k 5 8 0x10e8d0aa33a5499046d2d47a8a5aa31029a8a3cb53f4aa445c9362166a24443a269323d8aaf)
(k 7 11 0x42a6b2b1352a67f1f22e2a5178fc24448b5051c3e6a85808991269ea14156922a7099edd52a2542561f3d2fd1362ca44c485a6b014290b28f1f23e27cd655cff22e492ba8c4ae2ebb172914a8af22e10e718fa26972265b89538a44404958fa2e45e268562cb422e7112b5d946992a68516e548a99525d954e3494a825ea32b06710e714b91751cc55b15))
(br 132
(k 7 11 0x9c90b29454475295a91d4a51a254852456e24485556325551f4749e9eb2954cfc8a9722a3150955fd5653030b9b393d2a7313a8428e73d548b92b4b523456aa44c8e24f89347a56a254d5513e958cc5c5e8a92d4254d649a1423d6aad9b9014e498a0285262809c6524e45da8c13ebb519c57335)
(br 138
(k 7 11 0xa92446724aaf0a32451e0e6bf27c8ca626f2a9254c5193388cc955e81089cc51e233515484f23d22284a4aa71957cdc2bca315e6115a9b91f9daa692ff10250953488a32332f2924aa3267b1949968710814695248bd454922a11525a93548a56a22a6f54648ca855f29)
(br 150
(k 7 10 0x2af3b4ad17089a06c255e03294dc5da56ff07fcc52a4a5ea2629511f1362894a053150572252b09fea32161ff1d42cae99216024dc3163b2927eff146b938ad44ee4a4a8af23e6e25f372aa28e3247ec29528713949254adfe15cbb47c9aa06a5c4cb10f54d4eaa32321cec292a557291)
(k 7 12 0x11d04abfd379fc64508389552a23a1dc8744caa71629eb292524749e947299f85ca27014742547197a2729a8ad45c85ccd63223b372e58a2e5ea52c4082aaea814d4ea1c45d4eab95ea8e4a2b421e524766ec53d55215e8f3fc4f58a8c89fa8e3a7112f23d3f23aaf62cdc1fea39f84394b35a055f2542826aa35cca49b86b1fea338c756b39)))))
(br 94
(br 81
(k 6 9 0x8146c8d93a84a848a935849e2ad08e7d894a63094e52d4956eb921224a853c440a02989e2950f14a90392ae65a254ad102a1252f51fe78cc62abf)
(k 7 13 0x11321227572832868daa64ea6c3c55a4d50b5c82e5233920689bc58a27485ae4849e2ad4190304298ea631501496066b2529aa2a969294b5e24b6164244295af135c4d36af0d63c92a15a629ac5399878d26260ae3f97e0609531d4c2762a2e65b1312f21c0d36b710945442bc53640c6320d3a4a5091427ac5552bf1421c47fcb44dbc58abb))
(br 84
(br 138
(k 6 9 0xb1146f1a48f16ba5495895c75095fa3227692a114252519a894913a9bc0e8226695d25e2ad25e286524a62e4a692f5)
(br 154
(k 7 11 0x42abc4f96a9c8f510f012550a236b12a69b3883c52984c04f525546d72a2202f14293f1ea4752b511e294c24e2bf08f129619c6a21c41e4ef017889b1ec7115e8f9cb14849390eb09a089b88f35e3709a888f54602ad)
(k 7 12 0x27f291178489fa129d12b1b8c88ba848bb5c22f2f5d98657b14bf94d5446d3f78830ce2c59c88da548bb1445d8b398c878cae022b4d72fc6b87350ca45d95a23c50a14952b5af1784cf420c9330ca35687730caf6289f20c9328dae14339ca57e314ff12b1b9585f87730caf2fd8b29818c518abb2264991b51b5e2f1d)))
(br 129
(br 95
(k 6 9 0x5095a4ec61ca52b1d12a50c94949255c9014ecb4a0a6a4063a2149594c24518950c69b2dd353164af10a19b8952125d95e42a86522b44aa4aa4a853b15)
(k 7 9 0x49457c5422aa9abd0245492c04aac253a4c45796f2578ab42864dad44c98643d6e959682c4e251aec56abe6a26c5189596a442849f18695a8a745d9464f8bb4abc64ab916e5d88ea4a815784a522b7172bb172af96896c045d92e4d95e89ca56a25292adcbb25a54d4b92abde2c5))
(br 139
(k 7 13 0xad2d44e6a6789722b53a0e2735aa7c46a3e2d67e24a42ce5152d51e2128a9494c5e2ad2e4fe23709212f11e2b908d47ad52a12ab52728d93178ab49aae53ea313a4e5724953578878c4c15335ce58a2e532425513c55a2d45698a2d5733947a4c9c9153c55a83084bd48aa25ae2330924af1569155082464b39424b55ca8d02af109275423c58a2542d53e710fe4fa8d72bb)
(k 7 14 0x6197e732ec25d6e25d865dad42d4b96197e2147f8634ed72975b82a30162bfcb95dcb48d86b88550adcbf94c545a88326d7e31576f11722e4455ae2c5ea5c92a9125a8aa756e5f8b95d85a97e5dd050e2dc5caec3c576bf4c857c6c84ae45f972f11135c8b93c49d5f9775f0b56b97e15a2b56ad78d8b5266bf78a1e6a9f))))))
(br 120
(br 93
(br 92
(k 7 11 0x103262f92631b2567ccf416645d465d22e95a652a1c44f9b49562cb44a89546ec29c87f2fd312cd462628728cbf0a746be443d0eb322e6793143a7ce3350959a895314ba4d4c59c8b50ba31a549a9d5461d421d4e4fb144251b43ad4e210e97a629ead4954cc344d4fa52c9ac0c4a93651cee1a26ca313546a7c4da56621369521e2a9228d5987c93e59a1c59a558b25)
(k 7 12 0x4cc0e63171867fcac98a7a4c66b232072516a28d9e1f5014955e043e96714056a4ac8e1212aa4c8d2b7facc256624adfe1f499a5612bf1222345ba4a915788714e4dc0cf92a5863e49e891a54a7a592d38cac25656255337cc95fec5))
(br 81
(br 133
(k 5 6 0x2cc9692313034d257aff17a86844cb566af17a8b9172f66a2634b46e1ab9)
(br 141
(k 6 8 0x255170b526aa93889dadd2b0d21a1f28bd5438c36121f2c398ab49ea5a3e49592895263258690d23cc335e6ab9)
(k 7 10 0x1ec48d257ca1ac311a9a95226292be62621a19f0998a9c67ace0619f092bc5997e569012b55f031ae57c4cd74b131495f28b884c7c4d502cf11a236966b598b312a57afc434feb981cec35a3e4c509679864b44c612525318a89596af44c696f909596c5e2630d310ad579255f9ac3186b43531289092ba9c5c9435550d84885989fe069b)))
(br 97
(k 6 10 0x3db1462ccc246a92cd362a480a1a5c91362a5e570f0b33dabc2a50e274a917244d8a97959370308498d6226ca78185890eb9097588af43b15f22aa9eab426a86a1eb28988721f299eb15531b)
(k 7 14 0x3d8b98dc248d8ad2e4c55797f1322657c2c45c6296b135789ea2a316527cabe1e1f3138d90f21e0c52e4ba2444b58abd35cec2d60286c265e5892d49626af08584a62bf81a6c8489b33a568995244c1ec875c9232561289ad6060d73b0d73fe7e35d1387cad0b4b8538c535d2c5497f031263d84969696b14d71309196c2d5eb3))))
(br 129
(br 93
(br 92
(k 7 9 0xfb51cd451c9428e6a62a4a147354949ac353b391463a848974994a82ce9e98d464a62cb44c89b264628b29a9ee5e2767f09721ce3350fe9b51ad415f9797e710afcbceaa39a97558450d4fbaac2a32652a09b388f72f1433fa8d6b09)
(br 134
(k 6 10 0x4744ccc46183ca6e631525e4bc61a8d4e26c97abd66079aca458b3913226d4610e4a89f2f10eb52869fa8ce228d7e264af26c4aa4438ad5df09)
(k 7 15 0x5fc94a10b528e3a2fca32d61301115508bf628bf2d662494a12c292a542dc7b4ab144554262abc8a9494e425974bf17ea3408c55492d1469d4a82f8fe955aa6e3a4548aa72a7272ef16a4b4b54ab15860febf1de5fcc4a182dcfe9519eb5aac0613291255389fcc42d66284bbd2a455095098b1b)))
(br 90
(br 77
(k 6 10 0x21c3989728d732d0de4f9df0910d2644aca5018e8ef988ef84adc0ea94d1d2ec315a5c8b94892d1734b80962af)
(k 7 10 0x5ba9c8991d57b1444d5ead07db3d3213962a6acf3dae45784048d40abd5a5ca8c2bc97a269321ca35689710e8d3bd720f72d4c5390d64aa272962b0c13962cbd5e2021c62b4b84862abe2644c9f9f6c319f0918aaf9483db0ca5abc10ecf1ae763bc28cea359c697098684b909439c4a30a3388519c66a4b4af629ed72b3))
(br 84
(k 7 11 0x26687b0c898c5619471b101538ef50851b0d5a45415ea733e77291465789528e130d59894c4c44e52c3629ec2b62a8692918b0d0a4a8495acc55862fc950a761a8e3afb1152c495869396289d15a8098b2922b0d878c5101629e4b123a84afcfe22a84a84ad253010bf84c35469b)
(br 132
(k 6 9 0x949ecbf3bc5f91b77c34195463d932146b32fd0b0126a4d6022fc46906a31469daaab4166869ee6ab90a8cbd5a4050a21a7917256a74855190d2e5229b)
(k 7 12 0xad4a456c748b8a38ec0406351c755a5c9432516253891598b10a348a9c5664ab38681fc9b518a342a055a0a7ab27b28e1b350b3276acbec9b48c957225e811263d936434d6912c58b391de0d6bf10a4ea6e022c2519d45b937255c8b9123294058b2d048accbf8682464b515094121e23a8151d455b15)))))
(br 132
(br 93
(br 141
(k 6 9 0x17a86a2e4fa6c1cd224287f27d36950c39f9230fea38b8a39aa9c8b9f221ab514638cd53e45c9f26d2ab926a988b516a9b2e67a2e49b5884ecf743091aaa86631433d9cc4da4d2aef)
(k 7 10 0x1fe94895252ef5084ec5c4a62ea9252ef5f8f90715a9ea9ac5c4f92e2553212b193dbbd733305555154afe521c4a327d7212a5fca496a6ab98b8a13d49a8ba50531b087538ae5f25042fe3251e5253e621525d1c68363071a081676d38ad6622e4a12e2719ad2e1b23))
(br 87
(k 7 12 0x2e4409524c90a505355ebd44b5ea1646f19c6118e6a2f4f93bd0b0f17ab509b8b86b22a42a6d7a26aa12b4b97c90d1174dbd4a11025e8f989ab47a8f57c97a86a9c7c939868ad165a1ab7399aae636a31464d90d2e6963bcbd9ec4890f30833cc6a3153409ad0a9b04295b3540877cb5355cd2e26b31f2778a72b49fa84b33e50d0a199bbcf6152a70c618df254ab636c3)
(k 7 12 0x136297176b9722b48b867a2e714f838ab445ce29b549174ab5c86a2eb98da8c26a869c4a926d46021c9ea325ce30d0ce4b946b9a5833e96a31365c849a6e530f89acc146a92ccf6087599df0f4d8a90e64ba544acfe36c3)))
(br 135
(k 7 10 0x17aaf1f24750d2a2f58da8c9c99e2e50d3d9364051507b12e9ba8ae43d937298987395acc2a433acc89bbd361d486a1d299587aaa48e9eaf90b1afc3636c3063628b17796621ac53bd8627a4f5df1b8e8c526a9ca5af903ccacadc6e730d7a92512b599de2b31b868ef4353b3912b4f8717c895779672d0599c682808ef25ab313b95a370d9c89f3e42aa56b3a8ad572bb)
(k 7 10 0x1869512b4d95ebf15e16a9b95acc1533f7da662cc3f99e9595bd45198618627d233150848a62a717aa11172b33f98a55eb1b0f5292a15e8b10c6a92fc254b19fc2d66ff07da1679b1a365782a67efb7f93f6192905f93f6346c519233f85cc5eb0d))))))
(br 141
(br 107
(br 105
(br 119
(k 6 9 0x2f4b63d8b12b52e2c48ca7aa948498ad536ff09ccc56a0f258ce55b0d14e5087a95a4910a7aa84869d52f09)
(br 134
(k 7 10 0x24478b14af2629cad49daa44893a45552505394c56abd11e4f8a09d49fced2a22a8f22a952257ab70898993b1ea755389cad4e229e2e4f83a9c55222f0927a44bc52aa31525044fcc56a505318a83a8955e9ec9784923282750aca54ff3b095224fe51c5de2ad)
(k 7 11 0x10998a9c2dc999e8a398a4a9583c55aa728e2e951fe3fd0e1fe2552585c85324c456c262e9f27a4d95a27b2189a560ad9ac2632254a30a38ccfd2b7aaa49e925909192a73124a5bc85fe14256cdc2b66a4fc4c25e7a958493d5445bcc5372728a9c52522a1d75384a55eabd)))
(br 117
(k 7 10 0x9b4acf44ac94f50738b8b72bc5ea7c39a56430b04cc5d3607154a6ca62c4b5136a9318bd0fea924a4a9729f39bec22cb72428ba6e6e26a58a7c4bc9aac5eaa93889ea7cbd5c8f54f4b713e3989ec3d1f31a6d2b090af5e9214d53e26a90bec2b66b0945c4c5aa2a7aa122b50e6789ea547da12ad464389294abd5521432524a95908b92553549456e12f527eadbee2ea3)
(br 120
(k 6 11 0x113256422b5258b8890959e9174489d98c7545d5b2714e29d1256d61388679c5614a8895ccd426d6a4a91556aa61aa318a548a316e21e2d65e8b5695211e3fa2ca9519d45198a246ad54a1e1ac3)
(k 7 11 0x1233d50d3bc45dea1b48bc5456b3e1aa308ec867a869ea22ef5095485333115a5c92114e8ac5e621c48ac5dea2b48b8ad679c48aadc5891798c9c4a89cd854138aa61aa31ea5693d9094754d5b1d48786b0e12b5))))
(br 119
(br 105
(br 86
(k 5 8 0x75868ff3d6528caa486ad42d53621b413c8ff58ce438942588a110250a6d9f09)
(br 71
(k 6 8 0x38867c4d2224448c2542bd1f24267a515091272168af989abc8c92a2730d3e58a2765e9552769cd650ef97aaa486a82848b0c34f57c842a72872449c9fe849cc44a6e62b5)
(k 7 10 0x1f3250917fa13191525abd43d4f95acc4989315d9520f94f91d4dcc56a1629784a54464f522643a6e12a125225c9f9882f53f317f8ff09fa2c4df24e4f94c5eac525292a4229cb526e622ec90b14a1119494a1918b598a6dfe4e44daa426e62b543d137a8cf1eaa725498a861299)))
(br 93
(k 7 12 0x7aa627ca4458a121d448c9642a112148b147f93d8490924dea952061e44aa442ba3aafad6622be632f5f29b1ea16a9ea5f5324d03988ff0978cc2448962f50f5b4a5a3fc9b9093312f5f84cc52a0ff90a12207214dcc484c64f5508f90cb313d58a850f526c4365eb9316722e4a12545c9429713650b3e122e49b4b45c936b527a9792b099884a94262cfccf12240ccf4dcc64299)
(k 7 11 0xad33c2242254f3181889a24f54252625cf905e95d1d26607314d81315ca652656c0d9eb5162909362e4ad05690a6326b5b899357ca6e1248c2661a929268928a84a26ad21a91a6e06af1315a923568b949898a4297c8c9310d4964610a264f2b7132b598c0d36c7)))
(br 125
(br 99
(k 7 12 0xc352c45586951fe8fa8c465ee4551918c7bc8d1610acf26f4b255362bc8fa1c8fa6c274acc55628f6195b1123d88728e9b7cc94a292a9d0e230c9b4a88bbd53115e8fd664b152a546ad1361ecf9518c326c4d5127a936a39c89b30cf70b726e727ca3224a893e6820f725466a2a31f275ac53a0f7b089ba8ca4f917623f4b4dcc56ab9)
(br 117
(br 97
(k 5 7 0x2d5154844794628cea2b45aa550e21c58a3c5ca8cc6f90932f98a1fc8ca1d5aa9)
(k 7 10 0x89ab47b22e4de269b1252a7134594c45c89aa44de26f95687ca424e5218ba158a5ca4c3e4bd568f9509194e572a308557952136a92527c91390abd8a0958ca744a9f2b55c89d22a127317cad444df213e32a956b3c5c9524552a12b5f4987f98ca35e83d62a7f88aac51328ebe6311589946bd7c84997d3709549b1642b7))
(br 93
(k 7 12 0xa34942f87fa3a5451a4a30caf3d49b264368fea3bf915122a29194c458c962a90a140fef54aa42992fa841445f0be9991892a6df2c5102369194e929435315a87aa326d136f951ae47fa060fef9618549232321a7aa32989b44d9ea3de3209ba99cca598e631506d9889b91c85322628cc549ea322333f7a9b497a2e584acc64f59fbe546a7)
(k 7 11 0xa730c9b18667ab42b4fe4c56e2e59eb503f96f2550851c9572628a1932a716ab927244e42c544897d15152c2aa95f92be53619f4510da2a3b2f23a5c91d5164aa306b4de2a7cc4d5aaf05acc486a3315489312a4a37a9724e45ca428e9ea8cc8c7a9358cc555e13a31c348aaa498c0d862bc226af568b55ca4d9ef7))))
(br 122
(br 83
(k 7 10 0x244a136a8c4986d61cdc869357cc4c435178a91f2728ac3517518a313986b0d52f71262730d21a7cc4c58c7d3151ad46193109154c8d321524c50d43cfd4626cff264989f254e2a7330e56bb13d21d134f8ad4ad3f54840923390a18a92f090b718c87ad8b595cc61a4bc4bd0f2b1531325698a6e97a26b70ea4393b89a8df2d3)
(br 77
(br 99
(k 7 11 0xf9a18f99b89347a3e4a9c42556a3ccc44c4989f3432fa6e4a5154c4f98fd2c26f1516b31618a9152711523e5315aa1475a62ad69cbc215394495b2e48f3fdf224438922449398a89ca14919892d4e5257c95e3ea3)
(k 7 11 0x22f371454dd357cc4c4b5397c84896298c3517162f984ad44a92b5e8af98c5191328e5ebd7c851af47ca2f370a92f66a2c3454dd357cc4d5eeb0bd27c57c5e4627c5b8913889142c3df209542be4afc5656bb17a16a951225aaf4758a8c3c8f7caa65621c5ecf49a8bd7cc4d3ed3))
(br 71
(k 7 10 0xc712a44d5218df218d1345c4989a98e26f9578b91725318c47e125aa4d8eeb1d6898b91f34363a8c7c85191558be5d62630d256439132c4c6f95a90912f9bc545aae58ec321a9285662b534a82b613352129ca630d3e66e45410b1550be65627c152a15462b2b4345a89d8611b6ab1510a489534550be626d3)
(k 6 7 0x126c707cae58ea30975e884a544b946c756b4c9aa1a2a58627d0d12f2b69817d6f2b15a57cd5d615ea31426291517d6eeb05b95e6b50b4df313))))
(br 98
(br 137
(k 7 11 0x2a290be486a422329710e56a2df2f705b94e4fcc4cf5a8cf09b90be55f030f95788fa5c868a0c95f2af4d898c850312e25e630d24212e47ad66292be586f1242242af7b8632f4262975a8466a290a6d52cf28246552909e2af7cbac7f854d04ad8689b26292bc4b5098ad51e2d5363c45f4fa15f2224568be9727c25ccf56a9c3fc4ca7e627ca6e06d3)
(k 7 11 0xeb1d69b1fe7ba44758d353c847f895bad1e3fd4ea9043962f1618c327d2b69857c0cada56bb15b578f156b4c488ad78952c3538262995d9a6911a681aa416eb17c89f34e62b51379d8b513eb716aad98bc5370d0f71f2eb6190b43490bfda71f))
(br 137
(k 7 10 0x19f0d0754dbe43e546f72564c61a28c9b7cad426abd8489d1454d52f0919eb57cbac958c32b698a8e1a137550952d5370d12e5a9473104dd7cc71d0b74e86327d4615a6326d5f257cbc42d59e5185796a931fea3538b50789225ad55257cabd3703)
(k 7 11 0x28c63893b1d1f5182b612c73c5868f1ee4657628c8caee1215a36b0c4495aa37882b502a35aa9c7c83ab1e7209295a614e682c74e8752ec97b1e1215a31ce3413e431ebf315a88fa8c3aaf45aa7c4b97667a55e29b)))))))
(br 146
(br 120
(br 137
(br 105
(k 6 10 0x2b41dc9551851cc55b0d01ad2a635b94ef910d3ac3da2e9f56b142551e2655e43495518a5a8a651f4c51469548835be50a0d7030af51c355ab3)
(br 87
(k 7 9 0x10f6289b9184dafe2b0d40c31606eb0635687d2e475ab51a2b56e296b94d89322ca295f1ee969b14b56bad8af911e5189928c7b44893568488554c9f4852b5361029b11243cfa05710c49964fb49a2ab58ab3)
(k 7 10 0x316427cadc51d6eb316e4cd7e878b72fe06172b715a5b8b77cafdd69d09d8689515f5ba75f20f70d12a5c92756be5ae40c4d84e9169b8ac34eb05cc9d5a1d64d9e52a26d3af95f8488915b9369523422d0e4dab566a3)))
(br 107
(k 7 10 0x15a2bccf4d867a6e1e15e67a6c2b46557a3696a31f23e546c322e45c8ba3eb3808b722e1664ad2e46a31238ea62ad868f909128e76b37fb4c568af172a3146ad8b8b348602116af28c24c9ca92a38bab449ace1eeb)
(br 128
(k 7 11 0x51ae422d4e5fabc1474f578c798a6c8684d97ea3818a310d4dab58ec304dc8d3220695a9cbf3d8bf67aec2c498a544c5370d5692b0b79899f03132479472353b4c5692a17e90a147fa55362fc9b5d91f4851d3fda62b47fa7656a1c81afd5e2544755e485fe8551acc27c9531d7240cc75692b0a3989353598b0313e2b58e485471f5f92b243030955d8bb51d470f1a651c7d66eb)
(k 6 12 0x34c489234594611aa357851c8d7615a51c8d864acbb26c57ab4b704e95e9b91a8cc526267afc50ca1ab4a357ace0618657ab4122a38e8ad57acda70d))))
(br 117
(br 78
(br 95
(k 7 11 0x10346561216819038a90ba2903412067c9033e62aa10c77f849d7b134542b58f197d8b92b4a105e8c6a15196e56bee07511120d23ecff20a548f9f68908d1fe632090342cff34a85461ae7da54a19f68921689a067d12a40cc61fd7aa15bc842f572216c710b40c0cf9a2823d2b2b11ec716e4cc0c5b946bda889998681adc5ea8e4301)
(k 7 9 0x2f45bbe45455e21e775bc0c31cbd978b74a881a6d1f518c7137031279586b286075156c040eebb2bd463e4a8a54bd5b91309b898c724e958cd457240d012831513e63a068b99f5156bec519364f97a13e7ca8d72202bd3e43e9274552a2544daf543215b90b1417cc555ad7))
(br 72
(k 7 11 0x2e4b7062a3d668717247d0f5988f9feb30af59ae5f643d173e5aea32063fd03628bd3e5ae17244d668116698a54f97acb4578f916e54d46bd31c4a9f25ea85ea1ff51232af026a8d5e949534798ef5598b32f4f96bc544bc7d8c9463fd6e3fd421ccb710e2cd6eff628a34ddaf21)
(br 66
(br 144
(k 6 11 0x6f17c6759843acdfec51fe9fbecbf07fc0532112b35fb1c7f90251566629ae5fabc42d015f9ae0fb578e6a1a28fb119a9afdfea3)
(k 7 10 0x204f917b411ae7a90b40d7f311765f8d72fd6e35cbf5785fa5e992d29559847d4d45166ff51c042527cbd54240c34caf7a863bd55af90c756af6823ec7dc5d0334e63150872bd5a2bc63ab421d02b37a80f29b57a058a2f44f48f40abdae3e485acc4fd6611757a055afb045d5af947b5d4739))
(k 7 12 0x166a11ae3ecd75788b24247abca29eaa35987ca8c7ca42af5fa344494228499102a37aaf47a9fe2a2812f5463fc859febd45c7dc0d5e282a8afd8ead0c75780634a8fb215dafc80abd320bf81c051518b215b8818f94851a45447cfb7fc852a2557abf11a4ab5c8192a5eae5461f25eafcd72821af0b22e7ca6d02af34d5a79))))
(br 105
(br 138
(k 7 9 0x2b456d6445d622b53a2748f262ad86858c34589429d7c84a942b712a4ed66a321a5eab5fed70a14a8ff21e3fd4951985660fea10a17fa8c3fcaf56946795e844cffb48a330a85f21c417aa3569858ef5)
(br 144
(k 5 8 0x1de2bdae7b33c1ddfe638ff3298ab310b5989d6ba8c3fd662547fa447ca75aeb7)
(k 7 11 0x8ec8c91b5c3e4b11f30177889bd443d036284d9670f7aaf440e630d1eaf948d147a9ae1eaa32c66a35d7a7c8919f2d74e8870f96bac4216b37a9aea348ce42bdde2267f95ebd629173bc9511e7faf4f96b885a268f1132d8bb42e1e4fcf951bfc3fe027ab1d661aea3059bfdae226ff62af41eab3478f56392320689cc45b946b37fa546bbe522246405177cb5d3b2d)))
(br 99
(br 138
(k 7 11 0x2bc5ba162350b57a4426285155fe618895785195e651fe57a24619fe9548898a6c184a2a0546af1025893ac356bec7d8485512aa62b32b4515314da8dfe137032762b26186c2c449510c34156bed5ebf18611e51afc9da2eb3858b12bc25566b71062c5662c58630ab454502524a4a2e812f458be4c219d1748a8df6f5)
(k 7 11 0x1769d80ae4479394d99ef5058b0e46ef1ea176ff8084e5517acad0b48acc568b1778af28ab315ea28cf2cea2fb3bd221e42456612a48acd6eef9690109b51afcfb1362b4f6ef1decf05197f457dbe53b03098b0d6e1f2b74d85da069b2bc7d842c8942cc53657a8d7e45d0b40c2254657d2a1de80aec1ccaa4ed170b4cbfc7db0c3be067da16af2061df0b216af868c327eff19e52e16af7da456721))
(br 93
(k 7 11 0x202a73bc13b014d8a353c8ccf242117a8a5af5518f52162a30195bfd0ab30bf12198a6d323d8ff7c8b71ec90946b30b39096e51bec3fe421ed6eef488b31f259a6c57afc9cca43d966ff428ef2027d97f2317e1365bd15f6f933d3b032162449b146a716225a85a8d22b37a82f95ea126c3fe4248522b31272fadc9f9fe59a8df621b0312186abc4c61a4ccfb908b326d46ff1667cbd57f15)
(k 7 11 0x3bc8a8a122516bf2424497e2fe16485deb3139489453fc91908809e491918bf3ee2a9b226225f677889be536b713a1f29d44c7ca6d722a2a2c8d151f291a6c90a2a897d94f1128d10a1ac3da165748a6d6608545a242751214b4ee4231a7542f910ab35fa8c205f648ccf0a37d9df390a326cfb9199f514e85b937132262854122751a2bee2aad))))))
(br 151
(br 86
(br 120
(br 137
(k 7 11 0x1452d51687c342f462be4578b715ca745c361e9b10d6b8f945d1a23a84b5d524da8c62a1a475f22d66303169819572771512f4586b4c698578a95fc245fc7606262812dc8a9d48aa1df24762e2626288b5b95f0128b094557aeb)
(k 6 10 0x25613184bae2e14717455f2d71236389fa634528698c760618f1f026d32c79586397f2b50e071d75c0445a462573f18e5196e9398b312564dc8e0628aaf0fec307d22b093aa768bb5da70d))
(br 132
(br 117
(k 7 11 0x1154d42f4cf9a85d8185ea5c9ac0d73131314a89ea63175aa2a12658c65319ab5c41854c5e262cc8cb5c6795f13a9820d5ebd15e67be46795f179b89d99ef923e9ba27174794115f171364b86151af57246459c5c9c8b3a288125430a0ebb1f63bd43fd662a58e5e867aa51d81831cbf91af49b8a989b3e6b01)
(br 105
(k 7 12 0x4592e7d12a2ae5789a6c28c6b40942af13719f535e8af08167cd5664ec9b11622cea2bd7a7b25c26d02cf12a58626b38680963dc7d064d88359ced8ef514b0f64b9d61a25c7b5ea2e45c4cc8c86c4d66d721a434c7ad8952c56615242a6c418fe3d87f4da859eef)
(k 7 11 0x2a419e718689aa1e02b50817aa1a4d602af098a64cf8693580b1c3d966c31664b8b345847aa50f49c7cccd461ecbd2a47ca1a8ba6c86a464362a7ca2c185364550f54acd5f1316a15e989eccf2fc1c4616389b579435a82d8c36154ace1a4349716ab333dde2bcc713f48d5e639ec8695e5a84d9ad8eb316a1ee6a2a4a315eb3a2b3e0303)))
(br 138
(k 7 13 0x1536382c4ab197cbac4e94154a63032066996230d131fe8991357c0c2047557b4e822d4d398c349b886b4dfed7256506261532b30dee45c7baa4c3638b3254a91519bbe42a2a922eaf9b84d91357d4459cc6a68116623298acdeec7758b31514c6a6bd2621d7194c50294cac1fe5222c3ca8c5797a4596641a2661a08b598c349b8f79584189bada6e613ae8298b1da6f5)
(br 90
(br 128
(k 7 9 0xc30ce57acc44c9359a2c9184324d5159a6c6393186857a04b9136c78e86b15f3f4c41550e57946cf08b6195eb3a2c0c958435988f206af28a51502b3102548eecf898c32cc59986c78f85794659cec205515989b63a6463b3e3aeb)
(k 7 10 0x3ec699f70d1fe44df2eb0578e2fb3be3a4752986c0c3adf6878f989d4443d039492b35cb344c59a6c69a267b1de898afa2857a4d730386d041662cdf71744dd63ad17127166ff30da652d277dc35ee2e4d323afb172619354386b29c639e43cd8cd34dc360731))
(br 84
(br 117
(k 7 10 0x10f44c1ea3fdf739b084793afb44ea31d26a4758a7a942a0847becff9c8c53dc4ebec08681184f74798ef5a8c649a9197a89d19ec78e8498ae2e99f2b19f1f10e4c87b4ad9f132563d8554c8c767c768b01)
(k 7 9 0x4a50d899132a2f587b4c30e3234cc38689cc8c9caa2b37a828e730d15e51c65f6f70fb0cfa2c4e52272ef13a94bee3a20caf0fb579d43be7e5999f3986863c749f88ea264310d43a4d6621c17cf6af67d160303))
(k 6 8 0x28df6f722e204ff8cbac4adea6bc3c8e881579df03086a32fb7b8ef69894bbc8e9f2fb2730d1238ea8b01819134751910f9a840c744ca3ec7a2c05d69d))))))
(br 76
(br 117
(br 122
(k 6 9 0xb0a02a92a64661e899318a85cc661221e43e56b52a50980acc808b0d15294c6124c62abd16a54a2a244a98c851536a11454d94554d851984851ad484ace6317)
(br 128
(br 90
(k 5 7 0x4daf4c70ee6289516ec54dc0c4b6268f93f40cff8e89b84acc0bb54b1487ace8a514a8ace3b2b)
(k 7 13 0x4246b9665ccb4ac8a9ace5a5641aea9918b339d44429432aa932d4add44c5e231cb39685e96e54b5c7898ebf18eb39088ca3ec740c63c84599725d90363c2426d4626c555bbc43c4aaa94ad948197a5480cb1d5fc0de3550a326cc75c840994c72a57e0fa851162564d9f4aaa95984de12155524ad0ab339d142dcb317a408f259aee4226e58537166ff8ec844d97625c6f1dd662ecb339d1552c5))
(k 7 10 0x1613c65b0322e16b6181c24525318192115390c5490a2a2a433aed2b098cafc24cb72ccbf4c6262cc2456617e699675d54bfe32c5069921b2cc51984b5c2a454d4c174b5a2c0e264e45098b458b8545662eca8acd8b1715162a63038e82058aa9153398c8b310aa1464368aa548ff98a3295166254b3205762cd193fc17f498eada2fe8a8154b1642fb)))
(br 105
(k 7 10 0x26e53030bb26d5244c48a431959bfc23287acc62c85fe0b34a96b3184b5c47519968b531642161629422d6631d0ff628359664dad66321818b509559c64599362cd2a5acc612ef0ff8c92b1df09509190b577c4c91855e26b377c26c2167150b577c2662f5)
(br 129
(br 128
(k 7 10 0x1668719e5d8a30cabb538b5598b3166bb5fc242ee1231c9528cbb78896a12cf28c35aecb35aae43ed72514a953966152b30d7235fabc5490a5a90918e5d8552156ef10b7b1a12b5988a8cc50907e41c76469b)
(br 134
(k 7 12 0x16a0755488e9c56ab33bcc59c894d0c4aafc5abbe136119e33d155f891a458a48c84b3dde26c779167bbfc54936af16e256862d5df0959c84959365a545172cf5fbc413b2769b63977093c52a17259b1cbb49c5c9664d97eb7a283ca6e2a1664da458a1dcc5176ef08b425deb318a5b8c29449377a6d6b31)
(k 6 9 0x1311e216ab333c5acc612b93142e68a2d6622a4b5898c516ab94c63a23ac51765acc642fb031673610b91269b5acc63a4c612165638b326d6b310bb7fb1642ef)))
(br 125
(k 5 8 0x1727acc4af126cf1524858ab307aaa67290c640a959bd448b1672514b5988b30a959abe430d)
(br 93
(k 7 11 0x1237fbdc04c4ce9563c8e12bf21e3fc485fe48b14514b598ae5ee4c4b97885fc84484a1cc5664c42a8cb455fc244dbc6470d07f972f1166275730f958599370f0b54dbc453898a1a955f826eca952d5670991c0425d312cdfe33e12ef)
(k 7 11 0x9b10d579172ae93c3547091724c62e2e493b5cbf8690f4dbc4869ea0f545937130cf45cae023d454937012630d21a153615460229e32af11945c54c355e87c4e12424ef22a84a430d09b908a916a9b84c04908515ff2180cad8e212629525248b8cbd424498ad47faa61a4c4a97acadeeb3))))))
(br 91
(br 94
(br 61
(k 7 11 0x2121170d3e5e3133ec2cc93a128ac4dea1157cc4daed313189859c34fb3bd1344a5612d89a4284c042bc9d5c8a751c3490becef4dc0c8a92b2fe026b9f61034ad7b2b903b0ca480a749690384ae440d7262bc626eb)
(br 46
(br 157
(k 7 12 0x1134b9039f890c0e62598d71a6f58a8599af0f455d759089d6d2e40cd39f8d324303988f58a9664246bc3d1575d944648922681a5c78cc47ac54b30b335e1e8abac7a91244d034b8f1988f58a9661670135cfb75ca7061a6b4a5c4ae0669cfc44e07311eb152cc35e1e8abaeb222669ad29720286cfc698f181cc47ac54b321235e1e8abaeca6f)
(k 7 12 0x45c0c44d666bb4c77aec4c606fb21235e1e8a88b1e26b89bac3bd7621e9b898458d6d76988997e8b1732b819037d90f1f7214543c5171375dac3c43c536545013c5170f89844d7e8b22a2d6629b81824566f5116d76987fa13013bd7640df60c54d9667a8f5405af0f263150429dd462029d10c4e9224292e574d859d1d311227892d80a625745909454f135c4dd753))
(br 55
(k 7 11 0xd31a71317695c0cfb1157a921809f62566b89bac3c44dc3e2622698a6e06698ef5d9f6424599397a9016bc3c98c5417e43459662e546545154b6b6215153c4d71375d4c89a4284a1a8a8611d69d3c43ad2a44d0344ad481a26599d649b08b33ac75bc46b8d37ac54e234ceb40e721f7314643c6cb013150b3b)
(br 58
(k 7 10 0x892cec2454b53c4e21e2c5428ef9c96116675a2a7121477ce48a2e50d0f11ad84759e228e2a711df3923262a14d37d0ef4b8d39f8bb1370398a2a1ae7ab4d663d44f50b010f14c516214d713758d325c4360669cfc7d88b2ec90a6e0731454b3115425ea2160218a8589bacaf53)
(br 25
(k 5 8 0x4dc4c2ccbf45c0c122f55984aa2daed320277aec989eefb24235e1e3d62a0ae8b1ae26eb)
(br 157
(br 172
(k 7 10 0x4842d46b611e28a9c48c98a80a14779ea86ce4899ea86835b08b53c515389194050a3bcf51670d9c9149093f3ac84a4235b08f138859c34f59c9194048cb150a512267aa1a2cceb0eb849e235b08b53c515388ef22af52070d9c8c54050a0f)
(br 160
(k 7 11 0x20689a5c84cc4b31eb1521e8abacb09033acf1454e24650d9c919429144b9039f909989663d62a43d15758b9584599d678a2a710eb7aa1b3923280a148b8312e34e7e98a2a5990f455d62e56116675a2a711a6819d7392628ca028522d7c3bd2e426628a9661af0f455d60f)
(k 6 11 0x1210b53d52e4496675d8475a62465318a9c44566245632851ae2ce1a77ce484a421e25a8d6c23acf123298c54e222b3122b1942875b14d73be720f)))
(k 6 11 0x3c51549c3c5170f8985fa2c98a2a9b818f50d6d7699013bd7640df612b2ce023d5016bc3d150ee15d163c51535c4dd753)))))))
(br 58
(br 148
(br 169
(k 6 11 0x3c4819de970d769a073f21243607311eb151016388aa12f569acc54a2a2071323290bec5998e4ae424a93d464bf4ad0954c06ea232fb15301242c53d50a3ee72eb)
(br 199
(br 73
(k 6 8 0x34c78c4c98a027793189c0cfb0952a4e23150a9cbac69a264352b3bd13819f62032b35cfb44dd651)
(k 7 12 0x101113699ee44e1244e07612924552a869c42ce1a628d33adeb3909b809422a5ea40d8a85232808f72270940ec22d4a938893c34f59c8ef404a1314f54287ba1281d845a9527121a7ace498a025098a7aa168e51232808d344c89c0ec25248ac3428d22950fa489d6a9388ef3d47d9a681c36722fca1206c54295c3c6263d4d7699f61f6891732b2629b81895a545faa4c740dd65d))
(br 175
(k 7 12 0x40cf53bd2e30cd31df039f9093c66224286a56d73d62a25681b1c44dead31f6f759869cac406428b1ae5faa47d9ee42accc71f65fc0dd64b1e234d2b40e7e3152e4266235e2a31d664644a9527118a854e5d6454b3232eb2423edee81a1361103788eb5490d8a9c47d9ea40cfb86ce43d5663bc899d70362a1496465011a63edee81a13610d73d552711f67a84dc0cfb86ce47a8b362a14a293)
(br 193
(br 61
(k 7 10 0xd31a7133ec5498eeb109868eb898eb7d90944ddf0310f3de563d5a63c4d3899f6484a931dd64ac98c3475c4c98bec98bbe06392425496622af5639de4e52142489c561a4ac93c342e5d7131d698bec89bbe0651)
(k 7 11 0x1de971a73f21281cc46bc546ba567da06eb1a663952b32322cec216b492550d388a13d487a06c5428c53d4629670d9c91958478952711f62a61b3917e509ea62a145a16698d84788eb549c42ce1a7ace43bd427a90362a14a2c32128192b1e35b448c54b909227039896635cf58a880cacd73ed137591912b012b631d6698d843d552710b98690d7ace47a8b362a14a293))
(br 190
(br 37
(k 6 9 0x48c64599d7010f55490318a971eeb324d845aa9240d153c52a2cceb455524561a711de4561b391de40d8a2a5ea85)
(br 97
(k 4 8 0x4a92e5986b611e284a1a7114b86ce4629ea85)
(br 73
(k 5 8 0xd74247da2462a5c8990d81cc46bc54b30a9388c542a72eb)
(k 7 11 0x971de819a73f4c46bc542855263a06eb10a698f5638a154acc868d3449133bd2e988d78a880aa4c740dd631c852a5666f10334e7e3bd2e42503988bf35e2a1aea931d03758912a4855990d1a6891de9721281cc46bc542fd5263a06eb18e548a942accde2d0d33dd0921a84a2698c0ec22550d38859c367231454bd50a404699ee44e1244e07612924a9033ad524561a7114b86ce4509ea62a14ae7b))))
(k 0 0 0x0))))))
(br 157
(br 160
(br 34
(k 5 8 0xb911378a1244e076125a78859bbe128a909454f1869c4779ea206699667d86ce48c903809ea85)
(br 37
(k 6 10 0x1ee819e284d84758a959a2a869c477a1b39232629ea8512e1df0334e7e40e628a8c740dd634c2a61ac759dac4b877c0cd39f9099890d31d038a85faa50331dd634c86b1d675f)
(k 7 11 0x25c819a73f4c46bc5463a06eb1d6698f563acc6992e34e7e98a2a31c5fc0dd621a8ab1ceb59dac788ef4b8d39f90398a2a31d03758d33ad665d21a34d124ba6234d038a8c740dd631ca9598d325c69cfd311af1518eb318e59a06eb25677a6234d12206ef4b8d78a878aa4c740dd631ca959977066f)))
(br 190
(k 6 9 0x21af1484a8a431915290a1244de218a97206b324d8480a628c8a984881cc62a27e98bc515869c48486b9eb15988ef8c86b9f677a864285069ace1a40ceb7d9df39)
(br 169
(k 5 8 0xd31a73f20677a5c89a073145423295908d75498e81bac3fc86c25a610c429add6b3)
(br 34
(k 6 8 0x3c52146444de28490d81d8480a3286a2a435e2711f67a87dc0cd3122b38690377ce48c903516022ccef31dea85)
(k 7 11 0x11910389a323c61b61152711098c9ea77a06851f67a90377ce4788ef4b8d39f886c0e623d62a484c740dd634cc7599745c90db0886bc4e24650918b21428f59c8d31a73f1de971e23c607311af1524263a06eb18e54accba6f12e1df0334e7e44c5dc0e6235e2a484c740dd634c2461ac7598971a73f227311eb150bf54a0663bac1add66990d63acebe4b)))))
(br 175
(br 73
(k 6 9 0x425212430d1d70146421b033dd6640d214246b6110d54a1240d132270d788f52830d8a9c48c8bf808c77a8f162a142a5ea779f6257033ee1b39)
(k 7 11 0xd31a67da24899de97227314547bacc8a8f584a32254a9808d73ed0190bac8c8fb449133bd2e44e628a8f759901464549c498a42854e5d77d1ee7891340cf53bd2e30cd321b039f913989031f6f759844e1ad71a663bd62a2545faa44557f032428a90ab331dd64b))
(br 61
(br 34
(k 6 9 0x14b202c710d599ae77c2486a127da262630d2622be1b1381d848c8b984a2a7891542489bc61a71059c0e1a3adea435033adf7391423ed033ae0231dea85)
(k 7 12 0x759df091ae406570f3ec77c4c959f677a27030c7808f1b0a722d461a26a938c3431cef848d71af2b879f63be263ecef17278c4e06254a11429d0a16195ea9206f1869743acef848d70a931dea80cae1e7d8ef8992b3ecef172315e313818f734c59bec2cda71325684a6257a4e898af4dc0e1a391669590921f01639de404c5909213ecef44e06169a2dd47d89159ce44256698d861a51))
(br 73
(k 7 13 0x3d50d4c463a0686a4240d1378a249718eb31ae7ac545c9e263bac80a324650d909312cec23c509153151318ac34e218a6d2a521428c51d6fb9cb122d10d8490d80a329091321319436c220686bc4e24050945477c643c58b2142875bd4166f786bee725121290a1a3ae028c93118eb3b08a91d70945481a1a75bc4e20b381c3475bd486bee724647da0675c0463bd50a45)
(k 6 8 0x87c044b96675c247796675c6484a067da03210c77ac549584da44b54486d2d66222cc75985d4e62b0d))))))
(br 148
(br 40
(br 66
(k 5 8 0x10315263bd42547aaa5d644d0181afc3ec4ac4e06c50f77da023dc89badea62acc4c606ef)
(k 7 13 0x1532d0eb7ac2462bc434dae7ac542458a484fa4348a9d7091ea77b1d2a1528a8eb849e29522686ad4e221b153d4c518ab50d33c6b640cd39f8a9598f58a859c04f535c7fa0281cacfb1159593381c4dd6952edd434cf73ac89a1b030ef4ba7e31cd33dd6675c252a62829e1a8b31ca921234e1a898c581a556b611151aeb5869eb39))
(br 46
(br 169
(k 6 9 0x34c6990d81cfc629de971ee789a6214b581cc5151a6b30899a72b4a8bf16ad75498e44cfb8191345566eb)
(br 157
(k 6 10 0x4acef1a68922681a5c78a07311af1525663a06eb0eb42952b3206698d3448d31df034ba6235e2a4847daa4c740dd63ad03455675912e1df0334e7e3c66235e2a4acc740dd63ad03455675f)
(k 7 9 0x1a73f176698a381cc481a5c6bc54639a6b316663a4222ab344e563ee06eb206448d340d2e988d78a88aa06c734d66142a931c7dc0c1ad2a3150ab3759031a6891a681a5c5d9a73122681c54639a6b30bf5498e2fe06254a924450a428559baebe4b)))
(br 73
(br 43
(br 169
(k 5 7 0x34c81cfcb090b3118a97454b31662ce26485f62a454a55aeeb)
(k 7 11 0xd742442cc47da24899de971af1518eb31522a566639133ee0690bac4b9668a8c5255d631495b08639764ad1575a54e23ed03454eb9c8bf206c542d644b9668a8c51f495758c515295b084496635e2a4fd034add695388fb40d1524254bae722fc81b1481bbd0b5f2061e35b4491310a5ac0e623bd2e35e2a59880cad1315d81a42fb1524ab5dd78f))
(k 7 11 0x3147d2546296a4ad84424f1263154a9c45ca1a7a98b390954858a31d668518a3e8b33ad2a486c20eb849e28aa54e23ed03454eb9c881b1463acd0b5918a3c52a5a8c515295b08848eb789318aa54e22a5210c548c3672212ef3d44aa42c542d7c628b33ad2a5a8f74250312a81a1289baec225a3ae123ade23d62a953890f454315230d9c8ef2424ab143150175acd0b53))
(br 169
(k 6 8 0xc52d4849ee4fd318191375d84424a91d6f11eb154a9c487a2a18a8aa461b390eb7d89540d8a40d7e77862bad6685)
(br 199
(k 4 6 0xd33ec779f65fc0c69acc63a422ce562fe06eb)
(br 193
(k 6 10 0xef4c47d9a68922681a5c6bc5469acc95966639133ee06eb1421528a8d778a54e231481a56c23d48ac3672206fb3bc81b1450bd50b3b0fa62942256c2152953892140c36c36723d481bec81bbd0ac3)
(k 7 9 0x7d285610f14552a711f6819d7391de3ad036290918aeb59a1450ac222a40de2953890d9c881afcc5206ef12a54acd0b3b30c62942b0878a2a95388fb40ceb9c825606c518ab3428a1584425153c52a711ea40cd386ce440d7e40d8a3d4c559a167759)))))))
(br 157
(br 40
(br 178
(k 7 11 0x1210fb1927e9896675d845aa1235e2a789c45c9eb390eb5f9ae40dde85242486322ccfb44c98c0cebb08f14251522a78cc4e2464b93d6724c463c650118eef429ec788ef4ba7e2ec6bb4d0398a2a43d154646bc85d606b8cbad6644d5b4fc7b9a681cc4b30f58786b8cbac7ac549634c77a5d3f22669a07311eb15212809f63ee06eb1d62548584accdf53)
(br 172
(k 6 10 0x1132021a659aa4c77ac3c599d7092123be43030d39c90334e7e3147b8d769ad66231c7ab4d670d1d68190d6b850b4deb15)
(br 169
(k 7 10 0x121464899098c9093c61b610952a5e27122a7a869c356b3921e3d612908bb34ceb8ca2a852428c9192130db08b545426e1af13894545477ad4f59c9031666bc3c77967094550a6f1a640cc53bd2e1aed340e7e3dcd340e625987ac3c4b8d71975863bd62a5d)
(br 34
(k 7 11 0x86c252118f192268c8f73c503868a92d46b6115240d0d789c48a869c356a7ace46b9f680903778b334dea852428c919436c22d5153c4e2434f59c8fb35cef18ef5429bc9090d8c881c4d19436c22d5153c4e2434f59c89d31cf14291921a77c2440e2642489bc61a3ae336125a8a9e2711154e8f55ace47da027a90377a16d67b)
(k 7 10 0x10120677c247598f1928a62c849c8d39f8d3989670d0c77ac54809033be123ae32404c590869cfc69cc4b3868c735e2a404819df0912b75c645a98b21146598f569c347ac56be4b0f1808f53be1234c95bad098c9451e2c5908519a73f18a5acc454ace1a35e2a6f)))))
(br 55
(k 7 11 0x1e2908c510143512b510378a56c222a3acd378a54e210377ad4c59c87dc642cddf091de8198f3118af12332142df4778d34491334d034b8d344c89c0e6235cf58a83ed2a62c84c71f70375836a54a91a663a156759)
(br 46
(br 172
(k 7 10 0xd32248990377a5c7890d81cc481acc848d7878d31ccb38cbac7aa1b150d340d2e34e7e3c486c0e6240d664246bc3c35c65d63d50d8a92c449133bd2e3c503989661af0f0d719758f58a881cfc78a07312cc3d61e1ae32eb0957ac549753)
(k 6 9 0x34c8922640dde970b981cc5150d75498e81bac6998eb312e34e7e1730398a2a2a4c740dd634cc75992c4b895c0cd39f8d398a2a17ea940cc775847bacd331d675f))
(br 169
(k 6 10 0x424a8c6521212898eb42632908a5cc435da73f2ce1b6112d45435bc52a7124215361545218c9094851598a1443d0d6b9f677ce440e7e4b90d44d03988d35982a4b37ac3c39c65d622698bd62b59)
(br 172
(k 5 9 0x86c65211039f8f198966465d761109454f14a9c43d62a8190334e1b39095909525998e4060685)
(k 7 13 0xa8c65212123c50389a32909314fcb386d844b5153c52a7113f3be32425159891990a142a50d6b9037798b391e2908779ea97207312cc81baec222a78a54e221ab531672544914c5213c50a3c5210f53bd2e9896675d84434f14a9c4699d681ce45498e77a0659a16d61a73f10377a5c69cc47ac5428d2a2fd5263a06eb0c742acebf1d))))))
(br 73
(k 7 10 0x4350945463c6430cd73ad2a62c8440e26426324fd311f6eb909093dcf121289c0e1b6110d78875a56124c62a71242869ea2e53a3ed0d3d56b39095808ef848ef31e3215263bd62a1f719206c516675c064285)
(br 46
(k 7 10 0x1132028ca1b5b10d619a6436073f21a80a3235e42b31e2435a73113189a1210ab331e3235c4ab1642eb2066b8c77ac5469895c3d1514659c65d67da060d6eb27aa2b4c4d916f1898d30d78787322c59a1632eb3ed032061add6435a626c8b78c4eb2f9)
(br 52
(br 124
(k 5 10 0x12a15278a549d21ab5b08a9388b53d6723bc8ab5cf53150a4b)
(br 172
(k 7 11 0x25681a4234d038689548489a070d16a35b08b518e869e295388b5454f51a681c367222b2b40d214292c84a2a8ca4256d3f4561a424ada631325b1912a5ac84ada6240d2b9fc36c23c4a921298a1ab538909454f512b4553a2256b0d9c9194ac8c9f72121ec740d0ac3)
(k 7 13 0x2028ca1a1d678a0713464849e30db0886bc4e210386ad6721df09485154292c809218690d8c90921278a071325a84c6481a1278c36c22a44c61af1388a2a2a9d136b59c90f1eb091eb1518f1942b0c9089580a3244c84c650db0823d2aa912af1389150fb86ad4f59c880c3c7ac247d9d7194550b53)))
(k 5 7 0x435214548ca2686d848495235ceb26d6a710ca8a86bc356b391a67d9762fdd685))))))))
(br 122
(br 117
(k 7 13 0xbd45c1dc2f6b66f87837d6e2eb32fc3a99e27b098bb5c425155e99f1322e5497a15ef92f4a950844d9e8d2a484af57e22a2a62e834048a8575490b1359d1412d4954d6617e599d43b9668722a8496acf7c8a2c7c426a6d728afb1531534584c4e2e8f1ae59913425155e840abc309224295f2275146a3209a8154acc849525ab5e2f290ea27275598b38b8488c23fc257ab9)
(k 7 11 0xb316626df286c4c26d7a21a8d26d9e61840acc5e842acd1a4dabe270931c5385cd6d66435171514e552b37dbdc297093691557835a9c67a5489a2d6a44c89ad5f22447126ca8ac238b5c94a855263845c4c44e12204a1152718aa6d7a33cbd1094561b5b21a8fd2c21a838491f7f88698f5b87cec5265a2a485849452830d8ac4d66d3))
(br 125
(br 117
(k 6 12 0x262b548409da4c0c274a9a4a631744e8aa11519494990a541371794ae4a885fc0cb30ea2aaa68a25535286850cb4590c044a84aaa6a210a7faccb99c89aa747fa564319)
(k 7 11 0x2fc650ea15f01428caa1091c75422471d09b7cd16029d11d44d6698ca45495e186579944c54591a6c89539212a57e2a49b2bd670d09ca6d5e435233e53a4d56126d6ab91036195e2bc8189c9b4a986b0d4e1cc8cabd6645d032cd72f7))
(br 107
(k 7 12 0x3d9164dc0421c86b3e46454851278b92786ad6270908ba34a989bc47f8b345c44be62645cf9166ff9891711e45cb14ebe41d55259bfe3211642566651393c5311c51b1515e54966424f1389d4b091214b4391f0938ad43591e297093c54e9586b4c25445d2b312e4a9973198491322aa1115479154ec6419f135fa541d632b97c896a42f91722d652b311e788b594aa602eb)
(br 128
(br 117
(k 7 11 0x2f458481a1454c7e7612a3aaa65215546c0c286068122c909e29523e5091ea96787525438cd4a9109989358fa157abf0750aa9584884a8a75548ff4b4a9854dd65217a43d95ff091524d8e345428ff286adc3d1325a84c7d6ab3)
(k 7 10 0x10ab314e89856d371359c3c2f54e5f986898752545493638ad4a99fe8515254d0a26c852a6af1359c24256c238a2645cc72f57244d7ef114f4d94f2273517257d0c84986a9086aa4b52ea6d4e10ea9224255525a8c72bd0a9b598bd33c8d21a98aab270e3352a4449f22a5669b15e4c4b34da157f03))
(br 134
(br 95
(k 5 8 0x136bb91a271524689c24f11e24245ed05313c4ba2f446952b31e28933ec303)
(k 7 11 0x21cbd848bd78c8c78c4ca1a2650c44d4384cc5234dc0c5aa428a8952349b2a43a96a2f52b6113609ebb438a9679c6124262642484d0c2bd09a7857c849dc26868d14f5794f50e129b19e7b884a1c09b6184a26753b83a92b094daa60613b53c24f71524ed224544ac25371f22a12b614e44d8b5439c6135b0abaa6122249b8ac4da6b3))
(k 6 11 0xeb03aa2af9485d6ff24633dd70914219e7ca128aa85318182a4cfa2a124662af926267c0dd615210b314da55e224f0916a46612eb1d63884a5d69d4b41edd709262b54dc0c7c89b5ebc57313)))))))))
(br 156
(br 81
(br 122
(br 92
(k 6 8 0x31c2061642d22b30b32f50d48bdc4fe169192d07548885bdcb540c8d670908cc3c48c7d662468fc257aeb)
(br 83
(k 6 7 0x10b48c9fa468fb4c4eda647e1647e470907fcfe1613f54bee3e2f4479fea991bdc204409230d6991f8591f29248aa6470f)
(k 7 11 0xeb10b638c321ad33ac699d6639ace234ceb41c7c309520f68ab1dee75bec85a4631d0d103491f28698e718785ebac435521dd7ad31094c61669b1e3e9b2123e42b4b52a6770d69843ea694aa443ea6f975b5c87a520eb0b6391f42e1a48d0b13b87a166104b6a6eb8789daa61616a54b4c54bde4681a487b8d33fe76434ff9fc2c22def231d63eceb7bc7d06b3)))
(br 125
(k 7 11 0xb3166f70f745d0a7fbac7f8af484f732b1c4fd0322a9fbdd4e09157c549fc0cf759c34216af8aa062bdee4a4ff759ae10d8abdd4e8910e2753661861578c30f98a8f9476c286abe06246598818aabc818ee5498ec37b9170718bd14455f2ff75ab42d63a4fe1a7b85ac5c9ac65d6b9)
(k 7 11 0x93a3f5b4c5e30b29e4dc0c2be2e3fe3e56c2bd4e67c5cff04d1e2714d9231f9d93526ca9253438189b1ee8fa86ff2e447521a1878d3e2eaf85acc4c5198485acc5e243486bc5861fead4c4a9854cedff1922a06b58c562e0ca56cd456c54b59dc35a60e248d1f1e3175693526a5ac5d73090f156be5d6d7)))
(br 91
(br 123
(k 7 10 0x85a3e9591f4ad223fcc32462ab31d68f8b32ecc386b1418ed38f854b4ceb9592b122d321624656a95390d3ac969325ec2c31cff4a50a5490b3fd2948cad66f518e988f530c54ab62a2e5157592b11563c7d66fb)
(br 88
(k 6 9 0xef3ec7d9a70d21a455f7471f63ae3220669ad61aff2123be1e86a060c7619af150ad8abadf663075ace16818eb1a6b36b8eb40c8198f157d90f40d09778779aeb51e22d4af81b1431cd359c561b3b)
(k 7 11 0x1ae86b4c85bac86bc4988b5455ae15b157d9036290b3ec779f64ad4e16b31455370322ad386877a1709262d33ac315ae314d386bc67a7918e14e91698eb116c729df626c48acc4c485acd8e4c6067d085638fb30d035aa25de1a632c54698d344ad5ae1debb14e779864d90d5d95f032062bd1f85bc426eaf7dbad8b21)))
(br 123
(k 7 11 0x6188108f40aa5d719095a16972a43c616af598b3618ff30da70d0af05347906c775875aa4c76184ed4e8b12b67a7cbd266879d6a913e4ec9d97c9bbad1ec7698c708330c243ad1e639028518e878c743c8fa56eb40aa566f510d46485408c34e8cf19f3322a4651547bad522bcc30eb2bd0661a1461a74388eb3d5661c58621ac3475151668abd48ca2aeb41aa58efb)
(br 88
(k 5 8 0x2cdaeeb1862cc81a12c3778eb187157db1c1098ba7c42acdae425de213353146bc561ad3)
(br 67
(k 6 11 0x24d172b5ac3c3d61e84b1c86bc478a122d47a9dec721af187b0c7aa623d5524c6b2fb16a598f9435157d9df0309bc24f16b919455f62128aa0484b1deaeb)
(k 7 10 0x10b3ecb521ad3081428fb4256aeb0d386bc47898e7d8ef22a7d9de9b818fb35c2e5f66b8c77aa6dd621ed718ef522afb21e84bbd86212d73bc31e167fbd44c5367789729931ab8d71371f3bcf70d699093c47d9093c5aeeb1096b9de262b586b4e7a79))))))
(br 86
(br 120
(br 134
(k 6 8 0x1eeb30fec307f61a741fcf761ad43ca0659986c713b598c393887c4cc3296b391abc5993b8e861be64e0bf89c249da16f79882ce8b0914559abe46a3)
(k 7 9 0x10f5988fc25d6d716611d59abc4751259a8e2e1465aca4eb4c60621f1d23a9d2d45997eeb27a2d6622a3178ea8df31310357923638bd246c751891b1d862f4c317a8eabc2563ac77594543c8ebac23c8fa1dd6b51624752ac710a47d0ea305ac4e5252ca391abd6701))
(br 132
(br 117
(k 6 9 0x31d0f3fd0305798f35808f906157af4a2aa5eb230c24767e5053d7cc7c9a98e0f79aacd0a276f54fc4790ea08bf3dcd5531913d7ca062fcaf2f66b13)
(br 89
(k 7 11 0x10d3dc439ee16e06b523a3d5137b8c227ea595cf744d0b5488ea530d81a8c48d02818516265b5487787b1ae26811463fcd7014288ca46bf1551eb0daba1e48e8b1321a8c9eaf71194189ac8e0221aa2cd4819ef2989a8cc2af1ee2032351828e03231ee51c2d523be06c7)
(k 6 10 0x875a8a95198ec31464dc0c2970d578a93e50d518a90b951af4ef101136a951b1e161eb3f094c8d530d3e4ef12a47d467bb1d86147013bc57c4e067b)))
(br 90
(k 7 11 0x2467c91d435674110b518f52bd662467b618f92969eaa3234dc0443459c4c8ba1afb9490b18659a4f0d18659c4e62f70fb44e522528eace8224e166a3a2abc45d29a5946b9059abd471d0949acb357c4e021470d21a8ed2d130b3868b97dbde6303081a27418e881c75139890f48c28e8b1f1f281a6b130c69d84db1c81abcb34c8c723ca367c7602eb)
(k 7 11 0x3dc516528085798efb679f30306393f450634fcd6020fb63867d95f3278cbac7a848d0ec328e0212989c7433e26226b30949eca389b3e03458187f98648c48cf695acdeb1915e619ea94d45ee282a8c748f89528e468988f3fc95d167a28c4e89563d44a58cf89947458ec042752a3fd7e4fd4623c7f9dc831edee0ba7b92a3ddea8f2740613dafc873ddeac7a8c65d6a9))))
(br 117
(br 137
(k 6 11 0x17ea3136af9486b969273c662274a93c692bd09d3c5125084293aa1a2851a14a92745fbc52a2cc21536af62c844d91e2449d11e8508923de223d0b5f31885262a35ebe40775c9ecb325290a6e8f03)
(k 7 12 0x43c90c2c5092a628f918a5fc0e3afb011e5cac5f32d878b94a612f50599ae26cb3588792d459a167b2d8786b966a327e958a32ce7640d2b3fcc61952b3fd32958e859a2494a841f435a568559d144e98e35de29513657b1643010c78485192d7bacc7ab1cf94843ed76954885da553a2ccc71666bbe50926f21428bf0a36b8bf618a1aea145897e7bbd42ceba1febf61a555319))
(br 89
(k 6 11 0x25477a022770986c0c7abdc3d87acb5218581ad2a42d5d0f3dc80a1b0b788b940484c3606a320684a421d44ad529512a909fe8580878a8af74261a4b485bdc85c25eac7)
(br 124
(k 6 11 0x9b40cfb21e789ee26d8ec321ebb12b61a067d895314f55d89d152789093d576952492d424e244d031debb428a32964da56c31014dc0cfb20612aef3d61ebbaf98c3dcf151a067d9093d576bd)
(k 7 10 0x7798eb53dc5198ef123a9487b4ae06264819df295d919425211ea578b93d5465da645c9ea3d576bd85cfc868fb818bd216849ef0d10d5fc0de242d1349c89bc47dbdc3bd8a1ccff4dc0d6a3bc2534581a1278ae58e40c26e06c53d4244a77bbec4860684bbd7731)))))))))))))
(br 122
(br 120
(br 94
(br 101
(br 132
(k 7 13 0xa70f7979bc919318a821d5aa32cea1a6299369157584394f2f609fc5390146d27133b393d98c54fe48d1b5da7c28cf7858a393b3c273277b92f0569fe5ed349e2b0d06092f3d8584f676cf938d325ccf2ee52ef1720ea7baa49ea558335)
(br 138
(k 7 11 0x12a8b0cf1ac7f4aad418a911363f84935a551627a8d53dd42a66628ca945828a54a30a9cbd1646cf728d1ea95388d88f7b916a711a4791643a8c45a369b5a9c40ea8b1164ac7947a9d5242cd31a6874ab044b8d34ccde0be4387f4dcbd16304970c23890ea353ab48d8f742c3990ed3359661823dda6872ceaa9fcb246d272370b989271ef0b0fed39580b538ade5f59217311ee85d061a99)
(br 134
(k 6 10 0xa3256bb0972cca39ca7a49d2ba2bdc5d90b5192324713879ee8da9c48d7621ec54590b698b37bd045da16678b316193b3deeb5)
(br 142
(k 6 10 0x13d28ccf29e0fac19ea9ca7bdc3f99e5993e13f1b0951f67ac1166f753c2c5f9274bd464cdef010ff1a70b4a8cf2edd211ec133cabacdef2b2024cd9e23687a5576ef)
(br 148
(k 6 10 0x1a6998ef2fe37071ee5389ba0825dd2bb28cd30ab96535598a367bde9e3dce91fcef2fc51b3e670b116698a334ca796af7598d3839d713)
(k 7 12 0x2ecc52664ce3707151958c19a8ef0e9276a09e67b2b183355d92327aa8cad35678ad29c539172f1234bba58b0f139698759989ccf4a3256e9878e9264b5938ef13e5f8ff538dc2c5f851a4e4be673d183359182d5373d286598c19abdc22e629aa8e1e3acc1182b354c1824b916a759cae2701))))))
(br 93
(br 116
(k 7 11 0xa72571d09dd0d234d9233156648d4e27a9b8ec3c9f8c595891a9e6a46d3394c1c2568b23e08b2994662a75289b106a73e9292cc98a52a74c8266ca4d116539d495c742f8a38396667ca52b0b14e58d3f8f8959593526ca78d87d2644aad429f45506165151b9aa9e470d)
(br 131
(k 7 12 0x2cc46a9c265664cc57c8c2bc5f4c9e54e246b54dcf434d32234d3264c1598389f58a0c159cacab8a91c49930697231324d5833353a1c4251a14b3fc251b4d886a6b2326a43ccd1b53a8c07591a570d4068221a77a7eb3d9662202710a71f602c19a83eb04995d4848959fe3648cceb59e884dd41fcaa21ece9ea66522ccb710619d670b34e2a95)
(k 7 10 0x43c4c96a84c7c47e1e4264685acc84a1e85a46a718a5388fa469b23e91a5686b708713d47d329522e54e3ea34d8957789ea629510d9ca5298839bbe7a991364563ea353c6c52d3d8f8831ce2e4f63643c3ec2c45e564d64685d5caa891d2c87cf4a398a3f1b539314f4f728cd33bc1f63a8aa2ea1a5566c1)))
(br 105
(br 131
(k 6 9 0x33c369ac59c2c25dd6808eb8a83fc04fb411674ad296788fcfe021fc75a56b30fe9b8aa64a984d9fcef4d6022cc48d469b67c241fc8a9d55a226ad62880ae54733)
(k 7 13 0x4050911d59c2c475ee80c4c23e95bde1a12359a8c5991f5cbde1223cb31673d12b4789159bdc47d7224f4f47d66a385886ab4518519334b9ac2f94a8f1f55a244a359bdcc589ce43ae3e95822d46504c2ad265362e43598e4591595a3dee063a8e3e77973096784dc550d62cbc4793623e1623d8b1b))
(br 117
(k 7 12 0xbf46c54d7f0712a1329b518ad264a31471b41d7e226ad2dc419464251789abc8395abf3ac2c48d5e28c9544d6e26c7f1361ad5aaf28c1ae26b708b569464cafe5e23eb3609094fc3f92b2b4d6af15e42546bf15e4fd6a4d612b383c04246af4d88b425172fd4660b3c1ed17579662fc25e8b8aabd5a17e89a2d6ec5)
(br 89
(br 133
(k 7 11 0x10f1f672f714f50deeb741c4fc94a6af7368c529e1ee92523dc6b9c8f787849838a74a50f74abc4a498a52a774ad44589723c89836c74be99255ee25c4cabc1ce2e3ebdc3d9170f53b041de265c95722e91857ca686f735898d2c24ce44d5314a62ee96789ac5d4ea3)
(k 7 10 0x10722caf0afaba8c2dcf6459431feb735bdc7b8f741d5e3a516c504da8e0e45dd2cf15e5187796ec120eaf11a5ba8e962dc62ba516a715e2beae25260bbc45add4e49c8b129253395694574abd8a1465b9ac9489cc761a7b18a5b92974a2def1318a21b437b8c5272f75785389ea659e1250f62abe0e22eaf21ecf11343d175796af77484f8d6f729d832b))
(br 81
(br 133
(k 7 10 0x2e422dfe87a6c41860c5c8b4784d60f174dabc8f95e5c8c114a9c98275479094e536c720e2629491629c5d1e22d174db3c84a2e475315299e4d48b9173acc445e6f158d83a932a514acf7484d6961fe371706b8b93f3383afc808cf46d075f82bd9ee913557b048d93557c1e2ea7)
(k 7 11 0x1294f5150c16395e6b17e234b735bdc1ec97a2cb95b92341d154da9c4cc1ce6286c5d7e22e8f22abf7b9292470d07583cd48aa1a2fe6a8b038cf5491ff318a9314a53583983532628aa52a89299ac5d4f1b))
(k 7 11 0x1fd5751532af08aa655eb5116398fe4b8ad63a548dafc4fd9e4744767eaba1f2b039d5e2f295796ae910f4588b46d2e18b3946cb718ae918a2035735c8c80853c251b94c1c4ad53978912d63715579012dce929456c558f13)))))))
(br 134
(br 101
(br 103
(k 5 8 0x7790b1372b137234ca12bb116538a746a8c14658c9d168491d18a389332b2c2a1c9deeb5)
(br 138
(k 7 11 0x2b4e950422ca74a9522a497a2d5a7508b23c539169f91a5e870d34a8d35695328cc53a451ab456d05163dcbb0d32e9fc3fab61215246c97bdeb28d5acec1467f48c236b32f5492f21f2313197c6d6e24c48e127f9387f2fc5da7e1699)
(br 123
(k 6 11 0x11b2872721f2b0ea49cc34c83bcbd0f9dd6c4ad0b34d4e17e619b54629d0921ec312a574ea99548d322c24cbe6192e519d461b155a23428e764382697d333d186c55acc42832d898999589acae1eb3)
(br 133
(k 5 6 0x25abb34c3be36b511b539d44b5769384a93c9f0955abbe3699)
(k 7 11 0x246a32470f26b1b11a584714ab4c1fc9ea2d6a519662d45ac3c30d1aa383ac416b318da464ac3f96b238389acad430e92653723077a64f245a133b8791b43c2c5223a92346d0f4c97c2fcef43d323bd6b3ba3aec6988da276f24e8dbbc54cbc9dc3d1625e1d48791a26d32270f25e91897af90f1b5388da5d8610f49e7643a2c25c7f9d88d43c6d6ac5)))))
(br 105
(br 103
(k 5 7 0x29c8486d53c1c41ca5255662bc9b42c9553a8c26c5292ab34588fc2d4ee9)
(br 157
(k 6 10 0x5c966a30891ae7f2ed2ab70426b28d9fe2a1467f1d61608b979fd8a4248f25631ca389ce5eead1125694a0eb0b15af72ed1618ef72ecfae9)
(br 67
(k 5 10 0x3f9c60f2b20e74c8c2f8a91b4eb1b07f83aec88a0ec5051a9e3683853c8dd315256f7)
(br 58
(k 7 12 0x12b070f742d1e5b947390a353c442471f42d4628291c7d1542e267bab426e463dd0b4792b42c2b6165d94553c8e9e0fb41272a084a9224bc8e8aa78fba441ec2a4aca456263bd3f4563614e379af1f0ad9692d52a2b13a088b13d8da3ea7888a7506162ec779368b1767d2161463b1f68244426e3ee9a29113a67aa791e0c8a9ee3e92f141979d3153dd8644c1223f94739a5c7c9ac6c56cad4f5f)
(k 7 10 0x3dd09047a9447ab65ec312b46d1e1ef2f47d1346dd251436cbd1d56a9c6194e88adc29d2a8da721f622236a726aa0a547d74844ce91474ba0c7ca0c555a444446261f4a78fd2c12aa783cac6191553c6ebe63)))))
(br 133
(br 76
(br 81
(k 6 8 0x57acc33d169b0b35c845abd36b516633cbf29845a6cbf3fa9446d7e4b51b5c896b3ce633c7f0fc8b20f2d46d3695)
(k 7 10 0x254b52fc2256a3f915a2abc4583fa8a792fc45ba4456af1357a6c2d52745845ad5ee44ce92b69fa862de9ef74b8912d41ad27889d34557acc7792353945598a72cdee4b48d9fc4b60e8d9f57e4ac7f515d21f4599073b16a2da6c41d9e4f9cc9ea8a13f91c45432d8933697c50d07a5916141abc1e5a4450722f439f9310be399373d8d9fd2abb))
(br 103
(k 5 7 0x22d2a5a9ec5dc1c5c8b3578951f576e9157969d229eb32fd165396aa3)
(br 139
(k 6 9 0x31caf28c2bd26568a72fd471b07315a93092b357839926955d854d5998a6b1b1365994b5f87557cb5470714a2449a92651a0451a2d5e27f350a39ac9d66e9)
(k 7 10 0xc72ec41e3ea3040a6d5e639073a5767d15a518ef8d8bb31c4dabca32fe222ecbf74a2c44449c6d075792312b072dce95d8a99171b51a9c6397622abf3dc568ea83cb54612a2fcf674aec56accfa2dca346c59946e94591b22cc7095839d2bb176a315a74acd6b3b))))
(br 93
(br 141
(k 6 10 0x31417eb61c4a327e0e8fa6cbf08745d8a1ece928e6aa70e922ea39a91f2fc8fad48f97f0945e86952768b8f62d4b1276955b88e9079dcf532ef)
(k 7 12 0x4fd4b3d8b510ea71115396a950c32d67a2d4a74a9c42ce969e887a97414553d4b52a998382d63e950fa61cd5d32b0954d88fd2c5193fa18a75bcf6222bc1f4a7264f257d2c9ac242e8a318a3e9fc95388a31fc13d4626cfe954ccb60e254b514e61cd44c9865ad0c264a74b48b4aaddd323))
(br 97
(k 7 11 0x28c97a4695abc04f3ea65531b074c6cfe87923519113a56a27f2b1171ba3ac44ad2e087a5c8c0e2b588a0f2b5789b22d2b87858a9c29cfeaf10eb510e8ba2c3895aa98db148996e18f135692b44d3243e0e18f2b1172374862a9cb72bca32d445d8a8b11a1fcbf29d321b47f1d55aa98dc5428d17968c50a3ad83dd6d3754a9c5195245afe36f7)
(br 89
(k 7 10 0x31456946b133c2be96132a733e1f070f2578b131451b3d171108b5894e1e48b67ba47b863ac4579173d88887a5c2d67aaf8388ba4f1508d63b3c9388b9abddd32b1122b56215ead6292d45dee12e6388951c7cf73167231c1ed8aaf24e8b0adc7e721174593bde2225a5b91793bddd313)
(k 7 11 0x21e8b11b5a916972b62d497a9e460eb2345d8a1332f8aabc4be2ac712f48d4e2472d25e9ca47098f89c8b92b65a93d6dee4248b4ec4da64968b79dba62a20eb512f2a6469aa9c9aa0f1f14e2957ef709ec24ea4c8872651627aa79182b27f5ab5c254febf9d893b5c4d87f29d52bf8bc5636a3)))))))
(br 139
(br 86
(br 117
(k 7 13 0x222c735c4d9414b55152d464bca926d8e095a8ad4b1111a8a25671f06ba3ea32ccc3a88d72ce4e09795a6e8fd45271469b58888a0eb313e54b5caf499370a32cc1c2ea3c97b1c41d1151b5c2a65e25f3747b0cff152621662bd87078ab148d855d3f2d08196abe0f0b)
(br 97
(k 7 11 0x2bcc717e3f8c746a8c3bcfe2a54e49854b5ca72fd463dc91966af2468aa8c47b1cd74b1017782fc8f9bc44305df2f99852983333de268b0a55198e9b097c3d160d75722b0f08f45888b14d74b5787f0ae4bcfe4bcd7010feb163cac838479ae7fa88f7a1936252af628bf4ac9b2569bb151620e931365fb143faf691a9ca1bdd531b)
(br 89
(k 7 13 0x15f4b47c518c5579ac23e962bc6ba1bdc639462d526117270afab8ababc8ba2ca4abcb58a2972949e0216244b1e3e4a44698b2d7bc4c6091643d2e1271512655cd6c512635c055e40447d1ab16389393162ba494d0def2b21e1625f4b98e1ad5e16a8f43c9496a87abca1b1e9643d16184b113e87a2487a6c96abd470b)
(k 7 10 0x2fa4e7f286f71ee4a5d2af18e2a462a03230b5a5c1c4bca580b1e269b11617e3dd5f4338835a94af4695223f0129d362a33750c948952be2a7bafc11351538a4c9c3f96a4487f4fd462ad78d8358c222a7f1d52a50d8ea526c528e950d8283abe16a3))))
(br 142
(k 7 11 0xeb1de549d6c30a726eb65462675a8c52d66619d6051c7d129329e27251861524aa9cef286bf5d89b2629ba9c27c9552a2abf35d471b0a38588a8fa8fa86955d880b0ceb6b88da66bb30d1309551c2d4e2027bc9ca92024ed2d8992a43ca3a1c2d66c11862bcb347d333de2612aa30cf29546bf0a34091b23c9ba8d16af13f4b93f2bd224c61e29ef70d698a947ba54a1a768d51ace16e9)
(br 150
(br 131
(br 81
(k 6 10 0x4ac6ceb0eb46d0a23eeb46cbb4acd46794a2eccf4aa6c4d8bf236955daa430dae33caf255360d74b4ed668d1525c842a7d7e52d6627d1f33c5d8ea3fafca5acd2b0b)
(k 7 10 0x30c7f0da999669718a858b367889a6c85acd223fabc2528fa54c59184ab045652a5fa64da2fc99488b91824cafc5f839bbd8233cb94ca5666bb1626187f27d76234c527d5e47c8a8958fa6c8faa28d047a567623cafa5c2c89b1566eb))
(k 6 9 0x8951c4c44d1f35d46eb0eb5198f2511f8984ac9f58912b385b043bc305262635b51afe171b063cad6612eb128c58982c71122258a60abc468934a8a4a35ee2aeaf62ace26e9))
(br 70
(br 182
(k 7 12 0x52d8675a3c47d8e75c4c4d61e619d64a626a309b3155e5154b3dd1321f2b59851ca452e571521f33116f7619450b3a1835d2e3ea35d82ce3f4575c444b89b14b9ac2d5e4949fca42ce97357584b8d69509594a6576177334552528633e67292964cc216034b84cd5470722a4ba7e879167b92989915117336185195e55d3f59ca616e9)
(k 7 12 0xc33ac89828cd729599d71103ae234b1872f3dd1e30cb318a61cbc59bdd0a2ecc3186d72cc61a168da9d4619e7bacc7bb0c578a359c2dd3350b32ed1b3ac3ae8b1394a3e166af2eca380c943a69e1365398ac346c3f9d64ed47071664ad862ce16e9ac91b4443f96a1c5d61673b51c1c858c76193b1072b598b34aba6a24968b15))
(k 7 12 0xa322a758a72fe369905dd5d3580880a5612c11664791f518c323ebb29cd73f85d9eeb3292a7549df1126a599153158628c286f728651c3e629aace16e90bf9886395f01928eb8891b101579015dc94549df114c880aec2fd76256f759cd41d711589767b845b0cbb80aa461880cad1b4cd76ef262126a72fc44ace6b0b609d27d)))))
(br 119
(br 137
(br 105
(k 6 11 0x27288d0452d67250952346d16c8b4789b1665b0b66d4c80b6753ecf5824748dc7d2956a9c5795241d4e11e45b0d5a28225e66ad28299c1e5a08754b0c5146d4786d56a9e22c5)
(k 7 12 0x13316a87847d6b1b4b911494264faa742ca9889a5853c1c89abca55e2948fa258e9b1824761e29c29c89a5ca494a5ac5579114952963b0c4b485ca48592d628539f4c523445912ad94d2d5e1ec6291194a2e4e13d53a3f254761e494425255892d44c7c96c2c24d1147853d4b45a34955b8859168956ca58eb3))
(br 133
(br 95
(k 5 7 0x18e5793f8893f4ce0f290cb99c74998992bd271b)
(br 88
(k 6 7 0x19ec12473d060cf6370911f4184dcf44dd76464ac3ecd52367c4446909254ba224b3236cb42845d3c6796709888b331d5b29)
(br 74
(k 7 11 0x13327b1b659fc2d5962d48b59a244248dcc5968392d0fb3d60aec9688f95d98a5abba586092e45adc65a0e41e221f4a760aee7a751364581ce7b1b13639c3d9659888a3e47c2f8e7318dcf49fa371d141564da0bf433f8730e69f99cb5769916e25d664458e0fa59b2d072121f4b3a7c443993646c36d2d2d2fa657729027b3f59a2ca5aee2225299899a665abb65896aed82cf)
(k 6 10 0x2e44690a36adcb3166c12361667326d3267ad43a8932cd32af04bb15525390f5983e94f071664f87d54b2cc1060aa4fa995d883ca459a655e246af31c839824caec9499e2450f4cace9679))))
(br 105
(k 7 11 0x27a4f58a06d255333d5dc6c2b42ec56d2e3e9592c044999e277251ae9d9372f8f91f4a41727f1b52e60cf637090a78f8ad9499e438539d44da6456ca4c51721b54ecf978a74ac4919e7d2a429e47451235788d1f54e7f16648d1b539526d9ec4426b3314e7f09594880d2e4b6d4692f252955682a6668719e49576959688d204a92544b8873c8c321d53330995784a9f54e7f18a5d966264c1539b67b07)
(br 101
(k 7 12 0x2fe4e4bcbf99c044ad4b5d84398a9709f5dc96670703fcae962c445b14cf93c442ee661525a92d4a54156c040ff3d60ac45ab3e4f0901fd822232324d6b3d5882869520e7d3f911369075acf5762d58a2b49d84bdbd0f0799c6c628995d84d966bb0bb9da22a99e892a3b331333ea8659cf52a4d488d74ad0499f60e598a99189f0632ccfa9560cf5630f)
(br 93
(k 7 10 0x24b1f1332de3aff09da55830912a5b87d13b17e7a9560c3ca187d3d9622873f33c30eae879ec1cd2ac19ec4427a2927d5f86b4c47d4ac96661336d4b43f8da5a87d9293350cc387cf657072524ec92a5aacc7c5bca52a588838c1265ff335f9294ec5395227ca74a9ec6289da256a16a934aadc17c730e63eced2ac10733e8a94d97224d7e14e4f9f43fa864997c49a6c98a0e734aa667b1b)
(k 7 10 0x40422e7e93853abe9711297071320b645a652a4398a4948b588a59ed4f0f0c50c5a5abcc7888314b188a0eaf91822d3256c050941e664046095229d333d0c19e91162895c1c234a0ab6972580a1c91860c0483a22429833d95ac61ec3))))))
(br 99
(br 86
(br 133
(k 6 8 0x89acc98a5a5aa1343146226273917e899134d9114ad1f12e4588b47c4da62629b2728f222bf2731f519d4598a326c5aace2228cab8f75a8af84ace8729)
(k 7 11 0x4044451ab1152f709b4450f95b0c26711137094063e22a88cdc1f696426771f22b2b7bb4c8088f2ccbf8a9254bc97c2499869cbc954490958c463eeb18622cb33ae4e3ad6e505294ece94bda628e3e50c759494dcbc0d75b16a9ba1ca602256b322ceb11561861a13294ed6675a34459d6b758854cec22e52b3252c32521f48b9db4def13))
(br 142
(k 6 9 0x7497ebb23e23e66d3202eb0958898274cac898b709559b06173b059a556e3fd1374ca4749d62e5a6598b5254c128e16cf)
(br 150
(k 7 10 0x7d0eb8fc2430e5e1d71f3fe4a74c545988b12b095b84aa24bf60c2c1868910e9da951524ab351861acc379164a5868d2124ee4a45a556e5050b4ec4990b3aafd82454a09d45662b3b1865796222cc359ca5d313)
(k 7 10 0x12f4e484b04e91663a4d342ceb8f84aacce995c4447d0b609d27d085a27295b90f1159d8b394c4e4a47c89a3eeb11595a268fa6c8f8f716b1f439132274525652b388830e57150b39484596b3b8ac4dd211f2130b2731394adc2eccf87859ca627250b34588a9ee8711359ca58711092a931513b8aab72989ba6da8d))))
(br 89
(br 149
(br 135
(k 7 12 0x20e74c55354449ac949da729a93583a22454cf4064b6d1357b845a562233ca0b15d23dd25217113ed749a89712e85266869c9414d5821833b4d424cbb4d98b418394117649a62b5748af94e31443d4682971324585d5a89b2a4fb5d08d3154ec388935126679769b2229aa364b3d1626290144526504b6aba5892b118f88b26616265eead)
(br 117
(k 6 8 0x11d1831f4949ca4b131622ba992d63f110d3316264f44ccb63e45488a5243cf56a455862bc1ad5f011514d55e932ee4b07)
(br 90
(k 7 11 0x1111d2133114a67b079fa5c2a4c542e7e404c524ccf93a2c9e867d2e2221c445079f916954c87fa559610b4ccf5d2bb21633c99839074387d4044951141d1a41d8b4b49e2641c4f622c54544f6530b74abc4799e6090ba190b10e94c55d2f7)
(br 72
(k 6 9 0x1a70b16222c8fb4cafa5c44928994965b0712e18b4b24a8557865b15a713046ca515579a633d0b4a5154c91542d16e912989a2a8e91d265d2f7)
(br 54
(k 7 10 0x22c1333d88895838c574865a2313216e993a5ca1996265d232d5223a9960bdc22e224459650c439eea912a7bc2d322a48e94b88a5582254a5265d2bb037a64c18591d14ec1898990997bc4c948a2678a51cd330b748992a489a7a7d8893d27aa75060ed3)
(k 7 13 0x1151ee08d53d3da64052957c4c265ee1eead9c8ad74c2c14ea97b8f71ee8f1bc8884392b07928f2cf1113e87946a9da63144cc2c3e8cb46a9d2e14e67a54678de8d0cf83a227d5d92520223435ab4a994c4c949294cc2c152aecf4fb1157d5c14f5747d25808f719e4cba5258a92534d2725274bdc7b8f74c8af928af30460aa54f57898951328d132ad19e949f411aa9539323ed5e225b))))))
(br 154
(k 7 11 0x24a67c8c92c7c32c1b4ab9f602c120228d1b2591c240faeb8fc4428e761770914e5793d67d2c8fa9e849872d9191f14b4687d23449a167b2575c1c182bb27aa73dc9ea3e7b8a33057687045c954665b3e4624a8f98c498c15da3e87758305774f426770f01f58274c769e8484a9b4749468d2227d27211e8d88c265234c27d0a1ee4a9f4f71132c3694ee929e5391184a8d9f0b)
(br 164
(br 133
(k 6 9 0xad28327057a9c74a2c9ca22b59189ca22b593a5acf16a16a3e91b4f8885aa35d225cd322ca31167b8de5448b57ad55b29)
(br 137
(k 7 10 0x10145483a723de233d115a085aab62327069cee2a14669a54b507b579468d9ec945c4b89acf7918c51d651c04f718a1ac938a8a3809ee87a0cb41f4a5a9c36b0c22cf74795eb5888912546196a8d748579a68d9284b92557d5c459a66d11145a4aa324e24d5b578957bad55b29)
(k 7 13 0xd313b659d72716e748d392c8c659d629ec529ebb29cf708b628d634d4e5d9ee8727e34d1e1f48d57ca422cda34cfacf91c4416b3b8a875cee4a33c495772d15e34d9f4b91c1c33ceb938bb33c49976eb9285d94f3d07d23483cf57687272749833b16a92b3e470f)))
(br 133
(k 7 11 0x12ac12628eba48aa5b070b5889d2548ad14e56c4453d5ae9a283e94e2b56b0715b1114e5aba52b2904ad74f6254a774b3c475277b93d5762254965405291ee23e5f29c36ae67b1115ae9a2844c741b4bf3d2d48090f9e9f58206d2d662e91d6399774322a948bb3ae5b072522ec8b252739ec452a99)
(k 7 11 0x1fe07b48c463e83b4c496ae1774f0c55d9a71f3d899122a726d3b24aa7a2d6e33c33cf742456c056a33e1f4b1524a9d26092510f0f17d32bba1c8c1a72515a60a8709182568894cc463e2871f23e2dd26286995dc961e2231f4a449a025dc960eeb)))))
(br 84
(br 149
(br 101
(br 123
(k 5 9 0x11343ca988f4bcff8ea164ed3587cc442d0f98a6a8eb0429e992d4a79898a2351f15)
(k 7 11 0x10726b0f0fa47c448a95aaecbc618a746818e1ea70c627c7f43d32bb3e98b3d12e2d5332670b3f83fc1d0b12f8ac3d2609b4c96a18cfa7f5d90f20e4f582699f48f13d4561ed753a541162b52e5923d2608b34cfb3d11669c754e25288cf49e9d58b1310b45507469150c39ebad0a21f0715d3ebae224b488a7a1867f969f582b1))
(br 86
(k 6 9 0x26c8a95eeb14e24c83a9d2a0de4fb1448e5288a3aa78992f7bb4c4048da5f15444fe296990fe9b5390125f1522b1143857b1626c3)
(k 7 11 0x10f454fe6b94ec334c759a607f4db0d0a4a51522a5dcf4d71158e8d39ea9d331b14e30cf64b45acf4e218ac3429154b4578a76189b698952d4a75dcf533071864d469cf469c741d67a4f66a8e9f54ec109ea66ba5a8bb1fd861869316a61ac5ae16a1c436a1d873d628304fb3d0fa6287d60821cfa46b4d1f490619b4b59e8998e9c54f11)))
(br 159
(br 97
(k 6 9 0xa72870925f1512f6bc3c5396235ca7878c550dee1439ea6ca735e47111629b94e08756b14b111a4c8ad4f50ea76b85894e62c457f1b0a72fcbb998ad0bf29ce65acf636315d707)
(br 105
(k 6 8 0xf715a83b149b20e49845a14ad62b5c8583ea3e958d88db5d1f21c62a3ef78896d2b49987336cf60ea7)
(k 7 15 0x3144450794932a7286839625fa6c4f4a72fe3607b3e98a16e24699a1cf638cf4f78fa9c8d87d99afe222367d14385a36bf60850e373d4b426b3d53888a1c889cd7f3383aec6287d314b120ebb4d84fb04b715ac516a3eac484a2283a4dae2235d1438593d8391d22c399f623330859e894cf4fa56c257eeb)))
(br 136
(k 6 10 0x659b48d0d746a2c1ae1cd7eb17588d87b30666bf5d8f76987b9335f9d529659f48d8659a67d6093383a9c7b853c6d0e41e52c3)
(k 7 10 0x266bf29e1617e8584c6c918919ee858493b10b298591d3147d202989d68587b2c8d8c396861cb4e217e65ccc32d630918ac342c1c2c4bb4a88fa54ea11653a563a2ecd732c3ad7e4ec930594a9d5970930c91a164f636a7368cb30cbb12346d0ea717621d4f0119648d0743c53c6cc630d0eb11a625e83c8c9ec6d4e5f8bb29c7ba5c8da1e8b659d4fac1))))
(br 79
(br 154
(br 103
(k 6 9 0x10742428c85ba54a21ebb34ca74ac7488a0e44516848609d2d3539b41470f658848cb99aee0e74a3417eeb34e222ee0e0a769c2dd22c48793d3a6460a6b199aed967d)
(k 7 11 0x92c7c3a62283cac32e1e2ee0e214f784c8c0fb3d92a131b21e8da661d31b4cd9646c305ae5f99733758953a4f7698bb0cb87a0f2b2121ae5fc4666eb26684874aecd353c6cc75f21234c5faec8b19669a9cda2bcbb19669a9d1a080b2e4623633c1ccb99aec8493d3de22d33ea1c2c458afdd64047b85298616bf51844a8d013143eac596295a62fcc10fae9212858c51f61ecb0da4cca3469333ec1d773b))
(br 105
(k 6 8 0x11115f33e3a11136a9d4ac124a35d3242dd2af09b7489dc2d96bb1258086d1fc990fe4cc2dd24cd0b266c508ed5cdaa7899eead)
(k 7 10 0x1073a4af9014cc4d5e9b15a404b14d91116b1507d21e22b16b89ec459eeb07d588c520285899a1d8aad4b84aac46b90e2c64e85ab582cb14a2d439a9d2a264cb4684ac1ce90cf3eb2e1616a3ea542d67a0e70746d2a990fa1f52acb09ec3d0b3e96ae94d81c67b0732c9688da1ecb3eba58abb)))
(br 93
(k 7 12 0x162749fc4b5d28b0ea808531d61559ecb085b2cfec1589f441da623a96888a175750ccb2a71bae9fd369911b11b3fa6d325b48dcf60e4550b26dd23fc8e91654e367f2a285a86cf65ad443d96608c146d1127b073589ec1d118f9070c19a98c3a8f64c9cc83b4cfaa7)
(br 105
(k 6 13 0x42d1521683b3c404fa24d011f5595051f25e85df5359e95f33e3aa71d24064a23e9b4cae41d4368fe6f4b87f4d88b4981bcd61bd1e5f22a41e029b35c83c7d4ead)
(k 7 12 0x8f9623fad4a70c12d5d6cf08735c3dd0b37a5d5a1d642ce610f499f4fe1fd16c158821e7d85843a3c41d0f9e9f4d79ab054e42c9b1d63ad1eb110e3dd0f3189b28a9c3ad1e18c9ea661e93107107456a71b276c13990f31885b044dc5507499fc476a225ceb608937b91145b3d6acb)))))))))))
(br 132
(br 134
(br 93
(br 101
(k 6 10 0x2fccf3be770709b3be9622a7bafccf3be763de8717098a6e8626e96162576633d175266de9cd6e770f1de679352534354c7797f4b98915588bf3dc77d2d2327)
(br 121
(k 7 10 0x27a77d6d36265672d17e77c6c52d3177a6a8a94f296ef1674394c5c5389489598dd4922fc2fd2a9b15ea72e8a726ce226c5c92ab321ea712a3fafd33230879dcef27a710ba43cef38a565a1365ba6296d1e461fc7789fbbcfe7d27e518fe9507f4aad65307)
(k 7 12 0xfb2767d8833bc9b087a6e4695a1adc5391f3bd2a3ec9fa9cbf47d463ec91a2a8fa6c8ca9c4aafc4c67aef4cc6c13d38cd6361e438ac44b53295918a1254b72369d92d91a64548a95292334c9b4a9c4fe1372334cb113b4cafc9184d96e69d052d8fa2b4b4884aadc4c52a9927a0ee3fac4874d94e4a52a715a894becb192da5c8c9ac6d4707)))
(br 123
(br 101
(k 7 10 0x44d3b09c9c54a4a5174b92f43d67432a623c7f2fe872725e0e21fe5297a1833e53612c33d93ad4588a1c5c1d6b72f0ff3bb08a5cbc3aa6a0fe7594a2f4321e0da634786d1fd0f3990f57d473b98aa421d27978abca5418992716b1521e3fcc676d3)
(k 7 9 0x93952252b3a19354a49a935ad8cf9dce546252b35bc4ca0ab647e9644cb90cf89ab48aa9e7620c8f1159dab622b3b56d16a72ce5ed31314d43dca55a1fcaf12956b1c9d89dc54b394a8e7222ccf2cc488da1329159aa46796693ad49f8da528a959a8e5efb))
(br 103
(k 7 12 0x4d89b50cbc519371325efb21e061408da59d6e5e26e2628a9fa6e46f31f6799de44c9da269e962cb93ad44d89b13b50ce54644df60186b719598b1285df2f13b77c4de6c71615988a8c2bd508388bd50c7c2f4b540943139c894961146a19dc4c22b134d89bad9290c294d85319dcbd5a0c29b83829c9b51c8c2d54e568ad988358feef31c8b50cbde6d3)
(br 88
(k 7 10 0x294b741c9ea2a5b915518c314b3d454e31b27a9489498c8b1f4ba234a538bcc24e55d2e8aab6267d8c31471f15b158d9314b51b13b4bca47da271579b1c3ed6e518ef1cc539de977999630cfb07da1e5ea322a456e298c6c5189761c1c6b94e15f151de45a5d36f307328e0e8a88752b2ce2b5)
(br 83
(br 105
(k 7 10 0x28c97a771b2762b6a59d459cee5e1b4978d8a5d060f1f0a39d93b898506273b97a0e2632f15a9894247d5f4fcee3648c16a4ad049e45cbde71516616eb345626296b31668ac4e5e2be4565f136593111a45c5457c8de62a69b32e0f29)
(k 6 10 0x2cc8dc1d0246e623cce33d1134b8b7117469c547290a3568cb3cc46a8ce3150549164dcbe260b394cbc0db5394a97077d822e27290a926d0fadcbc8ac8c4d4ef94d2de60a19c937284918cc5636af))
(br 73
(k 7 10 0x41cb712eb309193b2c50d2f5986d41c97a0eb37d8fb1475b1674b79abc0f75b79b1c4c5e64be0ed30ad2dd2e5198e8d8a34bd1b141a5c1da71f1864d92759897c9d964650744ca5bcc48c6d5e1365fc6c9797e89bcd8e4e50709b32e5f1b0af2d4a0916ad97bcda715)
(k 6 10 0xbf4c43892aa109b2fc98a5636c314648e36276a383bec6b88356d5e63bcc4c63628e5e93b2c106a39d9960acab5431f32e5e4bde626e8f26e9b35ccb8d94b54e0ed3)))))))
(br 94
(br 93
(br 99
(k 4 6 0x14af31ee798fb20d46a102464a41c7d469b)
(br 141
(k 7 10 0x2443f89f39b042566212e37a8d229b12298839a44438fec14a87790f1fd833d3eb2c3ed1f11f859de9acf58243cb51335496a6084cbbce73d27e8ba8e62a714e07d24a5c7da2c4f5827f23e77a444a5de734a93f23e9522e39a9d46a1)
(k 7 10 0xc12868321691887cc5e6a7060a55e6ef10b5992342df677c9499a1e28733287318bb2c2cccea189b167439f9de14ea12467da3f255193f3bd6e3eceb0ef4accc5a90e1fd2a4fccf1367f519960e093cc53248b3c4abbd9729)))
(br 123
(br 101
(k 6 7 0x26719283270a367ca433e3223e2b2f07d23d22116815688088f3ac652760cd49a89749cc18c867a8c971828f8592923d5317)
(k 7 12 0x1ac1857f0b27efb25248d3556bac759354a55ab30eb34e6e8980eb67d4d47135090b34ceb5c94e29c4a546478af0d675a8ea71321675ae5673911e758af2dca37d93534c5a86151bec569a65bbad672f0f64d6762268f29e167d863a84957581ae6e89a3da64bca71534d6261d5534a9193ed0b53a0444e167d90b53a3d66c1))
(br 103
(br 96
(k 7 12 0x3acd34551f0539ec8b18e6b799d6658a123da72f02066b23658c769a1c31d06285d625c20d8ea11221ad2e8f6989765c4c40834c2d1e226c72168f50919073a9a2f0b5393722e21693cc6a6811178591793a3d96a3)
(br 99
(k 6 9 0x10f3b42cfb09b48c4c26c75936d39784b91ed3035ce457cbcc29b89ab41373b8fa1623c6b272a10c292a8a142619ca6e26a307b7788f51847ab4a128e26f3)
(br 105
(k 7 11 0x3cc839de9911f0cb373092254d02a30b094b83a72815194b4ec92a0e253610ef39cc65f534cacc3bd32799374a44953959a0e15d375351a8426de61672f22697a7a4be52ef4cae447e5e25e91929e626e0e4e44e522f98984bc4c4b8fe27cb73b52c89a6dde8f0af23eeb358308ef97a5e26204a9cc4f223c811844789b40d4d46ad)
(k 7 12 0xf3216a321e23e4e2030b51acc28e1612f44d1e51d4e4e12f4f51f2724e9777b2c4d95a23283a05460a3a59353dacc20f4b48a6e260b389ab459a8e162444d95b2f41df6136fb2cc245f6245664dae5e6af02e5232f4d844d368112f9aa3e975688328497a7294a8a8f8731852526250ce66e9b1353093f97afd462fc4d626b90bf0c29b28547377984b92335131518b948a6d96eb))))
(br 83
(br 96
(k 7 10 0x4bc54abc4f4fb57a6ef3077a17454b8ef2270b5784f62685a3e1eb3097123a99fe664f51387b2c858aba9713036aa51ecb06947c2ea647c8cd6423caf1ce171722e8f88f47e76a9a291321c859cc7da16af9ba8c8c889a7a8b799354550b26b3d659352325bd643ed5b47eca8a9359eaa45090b98c5d471b)
(k 7 11 0xb71cdf65993d16e85905962a547311e623d6620e7f45d962cd152a53f45d46811662a5463bde60ff5365c041e6ef42c3ed5a46cb979d44c22fc83a1f1323648e5e26e0efb13283acc8a9158d88f85897a4a83cfdf622e8d4650b59a8c41e6611b4bd6d079ea2af34084da0f1342c5cbce02af))
(br 128
(br 53
(k 7 11 0x1ce7e9b1e6d72cc3bd2ecb146c1135898ad3052585abc2fca322aaf9b89798430abc975c8611cc9794bac44d5a23d230c28ac1c3f9471fa99ded322a12530a8e1644da62272f2dcc17588f3bcbf44de6c7)
(k 7 10 0x32d0e89b4c2b50eaf0eb9788aab626c7087a549aa7ad332d1e1d72f44d8ec11a663ac245431cab351968fd755a136659668fd764a31c34e168f60a8c54d9618ef318eeb115929e626e0ed34a8d70eb26e0ed3172cb438c71523cd8eeb5f85fc2c8392948d7e8fbac54e0e8fb4c1d72fa9b2d467f))
(br 133
(br 63
(k 6 9 0x778ef6babc578eb305ae35da634cc165cf4659d6638d732da64554b49c6b9973d60a5457875b4caf9ba3e30596a309ac5d15495e63cd8e31c9193f51c6caec949ba2a92bcdd6bf)
(k 7 10 0x9712ed311579b1c4791623ce64cd2ec11a62cc8f57d2c23da63cc8f5784aadcaf0ef32e3697116398d68f60cf423d2e759a622a60a3d8e2dc48a3c4d91e20cc2ad0456ae8f59b055f1305cacccb8788da5c3b93935936c78f8d32864dd1320ccb8b9a6c14789b23c1ad22494b930acc47b055ea3))
(k 6 9 0xbf284839aef320e31d3631d7e6b84ab5cbf1065b9e6c750bac12ceb8f8eb8389520483a3e614d9ae237372a71f0d6759370750b4c9ba3623c838eb97cc6a6cb)))))))
(br 99
(br 86
(br 103
(k 7 10 0x1847b93589ce446c544788aa3c9741bcc8f9f62344be2f1909789cd506eb24e26e8f85885a3c186728a9ae26a315b799273bc236728ac4e7626a9dc649ca35f628c93a768f85acc8f835d6c7788fa0ebb3b23eeb97875a3cb37b84f8614786b1f52f3589b4c34e5e2730b518d325c30ce430c56269b)
(br 88
(k 7 11 0x46c60bec3fbac26a8b609294bd254d56651497a2e89cd5d61f679986c1106b31162868ccbc8cc7d06ebae984305f63bcfb458f911e41b0546216a30ef2ba168b59c9c55e768da1644cef7991f7593b59a5c7d9d63cc4ce2254e3679bed16304f9518551856611e81254b72348f9377d9fd8715)
(br 123
(k 7 10 0x3fbacd32264d50e10e3dbecb3948aea6ac11f65ba166d3ace43ed861eca30713dbec34cf67d935575d6830fb438fb4190b3dacceaa90c33acb3b78c32cc75967571ec89b4e6a4ec47dd717ae98426f0b10689cee729789bc2c8f8c39bbee2315)
(k 7 10 0x18669cbc4ec956988722f2f61c7c30e3e3cd2afb15b3ede6bf136699e65f84dc54a31164551e454ba23c4553647abc59bbe73133ac2c54a2a698b314a4ba2a9b12e8a9ae2645c899d61626a4392f3ac4dd62b675cbc9ac4c479de5f9fc4b9138a9ade701))))
(br 150
(br 96
(k 6 9 0x8a89aa56022021ce16953a885a3e7553c859cc7d58acc09338bcc79a562a256023ac759e6951d6859f562bf)
(k 7 11 0x1133ac12313679633b1622e3132c4ea2c59f0b17e42cd3599362ec5dafcb090b123139c91542e4a49562b3469014952aa31d63bc51a6c4a9623aace16202859eeb31371522aeb89adc8097643d2f25e80bbd130918a99e5d895495634f11394a2a80ad433cbba784699f2f12f46a8eb677877c2d1533e273959854c2c5294f46c550111a4a94abb16617471528f9468f93eac57ef3))
(br 70
(br 182
(k 7 11 0x58ad4698cf8987cc4cfb42c85aee4a33c8abe49b2267da16b39ca8c3ae5e22b1326ea1a7f0b3ec9b9f689bae52b72262172945d663edf2253434cd134bd172728bc7dd642c9ba66fb8ac4442e52518eb45450966cf978eb42d15057ce542cf898858ff1527e8ba66bb5f92f1f3251154092a54ca562f3)
(br 121
(k 6 8 0x33cbb08f1ad9f2f1024bdf2b11f2759272ed9e8aa844ed624ee262a5152c292b3e5eb30f658a164d494a4b3f4ec2a4f675ccd7629f1710692cfe2abf)
(k 7 9 0x1133ac6987cc5626a31159b8f9899de2ed3624c5da8d7f1b059c2d6242ccf93858dc4f98a88ac4c7c966b15b8f9176cf1769b2cc9493b5dafd47251663ae267b842e2aa35f85fcdc85bbd5211eb33ac5da167b9ee6a17ebb10eb11378d9377dc55f311)))
(k 7 12 0x88accbf1827b97f3719e85bbc4794623deeb925ea0880bccb798915404ba0eba19f6f71f6759871f8887989a3ac2c47ceaf722e8fa4f0160a5485962404cf166b19284ee3e85a02494ea951d659ac48fbdd6e202a12ccb1039ac64a17616bf79880bcd0b0759a72f6790b808eb3edeea1093859ee106eb3cd62bf1621d7177bacd827d))))
(br 119
(br 93
(br 141
(k 6 10 0x7f1630f27e608571ce629147c5389b58891515335fa344c61e26d0a304fa444b10d65f962853066a1f4a726c45d3b99afd5220eb144425c7b3e90f5286534d361ece7311633e96339b052b3d)
(k 7 11 0x1661d5829503dbcd2b0f0a1a5582255964f4c179c5c2fd3d3e81ecb385c44b70f22a5622cc4db3d7ef31434ecfe0e6bf99c1d1a1cc9719679acc99c1d2b2916a1f3334a52747d0a3cd074452a2fc951335f92b079690b1339aa5a4ce53070919a9338ca4e2c49526a9194bcd1ab9))
(br 105
(k 7 12 0x17246d5e56ca43050756825582ad8d8306768f0c13a94b4c95d9dcbc568ad60c6e3e2cc8dc1c83ab6524bc496768f2964dc1c87bccad91347e960e72f9db048892e83a62204a94bd831b9ea9c5993b608a5c9d96798a5c952983c0441c8891f4a55a79a5907222b92d4c19e836a9c40ad43d8d64dae4244b51b529a5acc2d8f64dab65e15a5a8c12d4ada2a3c2850a56ca49ea0e8889b56ae626cf)
(br 87
(k 7 11 0x2b4c110a3dc1cada0e4f459a0f295384a60e9b58c4c9ec6c4ceb68d8a5c9422e260f713a5ca492a524f517330c19ec6d4e1358ba534b045d2e2e939e4bf809332e5292522067b1b58bcc44d2e2fc5f9b42b6864f6369713d8da952611e6b9ec35d2e52cf452983131261f525284f6bf27a92a52b179860c5c8b8ea226756087579cb444cea878f328a75a5c94244fa0f69146875297113686d56ca5670b)
(k 7 11 0x4b916b10914b8b187c2c5f9665395a9bbcc5395a87899ab42b6670145b0c9e8fe1d61e23e022b59e22e8b13d3fc9c3e95b0f58b2c4f54e2fc4b93f3d08b99ac5971b23646cf3538f3596162cacb6784bb2c6190b5991765a4c85a360e6952051b79a9c599e61174ba0596cf9e94349445b0c99853d2e4a2ce4ef304bc5e668795393b2e021e625d3661a34205e623d8645d0f49d9626c52a0ecb8dcf562b5))))
(br 124
(br 103
(k 7 14 0x2e45d87d9e689a855e608f319679aec44536eb5ccf44d9732d2d41e689b066a3ce4e7d16a2a24dc4c8abed5e2273526dd60fe4dbad1e1f6af2a29abad72ad09b5789b2d54624aaf7d97644cad13747c9c8a1a289ca848fa9c4d472f14648a6b257580afafc965e8785fbae274516b3724e162bb3ae4ab979a34878468859ec952d8382d4b397a0e60a04245665aa3c1d6859eae626d3)
(br 93
(k 6 8 0xcb0cb429434f52a5d24653cfb92a3483a3e41d1f4d854a2ea3538f35fc6c2871749c88a0f1f42887b2c48963079689ec4496a7b0726a9ebcd1ab9)
(br 88
(k 7 13 0xb314687916c33ec99b2c22d3b599867d93365a3c3f9274cd1651cdc4cd9632cfb4514e6593556c6c1f56e5392d65ad422c468fa9b898a11f6364542066620e979fca39bcf5f626c92c6c46ae5e6af26e98a3e46ca9c448fa36633cc15e5fc8e8a9adb51a267354555a2e50f4cd152865cc7e5a2dc59b0487a2e89a3c8988f8bb2c87a2e0d63e88122cbb2f89d145199679983370b332cb742ae67aeb)
(br 83
(k 7 10 0x8aab45b88f1cc4cdf6659f5533d15b1b2ca2b6a22a31b2362ab50b911e8b26e261f4b92268b26de649451c545688aa051a3ccc12b553337d8a3152ad038d455a26f5146c5636af0f38d8899e64de368d8a84ce4b0743c459362947d658cb11ec19dc4e7ad3)
(k 7 12 0x9ec4cfb46c8d90e8bad45488d10eada8bac49df689839abc51a268f3a91f49493c452f43856a2265bae2e17e8d7984d97e8d089a6e811c6a2ad8d8c116efb32c3cd1a659f7450bf32d257d8c38fc6c3acfb5791b698d309560bec928955bbadae1753630c51a4a8dbad7e16e9512a3aaa4b565844539a5beca8c6c1d54254502eb56cdcff15)))))
(br 139
(br 86
(br 117
(k 6 9 0x27cb5113478af79a370b1728988fa268f598712a4b965bdc5c889a4ca8a8c51b2d02cf09327d022af1942d1e09e812168f11f40d2c3a90b429035d5192eb120e47a3609b40cbe6f15)
(br 87
(k 6 10 0x3dc94c0450d074091625280d0e96c3129598b7a0459d2cd63dd014590133d371322a23cb98089b29e29e268b94bcc4785ccd42d4f759ca6862cc8aa3c22ca336967292e5e70b137538a8cde2b1b)
(k 7 10 0xc321eb3102cb11345a7626294ace16204b965a8c8392e5999e0a74b99e710a38396632d9e819485c9b4b325c4b9532912e5999f4580830e028f1661fd86812631b8aad442d2659893618a2bdd9644c43cec2a666515eecb0c258a2b0b5189aa9d1542d162a47baccc3096a26b3abc2d1e4d4659470b45636c1)))
(br 70
(br 121
(k 6 11 0xa736b5c3594e47acc85a3614e9741c539ae4d94315408a735d1624ca7129378a32bc2d66af166578af858b38a847abc5492ad72cd62eb0bf14eb317e9594a364d49ea5572bb)
(br 141
(k 6 8 0x9b177071d6d7176bf0a3408a354a9c6b94e26cbf35c40952a7578c312661c1c2c546d7758a722abf1524ac1d773d)
(k 7 11 0x28ccf15209740d6d1551b0c67a2a8fa264d85ab3c54ac5ae3dd6645532eb07bace2645445abc458e65cbdd861ccb95d84d8af598a36bca4b90f72971f599ae8f75c4428d666184b90313578bf2552312a9aae5760a91cca8ad6521c53716a958aa4c618714f5ae4a95226a8523d66b112a4d53d5caedd707)))
(br 62
(br 158
(k 7 12 0x8596623d077588179abc6b9365984ba549392e8165ad41cd4e0931ce1645a9de675838a944a926b10e60e71b9aa9d9659b0420e79a565227c958daec42d66182d72cdd63aca1b050714f1b5d822d6a87821a668f27dd6b112e3ad1ef7236bb039ccd13608738390f59a9d96a9)
(k 7 9 0xeb304598b175977071622ccbf858955dbcc1630b60840ac56a12a735d887ac4bb262f754b2c3ae223ae362bc58bad017982fe16f31aeeb236bb202858bb42c9abadeeb360875cd446d770b40493898b061611ec1a18eb54bdd975d))
(br 150
(k 7 11 0xb109b67c4c3dd1f518cf4d8b16b966eb0eb6b83ad2ab12ed0b59b04599862c489abd362e5764a458a2a5da6dd70715e5aa2a2ccbf858d72cc3adae59a556225576f30a55f9625c867c2d6612a3694a8f5482a7197bacc7b99eb90712e51942ac5d617e8788f3ac2c4a87126685a55024553342d1eb114acf6085292a73085598994aae5762c487aec23d6223d9f2721eabc2c5d88f58aa56acb)
(br 158
(br 54
(k 7 11 0x30d0b32c32ca35c966eb11b0d64f9c4759fd4223c6b2cd722233746d4aaf24e14ef30a54799ecb858c329c619e6d73fad411ecb5290b49d4642d66538a71d6619fe5e1d73549c79c2c53c6d26c116661a162fc51986a78d849b0c51b5c88982b37584f91e4dd1b23ea287a4ca71d596a9)
(br 46
(k 6 9 0xc1196a314e65a2c35e162ed363ac47b2d1b4fa145185c9fd5e1153ae1667abd360f3539970b5aa047589741ceb5d861c54519e623d8665a5ceb5a8619fcbb49c8d88322dae39c2d8295)
(k 7 10 0x2ccc117e658cb2fe362cc75a1e454e24cb2d1ea92362e535598cb3ac5f9664dabc5790b59b05022ec61976bf0b175b5c8788f75acc51a1e1bc9f1628f75b2d5285107328e62ecd78d94e59837a15963acb30b152b2d1eb516a136bb1461aeeb47aa43fad622196a92d4bb4c87bacc59a36bb10243e222a50b58bad0a30c9d9cc3b93b398fea51ae61885acca7399d58295)))
(k 6 9 0xa5a1aa649d7254b2c6597242c65a22f759bac2e4eb888b97990b29e36af05f984519d61630d0b3ac0c68f3ab2dee217450a74acd602c1))))))
(br 154
(br 89
(br 148
(k 7 11 0x899ee91284578d38387ba051e10491a26a151a3419ea3468fb250fa4687ba3caf33cdb112029e867a8d1a3acfa444f336848c75c4d1a3ec941f627110a32fe161d74753e2633cbb91bcd5e34c51aec44d5e9f8b12ed7eeb83a1444c89a4ca58a189b3c89bdc48eaf015794f202af3dc2054641c308f3134db3da6ad)
(k 7 11 0x75c046598256bdc3ae023edee8f0609bc9f8594e29c758ad60c2d1f3b24a226af25ed34288092f40b4d5acf07ba02c10ea7b99e43d1380a14da3cd111ee80b04fa4e480bcd114683a9e70b1e687a27013dc44d5e69b3c25616678837b8b133c4399ef78991380a3d5b45080a7aaf4290b29c69b3cda404a7272cf34c48aec69a3c5d99e3cd07808eb58a151ab9))
(br 79
(br 103
(k 6 9 0x7dabcd317ea31461b5827320e6587d86189abcd356858ab58281056c2c42a4ecb608abc8cafaa713758a5226ad69a3c3ed5a3ec25d5b1375976b9)
(k 7 11 0x3ac5caec2e64689c043991ef710f968d312744d83013dcda162eb34cbb3e8fb34c731d68f1075d91375ae458c6cc75f06b608f7236b175842ac4538ad58b0596182f70ad60a9da61964f60f1b2e5773b1a60ad9987d2b636eb588d322683bae0234dee053ccc99947079ec6c46ae57687))
(br 86
(k 6 9 0x41d1311e56e3646d2344c89c1e52a714e3a8c13ac3d9834f32de62fcd394c2c41c51a26d33ad021e6af3ac83a26d347c04368877593b14e87a9887478899f7111874332e52f7)
(br 96
(k 6 12 0x39a54eaa323d965f83adae5fcdc8f808d330c75afccb7b91b539b4698b13dd7e031ced1e55d16b16591b5d891a26cb11e97a1ed33cd4e7d)
(k 7 10 0x4b442cf75f996539b4839e62533d659f411394a851a3ece4979011295faede61a62fdd7011d6b12ee0e42c5fac48397ebb8d858a032d2026d07f2fd763ad627d65a1447a361d65242cf729cda42cf74f4fa41c58b5c3da9c46c83ca4f646c45ca5d6bf20e75a3d1b11)))))
(br 89
(br 92
(k 6 11 0x49c2d52b294bc5d90b5792f28cb13ddd65296a41c51976994acb428e1642d5e27b0b75885a1485a8c75addee6d12e445ee4bd5e2c4955d897bdcb712f359112ddee58a15d68d)
(br 148
(k 7 13 0x91085abeb6850a34cac2950a3152eb4292742ca95acf4808b72222ddd6a942e7a6d15e25576758f3938f38587da171141c80bcd523ad6e7d0bb3ac5789921576bf3dcb109a2fd4332925404b2a3b8857a14b70a79c90a92a8d021ee75931205468316e51a9c28ec301548b52ecb70bb92a22a31d65a976994aa34254a3549011ee815a95b24a80c8cfb1465fc2d5ead)
(k 7 10 0x809eeeb11afb0cf368f73e8bb3dccf46c8c4c8919f58214f2388c2c47dd67d8cf3de4613d1d686c18592548de625ead41ca30a35393b588b10eaa385b043ed9e14ea385abc80a16eb0eb42d465689f608eb13f0b4c8a367bdea681)))
(br 148
(k 7 12 0x4dd7e28cd7216799d6bf4189944507538f3143919e683aec5f9aeeb17e53942fbb6a34838bb5f9ae5389329ca311b539ec5196b077d8a30e6a7146bf26e1617649a847520e4d9115f9ec5d9362848b5fa144d9ae0e6855fa8c1cc7d5f9aeb775cf4839e6204c35f8a5bcdaf2d15e5f94630dee17ef316a918837bb0caead)
(k 7 12 0x61b050742c23587113cc11b235f85dafca77d8f75649ec450b9b9cc7b8b13dca79187bab4c141d2f7d8f747d2375860a9cbf858b14045fc55e6810850ea83a8c991767d2b5362b49ea543e936b16b84ca8cf345407d428e2eb3998679ac49eaed7e0f711264304fb5d0ea1465fdc5598aab44ca220e69985cf54f1b))))))))))
(br 138
(br 99
(br 86
(br 97
(br 63
(k 6 7 0x4dc6c23e6623dd610e9b8dc7c11ef34be0227ef32a31788cac4d874cdc9a3dd064fcf7304a8c6d2afb)
(k 7 13 0x3694625e5145a5445e5e2dcd379a0479a262a65e75151308404d6899d244cfb51984439e6c18c88d9f63586b45c4c7d916e9116955b92b11e51c7c504ea4ac8b28c368c28f94c4da6890838f91f59822e968dca6262228dcc53914f89a6f297dbdc528a9946873cd8222c99a3cc22151a10647a156eb1))
(br 125
(br 121
(k 6 10 0x8f0dea3146478fe45a941fe4e1accf1fea254a1c3f9110cf1fca9b6907299f841c46664fd274ce82af)
(k 7 11 0x26c4a88594d17330f9929472a3378d91b2dc5b94c8696e31a3e7233d37130a926f117b857adc9b0af47ccdd216e892a260b3c949277cba52589a0c4ad2a21caf2c495bdc4db3dd21ee83031a3cb74488167c4e722bc8910e4ab3c43916b192acc9c885abc8715e8512550a22286a255276529175798457b051246c5508134b05622233710f390a99ccedeea3))
(br 90
(k 6 10 0x21d1f3344c1ee2280a26f308b8987f33c3fba488bdc67c4c74a26af47b4c1fda689a6c1ec877b8970f6af06b46a1d1221c69a559eb3)
(br 69
(br 137
(k 6 10 0x1d46b1392175192939a0d4c17cae544d6f927250879abcf7a8a0299885ce4448d685bce826d1a61d616c1080bce9e5053b15f292f6a63a5251d34f2cebd1d2a09831da4885d061a61)
(k 7 12 0x26eeb0e953cbe57bcc858f7758f717da64cc3a8d642cb71fcda3a50130bcc3a5ee3dd4ad395a3c859a69b21624e85ccdd6bf05fc9d177590f25e35c5c94a2ef795858cac2be569795c979ade622e5897c889829515e588af3ac9616b3))
(br 48
(k 7 11 0x2fc579ee83080a3d7e21ab13a4bf2831341bcc8b9258f97e7989ba4abf8590b1d28dccc57c9626a31255192e12e6b898286272525e898af74ccd062929ba0252627332bb2547b4c49de65251385854cac8f9eeeb42e2e11e5f2949592b9391a44da628e16af92acc6989bc2d4633e262cce928e2e9b)
(k 7 10 0x10b2cc4a946d31464d9f220c69a3ca326cea0d75d22679be54a851512a4f77590b51843aa447c2d6646ceb42d371704b24abf85850c95418988328313216bf798a0c4da60b749e9630676f30b635a4b130a98bcac9c8c12bc8979a2e92c2d666f))))))
(br 95
(br 121
(k 6 9 0x2271942c42d221857a5450b17a6146c943788d2f4c33317a5442ed6d1b2bebb46843aed5256e171723699a1a1ed7a4cc33a361ed5f2927f3117527f25b6d451afb)
(k 7 11 0x1113a422d822f64b1313388bac428a38b8a33a86122ea3468a35e8999d6230b1493d9768993311b25137968858e88546a1b174983a97b330911851a5ec944dcd62ec23ae686a4e4e56d5e2ed371751c6c89966518a35e91328e3609f9ed664fd461174999a36224743996651a35d2fb))
(br 89
(br 70
(br 136
(k 5 8 0x10bb3849bce9e8b12a79ad43ce56c327e7bbec958f7af85d3a48f256a211ea4caedb17)
(br 116
(k 6 10 0x4ee1e53c57aa35b97bcc679ee2730d475264765b2b0c224c49d3d1655c23e534f15f472a32f6196b1308b2a35b7995f095bed4657171395796245d9e45deefb)
(k 7 10 0x45c4a586b710689a147b845c4cf73a844deefb51ce48c8fb9492925f7da88fb45d0d9887dcec96be5292e85465e96be42f90689ca49690731428a34bc3ed5e45a5b139cbcc4a9462ec6b50851a327ca84c221c6b2dc57a5aa34888516e51cfc5196e8b4b56325)))
(br 134
(k 5 6 0xa0c4c3aadc245473908b988ba21654a9672f31174896ae9)
(br 142
(k 5 9 0x4044ae528b99e850fb51ce47d90b3ed9f110f78b96a2dc49c5d2ac113669848a6cb734d2ae9)
(br 150
(k 7 14 0xb1122af0a32c64a53de67482a5e6609d35b13685c94a7171522bd126f1828b18258b0c2e90a34c4390b3aa2c89b0d176092b0eac30b760a248596e8c9749889fade8260d3de64a53b12989b0c4dc5dd220469a16c11026092245216698b72930b13522752025882dd0b79d05225d92a549c8919288f22c85116912a5e6a50ba42c80aa5e67490b34d82b5)
(k 5 9 0x1748512a25f194c5014292f2ebcc6987dcfe1652e4e9792f25657111e69d9f62849345e56e9)))))
(br 77
(br 116
(k 5 7 0xbb30c619f689c74459867d9133ed6e951f661a348686124d1ab5)
(k 7 11 0x5a97b530bd5ab4c222b52de56c3038ad5a610aa52d5865d0c334d6a0e2b50715a98646a163688a1c3ee3a30e2210d5aa4c7db0d6e9515e8e8b516a57857a457b25478184d68d089404d6b523e7da1a95075929f65a87da2425eaf449acc2bd5bc4c4750d2f52f8983a99e89a443e4c28d22644d0b30af64a8b88fc6c80c4d8611f5b88d57a249faedf6a3))
(br 80
(br 125
(k 7 11 0x12af30a92dd2b1116ee922645d4652874aeccf1fd2b1d17579a730d04591f113a4e62bc7bc44e92dd0615ee92dc8da3d8652d4f2a5312273927e8bafb517986b272752229caec9cab2f90af9c8c28951a3423d16899462dcc128e4a22c8328de6bd)
(br 137
(k 6 9 0x3a44986b518c3250853cce958a2c948a995b0c9499e7cc74a082a51b391a6e961c34609256988d9bd251ad4628c1b632858d6f315335b0516bd)
(k 7 11 0xeb1827496e2343a53946c3433e5ebd79cac99a2e18233d7a57a8e1646cf77588d9843057a8b69886c6d863dcc10e6235061b526eb06d8d95e2f516f30c22f516d310d5b9114750d698749b48546b0e568f24a14d7623dd6272bd495a62150d1a65b9b45190634d1b47a35871f)))
(k 7 10 0x799867dac446cf358828cd38d9855e2c4af7d830abcb161a341fcb10a4a26af46a4de62dca89138d95e58a358644449a7da6b508691ab19584596af334c51962c34785aaecd308d58946c38f861adcb508d45845adc8d61ac6260b15aa345bc75f695))))))
(br 134
(br 105
(br 160
(k 7 10 0x16e2f54621cbd5a9c45a88b3c83a9b44594e7951829d033b0fe56e1e22c93519d4bd30ab437856a8cb5a5c1c254b5388a72d295085cfe0e29ea7918c326c53cee3ea31162d4a722d461065ed4e8122cc32f56bcc5283fa1e5194d5a12f569fc44d5b0f13b2968998c459d55a2b4712857aa3308792249ba2653a044094a5e9c56b39)
(br 152
(k 7 11 0x1473b42c1b4ba62cbc4bd5aa7bcc252439265e2574f43d2f798a51e6c519e8592f79840a8c79c3e7641e52ad3c90732c9510e8d046c3e7694ab41b69e9794687bcd52a7051924ad979e62dc53a8c94ab4f354b0c4be368388d95997a355a1473b19687a5e85d6672b5)
(k 6 10 0xe9186ad1461fc15f4f30e72a35698420e6b96646d4ea39cad426dd2798f346529097a775936a52e94e54e3e436ba454ce4839e6749072731351ca586a1)))
(br 93
(br 116
(k 6 10 0x29f0b5997e8b23e91a52a730cb1057acccb2fd4f4593b293234a54e9116e1969385a4e41c4a8e29b32d62b5)
(br 156
(k 6 9 0x4ec4c9470b27685ad4628b528c6594e7f85d644c97a1966d528a35ad04359363cd665390f6589b282cb3eca7518a71fecb7ba447981ccc3539f6b77b91f14e619f73f2768fbdc8fc6d46a1)
(br 121
(k 7 11 0x2567f2910b2dd2a1f661a54cb29d1746cc44b5222844aa465208b29d230b989749492210b5994e5197e91a08b70951fe167909b29e1e3f97ea914e5fa46629914e087cc54e795e8a727efb2d5174a84ed4b87b2ca5a7efb458b11366594e7dcc55271)
(k 7 12 0x8bcc4b10f2235525889da9c98c5d23752322fe820f254a333b98a649896a4c62e48c85cb517a09c42e8fb3886d28c4ca46323ec48a7ea732c8b94645c4da8d32bf98c6c1673b6296353ca5a7efb2c6a5a9cb50a30e695276a4a8e7fb184d9fd659fa969985838cfc9fcad3b29e3ec712667f0b94855ce255c1fd473f25b4b4cc2e8307))))
(br 123
(k 7 11 0x11930c2dd86859f625685accc316efb5485bc4c2b4a737c2c94a76fb51ce44988f3ec47ea645a2ea72768bafd4645d871b22e5a91716e94c4c2d51e4a626204b1538a4a52915fc2d4644c28d4229729489630b598b746d86e924e858e2a086f48841a94ad25eb35885996e4be4e85cc462a174129252562e95a82572f42d32948468db591c54917e47d4e2e20c629cca39dcc552cb)
(k 6 8 0x56ce5073a495b0c525d29c8c515e29d16b7a0c4c162e97ca7222c44d16c50b330845adce29ba0bcc4ed2b398a0c8d3b4acfe4c5413c8a3ce474ac455e2e9dcc42c4e22c53d62d0516cb))))
(br 94
(br 96
(br 127
(k 7 10 0x1132271b1f63ec7bd4d4ebb07f22d4254d1e11697985aed327693a461fda6898a934df21528f27c7ba9c9ba7297a4a52d2f989fea6cb12f878d308769c4c5b9a653cbc29e72f7b785d9168796b3b80acc34c8b359f6116489ad4234d1e0ec22e7701598458ff1d0d63fc8d3b1763fbe4478f737898ad42c8df253fd4d9646421e336f2330106947aa54ea3)
(br 141
(k 6 10 0x3ecd307f699073ed76a1146264b569a3c2bde669b5c89a9625e8b7988c9247f5d843cfd1f2dc85a32af51a9c7c93135ca3232a79793e5bd2b2fe292f744ede97d4c28cfef915285c5d1ecb)
(br 71
(k 7 10 0x1967f1967d946a719669a3ecf093946cb3f8fb0d2a3538a334c38b2d9e4521642d661bc8b698a76588b2bca37d90b8b9d4579ee49cf765845ccc7f196b56991342cfb057388d22cb2c659f6f92171751cdc4cd5e7b845d9e53c2d460ea7bc647badc52ceb0b59899cac992d485a1e92a5e8b698a942c29d528c85985a8c89a97270fe35a16d311997bdd9753)
(k 7 9 0x418992c94242d2ab32167d8a91c49579a9c538f3358a32c8a33887f21693b3d2f4ab2c7d83f99ea365cdc1f6af519ae2335342c45946fb15a4abcd4e2bc4abdca70a7438a72f8d33787dc650b57d4d6681))))
(br 105
(br 90
(k 6 9 0x9ca568f07f21d324a8711ad46153a09c42f913314051ecb067cc5323fc4ca048f838819c8449ff0192acc4a889308ff4a48383fd4dff312a741388a9bfcf326e7fc96029b)
(br 76
(k 7 10 0x107136314ab3911b41d259491b136ff26e739ca848391e598a51cc87658b30ff5db2c3ad66c53c820ccb4b91e41d0ec554cc49b9294de7e1ef3707f30c94cb0cb43936579d632c9b3acff07a9d0483857937079b8a489ba9c1dff01)
(k 7 12 0x35c4b946a10ff4b93e1ad46ad32c2b4a38399680897a0f2913626d46811533ca3e826f15e599461664f94731378871fe9f2841ac873fa6c28636136a1277017fa8cc32528214acb28c519bc9b2e84da8ce2262a09bc9b5692f3dc7f91f1326c6b95ab70a9388c2cb09b3088f38942a39c9290a34dbfc4787fb2c8f379e64a32de68b)))
(br 93
(k 7 11 0x14e4d9c47ba8426ce248943250d629c957dbcc359222630f33ce2cb07da8e4a1c4913dc2d4e248b3d9627e9b83ca48f8b528df627ea726c2be9fa9df6659ce623ec9b32d2213efb11751c1d1f092518e6a750c6c47e3629c29d4339203255188da9c24b538dc7c51a4afb5b9292663ed0b51cc5010a95192280d260e29cb53ec54a4446d3b5189ca4f4b0a99ec6ea731071265259dc0596ff)
(br 117
(br 141
(k 6 9 0x2d437bec97a6c628a31c489a447da0536af0b79ea5ed72a2988a928cfe4fb2c928a39884daa4a32a64fa443598a4da2e92495f2bf)
(br 64
(k 7 10 0x18ab315ead06795f258ba8c95adc629365f8c559bcc5f96e18c832269b5791751cdc24b175187dcad6e2fc4bacca32be0f2915e15e9b2fc62ace5e27297abd5a136af8385997e8b06b57a6d6e41c22d9e1ad5e9b07992afc8592f7bacd4753)
(k 6 10 0x59cbc22c3ed229b89966b71f64962e599255fa8c5196a54b2c5b9362456651c1c598859eeb32fd464dc598a16b97f255b9e618a7919e4bd8a8b2529bd449bbdd9673)))
(k 7 9 0x2cc598a798b2c49c79c2d668108b9c596104659c54e2cea68f13642d6665bfc5f95e2032b4e5660b3116a1898a72ce173923e509f68bc6d460e28b4047da441b54e1fd2254e028f0ff23e2659ad49ba369c92946e2e1bc5920248a3cb3a9a8d96f7)))))
(br 124
(br 141
(br 86
(k 7 9 0x2fca32bc3f97e3ed175794c4bd964dcfb2a3135793b4dcc52c57e8b11f32e22b526e659494dd1e4dd7ec3196618aca9c6195f199996a2fc2a9e60e2a743955545493ac641a54ea9518fb17ea323e7491e11e4ad45f6c30fba8b2cfec1)
(br 142
(k 6 9 0x3acbb16a27d4ed30d32d50225582c311e5a860a3c9b618c32edf62ec3a51a4ab4c9b5398c142a76997629d833b146619963eccb2fd765247dd458317)
(k 7 12 0xfb0d33a66e8f176bf222748204a174cdda6a727697a6ecb13fa98d31f6bb1463a5a6a7af9530a732cc651a66bb16a2a54ed3438a8cbde64dccb0cb95a4abb8ba3430c3056ad34785aabc5a9875f45c69cdd1f4d8c322cb1122bb12ac15f91730c74ad45f9769105926e8f75ac438851ba52a2947547b05972d)))
(br 127
(k 7 11 0x276b3276cb14110f5197a731313b59996272fb8e89d916b311345b0c3f93951bec4ed161fc8751b2d5ac1053ce525918c529e662669fa8c46c949e8a399c45f60859e8ea43c8c0b3a7a2cb596a4b3b65aec6083fcdc61a26a12cc99b5d462d48b1d460cee5e404a116a528c14acb480a364a35c4dd2e220fe5d8a3294d68b0a35292a46c941fe7643ad596d3)
(br 155
(k 7 11 0x47445ab423d5e29c6b51857c4d16c31522a546cb0a52545d3f946255114e63a2bca3272749fd5afb1410715054622cb51474156c5e5e28ccb30c31adc116a15698657d02af16acf9c8b516980a8c9797e8b0c68b91940abe4aeb0618c3888c12be4b3d4bc5b9865a94ee9919410a146a3a2d59f390ce8eba626d3)
(br 162
(k 7 10 0x2849518a5b8a1578a15d8a169a1424e699cd2ac11e6978579a68f888fb7485ba84a9142bb11e6594ed39e9b43cd1e15140bcd11598c523d9617f111672517ef30cf2fe2e87b2c445466587179bed7644c8ba5ecb2668bbcd3926632e2e7dc444595f25758cf1c4a14e46594ef31432519653c45a68d)
(k 7 12 0x56acc579361bcaf5997e3ed134942ccbf458b35acbd5a5bbac29e5e4bd6e74b4c2bcb5598b316e69cf52a2cc548fb3fb0c4ed272a626a356b0426d134ad6661861c3c55d0f2d6564ad8665cb45a8b11d566619f6ad608cb1361e48b549114955f3d1665f9972d24a2a2b535a34549255792b618bf4bd13458fb1262bcd72b1271312fa8b3d6aad7590f53c43b2c3a65a1870f9ecada68f)))))
(br 139
(br 141
(br 93
(k 7 11 0x13d0a927d366292afb1424d85aa6d3e126509fc9f4ac1c0fe95609e62a546858996292b0a354a346187f51c76bea732c4d8911426d468996288ea44a31b42c6fb469cd3e32c7111b1111a474e24cd5365cc55221c28ea69b20e7312239a84494e654ea293bed2abf)
(br 117
(k 6 9 0x314479f7110ad2bdf6234c547b0c9793e16349578ad26eaf2924f952b11527f51b5c4bd6a5684da3d626282a2935a88d58a3d2a1ee629628f5493ecb)
(k 7 11 0x1033d518812a586a72929e9314f586fb13d4983f916a96193b2a73d52546bf051a3cbf9398a24cc311e5fa8d2a0914582bcc546bf1264f54951a3d52cb05692abf498a505945902ad1ae9551840ab42b51d7da558608eafd26fb0955f87f6ba8c24ca34a93ecb93827cf715ae95fa4c56d7ea30a31cd1d4793ecb85853b0ca314a428eacb1972d186658a551c74519967b851b5c3ab2c8f88ab552c1)))
(br 148
(k 7 11 0x1670b0a93a5672b14615251a3622fb08d2af0b5992b2af0b4a9114bd52cb057cacfb28c3ed46bf8884291a4748d26d2acf12a54afd960b3a797e8d7983685fa0d1aa913642d33969331667d9433f46a560ebb059a04958392f25f078e87d8f765d1479a2265a4b4b15197cdd1aeb)
(br 155
(k 6 8 0xaf56bec0ad88a8df6222a365aa4458e95788eba5470b2822d4ad28ea257a5e08f62952c32be0eeb)
(br 162
(k 7 11 0xcb3cc2cc4d966cb5ac040fe859cd2ac1045966b54d98a26d2b110b37585d18a54bacbb25ef765859bac5faede61d6b33eccb1967b9d68f889b4619d64c498aeceb12f98bdd960b34aaeceb928b32ed01798b32fc2fa1e5fb2c52cbf5d9eefb0fb7b87bacc54aa27bb2dd68f88a34167412bdd67b88597582186c115e7ba341fd164d94123f11759117b9751ead)
(k 7 10 0x216b311195b0c18ae995931858e97d898a5e234914aad444662a965bdc4ce16196a554a5a3ed272a422c952ce830b56b042b64a167250b5a898a3dd52cb98846b0cb30b546952cb88bac30d1e4bd6630ca4898c2d46e97b82bdf62344796751c2d672527aa088f6195f07758a930cfb15e599461123aace5a2ccbb0b1f685ab58281)))))
(br 149
(br 84
(br 86
(k 7 12 0x91a1c43caf9cc4cf30eb34ecb2f0d32be2697cdcaba0e186eb34e5f530fb2cd821e48b266af758a714e9514f1369a3c898c3514b597ca42d5a6438d3305114a869d765e314a789c6c9784ca77394bd1e34ccb9b87f0b569cbccb9485794e9332e36f7)
(br 70
(k 7 11 0x46c3ed6e30cd32ee0e799972919619683d4c7b9632959942850cb478873cd534a56644d2f4dc7bca53d538f34f543390f75396612a7bb2c8d9a646c8da45eea7988659e68f80a64538d3264f3478a12cca723d0e5889486591f3d8dbac3ed1f8daed2b11)
(k 7 11 0x32c6988f7bcdd1b0eb59895132b516665a951e40469c466e0994a8619a69b29c8f43c46373d1537b931979e64be3621d2f25e4ac6e221eecb4dd1b968978d38387ba3d97530f79ccdd1b26e14e878dc467a6d20e0fe9534e2212afb12b110cb29dee25622998d85a9077d9c47b9f6990967b91b7da16531d)))
(br 74
(br 105
(k 7 11 0x23d5ae92632f0a3c04c1538566028f56bcc6099614e4c96b2f1d69993d5ac1d02544429075acc5010da5a99f4718274cb51f5312341e02102ad2dcb574cdc15f98a663b1b16a204a1b68285327496a8d20ecf8e861a3c5aa055b29)
(br 93
(k 5 8 0xc132ce907f33e4a8887f33e0e1f6e91f7078eca449cb72353d8881cd4e618c34dd7e3b1b)
(k 7 11 0x46d3316623d6ec316611f11494fb5ba44979d21867311e8ba99254dc619122349b49893679e44d96e878b14788d67a2c4d96e27b1149888a35631b7587592949adcb311b98a52cb7bad43987f1868f568f71fc19e8b1fe5a30d5a8f21632cb3969cea61cc445f644596619fc49d966196e8b9b893a32cb11d3fb0c1fd8679ade36c1)))
(br 89
(br 148
(k 6 9 0x21440ab4b51268eaec4695a0a7a7cbcda49440cbd6ad32be495022aea39eeaf57c92cbeda4be3aeb)
(k 7 10 0x4bdeeb521e5a8879d55ac10f74061e3052d1ef015ab4c579eeeb1d29795710b96c3c87ab5822029929da62170f34c7bcc497c056a15a4955d4ccbdd68104050285202b5ac8b726480ad4979e6565d35d36879a4c979e692c0430c99978af7988192bad1a4c4b130436c04315d67b893608e94bda65650157a055b45))
(k 7 12 0x23c265363acd347ad474b149e96a5398a658bb2d5d26d0d32656e65a3442cfb578af2ddd63a5a63ac7b9d2d347ab46089b315d22346d5b86595ac10cf5abac2958212662ba56a3dd5ad3478b515ac115aeb27a7b9d2d340d4c24cb124e57ba5f665874bedee3dce969cdc34cc10bb39936759a7314c811eb569ba42d52675cf6231b))))
(br 89
(br 159
(k 7 11 0x42c859f6f71f6122519d49ea6616c114f5182be161be9ea374a5e83b4cac8f33a4da4951a42c7da16c11f6f724697b4d5a222444da46c8c7496788c2c88a4afb39d148588528df642cfb8384e511a7c2c8894656bedee48c88c2d0769ca45195b979192832f4e46086b698a35dc96464b43dc2a5466fa7ce453ca754c4425532538955ac1e163044f577070438dea95da8df6ff)
(br 127
(k 6 9 0x1330b21616e9929d1354b2c445074c89ca4b3b518591bc46ac596bb13226672266220ad519864ad32262661621e91a4e998e93b22c858de459259da8d5ac1)
(k 7 11 0x879d669a473d22626ccb30e46494608f798a64cf85cb4264cf858cf42e76ad0eb0c1879ee69c8e7a44c699ee67c8c929254c99f0b9691341c4955e2bd322d59f0b1d29289b9cc8c93a1f3b56a04496169d8ad59492cec56c464e0d32a6226d040c3e72928a92fe228d182304d33dd02ad91d144c9d288879a0e9918644c915aba65a27707122e98e8abc4c5ac2c30a2240b4d5b29)))
(br 125
(k 6 10 0x1073048d88db05471125227a51c45077f9112153d8d894c45ee6d20e79a2244488a8d4e20e8da229ca8d42445ee8d0c34a97e46cff519eead)
(br 86
(k 6 8 0x35c6ba9c5fc2c8da52f30ff1ae2554f1b609eec316a28cf74189528d366b89da8c4dc1d2f25e83ca44ec7551c6d4ed3)
(br 70
(k 6 8 0xc30bb61c1c24da6d7111252f32b71b5dafc5da222ecc312ad35b93121669c446992346d5b61ce54630c21c8db0e62bb08798b4d32a7)
(k 7 12 0x61b5c7997661afc5a9869b09b699764c6160995aa6cbf2625a9313aa9e373d22269851cc6164cc628d314f0b98a65fe16a6292a51a6c4aa9cd71335dafe364bd1b41e531d0839e6c3418c36b846d32bb5f8f728cc30ff47e22839114f51d8daec4a60e1c4998d88788b4d4e6d)))))))))))
(br 96
(br 141
(br 94
(br 93
(k 6 11 0x3ec74947253bc839f64c439cf5de950ef4b90e54917518874f47dba53ecb0e65450e0738587d9b50fa8cc69610e39cc67a26b197b839c2c9f8870da89a9c65357487311f54a1d46a7)
(k 7 11 0x13e4bb4c23da61ac92a3d463bc758f34589f69b5c16aef4b8b54793ecb9e84b93ecb74c2c3ec8ca3d4622e970fb8ca3d96f716e4be3215e8b79825ccc1af0f9994c54c4c879ee631197d9fe859cd9620f3547c5ba3241c544c7139adbc1866a5ba335913b3fe623ece643aa49a854b2cfba893185c5d46a7))
(br 86
(br 123
(k 5 7 0xcb30c9f08765cac23e667d8a93ed4621d86c717e2fc49e62fb5198612e49cc59717)
(k 7 11 0xef074cd5f277ce44a9de9726a4d6a24468a0af8cbed11ae9178eaa41fd864f88b1163fb2c458853fb0df23cc18d1ec3638ef1113f9df5d18622c7f658cb4f8ef30d8e8525e66b11a634c889fd86272c322234e569aa9d5224ca3276d34f8a310e478a9538f321cfec37c84454ed37783a90ea330d8f1f097659a631d462fc518a35fb1cef3a8c72223dbbde617e8b28ca73a62f0b))
(br 142
(k 7 11 0x89be4adcfc89a7d2b1524f9352246193153a564adf7514aaec538a74f8fb63bdc7b97634c5da554e3dcbb29d526389f17ebb7ccec5f87d538a934cbb3de5699061a56a213ecb2a2a707f21495a8afd76042d4552cb2a2fb7b8cb286bb176659cc5fa4c2557e2259653a8c5f94665ba61717)
(br 150
(k 7 12 0x2d4bf0ef31d6e4f9468908fbe444d1f47a0e95618a32a461a55ae5f8ff27c4ae66a9153172a623e66f965ac45648bcf5de41d0f1d2ff65854c5cef22e4abe44a9deff5faec1cd7627cf334dae27aef08f51c5d961e6ef13e65c5d7f0b)
(br 158
(br 136
(k 7 12 0x1b54f35075d44fe1e75d5b8a7135ae8bb1aec33aea27f8ba545393534d0e4c87f8ba7c11f3f8e75d4a90a2848ba3c4fe9621d179aa3ea7368a717e53d1429c971ae525335fa2cea4c8d729d0f5d1865397612e47d7597173eaa46983f916b1658bf13239a55762ae8b0e6bb0a93eb4d4eef)
(k 7 13 0x4f94e27e171714eef0a78586b996c3083a1e9f36a9e6a34c83cd6561a6a72ec5dc1c399962dcbf29de70b77851a16d7071255262169551afc4a9522544793e8398cef11e23cfaa9588e985b2c7d89f2a43287327a557e0fa38afd962943f92e7d1cddebb1074a8da0f330d766d9a845aec7385839aedde1b41cd76659867d54a9e2f31))
(br 62
(k 7 10 0x1f35f0a77c98ef38cbec5f9d22a45fb1c17f335dbbe6247cbb3de32ff1d21965fc5c5fb1c298e625d9679bbe621de991def38cc2c23e5fa9cb17c843cbc5d88b53afcf714e65ac5522eca72dc858bf5d9ee7511657cf347d33958f78bac52a34c4c94b79c2ddf11)
(k 6 10 0xa77b8a72ec63bddfe2a4c712a659e61d57eef0cb748755f8cb51c5e173114e1de991def38589318cc73e44a9f27514ef37dc6477879bbe164acef538a78f8a324c3be3ea79788ba9c8bb2def11)))))))
(br 123
(br 99
(br 142
(k 6 11 0x1374797e49c2c20c95a6e8f2fe6624e26eb09f17a27313101aecad9e8f5688f20c499f542d3226c323e75849caceb42e2eb311199aa24dc41b3d3b52672fb)
(k 7 11 0xd3166eb0eafb8fc447d8eb3ee2280c5c75a1642ceb8b867a545796651a25f719049c2d018b92b3ac67c2c8bbee327d0eb30e3e8992b8b8599870f10b599871798841bacd31a6b508375c5cc327298bee223ec3ad86870d33ae6620df6cf0875988f3ed4622695bacfb41c5e32ad1a60fad33ee32bd))
(br 127
(k 6 10 0x30cbb14e474539328eaa5972b23224f0b88891a162646d95c6449e17113e8d32d4c356842e7e95a663ab30992725d99642d46a78c8a734c85a56b316653a56bb0b34c94e95b2e3abd)
(br 71
(br 94
(k 6 10 0x659670b44c65cdc4ac3a8a354d4f0b5992b42da624f457d917112991bc519f64cc379b6a6a765c644ad6644d2b698348fb1d45c8cd4d9701)
(br 139
(k 7 11 0x16654e330b23288bec44566eb2a631952cb0837d9d60c72b3eceb42d6616a9a98c98aa5967d054cad66858a329d117d8b3759270a7206c30b4d4888a798aa5973d0fb3acb0c2e623ae323ae6a445193ac75a169324ea3216b3a2ab412aa32ce167d8cf2a2b37590112a54cf42d50a4ad45971d)
(k 7 13 0x34ceb03fc74facb0cf85830afdd644da623e89ced4e9f10f40419ed332cfb8c8cf85d74da2335d10f65aa4fa05b9d99ed35684fb3e3b2b14e5a8b52bd3248c85cac88a63532323acfb54e2217c959d6175d3689915388875a66175d3e8fb568952d63ab3)))
(br 64
(k 7 10 0x1230b59393d4cacc33e8b2b15a4ad4e65853cf5670f0518e6b3859d614f5d15a538a73ad15f60a728e175d0da2c4fa24ca356d1597170bf1d6b30734abecfa1f6b34acaf99f352667594624ca3a2c5d5a29c53becd30973e9327d8730e64bd154eb30cf1bd4614639d4d4ecb5ec64146bd85a731d)
(k 7 10 0x69a7c8ca16187119e8ae906a73eaa451996bd080c5d114a895a5448e2227a9985acc50895c052a9ec5cda0cb5889ab2d4f170b734e2227a998590118e2eb33e8a7122fb5e8a72167da7c1f632888a742ceb3eccb8eaa47d94e65af66e73)))))
(br 117
(br 99
(br 128
(k 6 10 0x11d0cf2f63b3723b2b25e929871f44c93869c2e6e4bd1d24f119593320c47b4c43b0e3e23c9f2d626ad2569398692843a5493a4d6ab308b27c733ce6610e3aab64abf)
(k 7 11 0x23296c4c95a4e1fc9f2fc31a3e671122e2728923a93898954743a8b530d0e28aaea0cc358ab6231f0fb8b825e8334e5634e3e7dab6222f44d50a938fb9c88f69ab626cf067a3ea1a54b147850a2c930504ead356a3e2624c47d261d51f13126444ea950fa23d1f96ac56624a22e22753cd7f0b))
(br 71
(br 103
(k 6 7 0x2b485a4e8b10a939274fcac28e162c455d5aa38c87d2b6231714622f2d1f5625a9392263ea2e5ac9d5af9)
(k 7 11 0x1131870f0d732e631728b112263ecf98c87c9f4ad8887f35c222a99ea5acb8bccc0ff170fef96197e59c7c2fe762c49915d4969215b4157456c96a6755991335ca585192a3e95b25a98b112a89c66aeb38bc2c8ca3a859276980d66d4f89f56ccc2fe1626ebf938bf2ce3f5d21e8fb0e6a30c49d0f498fe99d4c978fa4ed5b45959331625fc9d1f0af9996a6b12d87a3ec314b17f279296a61ab5f301))
(br 155
(k 6 8 0xd722ec32fc8c8d732e2eb10f989835d5e51c662ecf17e106af28e2e11341abc33d42a35ec2c54828d52d723ebfae97a30c519525eb5c54afce701)
(k 7 10 0x4044a854b2cb3368bf2ccfb1109eaed66146cf65c5c50e7f0b26a8b9a6598569970f0fa56c4d6217aa32fc92a267d89f24ca38bab59e19f13152bf0932544192aa33a94158ace1643d134642a67b17162568d70ad8cbee2e146d78784d55a931965fa8e26cf0af839172f5ae5f9314948ca4b3b25a9909ea7e6296c5c2f95ebd59c2ea681))))
(br 135
(br 99
(k 6 9 0xe995b4c5191630c9322d4216c80a2d5b131164ad86405a6286a385a3c618d380a161e68b58bbc969161863dab52d4763e16a92a2f2b8083dab51d14b3aa54a312e458ce3792596ac616b3)
(br 127
(k 7 10 0x8b658b332e5ab104b9532b619a6256c32572524aa7598a713e538ff2b0a396be492af597010a313f2b658a308b5e88b494eae925ab159c2c3a4a35e8b128c2f616e95989da46bd25af906f59cad96bb)
(br 71
(br 162
(k 7 11 0x1970142c4ed0b2f90e1ec8b32d0b3acf41dea761822d52a7698779a6a72c50142d662cc54c0469a9c2cc9e548ef3e49da2ea99eac5967d1012569dac56645c2c516ef25e8bcad864eda63bd3b45e16ad146254e934ccb28cea0979593185acc9eb2d4ebd)
(k 6 12 0x126a381df4b91a573d53895a4cef51e028facc8f8a724c5396e5640516d307f1b4f9215399e939968a5c0516c312d8b83aa54e92f5a62b53d2f43aa543e9179695ab117ae9598bd22e5eab5470b))
(k 7 11 0xef0cf899dead2562549e92a7494675858549f485ab562b309f1a6b39e94613f2d1f445d265193ead588b52f4ad1f59ecb09ca2c3dc7ce9153315688b1d2cb2cc99a168fa8d7a1f47792f958cb42cf38bcc67aa70a742d460bead35c9ea9da623ead116d729d861173d29c92c7c22f2d0758b9325ec94ce22cbe133251472d37c2d6753))))
(br 150
(k 7 10 0x19e5dc1c63847a7cef04bab4fa5ab1d9f1310e41d1f4a9234ec658f9a5a76ff23ec751861cd4ff31e27012265481d4cf47cad2a224399137fa641bd0224e59ea69528d1e28d137f9d56623c23cea67c4c44d253aacd8f0b)
(k 7 13 0x2bb1124c7795a23c7c9de7b89b3cbb12a6b9250ea955983aacd46167451af379e8bd08b3ab1c63c4431d7a1f59f358991d19e9f0eab374c2c65865aa4b311f59b1cb528c254a34791f63ab46b91e8faf4479fe63c76961669b89f2cc33cf32b47c2e7a5143e51f3d4d62701))))))
(br 90
(br 123
(br 136
(br 134
(k 6 8 0x19647c9c938b33ed1232d0b1871b62cc444ccb938a708f4aacccba5ca429ccb8da3e196a9132b734e5e216b3162cb93d742663e97a2e67a4e47c59b14b126244d2e59c5d1b45)
(br 99
(k 6 8 0x8f14994a62b32624fe524a48733ea23ac3fb0c47b4c6991ab3a2ab42cccfa4c741a6eb8f845ccdf634ca94bd675d)
(k 7 11 0xfb1fea708d4f52a42dfe2a33d2171d08769d7572216469a6a895c54552ae95d1d7619386333c9eaba8e94497b4e968f24e9ea3aaeae692b311332d2e75842ae48f59827b2cb32e451a3d5a2ae9508f5994e8d1666591e17247a34dac50bb3acb332d7232cb333c5992a32d52eb47d467a172fb16607d4798d97271963ac368facb47aa6bb17)))
(br 116
(k 7 9 0x46c65bfc4adfe85acc2ce1ec72ba5759632e3663c5c8985455e48ace1625e2f290d331ccb14191862d0656b3878479fe94acc59b1e2618ec308f89a56b316649d2acb8bcb44a52230cbb32d6232c89996b742c528b330b4e830d)
(br 101
(br 134
(k 7 12 0x50c97927b0acc93b3c5da1669897b1561598b712d4bd32c505f2965a714bd04b088dd7d0b49d3211a2a43eadcd3b09246190e134be990518c74334cde42c8bd0cd330c86719ea5250c54b4c4891a5688717d32b330d8a079478cf3b9245195221c8f529c56331)
(br 139
(k 7 12 0x314b0c746794533d6947840a35722e63b0105f05f54a9c920a93155a22ca329cbb5d4b42f8970be8598b5d53c6c49d438096229c61a5d8b454088510aaed0c31966c528a246370b2c2a9c9cb086d1f6ba96a3aa947cc4256862b53d47662085a2a3d2f5988f4bdd62c3271470b11a4f5024a8bb25ca35ed0d9f29)
(k 6 8 0x516531319f0b25f0f23a16167c4d0b0eb33e2685d4e52bd23a2af131670b948a08cf97a370f1522a68659bfe6223ca29ff0f476032b)))
(k 7 12 0x10d16618eeb21a8bbecc30214b663cae2e85ace6219efb28c2db17435f6c32264365685ace52ad08fbac099a2cae3eb3808478c769cac809a6405d619e4ccc656b387880ab4c3166eb18649c53aa56630c93952b328e52fb8b9312b4c30a95396e2573156b4c30cb324ea398bee1b2f23e899f6538fb18e8f14622ea35da9e631b))))
(br 117
(br 128
(br 99
(k 6 8 0x4744a9635d95c4427f294d91125af359c2c12b5d88867a5454622874bd5b1f067d155a8e92f3ce5b13)
(br 124
(k 6 9 0x15a658cf32cb397a3f2d2664be6f1d12d8fc944bd965982a5973315156abb5324e89d151e2357311)
(k 7 12 0x10723a94a6c94b5c889022172d18a49cbc15b1349a172747889a0e3165f2d94911079c7e8a8113247de6838a94452551ca48f92d83a2217479a364a4465eb99facc56a8a5c90f1273ca3c928f39ea5ab94a49da5e3cd2f8f92f15e47bce274559887cf5114dd2922745549454a44cae48f0e64b952c306b4a52e45adc47e5241d72bb17645b3c4a60e79b4d2b2b16651891a168f8e692a6e6e28ccb41e52bd)))
(br 136
(k 7 12 0xf9252b31f210e4bab495a8887256bac725263c2c4fd2a2a67a31c7993f94ace1634c0f3514788d5cacc5151a8eb1e3e930b387894ace7e2ccb91730f12a575731fa58599cc8f9174f92b42c95a3566b99eaeca8952639f22dc8f099a3e92d732eba2ba6ba7c8ba541cdae658468fa6bc5d1ea99eac4116cb23cd78b88f34df212a69ab58ecf)
(br 124
(k 6 8 0x32c5caec46ccb98b144c4b965b3d1f1123cea23cccb5d8a8ab48ea62cb678cb4b56225ead0ada8b2c2cccb97c758b170c533e3b13)
(br 148
(br 139
(k 7 11 0x19e628a3a8cbca8c941528f2bd271b04998b2d598b133d469284998ab31261028562abde6102499622c52a8f102359624b48e91b5149cbca8b3d971308f23eb335de623f4592c2c254a99f86b9670b12ec52ee5a10244d2f255271d27e4b97632c8f54a36a307)
(k 6 10 0x26e8f19ebd11e599ae4ca4b491363cd673f1624b9765b51d4f44dcfd522172d08fa1c6f4acfd665ec1c3149293293598b73cd8e4b4c72f6a6166af11e8ed442a26f23d664e55ec52c4a8b3e5713))
(br 152
(k 6 9 0x1512eccf196b119e45d961672f2568bb2d8a22ecb58854a2eb127a32e2ec58dc3c449762a5175888eaa440aa31762c1c28a99598a313f1b09b6b967078b883a54a35e82f4cf92a36952c58f0b)
(k 7 9 0x59a4b0f19f1318e226c72e2bd92c2c5997a26cb344d8f1d172166b95d8b3628cb5888f98ab30b99685ccb58b172f60e25a2055e2a6479732d59b1626226c7132798b33ce2e226ad3cd8f2d0f39698e18f2d16459912818b89b5ec961741))))))
(br 135
(br 156
(br 98
(k 6 9 0x5d996ef1234be56779f345054cf50e96d4c21d13549de0e93190f31445f31b19e79867b4e3aa088d4382bc4ca2cd3add06270d)
(br 103
(k 5 8 0xb306159845a16b3a9a044751159ae4568f32b566c7093a86cb34e630d)
(br 93
(k 7 12 0x18e7c9671d13153966bd4345e966196a92f50d98865aa44c9e6ef1727face233d18e868f91525ea1a9941cf34d87b3cd4e1febd0ff9ec450721af359a1c5393113138a6ccb5e844a3ea7262cb7ca1a434ff21a858ffa89845c9ff1159a8c5c86d5989b6385993644cb5f2504711364484dc6cff31ce3315e88fd061ae9)
(br 83
(k 7 10 0x22674b4c7ca1aa3074c2d663a5a63e50d2cc26e7a3e5d2d3af94465a260d38fc35d22cc8fbe48fc35466310d5192b47d663bca93e491a233d69a1c1d30b5988dba4a895142e62796588dd4454a1681131549c546bd11159848d1b9ec45de7c869c7e1af3)
(k 6 9 0x28c282d30d3a0a8e1a34cb3639ec8690d5991b5e9111e5133a58e9b0993ccf68d90d264f318e871a663ba536931365997a798d731c44ace96196bd1e6b3518658659673144af5d30b)))))
(br 168
(br 142
(k 6 10 0x85b3c34ccb2ee7634d1312acb67be46196665c5c7c8f95ebfc539ae35ccb29cbb5e8a1aec97a26c57c829c8f5192acb146d78bc6c4d966978b322e9323e59aeccf4aa26c7)
(br 136
(k 7 9 0x6b9672747ca5859aedd32b4bc1f33318f2b439e64be2e8d27e7c90b41cf9478cf45cf95c885acccf63ab48d85d2352f47d66166ff1fe9f98cada0e12eb93fd6687166cf958cb2cc8f0f34ad66b92b6bbc6e2f3d)
(br 146
(k 7 10 0xa54fd0733c1748d5c8bb42ccfa99feb30ba468cf56b1c2ce5a294cf1495daccba19659aec42dd37146c5c29474a261634cb332e0219685bfc98c6c79dbc59a374b5399e262a714674a6c8d9fecb2cd76bd)
(br 150
(k 7 11 0x41c8f1625da6c67a2ecb1075dacc838f3638f311b98b2e2e711453fd968da0e3cd8e1af1b3cc59ab698a36cb8b9071675da029b20e205e6b325e2cea35d8b96788f58b2df28525e21ccf958b3314cf8b8b333d8e25f01196cf7cab42e47fa55764ac4ed727faed66166bb638cb2ce2e3cc0e69b7988d65ac46996646cc61750e41cb332c9b9d89b79aedf2e9)
(k 7 12 0x22ecb1972f15395c1c17b2b97814397df51a5697acb8b827b3b2f5962ccbb74cadfe2b459cbc5dba58e2b497cac56b1c4695af921632d764cca353af412a51aed36538c328dae2c451d7437aec4a95214639a9c39aed7b3d65c5e3731)))))
(br 150
(br 128
(k 6 10 0x5dac4a344c2cd4689ab47f94144ca3599de3fc9da8df2cb12b42c959df23b88992045997695a0c94599de3e4efa0c1c33d415998e0a267b2df32f)
(br 152
(k 7 12 0xa324c31cacc6d2abb33c6588dc2d2646c8d9fe20e7186a6cb31178d9fe17c9b1467186b2d7614386b2d9f3d0cf2ed0e3fc5bb1c9ec6d2a21a79519d289236658b374b14478c36b88f21654a8ce92dd3618ccf2be67be4278e61773b18ce30d2668590d27c5d96b1)
(k 7 11 0xb7acac43a52223e47cbb74a6c3a549afa865bb2d62f90b33cc63a24f61a6610978697263a2536196498cb44a54a33ce162548393665966a30cb16677c1d721e656d57839c61b3d1123e46593669c342a93669accc2e95d90721a59cbc5984b22dde56e1b13166e9628b741ccb197170cb2ec9774c345db1d6341)))
(br 162
(br 128
(k 6 9 0x2b44ad175992b45d9e4ac5894351c5e62cb0ad262c395a2665cbc698f634c45b2d9e1f44a946564f22bcc28d2b252d4e5d92b42cc25d59c945d87912e7cccd9669a1711)
(br 136
(k 7 11 0x1670b12359aec59c7c599d2166874bce93e8b346879c2ccf569842a55a2cccb979d2c50cb7c99e1de973e51ab10d353891aec5cc2c29ccf2ee4749598a712e29e469b2ccaf98acb8b859c7c8bcc4628cb5888f09b1ccfaf353c8ddf3d)
(k 7 11 0x50448cc547e830d1265d8cb6785bbbc8f29c91a3685abe8ba6c3be8e7c85f8b8a728d9ecb58869cbc698a93e5174d917538d377c6c67a2e2651714e868e6cf3c830d3345c5ccf58b2c2b46d598cb7cba58b31)))
(br 152
(k 7 11 0xcb6299e9918aad101618a929c5894701658b324ecb5d8c32ec2ccf2cb6289914e59cfcbd858bb314cb69bfc8099e47d33618b73a5761623cc95118592f3a5a6c723e28e16444a344854c44a3588bb04da4cbb4c8931964daecb122ea788aa67a21c5d214e94f58b1b)
(k 7 11 0x525253e4316862ecc518aad0bb34e563ccd38fba61b412463fd9633d2327e3fcbd9edc48599e1e48b34cbd1a6b991d664b0110b24e91c068642c478951a68759c06562e4c78f8b313e59ae459bfc67b1e4a2eccf0e95da163e5631b1d2478cf42d66c7a4834c44a6dde22c9b8bc8c6589f2cd3654da64ac3cd771f77ae442ca9216b395bfc69a2e14f2310b24d1e6ba3f777782c5af4954c6e7b11))))))
(br 105
(br 141
(k 7 12 0x8728c27d1f86ba4f918e9f9fe2f60f292528991f868bd3be0e0cb86b15f36109b6397a31d4a9f8a983844d8b1d7cd447784abbc9e9decb5d8f913eef6284753d5497b3f23a94cac21e7aef8388717a9dcf61a11ebd0a953cfc6ba7cc785cc4575d29e8a2c7d3d8689329c53a8c4fd4e62a1d5221ca2c7c2fcf5de1294da4caea1a89639392a474aec3a4c67990d43b15f311)
(br 147
(k 7 14 0x1769528e3f011961f28fa568f32c28e3eb319e33d0eefa5877b3e5e2b48fd75d31122244529498cb628cb3a5764bd1167c3433d1e6b925598cb9e84496667c94f34a8cb1324450167acd4611e9f252b32530d74c2c888bd8590b959f24461a216b34ac21e230d3e58a49447c4492a22f92230d1394788f88cad9f13)
(k 7 12 0x3ce3f0108fa3ab925323598873fc48d0f0133df211f4b4746299f237791d0b347d2a74ae657070f33a6463cc87629316795b33cff1d3230bb9f93d53d4191c1e52584838bb79d04a5947392c218682e98fc345783995e995985999f251413993f9499f0728280bcd2a141839970d2529d93b2bd9eb351c2c25663d444ca3f41405121332f3a45c91f2b107a0bbc65c358a41c28d03394059f13)))
(k 6 10 0x13344c136851d297a8b0c8884bc4e529308fa6c8f498893cc934ac2c8889f7d9de1f2874d87fcc511262fb47cef4a9113ec9698688a1a9b74aec7d9de24ca8b0d1eb1)))))
(br 84
(br 123
(br 156
(br 101
(k 7 11 0xfa8f15a3e91342d113abfca9af45e911a98c5294628fa7d91647bae3644e533525247898a3d374a616878b2cc4b37fcac4b9f614e91294315291d522b3b084c9f6911fc5988f52a8e2257d3b10fafcf44ed4e0be4d1553261b14ae9d6630d)
(br 89
(k 7 16 0x12b2530b25313444759468987fc4d0e42d1394a2c75847a5a1d687a9e5f8cc2c96c4d11a9a525ac8b4ac1d6330b2edfe1118c88897eb70b2231386a647fa1e43487a2e264a50f75b0c3acb09851e44e522b4992dc8f0a5cbd32478755ba44a38685751d8f831a3ca38998486a16899d58efb06d868ff21f0d4c8859f71147895ca50d2a67f87586a527d5b8ff43546a7)
(br 83
(k 6 9 0x11b4ac5d9139aa56147357dc8c85a367fcc448e2230dfe28c5b94731316162b436a8df73f0b728d76618c33d8d34b86998656c748d0ad69986c51d6630d)
(k 7 11 0x23c2574f5d9d68344c758869ecbb3ad061ee26c31765b90d4fd46111434eb316392b23ac775bec5183fe66970c741a267b18e5f6991346c8f31dd610dada8cc73ac459d68344d862bc434fec328c44d0247bac619461d4f60c23aa0dd6c77dab44787b3adf627c2961e9992e75a3da646d7644d3746c4cc3586c5))))
(br 150
(k 7 10 0x216b309959828ee2ff0ff2931d86ad246629a659cbc1328ba8c8bb0d7f1b0c38691794a0221a75265174054a434264eeff1328f14645d23290ff3694687c05662367fcac1473b4c9870d1222770d23eae1646f146bf2a68f8dc5e62cb)
(br 174
(br 136
(k 7 10 0x25eeb10f3554c28df61b47d658a5aa6b332dd71712a478eb147175f931538a7131538fa47c5d971b0998590b2ce7eff1464fc51ace5e9e8539f6659b4659fc9e90b46cfb3a962a398c3441847906eb8b842acd8627e830ea438f69512a3ad073310e5883da54833acc5f6c7)
(br 128
(k 4 6 0x2cc6193575ab447459a6317479fecb)
(br 152
(br 86
(k 6 10 0x12b1470b30c87bac63bec43cc7959864eda675847badf72f21687a2e26475868757fb2c45926518fb22ea76183fa9c9722ea322e3aa4c2fa2d971b)
(k 7 11 0x1f62fca78da8c476c23eadc254629b4379f62e43409a81628b14a8ea1bc813ec5ec2cb21e858b33ee5e23c63a2ebf8d90f1ff2b0b147c5d96850d30f643e56b33ae5e0bebf17651a9e362c28dc2c43e568ebfc3151e8dc5c2949a3a8751fd0f62c359699))
(k 6 10 0x246958a315e7face1631d237d93348d3575ab49191622ead264d39593321aa37d847bedd72f2b69189abedd71b0c50da51a1eb3409621d49947458cd447c5dd6cb))))
(br 136
(k 6 10 0x1290b361899badf6c708f699d611ead4591b2cd4e46c59a1c56ca5864a489a3ec715aeb7dcd44197e2cd1642d4e1293dccc94bad864f43fab5f73f1d61d729b6875a3c20dd6c756832d4a75c6e7b17)
(br 86
(k 6 11 0x23eeb32c3ad8f1d1669f87dcbd1d45dd7190be47d1d43d86438874798e12651a9cfb30e361d68f31c29d46498fb61c6e2f3119659859c5caf858c34fc97acdf729)
(k 7 12 0xa734cb33ac8b966fb08594a7a5e8fb2f63ab70bf4292b17e28d4f179e8bf23ca75e8bf051c5d2b98a9c429d6fb8ec6c94a6a8b846e63354282fc36a9e3629d1f1708f8bc067a237352527fcac428952165212a628a324ce22fc8f42987313ae37178e822c9723e2f6108b759c57acb))))))
(br 117
(br 174
(k 7 12 0x266b115a65b14bb15a65a3628c4c5e68da144c58aad32df31717626457ab48f2b69ec6d8a465630f13f4c8a32c49b35c1d4bd458c51d532bf8d89b9ae7379851a644cc6c39bce322ce730b18e518c74a84ca544c87b22cc73aafe1617ec75d83ac6c2dc4d93ecb8d8af2924cd971b479f563110a356847c8d0f6582fe6b1f0bf9ac65e60fa4c9334ad168f31e2301)
(br 156
(k 6 9 0x42cbb23a89b14838cb8882bd8a5dc1d0e1969323e4799641cad23d5ec589ccc2ce0e2b63e5d8cb1299ea3b0762b0c56966146899428d9484fe0f2931d7621c658ad57c4d8afb)
(br 162
(k 7 13 0xfb2371722f314047da2f112168b8af30e525b84a56317405963ed3319717889f444e5244e3679996265178588bb2d76226bf07ca1e6f8bb2d622268fbcccb19685266022ccbf32c4cdac899131947b5f8952c4bf3e597332525dbec1cd662ecb165c5e228d2328884aa265fccd178591326abf166619965fcc58a0c78fb0c47d139aa233380ab422ec51462657f0b9887d9c45f98a9932e52bd)
(br 86
(k 5 9 0x8f1871b15e5f9134fa2f0b13e658c761c0445d1e22e619f72f44cbf12e3fb2e36c5)
(k 7 12 0x7d9e6c720e54d96619077d913226f341ccb8bca432d264f56262c6c4a8518bb31597178e90723c5fb2c83b0c9789389a362373f27f2983996fb1766b87359839ac51e2c4bb65c5d1a2dc7da8c8bb2d7b6118644df68b8fb197178d91717641ccb4998b290954998b1b8e865c5cfb5e9c4254659b6368e88f32c5d9665f996c30b18d9334fd135ec4aada7332e52fb1ae599062c51e2c4bb65c5d1b11)))))
(br 105
(br 83
(k 7 12 0x8ccbd1115a9ece49788d9c8f97993d8893156d1456a624f51f9cc344acef2452e7c89eccd0f3c887cf50e0eaad5184386d88cf43c94662895a7e714ac742273328d2e8393510247c74daada887cc449883ecfe233d14694a6228c7988ab43149fa773db59233e479cc6f30da288f1f4a304f4db0f98a64408a398ab45694643c46bb1b)
(br 98
(k 7 9 0x32cf34bc1de65a5c0fb319ea3e671b11b98865a37319c84d916265273197c3c8399617b454b53241d0f12f1b6183dabc7ca7c3be3665a5ca294a1ee0e4f4bd7ca3e671322241e5a4ec36b0e3608dcf50a24c8b2ece2c325e4c5119ea661e2ec8d9e683a042271b444b61b4bd2227d3da3e6687)
(k 7 9 0xb315a599971313394a545099626566a30b3ae9e66589aa8d1322283cf61e41c65a8c42d331ce0e9596c045699632c6bab4c2458952b5322670743c4dc6d869321e5991b21a8da230f6590720eb343880a5286bcc4365b0746d2abb)))
(br 99
(k 6 8 0x4bd5ac31114a9470b09b61a163bcb379a4c59ac49ca222cde6bb17e4d8bf5188f12961a6d262fd6225496a3a10ea551a6c3da6621de61bc7b51afd771b)
(br 141
(k 7 11 0x27a712841fc5f132889cd2aef15152c21d873d4282154b17518612634b0be18a79254a245c4c4be528fb5d88cf5329b0991c6628884c9fd2a0df175193345c99a227d58b2c98aa22f30d23e91c44a888762cc6960cb1eca321e7251428d7533310a350a3e6295d9889b91c467aa7)
(k 6 10 0x2dc45e621e48b4b5f2cb077d0df23bc58b2e62f311a2c53d3ec444b596839314b5e63cd5d0b326c91a76cb3ceb32d4c8f321c53a8e730d166256a7256b38893b13937acc9cc8d96ff))))))
(br 150
(br 105
(br 72
(k 7 10 0x42ccf113779d2c523e2561632deeb70ef3090726ca307551a54de4cae432c9f2e52a7b90d74aec859ee42cf76590b33e0e272f733cb71137bb2c4a5ee6299ee9458950a4a8ca4a54eb0b1d2bb063a8c63a56167cb3e4a3fc2e59e525ee610a4c4d9e44dee506167520e899071df13a7ca443dee89a0e57489d265e74b1532b3)
(br 128
(k 6 9 0x4cacc21eb951be4ef08728e82266a37c8b315e59a1dde1f4778b995a652b07146f3063ae4b3438c720ef9518bb18eb316e569664516e5d8891fe639ad667c9752b25)
(k 7 13 0x9f3bcf9125478bb3ddfeb316633cf756b1c7f9255991b3fc7499eb97c844d5a599f244dde8f0c52eddeff12f36a6a44c8990f07779f2b9a09842ed2a0519d24aa25871f226f70d65c92b0b6390721d13176957785c9968711b41ea2953a5f27109b3155e28c6f30c77a6572314348ef57ccc31dee4da2c3be0e629eec356843dd2c518a8b087a268725e95ae5ee3bc5c936439358a44d0767a656681)))
(br 117
(br 72
(br 139
(k 7 10 0x46d3ed712a254e61ac7d3150233c62cccf747b2c41d13858a36788f6b88162abcbb1962a70b196f747847b2cb1c1e523cd8eb31ee8f885a3ea39289b8d894ace0e13e6b19e7ba3c4be527bacc58566c56588d0f759b1532b9)
(k 7 11 0x266b10cf32cbf2c5022dc1974142ac51e5ca7c7b8b1292c5858f7132505ef1308f928c523d330ba988598a995c90b0fb1394acc4d97e2ccbf928b35b8bf7989b057c2ccf92a3c7ba52b70bf8599ef389b1c8d972f9))
(br 66
(br 99
(k 6 9 0x56c5065f1f0954d941598b33cd7e23cbf2cd630b1021d456a26821e74158c4c44d3e7ba5e4592f44d6e17f0b44de625ea0c7c5fc2e4b01)
(br 124
(k 5 6 0xb3186b933c28d72bb0b332d8632d2723f198bac4a98af9b8519848f9bd7301)
(br 139
(k 7 11 0x859ee62a0479996b10af408952cd63291467b9665d8cb2cc83a369516665a0563310e62b442cc5898e2af2167bacc6593e42cc559ac51e3dcb15c8c51ee5898acb1627b9078587bb2d8ab309b3162683abd0341)
(k 7 11 0xc2812c441d634110247c04465622ec8dac53e54c5da56032b0b98089e47c404c54091f5cc3c47d730715b4050241d730b0c540483ac5022031f4797335a08811ee8f0f744d07a0ae426572a9c0656b3))))
(br 99
(k 6 9 0x2cc37986b92c4529132830b59bcc8f849d63418988ba3c9b25c7d166899e68b8583e917271e645a5e02ad)
(k 7 12 0xc32ec5c95e2e5762b456d066a9f20247c4bc1d0f61a4a28cad18c949722ee1e2c626294ad80a6c4c95b0b1e66588f56932c5a0acc988ada095e2b4b318a2b68a314ad5cd043ce2665a0f294b84ab2c83ca430e0e65ae577170b332d8633c79996bb2364dde62ed9649c9756ac62e32cf34949bab602f9))))
(br 123
(br 99
(k 6 10 0x116294cf4282c6ba8ba16364e45293967a3c56e36bf85a8c0cf95a55d25faec8b9177496e52c5b9f4428b79ca2e2622d1785acc2b48da163e214a58985ba1566c3)
(br 93
(k 6 8 0x1ff2b3143a656b91178dafc3fc7fa6487c8dd2b31fe14a4c59e732e62e14ab10cf4aa8c5192e2654a9186826616cf1730f3fd66cb)
(k 7 11 0xc308ba3c8591342a05015685cc5c628369848142847c5d231374acc5691e3a51b33d7e5051b17f0b13245b2c46d7e295969186867c4cbf17e23d122b52e2e48f1230d5285fa459ecb8b83089121a7b4c88f1842bd0247a1486ad73945c4c86a1e232612a6cf22c67a6626cb2262146110a914c830a3c23d22cf8bc2d66a3)))
(br 99
(br 141
(k 6 10 0x146294b913142a25871f1de49849a553623c8ba6d465fc2c7782252b313a4749e474a45364c4529177ca457ebb176518a525e2629486a173123ef947821576a53e57eb1)
(k 7 10 0x33cbb4d966a30b133d664e61661ab45dba45999e1d2b35d885acd62f3089618b33cc4d966a385889a6c3a502b3678f3136a3136e95d885a8d134be02079ba576519dc4ad8685a3c50ce995a16b358a14116b133e26166cf7981d41764a8959a8c2932559ac616166a3166f31664dba57691))
(k 7 12 0x12a7c9de9b1de678a310ab17cb2c26596255d2b312a45d2b2447cba536266f945d961229577c6c2cc9b7994645d961decb2cc77a6cc54c8f332c4a996629c47793d4d98a9912ae9a087132d622c4e948c344c93d5b94674891a57253a5662cea7a7ca3074cecdeb365bfc0e242984c3839412542ccdeb16590712a9b21a4362ecb0c237acd46404914c82a2a0caeba1bdf285255d2b9)))))
(br 72
(br 156
(br 123
(br 134
(k 7 9 0x2ecd328c4185124e262bc8f2dcfab30d35b9460d35b9f5662cc62a95974117628d9643d2b44ca5c2d669912b42d66518859445b9f5761962cd6e7d13b65b15a6a714a0fa99598cb2dd761ecb32954628cb72e45bacd8efb)
(k 7 10 0x1721d6fb94acc45929445f6c72364a4ada9eff0993ed721f5ff494d56626aa12e44d5f6b363c7428e3e0d675942a389895a26d347845adc2692b42ceb5c8959d72989a65664aceb2367f92b47a94879161ff1d4cacc1bea69aa8d96bd))
(br 117
(k 6 9 0x89bee52b33e42de267db1c639661731f33d0b51d744a56644d8f1d2365c92949533838d72cc509665ca8e1613e252b32e55f0b14665a662e532cf1532e68299b1626bd)
(br 105
(k 7 11 0xc511653a4c6390f598f9749f43a5760c71b538a71d2bb9d932948b32e489b1d9e226ef62c74166c5458f32271f23e2049f62c6d4e224bb29cb31d289c2cfb0d24a0b326ccb87b142ce1ecf97887b3d46314cf2162659e510898598a679f626bd)
(k 7 10 0xb31f51d166bd132659e70d14e435668708db2ca77c8ff5988d8ee9b2cc8db2d7a86a8c3fcb92ceba8e9f214f4786ba45989b12545acd9e2cc59a3ea38587913659a8c3eba5762f4a31470b1724da4c3ed463ec9b74aee36c7))))
(br 123
(br 134
(k 7 9 0x445f6a314ed313574a22bb1f649d4618aa76987dc4428d5353c6c1d54e4ca2ecb5dcc41731f20ca75d87d29da629c62c5d96970d33ee5e08f8bcc44bec3416593525ea7748d344c4cc2c98a5efb0ea468cb62c5e22b3)
(k 7 10 0x23632e2e44cfb19689acc2cd9717948b346c19f1759b2e3217665c5c8b9311edf6c7094a6b0ba793531df62147da8ccb8bace228d0b39791309959c5d96196978d8bb1f65dc6c1ad9e2656159b2e32bd))
(br 105
(k 7 9 0x42d110c589a34226b33a98a7d0cb4961631626bd1265d98b0d17a2f64a09f44d8abd4c90b2ec5eb14fa3e43ed749fa3e62c354f1b17626ccb29cb312567976bda8888a34ae9f42ee4abd434ea2cd133a58b0f)
(k 7 11 0x1113a4599de4462e1336594ea32c5f28d1665888da544296e46d96b1276e9ae9f48d8519cd9626ccb2ce4abd08b658f98d84a9634747de647dd30d1e62cd620fab367859bcc33d7b2511b118585ec9446c4445d2559bcc868fae95d85fa8c468fa86a4c86ac428d365f8e92fc749f6ba5e8fb86aee36c7))))
(br 99
(br 86
(k 7 9 0x2ccfb2663eb4c23e36c3226eb26a3ae26286899d5470b22615e495a71375885acc89936d387b3c42d1314a44d9ed3106eb998d30beb314a12d6675c4d160b357c2c28c839a883aec443accf9ac4df623675c7cb3222fb0899ac4d86f7)
(k 7 10 0x10b1871121621ca33a5764959f0f0e28892b1f644d873550bdc3a4a34483a5431b5d84dc3d9e85842d1b444be1d67dc4506a10877d88fbee22b97bd7444877c6d761d6a12cc4d542fb7b8285470b172f71de26cb387aee7617250a06522e45cc44758fb44dee43d0b1f31369a859f1d))
(br 117
(k 7 11 0x3dc88cf45d8cf3dc8599e7ba3d5b3527a2b53d7b8b91ee446532b3688f21e47c4cbde22b9ae87ba3cb9253119a9290eb0b1414d51d87a1689bdc3de328e88ed0626c540acca08cb6188f46e2233e26f9)
(br 105
(k 7 11 0xf708f7b94587a235d46c8110b33d46749ee33c46d5ac589cd485867cd6265191126b0b44c3e8818987d9ad1489a8dee1727faa73d11e42dfe4ad735d173351ee22c996299e8187acc229025d91b88933838c533e262bb1120462c4e1eef06596650bfe7a6784fc6c46e1eaf2cd8af9)
(k 7 11 0x4ace94d9971b27a65bfc474475d2a1445724adfeb3172ef0a123ae98d8b332dfef9067cd5f65188dbed7626b1344485a575712985847a2e26959b495c3c4a4cb2e616514b9889fe196ff2e61ebb09985a267da8d66f7))))))))))))
(br 116
(br 138
(br 82
(br 134
(br 120
(k 7 11 0xa314ed3132bb24e9a93b26e2633e165d92329c2983fb5e3651c5da69f1357b885a6af75190b5d89dc9d3522f0b5784ed471769acc6193b899497984ad1ec32ce4e44d2f14f29eb323147171ae51656f36985994f210f3a7d2493a575985879cfc44d2bb58d392a373b07f6195944da72f4d845d1bacb5c8911b6ba6cb48830da8faccac79917a48b326ca71466bacd3e6a8b)
(br 105
(k 7 11 0x5d99f3b2d679a0f4f27689a9e8ca0ea716657c5c23cea8b85391eb4cd5e6c31969da9e15a83e044f54fac9254e1d4f36186594683a7b595262e45c89a2e9b4e89b11638a9ccb5aac46196a1e67b42d2721)
(br 93
(k 6 10 0x53cd479c2c8c936c312a4f8cb45885a2c7f0cb5aac453a9e8c92b41d4f85a46b212585a329124b215f83ccd6033b1f2808958f845c05965f8f71252ac056727)
(k 7 12 0x13b30c29e771914e61cd453de64cc2c7988d5999622679a2c80acd3629c4051a48616b31ae4f8388f30159a6e06b519632d7e1968b0cb9dc5d462fc85acc484914056647a2c4591942d66a745d5e29ccb20290acd6a46d2117ea32d43f91a8ca4586f7))))
(br 120
(br 89
(k 7 11 0x53cbf98c2c2ee1669cac33e624c62e26235c5d259d90b40469c1c80cae6a33c2be7ef316a83889496033b0c39a89fc2e6215f0b34e7717b6828c51b3cf398c2c34caf8bcaeba8d1175191769ab44852b4c84de175d13185d3d2b6792b24251c2c909467bb4e2f1d)
(k 7 11 0x44cd70d33cd12a721e85861c065689a6c30d1e30c83225ae262f32254e35cd330d361072b4dc618a7699b46987f6190f6bd255b17060bcd9e518aea3aac9272b25629e165f4ad83c5da647d2b0cf95c75769511d8da2669895a1e85d75252d67625691aecd34386b88f959368b29d9e2629ac1c4752641cbf51c2c4dca785b4e2e9f))
(br 78
(k 7 11 0x29cbf14e3eca762aec11f2b29e2258b4c3788ba0cfb2ed8a1174ed066f2649dbed7e20eaf2fcbb222d31ed4f0304dc0c4db2d6a26f174444dac5a61a68f0d38bb2c3cda68ca9d8219ecb29c908f380a6d768b1a681a025a8c14054e28ccb7d85dc0434d4f031f869a9c8097efb438a710690bed9e1ef0b1114067a49d82fb32c28daf031ae46d4e65b4e2e9f)
(br 141
(br 129
(k 6 10 0x35ca717651afc18695839361fdae2d5074654e26e9dd5451cc5255f89b29c60946bf0fe4489b4654ed7aea341b55e264c329da622c5fa8d82ad)
(k 7 10 0xfb196f707d99f1d5d9073ed1d6084c450c760ed31ee7d8525598e9ce0ec18ba5423a3788f254a6a38b9175a824e4f17098cd67a19f358eaedf629d1315a5190e67bec24df72b13d49947177ba7c8c8bb5f8bf32c6597ec116a9da26d3468c3186c15683fb063af9))
(br 71
(k 7 10 0x9f11a85accf906d2b51632d0b8b84ca2e7dacc3e52b79a2e8b578cb131469011319a9c67ab35abdc6185199f0b3ed3e3eccb0ad85a8c7d99661a548b8b8618fead1f665a35f2c10a72d53e2d44596af75984393d79c443ab05f2d3)
(br 155
(k 7 11 0xc332c4fafc5facc3ed3e4d521598ad15aae9b606af166b51460cf4695aa34f88d0fead45b04618b5598c3166b51314466a576428b7b8369163fab436a36061fc7521c9da3b177cb4c18b2f2355e1fc4ca16819861edf66d1862cdf6a37b88d1f69f196618cf8ea558222cc329c9d93b32e2ef90b346c0c4a91d59c1da673)
(k 7 10 0x6597ef3182fb0cf7da7c34c69a15eeb310e3067634cc179be43ee9e1e6a732c57bee322cc7d9ee2bde68332e5640cf75f87c879be55e42cc545aec7d94e6589f5f87159bdc538a7598f965b4e7a6d0c17d8fb4acb34c9011ee60bed9f1d)))))))
(br 90
(br 107
(br 129
(k 6 9 0x4ac5196e89194ad1821828d2b662107599368d48ca42bd125384fa35362173156c6c16e51c84d21133b4d428d124dac6b211a8b0af85acc46a6d230d21622d6e242691135969848a55369d)
(k 7 11 0x32da71716669cdc44c45b2eb226a4fe46224309fe775969c3461917519316993e44d0b43567072364e880d65211232946d2a599592028b86bcc4d84dc359645d4621e21f3b86b2c86b0c86c4c8087f45d2f0d248cd61af34580fe9ac35178da8d3e23437838a02f344d5e87a2446a9d66f1))
(br 97
(br 86
(k 7 12 0x126b30fe951668b0b3255823ed0398ca444c24cbe3fcc6067c88f9fd2b1b2b30d1a68b966869f28f21a49c95abcf759bc4458fe21c44cd68b1fd2a3ccf9067988c14c4fefb07da64fe0c735448b74d4d33ac051e11e8fa5e7512a809fd36c7)
(br 134
(k 7 10 0xd31623dcd335c4d0732c798f34888b4ae024ac5ba6a8b78845c4d2b69a3c7b88b2bc63bdd1ab320663921292acbc67e2c4f18d844cea3fd7d3f16290a0211b5978cbc3a93f31cd65dd3d160de3fa55a69b)
(k 7 10 0x7cb2c62acc45c69cae027d9f28f11f7ba0618f1f8087f314b7163357da544d8448caf765878b149b59cf43e5124d92907f4da0f1b4a929599072b2a7be51e44d2b14f7ca3cb32029b63cb426d1620e7323d2a2530320e8f11644c93579eef15987da3c95acc819130f6b37b8af7da247da6d8e8d)))
(br 87
(br 89
(k 7 11 0xc1484f11e21e4d653886c84f144cec7d8fb948fb63869a2695c3602224710e21865224d8e8d6089ec2d130b24293238cade3590a79d8ad24cca0a79da361a226936390d12679a168990b9da35e2691e224d8e1ee8f1e681b1e5a2269b4d424e57270d615cf70b86a443ed2b90a023cc7d9ee799767a24c25e7949a6cd31e70b12335868c52ca9aa4c3cc055b45)
(br 77
(k 7 10 0x1e62570b7890d81a2c29e83c0cd3869e29f06b1f67f81b1c859e649480cbe0615a38a4b030b11fd16f309d819e70195881b1df74521a4e858c3443676f14f8f10893291b0d458468d2891ac86a4d8f13)
(k 7 12 0x35a744993f0713d23516fb1355186991621b01304f14997c49946699ae261269f0ca8b31df6ad0a292289bce1a3ec22e261ec8b95bcca794595b4df222c0db45498913dcac5687f1ede6fb1f21454990f2b80b4d8e8f08d42d46498f644d033ec3d8c6f311e44b4df24f489a170d23446ab516a7)))
(br 77
(k 7 12 0x10b3ec85bc51b20ed3117659176990f42de27da2c43e163c51b5d895a3da69f129839f61770717649c3c5da1e9fc2de2b3202202ad7db1c1e45ba2cd32b65234e3615ad329f2d63c0c519168d8799498089378acc4ec843cd3af912d518f129d170d8791b25eab893af88b5bc349d8187cc6c809f28f1169d0f958853d7d3580c35a613a8710123e9e3e61e3e4fb8f9d44be029915a86bc58f13)
(k 7 11 0x31c5d98efb13a8688ba569d4352acb18a499ee958f311e63cae5a08f85bde1ab30f74a91b7c84ac9e1a3dc459eef11ef2d0f78098278ab4459357bc35661acad24ca7a4e568f746acd8e1017ca3c44b1c4ad1e1ac8963cb48d9033e4c735a7429ccb589351ae030d6984fa4c8b13a4a91249b1c2568f29c974a89d24f0d45b2c639073dc7bb1e5a08f85a6af786acd2313)))))
(br 78
(br 107
(br 105
(k 7 10 0x3cd5f3316e4f8f9999bc484f18693b09b1dbcdf2566063cc4fa073b80a9c5196e5690e0fe47adcad79a2c6593b418890eb3d5389f106a312a9b5890f13626f0b2b33b419215397420c9b1ad024fa8d5e1e36d0bb594755b17)
(k 7 10 0x45c45d9701116f90a77c8a38b885c85173e516f31467985b936a74a93e32c5bc4cf345846c343f91a4dbce2ef1083464b71070b998f33789b07b51ca48ca9ef3538a32350b24a9b8b89f2dca70b722e9f308b753a8c2fd1a2fe165ba2d8303))
(br 87
(br 99
(k 7 12 0x40c49c49caa2b5a759515e72b1a624c831ede68f03e6326b518f340d33418f923b0169c4c45df206b9da8e061253fd4420e771979afc89a0634d038ba6c23c8c91abf5193b23a8d15b2724e156763e440ca4f3a2c650644d3b1471733d36fb)
(br 79
(k 4 5 0x6b2b434d038ba0c20d8afb)
(br 124
(k 7 10 0x4dc9592b80a3d130a321c51536f3818d314f4d97f0344cc7250a7a6e064aca7a6da7171760a331a6e060bb1ed8a40d37457984da2f1b28af327679a3c8d91b45e7689a8da6a70c5a999e799451473b45e06fb)
(br 129
(k 7 11 0x7d94e3ed361557f210a74dc3c7d94e5f859184554da8c11a62afd062fd173ec51a9d36911361ec9b8789b48829e771926d471315a2b5061bd3613230c957e2fc978f653de69b28d4e0bf297dd14898a14ed174184ca8c2eca34cd157e15a314ad18abfa2ca5174edf60d6d327646532bb11a8ca16a328a80907ac9ed4e6d)
(k 6 7 0x46d1342cf30a33cd7e9922626d19799133ce164eda6a709320ea3859e628df612b80a6ca741da717)))))
(br 77
(k 6 9 0x29c87a2c53851be4ad29d16d31014588faddf6c72027d84f51390bc5162366333c33d4ed37c88095ad38b88bc04252b7898bf51bed8f1d)
(k 7 12 0xcb4cc6f22c993ec5183e64a3e667193ed8e22d0d6588b254cb69ac47d8fb63ab4405a6a7216538fb314789ef0b5f87bbed6e16efb639073ec95c2c839f6c55d863a8c63a0cbb18e5dbec28e2e2c4fb162f7256f34593ecb0b728e1665846e4abb7c865c5dee5241d516c113ebb146c77dafe4e1ee60b2ca7196498a751916b71f62328b2328f5888b5bb1e2691))))
(br 86
(br 87
(br 99
(k 7 12 0x1352b7197994f4ee06b303fcede681afc20c435067f33de628a7f81845906f3232b37bcac33cc37c8b330dee51607371e681a6626b2726a4d5875926b454765701202234b77b8184b6b30617ba2c9b4c9034066622c958b645a243de526b61c4c26ac350aa22347f6093b4cd271ee1b4fe67cad064ec94a6b2722260c74f733c41917265867f9b93547494a6af708d41936cf8991d2a230cd602fb)
(br 120
(k 6 9 0x10b34c30cf32e90b2163fb4d3e257594089f2063b1721e4be8a22e61113458fe990fe538c281acc344ee2e4ee265642c9031d23a40533579584cc9c809ef2b1330ba290b23b1751895a6495c5e1eb3)
(br 96
(k 6 9 0x7da26f92cc458a2bed3e650f742ca2bed661fdf28f22e539f63ec7c9f7271f6acc2c4de2e618a353cd4d23ee8a3dc61a36f93ec59a528bc2e3a81)
(br 129
(k 7 11 0x7f25e1b4619ac04899019d937434d226f110fea125e9ac068a650a33590f28d4e3f9353684d69e18693010868f3355184194e7dd4e677134829eca30c314da8b3ec36a9e6b711659da5e0fb30c8b3594e79292619ac068a81)
(k 7 11 0x8f21a359f62030d32831535a7a8af347a2c10649947377da7c3c8a14a4da444458f6a1328695147dc450147acc8e9174282d2147d9861fca38b9a4868fb958a79ad16e21844d52730d643fc74958f330c59bee6b4580a042862e26566435e62cc9ba7c4ad3b8bc3602d3)))))
(br 97
(br 99
(br 63
(k 6 10 0x1328b1e6266032b2024cc7c48e0252c60be63e2b2f306145aa2609a70195a3c8186180a3e9b2a2988999b86d418565626d4a951809173e582fb)
(k 7 11 0xb311fad8f3406567da0c1827dc65272a91a870d61e6832ccde226570f3958f3899ac9b894a3a79a3626f72fa2c4063e26a9f9bc35c7df6a312f30a6c2268b7988e93685305f247c3599c8c91ac17d87d9b42de662dc9b35a2cc111f3ccd6308608c3353ab4e028f))
(k 7 11 0x44c7f1174092afb12a1fd02a70f940d174090145afc4051622e1af10b37b88724ca7818599bc81a36a297cd71f28f458255f68f09ad3cdf0323647be5463ec53a02255f71724e7d95929c8ebee36f93fb041bc8f1fe0229c4de027f8b88f9d46f1423aa3c3cd624ad17809e27f1463692b3f86f1fcaa404f13ce8a8b8694f0d74594e6d1164d94f4516d0db316b9fe06d3))
(br 107
(k 7 10 0x2cc3cca8c6e2ea308b9fd0b40d26206a72068dc5d46598858fef311b98c0d16c1086a1e3fc0c81a1af34589b28c5193f1b0a358c353713e27d2622c9b27cfef18b858c345661af121a1fd021248136c0d4ed3)
(k 7 11 0x5152f45d3d3314e7d9e2a33045993208da79ad162cccf0f722c559a9b5f6c714543d665191712a59c1c8b91347d2ba2c0444e3629c7f40c0c4054f0d16686895a771d8bbc5a626480a061a7018ec5c3a889cd4c22271b678833fbed8e9b))))
(br 98
(br 87
(br 70
(k 7 9 0x20cf311b8bb0c45d1e484919bacc839664f92b23c8bcdc4d94f1b7cb4c34863136693c8c253c7313b9ba366927694a37593693b22e20c659dcdc619f626c57196732914f1b48c0c6193626d13458d3277134f890a1e7927695a27592569d93b879a445d3e3cd0ba792b7ba4566f1)
(k 7 10 0x1113c488a42789745665683a263e4f345c89c0d261f68ba053e6d0fb4de431d0f93c4ba14e811a6f927c30d45359454194f0336ac4237357d8bf0d653d3c570672de6e419960641c61a2ef71073dd664fbc4228da1066d40c0e5a18659bde3a91))
(k 7 10 0x32c53a269b10b4d8a789acc45896c4d2b59b0c4d90722641a5c83a543fa6d860958e897102789e51a9b13217c7f40d1a20e4da346d4ab0d4e404f14b420f292268ba0ef1469018ea6d66d31f6968799e25d4d89929d86202994a47dc6c4a52ac3099959f63ee520a7839f69f8da463abb))
(k 7 10 0x69adcbb1e27bacc638b129da6404b71164b81d4df3b51bc5360b163a2c7ba9d231308da9c8b5188586f35accb1136a769b5c404469295bac58e1e71f16f2b41d7629c53d4f010a7a78bb9589fa6b5983a841e72ba2ac5a62dc8d9361fde62ddeec725626e9e3ce3e4bd4f16f3f83aed22c3))))))
(br 134
(br 90
(br 123
(br 89
(k 7 12 0x14b96c4ca2a522f4488ff4b9d65a3fe5630c96c4cff46d0c29665c5ca7c0d8610e488874f8959c4895791f2d0eb4589cd423e560f70352e26d308fa794557921899297fc2c438cb2f94547895976659dc23e565d996791225791e7b1962f8a1b2dfe29491479d6c21dc4894a2e52e5f126458f6af2863da7c1d572529228fa58a296952c45010a615cf66591e9112b244c244bc66b27)
(k 7 12 0x5d9a6b913f4a9f2c301c656b95d9a6619dc2bcc7968af9a845ab435adc3bb0d2e529274d458973457cc4c0c713518a287b89a16af08b89adde625693a26f9295a68f08d8f645bcd0342d5e216bb10e4694a7cb4d72287037f92928b351f2d389a9c5c88f898776192108f93847c9da68b085cae8a4f5454d64e775293528a9a994969dc4bcadf2cb))
(br 120
(br 133
(k 6 10 0x9facc1d67e0eabba784d87f1de0ebb2ce76b916625cb365c9c5192745c4c899262b40fb3b83a6d3e1468f0f69b5e84794e9729477a4e89a25160f661194691c49389ca7f2b49d219da2566af)
(br 128
(k 7 12 0x43c5dc7c6196625d9647d364bd1f5d97c4d923599865d89765bbc95a4e30c87a4f13ad8ef43d275994b1df0343d2752823c7f3be96c321f131de599963fc9e468b0d744d274b843d37131273bd96b90ef65936d7918a326cbb52a74899e624f131372b4b89f1128b5288d2567124e9da2566af1ae35d362e5760d7918fc7b598b30bea7a3e9b1665b87f4db5de73f)
(k 6 9 0x3cc46daea330c3fb2c4d4ef5c8ef61aec3cdae48c77c9c47c6d8628c8b6586bc8c77c6d4e3bc9a91b77ae5773d0f322691a8c8792ecb0ef5caed3a16d56573233ce7e20ebb13651b5e371f)))
(br 129
(br 128
(k 7 10 0x22644d372f16f2b15e93a5642e4249d2b1ae791ae4da2c22d12afb4a942bcd32edde4952953892bbd2b0af2ee5b4f4d8a309f699ec92a5a226528b25292a6daf3f1862e54e30dde55d61564ef1210f72d5c9874f4d84fb4cc30d6a30b74fa1e77a6daf230deac97252861ca55911ab92564951290a94266561ad5a1c54b451a8710a33c8d738a6cb482aabcf628eaf51a26dab3)
(br 133
(k 7 9 0x2dc57bbc53cad5c95e0ed437fa9ca79de4852948dfe2573f57a6c4588da6c484da7b5284c8ea2de429b91b5c309123a95d9488951495da44492661a09273fc94d743ad162213b5787b7fa247f9d642b3)
(k 7 11 0xb9286a71727f85593acc4ed355c98707083c465a2ce4e41c8929642ef2765e9324e907265121c54929c638ee3fae490bbcea9b1862dca36b91b5388da950728b234dac45d85764a5ccad3653851936b1136a76b89b29c1ad46538ff4db5e462342be269b1a650cd344a9c4ad727faed664ac539721fc579acbb96cee0f29)))
(br 105
(br 128
(k 7 11 0x1fc612ec6bc7c2ee9e6188d27c736bc8cad8b3b7c4c9d81fd368fceeba4ac3bccb1de9b3f94f3b3993b5dc3c5c9ae44d3b42d66171a7d2c61aee472108b4788b6b9de3bc3db5e7e32cd73bc6ba7c2d8ae85a3e4644cef12b2b9268f7c8d727685abc752ed6727)
(k 7 11 0x10f49c5651249cbb52c6c90a4e58c8c6b83ea2523242a577bcc96a426bc1c242d79f8d7918bb2b695b5e0f291619693b9c93b1d68226e7e49c9daed4a918a724c9b14abb176957992d484518954db5e0f1f0ea485ae485e70b))
(br 135
(br 128
(k 6 9 0x2b2a2c9c309450c7adcb4af4ba6c4d94e2b44b8c29b89845e4e9395acc4d93b07cd16a6acc9d6626e46bb1fe48dae3bcb312e4e9dd7224e4eddf4552845a42a528a96be42ec9796c8d36cb)
(k 7 11 0x1961df3b79c844d96665a0e2cc89adde7291f24b9467984bbbcf965c7c919395167623e8dce5450cb4ec9e8e3ccff49e52071a192d27b1b77ae45bbfe8226d07246ff28e9dbbe42bb15e46d4622c3bc8b57a6de61fe9b5d8ef0ef45a94a3be596b1))
(k 6 7 0x3bc4d96679ca51f1e68992b44c75598c32ecb31deb696e9b91c0423d865d824e8f0ea9b61be63f1b))))))
(br 120
(br 82
(br 78
(k 6 9 0x51ae4bb29c7997651afc3cd7e4d94642cef5d9dc8b97621717518a769a7c4d89b0fe4da8e2e2fd3226d4ebd13610f67a6d6226d768b)
(br 105
(k 7 11 0x892c456a9c53aec2ee768ba7c45ca73a9355043e94f45589b44588b15e4f91e7d9d8a722de627c4d4ea449414d562950459bd6244ace2f0b15a6189522cd645c4e54556a2cc34191e272ad53843a2c4fc5d66f722e27e9eae8459d44594eb1a288b13b44accaa14e7529e29f27a4845d3ca7a2ac4dacf)
(br 93
(k 7 12 0x496ae14e7711d92ace1e551b44ecb4cae034513b4a97a30c793b9fc9294e6183ed3d2530c28b4f79a9ce33514f4595d13e3bc7c43d033ce8b013c88b5943b97b1f13f1fe460f33bd163e4ee1f012aa6c7b8f2264752a82fa548b0aabd09fa569ecf8e901485230f29fc7c266032ba290711622cab4f0992244ca559f5d9dc2c97921858cf8d91d4850307367c6e76ef)
(k 7 10 0xf324e79b3c22e027bb0c2ce02678bf8583f9b491b3d0b4591f42c5fb3e36116b30febf30deea30155128b26a9388995acdee3cc496760aa8995acd9e22ca2acc22ea0a4b2b59897c0cf34595602146bd14e244498bacc4791353de677a2e16af))))
(br 74
(br 107
(k 6 10 0xf34b90748d4628cad2dc1f4fe4b92548ac456a9da71f2062dde640c4dbcd2e22d46162770b74594e891669b69c047992e22d46cf)
(br 92
(k 7 11 0x2c4c72ec2c59ed30b1598f742d463dcb133da6216ef5dd3c859ee5d93a2ee7e2024ea8c85b4c34e9ebb918cb1de92aec25e9ed3679dc45da6ad0c72ecd3808d31a71767851acc5885522ed380a5c69b3cde4ca6c5d885a5ca319ed324296a6a4caee9f07)
(k 7 10 0x42c47da665ac445c8b58acc85a7659976216b309967aec2f5178599e9d14625ca322d6627e67c2c45933235d85dced1733da7014dc7463896add22136ad2dc4dac4a74b89728c1129b80962c715a495620eb4553b4e4622c45bdc22ca744a442648b80a6d6713)))
(br 78
(k 7 11 0x4d9af3f22e6bc1c9388b45e3acf09b8991716e69d05ae1ec3b8d353a2ecf5c891122d70519dd3213f8fa422eca391d3d1353ae6ca75176136b71e6af23abb4489b136b70a323ed33bae44da3abb91879b5c9390f34ceeb913fb48bb9cc759f25)
(k 7 10 0x42c4d9ae618fa246a331d72750d34d9013dd864047bacd5e22c4b8d391a9c2cdee85a646996618c8725697bcc994bc04aa34c5184da9da7230fa42d36973ad142ed32166f715e2cd36bb15ecf0814d94e3dd0b136bb33d3255a285d8bb2aa6cb9136195168b94e4690319ef32ecfaaf9a85189b29d2f132e4eabd))))
(br 78
(br 105
(br 162
(k 7 13 0x484b11f30109b4096244c5c91f2b12e9b80d0448c2e5eef93190e2b52b2bde62b47ccac4bc4cea2c54a0ee4d9ecf929450962cf92847be48f977230f652891a17134b9f27513647a1c8090b57bcc5787b50962cfa79f448c6333e3a3e4f70eb0b898cb0f765ac54a8b1de485e6294f38f8f3858973e48ca95ee1431b4859e474973e602a7)
(k 7 12 0x1ef1335c58a227d0b13e8b16b851985734145c09733cf941cdeb9588bb1768b45d229511167941246d749d3b80c948b8ea50481ca4893e47798e2e445a6d62cf92865ac432d628b52ce45c92a528bb1aeb71761ef4f1af075ba547793ea53e91332cd70958e94abb4589da9441d6e3a94a7d12b0153879a16a533e4b21))
(br 123
(k 7 12 0x29ecf12e32e5aff19e96c4c9f99e19727196ff0975bc4e5a950bf819e61e6772828313279afca75d841aeca73d8a71e6b70ee4191953aec5cb2d2e29d131065c97e53aec1172b5bbcdf21065faed0b3cccb19628e171367d1453845a3c46516cb5888f0fa3cd032ed32bf13246516cb2168ca9e8a2ec40cbb4cafc5d93b79a9c232774c94e45b2e42a5)
(br 99
(k 6 10 0x17e4dc945b8f9938971850146c67c85371309b8da021214dc8dfe77aec678cfa2894bbd1b1df215c8b7116ef89bcc5d93703)
(k 7 12 0x202cb1074a94e65c64658ff53adc4594e242a783832cfa96c8dfe48c95514a580852cec5c95f4579a6c8d82953253d0e7614b3b79bbc0f3a7c2e8a4064a83829cefa2c0479c2d4a0eb0b4a428280a6e1e51cb41732b8585c976034514e49d7e53d37230ef5cc1c132bf29e1625e24e99a3a77217783bc846f22ca34da957703))))
(br 72
(br 82
(k 7 10 0x1e70b23a90a8a93a324ed45778c32428ca9c9d9e64cc2e06bb090a55863cd7614f3b12a45bcd1785b4c44d660e6b38b889538b31dc6d618a7112c3908b31665fa64a70ee5fb0c618fe30ca769ac68af7)
(k 7 10 0x23645ac444cc3358fe538a727ea2bcc61a5b078f83ec8616d3045c2e0647e361233e986d322d621867513bb78c3a1a2461ca64226c9d9e68fc94a7a2c3bd1f7991f3bc69c1e52c396aec29cb3a793f61821cd6b31622572744d671729e3b99632d4646566c3968b329c4b9667cb0c538b34fcf961ac68af7))
(br 144
(br 82
(k 7 10 0x224a2c045388b14f0b598cb2fc99127599968b51bdc80a0640e4e405034d865a834514f91a02aec0e164ecf340ddebb2167b8f747d1227679c2c32bdc53b3eca13e7d0ef5da2c3be8a116f34eebaa79eb4c22d665f8bf618a74055e282f727a809fc8093d7bc2c79a06ef5d90b47c598bb3e865aed16618cb0a25353cf5a66d)
(k 7 10 0x2e4af31cbb0b37b97653d1463977250b90b98099e9b1ee5c8cf4dacd8e21680b5c19e9b80acc80ae5a63bc839f4808fa4a4cf25280a663a9b2e57630c599723dd0161b4c21c95a46839f5fe2657223ed33bd0761aecda95))
(k 6 10 0x1b4972ce8a92c0433c755e95a17f0332dfe2557215b3557bdc13695a084c92acf1727f8ad89bde2226c95936b32564dae444d2e938af1f49981ab602c715e1de133034d92341cfaff2e52abb))))))
(br 142
(br 120
(br 94
(br 133
(k 7 12 0x52b3c53a744ac53d0d134b817e2f4367abc46d36608195729929d3acb0b97b94e6088b28b2143d5eb315e2bc8b598996594e09d42b2ca7a78cf4d8579365ca14b3a957e15e4da2e6a0caaf07126a652559e9b08b808bf26d3aa58ba8c28a995994e4a880cacef10145acca78eea7528811f499065d15326513f8093a952024ea9536bb)
(k 7 9 0x2ccb71134d8a733d663dccf3bd963bca193d91a6d770f19622695acccb7b891acccb53891a6c99bbd76ff0c74d86b29c90c4c3dd2e0e2a557cad66137351de1163ec8d36a509aa6e46116cf1de56955d828e9e99927959de850a34dcd59701))
(br 82
(br 139
(k 6 12 0x8989d69bdc34d2a21eb322615f3b43c535992a45a8d1213744d4669a7c8b4ec2c15e9322c4a916a38592112785a8d662664d46da5a2d8701)
(k 7 11 0x47c87aec619a689966f71335d921176ef61c042cc4d93377aee1e1fcbb0b328eba3ea6689858a312157acc4ce6a77aee033b176136bb1368b908f7243010899fa430b59899aec5dc3c5984eae5115dc2c36a4e2ee6690c05de9921e1214d577238080a6bb95a544594e9f1434cd76ef167a784d14689aeace16cf))
(k 7 10 0x59c2c8087b8af85acc80b4e5630cd313f4ada701638d330c9329ddf451a61370b5988093ed310b45accc3958b334cc377869c04579a621eaf59c2e2e8510b1328bc05a66b90b18e1332b246ef27f1769c053695)))
(br 96
(br 82
(k 7 12 0x3ecf7242ff4047d88b27e165d8732567ca3dee1f67ba7cf99e88f8093b3b11b4052a49450e36fb4fb3c4789334c8b8d88dbec5f883c6d1ea32367bb2c27af741d4ed34ec5c4e8bb7f853aec4b91326673478379dd46cb7b94320f0b20e7d90785cf453a7636bd)
(k 7 11 0xb342c1079aabcd7518c733caf7d9071f2a761c6c11eaf8b91731df61139aabd4611ac721631e6b175988524e9511963ca47d8fb8dc5d86f71176b91b3dc63c0586d3063be45999632cb3858b332d76ff87829d5ea31f629d0b7fb2c7da0ebb8d85984aa9d7629d96ff0fb59abdeebd))
(br 105
(br 78
(k 7 10 0x5c85d94f2145d8a14e4fc851752bdc7783dbbcf79f9231239d9332b2769984d932ad91bbe5a13665a5c579ee430113977862cb62e07b2edde2ed2ac590c1c80829e42b923683abcc615d4f642c58b8a722e45d5e53c859ef9)
(k 7 12 0x19f2d8388bae48bb0dee0fa5f0fe67cec8b80a1427c45deeb33e6724ec22cb37ba64cf10746d4e599722176b1ee83cdd1b132678978bae4db3d90a942cc9d99e33e564ad662bddf0122e45cfe87c1c15740c1e2e18681779f3394284f85268a9959a2ef711b77a2e102af2ce5b0748846d368d09b87a6467acc29dde59abc9b89ebbe36a512a45d662cdee45e0e2770177ae444cb94ddee29f0f83a4642c5))
(br 123
(br 78
(k 6 9 0x28c5c996bd18e1725f996655ed147d99e659762f56e951f21f665a27218b865a270b4057aa5246678bf4acfb1f2831215f921539f7235d84b99f21202998cf89af452c5d96c5)
(br 144
(k 7 9 0x132651132cd5f35176950b92025cafd4622685abcb959a147d91733d1a2cd2b32cfb9393d46c59851c4c65cf57aff13d51ae616a519e6190b0a697bed2b59923236bf32c59a774f14a5c97a2e4ff4ccac4bd6691bed76c5)
(k 7 10 0x7cabc8bb0c57986b326a3ee32c7226599f246cb98ba943e51757b142e6265d90b22f13598a365af49b91789895abd6628c42b1d8628c2be26b30b789d0459947015e8b309959aed8b2d11b9a9f246e2ea288bacc29295a64fb59aed8a91)))
(k 7 11 0x1296284aa6cc58dc8453996242a7246cb5e890b1490af45e98b2359bfc4cdfe4854a14f2162be42368509942ae44c96683a458a13d8dc854a22290d0d334ebbc1471b3ed9e808f933c26e36a319efb4e867c047ca029d1337c84dc4d9e19e9b80a8c276022469b7faec0a19ad364ec045b891c0536bb057d0d1b27536cf90bed7ac7)))))
(br 98
(br 120
(br 150
(br 87
(k 6 8 0x46c819de2b461a356711207171ee117526aeb315759af6b71322690889c868224448a05216184853635c4c59cee2f07)
(k 7 11 0x22c92a6e06b71de5c97acb1035b8266bd5cc045c97b1365821e268b1137ba07175984ac9b81ac489a2e4ae06b361a5c6588189b8ba5c9f899036189f2068ba6c1fe0677b0d5a12b8ba5c77a068ba744aa6d721365cc0d070de21d171309b8399e2e5137bc5d66d320e8190113e4d89f3ec0c3ec1d726188197a9d12341e765ea7c92acdfebb))
(br 146
(k 7 11 0x1a717445133fc2bd36659770f0ef448a7aecee4a5365fc0c34e2e14abb878bb7f87b296075d1363bc8b6589b6184da2d661214dc041bc9f4d94e45d6703698819eccf21eb31de59a24808b3ad8ffaecac4493b3fc40c4d6643d9e9b57a340bb59ae43cd66af87848d3ebb17621f2b57acdff3d20287a2e9d8f319ecb938659a72329626246cb13e4cddebb7f9171fe3d8f34ed4b3f2767fc8e069d)
(br 154
(br 94
(k 6 9 0x2e485b2c45d72b3029d3d1f40c53c1c90a770152aec486068384dd3ca7242a2a2e1620f0321690acc93bce2eaf)
(br 158
(k 6 8 0x3cc5a8970fabb34d7222c79ad44edde909f55f0b0bb06d5386d59b4d724853b57849aec57acd8707)
(br 70
(k 7 10 0x93a44b98bacc83826e9f074ae06c316629d364454a4cca72462cc9ba7c5d721de83ac4a520677a9d86d3206459ee1ef0b6584ad2e4dc044dc0c8dc1d86b5045d66f3a78c334cf38089b0b58b93b90acc94bbe0622f2b0a7699360bf17599174f22e2cd6a26c8f3bc90a2eb3aecee162174f4ee0eaf)
(k 7 12 0x2ecd31a71730c2ee765c91761c0d0b11f888618f24ccce4855ebb13390b4e0e0bb9da943cd7669ae4af858af3cc579ee45b0c448ee2993626e0ed38b8a7a772129e61c8c26da622c9b6195f178181e73f5caecd318717262253318da2f030f35d94a57c2eba7d))))
(k 7 13 0x2370714e5a8fa55cb54d85e9f44585e9f54f452d55f0b19629d36579de29c4596a9b16a53a8aaf59c3c0eab59887d5155e1673b2f453b3d7216acb29c7794e51566af17625c4fc8ccf658b550566b9878a70bb34e9eb930e0e2f41f4c69d8a7918a75e89d4cddebb0b513ebb91b2cc310b4b93b5788d5aacdff212421de7d1de48d674f5c8b33bd8621c2243ea757661bbc95acdff11))))
(br 105
(br 150
(br 129
(k 6 9 0x41cacef27640a52b30914b84ebdd3f131028d96a89a6c839365687726d6ac318629e9b3be7e4a56645e0eaf0b33b93b266564ad130f74f4d8c345c909365dd3e0eb9)
(k 7 10 0xaf77c4432c26572b38889d2e626f71665a895bbd0f57848d6aef61867cac5a8a0cae1eb30ee2ee9e27656ef5c8568b35acd44dc8436837a14b55992e2159f2b89c044d91330c4e86f5a84ba6ca7aee42b94a84b976b915a5db0ca7a26af77894c4c245214ca2e2649b254bb5aae56707))
(br 158
(k 6 8 0x1730f204f91f23e6229d077d1622b51371969d30c45d66b97b8af0daa521e32e2eb9275f214e77b0c3696a21653a7ae60f21)
(br 146
(k 7 10 0x3bca2973032161dd732110b2430139901479035cd747c88d9239497245d67034891b1662ce0648ae64205cace4e2e6430125226c3bacd7303236083215cbe56a8d1de1ee02545114044dc8e062d52109ba2c4428b034dc05f29d)
(k 7 10 0x3e5010b980ad42ccef1ee0612ab980c8440e22244f99c88985cc5ebb013e56a2d4914dc29caf36a04296a7aee0eb90ef1de7b818b9809037cd76427d16248858c4c2bc9f93c445c91747ebb015a8912525c9b440d72b503dcde068593114f26cf236ae6035d90a34619311de81d1461a0630caf93c056aad))))
(br 123
(br 150
(k 7 9 0xf316e20267ae57acb04a9171361898a54908c38ba5d9644c9588765bfc45e966591795ae566b51e610297618f330c23de623e268b226479731759abc2fc40acd5e618cb12380cad03111439114cacd724ac9f40cbd10e48d2b4cacdfebb)
(k 7 11 0x2229d0ff2e566b50cf5784594f0b3ec5cad56603b92eb959ad59646d17172b56188313aa723629ccb20d3aa530c599062cd9626481274bf1f54eff14e4e91f286a74f8a1a9c9959ae57721065c6d4a489453e48ca44468fa52945236a53690a48c855e09121d669f15e45d213e5871b01f5f3136588ba16af15b1359a3d6b35))
(br 129
(br 90
(br 150
(k 6 9 0x44c7fa6c3588b3cdde2033f4d88b9e6931729b83abc8991b8385bcac8b778b93fd36c30ff2624bae5de29eb9838ff27536bb0b91363dbfe222764cae6022e53744c369774341e52b3)
(k 7 9 0x30c90abc27d7225d864fd0711b9d9e6f9579f4246521e5722e51b6192946c2567b59936b957a344055e4450161ab45b93e538f9578aeca51b242aebfd3626cff136c32527f8795cacc173017c84dae52959abd1a2227b1372309b80be53b25))
(br 93
(k 7 11 0x12548d14204b99ac8411b98c95222941ed225297246c633ecd6435d0a50f9a2abc4dbfe42bd0b922345244f644448a4288ddd4a2a2ff9185cc85f29d083b0e5226c80a7e4a56683abc8389977936c34089913eef2fc4cacc92a9e9b7f880a2283abc91bfd3a49415e4f9ee5653e0e7d30c2cc9f9593627d4f83a65732d)
(k 7 11 0xb13e48da8a88a442e6ba575223ec8b30cb94288b244839f2853e9693e45c9294ed125f94f83db4da2e4a526f6941d7b21122028dc6baf9908f914a59a44488b9599f321468136f942c857a2f43d9373f202f94ec94899367797a4ac45afc88bbc9b9f8ad43d2124445bbc4a5868b9b56624c6b26c49ccc5cc5c369028db0e0f2d)))
(br 93
(k 7 10 0x7fc845794aef2cc529e67f9de9d0af3fd0a2953abd1de7c9415447f8af294f9a2c453a09fbcd727facc499324ebbd6a514a52e44e88527572f941c48d4e0fa9f1fd9632d66ff90cf44d90713394899a7676225e6ef1e6b3578b3243072763abbd7217b23031d953ecb04f937671974f918cb95acdff2d)
(k 6 8 0x1f245bcc9095e7ca6c3fe428b84bae5de7cb2c4acf35c9fe28aaf1218391179ae44ae2232e42ff9e8a4a6ca2abc730cb4ae02b93fe5ab3))))))
(br 94
(br 146
(br 129
(br 93
(k 6 9 0xa726260bbc8c95134acc29cef7f93aa5121225194e889608a8bfc30d1566af1295468a0c3517f88b46d290c790c047d9335198894cc56a48cf92953a9b)
(k 7 10 0x89112b526e7fb0452a46574a17c8d760a74515234e9454c56a35c57a32a760ca415396cc53609b7cc855e1217cabd3a166af35c988d74e98e9b5a853abcd760c044e9de1fea2c856613145b5c46c9d52a6c3fd4557acd6a166ff14eaf2aea7a5659b5d830b))
(br 135
(k 7 9 0xa319ef31e61df1b2754a3bc3ce8ab3578a348c4053aa704ed2646cb10b42acdfebb26229d2744de624669176a517685c842ce1632cb35dcc5fe2953128c29dfebb1fecb2624c5feb380ad42cd5e2cdae196d7808a714e85acc2cca385b2c6590b59aedfec1)
(k 7 10 0x35caf0cb89be42749f232a728d9629c538634f8fe51b2c99bbd76ff19e539460d2528a73ebfd76112a757bec7f8f98990144de647c10a9b98c047faec5c91744d36cf7d85ca8cbb19e5da6c26cb94e84ea6d9e5dbec518989f31f4d84c51251a469b5dbfe36c7)))
(br 150
(br 93
(k 6 10 0x11b206c720e40606f12364050363ad48c94587890a8b031011df4542c3d36af13e51899598f1080cac91d3e1e2434f81a153626c3c9e2991f52a32cb3123202a8cae1e81a6d6aff)
(br 123
(k 6 9 0x23cbf57bcc1f2bf7f85fc6d7217256c8ccf89a8c28a618992310f132e5462653523287a2e1466b89a155e2bc95bfd6ab316a5199e3e85aacdfe19e9d045e7a857ca8d72cb)
(k 7 11 0x1370f65ad4c70cb909213e4f3638cb6088b16a9b0af5f9ae5ccce0640c45d362bc9b2e5470778a74798f3638af78b3c16a9b89856ccf42a6cc1031eb6974d88f256ff5989b2744e9234d94628cfeff65ad61e2bc91a8c28d971f0cb4cd2e54c35a544d972659d5460b93aa8c9b6386b57c4de218257acc578995c97ea315e275ae8b18e4e81ae9f2144de29b1662cdae2266ba74c74dad60701)))
(br 120
(k 7 11 0x4a453d2b5997ef7136bb15e2bd9e2d4a52bd77070555397622d462ed6a2ec67a6cb32fc3da9d4a29ca35c85c94e4fcfb3d41ca287b3eca55f0b242485766388b51885d2d3f1179f917035a8a340c538715aa3e90aec4cd462d5335dced4a107518b533d6641e0717578cb22e8f8cea331c1f4858babd7215ef30a55fa8c8b96ab332e4f01)
(k 7 12 0xc789bdc54d1f4c4a5a892931e06b514e579ae8381f673137b8f72ec2bd46a78185999649d4663c4c5995e518d72be5244d8f0380b040faa76b8bb839291293db5c2169f6b8d753b0450d372e5078096941c44b054553abc578fb2d536bb81881cdd1b0a55154eaf196598cf2954657c4dee1014dc0c304f733d4640537130854d8b92bc9b809ee23f015d844e029b67bed8f21))))
(br 90
(br 150
(br 123
(k 7 12 0x18ec3049e56b95d851ae5a618f013e45caed867713a34d8e3fc69a74359269189322d12c74a8c307751b4d73130f931caf7990f44463c4da68f09d909310897f8b94bc852a256b93fdf2cb15e256af0ada292b1347823606c30892bd0a81c4d8e0a369a2e53e06899ac69aec87a26cb21e8bcad724ad271169592b65a35feb3)
(br 129
(br 128
(k 7 11 0x10e69b1c5ba268393177b0c24c7b1acef578d3132c363ab451477b0ce61dec3126af63acc22529398891167d4eb5c6b83eb5d45398a7b0c77a1f3144d8e4ecef0ef91b5d134ea6c3bc8d358d31df4b14659cecbb3b86b3bd5a2bc9d932bb2cc3b9667b958c32cc51cec2cd1a699ec3be763be9ebb8388d25e51d4ca7894c86860ba852347583db491a0e0614395f4f7ca7536b9)
(k 6 9 0x10712ad70e24452a9b18e77a0e1deff598c7274ff4d877131a1a6c3d8f98dcac1dcea26c5f4ca77075caec226b720ec3172bb3b921172bb7780ff2151a75af330bb59a6e3062646d134ee0f29))
(br 135
(br 93
(k 7 11 0x12af90f98d98e9b095909f2545239592b598f92cd96ff1661a72b32c63923144974aa6c4d899255a6b3808a8a772b276389234da7c4d9a6b38387b07f95a0e24495274ee4dcec69869975368713a5b536757c9112647504c9366f8089d27c757cceddeb9)
(k 7 11 0x1071e6838f30f930b4ccb99a74798cb7cc7c31de62b64aa6c28dfecb7cac4485362b697638ff136c725651c3e5735b4d9d431e5693598c70c73e51e59abc59b5c598ef2ce7624cb395ae44e8b35c9291664aae4aeb1cf94286bd4d294ece69b699231ae5cacc2869b7f8755cbe44ec4b966995cbbd9701))
(k 7 12 0x32d2b3bd07196f91de898bb45df212e4d962c32cc8d877c6d3659aedfe172bb1371380b1c778892629b4ac65c5df21ccbb088ae576ef2cc2ed72172bb98be60e4ac224ad77a57272622cdae0ef4dc8c779674b4ac77aed73070ef31d86275ae246ef0f64db1d731f2564e8b35c847e6a8563c4e02d3))))
(br 78
(br 124
(k 5 8 0x2ec9b09b639771b22e80a26d309f1dca75c81febf454d89da8a9b5785ba9e6703)
(k 7 12 0xfb2ecd31a61ff5d878bb78a54405a635c6999727574f3879e3171e649cff5d9a632c3cd36bb34c69a7d4a3ec65bfd83211a634c65bc64632cbb222d3176f152887b2cbeb4d82ef0d35c9363fd13448bb26e4634d82c70a71de164ac7f9ae7726c890b788ccc176bb019f8ff2e485a6c4db5e463fd1322669a9c4f94e2dd1651b5d8303))
(br 158
(k 6 10 0x10f07da9d821cd1b3fd4b2108f176b9176ff878bb789a69f1fe43c61bc64629d8232cd30f334c9b2eccba2c3d4aef0b9809e2514f1216538872641e5e69b34d7629d1ab914e5d92185bfe1eb3)
(br 70
(br 174
(k 7 11 0x3fc23cb969c04798a52cd970f14f0314a609670b1e2166cb8782cd730142da642d291ae5cc06067710f40d6611e65a956223c81b04b385857b04b380cac8798e69a16207319487fc3d03206f15389fbc459c3c4c5e22bd730380881a94f958a6c11f2780a168d8ef8791b263298190f2669d92998c0de23ed036388dbc442d670f31c2ce5226cb385c0dfe89)
(k 7 10 0x43c2cc9b4994f0327e7f9318784da4c4da9ea781bc47fa1e6984db1e4246de31f0b98182973169ae4ff909350c181cc5e301098c861e6989b22e79a94c10d32bd727face070b1726391731cef254808ff85c861e1dc8916260ca458a622ccd76089dbfe430b057c857301819210f38bc0424d29899e665c3c4ec3b93f4dcd60227e9b94c0de36d))
(br 174
(k 7 13 0xbb30cd31a6932bc2e57669a7ca726c539035da162bc4db4c539373f809ec788f1778b70f6a7818af1f68190f40e029b63a24699fe7d8ef34e1624c448eea781b0434d3e46cf143dde3be0613703242608d340d1b58c5c45bce16a5236405a60c74dc0606f9)
(k 6 9 0x10b3fc40536c718e779011fe5cc2e430f0ff539293fcc7448b724c9f2ec2e57669a9cee3e49895ec70af7fc2c54d5791a7f294dc0c8ba0640e6a32cbb1865d997017792926a9093f3bc0536f1))))))
(k 0 0 0x0)))))))
(br 120
(br 98
(br 146
(br 78
(br 137
(k 7 12 0x186f91864d8318fa9f65c3c8b9de1643498df2126418f70d0635abe5e63e536af0409ec9b13394a4e0e7cc0c538358f6af20e56a9dde29d2a196a72b53ed30b78690f918a0c362a1a53316a5397e7d7c8f352a2c5fa428b9298183ccfa4f54731abc4594731afdf2eb)
(br 117
(k 6 9 0x21ecb19eb92fc65aec5d96e45c842ecc32560f1716d2962a3cc8f2b62ef92562b5ae2dcaf4bd21176958385450231c1d7f03)
(br 127
(k 6 10 0x18c4ce56ef121838a726d073e441e66ef5baec48e1e0638dc1e422eddecb035abc83aedde41df2d325e9097f03)
(br 147
(k 5 8 0xaf2dc77b3cbf0f945dde5fb0c3bcf64795ad30b74a899b5df2f322a24c4fae59ecb)
(br 157
(k 6 9 0x3e457c34839078db2c4359627caf3cd3383aec23cad32e1a15e5cd2d2180b4c6b93e1fc319ad21579075b9075d99e41cf933d7f03)
(k 7 11 0x9593645c3c4d521838cf87b2c99bcc86a2e83b4ca5a42137073e4cf5fc0c48e1e4cde645ccf17ef3818af19656a9da632c83891a7d9625429e66f979aec3e60e23e1a8bb4c2ec9b798f333cf7035c90740c3597665895be50740cc6ef0f386a0e41d762eccb26e1e2b47b25ef381a0419687919e62d5218ba06879335fa2d874f))))))
(br 87
(br 86
(br 82
(k 6 8 0x44c514eb4384916ceb5f86b43c9d95b8b9e65b1e6eb89acc3ccf23cd033ae5e434f91250f3ae268b)
(k 7 10 0x17e3ae26891e55d22e79a2675a068112b52d8679a0608d5ad2c9cd5e2628f1375be483889459134f88b52cd377848ebb298190740d0f157b8a0643eb71359827b718394789acd037584e4b65a9d7130f383a274720e55e2675cf5f27d2268ba060f72377849afc1c45940894d6c571ac46a4e93135995b0938988b7988121c545fa267b0811e4ba46ace1b45))
(br 134
(k 7 12 0x4ec5f8ea678a5a268d20e89a44c67b1162444898c8d889a58b1958898997e8b619a62fc4dc4d668f06b4d9762249b41cea123a7a269113b48c1c456269b31adc5f829d630f2d4439625fa469e2c4a52d44388b5897e919d853d3c5391f2b05d58a6c52afe8a1418dd7ca0d2c1ec934096645d1c448b34dd6e26f3)
(br 62
(k 7 11 0x4ad2340c515474f5f3130b33ae4243d039a84dc4df2851d648dde43c40a931359853a8e14e5b3ae7b137ca3c818a4c4d663ac11b4bb68eb9ec4df2f3272a59394fc3be973512233caa1ec6b24d6a810fe52d6af9486da44ceb1645052275a04a3c865a34c9b3bc5389abad26b31134ed665da7e7b07)
(br 70
(k 7 12 0xf340d4f4f16647cac7596658a6c2228bbcceb7c89b2c606d72024050e908a5225624450f9ebbc8b9de8191740d023bc23d4a3dcac49a24b320659a6e923ae4209b79d1479a375b1e63cdd747136147a5bcd2675cf5f31309b28e61aee9e27b1b7f89b13629aecb39d89b29c4a6363e517a5a4e2626c4dc5c5d926a3acdd707)
(k 6 8 0x3bca29135cbe491a363e6269f0eb44883a265f915222242fd668f52840c67c1d022cb0759a442457e90a949b2d)))))
(br 105
(br 86
(k 6 8 0x9b294eb599e44d8c3295de3fd3e7f0eb809451fe0629e268b0a5a281de8a9b3c8b125f3109f52cecff0d)
(br 83
(k 6 10 0x206953e4a2891a7c344aa1a2ec91a789189c1c88a0283891a3f4b46ca2cad0786886a448b89a3c7c828a561a09b98c34b6a62f96b8469e486a447c9f626cb)
(k 7 12 0x2350d07f95a2e07f83a1acb37a5446d1f03ea567643bfd969f08720ef35d88f21af34593ea5048d3d3b2067ca1b454d83e4fa9f4281f60ed749c21a7f9fd2a45a6c2461a48c89be4fa9f65ac444d0a2261d6537fa1acb1d7074a83ca3c4c4ff44ccfab8f9a29d6854d88f1d707529030fa1165b0708f8fc3522b3)))
(br 93
(br 82
(k 6 9 0x11721d1a1d69510f219694f07f9697f3b86c1c1e5f24bd2d296798691645d0710f0f5991f0a61e4fb0729d2a2067d276a2c357ef3)
(k 7 11 0x1d67fc1c75afc3cc1e60f310f34f4681e60e3da35860f6659f49f93d8d92a18c3eca4f243a35fea7099a074f12b3b8391b2368720e8dced96206919967d1079683eb2e4213383cb51b9e97f3b1231f290cce0e2cd96877fa7c3e5039797e1f33d2067ca1aa0a2b2f1d6bf2e8eb3e44bd3b83c0c3ce62255214be770d5b8839fe75cac839d7211d63fd1b46be43e6761172f98c35969b))
(br 90
(br 69
(k 7 11 0x4f9370f3ac4f879b5d4e2dc59bcccb15b878cb97bad368d1d6618cf3adae24f1124698966679d70f658b33e43ce1e7cdb4759673d899f424e263cdae618691d51711a3ac05370d08aa62c33ae5e43475a050e40c599d640e62164fb4907598c3451d3329e623ebe626ad)
(k 7 11 0xcb1662cd970f049c3d661375b8bbac938cb19639ace1e11756acdd7510b74d86ba6de6137035989326d862dc255ae9b20e28a8756acdd73f044d2644d4e2268f47cff4dbe4c60fec31d632cb789a4c7fa26a7408a7039bfd4ecb1e63fc7f6596e9b4a93f1b))
(k 4 5 0x95206b717ea5126468a3c1c8fbfe5ab3))))))
(br 134
(br 97
(br 121
(br 151
(k 6 10 0x29c539765a88f579590f7394880fe5d2fd653a8114a77091398f63f8f74190e1cc9b1ec5f9367f21c7ba0ed22ecf73baa49885d2b2ad8a93735c5668e80cac87c4d4a8b)
(k 7 9 0x3dc45d134584891345aa5ee69cc41625fa460e3dc7bd6e2e07b57848a8b4f45bde272d07f23e6e5f83fac4bf6b863296afa8e8b89c6c5fa064fd161bc8f6988f28e912b6a38f953d155e2fc5fcc469a7f4513f2951634c5fc6c418e33f7cd64ff2b))
(br 139
(k 6 7 0x9b4b883cad5e49d4b45822d635b8da3c95a0e2b27f8d8af11545cbe0246c7f143a2abeb646deead)
(br 67
(k 6 9 0x10f2ed1b176698f98d91353d45226f7889ec43d3a579a68da3c3f9ee48d2f28b2b5791122691cbd165043fa1e5acc43696a3e4ff598dab416656a2e4e15a8b8d845cbdeecb)
(k 7 10 0x27b2b46c3d90f4d9968d8ad12e4e97456a944b83fa74bab7accbc898cb17e87c1e5650cb71eecb20669c1c29c659fc8f589ee1c498ab6271baf98c36913318b12b6a3c4cbf458d346c51e425f9ec7183889c6c5d88941d5e226af13697afcbc24c8d6e0b52a4b145c3c1fd528988b58c6c5492ef76592f1fc5292fa2abc22e621372fa2aa409e8b2be267bad55a75))))
(br 90
(br 101
(k 6 8 0x97254871ae8993b33c8793a746b8afc3e2621ccf93a2c348ea21e4e21c955c8cf09767d4c3189777c8dae22a8b10e3aa5e271b22256843e571348843a5d72f7)
(br 121
(k 6 10 0x23c9b2cc9588b0f745cad4e4d92b07195a1d6745176578bb4a8af3dd66b90f7598f926c409ec9795f565f252e468b09ca3656b357c4c579364f415b5997c54acb3d16d7)
(k 7 12 0x21e76af2ec10ebb5c95e6b8bb40c85a0642d0357d1459c9cd70f759859d7c9b57c4e227b0af4d84ed0eaf3dd668f1ae2bc4495f134997646c9dc2c4452b0315e1d517134dadc0eb134d8f728b030754dc4c44c93a7743ac8279ee43a368ab3579aead)))
(br 139
(br 86
(k 6 10 0x26d2eb3116d7126599363f8f321eb35290b2168895b42cf7a1acc9194a59bce8aaf07f1e697d155e1fdae55c1c4751b52e25cf21e66d0f729e5e799e517451e683a5e8f93b7b9fd4ad3)
(k 7 9 0x15eb327621d72276911fd5ebb1aed31134d8af15e7bc45668f1664d9ae35d3a43cd745848ae49c915a5b5c3fa6da641ca72fc8788d3797e3fa6c2ccee538539c50e1bd36b95d8b320c9b08ba588122d22d728296a731310622d4e5991e082b311e59cacbf408bd2347522a5d4dd155ef3))
(br 83
(br 137
(k 7 10 0x1229e936cb13d57bcc2459625e22e7a3134595abde6710d317a97658566568dabde73923697857cac48c6e822bcd325e7a25c34a7459a4672172529ee421e62948d3dabcd3a2c447b90f4593a35d2e246752b298b5c36916a5698abd64a505ecbcf39583aa6cf391d155ead)
(br 107
(k 6 8 0x2b418e36445230eb2f56b4c0c72387923073a9b3e3612f438eb2369b2c9194b9591f2972327a9ca2b2b6992b8183fa6cacb4c51ccfaca2e36f3)
(br 152
(k 6 10 0x439c57633c8f69c1c41c43cf27bd3ce24ac6d22da6f31a6ad0f35d838c1c488daf369ae4116951e6795b83ce5e67939879e44fa5e8799e34c67c6ec2956589707979b4d5a9b)
(k 7 10 0x40d0b48c40cd39590334e46ad09b162a91635b1674391821c9c9e46e7b0529e4bf3d9242968b438f90aa46a2cf2710f652ab656f316e1773d26c488da1d55f2b798bb34c59a065dc44b712328b2b57871698790f71f0ef2f5dbce9eb9))))
(br 69
(br 121
(k 7 10 0x4fd0f0859ee80d1656af1ee879452442b55249c3d5f1309fa367f569521fc9157b5c598a967867cacb352815a2ed15072b57857cac5799f1b4bdaf5d1a65da1e2cc36a8acf2ed4a3dc71033e8b2b7ba0c4ae8b01578b72bccf6b8b708acb5ee87abe274f)
(k 7 10 0x15f0b40c439ae57c4c42d4a6b94189b4c15da2abe061313fa6da72f14f8991397adc4d8bb778ad5f9ae2dcad89c6c6b8d321c69a367bd7e261772342c2be8a2ccd73dc0c5497f13a7c4415d97abe67c6c91c3d360d6d32be48c6cf743e260c63a91b67aa48da2687ab5aecb))
(k 6 9 0x2cc38b4c26cea2be26b71132cd2e42c26eae26e1f135791341c5e8af26e772f69ab42e5767b847e56d725e8fcec4d95b1369b2c05997536b95d88f8ad2e65e9b6991309bb3cbc3fa8a48cad5ef3))))))
(br 150
(br 97
(k 7 11 0x3fc79a630305794a6b2fc8788bbc2b62b01053e232145931818b729456e22af1a645ab5de1ff1132c90840a93575692b525e6af598959eef312e4db2c2957f11131818eaad54c4c5697617d5e28ea7c845895a3ac6b5797e8106997cbf4987717d2e6d8185295ad307595abc57aedde12195abc1268590a2eeb5989325c4867b1b077a88be1dcea7b12169a6c438e2bb1214bb2d5307)
(br 139
(k 7 13 0x8f89c4434dd6779ae0f769d5c57bad2f2667bc4626ad1d66b875acc41afc29e8b26e4624485d5c45bdd6675abe26f31ae297135790325c798f340eda9b97217a9148626af4d89717e1ae2642c6b48a42af5984a97289a5c42d7289acc898d6af05ca55134295a9b6985452a5f8b314e7657972715d8568ad4db4c499365eabc1e66b2bce2bb1132e55e2bd1e2bc8f44acdd707)
(br 69
(k 6 9 0x223030cf88a16ef14f1d72b1d695c2de70102be56f3809278589f57c79abcbf7b92f446664bccb207110d67bbce9f13)
(br 153
(k 7 11 0x34c778ef254bd83aec4acbf8d8bb83a7ca91e635ceb65a063cccb85877bfe361ae933ac4f8cf54b2c7797a32d52d313b4f8a51727fa7cc2bb83d8441d9e3bcf341da63cceb5f8ef2f4b117a9f1076baa596206eb1d6615ba142a4b6ac29534dfe34c54b2dae1a72b40e27111ae7592b35ceb6586b9135e9de971118994a6ba7da6ad)
(br 62
(br 167
(k 6 10 0x33c975493ecb176f340c5992f6987babde611e4bbdd97130ef44d5e136255671f44da61525993e919c576818d332c2f6068590c1c0d67bc4d662a4af798f76593540c819972125681bbd7711)
(k 7 11 0x2b5a6ef12b26cad3ad9679c04699de2bcd33ad5a4ec779d44d9214faf59626caf2cceb79c2c7b895abcb3798a90974faf47592b6992b4bacd96166972bc3a97ad317aeb56c4c778753ce27111114d4445522bdde7527634e26bd4881c5115d91b659a689bbeae15e8590848abc9726ccb27e23c872f6ce9dacdd707))
(k 6 9 0x2625cb2cf30b365bac79c543bd6e1a6ff2e59679c2c3cd5e7b939166cb698bd75c4c5999644cf32cd21578ef22757485a625c9ca6ccb093579214bacdd707))))))
(br 138
(br 131
(br 94
(k 5 8 0xf332cd309165bac15aa56997615aeb65ccc5d95ea71665d89b6984db4c38aec37acdd717)
(k 7 11 0x8bd653505aaed3e27eb5598d32ecb58bcc45a8cb2ed3e34caf2d4579d6c359861abc9daec6ba9ed31624ec5f579664abae2f6d061d46569a84d9748f1d6858b830ea32b13394a23211873511e1d6c342c5eda9d16a6187fa62a7166c3ba93335c54b0e233d1e669869a6d86598d729cb515e54a1ec3958b315ec30fed328298bae2ead))
(br 136
(k 5 6 0x528d32fedaad0c33ccd33d07ccccd37f854ad4f334daf1f)
(br 121
(br 137
(k 7 9 0x618c3578af3ad0f45887a2cf7252af5aab44895e2bd16bd08f29cbf7b85aab456aa4bd5783de9e6f1ee8f0eb4697a514b53ad5aaf45cac538c34e88da9d5e0b7759ee57ab56a43d4f11e2d4eb57cac9ec9c658ad57cbd16f9)
(k 7 9 0x29ca52a49eabc9d0a757ab45e8eb59853a95ee13ad70bb8b96aeb7cc7c15f17256b34685f90b170bf42cad3a2fcaf17e97a6c19e8b2be564cd7eeb5e869b0ca2abc4ad8657a2c2eaa44add61ef2b57acc57af55b01))
(k 7 13 0x226f917644dd6bd25634e2e099c4d168bbadf215e44d16eb34d7aad04a8c324d530f958ff43c5a94f2b15a4ea7c9e95ab327a56aa45a8874bbe426d2e7b9d6bd8985698ccf13a9f2764399e21d5ab31fe9595a4daf6020cf53cac679ee90a2c27a569be56949014ad9ea927a4688b568b52b50e35d9ef908b5494e2268b4d88726d5abd97b2c3fc2d5d6f98f8bd0a50aa52d255a4cc3ad17495ebe6271b))))
(br 158
(br 136
(br 137
(k 7 11 0x2bc2d646f734c5a8d3aba672b1a634e0e16ef734d6645c8441d4b57a3629c2fb0c8b69bbc4852b1e6458873cd874b57825cfab3121514fa54b2cc307d90a2dee2ae7d15743b0ca29453ea9da60fa9730c3fd2e5391e4fb4e66f9)
(k 7 12 0x5981ed667d94c2c1ecfa5a9a72304b9eeb35a9de242bb17665966971965a8598facb4b89f3e43eaccf35dc7c2be4665976efa7ae4578af2edf24cd5221f232474577b0c698bb4cdf248457acccb166bb242c334c19c9d5d9a73383894a56bb46c61b4ddeff11625c8b9984a9deb50faa98d87ca5c1168da1cfaa9618af7989faae8d8cb9089f10ea9999f5a6d7))
(br 131
(br 144
(k 7 12 0xd32bc2d6c2ff3ac4e8da2eb0c25cbb10ed3538b329ca96190b19c21dde4fc6d355acc45d9a6759862bc3fcc3b0aa4b53a8af34df217d0f12425c7fb4df36116a699f2948bb25d7b396585492ecb12eb315259bac899d6af1524e8b34b95ec3429f49994e2d4c3186f917a34cbb4a93e2f52e30d3613abd75d04ba30c26c933ac2e7224c9b12ecb0afa096ab313a4bb0d0ab9)
(k 7 11 0x1fe5caeca5c8d13196618c36997612ecb2ee3e89ccc6189b0c34d89dd4596971233cd3661aee630f136659d64ac5dbbc32d7a2bd662bddf0f15e5d8cb2ee1f4f3e87f8db1b227570af89c3d4e46c549673f1524fd667d5a83acac5acfd0f0cb3ae1eb30bb87bbd8729))
(br 137
(k 7 11 0xad57bccaba362bc759670fa9af49ca362cc61c6c55d2655d4ecb87cac116af599a643d86ef1ee75a5e22ceb3dd961d6b714130c8b879d64ae66cb4b8a769be4618f725caf266eb46c7588b3a97a30ceb94ce56e25c8b1f4af8a929e973790b4d974224fa2d66225d728510e2ce522e43e52e7d5ece59721)
(k 7 12 0x13f14e1f56a61cac34daf210b5659a6ef236798cb3cd722868db2cb5758ad1527cb0c2a65625c91ad4a72a48b90837926ad08b56aa5f2cb6b895b0c22cbb61add1b13b46d2e4e96a24c5496a56a5dae116a927586cb77c3c5da1e8d91b7f8cb5c9d632c5dc6c12ecf65ae45b91b94abddf0b))))
(br 131
(br 94
(k 5 7 0x26ccb2661d4cb90b4c57a2e99cec4d99632d2e5d88569cc4658cb99a2eeb)
(br 78
(k 6 8 0xc3909ec1dec347890b0d3b3d8b930d97391361ed764cd9661c44759171d67d5794f197331264dc5d723ac5faa443ae58685)
(k 7 12 0x25c94a2e9daec90bac30d2e5d93330d17759e447d213d8eb2e4e23acbf17275accc342cfc5897e0d72322317a59292168590abc45e4223e99c867288887254b142b4c4067625c5c986bb22eaf34e9e30ca722e6194ebb296d325ea5ad6622cc6593f3ad66485869713b3ae2e618a730e7e10ea730cf2bb0a730d17ba8da186b12cd0ad32529094e485864e53f52d218babc909174867e21d2157ad6da8d)))
(br 136
(k 6 9 0x2c52f2fc878f3579a76d17669859a5cbba785fa764e34daf1f1164ad0b5791747d2b6986bad4c345c85d3c2ec85abe9e61a2f6d468cb1972710e5fb0d3aef)
(k 7 12 0xf91a65f9866b8d377a142fe0643cf98f8952fc2669faecd34a8eb5f8bb7bc7c5e93a2bc7bacc9230c61ad4bb17aaf3884dabc57acd0b1780bcc5894977875c84f78f83e97a42a55213de6226c6797ab98589749cbb34c58566eb3dc17b215cc2c599524e9627bc3e02cb))))))))
(br 134
(br 86
(br 133
(br 87
(k 7 10 0x2cd0728244cfa2f4c75c9d44f9664e4f36388b0931751a064746990751cecfea52825054a256f3acc54475661ac3793935d6e2623ab37b830accb947546b514a24c8b9856624e4f51328e467588895a475d2474f16717a191345c899597b87b20c935fcade745)
(k 7 11 0x970b11d68ad3166c70b37bad41178ed5c2c56681d152e0fe9544d6a162b35184a9fc246ef899d58e9b18e34c53bdd2e1fc3693b3fb4c48d3153a2ea313651b1cea28cd31d44b94663bcc9918e519a7174a877b2d6ab903c9ef1722c24e7f8bafd4612aa727c8b28a36a5c4f91ea317a41e2e9d9fda61d4bd1e68b16644c794da6469946598a3a192d4c55979c5d8ea5))
(br 123
(br 105
(k 5 8 0x22f134ec751014b8ea45d2ab914e89b0c1473b4193b2d85e9872f444f33591145d66a5)
(k 7 12 0x50c8d2a4294b92a57f1b06b17e264ed062dd114754e2957f0311357841b1c31e5a51656afa188aabd52262b95bbcc8e91d0a54c88fcf5275ac442626ba1c5e2650e5612e5a95e2bebe8d2a4b779acc49e2297893c449392d88a2f4389889cb52f7981ec8b54a6ea1afe36c313b11f57d1b13167275a88d424849152cd6b274384aa5c7c92eb55c887947315141d662b508b97c5586cb))
(br 138
(br 105
(k 7 11 0xeb131453ac8c28e3e2951f3fcec276a0a95622969da95471723e4dd3f1374fceb410ff3b0b15554b3f87facc5daf1b1093f83ac6d4615ea5a8c35c9b98896d2e127f8bc1c538fe8487f5295e4ad862469d9b44c6961753b22cb4a7a95ac9fc8b91f53e469da8daef30bd3ce62425312bcc322e0eb0951b5c9d97a8ba968230c4e8ff3b116579ae22d8652bcc359366b88b2354f172f6b32f)
(br 147
(k 5 8 0x1250754ec3fc5daf1b2cc8984c449d6517139787f1463fb5e36c313b8496a4edae1fd86cb)
(br 91
(k 6 8 0x21e8b1e689a369731c3ccfe21f133cd16d711379abc4be1e63a4644d0f7984bdae5fa2c659fe36c3)
(k 7 11 0x53a6c29e5e32cfe4be8ac31863cd4e05acee36a330c6598645946f33f8f349b5c7992f13665d5d466393b08b1867f65d063709029e1f2f41d861370f09b5195f25898c38d8bf0f6459271329c458fec31263f916d718e1468f29c7f6185392713578a32bdae8d1164b8d73f8a723c7f51853a8d1357a6de75f))))
(br 128
(br 121
(k 7 10 0x4240eaaf958579373f97a77450bf818cb4b98e2fc96c4d5f5f07b1ac7f6394552c539662b34595a768724aa29e55f430c726caf9193b48e06b704bd153b959458f83fcc62e11f4a8a392ae451abe46d3)
(br 101
(k 6 9 0x8fa46a30c3a2a4a1233fa1ca35ac9c6183acbca327697a28a35a8a392c3c4ee8a48c519233fcee4ad3)
(br 146
(k 6 9 0x22c2c646c72bc4d95ea324e878a0c3c77d2e46c316e599234e86b1fd8e14e35cbcbf579470327616659646a0a6279a589da13235891718647d3657c8d46d3)
(k 7 10 0x8babc8f8d6c713648ca557a8c9d8a38ec0c4b98e5784b9469b4252a1e4af28d4a23b3f0d7090d6af5aacc43cfe21c6b5788726c7f1ad8e45c8bc8d46c3246116af8795b15d1f1ad8e117275185a86ba2abc57a4c578bf52a8c4ba46638a75ba6e064c545136439462874b35ad41ac7f63a95872f))))
(br 143
(br 105
(k 7 11 0xb1097a298f1304ec963a2542aa7f839d525848234754ba9c5992eb1a2a6c29eca0a7919d68a20e91a8cc79285892644d0479a0f1709758c252ab912e29d2a1d41ee972522e53a12953f853a54849d459c9546d713e5381ad626d4b91b23a5f0a2ac52a9b296d709b58cecfe638aea5a49c950909326e969dc5d46a5)
(k 7 12 0x3cc8d9e6931969d07c8eb090f98dad48da469d659fc5a8b935de62c5135984ea551349c899135ac6d969711314ab159b1c2346baa40b12764b097cc9c9b899e626cd72e44d90e87c2527659091277cae4a535e36a3))
(br 158
(k 7 12 0x799867f43c4d9ae59a5c30d1a93a8c1fd864252a514ead310f15ec3958a2abca332e462629195b4c4f9aba8c48e96af15e1ed464594316b2f4d94310998d7d970f89895abc98a470f7983cdaeb52128eaa43a89b4a8875ad0cef8d93141d231236ba548d94591bcc8d8f344e5e1e745919d5a6a7)
(k 6 9 0x6596713166c709731de651996b912751b5c1deb36388d51a941de8b8783e64e753f848dde8b6388d49d46c3)))))))
(br 90
(br 101
(br 123
(k 7 12 0x12f4ec8fa5eb74d43d99e59c9c4a88b26b093891d44c84a4e2a62761444fa12f889f45985f4b9c58625ccf11ab35ccf44c88723c97d85f221d9e42d3511e67c9d666525e858b0cc62630ca1da4b31613acc64e7728a8790e58459a6498a2a714884f51a971c44992e6787159a65732b)
(br 141
(k 7 11 0x2e411ec37ca0eb114e54c93a2e4617aa74b90f8389b2e4b177cf428e0e24b092c3137cc7c8f89d92ab906f4aa6ddf0b1164a89b136954c86ba2731226912a64bd170909b4c90f5938c5428cb121c43887388933ecf61225c8707f95a55720e6a715377a56972a68b12a3888b328538cb5322a8b9a83fd4c8b54a8daecf)
(br 132
(k 6 10 0x4be264541c50ecf9187f8fa8c91845bcc43937233be5e0f63f92f3b21c4b9de9b8faec127312829ac8c91c9602495398f8cf47c24ca798c4e7b0f2c28fa2a4753522b3b9e93b58451cf59f27)
(k 7 12 0x24f0111d9791357d2f3be962c4958951c4a34dc5451a270109b1314d986712665e476733d8783fc04b112b6bb3e4e8b20e6793919f1d5d92f09b51c7cef4546bc1e9628cc327691b5c1dd9f1d22b138788a99f2b14645a2a35d9e651464b9de4e9d))))
(br 107
(br 81
(k 7 9 0x26d5e22a9b84c8c4ed9e4c5230ff3b33e03032024962a22a9ed7d4e2dc9cc263f1311a5b936224247353dacd5e56c478ff4b24697a6e1225ecf24a52e5f1545bcc44844d6d072a645a9e7a225078f852e2f41565258a832a9c711119ea545d4e28ba241c4ca27ab09952a18c8b45d13270e24a81d5173d53aa59f1b)
(k 6 10 0x4049b19e47c3db3e2233e0eb3081c960249d1b136b758b0c4b95e2551619e9ea2c5987d1c5168708b5388b59a566a22a4bd2167a2d520954bce315123818af1fe7f010a98dc7d3622d6ef3))
(br 89
(br 81
(k 6 10 0x224cf0439c443aa48d5388ad3d1f43d7613d38cd492c9d9f090a2c7e2647de6f713242d02468f729c3cd079d88d22e16cf38867cec33e774349c3da768d06b80a6c4e67645c2d12af)
(br 121
(k 7 11 0x13b2a50b18e4b916849ac297358a91748c67cec55d5e5667f2b47e020af2ee768d11657a13359ea1c1ee7e4049aa4b154f6129510f4589329c4ac9f0b57c4ca795b53d1e44d0b909138f8710e2b908f85c4e56f7)
(k 7 10 0x5f51547c809265da552144c4055e4a849c56268f19e8fa164767a16c4f4f4f642c89cf51644ccf19f0b579271161163dd7e7a1ee4f1311d49d9f0b7bc448188742576578af12e42d5e9990885cc4c310b33e76af4267b07)))
(br 92
(k 7 12 0x20ecf23c638ef678c785a6480a161330142d8e9b04ed3c43a9ca799e43c7c42d2b073d84ac1c4aa6c3588da252aef4caec8393206b97a66027bb0c0a75d9b45da5444b1c578c74794f5f468c70c663a1c5da566a08f67a5447b1e164dbcc8fa4e2371f177073f8a1aec52912f7389072be160bb3a93a7725536a3)
(k 7 9 0x1362bc98a6e068985799f0392a8c42ca1c0d134dadc4da16a1a5612b3d93645abe261372f0714d89b9ac8ca5c9612f30a75b82bd1e4cc2d262dc41e12955d986085abe2661a3c4be0285903112955da648da4625e2611b4bc4e3e13197c0c97c8e0224c98c0d232af1385add36ef)))))
(br 82
(br 81
(br 95
(k 7 10 0xf713292b3e765dc0c265725e9434ac6c8d83fcecf38093b12b1b7b84c92b1b67895106254839da6576a920246e3e3cd1312b1b8aa6c41cea46e2e236419112771b4ad74a2a7644ca0cee5a5948998d0d330b)
(br 107
(k 6 10 0x236c325a234a9899e68d89f45da71f24a25aa918692cd5e7011863cd1b388d341c59a6e4b15222929e622e062a636cf)
(k 7 13 0x50e3ebb0eef720e7f063c5d12a789f83c2c42cc2619092652a5e8186471f42d8e9b0897b88918e9b29f078fb4c2bc4dd1315e4f91f5b328ee617b883a169f1ef0f13e3790e469521bd371f5d90b0e34f09236911494c24962a65084bceb29b176859179da13076784b64a8d19e9b42c33e76d31e63cd118be05120d64ee5a42dee4eda7174249ca2c448791732d4253613b37c7ccf69c9562b3)))
(br 121
(br 95
(k 7 10 0x2bcc728e8faec3dcd4264b35da6c638f62ccbb31c92263172ea222772d1263d95e4852d5dd143d8931ed8f314cc2c42cf72ed092161edee679f4809eec3b087d1eec3888cf59c2ccbb67cec5d9363d9067517667cc4b3c0532a9)
(br 107
(k 5 7 0x22c45a6a4da5c45abc61a2a1fe028f89922d9ea9095928e22a63ed3)
(br 89
(k 7 12 0x10f33c6f12347c8fd16b27b9c4438a79c69629e717bcd421e79ac93f47e429b14f6794f2f92137c2c6792d4adee404bb33c53d774b186f79a847ac51533c9ca229a88f8ba56f7469134ed1727689a2e16c7296899ee256f79a9014851329e95bdd1a25a95bdd1348616af10f3dcaf8ba12195162027721e8fa1c21ce2484caaf2426f5d8989219da65092028b678879ee45a3d62a9)
(k 6 11 0x49516af06da788197d25a1aec4d9863dc85a564db3d2e0f677036a1e713ba9c3b87b21cdb072da3892a9b5d84baf4262bb83a566d69885cfcf712685c4c7b8f769a3d8eb9))))
(br 76
(br 133
(k 6 8 0x485131760aa9b63ae4639ee30912b313f8e92d8987b9385798e5d9d68abf052d76951124dc85de1ec54a6c9892a935fc6c4b95e4844c4febf07f9d92198a557707)
(k 7 13 0x5c97e8d916236bf7b8a72fc9b17e5798f2580c0c2fc3597f2f8082a636bf7bb0c939de454a597f0133c7bc458e22b0733d52b325691a222ce0e1064ee068dafd5225421d8e41c9b4aae410f4395e2fc8e96406427bacc31ca3a3e953f8952a688a0d52bfa18968bf9293b90832913472b2aa95792a5a90c065f0317e26e5e4ee428fc6ddebb))
(k 7 12 0x2cc97166af1668aa161fc6d67b4c4ec87a588733cef22aa74ed094a90f2ca6d3be5ebb0ef3a97a0bf27eb39da12bb1ae59b4e3e30cd38a8a72fc9094ebd858b935c5dafc57976a717644dee87889ec2fe161ef1122642c67a2cf788b1c859eeaf598779d492c5487c0586107368fe63ae483a4b1542c4952a25663ae65ecf3dda68f))))
(br 74
(br 107
(br 105
(k 7 9 0xcb212b725e8d9e62dccb46cf3b0a9c5b853c8d4609b53c8d1779c0422d6e498cb23683adcfe45c8bc6c38bcc4dc954f1516e519418da0e14e84adce2196b30fe8494eb7b0883a7441d6253a446596e3da0e7f20e59a8e4b1f)
(k 7 10 0x3cc494fe49572cb08b65a0640c9fa2de6b710759859c04cf0fe67c6c67a2de614eb10f941cff1f212539171514e45b3d96a91662cca779996970f346e2a32d1b4042fe262dde61fcbf8dc56120f64dc044da36cf4c9133cc798bf8dc54818a926e36cf45879c553d226819e68dadc1e68b5ba368926d4ea3))
(br 92
(br 76
(k 6 9 0x44acc8590b3fa6c1cc7f85844a7c7f778750cf3a8312e90b404aa734daec137238083fa6d7641c5fa2616246598db012ee122fd072168fa26362cdeea3)
(k 7 12 0x41c34e12b71a64e9073de12cb22e3dd0124683a7612a31762ecd3798d31e69711334d235b92379c04518a3798a32cc9765bdc1fc9b5199648d2f79aee137517e6592e13a79d3d763cca38bc4463883b2cc70f941d2332d3aa30ee4d8b728d1283b4e3e3cc79b1c59a8c3c93a3f87f47d46d38087f0555993a2759627547350a69b1e665b4d763cc8d8febb1363fb4c5d99669a759f25))
(br 77
(br 101
(k 7 12 0x22cd313a519a64ba9c4b88b12fb08e2a72666246d0f41e12bb17624a7f69a1e2ecd313a96a8e0e1534f612bb14ea37c84ec245053d84a8aa74bc7c2df315d9071de978dc2c8da5e2ec8da16a35fa1e0a787a2c46d4ea334c8f94e978988dafc6985e9fea614e971e67f45cbc5d92e1fda61fc9751c7e131512e46c57e368b5180e64595e7a3a90b8aa648ac957614e9ec6c92a763acf)
(br 89
(k 6 10 0x1e69734ca3097799f421e972ede634c679bd471716e679a65d8d31bd47250cf6383cb3d461cd2d11554e625513e2f9e5769920258976678cf8893f43ccf79a2c8f962498a3147073cd7709)
(k 7 9 0xbb20689a4aa314f47d7669bcc48d1f50d7648d46b709ea12bb838c722297a0e4748187fa9cc636bb4c889a2c85b1c80a3e85a5c24e364fd3b81aed6eef0b71321fde6a98d90b8198e1f48e88dd4c8da0f3d33e62995d90b3e445e1684c1c41e1655d2589845a2f31426371511722d1d8db3d46bf)))
(br 132
(br 101
(k 7 11 0x41cd301c66b078da9c879078daec244a31d4a63e67a28d7e1533b27ad383c7c93a3a9891f16698a3b27b085b95297286699465b952f921eb39e8f95fbdc479273f83895269cbc879e93b2dc38cd443b4e0e264b74d43dc7f9dc9d7f15)
(k 6 9 0x7985b9de86bb04884ee373d39c1d76ef16223ca313b6994e4a23d611ee5d9634f4f5e64f51512e69ac45191f4961ebb83acc3de0622aa38d8a314628cff3b0fe7b22b1b79851c6c3e5529abcd76bf))
(k 7 12 0x146bf22e06d45add62b332c2dd76216a35f8f729c4ed6e89598a7275971d14e29c7cac5965f845ac463afd662fc5492e3cd16b30a769b2d0e01ec8b54bdd0b51afc448f734c1b56e8b58acc858b12dca92fdee92b2c2fd6e599a615285afd462cc974ac4c5eebf65a9d2313)))))
(br 94
(br 138
(k 6 10 0x44c4dbcc2eca34d91a4c89a8f729e56af38a0eb320e8d89b245e6146216af28d36594cafc4886987f459c428ce2a7051c2e62994d89d2442ca6612cb)
(br 58
(k 7 11 0x5dc1c44e12b715e8988f2dcf328e12a70b74d8af13a4055e9b79898a6c9151afc4e85ba75a62442ea753648cf92170751ae45d972116a9274a328a97898a31165149b4b9234c547135389d28c97a2651a6c5d946a1cc54113b3d04da5e3e7b92367d14518f79ccd612cb)
(k 7 12 0xb704ba9d72f314e2e612cb14e4e8e22cc6794e4eae4bf79880c25973519e4bd764e8839e6af1e683aec67a8d4e1522dd3a20eaf31ccf4ca6c26d525793af31f28388da6d9ea35f8216a7242cf79abc2bc9b79aec14f459e826de74530a8d661464ec4c33d46276269b08faecf7246cfa2c259665)))
(br 146
(br 101
(k 6 9 0x1625cb4c97aec4da8c958ee404f34dc3c8fa129dc1c4bca0c3d365f8d349d3f1521207f43cfad7146878ef26eaf095889dc25275f8bf1dd72cf)
(k 7 11 0xb710f28e0213267cbca38e92f07726e46a384a26a714634c469a6a319e9b1f55e4556e26c61a3c30d36b7136a358b5c3f8f322ac32ed322bc619fd1e236c33cd035b84dbcd03206456266351afc3d8f330cd34796e23693c7d4616ea32ed3e3cd0323e1eceaa316e3d90748d461eca38092167b4c3d89b51aeceeb9))
(br 138
(k 6 10 0x13644adc329124dc6c619a70713644bcc618c35b84256e3fc6c8da272f5194179afc848a93cd86cb061995962bc458fec30b3092457e99)
(br 154
(k 6 10 0x84880a1cf761a9cd710e4bc777985da0679a9cc388ae45c97e35cb979853ae5a60fe87cf50161a3c26c6324e3e587115f90349d1b23f396b885c1c7cc4572a308b6b94e2e4f78491b28d0f3dd86cb)
(k 7 12 0xd732c2fcd74c879b5cf6186bf18679b5d6f3f2122fc8fb2e7646cd314669c7daf070f328d7e4259632c54bcdaecf089b2d2e424d7132b967a0e4e42bcb12fcb9798b92fd6f3f2065199647daf07a09130bba7881d3d9eb98887b174505965f9f230cd783a44819e62373d538b7266264bdde41c8fd053d65c2441c9b14677849863cca340d13888778fecf1df071213dde63dd9641d46774cae6ca75)))))))))
(br 94
(br 128
(br 138
(br 121
(k 7 10 0x4ac9b22f0912b57c4c7589597536cb04bc7dd605ac9e56f720ea3578eb33c8faed36b312a2a54a45d362128527671579331679ac249975afc3f9461fca36989b49d4a1d4b35791f23e7f132459add6ad)
(k 7 12 0x2ec26a93abe56b308f2cc9a9c67a49d33147135f85fbae5643d230ae53c4c47cad3649c6b2cd5acb246306568984cbad7e18e9b256eb568758eb45cd49a959425319e8eb5f91f117314d93107f75d655b5310f4d9d72b65cbc51857cad661ff332cd762569b4d5962dc99a12bf06b5b8b54266acb16e4266ab3758ff424eb11722e7f4d9d6ad11f7587f4d6127fb2da707))
(br 154
(br 96
(k 6 10 0x13343e12bb0af51909798196129d1f49190e7ba948e85984a5576a71ee5186b4288710f4bbdcfa21e83c24424d6eb4aacc49c6513a8708b538870eef74b9f61227c8488d5aa8dd6cb)
(br 101
(k 6 10 0x10f23849238ea4e0d69727dd67d1476102d662a34d845a8c43d46b5759c41f4b54d91f43c4fcccb57588fa1ea35c8678fe93a1c4b966f71d699a4ebf1723290fa1a0ea31524e90f10f2351cbe1285)
(k 7 12 0x131539365fc0c8495e5cc8c5fbac2d4859f9a642d032ed3f1765997f3b5288baccbf578b3216a312a51b4d722ecd317e1ad6669a161221243d1f5aacc99a12bf75c1c12b238485d96a2d5d69514a16b1f4d88557a8c84bdd6619e9734cc719e6393a9513a4aa8c31cd615e6120e6f51a15722bceb1d68b9c42e4eb99a122e4af1469b8ba157ef3)))
(br 142
(k 7 12 0x699ac8f29c35835cad6a2d4959cceb4aacc2cceb166c10b34b95e639d6ad3584db1c2d4eb59b0431d034d97675add2a214a72cc4a94aad51d0c17257916a719e45afc424b53d94f91a6e0616e9512a5b946255822544ab04a32de46a75d89b28c6b132bf75cbc265d63dc5fbbc33c519ae9e2fceb99c850a1163dc8b539133dd2e7d26d6acb)
(br 82
(k 6 7 0xbb146b90a3276bb83acc899d6216eb216a3839e6bf0c25987f3aca3578eb2870b1161ad37130fe35bcd8ead)
(br 74
(k 7 12 0x3fd130b3459a444c5da66862ccbf0bb4c9169b798699465d89b3fa660f310bb30507599f42654628c4cbae5e166971413fb4ca383ae42ec7f28cc7a09e613675adcef978c711ea326cef1a6286a7c4d8e599de6b2ec77a0e7fba883a3e60a8c698b72cdd62e49b5198e6b2ec839de5f9fecb09)
(k 7 10 0x8389b79946bf0a398a123eb2cb922645ab432c4f946bf26ce21173156853cd67bab435acc899d6aab2cfa32c75cbd07146819a6485974f4cc5b9469792b3bd9617eeb28e0f415c93d1964d8fe2a69b759f4a99033f8b309b35c0d461fc28753919add6ad06b598a35f95717eeb206a34d8b72bc75a5c9b1fe8f8fe3ae5e2fe06a35cd961285))))))
(br 92
(br 131
(k 6 9 0xa52542bda6519d469996a18d347899858cb236a312ad38fa74578425174da14a5255a6cf196699462bca33a85fccc759a66f4253a42484abc4255e4db4d9e2bc84a8d4f35)
(k 7 11 0x43c699214cc2c0d33acea954da3a9ea8b091a65788bce54665869a9485c8c42d465b9961dd32eb4e835c8ca514ad332c2dcc2b37b8b72cc598ad9ad2e47b4c598f94bb2c32c7cb4e663e62e295329d15e51a9e3b131131099ec6e165988484f6129b8db3da6212cf0998e867cf53584a7596ef))
(br 86
(k 7 10 0x254a51fe758a49854b07196ef07d1a651c5e0e31cbf7789728c9b659d42cc30b2e26f70f714e7bcad9629ddf1d14e07b4b9165190ea721242527438a3146699fd371f658529fe264565a717758d309b69a666234ccb4f6127f09b2bde6518a365a9e0f15)
(br 74
(br 119
(k 6 9 0x1d4a711b85a0683b3c65894c258226e5a32c4da663abb20e274b58d8c1598b533c306129d659a641c46e3aff25e83a361971d46ec24c87360c25773d)
(br 101
(k 7 10 0x758714dc5416a911768da6e168492f4acbf236799a69b8acc442c8dc3d367585ac8cf91a6b33adfe304b3182f984cf41165ac543ecf5ee3acc14251d293154e88b1167d1164ba6c438a325d371553c4c4f5763a93a3ac9ec266a5649ac24699fe75d243acfe3ad099a89b8587f69cc62b07)
(k 6 11 0x8aa8c4da9c28e2a75a741fc9d7588ba129d33c8da7675a1335117a484d9fca798c55461d684ca475cb43ad095dcf46994e1329b4d433c2cd31d684cf45396b495dc556707)))
(k 6 9 0x10a5acf483afc10769a6cb36794e4bd0730576ef10742d9e5d9133a8cf226b58e90f10994c1c5fc2e6acb)))))
(br 86
(br 146
(br 119
(br 105
(k 6 11 0x48d074e9091370753a02791334e85b22d4f130b25990720e5961859c25ae09f24d0b7109f2668b26dfe1fe0f491164da061fe0e593e88b21283ccd1f52ac441e528f96611f3347d4a425ae95)
(br 101
(k 5 7 0x22d0f011ae2127f35d3ec1087849ae26687619331af0f9191b133849fe0e9d)
(k 7 13 0x252af31c63c7c4e8af3f889abc35e968b538af498212c13e9ae8b9987d80c0c31e660f9998fe9d182a70af5384a5113e6267d4e9ee9609d3d9fc43d0352e5280abc80b1e5610181a74c74d881a1e43d0910e7cc4e669d18e16497933339f4639478790999a3d82b118291c0516c327681a3e4985b0fa8b084c7e762274745b1d62b3)))
(br 128
(br 74
(k 7 10 0xa331c49d1d63cac459464258ef304d9fc93136a79889b3588726c9359c0c9396e4ed1d0d6ff5992321c3f88326e3e59a64358fef363bac10781d2e6252cc78f96624c7f136959ac8f18f1f5c879b1c8ecadd6d3)
(k 7 12 0x49d162ce0622c9f2cda64ac8b63ac47596e20675ace4ebf1d6698c316251b4e2e15e699ac69982b10eb9b936a1a8c98afe062fd8e2c498a3a891e434d1657915675d0bf758871d617e35d151d95abca3598b30fa59abc49d3a4594b5194b57b0e2e20e2d662c312341cd6af0fa12f4dabcd61ad7eeb09b35926b381884bcc5bacc1fd1e51b0c47a5e5fbac48d033ae9640ceb97a6d8e81))
(br 101
(k 6 9 0x16222d270f0b58fbac47d0ea334c7fa4e41cff3f8d70fa9f22c49ace1e455d61670769cac304fe2867f0638fad636455d6236ff23f0913143a3453a2a8fa6d46f9)
(br 107
(k 7 12 0xeb34c9f2365185193645b0e1e255a613669bae3e116c314645bcc7992629546eb34e2b17095a561e7595e34c84a8d62b318258907304eb4e8c10fea30a3918f660a9c52e729316d8396d91a7653032067581fde61276d75c555e1d624ef324eeb3fc54a1936a710946a4e40d36b1518c31d6a309f759e6619472708b79adc8194675a6d3af9)
(k 7 11 0x45d03047b0ca334d62c71465789b2dd3af918e518af28d26538459d7031260c6a38fbe64e5bafc27cbf759031d6b313b529d611f1761a8c59abd1a0eb59ad481966a320624d134f9f259abd361863fc0cb52bceb5b826d62b31465c8a31154a6627f4d91775a55a707)))))
(br 138
(br 131
(k 7 12 0xaf4dbccd3236c3129698eb6188588775cc56a3cd0b34e7eb31ae35da634ceb2bd3234d13539315a8aca62a961cac25c54abde626c545af1b42d460af85a8d661531b6189328cb3052c5d84a54fe9b2bc57b0c2bd46254fed7698b30a33f8eaa91661327f69a54ac89f52d244aa5e3fcc5d717)
(br 128
(k 7 11 0x30c4393b8492b8b8a961acc4ec9924e8759b2c15e75986a995895b0ceb63a2f2f0468af30d3ba2aa656116af2622bcd311e8b95b0c6991e8f8d398a6e2e2fc95a266b127898c32a4d395a3d8e45c3dd1e57c8c5292e7b98e5155957857d1dd72b14675c7c14a8f1eeaf958eb8fc9d66f3)
(k 7 11 0x25e79b1d2b236979e6f91d661822e5f5523ab31094391b21e7588da9d466327d371f7c86993187a6c21d6aeb30e56cb0c32d626889e614f1b34cf31e6b39f8bf4f4948a997a230f9594943d1f0a8a8cd38d85d79cc62e32c4bd464be12eb097c5dd64cd96222659fd872b1862a59622d0916f5597c4c4b9467583f92e57d2499cf6562bca33ac11649c267b2789bcdf2d7)))
(br 142
(br 128
(k 7 11 0x10b0eb59cfc5a8c394859ad6772b14e30d665fc0c53a6230d1e4ed661527d23c69accb71707bace8a3dd6a77b2c40cc730c63acc40952eb3c8af31c57c0e2613b57c0c2bd6a52c5d4608b9ad36c71466392628d4ab313b5a8b331d32eb4ad0c5f863bac63b0e5625c2d66663b0dde12b5126c2a68a7d1821369975d0ca1899a8cc6061164dc0c4c56a52b0e2f2f)
(br 119
(k 6 9 0x30cd30f9b090325e89a5eaa9d12a8996729087a5596698d389c7c4a49d4d8cb24d7231e2631d7f0b1262bcd35393a24c4e9e459afd0a09d65b5c8da6cd34a88dc4c4d92324d9659a556b3d)
(k 7 11 0x9d759eeff14e31a76f911b94a664cc6998e57d5e16166cb7b83ad3abf4a4f7818a926c4e9335398c0facb7b93b3b7c8a32a4f71470b2162864dd45f2b98bc4c8789581894c0c1d68b30c93549a7134e850e3699cac958cb9993389be42963da362d4a3a1cc6530318669a06898c322ca334e6717538d34ac4bdd717051a9cc62767628ceb8bbe63ed7)))
(k 0 0 0x0))))
(br 90
(br 142
(br 128
(br 101
(k 6 8 0x47ceb33cf71467bacc75a267bcac3387d7b92326291cbd165999f211334ba466787f2eccf90824d2e4ccccd6ef)
(k 7 12 0x2423ae06d7176ef14619f438184ac0dae10b9acf481a269da1644ca375a242ba6b579d72b226225464ad1f3ad2b4359b0461976518c74d9172ec679825bc0d4e22ec33adae2dc1ad32c31364fccf4a8995baeddf2f0ef1032f358b333d1714e59867d3c3fa6daf035192b1664cddebb067a8dae274b74dc0c23e561accf6bbad2b25))
(br 107
(k 7 10 0x4a9668b865982b322ea38fa24778b0b2ca33052a28c77b2d722e46590345d464da564a9d098c3d964ae264ac60a4b0394859b0481a36a38ba9c5492a484ef65887b2d6627a44cc44aa2f2551846e6292a544489592a8e06cf)
(br 119
(k 7 10 0xcb4bc8dc4c5d996266f989c948d99e46d328989b30cbb979092748590b678cf4ec8596b90b311b5caec4fe3e9b4c848aec9b5b88f99f2321eb31674324d96176b732d3a951865d899c3d9609b25cb385b2c8496ebb9d8579864da24659762ee42b91261269b6596611259a6d76954c8cb4259f3d)
(k 7 11 0xf759a348fa6c266428bc2c4f4f7598cf19f0f92859a247ba467d126538934a90f3dd133112659ae64249489044cc5ee2e49b1ee898f98c7b9255d84dc4d2544cec92b3df248475c4c44a2a67a161fc9d29cbb7fa5444ccf3e825267aa52a911f6625cbde56cb))))
(br 146
(br 78
(k 7 11 0x207090a34f89b4a89583a26b9049d867d45851a26eb4f87d2e6062dc5c96ea34a90122c1ee0640d3f79a5536d71433acba41c9499f0f9a83cd6e93a5479c1c5cb3e42cb0d76796e49881add3611e7d26d863fd3b2657648c43e470141c8dbfc6189312a9acce0e67c2596ef)
(br 158
(k 7 11 0x42484bcc41d7620ebb20e75b3d3eb908dc1ccf07d458ff8dcad2acb0cb27ef333c5899e4d94f2b4a84d59eeb4fb5c43e6a2544acd6122128790f808bb176eb0d65da6e0f353e82e47d41d36bb33cba19624e0e6920e6090f44d1641d5e7d26a41e7e4051357ae441e6b0946acc30e0e2edfe2be2643d011134ac468a1862369b65c8c80a1e89accc133c5d89b57c1cfa19630d77072cc65b3e12ef)
(br 70
(br 182
(k 7 11 0x12125433d2a9093b52d173ad46b32423cc5bc0ca35387991657c848393644a8d67010bb4a833aec5bc0d122c440d3659c8602ef26a1e6a720ecf4a90f41d0120f1719e80c0d461370358b5c75946778f98a8bb1f259a8ceb8384a65677a4295242a387b2c28d9635ccb588ef1f2cb498a30fa8b08194abd4f13)
(br 174
(k 6 9 0x1d7110eb4a9670f1d6909661471b7cbfc4c61e8191f7fbbc40d6221e81cc52a33d72d727675a42286b33be8a16677a074b28d21988f312b4b4857301)
(k 7 12 0x212f32130321275a528f93faf94514557c8426aeb608a357a134b80acc19d762cc19e6abb67a2680ae44d9864054628d3e146cf2970181851a9c51b3d662c4a72563ba0ecf4ab5c3fd07454cf1168dcad2a40494a2a80a2d661168fa2a873cccf7cb2c658952257625e8da0f03678b32eccb8f8c30b360859cee0e4ed6f0332e02ef)))
(k 7 10 0x17275cd49b13b21e81d3e6a40536d71f24044ac3e6a22cf94db2c57a36618b330d82176ff1630f40596ef1ae658b310979a9c59c1c21e0258b5c84a1ecb9a8cb20e41d6289ca44d503588cb3ce43014d89524289a24306065d996b1083b0cbb32d6290c05df6d))))
(br 128
(k 7 11 0x44d0730484982f313f45e5e3ae0e4842966b51889459371779b5c4f46195f2b4683066a2be764d8c11d657d14b6a96568d0af3ae5633ceb93cf5e626d3514a306624c53d13b75cd6128d83acc4da5e2344ccf5521524d4e33d27a33e56798c183a3566cb)
(k 7 11 0x9930442d133ae629518222687226f3348c1989d644cff3ad094acf41828d26a3051b3d598eb44c257070999088f95c4d1b311d61665d4d50e4245d4d9314260e48497ab32b89cf52acb22e41c235823ae233d598c1444b6c1c19f07166c146cc4848cb2ccf3608eb3cd0988cf52ad7))))
(br 138
(br 78
(br 128
(k 7 12 0x3cc5dc1c79cac2edfe84c944ccd330d133cd5234cc38b8c395b04153336094689895a6495c1c95c95861529921261933070b790c95d642475a12952128f89b3ad1ea979afc7fa3a4beaa085496764cbac93a569aa1d3e212754ec8f97e47bcc17f1d95a6552cb0f332c26de73f5492127725242f34590732d3e494c114683b4c5187f34cd64593f4dbce2ed7)
(k 7 8 0x27cf91164f9f3250b7928eb0b7758d37fc953ecb1f22dc5ba7d0a60b5c2ecf3849097588b214c116e47d3725898a742444d4f491fe44d4e3ad2795c959641ccb2dc83b044588b4250a29c79c25833d24e4d8b1698f314148de6f95bc95ae95))
(br 128
(k 6 10 0x92a3430cf354875a272f1d72526af3638518cf45d522658f2f8eafc61907495d622ea911a8b79b5c28d1a11aaf12526676bb28c46bae0e5252b4d4519164292192a35e6b3)
(k 7 10 0x5251b2522e28cbb34e6222e9d9d6bb28e4a5252534c1febb34e4aeb14b42d3b8ba8e5a9513345e0e152f728c979e6c713f4ac3f8cf5d947174ac1e6228cb331c599f2710eb31ca34da4e9592afc46cf3458f3598f322f0714e45c444ad077990769b0445de620ed33cd83314a8f91f2b30679238ba354629c9b4ac469470769a564ad7)))
(br 128
(k 7 12 0x17f0333c2a626262bf8186d2a48b61c5c5f8a735cbf1af271169b90881afc4d89b5fb1c2fcfe23e3d15536bb4a8c730c1b4cf4aaedde35c5d90351986bf54a646798e3c97e2cd17166cf518eb0794cacc67aec35cb32fc1ea64cf81a2ea34ac944593e368958eebb4a93545c518ef036b9032073519e51976a9206859d62571f5da557ec1)
(k 7 10 0x45ca72242ec9a20685aed12112bb33e36ef14e44860c0d9ed70599164aa9c7ca7417ea381b3dae2fd1f088afc44a22954caec4a8bb5fb3ddf251174693622ea3132c78589945c9d29da61869d28cd36b9030f695a764db4c4cdfe81aec5d863c2c8fa56bb4c90b2ecd367c4433da612a995dc6ddeb9))))))))
(br 124
(br 98
(br 90
(br 134
(k 7 11 0x32c227114789b28a88a6230c9cc4cc68f10ecb8d880c9447986f31fecb8ab4c03ccad9701a28b712a4b8751e536cb98898a6c8711298c4c618f35b898a6d96b19c90119661a273156c3c30d6e4d4959876179861d859649c3d8ef1d1133d8d34789565d16222bc809e64c626b332c4eb0d5af7)
(br 142
(br 103
(k 6 9 0x3dc47b4c24e231b15a83849c4d078dabc22242c0cf75984ac1c852367ba3da625cf765ae42269356839a36936593144c56c051eeb)
(br 139
(k 6 8 0x15e77a0e485371b16661a3c8191349a023acf7598f761ab420447d45d61d681136b96992f4863646c4ad614bae43e93154572b0a3deecb)
(k 7 13 0xad0ad5997643cf73ad964b0f75997669a7c4b8eb46d1ec311149489a4a83b0c57accbb818ad32dd61254453713243076991146ccb7b9ec8d96e404cb4951b21e81c452a46c40df6b721ecb9094313156c6d2510a1164dabcb781c462647c45c4c5453142c6c53b2dee630d33be362ed03838eb1d70126eb35688d9730f12a29e26d311e4b92aeb1d65cbdd973b)))
(br 138
(k 7 13 0x47cfb1a611b79a9c79acc8f57858925808812c5254051e2c48127292a3edb2b7588898c4064a51622877f8631d669a3c2db219288788bfc889631b1254ad624065e89a36f34da3434826e03254451e0eb95912445254d98d6e49418657a3e564bd370144de69d1358083ad0225e67bae035346eb21d71f3ec40c4cd2ad)
(br 146
(k 7 11 0x8985c9fecb9092115e4dac6368d1073d91e9d1013d84d9fe8998cf35b8b907b53abc16f45578af5cc051a26c799136790718cf3809ec319e6b74e92f2631356c0c2635d47e2e80847ab49d13656cc626eb)
(k 7 12 0x87b2c98c6c21e8f9c90f3cc8f9f71bae9f444d025891311367c1c75a26cb081a372fb0a02f32484bbacaf2029b242b9428bb2ccd31eecb23c7b2367b9038998c9397289bce228d0eb5d9865793644d071035c986938d31a6873cccf89c44f641c79c047b92710143c4da71147a7477a024d99661a5e54d1b8992f44e0623f011024e5514788146d964055e4c59f1375823eb37598701069a8c4deead)))))
(br 84
(br 117
(br 101
(k 7 12 0x1192267d1ee898cf8dab423e3210a9b5e91b3fd5b1512f126cf8b8cf8990f19f130fa25cbb17a282062e6f1fc49916cf9b84cc8ca2cbb3b33d0f44c3c89890c7d458637bc5d1e1bcc33edff3d0aebde2e116fb11f13a283f99e8b34cf79b8fb7f83fbee371d)
(k 7 12 0x5357bec57850bed9e9b11faea3a8f083187518c95109335cb38bcc65e1af1744e7243d5d3dccf0bf91861c05ef43227390fb89c6e6a1f68ba869d2271b1662cdee22d7f5d23e7d8cf89ce63a44c47cdc54d3745cbc458bf7d9871b8aab4047bdebb1f808ad8991f1ae5fc651323e89c6c89d162af3))
(br 123
(k 7 11 0x21d16b310e10f2fc4d16c31336993d13a86a1d8645467c748ec650d13a4867a8ea1b13458ff43577111762b4a72fd871b2322754a4651f46d8689861a9d1346e2a22c95abc418a73d8af45c4c9aa621170f1fe72c386bcc46e3a9e837a2c86a5c899e65e91722e6d06625c3e768f52831a3c7d17a27b5d3187322a634aa9dfe46d133cc56c5431a2f1d26e44dff3d08b8788b3fc3586cb)
(br 105
(br 101
(k 6 9 0xa2c6c8ba3b2121b0f13b9e88dc5e3a4ec8b22b1786a94458bd4788b45ca2a3a86a9d3621e4449ca233d53d14fb1309f9ba1e27c8f8a856e730f86b5c908faff)
(k 7 9 0x44cef0ef44e6621a2dc4d4e8f2268e877c3e7a18737186ef13a9ea1b133d91327a53a668747c449e89543e3a21a10abb26e7b0f9c861c7430e6e4cdff3d90c1c3e9194053a28a539af194ae2a136a730c4e531adc3c4d9455392b619416bc561af3))
(k 7 10 0x4348e8ff9ea0e8da144c4a29c61af311d8d87946c8da1a8b529fecb0957d92b2fc7fc7c43bee22294539f6ff6591917e8ca0345071579870d79c54839e62273b33c67a145fbcd3a44cbf5688c97b1b145808952fe32f317e4e626ad8a84a9eccf25e8997e7fab428f61908fb29cc3a8c1c6194e29e4219e9517e90a5ea77d8cf1164da9cc389c6e3b03))))
(br 78
(br 117
(br 146
(k 7 11 0xb711e2f56ea10428c2af8997f411e63cd7f0102bcb730d65452fd422f45b95a35de68115e3ccbd5b984798b75e916204a296e47984c6bfa092f11f2b0f397a6cad16e22c3098d1e4ed4579afe031515e2a6ff44cac83b8d6615caf56f21)
(k 7 10 0x50c5418cfb0c71357a148ca2630e2a44d152423eec31d319152668ac049991713081d863a8abed7ab70cf46e6a15e6797efb16e5fa2cc38e8bf17e458bf61c6e2aad2a244c7b97e8fa27019a85fc651f44c6b91e4d97ea2c062af3))
(br 105
(br 71
(k 6 8 0x92a1a3cd598a91923b1310f8ec1ea26124a3cd258a90f9ca844ac9b8a88c9362b2c395c55e683c04227453e9160da87618ada374544d4f11)
(k 7 11 0x1278ca733d49453d36256c35394114f016bc540fe9b3bd8609b86a328144495c054f45136484c3778af1444e4fa459868733e2628a9b3bc2be2ad77988db0d33187390c31f67a30caf2ee4b21839ec5ca5677861abe260d6928fa61c4e3615f2b2029b09ec4501a2bbc8ca2ad77986f30d3d10f61c741f55e61ce60e85))
(br 123
(k 7 10 0x29e2229d6ebb22614e873d8a72fe3646c43445c4d0f395681ae264cd3946d4e5f98d6ec32261171322653906c3868a729445c4c18c358be8b89a3ec38a8c31865cd045fa2f1114e5f8a75785397e61a08bf29e23190b7106af272a72fe8215e5fb0c8b88c4c23d5e20d86176512224b1865d9254e2bcc35fc068af3)
(br 93
(k 7 12 0x4854e618c39aa4b07087cf45cc84c60d677abcb930e2e30cfb4385c9872111d61c3e0e4851f24b073ecef8da149e98628a8188fcf48fd662a3be42c324a43e7a90bfc7da1e818c33bd013ee431d31840df6af14e92bfd7ab717e17f45928539de5ccf50d11177d161e28afb07b57986a721e3ed1914501a2a6ca2afe2af3)
(k 6 10 0x4bd0f4cd3918641e761513dc4d9e2fde73549497a2279889a6e1f152022029b978b72225ba6e265fd143ee363ec33df692c44f64745e8f725838c33ec92a6d6f21)))))
(br 138
(br 105
(k 7 12 0x7f3ac42a84428f3010c347919538c329c23a535797a61a16271b0874688babca72c4ff6bc44539d67f875acca511b4353eb11ae1b54aa79d84591353cdc8f46c8d94197a4b0d0531e46192bfd0e46c878796bc362e25c899ae7fa7c15c733fcc2a10e21ff251c4f222c9730a957acb14a2028d2f5361b54e8d845a9c5165626d4f4ad4eaf256c32562c4da45d2b3fb5e1af3)
(br 93
(k 7 10 0x47c7f9d6fb318ff5eadc53840abca57d85fbee362847d94eaf2961af3117869d629dfecb0c65e90d3ac21d4a4d94eff65840bed0146c52c35e67903ce029b32c4f95efba28cb47c4753657bee3623ec311a5ec94136635b90e5ebedfe85)
(k 7 10 0x226b72562cd1ecb0cf658c38f8cb33e271b11344489c6d8608d40a9c539168f056a2e271b1138d88b9d8a745e570d7987b1366badc2f656f312f54d5a23295a35e68124aff24a4286d8987f19e5ed15f71b818fb17a56d04899f6b12324d89b5b8a2a35e622cfb2b246e3a851167956a040855ea6e4aff22645e5e0c68b30d138d83691746d15e62345d1847992a3dd6af)))
(br 144
(br 105
(k 6 8 0x1fe52e273d15e5297a1fe25cbb5ccf4db0710e44cfa9290f08d40c5c59976ff9e87f8ff92a957a22e25c7faee0e2e4ff88cf4dacb)
(k 7 11 0x80a26b71028d8cf226bd45d72cb107819d64f43e8da632f56e19efb0f67fc943ea8a5c936bd17280a264451b95a0f1d11b89966f7092a6d7a26661926fb17b138dbad0aaf0bd5b8eb3fc7fa7a5ea9596172cb1450fb88bfd6e3ac53bfc88ae5973d3688d9ff311423bc45dd67fb2e7a4957b4524a0f78bb2d079eae4778cb808c33ecef8d883b0cfb2f5fe5cc750abb))
(k 7 9 0xfb41d3744c2066725236f728a819ee2bcc3494bd1de83c7636bb11b8f91746df608f8babe4a46c589022051d50abe26eb20e8988dc4c8dac64a4945855f0709b5995f132863a06bb2d031709f77c3d07222589429bc4e7ad3))))))
(br 134
(br 123
(br 101
(br 90
(k 6 7 0x4c4439fe5ccac988b1256d3a2a6b6109325cfa25f45328a29ff43297133bc442bb315494b1ff2d80a2aad)
(br 84
(k 6 9 0x3fc24c84a628b3ab0c4b6122462abd2267f92d619315044be633d1319e9c4ad1434ed476184a543783a9be765e93b2f49dd751627a3ccee71586122c29cc4c45c6c87bcd862232d4e49cc562ea5)
(k 7 11 0x29412ad37f919141389179cb4d4a61c5450d2a5283fcee4a97a25d5b435184565ea127ab0a54308973696132a95a70914e29d175d8d32ecea588ff30e5a2fe122dd198a9754e57a4ac309774323461879a2ebba2a2b1913995b4d4a91)))
(br 86
(k 6 10 0x115294b916a84c4c45d5250d6a116a91159c957988cf9ac2488ad626b315e2bd528a84566b132e56a4c498cd612f313584a2a116a99c89ac24b526b152629a916a97984e88b54afe36c3)
(br 121
(k 7 12 0x1134ac95ad489a571518643c8f8488cabd095e88f22aafb1cbb14f44d2b9aa32af0834390f3b95e47aa54a4ad6123f115aacc235228a93522aa2cad5e0f6a90f65da2aa7119a2c5d4a11b4aaa49d61898c5e12bf12b237114ea124456ab9)
(k 7 11 0x61afc2a62644d6ab316a24e5ca26b569a3c2e5a612e93d1422d1752ce62614f1908b986959693522f2712a30d175ccb53a44e2a22a9554afe36a317e2ccd3236c34a96a2e4bf2228da54b5318bf273132ecd321248acd7ab7))))
(br 105
(br 138
(k 7 9 0x256f31413896e16b56e26a39c85eadc44936a392acc5054613aa39c89b4ac9596e7f12aa39292f4ac17562389b42c4589c62e7f25e52e2ea379b5c27b09508a942562153011fe84a857a2728d9c436a848b8a30e26d9784fcec877fa1eb15288da6d6acb)
(k 7 11 0x12a2550f658ef14acb5d94ea917a51a0e4b5e62e6229ca74798cb41cf34a845d0f529172b30f4ab2c52e2ef35d93941c8bb2c36bcc4bd0f1b596839e69558c2426c95548899ec8f4e96a11ea12d61242488ad56611b44e8b1142488ad572cf1254e8ef113112a35cc456a878cb2547782be968f2dc26daea3928d779a7412a8f2dca3928b32469b4ae2226d2b65ad65b01))
(br 132
(br 93
(br 101
(k 6 9 0x87a3f4325e87a869b1221e66f27ce2a921e48bbc136a350922bd28296843d2e4a296bf0b11c65e8fa6e2a5847122e1de879ce76a99ea5424a752c63e26e2ab5)
(br 121
(k 6 9 0x7f97c949513da393d97a9c5384dcbe4a13643c3d2a43caf254e2b30e2379251c66a1c5254dae4147254e8a31243da2b2507b45552a19752abf25e13652c7f2d60f25a38a52545292a38c5e7aef)
(k 7 10 0x12b0f1727f2d49d99f352a4ef0ef2a4fe2cc7521e1e21c489d4b14f52a7113da191b4963e2753516a4ed0e0e2f525296a3c1d6645cb0a4a9d22a8da557e12b271fe26d27979d48725e49c9b92af5f6a312a2857ab7)))
(br 99
(k 7 9 0xfb1e6b92cc79afc49d397d875619e6ad02c55b39898c317ea38dc7c5b89d5194f798b1598898a37dc9451c6c92bcd7e28443986b156c5409d45536ad22aa3899134951b7d8ef2ccb924a9a9358aab5e6cf)
(k 7 10 0x2cc5ba3656b0c5993aa310f25c54a8ceacb1965193a2cd1328c51b2e62cf19656c542ddde2731f1464dc5596b11f64be2626b2f79826e4b1317f1b236458b54dbcc899277d9e73d5884ea8471053bce6a237413883cdf67f50ab62a4bc9b24ea346c2b636fb0a11c49aab49b9784e9f69b8dbcd9eaf)))
(br 99
(br 138
(k 7 11 0x27461c6c5eadc1369d92a72a30cf53e26f3044abd4622caf79857a26f35aacc13afb1424887da269d4d91aa39289b850a349b928499d626a38d92507b92a951379afc598bf295e6272af49cff7d9252d49393a26e36fb2822c46b276b252a2e260834ea850114a4eac586ad)
(k 6 7 0xb32025aadc58a262a44da753961ab4598c322cb55899ef30f35f879afd6215313136ef1628996ab9679252d4488ad5ab0e3f1b))
(br 135
(k 7 11 0x30c4e9661224d9e51b2754ea309b30d2a5eadc4a88b4b54a578a514ab112d61a55de27572f30a94d915489151368da9c488f34da2d2a2a51513b45ce32d117389175188b58ce54acb0cb588cb6789b2dc1e536cb809132c461a3c21d137988951acc67a2a44c61a271b13130e5a8d9167d58b2e72146c344d1516665cc4518b32269b97879136a365c055ab5)
(k 6 8 0x23649e4abf2367f85fc964efb0ff7d893bed7ab717e2ccbf578fb61bcc2a5199797e58d1b8f85aa82aba4b2312d4e4b9d05528ccedfecb))))))
(br 94
(br 138
(br 128
(k 7 12 0x6bc0cbb15e479feb30c18993b2d5fecb182306062d5d61166096ab31ee89b2d1e2069b17eeb1134d97ea33053a14f4ced33d233550bb3054e32cb35ad45fe2264ddd6ad63cbc5388926c34d126b1a64da55ae40ceb5f87dab4bf63bcc35ceb359273ad461d63cc5f9370334dae9d1d6c7ac8c70a31c583191e62fd465d8bb59c9d4b25)
(br 140
(k 7 10 0x15b0345848d04a751c6c578af53bcc3cc9d63c945d8c11a660a3e262ec245772515260a9dfecb050a75a629c9d3fd82d71273fd761465fa458e2bc57a4e8f27489a4251bfc56b1d82274bb14a8995a5fb1de649cbf24e99c4e36fb)
(br 146
(k 7 11 0xeb31c899fe2b4bf84890922af2127faeca994642606c74d8bf0ad2fd8e890a350aee4e226892fc9b2bc2b58e4ebac30521a9bfd6efb17624448a85d614a7fb04295fe891fe1fcff30a85a6cb02856e9d758b3206b749d82136ff18250a75a6d7)
(k 6 10 0x51a8463bccaac6ca0a12ad2123ad098d93d7f860a54a10c1aa9fead0ff44b4e26cb097b4ceb32c9e8cb34d42c12b66e7fb5c3068a2b58e304389766089d24ebb17e4db1cc150d2636fb))))
(br 146
(br 128
(k 7 10 0x286a37fbac7f972d331c2e5a675a74938cb7584da8cb72ce06b51ae35e4e14e63abc35b5e062746595aa32d29504e98f5928ebb1f75b0445982578af0fe5b936d74e86b0d6855c8b91fec11ae5f8f34d9535ba75d62d43587b2ddae9d698c11367d8a326d0ab92fd8f21)
(br 93
(k 7 12 0x146a140d1ba282454653c6c3fd42eb6085b8ff3ad3a3fd82a19089130413e4f4e6c10e6a34689128e8fa8d3620c3ba456ea184bec79a0e7f899982958d8c72751f13a39ccc508853cc4eadd222448da667360a5612ef1338489ec245bbadfe07348a541cd22a122636cb)
(k 7 11 0x28c8f1d6b70b77588ca42fb6392141da6b918e69bbc81835addd60d6b7305a6d7146658af1964696e77cce1216ec181a9c28d8248509172a309b90a12fb6382e596912d45fa75d71f09b5c96a4844857291274b58189b136ef20684a42fb638732744853a81d0c5f9af277588f10a4c450937091664dc860eb916610b094dbbda60eba1a32fb04aa7da6ef20675b5c8db2d82cf)))
(br 142
(br 128
(k 7 11 0x136838539037d9256f754aa747598e52aa4146b931e0612a51cb5d62e45b996eb0fb51b1e422cc2a4a37fb2dee850a75b895485038381472f7bbfd96b50eb568cb7b865baca3196f731d4a214539f56a0eb34dae9d1d737176698b375bfd2ac1)
(k 7 11 0x65bac778c16b8d3232b09f6a35c8eb8fa7498a122b4a381865a9481a5582a709d25eb741c51542274ff4ab051b7d8a123695779191123ed2b1b0a11d73d358a1518b5424fb4f52aff65aec1c4ad3288d98f311d6638eb32d82ad20e3ed8e69ae50a1de7dc6c6591b7dbac83b4c46d963adf640daec14a846d968920e65982955ab3c3fcb90c12d692242852a4c19e973131515152211f3360c6596f7))
(br 128
(k 7 11 0x25432e66a50b934e0e20e65a949587dd4ad0d36b8d328d722b4cb1d669ae4759a6d715331cb987d04de1196bbcc43dfecb45865bdc32c4badd727fbac83b4c79b1cfa8515a4292a35ccb23c7fa5c85254fa2b4d732d4ac1060a0eff5984d8d3439ee26d0751bfd96b5)
(k 7 11 0xf71ef0311b182ff5d88b45cff7b91b11b5abfc8484aa4456a5c8575ae63ecb069a548cbcc34e7ac14e90315aeb15a4ab059ed70c1698c78f879c259e1fe890c18ba367f879cc612955dbbc1a6951a6b94e89d46c2548569ae59e46c84bfd7707)))))
(br 90
(br 146
(br 128
(br 117
(k 6 11 0x26c33e5ab4a547da3ea3079254c10ff47d1aa323ef32b869c555e28c8f8eacc47d2f4d89dbfc96c7d46cb0b796a668e857a349ba589f2bccf8188f2cc67c74aeab31f9394b2a663d662aad)
(k 7 12 0x9b0c35b8294af9595ab3938c74dc547f9313fe0e3bc4392a51ace4e23ccb145579feb38a83cccb8ba0e7331c9d3fc658a5cc60eb990b4c3ed8623a9d25ec74d8a547428d3aa2abd4e34d270af469a64dd144db1d6629c9b09b2e8cf34caf468493cd074e9ec4d9a657a142bd266187f2bd2f4dab43f89b57a8d7303))
(br 119
(k 6 9 0xc334d2a4dc240a74ebce12bb1668e847b4e262cccb2b612cf2365d824d138da6c61936ad63c7c799763044e6268f69909658276262edfed31622ed3b094a861b055b33)
(br 101
(k 6 11 0x8a879ade662051d3fc4dae577091093f87f0ff5f3fd625da2a25a9518e3e50c84cd59f1b0ad5b844a344aa6e3e2e51f16eff5d851ab451a359eeb1728d9fe0eeff588b923e66254478957fa362ad3)
(br 125
(k 7 11 0x84bac2bd131511abb11acf0266b758ce479aee1213644a362a33cb781a9c8f99e46d098e891137212428946833ca3818a5c1c9b84c4447d333d947214eae42c3098898242503538608c19cbac4e8ea93c263e26b09167031263051aeb67893b062aad)
(k 6 10 0x47b0c90a8ca711e53b4c276131f18e2b60627527235d613a8f69b3c28cc32e49b2cc1d49d5caee1213a5b97333818bb33c23c4aa565da96b967acda707)))))
(br 142
(br 103
(k 7 11 0x31c6d96891f6236913ad9677a5422283acd5e0fb4575c04599963ed5e11f13254546264aa4ccb11e63c05d6ad1de7d8899de7d8f734d1e931a67b88881bed5a21eb30f7032ec498953db4e0e1eead11a77a5d96b9)
(br 139
(k 6 8 0x20e7791b3dd968920e7788945596950ef8d91f83834ea2bb3dd96b91de32ceb8f9ee8aab45c93640d5a83849cd33eacc57986ad608478d35cbdd9701)
(br 157
(k 7 9 0x107598b32edde46d96891f677889455969511f3dec229c8dbde621fca727582ad0d3899f6659098f84263ecb10946ea2426c3075d8468c669b2deeb90a2bac57c0ec21672f568b4ae60e11eb3608f71d7450637bae59701)
(k 7 11 0x5cb2c5dbbc56c046993a2e5768a9ee32e024b0ef4a8f7568f75c85990a47c4507306029f0a35c8f74059656b0c7d8956589d29cf7568d32ec586131f5c8659fc2b49d818c732dd69b0b383996d3809ec4492a255de0a747dee5da547591b5d9137ba259629cef212275d71f22315568899767bc6c699f68f9767bc447bb2d7212a26e06ad1865994ec11eecb1365992a40e262cccb7bc460263))))
(br 138
(k 6 9 0x758aca131f8d9fe42446b0484c45f6ad1828882ea6cf311ec1112a2c456625697bac46a95452769788925e9b96bfd964d475a26f326b2f0eb30d2fa987d92789bcd2f63d655b01)
(br 128
(br 86
(k 6 11 0x7facccb0a96199679c7cad9234bc47c9c4394b318b33abfe8611e7fd2e5618e8718ccf0b346bdcf308d4bcbe3eeb09b31c4dae62303097758eb26ca1bfcb951842bac5cb2dee2cc9da6ceb32e5f0f)
(k 7 10 0x5dc3c889e683b4c4d8eb3bc3acf647cac69a064add69b88842946bb0f6519314dc0c26d0e21ccf4a946d383ae43ad3647de611e7fcad821d63adfe891a675a6c47cae222569d88d819a6b93fe0eb31a621e8f528f76181f61f457588fbac9783bced470f2568fa22f75c8873bc478f73eaa4a1943759a69b23e83a8dfecb))
(k 7 11 0x10f1f673312124c6367fab44d89756ae49b85dbfd2a0ff698d33e91b3fd2b3165884b3d5a1971f11a4c5514d843cc5a65450a88aec10a8d5d9432ecb38193169b3d730708da548385d44596b95d91b254b9196ad8f86595b0919669ae59eef)))))
(br 86
(br 138
(br 99
(k 7 10 0x799bc1425575a2c848753dd17131e6758b33ccde25f1317e9ba26eb3cd162cc89a3c3de6e10e3fd2e3f111832513589bcd870127e4766e227378d93379852a1444d9ea92345798652b067256c99c4c4cccf5798652bce3211d5fa6f5123b351358994f93bce020c19d9549d8c360d644394622d6245c7560a94565421fc8b5895d4e92760c264afb)
(br 96
(br 127
(k 5 9 0x1132957e117136ba8c28e7645acc47913459aec30c33f941554aa9533951bec43c43a8e32cb)
(k 7 11 0x8193305592a8df6465e6d711e44dae1279e9fdf6c308f87f47b0e0230c5fa8e2608f99abdf665d4c658cb35d160cb52d136ba2caf9988f12b9ea96d70936b95e61beccb3f861c0445c4c818539ec4fa728b89b5c849864cdae22c97a1e26cb0474c68b9fd8613a9f24e8f27249e4a7f6b95efb51cdc898af518a3475091254655543c4c3fb0d960de4651e554fec315149d1951abdf71b))
(br 117
(br 125
(k 6 11 0x1251258ba3c548fe424a922d1e6795e16eaf92cdc4cd539e96d4264a9d05bcf66651c9ba669dabc4f9162dcc331a764a28ca99cbfc2fd1328e9babea313e5791e1c59e3faa6aa0c62bcbf43d06331b)
(k 7 10 0x2748d89b1fea98fa4acb1394bd259bb5c8d86bc9cf23fd5e26ca9494d70c68d8cfa9c4e1247c972a4494fe5792f54b5e2e5326e3fd424dc319e6b7478af0ea8f0eaff59901226156334142484c957e2fc928b1286331b3fd9644d2517e8991797cddae8b0554e88fc6c54bfd9628c9b8a15f91e8fa7443996a93ce02c3))
(k 7 13 0x1131099ba2247636fb46454d3761c048d8d73ecd23ee3a21e4dd470135c4948dc6546fb4e9fe40cf3153408a14ea371313a46cf32dcda27f2346d374f488c94fe4fd250da5393a49cdc93bfd465547995388cf666fb84abc30cf38c889a8c465871b152ff658a510311e8b9babc65bfc47d3a6586b79b0e02f7))))
(br 146
(br 96
(br 129
(k 5 8 0x51b5ca1a327fa9c27ca36ba7451a361af333ac6ba8d3a63b3c30d3a4cc6b33d8f01)
(k 7 12 0x44cc314614a61ce52763bec7da2693cf413b4b0757dc9d460eafb63c7c93845b5c5894b43bbd8618c639d5f6214ef65ccc938af31df621ca365b3c5199618e3fbed861869d19632d86b10ef9cc4e6632cc331c27a4ea38f8cb19657a8d9f1b0d72fd3a1fe5999663a1418d1e23d1f43966638835f86322d3f27809012731310a9cd0c8dc644f9465f8a36bc9d9eeb))
(k 7 11 0x5cb3c5cc0480828d433999a7428cc340d6240d9e2165a11d7dce499a03034eb1c23e63c9d03808cf11e2be6e5c847ca6a37f849e3e7963c048d9fe638a331d9f3942847a8621c793ea3f014ebac137205ae65cd59e16e811365ba853a0ef99863888633bd429d1022044da853acf579110c3272878fa8422dde5749c95d5664f474cdf6b104dbecef4eb3d8f09))
(br 103
(k 7 12 0x31c1f751425d6a90eb4dc53849badf71b10144df6c7549033ac75bed3a35c6393b0332ceb6084ebec759f73d84cd44e87dbad523ec1ed3ad760a5432e6631c71272a140475996c18b844d3a1071363c0c4f58231d3d9cbadf61d67dcf61285)
(br 139
(k 5 11 0x42460850e06758a360b5cef4eccc65889275d71f196f71826583eea29d3060701)
(k 7 11 0x1037da74f729c9f08b3ed3a13a8b7b94e4b0c18091332c7d7b88b2062a2af7598efb4e8f7539ec14ec14a90a3dca71827b86bb052a9d3db0c214a9425d63ad330bf7598efb2c240d4260b0d3a0c34ab054e11641d869d17ec7186428fb30d3a17e7f5487d9869509f7da1582eb8098c12d9bbae024048d972cb7b88daa48db054e226a3051b5e267ba03030a34bd0181bec6ba027dbad3b3b)))))
(br 138
(br 78
(br 107
(k 7 11 0x45a2eeb232d313d34d43391d669a72b7050a8e0646428546bf2ddd62bc8c936a312ab769c94759a6162d31362dc9b2fdd669a864a1a6a71d64cd17258c857d3c4dc9481916eb1338bb4e02f30915390608b8c964699865189a9e68b5390665116bf8092b0fefb0a3a8cc3329035fa2d422064ad87570a722d099ebcc519865b95969c952ac1)
(br 95
(br 146
(k 7 12 0x2ec50976758ce9b1d663c645d848a2c89a4f1b7db0426c4d94948bed2a1e71947cfb449130c72b82aa046357831c4ebe9b0637da272716d2a86b48c6542a30a52448da8d823cc2bd46fb1f689a6d8e296a9c04a11464198727061808954889150c65d68f0c6224a13cdd6b7)
(k 7 10 0x14175c64a0a2f011d6b703ecc3479465d8cc6c091a0976323ac30dd65d80bcc759465b8eb4a851aec919865b946eb9e9231f6eb30c8189598dd6b718623b237da2ea31d6a2bce0311048d25f65249144d4240d1314f1b3cc79bee323ec8708f1662e7da9602c1))
(br 125
(k 7 11 0x2bc2244488961d7cf35b884cfc80bfd46bb2569e8b7186a33ce0228d1b14af38cb04216321418cb1de61122ed36a32dc0c679add773d9c8a31469b0c6b71fe75a8a8ec043cca32dd7626ca92ddd73d888c714631e4e3cca3146558c8a33cc47946c74dabc4da12799274649b51aec3fc4db1c44bacc631de6b79284857651bfc5b8f38ca445da2629c5dade42465226393d2bf1951b0d82a1)
(k 6 8 0xc32ec495a68f22292a8c2671f5d831cad8647d36b70ff5d9a62668faec359574392b2b61b04306262bcbb29e6b23e8af3))))
(br 121
(k 6 8 0x12b2564ae32bf2028ca56cb14e5fbec9287bac63230c3690af780a3c2ed1a1f692983195fc6c468894056626afb4049dc640f75f46c957ec7)
(br 139
(k 6 8 0x3ac2a5d68f1a632cd360b5c57d27a4875c4493b067afb176519824eceb18f27468d36b827e6e8db4d97250bf518fb6089b0caa965851986c19b91e3058f01)
(br 67
(k 7 12 0x63c94c10a7888c708f7598eb392c0431ca3928266a9bfdd663a345d88f23eff75cf62224a2c6328d8dbec495d6163256990334d8230492b4dfed7080a4a8d26c4947da456645c65d646c495014d848a2cfb8cbfd7625b191168d608a488f3fe7b1311e1d68b7fa371926e8d8bb7fc95a6cb)
(br 58
(k 7 11 0x65c64929821a72511e4ee364ec7bd4dff1965840e3292bfdae153759828f0b3758c12a596ff1365fb1e032d0b38090f6584ab05f63ecd31ae445255fa8c759a6cb1f628dae5f88b28cbf65b066e166285f6af17e61966eb0c26bb4c32da645b051e2fcd74e4146b32fdd65d9a7251d6698a97dc445d89522d521d72569b2dff3d)
(k 7 11 0x1ae7dcf5190ba42c05390b35798e5d9a6404d725a4051abf51c951b080a8c8faed7e34c4fa8cff6bb043fc8f27c4b1bc1bdff011a7259681bd762ed8319183011d60b337bfd7669c951a0b154bacd311f405febb0b169c9428e6e2547147b067acb))))))
(br 37
(k 5 8 0x35c60a9c32dd71f11b83946236bf60869ae51b65aec5c860c6596f704ea8e067b89d31d8301)
(br 97
(k 6 9 0x69982a747c5caec65bdc7ba4231c8f60c043054e8f8ef5d8cb7b86391ec18089c3054e8f883ae57632dee32c63b06035f)
(k 7 11 0x8f91b31cb95d9ee3dc4e98ec18097447a0e2ecf7405462ed96275016088f41c5d9ee80a8c9b972cb1764ea02c1b588a47c46e0e77aecf71830123e23707236ef5d9ee306036b2ecec538eb8f8a33045cb2d762365cb2dee196f740c7ba06c180875c7c2e596bb196f71ee32d0360c06766f)))))))))
(br 138
(br 99
(br 86
(br 121
(br 125
(k 6 8 0xaccfd4f99c240ff0922e6aa526a26a9d4794b3fb0c678fea583fd66661ed7e4d52726b3351a26af)
(k 7 12 0x33c0b14597e9e3fa5ec31eeaf15e5254b515d60d6b70d6d31625465e7f61a3c8495e758619d72fad87babc58a5e35b0c3dd5e4965eeb95acc1fd4a246999ec419672b579091529925e95a666175afc11ea7a2c47b0e5630e624b6462a65e1ae8220c4191ec30b559baca79ac147473dd5e545471ae5ea7a2e6b13))
(br 151
(k 7 12 0x8b89a8c5790e4c99e8188b89887152af95acc47e126793122f1d9581fe133753e061848486b30af49913584b3e269b03066a6b8f96622e2644c3fc0d3626d1f03aa748b4d96e6b1362a317359fe56c30ea2cd134ad0e1ac615e9092d49b6795f0619bd4430ea2a2cac4793753128c31370308f22c9b29a06599861857a67cd47eeb)
(br 136
(k 7 10 0x4dc741363fc7e96c3023d864dc7e96d3098a6f4b599370309b49d1d599a621c3f90eb161cac4cd7e23c67a54b1132bf95848ea269d9c618c34e9a74b3de3eeb12b759864d84cdd661a556e50428e674519f1d0c321def31548af2563de3eeb0877bb0e6afb)
(k 7 11 0x22c6b40c4ad5e16a45c8d0e8bacc41913358955992b44d1ec304dc8ca3bed4648ece13f5155e52beca3bad7e14b23b2847d31a5b4c4dc0c174f69894afb17eeba08eb3ec26cc37d9a7172823acfb99c8eb325))))
(br 95
(k 7 12 0x6b81a744d89b4c8546a649e3a13661176a986a654a45c1554649ca95d88b20dd6993053a26c41936eb226a35ecbc25449cc30d52852aec51beceb1469b4e89b0af519314dbec3f93a20e4eeb5ec942a532152998e86b40c4d91e0ea9b51bec819063ecc626663478631fca94cbad3b1107dc24959f6af047aa506eb4e884abc2628354bad7a494bd43486db49297aeb1523fa754af3)
(k 7 12 0x136a51364796e51982bd14628d6e28d369d061a3ca3146b71469b4ec448494a146af26ac34253a2957af308499e994da569290930de64251711354a320e69b8e8548c29b86a641861b251524ac5499f1d4dc448c8a9958612a61af3528f3182631832734c7595e5288ec446194af3549a72b24a3ad1d88a6d6ab3)))
(br 134
(br 121
(br 105
(k 6 9 0x53caca7c5c5392151656af2468bc248f8ad07fa5c5e56c316a29e7653e464fe3e02d4953fa8d373f26a92d2e2ed7)
(br 93
(k 6 9 0x14f14abf14f61836a94af38cd457adc8f81b58657a9cfba78992bd7ec5081d3e4629f233ee7e2ea92d3e2e13292afd5b20645d3e5e24a4ccfe3e9b)
(br 123
(k 6 8 0x16ab322c5f856acc56b2d0f090ad9a98a13b95b2cbf54a94a7966459358ba3e152b3152cb97b0c4d4f6458ad56e2e2135b979032268b9d8c529cb516e992b2a28b59aab656af)
(k 7 10 0xb3978b335c9baba8c26daf3f22e89935918ad089a9d5a8b2ce762fcd71ae4dd6c678fefb9f8ad2a42fc8f2ce28d16a756cd696af14e5994f4d84ca949b30d7e48d3b6b8a72cc92b5d6a35c9b1aea7cec2d69e266b215b35a2cad5f03))))
(br 146
(br 105
(k 7 11 0x9d256b5256950fe5ad2c2ccd79d962276d74aadc9588b262bd4db2c15f598b8255af4f1664a97a9b9185ea0c5997aaf9da8c4ed4613a9513ea5ab2790a71fccf4a91623d66a34d89d28cafa2e7f25623e968b618a58b39da8d5ead)
(k 7 9 0x9b5ba8d2709d2568b6188b65c3c4bc9928d3630cd762884a567da6c9db5d6f031595a98a9598648c49d473b7d862a5ead27e97a76a3276b781abc3ecf25a83cced965181e656b32fc2757ecb9392114a4d9e426cf2cb629230254be9b3ca6428d034dcec84af56ebb))
(br 151
(br 86
(k 6 10 0x11321232c51916b311659a6caf30eb2b50a530d96f729ea2a6216b314266a26c4d96a57da44da8e8303)
(br 76
(k 7 13 0x59c4c4ac2f945564c29b1594dc256616e4dd649ea82ac8aca2d370f65ad427aa922c54cad96f70548f29ba9963262ac8a95293684d4ce62948ba6d4659854d0461d650991852d1431587590a921e794dcc656bb16e16e895985d98759628c3212bb11aaf5f8a79315496b5315e5656a8d1375ba8d3703)
(k 7 9 0x1529a93695226bd053aec5f937035497416a9b598459278495eb5898a714e9b819c42ecb30bf84c0e762a49d2d4ea40c53aecb52262fe07095eadc2a67a958872f49b11738a945e93b095d895a3c8ba6cbd14a43a56b310e6ba124da2d6acb)))
(k 7 10 0x48c9a9fe89a46a327a9597e56c9c1332b2b54a48c45a8d366b89693a970a74da2e270f0a952834aa5fe2a626152a595bdc91a4e25691a2e7110f9da462fe4e99528a52349d22cb517e4da644c96aa0c8dfebb))))
(br 127
(br 94
(br 131
(k 5 6 0xa332c99aec32cc64fe3a52ccb2129ba9b4c92a662cd33a489d42499b4ea6eb)
(k 7 13 0x1194597689acc25af72d626526462d509176315ee4c54f60c8676cb048eaacb45923598b2ace7e30453aec265665fbac29cb50aa99425767b9516084dc25d6cb060aed4e32cb35a8eb2324db2e1365a9cbc34e663acaf3042249b98b4e7614ea3166bb146d311926d46fb9f893b2c59996c1062a3f33539667d890ced3d65aec136b77d8a3598a8cf5965fbac137219893d84b4ea725))
(br 144
(k 7 9 0x2ec4cd76bf2cc475329189911659ad676cb16616a4ea2d963ac5ab2c65966c11169d9d8cb25465a2cb30b3546462fcb375c75332f1965d88ea6462ccda62cc4cb0d3375c1c54dd62ccfb5a8eb182fb0cb2cd76758b369ced1a3acfb17e6b869ced961965bd4df68b0bb3acfb32ea63acfb146cb1aed39da7d3b25)
(k 6 9 0x10735c6b8b54ce0ed3266fb11d4c9828889dbae0e628d312788a0e4451661bad5a1476715a97884ad42b94ea32ee4b231765aa222b51151bee7eb3)))
(br 78
(br 169
(br 117
(k 7 11 0x97cac9b12f4daf56e12a5eadcc383b14618b71a68f5484dade061a68f3ed3ead2ba4092a90a060e64dadca35e8990518e75992af65e11e4ccac97c0e220bd92932a313b9989da0495929cc254a943b0e0ebf07f0febf1328f54895a6a8720f3b0c62ecbe35a653e27c83a4abf1161fd4639cbd7acb)
(br 97
(k 7 10 0x32cbf0b72b4c195a54608c612b53b050e2b4a72fd32a915a838bb538b722697ab53615a51a2c9b5f9f70306714e5fa8c4aa3e4a1f66717ea323e221fc8d26c56aa42a48b4c95ac59790334e0e23cbf2a59717)
(k 7 10 0x28e06304608a94c946bf2222f65ec55d8a32a48faec20d5262bdc4f8bf23d5247c7ba3cc55ec9d96a520e1167dafd8228c9394a8b3dd9713097a9d7610743a7c4bd531724a23c7f4be7a27c7ba3e3228e0e4daf59709)))
(br 155
(br 136
(k 5 6 0x95a2ec313e4754554b4c7d84bd3626c6b5fd158703)
(k 7 13 0x22d7e26a8b6bc0c95a0648cd745b0c45d862b5214add60caaaa64c105057aeb518eb11a6b4c8a360afc4cb142bc35b0ebe1366ba0ab6072f22e35d097d835d46a51863ec9b28c9f57d145fa4697c260648428e2f456984acacbd16e5055e979094bc35cec5ed057f0375c9461857c4cc3141508bfaac26062831312b578bd0ff174dc75a64d52117e61cac2bd8a4d435943415fc0dd707))
(br 162
(br 136
(k 6 10 0x4cd7eeb0bf99bec659a6759e67d93330cf35f8fb9faa42fe66127a7b2c4795ead26cbf7989ab0df7171523cc799ed8a2bc57cbd3615f4f495337d84a9532f18a3aece2bceb7dccd7f03)
(br 146
(k 6 9 0x12f12f27d962fc9b8f9f73b2760bf75a55e72b09b3ed46798fb18a5d9832b61857cac9b32da7170accbc62d3d364ec3091b2f28d4e2bd4145df615a518f362abc2049597bad7f03)
(br 121
(k 7 9 0x1949522e32865548eb4aafc22dd62fd5ec5152256a925703538464b30311e41aa57e102c340c538d34797ea962a644bc7f22643aa54e5f88ba56c32fd2ac10a99587b9a6c32be2e818f712b61a2c3ed86950f72fd8b0307f6195e5f8bf65aa66aad)
(k 7 11 0x45d872b44c227214590f44d3e3151d1d661a3a29e7647532a91d69f958a330e2ecb2269fa4232ceb44c54a642a532c3958bf1832b0ad30656c318a999864ccc354b2e2e2fc62854964c55fa642bd8a4d89ab162695ab6072f))))
(br 129
(br 107
(k 6 8 0x13517e53d192fd173b146618872f4f64cdd6174854dc1c9993b8c85fcd428e6b33a7bcc52e821192fd064d8a335d667725)
(k 7 10 0xad052cdaaf3598b072969da9e53d4216a61c1d1362a6c28d5e1ad861e6569ac79a2297b15361ac518d662a6e0e26b074be26a72664ee4afb06b61887294af0d61ad4aa39d889a1cc345850a8d3628d3315d9dc95f604ddce83231e62227383ccd3b0c559ea2a0a26504c3aacbdd6bf))
(br 139
(k 7 10 0xa360b5c24ec15195efb0a9798539ae6ba58f3459367db0c3158622dae8493b09f6bcd423d1620d3f272a5821e70930deecb0a33cd4e28d113cd364ec1ae964d5254dbcdae35ca7851c76969b8384fb5d96d3)
(br 94
(k 7 10 0x2fcd726cfb0a32657e35c5b946bf928a326a6383bac35e0ed3039bad7e4d8af26cc64585fa14c114e4257e6306b6ba2e6a2fc3f95e5fb5e7ef30eb49e8291a76979231ee2fde63ae4b3b15545cbe4218c9f06360a9cb5035a14354486962a2e6acb)
(br 144
(k 6 10 0xfb12f4ed164fb2cf30bf79996f71f613b4fa959613ecb3ec54916f36b8a129c950f36ba2d86c11e66592a2fc99c1d2531859d55978fecb35c92afd162fd3eeb)
(k 7 13 0x8b99a1e51a94d765986c13dcd307dab59626691c452f41cf35fbac1ae5fa2d864ed133dd962968998c8b2663f8d745b0445bdde61aef319687a670769830d5a8308b56a3c9b08579b5c4cd2330e228387330c6379afc1fcbf4593ecb7585f9aef30d799b4e7ea9))))))))
(br 155
(br 117
(k 7 12 0xa922d032ccc51ae59ad48489b13584afd46bd103256a96291d2356617f095057a99047c259e30d092d53b265669594126b095e85b8fe57a63411263f8d69ac24a099606ad031b142bcbf6196a47656ad548c515e4c45797f0940ab60634c84afc62abd7a1bc51afc2b66a0ceb549a3c424d62652610e3ca4d1eaf59c1c296422fc46abc4a8a5abcbf40ab6061a6578af62ced662bca9aa30919e5f9cd7b25)
(br 105
(k 7 10 0x26d3e45d094ab5cb311ec522e26d3e598c34aab49892384af48e91d5993d6b92b26d8a28c9b08f45952c356c446297a166738488f619132068bc242f4b3a586b95c755e2d48b9464a8a354966ad19e578fe47af53707)
(br 96
(k 6 10 0x6b95a9f2a48b2f453851a957e2f5af0315e0d7570d6a320693ad4e6b307f4a91611ab35a88b9fcb311f3daa43592b4d51747a2d5ac30b3468732bc57a8d7a30caf568a51ae8d2571d0c354ab622fb)
(k 7 11 0x40c7dc4431484cbd119697a26c0bf455965e1fc8b32b0d5a23a84accc320640d8615ac37dc45eea922e495075989f26ab345d5a44cfb5e826656b30b37dc45ee49459cb42360e28a8d88b145193283851ced0992af45190983945979330f788a5f4528ccaad81abc15b17619f62b49b2bd2541d6615a47656b30a52bcc37dc45ee2cc62c9496c445998b070979bc7f6195ead15a539ae17a734dade06b5))))
(br 162
(br 86
(br 71
(k 7 10 0x5fa5eeb34c579d669916f30459f6eb88a7c8f91193a7611f759f7114bc7588fbad6a2d48b7bbce6ab315e61a4a0f757accc319e5796661a4aeb9788b2bc7595ef718654b4de72b1ee3dd5e2d4c1618af3ddf63dde717)
(k 7 12 0xfb2cd86b534c7d8bf13b23a8e06af2069abac2cc9b256af899174ad86166a917e2a626a3046acd6a44d2b54b0c95a9e9b165b3abe0619f1347cb308b2d467c24af89c0c92cadd72f10922d861670930d6a28dee4ad1f2568fa6da62fc5fcac28d7f032562d63e5facdd6020ad4f795a9cbf26cfb12745d3b4bd1a3a92f9a96a49c93a5651cd52f7bacd5ef3))
(br 98
(k 6 10 0x15ef326a8b84a8eb59a665e26c136b54a966997983cd02bb0b330e564db4c2fde63cce62cd1eaf928b345c4d97f0388a347b867a2e8508d5d92b75a665e0afa79365fc0e231d)
(br 90
(k 7 10 0x69b041a68f46c9426df71112b45e7a23d1af31369089b478710ba9b1099e897bae564da3d52cb1e63acfb399271e67dc5d1e21e7ba3c2351ec1047a651a2ca8ea65532f1d65791ef3043abd1b25958359f6994444ac9489a56256eb79a220ba5992a3d36b3)
(k 7 11 0xc112a59cbcf3444286422fccb4f9663052b25067b04a965860a7c7daa57e495676d19615f2b2cc61c5e4a1829517675acc6589959aa65e2fc60a54b3798b31962a5f71788cf4428b34c8b319e5faa5961872b32cfb608fb17f0388c74599d611a38acd5e0cb4fa35823acf32cc60b2d528f))))
(br 71
(br 94
(k 6 9 0x97a9465c244bca565aa44249b49507598a526c9e9370965ad44c5095991927a8cc24519528ca9596c109b41e12d3)
(br 86
(k 6 9 0x2b29b87982295eeb31662270f45845cfe950ea8ba2d82c31074db4c69907444d34d53e34ccf549254bc43e5f5b04bcce872556a933dd66eb)
(k 7 12 0x34c5b89959952eb16675888acc8ba7651b2ceb548c313328d52cb60a9488a0e95a2e3ac8bb0d8a12f9e92b7592b25e4bd9f3d52936a9658389a72d1867594a8d12f495117588b6192d22cf752cac95a3eaca265664a43ceb4b65e9b10f61911759111d72f988f75292f84cf49593d12e51c4d36425a60eb3d11a9375c1d66b5)))
(k 7 11 0x5d9a675af442566b50eb5eadc3ad665f8bf5ea8c1667db0d6a698bf75ab45191329c75a124cacd6a28cbb16709085207095da6c494266b2b5425665fbad7a26cc313661a8c1acb361ad45496e619464d97e2f4438ce2fc3d66eb56cbc424c35a8bd2b44f55956b0c5997a56937096989eaccc51666189f5a8c3519a6ad17e425661fd0f69af5d707))))))))
(br 134
(br 132
(br 121
(br 145
(k 7 11 0x33c4dafc5984d95aa95189fa6ca1a6aad4b8d726e06b50fe458a97db1c328ee50d4f4d89b53d9e26cfe2757ebb24a51c975a8a55496e29cb316aa5ab42ed669ba18d753c40d469b2fc28e961674bad8bfab89752eb2ad9aabc4d91e579376786d14e5dabc56b3e9ed3)
(br 139
(k 6 10 0x1ae5fcfc4593557815b5b9aabcc218e579d42b67e8b54877a5426e5e77ad576b30568754dad6821df59a2895988af1de9515a4dad6521c426eb6a5ab66a971761de8ba28bb988a70c74bab66aa5)
(br 137
(k 6 10 0x29697116528a9598a52ce96af08d295353085ba3c45abccf4b8a096a51a427b2aea5b2c8b54bdc9a9354b952c7)
(k 7 11 0x494a3242c705fcc4265612d5decf9d8529661765abbd9f3b928b316667cec2ed2a4d55a26d6b3f94c0c17663d0c5d84bd6cbb63bbd2a33cb30518d6b34ddb49f967435a89f8bf35d9ea90bb4abbc2ed2a4912a1de95296c24d974468b29dd61276bf548c72ecb5778b52bcbb4da66420a50e2b3a5abca1b1c5397e50d662ccc7778b3166af4dc0c598b34fe6a2cd3650c67d3d3f14b4b77aee4b2f))))
(br 101
(br 90
(br 75
(k 6 10 0x9e9367d0b22dcef4083bc9cfb61041478d62a4ef3ba645187794d139e8a33b8f71df4b49ec228d2314f13ab853c5cb33bc9b1ee77a19c4368ea0eb1326c2ba1ce2ad)
(k 7 12 0x2cc4d566f71260ef234db4c979fe679a6058d7cee4dd0d4b879cc4c943398b348d5b33c67d5d1623c936993b45d232cc4991ea52aecf51867a2c59b0c22ec2a57baa44d84dc8ec221e7719e6526e4a4bc8726ce210e7119491a6d32bb0fe28d3b679352b2aad0c5994b253b87b294b3146528ff59d0c598bb21c8f5288767ceec21c4388ee990ee47a944391eb3226cf9e8771467f0f659a1c51b3d5b27))
(k 7 11 0xab274d467aa454ab49d030d0cee276262ffa1a8e4e2af4106510f389327797d9496a436154a949aa4a4d487c9646194a193b255e8ef54c548ee7115277a649d9217794b4ee4f61145083a2ceddf2521e27cef328a2ced2543cee47d0f4dd0d4abb27a2a6c29a8a19288fa2e9707f27e47354955ad3))
(br 146
(br 105
(k 5 7 0x59a54599235ad2c59a46b70b393a8c47e964ec778a38f95f4b59893a8d9ead)
(br 93
(k 6 9 0xb312a5299e59bbc2968629cef0c777acccf97a6c9793b4be0691afc50d4e5f84cafd4a678529dc52afc8fa6d66a310348d4eb7)
(k 7 12 0xe651d2c2baad3089b2fca1ab696af0ad30b1c132b5a5b0c27ea3a58c314aa3126b39385f9ccad28c22cef529674b14a24d6727578a31cd231462b4bf3d94759c9d8efb14a1ed3a5b85fc752f0a5a59fd5a286fb0abace5e91a6d8e2cca9a6c67ab4569234dadd6a29c3fa6cbf057ab5f62bc7f4d9ae27eaf539ec1fd362349b5fa943594eb30bf9db3d4703)))
(br 151
(br 86
(k 7 13 0x4d4af19e35ad493a96c318e1370f166af1354db1d2e5150f55d5226a5aa2e4f1315e2d4a3166afa593f3dd5226aaf26aa316e6187b51966b593bec9894a4b42dca40714d8d6970d6b333e53612fb415aa6a2dd3513b67c768b03)
(br 76
(k 7 11 0x8185f9ecbaacab3548b28ff23137036385397f6517e779ec5390eb35da54584b3548c7778fb13759a28af2064db1c4d85fc9c9b242ef30887a6c5997f273bcaabb1760c24d0b67d598bb5faa6caa506b3bc1ad86775c8c3146fb6b85da95234d923127899277dcf4469527703b9ace68186f5da6d66b5)
(k 7 12 0x2847f142328ea9b1661d536b517a2fcfe2269717b032ed369513b2f4177432a92354dd52a2ec7dc9ca919e9dafd4a5d13a2bc9748ccf152d72cd6a2a454acd4a2766ba5ca50a72ee76b348d2b610a761828a9d760de5326d6645ccf24f3b5293b45ccf127899f6d727a1d4ee1acbb4dacd6a710519f6a9274ea2ccc709b63c0c61966a925c26dde7da7612e9b5eaed2a4fcd725c5ec8d6ab7)))
(br 86
(k 7 11 0x52e6a52abc4db1ca5ad416b232955e25d8e12eb507511e614db1c3a8ae1d4a5308a52d4752dabd66136b5136c714a1ee4eaf51c4c63946938b32467b5481d5661b54aaf0d63d966b5a5b0c7b9462533f5792349d8e3dca32bca2a6a26a75419351527551b1cda52bec4a463cc4f615e9b4b94531d4a4d51d15f294ed6703)
(k 5 7 0x9748cb32f47d93648d3a7512e548a925d468192330c8792e9b5da542ed4e2ed0325d36b5))))))
(br 144
(br 146
(k 7 11 0x32c4ae5ebb17252851a955e4e93b0d7988ef35d9e59a6433e7626e16a313b4dadd6b0304d9de992de064adfe0c377cbde652c57d0c2fe62294b559d1e16c713185853976628a35acc48fabe65946b333e76d3)
(br 76
(br 121
(k 6 9 0x13b50c2fd4a6b92b61aa4af05ca5caf599234dd3b6bad4172b5468b55b93129552f71de5495e5c92f4ad8642c5faa626c7)
(k 7 12 0xc718abb166a917262a744dad45a8c748d8603ca6e1f2b53d7627695acc9b14e95b0c2e59e16630d7e77a2c2ccef2fd4a7998dac2fcbb458f27b89b2ee4616a5498ea52e4af67d3e062629b1362ed4a8b2742a59e56646af0b5988af678de2cec2f77dcbc6294a2cc3c9467707f91a6d6a4bc2a58a1dd6b310b55c8a952b3deecb))
(k 7 12 0x4d8af26d4e26d865ac0c5e8ba166b5b086194a5d167617bbeca794e2edf653ca73eec22ed8a3eca71fe6b8751ef4361a555244c4db0c5d9a73f1f61a63ed8f754a8bb62c8d3a29cd75aadc2629b2e58a5296a087539f66189db0b14978c52a6c2a52d5ee13153b14b569b2c295f62758615ea72ccd75a8a2a74539f62cc3de8f3161a549214a549ee1ae9569a9cfb14a7b8ef638c797b0cbaf3)))
(br 90
(br 123
(br 101
(k 7 9 0x16919e102cf4bd1418d5223d66ff0cf298b325ccfa292b15a8b2967723eb37fa1c938930eea322d521fe7759821e5738cf4a1a5e774bb0c568ad264ee24e93678959dd2e25c9594b3ba6566b925e95a4e2a52b127ada5e77968770973b9c44ecee45c9e8aa5)
(br 121
(k 6 8 0xa2cad4e4ad66af12f47d66c307d3143e911506b6b3968599844ad6697a2c4c4aeba47c69cae8ab9)
(k 7 11 0x29c5c95e7d9033ed464ac3dc4cff5987b3ec2dacd86ad06293345599862b456a9c0f6774ad322bd5ab38185b87b56c9c5987f21d874b1666796e8e86196667ab66b457dcbc53966474a1ace0611eb3056accd3a59ac33e8a276d240d4e30d8a52c4947d667b08f9886397c8fb498a538ff23d668b8992947452d4f312635d1179a8b79887715e8b18ab397d15f711)))
(br 129
(br 86
(k 7 11 0xc3166494f60d398a6c69ae6ae2bcb3a187930cb979d2c4d9861b44dc8ccf2cd5ea31723ec4dcc4b9476d20fb57cfd310d6b317257b3e8b2f28aab8afa5f2db0a6215f1125a1bc5397d1657cbed215e69d143dcb59f13)
(br 91
(k 6 9 0x1dd86c529c9890f91a7e5183ccc56228a2f63b690752f6d3319785d6af3189a6c1ee46989234fcee1e47b4d85894689c4512d7)
(br 81
(k 6 9 0x5c8cf10bb4a255ea714a5c90f33c1ccaa2b8d6af44acc93935889e6d72623ee46a79259f87728aa706b0ee75226dab397854d4f96c961e08ea24ae35acd5e9b)
(k 7 11 0xb32e4d726c539666b936791666b852acc9b97a1c619ae4d99e950b3969a621d5e34d2d67c4c7d8872553653a269d0acaccc24a8a9a6c3b936b33c8c730c579674b13e5787b67c4e2228250536b918a4d87117c6b1dd674597a646192a5c87b29410eaf95ae54e1733b0a0cbcafa28c51c6b32b598a2ac4a78b3a2ad32f4d93f0f64dc8d25089a5cb5aef3))))
(br 135
(br 101
(k 7 13 0xabcb4d3262919268b0fe6b8cf15b3b95ab348e5e898b914334cbe9b44c5cacccf13292a968a1372b48c5c9234dd0c91d2eba7911e49913256c3458714d89b9199e52ac42e465186529c67a35c69ae412e4ccb4e292a94ee1dc97116a54d8c326d5aa3)
(k 7 10 0x136bb051b0cf6296baab32309796c4d36ad17635d8613622c9b38c4d460a989a6c5665689d153230cb30a989a2c1856625ca989a6d5b2f14b136a3ae8308f2af3fd279594b1672b618b31469b0795996f2b5d95d2ec5bcada725))
(k 7 12 0x256919c4ad23e14643bfcd791d843097642d230c341a5c943fcd7858ef152d791a57110faa29864fca5953236bbcc5beae56d4552e2247cc755ccf44553130a63d859d2c67a548744d1e5b8b935c568af44acd4627c931ecb72b69596667a3c2ccef4ad1e871722e5666ba8cb110ba491fa588f2cccfa2c4e2227458a2c9328c51a3c3fd4649a1d9727))))
(br 84
(br 123
(k 7 10 0xf3578d332dfe4c586ad22279a5498a3a30d9679b1434d133d91345986186751164adfe61a541de2279a956644c52bcd7e1872f1871108b5794a61bcd8a132c521e3fa6a7d0ad3a8974c58ac30a39d8bf43c4197e3ba8d3261a95972d)
(br 129
(br 162
(k 7 12 0xcfa79134754e33df6ad14a678a09d56e26c7dabc59b0c619263f94e871f659cec7db3d5a5e42bec263b3c959367dcc42556652d0467c75332f17e17e995286794b4f12f2fd5b41578bf61bcc778a55fa6e26caf978a78985997ea50ad2653e22d7e67c4ed625d3118a4d97ea517645b3e9e0ef4a9ec539365997e993cd864c45790e4c8af67cbdf711)
(k 6 9 0x6ba8cb73cc44d36ad1667996e4bc9b44d5a7d15a1fc33d2a52a8e2235de68b031e2279a54c5988d72cd2b166771e697a6c51afd4a9916e254f65183dace5e4ade6c3))
(k 6 11 0x2b4953148b987451ae35e2ecb05890e75254fa44d166184da2cad31462b0e2235cc379cb409b96c4d5a26c8b9454ca9458a7a89b4d961322ca992b56661caccb44c8999661cb65f0f)))
(br 78
(br 150
(k 7 11 0x137131367787d1dc9b65aec619114c9e617ead17e991e64ca1ebb0579b44ca957e6ba8e7e28c5b9e72b09b6387b61bbc638c351afcd791c0c898bf29606314ad2fd862fc2ec8b30d4ac5798c30eea565bdc48d160fa45b5c8fa56c37991303aab4c589a2c7798ac38894b1af4129651a24505fe2ec6386151d2e9e0c2a39dc8e4ad3)
(k 7 10 0x29689c448bb2c8993b28c9914acb5d9a70f0c52b4bf4c857cade62b4b7087518b92fd3279aec79a5e92abe7f031033ee5e2ecfb8891f4ade6658ad3d92f15b89c44958d35694ef317261b2d2e18a992062e4bf315f71114e5f87722d8af31f6619324698a1fe47c9cc545b2d4af7))
(k 7 12 0x99167252b492932c509965a941ec9529ea5798c55b86f17e8b518bf4c8a51367d14a9906b9792b53de68b136519123d96652c955a2e45b932c51462cc9b2fd32a55dc0c2dcad81845ab4c579996116754d4950bf4c91665a95460bf4c9e665a944cb1576f7125264bb91a1649c9789816f314da6606798f325c495672709b3e87b26d330356826e06ad10392a8c2ed03599035fa6440d665f92577bcd4ac7))))))
(br 98
(br 150
(br 117
(br 94
(k 6 10 0x2b5074b82fdfe5cc949ba2d3610eff3dc730d67b97eb71a62cdeeb94ca1441c2fcd63badccb9985fadccb4584aadccb2fe4a1ad0716e772fd329d)
(br 89
(k 7 10 0x1fe19683a5d861c4838f71cd76992b6821e64caee4a7905c9fef725e734c8792c499a0839afd4111e255fe484955cd964a85103525362564a23f612272b65889a6c47cade64bd1310e2e4de4ad1e1cdfe958388725e1e74554e267ba3c7bbfd5ab5)
(k 7 10 0xc323ab50bb618c32ed6b0708f33d6af310a4e90f5ac944b97642932136bb5b8b7162cb45c842dcf32b439a6457c94f22dc5caec1169b40972af4290713b48d7eb73cc39a467b4e87996e255133da6c79cac2556e136358ef2f5d88157c1d6b03)))
(br 105
(br 131
(k 7 10 0x1df2344531152d71deff1ae27459a144caed727f867aa44eae48e9fe33c995cad6969516681865b5cc33fd52b129e9986f4e8999ec6354966215379585ad2c359374f81c4c2a435abe666196a1733365a4a2ec73252a90bb35a753321)
(k 7 10 0x5c9664e88f5aa54b119e59c8477a5633ca5c0c47cae2630d130a94c8b95aacdee13e59a1445aa563110bd4296a3dcb15491321cb19185e9531317254bdcb0933214b88713e548f721d32ff0b50ef214cae566cb0d75492a40ca9589eef3))
(br 123
(k 7 11 0x4441fe9954881c4423e26579fead5aacc16ab34c88b40cb35b85a88b54acd0356b0c4ad6e88aec2cc54c4caf408b52bd1e30c5f90361a953af313a2644bad5662757a117530ee1b51ea513ac30a54788f59bfd52cb)
(br 129
(br 90
(k 7 9 0x3ccb72b5131770716e9b09b9792f89858a269b5b9e62ec9b83db4166995c81dd32b9839e60eec344c5892a898954ba6d6f2b0af599361865c9372f1ae4d88ea760f213585cacc53d870735c9b4a84eab44e93667cbc4ec444e8af5cc1e267b)
(k 7 11 0x5f87d17e8b58a1426ca7ab50241ce6790b741cfab916e838f67985ec95361ad869d0d74d86b97e67c44f345879a0cd72fe6635c4dafd322643dc444d94712b5153cf7070b10febf88bcd86a916e2e4c38389b41c1ec995cd3e5e18649536b70b9a7c1e4241cf32657ebb))
(k 6 8 0x90a269b1364452341e56c324297897ab50789acc4c88b4d867a2cb3978b324698a2e2619ea958b2c7f8c3838bd2cd0732e5e18653d254dadc7f97292b2c65966294b348d3683a6642bb)))))
(br 144
(br 146
(k 7 10 0x1072163fd9641e06b50af1f502264cb14f83c0d722cdfe3fd7abb0999f87d294993c82e51a855789b2bd7aeb0599fe794c8ff2e596d314a1762ec7b9ac0cb6996acb4e0e26440c739dadccb1075d95e5f8b95656e2ec9b65af5d69d)
(br 142
(br 131
(k 6 8 0xaf08526686bb1762bd6aa3ca43da56618854d92b10a4cd3c2e90a4cd0d769d2c22ec9b2847fd4532d327e34e6e4e8a94a48187b4aa749b9524ea6586eb)
(k 7 10 0x30c9b1664dad491a7e17f234eaec4acfb5d9863ed2b59bdc0eea9618fb5d8fb5989d5fbac136995a8fb2cdee25caf0fb319325ea744a50a184855e87da149d4ccbdd6b707dcbccf4a5521163ba572f4e83faa49d7f87fa46990ef4e9663fc6b8fe9d919d76169867d14ff0eb4c8eb2e52e4bceb4ed85eecb))
(k 7 9 0x2067b8c3758bd69a74ae97a2bcbb186eb172d33dd3a490b9468bb2bcfa1f675abc5caed3a2ecf73ad7a8517234ceb3e91a1eea95e82e5a70717aeb4e85cc8cf713aebb084dad4f705ea75f645bad0acb)))
(br 90
(br 142
(br 123
(k 5 7 0x3acbb30c4787fb0cb94cacc33e6a2e56681c447f89733e2e4d52722f2f1fe5ccad66cb)
(k 7 12 0x2cd1132c33e56a5a5415e4dcbd5a4fd4b8392f44d6e4bd13254855c8a1ab494adeba4951115e9f96667cbcb7a2c0c59a0626a8f40e4a8384c9f64dd149a82be8aa8ab5025244ae93514cacc22e065165626e7e26c9933cf2a997869a3ccf08f56a56b30b7a2c0e2640c2ecc3a2cac8186f33e5618667cad1f250ff1332f95adc4a5519fc1d2aeb))
(br 146
(k 7 12 0x27c56acc6792b59a544a99e0ba4acacad5982b5672f256a234c2eccb2fc8c65b3c514b9a5acebb0f15d8794b26a5152a8d09b4ad2b5d09aa3e964d65ead59bac0eb4c51669a548112f83ae51a5684693a56a04758f3698eb4ea568a264f31ec4c95ab31e65ba5467ac6bb03)
(k 7 12 0x166792a50311354bac4f952f71eef341c1dc9b42ac279a0e34cf78890f3dceba8a343dceb65a0e4fd0788a747bac243c4abac47dd6f742842c0c47d2aeb13a61a3ef779d7457a2626c97b0c870cfa2c4e1e2bcc31362bd1735cbc34e622bd9f138188f21e2ce3e8711f5991f7999f2f08f59a062bc8733c5999f2f03ca3d6657bce8b1375847acc59a1c28a8f59abc1e68f59bac4eb0deead)))
(br 84
(br 142
(k 7 12 0x9988899a665e1fe0e166679332f19f11a2c0c5998633d51898bf30cbd33c30cbf4e85fc8dfe26cbb2cc3f8eec32069f8c3959ce8a999789983823ccfa2c4d96eb0bb30c59bad323fe2215d47bac95bfd96f7)
(k 7 9 0x1370f332dee75a3c818af30dee23dd640d0f3dceb98ab42270781a1e2b5d652a7430c61badee11f75bdd961279199e4c586f714b4a97e23d197bbade75d0b144ccb3cda63cc7984dc5e5e33e2630d7ead818399f42ecbf42a745888f25c9d89b2c30d1f978f350e26186f35f91365ab5d745))
(br 162
(k 7 10 0x4bb4c15f2f2fe7f030ad32cf39a89f40d4a222bb34cf39fbdc0c64cadccb8e85b91c5b97e619765d17e7332e4a3cc79abc79b0c7d89b3ed2a26626b70ad102998e8136b795a0445986959292579afe06eb)
(k 7 11 0x2f45c94b3547479a0e92a3a4961ed305fc8de629cc31764d8d730cd7170f643da713838a512a5f986254bf6bc8c4ac1e4a2df3f16e97c8c4a97e12ad33fc1e3b032065e9e6658619a55a26417f3b5b8bf56907107408ef2f2fd33030775d9365f835cbd132fd6e65af63a12a14a993cd7f030cb2064aade562dccb4d8b75faf64aeb))))))
(br 94
(br 146
(br 96
(br 81
(k 7 11 0x1cc1cc4a8874eaee1233c872be06a712747816a4d4692f4ac2497bace61a423495849cdfeb309d1ce1249c939cc87a4e697f846bfc1fcca21c693ba75d611f0b52b2c758a51feeb308fb1a67da3ca987765bfc7db1e4e33ca731e06ad)
(br 67
(k 6 10 0x22d0f11950e1259aec50d4b4cd76274ff93b2c8c9ae5989d2cd77031666589f07fa153e50b2c41e96b384835acc998fe9f6bb4c6391f41dae23e9d23e7fa7d9628669ca44ee4250d2797bfd66eb)
(k 7 12 0xb79995e639661cd963bc659fc7fc840e69d53997335dc24399fe6bb4c5b8c75689f6b87fa7d9616e21642ff59bac5389f275ae2cca797c0c59976638bb1dea70a648632b339849ce6b3085acce6d314e29f0939aedfe0febb5288b2cc45c0c4753a49d035b966d36b8bb2dc63ab44e88334c734fb5c7f89f39acdd695)))
(br 90
(br 132
(k 7 14 0x4e91ecb0f332ce622e065da9c98a0e3cceb1debb1f70397a6c578d33ad3631cfb4f431de66596626dd72f398af26c579368509b6b94e5987f659ce9629c4ca6d760f6a70f6429329b819ac26c196a677b2cb34ca1c26c5793a4d996064d420f2f47e9633d7693d4d96035a1503578e60d6852ed034d96566a3081a6dae2ed031e669a06d73d90334cbb8387340c9d2dc9f758ef1773d1769b41d6695)
(k 7 11 0x41d314d89b242ff658ff484475ff27598839f53149c41d364a9324ec85aed324e2ec2ed3251acccb7f8b332c4ab4daf0f01950747546af53835946af5986b29441c9d51c745196e3998e90cc53626d0714e5b9662753683a54a7a0e4dc85af0304dcbcd61855126a69c1d0e23b513cd074a881216879cc5454a5dbfd4610735acc43897cfd0335a6c4d96e4f99e2dd3a956b88729443a749b2a2a9a8d96eb))
(br 78
(br 117
(br 95
(k 7 10 0x2dd272ce6bc2c93c7c40d6e20cb732ca39384da0e8523e7da8ccb9a851d4d4b10651d1e1721106659e65186114727859274bc9bc2e0619641947271465b9cc51c0e3b51065c8cf328c6ba0cc24fcb742c309ae7dcd50a1e63f96f67284d73ece64fc35d5c4dd2c9f8fb9784c9466b9bd460709)
(k 7 11 0x51adc9098e578fb26c839f64da544bcfb849ad6e47c2be12a1a3e9b10aa5a064fc1c4dbed46b912141d3e1033d91d3cd0345a544f6ba399ad6e27ef340d36d723e87a5a3fd2f21e1fe5f358489f13b51d3f1f43c9dbfc438fe54d434d8735bcbe42cb))
(k 7 11 0x2461373f51bec7d94e48d7ef317e20ebf4d8fb1367dc8d0724683a9c8394abf51c0c4855e528ff8782de46a732ca7a7e26e9610f35659df070a343cef65843b2ca34da9612bb05ca12fb3ce7e40c206a35c92f4d97f0991840d469b2fd4ac70518a34dcfc51a07235c86b12a35c8dae32cd70c29fa4683ae65a47cd71fe26d036bc1e42d3))
(br 132
(br 66
(br 93
(k 5 8 0x9513e3bd4a1dea9cbc75a1d3619f5351b2c254a39493f54dfeb3)
(k 7 11 0x59194ff1433f94347d36cb14b4dccabf19e2fccf9b9fead2163790b5f96e54c65d0d0352cfeb91663ec8f20e3ad36478537dae4a38598593767acd465f8a31de28d2159c2c99946fb1074853615b37166b951c0c2e423ab4bf518b30ff59d0ca1c0c6ba6e5fc8d36eb35abc8589b839d69989b27cb3438b73ac7facc839d67f4a9073acb30b3a9ae447cb330ab546d3))
(br 81
(k 6 9 0xa9acd4b1423294abb266a989ba589ba7a870326e7f9965f8599d4a55c9032955b2d0f659ca147d9e598cb132bf2b45091afb758fb0fb57c8c4d996cf11f569367d996eb09b5c8af56acceb5d)
(k 7 11 0xb3459231fd366b1724f89959a1c568fb40cd32cceb4c8a716699438f32b4599d6995fabc5393626c539664da64a1948a725e43accb70eb2ce7acb7faec4c88b1ac875095a16f211233ae072f4d841bac919d6993cd7ec7)))
(br 144
(k 6 11 0x6bcdcff035a6495599964d946b91febb09f916b37f9723fc650bf32cfe9fae54617eff06b4d946b957bac518af28df63ed03206eb4d83ed0b4dcc4a53ad7ec7)
(k 7 12 0x1361ac6151ae42a695acdfebb0bf2b5469b81ac61519535dacccb2fdfe14354cde2dc2fe070b49cc2a35cbac4c52a518af35d1e1ac9528dfe10f4da1c59a54a98ff4ed5330a8d72d32627f9d626dde3aca5b4c69a1635a8d7205385bad7ec7))))))
(br 150
(br 90
(br 101
(k 7 14 0x97ac2973ec2497bac1accf89913475ee84889bdc6b8e64d83f9dc9b3ec26a68f0d73ac9b38a3a0e69926e1222cf7025f5384cf4849d707ba9533dc5bbaec260a5c4ba1e4bdd69b3eca439a56304eb226d7294ee4d88e94a99305129d1075d90f3ae5e34e263acbb43852acdee14a7726c8f9c546ff)
(br 107
(k 6 8 0xeb0737589f698859ccff59b04424c15984da744d96e7375cbc13b034d8ff59852d36ff23c26e069d69c1c478892553af3)
(k 7 12 0x20e7faec699e60c78ec0e5e9b01add7614690f40c2a94a8ebace206b42977091feeb40d3644c44cbb4dc3c4d9df0926e4dc0c21e7338884d4d1a4dbad3223de62bceb10389a3a26cbb8485da8c85a5c51a5e5775ca477a1e69a3c699d65dbfe0e42451bac84a167311344a3c95a165188744bfd82b3)))
(br 132
(br 74
(k 7 11 0x3ccad1e656acc8386b4d87f9ad66b707f9ad662fc7f16e3fa15d6a303fc8f429ac81a967f83b4c5b9e63cc8fa2681ab4d6c71463fc9f4c8ff428f32dc3f98e99102399fe8577aec48c973ad6e35de62ee0e9d0c734c7f93a39aedde11635976870493593d20685c64ea735989d27c3990735acdaec1)
(br 82
(k 6 10 0x20ea311e4e98ef32cccb0af2ec8559cf432dd63ad0732d4663ae45d98e5c9661debb1eea9305967d1d628d962bcc1478a35c8a30d64dc4d2740d8ead)
(br 154
(k 7 11 0x4d9f432c9bafd4620e3ae5ea35c84db2c35c1cfa8513a32cb33eb046999634ca35c85193675d0d8e26c35a3c15ea3a1ca426d5e6986b51ae50a1d665a1c4b835d3d5e2bcd3479531164dd3d8f13083a5f5b15e63d0e4623c6ba79292e596a31965998e47bdceaad)
(br 66
(br 178
(k 7 10 0x2cc6582baee5e9b1071372f598a35f877a6d972914b69aa68f0a35999620f3d1d72f4d97eff16e5989b2a59635c7bacc4d93ecb7f8f7479f425e6b5b8b720e9710383a6da613675c1c26dd72f5783fd1f1fea6cb207071ee50ca1addd681cbd46b9)
(k 6 10 0x107146bf26c87aa62cd4394cf45b8579adae0e66b3dc7bcf56627c4f952776589f8392341d0f44c77cbc8f20e97bfd367d0d328d7248cf732e527f8877781aececb19e359eeb314675d0ea6ad))
(k 5 8 0xb0acc6995e638ba9b196185035ca8c3cdae25c9b28d96a904398e65aa4fac1)))))
(br 96
(k 7 10 0x3ac51acccb2423eb5c3acff599ae95035a25ae3fd6632c1adfeb33e8cb52839bac399ac7faecef06b699d6d74aa641fed35684a8d6d36b87d0a5899470f65d3c23cd320669a2675b1d5a13a4a95e2553eeb0955b8954fb4dae0fb1335ceb2959733)
(br 66
(br 76
(k 7 10 0x11d0cb4e9fe63a942bc5fbacf78e8bb0fe4dbacf75298e891a6758b31d6cb948699ee5dacc5c5a6cb7f98e7d1d63fd761ff076998e951ee1467726dd613703121b2a82eb9783d936d31652ebae0e166a32a62dd4390bac8fa5677b4d96b9)
(br 69
(k 5 8 0x44c5fc0c31e265f9666bbac43d136987d152a57b9530fb293fdd6cb067bae6e44d8ef3)
(k 7 10 0x65bdc31d5a5f9666bc0c5c9e6166af11ed729695ae60ed317e658c7448b729465a0e972268fa0ea35cbac1ee69b2cae34d1e06b59adcaf12e83b4d720d6ad3cd8e3dc79b1c41d9e26cc735b4c9792a25eff65aee9e7d1d63dc63bad5a17f032ec35d6eeb978bb0bf2dd124fbac3fd5a6b89528d72d3838af3ac759a6d779854d4af71ae2b4a35cb4c5293a4fbad9733)))
(k 7 11 0x27ca53cccb28c32cfa5ca64529ae28cb75c9962ed033ac34d2a2fcd775adc75825d2ab969c1c294eb5f8eb6bbccde1e6d732d162fc7b9d6cb4ca741f59633d5a20e79afc7990769b5c5184b9f5eecb13632dee698cb34dfe26d8ead3a8d70f731de6bf08f11e7d7bb2d4aa9)))))
(br 142
(br 96
(k 7 12 0x63c0c8192e63c841673f1665a94b2118f358481cd664ea146b99663a945793e65966b57582253ed729c29d6b2912f56b1e066b13a638cb5a8c71fecb52a8c28cd3568bb5385abfc4287d5aa3d6647c7f07d42839cad4a8f0fa7596b290b595bfd96f70bb5388f12e5dbfd66176a726e2332fb09097facce631d4a13b030819ae0ed36b8cf2ec9d2b41bd3a2d439dbd3ed71163989f1bc737facdd695)
(br 132
(br 131
(k 6 10 0x2bccb09ac8646bb2c25c8a1a6c9528765136b594c0c4d521918a1a5b4c16e952fca32cd0a4dd43908a1ca60607f56cde6aeb)
(k 7 10 0x48cb33acb51d6ad1762cdd631d5a951667590a5a848d8f352947fbad5aa326a0d6855789b5a84abbd235d8a1c8ccf15b35176ef7d85c89b63d3e062cc4d50abf17e4fd034da648196a2fd0ab70a1b1e6aad75cbc1467ba15a61aca3146b333ceb0b333e2eb5949437f8eb2fcf728c75854cccb37b89d21546a50cf3acca19f173ead6c2cb))
(br 144
(k 7 12 0x59bdc538b5598af5f937031663ed3348d7eeb0b32fc0d650c8e9e9b8184ea6caf3ddf617efb75a8c639a62fdd61f6eb4a87db1ceb17659933758bb143aabacf77dcbd0a5aadc579355c89b1369aaed3a2cdd645cb512a5aa65a70710a2956b4c86b9989f2fdf64ccfb1f68594899294a3a15fe3ad074d47fad5a6085b0badeecb)
(k 7 10 0x28d4e22c995f8af7dc8e5f03052afd32132bf2556e132bf0bf4cbfd96eb065a8c4e9964a4ffaeafdd631c63afe062b4a71357594acb7baa427ea341c4fd6e83b5c97a527fb2dd628d2f0d34a94707818a8acc23d4a75a527fb2deeb5))))
(br 96
(br 132
(k 7 14 0x232939ce16b30d78ca0ed30ee93a2621632cb12f50d07538eb6b820d3d0729ea19dc43cf43dd2148d134bcd64cc83c8d4344d0e6512f91a4e899075089f24e7f3bccb5365a741aed306b85acc32b2e7a1423eb2e9e2cc43b2d5a42c65d3c659767594773196ada18699acbb0973e90ecb196eb83ca479847a2c47abc8592f359cd6627da611a4aacc0eb5d57ab54635c3795eb375cdc4786b899dec7)
(k 7 11 0xc72ec49deecb06b31e06147033dd2153823e2e5ac9d66af2069984ccfa5ab2e4e14ea334cb332e1e1eea31ee87a3c9d31ea215ea32cc3e93acb90c4c13a971574ea7e4232e1e52d1314f2114ea1a0f2914e9d81b5c35e1644d1f1074fb5ccb9983bb2c39acd6aeb))
(br 132
(br 86
(k 7 11 0x3eccb0c2a509b67996a90a3368479b4ea429038387f217570c22472f2af0742a8e6e1b44d8fb48d0751a1572af172254a319f377988f0fe9526633e96a307f4d95e6b83b4c678af3de6e32c9f5c9432262be86b919e5f95f3791bac2a4614d89b8191375820cc2a31f681a261d64630a6c7ba26eba1854a3c9711330a2de6c7)
(br 66
(k 7 11 0x652fc579d640ceb5fcdc919f62bcbf75ae47b9d648d191d67bd0c5d8eb358b37b85951cbea62a4b30caa32fc195469b1767b946758f728cff43948bf25ea334d72cb0cb3592a2ceeb5f8bf34caf15e5fa8d723acd32cc75afc1bc8f33d663ad7ea39bbcc5a95e6587f7597623cd709b9493acb2fc1fdd6b9158cb16665d4d370a375ae65f07)
(k 6 10 0x31cb90c70d23a90353918b975a6c919d619ea11d69563bcc1ee43a5c97a8c9b4089b2865234d72cb15e13703518d307569b2c658cb94972eb4b87d2557707)))
(br 144
(k 7 9 0x29e98c0c5cbec276c2eb176759332d5a61a7132e4eb51c1c75972638fb35c3ad46bf29d3a1d66ba74c72e492f314f6989d75ac2cb166758eb5c8d71d7371d6b91463acfb5fb1de615e2d537032eceb8382fc9f999f6eb0fb75bdd9685)
(k 7 8 0x91c0ceb08b75b2c28c91afe0635ccb28cbf75bcc3cccb7b90f17ef332dd62262fdd6a30bf759eecb1d64c4eb5f88f3aca57bbcea2a921e81961758d71470311359bdc255136bbade68390f2268fa1eeb11f75bdd96b5)))))))
(br 90
(br 142
(br 123
(br 101
(k 6 9 0x294ff4c4cf1865285f4e99e4780e3613ea5d031714a4add630ceb949fea925e3ac12e7db0c7d0233d7226a8bcf4529d65ccad1e08f4ccadfeb3)
(k 7 11 0x27cc769a3ca72962be563fc95a3dd6b3049cadd645d864ac2a5871715f037d8fb30cbb28d7216f035388fd4463972cf40c30caf408af47972fb1fe33e6a3fd532b252153494ad32eb59cbc27da6186759f6c74c844d8eeb678d31f7035c8d33ed4e2baa8ae4a49494fe3e31dd69933d6711))
(br 117
(br 89
(k 7 11 0x15a8127c930be6099631cff8898c204662a4d34ad9683844a5442d274aa4d8227ea32069fa564b2925e3793e2ec6b15e35976a3408a347cec41d030a949d5b493fc1ae8b2b97856d152b40e26204bb1fe89518890ff4faec1bd8e47a4d2a99)
(k 7 11 0x11ec306342adc97095d14d62dc8fb4d3a9f11ea91f635889adc4d8c6af4ec0c26d2a97863137033588f22532c712627c69cad1e23c9792a7b63b3c3053a67847a8d522dc9b28c518955b9369d81b5c5159e44e56cb))
(br 129
(br 91
(k 6 8 0x4d9ae9544c305074ecec568c74d88b6ba6441cfb26e5e24e263050744c730959fa6d4e4fcc141daf29)
(br 78
(k 5 7 0x1ae9913648d4e6ba8c4da46ad14e1dc896bb046b8a33f9de52d21698519dc2bed73da553707)
(br 92
(k 7 10 0x33c679ec5992625c49a55764d8792553b4a45393e4ab3cf70709b4a9251372f3589509777a0f211aa644c498d0d074d8c333cd34a8af34e2612a9326e5ead12e5389fc95174ecfe35d074f9230daad2250726d5ea3)
(k 7 10 0x51a9c9794628ce6b30469a66b59ab4979ae2bc57accd70b397a6d4642cd30893995eb310b1474344b5d8215e2cd864dcbc2055f43568c31a6a718657acc2a5473b2ec1751328d524aa429b83ca426d321129909957b05662ccc307b35a6d5ac7))))
(br 132
(k 7 11 0x29c9b2ec97936568ad85acc2767641c6b28d9f3516667a0e41cd64cc1ad973b3ee5e1762ee76b341d2aef06b598a72ccad14e6b98669a558229c6b95ac39789bb4e0e1ccc3077a5e664d696699ac3692923d522b41de5e9741d02a365c5c7d9ae48d360d723598d72ccfb518d725d6e143a5becd30c334d2ad710b35acd8222e77a5cb31277fb047fc8c5cb3d961363597667c8e0f21)
(k 7 11 0x30c5d9f6b926c95acc4dadc8592924e9933e56c125665a224d53f4acef83830acca9518cf19f350af57cd667cae2623cb92ccd71ae304b333e4a9519645dae59a8e4e10b3988b4eb5c35d323fe623fc8d265663fd82cb1664a8a72cc9d2965da548ba529b2e8b36085dae457936d719e5daccb74cc1e42d3)))))
(br 150
(br 89
(br 127
(k 7 12 0x30432d2b2189528e170f085519074a90ed314659d2a4fd2747e5eeb1822868fc8c51c2e1244ccb4ac478de909470b8789921ca9a8d13698a34bdd67511615d8892756d0dd69584c9532b65bdc2469dd9d2b4a93b909234ed1f51a5e88890ced2b21d964fd574ec9727e95a1e0ebb)
(br 105
(k 7 11 0x43d1342dd68f226c709527e16731de1052b2251e44c5191f1fb0b2c8590e518991733b908c72e485a3e6b33cbb4ac946ba262568f10e4cb1dd6264a35cc44759093ae6e3ac40ceba3c265221c898cf2ed0e991d642a8c5da557307)
(br 149
(k 7 11 0x40d0f1967d30c2b47bbce8aaf24a65a0e79bac83865d161e43dd6732264968a24a49c3c4392b1147c49c4dd67ba3c93a067590313247bae2226c2e8ae4dc0c4c91325536eb83873132973acf765ae47b88742d823ad279293111eeb44e2244c88bade6c7)
(br 61
(k 7 13 0x5dd1483ae41f48f89bdc85a4ec70bba1a4e2bccf1dcad858bb2a52742e7f0922279a862a48db090b1728d44909212c7568b92be8d2a60f030cf1368384dd2e42af06b9187385cfc91a16c720ebb8482ed8e47c8d137b851ae4c7089859cca914341d72bb878b93042e5468922663ab44bd21a1a269b1765789b5cc1e076d24e41d762e4a3172bb878c34bccb3cdee42d8f1f)
(br 160
(br 99
(k 5 7 0x26d252cea1a2711112f322623e877588491f75cbc8fc4cea44c97c0cd6ad)
(k 7 11 0x1decb0ee27685c3c93bac89c0d5a3ad251decba9a0497a0e7b9451367d758f31463e95b431524d89b3ec1e0641c2be870384ca477889a6d3b32c4a87551c2e1e49d0b1463ccf22275b47d0f3575927425133cccb1619a96193badee8f1d641d3641e1641c44d370f13631bae6a0bb839970f77826e86992164da8c1d45d4dc1e06b9))
(br 171
(k 7 12 0xa989bdc65856d155e12ecb618cb1369ec2ce61128b112cb42c42e7a97a269b4785d8ef6587385cf4659770727a90a5e89a6d730f065d4e4e48646196a949c79bbc2a6732e64225c6b94c2e7a24689cbcf34d90b4fc9da1697bbcb6927b8cd55a1269b32c6b83c2489a161ef354291342e964f428ceaad21e899384fc2c2f86f5c8e70f41d76eb)
(k 6 11 0x11342cbb0f342e7e44d1f23e67c8d0b4be964fd2f5dc245d93b838972ee5f0f19647d1379bdc798ef26e5e2ee0f03)))))))
(br 101
(k 7 12 0x274ff1764ea6c7fa626ba2487891a6dfe7d146978ad33e262a6839c43eab6120d783ac513698679f4a57b89888b265aeff1fe9b10248c4bc1e5221e69a6dfe7d908294cf87d14295ee69a3cff95aa423d523984e8a1cbd0b4ed73214b88127497a768fae4a9bfd764f49aaa72f9389dd14b92764e973218784dc844d9274ea1da6ef)
(br 107
(k 7 10 0x88a0eeb34c619e685883c2cf34d8839e627e167369c845198641cf34d8c32169b878f313f4dc1da6a921e19e8f2749b798c143d862964fb051113a4dbcda6ef0a3448a38391141d3641c4a9074b87b3ad468916e5190790a969b398a326c1ed37250b0c85124dbcc28e826986998684a54f64a53b0f6954dc1d3a264889ec88a86a30f669c1d7303)
(br 92
(br 131
(k 6 8 0x85aecd30eb5d8bb69cac758eb4d5215da7c0954cc3d762eda6ef17630c21686bb468c3132bb7787b2eda64c49f254519653703)
(k 7 10 0xeb30c75a7c61bbc7ba264d88f3ac9b61b1c8992651937030bb19eeb34d2a2ec67c2cd390839b4cbb0cf85d2d2163943121a187f2bd469b81c9426d762eceb0bb4ca2644dd69b6386b12a2658e9b818c323e90aeddf2f1762eccf758bb22633e56eb4f8679ec6783db3cd335c4c6993e30d2a9b818d33ac4a8d634d1f2b25e4a92b75a6c619d612b36a3da64dc4d8e30cbb1762ee5f0306d43b4ddf11))
(br 86
(br 99
(k 6 10 0xef84a26f32562152f49e2624e8f25e23e871f3d91f44c89a5d0335bac3adee44626d325e8986b81952c323e4c622246758d703978ada168f9d44b9ae269b)
(k 7 12 0xa367c4c478a1a3d9eeb0cf89b4c619ee28a8f3fcc333c3586b24d6e67a7dd644c479864da55a72b023e26a36790f3dd8644cc326da6a91e61164dc3d8669bbc30dde8387d0af2dd2634d9e5f19e19e63579a66b8990b20eaf15ed313617c6b26d5f4320e778f64d96e26cef61913699f53b03))
(k 6 10 0x63bccbb20ed308894d0734d76ff0c734c79a0f033588906b4cc8c4ad3ac1458993cd075db0c859869192369a064c50313d98b4e2216f03979030a5c8dfed383945274d309d90c25e69b))))))
(br 129
(br 86
(k 7 10 0x15e3edd69d0a33bae406b758a31e6634bae92f0679dd734b84cd475986598631fc84bbd0e29c6796675d143ecb32d8ba4d4d709978a1abd0715efb2cd46810c134d8631dd6166c33ae8a31ccf34d724d61295)
(br 78
(k 6 10 0x182c31075ba6c1ec4fa8df61a66395e7b0a53b95ea34da0eb90a35c8a35789b41e12a708b254ca2dc5b8fea33b93f2dc7594aa31ed361ec6b2424aa6e0ed7)
(k 7 11 0x29c9b84cd435d6e811022cd8e5cc8426eae2be863acf61d69529c75a6de635c9529d8235c26f234fd6290a6d6f5d28aae95e26e127584dc24eb2baaf598954243bd75ae35c51642b319e6b907224cf59a54e610983844abd46b30a357a9c0d70983b5d0226ca70d32bd368521290a64a5a5e849a62cc87579ed728d)))
(br 144
(br 78
(k 6 9 0x18ef324ed31729aaec8798ea50d3538a5a4ed36b8619ae848e693a2d96c1216255e6424799a6d7a5884cd57707)
(k 7 11 0x167090a56b8bb29566ff069ace8a5284db2c3987920e815da9c67b5e122ecb343c26566d35c974305f6599962cd07798a52cd073cd76286cb18259c2e1e1079b9cc4f936ff2e5a62e49b12679acd8e7d1662cd86146b3578c326ccb28a6989941e12b339828d76a732c8585db4e76b37f8b3166af20e25eb379aec59a1665c3c47d368389959b4d728d))
(br 132
(k 7 13 0x24e67bec35d9eeb14e6bb4cbb107468fb28e40bcca1ca67a5690712f2db4b83a34268bb49cae07d136534b49d5e83cf407a8123e9693ab66ab313a2cd5ac712a4ecfb9e92f2b53d276d342821d1e3cccb30d3b350a71ad6681254799965993569a142cca74083c9f44da34839829d9a92a73a5860b0cd327a21c9556acc4089d9ab2e4e4ec53a94838999eacc65b3d76ef)
(br 117
(k 7 10 0x34cbb20f3b33c67ae49d93a67b5ca297219e27d7623da6b94acac2a293a4c4caa2bb87883a348116d34e0f3d12740ab67e1f45c95b519a847caf3f15b878578fa16d3146ff24e23cad2649587caebab312f2553a26b4b4bc4c9e667a555ac7)
(br 135
(br 174
(k 7 12 0x22e63ae469cfc6589b35e1631d0b69cc41cdde32c9b34c2565626ccb8b98f595c832c9b34e2eb9136c79885da54c77f8ef6bc8c539966bb3c3e8755c8af30cadae54535e961af4b2ecd31fea2cad0e2575f0d7679265da652a35cff2e485abd46b3)
(k 7 11 0x619af4b1ae658ad59c9c52d86950c335e2e49c4d966d7a98bb32c28d769f08b9e48746acc6196649da627576955c84f5664acadfe1864dab58f5125645d4e659de174a35985caecc332c568af858ad264af95acd0245c5d9a661cacef0ad26e1695acd2b45))
(k 6 9 0x6bc5cc715aef146b30cb35e2e63931304cf778871fe5ca8d675d1de659666b8b35ccd4779666b8b335e163bd511726b9de59d763e95))))))))
(br 86
(br 146
(br 96
(br 129
(k 6 8 0x4ac24458c39995d51835afdd73721222d67284fb7588722c7da55869d2ba20cb32fc5997ea39a8eb30d2ac7)
(k 7 11 0x19e659a62bca334d6632cc31868b2bcd3778a363c243bcb331d861674b848a53fcc34ac3c4294b11e7fa145f85f99e6147cd53e255352baff59831afc8ca6a8710e4ab3d8eeb18e699d63ad7e32cc32cca316251b4c5f8bf59bac699867597ec7ae8d33ac4f966619a675a3c3bd8675a74146c3698bf75b1e6a3ecb334c7d8b3459466391f23da6c30fb18667a3e563fd6616661a1ccf63bad2b27))
(br 132
(k 7 12 0x3ec0c6bf3099eeb19ed311d48d29123358ae30bfc21653355783ca3da6b31f63ce0e528851856652cb333da6ef0798c67f5f99e1867f27c509f6bf4e89f2e409b35cbc26a8cf653a044f8a3919518394a679372fc810fba8cd5d665578a5c1ccf19e4aae5a7031023ac6b9a97e0993cdd6bfae93f2943a8c2b3216cf938ef1d74353c94a162ce47671d6bf1363cccf75cbe06c7)
(br 78
(k 7 12 0x12aae8ef31c959689523f3f93b4c2047da7d5e0d7512e53b4764623b5183c0c1f7275b97e49d862fc4a97f270bf939a74b23a8517e9390f354f831afc5fa64428aca5e8330c9a98e4e8712f418d652d2f4797ef36387d50c9593617440abc9f7d92f08f6742c45a845ba32fb5fd142bcc326a8e875116264fe45476cebf358a34bc45afd422fd1d7dd4606eb)
(k 6 9 0x6b3ca040af35a060611e2bdfeb30af2fccf5cc0d0aeb162518691deff2e52ad30264f34abae4e137312cceb81867acd0312ad30873cd7e17e97bcccf4abad0ac7))))
(br 132
(k 7 14 0x12925ecf3bc32e531728610a54bae7e4bc57afdde12e67966af304c334c519ee69b2e2e2a428d2f75d0e074522e77a064bd4363a942fdd63ad6642c99638d3778c334e2e41c3ad8f4381a5434c4f97eeb838cb50d079d88f18281cbc5794663d0c69c1c5cb2e2e1a675a3c69ae43ac7b97b1d9f35)
(br 129
(k 7 11 0x50e528515e69ae42cd324a4cf2665e33c99a187d42b1ca19661fdd69484bd36265d67f15e75b3d8ea9051c1c9b3ad0248d073ad5220ec350cfb4a87d8fb5fbad3b20f179a92f50c15e5ba662622cc35f85fccd431332f7dbae8a9d18611242abceb12ac322e67a958ec1)
(br 117
(k 7 11 0x12b7fa5c23cff4f9663fd1667a14618994b90ac7143a28fb30d2a0fb2a9a617e8b3ecc69f0a1bed3f3b9a89b1437da0cd312ac317e6313e7ba658e9d19e6188b0cfa1bed3e3fd6627c50df6256667b24ec334c6333d8ec128aa59338988b1867f5f85f8fefb30d2a574aecdca192b97d143ee8a32cbf9aa767631d5d13e65d153207b4ae8a63bed9ea9)
(k 7 9 0x12a9d32c23d86c120e41d3b33d46085264d667cac4a8d69d99f3589cb4264c35998e254659a661cd5454e88b9f669a7c2553561816e568f8bacc599f64d5861f4c369b1d823fc3ecc759abc63a2e9ab0d52f7)))))
(br 103
(k 6 9 0xfb1970b3dc276bf51c0c40cfb5fbac608b3518b37b8a9305d73722e30465aa5ee0fb95b0484aa5d68f099908cb84ae484877c8459aa459a0675c25323ee2292982c7)
(br 139
(k 6 11 0x1529289b0eeb313abf495462e60f032425487dacd462a596f716656c570fc934c9868185cc0e0e2a49d2e4f765c245f99653865bdd1e1eecb2fc81a9d3a10b49afd8ec1)
(br 76
(br 99
(k 6 11 0x40ea2bf12a0fe81afc9b3be5f2d0f75987f1ed7e01dea2ebb5ace5ea916677a0617e778aa9592c24458935fb0426c91afc4d8eb54acc599364ad335dbbe5f21)
(k 7 11 0x17e65aa41fcff5d8fb32d521fecb459672104accc83a87215dbbc5983fd96a99587d9fc59996a990bdc2fd822fcbb22e424fc7d91f2b35c7f85fd14ff23e56cb5486f23c84a4215d52ff59bac2bd663bc61946d70fe7788354afd3a0dabb2757303))
(k 7 11 0x274c7818fb75c442ccc375c1c485ee22cff75b2c5d9966187fa56c34a9371d68f14e9d4fa062fd8ec11d60b384bae0e48484acc4e9730351877a74b96585f94e9f1d695a3c9d608759f7212cc5cc0c16681a8e132512d20659c25d707242274a9758a97bb2c2ed7e658659d72b4790335ca708d49d3e3dd52cb4eb047f3b)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [100] [102, 106, 104, 126] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e5) h3 h15
