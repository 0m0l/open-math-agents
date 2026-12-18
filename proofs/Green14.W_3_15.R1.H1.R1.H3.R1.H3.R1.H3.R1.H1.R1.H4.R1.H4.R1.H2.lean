import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H4.R1.H4.R1.H2`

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

def rootR115 : Nat := 0x2000000000000000000000000080000000000000000000000000000
def rootB115 : Nat := 0x7ffd0000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106, 104, 100, 105, 107, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 96
(br 118
(br 119
(br 141
(br 81
(br 86
(k 6 8 0x26a2f653430777f8556131f43d7c4e5ea142bd22a8784ccc7c887849251397f88784d5421e133d3e94307)
(br 93
(k 6 10 0x1bc775288d3a9273fe4a7d21225c77528657fba44c97aa10653a8754c8f952ae41fc97388ee2f437a64faf5)
(k 7 12 0x891f452d5349512ff212e90da838849ff554cae450cf254d4328699968bd0fa99aabd43a8890ea50c1e6208943d0d310eb3974a4a0f942542264875c86d4cdd265172749dc3e94307aa83ecc54325a4c55b3ea87392224d61225e759c86b7cd55ea9110924aff44821ccb090daff14332a7aa5748aaa8687286ff49dea0f59c90930909939d5729f)))
(br 93
(k 5 8 0x1be77330c650841cc690a85327f24274a5c3d4b929874c9c74bfc90bd43c89174ae4c69f)
(br 79
(k 6 9 0xa521d6f1ad330bd18dfe3d4589d2ff1d327488654cc6295a50d4263438e90c6615c9fc424f52e50e41c5ccf5213a64697)
(k 7 11 0x2845ca64b10e61d29799a948f8f53fcfeab1564b85c94273438b91fea12965e1ea5caaca59e8849729d2847faac22c977ea95d27507d588c55285298a731424c87352cbc5153139ba41f2f531ac51e2e43594af53a4484e95292c2857a314a52e4a6874b83d5073f98c509723d41d57287a58f5909d27355a443f9334584e5ea7909ecccc529a1d2ead))))
(br 132
(br 153
(br 147
(k 7 10 0x17aa12933b1ea8f08756b0c9ea927517e47d435684fc16622edd371262749059e9057ace49e8a19ac044192e4f9354a5463a45ccf482bd51e27a8715a5089f5cc144bba431ed62649fa9a8cea14a7708b43ab58755)
(k 7 12 0x53d7663c84a4a6e27ca3a78990c251a1cbd17b2983c544f9462949f3a44fa8480a8c4b887205464fae4ca4e42e56b3b505054485ca7e7a27cc720a43a5c63902a356c7c13a835d85d4b82ea5cbb28c8097651af4a539857cea27267309615562aa3142284ad948834e85693a590a69f5ca5d0f17))
(br 133
(k 5 6 0x29e404e717074c867648686bb22a9093940482ab63ec7)
(br 157
(k 7 10 0x5c9129e95b1f0ad2463eb308912e1635541506ad8fb1c22cc61ea9112e508b54c92d4f54a2429ed0d57013990114a56cf47a94b490ad8f8b12acff5541c9c5284bdbe2e4f4284ff4909d3b8a13fd0e4ebb)
(k 7 14 0x13d0e3f9d57250a029e8a11d5120a0d249e2ba1d5b1f08913943ab63ec72deb1aec5591e4f88315aab638fe2b51f519763f4b51324f9055589f569fcc713ebb27a506eaae8651d283aa9762d45129265ada8cea0bb52a0b5d293650bfa4d554327))))
(br 138
(br 122
(k 6 11 0x15663d642c8b55ea642664ea598e2ac55933272ecc72cc4499a572125685a4214654d23588aba5c9c2ae56c788d2428d0e28d325589998e8712e5d9e499a8d7b390519ccc71555895551a3e66f9)
(br 97
(k 6 9 0x4a4a52ac1fd5689116a11164154ae9027697493fab43f8a115a7f5e8a528441652ad45ccc2f68e9c8919d6928390720e3eaf6662f4fb2525eccd5aa3)
(k 7 10 0x44a573113ee924a28cb127dd2fb0fb928a12b4fba4882965211f7497482fce62fc8f99a845598e5f8ab838bf23cab31e567d2c65d895c9d065188723c8b99ba662a50bb5994b1f546166c710ba3a724843393f4944a8cbb928892fc48a8cbb508a34a451be49184e6972351d255aff)))
(br 126
(br 147
(k 7 10 0x1294acad2521d25ccae6214ac590c144a451c04406476f219012b9294849494a27c39946875cc06662949d485292e577170b5989598098a315010ca568ad2ed7e54e574952845c04a12b5861cc3f92e4f94348cc343d2ca3292bf4157311)
(k 7 11 0x11f101252ad8fa0ec303fa1e4621e3e8bae413ea3cc60e8fbfc5c8b95182028751ae41fe3ec33084050751b0c82a0e8ba94e7332564ad2380891a57115c92b7fb1c99a460f290c06761312033b8f880cee2e2033b1f2988c5888594d6028791d2c438f94c50183895cc60a404829460b30143d162f335ca5c90a224862e4144091b175c9febb))
(k 6 9 0x14342d5701095a1691558a3a9e99245662444cc0546ff088cad56f51ea3d485b165621c8b28c4586b439327311650d568525c5155982c9e02a5)))))
(br 99
(br 122
(br 133
(k 6 10 0x39aac2630948ac49ca4c415263dd05529012cc8aa0293589154e527519471ee4960b39406de8f20a194438beb121305299262868749d469f14624ca314649ce5eeff23a8a93750d3b49e12bf)
(br 98
(k 6 8 0xa508b1fe93529e42acf77fc742ac9f9992f7bc444cd3e24dd623def1708f529562c444c847fba5054f8938afcad0f11121958b52967305079156e998a427cbfd271b)
(br 147
(k 7 12 0x1264fce4b93a474c5c4c5d23a449c16731b1d315143aa9394d6370915a1d283244a3a028f5887fa45562867ddbc5fd6d4654c51d0974a43434f874c5c7f93f1b3ad266310127c809fe3ec8bd0d3e899091745424c9f75c469213f115c93520b312874920a5fd56121269d126b123aa37495424d3a568404c641a7488a1282a02935885ec84a1ba4419255cc153e13990bed567f)
(k 7 9 0x13112651ce5ff1b243172127f9013ac95bdc9da661ce87098b849cbc51926ff10549a7c2acea42455bfd223fd5a4e4854f98e37350b1499560ab99c45157d921455fe27d330c7430b1979fe20a71afa4e367f))))
(br 128
(br 117
(k 7 11 0x90d7cbf0998e8b390cbc49a3b2b15a52962478b14f852bf57f2313e56861388bf2b4b99a8a52469f1114a696937e859a64a52b58b1f08f47cc5438930c649ad53a1057fa4c82a3d4a07d3151647cac8958882a0c908f28916290a0a654f9050ca3ca0a9f56818cd29d2464150631a7c418fe31a645251e43a957f27)
(br 132
(k 7 11 0x26a2feab272b6aa8752d4a5a48749d69e7e88708b1fd63732b4bf0b11d29f248e93ad3e6b230ca3fc58a3d6a1fc1fe46ffb391f23eff49c49e929acbc9c8e693ba4eb4311e525352489aaf4526468fa1ece24eff47c653a97f0b)
(br 147
(k 7 11 0x569454d53a12532a6a9d1e53eb90bda588745d7254eb223e79126bfa4a94216b108795a649f0e285a8dfe10b3a90e82a7c36a6572f10bf5cc51bed2315357d272b7f83eac492aac5897a5521449ad2c5162559943f8be2ae3eb54889f17c4145f38cac7713e4169e4cf0a919943488724cf24cafd4b21)
(k 7 9 0x8fb145fc2c2ad0a2ad6a6294b1d2469a8b34bd23077a5cad8a51d572d28528e329252d51295ce616ff03490b47cf331528a5c7c9ac5c52d0e9f10e257458ba9572fd04f9331f13e1b5330b5c8a1c7c4f9472325a5f87551c2dfef1))))
(br 116
(br 132
(k 6 9 0x48e9e9127c4fcdc8d89791bf4554b52f53a244752f546554554ca5aa45621d4919953f270ea20c939127551820d0f552d43feaa754e8752d43fa4eb11fe3faad220c29399448d1746cca939d53f43)
(k 7 10 0x5c56227d4715046d3df227cab7dc74315ee0ea9324e62a7e0a11b8e84960a9d95a4c25ac58b89d3160a9f7eae40b2939593e24c50d2346a8c938ea9f256ab8e84ad6a1449158a4c4887d24526ab2727c91d52cb0ce66a4d5271268f93d22a325626a6d4751224a9aa1c9a9d5055c887414ab62a7e36ff))
(br 146
(br 92
(k 6 10 0x4fbf47e91d4adee7310575846acc937b895a4c829f29f7ed2c858eb82859a0a8ba3452b150b7bce47f9fa15aa32fe1611a40a6b3982c9c4c88d0ea9988a0af1)
(br 127
(k 7 11 0x5989119d474726a26616a7ce47b8f95197f1d2929490b9ccac588f755927455464f915949e245442d6651bde724acafa44a9a7e428916212b90a65662432b558894fb14a18b12fc8da1e465151507ba451b39599151e4f14a49ace48a9394552785d249ca368abe546ad)
(k 7 9 0x44c840ca9f908ad51c2c2ac85a8c85acdef1d1f22fe1623af97e8fd49d4909f85ce48a9faf95689952495c84486164cc9382ce48ebe58aa51fa82862a656623e47b154a47d2f2fc3e50e3e57e82a7d5aeb)))
(br 125
(k 7 12 0x4552116a4fbac14390aad6a911623fcbf559151d5461fa532fd4a7d24e0aebf4f33113b46a1693ce4f9528f9455fe1054fce454d174153f3175ab42c49f9087322c8fa5c82a7d4a2cdd61564893f217fb143f5461314fbf57e139888c58ea6451a95ee4b456ca47e9278bcc48589f62ce60ab9)
(br 98
(k 7 10 0x4147ea0ab93ac4893eff21682a3a7584fd4dfe53222295fa7fa0b4f121858ab27dfa2ac90a7dfe89093c86164a5217f8ab2d4a54a47bae5fa29478a521c48398ae60b2b0a5558a54b87e9f2874153ead)
(br 92
(k 7 10 0xca56a3423622f923628e4e78bfc3aa2e2fcada49f22fcfe2b4bf93c241e36121278ab54649c1d546f15fc2c568f94994b0a328a9ac8cca874f849947492569dcc54afd1613288327d7e1fb2911af10995a8f14693352cc65620c9aa8d5b05)
(br 86
(k 7 11 0x4150924e5307ea947ebad3e1557ec445343c8c49cf117e58d55058487ca129f75a0c58891438ff3ad1ab3089234ce11a6704baaeab093e8849f26b19d223f527244a493b9c9157ca347e94993a5d4a4e4f91e2195fa1c4455f2652b9153390b29bfc9890ba4c9c1c5e28292724efdaac250ea3)
(k 7 10 0xff42454e5a78c2cfd1fe848a57ed3c7fa16295fb2b109858b1295fabf23646e16554451f4bd7e9273f4939fabd2362a2430b428b31357baac7e9273f6aa46d151557fbf66aa33a8fd19c25dfa938ff469d485a456a89)))))))))
(br 124
(br 98
(br 117
(k 6 9 0x939595a1668d1763dd66990ee90a4e3aff25e485fe242b38fc042cc958b90ef5327a4e5e2cc5ca4e3e4ad1d14e529633947c5c5694e2b478a9cfe4747ac051f13)
(br 123
(k 6 8 0x45c3b8838bc748ba2223eab23e95a5cb38eae4928ab18e562ce3aff042a3c978e84b9e28f11e3f90e33bfe562cd5b13)
(br 141
(k 7 11 0x8f03bba51f1d256438476569774ae44b84be7290a642c65e933f91d47bd418c8b8e84ba3c12cabaf9fe56126558ab7a895cd525439fd5b1312b5582acff2b49874a9c870a5a8526087a5cad567f3a852e6aa0a4d5a1fc8710e935dbfc748e95c8b13a5217a892a6ae9485fe16f4398c931ea5c92524a9aab50e7f0b99aa5e269f)
(k 5 7 0x177074745093e4ac74ccd2e41d76b93fc12e87839fe256459254fcce26f1))))
(br 126
(br 116
(k 6 9 0x1152ec4ba76244bb27e36b92568db0c8d8a31dd2218655a84fa2acb9468a12ac9da8699c5d4b1d08d7b9761764f9942449fa19dc2ac3f8ee9327e960a2935dcae36ff)
(br 146
(k 7 11 0xb1489ee75a9c8e9feab0eb11548bfe8e3c54b8ea8c2363a17f4b1268d95a945d8a58e8bb3dc958bb90c6dfe2431b758a351c75cad1d61a848da6e2ecf18e91b61817f235dd5c7bc6dfe46dd6ad0ad27d598d9d64cd1b11f21d5a4f89f48d2d465bc475274b7b85fa344691b52a1d76b9)
(k 7 12 0x3dc4fa574b17f5509f8494b3d236146438a32fd57553283de56812456a4b49593f3d52ae48d85cccd1b4b9e2525558a84ed475511a498937589f3f843ced464ecb94bd24a4967291d68488152cf696ad2128e8a5bfc91a37091471daa9092967a4a421e3661821e474b7fcd42fd76a5c7484cf55a25d1b2ec50afc1fcfa23b4b8fa8d7307)))
(br 70
(br 117
(k 7 9 0x32c4c27c8f8b88f3c6273d0ff09f89bc63a44e6aad15a5f92d4d63e89ae45985da7d724ac4fafd4252d39568ad9ac94af8b111f1d97a460b0d151e61032a574547a162611eb31729f8f85f95b2f4844f92159c7dff01)
(br 123
(k 6 8 0xa12ce4a74c7418e968f850cb35dc962eb9077146632ce4a475d2ff075598a3244c623c5f98c749dc2154b3bace3a1fe5666ae9958358fa771293c4be7facd5b13)
(k 7 11 0x5f95a18d1f1fcbf27e9699c4c56976ff0a107fa5ab4a2a2a7d8983ec94ad24abb7f8ff2671f17643c1c4f92f135cbc45591d5191d3fc3f9164fc4d4247441d254594b3f91f49546ff1550fa43d84fe4b9254d53f1356852c743a87f488a1c7455cd53f1312b1dd2221cab4fbfdd24d52547d5923f2f09f4bc4c4bba5731b)))
(br 63
(br 161
(k 7 11 0x3fc2b6962b4569de67130ad89bdc1469927c4fc7e022645f93e7517278ab44cbd622096a31425698c9f89bac10aad4f89f099bc6aaad8993952ceb2ec4fc4deb0913e1465893eff226b9126488ff4fba4ee4947bae45093ee99592b2129f3ecaaa6b130f14993e44d0b255688f1fe9312144d565da645d95aa309649a7deb1b)
(br 154
(k 7 10 0xa12268dab43e96a1f475508a5bfc50c4d5b29091538b5518848a322e375f2368aa132956b0c28c919d83ea3cb7a448da275f318519f48d8f232ab50eb104298e262365cccc2e4a13a9093ad5b232963ac56c6ebf1343a7c44e9647e6647d2b07d9587756c4dee0ef1d24451a269f1ea44d7257dd32b15983a3e0fb5f5bd4b89ab636ab)
(k 7 12 0x75bec99888a3b558d9ee515d63dc21c91aac6e2b130759d62246e0e0ebaa99427dd67b9e27523a8d91d7bad626b911144cea56c044adfe2449f4acf710b21899138aba47d94b89a66445137588a8b58ec4c9ca6644e7622e5f550ab489155693f3709f2acb21e4b14795f74cae36f5)))
(br 154
(br 49
(k 6 10 0x48c1ff1da59e30744c3c60e7faec24c9f89bac0a37f91547ba423e3a9588f48a8626f70f544e5e28ca714e5095a932adfe494898b195ba455962f547813c8589d7d3f1b)
(k 7 12 0x47cec4295a29c53a14ad61ca427c405fe8da8d62509720777fa26e90bb4fbd501428eb1467aa270909f99922215d613f1f51c6c51c555a872268d88d91b51bfceb44e5212ea72b4a1113479fe8fa8d861073d6128d9d62e5e3232275f4f9d48f90744d1f518748a356c4dee2b44bcac7707551a7e36ab))
(k 7 12 0xa50ce75498ad3d5222b5134048b9fef54390b4b11d2b626f111784aec3ba5628c3bc4d722268fa8d5a13e7f9dd2b7484b53951bfc8f04b18c935da7deb1b10944e7a44e8af715a2b44f4ea9f849f62449f2b6263fc32d5490a5a4b5fea5227458089797ea308dce54a8f2268da7deaeb))))))
(br 94
(br 126
(br 116
(k 7 10 0x9399493c04274cabb096c7e027304e942f749e5649c284655264e694f88b21c50cad76ff11f8088d88f93a848da5e56c304bc6c32c9d3e22e7325c23ea72780885c952748c4fc6c98bfd7629627c8f93c945048393a74a2a367faee56a5)
(br 128
(k 6 8 0x5ad645aca434a9424f498f8a347e52c309adbca4bc412244d2d67298fbac0cb5396a4249d4b948a12b423c50ca50e29ea1519966b09)
(k 7 12 0x5aa0b093fc9593eeb1073ac95b0ca54269241494a9e3ad131f055d2cce75c1c43a421d72982cae62a1131a48eb22cbb1ff2b949591ee4864eff12b5393eeb44c9430e92050a8dfeac9a4892963acaa1566a928c3146ff8a88dd648d9ff4b529e4559e2225ff0598828e9e3f8911fca38fb0c22e0a2cdee4951f50d46ff9489acc41fe8a0cf3182c7e12ad)))
(br 133
(br 132
(k 6 11 0x9746c28c5dacd0eff0519661f6a616a890ea658bba43abd67228c8bc9e028f1d27aace27a58c04b7bd6a67f0ca5192e5d90111252ba4923d4809eb3d12e2b45299547132824d4cae93a8439fd429f)
(k 7 9 0x1ee90c950108f9887da49010a3a49f5e22b521494e97bc4c5d8e97ba3e3a5014ad1e46d3ea516251a7227c4fce447927146874fba6362564ad67397bbd4494f58a89894715485769392117650d3ee98d9211395992795c95eeff))
(br 147
(br 63
(k 7 11 0x1253a52b24494ab515121928bb27d2b74bfc95894c4d5a44e7a27269928890c3a9ab52b9889f4acc374c14176a19ea6254ca4c4d5a2ec9f74c248f8ad4f45ad252b898a31e28313a1e2694f9943aa4a4a52182a85d6065a9a929ead422ca189cd613011d24c44c93f430a3aaa8674c6e0a4044fba6264c5498a93726f351435589f9bd249ba62a1d4e12f5)
(br 49
(k 7 11 0x40480c254624451ab5012ed0f2f0e94d509518ad1228095a5da8d0eff07496347398f520284a84b1459011ea80cd480c25463d5390da5acac917ba3c3fc195d289c24f5245160cb0110ee92b49aa12f5519093fd76287050f54053a78c4dd69f)
(br 42
(k 7 10 0x95aaca32923ecff949494c612ad07fa1d761fe77518f14b89727aa34790519475bc53f011094794555441aed3a21290a943a8eeb54b8ff29e45e7a8f212809fe7751ba45589ca127f9dd460ee2b62f2f4b884aac98a0252612b51099ca02a3478991d7494e43ac253ef5)
(k 6 10 0x22645aa68bcbc406571f24651bfc202bb202a3978a37f9dc4167a41662749397a8a380a3c5d901415d622e26418fb4049cbd452ba5469f))))
(br 63
(br 154
(k 7 11 0x24a7495b0540427c56a8e0e0a38fbc602eb20e4e41175550e7227dd3058dbd4838af986244ad83ca47aba63613e857592b2b5ef132363c60e3d490a247bd24839433ddeb39a98f52b44fba45393eeb1d289bdcee28478c04f523647e728aab42ee36e951bfc5ccad9189b9ff2313f1b74897a6f2313745c6dea27b1b26e7a94b284aba976743c8e0e20a32942ad15f9989713b07a5c062709)
(k 7 11 0x3a6572526290bd44a4f175c048d874c6dfe27290c6dea13e7ac6dd705101759ee909012b5e31309f2ed4228cbb27dd2266b5808286274518675c155a46c5193e5dc8deb091ea3acf582a024ad0112b8dba48a9393a636f57f83fd3e488f795a84959eee91eead12274bd4348f175c062751))
(br 154
(br 49
(k 7 11 0x4543c4e92ae13ccaf584c8c3fe967887f9f62b0744c3d44be4707849154852b22a84a4274c8c8a8911f646a37faec61a0e4c44fba61213951cbc82a3c5da7dea2b44f8a3569773127290c9420b439cbd4539464f8a128d76e97fc6c7f8773fd3a21289a0e80cbc92a0eff518f120a84a0f1b2024e52192bfd3eeb0a1c6dfe50d2b425d242450e7274c6dea4ac7aa4626f7)
(k 7 11 0x899ea1ea80d2ce97fa8c28dfebb08f91f80a8dfef122683894ab5310ea5d93ee97f85dc845554382ce45193ee97ac6c146e97f8ad3a626273057abdc4e880c7c80bfd4e10137cbc80c7c47e02ff519012731b12180bfc8fbc53eeb))
(k 6 8 0x45c4fa6623c9fabc4cbb1217a89f829394adff1b09f3fc4fa4295c7e0213f1b4860aeb2268ba42252ad3d60af7))))))
(br 89
(br 117
(br 98
(k 6 10 0x4e54eb111e979391225aca4b926a94bc63e47d217fa4c4a53983a0282a2620a814a482ce62e3fc8fc0480c4e9207382a032f2031f08d8090a4892b5dbfe4299)
(br 126
(k 6 9 0x10713e7fcac4951e4f5254ad3f17046ae68a1424a51b45486de2d48491275236ba4ac6510f4578878a242b62e9d93b45ceb092e4808759588748ca6971f)
(k 7 11 0x13d13d43ab521848439632b10b2180c7c4fc4c415098989693b9cc7cff1466f272789729f838ff10b131471f8088f1175886f2ec4f49cbc49bfc89a2e9f31cd447e022c4878385ca5278a4e2644513829ee2962b68b1128b3120a7bce42de6f27e0e2ed398288f7bd462e4a5053fc7f8de4fc1c8985cd15398fc066a3dc2ec9f92c14ff1298f93b47d2b7fc06428d)))
(br 123
(br 127
(k 6 9 0x47c127373d63a908e94e4a1d252192c2c488913b89aa3c778e95b13046c96521769374887127131271da8846c2e7254c46a1c629de432b)
(k 7 11 0x2e4f51f67494b18a46ce572475eb1710b7a8fd42d732b0e9a29354e9e21c415d5a8d94c4c415099a82fa42fb1f6c32224962eb946848532f522245d2eb962cbc4552189905426862e489a1d1a14b94b0d0913195ae5fa12313082cad2eb962c7c8fa1245dea7d9314944968ef50f54d517a7c7616245314a5350c522a8da4a6b1d8981ce1682ae482a2af5252989e2173294c4f1a89350fa8d8ac4e568f))
(br 93
(k 6 10 0xe93f4f113ef52164d60e1bc11a87416568ba7dfab92161eb2326b0710f174f88ba0f3597c2485a128a9fa0fd92a2b3b11a43a5e21d62425d3239a874bf6564ec92d3c92994f54ae42ff)
(k 7 13 0x3a501619728d31497a3f0909f918fb094a7a9aae50f013a62e29eb995894b0d091310c594a1e56b98fbf44f9093c42e6269f9a8f1469092e5fa3fc2362622a8d4d5fef113e7f83d501479e32315b173fc9f9ac24929ea748194ea9f3fe1244d01788ff90c2eaea3))))
(br 79
(br 144
(br 117
(k 6 9 0x50d0a93bd4508a1a15eb1b0928cb432ec2870532c9e022ec26687277aa74215059892780822539828634cd4e4aff)
(br 127
(k 6 10 0x2468b0a14294a4e64a748aba8f357a98b1b23624505498749277a98a871ea62a6646bb11b1f72792a0249dea2ac44a1dd2a3)
(k 7 11 0x21556a14044548555ba45590b89c94809d23a50189901849943a5138db147498a49616808a3406260bb7489d8099612871094164e22ee94082cc04859278bba53a20a43a2684a84246fd42d0ee9089a1dd2c58da9425c7f316665d88108b84a74ab9384ea2c7f10e25e2644cbe7110e899132fb1636f5)))
(br 154
(br 117
(k 7 12 0x5fbfd1b10a7aa370941cb7c4c8d89397301426275f1fe46d393c4b9838ff3c4b98088da8e1242626750f17e93383a2610649c653c5471f44e021e3673d47ac6c8dc4e128711384c5c4295a3c5013c8f1449010aa34c9429cad8dbd67246c8dc4e12272812249324a7f05b92a268d08d5d92578a743c6368b84f899d57305)
(br 92
(k 7 12 0xa5887416669724a74843a5ca380c9c83a2e8291721e0274aec8990556891a268ba8c89a2e9720ebbb394211327a8c82a267486551c9c49dd283aeceb0927aa5a0a21d0599899a1c47e67054b843c8d7620b2510141e46859d546f1127929253d45341cfd43821ca37fc1e963f5099e87541c3f9472542423e971fd2623e7551bc60a12f0709e4bc262625c57d265186d5d9d47f87f82b15d31b)
(br 132
(k 7 10 0x899d4aa8cb17045c9d131171b7ac142862644e020ee554a1a78ca757491724ee9237137aa441d32751a8622ef541e66146ad28428dfe78c04b3bd45190a32ba6464f53128499946a1bd436ba6364ccb78a1262a1942adafc6e2687)
(k 7 10 0x3a41b4c542dd31b3f4f106546dd203aa4e271b83a0215993c043a8ac9964ee97ea4447ca5cc62a42c697883164687414e95d8bf28d0510e82ba64e0feb7c4cf14e4558d21b4c543ba636ff0ab3fc79b4ab210250cd3059c842d468717c2edfe89a4456551388c63fa147fa2682b15d2f5))))
(br 139
(br 117
(k 5 7 0x4444797339272fb0ca4c6bf050b9988914e5f61052c963117ac9c5163e0b9a5c7e12fd)
(k 7 12 0x4c54699c2c525ea5249d74c9c7482875948c044894ae99393d096a7ae949d2c80ccc3a64ea30ee43a22bb5cbf4ab865414a1a597621ca32ee1610f4b2ec47c25d3d32c050f337e9494f42452699d542454232c044cc45d5e929ea86f52164e83aa8d72e993c24828f5519d209374a9474ae4f52f93122274bd485a87094389cbec849099ebd449893458773d43b9437aa4d0b51ba64f1b))
(br 117
(k 7 12 0x419fc8d18ebf110b93c4b2508f5af91d1e31146c1c31bfc44c871727fd0c78d7cfe24cb8abe63264bf44c31a1d1a1624e8bf5cc4488c4e4f0110e4751118d3d0c6bf21e922fd115cbf43c6228d9312e45cbc6260c71ba1898a22b97e893202988597a94b0633c8fe4e965731111e88a62565e20c6595cc4e4f05)
(br 141
(k 7 10 0x21c43ae421d72fd222f53fc4e5fe18a7ea4cbb0c629927499fd7250cc50ff117ac1498893468b91733110543972a13f9110d25cbc58b1303fc94c51571d7f824d1314d727f1fe7a94a6d040abab93f8a536b160a0b93f849e869121d76631fe23aa0a94ea294b982a4dfae9)
(k 7 11 0x8987f7a973330ab858a52e60a7fc9c3d4e94e9727faec14b3f83f86962d6667134381651f82c9c82c2c8984491b3382b1420a62c4e6647d1330aaac164e7f20e829058590562aed72f11fe2947fa1e9247452c9c41576ff7484460af121688a0b2712343847e4e47e67314460a97222749234391182aed72fd))))))
(br 139
(br 64
(br 117
(k 6 9 0x1625693d261f49a9dc6f51827a4d8b2f16a568fd51856bf449b154f1f09e51849a9ca5292b19585ca7afb15754e0b25316728f)
(br 123
(k 7 11 0x2344255a5253d51572fd0835cb1462862ce54a20b3128a82ce46296b1d5cbec47856ce63a0ad51ce54a106a52ac8591a7ea4c23cbf85a8d732510e4994695847c2c5ca34c58ec4c28cc55c93d4954a84852bf6562167ea945c95642d4a5114a29e8f2fd562fd468d8eba44d6121d282cc65629298ad63af5)
(k 7 13 0x939277d911126e97acbc49df682893c150b74893c444b946e97aa3c55c44d5b4b23f39519762fc2b4de5fa8d13051c155af514e5592e51ba45faee6a2b44897e56bd4146a54797ee993853e0ae904797eab11e5fa95d31d146ad2ee170908f93a3a25cbb24aa314528e3f115c80ceada58b94bc7e1242493cac5588f53d461474952c75d2fd)))
(k 7 11 0x212758732756246ceb3182b5265f9387dc6c5095aeb46849a9449bd5133ad8b2f0f512280c24eb212808574cdeb2712780bf475b1562266e929c6f1d23a5468995c899d2c552a3c7a92784843c25fabf))
(k 7 12 0x91278fb3d62a28c809d228dea9d939760c548c6ceb1d7390ca5896a4ec9cbbaf9fc8493549c4ae0ac57a91d2edf624eeb80cbc0fb4ec9dea424f5406263ecf50e6215274ec05d6bf262295d2929ea234eb49e564c5253d4e91f6749eb391272b3388a9f49a96a89194958afc6e732514a538a51954693ba493bd52212b3988d42bac95c9e02494fb24abf3d414ae97e91a93cad76ff))))))))
(br 126
(br 82
(br 99
(br 73
(k 7 12 0x1470bf85c750f0ff338ff2ccac49de625715424fa4251e42c87bde861e41bc797b9d45fa1eab22af39883ccc47fa2f2162bd47990f22e0a93796682184a89be3b2b7b8f38a92b1bc87a2c3690f3cc5d8b1907d8e83abe69e0a192a7c1cd425c8fb1d5f9178c91712150972b595c7c23cbf93a1e2d52154d358f8c52848e9f40ef493c9355cad525959274ad352562847d9aa5e2f01)
(br 121
(k 5 10 0x119098a33474593eb113a588d70104c5497ac2493bed3e21d7f0b3dc21d3e1ad16c5)
(br 81
(k 7 10 0x5fcc484ab484c944469284bd484927283157a97243d27456329d24a51d0f8c90f7a86b42d1f2328aa2c425198fa1c7c86b8ca355ab11254c443c555a4c52587854a3229e6f9da5498a328d29e3d6768f8ebdc12337af5174785ec9d1645c4263f2323e93c2d0f01)
(k 7 10 0x1ee8aa3e859191d423dea22c2ca3e32b120a888f742e82c5958f70f74788f2ae86c58e93545d0b11f43a4221c8f98b21a1a5c8b2164ad177b83aa2f535f9174d5628f809cc8497e2fe0226b0123280c84bf4e88fab50105321d5a4aa7c8f1254c519a392780a2d622548ba5c8f0ef2ba2c4592b4051f29a1d8b23))))
(br 119
(br 93
(br 121
(k 6 8 0x12a62a7a58a047aa428084b6029ecce1247cfb8ca743d86b4693d4093b0f727096299193592a2753d82ccd2eb9)
(k 7 12 0x953153e4152e4251925ea60c54f93d4852e74cee3611a4aced1718a30c14255219da2e82a5d73331cc4cd274f845d274ccca81234ce2e4814b933082c964e8bd4cee21e99a045ea2f1b22eb93fcdea324e848e223e47e776317a8ba7671a29170fa7dc9c45d059987ba1927a9c248c91f1f61274ced3a83))
(br 98
(k 7 10 0x13b41a3c46c8da0b33479cc4ed062b274c9e467995915274d04f92630599a2c22301399154049dc3d1f419011d30f1019d8b94384f5614094e2f4b21f1b9193b45c2e4f30110f3c95274d04f9131a9898cad0f5cc166697)
(br 88
(k 7 10 0x41a3c87a022025730eb6404f335830c8ca0d1f27a3893cdd1b13d3d51947c547c88f8c9841ea8cced1ea999a2c0e933ccd5215a87a5925464f5232ad13d51d06e99384655b1f51dfe4243ed071909ee94e899ba5010e28092774cf487a02a390f0ce2a8c27124e5999c643591999bd51ea3)
(br 78
(k 7 11 0x56642a4bd4479f7193a421c9f1e69728d722b2b524a09ea39ec15d243d17146fb30e331f04bd64a97a879a5d7243c87c5c4b5ea9ebcc39879bd52f354161228e8784bc7de75928a166b3058c8a388b28c9787d644248ba2c15d3330195d28f21c55afce6445592a4e945884cd43ce669d9092e66b211725654b1092e66a19519accccb287246e94b817b1591d645264f1111f45e66244bd938598acd54701)
(k 7 10 0x13349dd335444519271534b4baac84a32425195193d1464b96193cd5d28f12324697a5891d65352128c9ea8f12eb9998874ecacbccbd065b0a329e93d7aa3c3b97a2f52e51aac1b5334393b3cd2e51ae64e6b)))))
(br 124
(br 98
(br 146
(k 6 9 0x24c877f91e4fc6c8e91d11f2b39895a3d06f70ad8f88f24c877fbac7f87f9b43790681908810c2b93fd0ebb)
(k 7 13 0x13b47413f3b17733b0a5721115438f3490f321cca8284ad1e53bdc87a66971175caee7675cf42ee767fa2a43c43e7a46e833b82899c163ae9266a08bb3fe424163b0720a10ebb9d887a5c8704bc15021e6b943a7c3ae5687a3a8f09f9090e4dc27cbb476b2b98289f799be6625c959cc5d92f3b176ff0bb95bad4e3dc95a1e8ea5c9d830ae50ebb11eeb8b882ccc46d3e47a1f3b3ad1719))
(br 93
(k 7 11 0x3fcad22e43ae44ce929ea841e69f266a79bc8da9c4ee8a5cc5e8626705282f74853d50c644f8877f9331ff232462fe3648dff793588bd145fc6c43ae6863fc7fc85432515a8ca124263625a5e92d43d25192a7257f8959bc20a9f25d024b48bc650e615cc7c48d0fa29251254f9173b8d9055c9194ac4391b3ac95fee9)
(br 123
(k 7 11 0x2771d23a13e6aad22e24cc343c5cbcc9f3d1228aa2e878538ef378eba454e3e1e6a79b81526fa7a1e479dc8fa3a87c5e67192869da2a2f505a389b9d43b9863b25169504fa3a56a2324ee4a8f5893d12e4cd1f1911f2530855d4f928a8c75418c9cd4e23e4957e732aca79d68f0b574a329290e52d56ff296a2aa29eae5272b)
(k 7 11 0x46cff4948791d8dba44749f9984153ea5ae52e27ab98785590eff24b098d89f256873cc9b9731775c7c1cc8fa0a74c56364f5158784f91f19047c5edf3d1193085693f6f9ec7dd623c4f6c31f091a57459e9d30f1218ca3e74c6d2ea71d687851c7d5a28c9595b1b928ff1d68da1e7fd0c45dd64ee367fc7c45e1e8f8c8ff23e47ccc2fc9dc65224fa571b28a9ec3dd2b1))))
(br 94
(br 116
(k 7 12 0x8f27c4fa8c4ad6a970479cca9a2ea330ceaf707322c3aa5e3a4f87725e1ea724a10ba99ac6191f3588b30c6b93cd4ca0ca95a3d0f55c04548a723ce60e6a721d562828f5a88b10f49e46202a4a2f2751854a2f2b404e68f3292b21e232a09d46547ccca2a828ec8d2e0cb1f2930f3ec99a2d069d06f8f88f9cc458ea65a290f10f1f11643a7e3621c9723e8311f419f6459953a14691a1c91a2dfebb)
(br 128
(k 7 11 0x6b3ec590419650e1c483195469f2870f0a341c7c438ad4ba1eab087a3f3b42c3b9ea47d0f29ea5ab32732cd49a96facc5c548ee45c8fa9709109ba86bacc9cca49dea49e33535192b54c54e1254cd5ee8f)
(br 140
(k 6 10 0x242fb4fa1e22ea32570547ccc4148b9875932c7c45a1e45446e57054852ea713a23e9d8b84ea7d1fa984fa3f1b1f61963e9d142ff908ff4548fa760abb0ee4cea621f338b85d9bc8f29e56f7)
(k 7 11 0x9514e5d8bb50c943dd153fcd6274f7455f6f512e548a951846d0fb7a87490ad27e368791b8ad654e20443ab31b3fca0942829a4a95dcc45da167b8878f87da0ebb47d0b3dcea1851f0eb0b2ecf750887aec28d3f0b0eb1f24af75690f21e9d13abb08f43d470b21e47bddeb09))))
(br 139
(br 79
(br 93
(k 6 9 0x212952669e9f6276958fc64c50c53b89338822eb2f328cca9d24a2b2657ac6c378519bd0212ac53b90eb9)
(k 7 12 0x6d314759173318a53a3e404a147c4650225633a1d72c59994c4b91f75832a9d16f3047e3274972c50fb3a6168fa669d4b91623eb175a0c12774a048f8587123ead3a442d337aa3d6223ce9233332025c9d30b47d3aa321e8d87a9d29723c3a52eb91153d5d31b2f880ae4a313a404e95cc3e9e1468f106464e26289774a7474a6631429ba67a1e602b993813d1f3d47dd693))
(br 84
(k 7 11 0x3dcbb4048ca0224dd30f12624d8a85849d2ce9808399069d27ab97b93b2762f23a5f23a80d2c9aa7af78f8f72b33d4451926b01282127599eba61e971724588f9d4bb4048ca0274c3d465053d23274a027513329b152e1012fa1eb9499bc1d54613af72a6a7a4ebb41afc2c4f78c9274edd2464e94989d2668cb163a444a495928c939eba4588b15192719878e928e028f)
(br 69
(k 6 11 0xa49d3153144ec06960974ea4e4e315774f1ea8c93374962538e962899a7ac380a3c8c84798af53a6370f)
(br 74
(k 7 13 0x3dcb131439a9c7ba8c3cce6184c55ca4c5183aa8cbb2123cd2b4763274a5d022234927b093a47995929d764de3b19398c51ee75a4c4ad0ebb5cc7c212f53a63624c19d26c55cc3c8d94924e7bc648dc24e63dc3988730aed72bf11f282f78c8589ccc324dd216174a32f71d28c986a7314938e85cbd4e94661e8f)
(br 116
(k 6 8 0x20d1ef728c4d453cf4ea4e92762a5c85847d05ee4e899a5d8b1d24e9da66a489713aa3a088f28c99a4693a5e7b0f)
(k 7 11 0x2c48ebdd0f23dea62d6428d3a4854e28c875d8871e58b491762ec8f1064ae229762ae429cb13dc58c3c7b9628f7a843ab63f091760f337d3dee06f5da8cb13de1e7d8a708343aec95899bde3a3de1e97628438e6a707353bdca323a4752b7ba5c4b94e2775943aee3e21eb110651bdd1f19))))))
(br 144
(br 79
(k 7 14 0x176fb1028d94c809d250a2c1728db149d4b89d106b129dd60ca9d29c938ca8db15162324658a749728d915315ff232365c94d7623e8ca367f972bb2c445a75473b0b10ca9d0b2328a338aee122466b458eb2ed4e870b1276323ed7225c93a2cbb0bb7d916a90814ecbb378bb7dae58b051092b23ee77193d53a04599a5c939d6932747daed72f3)
(k 7 12 0x3dcbb13b415ef3718a5dae55f14ea38b92768290f535d8b9798b9416571f0f31e6eb5392b3cd095897624ca3162730e64250ebb8d8bb5cafc1cd4e09e39cac674991551891a128729d76ff0de2ec828fa9d5f81f57e9d55946186ff1bd26082ae58a30d3b4f061c1656809e61f4c59dc7d2ea90fb082a746f99977534de9e24f1514274aa64991591aedfe8b))
(br 149
(br 84
(k 7 14 0xf74b9d4f317e4b91e3dd561ef190ea43d6224dee5dba45d9d67ba1ec537d041d29d282754b97e4782628cc163e87a5c98afc194c53a9e60ca62c660a9f0f755a0a8f3093d2828eaa68ddc43abcc18ab9989418cc14df3307acc447c65624c57623e0227d3b3cd056285d9442ee8243e667512699c15d28b1562547fba48c97212f1f74c15264653a1d30522d62c3)
(br 79
(k 6 10 0x1010f224c499e47fa1cf3a58eb05949aed7f49176414c292ae424d763ad151172712abb5891b2ed1f454a28eba09152c4c5aecce0b1912e5d8498a6bb92916e9)
(k 7 13 0x14e5da3aa08bb17662d2cb218a5988d240c305499055d98a88ae41e6735397623c2fd774158839a4cf303991e9330d05ee3dd1f17617e479cc7f91e937ba3e610f72edfe8f88b5751eb10735f91f1526692a823fc7fd06bac582c644cd4130d2e1f5ee0e611727419868f588510a341414a094182a5d8a3fd7623c7f851479d48d8a28c8ff11e37c6e82870de3397645c1526e9)))
(br 84
(k 7 9 0x1492e4859ee1f5764147d58cc45c90530e631f0b12ed163dd8622e2219458a172d84bd47b96217e9d3a8bf798c3558f31e6bb1167532c048ea7a8aa022024fcec4fc15620eea324c8fa5c42e129f1fe8b3a8329d53b24e8da3f0522d76e9)
(k 7 12 0x14ef52e49291622d053cd2622d6246cff5d90f1febb53973310f24551e2ed255cc045085c942bb9285caedea49cbb05dd667679bd61643c999e72720f1b9e848c8732aec5086b32c9e030914607585a030922a80a2e4e28cb10ea82a4ca78d892d4cb947c9dbfc1d5054989ec252551c6c9da3a3fc9ec6c6536c8d76e9)))))))))
(br 94
(br 97
(br 123
(k 6 8 0x1ea49e0246dd27f2529aa4e474204ef1999d3c46525a19d23a51993bfc7aa3250cb392c3c464ad9488bc948095b29a182052e43c5e661d280d3c8099494ab66b1f)
(br 128
(br 148
(k 6 9 0x123266234a1142751424e9969725065ac94308f3b8cb4b918a32c4e9a3ad43a85195441d46749d5422d4a7a0e35388284aea35690915b591438486947c8fc3eb2a33a4cb35)
(k 7 11 0x25c874e91f3308bcceb31d1461fc8b5892b74d1c1a47aa128cd4d4649c9774812ea6a35891d08fa99dea1d653a2c519564e978c8c29e2e08f8ba3e695189d06b4690f789a6b252c32a7493d4e120fea311ab154847d5678ccc2c4a147c9dd335))
(br 88
(k 7 10 0x13343c82c9c95a1e1231b7ca124266221e7f89147a2ca3a6623e4e738ca5498a5611f1b26b0fa3887a2c9d232950f187a1243e328f99bd48b91ba388fc9c6708f99a2c1c48f2be958d9fe56e91d63d494cad252a695cc4968834a91b1f3f8b34c516464f50f3312448ca34988f12c8591314a696538fa1d46ad)
(br 83
(k 7 13 0x11f1d4ac2a656999fc0de9522ea18e93352c8fa1d5aa30ad4381e692849f31f23a95ca52aeb2368f823f4546d2937a547a91f4aa0426b174a91f749d63a79890a84f529647e369595a5c23e0a1317aa567f23e12b3d5199992e8a8d91994a5d2a1eb670f547c5d470f)
(k 6 12 0x12af50ef4aeaa98a3ead12923b098f88f96752c51d1cff948ff90d254207551ca4870659483fc3e12959282c8d647ccdea11aa321c12a978fc84949278f89392e5d99c16329d)))))
(br 117
(br 143
(k 7 11 0x292958b59a89ad2498a6aa978846ace5263c043e5293294552ca3c860e10ea72d656a12522ee1223a8ba9c3790eb329949253319584ed241febba48a3a5c24519672983a545093a12b9194c4a4cabb3cc95a86799cd4e48cf318e834f884bfc2d4a14387353ca566890a77f98e808a77885dc95f228612ad)
(k 6 9 0x8490980909838bb14184bd50107799aa707b79fc3d62e20eb1a38928a9283097aa74f199851c7453a133531cf180a7c948a31464ad66f71422532b4ed66426a691aee4aff))
(br 122
(br 123
(k 7 11 0x2744ea9c59a8a9712e23b33519bc93a368e9fc51892a6aa3a184bccca37482fcd5670f12784a2e18e8e4cc8ea0492a9e8ea5680cd54e4cd1d0c7472056a0e6b1266a723a9aaa4809354ee1e4ee3aa337a3c5989597687c951d74a32ff)
(br 116
(k 7 9 0x46d0f22ea3a561d51722e9d8e88f28ca0a2ea72923c4be9d87ccc9185494e7f276a390e9f8d89d4ae1e2a68b29dfebb123a08b516f93a1f419892b51c93c3c27ccabb928f15063a28c8da7c25e3a4f8895da9e6b0b)
(br 144
(k 6 9 0x12725cbb1775331c51976639bc29e8e999078091b22a8093140613230bb4050f07b79fc21d762250124e3ee66b129d562eca949ca70a999bed3a4047dc558e9f1238a88b1bca72a576ff)
(br 88
(k 6 11 0xf291d6446eb3350a95666b0121621f6f4d51218f0f10f3cc6eb207145906478be3d26a7954cc4a2a629a92349c98cce83092564ae4623c5f21c73a088d8bb91d4cef07399c5eb319)
(br 81
(k 7 12 0x1528cc7447c3c87a3a84a329d23647519788a0c25194e8acc6d17466a2bb13b7f89d13a6911b48cfe879e6b214e8f0788e6479be767fcc5528cc54204b1a1e792ce69a4853cc552065b3a4e9f53c23c7fb3c3e130b0879be7608f8bccc8ba1f3bac88f2b29d9188b917a5ab2694244591ea5aa66b01)
(k 7 10 0x87cc42a51e53c548493a5262a3c4ff425761432ce2f3511e4ec8e020899989d91c54195124eaec11f338b89aa764701aca1c44863a1f0b45533a493548c21c73a0cce1210e39a24998ff8ad24a0a1f09a5899c54bb22a48d1b5da1eb295))))))
(br 127
(br 146
(k 7 10 0x11549d5522a93ab493cac25498d9ce991861598a2a126551aec2b4a15d90f0a174aee4643cf749e863dd0f0ef272ec8e94f87976a110b4694343ab546691531eea38a851c8459946f7938593e5769114342c1dd4691a3874c2c93d0e3a51cc749c29e86f79589da8c4e8849fc674a86750d4d7673)
(k 7 11 0xd2e909151e32b1131242918cc5450a6222b214163225495a1e91d3dd2bb0bb399462622ec738ccec465315d8e934c8ede0ea95976735491b43c8cbde86a72422564aca495a3a87a26622632b43dd2b512d8f84754228c7c9cd2b1fa48bb42c4155b1f98839c14f78c90b1a48589aa84d31d43c448196933b398a7a926543aedd309))
(br 132
(br 67
(br 128
(k 6 10 0x4ed2948c4492912744d644bc8ccab504f95a7799676378bb31e47250ab31d5a15475508895a81fcefb3a8647a74a1a462ec85a4697a9a4e8921683a2e9194f93a84cb35)
(k 7 11 0x59a548fa848f9ef191de83927b184492a2772732d644b96363c8e3e49493ba6169f127589073be52859ee20a8108982d6425d8f238fab4988652375f41cad0cb4f9286f8c89f53dd212383a54892b49990656c144aa0a3ac644b5d24ee32a4894aa691a54ad2764a13a56d6523a29963ebb))
(br 57
(k 7 10 0x25531266858a17b9772510b0def7a7976e913323a8f7bc64095519424eccd76ef1421bd2a081a4a544a89da7ba43a93b19292898e8329427f1126f5dc7c1944893344ad6b22531747cde0ea5aa24519173791f4f1273f91e7786f2168fa79966b01)
(k 7 12 0x10b4050f4cc952c44ea02a33dc4c5251fd331471f11ef7406774b11f859197b84d5eeb50eaab80a5c2853e284fe224a12b4de25a2c6324b8fe95408831191452a9f4eaec4066a20450cd64a2169493b2d2847bc652a0fe4ba24589ee809dd6b27)))
(br 72
(br 147
(k 7 11 0xaac0411f332eeb27bc642ecb112590a242255701ac8750ee9d0b32aeb289a48ad11256c541671fa4a5652224bb2c4319668bbdc47d57218cbec9484aa74b113ebb4863226a9d2321451958a3e028b2524a425d248591e55cc51206321c972aeb28911226ca602b5)
(k 6 9 0x202972ec2edf64f08f11efb8a929859194e8773ed7695129809014653a27c6f5da8c949497d837aec478def99292b0f3a2a67178c83faac8f4a602f7))
(k 0 0 0x0)))))))
(br 70
(br 97
(br 119
(k 7 10 0x3a437a8c518a374cd4559466b0e95195210f4aa8c4592aad0e98293194aa62a7f142146accd451ca4a980a3224e875ca74569d2998ff3c478ccd161e254c048f88f93a66e9102ad5182055a4aca4a94661eb1)
(br 84
(k 7 9 0x1d2f715a8c9d2589eeff11780a664cdee0f78097c4a9d63e2e47b9f49587a5c94946748757b8e912a74c742b4ea4aca45092a5c92b56c15260ea87a547d589bc98887d9cfa8f92346d1f7493d1de420fa569721d494c3d2b1f26a47e3a82ba6567f)
(k 7 11 0x1fd5a931454c4fe8c9d2b109da79157f87f2c52b211ee2561e2b2f73ac2f92a978f8519629547c5c3b91f47874cd45ca029d24c4d4ea47495c06971f4b826b0193a2e8f256ff2524a50e47c7dd624cb123c415269787839c7c7708ec663e26b4387a5deeb3)))
(br 117
(br 139
(k 6 10 0x2c6324663a20a932c4f795a3c0f9959f632cf5192e5769f27a476960e719a2945569614a5459589f488a33cc949f26111e4faa47c86f94aeccb1f)
(br 124
(k 5 8 0x12b27cb5058a3c9f99c648f851d42519cc2cd42617b8ff47d7725)
(k 7 13 0x8b15ab511f99c1c8f8bb3c53f2513e23a8fccd53010bf8082c51f192e4416325ca7c2fc958e895888464debf94847c660aa99991f0b94a63eb35a9054047ba0b191672992cac569317d8f73c495ca64a1ef253ee32c705c92b58a5447cde176650fa7b5faa4549055ca7e662529523a4f8655dc15f627d012ec147477b85cafcff5dc164b21)))
(br 127
(br 146
(k 7 13 0x40ba5211627b89d90e892e5760b35caee422ede2122b12564fc2dd335149465465f8c72cdee166f742dd31d04fc6cc78f919485ee277192e57705176256f71574ad0ebb43d662edde46c3e8f733cac95a871d246959730f2b58f29074c6e5246d628a91b4752b7b87525691967294ec4ed2b59a1d76f9)
(k 7 10 0x671de7c9d55714659c3c28c938fb1c43d1d74bdc252b33bcde43aec749074ad2610594cc448c6495a1ee9589072533117e488b343c657641c43a0a988b1276f948c662a8b1f231e520954996663c7cf75c824e569521e7bacc49b1c28d62ef988c73e433cac599f29143dd2b5))
(br 92
(br 93
(k 7 11 0x1354f9def321c4f849a7e3e14c509cddf051521bd664a511779f42865647c3797ea17c9052768294d3e1bd6725107276ef47e6a1bd1f495ee0deb30c688a7d0e51427d43350919f26514d3f255f89f0e6bf0c639966ef0cf1f4a8a11deb347c9093b8c9be0b170ca27e4a0ff294a8939960afb)
(br 123
(k 7 12 0xab25c3988fad4a7c3d2eb324a5ab1ca911f24c54a0e5620c93568938791747de69518e598c712eb35a81cd268fcace94ac7463a2e4a859a456b1111d3ce421338ec662e495212baa2c645496b3195c141bc97a288bcf60a4ace95a849966559ce4af9)
(br 78
(k 5 7 0x25c599d24797e731d249cc75f8a2aaaa92c2aac860afb0e63183ce4e87a5d6649d8eb5)
(br 73
(k 7 10 0x13f271f2f112a82aa424a5aa0b2b2523ee0b21939fc3cd2a20b173ed52730b324274ccc1f4b3809d3179a837a3e87acd6a2cc9f152598fb257334f97c25699d3e3ef922f0f82a5c82a2e85874c5cb549652c7)
(k 7 11 0x18e3cd2a971deab17e2fe6a1e6974a9532632b3bcfb45e0aa920a8b92743cc741844535416669779a7c9398e2d61eb309f20a4ac748fbcd0f21e99cad2e1e6fb4958e2672b1d2959f6a924a7da7cc73fc2c54966878549174f91759cd44f9666b4b849e67351217d96aef1d25faa4ff01)))))
(br 142
(k 6 10 0x1570109f2cd42568ab80d2420292afe2e25d67290f78bc648faaa568a32ec284e65dbde4a2ec92bde32f90e64093a1bcbf27d4625c9f275662cc8aa7d56e9)
(k 7 12 0xab8a8ef2b5633113a2ccef55c042cc9f8a93a0935593b172d4459a6023bc55c06234920217f018b90f0b53ed2f1f598b117ea1162ad1591168a0ca8b9ac05df291de3bd4645d7e7ba4217e7bc5e222b563191de17e4fa74818b8b145cef2cc90966b59485993e931664fc550113e599d42cce640ac66ae9))))))
(br 88
(br 122
(br 154
(br 62
(k 7 13 0x8dbc4569074465611e49d2e1e43eb2790fe21f5f18f172d88f3fc7331cf249c735585b21eab78a24aa933245010a32cc519d9570fa5845eaa859ee91404e617e3f90b4cd1f5724485a1f41939171231b0ef22d7e9d5dc248d98e8bba48d9274ad1baf909404a7bc495d7e1e22c84cb446d4e5f88322ee2f13a88f21e792163c4c787a0e7631c6f2fc4e98f0f2564461e80a3e2e2567fa749593387a3d56a9)
(k 7 11 0x45d410e66f20c1ced23d10ef10ea61aa449d3e87977090f72ec3f9072785861d7c9f1bcf1122459463646cc727e2ee915643c7914e8b8f311b48bbac87ba04c70b3a587f28c59a464eab84ab420299c9c48aec7384828cec4ccbf171d5520fe47c24f12a5869d))
(br 144
(k 7 12 0x1152ec4ad0149893ac9e42ee36639fe55a244cd3bb28f32ee83092ca204ff45aa4458809e67d498f3448399570948ad422cb53b86189f7dc64a94185f9068b30cb52c8399332fa2c54b0c27c8b30e82fb3890925aa93ea745d9e6282f399a8e18c5da32872228abcefa49d1b4447f9448c8bbacced170739b98ef32ea541fcff4987fc652224463a4e892a53ec5)
(br 139
(k 7 10 0x4652d2328124a4dd338ca5a4522a4ce322565a5d0568fa62a4d23ae8749f48730c79926734a90f127859ee43d5599c24b7a4e7b96f11e17d8b5d99c6503412825141cd2a40d048a11b2acfb5d1de8793e810ee3e8e6952e899c6449d338cd153d12a3cc63caebb4111954d54eb11)
(br 119
(k 6 9 0x1014242a53b1923217699c6c1853a4ac66764c4f146443c564759266928953c61e8a8814ce122cc8aa665da5633410c779a6e8d8873ce4631ca0986549fcbb9581fcfa5aaac8a88b0feaba3bce4f11)
(k 7 9 0x1312172507fa8d5a3153f1b10ba08b588c9c889197f91193851ab49f8d851ab498a4a9f40617530b2549d218e4f96493a044eaa63208993c2d0f12a4f87d0fa812561ee91ee4a8ff5d8c518f5f3febb19a084fd747f98e4a93e8913340aba4cd514ac642aa75988759eaa6232b)))))
(br 97
(br 74
(k 7 11 0x49e528da2c28f27459eeff1fe87a9c8d93a2d89493dd62327cd54f34ace64cdde8711622c45c3e5216d023dceb2528b7f91b4cc7c9671f1054a63f2b399bc4f52b28e48c65162448ba0c3a64f2b39a3c7491f9087fc9420b5356a7b1f7c892a7a5120d0f27a56ccdde445314a420e8a7fbe41bc518dba6567f)
(k 7 12 0x116779474adf27d1e24788f77c04099cd4eaa33e51e4991648ba44ae5223cb322a78bbc95aa60223e329d0759471f40875a4c87a2d66106789fc910b3938f199a2c1e32326a40ca494c7e96109558f26d286f19388ca042cbc666a3778ef1031f1253ea2c0a325454f13ea4c929198aa45f2ad))
(br 117
(br 98
(k 6 8 0x45c918f9feb31070f31b3f895c65fe4a5171179ebe63e9308ca464246494c7c2d92249bfe5624c6f8ba9c7ca2e0ea1d66248cae32466028f)
(k 7 12 0x8ba5684c142a5099ac049888fa4e02b52323c829e329f212c715588c5c9ea32f93a84ce332b45cf98288b9f31f9aab447e124849ac252925290bec5487594a122ab093c5f31f9e9070fb1d4f35493584d552d256b520f05988a71f2446573306fa2c5c3fe0b092669da2e2fd762fde64cc53a67312a69dd165673266416a21be767c9544f8de4e86f2fce62ab1747a463295))
(br 127
(br 98
(k 6 9 0x9589f3f98f2308f1eea7959227304790f2b7b98eb32563e40a7251f2b53fcae3619cf9878378871a56a3ecad8e93)
(br 86
(k 6 9 0x10f314241e6624965284acc4652949837aecf759cac8496920b0916621d4729929154ad5d8cb1c22e4631cbb599115050912319296a1ca546ef22a26b1f456aa246321ee7717753286a3a8e4af9)
(k 7 12 0x878bf5dc25190b617729778558b7252827d95ba4778ef31c28dde6392b7c9f64a244ef126c774ad41d4bb9190f2ed66498b3488b318e9f0931d26152c498fef1638937b89314e4f2b24a8492646566bb43821e427ca4454d7ebb0de1f23c50794914496527c9d3354385b2a66f3a82d64e639274717729262f782cace695)))
(br 132
(br 62
(k 7 12 0x3a68aaa9d490c948797655e03350ea43cbb49501133aaa82ef9aab4968efa09079a8ef1353f97e2374177aec7c9417788dc1e6b0f9ea4a43c9aa832746c93a36fb21e4d6370722e565de7c9079accc5d98e8397f1faa84d5ee7774a548b9f2638879d280c5cef3e69622c80c5c31a6679946ef13580b1e4eb5)
(br 57
(k 5 9 0x404e911731e02b52321228d9434ed8f1f26a7c8838bcceaa1067f1178f9f6bf5d9e695)
(k 7 12 0xad2547d9464c4e93dc5ac7c4f91e2b4de3d9dd2c4083b906814a81d4b6774eaec74877cd55a45cef5a8bf27c8b8639aa3d2b271de18f015a91b3dd1f1de1de599f3058f88dcd47b4b2028faba8b9019a829aac8377c9c8f96647df2bb568459844f95b1b08bc7cb3569e6f70ef3f917270fe42d1f368f330874c7e4ec71063a51fa9a5247ce94e91f3a4bf8daed2a87)))
(k 6 8 0x119106e92322ae6a43cbf8b9114a440c65dead07398931948517488727c8f1164791739afe329522e7783c99c735993e45d1ec50e909d5fc85163a52a3a5deb5))))))
(br 97
(br 78
(br 130
(k 7 8 0xad13387c1d2520e3ce332120e9291d2b63e47c5491f338cc5c49566495614a888c7c8fcf5522671d23e54d163221c9705d8f9fc8f8fea907149acd732b2560d62e4a38fc9d0e23ead4ac4d55987a4f3d3f909142569a4b927a5c9598c97666ef)
(k 7 11 0x4d5eeb30ff1433551bbc569423fcfaa91de2592b4992b9192b7f8652866a4f52584a544ad094652a12e3fd9c49e929abdd531d1213bde62a5560f34ae3e951194064eef438f51353d5eea90a1404ad438871ea569fd46ef34c4421e83c248f9de1fc979588725e0f294a8a91257ba3e77c243bcfe07f5ac7cefb085ac7cefa4ca55a0fe879df332422830f8bbddea47ca70f77a91d1670f4aa5e3281))
(br 74
(br 123
(k 6 9 0x172f32369490f2b5fe0ee93485730522e425293a66a7526a3ed1f94a3a7991f43d66297294d51d43e2e8122e11b50dff2915287cce323fe4a4cc59aa7351025ccf63ef9)
(br 83
(k 7 11 0xc33325715032a326f4895a879e729079a57058f91f43e36257057f9747caa23e443e37359e86f3ac56a3aa32567f43c43de69794a042a51995a2e2a49ec2499a36e99a8e94251711e7f9338ccae0a43c839d3350eb8fa1f170329fe368783ba7b450e6614b95d1849eaa54b75cae5223e25d1e4acff33095cf519949ff0f23e7fbac28f1974c6df275)
(k 7 10 0x3e44a4f93aa8cad0ea3a51f7c93d4ae0aa91d211e758e856a1e221cc51a3c569fd171d6877c86f28c3e6567f8283fc8f7c9d447c5c3fcde4acfe256f947c162a2b428c7f52e3a0ff2b829445195a8121e8b88b1fd5a1bd52599d65293)))
(br 86
(k 7 12 0x3e4a910e2a4ef51c0409f1f7c88abe522a71f20a5bfd0f47e52f923f1751917052c9ea31fe3ef943878acc8fa2e1e3150fe87ca51f95aa487a3ef982a4c21e3e0a19aa4d521d481599434cc99c94119a99d5174152626a4f43c7df2f7)
(k 7 10 0xa73dd1d1ee811ee3a4f78e9d41f4e9778e97c83fbbc59ae412eb3949d60228455966911ea7c89a9d48159a5dee1ee43e7a94ae43e87fc85428b09125243a05725088b9dd2b74be4438ea0a5c7df27d1d487a3e814bacd26b5))))
(br 85
(br 124
(k 7 11 0x1f5264951548c74949ee24c24d0f4b25e3f0929653a3e52dee28e2aff23a2527b824e96878fc2429693519eeff5690f245d2296ff12b40c7c4947fcacfa2b456a57492572540bdd72b509312733284889267d11d2670f479334f89da3b1725687a3b334ba05721ee8f1d2256b5a5a4dfec5)
(br 64
(br 98
(k 7 10 0x1528c8a9909173ec4ed338bc3dd20c744a4f2124ef7127a48f344a328788bd45693e4152193a1e7b83ec9449ad58eff21e3f92b3bc8e8e923af733c5d1e45d1f13345ebe2cd178fc74998e94162f0f4b84bba47dc448b9277d91712f2199c153eb9)
(br 90
(k 7 10 0x13124aff948750c78ec9487cf6127d0f343e1243c51c7443e0a7b947317fa24489173bc8f9df27848ef7fab44f49da48f34487ba263af512e22ead5188f25c7f8594b25c87c5d2621f494ac8f91d47c5deeb9)
(k 7 12 0x7f8a387c2ca0911505fe87bdc338f33bcfe42d8e0ff77a2e0a62da1d8f1f22e1128763c2d4631c19c878fc5deead08cba63a11d9290f13f1913e87c960a8912743ab4879de7d21e8f8ef82ba61229d0914f1920ae914644863a8cf73e8f174c95fe1d27f9de7d12e78a9dea9d)))
(br 130
(k 6 9 0xbf3bc77a1d3a47c8fbbd5b090a924c893a8599d49f0f74a6564a477c266aad439253a431dd2b518ec51dead34bfc2cd6a2ccef0fb4fc841115652f172eaa58ab9)
(br 136
(k 7 12 0x202ef27cc72a4939fe286127aa7421d122e4da1fe890fa50ae64254b144b8c74993a172933c87aacd22b526a404f54e8876288a9ea3ecfead2127aa74b501ce972743b15de1fe7aab47db146288725d5a292f748512b5639010bf509ea9d31552691fe29dea8492743c8791e7fbdd662d45abfc224faf5425de0fb44bd509638ff3d4518f55f9f55275)
(k 7 10 0x77cd47794b3dc879533d2969ebbe6b0924e879ee2b4b55196613a3a4fb2542474ad58e54bfc3a5223fc7fa24e9599090f77a8a34a5fe890a1a4a6ae96385f9cc5f9fe7d548a31d29d3145d146ff1ea62aa4809d20fa972743ea243e96a937a8a313ae9424b57fb1cd31d)))))
(br 79
(br 98
(br 92
(k 7 10 0x45c31df68bba5211e69084527a5d8bc44255219d9e612b59438812564a20440ba487041ccd2e5da562ef91197c88ebe454e57314644ed2e5dc84de22430a4e5da04378a2338c73e4c2952764a29e4664e934446391f4f483a33334b832c9d77598b91146425499a7689ac94f49d3b40c85f705)
(k 6 8 0x954862e465211668bba63a910511a4f974853be50e29c538e9929a60aff0a94092234885a0440a4469749212662ede663a1e22f5))
(br 78
(br 130
(k 6 8 0x425252a2e923247dd21071f42c77a4a8ccce12870694264a17654cce32eb26610620d26e94462e47c4cdde4966a518492151c99c45f6b9)
(k 7 10 0x8fa4aeb14ef520e929ea858b39ec24909d20a38c955d63d5193a52210b29dd25f23274a44ea1441aca7266fb7ac8414880a2ca278afc3c4b63d52ee934c7424f0108b93c652247cad4f61211f43ab5197f9170f1449273c55b1f23e999334f49ea66958bc649ac05d645c5f97c5f9a4871222fcd21650e8b0b32d8eb1e73332a9dea47c22c5c79bed7311))
(br 86
(k 7 13 0x22aa31128ac14216c72fcd2f5079408f97891b3c67a18e78c74194f131cea79a2f113e63e31e02eb084c2cea2131110b84c1512415113e425e1680c24fe3c4458c71b1e279bad4e870958ea6a0fe51a060a3e4f31d71722e7cc152628d271e31d1f7112124ae630585a02b9)
(br 92
(k 7 10 0x27a4acc30510530be43cc75c5e223cd178e8971f67f06149d463f8fb4ba060a8924e3c63a888a3102890fb1447d9764e7f82c2c79a2e2669ec25179a8ef47d3d1e6fb103178883fccc1df09289033d1f64ccfb40a2499812d033377a2e618284ed2ba88512067a5311f3f9053cd021e73343985f2bb)
(k 7 12 0x29c466a28a8eb1d0bb29ebe8b8c7205e63ac44425760f28153c1424a615d94ef91668a9098584cd253fdf2610a4a3e9eacea68d9ff095d9331ea7faec828f38891f4cc78cf5f2eb53a1c3a94e3a5763a484bfc8f0ea538e946576818e875bed171e70b22f151fe40aec8d9d68a8ff20576a7888a89098d90929dfebb455f291)))))
(br 124
(br 127
(k 7 12 0x2e656f717ebb4543de4a74ad4ad14b95b145d8f72ecb5316562971f3151556a1c9b9532a72d15b358f9432ae474ada1aa6a395343c6e4a15abb15a62d2c5dba4a096a92bde567512542636758eb46d4b8e8eb14e54bdd4b95a1e2851f5d8a129d8a236a1314a1a56a5ae4e95a851976bf28695bdc95d2d5b29)
(br 117
(k 5 8 0x1192568f14b598a72062e29d172e6562972b267190a952e2f3d6282e6972b5a8f31e28745d5b1f)
(br 132
(k 6 9 0x4a5055697f1b45d0f0bf9487f43e6707142245721730521c8daa675297291051cc875dcf52a21c2d50275081a98815cc155b1f)
(k 7 12 0x24ab52528d9e2ad3148f81dec70f47e6628cbb17e734762e2a4a58e64f552f717ebba79174948bc7c29725414a97b92547d764bd3d5a2665092a6f1421774f548a7a052f171f58a41c204be31ce643c7c52e1e25292d2c8ea4a617b894c5d0f41c21cfa21d031f4bd3d6ab9))))
(br 130
(br 92
(k 7 12 0x54944691144dd2b4958e610eb12f4f7d94f43d25959666392718e87d3ceb8bb1447c6f958818bab48e9e68795a3ac40a5c4094b9ac3d6649426a6950cad8eb521e41895c9426294caccf0f5a92554c37a0e74a4b352224ce3274c5c099ca4fe611bd424a61e464f12972992caca22d4ff1fcbf1bc45cfb5f8df7d067438f320c339072937a843f8de1be6a8bc3cba95)
(k 7 12 0x13a2ed2a23f17568e9284b5079d3cde8f97e9539c245998e12abb90863916a106f4a98aa91eea725274ad498a3e283197b85398e599d4bb296ad94a1c2858e549a656ff07da5441d2b54b14ad3f8c745c4a98a5acad1e49d474dd074647b8a5a8a9594892d1c438d34162cadfeeb))
(br 136
(br 139
(k 7 11 0xc543cbf4049a85d3ed1f4ad2a2971f405275a8690ee6392b3394b515272792e5d62ae443cf34a95b09040ad44cd4579a569528aad8fbac2056a3dca23c895d3c5f1451e6972787849e1e81146754791b203270eaf723656a2c4eb1d7ef5)
(br 99
(k 6 8 0xeb2e4f51ea5ca54c5172144f31d52a7ac245243acc542628a14750f3cd723acb9809374ac6321c95bcdeab5)
(k 7 11 0x54c3fdea8b26e3dc8f939fe1277ad2e1e2d45d144f318a5a8c52d4ba872127f9d6758f83de4ef50a7112b57bc7e6ab31ea7f9722d4f23d48fbae7a1fe2d63eeb16ab907d21dfe3c529758790f254945ea05d33ad5734b4a88d976ff2e57f2b0a12e56a4a8b93fd8a043a84ba95142c5166b58f8792d42cca9af8a97f9448d94f959fe873cdeb21)))
(br 142
(br 58
(k 7 11 0x8f3fc7f91ef71fee91ee748479fef73a567351297f8fa1443fe32a111e7facc7faa5ee1761ddee93bfd7e2a4b374cac3fcf55183eacca9284b53d5ee5f850bfcf54d450c6c285ff2b74b1c47c6f2327aa3d4618f4f2528cc7c7aa3dee3d57e13a9112e4ceaa28bd5d317)
(k 7 11 0x5644e95a5aafcf73a42853a1fea12e48abd56b210f77a95a62aa41ea512853a242a1242f55ab1c63a4212af712b29314c623e2e255e60f37aa740bf1774b152e1ea9d1197bab428cfa28ca89259499c7f5ca5495a2e2a6422a5d2c5288c73acb91cc84a523e8e65cd2c4495a7a9295ca8c43d1fa48f563a56494f58bbdc7a8b9314fe7fc856a81))
(br 148
(br 58
(k 7 10 0x1d2b30f721d6623ef76393d1425ac062f091eea59d2149a1bdd664945aa1ee963863c6d0f52c5996ae92ba92877a4bde56ff08f3150247c8fbdd8e47c509495abdc8fd2d663155222e4ae3e4f60e0f2f31be33452333120e7d4252aeb)
(k 7 10 0xe924aad24e398bb2b48343856a1c7d7f8a311e7facca775833976b32b48b893a966759c3d729511f43d661e47da1e9708a7daa57241d1723c8b94f1f758569f4a71e5fec510f31e623cd0f4a90f23ef34484ae3eeb3fd8a424ff56853d2f2b3cc8bab48b89759c3d72b5))
(k 6 9 0x29ca907f298fa1451751879bad4e952122127d7aa7487a1228ab42631f759fe21e7d224ad41e1247d72b5)))))))))))))
(br 122
(br 94
(br 123
(br 71
(br 154
(k 6 9 0x109a198ca5266a92328ea1e8d93b8ba8c226727893909628a2678c3e123c6027d23228e2695941267193c63a256a5accb3adf13879132a72b2cc54e568998e02a7)
(k 7 12 0x812a6ff2d443d174960284d0c5290922684a2b410a278c74fa4749114b014c882a2b2b4744ca12a4c056b272564ac28a8278c75d243e122a6b331c2c94e3ecae730b21e4160218e95bc62a2571502ca653395c1672145050a74ce56f18eaa4259fe528b3267170972b13380d4d4e3fca51027f84e9cd4a5913a58a45324742c58f4926717073a3933808a39cd4c244be878630ea7328cacdf19))
(br 63
(k 7 12 0x22661a664cd3b51c752b1472522a90a4a8090189880c8480c75133fece6b23a2ae4e859214e51d7f8ab29c12cab4ae6689986970f18ea1e80a8e6a7d15a8092b4b82d4c6619dc3fe7249d2180d4d474310b44cff9ca563fe3a2ac9592b29a269728e1ee9)
(br 127
(k 6 8 0x8ca643baac50cfa26b3b233433789ac4c90a4b3b24a26633433ba8c52459c645dba52a26ae944844cd4faa71397492b59863a5725a185194c7d0fa80a9e6a87)
(k 7 11 0x488b54e9dc30d3a7898e871023a5354e93578a9c4d5e24e4e94650254a5c29c8ba8ce218ea9a568bd0cfb8c8a325697549bc8095a1d27db0c7da02735387330c90aa52e1529a9f4fb0fa465f6a19bd461d49112e25e329aa7482a1254e328159cbc4d53a5582a513353a42249d9aacd4e2441d31b8b93b50c91639bc90a325485da447d9a9dd464ac3ecd43b9d21d48159c6446cf1a19d246cf13eaa52f0f))))
(br 133
(br 135
(k 7 12 0x25de69caad1b132538fa9abc431c4b8ff093c49642484bc67a951232cd1e3c4f33f878a6415284d14f1479f506b10a73d92e3ccfe598ab4191e1524ca734531c5392b4cbc4be1ec8323d4b052467f94f23d3e0ea7d63891a3c7f9fece102a0a464b778a7a7693a044191ea58b87f11ea711e3f91b3c67a7d9aa8c1fc8f0ff25476ce17d6614b090fea74f89713f450faf10feff9588f25e2ee9)
(br 141
(k 5 7 0x465251437fcc48b8bb7786b23c874fcf44f89f47c147f9174788ba8d3ee9)
(br 120
(k 7 12 0x1d53e3e89f43c8d1d2328e89ad5e5627c7f1394d6de8791aec4ad2e3f92b478474fe6b4c48f26a8717d3e1239ea0a9713991a8ddf330ef4b8ff518b3ccd3e1627d2d51ec712e3f9fe424994f84d5627d292b52651e0fa5aa3c7f27dd327)
(k 7 10 0x3bc7f0ff272ec27c8f52a46a33fc296825ab1c11ec78994111f2351ce463a27192022035751953166a9ce45f62701939354e501638177679aaa611f274d58f6f3f8ab10e6523c4e875518ff3310ebb0fb3a53a5591f2707552a6ac74f9252ec8c8a392b1c2ee7a2ed6246535273415187321c8f45d2582ccddf09))))
(br 138
(br 119
(k 7 13 0xc799d04f91768da825062e0e6599e69731ca3979bc11f0f3e6668da564acaa8e64e91f338b82b66679a5cc70ad20e66a397d64978d62128ccbd3a5da942ac93b1de627c93a3e674725eff0f10868f8788f133438fa418aca325bdf33347ac4439069d0f9aaa7211f3349e026b518448d68f292f11325aa752e09d61a8cff0a22756b011fe146c347be4ac91ba4bc4ff23)
(br 140
(k 7 11 0xff147232461673b878519acb348cfb7fc843fc99b1e4295847a3699a2c478ff5390137a8c458b137b1ea72f0a7c85f64ccc789a1f4109f23e8e23e4643c9dbfcfb90887a66751ac87946a78989998f530d647a8c51a9e5ef91669892b4787db1c8d8fb63a3e8e256c709d2a68f919e67dcce9e15b1b31c80a8e5e0f24b28e1f59)
(br 147
(k 6 11 0x7f1fe51cff2a95348ca9bfcfe991f6878f321eb39ea420fb418989d13e3fbc4999013587d2d4fe8f9189f23d4a3edff490fe288f22647d78aa47896a2ec479fe8309)
(k 7 10 0x4bc1f2b56394b16ac7acc4ca3ab20792551ec37cc6c51ca730d56256c3479e30f079518793c4b5a9bfc589461fd212c4a20fa9722c21e4b53a3c7f0fab10e23a8ff3ea8de223c25cfa7d87d4792ca50fb90a72ff0f13fe621bca74791b7dd44f2a9))))
(br 128
(br 120
(k 7 10 0x27a9cc141f5633527a2660a4e4a91f66a0fb3584c9c9387f49e731310943e86595539389ea730f7790914645a127d0696185398c7f84a74424d22ba693e88f1f562a99ac8c44c9aa8d524cc7448d0fac847c76262a49d21e9929c398a743a8e5f19)
(br 135
(k 7 12 0x9cc8c8cd648ba4a9c94390c145288f1dc8320a7f258913185da44a5458a925d8735097ac905a39173bd4a44c90a271914e20c7f61c166a1dca31463fc9c4d4fe9726aa9beaac4d454a4eb128e862c423c7d9aa8c4ec16664bc9cd1c5ad163ecd626c71552d5059892790a4a22450df2a39c850d472508b28d5292834a8e72a708b51b0e6aff)
(k 7 12 0x16a9d162418fe3fc5ac9d1335a4499a2e5a9c41523d2d66244c5ac9cd6890899a889939527d0a19fe464cd2f1fc92bbeb21668b29c99a4e9f3bc7f9a8ef4cc1cca3778ff275580ff339ac4c548519966a8cc8c596469ac9d1e1dea55651722e9389f23c7f89cd58f090c329d099a9529385be42a91164cc9d3e49cfe26b2f49c8990593a7d8eeb)))
(br 93
(k 7 13 0x4247d933267273be1211669244909d25f12e4ed27459064ed434cc909d3233bdbe1e9d099933266864cdd3052bf093f92328c63112415099391750ce9439953e2133545c3ea6650d6f8bcee1e27639d641e66284cf5df1b099cd6361529ac8e124d41f66b238391948c37a8291a0b2b07d99bbc5893a4a854cf4b13ecd61ef121e1d23ece931c6ea60df0f5990f07f28d4e929317dc6ea2ff)
(br 88
(br 153
(br 135
(k 7 11 0x8b2629aa8c3f9de610e94e8419d28cd151e22c8363884ad4849f55727020d8e8dd9463c166223c9d9e83ec266a27ca31132d89651a3c7491e3ea2c4c5192f986424fa83a2aa44bd23549de27aa0bbe0a8c88b29c4651ec31f66af1)
(k 6 10 0x5bcf11052f946478eb28d3f2723627dd644c2f91e3ad3f05939c46388b2f88b3792b478a3106c7106eb4faa490898aa60e44d1b127a1a6321828a949c0faa990a4ef3849fc789273ce12ef))
(br 163
(k 6 11 0x89c843c60b2704cc9c4fc4c54c1e42eb14e48474c94fe3c4f9123194788b3ed254fc6c3e4ef30823cfa5a99c7f11e41b1c8c9312cc7d90a2e4e2648b11b31a9c1ff3145b0d521df194d5e30f)
(k 7 10 0xf384c9c16c43a8c92a12749fd3f1b093a0c879792b3ccfe2129d3c53eeb123778a190977a043f9df230c34ecd69648d450faab9384d559849871b102aca474508f20e1261a75524bd23257050fe53cd5e30f)))
(br 83
(br 153
(k 7 10 0x733acf11e30f146424e64b91378851a3c8bba61f191593c4eb898e93c61e46c89a0f2143c4b8e70923a87bc484a26e99a9fc4b8be3ac9928c8d9e297378f14791d20e899e489ba4fe17ceb1fd3e4143e91e793a4749358d9e247a8e1ea9)
(k 7 9 0x11b226eb0f355a3678c3c212751e29f8d8733c47993f6f759092ad1b23697186a48f284bc61f35236758e93acf1424ea226eb4f87d414793a47587d23c96a311e3c44b3ec4c1f5318d93a1234bcd52b78b0e1ea9))
(br 119
(k 5 8 0x30e0b0f4644e60af1159415064149f21c49e1e9ca8cb249cf335887a951f09)
(k 7 12 0x3a5091e274a5e5f0b222dd30f132849097da7c414e9879e284a3c9791e12e99242fb4f8a33a61f190be0593ba8c51916e9879393c490bec614f85a9870f186f1479c48793e4784c9169f242fb1e2849328f8285f43c8f74aa4485351d278c762609630cb31b107aaacea19532123af13a60a0be61bc45aba61e283393cca191e74c3c30e1f5948c61cd6127f)))))))))
(br 142
(br 99
(br 82
(k 7 11 0x5fbac99c0499a2e7dbdc5f93a4a87d2fd460d25c9d53e52482a2e952927d498abc5ca8aaf054789322e9f05ad45598ba3c730b20a254ea126772541b49d82a3cc213a49a3e2e3dc9d7d8f71e69d3eaa444c6b2453e20b3344d2e1bd2606b99984828aeccdee6f4787545d130d6f311e878eb43cdf0545899a5e43e269722679a2c7ba3c908599c8977ca4cfac5)
(br 85
(k 7 10 0xad3148793e62a243fcbf4989f3fd122255a2669f17d8a530758a8917b87fc54f74487ba04859a53a53c34a7c93bfd8afb07f488811dd261643f9a53a24c852724e4d29d6294f43c90a4c7ba42ff2427ba0512b5202628fe454f742c3a53aa91ee74b161e42c49c5474a757e3dd0b1661fc6b89a7485a8c6288e3fa4dfe7d)
(br 79
(k 6 9 0xa922c3ae3227305549842747554c548b94393890a0b271fc12705348eaa999c041bd46798818b885254479f69d828a32a478ae4eb0b1d2828d222c690d3055691b4142726f51e1ee905d40c8572c5)
(k 7 9 0x1050de4797f1722a22f197b882a2f0f8587c9f48b45d8ab32321f4c6414a1c5e16a3095828ea3cc4ac14753788343c254c28f29e6f8baa4349727c9014564e3cc9c973058585d10f79c4c8bc844ec158ab5))))
(br 124
(br 138
(k 6 9 0xb527c4ab0c5aaac214ad1f6aa2fce90faa396aa445cf311e9f1e6a52364bdfe9921eabaa8f31e67d2ac2ea656ac5)
(k 7 11 0x1010b53592b3303fa4c8f62cdc628751845468717264485325ab15727fc3c27d513f88f3ed553a4a8c15523ec4fccc9990545e8627df7515d89712e3faac74a429f12e479263a442c853e1f485558f49991e2ad1749932267134853e510ab3f899a052e458a8a66a54785768f130a520487334f88f1fd0f12f2f49c142051e22e7d215264cad58b1b))
(br 139
(br 141
(k 7 10 0xbb3dd4317e518a52652a4fc2c7bb14146499a6a28a885a8c53976bf0de4991ef7b48bf96aa4a184993ea92ee7a50e661f6a97b89327d8b210ea14e5fa74c5408276d33328d4a2865f2867311e28d7f27498a9454f761825d26c545451c2d3ee9)
(k 7 11 0x993a4909d2c51762ad4699aa44bd265297e4f893479572713e478c54ce6eeb1528ca4213e54c2d464549dc2dd2242c51d30b242bb5cc3c619263a519978831069924ea5a66935f9191526f0c574a323a5194a8a314499c6552a50a9a5a6693479330d254919408899474fb0a3ca49d249d338c89d54afd5616674c9cab87574aa48c95262d7424ca5266818cd444155262c8572f7))
(br 144
(br 98
(k 6 9 0x87a0429cb54098c5c89d54c141f52e43d0545a943fc7f7d853c3d66ab2aa96a0a1732f43c4adee87bfd664dc5aa1f1b45a647f8ff8788b3ec82cce369f)
(br 84
(k 7 11 0xfb2cd163ea74798514ea4c1ee9d3eaac3e9334e9ee811e6558f330c5f9e64ccf7559f53a3cd76a5115176a5254599062ca74a24cd0196a643ee362e4ff5d951225ee2e4ff8093326e46e8e46e675520261d0c7facc29e667bbed3b05)
(k 7 10 0x2ec458a71727faed3e09d2e53ebb3dcc73510551966414633cd6a528f725cbf4c8f7559011f64c972bb0e94594728e99955329d4fc9c4157257cf341586454a72ed3224eb51275a88abed3261a75161f653aac5ca547d91553a753e7f)))
(br 149
(k 7 12 0x1373ac0fe54ccc153334f932eb8982ce032742c938594c48f50e66a98290b4cc4faedd22ec82bac2ed335ca7c939d63fd76994abc43c423de2a93162604ea3e66a98285dd0c186a93a933314a9250ff3330dd31b2325c9d23a54a465322aca720a55ccc8c93178a65522641f46296cb5a7aac2669ef115da0a922d4aba8bfd66f7)
(br 154
(k 7 12 0x1d6878c67991b3c4eaa71e68b07799887cecf345a947b87b97e7b3a666ab0f13aa66808757bb0c3c4917b889bfcf18792f3c5d6226f76189394b89bdc5391352def0f55acc55972809768d9e23ac99c6c1d5470f378bb43ceb46c80c4c5f8f19ea2674cec4ebcd1617e7487f89c6c78a36eb13989c3d4e9f)
(k 6 9 0xbb49c93bac97bdd0f11375849a65ee8f15285899628fb2d4c324e8590f62a65eeb924e44d277b8f787aacaba4e2ed0b878939449cc4deeff)))))))
(br 86
(br 124
(br 138
(k 7 10 0x2fc7f07f43bbcc50878c89321d8a5f8631867521cfe21dde5716a628c53ecfe48d3b5d93b8783c9d53b14b77a1d46ff0ef4b8ff2569ba67113f8ef51aac12319588f344cfe27cb121c5d10e45a958ac7)
(br 141
(k 7 11 0x21e8525c55905a89fc7dc644993ea913524e96575250fefb26a18e6b3ee327792d3fccd0ab110e1d51721ce27789aafcff4987f5443f9df3358aec4b8fb13f3325f5d8c84bea2aea9c458932ac9f53cce6a157131134be665aa1c4088727c93539f65ac1672c5)
(k 6 10 0x82a5a751552ecfe77ac422f2d5898a40572266b13158eeb03ea156212e49acc7d8089325d8a1bc9326a96c0572099cd52d48ac499b158e2c41167928e722927d1474396c0449b15ff0f)))
(br 130
(br 119
(k 6 9 0x314968a9a29599ac044e9722d5564cd873912750cc75883fb0d3a267174645194a43c9617092169987f51cbb42c4953f332f90b4cd0e4cd86f1)
(br 139
(k 6 9 0xc51269993eeb216628c55598e1873329e54b16224d43497254d16030f1199a8c7988ab10ec7a882fc668af728650e1e24e7109d34aa6aa50c63cc4a7a87357b83790643afc5198e9f286a7c3e1709)
(br 149
(k 7 12 0xf71527bce443e667ba16f12362a5e223693953391d71999d548c8877890142c30ccd3e1fc6f2369f30d53430be4cc87a32a7759ee558f77f8a930d0b7887f232b13dc87c2d8f3124e21e932a60210eff5d90f858b57bacc24c9f98a8224c9f9c84b93345b1d4a27c7b94f99b1d0ec5)
(k 7 11 0x1338cac489a670124e4e636c513321e32f70875f9410d63f90f094fc2c519264f90f598639fe5cc3c4e6671b3787f97c6289d18ac799bac5566662c6d163ad0f0a962c6d4e21e46e6646deea961855a36b108e9d1724eaa4c710f5998ef70aba8d1b1730f49d3e43d6613e4b9d49d63c2e1335))))
(br 136
(br 119
(k 7 12 0xae9852718ef12ec55a8a8d8b121de2c51562ad4658c048485f87a370b092a8261964fe3e8f225c4b9468d98e873495d2549b8b110e4b9174b95d24ba08b2ee92795288325c52682aa9e25318e43a2c2242ca8ca9789f4eb15)
(br 99
(k 7 11 0x10f592fd1340454c5414d0e49de70b0f189b143dc21cea2b25544c2c8992ec52988598a7b9a444cf74ea056aab1464589721c8b62a94928a31fc84a1c8a2547f885a1d7e9128c999154ccce9f1224f9fca60f340a7c7f0d2833091721e8aa4ef31154ccb23ca1d16b1)
(k 7 11 0x10f27c4fd4c8793e9d21eab09f93bc487a4eff25e2ae1e7f875c9d671338d8a775c4d3e1445fa269f30d533514b0ff270c54fccde22669f8d8789fc9991b3c54e9f7585ca54b112a58d7cab87cac2e61e8d897d44a8c3d8a5160224e5498a9f2fcb38a949cc3a2c3e662a2ae88712ab11d481a2c64a2b1449aa5ee16aaaa74ab292c52a62b17)))
(br 88
(br 154
(k 7 11 0xf28bbdc859173cc6c3fcc72ac7a13f1b3fc45b1c61aacf30f0c73c8c796c04266c7202eb0eeb4c3c8b98e59bdd0a274ff5dc6454d0a93a167b88b27d171de8725e7ba0c45afd3a45cbb42e361335fc9d8e1df4b1ee2cc9f1de1e8521627e667bc9d5709)
(br 160
(k 7 11 0x11546487c2c87b14859d62acf187cac2333349d0b8489f7589d12640aae1f170f18a8939e33384bbc31626859254b61e0999e67f28e162964f498a96f26727266eb0873cebb158c852c9c8ca4e49ddf330ce379273f8a1bc52743c2e12c7)
(k 7 11 0x4046388121ec73ccc42ed27878798d90743e4a49c91bbe2b4921e91a4e43e5e3fc92a674912f7fd758e43c93bfe564cc93acddf1908798f0b2561171b216818b90f42d8e79988c78489592f77c5462a172d788a33ad0f1768d9ee7593b2ae1f2b2665d8817b96f878aea05d71708199966ef045eba9f22e8b2f879214a327679a2d4a21428e16f10df1543b1e3359)))
(k 7 11 0x75a1f1908729c7d1dec34ec2445ca7ac829e76b3a8e1e152a321d6724e63c4e130b29697a267591387b1487a2e9ca1245cab10a9ca1c8bb0e32f72163fe02628ff2365c9ff192169f316562ecf74051521e5da024d5ef190a325d7228d0228cb94fc2c46cebac8f78cb162e0d7350a38cbdc202873ccd64e50914689d04eb0b1191e50e0fa3cc4d2e22af32728c90f3cc4d16c5639094047fa36bb315dea5)))))
(br 78
(br 130
(br 144
(br 98
(k 6 9 0x9f11249ad454a9c4990e0ef27e6649964a952a2c4cc8610ebba587327c2f8e6771de7f1265da1cb299)
(br 123
(k 5 8 0x186a91ac126595496a61d0c5dbec4bdf61325f1530fa18a795293a6656b3)
(k 7 14 0x13ea92deaba1e8b276a71761dc7f13e4baed325a8b353d1c2ce560fe990fec3a18b563859cac549432ce4e99256c3256a775c048da0e939de1fcbf3bc9fa1863afc7f27c83a9e5f3bcc30be2a53e24d7e2a4fe77a2c8b93e77d0c5f93e2fc9f548b9778ff672c82fd166393e7120e7f49c63bbcd6176bf106799fc2ed4f8c83fd064e1eca754a7df733)))
(br 119
(k 6 9 0xa916952cb5254d4938c395c442f93361ce449e221069997cc31399ec9e1e4044caec4d4819cad33392bc450cf3939275d89ac9c55eab170d24954a3d9870f99887c5d1917663c961709)
(br 139
(k 7 12 0xeb1d22a454afe133314699824cdb3d7492724f0b2329aa4e54cce122a454a333375a7c4ccc58882a51f3326719758b34bc8f7bcac21e22267197592750d3384849d26f7133a1c257ebb2ba126b4aa67aa2a6b011339398a5445cd1552514b798e5d9b4b4a8aa91873580830e6a9396630d0b49ca947cf44d63612cc3a2d0e122a424ea2c52830b0a92067a96ccdd30f)
(br 99
(k 7 13 0x832164253999a7c438634f94617f334990611e4f9414e61f3395888ccc99c9c23cfb7b8810beb10932391ea51d28799c645f8a324d1f0b316ba611198089ca133549c52c666621ea562a2c4e6ba1d33321f0b0819cb1656b5)
(br 149
(br 135
(k 6 11 0x42cc50bb2c9125cccc749339a98a8b1029918aa70a79a88122ca72658a53e16b30c35c9d2952728889c869296b288ccd161268d9ff39445320819ec4cb35389aa7288ccc3fc0586a9)
(k 7 9 0xbb11e3f90b15222d8b134fccc22cfe4f56b27232748a70ff330fec354831a648b0c662a9c4b8ff334fc6c23ca78c823c7f9ca64a754853e8b1929cb559bdc7b90e20288aa4fe49cf71868ca54a94793549c9aa4b0123693c4455c309172799c653eeb))
(k 7 13 0x49dd62672587831946499ac8f22631926c58da7c7592587acc4798a398be23d4a498eb05f49c3d6618d09464710be892a44cd52472029996475a361b6262a6668f2362946987b153e8b11b4cd43879332367f2c8f714e7bc3d66c3))))))
(br 136
(br 119
(k 7 13 0x176f149d0f22b1717687a363ce2a85c243f92e42d4621e692a443a4f090fe2ed465253d4d4ab87bc56212e5dc848aa12a343d4a7d0b141a3649c272598aa1e4643d0924e95c55e68b0a38a9e24ad215d8a4c564e2931513e5dcf636484a4c9e1e990454c6454e7270e71b48a02156632cca3878c743c8ac9de6b52021e28092b8a9fe1ec3)
(br 99
(k 6 11 0x690835f9469f1e63b8ea41ac423d5262a9479a027b86b16666319338c8bf23e1662a1c3f875c05338c84cd0e79a958a8b22a404f3a19150d687ccc3fbcd01938f30d647a1e161a444a058ab5)
(br 139
(k 7 10 0x11b2030f21e8daec5d94e61bdc808995251b8a9ee28c991f47ba02b52ac9c998bb28733878bb2670f7bc649a92baa9552892713f1b3ac4a9630f4cc30e1ef732858c3cf78caa44389127cbb8d82964721879454d4bb43deec5)
(br 144
(k 7 10 0x87a9c8daec53986f70bf589664c8f32cd6a1331545c9c3cd865888aa9d3e4543ce2b27459fc5a9160ef0f21e5da2c9f4cb14349861eeab3e8b1116a517e4f8972fa87a0c8b2ca64ca1166525445964a2a9)
(br 149
(k 6 9 0x939fc4a953332d43fe9616a7f9384ca7e66f1286478c34cd524cd3f1b2325489f939272a41335f9989958bc4feeb0991164c986b31163e9864f53230c7d55aa5621626198c5c9d52b0f)
(k 7 12 0x10b2870f21f231d63adef2f132559fe18cab1ee99bec9c87a367890f46c2ae1ef1348699c9121ee6342c7f8493318c3f86531ac4f31ee5faad5221eb321e75a369f538ab3cc758f387acd8649c75c4c61c6c873cd1735))))))
(br 154
(br 88
(br 97
(k 5 7 0xef2368798c99a03170ca2a5093a91b0f1a1c3cef559fc95a0287)
(k 7 11 0x59899c3ddef12421335661eef789a455a2e18d172ae7faae4246d0f78aa4519d699a167b9222cca93bd761fcb324ec724eef8087f18c93c2c419462ecc649d7c518c7418f731cec18d1e518c741927170eeab87c2480a1243d1321f01426e243c87c044ce0e87bc48090f99c6440428cceaf099d82ee133d152556125550f8cccc8cc062e8b))
(br 82
(k 7 11 0x5fc242fe130b31443d0b316723dd0121e5fc2e12c70a318e51c2c5f90e51cccbb84bbc0f6972ae262ac7320dee1e65dc257ea90eb18abb4fa9c9990123687c642ede64ec873ce670977899c4d5241c4ee37132330f62a2c7b9163dd5243ddec3)
(k 6 10 0x139424a32a44ce4278a1242e1e3fc3b92e1dde30f7baac244871f5465991343d8a8b0b3878b33c48b46d0f166eb4fa9c2a5094e5193c61e1fcef0f19e92a51c3e661671945c9e956319668bc3deec3)))
(br 88
(br 160
(k 7 12 0x22687c8427e4263c2489a1e6388b30cfb1333de1228e61dbe1f43909fc879434951743e421662a0bf2c9664fc85322570f45dd20e32110317266c784c9c7493e3dd0f5989f10f84a062e2054963c2c49d4963887aed2795a2e3cc17c874fa648b8fb3185f38a2cc39092713245c852b1ef17116c70a39398e7592b7b98ebb19)
(br 178
(k 7 11 0x21eef21ee91de3ec4cdf6a974c549192f93843d532f49d8e14b274952f77c2487a4e9190f97843906a9cecf31499d9e68b638ff2770f9592f51c87ccddf191f621e9927a97a47099391517651e1e990bb99a5f09778993ed691234be1f55548a3a67550eeb325e9dbee3321)
(k 7 13 0x87cb45aa2e1f517548b585c5489a161332d50f8588b4ccc33fcac97a46ef8abc443e162569793391c55df0101866696aa49990fa4c2d8e10f998c743e5aa925b0b8b88ac5c5dc6d2f14b2577c241656a4c8c32643fabab5a1851c543eaedde4b496a2cc3133969f553212761dea59289d9e65590643b1cef998a58b8909de871cc398ee5d4c879a2e5d1d67321c9d9e64ce2ea54588ba3d8719)))
(br 82
(br 160
(k 6 11 0x11638887a2d8b2113e0bf84a5687cccf78c90f0a387a061622c9f1d30f62c5c3de424ce128a87dbdc4f97e51a1e459f7338c90f2bb3913e87c261624c308fa4641650f3945c4d8ac7)
(br 119
(k 5 9 0x4548aa1f1922a5d89dcb616176799aca3106bf1e68799c241e65dc26662de99a5cbb80a2b21)
(k 7 11 0x3ad0f2324bc53a7d8b211214b50240447a13332670f3de3246ca70a387a0616464809764fc858b1704bc85155aa2e4b5158491722e323cc8710e8f11721d1eb52025fa1e7d858439e719485171159ca427d032cee268b9e68b62b1c7b97e45dd245443e7b178491b31d0f2fe5a0eb4ce26879ef2b2667ba1f178c90f27c8a93c2870f3b8fa45d86f70bb3dd063eafe42a9)))
(k 7 9 0x31487c2c8a9d68790f7bc6487a1643c87bde332b0818598a4cd0943c5765687bde33170b31769f0833ce2a4553e7f9384f967154cc244a759bdc5d9ee8791e3220e87d9445915418ff5d93e879758b21))))))
(br 150
(br 124
(br 93
(k 7 11 0x1091df071df171261fd6221d3e2c42c57e7321d2a21ca19f6a91f6713bd4b1b0fb588fb4f9662c473236874a8951c4919acfb52bfc4ed2b46c3accca6424c23783f974612144161e4d5478d9d52648d1b43d193bd320ea8b90e71109a19f6a91464bbbd4ab9)
(br 88
(k 7 12 0x23687a5487a027d0eb46d0f4291b43cfa247092671b07d30d0b0fa19c43ace64cc8da1f6f529173fcfb46ca3847999870f202eb42848c6ca343c42b1e2b191464287330d2a48cff46c61a8f0f23687cd4fa7f2361169998e7fc3c47c6cbe46c7f43d8621e3fb0d2a31c9994663bec87a668290f46e2e8f5287f28cc746c3f8c741c3cfaa9)
(k 7 9 0x11e4fccd0f1225a9471b14a3eb1c63aa43fd5611e990ff4ca8cab778951563fd327d549fc28cab14ac70ef4ed46ff8a8c748dd6294991fe63956790935a986126855c88f31c9352c149996a3e9431332361a8e1f01)))
(br 130
(br 98
(k 7 10 0x5f36aa423c892290f5aaac5d90e21e639d48d98e266c7409b55226651d334ba04755ca7c18e734989f4489318e87a7dd243c8b31d52b105dc84be990c78d8c722c990c754cc463ce61e3ed3312e31d266f10143cbb3ca2c45a6642a5)
(br 133
(k 6 10 0x93a7c5dc5c2ee56f146c1bcb50ea80a9454a12b1478b117c1d612a50f13aae53e2e5095fb1c529e2ef12a4f9634993218e9f22ea9236992f83be86b90589269598b1c5ca124c96249a3d4b0f)
(k 7 12 0x12b4cc63a4274d1c99cd48b98e18e4fcce421e687cce1221f2b45c93b1dd2711fc46c27d2b8d8ff3331c999870f42899c850952aa426aeb14a5ab1e262e454b1e422d4992a4c309977952b918e779331fe63a4d52a587c043bd323a480aa27790eff4f91b1ccb9548b121c1fc891fe9a9d4a63089394c61498909fc50cfeef4cae52a3fc90c6c4cd435cbbd4abb)))
(br 154
(br 88
(k 7 13 0x3a6365318e21e952a423cce35a7c39952c79990f85c2443e12216c74389f31c63a1f099d847a8e2e6f0632f90e2a54a4cd474a93b45d8a8b2364bdd6518a987b0c2ad17498b33a53e0e2c75283a51684cec5da1f174a974257072aa5dc250f998c341d0fa3850e1f0985887912c718f090c622cea55aa6027d)
(k 7 9 0x3ac24449f42e53e11556242879d2ab3eb141bc89c247d3a90b46509117515d884a7c1d4ab87aa428c939acbb84bbc90a1e458a93e897a26750a21c8e26b84b1e0243c8993390c5c46e0e23e2687a2c43d8e8084b976a9909f58aa5))
(br 88
(br 172
(k 7 12 0x1264fc84c72d42ecf339a548d97628efb63a1e41d1b45cc34aaa487885638c739c2c8d9d624c8f27d8ec518e6293b3cd2b08b79b1c43d1e6390f40c5e322ec4fa568bc6d0f2764ad0f8b9e6c754a949590f41e4227c63a94958c89f2cc17d3e79a1ec78597422f3331d062567f31de65d91b0feab266c78788b46c3ce26c76292b0bf79b1c8ba5624ca363c3e167d)
(k 7 9 0x1d6879f487c2c3fe1ec5216758e924eab216ff87cac3fc7d3f90f62c84529265d90f858eb2958b1721e425479391522b133f91307d44915a49d30f628629e28903a9f5e34913e24e9f2fde687c2616c7))
(k 7 10 0x8bc5490a2a7f1565a946254879e6b51567d3f887ae4ff5dbbc2ec2fc3e2e2ed0f598a31febb43ddf0b0ff779d687a42c50ff172ef5d851a1e5dbbc4e62a2fc8994c849f4eac7858ef06f87c8443e424e626c7628c711763aa4879173cd0f63c2c22ebf43d5242c22e673b7790b22e7daa487bbd72bb26622622cda9f8d9177587d86d1e5163ccfb1363b16b2a5)))))
(br 158
(br 62
(br 124
(k 6 9 0x4e43be66f312f5187f99820d2e3cd17336292b48ca314a1d5533377c542273558917404755498aeb14e478f218a9907795d1eb1328a914e338934b8ff2b14e3f9272112e90cd5570f)
(br 154
(k 7 11 0x29cb310f77aac1d556a910f518ef3cc4bc3d563cc255e30f538831d43dd563dde30f54a045fa1e3898a079629770f2025dc25de20d0f2d225d5d329d445aed52a524e0feab809762ee362ec45c6c4ec755492a7f236598bb4050977a8de2116791668927646cf13a8bb8baa48bc25d610929d163d2128508ba3c31a9c7aa92ec33a4e0ceb3428550f4a354aac51893225664a8a794e631d4ab54bc61eb1)
(br 136
(k 7 12 0x21e59c2c46cf72ec47926449330f8b8f708925d564cc3d66c5132559465f92b588589d6485177ba0c7bc044c8a35589945cab58c3c23655c3e2e959d4ca1568d9d62ae1eb1264a53c83acade2a922a78895bc57611747ac4518fe4baac106b130e5626646f18785892c87946752ee36ef)
(k 7 12 0x2ac31566830ef8a9d4495debb12a25684a561621f314858a095cce2ac52ed524048da1e90b1484aeddea51d62acf18782a4fef146ceb1024a9652051b2acf154c3e5628cbb1770946c859530f0f32ee1275833a061f418b9091530f26e43d5741908ab5651b22a80bc493959809e6236f15dc24478a31fd562133b5663628c8125495a475978c3ddeb1))))
(br 54
(br 82
(k 7 11 0xf711e45d8b0f3bc23c6b809172668b9d30f5d9177b9172426f62ae41de8bc2d462eca911ec57592b48480977177bd4c047c4d177ca42c5759214adef3708f4998a538c5126a93bcea1470b116c54f88b152bf1d25ca7c3ca4288bbd771b)
(br 76
(k 6 8 0x2e49383faacb987bcc93a3687a0253a7c166f7a087ba3673828a90a385bbde2751724463607388bbde2bb)
(br 124
(k 5 8 0xa907f5389327d5229d8aeb0a723c9330d521769f5c893315570f)
(k 7 11 0x9f075bcd0f848f342dd2a708b0b990c3cf14f89f1e30f53b1446cf11f6ab44853c3cf75490f4ac5d3bd6a13eb91d52b11079a1e95539521ee80a1e51c5c3ad1e26b0f78acc93a1e2ed0f8d875a1ea730e560de7320480a1e8f8baa52643c7b85aa4c8987acc51bbca95588bccd270933490229d570f054a9d1eeb21e22e4e77893a1e75a2487ba453aa656f1112126a73ed5224dd226aa962c6d3f05))))
(br 46
(br 124
(k 6 8 0x147153ac79976758ef8a9cc8790f53a044291742424d2a529330f5dae43cc4ca7e665d8a57589f29c529174f9214cae61ec5)
(br 74
(k 6 8 0x30c7dcdc5888788a0b1b166f124e46cf143e163c43ac54bb77a643c48b9df1b5d9054dde61de9a8bb24e871b3c61f09117265764845dbbcd64847bc4566b9)
(br 64
(k 6 9 0x26290a645894f091665393ee9132b90b129cb3878a779ad43ae2e909de082ad5729722e909215ca6474a9e1e111414fe45c6c34932749355cc3d3ec5)
(k 7 9 0x6287f3ae569f132b30c55288daecc54cbbc5884cb162243c629729f18aef52d241d62e449bc61eb310f558e98d8e92370978a7d0a43c5ca7c62a2d4b350ab4481cd16c52128515662a25620b9a0c9c5c96aef28288b153243c9f1762368b62bbd4b21))))
(br 82
(k 6 9 0x12121ef9087c5d0209f23d0f84c5d2b0b0659da2256487c465617687c242ed15aac462e4cc47a02eb43cbb7caa428e121ae021338da2c4251ea358888c6d76ef)
(k 7 11 0x22e77a04a90bb77c848d8a9878a9758eb90ac427c2e61f17162ef40c1499976176a9176ef8a8a716249a3c47b0cab176b9878588eaa975be4225624c8405de99116b190ad4479e2177215c861c3c9f3cc61a645c9d6221459889978cacef82854a9c24c995caedf21d687b0c93927759cd6295)))))
(br 62
(br 124
(k 6 9 0x222eb15f9a9531b121588b11d5113f9df332428db14499338b9d7012664cc8b91663a0c14b2f63bcd8a48d1b14a5490151ccddf15)
(br 136
(k 7 12 0x162950f72ec5fa8d325585f2fc95a3d622c5010895992af79a98c588b11632b4a9fc59c2c479fe55895c550b272f72c47bc04ca0f345ac45da945da64f2236b14041627f28e4f15aa81fceb58cade2a90978a8488b15a9462acff15939314ad0b8d8ff256f12948d92b78a6576ef)
(br 154
(k 6 10 0xa331952424eaf71130b0ff55b1442e123dd2162a942ed524acbb7482aed254d1ce98988dba4f185878d6445917479fea980878aec2a51e7791749d8e78c0612b1)
(k 7 12 0x1097bc9c59c548b9670b1273dceb59b141fcbb28e2aef1418b98e548bb7791746d1522a899ff2162a94988912ee421165998f49242a93be2a17e77c9d2f48e1210b92bdc5dc6c4957680c2497a5622e8b2cc9da5ec7628a92ccc7859254ad3177c5444c79976655492b18f01629df21ac85998e77c2c1e67f31627211168b96651cf363a161e6c7629df150fe0939fde6c78590b77c2682b1))))
(br 98
(k 7 10 0xa714eab08b8da7c25f17758a72ac117358988190a7e36f908ca72eb26a9cc6c8d9ff21548c746c8f2255612622d131b4fc1444c44d1f1913912b99c651f057588ba3dee27c539173513ef90a7499164788b4fc1636a5)
(br 128
(k 5 8 0x47c4dd6f90265feb3132a97b849a3cc775c147c9273bd32b5)
(br 123
(k 6 10 0xbb4a8eb1110a2cd120de891447530d2a0899ca327554c142ce0a0b382cacea2a47facd769908f3fe568b88f6388bcacbb17661063c14b99c8fb8c911989d552a5)
(k 7 10 0x7cd5cf111b3c53e0869fb7bac5509f8d8952fdd6a91f22564fc6d2182875889fc49d17829115c895c45e206582a7c8894382a64565054f9337c89f1dd5277a9636bb07f09f829d64e0eaa56384caecc77882953f593a48b98e23d4322ee94fc16370b)))))))))))
(br 124
(br 98
(br 117
(br 158
(k 7 9 0x47c2732f7d83791f338cc147995a8f8a12b4fe1671f5395f4bc29ca53ace452c751f13126102932ed0e102878f8932cc948935c8a740c7cde46454cac528a554c742a4a74996220c36a4d4b3947c5c5c88f24d4a8b87d29455d399487d78a4d4f0f)
(br 142
(k 7 12 0x4cce719284ad0fe5388f919052d4479575994f19408414f754a3cbb242a720a4ae5eb33788f1eea70c6b37fa644587f9cc8b538734052b1ef19233132264dcc799c151ea52569b827bed0124a8bcad19236ad979398f9198794b16a7d9190a25a9dd332f1377dc85fe93)
(k 7 10 0x41552508935883fd263fd0ebb08b97bcd4b1903f91f2b898a51dd2b929f422c7d588f352847cad6a3ed130de47c6487a26177217ddb60a2025da5e7712f809771911e3fcac80976ff92a3412652c4e728c845a948fa367fa4e6a4bc4991a2350f1f3fe4aad)))
(br 142
(br 82
(k 7 12 0x3fd2315f99bec3ec4c479563fd7623cab9981ad164151e468fb4f116ad63c544b8932adfe0b72b4791345c22e269987da5c8b49c153f1b09929e5624a8bcad062028ca568fa5c8b8ee4658e8f9988f2568ba5e2629cab31de6f712e465324588324c8f2ac8c9d27727cc71e663a2e9e44d191724795645ba6664662f0f)
(br 92
(k 7 10 0xe63f9134ba6489a4c4091a9f11e41d2b2652e4bc5abfd262268f3fd563ed2522695ccd3f1b049d3cb58384bcbe320ce264b68f1fc38a5e2645d3374c3c5092b2cd2e0c689913ae8e68f07347acc8986f95a5d3208595a668f23e8d09f1112e4cd1347a049bbfd56f7)
(k 7 12 0xb32a4ad23663ad4638b34ba6446cc74b89759863a5d5a8d18e23e360828f7b859a5c8124e1eab1f689889b1e2a23c22690a9cc6991d29f24a0ad3fbee524bd214ca4c74aae361265a55b134661e2cc29e2628b2b59a649b9451f47395aadeeff)))
(br 127
(k 7 9 0xf72331b1ee4061e8d21e7bab424e421d443926ad8d890c048dcac46ab5ee24d01879f423576908a1c04bb2432b2b5ee23c934ac46a7c46aec18e87899eead8dc942cdee24d8e87889a330f08759aec18e5dd76769f468559664fa343fa4c4696a1f4b563a1d5b15)
(br 92
(br 158
(k 7 11 0x559050ff134fccc8f8f3888f312e2a679a950ebb8b8f389bdc3be2e294779074fccc90c5e7612e7d4ce26132b31668f0de41441a4717528b34ca5c3a51e1d27d4baac1e65b20e3e0c36f3c41bd1a97218e9133215da7c3a62e26490c5cba3ea4e9f0f)
(k 6 8 0x2ac466369f23624e1e2571b3de4a7d21e43d135766620ef146c4bc3d6a46c7dc848d8bb4054f90d760a176f11762ed3f1b0772ce025d92f95bde4a8d))
(br 137
(br 62
(br 135
(k 6 9 0x9311e4baacad2724ad2e8d0ab4b893059d3d2e8db69495555b15059a5c4c90249a9e5216c9aa8e40926b34788b2345696693788a58b72b2cd573d)
(k 7 12 0x8f47c23d169595a4ac3a95a8b78ccca7a0278814a872ac43a3e0279d3e2a14a1fd1b1556b1c1fe564542da9763c7c4995624e4a24c43a6e8d8a9fd5b1b0c743921514f14b8c7404f31e73d12ead8f8ab3f8368ca1d67b3914a3a96d4f4972b26a95c051ef7))
(k 7 13 0x2ac9f2367ba9c2564fbc6667bcf4559e22ac4fbc6663ccf11e7156389f8d8ab2cdee8d05a9ad334bc7f47c45a7d8e1598a91547e4ac7115416b3337895924ca71593fa3eb51599996b052da4988fad6b3152be4f8c78fc96364945a98f357bab44792e11a9f1154f92ead8d89710e4ba9c4052b36a3dee1029727c16e7a8f2368b8784590f0ce45c569e456328d12e43d1545ab58ea5))
(k 7 10 0x47e0b5d2b53d04ae4263c7e0a0bb9ea0e2ef7092a3f05ae843c955b1b09ea5d524dd1b17d1619ca922d1e46d3e232f3116ad63c544592e8a88322d3345d1a20295bdc40672a0c1463c555a0ce4baae7b0f))))))
(br 94
(br 140
(br 82
(k 6 9 0x7f8752ae6663c547fc3c0e3158d91587a9c4948fc563621c7dc552310ea37faec8a953495fe4dd134ac5598e1c4a947cce3a2aca725d86f7)
(k 7 9 0x95a66f705894f598a8ad405ee24af708f3a8c723cd71548c4c5144aa456213287245763de3a147589771b236a2a86f79292f3ec5d90f45116575464969223c6b4ca462aff0ef44e2a1168f9df159984bcacad0917f8918f91eb18d847ac442a2aa78793322a8ec7d0f12e87a3e6f23a2448592bfdeec3))
(br 119
(k 6 10 0x2ec15aa38a847ac47f87b0c23e5dc96362554f0870ce43ac5465d8c33fab62aff27a1431b3fd5a0fa51a1f3d18e8d8ad99a73255888aab53d14a7fc957709)
(br 84
(k 7 11 0x20ea3415150961767d9ce1243cf76190575cf458546429767ba5a8285382ed84ff130fec303ea8e6eff8aab423c8eb1d4a2ad860fe3798f0575895bdc30e1f2d11a1472d56c55ff011013e986828a72ec52bde3ae9)
(br 70
(k 6 10 0xad8d9e2bb0def713e18eb124a5a9153e9fc48925454faf725856c56471312d5691f3ee7a2ee4a28e02eb1d25697643e023dd018e8eb09158c6c8991ba1bde4a47cfb08fa7c062aff)
(br 63
(k 7 12 0x3a501494163133dc8d9eeff928c321e7bbfdd24760277080d660a495d62563a4743de37257fcac4050f61901758eb142f18988fa269511f37a86133d21280a2644ca32563a23678bad0930e0a18612d5d89c6c8d98eeb11b37a47092367b946ff92ab48e8c39e91d1d661cf62615982a2ac30acb0e0a30e2b135688a9231330ceb22aff808c33fdd351)
(k 6 8 0x43cff44c488eb42863c3d4b0103ad2af15391b3c5771d080b0dee3ad6218652c6c52bdc2ad0a2148f61c3c399e24390142bad4f05))))))
(br 86
(br 138
(br 127
(k 6 9 0x7d47c0ff4b5198efb2729dc0455a7618f61898a344ca5aad3b80cd4639466190f31c43a8d4a4ec61d25231908fd2d4631c3390ea358852696a33f976ef)
(br 97
(k 5 8 0xa38f92987c6446d2628d4ea92268f851c4cfb47ea226efb2371f549fc22c43a8d6228cfeef)
(k 7 11 0x11b31c4593e2c58e8d0a38d98f1915631d4b1d0ab146a51163e95548ac48d8acc7d5599851c6c9acccfe8777c248d9262cc8b4687f2c58e14e3fcd5560c67f1461fc4dcfec74681fec3294990f2fc9b98e7f55cd4fa29c29d4663c8c9311653c647ba662851f8d9011d43eac48f8fa509fd8f35438a317e28d3f1b2ac3ec8b8c88b46b1d4b13)))
(br 130
(br 117
(k 5 9 0x21e9ca668124af1232f72327885fc94fb5caec3c67a45d1b7da32b11264f84fccd8f01)
(br 97
(k 6 8 0x1290fe77ccc3fc7c8987f3be66f1049d0cfb1271f3fc6c5885caa5265392b2873d23655955565731f404ff0f23e8c8a723e9354849893a593d54c7cfef7)
(k 7 12 0x9356453926691264f6b2f13dc4ce367b8af9fd3d1554f4ff3389893146ac9267f8f93377c244058e27b1f45d2518f1d7b81632546a333b14e5453958c4e361471f176ef84a9426713033ccca354c7e121f67f1532a6131f8d82a69e5a8a984c7e1e8088fca42a6133d14346c9447e67197b9334b563099a1e6f4691743cec2a63e12f3377c2576b9)))
(br 146
(br 123
(k 6 8 0x63a8443d0cb31e3330c3278a1428c3186499d487a19fc8b9174a93344c499f449d0cee28d8e0c72fc4ceb3fd668d)
(k 7 11 0x28cc711f4a6964e58e21c3b93e21cb19aa16667f29663a66ef2525c9fe2e4ff0ca873f9debb16244c61ac6961f4ff10f096384990f1309389a35193be6607584a1d76f12267f87f5f87f8f825287899fd4e30c194fe77c241e3473fc4c9ca8eff1de3fd1330cff1f5883f8a577c24126519d57eff11f849fe875dc6c0ea439fd4e4bcbf47d173fd7631c9cbfe02eb))
(br 142
(k 7 11 0x751573343c7fbac4ae663cdd6f1099bee8644cc37883f8e2fb0e3138d91f44c89a671987ca42a51f9988cca4ff878bf1fcff7584b8c354d54b58d9330eb3d1f442b0de2a711922f1f236fb5c87d9d48cca5fe1f6b93fceb468ff1f71b52aec63c04285525253d4688d28494aa2b53f8a8ad449bc42d69245e7a8d8f85a9fca90ee3fd668d8091730c638c78fcce32f7)
(k 4 8 0x424849d61d48745c955c8eb46c7c235d701)))))
(br 90
(br 70
(k 7 10 0xf18991b7fac51523a95bdc439158e9fe75a54529fe0ee8f11e3bacdd62ccff3bc7fc3c598eef70eeeb3ec047ba2a46cf721f0518e1047d2951f15898f707b9dd231b0918da1f2d7fba43a91721f1da883a61e979484996697166eb80890a8b0112b4bada25e031d0b33a9431dc6324cb380c95eeb9)
(br 119
(k 5 7 0x3fcc30e918e9987fd1d47253eac429eff8a87fb1c4c94a61c3e5b01)
(br 63
(k 7 12 0x17e1dcbf4aeda0ab18d2295ac48d9ee44eba754047f947404f3899135fa57159a9f44ad0f748a3809258484a9d280cad8641c95c7c1467787c05732d1865583ea4c8fa56c34a84ae86935087d9745fd0c63c7c8fa56f75c8bf2565fc545f8ab95bde031d)
(k 6 8 0x94a4cb122a475eea12e42367d5887d4ac2cca13ac75ef250b18d8519f48db0e2a44d157bba448c1f62b136387d1863fc8f3ec75ee758619f61f01))))
(br 82
(br 142
(br 140
(k 6 9 0x63ccc0e28f99a9c22745479fe4158f012be97a2e8f9febb097538b93fd770f26e47d2f4dde64de260e6559d247d16562e4ab31c55ba49b98f1f156828993b98e5453d8ba3e66f7)
(k 7 11 0x9da849b9025cbcc50aac25d4e23cff2ae0246c5cbcc8dc5d77431053dd1e10f8f9f6bb3dd724548ac1482aecf774847ccca331c5dc8482bac82bde02a9095156e98a88b1feeb8082ac4795677809051f4619eccd252029eabe11f01a8c5dee142808a18d973052025cbcd768d))
(br 138
(k 7 11 0x9ea56639f43dc7bafe6e4785fbec8f4b44b91e7d8083e88b2ee773d74aa43dcbba98519ee5dd4d2a4dc8f43d1623d3e11e7dcec28e367dbfe5b192323fe022ee7a146ff14663ac4faef1257b8a311e9522cc75891b5d88f1f4879e69513330a7c8b13322cfb8cb1e2628cc722c5da7c80976872adfe8d)
(k 7 12 0x7b85d963331e6f775c648f91747d7614e54c4d1708f2de9f99c65d61b4a949454c7c23dd6a2c65ee077c5c9994e61cace28f0e2ab1ee49976b987cf487a4a2a447e7a77aed723ac2e4719988f61c3e032d0b909f23df62e48f49bae021d30f1338ca02eb5884951f9dc6c8b92f45df6eb5d93d176958b9514c779c645dc94a297301032c5d2b9e985ee8d)))
(br 70
(br 92
(k 7 12 0x11b31d0f236879d6928971fceb7dca4264fe45d2613e6b13e7f12f7da4dd7010aec851d5160226ea186599d7437a2e22e8f4292f458c849aa437a65179e8632acb314ba7a4e4af723247d0f9e83f97ea127675a7e4a0e64cd432ccde43d142ccde1bc452ceb33b3ae2e10f599bd321fc9f13e5fbadf6bb)
(k 6 8 0x2848aba5014747d82edf73d508bb2864a1f68f0bfa2ac43797e2671d47bdc4f97ebb8c82f8ef2f2fc549464ccfba2994379327da3e02eb))
(br 142
(k 6 9 0x29cbb27c3a5528ca4c928f78c8bb4f823e7aa911f1949bac27d7623f4b3c4bb4643394f3788f8e6a79bcbaa949ae44b8de47851537549bc8f53874aa4b93f807aa95c9bc8f11f549fd26c3)
(k 7 11 0x539765893e4d5262ed353bd0f090fba2a120ff134650e1529312f7daecb12abac0ff333ac8fbdde623e1ec31e275884c7e1e3ac8b9330f03fa04938fc2576465eeb9162929d2439d62cc930fe79a1eb16187f21ea93bc8d94f87c7c1f69f264fe5486128e9977aed732d))))))))
(br 116
(br 94
(br 132
(br 154
(br 128
(k 7 11 0x11329289ab64485a98d0ba7c9c8b87f999eeab2161fc28d1e43d3e463bca4ab2a7a3c9f262525599ea9e25ca33e9dc8593d53d0e6593bc4a99ee24b3b0a9abc8d4621c772264eff065439520fe1ac7f439954215c6b1274b9fc23cc6779534f3e94344c771535313e565425ac9d12c7)
(k 7 12 0xf32c41e34f37aec5d962449fc518a128c8da9576ef12e3f87f5d8bb176b10bb28dfe1dea3ab9d63249c588a9246f14cd273aa8c2c8a63e843a7ccabba784ba3a4fc6c7faec7f93f2744c2ca1a26176b10aa5488f319d69e2ec4bd7695214b10734a92e4cca32ed0e44d33479d63225e479fe6312e3fd86a9137799fd12f721642ca78d87ba16f18e87892ea7093bc52ef779897bc497c6d773d))
(br 130
(k 7 9 0x27cf343c87a9c10f41a95debb06f5d84ec750f8b88710e52a744e89d52aeddf331539382ed4b3d225520e643aee3228d0f13d2754a1427f39aeddf1f07f29c5da1d0225d0f2a6bb1064789f43c8f32a754b0b)
(k 7 12 0x10f0fe77a1f330b50eaa331e7287c7c1532f49cef2a71f3fce61dea32a4fabb0ff77c047f87f4bc404c6a9bfe4e43e324050f1763f91e4485da1c73a7dc6164e43fc044eaed2f1434ee02ff14a408a3146ffb8c2ddf25156508812864e858851d55253c99a871f12e538fe31e3e811121d48554a326f3991746d334042065ef747d862870142dfe1dc7baa44794227ca70b4654b1d)))
(br 127
(br 142
(k 6 11 0x1465d828cc7a7c051653986f10a72ee5285c6c85c3c42d46216a392885acc775383f88d3bc4d86f7)
(br 130
(k 5 7 0x14a47cd29f0439b6a63ed2551aec94855cae3e18f1349e025dbc4809770f)
(k 7 12 0x47c8c9f63eaec28e1f0110f1f6bba28ab202a32ecfb29028ddea3929959d442cd252a7c29c31a1ea651aee360cf392ed011672b7b8539474349c51c2c938bb11b2b949a485a961f25123808c728c539771917693c2de22c4232b129d8614b39929d41a453a964a9f15328e4abb8d8272c38c939929d52b1254654ebb25608d3b8fec3296b589c05ef35)))
(br 97
(k 6 9 0xb129c8e9e30503fc16260fe52d274cceb358ec04465e60ff3992889a3e559e3358088f8469dc893fc4c949e30123655c5e3af7)
(k 7 11 0x9f82895c95ee18e0975999c145a84ba4eb6ad5ef35808f1216f31474ad0f928639d41dd4654a04549e228d1a4b8ebdc2d65a2ac8f0ea25c8f25b1e6b013ec4c8e91d7d895838a8d3e9d23e4f8debb82893c0428c833bd2b4ec161e46444d1f0122623e172510b4654e46487c2ca94b92b1471747c75eea5))))
(br 130
(br 99
(k 7 11 0x1e69312ab111a8ea1218a8d21e84a74d2ff12d5a85aa672722a99c653a0ff59163354692d2b29aa349d62862c6dfe0f396ac4b52669d84a1c4a4b54983796a3a89b2d09514f299527504d29a065a9f6288fc9cc52121dc99afd2b93834ad58a934e843d6b291529d10f379f64ad0f5ab151ab9)
(br 119
(k 7 12 0x2ec4f51e4eccc45cfb2d49eccce627b33479173ecb50a99eccd3b270fe51846a8ca90fe9529666c317616a99c7d724ad86f1079a54a58a86d4ce16133459466d58899a957610e813fc3681b67b274184097679cf666a54ec2409537902c59693a12ab50c52752f334682ed724cc6da2cf44267a92a754b0f)
(br 139
(k 7 10 0x9389513a8b9989d47546a523a5191d938a999b0c11f1d8591523b1fa582753e8ec2e4e2fc8c97e9d14a3688f4ece423c39afcab4e9372754b1d99c244f61212727958458da93276a32e41b67b094f8a91533314654c5499b145f8a34fc2e3b1b054cf6165588b1168324ca34e89313d54c049e9264ec2c5291a4092696b15730f)
(br 149
(k 7 11 0x62ad44a9165aa9423e4e23c8faa66626e55aa4fec307f999762edfe0fe5ac9c54ccc4952a4eaed722663faa586f111d0694fc948b2d5fe1764fc941bd53332d57211d499bc9997657c9f3fd268b2d54a294b11334591f4b91d234fea961c6c12a548952058b2d0674a9524fa743796a8d5c854cf42a4c545a754b0f)
(k 6 10 0xa530cb327cf1424295763153f1b2268fa4e7f9379e9e2084cf54a9f8d9b416b1b7f98646d72456132d2661e659b0e2a0c592a7e368d)))))
(br 98
(br 142
(k 7 9 0x43d4f63aac538c712e3ed8e8d5990123663bed3e9123606746c5e1e0978bacc8b88ba051e2cd1aab7bae43a8a9288b3468754f8f708d24cfac755bfc7b91b12e478f337bde563dc7f944ab9088b46d0f1134788f558ab41bde2ea5)
(br 82
(k 6 9 0x3dc87c847f83eaa455c5def351177d92b2edfe8792b0ab41c5def251ee3ecf78b9de0f73cd52459de7d2366b15)
(k 7 10 0x1723ec2c53a5a3ebfc29cb3899727f83eb1cb921e63bfd572918e2547fb1d6a43cef0fa7fb1d5649c7fb1c4893d495730f59885acc808b32adef13202b91661f55618eab5abfe6a8d115ae90118e8bbee5a18f0113546bdc3ee5a912028b87ba3c7f958f70939ac058e7d8991b202f7236938ef11b43d26c73e8f746d0f46c9410f2b8d92b87859a442450143d267d63cb5feb1)))
(br 90
(br 88
(k 7 10 0x42c89c3c87a36ff4b41f5e261c54968478bf4ec9c84986958ac5c2133549cfa425274e87bc4c8da1eff46855c050949c93a744d6268d8a848bec93c0448a1eff149939019ac265ac710b3fe3626b39406122961e116a52660ca55cd54622de70907d51b0e2aef)
(k 6 10 0xc309d30e2ab31154e9272e47fcd65ac710f6392a3fd019683cd2a5988963c4c59b0e2a46c63c7d0b2269582f91eb32562af70a3778f759c066a8d22a40487a741e68b4ec55dea5))
(br 82
(br 142
(k 7 11 0x1154043fe12752027faec9e83e9d4eef721279a7c0ee5f946a97b8f71ef1b26e80bfca20ff43dee775592f27b0f1724ea7cbf79c842a60225cbb06f79a4c3aa663ccab3eaa5ef2b11b43d4e4cd0f3ed3a27a93bee2a053a05570f46e1625c235531517222c974ec9e0242d1923455d4f859d446a329d22a951562028f1728dcf526161a09339ea0c934eaa5ef17)
(k 6 9 0x2764e85c5d35095a2ef73cd1a9526a23679a4d1a11b174ea7c798f30f7468f343d3b17ac8650ca7d1ee8d9aaa49e8ea0653ea8d625d82669720de64f53384d653aef))
(k 6 10 0x16617efb459528d1194993e46c4d090f763923778ef7da2e11a3ecca8cb1c245163ecae260652fe4e8cb1d173be12b11662fd8e859525593e1f6c717e8b2a51b1d))))))
(br 120
(br 94
(br 128
(br 154
(br 132
(k 7 11 0x10e8523228c87838a33dc873ba741d66b30c879183f9de87a768624e859cc4eb0c63a1d1e6523242d27328f728d8642c93a4685995073490727a750a331d338c87f91a4e6543a849794649d2f438f72c45d9de31a8c4b8a918d465b0c68742e9e42c3f8b377c9cbb9d70f9e94b26691a1e0e7d)
(k 7 13 0x10f12334a8c5595242cbb1ac9ca5254a1675519f69e10e3ea8d0f539295abfc27e660faa35a851c7d0f53bac4e96228d4e358fe13a56542690a31fc518ff593485b549f62a1d4f78e9232b3333de3207147a8cf71fca708b3eac491ada24669aca761ec3))
(k 7 11 0x2c612751fe75875c8cff3be128516a29e5abde571d031d338cd6425656d664e7d8993b4bc48d0f19123a4c9cef8493349c59c8c2323fd665f53266878873fcac3f8a31fe46ef618a887da4c8ca8a32a4cedff15143257273beb24ac4393e264a73fc4d0f758879bc9390f29c7f959330ff0f77d65864b41a54f3112b8e883d4d2b98a64aeca44c92b34ce5ff05))
(br 140
(k 7 9 0x42c79c551d2668da160de3aa3def3508ea8ca72ee5e213352571d7bbfc5662a2ec2557629d5b151ef357f8b142c3aaec4a9595d95b1527a9c8a17b8a1a55773584a1c4754623cef99915147358793328c23e6b0f5889ac6c1fe759aa8c28e6b0f53894aa7150e27f96621d42286b387cd5eec3)
(br 86
(k 7 11 0x42e8b1f162ef0a394bfc3f8a7c2d2e53c4c858f795c7425c919fe2628dfe0ff134ae4e14954cff133fe1621697a5cff77c548592924f598a81feb2a78292941449ee23be53157f88287fd262b2713e31d058fc2c588509fc4cd0b519d62aef84a1c2ec95a9e0a4f51f84bac5388b22a8d3fa0e0a33fc55dec3)
(br 80
(k 7 11 0x8e9453dcc720a8ea8e9e1ef1d24e98c1656ff20aa49599ec24a993329d0b9587ba172b8e88ea1e7993f3d10e3cc9f8594c5490f1fcfb2b8ac4c42d298490942cbb828bb4ae2aef13d54a16778ff14ec31497fc2c61bbe2a2ec438faa30fa9e90f0910e53b0e6b07)
(k 7 11 0x1350a93a90710751c266abb0a93aa3a1073aa8e6b0b0539762ed47079a8a39ff13858839fcbb77c5407f42e5aaccac25679c2e2a42e3a7d898a70ef5da641f65a53c2ecfb078ad25fe2570f0a782c4c1e5299ac1dd629f0b22b4910f85cf479a1f1327a98c1c4d4735d8aca6a39aed0f9ebbe1295)))))
(br 119
(br 130
(k 7 10 0x1569d2ec1471f42c92ccd3a163330a3a1a671f42d5a8709d3998e47cad4054649439cad76ff24e87a1631c49e56b510f44acc2d51256a8e3e05346c3c97c7e66b920e2026b13a80851d0d5a7f9384e901a19fe1e06d80a8cb12a4588892849980ad444942405252c972564ba9d0592a4de0594ea2a7facab666c3)
(br 98
(k 5 7 0x12743ad6033510fa7887cf56b110ab27e366389f5d91b31d62ff)
(k 7 10 0x21c43c442ee2246cbb10ea3948c746c8fa8c47d2346d467d58bfc41d0943ca39490f2133321ea1840ca666a358b0c28d339aa2207543c441d50eb15684250e404d22c4993ea8c28d624a51a1fcc728d0ead7f81fd633302ccd602a30fe4cc7f51c3c1fc519d6521fe224cd550fe43964b358ab587150ff425114e90f3fc9aa1f095890909d84cd60216256c24888564b27d58875404594cb0e2ab5)))
(br 99
(br 98
(k 7 12 0x1949ca62accae0a8d04fac5172d2528895982ab411ab32a487aac46ab6521e695db4459264051f5d2b480cb525589f42cc9691a14d5a8792895a34ad5a88991394aac58a4cfaff0b18092b2b60aeb24a5aa22254750a93aa7c5aa360ab9)
(br 86
(k 7 10 0x49410e7f3de4b11202858859d57242d571d1015c83ac2c18c85c4ea67f43c140b988bde4a0fe8fad43f87f549f452652ff8a88922aa93acb98e8358fe872e60a8d20a9288aa2ca28a32cd1a2ac95fe4950511f3fa5612494fa425d6b1)
(k 7 12 0x21ceb44c8ecc42c4ff251ee1d51d85ae450895a1ceb92899495728d125588ff4044ad017fa267f1ff0bae887a0b312e43e8ff43d123dd73254685fa2695a4c1f4957f88d95a6a85cc44148facd267bc945b61625d1a2571f42d26b90bf5091242cfa1d57222556174eb2bab94cc063ab5)))
(br 149
(br 130
(br 92
(br 84
(k 5 8 0xfead3143ae6643d8a43d1f504ff56a4c879352636b5663e8d0b31d49d09719e1e931fe02c3)
(k 7 11 0x42cae91f4966a8d0594d6664ca742764a234b8aba9aa7666c511d448eb26b0f1d643d2e9324abb468c32964953d9387b87ad53a1bc25d0f46ad58ab303fcce1625a4eccd8a1fd0f0511bcfe62ccc2758b250fe4f58a18a671fca2b5498338fea143c27c6f62c940cf3d4991262ad51a2347f0fe46bdcbb10f378933fc2d3295))
(br 97
(k 6 8 0x274405d61c4af8adaca361e9329c4a66227a9d508a124e75a1eb3276024cc43cde9329c809fd5aa9)
(br 117
(k 7 11 0xfe99ac4bb29c9296229e7a13b2799856a3a92c9d3580a7c2653a58849c8d5aa4b0149892a357653acc5684695b339884cd3a58a2c4e95aa79e850e3b3323b5d80aa44a5625384994f0f59887a9c6f2c552c5)
(k 7 10 0xac83f9767ba0662ad07f2d64e24e3652cb12b25999b14b30c524a94955314487f23532952528f88d5d9ee49ca9808b52cca96282d6371f13a4692962aec94966f743859c944951a4ea84548f72ed664ec044f8a754b14d2ff))))
(br 98
(k 7 11 0x468d23e91b2ed0e235ee41d0f10f59a35d60bb43acc41d0f9296a955ccd43f87f1270f3e91b09592c3dfe2741761f3d1668d75ca48da661fcfa1f5254b5fe2544990e559f44f52ab55cc4416c8899d1e2a4fe2b2f70ad4f9fd0e1cc691f427e367bc943ecb5fe1f4879bc872cc878a980a3c9aa9dd6b1)
(k 7 10 0x4aa3a2a4fb130fe14e3faa61ec3054a34fa58887a22a9618618b346d0f7fca47fa4e759731192889aa447dfe24a9f2a602eb1261bc7f2352a4cd254fae489b0e3aad0b99a9325891a2662a1728d1d65ca663a4d48d45475c7494a6a132ff08f17d1ab98ebdd66b5)))
(br 154
(br 98
(k 6 8 0x2eca71f41ee7d87976b30a721e8dc94d29f107828a71f56241c58c7c4960a4951a58c3d66eb10f1d65da1e8d21e49c46c3d6b05598829bd3eb9)
(k 7 12 0x838b32a6028cbfc9ea3211eb12cc9f80c2450966c310943853cf5257591f5c8aec044496725044ace4aeb23e41d1f4f8999d7012ec5dace4ab920240449c3d66c34688092992bac43d422870f808eb20292c3d66c31fe1874b879334fc2408b334f986b94ec147b861bde1e3cc5cc3c9c9125cc7479a363e06f2749346c3e0e1725d1125ca3602b5))
(k 7 9 0xff46ca43195246c443ea1243d8649d0f216f77f9d6b110f46ad430d3a568ba42d2718685a4ead588b53fc7b8f387b0d1b151013cd0f3fc4f61eeb949251eeff1ef1388892bdc8b21eff2268ca0296bad62c5))))))
(br 117
(k 7 10 0x29caea421ee82a653314a41533218e8790df0511ea52bab19aaa48e8a923cb92569d82882d752101dd72b54ecd51a2432d2ba2741be8eff90c143b8de478f724f217fc753223e7310e53bfc25b1faea328f58acc2a63a274a98288ca2690cb490a5b0511e3b9522bb1911e37a4b2b59c75324cc415fe8fc943ccee37a2c1ae6a1ae3a44e0a8f5288cd7445ab50511f2665656837a44a58ccb562c7)
(br 123
(k 7 12 0x12b45c6f4191e7f973051622754b3509723d4a4cd2155c7411f35898991329d2ac89a3e3a4149791f23e571d5c89a84c9dc8f21e0a1453ba663b2b7facc589054c87fa1c0fb3589a3d4a08f3fe56b3226a51137faae3ac7)
(br 135
(k 7 11 0x25e5292f5ccd45c824d8e59bfc46ae6522ac45926c7529e45498e2ac45a346389d45a966b1308f4598e4a456b1d2211649b1d4a126c72cdfeb108b20c2651754aacff1168987f9dd26c75289f12eb30933b9069d13b83957958a927c1e526c7a7cb57305)
(br 138
(k 7 11 0xb327c9909d43c44b1045a366a4d4b382c4c4c847a65664f9531d12109990cbd3a4789713aa2a2dde10e4190534a753e4741f63e77aac4152e9d04ec16668f54a945493e5989924282a7cef20ab35dbfc4c87d2b5620994d4fab10d24cc16262c505265fe2464986b799fe1f48b89a7482a6b2d2b54a105ac9a452aa41069e4151395a663ac7)
(k 6 8 0x9a89aa44ff96ac49a93a2ac991733596a945c88b2644c9173324d4a0cab9256ff4ec141527d528ff26620d3c3997293cac12659cad237f9dd331d)))))))))))
(br 98
(br 120
(br 117
(br 94
(br 143
(k 7 10 0x10e9b10e90966970912a5360853cacd2e6f1425493a26b013f48abe52f331725998e11b95a8452420e1b633cab4a4a722768748972b34bbb49096648542256732ccf22b294a5414c7b46843d9c99a472b0deb39e9e57607995cf5521fb291a47996695d653aa7)
(br 135
(k 6 10 0xb326c3ca5c9d0d225cf20ba7f548488d27cdd47cab458ce6ba8b056aa497274fec30972a6a28d83891abb14748d0a3d66a27a49214de973c87726a4d652854e8f348d16a7)
(br 127
(k 3 4 0xa92751518707)
(k 7 13 0xc382c9e0214e792748b1173708b61c9e1a30c768ad61c36361e68b29ced899133cc90a364e91733839010795382a55ac393c3429de70714e76a661632b2b482bd5871b0ea2145c953758084dbb52252422e0aa93e55a29c96a2de713af9fc274f32564d54154c560225c3fa6cb3ccc2b52eed12b809e61d49ca45ea1ea792a42fbe55a8b899394b49988725d87150bb9984392e9161c860f2f))))
(br 88
(br 99
(k 6 8 0x8f22647c899e4fa9312d80a0b3308fbf50d4790d47d26b523e276fd1354bd26ff8c87986bb4404586470d44cfe44d2349d1e464968f321d0556c4e5e8b)
(br 84
(k 6 9 0x1e71541422cbb5d10646c8b87cf45a986237351d5053cd4e3cc8f24e49d213fd7c4f54142c3d170d14e2832b47824e56a723e363cc3fd7d16fd)
(k 7 12 0x2035d454f54b4ad20283bb441cfe479fe8fbf441e5a485da2b3194a4465db217ea544590f61894c55353f54e1ff1944c9692133c7ddab3059d053514195aa71b5387f43d1b619390c643a771b76849e924791b49c8f9cdbc9394912679ce4ff5f0ada4a730f45c345260a4f4fd94847cac8791f1b12743e728b869153b4958aa18c930c69b33c7c8786f28a8f95c35f2b5)))
(br 124
(br 97
(k 4 6 0x8f48c4acad82c6cff21b0f)
(br 91
(k 5 8 0x3fd0f43456c4c4bd0f5d8ed2d48b5698c4657687ca456897ab6264361f0521a57e262d61ef3)
(k 7 12 0x10d243253b43b512b329c768fa4152e43d16ad129898ee414fd3b487c36564148fa1d5a4bc87a5e4b2367fd4d420fa569db1344ad47e95a174fd94887a273d3f50d3a91943486c4de60fead2568dc360aa92268da1e3b48dc34ea46d0f828c72a486ad5e6b910f5396616679568f32cc76ab58e1fe8f99c0a6799666921d4e795d88990f82cac43e0aad056cc48ad45398991b92a249aa0a8691b92ae56a8d)))
(br 118
(k 7 12 0x7e88da4e0ab5126a716e2448b53c84284912c8d22dcbb2b4f25c85cad4914791b14e5ccac2e539488811e55a7faf823522a72b4b58fc3489919485fe11a43a5c9091a43a463eb30b32b5fe26cad8082b4f31f86a0ac7)
(br 130
(br 84
(k 6 11 0x43d1b5ac8dd061a7110d3c93a8da66404f33130f459074f56a5d242fd093c34bead11641d2b4b94e25656cbc46e56ff0ba56c3d2613b2b2b487bd44ad0f8dc34fec3)
(k 7 13 0x27413b0f92aec13b2549ad4348f2a714e49576274a745c8443c23c0b2937ac3d6b394092521eb534813b2587aec89a3624e1ea73c84bad492a7492a55730d113186494b549c9d1e14ebb20e1a4b992a75fe0debb13a458f2a72dc53b0c52e0e2d48b1e67216a4ed2c4ed1e4a9387acc89895a55665a8899e55a09b92adc92ab443526b5508b509b3cc944aadc5aa3572c7))
(br 148
(k 7 11 0xba2373d7e8fd61aa489b1c89aba166b52a42a5163fd0743d6a5d9e861ace5a22cb529c87b0c2970f59c953a0758da972b232c72829994e61c85fa810ff43d6a10f24516b729e421fe87a9c485fe4ae1ec31e644e735d0959e49587c95663fd8e8d)
(k 6 10 0x8b49566549013fc9ec3c2561f0d5390f40443c356a29c7f8f387acc1e4ea79aa5862e42e52ab510e4a83aa550d3ccf2a706f49e1a8389d1e63e465fe254799867987acd1b35)))))))
(br 97
(br 75
(br 135
(k 7 11 0x3dd022a4eb350fd5492b27246c4d67290f755c445a90726289a6767086a7b2f49a2c3a829a4c7f2ecad5211a449574359c143a9562573d909ee05d289564e4eb3d1563ac362606f388bb1307f379262ecae0af908ca750a48e723d4549725d978f94d52b1023c8bb231eb1b909493e5290f5275023cce490a1a489153c86f5ca142e6827c976260fa3c974508f26f829391197cccd2f0b3a1cd5eebd)
(k 7 10 0x1f3191524852f3a57b0120a445525e939222afcadf313105549f229ca10ea4d6025f5e9211353a922bd97c1c434fe226bd22682c351f270ee4890d414753e6563f505434f94783aaa4bd2b6a38b528ea93a8bd48c365f1b1191f311998918d8ed444f9898a90a93aa0b0d12256d1580af65ef7))
(br 84
(br 63
(k 7 10 0x779eb110f7869139489b22d7a15a3bd17273dc499170f82cc41631144c7ec3e524351b0fd45c3d7b2307eca4ab3cd6244d2b13a4c55945bbe0a27495a6c3c8ad2ea2d7b1520a22e1e46cf78689b17a86cac50e1f3d2524de2a868f7223339e90f4153d98ab626f9)
(k 7 11 0x4bc90a0a86a22ef3fc3bd2620aef45c9c498244ad948ea41e0a937fc6c979fef7105243073b8bd4167a25212b569fa6782a4c2b4fd4be7a8b879374bc97a1e8b7b9bc4881d5264893a7387887a1421f0d9aa45eea7))
(br 78
(k 7 11 0x1fc2365282adc46a0a34887c1d030d11541d0e43d560f30f9488743e220ff1522a83ccc4ce2b0f82bbc05c8d26782a4c414e6a787889bfc9ac3deeb31ea3f4d248879a1f193bd2b21ef53c90f5984ad727f0ff0f91a0ebd)
(k 7 11 0x49c7c9662cea23f894c5489a42f92cccf0f11e3f87f3b89343c1db2b33a3c3fd5f959560acac4db2b4d8872255a7f7cc6c778671d4f37c95a0cf073bc414ce569e6f950882c342cc8982bbe4e0757ca3c15995ac4914d8f9569fe36445290fe1f4932b513051054a62a4a60eb116288be61e8b22a244b94561a598ed2b50d1e72510e3cd0f45a85f2f7))))
(br 92
(br 118
(br 99
(k 6 11 0x3e4b30b17e92b86a0212b96a5e0a13705989337cc7c256624c4f213f3110e82ace5b0b1114383fe565dacd2a3c8b1a557a2553e10e1b57a9f58c8c47d2b599313e536f7)
(k 7 11 0x12710755c6cf70499fe367bc3412623c7f5587f43cae367bbe4b32227e883829564ac7b926559de1a126439572b7c90744d011333f656952025d5613f656a110e915e92b5992316395c1513083a557a43888c7e0a446273310e82a271b4fa5c7f843cbe1a3fc46dfe8d7c9662468d91b3aa544ae468da1c8dc153ebb))
(br 90
(br 70
(k 7 11 0x20e6706b21dde59a747789521e1b1b13d95897868bb2ac87a5dde6385da1e9d24a9ebdd671120e24d2e3d92b09395c3c4b92b83c6cf74a890a1e8fd8c8392e9d7798e2ec0d2433b8e70f1fe49656f759c1447d210a5cc63e90c15253390f2ed2b415252570d8d82b34595c349592b79c95eef9)
(k 7 12 0x152869df0713a49d0f33acc4a9123e8a931cea0b34a97421f314a912fd338a91529712b078d84a85d77c1c87acd3b0520a43d510eb1b8692105dc7d0f82cc5faf915277a1a43cf75984ac3e0e03fcad2e778f7599f48d9ee7987787a544a9123dd666921a758287ea1b1b3dcf321a7ec3df2ab))
(br 146
(k 7 11 0x20e1270f59c142352a23449a85f2598b324243c1c919e71120e599072cdfe4b6630511a8dbe53ebb136598fa8889f26c4ad26b38281fd3e439e63c88796c8ca891f4165a3cdee0f32744c48bfd26b35885d9e64dbddf2c7)
(br 153
(br 124
(k 5 8 0x1072367d0e3050934461e2adee444832230f11fb0a229f4b9773d23646d2e12a43aa28da7d76fd)
(br 94
(k 7 10 0x43d3d3f50521682b1c404fe4b58f230ff0710b41e5a40490c1e6a07912497393a60a1fcef246871de2eadc8f94187aac4f43e95b4ec167242d07b09fa9f3091f4650f41d2313d4bcf78c90587d6c83a1e89d04de97)
(k 7 13 0x20283a264b4fa405075d93a9f31c91ac441d5225b074fc444ad2e243312429ac1c2e888cb51b41cfa46a5cada0e9d4f89f07d4b53e9710fada0e9d7789d262fd044cad1eab1fa41c5d3f483c44fa9f54896a5d8f05)))
(br 62
(br 167
(k 7 11 0x8f5593e4ec3c11eab54bdc95a469689f46aec59905549052272d4fb1c558959de445670f10f5990bb1a269f829f24acf93bc96a7c7b91196acd1a41411f33c9e0a4d459c161f7512387a6a0e9a3a6b0f82d8c82a2683cb482a0289bdd7a97)
(k 7 10 0x13a9f2acb12367bbe4bd083a5d7a3ddf252d1b43e233d13e44d6240447cef48d2f0b41d7b2d087a3d564f88da5a9f5d89f3e443d26b363827c5d308f2bd23e1564f9271b89d741857b2d4b887a7d3b05))
(k 6 8 0x1773d1ef0d4b44b92d6387bc343acb5530512d59a46b1083c84ce969ee244184ce851e495a3e87a26f74b90d48c4f92f0f1f24bc4d8ebd))))))
(br 122
(br 90
(br 88
(k 6 8 0xacc3445bbcc70faa912943e364043a4a931c3d172308da4c82a2d530722231d1a0ef8d9172108b216c794a232b12b88c3dfa89)
(k 7 14 0xfd909136382cc1c5dacc858ad89b1d1b291d23f53d44889318a92ccc79490d12956a056e20e812250e21e692b683a055618f2921e639de869a4879de63a245998ee946c4443c9499c5910d1de869652e4360e49c11eab2194e4993b0f59ce48392949d66ad4087b88f9384692637cad2187acc339762ac93a4e1e43c33977114e8a0c9d5aef4482568f33a044f4e93688156a4d5305))
(br 83
(br 84
(k 7 9 0x10f15a878eb114a4568ad87c143a6222233382a7c455072ccfa1d4f743e1a4cc3ac6dfab110f98a2a2631ba989f2b50789856a044b9bc4b92c1165f83cd66626643e367f2ec7495a3aa5c3a95a5d9334f8e987a2e46bd)
(k 7 9 0x4161f0d105349d29f256103354161eb31ee4f8e91e61ebd03ca2cb346887acce91d43de1a91408899ee4913148e1ee90e61bd5a795ea5c3dc869e47b90e3fcf2b34688794f1d30f918de1668d7f9e57abb))
(br 69
(br 94
(k 7 10 0x10f22ac71629b162349d29f1d23dd0f5988792f43e4622691a675937ab4f2971061fb19488713f4d221f2374a742769787a2643c87bf64644c3a57723a78378fd40a5d1505f37a6b07101b09fa74c8e66a9)
(k 7 10 0x549673507eaa4ad999132274f5b841d6641d5b4f46ca44f94f5b8875992921d5a1d474a269f54c442669f4489d2256e24c8d21e9d598792255a0974e95b3315b0f133839d20d33388a7d530521e4a62a1d646839664a5053f50f166f7a783aa0b2d1f4948eafd99843a521d29f9dc549dacd8eb1))
(br 153
(br 84
(k 6 11 0x7eac4569fa58ca47495b0510f3dd1e4f93d1ee774baf443d1346d072b51182885a1e83cd474c1423e564fc455627655a468f2229f58874a468aa3c9f08ad643d8df295690574a5d7a7d)
(k 7 11 0x2065282ab4b10ef1129d829051054d51144a5d565892121c90c449ca23055da7c22a87a3556455622ac0fa414c34946a5c58a0a9f56b1c4f97607bce4e987a0489a7c7b8ac98443cee63a56779bcf2ad4b88727d3abd))
(br 62
(br 167
(k 7 12 0x2f51e4f827c6782a6aab4ec3c43e0a17a8f11143d1eab54bdc778a1bbd56226ab21f053dc829ee755490508889d9cc161e7ba0443cf2445357ba356620a74c2d132725496348dd2504f30f286899214d566f75ea5c3de2a11558d053541455bde1e27cab25c94a0ab389b1c27d1a2b4a927d7abb)
(k 6 10 0x4f849c14b15997b0f3dc226893a53e55889a0a2761e7ba05663a41bd0f569e57a971de21f054f8791ee915eaec5687492f0f44d155e885a2687acc7bc5562c7))
(k 5 7 0x2b4b10f27baf459844c54b35889717a9156b1c4d92b48d3e489055697abb))))))
(br 127
(br 99
(br 118
(k 5 8 0x1e64701262254ad59a462ce527cc7c2acad27d123483cc8456bde62167213dd2319)
(k 7 11 0x7eaa49f22a3a65a7eac4ad054c153e2cd1520459a5689c1489be5561fa56c547e95ab35892343c5595a54967054542365b13a79f448d3e244234c29b5b92b50c449f3135589122a919f287568948739dc5450eea7bbe42d90f235892b1f42ed0e3ea5444d2b3ea4c4b56246a4567252522a4e9226f958cce3a45da568d24a3e66295bf6a250d1313546acc89be5eeb5))
(br 93
(br 89
(k 6 10 0x2569312a2451aa71124e882a24fa17b213a5229f0e911274984a29543b65a911e6461e4f91f292bde562542f4f930a7e7687)
(br 145
(k 6 11 0x94a34ed2a42366d1f52d2748d9a9da9f12a09238a9d1a4f83cc85361da9f43be44f8b08e3350e256ac33d3f42767a9aba54e232912844a8f2a727ddabd)
(k 7 11 0x256a70f93be762f450952f995a0c27e3612546cd4ed10e27e43052428ca36bd9889da228d0894fc1453af62a18c3189b9da3453af45a91b53a1df3532a64895a4155220a9f3e894895a4307829f31b9292b10595aa488a0aef12a9090ef95a895c1c4a4878dbe5da93)))
(br 90
(k 7 10 0x12b2a4ef2cc44882cadd219d523a48d599f30f20e3b52210e3fa265643d211054987f55cad5215a87256b12a498922e9778499567f43c5890e75093908934a87d588fd3b50e670811026743ab5f31b226959d254905256ab21d661da46e4b2b2b5f2f7)
(k 7 10 0x9aa0a9f3bc1269187846a45eeb32f43bd563dd667d17a3a53e2f45ec8c3494339ace1e2f44ae024aca1cd61e48acdeea71f28293e3f5627b8f720a8f1eeb30833a8c61067f82a7c27e362267f8790f1fc777baac4ea1626cb3136bd0eeab7bd3cfa13e7f0c6166b12263a646bd2d8f92c4bd39c3c5ebdd4ea9))))
(br 137
(br 72
(k 7 12 0xb3968ea45487acc92a5ac746ca4459667b98e31cad13ea91eeb3968a5c8cb386c448aa5a0e92b5171595966454b38683fa1621cb48b0fa45acc10ba99bc8d969ef1563ac453c8b3dd6631e468393926c63a1e45ab61a564292acab47b4b93e7d1334b93310d8e7b9bc1ef59a7883d64e256a2e2abd08b90a1a5989f15abd2cd2eed)
(br 62
(br 99
(k 7 9 0x2b5628b1622a57a7cbdc0f28d9496226c9f13ead7cc942a62a598a92b487a9e56acc99be4f22ccb113ead45c143a840ab4a98294f2b4748e982c5523588ad06f54c5485a4f235e8ab2c4b325226279acab51b2d)
(br 84
(k 7 9 0x10f3dc829f288a5c1760a7ca227f14e1ee87cad1e27af91d288cacfe27a5d3a41fe5679c4516b11158da5a25e22236446667f43c46e8e88a5e0a46df29f0f73f81ee567c92d1e46d3e1d43fab4919f29f4589f24e8aa7a5d3a485ab52ebd)
(k 7 11 0x2ac2ae0a9f22282acc4090758894c3c43d628b9090f222f75990f08f3385b656b13f824cfe47a1eb145c6c28af392bddf2b5082c3d562d4ab908891db1b10f53d33829daad4f887ca47bc4487c14ed5981d6eaa4924459563dd67393a4378b3879315250b28a87acd5a795e8ad15a4fa1e8b2721e55a38a2a27cad76c6c878ab9c899cf51556bddf297)))
(br 77
(k 7 12 0x1414f85e92688cac3fa7d4ea902a5267f958670ed9595a7f7cad45393d27ab12f51605d45ac48d5a845ca50512345af53b0f1592a5622a57a98892bcd2b27aa97cbdc2b6a625eed0eda7bdc29d1a29d7b0f958f711a5ec3d16972227c8f93096e20479568234f23e502ad15a50af51615af90db0521a6921a752356ac7)
(br 99
(k 6 10 0x414f92848d22445acc4951a868599be5a1f32f27c4a93f4f45ac45588b5088b4faf47c962448f31132b4692b86ad44b53e3796a0f72fd3c4bcbc88a72446327ca7d16ad)
(k 7 10 0x4f97a7c9fc2c4ad3fa4e243073e6668b17a7c966f7088a7c9593e56be44faf6661f23cab516096a253eab2cc2cd121294c68abd3cab5da9712e8d9ee1db0190a1a22c76bdd6622cf7112469da672663b48f8d9ef2b11a86bcc9987f47e367b91b3dd4246cf744ab5f2b5)))))
(br 77
(br 99
(k 6 9 0xf94142d6c6404b1c16a71f0e9b19263e535a1c3c43d6b0b03a4eafd949f243d1a1d28b5ec8c0ad3cc043cc163e47d0d7b8226c62b4f31f3de16ed)
(br 93
(k 7 11 0x930f24590222e0a1e5db212169088fa1f055aaa423490c14484873cbb65e4d43c9530587c342045b4856e43890cbc909fb1f378fe2345751b2187be411292a54873a66a484877c91f43e0a10f1b48dda9f0d23b5422168dbb5222b4459755242d0f0ea29cda3eaa5d2bd)
(k 7 12 0x7c97a2ac50af44594ea90fd435f2225dab5958a95688d12aed2f5223a53f1b0a79a92114f0d828ab29df229c8b14ee95e89a963829f24f8e95e9f43a57aa720a3a57a8b54824d5245c1490be56b0f0ed9090525e95bb61a1570f7c90d3e56a0ba56c1552f7)))
(br 118
(k 4 6 0x5691f85b1c85897a429780af446c793dd2f0d)
(k 7 12 0xa27990eb32b4b721a5bad44845995aef7eca47ea1a568fd4356a14445a1cf3598f31e6b34f8e931d214356f1121a08ac4516c7568f722c3cc8788c9566167351ef0d5aa343bdfa868a9434ef27c86b1c7ea1a8b91846a2c9327c77ca445a1c56845a7e56f38a8c73dd4f25b2510e43d2b79a2d66b122a3dd2e5987ba5b011664f95b153e88a96648646fd12b2b435c662b0143516bd)))))))))
(br 117
(br 124
(br 84
(br 123
(br 97
(k 5 7 0x22e8dc344ddff191192b44acf54e1665ea2f3d2e52f1f)
(k 7 12 0x25c829e68f1063a87ecae0a6f23e232f347ccc4dcde2a2f347a2c478de0e30d41c5c8aa429c89b0759aa0a7dae93516a8b89baecc445a2f39868574ea47de7317eac456a322b62a2c289899b1cff80a568c9847fa32778e93b233372563491552d043f91f474de20c6952ce45748f1fd020ef0f37953575ff3186a640de7fa654e544a1c8437ce53d0be3f83fc34b937d0536435162429eae429c352ebd))
(br 141
(k 7 9 0x24c82a3c45d272f0b131890a5c8b61858a0b0d498a523c58a9c2c60a8ba4c970f0bd4d92e4752629c971fc47e1a8ea4e261270f1fe0a13654ce645a9d62750771fd364b89b1030528226d03134c98645c1fd331310f9ac1526ad)
(br 69
(k 7 12 0x2464dcf389913af9fc2c50604e6a30d9bdbc99d7de68f08f294fa11e5d266ada8e6f2a2a2a043790147a944dcea0ca7779a4e3a25c6f1fd7a2055b2f25617b2b9792b9091d2f6264c52f4e67a44d3d94898d1c89a7a5392b4f5275715b8296289ce61b0f)
(br 60
(k 7 13 0x1052c4a52642628182a2a61ab44ba0a26463a5deabd1f67f88123e2e51489a2f393a88f94a5e902fb103171f6ff5d89cb0d178795b3d11714e8b9c4ad16b5fc7798a66a22c50127b611f61bc9723e2f510ad3489752d062a3cd131262c5e65ea9c26ceab53ec98a56506469908f7995187c5e8a44c4cc7c43e568fd04fb11f4088f378694991f1bd4b179cc349192b7fa2e23cff8c921262611868bcf63efd)
(br 168
(br 33
(k 6 9 0x414b1419051ed4e2b4fe9905d8f9fe3fa6c7f9214f63e2641de3a9e9bc3bad65e93037c5d4a0831d4c84bcde8ba9486a660a4cca72d44ca0b0106f52932f32e891bcd628f)
(k 7 11 0x2641fe8fa1a99378eeb318e1de2e5a8a9a645dc5cde9b23e7f81c652485ff1d22682c342ec38a0c758bcf4de03b9763b2f63a4c10656a64bd11d63a4e5e25e93878bd12f63c750d17b3d8fa5c588f32c4c23cc832c4938b85d2c56a13c9511749c1423eb330c75328f))
(k 5 8 0x8326c87a3e9321e77099598994d9050ff3bc7482c3487a673d499bc15c938789ec8452a563e97))))))
(br 90
(br 88
(k 7 13 0x24c2373986a3c47de648c97c551f80d844788d4993911a3ec56267da243791f4390f3fc20a73208aa3e9bc7fa1d2622c7fa1c8fa1e735393920a8aa3426273a8a7230c73a2c3498bf4a2a72ed47cac8f92b8da1e515313090f25697c04f32c27e99e2a47c6743c878ce7698c97a1e8b9ca6c404a29338abcd1e08b31d1b1597846d14a4aa298c361ef5)
(br 80
(k 7 10 0x11b23a23e4af704bc6e1a3dd1b1ee8dda63a2662a15b054748dc36724522a4bcff8e9f61bcc323695a4e1a1bc9730c938fd8c1271fb188ea568f8d88e9e68f30def3708fa6c45cae027988f9ff2b1ee8fbcdfa3f431917017684098f1f3fd5a87)
(br 64
(br 86
(k 5 5 0x1165f1764e49e870f245a9c429163fcce22c8fd449e93)
(k 7 13 0x1610ce7b8bba8cac15473a888f8d827cbd1623c777b87721c1de1e0be7921e975b22745254328ff43cee10f4b2ee56f786969515514e49c88f959d48fa5e89c048ba1abb76a6446a0a2274511f869db393f4f2458738d849917130f59cc161e28a852edeea70f747895c5c95a731340445c765e28b0128af512b7b92b0d878b92347bc748da72ed2570d3f63e97))
(br 76
(br 128
(k 6 10 0x2728705b4798e598ee2cc48d2b47e1a872ad448788f89887a3b451db3911f1597a2c7aa8a3fd5a45489ce41de1f312274586913769e447898a568fc351d3788f5b92525f15475fef7)
(k 7 11 0x1153b43fe3e1e68f89c74a2a3a1ff4512e47c76570d24a7a91b10af71e43c91341451656f737895bddfe6186d04398b3378933dcee1da8690d95d4c3fdee7721a76876bdcee21b231bc7bbfc7ba26ed4d984ea3fd0f47c7b89587c357625d0d23ec73fd5b31))
(k 6 10 0x3f4ad12e5b8639fe6911e44d8e7f9d52643cb0a372b3fd1a3dd1b1ef0f23a56d448fbf4a33108998d053cc92a35362352e6112e0f780a6c878f780a5d1a10da891f7ecc4a8c0526b9)))))
(br 126
(k 7 10 0x46c95d7e1a7f18686882b0e5628479a943ce32b163a3c4edda86a4a4a490c65251da9294f231da53cad76ff10d59854656b30f28ca950217a529e461bdd1b509213dc8d8c3909ef2b5c8294ca4cca78ca04909eea10f345d4ab95d8790c2a108f5294b91927171215289358bb58f1f)
(br 138
(br 99
(k 7 11 0xb323a5d9e6a52b480846bdd6626c79adc8e91a4bd1626f1d7baccc2990e21768d294bd928a55688b46cf79c86f23a9928a8ea350a3cc458f74491f4bd36bd30a845147d3d5063dc8b8088f2332f7995ab1)
(k 7 12 0x8691eb32b44056e5688795b134ac87c351f4057a0c30f47c808c32f59a640f2bd294a661836a4cc33285d2949921e46e3ebd398c347a8450a1e4be5223e7923ef709ec7cf27ba861a49452bec5e83cbecc6a10b354d3b505ee4ec21d668d2f492a82ad3ca65febb))
(br 144
(br 93
(k 6 8 0x45d0f3fc7fd8c4665e8f8b9878b354dfef71ee1198bd1502495fe45c8ba95726d11f8b9f69290f3fe7a494f55e837c5c52bfdda79)
(k 7 11 0x17aa12642ccce4588b4c94221f3d3b49e9eabd3cca414f013f92b4648e9db019793d3b63e4f48b9334587a044aebe97a3e2648d2dca523ebd87c6c38a2e1757a22f3d21e80af50ab907d3b4bd9c8993b60226449ac47fa34265662029358bb44daf44c87ba656650c750ac7))
(k 6 9 0x710bd3ccc5010f7538c756a043b48fc34f24065e116b3898ed49498c3486c05ee9911343e7a30c991d47ba361a18ef78ea848b9da284652b61ab1))))))
(br 128
(br 84
(br 88
(k 6 9 0x2a69b24c8f13621e9306995a3c9b8689b23dfa790a99cd4e4d93541454cdf0d119a0bf51ef72a63f4de204fe0c72b3f51e26c57d1e87cae1a8b)
(br 123
(k 7 13 0x753cc7f90d485031d1354b90d45c1447c34aa29ccae1a31c7fcac4ec849d9319393995c360a51c49e3e0fe8fc3497b1ea290a0495a5e6f15197a4eff8ea644ae7230d338e88f3ecc31f66f9a887a3e9721e772564c85d12e0a8f12b47e1a7e9be82a50879dc43d024e9ff2b5392f14f2b4d48f90f95d053643c2e9fc43e1a6f458979161752f95aa6730eec32825c9534094d2ebd)
(br 130
(k 7 10 0x9b25c86a4c49a668f1334b90f4cd264cd1e5d17a4791d2f5fe4bd33639210ef278692724e2d49997b1c4865e266762664eff21d444853224243e72931274ae721fe4299868c73fcc3569e43f8de4791d0debd9483fc9cabc3e1a8b0d2408bd20443d2e47a94e224d5a22c7f1f647916a50fe7da4c4b8fec32e94925e43c7faac841fe261268f93a1e4ed274adff5d05f23c7793953232c797d45329d)
(k 7 12 0xbd23230e1ea2a744d52b3fc5a932c7a8861cae8b1d14a4c97b150ff4c845cd57a2844ca748b94c842a686995165aa5221a6393a459f65d8e8f352894a7447c87a2c52a76830d11e8687f639f71d4c8a712e3fa74174be3f95337a2d7b131e66181d67290c3490bf47eb0e521d4f30eb4152843e5691a3e43d1f8992194c353279))))
(br 99
(br 76
(br 144
(k 6 7 0x76c8c99a575f2a63b52595a46ff28e3b6531f1054e905969055e830d9c5996e778e82ccab194b4b39625b9e5db2f)
(br 138
(k 5 8 0x10508cd06ba86a3c969134e9ee8e8872c6471f2822a70593a46ff031ab49b4ad7b2f)
(k 7 11 0x4bd1343489c7499c1457d1f999252671d7b9053b499a26978bb7bc7444d0593c36a2b5079769133de3a3b495a3f411ef1d8691f12ba0c348983b91e41985ef1d4ed14828a49e5da2bf2b25282c9c7b9413b4f31f86ce44151393858832a3c5f82c9ebe2e47754c58a0b2748dfe464bd119a9a4e1ef1d3bd265e4bc21c971fd5b1309da0a3a52831906b97fbdc18cbd48ac403b52d268294881769e63f2d)))
(br 88
(k 6 10 0x1e4a115a056a1e3efb3b56691079284fe1bca11139ca2aad97a2c7e8fa4596a76a3c93847c9ebe242525ea8ccb4ed978b5232ed7f894ad4ac92f2abb63e93)
(br 92
(k 6 10 0x8fa5e9092d276272912d5a9254ec148fbb42760a76adc495264b849bfd2f909254e8f37ea942752e242ff4bd1f3b536bd)
(k 7 12 0x25b294765e76ad47b9134865276adc1258fa5f5921a14d5b41242ed438ff27221d5b1f23ebe4741e65f2579a941a539528fb4e55abd09d8291d2569cc156a12997a423cdef1d0f22732b5a87f2053b055b90d116ad3f54a3f426cad8a9fa6907dc85fb2920a3389b21dee22b2f45ce57aa1))))
(br 94
(br 78
(k 7 10 0xfb30c7b90e6918729256435152572525648d374934890bf652a107f83949958b747d0710e3fcac91aa62cdfe879de5a25e879dc47cff43a272ba89054a51f20eff0d63b9067f0fe5b9fe52c439776182a5220f55accbe42991ee21e99598979dc7b5b8c312990a6b1f24254e5a9acbd2e0d6b730cfeb9)
(k 7 11 0x434ff4a44b44e682a99fef742a643f61a9487bc7d2f25a4b6a6166f786a15322267bcb496a6a1332d42c848f9eefd5ca5c978a0ce52d8988b04bcbd6658cb6521277b89b589fc4d843b0ced9589759c7c22d62257417bc3e1a4a42cc87a89ee2c4f721e5a997f86b0993b536b11214b44ae5b414b925257414dbdd7291))
(br 89
(br 72
(k 7 11 0x2436f13a5cbdc871ee9713a5c89d2e66a23a993b6425f0e611a76ae43cca4949da3dc7986a652e0cefd4b4730e70d43c7c1ef0da0877434b99a8929e4b194c3c4c8b7204993c90e3f52d3b487a2af51da7ec656229286d044cc75357ba3ca8a5a8a84790f2d5884ae1b41099a4c75357b9354752912f8ea64266a2a3bb642ff)
(br 92
(k 6 9 0x1dc21e6f3ca4c990378b639cad1e21af73bad448482886d05330f20a48532ff3b84ae1b4112d2975d95c145a87961cd51e9d2524a51a768a0cb44b51a40ad42ea760a27482cb43de570d4853297)
(br 76
(br 78
(k 6 10 0x11f39a5c414e6a71fe4a61e772ba8f0294f341969418a835d44abc4c8f9fe5165ef78e90f25b2f82d24474be29c398f28f959273fc7ba0b0f3bc34978a71ddff21)
(k 7 10 0x434968f786a144b692908879595163f41869e40ed43cb4475027fbdd0a20496d2496c8495a761be1e15b418fc34f2bb0e643c4e51f769bd0224a877f95d1da814792911f768f78ea043de3a76a3e921ef1f11f43ab43fd0e23aac9da4147cac878f77f9de1ab5))
(k 0 0 0x0))))
(br 134
(br 69
(k 6 10 0x3dcb11052c64e1631544c4c95a58c9cff6f24e8992b15a58c9cff5f029cb5abca4a0a66267b93913a4c56a998285694195ce5630f)
(br 59
(k 6 10 0x2652716a7ba3c14f2913b3cbb6427b8b920a4164a994e87909393c1430d32f75abfc7b8b5828275292b4b5a59e42d656f70935ac15330f)
(br 149
(k 7 11 0x992947b8a53ca9c30ced9c9fab910e12eb91fe997b93924259dff253b490a9cf2bb1da29cad4396249447a82990fe299fa90a9c9cbb4f21625cd041732da0a643cca6a77ba4443c6f5b83de3e994390f1ef1f4b8399e487538b11e4f7173451059cbb51eb50875a9861c4834c8ff2530f099399fd4e9d)
(k 6 8 0xbb25c5d8c34b9943fab489a4e11f277fd4c5893a23eb927421e3ebb4d8870f21332d1e5224e9fd5a63))))
(k 5 7 0x2849492f43d3a9912287a9c0f28137a1e27532a504165f534092d3f652b1))))))
(br 118
(br 92
(k 7 10 0x8baec232bb7fb1c5e83dd03398b87bc644a97a3dd671f958794c44994a20d63196390545ca55dbf444e521fec712a928814cace3245c58c1c46562465ef0d9c88ca529520e94af458c5dfa9112e4e61a12f512ec914a90d4158e4b53925e89d4489a456623efd13982c5cc723e89acc46c95bdd329cc3662b5)
(k 7 11 0x25c58dfebb1771743447cff528fb3f50d2a6ff488ff5dc84436720a53cc35059588fbf421637133fc18e8d195321fd1f9cc35220877fa76fd1ff2123e4784ed0b2d2a69dc85feb3153408a9a76fd47c5c186459668f9cc34216423ec43926ff489312948b9f6919c91f1124a91f4991f2b0694aa0cad7eb1e32b1))
(br 122
(br 92
(k 7 10 0x20a2a62618e54becc3869fc2d6261bcb530e1a544fd8ba3c16ac72a448af62613b514b62f2f28243c7eb1c7eaa5022267ba048d265221fa48b1d6319133162fb0b12f61a82b0c16e915ea64fe22e2a49d82a0c46917588b34c83fc1d7a91979052f42829aa5d7ac345c2756613b417ba661f21)
(br 88
(k 7 11 0x10d11f1708d59a1a5ec5429cfb86a2efd047bcd0222e1ab50858988d8a8b586893c3479c5dfac727a1fca75ea1a1fc8ba3dfaa90fd4086f29cfd21e8b868814bc869fa8f59891116ad3f58e099959e68f43c4cd1747bf55319082a1a7f4188363841d7a51d41869fa41c29e8f0d102fdaf9fc969294698e31d7b2f488bd14717b414cc345e849a9e3686aa61f21)
(k 7 12 0x2944c93a56856d463b13030d034914b518ea6af70ad436724366224c40a3a86ce4ada8c1409d61c142448b278f2bd09e7b8f21f49d82a64fe2643deba4ea944cc74264fa4e846c9d38a4c4b8de63a944ea663b0504e98f0541af65e23693117232c39aa0a810778da94538c31871b9caf428e8b1e4a1a8ef786897dbd454e9478da661f21)))
(br 88
(br 140
(k 7 11 0xc329d211ee7d8871bc8f6192b5389ba768f45c34a0a764ee3e23c8729dfeb313b8f9722eaaeaaaa8c8c9da955947c5c7f93b3dcff379393cc24652a0d172b0be1a54a799231747aa41be827d82e5594195b79a3e2ec7)
(k 6 11 0x638a5c7e2e152ff13d5ac7e5616a9103fc1ca9a2e9b48cb44ad8e5a9364acfb45cb32f5227925641d2bafa2e1b290de3f8459fd0623e894ad8e12b86941839fc94c7c9490da0bfd2321))
(br 92
(k 7 11 0x61a2e244f325679c5e96791865a98e2d61a23cff47d66245518ba542ddf6285872110d31d177988bc7e42a50a914a49b1c45e565493963976818c92b98895976409fc24e8e61bfe430508bc7d221867da45171231fa592b8287fa3e95416622748fa5c7fa3e8324a618818f8a998cc37f89b37a4642bd)
(k 7 11 0x11d0bb7fc1452c348288f52c5c1febb22d4b2123a1417fa4e0a48447c154ac708ba3cff828f74158611f051fe4792223e82f75281165dc1cfe29c95b0dfe9307f7d94e4591d61a041e5065d87fbdd22bd23e7fa9642a9)))))))
(br 99
(br 124
(br 126
(br 127
(k 6 9 0x12543c1d29fa18a9ad4a9bb47693147d6b292432549c6c27c87544879e662484e921e8323077558bb439422ec29577214d87d4953f3b)
(k 7 13 0x829ee485d21da9f1e4e946ca9a471f20a7b849ad5d30f98a6c3de6e1eea19294347c21d271b04d9d4f33c87795cbb47d0f239894145c1772343e822ed1b76a2f190ab30a322ad025888b10e615086f3cc9487a36ef04e50e79598ed39c7e76a52768794f3bc9f2530f1da5ac7ec616a9b8b5163199dc5ea245d374c4529373b7b8bb1da9f16a8ba4e36b9))
(br 138
(br 122
(k 7 12 0x2b6662b46113e528aaa7d7b21445161bca543cff25ef30ad2f5162356b131564dd3efba885b94a4f98497a669bc46368904f9265297b518991d1f5d2a908ba7a2e8da763ec89a2c49c6e6e11a5295a8b97879a1e8d2b666b1)
(br 127
(k 6 8 0x44c92cec2256a7d9134ec9d8bd9795533511622b49b0719da7e2647526132bb2462c54189ab50f1b11349676f7)
(br 137
(k 7 12 0x9358942f31422f53301045d657a9f16a348aa142699a845ac4a111f7d91637942852d6b2ad11d5a8bd2dcc224d52184b517a8b5089f40449a1c1753e8095a7f4ca6c1126b0a140465a7a32449bd1626e8b1192b5162b50eb13685ea2552a50ad21e4fc851227c892b56227cad23e4f89ba7d5ab18d90f21e7995ab129e2ae6b011524cd05ee7d)
(k 6 9 0x246399e6a111926ead45ac447d7a869234f859c361e3ed0d465e66114186a32a91161ec7353d323ed1223c7b9f48954874c8d371d))))
(br 144
(br 142
(k 7 11 0x45a6c24cff558999267d4f9134da2446d2f4c5fe4045bc4d369908d15c3d226f74cae45c8f71ef014da84919014ca6614b33155f63d5133eea227d170fefb264259365593e7d8d9137baa4449422e51a21e8dbd4ff44d26085445ea7fa25564043fc4d360938d9eeb926d32b5)
(br 118
(k 5 7 0x5b9767909980ad48c97647d2380a944f8bb27e2e27e36f50791271b5da02ff)
(k 7 10 0x4193eff10a9c89f74c4c8991b7fc9492a025cc1458952404f2b1849c3ca3a7e36f5132405624054a4056313f1b3dc4dc15521264dc050f5adb43d6724f8f587850def253d57644c7ac3c47d36bb5a84157687a948ba1e4150f5aae41961e4fc4c1e5f65a94792bfeba8d2267f9564f8ff3dd1b44d363fc4cd76a53c89d84fd3e66a52e60a2ac5da942247d20e2e7d8970fa9f99aa5eabd)))
(br 123
(k 7 11 0x99284ad43c4c3b686236269b0ab14f92a024d55a878987d2848ea6299176877f83b4c22d8771e68759976995c83fd330d24a20287cc4b986a1443e62bb282989314068a476a220287c351d30c4d36b526226ca523e2ae267d9a81bd4a8f26c899fe3fe62998689b27299af44d86f47a944ce3220c8f26cb3a89139ca663aa9)
(br 135
(br 90
(k 6 10 0x938690d97a0a19419d274189846c4dd29b2268e8b125e7986bfca8a1a25c74a6d1a22674abb1b22674d4526b9111998888938ed465e414b111ae998882a4c80a22ab1d28d0ab8991b82a0672f5)
(k 7 14 0x2cc21b412f62674a6c408f2475d2f50e9988e9338b1093998cee9a290543482886c4e729a90d988a5126ffb1d743e8992949b86d1498a72f53c874a6c99c4cf52263d62e99d1414a7aa629727c9b298f5318a09f447936998989949d763647425c835ebd4529721d2b923a569d225c8f5ebd6666f112479265c8e94d8e94bd3b4cdeb170ad89882a94ff13713869138ea66a2a9))
(br 90
(k 7 10 0x4482c672893e8222978fa1d5b1325e439d28e83fcbcb6925436722a4a156c7e269b11f3bd2625e77a4e3a0fe991d2930938fa1d76b926622649c751e44cb724cad9791177bd42a536499138e8a92ac9b21d5a2649b0f274a4c264c649a1d76ff)
(k 7 11 0x1d29b029c7d2f56856ac4fa15a86d04a14dc4c74bd444c55bfdf607daea722f47d4f95b13828a52e43ed3e56c4e1a2f47d1334fc5c51d37227394cd3efb7a8a8c148b9117d89399ba49987f7dc4e3aa9)))))))
(br 116
(br 138
(br 122
(k 6 8 0x15671126379665ba442dd221669146c7406534a2cb54e8fb22e7daccab2d51b1112b3cc96a7d293e848dc448d251ab1)
(k 7 12 0x1ee79a024c8b32d60a20a415264f9b4959e68d5889f23af73cc54c142a5330108b8088b1169f7d845d3c29f699689310ebb2b828f3157357bac4fb130599215bbed114c9351e694a6a10ef393cb4898f79b9f562256a7c448c8b793becf74683cdf69f2dc59a344e91b3dd524b4f75b832cb4f759a663a91016e998ec4dee23a99809131844caa60a9b))
(br 89
(br 123
(k 6 9 0xa7c3cfb4ac97843cbe2223e2e4761eb922e2ae1ef515d4e50e87888c95352829aa232d1331d47c4c8c8b52661e898ab2d455bb4768a0c852d8ea6656ff)
(k 7 11 0x88ae4ed47425a998e89176c042edf62048d89bd44c8994e883252914689912b4cd8c4ca763a214551234ed329176bfc469294465a28e51e9e9924aa7a4e3a2744ec742653a96c045a8932653b055c8831bc9d9dc4e90cbb12d12b27a7532105959dd6a37a4dfe17649a2c8891ab514349ab7177ac3c0829552a877f894a048ba1eb17a83cca445cfb40c144ad2aed2c572fd))
(br 145
(k 7 12 0x3bc21c464ed31a7c9b5dbfc4d4ed4752213e5dcb51d5c9352f4ed0b926d7a1765ba444eae417e9e9b4cc76024a44fcd4bd474ed0998e8fb5e810d229f76aedff2117a2e4ff4e894a22911325ea6c26cea4c97ab91362f576ff968912a49d3fe3b0f0bb2745e8988d2bd76a7dfe3b4a90618eadc9095398931308459dabb40952bd4d88bbb41b53eb11f67684792e438baf572fd)
(br 152
(br 126
(k 7 10 0xb708192aacb510f7a88327c2d636937fac49491ba09febd17a5b8449f5565c83a9f5531d2c6a9824e9e7d22c49ad65705027661b1963a9a6c49936b98f8832569312195a6c95a7dfe2a69f16a3c8a24ba4e36ed)
(br 123
(k 6 8 0x1622c66a7d1ea13689ad66a8d202233133fd6245c8baa6232d16e3fd561fe58cbe9954c74176992869b2adfeed)
(k 7 12 0x4cc5aa4d1313224dda49458bb5222655224c49cac49aed6aff08b9331d1134d9354b552bd136ed80846d331d2a689af424e36ed7fc84226ff908ff04c97ab926e03411224cd53119692116e9115b7faa63a2acb926c26ea20fb2b26e5aa911a58e5ab58281e699aa60b2d12d5aa342dd221273354c7411f3354af5eb0f)))
(k 7 12 0x1417e8b748c742a29f8d9177e941061a0c761ef511d8785a9526324e36474aea4f292361529395d05faff05ea6a76c05051da828bd20652fd5c90143c55926fd8e8299271b1718ea0a1334eaf6830f7a87aa4efb1728e905127117ac6c14195a67055ca3a4144cd7b41445eb0f23a80855a34757a92f07d2e53a3d42653a8e8fb4724d530f82c4ed297)))))
(br 128
(br 138
(br 76
(k 7 11 0x3fc4c5ea1c4bd7b0520a49c7f8990c3e8fe0faa9828ff2456249cff1550f2d0ad3093624282a964e0f330c163a1c482a9e294ca8c891569bc7f89a2c7f83dc9cff828459c47f1262d8c67d8991124ca515b1315aff43a74829e625ef38e9fe12b3fc7498d0626f7)
(br 88
(k 6 9 0x24243ccd170bd2a666f53fc14a48c4e728c891294f554cb44882a4fb1347bdc1a5199394f1052f69f3910b190918cab62652448c65ea8b)
(k 7 10 0x13643af44e889af5163edfe2f50e6923217a614392121d16a510e56a3a3dc7bbccaca222b632875287a93af312797ccc23c8ca7c464de8b35c4c284d249cf523313a088cc9c45c4eb28708b1bcfb2334189bdd7a910f32ae267ba2226c4da7c175369382879c4c3cd1ef706f4794f26cfb055284ccf3479367fc144d8fa464f51f51e1f4ff1308f89bdd7aa9)))
(br 123
(br 82
(k 7 12 0x96a644e8f2b910d12fb78875ca768a908b97e9844ae1a54c95aa69913279969252644ca464211e8ea832b7e9cc25e875c8bd489214c9172e41e65a90a656625b2f79aec2f52225e87266f524286cc4e622f313d56611e98c5de62acbd0bda9cb4479170d0f248cd62739099559134d843d19474f5399bd1ea9)
(k 7 10 0x8b9729b069568daa12a450aac2e5424e52223d52b125a86a3a3b90d475134d913227533cd5a3fc5496a4ade699c75113da644887d5588f15a96a456247d2f2825acac4b6573123e97c744651f1325a898a8c352d12da0a8ea9c143d8ef1d95bfd32b3))
(br 126
(k 7 11 0xf522eb93b42ae1e8f86f23e938ba9452830a944e6469d08fce527529e42f4ed918ed2d62214a792762f4b5ca1c5c9ea48e3a7690b4c45cc8d7a1db0b45c10eb92a69e77c8d4b212560da9f9186f22e795990b0f223e2e43d16b37a84664e9ca1c93a4c479cc4664e9ca2c938879df274590f23e87ce4879df27499e445d1e49aa54ab1)
(br 144
(br 145
(k 7 10 0xbd1313feae1367fa1a5e991329487fa26992a43e96532ae57b2d1525c88ba754a4b5621728ca4421aa49d5ecd45e957116298fe2e49b97975331d2723c8a52cc4dad47f936529e53226422e4e9129562ed)
(br 152
(k 7 9 0x3b48e94a5897ab90529f60a1057a13e7d4b562a908b12245acd6249426e4b2d4354a2944e54ab1769e482882cac76a0a9b2a92b44d1620a76cad5307d95936b921e859de5a153968accae1b0507d20e5642cff3b85f4dbb4f299)
(k 7 11 0x55c7425e9997573051ea2b25b8de408bb335caf485bb41da872f5220711f66705549591264b667050ef939fe9cbb4f2a52264e52fa591d414979057fa64132b982ad4ed95895a5f1d09d205730524aa5127829ea3fe5ab13b6d2b3)))
(br 88
(k 6 9 0xad1b4a5132b30ae8b3869e44362659a2d233915d5994a576c6a911636a1a91ad44897253c48ab4f52f845a44b9918932448b09156a5699598459e44f91e49aa54b2d)
(br 130
(k 6 9 0x1312cc89a66a514ab91723fc4cae5660fb392729952a7416698a4d72b527223c9b27c9336849ae444666f528e49a5f134b84e572932656614f4ccb44b49d49a664cc9389ce54aa9)
(k 7 11 0x166ff3d49493248d7ab90994e94554a944965217d273fd324952d0ab9ccd54a167290b37fa6448e5a4e61a9aa965e7912d0f30d3a95648c4893a428614589126ca53cc353214aab9a92d24659ce6521169d1324cd525ccb57b13)))))))
(br 122
(br 92
(k 7 9 0xa89631b3f50f25e26dee58c6482a5224c4156a8d14f7da66bd908fd4bc7eca505ada5c54a5a504819c8f72c5fa3f6223ec5e93982cce42a50b5888ed4b52f445397b894a0511252b17e837c5c295767bbec408770ba9746ad642b3)
(br 88
(br 138
(k 6 9 0x5e9fa8913e27d7aa9046984a913b7da6685ac822e1a8515a91a0c64549495691b1116a5687d1fa86a142247d79ad5262d45aa4c7d5487d0ce37a34bd1165eab52329)
(k 7 11 0x1531b43cfd10a549fb1910a5a9fa47919488912153e2668788bbdd068f11199a7d5242c5e95b0f4443e8934590f5abf5133110522d0f126b0a2291909214645050f45cf3499e5fa1fa891f488a3c1e62e9354a948895211e3eaa5ee0fb3b50b199687fcac49c3c852a4459f6868fb468fa465da9190854c448ba4e1273ca94a99d95b3de571912654ca5fab3))
(k 6 11 0xf7414273055298406f47a95ef1714a828a57bbec14b1b8288ba95ef1113e51cf724c3de3a82cc5024cc99cc4389123eaa24e9ef155e82f5053cd1d150ab59bdd173ec77a5e499561c47d4fccd4b21)))
(br 118
(br 92
(k 7 13 0x4c41630b3fe622c6464352e910fb436463ed1124d2e43662b5085a6e620b726537312965d8468cb11a283ac3672b3488244b32ed33315abdc2052e27c4ed2aa516613959a95ee811664ee722550624e9cc8d3eb18c8ef1df2b1f677a3e95acc4a963238891b14af72360f739a949b23eb314b82a4e566712a828935889b7ba0c4a8f7232871df0552aec48d0e47d2b4656282a7e62fd)
(k 7 13 0x9b29448e1a2cd279088facc5161b317ba447da164ac7b91788a44416564e50b10d4450b43a2f2710b59ced232113e888891e6624146f1e67246d23087aecac4fc9c598e73b8cbf54a1224fa2449a952305a52d39a6522b310a529312cd2229491849d8d66919084ad26236a89b53f3112b438794993ea57ec65feb1))
(br 92
(br 152
(k 6 9 0x47495a3f050bb3cc7bc754a27cf34a56229e3b9f4611e679828a52849f11b30a6d7b25069889218e8408d233cae0ab5)
(br 136
(k 4 6 0x2cd23073969662c45da728791becb5)
(k 7 12 0x79a1e2ea52f42ee4623ea51e69da469f7d9518ba045e91d11f170878bbcd4af712e1ef39598a550c1421e7324c3cbcd4a3fd665be4620c9f7d87993f598bac48297a2167fc9439bed4a09724d03052565da3aa512b4392a4151749ac56622ea513eb12f64721049ace0a48c8b9f6971f64b92523eb549acd020837da5c485061be1f235e850c8c878ff92a2e1bd0a4aacd6329)))
(br 88
(k 7 11 0x12b2a4a0a2511092a25565981f5672b49ca427c8da4e6292c6421ca0a0a931de8b958a94f8fb116a18886f15244a7c0f2ad1fe8fcad6679a1c45d528f0f237a2e932369195d7990f27cf39394756d272b3159da2e32a5)
(k 7 12 0x4c6229b1239296aff1f648487458a8ac67321c9b90eb1926799e48b2a626f1d79bdc47c95bfce64985d9be47218ca9488a3210549ad6621f448526b57f8a0a630528298bdc7dc4417e821ef1d7d91d8b8972ed2311f339764e8671bd2ab39dc854aa9))))))))
(br 123
(br 84
(br 124
(br 97
(k 7 11 0x44c99ae43f632117372e6266f056c36362629bc7456cf6267f07e9d4e654cde13599c04106398e2b999c752e18d533fc7c3f88cc744463a7ecc48f8b3988fd4466689cf57244d194c63646c9aa6222cb39cd2d4386c3c3f6321367f89a36ff)
(br 127
(k 7 9 0x4f45dc349da56fd1215e867558831d489a0295aae827d07f19c47acd56b507e9ccea11e635ea9c4ad5125f5da08b5576622a33b5062a44d51089d46325acc63a256899fc959562cd2b31c3c4192b5dc867a99)
(br 92
(k 7 10 0x7ea3c1f60a24299a0e2e9723a86a0a3cd05ae9059090545c98bcdfa6f1314cd3b04f40a5e1e43487cf443e76fd21e7e8349f47e986660c6815ac751e1f489ad4feab06f1fd361f49ea3a7e9bd1e21b414f41fa6f99c743e91d266fd37c852ebd)
(br 82
(k 7 8 0x11d90cbc22e1a1f49955c3c46d0d97913256732a6838f84cc3489aae1e971fa44e6e21e7ea6c89a5c8b869bc9da268e93d2bb1d99889c049da0c99bccda1cc8311355ace1e414f32671d12ba0cedfa8f)
(k 6 10 0x2652f1b1418aa7a8f09a9119e99d1e18cfeab04aec70f8690527679bf48796b0d58887d8c7ebcd562ac318992d455d3e5763087a72aba78b5a8a6ef38e855a2a2d63b1b11e378ff3707f9bc36269b)))))
(br 116
(br 82
(k 7 11 0x8cbf498a7a21e7f8df417e93d8a9334549986f3fe82fd8ecac4467a2ad194c498a835d8e9392731d0b320d1f417e879a3e2b172daae9fa3fc419670f9e8510c355d3c7fd063a5045869ea0c752e1fb4126e7fc74df21169978c37f8bd11661c6c90aad2e4dcff3791722e6d22e9111da0ad28cccd1f35)
(br 94
(k 5 7 0x4dc74f530c5c9ea22ef5618909338eae490bd446e3a80b0ed297)
(k 7 14 0x7d12e0fe892cc7d8fa2428bc3ca69740c7425d7245d3622490a1e97454fb111013ceba2ce5a3fc96cd517044ca32145c8b98855c840befdadc5d2e59a063a4f490c743ce5a8188b0c167214467a202c33fc90c465a26c3fb0c9ebd62a46cff45c45d1330e5a971fe87acc1bd231522a4b9660eeb37fc863a990fa7a895a22be93b2ae6a7d8a8f54c41571330e6b1510f2451eb39682cdff4145dfab1)))
(br 128
(br 82
(br 71
(k 6 12 0x9c9fa87cac25b0f3f6561054ecda879fb2b37d0495a1a4ae1e99082a3ab995ccc7987aa450f3f6768b20a43c86a3a910de6da8a2a505fb17)
(k 7 12 0x274b9434ab1354b6a61b52d8689b2ec4c6a68b90cbc5ca1a55c3c4853261bfc2824ccad174d882c35166f26a10d38cbc869518bc449593599ce4da25f0d4886f47c8682c8be258df054d6a72f9085ed4d1722e6f22f1f7e917186ab1fa4ae5ab922e61c361e97))
(br 89
(k 6 9 0xb14744ebd4b9116538991d52ec3061a64ab4bc7c7a93589c3c8ea2621f415c8b51fab1265ea8f12223aa0cad3250d4e2651eff)
(br 138
(k 6 10 0x4ec1423cd2ab23aa088ea5c8fa390d54cde4ec82d4dfe88a642454e21b2b4d9164ad533cd1347ac44893a4ac7ad4cf32a7134787f1133d4fa8f5589d98dfebd)
(k 7 12 0x11d8ba05051d4475023d4b988aac7a88ec3586990b99987f3f45cccd865051d1727aa3a2e4a647587472569990597a76618c393a3a81b4af412e459be0a889fe22e9b5c93526a753cd174092d41490bfc8887b7f9860f64ad43909dd114dc35320ee24277445fe9b11e7f89b8697d6212b3fa6c8f1ec88a5d5731))))
(br 122
(br 136
(k 6 10 0xfb22c459d499c1420e1f1723a9ca2a29c87a5c7f90a6454e66266832b65e7f8993f91b87b0c6196a3ed333f88b9f4b54791b52d3387aac4861a4c5fab1)
(br 144
(k 7 10 0x1bc828618c35ac750598a042cd024550d378b37f83ecc4b382a644165a4161a7ea2a415353fd66b121e43e6a3786f3fe2abd1165588b3ec979fe87a65664752f3fd864bc619330f4b8879ff7117a7ea1e7fc644355345cbcdea5)
(k 7 12 0x82887a671752882b0c478da8788f999faa515337a6687a666223cb356c8ba3695cc498aa26d11e1bc5fad91798ccc4ce3a9ac3c49d33131a79ff2b8ebf50245c9ca6426cde4551e0df494ad174d52ebd488479328697a912629690b0f3f56319)))
(br 140
(k 7 10 0x45d1d23abd12b5897a8b92b8ea6c889178e86f25d7ab91365e956598b32f54eff08b2fa2a53d1f43c8fa2e99c752e12f1f43cff59b0c2acc245986879fe3ec41c5c8b1398ba428fa1ec34b895a6f1d30c45d2b485729bd3c95bfcde2566f22c798833ce4e8ec5d1ea5)
(k 6 10 0xc326661c144ce56a50ff30e0a26c98b0c95bfd6210d3fd23155e89525cab4345ca1a6f3fc82c7d4b21186908c38b855ae48fb0df616a61cc461bfe1b11))))))
(br 90
(br 124
(br 97
(k 6 8 0x1170f10e378fef310e1bd0f45a849b90f989252bb315687f8ea6486a3a45c779888b1fe77429350ad45cde2a9b11f8e91f23e8ecce0246d0d08998ae61e97)
(br 92
(k 7 11 0xc6799769b1d22a30d41656972623cd012ee4a4ecff0f32ecde7fa6c7fa8a4ec871bcffa8cae1a08f5992f1702dd2d1e44d2e23d67018e92b12f1d10ebb76a642a28f1fe2699933878408ef338090f3b4ff10d262a8bf5028510d3f50253d1f76a5e5604f8884f5052b40a3de6ab)
(k 7 11 0xab45446d150d808ab2350d798ab2055a12e811124ac9558a3c53c92a2b2b0b689478633faacfb1311e2ba42976992c61a43480d153779843cc71b23e87c342c4474c2ed319168f25623cc6ab89a6c2ec2ee1b014c8a710a9b1da26e1a99a188e95a4f2a221caba5cac2354e1f556438992025b10a8a99d36638988f256ab286991015da1d66ff)))
(br 89
(k 7 13 0x86a26910a4a465e4354993a42f50ff468c311d49d22619dc47d028723a439ea8f12b3b90eff4cc041dd1347c1faab2651e3b91f43cadda3f44c90e43d2f0590848a1c8f1eb2710ebb12f47ea2909763d51f488f587a5e220ff95a64871ea0851863aab0ea40a66568f21e8f8819788d266569780ae42e87721d217f8ff9a9352747f94b4857261cf46188f3fd225ccb6224451744c90bfddae9)
(br 116
(k 5 7 0xed13a991133d498a2ab147879c453b17222768f38b844e2ab10b93fd1398bb65695)
(k 7 11 0x1138bbb425c9976c344c8ed44a2a3f505103315cc848a87ac54899ea890bb7aa64799769890f4bae62e159a5a441dc8b568a5a8aed48976992e4618bb0ee915ca5e1b11132264975c84ca5d86244c345c30e1a992e46181dd870d4c82592121c5d729740858c5440a1a2c62a7908f22661c3662484899870d8aa651701))))
(br 93
(br 124
(k 7 11 0x22a7e9213f51d8d85b8be37a6426517a19e68112bb1921a1a868a9b0ed9d93b3689da849da2e8113b879e68a8d843e568d90f86cee2a1bc4ae763ce630f0a9ced031f7ea941bd1a45c06fa1a1d4b253686f21ced083438df177eae4515413f65624a4753226c87295da7ecad0629490a644ca1c3187390a9ea621d66ff)
(br 116
(k 7 10 0x3fc9922a505faa51da409152a68b4c8b93fca08998c8f27306f9d89acbc6fa9a2d4b2124e45443c865e878a77f890c2ca491d2e6432f43c95bfd32b313a4b842d0f3fcf32125622ea6fd3cd4a13a90c2c8ecbc485eb0f3fd66bd)
(br 128
(br 89
(k 6 10 0x47d0f1173cc408fd4e2050d43a944392ebd0a48ad86a45212f8972422068a878fa1e990fb4b88752844522874cae4544a0d15322650eff)
(k 7 11 0x1333b082cbc9952d4c528b925c4e9fa3f6a60df453f5e6a540c5c235362627fa3a88a352214148cecf30ee22d0622e45cbde67952824a7e9be563cd0f3ba95722e4ff2444e9174ad22a512143cff95cc43ccbe87a2d330d0a99e69d8a8991330d122123154cd4c86bcd4a54dfebd))
(k 6 9 0x21a8d8e6a52a652bfc1cd0d48517528ff5ebf49090d45dfa45d0d25eb309127566f54cc449892e21a3ce2efd52843a648b8fb45c6143bf42568748bb566b9))))
(br 116
(br 94
(k 6 10 0x1e74148501121405727aa3a89a5c28a9c9e7194090f44e8280833a027390a9490a1e80a263f52143e3a4843bc057221f19475217a896c05feb3)
(k 7 11 0x115294889324462a44d1113255c751552c8422b11469725584ba048ea2af352c5c3eee279a2e55a2214eff408914047fc8496a4311468b93fc2ca02202ff95d14a0a230f23a4462a96a44879722450f8892f43e3a10b1d7fc85322028aa648ea2af30a0965332109c8fd1647c5d4ab3))
(br 128
(br 89
(k 6 9 0xee2f48d9c9642368a9c9a49a88fd654a829e48f94544e1e22ea5116bd478a77fc6448a425163e44d4517a86a451e44e1e28b434adfe9908d21e994b87d45cbd12b39a651e234bd21e7fa64eeb9)
(k 7 11 0x20cf35ca945b94e33853cac775a4e63f85b8b92b187174ba04234b72662a43c8f10f23e1a6946490a654a8b272489325c8c324461ae6d211d505fb191873909795aa69095356e729910eb95287344cf310e458fec316e2dd1661a447a9fe21c8f25c8b5286344cf35ba662abd))
(k 7 10 0x2f586970f330d7b15294b33d45e887d0491598264c35ea5c4694a5e87725d32b39090516e6192e59a42bd08330cb390a95fab9172458a5869158b82651e4bae5661210ee45a5d330d0a525d1587c5c45e4e9a92f44d43908c35cacdeb11))))))
(br 93
(br 126
(br 116
(br 94
(k 6 10 0x1f221e9d46e46236a92168da3e87a06629b053d8c91a1e8b4090f29c4854193bed3a47c9f3be36a50a58d891a7d0f4ebd49086f4089f27491a6cc227c9b295da2a54eff)
(br 82
(k 7 11 0x4048d85b4146420632a89166f2661fe6746e8276859bb47e651de7c859c65021544999dfe3e47c996367504e9fe8dd0656506423fc32c6df287232475720cf4116677bb5fe1db21282ef8d9448d876ae66243c8dbe4a9a363b5ff2b2c64ebbd0305)
(k 7 11 0x122b33bc909de2e4ff59a041d49d778b93fd663fd2127699bbd6e0ea46ca2931fe90c8c5cacd3f1d1727f88fc7440cc4598b598ae49888759bfe564c498ae5df0507fa3731048902437fa43234f85c9fe8da7dde216b912b4fbfd66ed040c7d0f13f1b4d876a365aa4ca97f90f028cc56b1b27d72f9)))
(br 92
(br 82
(k 7 11 0x7ccec8ca1af32227cc5c496324b47cc662f21095c4476ceca2464a125c838b88fa2e6779a544ad1776921444f9222a8c5cce1ce362372b45c59a2e4351724298ace5a8dd644ad333ce328dbe4c210d79a7d3a8708fcad174088eccd257ca2206f959df3325677bb66227d0b0fa308df1f1072c92d275de1f4618f92d37cce4305)
(br 79
(k 7 10 0x79cc441e2f211f6174228bb238bc44242539d9e6438a19282e8514a86140d462ef91174a92311932acd0eed0b3408fb3b6222cc99c1e4223725243337c8610c2242ef1271f41cce0df632accc40bb66305)
(k 7 10 0x11d444f93b416a8194a22769f25d16a508a21da7c944fe95033acd6a2ce222cdda2623fe36b57ca1c2a517222efad8a145cef28f218386724f1148566204b1a85f249477bb447df243c37a5a33c7e560a32d1436377ad66305)))
(br 124
(k 7 14 0x94a3682a4221b2309fb1c1c40c7d0f21e8f91f9090f1b98a6c21c4ce3f0545c2320cc4b184538299e3f3b22e3cd174a8458f333c650f4540845c8d2b43c47d0e549433b8688cc850508fcee426527682a42a18da944485aa547696a872a88890f4b087296c72101db6341a96433b33849a848712643ad4538bd4d93e5290e49c8636ff)
(k 7 14 0x59c9d31476928ca045ea750d1665eca411614b194ea7e2e2757a7785ac9e1b59027677195284ec657a768bd94c8445d4a22e95a943cd4b194a813f1b8ca944ae32ff828bd2629b17aff27691a6245d1622e1a465fe0937fc6636a590a8426cff40891bd4ff5e88b9164f22e7fc654a21a77a952a4c4379364f9164653a445218da943796a53bfe0aa9))))
(br 138
(br 116
(k 6 9 0x5b90ef910e3bde6a52227c8a7a1e8b8ea643e4ef2556e242952ccf93bd33291527c8f94f8a577c6c7a84ad3e779a63a8289f13f1d1214fa1ef54c88091182cac2663b211591e5e682bbd4a9d)
(br 124
(k 7 10 0x10113e8fc6c3c89f54c351d2567784697a79878a948490bbe521c61a8dbd41acb54c9521019da64fb2a88716a92cecce056a64bd5489980c8c5152510f574c9572f552405673b3c91f3ec21d6a8ccbe36ff)
(k 7 14 0x2cd173bc24e87d153b210792748ca94919fe3caf642a911d4c899599de2955216e4d51d4f9112229f438875ea44a9090a7c4865e2a4b38fa1e77a964e41497c863a17a8723b217aa653a1e4992f49b12249c4be82914c9523bc9dc3c4ee824ed27accbcf2a58689f13544566872f4829195ea8449dde283234ed6648c20e0b3b5ea64276979e5325e854d333b82aa5ff01)))
(br 116
(br 124
(k 5 8 0x908a9529722a429642797fcf45e9114c9720f3214ad237f8a52f636f51212a6371d)
(k 7 11 0x13aa52e5013cc4952d91bfc7fa3648d3af5088a75ea13a990b5499dc9f1ea82a3a969bd7225a6f7facc264a55c84b566b982888ae51b7a89309f49a2449a944e97a96c8c5aa5a4b4deb37fcac528a50529be560f2969be76b314a4b51d4c84d8df4f5ec8dfe14122e76a5262275662cb4591a649d89da189d3fd662751b91af5eb2112e275662751b8e896a7c828934ca5c4f8deb35c88ea23454854aef))
(br 124
(k 7 13 0x3d43d4ffae880cbc29cbd1fe4da666288cf68a06f86a9486a0af545895098a76a5869eb0521a2770d52849c35ea7f9e6a247445dea794bc7ac1636a911b8e83cc35fe25505167515c88d1414c9728dc15eab503ca64e627691a2c2051a794d88b1e54a948f54ad231ea797f83b93b37c5c995c8a5117266bab911a5ebd4988f5a1c763721)
(br 128
(k 7 12 0x12d1ea2349927d722654a9d0ffb28b99a87facd2394c842e62e5b8972cc90ade522cc732749dc34ff22e59ae4918975c8b959ca51a3d50d3fc919664d9230deb37fca5324b5211330d0ad4340fcee9d0ee544deb98bcd54a7913b0993cd0e1a132a913217441a66769d52839a65ea2942a2999dacdfe234408972cd1a1dc6f5293e204b34ccb4294933b8774fa757305)
(k 6 11 0x4ec14951454ec8533110ff46e0a20e91af422d3a8da944e9238da6642a91de4a8971bd664c420ab53bc1c2d60a970ee37acd26275211118ba5c6f52890bbcb32553222e4cc853eb9))))))
(br 126
(br 84
(br 141
(br 97
(k 6 8 0x9b0f9564ce9322c21f2b0eaf939a9c4a5113e47595894a233d4161e972422c5058891f2832b7c87da3f213e6b23e4919f32109795ba57a7f)
(br 73
(k 7 11 0x24274c7452c9c90a22f51ea3a5218e8e993a5c445ea93888bd5274b914162912964e163117a8e920f218ebec3c8ff5092ea721e3fd4e4787ac451541c4a6561d5df311315c9fef9338b145490c1c8e91d5c9fef93f882ae4f54bad4749624a5112c5ea4154a8b)
(br 82
(k 6 8 0x266ab0a614cb69f08e9227399a2e8f2562adde8b9f623d1f23a5f21e8e9cc485de8fcee669708ebbd0f27e463bd0f27e668b)
(k 7 11 0x4144ac447fbe47f9d43fdf226d0588c3c748a63ece623d0f99c749184cd724d9763a266b926df21365cbe5d23fc4860e4cdf2b982a7c2e60a2443f9224da7cff909313fc4f9173ed2eb910fa0a2e9b74af49193e47d2b1169f222436470f4d92922e9dd644ae53470913f91e8785e96d3f230752f91222a7d558aaa450f5ac45ea08f2ad6a539cdfeb1))))
(br 135
(br 69
(k 6 10 0x52a233d14a952569da2e8c9178893125699a77197cac47c94a2957ae90448be7ca6d62254b124c779f27f61ca43e4a54a89b30ca53d5630d)
(br 78
(k 5 6 0x52cbd282a50c388a543be230522e809233fc8ba9682e9)
(br 150
(k 6 9 0x8891152a5418699bbe622e4c388c142adde8b8b93fe0a22e9b2e57ae91412cc9da94c3a29fe2d4c3868c32962eb1)
(br 60
(k 7 10 0x2922e50d9ca837b1055cccc828ff7c8b9999fc748ff7c8b91733182879a469b5888b8ee9b5296c7fa8a8087ccf632a4886956f912b5cc16622c4ab1194ae8ac30f995bfc24cdea5a08318a73b8b529cab14e9395a6c2cd265eae44c5f2598b329c7f95b0e5363)
(k 6 10 0x77c44145727fbe4ab282a509377a562e4ef8882ac9f24e62b97c849c1cc394c1450511a29fe16a9b3fcc394911778a5252c33fdf2b1041a94ab3e8b13e56ae9)))))
(br 147
(br 69
(k 6 9 0x17b21102e90894f926b11d294a22484e95e8ef102a38f388a3c40a229f58bd4252829ecb377b0c8b953908e94353b4784866649c5cf32b649c15de0ca4dd1958a0b3324d3ea5)
(k 7 12 0x16a3c90596cc5150c37f9deab2cc4ed4a276a53e8b15aa3c558f21069f22aab3e882a2a935a89f7d92d27475619fc17a94a236117a52c7e4245cbd7495326290ae4c38288282eccd23102835eae44163ec312b8f941405dea53c8bd2944454a9526288c148ba0a30d7ae9968e924274af44f83997490c8d7ab924225719829053e92320c938b91f27c80bbdf6a50a18fb0d3a97))
(br 153
(br 69
(k 6 12 0x953a423ebe4743a57a204b13cdf31944482c869e45d150fb74c752177a9448490ac4589d248e42bda7894ac5def502f505a9953949be9e22f454a5dec3)
(br 63
(k 6 11 0x4991141d563e5313ec1272b988937cc7d078292309737c7c29c1d7ab90909e57a2531558a22f507cd4ca9a3a889f32b8f88fc15dec3)
(k 7 11 0x23282a3a9da94f51f22952a7491123e83c844ae3f3182ae4c31863a97a156435291130c8888ebbd1f98ae60a23e77a952a2ac7541440986bd74cb4a2880ced5612983d3c3e65680c7d86242bd243297a8a52421de8fcae63050a14867248494a173195af5727923a888e94857a27c9093ebd5c84460b4f222f52431d202466433b5291717a889194ae0a8ec7d869d)))
(k 7 9 0x14aef2568ea43071662e48e9ea5f49c5c2763a276b3131829f2935c9431f69352c7c2443cbd43cae57a1e49d17a3d4ea8b1394049f21c5d4b2304057b4f919018b8bd415011d4809e488a3a80a763ec3)))))
(br 124
(br 141
(k 7 10 0x8fabf2b2b424dd258c3c77c743b662878ef8e877a5d0f1df1d49ae426e427492a11e539cc9b5887492b435590e2c4e925721262589d24394151e426714b95a627349bfc8795a19c7f4549795ab28e87f25c4ac7422d630f2b662c3)
(k 7 9 0x11d23ec3010e938fcacceb908f25419d0740a5ca79de83a2d862ac4452133a3a975cccc2c50d039caec6ab988a8916951e41e49499c8b98ac58607398ac498ba5fe0ab4a90220567310955592906782cc5276315624d6674d45730f))
(br 88
(k 7 13 0x244ee8d86193648cef2987c34949d21ff1b43e0e43d2710f12639c6e56ff44a541e6ab22a9393a1e484e943c49bd4918dbbc4361e939311de86c549c90f94c1d860ce488b31541c894850d22f4f112ef43dea8b)
(br 116
(k 5 10 0x21eb30c34ba2a24f1f3fc49c3e6230e2e25dde1730f59c141274c52f2b4a89777966ed)
(br 92
(k 7 12 0x1de8727443a544aa6c0cf2b434ef9891d3b43be1f0583a4c23d0241c897786743d2aab076a0a93779113b4889dac34a847d0f49c5c88bbc46cef45dda187174ae5288a5480886968ce8da224b477c6e3b2122e778ef49c15029710147490c450512a828917687692a82cb44051d8ba564763f5140d2d2e0674aca433c4425d024453149c161eb3)
(k 6 8 0x2449b1deff23a3bdfe9312a4b916c312740848cb393ca44a522ed908b320e599867aa0493bb4f301))))))
(br 124
(br 122
(br 69
(k 5 8 0x1111f440a3489a0a3a662234999096288c6c4c91323502165630d)
(br 51
(k 5 7 0x972dcb11624b8811f51d47aac8b9213b9055688dc863a930ab3c9d24cd628d)
(k 7 11 0x4d92e4cd144b9264cc84474ad448730e69321a974084ed2e58a3446a225c9fe890932b49e4ec7fc750a20a79a4ce62350d4ba04875112b8694928e99d1455d451a264468c64cbfc2b5027faac51e62a0846caea30d3f9e489a3a2060a4bc55926e998a2228e9326c999095d2a30d588a1c85110e9288c6828e955d4486ac4e64844996e2e8449dd1a1750540d452f1b)))
(br 92
(k 6 9 0x74d744cc34749753a60a3a68a2349323a46aae4267126478ce18455926a93f9133a51f4152e44d053a6ba11f46932972ac8ea4e431b1133a5212cd1a12a90c1c27967138e8b32561b51)
(k 7 13 0x1450ceab11d90c6d0d2ba0f2731d26722c74a0b1b469055694348c23499378b19187349d8e1a23c33aac31c6c3fc344351a8b8989521b0544c24e3622e27218ea6c54473156674695a235112b62a5463a0fb15809d215a7926c50cb1aa32b3c9ce1aff10556898aa3134863a22e1a5151b11b909f446e271d20a4a8959fd630d259051fe8dc742052e4acff0d30890c7622c3)))
(br 116
(k 7 11 0xb11fe7ac443fe6226e2b051623fd2d888899eaab3fcb982aa446845c8d332113620a975c90513249a368b7ac5c12e96c444988d24d2f055cbbc3fc96ae6223fc9693ab98285cc145cc45562e4859cc8b17239cb44b9233ba75324a488bd4ff12d829054bae51ab3)
(br 128
(br 88
(k 6 8 0x91a2a2adde1b5535d0f5318ee516572d1864d91539c348a92d83896c8c4865b07948c326291a6e1a8b)
(br 130
(k 7 9 0x9b30c4d8436628b2cd8625c39a43070e6b37aa647f90d4d836c342fa2a59bfd261f496bd43692e9b55886a5c55a2a7f61aa43b8ef838932a449932469dc2365a814b8b19bca3a96ae9cc4b93a4999d66b9)
(k 7 11 0xab548ab5ca2294a04274ab4367288a525ca34968734e90d4a51145a64292f544d214c8ff30d5226b13253215c9742a4839dc549de7f22c6186f39acd3224ec3156b90be289662acb35ca366a25aa911330d172318654c1c6197244cc3459071872b39ace5279)))
(k 7 15 0x9e2ec752920e26567050795757d4b5562a5fe10c79868a98d8932acce2a51541ce622a730a991a0f1b20e8ac351694ac4132266471d41642b905d90890a64b92a25467aa98292a1de4e515459533d4b56311))))))))))
(br 116
(br 90
(br 135
(br 124
(br 122
(k 7 10 0xa92344ce8aa887f146558ab63a34234c63b98f4796ac4a88938d863cc44ac63d0ea32109dd466290c6d7a14a4ee5751868a3d0cf309b30912992dc174fe4ed053bac65abb10d4b55222c525632d5b92d4344b58e86a36a315)
(br 92
(k 7 10 0x5748d11f8d9414a495d15ee177234a459caea30d176598bb778a348cf707f1be46bb4d8771fc7f966755584d8ef012cd1a58c5d952405df2b1635496377ccc176020bb3bcba99908bb59d0d272d04695751968b3186620b19dcb398a4e52fd)
(br 127
(k 6 10 0x9d8bb9192359cc4b19665455f28a55809ef2b018cc29b28dee24cab28c9b8096743246151489dc89a6e522a25595c34504912ecb1968b398824e9659cc412741bacae52fd)
(k 7 11 0x57e36639572120277a36202ef559013dd8e94d8ca1945126ab31ec7051238d923948b12ac449eec70bacad2691ca6c6fd2028a847d13317e82c662fd8da8a1dc1dd76b386a942ac80b1d1b2025b51b294d8fa0f75455626d8e8d8a87b92380a52771513f9517bcac959ee8d880a147b9851522a6e1b13))))
(br 82
(br 134
(k 7 11 0x14290a033b02f8de3da657680c8c48d4e1dd7629cf7166bb5083baec95c543ba75222641de12bd45c4553a29cbb59cec84c8e020ee28d1348d173b13b519273d52717116f358d642ce7a22c45d256256545809250ef27a8c1424c75549de24d131525b9fb2bbb87795293256b327622d36a3ad87723c80a2c80a5c599513f5163baee4741)
(br 94
(k 6 11 0x11709d29e2f0520a225fa414fd8d81cd274ec14e34113d8d885ce5fea10ab1fe478b723c3baace70b449175387ac6cff5dcc43fd7612ea3a76472127a4952f3b88f388ef448424e689559ff01)
(br 119
(k 6 9 0x426168f07785c6c2130b3baac9d1e65593b1526284884cf57222a589f4809764c52658cf68a4f488933b8d1484d253b0509daca7a406921125dcecab173059892b1525dc6e82fd)
(br 89
(k 7 13 0x3d50545424cbb9389910a498eeb90eeab3fcae8b91c6928f85898a42f72ed1506d499770554cf4458a31cd1253a3493a2a39885c951521705959010e305a491590a74aca821ff41958b926295aae92fd)
(k 7 10 0x9e8b1469faf51233cd36939fa9d1ea0b75dc8e7a4e8f38ac84799ee3dd561ee127178dcc445e6245e7ab117636899256ab11b49c5e7b117a93315639c2c9e9ea9308dac6ba2ac449625d9cc456c6939ecae0a4148dd042131ba0c5dfaa9)))))
(br 94
(br 122
(k 7 10 0x141256f112b4f450d3725a88ab31e828914e1e57648512b30bb8688d8b726d3a46c9da3aee4227486a42a713a5489b17d32bb788a3c350958c8c26cc248e563fd122244cea2849178d92d4e51d1b1524cbc491a56ff31d764cc7f9cc11aaba1a665f12747c8d6331)
(br 77
(k 7 11 0x799130907f2b30d80855435217f831a2e6392c319168ba8c8592d43496a4a86ac499809de1323162448b1116897e91348c1fd2b8983faacf1a1c14a188f3c4c791bf4e20774acef399743bd2b44adc808613c5fb23b18bb1fe91a4b019087f92b5bac67328c338ee7892b47c8e1731)
(k 7 9 0x7f95c150d4840ff2d80c8c859122dc63c845bc2e624352142e4629c37aed0b0ee28d3d224de23c99242895bcc4e7090a744ca3988b129cbb42c85a7a949a64650d2b24298a130b0f742cee379a566ff)))
(br 88
(br 138
(k 6 9 0x4ea3c9313b4465644a2c24e9d3ea1a1564e9f657130ab988f154a1a8b9de9b03e91af1222ab5487319c9d8b897bdc9511a8b86845cec24c79a3c964cd1b594458ef5)
(k 7 12 0x25a9125a4f5de63c2463bfc7f9e25491b8b92d63bd43d5053fe5a7e8f50db0520a7e9eaab1117ac6c36a261ea5f1b526ff5492d4140bea944636f58b8ab46dde0e655ac72d0e649bf44595623526f563cc43f9365d87fcb5521e2fd45845cb4fd6392d2124dbf427aa98dbd62e136fd778849f4958bb3b8949dd16911162ee8ef50a0bd68e77a6e1b23))
(br 130
(br 89
(k 6 8 0x14314e6986a56ff0995d8ab27427656f185bd446a161ec8087378a353a1ed761bc774043ba5c3baec2a4ef8099d26b9)
(k 7 13 0x27a4dc2424d5223453cb2937789363ae424e2e9598ef50ff2ac49bc5ea2ae2e1570977a2496813699a2826ec69378cf4fd1723fcb9809772d54826d270b2e62e13695cb40fd5ccaec67aa4cbb638751273d10b55a244050b2028582f8cf2b78a4ec69b099236025d89ea036342d26b977cc42758e095499df6309d63c4d3715))
(br 136
(k 7 10 0x45d3109d639df2313a2e4ab0ee99859de25618f5da1bfc1dd3ab946acca194398884a62f78b94348e422e459bfe561362cd235cc05df2d11a3ce5a31c4c926ef4e82addf0b4dc549e9154e8b318ef345cba09d91c84c75b8b313a951665d55859aec136a92cd773d1669d4c859d452118f1524252521599331571754cf51af5)
(br 148
(k 7 10 0x7e92d2e4fda4acc2762a5265a26dfac722644cff558ff44d6f0d1668a848e02c745c2ed372196877247272e44e97659bfc5d8f78aa6e1a9909d809ee13a53a4486bfc86848c8d3a4850d53a6d1625686bfc7f9159092b78849bf51798a6cb94a8931dc89a469b0f14d9fe896390b1a4959253f4555517fc34ee911ee0de3ba5d26216734eae5668d)
(k 6 11 0x778b959cf42e5669d101599213be123e8808c7b1cc45da03234d87ba6ca9202c73bc77acd732d3f41deb9598549deb90ff2e509809095da6e470d12e485174364698839c2d66f5))))))))
(br 123
(br 121
(br 138
(k 6 10 0x8b9669d12a549668f18e21a8f1662358f4f94846ca44391b3b7c8ab18e3e8d22acc748a366b1312f86a6a88c24a28b34e95615246ced3d08f36cd61aa529e93a3e26b0d9789aa970d2ae2ec3)
(k 7 10 0x52c049e88f93c2463a1221642ed293af54a11b1124e84cbc46a162e4912964e8f598a2c443f91e2c511a295f90c4df32521244c23e2f094b8c311f134256645df32d1164262e9589ab0c1d5728f5980db2ba2a4b5923f1127689a8a84854a3ed3355288d10ea2ae4c309486d95d451e8fc4df30d))
(br 128
(br 124
(k 6 8 0x99a8a2e4ff90c949d93589c5461933093a7c7d7247dff2d28a28b2f7f850e8a15547a8bfe5610e7f98c43a8e762a3354a4a29517fcae270d)
(br 89
(k 6 9 0x87172c309d529862570d5c97c4d49aa4a9ec5e4e22a93a94b99592d256294872ad13351479aa4e5053595c36268f07786a260a5a0a529ac3656ff)
(k 7 12 0x992c43fe56978c328e4ea50588fd52a3c7ea2a9d8b897a6b15226a586a2c8a88bbf44ad2f52c36821fe7888955b0c47e6254d1330cab8aac48b9fe868571fe8f99c7755a966a12752c3622a9058a232d3f662157138ab1c619358483f62e9ac251321a157179ab0d2e4847fc94899fe16c712a5573518689c354abd)))
(br 93
(k 7 12 0xbd449f211293c24a7a4ef5222989f2ff459114c44cc54f94390909b63cc45cbe6866314a2f410f3b7fbe4c63ba8c2a4439330d52812aff76c847a8757eaa426a7a9daff3f636c7988bf4bc9525ea9236c78a91b1da8691f7eae44c90e1538fa572d3b41be523a90efd8dbfdf29324e888a50ee43a1ab9086d0d0f099784d50b43cadfeb3)
(br 149
(br 127
(k 7 11 0x8697a54845c3486a42a949a94a19431335342d2606d4abb6273101649176a1b51898fd4b63613549bb4308ea48bf44d5db130ea2a29948c36964b50d54be476a523b5327886d0ab2644c90cef0b2c9253f4431531324e54c34eab3)
(br 137
(k 7 11 0x9ac34f945451531768a8abb415161a968f94a42cbb62a990f91f3154d6a20eb0da08ed989b44368294bc42ae5a5283092278c94ed17a94a6a7697d662422ae6aed7c8909da529321bc8f5892978d744e9e22651e55a5e2b4f)
(k 7 11 0x9a97e4d63f3107ca4d3b14b2716652bd5fb172623c4a91268fa797e10d670b048bd45fc9d4a1593b4c626d26b97c83b5228f59c34458589da8f7a83395cbf07f58aa4c72944c95252c9c768ed2c69e4a44dcbc769634f2c9293b522f549847a940be8d9490b76bd56715)))
(br 72
(k 7 12 0x1214d4f9031a35527c96715090a3e296368aaa66a5982fcff3bc6df2fd08a98df24bd664853528a98c450963bb43b8775289a9da638a91f4bd3b0c69d93561c6df249d2f59c3411a9691b455fb355484798c7786888a2644e1a7712f378fe1fa86a4dfe4798df24c4888ff868a8c3626f90b6ca4f911b3589c558e10d93a265f11342ceeff1da529274ca3d6747)
(k 7 9 0x445130c331c54318c324ea53bc3430d134b83bc354abd051cee1a8a8ff8d86321a769de26f910d5c91b7f84dbe44d51e4dc5626c70c3979154364e858869da5ca3e261273bc349a953131273bc2dfeb3))))))
(br 99
(br 138
(br 132
(k 6 10 0x1c53a2a71f5d92f49de7050bb3ce5b112468b9de2eea61df4f2fe6a1f4449eab7155a9a9327105a797f359694917e6d4e879cbd232772717648d7f3586ac42ace258893a657621a9926a77ccd22ed)
(br 122
(k 7 10 0x4ea372b0e2f317e4993a9103f9e6694e8913cd1b1116e4683ebccbb54844ea28da4cb70fe8d48be49597648bb4899e299831a3c932ae8e2274f4be5617f275d84ed2f46d442e87d54a4e3e51a23d6f2d24e99a75e6b1)
(k 7 11 0xed099809f6256990ff4979cb41fcbb919267dc6c809f653d2b79a748ba3e49a369b132589054e8b19a90d38858cb49d20a7cd4458943353f92b0d23fbcd1a1e680cd4808932987f24e57053e495a0279854ce52b8d9013cc5bcad164acf31e695add3ab13e83cd3b5907f7dca45891b352a28dbe5220939ca8e4b49d0ea289f6030523645be53713)))
(br 132
(br 118
(k 6 10 0xb30f6555132724653cef47e669711226c5593689988e2589312cd3348d233911747ce62264e45d279985890e2fc8f1fd33271274ca5e470124e8d849e9e5f87f4da6646bb)
(k 7 11 0x2252315279cb479af449e463cd2e9d1628683f512b19cc7c9782266abd4364e1febd25e363f50d10e1fd36bd91882a747d9de91cb4afa5e48e9e77af66624c969fa08926ec6b75ecc44353226d7b238faec3bd66988b99185cc8e1a24c7e9319aa24479224d4fd43c8d624d45065a9aa5c928a9226899acc41fd325087f448a107f9aa5cfa23e5dd4c3f932774dc8d7b01))
(br 126
(k 7 12 0x236f54c4ff49841527318f8f523f3148d622373111b98ae5db2b23e2364ad4786ca48dbb49aa4624df298c7dfe7505b90e9b24e62598ff0bd2c5ff23868918a998bfcf52c43b662262ff7ca4e36bb018646bd3b63e8b97301)
(br 120
(k 5 8 0x2c62688c9489bd417a5d927318f8b10bd989670189c145d9238f859a472725e5994191c4e030d)
(br 141
(br 93
(k 6 9 0x1da9b0f97692386a0a1daf949ae45fbd4242f90da44cc5362629b4c899438ed496460da76cc447e5a76be526ff)
(k 7 11 0x3d4918f52267a9397fbe527290937f8ff9889ac4c9289196bfc7fa724b50d48a4df31f09c9f5f248891a2cab0ce98896a45f2937f83fd1148cc44991a24d3354be5eab104c6729b25c3aa64935c8a1a469b121989f2937f849bfc3fe632b7a89712efb43424d1291bfc225fe50c7fabe8d7a88f8feab28698a6442a72934dbe522ed))
(k 7 10 0x1113e47a9fe434ff919f329049a5a917cc7c3e4b71fe999697a1297fc8cbd86aec1fe3fc4e5a1ff2386a6a44c24dff2d7c9133fc4c844cd537315ec0480a1a405362ed177a89313249936f92cd23101244bb91c35feed))))))
(br 93
(br 132
(br 119
(k 7 12 0x78c14b727a7eac49911f46d36bd0f182933769335b8f324c7f11fbba9e939f48da6d622369b16e3f9cd33151e6172ed24f05498b94c89b5ea5cb30e692921858f358e5e1bc978f86f1dcaf99c3a9325ea5e36116972769e9da77938bd12f1b12776ae4a48912c97a90a7666a5)
(br 94
(k 6 9 0x26e6af146caf9fc7da4e295318d8329370d1369d03ba6e6af191cbc9885053139d4d4a0fd438634dd4c4dc36471f1461f49b116a1a9856cc7534483f90e6526c899186f1128749d66ff)
(k 7 10 0x98a2b0507d8a8f144ac48d9fe48c5fc6dfaa513d12f2d4c93d09ebfd16fd529233fc9889991a2ddb212164b49d3b65e14a4c93d76c85277facc8f89b9191f0f3accbc0fe9522c7728c8d6213279cbc59a46ff47d4a136991163bc6c48cfe5fc9c2fc9b91bfddb0d)))
(br 120
(k 6 8 0xa98f90b77c1447dfa828ef85af423f318290d4cae488a1a434bd8590521a9912386ac4bd8dbd495877a4e3620a991168d946bd989351fa22c879aaf64620a992f566ff)
(br 126
(br 127
(k 7 10 0xb1bbcb326259cac5e8adced4a1fcb321d2b7c8752c4a52f6470d262549232a7315e86f21d670b26213195aa4ef5897a27a9891695aa49088998af49893b9e893a0bbd4a1bc7f112a32942946990a62bd2624d5254c4ea4ae529306398a3e95a1df31b)
(k 7 11 0x1535e9531f1512763f0d1df1b05ebbc54df23e5625ec7c2bea95f8bd8f85ea829d9c5dea58dcc47684ebbd0d5888faf482bbc4e9170d17e2f5414eddf1b52c9c0bf91c35624343fc6d7af52364c60a09582c7c94a0a43c6df24ed0521d4ab9))
(k 7 12 0x20aa92ccf916e58932ef4a49d4351b0bf549664593a17ea98d85b9532f1531f8684cc6ddea516686a5e4ad0d3f8a98f97e3b5052c44ea65de21a5faa4b309d499162748b4bbbd4b2712d16eed9493a26493c34a90a98dbe57ef5))))
(br 120
(br 141
(k 6 9 0xef20a7aaf49e9fa5e8b94251522684a5e1a435de750677f9ea252f54b894bf66224d1303fafd52c325288bd62b2b08aac52a4548a92358bf552162fd1324d52698a1315778971099ac561a91)
(br 147
(br 94
(k 6 7 0xf3142519094b9d48494645ac47fa127aa749890e12e5524698a2d8628c971fe3fa2cfa48c25d5225cb350cd61301)
(k 7 12 0x2564d447cad52599df1507f3be2a8b025c9322e57055490b20b013fd66405090ce45a130577cf4456422429923505599151719ec15de9d02a4ef33917354692311622e5609145cd5df155888abbc24cce4593b2b82bf480922116919183aa5c7f22c91ac66a2744b9d6221d43b917012ce0b0d))
(k 7 10 0x599057791f2470b5e8bd2470d246ef3a85e9df1f22b1311a434ef588ef1de7f4c9314249a9f4c35ec8c8590d898b343423c7f8490986af6475780a8c1fcfd2765622289c85161e71118684cd44d5114152e45cad5213545c544b9870522b0977885bd51313591c257b33)))
(br 126
(br 128
(br 147
(k 7 12 0x2cc2461a5c88b2b6b394a3418723479524249d7788b4561ab117e11ea31d5175482751e2a527710758493a9722e3aa8dde2249d3bd6606b8ba3c86bbd16a522e424a514a9d12e52ae5deed1122cc89398a9116a12cc9761884cd445a132521245c3444a754abd)
(k 7 10 0x2f63f3114f8ba3ec30895e8bd8f82ae6abd8bc245ea9e7788f2e44b94ac317e77c262e164a90c391a621c54abd8fa8c4262e2c447d56a0a955230c25dda45d4b0927425dda4d54ab9778891cc1428f9192ec308ba3f3532a4a47d564ea957b33))
(br 72
(br 153
(k 7 9 0x45c91a2a4bcd4456568bbb44d4bf8aa36294bf8ba2c9191b8a89aa248d9d54a0ab9cc5c8493b8d9573558aa48a839a251522a9d52861a3c9d589272771b12f1709d939871576bbc53d864ee2e126b930e36f9)
(br 141
(k 7 10 0x971530b11624ddf154a449e6a4ac49bbe621170d45cef91a2ab1115778891d49354916a525625d2a2468a92f35484afcc5deed0b1479de53a3e3f895c7cafbb66213176a3c3b6be7f162bf2571f61898a8657e57290771fe96a195598bb44c455927215487f31c7dfef9)
(k 6 10 0x2131f1ea3b613172161170d8a90b093b19171522e9d5289522c3aace522470d3bc8a9cc8aa2d6230cb725c1fc9390a2e8b3bddb27)))
(br 149
(k 7 12 0x4153a45ddab94c445e52f51724550b989eb330b385a2a4e9314548926275217415285293a3fd670b5e844cc50b454a0a760a2e4262735e8ff45a95da1ff3145424d3345a95632712e5c91f0eda0a4d4a24c2c4a933be42c4ed24254a4ccea57f88aca445652b17a81f31f52a242a63ea09f210a3092ef994a4c2a68255e5219e3e9988f21c4a952930a599a2c499febeb108b1fca518697afbb6631b)
(br 58
(k 7 11 0xc32468fc24ff23e9898648c48d7b1f848f97fa8c778a58ba1a436be14b0b3b693271f28b9176188f91f91a2ebd10598bbe13331fe93898a4f1547c1dd4b1b14aa0c355224ea524eff24f0d1fe3fc7752c6d7a26261c7d1b0631de36ff7c88accc6183393aa352c9ddf47)
(k 6 8 0x45c8bd7d491fe45ebe47e92a322e49a3e2f4ef45d623bcbd76839946bd2ce17270a52c55230df245c8bc7d7a11298c2476ae5df33)))))
(br 128
(br 147
(k 7 12 0x1154f43fddf2d163350ef23c654f43bcd6499dcbf08f3bc772b88f3bcbf3592735528458773fc8c51916a558c342953a7f8ff54e4a12e892c47f0b328e16ad8a9284893fbfe6a1ac51916a52cc44d5b479de8fa5c1de467f86af42fc3f94a4b9de1a25ca508796a7a990979aa7aa12a64d5fe895e8932b68913d4790d4f4554987551916a517a49a5ddeed)
(k 7 12 0x4353503bcbd1f3be1aa516689a3e8b9deed0fe7787f3bdda45d1f4bc54937238690d227539aaf49188687f5ec8dfe4d4ed2fc9abbe2e434ef2465292ebd8f8599525e84cafe1b2342c434bd26aed4797f172162cd0d0993faf496a1aa991bfc3b62eefaba8c4d5522c426b159ea94264e61cd121cd4a45d2eed778ab54ca9c940e69777bb49187f55cd57b33))
(br 121
(k 6 8 0x9792f77c548589d8ac9c4588b9089725aa922e2e24f234d45593a91c849ea6b175e8970b19ea94478b14ec55df33)
(br 72
(k 7 9 0x1df151de7a888bbe2a9d22245d632d077c6d272662a1de3d4bf93c55630d2369392e45897052c9d1e8b8b9152943d88b52c9c3ba5e1a5983994a8a8934bc6c528934492f2707722d4a4d447cc539448b7254774bccddeed)
(br 51
(k 6 9 0x2c4ed1dab310b2c51e8f859944712c5db171155b889454712e331768ed06d76cc4276668dc5562ef0ef8f8a9a6a891eb418584ba62897691f059bbcff9ac2d423bd53113311537fc8d62bd)
(k 7 12 0xa93bc455de7f11e778ed98a2a59933454ed4590d3bcff271de3bcda142bd2a4ef528ef8a93d1df1514e3b8de7f852c351e77bb516050c8c899aaf5214348abbcff1b25a4e9da8b8ff3b566216ff4d4ed5e82cce2ed868ed1db31294b304ecce0a768b19aa231577a8c8da6645d0d8aa168f90d2cc38a1615b47c6d37177691511599a370b0938d87399bb5de97)))))))))))
(br 94
(br 99
(br 124
(k 7 12 0x1ef1313e51bfc2eced8d91350dee9b176a0a6226280851d0d1958bfcb92622ec98bb4e243d2380a6d0b2d12d808f55889b3d5761eab12ee364b51d7baa45d85da02857f9722ecf72862ecf74da163a3fcf70892849b7faed019282ed324f91942bfdda2a4ed7ac8424abb3b53653c286f7242bb5088da468758c9427d122324fa1562ed7f8b13b572fd)
(br 145
(br 93
(k 7 10 0x5491fa1a6a938a915335a784aa5c7ea6a8943c248e89576884a849f28e6a22527142224434f947353e8fd17c7ea6a8943bfc49490c760210250c944fbb5fa4852d3f48d9fb251faed7f9670ef2f0b39d477a8ab70f21e4fd3c434c24b525a9c7e129b)
(br 118
(k 6 8 0x4f87f90bfc8f841a24614f89523ea30d29f7f832a8cb1106952529ca029d5cbf49392e12f358087e9374513e4dcd67309)
(br 128
(k 7 9 0x1729d13b2509d4d8a92c49d5ccb48e9331fd0a9ac841f4ea3fa1a1d63a53cb1c7cb11727f4ce6af1125475362147f1f61864a9d5cbf450e1a21dfa4e64a2e43692ea112e4f936a90a327cda54ac44d92e16c9b54a244f89749d4217eb92ae9b549fe6b09)
(k 6 9 0x4dbf458ea70908b9f6b97e8fb273257f88b9f6fd12e26d03098f88ea4b0999a7413b0d5c9fe435e249420d0a43d1b309f68bae5fa4d49cc7e12b1))))
(br 152
(br 118
(k 6 9 0x10a12da9a7ca336bfc80817ea69f28dff2108910a4abfe322a72d1054dd8e3e28cb91fe8fa6e36fd07a9b636267053d6728083ec6d7709)
(k 7 11 0x90a5aff15392c2484bf43fe1e2668dbd55243c7dc7dfa24a829eb3384ac420aa99688e87f9a8ff1ac7f96a1642075a0c4c909163ac74a99de44c43cccff050fa45cd5e243cfb7e92f4942a95278cd6130107e9d45ba552510f0511335848991325487ea5a894fd4c3ee32a37f8829fb1f1e22152590bfd1b146496870f237094d84253e892c44cd0944aa5eabb))
(k 7 11 0x7ec744651b9aa4a8e9251a51d7ebfc4753987919548f72ec54ac5faf513b13f277a831c9cef13e5dcd43dcbb4066a7aaa4fa0f54d53e1fe9d3d5355d98d0e2a4bb23a7a840d0e4a614dc244049d8e9510d72d3b445c4cc3d0679a75721fa8e84da0d3b1f10e4daec2671749e6b01272202ef99bb6122b240cccbb212ed7a882ae430bd41de43cce1209b90a25eabb172848858e92782c04424f58dbb6d297))))
(br 93
(br 132
(br 82
(br 80
(k 5 7 0xcaed2668913d87a4e27d6e224ed779e4399364b8b33bd0643c8cbfc8c9bd1655)
(br 64
(k 7 11 0x26ca916e4f0b73990e4d9330fd998eda2c8e9e6f0de3f49e21c6f0de970de671527e93ea71f2165990b3ba7a8d93a9088b2cc9e92f4ed23809de1b0f087ced064ed460df3b5989b1e46546646106b721619e324d9fa871664d921548ed225fa6fa9bfc4b84ea0c499991b13b3349d462cc9d7e8b32761eef)
(k 6 10 0x4d53d7fa1a5b9e443ceea993e58d0b4c5de42cfd26c44aa6421de853f521869354f49ac8c829da28d0f9ecc5fe51065548657f889132449953b01)))
(br 89
(k 6 9 0x1e32349c78c3c48c9ecee32858854f90f37bfc43d3a3fc85c3d4e46477cbc216b23f4ef9dc3cde7304d5e323a7a4e9783f6df234ec9ea5a80c9dfe87)
(br 145
(k 7 12 0x495454d49aa2443d3a53de2f524aa2880c344ba0485899a174f9abc4ee1fc9f14585a5cca4947fcd51243485bc5ea7d132265e25bd3a46453d466529ef54b87a9fb1b3fc929ea9d44a1c7fa369a87ac84fda988ea5a9abfc27c6f1de1e0ec51994ff0d25a8692a1fe6a7abc4378ee3fa04a21fc789bc87a2c43501879dc28af120e5e8fd4d2e9b)
(k 7 11 0x9915253a0477a6af126a1535340849535909fb537f8871364ce6aa9c6c3f50e9d2a6ffada2490a36939434ccf50fe2de5e8f91f77d8c2a90b78d3c4f854d025b77c9cfa12742cfaa34381de870f098ab68179cbd1f04c6a71f51c6d3697))))
(br 120
(k 7 11 0x53ec68dc2d0f12afd21f052c643e5e50c45bccbe50cf32852e43c8794b8fd048588b80a1f4f91c744148297ea65188e8439165fa292d4a8909467d9ad3e461054c9bca7246266568759bfc2dd0b4c8a7c2c95a168dbfc22d5227b2b4cc3e62256ff27695c3d0b59855cabc2e829f1370f27aa4bfc459fe0f3454ce161e48b87d3e46f5)
(br 126
(br 127
(k 7 12 0x54cb32a68ea764ee1e476474f0b326246df3539084fcc4c254d23274a32cc224dea540923136519bc28cce4ae5a4ea0d6213e3f8df6f1217c94a17e466750c942367ba24de48d5228cb348d42a707bd4d270b1285f21bc87598511065199d4b3b8c84a96250be495a4a98a96364acb34c616204a10834dcc52b2a2206aa41c6646ed)
(k 7 13 0x46d2e05550ca4a3c6df223e87a751b91885a3e16e37d161e730464bf4f91a168fa1e8114e2c489929db1b98a6c7d9da7b916379de3de3e54445a84329da81a290f05b92c1443d1f3bd0238c641f71d808e2654e891d052549e1a085cc4ef0f13b37c7c476461c5469f2664eddaef8da949492329c90bed3a12e48d3e9d85891d061a0ca4cca27f0ca9f8d8a4a751b4361ef5))
(br 123
(k 6 12 0x12e2a5f31d10d38a024351943d024951d11940a830d21b014e851c755227a928de8ec6d0d25e4d9e69d3e642a5216378a0a748dc861ef51f22028c8ed4d642a5152f9a994621d66ff)
(k 7 11 0x414b323a96be44065a8125b291238ec34475f31b09748e3a9d121459053c8939e41c50a50553518681de71378eea9486362a2a0c3453c15211234ee1b014ea94548f259845aa5f22a2a98692314a22e66a98d882984434c341246b1282a394f51e47214ebd49884c916a9529f227c4fa94f95186308553ced0b598a9485514b426e5b4f13a96c9646ff)))))
(br 120
(br 75
(br 123
(k 6 10 0x11342423e95d168259479a57452c8c3424eb0d0c3ada82a391342e8a908952174595c748e83acbd01619332d32f0b3a78ff2784cd423685a05473a90b44e3a05f85d3e564cd2f09ba0cae1ef5)
(br 83
(k 6 9 0x2027ac8c47485cd6124242ac05133cd8626a757accc424436c6c30c39aa8ef53ac6c23291c36121d44bd313b9168110b90a1b234d86f48c998fd27aa99192deb0f)
(br 78
(k 6 10 0x1fa5b91d77ae4f510f8ea264cdea8b11d43499a1e5bc157242d3328299c3dea9920a7aa3620a7ace4798acbbe868dcf52f48e1e47443ddf053d66709)
(k 7 10 0x3cae49b3d4899ea43c9f8d9f44292b829ea9913e16791c3dea8ea6a475df0908dc742aa36f53e84fbd44f9df35849d409fa7933271df335c8a1216121355ccccc32469391d44e672d1274ce6b093f89b2a489d3d331238e92d89b0c48c91c3eca2ae3fc8d0b0ef339ac24eb01))))
(br 89
(k 7 10 0x10b4247fa2c5ca124adea414f50e7098589ea86ff3d54f0f21e5c91d7f92b2570f7abdc49d2344c94c3d625050921f058089f43c4666a8e842cd64e48e1f098587ac4cff0e648deb0f53880bfca1c3deea3)
(br 145
(br 81
(k 7 10 0x186fd216809df1d1095883a93f09858969f4a722cc311e29dfe4f8ff0980cd48790f5395327e16f523a4b50d849864b57214e7d14e9b30d0a0eb1d29d2a1363e9d45ca12b10757fa9c849093e87f29d094d87d5cc066a51)
(k 7 9 0x4251b4dc2c99a2c999358496526661cd6027f28a9a88b7a8a29eb0f4d986b109f8d82da6c849093fbd61e4d49b3d516a711629d0d8785cccd0fb28a722d2a4cc4193e0d22fa7e1e9909b28e5b87a9c99a2dea9d))
(k 7 11 0x13e425370f22ca0916849868d8849dd2b26cf58782f9de772fd2b256f5999fc257054d4fe0ee5f9fc89a2e4e4161f010758d82d9169b3d52187a9c3aaa23fd0f9e851e1f3d54487a9c8ea6a758592d474752168fa4f3521689a1e44d0f45c1602a3))))
(br 123
(br 84
(br 124
(k 5 7 0x2e445bfca3861a2dff1d10d619721872d4f5fe485018ea1430d217ea3aa5)
(br 82
(k 7 12 0x596327ea1a9e886a7b614663a117333f4848a30cafdb09d66a8121b511534de120bf47d467513b0f8688910f84a4e619d5fa44cc30e6ab17e87c6d372168d8a386a6e752269d8ed048e8fd9a855cd444e1f0d0ab8ba4e95bf683011e626c619e68b0e63baad1321)
(k 6 10 0x474999e67f884bcd3622c7f61cd44d91d61bd443553849394bd0d4ae3a14689a6d090fd406dec34866a21e95c3446d199ca3a95a1e811334ae8e9ac85ea97)))
(br 78
(br 89
(k 7 11 0x10b4bc5b94385c3c234854b92f43ced3b846ac492c051eb923a7e849e1a84cbc436830f4087ed06024254f49e42a510258a42479394252197842cfd408b79856f4125697ac52187bd48792b96884875589dc87a9e8649602ff)
(k 7 11 0x494a0bd4f3043683094752a1414861f094768a21f217aa2650c4be128ea8a9b2e5e69704e61a929fa792721da8ece545b0c65022fc84a1e1ae26b71469b21efd21a29e7228dfa71a0887c24a1a6c8797ea31564ba5e1cd7ef39094124e90c745196f25117ac8a3a0bf602a5))
(br 124
(k 6 9 0x3fc87a028ec847f9132a21c686ff9ca3a2a30d4f496d0d19879133fc969ff4380a146193b46dfe3fe723fe1e28e7fa863afd)
(k 7 12 0x21e80cb4619ea5cbf42063a4d60287c244d4f59088f2fcff404a1a669dc3e121867f9727ace440c75012869dc3dfb691211fa811c49093d8b9171d0e22148b7ec04d64047109ccd55345d0226e03090a0c5c9cd4d02214e2fd3aa94119849eb0b2327ac4e7244e3a44e0214a485ea5cd0d13878591d50108f132429dca30b2025390143d0dfeb3))))
(br 81
(br 82
(k 7 11 0x1c429a047d846d0abf43ca74124a4795621f3b49e1a2b647c248b329514248b2833321245c9cd70108f22f1f3fd2719e724f8811c4ea24b1747d331255cc9e02ed09f3c8d250449e829091f9cbb4e23b48b408bf4cd0f49c5064e45996029d)
(br 124
(k 5 9 0x9b1478da4646e3ec32e41e4a152d0f94bfc45d3387972237476183ab0d257fac43fcb927e36ed)
(br 89
(k 5 7 0x42d2743c85bfc2061658bd43fe1680a1c5890f8588580880c5ddab9)
(br 75
(k 6 9 0x205ea6123e4f845d367587c24849ea46e3a26c43646f587a9c43d360ff2745d1f6186525a855c81d64f3510f4d9355ca16130123693849d033926650c06122367523f016186140480a0480a8572ed)
(k 7 12 0x87d44538eb0b0b9a3a1e42d057f9477791b9aac430c9b40896a15730110242d277fa365cbb423c8558883768852a4859da6111eb123a7f4d83abb44785540c0586204ed2c42a4ca7f255721db192fc771947fa4e870fe3b433c7d01a5a1e9b0ea3fd627688180b0c21430e6a7f808a2c9c614e9252153558939514a5a728bc9493cd5dab915385bd4db23)))))
(br 153
(k 6 10 0x224b182cc5233e42429d91a6243ce6f509730832d544bcd6021843f8f54bc8d3ab908b3f87ca2d6246d4ec310946d2e45845d060246c8b448ab2028f1f69722d3aa5)
(k 7 10 0xe61fc46916bf61c6c29e8691c3c48d3a11d39c24c39387330e3626291c261f1f0b929506212973987a94b1726291c261e15384c8c539ce370b11747c848eb2324698c3d361fc975c92347c4bc9d8627430ccaa0917272622750da0c3d4b01)))))))
(br 92
(br 99
(br 118
(br 126
(k 6 9 0x126a312d1e64a3293182a7c24d363e5314f859c152e8d20a11b175988b9948d24ab191a7440851256b35888da1c2ee122ee36514166295)
(k 7 12 0x27d2325c7f89b2f89cbfe463d52e5a4651362edeb2d235f2911fe82a1a434f5368934ba7426ca29b522515f22344ae1a889398ba7566f724e0a327c9baa9d44f91b49eaa9523693cd4da3bcb709d49c6d2e1332f4eca1c5d662725dd0c25c4caed2a3aa6c438f63f89f3a92b2704d9b4bb3a93912abb58cd64709))
(br 122
(k 6 10 0xc29d13ebb1fa484614e89d4b4f13f5095890f10993895215fab15d8a922eb113a4b49d3aadc7da35eeb310f5d842cb562f9)
(br 126
(k 7 11 0x4062f1d11740ca494c148bbe44ec49c7cf78ea0a082cad669394a540c6fb918932ce0a9d2627c84bc5e52252fb4e8b33e5ee8d1353682ec6d92a74274a39291b7da2e8510e2eca2959187b9f63de2e852528ba0a9d087ca51795a556624a8ba15f2b1)
(k 7 10 0x21259ac4f70995d962799e22a4b77bcac3c50991a6c469321ee99132474eb0922e2030f16ef74ccad66234b12565fa644da372545c4c9630991a74949765892e2c4bb598852a4f11e2b1468930fb0f26709202b4a129913284acd3b05))))
(br 93
(br 82
(br 126
(k 6 11 0x2571d2128dcd41664751b77bb44fc04ca3e4ef2cc9f508599024ac247d1deed28cec3b646426fa1db0b42428c6ed287077a061246c77c25624e92b3bddb05)
(k 7 10 0x434266363cc844061aa893d4ce3646cfaa91e63be0a4ca742829d8682cd331d1320da4ea66830d9083e9f71d13b37c3552f71da10554cf44443ad050154c766a13249d0f4bde71d9082d343979dc3b8772ac9c4f92f2470f3ba6c07787d067679aa61a2748fa4e49e673d11b47e829ac348789e4ccce2fc971dd0a1c53b1d15f28e361d64e46d2799bb5df09))
(br 118
(k 6 9 0x216b306fa2be49184a8ee4fc8e1a132977792f2169ac8d670906591a5677841656b33bd3a4ac2168dcad0eff0f925e36ef236286462561b66b23438b382a7d2afd)
(br 126
(k 6 10 0x4ea7c16665949294aa049888527567050f728cb32864a4145093f254abe44a8424a29524b2b08da1d2a4ea130d9188310e37a1443a55664147ba372520a46d0592a55f2b1)
(k 7 12 0x928b3849d43c64a8487759ac43bd2e9597e990f992932848599f3251ee78a6656212513e4974da5407727cc2f925cb3968b3788ef13377a5cb38484cbbc848771de95a661eb34ec144f84acfe990fb42493a16994ea7e461fef709d93c242752b859530f598589533309b96a65f2f5))))
(br 123
(br 124
(k 6 8 0x26ca53b40c29516285489334ee3a2771787bf48b8ea22e95d44a586861c6d0f0a5b28c31d45dfaa9)
(br 89
(k 7 11 0x11af510f2c5ea3fd177e9da49c4391f0b10e27a8f8bbf54aa308d1d43ac45ea3f43ac754aa90ea1d56e1eafb46897a8a7722efd07545d2930bd5620738794147c5d4a484478755b82da3c979592742c92a34ef0d11e25687bc52146945858735bbd5322171d25e42c8d3bc349cc5c4356e859177ecadda9d)
(k 7 11 0x952a42348111746aa5ea22294c3498a1a2ae562362f1d22e95bb52a970952424ba72939de1a48486a3b0913d8786d3b6728ebf62e26ca324cbf20c971e48d4e81f6564862f1d22e619172ac1b4ee1b4de75a0c3552a5)))
(br 120
(k 7 11 0x879670511a2668d829fc43e0a425ea750751ea991eab19187eac566a304cbd48da122352705859334743fa1e99c1602970434ef3aa7e3a468ef0fe51c35620f53f9470d4c877933848fb050f54153e2670577a652e2c482c244152e1069f5192525705216f587a65669d)
(br 81
(k 7 12 0x77bb44089a94f49e2e9f76827c859a9b5632312625442a4d0221e9382832a0aef0ef559274fa55da971da20c20d1e438de1be1e8558acc4f6668da524a91746d0f58917049995224f89127d2b1b76be427c98c3e7aa882a53f3b2a3171de27ca98ba4e020424ae818bce477a2f1d07938a7c369df0176901485054e822e8321cda5113e87c1562a5)
(k 6 11 0x23498c14f929427b318288b898c14cf3322f1b7c87ccf54a12f1721298c1616930429fc4ccff354690f52c048b9012b317528b32960a9d))))))
(br 99
(br 122
(br 124
(k 7 12 0x76a7c3e85b9f5da4687d06f3b632468934ccf320cfe8507f42aee5a9128e99a1a4cd1a3eaa49984ccdea908ba0b333791685133549f65b0f02ec650d0a3a771b8cbb50a4b4b73e88dd1c97a66f325a99c3d1b15)
(br 89
(k 7 13 0x3c44391f272a96e1cd52152f724f0916e8b8688bc248cc55da1197fcad0f7ea5487a2e44e6a4d448976321ef175488b86895c6515769271ff2b45c9dc3dfa8506f3b62a7e8fd2a86f22afb3b65a25e87c551651c4588f17e2e455db2b22f0f7ba344bdda22a4ed2f84a444790f49d065f308691174edfa9397d169d)
(br 138
(k 7 10 0x252fd4342770945e1a24c837ea5421cc2244874584198488a2cbe9d13b1d65aa389393822e273b1f7292fa29f2996bcd6e7e9f4999118b8fb41889c95330e641bee8e22f2f0ab22e261bd274f9593b277174ce1e5452d0c29d0be8b79a34959534cc95a66aba389120e5e2ed331ee8328e761272b27c1075195a362eed)
(k 7 11 0x7b8ed96a449988bcb5eea9424f11f686a128d93b87a2efd2748791b45d1343d0a3ec8d1f5521f448bb612788f73ed0946d0f45dfa45d0f21e8503ec3e5aa93c424dfe3fe368b93b5061efd24e7e9da49c4f9773525a4ee6aa93ec26b689))))
(br 118
(br 132
(k 7 9 0x8bacc21d4532a6b23091a7cbb43877a3265225231520a27727448458bb9dcd64649cef2dd3b16e77ce4a7aee2a7d1233692359873448894f93348c8c93e4ed6e6d0b793a2491acd2248c9788791acd7695)
(k 7 11 0x98a4659bed01414f93dcfd2467e9f24b451c6c8c97e8b2325fa75f67ba0b15098c65239c93a2470d065216731948931177230faf927421e623bc5dc66463bc8d465f2918d8989a47d4ec24e56872ac21cab428692a3314ac6436a5659c15faff))
(br 126
(k 7 13 0xf746c59c95173ec98a2c494fb98a349d0b32a843e527ba2a8b3ee6295246495177c88caed664ad1a117451b5154e83697723454890f795acd2a8708b3ee628aa4620d3145445c8d2a4e9a42570f12b7ba531b9885190678ca5179190f7ca2a7d166177232cca08bb9aa252b09)
(br 130
(k 6 11 0x11945a3696c5498a349d12d23649cb79694c5b9e254ada96a3424e4e778654ad6e9d8a9f41b65a2a49d11af159bfc96aba1f44bde66d8a96629e3b97e7d0bf93a3277a1c432cd3b09)
(k 7 11 0x15909922e565fc4491a2e22e23013dc5fbec194fa2dd197b87d809297dc4c4bd3bae9de2bb27222ef3293b21e323cd3348d3b1b47d12688a46875fc241deb31df154e8f11eeb324a459223ec54599250ca910ca7d8aa762606959a7497a4a89869246567cbddfe07746522b327648d7e4ee33150f38c9271dd19918478e6a92dcef49c30a4f1959a56130d)))))
(br 93
(br 122
(br 124
(k 5 7 0x4b4ed2470d0ca5fc6c22dfe8da1a22c2f85f8d86f3993b7fa165b0f)
(br 134
(k 6 9 0x213272830f0a0bf5fe4254187d6c7f87710942a5a6f87acc939275f85995d45cee1f150854c8f143cfa21e7d4ea361fefd43d16768a4a7cbf43e1323)
(k 7 13 0x12742d1b43c7887d3f5fe8905fc6c9d3fdfa3fde287c8d150fd7fa9410b3ec8de29f0f1878892947ea1f237f84e9e34f23648de30f1fa3e9121bd4a91bfd521faff07d8aa748a8a0bf49d91bc53f2b2168a9e22149d7e9093c4fd3790949cfd09d91bc53e25637a16fd7f83f4deff3c43ba74116774ed261eb3)))
(br 82
(br 126
(br 130
(k 6 8 0x11f10f95a3e1df272131fa9a04458fa77a74126494f8288de93959f31b1668d9de28f2521e8b3b656ff)
(br 157
(k 6 10 0x8721e7783bc8e1b41212769f215284a049d77838c261b1910e46d2b2470da0859bbc43be50d8c9bc7c92a7791648d3e4248b1bd66a113e959de3b454d04ef13d84cd5fe233095061a51)
(k 7 10 0x77d053509322e56ff1de86892bfdf221a7f9444f9fe84a866a42d0f3fc5f93f1b2368787d22e4e22dff2b2127f8718dbbc919237fc3682751fe8da3249cff59876a834546c9a91ba0c9ca08ed8cbfe562364aca2a7b237fc65f22474111684c661a87)))
(k 7 12 0x11b1de9d24a8d9054e85767693aa482a75170d152515f2544232877f8ed9dce4439e63b442d0f414653a465234586bdc43d3d458a93e9da17ea91f676a7c76be4ef8d8459db2b3bd3a217252a65197eed11613e8776c9e1b1526a275de1feef152779f4195de9d829233fd1b13b8da4eef7692726a97c6c41c8c8fa3691a1c418439953a4289b2fc9247d460ee7799432c65221666f1de1f3b07797bce1b09))
(br 118
(k 6 9 0x13a0a2ef8dbf477a1a91832a7c4ebbe2b271f25984acacef10e28a572311995a46b32462567612a518dbe5faff095869de24e2454597c362a42d2f0877fc8d6709)
(br 126
(k 7 11 0x2052946d0d1232892b3bd127c966950ef8a87759a7446d2345a4a4ea6c868ef44887c3495275670925677822d099aaa449bbc10f534188714526959883aaa494a544acd43e92921e4a84c36460de49c614252a8759843c9492a55f2ff)
(k 6 10 0xf10b378bfd090f722d221668b3ddfe26c0ee4fa46324dc8c12f48c650eb384c343fd098689f3fc27691c3d2f3b8979de0b095990d0835fbbc9b05fcbe1a2232777c262a9d)))))
(br 120
(br 89
(k 6 8 0xfd1ea7ea2c46a1a7e885235eb0f12b43deaf71fe84885a7d0f7a89121ef546a8c929154964e415fe3bc91a1f0d4161248d2b13245c9c5252295bdc1cd0d4c9414153b45c3dea9d)
(br 138
(k 7 12 0x7a92b0d045c8d8684bbc4acef6183f9223ec4c244f386c252a1f491a361f656c37e87bd1c911d446cfa9f13b45c3c0c64ca3cab27cfa4cd4f30d1a2ac8d88cadeaa907f899ea8481fe267d0ea4c8faf5425521e7250fb130faf54253e2b24ac8b488fa22d37132d62dc87cbd2345bd447d27ac96e1e75997a4709868994953326c9790599c25de9d)
(k 7 10 0xfa236c346aa49d0c354a5630ddefd0fa4693a46513213270fd4893f1b43d521199a90f8293d88aa656f543421f254253a133495de53e6a91152959deff152c37e8a31fd4743c8da1e5193a9f09922d3b2b2364e9165194187c35eb23)))
(br 123
(br 84
(br 122
(k 6 8 0x43517112529673522a7ea5a2cc3fc552d8692d236fd9ad1c8691753cff9692f53ca7a447f8a9fb2b2624ae2a45cb396896acca4c561b0f)
(k 7 11 0x1f423c95c6e2e8d2268494a9d096a449ac252a187517c83ec4c48b0c4ec262a4dc8b9173b10930cf997ce42362f350bf1dc6f369464ae1f411862ca9143cf384c654b0d0f9428b310f98be52a1f27d18645d667ca444ae373126259a2f099a88d26c9ab0e2a045cae821bcbf9a9d41466a5048b95cec4368246d0d9ac5d4afd))
(br 78
(k 7 14 0x7fcad133cd1627679a267fa2c8c97f09445413b4db0d05fa2c9b44c3b51640a1ef52fc5c1258cbb6723f68221c771063ce324e51a8b86a947ea2a3f420d1f159388b3cc3b672a0c5d4a1193b4ef2f0ee32a328f8492b27284c6439916b713242e1277256fd13992a3295bb5fe4bc4b522338b74725e50e5b0f1171d5162830f25a914c885a331576cadeab3)
(k 7 10 0xfd3b4245db15040ce440a45da23c2151e11a8cce4de817ea948b8479ff3943d163b91f43e2b0d036c4c87cee2a1ff3911e1ddfe917691f43c9da943fa3ec313943e860a2779d919a9bfdfaf91ea5289691af511a52bf48bbb51e12289bb49b8ed29c1da3f398ae87a1bf5feb3)))
(br 81
(br 124
(k 6 9 0x43c8b89f8da1e45ca8ac71f13f1b22f0f9da94afa2e8f877a3f1999847e32918db0c94a3e929da8c8ed4955527c8fa3292d1e3629e1eff)
(br 119
(k 7 10 0x43c87c6c4688d47c9c4cc6d918b185999a3e2ac314b58e461b636ff262598ea49d1b4cd0f1567fa24b342c248a9669d06f919098b8512c6a9a86a3a0e4e27e3651d0128e80a3c9d9988d9bc91a668f2761ea5)
(br 134
(k 6 10 0x3ab0d0927461a12853d44689d3a8c34250a30cff4266a6d13a43e122450f7f92743deab318649c9f43deb1522e8f84f27e462449f8d845c648d93845a2f1916756d4791d061ea5)
(br 139
(k 7 10 0x5293c2953746e127a9bc2464e7a876a4484c05123d4a98a848c9d6646c6724a9ec9c4953d93c054a8f2127a8a50fa4653d52a3c59a2a4654a41a764e9f12948885416125051b7a9194154127a92c6d4b0f)
(k 7 11 0x46d1f3fd0f2168fa368791b43cff36cc43fa3e4ed1e145fe87c8c619ea87c540b3054788dd1dfe87a94122438faff274da1b49d91a2a21e8dd051908193a37051454a9f10991a167f884d6d0b216ff2169f93a1eb3)))))
(br 141
(k 7 11 0xf521298a6ca530c7f9ea22e7322e9b2668b08b2890537a4d4a1fcbf0ea3fe0a6f61cac969238ca624ecef45eb2424a548d1510985a3f319a8ff2568c97e3bb0df2911363e515489153e49dae28bc8cfa0fa4322c530a29352a7c4aa0a7f93148e124c48bc8dea22c7311637a4d4b0f)
(k 7 12 0x7a9ff631eb2d275091f62124ea1a75919fe424f58ba2c235053e94a61859b0e5a254c31f4a58487d2953a1d44551e3fd673b1532cd061f4c395c14454a54797f1739891c3449c5c6194b0514b0127624e2e82c549a852a3cbf8b8a582ccd17271ea7f8779f27d45cab1f2ff3388292ba09f47ac5d3a09d2ce7691926a53d424d4a7ac342ce761d646ff458b329459bbc91c36130f))))))))))
(br 118
(br 90
(br 128
(br 117
(br 99
(k 6 9 0x588933cce61b2b2a659a872f0995f93324d1e8e847d0e1b2707123d621649b0868f9792713a52bf45c9329b5fc8c2b50e47a6a93852a1c8f25ca5a4dfa2e4f921c10d4cd14c27914b91afd371f)
(br 89
(k 6 9 0x4b494a5a95d5d1f132568ebfc133450b920626f9469139acbc8695a958a3126b99a82250f390b9a2a7448a572d468f1297291295ea8dfb1f)
(br 94
(k 6 9 0x9b9188112e4d64e9d212f189cbc2128521299bc6263f64644c4cc364ebf07784a5626b0991845c364eff1fa2fca313930a6cc612e4e52d4d9844bc9e571f)
(k 7 11 0x15784c8d1f28a47e72a8a3423cbf89a4623c872b4bf8f98c9ccac9592b7f92e4789d5fc9c4e491c25fe1e4bf05724cf22653aff939dc4c5294262657cff4e656918592c458bfcbf93a2c18c3193345c765e5d4b12fc23463479732f9192b1292665f1d7f88f08d3a840dd6522050e17e479e44ba2d3345899391362e65b2b0f2338bf26cb99698e3ef9))))
(br 132
(br 99
(k 7 9 0x11f262a98bf49c9c588bb909639784392639a245b87549a964f430539386b4848fa1d2e45d1f49d4a2fd2198ccc438895e88750c86a6c86c9d3229421c9ba1a9e99908a52744caed7e1123ba1c8b12252a3d6323)
(br 119
(k 7 11 0x49c5c4e4978bc2c8f92147d2f4b27642e4212f4b8baec0e7179888522e55cfd989cc8baed4a10e73838489424c9cc52932b90965c92139974284e626572a313a47d72874bccc28c559fea9cc51223cbf10da1a1cbb02a9dceaa32768b52848d4cb90ba43ced2f27)
(br 89
(k 4 7 0x3f63e42d2f13d2b616ffaba8c389febb)
(br 94
(k 7 10 0x1bd1f0ee7f081215621dd3225c4bd2d42a322e5f88ba3d1f2fdfa22d6e23f3123f2341cff3309b918fe050995372397854d37237faec4b96212e774886b116318e68f0c65b8fe774c87e99445afd422a68f25c8b0e6b70e6619fc919163998d1327)
(k 7 12 0x44c2765e5f8bb49dff2317e4e423e735725e8f97e33d2c1eb574797f27518a510b3f54a6f24ebf5d92f44c50a3e8723e47a8d2e2ec9749c6f24ebf0fd99a4e8f45c5c8b83bd0d4a45d76297134b82fd163b9ec4be26970bf8b9162268f2fcff3ba964e1fd573c4aba5c2929997aec4b8fe4788b5f949176264ff433bc9e470d)))))
(br 120
(k 7 10 0x11344933311ff231862764e52c4b93b273b92345c3412e812aab228662123589644ce0f294889395493a4448c4dc4ea21235da6d2745cc532bd0ff51891a42ff5dacc12645c9d22089266631f133234d84ccc4b30b121d33237f889262a8a6572c7)
(br 126
(br 92
(k 6 10 0x9711ea317651acc2cd0e41d464ed1722e879991d45d7609147a63352464498c592969ea064eef2965f891a1c9cc5d4ac7)
(k 7 12 0x1de9ec5c5e9671f23e77c8416677a04bd5295694cc4156a344a531d094c8c4bc7e962f483bbe66c3047a44a58b8484b144a4417e7344a957a0be4b912911162aca322d122ca95df2702fe1654c5fd8d4b8fcc53622e590a5d263e2fe3a4c53917b59263211212fce6155274993a254ac7))
(k 7 11 0x3d4a526c7c8919c48b24d4ab10b39484ccf33148e7226df29121645d2316f0b4d8858e898a46911168ea964e0fba5d84afce5fe50dea8911f3fdf217ea521a59a444dc74ff9183ba4410f2b3894f4bcef3b92d448935fa949692b45aa2ff1268596d42ea6a19530b27791a6e6299)))))
(br 92
(br 120
(br 134
(k 7 12 0xf715b1b98898ab418d5b1b0878dcadf246e0e17651c8c56c9c3183aa4c913bc6ede7f0c74d8eb3dc48c9c48c6cee13b2709527526eb1d68290e4ac6c49bde568f07ba6cad3189915a5da568d4a84ed2c26613272464b9f23e5271b0be4b9f2f73b98f2f09125448b1d3649ceb46c59bde5646ceb838378f93fa54c756c7c1d6221ee93274955692f28f312631d0f97b9d72b25675c9d32bf)
(k 7 12 0x126eb1ef3124e759057b849a86371f11b8f8fd5451b98c1c3de3e226eb3de56b32667b83f6629acac9aa62638d8474c69b8485197621cff232671f2631b8388f91f3fd545552b3fc44a383fd465626c1d46321ebea89fd5b310b3a888f26e7f8d8a89fc8d7bc7626f920a414ce2cdee262f74253219c7ba129109b48be4759357c9d526c7))
(br 132
(br 93
(k 7 12 0x2664f1dc5fc5cb30888e2a5639667cbd48392349dfe24f435f89b15b430e2a51661635fd0d2798a665f0d20a244792062e25ef92ccea2767f1263a8e6379330e6319eb3b262a4cbcfef92cc974c8790de4ba054aef)
(br 156
(k 7 9 0xfd42d4675c7c8f91f5187ec7dd6b331c1fc979398e5044ba463611738c1c9395b315193d1fe2063ea375c3413d4628c934b882b1d6614149c6e0e20431d364c9073fc93a1645e664f519d497a4662ef)
(br 142
(k 6 7 0x17f172cc2ce2e26c319fdf31f071519ee2b52341cff0d21a17e51a95df270938b96631c99c5e3e1c61a4ec9ec6c9eccdde97)
(k 7 12 0x7f7aa3ef91eac70e24cc3420e7fa5a4e2ac8724d2eef10d22e26df259c7c4bbbe961f27f49c7c9662662e9789d5475875a8c7f408eb86893226122439031f7e93c2784f18ec646c2797f133fca18c71faa9fdf2146f923e897793147cc73bc639ee4e0ee38c34f931c49bbd2ead))))
(br 123
(br 124
(k 6 9 0x1114752d25a989315693307f204c34b8e922fd1294c55a4c6562347f2562d967518ec4c4b91b515361764c55b5d17695d16862229b23a5dafc3fab42ed3256caea30d)
(br 152
(k 7 13 0x4150b126fd44c5daa2a192b93a1649c489768742d2b1722e3f656b316613288a6c95bf5265db1c5da562ed2ba894b49d1d1275fa5e50d27ae88f25c5f9fc931575f9d6a32b25e14649d0d7ebb2964d92ba892fa2a453217ebb246221265f0933ba5d5b0d)
(k 6 10 0x10d23e2ee2e26c936381364ac913bd0ea29986bac1de1a12f5112e914691f7eacc7585fbed762948fa4eeb86847926eb6391d1ea8692e9110d97aed6711)))
(br 117
(k 7 11 0x14b8fbf45091a4c85dbecfd40c5c4890711afd8ba26b31fa7da0ac713207aa0f5140a8c799cc347f8952ce0e25b2b25b17828619271f2cc8fb1dfa17695a64ad0f3272a224cf33946e1b3117e47d1e11a9726d1f095959228f8b88f2fe1a11e8fa34fd59895c152f2fc4e4ad7ec7d8f11126226930612463647e5a994d896a631711f111769512f132fd1a2fc40ab44ba45faf9)
(br 126
(br 124
(k 6 8 0x2ec2634b95c4517051c74ce1466799a5b1f0a399891cc451c76962cca312398afc98a1d770723e17648cc51fac843cc496a62ef2529895a4a53148c7e971b)
(k 7 10 0x50a3f0712e8f94f83c5c48e3ec70918f9464758e5dacc25cbb49e2e48d8e18f4f18f1f5991f4ac4bc8d1b246a4c9ddf110a283a4e4b52e3fc43afd768d91f28cbb598bf073166a524cce56c7d8e2672b2ec51c1c31cb1aee57112c699c748e94b48851d7d3b5dc6ddf31))
(k 6 8 0x82a64a513252a3c919f2255054c94a9b25c17731176f9319313ed0d91a1c3fcaf9330d9886125cbb21df293))))))
(br 120
(br 134
(br 72
(br 132
(k 6 11 0x1dd1e22c2275f7ca0e773fc6c3fc8c8392e44d6e3e4971dcb4c8e6a3de872f12f1f0ee0d649a3e555593fab4f631c499dd2f27)
(k 7 10 0x4b96675d7c1171513b3ba5e36186770ee4dcc5157bcbc26dd659c7c10f1b98966838598c71f22c45c6c16636b175ce4438eb4e8eb1d727458989d66307faf88f93a2c91a0e4b9d6778d8b34744b96745147af893a4e5e26cad1dcb3a1cc5ee9911f438eb44d1644cb121c44e3e6f16e4da3c8e8b161855d6457d5b414c6267f8d84ae274151446ebf3112b42cd4264ad98d0deef9))
(br 132
(k 6 8 0x28d2f49d1f23e25ef98da4627a8f48d1f75c744386f2fc7c9fc75a1d0212a3fa6ca1a4e50e5e91a1d32ad04ca6ca1a1e5ebb)
(k 7 12 0x389542cdee2ad143fcc532ad11d3484dc878da85f24ac25f1b25ef79587f31cf7569074bc95afd773111b3f976519591f2937b87bbe57f1d4ca6c5692f91856a725993883ce42c51e2b4b13fbe6363e51d2b5eec307c8954cc745889cac5f224d332b4788ec4d2b133275f91b2744e532751022fc874cab63eeb)))
(br 86
(k 7 10 0x48ca45592647c7bcc50e75a2489a3a46cf79887f4d847d0f3175a643dceb898eb8f8f73ae56b31d60f69126c87b189b7b84dd4e12c706331d3610e21ca331c6dfe222fd2628d758b718e9b8488dc2428e3731838ab11248b0ca8a1c439228d11b2c91b52e621fd3250a6c5583fc6ceb1328b9bade26f9)
(br 80
(k 7 11 0xf904dc24f77cc7418df226d7a3dd66911f21f355488634a4991365bbe63b131162ec7ea2df22ed67070999883f5d7494a475976994a847dfaeb3dd661fa17f0b18675c1475bf4d34920e3ad1323707ba847ec68dcc5fb292625da657a1fc455d644dee10f558da6c3aec6459318dbf5f32b)
(br 74
(k 7 12 0xeb08175be43fc2abae3e23eeb59a24aa9661d7493e63e691d64d85724cd23f5f21368d44cc43f5d622c731125391a3f52624c8f4cbac46c937e8bf1167b9bc8d9ee7f4ca6e62591ee848c71132b3e4ce09998a6c2653675cac75936f989c747f8b3848b33e52b0bf1fe569998aec8d8893e5ee8487e91b22e0f292367ebe5095e9072427cc4d6e91)
(k 5 9 0xb309b339224c895c6d0929628e37070eb26c754cc4df21098fa26eb286f75989cc258f31)))))
(br 124
(br 122
(br 117
(k 6 12 0x12240a5cc70b2105226f0409631b1e6be584b1a88811e5512c4b22275f33a3c8aafc0de912b49731e5e5f8992c49147a6c2c4488e649cbe360978d91f2f08f48ca626b7)
(k 7 14 0x45d1b2fc58a468dbfc8dbbc9b9fe2249b2ee2e163512a2fb4ce2a2ac932b4136679c95a89098d7cc64994390843a4e5e911265dac636c70efa594640847c6cc708f4be36b71392a2afcc555297438d91b83a267f131555398dbbd222dcef222991de5598e9114b8da262731ba191b77a055a13348e0e7f13b4ce2e4844854b25523318dbbd7709))
(br 134
(br 123
(k 7 10 0x1314d93175a644d966a114b8889b4292912697d144dcc532910b7758614d8a5afd0226d4212e42a6d231d0b0ca5fe2dca1a6e5ebb0b750d0a22649add434c8998a8b11329121ceb052c54bb4cafcb085942976ffa8cac8e8a1d743fd4662143619fd022dd42564b4cd43fd4522ad)
(br 117
(k 7 11 0x4a976a32b49111e5fac423e260f28f588592ed2a22a5da657e3fcbf56a342fcb25d95a296ff176bf9892b88811f138d9d4ad2ed422468baed6244c9511e37ac5229b129475fe123298995f8d89cd7c3c962ff2fe56b7)
(k 7 12 0x4895aff12f137237faec12f3c90e912c58f1b03fa8d0246c254ff4b04da6546a18e9070fe779dc778ef83899214429327f25d3623c49bbc9c9fc973bc6c4d91b3bb1d220ef5188da968730cfe81146a115924ca5d0cfe24d2e63a455a246bf1318bbbc26e46ff0fe5b899166498ee911424c8a1266c6737796321c9108b18ec6a10cab14dcbd7709)))
(br 86
(br 117
(k 5 7 0x21e3640c4c89afc2350218e3644459a358f1f23a8a935103395063e1fb0910e9cc6e62ff)
(k 7 12 0x131262ff22250843b1d231523a23f3323f1b618a312383840a62a38fd2c47e961468798c6dfefd131889fe47499911a5cc5fa8a87fa8481103490997f8a5a86c321c8d408bfa8cc626f707f998554fe4c5ff4b8d8812ac1fea71b122292fd40966f71669713648b1c6190e18d4218609f4b43bf502a38f81fe961027f998a9a6aaf9fc8ac7e3755899170a3a5c7c43ccc4d8a150d0e12e87aac6ddf09))
(br 80
(k 7 11 0x2367fbbc23a8f89a225862a47c48a8b318d9130c695c6d6eeb23a2449acac195365bc7626f71073bd0a888a5c1c4de968dc46aa26cb723707236ef8e845a6cb722e999fe41c4bcb128d214dcc636ef5dc244883be368bc1d1f84877c6c5fcde3a3ac4dec67bc7509a48ff2c68492b7bc7c998813fe970708fd2e5616e4d90e51d2c8ea76af9472177c6e62fd)
(br 74
(k 7 10 0xf722247e2aeb1323dc7ebad031d1f6bb26652c97136678d852dff137b92d0cefd758c33fd1b1868113661bdc7e9513f50254532eb8e8b2a14a5c445b936eb10a88bdc9984cd2e2f8d8f73ad3346e3e52ca5c6e0efd48884ca421e0e26ddf1b212484878dbfd7731)
(k 7 12 0x13717010f5f3bebb1148849bfe731b050e22918da5a1ff5f146b6a6cb79cbac8da2257626f71433bd5588828e3ea1ada9b23eb73be730923a4ad1d8d8f70eb10ec7b19ef11272aac2452e571b8f82acff51d2c4ad55a5c6e0efd))))))
(br 132
(br 72
(br 134
(br 147
(k 6 8 0x26442898a3d332308f11663ab4774c9ec4e51e7a91d25f393ba9423e2e48d8e1fc933b843a4dde97)
(k 7 11 0x4bc25e5f1b44c3f8994dc8c4bd77432468391d47863c6d131febe0bb2898d17176b3246c79785da8649c6dde4b1322ee46838b73bd4a5986f2ea4ca728f758652f4b31365b87f83a544abbd2f530fe979de50d236381fe0e5116e77a9430d2a978d897475ee3dc24e96475eeff7585989b9191da1cbc83bbd7677))
(k 7 12 0x83bbc6385992f1f8b85590e8925cb377ab43f52a254ad63a428b893c5cad8993545e0e26c8dc1c23ec723e49a731bafa0e48666892be0b729a5c8999861cce0e9577cc47b9399787f23d312ccbb0891acb33ae5f395e86f2268f8b92324693977312ce4242d2f4445dc5c4ba722ec8552cb19272f98c6c2ac934494a24d2f271634ce6259c85def5))
(br 80
(k 7 12 0x11f26b0710e61a046193543acc7592e26c3190e93b0d1621c9759c3493a0e1fca322e2a5988d91b86a1d2eef2167e8eb26e2e13717838eb23626cb775a143f8b77587330c9b1fd474b16e4da5c9194b278684989751c6c8accc39926618bf52c9ddf1d26a598fd26e2e45d2716f071665ba9445a6e1a2cc999664ee0e7320e1324997b1b98a6c2cd334590d49a95debb)
(br 88
(k 6 9 0x31d1f0c328c9b98bbc4c60e14391c84bd0715292ac720e22d4aef7a83ba148391748dd695246758fe77877265366510e4d887529d64be0e3d49b41c77919c61abb)
(br 86
(k 6 8 0x42c98859a1c9ba4b1c758951d659a050e23eeb4dc5c4492e59bbc3d92e599d62467fa88b33ad020c73f9a450cfe93a1c22dfe4547b3fa6e630d)
(k 7 11 0x31cbd41c8b98f311028889e9cc9b98bbcf5075a8ce30d24220511485de4a825eb683a4628dd67124e254f73889348e425986c7423626ca259cc5de07b4ac84bd2cc88a42939318dbbdea3bc59121779943992743a5445d235f9fe4edde2c6591965e0591965f2390a6c2876126d0797854d372349dfe54d430e73b779c61abb)))))
(br 88
(k 7 13 0x31cef08abd58e31d1f1ea8f75cac7798e1ccab31d2a112c77a9233dc9cbae1a9105fbad2a3dd273ae1a3bcc71ee75c34957aaec31e6212a3fd12265272cbdc7a841526591c485a254ac748c8f8c798a1a165eb1595831e668911548d330d22244932f54887fc8ca11397fa4e13648a66470d1fe3fd2a4e438936790e6488ef116f74da661b310ff31c7fc6e62918794cc77d247f9de998abd57721)
(br 80
(k 6 8 0x2949b0f24ea36ef1164a9664c493d25defd2263191644e2e44c7ec7d66244c31864dcc4a5216b386bdc839fa8f8fd8b8fd598b717e8fc9e1aeb)
(k 7 10 0x1314da550d1def5127568ef42d1b98821c9598c6c4c52348c9e1ac712a44cc72cd5a136ad1365faec59897898779392751662918684ba4f0d45c85acc52d45868b326e42912edeaf718e31d494a840a3f172cc3de3ec7568b37a9394ac7ba729147c8fa469585d9ed2b93afe1aeb))))))))
(br 92
(br 120
(br 99
(br 143
(br 124
(k 4 6 0x1334b5094d499a5b250a32129baaa6a75)
(k 7 12 0xf712b194b49dbf422935b1c050b12b090992f5464a8a34cc9382a5c3f5623f4b74a8972451ab31fe8092d07551d8e167b8288ea569329584812b634d9672b14699ab60b3113e1e53605d4c97a9b9789aa24992f49a9d5464944d53e6513e55146ad588fd4cc8eac7092127ea172d4ac8c4a9fa256222c49917e7526abd8088c97e49545568754d9e61a17a9b1944d9d4a493baaa5612eb))
(k 7 11 0x167513dc7bc450523a938438b15ecd6461d50548d2b17a262a33acd617011feaca5e2347ccbcf792848af66a48c7fa17551fe23ca32ee4610656cec9975d0c54d321325b0da46a1dfe4b4f715b43858ff48dfb312167b83d90ebb0f643a45feb34ac642fe862c49f24cf22cc9ccc42b4bf51c9e162c44a9627f28a1d475a56ae92a7c515273c8a2a66132f9184d95b4342c4c9272b3e495acdef0d))
(br 93
(br 89
(k 5 8 0xf742c6f0870631ddd7059589511b4f12a992128791a7c4c91a256994153e12b1948c7bcad0eff)
(br 124
(k 7 12 0x24d2a469444883fac49f4a87f27d1a630f7979fe0ff7b9bc7f468ff4cc4252b231471b4f9d43283dd1b37a6c7f0fe5f98c91a7cea256f792895a0c7b0f69f2127f4aa6483911263194365641c3fe564f99c4be1b099187fcac51a7e3687)
(k 7 11 0x48ceb17e7f935494b25088da1e63072664c44cd4298c1e3609528e0e7510141ece879188da1682cc4eb1352229aa62751367f9d70549c1c3a87d4c50e26a7d5895710731bf4eb4ac8e569f2468d90720a589054ed1a41d23439de5e3ac95c1d7e20e75cac98a0f1b24a4a89b2aeeb3a9574393d20f454cc8d3f0d)))
(br 81
(br 124
(k 7 10 0x46c1224fc6dfa18d5b2520e8f8fe47cb1c1c4990e4fc6dfa47d1927d7a13f1f4955a6508f98c7fa3e8dbf5561fa611fd7a3dd3246499a36fd1fd3e9511fb183bc4d1f227452368392d2eb1b8fcd4e21dc9f21cfe11e431fc5ec7c3bbdd3620e8fcb44388f98c773791e51d3f1b11e3bbde3275)
(br 134
(k 7 12 0x4ea44ad0eb56c1446e0e42471275d6750ad41c93bae0a09d9ac1c5f89d3fbaceabd24a4c92e1fcad26646275090ff1b8383f93abd75a548d83ca132746d2e46d5749e461578da96878392313d41c7f1c63646e3f35247190e24ec9dd69f12342cf74790b4f9074663eb3)
(br 94
(k 7 10 0x1230957e8a2ab61241cb382c7c42d274f875c255b1312341cb34ac6480a32599d644d07a28eb41cea1fa972cc96c4d0720e4b967194a8859313fc4c4d88319c8d9fe0e59c7e0b530baa167591859bfd0b8c93148cb307580bae3e0de1d53e3fc8c9d89d99c7c3ac6e0f35)
(k 6 10 0x20b1b11b3ac2c8fa5c1d6373112547c8ca028f98c80a3e75b8c8c20b258d9011d63eeb2461d6369885c60b330ff3aceb1b8fc1c47d2342d3e42d231fb1f24685a7e6ab3))))
(br 75
(br 74
(k 7 11 0x21c8faac4192247c7f3ad5b0d20e8c8ee7e90648c5bcbc46e6249d1b48e1a7f47d5abd0ae3f898a1a535689b12d8fbf4baac27e875c355a7f5e91f55cac8f92b7bacc919118987ec7d057583fa8e2de3f138d87f23489aac42e26839fabd2228f91183c16669f)
(br 130
(k 7 11 0xf715a4ec9c56c6c3fa167e88d9fcfd568fd47c7e9653a2631323e934688d90799c7e6a13b2713575a271b86a7c86a3e49ceb8989b226b73f44fa3f0b3091f1328d9ee42cf32b2021e53e1e55b133f91347c32aaa3f44c9fb338fcac4ca730d4eaf44add6b3)
(k 7 10 0x85a26bd13346e3e4248fc6e26f910b898ab2269f8692b10f0711b137c895bdd6625f0712b7bc3424e7d4f9314352242d5b130fd4263e27cad899957b451079989f8d91b10ef92cc1fb3343a7c2a9423caf67a3e420e86a0d014eaf65f35)))
(br 78
(br 89
(k 5 7 0x24a47c4c44d05478b1255054fcac9a92d505254d53f1f1139292541656f7)
(br 94
(k 6 8 0x202869fc4ad0d257333fc1c1fe0a13e3fc4c5f8fd4fc7e5a17f275061a1fd1f07e8c71f41afc83a1a20cbf8fa7e6aeb)
(k 7 10 0x1070831fd7e1fa8898d0547bac46cfe1fa82a3c258591446e7f75a4c839073f90724624e0f1b9a91f445192322647588d5418d2a8997f25155939fb0523eaf8bf3a92582cd5d69f0773f89f41e367b849cacbf2567f11e24e995f9dc0ff519285bc9505a087512593a37059aa7dd70d)))
(k 7 11 0xeb130ad318ea18c7713d324d5620eb551332589be492822d7cb19a9322e3352823e6ab133aa7c4d63e49626b311f43513aa92f1d43aa7e6abd0630c72b4784263e635988dc356e4d54724688a8e9a9d53e2dc86aea7f3f44f93659cb459cd57a95))))))
(br 126
(br 93
(br 119
(k 7 13 0x589448da342897e1664ec5d3e4ad274ed170518da2f35588839177c966b122ebf4695441cf924d463e57e650949f4a18393b5993b4cc26a9e98ec696cac96c5caaa871b7c88496c3687f24ca29dd8cb398a5499a56166959d888a13454f52d8ba9449c40c66c64465a07d59c5d278491924e95c453b05)
(br 79
(k 7 13 0x6524695a0e7d04e8db2341d7e8d09ec65254d6469588d83a5411af98da0f5f26a7ca0e3e54659836a0f2b20e29e4c6af0746e4af92020cf4f2635783cd646871021b51a14a812443ad073e52253cafbad274099546294a15887d13a8d5f9094652a254654949198c0c2a541cf932a8c4ac7da574f96a12b343c5c50cb325699bae3249d2b98a0f05)
(br 89
(k 6 10 0x2c6468580ab518ba3491a164262ea537d3c43896c9420c7b4a91a234de43c66761ec94a0a931bc7ba1e56ff)
(br 124
(k 6 10 0x3fd0f1b17f171ee22eb1256f7378a531c4ac9598a1dfe09b2c4a5989432b043d8d2b235fc641fd624250e2343fcbf43a541b46143a96620bf31a554307)
(k 7 11 0x4c50eff0b1286323ae2206182a94828c6b124c24a1e62bf1d6143194054a1b507212a55fc5c3e93a0eb5fc444b8ff4dcc51a1069509aa1c4d57e465fe834e92b2307f4a926eb5880be879189321e2f4f0932468798bfc4065a4064a50e562468798afd4ac7)))))
(br 99
(br 128
(k 7 9 0x1274a5170f61ed3a5e8bd9694b1cc973ccd41e53e5195a28d7a2565e9842f5d7274ec94518a34b94b2fc5197ebd9185eafdd6650bf95898c8c47e4685cad0e42c18547235e85664b390ca4952b3cd162ea5)
(br 152
(br 130
(k 5 8 0x8fa7cad16649cac85812e6151ab63e294b324e574923e9388fd8e5683)
(k 7 11 0xad13e2355a630ad3caf42b4a246cb12fd1a10e5ea7c4bab4f33507fbdcbf2f536518872f53e56c9428d5a8e8b324e561627b9ccb323a1fe7925c6f56a8e762469f24651ab488a172b438790e6bf13e1e55aa35ea942c6762c4aa92b589b50e464795e8b320ca315a41c9c8e95a49d06972891b4648ccac4ec9328c748da3b250932888dcad0e5ed54c295))
(br 136
(k 6 8 0x3ad1b17f2327214b39759f31f11d969669192d09f23d4b3975bec599f20f3454753991bbc4994b919661494ac7dd72b)
(k 7 11 0x4144f9390a282d254a77c24f910e25d398293952c6482895416922ce4a276ef8494323e7fcec49e8e9cc1428e722b5d64e566f78c8599cc9728c51a0c9f12a58c8fc251b51859a5492a728ca95ee2947dbae0a61b0a04469f609747966a51fe2cca57ba0456897256b34a8872b49f23a95a3c8ea56b352986335124e4e63e495f24dd3b0b3a8a6f5d091a2f4351d3e2aaeb41c9c8295d2046d52ce632b1))))
(br 81
(br 124
(k 7 9 0x8f9098ba375514b1d12e13ceb23effa5a7c5597a25c45dd67fd2d3e2c68924a98884d563f4b0e297569544a97a296952963a48d1722e1963f4b296a3a871b17a2c6a543ccd3e61056c7eaa8c88fd5525464aa3fd1941c46d33a1bbc92aab1f32847d2e47e966b22e4663e8daa246cef46496a331faa9852a91)
(br 119
(k 6 9 0x48c9ca631f1494c53e8ea0327102588a58088ea949598ccc445014c646246bd45d2913191a2e4a6128799d9c26a9124683c04ca4d53126693c752aa1)
(br 94
(k 7 13 0x45d25142599d71f292a292e9cc1c948ada2a92296720659cc7ca183c248d8a7a4f0b13e56c6e4a06182ab484883308f2bf8f850a0b1f266a5c942cea59e4a1a2a4a82d4d3583cc441c7727e660978d91f93d644e92e8d90799c1459bdea6092d0e72f712258c9e2f192460c32347c8f91f275294b49c8399c75a9693a764a29493c962e2748ba4e47e5a552965087f4e9966b01)
(k 7 11 0xda489273ca0b310cb01052e77398f892a0b1f4f91f23e9f9aacc3dcde25ceb4795a3ec4d92e4050f1f0ce8e92780a3d4a11e9106f23e7280a956611f23cc31d11f848bfa8a22ad11e914a84650738ccc4269628b1f23ea5027d9e8b0799a1c47e1280d3c8ca4a2134b8fbac92c9d3f17))))
(br 78
(k 7 11 0x12e48a56bd09ca3e6e5263e25c8ca4b398b88292f4f3fc5b8974991b2995acc8f850afc58a3c9dc7e322fcaac7e2206395a3c24f2b47a4e2e465114d5052324651f20b2b88c5d3e4a52b13f1723e7323e41656975989112f2b42424f355fc057aeb)
(k 7 11 0x27cbd13e5997a27c8ab116f52df25ebdc4ac31c5d1e232635992b2cd86083a227f31cacb35b91f20e7f5e898966bd0c247e964664e634fa54295ee82861c7c61c15174a84ac7df223e9320c47c50cf526792549590745c8ca232b49c153e40429695919871f5e84fc5c7b92b4ec4f9234b4ac7d6697)))))
(br 132
(br 93
(br 119
(k 7 12 0x2644accc999338290528d320fa989433346d2749a5c519269d93112aa113e7599c1c4c95550d221272f0652863699a8cea236a32449a8ca4ceaa969552af918e50e1618e999dacc24e3646d276384c65f1b0eb27518828554a8f29712a40932254eaa30f932a8224f413aa4c939ee66a5)
(br 134
(k 6 7 0x91c1c91a2e93a7ca2aa2a5927a1afc28c7f91a4eff145264aa2cc993a8488feb12652a282710ab270b31dd4663c654b2f)
(br 124
(k 5 7 0x989312a9229b2622acd424499d0e2e4d44f97e3fd0e4650e36f5)
(k 7 11 0x12325ceb043d2e4699c1c4392e244eb37851c1c4d90b51a957e14a4ce0ebf4a84e9614452a9708c9c52751a947a9338cbad3f170f5297079aa161ef4f146488971ddd72f8cacc4ed33529d69193522eae85fa64aaa513bb093295988979eceb10e21c9222ebf9da96864ed4f14a4acbd661d665123b3a5f351324be2ea58088ba362fe4ea522eeb2cdeac7))))
(br 99
(br 156
(k 7 12 0xbd9a8932cdea1c49b52d6c1e54a4d4795ec8c528ad13649a94f2eb09d8c91f2cd23328ef2cc4da3f234c4ea0ea892cdea11f1915a525178c9ea869c442d1e7f898a46618fa6d4aa321a77a322328fc8c4fbac8c93b77accca11f1915a10e9dd25178ca1a712dd4ab10b33acea26cb70b323ea68bc644da330d528a52cceb7abdc49d4a5991b758eb11ea51e459a76322cddf05)
(br 75
(k 6 10 0x3aec256c7c8f891c348da77194042b50199bbc404ad52c7eeaa326a3290d464b74a8bd7a8a32625061a8fd8d5a435198e9353ac9ac8e032f1334651f4f888ccc98c64ef28298c7d5b05)
(br 147
(k 6 9 0x4bc97a4428e76b12870115a404ad97a0b3111e1433aa8e02868bd978a32544d4c69d5fc8c519115f8a32fe02464829c5114f84f8ae43a8d5aa5)
(br 57
(k 5 7 0xb126475c7c979313e5eeaea44519664a94a47e771d23e294b33ae5f01)
(k 7 10 0x8cbfc29633170ea989f31f1de166ef8fcec8f89f3692f47d22eb08f27cc63bd1f51844a451d49c6c7fa1620b3321b2f8c905515558b898d950514399d5424d4a599d7458f9194042b501a18a525575a8c34a1943588f95fd542fd2f86d164647c8fa332f09b86a3e2cddf3b23a3de2e4ec753e497bae3f4312f414c64c51f5191d49c6c15d012df1f1fe8609956a942fd2f2ba3e958cc8eba61)))))
(br 117
(br 75
(k 6 10 0x17a4a87c8ad5ec4c89a1b1baf9fc919f25984e632a58ba3c5987aaf4b39c87aa26bd5682cf139aaf6032f0aac5e331f1358989aa8c938d91991835d7d198ba3e9f)
(br 72
(k 6 8 0x13e4e5138683ac4df35525a47eaa8c8ad86a549c8a0c4df24a539869198bbd428c9f2e8e2568e627c59dfe45d3ea32324362eb14be7335)
(k 7 12 0x23e7f11b45d1f4f95a5520e8f8651e55a80d2c45cb38fa027312323f430eb194f891a3f0d80891c3517569848ca3e47c7a87545e328f0ea7f1de1a232ff0758ccbc11ea58cc7d6646d2321b1f2328fc5d3e23e9b11b86a3e4bd237a9fd7b3922e0613bc355a4349aaf60248c338ff1f25a999853e9d)))
(k 6 11 0x5292f5313949d4a4bc343d42b57e95448ae98527474465025ece54a23e6712b1d2445eab52f1711347d2ef908fce6861ff3985acc2b7395e89ca961a2327a8f585ce5669d))))
(br 117
(br 78
(br 128
(k 7 10 0x4bd8f191665c58e5ec949dc3428cbf86a273517e58a2624ea19660a4166a1ff052268fcd56625cbb2572714a589326d0995fa0b5d1633563849d3e5f943554ff132aa49c979ac7d255ecb48f92750e0a25d1f9a823e268fcad66287270934da6b1f6384dc7c414773dc9c89a3e5f817d3f5782cae1b45)
(k 7 11 0x5ed04bb20e8ba445992b5e92b2cd434522e1665ebd6261feb383892afe1b511fe4a899a7e2e5985dcbc9517efb638b12fc5f98e2549f58c9e1a3fc58c5c244bb97a3e2edfeb31064b976c70759a899c4e2e9f96c644195a5d92745d3e4bd6625ebb49c938c425d27a4927869e58e464fb1764793f170929649582cae5a17ec728a97c5c4bd661432b4ac1c59bd48ba4694a5693c36a311))
(br 72
(br 150
(k 7 11 0x1073e5190bd27cb659c048b8bb7c88d59c9444501639258b8b3465019a857d2f88d55257c9945998e4057a26c4d92f8ca8df213f1725e7bb1c5ba32b32f44da32f99292f44c598e2a39a9d4949f22b68f9776324f371865b93eb38c87f1628f0c68ba7e229509ac4d3e44d66639f2166aa9f71909997be62ef5)
(k 7 11 0x80ac58e28cb18b9015ed5483a2e45d472512f8c9197d8b313e59c660e2329f08d8fa32b32f60335046a4cf20f3751b66a0bd9aa8caa0c631d269b11e4f85546d753789f3ca8ceb0d17a23c9f868bd9790d2f546f50f54958e5ea2e2b4bd1d44d95a3b97a46566551b4af8da0fe8dbabd61af7))
(k 6 10 0x88aec44576af888aecea1075f28cbb82a6a9f049a32714453e5192f2229f5dc5c4c52ebd1fe8289f2ec4f976ff8c85fbee2226c9f16e4da9602c7)))
(br 123
(br 78
(k 6 9 0x2f4c7444828c35ece45ea5c0e3395e847927394458ea52260e65da445dac63249519889130bb0ee914696e85c468a21a29f1f88d0c95adc7f9f618eff95c6405f92ac69e7fc2e72b3)
(k 7 14 0x14b392f414a98a8e2ebb0a32566244498cad391318ca22bb52b1c1eb1728b0d4b85d85f25e8a4ac5c12b45d363b9b68b0d02346db9a87390db0d9292a42c4dc5d0d1464d9b68ac7988bb45c8ccac2570d9889708d97aee23452321ff0b959258b92525697bd61b395984ac64465432cd77252665d9438ba260eaa11768d86d15f291))
(k 7 11 0x12e3fcfb52c6511256859257fcc47fa1a2ec7ace632888fb434f54b8ef1defb43492a32ff918752544392a4956257d1f51bec256b30b25aff9883a91f328a34dd551949458946f512e468ca28d364b4971948d7ad15f291146498a324e3288882a4d2e2a2a324c4352711529193ed2f23288bbc92817e869f4e4bb8cbfe469d))))))
(br 88
(br 99
(br 117
(br 140
(br 73
(k 6 10 0x2fe9b905a8901245f22c73727cbc93927829514e62e9f27220b539382a96e23dfe5e5fc4e60a4795bfc4c9497cc7c49c93cad3a1cd6e215f28f)
(br 79
(k 5 8 0x45c2eeae8b93221c8c95ac6919114e66627499a1a0c45d27a99270bb938f98fa168663)
(br 71
(k 6 8 0x10518c4cca9bdce622af747d672b0854a8872a24b4ea0c4e50a0c7274ec0493a2a0de32a1b395290a2dc42ced2a91)
(k 7 10 0x631332669539899a949d8081cd4a7113b50ce6955d89994c6356afc11a2fcedfe97830a949da549c95a286554899417d228d8facc2b4489be5e48c9d8f114b3917e56b37f84a9650107da1e66ad5fa2c2f8964e484d0d2f319353d51543848c5448a34a1a15324b48b1237f9235fa5f5125a848854b4f1b0a5e47dfb3b4a8bf12247eb27a97d3a83))))
(br 122
(k 6 10 0x2fa7497cac44a445faec86a0a8ba7d01127a49214881865e9591793d253a51495887a1c84f311097c563623e2ef922e23c9f2b63709)
(br 128
(k 6 9 0x12f4acaa8fe212bd9a9fb230c6888f14e49cbee6a2732b2f5fb1f17e4494a3e91f4355a2470d24278c151648e5a1fa83132650c641afc13283a2ab53b27)
(k 7 13 0x1093ec455f23c4fd888fd84915273117dab47b9f28482f5129f11284a544fab5fa0634fafc215154f91145522891fa8aab5f7311394892346c93bc493a468dc850924f1124e8dce420e42546469a91b9cd84ca12641905afce432a0a48d1a99444a88f21e51af1958318febb27c274953f8f946a0d7e18c468bf1e31f31a1c9592791a2c388f1939393c51a83212788426871f4ad27418a8bc509919fd5b0d))))
(br 122
(br 138
(k 6 10 0x4acef2664cd7695d247ba2443895a1c4cd2b43a769244c444de168d824d0f2f9584eaf66623cfb3fc28dff574bd1b9dc641fe97d46763be6617f9da8c9ba4d338dbe44ed278592f4ed378da6709)
(br 132
(k 6 9 0x23688a4450e2e50e36ad1114f88b5691b7c92f599848b901859cc50e2e1f298d7e36bb12288931568bb0794f976711231115d2865b51ab54b27)
(k 7 11 0x16745464127272ee329888d1f5f31b02445f42a24389221c4f22050aa50bb4887fcad0ab38c8912ec7fa15f32d0fa28e76999f640446c5e8617c82a94296032508992a443c85d93e718c899a7cbe3fd0144a1662021dbe32910858caed2f45c10aff8ccad662669f11752aed011f68da2e21c8d88a447d8ff8d89f8ba15f321)))
(br 132
(br 128
(k 5 8 0x127127ad8ca89055a1acc9c853d231715a870cabd9ac8c286939fb232cf0b43a2ea5)
(br 134
(k 7 11 0x49cca8cce424f39329398ca443bd1997aec194952ec2563291599f22448ba4ebb52d0c454ca4bd7612315296331b12a1f4a54f8994892f24f435dc8c1f64626a8aa45f2465171471f08fa74fa20c774889143d0c8fa5f235988b1233ca1d4aad)
(br 140
(k 7 10 0x11522455646272838a8915999448dfa10e6d4f9232863be5eb35d835a252295135123154494322a9aa4428caa1546548a1d66ad127a189d2549321d7627650d2abb7e8812eaaac5d492248286d16647d2447d76a228cb323e76659c848a8c8ba768b2aa778911e6ba28679a4a1d5aa5)
(k 6 9 0x2469f24e7e92a27d7e12a831274a94a9f2229144cc4455122868321d6624e44922a307998a928752ab40fa832444894f2fcfabb98933106b33e499c54224b32963e454a593d255aef))))
(br 127
(br 140
(br 82
(k 7 10 0x4ad1b50c50d464ad175312195a36931410fda0cac9c9fb4349a162929cc84a0a73152722cca3a1bf646870a30b395a2c9fa987ea732b49c145bd163989ca44bb15a1452d5dbf515598891c444a4421ce2bb0813e5fa8aab5473b)
(br 72
(k 6 9 0xf73c44b52b3117620c99909e323089429e219642f925a13aabac66510e95908a3c2c196722ca65256a32b7bacc859662cd322735753d0e20ca3272b39d8b346def15)
(k 7 11 0x3dc9d27621e724ec5495a72fd0b342bc44edf23f4f19192f0ad51cee2a3c45d95afd599544543899cbb468235564ca0cbb1ee33a250a4549dbf52a1fa6d2569c9768d12b499764fa1446d3b8a9231773b7ea547b9fa8aab50f3104292b213c4fd9185d8774ec84f15992f12a1cc8328d0a4ecee2a05da8e9542c841446d4abf426636858bda984495aa39dc566269)))
(k 7 15 0x1232724487d1f6a9a76591ee898a93b1770b4ad6725082a9e3ba573917e959e451d1b9293b4ae0a8aa64fa2652a4ac9f20c27d4a791264193e8524513311167b92b3c9494e62a42c4e8ef3b1332b59848a569991c3491915568526771592bc4256793e90a4490b5290b4ad665249aaf499918b348de30113b15b1f8683bd518689ca2d5b231f62264a86cee2a4e4891132524aaa943429254c5fa8aab636f9))
(br 82
(br 157
(k 7 11 0x10b448899c92b225fb310e6518591fa85a256725272a4c34494ad2728dc3515469de177250f2778a38fab5faf921a7c859cac3ed0d45889519669121682a1abb9088517e46df27dc9482a1b3914645ab62a1471f0e659cac379de4aaec22d6651ab5fb19)
(br 147
(k 6 10 0x1418cbf50d404273238c91148e1a28250e47197e88693390d661648c95bf60287149495f6868fd8c892a748b80c5c8095a49449c35019c95322a4eccc99a8c27e3622d2595a4e3305)
(k 7 10 0x10d4048fa36fd22a7b849bdc37be51a2724ad3949bde3213e5f85c5c42d2b2733307d9593999a16422b5390db198a90b4adfb0521a235193bdf245e16234436731942dee20a8d10a9cc6480bbc59d6f99c2e4220a97c64ef2670b8a91f1271b2824e47988cad0b11f2b8f936c8dfa87)))
(k 5 9 0xca428aa4ea43011011f49522643311558c8f112b198688580c8c2264a988f18688dbee3315))))))
(br 93
(br 132
(br 134
(k 7 10 0x75c648cc1ca1c5c26d0777c6ca19452969f2fc9aaa27f83c8c8a89f3bd4b27122439361dea3136911167790e2a1fc429cc9aa86870ef32a45f2063438fe77d8ca589ba2c8e0e1c443923193bd661de514e277232779bc418a2b745c28d4538a1d4b2f)
(br 119
(k 6 9 0x52c8452a764dc5c49d4b531334bd4a8a93383a4e9d12149c90ace76ff0959893b839317c9554653d22e28cc54b1b)
(k 7 11 0xbd1fe954547f922459434f89f2762ea51fe8b9174fbac45c7ec8e9e2765e4ed2f2461fa879dd3dfeb317a3fc4f8859fb4540c5d4a13591af5d62332f11997bfd670122e24693d0ca1afd3a1f27f27e36f52324bd664ed3310e3c4ff5ec8d1b9a87887f1355696f98a1dff232aa286631b7c9355544cd3e4cd7f4546e2f07)))
(br 117
(br 134
(k 6 9 0x14a6d3c49124e13c54e732b7f88118d7e45c8a87d78c8c528fa5f8a998cbf274f9e426a8cc8c8ccac9092b88a33274f92b233230c7275fa7446437ce65612731a0d7ef7)
(k 7 10 0x445172429d1314f642ff12ba485083fa55e32b13f1788c1c7c80f3274fc453af512b3e6220b397a56ff13f2790c04af8be49d174f97e256bf24695a2e50e4e9f4e89f41de212649d3143cac97a7695be49587cd5c9991a7c3dd0e54d5f95812a731acaa879dacdff19))
(br 120
(k 6 9 0x11913e5e8bd80a33232369192327e6a1f4a12f49595c1c2863613d4a9432311b43c960e21c4ac43ceeaa918cbe490a4a4865620efd91887406162569d9a41173b43a4632b3)
(br 126
(k 7 11 0x3be0a8c9f28113b77c6c9885f8cc9c0deb345c9f9c9171df3b22e778ef9da7477c6e3246c77cedf2a524a0a192c6c262a18d84f53156846cc53d4aa1e47077c83be829314298d4c7c85ea0b5310e82a4e6253d672b2564f5f25ec8c11731908877ca5658dde2dea52de2565a8759cee32ff)
(br 138
(br 127
(k 6 10 0x12513b9288b3de629924a1949b86ce493a7643493bd6474909f858ef8d89aa7d0d2cc992f6462542461a90a2c9aace77191258d90d3d5199185fc342cea2f51224391659c6676f9)
(k 7 12 0x217254342fe1af921b190779f68b1de529e4f78692f136ef8dcc41f650c864a46e621df1b8c8ef2fc27d231986c9c7c90b598f92ae93a771924445891931466575749d3e779e61a19498bbe3617f173bc4f93324b275f9df211664f90d5f93377c653af5))
(k 7 10 0x7a8132f5a9a2dff2105fc353643449cac24e57197f9b420a7fcc642273253d48d9033113b198b85fc843b9ff3903ba16424c4ff9cc661aa525e8ba164be3242dea1214b657197facc8ba3646e32065a2a461a2570d12195c65fef9))))))
(br 117
(br 72
(br 134
(br 156
(k 7 11 0x11f5f3188f1fe768b9f418d0e21c633fab4276b74d4fa1fd5b151353e8319fd5a8506f458f21bd1a8ca944696e49d172330913f1baa83f93e6308f319673b2362cdee8745e6a23e63212265177bacc8ba7e2a65)
(k 7 9 0x48449c4ac6e6af115a790f590a6426cad8d83fcec23e37370ad43cd62af909f9389da54852664211faacec23d2a42cd5e221c990952149947cee2b1926a0ca9f1fcb70639dc650a2333b4c53210f192831f1fd5b09))
(br 122
(k 7 10 0x13a8b9088aa13535e8a1a62aaabf1b7c9fc166999088116e952ce3245cbd2ce1210a10d322dc9e3fcdc499365550e2656e57498d45553fc6df32f212545f251e424088bc44994ea7c889099a9092a69daa3198b84de2e8dcb4a8c55f28f)
(br 128
(k 6 10 0x21c9996a424e5194b4789ff21598f15e9214652d7ca14206729688facc9f272ff909f2a513a5689f328b34281f4ff533e48fa262b632b31e29faf890a2c485fe8face7612d9ca12ff27284bc57b35)
(br 140
(br 74
(k 6 9 0x41a3c47878be6869a98c25a555fa78be6863fc7ea22f92227fcaea28726e1bc9fa9c5c13dfe5b88122c7353859dd44ae2a96a12850c65d4b32891741bf51f3b)
(k 7 11 0x2cc9f05bcec8759bfc4f9667ca3cf113e8514a2646322b2b22278d55f210a3e54631a1c99273174f91525f2110e9dcd4978f19dd54789fe7bcac3ddfe319353fd0e4c8fb242ff9d9372ab538bce5666508147c4d50eff598ff1ff153c5f2ad))
(k 6 9 0x4448bc2484a2a196367f9e2f905baccf92f50a20f093e43e5fa84cd4485fe4d51f153e8f910942a047cbfd5a424849f32d0f9425fe479452b31)))))
(br 78
(br 128
(k 7 12 0xbf4243c4fe5f92b465fe4ad2786a2c5161a1964228c8c98d059a8569ea794644295a889fa874144b65690a664e41428d0e82cd5e29f26a839fe4865e26b198f8992332d3f52126af195acc4d4fd1eb21349214c832cd612bd)
(br 140
(k 7 12 0x22d1727697acc2fcc6425168b966ad1fe909fa0b2414ff33c85511ea61ae8952fc7bcbd1f8a819c835451e8b939571fe6711e5fd65e32b11549cf147e5621d2b49e8247d6f2568520b27a1882caca8a3e49eab17998f122a78a2e6a9f)
(k 7 10 0x27c3fcfd4152b2b17e95893c153f0d08b3f88b5f92f959474ac3fadf4329210c5f4cc9d3ef5093a653e28aad8b859bd449dea9f0f593ab69249e1a10ef522a45dea82d24869217aa66571120e1052ccae2201fe0b11a4cad4203cd262b2b5687d1e49911e3f9354f9a61af108f8ba1a4349aa4699bd53e1134fcd48f93f1723e063a19fe460c69f2fc7f9ac355b09)))
(br 79
(br 50
(k 6 9 0x86ce48d87abe65a46d231f31f849131eb1b2031f90d0c968f5406422368fa1df24e5152021fe1a858490747de33522a788a59c92322f39a893d11f43cd5437cc649ca4278901248f513952c66a327)
(k 7 10 0x11941e0a8110a466130d13241e0a8cbfc3e50a8f3c49391749d1e26a93a33152470986884d0dfe48d2778a0c294e23e8869e27d838529c6322928f3fc4d4faf14487cbfc216128ac3443bc55a26a8545447c9dea79))
(br 86
(k 7 10 0x11b434f129c8d9e213c3c49ef928b174088486378a1d7a3c5671f071459f222d7a599091e349212bd4342131f2784f328cef943bfc82909278f1424c622a79458918f544e5e8fc257a13b45a1c4288578a2abd12f47e127ea2a44d1f7898df27f)
(br 128
(k 6 9 0x23e93ce50911f3fcda1e48f91e8531be44865e8692f7892f49d1e435217fa2c10a6f23e5e0559dc65fe28a551193791e858facc9ca124e50997a1a215097f87d21265215e2bd)
(k 7 13 0x414fb31284a9c64f540c5d0d26250a1a8c9eaf91fa1e28f2163246accbd12f08740c7df22850d3d57a20437c348c9ea8f8b848e1a7f21a8ca0eff1ea8f4587ea324261a3f5e31f0713f5199d91f3dd0eff21a7a8858ca3d6683))))))
(br 81
(br 120
(br 124
(k 6 8 0x31a450a8907f4f9194899420eff929063fc9ac35224f9f44353d4650a4bc4bd1f43cee2a0853e923131437b8878dbfe4aad)
(k 7 11 0x849f485a0a21dfe41e128913e1231940647212321fe84a16024662a4e50928485c04aac644b6168cd2430d09809433583af44c98627e4e26b0127cad84884a329112f45ab42b64e9f8a89789b8f8ad3f8874fc260f0d202568fa4652226a91c64466af0b47e12404ad10e8d11985bddfeb3))
(br 123
(k 7 11 0x2ccf92248a966449171371f3fdf3250a58b97a59c647f847c65154c62e2321de72a5277158690d10d9da9486c2446686ff7c88f21a8cc24f503095c878c88ca1e16ff59a0c529171feb33e4fa22b392cc47966890ffa388f3fd12f9928ff1f28f0ff59996324544dbe44d539465f2424ff599961a2cdea911093ba2a22c1099c9bd4a818b97a47c4590d44d193ba147fc55f247c9c815e734343bfd66ad)
(br 124
(k 6 9 0x569571f13b409570723e83a3221e62232912b58647e13330839f66292a321f53e47d0923f3b09e2971f42cc55b1b09f2b63e224a10ae28ab44fc7d2583a32495191123ea7c5866a98ab636ff)
(br 132
(k 6 10 0x27c8bc1c8dbbc77883a7c99a4e8dbbcfb3128445cef2449f4289f2728952c6410b1b9a8a58b3a2c7e2e1079ac6d2720f3377ab48b90747d17399175284f9de5eccc8bd150a17a8513e77a964f01)
(k 7 11 0x2ad1b9893193bbc30d27272ff09f3ccc4fa50855a373124aff44c8428a3993b4b2a90a41d8645d4a13b23224a593c043bc23e2f3b5288da3e91a0ebd1024ebbd86484a0bbdfe0ef98bfc5692144a448b8872748f77a964f19)))))
(br 123
(k 7 12 0x3fc3539232485ea4e51986a4445a2ead1fe7a9e23d47f91e918ccac4ae4a3fd092463244c3c5114e4fa84a0c4da323b96e91869b44aca192a32569ea8b8f11ea832b49ca32918692b1ea915e97c9c8e28c92b7a9198b88ca2c91232848779ca0e1aa510997a3e11995a2c837f8ad242f51398ca132f10b434f590a121ea52a0c912b632ff3b9130fd0ee917fc6424632f511948c251eb3)
(k 6 9 0x465015ec242f49f8c90986c6c406424057a958849fc9186c9c569164653e5e9132928cc9e56464c315b0915a4f91948c9e1b152565e84fcd4899ff2b0933f9870d8dc1cb3))))))
(br 120
(br 72
(br 74
(k 7 12 0xff1f075c1e521d71f2368ac4df35511b4a5fa7c89b2b612236f94262626675add0b3f48da133515758e532b2beb69557ebe60f311130fe8f83fc6d1f9abac56c9eb24c5f222b414d6130d2267b8f7144b34e8c7146569444f9fa972ccd63fd7719)
(br 86
(k 6 10 0x10921289cc448d8e4bd767b89793c34519ee25c93a128cc347ea32f9358869f2873dcfe8522695aaa23e519279790b89d4c85cae6242c979593fc9e1a25f590ce10e63cbd1fac9ae3315)
(br 134
(k 7 11 0x959368c909b08fa4ac3ca130726d192e90b49d1922c54a3a6e9daaa49d0b9892724e7d246a1b1c97aee8a30cb313f4b4bc59bde6a552c23887b9467d1f2759c672751d628ceb848711464fbac8990b26cfa978d87d11951c5495a32f92cdee85)
(k 7 12 0x10b26c9a96185936a325e2133551c1c8a92b264f9aac4c425353a92742cfd8a82dd3583ca41fb318da2af9aaa84585598a8ff9a92f14713aa81538da264d5ef59b09fb1526aaa9d5431925e3ae262328fa17535187d4292f232979ac93a1c41d1f0eb8fca519217093aa8e6b01))))
(br 80
(br 93
(k 5 7 0x28d0512f399363fc24369662f8672162ce6a7d8390580bfc4bd294ae0eeb)
(br 81
(k 6 9 0xff30ceb03ebe5fe2268f6187f7598c9391f41dd6831494364e85893a66bf6193622a5723e4260e7f0eb3fc34454fef943ab44d60e759191fa693a8599d6839a49982824cd61301)
(k 7 12 0x4fa020a679569fcb73f48a8f7a28da46cf73f9f456a030930c43505958849671347d5a83a4e43513167075b90511f95c85faeb0a2a7b1f759ee9b1d62031330c83a1a80baeb23ac4cd867fa4e465fa45555435d72b0c39989793929415d70134a129d)))
(br 76
(br 128
(k 6 10 0x21aeb0a331c96a6290baeca8518e31d217f8970fa98a8e2626296c4c10c8b3ba565f95a4ec9dd705)
(k 7 10 0x464b331c86a7423286c9d461157fc650d63850e3e93c35d6830f989a1231c959889728cc78c8a31467d4249b28a24e83d1e6224f059cbae1a9f085cae624bc97c2491bae1a28c9512f4ac249ea2a144b34abfe32bb10b8990b49c5453d25693d16267f43915415272ddd616c7f0de3fc2495a32ff3ad764c498c248ac649d887918a2c8d3647c98a8b2375c358ead))
(br 64
(br 86
(k 5 8 0x9520e919d69b11911f75c2536c70fa21c8da6c8cb0d0983887598869e447d0d3fc25d6a3)
(br 128
(k 6 9 0x20a75a9c9b1d65d48589a5c899d63fd133aeda9d26221641e0a493e88b2ea49e7305116a8a14d2a3025d66874bcbf0eb41eea59ccaa39a897136eb28d0b09)
(k 7 10 0x82ce4519295d90744c5dc6c79988ff3ac5d8bb7f9d70744e9284a543de6aaa92a2cc953f52e6384aa0c849d54642483a62274a325566ff5dc642ac9ca6cea419d644c3fb0d09256eb4e81f60f091272131f9cbac8351821c91a6e5f093ad770d)))
(k 7 10 0xa727c4193ea32744d4ca13e6542c644e84b94e9f3e89d0ca3ea7cbb84853a7c38a75d70d0974f9767e8bb8489f2edfe2ec9f13e8513e5d9c427e62fd75a5441c515192e20ea37f933263450e285a8e2631ca324649cfd4194642c959fe26974388ac644590f076188acc4a48a398c4c51c7c8da3e91a865b8a393c35d6ad)))))
(br 132
(br 93
(br 80
(k 6 10 0x2742465e4fc6c7e922ff1fe244a71fcb707fb3a6e5f0d0b77f9234cd3e48c7ed8cff071fa52c0445e62949639787f1cc86a3258e62a38d8a323273998971fe4eef)
(br 72
(k 7 11 0x14103aa8d2f7785116e853f47fc1d2a56cc42ccad7fa6a134ad52c043bc77d3ce629693bbd3a53c3dd21b4927a0d0d8ef5050cef274f9277f89396e7724e5b88749e86ad1671dca29b979270a0944831b7793b4bc28e6a77d2e0f0d1fe83a4622ead486622a3232b33b05bcbd061dca24bd4e1a1ff4f12e3bcbd661ec3793ea52ce8719)
(k 7 12 0x12a82875a469b328ef25e3fe4e3f87f77c34518c748e8612aa359c65023ad2324e654641fe86f590842851bbe5a26e0a3bd073c9f48c8eb454a53ca0aad18e8290a3090525ea1c64b62147fadcc71fca2464ef41cf29507f289053089f24eaf9fc51bbcf2f59883ecb5192421bcff4386f3fcef51a944ebd60299)))
(br 99
(k 7 12 0xf54e4ad11909b30c34828614acc53e4c48684a94a79416626156a641467d9c91529458ec2958c8b0933630fb3986825e362837593d8c1f546267197bce5ea14aa2a2b4122aef24eb19d65187f9193949e870d1467b9315065ef52ba4bdea25e6a3de2b1956a44294d62964248c77ccc938c239d0d0e5f83d55b2f1ea52c841d64652877ccc8fc2d2ea34891928691c3499afca31279197e51cb53301)
(br 117
(k 7 10 0x9f2b4a307fcc53e56a6407518cc28a9fc23e919fe1a9756a844d6527f9354e85bcb53250c043f9fe8f8ad1cc4d60e56bfe6244d2113a8389d899ff358084d96f2f27c5693e7f7a856bfc83a7c4b91f3793e9b1eeb70ee50d3e508f5454a08f335569fe1a91)
(k 6 9 0x83a3214f4651f278086b47d1956a444c63e83a329392725d5a29693cd602a108a92ea1568b2a2a2b66b19166569330d22a598b39c8979bc8f51bd522f7))))
(br 124
(br 117
(k 7 12 0x4950d4048ba032d0c74f97628e9f2ee4a2edea16e494f54fb1d1225cbb5084b5128580c841e61a7a8bb0fb63a245da856f1524a1fdea0ff398688aa372f2367f25628d371f39896a3686d0c28e02289429b0f786a36b77f83d53f431ea868569ea638dadc7ba6d8e910b390a6213f1b2aaff4891b0a38dbfd424c498b1c8d93151a8425c9b27ca38d8a37fa463efd)
(br 99
(k 7 13 0x90879203213f662a525a4c5fa8a8a527e42ff2024f8779862af5090aed01528f74548ca03217fa6425f154863252d2f0e256a8c449368cc8662434a8c64554ad4bca398a4a8cc6c50e1a8cbdc236b7929258cc85fe28d2f2324cd438b9f72125e50e423bd1951c6dea91)
(k 7 10 0x4d89b868a1bfe329113b3fc658c847e3731296ff4a88dbfd5a46c83a3e47e36c3094a4a90d1e364c696ff50bf48d9151ef0d0de77a631b528917a88ca4448a8486a32f723209151c6cf72632150bf5febb)))
(br 128
(br 117
(k 7 10 0x264147054cbfc828a9a8e8b18e89908c70b750dfe47d8e9996a1418f1f4350e47c8fc3546286424a427ca38fbfcc796a4443525349320b752a240ee5f9c4b752a665a28417e8fc95426926a829ea5664a890712dd4a16e65929ea0aca7e872782a66429d17e2844d6b24d692286529d14a4eb1e3efd)
(k 6 7 0x3d44c94344a9417e9952935272a57fc8c4b496a151225a45c15333109d48885a4622c7393a958e10734b0c4ea5230d278ca4546fd))
(k 7 9 0x133484a3069116a57f9b47f9869d1f6839fe41cfb3fe5e90a269107faee424acad1febb0ad34a8c9aa56227612b6a636a462af71157fa4e1867f9a5310ea7ba454646c9d484f72629b2442767695859cadee14e37ced2390bfd76fd))))))))
(br 120
(br 94
(br 93
(br 122
(br 145
(br 127
(k 5 7 0x3f43c9167d1619ea725766b670a94589a9e54e5a9333113a464fd459194d4f2b3)
(k 7 11 0x1369ac1c4c8f30d424858952c5fa1e4b3ccca723285a1a99ab87e899abd049accd0983a7c8ca86232917ea12515334849aa430720285d5c116b18c952fd4f943464265630b07d9ac1c5489d1668b58bf4bf4f1529aa727e84e4eeb5166692a4994e83bceca4aba9b8d83b8de912549aac6122824c8de84d0d0b1339ccd4f30f))
(br 127
(k 6 8 0xfa1474f94cec51c1c4552b42c36c6ea616a4ccec4c9535ac6d47311292327ec86761fb0f3de56b3)
(br 135
(k 7 10 0xfa4ca133b4ac9a9358d890d64758fd989bd359da8c1bd463c88317d321f448c24b50e64d8be999889913b210df2b75d0c41507454b22368493295212a315d9d896398be799891522d090ef258e71b3eccc47521a388c9e4de2129112b9c9e66ab3)
(k 7 10 0x4651577cac2c41323959bde9e14799cc5152cd3e4253326494acc84a6731266a3c55df0b2529084f85f12d4777c5454a6b219984ca669f266ef95c1c4549741cfe1470920f334f8b54243aa7639ccddf1b))))
(br 117
(br 134
(k 7 11 0x848b09fb414253f2341c5a93b48d314ad322d4aa24295a6a91a9c4aea28ad04f220e95a653a0772b6872384c3c255159d8f3474a89fb23152564f335538870952a89943d449d5a8409224ccb45493d9a9e44ca76825053b48c5d559569369ed0e131f)
(br 128
(k 7 10 0x1fb1f43d1d0fa2a54f351223e8a73489d54835adc95d4533152424bc4be6721838a9a7695a65fe87c1448dfe4765e087a8c5495a468ea52fd10e51cd63e2cc9d87ad447c3ecbe2a43c2a4ef2f41e6b09)
(k 7 9 0xad22a48d4e25254cf56aff17550d399e95b0f16a29c3e662a4ad52a56bf44b5314d8a1286959e8a4d151556c243f63e4a499adcfd8a8b34ce564c495a8ea75042856e7ecce421e50909d5aa665253184a566b07)))
(br 127
(br 89
(k 6 10 0x2a68715a778ad808998c89126a7d4f884ab47d41c2650996c648cc050f3b16fb08ad7e8a2bf4abcd60e4d602585395bd578cc8c9a9fa4d6028c8fd8789aa1def2b)
(br 145
(k 6 11 0x25495937310f958539539454c9395acf4859faad14f5692a16b317e8a7152949f4b54266b0713d8a95d1292a69e7d09d51a9c94a72b50ca9ca0f099ac04a789ec55324f4a31219adbd4e4d61319)
(k 7 12 0x2165f1214651b3f66a829052fd4c5aa168da8c277494f4adb18534f48da6c84ab6a609b98a921f67b1b77871264ad808a72133b2131b8cc5420ca4a7a952b6c627b1512b2da985253151c6dde54c4aa8a0de4f90f3b8aa647ea8a8da9e32f9042e43634c963849092122125a8fa4f4387d4fceca7c2d4707)))
(br 132
(br 134
(k 7 11 0x10707ca6e862ce761f45be864ea6e470f2a62cc4f4e64d90ef9a18ef4649b0a951c1c5a92a43be4466c71509112255ac89f1bddeb39d9191f49b232a1a1e471f2327788a9bcb7276761071ed5241c9777d8cfa27a8cc541bdde5bbe4e610231c973a8fc5a92e7c9bc59de6456465b2468a92e9d4d8f920f3520e91c650f2f)
(br 119
(k 7 12 0x13520cb322a9aa8441cba4551db093b8ca542ce8a1ec6f8aab482a022d4ad1e4999e94f1464f9524ccf66227b1b8a91512f8ad8e0e50c56a0e2b4999eced667d12f46e2a7c899599cc4e91527636456169b)
(k 7 12 0x11525a22a5d137232dec2951051f45ba56c241454e0a7d132954dcc44a8a9a664aade2a5984d96e957ccf44d96e8e850d0ba9a5cb3a28b326c59a1e0a26ca92de2aad15a122b74aa2a21cb34c4a19ac1c48d1f2a32f8a92f0873ec8c4be2a1f4439948787797a6e46839741630f4be47399ac04204b74752aa2891d3d1f04d92297a9cbe2a2ce6b19)))
(br 142
(k 7 11 0x5ac345ac041334f80c844051f8a93a43636a310f42dde86a522d48b7ca3295059c7e1a47d2b1533580a32f7122508a1406522850134a322a4990ef85a0a5aa8c34a56621e72f0a38dbbcb19e71f8a83cdee519bca1addf24344cc3d4f0673198f1f2327c87f4ca56469b)
(k 7 13 0x77a1673b191b42ea622de71511580a1ab50a72646a22d1b5ac84418aa8a96a2d5154ca1c96886d063643d0b09977c6e2a21683a3e6714243d2f8687142ddf1b5aa8c2a28ad6529204b24545396afd3487ead5f2454879df0d12d3090f458f348cff0725af94ca544594e5a90b508ad15a7d5482dc87b1c1d0b04398f6bb1c7c45c3d3305))))))
(br 78
(br 117
(br 134
(k 7 11 0x2dc849dc5b8ee570774f6461e66a565235043ccd656a713b06b5bd053216e6b8492b27b2353a7c4ad6f2b861c9cd64dd3526b2b538c315234a2c1a656a718727a3afc54895c4c3486925a8c51c8c3cbcd4e23a5c92b82c045f9eb154c887bd422e4ebf162164655f9732b6191d21f01456127f05993e95d64d25485fa04ac9a56a474a0cad070592e4febf4c90f0ff3b474b0c8e131f)
(br 122
(k 7 10 0x133130ff092124cc3c4596a172389fd8644d0f5391c998bf5a8bf2567f61891a2a7f2dd1d05f3fa57294c96449d07808c3af8619fcb7978fd4245a9332716e30e6b075f8fd22ca7282994253e6b24e29e1eb3)
(br 128
(k 7 11 0xa71524cc745c9217e85fa663b550bf8ead45864e565fa41d2b0a147dfb4934a12475095481ac599396ebf4cc548e850a2cc312b4cce2a73483fb0c998819590aa75486947426acc2a959959653230c95a4f414b44cc8573051229487ed254e43d2961955134652cc8f8559ea9c38966c3349332fc2c91f5fa9c5388b5fb0d521fd72166a1a161335)
(k 6 11 0x1072b31f14e7921e416262d5338393314e5ac7dfb494249492b8e8accac94c1c8fa562de0f498a879a0e04b539c657052571d4267a2522d63f497ea848384fc1507998994263eb9))))
(br 138
(br 122
(k 7 12 0x17f2942519459295a85aa3c8ca2c45986831fd623c9744f9192a51621e99aa54e5a9c427cbf35858a67191234cca3479a4a94582c4fe590a33fa1a359a56a1e54e283230d647ccca3cad86fd16646495c9d1e28d0607f28d3e48d854b3883dd2739a3c879468314687127a08efac9fcb299)
(br 80
(k 6 10 0xa90d2c30a72d4d220e5fa328b2d5222d53671232ac9335f86956445a46268e8910bf93a6a8c9df5961a13612528c9295f9197fa3a29e5fd1ca4ccc8cca480a1b3547586fd)
(k 7 13 0x11399a44a70bf899fe990bf5a89b2462625e9a97f2710f9a90f9790f95d658627cf384c340feb530d22186918c81aca3234e28b29c4346b23dfac334a121371d23aa730c2fcf72cc255248d3b3fc49d221fd865b9febf2327796e7fc1d330109b898a72d5fe8e816e5fc9cff8ca2ca4ad5221e6b12461295)))
(br 131
(br 135
(k 6 10 0x404a12448f851c05332469b9ac2480a1a133aca13353f54253b0c8689ea6499b0e0a4cc28666c39aae490a6a1870d14eb39e89a964b3809394d666f5)
(k 7 12 0x213199d85f8fef5465214b62643429cc380cd64648d4717284c7c7e9de0d25ca13239ac0696a30a148880877ce5433584845afcef08baac648285f9df594266aa16191f3f4508b78fc14508a161cd57220c7f1fa9a9dea30554d3217e848cd28b116c39a880a7323779adeb332923d672a08b91de4c8b2f59993513e8fc36120ce45afd871b))
(br 145
(br 122
(k 7 11 0x10b0994f91e59c043fc8f286b39fcef80d2c13f211fca34c877a5cb328d6a51d2911e59c05172727a51e922d447c24c3a18619fc9786c6c8c9fa7791d424458fd4b8c3164ff01b3845cd484a167ed9c61bbd1f330b9808a0da54920299d64e2474a1c8430c3f97e87414c8accd4868f3417e847a8629d66a3186539e6730f)
(k 7 11 0x1494241531d9ea84474fd7791d4c98647e12b926629c90b0dfa3fc99c266b191722e4a38e91d5a835c74ff1fea7122b50b25c8ca8c9364cd0f172a32b32f42c24478fe4b9460ca7f0fea30653f9761ec39ac0414687c754e2b26910e995a92f43d3547e124745392e3fd1c0ca8f1fe4f0112e2029b194fe53c3d870d))
(br 89
(br 122
(k 7 10 0x11342c9c9398991942c8f3fe56f71de0d28f3fd1617c7ba456a2167bcac7fa0c8593950dee9127c4f93d7f9df014cc9c4ad86a1885c9d2b2428cab7434c8a329c4ae0a4d5470b2429a93595bde7242dfb0f)
(k 7 11 0x3bc205465ac7c80a1a4d6330f053a13435090f28c8b21ea723a286f79ac26322d48ca3a99424829a602ff119459094a87b8f7869dd6a9110f3de1a4ae0214f0f14750e1e097a1c3e6af78cb0c51a1e7b8a31fef70b78ec3d0a14727256f72570f828ff415358490f11987bdd86b9))
(k 7 11 0x42c833ce1a80c748ca021e72f86c247ea0a7b91d416022570f46c4dbde1ac316e7793584895c153226b194ad86b9099a3620b0f95b0d7220c829ee594cbd421ea72d499425e6264837a8fd3bc77a02b71e69ac247a8f53ce5e7b885a0e0a995c882c6c8c87f86bdd875b))))))
(br 123
(br 124
(br 134
(k 7 11 0x54a9c15a7f42c24a1a6ec323a24656b504ae8a991514c8a995c4ed61e72f8483ccff3743d865d12b11e514b53f9f6261fc4cd05722fc8ea5a7f61d1c4ae8a26ca9a089da8c47d0fb596af38e8a8c752b29c54656b50fe4d953418994312e56a6c56aa6120ad5fcdd0f619bc8ea124e626b7)
(k 7 12 0x4f42dd2a28ca99e93328cb356c249e8a356bfc4263a0ad3f8c359152519bc3fade0ab92a225c5b9528503ed15514292a3a9fd720feb9284b715aa30eaa99e8951533d26ea48a99eab62b13286959134cc99a5499a57458e8872449ba8e8dbfc1233750b0e2b19))
(br 138
(br 122
(k 7 12 0x47aa49108f5492748c4cc31224c8909f50d23d5247497ced1b5198c8696e568c38d94723a49e8f6189a2c2b67623b3712256ca626c71274be021f46b488c71868b28d5b530fa87a5e2a4b5838aa459acc4d1f2b21623cff93a56b3)
(br 140
(k 5 10 0xf323679a644d84cd3d23131525092256a364c94eff12f79c24869662449950859d4d5ac3)
(br 128
(k 6 10 0x2d4c39aa444ad274d542488c326c91ac9a4978ad9392f9ac2444e5a54e7697a564ed6e244ad93a6422d46a992154e5e26b2f49de64f5272827127b218984d5e71d44e56a9)
(k 7 10 0xf321e79c4c2b27d89cac424ff46d227987d4ad0f3cc51a4e5ba4626952124c91d424753cd1350cf44b5534aec22527d0c3b8ab253e52a12ce922c2a927b59525098fab42dd0b51c12b48ad6775911f79a1f4189879afd0f0adac95954cbd862b497bce130d))))
(br 89
(k 7 11 0x11a5bc4c4adea36a421ea6148c2c95a3c4268a9088ea1a6148c7c959e63d461cd6863d4c30f1098f8f54d61e43c56c7c43d4f197f8ff4747fbd62629c29e32475eaff43e16a3061a12f39e895c75358090f265098690b49c94d0c94a4493a65eab5)
(br 180
(k 7 10 0x8498735090a56b982c0450e1e21ec38d83ab0d43045a6e121d586f39783ba8d431433bb0e4e13279c7482a82b995c34878a38590f2cf399990f23d0d8d8ac8c3a38a99a9de861414d61f3329e87d0e56f5)
(k 7 9 0x54d5b0920ab92168e90930e6b1921230e0a24f099a879cae3b0104d9dd461dd2b26cb925f097983b88a7f49c5a8fe1dd22425633acbd870d23661919476660c38c9de8628c8db0d439a897a4ea3236c386a56f5)))))
(br 83
(br 81
(br 86
(k 7 11 0x4247e909869eb231fa7a8f545a12426a64261b0712346d1f9c87f84bac3fcc33ac869f4f58d8871f4f53acff458eb1d6751f46d2321fe1a8584ac41dca99bc631313d6a69b1153e8fe0df0d4291ac38d86f2047f0ea970ea37a161243cff10f86c8c454c67d45aa444cf53fcc637898c1418dff153d4919fe8fbad0e20f05119a9c54369d6a9bd58679)
(br 128
(k 7 10 0x2864d646ff2469b246c311a3fbac8391541d538989b13941c9cc3e6aff07f43cd23abd64651dd68b11f4bc26d0b23869334bcff48e2a4a50b4bc3ac8dea1d43e836c8d0241d433921e21e4685a166b09)
(br 135
(k 7 10 0x44d072123ad15898fd1d661a860f490e25091b16683c24973d1d618d361f490cf43b9169b898fd18675cd60f3122a50d66424e64d9871927a1cc59a464b848849bc8d92c45a13234d8331bd3548c9e92dd659d870d1072cd021b4b33c9527584ce6a4e6476f0e286aa44d50b9c9f4eb3a91b10b4cd239cc2496f5)
(k 6 7 0xa146484a2675c344b9d63acf2f506922a7d7f886c6d8620f153f48d9170d75d1c869ea3e4f51d67cc36364643ae3e91c36120fb233ad171d))))
(br 75
(k 7 11 0x1132da1647ce7091421e490a863241602c3212548a93a8859527d56bd44589544d3616682d448c9e5863f5392a49906f569e5ea44c26d5a25d6450d1386a047ac8c2152a3ccd6130f23a09b4ad8d0b848a90f98ec862622644d524b7a9631432110f548eaf561c6c79879c4c8d8533ccaebe50c5488d2a4831313256c14429429511a1e691942752b67a79878434fd3c9142a9e72107946ace3eeb)
(br 90
(k 7 10 0x42843a8673090f542513809e68b17e26c7c8bf989ccb223a89a130d3ac6c425ea4d859a2aff22a59bd4599f3093981d4fb132124dc3501152f545c3c4063e8ea1a2561e21c8090f7aa348ea1e95a885fcac5f9ff538d8a907d58a6e12202869d480bfc79a562734791c3d16eb)
(br 117
(k 7 12 0x2a643e0a2047d588809e72b5fa6c2c9e60fe3dc555a2a7154160213c7754c8acc458c8c80a2b2b86882a47317aa648d85b3d51b8983e9ea7f588f522a4367aad3ca348482d9e64623b3d1579ed048d8f5a8d1c2c91f3dccc8f8b1808a89634716357869577ac8c862469a9ede69f02b4755f93f07999334dd531613dd1e262b44f9ff6121afd918279626927ca3c3de68b)
(k 7 11 0x3d44adea7915a809eb090ad849070bf237aa2c7f83e51531c4cfa48cbf4d88aab42b52b8ac344ae2a98bd58648cff1f28ac4d1623a3ac543abe4e71b0f558913286ff0e2c33d6a244c9187399bd427b0e360e6ff0ad98a7ac307b899861fb232d8e6f53c88f2642470d2da161215b093fc7ca0e8a87d4283e51b41e7a8a9f55b1320e91923568b17ebd5170f)))))
(br 88
(br 117
(br 63
(br 122
(k 6 10 0x22691a2c3e89f09987a8cf2a8893a467926a7d45d0441d3e1f5173311643d46c312f1364cd0e0248d5b09)
(k 7 12 0x15b153f50917256884ab62a284b926684ab60b130fd090a3ea39aae6824d4a9999494d613070fa618a11fe8aa6a7d4589924428d327d0c390ae65a2151509b41cfb3584c04939153caa220f474165a515155441f4ad2e5220f27d2e5472d1363e89b4883a9f4b951c6c48d5a8ba0851cb51b15a8b6190746c89a869dc7d3513656c8e130d))
(br 143
(k 6 11 0x2a4489273f58e872cc9a9fa3f58e20d529f1093395211a48a566f19c33a1d6a9b02d6728186a024255a12284a02434fa3f509508855c98c7eaccde2e47d152652b53ea3)
(k 7 12 0x3d43e94307519666f1424d850c052b49c2a4fa49d434745afc91a4e48dea80a264ad1b49eb62a4549f443552990fa50a2e8e9f0b5438954588122c5f9f48091b86ad5362b5013fc869666f5195c20e809eaa308b80a1cc797861a13017f848a1c4064e7ea2d7e41d271ea83bf53e6b12f4588b116fd2a57e3d4fd0f53eaa53f33)))
(br 99
(k 7 13 0x1192c645c048c95b09172848b9216ad89927424b915b650fa5ccd6032d172fd1472b445ad6265ca130d099968a14351940491ab2ad0ad96a4493a16459f626284a4ab49ac0445c65fe435194043e90ead849510ad586323fdfa8b1274be022455b097ac544555a246325461a22aad133197f88abbc8fa470d849334241fe998fcb572f9)
(br 81
(br 89
(k 6 9 0x2b51915a488a2a350b3ec4c8091642cef3ebfc82a5a47d2742c93bbe8223285cb532b90f221e793e90f4c90f4587926616f524e87a3e43d1f8c92715b1f77853e6b0f1199a9357ad5e1709)
(br 124
(k 6 9 0x2b456a6c4555a9123645a1a7d0b55095a3ebfc455de8c83fc6d0f868899fc3fc3cef1378abfd5ac304f63f051df1556856c6c56c7d2386c24968839ff2d61896c7e123bc8cbf666b9)
(br 131
(k 7 12 0x46c22cfb0515a27cfb2d1420cea93bc8ac2cfa19c3ec056aff26a9684b51b3fc2cef29687a3735a083fcd48f942fd3be66b92468587da096a21e7d2c687d04f226a97c050f45a363f42590eef4d4809ac9a963779f666f524648e1e43e360a17e9bc9ac3c1f4a133bbe66c323e4662a2a5ea45425e6fb194b43c7d238693d4a4509414a5eb3377880a66873d66b09)
(br 138
(k 7 11 0x61c3427d0f8990f61a122a4671528b12f3fe6a939df09809f422d361de8cc3d01618fa21e12a11164d9224350b3bcfa40448c650d0f2ef619494051947d0d26685bbe12ad08d2455a2470d41837a442c9d4794784fc2d2712784ab29492f56bbcfaf5)
(k 6 10 0xad15b1f3bd1940477a3280d94b523e80a32fd1098c88ca2c59e730980cd442541868fd17226e12172849d5870db285658684c356a07d80bfc1ae03090ea436123eae66a51)))))
(br 90
(k 7 11 0x1351de50c56030911e23e1221a7aa3e472722a435f2425157a8771f28f5588fa16087237a99c48dea7f4dc3c919091fe0e7c8479094d99c89a127f5088f2560ff5948a131541c2b27f61a12f9868a4a3c95c5427aa4c3cff077ac6c7c89143cf383819e6a7ec1d422472713661c3e1a143353f42a4fb1521230e1f0780848a547d2364364e4a5fb231527ec1dea8b)
(k 7 9 0x87c24c31f487916938913cd0f8490f17e87a2c7c88d9f62a7f61c34879160fa8b838338fe45a45092268488b8789f22e4e7d8ac0443c8b4c886a2dfa43c97ac27ecccbe20c37916235328f12746d0f4c9f62a07d999fc43e1a3ea2e0ef5)))))
(br 128
(br 63
(br 132
(k 7 13 0x2d51522b131ac455524c942bf152454eb4d95a1d70d4562626444d2e75a2b614f48aab4d61d68ac4d7e5b18e215465fa3a1de979e825e7aa32fe6b0b0973acef42889a769712f2323e91bae1a1de2b6a2992862a26c9110791ae483a866a871338a9312dd3593894bac97c56265249acbc4d65e6b12e4fa1c85a86548a1cbea611e23ece819aa8e46f5)
(br 69
(k 7 11 0xa175a1c3adeaa315a3ad465747eccd432913e41c41cd647bd4655191343c7ebac8397f33509a421d8e838a14351d0a31e8c736cc450955d62b45fadc4d95a4397ec728e2a41c79b0c48e9687a6c869278aa456a2dc95aa7277aa648998644e6616b234564e24411e2a82cc50d1f5d625ef50319f6267f9337ac1c196427abad464547ac1c7ea2aae9337abad7ea9)
(br 150
(k 7 11 0x22b136389f2b5d69108aad71328cfaa913e44cba27c978294628d0e44c5192e8737ae494828cfb135491d3ac9d9d7350872355a16f313ad0742c1573331462b52225c3aa8d7226c9712798afca354b0c4397e518a33e85fadc85a42a35c85f879ccd2e54d4663cc42b6b999947071725687d4358e51bae0a1f475ab43fd2744d8e7115a6b28e5bafc56a1c474e23ea8e2a99)
(k 7 11 0xc73ac83a2a75a8c518a354ad4918a3939d628e1ec30855c95210550952eb26ab910f37bd6661137a972a30e244deaa96189728428ce2989eaa95a88ead49890d75c14958e31510e2fc26e6291d4d2b5a9054745f90f15639553351))))
(br 53
(br 99
(k 6 9 0x10b1334264f5b0b52c88b348bf10d42a0aad5c8f584cc489a120f345c643be667ac2523150915687d2453e2fd42eb)
(br 81
(k 7 12 0x454f51873548924b916a4c8993488f61973511862823ad073ace441ceb37885c1ceb29187194887d22a914c90b10a3acc4428eb233acb35ccb47fa0e41e6a41dfa30cf522b130bf619eb07999150914fc8cb304793f234d522f593891bfc186699acbc244693d57f2775a2c4cdde47cef59897c64a9a6b2713593bbdea1ea9ad3c9a9353d6a7270754fd5e1709)
(k 7 10 0x109454b30fd2de0e84a4e25e5fc9d328b2124bd164c897a1c7facc26b2745afc22d099a9ea9f48bac28491ae69e45905434ef485322656a565352dc489137aa7cef849093d44d612a11534d4ef84a4448d099a90977ae66611a5bcbc2b5671f08fccd722dd3284a7dd697)))
(br 81
(br 132
(k 6 9 0x4d52309b9196c63bd44d837cbd0f3fd52571ea9a82a683154d5df3322a3bd0f1f1de9a9359891d3d429e4f9f48fbacd6470b)
(k 7 12 0x6911ec311eb926224675a0f353e8639dc8f20e3b907949f522262c30438390b4b9f5524d491bbc99c2d732d03ec564e5053b4a48a9d7358793b838a10a5bbd865aa3cae939778692735b9a9f6460fa9f2327ea3c7aa6b0f41c47662586468a8f583bbe6613147507ba9f48ead6161726f0eb96a6a8a9f48ead63e670fd3ae528c8c723c8ca6a23dfb33488ff49c989eb0724e2bbad528b))
(k 7 12 0x26a7ac2484ad536eb047dd691c2536c71225a95a4cceb54a2c7598643535848910eb3eaa49aa1a4cddf092d9ea9705aa6c9f758f54b43b93e3aea7094b8b504d956912a4fb2d22a7ac258e18e9b13e911d6a945c4c42d1f1024d49ac2543334b85713f1f758ff25e7fc4c389df3316a5c90d456131f2130b63a1c5a854ccd162d48b4cc4cd5315638911225aa8499aa24ad1349d3345aa5d6bf))))
(br 133
(br 63
(br 132
(k 6 8 0xa354d2315393a662aeb92aead918b3aa6ad8ac4c4169243e7a9889ea54a12b62aef2462cf235685bcc5239c882ace51cc4b3c8e1ef5)
(br 90
(k 5 6 0x51bd45089b98a1a0b2972a5eb510ff83a1a17f1d77848d255313d87bbdeb1b)
(k 7 11 0x21e93aa447cf51727ac3d2e6388a9eb2743d46791724c4b9639234c64f2d17248d31548a90eab951c6c488969df3148c46e0a28e5b075c83ca5c9f0f2a37a9053d51512315aabac3075ccb4838a97ac6cfb330a39f60a44cff8a8ad26687aa4a37a92b41463c544552363c36a22272b22691c344a95a5cccc1fe8aa7cfa5ca8c2e50d9184aa0b519884c626ad4362ac7968f515a868bf7aaa47aa8e3699)))
(k 7 12 0x14291091bbe5ab912e31c9f3bcbf51bd45f854cf5134b8219e6bf12254c4d8e474f541c839df1523a8aa0f752462a62a1534198a0f2d10d91a0e4d6622a62a262ef22af5999313d6bb1b519f415aef3d48f90f77cf44fc4d2e25c7a8ad23e2b136391f26b3126b23233150a94fa1ef525a9e9ea9a8f521f35989574cd1b8abbd47092c68da129c863946bf44d3d508c728c5fc6e1ab5))
(br 122
(k 7 10 0x2528b133a4c6c2dd5b0907d4f83ae823beb297568eb30c77c8c30eb30f519e438871116ad898ad4744887d45d1d7e187510ad6191d99c6c348e28b15956c25464ccc30fa711593e88b61ab4f2a91fe58443553b0a2d1b4264e2130d123132128dd4d6e28d0946dde99)
(br 86
(br 132
(k 6 9 0x12f49cb3c4cef1224d98648c4d9231363836a6c368b27d1e43e536a151848addd73721a47c86a3f23a88b0ccdde87)
(k 7 13 0x26ea90973e9d6038a8cde9b0ef5188d9174748dd61bc5b11737899f5522266f20e89a2d23410519bc9f13e4b5490e24f13488fd1fa793e4a975ccc9392716f134882d6c7a8c4d0e4d9fe2a25ad599396f131f28fd8495aa7311e6a0c35d6991de488bf44cef0fa989de2831b86cdd52c3))
(br 80
(k 6 8 0x3f422d1bb088b46dfab512b8d8f9b08871494a60eeb7eccc9391b7785fc4d2b0f33aed70da8a6449de709)
(k 7 12 0xa982cad070a91d7533cca383cd45190941e6628e36ef0b5a49f220e9f4c61241c41e1ea33c84da8c54d2ba89de5bcc53295043d3643cfaa98983890f4591b3eaa5d617f131133ccbf549469b136838b754682eb4c87992748a2c898bf44d231b5a851a6446c8b13ca311651d2b8dafcfaa9618839f483a5497bce130d)))))))))))
(br 90
(br 134
(br 88
(br 117
(k 6 11 0x8b4890191901938a724c80d7e568f08b4887c95245a9cbb117479588b93afc2789b3d4c629c8d93a8f9589ec8c9e91b2b49d170f12626c870f93e9228f3193a26e131f)
(br 124
(k 6 9 0x21e8b12b43d364e50f3e83fc7ca4c55231b26e51e4a54656f724687947566364d5257bb0c9192346d2f8a9ee2c74943c9daec51ce63f09)
(k 7 13 0x44cf54d5490f722c48c6e261947b9167d619ea9aaa41e67aa2c87248913cd0a49dfa0e661936590ca914cd648d86f2de7697a6a79c244ec519661e46c4ee8e8b489e6122809e687c4cc33d69208b4893643c46aedeb3b3cd5240445a4e9126c479de3fa1ec31225dbd532404bb3cc80d0487a033584c8c45a3620b0f246bb7a85dcd61307)))
(br 76
(br 123
(k 7 13 0x49d2b1869e9e6a1a572f1722fa4e2832f61d6c4f4618785f26cbf5d9134ae021c485ae4ea1272b2b4bb2e443d2b49a6cc38290b0755fc4c61a0446d2f61adc26cb78d93789a16938ecc4424c33297e7a88b24cb74dc5424e972e4be50456c450e17c778783bae479a1c9147acc2dc9b98a8a308a917292a622229ba2d0cea26cb78a93710f2b6268dcc424d362fc935ccaea2f9)
(br 93
(k 7 12 0x43c1fd464ac7c7ca0f2f0ef358935fa445f91b049c1e7a8ac3ce6236ef2fcbef5146468971bcbf8589377824dde4ac6d093fae44a9468f97eeb077a127f5189183e66251499fd2a0f3378951b5267f12b1d71f2da16755fa6c8d8a8c8e0e46d0742d7e2a2eb4263e4265e87)
(br 128
(k 6 10 0x10f172a33ac3ae2687a2c48d729d25e3ae3e28e47090b31de3bcfe45c8e4e758c34c5233ac97a3e9b5194b23e93bad7f1d043a4c6b5984d9548788726e268b98835927314ad2725649d2b49c3dd705)
(k 7 11 0x1273ac3e6268e972475d751226505d71b2a6a08b33ae3b0924683897599d69d2128d93a4990f1d6a23cc3597e755b884c6dde2a31315b091d61231b89a12937cc5420a439315fb1d27a882cc9d3a2fc4891e5f9dc489313a8978ebbe370b))))
(br 124
(br 123
(k 6 11 0x2a45151a911846187995ac340885043926852b6568d5cd44488f384987152262c654a8693235222342a456a57519ba4d722e4ab1675acfe934d91b0ad98c3d376185693693227111e695cd50e75)
(k 7 11 0x10e18d231b0ad1d4f321ea2eb081a88eb090959e6568eab9a882b4fe6310eeb8d82b5722a5467584a4c235727591b0eb098f87590e8107f21d1ab9a8aec3ac97a1f13458eb25656923138d8ad0eaa124a56a461315))
(br 130
(br 92
(k 6 8 0xea80a4c3a91abb09785846a5d771b0ee1de0e1ddd624e878d2931d64b97687a35669d1864ad2611a49aa449901619dd2e2568d0d242a4d66f7)
(k 7 12 0x1ac3ad5a50a4c77c2cbb0937598625c7bbd42fd2b80bad02591d61d739878f521eeb8da3e49d1b858f314326cc3879e7597b9a44f49b30dee42d1f43cf312a88cf48f8eb9eab5260e30f1d6ad1ea2b5d751538f53ad760eb56a360226c7bb0c24e364ad2743e025dbaceaa9))
(br 136
(k 7 10 0x9111f75a9cbb226839d675236758f31274ea44538f324526eb8f91b49e16244b37b9a4558ad47cf72ac5f9eef3a88bf3dd27247133aceaa91ee7991b2a30b10e79a747990ebb122f7468bb28d07126eb3dceab9)
(br 142
(br 58
(k 6 9 0x84a8c84bdc519274adee899131eef397da4878bb8da1626cc30de49ae5ef3110f899472322622c87a3f0923ea95197eeb)
(br 70
(k 6 8 0x9d1ac2ca8c3cd4e14eeba88714e8917b9a43ad5a1d69528ea228e024f42ca14378bead7baa44997635877aee360ee6b4e89325c47acdeeb9)
(k 7 11 0x599d71f1662a626f71ee599d6634ec8fa167bbcc9e93ab71514f52624d1f152499fdee4eaac7989d21ef75590b0c33ad47510a77a9862edd73d2767246c518ab9e95a930eb9e9e6a72ec55a767998630e7af71462fdd67bc05523dc559e73d0bb8793d8f9eeb348c9ea028fbae1281)))
(k 6 9 0x439e63dd562ed0110e93bde124044ac3c9ec7dd61d6871d683a8cbf0918da1e7997ef76184a9467b9643cc873dd226921e7997630d4630deea912646d515d85dcf4d643ae51b35)))))))
(br 124
(br 146
(br 123
(k 6 10 0x1fe5caecf30feb68ff9587f26de67d057cfa44bce262ed2b7f85d9e6895ca346190e23f133fd1a52c9598f434d8c35bab43fd1a515361225c8a344cf33ea34a5a6c99adcb64ac7fa35671d)
(br 141
(k 7 11 0x2128eafcaba8eff1133f90928e5bc4ebe21d7e2fc877fa9c51ca39f4a391a91898959f4a1a447ed1dfe84ac4425133f8fd5f9fe77c5418dfe424ff43aec488875d95a1fcfd19c54d369108943aec44c24cff3fa1ea60fe8751ab4c62a6ff425df1f)
(k 7 9 0xb112121dfebb089c858e26cb92cc5da1e9652dd71f0ff638eb948ff5d91328e5dbfc97bae2a3ad1399a2c8f922798a1bfd330b73be66224b928cb3a5c7e3a2ec10ebb28e971f16e77c540ba9130d6e77ccd5b09)))
(br 126
(br 143
(k 7 11 0x16326cb1936ad0bb28ec6486360875d87d51d2d1b56bfc445490c71b50843a4d5aeb1762fc49a1d122b4518752ed36439d689a884090e95284758eb21d5a21d051d5429309b4a946415265b90e893393326a94a4c3fddea325621dfe48d4e37310de4384aa1ea241456a1c15a638d9215454933a5512444ff5594b18e12b226630521ccf630879a93510f5398c6c7993143d4526b9)
(k 6 7 0x90cacb121e8e8b92c637330aac76568dc542ecaac6dfe4d57221e2fe3729099c16425453343aee6307))
(br 142
(br 152
(k 6 10 0x52c8b5451b1168da9c87a66bb2c614b4d9d6892b4b915ab3a8c7ca5a66267472c34b14744abe5bd5c59d4626f7)
(k 7 10 0x1365d498938dca48dc5446c3a9332b8abbc126952fca3b193b4ce131f22a7b9de0be8d1f49ba6e3e2ac4cd1b49ca449936237373f96f151338abbc7594b2972f4de222ac9b51c7eaaad0a12ce563fcbf23c5091e9b2a27f7b94b4ccf729699c24319e63dd324ccf7558a91ee8d59d463eb9))
(k 7 12 0x2268f9f447cf723ebb0fe3e9130f46cc40ea9309b4ac4daec89338634ae368d8f898a35eeb92568d93108b42663298995146c54537310994d84cd449b3bd0f0910949a62b98fab426a7d2db133bd421fc26493aa966a92dc30e6e4388d59d44548915b8eb13243c26a31f2667f93384bbd5b15))))
(br 119
(br 130
(br 132
(k 6 11 0x14387aec9392e98ccc2db495051250e7a26cb313a9ea25768e893224b356c7c5684b9673d8ec2c0994acce3a4cd5b15)
(br 78
(k 6 11 0x12728d3330c02cd0e029ec9d26126b9126f599a5c90861cae1e08124e4af599c1ca592149449ae4c387a4e7facc565867f84ccf63b15)
(br 69
(k 6 10 0x13d59aec98a0e59c048a901454b1224a102249980bd6c731498ada1f01455872b0990731bd32bb20eb112e4966251e0e937a9312568794180c1c26512508a156c558733)
(br 51
(k 7 11 0x7aa02812c48fa569387598aa48f895a4e02b912b42eae47e96474ad966f511a40cc61e1731f93a2430d525c91d8590f4547ac2c3fd465bc7d124c44dc7c7511f4dcecb75d8c320ef55888793d93b0cff0a95692a509014f5131d0a94a8fd5091d3f5133120e5993910aa99892727aa0a630f44bd443c83887976632b808972573141e66257318fae52763)
(k 6 9 0x10104ccc526588889fb4944c3cc710f1271d1d6161d44c90e2e4ba9380a5c12eb98f8a92649ca263abb)))))
(br 142
(br 76
(k 7 10 0x44c2cbb17f0121e4ad338a9270e6455234896161cce028b15b48c7aa03159784cd23809664224659224919dd46267155fa7443c98bfd7648c988a3adaae890d651a5e1617f371ea4dcf62b1b2029e8a34053d4b85dcf56627b1b04acf4e661cce2b09)
(k 7 11 0x27459aed0109d99b0c87a568d887a033199a4c93a1e9889359844aee5622a80a3646456366321e25cb1a37312ce161ae022750110242d0934a256f3b1151530113d8ac265e2a44489ec56125ca4c406464262ac3519012373127a54c557e7508943d3a4f61242d4615b44cf43a95b44cc40eaa99ec5636ab))
(br 136
(k 6 9 0x3fd0927a2ccff8fbf491a0e11a589332b5d89bc6e16f51164e9498d81527d9ec6dfe43d862244891b44a1c8daac568bb4ea36997a82667abb09921cba28c873aab61315)
(br 88
(k 7 10 0x10921e8dbf4405fa0c6495330f09987c05eb2311b7f9338488dbfdfa1762cc9491c8433a123e9fb417ac1c7e8bb133017f8a11329d13244949564fa265428b6189985923e468b46c165329d2b27d7a83eaec3e86d43c061315)
(k 7 10 0x2ed0113d45a1e80a1684bd48da123e8f51ff1b05d5dc267a2aa59bd448c6c6190f0956c54fd216426024267a30c9cbfc4ce0f094e8ff30dfa1c4950619aca32cc044a9464550f61833a8dfe891218fa1e276bb8dae51b35)))))
(br 99
(br 122
(k 7 11 0x89a16ad3f495a1621d767b90b2edfa1d68156c44a19154a626545013dca1a26632424a95244cff40ca526115878b3455fe9324289a243487f54912f755c742a6027b9761f49c9525cc7527051fe5462621e9591d89d462a26259c842ce52446a32b24282c3d764a48723b134161623b3111d89925445271514789a861ff1d41656b37ba3492824b6db3a34fd8a9d6b1)
(br 128
(k 7 12 0x2525595a8108fa1cb356a647fa12b11ee8495a26a549f563151fe75840972932c45c9535d3e81fd0e4da64b956c1440962fd03de52ff3ae5644cf73a8b9828a1224b95f8f713644c856e1ee84a441d4faa91ee895587f4bd051362a89b45afc4dbdc4592b1dc9b2e60a44d3342d7e7bd7426d167bc85331d)
(br 146
(k 7 12 0xb92c4898877fa1f29050a6cad949121d6935cc7c7fa26095a356691bfd7615a998a8ff58a2c89889a2448d76872cdfe28488a2488a0a997587fa268912612a995dace3a2648ea4c2ce22bb5cd4458875454bb4a50556a3b0908eccc8ec4e6203e90f2946c4cf38a8890ad48913286ff4c9133fd125ca3566f7)
(br 137
(k 6 8 0x585627d2628d0f74688b424f74cab4508fa1f6625c8994244c4ff0b56c14a89510cf1f44929116a8cc4b94985cd46160ea2b532126bfabcc5ef1d)
(k 7 12 0xf7091a671156c245c843973332cd5b051d65f96e445263acb307b9ed3255abb615690542cf7988f708959a46992124ae62935cc74043aeceb24d634aca44451275d249aa0a49ae4aa2353516e49c144ac748aa4641662ff0952852658bac4d9124c4eb49ae4cefd)))))
(br 89
(br 70
(br 123
(k 6 9 0x20b2b15a7ac4c8990e404ad256b92fc7c445e6496568e88ecad7214f8ea0b2b7aa3c92a5242d1320b4390a569ac3c3ba164066a21f0523a9a95194c9656ff)
(k 7 11 0x3ac4163ebb1054a52653c3c4b946202ff1e71f11e7f8878fcadd60e705254a30959a9054ba4c4adea2029ea4b3575a9e1e1731f1ea5cc3c43bfd7751041456ca4ba4ac3d263fc4a8f62fc3d4e13b7ac3c48d2b43bfd768b11f759fe87a4a2449908f618a37fa26024953512e44e1f1d12e759762567310b959de1f055c828e928f3fc2e33d5660a1de4228c2ea4b05a4c3dea9d))
(br 76
(k 6 10 0x82c7d0b1058fa1e75887aa5169310ebb08fc9d0b82a7443dea13ab982854c7c1c5728f8e92924f051222a4ef1d7fbdc2ec80c9d161e73d2171d7b8f510f4064e859dd3b21)
(br 64
(k 7 11 0x972ec8e9eaf71527ebac899357588ea0b1312b82bac82bd4bf0f0a93f5d68f105878ad23a9e95a437b84a65680c15d65dbfc224931fe9d938a721229c9d7aa5c4e99e1e2031d21693bd41128f93c95eeab0ff43e0243deec3)
(k 7 13 0x3dc7fc95133d47f9eb211ee3ad273ddff2b0a744d2187892c3c3bbfdeeab0f7488672ec9d10ef75c83ba4d520475ee75cd4c654879a3af755c7c5dbfc928637a84b8ce953dd5661c3cd31109d9385392e898782263e3fe56697b89d1ac87bdd8642c631d6fd21619cc6690569f65249cd2a123e2749719e4e2ecf743e160ce5dc7dfab90da7e95a2b47ba4e87c043bbacb92e8952e4f52233d34aa52705))))
(br 84
(br 149
(br 122
(k 7 11 0x2ed1b3ad1a9511a8abdc23d26558bb2b53250c8f4ac4453926544fe75875c4c9e14e5d8fe8d176990ff98a2a23dd6934a8ab24c47a62997bc7422a839d68d236fd948aa8c6559f48f88ac441d167b89ea34b13e91111b49bad1e1ee7f24c5dbae862ec43d265d99c8b28615b4349bde6305)
(br 130
(k 7 11 0x11f0fa5682ac938fa25722b5331431561847a4cb175d24ad91330e2a759634cd13162c31fe89ac661a84b18bb2ac935cc7e0f3d24e5d88921e08933ae63e9311f49aeec629c9e9fa30d5a932ed167bcc47583ba4d761d4934b8b12ec2e90f3fd5a9324f753394b1fe899870f059284ad49bac75bcc30d5a3ec1d1611d49a6c4bae5ef01)
(k 7 12 0x2fcf7075a551a07d46c4cc356ca444ceb2e8eb2247d9e8c31f602b116347c8f2fdd661c4488846d115c9d68d4a97e112ff30ceb18623dd70158bf45d8ff42c4999d2a5f853c6ceb898071a5bfe621564b2353d8ac4dee3ac45897a3e934b88b3f976094d8d272f75974758eb4cafc9ea62b68b98fbde031d)))
(br 144
(k 7 11 0x474475eef514f4be3a50e0b010319164cc76022349929c4caec7e90143cbba18fd1fa633eac5eb230ffa99ea8f83ea0a5891d4cc041fefd2c87ea228d25231ac4faf545879a3b131052c4fa27b138ec044ecfaf57bc54808bb45499bdc448afcf4897bc4c3392f459ee2ec594cc063a43cbb1330182cc430e0a0fa8b173052daf54685599cbb9e9332ec30e668b2521fe8b5dc6dfb07)
(k 7 12 0x3ae3645bf461a843f505425d6878758e844a46ff424eb5dcf42ae3a82849977630ee2352a5fc6c8b7ecc45592612644c6dfa11a8982ae40fa4acc4b94690f2ee7a21e8b1d65c90f98c6dfb07075a8cbf3de3a424f7558fd116759465f9ef1d6183e87f619265d8287d1d71d3f50222d0508b3ea8cf74690748c48a123ec5445bac47c8b4898675bf56301)))
(br 144
(br 69
(br 76
(k 6 8 0x79c550717649e2b251278a879c9c93c8e3b010d62dd763dc83a46b7049c55238ec9cb2f509b5d9154063b31)
(k 7 11 0x7e9f483bd429c9b7aa4483986a11864a51a494f520e9d1eb292623f646414fd83c05020a7bf5eb230ff929297a8a7bd5fb0758964839331e73d4564a20e9d0bb91a0f294543e9fa3f6462dcfd83ac5ea24b151fe9e8ff7ec1d42456626924e25282a36ff7e87ac151d2be4089b82cc56e1e7112631d24a7aa024746998c15864948aa4688a4e4066a7d0d23e9eb3d094c1dfe252ff7abf56289))
(k 7 11 0x226f51121131b236bb42c2dc934489b4cbde3a0b94999cbb11f33a244c9722576d47512f782cc4236b11630f1fe2c49987aedeb2316213648add127a87f9263d51347d6e690b2b14e8b110fa49a4474932dcd2589114951a8910e44cf31272b4da65ef150f5878589a5291fa46a247e91ab933892bfcf51fefd8d9293fc82a52f52e53b07))
(br 76
(k 7 10 0x1fd0f16249bac4163e5888ebad264c4414f549c1d153fc6c3f8f55892749a2c3d60a24e3a04dab527052164d9271d98849a1c3ccde49a6e2af721e24ceb7f88e9730b08782a3a9b5f8f523b511317fa3a7ac6cfebb)
(br 88
(k 6 8 0xf528c3c565298985923deb151ea2c887a37133d653070fd23693c95fe3f5ea891114d91a5260a43c8f7a87aca5faeb)
(br 70
(k 6 9 0x1a489a468aa0e0b2f54b88fa1e45a9dd7291d67f9297a87fc747bc1446dfe87ca6623ac7bbfcf5a19054447f9d7290f74d87f99dd71d8fa24a891d0cf1144a163fca89fd764c498c75eeb9)
(k 7 11 0xfd0eb929ea21e8dbfcf53adfb291d6449721bc75afc3ae52ff34c743ad0221e5fd247a9fb293491f4486321cf35cc443aca19487eca49d26244e2a838fd75a84d23d54323b1f10f339167bcc5121d73d2248f99c44a3f1b3dc75a75730512e8d8b9479fe1ea5cc444e9122257305878225ff1d1125cc15eeab)))))))))))
(br 130
(br 78
(br 89
(k 7 11 0x1d61c54f4961e691761c61e758a30be778e30f24eeb28a7c859de7e8ca83892c9d0b3bcfd4f824e4b273f4eeb106787877c7d0b4f90f3ad6e47d2558c247590f21eefae92713ea324eeb24a95c3e1a21677176779a642991d60ce93878eb06749c3e0243deec3)
(br 117
(k 6 9 0x9903fa4cb799a544ac24c7f2ec0586a921a4ca4a4241f66b259e89910d93a6b2580883c941f60f210fd49511478929fa934d5113ecae669f)
(k 7 12 0x2a43fa1e51a6628d094ce6a9f1768794613f352de6661bbc27d019083ea7e5644c3ba64c38690b099908b727a938e82b6aa9ea4e4f33778c327c111999f53e4c9872b0774c9870d09f2dc4f53593a4e66efada5c3e8bb1763fccd1f1fa11b7fc9487d3ca7cce6a7d4f94f14f9accc0be9799b0d52264c314f90ccdde21628e76991472530e1b07)))
(br 93
(br 70
(k 7 11 0x1671f0b396bbc5998e7b92b31c37ace5b6b0a931c993f8879ea9589ebe63ea931cde3d52b47c29c1d3e07919d27631fa569332d77ccc21c3d60e759fd2a25e54e3e6f7c8eb6393324c7fa0e13190a24f98f99c839d6794f91f10f379e56725)
(k 7 13 0xc23a92d1f244c6e4a4951f8490b3bc3ccc2fd998b323e8da223ac8391f7c9d6617eccc4cdde2cc2ebe63f090fe1d6614d9fb25498778fb113f4599fb255888710e2fd270b11d848c727e5aef09ec7c99c75de3e6360f98fd0c9da66ef42e5a7f4ca543e5361852a1d6612170d2a499a4a1531f84be496a664cc449f31f84bbd261073ad1b959fc3fbe4c723e96bbd32ad))
(br 99
(k 7 12 0x12b2cc266565fcc4f91134ca662b61208d98ccc9912b094987915b09309414cd093ac2c26679c951a24d66235f2f70792a44badc9956c044b4fd428fd4b47ba5a854a925256994687bc9456c7d137c889ccdd6b1)
(br 84
(k 7 14 0x1df2d98a0f3342430d2e234c37cbdc3e8ad20e7592e6f4688d61c043bcc346887a34339073e4eb41a828511f44e66ad15b0930e7a20e75a82852b6029320e12d7cab6662b612256ad23e58d2d99a1f070f2eb809092668dc1e1630c24e7a86be5ee750f72e95a16ead234126957e89f131b1a2693568fd46c7c4991a8f998ab0ab2ccf9445ee1ef1199a34fa3d41271f7cab61225aad3dd8689)
(br 81
(k 7 10 0x2827c89741cf977842cde7eac5668510ba0846e0f0b4953e10ba49f51f12d8589399a5d077787e9de933dc9687ea164ab17cab44b8fd3bd094f89f4c907225260ea44a7c93264225de59c2616136f92cdee95)
(k 7 10 0x234869f2424a49f33377ab49508d598779f2ad09399a353e16f330511756f094aa2411a592b5de1de86ab42628999a353e42444a130f5989eccc999850909f3be663be12894ac2c5682b682934cdde2b44b6668d4f89930c24d868d59c04619f22249b1fc95a34b74a92742d2b254938998fa5687a3566f7))))))
(br 122
(br 76
(k 7 11 0x25cbb0b10ff132ca7475a8647a541fd7612346aec808b749d19a3888c9d1999a753f2108d5d85d9d687ac53a5051d7b843e8e9d11d4ec0446aec4adfe87bde42b31230eb0b9693d12128e3a2aa13014b8839672124285c44938a38595b12e51c8e671d4e86b25d0724296acd76ef1078d923878b3519d68584fc8d0743c8dbbc5065a8dc2d7650461d6c87acdef0d)
(k 7 10 0xab0b37ba544fa7427cde618519764ea7cc3919d42cdee31cef18e779d612275871109f2cd7621d2507599c74de21cef12e54c0459bdd868d06b7792515b09638c328c2753e86aee4613377a8c92aec849870d839092129f212c7758c710943aec4b487c368228cc79aa148d0631773b9290f61a7566b1))
(br 126
(br 88
(k 7 9 0x48d071df113e42ce1e41d4620e6321d7663cd43ad079a92b1d621e0f354a907147237791911a21d2abb087ced0aa37cccc1669d9a8b3056c6d0f51be50ac3123869663fc7fc8d8e0bb31e772309527e767fc1c5198e4ecff5dace6a12abb18e255772d1767fc6df325)
(k 7 12 0x4044a90ebb090c0507549013ad074f85121ddf3313a3cc6b254875dc943ad0743e02c3176242678082253ebb4a891a7cef0954fccd254e93342c48e6b01112859769546c744e8ef5d84fcd43ae7a4ea566661c442ac9f2a4a30f337a566628cc7928852544b44fc6d4663c952610e8d10e951123cc9f21d2a3cc8713b21dff3d46c9576f9))
(br 134
(br 78
(k 7 11 0x1d73520e26a9f759d485a6ab109f51976878a32ee0e2347741d6613f1175c944f8eb2dd2f1263ad6f4148c46e0e919d73558c243ae6a589eec31191dcbfb28a383896c445fd05d610b2de827721eb3428ad2fc75c1c3ae027b9dc838eb43cf73bace4a99)
(br 74
(k 7 13 0xb3146f9222eb0c74cc2c5464a26a9191b4bd1f49be61220e4ad1f7c9268889f1d6839367f91cb43f90f1b07f7c907a08a0c7d2f4982b507a89fe47094caec2ecb74c85ba645bc963a4b847c75115984f4acbb1334111f4bd2647d2f5bc245dc95f2f727688a6aa386d42484a56b3212eb638919ee1cc7f48e7675a643de77250fe167414bd269a89f2a27f91c2576b1)
(k 7 11 0x1864683b8f9318f977a8cc758a1430d093f9d67b8589eef930c425f2808ef5891b85d054623693127091de995d8791627cc243d8da1625fd0c58c8c80a17133dcfe99639d44447bbe44fa0e7cac546475113e42456e7cac426cb77cbdd8e26c8d1f2a8a1d7725)))
(br 142
(k 7 12 0x25c265764ba54254f74688da1e7bcc5233aaa4247013dd0b2167bcacea1ee755b8f746880a17130febf1769507f98bdd32c712a186755184a944ab2652e1329528e46ef0954b8ab0ab99a4d46126a3212958788997e9963847d26a931c24de655827b0cea852124ca542dd8f257b88fc25252343f8bf3dd8e4a87f36a6576f9)
(k 7 10 0x28e4683ac441d7675c4448d6243ceb889469f02dd718fc8d6223eb12ecf70995dbae22c709b25a4cc9b8494747e36b1519090b784ac58e286a39dd2b0b79994789a7679b1dee0ce3fa348496c969ee3fe3684a1d76f9))))))))
(br 122
(br 92
(br 123
(br 89
(br 71
(k 7 11 0x2a42465280a22fd1fa1d672fb105428ea5054a5ec2416e9d3a8c72523aade3a21451cb4fd22e84a529d5885113a54c5d4a6110128e8898c49d0f4ace6b710607f4539c2ca2a0288a342f6c20c293d155d589174bd4184c653a99141878811031d2465243e222871711d469527ecae02b5)
(br 127
(k 6 9 0x12b0fd638589dc5d92163a4d3a42d43519843b9465da6454b0c48488c3c48532911272a657013b9012ed0eb5)
(br 135
(k 6 10 0x20c27288aa4fd33a4c3a90a398a941adc979214bd7a4040bac3266872182a3a15246cbd2188a5c4e55210590ad4a1c5d1a09da7c95094e616475fa2d49942c46bae2277)
(k 7 10 0x282fb4151112e4a5214455317053184998c89d2a490ad60b2b24e1ce72549453f5770b0b588a123a90921b63488971223ace51d7d88ca64c72a482a1ab59589128cc7404549515ac449ca0309ad811b115488d8c9dc2f6729593c445194e9525b91911b114b97dd72f))))
(br 117
(br 94
(k 6 10 0x48a6497c242831386810237d05223318e869b10f435174ace64cd132990f61a5c424ee404de404fe4057e45e1ea3)
(k 7 12 0x10511f29099888c34245dbee52256972ec4996e61a760b21222236521868d82844d1b2908d31c45057d8b595aa4b39f62228cc3d1f1709920e42589454e42149e95c860a4b44cc844ccac3a88c9dd4b39a08489fc5a9524a93c47a4e8998c619dd174ae521392d5232946d171325ac9e230d08b9f68d418b52dca54d90527288a34b12664ad0139a951e434a092f9592f80a3d26c7))
(br 82
(br 99
(k 7 11 0x8cce48d2d45e96d1e0c28f4dc4c5f90e404504da99c251e7311142443c854111339229092671911243c844be1290d047f91f393083c91e42c644b50a7126e42d1d9c8b19dbf447aa4dea32827f8ff5050e3a92b4cd1d24b418b92b24b330df39828849d44952d5051d478df1713947a1eee93)
(k 7 13 0x878613ec995dc842b612475fa10cc323aa35a92142488bf424c83242849fa735faed2b171322328890fa0c5c0909c6870f0ea4e90b1d4c339a09dd4643d1710fa0c249094184a55762ed21177115ac348088ba6cc2908909539c985fa23c9b25c5f9327311ea330d3abd22e7d917b0843e1ac328717a888f435178488296b2b27b17808c32d44ce7b1788818561a1c5cb0ad4a1b0cfb17a0c339829be42a9))
(k 7 10 0x21226d52bd17a8eb1c30d7a2f58e6b1414758efb20a548ee24d1330c87d9c4884cd0e822829930eb6778688f11e2365282aa45a9214cc3656504914448291a88a544152646aa480a223ed12818b887b0c90943869dc47a1e43cba53d3321f4337c5c9981bce74f0c24c8df0fa1cac4e92745e1210237d0d2b80d6d7a97))))
(br 117
(br 128
(br 89
(k 7 9 0x15f05dcad3f070c2126b54796f37c4c5a84853a994fc9c5a8a90935aa34f226b45187214e89ac4d27969352f6132f09d5b95225af9ad84d57a912d490a6a9d218a52645a8de8d5d875264548a95a85b9532b4ec15270f)
(br 71
(k 5 6 0x2748490520ab595aa497a4e1bd092d626c70b5a885ac3e5af9)
(k 7 11 0x43c6f132619fc4ca7c878de3f93e6520c5b8bd31d2e4ccbb4f97c8284eb0e6a4253e4ccc32d5f24bc5ac9d8e5e93521e3fbe4bd25ec70a92ecde21f2517b094ccc29fa191c23505618a5416421e44ec16561bc4ccac3cd4a82933214f85aa342d4a1a661f2d7c92712f96c4d8e3f44c98692a745fa2697c257a59242a8a5a2745f83fa8c9797c257a16b270ff136384b5324ccc31320a5e9214cc9d3e6b)))
(br 93
(br 135
(k 6 9 0x162f91252665a4ec848b93e26b0986888aa45aa35673d1664f8937c8549dc92984b52426f5293512e37c5cb54696351)
(k 7 11 0x95a4e152fb469333ed095892d425327f03f563170fd5889d82cce3224699bec998887b152891e45462e45d337d9329522e22f517d9328d1172c5053088d4ca76424850748c223539e87e964799fa6b99c5e129f1526393e4850d839110fe506af0d426460929329d90c144cc444cc364ebf))
(br 88
(k 7 11 0x2b45e9670f0fd30a4e9f093468fb9689328e24e672d429177e856984799ce12c708f8b87f0d64989531cff2d0fefd7d8fd16e869fa852f61209f2ce5a9909f869117ebee8e24c4ad2a7ea3c0fd35c857a9f99a4431cfe4f824d1f2908f94bec2de530912b0938cb1d1e49c93abb193f53f3330839a3cbd12193a7d322568f24287911959fc43c94cad1eb32f5869d)
(br 78
(k 7 12 0x2a482b1c3093282a7c63a0a9a854a7d7b090fe5f82a4fd5ea0a6107f4652e4164e994fc849595224d8e485274fc442f5324ad861e695a4c46ad44ad66c3166994784464e5bd24a4b1c88a5444586a91864cc84a38993ed095baf65e1863bc3461aa44350648af45eb1d7f29)
(k 6 9 0x4b484c3447bf48da123e4c725eb3969fa4b43fc261a850de214794b9225451b0fe951e5528d12d1228d978a89fb2b212a8bcd1eb5)))))
(br 99
(br 124
(k 7 10 0x4cc49a142666749ad45aa2e22e91589175da3480af47dcb416b2116b2d5d92f4b6022f42f513a8aa4b509158cb6670f1178e91a4b49797e7fc756a1274b18445d2615aa324e66855892d4a4a1c9431946fb2be879df330c65290e50d26b55dc6c18562224a509158ab57709)
(br 89
(k 7 12 0x7fad47d96a9d10d4291a4ea8eb122e7785a9532b0de5acedfebb0ef2956b010de44446c84b112152837c851a1bd6288d45761631744616105379055acb45aa76030f10f45d4a4ae228582d526810b58891790a36522d4879434ad6a17d358ba96023fd0f42cfb11e10a8337c5d62fd087c2d014090b274ea2869dc3c445414161f0b0daa0c054a434fd2756309)
(br 82
(br 128
(k 6 8 0x9c96a9d054c14de4156b2d2723be6645e872121649de6256f35a81ad3b255443ccd62efd28699a2e978408db2da0879274359b66b09)
(k 7 10 0x282888ef90ad454941849193be42611117ea424b479c844ec2666b11622d622414f39087e9848da1e6f1e67f92788ad4a19fa88a431722e2fe4e8dc26a243cfb4443ecef82c8477941308a93bd3a5065b0999aeca896230939928b1878b5889512c44b57687d045260a888a49e49d1b66b770bf9a9498292da092758d6e130b))
(k 7 11 0x1fb2940449cbb58c24232b122f017e8812f45d8ad2f64eb1849ac8b8b18c85898ca38d85dac612fb13a809015b843a74b5498bb08dca50a932665b9334996a9d0b54ec060a4849492990c5c488bb26705226799272990ad51a0ef30ccc5254384c2c4ea13015e9174ccfb09d8289ac2d7b091f63edfa84ca42d502828fd035cd65f095ec06b697))))
(br 93
(br 132
(br 82
(k 7 11 0x2a42a4fd5992e1f24ad0c51a0a909644e9fab32824eea30d3bc3c0ee614a87b2148ba0d52bf0713095228d2127691905a1c3c389533396a1a21a909853a0cb35445fa9f101879fa2870f9689ed0d3b9087b5064e2430527a96be43dcd490a4e5694396d0666ef)
(k 7 12 0x3bc50dde59c4443d67052668d899bbe2e27b4312a82cce1ef9091185257ca224ea7c434fe222486469d4f84152688a5c94a1b077784fa6c46e524b4ad99bbdf227c37c3c8890f37bbd66991f68b9de17e3fa544d53a9f9189aa7691c360e21f4310fa1cb50d11b3ed0721f43434fe77a143b93b21f433f90a48ab5f21fa879bc1d53e950994fa7566b1))
(br 126
(k 7 11 0x7d92a9f09f7d8b35ac4454a4a4a5110954b94c8086b449014852e6f8b835c8486ca491c456a254bf20e9f7d814d3e25cdf212548759a34434b3a8859ad44ceb287246f327a59d432cea31790830935998a89ae2e9f13599a2eef21e3bd6a8bace023ec59ad622a512a0fb464a2950fb0a3334ea7e4606199a7cef4344b6428ca231713efb5292d1448d43490bee0e1de4fc5cfb055469bd66b1)
(br 89
(k 6 10 0x1327b14a4e91a14a5892146c95118b8a924c82a356a7713245d1a971058088d9083c952a52c44ec79909628da884ed054293954a948ba0a92a028d2023bc20a3642991054289946ac65a6f)
(br 134
(k 5 8 0x4694a48d1b27533210f94cac413743a0941266433d286798f95a850cee37be62f51)
(br 44
(k 6 9 0x99132a32c41dd3a11a4ca7c4cbbe5b051524ec441de99968994e84ca760241ea321046c86a25442c5226f1845290546ad448d36779212c490a0b01a1a665af9)
(k 7 11 0x1e637c5c28ceeef1e699a7c2c5214fc8c8d8a32c65af909f3bca940445d05308a8bcd0537933215291125a88bbeb614aa922e4ca2213a9990a7e462426f2d41cc909be2e485324444c927215ac6c3783d92637c156a0dea32549f4ccb5f343))))))
(br 126
(br 81
(k 7 12 0x22f11294618c28391952af41de971f707498b35eca422e59ca5025287f25cb3103095e8a5434b388c2c27cef3491721eef48d072cd022cc93c8499bbc87a4e4767646511476664467a9a86b1de87d0ccb175291712e1854b331032724e87832a0646839fc1fd869d5ec043bd5a1e452d0f84c345e93efb83887c5c46666ef24e9f5288093d42d3f272b6858bd37c3d66b1)
(k 7 11 0x14a5ec8459d0f3c92a5fc4423e363f83fb0d2e0fe5993a46c849549ca4889114a8bd5fc2c15c938b94b14b4bc5e4e0b2971fc8f999112f61e2667f5fc048083f97f018e9171670b22e49dde43d670188841d271b12b54a1a7f2cc4095214f49d2d664aa5e52b5))
(k 7 12 0x21a913cc20ea31fd02869de05da59fc977cab43bcb3828b33bd3252a742b4f38b91b445df0b0972942b503298b92713b93a95df012227c84152e52c5c52a46ef14682acc51a5648ddf118582b52d82cac9191154c5c246a32968288812651cb6875b41e0aef13a3be8208d36a76224b46f14a670ce931de46a760ab302ea36422643fcbc91a7626686a32561fe870596be6030f))))))
(br 84
(br 123
(br 144
(k 7 11 0x7da2c51a449b122711f47da249a93653d2b50c87aad1b3e9f64ad4386a5c6194e244e2273530fe3792ea312fa9cac468b548c4cfa2ec9bc75f71521e4e56125e3fd4d4948976244bb7d848afc489fc9cc3e1a20a7f1495460b2f08d94a5e3ec7d9aa44bb23686c3e86eb)
(k 7 11 0x5591622cfb4cceb4729f2b0debb17e22b2f378feeb24e4d44b97e3fc9eb626b17123297584e4f3294be2b0912f7d93943cfd112914b87e8c323d0d9ca0422672910e245987515292b272163534889995a3cfb8ac6445e764a6664e65622e8ed6c3fe3a94da46390994bac8ec54fa23a8b9539596127a9ca966769039d4e564748d4662715479192328bda48bd6c87bae8701))
(br 132
(k 7 13 0x11940847c2d2250c858539f6b675a043bc93d4e17318284191343434810f94491f313c90b0eaa72ec4bd23a9a324666a2d6530151ce4488918aa0248d62274b14552925301758378fe9b11743cde3fa0c1bd62294f2829f5769902b98f31204f22060aad25213af3262bb177294064243d292ec2d6629194b0b2869891f015190b26a98c057e23c41922515864dc1c4d8fb41bac94a6a98a2562fd)
(br 126
(br 144
(k 6 11 0x45c99c6c2fa2a808ff5da663c9371768abfd168dcc4106b2c8d0711a61bad6230c91a9e2a0ff234ae530d0ab0deb113ea713e9d9989d46d76fb)
(k 7 11 0x40a62a72ec294914c66653afcba88f459294d445cc57f012168b89d91847a2c9d21e8ba366a27715267234c446e62918fb3bd171862fc8e67598c8831de95ccc49e1a858834ce2a4ccbb9197c8b885cccfbb18ff3ed163ee36890fe4357eeb0518ce45ccd1b98a1a7dc1e52b1))
(br 117
(br 128
(k 5 9 0x14e3fc8490a2c25ea3c843ece53345ca415666c711648d4e2fd86165329d)
(br 144
(k 7 10 0x31c458f27f10d4590d4c8bf619f613efb99a7420d0f37831e8e99a0d7e0f35fccc87b0cfe09d435334713a63ccd3eb117e21a7f2664eafde60967d274a3c6c8a8b1a3c361e3ec79a470d1e69d4fa9c1c49485ae8f451fe1a993c89943d3abb)
(k 7 10 0x8b54d2b45cdf2f107999fc4cd06bf0619fea24a515037c6df65847186d4446ebe45d1b43ea3315390f4145461a45d0f989e57648c2474586cf48b90d87a373128e91a372928e2248b9f671a8c5562f9)))
(br 99
(k 7 11 0x2ec9d2c43c93358be489a629aa5e276730105dbee3228cb17cc6c1c4891f5764052e13345c4dad4e30110146d339c8fb45d33136b538aee621464f9063fa8e27e66b113150e2e46e664cdf6bb7cc848b9f62fc3eac666112469bc58976fb11e2248f7988f0e27f89ad6a21f63fc4ca31121f46f47ac6363ed3b15)
(k 7 12 0x454b10389e4fe0fe9b22c995889b22d3953c8428c9c99c9ca2dff010fb7caa29889d2524ed3c14f9c98ca7a0e7655d2791bfe424a50d09177c6c486468d83ca64b529e76ff51846cdeef27c8d89f938419466f27e763ee46ff589310e298be451d32588b148516242f3286287179da56f9a8c3428d233c9214e516ff0b18088b29c41a66429d099d4451cc498ac5f228e4cc8d1790c6e1ebb))))))
(br 88
(br 93
(br 127
(k 6 9 0x7cc3cf72029d1f2b521e8d91b7ca0e59a47212463ee4e4ee0224b3b8c93b7c819d1a91a174f3ee5315125262b5948a996691a2e32fd)
(br 55
(k 6 9 0x21ef90c74f87d465320fa7331d23211de484a8cc44dbe61eb521e0f763d3d0f8c91b77c5426e2e26498c3444b1e1e4a64648d0f928449370f136ef8dc244644dc24ea1d729468734891b31d12fd)
(k 7 11 0x1278ab1c991fa8591991a0e8aa747c8a38d8fd13648c24b586880c1cb34e898bcc4893a831f2a363c3c5a9074c5fa2629b8488aa128363bbc31d1b1e6421293cbbe2a22445ca5fa1f31b1f30f20e41e5243df3470cb235a875c3c4a67699c1ca1a367593383cd432a1b23849fc1453ea64f20794cc24ca1f2175474ccf3214549388992c244a912fd63921424849849922d3a9f)))
(br 99
(br 138
(k 7 13 0x12777c24f916a8c84f9073b7e9de46d2b2327ecec77ccc975913a50448ad48d11294c9c44a52fd13a2b46748c65161293e9f6912743fad5562528ca744ce527cad51e1f693a168990b99d04f911699907194fd1c27e263e51a24a7d835a2e267b8bf8d90946e66918c899a8dde20ca37e9bc42d198988d11a7d5188c9fa8b27493bed06ff)
(k 6 10 0xf24893f2111e4fbf449d3e4884d523271ce127e894a62ab5aa2445d33496365a8a327ca387f4666691908ef84be43ccfd9386149e5e2523ccfd84a5420327459069d5f8999fa6107990c9d3eeb))
(br 90
(k 7 12 0x731df1549c8a92393c043bcfe2468f93bcc1e6713c8f344a02246f324f01849232251b41ca3ccd2b29693c0652fd11325e23e532b4062af7048a027ba6c80a1e5e22a939fa8b3cc8a88b93c057eeb08b28e4e39949112ab3fe2a125a4c54a4c8d0714e3fd361c556891154da664241ceb48c759cd27848a89de455365d01ce866f4d8469cd1e236ef0e7433fa65f30f)
(br 117
(k 7 11 0x389ef0f11a938ad43d273cc544d8569e4653fc244fbf4378fd455093f837a6c1ad16bf8d85d2642e8bf93c543fc245fbf4e61fb2903fa6cfda0c2502911864584f9c6923ecc33c849d06bf1330c638d1e4e9f1fd322428ab0c49c7f90a6602115619fc6184ce4f55434fb45afe521fc991294d5235fbf6129d)
(k 7 11 0x4ec0456a032942448c64879e458e521ff2911a4e8f3598a90940697072024661e464adc264eb3094a43434bc4390147c9c43ede8c92908b93c65fa25f0f8492b908fd08ca468a9947a756625461a6c398c62a71945a3c3c916b307f1be1a4bc80ced1e25293a3c93bfd2f59a8e2af7)))))
(br 124
(br 93
(k 7 11 0x3cbfc8bc6c52936c71fe8d91b3fcf31510f639217f9394c487c8636b51de4c5218d899c858f091314061e8d8949fe7946e4248d0f46d190f28dbbe2a21e3fa6c46d2394adc46e62ef84a648490977850e46546569528e1e1470f7f8ef48d431518ba86a3287218d8ff3bceb0f30f0ef8ba1f090a3c84a3879fe77c6ce646c8494387837c5e36a31193591b45e6246d337d91728f0fa1c858e91)
(k 7 13 0x99bcc7791b3bcfe912720f2ef5462a2444ca72ff80c3c8aa0226c84add1b04d96f5197a1e80ad51210d5b9fd010fe809cd22eb1e62828496b518984f9de6111b8991b7791b8ca448cc8423ea6799091228b13e612d62626f1b7dd45122a625f5130c548aa1e9093989ad403f8d68b2d6a32f4ce2a44c0c351899472f879474cc6b2267f90a4602c7))
(br 128
(br 72
(br 123
(k 7 10 0x13b54c3fccd130a9a04c7758c7127a4bfe2a7d0ff9d953959158986f0eb39afc7f25e676722651919399694b893a57138aa3c84a2e25ca38c894a5ed2274ff31eb64bd0f75d0c212eb408b74e8ab8784ca74b5479252d5feb3)
(br 99
(k 7 10 0x44ca317e2d4555173989bac2728cc4e8e11719979498e82765ef31df33149938448d68b8cc4e8315272145692d512949158cc8499897859434ce42283335f83d927a19e75b1e7153ae5e25eeb133a0c562709)
(k 7 12 0x2ac8c9168f1de2048fa792942696939aca0a3230a7422682949299097e3bc7f1de54cef3fccc4e88f3bcbf3589d2ac91c8444d4cef3fc9e12265090ff1387ad427715117217f81c4774fa8c4f9fe87c853abb01bd166b1fc978ff09226909fa5aa13294094106b44a2c2fd2fa4ad427cbf2ccb78aa429925e9ac24848fe3f5555fca53aeb)))
(br 76
(br 90
(k 6 10 0x3fc318a33b8e61ccfe7fc3c16f154ebac95a3a928b393a423fe2af7073938fe2dc93a5eef1122c9fd3a2cc49e5f179491342d2f45421d4645c9c939cc37aec48d1e26cb2449fea709)
(k 7 12 0x11945c54eb22af703accb29518655dc2449d3e7793b7f927464ef8488b20c7320aff8787fa1e21e3fd0e135b21e4650f4be1290acca096e8cc55ee08da99acb32824688d59adc3cc833f8b749cbf0f3a3a965be867f2865bcbcd643d2f59c8425f415bc25d69d))
(br 90
(k 7 11 0x92a730f3acfd4241573123ce227551929290da83bfd539c92f43dd70518e22c33889add16c7529560c75b9df150fefd3ad3a18c97adc618e67f22e97a4eef849ac4a4ab7e90b4cd13639d63acfd4e863a3c4c6a64ccbb31ece7f2664cca5ced5393bbe128711e59a5e48529a19154bc8aa3c52937433885bd9cc314a4dd0cb3929432cdfaf7)
(k 7 11 0x1eefd087166f77e8b33dc9dc55febb15122cf702dcd651a89ee618a86722c87286f77e8f744c44d5644d3e6d1434d8a1a6d4a267134f98612c71fe3be124161e21dfa1fd2f1865912f459866b25eb3758871135b9ac898f322a9cc4cd68b6391330c5916e61d0c8991353a3c26b6f879fe4791a25f095bacdee9d))))
(br 72
(br 93
(k 7 11 0xf6971dc87133879bc5ba467f29651bbc7790f3be9641e431b0a52ce9e2cc63236a51464d9bcb7878fe254a3779cc3f54a438951dd6e77850646951273586b99c853e9d21e8da2e93852bbe660de9aa5ca5519292cea794b334c4eb909eec7)
(br 123
(k 6 8 0x13522693dc44566e486663ad15978a318c47ace4f6325e94a6a4368244d3342d2f22699cd6333925e869434ce2e3ae422cceb0fe44a5e6b0f)
(k 7 10 0xb393ad4c717e3fbac2fe0e5298e17efd1fcef5a9d73316e779d62a6999e72f252a0c4d8e0d71b49d332724bd3379b1c5bbad3a1538dadc97a2679c9cef1135bb1c224951f56eeb3fc548797e1fd0f1533fc4c49cfebf5a9252671512e52a8c23c7f8ac4c49d4a8aafd8f0b)))
(k 7 10 0x4361e569e64f984505218793e79a748a8b72b5ee13eb74ebac485ee2061648477c5440c2de6b50418e70f3bd3a50cb714a91c2c3fc9cef308792d46110b45e369495c16aef378615296e739883793e9b1061cd123eadc75a0e919fe42bb)))))))
(br 93
(br 127
(br 145
(k 7 10 0x20321098cb51b4dad4224b10ce2aa8537092024065a9e94586aa48493d236957d85abac97c3c3ecaa55cd7158091527698c255786d44495454853d4be2b191225453123e83d2d2a244a5a85460a798c664223298d3c46d2d439232520e98ad453e0e545458688792c2562fd)
(br 169
(k 6 12 0x13d4b40aa5ac552575cbc23e27ab347ea3018a896c261a8c91512133bf480cb50992cec0f243ad5257587ec644394f0d7bcac25b1915b31aea127d88fc864b1b)
(br 157
(k 7 12 0x13d40519232779faa11fa3be130d21e31cef8488aa649e9513be1b09b1a0c8f88710941aa6ce405194344da02509232523e9295186c24929ee8a9257e8a90fea184d9cc61c53e4645461b094958ea30b58691987901099aba4b198aa1242448a8c246332108b4250e1130937ac5fab3)
(k 6 12 0x47d2f25efb1ef2b14b5183ddfb2b598cc4e53d1fb2b1431b0954c96a538b2869432fb18a3a7a56c7cfb0b54263e4bdf74b15a389431b5192f25efb1d67b8f77ecad6663))))
(br 117
(br 134
(k 7 12 0x1514f4f28aa5a7ea1225a8aa66561667989591d462e9f16a4e5221e69cbdd09549235b838a8c37acc56c8c264ca1e49156879244e2f3a892d09996d0459ad491c26870f16a2465a8481bd3656a44b5091295322556b2d12318d3709a181bca538ce50954826d6a911ee5254b84a8484ac5fa13e4389137c5ca712a0de8d8a8a952a644a8b132c241949543ad6a31f)
(k 6 11 0x1432f43cfb0b79785aa4b2f48d0f8085bcbdf624a7ea3a49612658fca48b848ab4a19788a8772b49b969ef2f809f61c43fa84494ba50c8d2a4fd9194a8928691a6c259f646ab63ec7))
(br 132
(br 134
(k 6 8 0x5b9cc8710a988a50ca6f30a6c584e64daa44a90e07f5a99536b11de7e897a3f630ff3d3988306f48d467f4da84779eea88f72c895838a33dc39a547b946a14d877aa2a19e44bd3b77aa2a1b1d5a91)
(k 7 11 0x12f45d0f3ecef13377a84a5a5e4c525999259196f2909b04ac55058fd8c414fd8fa1e9221d21988a1959296a71f1438fc864b1b082a2ab720a9b3f63e2771f4cd2f778529624890f1f568fd0a57ea24ad988911225290e484614da244893690a864ac7))
(br 142
(k 7 11 0x12afd43cf746cc71ee9191b484f75ba6463a368690d7b93147c8d9ef0d51aa490a1e3f6c68d8f37b9633dc77c6d46a110f3dd421535107154bde1a484999f6712427e9dea18d8991faa11433ee428963a94879ee5b9254668a45cb522c5b93b879398fbde1a554fb4950d10d3b8a3779ce360631de6f56a8c1bd4679bdc80c858e91)
(br 82
(k 7 11 0xef142778aac563e21ca11c5218c91f3be4b1b15250c3baa454c7dee284912a448932106519be2e539c61e1c45aa447ba85fb0d1158f9213f4ef928fd0e250c54a1a3e50c863215a912844652228e2e28d327186b1c25a718784584c9c65a0af172d6a30f8692110e1431f90bf63628c870e30f20a23e8d98430a6e4b2121e8fbf58f31)
(k 6 10 0x4142df0d91929838c78fbf494945037a8c9538cb44aa0a53837d0e2e5ad461a63c3c63a1a928a9c7dfb1b))))))
(br 123
(br 84
(br 134
(k 7 12 0x4add689d04878b5216a296d1c29505a8a2a96cec1dd464a61e8d8948652b6a33b4e42b5433d8f8a72d54109b50922a0c265e2d47fa3aa71d74195d8c42539509594e5623cd09a893951c308eaf3246833725a2967220b1f4752ba88eb3fca8c754e20a6f22a82d644d91ea58b8a511b8ac4c4da0a47e2aeba088522c9110aa710f4750a489166f12d9e9fd8671)
(k 7 12 0x50c748f8a19bc544752d14353d4194879d0513058fae45c95328d430a34157333338711fea13a87fa855a15a50c56273d23a286711fa89528c34760a1223cc9147c4c26522ff8ac64296761461fd865ad0dfe252c311747d4f99a5a90ae490bae0a31c89a3c9786322e76ff8a89791f23e66c70a12fc8f4be8f292321f56b6122695bfe3b01))
(br 90
(br 128
(k 6 8 0x22b1330c4892da1bfc2a30d8985fc35d65744551d4cd45fe8d18645626256ab2a30d79863cb47fc944b5324b90b0da1a6c31c63a46664b5fe4bd337591d45626b7)
(k 7 12 0x23a6122ab1244b722a2ddfaa116e2863b131420c7428c3134552216e4d98426e8a2ce96918e8911365b9665598447a1515286ff95863a84559366116248a35e72516e09b879e68e91d7f85952d44c2146494c29b2dc3ce4a94a56fd5089b2272b1860ee3f8fa614dc3c51cfa618614dbcd623f45463a4ccac7e96ebf1fa4b90a1bca2aa2ff30a6d230d))
(br 99
(br 146
(k 6 10 0x11912280a42b70b752936294b92468e568eb3fe034328e8e95a26c0df4730add1948c4c2fcad7f8a10a1a3a44a19853644c89a86ff8c85c8ff50ced437ea8c1bd425285ca84a5479562134f44d6ef3)
(k 7 10 0x84c1451c5421d46ad20a7eae450a2b1325a488737e8ad2448ea24899feb14289bc4e2b1908e9d68582852a444da662dcf38e91f759fe85969138ac049784da16722c65a8a9153f45ca144ca468226c8a90a4548ca15235911647913519bc429fa48a962e1fa4d9841854b39456130d))
(br 81
(br 140
(k 6 8 0x13387a3afd1fe8f9623aa44475454891d7ea5c8790fa288f8ea2646c61a4b437fa1451dfe11f474dc5f89147d4e2715)
(br 126
(k 7 10 0xff1397fa84ad21e8e95ab927622e7fa86722863a2fc1dc5ccee63489624dd42ffa3c94276a9bfd423fe8e0dea12123fc6f42ac55a22f3b878a3ca496a2b592868ba13515154122a45c971fe770eebf308ff23cbf3ad25230d)
(br 161
(k 6 9 0x415131fe2e60b010c345c990ad61cb50a1bc4dd040eeff96b0c9cc5d2207f4b90b0f2b452ce6130d121a388f22f1f1fc48942ff9c92f47c9cbfe0325)
(k 7 11 0x3ac496431321a4849192bfc2b62a2e4ad8f9151fc912e6020bf37bacb5bfc5fa448a8c32e50a43d1d2b6127f86d44868ad98e3e28f251514288f12c6f48c363645c454c24283792e7512e37985230d21a96a423fe2b012728a8c242923259d89cc249ca3aa2a4a912421dd222b4a3a6f0da8a1445c56269b))))
(k 7 11 0x27a892b49e95b1f1158f9faa140426cfd30a022568fbf5430d082c064247e122571f7eae43990930dfe44c4abf5721727fcb46196f15808fd4e45d6a252c9796a542b49b96a828516e7ea94a4856d245f96e4d8ad3fa66a2283497ec561a166fd0e68d9fe56890a5b4752d729b2367f8612967f5cade4a91)))))
(br 99
(br 88
(br 127
(k 6 10 0x47c54c04329521438dbed0b1923e918b5878b547e130d09cbbe124e451c7d478dc948c947928a1aaa9c8e628d73252d63efd1257e91b48dde11256a463315)
(k 7 11 0x549230f0b52a4fa2d48fc95231b01be36918c8acab44495a91a8c54455de1f44e4fb053f66211f7e9df39266f39284557e7d1961a47c998a38fce50508777c555b09046546859692523285908ad3be120db25146857eae427697c56b23f64623f09418569fc86a2abf3f51647c96d0c2726586aa48fbf53eeb))
(br 128
(k 7 10 0x11f2a482ce489a0b0f0995a86b42a0a16f332668b92c843bceb9992f1124cc6ba7c4c4ce2719458eb4e47f84d912b57584496c4c9167121e272fa8c542dca98fa4687a6248d33247218e9431225491216a873fc8dfe48c1ad6e5f8b750d5a4dcbc5697e4dc7dd72d)
(br 138
(k 7 10 0x2fc712264d889a457f0d1233cd135fa8443513548a8c7c4ce12ef44d2224a8fbacff1df0944d42ad137556267e9de4245f89143a131f3ec117375b9553ec8da8c4d5a425134843cd4afd23654cf384bbe4a09197a42ff099a7e3613e69295160de7dc6c8b48c4e3289)
(k 6 9 0x10f46d210a95296b090b9388fb2e51948a624c43fd0a50d4b1990cb4969138d88d2369b2de424753984c948496a45c98ad696262b51857e20e42fd))))
(br 117
(br 128
(k 7 12 0x4590f82c8492a444853943d1621e8b82aa48ea1eb51462c45b936895a91f48cb421e8b9c88b8a895a4629e1e2363e19515414fea90e23582b63e95c54fe91a88b51fc0fa9b5aac45fa1e25e3e2c456afcfe9196c342a5259089707fa18b3979468513626cb742a4a9196ae41623fcb50a17e54d36992862a2432524a978d68f9253fcb44bea315488a129c8a97e8922a26e5ab15a858ce51d0b5a8c5552ff)
(br 88
(k 7 11 0x213432128ba6c1229b5c88556a8c4dad4fb1f62a4fba3c147d84d96a9523e7dab6a3150ff568b59886130c4d9bca321572fd15a848798a8968ad84d0d0a0ff1fcea9b10a8aab5fa09b2b65a2972d7ea548506f4d8593f9fb1548895a9c4cafc4394e22d7efd0fa3a90e1f4a39d49137a6d6a4f5150fe29ce44ad1ba3d141f6721474f8ff2b46e8a651464d93e0ea7f459c5530d)
(br 83
(k 7 10 0x224a11430d0f28da1a8d21a9b1218fbf48a9314361e4251521a2fe3efd50a8c9281ccde7fa6c8f8bf7fbf47fa1eb798839a247f91f46c8b4ad7efd50ad48d8a8c75051ff155691f3ec7fab4399fea19e8fd1fb1f0fd8f9ccff98828a65b098456cc451a6ea1045d4545456262148b51951829c61aa9)
(br 138
(k 7 11 0x11f24417eb748c947f91f3fd22ad04a95b09a8822d1b2b68271548c326c54afc318fa45932619fead48c34424e624a45c34ff7ea842dcfb1871f3983f93e5fd542857f253ec4b8634d93f1f8d8c32d4a90a9a45fb2513d54bedfe89)
(k 6 9 0xb327c3fd3e7f23484909928ff29442ae65a9b09b96a5c4b9514251b4b5254dad4a911b928b98b84b16652984b984890a7cbf5485cc5c2b52a5cc252e0309bd2a9b2fc8da5d6afd)))))
(br 90
(br 135
(k 7 11 0x89986611fa3fa4430e5a8aac42c6362dcfd94915aaa842dd568d8a548d632cdfa3fd1b1570510544942fd53837c144d87326cff4489b30c734abf563311360a37ea854e46d5128c8b4244ace6ff11e254993fb0c3b8fa424e61d5160b2fd264fe9b58c342946782a5a30d2d9492f0fe50d6251cb5fe44c4ca8c45ac61b01)
(k 7 11 0x4e51d3cc4942fe370d488b716e5f9367f0738d8a3998a34ccf33fcfeef50c542a4b75088da66a18e92579a9c86a4a4c45188fc6d3647c51ccddf251fe8dc36721fde6b112a46cff50847636a153884c7c8f94a84ccc8e8ff8a92b2563185318ea6918fc6d1230c9b083cc4eaa1122798871ccf39289561ccc6187fcc6562550d14b1cd2a3fd133148c6d62fd))
(br 81
(k 7 11 0xa12e418698ab6364344dcc61e236c33fc8dc747f88f61c3d42a70e251d0f5095a21e9b06d9290aad8494743c5161e28b0f869c423e8e23e1ea125a92a62948aca628586956ad6194346d4b10f619c44269687a8494a8e2462a2131f45696ad7f86d15551e4a912662d91b119aacccde425061fcac8da47e963bd1f999bd5a23c7721a2b30798a326f87a1572b1)
(k 6 8 0x14b212fc237215c8618675ccce630523e5551f508ff30e3286c545f85fc6d367f850a5d86a723613145bfc45b0e323fd0930e1ab1)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 e7 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [] [102, 106, 104, 100, 105, 107, 103] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5
        · exact e6
        · exact e7) h3 h15
