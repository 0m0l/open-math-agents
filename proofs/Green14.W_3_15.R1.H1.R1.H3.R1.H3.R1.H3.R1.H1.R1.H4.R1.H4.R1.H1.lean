import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H4.R1.H4.R1.H1`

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

def rootR115 : Nat := 0x2000000000000000000000000080080000000000000000000000000
def rootB115 : Nat := 0x7ff50000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106, 104, 100, 105, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 116
(br 96
(br 97
(br 126
(br 101
(k 7 12 0x3de861599ac049aa531da5c5c5497a4581b4a980cf4f511577a2e6551c8c4f62e45d350a92c4a580a3b4f4583c4eaa31525894a8b7785192f1708ba0a9499546efa1c9c26a5ec8d17aa84abbc7c847a8ddf19a38f522c7b9dcb0a53178eccc7c825e862a44ba96be294a9a39de3a14a77026a2b597cc65231b)
(br 125
(k 6 9 0x2bc4a51b5ea5c2a51a2a4ef52ae4578ef488b920526ad23625a98a46ad63a3c48d8e45d4a25c5792e5dd657a2b32d18f31828b946caca8e91b1e3a25caf0c7b1ab415a8d20ec638ac65295)
(k 7 11 0x55a9c0f54bae63a559531dd771f1f2548834584588b32a541952a771f2835dc1c2b4f6458ad12941a5576ef1de29c5e8a3779ae964a50717a588ef52a3d16094a8a1dccb3583a5577231191f21d5533f45c25c958e9194895b435389106525d2abb18ead8f88f254234a5479294552b1d2444795ead17248c7c8a19de6a654aaee0f1b)))
(br 118
(br 119
(k 6 10 0x23ca2976a19585da85131432b7c9f6117332ee0e297134ad072261fe56f93ed5b150754495232d4a2ed4223e7b2ed5a28e56a8e2709)
(br 84
(k 7 10 0x1d4bb1153e8f7224ea2427742aac848579470728a3fbeca287b97c779ac4e3663ab48392d4d5f21f683ce60a7b8c715b131770784ae48a8851f2829214d61241d214fc4bbe63a7504250f3f51ab636a7)
(k 7 12 0x32c15a50c4c2b66f278490941d2b2ec4243c9124291f05318fead8daf4475355095a26a771432b02e98e6aad0a72849c976639ac1e3628c51a3ca711e4ae6aa1046e273549cc6ad8abe45c90910926f0547c6c8abed5ac7)))
(br 94
(br 141
(k 7 13 0x2b4ef354740b698c479d68f138e8a11432b4664af911e4647894335539970915e4acbb928af23428e754baa63afb15a2ed2a28c8b23e3a21c23ceaa32ec47a2e6b0715a21d42539454251d378284952c6891425391e7125c7453bcc4aaec3f90744d0e538a31fd1eadac853bccbb0ee5387f47ab66a0fe38a3c5d87f56d454b05)
(k 7 12 0x284f912b50c048c942fb1963d55a194a72b4a1a2850a2c44cfb56abc5692350996a39b8f5296a307325e3241e6a77ccc658a38987328ddf27479233cd1f15a79bbd1311efb63c24204f62bca52844aa8cd62548ea5df628a94a5c476268ba8d96f725614e48d2765cd4a514252cae3a23c91a9cef2660cb359388c9eb3591b2e124ac479972709ca86571782891a8c05f20e6aa199a2c41aee0ef1))
(br 122
(k 6 9 0x8e8f1959964643dd5b3540c5c7ba544a95a15656963139a9358e8f182b1c2b43ed2b3ccfa4ccc756c662af9)
(br 130
(br 86
(k 7 9 0x24627350a39b91728d1e952662ad465dbbca91f61fc872e93316c87ac9130ba3acae6ac7047ccc55a8cbb778ef3cc56e6b1326efb63c244395e564fe0ff595462e2b25666a631f61de26479fdf21fca32b221e8a490fb3fae55247c43939174ef131373fbec466ca46672227399aa3d8f1b)
(br 70
(k 7 10 0x26a83236cb1f61fcaf95a36952567da3628c84aad1b3c54246d7226b1b65aa428d42478999fc8b28d2a1468f2e6121172b78bbc8da564e4ba2845caa495ac88dc4c54cad260a12e673131de46e26f31425ccae6ac7)
(k 7 10 0x5d09157cdc839de799f67313351a3c799f62be56c718e31d531d25641c83aec9abcc48ab25895954cae5a2a4959277ca4c3ba0e2a6564dd0715e54cacbb598ec6c23b1b4a83a84bc6e7ab91168a91d8db2d523c4479332ecf384cf5dea5)))
(br 86
(br 138
(k 7 11 0x7bcd47d8fb41d765791b0fefb8ba5441e36177074088d8eaa42528e91928435a366b137b8a114b4ae6ab180846ca51d7db1c518fe48c2fd656229655a8cc710740aee6a2ec63bee52ef13789847cad1311b63cde4e4dc33ccc5b26e89a8c8daa63ed133191b4ae6e9108f3e93748b1e3246c47cacfb1559bc4cfe31c63bec8da9d52122bb226a32267db1ddef9)
(k 5 7 0x1011f6f71073ec839f6758daa49a91b7da121f7093ab1c3a89ac4deef9))
(k 7 9 0x65aa422d1aef095548a98b811e8b9ed8ddf59142196a926623ccb518feef3e8cb0fa32a8480a551b3512b80a0e41c83c6c8cbdd2a3ecf707383c6c5591341c8d9eefb499013ed2eb92021de1227a8cc5c99a42777bb2d531d)))))))
(br 101
(br 122
(br 124
(k 3 4 0x119162c507d559730f)
(br 94
(k 7 9 0x13ea314e42d17519cc25d0f539392423ec3d46811464f92342d2723b177e839a94a37ba3c476168c8528be8b29e1e45c32a0b272a68bab31984890a2e6511d8bc65fa9d04cc7d9ac8d278491d424519f4a7858848fb234ae1ef1)
(k 7 11 0xbb76c242ee130b44c1faa5172ed84c9c8291543d4a22cf708778aed621db2714a82c3d3f2b2267e852c25134089f1169d2963a44ddb211fa1da8ca17091338ebf52e22a7ed548ac754625ca31225894a8b4ac828a32e5da9f085a3d4a5cc764e294b92ad1d7b8a5414a190540aac25e3a82ae61f17)))
(br 82
(br 126
(br 119
(k 6 10 0x106299435192345c9d1b23e918a322e4e13539a4637631194784664b2751d1c51848cca8f2e64f01119829058f845c164e5a4658d88da2c8ca0e76bb)
(k 7 11 0x42c4bc8c8eccc49c2480a6e8da2c858bb918404cb090ca8b9383b8cb2527b098da7c43c92c6e7685a3a20b3128e8088d9dc3b9957725466a649d1f0ca5dc8d1d075494ee2127532c6d019aaf40cb3bb2884a4f2310e4190145cedda42c9ea631b425019a822e6e5112a8d8ec849d94314f91a873d939094ec9e973278093b13b49eb33d879374cc20d2e27546254e7430e65855d41846d851951cee3b17))
(br 118
(k 6 9 0x316370518a4253f210f7a18aac248b071828a384a7e4e3dd8b171054264ebd099bee2a4f4bb46c10717aa9275dcce12ef)
(br 130
(k 7 10 0x53a7c4e91a47aa48ea547791e4766e4ea2c8c8bb85a4e4f479af66a11f3d52d2713d9ca3b338b8b1a8c93bcc1b4418eebb116f39eccddf0917617abb0a392a129f9a849a2e560da51c9c50ce651c762f1b13342e7aa1a4e496570f)
(br 142
(k 6 9 0x1168bc048b8a1c5e36fb13511e41c2d194f850c2d195e843d333b91f5546553091132127dc84ee22649a4a999f65644d0b274b90ee3eaac4f55b51c6e2ef7)
(k 7 11 0x7bc941f5177bcd48585dc25de3dc4644668a653a88daecf39e889a4e6580c266abd1ee425de2a48b116548fa2a4954693b1711642d1a143451764b91733216a33e897a67094ebbeb227c8b08b19552117454cc80a8dde7d0ca3ccfa4a93e45a366b15)))))
(br 92
(br 118
(k 6 8 0xf73f418b137b92b246360db1b50be425cfd8d8a12361d6669d84bbc48e4e2ec3ac9e123bd170fe7ea133513589be6369f)
(k 7 14 0x80aa48da2e9f9aa3425e2e9a89f9290f13f174abe43bd569a87da7e3a04991a978e93f1b11d20556f723a9ec3df2c508bc3c879177ea7c2629aa7a5d1fa14e1e814b91b43cfd4991ea96290f45c0fe931be372b0498df2b0fe9f8da1f2d126184fb45d3efd4a877ccc49d3efd03ecfe93548fb1f67f4fc6c8bc3d1a09354ccc7da12ef15941841bf50f49c5d3b05))
(br 132
(br 94
(k 7 10 0x4b8999bd1ea920a47893a0d769d044cd63a8084b9133579a9c548834e902a31464961628dde2cb2d23b455489d9161e2754baa41172346de2a710b78a6ea11e24dd1b3c67a46c48de30132a8e6a7d14e508ed415354654627a4d49aa7b6332c9c2c665acc6d3e28c28d239abc60227c3ea8c91933448ed41a757687)
(k 6 9 0x1de45e3a0a949c7499ce417f332aa834090eef82a7428cab09120547271554893afd8b9172361951b2371348cd53e284ab06d3a93545d53409358da8ddeed))
(k 7 11 0x2c4c508b204955181951aa39a8455168cbbc9ac5d62fd09f2428b88924a6577a8dfa27e02ed1da6288bbf53a45d2a0938bbf47d9faed4f8a72ac5191e8d956ed7cc746284fc6e0a24a99c14f75e81599ac16369f7689f3140ee95c6c9a946f77cbb5222a44d51d54825e571b15220556f743df2c5051c6c3ba5651bddf2ed152538f743d2e2028ebdd0f51af4fb13)))))
(br 93
(br 119
(k 7 11 0x15b152670512a56bf446d5aed20a24b1b5e91b7e899a36fd3b57e494ed2328dbf676236fd0834ec164ea50fd07399a4f054e8399069d1274cd3b0509d99bf54a275da044c6e6abd3b54222a8dbb425ca38dcd42066a47d278291b76a441fde651906a556c244ce6a7c94a24f098284b93e4e94a8489f0e27f83c6ddab9)
(br 95
(k 7 11 0x8e9da9d26a0d31d4153a10a2468dbf66b09232859fafb5285ccac93a6a7ec8dda9f23a13ab98290909ac2646b976891bb43e9da82a748ea0a76a143e8fd849da8752aa43f41171b92c9cad489052b4ed5c9eaf9)
(br 125
(k 7 9 0x54bb4296422f4a98dc745ec249097a7cbd420d7a7cab48a9fa3e48d9fb051fabd5792927424d5e4854b1b8e8bd3e48aa427ea75ea95236909fa14a95c75053b53e12b52c7417e57052368ebb5523b5f2b9)
(br 131
(k 7 10 0x1153f4bd1ea8a9fa8b1fa5e8fd22a829217ea2d4a26a95050cd5e2bd3e5ea1529ac14968957ebe5733305ca94ad106bd9ac245188ec6df254929455090719ac6d424d49189321e364750f95aa4878508cb4515a32943358dbe572ed)
(k 7 12 0x294874a8ed5cc142e60a929257a8f510554ae5db0f1e224f050f5173054752a3c57b0b9985ca744d4b14a9f2f512aa51eabd9285c89d2e64f0f76a0c8a9fa4747aaf48e9ea5cbe443972474f52e5f25e830ae553050b97c97a20a415f2b93bbf66627c8d8b97ebe4529457a942bd928a910b41af6131f)))))
(br 121
(br 69
(k 7 11 0x779e23c63aa51de8e8ef8493a3bd4b050f152af43ed8e4266ef523a41c8abed5e12b78a370512b78c74256f1839f677c554a17a9d1f6c77aa543d5623ec8d935415e32b22aef528c73c5070f94768a6387c97e36fb57b144e87c9e58a42499a760a4d4a5046cfa39cde6b095e89d1f2c52460fa39c266abd1e28da4262a963a17a9bcd44bdf31543deaa7)
(br 125
(k 7 10 0x898952a4ef528f97a8bd20aef84a5c9097a12b82a04f90934aca62aaf0814753e3e4bd173054752e1f2c52f55e23aaf48415f058989bb163af949c6c424f55691d5c884c149bc7457cc582a053e3155e3d47a88ccce0b0913b5693313b6291b3f57c5506c7)
(br 132
(k 7 12 0x41c5f8817a8b913b51a36bf29d4a28c28d0e57a0489c6cb956cd414b355f94e08d5cab4a58e8a72fc51cfe0aa91ea82856cd40d6a12b66b0589b1c31e6a2670b46d4a1ac2e6967b1460e71999c2e0aef09f2bc4b91a50a8e262849f142a3779370f59db1c4ed8ea141882a8a9ac4cef0f6af0f51e3353ea8c8591b779cd4ebd)
(k 7 12 0x7b98e9318e42ddea31de5797e0f195c1457c1cbf4994618e4555f2b1053d5464555e7b25677c2c22a8131d0757856c1442e571d5c88abe4bd31dea610c78782be56f931cef8a8ef859f507331de0738ea54ad1de9d5195e47457af5e24842bcb93d4f6f987889c152120abd056c544ec14c5899378ebe48abbe36a7))))
(br 125
(br 73
(k 7 12 0x4ccaf1722e4952a63a15b0515a6288d3152a2bf0554c755f1b1da8ebdc2e5139492f2bc1c54a5c8734a9173302969eb954bdc4a83aae4af6284a89717c7362a2c9b897a5a869f52c6e3b210f52e5fa1fb292267abb42a69e3f6971d7b8242af6294b7e890abe871d8dc5c3d66620533578c53b4af0975c8a2b14e60a656b155f1d1da3ba32273054751556c4e36f9)
(br 65
(br 123
(k 6 7 0x454f53f47ebb45894a4a4812955e951ea7e94a485172963a44ca1c5dda9f22a7e9ea15b1515efd948a3a928d8e862ae4af286f5455dac7)
(br 99
(k 6 10 0x3e51d23af515ebd11757bb44643e4faad8991d0ad8c89d2b58af93b5ea4fd3357c548b97a8e89d3d49dab57250c82a3a8acdd5efd11e3f5253d57a2f4ad8e8b1c7c2bd5b3344e0b09)
(k 7 10 0x15322d3b162769f2f51ea2e4f54bbf43bd4a828909fa975ec24156589faf51de7ea947797b09458ef17afd0a57790b3bcfd5ec252f3312115a7694b454f8a5234a2a66734a8911db2120f3340846af612266a1c740ed9ba7c9525a94a06c717097409431ea9539af5faaf)))
(br 85
(k 7 11 0x11a9f25c52876a7d5f1b1eac714a29505172ed2571d548ad204ed7c8ad3158f33063d0dda4161212f3320a768f94bc6cf75c9633dc639157cccdea6323a4260a2e51d7e92131cf97a89da7d011f2b9099c55f2f51f24cd4363c758a0c78eabc62bd47bae5da1fa62a2c8e9724757ea93bd4a732422b58e3e46295ac79988ea0ac715aef23a5689f76be63713)
(k 7 12 0x284f50c78e9daaf20a23e728ea9447505848c720a8eccdea6315e4247e8f962bd50208ec6d8a475faaf11d4057b0923a31cfd4fbd6b23d446d2162abdda11bb1bf48dbbc8091d8aa3695152779fa8f23623699c7642c5529cc23a524a739af6120737eaf5ea14f213bc7ea133f1fa849218ec6d4b23))))
(br 85
(br 137
(br 118
(k 6 10 0x2a49f3bc15e9f9a95228ddf091f21f43ea3d0954ccc8ea56245f215b353e5077787f20e9118aaf4fc6c549f30f26a24a8d315354f8a2a2b5112b3ecd43eb15f24d552f7)
(k 7 12 0x3e4a7135579723bc5ccd6123e4c729d3b0509abdd8e24c7bcd5f229c28dde26f351f2ef639f62a2e48b8c79a9df0982ab40a68513e63a263a13329906f922e9f106c74684fc14f943c8ebdd720f79aa3aa912b99a368793524a9aa05eef9236ef1267b89724df2c73eb149a9ee4d51d43d3e18a5694c3163a3de6a7d638464fb1543df2f520a7b8257153ecd487c148bc755246ddea5))
(br 133
(br 82
(k 6 13 0x2133d21f3129e29e13390519f6723de5628d5b3503dd0f33946831ccfa28d0f2994f591424787e9cd4e41d0641e4224262a0c8f95a2c45a36404ad51bbc4b9165c8a35f90112b99c751ea9)
(k 7 10 0xc53d4aec142baf50e71d083aec162e9f20aef0b98283eafe3aa91fa628f13f5ea2b5de172fd3155223ac52b420d5e1fb175c8af1ce128d4fcd44f90624ac54148bbf572454fd0ef56cd42fc834693a56c161227a43e0b17117849e27ecd5ea81))
(br 132
(k 7 9 0x454fd09f18e4fab5fb3526e5f8fd4849f2a60f1d18e4de2e0e6bf9ac140eea931e3e3f41cce21cd73358392111622c9f41ce73553bb4454ad5281cd3efd11551ab66a4d41f66b634ec4d53b839cddaef)
(k 7 12 0xa756be453c145393e2fd16fd09f10a39be60eed1da41c47bf6764144754efd26a629fa8e91d90c1d161170723c09d39c5e3abf548fd77a9426af95691d23b071334d4938ebe58a13f3513f2526aad1f224e3ac523aa57e88ebe452873acc5e0a4ec26b0739a7c8fa564ac4f9ce0ea90ea8eac69d82363b0739be441c9f2b5faef76ae422c9f628294bf1d8b89f45c1f5724e49f62be5daaf))))
(br 81
(br 137
(br 118
(k 6 9 0xf73bc56af48782a68b091f277c555a8117a4f94e15a94a8e7b77a748ba4e7ba3c3a88756a422b57a26b0729c48a3c18e6aad7c93526a8f4f90727c9aab5df1b)
(br 83
(k 6 8 0x3d48b91520a8ac6df22968d9031577ab4779157ca74a3a7241696274818790513983cd410f399abbe36bd)
(br 62
(k 6 10 0x22e7c88d63c7484a1e8088f31ca58e8f93de4a0ea18e75568c780c244b91ef79aaf44ed1e276f763846e1252e16ad778ad7cc541ee8f5e9157c89daf4f94749d8f735cd58ef5)
(k 7 11 0x1eaf931cef0ef236c7828ef528af2957a11e9f3e447af49db1deb2511d23af57bc5c3d55a5281d4a54784f9df154089f8d98ead9a831c9f47a348b92d4cd3977a7446d3e63852d1f0b8b90b77ab60a3d43aa02a5061093cdd1b01053439d66a82ab45650143a857b09))))
(br 133
(br 82
(k 7 12 0x92a2f1d9ba0c45a663f5152371d8bc1cef17a26e838b9dead080c248b4f884a7c3f48ebc69e93a2d7a3d49ea4afd273352c655e9e93c149b8fd424f746d27ad83a8d36129c762e27a8095b0977a3c56847c75527788349419c6b4092741c253ebf)
(br 94
(k 6 9 0x20ca7a2a4a29cad40893a0c438faa70fa56bbe6b090811e307418953c48795a8153abc29d093c6e2a993729c438fa8f0951f5061f51e53bc66a1168f1e287a9d02f5)
(k 7 10 0x212204a927c2066aef56c544a9174089ba4b17588bf0bf46c244194eaf9abf44e847a3552274ad4f92b1d05f95b099a84693e4a841c25029114eaf8b8871cc9d10ead77c1423a4dc3ebc66a752c411e41bf4ad9a89d212ad82a062ef5)))
(br 132
(k 7 11 0xbd2b44158e31d1709f244ad82cd66e8f0fd8b8a11528f5e8ed2f4a1076ad9ac1c2443e922752b482bf62e20e7510ead5487d2330f2b47e9371cc78942879a9d57aa715a0734fa363a8289da4a9f52afc8a823cadaace53d768ed1da5e8bf52a7c76a4444a7a45c7d3a8ed50ab66aef)
(k 7 12 0x414ed20a7e9da8f1177e892c5e0a13b257cafc2b62a7683acd4f92aa56bb5faef22e76840bf4ed2f45e9f2ad53abc778fd45517838ef568829fa83cd483c5c12545ced93a7cad7ebbd1e22e7bc5445d3efd22f055fa9445d4a0a956be454c1444bf54e4142764af91254fa957e2869dbf53511ea51434d4a98b875272717cbb60f1d))))
(k 0 0 0x0))))))))
(br 99
(br 98
(br 125
(br 122
(k 7 13 0x26a76c5c768919ac651d4440538b89d88a6d722269b048d766a76a223e502835788d0898ea2276a1440a229d5588d274889da9159c844a62e8ebf42ad1a20cf313aab04199cf34eacc7cab50215e56a051d4452225a533cd6315)
(br 92
(k 6 10 0x4447e84bc764229a568311196a3a25b11475ee475fab31139292d88a3a45d1d2521ee3e8ec05fa2527ca048ec8c2f4ca46a5a3ccd407a7596c464218d230a691c742a49da3c4e369b)
(br 87
(k 7 10 0x242831fb190812c506103353e5664d49aa04f92c5e7150569e73513af98a845bce362b47995b3313f22de71b88d14286892a5da25495a86a98083dc84558893daa6224e5211e71548c74598f74194346ca794d3713)
(k 6 9 0xb34acb48daa450dfa8a94396c042221e5db4355966203432471b54c844d846e469b5483dbb446c543dbdd669107ba1d665585ea972115a405215e94750ca6f726a9c8bd2b4a9a3c6d3713))))
(br 121
(k 7 10 0x11556905475523c5728f22aef16227699c555a4545cc953e088c5488bc64b2b57a0c4b51d4c89d5c92b57a4c5c8952355e4748d48911204912e53a45532b31620999693a4690f4563a9121ef55984fc548788d20b5d9591112315a7acd5e8b)
(br 89
(k 7 10 0xf525a46bc43c652273174960a3d622122f576c3c9a891133018e9daf707ba028b4885b11d4b60278cad7224a769258ebdc8ebf47e9da2663b014dc8c4653a8289d1228d475ee286495354d92d14b4dce51ef78b88ec851525b0112d25a8f4dbdd3313)
(k 7 10 0x11e29bdc485f2234812f429ae5ef251ea7ca9625a9ca3c537bc5c24479222a9968bd2a454c55f20418a72d42ae48aab48ea5aa97ba641da7ed0c769269524298c95361066120a2263a5307ba149d928f93dd329b242f520a7c85328ea799e2a19c537b8f9152b18d9f626ab))))
(br 94
(br 97
(br 120
(k 6 11 0x4ac41a5c080aa25541c3441c165620b2b77a84465e64d64643445e0a58c8b86a86568f21a4b458e2f35808959765c5653ac34a78a7a8632a04408fa759ac06469b)
(br 126
(k 7 11 0xbb0a5a3b433f9435d8a2c3509474c22128123a98aa4ea06da7a12811762635530a6432aa6029b0871fd762a4813a91d51cee136bb1724d61aad8fc6c20d2e1ea8325caf4a8851ea974791d24a9a92f012024c51d3aaa53611f4f0a5a3e6b1711e7bc6c4d880aa50e47c8d5afb)
(br 132
(k 6 10 0x1f6971ea409454d5628f1323bd4646c2aa0b2747ab4404f345a362ec5dc6e3e26a82c6e26779254dc405525d92f357da848d91b48df626a610ea1357aa84da4d50530ce44be6b010a99ad1e269b)
(k 7 10 0x15a3e50558a3c82a6c11b134dbdc414829f28f3ecf7588813ccb47c8a18292d3b444ea3054d821e6a8ea845c8e29b7d82866afb25a23b134066a9b7baa420df651828e26f550847626f72568ebed36475454d425e6afb1f61dd2eb911d7d91d26b137b8751552866a5580a6d5321))))
(br 93
(k 7 9 0x1421fb23418404839aa85f62c501106519254d5e6a177c249a87894c87a0e564849ac24fd7dbd48791d8090f4191f425437d9211fb310a377c26364047d9da46d214cbf47e8fd929f71d10620e8a9a8509849d92c26469b)
(br 121
(k 7 12 0x548b14065aa30a37895226b3b49d061524193535a8e2625ca97d8a925c143358da8dde28a9acecef3ece7090459f6a19092723c9d93b51c4c8c8a19abee12f5078cad0622c837dabc1529ac251e0a99ac25f613a4bc25de276406567dc84f11274d66e7dc2506b9)
(br 125
(br 77
(k 7 10 0x9d23aa91024753a26b134c51d54c6c1ed068e95544d1d24a8e9da4c4af2e66b014288993180cd491c75532108e92e54cb602404830f5a98f758e86538b88e98e3616398c043dce7432628ec6e46fd0416c69741854d1d1d404e628f358d8a7cd48dd1e264953546e4709)
(k 6 10 0x1faf50a18e93548e0309050cc24ba85ea5c8955782c4ad8bbd458d3b569637aae450e2eaf7e8a1142569842c51e7323a4668e9193f9aa5e1283))
(br 81
(k 7 9 0x3b53784a3c26676ab51d84bbc3f64a4c5da3f492c263e26b0977a6c242f54242a6128f9d884ab4928852a4fa84a3e3612aaf1f42a3050c335568f550c24d64942a29d92c6c4b50a4b53554bdc3e4c23dd018b9014cc84284da1b52e494f54144190335308809f49aa0a8126a7554c253713)
(k 7 10 0x2a49d1054ec94549512764b1b25a4e83ecd552f70f93094b26a7b94e2e40419602a94cc84414f5409424e9353d482c3c9aa0b1b4b9454945f65ef51519ca630511b298a1236a2a395a28603353092d51419603351394d5429890f40c155309))))))
(br 86
(br 97
(br 126
(k 7 11 0x22e5f949da9abdd0d28aa49722c458cd61b1f26a26a80a1c8fa78811e48d23e721a494a045451a2034b47cd62e4c498bde36fb1323b41064d9e4ea46cd6621527512a1e66aed28694a66020c23ca544a91e518574d906ed1721de7d2e509b8a621947980cd50246cbb11b4a88547bed6323)
(br 132
(k 7 10 0x3ed1b1523246bd425eef153375089b7ac442668a8a923404eb1d23e779378d89b91bb4544ed48897d14488913688d54cdc99a3749238939de4d9b43085dbbd4245523490a143936a92e91b236fb2a246cde1225d236b3139cc14918adbcd1b9b85dccdde28c8f12230a34273054551f1b137488a34cd1b46aac1d515153514065e2368e9b8988989b23d731b0a125a918a8770f6af22a8754cddf735)
(br 138
(br 84
(k 6 9 0x11b82a1c1ed4643bbc4dcfe14f4fd375094d0efb137235f64acf6b30811ed660be811de899fcb64c49194f4be265b1353aa850e9b)
(br 72
(k 7 10 0x3ed3f1377dc6c899359bbdc10f112e90534820d564d9f635cd51aa11f64ad132bea788fa0e7efb43841bec9aa0a1ad1b1359a6f510831f68da1e3e4cdde29efb26ab389855c4c778fefb11347c6e6ef9)
(k 7 12 0x15124e77aa31109b7c88f26e6a8109b9fd2a51ac449d0646d35479de2cc89bd536a11ea7d9ee778ef7c89ba372707f7dcd4a31373fa54418be8d3bd62167134dc89a6f2715626ef735a344191b2469abde269b0679fbbd42851ea2548f235622368f264579ee8d2369b2f8ef475053b423563353a89528c4adea7da3c3fa66a21468d26c9b9517aa3c4fd377d92b4def63d4ab99a0d4261)))
(k 7 11 0x1530d04d50b374792d4e50d272ed47d364dc54c3626f92b6af9392a66e1531127254a868e28a912a5dafb24e2c42366e2b35189ce50a51539545371767724e233379ca3c96a729b48826eb621e8aa11db11043cddf625e874de275154c148c9da08d08d9abd6261429b26a8da361a859c88d26cbb3d43ed769109ac4d0d4690d23b1344536859681ed661d5371d0a8a5622ed1661eced7d8ed4dcd552f7))))
(br 125
(br 126
(k 6 11 0x1171371d040ae4a1c0536630818f9365788f9d88ea1282c7c94880962859a9559cc5ec62c717a1a0c8bacc4389aa3d432ed722e49acc44fd478da04a3a9ea1c053723)
(br 138
(k 7 13 0xbb3cc9da0c2648d2d93a46d57130899f444cfa818c91af51135588cccc7a8fe46cec18c4092d1e7bc4d0620c7b59a44a786d142409de9d2663e4ed18e327791a91418835d84d6274f213371eb3f2ed668709b9ed662563b67628667191428d41abc3da4648dde13147656b328ea7c8e0248d0626a5320a4c89da9f2313a2dd1c3acd6ea8f26aa3c6e269b)
(k 7 10 0x4dd145c89aa8e9b89c14a39722ad225795f227474dc741374588a32272a2a6c2468b1915e4d9391ec8d48cd444d361d47b59aa63a1672d2671112a4b5514e50719156589352acfe272834694750c47d2d37137abdc9d933101348a1444eb457788d222809d66a0b15453389cd5117a88da6d1926e89aa48d8838f8838ccfc9ba3e2ee66ef058c66664de365453389cd60b09)))
(br 121
(k 7 11 0x11309d96c6b899df151ea4752b3be0a20cef8accc2465a4045dc468a5152d15ea98692b1de7b2ec4887b57ace2a990f541535939522a5273d88ea6b3b49d0621a9aa764b26a9d96c8288d9a9ac11546cd67683899274451d24e54c142a5022bc910f6a946cd5662cc9ac6c9d9ec1d63a828919aaeddf09)
(br 89
(k 7 10 0x23af711d13657c560282858cb446c55eb170918791d11a8cbd5eeed1fa8b87e9317ba6dda3b45b0ee26a76a8d0ebb2029b84c8c8ea5a26e6a7a8f71530d4b45588720537154c9153d5111224688d9d9560c28d2053735127a797b2ac9a8871b8df5b9cc161313)
(br 93
(k 7 9 0x3d4ed1ee7a8f70ab2776a0c3d6664752d454fd4c8f54451d08399c16131f202454f746c7ec8d323d4f71437b9fb230632543f4c6b9a1c6dda12fa7c8e129b1438d820df3154164e4d91b4cd7209126e6aa316218c8348cce12ef)
(br 85
(k 6 8 0x28c1f5df090fd3b6869b20a7a83ec1636244f526dee1464d6667d122998a8f544445e324d9df0508dcdcc246d3623641cdcf548cd61313)
(k 7 11 0x4ebe5013dc7ac5c2371d54880aa65a8aa642342348130bd66a4e52f25f7b1479c9479ac6e0b09076a0b0909390f0584cdd1e11d4c5da954d8888509d486ac533454ed9ac25de1ea6b09d82a029b4ec47536f71053be37330475359ca5a574d9eb1722a7aa224ed1b0ea46a6c2369e9d936f59a848c9c4e6a62a48d9ac6c10f4f51e729b82c2626a3)))))))
(br 92
(br 118
(k 7 12 0x274a984cec7b8871cc8d275fa0e67584a6c5453a548a97bcac1c53a3dd05549433dc7ea5e222f713afda1c8c3b87918e871b4d8a93dc445ee849fb235987ea1286c6ddebb0fd4248490948c6d3646d2b0849d64621a758da6d52c323a929ea24426c83a1a5a9d25aa9888531479182ed393aa44a923a9d31a6c48888cac9b54b0e3641482a2f4f09f4063e8ea2e8d9948f9514062e475318da6dfafb)
(br 122
(k 7 11 0x7ba1490985174244461e11af18b849d3a612431711b0989acc444414c31f99aec226f92353390882a6a8d84bcc3f48d1fa95588bb4d4909e284a3542444a8bc43c9ee84c4d36c31f28ea6a11a4ebe51d16346cd62e88846ca494c5d1d13b117b882a6a8d8484d53f17475fafb)
(br 126
(k 7 9 0x25458a74a7a644e9094691d405329b093264ca778994d89d26d091374f1369991aec16295265760bb94a3a952353647c4a4855da6e36c3059a148b9174a94e9e4048d24280c7498c14ca12b0120246cd480c744ec1536fb)
(br 130
(k 7 11 0x11b256184758daa42a6564d8c322661a6e372d20258877ccd7679bc43ec61a6e360a1619371b428fb30e5a142c33ed5214fadbcc899871b29efb1f68da6e121354750d95b0c8496695bcde28d0b3959363ec47a4cbb22e7da6e3624e77bcc8f9debb1522cc999eddefb1f689a6e129d)
(k 6 9 0x798a93bd774f135808619fc8d909e230d532b0f788a0230e421332378a6c498f6a788d2a6561099d9dd2b59849686779dd2b5d8f91f317425369d)))))
(br 122
(k 7 11 0x7d07d2983f9427d0e29d41cac47d065d88d11ef195b0c30c46a0e2a2772784bcc0c33b8488a9158491541cec849ad4612a8c91b15425864550955c4c45e5a2743e8a3a3d3b190834785d79a362a4d44693a8f84829c5c45d532c747117b1ced068f7ebec7883cd1393cb50a106611028b1bc478de45c9d3a7e830e2a84c4c2b3178a88b78cac3991efb22a84bcd1ab3)
(br 126
(k 5 8 0x91bec12539a3646b32bc8d9f613991a35662025dbed1b202286bb91a367703bc6d235dc652ac3)
(br 130
(k 7 9 0x22b131358a9e2c318622de67dc243e91b3ecf3849091e284cd5868f226618fb84acc3ccbb2ce4e232a31de8c9193eaacb389877bcd133ec7da3c7dace129d166798fb5787daccb5a1e8daae264ac4ad530d0fa46893cac23c8b959e74f96c558695)
(k 7 11 0x3cc79a0c798a7bce12ef07ca328f518ef55c4c8990622c9520de60fa831070947beca7a32958f34ae4e3ee26b311546c8b28d1e598a31468f3e95e1def308b79a3cb3848f315713079c6d523cd1b1e72b8ab0d2b0d))))))))
(br 120
(br 94
(br 93
(br 97
(k 6 8 0x4041ea90cd5164d50707256ef038c7521979079584d60e718d84fe9f0d4243891d424ca53d4352c042fc1e469b)
(br 132
(k 7 11 0x1ac8326b0723620e66ef216799353d64613583c8d0623aa5808a313551c6dde9b21620f45232f5142205473591acc4752d25a86c8d3621e8fced2f42c25e9b86c8e8a46c439371f829237a81fe469b136a91e428d0e48d3681216a11334f63626d4f919f66acb)
(br 153
(k 6 9 0xef8e8ef41d2aa509aa96164163e485358388797d1f02fa2e6b0750825295266168cac485a7596f5)
(br 167
(k 7 10 0x918aa45c1c548fb0b12345bf44847d85a021164a967237e8fd86a94436561e6811f494a6ab3859454d5294860eaf04dc05e6406562cc4aa6c22d3701116fd9187d117230ef3e916a585c748f8b33f6464d4fd8387e946950da7e82fc8d32b31233eb2e16f5)
(k 6 10 0x4767e9dc2c1eb0f41880c2d672b1eacb1fa0814aa8a9b2cd5e242a2c354a26c8793f50d1f12b2b3be16a58e93b10fa1a332b48c4c54a91c2dea99)))))
(br 81
(br 97
(k 7 11 0x3bc8d9de8f20a48deacb1093f5657aa2e4348cc24f541e6a23735a39d43bccb99838afca728e1d66acb1359e97f378d9091170d3be471d04d9096591d10331424eb351354da96470126a8d94e4d97e4ce0ef3)
(br 121
(k 6 9 0x8ca9cbf10ba2a0a23c85a9d0727650afe6a7d10b23a256333b49d664d54eaf20e1528b478a7c2c4ec65664cc4261b3b11984cd57ea510f8f896d3c2ce6b0991884acca7a2e769b)
(br 101
(k 7 11 0x20287885cd44069f238ea6c1368586a8a85896a8b0d918a2c8e3a3bd0b2731b43e0a2368524e4f6364cd01918588ea9f859f429891c04ca8ca1c2035791a6e6b0923a2a73914e27cfb358593329e99c2d0d26a9389d9cc264642d3b10b848fa4dc8e1ef5)
(br 133
(br 82
(k 6 9 0x7910680a050921e80a649893920331259454e531a9c1422d060e53e22d17424ea1f48b1530980cd4a793108b555dd358b91f2fc9b548b31de41afcf22fc33accef2025750622cb3b295d331d)
(k 7 11 0x41426ca74287d4aa0a43e8aaf10647e1f0924e8b85993653d4e72262b329d1f87bd48ea12514b8a1e4fd244393f537ac8c07b9d62e45c7536136599068b0834d9f4a75783c8f74d8af26cc31717e8b083a2e722c53e7d0f257a9dea22e8cbbc8cd3c4687d26ceb1d1665fa7c26e2e918bf93c061335))
(k 7 11 0x1019aa9ea5045c769e8bbd480a6c3d64e514f58c93b21ca54066a26b014dc2429d5e21e4fbf40eb358bc3505528ef276bf1438b9de9b8e8a52ca7526e77c742a6a79ea6f0517e15745d36439d54e27ca109b2d90e75778accf4a39d49f9bcd6131b)))))
(br 87
(k 7 10 0x13f3503ecd53f4f11795a8683a0c4e484c0494a870f409211331d52880984a722e6a574878a585a6425a27e6a49ab9053d61f1795acc2ce56c307b12a8b20e0e2642d87d51632217358ed3c42a0a9ac25364d51d10da2a3b2b2132713261c850f59822d1b86cbc26c8b97a168dcd48ec854ef3)
(br 75
(br 97
(k 6 9 0x1731d406468da6c4764616c90d0e36a70595c9065248d88f99ae48382a032b20a84901414a19389aa42f349d337b8475fa754ae36cb)
(k 7 10 0x1171024c484cd51d3a9cca783aa033584c8c3d6569188ec5e86121b5a9c3f63f170f7099fa0c21293a0c4cd4385a9d4a216a72171f24f2b5c84761ea742536f303e8eaa914ea7c75364150b23aa2a644d61659c46e56a182a1f335c853c2c43d4f3326687c8dea46c82a3a0eb1d9accc99a4ef325a868549370fa28b90ea9b21e6a525357ac8e12cb))
(br 84
(k 7 11 0x1fc8793b5164298a3a475019a9cc4d613231015f94e29d7223ca745853a130f23a84bdca7a2d36f30f34787f4f8f35153343d1621ea720249de68f39879c24379e695ccc9f5c91d4248ebdca188eced317990991c3d36cb12b4392b09e9fe3af74d9054041e73362c1c406564fde69b2368090d4043fc1656bf13526a758ea0249d3379b2d16c3)
(k 7 10 0x3d51d29c4ad237aa3a8b27a48e3b0912b476163f64645d0942c1fa677aa2e4e3d52b1ea8ec2dee19d4341c2963a23b177a93d84c2c414f58bcae1eb327e87aba5390d0a7389331d528a7c350521e859371d5c89b07f5288dd95370d84bcc29e3a23a86a657221733216f713b4cd234593248d4f0f7a89697487a049690f86c8c93a1f051059393991bd612cb))))))
(br 98
(br 87
(k 7 12 0x24213f4f4d94e2871741c2c41e56c314f29d079a84068aa7a4a9b13e59d168395bcc08d8b91783cd44e90743d1b2913b1112287c165653c1ef354a62a82a232b257070a794a4b0f798fd234a7a528ca9c94a0a1eb291069085748cd50546939414a57ec5e16b3)
(br 84
(k 7 10 0x20516b316288b2c82bf40b71b3dcfa45d0f82a6c53d965594e8b93345c8bc9c65899b2d2f4f82ae421eb33cd054e8f31662ce1622de715416ba48445cc4ab2cdfaa50fa7e92d091406468bbf5624dccb09119e370724e7bc066a4b52b1354ae5af38884fe2af303f9f51622d2d88cac95c5c7997e16b95a2dde1e695a2c9765c9c9ba927982e9975995c6e0ac3)
(k 7 11 0x22eb12e45290f26a4fc2d727aaac2670b44499c1572cb080a6c8da9c828e27acae2ec322e07b32e4a20cbf45a0622828cb041a062eab09fa051612b40a2ca78890f82acdea29c8b9de59c1572106459deab3cc339e67b93b878479e68b93acd4a9d)))
(br 92
(br 130
(br 93
(k 5 8 0x8693e5988e9d47d54a947e8ef99899aa499bbe129d20e77821cc24e974cb959313d64a95)
(k 7 12 0x1ccf310f1fd2a49e1a0e649ccddecb21650d2549d2b87acc659860f695b0c469263a8c33fb2e4e11b3d2744ac61cf63a849d6361cc41e6695aac53936f332c95ace1ea921253c3bd1a4a94a7315246d2a9b8583093a4ad5209d49c75df336584daa487c344acade611aa961a5c4aa0e12a838592b2a44da55e64952721e8bcac8bc2d66af))
(br 122
(k 7 9 0x32c858cb91a5c52aec4ad9625cbb9191d444a74251785a7c26b174cc47457cd62e9b859962232520e48d36476167ea65769511121665c761e2c465a16997b89923488a3b0b5789292ab12940f71d85a6576b3)
(br 126
(k 7 9 0x8d90185a5c9d11b86aec1772386896c5c658c34b95e295770dacac48d93e32cc38090b266cb30d2e1174191759c2d5e46c4dc2c27e16af26692aed622168da5c85854b0e4630e36bb52cd4578972be02928ef2cd0a176610af85977014a8972ed4a24ab30a7255378dc8459c5c5dbbd3b1d)
(br 134
(br 82
(k 7 10 0x55967174243cc758db0c1061bd36f720e4dc3de63dd0f59a7420e162372b618849433ba6d2b79a5c1e4f7a289d15195a367f16646ca69b928a93bc2cd0791a37358492346d0727e8dcac95936a93bd860fe4d9b532bb)
(k 7 10 0x1671704d5370ba7a5c2ce5623485ac43fa653653e0eaf22258911136b1928ef41c1845541a6d32bb08ba56b23ccbb1972788843ceef321eb3084aed1bb28f32eeaa752544e6869389348d1b4dc963a9d))
(k 6 9 0x9b2361d666ab2cc4ad264db0c619e6858f327f0b80a5c778a979892bdd0f59a7424a84cd52b4f861a6c61cad5248d2b42d6609729ccc3e98701425debb)))))
(br 122
(br 89
(k 6 9 0x1234ac658fd45c9c9592d256859174948bdc08ba4c5e56918cb92c3c4d54913a9f1fb0f91893a7c91c3e16a31fa5247724a379328321e7ea2d3a43cfd1fa9910f7ea2d2abb)
(k 7 11 0x65a8cfa7ec2c2edfa84c8c1f5255d8bb0834ec3d962ba8b2ac45b2c888f79a8459753a4165abb4acac524952b23f652814d4456562065214357bf66a9b0fd9a89aa450f409354fa8e164ad871704da5c26b1741abc48d277ea2e1661895bdca1a470f65845c2c4248b91c3c48d969f5191f10643c7f4a99661cac4d84bbf52a65c8d770d))
(br 126
(k 7 11 0x1019aaa48b936a314687acc46cfa4aa4a20e8b86925599debb176518954d91785abc8093e86a2e245de135ad92a8cc5c9a94f45a9453d4b0b5987d25291a2c5f9173565c9c658ef83a2e29c9b43423c9b45bbc971664d88b65aa4bb91883cd51743636c3)
(br 130
(k 6 10 0x42d2b12b9a859cac46c5d1b2568dc354ac3117479de1172b7991710d2461679a2d6665854923352958727079cdca732d5249d0b5991b2729ac2e2e2ec5d851cd62e8fc2ddf09)
(br 134
(br 82
(k 7 10 0x11b0653bd3e43d3645c8b26e16a3095c3d3a20287c2493c2d46b314e4944aeba2349b0b6a9b2a2e762fc59a342ce468daa44fd45918a9274515176597a6c97a6f1984bcc28ca2a1e8b496761471b1454d8b351c8e12bb12e17f1b4acfe25ef315f2ba291b26d460da2da6d76c3)
(k 6 9 0x4d68b2b5d88385883a574579abc4da4e13e5dd650f0bb4d99651c6c17e73a388525f15acbcc32c599cc5da1e9bb2c8e129d))
(k 7 9 0x2ccef4ac5f9363bd0626f0b1072b599945997695117136ef518a34ac85bbd761468f2fc2da6d527d1e645d2b3bd8628d668d106147174d88ba6c8ba4ab3528f32568591652acc2548b4465677b2e4e26c41c5c859374954991acc32c9b8d93385bbe129d))))))))
(br 93
(br 94
(br 132
(br 78
(k 7 13 0x2468349c40841a0646fd0a548d070b24e58bbc76a1a929ea828549dc4ca0c8990818d0e772248588cd167649ea6495054388cd646752a0d0210e6510e8358b2c92a424844eee32509ea76cbb2a8a92c6432e4648d21a2a4b2d23e92c150227b19514f549465a4b2d4144ec51c8d066558a6c102631e6771bc32e1e51a0d36a1)
(br 141
(k 7 9 0x186a12924d543070a930d42fb2a68293583830c7e4a9b0a3588511950b2168128a92a6ab14d89aa4af34cc4d536a350bbc2054a146810cab13e891a7c39aa42a642a54492f194a348c97ade4bd4d3624e77a6b6342ca510f318de3fa6d42cb)
(br 134
(k 6 9 0xb1c7c0aaa559c3c20f4715165cee1e14acb15b6594f80a6c58cfeef97bcc2328351828e034f4d897a1c7992551d3d661534928ea491908740bf68a9aa0e0e515354ec52a6a7ac9d9723)
(br 64
(br 169
(k 7 12 0x1fa83092a8e460771f8a71f85a6c4066a465017e852936fd92833c950185acc137058f8fd9184ce33054d4fd4847e84dc866b019789928414cc24850142a6e4afb026cb659cbdf69991949616ef0571f64e294a2a4a9924ea3398195197ea94418fa49d0b328658ca8d0e48d36cb)
(k 6 8 0x8fd2447e1683242a110f9190b0c32341a4a9b1367d921496163f47321c92a6e46b327691a164666a152a590b2c92a3e49616ef))
(k 5 6 0x2c44664685a6426646419de9b13254832a64c243c4dc7d62cb)))))
(br 126
(br 97
(k 7 9 0x3bc94c1c4b43bd44aa1542c68a8b83c8c4b95efb04c4a2b13bc6c21c7f20d3220c5b09e8da0e7da1d02ad1027b883a42a9a045165a4b480996c70d9184850258c94458c62c4ee9507fa1a3e4c4a254531329c6369b)
(br 122
(k 5 7 0x9526426d124c9231326f8cca4485330d037c7cfb3882653391c65620cb07466429d)
(k 7 13 0xfb90a0247d2342c4d6164d6474510a465052a90b48d1729095194ef4c82892e952c6ef7d8309964a0e30776c6e629b0e23b4928ed3eec624685acc91b2d163ed197bd4d022652586820e7719037ced518c9c49d93b32c853a0ed839f695090bb419643259d8893b6629b0fb8f8928a1c85db3b4c4eecb0e23b662ef8da948d841cce0e0ca995991b23640d15f6af)))
(br 123
(k 7 11 0xf50f5a1a0228a8e99486a032d42896a3a61c355223af306fa1c9486bb53a9b11d3d61e474968993c8af2949b4ecae1a09da28a590d3c90a64136a14ec9616b3101079a2a42242993b48b93c354a51c54cd454a42a58e90f21e85a75eacb25a27492a3b0ba288db0d1d3d642fb)
(k 7 12 0x1023890d80a94494ed59abc9288176a6c41cb357901237314dcb4959ea166af085a2a3a9b2948fa8665a1af54c9311314dbccf59289b3d5db2120e21b4523a82a035d3b5362468b116a565aa44d8ed598ed9d89294ab332e4e495218e892dc445ce499a4ab1105929253792b32d162772b76d4479a0e658eda1c85ea9d))))
(br 92
(br 126
(br 130
(k 6 8 0xed49d1f4c43ee3e254a58da7c49d09859f6b323610b07618ad32c428614a93b0799be4067b1c7df625448ab4a52c458a7666ef)
(br 150
(k 7 11 0x30d25196839673b09930d2a42c8c18751426476510753d3212ac3868fb598236fb40a144ca55df29080a55de1f69510a41c9348d2a9990c74948c33ee364249590891c24c33ee02214545867da5563350bfa99de1365f93b1b9290f47cef05d4a93a59533079984d81752a7783c6d86f913e425072631b778495f2914e89dbbc32df22776177c6d0f11b7c91b778b39ac1d2aed)
(br 50
(k 7 11 0x12914b1d3b4598712cc54c054a0fb57c2c57c1c9d93f1b1670940cd41f6598613ed2b35408b31671d4c84ec754b210678fa0e2671d3b61223a9497c84a673b04ee86aaa46e24a5354eec298bb636ef0b2a6483b0ced1da494ed6597e262ed77d5636f9)
(k 7 11 0x52c741032746ddeed09549636f91da1f6ad9a9ea3ec91acc546470d13b8dbbd4a0ef98c742a31b7dcd52a5124e2fe36495099189dc6dde26c85a36950ef8dab44250b9390d4264627c99bbe36b19a93512a10b42acc954cc849da668dbbe3a1965f84a95b3377c6df23e48dbbc9d21e262ef8da55db55))))
(br 132
(br 118
(k 6 10 0x41c5f99683c8c8d81dea3450814d87d4f87550cd6470d17e46d23236286473583aa4244a91233591acc1229894327999632629109139850cbd274527aaacce36ef)
(k 7 12 0x1d523284b124244501485522747906f90a1566142851f61c636859fc85a765553d8dc8450ccdde0f346ddf1d1078d880a6cbf41e473586a940935fa0f3586888c75dead13e14b3559bd432c56a7efb18699c7d5243d2724f0b5991d42c204e64998648c7d2713a56ccddf05))
(br 123
(k 7 12 0x1f224d521867dc8430e42a952c748e921888950994ea3ab385bd4529254e84b50b21049a852d4ec948db0d362ccbf1662ce4acb9389ca434f0b31dd0a0dea14ec9616236c354c3446df22cc5449dcb6569b878a18691d27a96c4495c3552ed)
(k 7 10 0xa59093b0d07cac65a2bd2d27642f5058cb60a4b49d7c89589d839970554ccc294f38682ce4e9d82882cb52113a9f096c8c9093af34d8416929d85acdeb2515113af983820d227f25a4ec9c4b49f2552254496be4954ea6e5625624c714ea6d661269d9454dcac25691a6e8b0720e13b4595acd52ed))))
(br 86
(br 119
(br 132
(k 7 10 0x4bc8aa0b1f2772742c76899c551f2e9334651f9cd1476927828a7c468a1db4524f154152247c82a3a2b91d79cbd369d216ab0a288ed8cff2f79c349a9494d4ed50851cd5624d545888b1266a12054a4753503494b498e9daa14ed223b448c7448cd42c65e9ac342863a1e49176ce5371b)
(k 7 9 0x46c0eaa14e8aba7ea18da6c4ccae2653a558993b4fb8da448d87c8f94eccc5993af30ed7cc6d232726626681338ab436c6136f33ecb6c31050df1d4e94a245f613b58a9476a929d912918d91f4cd86fd))
(br 134
(k 7 10 0x3dcfd22a7ec047a8af21ef54e9522bca53d493953018a8185eab1405fa991362bd52294f5a88a98084ecaca97b842acc93a062aed2361531f237070da2c52a14a9a9b6032b8a841e6a8112ab111b4088325563237eb0c97a3610ea92a29aa6e460b3509072cd623f53540c8d0626af3149528b39ac8e0309)
(br 124
(k 6 11 0x1ea4c84d89cd0d231d3d5db0f23e47457923271298c8fef52369b4c820d227acadda4ac8dc7d8623a7acad3323b1b7dc54262993b63623e83c6d86fd)
(br 89
(k 7 10 0x4d952768af7d8ed3eea7151237dbf48594991893c2c9a9db23a9c247a9f6768ed87826d027910241a4448bb43c906fb8a8fb7eca4879278a9fa293153f55e43ca2c2d193f5ea7d8fb12b8aa32f72570f3f5da10257a0c2449b91d26129d)
(k 7 11 0x4453a4cbd47abb412319475f676bdc859ea3d49b3c8f51297aa1ca8abc4068a8da6df63d49b11b276b291768ab0b1a892287156f561c542bdda26d2b1373f2563cd367dabe2a7e8fb47d4f48c5f9f683a47358490123e405f6fd1f70922a84bb47da1305a98872bc76a6d3a0be4dc1c8ea12255867717e255f75317e7dcfc3de3a30e0a474c376cae36a9)))))
(br 126
(br 119
(k 6 8 0x9b20a4ee324661aa512ac326647d27a995686c2413b8ca0b3384899c1414a8399c664e9d13b4d6124d428ced4a28d371b)
(k 7 12 0x38c6c39956bf21226c8b52845a9636cb2362ad7e46d969f0999f71b2890641cf523ec355a5485905929f60e68584acc4654a08b5992b237a92747c5f93565c6c466762742cccbaca165a53d072ccbf21ecba2883a166b238484d5368394346c8d9170791a55870d17e4d814c8399c1d5e11b8f9190a31b83a5586f9))
(br 122
(k 7 11 0x2ae1f2d1f23e494a565a2acfb1513559c2449c45c2e2a26a42c8e130d04452345c543e92345c3d2a20c6f22c9fbec48e328894585bdc8c92d4585f24e2fa6485d264b0f4256622c8ca5af70b34cc3c4664709869333ccfb0831169599c3df29d)
(br 134
(k 7 10 0x839524ad078a88326d3aaf22a4ad2346cf7a2b0c9289aa16a127461aa5ee3bc919e6518b33bd174f216778b33bc59cae4f2523e95a0e77b0e2aa521e8d9e64541c55b20e0f4591893a3641e475521e778fea14293b2363992e3b9193be7623277d665ef3136232a52336583c8d3b09)
(k 7 12 0x30cdb3d10a549f43283691684acca93be7a4acef17e398caa93ed141f5f6839964257e1f69fa6ccb13f7d8fabf54883b0e5613665cf432d467d77c6c549664ad073ed5e1e6b34ac5fbe47cbbe4e26c5164a41a92b32669792f4ce9e9391b4bd36ef84a749892b9384ad339388d8e695619b47791b5493149cc34a9f62a1665f99627b3377c9d3a46c3bccb549f44bd275991f26c4f6672777a761305)))))))
(br 123
(br 84
(br 98
(br 97
(k 7 11 0x15a80bec4d4534b916cb166445151942ce3a737d877658bf32d173711196a3a2228ea5d9625b1744c3c90a3fc7536b907f8e91d8b845e3acb99819e9e9bc853389aac3f62e26c8b5f9474e49ea6f1d6589112290c75f61366324243d4e271b)
(br 101
(k 7 10 0x4bcd488cb4103354465a7ea447991b89a6c889214c5fa465214467a23cb326cab16679a2e6aa51215e9f23e5119e88bc465ab91e6998a54e8a524445922b39b822ce689a5c9b8d83ea944d9bd7244488ae49b0ee4cd2139a95571d)
(k 7 10 0x2fc4550111b328e64ec75f68b11d3b572256b94797e0a599c74474a6b97d87f14c8e8fe8f89aac46df61f6b946e860a4c6e3a2931d5cbee46404b97984e52d47c5c7d9354aca3a572176c6e269b1e6ae8fd576621d490a955d8e848c9d1310b44e42296bb1d4c885a3c5caac23ab921a6c48a622ae3a8b8b89a87b96c4c14b4f908b948c75f62562acb97dc748ca4223cab96c4ddab3)))
(br 94
(br 154
(k 7 10 0x4242470184a3a79a2c2947d898a55fa8c12e773d8ad7d880a2d7ec32260e2f323b0b0a396c4e1a4745194390c4e369b12e478a3203093e91b44d094d884a6c4062ea31e68b529214044863b1b11bb18a8a6c8b38c348e8f345cdd86cb)
(k 7 10 0x1372d12d89b0cb905ccb50d4d840cbd97091464d89b61845b0c5c93a9b91c748e865ac4899965cc848ec065a4f4658654d973211721e70d61887b2e1226ca3242619472389cb41974790a031db2a1430c9b8ca42232cb485fa54442cf330d134d9972186828d7e658514dc863aa5))
(br 118
(k 6 8 0x1f68493589acc3ba1a4244266b1340b0c21f114742ac9b488fb226ab2269b88cb52a22e84a1b39474a8c454ab9)
(br 126
(k 6 9 0x11d859f6b309abee36c324298a024f5312031d5288db0c4ab2df2b90c3599364659642484a14959691521e8dbe662186bf216b326c8b9318dbec436724551746d22cb0ab22efb22ecb46c066ab1)
(k 7 11 0x4450145d2b2121cdf624c9b378ab3ec4f51acb26d872114623c9d5988bc6d861d47da4cc35cab44a851c64fa2fcb313745b2d1a3cd274245992b4dc4d3a28c1227b26d320879bc2e12245f6b30fb9b9134de36c356c547ca2249d1304565a8cd65e7095891330c545f230e22b94a89b09989a3a44e12b309aa3ab3899134d9112227f28e36c35690923a90b0c9c88b424c39a8c38cac54b0d)))))
(br 78
(br 88
(br 126
(k 5 7 0x21a8bb2cfb0f543525ac87dc2459d3c92a1a9b9ca3465947425f719)
(br 134
(k 6 10 0x1272b2939134da843d69220d0faca351911192851c9487a2d424ac65c9e33450b93d50f4ad9622f594a51189826e231379cb445a2e42c798ea9b1728d92841a2d4b3922614246c9444d372d465e709)
(k 7 9 0x1130ee5153632c2426d5e42d72061a2a6c4e536a389885acccb28e879e69b84c94899298589922e222f44fcae32525171362cd3e32e1ebd84894c5e5af5156459064d88b2acfb4f92b3eccb8b895bcc558959f537137c896bed0b2332b23285c24968a7c2ccf132263ce1665a561232b45c9d6715)))
(br 94
(br 80
(k 5 8 0x32c3d92717d16b322643a8c518c614684a2f39226973a822ca39cc95e69b)
(k 7 12 0x2269b2cc459dacb9c8a2ace56435e62d30d051d0d362cc8ca6d1632ddb3907ac8d664dbf4659232172559879c953709b8a047d838a8d7e0e6970e2a314af365844e8e1ed3276cac87a123b52b33899425e6cb0ee518f626492c24e70b10b4fa3afb1ea1954a8b5996948c91cb4918a365a56123a4cb6261131ebb6870f14628e262271b246236276f3887dc6d727514544e4a32d1384bcd3721))
(br 98
(k 7 11 0x8145acc4e5021671548c5c14b1709991892cfd1752acd2212359a640ee39a6491a568b59a96431d10244c2e49b89ace42f924e117279f84d966418ca5fbcdf23e4658a84c9964226cb93ec89c5c899138ec865b11)
(br 92
(k 7 9 0x2170d1114fbec2361a5c51d4447ea55f693143899e62431d444ed4a876c4df29b222475112227ebb52acb2229087724f2b0e70b21230a6e1a42c8e9844851a44616997a8cb11b0b11a8ebedfa27284a349c8e247a6c7dbf5dab3)
(k 6 10 0x1f2910a3859f6f50be769293b5421470b88840a0c7c942889da7b5790b24e5511d7d9274cbd43e6321ec8126617153f4206727ebb522445131271d3ed0909cc650250bb536b3)))))
(br 87
(br 89
(br 92
(k 6 9 0x12b26c469327dbf47d885408fd2153248495a167dca51af51024688d8b9f6c511a2649091a9b42839a64a1a5e79a6d02bd1f6ed)
(br 98
(k 6 9 0xed242a51f676a4445847513377d9cc4b5157da163b626454fd1ea52c8491a98bd2028592d79a2c9787b89b0c1227b9a92d88a5efb12d89bb68a81)
(k 7 12 0x1e47da1c7a88d8a9fa769ec968a12567da462a7e8889f72d4241ee567da17153f66e6508d26e264548ac5e5645e170d232768ed1daf59c8f5968ed0ed8982d8c35b80cd61244d2b2273509b1da7b89a567da3426e26959f71909950a1e8bc2e2a45d293edfa81095c350f44e5a848fd3881f737328e69f28ef39083090b0d26e738090d40480cb48094579c8485bf425a9ac4d5a495357993580c2502bd)))
(br 125
(k 7 10 0xfd12d7aae44bd06c509a98b3945506ad18a8b11d6291d18a8a94353dfb018b88aac48e91d41b165625aa8c5d5a9512d7a9fa3f4a1bd49cbb5720ed14d3713153909cc102889db213f6868362a7c809211434fa027328a90c4d362b586bd)
(k 7 13 0x10b115589154858a10315435e72b10d2ad063e517568931daab5c8f920c45d02c308d7c8834a93eab6282b4d6c31014288156a8d7b1305ea8c1294d562fd4097a4fd0d2b858b92b44551d95895c55f2c524a54486c0447657214290b84af5e613e86bd44b55a22f437a92d76ae49091d4d488c853e243257c8f913f2176a2ec511b4491a408ed4b88d20240cb5214288111a4090ab984af6269b)))
(br 94
(br 132
(k 7 12 0x92a02bf09b11f5b9193d49616b311685845c8c42a6af310a30c2d7e1172342d673708d408975085721d664e44ed35428579cc35361369da17392172716280a151f1312d26a8b821d1e75a9c65024656208f3acd5424ee1e8e8a9cee02cb)
(k 7 10 0x1031314a3d54214b0b598c3132a55f8a53d480cd4879e59632d0b44c80a272928689c6d372122e0fb134796614d9610280a353610eb3202cb0e261afc4354f8ea021028d0966589a6e4211d65b0c8ea0223cb3202cba788b9acb356859a2e814dc4e5a850272817ac2d660e280a9438a02c35f880c8c495ea8ec2ca1c6d3626c9ca1e8ea02a522e99a36c30e240a3a87bd596fd))
(br 88
(k 7 13 0x45c46acc93a3213b42d1392a6a9b4662a2350b0d18608d26e6b13849133e5170859573589a7c42616b38aab44b50244c854248b86889a3d3e44ccb10956c2d66f511b434f947885a370d3e5364248b26a2951e1eb3b2767ad0d4f40c5c61be59611e23d372308f46c2d66fd)
(k 6 10 0x4fc95226f907aa06271727c61a7e49c6190680a1485c562e7c8a53b485c253ebf1134d88ece4528a540bf5158584dc8c0f68d10286a6e6b130a54451e226a9a6f3540c2e121358489b8ac4ddab3))))))
(br 126
(br 87
(br 125
(br 94
(k 6 10 0x25aa8c5c2049d99c649ac842e66a8ca4a58e428da7c61906ad11b26e8da96431d26e4a439cd62e2e492c267f01)
(br 89
(k 6 8 0x1218ecdc96a72948ad9b89910139a35724ed0719d03170671edda45d19455024a6024e501414a512246502ed62839c5c40c8476c05733f)
(k 7 11 0x10649c742368b8e93b475dac518a2ac44a0c9307380ae458d06b129e5693558b0d2a202b924c22b3526af5b1a0c419396293956b0d031720a20d4a7688340a422031d3b52108d3b4e650d0645ec654637355c812a732c6832e94b591062acb929ac68dcd5629f236474b1559013b57218a485729f47445ec70139890c743152256891287218ec6d261571723a56c6d86a9)))
(br 133
(br 89
(k 7 13 0x1722ea4442441a9e6a404de1bd5a8d26422c80a9e6abd09d48a4243602a52722e6e20732a6fb575bd09808a7ced09908bd315012b65231480af64a4a61e2642f5165f4dc9c862a449f0beadb8d3e4e81)
(k 7 11 0xc526a51ac4bd172999460815cc5d070708d40841a148d86843c838ba02815ea9c29e7e2047aac4bd8b858c5d3e12a5e98a58a7c9f935b1c069e404629629f8389288517a738bd0c26ab12f42c4ba40d8e2f074182da050d07324a8bce50940af5469b))
(k 6 10 0x106459570723a314b12f64a2f5217691d8b88d15abd08156b0d4e2668ba548ba42c511d24448bb5522a53eb91455ea8c2454e6290d56b0e0f1b)))
(br 81
(br 94
(br 97
(k 7 11 0x11712a5f90132c9c1cd7e4a54e4788ec7c8ec5d973317e458a70cabf080c5cef35a3e960754255a811014090147d2d3608ca13533a86749e028112780a3d0d65c8c4d5196597e4d91e2869b13138afc91c1e3a2fc8f524952622156240a9d5b1b)
(br 101
(k 7 10 0x8f548835894f46502233394050f0922e20309476468d898d9c31a9d092468b45e1e9b11b3b4f2127329e64214c9b0de49d1b76d1cb293b0f408a8c5c5164e8dbb4e249c8f24f0d27622e4e6580a9421a8b4264e0c327859354762e277454361ef5)
(br 133
(k 7 11 0x2048ea034f539011024fd27a79cd664055a5fc249487398873254e2589531c44eac64649c53a1230ab45994f3916653c3d02f523a80901548735888dc944793a32c26461333f20287a2c8bbd447d314961e24a32d4e030940a6c4944dc8340c24549028b3a8991c6a24153a102510a9849324599602a5)
(k 7 9 0x14f52c4c90258a96f50798491687127458ed404389029d9d837a048f27696a513a478ad475019f89d20430a1e1e9b08c9cc39a3c3b50258ab4bf8489f41c8ebbc77ab48f1253aa42474e2bf528525258492398c3c2c498aa612ad24238c75371b))))
(br 88
(br 97
(k 6 10 0x46d173e4a5a66ef117a58918da9c409524fc8f77a1a8da6c3e63e4244551947bbd0d9188f1367ad2d338b8f924636cb2368b9f227e9b2addead)
(br 101
(k 7 10 0x4a447903171133521e77a6c86a2e8284fc6c398b641c9e6a3bd0d4ec241f48b26f0993a362672311e4ec9d1b7792710f8cc261a4650523686cd44e89da7891cf51947c9c14d1a8c88d9acee2ea513e85891c3e1a27c86c3e2ef5)
(br 141
(k 5 8 0x10701dcd612ef11724eef5290d45c27cad9abbe128f091468ef56a9c989172a6122b5de9b)
(k 7 11 0x8b2b68cc5c9b1358b94b43e4aa5093d6e2e2354e92bd44966ea2aca1035b4dd459a8adc3cadc9e1b09041c9d1e2128f26d5251446a0a8124e9d1eb2906f9f8ce48d278480c35b84c9d1e27e93c24e7355989b93d4de0a9ac244088f2ac5687346a066af52729289b4e91e2b66e23e6a4260aa58b8b08ad236b294bd40a2a559c9e1b0b))))
(k 7 10 0x5292254c2c3e5231b0917a93b4d54a093a066b5b26a52c06122048704096e7635a449b76880a949114a10191a4f35415030985acc8b9de102549df4b03aa067e9b9188109aa04eaa90a740c3453be636c3)))
(br 97
(br 141
(k 6 10 0x161119a2a12b14847d81ce7f195387f22d362c5050a758cd4f95f858cd498be596911365fac21cccb26c62afe42292a1c85f609fd6d7e65b1515988a1921a39cc8b83c7448c91cd6e248cf948a62ad)
(k 7 10 0x8e8ce4e43acf49ac059717212425971f084a2eb94d88bae5972312214f093a83aa3a9b172fb1de8b91cfc2fd16075a9a2e9721a8b65c9c539073bc8fa0eb93d91647507122bf5591f26a24e2e8ca0445d2eb911d8baaca2a2d9733))
(br 101
(br 92
(k 6 10 0x45c4dc8c489612fc4b49db08f9a7a5e3b3326609d8e922809ce2e4ee13270bd29493236429889aa0b3d4242fbed3e2768d3e5231b13d7c905849014f62f0f)
(k 7 12 0x8b91717f3545ac43991e558938dc7491a1e3e4bd476369b13645e0a11b9aa448b92746e6a829cd0a2a69723282a9c80a3c8da1e46d0f91a6d7b091174251e45d234cd271e48ea7480c252e0e649a4425ca69f11245d8b1d8d886c249da128ec5e1e21f2321f3340456646405599d93182880d15372431b8eb144f64e8da6646c51273192350f91ac516a5))
(br 89
(k 6 8 0x9ca02a542445662202a58ec2c594b8c06123b63b231099d82951e91475164244750152852a0a8f48a2e172722e41e122e50908d5cc05da47484cc6170f)
(br 125
(k 7 9 0x2869b2e42f6125c9cc5ca4c48e1248d724243154a849cc84c8d173f1724251d2e556244b0a425ec75173304dcd5625e876a45315c8b113d589228b09b5e9d61222c5ca4c24d225c97c14b216284997d7273296a388b9fc97a1a6e3b1b)
(k 7 11 0x399370914a4843b6429b8eb148e8c2474a60c262c762e414a5849611369176ae40e699c754a20e73425335c9174851d43c4bc6c101a7cfe3a1030520284a95724d5055888ea62849441d5019a9957a7304063b3f22e9e4fd3584c8d370b)))))))
(br 94
(br 89
(k 6 11 0x1474b1ed1a8c8ada02a326a7b939010de4bd030f4dc4c2366a8c897a4a9a98444e4280a153629eb993bcc4d6424da32fb2024dc42ae66a14f4dee280c9493a1f050f319ee280cd5030b)
(k 7 11 0x2030b08151901216812e5071307b22de661c1c4691915a8d8d9053d456a0335858a5c4c5455b1b6187b46d0b121a5a366324285a1a8da2de6a70f385841a0420d733546856b0c8b54bec1474f859f62b72f24285cfc3d52183c3c7dc6de64044bd21a292f869054947aa5a92ac492a5a81486a70f28a524a3ce60a928b12066a90c6e269b))
(br 86
(k 7 11 0x9b30c79a370d09aa6e267d836cd5e69f26a829263b489c15361058da9c9fbed86a91f6123058588ac44ed127899f62333785c1442ced4566e4de224de0335409152171d2923ec93c2d03053b53a25e4753540676f30a39ac4e1ab3)
(k 7 10 0x3d4a9041cdc4093f1382848a1e8127deb170a32ac9b898a725e0832ed653a9b79c3444c9f136a91228790b4eace0a22e8d1f69f1e685a228293a2043cc9142cd51ab37a8469524d5371325a9aacddab9)))))))))
(br 118
(br 96
(br 101
(br 119
(br 141
(k 6 9 0x15915928e0e7e93188a42a520e2ed317e94b27afd88856d652f7cae42acfa5089c9772f5c8875685ca7c43ab67a2aaa12aa9eab54709)
(br 132
(k 7 12 0x47c26447a94ab8093d1fb4955507270aac9d06bb12e5095a4f8a15d84e93e52bd447d274fae4a10b94bab60a272891eaa5272b92849f12ead4389f14a5553a50aed7e45c8fa2f450738f8a13d4ad27e2a555312aaf593d4caa87d98ca54733)
(k 7 9 0x4b9335197731266c3021e03234cd2e5dae44c60a18a2ecbf5c94956d0e222b42aeb231652910d22ca944ba7a5f90eb980c9c9989295afd93883a8c95a0e41d46a1146ad619392460a3a49f459a5c4499be5eb15)))
(br 124
(br 98
(k 6 8 0xf10875c92b126ad1729f13e95a5e271b0ab5c8a125c3eaacad89bdc808f120289a3d42226815691744d4eeb)
(br 126
(k 5 8 0x9f061d2d4646d3752dd64bab48da3a5d8bb5cc1c3ad1d518f72369f5c85dae4c33ad5b25)
(k 7 12 0xf708589bac56c6c22715038d56271b3ad5a41d1b1d7135c889badea1ef1146c3dd1b308ad2449fa5892ab4f73ad0b13a19fc3ae3e8d8f115a10ea12e6971b8388accc0fe6327d425c87125ca194213eaa7f56c6c23a95922635084b9227756bdc296ad2789f42bae27350f792a02146122a327d4222a7f25d5b1b2565184898d421f48156bde2609789c6c49626f75c8195425c88556c4c8f94589c05d68d)))
(br 94
(br 126
(k 5 8 0x4c5094fa2426b1b3ca0a848c394ab42b6522d6424a54701)
(k 7 13 0x759ef131ee485d7050f175c043d60a808f73d50189830e37050a3759ef13a19fc031a8c9756ca6367b856c6c272a38dc1d013dd8615b051e30175890c4cf77a8f5050a8d0f070a15693f130f51eabb3ae468d91b8998e1335050ab626075a7d129cc9430e5298ab60a8491308990a73052a69ba73097a8f50655a8a175ca48f89a9953d84bc60327))
(br 79
(br 154
(k 7 11 0x1010ad2850191a3646e270920220f3140612910a2a6e8791a26f50f18f89c9e28944e0a44dea23ef1808f545d1b44e12eb24e23efd425134b90720efd0bf91c257641d09213050a125e13138d9014248bc1427c4dd6b9)
(k 7 11 0xf50b91733982c6c41c6288fa5c7f93c1572f1127226b93c60250c23d1b3c6b2287114c5729cc9e0aeb24e18aa520ab949e363d51384901294b9203097e905272989eb2724afd75c5c49ceb928a53ac75c150950a022271b6294321327315eb21))
(k 7 14 0x3f49398af52470108db154a7a8a7082ce58aa575bec759093ae6a3d64e4945194b017e8f509353bac48636a562844dee75ab47bae40fa38cc4b944cf57bd0c27305758f57b83ea8caabd456c4e13351d65c9254adee848a355488cadeb2720e8281e672fb0a79cc15d629420d4a97272ab7bb14529d6445720a5a8d5b1f84bf50317)))))
(br 98
(br 117
(br 137
(k 6 7 0x24224cab948ab2a72115653ca50303142578819ed4e23cb925656a052611eb53dd56f914e4051e1127b23d5623c7c8f995c6d26a9)
(br 128
(k 6 10 0x1232fc39bed2b25e9389ca9cab0ab908ab9c9de3e29e1ef910f1271f48cee17247a4e5608f39c8d7ea924624c83959057d87b246872ac3ba4e3ec725612647cae5e25efb4ae4223cab4857f03)
(k 7 11 0x4855263bf41e4bf558e648453ce455c3d0625e1e67290c5d0f49be49089b93929e56a1c860a05ccad264194f0f7cbd4419268184188149c5e0a09397c5c8b93d2fd2f8ec0e521573d2fd2f1393cc5df20734587349a944752b49aa40a71d2451620526286c741abc5860a8eaac418f6a18938da9e42fb)))
(br 85
(br 137
(k 7 9 0x41c9f13ef9242256b91f5f252c4fc845c8faf988bdc90a564f92944521778ad4ac9f7cc6cb492e3e51115b1b2d85b0ce4bc8490bdd4a0892792b41cce4506743ea27129e44a22475554f52b8d96d724a50f2524527a3289f43d1d44c855f03)
(k 7 10 0xb9152414735c89f0bf173e55f073bc4494a10244d0c44a0b397a8b9044c7642af12152a3ac77e92113d224a590c763645c45d067a88352c844187ac847ab1e67117bbec40642242898ea0e11d5fc0452cf263cc42871d7d9de46e5721095b1df62967983ce54a11d9a9de4acef2628ec1e96790a7a4e2da05df053dd7303))
(br 125
(k 7 11 0x4854a5ca5c4853eaf0893d49190b1c578899ea811cc4ae72b94f89cae4489432462245e72af63bdc90a2629c40abe522bd8e1b4959647ba0b6131d73032426384f6431b31c40cc790ced4a31c7c8f98ec6c8ec0ca28a4a263b21578af295ea8b1338e8a5c5d7244c416224be3a22626b98189cc5cf9484b922e52d3d818399e5524bdf22949eabc9e9ce431d2427cc4e3693)
(k 7 10 0xb950cbf0c7528771ac795ccac8e8795c91d8d91d2bcd707256a991e2244894e83d2c358f6244b52786b33847c44b72b5c92b15eb5222408da9126a5b486371314a5f890a95de1393ca941e54e35abe0e8b))))
(br 119
(br 97
(br 129
(k 7 11 0xfa449d40fb3992a443295647c040bb4ae9321177094e851cc441e2a80a133525721558afccd2155c9aa2a92923aaa44928cb012ee52a127a91848a9c82a3c414b595a1e220cf2b26a446aa9189ae4959f692a0228c3da568788a4e2232f2ab2927aa4c9e1209d2d693111462dca626ad)
(k 7 13 0xa592320a2d5f32b1073e522a320e0f590a0a9d2aeab959f6bb5094912b829f7390a1829f72914689be55b15202404bb5c8fb1f72356bf412f8f9ec28eaabb56883a2cbb50841c33d1d4249d4b56a8e2709))
(br 93
(k 7 11 0xa3819f49087198895aae02a53d43e5033291b95890c0d1b52894c1c5253a4c55594a43030a590a0f1b84933425eaa11294e60a92a024454a28c51ca49d1495564e556530327b1b849097aab44b5338b9050732053e3dafe1214a82c460625698cbc4c91a3294a3acf636b9)
(br 85
(k 7 10 0x31c5c884a0eb99ea4251c6c496425690120253d432117e50911166924ccc54a0fb314042fcfaad14a48522a184905105b192b2dc4413b1d4da6b9ec6d73030ad5187b25c3e92256a8e4e1224f946a11f23fae48893d0fb35849f2ad8d82b5467d24a1124f5092956a445a8912791b2dae60713)
(k 7 11 0x12150a9414e5acf512809292ab1b50c2440d42455034189094256c0e265cbec31c8b938c72848b0a14e9012b6534b8480faad4083e909aa9eaa121281ab53a7b06b4897e0893d53a915092945494c255b4b89841e62910f942484c1eaaa1092a251126af9899131294d60e1433589d54554eb3d84ab636a3))))
(br 95
(br 117
(br 129
(k 7 9 0x2931d484252a988cfc2a5172f28647955938102712599c23d5a3e98d4615a5beab2f0653389e93d0d071327e1952b938f12e45094a555536d1061b54645994479729a9532b9788722c9d88b91a3c3991651dcc3c53e45caeaf01)
(k 7 10 0x2864f010e6fb088c9e0249c7dbf41cdf67ad0e421125ca3e2e6470120a7a97292c4e6a9f090cf549256b988850c852b898909354fe3ea3073428b923d4a11a8f11ab99ac8c4bcf651c4e02a915b47d439392b7d85cd2b88c9c419471f8088d24a27e6a4d6ba610f623e652847d51d2c1d495a7e8a1f66aa915a18e024d4a39ed3e95c9e26f9))
(br 129
(k 7 11 0x8d3f662a52764f549548539073b1cc879ac2426636cac8e9cd5627683262875dae4485315581ce667eaac7ea4d72fb0428ca5aca4f10ab4695273848469fa23d52ab0da7e952f15282da4c49dfaab1062950e1b51abb5cc044a4b93ec5b4982a4b67d518a311a5499c92bdc2348338871368b6b90c6368b619515519f55713)
(k 7 10 0x42552202a93e64e4acf92a454a947c9527d7b8ad27c4548abdcfaf90ad3eaa547131161729f2a5eefb07eae6460fd8b952a513e99827e6b237eae49a8509733599c260e45c0e29d2e53f237a8a19fa9f2a4f504f98c7324e2e7eae5f6bb)))
(br 92
(br 125
(k 7 12 0x226eb176514f5496a2f722245d1182a2644c8bc15d624b171438bcc5117ba7c16b1d496262ec94a4b1375be4828c324aa1a0a2b622837bb1c949257c88da4a40c167224c4f9ac8ea367ba0ac746c0c3ae8a5294514b0325288bae5e514eb23a96c0e267b91112b468f740d5b2903ac6eab3982aa4145809e494a4af74162e29ca514e4c4b32f2630581841bdc988ad41c158efd)
(br 137
(br 129
(k 7 12 0x27c8f1069d048c6ca78b5afcac4792e16d4ec30911b4b52291b2daac559264f8ee54d6f57d1eeb9a98c2b66a2ad6a495357c8eb15b290adaabe6a20eba3ae21b6ab35849c4a192b1f31b11b263513b91ec33ac8625f3d5548dc9e120a13b92e47b0c3b86b4884f9ac7723e569311e1dc97122673891b1dc95a3cb6ab9aa34142932ae5608d75cd4aac14f616c52a0aab3ad1e0939aa0a5b1293dbad4ea9)
(br 84
(k 6 9 0x849557cc6c7c8fe87cac3e47ccae367b84d4ea52a0a7787aac09ac6ceaa7077508f747cad26075aabe41d4ad27df22347980cd4889554a5019ac14f6eb)
(k 7 9 0xf709aaa29395bac87a3693a2e46d099a823e4f1124f1724e13e1280cd5d69f0771439aa7e1e27c8e87faaad6362d5257b8a1c3c4bc6ca1bdc2b49e46cc695c9d8615594d445393f4313a4f84696a9316a46a7c9f351014ad1e24a9ea6a8f4fc9dd6f9)))
(br 131
(k 7 12 0x11d0989e6963f4b59ec6c3e63610f3d1264790f2b81b0c45c95aa6361c4549fa474e34b81854c6e0aab0a9142f9a289591a50a4c3e53a839a878c5c4fcd41dc839ac0cf20f1a292346e6aa924a08311c9f9ac3ca29599ac6e86f90594247ecc54a0ca4c506fd9295950d319ac0d0e09c9650ea2aa4789527ec5c50ca1549334fcd60abb)
(k 7 10 0x1521de1ebb2567c92b63b0c43d4e9b87eb1c3caa63e1743fb1c44487cd4f282a7c29c8f3c8a723e0aa995bac23a929adfa1ed522529791487a181b4b59a98c43a969aa34295353c93543aa6570310f256c7618773dd76111958a1c166a9f093cae228fb1c24e9397be5d6f5))))
(br 86
(br 125
(br 84
(k 5 7 0x8149abc4e480c4463c74f611f1d4449cc1526eb15e1d69d539394451d20a7bca526c3)
(k 7 10 0xaf1d69f082ce5d646c9d23d86c72268a93975be42f4c77b8c740539758529d7398191331ca891b9cbadf21ef17041c45eec711144dd6f93fd0c75820dee75a062e0eb92a0444d032981824af761ca4759063dd0561ce58e2bc92a368ac4c10a8f46cc78e93992badf28d18e31c79809051e420dd661b1c3cc0e62103030f72748f61b1c61af652fd))
(br 122
(k 6 9 0x84aaca4a12eb09ccac899133c92b44e0b3575a7c539864e5095191ebd10f6184e9570f1254d557278992b44c89d0c8785d10a9f89cd4479254d6272775be48fa5622f3712788cac93c7dd6c7)
(br 131
(k 7 11 0x44c949ac9e844cd4b589c6c8a835cee0611f1740cf90f940d0e478ec4c494c4c38c260652d397c9ae36a308991a54c0e5612631abc44e067ca8e36c31464f887c4c61a8df24f438a1e48c4c424ce3193ea381aac3f451c25064a45190f31107091353c93a439de061dcaf26a46eab0926695909949fa1de36c37c931424519432910f1b5e88725230d1d8da4c619dd52bb)
(k 7 11 0x23d7a2f4a99592b63b0c87c4c549561468fa1861a3c18cf2ab31e562d45196a8f0e2ab89c0c44c89c0c8fa26f955882a6a9f2064dc9f93be493a3e918f25162651a0aa94792b1353e4a997a0a8f1864d4fd27ca93cc7d8eeb))))
(br 83
(br 122
(k 4 5 0x11312b6191355c3c7ca1247e72eb)
(br 128
(k 7 12 0x9083d9b4bd51c0c398ab106358e6a5369f228c735e88f9cd3eeb2262f58615622e0f091571317ac306190ef1a58f19590930d135598e060e678af42ad0a3991f78a7c78921a1a270375cd425caf7d878a469f12139889949e2bd7591d11d4d4f290aac1d6892456b2923a75bc606fd212899162bdf644d4620673256f1618899f43ed1f3c9cc42a3c94a464ac50e1f3d3c946f122695c15d6a9)
(k 6 8 0x3e5211214889139c0c7c92182a06eb1212855e285861d49cc14a175aa445d218d8c3819057581e663033e8af20a90bad12fd)))
(br 125
(k 7 10 0x3dc4952252c0c485493e53eeb1297b9d63d4eb30e42bb0bb908ab26226f1390c6d3e7c9fc7591b3dceb8b9490af3692275ca60652429556770af97a368b0891d6998da7e4244c8dabc4068a92badf28d04cc45c84a6ab5791b5144e91d1dd57216184045323e7a8525290847ceb3d8891323d2b80d145152180c15d6a9)
(k 6 8 0x1170ab879d72b213070eb15e3f92175c4d569f1354258675976bd20e12b87cd58609f93aae2644c4e95647c9dd6f9)))))))))
(br 92
(br 126
(br 128
(br 129
(k 7 13 0x779f647aa4a718e1dd6ab3053cdaa52d4ad2bef216b3d599ac3ae6a638931ecef41c25cb53da9e962bc52aa447ad67a790ef3d906478968f2ef0f2fbbc8ab177070f6fb0bb83a0c559d67da3ec62d43daecc72bc41d06224a26759a54a5a762d69e05aace97112ee8652dde1521ed6b3f4bdf613b9295753e46bb83a1c7d9d63acab549510b29914f9394f9199d76bf)
(k 7 10 0x737792e5db2c5a84aa6d8e4ed5e2a44db1d8625d9617e65a7c41d2a5fc5cc70d6438674aacd772325e24cc3a584aa5f3f578578bfb1c5d7647c8e93faca543ca86338619671f3dd2d8efb09f12f2fd531f9a84bc7d7a23c1372f9bc8c91bec4d4f24d53f4ac7d8eeb))
(br 125
(br 136
(br 99
(k 6 8 0x10ebb20c4de0a25c834a8f36d23e20e6e8d883a193c0e69b4f95a19c81d0d066516a2d4f246c98cfd374a93746e0a7b)
(k 7 10 0x2a45acbcaf2ec578759ec96a9219c918c925533f1263994b4b9391cd635792f4b4915d84dabc5697ea915a3de9e5f8914daee8a27e526969348dd71714b23aa98d84dcbd1b5dbbc29e871ee0a5f8a394f96a63051494e952bfb089f2c29885faaa44ad2a44495a5fbae9613a53d5e6514a4c5554a93182ab4548a7cb5515dafcb303))
(br 152
(k 6 9 0xbd40c4157a81a44599de0f31d46e06b52468d87bcbd664bc2565e5fc1d1b819debb2062ee3646e961771b7b8b1c7e0ac7)
(k 7 10 0x1055247bc94639764153a176b35a846d0eb55485aa0af740d84818bb8d8a2ab4a2881b6aee2e1eeb340cc78ed4481a363dcc52a2950f78ba06b523705b68f723705b085d92a4fd4352def1711a82c0e4a911ee1ee9f4b87bce58e4e5335d9522bcbb17c8b93f4e58eeb4ed0225497166af040c9440a562ebb08d315ee3ad3b1852ac7a88f70a9a9f397bc5c46d76ef0953dd05a7a7675cfd2319)))
(br 119
(k 7 11 0x99b0c4ac6c8291b12a829ec8ea3693aae23031336185992755c46064447c93d8891d98aae361094752f3313148c9c7c93d888a5a46631b65ad423ab38191d1372361b1c4464e232959d82aa957cc5caa8fb0946484cc66607b19d2b3107f5f8c797c460605296a719e9ac26ab0d0df28ca220a6659376398a5636bb)
(br 131
(br 93
(k 7 11 0x12b1710e5f92b034645f92af909d7c89b54881cb5354abc448e2e4ee06848912d535495f23e50345c8ba4621d3b92d9de25911a4f92327de220482a4482bc62e254bf09ec6d0e4a97ef1819f49189f2b4b525ab1a36957c84f96a52a1c95246bf81cc44c54a21c674a84c6861ee76952a298cbe0626a870ce8c93d4d5e298a5646b3)
(k 6 9 0x32c61c3c1e31709365be56a27c7f19c424f19a9f2c354c6c3155278966af047a04875a8a5c748ed0cc38d8b311a3caa494a62b5236f13d89125af11313cad44aabd5703))
(k 7 9 0x1eef91ef1711b78a740ad43be6362042cdee918baec2558e12287aa5862a4c73e63620c917591b236b52362562e5e93346df2971e25e89111b4aa5df222297274a5a462eeb65c7c548a961923598c71f25793963a0c8ba45d62a40f6ad54bac4ce2ebb5f8f922e46cf77ca5c46eaa7b966166f78ba74276863dc957c8f74ed2359aed9719)))))
(br 101
(br 120
(br 93
(k 6 9 0x263071078d84a90f079188dc16569f0ee26e564ae0e918439fc2b3354fd5cb58dc345165611a5a87726d2b0d8d92b1433346e0ef92324ae0e21c83a5646b3)
(k 7 11 0xf913584827e4e27dd72582827e6b1b8384bc4da55053fc6c8e89b9c93995bdc418bf4f9250bfa8cd656eb86a7427b1b82a223dc95868eb256f720e0ce9323c7f26a8795c6df259ad42370523e91c0446e0b2b4f90524f015e91f7c8919dc7bcac3b87bce656591ee4add6830eb95a3691a7e1a97))
(br 117
(k 7 10 0x11920b31445013d48c8ad869f220256a6d7a23691a27354fc248b92b8887a8818cc5e12bb1138089595889c057a13f3924af73d62e26df23d4bd1eaf922e232ad9789789cd612911134157a868436a2951333ed0da8a7e324147aa545452b17127a2c36222329aa7cbd84a7488897222425373d502938b9012732b062cacee931ee2b52a314ee9786843480923134ba348092644d014bb15f2b5)
(br 123
(k 7 12 0x4242ce2e13745465f291113599135ea2e86848ce6322cd0d8489cc5d0d88a744c62644c44d566312298840bd64e938b88ec4d2b5982b4bba1d448e9760bba8a4e9995849d0d2756cc509137a8a4f1186851663474ac62c741fd5a2ed5195c35f2b5)
(k 7 11 0xef1b2362b626f90738d90d4bcd4568738bc9c8fa4e2442864e7f11f43a5e664e497139554e74b11e1cd264bcf636ef107919078d87126c912d499a7e2e46c5a8ef2f8690746df2598b30989fca2a4e5e2d67b1b2aa3e875414b529662414bf50ccddebb))))
(br 86
(br 132
(br 117
(k 6 10 0x11b2468b9174045758e54c665e8dcdc97afc9e97e12e9b464a997c7c25cb57c8718189125c9b5e88f20a9b24d52434f9155b8838d5440c36a298cd6363e50328aaaaa62313)
(k 7 10 0x9a87cc6eaa46e1aaf1de3e4ef41c7ca1a77c6e26ab12f898bf44d07a58ef1525ac4e3644d07226ef55c0c2267b46c9b5491b11393be446e2683c0c8397ea90ab81bbd6a3bc8193340e5e8f46c97a369b63b0c035c0e0286cbd7e0559aa34b51064d9e4b39f220e0686a1c3fa66514438653fd4606bf83883ccc4a60e8887d4365f0346ddebb))
(br 90
(br 117
(k 6 9 0x151246273520a236f98984f91e11a713cd0c3e5139392f1b86cc444e629e91f44e6a15f3597823cf30d49d2347e7301206868c74acbf17e47c4c3e4c71f938a4a667b2267d9638fa4d5311)
(br 129
(k 7 12 0x50ca18b0aa5438ea76fb2c3131230723a26b6189a0ef917e9a8ab2ee8646e262264997643d0df646cab0e243aed3583cc45160e11f632baa2a1df689889aace23ec8993f46c797dd155244e4e4742acbb23cf3490bb97a374514b5588f6191b49ce5df11063254fe254f64bc7b9f8478fb43b0c4a91a43aecf23ed5f01)
(k 6 8 0x10efb08f7db0c3d8c3202a8c4d562030d1527ca1a24cef075dc3c09395aecc38687c9318692788aae26204c7086d4526a9086d463624cbba1cc4ae90d31ea230c9354c45f6f7)))
(br 84
(br 117
(k 7 9 0x2443891e1c6375189cd43ed2241672256a31911b546265f83dbec95c341ee335d4a92b21aaabee0a0793d89b82c4c8fa4697a66fba2c4444e6a232950f335a885d65693c16722268d41423e4e50e5644cc38f9e68b01)
(k 7 10 0x3bc88b0c4d888a550561bec2570120a4d6a22032b4368b075dc3c24cc38689b898a8c64256a3110c382ce5f6f71438089546e0e778a59ec889f31b89880a1a8d11189a1b55223059589ac4d1d1014a6264460a0eb110e32943d15f644c83911546267b0a789c6c9c8fa4e55186cac9a8879c838a4c83a1e8afb61880afc9a8bfa2c1c9cbbc3f94543bed7703))
(br 78
(k 7 11 0x13903ddf6c71df039ca448684ac360e434fb638bb31c9abe6060f98997e434fb4ac65d7511f21f6bb1368db0d8e09ca0d8efb1f6bb123272c363a6dee30c2bd265dd0c5fa272728a5dbbe06093d552581c4cf512afb226256323cc3449cfb8198e0f32318f2786d15d711)
(k 6 9 0x1032065ebdc3ee065ebac978a191a8326dee125229029abee0a3ec13641a063288badeac71133ec9aa0abb8185da06812f5ee11b77aecc30a1a0c9b7bbed8f45)))))
(br 76
(br 120
(k 7 11 0x2ec5d9d65986d2fe066390345c4d8fe2acac59abc5d9d6c74a8c70956389b5ebac9597f0397c0458c9d09b97c3c9c947a8a5ef75d826e5ebb919430f75a93a3dd8f2b13a50d76bf81892afdd64aceb16a7b92aab26cbb8dc345991b2cc7b2ae062fc8740c5fa7c91acc0b595cc50e4ad2d59a557707)
(br 90
(br 89
(k 6 9 0xef15117639a5f01468ab62c3c7d8c588bdc83a0222686cc49cc0489a1a71a193f20e89cb488bdd8a48c47cb5070b65dcbddf03)
(k 7 12 0x4ad1b22617e31cab1195c9c89b1413a3b16e22445098dbbc273112371d779eefb09f8987ca232b3d51e5f8c707388a7c546270d389031cd1a25c3e4f506789c065e9362bac236ef819034a90f40c759033be13111f2959de16e071b89895cc4585f298c4c98bec18b1d899f7117baac81a1a1c47f8890310e3fc4443c6df64350907b21e87038384be3a8da0216c5f1ae230325e0d73d8dc25debb))
(br 132
(k 6 9 0x11355830c4d3640507227192269b59abc599eec72262aaf94363640d0f2070118f191f25ebd65eeb12f59852cbd7e14b2f27b1b77859a1c818ef99afe0ebb)
(k 7 12 0xb31661672f81aec628b340e5ec71033e4bd7d98a4b5ea45cbd40e26eb0ab26ceb929311371109cc5d368cc95f626c8cbad8a46539445eaf72721ee50e07251d6f5206899ee96be4758b32ed397bc652231c328bf44e4a44d077cc0c0ee92c0d0d46441be6264650d5fbaea21667db1c599f6f717e938c78c9debb0436a28c9dc3da7e261cc9318e837b8bb5fbae229d))))
(br 71
(br 117
(br 136
(k 7 11 0x2541e5364a94ac724e31e860f7270e7434f878a4e4d94e4bc9561d46569d18e81a5627c63c044998631cae4eb50b5959053d672254c72a2969e2f925e80a2703a1a4449d23869f616e26255220795a92a7b0b53c92a93959395145f92b5128aa89e602a9)
(k 7 11 0x1354e9531942489be49ebc44c4f91f263c65f623284a7c1c6aaf989a4441454bee520f7a8aa63212a9d24eb526aa2aa5f220a9ec35e32b18e15248bdc54923057d90586ce497a0a49d0318a45def3920af14882fdf3451f686a07511035fbc53b25))
(br 99
(k 7 12 0x4da4672fb0fb4ec0c618829ef2b81bc4619013be060a5255524e8869de791d56a3156649c5abbd8703958a525a3cad495c144e50348bddf7111de4c656286f74153610588a7444656b513982bed871b)
(br 123
(k 6 7 0x256465f616cfb5984acb6b34da743ec48c4d561fc914d889aac48bee22a9256585317d8585f3135587d89189aae22b5)
(br 120
(k 6 10 0x1074367a828f9082cacfe4b96b0d61c6c2d92b3f8274b32b8884d5525a8a91fd2625cb561cae368093b46c8d8ab5499c4e9fe0f03)
(k 7 10 0x2ac2ae272720a898f961c6c89882bec48ac313559610939ac4df226a9e923138490119c5292a899fcb30952fc255231333aae0e46cfb0c5294b72b0ce414b6b328a416724247917e89cb5053eaae222af3b262fb1f6959567f1f28487cbed072127cc4ec23bc89d0c77a26c541e631b17e55d47959052549d14789c6c4890254cb6c244cef84c456b03)))))
(br 131
(br 93
(br 56
(k 7 10 0xb3a8a742a4b58da1c54a1a790794d4a5549352fd3a13b110549ee5e43ce56b0309d245425a9032229accc4cdde54cbc549df4b3c8a912346e06a526a86966b543897a770315277ccd7f0909dc950d4e849cd55225681a1aa51525653f353c8a52d42d552c30a99a9f286c6d0e445254cc92c0d7ef1)
(k 7 11 0x4ac5a93af92a30d0a1ce66a868532b2c395aa4b305090ef93be668dc2410e778d85f943334f82562292ccc43c6df20ef1b8689d1fc21df220c7786a3496a1e888b1d161aa99588759bc43bd42548a9598b34353a13a833c89f11a9d07797a6a17d6aa943859a1a4d53b5126258511a18ef2a5672d12b4be1a88a4a434acc6d259abc52b03))
(br 120
(k 6 9 0x4156661c3c4f4549230561c6c958938d8bf55c0c4ad8627d0d3e52b20ac38d8c54ed3544430e6a871114956695262848a961cbe067b)
(br 129
(k 7 12 0x912747f13a49522808b384a34c510e5987d9e5261e55611b131e496942438f27511a50859a342ea8626142c3439013ccd42852d898a1404f2c52021e4a8ab22cec32d88a54f6a907321d662634b122899fd560b248a028d2229c9c4809012e92f9c90938cd4599113c8c346d0e4052a3faa489888cb52a4a5013cb14f6b5)
(k 5 8 0x549ec46913548e2ab22244cf6b3044cf6b32ae1e44cc38d87c94b5993554c4d5f09))))
(br 120
(k 5 8 0x1d7190b1c7d2b758c3256eb1d69b8d829e77218a92c95163cae070d)
(br 117
(k 7 10 0x10920626d8e7c913414fa26d2a910f931d037d893be493c0e2644c93d161a9d13e13f132fe4eb525e9391b49e1a1e50525482c365621a792563e2131f4ad7e47d2b14538cbc4fe320be9d4e657052669f92ba8a5499afdf624f492441dcbf99a4e9f2a30110d4e90da8cae26a9)
(k 7 11 0x434ef09d11d4aaa586fb16a30c4e966bb166b57ac3c24e5abe4ef89c244884ab156a29c97a56b3548c725659aa41529386b62ce656b586844b144264e24459cb58ab50aad45454b566254b5414eea9898b504092b2d4e56ac5272968958e8c7a78c718f2d44aa5f64149520a9d10e3c9278292f416122aa75166953165a1d450a5a8290e77a2aa43149554832d153911232a56c34eb1ddf03)))))))))
(br 98
(br 120
(br 101
(k 5 7 0x918da6c808a186b0c2367bc3586b521a48d1f20282cac915389c92b50c356aeb)
(k 7 11 0x21a95883ced52a52bc1fac75289da970757acc2fc3798e8f16707528b308a255670757c0c13621d4e47c36362a4243595455241c3622294912a42fe07017e845c0d1b23622c792fe0626c8b87aa481a36af83b0c2430f21e2a49b15949986a79593947c36364e453a445397a2958e4e56a54853c844dc5d231f0bf54a46818bd16ac7242126772fe7ea98fc05faeb))
(br 84
(br 117
(br 126
(k 6 10 0xa4a871d2431f15a9089b9dc90a6ca723d231917e3c89b254a284dd2c4dcbe927925e1ce7ebf8e84d97e799092f4843b94e5fcfe3301)
(k 7 11 0x1f7211023ed134890f90c6425e321dc47cacbf5a88ed44958c74dce443d1f44d365f87b14c9395d14f301095bde1a257518990525687922998c90d1265393695c4c489438ea56fb1f689a5643d2b246329990c6c8fa264f561545398683da6c8f0b63ea045661a479519b9131373da57598da844e60a1edee918c913414476a247513a29e4476a21e51da2cbc9791f1372f3c92782ce602ad))
(br 126
(k 7 11 0x77c45212029088b202c73dc63c863a57acc4748d89ec6d4b217785a9569520e579e4bf80c0c24642242732ae0210f1148497a43015785f9ee3be362fcf75589563c442ae0663c042bcf79b943558a526d8e2c24dd0e37218ebec2ad1b0919f85d254bf81bec22cab81bbe2246c4891b8ebec48a3a55bbe4209548ca41dc9599aacacc6e322bc94c8c4a94f3c88b5fc0e02c3)
(br 129
(br 136
(k 7 10 0xb33da552713210595b1d1e2ad7ea5166224ad7d89583abc29d5a2ccbf8084592a7b2adde22cab83840926ad1228502868b2f2e8914a9edf60a78d9745448dcb4f642a5445afe56c3086cac95c6d262bc8f2972915f0d0a7a3c6cf62676d1125782dcb4fa7b2a296cad5713)
(k 7 10 0x3c92a2571d61c1c9783d957518382b587518dc4c3ed2b528254a78e93d4ad86fb14aef1479ea57138dc847da56898bf4596616697c4c24e5ec35684b48f4a6267b28a5154b8ea2c61a3a4d5291872d89aae0f01))
(k 7 13 0x2ac958be8b83b0c7792b43d660ce2bd2b4ccf71d01e5234dc863b1b7db1c7d8a1a6e9b13d8ebec5592b256994dc4e3630c2429b8dc4df244c2ce3a89a645989b61ab63230c61c34485225689ba3721030cf7214e66e97c34a4b1e3afb11b434f621a7b59937237214b5360fa9f04d9ee431d55c4e22f7))))
(br 90
(br 124
(br 117
(k 7 11 0xad15a65ce4fd2261fb1f17f0d44e6232c3b98e2071d45cbe029912ba291311395b2cad9a84bd450f9492f9c897ce48d9972b0f78695189ab6624e48f94589cbc89b2e028114511f44e62812028ea3e5e2271d21a89cc63623a98c6cb091395d1596a1)
(k 7 10 0x196f708744e1ef50948a18ea8b038387b46c444516070740acc8388988aae260f64760e56c0df6af101889138d913838ad879ee41c8395b317e8cb2631b4e48988e9ee2265c851246d0720f0f11b8990d65bdd42c3))
(k 7 11 0x65bdc57891224459a5870307d881a4cb37799721488f789865966f77aa6420ec38190d32dd632c81ab4fd206908eb4792143c908f3033ad0263ce4598b38798e758a1bf44aa270715e3cab60729488fd43c2ce4289c0c25efb4ad132fe0632e1a21c950ef2f63bad3301))
(br 99
(k 7 10 0x4da067d87d9ee9b429033dd22b30fb9091b7b8ef40cfb52aac167038883cc0c8ca0a3cbad5a23a95acc90bec1567952c0c12a90bf556272869e55aeb4cc042cc7ba051a1014dab4f208da6d5657966850fb26d5659a664240c1e4ad8fbadfaf9)
(k 7 11 0xa595a3acb2b4434bd65890c0dfb0114e1e6020fb44d5653c6c46d4ecb9083ca371f7ebe423c3f606a7102ad15a2b4999ba52bd80a4444cfb1f7035095a44cfb11d7dc0d0107ba35021f6a126e89c6e42f942888c841e48394b44d5b2981c05221d681207071f6598fb8ba4220f2981c05faaf)))))
(br 94
(br 120
(br 101
(k 7 12 0x41d0d40646a304ac8e0ebb0bb1fa83a45471b090bf63280c9c26aa18d850a8c839fa9d1421c5467ba46323dc2d4a39c9431b86a02c314693a6a41d4246c28e369f12f91aee1a177154d63247d2709aad65e2d452d67439365088548cd5472380c2427dfa286124d54309ccf4ea28d3f1b1433ca1226d434cc8c328c39589f2657f278684be6b090ca9597f270bf5a89b51c7e02eb)
(k 7 11 0x20f09146c311f7ebac10952a6e02232579373b30dfa424c322c7ea3284884c050f4da8c1ac8b12a9b2034b91abc12a994d88b1fa8ca94af11951c2646bb18617645cc5fb0383acc41c5195241e1301818fd0549428b99a07076184d63ea33f5d6bf))
(br 128
(br 126
(k 7 12 0x242b332ca92ec6591ea323e31df6132a32ecc7918c781cc45d85a91951a4597272061225aca56640df6af039abca3051d4d02bb5985a9469165c2432c6b51881a8d1e2d65229cad2fd52c31378482fd6b2931e3eeb)
(br 132
(k 7 11 0x14e465035995aa30853d53629d523d4b50875a9eb755088caccc714a9ac0c598a177aec9abad5a166bb44c3f9522d5df030f54dbad332f0a9518c344d5e116a98193b5dc1c4a69612344d1e9904b9aea68908731a864e0a340c5d0721a29493ad44dcd503235d9511033525f1347dd6cb)
(k 7 11 0x6190759854ab4409eab35d87a986ad63c3c31c59abd0a20e56ca4af15ac7488ef1423bd32a311e94c1d6a1135397ea32b423e7296c1d53031425f890a5a9b9292921e8f887d0d1f90a6c9c952a71292a65ebf5190520a91093ce60aa956896c4c4b5224b450a5a45c9d6b291275ac3596eb)))
(br 124
(br 80
(k 5 8 0x4ec957e24596f70875198665ad41de3be37094d9077a884c1d86bb0f55190d5688499596eb)
(k 7 13 0x63865bbcfd5acc465c843ed1911b899d684c36a20cb96bac2ecc74d9de3adeb091d6fd0fe7e8fd1770977ad6621768c8bb4dbec27dd646576cb16a50dd622ecb5dbd642991de4650d5f8fd4543adf75156aa47ea4a8c84c636fd075a271b8abed5a12a56986fd098c6d2a46d5abb1f684856a8e36c77791921228e4a8c9cc465ee8f658b51964265241d3abb1f6c715a65badea91))
(br 132
(br 80
(k 7 10 0x2fc1d71387bd4819035dbbc87976991523d5d621aef5dab44c48ca8d771b0a3778ad5484ccae4ea0c515298184ea0e668dbbd7707086936eb5689b1231903fa8d370709d107639984c68aa38dbbd76cb)
(k 7 13 0x4d88741aec2bcbb8c9317eacc7ea26819d6bf15a12f4ed234d8ad93c344cd0290a2b195db2c5689b14aad2cd762d43e91b4d93b59aee62ef23289976758b502d676ef49e62bb65bd45d97e05d937158c8ef82a055aa907d778b51f5962ec8d91b5dbbccb8c85dc1cef0bb7799719568b31394da8c8997644dd6ad1770723211f273bd6a45c2ca757626c56a733575b2dea91))
(k 6 10 0x46e271514622a9165a7432e42136619eb29434619ea9d093a449b659df1b8aaec1431b2fe1a2ecfb44c4547db1c31df6f7568bf122ad7eb0e32a9)))))
(br 128
(br 101
(k 7 11 0x10d1172ce96246915dcd42462e55c8b86c9c11fa5ab290a448f97655e4e9939bbc3bd1752a1214a55bbe4e24f2148bf4489860aba1e470d84bc42353255cf247e72848790799597e8b9388921aad0634b63e89a35f2eb)
(br 126
(k 7 14 0xc75697e2134b23a2b651ce4a92534b84a2c87839c24a551855c5b44922f157ced6624298a3a24612b32fd77230af8381ad56912b48ea3dde2aca52bd4e294c35f891cc4485e24852957cec50d49449864fd222533b57c7567031665fa765792148d1f618bb12aaf13b5594394c0c4ab1e3afb11d81a6e18f1d7d861b1e3e13f54c8c2a67f1f23b0353845a121ce7ea913f8ec0d7eeb)
(br 131
(br 129
(k 7 12 0x43aed35272791868b052ce643a2d4e10e48d5d6654d430915e5f9fc579632bc35c255a2532d515095f848a2c4c9232d2bd0959a344b566254a58ea2607145acd8605545a9c45afd130f6398b2276a32bace12a918628ac3888ab5163a4ee12ef)
(k 6 9 0x54a8d4b59c8c2a54713246bb09ac24af5998624652e12b35dbc430cbb2ad5a53895b0d13227091165d9233995630d0978a3461843c8e1214aab89aa5670f))
(br 136
(k 7 12 0xb323a898ad57857c4c95916bf93859b0d1d25b135482563a9128aa51462247947b0ddf030c73c851a84a79f8a79c92f4acc7a88f910d31e3e18f5147ab44c9f29485586afe4e5147da3e47d1d12747e8a5586895bed8e0f6551467947ab44889fc363a28689ca51fa2a9c9f9134bd1f22727a2afd52eb)
(br 86
(br 117
(k 7 11 0x953e421f357c90981a0447e8a84851d150947aa449d1e8fb1c539f60872a8f30d95897a4c7c95263b0c54a8e3f3913e44d1d8182a95e892641c53e3b887319e61a15651a3428c67408519770d2acf22ad22637c92b48c3cc741e6731f6388f8a389d148e8aa6197651c3447d0ec70c72a87951a3d5343)
(k 6 8 0xb305599e56c315697c4c9c897c7513488639e43cce58612935c4cb33ed5f030ef818b30a740a8e460f635c0c35a2616e06b324ea595252e06c316677aee5f09))
(k 7 12 0x2067597677a844257622c425768781849d170375afc44e1244e1e0af3dd0c8991384aa48e88784bbe06b31135984357e5394b2ec43aa5672303daa56713849e22a4872bc61a12ef0a554a12294af2529a9df0944acc204ef11ea952986bf8189a9f247ca11c4155454250238a3d52bf7583bd13093d48495e1df0944c0c226127a843a24af818409531f75a9e72a3))))))
(br 120
(k 7 11 0x849c4819ee5d91d54c441872b24eeb88afc5d9861495da0731087234a95193581c2494a46af07110538c3e56c359c1c5987e94246d2aeb7ca0e043c6d235dc2495838c6d2750b0c2651a0773ac6c2663a5dc8c25e724ccace21a4992568297e5993bae1acb)
(br 124
(br 122
(k 6 11 0x4ac87c1cfb050d56ad87c4c1231384b2c44d46113a8c3ca189125e51a0672eb5682cea30f8382b4918b848d4626eb65a3423c18d155694388afdd6446272722a0812429199b2c93c4e12ef)
(br 134
(k 6 9 0xcb142142ef15a50b2e3646c65bdc97c3e26872267dabc8da222fc569eecb3bd0221288ab55241ccb444659531b50b0c4ae22509372544c637135688fcfc98c9c44e4f115f851ab4988ad40a3596eb)
(br 86
(br 152
(k 6 8 0x236fd2367b83bc6c5fa4eeba8852d968dd56131311381889a368d75bec2267f14b8dcd61246dfb07)
(k 7 12 0x26a94b0c7dbac2ab13948899d761226ef8a9a432e2623689d560e32cc377c242a63a0a96191b75bed07186ef23713aa893c4c84bbe931122a49c46d5589aa6522bcacb0e6a3ac47952c38e80c6cb9ac4c2a66b07848659870977a847591d43d0946c4ac0e0e12b0322a88a36eb7d9097790f40c88c2477a224ac77a8c6e2691))
(k 7 11 0x10744e067b9fab3075c4d463ad327eafc46e12245faef0a31231b7795d7b88d758999d71f46d077eb2c659071d6cb3f502475273f622122cb20f03196eb1221231b7790330e0efd98a54518a375911122619d63fc6df603dc4e12a9838f7424849fd961865d86190f33658bb8dc25dea1))))
(br 132
(br 80
(k 7 10 0x444ad15a2b4a9599768dc3448622f516643903619132ec38c0cfe1168da1c40cf645976c354c1c8b96649c28e4e59ab4bb86b2c618889154760e8b81898a1b2f28a9da67075d85d887aaa3b33658ad1228b08749b2c9aa8c48aee36ef)
(br 86
(k 7 9 0x2270331cb320657a042cccb44ea232e4f0d22232d0eef22646c8dbbd4621b075d883c8d13599d617f0d2365dc1c43576ef61aa4639661771717689acc89c0e0e18c7ea4c7bacd962ed0346c8db2d1319659cedde91)
(k 7 11 0x11340cbf32c40a428890332d1b237119c90332d1b8e8cb2274723640d6652d969198bbc0eaa38d8ef0ea879762065dbbd332f0a343c48d0ebb54c1d66132bb177075f91d01c46539ceddebb65c3459996090ced96bb778eb1deb30b32433377b2d22f5)))
(br 136
(br 84
(k 7 10 0x44c61c745fbac2ed86758eb8e8eb44c31df71da4a548e8f789887a07073ecef618a292b4763647bedd6a10fb1f7618e8a2c6cf789840e0e40dde8131d8611e2aa7163bedd6ad0a2c0cf7569761eeb35292b1665f9ec50aec8d91d7bab5864752b23a24e56a712b8eab48fa4e959132dafdd70d)
(br 80
(k 7 10 0xbb0bb86bdc2ee1aeb079759230310d7b85dc35d75122628cbb618bb7ac84839f62edea28c3d92303899967f1d63ae1a2ec958bf47d1386badea435972712b4ea3646cb328c8b08b868bb8da9447a445d9165188b47b0e06ef)
(k 7 10 0xcb2071d09181c4c5f9964e4cb86bac2ed962730d75a1ef51ea43503898f544d7e14386bdd967f2263d4819d70d5f8122818b916f51ef0d65c9c5992a1554abad5afd1fa81a1a4364e434918e891899eaef)))
(k 5 8 0x46e067ebbc23a957ebec13b52a26b32fd462268ebbe370d))))))))))
(br 120
(br 98
(br 97
(br 121
(br 134
(k 7 10 0x21c51dd634ab28b1125088753abc578bf819ee2fd05758459a4bd09b2fe361d6bf958bf2847ea0e5e8125e9592b8dae6b29d26e3de629684d97f378d80e27facc6c45c0c9abae56414a788ba2cd4429363f90e26ccb45d665ea9)
(k 7 10 0x43cf925e2a4af152eb95c04256b3578bd14e5fc0c759724f535266fdacbe53a4ac81cb42947baf6c22ecd432e5b110f94397e97bf553191962a559958a9275f226c7ca2e1e3e52b5788b27a92cae0707))
(br 101
(br 84
(k 7 11 0x1071627bc3423719588b126b1b839ee9108893c6713533c6e0e2b27f49ceb86845a0f3349ceb05dacc6c8d8cf1182cac2f4b14164e12e2c51723759ef011fa27afd8c84989ebe5173383897a6b4326a58c8e1a1664ecd44be6a829c49a833cf65285446570f)
(k 7 10 0x2e61a4adf246ca721e4d5053de0228a7586a857a971423f4b22c5125988b7788d25c8122282a8422d42b186883c6d2b43df2b5166779071730d1670f21a05d8cbd61e819a88924e7bc34102f5879eeb33be2214387acc20e4e0ce8b95bbe0a3f5052570d09145c1c48c3c903357ac3d7a9d))
(br 126
(k 7 11 0x1113d53aef41c2bd7a41d0552857c1ca73bd6223cef29c54af483a36f9a39d426e4645dd68313650d6613d7c8a2aa4e259a2c9b83c3c2cc8b57897aa57a1d72f48d622d454af447ac6530122e252bf81881afc5f9ec3ae2e2fe068f8c822f5b45ccc90c6c23c9c9ad7a58a53038393311e20aa9294b199a2c2a447a94b145c0dde91)
(br 131
(k 7 10 0x7508f2feb6910a90a938ad49e2d4cf2b075458478e28b488a92425e9f254d64cf1b11b166ab3385f13a5155228b2b599c5170f1561e4f6256ef4045ea1a43e7a714589aa1a4a4878eaa99ea2d6a09099e560bf45cd523594ec0c21e7145838cbc2f4d67b28eab8185ed14439213d8f92f4d77b071a2c3c1ae4227af9389011c6b303071459294145329cf7639592124636af)
(k 7 10 0x8688b82895a75f32713b030bf81a1a829f2eb10f17a21cb12fe6a7ccac8296220ab95aa3e1b1b12240cf648d1743c2bd0f9e847a2cb34ecadea07c9ed3a3d47b13b2745cac4893d0ce9d95c0dde2e4af2a41dcbf2e4ba85093a5caf95a0e1b11)))))
(br 117
(br 101
(k 7 11 0x12509d92cd42756a275730510f20287a044ec154e48c7ea9d63211fa205019a89ac04fd588aecae0aa914e10e815a88d93aa72361a65653aa44e6562a695a4e4e43c2e46949cae36b582879a4695916a72362a51e4ad16b558c3480a66404a1c3c25c8b87a032320a4ebcd4ebd092b0542588465e7335484150d49caca194749c3c4596282982f353858a2a7ec7c878a3c14b195c356af9)
(br 121
(br 83
(k 7 11 0x80a050526a82cac13d13b3560d5e3303095c5602bd04ed1e2a4f61e3f4af2749ab0632f911b9e97e20b310bf3990e4dcd55246d2357891cf5354e89ec8d1b465162147b2a2a922c1eeae9d07baf838a2c7ba3abe570d)
(k 6 9 0x10d15258c644148aac60228f0586cac294b1418a92c51e09d41c0d7e3e63f330954e89d4d8a510d529f29d5f8f941482a6d5f251031f282cac9592b86b1d1e22af94050d10154a1a7c9ed7eb5))
(br 96
(k 6 9 0x22ef9207391293e5359ec3c4162ef518e7ea1e22e8343df31f099cd6067ca0b2b095c0e524954a2d42067d9a881ca5faa758a0b01)
(k 7 12 0x52afd0d17294c044ae2f051162e53af9125879f2173353e47c9d43e54f0f86895c351f1b2062c463a963e25c5a94a58a3c5897a9b22e91a9c5f8f98fd1cea22eb14e45ea2ef522e29e8f0d07c9e54e8b93a2c58f1f418bd45d1913f548b5294b18b9175ec7d22136af2a4b5206a72942528f206bf5a90b48d0353ac44a52353af602fd))))
(br 122
(br 101
(k 6 9 0x11159bdc9716643d628b09d4f89d55848c8345a7d621169d5eccc8392e2c4828739a9e61ea71664ac90c3c275029188927404939ee20e67165172b143869274ad670f82962b5)
(k 7 13 0x588af8385abdcaf22e223dd1e07980972af22e2d516638b957c4656b322e889177e823296cad0222caca7281828ef31d4a14c8320e8b0e6a71027798e7d9ab0425281588c752bf45396a31e6711558a59242451653869292815ac4410e8188863d654a2bd7a58bf5670b))
(br 92
(br 101
(k 7 12 0x41477c445ea223bd2b82a5cf720a8893d7c9de559054f87793f052f53a2ac415266f549111521f53e4ac9f77c148290577a32bd0fd414878fb3d8f8fd8cbe52f331354f8ab27df244427c95ace4f054ec9483a02868958792b1faa91eeb3236ef0eb0d88825c559266795a5424f2b4792b4b895c9d26a912b93bbc8792710f2b7bace0a0f746e0a3de1b2b21af304aa43355583ba57314989359c3df2b5)
(br 121
(k 7 12 0x31c83abc1fac72bcf78cacc26a3e5fa9d31d1e1f2fd4d4c131d06106fd0f711414938fa0f3303dc0d1b398a7c648690da2cad5ea72061ad1b8688fc1c3de570d7c859cf440e7b072568d9ef0d88815f3986cad1f27b2782ad44151124d3e3dd661ecf70834f9672709521cf77cced3a28a8326ca2a0e4da7ca293653a0ef922249df24ad2782acd5e276831eca5a76b322282cad8f25)
(br 89
(k 7 11 0xf7256c71f24ad6282c0c3be067b95e48d039292b8b8af53895cf50d5ac44529625e8b543caf31e162d419d8ea52f49dbe50511eb181bf44ad6a45ca70a519c7b9da74889f2b58191110d4f656f922ebd4155f07)
(k 7 12 0x29f1117a63bf4839fb1729629e3646dde3e51146e0e4452515ea70ba359f28888f82ad657031051863e958a9839073064a3bd078b94e434869219abe5114156a2663bd2b5ac142be0e4158335182a529e53899a7c869d56b118584bc65012d44b81d67a82d3d82a72362d62227b35415832b12b8894e414958eb115abbc9a8e22d4af90c1e06ab))))
(br 87
(br 131
(br 162
(k 7 13 0x14e9293e1ac5e9c5224d4bd11a5eca48ba4a494e2f995acc22c5aa7ce613e4888d8092448a7245e034b59c2c1e5293e4bd3586b29cf61027c91a4897a8b2423daac958f6a726a4e6225e8bd948fd2f5f26b3885487b1ad224a4a93e4e321033a948d8094e791163588b1226b388ce9559c0c3d89b2cd1612b293e56a4d4f92344bd2b7ccf48caf497a570d5384a52b03434a5be64af3)
(k 6 7 0xf939aac255161c4d70324a0ec5345936f313e45cf2244b54950e3f491123171232508d9492b7cad52ab3))
(k 7 12 0x88c2c31d830312b1fa711ee06a711107b80bf6169b27a42c3dcae1a2f43e4bd29677032030b7eacca28379193eb1e9e3dd2751440e528896282b1e4a4944adee5161a8085b92d3d364ac82844cae1ab50aca2e4614545a56563dc7ba0c45a56334f081cac9b22d4b4a888c9dee82c956646497a170d2320e30386cad4ef3))
(br 82
(br 121
(k 7 10 0x92acc4357e4d8bf59cec4da66a909dc66064f92b4981cdfb0353b043dc8c9132559b1c29f2b6087ea6d5218e9acdc9d91193cac938b1819ee22280cac7eacd8f4f8c8598f731e573b14527efd5498f4f8690f40e0e8b)
(k 7 10 0x49606b324c598266819ccfa6755aa440c549d48355854c0cc759883c2c24c8baae0e1528b77c0c8b8a7c65079d90740616b333bf4829520a640552ab20e889fa8b8588b3dc80a1695b1d661ee58c648c893acd129d095c9566c7080aacfa4062e26b0725711202fd45aa6068f12b49c7e93541525959333f5de83a2e0621e95aa4ef266404e63bc8b41c2c495ee2572d4944ce5680cd57e82c0d56c1))
(k 7 12 0x1250b180bf57e2d42a4b17ea2ddf03045aa47eac422e568caf51ef30ef494225193da76224645e91a8b2d48cc95e6223191de92c14bd116b17eacc45888c95662cc8b589154641ef151ef0b3e9174f5e8b32229d049c45defd5ab2c29e360f248a9d96086a162e43d4f1b04067e8b43e1629e36fd15321f234591b43d4ecb14e25f0f2033f3dd16f35498e9b)))))))
(br 94
(br 101
(br 122
(br 145
(br 132
(k 5 9 0x13926210197d96929cc9c586929cc2cac845ce65f191024e8b13e828d02489493cd9e7335)
(br 96
(k 5 9 0x1157789ac3d153cd641f6028ad248594e0faa35a93b3924e2e2878591577a64ac98719)
(k 7 12 0x2d458932bb0ba4aa5c5d92e5d43eccc77b0d4625c80a1e58a8d6a670a74b8991329f13330e0e85ce43e9870f518859f485a32995d9e458483a1f399a8995853993a324a53946427cb39094694a32911074065249e32b10a2ac9d6797ea2c7e87e9a519458759e54e166692529c9656a23a9cbf450ce29c9fb0f6190b121a1c3ca19279ec35329d)))
(br 133
(k 6 10 0x4c48cccc4c6a7274ac7b8a316a1473984932b3938f78c933266970b35a8732cd22f72a6425dea394a042c4a314f94bdc949e4c124f093e89728d4f35)
(br 135
(k 7 14 0x4c5211364b946599bc51899464fd59a0499a32908832ce57592862041869da19375995a4f0512e22d3621a8b14e4dc145194e619824ca1250e337d4084c982b128c4b94659accbc2668699c746181fa8b58a0cb39da660b53ba5c4e932b3a1d1c8c8f21f6664cd4e848a1a8c59c1cd06b3a183fae47995a758735)
(k 6 10 0xbb20a28cc13e91616251b0451c353228f154150d5a840a6b3b84c9c45493c250d5191943686273099993321b4316a4cace56f71761592cd2529252ef4866707))))
(br 92
(br 75
(k 6 9 0x829ef011ef0b1fa4ad3d8288ec15de8cccc8586b3de3a3cc8586a644cd1f4bd23a28ef8288741442cf66b0926a10f3524e87c160259c8d9dc4392d46c9d82cae1ac3)
(k 7 11 0xfd4d4037cf60a8f9981fcba9b26a82a3c398c64d5234da161243cf761aa44b51d23f054f90721f1d435323cc8ea1b2341417e858696735848acc3420c8f1fe1b4720e7e87f86c8c2fe8e91c748790f0ff2b2564bacc14938870bf3a9fe36758b387cd5869d))
(br 97
(br 134
(k 7 12 0x9d28c474519d63222c8e88b80a8ccb231624d65e29222eb32f08b83d1e4625c4f49b466b28ea768625c1feb29d2b2a8a2e570f24e87845cbde6f709da18652fe4e194773f5619188b14297116a915234a7656eb2a2a1a8e4ac215531d2589943c4b93b2b2c87d0d24d4faeb16a5090f54cc451d531d1625265e9ec24eb1b)
(br 128
(k 7 10 0x13550dee485d72f22a90854c16a62a45fbae6a77c9c9e9054d6870f11d4d454c164e163350a9459830587854c543054254c153575cac8e8a30d699272fd5a94f52475cacb0cf62a3049110f4592ea12a41fc50a2e1e75ac44790e03960a1287a99de20eb50fa479d4479426545a8e6b23)
(k 7 11 0x21ea945877ccc9ac6d4707099c3d1b11677c5419c54a128b9992b0e333879098dcd60ea10757e93346c549464ec3e6a11b1394ecce1219c6f1c4459e44e9d61f3524e41d099992b246363cdee4c833ccca33dd0f60c554246ca3424f70608e2a113b432ce6b0f3f4cb19)))
(br 132
(br 134
(br 145
(k 6 9 0x589dec621eb142cd5271529abac4b9d61fd1951828e5f3580883cd5195da1c17687aa49d9a8bb438691949a9d56126487a154615b9ac6d629b)
(k 7 13 0x12f1522b29d2a4c7351022163a57d5b10e0ca3a90a9b27a7db198e6aa325e27c4e90ebb9ad4c47451aa7358dbac5a887d8d524d42166a654e85893b0f3ad0621c2fe4e20e879a9fc3984c9bc8ecdcfaa91ee8da1e9b518bb49d0f59cec9d8a91769b204398814dcd65ef3))
(br 128
(k 7 11 0x42d231273ac9b91a151d25e232938df532ce7691c54518bf246a34087d589230fb2f0973eb05522469b5090f49c2a4912ae9b5184e5367d58c8cb62aea34bd270912066220ea31fece28d43234395743c28cca5fa7b2785820e7d51a048390ea110758a148ca456735)
(k 6 11 0x414838f343d0a60cd4a9843c1616146c15855225c4e50f31a8d3613643a2a21e3621e629ecd60e42d2f2ec99c149389ca8e3617f6398cd51d77a8423a65a2a2a13643a866b19)))
(br 117
(k 7 11 0x3cd335253d255510954d9433cc4b946b59ec3c949f229cb5a4bf458a46879154c8c123a9ac7c51c3c5191660c8d4e30491a2c91d4c9192e21c21d82459c54621e8b54cd42847d4591543cad6b0123e107592fe4e236a309aa763e51e56f308e99495a883cd15fb235380e2a99ec749a9433ce7a10f515fc7d2b12e4588b51c9c9ea1e8ec6c564d2116a3548a321c774cc8d6b0d)
(k 7 11 0x42c85a2b2b216bf0fa458458f75acd6562d57f0111b3cc79a47618a921246957e851c5533191155d94643c3cc878a92abb0bb43d2a8aa8d3243c8da5c8da8d4e2332f41c4047eaee0e86c8d1b095b194612b3b79a470f45a6c5d9464d523458f70f39aa468b08b51a9d5228c3bd47234c90f42c46dfa4d61687cc4459ef1917e2648b519351672b7bc05231d))))))
(br 122
(br 126
(br 117
(k 6 9 0x4c86b13948532834bc7c48d1f4c92315ea31471f8ba6c9b90d8b86094ca3918533044b9ec546529ca8e3ea723a8684ca44b528e3e14c45a0c4ca8e16bf)
(br 133
(k 6 10 0xf3358ba9c1733508151ca62e28d4e48d1f50caf28d329b10f09539ad43ca2c4caee9645c2034b94a049886520e8a9929659e1e795192958acc4592924e7926546bf)
(k 7 9 0x252912644d53987a748791e83a2c12a9b4cabc2328b489014642cce5024ec9b0cf4b4c93b23a87a734b3ca8c464b22762fd663e20ea1a6536116b12869c8959889893495a2a6566bb10f5397e06b51d2c5788f26516b32e443d465da6e46c3)))
(br 96
(k 7 12 0x994644c5328b898c5d1546666bb106778873be4620277a1e6a20c4e4ee415064cc832fcac859334266b07106958a341666ef5d851c7c87a0a859058ba12837588748d1d45c8389ca1e5dc1e464e6573524643e571922a51976ef61a844d61e8e887cd62e42539273238090f1df2310f57cad8611f9cc2dd6a7)
(br 131
(k 7 11 0x61c3c43d8685a2c4a5352665629d86296b385abc779094d887a6d336188b90191d2498a6422e91406ae11e5fa46672926a8f87d11650ad53391ce616a3252455299987d0f691139859de79123859de99598918e245cff432470b0798b89d999234cd1620c8b61a13352629aa2a958c31073394bbd42424619c49d94a30d0991a6536bb)
(k 7 12 0x10f3bc779372308326e1f2b0834b9725f8914dbac878a73bc80a1e9b9191f13284a6c80a12bf758eb1d654e168323c1298492c8785bbc48e161df0b4c91f1299b8ef8fc2c9bc8e12404ef61a6c2469ac7dd64dd1f0eb9ba9e8b11940a4753202ef85a9c5a94e2d49ad760246449eb735849230f2490af3bd6a3dcef4c9645388777a84ad94f23d068084b539de7d85ace72a3))))
(br 119
(br 97
(k 6 9 0x10550a0e7b1464069625e4bca37eb1d372307586a32a5c0c3060622a82b058f2b02326797a8c8ba2a82b044565620a8399c1d42bb)
(k 7 12 0x46c46612a590726d1d01d4fa9b1054da8673098585f9d426a8ac5d229b123270489313acd4fa56c9b27e1a10d41d199ace543091369e8a526e1a2729b50c7636a305abf60640c8e9351f4a184c2d46b3085c65461069920ac10713c89db06322573128c9da0d32952767eacd4a41c519039788ca8e364553583a86123f51b037cc4274de3fc2636a320e8593d2544f4dea38da6536bb))
(br 128
(br 89
(k 7 11 0x42d1907d216129b2128190b4ec55d4b9aa07095189912d52ced095d8912644d62e4d56b3b0859ac255f07052ced1d4c8918484acf645bdc0df214ca555e29c9da4e48ca58ea6491a4e1f54a20e4dcd52742c254624f3915e61a4e2963a9924693c256af308ea644aaed361315d8bb4aa654a14a9924e8ec5c40d7eb54888b96b3b22e5aa448390e09b3b5192a99578a1a9699246a1abd8625572fd)
(br 95
(k 7 10 0x116244c32953551c0c5a8c342546eb061cd607070a514b2751835b0c26b1d4c52252c54cd5868b81845946b5116c340c4dd470b1471f75bf4618b57b89ac244c98684aa4b57584da653b1331d081cb532eb1671d70397b0c8191d4653597a6e85c2546f3)
(br 92
(k 6 9 0xaf53a2efd09b23e21646a77ebac31d4a83848cd447a95fac3075c14f754895b0d094b8831099b927a7a3230e568f63884a0c255329b08558a9d5ef3)
(k 7 9 0x9ccd612a323a8391d7e8af2170951c0c51a3a1369ba16a38491d4ad5ef31824b8609332b5780ca3ac26469b1fa8a923329374b51b0c9a9361532b4748fa5625687356092310d4d647371831f1162555e60cade62524a66f0b242ac8c11dd3fa1c8c9f81cd2b3f60c7dfaeb))))
(br 131
(br 92
(k 6 8 0x20a9aa3e36c31fc5989acad8630c598a9619742b2c34ecd4f7032568592f485054d4f620af34d93d25485a8f4522e84cd495c1566af)
(br 89
(br 87
(k 7 10 0x22af342c8a9c4fd094a4271a79333d09b42cd284885d3d17424f24847ed647d116378d6954c848d2b4592b879f34522f3b38c34196760659da743f4cb29aca420ca999e838cee2a1ac9d176246bb35d152b19)
(k 7 11 0x424c307ec8c38cad8684a2c8ca124ad8703115434456767e8f34da17310714ec654a276f340c48de69b24681c6612a322e25532265161fb490f30d0e24ac64348713c8fd45490d95333152891a77192469d8a1a5cd612bb))
(k 6 10 0x2168d83c93254c35199da8c46cf351a6c4d522276838189b13b51c65e70909aa45421173351838942910e2670fa22a1766a915093138a2e364ae06c3)))
(br 134
(br 95
(k 7 10 0x147031362d509265d60b9429331d0592e4ff2b618215524cc7454a7d471b0a393852a8cc38d85cc2e061733526a9f14693a374775bf42e53226c7f8491b6182e58684a1441a65d62e4eb2127b90975a6c4add63dd36c35484de36c33ad6a53c5a9333b1329b28e9b9354ed375a93b4dd32eb25e9bb0c8dc2546f3)
(br 89
(k 7 10 0x14a4dc2c30e4e8195e518a31470b40d3e1732330e1e22f192c40e24aa967698a6576fd0d284861bf6064261e424c37b85292b61a2c95bdd6a116a50954ca6d764649da32a7a942669e43d3784a6d4625a84c8d43157bccac476164143e8993d916f79585d91695136a391d3d5ef3)
(k 7 11 0x4762e84c6c2bd3e87bf4539092653622e9b7ebac31c9d9584ad0aa702ca5d0a9b0a8cad3a8f8d8837eb0c256972750604f9e506c72be9e848970f695abc9ea56eb53875a36a72368f1213ad2f2b61884a14f71ee75a744ad8684a5c0bb2f4ad23a7abd36f3)))
(k 6 9 0x9d22a916188aa4452a129f51c6c8aa0630c9b7b84dbdc4ad3b8e8c39ac0d3a0fa4ca9414b3b81c74c322a9ac2546f320649c594a538b0e36fd)))))))
(br 90
(br 101
(br 134
(br 132
(k 6 12 0x1272ec5dcbcf348c2a4ef9d8ef97be446c77cecde0692667b1b498a2aa2a391c74518719e83aa85f24045d843c1ea280a8d2f3dc49e02bf4f50221e733ac879771b20e2ed0f3bc8d6335)
(br 92
(k 7 10 0x21e234995dcf44991e5f9d426abb4a895bad275fd4425493afe3a077a1c3d2782843a345f9d66a9d105476ae83849bbd7e3b85591e4398c1fcee24e7f4a88554a4c1533d21cbf3f92ec395c6c8da4e54c2fa4f470d246d6656167471e66f092c9e56938e85aea32b7c8753ce22f7)
(br 117
(k 7 11 0x21ca38892b46e0a812c44088da4e8182939589643a88b8e92b08b2765727828fd589a48da565092b58be45f8e21dc9546a648f93d879234ac4a97e55a883cd2a58c8d0f223274590f0692367b1d1119e92b8287d5888b5f9d636a9)
(k 6 10 0x1439c8b258824d3b1d23a91aed32f513a23a6591a5609e4e96743146598b145c8c8288b58cae1e4050f08b97bcdee1624c9521d48289ad656259459054bcac28c3fafd321333d2567554c7636c3))))
(br 119
(br 142
(k 7 12 0x44a7a9d89395837a6b5785aec0ceb93d5fa274495272b8285c8a1a7a935499c549328b80a132712e09585a0a9728c7aa4cce415161329cc2c5cc153a5653517292a7a9384ccc9287d9e92125449afd2225cab24c84cbc7ea1695126bf4f5731b)
(k 7 12 0x11517e4496288bf4838bb8d812691988bb9ac6df21232788895ccc23e93b193abb2022753d95c9e0ab9101918f914251cd47cc5426250a2e5705999110166b28b95c164ec31f29aa0a11fa4c1417f339a858cd5059c89accd3b5dc953a24f05404449724148aa37353eaee7b09242919238a91585a122ed21203271274b9165dcae0a4ac524fd93a4495aee22f5))
(br 124
(k 7 9 0x11b46ae4235731f0a9235d7151ee8d9d6848849f4fe3dd1b2da8abad1b251634255298833a12bb20b3343d72256f746c7ba367f1728d92c7451dd68e8236bf4abac242973285999c31c6d125fae63e46c8d931878b35dae60efd)
(br 89
(k 7 12 0x4747e93a84a4482c94f520a4cc048892b829ea4750580a2c475018492342d277aa8c41d1d20e95c44113638f82a48d8fd8e57055c87ec8d0b7a93584aec495865ca3a235ea3f51d0ceb9222f54a8f55190b52c234ee126674493a6184ec85eb431164e91227a672757224c892748b61cae0b0f1253d6864044266a80bce4e8590b4d4449255cc144d602224997a854a167720a935cc7656f7)
(br 84
(k 7 11 0xb146cbf1faeb2225f833a260ab91fa415732107d21e49976b908b99a361428b87b0e6b070b17e8b98292322cf78e87d09196cfab117208b3ea870f75c1447ceb519ee3dd1a1f431916392ec7487a3e3b8b91625fc9ea617f2730c93bad16fd9ac047587d28586574b6a353d3ac2e51a22cfa2236346e7ac38290b4145c9865fa0a117052fdd67bc063b2b)
(k 7 11 0x92893c96222352782bac49e221128d08d338ff3d01fe4b274992531a760ab91071767bc2e5242cacc3e0a1f4aea7b4388bd424e690feb92662212749bac0ce9393ae60a14cf385c7424afd475223f50724ea1c3c9385da1f0544686f77a91d1fa1fa934ec1424d3a42cfd34c448ea65720998ea4424f254c51d44858964892660241c95c9d42c311d2c89b96531253077ebd51721))))))
(br 119
(br 97
(k 7 10 0x83848c1d1d50a2c243075caec2e448c446094701a590720e869074e6022663aa145c8c4e66a8285cbf44ec952248c22d1e51983358084491e51aae3a264a325eb95dc0c9e8f908b97c745c91d50c453222e0e1114bc4ec1516a1608829fc88a0ac709d82a2d1f2b)
(br 93
(k 7 11 0x2e499c2484c445fa362cd4a7a84451d81a749a9f28f8f58b89d8e99c8e9317c8f90a68d296771b5cbf45f90d4749dacc49afd4a23a92afe1247495c45ea257112224c636fd2230d0cea18939781be86531cc938dc7572991120fa44c6e62599391421cd3b337a8812968da66892368888da064a7d2cc4151d0bb353ea8612a3)
(br 89
(k 6 9 0x444c7296a32727ea0e1ea91888fd4447aa8e3a8b23a11f9cbd509475461eb1d63c2c29490a0eb908f28e4b099aa0a42492a462242c8b286fd2869923c85a8e3b03)
(k 7 12 0x10150a9429c4893ebf9aa2210a47cd61a4452582c24428bf4c93d8d8a547c744c822c9d4cc7656172424b942cd51124aa1842ae4999ec76369304d60325476124244f60244672f527a9cc761614e26a9e9f53f0924a8690d2247d9e88952c7636a30e68d8415131d2370981839c6c2263b03222f54a81fb274866a8892b3f4c182a3b0321a4467a484889273d8ec6d72ab))))
(br 122
(br 89
(k 7 10 0x82c9495c448488ea0b2b48e4a2ed0583a3414a8911a52ae49c89115e51c0652810a32bcd656c5927f012451627a7321c39a55769991bf408180a8cbb29705838b912b1d13240ca5fa2249121e57946a70d2448bb4ad1d4ca543de1a244d6b90a3176464f65693d26230b)
(k 7 12 0x47448667111adfa173119592143482ae60e41cfd5faec4acbb8698e1772b31d725fb0c639118690d105127119591186a3cbf9388b946a74688fc444762ea72fdfaeb143479115397e444a7558b93f45c92b072fd761324094abf10f40a9c4f9398ec35470b))
(br 128
(br 89
(br 126
(k 6 9 0x176b9112af15e61a0420e449233b578872fd87290fa2433b49d125c81de42b9aca943b89514aa34490b40d7f1d)
(br 121
(k 7 10 0x2170d4a44355e49d861f50d8485f9ef0d5285c844a8d5f3b23f2720e9ec251b350719590747c579ef2b5c9864f64f051120f795ae4ba2a45d95e4adeeb92c292a251a256b90fa38aa4895293b4f43592a2a5277bcac57986892fd331d)
(k 6 10 0x135414828998e93b474b924681c266a40c8e8f782cae4e11d4254723113031ee0af7bc75332b46c942bc2474b519039ec24a51464595e2968728e128d9a845ac70f25246abc57c2e0b07)))
(br 95
(k 7 10 0x41cc342c4266a4961a1c4294934ccbc93a16c18ec0c40e3a4544ad5281c765e4345ca133592bac495d65c8849733542e7a42c75c142e50942cd61a1733507b4a8eb4fc2c958eb9a87f0e68f52aa63af30c122e4e475e64fcb99868ea2e0647422d53350b19ac3422e4e9fc0dd6fd)
(k 7 14 0x8eb045d860a5f357589fa7de71f0f786895c9d030d64aa56eb256a59a895c9cc7257031e6f78e8eb0f763a56f382a3c57861a1e0610e8d5d879abc45ec6bb82c1c20e7308122d5ea38580b63894683d2e133510951c3429572fd1fa255822bd471d81884a8c22e56af1728488b1ad0b50d2b8ec0de62468f891a3f3f7eaa42b2fd9188b798f328e3e28d3f2b277a1c3494a3b0318222c45a34a979cadd6a7)))
(br 131
(br 92
(k 7 11 0x8dc0c49b0cab24248606b324224d7e2367119d0ebb090c0d262570346d8640c3dabd660ce955583b9665d0ba59a1c8d8ce955da3413352e0659c266a27485abc2fea22a471b1aee1b1103dbcc2ce6abb46897932bb46e1a26303242c32424ee4a53e6a26b1b54662bb7ebe43cc59b0e1e13d95a16b357a362666712b3d88d33d157705)
(k 7 11 0x43676a310d27c1c66aa998aec13338cd50d5d82ee4a9f3e50d7982ece33581c244ae06459fa28c4ae7a7ea1a8b54b0c509254495222c5daa495c166224a4d50538cac9a88d9294f7ec0d863cc9ea1a2452b1227b4693d43617450fd4090d49672434fd2948d44925292fd4f6523f5f33b5790d2a42748d928bf869031e68d9ecd612b3))
(br 95
(br 121
(k 6 10 0x26a6aa91531d04ed3e112a942e7e7b5dae48db0c1519baa637090a98d88daa4889519abf488ab29a93e3f4524ea44aa4f73f8f93b4dc4d51d3dcfe161513daa656eb)
(k 7 12 0x30c26ea951bac2149922e0659903152264ff1b61925445d72b1d63ac49845986a93ac6d0a2770342c284b961c6c448a554bad1e1d48d9d685a243494a3aaa5462770346cc342c85bad331d216257113f606152a38d90324aa375a7c758eb7e8eb07f44a954624aa51fa92bac3fae532bb))
(br 89
(br 121
(k 7 10 0x10b48c51c7c3de6b1512a90838d460a7b94c7ca6a47c873dd2152a3a65135415728483491ab92663b3d2462953d3e6761ef3548e122bcf728c8b2433b15e519170b23ea7aee3a8918653d4707127a749ecfe061322a28752d65056388d2249904d69e71aca1c2588d45a54a7a8e9fc155e264b915e4fd4f52c75ef2b)
(k 6 10 0xfd0f97e9033dc4f606859ef112162168952a8e3a4b04d5ef2b9280f72757cac7b94f57c2e222e5fa9f10b5c9fa2944acf644ae47ca22874c854912a542546bb))
(k 7 13 0xab3ac4caec5da3675bcc559d65d8eb24cf62ac4bb0c29e49aeca7c0cc327ea8bacf711088c0d564991b61a66567711b5591110b05758579d72b1d643a25e6a711b5449d24af79584a893c6e0b0309392bdd5646c27b058d98f2b6191125430c88cf6570575895c0c4ae0a4abac44a56c73dde68f))))))))
(br 92
(br 122
(br 136
(k 7 12 0x95899bf57614a4fbf52b75c5c31d6631dd62cccb09b95aec63a56eb0fd4ad7675c5d2a42c8698eeb22e8590799a56bb5294c3be162bd6608f1ed3a9f75a9c3ad3a2425fbac86b2d3e256eb21675abca1a1a47e7e1434dc8d338b84dd743f8554dcf656bb4a824e56bb778951b442abc32cbb91a5685a75669917606747cad8e24695a5c95b1d0a09b87acd3ac3)
(br 130
(k 6 11 0x186c73ac22f0b578c35dc1c45d1f2766a0fe95959de6189f31c1ce2e95859254ac9531c495354ec5dd6c112e2ed1a183254a8952872143499bbc59b0d3acb)
(br 142
(k 6 10 0x878f795a2e97a644ad175d98685b0422e958f9de48457976b3919862fc1ad1f0d74323cb38ba5616fd13e5989f13aef998953dd212025d93aef0f74ec353208d87a7586cb)
(br 154
(k 7 13 0x3dacd5e266531dec35dc1c559d65d90b3acaf2eca623eeb1debb2ccde13e59c2c4fbad4e45d0f61bf437986cb04eaee0e2ccc33ac27dd661a5c75986c70cebb7e8478834f92d3f52aeb17e4b4fd4a93377aec4ad8ec360a942bcbb838bb1773309127c9b18eb38589f759771729c31cbb4690a4eb0dfa2742349d92aed96b1)
(br 88
(k 7 11 0x1d6fd41c495215d91949486c853acb0ef435972f10d4c8bb838ef176b37e875a7486aed9723085abc86a4296aee0e1d70d13261c3c4844ec350b09d2356686c8d32bb65863cb42ed334ac644a8265769596c5c23e9bc5dd6052a7cbb8bcb6161d69f1970f03fa5532bb91c340cebb9d8eb276bb8b8972bc4e91a2652abb91c85fb59)
(k 5 8 0x96b044b44cc357707086967236190d8591713f0d7584ee5b1724286967230950cf218fccd76fd))))))
(br 126
(br 82
(br 128
(k 7 10 0x90aecc713631c8191f9a9de7d5dd3c8190d4850310333acd763cceb0cabb246b32469b63c9431c97858b38184a8d75119c254bf9ab05771711e40cee2edde3bc9b2fd5224c75a3c9b6384db1d66c30929b53581935759211b52ea7)
(k 7 13 0x4fa7430de6a92068baec59903162eb2168187775a750642c4dc6ceb4f887859a174f819214d52575a74618759dd4e29d36970b1a893b42d66c7798c345c992174f21691a1e8ba9eb30e24cc7c4cafd770d11b2ae0630c55c0cb38784964699a7c4c9872112a8f9053ec5c58943187319ac0c30eb24cc34929058b8874cacd77072068d8b33393e13261c0c9dc6c20e989fce60bf1f4988c9f53129ccd76ef))
(br 74
(br 76
(k 6 9 0x85911759114db1c8696683abc96a4221a9b41e461cc7f20c3f9074710da2a62937c8498b326e4701126ef8e85fa3e1ee9f0d3be22bb)
(br 139
(k 6 9 0xab2369321a77c450516634a222ecb32e956266bb3ad26f921a43d1da891210b182bbabcd6028d18e4d8af24556758ef0b32ec1d76b1)
(k 7 11 0x40c27ce64058e57bcccb11f2c66a8e91f3be22bb20a9a94f1523ecf5f2474489760df3123d1f7cb2e3213ecb2ac7c921828589f66abb83824c4b94d3e126a92763acb13e4e88d94d62bb77ccc5797613659abe022cccb29ebb17665a45622ccc717e59c0e3a236609354eb2e0a3ad0346c799770d13340cb35dc1c4cd1f5d8bb8db2df325)))
(br 66
(k 7 11 0x999870524a87acc25e3ef90b329f03538b38b9172ccc70995997f038e8c72cd630120a24b0f598a730cb32c6061974743df3071068b8835389d9290b14f4cc0c5fbac46d86484bf4cbce2212e77061b2e1e1de06b31d661966c7166a7588eb2370f0eb8fa3646e5ef37cc34599964cd652068dd552f26681c144eafe3a13303808cb30c65ccc97105599570326aaac6d22ef)
(br 78
(k 7 12 0x8da06ef12117665afddf1d10f1768bcec818b15dd3e0e40c99a06c3186cb0b199a2e61aedde45ca71f246962c386cd440cbb4ee0e658b31968d9e65dc3441a4703103478b330d973558881afe3a1334ed77072365d94727dd6bf7cc9499875cd493ace4a21e7cc6d4f8389391d99b2c47666bb0f65dc0ddf05)
(br 130
(k 5 8 0x4f44b9527d13e60c9419661c3d5213e59c2d5e4951730d770705493ecb09fb1986bb99a06ef)
(k 7 11 0x2a228e79c650f9ebe4638bb77848c65f2b10b35d98e8e837926a3aec5dcf47988326c6f51d76b17cc944f4fa43c8793ec10fa59abca7a2e61aee0e236659829f2449091b9e962bb778f32ec58c5c21f3d3db0c2c52e20cf357a9e1a15e4f952bb1762ce0685c5c819de32d5259b0c42ceb4b95ea780841ccb4f966bb31cc120e59abc5dac64b35))))))
(br 130
(br 78
(k 7 13 0x1114f953334249a81fd1e3ac7f49cae4e2432711b43c7f8481fca27d75cd53e21e90c9d67250c39592b7585fb0c61a6e3630c8198614f2b75c44f61fc92a56eb4791b4ac27ea921f436190f50e4b1d53c908c39593592bade617f2726a2a69f93bac8796643ceb95b0d970d0a95d80cb33cae7aa987a9f0713361a1616c619ecc1818c15d90930c3d91d2ec753991d2929ec25264851d61ccd96ef)
(br 70
(k 7 12 0xeb12e26d2529c2a656c342c6c4ad8e578a7abe4a53d2b2ec972a58625c51e56a7abd4ef30eb45cc3608579d6a715259b0c47d7657c95e7011330e7175d986ef095b0c61b061e8d88b90659c2c92bcd5e45c99c94174c1549dec35dc1c7b92e182951769f13d1272b37a0ea911d27d2e5dbbe6626d1d3ac2adf24fb064a21e25e56ac9019a90143c4b8fe284cf2b49aa586cb)
(k 7 11 0x41c63bcc4bb2c5493d0a91fd96c12623eaee0e12e4752d5d982cb77ccc42875c3622216af2ee0e2ec9360c5c4355e32d0d758eb3f8eb1d657c34cb9391b3cc30b2c86bad37250eb42d820c354c75e61872b2ec4cd7661b05de0faa9098cccc396aee0e236758834b92b63a3c2364add71711b3ab0d523ac599872b63a144953614e4aa6d2e42d8e12ec354bce1aa5)))
(br 134
(br 82
(br 121
(k 7 12 0x10630e4242cb31332b2dc0c4186d2cc9620d2b2ccb64dbdc3b9662d8774dc3c2fd3e2fceeeb0bf3dceb84986a923e1dd4e47c539dd36242eb26490b0e56972b2888b341cb6a6e4a0c33b93e9b10f07242495eeb33884d89b43a541b50eb34caec2c6a2849ee2433b10e3b923a7aed0b598475eeb30979fb0e56c7)
(k 7 10 0x9f21e9d24230eb2bb2067b8ea0ee973ad062b30f838619dc61936a910917ec3549d6368507f16e062cdee2564fafdd64449f548c3187111d6834b92f3dc8b9871163a3c2cd064b89325e4a8c37ba6d8e17e7f21c4bcf721d36c712d2764250deeb323e20c8da0e7385873778c73f828907570da216513f9072b4da557699))
(br 74
(br 76
(k 7 11 0x931ac17d363d911439b423a167791a2229191b574d9cc2c832e565fa0f2d46d62222919272b4d9fc4d84d9debb978f7155e64ad0b1debb3ac95a6e22c70931bde62ecab83824d56474f337d5c46cf337cad36af)
(k 7 9 0xbb07b819455dc44579762358ef30eb8d8eb888f9257110eb41ac50b1716679927658f343d1b4d8bf26cf9758b33cceb26d8e2ccab3ac55a6c1846f4dbcd5e26c4ecd49a9f2889ec46858985369ab2d7725))
(br 154
(k 6 10 0x53c445d89ec6d862af1b43d03799968703d90f9597586106778ee7b5d884a3484be5e621ec365cbc5da06758abc6d031fceb478753ad0a23675b0d96bf0fe445d630c87acd0a236879d70930d96b1)
(k 7 11 0x61b2c418de30c3fa0e8e91a642663679861afcf765c7417e998d91979be48b89320c49976a789393afc5897eeb4c8eb53c443b90f598eb3cdf216690d3c53d5559642c327aeb8884ad871109b2fd871b21261a4226e1ef311b43cf72fd86cb8ea14938c332cfe2eccb26eae1dca3bdcbf8e91b2ec97bcceb7c89b47495997271275fbae2325))))
(k 7 11 0x79bdc999e6bb1e63cd7608f369c58254c0c2546d5d859936c79281071749656bb30c538c320d259597f036082dc0c959369723e81a4259aec61aa44792559b1de7010c76193640d761365dc2d098d863c2c599570318ec325697aee22ef)))))
(br 122
(br 119
(k 7 10 0x14b0103ac44fb390735198eab2469593313aa331d42c31059384568e9593f332467e82ca74fd1f6668b58897a467d07d84a162027d58cd493c1493c4546cb0a32862258919494cb0fb35257111332f93361c153a07f20e66bf52885a57110fab125a4ce32a523e2172d5292b88a652abb)
(br 99
(k 4 6 0x11975986a51f447d4311949cadd64ad871d)
(br 139
(k 7 10 0x1350955d9d7114149a895aeceb88909829b44d60a9d15795a86618a1a0c47a8e164add71d0fd6187312a40a8e1642c28e6a9d2171d23a4fbf5d6a70fe7b89f4754622c4c88b1fd62528a5444b139a5576bf)
(k 7 9 0xbb1091e60e23333426164652522d0975afc1128cc7dd6a721221d16246eb53b2c5284ec3c2c632eb53888a1c29d3b0513311e8b222994eac59611147532bb099c6622475114c94eeb10e3e9323ad4e13a871327d58b2d2b2b))))
(br 101
(k 6 9 0x41d42c34ac9aa2261bbc24aef8489d404f90a72849d92cadd609d95a8428657013e4809274ad3aef61c1414e954052524a11d53a563ef975841cfb013e415323809194ebbd86fd)
(br 119
(k 7 12 0x10b40c5faec858a721d3113b25286070514236853c05fa42c40616bf518832170155901262929f42b2fd07d2668bac94b4ca0b0b98a548590999a0aa15da943f6064ccc71469d1012ed1a5552b24abb4ec1542c3)
(k 7 13 0x1d71d08b27c4be066d2563aa510b579864a481a64b1758eb45c98a4a1164ad3e3a8cc0d4afd09ac66121f292888c0cf94a88ec0c58cd602fd758a10fb31415253f45d9464d53e0fabb0faf3548f37e885cd485c5c7bcac3893e1c4da2568f54851c2d2b038ec6421279a169f1e73f4ad1713e42c713692a23d53038e853a4aeb11d494d647663037ec054abf))))))))
(br 98
(br 126
(br 124
(br 117
(br 143
(k 7 10 0x2c4b91625c99c55962569e42c55b1b04c9e55622e795688f58b1c569e6262ad13f98bce364c51d26661ab498847cccc3acbccf2a90f225d1523a61a888c8f2ad40a429d11d2b51e55879996a923a73538559724f1cc8eaa47911d5495a4754f1949b044b858a9c8f1dcbf2e887254b12fcde4e443ab418d1e53bcd0229697a048eb0526b5)
(k 7 11 0x8115ac119630606304b11829322a81a055a18e3dd533113a2bc50e06a73793732d26c18e8608a726d52102a74ed0cbf32c4e89305daca9d824cc8b29d533779c64a39174182a50249cc45fc9c5650258c5d5a0b558cdde70d))
(br 97
(k 7 11 0x11b16719236598a3c6c4a94f3383abc8d8f317f1b8690f07739c6c65a5e3e11733779434cc58ce42428b9988b81a373183ad446e1a43c65a5d1b8f91b27294a4333838f72b243c94bce8ab10bf938ada36a732e67114863220e778879e4f720e8b65ccc28e8b83c0c3dcf66593626ccb3bd16f31961e656cfe3e83c6e62a9)
(br 87
(k 6 10 0x59c0c2754f5393b59bcc1372f46de70d28a9d8aa94e662428d9028b2ac51d1b20516a713e499566b0819dace0707)
(k 7 13 0x879ee24c3a93e56aa483c763603c9170f3dc4594f1b98aa5e69b16a9984aad6c650d1f20b07878ef8e89d182a72cc558ab60925485315ac1e0608fcc60a90ccc27e42415218bc6c8ebdc3e88f25c87a4d520c21755225d2b334fb044a92e12b1b498b325c98a4e1eb5658b326c819ee2328f3bccb99882c6d4ea902768141997192653e2367353b04236ef4653292b1c8d9de4a61a92ad5e6b9))))
(br 136
(br 84
(br 97
(k 7 12 0x40e36a70ab7b8ad8da06bf14f81acc8bb2c8b8a5acc52d16bf81c042fe064b646236bf236f7569e70d12e26e1e43c87a5d3a48487cfe371f17e3f923458b312a7b2ac55905328675fa2e06ef27e4b49795a9d12f2e97e678192f0e24a94f3f5795948c21c9b5ca1b2f7b90345d3f0ca2495a1373f79d6497c7636fb)
(br 125
(k 7 9 0x1ccc729a1c3ce324da5426d2a27f1926d0e24c3dd2ecb0f319d0eb310a2bc973da6c1ed8e267055789b7b97e9eb911b166f79ba5e07397c6dde22cb32bc8ca54bf819334bd431df37027d566ea187324c499372fa4c6e431d)
(br 101
(k 6 9 0x1de0cf271271b3dd72b52461234bbbc90a2e4e7bd3d330933de9e24c1963280a94808f78ca464f17)
(k 7 12 0x143539de13180afc5f86552bbd17030b58d86390d7ba3cef29c77afcf60a514e9eef45bcc3bd6a8ba1645c80afc5abbe0647e66ab08bc650d09193a3aef4587b04a64eef4369e8b7982d572579ec80a1a295de8b0b55caae061173149c8e972b50f386d3e16b308d917318588d91731798af1eef308b80832a2e1b0ba7a2e9b))))
(br 96
(k 7 12 0x197273d44f89ba7dea26e8d8975c9649ba365cd2e3afb041ae4162af2c6f74196352d16f57d8a7a5c7ba66f5202525eb2765c5c7988b11220d2aaf091a5d06b910620cf39bbd5f6c701628b91c9c8bc6d967d8c746c3d4652d5172779bbc53d4e5f8ab1734f2fe0222c45a9453956b97786b20c998b92929d97c75f703)
(br 99
(k 7 10 0x58bcc2ad625cc5c588f313a1ed2ab35cad41234595685acd4a0f6419def30673ccf61ce16b35c91b2630b4da6409539aac8b23690a6d324a537588950f319d0e254f6b3080a14ca25cf69b06d409364b91926c3dd3d2a4e89b13a4292f4f4ca0d72fb)
(br 87
(k 7 11 0x26c2c61a4051981a9c42d3f45d034089b3cd0316b0b5cacc9f8f7252958ba0645d031233f22e81d3c556423ce1af55888316af345c0a64996341c5d0a9525a2c64248d334b8f32c6729f0730be32a1502b31128c82f92f35a4c9090a58a0c97a0a7ba7c0d72fb)
(br 90
(br 92
(k 7 9 0x18665c7c4fbec5591f3ed862ac9310f40a5d9717151409ee4f9e70d14e13f4f7dc0c658cb9384bd26fb2ae06196912424ac749ebce36ef24685a1e1f7490ce2d85b48c9c1dd32857b86b1ec7316c4ccb47da7606b3)
(k 7 10 0x59a070108b7996665bbc0f345bbcb34cc7494886bcc45b2ca192199aad621024f89145becf30f343cf72f90e49d0f39acd32f503ba5c911011969194a55622cc8ba07012371f2364a9662929181bec24ef729f035691b79c342ae0645bbd32c3))
(k 5 7 0xf51e70d10661bec7d8fb7a9193ed0d61acc4d99645c991ea8c936c35989f0854193e9cacdf6b9))))))
(br 128
(br 142
(br 84
(k 7 13 0x24c59a947dbac59b0c859f675a469b0f33ed235790b3ed8e116559a60648dd61365d53d230c3a79f72d0fb3989b30e9e919e4b5a5a545296a0eb94a2cc14fcba1f675d14206fb34da49fcc47588b819861d68b49ca4618c32cc9b529033eceb49d24f32f1566593622d863ed2625efb14b0318f23b689b14391beccb75c84938c32960630491a2d3f75afc4ddf6759e604ccdeba9b27eb33ee46f7)
(k 7 12 0x578bd75cdc8f4a445a06638c71e69240e3213e63ab4d223c48516ab11e22df6c752b0481903558b31669129681956c35a88b0e6479564a9292adf62d4ab5fc0cbd758ab2cc50d5659bec528b3296161675d486469b136174f75596a246f756bad8e9909b6384cb1cbd9789129440d8263a66420fb81b0452de6859f63ed36c717aaf4a816b4b59c8cf332c8b93e5998e5ebedeeb9))
(br 148
(br 94
(k 6 10 0x12d264b12447581327325c96a15f6b94db1c658fb117314d82fcca8b7592d12332a2d86a910a4bd222ccc312323438914a8eb083a7a86fb30d62af)
(br 88
(k 7 10 0x2167db1c45c0c22de62a5666593640d4748c81ad4af618ae9964357e8b75d5c5a9f6619de2d47dd1e0632c90bacc3106398eb47c0cde30d191e67da06af206eb18665ad50219647d1c6099649ceb47d4c52e077d1de1673b3ae076591a44619825a8a1cfd03759232166190791c850d45c83c0d5ea7)
(br 76
(k 6 10 0x87a6c3ca9649879a389b22d4b91b0c40d7e59839acdea2ad03206b35c81e48b8bd2c8397f0361ad42430325572c10fb26d72c711f26d1963a0616a7986822d36fb0f2a79090d40c2ae8b91aa57eeb)
(k 7 11 0x22e7d8f24b9171213dbed36c70c73ad0320f574a94e25487277214bad43ed364392a1373b90890becce2cc9b25e4ee42a742abc32cc38b927598ad41e0629dd649c8525f170f642c84485f683c0d5e910b519d721f64d9d6652d65e2ce9dae4799f626d863edd72f26275849994a75c87b29d374b3c9190af3ad4e79216799f63ed8675ad50ea9))))
(br 94
(k 7 10 0x3ee1a9923e339ee3ee5ab912d4089b5ca443eceb9b8f33ac97bec489ec539597da1572af058c8d1f9c9551964253c5289b5cbec9784cd3e46c396865c9c7da073b8c8c326c8f1eeb9b8aa4919ea818991ea8b799214b5f6137250a1c8d36993edd6c7)
(br 88
(k 7 10 0x96c34435164650d799f64652175cbc868cb3acb39092548429e431981cec21a99186a92e65a2a463a6465ae64248632166619972720663bae73231563d4779398b8bf81a1ac35a85595d9ba2c3c8bf5ac344c57f03758eb0a6fb30d174345388b2ae0f035790311546516f307959c2cfb0b52328b47a3e7dbad8f59)
(k 6 9 0xf30d1f7032069122c59a6eaf0ca3ae323bcfb2469b2ccf21d6932468ba16b31d685a6c4dbed72c711f6392a2562a40e4a32c7db1d038c829d721dd564dd163ed8e791f649dd681c6642c1)))))
(br 96
(br 148
(k 7 11 0x47ccb3bc8b89909d1cdf69381c740a940e3afb498ef2a5961531d15281c3d5640c81a9de6b9045c0e0e2b424d524a98f1d18ef37dabc20afb45d034888b2424ac5c8f9f6c717e24caf2aca77dc0c2548922ca5a4df6a98e84097f0347de6eb)
(br 140
(k 7 11 0xa720e93a368b658fb81d1cf3196758f33acfb6393b14eeb81875b1c7a956658c72a5d7550c77d99629e07470a781bceb2b1206798f3173039890332cf393849aa5031172b25cc0d063ed1740d2355206f375c1429dd6133829eecb196255062a526eb8b8a1a46eb3cc91bed8e0ab539337dc143ad3a55afe071d)
(br 144
(k 7 11 0x3eccb1078186f29c83a368b65d1c818b97d84bcb46565a7c3ee06939ea7587abecab32c839f675996911967d9d67aa0eb2b10ab8199632e4e3edd63ac40a3e5554f7da0c2055645d96266817da7d730511b11655c0e0e4cc22cbb3705cd3e66a19599ba4c1131b2ad261cc559d639a4d52751d65c8559725d398eb2e45398e73918b91d71b49a6452e6e22c9d2e4c7a7899d668624c8340c53a4a95f71d)
(k 5 7 0x18ef53ac46d96236ef7991b41e06a511f6391b22cab81c7463a06172cb3cddf05))))
(br 88
(br 148
(br 163
(k 6 11 0x32c9b2322ac9b1f69720e8b2288b43d7ac312121f0d40d86b51eac70f35383cc353640c48b0e0eaf11b7da3e3ed2d16a4588b53bce1aeb)
(br 145
(k 6 10 0x11f1d6c70a6af11e49ceb658af8390723683a64819d68f242cbb1a44ad045b0cb326e0e2d5970f09b03ca9e1aeb54829dd70d40d6a11622d4e4dc355e1f6832cc75a2d8ef3)
(br 172
(k 7 10 0xeb23665bed070af7da0e30c48bee5a1f6af23e12e5d245f6eb3c8cb3acc35ace4ad20677845b1caf868489531918e57a0c99a9e3bd864354e790fb63a1a81ad502116eb2d445b1c4194e097a9cf30d4dabcbaf3)
(k 7 12 0x47d0b40c85a0640d8675ce4ad18665c3c7585796b0b3ec47bac5ab2d225689b2cccb878af26c578af82a0c3d4ef458eb539e4435d67aad5e60fb57886a06b56190d75ce4ad19659a0640d4b61c3c4894f3ecc3548911dec315e75a9cf21f6af418f55abcefa81))))
(br 140
(k 7 13 0x22d4f392b46584aa3c9ca062e2868f81a4422d661e6b35284ee367b93716d16f34d88b28e79c6c95236a76183991e911361e48b5391ef37588f12345a6c4f93647899a4679c9d3b45a944892346d16c3137244f34591eeb65aa45392f41a0633abc22de61168ba3c8ba0dd614b3b48c265259d916f3598eb08375ab49dbcdf6c7)
(k 7 11 0x4347589959b1c54a1a63832c4bd0df683c8d7240cfb21a8d972c33ac8d852bee073b2363d4b927e1a2be0f23b28ef41c8fa1a246f5085aabed5e1eaeb1eafb63a0c8d9965284edeafb639072aa14c8342bed5e5aa7c838cb9b8eb20ec326c5ab2e36136eb5ca46b230ceb0fb3acc79ca94b91de8399c13ea554b2e0b21)))
(br 92
(br 144
(br 142
(k 6 9 0x558a514b33658cb26636ef14e6189924d6a2d60657c1c2bd124a91b2bd264dd332869ba666f0c725cc637c8d7a24646d26b526ea1a3691b1d320e63792e4ecce26cfea931d4afb)
(br 130
(k 7 11 0x14a4ec947d87dbad3a3ac40bed5e3ed8e830fb32d4a3eccb1f64a93a5d294274b52fa4a3ed7a31d4a71ac8af1962d85d55aa47dad44195e41d6b2540a7c7d9863ae8e3acde2d475c94759f63acb39299d0291)
(k 7 12 0x5798e831963ca5a41cfb12ecb5aa4431d0620e7d90359ad522990f23ec86a334347c9d41825d96a931d3ea516625d9651c7d9558fa5c759f6c71d6565f6af418eb2177123e7dd648f94f11bacae29b7da0f2d15e792e230c1352ecbacc6522196a38fb32e477116625c91a45f665d653ebd)))
(br 152
(k 7 12 0x10512253af432e1e4889989b61bcd4a1665389b61cbc2accb99986953de3a21ecb079799d6a710f43b0d7a41cef1decb29c79922c3133187038ea3e2cca73acf779d9d0f82aa4818c320eab32c33932b3879033be3a30c87acd03196ef82ad49296a3cd322328d966f352892a94599367ba663a1329b5e9252d60ac7)
(br 148
(k 7 10 0x819de3ed8f050f21069d82af42d4c74c8af5ed441e62e54481a2e79206415f6af1d67db1d06232b347d07152cb878eb2cd03132c71364354e435f6af08ca1e7621e8ca1d05b8aa5e6810b31666b9782155eb33bd0e2bc83ad52a21d3241c4b92357bed190fb579e57a126b31f7033bc75a043adf661af60a91)
(k 6 8 0x25c26cb34c89b1e6b352b1c31e8e31de60a779abca95e8fb40cf3166658c779c9c339e6eb82a042cd033ac818b39388bce5d6818282067b7dabc4d9f665bdd7a91))))
(br 144
(br 142
(k 7 13 0x8b266a19cc1ccb31568d94ce2af0f739a369116614d1ba1a6c50e36c314f2765e99903a18af9b94b4dcb09124dd0e3693022c9b8dd566ea18c7a7c8c9795663a3631e9e2acc746e8616649c14399271b32e6ea5123598937d99624e3611b49becb32ac999338db2d4a50c5fa74ab61bbc949564a4a1aad3757894d0c61d1e3707)
(k 7 9 0x3eccb20a94b0c7520a57a7c8283ecbe671f6829c49d95345b2e723ec1dd2e45b2d3ea51f64dd6608ba3c659641c61afc61bec3ae6e555198da6c40a36cb5e83edd7370fb75c6e0a2d45998675a64bd18675c165291))
(k 7 11 0x43dc461af432ca75c52f79861a1d5b29196266ad3cdd7050c746d3732de632cc35e8c30cb61c3c22dd640bce520ad75cfc53c0e0a48ceb1d73f17e5994f038ecc4ac8b317ca79486588b47a952a11765af49bc75ee2cc79986bd24630d7b292b67d8398f73f75c757e23c7d9d645ca53746e0a91))))))))
(br 124
(br 96
(br 117
(br 73
(br 86
(k 6 9 0x1ea8127440d2723e328d9ac8727a25627c6e3a236a7236b59a8a5d6440d24cb9286918ca914e27aac9296a819cc4ca894e5a94b7d8a9a970349e4a1172794f133ec368d28f2067305)
(br 158
(k 6 9 0x1174ac4e62f1f24a9c840abcab3ec4c1731754b2c4dd45475524e93955bec3990fab91d43d9623c819c851d3789a3e8ca0442ae5e6a7)
(k 7 10 0x5c8fb1f44c4ad3a14ef3aec6446881c04ee20693c063208357a349d95c948c8691f627e9bc66bab9469190d21dd732b4ec145a889ce5424649aa73133e8f34ebd47da3e29d0125f1f0a7399564ebecee4fc5b10599a27372763213af311e63ce42748f5acbdea1525aa3c23c775aa76571d)))
(br 83
(k 7 10 0x1e6f5125b397e49535899f444d05418838789ba53051458ca273579a749c91340c81a269d9a89d92ab48c8838b890a14a9898a9878acc6513818ab20489a3e733d23622d1e0e7474c890c044dd2a478f34ec151325651e5244d3b033d845cd5571d)
(k 7 10 0x162fb2028e847d6a2064a7b5689eac49ea3aa1202a965a3c569523cc18d1f135a89d398994188ec0497bed1b24a2763b0345afc5c91945e6e31c951ee2618e40a0df6af13a2d51e458bf17e3bc7c928fa5ac4c5fa7446d7e8b206495392d6268f9a811b3d415f6234f52b6273943d02ab)))
(br 122
(k 6 10 0x4294220d3afb23a47d2b2c7374cc45a662055e2d441a858f397d84f8b145ccd9629c578a7459f43f9169d1f6c779c544c939539394756a22de614e5a93225cfaab13d4bae5970f)
(br 92
(br 101
(k 6 9 0x24d2b27c44d5644d3e4ad07499073992f1d0975aa0a4663a214a923e9745e7b0f13344e3a2a6562573d4752e22644e573d26688c7556f7)
(k 7 11 0x35d3c53c6446e321eca79ec4d0711d4c93d266908b642c754e5b49d0b61de431d5acac4b892a7d2b25683c763624c275070518e999219592b2d433a5f3314f95a0f2149c7606fb105538fb57a06256f740d060a72d6570322682a3b1b49bcc4648d4f4839117dc764211a3ecd44fcf441e431d43c8ec6e2615d8b9f6205594d56a8d8289e9118ec4deeab))
(br 87
(br 125
(k 7 9 0x13b9293327695a0f219e89320eab31e3b0309356a8a1ecab12a56c4495a0e979072b66e938ec6ca29e624c4098e83126f33e8559269f10263a0c94a76f3468419268131d5a14f9994c9326f111271b23663bce3b15)
(k 7 9 0x90d151d27a44442a4e3a1265320d1a4756a25c839154ae36933ec4c1163eaae561ecc72322d55b1b11d3096a25c933eaae2616a92a3b1b27a2431b8ea2c3c8b535aae0f0308dc652b5383dad41ee36a789887a2e0ef3))
(k 7 13 0x638f723663a4d6a5382d55b1b16a56bdd960c77da06830978d84793b0356823cb613cbf4ec0cc75aa4c2b4979989595a978d840a5c9387854a3deecb26618c56bbc496725acac959de978d96b29c4ad2e49b2cb58786311e4bcad3512b92a728122f117b840a1e3699ca79ee2b56a88895ad63629e9acad3d0be5391ead9c96e0646c652d62b6371563aacfb13)))))
(br 117
(br 121
(br 90
(br 128
(k 6 9 0x13f1eb390aeca68a0af4098ef59cc4c9794b1f65625ebf44c46cae8a63c544fe3e26aa8c553926b4595c3429d164792623c8b0f2935092b22c1e65e89a4d331d)
(k 7 10 0xa710d54a3c8ea1a990a3c7e2a2729fc7c8aa7232ca7a2cae1a053cae2af511a4e95b131132fe3624c8714e34afe3e95c36a2811398293913b1f3d62a11e5397e9d928a70633398e8f1377aa2c4798e4ea4e3a13b8ea4a94d75150abab72b82a273986a8447e2a7a839a9caca1c95a2c9ca8aaca3e1ab1))
(br 84
(k 7 10 0x1132330122650ca8a7461ab633050ad4065614f1b8f94729e27151518ca26514137377b97f5d26ac380c749b913136bf0799ca636b4c84993c4161e770872fcb1a8919a2cac9ba568b5388732c8fa362548795a9c4de365155195afd870d)
(k 6 9 0x4ad4e89abc1432b86892c349b15f86a9c53c4d0263c542570d17e2574753c55025654b24b4711620cbf6192b21b5951d4f3d50861ab499986b90e206995c548c9ccaca770340a9ea29d)))
(br 101
(br 90
(k 7 11 0x12524b733d4a2a2a928812c67221e811ef012c6ba7d0ea262a8c4d15958933d61e1dd2b226f580a34b089723cb0a73311ef015489723c44e02934c88b2367ba3d431d21e80a3a414f7406c245d1b3dd0f3b9ea27254e8aa8c4c0da3a8b2b1459054bb0c44e8a58499a890110e81286729395c345390d4b91b202a89952629c86a3633a4d02ad)
(br 84
(k 7 13 0x971ee8f05da88892ae71216369311b5391623e1be569722d862e48ec6cb1aa22d75138c35270f098a727d9a9372e5454e67a1431b8e81e66258d1429c9950d36256c3186714b8c3459371c527511059884b927053889326d4339869d430d2e175264bc47c4d05a89151f70d3c90f4bd16574c37bc041330d46c8ba053646d2e0659ba1b511f64c62682c6d26ad)
(k 4 8 0x11517a8ec86364549ec84f2a70dab922aad)))
(br 86
(br 90
(br 64
(k 7 11 0x1271ea46e1b3123e44e5e2575112653a27318dcd45f91f4aeb20d3518990144e5f150f5478c34388a9157aa4e5e3ec1b526a78282f99c14d0e2fc6c236932faac439ea8d887a8a3c3ca36a706b978f6af89ce43ea628096d093598a91540cb0cac3dc33c9eb301b491326aa998634a1e7325)
(k 6 7 0x9723e46e26931269911b8998643489c6d26a911e4bd260ee934cc044b90d5791e2b28f6191b089ce4ce8f113a487792a7526a1))
(br 84
(k 7 10 0x9913a8da8631c819cbec8690514d138d9011c4819ca9c7d88da9c31bee8622b2f2a298c6c1f7058085b40829bed433989a6c1f7054091e47ca8c4c2763a991024ebee5e3ec8f91d7dcbc4d5f7052a24c53253c4e3693043a861a2328107b8ca74145594d50f0da190d4d4f72a30522a8ea629aafe36c3)
(k 7 10 0x499c43ed8ea118eb11f692861beca757a0422f0d9c853c7c49bec50c4e36234c320a5091b4bd362350a3ca055e44c7d089cde36236a19cbec9963c5430d42415132fc3ecd5251065fcbd0226461853c1606414bf44d2f8aa06a29d)))
(br 76
(k 7 10 0x9b0b58e8b58a8cc4e89b8adac20d3a8102fa7239c755223e7d89d8985580c756a930a94d90d47cfb3992b095a2e8f0d475860a92265fad4eb0d40895c4c4e61e4aca1a3c341532b136c789c75271b0ab428814853a4e449c74bf4ac3dcee958c35fc056b25)
(k 7 12 0x53c8525454494b529c9314ec39589b7b9630d25e4351d5096290bec11d90a4d12484a39217d94e754d8989473d926a795c4c828b58a9358685ac4c2c56b0d9c8b524c5f88550b0c5389ccc4a15ac4e3a115475429d12b1271d50830d7ea180ad64a8f)))))
(br 99
(br 121
(k 7 10 0x1132267dabcf51ea2ccfb5784cc4443a267dd45729d11b3dd72899de265667daa43ed5e2ccef3ed720a89963693898b37aad4162fb578b115a22d4258bbc58bedea1f4993ec1f5524e8874cacc359ea8da4e2715)
(br 141
(k 6 11 0x474931324555a44d5eab1324564a27c446431d7d84857a21b37050a7d525ed1df685142143471154e543377dab48a898a230d28f1d54a66269b)
(k 7 11 0x23c88a6423cb5265254be2aad13907bce62a7d568af88aac7b9254551e1179ca4af74555a17b213dc97c55329b1014956623c479254c825a3d5ab304ece54356aae27032260831ee72af0a17a840bd50e4d8a1106815791392c555a1254ec4c33c744cdeb1507b7a93350c992667b8ec8622fb)))
(br 123
(br 90
(br 101
(k 6 10 0x1564b8f3479013ccad43c4c2ac4a88546ace4a44c52e22ab11347acc89a5e3a097a28b321c16c4b42a3c97a8cae1ab91e656888aae3a4d6021431d102ad9288dcc4284a98dcd456cde1ac3)
(k 7 11 0x1033cc2b414549e028f5cc965621aaf10d95ae5e6b31e646d7ec30ad3d8ad8d88ea3cad11f2508f8e95b115582055a90c944391e434ad474f7115988721a409254754247602516227b23a4ae025454588acde713))
(br 84
(k 7 10 0x1030ad95acc5987f43d36f323646d5a2e5377989bafc8dbce1a80b0c61886943394d89b26a8ea1a7b8889b09b9ca1e21c9b5689b8eb0e360fe9b136c379c4c157353c9354753db494323af31324862f134d886a3a43eba4764317088aae3a1bc8f10288aae7b335c8ad4750121e0e3394de370d0f63f9354847f4d9534bc4d86cb)
(k 7 10 0x44c9b36a848984dc4e3685186186818aab44acb326e1a2271b1430d16644d4f0ba42d1536818abcc598b98188ea64ad6192725e95d3c49caf2644dae62345798b317ec315e5c986f38688d89b30d5a2729b18de6a11665589b8dc844fa3a2e5e60f655936a19c87b2ac9b90c46269d)))
(br 129
(br 87
(br 131
(k 7 11 0x3c9131756a53e436d0b540ab4a8a429d16a27643251565c88cbcd0f4ad3a13a55c4e7254ca9d3c53ae6433d0f24a90f4e88d1e4a19c9395a879112b52742571b45a148d9724ad56296fb4e9c6431d08b2e8b510254acc3c94246c843e8792f9429d3d8931ec6b0be538d72107b2f94e1ed429d1025cacd0a28458a34bd05d475421571729725102fb46c848e91d1d43d9165d9e97aa907b509613ca74e345)
(k 7 13 0x4751308ebecd624d4f2b0ab46e2625e8d895c6d131d242a2a5f3d7d85153a4be3a25f459ebec5093d429525a8a74ec4cf71108a96a6b03caa4851b6725a9ee264ec889539cc4d2f7d87b139444b53dc4c41925444f624c9caa27b97bed3a3ec538b549c4e36ad09dc656628a9d16aa293aa72325aace56f3))
(br 90
(k 7 9 0x88ab4b71b27422d7e4743cab65649451e3a56c6df62744ea3c5f91e56c6e262744ecd44793b4528aa789d46c8ba3c760ec30fb9f883a7c47cacf309350a2241e431d8d883a271113e24d254cc853ab9)
(k 7 10 0x8daac2ccfa20eab2ce2e41d1b3cd4e13a515218ec44339218ec1df6b91f654c9d898899014a9ec959f68997e678882fd21aa8671fe56fb23a29c7f56c4e3629c0ee8b95c05e646c9589d5591b4acfb4999c257218e92b0bf0f9ea2e0ec3)))
(k 7 11 0x17307132033ce502f556c4c4c95a0cf0789acc14298ab63659849c6cab22e0ec31268394e5991d45bcc1667d1263fab489a0f1d0fe2552e4ad170d618992545763612b45b1913a8883c764293236416c6a891d90a5c254ceb35c898a4288aac9084bce681a8882a42812e4ce434f293121545724855124289d150d40a5c86a2deacb))))))
(br 128
(br 117
(br 96
(k 7 10 0x53ca47daac7d94a5894e7315e162735f8829cd1d53882c94475335d16a2355eb995a541193eac6ba2b60a24c8297e8b232993ee3aa90a3bee5208d4a97f299288c95aa71732b2fc1727b23d6b139a8a72fc579134854e2657f29286ab8ec0c2472b5892912655c753211eb109389c14958ea4cc756a257051438ca3e24e56a523a9992896ca489c14a1c75f6c7)
(br 101
(k 7 11 0x252b1186458a52b5325c913475052e43ba641872b45ac56b0d0854c861c85724a449536b948af44a6425892b829354748ec842deb59a8a1c363b1317a49e1b05a8852cd4ad28a4e4b19a921949274ae0b0d3c9152f51d23a5ec845e92b86ac497a4e2730d95c151643497a4e95c144ee1b1d08b86879a26b547cd5eea9)
(br 121
(br 84
(k 7 11 0x4a51d23af74788ebdd3611d7ba7e9b5f882a6c7ba0a3b91f2b45d748692f3de3a3dc8b959055688e9cd7eb510d1033547505a89350b99aa5282c343995749c74f210d3d91d415272b579051624e60b2b45a9c2a221d5f2b538a8cad7ec3)
(k 7 13 0x434b944c92a6c86a2aa702850b2b58a4a215154cb1c4de5a26c4ca2cb95e847caca7252bf81844e2a992322655a116771ac5795a8395c958e91132476525c8af2269315a8f29caca7ea2afc14e57ce6b24e572a2cac2fce695051562a795a2e1a12a4ad62a72fe062849920a8e95a5890d2b49595b1d4ca3d8eb5))
(br 86
(k 7 10 0x4cad49788997e819a89158c0c4287ba6cbf3ec9930d22bd2721054094b19488910972465b43058a466a2269182ce5f65a8791134d892c8d06912d532c702fe3225e935a8f2819a9131f661cbe3a50ca19397da6c539f69330e0aa9)
(k 7 10 0x1150bf8198f2d12131d4a256952563bb1d6a1ec730e6a51164dc8c3b97ec30e65aa4d531d1218e88148c5fa965a8aaf48a895ca441656b95a88ab0cc705acad2a5fc0d221234daf455a142fe066389b2fd7a9118e1ef0d3b861926254f747c76561170d5fad53325)))))
(br 99
(br 121
(k 7 11 0x42c49bbc254b1488914b4794c8af5aacc20c6b2ce3a2cd4a544c111eb55c89520d5f2b12b578b31072b5c88322c54932b310645966116b357cae3a1328389bdc9188e94f529ea8b7789911d4d56a6b8985696a54a3c4c89915e3ec156a931622be4a21d328304150ea92656ab31664392753d4a2b2b17a8b12cd5e8b95895c74a3c4df715)
(br 96
(k 6 9 0x8989a9f52d07da78775aa4b1d95c0c24aa53be062d49926a40e867d89aac889055c882a0e263dd250a590d0e3afb)
(br 86
(k 7 10 0x14348abc286f77d92d26a25aa988848c44488f3359cbdc7d93297c56269b2060a6264cf392062665b4389aac528870f27da6d521ee58c0c418d64dc5c3de4a44e72fb10b226fb1ec819ad02b54883ca6d2709b7bc74475525a833a465a8ac4d32b3)
(k 7 10 0x1732b42c52895accb55cc0c589039489b5ea3a21a8ecac0bdacc5537130f70397a64548588f6af5a8fb44dee3ec255f6a92d4899f6f72060f7549ec997dc563a22c2cd222cd135486b256b35cad4548b327e9b5c881906af2a4b93dbec4ae4685895ace063dc7bc75f6106599570389a665b11))))
(br 96
(br 129
(k 7 10 0x2d63a912945f89522c938e8938988992a8d2c55f290da227110fab103ec4c3cc1e6a8d20f1d5791d49489c3c3dd139a9b4969438ec854aab1ee4a8da468529f43e895a4c90a26ab5aa366a1135594a7d1354692944526b526444e22fb9689329c499f685a447da265b095a4d2a2aceeb514e3b82ea9c19e86fb958ab83c863ab9)
(k 6 8 0x15277bcc13e54a3e4ecb0af7da26ab04153eb96584d53f1355c3c5c93e27de623a8f658fb26a8891d54c4d56f7))
(br 123
(br 84
(k 7 10 0x9b30d0d474436262d47dc151d59886bec9b61ab408b5aace0643486a6c86a3a96aae2643461cb44de5b1325e9bc75f71118626a82a3b371870d3d88aa3a86a64c34d9272bb1d1274465a82a3b370aec76570d45bcc8293b14b2744c7996b1d47895c15351366192152cb44aec31d559214449c8a9cae5b0516195a431d5c89723c8b0b595ae445a2e9b13645c979dd2e45b0e1acb)
(k 7 11 0x2069111789a064b50d7da143eca2a2e223457dacc4d51740d22c340ab44d5115992b272851e61a5cbcc245962cc4896282b2c82a3a86bccf22cc659661e68b32cb38ea4444566f512d4088ba07115591d1663b91696aa31186b0d322cc1dd2f59a6411f035588559c4408f8ecad66f321a23c9959b2d72b5))
(br 129
(br 87
(k 7 11 0x8e85cbee5a0cafb86d3c2c65a8e9394b4b586cac598a91025ca44b5899ec4651543497c754e21a5ccad660c622d6641cad2a08cd1516a758bcc5883da349aa232d4084968b2b24a2c56b3b9486724c3c9ed724848e9c46b55c1c40a522cd2f43452d03293c85aca454c3626ad)
(br 90
(k 7 10 0xb32c47911a568b12fe5a4b6261669923c2cc39a4d33298ea442ac474e28b8382ce568b7984092d58ca44a5354760e79478a911e79569292b42fd2b45c347da5641cf33c85fd2c3bcad171d113948a3a9ea5ab62241d2f3ce3b2d4cb0c11b354b496c760e21a794a43cc75e64fc1ec8f8992b2d8881672f358734acb532b9)
(k 7 11 0x8f25a4b60eab16622d7e2f47dcb62625441d1145afe3a910499571722d1e79855cb4399571d126559665fc3532a51f6898fb4a88baae0e29de6b9089ca65a8690d8e82cc775887f5fcb486a260d32d4a9ee222fc3da644a5114be26935687b0a3cb532ab17a96a3a8b8392b12b3b90d59a2de6c3)))
(k 6 9 0x5390789aac4ac8b83b0c2a4888ab9aae60e569074ad114cacc5987d899ea12620b2b4baa4b3129436568b61840c14958eeab10d3b952932cd72cb))))))
(br 96
(br 99
(k 7 10 0x1f51926a8ea0a5ace51113989c2c23b13222ef8abcc14b39479352731d899211e7192665ace41175d8ca732b0b59cc4e0aeb1152262aca57bc742448b75c167214352c764213341bdc50c44973338ec8622fb)
(br 119
(k 4 4 0x3cc79a42a51276584ea2de711)
(br 79
(k 6 10 0x3cd3946465c5d2122e90a941569990c744c8cb8ba92099b1a66fb90c4444d562c429e4282a744caac4162eb965c3c9597e13599c462623a82ce42aca1ae4214f73790c45f6f7)
(k 7 10 0x43c9aa0a4154eeb04f0ad27c15d69324225d6243e6a4851982a22ab1119595a29c82a4dd6106969194e9274f62282a5c13e2282a4e1ecb0fb32e221054eb2e1e414575620cb4ed551d82c65d62222763a87b2c29499a663afb23a878cb26f3982bae428b))))
(br 117
(k 6 10 0x3ed8ead18ef31212f463ab65e2d4bd23290a2d960a745ad4bd232c779ac44857a0a5266424e96b0d043d868b9329790af5964149cc3463c65e6b9)
(br 99
(k 6 13 0x837ba86fb11559ac421e4ead5722d6262d61647450ce450d2b09ca84b9a19d61a1d4a1aacb98e89d3dc8458c55f71111315b11266175164edf6888b5122fb94ac62af3)
(k 7 13 0x41cf332c65a0ab91862b68b5989927596484a4ac5562accb10e3b92b3390b32ce6b35cc4459861a755a43519030d4a1dc734caccbd09782ad642b9658c326c8b93f1322a284b94289f22d22fb2cc26d17618bf4597220cab22c56a730d1572112f49e8a9ca42b34ca747d99630cab15acb8b913868a2a7b1721e5155a8ea2a4764f4948493c348ea4e4750ab959ad622f7)))))))
(br 96
(br 122
(br 124
(br 117
(br 140
(k 7 10 0x2a64749cbb16f49d1f1d2265fa5a29c8e9e6bfae9f42e4bf29de63cede3cce647c93079d7506a123a8f222bf938a11731f12afb1f6bf5da749f865c5cc310649bed761659294c2fd56292a991c634784ed245d20546499f64ead)
(br 147
(k 7 10 0x45c4fae4126a182cdc2acc75093d1ad731f09d1ad3e2727d27292ad55a4e45ed149084fd1e4a0eac79cd742acfb3d50c4ca1a3e8b92b8282d58e2d4c7434ae222029cd743ecf49c9395aab6268f09f8f83796b43828515475b13e8ed0e222235d13f251013dad626bf)
(k 7 10 0x10521ec309d2ae3a4853989bec9c95a8293989c945f99687a26222ad23e2e15b1709123e731315b117d8fb0ab275f71d146264614f9479cc4d0f25e928ad286666184eae4bf285f711a19fc84a56172cb29e1e8f8852b53913a6113a56c244e55a28d967d0f332d0a2ac8f9ca9e2735)))
(br 135
(k 7 12 0x41b0c418952f986bb0a389b1c02798f39a1a0d861262766b3989aac61841b0d3a6384e506c314923b515a88121227587359cc4d56ad16a20c7b7987728679c7c5453599c1d76097959074ad768361ae422de661816e73135592b3184730c45bce32a70a32d6863e91d186ad1322b56a61d0c8ea5a214979a9f5561873516a4151356d544c8935a8992549761d0d72cb)
(br 132
(k 7 10 0x274ad266cb09d2b666bb13726e9d90bcc578fa4e95a2729d2b6661f4ad63c4c4e42a6a19caae2644de72715a5c8830f6ad051a7542bb6189697a2aa9ca8cfa56ccd962729398eab2669388f94339a5a8e261772122b2f44c53d3750c9de6ef)
(k 7 11 0x4eb0c2d52e4ebec22cef798c32ae26275f6a1117958c38989bb2c95a6ead7d91f2fd130c750bce4e0ad32e6663c4c0952c68f3392bec49c53ccd3a15afb63bce3222c568a350aec28eaacb2665d8aca3c2752a50a2cbb61cac4e52f51c4c5392a5e8a33e845a567d47c5d9165be72a14e84bd16a163bcddf15))))
(br 94
(br 101
(br 71
(k 7 9 0x10b12380bbc2644cad6032724697ab3190f2858a342d2316b27808aaa3a58ccd278cbf489891a2f0b2034b51882ce66614682d8c3bd535aa0b3913591a270193c241332b8ca025a8464b7132328b9cd4a13b80c5d46f7)
(k 7 12 0x25c42d32b10de45eb24251945c7d9aa8c4851979a9c3ad4e43c2661f310fb0921f1907556919414ef268fb39518951fafb2127d4b8a7119aa9094655a233099ca8ea6811163f47ebad4e49d3e4748ba0c37a44aa9194255a42c56917059ca044f995473726a146b521f059c826b6f87ce429cc387c66aa135b7c3c1c4832258643d33210bb25e1e3dd0f61c66863f4485fb09090a0abb25e667bc65f69d))
(br 83
(br 117
(k 6 10 0x3daae13de639a2539073989573cc1ec6b519e74b1ce1223e819cc2c4268a15991a3f0126b090651cd0648e0279c866efd)
(k 7 10 0x3ce96a3146102a39cc2c7d84eccde63cd0b51c6428e262468b7984bb0c9da66f31e6fb8c840696c3146f37789abcc569357993580a8e1709202474a5c8d86137a59ad1f798ac8e73f13b79883474f33993f61a5c212839babdf6fd03ea5cf64ad860fb192267b22f0b518f345aa611989a8c95b0d3b0f))
(br 80
(k 7 12 0x22c8490979a8c2ed1228c3bcde41d16bb26a77b0e721062faec8b1ee1768387b0e3224251e0a9a88cb0eb28314628d76ef84a744645ace4acc248aa130b5189a9df0961a3c1ae122428ac65f6226617592742c8ca12273054650b45656f311979bed163bc2b30935c4c9ac2d464e4909139ca133510f456567dc642732b8abbd86c7)
(k 7 10 0x2165d8f31522b0118651899bf577191d622a84a0df6232956190520e790f282ce50906b8fa2677c65461391ef1920b0985a8c454f251b0d1e424465f64ccfb2767dc2506f30899f69f41bac7783e91e5b2126b89821e12ef0f21f6328f85a8c4652a5191547b0d8ead))))
(br 99
(br 92
(k 7 10 0x1067796a44e12f323a276421197b9377ec444ec1506fb1095688ca6a4aa3c7e89d3f66a9352856a3c4992b4794c47a167ead4299398c9fafb8891327280a3cfb1f60619aa3cfb41ab423d261558c984fb41a760aeb11e8e8a10eb47ab43ecf63ecfd3bcd29d88847ab4575214191e47c8f9a8999edde9d8287711d35c4d2b1f697088a550575a3d4ac3)
(br 86
(br 97
(k 7 11 0x959d68ba3c8c88a9fb3142495a2b19acac4525fa2328f52c747da269ca3277c141e5d644d2b22afba89334bc7dbdc9592f75ce6323edfa4addf1111f3d9e64242dd2c1023d9c90a1d440a749eab8989cc7dd61e53913941c3e5735)
(br 81
(k 6 8 0x84bbc24f3750d1e4e443c25df0b1ee0faa54762a233151dea5273054442ac755091e143393dd2735cd61313)
(k 7 12 0x4651d233052268c9fb111057d888a6a82c248aa12fb41bcc20a2d51f4ae2333479f644d09226a4a7227cd31d22e565358ca12b123210319929354662e849f7051134791f09f13127466672b308852335d4e5f71141bac0fa8375888a0ca1ac49cc15f626b091592963a2452b3bd711f681829091227d9ace45a8832248525ca71126a4753516b1175d0e26ab)))
(br 80
(k 7 12 0x465090618c885a32eb9c8f33ec3fc4cef84c14859f6157133edee23e9586389ce51975c4484a2a7d125485358492b3ce323cd0b1872b187133ee722d421669959f677a2c8c88b2addec388a74799d6858f31d71142e56485f61ef1126b21898758294c2eb2ae267d9fc44d5651c2eb2157133ec7d83eaae267f15651c2e720934a841b0d3a5d12624c8b1ca96331d)
(k 5 7 0xfb19588a7c654a8b095a2d4a2568b58b0c4151179a16a3))))
(br 119
(br 126
(k 7 10 0x24651e66cb19645bcc4ee3e4ec96a33338baec4ecf384865ccc65c9c9daee3208b91b0c11f1599b2c12f338c825e671940bcc8b9192ae76bbacac42ac890bb52ae6421567912e5dae4619965dac6022ec529632715a14658d55965dccc2b4b993bce13350979a9011f4b5938a297228b172d48b93b2e4628c9ba2c5dc7ca295a0fa9d658bb5cc9de711)
(br 132
(br 93
(k 6 8 0xa385aac4c87f5295ab90bf4448fa4e99c14b210651c2d2717e4960a1f563339a85f96241e6a82ccc50bce429d)
(k 7 12 0x13949c9c888aae4e1339aab49ace696a31314d52d27d0120a1f49d50ce4444b22acaba3d3e45502ad51c2c1ec8b146ad99b0c4dd461639e8e7359384562f552b4aaac445c9daaa721655b05155528fa20f554e53a49ca325d5b3599b2c5f89710236a2d4e29ca32c4fa569271cc8b0e656942a39b851afc4153599a4ecb0cb52a2232ca72fca39a9f44d5213d91688a853a1024f60a88a5d72f3))
(k 7 9 0x13352d468f08b659762ee329d216ab123a49238c8559f42ec55902a38cab45d92a555964fc5197645cce329dacac42ed861cca38584e616a303e8b2a34e94993b2e462d422e96a72547d2b44c8a19ca75e711)))
(br 139
(br 64
(br 136
(k 7 10 0x15aa33dc9595ac31eecb25652d96eb0ab3ad723eceb2a29aa2aab569fc2b5564add64acaaa569d0eb4989151ab597270a891fa2ab5d632e1f190a2c7dd64bc256a2b91457595ead7d8ad24f5526630d27a1c3d96fd)
(k 7 10 0xad43ca18eb43d0985875cad0f8c90f21ea77e97413b21a1856bdd0f426160b196b2d217e8a35547bcac65c3e32a50cb878ad75865a24659d6b990895bdd0f8c907123131072ea26b9216bf186859d6a70a356851d5c7ec9c5c8b1b7cceaa27b5787b2e133525a3ad275687dbae422743ae4ead8c8eb42c998ad8ca4e2b50f85b2e1305))
(br 74
(br 92
(k 7 9 0x232eb196759016188fa0c7f5dbf4659d6405fb350f77d98624e3992f196591943d213f5771d176514ae8ada2bae3211da1b2cfb3ae43051f61264bc3d963ed0f5d8bea8aad1967da3e11f2795d753d758eb32ca2bedfb11)
(k 7 10 0xeb1fa8c919828eb3f5624c87d996fd0fd53bae6e730a54761642c32e3b191967dc45fa23252c2cfb1198eb2dee2c49915b1108b49e565463b1975a3c3f57d2262221f3524c659f65d9861465d9d45d945d70525629d3e3ad0f3f44add75d3ac441cd9661839987355dac6329d))
(br 79
(br 136
(k 6 8 0x2acb9172212ab2e66b3d093baccb5c94312f19226b8c9d3555ab432d133ae6a44c5dafca1b2c75a3e4e4fc58d1489cd4f72870f8ca744cd43659d650d1f28b234ddf6fd)
(br 154
(k 6 8 0x524759ef192e46591284849dd6b9569194253b050ab2e82fb2d3a3ac2faad5ab111e14f194253a32c39bac49aed72a5)
(k 7 13 0x5a845b2d3a5697443d21a183dd1f31426162752d1ee75a575d8c8cb27425d965d9f6b90fb7b86951a3dfaa5143559724e81ce329d083cc6168c9faa1aac65976b92e87d99675a3c65a329d1f665ae5262923de328f196538bf29e329d1965dae54b1d13a5c9432130b34836abb0b1f65da1e90d0cba0b965c9c90d0c257594ec652621e90d0c5cc9c49d5784c2c4e8da90c654b05)))
(k 7 11 0x1569bc4447c148886d4260a2569b974a59acf48aa0290a3247c7488927485194260a9d0b1758fb3ae3221e84c149aac484a961642ceb14b8e88358bedfaa71011fb1d859f62ac444a11fa0a9d5dafc4e8a32c484a74c6212889113ea744c9115894a8f93887a66479f69d8c89d16a30d3b1126e47a944051e485354eac5facb))))
(br 144
(br 74
(k 7 12 0x1192643dc8b6583ccd6a52c453c15d6444a5265463cc52962414fd53bac48893a663a79b2c475fafb39cdc1fc87c665a222cb3edfa811968e9273f4c388882a9c53a05120f32edf6b10bb759f7058ca7441424d6a1fd330f658995d852a0a6f222997591919695a264ac87b2cbba19fd8613b114151d465f6177071d6445966b12e6189f758995dc7c23e9f2ec9bbce228ebedfab9)
(br 69
(k 7 10 0x3ec95a0e7daac233059585d98735839f69d1e67587da7632a724649dd6465f6bf0a323b275a94a45484a0e87cd49b905446572726a82c6441632fb4eb2c3ad4b79888a3a79cddf648ceb3ed7e1279ba944569e9b82ee6b3383a4e7da7596fd)
(k 7 12 0x849f64caac14b092d4fb398f33eceb408265d7133ed561d65da6423a7375976fb4eafc49d0f3ed561fa29a054a4144464e8ca653acb1561cc9d464fd75a9c8294e3f43accb939fb114c865976533ec3f5d6a75281cc977ebec4466689aad6ab9)))
(br 79
(br 154
(br 132
(k 7 10 0x1470b24ef31770721e75a9c7593314aa385919798bb1d65da9475a0646bf0bb125b3cce164ee1e12e75a042754aa313a40afc3291e4eac6464cc79cf479c164ecb1023aca1558eb4781647165a04519d68f12625d9675ae54a32cbf2e4ab1aca114675a3d5a28ceb08f75a9d3b13)
(k 7 10 0x52428c47bad5b391468789d05f4e91347ab5d7191055d88cc151375ae42fd462e5762748ca3cbf17e89a0ab975851956ad15632cbb5cc3c5cbf4a7250eb5f9113f50f65a2c2acb9878fd21e80a227ea2488ae4398734e89da283693b4515b85a3f3faec641e4ab2e48f898ad82ce5d6a7))
(k 7 9 0x10b10bacac51d24e9bc442d8ad58c642ed7232d6229cad2e62232c32e729d143aca22ab081266599ca22b982c3c475565d905082ce5070b16251d5954e0a8ec65f6f71198288cc16a62731908b82a232747893977194e88cc145763293c4572eb))
(k 7 11 0x75a3c5d88ab2cbb7b9d75304cbad1f010c33f95f110f725c7990f618f77dabc538a18ac673cd5eeb40865bdc459054464eeb4790f19649bdc45a4eeb105444ea30c6358aed3b191867b9054d5d63eccb2ec9ac3c3ed4512647d760aeb8c83fb0caeaa22d4c33ecc630cfb3fbae22b9))))))))
(br 126
(br 101
(br 119
(br 92
(k 7 10 0x10520a4444d51a52c04f339c9c2d556568f94fc6c4068646c888a580d2e460a51f69529a7c9494a7ca0aad9980a6a53e63247e0b3322226333829099dc9de69713a22ef9468ad11a9d9a849e668d2760a252fb04b1cc7b829f3334a835a0420a5399a5d4abb)
(br 97
(k 7 10 0x2b42b4cf170658095b2304a516955894a5491912a8ca45462128c93a1f652a356ccc3e822de7294a947116f38c8a5094a1ccaa32ac2f546465624f51952a3e022235550c3f89d23288a528143a8d5b27)
(br 132
(k 6 9 0x448ca9f28c82a4a24e21e67058ca7479a02b505dac66a888f35a9f42ab1123693cd546266bf24a46e6aa34883fc9c88a529a83a9964ea31558da5d0ead0f3388fa15647cee0206132a36a325d5aa5)
(k 7 10 0x731644654658a3c2024aca44ac45462329558a2c8093140652556227d133ac8319e711a4ad42ee0223c9712ef346cbb8c83e9564f51f012664791648e0279c664e5648d976fb0e68d8f32ed5226747266f38ca5488a2a5d9114dde67d11e55c0662a5))))
(br 124
(br 143
(k 6 9 0x12905aa448da1d5b0909552d2e8788ca44ad8db0c8c8a5c75374a51b4a88124c24c9f1b56bac415524f875afc5d92e8712f0556843ab4975a84fbacbb1067994f464ad4f66646d4b61a5d2ab9)
(k 7 11 0x11d1726182ca54519f43eab5d71702fd224fbad1d4a83ad7e9117f1d3e851a44930bb456aa8717221e12759ac27a2a7d56c6c99a1e7b91705d92e6fa1ab48b88f99a557211f3303ad1d0f4a95b1b6189993b4cd2256c6c2668ea551f1775c6410ead84839ccd865c82b6131b3584b5553995554ccca38a9acc6c24d5a24d7228c938ed2cfb07))
(br 94
(br 140
(k 7 11 0x27482a2482a1c1627988f4ad6516566120de953de3a911ee3cc4ecec808bb4064679c849da8e80d4c8e93a80c5eb251cf345c4cd272768f5382a94254653de5246e424cc49c58d145192e3989741a76b294d0e2e13349d235941412a91ac9ef4708121d46ad406a6c3)
(k 7 10 0x891d661ca43acc394bec61c1c359f64163e21261c7cfb94ab414e4fbad1214e51bac3295ac39490f0a396953828caad84c9441c7da0e790777590f61ca52a21c5896a9111d3cd4e4fbad124a453987351d628d861e54b530a730e6a2ec94a8ece23e8723f0530c4a64a8490761a8ea68156cc45891749c8b88ba964e49e1265519177b846c94539521868d5199425d1248ad65301))
(br 139
(br 128
(k 5 8 0x94ad426aa961825e425fcd5728d106479165153d08d25cfa47897146c332cd552a5)
(br 140
(k 7 10 0x2b41cdd661a5443d1a1865ca055a17275aed0f4aca42557221e95619d71118649cbb2ab335c9334ddd70513a2b4ea3dc4cd37acc151a2346f26e61972934ac744b9434ed765661e3ed3307147cec1c5462a2734ad0e3aa5)
(k 7 11 0x2e4aac248e8a316252aee127d15a4a63a27cad4752e30cb909756c2454c766615b0926a4d4ca5292a82ae57613eb91728894b94a5458a22ad75c7c8e824deead6188e9cc8ec6cf72ed7227a9527b114a5d6fb0bb1769f5c89530ceb4765325)))
(br 144
(br 74
(k 7 10 0x58a3a9113382894a22a78f893c164a27cbb222465629126f1d7dbac444b14891f79a3ac32928c8eb24aa324e8b9b9191d69f1169aa76bb47636a5081414a5928975a91941c4bc7d8623a9323eb3a9e9714abb14f4b94f5d91f75a7df6b9)
(k 7 11 0xa32c46545a444f86554bac28ce2c30bb8f9867d882bed3eb902ee130592884c16323ecc31057da7d729d24a48d273ee02b51232133b12732d1c2753e2769f22ccaf38ca02202970ee9313d23e35996122ec977da7d72a5))
(k 6 8 0x75a264b314045dae41954a13c2c8cb27568872944eaee0e29603090952b54e23487a5487ae4ad618b90a9c6e62c30fb098381567d2e5868d08f11b153e88b32a9602a9))))))
(br 119
(br 97
(k 7 13 0x9d0cb4b07d489e62ae03031464a60615b51bcca39e680c0cf623c8cb1df6246830a5274b18ca529111563a07012524a67a98a32f3458f946482a227ca334527a398b128e9f291193ed069d5da5493882a6a94aae0614ac726a23d4b03808a90f69d29de625576b91e65565e8f94e5192747c2752951ccc464a4c469f033d95648d037d8ab2e441a743ed2a51d3d76ad)
(br 92
(k 7 11 0x1f2971f2276226511b47d5a47d3b3513e3ed2e951035388fa3297998974cdf7051350c6b513d5aa7cad8d89e94a93c44445215acd50581aac4e91a2340d73d4693af93285f8f69d11f1f4ba424d65fa366a13d4c9cc14cbf1ad1a9f0d690a5c84a2250d33909fd4a2429aa527cccc236863189accca71713d4453e9909788bed2a129a2a62fb15a5292e27b09465314fcce0abb)
(br 132
(k 7 10 0x9f2b41cd7e4f89aa248fa7c93ad449d3d888b59ad555aa30fa294e62749a9f43ea96660a54a5353eccd5abb0bb998c725cbb4191b266bf39bec0737dc66662d53114b198d897aec7cc6d7e4d50528cbb0f626a555f31b5191b5d9f45dbed5af3)
(br 82
(k 7 10 0x2ac2c8fabb119404f33588cbcd161e7195da545594946576ad12a3cd032ec81a42ab80825d0341bec8195aab12e25516f312147d2abb8ccec40516203035588da8c5489f8daec8da06ab5f892a7c8d917030d646cc745bcc31e022b31b22ac779906fb119a288c932738daed2b31)
(k 6 8 0x23645a8ca79f2448838caec4a8ca4e88da2e0613e4ac6c41a75762647d26b0355afc24b1b518a340d561066f119589f576ad)))))
(br 95
(br 125
(br 117
(k 6 8 0x222632027310145c8c20aa92ed3a0e69f5288b2ec8e91a2456246d4a734ac842963a4f6220ab48c152912a5553a55917119f91d22e5f03)
(k 7 10 0x4049515649c5c46c8f275160e71b2752655c0c23a71254e61498dc76065589f25481cc576a5105458bb1268b1264f9254e925469cc32a9643090937b8a5234e610590a357612139a4c3f8e61cc2ca4c7f90aed2a14aab13e234febb548ab027d2e3a23c5fa7a4e06b9))
(br 128
(k 7 9 0x254a50aba966ab924e1729548d7627c9508f4f952a551c2c2d53e528a984852a6abb5cbcc42446ae6462d44fde6b98f8a514e5c8b9988732e5298fa56420b988a3a951623a91b3529552eb09ac2d1e4d5562d451a168f2ae3a24eab5286b2ac8f7588d1329510653d1e13536c94d60f2a798a9475ad57303)
(br 131
(k 6 10 0x1470b02947d24a738bc747c9530951c6c3e48dc5e3a484f9145b18f9474e7175c89d11a529339aa7c9a94aa93e612bb14a2a45dae66a9484c6af1b16b432623e64a5cd2e3b03)
(k 7 11 0x549f21257cc9d471b05c8df278b84f9255cbe6362e52714b2191aec52a12236b97cbcc938ab3cc93849686f92969ebb5c94f0715c93b4309d29686ab8ec0c8295a4cd238e89515979a940f34a9bca7a1c164247caac6caad4c5386f92d0c53bcdf223a1cc8379ccd3f0952e60a4754a488954c8a51294893a529be4a4752953d0e06eb))))
(br 92
(br 125
(br 130
(k 7 10 0x1194a4a711a4e88d2b23ad26891069d4f88ea4c44a7c57bcca5aed2b2123a24c83a78838893f8cc5c50c99d3e424fd338c889989614fc2fd1c8e8c356d2e530309bbccf64fc5295a8f6189526e40ab481a7506c7)
(br 74
(k 7 10 0x24a8ca43010f3578b1c0d5a3ccbb4c879a0c972ec63a067b46ca4418b197683232932462e2534b11e41d8c9d8188324c7b26439906488c73dd3c46d4b499070790c7413e653987313e7b24c83819760c7799765f2242ec90a4c8b51408971769f2064b9ec9b96a9323e7989d4dd8e832e94b11)
(k 6 9 0x7bb1c0f74fa762265206638c78ec9456a2215b29819211ee90c453e2427b30d8eb5080c0ca99791731dee274a7820cca29a7cc7acc0642a5)))
(br 131
(k 7 12 0x24b1d04151e98a871d39b0c4d4a5c153e52df241439a95524d480a62a516b2181aac236069088723f257c8f903198665439069d18614cc31f4ba1f454b0d0e8d9a9031314d606870534690926453328c341c854a1f4650fa770b250c7d144659a94c529213e4b24cc6114a7d0ae99b0e6a266f945e3e834a87cccd170831de662427ca1c909f277a1b0e0abb)
(k 6 9 0x63bcceb21627c4c9194d54ac77589510b92a2ea511175ad6068f1867597624ef32ec5aa42eb4f861a5447a95520954c88f52bad8f1f08fa95217595206d358ab242eba1a9606a7)))
(br 86
(br 125
(k 7 11 0xaf10549bac4994ec31d6252af0b141612eb4191b4a586037ca50957a0c42529252bb4191ec3a9af4565114654a24c949028357854cf44190549c65d62a5010a2c8dd612a837bc642c6465a8499dc4aa0def2961c5c889e65588a9374aabc8b8b1256baeb41841a349522a4c45aca6968f61b1c31e3a2c5050c7a39531d98897c75318888ea54619d6b123a53e63058c825676af0955ab0e5303)
(k 7 11 0x17a63bcd0b3ac246bd758bd40e5255a9c2f54661861aa49f18675af4ca5590b30c27d06eb63c7c1278b832c258ea38598623a52d0e0610648c5ac7d86c723a52a230375a3c2f4a9253171f22be2e478f935c6d4645cf95591b27647636a314aab8184a6067d14a2527d41c5c20e2e21c6b20d7a53df3095d84c606ab1173e5063ba062129d035a366a2066b4aca646bb20621cb52f891aecee47c6d8707))
(br 128
(k 7 9 0x10327c4fa06889d4849d6b1146818f31470b3ed5e15e81bed86475292162a63f351628ea53210b117458bee530375a5452df62ae421e68b0e6eb4a90f11eeb4f883d2d2181a948187dabc448895a8acc8c54c84caeb9b86540c57bec3292ac312a1dc895a9433ed1f32bae52bd)
(br 74
(k 6 9 0x8e839cc479d251945a94236938e92179abc9fa2e47642252914760627e498e71b1e729578818ef314f451e37194bb0c888444ca8c9cd3e263114a48dc6522090a4e36894663aeb)
(k 7 10 0x1623ad4b211865790575af452a9294c0c0a98ecc529819f490a0620a1274b5ac84bd8488140cbd578b522e476070575a249090930c9fbae0a2372105b46e8f0352820b33799949da063cd16a51e6af12e8d94781b0d7b19))))))))
(br 86
(br 138
(br 97
(k 6 8 0x952a4ab08789b1c44e0663a3c8d9373f8a3236918c8a324d52cb27a95a269b8c75488dcfcc78cbec23e662ac41a75764cca5c4d461571313747bed8eef)
(br 87
(k 4 5 0x931228340889a0d8efb)
(br 137
(k 7 12 0x2b2b520c424a72aab552ddea324c519ee4666624c84cd636cb19624df6196633bd4e32c4d4c623ddeab0fb1acc6935aa443bc9d4b84dd334e58efb41846cc663cd42d8ce8155816cab1ed4b408c6bf099aa7498d939a5bbd4646cab12ea96588d236a598d267d)
(k 6 12 0x3cd012927995646d76ef0c78088d7dc7408765925065d8cfa23f5943d24b18811ec8d4890f5551c6c0fa43cd636f3778a93bc20a8377a45f709))))
(br 146
(br 117
(k 7 11 0x1134045c98e968858da7347206565474e626810f7a58f7aea5b1101c53eb93a8b53dd3a1025ccf49b97220a858d9d59647d0380cd420cbf4e808763c46869ba3cbf1464f98f1f80c9c27efb5d9532865fd945c85ccfdf69f81818f434dd1f012fe4f19)
(br 129
(k 7 12 0x99c652750d1116b3514e47b0c19c5b9992249d6a9323a2445b122ab2ed7246c5b0b648aac3dcfaa389afc13595c65729d89dc6495cd5438e85586795a3cbf93c042eca31ac872962ed1b43889986a14e98c476d228555849559c9c66a1774f17651cee330722644e864ee32fb)
(br 141
(k 7 11 0x1094ed27099c24fecb1f6a18b92bc8799aec10ecb84a4e930cb8e8bb10ecb15943bbe123be4ea32b28c87f28f197d8849fd96c309da1a8e31caf28c9d07f6593e961864982c4fa7f65cd4ef50d0a4d547938a330c58b2c65d0d270fe4892951bbe7313)
(k 6 12 0x51bbc5da4e52c4e946bb77b0c21d1f9985dccddecb1560cb9ccd4ef998c332caf0bf27a4ea524f9a9dea3a587b2ae4f1315e5d8c72eddefb0b9809862ac55ae62642450c4d1913989a3596f7))))
(br 130
(br 132
(k 5 9 0xa3996aaa72237559a8cb9ec4c9ca7a253554f552fb2722e51f5d996799f64f4619f655ce626ef)
(br 117
(k 6 8 0x4e4a945c49ea2b508f40d4e61c642e5134744751f275a895c3c47c9d8701113091aac6e7246e5a4cd434dc63d1c4bd1ba8a4e3a17248cce32fb)
(k 7 11 0x206a720680ad440e32808bb3cc93233037d90193881a36a727281becb589a441271b7dabc5d9962ab1d19681cf62e46c89c0d4e24f294d56a2872923b1b7d881a9c49e529aad494beeea40c8dbee5ab90b94a9064b480ce52220e7d9073ecbb1d3790732cf724ea8a5a9c893d46331bac88f1ee4a52d54a3293ae4544fb3f8b954a4e8cc6d2643d0346c8dd648d9de80a4489996819078dae66ac3)))
(br 142
(br 90
(k 6 9 0x26e3dc47c6ea21468d24e521fd3b1321e2163681c1c2a24bd563651c3aea29346bec79a2646a4e11e23c939bc9dd631cab23d2709316d7255a360701)
(br 154
(k 6 9 0x638bf55c0c2e5973303a93b138d91b2e4ab8190175a9c4ea7b092068d91b65855c0d1b838f714247c0e02c3)
(k 7 10 0x934cc40e32a713a4790141d26c30bf8193d52d3751c9375bec4f91a4b91e1968d31c8fa3875aac43cce2a4b63fae5275520e4bc75d5475cf5f630cf73ac49cf4a8d56262e4ab31ceb3de028514e32c5c9d6938b849ae4176912beab1b26e8dbadf63ec4ec652711e2aafb8d9193ed3b5111e5c9194edd44ae068d8eb8091b3adf665cb58695)))
(k 6 9 0xfb57a123edd6196a32368f0fb8da55864243ce124251b070eb4251afb21e47e4e43c8d75c0432e1261bbd6b2d)))))
(br 94
(br 101
(k 7 9 0x1ee8f24b1b0f7478e651d1c4b94687825a3dee4548aa851908f1f68f258dc4c50c2422aa33de6e3dd0f51e5246509478a149487a8e43c8aa46b3198db0c1474b2ec739e93d50832d1e0227c32a8c8d9fe4aeb)
(k 7 9 0x177434644bc4d0911e23646e43194bb0c458c74fbac24a8e9cdd63ad52236af1458db0e3223b0320687b0c414e641552eb80a9c14650c65e624aa15d8f31258da8e2628c236a32ee4aa1849250959fca313abb4a8c750c5586ef))
(br 90
(br 92
(br 119
(k 3 5 0x8d91b25d9631d872d)
(k 7 13 0xbf4ae070117e3e8c33cceb4e85fc0e3b131033ad1e5f9454d43a87b24d3b2589c9c4762623b136182fe5a31c9f4ad072fe3b1b425f62367d41441d2b8d92b87cb4266367b9264ad564ad2f1d659fc5fa560fa478d73589a0e0971cd3e4ac750940df647cfb1ac5f835c4d073ed271d79824e56fb09d92c4c4fafdd640c82bec4ae4a236a1a4e3b1341d5623c879eeab12b4a9013ba5d968d))
(k 7 11 0x51bbc13b1d22e060f68ec4d4618c8d75afc3acf70c71b9a9133ad1a77b2c1034987b51c4c49e4aeb5f88d22a96b0c46bac30cfe46c7596256c377a5424ca3899d67d8454fa1868f8ecd59622af332c4e91b89a8c4793a2751623c8b63b0ddea11d66594e24eeb5f9273ac18d969389ba4e95b0ddf153e875b2c75afd1a08d75b2cbf96881a9c23c2acb67d7b9d6cb2062352775afe3b01))
(br 130
(br 74
(br 92
(k 6 9 0x11ba2bec3798619644dd7171272eb0e8b3d0a9429073ee424648391965c5c8c952c33ee8b1d1762c70f659d647d863bc5d8ea80aa5f72d0499071375841d271720f255d85dc1cef618a2c65f69d)
(k 7 11 0x2fc46d9649523132bc3991e23eb23bc959e6cb3dd0fa28a93be5a28b191764f5e6ef4eb0ca288da071944c1ccde27d07255f822f459ec6446a5b256584ec948ba4b3d28a9e93b197dbac2748d839d0dd6a77d849636a322cbb176fb0de13a39d1df6eb5f854a3c29df6731195191b54b0d971d))
(br 78
(k 7 10 0x23a23681a451d6191d75c64938fb848fb7592714e7dbae32bf081c963a84a2614e45c65d6227190c78cb0c5167a24e3250c49907192ebadf644d091e65da4ac377a843089298509898ef10677c243bcf6a77984989f29d07137591722e99c1cef5d8819ed2b46c5dbbc8d9770761945243433bc4acbfa1c94909d628f1ba2c65f6b9)
(br 92
(k 7 11 0xbb32c1143aa0227202399aaac83a2665a4c658635d880d649edac455588c9d50119675cf44549c5c4d429a4cea3ce523cc35a4c75976539e89e976f377c247ba369988d93d99aa596404a92bdd61d663976a12bd09799bc8e8a927e5a2bcab27c579bc51d3e1d65f54a4cea2ec833cc41aac419762ed53470c615ea79d76d54a4e5213f49c84979e7454b602fb)
(k 7 10 0x89a8c9a922ab2bc4f9f6eb0ab488ab28c9f7595e32c64899f614655c94fb75c040a327ccb191f70175b2c53cfb848ef938ab15663a4e2632d0e579014644deba9e88b9bd1ecb2329e939106cb378c72e88f49bedd6a1))))
(k 7 11 0x1871900f72154b0e7a0bac38ca8444cc3329138c8bb14713146459f65db0d2a2ec5190f090f61ed4655c4c7989152d219598e4857646546c350bbc8e879a86122571b40cf38c81ce4b097d8ab1e68da4c4aa32508f73ea8e26bf)))))))
(br 122
(br 92
(br 117
(br 126
(br 94
(k 6 9 0x4e4910fb47ccbaa9230fb91a7c91bce1b2124a123251e7373584bc8e1a4bc4892f237d8c71369125e90a5e3f090d626e6b919354a5258589b27cc70ce84a5e3f01)
(br 99
(k 7 10 0x1865aa3d112232710192c2c84909409172748f26e524049b5288ba0d63370932528896358a0e2e106b1849115a8971354bc8d4e962831114d4b1a1a968f61c7c4ee4210252c866a1ee52485194a56208f61c7e22fb)
(k 7 10 0x132619ac528de4c8bb61c7c5dbec8f94e2771f3ed622648fa9c99a86fb8890929c1223c93b1f88bee6a9f1621f62c596bb9088faee523ec5dc7e221071f3ec14b4896b5188ab5021f64cd97210cb90cd44f64699c453f171294a9ee4d440ca6a214e7dced2323e619f653ca6422bc919e6948bb8ca547d94e4ee3284a7d6232c8ca6425c9d8fa46c33ec8f88525e46a713f0f3398fa4693ad6230d)))
(br 136
(br 78
(k 6 9 0x771330f727a292790a7c3990d3b9234cd3ea718e86a1624c7b09f398c727cf695a3e4eb508ca0c8f5897e414791764bc6456a1e959fd2a097974b141c7c1764247cac95bed8ec3)
(k 7 11 0x2550d10d5295e1867d9e495a85766d16b5094e3dd867d8a526ca130d8e554a10a6143436194f3d14e7da4e284c3256fba1c36428512a56a4405097536f94287f2aa5098e9b1425392f3d36844e6b173e44be268fb1d5b0909f25d8e0794fa271f48c7daa32b8689f1ee8f27225c9f23c3d90293a8ab424c7b5d93f0d9387b13f8fa4e91c3616b5))
(br 121
(br 132
(k 6 9 0x2b689cd41273751e26c708d085ada6e5e4dd292a32f12e23d3a5690b3589be46592548d3611348d369111390a46973589b50af44a6264a5194d6470d)
(k 7 12 0x31c2657a9118e8690525535186c728b0d8c861ac42fd4e61d45f29d0c74365213b1328aa8a35f2b50da264a730d1a5e9352c4f92f49913e4e93261b2c5e8a7265f230c4ea9e6b1f878972bc4fa742f55e4653a9911a28ea5abc9d9ac962614e26d3348af4998596566f30c5ea9d429d8285ea56792bc2e8e29d0ee8512e12f2b4eb0c235194ea661b21))
(br 101
(k 7 14 0x4a5027ca032d09b2354a3ec795ec844093e2b5f259c9b5ec240f942ac501968fb0fb4352a85092c3d1743535529f26d90891a7e12bb08ba56522431722e4fbed099a8a8a3426e2f2d15b097c89289989a2e7dc8437a6a4dc257a912268b951868fb20a4c9f69f041a7d630d8c89aa7c9aaf61227c588a1a7e0a24a9b5e9845eb0c4b97a48d474fa66429d0a8ca61a1134bd45f2b5)
(br 86
(k 7 10 0x2c423c638fb95a5e8358a748b84e5f73563a449292544c92af51782840c4c82c94408bd31d632f9ac245a8b54f9092d48fb0d8e4257b0116a232fb10ac321a87a0ab5968465f72d12749ad49ac265e22680c9c48a032d4264af9)
(k 7 11 0x4a45aa54419361372d4089d49be44050f90a12bd050d1990a032d202404ba4268e8d147908bb5fa75f213946a4490a757a4b4203277cad4529f2202a5968b51359cc251ac721250df224f1920af995a751f25))))))
(br 99
(br 121
(br 132
(k 6 9 0x85a3c9387b4ee5eb30ad276522aa58a0abb9393b97bbc4ce4a948a4ccd294660a2333390bec97935233474ddf626a2c4bd8ca0e7685a4f13)
(k 7 12 0x4e9864456ab3083446562edde2f4419661670537a764a1668d0ef86894c352b256a8c4d1a8510659a75865452713a44c49a14a19ed1ab312e4ad26ef5a894c345e9374ecd48993582a342349d99c65f72108d24280a94b1599113bc25f018ea5249e22b35a94b43d8607b409630b26f11464a8c85f6fd))
(br 126
(k 7 10 0x2865320317425364442945aa56028111eb159c2c9488d12930af6a21717b8b39dc641ee8356ca50211b254b441977291438ba7719589351661ed3941cec20d3e4b5294d577172871d90850e529ac5c12a7b9fc7c18c3c94e862748541cde22fb)
(br 86
(k 6 9 0x9289125c5e9861313082ce4a8a731141913162414c24d440c16724cc9ac4e228384bec3ed064466616283106f7a1aec222bb4ad062232b4d84a51143bec4a511a1a6dee137131059c93788bee12c3)
(k 7 11 0x4d89b8cc4c2991d4e5670b2268ba168cbec26e268590544cf74cdf7090a68481ee16b316677a6648656bb5a8672ed350635dd0c276869b10d3c90a5a93a7b14341829d0d362451ef7425f60a8d8e563ee3a878a1a6dee851f62869b3be561365dd0dee26e1e47877cacfb42426e570f3da758711))))
(br 123
(br 101
(br 90
(k 6 9 0x42d5114382a232123a948fd88847aac23d4321a5c4a51a445fa9340c5c12b40d46524ad1d126bb908ad2ee230d105476423f505476022654720248a4c48a065211d48c9e22b3)
(k 7 11 0x1063992699147588b19487d987051f661ac64245d2188a544d89b12299398c61372161af45e8734c94742529589471868d28e99097a0b4361a9446532770a533a4e42273192727eb0e22b31297ea228490d4ad2907ed0e2f1125608d82d0e2e4c9f7214a84cc9c7e92748529a1c5c52a230b09d11a932964a24c874ccad66bb))
(br 126
(k 7 12 0x1370b1212f536c3094d0e2e2230b86aeca5850d32af4d93919c48533435d8489772916b1185acc2bc918b85dc5c90c749791d2ee4254439a4424cb1a1a96bb8bc452a48490ac51d26e4853f91a67114f89f8a5c45228e9771748c57922133114863b2f59859a4490c7459abd7afb)
(br 136
(k 6 11 0x2ed1313efb1564d84dd0d76091a2ab415ac327e8a9d7dc5c4e96a2d61610b2111d2ed0ab57dc34132a1a269b3ed0b4284d899a19f685a1576216994e8bb2ac8f1764350a47c2d6ab3)
(k 7 12 0x10b22e5ebec488b6b31175590b42449e570159ad42871710b2b4d9172f5f624cfb4ac406868cc8c48c2d6623211f197da16b34e87d92189aac8bb0c85acd6a4849f08ec044ec665620343466464ad4985acd7613626d1995acc8691d90a1212159a74918cbee5e99216122fb2ee322ee02274b54f8b52034b1f6bb1f72f2321762d5034594d0e2e2d417630cbb5aca68751176b18697aad))))
(br 126
(br 93
(br 89
(k 7 10 0x8b9099ac0448e5a849df212023cc37cec4a53d4aa332390a64439358089ac9d171de8f8398bcec8490935c8e42a51f64653227aa4a425d27a955ac440619aa0d3a12333a0d2a485350de3d26b2d4289190e731dc2792946521ab9bd1ab1)
(br 119
(k 5 7 0x1174ec4456a848b51628889b90d8e3ef31222349923ea5909094656333)
(k 7 11 0xa19f650c919a892d5c9191ac47da3e58c6435a868fc048f9357dc442fccb8b93348e0e14365c5c3395f233589aa227999e3e23b4b11794d0c8ba3f3512f337dc8480a3a589338888ba121854b014444eac66a1434cd97171435f917425972326691c1c2d4a525e671f23e91a8625e66fb90a7c5292315e4ed1b299090b133233ee221855125a30e472144420cc31913a9f186849dd630d)))
(br 87
(k 7 12 0x838bd43441ce7174dc2c10d4cd0d36f303990a994d88c91948a032f2462665e9b7989fc049c8a72667f112528092388cf616b302ce72798f3b38f397ca5020aca0e6719123295e8b322e59cbc489e626c831cec699a56224e425d7a94a22f32ba3cc9497c8bd4503630b58891d3cd2a24c4aa0c88bcd0212e835ecce4224220c539fa669f04297a38a0c4857a739fbcd62fb)
(k 6 9 0x24287c0493a7e19659c9c659f69790c741f6ab32c4bb0e2e3ce1a59ca42ac4a840a45decb2ce4e32cfb1967dc5c79c3465bbd2e21665891d6ca4d2ccb33ace1f11)))
(br 132
(br 93
(k 7 12 0x4d6470721ef32223ec468ad3ec4ea866b338393b09156ccd9608d7dccc879dd2779be48892309d9acce0e246bf21b0704ecd6664d646fb7990d24286a6a9d65a7c82a2224e2cccd96143338390b23290ccc5093d2c93d4fc9de6ef2468589d8892383890c3443d27829629d0f94d64a26b0b9483dbbe4e91891a8e99216428d798990ef96a1aa52428289da4e8358a7596b3)
(br 87
(k 7 13 0x27e22838bd27c41df22b5075ed2d371309b4f97b0b09b4c84ec44234f64da14998984ec4616b325e13e59a76228390d29699be430936bd56bec53d3e8388698d0b53813557c9f3346be423666bd2429f097a429346a173f7d9134a4f925ebd27c828f92a2bd97a433f4d91310a2151a8ccbcfb26d0b49c2f4859a86f1ee16214a3a6a7b46d2d66f3)
(k 6 9 0x2b49f3bc2a2ad7d996f91e61f71119644de6f9a8a1632dde970f66187cc4d565999685c3c0f988c4d563bde6598ef2cd9727)))
(br 90
(k 7 9 0x216b313956997050b31668d658f30b361c1c4a87359b2e3a2ccc323e2ed66f30b3a1b2e0b211e68b8bb30e56859961cd671105dc1c9090196856c4c5d256a2cb3f95144d2f089d45565dc1c2ee42f3101969439085d0e695a8b2d1af9)
(k 7 9 0x91569329515a7990d13a4cacd96b11324fa2e11acb265670109b6193e4accb8b89959c4430c4c98707132cb9691104dcad87073cd3af922250cb3658529b48d0de9d7981bc9da1b2e2e1432869b65cb479a0e1e74759abc659669d4c9073cc889e683a558721)))))))
(br 132
(br 80
(br 121
(k 6 8 0x4350b14692bbc9b9df2709fa6e4a4fc8b1467f9b92386bac59936495de86aec9390623283495f625e83216a30a393aedde0779767675a0c9da8e26c7)
(br 131
(k 4 7 0x94841ccd0d24a9d9a841ccddebb)
(br 146
(k 6 11 0x186b53ac1d6899b489985360db133ec7db0d1ec70831fd8e4caec1d75331e1e18f0b3ae0244c3ec2ceb18e3bd5318f35858c326e46759ac7598f3b9c87793626d069d27685b1d76a3)
(k 7 11 0x36a6653266378a68f89913758eb61b1c77aec106bb77a7610d94c7dd627ea99de8129f358592954d3b4d4a9835cd50b63c043dd4b35810e614db1e775915394bae265649391f534d646a316a1b461136c363843d391599c9ad8f13101359372351889a8c2728151a3428b136393248c8a92e8151a6dd72f))))
(br 72
(br 101
(k 7 9 0x1ac8ba4e8f4641f4e64788baa68f8c88f25eb30b33ed17354ebdc3ea524845145d3abb079408fb4ebac528b31f5021393f4eeb34e8ef0fe77cccf706b14a7318ea62467f1de31cbc18e4771a4c9d1eb5)
(br 86
(k 7 10 0xa314683aec7b845e269b0c2b31664d9063cc83a8bed5e15e8326c30a8c415375375a048f01ed3635a8e1620dd67d823e721ac5d97a6c858834d93935a8e263ec7723c899ac44cd62267d9d9d67da0de6c7)
(br 89
(k 7 10 0x102af2325792f205295abf44e84d489cbe8a94abd027b0a5107234e88cabc77ad502991253f41f519929457ec8ce614a23646834e92752c8cc8cf307d9cc2c11b2585a26f711a8cbf502a3119518fd40485a47250a39cc4dee8f)
(k 7 11 0x8988d759769923c465052e91e3bc9d5d9d6f3226798fd2c93709b2923e47c660247c15e622ca0b3775857c54971cc8f24a89b1c859e689c1485a2679c64faa30f77d9e607379bf54611a97a8c4e851ca4e6fd1311f4739bbcdd6bf))))
(br 88
(br 126
(k 7 11 0x20d3acb146b30f34b8f35787325d4b28af351a9c4b846c35764653a9b0735a879a03275198e3cd2e8f0834e89d5f841a7446a8d662bc408e6a325d4e14663c04f34790411e26cc28d10d4ba4e7951826cc30d5d8c31e647dd67da0d8ead18e26d7626d5e2bcf232d6a89)
(br 86
(k 5 7 0x1853665846c35d6a320e10e793ce1abb0eb9788d11a6109dd6632939e5e6c7)
(k 7 11 0x5d40457977072ea4e897a4e8f43d6a2469b5db2c9988197a4e91885a4e779e447ad477c34c72ebcc5a85ac065e136bb838ef49d1942d591d65d919ac9192e89b3acbb2d44f4724e2ee332379a6428cf326d5e21677a64a3079a4665a2a6c32b2d7663851a6ccb0655dacc5993e63a3d3a1010e6f351a9ca99e68789d5db2d6b25)))
(br 76
(br 128
(k 6 9 0xbf26dfa3ac39c8d1a26cf74de32a314e4d966af10732ccabb24e4a41ce4e8f65842d274090b2472f39d4c48e4e85ca566b5)
(k 7 10 0xf78c96b392b4166ef5abcc519d6578a243cf3246899e6af24645676a38c865c3cf35adc45fa5217e4d8bf468bf32cf2a3758833bccb0655198442cef599271cd29659e57624b0b3bcbf176cb5acc42cccb8784c61a9ba0e65c8d3e2d451d664dabc4ec4dd1e1aeb79879c644a51f9dbf43f4c29b2324db2d7721))
(k 5 8 0xad2ecc72d662136f332e420ad94abcbb11e4a596b51135691379b1e0289)))))
(br 124
(br 117
(k 7 11 0x9d1372f15e4896a4e9bc4349d8f89d8994e44cb5c9d7e45492a744e4de914da8c8aab41e4912d66e44d8e4acb5868592428ac7ca8c344f62a1c445986539365d909134564aa14ebcc8a90d262a19f7213c887aa26f5a88bcdd22cb)
(k 6 9 0x2524ec942cc9b4ea1af322ecb08ba449965a1a243070c34dbcd3a28d0714ea2a1af328698a1acb5ac3c116a17d83bd860c39ca7626a151826e26619f7155687da443ee42232fb176ef8aa85e6c7))
(br 128
(br 126
(k 7 11 0x879167ba6566b527210b5aacd322648b30ccb8ca8c618b332c8b939ee2329151a3c15e9951845a4e2667ea37983dd32a322aaf13253ad5d7371172328b4890b4c8b342d5e123174eca59630b08ca656632c8d764fca330c85a9d1f75847dd6bf122cb2464886f48d1228c85a5502b35aca430d5a2168fbac77bcd12c7)
(br 90
(k 6 11 0x8abcccb0859d6a323d3707f23c8b79b1d433913932dd632def290eb798f765a242ce1e49d0b24ebf32dd650c94b2dee99)
(k 7 12 0xc713213665a8d0592bac7592359a2654d2965bdc2ccbb14344d365f91359a8c0d68148b2dee4944592f54d4339187291395088b48bcc48a52cb0af9ba524dd29508cb26d22997584192b45bcd8f2104dc8d13519965d814353519e64ca05d615ac3186eb25f132264ad2f77bcd8f15)))
(br 88
(br 144
(br 126
(k 6 10 0x106c322e5f8a353bac4e9221cc9d31d3efb1f68f92948e0e0954cc8d66bb18e0c34d9667da74c78c93b09b3eeb32f0af7dc8e1af316a1295aa544f9c5194e8419a479464715184ac348ca7576cb)
(k 7 10 0xb37b90f75cbc21e9b758bb92a8c166246714da75770704da74a3a7691c35761368b30ca709d86a65d61872b44cfb63bcc2b24c9c5462765a8264e7434ec3c51899599f6917b87910291087b0e860e2c38689f7da75d6079a1c3c3ee2a82a0f290fb3c893a656b0d11646936246998c85aa674738a7576cb))
(br 140
(k 7 10 0xc70997989965a745da4a286bb658a32de5db2d3af70b34892342d464ae5e08ba3a759609d9e61af310d3dd3248891a653acb5d8a32b441922f363c545185195f23618af116c7798879337ba8d9651c4be7e99abcc77d93b07db2d3b47276999bc518ce59a1a5155728c4cacccb4ec8d76fd)
(k 7 11 0x12f4950732c44d1765a0ea8a7411e9165885a46cb5dad41f65462e9d21a8bad596eb09b122b35d95a31d1e16677aed4630ceb978a3a74b53ac999f645d33b0a4abb65899bbe0f150b31f6cb468bf146b3146cb3c8cb5a886bac8aa0ec30794e96acba389da344351765a167d9e461b1d5a22e44cd5231bc8b90761a1621c2718e4632cfb3bc919f70d0cb91c5cde8d24685a0e1bd4748e1a8bad576fd)))
(k 7 13 0xa730de69d09d92a5e4349d79c544d98630d1625f1556889c844ee2685c554600ba834ea2cc3958c3899f721176518a325697b0d3a45c55e6c71224c95a1668b30d3a21a63ab5761372324a26e9b9cc2c928618fb359cc4d46f7))))))
(br 163
(br 55
(br 126
(k 6 12 0x162c320e7988375ae448847d4341d23194358646de64c4b175afc619311729179bbc5482d52a479258dc752211e8da44236914aad498a1aa961820d630d75820a8f99aa572cb)
(br 146
(k 6 8 0x2849124e28c99aeddf090f32d489a8d7e16b4346596f704ec4cf35c88ac65f60fb50b0d131470977b1c23673488850b94da44b52429da182749151afe4eeb)
(br 101
(k 7 9 0x12946d0d10f46d36bb0869198aaa486ad6261950112254c645a88522d1d54c358641572f7131404b90993c96b0da890d415211472d21ab5a1850cf53115d3ee0b012e4a291f46d2bba8b530cfb8e88aa73013ccbb4cc3552eb)
(k 7 10 0x3dc3ee0630def2d0eb2cc9b809de1dec70c789c355b392127582c50b0d61884a8c86bad7e186c72ec8990aeb7dc6c1deb5848b515aa981c1c4260e7d9de808fb17624ea163bbc63c062a2bceb1df0920240463cc55aa9136405d6a10c77797e23c7db1d5a910a92468a908ef84ae60a4545cc3c5f972f704c532a95f8a95cbac98c261af3))))
(br 37
(br 126
(k 6 11 0x2ed62c304889154c650d6191b798a92c5d6bf1e6244b161bbc2d52247d0d75886c3ceb1199491f330ef1b61b2c46525798a7758a96584db1ca920e20c8f8ca7586b9)
(br 146
(k 7 13 0x91284122fb5da4e28c48942bb77c244ad1359830d629d0c358ad44551e619e68da26915f8b123291658599869d5cbdc42447b0c619f63ed06915684dbec23ca384bbd423ec9b5cb1c46d224e8e209151afe4eeb)
(br 101
(k 5 9 0x10d136bb0a93e81468525e1aa961847c050d5abdc4292230cfe2572946cb90771f4794bc3552eb)
(k 7 10 0x4dc0442626ef12d435ee435d61156191377b1c899d70d9cab4758a910b0d618c328c28e1aeb5f8b51865cb1c26d728509b6397675ab5f71b08b8c96a30c77c25770711983a023ad7e778c71f71b56863c4caf202eb12777c2454a423be12b98291917663bec2858eef096ab58f018a861a271543c5a92d61972f7098a56a754bac5166e988b196c261af3))))
(br 46
(br 97
(br 126
(k 5 7 0x2544650d123258dafc12319496362a61acb09726d8e548834e90746522b9)
(br 146
(k 6 9 0x96ac52118ea11273bd62852420c75ccb519588f731ceb1370950a7444d1b639d61fc63a6cef9688f11e77936c75088dc548d9f6c78ca44939deb5)
(k 7 10 0x10fa1ab477a02f321ecb21e81c1c839f6568fb5c8bf3dd2128ab18cc6c0feb19685cc6d2d4e44ade6838bf2e4a18dd153a4e47bcb48785fc6d2b75d155241c96a148dd16130d10d569961de8f2329d1dec72570d799133ec1f5621f47b50c343e8c7508cb48c663715)))
(br 49
(k 7 11 0xef05dbcdfa9b1525a98e3dc59996b531d2246c92bdd37131073ed522fce6176ef0bb92ab5221def344c83a3646d8efb4dc24af01b53631d2245552ad7d886aa444e127da4a9d5f848c9454bed96eb1094d87ba6ccb54886bcd5e3f52521292bcc26e36fb63889c242153648830a6d3a57c949699625e3692bedd6b9)
(br 61
(k 7 12 0x13aeb26c43566af28a2b5198a9190eb7da130da8a420e70926c7d9093ee1aeb9891307dae9f6eb80aa45a89d2024e89ba270986aa5d61524ebad36a124a2cc9b212405d6bf39881c1480c545fa0eb5478fb3bd3a1de7dab58e91103578fb0a91f69d82bcd8e236fb4247dcb499a12236a97dc144dc95d63ad032122a49753bcdfab9)
(br 79
(k 6 10 0xb326caf16665ae47da070911b519962bcc74dc4c2434349e4a3ee367e892a5b0d65bac9c99683a3631c89bdc519967dbac899470986889a1a8cc6e2a31c89bdc77c24eb9285cb2dfb3b)
(br 121
(k 6 9 0x3bc28dee63c4c5f8a32eddf092361df095d9ee9b166af24a5390d1069d5f9371530d65bac515528484daa60a2bceb31e4a1d6832329b32dfab9)
(k 7 11 0x2cc9b2bc59996b920626df70911b51996236c73dd371304dbec4dae441afd322fd4628c2457263a0d5a7e886a2d96eb19643e0e4663614665bdc5489d17ea94c9f6eb14650c261a404cb22686a331b8a889b1c89996f7226938bb77c2493bae4a2e45cb2dfb3b))))))
(br 49
(br 126
(k 5 6 0x8db0c24576ef2fc20f1b61893a0cbf75ae45c91b6184fc7dd6cb)
(br 146
(k 6 9 0x26c3cd362d56651889a8d96f70ad618b32b612bb09b22afb5088ab0c9b4247da455a2369b5cb1c4885ca142e4ad96a44b517e9da18b92fe4eeb)
(k 7 11 0x30cb5aaa1a8516a2c58e454e25850afb20277a8c2e60642577070ef0fb38c650118ea18a89b44caf1f677c24eb109248a2a74e23ed0942ae60a2a42e5624916a84ce4173453ad3a711663dceb425728586bcc26d76226b50a94562686b0dee145bcaa4b5152fb75b2c1d7554343adf705548eb18e75bec819d62a491aa886bad2ac3968899d6fb18e47b0e2a1de869231509b7d8bb77c1612ad)))
(br 79
(k 6 10 0xfb2eceb46d0713659ab475bf4899d6a30b975b2c6397675a36167092ec8d9730383886a36eb1135498e9b2cd5a3adfa2cc75afd4610651bad973b)
(br 97
(k 7 13 0x2b431d721c5f71b213071d6cb20e798eb65a722e50a5555b2d0f34ea1232d5232d6b0d0bf8d8bf2b463bbde63ad97150a14e9d6285762b4b911e48a858e5ac945f8a965972fd09c2e60e18e914055a46d0716acb86850ab51b1ee75b2e2a3ac56942bb1deb59286597e910cb4b93ab97e863ab4428f75496b0d0ad488c723d43150a15d9d65ac947799623c975cbf5e669)
(br 52
(k 7 11 0x26cbb2cc8f0b381977071d6fd0c775863c4d363ed7659ab4424b5839de49602a311546d7644cb97b9fa16b431f699aa48fbf5d6cb54c2ed364055e75886cc47b98e75c055231c9b24a4961aeb5085f91f251ee75cdc4652b4546cc748829e430549453bf572f3)
(k 7 14 0x236167032ee0e0c789a6cbb2cd5a7e89296a84c1d015187b8b57ea449b2e41cca3549faeb65ced531ee848f74d85493abf21acb758ad2cd5e1ee75cdc8cd151b31d224250518f253f572f31365d96647a0e3adfa17263a1aeb09175a6c7daecb35691b2363dd37133ad462e4868e65cbad9646c81977073f431d365d966ad1252d50983a02a3073489365c87320ca375b2e76a99e68d))))))))
(br 55
(br 172
(br 126
(k 7 12 0x1871b047a36914a861c6d5a2ec5dac4478952b636919289b244c38cb2c6598626c56996910918d95a65b0d4657c1c226622369b30d6226e4ebcc47b2cbb1125684ea8d2b1b48bbc1e6af3acc3388899889db2c32d7626cc356c6c5fbad630d083c6d8641596435d64344ac646592777c15e6b9)
(br 101
(k 7 10 0x2a446d4248bbc30e1b0f09b8d82b63e92c6c50c3612bb15150c3c92548c654621b435a88ac649da7218739388b59bc3552f717684925489314045ac34b9a88b9224a11e451a149121ab5a18a12e4428852589b5dc3552eb)
(br 121
(k 7 11 0x3ecef1ee75a123bd6b0d24e24632202f74d8c777c94465424650d54c544a8b3428ef5a8ef2fc38ab5521525aafc3be364dd8ead48849e124ec94951df1517e2eddeb5508853dd731d15e3bd6a2fcef4e838afcad5489bc250d16a8f1f677b1c26d7e77a75423bc4dce640d1e4eafc478ef3ec96a133763ab5222a463c857305)
(k 7 10 0x1013bc2ee1a44d8e31cf7a1ab440d6a1f6a16383ed86c72ed5a1d656922bf12775a070114b1773384bbd472502151ec7619d62a4b512548a8cad5f8215531d18e42a44bb18e494715dab5f60ad63a8c568a34daeddf1b20707))))
(br 181
(br 139
(k 6 9 0xaf18efb26c3f55eb32361ef2589a8c2b5225791b28d36bb1fa7dbac4362615aa93bcfd2270d8497217648a6c4e61aa923e86bf5d6cb)
(br 169
(k 6 12 0x404ef21e82a5a44c5dc3672ad24e44d8e137133ec5dbbe123ee0644d2775c94619363dceb5f93f7d8912ec9b77c6c84a07070bb849137b91375b2c3bc48986bf8d8bf819d647d96fd)
(k 7 11 0x1d65cb2c9b93a63972f341d1b21e2e5ee32cf32154516679996b5848cb17ea31965fbcdd70d2028d8fb15248c05e62334521275c3597150f740e862cc4897301938912ee321770977c947793709b58c35961ee46642f32cd72fd)))
(br 169
(k 7 11 0x619f72d0ad8085dc25df391423ed8e3ee123ee0617e912ec93c0449e02a375c944255a1461472575a4451ab57e26c2b612147094daeddf1b20707091039bbca926e36bb8490913951c4dee2270122ebb09b92a45d6cb206262bf2124d986ad8d88dbbd7675854ab42261275aec4263e3ae2e465250e7318da4596fd)
(br 139
(k 5 8 0x818ef8da0e2eceb7e89b2cc48aed5a46c48c4ceb5190944c2b6a354bad964b)
(br 121
(k 0 0 0x0)
(br 97
(k 6 10 0x43477c1672ad07da858e4255a3bd472515a24a912b57f1b2070721e50c9b464a97b848aa5d6cb21a4c55a5c865c3cbb1465dab56223ecb3bd22fd)
(br 61
(k 6 9 0x7ba6caf2e41dea38d8ad7da07090914055e5ac4c92848afe367e9434cd1365bac3be363ad1365a0e215091d689ad61a1d689b2c50c6e2a1ef13424b93ae4a46d033adfb9b)
(br 49
(k 7 10 0x11b41c75b2c4296a10758a16130d0bb424eb65c543de265c8bb849d72520675bf48d8eb65a0e3ad098688cb2e2a1ef131df093ae4a08965aec92a3277a45fa5d18e2032551892c255a2b4ef8da0e40ceb7e8fd3dcb91ef1323689c24a190151bad9777)
(k 6 10 0x16a3ed8e26c858da0e40ca59371346c5fbad463dc3ed530320a3be4b09568f71364cd5277c24a193328d52eb65851c6d0313384b2c4351f65badfa4b)))))))))
(br 46
(br 172
(br 126
(k 7 10 0x579870d18630e06758c3435e6bf12226d7626c237313096a91798b161bbc86a62424eb4489b30c2561aeb58826cbf2d52a8c9cc5aa3d22cb1d67990732c47e0a868cbaac5c79c94c223657bcceb53898c3c5493af324a77a0e8ca4586b9)
(br 146
(k 7 9 0x424af31c90a7408326e42f34eae44a8da16727428bf3bcb94e9270faef5aac45d89b638bb31cda3bd2b136639d6f30c377aed3a2fc84bbd6aa11137ba363cc59c0480afe4e236bb1f6c73ac6591580bdd360bf32d1661bdcc78c884a36bb1765195a4db1dde91)
(br 130
(k 7 10 0x404ef11e44d8ea1ab44acad0c38ca457e4ac912ec96ab5f71b41c5496a5d94322e84a6c95a4298aa5d6cb1764355e4853a484435d73154893b1c9b21a479194e8fb3bd8ec321aeb509190ad63c05220976194e7dc8572f3)
(k 7 11 0x839e6bf3bc3dd86849d6cb2b415a42bee3665a0eb915e618508ca42c6d8e2745c996857b879a7432e8aa90b13cd7265a15d60bb8da848584c3477901203133bc63ab65e464fb40426d19589424265f0d212ef7995543519133569368cbec146ad26d8e26d76ef8d91913b86a32a91deb515a50aec8690d54bad9715))))
(br 130
(br 61
(k 6 10 0x2744366218ec344ceb80aa43bc8693aa96188d93aa975936a10e6479254653a1f6ad63a4446d8e32d017590f7eae45792117656cc489c055213aeb26d4223c8ca7477b1d2231ceb405732f)
(k 7 12 0x9d0730f375c348f988c33ae02a91de8998622c83758612a49d4da84479194e8ad63a4457890bcd3a32c79a6d52b915e4e886cc46391f015489b1763ed8ec31f6658c777c2454bad421cc8f0bf92a7456b1d221368524479a744b93a48bf43f4f36193365aa5722bc9d14626c8f2259656a02a913675a844953a63a36911064d96665ae62e4b))
(br 169
(k 6 10 0x2b51b23256a36fb232cb186939d7010b9236c37b91b49dd70d1de1d7013be5e8d856c24eb65c54639d640c89bae8620675c064e8c889b1d0977c94619662457e1d698aec916589143d72fd)
(br 151
(br 61
(k 6 9 0xeb2bc31d0a9b2322ee1a43662568eb80aa475936a1232808ef7e9194062a274c792a443ed5e639013f480c95d6b9)
(br 43
(k 7 12 0x26caf16665ae47da070918f131f680bac8ca023dd098692b16b019288cb2e2a2e5fa2bc9b24298a02a910949536a10bf2ccad3be4a7ea447596665ae4a88fd988cb9089b5088ccb52545522434b980a648ca023dca2c261a3dd039288c936cb8a8b97eac7133b)
(k 7 11 0x3bc9b2bc8da067d9970919659ae432c9b8ac4c7d8b965bac8488f2751b31d222ecc74d95e32dd626ccb2cd7218e7ea6c90a6280aa475936a111e3bd3a8d98e9113665966b9232808c73dd0986859ae5fa5552b4064a2a2cb4062a992c7133b)))
(br 139
(br 37
(k 6 8 0x3dc5cc0c77c6d071035d8eb41966ad10346d7e809dea31762a49b2e5ee75b2c75865c9519488aad449148572fd)
(br 79
(k 6 9 0x10732c5ca2644e1232dd70d1de8d9971526240e4e136f7899d725212758cb3ad72fd20e31c89bdd09196eb868cb8a92718e9b464ef928cb16665ae5fb3b)
(k 7 12 0xa3206b32eccb26caf04c546ef8da0665c2459996b90659394dbde4b131f62a4fd65bac83851996f717665c2451bae1a32e2a49d191ee9b3be4a32c41ae5fb3b1662cc8dab57665936578fb32d7246ccb40e120a32729b7bc96261fa4c552cb759070a332dee848a375c348d997151ee93a323dd3677c94658835cbf67657)))
(k 7 10 0xbb4d9530716225522549ef1917263c0444cb930dee2149d28aa9758f332c4b59685516130d236405e623c5d9d70d65c5489891274e21225cc064e2744052123a44f78c8bb2268ca02f731ceb4d884b1ddf2523e8388dcc5de2bcc38c93113675986b18688da075543c86a4a8cbcd72fd))))))
(br 126
(k 7 12 0x2869161c6c2be065d91b61c1c83a3e23333478f73ae6e1765496a8916ab10c25aa4448b0e36cb2622369b30d6223c3096b1b48bbc226622bceb30ce229d2510b092d4c358c34658912764a3cceb32c65ccc4ec94c215ef33ad4e25ca924486a7586b9)
(br 146
(k 7 13 0x19721404b916ab113aa11d6638cb5aa44216722365c98e9117285276428a9c4418b54790d5988ea02b520248a8d7f2715e5d98e2e53a236bb137515665f996f72267db1d231911b5d8b12e4612145ca745c9438da45ee14b61bed1363a6c2c51e51848c257608784a845aa458eef)
(br 86
(k 6 9 0x42c75051632d21a45c80922c382bdc868869f70554a5aeb09ea860b090bb25693bae1a3ec99bcd8e0cb3be928ca443ad0ea114e7d9c63715)
(br 101
(k 6 8 0x43c26e36085286770d84aec4b94609cb0ce30d54bdc86905254911f66194e852d68623731284b90e22c49f42c3552eb)
(k 7 11 0x1012fcfb0a184bbcb918630ceb5f8491c5f67789122aef51858c34868a926df6b942c6c4660620684acc84a85770710523c5f9dea334890ad4a93185ac7515414f61630d4042460ab905cc16428ad849220286acc224a18498e2256aef9c8950a93292a21e75aa61b4513951522242b9207194353a3bcfb54c149994e7dc54e216298a0226e1ab30a98e8a982ae50af3))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 e7 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [103] [102, 106, 104, 100, 105, 107] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e7)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5
        · exact e6) h3 h15
