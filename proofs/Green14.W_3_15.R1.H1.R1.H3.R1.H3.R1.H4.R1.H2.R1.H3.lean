import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.R1.H3`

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

def rootR118 : Nat := 0x2000000000000000000000000400080000000000000000000000000
def rootB118 : Nat := 0x3ffa00000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val = 217 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val ∈ ([105, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 125
(br 123
(br 92
(br 99
(k 9 15 0xcaa1c4464af53b098c8d438885f4ed3a7109d29adc345294468a989079da3a3249486588ccc444f14c53f2317a1a34557d4c7895e88c74a699222bb91d27ce61159c992691de1cdfb1d9da3c889fa222734c8a1c44f5459031fa5f439111ea3d4d253123889ea7311a258ef2dc0d1ebb2464cc731192773156d9491a6696a3278860c46629f091889e31d328af247113d4569494b51915b3132853959a44785bc46663051191c74f24b5492bc8d96c56891c551e839cc6346a6c918af3d6a60875aa6464c1c3c65ab70995a90f32c44d20af2971145a64458c93fadc489e216b474de228f8e821e362467383a649585b819ea8f1ea45892a732b2dadd1ab32327e8995b89f2de2223c46c1d4308a92b291228ab453256ade06304f13448a96b311823060e475155ba6c4c5fa8aab44a61a8a8ad9c9294749dc560f0313e3c4d14c8d17e88ab448abc56f2d0b70f2ad4d8b53450d4c8ad19c8f2dd2a41c8f2da8ad0d3f113489b24a88a328f19a344cd4a89b48adc2053607345687114e53ec121a92a2a8e8a8a54819489f26cb70f3438888f0919cd4c8a923438cab5ea046ca6a28c9fa465a30723227e22103532365343091d0d3e4a51ac123a46911344f14a91d23522b757a0c3c66e546629c8f5418a93c5394d9313445293a4ac444faf5fa252bd04dd4652f506b4f9364386741c2d47934d0d0711569313d47e95311131328f27aa6d82c3)
(br 77
(br 149
(k 8 14 0x1428f246993544795a25ad16a9e43565a5151920e6ace447d45ea9117a46498d14989314663692c544c4d22ccd1499eb39478a122a9121e4e523190a124e662d89545523315b8953455a9d08aca5194e5254789356893285aaa911e122935b8954c84992a916a893122f52f448a668f12a5e8da998cb345e88ea9483c54a8ac725478952f44765abb4cbc441a1e0a9a8878a7e8b2306d468f24898c83508d523478a62a4a7c8287f2462ad1115414a53faa52609f82ce5eac1)
(k 9 15 0x2741fd42cd22aa92642362a8f12f43d3ab726e2226597bf454a221faa94f92f153291531111197bc61ebd0c12a6228c894c3d19446da44495414f512d1e622d52789d3c57a2b48795a6930c45b5498a7e2a4548aa8a96c4494c4c99c6424505949394a62a305394144e9532d1e6223f427ab63343226b7b384c5fb131fb191823068a0f29f2edfa46673111aa3a86ac8d7648d3f151fa6088d5b8f597c3e92d11822a31154897aec88a5e8dc75e24453904fd453912950ccdaaa9105284792353ec12768ebc6da2b49cadc24b51568d106d4ccf311285aaa916e4cbc48da5e15b511ab393f939368c53d61e28644446a4e3624d4397a7e8ac1278a93c57a4e41fe0f310fe9ba2651e1f2910f45cee2b0d1112f5fa3d582304a925afd6a8c125ad525afda7a7608b48c94fd09da464a244c17ec74d55b9114b4968fd8a9a48a91d48a84bd2629c8912ee5b4f0a91b4fd245aa8eced1e12d78c953108ea22919ca624765b4f8d85dbf430491a2a329c8c1246629f0f536a1e2bdfa2bcf548a341941368a79888cd2a454a4542245ead5a18879fa3f873182a14884f5da4c08fa4a2345222fd14588a4576464aec461f4319a5d86d3f457a451a50ace5f1722a456722b48d91b89aec2dc5e9431ba7a2691948c13f46a9fa8f122b722e86a3b2f11d96c6e624e44e952669232f12da68ad2469f1b05d9234f498915ebf632305151772d11d549152b5827f0ad4e8bb0f2ad60d149895245497a3647aa63a274a91e55a5dbf41ab31a588dcc62a5665a4c5199c85edb531a2a4622ef))
(br 55
(k 9 16 0x11949a74a1a364796e1e46d245964a42be3b197e9aa4553927450a62cd3f48d8af92bc4929aa7a85ba0d5e65a452a0cb57a3432d7657d0cc54642ed9620d5efd40c5c368a157845a4ca14e865a5caf13b4c96e4791d65a2de211b154ad830d08f5d9860a8a76a4c963a6aaac92982bb1aac3508bb22c14d8256c5d5e14d332770f1259da3af122e23d078ec643f9fa8791d2ed0f2b62a53d3b958ad25ad548ca526a90bb24423cc34e8fd5dcc65a252d51762ee528cc6d42334a911d4e99a48a6454922ad252d50bb9885f48bf5263f4911fa48c6c4566230e52c165bbc458fd24c7eabc2b526a9a98f532c9592b4cd22938c90724ccb78856aa49325d86bd12e23d761faaf4191b1df4520a32e2a8ca4498bf52623c8b20c4552d4e4fd8bb2cae15a2b5771516ef10a541926c1126a923298bf4d20bb7ecb4f517660922cb182274c1a2905489057ea4d1a2ec44d26a96a8ad1265e9ea9d21e49aa586d1)
(br 44
(br 152
(k 8 15 0x66c0c46e2a6abbc27c65a3440d2b4992b45adc8d90565bbd3a2dcef6084796f033bd9b3312a40cef15351e0659adc82ce441e4af10d145c9fa18cb77c553a0935693ad11068887550a7c828a18abbd8240c4e9428b2ac479115bacd9a7f02b62e50e072523a4f98715414d53f8acc0c8395a65c55053551a12a45c5cd115a52c652b64a82c0d6e1a31577a44978a14b6368390d6585455b1b12b436a3074688b22a9308b20d4249997170e2a4a7665c344997624ccb3f88aaba7145c0e861034b5331b3044ed1645526d51155fb2ddeb506513a5ac1e922229f4149dc55a245561166499114ec8ea4ec26522ad122265afddefd)
(k 9 16 0x549de24a4f1ea91b487ac3487923153c8246074f25686bd60a20696953356771522af568ce47e93f4e525272f5489150e2b524a1272b6aaa5422749122a24c8181ad448adc48bbc13f3296a9159832a45de5ebf4968935a9252d4d550aa6c208d36c544951a7aa44fd1253d522264ad8a8b32f5faaf16e56907126ad8a88d0b35b91ea192aa4499ea3f4ad226cb3d62e32c7ed24f5599072b55213224d5a22ce3070e2cb86ad6a215e910c38a939235ea9d14a8291a4b5aaa968ca49faba2a6a24dc9baa62a1771317641d3e5a30440e3acd0c55499b512524766f1513789a3b2d09cbd4ad97849aa5aa275863d492a5b134f8819df3b20e7a8f232cbc869df378ee34fe16e2de729d1a24f8c581b0455a3a5eb349da3a474ad4991d27d56a9998cd1664b5a27f1a28b966b7314929152fe92a9879154b5253d482a4a7a8f54f92d6ac5c18a6acb6c24e6da0cb5192c0c4e6dab0bbd2229e53ddf6d26e629aa8291d9689d1de9132d843565a9cb444aa0a3c97e43c9f25f1d32d25fb11053e5f494a84f9234d6285aa76a7cbd2b86865b165a25a95d3c1a4fe5491b3b8a85b91ab340c3290383a573b9288d9832b4352504cd463665a7292a3449961305112a32547aa492ade3af1))
(br 165
(br 101
(k 8 13 0x11d0b53f99224d77131762525dc756b2f09141817e32b54985aa4c7e922834a85a9fa286f548ca45f9eb1116a488fd2d42fa463b194589d10653d2a4693afd232177199788b22a8394ad44585f2bd0639a456717036c5492a3af1578f150c44c8731916b74e86d6091d4b5294c56a272929b498a2296a4a812a221c639ca552303031a46528b9294c62a10e631cc48acc21d22c3888b330e32ef061a448cb253abd0ad3255e126ad609192328322e8ca2a234ce44519454eb3912621d86ad2528ca2ac94e82365a979b47791744d1b4525a98bf57628b2911a6aa6313046d1446bd4d594c5c61c64499866ac5522d1)
(k 9 15 0xb717a444bd3885f3bd326a9cc2fd324ec8eafdaa5bc0c44497b18f51a311438458bf4fc44f52bce64449721c4faa66b89aec2b62e16b174a835522892b48a922715491146498a5abb1aa466da355228ace5a243d7a18246860b44bd5bd14234d5689529123254ad429ea9346728ebf4d62a4649494762e0e29d2a5a2fd095344fe45c87922bd3463245dfa9912b469020ff2b5488d68b049592b5e864abda211b2b0ea38c7552b72f9251764c92b6095a17687c45ab432764ae3b071314a59287929958444fd4ea563ab75fa4c88897c45de26297c452d688a925c915e81314bd3f1177ad444512273114a52d68aa5aa40c4453eef12e5c48ace526d16081ae225ea7c5e894a4aa9819de8708da3b032397e9356b0c6aa0e5258213a2b5075a8fe5ba4c5b9aaa10b78cbd52a2328124c4a9021fb49466a72f1134984aa4c9f8895e102ad304d57ad0c0beaf4aade2e2b43063a8d222c50669fd262b55f4323a1267188c1c578f1334a8a72914a8af25cdab78187aa1f2f0af8ac1c43e5e83a34455033d5114e903444f56095f4309d4c9112bd5b19119277154988ca2e9d9686093b4313b2f88bf425296d4d2f57adda2830f1a499a4653a5256a475521068eaca254892069293122232812256a27d1d4bccb112f43467220a9da484e99448952b58897a717e836bc4889ea910e643a34ef12688bf448a72978f146abc8d8ca419de20dfa1ead146a743bcce0cf117e92b8388b24e364c47e9df111514c52a3d50217d4f3bc81a4c665eb54c8444c6499fc8b1133a8fa1951623b4f44cfe9d12621c9350aa56eb3))
(br 176
(br 22
(k 9 17 0x4e475324bb4cc4ec74544fe77857ab6327ea7c41877b2d6a7e85ba74feb31fa788a166898a3a892856a22e8c9decb2dd3a8b1424b8c911347526754e88bcec4e9d5391e26696b2b232c919a7e8a15ac75163343f9fa9d08928499418eab55987aa7450ad4c13c53f490f515e287157a8f13f6768b8b8fd0bb3365e33515a3a564bcfd9fc644762a669771122a92a5a8ebc5661432908b46d4265c648e922245771177892bc45d850d463a4b5231128677848a2c835bca6066d0da2328298b2d4552245c77aedfa24cc319498c158225c77aed031867eca4779fb3115a32465d1cc24b92d4fd762b657192524ae3244477c0e63155a87ecc4692232f66a04455222bcc122a6aa456e4e52d0da19523157793135498c55fad10ad5789f3253a66830d2f1549522bd0d52d6524bd3f127334ad398c9374ac6197e23cad5aca41c52661957398a8c32ac9d9ab2b036ad51e6aaee5a1e31525a50b543f8977eb146a95a47ad63aa9)
(k 9 15 0x630d15d9866b152579192a4fd5d9f4244b5618b5599562bc4c52589aec5ab0cd6810bd344d62f45da7ca618a6b16e5b818913f45b618cb196530ef5d9865b1866340a5c244e213ab759899a74b527291779110b648c55a21929d16e915e91d4ccb5548b316e4e4bb7eb44668b748af4fa1174ad6b1911127ea7c656aef0e2fd2229495aa7aa50293206102b52749131903206548814b98d560e29d102b52a46897a4096d262a465ad45a96d6640c38a4c3e8eab31fad11de3be06599b45a94255926a905b5985b49a05768f1133189f13e649b4810e2a98188118c31bbc89913358a631b459613b4915e9f15a6092b5a92b66a046093a78b44889294469e898754dc718eaa52613a48902ef0ad1d53a3c522d120627c912b622a9618b52a495a745096a7527c57b241d4c52d55216da291599fc7e84f5a95e1aafd5d89d3047f25caf4f87f18a8109fa198a2849125d6e6d8187ed245bbd497a8e1b4fd246a623e7f191328396f2b5989d2ec3c62e8884cbc44e95f438a9fc57982b722e988972ee222765a4c62afd68a0c1945b47622223455e9ea4651d13e8ec46661f46497e71498b71f45a9c60627ea296b2b5988cccc7ad0d064cd3911132e8e5a4fd25eb5a4c744ce2278d14ae8b533503312569993313b0332906263693f533a984cd424ccfd329c527772f86495248adc688655ba3299579251e3171035ac447e9e219278ade061fa6533440e22b577c76768b))
(k 8 15 0x43d1511b45e5a20e4a4bd258ebc4244d112641bc43d516499862d448b34a959d465e5355d46e564bd3f4ac3450619c8b1e25b46d6661d1c78c765a2ac7aa3a8b1e23c5a28329223e7e8ea4e671927e52420d1d43e935d0c39fa2e12a50922cd2a56624a9181d465e50d0f1061a56621d87474765a40c279e268836add1d81a0c2d4cd7aa3a8b0b52a6a287a3a9399c444548aa74256832569330d024586159ad6324549127468b056e274c1245de186ef17648accbd7e8c32cc8b13350e26122bb4ae9e8ea4d5329068a74cd20a8aa444091b5989332caab58c89d33441a44d1122b309d206cd999228b5b89690330c938aa44889826a91565840a651d8dad5de22ca4a045dacc24e2a6ab45fb31)))))))
(br 104
(br 97
(k 9 15 0x48483c8c1ed5e4f531819971b242354fd0cf1141e462f49bc46361532d0d5968a93566b134dc44515609192a5fb2325a4de231bb8a7c529aa65888a254920e28622658d532d23291967ec653a2958e2229f06588a52a56088aa5b1122a8c9d48195996a455347111222fd10646a14f508ccbd061fd1acb4e85b50a20daa2351965a7426d0a6ab1c2cb054a1069d18a910957e89162a1497b043d48c9d53a1d52a5291b2871948b2d5e2072f23296a068899c8d9aa912222425f1c6364444294b1b6391126f1b6ad65533908520691949213c83cce58a4844e636918c83cc6d354bd397e8cb485112223bc8abf4a240d113cce4288ca13ca2bbd43291963e915488a132e63194e93148428b3746e2290d64454f3390fe469de1dc97a22ef4dca5824644644d92a69419373cc450363929129779f4286228c888cdd2f2231b90db491222445aa63d649aa524a53a6ac4d52ad22248494b04a2a431112d4ebf425a9b234a994b56260d54a9dc73088b553e6b0ee63a6c5693a30542830d53f53e4b89d28506679191912a419432d0ee63ca4234fd98871a289d244c741c8e0e4340f29da2c45190a2a86228cd1c356622b68a28a9d356da4652339978a92b4a11dc5489326d3a5097c4f8fd234a93b9371320627c9b5e9c43f5213b8c726c499365f25a7ea4277a7a62958daec3f4d59689697b5923646e329cab44652dac9eb07292fd3566a159a1c852d08326cc5a292126ca9accde220b5cd66f0725ad51528cc46524f494db488cdc0a132a15763f4714e89d2849f26d8349137428ad3f457a1494b04ca13f37142836ad643150a223494e89b60bd65f0f)
(br 122
(k 8 13 0xa1a14a1a45069b14ab30a1057a1a648f4d8911c48d8399625a2855394953909b44c89b44d1a44ea6852724550745ca9c4e52915b896a6494a72916aaec3162221b2f22b533144d98b1142897a6d32081a9a45964e52d0913dca44e61b2f5babc2ec96a2b4928a8a977298391508d59d1c46aed962622268d1232d94aedaa0b2448bb3ca6e2232c41e6a4d90743d1abb0cb46ace729d09c906a514390a2e97abcfe4e4a18f64e65eaf628479aa931329c92f4ad1e4c5aa63a0d6e4cd2f11745507310419423ca7e8697c842ecf34924625eaf3cce536c1)
(br 137
(k 8 14 0x26c4daf41ec8724d96ad1362a62451b2926aa3c663623246a45962b50f7eacc87893569154844996f294884f9295ba0c93528811ec48529879224a55a8d1029f1494453ed54db041931b59852acc9b4e860a6daaa90a9889fa28b11608a29e4a926b19115516a7291218894d998a9c6d199a881d4e537f5688309ad4e36b38788aa0c94adc2a5271b252274918cb2c909524d62afd64abc4a56e048994d246ca411b45948236530390ab498a422bc911a48d94b06861a49a8fa24d2353235964b44f8d32109b4fd16220654fa64c925a24663530fa9094512353968a4a7c3aa36629d7e9150914d5268d26aa3a7c3b95f9a825ca60a74549ca4fa10a3297c774d46b48d4e364544cbf47ea5a274a994a1c4468a8a9317e9432de5a9b02368b0316f2d94a45aabb)
(k 9 17 0xc106aa0d82096cad0a83638f1276c70838bb5522b711a17d3ab32224ed8e22a82b041a479a18793a96e9db1d060f29db1d2aad1aaa3888d8c31cd5a4d0e2e254d523e462849d214d53bc958d88ca436515d7ec447ea434997aec25e8ba06835b8cb0994463265acd3a26c17d6e4e4ad46acd8e50c8187f88bbc88a06b724c8887f50a6c2444ba0ddecb6082736d41adc4d9de32d7e9d31c234e6659212222de42990f1979aa354b3390b7a992b43e5e1ddab2941895a6c8d49b044ad26a99da948a8c13f431d06b732e4221f29083568329223da0d6e65c842f92a498244c97889163adcfd4199715a989340c4e9e286a0c40e423161ac908545840a1ac50ca4ea1462bc5070f9783b98e415114fa6c236992b5364458a195fab31239c899304ad3c5399b9151827ea7c7e96ebb18a5d8c74d8e63f5670fa49342659203d93e50a16363c65e99305362449f324889ecc16287908ba5a732ce1e5dd24c922e314f245d93397e821b2f45d1b64a4d6e5f18a838c97e93748c3253e565214a4d3431fb072b294a72435932f56890d0c83923486869f1e24e61b2f6084858288b1c8abf44b52f88b14f64842165e22e526525e8bbc45682f9ec569a522c75ba0c1e53a252a12655a40d0d46d156481175381c6d15488831162b4f6194f141c0d6e4551b2a7177eb2e8aaf))))
(br 100
(k 9 15 0x5ba56628cacc54b14818bb2cc98a9f038da0e60a84316422d5de2acc581862c848ccd56620633a2eb52ed2acb0cb5b8ef40c9f568932cc86a4281b2d6a2cd5221a4852acb5d82de627ea74a90bd2a50a98b04fa5144a91b50c84c52365096616a5da54b365cc422b1b3f57a52c59c549a840a4ea6bb65c6523131fa2661a244fd1358dc4e3245c7eacc2d432a456719060943909e26507f515e27d4c87891d2c9dc7d4ec3596214c122a60a34b716e428ab60aa48d88d2a5821668527a8d6587b20ca95bc844d62b195093921a485673715227c8123640aa4d6464a9242fd59c4c2065216e2749f7ed864216a9aa2b29869138ca0c3061a43519408b510aa159b2d5a2a4913f4409032cc8148ce49ba2627c917e9131434fa0d5a0ca8322d6e20640d0aa111340d029165c84658cb86bc58aaf08e9e3494a9422dc44c9311655c0d6ebf08dc0d2ab30b38d8ab40c9a9153face0e60a86621565eafc3891b5e95eb30b38384acad353be36a18cb342055e4758e4c44285f83a846588ca055a0819b6534350abc0e35115983a873156b1e2a262b732c9893183997150cb19703578b763ce522115a1a042870345d969104695f176595b5108104395f2f40d455a5448bd2c4a48fa8cbd3365c64838b324c86a2a8756850e2b0d2870322a215231765cc56a22b0712f8c88bace62b7668a117639a7c8b98e15b154e61a7f2dd82f5)
(br 96
(br 77
(k 9 16 0x11141897c955ead106a4a26c50ad979aaf51764955a1eb0f2ecc621e8d3549ca1f2f8b93b3d656474c310f3dc4c87a66a11057a898a3aa1a49644b8e62855e49513569a4399264bc349ab43418d5899e44988da150f89842a9506993bc349ca6224b134c6224952f4c5ea10545543311059cbd65607f2eed2a11373fa66f523af1262a88892668a1e49999c448ea22257051336aa86797ace61a4e49956410745a19455666e928852ee2711065a2ad62b3373da5e2045d9943285f3c9ce86f59088e899c352598a143c64a8a91330c88c74486b28890d4ccc50a2665b1fdaaa11211e50af524634911485ea2848d8e92189b16929f129899433f489a3b514564a47492a1f3b95887cec4e8e24e66e28e99d464b1d1153554288c4e1a454852228e88f1869d9284ec3e2a6aa8489a3ac5a4842d253b23a49676ad226237130f2738eb146193e46c8db163a5251d4ea8642a924a868bb27c5d93ea1a4889986654141224561e7b8994961a8652227592a44c87325d12f50f627d121ea5748a86422951578af48e93b9898611b3b388fd27729143869e50611d9d97b292a64a26641a251748c88a4a10639a36433b1259d93b9088920e221ecb748e931d62852cc452c8487a564e902b4841adcd349266245064ae0b391312872132a244e65620f4913b86a93398e89dce45694b43909e5eac705097aad2ee261ed2f619154ee72227494ee4214a27e8a929476ac4ca3a969187b9b92529290a8aa197b0e2249497aec89adc90a264e61b3b27227cca354b7448b72443caecfb1109f2ee4a2dc7b88a5e8da8662ef)
(k 9 16 0x1295ea4c485869f242242c3a48c394aec41852c4c41abd3e7f1762650a2bc9109942c8444e7aa8ab2106af336926d8193148461d253e8d0f54991e2450644d7ab722a5d8496262664866e858eaad5e6692949486a7a435159490d4fe4b0f0bb27d0a348abac9374be3b2161aa441886d3c9f1dc592ac28697c8506bb98890a621de52bb89831aed9a24298a7c20e5220e5ebb61bbc559033bca95d8a93bd1123b032848694240d0750e62bb21a935292515311176819df316692121a7f2ddeabf18e40873204bd4989cbd49cb0d3e2ac9330c61a0457911287214e5ea09e8ac85869f04fbd4af4191127c7a88388d0d86c73f892ce5210c3948c337c342bc55b0e729f15e2bc92a270394841abc86a06c39ca0420e06579392730361b1d1a159446429f186c722661af5fa20c92891908294eeab20e53132069ca521599295c869422264a8388b0dde090a1b3749abc43cc79c838a4e5244d5926f1d9089086b63a3490a864ac354ab42451a495fa2ecad14a10a8323a59126ad3f8ad083579bd1a7786852a3c98a1a2b4579be4244d31409494e4da8d8185d923293f57a44439c844882c8ee835dcc42b62a4451539b0ddecb0cd9287b3547aa7c8188963c76220a1234898e9134fabc3c93246a96424ec3bc0c2260a40cc73cbd454b3443d524491a09a771ad3eaf9c8f544c8e89d9ce4221b039ca944e54aab22e4753981abd96334a54341deab13e8131c9f94b0d4c90d45c9122e5161af5448af16e475569928489834ad5ea9fa4c442ac82a7dea45c368d52cc0c9d9ea4ee570d528c74343c94a48c5d5f390b72ac9f7a9034e43ba654a2844098e7925e2269f24686890f33957c8506c5))
(br 120
(k 9 14 0x8ea6303232af18698c1c5491d8cc448c87113f0761afc40d6e2065f8da222dc8da0e5b94b8ec654a10685264b7578436322451d54c448c9530761a842cd03245862cc284899ec0d0d8eb2c578bf12221ea92449a894aee8a7183a8446522cb61af44752a4954a2d503618b52dcc3658a516e24cb726d531d09123a632360624a9143d1d54b0d42d523a888952f63214a890938b85bc74bb81a664a272526229509ac3d2a26b079c923251358391d5ba2420e9e8e9252544aaf51148c656646d1722e81935256366ac741c6062ec7f26e93112562ce1e23d762fcaf2cd122bc4daed332512541d1117643a652a41d660e2b51769520e26d33355ec6542cd033ce58e5b911495aa4951112f3da0e9f29220d6f0f1963d8f232c889ed1240d1148ce44187b05bc5d0620e06919c8b787ced5e2b29f0a113e89889aa65a5c2252e43d035093eb511132d661c4cb5e84be2290b2d2581a444b6369289bc449bc6d214f8d50719ec452548a1ea9619170b348c6c4e60e40d6f250c72cd6f19272508b70f6b348c459ac5)
(br 84
(k 9 13 0x915647117a62bf48d9fa6391b4892f252978919ac6c489ccc7acab431e561672f30c9317ebd388c553cbd4889d2ad0f24a48a3d42cd09d4a55a274ab23e4a2445698a817e85d95b293bc408bd488b52448f50cd6371312a2d56624ce2314af4888f12a6288f5ac1c2ac8f66c95431d10f8990d8e8a13f58630ca15e92f49457835a05224dc4d1d1434fd2f18e39cdc8da5e9bd3c0ef358dc4d7ac35692f24a7e8a9c3e371321e9c91b7e8732055ac304cc365e276a4aacc77e8791539e93da7c0ca7cb455a86371d62c84879aa142bb16a63ada3eab4568d550881c6c96b558a9117e508a15a95a2731b0714b9cc9fa6eab628ad25ac50ef48a85ab596187b354314f6619aa910d550828536813543e936ab62a7c6289130d6a4ccb56aab41a4a52456a6aaee260ab31cf6c51862ad8b3924a8c8c7628ab2068f0b59eb554291232929254dc5992561aacc7a4c3d9a29263a54479034aa844bd864f52a1e55a50b54509195252a11eb324c63b0d5a25ec386ad43d87327b033be360f6c312e738684da5daa63851242a12663393d51e364f14f999499b88198cfd44e8e44e767b55b163b11)
(k 9 16 0x242f50ad579eb2f13626e264649b7aa7c292fd16639a944dd6641a463ac52324bc832ee1a2b55e25441967472ec2468e7b0a4a1b5118a91a3a7e262cc2ed2a459666913f52e327b21e12f2156cbc5da326290a9f7a8569ea2458b2118b030c54f522ef113578b352c344492a5698ac78ead44757e157030835a91d55b1d8acd1214a5ea1229b6184896e4dbd477936c34e8b740c2456e5f94524586ef6a830c8ec4e428511b9088b1ee06916289ea4420d76a51295dbd44fb0c2b48327dea27c8b20d4a20d5e25442c85222bc4be52f5a89fc3d43d906914a97ab713e44d5e484215070d7a9221224fc0d86c5106569614c5222248113e8e9770d529614343c91331085339774961bbd6a2f48d91ebb11d818ab599fc3d8592ed7a43cd58ba6c0598eaae06c5669254849091b3c91b23d2313122c310f2ec91898b77aa742b642c52968a8b343515a3859c6cb79589353d7652cbb0bb4a94b2ed674f11e86a94af8e8832dc2dd064b9294350e57841adcbf2f15d43a2e4c52f2bb3386c45ea2b454d6ebb1535d8b3a3a3acb1314b477c744b9768fb091794c449692277a4212e5da466b1b898bd43507097d2d668692f77ab428eb3898ad4754b25e5ecb15a65c6d86b517a8391141d560999aaf52b176ef8d849a54ef2fc4951b77aec2a2b0a6d2224d76bd47b3632a1)))))))
(br 99
(br 102
(br 92
(k 9 15 0x81cc45e95f192060f69b57bc47a9195e9e281a3c16a468b6b38f88089164a6d7a25b014c60626c5794d034cc6c579157a83497a710835ea46324740c959abd038dcd52d7c89b11632536bd14e4785da74e22ed33039882f4af9ac645393226e9d9ed5f2515e4d8bb4ccb4266065ecc5e30722e8ea2a476664e4c64550f10f5eccc50e2a9c8919692d262bd8d89108aa4a9164af666634d88a89196af48f8f1969155ea06991014aabd063c478cb481cc48a86996d344ee07252064065a40e631b11a2763e3c4d243deb3959adc8f95e276718c91f22e20c678fcd426446a9e062549914e8d276879ed5f2524620e77190678f89aa2432a34992555e194b0a26071d789390bda98f7254760213641d4d1d04dd4d06bd08d539330398bf48784fe02af8d83dcc62a8ebcc26d021073f4c8f514e4ca72830cb01132bb1151964622a8b20e66f316eb18b320e9e314b72a50f2b079a2c83998a9106b7968599e68b18a5ba0e57773484da3c106951169d3483ca6c833aadc399154ad1612abb3f506998e87896a8f13a194f548adc2d5763c52d464c541a65f2116531367ea1e41d0fa19cc9c8e61d4915a891194269e5373340c27e4665aa3a549d3284593f4acce9518a8ca456ab3062cae069988f1e4fd9b84eccd038384da32793f61e314fd267199fa0c0f32b41d5229e32cfcf1629317ebccf711)
(br 98
(k 8 13 0x7b8d9fb2110e8e8ab2449b25cf64fc968835acac1fab729d066914e20d563cc835a9ec53956465fa2ac8b52c7533111661ee227988dc442ccd28eaa72d40d6e4fd0312a4b9364dcf6fd3cd53010d2244f62245995e5586752d4c691edfa0ceb32acaf2327904e52a6759a2422d2d59a460e26641c649ca1e4650f3fd06890f24451627244ace5a915b911222af21e88a95e6f10a9888a929c9b838242834da256e4840e6a79fc444193b53c0d32f9)
(k 9 17 0x9890390b2464c643548952953011927c8a9354fd2dc47cbda9a471b8c88fbf42f6471b8085ba24838d5558835ba44122b78ab25ea9b08d17a889c5e2649074d891122404c95e9ea8b03cb2498a86f9838b1c3d1b3d9aa9b318485922bde2991224653254c448ca1e78b54549192642be3a897883a8d25e8f6892a60226478a4280a2592fd10f889f224531649194953178c1ce6098c1df291091389fac908f9dc39c1e620e6f10e6c992a66060d57883d97afd80a243e60e888f16aa441ea91263033c60e079154f6892328d7eb24246f183a2248503444f19285e954d58ca6506237314846ac042331b7ca0626d1988a4423311488d544bc41fa718ca42079464f695888fd80aa586a7096a6e7212b118c8fd4b496c6496a5425ab7464fd4aa0c237196a9214dc57ce531475fab544812b83d464a6aa227e8d21cc7e99c579fe7295125406721a51f4b49292d328694ac46329120e799aa25b0712af309533b566a10190867a4a9492a6222e7296a556e11d33a9440ca2950819291d80abdfa4ec1a6768b13b47dab3f12b2d2be32897887aa74406363548d9ab3120e9cbd53a892623d6724648fa3298bd62223e81cc4f583903444854049ac6636917c9111e62bcf616e79a251a25623250fd46d0f389254e4fd909220f68da5623190f357a5a26c95558873ccfd12b115ac055220e2767b7ea9c4295e495ea276fd23c459c54e8d24a24a671371b8f91b4960641cf313f87a07257aa44388718c88da3e02a922a4552124287877cee072523e7a8853d517395b89ca62671e281d460e21e853d5e621c6723c53e63038da5592b3)))
(br 144
(br 104
(k 9 14 0x2145dbf4c11054690a20a8ba0d2ab70958fab440d5a609175b92d79943166b70b346bce76a5166304ada1834a0d6e13b0f3245b98a9126e41ab4f643ca1a469f18a831321929b04f64acd0b1b079628c54d87531506c1080a260641adc3299210b011e5361e44eb2506ada2abc609e6152f39d8ad304286838b8515073b77ade06304254f2b7143568c5608950d2792cd6f3b1523156e608957ecb44a895968953cc45363bc4b5035b9e6955291146c14cf22449d2b50627283264ad4ad0c8d83ca6c5b98256a0e871707ed4ca6444990c53cb046487932506ada1845a544895a3f5114e52a835b84aaa445c8cb38dcdd5f1d0ef3da3e232835792b1673b4cc29499a54ee122832cd0a12a8357ce56e2b4a4c041dd56578511e452a353739608a994f54c8d59c7e3621a85295451661ed521dd4a294a934d9459873099a7e773a90a4a9a55230445acd4b4979bfc3d8af2ac1ed5e9d296866280d2834aa1487a2e45e5223672915b889244272a19e4f69b01ce86c544844a6d3aab1124e522b7136a560838a74b70f646acc59a95e6f516626d4a5b537548bb4a945286f5254254a5a195277a162247c8d272852628ea749f90127e3e957e89d1eab313a3a949429494aaa43592aa5798225ea9d11b8fa068d2bc224ea26d0a1e67746aa423536a56091b2870f4dc255064dd0f3cc4429f2b77c0c488551dec146d1a404a90ea8787543cf61d637593cc7d5ac3)
(br 98
(k 9 14 0x206c115a5b90360d4c0d70360a345b8b787823506b7488569ed521ec81d4c818919ca35821033dab5f21e4f91f23c9530113e7c84fa24a9244f71110620d1248adcad0f2548891e48b93d06444a9c7ce646e46c1a2abc26ca5788f94c8631ed221cc95a929692d48e029b6084c922830e63c49141d4c7882a9ed5223522b325656cce4a10196a6691a6c428a2a7e7b54ace36ff15e25a81c6d2225a81d0c81a5afd16681c6c7e92252c453250c4dcf65aa5b1113b4b5360f73757bf41fe774c889579664dd4f1e44dd4f3d8794ccb5371b5483ca9444abc2349ba255e11b50cee792354aab11a20743445228326e9da9246ca221489968895251a524fd46ca4a5a1ec8d57d0cf29b60c745a8f226e865b85aa0622102f913f41a2533122224915aa0a1ec673cce45792d25a831947cad53e1e54a194f90ca8923a87a2e794dd0d82f5)
(br 86
(k 9 14 0xaf474a988da4586236c38183d986912655e09ad4dfe23282a0d86915ec043d4f211941c94928bb26e86f5488988731a4558fbfc26566af16ea1841d0d02f51064f8ef44b0c818af8c88dc7ca1c0e024449b8b72ec8741d0dea915abe49d8b30878dc7cbd7f95e2361ad5e911e481814c5b4393f1b8fad586a90ef2f42156687106599a5fe50c9d1e43c9314e84050b318dc7c06348e62858daf5362770f3fc1ecb6ab28d5151d4cacc0836d5151d4e8fd28b434f84146a0c868a19cd4e1fb610a7434193750e020a21cc820f655acced4592a6d5ec90ef7f9ea4fd5e286f51434f89f7e84a6c29146abd0623e88a069108d3ca9426e73a1bd5562233713743deb4327efd0f2a907b8fa06ef24a9b87b0ef1b8fa068d6188fa6e730f2c301a506408f3538793124b3923a579391e5eb37b18a91e666531531061e5874b8f8c3958f52bd1d1eb5311a3cb0e6e2c6779ce764a5511e4ef999ec564a99982a6a33753e462347961c6c496229d9690a6797ad0d36c1)
(k 8 16 0x1e6ff1e6c30f347dfec916e10b6346cbb2a42546921666b764861c950d0c352c044195350c9c91222e87d0df36b5584768643ea6635b80a64fb1dac31add3a065a1a257a4e48e9114fa2e14e1f433c882ce5430a6a19e54af560a6c3d622202af7e8ff2bcf579854b0c112a9619eb113f42bd1b4da641e5e24c844b0d52f35e88da6c8ebf41a57a13b8cbfd5ef36490515238a563fca53289d9ec2a5871b1928e91d87d0d370d10a528e2244a510348b0e5622caf3fcca29441a46a1a15370115e2866549450cca1ecf2854d8989e586890793dbd582a711d2be022bc4052d7fa1d3247454c34f58891d4c49cc6461c05fa1530d15f010af29677193d5e62645ba368512a7ea371d10a8fa7622d6e1a434cede621636ff16b46901464858d91d7e93b2328d79abd92b3))))
(br 130
(k 9 15 0xad40415a9b609222029ba6c488f6b354b444dd5e8f85ec1c245671f9491f2be0243445d236d09b3aaa486ade222a42a4c1299111232d2f4c69b27244552b3a7ae4608aaac2af5c8568f362b045797a9692d60ae6524e44a9514e9514e522c92ba9aa72a8aa6322531f6892d28a578c5969ec9c8c5969a602ff0ad4445e95b015490d40494a724e438a034554ab58207946496a8aa980c7cbd26e9f89cc64a9a7c45722331f14554c44a8cb5a2c30a8ab4ff8c88c95aff20e79cc5922a494bfcc34c582324a922331099c7caf3d854c1cad304d2ff1112154a568856084ac1d1154b0da217a57c645e8ad5791b11b4fd22bd15a9c9e6af8cd848d8af83b444b445af60e22de73127298a3e2353957b04256f37795214ac12a53e244a92da59adcef3d8912a432bbd87115cc54106ad16ef5649254e5311dea38c318a779ee9f115c8a2a8f1b0a95c92b61c45a24c4f5047ce5dec360c0c6498213ea968847d5a9b23e91b4662254ad09fcc55ac1034a54a99688fab662d16191f23f3f14994846c5c30d3f1f6882929f32a9420d55524ca9d0839bab623452529c8968bd30ca48ace6c21071f6089b9638fa5b496885990679cdc3ccf620d87294b53988d3c20cf3888bd838bd4b64681861a7c54e964967e53cad8185bd2c56c0ec6838fcc572fd)
(br 74
(br 172
(k 9 16 0x46d86912a68e85eab5862b48da2aaf15a5bbd6324745eb0c3ccc343967194892d0c25e92546e3e2371f59c5492a36244b559c0c9d8832ccc38f97a2cc890c30781bf662b90839cd038a88dad45688b9ca363d49b42c566246c46e3e5ec545c859ade630348b245295e3f4b58e8790e6798732d5671d25a4b8f2435195256ac3548578f528a5b15139aa9554c54f9686d8cbf430cd2454fd3d846d0f15236fdaa8fd8c841adc20d367b11ec396a5c3bc8e8f6b72462a4c52d4ddfa6515154937968399061ede7377e9e4b2a3a0ce569e669439193f44791579a0d3e46c20e1e8dab48f61823a371910e59aa479a06c52369f91959e1e30cb38fa6efd3dad573110799871b40cf24449596f031722be3a2a27f465871b5a91f46c9bc7440c9b8d8b58ea244e5310e64bcde2220cb3236c38f88919606137329cc971857ab97ec0415ec38ca3a88a0623246622c38d9110798895ec3474f52225791161c6c54848aac54b0e363d4c33c8c357c0e721ea61b5461c1d110c354bcca690f475aa534f58388788c0c2ee067988cd353761c6e5a46c58e2296c748f8730ca3cbcc838892d81ae49d8418e7378eabc4b61e28ea7cb636184794b454cd41c4f3398fb0dfad10b73cd8a3cda244479c65aa3ccc5106d1578d5272839fa6aa6e624551922f391156492d07b8195f352328aa5a98ced670722a8cbcc8c8b38b8134f6b38fbf427c3cd03a79ee568f92d9b8419a48fa567b59c457223e8195ed11110835babd722bda337206c908fae5fa26e1ee56b9888a96aace3af1)
(br 165
(k 9 15 0xb330c61a447e8fd10620d36b72b45bbd6a240cc33cc3d5033da3ab748857a36b5276fd11b5a9fa2dd0710659abca196ef530d4422a8330d5a2cd6e21ef579a46324b42b4b78f8ad3cd7b1523a9d8832ccc38f8f330d7afd1fa20d6e5688eace0f0398ae47a8f58a8f523a2ddeb391e68aa3719489033fc81c742dd662de0650d07166b78abd6a216e2d567030f526e4aa195140cb35b9032760e40e362f4f579c5662c92622ce3a1e659c745256ac3548b50cb152863dbf5031178a8914765a7e8b2a3a99232628677e889549ed6ab315d8e8b78183da6cb78a94f27c34c75fa83054d763a2a63620cef2a62a4c51d7ebcc7e83f8f29b1ac8a9fa83568ef262fd1065a937431193bd2241cb479a3aa93db0d73111aa4c51d8187788eaa4f63bcc52d516f323ab30ad355222327b5a83c9ec474f6b554b0e3612d4d4ca5e9113d986b926e8d8b930e3f311868b8b19ee3e20cf39b91f59c75fb012222bcff3d51d9c91106545c1e2a0f71d12d34a22b97ea0641c2ddfe2763a7ace43d51d4b56f0317283911232af56896dd48b0d2445398eabd6f150b78e92d2a73b40d72fd418b94b43d44ec76730f04de3b115cbf5e62871510fa1879274ad23aa93dc4420e1ed50569ee3efd12987bcc2f8af2a4ee0eea93d9314b43cc45371b61b441731114a8e89b5cbf453b542e49b9d8bb988bb325ff073984d9feb708eb456eaf04dc44f61a47eaf5321fa9c879889a4bd25a9ca4a88a3aaf5bae5060f7110b95b8b93260e6acec929fa4ee0e6acc46a8fd444d53d89cb2419622b95bc75662f48c9ab3b2bc579199d895d3e22b90b98a8bd4b45c94e5ea2caf8cbfc444af5c92d68c75e6f1)
(k 9 15 0x79993292a248c6494a5ad1139569ab01444798599e739649a20619e6729b12e9cc6622f519215b19489073cc8f9ea57ce5a22a3332ba9689b9c87b54d0e231d0ad3d43d90707a884a5ea2de3b5164850e5a30c37aac6b122831225493a7b9cc7425b0720f398eca5a2808a516653cf6b930c5c9861063dae43db453a20c958b99d9ed671d88c0c54c839e7192a7390991eaad16681ade53515c8116f59c93b3d6329117a819037ad45922a4459e61365bd552d419555247796e4916e91544ca1eca93bd6ab98881724da2e2222d5e7f9072ddea5307f8e83d9931d1294e56ef555c0c578ad41c9695eb79d8a4add3915f074463a7fa0da31508c919919438ed457230c9b91926f4954c7440e9e51d2350cb1a073b4de3ab98881ecc38fae41532d8fa6f1d8092347c26c81a0e468fae423288a0d733b2a21e4af9c861d2539b1877186af4e84550679d25399bc75a2fd12d4e5358391f26b237e8af7985b90e830ce3face220b983ce42e62a4ce32f31037e8832ce0f531395b9fa4e563838b3272b92bde68d1e6d59d88fadc20cb92ce722ce5b071062dc34c648c8d1a4a3516f309da2e320d2b396b55fe2e5110675c89b2bd0368bf44b54315654c0da219d66d511f4ecd14193923e88ae66617641b46064e5372073b59adc5ca7622cb357bce3af1)))
(br 67
(br 172
(k 9 15 0x324bd2a4262f14c9521530d1861228957c643e5224cc04f55a88da1487a2a799fa40636af3d592b32029882d5f29111f8ca22a96187ca44232f95a9531108c8bd9aa458701878236c37ca4457a22a908598b262a13530e3e5ec042f53254c45faad202445017e88cb54888fd4463eaf78b1414ad58c82bd660f2ad61c7dfa4445b9fb1f81856a34d52224b53b7eabc2354af52226a91f56b0e1ed10466a280ad4a9568912a56e465e6244b50ad5aaa62223f250f2548a93bd6b11819193cc1367516e653165a3149f0a95a98a7b30e56464c53e63f117893151c8fa3c988bd2bd22ad262788a9244f62bcb340d1a4cdf2b7152569ea57bcc3a8a5548da294419d5e2244ca1439f9fc61916ef0a656aa56b118a93f4b50324a3465a4952d61c3c27c9b2b5061ec8d2bd6653cd114a4fcc6060f2ad23d871f7e87e952bd0a53c96b1123e1ec9f3e57a314368f248994348f67cad622630cb030b52a49f0ea628a95a9ee22f31f28882a69e7b818b5222a9348448ca9157acc40d2d3a8912629abf4ca0be2dc7d03272ba9522a4db115ab0e36b9)
(k 9 14 0xef4955a6a8988d12e65ab35bc0c2b6521727b152c380bf44ecff6a91f3fd6e172ff799fb1903566b433cc50cb73cd22f50836a9e73b8c95528ad14049cadcd507b5c986fd18a568af5c9a2f3949011035c95ef1192f592c3c464265aa64cc4f55993b143408d54e52550d22f92a21369d98b255a4c487932818a922c9d3d90333bf4488c333894d4531a1ab48192d2bd06594f959adc57894d45eaf35c88199d431035c986fd1665491f40d5a52b54a1a062444ecd296a65064c46acecf559adda3150836898a06759b56762b43554ad19885aacc54b447c89d1fa796892254ab5862d4d11a3157a85a8f331106990af275065a8f2ad1060d27ca65662b586671fa628657785abf6029689d136792d43c92226cfd4ea0e861e4b5549ec418ad318a7ddc56d94f60cb153c52d7cadc8c9522dca7bbca98a9fa4aca978bcd731111140cf3136c3568f3629114044056a23280ad552c3132648a52656b31598afc444daf5030691ee22f316a5484c952b53d931468a92d5f2b31fa5a9524453a4456617aad4db0d731b))
(k 9 15 0xc511b41dfe1e2a52fae4889eaa71ea3fd5a2b572bb1aa4dd1f5b93987898adc87a3e7b7e91d46531839312032d8d85261e88add079991d23a8526e8091d5ccb45691d1a57311182f5a1a6c23b431ee2222268c7519839aa136a1c5c346871d17311136d51a214f196292d2ed7307788b90ca465312e60e2a48eab45698ab93da6dfa7340c222b98e86294e15e7b1fe8b5cc645cc75e244462a94475163d9194c57ab917aff2be3615b291115698a3d5723d454d25a31d14e22c5a9ea7b5cc661ef320223af915f11123194055a15f012524e63ac1629110995b95b1d09cab63aaf6888caa226e22ad15ed107b4d89b8eb05ea41cf31eb394045b9e72916e102af2f440bd5e7190b50f6f58c87b4d9455bc457215ab709d68860a029162abc6889729d82f528650d82889310e311838975bae60618a68adcad13e1ec9f2d89f18a9b3484b53f1113f315eae5fa2f410a9b5b95ed114e122b7232f357b143d87b5387b4d8f34fae5e2830a5356322e6220834057268875569edfa0ef15afd3dc7e060e2a90f6b90634f8f6ad0fd44552445725f0f31c4fd5c8f31a29d2455a830fd1eaf35c9015684e55a7ac752960a9c3d87b26ad17e95a47c52c448ebd5829b8782249b80b0426f114a531609371dc9ba6df2244489dca726e02ad05b1ed128c95a2f8ad4645ea067b16d4e4a51915b014b43294b114dae40eea94b91147c4297d3e2449d2a55e4652d1ab114db4636c3))))))
(br 102
(br 129
(br 128
(k 9 15 0xc52a442aac4954243d8a43de2c12762ccf197bf452966234979fd42d50f124ab97e852943116a8112b3112b91e2bf7e9ab2f1fa1727b54c46ee870d55091e304d507b889827e9aab9256c511a548fe46d11629dd564f45ad8411ea93b8cf1b11a475ded559d1c558b33163615255afc8d91b97acc3248959a14225725999dfa1e2629725fa2c789729311646922ab60849572ab1422e4897eacdaa172a89fc2ed421955659a345c8b922566fd23a2fe4a24a7e9be7aa947c5c44972515522345cbbc4f56aa2aa4629127ca1636172c516a47aa62222c909cc284c992aa490bbc46e9a8e8a9928ab90b15821cc495319f842d14af97a2c51e769fd84549560349ccc348b04a98d9470f230c73348b564cbde2771239f845bc4b997afc25ec34888da958246c5aa3d533d152478328ab2517b315c92151531296a1a8f1d7884be969fa8f891a4c91314f65ea3d6636897ea9c29cbf5290f4a846aaca52fc45a9d820ce45a9c1dc5922d4e26295a7b594a9e48d8ab46d4ef9488bf08b5aa9c9289dc95e28da55922cc598fe2c2b545a3ca397eab54893254a2a2c9dafc51cfe878b322ca9a2cad7229c5c897c6d4e931e26aacc1552d599fc25506af28e1aaef2c3471ab174867657a2d12b7)
(br 124
(k 9 15 0xb71920e3072dd22b3192059987078dcd42168ab748a9c22d6e262b735566514914845bbc430cb54fd438d94528a91214b55bcc54e8920e90885888b741c4bd475bc45e221eb36a8b741cd516a5bc444b60e6a8712de22f1a49110b52454f1b071488fe5ac1c48947b28f11231b4496ab798a54609514b535838b36a848cb497c8458e2f315bbd48aa8a2a2a2c1d5643d455391d0b3a38bf8bc4496b5415e4ecbe8a8e8f55465a98c1cfe46c8d98283c7443859a8cb483cc51a2c2d53051103ab06ab1d1aa60cb55225f45046d115850f4795c544e92a1074795a671d1e2608f130432a46aa30420e8e917acb42cb114a91b44517a2cc56e29c438b527ea3bc49953c6c87a36a3b54879318e846d14b6a44b0ad637079aae451e3628a5ac6d0f83814e3fd460e555618d9c455b063a46c45d5653b047892b8dade422a414f2b5490a931495a93315f3d78a544192b55895aac8327e8b5aa6622c5)
(br 120
(k 9 15 0x2226a84a9fc87a360e7ed24277074ab2446d0712ad59a91d51c92ced6e292a523a957ea2445cb75251229443d6e1fa5bc3c5999d4a890339c5564ad161c5769913ac9929251254cc44388fed510f9a8b33fc1c92a3a5dbf492a3a10f2564add2abf1322647e89138b264a149888737e9e4578e6990b792b252a48464c74838af32448b0e4b3523a123439286722e62b707b9a925a2a3a51ca3c7662fd44a9c8d8c383887afdaa17f253554f09e9331147516b5083aecb54ccd4e2354475aa88d1c92c5c2ce468888992c1cfe0c13551b9ea0f591826a857a0d0f2ee0f4946a84305420da4ac444ae4a1270f4ae23493492d3c859bf459c1c2464a43e42b744b142563a14e8bc76363158225e8fa1ea711a4993247c5e4a2d48ea5f454948b9fc3db1622033a55125fa1c8e8bf928892fe6b1724a476624c458593354491d4bd7ea77e88b23a29c9d9788324e3f6112645afc45d3b9291747e621b4958ea256e29c9523e8dd8448e8e5dcc4999232932fa2c442ec5da76662ccfe315232d28a19c7f95a1e2acb3649455dc960eb9)
(k 9 14 0x2ecab266469dea1045adc4c986ef48899236897ea9c8b89d538bb2fca797855a84b329e3628477a9d822ecb32669a838a46a2143513faae0e116a714b48acc2657e51d660ce912d52aab17e1fc92a452a9d5bb2422e97afd3214f433bd8251c4752223e8351d1d4497ea77e92f08eacd223f52a17a934e9166507f8e95645afc2f4ce2547f418489fa671fd661fb1d51d1745a256e1fcb708364d4c2ccfe5856e2d4c99a9ec488624384899c7f509355da341fd925dc94929515a66a4a96a2cc953fc749188b11a5ad8d2211ab32563a2648d5dbf60eb911b628a7475fa1255592b8da556e09d539424a855a9c55afe4a993f44e94d494a6a923be4a9d46d2ab7648a916e45a74ab054a4c2a51d23686ab46e2ea115e5b84cadd1755b14648c54c831a8487993253d53a2629ec752b24ac98da9d83210fd538fd2fd320715fa641c57ea99291d46c3545f9667aa4aa52a116bf29ebb1492648d9aa7945ad42cc47aec47ad65e1574741e3a2d5aa7f0b58d861c550520f254e8c3475564bc5ac751e25667256870ba5a9dc61c1daaa9508ab236474a39ed56a105099c7b40895a9c8ea8e778d91d1ed56a90b729e364ac7b28e83c7556996292d4945b9fb310b54a90e0f32b49862ad5162dcc541d243f8fd29cb745a9e125525528721e5aa9c1fe5e87ade561fcb723a8b5f85a8f67f1cc399315aa2c3f96e8383d2ca488729c594d53cade561fab32aca7147b2adcca22c3f90ebb5f9494c4316b32d11d3f92299d460e5907f2a65653854cac314a98ea9c10543dee56b7978a88fe3555262a8446d0e21d16b50fd5389d5b9968e544650b7315324e8b7489532d28a3f8675498aa10714588b62952b583d857311))))
(br 135
(br 89
(k 9 15 0x234929fa7b1ea910ce8389d1564e99d6e192bd47e362755326b1b11b4e8b510e44aa4ced550c6425ab92744e91933c1c9692f4b5358cc6d22f91923fd1b4dc1dd3792aa5e646c912728d89d92aa412b3d49636c95bc843e4c94d8f962846cee2bd1b53953524cf2f0ce4683b9cd1b2bc4099e5f177e89146c1d522b925a7f0a91f2915591f2572d5c99d6e2365b9397e93b8ca248fae4a16ac047e9e629c7ea0e730f66a9e73f2a91d23f39125b2a92354fda9cd52b12a6a9fa4f63a8ccec8c925799fb3f24a1132562a6a4f53523ea4a25fb633391d272a4c94339395b95583c653a11d4d51a23592495174087b44bf49093592a3af35792124325192accf49e9f24f6b33511226cc557a3f39135acc6636f112a1a58a1ea9d236254cec57c82ad1b80ce423a6199de28dc64809ea0cef146e32f94888d9ab19509451428125a33aac50a4a8ca74516022d4a19ea331b12a27b2b24b3f50b55524ac4acce9693438936bb067a4bf4297193d9196acfd7311)
(br 124
(k 8 13 0x41c57c44558914eadc27296aed3a22e839fc9755b048d9363d49716e60a6cc60bd4291b4ca6ce635426622bd2bc33adc6a8b77ab050613657c44d52dc6a8b77ab040cf433695e27f4d4d6331b49911085489e30712254b547ab0586a70952d4a911949a66220955593b11232f18387aa74ab1e2968f54ea4d6e3d430c9378c648cc05aa2345b93a498814dbd582bf1e21e3198d84b5ea9126af1838953d44ac75152032d5b84b5267aa45016a94947454cb582292a1a6c55a3254936732565d9199fa0c256325496e2de3e1952b0e7174da4e22b91562bca707719d1b41d02ab4288dc848d81cd6a5c87353a4cab9fc45322e431bc44caac1dd2b338f21dd5e831e23c95e2264cc85118da4d6e2728d13931a5c89855a14c69b1321dcb74d94e2052e8316e3fcf12e4aa3fcf12e52e48502485398da4d82c5)
(k 9 14 0x11aab26c2147ab05366317e137115c9cc315827e8c5348bf28426e22b90995a95ec597862b051a931762366aa8632465e2172496b29c94d8cb547fa5a8dac6b78085b98b3746c5d96a62bc43387f26cf64e56eb92325bb54c3888af2ec78a229b1764d98c2c749788d58085cb56227307ec65250fd8ca4a8dc75e214efd2de0215d7a91b3c4b9accbe22938b878ce46194359324629431111250992f30498c689788632751b64adc2bde22bd56192a73989b2ed533cc7b4bd0226c3995e5dcf4c50af498e7198da66429512513626d2b49ae4c5608b92ad2d46c0ce4752e9312d4feb2c36aa86322dcc116e799822247392afc1de4a3cd2560a844988e8a197a4d82c590845d7293097a9d2624e2efd04baad36618ab22e51656b915396a7292bfd26c1808bf23a6aaac466366a8d51aab5508774ac39d14ab07729d17a2c6cf36295945caccad7293095ad4e21454ea366aa1c9fa6e97508ab2757e1cc8ca7450a32d553b0c4a98a1dc635085c9ecc395a2e9b88aa4609e6326364a85faa45391b4db264a04b995129b7a84bbcc5491b25d36c15084aae446d3250c85e203f4e679a492f4ca542dc9b4cbd4619360f661ad552a114b26d2626d063f49b398f6b98885cc445395219225d12653c536c1039927174fe4afd0ce5f92d49572b780890a3652d350914c8e25ba0c4c8e29b5c8830a74c96e931373b78cbc126b97e83f52e1554e8324278a4c57a369b4c88fa4c5ca0c5793a275129b5bd4c90a225089728492c0511222735c89a9747315eb5788a712e39a6e367b20e7eb0e32bd)))
(br 141
(br 89
(k 9 15 0x2a4b917311242409522f49f89b6a91f115c9d426df2254a70bd8ba6d722324abfc779faa71194c5fabd4492d27f1154c048c9e280a0e30c693e51e07746c0480be50a2028c9e21a4877ca3c3be0210f017ca165a1f28cad57a17280be4fd2a44f4659fb14539f31988a448b8ae3f50e45d361e28f53b245c89fbfe021fa87649073248bbc501464788f39089b3bca980842c859365509013e4809e62256f211317c90751e320893bd1e02b50f9839072e91e0d226cb739232809756e919682d5fa34c04488b751e031908f4da322456e405fab920226c7148be48c88f4d937242a77e8388fa9b2543fcae4849e895bb257a29cb71f3371f3470b748a0317032ae58a4f5522028729e333f88a2c083a156a957c847c641951e21d0142be52212220f314648cad5214aaf59224d115c9072327750aec449e220f315c9014f45ba0f31649f220e9125efd8c83267e404c997a9c97adc7c8f15c89564af441cc677952a1b2901202f916e3e4a98bc84225f25c9422034741d52b50f13e62e3c4f91e319a38f1464f983a465a1fa83993310b554992326625087ecbc51e9e39d4d23190b535632464b53f48cb566af10ee4fcef44a324656316a8795c047e8d28c99254885539054bd6f2110a24c4490254a3c4090a955a93140421cbaa68ab194e31948be63e2842458b3920262be49f8c52de9e20a9116ac595ae4a7ac2091a3a7ea1202b59591751c9fa8e8ba3eb51aaa19eaa4a78917c85aa9e7e1f29125aa7a26b5a3c6622670c59ba7e83911485e6272f111301202f9117405424db250a13f80a2490a224fe02a903d88933cd5e288833cfe02b9092a7a4953d53a2642113354953d7892f4dc53cfd1780b25faaf)
(br 119
(k 8 12 0xa12e4489015a98a4c4c1404b75c8113014654e6326280bcd428b10a4c913488f38099225c799232d0b796c0490a02a16086aa5cb7031a44f34052f1f10e465014ba857222e53c0453b24232917c86d262fd80a5d7a9b12a5089ccbc4b92db0c758a4844da44a18c8f309979bf44a8b5b2c744bd3548c657212162972750b54a91d5c98a671594744649b4cd5572917c8439315954e730b95b9650f94863f135399d9214f3f22e3b90e0ca3c96a64cfd4e730afa7eff5399c5e94226ea7d157247c8562a5e02932722f5927c8b78c89124cbd808b72f44293224d6ef90935bb252a25c2652e935c91d48449c051945d42bb)
(br 98
(k 8 11 0x284aca32f1097489594e56b010ce30d2e23246586971e6675ac44205365792d7889188149abe0212b404d29388c5c4052623244bc4a10e6994a91915e5ba24508b588a6517210b62844ca46320c157c5c465263f55f3f809191873d4e4b2a8b013cc538c329cce29e9330d2f2b095ddd264dc5e2230c30d0e30cef371564d91d49c5c1ed2650a9c4ad8226c95a029397888ce431cad013d9111332d2863a4ad3f3f5869790aa48e93f4de020ce5ad8480c642d6033909729e56304a980c863e2c29088d60c7449a6e9f88ba4cc39cc055e46429e569cbc46509727f61549392574d515024fd2b4cad622f9)
(br 92
(k 9 12 0x22c9b176872dc4996e671119991179a5c4ba7e0cf2b1079685ba4e3e918c8f32a697a3a930da8ea5c4995f3f809611393d9ab1916a1e691126b533879ad4b6a33334bcae22a9091a44b54584996e24537313c65a304474957ebc44d9525b9257ec055e28a4dcbcd588c5c80a624c5114048087364a5719979194c4808fd4ce3269222808fd9892326a738ccbd164053122298845b252b8c86d3f6032f4d88ca0e8b2023c501a3a0f53122465923f6021fa9779cfc538ce53c934cc4dbcd2f2b3daf49996a5d853cc69b2d897122730914b8632da6e3e1615aaa445adc6a8a7176875ac645152222c5b98cb69b8885398c732aa326663268a25d229b5e8469374511ab509b9bc4c64aaa8cccd5e4453f27e9591145cdc96a23170c9438bb4b8c95bccc4daaa9a85469f2b26d198a8ca555114b5aa910d53189bb551a23cd554ad526f9)
(k 9 13 0xb53c490b0416e8990b242160264880bf464c8582af09180a331112108b90a4c88926b5126af7888f95e89222918089364a5449582474c92bc61c7e4230c64abe3225f210da5acfc61c7c9f9174fd82af808b50f25ac051988aa42dcb530e3e16e912d6221533f16e5a8c39c93f90c7c195225ac444dabe0227e9308f48b0caf14d5ac4632f92324644dbe48c9197ca4c8c8a933b0e563e44656a26d19116b790893465fa891fa909214f56aa9808909fa73182465fa2335348d3520347165b0bfcc68b08b2273f3d89ec0489c665e4c5197ca4d92bd05a91a4dbc5110bb468bd2bcbb4dc85323c51111a4dc04b50af2ed1a318bb225372122280a42186715aa5413233a4cbb11147a0e5db0ce24dd2540536bdac9170e2123174daf48b97b01029d16af2ed1a45d3721648c92ec23d86908499872b2ed6a9518630d1e0b553a2cbb3890725d36bd8c8d523a4752e33ad4609e72117a618a706aa9d26b530e5623e6741d931908f255054893f15e4bb0642a2879a4c8b1e6975ac0552a1)))))
(br 93
(k 8 13 0x8ba3cf33548bc1c9887fa4857ae5025e8a12f53977b047a8b741c468f5b1c5e62c916e839ab1906a89b5cc1e569f826d72d58bc448c911136c17a9334b41269795a66c128e4b62f115cbe4808b31665797b190af2f65f0164898bbd823bc2055e16b2f88c5d72fd0f54e8809eac107fa2dea995f87e9e691325664b4f91fe9916ec94a92f3cc799112651997a5c4bd32157433bd831750c84908f32ddfe12a7c97a993f4d52de322e5190b91f3194b96f2f1aa4657a132b97c91959d1e22464b31195ecd40ff2d2864a1376388cac4b5724ce32f98387312b2d24b111fa88a4c24d1e515256088cad49aa55254ca8411f253f6925165a2d6222bca2cb5117c8993f52ab922228a9a95e96a360e7e89d4b5116aace2ef1)
(br 87
(k 8 12 0x2a572c14645985caa67e8bc443d6222e582f91175c982152c5025ec2f39fa2eb98891f11a2ce3b1708c9ed52152735383da056644433a2f251525e9663dc65733f80bf42333f7e83f67f1f799193f5358387ec7d114657a18b1123b197c880a2d6310745937231637e85ea64256c6fd5c9cc19cbd22d7219d0162a4c19dfab38bbc4789051fb3d4654e3f4992dc5b933194a84db05ea3c43da2e19c7b7ca043daa42060ac16289518288a843f5523fd82c58e8b326c58cf658c3dacde2892a4b7112328a96294348ca950b0602224f12643f512c10f1206021e2a758d12b308d2a582a1648225e26483bbfd52b327e7884fcee8d0eea97fa85e721)
(br 153
(k 9 13 0x2e4f1173111365f89d5bc843cc475425ccae2224a9d18262cdcb790aa46498290bbc3156a4448890e935c88a8c588cdd0755915444c55bbe417a9b8a85ca6e22142629eac11431d28e9791e3c5fb192723ce7e2a49b0f679b166e3c68f113b8222f35aa848c8b5889e2c51aa79899222d53cd36b90a93a9153f592bf438f1222a91728891178a32bd3e60e444f1484979fec91f2559113e5e2c513988919455117c915445192257ab90ff908f9272b98a92d4ee32ef5ba2c1f25ebc6322e454c843e4bd8cbc56e1731514278c65aa16e7a94244d8b210b95b9522e4a177c558223b213c4244f11e248c657ab91de5ea42c17e8b917262bc44dcf126e99629422852b211220f64de3ac5908b91ed1d172d595aa4958f5284b9a3a5ebd05b936f116b195c8ab182f162be6223fc5f8ef1ff2150b04f112a26ca950c4417a77cc62a2fcbd12a549372b88ae5e697)
(k 9 15 0x50841dad72d517a26df22e55277b047a8935f92a1228ea4c835cadc959def30a1315263d454a84549134cb162224c3fdf2835b8ef1de5292f54c045bbd497a8441880cbce61ccff49a26c5608202a97fafc3fd521fec177a85e721111548a7112b52f4a98089ba3e4665ebd3bc4590149c5d724041071f98bbc80af429e0262c8582fd061d25521531928449906b96a8f92f45caa4ef60888a8477952b97983e439aa4548f94caad8b110a9538a9508a508d7caac558e6a962b04264a95f8ef0ffa4aa542f39086a880b052717172186592e460972f962c445e8c3888b56ac65e20ab78a545a8a760bbc4a8f18c8a780af490861b16221ab11484918c8932ae02a90d2888ef232a94997ab97e85160262b042466280b543fa8a3152325038ad53214e59942b56ac642e56a2fcb32e4fe1662454e690b595ae453be58a244b58cc44314bf8b895132f509995a844a942a91427c873548732ad32c588882aacff22ebf14a5491741556c51de4155220a7362a9d820712a6224e9e2525fea10ff3b90e88acde7211922fe4217e3e5734302ef495aae6564ad7ea98892b142c91725f9fc53a445392b325432160931222a117e1b45093949a44292a988a62b595ae4256a15ac65aa1824456aa111154992b30da4884ad53115aae5e71501ed4e89316428a8a4993210b92ce4a5e892a9d3951e92f12c65e9212d21dee3259dc062e1e32f0a778972bd0b37889354c53cbd722e454acdab3b8c81e602c1232a90f18c91954acc80afc3c4b234932204ab54b1498923b097e2cd3b4c632b988bf5173f)))))))
(br 120
(br 87
(br 74
(k 8 15 0x4451513f8ca2ab50599e7192e881cbe723ce229113f4dd3e1772d8ba4647d174566a40e5efd16e4456a1a481cbdfa47d1741c7eb4483a32b59c881adcfd25e7eaf6021398badcb1bf50720eb31394956e83c0ca5a072f3e5224449e91a26e5efd08b40c469f2b34c8d13150b071194552145a0622ab94989092134d4c8d1034b8b9346bb2f41ade1e4fd0f21e909a44556a90a349097b2f79cec3e61e80922272918388bc6d074c846e4287a4c4e5225a92587a42835b848be4c51397cad420d22d118a68c85961a48d08d1a67a8c97b2179bfc4dd322651a1674b8c90d40ca15b9197e84dcdcf332c9b85499e2efd26e43e1a2969324a9c9fa838ba06b75c9211373fb2c24e7a9b841a465e2450f2524c85dacc868613c49906ff24672b712e50c9ca42998b96e4e5599bbf5a31d)
(br 144
(k 8 13 0x10121a809017e89dbce32b511a8d887799017eb24449194057a1fef308ea8a658094544a6592a71374688d8090144919236819fe8e8ff25ef38ca242ce3e1034c9dc5ba2e5f015ab2c659e65ba844dec69c8b1c7d4f0b3b1cdd224fc3dcdc4dcf661a441873d48ce4549421951228677438f99dc3c9b94e14f3d404c924a9ea45ff1b428a7cbca9a5e3dcedfa2243b89740943010a2a354ec926e9f1864dd6647d4f81a459622c0f2915e852a24529e49145a0c4891693089458553b8508f2779dc0d6ec51fe2ed2324d0322e9bc6d3209180cbc64a02b18c581cec4dd3b1d7e8fd1fe4d63a9d6590f58c325014298a93087d14a10f697a458a1430f428b1a1e492153952a0c2869d9de0224cbe4bd9650d1718a4294b2f41c0d6ed1)
(br 67
(k 8 13 0x851fa54932c92327eaf419532489fa133194049a94b8c9fa895a88d20286bcc86c1d1b3f592b321a4342648197c0e0223735203033e5121f281c949aa070112fa2c3592cb1e66591b5996ea11f22d454d162220ef99d91b9a907206206fd32a0f1f1e659c6c9ac66b23ccbd22c83c0c4f8a90bd41bf6074f0fd4f87d1d4f35485b9957b4597ae4599f286a3e24b0d8383e64b070b36596e79c648fa5e555f311a59391064f8b3489ec1225caf4a98893b8cbf42a62286bce7e4fc328ef3741c272c37c8f959d3cff8d8b313e52d3b598a94ecff2ebcc45adc0caa7458ee41c46d4f3d59a161ec521e406062329122a7f25230c8397c3e0e24c87a0c87a3f035b89d206b722a7f658b1c7c8ca1f3b48c8188387cbdfad1)
(k 9 13 0xcb19660c043ccfe30d522a602a116e838b78b9171193ce0f354f88eb0449a071126af35488cc1cf312641add7ab91e6839398f89143e3624c5ba0e2e2f45bc3e32c511725a8aa3b376099622e4e63e9ba4c8ca3a835b8731224568a9325a8ca0e0ed1061cde8a4347f3f5962a4fd1f3455390d14586a9d92465455e8c132cfd2f44756e46cfd9b9d47ea1e856889ca4486d1448d1f81bf43fe322f483c0c83be4c394c3d8a1fa8db44c528aa723a8dbfc508cb689931f17a2856a186912469f628f9434c564c1c5e90d405521f286b24b56587f0eb452d5423e41ee7e7cc450d46d8b3735cf465888a458a509a245cc32471b29a64c0e9e2328310664cfc5358a64c0e7640453a2ec9222264b78bd2c7e87eb4486a02c5a68428d14cc5ca764c0e8a16f173e416ab98b8b97c8752947f2d61b1b09932ca764c0c648ea2dd4ad18e8bd1378da1ed10ca3d8d109d5cc0dfa1871b40d234f0d146468a2e81b15221a25cc0dfa1524657ab907521506d10932157a4e522c587cec43592295421d57213649a64498f64ca7420dfa7568c74132c9868c18090d3259620cc3509170ea46c343a91a9f2a47ea22bd5c8c119649a64a5a6a2dd368f9d48796ebd21e8090164a15a245d0f43424e1f3720687a1a126b78bb258b453c846c34b520646c46d161ac913d4361e1070da296aa10bdac841c3d030c9819ec24c40a6e1ebd9d90d4942a6229c8bd87cdc20e2e2de1ac9a2b147e922246b23f4aaa4428491275070f9d8cb325371fa65a746593a9b9d63ad106b2447ea1a7b818f94344b8fd9bcd63a22e3dd2535206f94368a26c911e67b548932743f4b78ea329a9948ca3a9a9d5a23f4912228c98b0f10648d3c4990643d37455eae4bb2f))))
(br 97
(br 93
(k 7 12 0x87a4225e5ef311e4194538c1c79a0eb512543c83d167a4344daf4a997b042a447c0c81a5c5488f81c1e5e3e44b60ea90ca83c0d0eb906aaa4a1978799aa23238bcc87b04d5979e52e1dc548f3305433d17a548c15093b2fa390f3cc87b550e087549424ecbe0ed1)
(br 129
(k 8 14 0x38895c457e972929287ec457287236316226091148dfaa70a994a4a1ecc1538a4afc60a7aa74967e12ed5306570f0b91425cad45f85fbf572355a2a943854a84355527eb44c517e122a968879222bf629c4549a2628d55fc049a98acb0c56591e23afd5fae52e26a274bf7eae47e90aa9042afd523c87ec6d1120295c86b2c514b8e93d2b2657eb054f2f18a65972478a10e2c5112b94b8888d529e5ea9053cbd527eb04d62a4cb2e4ab23c549dc5c94a1a262972631ece228465b167a970fd5c89ebf58227b1b62a9cf21353f5729d1965c9424e8b98dad4226221aa5aa84b98daa50f4714e4f9220795393b2f87897a749e3f44bdfac10c594a5a9a92d4d69e1ac4bd234ace2791a25ca1c53a56bfa2aa4cf07)
(k 9 14 0x4852f2fc2844ad72bf79c345092f4ad7a344a12fdab192325f879ded0d4f5195088c9faa2cbcbf5c8a124495871979742842caa4b929a1c95afd8b1109f19d722f56a4446726e775490d26a6286d244b550aa4628acaa45ac65421227b1f572bd4b8d12a4b518aa71a24e53f3fd8a1195aa841c4892ab14ba97909014f41564c53acb689527f1727c9a232c713157a91172548a73144bae57a2e4bd28ecb68bf426a8ca5d4210a9768853d969762c84f2135658fd5e8917cae42857a444cb3e44d9fabd5ca74355421f4406436d142916292d5c8a12569a947b687553895c866ec525a889fab9acaa4809113f8ce0a94f92311628a5ab3115c85ca028899d4219c7ca4596b543c6c2257e0ce53aa58a2527ea0ea9689822e47fb142328931552465f2d514ec1498f313d4dd2543b54465aa9d30423a9d2d454cbe323548c952b53067a928b303aa1d7e53aa458d5307152c1a499c27e9ba7ca9345e6464f93444665e9eaa5aa2a58297508b918b212364848ccacce4eacc6092b2fd7262be44d8c5908d529cb93c8f94853f13d2d5425cd650e52d434bd2b14e256b9accfd7ea9888872fca11264d8499c490a1a85538428bf33c4494a6afd43aa426f2179a74216224bc4d93f5f9a321465e64d44d57268a8b2f7ea5c3cb057b0f)))
(br 127
(k 9 17 0xf30b36a8a4a2de70f08cb565a32e729f8d53ce1ebb0b7688d12e4b78e8f30e6a70e69b07c9a2b9304a93f87caf522172f91073ccfe1729d21cce955aa4e3620ca716e60a6c28582232a15e88d9e6a96289aaa5723545bbe50e46c4e5729d1394a5194763679ad52a93878d120e3456e65af43e52679996b909332d7241d1b0a949c64f350ad44d96e538d51a2b746c3ac1c53bcd52790c95b88eb44b954829e32f341ccb5aa55162dd0720e4a5315baf40719aa2e7cc1d26b9182799493449326c835b89326c6b22a9aa328383a843190749b2d774b11b688b71f253b558a232f32a62554253c6d7a23b330b792c3c499924ac4d92653a1449b558a3157a244649aa8759c6d52152d50b750996d11192a53509ba9ade36594f983af5762a48cd9446d3f8cb543ce1e43d3f8c8f332e3a0e7190ce808a12657664cc48f8bd32ea69102cc93bbcae526947636955acf41e62a4c945c544955225da31d999071826a854b04d596c5c68a3a83ccd7650c9491da1b048e8f99a93b8cb54609525daca306932500f6c1a4ca5a21ed1d3566af387afc2d459936349f2bd02a526a75a9013457a25b1717a54a9d6612e551669162a16364cc466769e8953467292c3c2f5258b925999174cda2bb18a689362ec2f5769ba991f23ea12f4c53452659c6d6e2ecb71655252aa9045add2a29cbf8084bcee324fc19d5245d2d4d50ad43c99225ca929ab704bc8d4b4eecb1934af44b97a5991b1494bafd525d8972ed1b5bb45e62d4c507f4895349966b709d254935baed9721)
(br 92
(br 95
(k 8 15 0x889017e90d44495c55e6494869438bb048bbf51145cfc2a62a2a6222752b3261a8e8609fa6585ebf4cb8c873888cb4450e2f443c356f471963497a51d11959474c53f07458888d133c7424dfa888fd65a7c2f4f64d53e86a3227e22137674be3af34bccc4ae220fd9690d27d962a49727c8788cce8e10e95c650d257119789ac5449cac13f334be1a7c89395cc60e23c4c686c14b4a2c4496a3a4c67e938baec5d9364bd252d53545883cec45af45ec466617afd0f9458bd99c44e61fb352f43f66a8b20e4356f3b22e4b88b5bc75264947b4bd1d2669791f9aa7de70f03f96f17988fd16e2edfb179682aa8b879772f2ab2d4ae2205b9d516a908b2ee5e8bcc53b9285d91f2508f4be2efd15643d162a3315dc1c25e3ecb9a83f5172f13597865d3dfa970fe479821272f50dfb1709d499174bc3a8cb3b45ade3b03)
(br 151
(k 9 17 0x23e2e14c68bcc4cc64a3c450e435194454e24c2ca6b0d27719277113cd2f3f1f221cb78691149453d3b0d8388ca1ab721ca3c1d1623b6126c26e221a24da6a9d8ec34344b3d5506489e61553192a6889d5ea0c9122265a7e9e14a7912627cba4452a9d8ec652f330b725d9645c7f20248a5d36274d114b0d4d4499967f2aa32cf39aa4411622de6975ebf41f25d2548749996b59885b13a2da6c17d1625d36a113711296a89172f86539936931354b96ecb8ec6c43860a6d421170d5e85498245a6e2224c9b2ab118e90721c41916b708bd553a6088745a6c688b73f4c14d9e6979dc3c49916116fd5a8399171d5489dadca7b14a7bf52e12efd14ea90cab72d8a5262a7a7ca718a358551ad3b47526a913e53ad444911474599d82e8f283a7a5ce220e9f29d922dcb0aa297112584ca6897c449cc7e8912d4aabf4be224a8c1ce7311318396e3f52f3b07f32d3e1115ebf4cb4bd3d3a19465cd447caac44cab711268bf43f43fa22cba78659fcfd98a744468646c8b9a89522dfab520e51526a943c0c2863216b2b888958cb4f8184da84a7c444d91e93048a3e9f038b83e50d1e4959993581d3c9b4b89b0e64da7ca921a7912d328cb4452d4888f20e074f2de1f3455089f65832a4a6493b5181cc60e46c9312ba7c442a4fda789aa64ca689452a33183c0c328929f35124b35839a21e69f8cb2d0ebb)
(k 9 16 0x9ac6d0f19649906bd12665b44838a77e9965bc0c4d94e41c6745d3e0a529dfa8b14e459b6062349b68b041faa2a9d161fb174449b93729ce71d1e6222475ba0f3b498fd22f1146c4fc1d36a91a226e2e3448ba5632e6a9f83aec4f96a256b33cd525d9199a887cd42ab2d7cc440ceb35492d5d9254ad1747a290717a4651568a0616b077cd1c838f34dd078dcd66240c3460e65be67644488915838f32568cc467e8b12b798f313efd048953477ec645e8cb3cd3e7cc4666970cb8ca22444a3cb60ebb05a9532b8885ab2d073f63f0307b2ecf233a8e444fd1166893ef34bc3c2cd03a3879aa4245667b1668190d2a4bb79a7e2211b0713e46a5c911164fad66a11abb0ea62aa447996b57cc6eb28707ea35160ab0708d83a2c9799a06196819fc5b91140d969725a7e9e64d51565aee9e2dc1a2b7a3a2c33c3c3391f5bc0c79996bb20623f035b93323f036587ecdde6978e86596e9d049c3e322cc937e87b21eb324d6e24c53d0e4ed2644acd5223ab324c1ec87599271b5a99c4989b88893798439ec4999dfa6587ea0e4c5034463665acc8ba0e43a4d6a26cb3549cc41d6640ca3c4444567073d8934c8a7acd6e4953123668cdd4f2629dc1d967f28e4d5478388cbcccb26e8ba1eb7125b29f3079d84cc5c8b89b3466eb78ea2c889077994729f17263074c90765aee964651d26e4391d5bc6c9590348a1f073cc8791d23b0f9b86722d0f110f6469354de3afd11b59833bf44ad1f1b8b91b4ae6e19c95a328b26a9b8f3a3c6d0eb511f32e724ccf326e222369b21e3ce36d17e84d96f1123688a06fd11199a06cb27ef343a5c466367989aa5afd8b91b4c52b8390732d923f49320e8dc0c41e36cb25a3e50399a571143aeeb295)))
(k 9 16 0x6489789e71192a7192955ec6c5f93d17a3f9fb2f8db041e61e71b4aadda2608fd26ef30fd809e648c6d7a9723628460af52e1271b17b0d5b94921ac11f2a4b549792abd838d1354c10d54acb45165e90af62ebb1a235495598d53058a18262c348ab449796e2568e1a2872560e8b998b716ed11aa6096ec511a6a92ab30b780afe0621a4bcd554b143165e2cd1a314d1232b36aa1c3f58a6aa54978935a8594e3194e89b24d824a5196aafe1e08b5ac648c98222d3340d6ed1153339824cd035b881adcc19789526681cbdaac50c549887c65e6bf4b90d0fd4faf4d117a1e691264fd35576950c18183ca2c5da857a176d52556668d2c22e29e1ab50fd8caf67e079c354268b0450ad47e8fd4daf6362d4c117a40582fd0d141ade06514b50998697ac15dcbc465e61e5fa1e56e22ebb4c8fd2dc5b966995a859bcc419e6b768c843460e4cd2e12f80bf60641cfd2568bb548ba1ac15dafe62a514220d034a97612ab31761765ba5606cb64880c0cb32427c90181b2c8d8cb2de422428b2429a86b54c6e7aa111988a0640cf344481c6d66464f346c41976b75085bd3d550b781cf51965a556a46d0332c65a36b3097a3c20e2e9912ad59689912afd13a54b56062749765aec0f28da4d0332cea6a91f32c8317641916f32aa117294e4b1d65ab034aadda211b5a982a1182d110d6092b4354e7909722da259976950979987318293276b3878c122e4baa498bf4b7818d5152c15dafd4a2cc8baec8d87e9aa975f89745d7617ea50d2950934aaed6ed1068bf4b78789d8d976c909bb55a22373743e7a45c8da1e52c3492be42edaa52b444463687a9e5e4cc344e253a4b0f5fb05371d)))))
(br 96
(br 129
(br 137
(k 9 16 0xad13c4cd2143c65bf4ceab27e24e5ebb1962ad527eabc4bdaa2955a6591e2787d24441922998fd9896499a1e48a15763f44e9aa474a89fb315ca7c244fd618a91eb333f57623452bf5968f2664ce3a234911a25cbf6622349194aaccf4709d0915c98d3e478489dc4b5257ea3d761dc316427e99c7ea3c19d963f51e91558fd314bd0339c6867e98a9149852c842792133a44545228d0ca2e4af48b14559aa568af688bb13a675cbf50717091318851435599691358b923697b15263f4a188197a44629fab94182fe4a94b14ef10197dec4a58a08194a0dde9123a92849aa6530f062ca696314ef9d8ef314a5a1c841ec834e96147d5617e204cb315cbf4ce4bcb9094a050620526c5126a9578a3a7e2765ec30931ee528db14293314e89895580cbd478d84be7ea3cc572fd13f4bc94d1d86ef2da9c5c8b934522099c7d0f509dd5e1a23d47d3b974ce244475429d2e43d63a64cbc29cb92ac3c6a8d548891224a75c99c225a25cabd2629452b443e94a5098a3e5ea43d4768aac52942d514a388f97aae41dd0d508ab435a20daf55cabd061ea830f52e852cbd47869dc498a12646aa4506d15dadc344ad428832e4bf0fa5f906d15b8a54cc52c3c52c8552434544e32924214b21559014861a52d1f1f30f10f40cbd4794d343e9724861a4be5311094a5ab95a92948a431b628910fa4a5228327ea79332529197848ca6a6bb7784b6022fcd12b6624f51f90d4c4555223ab5415136127e1a256cc4314b3019793da3c6c0b72d80897c74a8aab2d8895d5442d6773f47d4798ae5fa97)
(br 97
(k 7 10 0x25f0f0912d4e2909dc689729715a658d12e50d15b5197c1c3c8d616c2be5f213b8b90712e4f30f838d53443ca0ab94b83a90b3d48442cbc5cd654ea905296b3da38328793ecc44f68e1e4489965f01538a920e3b94752d4f2956828e9155d65491264baa5a215aa720e4b86553cbd055cbf44bcaca3c355428a99e8e4fd4b0e62dcbd4911f36905485121652122292a426d48d654eef)
(br 122
(k 7 10 0x41cbb22a671cc9ca4441e72b50f222af95fc3c2742fa917caae2f2121a5c93b176a112f86b46421925ccbe0a0be2d50f32676930b58ba5e4ee1e8b5fadc8e8a8ae5f2434b525a4356b2f10f5597225cab6a91d4be1a794167214a57c5ca7117a1aaca194997c3642c5)
(k 9 17 0x3140ea629cd4f1b35456942688d55b8d16286d344f938cf45464a284ad3e56a345aa4a4d162cbc6889ea9c5ba84ad5a85b94e4bc6c7362c845aa424a49912eb510d97c85de0caa72b5fa2dc7e9de7317c3e8e2cb086a0d6e46d2121b2f77a84ad3c91729c56bf44b94eef10646ade0a19c90aec32d2eef2524bd4e83bf4b75f84896b39237691fa565494a45ace4e32f10d4b94f21086a0d6e2ad5a2ac3ba4c418be8b628a3aac5f0ad7e98a73539e44b8975d89749848d2ba4a86a799d561a315286a739afe3a23a25daa2d65286cbc21b2f5392f4bc8421a835b90d778ab5686f0835b9274b62890aac839078e8909ce5f2921e3be430d539e4548e6234c549afe76a50469f3072530f9e92518a64ca43167264c365e106b7097548835bb4441ab48092f4b90d43d6e2ae2ec5252869fa25286c3c205063295b2f62a9e4229c9490f0c5358e7079ed8c28454ab65ec910d538cb448a90ee55906b7508734355a295a2112468f30d21a55c3c24e3655c5d8b218eabc4e65a24c97889299d87ea5c2b5fa77a9cb716a8ac1e621434f9c4449a2b72562a512839a2930a72dd1268949293394c60e8b8e84f9265792e5d0ce5792e794341952e2d441b54ba404f32d18a3bd6b3921e16a87a9c3c8d697629de0da831e56f3b14a0f2a57e8ef5acc486a4a4369e1aa5758a5288b5aca45758af918a5ace63a3f47ead66271098996aa24ca725d6a9d9788aa2e4bce47e96e25cb799cc60a25f4912f41cb7459070beb749d2c359264590745ce743039c1e6622c45bbd6a4bc45cfc9fa5ea72dc45c1dfb3107ec54e62a445596ef22a8ea5a54662fd4bd3c3992643c8d11a19ceaa93bc99a1eb745ced7eb9))))
(br 135
(br 95
(k 8 12 0x2a4fa434d15ca5c1ea9f8a8a52e55214aa9428f5226853faac44cf53b9133f8fd4baec4ce4a3e68618b3310a19d03437a84fb445bc3488d0d728b0b75c8972ddea4844bbe50d29445ae67616f0d12f4b96ef98992913b94c34929e72114b5ba86f97fa4c2dd2f344a93e85bb449f42892a5f1740840a5a7a9263d687171f3075d824df307127173f87cc1cb71fe4349d205ea634591325296a569985261b131f2f59798c4a4638683fe926368bcd2e9b)
(br 137
(k 9 13 0x968a72b4928a1978a1065569425d0ca92a26a69b94af42149b0ee42d145398a14a62a8a654dd265e25c4dad2a89495a479d45522a29b5e93c2b50a29c5ea5d36632d2a895179849543691e692d45367794c34a2a1a9282be36b7152979e8972ddea12624a8961aa54e27c55aa58a1ea772f49f07b57986a9568f50694baf44baa446e6e52c8dcdd2e631ea5253b3d61a7726e9f4dc8497a7a5453b0b92dd4e5a4ec55a3759909154b451c774dc7426d8a8abf47fa5a3fe3af30bd1ea7b9689d8ecbe92106b725c4d8a126d6e4b98c22a574d96e2964be937b4b93c26d0a2ad4a2edaa7794b443b8ab5145bb567a1fc97addea11d4bcfe5bbd57215611d489dd77431768d11535497bd506b76888319c419529710daa96a485ea775684ba4c5b8d51950a1f4b93d4579eb2f4ba0d8a13d54c7c5482da4c8362a154e18a42c75214549b8a6cde36314f597dec3d6422373718a7acbef6065315425e9ea97318ee5d2525a65e8d853cbc99a362f5493d65e973194512f46e8a8525ef53bc34999372ee868d85cc7431485b485e94e852ee930d97a7d36f9)
(br 60
(k 9 15 0x126434d14192c5f222499494b51197a6c949f2a9a2e9086290d54a9d263451717b291a262be45e9a25c8c53450250e1b2f1363e58b214192125f0d79abc50826d02835691710254c84f96284e5028368826cc529e732f0a78a9524bc861a1171032162ce4978b7116a725e430d528a934486897688a9499e72f5ccec1b4a99e8ab136b9a4846e7aa12b48d952c59084dab4c57c8418ad3dabc9b0af4191b499e6a71425397220d5e4a5372f18a568a7529434dc861a3cc8308b79906b91151d4c541abc62915909729b68c74908a12b424e5eb91213455f431a2f33f8979a33911655926f915e4b943459435593b2bd272162897c5c1e649ae65f0d172d11022149755be49b8f33b94e4b897558f340c8536f5116405493d536345e618b293e5013d526284a715abb2927a8f53165a9b2365391b6288146d369315a5949b6889b7abce42ff2222b4a790888b54ad09795ae47f972a754841ab490a52a75e89093d54a840479ba7cfe54ab425d4229d5a25ca77aa6df20a94f84b4f54548e9f2a4fe27ca957cdc319070710a1d4d554921237371eb392428e9eb2fa88717ea5da2c3)
(k 9 15 0x44441a5b3715a629a3292730d17a0c540a0e2e31692106c57ca1b450f941845d02868bb7ca0d3679854a4c29c97409a2831f2868ca62a6e76b91425697262952a48214c5578853153739868a131457ab4b910a62a6df226c629aa8368c743cd160d52e58b11142f949896be41f345354b9172af62c446296e4355f394182149796be4329454e8975cc44868b996993394dbd488952524f54057a1eb39868b9142d54741953e50936f568b0c5698a688ad1a256c5425d1b4f542568a186a14a1b153617aa4a5a9b24a5698a930b725c9b68bcdfe15af315b430f36894eb705594e812fb141ed2e2729798ea6206864ed4313a569452d276a1a5e4f9766579a6dea152a10a11c69241b44868a95692f7a942a761827aa14350a8a8ab29d8a9b1a25682050d9b88153ab5262b44e497a2a3ac53442ee5e2ee870d418a12b45694f0d79abc4dd494b536434a12b4c5498539370d28aad136d179bfc4d84bd1462cdc42a735341857b149b49857b14a12b4459769ba18b725e2d6979b8b74de869b79bd42bc8a9fca95689b2a47f2bda20bd7aa6d2e112853d422552a153b0cbb21))))
(br 141
(br 137
(k 9 14 0xf91a2869f3111a226cd13e47cd2c1429f869a2344ad7ca14344a13baa622434454854fb44554c5215154fbe597371527c8a11dc3b88580a4c9bbcda2b710d3e65e9f80f29f1de02d109b14db4aa285155b4aa2a988c344f84fa14538eea98ec849f89b1366295d3e085a2c051d3bbe66e19293193530f3869f213701689dd6eaf086a862226df24345497a434ee21aa7a6ddea11de2449b2bceed15baec1433d88854ab4a14c456ca44c52d7ec057a4bc5165f011526296e0fa5cd1d37a8c461a4bd3751c97a8f0d03abf4c588cfc8f91d28b0d2528ea0353979114f4a9ca68e18b114c67e6b25e8a91d4f52d808b70eafd889e5a21a32d23a4f696a2aa2aca7f110689d5fa5b8f3404ad295531f2b29492d2a49f8089f564ff8eb1642132f348456976285e7292aa52829aecf34c98b1177888a3ad12964d90b0128e404bb4d8bb27d0142c3499c5486a0256ad44d89b8684da34b5195721377b26f513bd5b550a6214d65c929475453e8634db15f297)
(br 130
(k 8 12 0xcb152a117a90a2ead14e27c8b9088b2a62f012026483bc055a658793248915aa953c342b2295529f2b66e3f5961cc8b96e9380b4480880a228b222818b88bc449ba2e95c05525cccb1964dd5f0104fcdd174dc461a16f2913e568b73ac45a20c588c5c96839c5c4b58a97888759ca7c41cfe41d175796e2852ea903fc44ea2356ed1a7ae4569728092b4e4948ad2be72968ada2c055212d34c057a2dc9ca9c4b9962f4a953c045157a51552ad09729552c59082dd123495321097798f647ccb46ca5a2ff0ad344a93b865a7c56aa496a22d13f83fab42b55277578a11fad14b8fd434406524deb2bd15a4492e2b55ea95390d3460ec3)
(br 144
(k 8 15 0x1973907f50a645b8972edde5688f9cd4e1c4a12b596792be05ec06cb379182ec7325e022ed27659792d8ba6c116cb5a8d11cc8b13ecb628ad09b9ae5a0f29749b142dd761ad2ea111618a8b88a9c1ce6ecb52911050c362229c318f337b2a145091153a9429ce65094f1599ba862296b15371d22e50c9745c649524058aa73989b16e8ba02c50a94bab4868c95498aa749864aa517919e6404b729c4da022a43c96a8b32d120a9299e4a55087727d5a22c4f88d1e43aa25167313e225169362875294c568cdc39927178eabc4d8ef315963bd253165a15210a52c053677a84549dead0ef8fb44549f23be5a1f2938fb152e3cc9889392a84d1126c55b854e629fd94799271f53bfc6895a344cb3f88d0a13baa55e0753cb44a14b8ad22454944a10af568a5809e54ec3)
(k 9 16 0x5d97c98a9422d4265ae44b8a745bfc889014c5427c9164ba6c2d5f23e58a1fb17222ef5c9433f47fbbca915a4dbe60226caf1227ea5da212ed13be62730bd9882a52ea1152a780854c042be022863af962880831a9cc5459031728a7eaa572222b94c49ca62ff2025c8e29bc75a293202988ff958b93fda228429c9788ae4ff77bcc809524c57a1373725c4bc05f21114f9fcaf07f2be6e7725da2c313786888cdc80a9e7e4a5114062e20e5ba845eb2c3bce6a722e77a6e621374daa42a55f17054a84c55781eed3014d911152af53c348891757b463a40453aa4bd28e9bb45864fcef26c86c1c9f93788888cde46af09b549114e5072229ccde1a32da31d35cf41f2c522ead2227cc35013982b4c986cdc4d95a1e5a30118a568f9808c986a9d2618b0d7981fd261e4e7172dc1e46b49911136c531a5c1774f10196a229b3191f22e4461a7ca6ce61294450317256a93449588d4dbe450c35264a50d79d15723cc73264568779cd4e659e41de73538935b8730ef3f52ef34cae4318d115d25d430d20264af64607f86d7c5e87f86a65261430d79a6e6244488aa44b5363f4a9398c52e47916e7e98a592026d2aa62a02a949c5c24c3c96e215525b326d21fcb5988b5314cb9c87725ca70b949adcc50b4d155d508730a72dcb66324cf29b88c34658d55c94a2032d24649c45360f29357b4432d723153626c4dae4ad314e60b9aa9d4852d4aa8e2c549be63a202a9202bd0eed111a3554550c344ba2229d2b548fd5e8579dc97689e5872f))))
(br 126
(k 9 16 0x11d065c5c80c7d7247e6217ed132e3a7311547e623463a15aa51a2b99d8a5204ef345212f536830d58091f129b8a03175c92f096a5ebf5cc5c5cb463a930ad2e6222b4d18e868c765ef32025c91d445a23463ec30ad26d7a1f5a222490b14d1408689df314e84fcb44b4ca82a2ad13bd73132026291714e3cd12689315fc45720ef2a4f290c042f55a5fcc48b8938a849afd058f92f48c5fa629dbce22b915a628ab6885eab44fb154a262ef2a455b44fa3bca923e445e682a2ad15cc4c2a489a3eb9156549115c9e5a2c34bcfc9b8b9485524c51544dde1531326c8e9498a9372de22b968820b3741d37310a968c74839112dd075f868997314460ab9458d12f4ef0bd5697ea50ef344549a2bf8a8798ad3cb4622b905cafda31d17a77826d5632d72796891d90c4d2f33055c450162882a2a975c929404c953889c0494ab57a3244f952c52e494ab489c045cd8e2e2d5250e65499701115204a99484daf48aa3a9f2a66ead0e61129f4752e47552c59088fa6f1145c80a3b2f1014cd2e548a962a2b131372e53e56c148e8ca475572168abc44d5a4445cc15232621de671368811abf5cc545ea5a4b62313779110b988bbc56c84414d5898b913ad588b465e23ad18389092d5fc74329110cb2d5fa0ab911e65a5e1063eb465a1732da5c4e2ebb)
(br 153
(k 8 14 0xad2865bae45caa43d54256af47abe42be863392e2a60e14931bfc22d36d51aab95bb442dccb3cd72344ad16e9b7fbbc5095a659362227aab4a132c3ca6cfe26ccb0ad0f2d18ed0d5e1e4a10f29b0a17fbbd2e152136ff319dea108ea0cef50b456f210ad2f4d12a67e12d285a2b725cc625c3d6421fc977cc747a9961f2f53392f474f85baec9777c4c26cc94f89b5e9de5484d97b3156911222a9262ef5c8a28ad0fea598ae450d07349113dca5a30504f916b926da252511548b926c4dca42950a658b950cc5de116117313fc345cb4444572a983852972d110d5ca2d6e3442e5a2b71722e622a907b5096e3fd31798b965bbd2ebf)
(k 9 15 0xf6d115af90b98b84fc4d9679d44272d12b6d679aa42fdea106bd2a5422a4f95c89b44c5ca4c8368adc398cb26d06899e6ef121469de7f9ea68833c15720ceb95f8ff3bca9538b90f9569132fd7217e5ca4c8344cc3689fc61a2652572444f3a28d12b642a92225c9fe2b6262267fa8441ab4b979bbd2f3f0b5a49173e55a7a9175c89122e20cc39b9fda223ad114d9bbe53f8985e952ad15a8bae448e8a2b49194b460a13f1f15226c836888d26c26e228ed0ca94f84da845bbd44d906d145cdc5b8ad13627d06d1156a1a1c5c7f8ca26dea17a5493f37287175687fc743cce5a34b04fa34a95084093f3726e869028d12ea95694f3f90abc838853d62e4c60a1730544e7e2dd071115c9eb17a58445727ac5d0725a7a91798afc45d0798c149fc4ef61aab70cb5c9a27ac5c68c1c778ef568ef5c9a3051a27c92d77a7f1348852653170a13456e83cac4b877c944d89b50927430f9a1bd511252cb8b9431272b83afc3bc77af4a95690713188c5d724c483ca5a3050bd344ef94a624c67f13a2877cfc5091368adc7795a3fd1d688ff9294932e622dc4d8995f9453c943437ac5e42bb))))))
(br 126
(br 87
(br 104
(k 9 15 0x4fd1f20f1b25e4852f4e865a55078d8a989720d3e9527226e3288a3681cbc64854a7cad888499064dcce33055cd3c4650f9e89d4de4221e45672276329512256831556b764c86a62729ba049c90a81a7426d2ab997cec206b921e1e4a93aa76738f88f92d43832caead3cc44a993e16cc935c5e7a45c1e65b0f08b3c85cc0e3e10b038ba1f390652150e40c819ae2e8f90318632606798dc0435906214ca30d1f20241a149b3cc465e2a4548a964c7c4b6a6979634fc5c5488f9f5722a47956c460b452061ed019f90197827d563dccc46592113032e6032f1922cc8ca0cc94e84ba0c64a027b5c8c955cfc42a325454903d9132f3b8651e53f4512f539ac3ece40d0f19226d732f5b8852a496a5ebb0c99085cc065f038b82cc9b2bc842372154a2ac90979aa2b0f0f615ef62da37019bc4c405378d848a8a9a9957226cc30ca5d4e8819769d2ce292794ea5c2293b4bd92b705592637ac34581c5c88897a4cde2618a4ea371726a2b62a16e4ba24a92458b379093550c8fce4565398bd8c5f68721272a8841adec6b92431b2a29c8ce0e71f65a74576429c85bd8e921e5390a697156a919673accdd2b1d)
(k 9 14 0xa4a249512abd2264a81965f555eab428b110e630c6940c855a44c8da44399020f73755c448c9864f879237595684bc651b4889b8f31b26eab8ec858aa927e45a2e32e061cc95598b340e26156958e88da6eb34c84bc8424d5a65c5c8dacc50c659662dd2b599493d4fe3703489191265992a89c5c30e52186978dc848d921256530314553c732052e23b2105f97a04f24851355aa58a4a4a91490b39f95981ca65f3b0ca4b9524be37135ec0422f199792f2248ba52ad22e97b168a4fd1789897c0cb332d3927a9ca246593f46d67192524667e4a5398b882ca606c5488a720689a3a2dd3745d9640d134754e8915358e2e496064cd1b40e268eab44be2e0774594f2f819031028daa6264bd0323713488b0a463ac5909171178dcbc21462aa63b2127610ac52b65f030738b93e11d39a9d522b44744495b4597a9e067913f5492f81859c3d1b21e8fa5f03a2a1c9f9218d976514ab46d521573581c4e02c91538ba5e0ad8fa0e17e9f0522e819e69da9f2f9482fc148bcbc2cd1797cec87a7e25ca92ee2f138c85a98b2f41459a0653d592071d4a85e9674f82887af449967171538fc0e5f2908399a1e20ca90ceb39f897c3c2a62697cfe2f194890f21f2f25e9f1059ba5eb30971ac43a0d3e9787b19c204ce29cbab514e4162a65598629ecf32c25318a4ac6449ab5533f01665f55569132b6c25dc97a7c0c26f591368fa9f0526e2ee5b134f9372aa9d16a194ceb397c5e2209f56c3c59cfc8fa9f0311712641c0e9e45e3a9527e1cc83176930ceb38b85166a8fa245150ea8ab46488343d3e072f0974dd3e16cbd0a7339353daa67e2a4bb8b91d13fb089da1e9f2d117358a753cce0d6891963d994af3581c4e02b9))
(br 84
(br 92
(k 9 15 0x29212f1f2f69f0511a5a8ad41d4f438ab1869740d2a2f5034960a912069d90740d1bac97f6108ba5845bbe668d8ad2269f9f824cb33ce973b10f9f9258da5b134089721cc527e8dc7c99a2e20b719fa4c22ea6618c54baf5231904392b0f8f84ac5d1549819cad3c94447d0e3cb5445a3e95818bb43c19cbb968798cf0f2ed038ea542ee2e1772d898968f3038eb5427e5a25abb8ba3f0513a19d2a474619266713e693ca0b15a486d23499a7e2b2d587a371f2668da7e25c8b9d843b565a6908d8288d6a8bb4aa4e32d126e9f89fcbe3625f0f22621e5f3f9d83dcfc3c8b333c3c94c6e3e1ec314f6971134756a5292a25e89cfd8a672de5a44cbf26a4652d62a5d7a12e46d0e3cd2c5995a6889723687a7cbc9d8679a847a5cb796c4c24a6722e969f845a9e8abf81c045b91f3388b2364583fd9d3b43c8b9fa1c8d84d22516a71de30c8ca6646489a4a1c89a9e7e113498b99d6a22c559266710f4985317d8643d3687095498d122516b708b8d89b2d61e81a9cf243d031ec87b0c30e1e1174b81cbc81a3b2d04e92ad140d0e22d6f330c381945879173f5f93f40c618bf388c34399c40e3a6a8319273340d6e2ab2d879e49f879c3d3629253e333f2ab0f6185349a7496a8a27e8bd661e2254f5bc6c2fe9621de63cd3643c87a032f9d8792fc4e879b466e958ea2d2f11)
(k 9 14 0x232808956aacca9a5e6ab145997e4448dc858a46462a331105aa2e068dc046ab44569a212f1b62c845b92e2dd6a464d155a55220d54cd8a970bf2ac9d68c3c2752d8ba0ebb0978092d908a725e231b4dc743153621e4bb165a097a1d5a2458a930ee244fe33ace7e17681c444b607014793318a970916892f031a2bb0a5628bb0c999a5b03245a267558316065dc4487a060d72d5db45aa25c5eaed2144451d762930f25cbb4d864d25193eb453a4b425d22bd0ad3452225b378ec842333f27b039792d40e3b010ab33819d665dad50e0b6b55385696a10e9326d8a754b85aa54819de8916aad3456f118dc4c878a714e62a5e7e3142b28725ca78fcfe362d49fb5455a3625daa952b425e67818a719d0f07143cce979f843d2e53cfe36c5888950ce9f93a29e36ad0919f84b9e46781a36c59089707b81a1e7918a5f97625ec5818bf8799c8f853ceec52b60626ca75ec6e0210f470e29725b0720e43c38cfd2e11b0333aac21f2d1e50e4b60e11b0343cce23a954bb5429288d150e2ec9cc0e0e17e710ea7d2552e9d0713ba0e26c7729e954bc6da2c3))
(br 93
(k 9 18 0x65117949178cad44be3694a32bd17a40cef25f1756833a37132068bb5446e26bd80a648c8858081de9da499646c9d5ec6433a370189b244551948e8e22c8ca751b9784b9aa9532423d6e991929d20613acb4b6424652a918e8ab1aa19255a3495206993e99c354694a9194889f2ac4890f43b55332d12a64881adc974c8bd4d865a5c4ca3264add231b096d249125e4693e6aa1d32255151264d90ed58c92f0871f6933564a76262348da5c4292ebd2ac2068f3391941e36ad10f12f2f41e7220e932f6329d61b449a92d445a21354b60288a377781896b44b3a87038790109d8ca268d8ac9945524c6923a8b0b767968a5a2e22d120256845cc45466b014457e68c0c445a24be070f23618c9340d119791125b6789bbd2e13165a22ef05592a4ea2c2757e87116978882fc653e8654a91a9f11346a748aa4689a1c43a468d95359e269765b4461a9e9895a1c49d6889519498ab4569324a93ad13391105f9899497a5298ab4d143c0e8e4bc46d6652c236629f65cd409d97c748aa37354993348c91a373565b44949319a843cc52a544d108d12a65a8cc65e544d125f315fc0e0e2548b1a29d09d2552653d13409220ce8289d4aa4da32d286129a1afec6344a8c0480a5496afe9e26b0189c0c0958ed2ce6296d154496afe9e2a3351a32d89b2c52cbf948a5c4c48d3e5a2fc9b44c2d44ea56a225d234f97c462eb9)
(k 9 14 0x3be3627c812f52e0ad4bc6e07132424ac748d92e2631b3560643d1b0ad8dc0d3221cbf045d97212f6362ce1e22c650e645af4476524c53d8da9e06895298624cc33cccb1aa67166264c589cfc89c3c65966197218e921619112f52189c6c45cb73f86a933139f8266a75523a89d865a0fe4bc4d1d08761a3b2915a5992e998d88729c4782cadca7b78a79f96c8b96e7f3c9312964a95955512b0c75170348c044858a4850f18a80c0e26c9044cad2fcb687c063e12e87c052646443c4422ca719e224c66b1b047d498ca0e6749833d26230f5990f1024a91b47ca4409162768ba589387c6443d1b499970113b44c89d2d2e2ccd587833ace37118b879b2c1031149829e023552279c45173f04592240a5e3225c8ca3a8b12ecb98ccc80a62454408874a9cc45a5e231b7794f41ca7a0561083db5222fec329015c8725d2b4baa84588729cf34ba4844a0c9f2b489a449da2681b0c4415c599fc3297e8b8b92912b2d22687917354389da8e9f96c474f68b53818c5920495a7cb51b22d2f011012b45fa2d4743897a233f12a9d13b3b04ac75125fa2d2e56441d0d2f1ec41516892fcad538bf2968b83cc606b9))))
(br 129
(br 84
(br 97
(k 9 14 0x1dc47e42a70eed114b87a9e59ca7257779f8af10f5096a870ce3ca9c62838b14ee68a5e5e1a315254b512b1dd2e358974ab168e314d115612ac53468e7714243d7e275a2870a162a9d0b110d63c929898a8a8aa3c44a3ce4a88c5a2a4257cbc3ca264ac6cee094a22bf9f945b3c94a3a4a889ec80a229085ca535189a8b2f28a3e45ac068f1b43892a362025b97d45212364451ba392197c744be421e60288d154ead1124b85d8cf2b2b50e2368718a9722a8fa2610eb931637477c87913ea10b61c4b3a39dc56942870ba6297225a914aa5e222ac4a67e23a91978b3a39dc4ae222266794a5e870e24388d90f3dc752a9768b54438913988728abf33896a72a8a54bf28a54e1e2450f6acf5f20d59e99d4f096cf4e61433d33d1ca294f565451726a8634ed45422e4f25acbe2210e4aca44acb48aa1f490af4ace422286cbd0e5fd15a307)
(br 92
(k 9 14 0x2ee8f2b5848bc94489470bb77474a2895156a32f9597eb72a221eb22856118a92d465e19c38a2c38aed7f070b0cb4b54881e4ceb70f24a93b35a5c52ca5a868a59ea287958932cc950bba3a1e0ed51554888d2d6c244c8da888f24c875dab49aa5a9292db894f2dd070ce4552d95a0ed513f25508569ab4b14f6aa0f35a887116a389ac8fa529286ad1cad8aa1c19daa56c4c5696e5160ebfb0be45152d8e8718a94517f158395112b2d0f3156a85fc1c294e22eadc46ab48988725a954b94544d1ad59488e8876ad641ee3f2f1aa1ec3cb562a8ed2e72d129e4385ad8626929252260b34a9763b2d4e44bcbf8fd156e11a3cd1446e8a9cad55b012b24a6aaa48ada888b24ca8a9e2d6aa7b968b516a711ac4b5aa0cf0750883cb56a8706ab465b1308ec552d998bb1428ba2847a2d6abfb088912e5bb44bf16a5f8f30705aa5e9e44897688712d55a2d4b69e60e930ce2e87b41d6ab3a589724a4392aa11e4ad08ea55423cc1c21d2abf10e43ca4cccf28291d5fc542b54faaa0a20e933cce4438a50f2d568879838b75fcb4b311)
(k 9 15 0xb71671112f2ad7f0109797a0ec52222fe0e12a8b5bb445998a2cda2d514e688c5346225b87cb1448b445998a5090d455a2c98388d32446840a9d9286c844350e9092ab3568a72848094e486223e60ec510a838935b91141cb7a48889ec3c90d64cbe02d12223264220a46a1b213254e4bc7912f649ae02ada2abc23d76598e211e50ad4d534516284d12b64211e6ab444f54256ad4c90e625daac5358bb0b54b8c933aac2d60e5b8b547877adc68c1d566aa2d2a156c5166952fc1dc97a369762c8425d8b0112e559aa2ac4b556b74a91112d83aad7ed152835a84ad22e888c9157118395ac516e445072de922b47980848556b74ab455f1d17e7ca428083da2a9694a4b52257aada2244af0b59488790aed5a284bf15ead0c5a281c63a9aab6a2f907b94a1ad103d94f3f0f6afa28629665fd1459cb42be8a4d6a2ad4082467e96ad51f019789d0a7a890e4899c56abc2153f15f17a2be43b8675f96e4349d56c864a11f4bd6e1fc4ba468ed118a252b52455af903dadca7a2821c85b4ad67a1538fa8f459482cd6f2f96c0453e3a27b294d63f218d86895aaf294629029110e2b51d5092d0b71b5aacc284ad48843ab57a2dc9313a8768aec4fa3a314af3d922ab88821e6759a849e95a910ad2ed0e16b3f18b2d48c4424d6e2528aa5a87598915db45ab13)))
(br 90
(br 92
(k 9 16 0x62857917019ac5c436863e5314066a77a1c7c845a1e023d58a10f0177a5c1614068a9ccbc89cfd4e2848ed8450ac2f94068e4d62e1cc7f1dea3a1c3590e974cc6c5866a081538911f28143d0e521df4514e8ba2697cd60222f1b08e5f91e20d4e4fd1b43d0e622968294e52d0f4314e5862e4be033511f46e02ef9cab4123294e4a3d0c388b0be53140489a367fa3cd49891f46e02ef439010ad7cc7c808917cd3c46d617ca03471227c9679ca02c5043cbe02ef4b88323c38a2caf0638e88b25c80abd1b350af459394bb162ecb1164892b2fd4222d1b1232910f2d0bf4b91b5850f357c93910f430879c8978ebbc58c8b8b823e7e45afd2e2267922d0f3580b540ad8aa762e514569236151d0e46c832ec5fa2c8b94f4b38865c5c978653d88953d969729d8a25c8722c22e932b4c432d0e4bcb44fc45cbd3b4b897a3d4e1969d1968b28b1b13236cb50f6128622e5e8d89789196a628725d974b77c4424e7228a4465b2f0935d916bf26221c56a76234b139b094b98a341e48ba597e71a19292c2f91165f838c5697319a829e72792558b07)
(br 100
(k 7 11 0xad4a41265b569615b9970d1214c59616f310cb27c855a9d20298c6c32c5593a8dadd2a4a46596f2162a44658992dc45e6a0cb4597b2e022344696e2de1b2123a234b7a2c055a4a42dc8558652910a76596e06b97d155b01048a9d961271729d5a2456f2162abc4e59621caf15ecba1832d2329196a3a0e53ce58a25448a628b2bd6ef5)
(k 9 15 0x25432d5e89ab4a59c43493144e5e2563a5f89556adc4861a21c8d9a49f89a3aef08189b140ee8bc4d22528cb5786597645a44a53894743c46d2a45c4ea374789a441aa7941976a5106af5b898a441e5aa1322ecf31b988bb2161aa50874e8f2c37784991b4bb0c3d902434d224652af62a848d8ad32cb716f2d46cd54492116f2d4c88d2dc7f2ecf21166b22e22e8622e5e28717224998dc84253435ba221eca3a7ab78da544a55a2b65e5752f6aa2252e36791aa32c991124cade5a2b52f4445b95d9ab54f21fc97314a3ade37134885d91e4c9aa45c7721d961c54f430898d91e21c97659456a91b25e8dc8532ef05dc6cd54397e0b65d9dc633c916b752844a1c970a108777a25972d2529c98b1b1673b877a6aad439e586264cb0eead13256c5c4351b4c83b964244ee9910e896586156a344a51b428911e5964a43b9e55ac511d8b9179d88715c9088ba29965eb757c0423698a154244d5a2cead4385fc1c4a62e8390ead32dea202c31aa6589121d5b1315f07142808554c55a14ecb097236a789ab522197476198e6a2629523629c3bb2d2208997a9ecb57c048d848637134888157ab450d5a8383fd0d96f5468ad143516530128f31142569554a828b0197a631b89a4456abc2f90e1974b19641d145d917439092d21c9c8ada1c851214f2111f94a1ca6a551348858686a9913a59769d2bd42f55b817d432916e4bd4f65c8425e3625d9683b0c4e6361ee42508f51ecad25e514a7ce62ecb2724be8b0740abd8af9)))
(br 87
(k 9 15 0x1424893acb0f54c8c94053965ae48884e96490a1a8565b4465a864841657351979394849d13ac93bab41de36599a22e424515a8b45320811949d97d44c9106b90d1418832cea3671927756c5c1950e194a14a8f217291454569425cd459221c954bc8e90e3e51d4a90f4a42b5721ed3b1d97d45a307065a75422cc97bd48b9eacb2b497c1d2215a83a4a917c821d9656a46021962e525196f53e523451023d47aae523391427a9965688783c5410d978a745d4f8dacd321dc97a9c92c5d965b51d434b394e1e62f4556c85928d1016583d51a1e5122028ec5d420828d06d8ba2592cb081658a129506ad9089741c948812526580840ce427c6f2c2818bc859229ea2c440d74f8ba0f395cb2c908819c8978b38986b1964301226d194ab52244d1106b94c0465b2443da20f29780cb440879808916482550279325a33912a5092243497c4480c6ccb4b89121ea153846b2c325968111622c938ec6c202778d8c965aae2f2142b14418558f32110121f215584be1b2141a841e49580a458a2429908990a747aa442341b52689909134e52148b144993aad1222ac42aee42242ab1eccb20a86a0cdaa16490120e4e61e5089520e7988c5443d1149a740ea8717d2621c5d24a889073d6726d0f596a729541883a5ecb45a457246c1e65f0d23a4068a3149555893255721ed1b25e87a026542cb44752a24ccb272838b9398f85ca0d1387c54888771070da184a94aab0a5255571d8b84050a6546c17e8a564b220cda40432a0d0b0d978ab8fc848a92f236f996817ea71747c97c6e4225e831264191ca688342a245592624c7b2f94341d2f4197420e8683a3e2e4259965ecb9488f8793265f1b1163d91d4bd06b912aab9ca45a2b7)
(k 9 14 0xb72645b8ad4cc4cc3242226b748c046189d7a856a444893af55bbe411d44d5a9180891122c311348bd5f2d51215090732c42add2a0a7c6d0e5fa643b88d2750ecb04e9dd2a1dd42b78991717f07122cb12250addeac911b4e5de15b212556e3544e8993249da29ab2f12e4555a6596f21b08a39df1b22ecb242b72865bb54de1566aadc24cd55ba142de9221eb70ce4bd1e5315252525de9d15a4bd0d3556e4ea1c4bd5a15a4ca5e36115a39fc40a349d6592d0f296a9aab25ea3c6d6e253154b496a34b76aa462611a9d09928495214fe21d1b071134888d4eb548792125b538b9130654ca1482a2691a3addea095a3ab410b395689d6aa0e8d13a4e55aef61b44445294c62a968977784a68f131aa50e0ebf0a7c5c96c1ca29aa971168d8652365a879791546c45c972ad44a19df2d8988dab60a912265f91a25dde9db083690f3cc5443a446a8f54144c9ab2d4894713e6ac5d4f44c56a1c30d2a5f894d1e27518a9fc20f0fa8887a63153c9391314392f89ccd0f4e88aa5b1320e8da628748a344462a25e88c4d4f4bbbcb217e83ac2508a14c4f31507cc4cbf388b0c1d42264cb2b50798a7425ecb11b4bcca990ca80b5497ab50e354cb1326a95b2f1329595b1b4b94f22699354f52b62e28b312a2f91393ca5a4a92d139afc6d0f5983a466ab9))))
(br 93
(br 135
(k 9 16 0x3e50124a80b2480992a1186485fe89b44809427a97a54843b0c50d3af568c440a697a369b11d3d537431925ca2226e86344b98d91e2e09b5c88c973511730128a2065ad189cbc24d925a87ccb5115cc6d0e2d488afc4651b898b54b5115fae45fa264bd06d14ba643d62e2bc9cbfc50a22909f2f530ed6232245f313153475a2af0f586a1c7a8d123af93bd1c485eb17a18b9153130b98895410eb98897a7909b68aca88a740ae9716687b39453babe5e45c44ca6498ff31a5c579014857a2434588a1c6884ab463a4045abe486b4626778dab47c9133fe0212b2fdf220632b90956191989b465a0a968b0c30d2e5150eb988848be48888d9c93910f2d12d7ca729da1b45ead517a1133b92e25d6b19509192fc88ab46a9dd524342cd0e434ef131212350eff21af564845a329705d54919579197aa1c2a67f115c826c918989d355ea770f54887ac4d3a30c25a7d29c4cb91024e9729b3c890cd5194a84d9729d5fa5c3fd0a2e62244e5a4b5ea8768bcc54942254792a271222875c89c9c496a1da23e44bd6628656284af4b5f23e622b922215a42a1d8621d2f57b468a296b9193351430d192568a8cd488aa32f4b572f917e15f3525af3978afa5b463a2e50d0d595c449c85cd46562e4d596be427696999399a89cb0c4ea1e561ab351ab4796b45eb071217c99217b0117a3fc90bd4278ef1348be47f87757aa55a26c4853af52bc9e92a3cd5390bfc20ea64a52113d90a8a5abe47ca430d3bc4d4210e831212553615a8314390a555f1d057d4e42f527279bfc1fc97a5a83a98949aaa925321129429ab2d3bc4da2b7)
(br 104
(k 8 15 0x7c8b93d4c344eef4344489b54cb196ff23632c89c6dde20a26af9466271b1065fb567e971aa888952759617e82c444cd3e2669f4eb2d72619ea284f51334fb2e26196b93d4ff13388a366aa6cc3197134b8c33e47a98619c8f5cc4499a26d509f9989f2ce26cb43d1c354ce3be3629288d14d5a19356588891d8d9974b4a85cb54498e6cb5f9113fc2e62265cc60a1eb1115ecb90c5c15e4dca505139a9c84293397f9ab4b8b865a0a911229b12a82a4e362bc52d2a90c744e6ca2434d5e8d5a4bfe662668dd1c3c94d9692923a48cb636ef89adc42a6a4a494bd6661eb431267f9eb335f8a91455ca7cc38292b4c40c6cb1c5729f0da46c49bfc4a8f2b93f824cf33948c74525fe2fc4f926795cb569707)
(k 9 15 0x3d46927c77c747aaf4528952ddea61877b0d7a26c913d446ea6ff11b4b93354d6f1320ec320e2ddea1a49f1e68da5c46ddeb7898690978dd4dfe61ad632a12b228f1b4fdfe1e6569aa871deb7898ad45cb790883b0ca3a0f1d88aa465a1a4447f922cb4a91111b48b2d5a22761244c35088bd0d110ff25d1748b2c255134889544d42b77a851d5ac311b14256b2e9690bfc09177ccd6e4cd96244a123238943298d8a94848ca44a192c4c489428889156819ce33365889ca52b5bbd57a0cb5697eff13f40923136abe48b91e4653112b178d9477985a92331838989fe853cc8e9ff075f921232869c507121121a5cc52aff2bc41d2a2274741e3291659214cd3110a41c5eadd3a9b22e1971b5b9194c60e9116e83abd4217e4da34952d4a588d5f87f20eb54acc4598f9898f322f07116b74aa445ba0ea17ab247c8f9126b511ea91ea710fe354f35a95e2b5eb510ad579ea914c42b4bf54c467e3e43e4af286362fdaa4d5e688cfc2664c67ea17999688bbd2e26498b547c88f3ccf948bd47c84667f134787c9138c92e998d87aa2c9779a84999198993559899cc61a1253396aa110e89a45f223c8d2845f92b3177b2c17ea99f84f9867f0f24ba6ca79862662dd3d0ea99585aa1cbf7c9df11a390517f2516a1b57e992b4d50a124696cb1667a9362d4f51aa79a589f8285a9974b5fc462e117294b5312524c511246b24c57e11b3182c5c20a9b508791870588cac32d224d50e45d2b82c6c4a93654931868bf244a19accc14265cc66a14257d273112a54833d7d2631c46561ab118bd2e0eb9)))
(br 144
(k 8 13 0x59a9446566af0408e6c549966f512623a93628899fe87598a94347fc041268d808ff54a9c10ea959986a11fe2bcc3a28b330d228eb150b1b0a52bcc3508c3548474853fa8461aa67a09948c748eb0d8a2144c937215434309724cb31028b2ac734cb15eb110b39d9113983e52625d231b8982a4ce930f910ea949c6dfe25c9311933acc5592659a4459a8624cb3a5a1c4dd437c9cdea1cc4a4cf671527a8a98887aa1ce73761840a244fa8439902f90ba4393e224994aa4c1d8874a93ec30f68889b9ce5e4dd178dacd5ead09110ef50b242bfcc629443bd49cbfc2555a50abd064ec4c9424890ef50f9a689529e36ff0612652aaf498649f34d07749c6e26b715a7a89bc749bbd43fc2ce971b3389798d2e45c65421ff190959ea1a44cff8cacc57ab59217f0d1ff192b552f3)
(br 128
(k 8 12 0x2fcb344445adc9cb5421aad9ca220852b567294365e3e42b65e434f98dacc6295a79a2abc8c9522cc97a72952321f29395a1cbf4c857a0c43a4d5a093408bf4592f59cedaab91f225e56297195991123e7312b8899c9ba1a7cabd5a44419d66930634ba85aac30338e645d5f3556824e9652d5ead9c84ee732b273196a9294e44997a2c9295450b3d8dbfc968670cea913256a5c4355e859787c99daa10b3d0215663b95e91515f3294b63713)
(br 136
(k 8 12 0x285193547c8a1166ad1f2c5a2abc4643c91b4aabdf31d0b32f51b3551d8c98a2b4285aa8ec64c57c85688762cdc8ea543c8c52848933d2552c31173cd1654483d24fe4acbf1b51d041cbfa5d44f62fde74954846c6759a5683d2c4abcd8a1cca908d9ed2a971f33b1f31d8cae41e66e8c9372928bd153252cab08329e5f452a20c6875b8a8cbd8b377c88b89330d517c9667f11633917398933e6df191f21f2459674b97b1572f5)
(k 9 15 0x1073cc54907598b31aa56aa52620eb357a4456a0e116a979a5a1fd1722c56a5483acc1760e6a95aa94995f510d59597e8388696707354fe3cd07628f310e83b5552a11727a8c53d52208959972236839e6b362a465223ac5149498ad57ae495bd6a2c9172186f3172d57f9ea2b4d53cd1d2366a9e6ff15a38b0c166bd7f8b3314ad578ad3cdeac923615e45acc56a065e20eb31029312af515a41d66afa592f13b5fc35e6b9a88f31e6a720e79acc538f341d1b5987347d5aa912f408a956a0e166af79ae5221ea9f17a5ba0c3fde66a87f9734b628bd5b8d554a4c568b98388eca4b9798b944daa8dacca59073ccd552d1b5997a35552c310661966af086a1cc62fc5e953131aa87498274b9a8cbc4fbccd54182fe968d98c54b5586970b9a8a362a51d8385455954ae4a8a5a50d52ff6a84d696acc54971727faa5e68b50c647a97e11b59a652a1fe996285992641d5e99126d55c8ad30cff18a8d8692bd5b1315a10e992b452e76d5499072b55eb91154655af5408772275147c46ea2af1131073fa1d2641d5eb91725b913093438af89ae53205992a3bd2c5957d455b191668388ed44a8c655a20ca71069544d6ef5488f50f545b1442c6c4c90a62953070c3246524351bacab45661a44cc32b2b98cb544894b438910ce8721aaf41add42f9))))))))))))
(br 129
(br 101
(br 120
(br 131
(k 9 15 0x4952a7baacb709ea5442b44a14044fb1546bd25e22e7a7bad44d54223eb73f5a24056a0f32309191acd8a1945164a912026092f688fd3449f28c9164a0c7b8c934522ab101a792f59e9253c2456b639ec8e4eaf26a147358082bceb3526a9d8687521498885868a728d2f3e4fa2bc8750cd5822dc2cd0d438a327cfa2ecb32448750cd57a4d5aa404891015790ea1131434a1439c426491809315553d1fd1214e872048b38843c04bf50c9c808e24c5121ec8321d42b75a8325468528427d468909ca7a4519335578bd08e9f1bd469162c24488a14e88d1225189c9b443a44a3939397ea75a2285353f424479284949c66a4c5faa35e89e8f29f13e4590ea12ac84a8c5189f28ca1438ab28444a8d3a284ab0ea4fa02a338cd4558aca633551a3428c9f4693afd60855503094a428c8b10950a1ce3270a380a1a8d3f56a48cfd0de1e6469112222d42b510a252714686727d1213f351b446cce4247937af522a362b0c55843cd48d31462bf53e4d4065438c93ccd4fa4687d5fa7c2fe6aa126a7e8368fe9a9fb23a7a557613ea9a5f2525ea2c9ca2bf443cd41e4a3a1e6a49d1f10f23a2a349387bc9c47e8e87a28879a9d44f8594d522c509ca7b274892748dfa95578435119ea6293bdc9a8a5cd53250a1c4cafc889fa5264e98a556a16e48e4e4e61a49e227ea547ead43f495919275465f2524a5264e84a6242531a58fd0ff0dac9274c4c35fcd53ab9)
(br 143
(k 9 16 0x15932490cac5a9942d4c590a244b96e4848d35556d10a727d8a27d7a46d6a2d5ab3d13a19cb76885ba545996ed16489ea549d5ac745f9aa27b05609055e9494f56a274910874484ca0d7eb55b8891467d0b32f5469162c244a97e5b8bf6a85fcc57a2ac98afda221c2fcd13f4ceab05fa748297e897ea9d8214229d13050e6950d5508326636513551e62f9355128703aa9c9539894bcd0e41afd6a13142506b51227e87cd1d3938af43889c9c48d33b044951249c914ab24419224c433a4592c551bfc082b451a67558469fa8749c9398a20b2b0d6654699d3e0955597f2717e875a84153e5fc9c49c4fbf52a13f3313efd8284c64e9f5f99c828bf9a89f3451a3448292532a7c98afdfa870a599d1221d7eb74e83e94f4a8f2c512a4c53d82c9c4a927292fd968a1087acbe66a2845b8b7979b47eaf68a0e2629fa9f59ca12dc84a5a7ebe67a6516e234c53f4b73e67a3e53e18a4696e7ecb52a8909f938955b8b72fa4d5f29f7eafc82905939052549d7e9052556ed14bae4648c12d60218d424a87ea748d13543a44955c84a99ca5a46a7629272dc50ad4c11224f8914aa4259b1427d1a4a8953e522b99e89398c649728d1016484fc14955cbf44166a90b14628b97e892b24b9172fd122c5598b51fab94ad849396e4c8fd6084a522955a848ca49f2cd8a16a20dfa951fab35ccf4ca484b51210cea3649723cc5112b434056a8d2dc1d4919ea0227d82485056489f1067c93934a5572fd0fd4f87320d2a28d9249d4590966c544864c8464956a31564392e911424a87921c9548adc20ab94b9594853d48843cb52111d4ba47394e8752451d4abf5a2af)
(br 134
(k 8 14 0xc93463aaf11d3b9056889728a8795ae44d56a6098a688875cb0c264c108d32b24d1099328993b83da3446995921e43bb258a2dda345578b5183353158612ef309d3b90f4312ec51a2578bf4eadc21c979589f25ca2abc9d3b84ed5d7f355c82d447a1ee66516a772fcabcac4296ab712b50b16132f23a0ee9ec76361e65d906a11868ea12650c35a93550cc5579dc5cb465e10f0911a2368e97a3ab995bdc28ca127d825c8a327d7a2f484ad421e12c11095e89ec25821a457a64a4a7b095a8af64dccca10e8ec24212a15a982c30992ac955a85b2b2aaa0d3a51c794152eb99589ac241a4812654d84ad421d4953612c13241e53e608995a88ed0d492ae5ae57354eae57e0ea972bc25c9d5c89d5790c2e52e30cb94e95e590a757a15a327)
(k 9 16 0x242c31058da42ff17e12eb94ac745593d82850b0e421554eafc958ec9c05fcd6ae9d5c92151462a455e28aaf09d3f91ab9438c115ec55382e53a57c756e314509a26098ac326a2856e0fa8d60c742ee5e0af2eea28d2de3ab97b85c9ab3527b53122274c13247ba448e146c13793d55d0c3dd3a5994e518509bd763dc8ea34c555d3c3269e416ae0a3a8a346089d27a23672955c992fd316cf23121b394e354b9304c57bcadfe2dc4c89950abcbf0f74887eabd12c50bf4e9390959cc755ed113e95a7211268ce63ac114e5b890a455625e82a4289106d15797ec906d558872fd3e18c7f25e53dee9ea44fd3455e4752f292f70b24aa6b050869aafd3ab993c942f444ad4a7a56c56189ea56354b5284c5a7b0e36142b515e5aa7a6b1825a99268a8e3a324b50ca122793bb144d56a15ea70f21de429762b0c5a96e4c58ab9242244a32bda215e992e457b266a5bc745c97a0af21d6aa70a1b9831a869f5711e1c4a750c766a5b9231941e52f2b16a489dd8b0997853e6b0915e23b554954908729d6a21d5e17a5d212871e52f4f328b93044795e1d48d4b90eb5448a72bda32f16a578b516a1b572689ae3a0dac10d643af44a4196cf2f43850af423e5e94a04d6b584cf4688bd3450a324d18e82d6928917a55d6b3d18206597a056a6283298cc55ed3e12a30a1112b5618d52f495b1445ad52235450e7aa7ad440b1442b455f2117a5a8b98e88535417a40cbe7a4be92b584afe4f01))))
(br 90
(br 128
(br 150
(k 8 14 0x1228d15ec51fa2e66a172899217ad0d359791107f5cc8c8d9723fcbdde872ce489139a8f528d8a2c6a9887afa2419502fd3163e2448488dc8532a509197bd42345d978a9a648d2057eb923623e6d5ca1dde970bf8e8bf8f88f1ec47a44899ea652f65eb7156116ef0cafd528991ec91578a52bc4cbd56e3d43f55e5292f5c9ea6b14aa34b888d14778898fae43f69f1b43d1c2e45cd3d064385ba647791d7e8595ba94e628e91a969797f6314531542c314a50a1d16204315ea4399443986bd5188711355bd455a442fd3250ae4fe4bd4b44cb729efd14251835a268148b155f0708754e263f5115f89710ea12945251636a644b90e8197816d7243a844f51321cca1032f7aa5c9eaacf62fe5626a9ea2c226ab10635abc8e4b8c343a0522123554f42258697c6c51a265fd4d7b27)
(k 9 17 0x1134851a8e9355243b85d9166543d165e9905ccbcd64d42048ba2cbd0e9723623689939314d4579ea4d6132751898d1425cf72789857973691464b86d204579dd33459789ac5c25d579ac7c2dcefa2cbc5c9160c394a6b5710e39a9cf221cb9608c335613275fd54244ee538792fca73985f294c3518539ccc34591b4bd0e0ef4c8b91e51a2cd0748aac5ea8c1cd22a7097a3f29226d5142b93c8fd3be3684a1c4ae8e2e62e424b983a2c6e0e61dd868b1072f862bd4a530caea312222c7ea248ea44e6a725e3f4c14263e2628d3f63687ab855d32489dc25eb91733188a2684a36870a9cc62622d098e855c7637073f83b97a6b1fa445dea51de8f87ba7ae498a2222e3a252c58489ca7aef31477cc6364d62e474b918b098f9cc2865e2254647d7ec30a1978fd888ef3f63e3bcfd8da1c6092918b478dc4d2e226978878f89ca7a1dd2253c5e868d23a8390789859a362f350489f2798d9179a8a2a7246c6c488f646ae48197947156469031747e52c557d2c41d72122a78e82e4fe25e9ea44b91faa545c1c4754a47522a717a528a52353d5c8f542440ae4ba5fa5ec61e4485323c8559ab3584a4413297779317ea941dd1e25e5fcc5354f4fe0da9aa7a6b27a98a6abf4bae69e040bd672c53f4a5a3a0d650b569f3557851850a725f26aa4a729e9bc5745c1c262fd3bd4a294af489dc8497228489519095fa5d862629aae4849722e4f577cbc7a88fcc4a7cd5728d15741e6a2e5fa2e5dec343846d0940861a057a4868f312aa2e52f1566ac869f35242ae8891ea44a8eab3925e4384ca2c4792ec31094792ea521a87ab887044a2cc6a52bd4f490509136351d163d4a54088b17335a05225ecf64f23))
(br 100
(k 9 14 0x474b93d425451a0b0d7f8874157225491a2deb390b23687321e1b0920e49e1a2730d7f90508725e3e83ca5720a3a991b297a8aaae50d3d6122e44a52d8f895ce61aff44c96a52f525a97c26c28120e1f2878f84392f1f44eaa07189ca509b084aa0e89ca49ac258a50c4acb47ba565356189893cb440abcb8ac2f7a1ca496be47ba2697c25ea912264e5fe8e843d561249d434753908ba6c261a10d9cc9cef7ab041fe57c7c25d5e43c4c0b7a2a4f1f57d255a11a4892eaf0b748bbc4b897449231362843cbd2308d4cc57a132f48ec27710f2b0c53bd272f8a3212872bece0d246d7d6e2bd1da1ab61b21107629075684589396e892b53a18a41ab4895189d46c8b3dd2a697f82dd3a2428d0a3b396f65146f97fa248d8694e94f455fe9514b899f22564e2127713a955b913a1ab50e27459aac9391f236559ff2b5b85bc75de156b749e0e950955991323684d2d23538814bb15221eeab434ff45c424e72f0f245d162065a436127bb1416f4b97a2e3fd15435ef4323a2ac9791bbc4292a978592160a7b95320a7bd34a6cbe13277a8831dc83a649c94320e3bb14ef4cacc1fdee4a922ab1160e36722e4e22477628414e32b77a5d7331)
(br 124
(k 8 14 0x60d0c47d727acbca2cac508b960cd49aa8a47dfa2de133112a10eff2bd5a5c84c55a8725dfa262ff15a50c241aa4898d5aaf5b8b71294e51256abc6192b20d72976293123657a84c116e4bcac8e9479a8c595947989d49a96e3f5723fd47212f798a44aa890942b73165650c50adcc594814287356ab473de6a3fd473de62ad8982466b131139aae45096e4e58b091225cc7443845c6cab489353f5733183844d2b90917a1a342668622d099882cd5445d0c45cc522b72423052145d06484c12055ac57ad2c2dc21d6f07508971fa8712ebf1fb075c8b71125f8b983bf662055c84ee28f2143d0c44897d55312434348addeb2d)
(br 96
(k 9 14 0x4762622f214e5eb4b25298a7305091899397f88744d0d84898a136f23f5961850a1c8f2ac83a2c45902975c9312e4ad12f43a844e50997887aba8e7bc34c73509c965ea424aacc4f5448730e641a5d722e441c3484a72f536884bd57a4a5090a1ce61a4e5ea2129cccc5ea0e63052624c498c25ea86c8ce24ac84d5441a565691d5fc349c916485e65949cd4c798f3246cf2f17e8b84bd4c72718689a3a9884852230e628156841d13409172926a25d0245cc57214a50cbf5ca0c5c8eead86a34899115248fca55a41ca4aaa8ec45723fc89a0e914744e8775592e45ae4838a721d02ad98bf457a1a43521112ab0735590d1cd2e997a841a8c3aa3c8d3687a88d5caac1cd22a7083a27291eb3948abc5ca26485397aa5d022aa48e7a51909a5c1c90a5e939394850212f274cbd516c51fe4ac2ca1b2f7a8f5156892843b90ead6184ba4eb91495ca1ac388855a1a56b0c21ca356bfc3b91649d1e4392d5652eb914628c8725ece25c5850d97a6516f59c8b91a4c31397f88f225862465fa2c4691eab5c9d414a4c9032f1a5ea831565652e1dc87918c396a466211b4bce63b9ee2ac8fa5e734b90f4b0bf9793d93a3e21c6910ec395c1421d0749d8649ea652447d855397cb612ef)
(br 92
(k 9 15 0x44d1b3dc4693244d3ab327283a2c21d5e7ba5a25b13b087b30c358f27b97e8d1397ad84be17f0d17f0745a049588bd2e862bc4aa5c9696757a1e3e0bf3d11f9ecb60e296574e36189a441e4918f8972c313328388fe8718a973de561c43de267f5f83da467f116c583a844c92e4752f778aa8f7a4c9c4cd394b6a6ef09797d850225eef11f779ef71488629de5d14995887a597e4d45fa57492973dc09c42fe6a41cfe6295525e8ed25de991534744c9025250f2f77d85430928e8b8f72ce7b916958e8a4a5c2d81dcfe8f23556750aba9297958973baec8fa0c4188d5592ead82851e26770a53a906244ad61a1c77bdc9a9133f63a44d3547557071fa245de97a5845879254ff0713955d074acf222cbb4ad2a5710755e6a7e88b779dc358832b52b82877234811a52a970e2319079a8c37e88b1869177a1e4610ea111d77d8441976ae83a90e8b8a8a520cbb849c422d099a89acae4e22c4b4fe45aec2ceabd54fe45c75de990ee3dcfe4b90943ab45688d5d83ba763a4750745bf57f3124e2ec49cf7474ae0a4ad1d24ebb96947a59490912565a24495a5b160e3dcc5272aac9e1a4ac84c9c21c8f2fc3baecad9788725d2795c1406d4bcae9e57e86254409d4a1a9ebb2465e2565b10e8f2d08b1fc873a95a25c874888b1168724e9779c8c244559d4fe245163cc91286ad438f34bd2ddf11)
(k 9 13 0x3bc86abc62a1a79c9c1ecc5968b73147ba5c4c938b7899de46d8a48e1b1d2628e98a2ab45524f3938a52bcc349e1a0ad2ee8b050758e97649cb7315232d1aa8e95a2dcc548d2e260898ea44356928692f434a5c6e62a511e0f2ad2450ec377a84988aaab50d242f525a978f659d7a17641bd47145cc64e2b497a42f5434a985952cd21ce5f315b9271e69892f7a95b4b25e9892f7acb5de43498a22909cd8a2dd3525aef0a9cb64e24f5352d6e4b5df311de47c44eaa595bab4206629094d54ca9a065a2c32d7792b49c98c5d2f5bbd452d392c8a5cc5139a8ff22ca5ade42c548895cbc4ad0f0d0bf6190e2aaaf1e6aaa1cff070f6488f31ed0e55491c34d248c10ec35fd54e24b5554751315a4757f0d31c9c20d4a20d5e2574b4343490e48cf57ab715e25c8f22d86c516e2b9164792b2fd2e47496cbd2241497a567fd2cd220b2b15a52e5679cbd0e0de2ba2c8f14979a564d6aa8761bbd4309))))))
(br 96
(br 130
(k 9 16 0x13328c51c4d39051bdd1345d1599cc41569f4e5eb2121210243cbc909ec9ca1264a7dea2129cccd7225d6f22667565863d4b92bc899ec7aa122849d5ccbc484877a8a157884a62acd5d729f06d44a5eab9eec331cd484a624e49e8ab7ac24da13a14a8555c9429e22686834e839a2556f543642112f54c4509eb0951894994bf10a4c416507394ebd442841ca54ad108f25d4a20d3ab908f25d561566d53884a62755193d4c484a6290bd45f957254fa24aa4a484cf531052c36726d19244e52103314f61243673331351871f94a7215b133d612a32622961a7ac84e3270ab27e7a5085565287568ad21c4c5211b542519a5fe28c86ce44e95709086a5c9f5684f956632ed3b217a898c3498a7b09263291064588347883253334b9a490a6284a7d4a28ca52b4939ee2533343a849393936aad86083572624c54221d4a2529ca5d5a21b294e45fa1b314eccd72ef24a4842063f29569a244c8fca5722b444a5217e9d0bf438d14bab5733314749d728398bf456851a25fe2acad7a892a267aa255e08b40a5c45a85722728f21a49dea95a2c4c4a145836a3ca31dd0622c88a7243642592052f2f528891095090212f1b22e93aad12af0979ca12a51024588b13140aacce284892052eb94fb1492a1a30eb221aad314619fe8915668d66622b42857621d5aff043b447756b0c7b8ce438c54351619c56cc5023fd1321b313b84392ef32b493a0da2a522620cad1de1aaf948ff24e578909a55a49caf3fd13250ffa1c367244c51dff5710d938d11de273327a8fa4afd1fa25a5b628f33f4494b68143443b46673124a8690d2dce5728d)
(br 100
(k 8 15 0x12f4c497a432526292c7456935988aaab525405318d92f2365212e51d7e1a2346d10d4b95733156fd3e9354a48a87d9acc418c895187ed2d4e3f52755c9523130519d6aa28c43a8456c4c41c875087118cfb311570108b3ec366a215552028695a21b2f2448da1a8750cd5df0908d89831cd60e127519fb5547c40c4d5a14707040a24a151a34fd243279292511b292ae0209f56c9c196be8d86abc25313aa9de44d2b3bd5a235273be624561a2bf210fda192198afc50dfa1bd1aa392bfc8988928c3e6267ba45568693127c9ca62a315548d172a31355a1b353885f947312267b947092663dd2220546424daab146ff092369470d93886a7c4f92e48aaddef5)
(br 95
(k 9 13 0xff44c8ea6290bd47c840c4e535509f3c87fa1c36ae54228d014a48ea26f91f309aa89d13a2255a7314694a127c9f47fa0e13af53feae870a145cda28443a76aeb931cd49aa7a18c2aa1535868b92929ea96024d490cf41b52128cc7490f3317a909212a3969314a44593f0915780823d4b1d27e126d1fe3fcf59a8409a49f84a8eab271335d956203235293124f29406a61ff2b2561ff0993d544c52799a423fd472334856a1c28c86a5d5af510d43898ca493aab0d4ba94275162b4a54bae65e032c9e1aa525e2426593a46f522a91a22b94fbbc474f95589d438a72ac98a74ad7f8aaa74ab1123c9494c53a9f5c93d4c4262b94a52e27d0f4b1298089f5ccb54afd0a321e261a35921a13a47e4353434d34910e93931409014353144cee3cc3392f21202a368ca54a4d4a18d1a5ca495a4a2b66af923a28cd2156fd28cfa0ce5d9472952d248ea520d32115656bf45da8e9222d33317f891cc425c8999c7323a8b9482f91d2b8aaa511d2f845338ab2545663330ab9291347ca5969a1c9483cd5f210f3d2af35809b49689ec0531529632629d22eab8cf4b15620d013693f1f929318a88fc053123ef99abf5728d)
(br 145
(k 9 15 0x912e48730c4d53d4893551a42244a33889aa8c5687d404cb6786898a1251a430d7ac9c2aa52c6c52ca4b980bf4b393d484aaa464e29435d3d275c90d7abbc2049f488779ac7953c48613275283b9ac35a7d7224301434f557b147f8fd3bd8649c3d53e49cc58e9876924efd0af2e4f54f8999c4ef3f586799e9313d4af127a98514b63aa524e7e9dec3908245099395f53062cb5131d0c557a7c4084c4ce81244e20da68a951e1e4fa49cef44b0d46ab0c394a125c857cbd4f1fe43d5d17172147095790f073197555497a43351292e4c73d10a2d32f28e6b0d12f9a85cc05299ec1e4e3fc43b0c26a91938975ccbc22298a526721a94a1d86a30856189f25d4b217784fa4486a7a4bcf222c3ca5e42a51161e52eb9084c34b99794640642af62a84578af25d72294c312eb90a7ae4c32d8a50cab97e92924e4bae5233d3590d09fa7ae44f5232726a8a8b95295a19d56c32bc57bfcf2079cf5355cc041733580a1b273fc3fd5a4d47ea6b255c8790922b8b6b927b2952cc50e0daa4a6b01203270718091f9cc7493894a950e0cea50cf2520eabcd587310ad98843ab672ff519010d252a0295a84939fe4ad4a57b149a8d13bd4a2958b310d64395e619fe93c36428d)
(k 8 13 0x45d012365c93a44d4f4391b275470717244d3d848874f44ae6a4291c8348880cd5472715e49d073589f898a52be42252c3262ff245461278093183a2c3e5355ca7cd143a341730749e5e909090ceff0de809093ab0d4605b5ca7c94883cd572c30aaa032961a8d0eef11a0da8f5284f90745c6cff5789f23c8b20c4f9076316d72c50ea2e54a2628915e52c045194ad122627e3eb946821d420cb5351c24406a694a94f526aa9915294f597ae5de2431b27a89ca446e02899eaaf112a30ef3d513359633d4f2b962a5c898f58b891142a38384d626910893d612a39385b1a2809e44ec4c8f8d14ea8c928a152c851a123013445789741c68a6b27489fe891133294ab97e85b3d4295fa25d227a9e43d4ff93a8c4bc85de05b5c9fe7a9e4404da1eab94fc4c3d51d578972354b2123a7fa8d8aab)))))
(br 87
(br 100
(k 9 15 0xc52b45c98b070b3251721471546bd47a848e72f5428414a39caa3252730d4e856c150715a49e0b250b99ac4dfa1ea86cd45c9ea869fe128120e13292a34ad20e851b62a5153a10642b145b98b1315b0d05bcceaa62a6b0784a84196264d527838fd53c97a6b6114b9ac1c4d6c3135c90911b84c1c1961313629352052f0c551ce444ee2f99294b50d3508d89897c1ca9c4e5a8118a41e960da35ae65e7bce422f3549cc5a79274d6262dc5cb165f090b99785ccd626f97aa444283593549cc75f568812ac0c75f42902ad23ab6a258a24e9d2144ea8aa58b724e5bd26bead10216f5f328b712e5749d1211a40a4f5f56b163e274516962debe650fd49cb74292d52c3b96e93d7d3a8904f956554487746cff48b144e9fe24e97d7e8aad9282debe8d2745b91a629dc9184b91a3bafa86ad86c84979157a89d86848bd51d83886a4a4890b450f548cb428e4a8688e95aa38f92542ce486a4b2193886ab44b50a8a88fa1642990da23e92d150aa108aa8418c7b3d65a7d898a192889a42ab8fa456e2449d41c2728ea75462ac96a5e0a90c7c93a6696c4dfad118a3d51b25e8fd150a21d13226793d9451071fe6a4d58b4b1325690a5b89ad2c56d158b2f849454940f2650ab4ba2ab4b694749d2f3296d28e97a4e654b450e6a1951b4ba2a144688511a7956b16424d52948407b4bae4ab9ac4c4195691a8dfb01)
(k 9 15 0x1f2f527a929272de0e05bc7d233d41df2a11aa4a51b80894a443ca0f010ab83a2690c2542c508748a122dcc5888a7a7ab0a463e11a7e994204f2c58088d122b706d27c8d20522c57a8165aa4aa442027ca463f632020f9405392cd9c89d554348bd5561228494f88994848f99e909b0c7c49d227cc941e49aa1ccb0116158e8aa492fa8883a796347501a583692ab73168f0750ae43689921d2249c244b9356cef544c5c92b1f5b91323a355722452b1f7e86aa64a5044bf63a41a543551d8388fa8c7f9389cc1c256731f7ea748391741d1f7e9551f54312b1f5b8496cf771649ca531f93a455623e912264760e2464e7f0428f3455d9293e444e527cb55222463ab750b4412146ab60214623643014c92724e1e69f015083c88d9489c9e4a30f3216ac041e60229f019090129636a1a5566b0748612a1629113fd152229d18a11f32a0ea197c247a8a9cf5114260e4a63e1394687ace5aa7912546a1e02912221aa46a451129f019ebf57214f909644860286942851398f89cc7d56fd68c8c08725e3efd13aa111350c2424e3fa75093f62686c45722ec4a627150a5869761a47956c8447cd21e55a23e975cbf5a305))
(br 93
(br 100
(k 9 14 0x143292041ed6e9d3f40bf4fcc4a2c0532508409239acc50d4ec244f89f468a2c04d1455214c8afc852a1f4951fa46b453a26a99274515330107d1953249d554ec361287041add32435460bf14f2fe428798a5410325a8840cacbf989f4a88f79c9fa3f48d43b453a28aa8a7509109958a317e8b989a542ff022a7143a8d1a4b5154a9151ff2d12349e1b094cbd4196262760e4ad071133dd02204838ee9d9a9f47789d83a566244c7f84853a4793a54938655b89d83a864a57d2744c3f8de4bc6c3f626811663dd42ff24e438ee9d688b3286a316651bfdea912267b84d5228d4383fa452a4548aa0f350b653cd72f15fa895396c4c7eafc489017e94544ca2afd05849f424f3948a553e25a84a268390792a454241c344bf459064c4f626b071232531c9c11c77489425553143443c95a28d084afd1626268c9d2eef12268bf53ab9)
(k 9 14 0x2953248c043e522d50ef2dd274c899276262524ec4d0e44d2711332add22d10f52c31346852c04d13d64e0d1a7aa7137e8889b47922d6777ae4848ff4a49ec247fbe5222dd4a2647912744e527ca45a21b449e7a49d064bd8c488feb311a445259392f7796c222ef3d91a9d5ca84939ea49daa2b4d53d61224f013d4424909214f5232780b55322032710d93c2542244f5284fd24e438a310e9d7a93d0d32121dfe8d6893529e868919e891b3c9cfd1074a81fe0f2f9a89789d4ac1e4ea11317e83b89749cd643a4421d227fbf67a0874ecc496c065e8d5cc8c1277aa1b0924e84c053212d7aa64a11321de993e8d53f4aca528d43a75a24d499935a2a7499a8b0920223662fd1a2a8877cc4d1444f209f938db512220e2752648d68d153a3bc88c9e12202388c29f2629d7ed54529323bcc213f11354f2369010fa610c2a57e8938db454cc88a62fd4ecb572bf14a848b7234fd07956a1c21d5a1a542ff3d5a24444c5de68c545089f54e4e1634bcbd3349ddf092120ef49e1a9ad1477cce623be229d04bc4e226888325c8d09f20c875f8ee9d98bf57305))
(k 8 12 0x142476224451d11d3fc5662b93444ad729893550c245e93113188afc98a2216f1db0a4aa15c879b0c256ef5ca5cbf68cb43d495a847aa570929286a4b11046ccc7fa1a4e0c72b77cc573050ef56882bbd723fd090ef1fc8d98ae57e1273be627d12a9155856c84a4a848484250f5f90c348285f9f51625aa59ec8b0fe4898d2b315bb2450a465f8bf2857a1094893250cb5056293912e7791a910c356c145255a439232ad2204a9ab2348905569e45fbe586fd68909252234c590a12344c596c4c7f8bd314ad2fe130d2724be122630982898a34ab11ab33165af5202688812755a5989392d89b44c54891f122c50438d2ad40923257fbf592a3))))))
(br 119
(br 100
(br 93
(k 9 15 0xb5989314964295125908835b90560a844c8ff31c4ace50a262955a98234bd49c97e828042a558f078ecb4c17a8214839eb2d508a4a1446d2f42d15a2266a160ca41e4b4a165a60cc6262a49928a98a1a2dd2f46d07899ee82a842634d839e64cd2f60afe127d10641e4a7a82aec32d0ff166c720eab7ace441c845b8b74188eadc2165b0755cc52a03de0e8596d8525304828b730479a0e5d0ab4aa165b312367989ad560f0916e41582428b792c85420bb2d4bd0525b13226a2bdc255258d8157435ba563b3911346c05d55add2b1d96cc44187b4a855a5483988d60832ea4ab7215432168a444e96610a5ba44838c75b89d5fcc48ea370116e5f827cce5bc96bf214a8aaca433c9484a42256329ee527fb04a78772fe42f3032d564e7bc6c0579995593a0e528dc1d42cd27251c4aaacf60bf3f913334f72d19a4056a9693584cbc94a729a89531cb596823c9c9719ac7aac6d3249c4bc6de63444cc051b44dfab9)
(br 85
(k 8 11 0xb7989f49117e689013161220e84a85012264e63ad13e8a1254116b74ab4522a911da1880ae5fa4244aa4425cf74cae484a0290ab6361317b9fc7aa62849ce0e2635301072d98a55231d5bad4909053ea3a0faad8481ee5a4b56e9516a84ab5ea0cab71ef0711d5b91d83a541ef1d83bd40b72767b98cb52a90c942724765ab74aa0a2de42d148b1c568bf2b6122625fc243dca73d8fd4bc4cfa1f44fa2690c94899078488341e6290a85221325087bcc53948d4c5a9229f1ee1b60a899edeac1)
(k 9 16 0x5095a86c24f5095c255a3049d2446b53b1c7f8a7405ea4acad31612b533486882cac9534552484f521b09569055c93948490c24909ea5ca12c720a41612112c77ab054e7b24e84a266692744e0a4248ea12c7226254b72b63ab52122de3a264b75fb343f4ad19a31e1b2f2268d948cd9286295b09142cd90828896991eead1524056b070b9434c725ade3b5f0c554972428b917291226bd1231d4c8c716d6e334b72e468aa4f72d9d8a92b466ca44a94268890c4caac255a9d0b76691d2b56ab9090d7d9a688cd4154e2dc4cd7d72c79585ab145499aa10c54bae431cb51a256a5e5e424b589898d3c539426f66d546898a314ad84848aa4b58988e95ab55c86396f01284948b780ae59b5f8da4c484f78d945245218986295b2943462887aac6e1246c569edfe0e24cae43cd4e83cec539071cd0e7bc6d6a19d073cc5b9e65b0ce19de64a60e2e45b5bcec92a4223b0916e83cb6761127aca6967b1552432529691cc4ca4841ce9691cc439c051210a6b131919ccaa935a59ee0f1b669090b73f63e29c956691f7ad2c91a3a194264b633a24ad9087aa4a914c52196a133b19a52cd6254913f89924a911ad0e21d261134353c979012a49166d544c50166d2cf71b63acc5b8629a31d062cacbf80a1b090fd5f94352450d7f2568bfd521eb0d1018ea1ab9091628873dd723150b1b08e9c57280bf48690d7a8c5436123d4b98090d90bcc46e62868ff46c7f9eb0d4a90d46d8ab75a8bf2e4485665ca02fd044c852359bcc3f4995c901539312628959c6c28659c96421524aca4b91671b80895c7429c99a5c6e62b766816b01436122634b0d3057f92140490a525563731121524cb256690d7aa9c90a123365214321235fe4ed43424f586afd828b)))
(br 130
(br 96
(k 9 15 0x893447aab443889a44874e8f32aab0a45fea109f4891231c79bfd1ac518e2e53e252a11139498ead1e6b94389f2449c9b54ec30a74e85095b093365263863cc5e6830a12ae7b8ce9f0671b522a7618a13147fa5c41902204ff30d22a71ea629a2c7519ac10f09336520d2f56380de8fab8429226b5399c5393947b1d872b272519551134721294a73732d8ad3152e2747a99a8115a7ac34485314e5eac7418970dec39589cbd489344a11fe7a8a184ab4242ad7fb145c95a509391b54ec3212949fe4e5315c95a30cb9888a1bd453cc642f3a59ec98a4a2aa914e65e998f5266b93cd2e5f893a128d0a594a1a69418f51ea98a12a1212122d10e6c50e68398ca47a931509a2ff27a98ae69612144b35090a116e89669872906d53921688a6c850950bfc9889cc54c52d95f315234889c95798c566618b394c462c456ab995a2c848f59c909568849b5222b451cad90a7239bd421288a25393a95ab90ad9396e638f5344da913d90916e8492956a9498a7256ae442506689425ca451a3144490950a443ca4250e7247d2744e12f51279c8a1cc5391031162ae53e29c9f1a2912b431e56569ec93a3c284d14888f1dca731e569c9b586ab1097a9150c355a1b1115321133aa93398c24aaa1b29509212aa899ff29143489fe0f634d0deb3925623e7a4cc204ce379333d90727aac255a3d447b0c98bfc899fe61ca5a24f4434ef294e49588f89d7c22c8f338ee49d134bccd72bb)
(k 9 14 0x18ec33fc4e4697f8f361c3427d4a7f9392b52b61b1412b33bfde63fcc7928fd62b342941747b94a44c35d852d249f13a869a48691ec35a82ad4ac5252958c53d97655c4c508a118ea2ab6922ad8ac354c4416ef55a897d8497add5a12b47ad4568b795b1d8a2aa2225ba4ab49089731c4faae22c55485a97a628b52f4c5b08bf5d8bb5b87b0695a9872b292bb56cbc5a9554c5495d8bb11eb595c44242ffa4890a52cd9886197ecd2d656f350c24b0a721568d1ed222a49d16e915684eb1c48942a90bacd799494f45d99b6127a8fa45fa49d2b1863d9772f0509232b14248acc8b97adc18e1c56b619592b4f64ef3848c717ecd06513b2b6384585b469153da849f66bcc6184ed2c973d9234589f559335dbf66205bcad164b43da5c4acf6ab6287b3cd232961fc5b84cbca3909abcae92a914b4f84faac459574f9872b478c3292ab5692711661cade6b514f2b49752cf653c34d24a492e7b2961e692c395b1c5691e2872d10d2d97f2f0ce63cac2b4bfaac9c822fc3cca43f4b26387b84cbcab96a25d8f2ba4aee22b911e94891558a30a335b0c539721e55a7b0c35295b2b1113caad8e0c75686b79b0c5c82da96ad619e67b18652479c45723cdfe8b07fb1c3ce9288ae5262e4ff45888ae4444f2c761cac5b87b11195a42b73a86396f253f522ab54894c54fd0f3242ad34bfc28642f512a55879569211dd273dd42c3159908a1a272d3de52910b78981f692c761823cd23ed25fea90a9888ab7e9112931556ae576d1))
(br 145
(br 85
(k 8 12 0x889aab9079808b930e22b506aa5dea939862e4f530cf2c11724887ec045cc456a9505aae62225298a94b93d582f71fe2033d16b3114a48c869e23a912e49ea42c15390134429c6b80ad453cd6c19398e122a930525183312e5ef1b0d1404a2a56c30b26a8e2b908b4a9ee9154871254f71223dc6ad2d731111b2aaa5a2d2a0e21bc857acf47ad2cf3015a88092d4e5a2953dd8e1274e4e27a8b93d6967907ed564ebf26224672f760c1c2731d68850d5450b558234480a3480b54485325492131da31d528d113e405396ab05ea15ac17f8f70ec2d4a9344c1838c17b9ad86a3)
(k 9 14 0xad2e4b5202a11527a8f75c99ab3166f31ea3d4ea142c131522568f580860bd460b35063d566a30f75c952204b9354b513e53b05868383d5aac10b966acde6252c10d560bd44a4d5808d560b343054ec3182ff519ac2846ac056a29c991a48d09752b55822fc29de6b51fa6a9e6cd2225cb1c0b9969ab114056a25b0166c1d673b1015a8cd638d531d82066b1d6a8f0b1c1d525a89492290a84b5609ad872b1fe6696a335423048eb448eab452932404eac51a26285698a971fe66a3ca7a1d828d18a568cd80ad449d22439294059aa11d87f99a50aa468942bd0752864e7f880a859ac110166ad4d60a5c1d9b011016698eb927a8893d11e4ccc572224c72970780ad44059a83898d2deea159c6c5998a2fda220eb32fc8d883accbf6aa859a354d10774adaaa11078090750acc688c333542c50c33fda266afd5246ca2c1d110a14782551b39515e627aaaa34bf7e8d1234a16aaa46a8990ca8397efd988234cefd142d580b35721fb0716359e0e7ea3c4ad4b83a3651dfa990c58d8f335692354f395a1b210c51124acf5314888da1a6aa854a256a12458620ed52647ba3c8d89f13e993560f4b2964767af35cc447a9862a59a8692b1e6978599fb07a592b9ca65721123ca949120ecd14b9e9079aa72b96a829c6593a0f5513153a0f4b8dc056a1a262c84b52fc8d0ce79a425fb5498a4208f29ec6a516ab99e883a859b1b27a988a3b3898b4498ae42e65ef53fd2e3d4ff27c2e6624e4b97acbd4e3346abd45bd3a5ccc60f4b094b354225a9cc1d6a90cad828b))
(br 150
(br 85
(k 9 14 0x42461c44f52229520e146458e69930c8da0e27b273d5074796e914ac048e93d4894216155522950c354a8622d502958f1d27e225084258e146f55aa660213e7f8f62369935657210c33d8a530e571120e23ca35287b61c0552c51222ec9496e83a46261dc529eab79090912265202893d461c1c899fe7aadd4610735c24519fe899f428e3e90a26f520212f2131e56a562927256b714a7aa77075fb04292a98e85b9327e9bc595d8591e43c93a41cfa990f21aa794a87928cd54eb1c28e836ab05ea099242d54463a16f2b80aa480b054a2a42558e548f529583012726091141cf20fa51cc74a9ed52bb6190724e83b0489adc8da42c72728aa43470f554e724e4fd356b222a4e5eabb31d331d1433d5135b9134ee0e45449d46f59c88a90744deabb31d3249d136089544cc324e89b0447d434ab1dab2948b44598957ea2249cf741c89bf43dd662dc451e1ec5fd8c458e6b316d6e20e9ea448e89548b44359132d967116a8fd46c3fc1c2d8b0a45ea7b0fd2d86d245ea8f5d91108e1ad2e4ed117bc6c59c1ca1a0ed51079893d8085b88a3d6a51d272369da5c8f848add07a59e483afc4b9ea236972dc4d82b9)
(br 95
(k 8 13 0x4a553608aac453e0f52e52f2f41e021fe50a5c4a4ff34adc6a8d54b8d5839ade74b1821a2b715584a6268c1c2d5731122268b563a26416b2f5cb0445c1c59ade022d45a8b52a4d70779cec84952798509e7090a15ac44c1186d14e816a9945c1cc1093a2c52d17075ac45723cc90adc90b05fe173110a5688f750c85ab2b1427a9fe3cc84a8c3e8ff50a659a2044ca74215320f33ea653af5689311ea595533ea748a88aa859a2854b290799467d4bbfd8227ca522216c9d978a19fc9da2c286f53fa4e0e9913a49d3e22b2f4bb0572bb)
(br 80
(k 9 14 0x3553e2dc88b5441cd554880c1d9a7b59888a1280cbc4456707458cd424ff21241c65356229120e4450798d1c41d9a618c12d4c332c054644421cc3b0c24849ea61ca43d642d5242ff79d2c1aac12d506458b93344064a5c9076296e12e916aaa44850197897a0e9923cb78e9aab5499073540f642c250183b34474d583ad5673b19a7f84bc85aa1aa88ae490b04799452e60e445aab5458b93343fc8f6296e5c9216aaa4242ff799114796e445aab54986723c2a4cd33bcca38b5afc1d872b17a608335274fb04669eeb912b88a6280ad5162e45cb34355225e8cd629015caa4099a796c95a26a7a5e222dc9980ad526444a7bcc50d6e5ac748e894a9b0766c054644448a2298ae4276cd83c05671b1522748f488995288f6188da460244d018487aa42264918dc04978f579847d7c34a0e0f090b72748f4888f61c456a4a51b05d216530707ac9de65353b274aaca60f0966894a94c3424368b0ca66642529489eb131014a52241e66cd20e2f5014a509329eaa316e4187fa94f54bc85824548523a9090749cb0a8b1394a44ac9ee9087bc1c2143da7411ec29183c4e52f51073cca2c44f25488541c1bd466090b1394b0da211e1227b2ec1c2ce12202b58d8334fe1fd6a3691e0e99075254f711066a3c84bd48e2d92f4bb0572bb)
(k 9 16 0x4ad135d912bd2a45b84063699236915183d9326a9ac84a568b05b24c8da7d12a35484ae36a51ea899fe2027d29490a4636a360b145188b1ea89a36a36088f1eca314ac108da8d2228d4ac55488b20c51c74a5a569dbd447637135b8b71fa609329d226255135ba449491a4e63af55db44898fd3593d2034f16f138d911354b795888c051d52c57d4b80c6d2b4589d13a3dbf4344fa35a641ee26274a597b0444cf68f5dae42633b14679d2e121aa8dcf62251d3b4bc9da5e917a88922221d1e8d98e91808ff1231123a2eea62966b132bb6388ea44cd8dc052a46c476369928c2dc6391f073cd230915261845a3c20e5635b1c1ad331b48c4466986958a9bd53209325cd68508b978a966a3c97a429948c044591b3fd46c16281d49188a032f41c83cac88a031b10197a0e12f3b52e22554a5cc44b90f018da2c8385b978879d94b4589f21e36b302d9fc8b2f96625cd6bb126458a5a7c973589f59b5410135a369745b042ce3630e5616c40a5d1641c3ba0f312be4bc04af93b2d92f115da3d72b5))))
(br 95
(k 9 14 0x44c5cc5497c2497c85111824a61230e22186a930642ad1825a9aa485091ab29668c13542d6632f4a43558213283cc56b115c9fe20e5baa4222b9426ae3fe42c15588b16a569ab5761cac094a8e62c18a8f52e43e8d6c125694a842848d5193526b2966cc6124a494c24b910e95b0e222d498b344c52b66a84a4a4aa913ad10cd4c4f541b0642f31821664a542892a59a0a355b045492b5ab0c6096ab9888306aed54ac2056a20552948b51eac1142cd6acbe430122a3cd523ccd56688b08b2ed9a4556a9911d66bcc978bb8e8bb89bf6622a45484c972bb7ec742531d548ff1fab95dc55a22a49488b4ed52cd16b0d07eae4cd5d85cad41cd525c8a16ab36771d808b913249d72fd2d228a2972f4adaac33c90d4c8992744bd328b1764588ba59e6795cad48985b94638d154a4a4ab24e8b4ad862ecf322c95c5445a4efd5caa62213baba5e3364b010d20591f4814c8b55ccbe2a13ebb2ae27310a3898a3177338a834bfc5593b49d76a517679ae61b290a33e94a2ac9d92f49dfa5aa2d73116085a845a748166893c0552252cd23ab550c1c2ee660a916a99808cd0feb550c76760c350ad424d42cd95bcc2dc94b15521274ad02a11e6b95ac441ff274ad2934822eaf2b0409076b9ac9d3e086c1e4f3b0ab2770793cd45d88b369472946b061355)
(k 9 15 0xf50538ee79558539e44b9ad16b9097c55ea1868d9ff155098a4bc4be56c11561c517071665584d60e8b16d3e4bd86fd5ccc42854f9783cd1661a86562dd074be620ab98a57078983fe72a3156b70c35095a5c8b935cbe3e1073884bd5443acd3222d82b9166ad1075492214641d173560b144ae8a5566aa118a06b4c98a8d4bc9f459461224fa14a326567318dc249c861ce451cc43066228e126b9786b22cb318a539665cce4264d62249945967311394c53d41d4e55844a9c469ab0759cee37010a131636122c52856e0ed5a3d4ad285e6122951aaa125e2449f8d946c51fe16d8616cff1667384ab55250c31e5ef508b6189f28e3630dfe6aa8428ca21da86ad1ea7fb15823f463b054328cf313550b545195a2b5aa264793058f2f0a7668a75188959852a5e771b80c8453d3d5c8849866acf64208b5cd85551395c8b94255b4917221cc761c065e41c45957090a945ae41dd16639e6c3958b322c41a04950830969140566294838e24cae5172f23651916558ab27a5dd4795a0e8b5ca7c4065e51b0e6311))))))
(br 95
(br 93
(br 131
(k 9 14 0x8d40952c108196b4498a52c908344c9da8eaa2a48aa8e9220c7f649ab092ee18268ccede1fcb55144e982549015aa0460ab6be1926aa6486a74a906b1960249ce2b511a234f9356aaad84a1c3561214593ad6025088d4344552a42aad922acd52145594247533150d525af99395146a75a24c4998fa2b47ca750f3510e3547ca74ca0e349abc9d82f507f509491534580931425e2544849fb0124a84bc5aa43c525aa38a1c424e2a3202354f1a487d2850d949b41acf1436929f13e4250e4050d35aa582a504d4a8f51eaf90e221c714ac45321464c53a7d0a327d1a52c044c9494d4f94ebd58212aa309f4c86724e834aaac4c52a9d648102714cc950113199935959634c6861fe76957885193f271022acf14589920469479c44c895479e25585acbd027f03fca59244c1fe2749848aaa9329516028d50b34988f9405613c5319a9354c6b23f4c13c52d22245854a1d824c5e3579e841c3478a3c849099a8c12d5354264e18d52812221528723d82ad0b555e6a7ecc6920d14c53b271e247a62fd0fa5087f3cc4347aa423d0d40a027888150a6335a292f25b3325f3d26a1530f1b502569f43487f277154ae5a78a3c4ee521b443aa49d4264678c343f845cd41fd9a54c9502a110e30846ccd1613b23248a5334335332d0e2f13f9237ecc6a24547c88ad643cd46230f23a2631d44656264c13562b2d145888f99aa5a98bc686b9)
(br 137
(k 8 14 0xd51313e62b430b9568b54c8b9424c12d4e2344b92d4ad354c14685a95b2915556ae44253256887d55830d549310adaaa62b9355fb2f2222126096ab90ad5c9fc5c9a260a365e0166a2544c17cd55535ccbcaad3dfa970571fe5e146c13552f9a8f9444c1a1847a045cab5521435cd44668775c8fac17e8689727f1aa60cd47faa468aa6fd9685cab4c128c689925c9834354e0b17068b54a996bdc5c9aa8690147817c8326b5351b0447bf47cc945c816eaab9326623e509508a31b4434969f60820cceb90cecd1aa568995a982878089d215a32f1295c8c13f52164905689f3433283e6226ad7e5727)
(k 9 14 0x6a823582a11662151ea91314e86911e8d54a1e4aff1fa3064e5de8623446a3d5208d2a93f49ee68f1fb311fa3f50f2188779d0d3a1832708f92a22235829d1278886723c82a1d82a995ae424b2760860a0e1213a992a4c908d54bcc46b04d51aa798f197c250e264f12a410f2510e7ba0e528492525eaba8646d264e092a932f439467d54b054a44484b5491a1ef313a0f360a350e7bd0c304f197878cbd2e3553111ac11321f582f1abcd4344f14450e21cf71e3254451e5684788d4e9dc4ed4f7990fa194f9791125e9dbc6ae8760aa488888ad5094c9314455a103096a8318d75743c356526d60c9d730d0b57988512142b04ad06b19532b5979276a838aa40d68754a65113ccfd09d95e4608d33c9d562a5e20db2786b04a89fa55435b064ed55293f182459634b8a2cd50f2f098aaa65978a93f4c1abc9c848878b597a1d1a2b44ed0ec114543bcd527e9251955793d9c354fe3686acd488cb56a7e879aa421cdac122efd3c460aa323ab82365f1d48c569aa60c5c8495a6a983270d68bbf4cb4f0d5a2884d4456982a9b393510f46b044c982f115a26a8760aa6ae444d593cad7208797d9c48d43571466ac5c57d2148d0fab90e494d58ba348b8a5324b997bf4929255c9aa4248514ac1354648a560bf45cc94ca2e43554ac1111338b923d82a1ab85cc44d595c9d9b011925c8c9799aa3e501345211925cd44909095c92d485a2d5101425219da9ef3468235e6c91e6b92023350940572d515548cab95720e2e63a7b066a5242143e8d6479c69357095688d12e501b58d108f80a92c1abb54968689aeceb9c964e2b490b543696a2b5f2b90996690a285e6c90d521e428a90f21ef33553ad10909f265939551357ca430f38b0686f5)))
(br 85
(br 102
(k 9 14 0x424262997ebe47ebc419c33be6563e5298787316ca98e92520ca74fb0428e2e7b884c164e11182c9c828f9486beb79587e9826728c8895260972b70f788cb63a1fb311ab090714c56ef923e8ba4e3e69e1471749d3ec1aa83158321878a1085254a398adc49cce0ca4fc9d464856f253f593130d57c8b73557249c8b896a658a0da51dc4206135593a7c4c9350ce817cc3d8226498adc28cb7a99274f9f2c164bd46098a5c9f225a99b1450c9e221ea99304a11fab99892549de21eac13c4f90f5314a18491749de245c4c6af1f7ca7eaa49c2229497e6642493bc4da8b1e23e450c24f1368f93c68a6711a7c9fe561c4444e2a908b62b04388fd1fe62b904933916424da425460b311425313fa863a3040ce8160be42a52a5c8c162943111f22932788a4a1027394bc61e132f5132b912d4a52578a544289f409533fa841ce66142810ea95518a13fcc5930711f4791f4ec889826acacce10f42b0444e7efd5389294f6a9fc9fbf47eadaa38b9454f44a90264953250a938c44324ca11a5c992653394efd9393d24b310e71f27a98c9c4688d256ba3f6633f2264fe633b1215165a87cad6e07f1c67aa2c9c1fea21526722e8b2b1239e8a12e4a9a2d4c22c7f958a3968429fc7cb14fd98d2c3f8852848d0c14951aa9358a8a5af924a8d40cee0f01)
(br 96
(k 9 15 0xf90d1436871d10620e1a31555276a5a9caaa0e0e2248396e8520e8d80c243a906275163e5024c4b723a4766243e4227e5ac54c8810f9a1a4c20e124b5f29d25a848f264a14e6f5056d5df229e1a2b4c9081234cf2b071a48a3aaa9683127316aea7838672b44ae530f12550e1a525a31d0a718b498fa4af97f91d03ba663a64cc509062cee3a9291d47e6a96a4e12d83a0d4387be5ea109468c92348ebfca7b49fa8799c3e55a19e1e0c6ff153158ea8e267d21e14f2320f3b80894ab47aa270f0f2214799493254c06a613250cf2c51323c8851e61a39adc3cbf48385525271a18f50b30d5b9fa6d0c52dd32d10d64050a58caa9e27147aa63a21b1d21a62cac95c0418b573f63a2dcc595890c34f544e1e2de0277083948c54cb45aa15b3115b4940420e89cac95b44ce4948fb150d296d141877568688da394ae032909599da223c6b80aa44f438d55498390780c251aa511a5492547439917313888b19c78c75a222dea27f2544c16f0d9f8b78f886ade57572d89f0be4a4cf2b16e5b046a7cd1204ce459054c4922d9c42b612f599880ca4a1c749fa8635903250ce4fa03351525b96c3e66a1ab2b94a4a20f578e9c44fa3a80bd4da1c436a34b716c4f9074051f4699c235022360a8b8783563b1f0ad9aa3a98c1c4685b4486723d3f1327a23c5b88d33c7e7e29c659a8652953598c05fab9)
(k 8 14 0x44d253d461a8452986f10ad21278c1cb73f4fac9286938c3839fa1131d49c49e0ec36ab4422707848ff265fa14a61c3c9f187017889928430e02f16a8529ea41d870f1313c9324487961892a95e31d14b01688f564a8c475fe12747c054a484f1405863dd0908f8ea9440546c3888c322313187017e839c24445018ea9451533b690943d1dab86f10a6795b0e0e41c7e96e22709839f592414878a4bf439ade3aff10749501a988f99d1a2647112baa86746aa22548923de32525b1113aa8a5b078ea94339275188b28c9591a6783b0da21e31d27c4ae4f01038a963a80c444fa3a80845cac509e29f1170f38c1c8793e11b1f41d1333a02fd1f24694312a528eb738e9293e482a52d11f311958a52547580add72a9)))
(br 69
(br 149
(k 9 13 0x44488b5572b51094c96e2e622a915212788a5eb94c8939eeb947bc42aea78488d2a4a72ddfe49c4eaa498a128d2dd72c10b7215525a886d5c97ad5826a849d6ad56185baa45b91a4d61ec1132235824d5276aad57216b2f11e2a4c5609ab572dc889ab2766c0449449d3ad5788349055bbfc0d231a54752356eb930d520674694e49505548879a47d5bbfc53a4e4c50d4688d1d55229682d5d0f5bae582d10c10509c4a7405821c5015aa1e121b44058a15550c249aa4ef138ad488945689452d5e221280d149d21e3168a5abc4e2a9618266632d24a4ce6af10a13892346a6687b0449c5f19e8a878672a8c128a6340850cd586a908d0be554c91e26b3128a78a976138ad5723e5013c41732d88a5278ccc286127c8c580925789b43c53a2e5320ea62a05521027117278a65427f1113e5014788f10680a0652285016a828662715c92778ad59b07)
(br 131
(k 8 13 0x24af910709444a1ae4999312e33d93bc45496a2629ab05ea0991fa9f92bc4f966a135502a4a13f9fa18aa7284a9a2b34a2ad65e2153d1fa5496b3593c04a2a6a49c50973350c5a2ad43890a214719aaa586404c17ac3c0b59898a9f038b14e71d0a939c06121317ca02b50f94e9aac17a89d424f13e4508a7628c53f6623c64a9f1314e9ab1d062a84a9409e2285ab0166896a3b4325e9aa5a7d111a1a1e80954549f284a1e80a0460925454e29a96a7e8fd808cd304fd2d63b315cd2c305ea16ec109992bc4f966896be42a502b987846b04c509639ad4d51aa5152d1424cca56af51315aae408d378d525a841bd1e38aa502544409f2c5988f929c6aa847caa4d6cd809013443d582548a9264a1669ac5a4b960894a8cb96684cb34b95acc63b3b)
(k 9 14 0x752648d4eae45cc3c50d525cb2414e5bb04a930e971d0b92d4c1938b9424849e3274f8b928c849e2b71437fb059216e6a92960ae61e1825bae46a8789115aa6446b04d51e2b75cc743c5730f0f15c9462a45cbc56e0fab726a84a3582c99dc3464890a7c97a86204ff519294c56ec96684750f25d8a4c5214264e9921e41add6a2e4a714e42573270873694687898dce4e284b527e86710975a85f5093e3e50d53b144c9726489fcb5272132f1928ecc6e626686b760bd44c62e1825bae4f5222cd30c9a952435315ba1e5e43459215091473521b45554286121aa60a1e1b3d1095a99a608a3212b5515253f5e3319384388e9fa62ad4a94b8cd424b94d4c53f54f2f1ea26454942c15c82cdfa62cbd9b17a582426797b34948f50b590b350997a1c2a4cec30c13f4b53567a1e2cd428a8cbcd584c9c3d61e1826aae62f4b16e2d5826a85bb5497ad5ea15746b041d582a9222609aab55c8674951111a284a762952c117228de2b70a19396ed566ceecf01)))
(br 149
(k 9 15 0x1c47f78a742de120871dccc6aa1b215290d0b7335cb044f9010da7bb154a0fe2da656ecd22229486c2582315e2294cd8093523572b522207962a95aa798c9252b920f093445c9a32d4144261a649aa0e2a56882d8fe8f135494fe991c572f14e823436b154a3dcb77f85bc3d724f1270c6c5529575c8c543d21979e63456e9710e5c8a762836c24368a1265a2ff2e56e5b608608b6b71077c982938a5be56e1e2d53e5fe1ab270555f281569fc56a02b784a1c3061a3547f508889ab2780a94358b6304569826ac9cc6404c14681de5e83a6427622808c220612ad3fae56a0a72db042228f11ed5938d57b9312624c5727f5bc4c142d59396e1e293a3c50bccb73fc059a931a2354d17881c5e280a956a157479a26708784929434f1529fe6b14a23a97a94ee5b96d521e688a0e9f3546abe46a83fc1de280a24798789fe0e0cf49235aaa110a5bb241fc877996e514b52ae5b96d1ea966acc798c51214d4f380a85aa24ad5031cd60eb91253564ed14e8839aaf914a4e83fa960262bc427e0e1ab2723455c6d47b14cea16684b88f93c449a880a3e4ed53cc5c9e22e4f149c1d6a040d14a2bc4d70712e3c45ca5a315e3010a725e3a888f13fe42d133bcc7f93a1ad722e49d3fab552c3)
(br 157
(br 81
(k 9 14 0x2227c8f794aa48e8f77c9aac12924184097a83868ad898812a4bd80c244358243cf368879c36124c490c352578907121789a60241d010f180c2483bce5e44c25d52c58e90d1e6d116e62c05aaa522e112508c94a97b31212788f39783fcbd9243cc97ca060e2848924ea8a54a915293a0602cd1e680881608691e5a2648c120279b4440982c90da40c265e344c98e864880a056a7f192609c4a2a52c57c8a1344314b768902c16abd47985b953550832a4c552bc61a192b71925e89959b15ea0b35b896a3d524358aa510993b36021671d21a80aa4496a62ce3ac5a7866c94304f7929aac514e2947d4baa6265b1ee11ac9182304f778a947995a25cf741860d554f098691d20c46b04c50a946902ad18ac90813c4e2a48a9539f484911548716091d182f368862bcde2a51e27c8f179899284c111238aa63a49492bc42851b2964b360e18a50bcc56a3af91f24c902c10998e9e6d11023fc66a04e26284a60ecd46b25ea204bd0d246aa429b1740b544095307182f520e2f64e2ccbd1b58a45c84a5c4692e2bd9c3796d2bc1d52a50d58b896aa45492d40d460e494d5152425030793b36026b)
(k 8 14 0x1a25c90778a745394a2951d5b8a56291ac10f55e9072353a30498bc483c054acd222609e22048d5c8b90dac13c61a212b9242c17a94f1093fc1e02b516e354f32de020b98ec4c5c9e72d20e89b241a2a52e45cade1a43e0ef14e86aa22b910997a3af10f15286b29c83848815cc1c5c9273144cc1c84ab5f2f50b798a222227c88184d555a3e498a22b98ea1f130fe6291d5b9272ddaa234c53587f314b72dc056a43cf31e65bb2416e3a8799313222799276a96f0166925404569c496a4292a5e1ea4f3446d8e8a125daab731453a02345211b4e21dc86bdc52c1c5561a974683bab4aaa9c97629ac8989729d8a434d15b96d82931aa6887cbd5011f278a5a4e87331613075a9073544ebe443de280a24798e2468671fd016aa84c9668b72b455e026721a19e0211a529fe0e6b11759e4a296028996d52b3))
(k 9 14 0x1e6274c12a63aa52e44e83bacd52c3099284b91464c56ec9668f35a88129e9329e5b98a8360bd44444bc75e61ab1d5183159b290c351c961e1fab52aec1334b32529aacea7a8e2e28cb30b93066233566fd166a916a669522d4165fac12a5720cea320de34f97c04424cd30cff5187f8c3929aaa3628970f12e4ff60a9cb31a2c3186325fea37e85a8539b58283152668e6b35bc7c608b97e8fd354ad618f759887ca47c99260bfc4e8c17fa9c929aa22292a0552445253fcd56289d1063e912d57ec5d47131728e9821e2c32e5521fa51b041e2a38eaa63e19279b34265f22e63a102f92e55a2e5e6b51461b52128e6a0a36ac758ac17a83c529b3bcc94a8c152c388830d46a70a939a5e3a24ca9304670b954a1c548a95c8a378a9c3d5096a97297a7cbc3f4a7cbd6a548fd3559a27ecd1356ac254717084d5d6a6088730c5299a61a8d5218251a9492ae454b0c306ae33946cd7ec7e0216af5262cd0f94256a425522a48ebe50166d14203095a8a5264a166b5445d1f8487ec7d2566bc60e6b))))))
(br 89
(br 120
(br 131
(k 9 15 0x19d8e9523611b23a5a8c948c591bdc405124ca36928b731462a54d2252a491bac896a36929a6caa346925152956acec1ab4348d760d580cd435aa480a4ac5a592d494fd24a4ab1486a02494a36498a8d1a2628c54a8c93164af91524c942405254387e9952ad59dabc7e91b468a92368d92896a34fd1599aaecca52891a2d312629a93b48e7b1b5a891aec33c6c51e3e8d9ec4949e12263cb5250e6368b5348f71bb292d2d28d9fb257ccec918bb2cf3b419560f633b147f95cc52a46d1105dc951a98c8deeb918a3540b55cd2e3613647352dc37a462845a94ab916b01a5aa50e32455e022ecc90af0154ad448e364067611735122a712246c0696c55185c87162c8def0912b54843daa35aa428ab1a2e568dad67a53d470ab1228b38c8deec303e58b2b8883f8c362c4462c7c236027ec8e7a0e2234aabe6771b0de0e3555155717165214fe628b97ec8e621426497351106192a33552a51485809728d0913252a80848a5572b70955cb165a142d51424ad4425692808853567a8d12a46d3b44adc21f4911248cf52a4f46ad0c6aced4580bf44ac7b4a93d5551223522c59489110ac9046a9d6a27d0a12ba5a0ca79e853ad48da4a24234d5948a4c3c4c50a917c87ecc41c4fd4091b494487164a5427a254d5a4a365211a619c612a11224a51243df25390f424e2c505591a8f14b8d9ec920918da1ef92e88d23e8dbe4e219d1747d0f11a4f9931b7eae66a5144d637570b9325561ab235d891bf4c98dd3c1fc692dd5f3f6925acfd5c9929ad2c544a8ca51a62a6b2b19294a92067b4a9280a2434ae446b26ca5244a54244cd4b76acee4acd)
(k 9 16 0xa52bc29e361ed526395f0511e2acce31cf631e62192ab1931b4adfe95083848af09110633a267309a58849fe5b8da8c58dfa2dcfd55a5616e538b929e8e5b13eab8db341dc41a266228f3b579722bcc927ab98e92548c495e68ecec9ea0a2865e9925c98b3918b3da385c96cbb262c97bc6e9e4244756eab2131b8f808329d6af343c242356a6291d54a9451d6a638f354b0c16a63a0d0f43843bce7a29d4731e0a14741bcdeeb995c346695228f1b4757248c7ec3c91b0d1d356ce2d4d52762be868fc8451e36878d53ccbb4eece1ed1b8fa1c9fa969d84a68f1b1aa2bc739fc750f45e862ac246531b8fb34ee21e8ba76af2368bae42d4a5908910e657a9d2a51c748e91d51e36878b9c748d3562ecd057c767e4a61e2be2e0b65195e8d16e45dfb1d10966b56776711d4a86ad2d1b4390951854d2d1b57846b542a8cefd08d94c6d9b1f4488f91dab8c33368f1b12a43845a12875a8b9424c36387f28e8d186c566bcc528875a98e22422c8994a128d66b5657010b9918c32e4bb32636484a38e83567661c84528996ac7445d219d8a53563b438085dc8c14a57a8e3b4b1e64796e51abe1728d3e51d7ecec122a98293b46dfe41452a8e2e29b1b177177bd3c79a764ed5e17682c5d3b5c857a8e3a23a6b08da450f54c1441bddff43928628a96a85493afd2dd722dcfd988d513a57a8e3b4b0d52dd4a20ab93fd52494a516e7ec15224eaac82a6228f21415ff1b8f8872a2c73dc20ab930e8e2a54e2e4ff7bc6c539ee5442354af7638c31870508b46986873dd52f32422a4a56388d21ea943b5656d1))
(br 100
(br 131
(k 9 15 0xbb1769528c255769dd452d2ac6885bcc52ac7038a56971b0fa3887b2ad2a62bdc5d9525a8405faa324a80aa4b58d83dd56a93e892a631b0f78a8f7a88ab344c596ca52313048a350d5d88d0814052a85095a88a59259da8c95969157ba458e12a51cb4f727231e5a7ba34969eec55abd47b92a1c44a9ee1c62a2665a910874cbf5764e53146c2acee3991321c953dcb494a62f75aae44c90e10f01399013f8c548846d427a972915d90121a44c38d2d7252e03350e644d22c55a891bdd8e53d4748c21e471b25a4350614eb3a028d91cec62a034b51c249685ca532f7e83d51b4721f2f1530d02ea451a7eae5762051d1fa87cbc569a2c707b8988d3f50eb910f9cc3676101aca266f1ef238d87aa4a8d08eb449135aa42268d314f6b924a4051a34501495524b539629259ac6e96af05cd451b9a8f52e65a26aa1848850c7a893b8da542a4fda588dbf677252a21471b4689528d6e16a31c734a9ed532d8087b2e4ab092b1d1b3d850c6d462850a8d1ee8d95752e12156a12468d95555a44a322a9293b4bc8d246aa23646c7a89c44ec3da558e28e360fe3e4e69155ade624ac96a1f471558dd0c449422a5222a4378f6b74ac745d88328ea6a930f3dcbc1428528d7648e3610651aec6b9d88d9749dc94aaa92809431073bb0cb4a4a030f3da3652cd)
(br 122
(k 8 14 0x52d3b1774f0f73d97645e77431295798e4c5015aab4334a321a48e5295ab83fd9aa12568e22a9563bcc978f73d94321d764c55f5a821c98bde86b531d5a14e812bf29434a5a76c718e18e811862a4b4a5d45222bf2931d9b251a229659e76c796ce45d8ff23ea5ca457868cbe5ac73dcf621c4c4d196b1e77435184a696872ecb510153a8c51a964b61e555293465ec710f3b8ff2868fca50e4250f63b35e68d1057988b262f7039c05053b9eead0812454ef35a8b52529151b142969da8c4050a952969d951959053dd56916382ae5a4fe4a4bc8d94c0423652639573105ecbe5215c2ea3e8398a459ab7)
(k 9 15 0xf62dae4ff1fea912d46dfea3236af16a549290f73dbfc1465b5396e7bc6d22242891fefd0f744c6c40a42ad5791542448abc84a36b524ab0adc5791b26b5148bf573130af50a6231cbb11b22b434698aaf908992b4a3314b78492112a7110e7b8ca3dc8727250e42af44a8c84939a1890d7c98d0d1a62a649c8ff44e422be6a62898bfc90abe86ad5a87fa3b392261c4a391c241d489ab612a1132264b73b82dd4287958af4949544d5b2154c3410a7eaec43d1b2de565688da1aad43aa47ea36b5898732d4c718eb73cc89976638bb236b531d0f2b10ea589aa1d6a63ab6121fabb0ba7e92b212629fa774cad5722d5250c70f74597aa442bcc9da26fd0995a8c74291323e89c6c8ba26b3cedfa890d652cc73d91347e36ad578a125263aa431cab54adc50e4a2365215e45dce5e9dbf411b2931cf346e8644c8b1733b2e6afc6d6e4fca2cbc29e97291025ccec45e862434b48d4e4be3f1b7ea241fc246872baa4c7798c70ab3f98f5f15663c3d6f2b66c0448821e4a89a447f0f3488ff42a347f9728089112f43a6626fd5d92f28cb74944c95f2dd053dd22ff1fa11595a4a9106d97bf532b96390d15a4892f14531e5e31cf74342c944288dc4c1ed472548b1444897d150a155323fd1b48851c745c98f2f80a3e4bca1a5ebb0d63dced1b89bf55e21b2f1053d823c052507d1b5330d97d1457a1a2bd8e454c59092551c744ee4a8fa567b892a567b82bfc57cf7132af868879edfe10aaf1f424c7b238ce2ba463655c4d52d1)))
(br 90
(br 128
(k 9 17 0x444889e63156d8dcac6a8a931637131114a41ec8f1b439432227b11d89c6cee3f494c444ed1d5498a475297ec6d4f3f0f645a228e9292e54e111484f6af63821499354714394e8b1fc8db1e572f1466a894b351d7e8a3898cd154489724f4d5669ea8b0918e9290e73d66c6c4a4898d853a25464c891569aaafa1c5c8e855ab48495ed50f94e529afc6d1a0c7a2c6c63ab55218ead14e2b8ef1b6283db1c94cfc5653194c6dfb1f054932c78e935263110cd559aa5cc75164749cb15355792f47455972c5227358493b4753d4c42968e3155f9dce63707046cec978b99fc7497a7309548f34bd8a1ab3b4bc8ecfdfa3ccd5424669e73f0aa1dca721d161ac9aa1e132f958424af979474b8f8bb1acba9315259a2e466b56960e643ae4f50e2c39ca2caf14b988fd9ec6c4e6aa19b4752c4cd558a1ab4b9ac260f230a9316222e4af245fa12b549fb112371f05c9eb4b3d9768dcbc2a6220f6a9978b97ed9d0e13b3d653434ac95c6c2a4c58892b8d9de8e1e68dcac7ec7c5d8a9224f53dcbd8e19a89d7c14aab428cd44d1e7f0a966b1c449fabd272889557e86111a7c9ad0a21c579ad321ccc71fcba9125e1ce8e2e4f518e39b368619b434ec8dd1cde276fd41839a55131726285954b35560a9669225c8dc559395c9fc2e58aaf12a66b1e967b83cb4908579eaa39c8893d41732b3d50e3b98e99176ad978b91c466aa43ba56c58884ad0f2f186256875ca273513bab9213d8cd95d0daa1299eb3496cec1567796c4dfa4a44a4f6af0b99c9ea4a428caa2ecbe8a8b17655a7621d1331d45959475949dd54549fb633dcb60f0f)
(k 9 15 0xcd30c2e99a414e21ec994882dbf51b98ae43d95e4c636f91058dc248d81ad231b8488dcc5f22534b2ac48a9cf788826471424f9b0a631b047d1da59de62fd096ca509b0b5418a7b46e8e2a65659cf73f4c511e2daa65a50c3f8a72dc6cbba8e7ba5c45731312f3161229c7128450cbc9594f4ad864bd572128dd3e4622e1f2114a61c45523dc6aa12a14c4314f631cf34ace291c45730d08ed0d3bb08419ec3daa5424f44c8f62ed85221aacd918a2a93630914c91321ce35f19b578791d314fd2ae1cc8b62866d5dfb2311631532454e24d5fb4b98848d0e711022634b38ae415a5bce34b98a445690a5bc438875cd2ce2a10d55c95a173610b9b0d2ce22b438ae52230cb90913895d42a90f733466cc45cd2ce21ef232365ca274b48b16120fd5ca445c8af244b99a889d54b954a84668995c8b97e88d31466922fd0c54c9fab9147a29fa2df553161313a5cc5f2224a4a26a10f68788f09a328ae7b96ae444d3227a9ca05315c8b9879c42563a6695f15d7223b237b8ad1cd1327ab906b1ce93238482c2919ea543d8ba2eec2b996aa48499a152cd2452a21291538ab1574b899391174543c2067a22e634b11e254f72d5cb16230704eab42b6430f1472d7c81ae5e83899244ad0ad90c3c83cb686f91e626435bcd22b94687994e89a42912424c93148502f92529c8994a44ca0b3948ae58af5))
(br 130
(k 8 13 0xc746e3e89b143cd9aa1095c8488986ab62aa43f59a5489d2a4e22dc4be1e79aa5420c5798c75bbd41ed2f5bc4d223cc7aa26b784862b3462bcc6383f8ab48c4d9ab718e2ee26fd988a9122244c52dd9a4acab5492f7ec4e22b914a5b850deaa3908146695694a15f2f509fc63adc1a58e8d42898d64b922615aaf1c68631d8a31c2ad8e7b5b846e3e95b1d1b2948857a2448ae5fa43446ae42ad1ba7a1a52cab18f1b8f8a292da4b1e56c30a2ca63e54443ea33f50e4a524a2c8656ff05bd45fe8688dca4de2e51a11ab755c4d52d1)
(br 135
(k 9 15 0x13a54c346ac4c514fd4747b4893b276bb4aea20f689cb4cd55889a4448b34b39494ae5e89d451a2bc912743d895354cea90f66ab3543070d5234a186c842eccd5c8a925a54b35561727f2dccd0b93d8b90f6d5186ab33aa543110d527afd15257b162618689b5444d52c50bba284aa27514e88d0a12ed152d5489108d9792d9dd45fab90b94892d88b360e1216ad2c5c98ac70b748a42cd142132b93551abb7abe46a8c701ed32d546942af428ab08d3d976b931d2222644d12d507b5d95620e3baed1ab97e811afd0591751a50c1cf644d6eb9548638a32dcfd949f291252639aa8907b7e93b5bae427707408fd948b75c88907f1ce7e57ae5aa8d252549726aa845b8b916e7ea44a9284ce15307122b796aad9b0105bb1d222e4f54e8fd578b93d463b0d1a15e61aa5422448fa861227b95a3448aec4e892a352218e915d8ff23e95b0d5250d5e5d908fd13a6a9fa274a11025ca5a4ea360ebb0c39690728aad494acb55422dc6f1dc6a8a5c94d52e9ed1aa98984ad1ac71220da3d52242a651abb12d154f615576354b93fd1624aff0c33fe4a89b5542a943848a3e8395f1d18ef544c89aec969aa7a88ece61a16ed514efd8995f11d4c9f263bf4a104ece43e953518ea5a44e528d83ced46d1)
(k 9 16 0x10714f41cf6215762ed463cdee3cc34a8c97a16a2d12e44a4b9809092745d86f3dca411e96b983b34689ea545112e4f983888c1d9ad512946e020babb0bacd26572274495ea24626bb688f9335aa8d02dae53ab716e4adaa2545164b11222d50570ea5d91cf66aae60e06728d078da54296478396eb98084548589c6c3dd869d090cad86d568aa410142532c513a48b458e44c950ce489ee4251189ae42e60e8991d7f889c4461c8656c51251aab93592b24626d124241d1d4a8b714a488cf0789c05524043d5017ca4484880a13073fa843551a45847c1c7c90146adcd53f9070f540507b090192a227cadd22b912b89888c7463cac88a460e23c4ae8eb70fe639230780aa59aab0474d54cb14d1639093dc90a0212b075c92168c747e8f783b0c30c88ae52ad55487a88e9fc718390141dfa20e956aae48091110133b0c8489588b560ea96694f0a34861a7a8c7035c1d469162c2454854b351e274e23d47b99b074890d3d47b87166c1e12176fd0f783a447ba741744e916711ce0ecd98ae40fd43ae5761fab95782567684a3d521764a547253cc5497244bf42bb54519aa55c7c6acac3f4579471b448af22c6a9fc735c9551749ebf45a5299dc95530766c040e29d1ea3ddfe43a64439fa3dd3ab95d843cbc4b4d595c845464af76394b46d3b20e63c74f55188535480a0ea30ab9adaab91aa56b0c14e6b97a42295471d12b909eeff54b451a3342e4d533602354b91355cc244a6124a480c24b9a8b360e7f0911ee9d5c848aeca3689091ab01151808aacd6130766a346a8d5129668b9335ab114260e2542e51b2ad3b8388d957074ab36022b51514561a14979ee3fd0e51c9419c8b6195ed568aa54323))))))
(br 131
(br 120
(br 92
(k 9 16 0x2be4b4b12d495358d91b0e2808af648ec9acac3d8912d63647a592f4ec254792acae1e9321e3dd3d8d89323c1c4ee48d4e3151e7913a5496a8795b0c4e466cd6363351e2bc5ba1c7117c7e93544495c959a26b254450ea7a580ca87335fa389325f23c7e871438489c4a5bf59aa7163a28c35acae4648cc30be95111a28c59e8c11c52b868719a9e61e8b12f4ac50c9496a4a3366b1baf8868f91f4a12b30d9acad25878334e28b132389fcb3a1a3f662879184d6375f0ce1529a9fa87608793dc52a1ce32327610e7b14271a2c3cee25e4ee4a49466cd6375f1864c44ace44f94254d1466cd6e627c98a34c395c8d1ebb2ae8787723cc59c9357e877a58a9a767c9ec289f28f4a89da8e8f7b87ecf4b09827ecc4122fd2f8f947cd43e8e63d86d478ef2566935294c5272a38bb4e4ee95bdc9a87ccc41dc5f8dcd4a7a77255d8778788d3e656cd388f72549aa4a495221ecb74ab3592ab26a2bc9ab25563f44be9f355d89792d4969695a2ca9a9e888cd9aaac9aa464b4fd29f3597aec9aa5a5152d8891728b234bca7cd51e2964aa74cd8f8f72565dcbe1b891f84ad944365e435ef4524e5b9fb3d0bb4a8b77b88d2559b2529e66cd486895968a58999db364a176953366ac913e4d4a53c895c35ee4d59a710fd4a8fd9684abf551929252b30d0f65651e953366a9d2a94528a3fcb50d27a96d0c10d2f68aaf8fa5ab70afa292a9e84ea565afd23e86cd68e1fcc72dc528c7a296a18f5152e6b2b0913f53a5a98e7b16a7e96e0fd53b34b53893a8b16a585253f4959c49aa4ac966aac495359d899648b53f53a4d4fd43aee6283)
(br 98
(k 9 15 0x23695a4c29e967b10f5799a1e495334b5478cd53a2c2950914a2455f4b498246af6aa444895e66ad51620253cad866b0f629d1646d4646c60cc431cd73b2628b12a7baac988f39d93b11255cc4be3ccd6a3528ab116a70ab9ca026b048a543e68ea32f87525f0135ced5e11e790a12a65e6b8492b24a53cf492bdc46e4a53a8d8627caf14e47b0c50922a31223c9255094e8b06b469013e502254f227a92ca542ab6691446d315191b147234a55e48d1b61845a945aa7ca32ad9a06b48abc48a8c518f30aa9135aa46195e15e45a3635a45462bd9aa115e4adee5199aab928af15ea118624c1ec6b9ca455e79152284948f2349ad5e46d86a333602244af30c57986791861871b48a8c0d28b50891a2d22cd53d341526b4989516a37aa51625280a731b5184f91649aa412239d2cd6a715213e6b39aac246361174b538a913e731529135a8e12276539e4638de31e966b15209caab294c4ce953dd8eab11e17d5609194a725f8d86f0ea80aacd6a35284d50948d4e8b05b5e735849f2a305565735848671fd0f7caad9a17c2ae7a6b2569e9e445956f715215280a2cd67bad4424f9539093e556cd045c049f11a675583b8da8d867114e46d4624c54aaca712253a8e1252c24b4b35a4cab14e2f50935a8d5ec9)
(k 8 13 0x12735cbc1e5168760a9445a36a2abc63838b0438ad4c9358c9144a595d464ac9ad2d0f090d69595628d7ac30c9359094a4c92f464a56362471b2472b61892d2c7ec8d164a54d292849c42dd2ac955b3428d7a1471b22d6e129aaaca326b2955586b04ee527120d46bd13118e6b20d26458a923c6b13b38a0d46c1098a0d4623d0d4c516b70716389120c419225723e63a3546ab529294b49688394d444a8953b92949506b709594a5a9292524ad535aa42546b246839686b92bf446d46459565389125e6ac04d61f2ab21aaaa4b3b41c9c8094e1526b9292f3dc878bd418fd48a8c8a0fabb16e7ea0d0f45578a3156a71566b06b5295653835a94851772551a34539565193923c9ca9d3afd0a31ae8a96843cae1a1acf70bb4ad432f92aa586d1)))
(br 100
(br 85
(k 8 13 0x83518837bab428e0253b141c4c57b84b5a2a9304bb899f420d46272a92a27111daa92d92c9d2a2c2bb89a442848aaa27ea4e8351850c9450c562644c93214226fd68a2496a12a162abc3054e2d58a24468aec244852dd422158aaf8992d244488f22de2a96b1c93a5ab54a91516f2d0673595e304bea12a28498213544b04bead16ac5518c72d44fb0444d5e2c28325522a1315eef5077899ee1c4fd3dc48a557640427ce3311063bc4c9518af75aae427c519822bd1342d4e6a09133d4ce224a418bf533f898a5460a64a1131608712dea2910712dd2b015387ea04418fea11f227e629124e5ba541ed1d948730ee7f98a6572cd)
(k 9 17 0x4bc86972538a763cac639ac5a87ad2d8e3350f15546a0c2e62a92d2d5e7b226358c795857b44ad8d84ea522e65aaf12ac71093f55a15a81608ad5a8ad4e8b9968b963cec5556a63cad060b55ca045aab410ead2e56a2e58f2b1523156a639ac8497218a912d6271baf85097313095a192989ceca88c18697263cae1e2bd1315e6b15e89833aa4b51012458aaf358c12a4b553c6c5462684a622bda29d1357a8af68b1c0fe48a0d5e29c83638988593da3480bf4c55aae6969310647531424d14e88fbd417dea66cc58e15b0944c9aabc235ea182f5568af68b1cd63148698ead0bd102af68884c347eb1d5a831136898a4a487c347ab1d5a3344e903132274b18e50a1b0f5389d2522bd0952ea68115a3d5a2c70d19ca130d419ec4c62e344a5cc62a3064a19a424cd46d7c3d509afcbc152c5346bf1d948c12bc5398b09868305ea84ab457b458e6b9d9134753107ec9501579ac4a83da555235842ab4a11ad5ed12020d19292d80d2c404d7235789caa45789dcb626849ad22c519a244d64953523a316133918a8e8c59acc696434c508d8499a6b91a9e36a32be9195f48c3dd2266a0cae4261a16e7ea64a91fa9d093a8c9d48e622748eaa4fa9516e5483dca49da8a845092931c91bd546579ac548915781fa21525a89ee1f134e9dc8a851d4449cae89cb47aa2af72bd228683491a25b2748a8d8e28d1321c928c7a88c743673273f53a8368893a6a7b1264fd7c4c92f2750e3f53f2307f4c8e25255151cacaa32b2a2acd0cf70f2be3f4719189caa250dfa7b1c61e770b09a2989ed3a1b471508fd1fad116a9512a7b99ac74ca0d72bb))
(br 135
(br 104
(k 8 14 0xa90af25e2862629e56a93db0c6387b9da8c186872555229d4614e40abc54b0d4205961aa4af0f5579dc4097286a9cf28b07d1aa4ed550d9388a9f46a98f554355225443aa49d3b87aa1c3dc4d1a1fc4eaa4516267750aec515727a93950e3a31430d532b29c7a9dd2a4ed3915e7a8ed464949dc752d0a1489132989aac13aa9a1b3b0d57aa2c13948adcfd228917a93aab578204ad9da8c9387ea755e7aaad8e18e86a8d2b15e2bcf24ecf551a2c7a8af294f5518a116626ab60825525a889dac929aaa8b2718e4e89d4aae44e89d4aabc4eeb2f50d52e49dac8b9274fa2761a099aca74b28723a969512c93b10b49292a2aa3293e9453d49d50c4d7683)
(br 92
(k 9 14 0x6aad5022a4c70be31cee2b4feb595a4c4a6a212a43a26a9336022028fa1aa73c8913e43ca7b1112a3c987015a8f313544d52c3509eca884d45943aa60260838b048a929929aaa925542223494e41c68aa4a8494c3480a224ca556a0913bb545b8a1445aa38aa48894240511539016a91138ad44a58aa389f51c3d6868687ace58a81256c32f9593d4eec13ca2c9488727cfa544c18684e8e31140686445014e55729280d9d6a2644a93a60aa4669c5421aaa91575461a710b286ad4408e2434f9a89351f50d6085c5599ad0e028d0f660913334e2a13baec3058a54a5622860ca511389017a91d3d44d5eb010e311a5901544f54a85496a4d459609de262045a9ec7aa7c4452da19cc39a9c24b017a8e27766aac0feb531e5612250a22933343cb1c898f26686690da8ca5014696e5adfaaf3d82dd5e1c58279458a2a2a7e914f52a6a592a89ad438a26c1091284f928b012293d564f97a83cc44e2cd55838a8492a2ac1139183493e9454b49ac05114e6863047150d7c155473e85d4e6860ba8d1c54286d6492a2613b2f44c2c98f673e87c964c7a1899304409c542274c186d457683)
(k 8 12 0xc72ac55a570d0835d8a355ab4639464351647453bd556c50899dc89a3a835d8a344d5628c8999aab0a32f94e8b62ca461830d52791499383cd5552b5081a293a6aa84f61aa792d4a15d8c155830e528b0d545a845492a2a59aab62c442ad822d49ab05422851124e7ad445d8f509abd4bea344d56c15692b1aa9e9862d4c17aa2c3d4be538f51836d5192a2d4af306264444fb059aab62be45a8cd55855916c1335aa15e638951e41e68aaf5a9ec28aa1949aa24e7963aec5a851c9c9ac4c7c93531bd582ab56828aaf5a8a92859a7b050d15295aa2c7aa2630d136099aab538c328c5a8b54a8618f53ba564a54f2f52cf251a2c57895ce5ea4a8a530cf55192d4a6264952d29b2966aad8b01)))
(br 145
(br 85
(k 8 14 0x18aaf2d457aa419ce2315eac1053ad6020a7529867114e62bd58229c3fa44404c17a8b5389fa8328a59ea32b5c83d582a71095a8713d582ad1ea57b4468a122a5093d4af80b144891695838b04af41ae696790a962854b141c522579eab5808639232d1069d24e61a3aa913957bf5a2252a9262fd2d44b5225abd5729504fb055a13ea91530909f35b047aa1223d822553254c058a2a2244af9c9397e8c33d446a5291969ac8e94a57a0c468fd314a98ed2da2a31820e30911a31c9f1dce2c15683ece46089f475531125709628b5304a914262a92304b598c2425cac3555293a3c93a0d72f71278090184860c241c64e7ec054e1531109f1c54f090a184953536521c54d4ad5301628fd2a620dab2913d4c6a30126b09047942629531d0b547942d588817d1a8ea2e62710a19a953142d59492d80bd572cd)
(k 9 15 0xc30d118284b15471b18615ac318a52d3b68a8d826b0a9305a219b013445195ec16289d0cd988cd41a7c425228093260abc4c4514fd989c59aa75ca2c11e518a943ca4249470d609011eb394250d0913f50e4ecc42746731eda2a49d3deae5155795a3c27693ca50129309b3a1a1c48719a9d98a0d7210ea91fa489524e47730cb94e841a7479ae50f2f24a7a89d98bdc3d5063d4d6a368aec0a935a8c4f64e27b1b4a5fa47509335528b80835c250106927d820d70954a8c4f60295b0c10691848489ad115484f69e9130c8780aed5a404153018d888aa4c11530135a8c0e76154897a454e254a7888a5a9d8259d2f3344c9034b80a2d8a256c30c14461a29d8a14e43b043354e719887bc6ca28cdabcad1e8b0fe8684d4e28b15a335324a9fe62097cd4e3310e30d3b93d3344896194a2228ea7a449ad5e637326a21d532b478710911fa3d0d26a7e87121d1b3141aed72b512b0c5669526b6182be9634453c24469523358b018d9ad4613566af44d602b5043a9e6a4a49ac24e246b04d10c114e94b343555e669fea25cc8393829d0ec121219c8f1c662cd9aae46696a30da24057310261cad72a90a7608cd5c8f327a91336522bcc12a447b3486a526aa54669c4a725a0e2cda2aa2b98886b13247ae49794666a9e12122a930498953aaad4244c342636a32622e6a21c49da3eaa4a69acd80b15160ee4191ec111e41c248088384bd4244f546851b0d52d10669c5163f8c11c4ee12a7f234a919b35478c317c9a88d2a4868f9589141ae576a1))
(br 150
(br 80
(k 9 15 0xa5ad4244b9549136083fae56b1b18a3e5011be36c32523151e23ad13e5018da8c51830d5257b45013785bad4d1057c06366ab148d91b5aae6967b18262880c6d5e5c88da56d1404de15e8d2a4406366ab145aae4ee0b562b0c5498a6f47a2c3fa361fd7230cf51524aae51e44d01334c11ee30c8d91d3d4c34793b734a87f0c3949949d89b4431880d0e3661825a3ca7a86a39eee6b923aec4a4bb8088f5a9826a8468f551b04af0d561aa422729328c33d6bebb688c111d89ca4af8d5a5c45090c32bc37ad4a6a8e5224ca6a8e3701629ac21230e5301669013e4b7608618235f29192a8c488af0a354b0c0d65d949f2915da542a4918e84c86b54d84595dc4da20cd88a129f474153114259b2b095578f530d462a42c902549fca366c058a3346a9e45496e910911e68e30d766088166bd572ab084aed9a2dd6a1aab76084e9aa3d556c106aadd56af13a2755e05b9752a42ca4f9488f72267bca4f97aaeda209d7b96a8b0c10fecd7aaac46892a353a1f3477aaed7283)
(k 9 14 0x24c8b135a7a8e1ee86bb080c6c2fcad260fe49a657645895a4c206c253d4380a22bb22d1f5f23e988a93f4be11a9a901549ec8e45d2c469fa234479fe5631c8d3f4f650d3123d160f54c89d3dd0c4ea3c1751a939fb315da0c30d5248847c244a4d64ad1f11898a32568d8d6618cd45d7c335139d9bc254579ad2646d1651d2e0230c8b5cb143dccd488915b88f11eb5245522274b7e86d3344e6c2b51761e45d2267f5a89da8e8d2059b012725b895334406268311e868f83fad4356527cb351e9111ea196ec17a827d9a30d531125689b047b99a4acf2272c17aae48e8be474d65352a1ea9914a61aa5462d44fb044790a23c8a30e9aa98987aae49584a91e4512b4d3daa59b016283158ef50c580906af1eab90ce488b73f4d516e1adaa91578aa9b45cbf4176aa98a4430cf549cda49d22475277ed9d761aa91474a89fa6ab0c5bbd58e9513a4a9252564e4ec245528d1524ec754a3144abe420d3b1d5788f24ea39ad8608d2ed069d176629e4c114b5b91a917aa8c31602488c530cce4ac91608c5294c3262913d44a94a629eb01518276771d5780fb5150d325c86b54d84469aa595dc4da2ab))
(k 8 13 0x404712dc849390ab84cd4559028d23663bf43998ea980a9c7e8f59c895525131c46392ab72a62221c5590263bd49ca6aaf8089ac4d314749cbd5f22ac6aa026b07198889a4cab2c89f1aa80a04499aaf9358651c54335122508e255adc355265186b39aa612ad2263d6722bc54b3455c4e224753119a9523a88a63137c860be4a94bc335523d5f3454d44c9f33123640a8a489eb39808549c41ae02538e31b06b8094e38aae12c50314fd98898be53521e36772ea405317e94a5f080cf5350f33910f318d88ea6b01445133ccf647498c51fa4fcc498a223158218b094447ea6b3138a9d162232b4e427d8a51dfb3123689cd4476864e58af521223ac58887311d3b93e7f11d6685f3ca2e62715584766228a8acc458f033d4e6227111da1a3e98a341c6621c543351f2809353e48b98bf506b9))))))
(br 137
(br 104
(br 100
(k 8 12 0x11b5b8a71726b14f1b7eabc4161a29c918daa42241b506a12643e906915b8c51225d0f647cc55ba25fa0bf1b0ee488fafd12a3badd52ab09d0f94ed2c4ea1b3b438f72049d0d65387b97ca762c6cab488ab14241adc2ae3e2acd6fd0fd4492246d0ac557a8c1072f1c424a9d41a3446cfa2acd6a94c84b9157ba44255525f24a38849e4a9146a0d464bc55cb424cfb5f25292a0a7b850d7e2a90848aae5a8315e2a61a25556775b825a9d41972592762e65e2acb9969ac21505969f5fabb)
(k 9 13 0x6aa36b71826196f2b182304fd61849d4f62c6c549fab91822f497a36c580a8cd631462b048e8f65cadcfd41a5c4691b9384aae5fa5b87aa8c99132851323d6528d186146f78d93aa91ea57c778dadd42bb16e60857bf47eb042a4c5609fa970fd8fadc7ec5e3a222a928c4a98afd1222455e54adc62b06022dc7ec5c4a91a6a8fd2dd06354bf275daac12f4a4f6a9438609fa7b538a71fa7ca74a3b550d0c1548a75bca43f5254e92516f216a82a5425b8a93154f2594d2c3556e2f857d0cfd53ced461dca92b45b953250b74184aadcee2427754b5429c29642969de8692b042931d0df2d3e85f29d8a25b1d4048ea7af98fbf55606aa1cfa869432f3f41f4a14365e11cb3a1e864752d165fa1f4a10956a91ca89823c9330d5ba0c234fa50a1a2343daa4b79289d13ad51524ed942427b54c3686164969f5fa775dc3c225562b51b16e2e5fa7b16e2e4897eaad5e4351b12eb916e29d732b0ad8da8c8d87b8792946d1195b0c43dfa8884897c8d5baad522962dca42465e4a51b2b21a43d1f21f4b948ad8da8c9494b8788725ca795b0c9488916e913d893a4489618b94a51aab608c1122a30a125546568a32b4a1429fc569594a4b960a342acff434f251c43cbc60a3652b72922ac9710e59cce83292989dd72fd05b234ce238de559493fd0d1bd0e3fc4aaad0d2f8b911aab11b0d3baa57705))
(br 98
(k 9 15 0x479aaa922e2372b3d56ec10b91fa4caa4a79727fb04d6972121114fae59a23709256568b9256a74bc455214e811028327ca59062d92ead14e4bcad830512e3056e53c3c2e5fa3f55a242ad8d92b102ad54b24aa992879119594b8b92f172489ec3047b5c9ad2e424fd2971121e0f681a5b054e07f4191f2b0c9369ed6e17caf1016685f4896c2b54b2fadc172549426090a56d2cb6a70b924e9135a5e36b506aa7d525791e4b8a7878cd222a98288dbdc9711146d2e8f5ab0c488b64b884d55062dc8380896bfd92192ff8286ac2454c750121a1fa6f7fb24809f22f94f0f9d8f5224c943c60a86889941ed313e6863e4c97e83da9c6b60bfc87b56964451d4042a63a80a5c4c490d3e3a80854a9e96b515a15aa109756aa4a3a26221129f1592a4e29111e53ab6130526223485242895786526290a2522c98da8c4051130546236b94b91b445ee3e42bcbec15b8205fa60ae54e444c111790a122e45f88a7c226423d58288c7484a222dd832b2567a91e5b9111fa8899488cacf593c065a4c4fd0a350c24335721129f8489f4ad531115a153474acad3d856ca5094687eae42cc4488c253ec1828c10f96698267202608b5334c17cadc2b8cd2a49093ec13397c8096a3e433a7d82a78783f572b52a4225463d4895b8897eabd92ab)
(br 92
(br 85
(k 8 13 0x26b6b4441827729cf6fd12e26b5547c7ecc4ee4c4fd53c6c3d49889e713b8c153d0c30448b55522456e405fa0a96a9fa6712e54c6c889826a8ff47dfa772227e8fdb386aca495913119391124a88d45ee8f2d866922b716ec110948982d57acb46696a84a4a2d55a2a56e2873116b29608cd2ec40b05fa1c484c9c2a4b62a4e3470fda3a7c93b0e23050ce2bd6e30454982d511f7ebe4969356a9fb013b8fd071a19fac153c3c66a3625c9aa9d435684a922cd5b84f92e81224910b59ac05fac9)
(k 9 15 0x46c9393a7a9aacd0eec10d6254d53b8b6a916e2dca9888a5609554c452c05fa970834064e11a7ea0d1d4067625d1d12f018d893c46561fa7b0f7431ee23af725cee1525b53c6e96b523611b48adc54c442de22fd0b67e92f1ec9f0ee8d48b06aa24e5ba0c97125468b5a18713d96f4b15584a231b568a92d44251b5aab44be1220d9ab716e5a9272dd4b25d531111a549119392f2356ec195c1438846a868dad55a0ee2bd06cd1f25ea456e25d4b0d66692d5ac05fac915a608b216ecd2a44aceec19285a952609ddaa2dca8ab4d524e5b85b5391d4d4eec10ad4f63e16d4e1651f3bbf5f2152b71525aab43bb04d50779aa7afd80c3c202fd3542849788c147ec3d524d5270eea91ea47a5c1dc7ea9e9613e771faa72d89f4ad2f050a93f4f70f608870971ab353d8a592f3515a0714bcd5835f8d87b46dfa7704b25a60a4e7e9ed2e8f5ab0c304ee2a477478993048f2d9ea49cfd106990871dec220c6b88b546a9fa8b9ee4c48d9fb014464e8f5a84e9331b3051113b3591e4c46b328b3869444c12469f79274eefd4b84f92e8d09597a0c405064d52526b013bbf5922a4244ba5aa12929272bea988a3c848775a8b54251a4251154ab42624d612774687712f3b96d52c11495551751cee1dcb3a5c608774ea0e62fd8282ccbc509faa1be47ec0449543a8a02046c066b2f50d8226b016a896a6b017e9de1ebb))
(k 9 14 0x40a8c25d52475fa2a5471b05b7eaac5b9827ea361827ec6e962046099440cec8e91249c2a8da6f0da5e96ccb1b0814489ab0447636fd32d2d463f45a92acd55b24324b7548af5a99a7e89a99461c35823f44d61ac12d87eb345ba867eb05570f0ee46d2e46cab53947619430eed546d5e4a484a7aa2a6294c6ca1b550e2528ea8b1b434c12d42a4fd35abc46d2943a8c7eaad922a4b52ec5a9774516a2d5832916a1dd82ab050a86af9082bcef295ab544ed5e25f455a82a9ec5b2ed521695450e5f152a70a55d9567760c361ead05dad542142b5979aa33456a5eb519ad5808cd2b490b5410f435689929a91129a5a565da856eb57c8519fe8687ca04ff434f70f4142de929013e6d70f9a96eab1491494e9fe50d56f987a0aad06ac3e6a1f284cd656356962b209f4344c85093e55614387c8490be509388a391f25e5a3fcd5112aba5c8496a5f092565353d87be56ea160857a4aa321a49c84cd4f955b0421a2f9ed463fc36c34a397c869dd761b4a31f236abc7c8dac11f29155adc669514343da052551880956b55b90d24e49c3ec3c7ca466aab60a9c4090d6096a42460bfc3594e815189387c9566ac155ab592f5))))
(br 143
(br 104
(k 9 14 0x1053c50f1055c9fa971521fa2e5526b4b8a92963f4d6af6487ea9cb72520d34928b297f93f3cc56caca2ca572a90ad9293124e7fca54e12298a3572c10f612156aa4fd35abe0a0afa5853d2e867b262ac8af244ffa1c6c294872e5526385ca3aa91522958ac153cac1fa975c8a514a8d0eafd608fd5791d182ff296af2961d4b64bae5526b78a4c23d4a568639ad820d6c120b1b9391b6287b12182c6c87a0aa7051652a4ab4f3829ad524150f0c72a4d620a7b20a6b53d2c82c6dfac31ea61887b0c87992f5080bf5867ad2cf63e4a520ac31e28295e61a9e361e2828f15292757c6c7899223ac130d1a31cc930d5230dfb4b35a8c4858e485820f2c72bc579017a9217fb058a1e43c9324aabc82b056e28ab930c1ed2b1d2728e92564bfd522a482b0482a3aaf0c1242a9468a94ab0c9092a82992ff7e85c88299dfea91055c8737a9057fb047a9fec707b449324aabe86245052544aa0ab91722445c99d2a1227eae60aa90755c92925325252b982b04789ea474f512327608fd61a8d1e172fd27449d222455a0f2c37eb1c5b93d4c5fa62a422e47a9727b30e0ac153882b047fb1c244d52b58e30cab92551c74ff172415ff4360a3463982252c1828a33543698e1c546c178c9c64927618af2e63630caf49c8e986c7928b91f43e851c751e24a6746a94495e282a4275608c7244af24ec306d16c9196ae5aaa90c92b48ea558e4c582265593e4c94887d24c8e9929924492a028923a9557863a5453a448e91a48aa5862542d8ae4b905354146c6aca54cea90d59ea0ac120a152674a992af5cbf4d6ab)
(br 98
(br 85
(k 9 16 0x9cb04f14c49ca6271256a19934916e4a48ece53160ae431e36a1c041eac12f8c13c4e23547aa3ac15ccf42d43cb05ea354404f278b1ca921ec1528b56185291a3d96e3b1aa7ad0d5f21046abcb55b9317e8ff13ef5424a7ab28490f9489f4ae62b960c147f9011aa970f1485fe67548b91fac35a91d1e2ff6395e951e28091b4c8f920290aa4b9265fa0732bd1a4aae498a42995b87ccad1d4043395eaba7d0f60b34608b9788528975cbc52a3f4b51e284aa45289f5cb060a0e309404809524fb042254af15189f24f0109f6091d40552a30a980946252c1829434ade26766a3c7e8f1638f1324b95a8fd10aa116e47ae499668b93d47f9ea3f5398ed2c87c84205724fc1439932428808ea8f24cf936878a153ecd60a9c5c8b73991d0e2b90b543e72f51314a57284c1413c508e6797a92d1e50552c85820f2f920b090b54b47941582f56387b1724a99c3c52150b544e5057a9091393cbd642c1112508a14f452c84f28292ab7578c71f4a504694ac12844258e8990992af06d5b8f93c58eff182284c136844b058ef5518f1242f9535250451c572484f17cbf421e909dc9e2349f3e4ca5386795b059a83)
(k 9 14 0xc306696aff5ba0c64a12608c132509368ad548f1304848c7355ea7f9b484a7d06a316a639461e2a32d8254ef2d12264c14f14b8b53f50916a63879578af18f093fc3fcda63bd5472d0ff5a95e262fd5c8c784857ca498ae50960c14578af518a312163abd12f1418c32023fd8284972485093060a648ff0c98495ea378a9c3c4d5848c77a8c75c87ead478a12a37f8c1484f1212809e264a434557a0e967b17280861a44c10549c67b098289328e2ca7cc9c97389472da8de220a7896a4ba4c42521829093e4b94056ac33b929484a30911fe57d2d46c90f3609920e33d848ad326430514b50d261934b16c2d8916499546f153c6c3250f1aa60bc446cb94b9052d58f4f121549825c8a914b94972c18296a296c1355e2ff19a15309172c1828afc9c5c99ac778a3c25de2182978285cad4f1334424c15a9e2ffa58a69832787a9d26105849e25cb1c638f3488f35cad420a78a5cc7258b93c5211730593b040b6b54156e608c1404f179b35061216aa5d872b))
(k 9 15 0xb52844e61e1572782b0424e3620c97097798979553260a4e560da5ac6c4b95eb716a82b0556f1147878c16188e99aa3304609291931d425460f2c161aa45a8c18e8649ac9f8f160a8d9a61bf6963f428a97a8d4b5783285b44a8d9ac9084cbc94b352621266a249899546f18d8f132479ad443d26c10c187b3460b0e5616e7ead430dfa1870f90b048d982304c97e90f5bb35561072d3c50f0b566866a4d921272f78c6c2d5aa1b4776087529435b0d5223b6111d5ad3c3b8b535b0dfb4b2462b2971274ba0de23248ecb41828d28aa98ea6af143d262d4a916a1527921d2ec161cac3b9526a8891ddfa3c4a92d41dd2e57bf52a49c3bc9492952c124ed50ce3bbf44a9453badd9aab5c8424d64aa42932ac28d57232862e506958529872155c3c090aaceec10849ae36252b947686b5468a2b2484a3ab5212a308d9dcc75ab0d523051d16a55ae48795618e6b5ab0dfb4b56c04608ad0c19ca9d46106b724e5bae65a2b4b925a2de12c9109388835bb060a146c112729d46f912a35547011829ca8e20ca1a1c861e16a608c756a8c6a95a08131cd6ad29d468d01b5823fd92a3538a118ec92e45cb04509726096d06b7a5894a424b602b512e4154e354b741b0421ed55c9053256e6389095490a02f30b94255a8d0a72dadd6a173051f264909829c46a97243d4eb760a4c18ec19ab0e56080ae448b259b2510149c7ca0290d0d6aad12233542244849f280b3572d5105539724e4c9213051f29c9214e4f247cd452e727c851be5423e5734338b04609460a784b24b90be53972c182836b24a6be4468da48ae59a4b45abe42459ab919a9ca5ac94aadd56f5)))
(br 149
(br 104
(k 9 14 0x1272dc8709130d769505baed2a9712717293a3aa94aaac4bbdc6093d4bcf75d98e628ff2e42e51abb1479eaad532322a16f294897222aad639591fe61ca45295a46ae5823fc88a92b954c142757623a95495720f76095f63a4c49c9731e0ac35285ca2c475fe3dcc75297293246414d57f8c78eaed5230cff51c609865cc9c1475489138aee3a950b93051a49d870555bc41e6a52acb97885cbc50f1fc7b8929ea9935487a0aad43a3496a1e47a2256c9c1426d25a87a0a857a882c85fe48449d566acb464a53051ff0f48add762e4f143c43a3425cf752b148290f8691d43de3271aa3d4b9828a5139869aaf521a2cae61eb7609270d543a343892f3dd1ab921e4851547592b7105489391ab217f90f325055cab4305ea2b446b04485ead511524f2d4a92d90a0ab748aad8e8310f4164e1e50513b5121f390c387a4721468916292f3fc9396e6295661c3c13163a0cc3939594a441ae56e2526962c1582244918c187831cc134c860aff14982ae421a509ee1e292ff12eb928aa4b1e0ac3548c7156990c55289d2a572315231b091638ff62897c34388f31d153055cbcc82834c154a14b055c90f43b044143da16362741ec6ba58dea925de64f4acc144951d3a90aa960b0de2a7)
(br 122
(k 9 14 0x2ecb515635443e86ab38b042ecab609092ed6ab718e4861e6492f17655d0c8693a84add6a0c324dfe63882d0d567160ab424d6a6689d42440686b556905335e643c4061ecd6a855a8620b398694271608c9284639170f2ad6eb916a7c9921fe63a950f2d443cfa52aad822d43551618e7fc3d26126a555b04e243c87aac61ad45a956c7156cd808cd0970c79d9ff0f4990548c82c3d1643cf94253955b0572c50ab6696a799aa2130d1f2d5608c9212b5109869aac15b887a0abb20242592c725e798f90ee63c256e242f9a1887b1e02b520a7b84e60b273de1a1564f9c58ec156816f293fcc748ad4242995bb3493a1e43c698687baadaa2ad8ec1628cd0c5425015acbc6396a8687bad4c7a1ab47b99ad50975a856b250563bcc2449966adc31c829f34338853e7305938673dc43e5e9713ec76290f273055bb0572831f2356122dcc5609095c9011ef35202668973dd82c59186294213593bcd73090c526a3158eb99c89ca6ab984b060a8f202213055c841612f3648809932520a22d92b76690f41448b1440493c258af309155848b24b610998b2516b75a90d2af232130525eaba1b0f07c99c909ee1e01b4f6b5a4e1b394850982c9c435924361e43433916369ee0ab7067878f92129cc164e7fb1582a7)
(br 128
(k 9 15 0xc30c131c41a1e12c910963956354c71531d086a1e5f095d8c12a41fceeb508f5ab1d872318e529870f1825a886d3d2e2d4ad3f87933479b2415b2343d76874683c88b9788b2ad9a5b14221aad5a9e287a1d522acc919b0f5b88785aab4fe7719c25e87aed1a870ad3fa5cc713243d5a21d821598ebc5e7270cd968cd87add0631ca39115acf45a90649cb755b3425461b1cb5334fe0dac12aecd2aeb54685092f5aaecab54c8c8e8979792718e953346392f2f2292f24a5ab34b61765aa3491aa50ef147ae4182b916ac94b484a76f12770f49852b04284795c9e2a92d5160f16395260a944aae5562d4ab16a63cb4529722949192eb997bc51e1228786a956a590b044b90f5ba4e182770c197a5d72b50b5488f116a78a54795cb1d064848f25a78aa49695a4bd1eb56189f06760aac5c956c721eb70429825baae5a24c9f30cab78a1e77084bcd1b4456a425564a4a3aad0978a468f66b145498266897c24c118b111523358b1b172f35a88497266810f09476aef35a887192a9276c560a2cab182c3918978f3090c162a94978c13cae460b343054a182795c91b3059a5f13f45a1c3cc66b063b2707931c977986d31d82c3788b7314c116a60a942b4c13c8a943ae42a55a49d82c31727898e558c161b361ea7)
(k 9 15 0x212b52a4c10ab43d055492127290c3c49e730560854a3c4bc9f3b94e3dd06c178a948489729de241438bc4a754b0c18f1155c222b545bcc31e2218b3184cbe4625ec11422b4b7356a260ca61e4e43cd069c9435acc42dd8e16ca7a5cab54838d654f18f2708f93d756b1115d94a620e2ab25c5b2d4c714f62a9c5555f7f897a79dc4d4c7938b516c46b1e9e839cb060a25cc71ee4d65e990c5979ee27d0e63b044389f7b92e1e58ef3063c44f64c89a98b2f262a7c1582a70c5bb98e16ca9152c70c32e8e297798f74bc4e94a5a9c446d6a8d4c84ed474bd06a52ac7998e4e6bea8a34a8aa4a79054bebe416af352621164bcbe762ae9ec5609dca38c1938c72ed0e10f4749cc74a8a3a1d4f11a1642dcd4afb1d3f2709793b0e0a0ee53ad4bb0ee4e9fc5655221e6a5b15262a6a970f2609394d612c79789724a979e6831474f91b4963aab7ba3de2b9))))
(br 83
(br 161
(k 9 14 0x93a5ea91222455ea30a931d225c8a957d2c7e8649faff2e5520698d8f66f1728360c1425e8b418518c12e4732bcd71da5882b04912bc8b122a38dbc45c9fe2e4c9204789727fc15170f05cc158229443c8d90a458eab0a3688b907b93972c146c445722e582ab828459a2b946c5caade21e260aac609e2b908ece521458c155b461f0d0b94a63a5141cce31d28a63c865e56455ca47e982a511656ae42ad0a51b346095a51abe2e041b065e4ec37c6d46af06f8e8195466f8d84ac752555b3454921978b55c845cbc948a32ae4b17668b51125494660b3456952af8ed2d9224e2262e2bc4bd16cd90a0c22d9a11635d155e1725788915ed14585a99265344d72f8e857b4457a8c66a3a8b8bd2c8b811268a4e3b17a58af49c3463b170b5334c9329a2a337c6c25636688954854a5c9291834f11d39a9e7766aade23c497d1497a424861b3b16a4f4f2b924e2bcc190a4acd0c5428c93154621a3f5032f486761833d10a890afa2a1a51de2d1938c121d728b12160921529355c92166aae1f01)
(k 9 16 0x61aa454a342e6968dc142bca348857a8d3a52d3b46d52c9030dfa1e66b54cbd17a5861a8e36f10c56392741582ab1a230cb920c6195e5c98b1b8291b7881526b62a8c5c95251c6e463249d1a2c71115cad43ca46908b982b05570d0889cc88ae488a42c79792f2aca38b92f4ed1d27a4ee3a47662fd2128e8934ee42424b998a72c58d85ca1b3b04ba4e5e668af424234da5e92a54b35471b2ac31e421720faa963cbe3a132929fa6b21266a8cab8b8cd2a48ebf45c95ec58dd2d921ac335092130d51cec0eac1192cd2d464bf4255924756aa90cd5aa34763150918aa1152b523466b24d613d548ed871b062c6d6a49c90b15824445c9922e58b1b09f62b059aab9180e29894228cb61a2a9192fd35c74358af51c865e28c798d1519ae4625e6b8bd2c182425395a8715e93164c9c6485a97b312b8b6fd212a92623448496e72c551814a792e5fa18251cf5523b61c6c324c52d442b36361e462b3582ab78c049384e64ec14860a4d515474608a362c8e762e463b241ad822e41ad863db060a3354531d93350b532460ae49096ac79792379b169620b2719b2522e82a46414abc8d8a0a6a7e1264a730593b0556f5))
(k 7 12 0x2ac55976176f78d8b92ed2f16e3cd7663a54a38ebc424460ae5565dc143fd82305a22ac9d222b5156c110e1ee4ebb5c8f31068eb44459e61ed762ec5293ad14192716a4ac7556b978c345c91b508b918acd55855a942ae36cd08911b4767a6691556b90609473b2ad1b5291b45d2f5c84aaa4a528c52922ab8eb45e3010809733b5a85b9eea15d8a333556156d10c79d97633556b98a892a72c13460af5))))))))))
(br 121
(br 120
(br 104
(br 127
(k 9 17 0x92a325d1442759647c54c64ba32c8528a1c908909ee9d24632bd23ec908d9fd662574932d16495214d81fe4abb2428c87e953051ef19a49968ba38bf2571b2572111b3dd264592b4b92b63c669a1ee5b2ec5d9664dd5c2d93612ab730454acd165dd2425e371f32e5212f1f21e4fd772515280a3f210a9628c7276bb21e90a2d2a0d64dbdc909377ba2d4b19b29a45f97627566293054951f5491b31d8a18b190a942c869a32c8cbdc8ca1ebf1fa54c868e2fc7bacc8ca1f49262464fa2ccbb48a845db2c17ea14bc7e6a47c256a95fc949e9ee5fc648fc8431d4e5082e6932554c144ae362fe3217ea190d343fa322cd362152511f3ec14aea555246cc762ca6ee0911a5430f087c9459cdd532147c638f721e9da5c8b21ebb14ec74a8bb2cd3b19b29ec4588b6392343d76177071525396e0d6a929d8e32d7719a5859996bb9e80d2a9a4acd1b1524d526166bb508bb65c65ee23eb72ec4961e4d636525ee46d0f27ea3bdd3a1ee43c95764652b63ace42166c708fa6e5247d4ac1142bb26a47e624952b2ec97a4ae459a0e959650bb34973499291b8faa60a8d02869b2cdee5fa861e8d8a91525fa84cb4053717a65cae4217629e965f8752945d9085d13a48917257ba842fd2e595551ee5fcd53abd1eecb8cb0c47d1b808c72ed3d152f721e5dafe4a47e4221eb32fc972966190f59aa420f3b49996bb1521169553966c78cb545f86b52cbb19490a74a516e63976952feca0bb8c9e4954844b976bf508978f9971d)
(br 97
(k 8 13 0x116a7aa454cb4276aa62af65e32e4f190bb31c246975914a65c765e32e4e294c52ccbd8dc044c65e9b8cb9392724e9731e5640496cdc9393714f274bcae37052668d82ec65597b84ce332f2672b256a789d9bc6d7a12e4eae44cd3af765c3459a1a0ba2ccbf29dab190bf8ec954209aa7491389fa93c657b0f096b1cf71065fcce4a19632e722b33596bdc7b89d4197f338c8834ac3dd3acb938599424657a8b2ee1f07)
(br 92
(k 8 14 0x24b1f25e59c9d92893a5cbb31c49e6e8b46c5ea752b190a1a6cbf2ce769284b94e5989daa57e7b24a9a85fa74c112a978ea6e3f0f0c7b28c7079baaec2aa2c99a1e9d9a89313acb18e45976a5a5432d16639675dcbcbf0bb4ad2f49846a4ca99d89d65bde4b0726a4ecc79285ea2ccb93897aecc70d6958bd45997278c85d98e25eaf2f49c49d165d8bf4bcec93b2e3a19623abf1ae7e978f84ae5e6b1e495a3e958dc0431e5625e3e27c87aec28a6b2aa5e7a26687a2c1964d9566a1ad4a971368384396c9aa5d96bb14a9db1e5e0559a89b52ccc4da770f077929353e899b2ceabb5f84ed1a4dd149797a9da94274a99d899a7597257bc346389722c25d97230879eccb11a9b4bc7e8a3049fa672504bb2d1a3dd367ec8c609fb1f9891b12f1f2f447d2b4bb2e4f05)
(k 9 14 0x12b46c8b08b5392b13e37c1cd663aa453859e3280a0f3b41996b713e20c9f9b84ba0ea380996bd1239991f09753cbe36079305471f05da5642f78282aecb495768dcbc6092e56495db4be2ce6e2dd062764a2dcbb65bde1a9b0519a68e4864628e361671b0d2a3cadee304bf23651af65e52463cac99919a59ee8b8391f2245f8bf1eeb3518b36392347d82698288b12b968a35e92b8da3f0111b20e6e53a3e1826911ea995c143053e638bd087bdd251695c1e4e43ca4c1c1525bc86b30d13726e90c3d0745c6431d2a4342f88b2cec135c1d4614628cc78691987acc8da1e2a61ab790845c1d0d7ba3431cb3a8c5ea2e0e2fcc18088d12d43272c5242a913b1986cbc306022ccbf83b5676a50bb1665da46322ec2566f1b0cb5d88fa556e1aca359a4459d824ad8e31d2a518a35fa96022748d8cb5d95455c975d9d4638b731e425193b4ad7ea586827490aa4ee28c3bafd4b0d1255994a2fca517f254da843d8bf12e5b9e49d14ac14dc7e1f1d))))
(br 134
(br 92
(k 9 16 0x7729c3ba6c4d44d94ec508d62cf5053bb048f90509babd666ea914eb50770ee879594717a276875acde364ac21e5ecb27a82cdc9ea5e2ca9d18254d160b0799a2c1de3e5f847622a88c30f66192eb2a99588b32c9b16a4acf465a3e95c142769d8c8a94d8771169b13e45c65972f0f62dd9647d36222c31829b95afe6606b4594e29495414ee22c8292a774dcdc5490e6191d4bd372b47e36970599964dd1465a729ed5d3f8f841cf34555d3f9182d9ec8b0ea3c8b69b07d27e8a27c918b677abb2e5e1354f54e4d967572d636af0af1de9e166771053bd1e461573b92e9b091a6d194384ed5c4e96cee1dc9b4652ecb09b464a94392e2a5193bafe5e25e14265a23334fafc99a8a08da2c16af2383aec2a88b2ecea629452af3b2368fd650e15b8d916a718aa187722e6e9b2761363d9e55e27ca2ab2775d8b1ab27945c1e5e2645245d93a579175983cbc2a4ee5996e2bc5ba74974dc752a0775d88d29d572f53626e3f458293b09ddec9e3053e9b13e3baed7f0f26e22e0e20c8b9589dc650710e3caae13725c5b43aa443b167f2bac846a9f2308b91c1c4fd7a2a6232b828a4a765ea3c35916a714d525165d87b0f28f20e77070aca0ef65153f5e8a714e93abcae5ec7116454c7988c708d63cee4a4949dc761e11e4ee0e8b08b276772a64a25453ceea58ea6c23a9d3b91947516cb9993b23c1dd762b30f20d170714f3182dd3cee1535b4f93750d169b0c63b86296a4f2f51545b2e5e23a2768d30d1d3b852a4ca94f9114ecbd458bd2ae5e9de9e9b14f9ca620774da325b2a4b59bace362d42da74a90b326eaea11524592ebd11e4592e16b193148d438a6a74974db2c25d5222d8a4e551469518ecee56f7)
(k 9 17 0x11f48c8f89b91abc91a56c712ea78abb04bd2d66e8fc6c525114ed165d8a13d885468a14f843cec639467bc754a56c8ec6c2543da251b3b5784398f2b46c4de36f7618519ee4fa9441d0f519ef09109464f646532af2368789d116a17bb0d7a17a468873dcfb091464d96a4c9121527b3e93524251c8c51831caa892866590ced1aaf64acc2ec97a3b3b0a94cd2e7bcae12464a930454cbd1d23a4b8a94649f1831d7bcac9792f60aed4a2a4548d29d3dc87a669590f97c243c9334ea12c923e2ec63979378e8f7958f72ed3ec14d84bcac26e97c3c275424dd53334d89795af586bf09d17e97c244eb0d7a26c41516a16084bd0f0912e50b0d6a2af234bd1d246136bd2d65f095d899a562865e61af4c1266565519588b4665e0c6a161ad5ee264439eea123a9523e1fc4c9f445ad427cab9de8a8d97b042ce3e2364611a4da2c7797b255ecb1ee2470717b2f518790f2a312f3c94934b044cd57565463057e7b89cbdd1a12641916c128c6091e35b1e5f3b52865c7d2301dcf2c94d8459e5972f08191a3613f34c8c9fc7d1bb2883c3c63a0e5f3b57863a1f3b10e9b9973313f45838aa58e26c4ed82a52a5ef2b050ad66e0a14389b60cde7a51c6c5389b0e33b83c8c5194e116a72fd520d6c73043597ea320e53a6e8b529490a59bb0464a8d3643c8b0fe5192b45a84639533b32d0e29ccb57cbe1204fe575945a8432e5e8dabc2fd12a326e9287ba6e661ee87a6e5e53c5e9053de23378d88b95aa586c5))
(br 128
(br 99
(k 7 12 0x2f448d195ecdc9388b5e95f07082aa57b2b1199b90924e84a4ca50cd2d8b941a7e562123daa445ae4a6abc499172b83b14082d2647074dd1615ea1a42304799bc7424e8b242a4a4e6ba18629e66f1917a57a9307a580f31d93a4cc30c534a12116c55298749242484d64aaf656a707f99a693544a99b1d919238388712a62b347fa12618953159b490c566cb656b3)
(k 9 17 0x4dc6195e294c52d6132f107a59311964d98b099793118b094fc8c57c7c4650745845c658a2d45a9ad97272767f858d5783aec424cdababe461fe66cb43d8a9839124d8cdababe3eb30297098c8bf8ecbc53c8c27e4611709122bd27e97070bd4dc7c52e0e8facd46167191672308b52d4e1e4a5a1d972f0cb918a90cb43a7c9da4a91ace970713621d9628d6613651a0a43acec71f578b30b559c8c2e4bd6591d5fcbc2f4a908759ae69652e4a13eb90b94251a6aace47075d8a920e5e996630bd53905658a72f60e8b107b58429375e916a7011cbd284d7096288b5cc1e960e25c90ec10b93c8a29fac12e4c543abd969f93cd45e8a9236bd4785793166af45160aa98f845c251b08357c7d8a0bb54c7439a771f5f89d8ff4251d458439dd772312a8299b1f0955790947d0e19c5a9faaf66c6d673f03bacdfe2cd0e2a447552b94b882a7ccb05ed65062f51e2554e65a5c27cb55089f5e8b530c9f628bd2d596305452444392a82ad54e8b93855d3eb92cca68c5abaa42e4c524ebd48a2c26cc3549667f11e1c48b538ff47566b517a4a88e936954148fad572978dcac1428b1ff1b5a9270a322cd2ff30d7a4bd271371f57813ea157b542be5e7f853d0c619236793ad45d825d42c327a9193af59633459c9f978cd0f29b8fa8c142b3a94cd97aed7e4ac1dcb7b39499bbfc26e3ea30ee4fdfebb0349aaff4764632c9b4ee3eaf0cd2be8e55e5628caf1aa5a9476696e3e1868ead4cd9bc6d6721))
(br 131
(br 149
(k 8 12 0x4f8f6659374db14334f6bf06b4f89f65c9c5a94b495115c93762850af4b52d6b38a9a286dbd96a29b5f56522b90a529ca92d66e1acdec593a2c5a8a533454a6d7e16b0924acd59826cb3268b3389970912754c958a2cc59b2c82a6c49d3b928a11be2a8b5cbdc4a846a559a4944f92659986424793d8cd13e79459c4a48b39da3423c793daa57220b2720b3352c849724793e4254e7b19a5c81962327539371bd4a8b2767facd8ac7)
(k 9 16 0x43c4d986f7276424f74d8ff4ee32a3045c9d425a891a6d76cb152414cd4587b22d5eb904ad0c8f3d8529e4cd11a95459761ec4991ebb0653c99a4aa2ee624b2f618478f6a92de0a23446a7c3ca949598b1c8f8f72bc46a8c5291a6aa2e46334af26e8bb5891abd9622a8d08d66b1c8c8cd46c3e7644422e4a8ccec5488b5c87f22c8d668635786b0af21d1a8b52c8e961ab3124a6a97e466973b43c10e694a8a12d53e15ec912a5785750b34b94682a65a956ac8d76b318609b1ed5f2f1164d837a2d5ed50f64d93745b0d8a41491a4abb14b9290f8f9ec4d8a12bd1628487abd772f30d7222a28c8b8ca6cb917266899a8d36578cb938af49d164644593666a8457b149395eb9b29ec315226685098b092ecf743d365783dabc4d95e4c64e8b5ccbc0a145b2e4e116a12e62a13632d2245bdc4d9170f17e2fd3b338cb0d7a0f645af48291a2ee5e9307d3dabc122a9276a33581e572a70d5a6abd1608e37d344997a7114f373db158e334c326687a6c50aec4257614b93a855e2ed7a186988af21e12a160b2c5a91230d524c6320c7ad89b2332db5cdc7132e12c507331cafa593624727091318f34b6590f196b5c9c6590fb5ccc20d9a438659f4a14c4f34b45898d2c6594232ca15fccc0be23d2d5e50c3c579094c59650c8d76b94f89b23e24632bd1724da64324b95d8a17ba1c43d7619633542872be962ec466ae87cec2e63292d2eca7b2125790964863bfd09196244c99da96af6294b31c87826a1e968b10f43a0abb5c96b18e87cec91a4b4b0a5c9542bb66a3466866d2ccb2ed0e43cbb4d9232474b57a7c84832d3254aed0e48d36224a16684653254d2c4669687a5450b355ed51437b98e87b0d6735))
(k 9 16 0x12b4b90f5da7c13e9b879ee23c875d8c33de56a92764ee4227d2e0ff4ac8487acd4621eb313b7fa5576d51ee2049984821d43094f8c326e8fa76ff908bb10f0f26ef759850c24849fef795ad4849fe26cc30c64d8fb09276ff5189d26e9abfc4ecec1f66b098793521212e9b7fcdc4d537332127fcadeebd09b5195e1669fabe2219b1115f052cc669297fcd52b8d85e8d559cec5789f9aa6e1e1370f053bf64e87a6e8b14d4dbdc9da4ea30f22dabc7f95e213237b90911b3b87acc146c310e3dcf61ee9b619aaa923646deeb37f854afca729e355528710f6acdc7b844a8cf79c8a96aace13352127f96a30c2d52b2726693c25164bc5d0f6ff2d5ef2b13b172839b8849fe87d6c98a4e1edff4b5390943c28e76ff598a52e46a841a1e5e2949f7bc2429e967bbfe56c78cb1448d7648c7e92a82c7d5e2121fa955c9761273dd42c35ac657a1730509f4b84ac550520a9f57c7c3145daf65e7f82865e7f89d25c59a4586bd7bc666a16b271424aabc3fcbb2bd932524e61869142c32edfe08b2bdfb2730c50937458f759bfd6a2bd270a1579475dbfdab19908618975c8c32e60a84ccc2f44aa0ab93045552ab54585552ab9425054bc9c5c8424ff48af44a94d8a92eb91728493557551535feb58cbde56cb)))))
(br 135
(br 104
(br 93
(k 8 10 0x3d47aa748c8c17aae43d4e2928f55cc342a5110d543ced7241456cf6f712542a1dfe31c649254b52146a1deab321a2333b24b115c919143257f8c14b44d89bad8d510e9da1c85eabf1421e494a863a28b49234a1618274a8a361a28a3caa692774457212a4c983491462551a31c9d2e50d3cce5eb0712da4a1a26cf5b3a7e26c50c645cd253e1fc29248cd5293dbdc3565a08d7fd246acb50a7aa1d6627c7e952b90792a6362769b13646bd61a122a96ac844d67627e362752d6ac644d5824752f15b46b5676142c1a495b96ca4ef13)
(k 9 15 0x1671917e6291959c4c9d89d4d9aa466371f08297effa48254bf415727b46c4753a254a4c15729b8f93f4b42ccb6b989896c9426d726192d5fa547fb14d58caa411aa98685ea23452a5721161f50d28552276869b0f6172a9286a2a7536bf14b92a3254acd076189489b90c345ec6424a7b29250a2d66232929a4a48f28524aa14daa5fe2529b46d3b0bd30cb312d5997a9b90a7449494d252d4ecf61fe5cd252d0ad9a98a92a8536a989bdc7a95a4ed113d5722151122250cc59dc6451c348698af5538619724ed527b14a7a986275728b8391124251c748d911a5b0c45bfc25f3910e52c861a12254a1c16d4b218ccec29c46a950a12564ce5220ada872128e728d4ebd566c723647d4e29c7aafc52cb68dc4d464dc28653131214365e28c978e8a329daa16f076391318f372dced0613b54a9cbf05faa45fa5d7261c7c8f83fa857e2853b47d4ef52762d2b3d2e6a2843fa1497ac93b4b5522973523e9690535542a99484b99428697350a994a14f5a4c4cf62764164e61bd452539629392a54386a9c529728e8a1146539e5ea61861ca60b07458c313b1d17e828bf4152eb90a1b39452948fa5c8d9fe0f7594ea16422b47d1fea5102285217fa1413e52475fec5a4c4c1e672485394e84dd43217f9392724ea5d72f51124c82b9a52e5155251c9bd448ed5d1f08da8cee524ecbd0b928d1a3cc7c518a229cf2f59cc3536c1))
(br 134
(br 96
(k 8 14 0xa947442953090ee8ea12bb2423d8775d8b754489c25421ec5ba2d4e23a8fa8d054bc5154944e5f0911222c972884252f28a5cca8285dcf5421dc9f26f5150cf3214dbd43d54e12646aec8b8390520a46c7acbc7ac74f2a50af4753e458ee8d4da3e20e2a54e143353d4a54dcbc1dd36f709f388da2aab3cd4f625ca93bc4e1231c772a28310544d527b052557469de0ebb20a2af3d4160e8b152368930f282aa49e1261e552a52af053b90545a6e52b91134d8476a29b548a4a6c27d3621d168509ba4aa6121170720c1e516a720a3d47acbc5c94f1d3c89350c27ae51a9b9cb14548933b85ca344b9dc2a90aa93d87a98c3d9492e51a4f0691ec9e31aa484a7d362aa4a6a3130ee1527794ae43f9361f49b4693e14a7f10e5c94a8d3b890a948554d2576bf)
(k 9 14 0x2771913a2e4f55ab2444cf7598bb3dd722d499a76bb5fc245d8b5598c72d58a2d4bb5f8b50899c56ab313622d6ac514e48e26bf0f75998a4ed7f19548c32d42768b83966277154dbdc5a83ca6d5259852aa4ef13152bf14e0b52a677594383baed7e3fd1d7bc6446c715a9762771d4a5ee2bcb51363daa411a773daee262d4a91ea354eebb5fc25735117e0bf26d76b98a96a0b5314d5ae8d58a8b51eed5a8ae5521334ed2f5dc54a8aa48d9168e9ea2ec7aa2c97cee2a4dc21d673ba8ad63225c851134b90aaf17e46c319ec62a2d0ab50ad9a8ad62859c6c38869569ec38a2d6a18645936c542aa42a2712e60e2cc91a52979de2644c2d4f6b95faee12a1136354b55983dad4bb5f8bf2bc59aec2ed665f96e4dc7acbc2ed673b8cad5422b4a118e43986424ff10e52cee3230c288c62a91b34a1d5ab50b30875a9ee764d89528576bf548bb0a13d8b5116a934bfc2a4d30926c454bb8c9361ee932765dd0d1a24a89ab552af07b9d9095dafd9321))
(br 122
(k 8 12 0x5ca2607b5ca859a09189942b95dc24539720b94d97707177134de12c112224572136cd40840ad6322749796a5d99ab90cd40b561216a66ae622b309b102b366a320fa59a041f4c5898b959a44a1848991669d4dc1ed9ab988883136116a726e6e7fd2428b134de133560af43154e598aaa0d070c5538954bd67192aa6294e1e60e59c457215b5265a2364a2ee32b3649272b4c50c545c1c1ecfa1f66a2928b62a9d82c708cad4c75985dafc5ad0c49d6b1f1765aacd323345f966bb0f629d1627d3f66cdc5abfcd55089b0bb5f8bb1024ea2d37430713d9aa28a9f4dc7c4589716c9f14e4da2e6e1368b44dfe6aa858321)
(br 131
(k 8 13 0xad18245cdc8488b5487b26d9ab90b5336223348c99b29509920bb4ee32b52a489b245ac241532964b35024543d8539427145ad44db342bcf6284508e288ad516a91421c56a2a26d4684696a7b54aed72b31922a622849825d83daa41ed9a3dc79a89827d22a0f6b507ba29e623435c8a92768d30c6485dbdd735111913b3daa56b1159b1c24caf4886aa4cafa88cd15945aa542176b94a5920d554c4cb9059c4d922d457aed72910599ec8b5a8b95da86320c735632b31666494954922ad17a1ec8b0a8a34eebb3e8a92ec579768733566b918e548539668b26d22c50c39485993e7f22e6e2a4cd13e54abc8b0ee4faed72a18489f13e54a52187295dab4425164db1427d361dc498ee50a7d76252a118a949e50545ae58335)
(k 9 15 0x19a46c9b54ca48da93111092456617264af448acd5e1115c86748acd6a3dc409feb312250cd5522e5090af4ed2288a9c7fa12184912a676b3638bb2d439a525c818dee9b2cdfea90b53561213a9b1092e4f6b5172bb50cd43558607b1cd6b37356122b656d6a5da845a9525da76b37fc857f1918a5c84da841ec9b2cebba48bb26d42b91aa5fa364dd36c5848a1050d2cf661ca42d5431917e42536c509e0f65da3449b54ee13e1ecd53bd56122bc4fa86320eebb24c7b9f82da4c84875455827b07b3baec5d95e84aa2285829ba4ae55226ea108128692b91728db145a8a97f8a14e88daa58a1377ba6aa913eaf5cc657a16a5499a12f549f6a3490b39ecd5578af334b51eea8aa692b905cad5221eebb0ce7ba965dad5420618aabc3f4f75caec508f72bc3d99d72b515e7ba6e16cbb7f8af3dd72a9a4c6462a5a9e88c8b3abd72812365ca443293a9b93d46572a19a89ba049aa460b6a92ee5eb9a4c25660774e9aabb136548ad60c7c8c8bb33592494ad54acc928669ec9b19a5b9b87716a66a92b39494b1dc5dab6b37f9196aa864313)))))
(br 123
(br 104
(k 9 16 0x2f4b31aa12e61996355372986a2220c6ac4ccb2b2294d54ba6e42c126a6aa4a3561a8881ee267facc7f965356269b90aa488a0e4fcb3042ca5669d26a4e89194aec4d525316364e9aaa912b3e8b7989354452950a5e272d050a9449576b9838bd222b927c7f93a4f8a36aa841aa6b519662e47ea42c1166a34d8d53fcb95242cdfe26dab2116659cef295da3627230c34e9524a460952b930e0e137210d51966aca54a26d72c12768889294a42a6e42a98682e4794dc45290c5515238894514a4d4d550d2e52c103dd2e52a914b2eccb98bf45d8ff27442942d54d865a94ac8b69d0f64daa66f21252215aa35576484619376926430cd54d9fb594a53a13661a75532d89afc16e54c849cae61a085a2ca52d3f4548a30f6a90ee59aed0e2a4358eebb17659552b348c8626c90c74292b32d82304bb4d92b1825dc1ccb93888a92a919632e6227e22c13f5724ac4d9530d0a995c843066226ca12cc2ce56a990d94127215694225749549ec55ccb94a92153374ad4932e428d7f863c84fd149285665faa465a6ea185ca6ccb609530d1824b5530761c145198e21a32c98c4c6d7faecc7908ff18e24cbd32dff212272d48859c4c49e0a25cbf4aae46592359bfc59a8c599867fb1dfa12a197655c92d444cb52cc413f1108b47af5722e597271964d9762f4bb048d2d06b33d92d32ca119696acd1a17e57566a596ca1aed3f131965e8a1166cb3d8a124a9ab2d1aff0a5c4d66295258897a4d52522cb3508435065098c4197250a2ca591652d06b365b0d3a2fc49a3426c6f9b92e5f89d50859a34bf24a86a6e8da869ec312b47c9c9684b87d509263614a93242a14e8fd24573130f645897117376186925c3b91e4dd668d499252932150bfd5319)
(br 134
(k 9 17 0x172971cd1a629dd5a18b2b252cb5288d3552b4d85290a88a6d3ec1252609518885297a9b90aa45c89f1aa4c58b5d1094fa144da6a976085cb54314c318ab9a8c440d2619ec9b22d8b0948552a106aceccba88bf32d8210e61b2c619fe30d7ea990818d86a1142c512b5f92b22d96970bf9083d9172ba8aa612294c32e461972c515161a3aa988ad46096a143099a98a4247f97f2154921115988ff2fccb909a444e628d8bf0bf7fb2e428d046b2d5e4c5732fafb24485861febf0c59b97f11548cb25217ea990bfd924c4c51367fafc4be421de522429cbfe56cb60832e73311394de37112a488ad4a292b9c89ccae6253c2bd1b5794b05730518a17e4cd2f65c256a097c558684a74c525621e5e2be3a7f92f4dc45d0cbf61ad5423fc20d375998a5f8af2ed424cc2d50e57cbd97096491d4245092a2d5112866eb30875092a4466ec505ea6e6695afd5220b1113388888a94c5a8aa42a32b17a65ccd4a31ca962c244c63697854d5cc795c547fa12474812bc99a56cba89334bc992ba476a2715091d46d3388ad57319)
(br 140
(k 9 15 0xa92f4a5976c70af17a915a85e89196c4c41abd922272d4549bd2d4206989a3a1c4a184ad692b31522cd2b2944b93e59b0d420a154c24177234de421213daa656ff648b51374daa4285369d2564ea6f0926625ca99bb0c3e854a6c5acacd228c97136a961bfd7abf0349232b5084dcff90a85164ac4de127fa642bcc344e6a9591d10e3dc4e529b92b7fa85663fc7fad49111312b312853a27445a85ff21090bfd6a3fd223fd5eb3649091221428b61cdc8499228f21227352129b1364592ec350a74143214acd213745a8586ff5eb2c46d115997a166ff578a1087508a132d232b2224092b48acd6a0a14dcdc3d9374dbfc2d52246c44cf64dbfd433521246e2616ab326dff2b54817b3720d23090b35aaa58ec509ba4a979fa2fc9799a6c8b54836c5497bf448cda4bdfabb11aa9226918cb0b645d2e6e5445da865eb55983f6968dacc5dc1d8e55c9889123566cb092a562aa112250af4c71665e9262cc8b26d42a91224088a93e8322cb35088aa84546ba20e2ab365ad656b9)
(k 9 14 0x484b90bd2cd4222228612bd26e4dc9ad2e12b35a85256b110b31424456a9f2a66e6ac258a13ebd48425349668b53357a2d642a115a988b32f58a2922766acd26e9f03fad66e4eaf5430909bd254262826e6f49888ad49461936a190aa450a2226a26e2aa131552c15f92b10995ad454891509290a959c456b3709b9597a1766693a4552254a8488ad567235c8b518aa915a5c8a362af4968b52a6569a8a926a0fb2da4a365228ccd98acc2a56626eb31229565c8593130bf26ea1848a11524d98630c9f66afe2232445b3482aa57216b09304c90444e2b5459235dae58e26ecd0cd38ad50917e4a5423351d4256aa9022d1aa991846a2ca9829292528d11d45aa56ab92268ab25664c42a57e204915aab452d6616665cdcc75a97ec5123948669524316a5ea2e6ea117a4dc9b4f98e1369f5f89ba6d8a65b045e9295998ec99a92341491863c54cd82cc428a9b919294c60ac10912d6261ec50acd9a08324e97155cb2431d8a5c8b9334c1136a95f859922ad196b910a65b156a15263ab4c5196b9649292e45aa6a5858b3750c265707))))
(br 132
(br 119
(br 90
(k 9 17 0xbf20d2e5b24ecb17e25d5a49d72bb1199d9721277acdd968b0e24ad1b5386512e716589da0446d2b54c441468188996c15684baec889029308793b2d7232c5f99a4eec28117ec114e6697f012cd548d89dc6e02256c77a8a5a772f4ad375f9370893d52f276589ba7a13e61d2e568b09fa968b95a5e22e4ef523a1032f6384ccde4e2768113d9dc05118da4c25e4ecb5c9ac4cd964147ab3444ccd9d8f54f98610e66a4cbd32c66a2af597d85024f465c64f548846e6ead3d4b98884ad8f19137a4ab232c7fceeab2713723b559d97b1b80a3c9b94b5185fa97075d8485199dcbd8e1574467a80d2cab97a1ac879dc644450e66cde36b31018e93305fcbe66818c856ceccb25e99c649d9973790897a42a925c7321497af429cf2232a73590f3b8dc348e8a98d88ea5aa914f4de4f714883358f1d25aa58cd5666f2728a9c90a19a939dc6e0212f45a6445a9c26f2745a7c93a36a36085490563caca598e4166f2713754c6e22c511d95906658438962da4c43b2e4e21b2f4741a48e5b05b9fa672b0875644399b559f88733676274ffa5a0c958b993a966b0b9978bf21e664dcb993b2d2e1ff4b5189b85666e87161669fe43aaa9795cfc4ac54c64ce438838392e30c879bccc19affaa92121cb9276ff8c832d25555366f27186065a4c9c97c64446929acad724bc0ee4e9f0179950e4d54d2bb0e6e232690ce2bb0dff4b4593510e21c97a426b4b9555359a5989aa9b2f4849aa9acd26aa6a1d17371219d8979a91549ca926aa6a5e5f198d8c34bc4991eb72769990d173494665e970671fd7e1fe970712da788dd654d8c888a37153feaaa4c9d76a1)
(br 100
(k 8 13 0x11924e136858dc044dd298db1425d7e0855bc6d361a41ec7d8daf4f5538a72369b0cbaa87a9745f9cccb3e9353d61a975688d89b5f9fc8b05d32d3a2cb217f8ad26e3686a5d42c112e1655bc6d365984d9cc499ea8b262829ea975c88b2269705ebd52e45c9c42a6b1b50b3489a3624266a864e10a9b13b80aa48ca74227613fe5a9890590a84d20eeb92a4b3236245218985fcce0e1748cc14a79eacd93a84f633480cb4aa8b32e483afecb3b131b2933aa8bf9aa842849189bd51a2cc3fa843b8a19396c338eebf0fa5c882cc519435429797aec4157a9d84891b2f7a92141487334f55993313acd02352ea72752623280a5c4ea4d7a7acbd724bc11e7b97af4959053d860a029797bd55ac7)
(br 95
(k 8 14 0x2761152a4ae9b50b045487b1372ba6d42cd04ed5a4ad427b13b978494ec2a4fa4288590a84f61432f65d2c4ec7fa84f64c4f5434318aea14d886cbd97336087b4acaaa562e47fa84f64dccc5293e1fe89a84f74b66a5c5b8a14fc28537331134be8a314b7286527fd2d823d4a127e9987b26280cbe97293fd9aa3086cfd478987d0a994a850d9793311a40a8c9f276509fe0e143134ec499969d9432f28e12719838549ec9bb39194744bc5543335c8f51297aa6489a0e41e527fa84979fa5251d99ae59abb)
(k 9 14 0x11b07b27d2f4b2372f0d68688b2b2977aa6b212424d4f5315123d42bd5d3e304bd2ccfe13e9a9eab926abd4bb344c5015e92f4cc4fa5ecb60897a27610a358696ff25e9088ad54c52aa659484bc4c87107b0a8d3a296a329295c85fec11825e96612b99b0c9b9fec10ce42acd16266bd4b8a5c1c4fd5725eb63d465a5ca441e96ff51883d8441eaa485eb2912751e92a783f91e0eff5db35432d1224ed8e13b3da5e810a93594701196569ea914b86b122999e499a4e19c9797a8d4225c2d8f54892e50897a5c50c9cd614327143331967aa44f2bb14f5253b499ea454f51eb4d5253b4bb1d7319093ca4ff62893a22b9315522447fa842852e9fa8e1dca4a5e5e99881244a1142285967acce4eb95d82b65654b143d4bb1ee4e16c8b292bb9782da344e51a8b13a5492e7b11e45b0e56b96382352f1ea9f408aba9240a4c4baf662b912b4846197333458873fd135193314b89af52e256c32f44c516b9939131317ac9d76a16684b89988393b2eaaad09765ae4938c710727aa8c72e4d6f513a4d94e49cc7418a308393a9d125ccc41069f939163fd4615a832358ec52663689b22c99a5e6e0d2594cb3106d20e4e4a667551373d8a721d3761889d865ef54e8972ec48c9c94ccd724dd2b7fa858305))))
(br 134
(k 9 17 0xa925e43a428b10e9791b89a42970a93148710e9795a26475219990117a18a6b60cbc53967216385ca5c25d428f13b4593b2f4e63588b43a9c14287428a6a7650a1d52b38dad431d5a5e8a732c354ee2667d354a3b382db2d2145a6d8221c409e4304a23ca6d135c8b954921166c710759aec59aa463b147a98e3545d4055eb90bb26d5e9d84dabd135c89b2bc4da8d8ac146832d7232d824be03351ea2cca757a344050ac518a1c56628d4e21cc52cc8da9d0a5eaa56a26c4da42314a943a2c4d9529710e4bc3165e54a1d16196874bad44595211629d52875aa8c6590732cfe468652e53662889a6cb354abc8991326d2e2368e83aed432302851707121099389428745b2e66142a713743946b38d89e8cb97a0491a36999072cccb97a8465c855e2cc91c1c83a5ecb5d8908a34196ab30c2c50c5a8a42a90c225c8d358513cae58f19133a69079a865a749fa844867e99918509664dd174705496a9bace3665d34629824e8c554d94d220e89aa48da273526a3156a5498f3710e41d462d643193d8c12ec539662a60ea314e28e9fc8d3759c845188dcfd5e1673f5dc4d1a29ccb1ea659c52117a65c040ee9728d5a2a54e2b451bd53665b0432e8a166a9a6865b05019a845a9ccbaf8a148632af1962cc5a88b438eaa2b2e46bb202256f52333b4181d553010e246bd54e1c5015c9010c21c577192a566c797b2432d42609375487b0b950caccb1139d8a92050116ea195cfc2a6769589bcac4fb2e66c14b8979429b119408539a55226c44ebe8d2ae27a7ea960ced464ec83ccc27ca9438ee1424ccee8d3568e13ecb83c8c9d9471430799c6576bf)
(br 99
(k 8 15 0x2573b4ca0c5765e414795ccc4106879592320d662bb2f08f20d7b059ba4426abd56866a0d8a46d4e18b2f4dc48d374393726e8966ad491a6e1525dcd466ad65ec95985998a5ead408759ad4b90b51e4a997b15263146b4857b191725eb252d0c95984a526a962b3657010c51ad3b8ca4e27719598a73148ccec4f91e35677279b893888ae59a96ad4568c52b52254573191195381851e4bcbd5ac915a489725b891628539665cce4cda78b3222b943986106ad16529eaaa0e729aae43a94745a9e4f0595bd44597613b569355ca0e32095975725e9ea8f2cc45a56c51ad6a4d5924645995ac9518c908f5a992b90995ab159b07)
(br 89
(k 8 12 0xc91231432b43ad45a942cd046a859af516a3342853b18b1133ad6260a74dcd6152a127e2af4b95a150eb514227e9599d375a992cd80c6c7fa3610e53cbdea27ed5121948b5465ab2f2469fbfc48d19aba7f1b8084496b293549aa5f1b16a6a98a514d546d0e5bcfe2614966c8c4ed2e0ea3065d3e462972f1931b2968d86ad9d460b645d9d9b23809230cb918cb2e4d5a5cbd1b8c864a0a91cfc233210d58c912464ad404d55acd6974789848d72285522d440952d58cd2c29d01172cd919450f64399ab911a2056ad5a5cd60eaf2262fe5e4641dc2bd1aff808d57ac8c4c592828a90b9354ee8d91c4c91a028ccbece4ed4926a5263226549252a15fc4c5251a6a9294853546490a34d589bd68e17323246a11192a646b514254afc5f94f9185ad1491942648651c56ab917e2e56ad5a5cd60ebb)
(br 94
(k 8 15 0xa15a8ff51afc49d1e0bf95a5d4249d76cb13a2d66e4c41868126e7b5aa867e1433f51850ad44dd2e5ac9c93aed9628caf62905262cd0831ecfa3258aaf5cc4c5a97e49c5aa2ca31febb508c3192914c4c10c13351651976a19a89bc9c5aa2e57070659941969a32cb9b2a6b2f17265a7d2d0d627d47194b84d9873549c25cd6ff14b1b1217faec91a36a3335424d44d546c56494b4ad1b1fecb5a842b349a9fe9fad47fa8d7f0126644e7e32c5fcc48f2429a9130b789cfec2a14e8c925689c145793e27c60cbd3662c8e8a122c5082a5e5612e9b9188f116a193b357209b1ac4da86422434b89a5c82831a2d432708f16e44cc353632a14b88f29aa193ad42dd7222ca8cad424db366ef5)
(br 84
(k 8 15 0xa114f2b26e26e66142c39589dbfd461732f3fd76bf0b550a6e284f6518a316a3d946a19f8ad28576415190b54984fad5422224dd42b51115ac6c4456b27958a10a136d542856b499fa5c938ee508b0927a4ad67ebb20a8c9424167eaf5c8354f72719251d3727d431b1110fea18dcac5c9aa222b5324b6a6ea18dcfd8b1307f28c5a97ebb192af568bb2bd7222cbf3258a1722e536af14b7fa8c27d7e2fd72bb0b55ca2d4216aad3145a8b950a2e57070752bd92554592156a12ba293b2be6ac91023985d8e74947ad55a26aaf26b1926e83a269f86b23e56b55c835ab47f9727505393657949928511e4ae0e2569722ca353ad542334a313f8d9fe692569fca4458ff519139f91b14e8b95ad497a5623e7ec9629674ac6b0b9186815aa84252a15acfc978ff91889a5f29142ffa59299fa8c59e5e839679faed7f01)
(k 9 14 0x3299250b0452c93cac853588ecdd42b50b59b936142b51272866ec153bd46484d93782bd58224ef524e9b9ad6a2ec7fb0449c93bfc61cde32b550b2c5f9969b85fd2d3729657977190a5ad66f271962bccb6aa6f238084d99632d5e4dd9a5dc8c41597277a86283dabcbb5c9eb3f1aa15e50ad4284bb25d967ac1573271425a8bf2b47aae4cb4bcde262fc62ad42965faecaf8c866a2caf262bb91ae45d8af0f55caee46172af4197e2b44595eb95ab54668a5a2d6b378391912760b2c5a8b55399628ccd2ed3f4dd7f0117e15ecb9786ab2e4e22cb53366ef51964d99a40493bd56a8da864225c25dea62c14bf11622e4e4b9018d882a2c975ca846097e13750a0a8b25d72cd1ea4657e182975691349c8ca4e814444ba4ef55c824ef52fd2e3fcdca5a4e444714bae480c6d4204cc9cd661a2c8f11d4450593ae4aba231b62ad6569f)))))))
(br 126
(br 104
(k 9 15 0x11d32c8d84aade3aef1525bc7c5e9765491b5bc4c173318d85dc746593654976b9808a3a4ebb8985ccc425573111aa9384aae63b0113665c7c16c6b26ccb515825d93117a65cd4955cc4d2f23091c0511136658c39fc7c2e47da5c4d2e44d463fc1ff4b4ba8f135dafc4063612f1b13a07b59a4636a312d485de276ce59aee26c90ff2e576525522e58e2f4b924e6386b4c5ff211722e64f1177873061c4636a90c3ac972236c32e4534d2a4bfd529709ba2a36a38f8cb27d1b09fac9125ca5c525728daa48da8c8d9fe52572bb89c143bcd61de3248d53c9d161869d3fc49d727fc147f89ba2d7261a549d8f245986d54b8b930c6f22697b24aaa345c986978d92718630e6693b5451c9749d222dc974d91f61c6d4628f1309777c9c51e26274aba34a4aaebf09d77a5e5e44cef13acb93ae459a261bc9777c6c5ca622e67651e2632e4e4b85ccbd135fb549397a49d9616e43aca8d10e4bb5676ff5d88da4e22c2ecee5e4be4a1073714b888aaa3676ef4a8a7cbd2746e0ab912e548a92ce5a93a36c31262aa9559453966d59dbfd8f19)
(br 119
(k 9 19 0x27cc50c5254d2237134fa3ab524a0f33b46d5a17e30d1d46d6aad1865fb16222227925cbf27661966d5048a56764ecf212295968d53fd160d2ff294a59659da4636b58caa44d8c711aa917acd9191b356322ed235f8d508b355232724ec33349b93b32daa3358f1d13d528aca463a1131d4f59b1b5ac04639314051126ccb4b91b0d659a2c4ee264aaec4ee62c70c24ecf21e44ee4e4f636a59accb528914c62a6a95711d4ea3640a026947c3d93e4ee3b112f4cb4aa5e3247c4585ed2d8e4bd3349d771912e5258e32d495dcc44598e44d494bc460a22c49d1b2f84bb54b8c6e7624ccb45a044ecb34984bcf55965a44476364bc8dcee3223b276589746e3f0123e25c9d916c7918cb11ebb26e8ca2e4e29a8ecdd3b4f637115a90144498a22bb5fae422662809964844f573111ab311362e45cb567652d5532e4f011014c57246d3665a3646196ad24e8dc04539125698a2469ba7a8b5cc456a25b131722e627115f8658b98f91f62ca44f55a6292347c62c9d73110a79399a2058a25c62c442364e4cd2ecb5ccc60ac10d294842cf525316368991f29c8dad46399ab311b8991f1a5fead90889c6c2ec4bc6e264148d1a5fe31cb55ca048985a9548f9a5ff210fa1664f4144b9ad761ac97a3cb35aa463223246d8e5dae40ae9b8db3602c9)
(k 9 14 0x242c91465781ed6a5fc444460a64c6e7e0b94fb043256690abd971f17e25d7a2366589f5ea5c59aed7249c5a87b304a95f859ad4af14955552975ccfe2225cb5324274d59f976bf90c4c9b8a97f89722c97a26af5c8bb2aeaf598a926e599110ff49d3b4bd02a725eb35a93925f5d49c1fe81a497a88d2d06b96389d3545dbfc7fb2e43190c122e6e057ad63a2ec6aabe332f066b255f1f5988ead4c912223d9a64b144451347d6ab90c95caf4668b944cf62e57abf15e6697e2bc146898db3592045c8d1b6697e6723e89a36875aace7e1aa2bccb5cc8c539964dd66b5172bf05ccfd2e5186a97323172c957c7c5792e2cd92324b32fd525c82f57297a589f16a64ab45e95eb913ecb938c92fd2d15a32d73275dc4e6a17e59ad51f16e4f94e2cd1647c9f89f609ac30696a7296bf26d2f372264663e2329bc7d4e2ae53a3e9bad48992f4f53766b25671b08b5a99615eb5598bb2268fb057ed5908569112f45ea22835ccdca594b8c85cd2cc94664e919378da9c4751b08966cdc8ccbd6a26ecd64acd8f01)))
(br 102
(br 128
(k 9 14 0x13764af416a9f14222d6aa995854ad58ec511622d524751123d0763823e22b53244456a64827234d955988a7e0a8b1114e56a6493982a5e56b912d475395a99223428d82a52a44e552b562848e3a975c9314a498a2c9d9471f24a296a32ee5b072922e6769584aca5771d50bbc5e98a598b731c8ea22414b589a3ea90c72848fa6eb554b141ed5215f0546882a6ea9508a94f423f3954a256a22592b39f88f2ccc515221d27829279ba842dd66c91279b966b50c554859d2d6a139549394fd7c16cb554b1450ace0a6718a0a988a5ac511154acd6a2cd92c708f5a84aa6d9226c9cd7e0a9795862a8c5e89131ca318ea9182448bd54a6e5a972629485c9671d9b89495262d5ca396a84565724490a50a7a312314b323ec2a996854a5495b14b923e31d66899cad49e8b512949b1d522ec670ff96b1ca95984b96e2b96d361b542c977c6c47d5291849aa56a2a592182ef48c448bb77a370515f5b976c94d845cfcff3545d95f291463fd1b3556a146ff3546ac6d8246d76ef508f5224a90ff7a9062bcff11b1b448af236225fe6f54c149592931dea0e28115c77b1d120b6a30cf1b07b49b1d52b529a2b91f4ad0548dfe3bc5aa0aa98d9236a895bfd1b9ba841eca2cbd3740854abcbb7f8a926c4f6aeef4dc2bade362558ec95983daa46a8a5a57374a4d6142a93dcfc9784dcb63e9187b4ee7e2a4efa5a8c979fe77aed7f21)
(k 9 14 0xf51165f891c551b50bbc3bd2e5da4e8dc4c2ee47070f6b088dc7cf548892aa493bbd43051766385da864e2ec5dc1c4cd425d9494cd2eef20ec71de8f94222c839ec1062aa2e0e77a7d7b2782cc44a60a41424ea154b14bf898a125705116c5142bf8385cc15157a9071431b17e2e4b0a0e146a95fa472950c5423eb9316522e45cc9e630577b04525662cc5c9432977850bbe0a2cc285768dbbc93cc6260f65dae4ef17a9589aaec50abd6625a9513a57ae58f1583b245d81672564a54648c32fcbb22ac1a4a843fcc9146c144845982654a4648bb92a746497622c670bb3db2692ff50c15de1130513e4cafc2f41ecc3acbbd3a7f86aa6626a17ac842d5052572713318f2b828418b545cae4f075c92b12a51d3f4dd43215f85096a5c98f2b0a917989ad6571b6285ccacbf13f23012f2b4fc144b9374f89ccad4b0f73763ad5721374fae45a66e5caf543270995f93712724f0517f373d9872950c85eb11))
(br 99
(k 9 15 0xaf2445aae42d552ff1055cc4417261cae220c388cad1982b4488831573115a852986d11379daa45998644572b58c898ae59209ccdc9cd3e22b982c341231d30d6a97891152b930e0a0c388a3296ad4c915a14547aa57249cff62c1656214a91119c90a30caf549e42be7286ad4938af54b24414c35488ed2c5c98705aecdc548316962e51d9ba4d6a6481c673272a4c582cad4e2a454b249ca5e968c34766e30cff95ad567011192d57225f3164982035cb697197f8474a568cb43d92d34972c91aa2e65e24d2d8ead6021a28ea944e632b90a513743895a2e96b934a3ab588bbc16aef07fad56625a9130ca5bfddf19548f50ef5a92b252ef82ab58213b3495e0f6af56c1c958a38384692aff12b074bd662344aa97274ad2f53bd59212b88bbd0705992b1177c8c83b243d47abbd0e3fcf515e7aa444e9265ecc52b1917aa4841c46562c32b266276573109d98af49183da5e571177c15731526e4ae0a2f4f5232618ff30c46522bd232f541cae02232a530c49ca9466974315255d2220b2724f19528bd61cac5a9199593726e93a570560bd54e2b47f9ea1ff3b4455b2b12b7f835676ff8c834bfd923d52346c529ea61cdc1e48b938ff10ac354cae0aa7688a90c33fc7f88952ced527a8912ae96bfcc30618cabc95a32f580ad411b5f464a99da022bc3d88534c05fec913b5292b7f93b30c274839dbfe3211aa51ea911497faa60a24454a1592d1598568b38c91986aa48686188759ab42cdff1914a7f9870d5484ae3a8523a9323a44bd602b516a097cc69695bd60a2d486c155ac10a911934aec4ecd2a710d3dab44ecd2b37fb248c992126594d59dc65fe88841b0cf5256939ac5394b3182b45df21)
(br 96
(k 9 15 0xa95f97313082ae53e2a41112c9424ce63055ca2e561fea12b57b07196918a1943214f91332ca7272a4c8c525fec95ebd44f8f54a45f898cbdeb5f648bf44c5d9365091308ba1abcff658a4d0deb2191c34444ff56853ce5ea22c93c4572136f5093c1c58696ff44e52a19683fe9294ab4525297fa8425e22b928a5c9462845ad26422e4a725e72f5918f509b32e6613150bfc978b93dbd696972225083dd2deaa30a4a5dfe296978984b6672925e2851a1e4992e53f3183aed7e0bd34cc4ff14a4d48b98ca45162232ca194ab4999969c865c1d339891f4ad3149e22b982bbc54894c142855313629134c4b514f231530512e889115aa462722de8b1182ae61a4143250554c4c54a2627c82aa63e064cc4a145cdc4fc7d4f210ee2a4414ee4bae42a66ec58995125e89da5211219bc8cc913789939117455cc153625f0548c4b85cd143253662cc43cc75173753c344f97a4155220a9f142a962882b146299247488a3b279ba9d162f482aa49b152a706b5aa0ab94bcae0226f010405113ca6e6e1370126a52c4e5a97090cde1a126314d54d92f3789a84146a780888ae4c304bc45729b9b897069939fe4ba9e560ee9f122908dea7136b728c54ab25ca66978f8508fe1426d122c55191c2a52661937371426296c9689f88a5e2705688a30d5809218697a15c991729f88844cc42bc0480a26d196a5c49e624d893cc5461164dc0498c444dc866e49c439473112152c0421d463f92e62c4c89a6228e02256a5176a5cc642ff96a84869015098a0c54ae9625e7b115c82b48988c4c80bfd46b509789850cc6421f51386850c8426321428a92168a9b80b25df1b)
(k 8 13 0xcb2fc8f2ccef7aad448dea839de1ea9d46c61a5e3cc343c9223bcd23bd86ff2264354a3bca51a5fe3bdea040d84ce93bbd86b58ca842d4598b350c660e11b88ad493a5a5e8ff2971349d431977889a1ca55faa4464f591a26252b5839139f8a3acd3120a5fc1c2fcb37f94b2fe0f199a92317e19697978bf83c661a12a35c9c8b25c46c535432725d2a0b6a125e5e24ea189c649982a666a1948cb09719d424cd969d98a22bf14220f399892788c15deb90ff1217fb2e321febd2fcb90cb2bc67a3ace26172b3839071febd7a81b5727a9334be32a14c41ff1965832d3aff5fc861ac9)))))))))
(br 123
(br 101
(br 120
(br 149
(k 8 13 0x869a27d1a29150c6a8ff68a6c3fda31909b6a9052368cbfd763fc6d1fed160882a32ff09149887244c6435364d63262c257aa1182212c510d315f2c14d922ab286419535352624c5098a13549d5d51142285075986c250e26653506a185ea85271948ad422aab26c4d88d55b15f2689191068d1f220e1a3e6861b4d14351a4aa6d7624e4dc348ac64c54b91d0a9a54d1419533193324527270918a899a0e1b4315711a918aa1b194e93146453632f911a23582a684ba2ce21074312b2724e43c65330d5aae42324d51943ad4c5848a198a16a5f8cd4c2f859438b582a3421d1a0d30d4656af916a8cc75722e4d1232bb2a6a1ad5feb3)
(k 9 13 0x122c511b62acc236a15797628623636bb5c846dfe772366360851c458af90af4897613546a45662ee0a12a5093a51a2cb32865c96e59a448daee2ad109112d4bd318daedf224e8b176ff1867f8ff5da3af909abfc24dfebb8dacd6a0918dacc4cd7228dfef96288aae44a98b3911531586938c3236b3147537f859d4cc51ff359ca4454cb37faed7a1172715348c6c49d39489392bc30d5e11b3559a4459935a9aee36ff68c6461862c24c317261d244e57218aa36191546523535e82673124f6754d3a59ae44cd3a24546c3116929394d636af68811abb5c98b2524a8cccc3258a4952d5c939232916184896abb98c6df30706896ac32e5062e576648b53445cafc6088b5a972455a28315e15ed12fd16c9938b93445cc742e43c9a2831ce4ec9136bb10664a3a5d9dc5e972a3893a72b9418b98e8454dab92d57650cb7314329a25fc9d928b9d8c3116b91a25c85ca74a35ece4988b55caec277353e9394f4839a3315cb246189b13a30d0a5a9dd82254b511a770ea4aa6d722d495195931d8d851af4b909d5cd1c5a9a206fa3a2c4f5ca0c5a83e97e8b5cc7424cbf1f6120eeb514d93a3a9d5cb26670d))
(br 100
(br 137
(k 9 15 0x25ca31217e9143d4c58c9a47ea349392e12e4faf909484ef0d1314553a5184765b17488a9c656122ab4cc48ea5a498698bd456a28c5b88d5a97687176465561ecab156975b98a9190a544e92e518536568bc6450c84d2122a13044651e4352eb521a244a18ca74f616a4ea3c4ea4c4787d24526bb0c548972970c54652234a8ea6bd0fd235261f446ae52e07b48a848c8771f5fa1dd1a9d5d8871ac7e9dc4e98c59dfa12efd3b89d29642a84c67b0fd4e9222528cd2cf6485151352cbf52f53578f5244692344d5535e97e6351b444691511a855088acdc1ee6b4b48846ca5211564c521af93148434d466e8515621e6f152323f4849c6c22b4b918a992545c92a62a44409728d122439c6a22acb921e634b5a81fe5f0d28742d7d4607ed86a72d08e9352151b294c68a2365a7e8fd236435f1324a8b50ca5ca44e2066871dd1a7ed2d76b3048abc123354c4c6a313148aad0a4d44a87748cc5764ecb3ccc1f5fa774b8a12b442a2ab508d26aa112150b150a2448d8aabc2d58a2e43eb44c57ea5e6e137a6a049112e99bf44b8955d8a12355e2553548c842bc919b838a466b158c828a7148a848a9354648d48abc4993550b045697220459a463225c95628872e49198ad696f9)
(br 122
(k 7 11 0x42cc4d12440ff8ca4656b3117408a1c5d220b38aa649168abc4ce324261a68915598c508184ccd438ba8c122b38a9438ba1a2770d12f9dc5ca2922a8cae1214b2f90945a0496a9a910914cd7a1ff438b8a19c491204ff95d4632157153fc4547fc6656b308184bbc2451e559024ec51d0dff171464bc8aa350e34c3662b5131829430b528e4e818691508f93c257a2b4ab12e4cc3455c5ddec1)
(k 9 15 0x2762ab920aff1721fa4c56ab98b84cd6b318285698b3d22f311725098a3167a1729d2d663330b55c843d854221c7d1054e96ab99889162cae12ef1724f4af2a6b9949f23e66216a48cc4bd262b315e4c4b35cb462a2f4ef3e42e491172935a8b95d93b2b848b52442acee2d4bb9586298e36f92622629d285765abbc2456a0feb52bc9a8b57ca4636b38ec1c0a334c85372429ccac28d824a48acc56b437f815a4ae8a4bcadb4a045592e7198ad5721a3392a72122a90cdc9aa6e346722c35f4de431b1828bccc9c94260845966652b47790831a6e9d68d0d5e284c126a9d126b517ea309d399261dec13e97f3308ecd4ef4e9353bd8224e77a4d6a2d4c1958b5316673784c3411e9d0712056a0d2934e90d99a1e122841cea616e633f6869d11b5988b1a686b50d2484f98da8dfe1b4fd1164cd2a1b533509152634b68a7447566095d4532b33888b156b39892b5444acc225ef945d2ba8d3c95c9ca9a862ed66ff2570940ad5720a12ce133523a938bb286a3176b37fa547c931a984864e7fa2e8611e9d2ac5c942931565ca0e563e5093fd67150ab9891549d1e2eca8a3d060f95ccc52629e93a3e6649cffa194f3e51d0e232c245da2aff59ad4599273fcb351b15221f2688ff45d4c4893d4e5feb30d1868f945d8b330916890d1231722a48b464e43517122d17fd0d5f19)))
(br 140
(br 90
(k 9 14 0x1173fd270b9186a145967150c35083f52ec37c951575170c532be573330971fe99262817c859a947c966af087599f2ff166778e2c35093121a77c9c8688f7c9de4bd2d599844588f21d2f4b53159c557275093a2e421148d8b9de44ca88ef96a426123689c55664c4598b3a59848d88b2cdfe89c54977ca44a192a4cd137c83fd095cc3452e224092e2877125d22f93b883122931f2488a8a4c3d6a2835ca54286af4184719d2651a062e24f33285de3d4ff1ff1b0a13e6968ac4d66ad172509de0613157248bf448a3df229488ae41ed7e4dd26a1868a104ea84244eeb9a5acc9887799888a2488a62b91263da8491a5be6271d21a8b8f952caec5d727a8912e64e2843bd23270bd2cea6122b37cbfc24dde50c4890243cc5f257c8714b7cd3cff59ae6362a6bd0eef91317c8a1126b907749a46a71728e0be931dc4d5f287af8469f28ea4c4e9027ba5ace26bb21a54566908abd4ca9cbe624bd0210353131a9a3cc525e5d95310f61a5acd22236b0a04568a3d45320874c98481a5bfc2ad66296992eb1b8994315abb7fa45f252c20c93b2d44584ce9aa52585f27f90d84a1c23d532b337849591f3650f65997b61898a5d848ed45fe9111b3fd6618cb310e3fe86833884790c8b2cc77a4c86a86834c88f22cb321a8110f090835dbfc5e90313476c2a5508712a281102378f9255068f29a28eff1fe93a04a19c6a30d0a8a05562a289a04914bb14a89de18df210d4c9c5162452a05dbe69b2d1175d28ea9a5e5ec7cdce9a3e6cb5140cc42052e4391622a93a3c873194b424438e3431f24ad85062ba1beea21c8120ec26349a84388ab20c24c873a8ce41d84c2107615d853d0638d862a84860c8324e9e5f44c498c687a5acd732b)
(k 9 16 0x5da6447a445686930c899fe586132b4e8a9c5493895c962a9d48889a6c9089344c49bfcdaa5257091539383da74a9a3e263e496a6b537fa4576a115a8e8817e92150884a6490a12a15191717a598ff8ba8d22c51ea315f24561a20c236967ca45661de5ea3c7eacc2f67223a8f2cdfb1108f1d5de2568359909868bf4ccfd4acc441909093998b67520e564263aa1106778832356620d2a49495c557a914e92b2cc24cb3a5a748996c509394e9610b35868e97a862a6d0c620c8d59859a3459bd4958b8b377895a8689c55f29126215af9a1844e968d59bf576b90c39c84baf4b34888dbf48da455a50ca51727e9d44a94b3924e4b9432ce2a50cff9ca449aa0a2aa2a1364ad0dfa284b345c20d668baa74348ab55e22b1b0952868654d23270a79b62a455221668d12a2cd1b437eae459837c84fd13549a46a695bfc8a846bfe4217e951fe5ca35fa3e42ce4a9aa348a92d9ad4d23135d8bf1254da3cb305f907435c88aa0d394ad4a50ca123523270255151d65e46aec8aab5360f23ac55722ccbf52cc450cf622a529654b4d6a6272b90a510648cd672b30919aaed1aff2561769314a97a98af2b4bb262973d8b9296b307792aed1b131434184550e2f8cea12fc33833a2e668325e8e12f1b048bfd07439cb0d3ad1))
(br 130
(k 9 15 0x93c355eb516aad236bb1dec32920d2b595c248684ce2e86cc4598ef97c448691177ab422aef1434dc36623bc8da670d88ce53a22e8acc48ac4449e1a77ab56a1eb1716b0d25e93bbd7645509142286120bb25d4ba48b24abbc9cc36629d115988ef18b2f84ad656b908d9c9722e495c25ea4845d95b31262b94a441cf52b6a64cd433fe2f391534d4c515341d0e732b2662e6564c4b94a55a4c4f511ab95d8934d45692b5cd0c45e662742ed1a61a96873126695bd495bfe72778684e587251279481e68aad9cc34568bb4e68609386a873942656f55e9211773115a20d77290bf20cbb4e834aed3951bd44e51e5dae428d5ac32629489ec2486ca55a204bd24a7aa1aad2e6733314a485397a9723d4b915341cc452b1499906a184caddec110d0ff428693d52a52973431fa75578b915e54c99ca54a266a5235728360927286c3079909faaf262286989cca99871bac943286770c3a1bbe5225c77ca43f51799cc572c1568ad252a515a45662b995890cac93abc60bd448656ff0ad235827eae576d1)
(br 150
(k 8 13 0x4c4ef24abd16ac52268b8b5186c52371d2eddea1024e77cc656b54489117648ad5ea047bbca5acd6a9162854e56ef2264dcff54d6195af47788795b154309092abd421fe26d76a15e8a11fa245de12261bbd42244c34acc56af9226245ea5987ec95f244cbd227170b30bf25e3a9598cac849150bf25d2b1d98825e371d88bbd3a2224c62aef1ea599f2277114c5df1d18a2cc958a88ebbe12262ef7ccad6a2d47a88d3f6271707ecc51ab30b59894259a4af9098ad49d3d454e631b26248cad26263154468653c8dad566ef5dae47c8af0b992a76222bca4a229d8389d28e2a4548aa370748a7212152afcb311ab9958a12369b1f283abc45c9d5f91ab920ef50f63f6a62e46aa6d7e5084e9aa990f648ca4b946c4d76d1)
(br 155
(br 90
(k 8 13 0x1158ebbc454ea8e91356c3489859c565649c50c5413269234d5958959dc8156d461b292560a8cecef294192906989a425465277568914ad7a454419872177b042b4f590a1a4548da2b6110661d2ddf11166454c34bdde06949c9c772cc97986ef56821527509830d091498fd99bbe3a22b534bc6092f509aa296b348cd4544a183c9c458a5a649159b148e8636293547542ef95c242466288860922fd8e8a2c451530c4555a16150c5657091faaea2a4c52261c75de12f310b325e62911724858b2b0914a8af24542254b94689512a48ae5fa5658b1d098bf4c52788d3f5431fe5750248897245fa2451b313b91513ca4887988f566ad8985ca6431a844ce522fe2a830855754224cbf60c746088712eb9a8cac89849c24849093062751428a8c4d2e284ef8aab61af9)
(k 9 14 0x3e444d12c5102889223f446a45f2b909ac55f28488520c9110648b54ad90842ab456c5490834ca444e527cb562a9168a842f612186ef2f5095088488ac75df311df110ef888ef2c3294462a4ad1d1df1584a8572435114851507f8a9d44a62a90cac2b6224ac1e536ad2464225656d24988ad3e86a98c2e9ed23298aa85a29d0f64698611a27cad065689c9f45291a932263e88d49cac49a0c898e6619391fc8d3e88d49ab4ee57d35234fd4ac2363a1f48d25d1595ae4278c32e49b22644dfa7d3bab4419694e4a8cac95a0cfa468328f29b2355b0d2125688318e3a2b6260b31320c4bae41fe267d95b15f23e47c90995a0c8687a9f62b5330dde2568e964f93bc3e63a424689df1513646c3656b91a21cdde436568ea940ff39a34ee0fe9325df212ef52e4a577ab57e44c2e58b2b10610a1fc8562c4e3a4952222684d2c9ac5656631254889b24d5a22a24c63939fc89a5e56bd089a6d5a20c89a2a9131893c343e66b1324f1595b444ac913189b1298aa1a88a9458657094188761bbd42c1))
(k 8 13 0xa11de7c8a1368ef84877cc5fab91427eb445ea1224aa1143091df11142455df315c889a2b312223562a89aec948b9136d58acada29d24aa99254689b45c5ca5315287112570977823572832522e62b2b08d4e8ff50aeda22567d0fa4ad2546ae44b87f49ab42e64a3fcb99587f24a6d89a85f2c10a123ab3899130f5b394259d4656226468c715226b33be620ab2e4b315475296088ec4d2f2f47ac5c515ea20cc3a4830cb35cd85499785caec6a9869198bbe222cc5ea2ef544cb1bbc9885b8c6bd2a6ef5098a4bd35122c559cae1206395a22b90c595c24172b38ec1c95a3a11db09654328494acd5a07fb0c7459cad7210943cad8b132362445d91d7eae60e2cf2b25656acc9a9fa7718a508b3cad12091469dc55acd5a3d1861fd72bf89cc5f2b5)))))))
(br 137
(br 93
(br 104
(k 9 16 0x18250daa838f76928620c7b83d149286ac4662fd2227e8354fd4ea0c971fa9f26c454faa35f881274a31fe4eaa5422a2a29eb2913a4ec48bd5ab2114554653070a4d6c19ca3a4d7e8a286a3253f51b2315f9087d2843e942ef4b84a8b73ea5c2452a2dc993e8779ed0aa1085265228d94890a64132a177848a651a077d0deaa15bca4ca234852523ca8c7793699132fd40894c1d11142444f2a307d5f91a990832cc7d4c952fd4e88d1b4910673288b9668d928bf4abf57227c7713a8326c50d36bf6acb411a9549491236a3548a32dc1233583a36991471117228d3b259683e9726d143568978da0e4a49fbfc41d4d6e912a654e36a38a8265232509128e6992bfc4d4de123354bc6e421495cc949292b3d12b2d4c5fb1921a25a7d0fa4894b3d9fe95a692b27ca993e5f122a2a42ef093afa5ab38d87a8953d4854889f51cb44897294c560e14993c5459c852d16627465578b3488fb357eb243da1a11a549ed6627ea32dc5b89d549ed424b43e68a6acd4152469de8e9dca60e26c3e84faa49b5097c4d52d3dacc90a7696854a8459a36521ec9b11a8c9f459a466a778d896acdfa07d5f892d1d35599ec48e7ea99533e5668325a7c87ec9456cd63230446ab446952d5909de870f)
(br 92
(k 8 13 0x24a24687174344d90746acc5fa5a5092246d073561e2b4d55aaa4102999692d48982ef0ca21ea96a84eec248cb5fa12d54cac4ee5aef83c2441d424eca1a0f492856a24efd649072a32b20e8dca61ef90a124e0e2771b1de20ca69ddf3075a83e43bbbd6b076486aa4b1724a7eace4625677c1d2512a4f848a356677a64d504aceddefd96cc4356461aa7ec5c4c91eef968f93bc548d58bc8c77cb5231116a7c89377888926b312688d0d3129245e5a1f281294958899dfa28450bbc142b57ca042d4fd4190e3f46d4da54508fa1f4a64d9254454346cd69f07ca44b53f6861fa5aa2b491faf9838871ac9b1f2938dacd323f4409527d22e7cd0c16540ad5f24452b315684965a7a88bc9542889b44aa2afd0b285ba9a052618481969ea3e4959f31b50a22b523aa984fc95424fcf98884fa226d13e957aa451f19)
(k 9 14 0x4251907750af484cac8c9430be4f4eea187be423d7a26c6aa7c5ac453226d826490728691c844d57b091295e95a27c66a42bd92c6426e468cc4542f515a445422a4274f584a22a1968912f42f5f254a543e87aa451ead0b54d69ea59354568e4b44e91ecd92898a5ab5888336a7358da863211b98ad42532d8382165b318da4410a7b20d6f2118225a917a848cc5198d92d085968ab1574b9aa460ea164bbc4687cc3d23146908a31ed3a28d1b25b0748c641353dc660e46622cd50846d431929ea3947a588d2a64654dfb0915a879492f4a18cbe4919fa7790d5493f4b49fa3d2946e33115a90d46448e5a4c5198d896a56a4c74545eaa4a3653073f592b319a2ccef3f4868f54fb546a849a559af908f7a8f966c453241c348f652c4447877c660e1ed1788b3542548478ef3da8454a561270f9a9de7d1def53f5923e48d24a88851a4b49445de549f44951a7c9de23d52ad2930d10d988ef94a423e4ef83a223e4ef1369f136a992a8426d3e77bd582bf)))
(br 85
(br 100
(k 7 12 0x2bc489ea579ec52d26242c557be4a283d9f27d5f9eac1050aa41434b59b3459a466a304b910acd245f2314f9578f951c1c244cd598c156848be4af13ea4847a04917cad57208990abd8afd09f4345a9225095ef95c827ca17ca42af628b91732d122a93356630498ae44c50a49842a43654d54550a45df1b)
(br 92
(k 8 15 0x9dcc456a76f913145527316564c5de52c19e96937cc1c479de475668485253b8ebbe624748ecc5f2fd096a7c95be44b51b2dbbe62d511b8c9194c9aa237194a8d53f62e2331b067a4c1c4c692fd2dd6641c2563afd3548d898c74917e9aa937cb348d8a4a5b2b839fa6a86accc1c6a31d1670f20e2cd6e1adaa9149819e331b119479332450f5bc940e29194b5542a916e868509231d43c87b54b77cabc46e1a236a14f9de43495a1ea93be52434314fda49277aa7c4569250aa4ef8483fa8446e3a515424752b9d91d4ae933712b1de764ad15a4c3df2c10953bca96a89ba5b6b46c18b4b6096a4b8c13559a654f832a7c4ba964349eb5569194b45496b4b09752d6a669963a16ecd2a46ac5c27cd5a5bbc8cbe52311)
(k 9 13 0xcd2b43159a9f08c922b33bd6a66c741469f13ecd5f95a598429ea336229f628445eab311159ab523090242854fc455e0ef4e923216a8b30b383c64a4a321ea62a7e2f1166a847783ea84a35f848acc88922ad5a88c9029889588afd9a214a1222b526e87827c7622cd0a18e8d587abd8af9186508915a8928cea11195260e8d91d88ad56612b1111983a22a15f896937211f28c8d523a8793f1b90abc7ca4225709839218d9216aa846a823e6f494f8b4a5a99a42598ec458aa90851423e8cf4b7c87c9f53129a87c349889f8699a2a495a1e56be4fb491aa2a50d8e8f95693f1109b7c84a511339f443e4acd5485b0b684a22cd4fa857e0fabf2b43fa841f6923549f13ead888a350c8dde2a487be47c99a2434d11b254dd24319522424864b494f94a424a966a8441d3e2a49f90846d079bc744dc3df2af1aa3e55a2141372150aa63a1aca5a0c32942cd090aa28533450aa66ea5a6d3f116289b3144c8efaca852509749e1a49cc52669b4f8a352ddf1114d29b0f86887a6c66a1ec52669aa853e77c25eac1)))
(br 77
(br 135
(k 8 13 0x1460c6a18db1424492a757a41d1b6685eafc28dfec554c641949d2060e315fb090a95f945455426695a0a98dc848111b54a858af913e15325509072dd6642519958b74261a153512868ca445ba85f2b9061a57255097a5454d8684fcd52b43612434a1152c5286f5909492844d692852fc869424ae2ab915ea4a76c57cb04454244a92766b194855a455216091512950a1440a1aa3102869725f91a292ff50b0429850d2cf651a7415b290f69d50aa64a50c7d314b30fa59a327ca742c966b90bd2be32ff7e89f26af92f4434ef3b26a94cb4488f9429464d4949595466a576086295d5215a4298335122acc95454ea8636d1)
(k 9 14 0x1153e52102b58aa9908b912154b15f31b25615b354ae12274a97cc1c4849162846d3ec5429454e82b48190b155266c44216424e99a1f294d7515027a57592458b2154b547c9a2344bd48862be4a98e8bd11ad118a8abe446c5ec1e6a7a9dd5a1f3070f9a292290b565646d09455311ab211eb3520e8dc74476d2a8885908d12de611f2853368b114fb042a58a2231d23a48add726885c99a52d3754c444260e8d890aa5ab2b0ef1df1b3557288c75432d05497b113051e344c1518c50a4a7d8a77b0416d9a7e8ef6090748ae424a9dd0d8224546d146921223450b93553e4855b4319a548a96aa122a4bd8891d08bc44b69f60a3c212cd13ea90a94fb04da3045e93ecd13e6aaa4fe3542e4d55497a4348c1c6a8a98e8bd204a93bcb356a8d432319a60a2e334c17782f5f2689729d1f2cd0f91ee2290aa4ea1316ac25113e47a8f53c90a111526633722a888f74b0da278b74750b045ca1a47aa53e12d54c940da3fc24f96689f4a4f954c1c68921509312859ad50b65250a52d2627d42c19584eb54cd077cc5fa444a166ae4508b943622a9142444a15494b4fb063abf04fa843da458a27c5ba45a223a48add724547fa372122a3452efd11b90a9617ac54b8b38aa455a1f2ff122bd22a2b636d15188aa56a122a9111e4cd6e20dfa092a8696b723d222555ab91461424bc8450c555ad14e847ab4d111eb911d2f5fa4de22c5047a7c5c91f1d8892b11e9f5eafc5ea2a488bd12b8db14f611548af49ba3648b151e17a62a454620f3549448c5450e6e4ae36c556a85520e21df0746d4227d1d889b44c95211e9f4757213f0746d420bf479729f47623330a947832c7572fd18a5988a9eaa15e96e2644997ab712e8f5ca459b19))
(br 89
(k 9 15 0x4846695251c64648fd2dd732d0a951c8c3364a28c7ab3506264a14744954288aa4949fea35f91d17eadb265a27c910a9509115aab44b60e1a32d485fac99b8fd1520b7909534768c961e7b122172a9468a933542152b7123073f5920ce8ec445cbf440c1d6a444fd2b496b24b63244a59213315688c92859a264c9222a15a9944695a4888550a1e3e4a1669522530f5a8213354b55f073f592810fd12696a224955f196891a131a3a3b07444ad5088491d4c5f3073f5115aa74f74b096aa57e126a9648a5c648cb349694b43d2d46942a992868cb45091b4b0c93e6a2245518a9093e4b9a5ad4296216a2a18490f7c94b16a48d4592cd29696aa60f2b15e172af878b909d2a61ed196895ae4d113e5694652ca3c552251cad4e848973474ad522459b190689ec852b53a26b19668852b55337096b44b94892d42896b453a09192b455266c3d424643150f4d462cdd317c8914d5212430f1432b8cd9443e324ad732d02454d515f286cde8e1533752e3b115a843aa4a3172245522bf3166a4c20491215f290a524348a99b1907ba9a96afb466aaf22a7e8859083464294a15155190d4656a4a411f3548c659abd27a3bc5a83ea85526694b28c8f26523358ca6208962a142bd8aa99089a98a7b2a68522a15e6b0f65f42a8c3d8faa968cb5931b)
(k 9 13 0x2f4274a15fbe4314a14f8b5304a156bbc568c187b448c96a1528d0a96a848d0d82a11ea629728e8a9286f956ad6966b09143da21f2c55a8c534488afd521dcef2455b464344ef888bf6ad2c3e6971d1a260852d5e54b45ab0f508b52846887f902f95a8953453a54c645fc3c548bf7c820d3b1943da277d2d5a7b05eaa6321ddf246490a22a909f5a92e13eb550be58a3e4222b57c9dd7215f194b417d424b93f0f68c6c609523161215b456891148462c2490b44a96a86ab14d1968d124e54ab42457a8f8c868a44f56491d0f55f98a68b24688835697e3be521dead3453a7fc645e85f5689f0fa6ad6d7e51c428a1434d59a87e9ab350fa9f5fdada30f3d87a97abf12a3257ac517e87992d11a2848d1122a96aa5a08f62bf593179d854a32878972a47ca15924647cc3c5793548522c94fb1427e3217c9f87850a149f0c51195ec54a935a4592d10a962942688ad8cbbe36a3)))))
(br 97
(br 141
(k 8 13 0x142ad28c78855c44f129e4766ea15484fa3af12f4828a578c45730d13e2358e414a13c4ee244bb122569767731e9e0f16093b0d14282a1f5710b2d09f50c466ed115a13a5491aad10f9689143de22747ca1448aa54325688509a2828b50f95acdde226ef13e4d187a145a94254854a85a2ad86acc43d7210f285732918af1167195e8c515966a84948c798b04389363b8be5497a4945e9c566f19a89c972c117a5c8b550c644f89f43d8a2f572f18693513126ea19ad5d2d25a2ee0a2a4bb5089f2ec9a8e291789dc2857643d5e5182a66a96a3442952a14f94c489354b51a49542b3688a1b44c5081578b996aac989370bb98cb57254531629354c52d15242cdd66b516a0be9d2cda25c931272af2f58af1182a292526335788b908587976d196a85f307)
(br 145
(k 9 14 0x11520b313fe869b18a5489d2a55a2e4a97eacc889fa4d94654afc0ad7fa6da20ff68ab5663444faf44fa8c1029f5494655ab57f1913662937848b52eca38c9721aaa1850d0d7a9b6089b3144da1ed510f5fa8c1dc6aa7d36c168bd423278a12bd459563c42f54217b4e9c57223ab354a2c59952ab1522b4b9638a13c57a9b14531d5a1c572bba4884aa4f114214262c2552315e28b17a3354214309548a92f4f5608bd8e2b378a6c4254214262c2552315e218ead60aac08794b04a956aee6a27caf2a478a8c4a8e2598a2a74fd1aa38bc5063c4f55141c4c5788853d51b39ada2c4d5313c942262a2a34a13b854bc49a90a7aa3478a8aa1358ad0f59a98e9d28506bb68c1c17ab9344509a2a3172509a2ad131509397ab060a2e490a32a11427ab0435a86458a49f53616c8b1469b50b462a4644e5724b5454e5a28b1392a572293314e5829b0a14c53960aae0e142871829f1426aa8c5083553ea1608b93556a2749f284b74b14a2744f9228aad5722fd1d548262b52a5aa51d1c52c75428b15a3050628d7e2a50728d429b139079a3ab745838ad314a151aae22ef)
(k 9 14 0x17260bd42bc5295ed545b4450857c342855ef96291915e63ab5a27b14243d5a0c756cdeb6418b91222fcdc6297268c3c13a509c57229442abda2834587cb1539232ad060a228cb1d5a5ca0d570702b57a86a84d12a4f617b1105e99d72fd121889aa5cbd43f6321194e9529f88854c44fd494aca32275eb4387b44519ab0d1a29a8d188854bc519a385093af11a29aa12a987c1d160a183bc450c850d1118eaa556bf05aab6322fc8297ea90d13060aad21a848a38c90641454c655a8ea84f6344b9173050f92a58a23afd35572b517220e84a1b4747552bf147839aaa145bbc2a66e5f860ae498b1cf18285c93a4458e7894631cf767878d117a6297268bf4628f131da2a318e1e468a8552ad8c9212e42430563b042fd05888a33061ed17a854b5454ab4829e2c11193c69f2f13a5690f344ad608ad474d12fd527b20a788f5878755fa8e1a0f656947190c14e8ad3058e5cc144e9aa5186aa85521522f6730560c35de3e486ca47ca232d18218254c3623052122b454ae4c1152a1a4a1a7cc3c27572314a321a5e9c450ab5521dea11427166c642847127d7a3e44e9530d30572434f962bc60e9b)))
(br 93
(br 149
(k 9 15 0x2e42125aa4d72ad0930f949c944da0d826a8a1142c92f56635446b04234a560bc42b49db56a21e48d60a0a264476aead8c91b232255369909b2a6aec178a4c8c8f19290916b1911a8c936f14c915136a52530509f236a30f60a85730d24a3c52a3250942860a6ca5498a50c69b10991b354229438c24848c90e2f166a1c3c484a859a9b598bd2a4f90b3276838786ad24bd91c255a1f2831070f0f14d8f154c8c7c8c711ab598943136b378cb4649e2213231073b4693b54894a129888f78c8d367729687a46469232cd521f282a0e4e0c74b43c3b8be4c4af234da849d9519794549e0a26ca91095ac9e5a0c93c4b57cd34bbc746396b2fa589b4253b87a4d730720e1f2a1182b98a850a0e121317ca5441d2526df258612a11f283ae65a3244a53150b0456c2456982b98286492550a0cab892a36a1a78914951b939574da4e32ef11541e5a46e3246e0a11b3562b2d48c45532609aaf116e31cf1245324549356c64469154855a3c583054d90520ab724620cb3878bd8cce4a28b35ec6c28a34922a17885facc48a4e320f6b387a472521e78b55fe22b2322b0f0a983a4a2d846936b34c9ab2d0c13562a839156486ac55079680eb7386a37250754dc55e21367911af12a4ad11ac18292531c4e89b48a6420d22ad8ca4d72d10d5488ef1065e95a92c654212950c1d9206d50841a451f1921e254c78c88f50d22ad2129494243ea307047a4612d55c9231ff0f41496a0a1328387adc96a0a4b410e9146d16462cc2750613a8746ce55187c1c13a8387b55a20a12e4ee142d14189f4dc3c485392e6862e5263bcd141c143466a3fca1ae4d54dc8d82f5)
(k 9 15 0x464f1126509bc8c8f143e869b232648b9788b94761eb31053c4c90d2499bd72146f14643e4d578882a4d3b468f95087cbc50f869318cd0d36495310e22848d92bfc6491ab959b442bccda18af68878992cd475664ec1dd72ab0b99dc3e1a31c4b542648a157b448e99ab3053d56a5cc463a1f3b498648775a9e3314a4878b532487b8cb6861433115f98a4b2d59ae5f307222284b311159ae6621317ca540b7215f29133662a11427c93d888b520e8f0e616a5326d262d5669998ae40de92a8c85509365cb465a20f311fad1083a5459a8662cd12650823d2a5ac1cfd96ae59224c49acc50936133535ccc40c95eacd222a69398942cd29e518932f4a1a9c9e32ef066c9542888830e69da340d28d5c88d9d90598a6c4c88d5c88d28446ae66211e8d7facc7e8a11fa697f87744572bf2222fe4e264ad11b1b23cbf7fc65a21195ca226a983171832122a4c58243daa88b44648b926a23ca346b464a2845cc6622b30b54f911509922652913a8289b8aa8c4c94227d3b116888f13aa9b444da7d82137111422d622b311a8889d60b45720d15f8d13cc45ab437a86acec5ca526ac9c13ec923672f50d58483ba341cd1ea924a78a6d7221c0812ba6d42cd1ea4a4c7669e2c90e21e26d21273468f14dae42d63aa959945127368712368a3c49d2a58eb90d527e4e2746d28d1af56890946484cbc6889d7aa7d7b4909b508c90714fb05ea474949ab092f42f612c7568a5c2466bc44395e7ab25660a11aa83a2abc0f3454f929146265234546899235aaf568cd60f23))
(br 89
(br 141
(k 9 15 0xc92452b222cd4c45a95a4d45b489358792d64834ae4bd95bfc1534a90f38a859a4653112d98cad72098cb4a14a95f1d26210ea13885eca51913542cc52acd272988cd95ae59223225a42a34c526e564c66acd7882559250c743c58a4aa4aaf2322158a2f4e225b190917896a1c593314ab344de3a948f1928a5ad4f12866249449956afcc65ab97cc1c50952222a5137889f2af5a89f7889babd9228519324455429d21e50a22a912b326324566288ad42d53e64bc5730d038a4448cb5722e5560f948c74123317cb348c91923b2d989151528aa451d88ae56a474488a98eae48cb35424c53d12d5aae44a67a41e622f4a18cb3592ef14224451a7de215a2327cab53aa1122f14d90f41c7ccdc7cc94c95786913a48be49f095a74a91329196a344655ec95c90f0a9508e23248d5cc642bcb24889d2a4f9508f143c5a5511a552a146c95fed1)
(k 9 14 0x8b10546a6c78abc888f182cc42728513a9b22d1aff055ce62226cab1fac91162d91a4dce5fe32537272a314697ab49c97afd848af4e4ff3f424455aa58b118ec64668a33f6628e85c8b92456b31116559371d88bbc4a4cd509a226c4459aab47842b44c92345c9a29d23284842a96ef88ad532284c94a49d0a1ca69655ad55a1926884d4e6135b142245a29b51bd46695e424d1a2909212af2922f54938b35e25150921c84c3c7a8b911af1438a911a9957d2c194c72e55f1d4591d424b9334f55581651966a848eaa4ab8e228421542cda4c245089d334a9a4ae45251a48847b353ef14dc1c5a97a284548b94256b190a184c3e1a22ab968919262909096286145632b57a811ac78cae44b552f91194e952d108c96ca931d7266bc4464f15c9193fcf5688d1639212acd154a664a2d47f92650aa44256a0e30913784a85530d20a4e89d142a97fb445a8206a2b584850e622874b43ea2b564bd55a212a121e29687a6d42b9105107195c898852c8b8aa5522f56487f88d7ac3c48c14c968b1c2861a20a87bfda2a90a95fa1e6392205597141c6522b9262297154150f46522c97ab356e1e2a524418b37849ec688d10915bb258e1f2246125cb156a3e45bae44f92a48b259a172669c43e59a9697ac57892c7c9155c9151025cd2e1220a98ae49a98b09788c52848698a852b4215497893464942285e2710e2b95489ba84f926e1ea9528652c91314a95250ae42550a5e9514d542f166a1c2446695aa19b8e2335f23349d0ee31a44ab15266a8572494852f482a46b90a12151a24a854f9f2cd78a6e0f2b))
(k 9 15 0x3fd0d21e788c78ca6c2f52a2f64a3c54a3c5054648cab50f4db442633543582649f221e82b04c963811aaf9cb1c2a54319057a7e6a86b2427e6a43cc927e1af11927891d87be58a22c5e9ac54c9f7891aa51427895a4f86297e1e64abda307272222c58e91134460cc51d918bd2d4ad8cbbc1dc5a9523ba4e5624caf22e6a8ad53c7c9e32b49b043c63a6aaa5361f2639193c43e50a13ed560888a431d54cde1a9b25a2e454a6ca9b35432b6284f98ec1136f91422a695ce582648af334528c957c3466cade22728e8789c53742b34146f19ca3a64abdf2c51422a5262d4a927698b049582c9dea64fbc61a4ec43ca65095f5308b23aa92993615129c9cc13c4a995a4df2b9838c9182649ac64a3c64cc447ab424d92a118235424e6f1d88a32a5088c35316391160a6c3991d2448c886c76224ac53e6f1d32662b549ae5de444ad23d2b14288afc304d5908d5284c926250a74889116ab3431521213354fb057e233253543146aa6d3ec195bd4071849931d628c9182ad13696b144888ca127890d36a12bc668d5608c10aacd64bd53e192cd3c46aaa43048eaa4869b958849cc60a6c88a763055e304f14ad36c563c1c649079da2250894b0498a84568912b5aa18aa98ec454a13b13e6ac4483a36a198b053623ab5324479398a864ce60e4e6a62fc47c5d3e0891e6929cc45aac17a8a113e58daa4dcb1a3c718ec4426293a7c98b548ac7622b51157aa5220ea19889ea9298a7c4c5494f9229cb5622c15cbbe46ab))))))
(br 119
(br 93
(br 141
(br 100
(k 8 15 0x196b934465c0416a4fb2e120bda592e9b2e44bb2c197093fcbd2462e17b0983accd73d080a629b196b921263ace96434934bcbc265fe488848b37fa454257c86a5d37212628ea1a809fe951724254213b92a6aa10fa5c848cd543092325c9a2fd83810b093e8849ec9348a8437a6d6e434952e4d121a1227521612a14bc4c31e122bf0792848af6322be85808bd4648ca42ff2e28c8bd50cafa3ec213f5f2f663071214f896a156b014a84c58e7ca0225dfa935c8a5c5c4050ac7122254478f6915e95f13f4b42c1d660cb554851922e90c2425c6d6086526cb342c0427ca59ed2299c1d42cd)
(k 9 13 0x41d224ecbd66be4888b384ab46695a2942b4c6916589dc24cd59c047ca024c4aac4c83acc2059aa384a8459859a65424053118cb36589e95a3b9cd132ce22b91f260891146c1146304a34db36024c488a62fd19b012aa98be5722e44c972fd2aa25662f968848b4483a7a0eefd4a90789ae55612241d9af90428857cb352a334c741d670110708eced2afd19af9988a90ee913e6220934c92f479976320eb380ae56a5845ccc5211822b2955c89ac4c8999ab914613a9189b4653072629082164ed112549d46c1489254c53625572f925e908655194f41c5aae59b0150cb42b53248848c9c51bfc1f5462970748c4c4d547095087324c285f2a30977ea6c5089b1f5fb130f24a92628626ff688ff12250c9c3e66689a5c286270713b939358390799c24a58de1dd562266b2552efd0933c92ac75c8cb08f519314a8952cc51a2690a84d2ff097a65661267916f1350a9447893508713592a2b45ba0ea1899669127a598c741cf219c9741d2731c63acd2a223270ef0789ae56a1469b23cb31fa38be4127314852a990aa9c51a34a5a16b2731c4ca5d26b91fe2a6ff4b824d1eb5212a39389da349f83a859b19))
(br 132
(br 137
(k 8 14 0x2669d9277ad54554f6a1075215424cdeac91277ac147a8a323cb3a4e7b5084b9fc8f0653d6ce939ed732d10560992569294fcb29f33350adc2fcb316a8f434ad17e4bae6c217eb52e45a4b54cb26624b58216e195821724d196c32d0b7b0a93051462dd275a83b96eb513b33b08b55cc65432f18227696b24b5102bd8c8b5569554653125e98d244c64e93097b39179dcb572fd0916481ec835997e47d84ab8c8c91929107d5fb05ea4655a2d448b24ab16a649562deafcc57e932666092d48bd572156409fc7b12927666c903dd3ede1ec2f51e19c574e86740a0e672d05853a8399c6420cb09ed3a5c84ad727f28c5493e9155d2d43070bf608c17a9554155a294549f4851ed2d1530509d4a4a3a5f4582af5422b430d3a47a856a0f7550ab3acb433907a5847a065ab525e293473dc157311)
(k 9 15 0x3d4c12e497a42a11225cc6497a4241d170ad404e65ccbe9624c3d57a5084748a0e4eb524210659d2e2e8387993b243243fd32b541893ad526bf0f5608cd8c8c1828cd4145b90547a0f19434f564848c650520ac110d23c22c8f8c9c53223cf548ad48c9ea86b259655440a4217a659ea7928d2319121a492260c155a2d48391752d2f659e43d60e60b34525317e98220425d032765c157220ef53fd0d0fa7ab3486aa4214f583898a1a9d65b247e898a4e0e2c2814c596b912d5c83b996b913af5aa93d1453fe2e8ad24f53e9273fc7b0ee8d0cb5ca7e620f6f50f6cb86b057e51c7aa0a28d7f2720a3e547170ad7f9054dadc5f93114755147614d9050d23dafe4ecb0bd968b982a1a43521586332f136518619195e9e4a32aa4b62a8cb35061fc4f2b64d98c3d8c6a35fc1d43330cb2dd3612250adec62b64e2d4c1047a456a49c649f53a2d54acb1828396e16ec963a6c8291e3eab432519978b7908b73fd278285ac1d9aa14188ccbc63897a856f3f18e83a4207f83afeaa4441fd7f07968b782d8c8295a2fc5cc162216abf83c9d261928c8b9668569731715b2782ce451e9625b3118256d543fe5a49d47aaa857f07999051432f20ac11065596a50c4450c1d872b))
(br 126
(k 8 12 0x2e441898a22b95fc9c13ad10974aae6321f28ca4452d2ab95a87fc85933b0ad7c97211d98ae44a48bae596c11497f9315cb457e16af922ec13442fe2eb99685fc1c7fb4417f554b62eb9648c125232e62b91175c88b1f5fe908b998b460a30cb90c99489332d728b11e5ccb4618b90eed13e851a44d1478b53444aae6629d8cccc206329083ed25a224eb9889111315abe498932445222a44aa457b190a5cee32414774ee6252c3dc9e22b907d22b318cb445c87d68b253a2ab11093ae6230517ac9608a930448b248c9924c45f92e215927d4e8a92449393bb79f556d126223495689821951912e2dcc6ce4c447a2317263079dae65b13)
(k 9 15 0x12d2fd191134789f8380c741af53b0798b2483ae47fa0a4c44a506c983899a77078ca845185263aa14ee0f0109cbd60a25307404324b998a53055093328d071427ac4d7ec104c5a30543666405112b44db2496a3282b46561064dadc25a955bbe48ca641fe955bb2480a0a4cc8ca65fea120a3d57e2530507b89bfd42c166c847a8f5a5898ae60a1115cad4304d17a972bf4164e1eaf917249caac1c4c52950bfc90bd5824a4b907b608509ee0eff68afc2e6623d652142284b92fe62c17f84da84d13d5f32d1257c82464e2fd72669c45084d98666a850619a4da857e9d83c6449e3246542143194c572284b9173316094923327292ff107429833168c166630c5c84c572953365a1064d92966b04d11114b4c64c526b95fc1c618a17a8cb5c82d62265926b93357e1a260bd430d42688a17ad4c12ecd60a22b9968cb30ccd0915bbd448c9e32f910a2ad820a1a98a199b0536183313451993894b059a22283a849398e4a4c712dabaae0ed12629495a68b05861a298a4c1866798a8468ab450b04b189f2d64e49d2620eab61c44609a241d3320f639893193b2d73059584b53f28e7fc945bcbc27666a5c1d4319027542b75a93f14252d3f48c9450cbe32f90f5568a10a59eca599d431913a2665b3183ae4838bd122a13fca5c1e324a4ad1493cc1c94ade0a1ea24556b7156534995ca530796b440ff073e54248493be5ea05d9495a68af60a1ff3120e49d075c832a44691f5a32996b062715))))
(br 99
(k 9 14 0x1117ea54435014454b2112a8290b07056b04d146880a95aa444c5222d18ea8c8884ed6a8eae4334b99ca32c919a96c048e90147573117e8c91164dc0482a032d4ec8ec4642b325a5c849aaacd2b6322e46b06b48c84951fe42522568913fe02871524c57241cf94892d24c3fd128580b356a0914066f092544661226c8580cbc3f5734b1014d9192b6124b456aa49894580a15ff210b58c9fe1276149449c65fa27209e9b98a160e23c9b12a1ed532d24c7f912839368580b359230488b14d11a21ed1d62c0423b11868c1315112f49697a75336023451b2319a3e4cd2f5222f4cd8095b19518528c94d9fe6319225ad13263a1fb0134488a02a9529227fa544058a6895a1ab012b54a1013e526d148a8c918d15192624a84a32c92b56648c4ed5a8d202d512d4c83c84c9d65ac5549a31d5291d20286b54c913b86c8c2a44063a8564acd372155c6c5c89b56909418b934420d36c11a247c8360890b05094dab60a182b95a91533509111202d50d196b0642ab111296c15c890aad5ab51112b55241c5ac45722a4a52b445a2256c55a23d4a5a9c52952d12b4214a9689115cc54445724e5eb0960c165620c2755a2e4d12b5fa80cbc3460a80a8c90cac20aa568911222fd5ca2c7e8c14187eb448ab051a9b0a5c452a44642838ad0fd8fa22d151aae46c3)
(br 102
(k 9 17 0x20eb91314a5830520ebf242488b9326662dc9799333609193244652264ae464d2dfa970918c8bd2845ebe48cbf5931b0bd4b420e9d48a3aa18c8a5afc245ea2457b197c8b51422fd028327e122f4f5084bd52f2d0f584c14aa89f7aafc1365e8f72948a85820a98084dbe4304a962c065a971520ca4abe522809012457b1911d448449028cbe52a4249cbe58a17a4a92d62aa44663e96a2602b520e8ca3a4bc17b2923aa6aa60f2d09b54c8c9296b1980a8636a31016a9fa152275f22752984d2c6aa42548ff252285ab4b80c8d46122459464dca72d90b010fd049a76fd1c6aaf941d22245571aa8b28c9316e4dd57929aa5b80c647e98a20e918c89120f315c8c5126b9849190bd475133118a4fa0444a0e5c8bd2aa678ca45f217b37033a4d5223cd55ccf43e57b070935c8f9565231908f5e90a21493458875185e9cc8725a8ccecce8980ad48c93113f1983a12214d526c2ae8b28dab190de42891514f66a887518871163dceccf0780a84549221394660e809c52a3fc11a9b5bc0448c1e5a094c1d2290c9425a48eca9183cc42dd3701428ff4248cbf44f8853f5364ac057a2dc1f361485197fa1255ca7256026916e9312a2de02851fea1458afcc51916a50a96286330908fad54e16a5bab8892556e4f48942c04929219e93d0bd53a260224cbd8cbf4488952457a428489ed430733b2636b31f2848f5608bf9388ab548aa12c10d55a97e41cc111980b554327142608c1202a91aa25aaaa930183a864f23038c1cd5549821832112960c1495c249489f51e322fc4fcdc9b96a8384c1d43334585fc9c60942465225fc1c3060a5a883c651d508a92857e11948d5450d1e971323a285215487ac1441e52a1608fd0a145a972780c8d46c3)
(br 96
(br 141
(k 9 13 0xb748a5c98a6a2b4a1aa85ed161ac91423e50196a227f931263110866ac064618af91a31109f7ea0f310ee1de3e3e6221de5b013986326e4065a649cc4067627e232321a4c5fa3548517252cb60227cd5889e67a23ead21a3252d98a6c849fec5202569ab431aa5089dc054a7fc8e4212983cb44ed113e57262856c7d9213eb93165a9789aac3253624eb926e2e646a121293b253e49d07172939217f98d561014fae431890a0e9f2430191a84c92d5164bd3d05756b242b9017c886a028d9e880a34f990aace63245652f5a897ab593091659d845889174b2b597c0456880cb572f925a6485a8ad64cbcba14b01324f3531217e8877c89ba1e13330c59ea423251114b218684dcc4b927b2780c8d2ecb18a4f88912f6594287296023fc1cc8762a3e50c255a1370109b65c1c94a72889314f4509be032715a0c546a44ad10e90c059640480c8542ff9183e47cb45564a4aca5307107aa8d193be5421f2a13447fb152e911a241d8a9f18a838c51428793850a1c9712f217fc065aa3)
(br 101
(k 9 14 0x1171177e880ad42e97f172a72b84a0c7a84dcc42775588a6231602b97ec8c20aa5c5e2a3fc7fca4043d9e92ad7f9397ac5646a30b9988bf48e0e2527cae62e0a383a84b509b8ba52bf14252c144f923439318289f4a43a88b4fcc57eb925a919219b937839292b450b4498ae60ac308b12e51be56a262593445ca7d7ef58a852972870f54093ea310e555469ba844b83f5f297a5d0e45d46b50b52844bab50ec90671365c86697ab85098a568815ca5e3e2a6970c91d4ada99ce2f051424aeca3265e4c4a14353ebf84ccc23cab9597e838559ff4b2fca34c9052fd075c899105a1a46b98889ba4699908ff264b91652d2a690cdca99ea7fd2c88c8e9214b5524491a0a525428687fd2eaaad9485cad4c92fc5fab45f89ed1d0145a945c811b31829235fae5169f1074889f5c92352d864d4809925739aaca588915a83828792255652cff5f8ff4d4892032991a8c5255a20b3348d72222b9aa9921732380a5dfa15588cdd5316a50850a2e0ac30a9a5d6a649565f90d4bd5341cec15aa32e5375a85693e97a1d9227c6193f37146438c333a0c1655a226629e9377a8810ba9f5ca5e0a4bc7b0f69f5fcce1327)
(k 9 14 0x292485ea88c9c7aa8c8887fa3d2e51a4efd29641850c260a5f8ad3249145464bf47eadc3f52f968fd25f09828509eb2f434fd64ccd2e44429e4fd561283a844560ef50fa4882e53efd192b7a5a5d56244ad424568915baac9690982848cb494a13054dccc0aaa861305109aa9eabf3d91103fd561248a8484aaaf555c9c414a13d91a7c8d12b4c54f9293e4a497a2b4d5888bf7cbf416aad408f516aad11aa98f6a14e84bab448a855709aa884c146295ab51314e95628ad14f5316a8bf2d4ab84c44bd262949f21363da74ab84a868f4b51c4c508d13d62a1ea82ae44a4b98290ea11054848299c8750c265615a95ad495937051155a87921d0725e43c25421a32d3d498a0e4ae12a182a2e663447b0ad2e456a3e0b2b10aab296559cc8a8a5ad4ab88842a2305688d141c52df2554a92e60b2b10595c25428b938ad04cd078aa450150cb4a5a4e49d0799c1456a022b652344ad5490d296a7293278ac8d46c3)))
(br 126
(br 81
(k 8 12 0x20a8c9215faa48297ed123a5e8c5908156c561a3aa988855a94c3156c509188b5452d86bd808445393c8d5548d58c956c368c8c5ea5a4fd2d18aab18ad5908ab11e6a8c555aa622296b53142d502ad0a962aae121ab112f431490a22ada5ad4131a5b56222757b197c88caf426d7e9d09b27d1d5fb5449cbe7c96e6191f4b522ab68c4c8c84b98a6aa445a8bd48c9e0216b337c821e4683b0c13a5e95a7961835673230834e9571948c9da2cb091688d15e888aa4d1153016284057a263012027562a5e4609168adc3450196b15562b480922bd8c8953147c98b1d2227cab432d4a25f4b84c056b1b)
(k 9 15 0x1925691e14c3b97a7b23e6632636970b91fe7725e7e2e51118a85938c52e4628b7a5a5e26226d12262229548817622d54f88ea5602b92262c3430e737909134f87348602c52024f50144cfa1f5a21f58ac98daac889012229092280aac8ca0224489a027d928ad23b014288496190a4484a1d8ac98dacc2fcab0bd444d6215560d6d11a283b14bf45c8e4e232b91aa91b448c972908ff08da4ae5a3052421727fa2da2bf99b0c8ea127f83390f115c8ff2431d11e9710a244b988c9c5c89152d2f13558b90831726ba59572722231420a5fcc4ce3891eb999a2d8647c83080d3c88ced73232a68e9867c86295b096484766248a2c4e50940a622128748a5d73332768eaa66185fa9645a94559aa91808873fc62a459218cc317e93102ab1015f9562ae76731264266691a5c8e99248a028b5cc9d963e4c915a2972162c24a5121808938c95a23b1110af94aa4480a62888c5202a90be326766b9e88f9dc8b18a8ea5d2a2229789ae40bd80d2e1213254c054a2025d11126ea5c258a4f60229c89a76678c9ac2adf295489070e6a70a78f88caa5154995f48c4fd2e22675c93b48c2e50980992569fc356767c99c42a228b43acc48484a055a27a909a51d09598a32f94891108d3551d9891d888a5a55f2911f288ab57252c90a945292e8711a6aa3a91131a5a7ab980848c653d0b99ec042ce124f5ff2164b2e36b5))
(k 9 14 0x2230725d5613aaad2cab51c4c4151e1171141c88c4e4e4ac142bf45c1e66272892b4a10c54f95b1351b0c14a48cec8723e7328e961a51d12e459218ea4c82d4c20a75b1a965082bcdcff45b0c43897a3a0bfaaa84d3633f862a5c2e602bf4594b4f55517e6914a7a9229714a48a2d064852f2ae48c744be035339cee4e28cbf08f97a1c1657e43ae4c90a3a9882d4cc35c953649f33111d2b537435321cd93210f59d8f5648bf5c84bc14a3a98ad3265e618a3485f28110e4bd1e4dcc323cfe18731172c523d1625e5d21d2e911165c92224282a5ca32589193856cbc56a56aabe50e49d1d067aba4e83a2d86a199b2c14e3b9e42e63e8890a6b398731ac10ac96295b214984ed115c86b48a5e2619c50834a225e9cd321fc19d221ce034b429ac9d81a6767322e324ec4295a7f19c8ba5834cec428a1569fc4c90a8b9ba1d662e42855549a442455a988c92658aaa8c9479cc0a12454a97498910cea55989ba329ea3c48d5448897d2e02a5399ac998771fc67498246975309132501478912b4c94056f2f15af9399e4809922ef114ecd21fc52a5e5e093564fe122ad39cdc2aa31ab5674b2aa977ca1d962626727c446aa9cb14a123e889f22aa8750ab44f5398b8398cb43d165f011023893e5693927b2f8086950c65471b))))))
(br 127
(br 101
(br 93
(k 9 16 0x12134483a2645e42a10f92f602898a190b2445e4a8389caf6022b49b28450a35a3050f95a8c124af9136d15f94b24a98a0ebf29693a0c8b97a7ca8cb3649570d15f8bf90a2cb38c88b9a30716654da252df3198d83062e68c941a3511a335ab890a6b6793c34284d133a4f1991864864a54a17c91910e4db24f95e8326ce4f68d2e27152a62fdaa10ac90a190ad4bf45966324a9ad57a24ebf0bf93c8e1a48c918bd3e696b51225a8bd3e69643546c916a45d2b409f2bf8386a921a9c9c828a124ca323d6a2fd2128dab1712220e93c8c194712848f8b96f535aa2c1a54228450ad5050a1244f22d642b720b27a9af4b38cc24688d18297e2fc81484bd3e4b31364eb45922e4f941468b24bf1722e4c98b88d11b3968c8e0e2d408f51ced6a48be4479f241566b9048a8cd63e5174789159b244c6a624c27696839d8ad12aaf2629d9188759b463208bc6566b9059c651a5fb442cd722cda24d4a5cc56a344c15fbe4479195e8b97c8915989b68b2626fd0fd2de4a0bf92b44f92ce0e41c2f56f5322c11a6faba0eb38c8bd34483a2c4668e20298af49e89598b456f531014650e2bf3583ace362f5193445ca022ce322549d2ce8d68a1c1928d355661728d3566a2629a88d355174b415a307918a595f2d4b38dc1e56f1)
(br 120
(k 9 16 0x2fcc912b4066229b1950ad44ad7e6487f5c845c642ab1945cad6a95091a75214acd21729d2d483adc8c8e6a70691cd3abfa982fe3283a848ca7586bd23a3f8369fa691cd4e132469cd5623ab90b94a90f4b0fd45a568eafc5592b61c853ad117e5e96620e8cbe4809538caf44890941d92b39d83250123267a98c54650161af448992b391821c6096a6299e3e3f4c518b1983be4314c391a322726911933d4c43919314cef98f9354648aa33531fa8cbe48c89c901989a6a72383af69623eb5324c50695f884994bf80861d2480901326635383850d166948434923538caf64ea31426297210751a35921470110e910c52e63e10eabc8e03639a859c0492a322ce02d5202c9202c590828c5c98b6392c1c28cb3a3923197c905123190958ea332720a939671f23e52e2a3f459a4632464913250111941b56433b08ece522475397e9011324e92a1d49548c6696465273f67a82842c06432368abc08c9a4b94999d6a4642d44698695b152264cf45a9398099305598458c5518a38cb0c48898a8d924d53927264cc4489925acf60e2d430c6933a8c31546b9a3e28c519c67a918c8838753148530d4e1a4913389920462a14aea380d4c5a8632ccd2415872b5e895c64aa9ab390fda9a2b31061a4633351721fc7511931a455e950a9a64a13a9aa4281f485a998cb330cd54887515331a452b3d129809013255f0568862c9462c1d191420c6a106499d5610e6749a556a47c4e53531c1d5e1315e96a629930751d2df216a12b195e9a28ea56671aa5e98a464892648eca56b0112a16f012464998608e8759c656a23eaf2d480a3eb76a8af29cb768901276a3c652b62a44518a72de6249501344fd2dd660319e5473111a9162b26431b)
(br 96
(k 9 13 0x10d4c4c54d45ece42b4c986cec2fc86c8d16284a1b25050d261c8d7b150f52127aa062e404ad2d456a0e84a84569ea849fac95e9010c57ec4c1fa4f5698b1f1fb077cd2c3d54682a1a44df20911fd434b415a221b234147cd2e127e896a8d132024061b230d189d2e42af0b52fc51b261a1eb4b20286c147ac848088d8692b90afd1648441e46a31ea8092b3d64251ad43992b1ce423d47a90934c8d46c90a1a468b1cc8395aa33492b404ad61c157a2ac50a47211fa2531d39afc7ec15a327083a8e0228441d2b5a883d4d93311925ac057a26a5c9424d58b071566483b9e49c83bb1652875ac05f2688b5324d10ee49592f9899313141dd8b0107cc9542628c580cb49c96a4298b232621368580831d7cfd92b264201bcd246ce64a26d072360317125648519a43fb0d5a2529cb0c948a52b6726980af40c33fca55a4854518622d1b2980b460b1b)
(k 9 13 0x3142cc38a04e71922a9cc8c354a13162e2857a7cd2c1ab015192121c7326a9da8e1a54d2317f01061a853180c8420c61a84c9909464ad7f0d4593119295c6464c34a12a628d87015ec9c458a15e9317c849942f94392b4d5179e9014d517262f95191910250cae0a1171947c56a02326327316e2de028590c6c3264252cd5434f919321418d522c62be546192c55990714682c6501314488a380b546486aa2e032118a46642b315a64a4e32456c9e430d91826cc591993173e47cc7c5092290c64315464ed3d90c0636af073409195e8c99088bd2d2122eb91228b8b390b243248f966918c843ab4485315692295a582b6973189be63618b190ad2463231447d315691f2431931443cc512b5a5be421234ab50247cc5909254856606940923190694091f49642ad12142883d4d22c55e85f97a5ac642131f40ab44f642c518a8ca4b1b7cb25462b4c52431909ea0b394089159ae48c91f465135abe444c4e49c9a45195ea644d1a818b89146d137c88fad424567250912356719042a2e818f966ad10a44922c590b248993991861a3a41a5632106950d24dab60a15a42a6c464ea42a4289a449d64b455efd))))
(br 137
(br 126
(k 9 14 0x176b914657840ae57622ebb1925d8c948abd6628cbb0a362a4426d5eb95e93f0bb1ab0f5c90f5990f62a048da5a1772d8b8558c925d8b719fa4553190c94c4b35197617e5a8af8c95a5252d8eaa421421522a90ae0af1948af54613697136a957b258b210c98d85258298d2d5a304af11b4c52e2455f190ab4b95e8dad44b89b2455ec9156182594d93b26b1b59c3c92a6241cb345d263251957aed722bc20d462f52e4855f19051d1d1d90859cee62b512e26d5e0f25490a2bd132151b243063b0f6289b2429a89318cbd98a8d0f17260aed7ef9067274414c9a4ccd3f4b9198d8558a1a75362756749878ab11291a5c0faab26e930f609234144756655a371911b5383e9dd561f48eb14628973ebe4454c59bc653659c3c8d8975595128f1b16e4ba2e3bccd36c95793517a8d9ac9aa668c9f48297e91cc453d3b83acd76d1)
(k 9 15 0xbf17e3e556c50f962adc202a35097e59976d5033a7ebb8c859aed93250bd8c851afe421eaab355f2598ab0d117ef9a5a7e9714b6887cae4d1558f9485334dabc285527c84cd92f97a8bd3e4a956a8d823e482b444cd3f68adc2a4f95c919598bf68b5416654b2519192465a2b79fc94325195e9661199aa634b68c1d771511908f8c89746542f95c88cc1d6614f48c64b3688c94ad2115a8284bb165b01192136c980af45688ea8b0164be42acc32ee52d16091927ea31f2ab05ac045ac655232555465f225c8cbe576b9101203195484bcb454c6642203197cb1480901828a71f3072dd920dea3146405aaaf8cacd9b1b232908ab7c8a3146a8be501a18b31672114659c05aa2327c973511672113f10aab538a928e94877a8a1567018d86296605b28d1b59b5543193e43d54216f2546d664944b87ca9d271b62c841ec7caae9a256214c590a9c9e912428f93b96eb38d851be457a36b36ac059a242f940443c6415251da27b43c945c9a259c6c4055a25a92bd54268add762fca8a6c61d345257e7ac84405295250a14380a143da5d36770a19297262895d44176853d9874d8682fd4646d36c5908931052161a7b12d51d4c4ad4e28536c350c96c6e02a90bb30c4852da99869b80af45392e4a47ad448ea4b495597628b2128b290a9508c528636a1d442dcbb5091d14315a1d2536d11215189b1648a8b92fe527d1154d692455720ca42ca521809eaa115a5392b5f93328b2b4dc345589710ea310a4badd36c5a68559362ac9b7ac76862ab2923a9aae42bc2ac9bb4a866ad10af4ed36c58dbe5830f))
(br 97
(br 141
(k 8 13 0xbd3c52e9b0cd7c8a15497aa715e66acc668cd4852f2b097908ad7c8f90ee28e774b94f2184895923213e59b1f1f225cf9484a1b1d3617af1334c7182668cd7c98f43538cd14e304ef213e4539054db1e3e242f120ac70b57c8b5234a16ab356616aad12ea13147c8c1548b92b58e790b54b58e950bd788a76098f0512e17a8fa5d4e31d66cd95c048094e9589594ef19e8c73f52a091404eef1232c729c6394e59d3d2b908f118e5dc6431e9ea1c0460cae0a25c3c8ad90b1c0dead54929609194a58f058fb448c9e2464f19a8c57c89ac245da565997af19e8f931c142918c84d64a8ca45e215255be602b32567cb159a173392324f6021727915a5c9666f9caf431cbb5c863ca4b96085caf4b378cd415b396082a556cd28ac78082e4cebd78cac57a56122c131cf10fa47942bb9ab460b07)
(k 9 14 0xf909b4b8ee6ac263ec520a07760c1686087a6e0ac19b856b1e3ed11153350f7c9a20a387a4282a6d82f5172849e23f5a2bf1099e99a3457e2ecc726a86b0463976177497eb460a18f053145db4434516bf78c1c1423450778abc51d2cd62e4d10f1335aa7e8d563acc202cd6a9fabf051d2602202cd14650952bf8484ccc782ae4d17885eae457b45fb074588ca0ea934468a0283946f120e344f54052e4054687b04414f183878d2c305e3054860247ca5d0da2c74d863ab4669e23458f071e2242c55497215ac72bda2fd21a2a453b1e027a91f20243cad2365305485a2c1558c70ad5ea1a63846ce47ec15a3075dc8c808bb78833c3c84aec68a1234642c75684bafc12f1940480a32a15fc3c5fa0268bc493a1e49d0f808a17ab34689eabb10f2d4f1809ea3c52168b1daa24ebf0f94064ecd04e9525aafe4ef1099b45e2bb19a344b9166cd78b1e0e050c054f0f14e9485397b0112e638c753bd67217b01345e284c14638a131c97539ea13650c3da3210bd2a61e7ab35832b))
(br 93
(br 131
(k 9 15 0x1013e419ab996850ae69652c59926b55fc2415f599452d57ea9b1893a5bc43c5056880b57ccc572255434b22e45d355c82e49146cd5a305498f95185c8f92f5e250b350508c972b53c4c92859a1a27895f80cae0a4759c6c2e5e2324f14d878a2a9b50895ae42bcf582b443c47ac15722927ac15a28d1463c52a66be556142f90a14c5732d1a2c90a14c572085a4bf5a30518e7c8f9348f9509151430568bc5061e284cac549fa0b92850254c251a3c5ab171527e8a178b4484c357f331825c9ea3c5a2215924acc74354a3242ce12345e2a1408848b378d2450cacd2172a10a178cac2a612255e27e878a54a9be84dae456abc415e2a13d7131717f0d0f112b315cb1c9a9fa214a12fc50b36124ac31d0966d24af1351c59aa178acc285e2215fad1468fd0a10a32d542bf5498e14266d3d67093463a334234bf68bf466899204b35fc2431caf4a86395f496684192aaf68bc5ab23)
(k 9 14 0x638f912350c84284bd91c5cc78dc0418321232fd919192a68bcf498943218db44152938d9191ab2384882af50d0f2a116e3ca128387860cb46a936236b547a4c23e3660a8450c3572465211f2355724648c9f2b7508ad30464982b74dc3dea20ab73549b46c4e97a9289721d825b831a86362141f50a7aadd2509d7ab55070f1428d93346d1e17b05608936abc5a32b1461153364ac93c4fdab87aa8c519153c4cd929fb57469010c93462a26cd178c94fd0f5b38f5a78f14a8b9668f13351e51b562e0d580c84cd28d8e20b0920268c3c27ed17882b4a93358e7b87c94848c7242d17885492a66b1c8787b56560c963c8505123909234ae2e10ac910ab563c0636b309d26e6250921345ea869212a4d1101ab85cd5d430d2421375768bd42a7576895787c9460a322cc2ce1285808c17a897455a2d53f6460f70f266d107d2e4f70d266938831ee1f2524e16686c250a11f27498b996b5656bf))
(br 89
(br 141
(k 9 15 0x12278c642a56a508c57893b2849c9c478a547e838a45e32564c1c25aa9425922730f5a8a9ce44e62f4378c048091964a1e20e68b25fa46428e130703b9cc59672264c9a8a1443946a987c056a43c43e32913242ad2264c1c5a84292aa9354b59f8b595c0480885649013255e21522d178cf46399231c87abeb631e56464c905b48992f18f91912547d52c909da3e8d8c8912a492a1592c712229e9115ec992a562463ef16888c81ab3daba1d2b87ad49683a92aa92568fa15922caa94652b4b48cc7d6ac70772dcbd398772dd161dd5e4b6561461bd5f478fbc603211722bd9218f195482dcb691325e218e9113963c64c916a24ac511a3dae52227a92d4d92f1838a71fd1f091325e2af054a363ec76889cab446891295528504db250a0de852a647e8e9f9ec9692d379a552c723e9685ece42450b3d5a85e95268992855794320f5351bc60305242849f27892b43c4688f2dca378a4632464f925a82ae484a32a13c48c9727c9d43d85e943538c89aae492a7aaaca49292a5cce4a9c65e27ca444f438ce51909537c5cf9518b92855e14e890b9a8a34911559ca329563b260e1e247cbd5ace4f917a2ad0a4585ecf54663b244f4891dce610932542854589ea8487a7ad55782262e7cd0d4607328cafa8c5c2165af983a34414e248d2d4151e192829430751aa43e451a44b94688f28c855a88555b14af8730b6778790f1225b78843cc796aa43c52d9ea4556116a90b651a3451916951468915f43d2a8564adc479262af3f2af4d25b474ecf64ad214689114eb555c5a8df070a9244b6b731c5b98e83a3ea3a984a96b2d25b472ab3b7c89527a891215792145946a16ac6602cd)
(k 8 15 0x19ad53f441d164050724264a1280901b29016aced9a7e8c509b83b24849aa425370178a8c80a0e405aa11aa321a33602d5202085356028b66c1e1215780a8c50ca355e02d51aa2a516192a34dc1de223290a0ad119248891325e268c1dfaaf0af569fa17e8b6a846a6ca751c3c7e9aa3550d40642668cda189b15264c344dc0546116f128c5c9a26485ca2de3051e255b360ec7084adc84b559a334d108cb3602d578854b5410f016aad41524e89d48d3480ce4b62a4b76ab361e1ab011aa4b60ef115292a728492d78c144b4f6404a95682a61ed1087c050a4949554b256e21e8cb446896aa918af16ac842460a4061e254f56492d0d2428f6f183901202f16ab358f2b))
(br 141
(k 9 15 0x304c70c64e51a4263a1e2a90f133b36561e34b1e3052a2cd4762eb912a6098e5c8772bd9af905cad416b1d49aa42d52a4591d49b36560c12d69620eaf8290729d9a8d8b850a3ea7908ad638c730418f1f60c844292616a935cb35f30124278a02202b512b5c91f4b95ef112b7884c9432b8c88ca524bcad2180b352a27f014ac9587145d2b83c7552484a920a90b041214ccb63b016392b23298c7c38c1c5a983011077891f7ea54a7a563c54b8fc8494a4283890cae3250c8ca4e02cd7cb14839f230482b1c8e9f2f14984ae424a60ac15091d0d64aa0b0757921202c1135318ee95bc482b1c274910b92467a977884866a94c15824158e8d18ef98fb442128c9094c593535e8c18b84e60ac1262c96385a92b4b7c8b510723c9b5e91f41d0554b044e632464c9192a9838a1b24974db1c6096a28592838b540850992cd4a91f9094310f6099250d6b3b0ba2ba2e2d42bb069e83a84a9c7d5213b8cb350f7c93f1362a4a166d4c43cc94158211e4ab248ca0ea1668828ea4a90b53789a44659af95e88fa5c47d820b71f54c1450c60cc57a13134a5e3ec963a9e02324bd3e43c4c94a98e9b0a17c84899aa7a85523f4f15e98ea719a5953b22e9b5489b5e9192f44ba6d8e3c49b0a1538ad1429b8baa4a9af46099af931e870112280992122f146429c80a5d3721548153214b92164bf426ea6f15e8ad14d8cc041e2a5a6e42c97c90121280c14242a748a031963c7c424c92024c592f15e855d1d1d2f4848c1569098eb1e6a4245e90554c0454bc43f4f15e92547478a126954b262e3c464aac7891d3252a4c6034b7cc1d8aa3)
(k 8 12 0x63ab4314d178c9468843cee50ab61a334a32fc2a4d182a1e66d0e02c11a2fd1e2344f5938f51e266a8546078c5d73394055e1393bb4460a12ad63c1c4a880b061a14701202bf5498e21e90b04fd68863ab4869a2c123efd1a23458f07408a32b42b61a485a221e90b4602c13f4688d163c1ca36505f94ec17a92a4242ae8b43d7e90b061a3f466b0433521609fac5101609fabf0bf334a384c1d522bc4855efd1573b94e838fd43d7e17f5790b05a22b428d52425014853248582c51fa2b5073f52a90b458f1d)))))))
(br 93
(br 120
(br 92
(br 145
(k 8 13 0x25a32c999da6295334639a2691969e8d14351b26a869a3314393d4d450966650a12ccca95cec3296395cc52a13695a54c711eb36694910d5790db19663450d43d14b19361a26943cc60a8d12b52864d3e6aa2935989454d67a1967d2cc3b93565cc44d69e4d6633d438639fb2d4f465cd43494265cc52a2849aacc2353656e6b0d1966484aa6cfd34cc60a1a4af07f4da565366a59a859a9f098a8a63d25a2514a2abccb13ea14c66a197098694b424bdd1465a236395cbc15363958a131cd124488cae5e26cfd21a13e3b916a19ad160ac3)
(k 9 15 0x2c62547ea75a2142b1a0c937c88d2323f47f7c9574951546a55673b186828c34148acc48c8cb4bc54cee4a32d3b4be2a4960b67688830f24aaac3e8e247c650f15243cbf4fa0a61a4c2fd3ecb25e4f959828a961a866a16a11f3b4a88f6689598c6420d0e4c52b257c89511ecd2fc4a8931a57e19a4ac46da4d632550b19368fa4c141dd9a23d2a12a695fcc62e4549932c84cf48c93b87cbca2c141ed2627c459ec6326d424649b22c4da7d96bf86ccc418b3095234f9a1aac27c3fbe526bfab87ca6ca68e2ab0872a4f62a49b4fafe6622282acc21d1a31d368307c8dc6d4d952bfb183b9112f8714d996632621ec6996a222629b6589b50a0c8b8fa2847d84838cd52f98a4c265360715ac450eb3a590505f90f354152f49860aa47126d43454244192621a557ccee1e24caba84889114166663a0c55e0aab10e2f8549f6221ec7150c3d872b19a6194d25a43d875982846cec2555687d65058690509dace4a96d2e2e24a29ab598d2c96a629526296b35f232c87a8498a76578cd4ecee2bd3b468cd285f343045a55f24f61257cab15757cb595d2e629308d1ee76828236b35f0ca2bccb4696b4b43d0e2bca166acc43d0e24ca182b0e6b1b))
(k 9 14 0x11b1f34b095388954cc8c4692a24a4ac6d2212a91264aac9354a48a39d88d9c4389a4994ed7a0835252b9da55aaa507d235924950107354a55aaaf17a5a90109d9ab0f80cac808e323438a12f42856a5ec8d4709091808e23252a5086495e952866a262957c9011432515e50a34d50848e28d27d433516a354ca164c7424af4692d2bd922ae5750d264612264c94469ab010f95e8d2952221a5096a9f27128656cd19a084b54cd38c64356624b51166a545299a13e669c536a18b860a94a494309868d518226daaa510f4e89f529aa1a4a15ac242cd2a3484f98cb350b3656bf1332deabc8e1a7c9230fe489234acac8da6691c344ac48c6d2af9649aa52c8da8d3322a958693e666831355165e0fec94fc8d7a21a2344d532d559cec64a6a5161b235784ecd40fa9f9a9f22761ac926a7c9664eb5428c38a1e6a7c92f0e28786ad450891a7cfa4350e5b82ca1e3248c436668711b32a8d36bd84b2c12a9f3552f918465f220cb36ad2c659f21074b6aa552f9d90f4ac4d6364d646a3046a32a1418a143e5614254d16472f1422851a46d2328448e927d54c1586d1))
(br 135
(br 104
(k 9 14 0x7d12999a4651a8408ec79d90a4a49d5e8ab27542830953b91b50c748292a1063e52a771424a95543507270634ea0a0494ea0d0f459988b27c1e68a1aa958e9dc97a3a6aa0e4641566af13a25a20a2c94d5f67436664bcbf4148ed9d0d919454b410f2d4f9a48292343a76771065141e68aaccd4eeafa189da1d0559ae41429513a87418d5598c1828bf0f99a954a8a6a86d1c9698305999010bf4168b490389e53a5c95646ce646f508d214734f89ca54828854aa7e56256952662aab3aa646254aca74a9959e43d4428f35995a3222ca2cad52a12f955514f51224a95510b674e89d50d64b3a0b231424bc6390a17a879ad653b2b41b0c94a5a3d6964b4f5a884a8875fa7cb2945545498e88510b4996854b548ca744eabc4692a4eae43d9923c906919a9de861065e9eb672522769213a853d6a32b0d50f3459aa321523c93a42d16929f14596a522a54511b294666a27c4f91aab1563da7692773e87a9fc9493a8325aa2aa23d4fe2752941cac8da7c4a5823e68a4b5922343daa53a7a9dd42524a4bf4578949dd3b45232a2ab20fe46abe81a4cb47c92d4ee528d87b27c991528d5c83d9061c47b46846ae4ba774ed456713)
(br 89
(k 8 13 0xd525286b245c953110b9356770121a284a90cd38ae693092124944a8e3196493b192af276935c9095089dc261a2e4a31725563a950915c846cee02cd7cc6c469aa25a91236a18c8771723aa442e4ad48994355ea8c97261276710fe2b4ee274b93d955308711727f1eccaa18483dae484b560208196aa3291429d1093885793a84a84a3d44f6b9a48b946c5c9aa2863735101a283bae6a32f28e16a4eaa35f9dca5f313021a5a872a22d5f26aced721929b1726aa1dea2e4c735480c6c88a759a0ad3d4a49eab9a8be446cb9a89452e65b0189824c7b202879aa5f4b2aaa5a8a44c87a8d9e132b)
(br 80
(k 8 14 0x22661ca48c8bf5243bc4e122ac89d16022741de2661d352508b29926619c445926c15c8c1424f52528db0d7a4051b16784a461fc4248e7b1de268dae53f3509f30ea2145549325149f60ae4aca8b1b8082e4f59a8b9548f55ed151b84816a9354ae4cd424a8951548c15ec4c2a2a297d52c394cac46c9aca4b5065aa96b0956849d2b44e8a9d7a8bf07720d824e97495860a12714fd143050989bd461932950bf44e9a1fd32b55cbe493a3a6193348cc35c85562b3b8c82fd73451865c9eac17c8832e42f5061067b5c9e431a8c5cafe130d)
(k 9 16 0x3e5829d192c710560c348086abd582405520faa92229521266c065619a95404f57c8f92a4c91360cb498487d498f97ab061abf0c7051ad4e2a918e918487931c2a6a284cae222a4bd03cb0cf5a1b1e0244c389ea888d546c8996523552724ea36354acb0d131231d2568ebd6a3430f538c35f226c31abc9308744d1a7711a61cac55652187293caf44d455bd6862271b4a6aaf917a918bd3d49e1267f17a831f25f958949f327474a4c24f531945474f510f093bc3582ad246292809dc80a7e265450148d8e212939eb2d0f59ac4df213d60aa244e032d1824d539808f9a8bd6561261c46524c773d53ec113e48c643b896c4d3f0120a305ea1ab3b12b2d0d54abd6023044fa5f514b48287ad44f296964d588cac7a9354ee323d60213a953344a99ab50f6959e622c718e08e5acecee277192a260c7460cd52631c10eb549a64d506543b065a355451ab2d11da8a5aa2ad6221455ac4460cd44eea31d12226d832d7abe68611a3c97e8b11a77212464a4c26e229309a891380a7c469094045f8f3114f85f9a4469dd532b2023b87149b1cfa24caf4243e4d59d9334ac425aa2d5f33b498795787cccc7ccadeb510c2389293c88d414795786d1e5ea20c97a34949e5053bb061ab9))))
(br 132
(br 95
(k 8 12 0x11713a2856a8b0356be286969f0d5a5ace6a1028325a7f8b81429f2ce634b7cc4c5aa8a1fd636a9453552d28a4f8264ff49205ab638b85993f311ab0113ecb1664fbd440860a6cb932a866a5145159632ca12e6a254d8c32c5ad24cb2786c8c6088f5c942172a154846ae4a10b92849e9f15a24ccb5c86350839ad41cd96d58ca045c8aac5542a98b8f52843f9164fb2c7a94220597552a2a4881659431986ccc1425ca2cb312d284c6812a46e17250cd4a9a58a29734b15255652868a9a2854d1573633f8b91727d4c431a8413ac9304ad658939c454c4ccb50d549acb6661728d17250902285667f21b2715a3890d528d25caa56b2b)
(k 9 15 0x2f4f917a7cbd420d13205f246cd5226519ad52ad1133b9961133b91321d96f998ae42dd3a32e361c4a95ca847e8f9899394c49c93b98be6361727f172a995871204196878da446ac04a10a16690eb99aacc296b380859ad4c17a87720c9995f336562a6268f18e8b8cd7ccc44d4fda594b89acc6689f2a626ab5c85cbe47c9552e4f59accc51488ae4f22cd332d59b2b22e598b75e9522cd5517a59c044fbd66b1350cb46a9522861a638912857a13526ab516ad5a5c4d6635410f2f8694b5991748ad48689b2457aa1658c705aa1ccd9ac6c1de1a639174d556a590e4d59b3325e284a5a7c23432ad696b39a93509f3289f234ceb50ee55906d58bc4d731921a4cd8e4cc7cc4d424052b256832324d5424ae034b598f5166b510d286672f15f95a66cd13e598f57cc4c4694212650cd53e204714c4a17c838b34f94ac438a166cd5674b5c8a8cac7ccec5e9f35f1278683bc3486af4f99993349e5683042a7c818b84f966b913f1b9a89aa848b8a19ac6d7a2e5f34b65b24122bd15266a34388f5085338d701222714c949434a5a930154ad45ea324d6024d5ea86b2566071438fe25e43acd22b509ac6d3e27d7a05a93a7597d361ac9658bd2ac356761521de1ac1a49ea8d1660ff1310eb331d2244d0110e34d2444eab1154ad55a16a9f19227d6a46acc32d3e13e6aa462e959e459898a34871e459abccb9a8b5444cb958cb86cbc9aa8a23c9b1368d15e836a9494d53e1dd52515514d4355061947146d2d67131024c42d5ea8f4f98e2d4329ea8d59b357214595a6a52427cd47f15345152b586cbc59895d14b554c4c59b348b952194670ca4895d66a324e549658c89d28a7d3349b2369f102c39aaf54323))
(br 126
(k 9 14 0x20266b24c70c99d90125a9793ba590598ae452d72c989acc5697e055c6cc3828c335647290bf4152611b052d4bf65cc5722cc6391b4151333566b96480b3a5ae56a5f8b964c4c948d52bcbd4c8bf5487d18f1d6495716643abc4fb2d732380cd46494b48c2fccd91ca5722fc57a265f996c912655d5e2fcfa48c3b9051029565d2d6655c89cb51eb98c8cb464236c95982d5673b5c8b9172b5325974b2fc66935898b927b1b1355ca32d59dc8e03171962cc989674b5c8cb2b44995e6591e32cd598865d2d66b941848b3446e331332c46c4c6374b48ab44cd064be5a25b4323a9aa5ab319641cc696b95a892c6c8cb2c8999a2764a204915aae59212a2bd9ab95594b32d7ef90870876ac4c59ae69630d132362ce96b9828b311e59cec59a148994f12b3144c4aced727704ea1c4e6ce98a7cb35cb2e4632c6910a9925a65ae48e91d579658984ad2d722649522621e969d6a98f19113a4a322bd73054191d2bc598831f53b1311513b2524b234387d0fa3b9069d89a0ab9649232630524648e0ac30d6989722352d11a4ed24fb1320a4157245e269326a82896a0a8c9f4489ad2aaf558989661969d354fb1312a3e90554926123989f4236629d65ae57ed1)
(br 138
(br 140
(k 7 11 0x2e45997281252a1089c6cbf32d921c43e966579969114b8d997315c85cccc5c9664fc4c618afc4d3f1b50cd42867625ea12e450afe662ae370d06aced5e063a0e9e98ccd1b1062acbf4596663ced7218e8346d861ab6711b35696b326a5195f48a7e26d1)
(k 9 15 0xbf0b55697ea910599966a10bf2b4f528667170f55a84aad57e2b4bf548669529d0c382ca48e93e61aad432b126418a9142715981c66ab36581fd6a24c63508791b535255972b45d7e13aa11e4a91523cc5c8b85f20cb3166712a656b588889d848ba4446d132ccc39a91b8ba842cc9c932959598e2fe2f3107f2a52a27d9a52ca95a8cd5585aa54a95f8a98bc465a2840b533a86560d32b9c89d56927226a5cd597310a48a9b6cce2e58c488f29b2a4b2c9e571182ae44d53e5492913e54ae5424c529041ca57a44d52ad102549318b850997319aae60a58c5cccc1c6625ca043d69206345e62a4a6b335ca7d0d0b9508b988aa57ec115247a360cb8e9ea61a8c419972f44e521aab91eaa3129938795b8c354a54526564fc4d5652529156a910665c9c2568394a92524ab54b0c1f460997313f85153e56cc64e52552b9172a48b320cab94c4e0a0b34c93a54879524afca4a93ec4c2769213f274c88527652f51ea1e52620a75222794f8710db2d4e952b95fb44292cd32d2a869ea22e3358e57c38d2d67515c85f9969543431cb348bd445cc72cea2b9256244f52e48b966cd46866cad0d978aacac4295221567498ea865208d99a362aeb1ca44cae465c6e569507f2d656197358da7c46d96bd12bb18334e34b5c8a5cd636b3136968953363619a9b29696a55ea254cd5cb1d0d9884c63612a65c765291106af156639335197ea5bd44893250c8f4a8a5b2d3ab923659c97da55f94c4da2c9))
(k 8 12 0x1932b2f4f931c1ab114044ab26561a4f57cafc898594a12d6234b1114c56b2d2224e51182a7e562d44456a6912d2abd4af7c8830d32363ae410a9b648f94055a2ac5192d4ab250510596b0da224c648b35a8b50ce34b265a95272a290196c15721355cc5d0d3448ba6a52d136894b7c90d4d646a114b44d72186a344da2ab21a285f21f489946a19ab248694245c8ba1a8d17a86b0d5a4e49caa46193f3545d0d5c8af2e4c368c158245cb51195abe48ca84929578095f958afa1498a5b01465f21c438a7ab0a625ea544f8f6a19ab24af9562d5055085089b57c8d050c7919664dcb62e2528ca62ab246829928c966af12398847a7e32a19a8c90ab3b95f1909131d925a9572d7cae59b1b))))))
(br 101
(br 120
(br 87
(k 8 12 0x2049558c45a0ca31924647722c7ed8d06232b5314c951be4232b1a4e9122a8ca4eb1a550632519095244c9349f2fd51b44648c93787c91afd316c64d4555015a9016a9a3191924a922c5a5acc5c992848c5518a126ec561864d4c469ab3b30d6612564ced392aa9d8a34f8916a95961cd5a22355330c51a7ca993e4ed1a3e89f236b2c986947122315933b04ad565a11ac99a8c59c8c39bd64318c92729aad431a3291598c9344c5425474b7cc6c2858220b57515726290964901202c12e45ca02c93c8c92e5fa2e4c92528d0d52d697190a384986a2cd56627c8487d93b261a273454644aa0aa29451f546203350d596a6b6748c9c4a84fae4c982bf5a323)
(k 9 15 0x13ec10c55e8b52fe1b090d110e9f6081f66a9f2468894298af49893192b4491a5e4ad7e82c353ab909f6085098ac1048a850eb58485e982a121a31542b56181e51a7e98a9f21a256bfb59fab50a19aa1a4d45fcac4ad7f0db59357e8c3234950fd4d586bf68a75728b1922844884c52a86ce5729d5e864a669d156916882553ab917a2e52ab52fcab958bd1314166643646b917148d2b5cb053e2aa4aad417f334eb242fd3ad1398418ca8689150af49c8950ff050febf95ae45e94e4f8a16192b28432a6a4d50595a1a62a7d72c10a161871254a14889130e5630c7520e1ab545c9c262b99a84d986a11263fae57a27cab13eb968a1a4d450af448d730d43891936bd09b5596ec912b34893cd493a1a7f4fae52a26a5661ab982830d3f35172f91358483fa7d734b06d3f45c9fd3f3d10d6183fa7d7305608067aac2567351354988ca629119d66f90c39a97a2e4c33261b3d0e64e53d3f5729508b2cd73055ac6c2548559c4f91b356884fcd4274be20d2933d4d7a12ac93e43aa024665e13a23a448dc04d246df21d46293c7c8759198d92bd4d84fc34f932421c69599f2b51012850e27cfa2848093e7d938a1246323249ac0536bd192252671bd22324b310e48a7e6a3261a325330793a93e64c6df2c5848a11f4b53150d26a8c8796284066a6727e4ebd2ce203352164ed109197e751421bd8a915e891688434e23eb44c54fccc62a1a7c838cc49a9f438c34c513d3e53548a02a15e90507d4f9233568c6d86a3))
(br 126
(k 8 14 0x21d5a5c8872e49164a0335202bd2120b39ec2637170850955c84988759ab6622ac8b232b34c5234b8dbe4a99a27c9154f898a134b0b95fa0b15459092f482c5c55a0ad10b52ae96f98d8892b4c94250126280ae44056a64af42e60a26aab808bfa4b464ec1005740d2d66b52f6024048942484c5c5aaf5821229f18abd08ba6b1b48acd923251918a6099248aac5a8c564c6c2d502262b51554d55a62b2636245574b7c82ac4eafcfb131393e5560df532f4b3055116a6ab8c84d53b8dacd929115691919232bf0fa4faae6626279464f98db0da2a31823050164901202b9153408b946d22c9598c50954167246522b916627246cec26ea64f9470944d02c919291c048ab062e2ac51a26b5226c919291305f211225a35c4d2244d3a2673949d2aab2662b49d5188549e26c90832ae668cc15a2af)
(br 96
(k 9 14 0x10d3e48b2bc5f8bd64a8c91845d027348d460a14f9f3132468b8c92aca13189f89a8e9644c649f442a850d10d28e7239d56673515e518f9a584fabca355828e96f95ab145552d2fcc90fe2bd565ca866a324a49932f09f64a8c4fa9222c9faaafe1a1fc3fad454d0d51b257b270b94c66a2aabf8681730593905173273fcac55937569272274b20b335ccd499c353e296a3129415375096a25286a8d93275e8af1474b25a2bca32fca1a5a0b351139b83fc4ca35585cc749f5f8ad15ab982c9da31510d9e917434d1518d1079318d64d50e9f136689f24d4f91273748d3e7f26a4b5f24dc80c8e7a10e931a29ac8e968b1f224ebd34646a350857a7cd13e44e61b3d0d13e4ff131f24d4c58b92d4fa8d562049cc34bd146629094057a28c51b15f34b14b7cc4d6a262a343486818e12af26284a8c57c4e6a9f084cd53e12327153afa6d46bd24a28e6a475251555694335a582849f3589be59254cc918628c7f46b444483fa7cbd56972628ad0c3af8aba9c9e1b390fe8b97a24f4568c060b1b)
(k 8 14 0x21ab90f94889f44d721f28962aac80959112429014749f45c5d0d3e58aa108da154252d1b4886b2b50128489a044886d215431b4f846d22c511b9a936272912368562a7c28d36818b893a2aa1868f526a24536751ea8508550b15f2c925625e93244ee10f4b12ba5c4df2434a15e83e50d5b98a7321a629428718ac32fd160e7350e6c5073a9a1b190fe62a7323039c650228439b261a5e9f333054ce719408a9c64c54d5665e913315f34b5194b48c5691d5086ac8e0335226f943428481245671921a7cadc2969159a1a7cb155e1664d63230e6f3d26a5e9f31305190f551ab139a82dc671fd23534d57a2dc45b162e2e53128456942b70ee45942c57cd2e362b4c917e20d462a6a36493c5fcac3897e4197250a2c41931648f54888994753808444ff2b50af64eb5))))
(br 97
(br 141
(k 9 15 0x50abc9a9f29b935142f987b044d4bd14286aa56626ea9628f90ce9c8bd4f9229b8bd87cd572f112d55a1e40455b455e21eb921e4b5392a556d163a54314a1848fd5484653987ae5011522a58a4d48faa50d5c93559c256a21f2b12991a1f354358248c57c345e95e91850d1c1c567575661f35043d8b3554857b157a7978cf45e817b3987a128ccd460c342ab3987be55a0a984cd50d3e48094e38855a1e96aa438af66a43c9f8687527d0f7cbc58a1fb194b4a10fd8c9421125357aac7e93525a9c84a91a42d4e6a530a79a8bd9cd0eb30f2522f6722466a11e38a9455b1487a14274be538bd38cd6b2f168a8c26a4d65ab3256a9142f95a8a921ebd17af925ad151821ead284c5848a98ccd44b55654e1ed109ad4c2855347879099bbe55f1318e508b50a2c7cb346522c75c8a2a732b05ac9d7228b2b54b1e0225a1668d42848c662a0fb571571f4b552c768857a5647d8e18c6f5eab44355e31c795e896b1d0d5cce45e8a927254b1e570110f10aad58c2ae3e7194b45822b25665aa9054d658a10f54917595ccd48093d4e52b1424e4f335629352748b5caf42a58a2f5730d1439485ed545e93757d666a4ae5ad178c143c451a857a2f4c7958af2adf206750c64116a12d57b0107198a028cbc4152b50ae33a86022d4912726778cac0ce910cf0f26e87838c3ccf095088911933ab219e12a178cd442844d23194056a2451978be56613743d4233c0445a5af104fa86122bc33ab2a115eb378cd42a556202af5a8a32acaf78be58acd)
(br 149
(k 9 15 0x5b5315cc14454338e2a95fc245098a4257ecd0ab4de0a66854c15a2414cd62838a74b52a41c5525a93c9a98a5a889222b55499d7ef11554dd7e41582153052ac7ca0288ad4405095090126f1154afd9a20c5a8b535b142f51126a8f82ae44446d4e85249a38a1442d15523e4bd5242169b115aafde3270b32f57226abd6895118b0916618a855fd8d52404ad13eb913ea12cc2e4f14fb14222ad094c2602a1142b93d956a95a86a9e29f24c830594f952b92b4a10793c4b23e942a7115215ea10646b449f2a542ab6089f2a47a9f23c57a54a9c54acc1aa598092778a529aa1242552a113e55b159a344b91aa525a2535595255134572bf1a21d4854d95928b055989d31462c4438af46898a855faa4354715c98a1e3050ca4a90938a1c97a0a67598286027cc9c7ca0288aa480a925c842aa438a868af10715085c9573899d53095fad42aca123451542a9078d660a836889c91a415525f5c91110ea1139828b93c8b943bd536c145c3c5aa2a2d468a349c87b549e61e344446f6b1ae5e21270f2a9889272a60245446ce4a968c3d2a08d1c672b9344aca8a15b559cb04b1a5a404d1a2aa46093144498b0572156a968c5459893a941ad0a49aa5a223c4464e7125a22c79a4a342f52223c593ca6c4d8b5234793daa572f18284164e4d8b354c0425a9125a8959bc59ac7)
(br 153
(k 9 14 0x2f44a99af95a8932e4d12fd530f17ea31f26294220da2af10f5490f2a5721a30543d5ac718a5c878cf4434c5345e30518acd9b9093c43f43cbc572424f162851a0af168d6e46078cd686b90a1acb445ab161e454cd17a638c74a85ebc4c131e0ab90678798e275fa788fd4a85094ac11faaf82b45064249ab34b918a5c9422e61a1729d2845ca7d7af1050838af5729d78b443f5092b6f14f91122221438cd5e284af61ea95fa2c2b4b93145799aa184842b14a1788a11dc78b1478afd524244a60ac11725197ef1868c51ea5095f132545690f142f162a8c4fa1ecd7c9352a482a0c89a0b150ee13a8357bf422ca350bc5a213582b047a9154a8952a47708d60a0e0ad163aac5f81c552bd1226ab142fd7a2851120abd38ae5e22a43c57ebd3e59a4dd23414f10a15e9530f21e455e23ca0ab9608285527cb341f2f587b04434f92f58af151882b048490f0be8ac1582ad23225479878279c5e24546091e43ce2f182ae58e9b)
(k 8 15 0xb51a2c13347e8d178abc869a2345fa2a450af50d8484f89127d7ac5167ab89f93b45e2a318a153015f8c5578d1315e21a2af7e84061278a850d0cd3f602202f162972bd1728086b20de2d1939355250d1725e8f186882b05a2831095a85fc255278ace1e20c20e0a4aae48292a3c59ab3638fd26a57c2462909202f150a1a1fb011e2b91e2c55e8a92bc48946284bd82bc5a32720a295e2414955cb1eb68b17a2f5e21e221af560a2e1e2e4c109541572fd0f251c24cd1661164c4f3055cbc58e9b18a6890951880a12315e29f4347eb464e334848af424f5809e22e4bf548a93c4284cecd59cd478c345160ad1878549392a5fad10af68a8c6088cbf4f1122a968c14244a959b358eab056a02bd3e4f6558bd3e4d127c48cbf84ab4848a9afcf7011a2ab518569013e54268abc9b1663455e2a4f9142d151aae1f13))))
(br 89
(br 141
(br 102
(k 9 16 0x1390ab1a676918caa42450f469294e5315aae45596b01091988256333b3489292b314050a2e55ec92021fa8cc056a1224ecce51c65422333d123290ce4f8b548cc4232715ace5e23f424a91214e25081ee629cadc8aa73194a86f15c8f4da8caf64af45592913701425420bd38a45e25a8f10b95a9e2c510142542a93385ac0426280a1536c963cac968a148c5bcb662172b516a51a86122bc5ea52912aaa112a9d90a578a350d445e88e9c50b3164896b14488952f5473104ab254608d9ddb5227ec95e208d39936f10e64db2448d1a35539272855a89ca0557245e21a5933b08d2a67655ca34da8428d36bd0c98e8a14f850a151a2d4f1285aaaf80c5c1231954896aac2458e57a3431cee57ad57243cd50cf310899ecce2b27b07b33b561e226674fc64428ce2153e1c48587c254210a1ecd5578892847b0f12a4487b5c83dc3d42671560e6ab228a13d850ca450c643bae51a911424d8b9398b957a7de24c48489578878cec9db1e4a0fa2692a38d5c1f44d156714899ca30e2c798a143d93e4c546bd13e4691227c409e27b5cabc248b93690a21c9f0a9c3cc6549ecce15c810ae7b51a85933512217a912256a0e26727c558ab338ee5e96542a45e207151af44898e8992a14663d953538a159221e96aacb086a9fa7798ad498b245aa5a1dcb0abe6af15c8ab081a88449dc8598ad4338af4f833ca53987bc58a27c9dc3c5e95ec90fd5a8a6a5555348b55ea463227296c3c2352d22d7243cc75492242aac4295e272816284ee727754a32b50a8a163a2166212b4d2a28596b2602f9)
(k 9 16 0x244b940410a54cd61f1328c89a842166e808a5ab253973354390151854e1e27e6f3589b245c9a220222a914055eb909151b451a344914055610f0944c2031d20309428812148742489a457aa31728c9f24f6124d4f9488a38090526f1368abd92fd08cd2df28094a4a49515280c15723e63a4044653b7cd46262e531464122852a51d8bc0412d4c53543ae6964d45ecc626f97e8852a49a97a9c8bd4dd0a54a449ca96af08538a02732322a3359b9358785cbe4569122254e194675c8e250cd696871925494221a4ed5269214a138839c5e02a312b29735b2845485b29ab352623150a54be6771384ad42d6020f6b55c81a6728a9524053142a6d923443490a12a6920298a15364950157b25462024e69eb982b1c2a6a38088092b5333880a4a4ad4d223249110d3461e31522315935928c244c99aa1b3d0c54889ea44fd64c95011aa21f5335487be4ce0d35310ef948a555e13e808d12f5223149512abd22e9a9f28564a8e621924fc342352211aaf64a62accd492a6a152c5ac9315abe445c3dcd4969199a8c992be6764d52b98886d3c868fda9cee7a23cfd0ce48aa4afaca549ea5a9cc15722f4c52763995eb50629aa5496b194c41c56b559a90d19262cd462aa6b251c4f8b564c344dd22648af4fa1f359ea1c2458a0a93490ac5648c52442358ac9538c52631780a8e12f1))
(br 135
(k 9 14 0x4d4c53f484972435926894966c7419a819ab542a6222e4d53d602235051728ebf5a214335314d5434388b94685ca1ab554d26121a499234872bc5253d469ab3b1470978a2ca9a3a7aa12354bf9d94904250af19aa927366aac808c9638a4a8e12314b921a46cec51c25e2424848af425e335142649461430938d259a9b1f252442be56a52440be59a05499a81a9a8c2e4a16696a172b5a885c99b35848d14e91d26ebaaf6234a9b3cd52557d2cf6274205928a95226b23a5abc2bd925084ea86320e242a86127c884a5296a0602cd4d8809f2b53341eb51294915a8849f34b6699d57131aa0e28b19c9d5c86295481354bf8484ea443c50f093d443a26b92ac25aa8953018986a9e287848c57a871314a922655226b1c157267078a5238c153b5c8388349c502878488d17280b15ea8b5a868bd45c9e22e4c97aa54b193621464ce5eb056385cc04515025c9572d09b889e29d2225b90a3893944450a02852aa2866a7140c2411a9b3b8425e280a2244653633db1c548c51733578854c44639570110eb1bc60a1433509f78b14425427b0f64f9f2ab4099d9b2b)
(k 9 16 0x752b4c92a4a7406761530128440536c96687ab24a10e253a02aa89a52ad454d142856a9da5c2480992688c93450a4257afd122809920f93252aa4a032d66891325018490110184b25362f4d132440692629a222d7a2028d9da94255014094228632524852851224a8ca03170679ca03493485e99c1a4574acb5927cb348c9422859a2ca9ac657a2458a29d922f4a509ab526ac580c2696f10509eac926a1eea6b51472b56a9d849092744eaf5fb1309d2e4d58c8648b53e5026a9ac648a1555015a87b11a5aa64ad202d58ccd41acaaa0440c066a27cd58bcb6121aacd0c951a6c468d566a2c2266691616b194d4d7534089b4e89b5c840a028d2d5ab4b2328489b649222349db549dcd60222da2fd0cd469aa5149aa92a2b35634d90d1168d15780b56762022a5926927cd519a62992334c52a480b250a405aa6318a8c8d58086727c429ab01a4a94356763168ad1a5bc646af0c94d8954157220ad11929b4ed5e15f0110a57b259a2bc45a02c515ec906a9934b988c99da5426cd22729146c142448115f53276691228d9c8af26c42aae0226c42aad92cd7881d536c91023c4b9458c94d956cd84866aa4b93447a9726697b52d3626e5ac919216354ad45491a4db259b0914b085649aa9b9884b26d3b5c88d12d64a6c4d87b236c6b9828b19c455b148d163444f6469aa9b66bc656c7)))
(br 85
(br 141
(br 104
(k 7 14 0xb944c49a8c14e936487141449a8d4a255055cbc4538ee1aa775c850c9ca551891095a3526b98291512252a852d1424fa8e26c10a39390520a6a9ad2624c49a8d0552b1c48c8ed0cee23b5b404d6474f93c49c952474a1c9ca97e9e3594a82b7354889127e8a5f14b0104ecd4be49cc13f68a891e292a845086493e5f44b144f9f295518a29832928a7b080ab2c193a8a9f8287c9dc489fb531f29aa7e26af)
(k 9 14 0x3e48b9f2c10a18b8857cb344e452923274989b4299ac708527c38a027712a7ca456a414a30e6829470d07f4da7c898a151be5821f2911dc829468563ab47c8a5789013e42033b3554a1461ce7a7184bc552434f95a88ec5cf9071458e73d4147cc4c2962e869f2a3608404c1a5a0a9b20224ca34158220ac140552a5638c109f8491d1392fb1c9f6090f27cc978cd4848a3808c9425e3172124258243c9f325e30d12a12a4fa24c11e2a1112c95189ba6a9f89be55e4049ca1e3d9098e98e15e45a8450c2484b0450902f14fcd45093b28caf6093927de20a951cec9ca4651abe0317109aba4e50d133398f2b0408e2f118cc71e28b2029c8c111a7126676733b9134050f272f109f39cdd0a2a49ca0446a6ec157be59ac5122849098b9f2809350ea62cf438d649509313e71acc15e2152a592a829354354b23e95414e62a6267721a44df22a47c9fe564f5058b833a550545a4d6a21b3921a7312d95aa4f10ee2853e4062e22e574b1524590d2a4434be8b468a14fc144d542549f3136081dd828d2267b47448b54829193c47726cf20a70989a7c8089bb067a3c52a4049ca5af182c5c6084e60a7b0ef0f27cc978c343f4f14abe55e4ac4d4c6f91f2730f14b463a192d8988d26278a5aaba7d1723a808f187be4e62d5330a69a9017cced1677029c9d134f8a950d13959238b81b4a693a7c4fc5c9988298e4f2b45a848e88d3b916284c11faf14f8810c54fb04a113ef128ab68d591c062e4d51f29a80a3ac57cabd9ab9))
(br 137
(k 9 13 0xb9314524a1292f5689f210af54fb042455a2a2595c8f562ad4285354f95224e9abd5f2cd1824d59a0a1a993f0122284cad523f442880d2deacd7c813f15a5b05a233450c242e52b80aa4608b93156a2e4c510931502f566be4224509eb4b60b461e3e4d10444ee9f21288aa484be572b5152355a20a15cd251121293a2af54f895b15553f44d5eb0f7cb04284c50ee7aae53e444a15483b9eab910a7ab15f2cd999fc4269643cc9234d5998a9c258a14262c248aa120d70962d2d3e2964cd9a50850d2d722669f62c262e3244fb145097262c2462bf41f5725098b0f7c89f2a427d06495353bd2ca98a14fc546287722a27d527d31666fd68abc6698a2bc84bd53e4045493e2844fb1697098b8f515efd24e314ada5c24335ea3d485568852bc60bd58a50c3df22bc49d35a99f2f527c8790f8e93f15202568829f46b4887c93f2757bf5a2a3)
(k 9 14 0x4149518a94aa2c9445010b92bc41672f59a89b2e5522a45c9065f94f27868bf414a3091508bf4145fa0a8b0de2ba8deb2710651a0aaf68b042b4b92853e2e4c5578c5548468c14fab4214af4f952c55185c8e68b0e69f10a26d42a95fc24848c15c9015782550557ae5524ec6297e51c2482884a7cd562abe2e24e54ae48e89593a0aaf68bf4939a213e7322d8a07160d2c285160fb0f143274f8c11cc8b1c51b0524e64a557229450b454611a3f53f0525452ca3229aa3f53e27d92c528a25a9a9232707d82d153e6ab455ef10d53155e3250943d422e44258a851093c64e87a84608813041c992f15cabc60927648810c647b04a184bd53e1fe562e4c5284429ea509fc50a8c648f119d01468c521255dfab94f9016aabe2ecd1011ab11262fd56841abda226caf6288094988c9d1d0af8091d68bf4344e264bc52a14a27d1d57b44428952255ec5518a94c4428953155f27828549114cb159ac7)))
(br 81
(br 141
(k 9 15 0x324325362849891ec966af4669e2828a9284c11e250af4b524ac9a58a12f464a36471719a3363219b294e61ef914221a546aa8ca04a14048b89f3e6a280bf59224caf12352ca984c5c8490157a7d6a2a73942429d5f1721a2be6a9f20a47c936489b50aa40e3394060a26c8aa6b09508af081a9a6d92bd0928559aa7289d549aa4b4b6495526e1ef960887a3424446abd83051313497a4c50a20446912c14055ec963ab46092a54939828c1468a132452927488795794d4d8af2629b64bc57a142cd057b1d1a5a8a950c2450846abd8e2bd3ec1212c909143cc984815d225790e793257a33509212c94fbc66a4a44696b392a44e60a152cd91c0409f9aa3647090a5af44daa612c90753252a549315e8910ea5652264a5464af4a9349094d4564ea64a551a335092bd3ef18b88794264c2482b042949ca7b09878a54f8af1530964bc61a304a14c466c042bd0166c64425517eb2424a9cd2cea2bc60b353e276af09542cc453c2592f10c128516639e2a2a3a1e250a9e124a42bd8335898af13946c04f166c3df2c517a6090543cc52f462b242472746a0a2a592c71138787cc9d1550880c9e0ac113e5b88f5ebc5223045152d4ed3954838a5a6960a3427d8247d3b5b95327d7af15293b475454b5350f9a2a3b391291e68b05284448855689aa9c42b146b7eb24a98c97c891ce5354f89132448992f99dbc55ed1)
(k 7 10 0x19280af480992f9094a62bd64827696bd609a3151362b506192bd27d175f89f2a6bd3e64e2fc80ad42d54e32542324b556d4c4f97a7ca7697090c12d4c95688caf4c96884fb25170c56497ef918a5fa4ebd478c1324bd1925fbe464b453afd0b532450aa484a0242542bd066a057e56942f9344f62044ea5230450c26a6bd182508cd3050218acd94be5370f))
(k 8 13 0xbf05ea85724ad7e202bd2127ca022f49f50ae61ecd09f3e66e8297e17a7ca8636172a109350aa494929568669949d50af4568655c98a2e49f7a97b1eabd2369f50be61ec12326498218a4ec64548f53162e7cb24205012b66a2026d246321025ca7c1ed72a93e54214262ae4628f9315729164d2e1213b191435c98ac97e88c89ba7d933514264be636236c9202c119a6085f64a042851966a2ab90c92855a6293a5caa41ea62c2522324f56092d4a4a5cd602bd05098a81428c5324a15488166be61eaf)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [103] [105, 107] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
