import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.R1.H4`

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

def rootR118 : Nat := 0x2000000000000000000000000400000000000000000000000000000
def rootB118 : Nat := 0x3ffa80000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 118 ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 ≤ x.val ∧ x.val < 118) ∨ x.val ∈ ([105, 107, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 106
(br 119
(br 99
(br 100
(br 129
(k 9 17 0x4e541484b10f5335261ec3dc1d86b71218692341e3a41d864e441e832d7aaac4995e12d83982af3d556bf2420f67fc84fb419562548092390a7586ad06b0d7558d812aa92b29d3db0c4a95e2a5eaab0ab7a87d57c6c4ecff30cf721a68af12a5794b48522ab918499865b95e25435a45572d83b449d8879790d5b95523b0d8d84e96a2dcf23db0cff0f254bd44056ecd1254e529688cd80c6d0d21a1252b4d17fc7d0d3dc869a4844b49ca749caa52a909ec92a431b1fe0d34d1d5872f24a80b3646048c943c922f5969fb411fa266b766c060e07d9084395241d5725acb0c5f92f25f390fb2186bfc8f897ce61a1129c9f64af560a6c4a8a97a96225f0d3d58223f0d2368e8c1152cd92dac66983553f6824b48e9ea3d59b41306521864d8ce26d5e15ea9a4ab45799b251864da365784b8ff4ed367d60c36421364ab0c46d2390c74f51364bd375051b4ab3602b3)
(k 9 15 0x25d2f52ccd133232623049712e5bcc66621a2d6629991c842a5ea6692141c66a42f9578b134531484909a2b72727ca62909d483a6e879213357e3f9d89b242af23298b35329315e7a8f5588f57b89cabc4abd686254434f748522a72429b498488bf5793693080a5686475317ba4273858908858da6c242992757e3e5011fa4eafcb12863f4fb2168abe46ab086a032157880c3d9a485fe182f53341834b9892d4fdfe2333b6685495a7b24ca590d9f9d49957c861623e5a90b41d0a2032f21a80c863a9b10125a7ec665e4c501063b286930c6642ff21a7f854c3449893309ff1940642af1014a96254825e62b110f2f60bd4549ea506022549891f80a5c5ba6c92a3298a0293a983f50b8c9ea80a4cc23fcaf41c184a97e91f7f97157e43193d483cc51acd8dacc405196691d3f498bdc92927166fd8cb367626cff11b4d8873f44d9ff1b59b363efb0bf276a72cc538a72b5164bd671b0ad29cfa254a79889f9162b4a73dcee1a2766959c85fe2331b2028cc9c80a3286c84435198790d404234852a4619dc6642b31197e9194044ed3246c3642bf236286869ec1ed52b390ab55e12aab2c4a72b435a1aa9262c115240582b325a1668715259a56722a6330f7a929495212427aa02bf24224af5878934c50125298a02f58dacd9af31013ed4e1661527cb44b3aca1c0acb453b1f1a2f59c88faacb396a548c853d05ea25602cd8792f152cd13b010af4e88fa474b20f2f54b45fa42d0d3d42ae62952b43ee1e85b45ee24c80857b349d262913ea9c85a02244a986a6c4295691879bfd01434f6216cd21566950ab9184ec04ff43cf6d10799192321e8687d4e9ec8b11646c2d5e2ccf98fab642c3))
(br 104
(br 125
(k 8 13 0x51923183294b48da2acb558ab16e8f9962732381a8e3a9111b558c111af75b8518ab7e8fd5fc8c5fc563a9b2228e90f11240d2244552a312b94a1ebf20688bde8a13b878ab4ee07291ef11609192442ad525197f1d0a32fd570f3ce5a21655cac91c9c5b889559625fc762aa519647c5fb2e2aff1194b56e09d8aab4465119f8838aaa50e4e44e53b030f25b952fd0f2488833cd523cc91528915bcb52a48d1f11f4895b15252968c14fc9d2263f0f12748e8e48d2714d60d651d8fc0d4625b0f146529295495b1521e13743aa50611b2956c45eec3)
(br 85
(k 9 15 0x20240522af3d44d8f542d2221691968f528296c74913cd52951394055eb10af8582bd1fa0a4602a311928b1f15260c445192a5fcb54a0872cc444a946304f943c7d8611f51c6ca39294e6b68fc8c9691d9cc2d5e25cc114160a5a8928aa911b9a94396be41ce86798f35192e087a191f51a75f2224911e687216a360ce5eb0f1010f291c44aa883a475530ca42bca394a44a0a3a1630748e2228e52a9a294d0afa5c8e722641ade6892529c9645798641e3a12b4d41dea791ea50c419ecf343894bd51d4a835a9435b0c3dbd546a906bb492547e4612935a560e9196846922c324a2465af50a0c95ea44447e73254a479cb6b28723e1ae4e505eaa30809ae4e7aafd830304ac8d1b2062fe471d4d92724e54c6c60c0c2724c9f5621f44c9531d4ac8d5e444a5a069d23e474d6a92324651fac891aa63a98a5586fd21661945818819414c4fa9120cad044d052d81a171d51843d5e8ea74991038e87d87a957e11d419193eabd63151274c4c33cc8d89991c75fa3cd1b1498ec8e023d4c348c50deaf3878a930424448a1e7352cec3a9e648cc465a22a48af4461e0e699246a4aa65b1d858c31ea264793e98a8fa5c4c82c8d74f06b1665a7354a9457a3b150f64ac4ed24fa62c8c529222443c9f58606b46a94a6a827d2464e1364e92347123417ab060721)
(k 9 15 0x9b196519e6a52067e90332cf390bfc2429b8190740e52c312265821e76a911f7a8549224492b294ee3ab7818a513b81a0ea9798ad2a4a332c40d4a263212c5fef391a5c294ff85810efd455feb12b48aa42a51feaf6581fa975884b9ad52ff09790a95e64ac53bcd0b25679bf43cdfe246a97e8a5a74a98aa0d871911f1eb4b15f1b48c11b394b5eb0b51896a2c5494e51c7450e42a516229c474f6a99c94390bd5e6116a51122250ea9286a594385a8c858f6a7044b05460ea955787b1114394689549073e55a790a97a88b09d3dd2d5e8361c3c9692308552a4ca39089b3fd1d8a9412bc8092d95a943048ea032f1fe6752a6c85a8e06041a1d3a2472145532af02655f239088cbfdfa2748ea662ab111d9693147459d0b01909314762aa5658465fa25ca790bfc274c190bd46092996a1e10a6b13a931fe858f5879827b25a21d3acb90a95e6bf)))
(br 96
(k 9 16 0x4848fbf4265fa85a0eab1155889b7bbec8aafc0f788c8d1b0bf3de228abec7b855c4451cb62b0b4d891accbf3edfe21ca322a3ecab88bdd8612efd0bf96c55e68909b518af4c4c37b84394ec3878c32cc4e448a569cd2e0642c9dc0e4213998c8d037ba6d5609b8fa0649cc33fd12a31feb108596e55cc536224a39039ca6d86f77d9154ac88bec95c2c57c3c7fc0d7f251f615703579213dd8605922622ab3ec3fcb71ee81b0d6a276f77d861a06f71239da632155a6d222ac242bf559673b30e1e2472130c51a42af21e0ef3b90a9c264a59094b4edfe264529a48545662bf79c3413957bcd6a30e1e49cff186a37d844b0c7dbfd6620646e9640d2390aac10f4b8da0630c30cef4b48e42b518646d0351bed362471148455c9c2cd0aff121859e6af40d7f011233cd462c43ecbf80a1ea3262146fb43cbf94bcc2530310e40cef3b87890a64446472712f038090379aad4a28c86bcc8592979c3c859e6bf0879e6791e6875283bc3c83252f346aad5e28c47e0259a5c79afcfb7fb148d87f96f1f486060c53aa8e16799212721e6430313981a42c5207411398590b1471f0f32181cb5560898d9394b61679a8c90a727c879a1c835491144aac4ad86485e6a712e5490b519622ad3b286f390ace1e10b80c0c14a519a44b9467990bcd7ef5)
(br 124
(k 9 15 0x4548ab3426d6a7518a46d31216cd5ace46199a8698a7a8c3314f588c3c5a9118aab42ad0f4e84d8ff43c6d6a3ec859397dc3c32df65982cd0ecb0ea43a4d6b1b66c04578a71467dafc3a9fa3d50f2370131acd3a4850f2422ce1e8752887066ce662890336367d996ff30ebe1966543c056a3d4908fb349ea9d0cb7f986b556a042b4a590880aacfb938968b59c91b7e885202b590a6e62166455967da1c3f66280a8c2b62abf056a031b598c516b012b6161195aab45ac0597217f91b17f0b10b87c659a990c31f6cd41859b350d878869d43dd8666a0c4ed9a86c3d121571b08728e2290c3dea106ab3ec485562ad5e445217ac3d8a166af0a38d9f648c59c6642ff12187bd49083dd2d0b8796a445f6c356aa4859863dd56202cd7d857987230f746e1a46e02b50a5c2e4248dee13948527313d636ab19afb4d90b0a3287218daac116a5a16795792111185a1d6a55b0c4e5158fa22fb568fb2bc7fa2a909157dab418c6ba59468a9013d6424c5eeab0cd7b8f786844a1ccd0ff32c8602242ff56ad59691)
(br 128
(k 9 14 0x2468187a9e61641c8392341d5a7961c3cac929518cb40cf20f621d2ead9c881add9afb146206ad10793b2cf229c9b254939eaad9c93f48c7aca44b8ad32d4a32e467990aac49ccd9192e32c9b2ad07294f2b51215f8cd7d866c0c799561032ca757e12645a956b21a49032fd0f24e41c51596a581ad4126bf5294d14b4991855b1479afd2f210bf32d4a17f033cd2357bf4cd3c88199691aacf307b55a46af19646d66439e6ff2167d8fb48d9659b36720f37fce4798cb2ccf37f8b33cdeb210ab14af393bf4859f63ed661e527256fd4e52165b3632b12b2565414887fa8c569e5f646cfb17e7da76063d43cb0c3d55661a461e1870f18643bec819eaab1e632d03558977fac47d956818f515648e3e7aa06c387a76721367921a32d4ab10f3938b37fa1c559870f126558b117ea512697a6e3a21c47cfb4d9e587035a840d562ac875aa6c428b52fcc22145597e7d9cc7d957038e8a4bce4ea57e8b116e438cb41c646190b59c3c3fc8713659adc87b0e3e49c2cdfe5bc6d962dd2381bec7d92314952bcdfa878a5123a0ace06bf29232cc343d0346ee232cfb43d031965993649c6ebe2731f4649ca624d8ff59c6d0e46c40d27a4c75e6b566a249a8bf8ea622d47da1e32e461572357c9c7d96aff9c87dc7d1b2921572357c9c819192fde63cdf640e471d7e891936ab2fc42d1b4dad47990332c136775ad26471d0b5465e615eab2ca1ed5e2ad22cb91c9c5a8b55243c94f5ab2e4629aa50c2b38cbfe4299)
(br 88
(k 9 13 0x19ab30912961af310342c3cbce4a40c2b63af3868236a99dacc548f2f37ac3c43486b2c81a548aa06ad48848c349509591b155e166a918a797aaac859e63cc3fd0bb4a76920659e731b4bfc86abd3240c32c438f349c0d4b25206c5206f51e69192e42cf332d4b0d3cafc7990b15e52bcd7e0be9924479a9596b51f632c98bed4a46dea57887a0652bec41d062be46cb21e52acc4492140d7e1212a566f587a4e7640d0b166f52d46591585a06bf1039dbed0e14e2a531435124c52a1e486c9d5a911072cd5290bd44e9225f8a96292aaf55c4410b3ce1eaf14648d96599e6ff9c90b24ef3043d273b8585ac35e6a511b8793b0f34110a3cc35e6f514629596598971e4a58bfa3a92a579bfe4224cf319632de7272bc32d5a525e6ff8a84edf624d1d6589324ecb12f3b79a945984ed0e83658b324c45b2c52d061acb34bcede6ff083659274e53b79abdfa10f49c2c41bec4ed0610f1f07b87cedf6b31324787ea3689499f64844ed26fd41b2d9b19)
(k 9 15 0x19a30cff256cd7e8b330c4ed66f318679cbc7995a3cdeaa340857c745794b1514a21c9b126a54495e23a52cecaf4abf446d6630cb37f93b7db36821e661c64799870d12ef50c342cff8c84bc0dea07b81a4647636ab1fe9da3ab586a6c296162961e1699692d4bc0c47d564b9474ecf70f7a9411eb0f1368d8ab57c8e1a0ab156c38fcac3361642d870f246830f63d52e2766b4354af38ca5408d9d60723518af10ea31ea9709fc35fe4355e8c93b3d486abe1e7b7988d464b51e615ef3879eca1a1b2361ab48590b8790342d232170f51853d2a3b90395a1ea521e0e2a581bd556c524a53c9b8698a246ff11b1ed0f46abd5a42c85b3446c569ecf3468fd668f352cec1a55a48d1b14b3b79bfe321473dc0c8d93b79c649fa860f6f3a38a79dc3deab39089712eb315e9484bc74f585852bec7aa42b39d9ec51842e1ef559adc166f54663643cb5818f516a4ba1f3b85a4c1373b3d61614b3b13b0af46c2e1ef5599f68705995b234ad1a2334b4ae1e2344a9ee837d842d5ab510b569670f10656a2a59bed0ec31ee38a32484f723b1b868f746dea087a1e36f559883abc9082ce5b1987a9446d23a0a4a206af46eaa49caf96a443071b26ef74861a2567da46fd8cc7441cb387943232b38dbd52a24683abc2263a2261ea5236f562aae22a9)))))))
(br 102
(br 101
(k 9 15 0x8b2669390e4bad419dfa49e3a48d3325d3ebf1468dacc7f921858ff1863dbf63a0b38da42ff266fd4fabc02bde72381d254206d5aa4c9f13e27c939385941c5bbee668b042e7289284ce4f906a311e3f52141891a7c85a667ea428350abe32b10bf8192226e91bf47996691c0c9193379c1d4225a85917116f37dc543cc4ce470745bf4284b583843ad4488a125d3f237e897225f71b20e24e2a3ee2e85bde6225648c9328e4e8d828c614acc4b12564ad2aa17e99c2627dc6d2a7524e8d933838998794aa85fa9f8cae425a8dacc7bafc9ca5a90abd2a5a827e36b31ee51a943dd1b98ad5123dc25e42af11b98ad5325045abdc5f8995a92324d2f2b0978da7d722dc46d3e46c47aab2d4b8aac6df6b908dcc425e37555cad522f9097508f95a9171fc8ba8c4a542af14297918a3106af1662be9aa18c8f31662626d205732309791a2ea31460815ca5cf22dc97465172330745ccc8f94120f199985089f1ed733391abdfa48ca13ec51879a7c8ca3e4607f10f1950a2ca37dac43ce467d88cc8d075091748c555024fbcd2eb909191283a848c912a5459170ff50512875193b24c2057222d12f34bad4a5a462ca622949d7d848d169f28d7255451c5c3d93e43a2f33099a776948d1624d3b1d0c661c1d42bf16a464a5c1d422857e3cd2e12eb92928c95d9492990a8646af9380cea1528a183afc8ebec4a4fe2e52957929484ce24a9eda5494a60e4f5411425ad252993c8e060ce50ae450abc59972971552cd7212644ae52e48543190874b88758897598671fe8b25d6efb14657cfb498ff1398b98d5e0ea8b9bc44a4d2e22c931f29112e7da256e4641b4814b96683ae43690289141515724e47dd1512f943ad63701)
(br 89
(br 129
(k 8 14 0x87cb424d6f1d2769b96e2a47f43d0f2502dc875fbd58210e21c5926cbf79d25420f34da844ee1ef554833bcc3f4ca8710e5b84a99d7e12ab789c95932117213b87a24b9608879ec9330c41e7687a1c2b93733a0e525072fd3743c87a0f3b3d50ef35092130415de63794715c799fcf64985f8cb2143d1b2370743a85932905fa8642234fb2fc21d7e5260ea134828c7f4696b23085afd2343cfbb4c94a3a927dc748fa3a3ee364769248c2de771db4d051213e41d1b2316a7dc75720c12ba0e41e1e8d11aa0982bf1367a9375f8c30fe7b8387b5050f43a86521262556f3b2ae20e8111695aaa7e19c8b2bc49cfe8b252762dc674ec7ecdd37210892e44595e8d4d8570f64999d0723687a42875091b2428b4aca59301)
(br 141
(k 9 16 0x28c8099d6e464f93cd0143c7c43e327ca029321e4f921242506330f3cd5221e4f9cc79a2c29e82af5c90f3cc5ca7d820f551a244f916b913ec108724c91a9d72af80a34988f540843e42f52421c61f195482261e4fc656209f3cd13312622a4899689ec861ef56091d2468596e42d0e49c3c98bcc609629f5c9415541c51ac12c4408a724d1ab927247c87bd4934687f90e930db1fa0a244f52a215fa1f4892544393e6d5c92158c660297029e62897c94113e47527315c849939578af24d02b90f329c878f833a1d268980ad47991d41d723d4a9908aaa4a83c3e5210f0b2be5392e838a725d070fab926e839869a43a7e32252f517248e53070872ca52890b209fa6a777b4aa431980a843f4fba09fe3f4f345cff2b8933d4da8381ecce4047a9b48ca7b2145a542548d2d8c14850a9b09eac4a933869184712247a912b145a4d6e45c2bf1f2be934299c4290f7a880c5d07509cd3e2a4449266711218289202957a87da1d42731134ed261f689032d353b7ec6542202609b5ea8b538a120f3123e9ba6223e2853baaca531485414d9294c60f012625893b8084fa860e40424c49ceeaa9aa5a714685563e6d5cc648081268b014690141c949b572f51217f9fa809017a849cee3a2ae853d4abcb60f3d4b853c8413d5390e8d90c6460bd4b916a4f4815c827cfa2c9365712e9307b4f4b2a746c047ea4a1ec87948852528d808358ae539ec9f21e324041fe8729d1b1990a855ec9)
(k 9 14 0x2bc2fc4b95ec97984593635abc9f9ec16250bd696a791c041173f9187ab04579235197ea12a457b25e6ff0a164a323cdea3e4f518250952f3518c1232a913e2fcf579a848c87b50b255f1323220cf3404a12322859279a0297a58c904bbcd933d0bf64c04548a34054225d93199f8a93252527a5fa4608d9ed2d93010871ed01508539ec9ed5d931957c2c27279bed8217e4e5f6c1928a92c63224c409394fd2d7da8c4fa3a1f71f79a5d724652921c9f4742d60e4c52e173314a546f3508859e69492342e32a1246859e6b957c542327dd8c29e470130440582972c68513b8ca52404f3518871e6976088ba470132444bcd16a1a592341d191427b044c063e21c978cbec589923ccfb097a771964c4d26232fb23a29d931314f2319244bcd428b9f85052164864c86331317e45d92f3080a9d162e450c642357229d9301b1c8d5efd12146529539194f87ca5257cf453bd64624aaf0a990bd5e63e496c65212972920e252a129af553c8c4a57219caf9e9217a87a99c284b9a3abc509ea7fa5bccf624220c938cadc9c9f28085a6030725290a02a73dc8c3d672304aaa86523d642f39d892ac4928977ab04f91922be4b211265799221c7aa8c9fa5d6221c4b54614e7b57d344fd2d8e87b57d5d431924221e4a27f198f925a284e4cf199d846a468cce5257a89314e8713d90a4a286327b57c06164752524a60ce48fa5af927621c4bced6210ea311796a766750c644663e5654124ca192c05f70f)))
(br 97
(k 9 16 0x91c7c8fc3c5296b031268f80b69d53c7cf58790f14afb0d6294a3275f6bf20e9192341e3ab581a24243013d57e28c5fabd2a146fb1ee28e5abf12b25afba0a327a91f3d6030f10143d464dad51229c29e1efb4c50148be44b51f4a9f67a8f512b10b57cf491bd61e9590829e4e7ea1e5790f8f9f7411362bc2dd5e834ac8632a9057c95011f244952f58790303acc5018fa9df6c121e40606217317b894a441f69387a074114347e7a8cc855222490a744053aaf5f85ba14f51fc90a4683892a5290add83034d8fb09d112c12d93f498c17ac3c3ee3ea4848c4d0b989eaf71014e90146abd4ec90878187b7984fde67b92894c8dea3dc8910f7a92b3ce9223487a1c469eaf354c841ef23117378395510f2b26ef38194f22454aab4b4ae1f296089395e7bc4c439e70308729ce6339525798215e7b7ac3c41d0b7bcc41ac33a2c7b7b83dabcf78389189b83afc48cf6af8184e9822355e7b87ca4579821ecf37f8579ec1acee95936c18190320685b064a98c859215f1f12357c7448d4642d2357c8444a46608a548c9ba4707458f33050748d5f270af242675294d4a6464a49bc858228b252471d83c0c164ce41d3a1658210f0b5790b4ae4211220cf74b0cf2b94c3e02095bfd0b9089319c5721c64c4d237e90720e879992314a91c04a6ae61eca5a4bf448eb62534999c1e4e8b24e49d3380a8c27e4e45696116a58f74d22a7eca64610efd1291ee4701087358873dc1e6614b2122a8785abca3a6a998538a9579ee960f55399e5627ea72828710e53d35f62bc8322a8785c3e32a1)
(br 95
(k 9 13 0x2dc5c9fc324fa50abc60849ae4c1988b950bdc4a5315c81f69250bf50f3d58249c9395f475544d5267ac3df2a3119578af9084c8b764c86662e4f97b90f21e23af798ae4909ee2332187be44c5ee4ec9928642c90a187c0526465212421d65a4b4f587be490c05470b16e508993d44fa844ed0e26d6f29608919829f26c8e86792a4660a8424d432924a136c150c85921728b11d4f91d4d96427cce48d4627e0e6b25648cc1458874d88592191a6cce42d4648c91a6e0ea180c0c4565612715475721165192b2d07324dfa99a3a28e1ea18c85394649c9c49c3df21ee305faa726c879ee9316f0310f929238e9173de6243e32a164891a8422e5e9da4c5262ea324e99a3a292a38bbf4215270f1264396f0380bec57851cfc3d9e443cf6af508933f47ea8e6207f28d431509b206a35c8a4a2efd40d0f21e7750ca413651a65ea28c1f532f50fe1ecd34950c85821298192d49529878c121e7b25e42a10a196a4a20624b0f3da86521253da8642af6485c93f50c744a427e7b4b95e519a542142af64c844ad0b23a9b2c8b927ca32949d242c135883c7421d832150c0e02f3)
(k 9 12 0x2e4f94045889780c64809ea484f94052a1f494c7d730f10f3e48fc0512b515e7b844be56a2bc7a8f53e4ce4855f57c6d9215258a0c44ad47ca327a9213e52a5cc3d47131ee46cf7649214043690eb18788343c879214c676c94a90125cc92030f5c85ccb447d521b483589015cc64909f28ca02485014a9730f518b93e41272d98a02b52024057246d2158c649892e5783e6aa4c5212c9cc938db25370b2024a5724056a28290a028b126b925247e0290899c060e4048fca43ec85829b64c0c4662a1f28ca02a3192809f2938d8c13e458c646092651c061e09e45a62c97b93346c2151245672c123681b24193198dbe4608b24587c98c938d91d81c053623f0f028d232d87be4496828c9f23de62c90a6a8c33a4e361129328e1e159a691db4a2607014a896c6cf707ca333396a2c464fa13132a331b438630c66544895182752465aa340c87a3621f1914640d1b45c05128a88b1471b122f79891b43df221c3c922634ba4d72fb)))))
(br 96
(br 97
(br 123
(k 8 13 0x9b04cd52870d63dabe8e1ac9b4f9313e4a393e6b26c4dca646a12222266248c226634b35a1628c4551135a7d720c6912628691540d729f4dad452c2d97228d43470ee2449f5093703a084893f039b91128c244819ea755c8a341d43471ea5cce646ab22214b88a0729222b92062de22d125244451ca4eea1a38a0943492928691f113498acc447d3755c453e52488a068925f0d22a2262286a9c2ae22b90b728e2a1465bca622d19cbec8890b0898faac88bee4a869397a855c7cf55c8af29c2bca7a59ec57892c44f543c2c23ea394beda210e55cd4297592a64b111ea087a5b44f53d9567dd047a9562b2d185c8420da253c20e96282a2a975789b44f6558d17dca5430f091869ea10af92830d4c41571340cef2121e44d0f122359312dc36960b71340c86c1d561230d7dca542c9)
(br 135
(k 9 15 0x3d42dd06d11a228e672dc577aa84689ea244853d5561f59234479bd52b50a9c8a8a727886a84a7648f50a941b44689697aa84344f550992a79089eae455b441573568aaa1961aa10a190bd5f229c46ae453b44959a283a843d80af4f344f6a1578672bd1e3ecab3f855696a153906531308b548889ea7f558819eb01297114f81ea8357cf345aa47d87aa2ca596cfb3a9e69f079a7c8f2ba0eab6887abe441d5e5bca43d8f32bd162bc671a2b741d2c0fb690eb596885595deb21509e45094e2248323e54ae4448f36892548511505ea3d506a129cb608d20da25caa4a7252999555654f81881d665614ed1222f50ae4193c5999c29e9e7a9a2afa5a84f62227a952b9107a387a9a295d666620f474cd3a1e75941c89ab2d1242f52ba85160d12d95e2434b7ac4c5c8a7ca54247ca1689217abcc2cede0b9b59ecf323e3e23c9e9127aa0eb3a3c0d56224539533d090a84f215e8368d3c539524e488a7325a5bd429e4a809ea23ca72a57207988c95011f288bd54210346aac9d29c96aa490a5aa168d6616870fb3396e4390b3ed1e52d0b02dd2d0b439e6790daab24e5bbed121114b5f66707944adc8f9ea0b689a585ad4b8fc0d560f59ca7b1f27b2d85a1d721f66714789a861a3474591350d5627489a58d10f74b1ea8b998a7ab2d185a1c99844a1b29a59f685add4210e448892a4f74b1530b11250bed4ea3)
(br 129
(k 9 14 0x1d5291e61649e27c54912875982ba440eb1f468a3449dc2c94141cea0fb21799292cf4148a1c217594886b225468f6892741ca31468f0f289889d1d1f519dc2d835a44759696920e91226184758fa8e82875caac0594dce4898688fd649b90eb38088b15d2741c406be3a91355a3c4acc63a893c0511559dca4a1a2462249e02875cad44d85c99d3e51d2728f134782ba3e79129a3c4d6e49c86a0219c44add7225293c0494a45a34751bec3383ec84929acee2acb54392544d0d0a4a6e573ec856e27c448c226d1a8759b247e8ea798913cd254544350e0d696c9497a670d89b268210e99a5f250f39794652d0f358083b8ae44d3eab1274ae8221a914566e27caaa465a87888559f6a311e1cc893c879c7ca3bed462aa913cc48cdcc943d649592d3ed2221c43a245bc359313949270c943d3c949013ce924ac5ba6ca79dd927d0772526735a949481d6832564a444d92f3b8b79594f2934716f2b96895c94959e6d1a08670aea39dc25f49494959e6d1bba1ca4a4a95ade963cc9b0b3338f679d2c798cf2b9bd649590e3ce960d76903a9e65b59a387526ef3a0bd642a1)
(k 8 13 0x41c21d56b9222d12260b230cac83bcd0ea110d09b43ae56a3cc96a97574dc9bc1c96a0e4a5219ba1d4333089a09f609f35916b50fefb2ad723eda24ad2310e53d2c43a42ab3ec41c7cb453e2b307959e68b50c9c3cc42d0e79ae56a22296a1cd1558d111f5c89168adca709f06944bce93277d95f4cc9489e21d163ad1ca594ef350a8c8683dc8cf32469bc2c652270750891c4c90c2c7ca8e48d2c508fa226f948aada2af1f60a38fd2c64c9e021172922649ca391aac96927202a38f83b90f4b88ad45396e93bed7222688877518799de4e2452357aac3b96e28e4efb688fb0ab1ad0f4b24655c848a887999494464e8387721c572932714b57d3e52d0f3389a2c919110b61dd0749d164b52755d24a3b4626af129226f948853d24908a949e93137992380a8d42fd))))
(br 89
(br 129
(k 8 11 0x90bcc14321a39ec1961a809254a45fc85428715619caf4f83ee8e87890a6d927d5b894d549096b4727aac94b4ee530f21a9290f9487d4950d90b250f13064c367205092e5fd25e610b4b9134dc344dc95927d90bfc4f89f3cd2e2024f5e64fa5cd62dd4627c7ea847eaac194758a89eaaa7588a02b52168fa530f4392927c1ec8b5b90f0f89ae42272d0fb25b484b9ac6d14b8fa1691a8c42d0f0f9c851c8c42e4b0f80852c9695de64fa5ca0dac8790fa3c4e42f5)
(k 9 16 0xfb3cc7987d88750d1c29ca5a1d42f351c4c9c8a15193e25c98942a379bfc3cd0e3cd2e42c4fc8c51cb73a8894fbec50bcd46b910d3fe4617ef92972112e4356b398589092989c34a5a46b979abc262f37f8fb2470123ef35c87d2e44393e79a8e2619280c8c2a62e89a2af357bf45a9f612f0b579fe2aa28e5a977a87f44c7d9319690a48542ff1134855950abc26d075091f2bd0d9c83fa849aabc97cb5f210eaf1fc4690e7311a409129788ae44b92120e89aac7fa5e5af54f8b741c7b16b572ae9712e1cc9da8aaba5d1a13244a5ca721d6a50ae4508875aabc9ca42ff242485424f5214bbd60221c8b8a1438909475f4ba6c132a1112979893948602ff0874b8fb0225325b97a7a978f89750ae42e5015a9215093d4babc908a721d564049ec847fcb52ef57985721c3990ab710dafa5c42a5b0714e2156f132028984b88525d433140642ff1324395944c90c95424e53d10f2144e1a10ea2cf602af09758a5e41e7a44df225e29c87a5cc41d485aecf60214e5bcbc7fa1e72f564c6c48529285e68386490a50bcc42aad4e0a794a1433a851f5b92d1533b21a8507f5fa0ea14387b0f64f90f1b3cc0973e8b2879e8975fc2c5492e10aa125d7e4452943501152c543cec4a5e64f894bcd3b43c4d5e1fa9493741eb23f5299ecec4555e8f8af29ea194bcc4f5f25662280c2c5aa7a4b47dca485c469ea326a8f854a34ab0ce3fa0ea194c4d722972515e43cb448c52d0e21e271b9a90b12e85afc8796be410e6192a6b0124a3e4a991c441329785897798f30a35651f0b43ce421e7618e2e19c9ca9c45956518af8da5e461694f50a47d3d4ba6425cbf392a5e6274a126421ca74ca1455942a989c85eb0f))
(br 95
(br 129
(k 8 15 0x90a52a5202a0a5a4ec4b9ae42f50f50d6b92ce8385ca0f01324d73b43890bd4b94f8b93d56e0f564d040a1a49f593217f8b93fc80bd6168b035ae53e0b945cccf55b9fe1217a9fe6b798ff85a8c4ed0e1656e48513242ff0339ad0e5bae6563fcf50875cc453e4950d0b789ca410e6924a7d5092f2de1b21648439334856f3b24a90bd6021eb214a4484d61fe7acce1a5f04ac57a4c85fe7aa84868abc365224648e7a25e1b670d73790cede69b125485ea938948b65ca033b20f1325a43c6d928799e4aba6642f52b857c1c43ae492a42f513e80c9cd61e6871167aade162432b0909f61a7ab25eeab)
(k 9 16 0x1114fae64e49d5efd146284b98a85ca7c5988895d160ef707f9d9072147cd15275783b916af4457214e3ba2c4f0993fc9c4c992857ac3c13ea12be2a2dc4c50a50cac1e542434a142a7dee1153dc918a1a59d4f7471115c9ea9f10d57921509ea3d53e485295bc3d464ad471fca32bc192a12228a8c9939f4b9458508b988d1d463255efd24e8a8f5435920fb5705ba3ab251ca74cbd6420a12be9642c3652043d2cfe2e47d45946a12bc90a4ef57cc3c419724d894c3cc920d5e20d0f3f8509152248792164a14fa7b2d90f51bdd57131164b5462e4d120ca3579339591328c52827c4498a15365786d2629b7aa0c529724dcac4855ec97b8af2e49290af512d5c8508f24cc952d7aa8e1f0b0b945888902b9519271164ba66b9959270a19885ca2e933317288a8d3e49c27d4798c544c4a3ccc64c9e9296c4c0a38bae513a5c45fa04da862b2b04da86629f32414b5ccc53f117b8ab2944cd134592d51ae61efb1217f929404ab5783e8670fa5c9dd434b2be2609798a145c84da5c52dfe5c9334da8e62a10f64d8b23fd298694b5cabe2a2e496bd41421ed0b136883dd5c294f73b8687926a9ea645593d5a4f6850b656cf6977ac84508ab28c55946a13e8a10d1434f73b5294b4ecc522686a855e2ac5089e8a92e7b5cca61ef3))
(br 125
(k 8 11 0x20c2c489a2e2b331334b8556bf1189c6c5893b5c8549a32922e270f1728985491168a950612e8acc44c53986ccca3c4d36f71627b87921af75c88887734652911929b1110db2932536670326d329a3a668b89c0c348f71231b11f48c55364b51f12225aa0c7d125f20248a6c9494b26e2246d0f96d3d724b5314cd1b152f728f152aa1065349d3dca68f0325a7c84f51250d2c549a31f94c3e264049cc55fea3)
(k 9 15 0x46cf72668dcdc4c6661314f6c6738dcb4998732c9313d62ec915e7b9151ee8314286d2d6a04f21aaf8dd2d93132023fd1344913508a59ea830b94f9231b0b93a92241c2e5a2848fa7a4452da7ae4908659ca5a4b542f504469f394f51f4b572495392732d7ac2c8a9152a64247d217c9151e4434a9344f6a194c4e1ea312e579467b896ae4f515e7aa0c4952d7aa8e1e2bc5c9ea57cf422dea57c84578915c9ea32662f71ea2e4f53a89b2967bae4f548a02136af01b54f317bbd592730d15792d5c92d7aa8e36454a5abca594b8aa8c5789e95842942af64c6c244afa5850d2d92f7125a58b954a2a7c8f528c5093c62a15150f550aa6421a262abc27a8457843a8d531f21a8594c3e26ab0b9224d187821b2987a844a61ed1a5a36859397f89cc7d0b284508a120e9685c3dea0f2529ea2527d89c3c294f50529e6531387b1407994c4e1eb9459254a4793dc1f4ef211ee3cb1447841c854248b4443652908c53c92b7ba9442c9490d0e7bae409f1106d489928790f3261b29192868756898b21a385c9126d17277122d1242949a2af8f941325ef1325a08fa1e8968cb6828088fb44113418fa8cf79c8a9284c590bd5562e294a9244cf56889d3d6424a4871e44ec866ea11394adee16642485ea089a0a4626ab1211ff3986a02b524a4949cc3450a1b217f92124325252246430d89889a72917ab253703)))))
(br 123
(br 97
(br 84
(k 9 15 0x139117210b9344445eaad45ca4485113d52a48511568999e47aa22a0a534b6892344c485117ad0cc515a4aa3483a96834591113d909647ca4253506c585c3c4461a247212164dc455a4b421a8b1ae969ba1f115cad4968698a92545682505374b50f88822ca1c2e1e9bc5445937239093721b4149485cb5f245426713878899eb472b289c3e967b083a352256a3a52cab95da3a971387a2c99a6e4569691a6e52a1094d2e267c891cb60e2b489b4494bd486be516243475052324244d0da0a1c3d65a8690f48e434d24689ad644d0d3d697293d87ca472185b24314ad9c91347d232721d487a0c55a24b43696b5dcf73f10f50d4792c562228c64c34286b31110e444a1346b30f1065c90f68a95231115c9115694240d2d29296a0c48a85a31594bec88871928819ed0786923247217a857a4490c748890b44e432528288a430d1398892390bd52a24421e06434ef410fe41d0f439153e451c8d074fc457212341d934127a9c86d3ee5b111f252a4648cf721628a321e1dd92246778e9237a9ec8a93f51cadd054996c1d42ab)
(k 9 15 0x1257da870f2b49492d435129115a488ad5f8c58790b244ad43d42f9056a86465f9393f456c55f645539143292533322b0b11594bee1ed11a288891c4436ca4f911f87886a24869b5f7390ab345122c2fb4c4da7ccb522098ce622fb1f22ae23231f70f7e923226858a191afc476262626d9694947ca191aac85c3c8e9224f89118ca4a7da24754940848e72671d488a7c81a2265a44dafb8aae44884de3a85a493721c838d67aa92ab3c879214612449ba46ad43e522b456afc4a95a910839d49f43c8aab4f21ec7527d0f428a58ad8ac9522a17c89ca2b4b42c4555a3e52a791f252afc3dab215a454ea79a4889c94fd2469bc548792548cb5f228c8525a52ccb1ee2a9194a85a22b441dea90883a15faa11965090762907216899398fbe5a29164abc2fcf221eb74489122a7dab50f4388396421cb28955883906952467d9644dc8abed232cab50f94844498cb51256aac51c899292156a62bf04dafe8e2471556a1ea17c81accb1ee8e4847ca531548d5aa115e45596284ea22d3ebf22227e929c8a328539142ad94bec4d5f294844e52a1272286534b3d9113d4a14587ca1e164e453d47297dc3da24a4fd48452642ad1124b5215f8ab85a0f3127243ca5a631342df222ccb42c87a067b9091f0d62b5167d8fb15f4b3dc4d0f41e52d164a742dd125247910f31902894389111232d230d21a48d3e0d6859964d9d489a1665a1e8e87a8493a229a9238aa42ad7c890ab59224e48e2a2865af913e26e7dab4839f29143d0e43cad244569dc569228720e1ae469f55c44649114f8f94891d1234b27883a7cc920e919389120e9f474c209143956146a132ceb471f644cea1fd571d8acc572b5))
(br 101
(k 8 14 0x24e122b98daac2951d5f9390b67aa171d09321d2e12e951b556915ccb445443ce562688fd00ce6da7ce51d8b86da3c5453d2e14143b462a224d198a4572fb23a5f95a3d5311314da8488a62bf3ed6221629526bf688ab0735bc75929d0915c8916887c9454762b0b22a495f240ca4a0e0e245a28ecb54225b0b5f883a2a5922a4564224b159cac44e51d8a881c1d1548ae426f6348be55609dc861a2de06272909a3338b92185a5c122f5344c5292a196c1c246727e848b465a4f642f964abc296624761a0a5868f22bd1da4a848e922898891d2b50d4c5922b4a0c34508a5cad4a09b31926a12da8948cc5f2434868914ae2af924e81a2a21cab24d223e5454555a122ab22a938ec4442c87999172acc64544ba2b1d51896cac7eaba8ac74c949cc572b5)
(br 95
(k 8 13 0x50c7464c0c192d13d8d18a8499ee430b22620652646798ea1e454919233dc85623f45087988c5572285f2264a164aac579ea246559e63a56a1e2bd0b0c2285fa15aaf0fa4da862b137c88aa5b0b0429f4429f6a589a7c242991f729899eb0f688d14444c5568185b95747223177d8689113cd26464b53185c544448ecc6264c44749f3cc45f6fd5ca8c3d516217694d86d5583ebd4ad12649536559e444d261f4af55818cf290c7536a1888a1131528a157c2c444fa52e6224c8795eab14b95a6d43137c9214c4af6487d2470314649c2c518a352bec15e1642e569b68a7419d3642e1a0fb26c898ec3412331c749f4da8622216a32bc86895c4d429b7c84fc4503083cc5118591140d3e9b22e858fb4fa8c446764b48ec453185a4d72b5)
(k 9 15 0x13150c745ca724c63b2d0a18e88953c25e233d34572153214e5eb0f13a297113e56a284152a18ecb48a8d11a24a942a99093d485f2112a92e4a122ad194c3d47132626483d542a90509229b98be42a546136914bae451922d11a290a623ab265a48492a87113e43e58a50896c45727a89cbd5a2a387c2c445723d53b4ada22443d4d185a8c889a29b508a10a4a6d43115a8972be5f2267a8d157a0c899ea5c91d113133d5068b64c0c5792a44d0325a2072d83abcb247452c4c40e5af514a8981ee8296a948f8b296a463a7ac4489a3a7aa85521233112d246630b0a1a595a43454cf61f137c91d23b2d43c4a52d83a2a7ca444762a4562623e9181a1e22c6d22681a5481a465aa3048c0c48c4cf94465a4352b11d519ac9fa0e95c0c95a3a4750f244a18aa5b13a0aa5722bcf54c4869ea989cc9e9214e61a98a4c96a6290c2c868f59484367291173418e92b90c0c549724c5222a5160a196c1cf957c4d92ab0226629ca8c22662b50594d844cc50d12f4c537495a897c749551a844893b2ae3a4754aa98885acc59229494a44969317e9298ac4c41896a940a3da60696a0ca194c5626a96884b62294861988894c672fd14f4b8a7a5e629121aa48889232913e3a923313687d43c3ca7c49a45a31522228c934b8459472908951d054a1a32d4e44594f51927298aaa572fb))))
(br 126
(br 87
(br 101
(k 9 14 0x31449d1b41c9083164e4bc84f22ad472380a4411749e73230b2bf80847c9c9388342a5632b1123486020bf93c448089d9e7278ec8692093c8d7f019489b41cbf7c899c743cdfe2948525e763ce4f218ca84509622cd0388883a44f9117599f311969110ab3e5228886b80cf44f956a327250ac6464ccf31033d1e6950a14a9026b142b18c8b13cc2848d91c057eb92462c66612ab71225ca06870911e4954fc8d2e23f591f425d07aca5427d2ab91728c9232469f20cf2b104bc8e7248d727ca45560ab8ea543a8872ca749989512aab91ac57e4452117f494645190a48be542d1236939a24885ca0493a363591b48cf30111f46d233eb447ca0e919e899a47011234eb444ce2e25e4e11942d8e46a15f893c64628ab688a0c9e0222ed19c9398cc8c4d53d91a828cc1d6240c62be450acc9e87730d0a8187d314a193c8c3cd2393868c6c5098b1dafa5e42c9)
(k 9 13 0x13d27a7318a5c91f688914da4c5a95687a32a307c9a264a3333418d13e61e23f3f43c3463a489931b55c4c2c4c9808b13258a1170f22280aac58b25722264dd3b90aac58a262774990a6d424eca1089ced170f10f2465a44e3a286428faac4b6262769790b25a3030f9508889e5a25c99243e3a0ea809927793893099a39ec3fd1750a6c588a13a9238e8d18792764aae26192ff26e93a4640491b460eab8184ce32b14043b8852c91d44e4248c4bccc8aa46594d91355a85e6bf1321029754880c8c8cbcd420fa2a6268104eeca3cc928d3ec8440a42c523a4f490a7a879dc048e9233cd7e0d68510ea989a859224612f3d79a271904fa056a46d2e4ee1e27e47110879d9e628e4701232548875181ad531989a8572b30c95f8a741d33143279184093ac92a4275930109164b144188343d236497ed1135899338c87ca3313879335f893c4c93889b249391d99c650abf10194c8eb6a13d8879233ce3262aa462b2489923193133b8359dc875f8a3c4c9fc8c43ccc48cf31e7132bc9e32202bf44e0ea1232649075f907878bf43e061478ca8450afc2850f0f15293b26261dc509921a5534d91b45164448fc642c2958892390b14c91f280a444190349d233e891c7d2a075459dc8312341e3a955491345493c8cf90d70748b444664e49c90c7d07818909dc80a332717f07918a4b440ea7b68a0ea915281a4e49e9290b2443e6a91a4ef927e3ce4f1989a8556c3))
(br 81
(br 91
(k 8 12 0x16a8cc7d0f0b52fd1624d1f55868cb519131315a250afe664645ccb4509f28885c98663550a19085ac466347a59193e61f13186989498c89122ac34c63e4e52d8b92d4c6264e453d7253d87294b61e46443a9a8cc4cafa531d2be4bd0ea692d94ae666fb152589a24b498bed721426289712e9b98cb4888d12e662fb48850ca48f929a7c45138788921e2851f3092eb98092925f112624c5a32d8ec6c809156891b4549789396c4480a1f295c9fe345010939fd263a293472829fc751128f21898914848e84aca61f011394068a898ab8eb463f03)
(k 9 13 0x88a02fb1fe97087c44ca799118b8655384fc44808818890181a1ca75a88d9e73140427e37112367f9111ff2d9190f7996c4f90f034b90143c8ca5298bcd42b909344626127a4a96021271329249e064dc05320f3a4c6487be44762e9b0969ede6ff5084f8f333d1c7cc5c91a2e79a6da21dc88896a7e6243d431321e24d11808934453efb0ab27e224bd2380c0ca4a064fc791dc9550bcd72bf23e1dc9791a361dc55a5c94a67178e850602a5156919387d8a6c9d7e9f12d438878d88aa7c9193aac8a93e40cee12298a3aab4b84553e48aae4f230bf99a3696a9e8e8ab27c8793c5d720a158c648da32b922e8dbe5fecb18a5c84fae44ea863211e513e5a2254f92e4428f280a857e2a479b442f8815a97e4b51187ae412394a2d7ea118a11eb53ecbf5c8f36881ed16bf50c9cce1568cc8c3e4f31f143130b94054a34455ae490a8647031725091f6288ca84d1a6895344c5226a190cfc156c5548ab20248a2d72688bf2adf22032129a52519909ecf950c9cee31454b44454f29488a9a6323cd0f10f3ce33155493316a48c4d0f7ca844c4a18a913968f3253338c92725b3112733c54798a148cfdf61ec68c54f987ae50e2a45cafc5488124572fb2967c8878a98ecfc9d3da854ec3))
(br 90
(k 9 14 0x32c2dcb389c445f966659132fc8db2df331112324b14d858bed7e23a46dfec95988910ec909b29516b165865966c92a5871904bc65317d94948606232f31278cbec52acc989fe8b11999a069b5f840d27a4c4446e62485fef910e3fe36243314752e12679a94998a579a1e4f196584c50f112922932741c43c4d1687be4438f35288710f331e7274585b90ef9294fb22e1f1961a8444931116a5112977d921079225371d819661e659893d25f6a526641e069b5f85f962649122368998a6c4c4979c8792c48744a444387352e368192e1f6872fc479266725c7990e8b93a959620ecb20693907294f249e32a120e59b25870123681879cfc24c88a026b4b8409754f1b2221ae03039783fc1c8da1e671314463687a9e26284f30c9405f679cfc4051112650c66770f22303142286329893180a231b4390349c23c77818ce3f92745cbc83855a2cee3e449d4b45cc51133c4c27aa541e020ee2baae22791073e64e2231320f3320f274588ac460614d50c64f94051187a1d8626cab123478f324eab1568b9e69735cf42847f223033c879c9c8ca2f33339030c33ce2a8bccc4bc9d1613b98a44c914b25e77018da1d963cc49c97979e6fb10181a6c4989f0cea143b0c509034d9264bb2c44cc3508c332df2126fb06b50b0ccb9889321c3ca7e2244493246cb20ec323b0380a2d7eb9)
(k 9 13 0x285194748ea6c81a36ff294879928e9fe3ccab2230f52b14889422aca18e89489544e32a115645d3b43c461e28445a3612e9550c65e6b922211387a3ab38c9033ec7da1f133fc3ecb352c652a206ff10f598932ce0713508fb12b033fc818fb45c4da22850f08f87a2c43d42b30b38d91d0f23986d48ca44a8da3cc46061228b89aac4549749867598359131134516fb5cadc68972344c56483bb4435ae4c5558d17d891a332122a8cd2d4232468aac68becfe44d070f3898779391349e0eab0ab6883baae22226939dd0750c8c23b49256c534626c908710f1323b23509662e49510e799728ea864e2e491906d11272e50ea199c6516252445562228719cb77dae4485560ef2164b144751f4ad0748e5209fa4a1e2252642a110748d4248489cfd0748d9213f3d91f79a1c9fa467706ba0c1d5607b8fa228748d157db460625288ae4a58f989b14a09f24a97220cc588cf41ed4e47d115c821ca77dc452a22d4b266a6a5a476831350c642dd061065094f41898b729d2a4b481ce481a5b412568fa2b1143b461ec3))))
(br 129
(br 90
(k 9 14 0x157410aba0ae430e7e32e462368759861cbc5bc4ed213f4396e8910eb32c6730d0e22c85793648c8ca489b2ca95962957e5484d8ee4bb2c2650eb36489730cb32461fe9721d66c956813657a5ca5ac8a3236b754c3432cb74d91d3cd5e48cb361841add4b4950c845f99659986112bf32ca98688aa0ec3568a90619965ba95073c8c354d5497a465a63a294a907159d66430d0ad4993e4ad0e659132771d5b88727c90add5e4aca293e8761d254213b42e7e8a93b83a4c20e8b8792f41e568709b3c9169f045c1d0b4383694b3bc8d0755b2c14b919dc5741d562446d256a4c5496c1d0ec321e41c573a94741cab4f94b4b4a59373914796a369f43d0eb35cc444b8b121d123243252f2312eb32d22fcf30711241c8965a463a13b2c942790a38ea2428d124c83caae4ecb08ea42a2a84f22574924e2de3b694487927532bf528cb2cc246cb588f35f96432c79afd4a91888a468eda60e79121329224fc90c8e3a9908ec8d9659b255e06b4bbcc5192741cf2ab10b8d94a83a1c4b8fe25c8ea473d3594647c8dd050eb31e62771db4893216a33ce7e143458389f12e2b8d6f391afd7223a2accb3ecbf93a436926e43acc2bcee49c7723c22d72a355c8c8e895afd2fa2c1d8701)
(br 84
(br 97
(k 9 14 0x871364396efb16652cfb4386b48a342b9461eca31c4ee27e839e651d0483a450eab20e918955b9072c2879e695c550ea108fc3ca1146aba0883947418e843a46a110743aac9fbee5229b1f47423e872fc3cfb11a55c8e721f621d295099c25443a267283c3c28d0755851aacb0bec529432f41e529106b0d68708baca9677558872b28e9ec35c1d42f396889946ab28e4e52914741438895bbec518694383ed0e914768210f51d0f1394a862ad12aa1dcb77d891d550d1ac3b96efb2cd1a4b451adc3dabd4241c83d54a5a16b305c9667e3462a1367936bec7d96683887c1e5a4dd2f14687d3c4961f598aa850e0d63c95e3b90f2450e7b10ea315e43c9143896d1d3f0755c441ec8e47d5a62891ab4952cd1a246f5434950d621d363cceed11464b4f6c50f33d50eb355879cb4a7c3c6894f4ae1e19c915166f150ee13675144ce3d9472310f4594f3d4ce2b56e26e7b57acd432123a2267b96815a50abcf659c9410789c95424a9230d70768cb68213683a8483b141ed42f520e91b4456859a1d4268d16520d63bb1443ab44fd229504a97c779fa46d19c8950af34a84c5344284ce434f7230ce4d845adc8756ace42c9)
(k 9 16 0x25d5f111563fd2f2111a43cf310f3cd0e49a5c4a90f5150e1fe26aba08af24cab3cc79a1e8750843a844b4feab12e55ce48392e41c9755c741ee5a5190727b2d43c3e22b925a254ab8e8a2a6c21d42af087a2bd65226c43ab4f59c88718aaf07b578b4bfd0ead01a974ada4a4a25e1a9b90b248e88fa8d2223ea5a5c22e2679878ad224a324ca0acdf62569da3a28caf89d044f50d9f84acb60e8aa45560a37acfc43d57072cc95c554220e91272f504a6274547682ad25a41e3a2bc3a94549bd652a11fe16cb17aacd9215eb78ab8fd047d8aba0c74226c93ed0f4385288744bed0f51ca42bc47d92f59490f3263b391723c8ab4a47d939505571d03da4556498f52bca541ced2a21f3b23e85a1ef5438879f68b2ac3ecaf3692293899130a6ce63e85bd49fc75472d041c4e1e47ca31e51d28e5063f13558ff14655c4d4247405145d1e53137dc55a222495106d10a110695968ab162832b4a1a2abc96883a8451d553aaaca5c3cfb126559f6791554fe5aa3a2ae44aaaa4f61e4edf616196a5485a8d571d02ce8e677d8519229396c4e2225ca512e25d92ad14a107152968624c898eeab8fb447f95e4b8ab8aa843fd5a28e296770f7aace42b7))
(br 144
(k 8 14 0x10f25c4a4a79e5972324e46835d7d2e53435c8d7e9911662936454b3c8d9622b4319ccb09b4bbcd7eb10ab19ca3286f35f893a6e5992f695343fe6f1526e274799e693236586924e28c919eccba38cb9bca4918f3528ad3d4f67961856c3c970f665956a5137155ba8412232cb24caac878cb48a848595665afd4a30c8328e9b96eab21e28ecb9ba84bf8a8998c52866e3fe3eb74b82acd63db0c273373e94712e6b0fa2acb257b382bd1d3750b2e46d114b7fa4e51c99bfc5089d20ceca3a87455b8344fa9d285864dd4953c4ed27a4933869273fe3f4d4b853d4565d8432c7ba7c043d9e657c688d13e89d56d9c3cb146893aa165d243d8cb3691b585230d918c50ca80a643e98a80a1566c9)
(k 9 14 0x26e2fc7991d2491a1f2950c441ed425fc0440483a47113c861a8450883d54b2bf94b448e87b48c91b465223e9f9ee02c90b98e8294b24942cc1eb2a11378393d91ae62243c20ecb559073461f590874ba0eb980883ae451a26d118a1b5075c9a30f0ab1564bb467b239492518a65a264d9ea44da32964a445893f5c89fa45a218662c0480ac43d67eb9055a448e9e43cb0e7ed12ce1e0c348c04b11479eace49d561ad2eb90a309765a4556d19187a98a5ca44d11725991f68a1c6289b3164a869a2b164ce47a92a1ed4212a65a5ca3c1c7ac8d2216665937412443d6823d522b911348b14a493f16e83c4c89ca5ea4e883c4d22a164861a4441e8e878aac1d6148ca4294975f8c332c6b1fe0e1eca50ff07929e491a0e5852341d22b9889392170f085afd137ab245598621f295f9132fc7b64a74859561473b8aeab918cb2dd2e21c932ac2ae46a3d2455927418391d18a8343c5cb24f6790f64951f1ed569191f4b93b21c3c92341d72ab1eac9a08a5196970ab9ec8c32eb289c1e529168cb405f96e52d86799283f94679a4a86221b46123a879e63ca8489a4417e91a6f4543cf24dd23115c889a2c47b0c4e529a5a168316e58a5c4393214648d5a28e3a79a4889adc89b0e52a10b90b99c9e68a2dd4647562504a3ca626ab10b87afda315))))
(k 8 13 0x58946fb121466167d94b1d2bc90a32465217cc4c15e20288a5d155ca4e16126126a185c65e629a3ce5aa10a350be5011728ec45f6bf1324654213b49c65016490b25a7ca0288bed4a20299216a110b909134861a44c89c863280b255e45c52e22fb232f32224469e0db11acc2c4b5417c94b4f62247c9ec6e028ccec8d888a7df6798809bc80896d66228785a8c15ef9a092d8cc4d72b3064c84f920e7c95711568f9868ad2228912159b2443946889264451622d66a98c8f925b19043c4c8fcad274120e2b8fb28a1b6b30b43c45724844442fe172daaa1af90ab94b4bb88a5a6a8242c8bac8f317f2b0a3a3bec2a6b30b9692b2b30b90c65421e420e795590f110fb22d0e93045c9df2919274ae8a42d2390a8408750be4b385abe02c3)))))))
(br 101
(br 123
(br 124
(br 100
(k 7 11 0xad30c1fe6d4a9314348695f2626f89b4522bb22a84843bfd2d18a848c57fc0c7f8c517f2d2075f619154b572638f91f3fc21d8af118611631b145098afd43d7c8a836a54a1909e2bf89a8c16ef189889cc55a44ca0c7c46a17315c85ca12812829a9729186ad4968ad16e4f5fab91fa78a12c526a22f334edfad18f9150a19ec8462883a1542245a33589885b4448ad426a9168c5448c261aaf)
(k 9 15 0x23f3d177312568fae44c576d1079125969847522aad08b40c63a293542e2a3fd477e92596a455ea109bc0d1557a1a424cd3f63e19b3123e0a0b161252c7d8e8927a2bcc79293d26e1a919c8849e481a455a05bd05731f95aac41a168991722b0b44d4663913669453f4ab9fa40a544254b4b513311261b56e4c556b99583cc255a43492a1b172b4cd24a86a6296a644c5fa4b532d11317f92624a95bfe823fd1728624ca398c2e5ab95dafc424afbf63e29713a38fd42466cb48fa2644dff4b959112274712d1fe89d2e632b50898c7c858bf619154a53189d1c42e6221c4797f3189aec47ca1a5a5a4248da092d25e7fd2e632b5c89725284a4303454444a189a3e47d1398d2d5a12309122568bf3fe575115b5d05c9ff5148c542e4ea4544dd8d2225d519582132f3fd06910ff46ae577410c74d861a6c2de2661a4483a38af4242465331262ff12240b0c4c66b13568bf3fd761370947c2e536bf26a2e6a2ff95d2e1ab51fe2bc29e9181b0c9ba5615b438a8ad2e6af18abb8dbfe4a1425698a8aabc81b342de624ec63d0cb75684ed46892b58b09095344b79ca5654cb528c28e76c756bfe3e257330da5d8b74896a63d8c5698b0911f9e8ab16348adcbb98b344d4c5439538d8ab18a50ade064b616af1251a2af488b556b0e0e21662abc42d5e5ba4442ca15acac1e49151cde42d7e10e95d2411a4dbfc559fe7f2fcee26cb745cc56a42c7b21c90cdc90cf45bca55ead1254a5316887fa349b2430b296b74a9290de5fd0c10e6f7f97f315688710e8162aee26f1))
(br 104
(k 9 15 0xb911f48abc2be0e45dea2e662bb1e621c97569861fb070fe4588b56861ca52315578a330cb720eaf96a8486a2a83a163d54b8b8c71869d3a858bfc90a2aa510b45d3641d1545d0b529217fa765620e9309b589272bc9b4c89924d73151315cbf4485ea4d9721e4b97fd04263174d83cac55e4c485abc4c616f54c836c5c7e8f24c4db0b5ccb57609b98ac4b912152b1c3f6629083e93652c4e529d79afc42d72638c34e8b730c8b91733ae67210e4bae444add2228a3d92f2927413c8b3f98f1556849a5c5f17e8ac4c588974890b4ebd422e974885f86d47c2e2a12f177eae576fb13141c5cc544c6429558846c84fd2be3d50d369138a92e83a454e08f7acb489bf44861a970773d4c34290d0979f66d5dc5d0b48cc48988b18c9d8fb8ba166d5c85f98d871551815b1f438935fc4c42e6221e2aff09706342e628aa8d7e2264d51f8aa0e6353b0d3a2425b8917ec4c7e8b716f2186a5c8191740e724ed2d28693d2e92246820f24cce54113b9ca524ed35a0a461a2144c929489ec81a1c939417e96e8b89c541272de82918a8a124448bd65a11b61a77417ec1d5ec90ad2ee62536060c72fc5cd0e5faee5731858b71fe3fa745d9924855a1ac7d48abc8909b1fd5a26d7e17ec9518f314e5bbfc3e845a6536bf5dcc6262dc5dc4c29cbf4eb0c648c32de4a21c48b0c4a942b794abe0e2fc1ed22af0b21f4f2bb16e2bcb731a8e95a8428689a455e25e9b12b89c2c89bfd7699146122c35396e5b4b6a648fa455ec91274387fa658e30cff2572f0974989b49d0e3ed6f3b27893a76af26293cbc4de26ff45ab62af1)
(br 99
(k 8 12 0x18a988c543479cc66e0b78fcc49ca06f50f357e6f0d48881ab49d9e68193b50d0314a26cb72c8ab1eca538d05230d5a9072b42565b312764c5e70d5fc24a08af3d8912251f2be2220ec54c49bc344c50762c7e124ac66a0c9114a88a6214a7184c356a455313d4a523a45d4a7ac442b4bb3ce6245dea1e67f86c257e2dcab3d4cd27647d0e29e98ce62ea57dac40ff2ac55b16131f1ff25448991438f9f6ad8a879844adc57956f366c948aa4a9485bc7e12ad055c7e12c58384d89b4c8892429956c550b13b56a57092c642e562acad79c1e62f1)
(br 129
(k 9 13 0x1566196f3d8ebc48e848c752764894ad5721e76749d37102488ad64cbe130d0b748941264918490921a3169e9164bd410e5bbec92afe2225a5fbd4a0c36121eb210cd1429192a1b1112d7a85d9234186c26d2a52825a97e23ead137488b15f8bb2c42b4f64ba456b0d091558b15fbd61216f21212ad3142455e49c38c252f0d0af28e5a1565b95f2916f0d48848abc86a5e12f564816f295692162c4c568a316ecd44c95e34d0af2fd92569722e5f63ccfb186bf929133fc2b65e958ad6497f098687d97eb10ff5f8b58492b2fd930d28247c97a830d84845e9efb88ae4db1522a2859a12b2d3ed2230c775a87acb45cc5455a1ab51275a92b296482b53a4899a5f95eab12d3c9454e8559fd9a5a8872d29548a841b62a2ad222ad9a5aae6223145063e334fe57aac5b9862e50d79afc30d1f5c8912c49ad2c5bd061ab51727a93586897628628fa91274955bb26122122aca3add9a4455a3cd2944543491424be222b45692750a2c2acb766a56533d09164a224d612c50cd5d9562ec49ec6915b84893aad618c31565d97ecd14597a4eaf79c95e307)
(br 134
(k 9 15 0x12eb91625cbec06194afd73150bf5891522b3750c84264b12455e3cca3102bb26217731408bba0ae479976b15fc243d55e1fe630da8f0dabb9884794ec52e4950c33cd5e774b83b8da5dcc43cc6d5792b176579dd229790815e915d9ec0f331d2d224bd7707071938951463ba458a5ba5e1209150abd2b2b44c51a5895a2c57250afe2ac908ea6258d262212643c1c45c63b48959ff4ba8cc5720ff5d91e2e4adb4cc44bc859212f2fcc68b94195d0c3da0e1c52f3523a5694d64a2e2fcc654657278492709193cdc2451d14b48c9d43111022565910e4dab4f39b8873888726d621c4619ff3748c24529278392b3cc5fd0438d443f95e918a85da345da6c48c9c50d275da575d1595b68e95c543f91e28ec35f9ff51989410c383d46221e7511224ae6220e911fe71a8d2c245374184ae4849fe93849e12712e444dfe2fab6624ac90ab62a186714bb251623a5d8a54c642b1049bfcb1126619fe919392e1fe619764ba468245c3fd232747426e5e295ff2ba5c24ae895c264e24cc34b96925751426822acbb41c418bf5da9449d2661a5e96b90af3fe4e52cbb0f62fc9e6249e0e42c51c9cc34bb24eeb5)
(k 9 15 0x17e12d1fb1342d7f3166ae44b5224b53ac90a0c7d562932d5044ed0b96cc57e42cbb1770725d93091fe25e120a5a45fe5752726d7f1398848a1266c7c425314d894aad9abf83bc48497e44d922c4a11465dafc17ea317ebb89b242edfe0bf5da64538635f96ec989bc66209150abcbb528f54b9153fc990bf8aa8450d2b02655aaf93bce2af113145542050de6af5086f4dd5b1515a959e6284d22ec7fab533317882dd5b150b77fcc59215a30cff50c5414269788ff4c81b45f4eb0c3196e5d9f593315fc4c2657ef545c848a8fd456222945c95b1f3d6121122b63f095a8888ab176bf98ac44b82ed7e959898a12ebb7ac240977ea05133d61244e222ecb510e85a8c2fd771398ae65a28c97042572fd4ba045144898a3e8a32fc845fc24489772d98c4c28c5da46621469784bd59216a488914a8bf0bf36b34479024b52a912d662b919a2254916f314e56225cbb2d443a8d73112722e62a1b4a3274204be3d4da8aa4448972b598b25f717))))))
(br 129
(br 99
(br 120
(k 8 12 0x23aad2ccfb12e1353e8b52c51e62c264612309109a08999a8cd11eafa4c8e4f0119a244cd1331d97a4e2cc7cc85ff2515e26e56add0b8489b15a68868a663aaf2922c4d12b67249532ff0b18087b26d5a28cb162c24559299292980b3646344c512192ab4cd09f519392fc948c643cbc4497f5556c25f31f068ade5a091218d72f0ff2347c2c4bf4dcfe8f89f35c9d5e0bf4c8b758c042dd625f9495365ead1224f8b72ad2a2449558b16122dd292acf31294a89f4487d2acaf2ed332529a4d92948c059b07)
(k 9 15 0x5fa4648d615555a6285fab4c58384be43372a2524a48ff3790c8e1a3d50d21a8fab47aadc9b8f526e91c3642ab07b25ca6a47210529de832f86ad523091098fa0e484ad14a9089f51c249099aab918acc9c5596ecd7d9090ee2dcca424e2a525e4364266c8c2de5e66c1d6a07ea94f224f414ea12ab1274882dcf327528b766bec127a4bf54a23e7e88793a16a566885a945054acd84afc2fd4a14abf8e82cd0e91cbc43afe124a40ab27b1a1349123b4a6d9ab544853e424d45ad244be9295a9f21849272cea7a3f0951c8cfb0a8c9d4a242655791f20f3349c1955e4dc8e12bf4cc042456a2d4bf41e1241cfb62891314488ad5fbfe4a09197ad45aafc5f818c7b4da256a2d48faad22cd8088b95abf25a8499a891172421ad9b37559177da45eaf915a628cd454b314abf92852afc4894ab5868592dcc52cdea48d071f68724b17127489075799aab88927334fd19b230a5908a57eafc1239ca964e49d9afb08f9388f5799a3360e2bc8f23e23ebe7dadd4ab5808c51ea62924246799b9ea2bf0d3160f510b37ab342de0e91847994529c61ab524e49e0e49d238090b22e85c9c27e4f077a8919fe1abf84ac42ecb37f92723e45cb32ddeb2d4b85053a2465b1f0358fa8fa754a1fc47e825551f96d6491c8523271223f93911741cf2489f32d4869ef514a1239c964839e53a48d071e52a13b1d4c848e72949f34b20f5922a9194b2149d22af5584b522b703faacb70fe2956f5948c9c8da3a9396e29f2d8bbd5f61eaab2bc57a642252a202af4cac44b50a8aa9480880a964e48d071569b21622536a58e929157077a82a32591a2b497fa757ed1))
(br 87
(br 131
(br 120
(k 8 12 0x47cf2ad2c48f8f918b29a3a84991013453223499568b75098a4924e4bd2949c8fcd60250ad48f9474bc2ca5a97aeca2c7d6e1767d1ad1f2866a1024a9d492a5a9ad341ad164aca4516468fbcd8a4f52f25e6b1571f93a4450a4a4a60228f294bd2d89897ab497a6b0126ac5848559e7234a46895b4118a2649b9e55a54c94d1d23509ec8fa5e48ca3a5f13a692f48e6e43a468a10e5fcbc554c9a9aad233ce4e7f1358da4e4d63e47e52334948a17ccf646fd)
(k 9 17 0x66c44489fa4459af90b966c040f2b93468a24425522c584901345fa2544ab142de3e62ae42556ed196a5c3e501428b7314f266843a2f1140491ca492068d556e629e515252aca7480b3666222949a351145a38f94fa3a79cb468c5427e2280b34fe252d104396622809a21fd357cd151505918a18d6e9588812a6194adc43c9da21fd357ccb522344f9252345558bcdc7c90194c8dfaa12024dc254c34123a4543eb368f11405720f24ac44505fb011137ebe5420869e53662d1c2763a315e70919a7e8fda0c056228aa5cd486c444dc242660226cb78484dd627d43443c7d726d0a13c90e3f4d6f92227c95584a55222522865b471450c32d48adc21d232725a8ebf5a2ab172508bb7c927409a22028d1e69b99901234589727c8aac260335203273684cc242860256a1c68aac84bccfe4044389555986d17eafc244b184816f5548c2416f5584be55a16f1128a5b9faf9508cd21c8e922ab3cd7226b4f24f4926a5b94f5264e4a4597ed0425e594893249cfd2dd435526b4b80ad41fc6d8095a509a218ab918af523a5c8d1282689e5ea7f099235ea629b449da23e4d15098a919681b57248d04d18a8b7314a9a969b89f14b2c95a9d2665e7f135809622dcc53689d27c9b40ccc52c79cbcfa434359049a9f5ea26b531415ba6b4b54572434a8cd46d62a4612244b12b43ccab21e82b9127a0a6b015a90134434682b108ea4e9d285a2bf26a4dd274ce8296c4dfac9))
(br 143
(k 9 15 0x18b0917f012165bb442dc4bafe022c44d97f0d17f012b6123f52142493d3ca396e9b29652e42ad12156a5d92122a51324e9fa528438615b9ed22ab2fc4b5215b9014e5fa97242284915b9fa3f52ec968d3425d72508a12127e84c9435f142afe16426512e21c975aab5923cc4a542870a14393221c97799942352e43ab5e21e30b14264bf5a2b30ad26c5c95ab7848b1244bf1224352590a844d97e4d49b2fe82b913790861a0ab59207f2466eff28eab1563fd928745c3c8ab5c80cab9a0a4592b7272fd68c54809a2648f1404c94693985868ce5297e832936c92724a5395a9fb010caf11397eb44ae1395897ec928a858c97eb44a2bc42e46495d0256a162c58b099b929051b25fad14044e57256a022c58b098b8284b9409a2424f14aa6c4e60278a130b202849e2c51e2809014e5a2fd4bc8c629425c8f157d232b92d8b880a344890b5a9fab94383352a62a04b912a5ca443c8b742d2214a9f2267fac6919084f9e47fa26b1a45faa112a51d4248bc67a2ac5599c284b9a0832522b913ea133891285018b92e751426489f325e2c511a3c5014c88d202b55c8b55092111a42c4ca36495d362e45c942c919a90c057e0ff9bc850910991a448b92e18d0e5bad4242792456e123217f9411473984bc55a3c478a5b0b22a7886f2ac649e26148adc2465a9cbf5a2f9)
(br 147
(k 8 13 0xad284f1226c91423264a868912c5eaab0a143868bc4d621d7e14184ae4c9404d10d19ea4468c85ea2d42fd2faaa92a6b245aa12446421ad2285cde1a9710d4056a435014b84aa44a1122d1558434f548c24b11114f95aa109155b466e18ca12c4d10aba0c057ea50f24bd466687928cee6897e1ec1ee422aa6597dcc1ee423466767a4951484978f7492423d9233519a2345f8ee7f55d069e3f4b5244345225a9fb63122689330b07b272913e943219e9093242834f52612b114fa0a926687928e73010ab968ab9cb445253dafaa6a7846906ce2c58b217a858d25290829929ac92424b97e535930927a1ad2e51c88d554d2033d0f7493bad61b23)
(k 9 14 0x68c8c68c2c3f8f12858645616ad07f235868591521b09484fd91b243e51a1f252ab42bb266e22285be468a1b154385d86d2ba04486028d14f80c2d2e21d213443263a3249184c34f512d48448b45424056aa50c98684de52a121a0ea9150b25a31519232602244c97a88095ab50ad34522f132626f95bcbc1932f5b8b33e523b38bf1233e65ac97a884890b256616f418acbd23868a5a8f210b328f15a0a42c912d51d66f128e92a6a324bf3c65ef98992d48c14248b261a0911fe5ec968c54648f92cec24e61a17ef97ac846486497f157c9e24e48aa645697e24542f90a1315f259b2643259bbfc888b9085d3d22f928a8eb45560ad889a27cd14516527ca444ddf279c85424448ab448ac845694548576f95f89d142688a1345471526e4568b2122a1adf291648a12fc2fcad50c45093447e96a4245091a62c8592b31213f5422b56a5f92164be62624491c8425d0b2de5a90b444da165c92358862a5d230912d409a211a99908ab23522f91f2488b11366292e7ca4612c97a8f92cc5165e536661e6973e696bf14b4bc5bccece4d69e50c62d2c8496b2f599f2c911a4d64226cb3b1612484fd16a7ea4335a7c8e0317))))
(br 95
(br 102
(k 8 13 0x1fea30720ef523a1fa839e53ea109f8989f928992245596e40a54618fd4f9e6a183bc41564fc9c3c92733a9412999b0d1622c7f40c1d42216870b2b713e5dd0e5bc7ca4a524e9164ce1247c45a1333abc5c4f90291c9c5293a5248150c1d13011114062e4064e10155c9c84cdcce425118a8a8c244fc45012844f8a18089f84a060eb914a4f92b2ecc31465da052a13e22f215da65ea25a84c7c2a9032b0818b89b43aec40a7d7222ea522e2c6a594a24a09179eae602f9)
(k 9 15 0xc91f3171a23262efb03e49796b25a31f24608b4494ab98b8a593c041b4fd4cc92a52809fe268487e8ff131fa4a4aac9d5999b0c5b8da3cc56adcff09838ff21684c9c97a3ef95191d08fa1d5a3cd0b2de0309083ccd0b50b0d2ef1157529090d136ae45c90956be47c92d5ca12a543864a6c86c2443612b94b8649729f0b94050920295c2d0e424b94fa9424284bd4b94fc8e4e2e45ca944b9099189d09d4b94b09aac04405213692d287095285c9922752d68d9c8488d90d3d2e29f2d7cbd4aa8a1c24fd7cc4c294b996a2a29496916b97ebee2e24a7eb447aa1b21424132d192a1b1508ba6e9284a944b62e4ad0ef97f95722a96a8a9390d848aaccd578ba1c3593649c923e4a8c04f1369fa9f11a4f935439093f87f2132316784ccd36f383aec1068b7884392e8122c4b9171d3cd420c383bc4459fe21c8b61be421d12408b0907aaa1d330956852a22b110e3fd239089b58c261a1328b116f920e0db078ea6c45cb7898284f2872de4ea50f22165bda491c7cb4c9d12505357c8812464a66635a2e0ec30a0c9cb75289b252c39188730c939b421e4e8183c260226b0122221d2748d07809e420622555f32d1018b87ca22ad222bb1f283c0480977173fd0e4350720f0161a2c4d8714b9112927128301528a2a6b014c87ca647ca8c21e4e85a9453d49556169740c2572b5))
(br 91
(k 9 15 0x4265e1567f0ff2f24aff89a24b3025295aaa464e2664f1227f8991f20214b2cd555a7f84c1c30d1d97868cbe0207f48c9c4aa5f09838d12551d09b2452b098fa5c68893a9489be4d11274bd4a83ac5f601bd22ad89be446df289bfcaf92f84c1de21f289a7c3d52f271470c75f4fc1c12a9d4390d314d14890720e80a1a974dcbc95a2a1229b1558da55f2ff64aec2268b7890747c83912f108ea130722e5e2128aa2e2690b248f9fe22484a4626f9568ff0ff13508ad20e772848391b22d4a84ac41ff1541d364bb261a22e0ef6997a3ea50b10c3a2a932f2cc1c11e8b1f6559fe26f980ad47c840491839fc838917cc7d7223e47df3015a81fe0eb90775296622c9d44c045da0245d2f27b1f48be5f60949660f0111347df251cafa535527a556529183a548fa523e48391d59a567a0da4aa451d03fa66591b69a9f9292f274a69669f80a25e2cd)
(k 9 15 0x32464c042cd01225f647d1326b0164ae42e4f9a784f69f011f28494f90bd6462125c937012127cc4c2cc9784bd59229eb94445c94a2949748c04899eaf97daec809015c892c4501509114250124b152cc2457280be556cd0b9193091924b57221ac984a1e5e11f53d7293a128709a916875c8b932501619114064e26d2784cbd6a3cc79ab42563eab13da7a5ec30ab4a8b510ead97c25e21663f47f55c4c40556598aa90e7f56c2456b0c2ccad122c5848a131586971723e448c247ea1296ae52e0f2b9172f97d848e0262c25e24547acb51d1179185c9eb51496beb12bf1325a7888aae6a248c9784cbd92bb202888369fab12227ca44849f280909167234b5727f559695243c8872acff11508912843c9322f28fc94fd4493d80893aa29a9fcfd50ac4554fd21d133facc4f501496be91aede2cd4fc1c172cd22ebb7c89d6884fb354221c59c4c49d323d62e49d151554dbe44ad5f469fab343aed9228ccd2c45cbe48aa42848908aaa8e3ead21247e6a96ae5f287059ce541648a0ac4a69668784c356a125264928f6f358c8c9296af913a2eca234495798954cacc628ad2ccbb9284eab4b38fa7c4955a344b50bb42e4292ab5f21fa96c4c4496a224ad51c7c2b54646d764dcff2559a1de2ff)))))
(br 127
(br 99
(br 120
(k 9 14 0x5b8bb91919598388f359d2519839230693a9e6a7262b720eaf68a542554e12b1957841d2aaf1f2a33c84be0e91c252227c51acd12c509b5f87986766936898c893212910a9a6d7e66a2602b5091c2c3d8bb91a4498a4659b46722548ea06324bc98a044962a90a45f228c9524ebf055928b78ea336344837a8c47df210e6f20d132f1f224e7321d12bf8491942484a334d028e173980a428ca13232928c94d84c1c21c18d47398fa4a8ca42f93cab483896d0c4acad6615a9515a6f918ad212c5212598838383f4d2831ecbb91a5462a8c8c9664662a494c51771983a4e764651f4ac92a3315439492027da0e7f3f448e12c51662ce9290c65e6b1091d163e8a91f4ae3a90856a1ca32123e95abf0bb9691f84a56620aa4595e5b2cc2fe9a59c1c5897e7cc55219287dc547923a9524a8fc845395ebf6891d47d0b0a38ed2d270569e63f391319196721166515394c63e17f35938aeac41f4c64da8e470980859a542ecf92dcbc599092bc69156a60d247166559aac41a67695841cee3e7d8b1a0c7cab686257094b662bf15e0b2af28e8b3492d535352a92d17e1272b43a2e6227c98ab498aedf34b2c2598d24b663210848e2b52c5064f871246fb5db363299)
(br 95
(k 8 13 0x112439e6a5286a9889246529665654e6251c54ea3314abf49289348d0ba49234c82b4952757731126919e6a58cc8418d3a48d1914a9890d4c6469990c044c89d9889910db19e7195291926286a64869e43ea629d91821c9f4ea2421c834ec640fa2a936bb51ed22ec838ca662a47d2b13b311239589527663197eb4442d5a4056a15b19247014c85d95a9914ad18a85acc4d17ebe42b4399419394166c051224f4924f5515b1f0959690b49eab3105da4f2191c34077a4c9e47011e64d6469588fa0431906ad9d82a95a7106393a068627cad3cca7869184a39daee63194c943232f3079cbc98c8c56ced438cda44ece677091bf50b9892324679d0441917431773b8c9844ad3b49843ab6862649f91c9d6309)
(k 9 16 0x24a7e9e47ea8d21334929fa0f30d90b447ea4266862c84fd13190a65764555a14efd09d9894a2149d59c85a23e42ecb390851954ad09b9192128e76bb336129909d8a8b312a5693b3190b44276622cd9a50d3b4c5551cc5bce42767321cc24eaec35b36121324eb462a54c4ee1298c84918699d90f630953493143d2ccd7eac5071914b485077c856be448906b19889094112791c85230909da63234ca12b18695114a2b66259a4e15138cc4b35dc8438b344c921205761314cc855af908b918894985294e8b2644ae76932c97621c9d22a4c6429941893cac3888f55435e6b18c919272890a5459361f339319264c50e2cd533e65e22eaec8c43a4d620ee24d1259ce59b1b089205e6439324d53910e79d04938715dc8d62103391134166c249a88ca94f9a589ca6286a4486a62b10f29991c8602b50a4a94539464ea26022eccd133530893195d519622259b01162d10c62142b51a915189cc059af98d841a6493a1c79a94335321470d48be41331b22c9d58b462afb)))
(br 93
(br 120
(k 9 15 0xc9539f480d9c2b489d9d0e21cc92fd4e5bcc42dca72fe268d889a9e561fa324f326642a7918913f60e9501ee2691b258a4c63220ef346c29d07798cd41d33239a843933310ea33533230da4898a7ec1e569f2264ac277574ec650b0a7a59471fb4b13e43d5d3b1311353c6e622548f12a9f091358914aa9e4626cb7262569314cc641e55a24c9f296874e91910f3b2a7314cc4c56932fb8a8b3c952f0991fa9db3cc52b13a13e5790f4b2fd333583b44226876892b1d49f0af8398c4fa1d8a5a85390e4c626d1489232dc2fcae5787b538a5a37130b7234f9d441c2bccd246c6a79184895f072a6b71f6a78d98c20e6357cec4ad3b8ca168d898d2d1b89a1d2a1fc46e6284a043fa4221d467914e42d0e24a236631b263133ed6e91568a312157c4c7d8a3147578c92155c98d2d1b89a1c57a12465254acfb4c636a707b18d4e18d5e46438c8d3e1f69309e8344d0f074cbe4ab93e46513578991921a323469329f8385199a95a261466698e3644de68d12146d92952361b52a1f5469953857c652d24a98a5b13096c4c7ca6a9096a4853546c66be4951941cec15b254c6be55d4f8c9254c498a77197c828c8dafc666b1b4ad0eb3)
(k 9 14 0x1469527cb313e59ac413d9cc8e2e1f7172ce3701233210bf2d60212346a65ea21ca78c901202b52aa5996b1926a8c94e5bbee36f910d5f90d05b484b29f08343ace3213e9110e59ad42d516bf11a55d355988b15e6d12f36c1c3c8bf21d1b571632786c65722429f0b15c8b148632b3172989230d648b925a2466a56bec48c9448ce23ed2348c342aea3a6642484469515cd5ce3197c85bc84524f28c8929e42aa63194e93149caba4f230aa98c653223221d366d5cafc58927227231312e4db194c90b2a71910e48d1f274e889cc493c3522c92468d84f90743cd69648c3ca4e4efb68c542d44ad3e45afd7220e11343cc56a4c57eb97c883a7ca71317c92b12a46cc572bf689232cc909f21672168c4c68c1d921e69f11e4fc5cb316e95a2e51d315fa5417f27958c51028f0831be5aabace2eb9047a05078b90722f234f89f41c8711aa759b242bc28e4690a36a714b4196a8740859ac28d08f8b90e8120e43cc572f908f4e8b115e47a549d418952569d0875452a4ecc57e1a44ecc44793e59ae51ad18cbf45b91920e91c0531484988a723e2e81172f913223295a1d72b328295a76938a791895d9d2741cb729e970d5a826e4281091a7e427b256b3166254b38b9312ce431925a9889f256562e4957cc1c95931506462de760a3a6c8e4e2dc95c9c5a922a716a49d2307a5c3592040933234ee1a95a9c918a58092b4d61b171f22056a1724ac8dfb07091a2c9f8083193f23989074c65618d2b0c72386c9d7f09))
(br 87
(br 120
(k 9 14 0x799ec4c87f79c1c49e028c92546492a329f8a92323ef32020af3729d428b3dc8418d3a4a9570ee45c85321d44fa74912428997e93a6418d921f55a32532518a94b42c8aceca9c7c464a74de432316e8c82866f714ed231434d0ae3ba66af133d848b2493a6493d242fe4f25095286924ccd44a9fb1983b4456a124f47741c5164a1264284ab69252434c8632227450fd83b34799a4668873ceae18d3d9a88327c6990c654228d132b48098a2355b2164848e02a34f456a02495019aa162b4698cc853213d48632a12429d08c8b75735a264650b90a65a2b3053dce360c64fa8c2b8c64fc8c3a9323d96e24462b244dd4984a42ad31d4c9e9a223485a1d5ab38f92d52d251923f6c72326a66c6e0e142a5a0c6196691a7c4cab632315190916888d1f49156c54315922455b210c59089bd1e334b1559d8c512a51d1a48c94d1a0c6e26f9)
(k 9 13 0x46d42b31431704f53991c9e2f010b55889f12791c0453523085a6a7ab3808b31ec8d4fc65432111390a32242997a846c6d720b946c6e02f918a45c59a2a8f98b216489ea049125a90a2aa109ea865b071424f51564c4df224f493e48eafc9e93d9c8b390a0e29255c91a0c5626c96889da6ea1035b343cd4b27509231394f6472758c5c09266a7c8aa4ef3508b364c844092322b3b0c99dc6d42f90855891320cbf4e92a1a51d50b4632fd08b9b562518f390859c7c83ae423f4b2c62e2b64319040a6b238b9670103a9e7190ee7f40848d02a3568912b4a3163431469096323938458ee912c4194ad1dcfe059529dcad31a06970d5a8ad1e67cc1c14aad3ce2f190992c63a12731a044c9855a0c74b14f3b79c3426646103194d5278b93b13693c8e1b015f8812cc296c596c1c40c64516770109dc8cb38084c90ab38cc846295a46d2d83be4a18a39d93b5044d98b5d2831591848c1cf90f248532489ec8c96e629b69618ca350caaa9b2393c359309))
(k 9 14 0x2fc588fd5fcac9289f80a322fc4c96553592ad98c8410f210c98a8f3839fd5a30c8e94e735fb441629f95830d4e5bcc642186a7689130995396f2159c6c15a5560309538a597ea714e295267715a838792c4ee7f86850963194045897e112b12fe0309052c65420ad4054f2398c842b4f21c543439622b4a75fc35160ad5b94f310e62470145c5c44d12226911e55a24c7f50878c4d4e50c378809dd07a59f69308b508339421fd5b3178c4d0ef9101212ad3247e8c92b5e28b192569fd0eb38dad49088485ab0e332b0b191a1250c7da949c8b59ec8e03171e25a8995f89924661c654321458f908cc05422d48ca842cbc4fb45acc2845a91950ac5162d4f12c4243018ca8566122fb3c422602b57ca9c80a423c52a3c56616b011f6917cadc5c8b92663226a2664319508a1132b11f2b72cde29f8db342e459902ad7c852e3f1710e53ace3208953a3f172aeb380821e3f1729c1dcea6495b5722a528a791c9e1a162466122af091f65f88127e472780c5c808b18c880a33230838cacd43211f6226322fcf54051990a122d47aa344fc6636f96685fc2427d7284a4259b24324648b92856a870a18bafe96f90bf46df23e59313059b2642162a51924fc8c3249f91c9e2e2e48fa1c8bafc53c6df3197e8872642657e2f89f8a84c4c564a02404ad8c932a791c84262c9539354387713e5699287abacc4f8ad2fcce46c2b633573b91b285190c564acc44c27cf31fa5831d2e12495194c462d1e36ad438629d49118ac9089244ee4595350cc6ad53be5e2a3))))
(br 131
(br 99
(k 9 15 0x48d5e7abe4515569196b011562be5a951179688ca02af245564056ab1119093cad1d52afda215f493447985f95b3b17ef352c6563151312957e7c88ca55a24048093e8b93b57c6562fd0559fa5d9064fc65624645f956799310bf2d5134991c9c58bf6024640deab2dd224fcc45aa33013f5f2cd07b1bc9f2dd2d4b8732326121a9155899176528bb3c8c5968998ca5c4650d4052640519435e62456eb59784b9015aa2413e9587f79aacb59887147c4f977318ca659a2747313ecd135488832ecf38c9233ce021c61ab51198a8919e67f27c4f8aaa6335434fe91266919e6af9392b25a8caab331278f95f3b3989aa7427d2b3ccfa9966aad6224c2336349c1f50d93aed273b2324da4e15a5dced624d49b25e9dc65274cccc7c89927d2e23298a6501668b10c64da65762025d9ec668fa9f93c8c1f5328689895e999a81cd022661b5121a4ccee32f35fc24a6a4a2c65a1e65bcbc9f458405264053eb12ac94adcf213f634b499aa624d6abf4d8ab122b70ab2ccb78fcec93bcc5996f6709f265765b96a102a4d14a48d74d56cbc809233cd3b6293529280c9c95a8a4ecab48e6ac53e9271bc12b3b5596f1f1063798b2f39ac44be5624cb12acad9d87d465e6bf8484a9221067956adc59c2c3c9624aa032316242d2a0f240b166af35789f22294adcab16e55acc57a4ef3084aacbb4c9294245da652a5552b27cf344cc44a4794a85d9e751177632bc95a55322c4b31224fadd1325276978995d93f190b3949024bc4ce9a9f5892948c059af1)
(br 120
(k 9 14 0x25d5658c9c55a364592f09089314bf4bb0c2fcb199889464a1142c38db343cc4dc8e1248cf366aec618c92eca58b11e592ab266463151f28abb123ab8aca86967f79abc5d92f127335095590956c7d2e15643c9c970f32ae66cd09899b33859fabb5f91342455b0c3f586cd1227e8b107d22562913f59a8b05697f27316126683891262aad869724666a1215791a6cfd31626bb4fcac26b0916a4fb0c1fb354fb363613b48e1266d2457d09438b166a7d7642d193f444d1a56b244a64655e323ce167ea841430b4ecacc6d4b439094a84f9e6a166cd55eb30ad4583fc4e362624896e22d194fc6d9a42c5ba550913ec3084916895a89f5bb340f2c5848a16185a9d45ba448ca7d9b1b4b8a2cbc9f2fc1e56e4f894d5d3317f4b13f1b438a5adc9f48c4c1fc97add5a2558b090599fcbf10e59a7d2acd5d89128a9913b42d0e4f8fe205fa48a5416f2516b19a589b2de12ad0fe7ea8a2ecad3c9252268d64b143da36aba265a9fa296872168db0c92c4d2205bd1e4a94c4c3f6c723a2a855ef912e3f9234f843a5d5a5b845a7c1231b4cd567f1163eafc262915b94b262911f53e2547d5faee261169f12b22e4ebf25e2857e9761843cec43c9c94a5b1313210ead938a15bd142dc6493f27516a65990b16e4fa0327899fc5f92d899135085dced2afd22a85aa63f5279198642cfd2cf2789a455ed1)
(br 102
(k 8 13 0xfd24679c9d1b0a11b63699c642e5020faab58c241724b612978f91111f4c573095f92d17214349266b993c447ea47010bb5f8fd4bc253f2b2325891113ebb2bd722565da52b914319257017e81e6474f39aa574b12340aed729784857850c653f358dacc508b98889dace0213e79ae45cc06120b18c92380bf48e9e680c255e2e448cbf80bf45f8b32fd6b095d82ee120f32ed730940a5c176b92844d93a50c057e8b176798a120602af222808ab25e123f6329f998235769f0af91ca44a6470109f559012bd6b098dc5c4fa56578af2dc9f998bf2d5761233d296166972bc9f91ae4918ab2d66617e4fc8d77310e24f95e999315dc65fa2d4a8896adc9f48bd45d93f1912e112c316aa70de8fadd225d82dabb91a353f312625a9338cc0636f9)
(br 126
(k 8 12 0x970b94257e8b2026482034b5ca12874bacc23e59ae52e8997ef917225da22e464b4425e3689a46f93f88cae46888bbed235ca3448cf9489a25ca5c2473521293cac4dc5d622049107d2469617248cb6af178984249119abf1343b253e4ac84c5cc910b9887d247314d53e25443a2e2eb9091cc572f904e9f6262543ea7d72d15faec2e61247d1348e0246421e7691ae48091340942c9598bb3242c58a2ed730905097713ab9132c4a199c6427b338c9292af354f647018b891919177233267a89a04912462c72316627c2e7a5fa26a17c92d4649b8bb91a3a2e65a47e32950b955848ece4eea7416489da662aeb3538cac44e9222444a92327558c9464a4a331549d431304b97645d5d63919532e6660eac32ac8793afda2af)
(k 9 15 0x5792f45d7eb92322fc79bed195c8244e222e6d5ccc5929f04651a9f2229707197ad57210eb964962b31728c84eabc4b93eb9296916489f7d85786344d0e9d15e9909936ae57ed123222d361630d3f92f2c64e0fef92662b5f224f2f2c61a8b5b8f33e5170feb30b92b5f22448786887598f9436662464f2f4b824d5a799fd173e47c840ae4b186a2d7e24e4886b46d62ab23624f5510ac599b24970c54b96a4043fa0592b30c9808f5405625c8c9488a725a9ad5e324cca7162489927d06f40c7d362c48fa445c9223253e25aaaa452b335b8b110ac913564a458b1707f316824c992172972fc3fad426e669793b9389ba5b250217e5596b1d1569f1574cd3ec925e20666f35888da669391d554f3a5aac0b3553ce96b522a5652f938418a6799e4a0a6a63a5b25230d13e2d55a0b74bab452cb3554884da04105ea44d729164be55e1724be46204954bc9f998b93f879a548bb149792a4bc954fc8d229712e5792325d3e2dc1de1a7cabc52e269986b1ec3d98e469f48858acc97a762cf4d91859cbe970d246f93fb242cd0e0811c50f0d0b1a967143acd2e5b9232e452e5f0d2ccfeb52562d44a9024fcce2e26c4095421e7679a467f102b586889a467f102b57cafd7709)))))
(br 121
(br 99
(k 8 15 0x25e85c3416b0d529ea49c86abe2a08f5a97ea52bdfb1911d336468c84a53944b35fa0b166bec27c7f3c89f1fd3a57aac475210be90c654a242a524444b3646b593c049385fa948ccbe1a09da154abf859fad104aabe327d86695f1d1222259a4855f2780848c9ccd2be16f124216a910c2b186825d7e58a94859625353578a1e323d51915e23c47c050d5a8872bd56b133412e92a7a864344bc648cac6a24059abf8b93542c435325450b58afc50d359188a94a4ba44b186ad49abc41cd161768aa1a21d662051eb51768aafc1c61a3990e974c86d18a39977491772111e2ed7e41cec5aa2d62264b52b4b11625692e8722aaf78c665e135484f2244b55888966c8c9894991bc44c4cd2c556f51e211e449e24bd265e29a91d245784494b4947ad457aad6290c664f09)
(k 9 14 0x121156d14553a4bbc422e4e119405172784840542b91095ca5d9a1a264bf48c96a48d4b2964aa5d93090fd5c9a28c868d9cf54b44250f194b8689515cbf5f69f5dc5c083438a139c5c4c5fa8481fa9f99c5e02cd1a2465094fbc52e42421c9b80c8429ca525e130d13a4bb442e411ab94bb45fa8a91513e4384a9028799a944a902a5a5e13175dafc466120c6294973bc261a08cae421e0244d42c95991990bf4454974f8cd080b350255d43492c72159bc63e42480bc49283bc8e027a891c04f50c9849e2ad1e295a187a8469093ca7e032332480bc4fa8f8193239ec4d250cd1e266a7e4701091a9a8b295fb1950c864e091a842e49ea86472780b342c5295c893b2626166c92ae4f62650c9cd554f13e1e4b9325033d93c8e0247490a5b13097408815c96225453a045894ea525d43278cbf4628ad26ab9316463256609b42c4dccd02bf1024b966c97a8c914eb52444ba6cc586840afc4397e52d66c90792fe6a49d390573c97f354cdfa117574cd3662c8e02324992c42eca7a191e29c8f36a0418d0222d62a52ae1925aa1c95a5acca594b4beb6978cc262eaf))
(k 9 15 0x58922d121a7c88727da2bf026b4b49d734f24ed14f94f4745c9a3275fc5c1722e603275f8a35991330d1f18643a661675caacc307d1e5729f172bb93afda2080ac480c4d1e4057f27226167132949aa5ab94f84fae57e8d880afc8c85f6889180a7e4ea312e598b1529013464e4646490eb3232a58988d8a548cb396d3c5be5b132332725a49c9525d16bf5caee2efd16e2fc4b976284b193c644ba365dc442fe9625ca31235896e29d7e8b9388908959ade37018b85fae4226627a9198f8bb25f0106324e5e112638fa456f1b7cb34598cd7c82369748b448d91b245766191b1231f66be56e30c519764ba3e26230e2a9d25e4ed10bb66a3ef95fbc41471753c5690b2dda3152c69b8b15b851c7e16f10a3147238090142de22dcacaac17d760d69f47d56a368c9d2245c4e4f98ba7c52e2f4f2324f96f1f0bf7c8ad4656247ca32768eac4bf68c54a4a2e4650158bf44797e45d3e28d0d0bf28e92fd80831a7c5889f5197f1568c9d4a24413e5dc5d46d1232b17a8166929aa3c5dc5c1e5071f1eb1105996e1ea9155d3d1f8dbe492844c7cbf8582dc968f2ab41843a24cf1f8cbc45b9568d8891233cce5fa53cfd8b858922ab42c2fd4717098a728f8b89ca45572393c059ac7))))))
(br 99
(br 125
(br 122
(br 96
(k 8 13 0x1fe9b136a50be92893cc5394fd4e2831f45e0642c3e9164891222506c524a93854bfc54b0e72a714118a2255285ce4be4e5334b506d187a8c24ef32ce6229c4955154c3e22b11928884bcb5f22931d4b52581afc08328c8fa4c744f91f2ad06a4ccc0a999a6d56152ab61cdc2969b448a754c96221569b0ca69026d3f5d32a2442d4ec99888da7c2256e85a8c8313e2769120d460f28355b148590b61a9c2b91f6196e4f91b2568da7d1f55a6e72f7)
(br 102
(k 7 9 0x54430e7e27492a333f46d6711232106928592ee371959ac4224b3878b39c86714e58cfd270b37f9631b8c82262ea716627f1753c6c45d4ef798b248d97e4d92746d4e21eb30b387906894e91b0e32d0e3190a787c45520a9c6d565bc7c938ab3fca38da9d22f9)
(k 9 15 0x102c50a31029559b2443de68593e236a30c98da54a6a62f75b88fa36a35982ccb28d236a311af752b4427c44a8c5d85d9a4895ba547b97ea50a3235561074faec41d1a4daad2a7968949224a492b1918a15679c3d49689e5632d081136619e55a5984194e81518a196651c3d7e12559a36236b396c656228cb11128885fcd45fcb5f2254858ad97d1aa39cc3c24f1da4a7217f07948a32fc5fcb5f303149968bb9484da165f216bb9cbdda29d029b394a5570316f4b02de1f414489f85bc753b42eb70f9c88fc0e52a30be107314a43288fa8cbe41ce56ef768868a8c5b93153bdc2544c5a246d12a308fa8cbe41bdd6e21f6726cf75583fe36a315685bdd4f396484cd0320d0ead04364e8faac8fadd0b45c83688ff42c835690b53a8df29116628c9525b5b23f3f6893914ea30f64e52e12b2559d44598b3a8ac632272871194b50653a8df22a24ea0c9fd644194e92a7ea313f9c89fc66a295059c66a2b107b398a31f2aca0d0e6188fd149fce5a27988929045e0f2d8ea7245d0747e52d111f4950e45d1f51be6061871101e6665f559291d58679b4446566136f938855cccc327e5153f8fa8eb388a1c618ff4d8b33cc949a288b0d2a1f2c33148f9fe9b2a288acd0f4b1664a9193e4a740853be5223148ba7e95186a78881be9e8fa5493a3e4a69e9fa2e5f68a8c0ff96ace32b18d883ca42368fd6c4ee1b3f9c828c838bcfc61c1e52d11074181873f41da4a24e494a4b3f41cf246c45eea9)))
(br 102
(k 9 14 0x23227f1942aac7c91964a02465e2c31631719258a028a92545c58c65e2ff24a989f20f68f0a364a2aff1561465558c3e333b0f141818e028cac5460f14c9636499d0746d563e4a092246c83bde62c913a2448ca26370161c7c2ac85c3e02157011571958925465531122247c176ff8bcb45d8ff117889c89fc2c96c5c2dc8733c7d12f110747d1746d12f923a8ba3e8aa36c998820ce2a908316e9a99d12f121e46cf18f87f47cbb81b264a2770f12d4a91f4193b4b45b90f1f33bc45391b3091f21e9d0f6a738846e3f4144aa41c4893f50f9d8479473f10f1b8fb244fde208747cfc53c3e764fc92c3e223f4558a343cfc9d10f1b8f8a9106891965ab18c91923a4ae2efd11958c4421e162756e16e43a24c97e82dc874499c5590b43cfde219246512c32acff8dc7c26e3e2749b2266e16f1f95c0e02b3087c65f205dc64e2a50ea8c90b4654a891e63e851c7d2d8c8bb3cc819f479a264a9911228c42e5af32168b9e689988a7112b32ac752ec8bbce922cc4b163559465999c8883caac8796aee3295788878ab8187d2242ae069578c94a8838d46768fc64858f14284aaacb31e2a38fcc592292a51f2810ab27ea32ce3e819034eb247ea4e3f433a1e7eacc8ba8e3e81a2602bf)
(br 127
(k 9 13 0x7c99260a8c3ce326493f59ac427551648f332582bf19226691aecb320d62132bb136c95fb448583cac54b0a779c9c539633f8c880c2c9ac5c296722954d93a7f1917e64899afde71542bc43445994ec19c90d7c81f53a54d4429563398c85f993311465f88729ca558c643257e116c920d62d1098a32a7262ad519192628ca9c8cab5622c5a2698a85f95a2fda315494519625457587879a2c56a8e4e20cf3a58b39f86713258a0c59952588b33454af342859146670a35f966f30d6146b32c4ae8334c65e33b03cc05865889cc049cbe54608951b04bf1625f8aea8cb32fd93311f2ad0a72b5463257e58c645fb462a2cc315064a97e3e48add546672962b50624af9519e48089f4cd7e264b15984dc944dc04c551b05e31f083449250a532c65622c441976465e6f14a8732ccf3292c1232294c192be45282ecf338a963211f4ccbb4da642ece228c6744a964a2163ce32a514b07112554bb4ccc52af15f852ac410761495522469b136552945993648d46691770ba485d9e66913e5d86b2ede6a58cbc58b2d)
(br 97
(k 9 16 0x2229f60adc22497268f33890f41aa44e5f23e50f1259fbc6223e606ad10f3c487c05120858fa6d9243447e8a890e24651144d65523e43c93b010246b35d80880ce5f22b2f954c6c5044ecc559648917cc547cab2272f987a2a4dd3f78c448fc0d5a3c44b53f1521696a233f25b2743c515521fa794b56f1f15a21e8fa5c87a3eb310f96841c3e228fcfd535968a1c4fe2208932b0412260c5512c98f93f10193c0c7c89ac05396483ccd41e602f9488f98a8a2a2b2529d531f5682b4c98ac7c3263e5f1194545d9924f9364e13a60c544eb263f49021e9f039382da7449e72c18fc05a2a3236888798190f40d3a7e93f4b51f23e435193f67e28eab21e1f115489fce4465319cc6c549014ec0d924e49cc444667223aa988c6c9491d5491b29e0f2b78fd35239cc0c838571fcbba7a3e244bb8193f2d29fa0f672161e4ae25d075dd661f2d03bc66364653a14d969a43a9e56e11f30c648e9074fc4f8eb1fac9e5562926927e96d649194183c7552fd68a544e49bc7582475924c445662c98f844b04a98888acc4f1078a0f2954c455a4542fa6e91c0c9890f112222a5fb1f262272a5a689d2b2a943cb42ecc98aa5a1fd37818a92dc9fa36222352d87848d7cb7152c98fca5a2f7)
(br 82
(br 157
(k 9 15 0xad26c23c7f788a91e6f16283161ef90c588838c3e32a91e61948fa24ce22c7f56bc5661e2ad1161528ca5b5959c3c4a51987bcda2870558674b56711548a91232d688b70738fa1eab15d52c9491f23e337539a06ad116f30f63fa5a45844c7c57061449527f33acde2950c53467e1a2f315a87478224ca3058af11a29107978ab63e3043bb4453c894658a2732742d191236d6897c252c5788f18c815d232d68a561ea314e3c51e4661e18c629a2569fc5b8ad31a3c464ad78bcc869a217c951e6a78cc3d1643c79b44ad5188ca1e798894655af159ac460853c343b93725053ce58227287d05531125a2464af1628ae9254092af1568ad43c9b12256a8da2f703ce2b1958888c3df223a879e69d0b6a763a4661f156891d455030d187a8c398f781879262998ea1eab1318abcd8246442d664b095166878c89521d8a3145713244ace166711240881be48c8feb33882aa24810aa3cbe64a42d194aab46291522a878590f8cbcde2bf)
(k 9 15 0x1a31542c68cb459c441a278add671f23e264f1599a35925a7e8296b333c7c0ff0b464f32ed672d78a541a31585a2e112f14042dd3e48b4478ab63ea30b35b9394b63246459add0b167173ce2a7eac43cd6217da23cd822648fa5ab1305fa42d1720e2ecf385a2f2d1014662e85c7de2bf0b768860aad2313626d47170a368ade3e2fcc1272d188bdc60a2a17f19079952b18c91978a5443d622733752582c50be8790f167173cd6243d7e29e42e1ea94ab465a17e7b8bf08962bdebe1372cd623c9ef5f5b8f79198c4a8fe7b8a316695878791e2895faae222548a90b78afc91bdc3c65a22f2d275624b5153c57eb31494f868d7c68ca56e859454b539202fd3dca4c562ea315d549637e9634cc79788f1968448f2609cd7e0ee3e912d11cd4f1fa2fde363518c12a5eeab8f80794dce45fd258ac10b748cc655c442256e2fcf792bc4a797e2c455a2ebfa48f10a95596f2d4ab447e96e17f298bc06071d1e63c5015f8a33cda248c85976a310b78982f33b87ccc48bc643e57651c94525821468b9e6b18c89f10ba4a32f378b145892a3cd5627c98a448b9e7491229551b465a2b4d10e695266bf0c52b50e202c5344912b5563e4c113e488c180b456e2fc9c93980922d12b616a38f8f12c492a9280a8c0d67978ab496848cb52a4b54913b0151b448b8d10f296bc4998d6c155afe0727))
(k 9 14 0xa3879ee2aca38f831a7cab88843e16f120278c7c3dde280c0c28e1620c635b84563e879ee3f55c455a2462252f114044e56220641a034f51b058a1470f1466910f51898a0eb72ad2b2d0b73150b2550151c7c17d0151896c1d2b036885895651c347c9e2ad086b054678b144550d23a9551b44608a3788bb2ac98a8c5d8b7519569568cb41f2ad1e2c52170116e55a164a90b80b45471f08dc8cf9808609e280a8d8a1294752d4aaac5ba02a368c0e4e910d17e9e2454f1439463c60e16f393f51527296bc43d8895bb063e3c48725a88a7c7893e30459856982575190ef1858c9344b1bc4c15bc7e960ab2c8992253ec1324264d13063efd0c9428a7494952d45396a554b4c18f9631324acb62ef15f885a2e4ad6a22f1f56bc42871723e88c8d3e132215129f5fb044197e2465f5d95a5249513e835bb45ee23e7b182b71829f222325013460611f2ae22a9246d17e92d45c96a464b5671f78a5447915192608c178c2c88992255a226582406ea404c1324a5bc6167b2628a83c9928960ade3ea3068cb62e4047914ec18f83eb043063ed18a92d14e5a92a96a2a58d2d5992560c7de2495011e2649829f0c183aae06bf1233d93e27d562b44ee17317885596f4916e559e25a8f140e4a892529c8a3a488988a070d11f40d562ac8fadcf21444f98c44aae22c560bde3a9b))))))
(br 121
(br 95
(br 122
(k 7 12 0x96c648690343686294850f6276ad9ad2e791febb8cc848598a2176910b2ee62618b838d0e4222ebb10fada164bd379da5e3309252878216491e693170f30743e5a25aa52744352e7990b445988d839434661e11ab324b0f669174640f661478791c52ead053cecab2630b36898c2d9a950f656d2e2be0e23281598bb336628d84b249a897a7685d263a87a124343ccd45293a4fd0e42c1)
(br 140
(k 9 14 0x8a9fa25645e0f577891796858bf4f11e287cb63a2d224cc31521f2112d27642d125a978b38794983bc676a5058c86b6a1935a592195898a2efd06b2cc2ce5e9a9f424d3b31adc86ae059d6e5e854ad15256fd05b97a56f1a4858c5434a62528a52cc932a89d648790ee9d68c844b9514c838a4d4a1065da64a528cce28c90a94f2f19d8b328c3bac4519325894b4ec598d649cad4af196bfc256f1ab9491624cb1499965434859774997a6e1153c65f57959249992f0f498c516250e430f968b121ca506b29c1f6b70f4b859a64ad2c4a5788adc3d76770b3275924c861588892cc97438b50f64ba0eb13983892e99089314f2388909c49530ac54a930f62c5062b425ac4e6134a70b67112a5693ac90b390a562261ab14b8ff5243d9fe711fe95132a75d84bac43ea6459692a529295a55e2699dc244ed2a8a859c8602164849fa2ce427d04ecf6618483d984818aab592484850a590d2c184fb15588a1aac2947b7fd2c97c2c2b7218787b04a96d02b37f8b31ee1683cede2af)
(k 9 15 0x8191598b04569fe66b2494a4a184851a662262a4c55257f9314959a2b494b1462c955ef10fe469491374ac969d8f11c4e612d3b1ce93030f13dabd5a1cd3b0bb9d9a6621773b0e693137258e69dc0c2c5264692aaf62c24578f21e6a21e4af85858abc3c83dd0d0b57c8592252a4846d25299d88ad2434a3662a521608d6483ea36932111a62ca676af1314854e3144ee423da3692ff60898a64264899db042b47d17699a889088330a6426495308ee29ea2b114a4ca6ac19d9fc247218195e2bf21185922072b11226852a4c7b9b8a341ced828d131309412826d26e48e9279588aea06992242bc87418a59ba3582c584c344a443d0394b0481a1f2d2062361a4c4498853d90f3b85c844ee0e47616f152881c9429e1ac1095264a592bc4fd21a16649d7cfd95c85fed10a4c2c8ba168ebc41824485f9bd263afd52917475217f90b1925250b45d12fd66895a165d9e2a521c959cccd24295885a1c97a56732490b66a4e123c5090ab84832a649578cd4589e2c5246fd08bcd52f78c2d5e0c529ebb978c59595f1d137858c5248c92049d23a95a9497a6e2ee4695a66a3090897e859cbd3785b360701)))
(br 104
(k 9 14 0x1e220f0f3c67696854957078190f40d2b0ab78c0421e4b992bb9792b0793a4486a0e1394861b3b8784e6770f086a1f3b59c86320f6b121ea74ac87a5b074b849a5b2143c59c0d56206879194ad37859ee8f12735a16879eea713f85a1eb313b4593f2929da2c55cb52a4949dca5ef0778a9425efd8c919232f1858859eef18390b41d0d21a838972cdfa87c650a1671912f59c2d0f10b2ee5e2a5ef079692b0975d9570721e0ff3790821d52c997ace06c31195889340d520973494b190953f5218cd24879923f44c4d252c86333b53856c6424e4a14a8b8ccbc92845d2e32958391940c0a742b0c4ba1e32fd24a8cc3c8ca1e3f4a964ac44ad1a4961e2a5014ade25444cbf495aa592097d449d46d0b5b4ac1dcfa5282951765534d33b8cc8566ff26e23caf9ac35ace0e1633726e5992918341095378bf2d83c0c40c54c366f215584952d54c1c9692d10f2554acc435522a5671b64856d672d146c1162478b124e96aae0e791072ce5ac918a548952949fa6ea9478c118b5b5382ed3b46e9ea324a8759ce45494e23423487ada86a959c861ef5)
(br 98
(k 9 14 0x2cd462ec95176f783c244a445c1cf560859abc24541ad96653923224b3272c141cec16279458389e57707122608c15190720d62f584c3c132fd80840d4a57c050709bce60687bd58221e9340caf163011821f4891e562f515e40c879ccaf5887340caf7bc1e12ab098a03094c92d06d1e55618443caf36ce50709106fd588424af83887a1d66ab0af5984b4d2ff2bdfa0b3a898459ac6128354c642cd5e257278583ca9452a5453a0657a44117499194595ac61210195c9c47847cadfa87cec93a5e113354990f1373da568f9d847a94b396c243d94e20566af0a5498b1538a327696ac566ff8c8a92c425727969298189309649cbc256528c8fe76a514a4a8a92ccd21ee714dc5d9562ccd295968734ec43e76b117695a6b2f499014dc47a6a4ee5a9581c24598955d94b256359bd26ff09aa4af707992d2cf62c4951267b9e516466162169555abe0ef1)
(br 89
(k 9 16 0x15e61b24c14248c93b528c923309232f17fac43247f2341a5771918657aa612276a506984a5aff11685abde2951316492d4a44acc44ac95e2cd15e544af87a3625e81b0c3b8a58c93f95bfc46a32af908ff115485ff195891540c8cc842a52181b0c548b52a642af64864a064e61e4ae42ff07790a06c306597843e9e8d51843d1a649f642af60887a326125640c9da06619b854c6c30c661e8709dd3d1a304a98799253e32a311998820e764ee1e6195f41548a926e8d277311864eca0c0d0e71648992a49ba1e8d60cbc7fa6e8790f3049da0657b268623495176998c8559c5230879daa3372870f10f38c65532108b648c93f86486d87a1ca55487fa1e15b87ade839d98412f3b879b632b184c34256872332f84885cfc485932f668f1465fe1217fc642250e668cd42ad4484a324c95669fec908721649b367e4851948dfef1ab87fc8c7f99ac92d5191565a84bbfe330922e3356a64861cbe32fd112849860ff1766921257197fbc6923c4978a09932f43c24789122568dcbca325592cd07f42e6e2244ab265ec38188ba0e232909be16f12361e2ad5199ac957c043fe425887f2930b186a922582304a955825e5f091fe9092f84ac415141cbe124bcada36958a79d92e41bfe42a98c866a0428d03190ab9293912b0d25e9da7319ad87ba1c848692d42e1205fada5c4e90a54a0e32b112653a164b53948552c18791913960c348cbfd012522528d6692f6091b4952954c0c2364a4b44088154c96722a2a98cc3c20546232a7a056220487a1c3aa9c28e2e8ca0d52030cbeb60d62ba04419869ea33351a57451404a921ecd4ac2592f5)
(k 9 15 0x25d630915664b0452852c9ca5bfd624252af11193c4b1529fe8512125ef15291b41c5a8e642cabcad2e42de32f8494353c3c4c9609f45aa44292b15a92178a964e2d4a5a56f17fa4c23691ce432c9d6a0fa1f64eb1648256862560f4b42de2af242183212c612047a5e12b101ae5e47c2486c852ea98c92112fad92a8ca42a92422a52784ac44d6122a5398690d90b061e43486aa428cb198b049c95260c3c4689130546153071279491e6d4a898c2d192a4256632758c2592f51867f81e65697848c33fc30e5e4de7f0b24693c25e210b1ee86f1578ab20c5a90b78a3e063244b9195d91512a972a507090b13dc5461b0f163190b13dcf639b2408f8ca5d622ac58a5cbb3c95349848f708392cfc2ec85c9cf222dfe1e48b3dd864dc7b9c61349789dc27461ad6020f794a945d8549adeec37888f1772f1e2648a89fd56b126e08f39c8cf1a4bde130309184a0220c7b6484a9ee8b1ee7b42de2af838794649083cc8632b10b1838910f293ac66e29c8323c4bc8f4bac6324bc83d0453c845391941ac61f09107a8853a5e4220c8912b29e42978caa441ea220ca721e93a3c20e6e4bc8f95a5c1ed1e4b92b0784b25eaad)))))
(br 129
(br 104
(br 95
(k 8 12 0x242948ab93893aae1e182ab80a941fb074e84c92aab878435159ba4a9920e1ac3ca6e4a9d64852a82ab136505574580abc22a3160f3b49a160831f60e9d25499558c51124cc2c85acc1fcc59da169307f4c912ab528c14544a8793c4ea92c7c8f8c192c5d371d21e41cb36491717623557073e4f245cb3296422cc4ed265d92d4a5570711710e55c3e5af94e849cec4050e21e2e9b24a8ea5b0b13aab60bd4958496870b0c246cad66292495331d11b2b09957b253612e27567213d50d1363e4b34ec9576ff)
(br 85
(k 8 13 0x3dd143e61e8689d2a642f54ac48501a792110e456427f115304799092aaf9ba6c7a808d2751bafc84fec39b851c6f1927f90b0cf5a78c3152f514a7aa1cb187acc1fd0f7a84ea0d5e474f115f123273598b2d127948a0aa4fd8e848c74f530e5a6f1293e98b0f1fa5498a2a4d6af4a83e87d4e9322a52aaf58c1c51d0748cee359234d92141ca323646e4251d144958228e9a7ca0f5927296c2c3e672a2bf58650441d3a41d324a907618a325521529dc4968249448cb69a24a80d060e4b5f26b9384dc8d07246454d6a32c4505394d830d932d83a563a242a0b045489112a799c941608792444a52217d4349d929596d34a28b12565b07019d1a23616870d62fa8e7221e9d1369196be5eb1f)
(k 9 14 0x8f49c4ae4247e721ef5f47e52c310d47c9ca432b4d895c8566ff13626cb320ebb6192b7f8c312a474f29b8f9270bb4889561c1c45e9e9588ba0e6e1e49524483162bb83bd4619364a8a312aa90954dadd231f96a5c406161ed0b8f89592b4de168f6187ca568f1ea23d87075d8839fe41deabb4189dd1c2a50ebb0875da5c3d90e07b54a1d8610b92c85fe4b52505dc9553217aa35670f13b2ed1e1071748c8e9ff4315e61cdd3652c548ff4cc856642d3715e97857c5e9e9ba6c61a3ab38089b30c3dcff4dc8c30c8f23b2f3fd36a91861868ecbcff4da9430e1e7face560d71d3e435a16a3121247257f85b48e3a9b1feb38f859a944ed26af1eec383bc43e55e3d4af518f96187cadd0b24c2a4fda5a16c33b83dabc2a5ea48dff2b418b12dcaf12a939eabb094a3ea94a8d6c38388695b370a961d3c21a91c866eaf0f54ad0d4b8c3919254362a123253d5f32f097a429d2ec8aa46a91155a55197d0e4a4861a48e56ff16e7f9392447944828d867eaa4969223cadd2e2743c91d4aaa4af23aa39184968a8ea8c579257fc862a3fc48a72f57cc7d36146992a49490e56824c8d979ac8fa568754b0c5265a0eb2523e10f5197ca45190f3910f3dcb552f51321ac92a1d525256208d4b9324295241cac469332590bfc4d84bcd6935492521ca34cabd66c9)))
(br 122
(k 9 16 0x979fe47921122f98faa47f91e20e3ec10a3485524256220e6b20c5ba6c8fa8d82c50a7a57215485b94f5dc2562256859d45ba0d82b3041e829d8091f41c83c2452c236be41c863ef94889148441cf24ad1f24e8fc1e83095892120eb123e83906c11522bcf714b216090958cdd8a2949ba3e83a4248c243360e47d130110121ccd0af27d23219b848b360e2a409e3cd4e425059a918fbe483824642809e66e3dd3e4852d092a94b23caa7411014e4f2f98fb05362a42a50996ac48fb0566ab1065489594a27576a95987928cab1568312b41c8428e839cacd8213a892d2839e4156c19cb149c90b44ace0223f39055c7d07210ab609013067220e42c5060cb45dc850630602b37cc3c5189d49859a74a52b67627d014d901858286bb529672103cc9cb3558a1a0f275dc256212726e3b492765189327d56475367913f0909b4f849ced0b2ae1ef903ccd5561558bccd2f2a7374d897d2d3785c0582bf12e7c8ab8388fbe50754897a2e959094366e1e42dca39ca44a90954bc2480b363f4d24a97a2e25e4b59b1725e6695f1b9b81c5232d0389e68248c24a0b363ef912f358489532f25eb3a3e959682a65230cf32f84881252912530166c1c7f925404935790e0895b953551e65e4bd1710144c7d46c14d8b127685c24559622769b15a4aaae1227cab66c1c669178495af901f6833b42d625187d2028555936c15f91b2545052a58cb45891746a024ac2447d264948ba051a24a94c052acd0a5c5d069295510e5199a4d40962a925e25f494b889518b10fa525129710b47d12a35b851a2536554589464d54b0566c9)
(br 98
(k 9 13 0x5296643cab54c841e4ab8e85257eff9092794b044dd2d6089125a948839c89b2ae92c110b2ae92b191c24242bf7f81573960c8caaafe12f92122aca4bfc26e6e1d69245d2941c258252529292ff0832c2959c83aa6caba4c2646292ab26aff2aa2945690655485d25367913626d06899cc25f2f1055aa6220a52ce1e1fe512cd3711d3fd367991aa64209d9532152aac28cbfa889b1665f8794da664212a9b25e834893b2ad632384852c245591e23d662348e9e5364750941c8c4253e26489214949e63abf077529222acbf4ae521073b14aab9cc3d830d15e59936558b326c8eaad7e4b4ab12e5f9662fd3655b044d8a52bd56a9888fd305f22ed2325aab15555976bf0bb2cc54656aaaae462a49122248d565a9509b4b89326d7e27c57ac495bdc5686795afd5737849790bbbccb42edf3250d62ec914a8792257f290f626e792fd3655894ab4919ee49a4676af2769592555c9c2fd762fd564acb31ee5fa6e6e2ec4f977352565d9222dd1717f3baacb52b0978c1c26c51966998e851a442cd46992c6120ee4d9e43ca47090425072341d5eb113657849946771ac9b52b05562ad2b1625197691156af87897a9aaba562648e9e5faa52bc2155e2569352b04588a8a93230f29b4cc257e2cca52167b12983a445184acf2a555c9c16e55a560e2567726cbf528a32fd824d49528d2245cab58c25e301)
(br 128
(k 9 14 0x47d36c929497c1c1073cc3c83ad5760771acf2f120e9155c9c257219189b1234da75922bc649329b5a91f23e9b78c7442d1e2831f41c47d36915588f41c07790c7d22f92256a47c8fa6c1e536b507cc7d3683a759225e9b0f28f41de2c32428f8f144810d4396f2f4dcdc64c7d2e11e8fbc54a47c95a3e832568f256a7a1a51a5e8fa6e4612378956b10f15d8c91924b9d4b74dcbe0f09099788ad648f1043ad65e8915ac908da1d6a08744ad58223643d2f60a249564d658623eab2d45789b2be3ef112a47c5bcbd362969b28d5ec98e8f916378ac43d82dc9bb199de246d6a890b595912518894d91b12fa8a371d16e4bd1f4dd8d2ac9668439373719a45de2336468f09b42e6eaf1563353615a4ab242ad124abc56e28a9cbc4a6cdc2c6732385c7c5893219a1374143a24995a96b16f2910ebb0952657694a6d932f84acc2be3a14a51966fd6688724e562cc7e90d93a9440992cd5d85790784cd441c57c7e3a66bf41ad46113550e63fc7c429124e9ae0f2755893aac42429ab340912cd97db44394a4dd562bca54986b5199413ab36682cd3255d1455d254d52cae162d4990a525cc14ae5e48cc18f84cbf551296c183c747c835a94f93c91f41cb305991a75921264fd4ca344b345293a2cd07147234c841cb34ab248386391a048966c2536bf)
(k 9 15 0x4b957093244acbb11796b259a45e12f10f15295e152c925586112f10f14683fbc52ac966c9464a22156cd157277889b2ec5daae121763e4f1305572713b498c13c44eb249555abc12aab78b34274cd64852cec558894fb35e2126c91131d60a6e4abf08e8c34ed4461c559213661aa6224444ed45f20c3389674524e6189b57d5418737186712ce8a49cc30b33f92735abeab111363dd565b87ba969b16f3b57a4e26cbb1ac5592f359374bd36f761c95e226c8d2d4ab282c93c4294389cd56bf02ec6b88ad65e48dee2ec38aad7e0e6ab588bf24f4d23e91a5697d15e34984ab4186b58899209b2ee832f15664bdc0e648d7d56b18488d95e1fe87841c755a550ad61a3b1b2be42a92c4486461c4ab25e2b6433714723548ab58c2455897c2506474ff15244b0e1ec109b2a642187218d8a915a2656a4755321578499f490b0c4d828e5e9b44c744be7212e4d9f642ff608b14849d9772f0c197a4258cdc484d236a544dc3990f415889497741979c612c959815e85132b5149529e642b108d2c55e2bc4bca3919e642c90874184d9565da5723908992822cc83a0e768d25592112ab2ec559235d9fd630912b7f8a499293146630af28d928d9d841c2421d4a4c949428fa44c9c20e128d5591d0fac985884a0c9f09790b9dd24b22ac9f44c743e91207318c6949ced1ac94db057f0d)))))
(br 123
(k 9 13 0x2d4f114944646bb1e2247090a526e46f13b84dc8e22ab246247092d5f224709445524c59226d0b2bca19571178b0c3259a3364a56860a3a64a166214a4d91a93223235d8ad494558f121460c45364747caec609e29b49cc6163247c824e971d609930b86afc2fcf128e162fc48e1227684c8de3075d92113695aa4132448f29b8eb050910f5194e579363e4529371123a9c8af26eae1dc8351c26471f087cedf24c52d788a9888c13c5234d8f121ef95780e2733b88ea555f2384c1d56c5086a9d921076497e9326c3c44b4f195afd37312565f9e249bfe1627c85bc485afc5fa1a4c48510a8310b2324e56ff5d9074a4538af4460e29e3f0f05dc8d0b83bc42bd4e435154a52d2173183891d6d4b0fd08d2dd7d4f1b8fb2586d1088a1268a3ca7858a5277072c49594e83aa420e5683b4576106d1618bb2428892120f1162aa44194e83ac49b9062722449f8887f10a1e6369f61a17374d90b53b05561494948ecc58208b9e5772d6892d84c2d7e41c26b394899a2a546a726227c87aa446952a79591b12d5bcee0ebb20e4351f41d062543061a94a62a78db0c23c86a9e724dc47b06122b45fa8c13797a4e768ba9cab98c2d92f5)
(br 89
(br 141
(k 7 12 0xa72ee9e0c687ad854c85f2f5090946bb4088795a21d76256a2f5549331910f24b1990b446882355295c852d7a87aa9c21d323d562bb0d1348b17aab6323d52b48c3d67247e121334d9099b1980a5c119959f28713695a3e8c9332111944b3602b504ac659a4651f2c4928428fa978fc85a250ca6c653119aaf1214292e25d9b1f8092d4e4809016091954cbc9c8b18c91980b35eac9)
(k 9 17 0x6691a4e92a2c43090abf4c90d119849e30141c162d18c8b18682be1255e431980d6d1617e344eb1d2b40855fd5eb6bdb242fe1256e43014d9194349c95a64a1f4315a64c1c8c92186a8c58d068781857e58c24f14855a20ea7030c257f1f649ee761845fa34309ec62a8c334b111a9584c1c292f14acb428c334b12f92b577e8c5909154861a09ac66af2180a0e855dc8c648a4afda225abf1621924bd7685a8a7ed18c90115319324918c927ea899280a1c8f9265450143a66332f1769f84396f194b52e15a9725592b111980b3464a024ec8ccb57666827719499198f984544c1349268db1afe1248d2d1fa3456ec914a6890e3469a4c8d12a499184649a2439328d3d8d15bc645a8d164854552f5192288d12a50e4ca344e92e6487b4c87b549de333f9085f9ec90b4492c1c4fd438c93f83d2462846a552583cb428abf848c5192959684b60e6b17e909eec71f78897c244e5631916a464b543c0449976628a8aa4c90771263d98563092129cb045bc861a21b3917e97c645b8f72168ced2d02751ad13067217625d9ab18c84bcbba8c643067297c85522a454a9c54aed92f587cac4386f4c84a94699919072131f0abc7e130124284a0e7acb44549f8ef2156977194b90d2326689990c056a48c909074bcec6892a40546996493112380a3309038aecc98cc544bd3b8cc843e4ea232992c576465253d49564cb57e1a31f1435f93f2bd5a12e5fcecaba4d771913b2922652b2d5d9155693112b2d64c1c485235199a4ad7e4851f4ad0e24690d5c5fc7d3301789252760e27797895a18a6c84f1628a1a5f3b68c6428a9fa735b50d0e07797d6c8ca5e66d0d5f01182689f2204a8ac6324953980bd61f0b))
(br 97
(k 8 11 0x47d1943c60bc4305091274ec844eb363e57b242428b28c79788f15783e4f2b507cd2d5f90b263e0919934d848af78cbe0ead1f260890be44ae42a98c8a91f2549822a4c195a9e1e1832b0a8aa4c14d8c13354f1b64bd41f3438c9493d6563f63e4550f256f108fc559214b1915f07789190a92b60ef13cd365e1398fb2453c3c8fa1e14632fd4a92346c85a36a7262499eb2b2624b8a59ec5b94e9764c7e42d1)
(br 93
(k 8 15 0x90bd40f7193c552c524216e3dc648cbf462a1b0f428974c4fd3c5267ab4403cc853248d5319232f16288dc640be4bc851b8c89723298b248d91a1478a4da27aa6c34646153192468c91934b467646c7c9a254c3c5491b66b25eaa719220e32788c91fb193c5a2136f162a5a0838c91564b44919238cb150a3c4c5498c97ac1c26262c260e43c19c7b919472103193641c1c4c9ee4651c2441946f18c898a54c513195c665a13191c6442d199090f4cc044c532456923f4909fa8ad4c98a2a7ec8e32d11a248c919f63249e024044ac65154b662c9429010f284c3443613070a4a9b2f4ee328089da6515868f183c2c465094b89dac484a9299528d12c4a690152a64f61330983cad261a264ccdeabf)
(k 9 16 0x12e9b64c7c15ec9a182b932970f6c98fa9c6484063ec94d847d5319272989314e5198fb254ef5101a7854c654e203198fb14788a93c4b14061e464b52964b8d6f18f9190ea48a02f183815e6b8f880d2e0ef16885a92e34501a6933192021f2757ac3c6690112ad13a932f153878cec4bd6287232238f1465128696a9920ea1c746293b0e28714a7c9825a91299a188713ba6a5e4b686992c8f97ac3c5294d1f2a6cbd0e0f30d2d51925f0943c515538fbc53301101608af688c1224af2d5e23442bda2f115f014c890a1f017c9d57e325233c4123a4ab50178b142bccd23291bc60212f191327ab249198262bc63ea715a18a56c65e21d58221f1943532434f564852d2390a4e295e34924ef514d2651990a1278c7e02bf518993442b533230916295a80a5c10f4b48602b5099809ea455211fa90a2b4b48da2c903cd2e3241c3ac7c55c3cd2cee48d5ead8084c5218f94b8cab52b2328491929b213cc058a16c2be432303bd0e0211b394c63f4b68bc49192620293a5909202f1998789d40f321869eac9296849e30151afd370b))))))))
(br 121
(br 95
(br 129
(br 128
(k 9 16 0xb31826b18291a6c2063abb4ac28c90b361621a91a94629faaf5d8c353d3b1832b19a5caeeae7706590859cc19099616545353f50b95a1c4347528536435768587eaed0bb385ca3a84a4d0b95a5c2744fb0494a82cd4d89fc2c52a747eabc2573f7ea16cd0b933656c13b8fd19a5ac2c42d9af15050e2e4c31e25a8a32e5429b27e78c2d2f1f16652a124252e30c4fd2eb91369aa17095a9092ac9b091a86435113690bf42ce4b0b668252cd2530933aac335093392e9b13b3589724624e433b4dd5c5c99a4d6132b60cdc858a5a9e53d3584a8c84a5cd60d74f5d8af13784a5d360aa9433f8ebf410244da63a216815cad48ebc4408892e67a4fe52cd10259d2e147673351219b3f4bd6709b689987aa3a66b063e9b135a7aeeae2d4c1099bc4b5528f19fc741433548582f50294c14692a40d548f5d8af1fca507fb9cfc4292946b0556544890f2a5358545693ca9457c8c8fb0536cd1550dac5a884cd4620d2f0b15599aeece2ed0b14a6b26d9b0932c5c326a22ac9b035cceaa8e86b2a27f91aee1228aaf30c4d87f5dc25e226b3313b9a8aaa6e3a6d60892a3f4506b2ed0236d4435881286a27f172102af1e2aa9ce66224b947cda1b49527a813fa6d9a28a84839d5d3e36a6c9d95711b5584cd56b07)
(k 9 16 0x136c11fef11ee172bb0234dab9a0abd925a8f7136b51ee4babc9d9764ecff57b2642252f707731652a529294c741f5362761464bceebe5dd249da6e9b90bfc2349da6cdab9608c12ec5a88d26d825da1c12a5cd7d369aa5c16d3b2e5824392b4bbfc1acab26e6611ac122a57d8283254a1ae6762e42e682c195bdc4ec9b9096227655a3452b149b60cde130d24a6197230c1fc9550b3450576668bb2829b5aae46685d9564dae4dac1949170e24ecfe3684db352a2bcc362ca4315763153b5787f099a28819da6d9b257883fabc3faec78b345d9e22ecb53c692ad1025889512a7f5d84dac56a092266839da342668d9da6d830d0715d89f4dc9b9b582c5126126b5958c10dacd5593550d762eca0b04cd2d4225ee50440b04cd2b9b536b984c1ca0aa207112b4183aec47d669184c98459a0ea194b359226ca1aee42247071674d94353e171712da78711244a9fe0ebb05586d4dcde4645d661368183b36124b49d88362836c1d374d82e536388fb358bc240bb4fd0ce220c7fa2f490ce4b8b7374dc8582f51fa47d3614b210978ea3e838529867f26e4af14e917276f7434619731f3d5461b4b343494a5a524b308da4c8d4390bd41e49d7a973075d92109b3161a83ca4ac8c5948c5a484bc7d174dc7411b2b9093786bfc0a362c5c51c76920a33fc5dc5e92143699ba6e42f50da5188d10e6d4d8a3574fd137418e89b94ae582d1))
(br 104
(k 9 14 0x1464b9e489a144c9433cbd489a76087a1c85ea9d10a4e8ae92e79099a1c85eb2d1fe8e9ea5c886a94ff0a5b4ab31305d9e44292e5da666a1fcbba1bd6422965d8bb43c4c0ff3b8698aa52e652c121e3fc43e3eb94b830e9626d2f191431311350c7c52e265cc5c89a330f5188bc74b9060d26ae8ba1e96c4c48c25d672f2db3112e938cbfd76fd13b42c9b216c310b22e9b42c4e4207b26d0b137e84c5fa4852d4dc4c434429933190bfcb95d8c33f4969fb310a530cbb2d296a6e272910b529867f8c326c24d32a50fabb89c853a43421e85cee4241c2361a83cee52a5049aed4648529528499412350a5d943214dc4c2ee624c61a0ee469ecbb14946ad29b90bfc23495a3f418688d26e52b960bdc839f60b32acfb133fc50b0c92a524ee32a5878c325a9293b9492d85a9452a6dee4751723a21ca594c3c2767f52936f760826642879fa4ee32ff11d43cfd12b99c6542c31013ec9dc3e32a51f63fd17509ee9b4b87755d173dcab9578f898cce2e4853102ba6663177ba6c0d7578ca163151942e3e55c85cb62e44d1f4949dc661e262314779dc4deea515729e3289a1618b137ba1ec35190b45c8bc743167e4b5324e898bdd3620e7ba4c4fd324ececfb1309914b4ed3b1949bfd76f1)
(br 89
(br 135
(k 8 12 0x3d41139099c38a5d6a4b50d1fe899eb2158c6425a90a1c96bfcf524248532af5d830cd4494f59ad052166b249a8bb629353160e4b457977350951935b57896d6d77218c846532af0c21de26bb8685dc84a0913282cd40b248cac5eb0926a14789ca5219e9132bc9a8bb1773583c258a2469692d8b94f28f139ac243fc85ea484176878996d44d5f290651763f9f49da266a2248d10b295058b0986b041f6252cd2be3f354867a11329628a32ec1fd428fa7462abe4a07d9769d7f82ecd243cec93848a161892a8430a555f350ce2953a1ff3d095abab73b57c8632f1)
(k 9 14 0x18285c2461bf442e1261bc4468a4a24a17e895c06164048bbc5f6cd10105ac1e7685b06122328730dfa2127d9097ab04c9089285fb0166d2c226a198889a6e1a14240642c10ce50a021f6a18ab259a4fc4fd9a4c992405823fc64b3543177e89932486a027ab0452602325eacd202ff042a64c1a4a5a7a8a4c042548d64bd59b17848358ae90c65131371f1098c91947d3619b3518a8ca4a3ed2566cb6971778a8c7a8a164850b26022432520e0fb293261ac18a864c4c25d43191358f90b9790b9fc05fa41c90bd40c28d9d9370d15a48626276614ac644ee3291897c650b2163da369701123103177a88d8ca1a4853b336260da992149d90b9f92fa5a3602c920e0fe4d92f41d1a62cee1a26d0b136857a8a5a1491a968d80b06121350ae49c86333b0fe1fd364051985c5c7ea32628cea3897102206c7174d9014540ef7b62cfe761335912180b2496d26171f0409354cc04ad3168a4d52926b195a84d47b4552d85cfc92d2cff0778abc8089512b016490d1fe86a43191f60af46a661ac123286b262a0c989a322632113260d26032f0b18c8cd2bc57d5e03177e94914991a830108725cb1a4a431910e57a770d24621c9748ca4a433b8c8a3cee1aff20252e1a3344d6964fe47011622db2f48c930d46692968771fc9a92a4c9636d1214c9821fd62657ac5c8ba6a124851828da495112ac91364991ac13f9015ac1e1251c8985acd443c86333b22634a5a94929929194a525102af25a8ca522564a69a484e96b3b24a692be6b0719a529351024cc955e254649332596c5de2bb))
(br 79
(k 9 13 0x23eab3ec78a12435358c97222e284f19ac65f6b50fd78b34314b93d5215587acd50d484b6c105cbee322e612424b91fe7aa1243d7335609211eb094059a28461a13011fe61bec8ea1261a1f197894b172509e32b26e8b830e3aa147e570117261bedfa970c13c61e17280b343d4b99a98ac107d1862fa1f358c98af1ab9011fe87c650d0f18c9fb1f08fae5fa609e2fb4b8668cd4cc247eae42928f9f44b51240a9632292a5264a4a25fa62bc447cf55591f7db062ea31070a16697222a4296d3713172215370d6089b09b86b064223e9585b89a6cc578860947313150f0fd1125c96e62cd13642c1c2349b60c3612f70c17e9e225d2f24291a1a89cfe121825cc4dee40443d0d485498cac4808469217bd250986b050a46441e6a8c9e48ca1244c879ff1990ac4486021ef494261ac11198a9334be1211597a1e9721f079aae52630441d2a62bc483c244c64208152bc487ac62f199684c9218cc3c162a525c3890ac18b89aae425e32b10e2c187c25eabb)
(br 74
(k 9 15 0xaf276322331364c8426c2ee270b03eaee26c990bdc42887a833b8689dcc5074e886c04466ce4668648d3f86c843684ba0e8bc650b30ae47aa028c8ab26e2e26c4284bcecdb1986ac55e3d47aa744ce3225e98a6749262f58b90b50d19909248389741e828090748c83c64c2428ff14a3da1af790cec287217a84bc86321734128721172589848586c3d770911917284c043fd1350c85462431308525e2f1908525e2f015789695f233dc3fe32b1172405194b563175dbf4286028485cc25ee1faab4c47a89b28cbb41cf598c24246af11f51a24a17ec062e50d3109b2acbb918f6f513f2bdfa85a8428531519175d88bc2e02c990b3409d5dcc65e7f8a32be3e10b66c7e7e28ea32ecaf2ae5dcc45dcfc13a7d26e624fd4352bde2612d9d9fea51fe4b977318c89b26a4da16cd2662669f9ee168c91d334ff7e93697958ab1ee9b0f755b34859369721255d9a26cfb4b94923262cb54a1094dd5cf798a8c3dd9a8489729436c1c4b99221c7f4ccc65abb2167e9296294b525293f52d8c9194b87f83abe2ef1)
(k 9 14 0x3043c6327a8f12d4f585a5c274b68fbdc629152327aa030913f8098af185abc0f2a14b8c52e4f5608b966848d93014545c8b966866ae66709101b489ada6aef15792142462bc5ee9b0f50a578c66127b884bd4849e30106b848ff4252d12d35a95e319a58305ea40499bd59b0909a90998c06ae23f0199bc44c5e2f74d85295e4dbc426caf78c0478898bc5ef130cd30612f5858a591996bc5f6a3202294973044260262a16921cc3e98a6324af124a84a431310f17333848a525de3191e301578c90ff4b8f143d4b191e2c596aec0b9286a21ed5f195a857c642be326487912e36836d9e32af5caee2a262c92d42eca1a16af64c85ee0b931cec0a73990f5cd2c4bcad26232971fc8d1ee53a8c518e64bae676b51365894a9d85cc1c9749aec4b88d0a7a0a6629e6a633d93550c529fc64a35762267f09f9ed928d12e48d15539ee29cb98398e761321b573330a73692e7b8b983ced36af0c59d8a525c879ec91a1eab04b5292e29cf73dced5e0973fac414b0f8c91ab95d9de121925c90b3143c324851363e88d5ca4e62f707bc4d5e1373b10f52c7caf4c87d4c5923fc578fa26e634dbde927ac842e55e4ed0f5393b44d461130f22653cecfe126a31761ecfa41abd1a266af0b9579769988d2bf417bced370913b9f83fa34972762258aa3a59354bc9a98a46cfd76234c52522ae127f12928f0955a144ee12a8a5c2965229e125caee1e284a3296af15e5288344e9642513559fc5585dabd9228489aacbb90a345194a4752b4de12c57b9dd830d))))))
(br 97
(br 123
(k 8 12 0x10f152c903b8d64d9532581bc450a3e2ec94a12ab26e9b818a9304c914160c7c2ae0e087a0ad5370311525d525749f0ef296096aa186ae425b1321f078491341d0308fce55284c35920929dc92cd60ea90a992c0de2c5083a1a41e52a904dca61ac107f9ed532111310b48c1d532d50830542a725a252c150c4c2865296c1d1f8782427b46d4f1f1761073f5485dc854f1341d9243d03182495522a4a4ca50a14b2121f295093f2524fd527f1529f96c4c2a4bb96845aa4bb92c1de2d1)
(br 131
(k 8 12 0x1722cc509f6b96087da859b150b54585acbc953352e0f54fcd50d5d8ad192c52cc9fa5e99c355f0905aab3274cd42284c59a84ba84459765095ead12f9a8779f8774d55ec5548cd21c66a5c45a16af599192664b9772f1771368bc460a12788509668b172ab3ecbb5487da845698aaf08d5da9c3c5167dacc5c9761eaab1eabb8487da85e29f9a8a92d457c2443b061a3ec94a2c4d45550f2949542f125a4b5eabb68c3c608a95088fa1ea9599a221ec121ea95c8b540459a02c10ad2be4af19e847d2e9b1927896b2b11e21a47936b94baee5e18a54b44245562cd93094a8a120278acd9b03)
(k 9 13 0x2331b15268a8c9390d4854128459b24fb8db0444ca780881bd51921a818973f4cd59b24649424b4c97ab046091b59859b2607018fabc8f8f1628bb172c17a825a7acdd06c168844d8266cdc9b8f53fa3f1b0fe33aad66304f11761fd2760b45f6232a1304c50a17a8a122c284c18fc6c305eb0b43acd5e30503106f50c141b4440c9520d7268c7c8f88dc7e1a4650b23685c7deab31193d552304f1465663061a4b51f13f4a92d7aaec5c91d3cb04f168bed2e22afb21260bd460a7c579e260acc2cc50aa583211522cd5e142af1671f021627099a93948552f560c34142f159886a844bc7c9a9699c8b4942a990bd582d153c3c43d09869662eda23c60644c345e27d9dc22de21a27aa2cfb878f581cdc256f1628c168850bc468b05f7274f8f114240d9260bd484903649e2c513a5092a22c4654278c6ceeb357887b04950712555260c84455428f92b81ae41199099b1b59c042cc8fb260616640d372f28c4d967216091f4042cd532166bd48f92b47cf223efd4ab445d8d121f2f28d82152a1345e24059afb4b80f64b966a98c89743da2fd1a2579eabb10d3d61e435f622a90a1f0d64b048d976578d651bc54eff)))
(br 131
(br 104
(k 7 10 0x89ca519232692144891989cb427cf2495354e84f9e58296bd41ea5c9e61e14143aa448cb5561492565af51231d2aa123234b4d7274bc0c4b9922e61ef714543c7d244ee27d262465a21c972cc8ca4dfef1)
(br 129
(k 8 12 0x24709589829715ec921280884c052e4056a424336470119b257884abd443d0e66abd92b30489632384823c7f84c8cb58085155f2903cd155f2514991c25e2ad0ab84a021227babd9221ea2abc7b9294b52b0978b149a892a3d529987d23e4e42515a1855bdc9f21c97a4e975a8af21226c5f8aa5d922cca287aa3466b253659abca888696a9b84a7c5488d66823479979ef450812552e3ca46120f2584e23dc256a8f918ac887a8ca61eb9)
(k 9 14 0x3ec9715e3fb245ca02b50549fe4648d194b9232972f5ac24a5814b234fd2cee23c1fe46ff348970c92a64b4b07d2059a1fd2b2357bc45a9f62bde23242450f6492d55c249683bcec3babe4af1628b50af08db6a3e530f3ed723ecb53244056b090478983f93162c4e5a948650694387f5799a8d92bc4928af7892d84a530f59cfc21285212f55387ab0443d8255c2484bc58a0f257c542d50f4991943d5e2270f7ac25722b48c9f6b90c508d57ae6522e6330f3dc7a9720fe48b15925a95111eb95587aab414f5164956c508d1e55e7aae61f090773fc494f22ad2aaf62bc5521f65aae45cb24c107f9192e48d92404b95ac2416a875485ac64579eb095c8899727a8c53d51984a1ccd648b960c3c3fc9b4a9090979dbfc8cc3d0e23292d2d0f0fe87a555e1932521e57a559af159cd448cab25c3f8b999a325ad242549162cb42a4fe4884dc8d2e2bc6294e7f4b55608f4aa445492a7f64bd612514849095395b4b2635707f9292a23c9f62cb44a92544c80b342a4fe955989748d5a4d52d12b232264aaad8aaf78c5c2a421c21e76a98cae6a217329608b53242e6530f7b858acc324c1192b159a4c30592af079478794f85f1ee714b826a6da0b2458c655eb98a89792b230f53f8f548a329714e2bcf5488c52e457a5666ab27e314b9498a7122b957891a969112a7f7ab242e526b51661c43b90a9514d56c4692f513bae442a9e761669525e43a9c544ba3247930ae55e7ac3e130d)))
(br 125
(k 7 11 0xcad10c1689dc9fbc5150c92e452c04c17e9e2a72323c58a245a32d3d478a32182c53465a32458c6445d27608b924f394bb45eb0f1728c9523c66a869196886093f599275cc548aa32f1a484abc4a3a2f1908745de2c5968cd0c19c939688b18cc3deaff)
(br 137
(k 9 14 0x282ab465723258aa91928c9ea56c840b559c2468bc6923465a157097a919116608b348c42aacb5849e34912124646294c155992f5538b31017e8a726c52d3f2dace1323172ab1362e5162e4c5408da1eaa7608abbf52159b2491923568a53058a4a52d1162049fa3c772dc8d66f157c5c7e82cd4ed145632465015a9211731522e908a768bf59229c90a6c90c6496a7e14f4da332d8bb1459859a1d26d178bfc1de423d4368f66088cabcf547884982f54fcd42a55e7a8c107b3066b093bc357221278cfd0d27d8a212b9324f11729f21a7aa523150d3d61220632264c92a454bd64278a1d661662cd5eb930460bd4608772bcf584c34304a97ac854e11a48532b32322ce5a2cd417a87b2cc0f2f5a09e2c13ba7c46929305213490a30459c85eaa768c3c475253b8c90c142646af8b8c912954c3e1a3042bd5687c2498b241372d8bbc58a3fc9f14e15290a528d3bc3c2430f3b8c53f4be21e7753b244fc1ed53254a49f93f313b93f2629f498314be9f96bc5a2f7)
(k 9 14 0x206f5434d120646491c055e7ac5c1094555eb986909324849099f90991ae5ea68c3c87887ae5a2f70f1628f1689ea1e2c121a809eb235792e40d012070d0fd9199278b45fe3c50d7ba6c3c62e232424c1296f1a48c929660bc4287237892e9557c5e023dc235730f21e8512e8791525f094843050f0f12260bdd92af868234978cbf4f743c7b8305730d879dc3fe3287a15a20a3485190a95192ac98bc2412348c36122730d6089cd6cc1689192a6430f7aa9c1fab914f8cc26922068d2d52d3c4475fa968854b613194f84ca7c8ca5c53e12c97a866c0486a02971fb19101212f54390166b2452c950eecd80bc55e34484c04689eaa725e06953a8e1245dfa28e54abc3795268a1c549a2a790c6490a02b50cd578cd27e8f8b890ced1b23640481c344295f19979bd0e48497a42af3d54ec910e12a43a0443b46322333b48c486cf1780bc48489b34636137233c64224309869217a8d12e53d21c951e2849fab10fa348a7849eb218ca5dfe10eff1e2204f18b8438879dbfcb968c641a290a64909a2a9324adc65fe07753cee1225d3b40d722e4a9084a050ec919254c842e50ec157c3415b4394f215497225a870a94394f216888da3296a4a87182a7648adb4490963194bbd61eb3))))))
(br 123
(br 95
(br 104
(k 9 15 0x2168278bfd170f64e833a7d834714216e8516e9313e2475733a85832b22e4592122a42b04f1958753c452a7457b25270b02ca952342cff4e8a52e4ff1217f96e9b608af13a50d5e8b64c0c3d464a4c9b4e888ae44ed0b5ccac9890324d724ad1f44c8aa232307398c5d3e9b60bec7d885a544a9d44a494a55170f1153f490b150b42b255e2bc579d4898d6459f69f1f2a0a6a92916859f694c3c4d4fd898d62aea19fa6f17c7d45a167db253ac325a788a0a15150b4cc616f1898296e24c8c5264b945c4c619ea22a78a9488a2ac344860bd5323051525a88bf572fb4f89a9f24ca5250c42ade77131869d9358ba52fb1eb0b878456163c442a84f71309dc4c36bec98c2e2a44cfb7eae41b47b8987b85bd44c50d459317d896a623e6d6afc4c98a6afb3190d12a2246543531112c545c4c868b98abee9a44c2dc8d89a2c8a9e2fb94b0d92a31927e9323f5260fd98a4d3a2524c9ec935183da653e48c7892396c5c519270b103378f1304791214ca153e49c4d3645c3168b2342d0d0fd9188b85c1c27491a64de2427ea64f649c4d5e45c368f71342d0f099858978ba1e7920613e3da5428679a4ac4628da44eae1b6869991c8444d3e206978b92550c8d26c4fd25292629694390a6646266169d0794f93a22685d0d310c526e47214cb05ea292fd0fb2122a1ee424858b1322655e46f50c9266430d08f4e834a3cc5a48f118b457c84798b233c5332514922ac942890c8dea4ad1349cc5fe48d171470b1038b9037f8a326ca1a0696a66160c69b27c85a76933cc54147271470b256928ff48d1798a6d0229a7ada49b1254c6d30b4c840cda9b46b041f6928884f51b1191a5642cfb21691c1d13968933fd23036cb5330b98bf572bb)
(br 125
(k 9 13 0x2066d8a9fa0559b607153f57614249a2d6a3f48bb3461895a3a814988e976638b893435174fad662b91762e4998b5a8c744c972bb8688a94786844a862e9b132f5039a354247526b94f90f2ec2ed4a23b2516e26d56b936c0e52c109f40c81ae62a3f5764c4fd206c34e816e9336c3451a1a29c51c5e62f56088ac0c050bd517438bcc59ac90f58793e2ed622ec1e5ea9f608cd26c730c666a2c50e1e5a9fabb13e7aa8d7216a60ae461972ad096c5d235caec13e794d98a5b8b558899adcc56086696a60a6c66982b75cc760644c509131d08ec1ea2b90c63b93b81a665d9134c455ccd3ec186c44668cd87a1626c43d87354f84959a4d98c294ab6693b515434d9cc4d9114b57625a8e8cd92a24474c9669373145c4c938bb4d92518a9f2554aa38b92b2ed2925311038b067b1d18241c2063ac14d86d23a4fa744f95aa3286a2aed4a0c15596f1d22ebb66844c9d3f61c9606f1)
(br 134
(k 9 13 0x15685976b112e4c44c52ac32ec4babcdac91035c8204a145c4d0b7c846916c30da90c0d0b648a12e42ac579428b8993b81a16c9518812c42c55ec90dab95dc541624cb25563fd1d3260608b46b258632410b6b4f9214a485879312771564c4c4549712f4164c0d460a39dd042873b95c3d770913e14b2122c4752641c2cbb2229b5890324226e631305ba0c9b81976b18482861e52c50c55365dc4c4189b9bc2c49d1643d1226c8b5087585b0df22564fa6c88a824f9ff031114da4ebb09fa190328511459034db0c24c6f4aea245424e0f4b98a230b5cad464a2a22b0f27cf622f1d4ac428b510a6d16e969f4d8c924eae9b452e6a3264e771369f5592b3241329328e3a4554b418af264a364a06160aba0c2485a0c8396e1569b2de831d2125ca562564cbfd3626cb955a7c2bc55236768587d5b8ff2dd0b51889085a64b7369f556c98183fd373b13b7f9564fc4c5c89b316432b28624c9f1ee2644eae0b97cc2c1eb43b4aaf1336d2c849727f8c589c3d76c1)
(br 122
(k 8 12 0x5d8ab878cd89b2489899176b11764db0647090cd888668cd64cc4b18489b608a14444d8c951c2432612c1898558c1418409830f26260b25470985888ae498b24a1a2643ca391c244453191b0577170a38983d84f9ee87235d91313694c8d4227457c4c2968613749213310c62653e3dd0e46bb5880a142a6d3f1318a26646bb60c845d99a2ec97293239089dd241e4a1a65369f05913f43a0aed825051748ca0b044e94a264b14bab425e4258860cee8241e46bb8491320e142ab60c74579464b9422859b29040ae54647ca3918bb8393747d2e49cb72873560c259303)
(br 137
(br 124
(k 9 14 0x12b0a13c6564aceb0b131494a1ab4a14e95e142b53d8509d616c30a2a961b57262942c12d53e3144f8cea133440d4b3c64a3c66252d429d1722e542b595a6c569251e2ad3e92b326622249b21e569f54230c64cc4b96687d25687ae4468fa52b14aea85822e4c5142c957aac1f64a4acf112178b26624c46490324de27d568559f49b0ce56a1ec35089b4ac98ab44d986a110940a224ad424ae62b95a864ae4ad10264b1456992a157840943a0a22b90ab3b8a2aaec949cc59a8b18a8a8b7315e20f6a149d1513d4c61662bc4ea314629728b1125caad3e44450c5430d169d95614331858890b69f62bc55a4c4569214a890a548962831a2c6150b0c22c815088d62abc7ea2ab9648909fa2dde33d242485e2c587a8c5289f2052a5686f27c94a4d723c4579353f59a951e2ad10b3f43bb05119189f13e55c9e82b9478f10939090b26de2669fa952b4a284fa167724d9a216469dc938484ca4dfab998820606a5081608a5789a40f6c14692a1bc7b40abd8abb)
(k 9 15 0x5d9e5627d1094c992325860f2f115ec93eab42b499788289767d5885354355cb74e9f593311326497614710b23a4b255ec513626cc3136619663a87894b0d5a08557861275872313b3115f1564a843f5761fb313259a2ac9b0ab24e62cd2ee1213398c2cc515798a6de230c559922ad432314278836aacc364cc42c4a1458ab52abc508990f24ca95e20da16e31cc4c542b0d92a3156498f614a2869998c2c9b315e24941ee87490a526e5b3158855858a14f6499f592bb90a547e84b5fabb2d4c922a524a17eb066226cc578855d1c62c8e1210aa133428d86142ab2d33166b241923e912cd988a33058b099a8c92ac26d42b513264a8c10ac507b4c8f2a14db0450d362c4c9136993e8c13249962aee429f0da4494a32478a955e14af11425c8ab9b59331669822e44e93ea1304274b5888c5849112229f60d2c88888a7d8285098a7e1227e22cd18a989318e9494c53ef14d89f28442e4eb93049885cd253193b2427e4a216a5568ad27cc962842cfa34d1c85c74c998bc5464a498c24588c564c8511062b26422e41f64296b26622164dcc4c5789b4409624c5115c9254c4c578a942e4c52b85cc453ec15dc5c212b951888ae478a859a11149572ab26a928c590a6d8244521156225170912983862a8d4af1568458f12e4c155adc41e222864228de217292c7ca160a6cc58e89aaacc52dc315e260bfe5615a4864ab10ab3fcfac11419389fa1ae44ed434dbc4102a578b15763c478b34519154e845c550766982a116e57946ad19a84a2ab90a378b159303))
(k 8 13 0xf92bc7cb045195e2bdf309109212c12bd563c460c25370312140d923f5f2c319a5d8c96182859a142cd4aaac4250a3f4f142526424934faee56142c10c95cb34af1263147114a6915631abe46bb0334b996c44af418508bb57a64ab9185a97664c9c2e65a78cad270b13645850a2e525584b4ea4f22e16c37c85aa3a9b16a4a9424255a2ec7ca745dbc436b064a30450d02b55ca4c0da5aae5165d84cb04b54da7c334b94588eced36b719a27592315762bccd21266ae516137628cd2e64e494f88ea129d266cd4a9094747c92747582335e3251760fb516691d60ae478a12c536aac8e85cc744ab25562471d4db0e0707))))))
(br 97
(br 104
(br 125
(k 9 14 0xa321a9889cc0e2a7f0b925576648b75295a0f2bb1723c5123cdc48ace4455125db253e28c3f6721e4692e5769712a12aa323e9b81adca34d1275b9274f9158f84563e9f9a8bb23e9f88887cb44f844b04915bcc51fa98b716e7f1ea4565a9f47e9a03f93f4993c54508bb30464a14915bcc441d1554cd6be21a88ce50f9798c5251f7e89caa61a13f4b8a93f8449732748d3f4916e4b9414e5494fc7c5496e3fc0e2a7505dc4d0f9687743c98c4c54c7dfa2a61a2b43f65e96aec3c95a9d2723f63e40c585073f96aa6220a1af98c5688354cfc2e65a8f8fd2a6229f23f038aa1c818878be9d5d91317cb95190f40c23f0348a1f0710640d1f489464f56d87cfd5207a9d5526d28c5c95251ce49692f81a3e9113a28d2a26d72bb12d4451f54c3d2e1114192287a94ad172878f156992a311143d2e20d0f6082f9eb0d4450f9f93f40e2aa93f8a90bb97a1e97292c159c8f91fafa5e0fea925e87a3e97a998c518fe26c51a8a5f978c18fc0d6f29)
(br 100
(k 8 14 0x15e7aa9c3d8a9455033584bc842a457abe91a0c5454a7e371f0f627c47d524f95e532522766213a549fb594c4913d66aa78da161314fc6c579314fc8d0f5dc1c859273f449d153191b27a854e1166f27c12a6f57d6e5f1dc37824542638a9e2a751843bf426a7b43cb4a4a831508baf87b22e9a21e7b43c848d90f3d90f45ca55207d4e86f27e5f43d52871eaa72463e49697d0e9f5d87e857d0a43bf5f33506b42e0e536472d24e4d5f22a4a121a91a0943152a723ead10aa1a4c54418a720ca18a8ab851a1a2c5d8f62a5174d91c848aa4e28441a456e46c418eebb0918aa2cac9ea0d6a120d227b54ca55f13)
(k 9 15 0x8dc1c8188a8a71b4fc7c22683aed4e484a24fd1f949034447e8ea4893e4c4c53f577070f61d5371f4bc8c49483839073e48fa0e21cf589aa53e2a49b1447e936f90f55493729918a7236488916288324616af136a3831c6c9b4fb04069458f68312e435114fa6e6644c4d83ad1cf68dd644d8ff0ea7ba3bd64241d0d0eb150f72122644d164dca522a99ba844395e27e361f294abc46942a9458c55d91b1528d828682a989a2c899234baec0c6971529f8d976538394b42c5dc1c5ba0e3e529a5854bd490a52af5dc4d063d47aaed0b23e1eb0d47e36972222a5ea2474b46e3e8d11144a5213a5498cf6152909f275107549f2632268fca63649616a153c3c285438a850a9e1e23697d3e061254b53f231ec2dca92be8e207254555a8b1225689294e915793f1b13f22e2a96c2c97a168d83ba7e46bb15e46d430f8384d952628c5a0c9462cb4455593c9254555249450cc5f21527716ea10a53fc0c8d93750d16a5abe52ad14611641aa4a327d0a4a60627d290f645a16875093749c315f2a4c9417d1648ca5358509d4f641c843d8910faad285172957d1c28a524afa189140d8a7527e62a1e4a0873eab2791a48aa7e2be46a99094998848b1450d0ea99682a69296a066f020cf69154abe52bb14e153254a55e07b54ab3211525b9172950c3e26f1)))
(br 125
(k 9 14 0x314a115a629427ab245698a4548a89183ca5427a88e93e87a84c5788c915a226c5968ad2864af12925692d20f1f5c925524ad13d4952307083a5ca79ea4b0f509eb2914e47d133d53e4f453bd450ac32d47c899eb25439071724393e53159629dd5656492a443bab43f90eb929cf594c467ea904fe22915c891649493244a4ee4f973115a864887c542f94f3f25d42545eb2913e4fd3997a4a20e9f4fd564dc9ccbd072a21fd5a12e915088d53cfe53115488da7c9ccbc1fe2212f417a8a0bd455c453eb903bc74bb27c44b26924bc55a7e221532b75f8dce5311932f7aa9c878949531d24ec93b848a1f41444ab4fa85830d0ab6285f09154a7d4217c5b28c8e9522ad3ea1609151830d05f54ca42a2a994ab4c56485f4b454a451d11254a9292a7c9c9528e8a9948590fe81296a992ab49ba46898ab88844a8c910fe48aa64ac5789150468be4da7c22536b760ce49f89f26e91a7e7f5585165f074fd0f110da519225a91f1465f548153512fcbd1f4b8a930460c7d6e254b52469f8ad1229b4fe2aa93fca57303)
(br 122
(k 8 13 0x12d48d0f0da3fa4620ca787c4462826d0315b4dc6d2ec5968629071329e1e44cc526c46a9e472110f2ee1221b5125a91a1f0921f1154ae45490d21aa787844c34113354fa9c1fd1f54a06224909e4429123cc8c3c8b240d13414fa6d56c113e10653c3c54c362209b44c91a5b0799946a994891ca426d3ec12262068da5c3390a40d133ab066e07b2ad831387855a533729c949571391aa642a1212334bb838cd1830989907314a107194a9c44cee15184b14a1418bb44d0b53cfd524e42a5061526d89c24859522bb4150b061a1826b092314da1246d35c1c5499a41e1260c4e06c9)
(br 98
(k 9 13 0x50911485411f290a85533743c284af53b248497248d0f7c8559dd9242486a06c919240d1b3f542f9578a124681b2464c6c3e5429b10348e7248e3a40d9241891c45214daad531f17240cbb21e91848af13e57976ab21e214fd57a85f22150314e4faec13f2390842a85f2af6487909f57b2492889a68af2ecbe4dc0c17d0f458894f97613e87cf41e4819eab55ef978845907213e47c83da0c8193e9b9089fd1c872bc9f88aac91855c8e4227cad1170f7ca84142579ed23909214f5f2c91494f6222b49b1233d908ab284529f2af05f26e9b039288917ca78be41936bb3265af154c4c40cfd648c943425d222ec5da459303848fd7c89ba1e8725a9713e87aac919fa87be426d2e4d49fcb499d05570927e869f25445d957411035da4612c9548af088c4e4a17c779692d9aaa42ae2227d0f5090f57be42ec27d76559dc5d9ace226e6e4b62613ea924427d56bb92c0de307)
(k 9 14 0x8a96a91a1ea904593e91ad50f54c24878a11279bc35315abe44e9095455213f315ab248883bd2511a194221e4fa4c13c87a2d0e4fa844896a7712792a7aaf7c9114a4164a925e9b94cf4548912a4ee2346f2a4d6245372581bc4a48ee8f850aae22304455522ec4da7d82ab13e21d36304eeb5326060c12a68256893a469f5da1eab21e1229f6090f54a848a9315db245064647c7f9484d93e27d4347a487f1769b3f662b57c8a12ec50aac96c2c26d4255a1e49c46dfa4da16975a8b513655c7c9290f96a85523252d17c5a992968ab91a7d0f5dbe46088b2356a47d5222cbb2f8244b54fa8491c7d3703839295751522a9113e27d22c123e3e54254622206911424451a9f608a3083a7c77468771429f4db0453e364ce0e899398faa682ab060c6cab8fc3c1de3e28c918a883c0e12c910b25e9b217072862791d3f9274fc4e922445d9574109b44cfe50d134fd2e222367713797a6ca093707819431dca0c6c504eeab12fa59aca1a364be96476829b8fad61ab9)))))
(br 125
(k 9 12 0x44e1a7712a86b243e92af11828689fc4d5311025ca58ec0de23c4a988ab48199213f2d7888193ec113f43956a988b1427283a46244a79faa6222a44c4da4d417ea70d9c836c5d9a4e552a7648245929f27264aa445d1e1326522e794fa6c1e61a88b1582f5087a7e561536108f3696b318b81fb07978a985cac3065e2d53985c352603cb061b3903692f174352224683a4553297a94f246f514660894d4421e5f39488a1cbd515ac344b8871528fa7891116b52a55a27d360a546c95297ac5e221272f05f9f897294549365f0b5516230797a1c83a2a3052649cb0aa5568f1613d445cf29b9c8514afa44f25aa6e229f81ae4889114186d25c5f27d2a454609330b069b488f51c5e922b65f2549ea1b0393894a626d304123294c6be5f43c4fd0f369474fcbe8709932662919829f89898c2c8721e8596c4351543c0c1e498a5afd25aa943860a34899e53f1107ea5d07222c19782fa1e16935c90f21e5121e4889d216919886f20e88a7e465f132152832e4de4991710f96a630b438912a56e6d0915b931274a793f53e072d8b86f12251a7e469709f2de7248e222dc9998b05ead1)
(br 104
(k 9 15 0xc53d4b9246070718a3fe623d4909faff958af1b418a9f96a44fd8390b29c9f21653ae4ff0a342d1e1214e636ff53bd45c9ea3d5031ea7ec5dff2b11e2e4f54fc1c3d4de3f5fe3e4888c1a49d44da653f1346c8c868a2c8e0e08736983434349488f96cac1073b43c1d720f947886ce4f941cadfe3049ca232324a8da46a724648d4e2e52114e4b90e25cc15bce5072b247077a8b727c3b98a8711ab907720d5e4952d43aa413e8d314b73c8565ea579d45bcec9d98a2767720e8687548a19fe8727d332122a9abe421d5220e874696f2989c3c217237a854922af24648d52f553897a1cb727ef52427e92e4856eff1fe24d722172343dea8f087a473921e91aa5eaa7958f515e5c891abc858af27e469143deb2d10349d5e49d0b5cc5448d5e2932d5cbf60e4c417e6291ca448cd613e6ba08b70b735abe5298cb42bc15f294c522b7418a9244af53c541eece43891abcd621d8a3e896c1d15a489115f357cbf427e98a0c3ba7ca74889f3e9433147b15253c544ec93afcc50e20c5a5071513e314f72357c8626c91234ae2e23e1648ca1c0c4b5291071518b2548a1e18b23a2c1d5e1176291b2340c4792681cadfe152a198a31490a6296c2cbe1f31725b0b378a91de1e18b21495317fa1c24d0343890a62ff4d92d24c314bf0348adc2f8a93b87d49a7c488915496e20ea915a4a922b7b392942cfa1bc43d16a9c5494c1c43926c116e1dc83549ee861ec21d524a87b48c941ed232d62abe26f1)
(br 122
(k 8 12 0x16231582425732b17218a9f60c4c5885492309628246070710781a5d732d2228484da64b1908589828f11e11e9184c1e06264b115e0da8d47ae52a18a4db0423d324d89153c2423622244a384ae53e13ec50da48a3c90a3553230a953891aa42868354b14a790823c8d20e86a98890707790c4c5492146cac23d0738854cad0627e26c524630491c1e56a784895c3486a56a922f112461833920f5110786a8662d0657095cc3c2826d8988f0b147c8c47a5e564249f2870324e85c360e20641d134fa1441d134fc240ef09819098690d2125ccac81a4684c1c96a13134fa4424683c2522a96288b27c2169598b3498a124e5514252a4c62e45c8da264c6469f9a8a5a1f2b4261a9106d1539593589a46914fb044252260aa54ec9)
(br 98
(k 8 12 0x4ac9595e81b2421460abd4e2125c94e418871f284a94b93bcee570f25615ef94ade22bc57b245c8f94ae764ee130fa18c93c44fc242bde22a49f84cd42ad1e06346957114f8ab57be646545450b946c44a2c240954ba46132d212c92222ae4a1c53551612f181c1c7f840b051e48460a42f9578b9304994f841e12b913e47841c855ea908d57941478216828f548b90d6af4fb055615ea92829aa4296c2415f35608afa08af90be61e20f0907b4f45f4f84ad0ea90be9f42840be55f4125a84cc429c2fa7d222150e1f34f1f33d57c8592152872128f11621c8f4a883a1d520bec94fcb453843cfcbe3e496c5d1e4fc444193622e5a54d7fc9483cb51e23c5f26d3f030f95262240caba8af992883c0e5a2440fd223dc8ca5282a2a7af990abde313)
(k 9 15 0x292a944489be488a12445522d5f323151425f288c3c24c496273f15e21e1349548848872ad0b899dc97a1e4c50f47a4c2464aaf7c913149a2c4413b5bd35222de8b2525e91c2606f124696891a3e224a442c48e5afdb0c244b6162adfa246fd4fcc656444293093b95e11a5aa7e23230a58488f8883baac4793eb598cb43686d98b262e23c54a4e47d042831547ad450e2ac98189f1fa2d8b4a6cda8f08d4c447c9e82ab22227c4fd9d43123a1a4e8fa086f3fc91a3c49a7e62b543c8aa7a123451270998b25f223c25b1189ad50f025284cee1e872ac8795691a7cee27c2a65284c3d272b089ad457b244ae870f9d84461f4344d3e32447c3d2f49826277afc4d562bc5788347cb61611e57aac5595e1d4ab3ba7e46f90934787d20c93a3d5608323d0eb50525534747aae5a0be5793f436489f12755a3e4703839134ac8da2695aa4424ab9d91b889134ac48a6d262130712f4393f4312f4393e7f92e9b8188350d13107419364bd0b3ba4c4fc4696b51264ad071bd3e4be9629c25d07488da5a9de4e15e8329c7785b240ef3b49849cac21e774346859424ab256898426a33b83a4caf54c3e1ab9)))))))
(br 125
(br 95
(br 120
(br 129
(k 8 12 0xb78f892b062f1d0ce182678f8a2a5b1f2ec7f8b830682ab0a38f8ad3f977173e88921ef921e56a02b509b3f65e8baed0f130ad839018b9298786725ebb09499e3e1472987adc3f9294b5255dc5e260d1256aa56ca4aac044e89d51c964e25c275572714394c5c28d12b78ea949793b93892c1c44692324bb92a032f4391f14a405827cc9c276993264b075584d577490fe1fe1e28d922544a8e2995dc942264b018b82158252c04839f264a5443c5192ac99284a96645d0602895bb342de522de4a16e8916ea510187a3a9797849ca5114960e13a2d4a3449295292e9315a528d1495014e9fe4ec3)
(k 9 16 0x24f311ff071274fc99c1d164fcab87b3439a5c41e5a8893127ea541d26bb0bb7f91d49c8cbfce626c97c75272928cbfd2643cb5127a392697618284f24483c913334386328d32ff12e5184ba861ec39aa7c14a669ce1e4d8669825d24e334fe335115398c27e93d2511539cc2d429d9a893069296896c2c97a9e7f1345850d4a9fb349fc4c5292a464c514a95a9a272d12a29627115d8950fa3fccd2b466b2489a7d12404c927c816082565abb2b44665a9f52d2c8890114b199dc3c9a925405199d8cd27e5a3346694b010fa52a7c2259ac9a4c9d4717066b256e2b4c914a9f1927f8b8874ac147192665aff095464692665b175d88729450b0c8c91f8099245d76cd9f91944ccd07f24d872919a275872511192c5c30d3b3fd2610f118588cb363f2b1197f8892852514319668a161cd61eb311f23ec95b8ff0c52de3f13a3852ab4c92269f8b82d50f13088a9c44ad516cd2329ab0e7e14e5a91966a2c5394a730c907d56a8517130a54f89d2d55a64a4c1b47f4e8a14b844943495ab0c37986274225865254a5b29a9347d3e4949347c3e986a15684ad2449a3f3164a8e4e1270709b96c5c8ba32cd2222233f97c4ca59191469596bfd7647d29028e3ea530e529ab14146a161833a229566cf452d26126c39a851c2c4d5465720e4ba4e7630ccd88825eab3b0ab9a8959eb363f1987be421d079984588b43aaca5142498fec393850aacb3294c387855a0e1368b5bccc458e62023fa4d4b271fe52c3d8225e7fa6c4f88ca96028ea4cb3042a948ea864e87b0d2e46513474202b74d84ad9d0127d4b1f1924fc5c4e86093b0129a8ba7d4a2269f292c9405872714a61c3d464bc89a0e41dfe9323a89cb576d1))
(br 102
(k 9 14 0x64a3280ccc8f91f8c88ed244bc7e022e622fd0a18c84bc64b988855cfc7ed36030f0518815dae62228428e9622e7f01029d17019fc45fa22ca32ecb908b2eca3a488b2ec60a8deac91921fa5aa2ca350c640a7449834948d164ec305934951c064e0e651c051187c5c256fd8c84b88924e5a25d3a30c2768eab21ccf198793f11f45e7e8923214d8fc65130f80840512fd43d8228445d1f4fe022028ca933f50bf47aa4a25433a8632496030f64acc30cab929154382ad832593892acd1524ac15b841e3a4961ea122e9198212aab2663f9769b83ae62215161cbc1671197a1c08d64aceda4bc60cf4559473f32c5c368ab9186714689528a324c9ea4aab60c9c59851a5447cceb322d1225e9dacca322d82b780c0c8f93f126bb5c87ac4cc325aa4a3ea318649cac55853d2453bd48ca4d1623298a2440ae498a5440bd546c923248c4aa8e5a42cb946526262952e499305eabb0a39d9268fc064e1260678f9b556b9117409ea24eab21c8aa5b175caec9387f83a2ac916e8f83f9473d8ba4f01819110a1cb6828926a96a22b9038a7499608ab9a8a327b1f88bd412ab97a8c3535758fa23192324ae228fc061ef9)
(br 126
(k 9 14 0x4a887a3b178ca842554a246c3508952069b4cc0459850c0d86c909f8f31f808c927e2e08b9e53f112660c34b9b65e9aa4648d179fc0606b916e8b8891e4994fa1e25eb745d3627487a84690a1338974f9e4978a11de7e93b258621f1f0ab44932572024fa1e970a6cb5318f94d97adc4f8674a87f25d320cb0126a1b692c9448325124bd2424e93153cc9c4453e13fa4a2593175cb4408b8bc656244422ea55253e59c65420a53c8a4a95424ca7c97a2e87843c4e7eb3292079a4a9626618a4a94c38ec0e0221c43c5c22c38a5d424d60228450a3e9998881a1d1788a7d72b513e59a1e4ae4e2962e247278190123a9392d8bc656220e59d25036483b91640e4e8b8a4a071525eb343c4c9190e4b896c0d138ba6da224c41d2688820e6198cb5114acac4a84ba2e231704ba2e221b5071268ba469796b4420288a5297979239385252f2d2464ba2e2e544d183c0d72bb0bb52841d275092625e3f31445724741cd73112265252d445728b8b883a2e9b59845e930112962897a6cc5a492f45ca580c7488897a4f3d80c4c45e2224cb71275596e6d94ae6062071d43c4caec4c9134063e103a4c762e9b081a5e2ac9393d263a22ea38f651d0b45e564d13e5d9965a11a9347e620b78faad1788ae5a2c1)
(br 96
(k 9 14 0x9288b2eca398c5c45cbb4d9feb31fe2964e3fc3e89f52c9e4af905266651cc53e24d764cd270a398a6d930d24e4ccbb7f8a313f3303cd262ebb4d89722e4c9fca352b4428df26889325c2be83a4d6a2de668b9589391f99946d18e88d25c8f92624d6b2712e459262d91f24da288ccc22e895ba8d3e4444ce0e3fc68c2e4e935dae45c8f55985c9eb1114a5cc062e14a5cc0449d265ba7729869293fcac932f50994a546a511624ef547d5613f2742cb751ae5a225c599468f1ea5ca2c5da2a176f52e65a2ec89a2c5d91693939643e9ea28c95a4e94a4d4a2268b0f593a8c94a4d734b04ba4ca35292d7a84fa8c96a4d731f7cc3c4990f7a89f4b84dc741c52616b1d4dae424af9504da2acc587bd60e13628d8b1f1ea22c635c94324a949b431a8d36bb8b8a0aac931924cc324dea3a485d947257cbd42026f5191f2026b10abb559013e468d0526a5156498932ca3eb9938a30ce8b8678f80f3693189794cbd172531f8ea6c4ce3a5588d1f546a50856490f495f2f5019cda894d87d27699a3e895191623a80a1e791f4459467549ae56f03)
(k 9 14 0x4651111e889a27cbd41ea45d4a598f5294ff4ac65623fcf57c88ca7d175c89d0a1a75f2f509743956b968cb47c88ba6c918798bbd5a22944a65e9748d171a3075c88ba6d131f245da2f50f57c8a0bd5a280c9d3b030ad14343a2ea50ff49a06997c84364e3fd2696c656240d920937fa1c8ba6c266937f92721e26b1099c1c93a0e937f83ec9e269d6890d45cf934412da7a7f6149494d0e2f031a24344bb452641d178190334443951a7c5e22795cc541fe93445f258849d0740a4c1c4638bc4572284a88a544d6216686d348b9672d10d2cdfe619735150c6428440c654a61851c5d7311050926b99f9175288ca249959c0440a224d519509511262dc5650e61cd54288d16024b51f13540a02930fea128aa8a5a45c4572f9878a111d448a513e9b292b75088b88b83d0c8ba0e9b5cc4409b2dd3f4950843a0f3504da7e5a27d16a111696c4572f912f4b89acbd0e28ab9097da63a9ea8a9b173358b89321cc308732cbe4e2d2a528af95bc0606b5)))))
(br 135
(br 83
(k 7 13 0x50cf6524ae222233f8caa44fd527c888aa5eabb125465521199faa42da364ea1c7ca8d420accfd527ca1e22f10738ca021ea73648788970e64bc6ca0a9a9d26a678ca844653550b2566284f5141089af90f35043cd6e221eb2a0cfd431907aa333f43c45522324e6031f44488bd5f2cd24a9e9ea4f444c94f54a55240511152cd9589cbd61a256cd14288a3f3d3d5f2c1)
(br 75
(k 8 13 0x11944b345151223e8966c0466bc421ccd4491143424d0e66c64e24452aa90f54059ac11767c89fc44a8a2303548871527cc443cc0de2c523216b194f88c90b78a1c4d632cd598cd4a8a31598ca7af1305f22233d3d51920e788958c9d431622254c509d66a0e3246449a173d78a1c4642d4e33db6a6e1c45f20d261fa5acf4c58f92b2954a842ad030b6cfc62a3f2b1130394aa4f21122267ea91113d5569f054ca5127ac0d4609a9e65abb29e3cbf52a23f07095c4495c6552fd2028c91120e8cc7e3646449c44ceb52567ca221474f41e067aaed0eb918247d525d85dc0d1f3d4ea1827126e7a97c8f55894d1c8f94b81c04819ea16e54c0e52b95191f15223a4feb29cc7d564ebf44a4ab968f54eaed2a0be4aa6f4747d0712d40e8e5663efd28e067a3ca606f10419e5724eaed0ed1)
(k 9 14 0x334c17a8d150a6e1a27ca864e1425990397ad4c10f1599f2cd12a4bc9568aee0e8f047ae5765a98212244b15461727920713206a333868c548907f68b04599828199d560f2a9172688aec10b92b56a609fc78a5a152752acba304a93c99e6e10378a24789a2a50ce28c8e2d4bb47be48f91f40d721f26899d42c19385c85724cce172b523e49aa4e6792540ab688f55ccb52abb8385c8c515a9d7885f454f920707548ad1071ce06b91528c9f2a15ad1c7c8b9599fc5c8889b468c55073e552465014445c942f95ac7c255f28387a9b4f94787aaa47aa5ad10f296a227aae4bebb43a7c4a907304bb548b5142c186878952ad2e43d926c11425c8b92ed828f81841aa466a541e56a5d98a47d42630a99e903898895192b2924e94a5a318cd15abb9588f81a1df212a7b21c831fc2548981a8c25a957c8832560ebb106528958b6835088f9d53e1f48951b05a20931e27f8984996c7f4a84999c789fd0ea92be126671f27f89b043fa02789923e58246444b051154b3566b7)))
(br 127
(k 7 11 0x2a4f93444c5ea808f568cbc689f3130a4a5da28990d09f5c86350be5460f924d72a31527cc4c89b45771501cd4e4bc6e020f56489fa8e32a754864a024052f1b598464ea80a5c4648fc064e3d636a77cb3449da27c8a713e549f31b25e66a5c1dc637ca8d423342853e688a2a84a75499b270979d5a2bb062943277ca8e9212e51aa420f7154b1466ace5af1)
(br 131
(k 8 13 0x152cd048a84d13c8d1122a14391966bc47897213ea3a3ea98c8954bda2fd0a9345fa13ea1345e23e4a1668608c52e4a48c99ea855268bf45094e29c5395a8f7c9a21ac97a4c2a69250a9d3ef139c9c9a9a23e4a9789823042d53ef19e8f14641b5eaf966c6c8d8a93362a4d5193146293f56aa45698af925ed1788255734912d4a9494b65ed17eaec23e9727d52608a930435bc5227e9113c56a1764792ed144496a221774592bc44997630427972b52ed1e2a52f299789d07e9acce2442fd1c68c7d2ea91925095a5cad415286cbda251c8da4f5f53c54cfc319372f5caed0e1a32d0d196a444baa468bf52a2ec495e27ca3d9b03)
(k 9 15 0x28c48887a289fbe5471b1460a932491404c151be64e2a46099280922f98db344ae365198210f114a48d9234a67f1954bf42232b1824652ed1054b05a2bb7e8c15746d2cc952227aaa4535e228cbb1ea7f60b447ac36362228757c789525a8d13f8d149977291013c4bb31878952689fcbb94a944388728329498474f59496cfe3259ab312e369424485687f44c4de221abb6890d2cd934d113a68c61371328e5244c2e4d12ce531d3a85097244d1d6893c68972809ea13e262845b16668ca63a7549894a6c42913489dc8f5db06061667c9a29713e2a495182b30f260b452efd1662e5524a89f2a4152772ccfe27d46c16891328c2cd2ecd7cc6c16b294e47ea7266acc2b683156484e489d062aa9689392d4cd808a3244cd12d50ad5f23f44d9a279334112a95086d27d7268a8c3c8d151a5d83038f84aa5c6495260aec2e4a160c342e40ef1f51a85823144fa84ad788325471f66be44788f0ee549b48f91e977e88a9fc4494244d0111252d24eea311e977881dd524f9fc54aec97142534ee122809de3ea360b4416a549fc3450a8fa8d122854d15af13454a57c292a15ac7df21772f2531f3458215af12e4d113a8fbe44349e5c9a2c147c0e4eb7)))))
(br 58
(br 166
(k 8 14 0x16b091095485d95f137cbc46091b43c4ab259a485e30107cbf54264886c255244d6a608f9236c90c98da1f0166acc44e1e23687c4d8241d2d5dae48c9f225c89b2490be6060a98cbe446552c97e844c0c1424fc4d5e14f1351be48386741ca320e41abca789aa5e2c504b542a9152c9819130f950c0c89c3d8221e8cbe41fd66c93048caa59af512a314bb2a4f22452128290aa454bf4a5a2690b0542485131762ec8fc6d1357bf63244c4a92e26d760ee6296f1357c0c41d7647d5e3c92b47e422be26fd649272ed0328683abc3492279206538a795c842a4fe458b75da0628450c6b5498a50d144e9f455cd61dcf69157c4de2d1192324d17e8af2170f2e442e1e81be56a0b58592d44be48091916f214ab259a464a49928cc8424f07858aba8caf89be4286564e95ed10b789c0de2bf)
(br 184
(k 9 13 0x1f31f0838c8978fb446092e3455f0109721ef98188cb148cb45fa0c5549f30712e4d91d42d1e35b45e33d1ea689f241c7c96683abe1223307232d17ea54859034d90d5387ebe464c0e3ea30b53c4c1182a18090b232fd2ec9bc0cf16282a542c17ac8446e3221e2be36b3808549f30f090acd53192568c89729e36c97ab345d9fa4042bda220ca72cd531915e53be61e43c7c96f030a93e5faa30d13c92154a323f5f2af090c0e6e2e4a93e61ec1508cd1eabb19a3d57613659d0606b7066bd61e4850f46c7acfd465da9c53966314d12cc8e2cc90b14d12ea1aaf6482eca2abe0ead053cfd0754a062eca324aaf7cb142ee9246cc1508a2a3aa92448e98248a856e5391d08b20d525093a48c955ed178c4c7c844d4657be4c9266d17e927242c912d4a912f966883cac9593a42d5ed121e28c45abe26116af2852d85be5e2097a0b2464b44f122626e3e23e5685be606bf)
(br 175
(k 8 13 0xf534486a3c35c7c849e29b21abf0a9254d1538a314b3b966af358b341c809fabf45868bc5363d43353d7cc1d772317e3b8f13054e0d178abcd64d8d13e45fc842fdfa78d245ccb45997e3c4fd182b768abd1629cc5484579eaf90f13256ed15dc4c839198996629d1f0af47e823266313688a31ea3d50159b343c53153c4df216719404f50b37ad3c4c4b35b94f1312e538ee15ea12d4c92729759c7e431b1ea689522fc54adc242a13c552608f566a9ce64845fbf45fcb5164b41f260a9e1ef55d8c50fd9eb44951ea3449b2cd6e1a31f3d637210a178afc808b37ab352f2b136599f29090909b51b261a15e5492b78cf425c8f95a3e951362849715ec959c85a213a54982d119ac911e4bbe42cc47c9528d529b4bc85ea2cc8f182136a1688459374164860b45e2b7898f124224b15a0b2489a3e95be57f03)
(k 9 15 0x34454c85014247a854c258a509732d1664257248602b51a2bf0bb305a21eaa9166d190866acc90b06022cd0d84c3c25d524ad2143425e1eb35a859aa59a20eb920e4bb4577190a1408c59084ba0ec554a062a46092ea111354a72af2262bca21771317657c2cd34924b0368bc43c58a1099fa1f0b598a71ea8b2ec3c58a809ea9795a424261a1428f95efd09757bc5a21dcb32fc4d97e30566b71ea9781b24f9242869a221e78a328b232bb89878b448fc86364b5091fb1925af19590921ed13c6064850d34419d163c5195dc4c3c5a290c6c84a324b4a178cac849a278c0d02349213450d11629d771309768a431b24e5397e41d1b4bcac598d13d52f0324268a1a15e8b14ebb89a3649cbf29c8ca1283a3697958b325e0633242688bb868bb89857b46361ea8b2ec8da0e7aa5e562cc7aa5e066f648c93c4834dc5dc3c19278ab4418d6a1549fa3c4a162abc508bb46d2b6492b78a9c83a065ac8cd848f41e562731f4ae36971162a32795afc20e1e314b34b889c0c7eabc90b054224298ab4b95a89ea26d114689b15e25fa7df34704796653c3c548b357a8441d66435035cad42bda2f119a78afc908a94251995a062fda2971ea809a250881acc84a06b95a97e4261e1a2fd8c88cb45e32f242868f168833a2cbb899218d850ad4f12fc8f8f1509ea97958b543cf181d1d021a30f28480ad4f12063155228566152f168abc509e2a70c112150aa5ea40c8ca42a9628cd4852b1eb0359826cf254bc51968a5c5c9a278afca31d))))
(br 166
(br 49
(k 8 13 0x10d3d44356e4ba6c68a1a4aa7b3719b1f2424261a68afc2fdfa5d8a93453d2fde22fd9b070c919280c859a3e43451917ef9a5a7c998a1344c590b25fa0b76897e8b2027ca8c18a80c8696af788bf242a726e4cd6e284f5539ec7a97e8b87c4c5f919938c91a25fc4c23f4b4b8bf938a725cd15dc65fa107998d12fe4f4917e62cb5e20c1202cd53a84142a7668a760bd61f2b068a269f1e3013ba4e1825a9e2770bb305925a8d178a6c7899ab35b8d14047acac4059ab309f325fa66c7d2e3c478a5c25d66cd83828d22f113a48b2483a022a4a3254cdb2a845199a28ccd64c7c24a9cb251966bd54f1b05491360a85f211f5ba8428d829b648f911f4ad1390b249b96ef16291524a89bc44ae422be26c96881e496a2626f1424898ad8fa56f911628d3695b257f03)
(br 40
(k 9 16 0x103172345422e626c10f1262f989ad4838ad9e89d2b6261a29d4aaec808f16290f86a06a31030f18c8b53c616f92a55a3242859a275e3012122a5e27ec1d6623e8caa44de1e3f542f9089c85fa81b2440cf947922f1628909faa11138190713b137eb244186b5491e1072f48441c4d3af168abc4652b47d8a4ada240cb911948552c518a5497241d76d13c87b244689eac92bc344f595a0ebb4a90d404206c962a031f518649ea42d2b13a44c6e02b366a5c43cc95d90f1eac96089591b5991f7cc042ccf92a61ef56685492144d6644da2af78a9c3c67aa599a908b334466be48fc86360a168bf47ac3ccd95820dfaa12d49b8d14c48abe462c8696c910a314d157bc4508c12a5eb0f899374ac5a92164c7c2d5f27893364c4e060f94865aa119a1fad15dc644a8a12a506538c1335670f2d4869a21fad143521898d12ce3607353c3c68bf4cd95868a6cb3818a943446d9ab31217eb440ef1f4dc0c54a1a12acd599a247d13819eea64f443d1b5da5452e3ea3484345fa4860623c999ec8b87c4c25566cd7cb24628a968bc4d22e460a84668b97ec644a916549670f2d4819664851368bc54ab7121648275a2857890d21e8fbe56a464255921171950c844b9467abe59a22610166c654222d93211fa21e938b59ba0616f90c97eb455e24af13e44adf30f16a78ab435a562dd164db2606bf)
(k 9 17 0x7a9425a8a12565daa4d18c889ae44bace1e2a4257016688989acc2251989b45e228459bc4b93457e19aa10b3508bb4bc642a57225d670f2d45698a113133356623244c4da2f10897897268afc8a284b51a2f10d19b96683abc2a5e2a712a5188dacd9a90a5c19b19509e25c9a2bf10841d2f2d2d45c9670f0b55c8cd50897548fd68c64549133356644da2f1059bc55a3c60295afcde3d8c52e43458266a84b520268afc90a124ae030f0b55c8b5166cd5092b549a31920659952464bf68bc54b71172909093061a81833632a1304b959895a1e5dc3507548a12fc3c91254bc5a22e52121260c350314260972b31427897ed120e3c54e41c90a332b4baa44221260c350311378866c654260972b320ea912b2edfa81879224a978b44173093061a8191343d2b2031b598c120657bc43caeda2434d141d53531093061a81833632a1304b9598c13c4bb6890d34507548849830d40c19b19509825cacc7897ed120ea9b8884de405093c4c12e521182484bf84c3503066c654260972b30f2508fd8c97e224579e5e2d113f2ee1a8389512f2168aa4f62e480b34c13c52121e608b92fe130d40c2bd425cacc43cf162aa4224a978b454b4111b59913908c12ee1a3f457bc5a21e266a5cbb958c5344b3136bf8191b44c8dacc54cac62c842be1e84c342bdfa226af78b45035c4f6c90fd10150992cd20264bc57e0c943e02cd3f509192256cd3257f214a887992c18685fb2462bc60610f8cbd4465e2c5548c1192cd256f12262b50185abc242f1808954ad2164c6c7889764c0c3f866a42b71ea4ae029785c3d664648ca06c9089b25faaf142c112a12afd8c895a0ea925592bb025e6693d250395890922af8097615e91242a964bc5a269)))
(br 49
(k 9 14 0x45a3c2bcd71f10d23f215b91f1ea80c852e9b0af80915459a286afc405153f47cbc55e1eaa7878649e2af358f14d878cdd0710a19278b455eb745c4c53a1e0cd93a0ea120ebf25ab745829e42c11a25fbf4344c5909335fbc4cd4b88521ef55dcac8384ad42770c12d4f17c9a2262f190a6c3064266acd6e1eb2b12264c7d07101255924059ab34b921254a3202cd23289abc669931f0c9608f9143193259af553c6c2429b9b84dadc66a3e56192d116a26d92f98f87716a78a3c26d425a8c578860a6d92b78991d3244953764c5447d9295be57f0313619a90a86024dda22d4fd8f840593212130d3457e3c4cd15e66afe0e324232a132464afe42cd0af8c8a32bd7e27b214b468ccd92fd17e4654e2dc7a8609534b50a9cf6344bf45c3c314d14287b22ca3508c596845cdd3f25a316434b57bc6260f150a9c5aafc13378c1c3351e5fc9d427aa2c5f893c64a5c7dfa48493942bf789010a78ca84f566a5c4cc6689760a9d420c92854ecd7ac3c68853c3deabb958c106692eb319aa750a3f0119a788a72bd923c4cd4bc1c8988c99278c4d5e8fb4443d6e538a740519668c1232cd4b889b0453b3592f58d848537370c97a9a32b0a12d451b25f31f054c849bbe5420eeaf2dd92142b716ec578c4c4b892b24d18a92547d2b7cafe0771)
(k 9 16 0x1130ee53943284c59faa50d09e1fb133bbe42bde260b44b305fbe50d3464e99844df268abcb729c77a59ac44d46424f199a6c598af8089babda2284af5f8bf3360e404d121abf998bf0bf325fa78d247e8fd5fa852d17e43c54bc4fd1e264adda2af89a2c7a89e99af93460e0c55b94f2115e485eaf909529d5ed189aec668a7898f123280b356626c8fa8c272f540566cd24a3c663137c91f2540eeafa0a6313689194048ca9cf51eb4f1473b89b1dd6e594f553c4c538ee325671f90c6c4d8bf19aa7398a125ab72fd163c54b2546294e5991f5b878b14d13d637212fc8c8a1809eacd4b8d118b2d08f1524aa9c4aa5e1ef55dcac848c99085ac24c116ec986864c7c5489b4ade33d1fa9511b176b74d8b759c85a223490a84909769719ac97a87889b6495c671dc78a3c345164d976b78988999c5a92e33cac7c9e2ad09b99a6e95b257f03))))))))))
(br 99
(br 125
(br 97
(br 122
(k 9 15 0x2570725a60a0e30460ade731f083ce42748d9cc46522bf390a99cb263ef710b88810f3985c463e13a7cce40ea799cb063a3e4c126a8590b9f8cd7cce44d54355c1c4de722ec5d5634742e92f396c3c4a5524fe164ad371ef431570b095214a2a98888f1ee4b52951864ca50aa98391f25ab11625494a2529cabd2d4ad2c4b52a4e49ccb552cd28ea1a6294a3ef75b93f2bf1f07513e8398bdd831513f8793714b0f1fe2568246ce56e0794d9475f089a08a21069f25ceab7055a7e6e0f27f8ea1f436083fcdc9badc2ae1f438883fcfc4f882d7c505125287960dbcff3743de7210b71fd0a1fd3a1fd1e2949d1e53627f394687f13f9ca345da8e85548b712942aa45b9354a5528910a8d0894e896a529ca1432546895b91d4e4948759ca14948cd28e7289548a9174850f6428cd5b88951ce51a5fad83366af90bb2a59a7bce47bca4909f21fcbb3dc66d1e7227483aa6536d25a2ecf3908ab25c17ebea329a17ebe908537ba7cff9c90523e9fa8e535b3882253a3cc841fd53050f95588954b345789d224fe4b89d3351547ac417c2fa253e4dbde6e26ca920a2247f7ba941ed528d2225192d589297ba75721e6854443ccbb96875156bb3262b2912e5d87b3c8bb948f344c84838bba189f2ecc9144753ccfe2aca31b43d946cd4688fa8d360ea649b42889b64a14cd5bce45d9e625a71192859491d4a6221fcc92ec9fbcc1dd6e474f6759caa52b1b)
(br 136
(k 9 16 0xf73cd6e4f9295192155b0443a42a9146107297b8f948d0e9d0e248c7bb050746860a0f3748cf2ad0518f2ad7e846a8d8215e7ea076710e57d2d3a304608c13cab48f8f321e9613e63172877ba74cda29944793620d523e55a1de9fa6e1ed438787ba1d5e831de57aac318cd5592d1de5cd0d0e654ec5426c3fa5c835485b9e55a4b4fd1de5cb04358f741aa4909fa2e49f6092b27d525f296a7a6eb707ba7e8354b351b0507ba0ab74d8f34153e514a299a650ca3dc79b34872c8f36d4e84baec874144fe428d8834de5af358846890a2a5541db43dd0f41d64839663c90541d15523e4b341c4c67290a2a3dc871e68b372da15e8aef1622dd0f909ee82a0d5a850f37790f2173f2423be2b1f11f8d8ef8a82bcb48aca61f475189724287bcd624851527e6b09f549de5b9fe0a274890ad43e5282a35ee05f3d8fe8d11d3cd1a770fe2372b4063e2ae1e9b2323cd1a3cc57adc82c64ca8f66a9427f2987891bbc839599fc3ca190a0fea5475531b036a1c2dd0a5198bde721762eddf031762dd3ea7bdc7997252a3a27ebb42eb30f9691f4dca1a933f15221e7b77a860f34d5bd3d1d9091f2e44e63e9717242d1faccfc43a0a8ec8c3ce9646c79ac91f4fe0a21d057bcc5fa46d3f4b54b25b051072dd06f71531d0a3215434d8559eca37794317251415fa106f72bc4190b2d5b9052ac2dd0656a1d534f8a8b720c34aec5b976871064fd76ab0d23c87f54bcd9a95)
(br 129
(k 9 15 0x47c23ce3271365190547bbc779159ba4e25a28d826515ec9091968912b495909e63eb723e599213dcce478f743c7ba1f5115e8ebbcf651c7c93128f1577c7c23e713be9a989f3271eea3c8d460d61ee3f2108ad7e3e43c5f4568ea323e28c9b2a62af7608484ff371595268f0f11f2723a93848a54489947c9e4c1a38790ea32b0452be515afc7d6f39090a0b5f3f87753caf131535294aa0a7f0b1414633f84a92d768f9395f4c42a55f3722a4e42a49b9cc5460c86bea6a0b4f7b9594c43e68f272524841e4915bc069a48505609f228b398ad7e3f1b2468ea520959cc7451ca6be095a7a6f1525b230ad4a92ba48959cc745185f1bd2b295491f0f72b4dd6e29a8529223d72a30bba694d98a3acd27215cbb1ae529593c1c8d8989822762aef95880cb4a9a9f3122a4ace63e1414ac1c9720ac193883aec9cc7e4610f2d46c4e63f4d3045199b231492e4958fcc42767298c568efd)
(br 87
(k 9 15 0x2542ad4a2f8ab4ac2c43d153288540562195224abbc245e221f213de2a3dd0f3d9211e290c648aa4278ca54a2022952b0b12159895529f22562a7f10f3dcf6598958aaa48a8429d5157c91543cf73dbbe72ad25a949274b5295293749d298a9274a43a91d4a88ea42754a54b5b1298694af921e16c94d2e6e4763f159c8294953de7296a2b1f4dc5693720d220d244c552a19b375249552c9e9ab71375b9157793f4de1622aa348505938968ab93a52a322a4294a1e4eb21252f7a191d216455dea30f32124694bde72c10832ad9a1058a8ff8ccfc41506a494d3352b273591949c93ade3e4541ce6ea49494ac9e1625a9cc64b71d491a6f0512a29e6f5496f297bc1c4fd27ad85f255ee4fd273f95b1fc87bde5a252b72a44156e416bf3724e243397f8c12ba66a728fafc048c9525b8b74793f454fe958fc6c568ad42856b053e20aad2c51e48c9a921919f452491ce5ef45246549218ac7410ead23c83288db274e88e8a94664f152925651d969499388ea4f0b9cc1c3dd1f8c941548cd9cc8d2afd)
(br 143
(k 9 15 0x4c549b1c851506d2c65748cb496a328abdc4c60a809493bc4bc06422e4f95262ac122a1ecc90f65b4e8f91ecf2455ee4049d13a2168529a953cc8442a7f0f232f704d9de854e8ef325ef155185496c87a15152429880a3754ac869a215f27922af75b87522aa311a1d4f32122af760ce45192d28a9ca8c9ca544d5f254e32cd878b72bea325a9f7b8939538c897549cc9aa8e2b0729a98a422a7318aa0a414951464a89554a36525049c9830103f8a93adae830515d4aa0b2914a8abe64e4150729e54d4f4e5ff7522a25c3ba454a0ee318e294d6d0a3243f4a4ab4a95e3256d591154a97227eb7750415194fdd6a628a9f12e4fbfeb7071f2668ab13a4899aa32b6b62ad2a579a88d14a7ca2a7d24228e2a890a6851462ccf94555a4dd0a28c3cb04ac952852fa6c24294952c1829052e49ca62958a87cab482b06027f10560a2a5643cc059a22ab1334948c1acc148aa550a8f12a12b39548a32a537255222a448ce5372555a2444891ecd2a482b060277afc6c9fa8a4fd079c860a349d1527508728d1a4eb242cc7b9c89aadad8ab2dc3da7422b39569474e5523056e9b13956a3c22b3956a8dde3049d0fa115afb250a0fa9f829051eeb1cd51d3aaa6921625693b3528a9ca6a751960212e25d473513a3ec544b946650f228c3da74ca2762a870974f860a7d1a11a3ccc55b055c85b945052ac56455ce4f62b3314e4a2ad1561e4ab2f887414ab4ba7c348ad272b73c89fd651d549d52afd)
(k 9 15 0x2dcf317707304858a58cbc49f93749d6e49d3f798752958321232608a383bdc858952a4c193bf4798f33045dcfe5693a463dcfd8382a49d7ec9c9389f304a312a598952f8eef39f8a326dde16f4d7fc86162dcf341cf110595bf44e60ef70bb839f219abb4b94b278c8fd41c549628314a549d4588b7a593f82cac338ca8cce43f5073493a1064792f07588fd41d52bb0f75b9fa28c9fc14f783b262a28f3941cfd28e4e4fd41d76485ef5f28e25576274952a5ef2910b4d63242e422ee52f387a1483a6e2c466a54a5938fd49cfe1e62963282c9c35866a54ae7b977070912c4ca828f71fd4a3cc3fa4490aed2b1ba7825576488cd79c2c839fb199f8951fa60aac488bb4aa8c3ccfd4a8f382aa4335e6a57790f19b1525421ebb4abf48a90f8d8a32560e0d6a560ca41e53e404bb51982588a3146b1668669230719b0b19a48c654a1774f0e3071625dbf42ecda3c8bb48add2b4d054cac93aedfa4dd4f8d92b1529f08d2553ebb83c1452882aa4b1a885899435a9425dfa955b90b46d9a14ab10e644c2c2c52a570974aaee1ef33490f29e42e7e7793f87ce453c4aa7e4e42c5293e5352a7f9b9de50c7ca2b3987adc54887a1d1a53487a1d3a8289f2ec87a1c5dc152afd2168aa1e82b04a789f1fd0b9b866a75de42e7e4d458994a52165da561ef32d8bb07191c1c518c14f9622eca30b24f1510749d3e237470be254a2bba78719f841adca577c641233f3be168a8f987848c550b43d6e1764fc2c59c3dfa8702562ab741d0629f1b41d2246d075d90746e1f2920e8d93e524a995854bf51b13f075dc149b94926ea4c9e168d85293f2753cef8c94f29ea3c645668e8584ba55774987bcd0b2d))))))
(br 121
(br 122
(k 9 15 0x12f4996a62b127298c2c9f8ab162a9156750a52cd5248982b70a92e4b13d96660d44cda78b127c8b27266aac5594b5199b1713e58cfcbe29f294c64e415391624acc5ff1b0a4b063a1835b2b2608448b13c983411123c9830bbad265a08596e95294a9ac883aad9b2d10714a9d8e6234bf5b518a92dc5dc1d2b1d9c89cc6c60c76230f18243d464a91d07f59a35522be5264e1ee867916650512912522367211b5f50d2744a743d966a90734491d50522224a93e93923b272a53ac15589396e970be7905d97e729d0aa10f9cd6d3a5ba244187113a834b88744aa45b88ba264e0ea7354b053e07b2cca0a1a96a5d0a690f64b9e45251a4b50a24e9766a244f88d274954b89fd644fcff2ad25121ff3b4fd66a9589374fcb750c17e51aa67e9389ca928d156a97fccc5493f8b8a97f949939ac8ba6e2ce7e2b33f45e865a55d5964eaf9fd4b21)
(br 101
(k 8 12 0x4f97ea517ecd23a66c5c2c59a42c5b93743abf3352bbc9aa625bc5895c4f916bb9184aadc4648d35a944e92a52ac676ff216464cd8391d4645da77217fbc44dc256729ac5d722ad9afd11d465055c83cadc4eac44e92aab668778fd274c14fae427556cd27290a94ca1621e556cda08ad20e5692e4aadc3f9deab12a25c5f306429f2164f99aa54892113e19b071b533510b74c9622c435a355617c894f9e41455a4f931335621ad4a8b2024c6429d305ff27)
(br 136
(k 8 11 0xa9589de8e86505f90f2d859ec9b92a306171d878a1bbc9fa1e1eddf3b90a942dcef6094f548aa83da96ba4cc3dd1e8aa90bf1dea3a2b061e2344e4ae3593a51e8a6527e2ed1b052369f89c95cbb918a3976ef4fe62957eae49b84cd2452d0ca942e7e57d3f0b7234be47d3e3623c54956599fc46c5c2a4f62c64c616952a49955898c14c558cfdfa41ca514a62a8a51ecb371338da3a2dcc596d3c99d261ecd)
(k 9 14 0x10b7891d60a94236a2ba91660852c3c52c65e249c559621fd4a54cfc2a6ef3390bfc504998a92667f059090f49e3acd20a78a4e2fcb14144f94af11052dd322ed3e13f651513be7e54647055883f9ecb35488b52c85fe20a9911aa516541642b166a1442c5189529e5761ea35bc752221e8cbc4598b35bc8490ac5fe4145b89958c845496241d331d6685263a94a330f2328590f3063af111660877cccf68e88ca756210f3f85c854a2dca3166167215b81ce928ca622ccfb2158bfc167215b893c1482c8562cd2320de43ca519469214656227e5261e77c8487c6616a542830460d263a28a2aaa45297ec1948c58cc3c18a4ac6460c756e4650b2631d4c845c64459831d52bc427ea92c59a42d1d0d68286b2c52b195cbf42a4b32dd222dc82ac59a2cc598a9256cab715a4c90a4aac5fe28cb31de5196655146c113f43cff3ba6e4650b2f92a2dcc177a2d4b2134cec13f4b16e55a544b91260a620be8d176449829fa7a8c4fc14264ca2b6a7a8d8a272b74ac752245c2f96f4f0d7270d6ef03990a21e770b9f90b4ed1d77c845193e5f84fa54a322e8eafd1249c5190e4753b5fa261625417d3b85afcfe41c5bc5c8ea164fc9cd6f1149465469091d5f88528f395889ca931d85c3d4a10a62a44950b341cd221eef44a8c4ba0e59aa43c9394e89fa1e41e9e794a84aa34a79ed52ab152a4a723bcf65947796e28c7b22d8a45cd777348a4924358fe62ce63a2a42fcefbcad2aca249fa1f3985a9483949939174790711f1b45e9e405219f94987ac44842dcae2dd77773491741c5dc151a0bf055889543c43cef078e8851769517f07156a505b51a26161df0f27e77a1f0b3da659b2d))))
(br 127
(br 101
(k 8 14 0x1194745d8572ed1723132559198390144a0c27d7e2bca515e45ac4e62ac55b34133274fafc334bf5296249d5673a184f96cb78ae8b2ec5899b399189da2c9d13acd415661330533427662b152c13a5105d2155e89a1c9d071513544a520af2ecb34299b354ed3249c48cb34caed0112a26a912555626b2349d3e0bb82d4c9f42d3211948ced2752d8e9a16255a245595ea508d55b045895e5b8b78bd4c52ade2c4a509977abcae2ae1617d772314a4c9624692347ec6b39cc845688aa0e834a80ea7966a440da66c8ec69555890c8d3e22a8727241e9650e2a952fc8c8f948e3acd28aa6a628a8af2ee4647d3b59c8532f1093a7c572983faec66a9454d32b70c129642294c182a7c2448d66aacc62aca52648d13a4c956b111b05139529354e51a55b35671b)
(k 9 16 0x14b2c4132912a49d1e4f72112a07d3d966c99083ca1e8a9ed628526691a2a26c919e5e259c7c39906918837c94a21d663c47909980906325df213dabc8a8a509552bc4418a54ac555f43119788a491f3388357cce2a08b1e4d24050b330690f6449e676832cc405122668941abe422767ac8422cee137213350a23acd48455c555f332765266643d151f4cd0fa66886a25313cced0a2b68922ef94555e22a54c84cd7aa0c7a842a2ab133676b39c939294f90f94188ea2c44a0e4ecd0a58ca762244e54b1d4a48357bc47a836a0ea24ec669624a906f5458c954c9b1ecab06b938ef526668357c5686b713e3c4635b90127c558a4ccd3f1523a2931d8788515e9910f57aac9f8ad0d7e23eb982885acc359014da948f95eab15e294c5a4a7c4066659adc528af3d56e2dc79235362671f0d63bcea52abc50666f5558b1c7cf508585a64429eab759ce642c124699919475165d91d29a5567719418578ab7aa2c579ea0d29f3d576292f52bd57330f55d866bd516631162bcbb0e2ad828ab6688b224855f8b12ec7a95eab4a9cca99398fa76177053367eb3095648525930513a5d9929dac50a13a42ac49cb35ea20a569fc2dc7ba5aa66b066a0a7b548c95bccd5e838a9351224c8854fc642bca6398af13b8ab25069523e4295ebf11f5589120cbb8cb35e3070771af025593613e649334ce049b266ab299053356618aab10190a0a335566313264941535352ea024e52158894d1454d05358284296e9766ace3e20aa52c43352150ce260aac5295233556214c12dc9caa4be156cd41521388cd5c98c2ee4294a722acb72344c50ab141423672cdad8cd5cacdeb1b))
(br 91
(br 89
(k 9 15 0x11b15c25698a3496a462e29496b366e172529230514ab112e52a5a45b367625698c5c4462a81911b1cdd0e7f045c54529eb2d46d624543fc0d1b829370ff17237476692b19a444cb40e62324837ad1dee8f22a4560e475177e9112967e8f5908f53fc5cce45c8ac147ac858218a58d1c57162668a53362282a0e17252ac4cd21c918b9fe5a20a11f114b59b470f5588b9829fe362e448cb4234bef50fecb139123314685b0b68d2c51e11b294c52d3fc5c20cb916e5a7acadef4f090b048b3f676162224c566cb49688ea76a4a24529734f5185ccb5624b59b1125a2e4a7c7546294b95884498b2d46d9b39a38306761133b96c448e8c11728b9d8cd21deb3985895d141a45ba7cb421e5acd25a26c4ae16879cbd5ef0f03dd22429e3315287d091a2bdcb10a92451b055c894a5a3de72b97a87f0ca46a3c65a7225a5d9a12d589464e4cb7ba944e4bef51121fd1a2a51e46d2d4b855ce42f8cecb48b343d866a0a7d4b897162669a45896d1e3248d25c82a44feb9a785cbf48289151b067610a489830519246a8c469125c92d0f95591b1b48b342724897d1af74d8f519a98931b289cb349cbc5f22ad8c1524bac4962148195278a726d18a971fcb213952932653387f315232d0968cd9cac44e54b413289c97c88a724b46bdd0f1f)
(br 81
(br 157
(k 8 14 0x8912d669c445ae46091221749529dc0fa38b052e9b22e9987ace5ee4547aa9f07172f7304de1726695cad99a459ee15cab15305070cd2ba5e1e21483a543deba474d689085456ba82ac55e831824e51983883a1e39464691ee50e1e4563e8920e7b9158f852a2a9cd761e57a0887d6c4ba3f0710f484ee43dea578c5304af8fce63a22c7b26c8fa1e770f68f97e169105cbde623d4af26c7ba562a1fb1f2b70f1397abdc8aabd123dc3dd12912e435abe0ec9)
(br 147
(k 8 13 0x14d41d39048a5483aaa93031398d982f50852f8f2608770ef5d0d7172d646d6b809225ad765f96917304a6a72608574899246d765f7ad3c1833941dea1eb6b0f5609bd063d448cb42465a52672f941c50d3996a9422d4a48b04ef0f09505da14be9110a214b6a59694d286a6c5d057aa7c294c13b832a248da949cbe452b0602648952144490aa50f2b910535879319f53e21ca69033e6723051baf931504649157cd3480ce6d64e6165f236609923c9dd231f2827e8a0a0a9f2aa913269a46d0d56c48a948eb0486a92f99c82fa0c9f8b84a88923b4f50d39506027720c50602419aed64e4ad8c9a49dc4a939809ae16af)
(k 9 16 0xa0bd50b14f57c5c336221ef5f0a7a248535c5d5e7ac6c2be1e22aadc6ebe1334341e16a3a2f1d2828b8950f6a507d2d95e8bc54a08f621c7b52d157226d0106315e827ca4480abc469122269a7ca2a676696312a7907d5298ac112a4ca2eaf8e8a7aac871220ce892149121cca2159246d7d0b7ac7c24489628f93e93945481a3e10e3dc3d4b455c8a3c0d1f8e9071f246c5c3268a326731f7aca49cac67aa3aa2813e6b57c5cb19ea4f8f545d0b4891742e3b1fa59073bc7a89b8e8f5476170fa18a6c7c3b90f778f91f28ace54d8fb343bc9cc7ec71da384fa028ec7c94a86a4c3c7e911524a1d761e0d2b98dd1c0d6b93d4bb4f8892ee3a06b44a7cbb20d6317a7cb48b9ea46d0714a7ac5d3e46c58a5a20dea234f72f92d444f54fc5e9e2ed0b778264fa3d51a1f466a248d528572347b4ace44291a4a8951e289528891e47d5ca7c26d2a4e49b42b242434d4a8afc6cf73093958d1b3dcc144a463f3110d465ee4e61e14547506ef8a90f2428aa3aef818a7c3e2220a8a9054468ab9122cd13e48993314763e0ee4469f0f14d9691547606efa3888c3c96bbc8eabe1733)))
(br 129
(k 9 13 0x66a648fa5c25e3ea50913352721d3221d4a6311e77937578a514a48abe3e7b04bc84414a9254be4bc9d224549720ea97a8938be17d0e49d312569396d1e9966aec15e878af19e3f394454a2628aa44488c544abc60bd45363ea5908910ef489ec8f9de8d82847cbe1de7b8ea4415dde1ec7711d9c97c678fa942ba1e51d410cf391234d8fbd48ea3e2babd2a32c549f28d196912628a9f222a7c9fce23ba648794d8f90e15cde3da559aab12120e9512d4a8973064282c9d2222af722a4bc148a8c983a544a962828c1455ee8f115438574a9630f5c8912c42c62a83aa4c113941d52f77a848aaca893b4465a4adee83aa4226561fc8917e2a99669153e44a52a56c1c21d054891541d2b332668b8c141c48c5676f757a0c0eb472ee0a234449e59a0912b6776f7b9153e51703dced06f757896be4a514a951390f260c46674b177210898a92d7c84cc5496be6227eb361e2944ac20d2a44cb622306433b22acd1218ac7420ac11e51d4568f31778f91ef31262fd0a3bd51d8a947988877cce410a7e9de792566221c9c92264a55ea66d363e9b)
(br 65
(k 9 14 0x66c651d444f71828e87f20ac1486233715f23aaf9dc1c60a0a4eca6cb44b8becb2be324144ee3acd83c9c476762e47ca465a2e622262f77a87ed6d0720ac13e55f1725a608214cd96be47bb062225acd3de0f0f23a968952c60e4b5f2608951fc8f43c41d1735abde243cef2bc938f549c57a5b6b1ee9695036ced163d51d49d170b73b57ac62a2bc7b13645cadc3dea56d5e891361d47f1ad5e26c8ba7ca97ab06422332724f0711e3f9de49cef57c54448f9a39770f6690f253071317ac5c43d1243cf62831116d824b60e1b45896e2b3b7bd0c4ed2d0d6af8b81fc3fb366f11464276cd2be3b071722c55f177e89695e9885c95e7f9d8af7ad2c9688b7a95eb113b2be0e1fe6ecd8a87f122224c17a95f179084b9132115e7aac42bc44cb6b6cd1629092d6695c12f2d669eabb8791922e87cb454c4498a5a6592d244549b677152328892b4ee2acd25248490a5b159d896c562eaf13111554ca60e11260c852d878c125296c544fcc62ef57bd4c8391a17d9644496a229f3bd364b4cb4463a43d151528ac448a90787cec475e2254b14162acb5c94d4147720f2d21e8aa9a43e0f3b08f3be328ab2c454aa17d070ab4f3f91e17dee1527b0aa6d1455d4f253e5a9787c459a144752547ca1cb1107306528cbdc88a328eb3444983211629099a5353917cc11627c9442b66f11af9079d96141c5492b112a8872c49d9394463a95152cd44c555f33)
(k 9 13 0x33433616294cd83cb44a922438776683cc754d4dc7c66a2a4651d456724b51d484cd456a65353625505484264959cb3556af0954c53625c60a1eab528a9304879e572304792ad5e15f3747c3c92f0f3dd9b1124222d2d2be2a788954548a94b213dd2212e45a9445488c74ea5da545da3a991de9166b2c87a4e21c9b0cd5d95727968a519a87060c3cf29b8889522cab21c1f291334c187a6dea1e2a53050745487d4c1e5828aa6c88a3a3de527b1272b89395c6bb1a66ab57d0c3dc892154a488cd2ec8bb2e9e091558f76320e7b9de87a2e760cb3052252c845497222d4ab10fe14acb47b364e115588bb7ca647791549cf765a950e45cf70f7608cd7c8f73362b0f4d89cc651519a8ea9a1727cd3e372d087194ab529155c847c3d9b1129a10a794d84d9e6235f21e4791d77891335564651d23b3145490a1a8ad3487a3b114dcee66196b923a47e629b1314d8cb47d4a304912a4a57ac848a88511543e768b52843cbb96a14a97aac4659ea2e448b2d4af711f998971968f97ec6264bb1323d4cb48aae9e122ab08b5293247cf748b2e7623c80a5a1232d7ca2b0f25aef1128a84bc6d231f4db36a663)))))
(br 85
(br 122
(k 9 15 0x54c551b47c456860b38dd1d5212b15336170f17ea795e13366a3488aa61e19a5f2be364ec4e5529533606445394b458a0b1b27296c0c54a86818a4aa562324a95fc5443e924d448cb5f243d5f42c8dd4e72cd38c1c17e36858bf2bf159d84567288ccca1c2c2b88accd0b14a7c92e579c854c752188cee1e2433b28a8aa3605fafa34a90673c952c542e735b0a919a9ca36be85a563e122572930b0a2ca541bad7c66a8a98c6c274793e4fa5483e4af0f13b1f9d854b3617399393b5152d12da7a869dc543e9123894f4a8bf1b2428ac462ea311599866d7e361fc58c6c58c542729d3fc84123153fb366e4842fd1b03217158b8792ce9088920ca0a7eea9d3342cf414851228d2194a44b389da069d9099b3993b2c4ed338aa364c52d8ba3e274892a450512c52730b878a0a24292a097d129f141449f2911412ea0e4e12d49df29d2a57e2a60a2762444d9224f1ae83390ba1c8ea7911743e865064e4448894328e830f45d8a8907f47d0f3d8798e889274754faa642c1)
(br 87
(k 9 15 0x7340c83112bf22b0513acd03aa7d52081bbcb28708754a254a21677c84cd4ec444d93a48c2a60e47e471d4a8b10754d88e9d512a911d9093b81a74f6fd0570fd46cef2ba3f2319a82843e3aa91364ab3637332991522a224ea52c8410b649f5fb0522a1b4897e91d2c50b83a543b90f1393e9d4be1d52acd3988a8f6ef0a983ccc918f63e63683c7c5f8f93aa0a2fd4a32466cdcef8a9fe069910127c789d442ceacd4c9224d51523abf24e2247ba291d8ac8483a2a3d91941b353a1035fa749110e4cb354a2668306d22506115484aa894f90b48c9c3f4454e633c2e72cd27248e321cd3220c39bf4ef44c752acb22a264911de54d14ea0fa9b21e0ab454f8574bb418ea258a5287d22c87a023aa242991d81a657e0ea992460ac112aa4a0e6584355544a742f99691122952e891325322458212327106cd11d3e5233b24e2463f5f04eb360e324cd8da22558c83c9f43ea644fa02890c99d9234e68a19444992419564e4e487c9c1ad933b06b20d131d8aa741e41ae3a894fa55fa294c9196910ca8a9392648fa1e8ba254b1d0fa2454b2714a4e87d4cb34a1a7e6685f2253e41c2f8d73948a561647c7c91f8ed7d0b778f9106790c243a943ca5442e825050ba49de24e8bd643dd14304fdafa2f1d41835c9c49cd6c128af14fa258aa3)
(br 102
(k 9 14 0x11d163392544d52d476b2a2a729108e99c975492afd20e54e3699033ce50e48a8c25a9dc650b93a3e2773f1f32d1f29d8790f1471f8d896aec42d3b8c8658fce48dc7447e6a8ea5a4752d13b199dc3e0e4fd0f1472724e4667e87cec8d96651c7dfa7729e8f9f24dc5f2627cc7d3229225532264aa9c5f32d1514c9531512aa482aa0d331d83848e3a95121504ce8daa44de2a48e42246bf2c71f98a65fb030754d91a454b1cfd234a81ce7e91a544aaa42549725a8d87c1ce228e3fd3cbf12a2560242d0e2fc5fa386712b011fcfc464ae46cfd22b4314b19a38a50e69585c3cf60e2a51f285a329d0be389068d10e4191aa908d1c6321ec8d54a55460fca79348287322c674693f4dd4f96b14a3a3a294c587881934c59b852c3eda770aa19d8a19c793a86726f2d3fa6c628f622a554149fb14be8308d3a86713f8597d764e446c8433c2cae954cc44255fa908952463610648ccc4b53946c5c3a86b4888d265072709cc552146ce225b0746e326fa782762b330b3908992762b3720645507273f89523a9910193a757e2644e885a741f265b1a468d2469533ce44e9324684c9cd2b1d01c65a87529194ec044748d166b1c2e724c88da95152cc43a56320eb3940d2d4551b7ca463ecb)
(k 9 16 0x12b394554620e8dab439b043063a41d4d85a8e4e152a314545546ef0ad77a544c9010e2809de2ad15052369ca9a41e3a955190746d5a60c9e061e33523e77d1477c544dd4f57d1577c848c93977a54183590c1ac8ab454d44fc55463bc224d69f4a83f86b4fa74b1aa297131515154e97c264ca8ab06432765a448891f7e881bf44e83daa65b118a9231df0304abbe462762b112228a87f45d0f62b064222a9194381bf4548f24e8c560c457e1038d8ef47dfa9511f7e8ef60afc818254754cc7dfa12b1f5691560c841e41fe06997e833c0cad60c16629b0ce1232d1544563a675184aa0a51cfc3990f51cb60e414bf1522a672a360a3647c6713b19de21c53a54c3c9fa3ead087a8de30709d23a87aa65b1b20a43d7e15b2712187ced46c13b84752a2a4969cd7e42c9d10b5b4be3bced470f2565691f42e1e2170f3be3b210ef828a950c9f8a387c2e7628cbf2563b158891f43ca799c9d0cead0ef9692d1df1d548bf1dea34ec4487867244be12254cb52a11d54cb438a757f071214aa0a3bca397d471b23e77893c7cef8291f127879dc5498a9397c98bbd463bc8ea041de1e33a357ec18192111548632464bf4f2064e64258c738589dc86331f22abf0971cec68a8914760623b218dbbc4e8a36086b48848a8c2fc0e3e27446b049177880a744c91ac15fc9d96a5))))
(br 79
(br 122
(k 7 12 0x8ba0a8520a589520bebb4298c3dd3a15e892947b9085f83da0def4317f0b8a9151ed5311032c55ee5fa0a4e5154161649c829cd175d882a14b922ab11157ba0aa941c1c828b131a4222f4342e2a18c8393b2c3a8a194354a0e2e115444ea4c62e837b896a4e6322e939cc4569b335f8631cc831e4b92a60ac1046d1b31a7888bdd1b223214567e4c460c868615b7cc6c90b064e22f0f22e4fd0f1549e16a3)
(br 87
(k 8 11 0x3dd05459961acb12563b5318a49e16454f9305367324e224c112a429394fd274497dfa21432a258a0bf0f41d17139ad8a50d68922e4ca0a5faa8b797c1cc5c8a915304ca9921e932785a8c305078e9078290728c93b2c839463f59689121414fe7bb062e831fa8a962233153f60a23f050b92f9434185f20d8a4dbde8a3c4fd4845892a90a663a4850520c12a994148e41862ce485bf4bea31fa0fa6520c2a9e64282b2e4f23)
(k 9 15 0x41d2751a9412383aec4a84cc6d392f88d25c89548c560a8e4e136991364189551c5e3a2a48541c2a60a5fb0458d393061623285c5e3a415231f31742e4ea3528a90e6518f1918b1aec5da16a38bc1c28cca4c60a4151a20c3d9cca34abf4828a34154ac121e415fa8d83d982730fd93a8e160957ea3727414f79196d732d23a988f7918b98d9150735ccc45cc8dfa22e829f2731ee82c8d8246cc127260c747ca3211b393c616455398e8f90b682c2e4ea522a788f146c8ba47398c92345d0521d5246e4e8590f12e3293a4a97cb384d274952fc8dfab951c7c305ee8a87ea2a7bab44aafc829eec14d8256bea32425f8ad3c8a554879265829b8e8515ee9d14a514ea28c3ac16367baa4518a9828a387848d37457bb0426d8229f2d0833ac1553152628ba4613aa3073a388745cf74194691d14ca1ee658a93118291a360a0be82cc49d07b25d06490e69192e794abf5731100d24ca8c7925e4ebb48882a351926e17e2f212331513a2fc5fd25198a9222fc34a8d8327528631464aa442956218d1751a7482b042443fa7485a2f31438968ca0ab2d272654ecd491c669f1522a8588aa3285a8e3e48e0ef11314553741c5897f233191f4550b48d0e1471f10737177238284e5154492e60897306a34f065a5a6a28e725f8bbf43045f19a0a232a4d35058a88da24a52368694182b045fc54c61fa48a2aa38b8c10aa4e8f260a8e161fa8ad9d0591c9d72cb)))
(br 133
(br 67
(k 7 12 0x8fcc52732c1e4fd5895a4454a29536266a56594c5895243cef2354a176b17e8511ec57a22a5568af15eb104de72cd49d5ea5659cc98896a14a93340db153354a4c9949090f969317ba362221e5691f98a65fa3dd96b30f224296ac4a53283356252994fd9388788795e8fa9672cd3d4ce24e7ac3c88cfd764c5274ecaf0cb1f24e8fbd48a8af52b2d223f49dc54908cb2be2a78a955aa3)
(k 9 15 0x66994bf19a5fd347795e5fc147a9012b60ab120ac92226595e2bc57cdcef2924cd3788c3e3a2bca366a644595e5993f4ec5cc3cad518ad1123ac3c78a1e4156651ae45fa2a7891f4dcc42c55e778a5bf63e838b330496c561f1d10f4d8735793f43d46cd4c8578456767ac3c7acfc3d67f1f51ce478c1c5c847d473b8ebf5923f07eac4e62b48a99a7aac48299a46a95162b49195a7912354afc05399b057ea51fac94d8cb17e3d5ee2359b11598324912fa65051398f91588c7426622cd0cd278a52f95a235221365cce4fd64ced474715a5189b2cc7aa8e2e0953dccd458cd59946650b33aafc5985cc453922a4289557ab49151cec30536598672b49151c5d4a0ad254f2732ec3dd4a276f75c99a10f3be427bd0d5e8b1e2192af9083690a535f85fcc5ee2a6a6a8f1166a6c7b89b5facc529726692719cc9065315559ca463e26c4db044d52d7ea7288ae61e4c53b2e450d3b255e22546d8a90a9b0cecd5f91d49c669ee8157a8d325705c8cd5894a8b32c4752783996af9185295a8b1053dd4a4b48532cf558a3c304ad5283ac1d322947b91d9ba6596af3984eac43349d9ea2b55f1583996a517e5c865c851d57a65664552d32c43e5a65b34f521eaf2629390750d4d19657ce457996918b9214b4a6c9e0a17339182ad12d389194e52a65a4676a517249c42ced5e2771506b54ce5eac9192529221472fcb4cb8e89513f9c97c2465acb669554c44554b4993852973393245c996919d887c74649233b0912f8ee4e6aa326932757a65466f))
(br 139
(k 9 14 0x11a7ca8ccb14665c742cca39d8f765ae4244bb51b343f5467b8feaf15a286fd41d5e5d8f52bd662e47eabc4a95246bd42cc4a907469ae3a7cced46c90f78c87b9cd1a2fc65b356648c4ecca49e2af90ad9dc7456a342b87ccecd69151a94819ea19afd0f58a92d81c1c3365a7ac6d663d4af4185db34f51318185db365a41d437a86b20d5f8315a5c847aed9a57c8c2f91e7e8b9648b9568af41ced46066a1466a369ea312d2031b4e59a7ea2a8f106af65ac42fd055c8bb668a332c569769b176196917b8c182ae45189b5db351a28cbf17226d76cd7c8b328c5d9662ed472d0fd455471f136454c5519075dc0c5f99a51b2e3a2cc59946b910a2fe0622aa33f63e9b1075488d51bd5924651d3e48d12d4e51b669ee11a7ca14ad3facc829ee23d9a454c15fa6c3053919c9dab4819ea8f86f65a463a19c8aab4819ea8f996917ca8d4a1969d08ccee0afd12e23c975693b1515a4551e6589cc3cad51a9412ebb4291520d1e22ac92ed460be9d65bd480887a028f5989cc05460b3a79bc7f12d444f5a7a5d76cd5898c32cae2230f244ad7b896bf45c99b1132d7613651bf5922943353151ce4528b328d9b111722ed9afd19a15a9152b2d1a2bc788af2167249e2aad20640d9a969438ac4481b2df21644a9323d4cd388732cd1ebb20cad02bd06954147b95e4ec557223cbb66bf47b95e7a8fd6491147d5a4452d334f519a7aa3d76a32723364e1846d1e47aa74af4189ca2b1f568fd4b44ec547cbd42cd1ecd5db2d6287)
(br 145
(k 9 16 0x46c52a7f111930715e19b3f3bcbf528839deaf648fc518fd5f8fd82c7c4651f2fcef4ed4a272779323f593455784e54a3f66bdc2fc8297ec94d83262a7ea54bf1118aa367ec147eac5720978aa542c95a12f159dac43bd1588a37051def71827bafd4a4fc8f3bcbf11e77875275520f73ac457e990be77888cec992367ec14cb47ac59b47077c0d7222a9122aa51153f63eb9192af51877ae48a9faaf5891d324648af4cbf57e2bc276b12fd4a264c957bbe421fa3f6233f16257a067ea36ef668bf1198f97e26ddea51de5fb344c9223bd5a64abdee571760c56085f40d7727518f13f48abdc4a97e829ef2d1e2cb5c851996b92a481996bb66880bf4245472715af75791d105968692bc77b2e2a2545799715095cb663057eae46584491f153153214642a0657bf4cb41cf7418a324e63237058089fa8c82a3ccb5db3562146ef09151c9c6094322a81ce546166cd8d90346d97470cb5899a5f89da433f1155684cc0523275195c57a0e4ed5a2769115e31676ad51bdd4a6f08cbdd5e4fcf73bd1540c7bc7c1de7b909eeaf0b13dd3f3bc66c7c2c58aaf8c8ef47e0647c47def3b8aa8e722e48ab34af2729aa331f2020f92c6c34f8a84493258b345c8b166d853981bbc41922808af568bf5d8bb15e57282a519a5688f2fd76b1a687795f199cc9d962a42a4b1a3bbc2e4af549df15484579152a5721d4ad52bdc4795e4ccbb9fa3e50c7b1065da3deecd88880abc32ae441976cd0b241a0225d5a5d9a4338a94195a207275da345f8ae20b638f8cd2bdee7b051c7d035c91f282a2bdc2e5465757b2451906202a3648419769513f8ca63050cb9da4f155c828d8b0115e7ba0cbb66ac5fa87)
(k 8 15 0xf92948686694b0f8ca2ab11661245717e827ca4443d194291f7a8b12762ac90ef3d91f519e27b9270f6f78684850d46546a52cc8fbe61e24e77c86062147d0f6a98a91943c4e61a8c8919090f465e2a521ef909d87883578b17bc5686ad0a19527b3a87b2cca3879064649d1e4a95690328aaa9063bd4b2d25aa1c55f20cd2a566592b43d43db3642464c596866aa62a1ec54c55ee8358c442c8b34195a2cc59964455728312e3d966adb28ad5048d22a579ec8c8f78a8af2e63ea30fe8facd92057c551e8319ab311593915879ee56992a358bf42429389d2be2ab1419194552221af123e579f31509d8aac441519246428aa955acb))))))))))
(br 121
(br 122
(br 135
(k 9 15 0x59d0d25aef27288cdc90a72272ef3e854a9e1a3149c952a707b13a3eaae420fa62aae5aef44d6c42c2a41ed627325ac3858c323a7b5dd0d1e2ec42cb94f96249511549ed7e186a312566a42b10a320d124452e48539444f6a977cfca883daa65a5242255743152bf29e4250ca79ca944f9272a4c5558a51530d156c553855c9d0514a828a0a167d315472d08314a55d24fa2ae87217790b242969ec85a7c25a8754aad7ec109d5891d4b54625a44553331394692d779535b29cf62c45292d58ccc62a9d1633425452d434698a799cc74ad98a998a09ccc3a1cb42f8de293115066650567334ae53c9d562aaa4c4423452d75469e6731d13f08d2a53f3347c9456d433c88d25491215921e4852a692276a3336732d5dc1c609431135b96828d929110b44b348581ed6266a35729d9281ec6491b511773f54c9442cbb429825494756c43c2d132da4866953258894916e2869d46a240c141c347f90e89ad97653aa64216e548a19751b210a52a51a21592a312553d43a39214b6b62352d5d92d49616870b92051a11a9d55b3672b3)
(k 9 18 0x10725d6228c95a5d7225c359070754c14274859e46d25d964a44eaa45466a889e454c152d83aac8693192a521830b77883ce41fc9cc9e0e9d3348eb06824948ea4ab908ba6e598cb988b91965f83a36a329041ea28d94aa41074ea365241cb392b3424e3ac15f81e67241cb3a8a44949070aa21cea10f5142ace4a86aa5922a2a9262cd3060a2a2b3262325665a48f17f319b8cb93c2c778491e4a9186488ab54d8497a9655ce60e41d4f4bcbf60c742ec668de2faae0e53d660a52a6926b2aca7aed0b5f8b72528d65c5e5b030549628f9b92b2ce022945b94b017788e91d80a16ef0b105f8698a79538c5254b177cdd5614a548444f6a99ba3c1bc86a5d5224f11434c560a9c979297f86686f54ca69eb3828b109c9ee6ea911e86a6227286a5d52a7091558972021f6727b54962ef04b51a85cbd0548892a72ff24b4f54acd931b256658cb598b7295de32c4dd315bbbe0614340d832718650d310f2889830d3f81d4a960c453f3712795bfc26ec188896a9496cc4a3a82c181bbd5612d5892d52877a9582690b34e88d25a8552ca45593e27c974e87b2a277a5d62609e48881ace6a52ccc1818a70f73786855b05fea95f877a942cd1a25aa577d244b966196235665f9de8552ca44f9273bd560cb46d7d273bd621de85609e404fd6e5e9fafc92a92ef1832b35827eb69715977a94fa2fc9f98283182a786892ced2b2573f08db2a1b2f59aa60b21))
(br 102
(br 131
(k 9 16 0x9661cac8b16e589ad0b2ec27d6e58b2c27c8d1feb14589f2c5960c62fa7c8f196975dc8c9d90b1ac98aee5a1773f1067f2568f0d65da7e2216e992941f5321f5315ca7d97050bb2ae329fc98c2e5a12d98a8662a561e4cb3f1493b98a7f0d69f8886b3fc418d69f2a2234992465a4d53a7f65aac2cd0a888cb4a4528734fc457e0cb4c8a9a4c942dccb52953290c52dd322347b5494b4fc460af71965183dbdd665d8a332c519965da657e09d4ca34c525a6f2a24dd4349c236225263b5f122475334f969fc2a32b50e3a4451d0be39ca51abf55c0c2ee5a11d3baac9688f38966bb25a11e712ce4a2ce3a7ba48a32cc5484eaa4a52ce767b0a3274b3469555252ebb25a81aae5207320c469de86598731dd8aab28692a9211a9db6aec92a923deda27e867b88c3c167172ab2914b499681673b94c3c294ab2ce92234a526677253b88597ea511635a16b707f42d4ab3428619662ccf62fcd6a51463d83dc957699099928999687f21e8d30e52ab8181fc2ce4aff46a16ab11a4d4b723498ae64a0fe35aacb993a7d96f1)
(br 119
(k 7 10 0x28c8d5b8a554c6c32dfe808b12a48da8e07231fe7e81ee5a990a396a961610b51a469925635a1651996a581afc266620f665a9440e62b19189896e9912e0fb314cac44fcf64fd2d4baa465a621cca4b2cd6a590c142a4b1294f60f661aa48592eb72eca5968a58185b05754921475255894a7b12d4baee930f)
(br 128
(k 7 12 0x8f2cccb054c6e6e4ae4f2d04fcc588cdc53e072341840d2d3fcdc5052688a5b3f3fd6624e9127496a9596ab256658b742c7faa5662228f2ce3620c5494b2b16252b2e4f050ab418a5478b72ac85ae59613f3fd569123a8587f42e6e42e7e4adfea559bc4629664e889172fd2a4c54f82467962a54444f659aa55640d2b06981b149692b1ae06a926e7892f51d3f908a996c2d4abf)
(k 9 15 0x4b50f2461333148d562a4c53dc445b92355c0c78896a2281ac42229d3daee1e46c2960a8b20a87a22819ee6e8f2222ecf78195b2363da16519114e91140c526b67ba167754a361e0314b28d52923292e44786d498499b5060b2369dc7f0da9327e6b46aa60a07bc0e523dcff43d12a578842d273913781ca41fe6e3f5119f903a789d2461e287037faa556b30b12ecb3818b3524b91729f05f1b47b98a6446a960a20a9f2cde227c81d7c3ca0a2347f81d3c91bfd56cb0b922546598b91527b21e858fd65a253e2748d0ff1fa85cc52a4b5032068d629e491887cb5113d88d59aa55622e4de1731197230be42d136d0cb91bfc888f785843d0c8f879ed321ecc5151819968d065a360687890a1e16890ff3c63a314f60feab28c931ee169921e43d0b9681ad1b6d12d389ee220d68d3fe06a952afc819034199640cf75984c45896e54a3cb396c452e04fa55253167f111237fc0c7ea0624b3f53e2229248e53037facc263274f911a79fecb55865bf50b2943fe0642cff65aac7fa0685acde22641ed32ab04badcc5a4ac45893eb927e888f791aa45c888ae549588c549d4a253231259fc45528f13e7f9315b94a5256227c975cb2c236922348db16525c890a4c90a922364b2d1295251b0327f1154ace0a484167498bbf427dee2a643050b325e46a964213a93126ff8ec0c4c53210e484c2a5ac93b548a8a7e935cc2c909fa9690b50cb314fa4a62fd9fc457f2b))))
(br 97
(k 9 14 0x414838ff5994b193043bdfe3be162cd373be0b210c98592582897152b349e32fd2869ba0225cb3166ff25e22dfea58c919858ab2ec4b91f5b24e99c9493c2e0ef10a352c54bdd2178859c84fd3c6160a52a5e27ec9459a6e4fe56295df2182878c1cac8fa9711a4b87f9ade2a51fe789fa3fca77bace323bc60a9c2ee0e28ca5779f4859768f0a7a5a16b3879073c426ea4c85de83839bbe63050fd4c482a9497539313f5de2726f216f18392f236ff59c66ae8524e82a1e43c4154a2168558cdd1e40454c144154a215628f95897c645889797c0495a370524a3c66e8ea630b10a4e8a992c3d66232fd0fa29663051822ad4a98c2c42d5223d762ad8252c3dde564359772f0d7051334595605f429f43c992254d28f5dc3c2ce4a8c88b2ee1ef783cb42ccaca3e56838fd23c9b94a4ba0e9f08395bbe324acb309f9bc8495bf4528c14adfaef5592710d2ce433729e1525cbf67f2b1070706d294c193bbe0a29c42a3c428f72ad0b54acc274a75287ba743dca7a7a156719143458b350d5610a4ad0d7707156538a7418a5306aa1773f478859947b2724aa5b07242c10f655a9686ef87c4486878a964a46cfd49e6210d36c6c93aad0b1053c6168f9b9250c99790f46e4b4f21e549213f8a93dca88b67fa5892ac4f70c93f87f54c163619282c6d2d49497cc6173759882b0493d3482ab3311e24b60a2c4a48ad3cc14f1a6a3cafa9e2a43daa2c9978a948490b24f1415feb39581e296cbd2e23e1ebb1450d75197cac378b387aae0e304790794b6624852d529311aca760c1429c53a7662c912d4486b1f53a2429d12535cb54a06b9ca7435cb60e274a5946294a3a54932d98846a1f55242a51230560aaddf03)
(br 127
(br 101
(k 8 13 0x4344950d46c8c9490d4944ccc6a243582bf4142361a2360a1625c848acd1a52ce632f70a557e1a4950d0c193cac9395f1323cc351a77c8d5649531042c8cc186a345593a52bbd7e2943bcd34924611af79888d59a641767d436462b499989e427d0a4c51a528a523532c18282450b2315a4e82a93a7b4a84c9627b1325897d0b312769c89d11a5fa1497a666211a5fa145597e9d86a941551a20c156a211d174adee8d42855a953ab38cc849085721d621131d0f3235588ea432b4942e45ca763b315f94948e0a17e2cc8c2360a3068b0aa9d3dd2b31058a7572b38cbf44f898a7d765383e87ba35672b4045693331908a72b5212fc98a563a4bc5981767d2ce8b0546c8c2dd5a5394b4153e55c9e0e0b39a8b342a6421696909eead12122c5696ef798a5632f1)
(br 129
(k 8 13 0x98bf49794a32663511e2c50b155d0c5d93314b4355afc28aa8a3454b24bf97a7646cf70f13244c86b54afd76558f74163751a79693c4245575117e9d3de86b324662923548aba189d3dc64cbd051934359899214c13145d956a95fc347899248d1a325055c854d34a0a42c1242f149890a3a58c9c4854a8d558b72ac649e282cc47bc8d061fab92628d0d25893a5c8c55288d1c4a72e5829313148c48692c146aad7e243053c4649e2610a9909514857e2bf21649e25252928aa4aa60a0f6f791a347895d82ae5672b1564c5922fc3d9494e557238e8a530454982529ac183651275f3ecad2507b6495629cab91cc6421827b0f260aac2467da498298c860aef)
(br 73
(k 8 13 0x46dde86c84778972c5662a21ee96831259c8a912285a8906b37b8b92965892a62cc4a590a9727620c8724ab9978837bacdfa25c4894aa7048a152e5353b52bbc328914294ab390c648c966958b38d83dc98a9e564c5de2e567197e825cc1349224ed4aa713f5487d4b87352bbc1fa54cfcc1ada362451918254c367623656b390c1486a32494429828d3bc276b6276962149d95a77199084b90a25cf24ec651708d276321828da49515ccadfabf1210d7199781ec45a96334b3de862333b598b93143154a5cc94a58b92965e9dc657e2a4b9172bf172a71eeb32333b9594b1565f9224bd052fd4a4c4b35cc949d97e97898a546b29ab2a6a7912a8ba5c660ef1)
(k 9 14 0x589525397e59c841f43ed2460cc6428dbbd070a72fe5229cbf7b859aa4610c114ea959a36430d08d20a990aaad29a98a54244f645a964226459916a5788177555352aef12a62a9dfb1917e4142c4a5909fb1916e52c1c78a1f434587e8a52c4a990bbc3693a4b84ab24b954a9c789ee1530d60afcf6232a90a994a728cc3c82a32fd17e16d5220a8daa64a13a8daa633212328291990bc5662c4a92cc3c5219f9ee6b0b34c94a60859a0e8ca95e23c4fd1dec14b882a4a8cbc41f5de59c8459a330f07d52e32f7549ec3f4f1598ad294c120afd77a0e8b1828c8a74651d7e90f41d1910583a35e2266bf27eb327eef90aae927710d0a5316b6789fa7bc6448d317e90d4c642bb5f82de630546c2948dcc5171977878c044c52f7ea4211b5b1c5ee4d637195983de432b41c1dec9908c98dcc45f9922a4bf7892109990acd3182c942cca714ea9828a95f8a72fdee0bb4694e5fca61f0d07b548ef242bf5d8975b94e3f51b0c9359764e94f21598b32fc8d88b789ac9097ea75285966321262594fa52ce45f8fd48490d6d661a50615c7b53d4563199d9211626b16e4f96c41d3e3bc8d314628faa906b90a957e43c98c854e7b1215884661f435385894e7ec15de83a2c9887d13ec5243315f89892f2177a0ebb232829197e8a51762eca72c517198788b17ea520b01117194ae4220a994ac176459a51b197bace9285))))
(br 92
(br 120
(k 8 13 0x3da3c46ace1e3243da3cb383c9442d4b1905997f0b8c89916642d7ea586897cccf72ed0b83885c1c468754c8bf5653152c342652a0d68b52c64d33b0a93aa4a17f2b21a929ae2e2dc8d43483a5f191771742e622553f0a5869fb2f0fd5fd5e3a42c468ea1ef2b4bcbf52c3425ca597c6455e0a52897aa43787947a364a8cc1e762173721682cac1bc9f45898c16170793a4c166997e91a126a724e49e4b0720e538fe5e167250979ee4b07878829549599c839075b9e48692f2765da364af747885a648ea16a55fc0c56885a4f0508d92a32f712f2f2fd322470542c8282a9833586a3285cbc5f93382905a7c1c808792560e1e6160a790e0e7925cc182c9d3ecb)
(k 9 15 0x325053dc8ca1a4aa4a4950da2c3c64a0a415ee9332c43e4a0a72ce4a77b2498c168b030b325c405dec94989788850539868bf88a350b465ee3bc4e51b0d46446a0e555de2ed2707bb3c1cefa2c461e125978794e497d451e8d2aa2c68aef2461628d42d661665d8f68d86858aec7b176163513da360e77c3c24683c45294c51a24698c45de0bb92c8c4951b0709946cc6a2bf24e24a93a172f2fe6213192d460e28b2977b26069d077cee324453b8282356624d4b192fc5288d59c15ee46505494a5106599190f73952cec3beba1e452afd073be8b118788f3bc9592377c14598b31ed4b0f2fe06a9052bbe067b852c343a824d1a85cc40d69346c754b035f8b32228b0f65254610e518f74588bbc9a9395287b81c361e1eccb25288cac43d6707404a29455284ad0346d274129f2946c345ba1611aef81cc60ac11462cccb3bd0e4a8aaa55624943be073103dac49577c451a1670311da48652869588bbe1e1971743c2565711095889de1949580c7481a93250cb26f038588d27e248f29588cc57e43cef25e5f90f7791780cd48592681c959243c275de1969f3cd2c77a8c2b6b33b8970bab349cbc24c13a9332e9e9da3567252761768f11e77cec49d1ecb918479df3b32d2e11e7797f114ec939eecb98a563249449c59d2657110fa9192f46c95997274b93711b9dcbd67190f24c8cb3bc97a2291d5c88cfc65927274a89dc644f933233e89f22c971768199c65a4abf1e4c146cc60afd))
(br 82
(br 120
(k 9 14 0x46cad1917e17e7b5392b45c22d4f2f49c341ec8b4291917e891fcf71ae5a494448d2c52351949c1c1ec448d2c52369e4ad175f8c15443592b3db165f0326e10f2d484f78b9374f82fcb67e29c5392c87978a703de9a93304d20fe934c92c1fd32448a31ed0a5f0934c912875fc2c858ab22d4e41447c2e5612a51a2c82aac979acb2a0a22cab159a49ae5b0b83c9c2ccbf49eca2fc6b183278093f26f652fe164ad372fc359515fc065a0d62ae86a72cc4955285afd2b81c7421b2f3dc4992d8592a8290d7bcdc4be1a829ee0b6871be172b4792d4647b0379ad46829292a5ee8d07f3dcf63dd161b5264351935cbc258f64656e4b51937c2e0e41d0f1530503fc86068392187d9487c74232879b8959be7e87c2d664952107b83c6435862c35194990743c629530d0aa86c64f72f10d54a331d096232839bd464745466f0d464f61b52f465264351943c2d7f3b)
(br 95
(k 8 15 0x4ed0b4ac8895996aa21df1d276a8c2d321df1d09dbbe8a21a4759659a8a36529d256a8a5a5452d9daa49491714e65cbcef0d28d22f0b989495552d0cb94a928d8eb0496a2240c3dcb51154982216b3129465114b552609ee770f232ada566583d97e16235190970b4e88d1270b32d8218296c2c4e98225a7b54c45299dbdc469de058d334aecb473dd96858c895996970ef3da5628f19126ef65a160a52ca5b04610a727c4152d4648da39ecbe1649943a16164bc8d22e21e5f0b10a60865cbca5c2d32ef81888a0665a2477a641f65a46b044451a3bd2b96aa63a08d86d4486a1e1ae07432562cc7b86aa41dc7f258852a4f61dc7f0775492d429ee8e3dcde274852a50f0b060c150b65854cb485a6639b04f6ef1520d67b10b358735386b59a14aa43c1dd970b4ec667721)
(k 9 15 0x484c12a53b49c3bccb60952182c5242ef46446cf7479de59aa676116ef182a793cbc34a32549964b64e9f149266426095230441d2baca64a993859996265df211321332198b04839de59aa6770b0a49525194eef0a95994e65c364225449552b132c77a8c9093a54acc3da9e0644445a77077b825a81acd224ac42a4eef908ef32d832920e77a4a1ed2b41c86a2292accef9daa60a445054bd3b25727216ef0932748511e37b2e72f7065cbc539a4ef428cb938274855390514f0d599972f29252e16ef9dc863213744525549ec23cf63dd1707216459212a454cecf6ef0f6a70a958854c945f51856e730d1529c8a790c6676b387a341ed624351953882c0c46a3293a9e5625a7b2be979ac2a4f645c3e0e1628b0c182a228190f21f2d14987a5b218e90f10f2d0fa98c86767b09daa606276a98881a4e721829218c9adde57d272dcef16e4164e4c50d8c835b05df2165a5c85a0a2350b25a4b50560bbe0613226606103a3a6616ef9090318254c450f14777a2287c84488cb60a323bd530527e87c2e4e1dea91451532d77a8c435119ba7e87888c8ca1c3c1ad532d77c863aab)))
(k 8 14 0xb341cef4649091941d4699878a72cde2484f11464ac3c4861eb73b862a34809de3160ea310143d66146c520e955b9de5a4648090d9b9df2114e59bc5261deab0ad97bc59614b5bc1c5bbbc19692cbd1a77c8c28c958392377aac97bc4a1853d14c52560e50dde2970710b51ace4b0f818f14dc4652d305df0f06d09f90c666e4c4c1958974c498b05df0512e305264acef96c04459565d88b2acbb9685496f3b20a458c53ca4c5b9572d78c1c5b921416561053598aa90c182a9d2641d463bc87993075d9234c4c120aa70be9292b070ada29654b51d4aa4a4c4c182bbd57031074052e8c9072542f92ead7894b20e85a544c5014f901779832155b2e4e91)))))))
(br 129
(br 85
(br 119
(br 96
(k 8 14 0x4452d0eb313145787b61c94216a9d65414494148bd4454faa1a623588d272a0bd41b683318f92d495312634385875294928faa1c3c98a52a0c7c7a8911664b0baca1c24b1fac8c52831f2826b93a6221f0b7aa8c23423587592761d6829125b31928ff4c62a244751c47d1ac590b23e92d35aa499528af0f61ed3246a958a4ec96d1c146893e94b417ac841aca7a093b2b90f4693743d0185afc92a5a9888f8913598a8dac9470eb210833ad055218b2123e53a17314c86b14ac547c8acc65305)
(k 9 15 0x3f47ea423f662b7242cb098a65366189c8f544992950958ea648e9322ca94da2947e81acb2a5889ec3d94a1ad87070871393ea55ea21c9552adc50e3a2248e91a449ad8652c3dd0deaa35487a8992264aa326252931929310957aa3b159cadcb0a4a9c932cb07b5d9592b9273594348d470748cb414aa32c62a3241b53264a6dfa504388aca9a25c6d9c9f56e11a44a9e5f51bd44054629e7b202a335a945295547d2a9b5484747b9c86f1ac7b96d646591f2f91d42cd6a306b52a464749998c85231b02c912a521e8e91d948b728c619ca54998a84a90f4b58a8908ad2539484fa997e83aa54399f44387720d2ab702cc450e223054d9327b54841cba20c7b10e90a264a45672b72829486b9cb2c990b0d0525449320d6959ca8d22af25a3d6422bc6295b451fa96897909f447e7265bd69a3f5112aa62c6c8f98aa324e485397fb2e46444911ea3d6f3390c98e89561bf48e95e4edea255872d83861cb5111864d906fd044a729b4a88fc9522b70834a885c9522cb10630d764e522a32367e9054891d12a17cea7b0eb0b4da666279035c954624b2d6584d95e1eca361d1446d0b96a520f6c94b6427d22296a421472d80a969a242fd4451b2424b521a49459491f1624a9f672cb1393ea3ea3919214a48e91d51ce428e9224c57d0c7d9c9948892a1fe9929294b2d7e187294e5475511d888f5252a4a731d51cb62a4a49c89c97d471d0998e946a52724dd279483dce676f506b1ec7eaf1233e8de35b0e0e4e4891fa20e72791394a8f258a432312124512444f32d25ac91224854a9910b51e6e17e8d24a7991925252955643cafeaa42d1d4e4a3a0c9196b2c54d0b1862fd1e5a91a8e629d))
(br 143
(br 101
(k 8 14 0x115a19397ea7444a94991365ba4448982c492d13282c85398589528ea9a8279246a99f2fd28e5550551ec62fc95416a70b4dcc4608b7216a34887887360afd3614a89216992448a8fd91a7491a555f1d042d5a9b27495225291e339122f930860ca451e167ecc47ea7323262a08a52c672f946bfc203071fb313c89b294952828ea4491a36521d46d1e49123a4890b234ea7312d85a0e8a9fd322648d40452a2a917cb345664a414ea282a520aa09d4ad25a4a68291a690b06b4aab25f89166d5492a3660d0460c1448cb6623c419b1d246bf2d15e12b5948d060f27)
(br 96
(k 8 14 0x14e750ad4c5365789b61c940f65ba6e3a7fb145498af50569223aa34777f93721725988809ddea1313ad54a53d47ca530114157cee405362356725aca1c8ba3aa08f523a7a99c43ab46194a8e9eb013b83e54b491eb012162b491afc94d6a32a69391a878a54c4f596854a95590eeff24b271129cbd6832111a3d61e3d6020cec511aa51d501136a71021d51226d1b258eafc48853937314c890a4b59505523fd274c65305)
(k 9 15 0x3c4a924e53d275fa7493966910f21230b98a6c485053a88d3399241522ff2863fca93b87b25536af2628aa46cd14a1f2794153626d5e7f9313e59b1b12a928c550cce3e52380896952c315e9d64833a9444abd7e254c940493a160bf0b98805f4acb63aa98a90b1c47aa35f33914a8e8f98084eb0d9249c96aa50b4c454c54f948c94d6a3143262677889490b3c6727c99c82c6d2211d9cc8c628f14e54592a373112578be4f222a8db0d1d3e47fd0c8e92198c2c989f3274eab48e9ea66a4e4b4cd6182761e8a99a78d4c62c8cae47496bd44b63acd2be2e2744aa449693a0d69ca55232714111b392f92945432682274917ccb42444a9e49da089d7cce4e2f513a1dc3bce52a5684b5394697d46c312a4894911a48be4e22565f1dd32cdafc1c32491519273d51d1ed2a234952459a095579fe7912d528a52555ef114a2bcff3d8f512b1d83aa498a0e234997cb34ee4550521c24478a726d988618aa547f9f246d39254a2a5aa0c966279048c94999891d8a899245f2cd4d85492246c144c6c62965a871523e492aa51a4b51b48b3566b727283a2a918c941cf9938f91929cd649cd158652545155454953ece5fe0b390a02a9242993e59a12d83a4701125a1be493915959073e65b491155194e41d23929234552b398e84aadc919369916e0ee2fb348da6d327524639959274aca35367c9231ccff2a6a3963398a74949591a6d320f2255329b9c99c438f9264e61e3479c83b9254d94e7991ab662fd)))
(br 131
(k 9 15 0xf557c475eaa949cc51867aabe14a4895e4e11ac30d6a508d96bd552264893d58aa30ae8babe274f14b43d5775f93830e5a8a9414e63a7d1ea0bb2d8e8f123b2d269ad5262a543e5224753245c96be5114751a25b01475522349962b3450c7d3152a2459ac1895274a530ccd0c11c64e91358950e6f514a488e71d14a48c9d264b4418d6245262649ca5a714a8f558c9c4a94a1ec80ac41ee5b1d7a986a925a4a9eac52627c92d808a91332d8eb369e6f29e53c38d7dea0e29d588494f291117aaa6495a029d3c48ea4e8b8bb47517a792b32c65a34949f29119641a66bf2d669fc4194e4b52a1762fa8c958e83b94e955284696e28cc193d0493a5a9cc748a871968594e2519e67260cedea1f4549fa9529cb3619290c5929e4496b22ce9228aa9236529d286a492750cc5409872d66c3c3c4a9a888eaa65a0a92fc744c8e33b0713f91d37c9d3a2049323a33a35822544a91a792969b843ea28d2f8879c676474a2aa3290e2f993a74468e2a91f254926c17a8659fca923a7cc9c4ecae8ea54a2a629d9f220e3a9906b0e2730e667188731f92b0754cc75968d66afc4199a264895f893c051d4a87720c418f661aa44a99ab73166626465932b133445532bf3f91d20d262728ed4d3b1254a539a989113b39474c99d9bc4e4917c96229f2d8ec5cd6af)
(br 155
(k 9 14 0x6299c3dc44484f226293c853aad0b388a962344398a7b55e42314991eaa982b045993624e66a6466b154f1b0f6568671ed822ce366586096293af9bc8290665885c948748465c153622256acc5b93256856a22b343c8454c154a121414989e53627566ad6184eb2dea4ac276024cc44469524cbf4454f941966b72622662a599f2cb669fc598b3608c57a8c1314b392843a6cb318acd889fa304f516629ea685c946690b59c44fd3d84e5ea4959a9b19a830fd4959ab35b9271f2454b392b344890621c43a429b60bd6870f0f2548f94c84a92244c54f95b8f5315824947a98b2118b05202cd3d85498a7e9ec314f6c122a1ea66c54c1a08f67cadd06287390a5ac92a8299b5508aa4343a389d244c1aa9154850b9cbd44e4794e93242d230d65abc5295e668a52bccd88848cce4686754891cad32cd7e843e86af286a51437c952f560844983411828d3e466cad96bf)
(br 149
(k 8 12 0x32c5698229a98d1c2c6be989fd974f1322959608754a9582bf123668859ec6716693c9543568c329450cb33db3622292cd7e8832cd6e2b2c33d45faa22fcb3acc2ca760c3c5f99a4a61e1fa193514dc75e215260ca5318286746d43067a487d9ca62fd1924c50659adcc128e85b2cc232d1b1e2828b712144b2e834d15a5b878d45968dcc48288e90f4332d7ec19387e9ecb732c65a74668a3aa60b1b0cb2b6529ca942a24ea65396582657f55415fa8dcc419e4a14e677e894a726765c8c494cb90865ca60a15248525a4a52675fb051aff)
(k 9 16 0x334af0c94e64a43696ff2424b521609218692d183218084cb343fece2659b150f23fd0ec192c3c121a1c3d828d8c119b1146e021f27f2bc3e4fead304a18414b26299c2ca1a7b99c3c4ed1b90849b060aff92d3c304569829112aa53361e43cf1304b10f14cb350d7f879274cd08b9e419de24ea943e51a93a442ed1d8ba1ecd19a4858a47523a8bfe4a991314d93161845cce22e9b3cc944d94b43789272961e4c990a6d3a0f992a3490a0b2748ab462862891a1c3c938a5869eb419089982b069ea70f53f8a5474cd1f2f5a787eb34f52472553c8e843b05ea4959b43878a0a0ac116e415830d056a74c19d8b79527b10549c6e9e152cda1c95feb320249cff137571337f99c3e63a9890f528a54559a4555e454cd3c5ff4392849d4b012027a99a112c557943878cd1f2af202a593c954649c629662ccf9a1c95317e8f509b107437a9434c527286ff92c7453e4a3fc505ff6923aa0c3421d3a3e502f5a1c3c93c0582bf0cd2629ba78aaa5b1d5f91d5784ceaabf8084b51b4f2aaa7a86af11a3063a80afdea294cd2829106b528e30128282bd43d52e122cd989fc2175592a1a295052aa86c8cca30444c9452c068224a86d6491c8522af2821eac18e8c1282a580afe4e08d53a1723282a4a7298c9c7c8b123abf3368278d0c2449d30662246529c848a944ecc448b064ef528e4164e91c35fecb))))))
(br 100
(br 89
(k 9 14 0x54adc3da3a2a65e858ca42e0a991262fd214c88ea64ca48490cae0afd0c35488292e910c343aa56e3fc26cb7488ff54cbc92a62495ff0b4c8c32bc859257fa65fa752361331d7e88fa7238adc3dd1b48837cbc3fcf637c6caa990ff2fd2f91a3efda287ba42b71ee90a64fd3a91d3c461aa41ff218da5a9115224443aa56e2fc8713b9090e5fbfd3226c91519564a27697aa449443ce552b71ee4965a25e8da5b2510f3954a8dea8d0814d8993fcc31364cabdfa484a33dc85987057891d0ce414fe438750d643c951ac30978f9459582aa364aff54ab49ba9247ca8cbcbf9289b42c49aa44d9fa54a172523621d499783d90e49cbe0211f979ec9392d155e4b49bc6c4b4f75b95f8d9497ec7c4556246def070b11acaa26e97d153149891abf1f2c6a8a5b2f4d91f41d1b2bd2325618a8aeb214144cbdd1b0f72be931f06b2a91b28aaf4d90b4c91b2bd23257f8a490696adc5ba5c4bcf747d6ea310725e85abe4a41a447ba7222f2522f4996a3441d2f4065a2368d30c21cd6238837bcbe524bc52d1a61a5f2906b2690b2a90b28d264a0bef721ca39caa5ea85)
(br 77
(k 9 16 0x4a95caf89cc7e2a91aa4809de0f2829ee6e91abc1fe855787d0f2af3d90523e7f97f570b94aa0a7b1fe2bc48ae4f72f0b99b9df1b9184bde2b9989051532f2fc9523e57a62858aa645fa4a809de48cce1253ca343a9863da754e28a850ef406467d0bf3e5233a915499211e4f69d5792b3bd3746d1f0753da5c3a90a1053dbbcfa23b014e63f2328a4285fd151d4ec55520f27cc9410e7b10e3dc8e4a051439ee2a9d5cbf48b88b9ac35c05311254553b0da79312629918c8715e42d3b879ee86152f512596a36c30f67aabc7e9868d04563aa93d885cb51b61a548590b1fb233d90e3f5869d8fa8c4953123a7cc7c8ea1a989f212f1f3bc98c6e4246e0aff3193124647cff1e32f98a3498be50e43cef105579258788d9f5de5153923a47672fd8fc8c8a9158e89cc7e630b10d47c86c548fc8e8a51492bf49d0c24ec55724563a15150e42792a2f128633a76632f22a13986a627922a95a58a69f31f4c44ec347e923a2c9498a3f159791f3be421238fabc43642989e51b82bfcf623f4b28b3720a4e63e24b0f47c43cbc7799ec643d2fa89378d8339d486a3e7b172874ec8c8291b428a8cbde224b4b484928eb2f4ecc48690f95897cc66e2bf1b8fc544de3651be586ad21a778f507b9babc86a56ff0f290bbc2be91619fe7ac7e9a0ce34a4486a4a7921497a9629682a427995bfc2544acdc9ca5d224b51b429394956346cf31f12e47d0548482a432d46d0a46c4491ba2a5b2524b393cbbe623d4ff1253d65f3711a28dea28c8742c7df2435314ac56857a8d0a3fd2b431052bd22568ff3d48dcc50a4c51b4ac7e2ab7)
(k 9 14 0x1cea31583a15eab101ace7077aaa43d83da75fa20e779074557e9d4cae4778bf3bd324dca1afc5fc7cef7e94b46c7e9de4c87e9acef42cee0eaf23e21a83cec7bcac3da0eaf41812b2d4e552f52e40ed123e906af77adc3f5723f55e2a5ea2e48aabe8615f2f28650deb170a97acec10aafa1c2d7e0af4ccbc25af58b9ac7a891d3cbe48cb757c6c24c83258b93d4a1abcf617e1bd52f52bcd73b838af0b75c8a92ddea4395f4b15e2bd265bc6c4c5727a95f0b8fa8c97827646ff7e8ff5b92f21b2728c3dae4f52567ebfd4e24aff13a22a9d97ae45ca8c11b255c92b7fbf57e3d48d87d5ba5c2e532264912428da5d6f31778b7254878bea30955bc9caf8b17797e25abf8b8b128c3ea556ef517e4bcef09d9dafd26115538fd41cbcf6b983aec08d2bdfa7b42c51a164544ea5af97e9ae3e495314346b47c98a2a2568fc55523c494aa51a1fc35a04549ed3aad24a5365613b4d4163efd5387ec7d0f2532f14623ea93f54f1b2468784b9de5ebb0544f72f53cac378a3af9ae0e2744e5524e89da69ec1ee46fd12a98adc13a4e56293272a79590f5dc1ddec3)))
(br 95
(br 73
(k 9 14 0x276764d84ee2a9d26e5e9909d59a3c5788acbd1743572137157ab043055f07078c943c93b079d91785862c5d0b09d83ced463fc275158398a77cec598aa9e2ffa1c2c4b4f1368f93ca6d322e48d25e7fb147a81d53ab94698b3b22e4c5418fc2c979ea25ef98fa4a9b60c7415f2f628cd7e821499529667c86294a429ad832f4d8c14dc294d6651faa6d0617011724ec3c5154b676b98390b334ff12d52c444b67707428b1046ca53aa50cd18497abe9d8a89d83ae51e13a3cc448e89d5cc1c788651154c573554e8cd3ccbc2e65eff0ff13aa53369a4762a0b32d25f5598c2d3225e8ea6c468629a54eff18a404629d4d22c932a509d42ce24d8a54147546ae5832b1667c9155c8cd1f28aa7466a16222c4b91729d7e8ef256fd09b7c967251f259a2b430da4565a3c8598b93be2b554ecbd323343e686b95183bd3b3b1e22772d4eae60ebb)
(k 9 17 0x4ec99cbcf943a167fc3d1d4048584ea5b2b4050e12d43cad0142c45072028586743c92a3a637f846a5e85ae4f91415c9f2590678890d97a870f1eb0143b0425a8785854a168788a0eb3060a4b1d0d7018b88bc74a6c0616a32468b846a9ca091a7ca1c15c634e9829b7f86f0ea50d4d2ca1e161fe85b3426dfe4951731a748587d2053642d1746b063a0d7273bc47d9a77a4f230c1aaa4f170cda694d52466d050f0b80b2c42d4a7f885aa5113f50e1fa47ae44e952889254c498ae5fa875d857c2c5da031713a9597620b3127506ff1234557222ab94e94a4553122a91a757612796a96028765ac4959965d8879258e87cc76029b09d8ea02cb041a75724c536bb276659766f8b92b0cd4c4ce406ae4062e234f99d90f0cd2b8b94c4593fcad0197a6c5c94a98a4641891c9e02cb15732e4e49676166546623e687258b836892a62654eae48aa56cd97aed0e0f15566280a1c668cd22e5565f3143aec57a628eacc50e3a98a761df1d404dea325650e3a9d81f62b2d3c496c7497d5497cae624ac5dcec8fa5e5dcc50e9b8592b28643c2c2a48721e8e98e8623a4361e639790b3bd2b14e5ccc462a6295969556172533a6c9592398891caca7a473114e5cc365e166830ce19ca8cbcc69b28a27662155668792aec4d89b95831a6cea0216a33131a6c8689d98a1d762468a88d556629d41b2dfe99))
(br 120
(br 97
(k 7 12 0x1251234be9649576297255987543c1d65f0d2961835f52e5e9193387c95374f1664850d25e29c7f5696e23c60c3d1a5553123cf3254d8ad3061737082a3453a9a59aa5fa4bc870a597d4429c8f91a622e54a5999c29c8f919e55a21c4953653cbc0d29b5286b54846a6c8f5c898ae52753c15832b25e1526b1fa236a2a714ecd9590f19b231720ee8d23d5a54cbd7707)
(br 91
(k 8 15 0x42cbb1255788f8b83dab53147447c048ec365e7f90d4961e9b20223caf419014c50f48490a5f0d4cc80a623053186a4d0b4dcdc42c92bdc90a4b0f3fe86092a9677214148792552b366eb310b4790b51866a3a296634b23a4e4c1989ff0b598ff23ac1052ce5fe8ebe42827956a7224a792b497ce66e47497ce6963052f314dc7c419663342b64a87cecf6106995dc1c4751f3a92e07cc7d9a9b2bd221ee97a3b0d19493a628e9ff25414579fe8504dcc4f282892a3e85cc5ee7511f98a0ecd4c883abc978f71ee9b8fcc44892f2725f1d3fd5a25e7f8978fcc48fc1d2acb)
(k 9 14 0x2ccbb15ecb1665d9313e48ec043051a8e8f728df22ee63254dc5c2e4af20ecda893720a66d3c4aa0b1f7e8539fa49686cd0a3a19fab915165abc4a99a13d063dc98c7c569fc8e83f98a9cf29b979ec4ed662b4569314aa0ab94d886ae4af12e7cab42ba4f236592f21a45c36cbe4ab913148e4acd5da1c9391f668958e8a728c52d398fa6c51d558fb2c828a3414878face630b0a9538569828d20ab94d83dab4a1a9d96415664e47b973313e4c10c15395ecb20ab38f8a8a9ca892faa9519885b8f887cbcf7a1a6c28aaa1772349e628f8ad29cafa1b2c2347b7bace4aff10da18f98f84dae6561f31f5184d8f6af132cd17628c9b5ccc43dc8d5c8af62be419a8f8b9feb3928f92cd011725796642e03370b997898a9aa77fcac0ceb9988ff2bd1d7cc7dfa23a80d0c1d57257cdc9898a2bcea8082bc7ea9e96859d63b1f075415722e4b329dff2b6085da2e9dae41ae76af83a4c5388eced0b4ad1e2868f29c2a50b8f9ac7b9319794e3fc5498b2f35cad824ed2b3dc6095e6b83887c2c1534b3588f1ae171f0d60d6ad43e77075188d3150b11a628873de164ec4389937c2e86ad23e7ba564762e15b2b7f8ad9dc947b99a8ba77075990f28c3fe3e9ba568e8a34161ec122e18e5e7f9f25cab445d5f498f947433bfc3fd2a1b5732f4c88599cf7518875693745c4762f4f23b1f13b43c3c2b67698a3b2f021e731f4acceff6096c4bc7c9555a23e8745cff11f56a032f60a5d36a5)))
(br 130
(br 149
(k 9 14 0x7e9532f5da1c3bcfd2a65e0a997a9d9a0b333cbcef5c9ec3bcb1cbc6f98c2c1bcd22cc87468609668d2e4f6ff0b93fcf63f4a919a7e9528f43866a64438f6b9658cd264b919aa959ac42a4c13d8cd2b2c1468cd244a918a469526f5986f13677c8cff42d96a52628a8549edde3f4f74b44c8f554d3515418455729525c1073166a64308613792ea56587b9727b11f3dd2d98a342c972970992e51ac11824851f25b0b43662794d86092207b8da44c146ca47fa64418cd46911505495882f9fe8d3faa42a4913f8c12a4eab959adc0b35baa4999092d4847aadcfd336922becd888858a577c85112423bc8366a5ab716b4c972fd988a53347ea5e5ba16b98a89b152f50c51bd4e42d272351ea51065291f53d2f4c51ab916649d4e505315cbfd8293056bf6929489524ca72cd5229c8da5a46d52b325b2325b3109b2eaad2ce521ac73262675c86b54b051a0a9889fb2d2522a4db1b266c14b91116e88a5c2b69288c8c4b6227ecc44c5725488f26d5a4c46d53b04f2c3)
(k 9 17 0x4bc9d854d3496d244c84d976ff3d5535197c942a49937857cbcf646c92a6245d2f60a0d260fd3c97254a1aad43d862232312154cbd1b0a960a36f50fd5c8c51fe5cbf5325445465f4b46d3b54c956625e7fa46879ec48d314cd5a87b0c304915ca347f9264bcff3da0c28e87a66423fcc324d8224a4194a7b24cc354c35374f0fd3055a3fcb912324e97cc532cd5d8832edea1fe992944caec98a4e1e5fead15ac186b2c6088a9830b46c306168f6184ba2a60cec3d4b9978fd314b7579ed061867f18648551265292e50d3dcbc122939788d33496982b95b92d304af3dcec4c8c3549731b2624c51b0b598b71326082665f315b8b74b8949315ccbd1a910c122a11b5560a4e5e2bcf65ba0c7e898c8454d161aad10b92c3d3606f1fcaf5ba0c5297257ab5973707f986ad43e4230c9b32e4624c56b0c549365b92741608b71821ec609329b5ba4430ccb1329b9098226cc37eab662236a924a969414de369119613659a64b74881e69321568524f2ad7ecc466a924b64a7e997232b22a4b9a0927282a3bfe521a529264cb2e662c1468609fa6b1826296e7e9ec30d827e8c12e452c7eded63989e56e9b09309b2cebec313659add2256c6c2dd5acb4bc7c5b8d62b50f1acf621ef54c6164952625e99ab50f1153055a43cf62aa92b04d74b11511f43d37478d6c1a0a9298c2d861232ab2f669ea989267b4187ec3c5b9233115a5cc8c87b045155a122b79890f608318f67529288b0e46790608f31f5ba5c3d926164a39ef315ba0d362429745466c94669fa8a8b79685bcb6ca7bcc5762628aadca51494c5628314a3fcf23fe2a7e982ad1324ba2a2c49088366a5a9998aed96ef))
(br 135
(k 9 18 0x11721cb71de8f841a1e8628eef16f1f29e967b28621aa19ee0f3b1de4ee870b0b73fe561620fd2da9d1a6f0fd25a1ca1a8eb79d83fd32a7172669ea48e3e25e9d9fe5553a34f61fe66cac8e8997fc9428e7250d4b92bd616b312f919f28a8cea895e6083fe5f0d25e3d9ff25b4836bf4912a4af3044be467cb36aa1ed0b31433552579725796866ae45199af91feb3146c1468af31455497c949cc34f6a718ac13e4f210ec11de8fa8c43c452f08728d0a4e9116686924a7c9728728d828d5290d3143da9643677434ac3ebbca1be43d50a484a362b044aea21fb1f968296aa8f9128760a5c1eb373bed223efd0ab2118b2d599f22242265ab33e59a3bc8fc74ff60a343fc7fa147f91f8eb15827c9e56e9b22a7c9668392e1254ad0797954ca11d3fd672541d1a28cb321c9b0f643ae4cd96841c9c418f64b9672128c51ae4ff1f247a1c929de83b353a48cf919b073c92f0fa668fd5cc8c1ed9a7a945335153e50e8f3bc274cd3d677071254e89d669ea1327b7f9253d4669eb2d43acd6209b7abe52b3bc4a94628e5a49d3b3c93b7a8831e59b075baec3f566838f612d4a9622c53b075d90730460aa44465a60adc5890efd9584ea5a8510ec111f4a94628c42a1d833908795c448fa56fd4d8bb0ea94a9c1ee4660bbd0703da9c66a3e4621c8f6087519b2983cac253211469d252cd5288fce5113f428e969792966c964648492a8c8760a6c4ae3e334ea24acd9488f9ec60a6c7ac2d0eb3468bb0f618d460a3608ed0eef10724a959eceaa702c4975f48e561d6163e5075da3c609f2496461398fa56fd4446698325b8877a5648cf98fce48f98325afa6cf2c3)
(br 75
(k 9 13 0x11b4acb332c90a5ebb0f25192b1d26c47cef4550e4aae45992b5dbfc4ea361ec6f3fd8211fabb043bd0147d832f4392a11d8fa6d4657c5191f43a6c97c9c21d2160bbd96a51075d883c6d2b20ebb4685ccac4e8b94ac05fa4bc7fa5f2b1397ec7c4ac05360539d4f241d1f4a9ecc128d52c3236958ff5992b1fb016192b08f61c1d76b111ba7a6e25eb76582de5ecb53c26e2224c2c495afb0e37378083d6beb723688b0c32d6e2ed8727958b14dc7aa0c58946b948c7c824e9ea38e86b2ed631709332c7aaeebeb716624cb7418833d8a5358b7658b70fd32a2a4aae5772f25e8d95f9584a51f2f5db0e0e26c9198a7e9ec518b965a1c2a47eae4d621d66931823060226d229383294d21d2b017eb0c51895ac51e186b121d6610b0118a9121c629e448a553624e911e49565ade3e2e48e89528e46a514605791ae5968714a439725d8a92967693098c851d998f54763e4ed2b20d2626cf55dadddf2d)
(k 9 15 0x6594f2f5d88329cef32d4610f1f59a441d5254ae5e272609fab30797e982ad8f9de4352b25e24ac15192b1f3be3a9b05dbf4a94a83f4a94a9ec8f8c1276628689d2464a8797945048a1d67257bae424a4aae48d9ee60ab53626d2b21acb5d86f1828719695c84959455464af759bfc9594629e97cac929fb1f2367ea4aef4d95242c7b4ac4ae5e8f9de9b32d4e20c9b11e7fb2d2b41d7659b342ecb31fa8f9de2b56626286aec9d65a1dfe1765992a166ff23e4afd1de4783bacc2ed0e8f92a7572166495971d13243cac8388f2ce4abb66ac41ee0e77a560b94e53ab1334a723a4895aa365888a724a9eeb91463e52533b04146c560ab53627442946a924acd4744a4f643a4448ab566a50bb3351e539662727e97ccd273254d8b92b4a91ee3f59aa714e5c87ea427956a6c15f9cc95ee3f59ab33a82ee9e9b216b305ca6cb397cac2c70b9283ace5fb1f21623e7b9583c982ad4dbbd0e20f5f3fd1f1254d8cd95bbe52c3))))))))
(br 119
(br 97
(br 85
(k 7 10 0x2c53a4ac544ea2a90c8ca18f5389058ac1c255458891f446421224ec7e2aad09d96880d0c9c9f55e88a3e494a5ce43d67296d0c988914486f52c8454912989eb1585a8c85a0e51a0a444f5216a590b1eb59a1a1c8f87d50e16a34161e0faaf4447aa232b0fa50d1a8887d51c2e42c10ba254e622b1d4c6222631109d254a33eabc27345a191d51c7e46fd)
(k 9 15 0x13143a3a90c2c7b9fa96c1c1174747ca77e8a1d15ee94c44485fe48ca585896b360e2bf3111f43c8dfa4ac7ba5641e667b20e11e85444af919014443493142926fd95945071924a7ea0e608a9968a196e60d2d5e41cc17aa222bd1126c88911a1d2e4641c54cb44a90f1118288bd6562a52919a8f13695a1641d772d0fd3d90b438fd9187b0b68760c7c48d0b43a53110a992a7288a0ef5469251f2853d44591f23f254dc8c305eb2b15a839826311e1ec8b11f0b57895c1cc17a8b714e7b2168f1f29b8f9d47c89b608c1958ad11f2be8b3915257947251458fbf4aaa8b119187c92560d642a582f585a1cf30f20e609213055a41d7641e1e3dc5b95a2b5832120f0f3c8a6a628aadc48962569522a5770715a54b05062544bd1aa70852354ea315e4183ca548d20d4e3dd2dad9ec52483999eeada2c3f4c121e7e9e63e96830696a788a6e4621ecd4b41bd4a98c851511f4b48fc86b298b061625b1125b0714a2a60e5bb345291f5693111aa55bc8410a48c64a92e56e25a42cc44995349838ad2a62315093234499e4835883ed255a222a4a342b6924c523889e5724444b549444f23792d419ac2ee5a7d1233cc7d52fd14e5655a1bc37ca54a2b4a5235721069b0d641a3552c195c14428af2ed3a50c7cce485bdc95a862bd2f20285d0e47215690b2564adfe535314ae0a85c84a1939479f30f5b89197685bdc8593a4ad0b2ec6b54cb60e4645cc1443d0a49a3e82cfc58a0b0713a26d5213a8f20a9b8f890a748b57c8dfac9))
(br 101
(br 85
(k 8 11 0x1398387ace6167f88ea8c9cac6029d25aa1a464992a4049cc2ca5a72a2abef951a4480a86918f942cad40546c111b49c8e94b2380860cad238296329a989832b46c4c49c9f487237f8911cca096791bfc4e49948cc42465a59e471d85c8410595a36184793049d91cc5362c49d24e48e3a955789ca329514b8ca74a4a727c9d491a864e4f93eab5fefd1262627ad2d05a984ea4ca38583ea8e36236f53e4245ea8ec2c244c1a0bfe8613a832249149c5690625522ff4764715)
(k 9 16 0x9da1c52a7619b1b2233b5ca4c8a9018fa0e8dadc3357223b1541c66c054a11b66ae4ad10b90a94908877e851c1d0b3f59ab146c8c838937f9ee26cb720eb92965a29491bfe42126ff0b12e5273b48dfa10b11f2333ac452a663e526b70f67fa163f5f228e0ebb66891a94809153f55a870cd5ca4c49a428a9fa0a580ccc9366add2e26cff276cd107669fe992b4af09da1d5e262fd455fe4d465262851073fd3b1566ac47e8851fe83a559a4c4ff8aadd0719080c8c935894a1732b1325caec2dc2de5685aed3220c98a4d6252b344ad0b52b05ee1769919a0853e99abb20e62146cd2be46b1246ad0978086f2c55a4ad9aa53064212641ac4ad0835b8b12e5272b19a5c95f237e849ae4cd3fc51c2c58c8c5b8ad91a5c3356216ecd3fd32838ac14334fd0eb155c8455364550b3eaec1293eaec758aae53a232ff12d33616f715e3fd772105555e75a3a5619b2f1370b3fd760ff4e9234cd5f552172d8ec55321123fe6227480abe4721098a4d437f8af11943a7646fd0fa2bd3246433976b94a80fabb5ca4c41a1d3b1558901126ff09395bdc859fe0f6431cc4ea4cb219b0b3fe3a0931ee661ee476780c844cd234d9331cd0e0867b1cc85a4e561269d444998ec554abf))
(br 133
(k 9 13 0x12329490a2a99adc14c889cd325bc3c2b44e4cd87adce629466ae4ad91a3448d8224a97a23234cafc2de627c898c84e64e497c851b91b24132bf998ad2a416ecd82a644c5214c9078284cd0cf987a347ba42c939aec1f4c54c887c742ec8917c9b96b3443d9a4e5ea874684563a21e1ed772d66a657e4b51f21ef510796826d332d5dcc60aa31ee2892d13f8ca62cd14b214560a264979524be733b1eaf7485923244daeccd2862eccd97a2251c845c932334ff26d768ec557e932726094a0a525647110a348e232d1622bd47398e84e552b71439687d31448c7c8fbe672a32724952d18a3ece546c17a8f548c5d84da74919c9529522257952b112d8e844cb443ea7397a848cb51d21e8e9233957a8e3610fa1a9452a4c8d96e5192d60cc42dd2646e46ff2222bc39a96862dd262934112254cb54646c57a8c62c46471d908a1a4c578b74985f92aaf26e22132af51c741cca38889928d273116e1cc938889ca54b1a9822682912870f51bd62aab)
(k 9 16 0x1012c49906692d272be02931323351a244534af66c05271943c4b91a37c8c48849a663a1ea66d4c6289b316524ccbe0220e9119b018c84dd4c6287ccb6668fd7c4ce3a9923e62ca61eb71159290f24b0560890a94a3a3e62abe2211198a6cff13920aa93e98aaf7e90f2428aab4242a52be1ec10bf4854a57c44274950fa9957bf6864b46085892b5b7eabe0e10f88a9488a3f1d14a08e833e922314910fd4e4fa6287d58c3c41cfa62be68a13a62bf5218eabd46294af0f65b9828abd47ea2a275eab104ece5152a4c17a94a1fe90bd522484b11823fcf65357d0c538af5892d0613e87b62abd1190c8c4e4a983844c75fa3f5152bd624044755efd0a924682ff90a4c8795a49e0220249df2934891f1f29140414a839f28acb526224914b4d71d5780d75f7ca447cc04476723e63f0f7aa8e36ab0cd9d83dc8441498c650afd7f826d924c507469cc7f899669074650520f0f9d89b132cd96a22454b113b879075360aa97aa0d6e2428a91583846aa4915bbd55648490bfc2de43054447f8b94b9050f782c6662fd0b97ec1c968fd8c92782c552612f82a2a3d60e9304c92715839151314cc860a64bfc7f896a5c525ff058a89d87c9c65acd87ade6614666a4c129519a52a488cd4cadc6682bf2d51b356e7f87eae4afb3423bfc7f87e995155c9311f59a9749c649d9362653b669eb0f2760faff429ea13a7eae49b49b244887b2dc4a92243cfaa37aaae36bb))))
(br 123
(br 97
(k 9 15 0x1050852a55ac9060ab60a2dd926b41c569822bcf6334f120a8cd6e0e830cd4454a3e506788a50918fb044350a888792a4c18fab60a4952d0f68c925a1c4441582f520a7cc7e1e9b13629c9c93e7f93a66a6d4a4b51f8395f252ad598532227a89f8fa9c7aa3e608f547cf29b0ea319164449cbd48fca4f6b3879071524da0f0d0ad4d8932444f95a9b60a0e15a16d3f5b46c7c3d88b29e8fa6ea98784d537aca14a956ace0a09f9bd6c449374989b9f50a2e495216622a5ea532624355e4e4fd2a450cfd2a4f7158f886aa5eaa70429eaa946922458a72e40fd0b3749acd931b1668393729c494f543ace1e1662dc2cca74dd0aada6c641bd0a8a8eb07788f541d924c456898a6d833721e4bd92b3049b2486a629f9b864cdd2f2633f37c1e0b0b07e89c8b2854451aa721682a5a88a6e620f12528d4287b57a22a721e0a49d672777fa6e862a4f10ada4a5a334a988a35661114f8524a2ad7fa6ca191198a9c20cc99795e214a495ead7face322cc3c905419663c6867e896a2294d0cb346d1445a5e25afd2353f31839191828d14efd14e2cc82d6d1a274a920aa341c53bf5927b15fa291915b49828ad20ac1444fd1fa889ff3946a6e3f23)
(br 101
(k 9 14 0x294b30b94aa6a244ad2168bce54b3114a9592226af941d7624a9159b344e54a3189ca95264ac5d96c22c7718c938dd7d66ff0b33e515498ad254854556e49495214f98b8954549c9fa0db2f8aae6620f624d725791558895a4d672f1318aa0e9992f95add9a3e4b31532e53315139599f31726224b391335159cadfe8313242d4a13199adc3fe628a85bcc666b14187f9369310611acd4cadc4cacc3f5fe5243fc7fa0d271966ac441d9a24e2a60966b92325b91949894a32cd3051aa59582a6737fcc452a142dcff98966fd0a346b042666251907155687a97266a3c4ad0706f23527312cd9b2f1328a885454fd4ae6259bfd77050b92348fbe61a286af05d95b438a8ad2ee1a8797886abc9786f5ccc4cd8583ecac2b6a71f07d95acc2ce320de41ab62b437f84ae1a8fa2a26e5e45616b923e8a94e4ad66ff4989895e9124a8a8b9334ff41897c349dc1d1542d2220ecd262ff5da644150b988838a8af83a548f841cec8ad0d5e41d191f31f287155c93b47c8ad0dfead5bbc45788aae4f55894a1073b7f8a58580eac17f99a930fd98ac4418fd27515588c12a658a171549ae43986093a13c57429648c9b526a5958f92e431b350b3fc7a9feb126213743859153e485cc44e88d5cc1e760fd98bfccd2162762ab995a4d76bf)
(br 93
(k 9 16 0x7c8be9f23685a4648d0719049cae5e48d3f0515a27e4612a53cbe16f12224461610b0b48d3e036a664b0b49afc1fb2b2574f246494a32864d9665fa66173113f07969432fd0d26223cbf0d2838a8fd91cad079d8839e43e523a18a95990b83a344ee869891585afe220f1a1a3c29efd41905324f147cac85afc1e28fa19315fbe453e5e464f14151b42d1eb30bf8588f10b4eafe770749ae4132bf85887a3cb30b346a141e4bf14e598f68da1c464613f4324cb309f4d9115f88d2fd670b14e598fd5fa23238c883047c8c83438a712f8ca0a87a0cbf3da645f8fd91a7c82a1e43d06b7106788831728f2ce0a1728cbf57e93958888854e85f23d63230a74c91a5fc2c11e2f9e41cd1e8d10abf91a7c9588da1906b783b340f683234c97e96e13e46a9ca991a2dc5b9b48ca0a43d19a99ed0620e472b1234ad317eafc2657e10f0b2af2346d1a2329964acd0a41495a6c414f195a36b32fd26ff0479067ba1a2a11792c2d1b59a0e236b3236106a95bcac9d94b85c1e0a4ed1128659c957e10f22a8395adc43d6e456170714e24c9f838ff59c6d92f5)
(br 89
(k 9 13 0x9b13264abc324f61228d4dc7d0708d4d90e10f88c94b1c1cf6cd0c9458bf20e2fe22cd3d8978a2a96ad22f398fa34bf4dcc4266726495a20a9920a8d929391fac98f887a34648af56c651608547e728d4dbfc20e852b51a5f88ba5e8d2fd361a4829923248ba0a8d96adc41915649e245c609532f82a4d724bc1651a7ea1c8b9057ea4c4bd0605b4da361e1194292549a360ab76688b91746adc20d528398212694a42a91226692124b4954a356f05043e924350f9caa56ec97a88d0ad3263226454a361e7b04ca0e3282a1eb720a4e6462b5e26487e9ed7f1f0bf165428b992a0e32305253f4bf0b97ea0e0a78a4c5c883549821529c906b787992f57fcac2dcbe45cb724d3618248952b724d724147525a8fa445b925465113dc3d9a1532b2443d96f0f7a817ca742c649c94582c7c4e61ef57f8930fd1270da2abc57a3eff07f96f39488b72350a1eca754bd5931b052ce4ad988ad4adfe465254ac496230f0ea4b5224455b310a4a152b91892a661eff12d0daa4c951110f3987bd51a444f51ff2b052533257f9eb0f5f893214ff1524b53117d0a52d0f9cbd5930b)
(k 9 13 0x8f29c5ba6c83c8c2de0e8f95a41d3f050c241d0a5481f31fae9250a78691792d1672795785bce4a95c883a143c91aa94e5eb0f0919439da63152a54e21a838b78fc55724548aa3c54a9c5ba77077ab2413f3799a8613f313fe46099a1bfd1916e96a772b3d61e4352b27616e62ad13b95b0421632b77884fcdc5c95a3e4a53053e27cff14a494f5a1c3d6e73088cbc39a7e62265ff23468276c1446667b0889ee669192587a569903acc62208560ccdea9f5f878882a2aa76497f0d1e26497f0720e29c9b13f07918c95fcc42460e20b076488aa2e43937438792d4942a60a9f3257ef551860858cde9f8393115260bd4cd1fa4c58266a2ab995c142e4a748a6e2e53b8385cc1c529155cb0656f114e29e0e1e2951e30508f4c84a93a8f9dc557245425f3b8ac1deac922e82878ae4cdb8860bfc83982a527622ac178ae4cd9584ee2ab93d4fd64afd270b)))))
(br 127
(br 101
(br 120
(k 8 12 0x10b989f2839e4c10bf13685a1582a72cc1e4af488830838ad0d2a05141cec41d2c9791fa5d0d5ab70de3057e0f27d262b91125c9823060a939583cae4ad3343c8fd4552a1731f669d4859315d87ea2aaeae63e8729210c9aa62bb5cc16469f24a3a8f9465253c84fa3a8594342d7e7507982a35824548fa3279091b18f32118248cf3055683c8ce930918fd8c9888ec9e2b432c641d1947d5e50c33c7c7d3cc8d2aab22a2a7158387324cb38f89897e832a64c5065faec98a4cb38c880d4ca9ab446aac83893afe628324e5ca4c82ace561bcab334485313c87560a4cb38591f2cc988f2bb0f3391762e63e598ec41879569315d9448285dc160e4d5458f9f421c799a83ecd60b019190b0af2d93115f234a8af5f8f915f2366c7493866a9e97191065795a2b50e0e6ad20d2a20d1d5fc568699)
(br 130
(k 8 12 0x264a52032310127e464652624c5da35661729315b29405831b0794a95315e8533532264a9ab4569515d89995a16620d685163959cc95a0293528a5086ad21a33486b129c334868fa794caee460ad46a94809190d28da357699126237194694acd598a523424ea58093e9960c841514caec94c6e0e17ebb12a2a7514ca0c569772310b1b8cc5446e0e13f23988ad296b195a59cae9227c9309327e628512b59a628d23e27c46aec8398a5498ab6321271f2cd491234a9232cd1a1274b49cf224e8d60cc572fd)
(br 95
(k 8 12 0x4750146427d0707027e33433184ca329d49a948c84fd54a580c8c4492b5292b608bb14d41961535272ba582c50a4e92b3120229b1f436c6a58c8b3cad010955dcc4959764289d2154b0d91c840b12664f5541845ac45551949a7576276160a5399d42542aa75071907352932133252921f533274f85c919b7cbd2509d559624cc9d07552823d6971da190d47d1913a0aa994584e9325541d551d16222d32465254eaee47150469d49f3e4224c1a49727cc953113e92a6319a19354949ac7c27e871923a234952149d2d27c9d53e2c48ca757731919274c52104ec9c39a35574915598ae49195198c6656fd)
(k 9 13 0x129475254349792a588f94a59a27ca72ce4b1b0b94a8b9668bb20d5f45c8fa4a98a1d62fd14a988fa5985d90a9986c8427cb12b4bb919662c4295262c64659ce44f89f31894be5260c691071498debb59b36362e4872aa48d2b4b13e59b35fa1cc930e649a945683da557655e1b2319a4e869335762955a45d2323692d7c9948ace420d707246162850f695988cd0cd1564a9d13249a1567210cd9294b33459a62b1428839ad2afd0992c6462dcb9132ad15e45931334b94eac6761624c9273b16266d0e4e2c46713a5124d43a5c55071905292260a4e960734683c9827d93cac50d27b3c95fa13ab1167a1c9e2a23e948f32724a8fa4f152868a891456522529d24566405f31b66895a1b6323e4e5639da56244a58dace424c4a52c449a44588a5cc52afd13a4a9274893158c5498a2a1221dd3a935288d2c68da4448a75672106b4ad061231b067246375522a8dc7d2611a2464ea512241c56861069d24a8aa369159b363249c614548ca024a91f2562a29c4e92a46c7dfb4b0184fa9f1259ca748d2722be32957e88920c871f62ab11664761a18656296032123285a427e9194848cc6cfd3087948492a331b46813f55596730193b3646ab))))
(br 97
(k 9 15 0x216f10f22868b78ab4c13f47e88b157331170b78c1c46d9278a0aa187d4c44ad0e320b18db2485c65662c47889f2ee32cd0d60fa975dc160e24682cc5432cc59c64788f13f43d94b432427eace3229c7d14eb3878f148490cc454acc988a959bf60b2b192324cd7893382c1e92850a6cae428aa0e145fa2cd078d8428c180c2c1d54e599832b21707788c10a92ed07072428398212e59c64539525c967497ecac83c6e0a930ad6491b8ca1a1ec879e30b1931ba189099b5b1930b24282c6d660d685962c906b8599af10834e92a2749566aac2ae662ce370583abc608a90b74a90742c559215260cac4a60e4a454c04c959c6e0a21653acc59adc3c8a782b061ef5139235fa3f4244adafc6c4adfa2149099a9cc044a8b79088566a449f8da5e32454cd1524fbf48a88dc6642ad08d49e42c1558f551458ce426d0a4bd4b578a9a5455ac63715272157395882e6734d97bf4598f65592b7e96e57c9549637216490709b4ad6e4ad83211831526226260d2ca4d8e56fd16e60864c845cd04aeca4a0c669e29b1929b214d44d8ad46957412e92126b1914e30537414fc6e0b1f)
(br 89
(k 9 15 0x2fc42b244fd322649faa64a0b24c9528d5b8992a5830508511a999788524a8b5bc641494cd8d3f828469acbb29ca991b491633587b5d94f658c921099a4afc90c1420cfa6686541573194984860a8cd8e3efd1053d9056493f41cc14984fe327b19a82c1e763063ef125e4bd822dc1be5e24aa92a2fd3daec234f6a7429254e4c17ac3c29caf928b133686304539010a92a99b255da14af9792f0852bd5b191625f8bf57c942bd5a60c7e2a17707335e22bc406aec102bd325b0998ca2eb629e560c6995dcbe4246507485051574c93a5392504cafe4b5741d76851255f82fe4a5729d92af1314ca563e4ea13ab15684dabd92276731f7ec8c8c8378853d4af3a9332f648c91932f305075f89919aab2764c962c90aaa64c9a8afdfa25e92a64abc8c24a569de8220248adcad8caac8ea025dafc5b88b2355a4c857cec9942b26421bcab2dcfd1fa2ad6ecd10160afde219b39022e5f4942c846695a16266a14af9c8870a7428ee57a665f190af9c8993265f0113a54854932872950a032a64f6bf57c949c92f3364a2fd82f587c2c2dc5d8c89d93319468af202851524c92f1f3d5921773b2652343c8ca5c232a93eaac7a90ac95892547d23054aac42a35eb0f1325891f23f3b23e99468930a9529231f55c6480a3e122af9291f4044c5361ed232542b264221442a4c8cadc3d61e47c49a1442ca453925489773b8ca344051949848c663e7aaad9a0932b4c98c894d54ad09346aecc983cec18242d3e422a466952b71922a4bb46a1652f5172334a9132c92d899244a90a2d6d63575528d5584894594a82326434f4bc7e0b1b)
(br 93
(k 8 14 0x1267b20a8c93b879e32f1194e50aad23208564848d363211b3f5360a7b0c58ca0a979086d25e1eb71325494d48d314293149bf4788fd4be4613191a14938d882bf4f1010a79909fa835ba5d2395a6c4ca3623719325fa414831494c91b23429eaa704bc850f454808c5a4c8d0a485153c5262633322b231e254d338aa4e4a2632b263230589325c9ee56937eafc1926b2fe661faa7918b7262fd3c47899315418830992a62a649315260b331068d8bf20cc517e41cc5fb2342864854c557e3360b337a88a9fb0507d5cbc478a0c5893242d3a1c5722e5e21732b7eafd2707)
(k 9 15 0x286b7143314e6990738789991a3415f4ba1897d0e024ee564e521246475834b8fbc446d0f2634ba1a6615ead918730e6b79d92125478cc51523e4855f234cb2478a2a99899c564a43c92a424962b2309f7aa5733609237eafc4d94e8384cd2d0129c29dfa60cac4c56e4c4f97e88ed2d831f25e1ac454ea9520298a3e144998c9e6970778897c851514d80bc48e90122a9f78c1c95a3a406965062a4750178b042e656334af3a93efd5fa4c29a60c84fd033a94f99cbc63e3c51547c2fd828abd43b9ea0957e9de3a3d6628f88fbf5623f478c1ca723a7ea1e77669ce863d460afd2b0649ac64bd62a78c1e664643c63e23ef14dadc29e425f8bf78b044763e504334cef195bf45f81f63b4b7e8c513133a5480afde307498336aaaf0669530583bd490890a0277a09215060b1f1398094e3e63e7a91f3d52a14c2560eaf58857c1c7c901839dc2463ea766d0c4ad01a5860c7e4222a7cc7d9a15e4854a6699c3e94a66c0466a4632153011832b20e506568d202b182a4e364ccbf267071827ea368394a39a9c569016082a93a952c50583d244a892a02c124afd5f85898a4a99a532928092a60c9c4aa16f10c95f8ee4192afd83abc8299a58d5a1dc3babe0e1dc8711b05608c18a86093a9b2329ca547ca3255d4b9889b19aa79ca34a584aabe72777ec7e46ab)))))
(br 120
(k 8 13 0x25aab0ad3c92ab71fa27e4e2ae1642c4aaac5692ab79dabc2544a9be4612aaf28cbf8590b0bf5d8bb59ced2629e93ccc4c505998304e2b1c163f530a598c939d4f25192a49c939d4b1aee0b23105b1882a4e4f0b4f892ab4435253a9e4117335691b0506fb1a3e955bae42be4628caf8585f92797ccc3a935414fa1273acce628f91f5787d20aa6cc577230bf999470b4f89f4ac9ca567113e2bc734e4a88e7313ac2c3ca5a5d4ea910af9c9233892d46457ce616955587315e832cd0b29e97a3e24556535054fccd6ecd)
(k 9 16 0x173052fea6859052329cd543c97e96cc47d91a7c4b827e0b2b41adc52c83a99462169f272652452b9983c9014e4fa9f20e46ab13e2773952848a4c9f5c8a59bc529729f9185ca4c95117465264fa8d2e216a309f24ea69192a27d47270c1112911bd46a513949e5aa5bd4275624a80e6168cce44fc9d46af5581e53eaf29449d1f4f97680ae442d4a24d72578f52e53ec1828a52648ca7c8f891a9ca32ccde0b929e622ecfb234fa3448c91ae53e5ba5c4a9222648d0d6911226fa78a3233538f89923a955788d24e9ca32952724d5f27d4faad9b1b097ae4cd2be764bc9f12a264b366adc66c652e24c5cadc5ca4e9f13b42cb9276af56a566f18227c54d3e5ba659a27d5e83829270de8f93ea30de49d198fa9427d2a58bd4275621f489518b74641ceab0b4aabc42c9aa172d9c8578fe9d25491949694c55510695c1441cb5322449da0e32cd55895cbc4f92795d4c132b949818d32cd0c149ae66a4bca52e4ab938bb8ccec27d4623aa513ab949c2d7f1516224e9f8297e141305468909f938a39ca7493a3a0e73b48e7295558a325447e77190c65192a1768d58c8c4a926256919f51f08d25647310c7274fafc5b84197e3792a46cc4bb4988fd248590b12a46aee47314fc157206f9186f51a34b7232262b98289c9f4234ce11abb3e875306a8ae57f31139b1c7e469f095a731f46891cc457ce435a3f194aaad9afd))))))))
(br 101
(br 123
(br 100
(br 87
(k 9 14 0x85a640f6829b5321df054bc844bd0b4cbc4829354152efd0c33e4c625cf93790d3d86f13b859ec1ee521ecc6c39a85b8f7290b786a17397aa44187072ce1a7c90b7a88fc0d131667dc5cf907b286b39c9f30da283da169912786886b0e6a91789350f93ee2e9aa45fa7512e2848b20a9d8b98ba5dfa2262de1b4524293a3e83c15e2ad1034344ba1b273bc8bbf68a44d0b30c8ca16899ec86a2e1ee2644d8697058ced0e8587521c93bbc6361c1e6a9d1213d4ef858779f7218ba3230c97922b718623cf15ba5c1df038f8fd2de268c9ee9a4647e8c71723e7e8918cbfc3f54246d130cb1948b0c618f70b5988c9eb39103276b21cc9d3e840ca52246deb2d09d3f94648bc426f4993a328dbf60e41d1747c26f1b7ec4c3fdfa48c65f28514226eff45c2ce872f1ec2a2b9368ff0b4c8c340cb3264fd0f66195330c7b31a063fd2f42d674323e7dc5d2221703089db545245862334b286288f71f7f98c8f9f7174e96d1327f1174ebf445a8c691fa22f353f4ca1e343898c32dd177dd1418ca1a16b37891e16630cc74345cca910fe42d464bd0b23d22f542843ae45bd14279133ed16510ff2332f226c31f6514b27b458a1265674323e7dc5d5b15)
(br 78
(k 8 13 0x1151b4891de4790b3ccbebb08d465351f6fd4550e1157e9e68ba1e3e2167ea4d7f13232465762fd125741ee4217f2142d942fd1a21a6d0c6819e65f93d166242cfd17f192445e97658a1e2aff085cb48392f194a88925cfd1e649cbe4bc368a4bcff10e4984797f531ff412c4c72708f0c6877fc6424c87a4bf4419261d47ea4d1e24cff0b8aae442c2b4eb0d9888b1d51f3ee2a41c8f98c2632f0ff1586a268b10793c0c4c6428ca0eef4387eabe83a2b1f29a256628abfc858878aa0e4f13793c0d4e2265f22689077a4ca3969357ec1c4988b318831fc8b3ac557e10281a9c8aae52ec3)
(k 9 15 0xf310ead46c4c8a83e9fc8d4152679ae40e291868fa4290d4688d9fd66c31862e63e20a8aae4c3868b353c59c7cbf89adc2f9de4785f25c4556e8f5085f23d4e2c4990b74b9f44396e910909e27ea5cfa29ca1488a112278cc4f9af9bc7e962bf89847a7245e8a852162156e214266166d47842ac57f1516e858a7379de455170a7989670b47a45ea25c469fa454f585a3c4aac57208736c842dc871b6631512278879a3cda20d4b8aa6442842a0d6e131a2add227e90d4c47e9a4918aa840734acc4da0da992562a10b4a91b31788a1235fa0da57df31748a9c7890e28485a648d22e9153acdfebb0f1429171fa8a9e33b378fd454f14ee3e17c8f0df132cc4b91e1f2871be26bd48847cfb8bbf4465fa49d0b78c1445cde8f88708a6f4895b1510778a2a8b87f1e28aafc8a9be16955c897c344688d98c5c1272f86a17390852362e2fe172d0fe4384797f278b9270de43d0e5e3ecbf04acc62e6f85c55ea46c1f343898a78d850c6d132267740e9e6f12e438de4584a50b19434ef2f2be4392781c7c50e2a2bf038fa1a10b31103a7c55f67f2428a8fd469453c483a2b2942afd86a3)))
(br 120
(br 97
(k 8 12 0x66a9c8694d8ca5c4365e41c8aa0f2f318a7819bc4654eff0fa4e90e40cea5647d50cc6af0af508bf2bc7f4e83f91557a7457a84ea0d6a33fc22a92acd3a7f07c98d0a3a8b34953aaf48d1c26b1b83859a1424567358c8910973064e48cd429caf93d161a182a728c3fa7441d3aaf031ace36ff92ce47f88aa064652745cbd0e1ed15252b33f840d0e5f0989de9e979bc7c9fd4624c40a6c89a163790d13c92c0e5e870a2ca515898f98694322682a1a772ce4a7f6081f50e40a8c2ce1621d6ea11669d08caccf9438b32867b94a455ead14228486a9d8221a839732f29c49626869fc41e6a2e64abf4e897c342865e5fc649b8bfa3c4d2ef3)
(br 91
(k 8 13 0x3cc454aa415159894f47d2fa2ab457d2f818f389a6c8191543486a3f03938b347d4f89a4423515255224651f799194354523f054555ab921622d0397856a1c7ca454f8991b4644887b50c4c859424684f22c8aa455a44d5710e57cd3212452b317faec4bc5b42d3224b45508b38f644d0c42d4d86a4b0348825b0781a843e4c691429392428309790aec34a0e3ed1240d2e7ca452a0f71350ca98518992f1ee868b20e7cc0d5aaf1674892522695113b3a457644d0b799052274d0f389a0b31226f91534c92d48c1cc6464a9a6679c1c3292d38c4d161228fbe4a2895968bb3ce4b0729a82a2692a165d9e6494bb5394712597aec85bcd33318188d23e4b5294650a92a4566cd)
(k 9 16 0xaf12e2bcf6ad226bb089aee62608bb83a342b63e2be1a8a8ad256bb89be4668a1c0d5e20651ae42757283172910634ad065188d26e06bb11695a862ed065153149e06ad43cbc40cb31725692b21a41663035dcbd0e19aa70cd538958fb15a7aecde3349128cb92b4fe1154e92b40cb35dae51e2267740c4b626b35784cc7b20d9b2b10345662968831ee4295aed7f0b0c60eb439588aa457220c915987f42c85c4d19233391f21f4f642d6691578a1a9cb31433d9257c90b59abd5a167190df131158988f0874acc4b38c944899f5761824e8eb2b20c4865622c3ea627b89aed7eff129899fe26c3da16cd5f8cd3fc4392e45c4d7605f43aec48c1c10e3ed1626975692541433492a76628f13abf25d7247c82a168f0bf131193d84ea3c8746bfd66f309797886a2a973f8ad1e656b049791e4ad7ebb4d857cfe469f285ab442c95a6d7ebb03e9229756846d15825d97ef38990b10b79afc8ca2685aec89a16b366846c94f911f2364b071073e4eb0d25705257152321d61a2360af321a22d2b8a8a31225197e3228d1e4e52b3f856a57154bcbc9589d28d1e2572f3f83fcad7f0b5c83da2aad22ab90b93facc2368ca448359b341fc2362745958a2c15e6514468a99732b379fd5ac105f989664652b4785089b98c4d2b5faedfe93083c0ca3978456332f498a32fe1620e82a32977989b176959152ed2b7ca1d4705b438fe5fc2c8f8b396a428cbce262571512228a7ca2a8756a8c13703978828a8cae2a7f4991979a5d724ec12f2b2463e8ccbc2ce0a89bcc29e5e3f849cacf35fc2d9a226bb23e5262a26d2f94b04516268a847aec918cbe44a4a2c7ca2a0b2b3f92b9a92b8589aaec918cacdfebd)))
(br 95
(br 121
(k 8 13 0x2c4264b198a6c989faff2e41fa974985d963314d88c9fa4c91a46563317f8a08368bf315891124b3146d157241c9711398a0e6310b98c0d862528d11a2635985cb44b56961a164a51b2124a12e92d1d4d90c654a9d094a1a85415364c52943442c84448a134c1446a65fe0e70528a82a65720f682a6c9ba9618c81a89294c5728d2430b52b04516625064a47e0a2248f4a498a4a82ae4348b93fd1a85a656e4c411b455cc4446987294e90520e4de632526f110c34d9254692b40cff29509694144ec2c4cc4410ac35b91f41d3346ca54acd)
(k 9 13 0x23286ccc435154ea0e13b2999b0c4950d4653aff15e5b89d455533e54a2756317162528a55188aa95820a32ba94c34e89d13aef66c2c495273691942d4a619fa30c949724ccb90ff294cadc8591961abc94a32ab87fa6f193688bca51999a959a3fc85abc3e62e0f73385a958228246bfc296670b24e2e64a0feb98a91341d1594892bf632c34e9d411b294654a22a7ea32575ca8e4a531454fd2632d4662e26c1332152a0c4d94a5ca4e164c5294644a4994654b21262fd7f849a6c428755089329d32ff046a829d49ae443507a0a0a0c649be5058b8934cd2185892d447cd15217fa958254c5394af91723d8a541c2c7c93220a8ca3c7b20d4aff2163e505173198b86d3f5fe1315cc2cff41a4c3e54a455054651e23489d048aa6719416523e482a64a57f925414750ea951fa8d07ca167f96a3282a6572b766cac2e51a336a68a88d608cd7c8c11835317266be4c61ea8f24296a0c66836ae62a1726d9687d909bc96a427b858c124e85c552111a4acf7052a64c627197f882a4a18e8a9b15e4d8831bd73151fa2e65af9102479723d4f70b26a93a4a8c9f213713585253f662ff5888d2424ae269b11a4856244d1541d3af522a89b345053a51ae44c93a408ef13a7ecad3609996a75ea668fd5cc2c4b85151536a43314d84e96315305ea42ca2a759a1f24b9824ed146087d8aa8c7c92efd5cc5c4952b26313a28a49f32511a44d3685cc466c64da2271530453633319087ccac41657317ebfd26bb))
(br 125
(br 93
(k 8 11 0x28c3890746c0c66acc15e6fa984b9668797897a1d7a12e59a1d1a23c87093a6315439b43f51eb358c5ca787ed4c8d479152a697778778c1a291743522b9262888918cb365e9306096651c8bd3d278aae48a94796a4ef54784b527484e6995784869e770b9a796128e2e69f1536c5c978b9a7acd0f0b15e2bc970be938d8f5126cd2bcae06d4c97cef132969179ca52af10397c1c8ba5a938af28a46a46522bccd97a5cca42c97d4c4b8db170da930cd246628ac0d1eb7)
(br 86
(k 8 11 0x529bc488ef52877a5d7293115898915289145572871038394ac303fa444552eb94984b9fc217155cbbd0e16675028c55de8761a7425d4a234899727f498948ea24e0a7f61b042ce5e25cb38b92f3d8b316715859192730b529031ec15e4254dfa515229707b48a941ec45d4e5242e73155b921243592b2a1c64598508cb454893a214950f628a74918a850bbd832904894b29328f230686246b228c9522a9d28ce586af)
(k 9 15 0x2350b0b33f88f9dea12e4b343915484a1c6440cfe8cca55ec30ca45519479194557230c418f70394adc22a6f22a7ea1d72119479dea52c48590eb90fec34e8b908d8ba16a5252c36082dcfe1fe5f110ef6196e132b75cc544e8b35cc659a08f3be528ca943d51e3facc43ae4465de4b8fec323261972464459153fa656e12f2f16e8ca3c7f59b34264a54787eb0d2ec13a822e8f9891794a944bae43bd0b40c3698d4221c6f5188bc652ebd12d454cd43acc4b946455de2528aaccfec30992e66246cb98cadd234711742c85a3d4a42c46a168721648a8c469de979158b8ef8584bd0b32a454693040d178fa1c8ba168f4e91725d82a55c90b10e8d2160ff4f4990eb908797a16f5117a790e42d4acd5984eca7c5e2ab910b45d1e4547f22e875ca74888a58c90b8ab356229411a631444d6368fa16755990322aef2c50e9d1195291f1193acbd66970de778ef48a8d8629499132529245299454e3288a2a8ba3ca29ea54e2a5888b90e46a5d66b95b859cbd171de8b9670b0b385a9481adc3f52a50c5a4923f9fa7d4eb0c45e3221d1785877a1c77c2d175885ca544450d46515a996281a2ea55b83be6e40a54a508cace5e9d61a0c438f685919166a9a2f0b5287d14a8312f14b53418f7035b8529023785ba94cb291034ea1c94a2a86a327561a455f39)))
(br 130
(br 93
(k 8 12 0x12f102ef0798a9fa24d828f1623bc8f4c8ef90847a6582f523614e58942652065e2ddde0f34baf479926a1157516928cac4a292f3ccb645d2b24a1ee630324cf336a651ecd1538b886c0d432ce5e1be16233151070758841e528dd8c47a1b0350d6eaf056a1c938a89315e4ba659a252988ea991de2da35820df5342c37ac48d7eae44c821cb75697c8c85f4ca14508b75885b2346f4c9b48cbf6622328510e8d11a46e32cd3f56654cb38a850a4ca9a4e4bd369912b598b347a3582ff)
(k 9 16 0x319e4971bc42cdea525e85972b73f44650750d5e598319031cd1a85a656e2dcb352b3428543579663bd0b2166f2bc9752b042948758972454839198aa547eae4839492e5198aac416f292431942a955e119439fe85a9485accb911e5ca32438b9859feb11321644926652232a52651e22d032cd72b766885ae440cef1474397a2e05947d64b985a95828304999d4224d2e1266d41c9920c47cc441d24539fe3f51f19588093533fa843f5269728a3f9fa8d59820d0e9b0838a897a0e6259a4c49a5d72292b1294991364cae483a623f54559a349491e23cb35c9fe831324688d5ca5d6e252cd1322b294a4d9a7facc7fab2948fd0de6d49894b34486a693bfd32a711a4cae44a48bbbd2742c614795945d2e21690a65295386f0ff34c9c419729b234479730b49a95832b1155288b10e49bf57220efd11b45c55861a479097ca56e184796190b2dc50cd24dcf2c3399fe216b75cc541a49aa86839e586fd578618931e4a992177b0ce75901254b2f4388d4bd2626c93235fe1941fcca1fcef399a41c50e4961ca44b90e21d8623446a5d26b960ab45e91f3990d12f9386f85a644b8f64689797ca54a23e47ccb374a50d6189913294c7c4c48d4c8a71fe530d7f8992948f8a59391f46846c7dfa975c81fe230717a23d6223cff5b83fcfea159845a649b2cd73250b1294b32dcb610f0310e2c6a13face6e294b72e4de16e5ccac2e432a368ab34bc7d9af3))
(br 140
(br 75
(k 7 10 0x7796695a1c8a8ad529722453366a4c56926294b9334fd9586f2be27171274895e5c92954c912be2624447e6689a5447c8ba3e66a522659859a46a71566adc3a9213f55e43459886ccceb1b9c90d1dc8f95eb348b0c5c8a508d529fab92428fb0d3af3)
(k 9 14 0x529ff211867f972fd14a7f9865b9133fd665ca4411f31589721652124485a2e7fce447bcc11ef39cae4c3528b930c16e72ff1fe8f59a74379de1b4fd47a4e2449d898b31bcef1668f5c8913f4899e649a2e6d11ef908e2d8915391eb37faec488915290b45cff23c47cad625c9074e452cac9294a915b8fd11e7faea929b48d972779fe24d1ef941d7616cfd1d4bb24a9a887978878f88bc95357fa4566cd17a5393622b2b262f32f445662ad43823e4ebd488ad20e59bcc9129d860b345d0b3145449d7a61a454610b4be2b3111511f270df135ba448a82dd0b21133153f6623f43392715348b722a9348bfd7614b153f47ea2a2428552ab442cff8aa423fd175889522e31a156ebb0ff42d66378f61ff251fe853191754d6e11559d0c94cb586915787fa3c6722abd1fe43acc2950723d7a21d66910b37f94b42cff3d926099a9c54debb66a84294ff22a4e54a7fac45292b434be295157fae4279dec343893a944c4557e922ff12f42e2a42e727facc8a939528a545562295e6b94784556259a1c8b88785a9413aa543ae54645c86c2c4988f5bc9c2ce5e4554f8591709953e2b0b47ae4909312cdfa4855310eb385bfd7609d3fd6222b315c92f13b0b3fd761232f122ff59a1c2cd2b4ce5e162294b159d0dfe8f0b3489312cd724bd2b4cd1e4adfeb7668b926627616cd3fc9987faa715a1adc3a863428ff4a8511ec33686b34e8852864293ab348b0c5ba1a8b8cd127a9adc24f0d48a42c345e8653517859154e43349ca748aa7291a1da5217fa955e83))
(k 9 14 0x304af0632cd829315e1df1566cbd0b166ff0c17f86f4392e578af77b0c3fc818e6cd5e87f0cd3fbfd6619a2cdfebd1363188aa3ddea56086f0918abbd861f23e62ab1216a5216c31114a4a8c9582514c32962a7e9d47ca524550b3bd869157d1c899fe3fd7a59849a531566849d1e77c2c4559b2f14a3e8ce49bfd832b136528b37f98608abbd87073e4a52cd0e24e8994a3e5fe9330c4986f127454aeef618ff59a1d820933f9fa445df3b4bd2e4bcff42c77a94455f29494548494c55dec357ab414e81cc497294b3909312cdfa1fa908fd959133fd673522290a52a5609110c3818a89fd672516259bf59af30c34e8478feb12f4b3668a511e4ec547cc949da8a4093a94c1d5e5056905e9e64b59077b0cb783ca457be5222c4bd17a59b36562cc1fc8f5897a2527f59b35e6115216629b0f29485b4cb349491e22a3bc8f42cc5364a4f948adc7c877c5c2d8f637c2d323e5075babd7614a66972b730c5b91b61a44579665b986f50a383849986a30b92dcb349986918d9272dc24f1f48b0c5b986f581ce48b91324c7e91a7cc5d725994f22eef0f98bc7d6f2b1de5e8f62cc97c0d1343866a74b9234fd2a6958b99dbbd262267a9133d6427ec6c838997aa26650f581a3d6ebb17623d6e0fd8fb0d662dcc352bcd2f2d)))))))
(br 120
(br 127
(br 87
(br 91
(k 7 11 0xa11133aa4450a147e9221a489a450a6684a88366c751f46c6199a4ac86b689089509434c92f043a1c4d2208f20d22c94289f252a10fe990f6915685116748d0cab91da5c4c2eca3534ac543f52a508c344ece2656f146a7070792455a2b4c919241a450a23f032aea5c4c9cc6d2af9)
(k 9 17 0x11530453c8d072cc5d9a48a98259848a9e471d26e9da469a9134d8912ce32f9073a98ee819670b1225da323f85dc65f240cb385a1c42d533982ee8ac10bba2be445c56260ef575145697680c864647521177258192142d66570ea3287da868b14f53242b340c59a2a90a070b2a883d4c8f8ad1666f033f8774d9ec8185fd1e2640646304b31195d9a49193747d073c99a5f9eea644c48c64a9943a3919b1c5492a02c10518ca7223f354860323122a2c1e5e0fa4dceac124a334914866a1f68b2315189c563a23b1326c2463e244bb83cd42d91b52d23197c98c3e51db38918b98e9137cd9c91983270f94c9224a9414ec1cc622416d0b3aa643d92544a7442d1d91a0e42cfd7ca54ee51c7cc7c93c9606ab20e6082264f0b4191f11f7e919a589151450a3efd9e92512b191458f942fd668fb9086b47e0a6715742c9ea8afd8f90520afd839f44d6962ad354164e0992aa3f3526b05abc064655c3e6af3d101abcbc8f9154141d4998aa0a433e919a5cde263351346c2da2651d3790a64a39639b87ea336391a1c3f64651e370559a7c839662cc7dc5686091aaa8a2464a3fa249097ea18638f87f7dc54489533fc1e4e22b1324b2324655e267711f488ff37079568913aa9d3648489a4315859153e482c8c42acc1f263a9a064f64621d671f41c28a9f1233aa6d5a50c851f5220c64dd3ea9c54a1c953b137eb2427c922da1627cfe0fe9f4284650b3f4ea82a7d5a20e9388548632630b690c2c41e6a3e67a3064efd50844d5c44c9c8c90a4de6a49e4b21113598a1a4f258a9fc5f8a3c9626fd4e9154643a90b3d2321d5123d90b83cbc40525449373d8a74dd67211661674729e328583a9dc3b94f3d7ec4d22c3))
(br 93
(k 9 15 0x40cb3092a636f22a7d89a7c4c93ebf1234ac9d5e9265f885a327e8fd82c4c8d85fcc62640519081b3a0b2522690a0a1e52b3191d5d3e670fd275264c82465c9e66b57098d2e3223291d2c4988d66c6e6a911318994b4ad7e1f44aa0a6791bf43cd13a59fd3f0720659a168a882a2b69135b193b2109f8286792bf6464849dd1495a5f031214c54d4d91a485317ed2e262073111715206f93048a9e689a069d131a5a7c4c91644d82b3a3859a07252622ce77190b38cc2c828b38c90580c8c24a94be492b0523b3923454fa2b48191a9d0fa5fa7e623056713ab9132a2a2c8c9291948a2aa29237ed8c9d95f8997e0654f93afd2346093b3591d5c20a8d98898bf4b393b3591a2a2749a91a9f8cd2e0e87236486563f6464bc82c6c2660a2750e284912659b2313a49531245921fd3313b489d25492a268c9d44ac14495314ab24486564d602256321e48125662bd0cd3d96f3c8793352223681c9513404fe99a983f5f29510b44ca2c8cf242d232ccaa48cb38da644ab2490913a2af67a3cc8dc0c28c4c8da0646e26f9113a5c1c2889180840d0e378f631cc4a1b7869334cf23226828919550e66acd1aa7033917290f33c882a34c945cc69615483a2a4564224d6f989e48aa0e8b9d881a0c83d2c41e96fb9781d49598d4d3b2635f1f28a93189a0f4b05f49bee36b7)
(k 9 15 0x2a2b194253842c86833cd3e27d233ccc355c1c538bf2e4b78ea321055ca7ca79186b1fca10fe9f29e0e8b05590f2b1224392a63538ad22aab29e4218d2b12753256c34757e13ead0c66493261883b353e43ae45ea9c4551d30cda27cc39089f20ec37eafd16135496433108724caba1987150bd4f95649aa679c1cfe9d0569246d3f54e41d0b4387ea9e0a4051d28495a3aab5f882a7c8299aa723a4c93ebf17a568ad389242fe3a829b44f90e27ca7668a72469f8297efd458c3284ad10e61a9c859e6126cd9ba967da7c3cd0e3ccc38288ed0cc33cd9aab3fb045c96655907224752648a935838839d52a9788941e26b917283af49a9869083fd054789aacb34f82db0c92aac92b242ad226b0731253fa42c398892b0d227913e55a554e455351faa70a723e959f69330cff2f24a09f2ae4a7f53c4c8083c8ad3fb0c4a602695385cbf4284b33493511b415c9fd3f05608b91f2ab2cc93a0e3e49ea6a20f354893d127357eae49c9f2bd33a7c10ab3909fa41cf92cd2227c4faf5161127ca447caf4cea713247d3e7d93983848ca5397c842a4566b766c6c53861a9cb74483390eab0cea791816f1d8fa56ab145959222663aa77c8a710ea10b78da456648494c4c8fc8c89a42b32265f90a0fd5397eab0ad5397ec94acc4246b92ad0e1fd2718649d573148cb353890a4e7ecc57f254e84c60a2345094e165572719e4a6d2aa98a3a23e98aacad828508bf21d567509d23556672b64b5726211a56cc60a29c56943504ceab92bf58303)))
(br 131
(br 87
(k 9 14 0x1450eb19123a29222463240cfe7b232938912ecd2177191fdf246527918a324481a6a22621607012b64f4597a1c899461fd1328cee4553519b39a990544d670b0a9c56760f943cee6a1a52f9392547d2724f413e44150f237e89d26489a4428d134c913489be16c907ca8e7651e263f44a8f67c98e461397ed1e062444a9223f8914e64e2548fa45fa4509193927564cd9c913a3a7482899244ea4eb26a613205f5199b354e8754a9de16ab0758ca1646cfe21691a1c950ff057e91942c8ca16a32727f2468dbf59a11f415fb23a292f25b1942c46e6e96bf6261418fd4c4066a86935514d7232263f5064d45692b51334c151c2e4e9f06b29ca314e44c8691938a115a2053a42a8c9788dd1e26918c9050894fa8c284f94389f1dcea918591326b1b22666a0b2308753821d3a48d5450d2617277eb0c172751e55a1d5154c842d654244ca0c0d2a2a651d012ee2681a644a6b225b0327d0aa112e4289f3c92950932ada2822681aa6754bab4a110344e8ea9a829d8cd564ea957e861a0618c5d569033acbc28b1f81a1c4b543132264b529819033aa5522b7)
(br 102
(k 9 14 0x2e4979e6bb07e9be4649e5e49de6bd2a646cde49c54e4f2b2ce3e12b8fccd273faac9987ea6b1b37a5ec321625681cbd0b5d828d274391b40ca337c8d0b5e844cff2711a48c6c94c0d5640c214892349ba7298a6a918da066f12e81cbd86a7053cbd2239853cbd1625e995d86f4bc59c7d2e494a725c9525292a644064e8fa4a792022664a8b1564ccf91f25565f034ccb4feb70bb97899aee1625d032ede642cf35e87e9e6a110244a8d8610b95842d324ecae667f28c96a4a1fe530355822d03419e6995bafc4b5130f996a168ca6b2329a4e9664393189d2d461fd0b4ac98a5a14d98bce971325a28e96415254b535ab88da28674d4c152c20a8d98a73637ec8d760b97e93c4d52d306167e8c146a8c4657e1ac4acc4469f4a191aec9a87598a268f96e16d59e63231831f7e9358ca5c16e832ae9e21e3e28e97a5d372ae267f998414b74652f331535b95554e3219e16910b3428ab416164950546a8c49485d5662fd0a3338be0a7489475961cd6364d49abf430e6a9105ec8cf3359358f901183350ea35c151999a5c2dcca247337ea2c85aa642d052dcbd2ae662635342d2f8989ca929aaf5e67f2be112264d63fc16a69787d20a9a9ae462ab3585a8e4e9f)
(br 97
(k 8 13 0x819bd2f05e9732710efd45a7c979351fa8b4f8fd0b945ccc369fb035fa749983e94259d3c8a8a3c56364554d2328ad1e669f898a740c26a8a9f50d5c9422856f33978a70fd49a7c155accd5fb1b25e1c4b7234ac97264bf53f33828978b71c4a9bf52653c9c5e8ac9649aae53a10ab7232fd50ccd7e971013252e20723192979788d1318d891bf606a73783f6eeb9135439251133555a743c95737871bb87118d0aad0fa10d774d4f2455221c42f9e53a18c869f67142af41e4815693ac110b4381e4d644cd5562260a8d4f899a4e9d10abd13b011354490242b257ea3)
(br 92
(k 9 14 0xab20a938d9bc4152645505559fc4ce6a454439266551843992ab3cd2a3247f153559e72712d64bf427693959668d82c7c7985ecd48d9988d8193524c22cae49bce4f2f25e2b465898ad8a88dab48d828f33ed1f4aadc9a92a82a2644c89c6c59c7585883a9c9c8990e44e36157134bc85937a9c164ec13f88714b99c4c2b47d328f24cd0e0fe752360b274584c6a64568f13097d1515438ab21d2a2dc98bf60a07d16663470b32f89ccc4d4f3978f325f1589899cd51f3cd2a47c8f9843f4fa46a4ca99fe0b274b891c14b1cbc4ccf33c87e9f60a5f1e620a7d918b32ae235fb2311af398a1c297233ccf23cc4c69723438969fb233cd2b4f0fd4e9450fe7ec1459c951a52cf34a84bd233ce8a8ad4491c2c8a96722e0afd3ec4d761947ea16194ae3245d3f849c7ce2ad0798a8831e64a51d2f49417df63ee4f3532a7442e2a82843d148fa1691d3e6a2468dcd4a3a5f1508b3fc16ee7d23e46e624c6260f23fbec7d09291ea685c7e4e9551a7c10b3a9fd324f94512624e7e9f49599a7d2e0fd98a547ea663f6267d5d88b20c4bd1f42d1349d3e7d1fa27ec68590b1fd9295519331fc3fcbc518fe49ca34ce5e93266f30939994613395a4c875dc2c4cc3ec4d277e92751a7d3abf)
(k 9 15 0x439e68589318e5ebd043c7d2e21cfeab0fe4592e5184a90c4292a21a8c5192a975ea7c54d039791f4aadc5697e998ad2fd162ae061e77b52d330bf7e8ac8f3a4a7e4e8b40d820d77b0a12b68a7ea2c2b4b227e6225ead23297a7d433303fca6be4c68e2dcad97c0d2e14b59a7cc928a50827e2a790f28598ab54612f2f1fc9f2fc9790352cf33f87f123a59e68d4f9ac56896a7d1ab314bafa5e274a5a34954f89d08e955fcc5761451555b2f0b30f2ada29468d15a5d897ab4bb49882a2aad4ad2757d5649de67f1261bd56fd1661fd56115a39fd331054555a0b2799fd7b2722a3260a59956fd4b85ecb45255a5ec143c9124cc554625a2660a8d42c64bf5769f1e64f881aad824553a274991fa9f5d899a4e85a7d46bf3e95310e55d3c8d8ab2365b5f17656cbc93a529786724cbb206ab9894223566a71039689353e362bf3112d81a8576b711610d334b83eaf4b35188ad4c8aa4b478d945127252971524b1b10b4c89564a332d5da7d2313)))))
(br 129
(k 9 15 0xc1095559235187ea4b314e92510e8560a6c7c9660ceacc9d569111d859235e8c13e556cd091c76161457ec8d923f4c10fd919f28712a1d4957ea5d56246992164b98240486b26468723a8584b9d492a7495a0885a244aa5d22ab03a90a92a45124b982c393abc98850c4d0d20a8f4b89125d5e05d8a1569ee8a2143a913429ed22af0a748932cd03791e6d10b2a97d2215479244419b536122a71228e8378f24197d769966cc42be3a9286495a4954548abca2a4abb89be430e422563a8088709193a627914798c161a2442fccc6495c3d9fc15a59194712549bb38ad1d4bebb89a5e5e1315d4ce19482a3498a165a87075214b1c166279079a6c912ab1b1723cd363cd232d98a544a52242d1d2c6f34d87f2543a8da9155896c7436a4439a5af34c855a456612d46d2aaaa45f2cd14b3350a4aabe3eb709b3f58219a51d0c8ebf5f21fac17983047ed8d37311f2304fd3ce62878588ea24f90abd8e62975b8c944cb93347c8a6a4a9d64b0c95c2c30e6223e85cc59a2dcb930d2e42d82f39b91d4c4a09778eb049892eb701fd934d4487f29d2ec3008950a1cab66cae9a60c2e4e25caf20d010f93f8f94daec14ebb30536f319a9385da9c90cae630b04bae5e625c9d2bd0ec91425393a51885b35f226cf34baf428c92a766229c5c93a7f4bb0c4494e4753223ec90eb1d4bade5ebf)
(k 8 15 0x4bc650b216439564fbf4245154c91548d0b43864a828e8758593c4a89d25682775586092e4f085609dd86122ab2649a9329d2147e9d47e8a385c5480a2a454fe7e84297ca11d616890fd1ae4661a5c428fd3ab053f2711d14d4f917130cd499871b4b84ba26910ea4ab357625c89be55e1671b17212ab9166cd8da5c8d91b8aabe3e2648998644cc38aabc9790651e2628a46c8b3a90b2f1729f4983aa7d869793adc44e8a9090d17657c64b7a5851ae45bb34c10cd8c88ca7e268ea5e6613e972be3e22c2dcc38ac7425e9330d2e60c042e48730d3a4555ec906194d19d728951887126b930d2e4547560a7e4ebf1231cc974e98225c27d0542e6222c8094d898b982a7d2f275b8cd19a8e956c121a17319978cd09b9593eb98fa5c4b99214e634c89d1ecc1232974faed7ef3))))
(br 102
(br 129
(br 95
(br 121
(k 7 12 0x7f41c3c8734487319c859e523305729b1828387721c98af5729d012d44933252bcdd3611a61cdd1e1fc4950544a0ec343a84474da8b8b91e63e23446bf49d9181e4e68d129469fe0e26c8b8879bc2c3c9055c8b933a3582ab043a8a5a20c7721d8222e6b22e839214466e4b443b06533304a5132d5bc7ce6266859dc874e8779ac4a51b1f42ccea5)
(k 9 16 0x595296eef0572dd239b9fe0feb797c545ba5e2949d4a47caae470724a4b5f22acb91159ba4e9d98c2c5384e9514c964fe23e6791808acc4fe9d43ae44d8a143cde1610ea10f943a9490a92949f2a77f88b0e68719c19d1ea50fe39a9d8629c2da74538f942cb6791fa539fe9ba0e7305ca4f411fa8d3e63e1fe9bbe6166722a4552d133377c8f9839fd562167ca54839f28d1722e62a47d0b4491f7ca6c458f24487fa24ce2ca9c3c91641c82a164155597cc4f93fa6425b3329d1f3987fa9d0b1fe94c7ccea55bcac28caf14653a762e274b9858af29dfe0c14d8539cca32bc9391a9d31c5d0b2ae939065788d53bfd4a0af3a851c1ebe890ea52be477a4e11246a8e0f29618f948c46b0446a9c8f8ee2354eff071478c142d0246c5c4ca464944a4cf1f60c9c292672751a1494ed7cff075584c6a28d26c9522e9988d4b63ea507ca6283d46aa4565a45a656f1d11f3e56e10abd5185b90a46ca54e49cf941cbd1f28384a4cb5512735c95828d5582ac5721e66908ab51c8cc107f23556129aaccc4bc24ca6ab4561c1d3a0cea292745d1e6914161a161cc674b445d4690a76a611f39adc57cbd17a2a249e8a8a8e5e969174be8af90398cf1f4d8a310a639391f214675b8851addf2952c0482915aa8a8a1d0749e462e4a73bc5cc9e16136632526f1722353a878b848e4a95d450b3bc91c9dfebb))
(br 85
(k 8 12 0x264f9488809e493a451e1fe0e3f52713a872428d13a7f0fe2930595a02790994a4f99e8671fd1a1834193a463ea709390c939e51e264b1a352d122433cc1651a4dd323c82cc59afa34a38f5afa665b073f893cb4489e68a9017c9e44c9574691b4b5227312a3e51a262b914b29236f94899c20e794688a9667ccb52221705454f92627c9e4839f28acb5327f8fadc24ef528294c7c5b9fb07a39271f21d51e3fc7c4ec1e3a1947d0ea8f26c47936b124683a745ba9602af25651e6e4940ea8f6091d4955e3f8438ff2548ae68220c48ccf2b0791fe4af32471da484a93248adcb496619e4623e8760a3426f51275660f661cde2a7f94848ca51d0675391d3fcadf2ff)
(k 9 14 0x98a3eb12cc4c94a265625cbbc5989d588a52c4ce5d9462e4b1182a377a3c1be2e2765e544fd47a3e4749119c92aedfea71273f494a2b3716260966877f90747c4897633bfd271ff0b3f47f8c348cdd4e1174a4998fa0e91c748ba0e45d0748d32bb578af2f44a57a8710f0b1075d97af310e2bc79922874490794b0c2c4bd33a4e11e7fda419d6260d244552560ca50e4755f231290ff8aa3d7a24a8acacf35887992233a1d8657cdddea108730e565d8a520c49d32bb5788d49c8f176608b343a848ba4e52446ca4ce49c1656660a350ea51065dabc235279584964e995da9dfe1868f08f2ed425195e4711e4d9466192114791d2447973315886f4dcaf5299c3cd3213761982f3529dc3054a147a499d625c8ea28c3cac452946c10b142d4aaf4183c932a4ac44cae5e6877783cac447a2446899907313cae411b2b44a9c11a6194842de66f073908927fa0d12a50bb3ccde23ef32ec2f91f799ccb94690b097cc4ff2b07377c54ff41a656f050619fcfd5782960287080ac4af202b943c8c5294593a6e43880a254657b0dde29419d4a9115e121529325745c6c5788b2bd4a20c2f9f28aaec914ca3c4a8910fe834cae56efb)))
(br 119
(br 141
(k 8 13 0x9f1264fae427e0ebb0f941c83a64a5398f949adc22e67588a324e838fd33ae53f230b922ef94640fb154c97a26632a34f9174ec57c965051d9d9012027e92319a99cd6e10b174645c97a2943ad5633013f5262e4404d6bd04cd555e4c46b22a995c9311f44c6be939ad7a9f91a5c24c91a7e3205d95e6324e4f197f93727e1624618e329f83a8425caf0c6a38b831a3caf7f8ff0a35c962454f95dc5c54cbd2e62e9749822abb588754ba4d6efb)
(br 147
(k 9 15 0xaf9c9315cc8c22a9f5cafc5791548c974788724c8aa469f5cc64798af2f4b902bcb29d13bb4a3d062f52ea58c92d0a2c5d534fa5cc10594ea957e27cb12942757a2c51a5fa8c5297eaf0aabcd725288727d7a9791c0420e764c5194a451ce5011465e972919181ac675fa335328a488a35ec8d3e4645193e57c8c28d0294894a8c35ccd3abf61827d7a5d97297252a179c1c7991749986304a514a5ec5c2758715a28c39b88ca028aa1c25e2e8aa4cf35cbec4fa3221c9315395a7cf34054120224ca0a7ea7694084fb04589e45da6427cc3608b12bc9f3cd046094a4ba8b011765789f9bc651e146c12bc93202c314af394851a1cf31155d9464ba4c25c4ccf315306820fd1a8922e9e479b050725a1ac754592b45582999888d246798ca7d730520e608a120e60a7e0a7d919414a4a3247a8430cf350b04233054fae48a93b8c8c33cc4fa0e0a7d85721c50a7e46b113e48c338d6c324d42bf4588aa0cf324c9f5d85097e6320e4f8494854a830ae438832928ca853f2317e828a120e464154d7db0d5eff)
(k 9 16 0x8bbec5f96e588a36097657c1418214a5bbcce733246af82cdc2dcbb9698248d5e2dcbb2bc798f361b060b291e650a3209fa5a67175f8f5918579764cafd2317657c661625d371e65dc5df69d18221652a0c61bec80937b08fb9cc8d5eff106a989d1324e4994fae64642c45cde172914398620a83ae53f4b518c32fc83a7c5097e7d9728717e2e60a7dadc1956227d7220ebd509f610eb95f9fc2fd3e3ec4e9828343a8c5e8a7af65e146c113abd2e50e498a9a7448d177c8c182ae53e4a44bd4d96be45cc14fb5ba5e662fc4fc1450c2c619057f84e587377d919243438583ea7c4f99c570b982a5c48541b3a8e514a326f21b0a4a25cfb9ca1e47630c37d9393a84ec8c9ba8e9cbfd0610591ae49194341942ff4fd2c30d7e3ee7220ec31862729d85a1c94a167dadd061325bbee3a285052744bae53f335788ba5c83a1620dff190794e87d5c91749899c1c5cc2cff4cafc2631747a525053124c3cac48b92e995c9ff050b7998978bbed77150f327d7a27d725b89f05ccc60a838b98a9e44fb0426e8f5884dcdd6e20ab12324660a9f5ca2c27d7a5b84151948cf29f5c840923415729f60a5e6645c3e6468ba0420e9f91ae44f98627d721729f60ccd462332b0ce5b85fa7e0f63107a29195c8a14edfe8b1174fb0576060a7e0b1f45c5bcec61bec19d3e2c4952e4a143c8c4a90246542232a16196e285622dc8ca0a9f5cccd5efd)))
(br 127
(br 141
(k 8 13 0x2ec618b35d8c333a9c83a2e2ed329f14a132f90771ad16a55b8c3162295076199c91aed4e41c5da653e2ec5b12329092a2d6e2ed4f5f59c642ee52838672ec33839966c348976a7132af166838795e9329f8ca842cd4e57849adc398c31e483a34cea79582d85b5ba94224ce3c86746a9caf8088f12146a9cb75d8224c15cd0448d332110a294b641dfa29442ace43194fc14809222ca524c9f2829012463223427b1959a456e41c4f91f2316f2909f91ae408f31a5691528631dd2b3684fa460f1912a4e4fd4688cae48d48be4ce0fa50cee4fa64464fd3a8aaa3ef94fa542031d3e4c618d868f57aac284a52acce11b398b86324cc39392757849ce47c93226673451762cd269114a59c856efb)
(br 147
(k 9 16 0x41c49b0459d1fb19867984f90e869589f30e6e8388ed048ea164ad1fa0a9693256c33cd82ab22a3ce0e1729f18679aad83051438aa0e60bec4f94e2dcb11870708758986a5058da54a2953e45435a956e838c9150f35ba6447a9448e02a724248d438ca7e0a4550541ca5849d2d3e48c935889f61c654211ebd2e479926b106324cf34c8358c7433cd4ab77d92b4749d186498938ea841a4c650d6e40526a710560a0e454c1a19213f6469f5fa2c928838c9f612b4ea1c41532b73ce0e1e69f2844f895a4a9d28526bf3ed820574c9628f04698d32a713246907405194e9628720e2928530539808a10f210ceb558ca7e46bb0509326094b0513eab14a3063abfa1831aac8ca7c3f4a236c1c4fa240d2a9c650bb4859284fb90a950622aab4142142dda54b1913955c2c2423aa54eefb6192127c4853f0b2322ae7223280cbc8c957392d8bf2aeae1072f07d55ce642551424e50110b195288ec1c3c943194c89f5598c2545593ea18cbf646af)
(k 9 13 0x29e332f16f370fb5bd147da1614a50a0e326d13b4dd568291f7d9fc22c9f8c8995b84713263106b73688e93e994e42254a4cade8a13eab13f0523afb3fd2c3fa165b9538c83fd0d0b4644492a5caa6679c8bf11e3faae3a48c4c90f192168c8c33faac5b8fe8cc153f571565fa0a919f619c8320a9f9a8fb85841bed6e0855293b011429f28e838cc845583aafc24739464f93aaad2a2928cc75422ac2ce8719227050ab20d624a83396d7246543234f810f434dd5650d7e82c9427e0b1f09f4394e0ce4fce63e83c8c27c855889f508831239eaa67527d2b19b1bf411353a8632829f642d1909f469435745c585394688d20b1950a9e46234fb14e5894246c145794f195984c89946afd053ed8212585afc2de270508324cbf9da462869614733a844f91354d32bfabc6452e6afb8a819e3a0cf3983a7ca112b2e446be53ebf24a9589f5cc144ac2353e53c8eaa2af2347853a356629c9593d9199caf50c65fabb)))
(br 131
(br 141
(k 8 12 0xc323eab20a2463222430dfa852448d3388b9668d519bc3f5662362e45c8c9fa6f0fd464f9235671f559530ab488a7468918c9357e9bc9a947416564148097548c66a71f61a5c4b87dc747dce454d2e22c59a5ebf4512efd12e91378ab073958851d48d24566978fadc50858c64fd42cde3ec092758c9fa976189923a9515585939a98a9d568e7713328e167ec5d5612aab2a661a5d6eaf07d579132ccce19d17508519874716651c5ca126611a8599d221153ea64b915785be546ab96885a4e792341227ea3662b90aac9d561761ad2e33a444ca8d1b3912d4d6160f3314d5fa19c5f46be6464cd2d828a3cb54d07598a6755046a8e72234a12ac9799d4c12e85235461725f30d1348cd6329f)
(br 147
(k 9 13 0x2dc50afc5b88b61abc416f2526aa2bc619e68599c7ea2c7f50a7c2fd2f9da467991f12ea72fc99abd8615e832264cd8679aa697116bf5bca4799863cd0548c588c182d4c60963374f82c6768586391a1c416a69f129509397db0d5e14a95a1c528874a55e51b0ca9a8a51a7d7e8105fa34b12667dcbd0b1624e5299a9394a6cf23438bd79899a3e9725259d0e31abc459452488399946bf6185a49228cbb46c8c244a3a9c642ec9251afd3e9d12b25caf12f4ba8d0e095cb506990fb4c97e8b106af13354ca6419e6975b8404fa98c8d19133459235d87d51afc5d9533f9458094528b013ea3e48ca6c2ca2bcd2b0ce25cff5398c153eb91538f86b47c3a8ee274fa54cd7334f8bf0fa48e8a19c8ca7440b06a69f5184fc2d2b27685a8c4d5494fa57132564fccc80a3a18eaa2aa1b66250a0e6e1829f82d4c9582ba65390651f4a19bd253ef33f863186859dc554a14663a0b258d55199cd4c8592324739466ae525198aa7d5eab)
(k 9 15 0x5ca7cc30af27cc39ba85052fcfb2a64b53b519474753923b3b4ae9699aac10e4fa745793e5fae4a787f579314e546aba5905156fb4e52999cd45c9562ad7e2fd462fc5fae57622e999177dce55f0b16654ce65589f13e7f5c82e5f7635797613eb9137a4932948972629f5cc1422d72fb1324fafc3f95eab99adc318af598b730d2f4593e18697122a32bc85a5e94aec9f9a89f1565b93e27cc399a5c5f93ea30b7b193927eae5189f99abea7190f6438912e56e2048fae53e0f935a335f0f260c7d5617eab1052fd7255a7d46142c30c3202c18faac1fd56b7186508469fd56bf16e5597217a5fcdcab2e4f224682ae5376085cd44c15184c572acc14fe21d0517f3720ab945a7e662469f2fc4144a8fb231338286728a7d91a344cc91cc4fabf4fae5763ec7ca72829f68116e414652668ca853f37119267054fae423e754a9234f83aa54a11024a8b93e9429f99aad5efd)))
(k 8 12 0x5590f1942c254975590143bf42c5fb1714a217375150e23a4193c8ea1677217175588e83a93a97306724f1824e541529dd872712e2ee5e10149a5caf1fa24e2abb8b89330c80aac4563a2657680d144390112e60a2abb4987f19d56b993afc8f8245671f3f572264ab25c8b99917579175d84e52a52abc8aa2e8f041a955e24d2eab2628a91620d155791320c934bae64e1868f186af126318a382d9d5229759c7c54d1625d8622cc60be974985e9229759cbc25d66085a7a5cbb49c5e36b7099cddfa172fd4b57625a9712d4bc7d6e0e64ec5c9bbf44de621dc8faad8230480ca488a749b91f183175cbf52f3309d172fd8baed7e2ac4e956404f55ca5c2e53e16c832e53252899295f62655612b88a2e8f47c06b229e5729f4bade4ef3)))))
(br 96
(br 129
(br 95
(k 8 12 0x14f2b1730111a4daec4d8b90b980bd5de11abb93c8c49e0218e3a10e8d11e409729b5dc5c3a94920a48487469de93cc576ff1fe7a9de21536f314e24e7faed0e23a54deb1749e5a3d4b9828b91eaf39bc2c578a7959212bc5b80853a6cef1724d9292e5de4cd0193a1e46157948c71d266a8a4f018b8a70c64da431d7f88b94e6f15c7fa4e33a028785834bbc21e6653a6c25d313fe521ad335ca342e50f0b79a9479a3a1fe4c62e83c762a3cdea49d0b15e53a243995e4790ea10da2d95e993a885a3aff23a23a8992a6c20d32f54e8a0ae47fca4f912ba0838c7e3b270ae29e3a1b5f29b0aeef1363390245d1e2b31749d0619d013cd0f0b528369fab922f1d2523abfc1d63f2728c57d2b528f2474ff7c86b47c8388793a6f3324afd5c99d1aab)
(k 9 14 0x1bd1f0a361cbc4bd134891330cf551d7c186a38f8f397c9c23b1f5594f47d86fd1fa93885a94c35093723d0723a2628ed06164f5fa4a5393f52114a48a434193c7d5615713176f513649d4a565273f5871f82a9c3d51d8b8639391d41616414fb18c82c2d4a414245f64152e4dc6350c9c284978f8972864efd6189b90f0b2268ebf48e91d7e892d652d41617172268ec1c7e946828808ea6550452955504ea918fc9d56af086d55251727ca950e24e7ea9caaa4a8a9fa8708744e5229453da61a5464a7e8fd8a8af29e43375087ea9c7c9367e87ec7d1a871ea8a9472bca7a0c4c0ee47e4f4127249e830b2350e0ce7749d4f21558a52643a95a5da1c5d96c0a77997769989b42654e4395615e33a9cbb4d8672b4bb46c8408719d562254e6d98972fd82bfc7f8f551882a34439e6975c87a9ed0b20aff579050a143c9c82bd44388782bfd7a2e448a022448728c358af21918871726b79a5c25e420f393ca4ff43a8490a5e51bec25d373fd3221c79c9cff948439e6975cc154a23ca313a569555ca1c5194a2e55b0514a5193757bec519378284868f2920b37578a4a7490ad33720a416b25564f2943a85861e50528c1d64e51e0e1d5212babc35891a4ea34868e7713129e1f475a0bd646938ae4c63e97202484f57984c52f2349cd6484484b2a11864151598a4ea314a22a913f4eaafa38754950505064a6d488fd3a8a5415e7311415c91aff1fa908f3969298289128d21a0c9e3e12d486cf4320a2032191d3c2e5315191f4852d57d1c48ad33785a1d56ef))
(br 126
(k 9 17 0x123089acc144f8439729f4bc5c4b97627c8d2ed72bf159485499389746cbb49d720ea9f13e9745c8f89128475618a091fa49d53f2757893aacaf22e2ac9f93ae57efb08db0e0a49d5622e5ca2682a4c3c9f2505593e52215aa311b055caac26b4916731256a7d04f9898f9235728711b48d1f51a2682b0d2e0aba0a02acc9c93a8c1952e1954228c97296f955c4c9184ea5c5092f3714b4b93352d46ab89a1c0ab3ca8e4e25b1328d054bb0c13532a1c26a98a4a87a5a364611f93a968d558a37d9592049388b17d2e5da360ab94f90526e7d959829d47d8ad82b0c21e4e4b9418a880927aca24eaab57851aac27d425da1caf05127d3a06793aac195054b9769f46ae57f0720a2ed3e46d56107a0aac4f94107f2293e7955d664e246971f650c9c1f6919e64ead08da46893e4ea3e67613e20aa09d68e80a264eab57810e9746c8cfb2228ba2a25d272ed1abf099cc51b0508724679a5e960979da34f98d8912b440a7c438f34b8fe8d93aad723e4b947c91abc82ccc91c1c2b60a08d82d15f61f6a5d254211e3b90ea32bc469227f558fb0feab5cc9d86ef0f95d891c551b2ec24cf39391591c8441d3e1766912661c9d4e13f315054943d2d424844ad49a087f21e620fe8990c9c89abd56142751413aaac5ca7c3aabc275262268b9e69f12598ae444e6a92be51abb5f8ad15b3113e12679a9c989e6ab2629f9395e8915a5dae60aff)
(br 141
(k 9 16 0xb93d425c8eaed228d0bb4894b51c9c28cab0fec393abc122971fd562ad5e48c91ae431abd3e4954512724ec34f95f3515142d352ed274f91722e4f987354bcb4fb0de498ad45c48abd5614b5f4d4af247274fd2d4630c6193ea113109135a5d3e57d253d515097af92d4fcd4fe49ca393f3557aae2629451b0c5c8aba083fae51a405869710155986af0a99e4429a6b2564519a586528bb11a972668b14aa311a3a9fd724b6029f82c1c22e9f46a5e9087729d1314e3bc85561278aa7d2f44d217d893cac49aec8ba4f0112f8094a55986af12618c939787f1326311693349012b586a720e5793249c2e4ff07a089aa66429f82bfc45d0742c57bfd4245cff7d8a320e7a8a5146f580c8d2e28449cc6fb09ea5cd649c970d63ee7aaf3c91725e43230a53d52e22b2745df6a34f83f95a809dc24646971278091785cf44dd17398a53d52f21080be57241d5e42c9f0fef97a90124a9f93a8d56ef)
(k 9 15 0xa30b95d94b51c9d3f170c307f28e9290a7e4eaf08ba4c8eaac266755ca7e4ebf25e2e626227375084fd2d5628df68282ed729323aab27d7e17e82d5c8995e13eab5189327c98c14ab0932ac9f51afd734b25a4a60a1564fae57f339a8af2fc435534b8b98297f2f23e3f882a5e5e21c2653a5ccbd7e930c69584163e97226829fc22a3aaf07f95a3abfa9aac9786357b0c44ed62e50d9788986751aac5cafc5cc16a69f9383f87357cdc27d46ab13efb15628c1fd3f415cc144981fe62a0ae45d93f499989f51afe17071053ecfe859211567da444f8b9829567d9fe962868594aad30c4861723226909135caac4dafc4f95b05ab8a72f49f21c5ca0f051722e5260fa9b42d32bf3ed7648c4853e0fe2447fa5a429f3cbec9094b087a592982d14911f72131849cdc49becfea110e3f84f9fe0a18763292ad4749f90aac458ab24e3a5d8bb4f94923a5dca42ecc699a284caec9f90afe4eff131a985c956f5918c3186872fc4168a488c39097eab10e1fe82d0ca4852d2643234f85cc15868b2a64849191a5c1427dbfc82ae53e50c82d4d5613efb20aab619fe4e1729f1f2949277db0c48aac48e8a87106bf28aa0891d1cad94c1455927829fe8589bd8c2b9fe55c9e4630c15e6f630ab4fc9df7215791720b0b1f6ff20abd1f620ab9a1a7d762945c9ea7b0973e54a579ea4164e246f942d052fd728724e7a905478bf4e891a1cfb0ea98c14554ea1d6621d682bf5ca7ca5843ab49f15ab982b0e661eabd0dea524682a1c5293a24e49e2efb415729f20e91a0a7db0c28296c2eae45d07a587da44ad2925c9329f93aad46ef))))
(br 126
(br 87
(br 127
(k 9 15 0x2876349c919672113b50d2a42ac489a422c5638a9212c60641d494864e4f5134849a9355156228b5789a7af99189d89191c848a97713176348429ecf92cd233d8ca84b1a868985cc54f9819153e4818f98dbbc8dc1c81c4e822ce81a42892e4227153e92af912547d2149c47ccf6340d2a19c9f2749558ce6463e51544c89a7493a0e7c858ae62a958caac41d3e4855a2269f4851220c42a7cbb11f8aa0e950289e62aada48bb2c449d0641d3e41d235da5461ab6320f3150bb4ac657305081a4e7550844c752a42d1d4e875106952329d6189d25483a065051993a0c9391991aed62bf2068a9158c8bf22b43042c951941d7e90a2723a0925464a29255d86f48e2b1324a54cb18cc144e9232cebf219d91920a90d742b4b14168618c8b54d7e59d212ce90da44eae553b1c541731f8aa4a454b390c0e6e4545c82ac8d4322ea1c0ecf251f43e91e8522a47cb392c8672136509392ed227524622489be443a2eb3ab9191671f0ae43c8ec68da167a10b3d485052428f8bf20b53484918cc542167a4f521143058cc8c5057e82c1e4ec9)
(br 119
(k 9 14 0x13981a742757e3e543170bf8088aa75068709e4292e829058195348c8dbe62e4cca08f6838837c8f94bcec4891e2c458c9d3a5c9034168b2343b24939174162a10e3ac1ca2973050b6215159b915418b9242594bc5e660858bb24978d9271ec9720a49e2f157d899a5c8a92f1d10a214979ea0b4513a455724e66646cb99e89d908652e60b2791a7c50a0e4b907419f61ce3612a97284a2c1445d2e46d1fa69177ca0ec922afb12a649f612b1982ae66621c64ac48fc151d81adc414c93ee3e464fb93882843a757f3383864cf45894264a0a8f27290a0e5150e1d49ca42a2a1e4e9d91b0c83a86454399f23ee2b1f07d8a94507d448db1543c8ec61124e9073e52a730f98ec544849591a5e360b18d94d8f9413253991d1416290d1e471d8184a95c9714248967123594e84089e92b39504fa465393ac8c87772a68d9157d93d27a5720290d6e473512d2b92e485198ac7c416824e89f20d2a13e792e5198aac64eab)
(br 131
(k 9 14 0x28c42a845d8812e506950bf8b88ca0c8b913a3afd0e9d10244d3a27497415721d5050ea6f859372e4829471b041ac53a4898e2e092a124448e2645c9bced629d1232c53ab943b2424ea189927829131133ad4c89a467da0b45408793ec82905a9a327ca843e90ac922648d4754e0a978d83cbec4662697127a6a2ec94e889a46972f2c910e8bbec8a9335da33055ca7c54e2682913414819034a8a2a3aa189a0b373285160aa1398fb414162837da5572b720a58905509233eca69133ad4d024b5233ec26a754aa5e362fcfb28e4f8c74d1034b9035f9f659d0391a1d3ac312e454a4c9d3e19c8328a8a96793a7d620795264e9f3254222b1348827cf248a84ea11d9a9dc8ed4c556b2a2a3b172269714628a7d58ce499a729da3a5051932627150c93b90ba4ace5dea64dd575255359ca9c7d3f27044d06b240496d1d1da49274748aa4b416491f24a8fd6492ac673034e9031350d71540e8f132aa3a92e8acec488a4ab333043a4c2d1f4fc9c8f83acce7623f6793ce48c939859399bc752aab)
(k 9 14 0xc915621c755350530cab157014b8c32ee58aae472711d50a0a5f8a15891d558919674549d1d085a2be59248c92b26022ac972ccf989c5ca49f23e66e3e51d1f32d0eac34b89ebe5392c6462b60a30d7e4044a89596ce48e92290a73150b1476732323af955885987052724860b4d1394de4af92429ca0a9bc544b6029cc8d931f03db244a881a248f254aeab1399189cc8d138a90559a7c48cc3b3923267154f89f30d6681a1c8eaa654e064e58654d3e970b94553e81ade3e28248ab69daac41a2681adc5590e5b8b72b6ab3b8a320d3f0b2062ae7661a5c514912426928b412c50e485391d51b515861dc58c0d561563ac0455d052120a274ea5f226b3a4282a5d3f231725b848d05561633b2dd1646c9d11264aac55c84a0c65494fc564e089489bc8712a49d0e25512324439032bce62ab116227285a3a65245124b927139485131d8aaac918a32ce36216b7a24974564e9f15381ade2efb))))
(br 93
(k 9 14 0x917dc6c4388aa7d0342d72bf0f33ee8a8d972478a11195ca5c48a3a4b49d2357244d1d127b389d2569eb94bbed3e0870fa9789a742184aac4da2548d4b87da5e5a1f7151e67da5d3ab95fc5c27d921925fa750e2dc649fc23489b253a28d138da7d2224c52d5943a0a4a843cb498c149d0fb91a552e10e829f592254874151a9f0498f643ac49f1264f90efb4a89f0b1c153f313e83ea7c931f63ea62874eafd73070977d9f2254a313e9d46e32649153e42de562dc978dcc5363242fe624bbcc25e4e25e7641cf913a978ba4c49d073190711af909d5f9464cd2a978b84bc9d177992b45d0720f2782a7d72ef1074394e4f8276628727d7227c58ac64591341d3127cce877c883a7d4212a4388758d544f6468f05b22679a1d2b3114e43acc58895ac48ba74b3438b15ba0c5894e2c56e19c8dadd361846d24e8394e8b0ea246f34a99cd229c49add22a18c925207171431314b839672b1622dd422c4aa27c46a9c8f14e48ccea13494741c4690727087468df5754663191315893e20e9f46ae60a11ef910f2306b20e7d899662351d2730791a7c9c8554686b2cd22a70fe4791a4292724317488fa44d2729d1612590a27412473d33a84919130fb234f91353889c542463292a27232568992591c1d0e9d648a7098c64348c2f94fa5420b2b4c43e8f6952353eb91f24952349d9224c9194e93b2516a120a4686111a8299c6d4a842d0592254850611552a42cc632262870a8cc50e957cac4474550ab318c87993e4990b4391b315c84964683d0443a0f2b64a757eff)
(k 9 13 0x119247011862550517b3518685a77155cbec46d2e25d159394e2ac4bb0c8720a4158627646a781c7c899724f83265a3249f3c93ab95f849d3b130b38e91b93a44456729a8b396a068d84bd9c42cf2524fa4e97e4eb912d13f275cafdf7171565397e414bf2969392e449f2ab4f83cab47313eab19224eab3253e9d4389321cbd23eab23649d7a06499ea72755a7d222366f0c981c7c232245f264c6cde0913265b0346e3e9715945497558fb48c5e89d5592f539384b9e48fc64c93e6369f15627d1910ac94eafd861f4b33ec4c6366f0fb4987dd7d56859fc8e865809194155a275921f32d3251948c7c988f94d5314b88aaaca2c8c48e8afb2465965a82a5e661265f44ca3cc54f06713d0e0f2670fa3ca5cbf1fa588fd7d232930b2620cf058fd4e4e9f09329693a7d3a47493a7d2a10599a4e9f3eafd730704ec8d175e95612e5fa4c9f25a4ea365048d27cb13c912ab9387da371727cbf2c4ab8e91714b4ba2ebd0ad2470558a1c4b51b4b97e25df69313391a0e4ce2a93843a4e6528e8b88aa46659397df641c91a2e83a2b3322a5ec9d7e0d696c8c91c9c48d173c88796ccc7cc6d2e9f058c8cf245d07122f94765a12b1d8184c6be8ba0ef98d8ad2443c90796a7c293152f53e1f55a27d225f93aad721f2873ec8a9f31f17a558ab3b8ab06d8a8c2b92325ca750f230a49e4b98a85c99c48a1cdb27035c9e4627c50a1c2e53ebf99c1d86ef)))
(br 129
(br 87
(br 72
(k 9 15 0xc326cef10e52932b7085949f2859210ff94a1dde42c43a4226f0794bbd86494f9032c4e53150ad4954a0cb298ac847c895296532d5ba842732f3e50e7787f3bd320a5358ff271378aa72ef6182e90e83075979ec3e65e4be0e7f11e0f2b93dc7c8a886cbe0e45ca2cbdf2bb5bbec4a447cefa1a0f418a85bc5501484a0ae43be465460e41cff23aef8aca6c225a8091749cb790a248ba0e938ff41cb1c9e8241cb73d987293e69a1f345253151f249cd641d3a52cb47aa2a52c85324848aca493a0e9490720e5166e93a3eb74483ac55075cd049ba822de8a96be64a514908ef51c543bd2735bd4aa8f948c2467b5cd2cf21ec8ac2d0e7509399c85a1e4619d1721e2a49ca3bbe0e9d10e358878f92123ea324e2467c9563e87858a3a162263e875ba948f91f5b94345c7cc7e1616e43c54970d7077789286bb3ddca6a0f1f93a5672ab20e8e92341e4a264a192f4c81956e93c4d1fa6ca50d16e2dcf6919667cc968a2142cd024ec942cc6b408812acfaf59689920e8b9ff251fe5bc4ca190b116b7328b7265732f1362165d21725a0a7444d1f4dd437fa162a0de31914f91fe91a3e7b23e77b0c5b9de1f3250c38fa4f0daca1c8690b359272dd0f2f12591a2a8392742a8e72434919942474532859c7dfe85167251867f9174ec5642c9)
(br 78
(k 9 13 0x3fd0b12177a172325e3dbec3bd768e890c8d1585afc20d0e778ef4b82c932633bc21e92405330b5fa9448d0e8b91726449e4621e0ebb1178384ca9b2191c057e52542b10438fe659393928a797790b11da4a4248652ef5092e4a420f33779114964f015fb0c1ae8a3f92745e66859273d49492390bbc4b5df072228a889d165275a388a9411df4783ca4939de4d8fe45c77c8e428922a8394554521919273bd5196a663a535071defb243231259381258729265de42d07242ef3dcb4839455464f4180848ddf4513623eef42d0e1d52a24b2341d15589b42c62a2c60e7f2167791f3ee9a3be47211de23f4d48e4e141bbc9cef83a8e72ab10d9ca5a30e424864a1563da6d27252928c31ee42efa289cc9d1d23b2524ea31f72121a9290d9393917f29485df45918558a32533361c9c30e72ef8382e50f2f3fc9ba0f5111f559fe8ba6c9bc2e2ac9)
(k 9 15 0x7b64ae4929ea49e463d5f2838f6b10ca3d8965d85742c7b64a644cd56107a09f285aad06236b75da542c499a88b10b7a28f6995d8f94a4b12465ba163da660249c9290739d6418c872654123e779ecfa2dd2f48c7cc5e4b4507b4cbd59226cef2dc919863f9de14b27514f55bbeca289924ea39292f42deac99ca1432616324991564d9de10b27132f55ba5c16efb9c9172ae0242cef10650adc5fbfd0aa5b489709911f32b268a4bab44ba544c992132bb132c9828832ed2a4054a6d22e1f6b74364e20a284a5265f60f74347d92b7a28ad24e77b2586294992fc8989b8fb25fe85a682ed3264bfc7a92aab42c28486a644e54a5921ab13687f843994ff9c9548698d0b27145589324a95a4e4c946c272834a94a4c9924dd42ab192ff36843994809456495c64bfd0aef91c84648c9439475584cc1418485509494e532c9142ab7f8c326e4dd2da3c1c6497f2f14755992132a13266effa886f09b95dfe15d1d8ba848ba3abf25e415fe8bac47f9170f690bfd5a45cff42b2451e3e0fe2c495a399dfe4cc4e51d3ec847a9b62eab4d89292597a42ff1eb1712f0c9979fdfe2fcc97acde161f71747c20cad3c8ad23e8564cbc3ecc9308ab3c8c958a0a2ed473262647e3b330794c8752b4319e45468a855091d0b989c14fb4a9fc1855a55a0a23b177d847cfba2a159321041cdd42226a09d47fa0c8fc7556829f6264a1649b56e1b521264284ceb105922547272b1a29728710e3d66f0b0b4a43375097eff0f25f94715b3713730ca542c311d998449453c932a13ed05369053ee42b72523c8794a4949d68e254759c8a328f218eaaddf15)))
(k 9 14 0x1eb051ea4d93a1bd22c902e5e62451a97978649f6873ccff0720a7da2e838899eaf949c8da8a44cb12865b07af8f51224bc9d1e4544c8654b91f2d25a8691e8710598879414c98a9314348f4ba6c46c8f4352e23c1e68a5097c3c879a292a977d8fb2627dc6c45a370d64a465eb71174d89b4a89b5088522e21e4f2109b97a2e85c55323d44ca1c36a2a8ba6d621624c842c9b9789b8b9b50f155c858bd458ae49497264a6c26e2e93c2c5c9174dbcc137453d6468a95126d0b98842e626d13146a5e2e1eb518393141c4bc5c46c8d0b14548e0eb193a1d3abf107455721054b68f314561617f3141c8e91d9785793a5de62c68f12f1b0c922a90c16629b0b164a0af55bbbc4350e3e843a26994e5228a81e53287132a72de4219ca722a9c89990a1d3a0b18aa3ca72dd420919e532a71324d9312cd1a872dc5b9df158282428d4c9362472721a98a353a870799089b243234e859a468d2472748a9c436420be3d90691989397c841d4e2ab7648a108726e46b108b3688b116851e646991365089b21d624bd331528a90843a64c93686d09936d143d53321918b1264878aa757eff))
(br 127
(k 9 15 0x55c915ba2f532e45b8288fa49cbd324f9632705bd8e768d893a5a260df3b46d132274b1a89f2bc5e99c5ea9c4be96b745ea61627320c9393853c2c8ba6d190918cc9e46a1093c84919275728e4c6ae4c64e852622c4992864e6d8c91b0939727949d2c5c894d9e4e838384c93e5ba848ca626d23221c5bd5e627989c148393641d578c8af41ca78591354d6e9391324221eaf1942c89aa6b724248632a4a63272888dd4c1ec42cc697132168ca4f233395352c93c8e2ec928a48e42a583c93a9344c8cc8eae24c85b243bd1942ac448cfa131ab9171311718d5eabc8d0a2332336a64464ef499193bec6899199189f21e169db489299c4e84da559215e634ca9d171263e519588952749b649174cd5ea613b5713626d1721648d36875891348d326d5c831d8c4c93f530992e5161f4b921cf2125214e8a12c49936a4c4fa1a2e6332393afc53539918b726b17a5907245193bc4d68e7f15353e2654d26b78d84fa74a39e44fc6c439062dc872fc9f31d8c27c4fd6d67a6c8e4efb)
(k 9 14 0x10d216b94390d2e53e2169f5789f21c4c8c958bd44791b4fa5e912bd6f2708f5b9273d49b0ea4e8f2b94f8215621632742d3af526c2c4f21626d4eae57e42c23d06b757c5c1667f0793fa4d174b846cb17d8b164bd5132456e21ab710d2750e49d0d48a5c2ce5a8c992b99783c992f51927da443ecc97a8fb25d4b44d231b0f50f2917d9929d216a58912173349c518be797d818cf29d6489d2550525a82a332f45d2eb94f882a332f45d0b10645df650ac418cb343a168bb2448a263ec9799a7c45e668d8e686add5e1928cac499133291327ac34498c627c43cbe4e8c89312641a1e169d09327c4fc2cfa4c44fbed2a2768ba16b124e85a32993689dc9c4fc644c9261b50f0b4eae57f071f227cb783a1622ef54b93149e321ea24e169d28e41e5e1f4798b8931273385ae57e0f28f4a52724eaf20e97a2e8589f2666224e4eb982885d1c57adc5c95f1749df6ef))))))))
(br 119
(br 93
(br 96
(br 85
(k 9 15 0x24288cac15e99908b93ce23270f37f8f9579055cc5c2e65a263051732dab8f3938b9a585093240abc9125ab94fc4c61a425f888ae4c3829312fd214144c4abd052d7aa8e1615f172d62f4afa1947277d9491f2bd242af153a08bd82c9c4b92251a4e49d315c8593e92982d5c11c839fcb73e89108eb9242949f55e2447d5e9417ad2c28c94d5cfb2d89c545c943578977a8af2f45ccb4f54887da16af3d67a3ec45e86af3d64211588ae4859f2f551892a2aa1314b917a509353b9f45c942629154d4faaf24e2bd8a2be2afb15e4887712e3bd7c2666a2c94f55de6571524c8b279adcfa5ccb6271b28651943798f350852e724fa168297e51643435785fa0b3b49c3ba8c49e22f35c892a56830912ea72938a99e55e1327d244c61f54f49caf41d0ca9a9e85a8c1f45f908a79f65a1f56b0ef4393bcdea5244b5e729484f9242246827cbd43d4b99a8912e496bd6823d6421f515316525d1213e5425c8774855e28259236a1cd490bcdea9f898a123c50e4227e26572270713a488f547894a444191e7950a9d870f0b22fdfe29296a429caa44ee1e858f6990b2c861e54d0b96a827d7a92712d505eb3d147505eb212424568294c4c94c15220456425d3e91ea910f0f721ac9ea3ea8485a424550b1ecfa992829c91394a42915781ad22a7226469dc1e4a39ca3d8646c753d4282978997f150ea46c157303)
(br 125
(k 8 13 0x5c99b2d0b94b98c19a89c54ae2bdef0b0ce2b8cd2e52ef30af267498abfc519054d8a366a1626c8da5de60634bc55febd12f18aa396851d1451a5f1b5e91b17b45798bd23646dee854d842a045665a918988bd140ca738bc6d5e48498a4e49d4799c55fe19493a72af0f34151a3dceb115ca7c454858d91e4cc83578a99e697242a10f742a2a9b1e62669a40d225799498a521aea6979e71b8987c91aa326c3e9369910681a3d9a2272913357943210a10c6851f667157fadc19a94c3c89850b3494a8ccf15a3842c550f3fc8aa1e8f5b9134bd2125e8787789ca5ee0f3a2c4ca2a530f0ff90c14a69497f9551434d94c564ec3)
(br 130
(k 8 13 0x2669f2dcc312b909e4a9262858cd4f84fcc532811ea3d85ebd61640c54a67455b8cd22a93a1f4524e5659a7ad4c7ac2c98959669eb334f90f2061be4e1e61f5961a3c11b134955280811b137e91340e2a99988a72dc9f0a15b93e46aa44c6664c5e62634d81a6642ff0f7668cd79915485032f5fe2345799a7f96c7fc856e1942da4232a844ae42733dd87291e68590b378f61ec6f3a889903414c493879c9dea44cf3889d53e1d58614387cb43ce1f1140d1ab9)
(k 9 16 0x27cb7042d7ac35190366a3c61a743360e898cd30c5bc4e072907f23e2e28d2f26d133357a4849b242af3d479c4cacb353e18b2112590abc42936488fb13242f55bc6c899135e85c98cbd8b8a122666af5e63348a98a7ac4c66a266510a7a90344d8a2bcf5334cb1b15e7a99a8f5b862c6c79c4c4863689abcf51013e636cd22a33636898329eacd8bae53e971061f2f55187cb344ba36f53184b4ae7b93a3dca38dbd48db34b98591148425deb1b0a18989b2859b291eab97983e5eaa30832859a2747ba3deb0b0f58dbcd7a0ee4d9e44c91a4b936cd24a7ca431318a4852d3e92d48542f50c528a62a2a7d89816eaa8a9f441b159b291ee4cd0366a3d6e3cc1e5218dabca3aa614335485e71318a50cf21e721508a34793af518a4793a121508f359079bd4f33908f96be636cd2665188a9d62624f1179ae53e27ca7223431f47b94f53111106a153a74859ea2f5464e4142574ae8a27c3cce6a6bd66a3c478ea79ae413a83668af3dcb73e84eb351e22a92c4c3d8decd2265199b4f3dd432961c3c1be2e335314b616798f310b3ebd4859e6cd4e9170f64d83dc3d9af39483f5154b4c71722a0fb1596c2c87bcd721e72126a92bf489c55031fa819038ad55fe0f798a145552d4ebd4284858b87ccb50225af94eb344966644dfa263130f59894950cce2a2264d5e6a150642ff1277a824f438aa1e751fa87a3622226fd43cf513b1596ae53ebf))))
(br 138
(br 125
(k 8 13 0x444fd0bf5c98689d0c66a3c5e9111137e97d3e44ccd17a94a8d8667129618ab15ec37ea37271365c95e668cd49d46444a31fe7f1628f0ae23d562872749abca221457c4449e922be72fd22224d9a8f15624ccea336c5c2bea6334af28d7a26c635889985893a62b108f669394b55f531730b4984c6a6fd44498a4f1b4f833bf49c94394ab4a361bdc47a360cefd1ef1b4f8830ce2c4cd8da4c6691b938cd2e69ea38b88994218d7a2c49cb35271b7fa5c30caf90845a5a5787d36d3626287137b8f74b496a44c31324850a48abcca4cd31414f70a69e457ce458bdea6b0b351e4b44b626911394a521a1a26af559314749887d0be9194c4c7ca72cd19a122f73365a1ee9328e234f15e4e59b178d9391265787d214cd1e69b332725ec6dfeb7)
(br 85
(k 8 15 0x12707d5895396bd407b264fa4aafc39a4f05889ea2fc8bc1526b9082a3e4e4154e2230583b0ca191e30c7f9eb4b8394b1eb435b8af21ea591e5bbd6a62dcc3131a5bd62218655d27075c92d02fc1e5ab930c9ca6245e5af551c2c3d6a62bcf5a18b92bc48bd52a2bcb915f195892d1f3271073e526b925224f437cbd5471b242236972dd4612ea320e243435ba8e4b28e5f7a91b7f89716307242b75788f29d07618b123695a5c5fa9c519415892b5fc1d73031035392729c912bcad28e4a25a3ea629729e3626aaf13a8d95f27172a70fa977e84a9294e929549293fd0b51d3256da5270473e8fe244794b83caf53ea30da388ae282712b4fe25af52bcf6b9838af0a124885aa66d4c896d3cf2254948a396a642ea2d527d054d05314a4ba4fca0c6c8ea172d519414a5311528ca532da9a456f13)
(br 95
(k 8 12 0x41c408f2a31ea7fa227e99a33546a11294660e3d4cd51a741f5fa2168ba7497a227951ae47f87fb34fd1ea7fa154210aff334444f2f54e89d2261ee66ff5485193a505eb073f4a98ce3da17115ca7c1ea57c1c8cbf53a2bd3340c52e2699c1dfe1263dc1c40c933ebf572b1055262794d95e285033e525668aac2c49b3449abc17dea6689357d4d3a45c4d8a14b50366cbe522229f0f74cd27172220fa9d4984ea5e072f20624e0e88c2d7225e98907a5c4c989424995e253077a87b4944fc1e933326697c0dfe99)
(br 130
(k 8 12 0x131103889fa09f8ca464e42c930af7ea7e263f49793e27e9299668a4cac282fd53633271264cd3e85cc51f532222bccd19a57c5c5091ec30a1b0d5a889e6921867354d148992741c973dd264cd434c44cb35135b8ad4445495a6f242a161ca424c8ca934d838c35689327cc388899132568f77ea4cde44d170fa56a4c3f66625b2f89a7d2eb9252aaa622964192e5cbf425c83b497307a484cd3133bf427cc326694abc93b49730726294a5e4ce9ab7899330b92dc9799bf451e5298cbe06ff)
(k 9 15 0x23a7a89966a3c88932445522270b3dcb7a491d16ef57cd4c8b9174f97a474f55b9325485ea451d3d5f31b2268b8f533513499076191d44c244a5a8e361b49189bd56f292261eecd5e83d4cd31a662e3348d972a31732f4989ca235312f89ae48889128e7244ccd2853213a99132cd5c9f31b4f84c8f248c4c4899a65113b4a66518851c451aa69948c6c2563a7a99a8f5ba5c5b98620ec3146b789a164bcfd19b0b1faf7226b7a993f16e7ed4d271315ba7f137f89796f130ce5b89d8981f4cd33a7e4efd19a27626f70913364b0b2260af6196f13839137bca43352744c66a4e245ef534f8a6c4d6e132cd85c6c83883b0c8397839926918d84fc1c3d932a7296b789bfd423f4969625e9722c43eaf62644ccd2e53e3f48da2691252cd0794e8fab949cbc94824ea651c6d9a5054d0da24899669227bca626b715e1f57a2c43e942cd498a14c45b93255d7a7d29e9f92925e94a8531aba4e26ff4bc6415e9528cf7334f5a98f55e85798d620f7479623dd32f5334b98591707ecce2f450505ea8f2864a1f4a17e8a11ee959e623534f943444569073e95fa19e47b8f7428f729cf651a8450d9a8f08f3c925898a12b4a30f21fabd66a3e4e2b4a323d4e3f5ef53047d7e0e56a22b911383a22266958a789c1d432961895bdccd1521f52b3c921508f70f2cd47d1440c4bc4cfa3351e242c34751350ca56f0f)))))
(br 126
(br 124
(k 8 13 0x7bc5d923fc934457e2e4c30b2bfcce3dd1f2706698667a98677fd2e32111a1ae4a9b344eb0e1e254f726c4ab0c2fcca126bf25cab4aae65b2b22e1729e96317648af15e39a3c13e8faca629d09f25d2ab98c85c9862e52b2d0c32dd0650992af2920ae8f618954fa761f3315e30c937ba8a8788b3dc62abd92093469314aafcc95c8a11428b1258cabdfe14b9a83dd2e4ac906f1ec99b0c9f3594298c644d5870f4e848a749aa4eaf55c4c23d314aa4a334ff4eeaa2bc5b9fe27cb748d2c4d8a325af7489bd421469f15325662f709f4a93324c579fe9faac652e25b1726696ade1e15e42ac457972f710aa1935277255098b13648a344c2f4a71dcaf4a9cd571b)
(br 131
(k 8 14 0x9dc148eb24509522bd13828b711e27ca723d1a50b0e1e5fd14464b0b252227d5e226c9464af97b0f61a749d93b8785bd0519508994652e4ec9dbdc12e939dc4d931b21e2329327d174b81f53ab16484aa7d1713a8ba4d7e45c4692d3ec4c9dc6425a9f89cc60ab92624cc41c944b91a50c4e9212ea5c4c98a831b8c889d0539648216c74924cab9354c6971312550a62a0ccd7eff0ff25ab930e564ed2b4b42be7725262a094750eb29c94351d465f94158c76064648c9c49aa628ca744ee4a93a6aaf232122c912a3eaa43f8eeb92e9272be8bd5c8bd2d3f2d899414ed4352c5c95eb1172a30a9a095f4fc4e36ab)
(br 75
(k 9 14 0x13b156335e727232ff2223fd278cd3425ab90935ca745563264851a448cb3498aaab949c6e5e1365ca74a9a266728c5192d49c6e2e5352129a98a42992ab1912631626c95b898a429d048b1642c92262aa938dc65ff4f156464c98d9193253a13264c84899e68dc6489a36697f89ea431b22e90ccc248ff90c4d5e44d2146c958a1166371966888c149d2268da5a8c99496a557222e93a5eb91275c9197fbcc465ff1b12a5064e2bd499a8b922c8ca751b978852542ad9254d327d0c24693a4aae65b13b484464ef31272b09d8c9ff332be2e6ae132ab12ab9968992e53b1312d4c8cd256324452d5cc6e629f1196688ca22f340d727f9214648c881bfcf364a6c79a061e67724d035889f4aae53a2ac79a6c5192ab99683fe4f031fea6ccd5f390b997857d4e2e26c8ba32cd126b9958cd2e45ccc45ca8c1f4b964a32334b97da62938d8992f48c8b996d353125a98abeb72365bcec14d3a5cc5e26f7)
(k 9 16 0x15e2a5fe5caacbf1865c9fec919a5c8677fc1495c447fa760ceff95c647f8ff378ff648ff55c6c2ac628f73eb2682324ab192c309d649567d2e65a204b907d285fe559728b2bc5ccb60a0de3dd06559ac55cce3b96e7b9f4578ff348fa66a8633131562acfe3ccc32ad1e28493bec47aac4e956bf2b88db349b2e54711b669365cbcc5fbfc82b0cce2e49d172b12364ea4c5cb0c5caacee20a5fbccc31225c986ab539053ec7fa0689aac7d9576311355cb446542464997d9571b5b8fb41495a26284fb8dadcc37b899296aa88d9ff555089d3fcf741c645c9fe378b9969ef051fe89a064e90344e5a2e636ab1337fa5a7bafcf613258bccab1164653a8d84cd4cf396a7c13e79c9df644c465225cc9d5609942a757e5703fcb69f508c31422e64e9f7d8ff2c45c9114ea7d7e67099a269f2acb996879becab8d8932c4266b95fa7cab4e9dc20a8f2ae5a4641d4854cbecab8dadc46542445f64ad135f92b82bdcbf31))))
(br 102
(k 9 17 0x29c499868f1053ed0b1f667498fb4152961a8c7da1e4be0a46e16414fb7fa6437a1e485f65f8fb5891d4852950bcc7ba06419294860a252771cc94a0c8f87adc46e16818819ee99206f35f88f24ef32dc5bbde0a2e48f3dc33a8cf31eeb746df62161f7273dc7dc0e5e991f681a16a32167dc6c8d92149e0a5f9277dbcc4a60a13281c6df6b72fcc47b879d1cf781959266160835bbfc5b853a8616285ff1b11b89bde323fcf75f89497229d3229aff5bc4cf70e64fdff218289930c948b13bbcc4a5224a52a272f547ade1e7b10544c49bec7f919485f613f194c4f713f2182a665e3dd0f21e8f20a628af7dbfd6e2768bbd45b9470104fa54a9a5e9da16024f541555354fd4d1269115e4292650c85ff190993194645d3e1f4c523d6f0f0637f8992bc8caf56e22ea3232850c590a6526fb8d91323afb41489a0a143634fdfe4b4fb4ec84809f71b2363d5722649d908999487aa5b3d9c92d2533fa4c3de6971f6256327ba5a46461a2efb2167dc3d464649c8a9cad3350d1e94c3d6e12691262a7ccc98a8c49932428baa144fcd5554bc64264ae3782bc974c98c4e6866f8b9394b4a1a9f0b4f8af2f44a91f2d25af55bc3c5e92e24cbd7f824d472d8b939262bd1322452651cb56efb8dbe4ac9321e761516923ccc39491727c28e36b73cd2e3fc85bdc28e5a23d0a1470b2669f50851adcff4bc6e323cc41b0c7fa7c61a16f78287b3cc5721679a74818f7b487b96ae4ff2263fe4e9f5f94513b469332733b478556329ccee3694adc9aa724cd1e20a10b053cd244291e21506f94e68a10aa114e40d1e9d94b0c11e79589325091d5c92d476722849d94bce1f07)
(br 123
(k 9 16 0x445194a4888f964815e5ca5d271b186978c398c45f646d294444a5872587861c9424c82a072f4b90f83ca48291709f42c6d933112987be523451452e491216f58d885ae4c3217318c91b28ab93d4c38781734588cc45b9194465e2be2e977dce432483b0d42324b91ecf94f89f15e7b20ec34e8b751457a3cb91868985b986a1a2a1421661be47b928f925c579867b88a74b617a4ca27171ea5797a1ea8f26c3dabd330b1365647d07b4ed155e0de4bc6c54a17077aa4c10aaf83b0c0fa85256267a8853d44babc9b8d8c32bcca2a4e61064ba8aaf19242d0354bd51eb7368b75144c93eb916e8d8b783bd4505295bc4c3e56e83b0e1e13e9d26c5ba2e1e4a92744ea6616f51f6508e61e5024eb0c2a47ca752617f073e4974f87961ae5462171b0998dadc24d464790f465135b84ca3c478f542cc98dade626d22626505989ec9787aadc7aa8c712144edea998da5c4ed318585ba5498a15258dbe444d3e30c328e647adc8e1417aa7689adcc3878579ec57a4c5095ec311340e52b741894c4c46c8f5bced2f4bc1d232d256146c37d8c32267b2562dd2f818b789a5e5222685a8c42c9330d466d232879ec88a5e974e82ddf73113b89889add3b5793b45c991470f7aa5e3721)
(br 129
(k 9 15 0x2a5391fe618b751d5f2115e44d862ddea226af30c44d52f555cb47a85bcb6263fc5593ac316eaf90b2492a2244e5a12557bfe4305089b2488c145bc3e8a1fca3244c907d50e3a94c3e723d4b930c8f2bc670c351922770914a8ca20a91478af2269155ade5a29280a3a414fb888a0c95113ce9f450f57992b4f62249455c4455bce4e122931f6c31e6ab3b85d05d57aad295bcb492879c9c770eea323ab79691d649f6156770a361a9c55a52b787ce4db3f1567da363ed3a111a396efb9c83c9ff0590847946618ab79c9c2ae2279d1c1e5054789c85f4ca4556b796cc4798fb8888ebcc8992f2ddf664c6d221329dd3c57d571113a4d8994887b5ccbc46dea153a6ca6264891b3cadc23685275ea4c522f39692f0f52bbcc4b53b899ea4ed5eb72bea7c6c79a74444a7c6cf33e8b75782669f1b48aac5093126462a62b70fa98bcd920fa1f56e1f5e7494c60aff9091d48490b24122f3122b74aa5e474f52e5472d0b99784dcbd6efb13f51921474f55b92d4fde70f9ca5c0af92a5ea9a789124aa912554ac4a3c4c8e2a4792743c8f34ea8c475014453ab18784e946ab5f8af3d492ace46d469123a46cab7a8f35c98658a5ec91867aa3a5c8c31e661d6652172f311ec351892aac47b0ca2ae5630f9c84ba44b9042a5e262157e1424ba44b997a4c7a81765313488971ea3d523293285d2648eabcf547adc2c8590ee3fddca0a8e9d97dea1ed47578f52557223a478e23dd64a3a8c2f92e494f55942ed86771348aac29f598e89743cab156a313a55afdeaf32be11e522e49d648b71ec518f28f878519dc8f55b0e5b07)
(k 9 16 0x3cc94a3a7ac6c5ca3a939eb111018d9297985196289adcc33ce4a30cf31e67d9275897e3ca7623450b930e221ea7745d27799252645187d8292aa921461a26795bcb4226ab92a224a4489eaab23a7aa75e62bc2a56e8bbd6372114679a4e4d85b9e4b1579434cca3222f35c98616747a545ba8c3ccae3b94e797ace411f116188f798bd2262e546ab07d899ea5cbccee146899bcab222c353850bcc558fb1308385a26af11e94b0c445254868a4e5218dbd56e6d0fba9a668991751899abcf544d6e146fb8885b92a58ccc4b57245deaa315f9092d277215b93f138d88dc852d13e9d25a8d93a9b25a8e89dcb5278c827e37211193250a4fd332d89a4412b119cae45265a1e5490fa990faab2764225496a8c478fa9e9e672f579a5c28c7a9c4858da221468516e3d5471b0b72e4c326d2a30d0b119684ec742dd2a51a443eea645c8eade66af10a27485568a7518854a56ec311b27aa1a3d2a42c5bc6d46f59cbe423b43558a18f54756e952c6762c43d6b32b6181e57a42b0c9aae44e89d5191d3cbd5e63ccf530c5793b7a9054f913558b924af57988d27c429e44fa2caf61aa42f4e27a894adc9e3d60a3cd1b51939203790f95e9c428e724f9e6f53ca4428c7ca5313559117992b28c7ca531361a768a1727accd1b44d3b20a5f9460f538932590714b8ef5f89aac28dea0ef414a4ab89adc2dc8f82a662528589b0c9485d2a5564e853e53134882f879a2a7c8f6194123c9d14f899494e686ab7abce5b07)))))))
(br 97
(br 102
(br 125
(k 7 11 0x7919c81a3ca4a32f711eb12a412b394091eaf1014854a484a587bcc7b90f14b034788aa1e93a3d5ec108f819ee47539242ff23e87a3d5eb72068a92722a874e84bd393063e274c193c049693a2dd82910a97e91d978af9c99c93a268793f2729d16ec18fbce8aa3)
(br 95
(k 7 11 0x10b47462c04406d24068a405194e90f94c945490f40d4e3fd16103959ac4fa2d0a2bcf714e5791910e42ca5430f3d84a46b93d6d0b51c1c878a52a52b0a995c0ce643c9593645c0c87bde52117037fadc20ea9998a93e64611a50aa65625703103548144d6a399d428b0f6af7fbf44854609499d4241d3a8728c4dd3a9b8189b243371129d0f64dca61ef3)
(br 80
(k 8 13 0x2332741495c3c26f594a5228792995c0c4960685a3a09d4a54e7b26d0b87a8c42ed240cf722ca34488aa2c9f4749b93793a072ba487b23a8b2072b948275471307b9bccd0b8c92924a8e8a795a32555494ac579594e95325216527b87c1c8787b033c1682ff5489f4ac9aa3a41ea70fa484ad4b48d1648d5eff8cbf440d0f415159b89ba57032570f4784cd3f057f88a9ee81a0a892064de1682d66624dc8195987a744fbfe4241c4de2a7ea0e7fa7c7fa0e81cac515374388f5ec3e923dc22e0e7b8b0c5439a475581a4414e6781cac44cf64da560f61bc7b2da9c348ca8792a0f0f94b0482899cddfe7e929518838ff4a60a8b9388f297292530508785a43378188593660cdc60ca61ef3)
(k 9 14 0x7504ebde0e203492a6068714640d8240e0f2914628e0e7e89d7b85290b579eeb708b216af99c1c2bdfefd41c642de964d8a71fe56858c1799073cca510b398b6b7968398f70714e54b0454bcdea274fd3cc8f07f4f88f53b057a0f6a196f4b27260c2d5e21c43843c8e72a30a53991eb7246fd20629e57071022a53a47b043d9364de16f309f93b0392847a9483a9d0a296a323c4796e9b60ca51a29cc12dcf313e54d4e1375ea7cb725cac578f34e94e29c99abd1e7b10e608c1275e70b0b747a6cf30f0c14f844adcc1578f311657adcc1528b729c42abca315e5194ec1949230f791d6c9198243d6e79d2c52907548a95b8879e54f2b10311b2b5b92b8392b60881aa4a579ca4578771162b32d85a0d4a5343d91685c1c3b906c108d448fa418eef354cdce60d695c9c2567b5b846cad4f03106af0775250352824349799dd5210707578a4c55031ac772068d20d6e8b7f88b14645d6c99a061e61e9b26629e1e4664e29481b051a27c56606a7112b13ccad1f05))))
(br 96
(br 135
(br 85
(k 8 15 0x8f1fc579470713e2f51e47c8f3a89f23dea0fef31e681d1c57943279088b116af1ea939fe26570ae298f550ca28f5516cf1f2845697a50c9c47cb65e89d7ace49e12b938bdb7cd4a2ab3010af0faa19abe482a8b110f348eaa5be6a52d4348d2ba2ce495a26285e72930851c7c51a3c32929489eaa115a3e5421847f28c5b4497343143a59078987f519f62a0b68909c9d5ea590a32caaca2a1d6825b449371f0eaa10a12bcea7a8a0d2d1328e2a7d5494b53d2b2531305742cfa3cd425255514679d663e3b1ea226b28f11e79a6e068708ac7c50c9e44e2abd11ef53f84891343112509ecb6a7)
(k 9 15 0x2068fca428d4e85a3c505598f9eab90a5a9ca5409112f454a96aabd53a2945295e8110e5e8f721d557aa74b216e9b29496aa4899ee43a74fa42c94c151e8315a528a520622696a394844a52a34088fa8a8928a41aa53a56444c1481a16a34785bca48887581a1cf723e88a07055ca3442d5e29eac8f3a596c15f5956a2d3e1414e52223e3de474929695ce447de711a2ab49b13626cf5a9a9d0212b53bd44da16a31363d4bd9593985a075922242ed242c27e57272ea96c0eb3054784d89b42d462a4a32968aa7c4169685a9c829e69b2dc7c5062a82c0ca287d8a9e682c4422a8b4f85b53bd5727914b2d825b69525598596d0e3dcaf1032162230a1cf6127186b2874151640c4da16a328211303acc151e565453dca2a1c40d0e5483a9e6a9acc845e8aca8a8754d247b9464552d2969bcd4a5a574543be53a16e4591e16d4f0516e1ed4f130b73d8b74d89da5a8c818f344d234593329ef34d86722e563cc79996968710e5b8a294b2a64b133d89d4dbde52a11214a62613e3ad542734b9b9731523e2bc2da7cae1d4f33fd14f251444a732949c22652b75192101a47d50c54a59474588ca5eefb))
(br 123
(k 7 11 0x8fa229f28a328892a53a5ca1c838f6a58a484dd15f2874e82ba6e5222a819ec439070b13a9b9ba8427ca2a52ada5a16225594a4ca1418fa229f2b5730509d90852c0e521722b652a5146418af56847ccb4d2f53f458884f8b72bd07411021d5727929228a9f2448fa8e72949945489fa4a52a18a8aca6e9f127aca52652e60afb)
(k 9 16 0x12144c4396e44cc25c8ff330ffa5a563fd172711191a168990b194ffa5abc3e53a2f443ab646a3242898f941c3fc4d219392128f135790b15f2712d89c1d46ab090d34fe245130f2b1a4e5bc855e252b717a948f915eada6c9d46fb10722c7f93a665195e2ad2b908a32bd331f763554ada0a2215b4515aff2ad110a5aa8fb3fd5b4154851c7c1a54b3115b115c850a672b15e51622266a1abab653050f9328a911f4450eb904ec54755491309d43d2df2a191810f4588c9c4450e93caca5a2a49c1f9161dd474b4fc4c41c88a2e4e21c809dd075183ebe43eaa55f23559131dd152dcaf057c4e8a2f4af292a18ac9df63cc51622ad11e47d0715a22de72755d643a91a889417f956a9051cce3e88ae60afd136518ad1d4a3479251d44eaa4ad2aab9438aca5291252f31695249d22aff978a73fe963d4ff9094b48653230b4c94a5c54f2125acccc8aa450e26c5bcac7abce433750879aa44ad6e79a845295a579944aeb28f09153895a9caf44879a574154bfc50936538d649d1329d5a21cb706f36a9e564cca72245394b359cde729133a0853d055a4a479a5226e633346ae60a2243d8d6910753d4ae2bcf549cd65192782a3c5294726f2111228d431f7995a44c79c14a388b79c84ea770a37a8f579969484b219489274329ad22568acc14b5d05232427ed1c489fa8f1294860af341cea8724280823cea23d5a7908f3a9e66d20e91a08799b60aa7558ab052ca68ea3033cbc88d64a3a390593a3c9387b9babc8aa2628c47abe3e485132baddf703)))
(br 123
(br 78
(k 9 15 0x4e50f32420cc9284b9438bf17d3e53bf44f8a14389f21cbe10f2862a8728ab48c9925f8489921b54e57bf4a2a73070bd4fa8e461428c97e46592fda59ac1fab9468525455660e51c3c8a87d565452fab542464f908589bf59221f110a9214a3c562644646fd149465294288587c1d7e8b094ab66e29c7ea22579292534556a86462bc8348c5795b138c8a29250a49e62a7ccd450ca6276b25210f1f28aa1142bd7e94588d2e1e44c96c1c2973589889a3f4591bf5927b1119b8a3c4e325f89c99c5097afd122a3094d1542ad918a13f4142fd7cccc7a9fa8894592925446932387a6c4f9194187d3d61e325154e60e44519242c92428aa855a464a697b230bda1c3d470b11943c3393e15f4f87c567228690d14948af9cc54536428ca527b568b2a9a7d5b53115e438f64f95a9512d87a944188707d4395e7b28e1e21c50ca55a28e63150af41a1e2f53e246871ed5b458892d4c53951428e625f145888a3989b4549922b6228ca1e7b09c944ad2988524c43a84bd3390f13e5f15a515193951d0f3dc55fafb)
(k 9 14 0x14b0f22a20523070c93ed02fd1f6253431ed0642c8aa52fb8787b0e6fb7e8c92fc96894a850fa2a727b145a3a7287a2c9cc2e0e850a6a1a0e44d431159bc1d1614315858c9105a2a52a13d849c54a1a9490a7221491949edf6ad14b50921649f614a48d2c24696a132452a2afb94adc0f2ad2444f9ae46878a3c453927288c3df62fd0f17e879ec286465f850c9491a669b878a4c54a4c45397dd1502226143154dc3c8aab446942911154e61e4555a14f8ace522fb949453d44d94385c5442c3cab4a1c3e2a246ad43dfa41d23051fa42e2a3f51587afc17d3e17c6d7e89c93994c3c226929ca7cad8a86d48bed72a32167d90b3ec7d9ee222b30b838b750d071ec649ac568a556622fb1335f84295aa1325162fca12b536579484462a7a888c3cad829e49c88b8795a7ea343f5114f91187afc3f5114aa0a2dd115289ca8c94a72b7126ad8abed72a9))
(br 126
(br 87
(k 8 12 0xc9193331febf03a99c8f28d4210f6364c8c284c989883a3282ccd060a199bfd7e0ae4cd39a2a761e919ec17f0743d0344c326b723a288308589b2493a0f052fc93a0f237fa2c8a85d54a4e45448c9d462728f0879f92147d2da39ec9fa8f078194723a879924868ea110e9d27a91081245f21226b47cf2a32321b5f22f53547c9ca025e8fab13c893c64f94883eac5928f91aac47c47d779f9ed1548d0e5b82bc8c6d1232037736d164efb)
(k 9 15 0x6497e7dc0d0f0338f687968671ed17230bf10e82a84fbb190f40cf20fabf10ea145c54819033c905968d63d94d17e87a1c99c1517070b720aa711a5085fc0cd6879585b94f0521cbf3d8368f6877d85f4544397e7b41d173f2561ae96414fe24233c14a497f1512ba49933f08d284ce3d937238191541cc91e71924e81c8c55cce3b9155b899d260f0545bfc47c6b4394b3e8877d97e468b75344593981a2296a1cf34a824c8b3c85fa2cfa3cd1f43d0746d260ab92068788729c20cfb43d0e11143c3d4e7b9f9270ea6721e53606a707b3e9724468a879188c913a4a230f088d150ea10873e911a28a4c0d110a2d1d0ea133afc93850a074743bee2a1ac284f70f14950a2c3d843afcd62fd170383a7491a2a1dc438ef23388771110b71f075a2a850f0f0acd2c5ae8aaccfd474388b3bc0cf622c18a8b38c0e0eab02f4f254afcd658c6294e359e4549f32da583cc7d0f21f4749df609b4387953c3c7c887d14f2a13ed0248c50a2c91891a1e1e9b0ce93a323cbed1e14e50c8c4d93ebf053d262a83850a1ca73d9154dc3c4d545454ce43bec5f85ea4f1533a0f19087a58874d843c8c4769229e8b0f5089f5fbe53a26a48d034462a873cca5af483a92263331e6878a756d25073cc1424c8b4e84f9e7314a89f43cf33eafc2228190f5ed1cce41417cf31521e1848aa0687a74be6543840cf33112b2d5bbed7223b153e491848646ad9f88b8186d3e64e771e6a58c54fe4627c913cc316225e94347115568a979cfe2651c8c9529cc7c89c54f928e273458fc8e1e47d1348c798ff3f06da2a2b478186d3e4369f34593a1c87a4e06b5ec9e464fc91a5b4781c1d56a3))
(k 9 16 0x1932d0fb94c544a49d508f210aa12449d64957210f655894a8443946ab32522216891e491404c99683cd2455ca62a2fca12acc990c944a62a2253a28d7e12930c543da74948a326e7b4ec8542454516022ca7422a89a3a8c8f5592309633a9642cb5210a7a7a8e2b66f153cc44b9876458d652cf62b4a32dc2b66e5b9e5f62967d9ec44922b76487d1dc952448a9228f20248a8d573909bc552d509925f8a12fd164552d4e4489ac4a51d9ca2a96d1d570721e2fc7d9cc43d7e509f69d33843d0e82a342e49d43bec8284e8af0f43a844dcae4390114a629668eab3d9114842890f39075415162750e53cbc1427da1e2243cfb9c85153a87242a791828642ff1929d0f282d169a7b0b94394e21ca71be0a7d88750c555a0a194a0a6b42c51e529cbec4460a21df62957eb90de495393b90eab519052fca112c5c9ff0b17e8b2161ce566d2523c9296485192b29508b93fe0a7b1923d495d14e64e490a56a12fc22c953db25ff4d0734697ea50fa47c6f828459f57e3fc485052fe567350c548abed6e05d4866eab2fd0f1565c91fa2c1417f2b398874e8a3175572d15664855a6f2182a1e52c55a1f470a13162337969ec958d621c77559050f543a8495afc1ad0e5251f28aa5c94eeab448494a2ca51155a1c773dcfc2dd1a25a775584d99d7ea57984ea84c92fc5097e8b043afcd6284f60d650a1c53afce621eaaa34a12fd172b10f2aa50cfc77113a38d6af3d8bf077a3a2ce21dc6f4b46b51aae0ea9)))))
(br 95
(br 96
(k 9 15 0x1ecb71354c9295bc3c669724e89d0eeb99898a9f2564fa1e2672b27c5b93ef79890f3fc9d50a6c09f2de925cc56662e5ee1eb110fa50a74b98790f14b15334132f54fa748089aa5b4387ae5470b0692e6462e65e4cdfe0674ea1e1620443ae4ff4d89b4050b5190b0a3919019784399ca385833c85fe9b52814e29ce6cd9490b7f88accca722b0b5ca2c4ee1e2433b399fe4c5729b5bc0c5c9fe10f88ae53e22aff26687a06b95b8573dc99a06879eea51ee9f1fe3dd0f4cc44c0d72b74d85cadc1bc7b5296f011025ca7d46fb0875287fd2c4a4ff82ccd2e224994a44ca75461ff211ff17147130a35cc45fa2229f09f7a94a12150bd490a94f64dcdc28c9b90a741ee22b90a96694a14a5cbed46214a54d87d2e450b3410e613e8cd509f6a53dca61e3d49b93125f3b9493785a94669ea5ca16a310e5387fa14ae4a42ba623e91aff2e56e43d212426b24287a5ea742d4a9b81bcc1dc3bd2cb9518a10773a9f4ff2e64e2032344d5e44c7d8f5459073fc9c4fa8c89a1641abe2a092d25424d8a11499a9428b0eea30ae5b3ec4c899e61e67751a9428c3ec4cf33b851c8cf388ae410e2bd1e2650d0751c8a95e4685abc96a4a16ca31749f899150ee2baa4a1a0e8b0eea391896aa5e6f587820cf3358b92954f411727f9073ccd68d090ced234a61e2e4f580890bd5e65710143d6e51931286f579c2e06ab)
(br 102
(k 9 14 0xf74bc5cadc3de6250bf45b8b74ccaf16ef749c2c8789d3fd063fcce13a5b0fe33a6c7f9695ca2e5e48c8ebfc958b997a4dfa83885264949fe474fd5c8b94c90b475072171554a2c7b88929aa5399315ca6d6f0323a81a422668b1ee8192640d16b95b822d6e578895e926b97ebec2e4f611696ae49d4f8fd8e8812e49d25a4ea7c4b47d5cade1e24c22e5247572b781849ae4274bd12e8b8b993a4e032f25e9990f96addf645c33a64f91ea57913071172644caf53e9d2024fa1eb985a8c949525287da953a2532d0731ac7b82a267dcfc499327da752e1532d4fc89ca4448fb4ca75462a452cf22e67e9708ecfd72a37e89b1ec96a4a294a18e9cc4d8f73723ab911254a6e5cd041ecfb52852942739b89f2653b210b6285364fd2d29416cae52a84f7298785baa4258d685a943c8995093a21d4a930d685a8c4ea5a2644e9fd0e4c523294ce1ccb95ba6e06f3)
(k 9 15 0x2428ad0c6722a21eab4e89328b0142c4455a8c4552655c1c1169d242ff4ca0e51842d72a31157f9070eb155ca2d6e23a4ea944853a4ee52f506b90bfcb928c28a67918b14b86713b2d52a6de614b43115a1aaf1128a3d51d2b8d614b412832d4548ad4cfe45533071129194a1ce0ef323a85a4e83a8c4693f8e829512469ccae2952123b1585add56a91524e90b3ec9f1f70f8889342e0e206b95b90b07dae56f0f1f60fa9d8984553b0b7a91522b0b25a88bed729f51bdc126b926df62845c91d454a0c8dfe2e52313264bfd370309b4e91512ab75cbec26e261234dc0dfe5cbcc0eb454747d2e6261e691c7416c8b50a5b138783fc4c2e623239391522a918fc7fa3af3173072de06ab5489f3cc40e3a4f8778785bd2ca979aac4ea6c5e88ecc43d9158e8b727cab879f62623ab78190f12a5ec0488927498795ea7df6222fb13f8ea32889f4465135ea22476073179ae5461f2324adc3cf74520f1d09a9dd4727032542ff4d89fc74a3c3c93b25571314341ca355c0c518b93da2e45d2755bed5efd)))
(br 102
(br 125
(k 9 14 0x9728c60a9a9c91d4e62a475637eabc25caf419470f14a9894d8a88b28c9b60860a9b21282a6c551d44c0cf722a4551620cfd23a4762b33578456664ce7279a6c2d95e838791f4748e83ac768222e63158190526254e73150af41c65ee8f11544d331e70f17a89bdc2249ca9a7999abc4c4f23065f034d88ea2aaf23a4762b0320a8c89798a2a45672f74988cccc8eabc4995f1512b8abdc8e9418ac0d1643d1522a8eccc8aa073123e878b1c7c8ea168babe2b3920248a1f2d51ae43cc9390882acaa48b18aa2e6624c4e666830659ca2649899d35072157bfc3ccaf40d1644d0323ef31532327caf52d31a06225e65723e5797a898bd79a06b94d86b224448f38f97a972342462a1e66b4aae4254915c9f28c88d214912e9192e69e4c52d23e47de745448af9c9954640462c748d139579949c921798670caaf8093915f013dd348ea8a4643dae49913679aacc422eaf808853388548be48e8af9c844c75393cc5411748a032da794f4e4b91724b69e9c996aa3e4a917a891e6b9a294d53c48a73538a8994e4f962a5d271b)
(k 9 16 0x7ca5248a3b073f429a7a98b292f6a647cc597a2f012364a4b94dc4d0b40c83a167f9fa81835c04fd42c98a4c8fa6244d0b3e98a2ae9fa9f0142cd6a3089264ae479729b8dbcc27dfa8384a90a9780895c6c4bae48da8e2616339c6c7b901246369328c8385c642bc9799848ae546146578937bae6160b998a5226e3e971169489706b26d2f1f42ce622dff21798859bc4ca345ca6c3da1622c9b18a7b42cde09b8fa42733fd29262b946a447f9410b17ecc5722e4a724c16e629b46cac588949729b0a33293139c851a2e616f32421132145446a16739b93b4ad1e257217f915494f31ec609e689a3419e8e7bcbe528381c14399728d82247cc6e16733e90312989c6c294f9859cc89a06b98f846b051e2e44d97252c9b94c0d0b18a505298f84498a4dcb494c7cf518a47d127346c6d4623a9089730682236531b1730b0a5304971825b9d8a530616830732e48f468853c91f23d4a2e4aa95c8da5a8f079a0a9246e72246524e5731f4b85551a3eca44163eb960a6de70f))
(br 96
(br 125
(k 8 12 0x22b3343c485e651c6c0cf0528e3e484af0310313c5b47bdc8184bc6cd6252837b91540c6151a942ae062530515721252f74194621e8accc999ee830691ecca55a8e8aaf041c0e8e79a1e2064b95e8321e8b28e879e6a33289b08b26e530f0a50d6c551916f38d84bbcc455230304bbce5247e430f55c4c44dfa44d159992f3cd138d88a88b96c4e1e21f13578a57b88294789a2c9b8188892d4451f32d150514f879224fc548da06878809e6973e916a551ae44e43a90a8b9992f44c79c8636ff)
(k 9 18 0x46cf71730511e5cc3c2e60a25c4bc7c90a928aa844ba3e50ca4414f52952eb987c4c2967b26c8fa5a94ae61e4150f858a58e68aa72914047a889b152225ef580a5c29572485298993d4b53922e977ac3e36a31ea7fa262031b2e5463d45723cff0a352ae53644cf53fd3705ea463644e527f89121c7928e51caf219ba6d423d51323c518c52844599627292264d946b98784d9073110b7a843d1e894dcdc1ed4a137159888b26c879ee27290914dbfc3a89b46ae60b03085a1ca31eb21818529eb03116216f551913294f54bc6e5a44cff2e4253312e4ff46a17038285065a0ae3ea2c9b90bd4485397a913458f54dc6c13645a344595e27292524d9054a516b987bcc47d727f95e0f3449173f0f3448c5458bd4bd2e2620c972bca309115e754ae97138a873172750a739a4424616245fa80cf442d391ff2b0f596c04e721145314a53d67a294f590bcc112f5798f548a8c3152e8aa5a18b4179c4e3628c1528aa1dea2bd06106f551c2c4163e9688d94a42a78a0cb43e8af217abcc4a444c955e4a4c2314a1278f52bc94a5a7a9f4a11471f1165754851a84948ae7d1471f8a85747d2f13878c552c5a4fd43c9192a2a8728c62c842a4aa50490c2c8dac92948c1488a3e3aa2a82ae49492d3990b829495945390e7390a948a9155c8914854a494fd4548a9e4a3a0851c54c5146a5968b91067b121a38f38fa345283693359489730b82cc492a2a96848c7d15a089c889a0c952d879411130b51847cb4a5b0f44d060a161a39ec44d0642f52522462a1e695d06424552111f46ca48fd060aff1290752e83ec551341a392114e8fd0529282496a647e528987c4e06ab))
(br 123
(k 8 14 0x10f21f1b21eb911549a364b5155cc2c4d9422b4912528382847e533911b459072d11b12745a6a632164c0c9689c9b485909227ea2a18d0344c5169a98a2a9314a989138aa0cca26c9888529a989968a4e62a938d84bbf5154c44292222441a5d317e95351e2b45478fd4547e8a3c4e2a8b1224e53120a977e8793f4a9a82918aa4d72fb1ea5c87a97305129899297ab24829131eb1b64a2e0622b1322a52a3c4b94a8a91549ae5f6a910f89a1643c48cc487c4df642ce62267a8f5359138c82fa9432abdf69f0a7bd51326d2e8c9632725062a4a68a657da442384284b12e63af97b4110a54ca626485397ac3e3640c4f9224e4918cc6c85c141f4798d9154b6170f1314a94a8a8a525a94c561e25c4bbf4a9263154f93113196c154528ea0a171548bed72a3)
(br 126
(k 9 14 0x4590e478e7033cc25de68d82fa560643aac1f6914988abed16095968918da5c15cfa8b55c4c0e7198d882a243592a47e0a977987b22c45b242d8f61f5170514123d268faae06ff08b24df6558f308945926fb2267993947606ab4a899bec4ba32f303d9f4a59e68fa36930382ae48e9e67da2607d3149b4ba1e26d4f7dc74244994bdf6132fb8e8fb25de687c4e3627f031271b11b4fe3a7991f878a3a3f0f11af3439193e48fa249fa4d2313558f340ca291f4a86b5ec6c8183c92216eaa6513e8ea56372d079cc63623b1b44e5aab26608932d1489a55158fc3c52cfa25f31488a4c7e1e47d31819e70528a4469a8a91599945254b1c56724149508797a5c808614fd365a4744b8c22f4f29f28e40d1f8ea5e9111f8dbce62fb5ca8c5044da431d49895a9842c3c449228eaad4621e15764bfc44ae52e9b1154d90f8faae2625c47a0c15f89b25271b047ced067b1061073b4b88ea367d236c564a2c5099241a1e4150f8a88aa3f534ba6c2264a909414990f4868e485132b93f1074aa4289d1e3a28e7b54d1d8faae064e4a9236850939da668fc0c87a2690a3a4de3628d038f8c9405399991311d8da4c9c90aa3ada2429e9ba4e362428ea4d1f8189353666970939b88c9948f2e55399c55f6af)
(br 84
(k 9 14 0x19caf11e5c8af2d23a7fcad1b11252a2b0b1fe4ba2a5b1eca2a4242d1b8a87a95e5ca54979684895f1b2427364890bd495bfc4467e8aae60a930398f350bd5138d90507b46e3e975ca8c399fe5ca862c85cccd0b15cfa254b14782b4a5aa8fb452ab290f547496d652a295628f23a9492b88a5a1d497236721e43cc4e2ab9878f54a488ae4ff2528992f88d147a9ff211115ca2620dff158291b1ea73242ff1fe7aa274d11d5692a44c573ea5d928b0935c88328d4a4748f22644d1d5187549ae62afb12a3a84b4f62ba167d10b3ebfc0ea829f6421d68aaf27228c3da565af5a68952e45652b1d3fc8fc4c518fa21cea42d1f2bcff23f1d4ace4519258991f829114951a1cc468f6873ad167e474f511d4a8879229528deb2d088a4a755048d439462534789d160e4a5110af448af412551313f8fa8ca3a3e85c142451251d1f42d0e2452a2265523e5f23a6151cb417c773084ac7cae1f4e628c519dca1a4a88a9aaf44c854a3d5132ce9092d506264853923e89d052b1d0951751d15e5223e85a8c959c8a19f651a431d3fc498af13a0a447fa3a4b5ea3e94a831ea8e90b3fc4abd6961e4a11fe7dd0642829050575791741899d62aab)
(k 9 15 0x4741e55664c9443a1e21d4d7da0a535932908e94655cfd07879924754d7d8474f26487fc951d55cfc8da4a8ec1d2339226b4a661930521e8a2823da176949482c453941e1e28e85a0ca12ad4641d694cca320f0f44c2e622126a3c46a649683451394aa0f1d3c855cfc4ca942e94b1b08f16944aacc9a0c944ed0b2ae7f39126a3c1d232d25257e367f89155897284495119ba527fa0c2c9124c922ab528324daab0ab64c4c9da868f83daae8f4513347d92ffa6c842731f4d858a264a4b9a5a2c3ca6d0b8789b0b9898917f9ed0b8291b42c4dd3243c48cdd1244cf5226694745794a6d420ea8ea644e4a14192547c8fd0ca1d1513879134863a8914247450e8b0f4481d52b395c9844191f44e1e445394863a791125c932296899e64a908898f68e9765223e950fa28b418fd2c3ea3f219ca4556445292a73944c24e868f93999c75f715)))))))))
(br 121
(br 93
(br 131
(br 120
(k 9 14 0x41525514a589fab9314967e46525879dc4c5259fa964c6aea2a4c5155728a77468a96295955c7f4acb498a520fe4fa864a878f7a2864933310c5498a950c967e27c2f8fe17d6e4f92f3f96a442f58a4fc9fafc98a7e0a4c449ca68a25c7f0f649a8a3f946bf0ba38932488c517d469f969f42cd322fc5991e8d5484a93b3512ab70ada5c641e4fa2cd222ccd28d14b8cbed2652c49666692528c9f44c535a59299fa45424c40c66927e4735297195ebfc495354c853d1eab12aa28b392a0a236629f26a92cecee4c44c4ff9ac5c4a89d9ac644794b4f88f5597f2549829c7ba5e8f46c9606b90f725b2f13e4bcce3220a9faae4a26292cfc4b93e25e7f2d89853a27294944bc38cd632bd28a92c0e1ec31235e850d24b99a82667f1398811a694fd24ad8994e52a27c2553e5b9a693170a12544692a69a4c4e5a26443d567718a4ac0c9a98aa19484f8a4a7d1a559dc234c555932254995bc0c4f91a0ce5fca58a3fa864acd)
(br 135
(k 9 13 0x14e4aca519206a2c94819420ef0d514f2077add14c5495464a52b1d022c9f1dcfb2d558628fa792a42a4ee599053ed268a4b459a1460a5a6914296a442dd0a508b73b9f65313096a1c8b5b82752a5313a214aca76325f4b83e8e32d1493ed150d4f8a198ca2a1a9f24e97c0d4e17a25c8d3247942ce44e5195ea220f339236069d29eaa8acc0e4a216932d47b0c14e7925c8d9c92523a9ab042869545ce450e0628695234c10f6a9a4cb55624f11054a14c120a99a4cb428f674796725a28234539e6731d86bd48188d11b39545ea444234bfa885f9c45fa368b0302fc974fd44e24e42fe4b5146bd53a10e414a2a4b03444f547aac51622235ea9f5487710e9387746c443bcd50509f4592743bd582b902ae9f6924b59968792642c4f246ae68a2349f1829708f4f9e42f51e99096d0cb707727e8b270ef353caac938f71564f9e4c146ae6920f246a3c9713a329254691d494f34505f4f8194f31d3baac92a227aae67214349149468a161cd44a97e5088755b148188fa4ade52cd)
(k 8 13 0x44e525c9fe3fcb94fa5c3f85097b3f22d1e1fc5ca3cee1ea5ed14ff4faac3fd2e1568b4791140480bfd3f23159495014f91e23c80ab29f265567fa5225c8f27d730507fc7692fb064a1c469429f488c91424b5925f19a8f238cd2e45c859a34a166a3c5c9492368a9f91896d146093aa2a5ac3105a2ae48290536b345ca528ca1a914b94516729060a368ab913ecd5fbdc30e4a2dca950e3a28a4e9825f1679c925255528f93861a3c2045f12a8f619ea9719a2bf2723ab72f8c3152f52444c9253d4ba2669ecd47aae5a24b391572d6484399a5ccbc5e962508915598a2e51a234ab548c52841b434a8ea22bf25524b9a2a359a8f9181ac2a28d94a4a8754849c758224a4ea533b17ca8a868796bd412543a36a26094154ae4315464b4fe4389fa871d12950d0e8d55b357f03)))
(br 95
(br 123
(k 8 13 0x49519121869e30b48c4b478ace4b1724226a98c5c7e84f9672127a98bf50b238c8b30879a5674728b232433b92bfc3c4c13f6622746d92ae4274b998869599453fc879e4b94f86d2167b4cb342352e07d216ca46a5cae247174fcde1e266cfc4286725a573eaccf62cc264429faa13d842942571ed2e7d0fd3bae5921fa5ca5c7f9ec495669b588334b9a69356095f989dc6092f170e22e51b3f075215362043a90b313e92966acd2608d316635726a98d2c599829b25a48c7fcc5fa26c8d25e424b5e27d222445323fc62bc692cd0fd11ac198ae53f13)
(k 9 15 0x55cfd1824e9e213a30532a786c0c4993e7e860a46a781c74274a93248704c4977ea1a7daba7c4f83baa50f3f78c4c3b8974988d11b513046089d4ba4dfa11a4ac747e93a36c94549e260c3606b924292a16167212429f8089f932314974fbc6262cc2650e59c9606cd036a655615746c4d01948aaa8ab918291b3448d366697225a4ea6ccd59c94a1860cc498cb69e23490ac646f5818c11821f53b130c155b3488888a752e5153560ae5fa2852d40cab9265992e60c744967e514c5ab89796c4c0ca974992581ae43c8d25c8c1558c14f9254cb35e3171325449d2021ec674d626c1468609664ba2e9322e9989f2327b1369990a85e248d1706327c58d0a4bace5e5044acc4b393aa191c64629579889713b5759931132b327498b052629619eae9f45d43137e9174749994991c8499a76a784ed1421cdb519188759c9411a5cc8ea22649b90890aa323548a72e5830d81bfc3b8669ea7f23cae44c899dd5649492ae492a4296c4cf543850c4c86bd45c8ab66892ae486bd5527719a2a5ea89a1cf61675493aff1fa4eae44c93a2750ecd1524293a8e89d5cc3429cf62929fa150e0f242a349d08586aa4fd3bc4c90911485522e51115250d33214e89908564d054996bd64627c669fe7aa3c7f13e7a99a771921fe8ca156221a7fa15324650d1ff251e27acfd2d54a1d663fcb91fe5cd246689d7a9497f8f55cbec4c89b539730d07126490a528693e85a8a6a48c9d4b5fb1304fa74f1898a12a21f53a857f973194b829e8553bfc81ae42ad9a25dfe5cbec2352e4fcae2ccf6166694388709ad251a775592d25e8ea5a11a549374590d5d3f1303a8a94ea1c86a153e48d1d2468ea5b4907d548a3bfd37214cbd5830f))
(br 123
(k 9 15 0x78a461e27b87b3436ae411f4512f2e51f313690f6084a8bf1911721dfe16d1e494de40cbef112987b069e9b08da2e81bc6624bc9f2e44297a50bfe461b50510398bc48da5e5c9ff4b25e8ba5c30cb960c3e1a1177fa5c2f448a85ff230c33fd423f623318ca9c2f92325cf147923284f14f8c93c505464206f1206889e24461f4521f4f46c957227c48d0f478b94fa34a16682a61e49a068d13ea1054c861f0d24614e8d0fa971624f94ea102da3c9f25e7abdad85b43c87a1c5097aa7a7c65feb304ec859209323a1c2b51a4955277789211672d2dd354b877192b31424359212d4852eb778cfcbe0f1538be918c94c478c6430c619927d4e85693246d15e3210be214ef2d4bd7c1dc90c359225c6297c15a97469527778cfcde3f410eb342a349094ea12465988b2cd422be2f68f2124698bf52f1928a7e94516e46a542dc7d438a14b88759a1642c9262127459494527e918a14ba56422a4a124e4af17f8a725c4b58b3f27e0fa5098a5f29e468b03f4b890a52c91032d43acc3c6321e2969c494a1496972fd648a2c852d4956277878c10b92d89696e1e274b91725b918a4a232360a349a9354648c9fa4d643237fa1aa107d9085cc44fd9191b2765a2365cd7c7ed2e32970959f85ba1662cfd4b9889f9eca588da4ace4a1dc98a7e5f119314b6b325e5a2a51949426536629532d91bc53f13)
(br 127
(k 9 17 0x8ca368bbc45893e3c48cbf50343c8cc123640c8bc6e622a30f21e5ea06f111a50992285178cbf64643cf12e478cbd82236496424857af10284cf679182f6464b98e324662efd0bd2864a284bd86892d05390792a61b217ac3eb6a71e243cf13345259a508b18c94f56e1e24acd78a7e2e40d19054c96067ec142cf255491948dfac92328b90391bc42a6b653e061528d24b0386822e8dada163248ca89532511b217ac3d0e11a8289124aa964c0c8299228632fd23641646f112f4850d242f52e846c0c46a142a64a90bd50f0f5390119b2123a2364286c3cf11629092178c6491a2efd4bacc25e4620ac129c909669727e360c13e98a10d4d5215251ac14da1cb711626c24721305164fa848c9f4be971524bd8248ca4b0516a70de2a4f610ab11bc9f4b846aa4c108d136c990890d25821bd528524a90bd50eb387860966a12471708d324519198255cd6324be08dabc8ca8c3d66872dc1668d4297a0d2670d2a945d42a71168b84ca84bd59827b1925f492fd5d3e977e8a92cc97136b702dd2b3113e7d314be21c82a5d66930fd314be609668b92531459a34459673d5389f9b494b056e2543f693054ba844fe421866225c45a9cb713e25517199eaf5e31305bc857a485ea4151d2731b1660d349142994b8c15bc859a21c4fd2a589213354226b215e8adc85ea97042ac4cd4b929484f543acc3d49ca5f498ea522f4f516e045d94fa4d9e52f4990b061e2629fa5f1345c2de668c93f89d9419a979a98a25d2aa10b79084bcd53112f2f8caf5e2fb)
(br 135
(k 9 16 0x3d5671e357438524fa62d164f1310e2323c55277899ec5c8792e5ea11a434f29b292788ab2e686508b9282a9869de2629290a5b1330c90a36f52e47a9365cc5ca4973277db0492a32669ea46626235723d4524f192b3437ae45899a9b8b8b93c4869e25ca350eb3043b34c39291b7a88eaac92bc4246430d898adc344b42a49b90bd4e2132cd30c9ba4bec458f1117294d9212acf114154c3486ca4ef1360adc276b98c95b52446ae5ea0e24fe925c88da54b90b9a4b053facb0c2731b88a4296b34999492e4c3a585fadc7425b294a866b06925cc9c99a3a4fe42968b4d1c9c9724ccfe6a524b993bd5f626c9aa32bd09b90bd41ea9f8da52565e2a112f4fca63b8f1b293f238559e25cd652d4fbec9f8f14d8be3b8b94a53f238713f49b1de460e27ea325f1fa774f9f494972409292e4f134992469622528504f328be17cfa992583f44e9e25ca35332337834ca4b93c50e274b9232434facc137214a56e4a45c9234ed32949f6a2274c19ac36269711eb288e9c9474be1a8b8b944cf51724d9eb0dad9432074f13b1d0f14863b0d242f51e21dc5c9ec3b8b93daa6a22f4f52853a1443c59252573432a51713918429527887721c9f48c4c21c3bc4d1a44d3ab909942864ce522549134ebd56621cb930c524ee21a794289b5e89150c4c47521ad85098a79a7850c862613254c8446c8ed6cf33986bd582a7)
(k 8 12 0x44c8d8ab669e2fb0cd3c5f63ecfe3c69e3c482b347899afb47878c4e7e6d13e7891e0be6322c8f27df69708da1b0529eab3c62646cf14342f8ee7f2ce46d1144d0d3bd3c9f7db04464c929ef14d8f11fdf619af10b166bed1e3c478c4e7e16266a3d134b878a6c4d89ba78f5334913fbed8246c770ef2d0cd2e4eefd2ce25491292b9334eef109fc4cb978bec9690d788669432318af14d862cb4f51018da6c7aae5f6c11724b59a13b13222b97e91d292b9202cd2629692d62a4b1378acd3e3d453e470312f8992e2e4978c91391bf45ea0640e3a49492c0d72284bd89bc54f17))))))
(br 95
(br 123
(br 102
(k 9 15 0x42ca28fe42d3221495316931311f2932b7f85cc4e62fd02668b2b1733191850537371660c3449848d4dd241524b88d20583414dae63f050a4d14d63d86b42c316b2549ee5a133451264dae43dc8c2753254cb6261726b1728784b982b9998992e68a9b8fc445496e44c9b23e26cb389ade82206305272b1066b0b92563e216269b46907166548f14ad4b133d8a52cca92dc529527b10a22242dee269b61ca4275324ad4a29526619661fa62a7c6193f312ee4193e61a944a54a509294eaccb605bc1e567fa6481a564a51aa514a4a4ff46acc3896e2cc4e94b331b51a7ea4ca5b0c3c4ff99907186314e711a29fa9f35931284b35bc41926224a959cdc98926b98589b9e2790da9920636ae45e93f230b787a0626e932851a2e61643d03618a2bf50f1725b4fa2423ed27893254881b0e52a503fcb443d864f91b4544952b34d88f1123c53294a94348f117a7f44acc3c5329489b4ac4da7cff21ef13c83166f3f2b69f4ace61673727e83ad2a8ca4b2ad259bc4fea12229b93b9490f7faa4f725)
(br 96
(k 8 14 0x1fe16b328c25d0651adc51485a0881a59e2931425484292e652045495cf14c9ec9a9113c49b94f0d428814348fbc439a360a4dd0d0894fbc58a0d28d4d487a42a294126478a7cb685131869e2c589a6c13f2b3591311b3b0c246cad26085314ee99098c4d21a4a3e4291347d8a9f1668d3d81e282a83292632142a4c4a50ab710a9f20a86a9244d05226fd9893541485908a2a150594a3536ff2564353713345888653c49b9e2414f13d9373c61699988730ca7f8f6276169921a898851edfea99092b20a44de29b0f189a228f9134aeee7b12b41eda4ed0626e6e28e268d94a9426c282a33eadc9327c88926435114da368a13624e1646cc440c9b24d1b29035d151b11528137314fa16a511fa28515334dc7e821ac4ba6e521cc9798a360ab9)
(br 84
(k 8 14 0x24af125288a3490936b112195c2c4866e949058690b789ec4b83f8ef0b599462a30d18af13d84692c7f12188a5a86896c2de28328c47c4bcec851dde27b5290d27452bc537131259d8d628e164f93b4652911b1152ae49d90d14b25486062944ae426959837a941a64ab11417ea4252a7d361544291f465e2282a6c65fa254852b677909f486957536329294d2ce42b48da22721246a0a9b19495fa6911f9491f8c93b90a94f6ff2322e63e83890c7dfe1e27f967192670da58143251472d89bc4899378c81de83218fbfc3fe3224a96bc6264461b4b3d8a1a949aa5b134cc99c7c8894221b3347e9a44c7fc7eb66327c4d52925278cb62658e6eb312d8fc0d3607f28de31348459c642b84294281967592953a5cc9616c3)
(k 9 15 0xb327c7b0d24ad3e3d96e1ed2b8cbfc4993e3d96e13f2b28e7b8ca94b91338cb0c429134c52a5c8899a4a6c64b95e93b0974553494a327b528bd29aa51191aa14216333361a6c529298991142c854a5861862944da16272908591b3b528856187d26ca5216270d908c309b8f91f9290b98ae5fa096b16267b2524a5668b84298ab32e4a50894a90a29c7b15d322dd251ed4b318f8a52f412a5781a2f3121a49606c399a6c46586085b2d9d4f17347989214b6270b21662898a5442e62992f536495721dd031ec9691390c2d4b3b78a8c19341166b12d84cacc7ea42931e28ca8e164c4589f4b30fa6b7f85162252d3b94a344b696184b12428d95c6444e5a09978c4e421332d081a5a4b0a2934cbc6622872d28f21127318cc2d4a24a1ae228d13f1923240c9398c2c8c89398bf5724450d1fa9ac4c2953e4b878cdd67190f192a424b4fd889338c90d13f19a59ac78925284bd9087d2cc50a3292d6442a4b319692581c2d862c42150b4450398b0ca294a2152526292a67114b44b90a21567213c492c0d8689042926a546889dec969e23c50ab340d87290aea4d662c5fe51d4d24a4850ab3618b32c44a90a93988c310b2121e30e4b2d52c644c64a495e22f4a091a3cc444964703a2ae5369d))))
(br 129
(br 96
(k 9 14 0x15262a94b741ccc334b93d66e7fa4c4354a5c8b9435ea435fe4351d839ac41d2615cc529441a66b71375b91d62a4cb648462c3486bfc52a3b0735cec438a52dc5ca9d06073468539cd8aa516ecd0c246bfc8291a5b9fab949cac1724c52d7aa645c9e24b5319b8a74de1aa5418b91314b532f52954611778a6ecd26ef51417aa0ab949c2c3c4574c8f15b878add9a26321435fe14e992dcb6a62ff1418f8b724e6ecd1319b820ca5fe25c675ca360a0e6a145ca7102868677fa64949172ae53a6f1f988734363a11b29475feb7628539cc9b93cb907fa1a6942972b7053c861a5c9212428ed25fe997a92125698a3f7b23f4f1fe5cc8c4bc3410a39c7d6e1f51f1ad2e484338e66d539a425f3b23e9bcc44ce56ff94836c351f4c5728d21e1cc816292b96c744e91d788875c92f4de1b0b52a6c5c8c566890a63237a81f4eeff20ab90b98fb345cbd68226ec5132a521a8290598ae421e3e8b9054452d53d319bb344b62ef585911504908671ce5219e024069ecd10645d29a4836ca45293c679b955414671b482bf57331105a08aec7d0d9492b524498678fcde4209e33cdc90a2e5f0da33ae662ff4684c8a946b344991ab9126858a745d365b895a0d520d6670ceb946a9419d32548932648d6690129d1743d364c5fec510125b494c952283335cbd63aab)
(br 102
(k 9 15 0xa1186a9216a31014ae3a414c59488e974549cc6294154d3e4aab09faa2a19489ba8411b498fa2eab3c917254519565ec9442d57374c83c8ce9b22e85aaca35c82355685c5c0f24cc955602eda64aab2e42acbdb2a6617372fcc422e6b518b906d33946572f5363f41accea94741461b9ae2e172714386b1fb1f33a342a28d31652314f206d4692a7328d724ad324a48fd0440537496826d5495d57230989e49d19d3620a30d8b4909b8289330d8b370f2274674d89b61c95421299fcac9ba6d5230d5710b4c92946c5d461532b1470b23e47e629b5ba245192d4d88d5584c912f1858c309d929ad3b08d54932ab1e22a485126999bc2cee234428f14cc2d0e4dc55839cb53626e9f9ce573322e2acc39ba567f21e9fa6e78c2c9ba929ea621567f28c959ce5a28c739fc7d6e26eab29e958ab2232b9b9fc6b0992a494a35563c51d235371f11f55895a62992d298a25e21065588961d6444cc66f0b33a941fc672845ba8cd228ca50fea1948932dc6930c78c2c5e9420ce6f2dc87529fc26d3b5ba8d122948d0cec30774689b99d37294e895a1737274ff1fe13a679bb0c4ad1e7fadc475414b51e16f1f45c10cbb373f8a7c9443a831f2161f44e9fd873733aad52b304196725b2a3a2668326643b0e562949915259a345093a54b0c8e91d9da8cd62749914592a620e7458882e9fc4c50e672aaa2895c96a27394a3410ea988833aa652c3152469463f8711529d39c755707)
(k 9 16 0x4c4988978fb0c48e4a4fe3e13a9fc7e62b90a52e4c318652a3e4b5b9fa23aa52e4c30b98ebf65612b619d4b9172bd0e25ba545c869a6a944a99243498b257a5950d52986854d842cb752c7c9d9870710b97885a95318fa0e6709b42d170b74dc7e62839e5460a36495c5191264c2c49c74929253f662ff1324488926286a5624a7729e86998e829d178e93729e629985a944bd2b4dd364adfa29d37858c992b0c12e930e2a58e898bf423b3398a6e4ab94ebc42c60a4b92d21b053f87725c869e296c1cd62de162acb325c909014ac91d46aa0339aea32546883cae5a2dc9728c86a3e0d74b4ee4a7778a963a24a6d41c9728c8ea52a087ec7446d151224a8ed46465160eab14992899a1635c96a220f114944392e5b92533cae8aa55c87f20e5ba8c4d9074fd1e2354751107948ab252b324a949254a50d35a0aa523a97a88a525e8bacd2310d5292f3790db423438a0a9bd46521564ea94b348e435705460f3b35936a77a8ab2a219d365443b9c48f9ea9299d5723292515214e84163f2923af1484ce2428e9433164a8689b2ae0b330ce6ba8a94b49513bacc8f92b35871282a4aa2b129aa8a9536977f87fccc9091d42e022ce4a14e4ba761b2f25a4b566274a2cb69b1f2a2968a52cc969745999d5625c86d3416cfeb3a5859d452d85cdc8e8b392894cde1a3589b9470d0877ec7d563d49bc36173f27e9b84965288a826b99c1c1ac9d3f8ce222675288916e2232d5466e7f2428899c444ce25a5e9a26e5b9fc88911ac90da2a1c254fe33a5e7e4cd1d23e558675384699cd74583cad86a9)))
(br 120
(br 135
(k 9 14 0x47c8f96c7f986294e6850ee428fe5993b83d4490a4a30e0e7913e1f6850f71f528c38391f224619fd666711f23e5b1567f1563d9f62651d2f4745b90e1dc2da1cf73b529254ec4a91210e75292496e2893dc7d720fb399133ed2533a85873f2265c89b5989d97ab930e0e4a52f49447e525265e47e4a6752a8c2a8b929497a3a99259133f427dfe5c89ba5e9f52c644654a3c8a52a67f3b3d852c7c4d63efd0ff4ee32868b389a15360fdadcbc9ad1d3b11d998b94763f63132284ea22699428216332f5ed445c9873f7da5c59a0e14992a94e63ec8fa6d354b91f4742ce9283a3f290a1a94adace93250b4947a4a864a2acb326a9f8fd8cce495073c842d4a4facc50b0c528a4bf47f509ec8ea4a2948fa5462a84e6264a13faae7ecd0b34c90b528b319a52aac334b94492e2ac9f5990b5296e3e1f49b166ff3348cb0c8c93b86a4aa542925059c65294289b92b0d4223f351332113616735619722ca4ed2faa9c54b195ea7482a1a4ec5298b130854d87b52bee522941fd4aa18e8cd21c4c93e4a54aa31133b9133f82dae50eab0a5278b721d6619d3e9b1fa4393613e755c929529ee3ec1)
(k 9 14 0x25a9da94c311785a3a1269dc2c2acef1d528bd61a7442e2e8e90d21a8ba17311f71d52b043063e47e0a143378590b08952c062e17aab83b3416eb98f85bb34498b78fa5616eb99dc760219a5cc7e0e0a9529733b18647d532b86859986a912659cec30d525b1424fa1a435527b899134d489986a97d866c7c66c5c95c742d8f623e49a7df7137e90d3fd1f13d7f91d434ff47d732b11d5291f41d9a41d1f4adfe2771d435191fe5ecac5b8a560c7d726b095bfe3a2a45cbf63e295073f6321528ca9452ae61a7b23a8690d979fe4c53d0e27e982b98f85cd152f16e5cc762e9b09f8e8cd26ab923b198f88cae4cd8391d7fbee66970c12e485a76a52b6c33b85c9865293f194352e21a77186a7a582cea58cc049d93627d8b1304ec6572899370dab85bcc4adae45b98a30556cd1669b4345c99a2cd370118a558a54c4c12cd371319a828b9136cd4b8b90674d97305988972dc80a0a672754a19a41572772925c99a9f60cce3e18266cd45c8fb66cbc7d81a692fb66852a4c7f42e272d11d8591f5c94947d9a47cbd4dccc8e852c74d618b2f475364c49aae498c4c9b86d5e2e17266c7d132333b262494206272d23244e17315290d277354945e95749cc5721498bcb450c959b4b0f64653e17e164bc7b42e762f45ba173113a60ced7226b1f0f725217170e69f6684f9ad192ad0b61cce0ea3))
(br 126
(k 9 13 0x2ae7ec33044dd424fcc1548549333f08d8fa2ec155b348892da48ff44d119181f5571320a88ae4a08f6c39f88986761aacff1869d5987f93f9ba84494f24dd12bd13623aab24a7b9f87f08fa4aab33aa567492471166826aaba4c4c4d692ff11f9aa22b911fa48559494dc7e22cd60c3c26e2643d3f14244d1987a3e9d6190f18687a7f1f0c39f91a4e92b115c92b1e49d2563c93aa12931f7f81f6264da744f92624cfa4451f22e8fa2682a4d1ab90f64d8469729314333959492e63eff6088faa48787330e7e8f0b324c7395839a269f3d937370f68f8a4d2e56ff23e888951e498a257a3048f9f73f49ae59a9722e5ba7e8791743c2269654cfd5623c9d4d84bc7d0f24a898ae514ee5b8fb4bcfd86224a911254c7c60c5c4d93f45df68f18247e7e4451727e60c7d32ab669253349324a4c6268caf460a669f8975e93388c5c3e9195ea230f12e8b832a24c15b89ab061e12b5d0c34aaa43e89f44b341ccf630df6972aa2260ab79fc7d72a3)
(br 102
(k 9 15 0x1f68fa2e9d16e4a5824ca2eab08f942b2a9447ecac188898982ab82cdc8b90144c30d52fb9f9051670111f2cd6e4d9531112b82a22739b889d4489a3f2d23e2960282b048fa0a27695ade033f9491f4ac264a9a5c4c3d553010c354932fb4e92b2851f3ec2a54224df74b7fa5c1dc994e9569484dc14fb42c4ca7460a7e55d32ab28208933d6cc12933f82ca63e132f5113a582a49946cfdf74520248d4b89ca62ea3060a5b13152608c15cc7e0a182a125afb0b7448f25493f5c8ab2e5831f8e85ea752d48c2751254acc55cfe4a305373ec54a6e7b182ab24650433a6cab8f889265371ec1ed32ab96c1414a5b87755c7ce228450c1c96bed1f0a5559fec54c8571fc4d9571f081559fec560c743d9072cd560b75e8f7433168a2a433aadff25a492d4945263e292f5918772dd078e90796a4aab0fb998799298a48d25b68559fc549cd2d09f3d9e440b0445ce245e4a9da1d14306921564d8f6c14c81ed3f433c8ab1ed4f27c9f9cd520a94e8f325b487b42d1796cdc13f0725cf22dc15cf6a942e7e27af516e2ad1a4dd15822864dd15254eae6222248f9f6a51f68f91f92aa42dd663d84da848fa949f8f6a939cdc4fd2d28a96c4459c948f8f59193ec15482267ad1d829195c9f9fd32ab07b4ca4a15df64d44cbd4fb60bfc8fa4a3d4529c489a3e7ab05255487da8c3baad329d9095b12e3ba843389b2ad82c507f56e5a4e8b760acc246ada7e284a95999e920f73f18659a762325096aa4f6514a155c1c598a0d6d2313ab3282c14d81d525548c162a3a27ea14699c59892d3e7e7f09556e7e7308d529665ed827755c7e530f)
(k 9 15 0xa12dbfc2ac7b21a4349e8ba6e52a523e88ae4f50559f6267f9724a50d5285ca8c2790d3ba967618b130b6ff295421f6a52e6222741ee42997ad2c52885a65ea7f842d324fbd4a5418a727c8690d4cbd4ff294f62f62942ba7cb71313a2661af52429482bc845b8af292dbfd36850528fa7da1a14f217abfc4fae4f63fcb927462a7c4ea953628e96a3e772268ea844d9731126a9691d4d52da48571ec9f90bd55613af50f6a521a4e94a9b226485057aaacfe10d43c4cff2e4a509d90bd42e63e20cb98689b16e8322e4fa1dea3f11f868a2bd62244cf51eaab3fc7aa3f0d909547a94a21c891c513559fe106755cc14b61ea52c3452aacb951aa43fcb913af55493e5296e2954644c4ebd4ff598599733513aa927c21a8354a944ee1a435ea7f972b72d8b716ef53fca52e42de8a7a9720ff6d52a8df644c27e6e86bd454bfcb921a3fef6436a2a53d8409497fa149d29243491d25024e9175ca953697))))))
(br 91
(br 102
(br 135
(k 9 14 0x11b094a72a58d982f144c4692a43a260a94a93246c7d4a1721fe92526268d60aac40cbd47c971523f9034fe3ea555a3c18aab9b91227f375293f242c17a8f74fc9faae268317a2e446c6dea47d2e2073725296a922ac8f5ed6d130f14b6925ec7d4a4a52109955972f50b9a493e3c5292e6071f60a6c9094651cad98d174b9214b48d8ab969dc2ae5b175289b18c5183fa355677051a24571fcef211464dc5d82fb1625191d4b5f64b51114922294a5a733b839c452981a343ba071d55c1c3d6725243b8de2d8ceb927e9dce455a369b9720b6b92ae93118f9414443ecab3fd24ada0f392825c8a0a3491559e209755cfccb1f8e91b11aab112f11828d87f9bbec2a63657d831323655bd6420fe4bbec9cc2c4d9f68f11254a729ba271b12253d1318552ab968b90f7789729b1730b1e24e51b1b07f4888d1fd52ab928912948325c548974491f495231d11f4db0c146548ee925ca0e2b72d25b49899631534992a3652b3)
(br 120
(k 9 15 0x45d051569bbfc529564d8a526e6f030f746dfe1fc3f94355bfc8dbde06b31175293642c296368f12e9b9b885c0c9bc6cff59c045184f8ee8b0575e8c549aac596630b045a94a3378a311a7f558894b88b20c974f9ae4e059c867e8b1213589759c6dfe09ba4a1498966931322ce932d13659ca5ef13126a78afd24fe8da3a8589727298a5aa314f52e5a7f8b91b23721475fefb0fb2acfe4cd27518a352c3c8d28b3ed0a169524d325080a2ca392a350b9d92713f85cc57a2344cd4a51b0c9f11a22d3e1228b61a173f1464fa17179683f846ced162528d55c96070711b3de629f98246c890b6c14f832a45033dd660e72116655e6255c6711d11b31ab885a096d8303091378505494fc14b6f74d8a52cc46b049f9661829b2ce066707fa34ee11a4c9dc529829b819cc998a541cb38183c8b28d14a59a4442cee999f9fd5613e6b11e2e53f12a8d8baac8e88d8ba6c3286944905468f746d0ab34b9032cd5b2164d9f659d8c4aa5229485c1cb3348772553225ca0bed132d14142cee5053e4c6062148959c6c1dd32292692651a57cfb25c4b9f66544b05471f)
(br 125
(k 7 13 0xc641916358c149bfc1567f8f8c122dff3312e1fd16224a541c9722d1e1829309960bd43051a30532529dc548773d53226582a323e47a5c23a773f91e8b55831c7c47cce47d82a322d722950708d47556c12023054d90a3a8ba5c5263a8b7fc9c3b8f52f85e9ea8b47824d1a4748d51d3c8f8b9fe4c4892727711ab32832114a5064222446a6e5650566672829ca4251e5615c44a726d59a5e3f1b)
(br 130
(k 9 15 0x2e4ab06b1dd5611e558ab2e4d6fd4bcfc4ba6e262975c8a0a3557330b9858948de3c88d113414a5827313160ae5362e44c8b9988b9a0c2c98a922e6822cd3f4c4c194a3557032221629327c304e6305729ba082e4e6c14fc1dc9b39cdc2e5825996d1a1124cc852913e1e4892e53651d04de2e44fe42a0c2c2a6822cd3f94a355630d410be809732b112b30d69f4bc6c92a3e282ab8192b1374592b81acc60c7e4214d8fc842cc8f0ab8f9dd524ad3347d73410305564bc7d1308b558b64bacd1b298dbfd0708fa5cd63b89f26e8911351987293291f41dfe16c35a5c1de0e8b0d64ba2683a8d720488b329216993e9725f172858549732b0b949cfd1a6b0a516598a66160b64fca5304ff1f1653fc1d1a775584f916894a483894a349bc2e7e10b9fa567fa7aac42e7e22d3eb925683bfd062240b6799589fa0620e52aa6568d559fc44a56970794fa2d1f2713646d665050b959290d623cb945c460e1ac9b1314ca52a484fb04b35c96c2e5366f2825049a444e22cc9ba489f8712367da2acc9b5ca5e3ef7)
(k 9 14 0x9b91f2b47c9591e5989b4ac9093e3d527959671b8fc04939ee948f71671f8dc4c9b88b30e5222d1f0722683925486061945a5034a9e6221e47e8b325dfe9305991e4aa5e7e93c7c12a5708fa29d4f3118e82f9062973f3b888cfd172713659c6c92a222bb1f98c0e163d53f27f1f1668fbfc45d2612f3f8f96588bf424cf51deca47e3a24d1f3d65228b5f14b9f8419fd1623d2f6588c9c42e3e7a93922e9fd16231b22e92a4245e621cd65888929747394c0d1a23f0344d0705b41cf25492b41d331123e2931f81a0e44c2ccc18fc0c81c1e5240e2e2275f2be44d2bb2c9c0b3653fc1e228d12b80a2e8f8790ff2b2069183c74839664ad1341e7e09529523590ee59aa451891988a590a663f0b968c14fc17e7ea7cac4447aa630336895c452e8f0fe5967e28c3fb069f13097304b344d1b499ea4acc11ea2a64ab381bfc9f888a029712e1dd473f0b9358eec19382552f2b2173f2ce360f25ccc44882ad9552b308d3a9eac181c7e82ab)))))
(br 96
(br 135
(k 9 14 0x30d3b2762b7052b7217f9868eacc486861ef394a69e4cc7910a2bc85059ba6c9d8adbfe4230e528ea9c7f956868ab9692d1674f5192d8287511d55d0c9d861c351655883284972ac2d89e574dcdc55916549422cca3ada9e42f50b921c8d8b921d56a33b8c313953bd4518ab43ae566272a4972475057896ca31e25cacc9f23a2e5eb034dc7c8e96617341475460c39497278d654b0c394c151641488a0b2725af515b51c7557071724191d618c39e88b1c483116418ba27a249394a2adea167377f9867f11626c9e57908f523eadc8429676283397ac3430e52295e34914ab951bec157418fa5a3d452bc63a474aba3a2bf458fd045092e295523ec9b08daba2d0b298683ec4ba6c8b3484d9dcadacc8b468fb10a8b61ca4469423d55247ca53d52f1da48a71dcbd1f655c9c1951a2ccea1957a970eea9116869fe04b4bacc7da0c9b14e8ba2a14419561dc32956833f8a153a94518429530d4188d9fca35091b3fc599164f994574b84b9531d55bd64313)
(k 9 16 0xa744e3f053ec22e4e26c26e3f0539cdc4fe264acfb0a29fd131393841523274763eab2228f91f49df613f110b31ad2e266970d72798c7e0ab923a908a5a5e2625d2712f3112f1f1425ea3f2182bfc89889ace3e2171f44c30c9b3c8599fe27375090b2227ac748ec851323e47e272d0a7c4cff22651c7e8a0fb133fd8b41558b924e8fcf445859c7cc50d6a53d50d3fc4c3f8bd3d5fe2ccc325e3f210931fe9e2f4f5938a52448d1eb218fa8df64dc9f86b4fc4c2f94f2b0b946986173414fbec565294890b27d4a14588a429f7a8890e6a94a58628a7e92e8d5cc7c9594d8f9134ad1f30e5244cfb0932a68a489731fa0bfe0b1b20e26e6e1ea2ba6e3e087484df3707aa6e6f1f242ff50893a565991d83cfc2350e90843a951d3d65a4742e50e51bd6831f0225eb4190bfd562168329c13324d1b298685994f3714f2b90bfc558ff30e5211aab2cc2249998a529b9b92728c98c2c9bb0d4e15646d05315cc7e0b0325629c9b8f8c39491f8d8499373115294b0e1a4a43894f21252236570d14546a622a68294c7dfe0a79fe8d95a62236530d0ff95c0c46a0f1105053e6b12e8193e9b2cd1b1f5cbdc8e91d5391d8b84d9674f0f798a3b17868a30831dcbd52973277d8b94a4828a596c9e0e24ea33dc1ad2e3f5173f12e7b85e9fb274581a65aa551a7c5588d13e4ba158620f4b46d3f0a4a7e5b273dd4a7f898fb45d1d09fa2d1b3de628e91b28af794c4dfe2e41669726cd24690385a1c3ecab3f859937452952f13206112ab11355a350b439034d8a942c9f5289f29455e7a9884f8ef332368196e828d5cc1446d66514a0c34599415153f054dbdc26cb98284c51a9b6286b26c871fc7752a8e3ef1))
(br 120
(br 75
(k 8 13 0x3de2e8791b23721414f77fd6c4145c94a9545887c0c7f92a8b41843d16874156643cff15d373724e4c52709b90cedee0d71b4f845c8424e8213f219ea771b7f8a117a2373742ace1e1671b2ac19449c1443a15668b0a5ad8ff476768d9ae7f1312145c8ba3c9086bb393324cbe9f938b1c853346dfe3fcc3294a4a8ea1242bd1173b87bec30e523fe2e13e61cccf78c88b2acb3bec6b93855916359273f43c1ad17271ee1acab22e7f2d89c1c3c85492a5cd05ee9fa361e51b11b5c91d45c5ca7cbea37d85323a28e065f20a5ca3c8ea0617c28291938918ea3e7e95558529fe695051d28a8ec5c52880a271d11b053f5733f0d2529394c53f5ca7cd608551a443487bc4d1a870f70d70546ae5661fe6917246e634112b1d28a8ec5c8e9630f33720ab92ae55e829598c0c3dd1a8286942acd371f)
(br 81
(k 9 13 0x4fa0dee25af762c4c122c593bec4f9ee0ef138782ae823de8a9115687c749c95687ae63f5b0539bc5f27e2614f85d245f7d90b11b42e9e9b44c4897258cbe2e636fb8b885c5c21717a7a9c2f93f137b90542c33bec3ed223ed0355d372d0fd42d2a62a4281c6c538d640d174dbde3f3123a859ee879314b44b6172715f53e5a9d97af743e2629f2d03299e9227d4f96835a7d7b2708e46cef0f7d8fb26c3ed0b969478d9dc235362349f3592d46cef5b2167d8ab3ed0b9690b8d86b11a9b7bcc63ea50fe44d3e4c52d10b98c6e9e23685d3d137b892ae452c748d9499285dcd34994a7713878a558d2d136f71414c50a4ed3d504fb4c52221731529731b8facc939ee284c587820e624c607274888ba068d27c49e930b0fe8787f1ad1a8593e8b08d9da16f752847d2b19434a3c950514e4ecbda7a3e4fcc57224f0b06b93bed8707)
(k 9 14 0x551a5454742ac8b89a444151e538ab22e268f9f6ff12a8290347c9392ae4539f6c323a439053dc45c4cfb2147da552246d133ed1f11fa0c344ac74458f71d4954988323e07255c8a70f75088b1ad0b133ed868928a928accb52a495ee2ac8b8287f43c45a46264142ae0a7f24a828871a6928b7f845d148fc144ed0345c95723dd0325a818831ad0a8b61c1c44cf792881942c38287fc84878ff133dc879868e9fe1168d89d9dc6b2abfe4246c45c3e261a46b7bc94618378d7255c83f9745b1b48d9adff054688d2b30b0d63f9a48791b3fa4415435d151a05da0c6cf74888b46cf734bfc46dfe2367f29e1e24b0f7bb0d0ab322610d3b90647c2e0a23290a5b0b4390320c7fa2d2a7b8398ce85a1c45a5441bdd120b6559dc4a9ee8310b829ee8f10b30e0a4390f46e267bacc4392afb3f847d1341e927d90739c9c59a3f1b1f68393b7fa2c44d079da5a8fbdcd6a5)))
(k 9 15 0x59c15194dc7c48c1d1322644e7621e574d88fa6d8729131539664849f40cb38f84f9672d23264a1e43d0a0c9afc7d2f2189c6c8793b26cc31295646515d0a64c4e424648f91fa2c1489c3d230d21e8c82ccfb1f82ae4539668989743e3e7d8b322e93bec7da7e4492e5989740d364fc9761c7c3ee3e87a7e47d2e12a50992c30be599ee87a3e9132c4e3647c264c90ba5f9f92e47d0f0772825f3e9233f44c4d5643c44bec8f9f6651672509fa3f3148913050658fa268c90f47c8ba1e236599963f457d9130ab25e7e40cca48c7e0a7d0974150f8989743c819124bc163e4e446e3f317da5572fd156959050ff82aad1e3fca5a17371627f8ff82cad0647d3711e8f9217faac4191e30cab8f841c85ff0543c5095695845c151e2e4f53fc415ff2b41cfd1209555c7c2c69b2b1ea7f8ff95a0d2e09528c46c85054b5571f08eaad2a58a0a8f21e7f9052c482c2c90a0aff9b9053fe5683528f512e55ac62ac82a5af54385b25d871f1724ed1d86a3e24296a1d1f7ac3c495924ac45cde4223e90aa2591543f974a6a5224cb117682a4925a896e0aff59847853c752d1728ed2e1e8b28244415d2b41938a37a8a38eaae0e2365c8a17f91f2b1226190f5cc7c51956285061462eaacd713106559f628c958e8910a322cfa48aae2623a44e82ab43c1f682a4c15fe1f6950a4a3623055ca245c84163eb923eff359372e49bbfd0647a5c43c48c6e2661846c157221f2523240e564150f89a2c44d25a0c6dfeb37e91b23c48a1e1f4b38d90f86c4c44d162ce3649483a9f0586b0c10705449194141a4d71347d2e11a8549435c1566ff126418835992e4961e2cc88bf60ab90b323d1a4b90744c4a62692a1b0f1254360688c151941a95eea9))))
(br 123
(br 75
(k 8 13 0x3f5432f2221dcfa3fd1150a633725e10b37879377facc2f65e25e88c6d66152c103c6b31942982bd0548feb38d81c485afc6d37034466f0d23287859dad17071e29f9214c41ed527d7f8b11f478acd0a24243d4b94dd42948590a327ed94669214e8c9429fa334fda4cd5420c1879e321078a42b31f50a7ec657a4662257d3f232a50ee458834fa7e7d13645a1e3f4a94fa7ea10cd2766a3284ecd4e22bf371173f42ace5b1314e2a4ff3b8a7096cd4a925afd466b67716b9bac6ad88d2e4469725baface36434516072d0c15cc14878b396a0b3501c692b982bf42ccb9276b27fc65371f)
(k 9 14 0x4351f1525185ea943baa43ba8de31320a1dc86d3c458a921aa581cdc5e9163bc4de29b1520a992c453a102cd2a49491254a751a8288fc35920a98dcdc1533781c944d94a2f53a4b5531378acc858509526b8f89fa2c773c4319161fac93c67e9d142c10869e2773d8774fcd645aa6261ec414f14b67f0b0de87a2e0e3c45499a81a245c881a853a6694f78cc49a9352161e253137888fae60ac14d89b1e2a111f43d42cd09ba8450916c920d0f8688d5c87f1430f78aa566870a92754a28e0e16d66294b326e7faa50620c26f1141a9490a1a26e3ec141c5c99a4e892c450b41ace1e1ad0709b8f8835290d2e60ea916646e3e2173783b348388d2a459c6c9b8fb060a2cc59bfc4289b5664a5a6233721a83aa444e368690b2164696c9b9bb0542294c111252a2d0b1829b0a5c961e16e364b49b17a96c6d0b9bacc92859c844dcc460967494294226f194857a18a890ee464be4dd3f85a94506924eace5b1310620d1626648cdc8385c1de29f081b24214ee81c14de21aada2642d1b44d039890b839bde28782953e599078790744d0f78a1429a9ac649c9730d78af426f0d2972578c0c46e6242e0659a853a42c86a724a50d42c3c47cca4dd3123e733fcf2194819cd1240c83286521371f40d73050852862646e1af160846acc9b90640cde47dfe1d5730507b46e3e43606c90ea6294b9291312589a0e59d250a4944861a26e4b3781bc41e63e8388559c3c1e24e99c73858b33584a9a43993b593da8552a7))
(br 135
(k 9 15 0x20e8fa5c4bacc59a0ea708da9d661368dc7d130b9a396646d2d272a4ab31f9fbed2efd0898a99ba945eacd3e11b42842c4d3ab35392f414a30ab99a7ca78383ccdc45957071fa5087d284b34350b1314226a9095d7afb4bbc40ceab3d4fb1117d90328d570747885936a510e4dc26e6e559fc92c2cceb327288c1d3e1564dc7c286d29fc4ca3896d1cc62a48da3efd9fbec27d56475117dc1c838fd1c48d936858992d25a7f7d8fb2bf1b8facd2ecd0968ab90c4c2cdea4be260aba49729b8fa1d2723e3d6160614dc7c7ac2d0e10a9b1f685a0cae2162ba6c859132ba0d1621a52df6832725490a669e29b2727899a2ad0eb33f8214cd7aa6cb3042bd4ba2145490af53cbeccf371167dc1d3e51c3d69622d034353659cdc828532cd570717a485ea11647224fa13b353f451e6a2a5ea575093746c94d2d4725a7a89b2ae927f598bd2a2f586c4c44c535589f8d85ecd4fd46d66236b340d371f17a8f90d429ea47e4247cbd1fa9699475214f53c87d2f4653d43fa954644454ab3211373d6db390a12b8ab2cca93f9134966bed2e26a90af4828a99aa842ac55accfe40d4613d2f1f17a485294e63e2a6070d04f4e42749e59a5c859a90d47d3647e16243372364e90b350f33954bd425ce281c1d4ec1)
(k 9 13 0x9d20a649564bc6c5189d2331b4bbf41e6368187524251a4f03a09033f54207355c9c558505214f9ccea2a4fd28d42294a11d52f1b24215721939fb0382b04559f641499aacfb478fb5188b0bd478eeab3ed2e4dc45952973245191f5483ccb59aab8190b0852861705216998bd93a0a49d336689fa442f55641ccd3e8b0a94b626256a79391999a5c898a12f49f25e6613eab1493591e1acdf0b216fb93a8c518a3156cd29e4b0378c1c59850c65130958ca0b1f4b8c94152b1ac649219b91b47e0a9b2cca6886a5cb3649492428dd349bd460aa78192123646e260ea1ddeb4190aacfb0a0a8b1f4b890c7d4e47dfa1531f13752e424a4daa781c158241c8f0d6304bd95a9c182a75ec6c20b339b9338391e8b1134291b44d7a7f1372426094d54cad4f032567d90782859a14bd89829d431d11b7eaaf1923a8ccf50526e539f7210fd3eca19fc4cf297789331563ec78a0a8b52c9c55c0c789561125299df71b00fe7760d05564851b23e83c9e0a4751b44d0778a7c406362cd1d9b91b95a0e3f4f18982a642a0a531b1350eea98d9fa1de4eab8f854c6c4063f270f53fa3f217da5d9aff))))))
(br 123
(br 97
(br 125
(br 96
(k 9 16 0x2730d25e27846d0abb0f54ec3e832128220e921fe731512227cb7428854555a4e4b75289b274a515e4d93a5287f5c96f3913a26d0abb2b4a34d09f7a90d085a4c564e46d151ea42d7c7f0a55090a46dea9f9888687f4ea6e8dd7e421fd0f10798a6e9f8890d21f2144487bd65e632167e8a91424b95c859cc9c8f554a764226f411125492141ce44f8feb92822e53a2cc78aa52e2e3370897a973413c53e21ea93f543498a9d4329e21fa972429f3c9154441eb374fa1f214484bc3cbb1129fa4af48fa4e8794743e2621e43e22632da899dc5192226d6e2a55f0352826c7fb69730f44c0fe5b9372f87d24938915bc7c878b997a86214a123433906655bc468a2a454c3caf03e90b0fa4a06b7292889fe2b2915a549122261a2ecad94820cfead2ec20d3708d2f90679ac89bd05529f39898a44505314fa2424448a8a9f9bd648f88f9fd5a5dca4ca2b41fb718f8f547e821e48912f47e8a8d88a7d7305)
(br 81
(k 9 13 0x2ec5ea44569fc8797623ec93f97c3f592bf1474bc9ca95074561e25e9717d762f45097b2f43c5b92f1f4885f43c89a1e4c52783afc2f9075fa848dbd4a689ccc5072369cc56bf1f6498c17d4a14a4ace5222548992a511427b2955a0da4bd2e6f10d4a4a99f97d761530d13941d0a54ca44358a42bc59277152274a92f89b5c85cc3483ca45bc544a52a455733948838a266f0b99792f2556e2158a172875497d764e44aca4a92e55a22b07095a0a624c4bf1b115a7a7e0ee2fcfe524568e91ce4414e24a87f358953b84aadc8d1e2c51e286aa4bf2f64c0c5497aa4878aa49d1e2bd3892a18c3e94d72244414fa62aa43b8c53eaf4464a69505ea0a533e92ab94b85ca72652345e9bc5c8b9a2c7c38952770f18c95247ca1cb54d444815cafd4a2e48fadc78b1451d2f49d5f42a6a57c24d6c9d22ab98f98c8f8ee872365251f5cc15122e4b7089bc512c526a9c945145a0a2b39af9114b68e3d4855365e631524e9728721a18a54d6e3624697d24549fb3f5cc14788d23c4f22174748d2f5caf4be9f)
(br 91
(k 8 13 0x11510a568854aaec81a448a97640d226528e334c615f41af8951124aabc4492acd23e91a68af14a970a1324be85244959489325c3da542556d818af2a53e5f09cb352eb32491315e9509cdb6063f53e5f12eb332c6c285764e49489f9caed0a22641abd03488939ea89ca4325eb3954c34899079392d8d8a140c43cb68e27c878584fcb4ad1394b95ea511381859906a521689a3234b165a91a68a4a7c41d49429426340e5e0832454b2d05b62a8554d2415a52d36270394bc422b410f5a3a1f2f111ae9118aca44f92287cb44a94a24e2a25a94da48d7ace552b9)
(br 86
(k 7 13 0x2223c606510ea5993e13651111419ec9f40d0e9d1152884ecfd0322a7f3d89b9ccf11067f59aa4a2895143450fda2c1d1528903152489dcf61434be43190f13bca44192b39529210c51fd0a4e922a283fa1491ac8a154cdc9ba46839455665e830a93f4f60af298dc4d66af)
(k 9 15 0x2941d67287992b321e64a2aa90fe2cd221dc8c97cb11223aace72244315292f69f215d85eace1e970a98182a54a4892b393b8afc3c398fe49b2566af1664c5ea2a42f9668abd4ea2bcbb3269a0bebb0bea93260a21ef14844ba4287c657a9f02c50e3fb342490e3faa45498aaf9c821e868cb348ca747a90e454a594aa61e5142a6527f10e3f8a51fd9a21d524bd5f390bd14321628fe2f53a54a7c25cbe5786292f9097d3ebb054ace6e525195e9192da8aaa6530f42c449c93e13962a155e14b396687127c4f95f394e84fa74508c55793e855d89d1154b50ea9038aa6a2970c54b8c52155f39043c555257b2442aecda2c681a8481aa409581ce552971524dd3962abc26a8c98c8d3152e27d764dc9520c86a32c55790d4a44f9cc9b906f154a144b55214b1921b0319b1f4b91f2c28ccb53e71488872c69d26a25632972bc9ca22445eaa913e598176a13191a3c553492688710e632322a66e2a4bda4a7cbe176632a4532fd2a46457ca5068513a25aa9438f51e2bd26a96aa44bd2d2faed3e26b1926e2e50f2d14a54ca52e7187c1c5788332487a3e93d25422c425c939cacc4b93ebb2c68985ed268a3dabd022cc1c47754e3212a9710a4a97d3ebb05f4f8ee599411bc92a907b1dd221dc64ace260b36493e852f8772a52aaf8d85350a2ed2a2be8a4f21eb317643d2f5997e2a4afacc2f92ebb429426316d42939465318f96d4c497d16927520e8f8be2a4c9898af27d3fa2a1c5169224632bd4e85ea750508d4f84be9305548934e9155e99d72fd)))))
(br 141
(br 89
(k 9 13 0x4a4fead27c2bd16911254d55e22c854d57b0f1222ae8544c55d2d42cdd3e1fc9f1298cabd5a4a50515aaf226a7a6ebd8796c9c816d0aa725282add22082bc4fea9568889ea42a748f9eaa91821cd52b709d2a4f6a787885232b8b34c111942919669827510a2e51160c153e8d085578b71373f49baa4f6af4890509d24632465fa0f69154abd5a0c68507898d1942b34215f2077b896d12c14f8a907354c9460a7c0c654a14e64d4fd0bea93d8852b516af054a14e63fd2f3da9e1ea126e8c8486332f1218c9d6722e51f07f485152f50a47d1160cdc3c61a2163257e2610a7ecb5058f882c7d111e262a166e5b4f866a1482b04a7a6e465058fd8c4669e20696a166e4b63f390ea828c15ea5a30440a14718fa6d224d40c6852f66a7aa5b131350e2409733da9c7c8f911948f59c885085246be829c65b4f1354158217b4742cde1e970f512645c4c9b9fc5b8c540d1f38a5c4891aa7548a92447a831a326123282cf66e1ec5497c6389a144f83ac4d162a48aa8b3749ab55ec9)
(br 77
(k 8 12 0x29481c8c2b4bb5cc1418d76a115a5d8c63b8bb968869fd7a1bc569fcafc942b4de3fcdc4a55b1381bc43e4c1a788994ec112da7a6ef9319170f1ea17648a1f2d0bd8798b11222416070da787aa07392069143e6e46425b4f57e06bb12d3d4c645c3e2620a58e069143e3e970c15c82e47ab06862e63f053c882b051a44c42b3491a2aa910a2bb0542434bd157a0a9a3057b13050aa52d2f50a284bd60cdde29f)
(k 9 17 0x51b24789fc87850a148924d92af11f4b61e5d8a2a2a7ec7c9898a8acb592970c5789761f24c652f1568afa8c2a52651abcb0a62315214294151a5d9303096bf52e3c55a3f4152a126ec54293d4a55aaf6484295aa53e61e8b1922247913a7898a85085628a950a2cc63d47aa845696cea9f15e43c4b8f58786f56abd1657d4f22ca325a262ad7892d4c593138191f105a292482a8c7c92d9ac4d3e43c5e9ea50a1e19248d4e3e63097284f6284912543d9474dd0a2452a9731abc489124291a1f2bb5085ea74c12a4a3378f132442a84919b875414bd9187d224b6a6e850f547d1a509d49b854912714de83050de3049150af61e1ea8f92d4492d4298c9b91f54e83050c5428fabd4ba7ca7070adc652e28428d4a4bc64519fa54983054f919183055689147c37a3f392ec9b896ab337788c12327e98a854b9390899292a912b4deaf0cd1e2af18a609fa972594726a96d6c3d4f9adc8d769f8388ca8e2635f15f195da5c578c14f937568a946576a11295694723294ab54a143471434c55a485775f92bc626772aea78a7b250f898ad32497ad87ac3c579eac91113c6721194452f5b50d7615f24546af1414d5318a91554c7c54bd59216d9aa730711f948a941c50b066b13182334f13053983d0e1f533182bd0a4898254c14494c54c6aef11ea18a978c9e3391133d6be0f1416b70d9782455f0d25eafa85573d4debb3b841cf987a3278a0a851e3313146696e3e5192a505428a50e62d9d454a1582a10f210af18698a30542bd1424360b110a13164644e1e1528521a50b066ef518222aa98c8acb043f6e2a9828a9649414e4f920ac187c7d3e0f19c91f6496c0a98ad049bd348fa632964c4e06a7)))
(br 133
(br 130
(k 7 12 0x3d50a64a1ea9334669942460e329194c4a98aab44f95932b0441e322dca3908a960c34518a92ee0e2b448947078a85dcc5fa495033d481cc582b90a72fe9a50e424c4526631515a173314dd5b4f95164c9e0ef1)
(k 9 15 0x20ebb1633926e9f037cfd2f3fd4e4856e3fd5e511154b6e25da7241c83aecad4984555b7114e83ce4de05b20eb2450ad1f627150b641b1459a6e30626107332460e854f89134854a14c516e57a942956e8318abb0a33ba065b859c652157ab4a2f113a549338389d7e96e5187e2e4cd2a41c438976229d4fafc0b3aba143fd6e56a86325f84555ead0a92461ab720efd6489cc351522aad3049a89f8ac1de215aa10bf5787fa7d42106a12b2af59c943064af58792315e2e6af1945455e328abc498a328a90f92adc107237a8b31222da7c5793f2310620d670f92b042fe4a9887c8b38797f254c5fefd1223d5721bcbf182669229f125436a29ca2aaf9b88ccd51578c1ee216f21243491522a483a629d7e87aaa56ebf07744eae819135798222a488af52c6457c4d6e0c54fd5c48abe0ef1a69d432851bd53a24ac13f57227cb313a54923072b42cd524ea5a8aae4838af445070d8c907182832448cab497a2283c342a53e488126e29f608c15751556cdd421eab91f2599155684fbd5833787845adc21f437ca2aad0af56acc578b340e9e25f65454c19bc345d9312cc8ca62f9287155689394627eaf1560c4c09f246cb190b34f9232d4350a29b1924f0d4b58a4dd2320e6a2b44f89156cdc459bc838ac1de2870f5a18c1244ad43ca71254342d8e73760a7d4244c49e7214aa72ce3215f1948626ad14693a1ac10ad28c629e496a6aa1438a32455e535354b5374fc1de243c4fc1c524f94e972fd08aae43ca74f1232854fa8d7ebd))
(br 137
(br 93
(k 8 13 0x83ca42e52983927316222e5fa9726262a0e316222629d3fcb97e87e9bc3f41ae4ac15ca7cff46915334fd27e57a7426d820f633be5faff15e7fca543231fa15e4fbf5021fa6f1fa9f5c8b74944b9f283a2b4f0b748abe5249422c8d25ca19e95798bf5ff1915e4f9214b69a29e2455f4d949217f8b915f298384fc8d5309e5793e9d2e44f642ff7eb249194e4853122b293792322b295792d4a4315224a53156d356e4c4469363ba2b296088a98b3122b2913f8a87162cb60e2dcc50af5688d609471234d5b9d43ba062dd5f290c5a6a523e4c14c4c5af92d18aaf91820d52afa3a1e4af11faa18f9304fd28b079a848d5a2758343908525194e9730713583a46fd96853cfc8b0be9f0c53caf44e972788f162a1a879282dd172514217a579434745c1e530f)
(br 100
(k 8 12 0x3c49d16643cf6a922a3d845aa566af129a595e1e2949ed462fc598ff4a62aa90568da838aabd161fe78aa4a30a95fa962a491868a97f8ad21491789ec428f19f8834f8788ca8357890aa5fe12a42a8c3c50aa95fa2e9ab713a4b5e23d410a7aafcaf94cb51510a2be6a8aa7494a5a8abc4f70729a919278aa5a284b350e6a2bca3147152a41f29f4ed2cd618c27a915793347c54d352eff27e4b92d4d4a354d5e4fd3553a74f611549ea6af09fc85350fb2d2f83ea857e9d2e4456462151590bfd16fd)
(br 135
(k 8 15 0x4ed0c2866a2851a10f29ab84d5667f9fc3a97a9f21e86c11662848caf5fe5c8454f3413e5194ebf4439193f57a41e5222b250fa465294b429caf4ecd48549543070a74e9fefd14ec1318ad22a9aa52c11e25e84893a5491a5bace53250a17f87cc7c43a853a5ebf6967b123454f92f45797ab3568b31525f966b722aa392894a744b9372752942cb44a65aa908ca049d9a854a14b328653152668a8a2d2652252a192bc60e54c7c9529d17ab91f25495e275425997aff7ea2c2cc5121cbd5684396d1f10ef51f278af49088d22a5ba865357608b32524a64659aa4b722aa3166167493d44ea84c611a50a74b91430d3c50e5e81a50ea1142b394b064a3e43e50a1f3455097a9d2e44d475509195ebfdfa9b)
(k 9 15 0x46c8c1533760a843e4b97e96e2dd9a51952bf0fd4ea6e5c898bf5ff193c4304fd28e461727fbf4a38c84b55f4d49491a8c49e2a48e4ac1789ac41de246478c1c78a8cfd2f9071e2b7418632f424c1c54adc98a1a628711e57aa3172fd5fa2c2e5fa5b92324af160a6c30536455521724fb04a913621d8aa484c53afd7ca524849d24a8aca552a19187ea6e949feaf222579429d06f2be525c850cfd91a9a514a5fea98c8ff2660ee2fa2c9b9b9074d0a34f8a927b1957c8c4dca48a8ff5363250d15918ff1bc832864fd43459372392892a0ea113752eaeb30b3a2d0e537178ab43f4b7a58874a51a1524ea7caf28e320af2f53ea315e17a9f2bcab9fd82252af5bd2de248cf12467897ea326e5fdac1fa9d3c67e7f8a109248c6492bc55e3c529444fd5fd2cf6152ad20e2a5424951146854a74b97ec8c2e67e2f4b94dd3e4dc28e2b295792112efd7fc6448515579032bd6e28c772845b946af9289f24a24652af83bc47ea0e2a56e55c4ec44f5284838f127546bd4f8f1274a9454549eab713afd3aafd163044fc8c949ff19146284bd274b97eafd3747))))
(br 129
(k 7 11 0x11f25c24af12fe0e8b18a5b8f63597e0c997c343f85ba34f148a7325598911291933954ab459ade3f4b1e20c52fa5cc912f92bc4514ee314be18a54abcd72383aec4bc788f197c969e5f878922c11420ceff435e2ad9b85ba4448d4282ab63e9b)
(br 145
(k 9 15 0x54c4482a1e415110c15c8c17fd0d3e9b0a950878972bb1fa9f2a25dbfe0a2ecb4a8a9f8885da7cff87a9c19a8d2a6222b4949e2913f60a22c9b87acc3aa2a3f48aa8d3e0674e9469b22e1ebf14e4f9435785d828abcbd9cc84917f94610a28cbd5298b3926e94b36222fc8297ab917e1664d9767519a5dc15420751eeb6b30f6bf1163dd0d5e2fc4dd0d7aff7ec642fca1a6e2a26d0f28698c15822fc5fa345ca1e2e53e5fa6c13ebfb39295090f5990f2bc9f21e518f6bfa1aa44e59a54b1622f509caa55a2a44fa3582145579527715a64a72b37e85e94582a7d4624446a324c5454e5fa24552ad146515fac93d8a1a7cad10f538b346b042e4975994efd09d2a55a234a96089c992a70a960a7dfa6b09d2a55a60853a75fa7ba58ff28a9c9dc4bacc548ff2e5829f4dc7c7a8bfa2857d14ee3344fa74578ee27446b04cd4fd14979275155e28a7526aa2a5b052f53ef1358359066f083409e2af1fa548a93f4eabf172388789c4d641a7c7e8a6c9de22bcf1a2ab50f25a9a94d4d55a09f41a14772bcbd9c89cbf4a49728d0ad2f53e712727cb168a4e5eb5b4589728aa709d7aa8aaf0be43d2e143453c55e8b0a1d268a18b45579dc3d572314389e4a12925ca368a0e25f0c5a29dc2368a6b78a7d7707)
(k 8 12 0x56a2c4455e7b1822b4518ff7eb24f60a586973190c10b960d2d3e2a454972c156c142a6be3f696c935c7cad84bc78b26b6973b84365e972bd06232af35850abc4e6b6970a1979714153e415373d55e8318a26ea49f4a1ac9ea41c3d1707286879927e84fb356e1075493a415469f1fa83b24d63f48cc1c579074355283286295070f12921a94aa4f1839fac93d887a3286adc2e632fd0274cd98dc53e494f587c44789526692515278ca519a382f53b5912d54bd61f0745afc2b63e7884fb057223e4fcdc27d830513ebf8892912e5fa7428e627c91f4bae4f18c84452f1917305146bf13e5697af18683d6723c64a0cd8cca4b917a9d88a94446322e63ef90a114286ade4a4dd1f4fb061e9b)))))))
(br 93
(br 137
(br 91
(k 9 15 0x22a60becc91927d8f9454de27d3c509f664abc83c3c8a982668fb4b4691434129b533e52254e9e324a13eca6d4d5e4961e65153193475783d9268ca5b2ba78a993e5f2423c9321f6524a46b32a5c4585f4fc6494a622a7294c4befb14e3589f40cbec9af83d4f645a9c9b87c6c5354b4893129b418a8488fb4d9088890b3124eaf2534f7d8a391b9dc85254a61f0d0cd928cd4c6ae455222bea10932be9a8323697908469064bcad317e89da6c8387898c8498d151509910a9590890a0d521ec8348d342767d4b82152e7d95bf592ff0870da919f85155a09f8bb15234d4b93b0d24895f438a8264ad438509270748cfc48875255269f0992469aff988ad286a6a0e750f9a1a0e2b69a6510e488bd15a32abd171522a98a8683a565245448a9ac505f8d89183a565a1fe9fced0324c2a6768b9474cc8454836a2c834c8a726c5f194579bc1a58a8348d349d92620d5e81a1e4af1)
(br 79
(k 9 15 0x28454bc442afc2fe2a78be44b4c54357e42d4248de25f0852751a788f133acc19ac5508a3bfd7e789ec4697e18b2378a8c25d8a1357cc3c90a1e22aa1abc64ea2cc973c425d0b1932492be57a3ec87a9c579423edea9697d331b0bf9391a54862d143dc95270b92dc64a295711b454c8c5274f72366817e4bb35321eca33ca041ecb651a74b99690d07d5f91a4ba764311172466363148d2fe8a18b3114325788f12fe162e42fca19e4e26291b452322a64a96bc64707222455254c6ae117a4c9511263572d8b93fc4852555dfe5c9d6821c483a22c510a3b8f6bf2849081de8a7fd264a2e6228d91893c551111a2153626e2b3113a8dc85f628723081a1a373507b54936a18f512e3c97b358dc8408d5cc8c3dbfe9221cbda0c961e0b995c55311526287722e9b46c95e2c11234b4968cafb285321666291a50c8df218b23649171f62cc3e8bf3150a642aa62142993e94d2cd23191222447d4cb26a6464a10c51f4bec93ec4b966232752f4ee0a18c9d44b52e328af6493131542992fd4e36192469dc4b92a25d66af0934699291232328995f81d6a71914754d5e994b8af24c83a15927d4e91919ca490e4c9ec508a14c97b1b24a9184ca8462a920598c91a854cafe63577f92325b171239899422e7724d1b250fb1517e468a34ba5572fd)
(k 9 17 0x1233ed1641a64c91365187e8b351a0d32bf0bd2c50b8a8f17c85f88195ef17c88d3e450a86af1433168a4c4a136afc8ba8e4624251afe169992a36274b91258cbe4648bf2bd3a5cc2c8c9f21f4af2f457a653a17f2545457a6573237e9bc88a0e7e8cd53866a9e1e3341827ea64fa6695c66a057e4a4f12742f5924c8bd266a6264515353bb253afd1323253a1669978aa47e8f15eb155e1e2cd096a1a995084ebf5924b5e2af19a608998689978afe167b0f1839823c55a1731932488bec838a72ce4af14c885a53191fafb1fac924a83bc4be22b193c428d3a5c8c58c881be5e3251923e44297a146f93bd7d6f4e92d1dd72fd37891b2478a16264ad91856bc4c9599834319230525789ec4b87ec8d9218b2342de307579433f494c1c8a85ca34f13164a08da2a5a549e2b31e2c5838f97e8f91457ca748aa827cae48aa4af1a1c8e1e8715a2b5522352e3242630785bc48d9fa972f878ab43e572fd15f7ea5cde11541d52f1324458f1325670b0c959a871757840d0c889829b0b9838572e5828d1fa28d079d8b11fa3e582839469d146b9a6850d3a78c84a33f5330b2623c5f25988588957609fa1f4b951c5d7e9302ccd3218c8b31ee1e78867136379261668d3c50e22c935fd5c2be322a5e2878235428b19b2b1192a4f13495eb35f9ed322fc971e287141236ae11b2578a4c5f9324951a7b6088b24c7b192b3098d4cf94c9923e51a3c459c3cc93da9c4858a315e226529252265f335878af24ca9af632978d83e50a8d1f21ed32a11253d85986f1ed43357ca830f1532a67b24e7a17a49a5e562849398c6420c6f29255d420fb47579ed3212e7b55d3149afc438a13393b4f4f62165607d4592e59a15150fa1ed22c590b25faff)))
(br 125
(br 92
(k 8 13 0xfd82ac4af236f50a35f8fd1234cabc4792e60bd4df170889154e52d7aa3c598e6af4c860abcf537c2c8894649d2d7e836c44fd468a33f5621473f222819437aa3c7eabe462b4fd06d398fd17c6d41a3c39907072cc889eaa3858858c626e069515e2649b81a234528a12299669117ec165e871152554625c5f7e8a312a82bf4b63f44d9fb453055e3051520a8abf425cfa4e8f23f448d36c146d162244448d4148c1c5053993a8ca08eac17aa7c3f63612a8293f54e2b311fb2b20e7ec9e162a68f17ea3272fd12d7eacc5194f7ea5c829ea13f5f273671ea98d862ac18b883a5498c1438883995fa25cb323d1a4dd165e93)
(k 9 16 0x25e9311b429829f0752b9e2b70bf27d0a990de3c56e4443a90a82c0e5e8322e28c4fa1697a64c14091e22ac19493a305e34916e2dcbe4f97e95083378bd206b74793e17a81cbc9311eb70ee3892a9f4b89f1c423d6e83608b723686a7c4be5241d0b4be1abd2464fe5e8592b5b91b4fcb49790d5bc0cbf2712e83a2a608932144aa6449b044350643606b7368979155bca43065f0d908835251b7e82de069510d5ba0d22246991829f2dc48d2f6085bc5c83c8c3f5672f4cd244991b14959cbca4a0e1fa7d4cc8d3e13e7d54c97c0d6e5f0fd49881cbc25e2e97d4d6e83a2abc8c8fd5892f46c8cbf53223c990714b91eb18b84cabe161e28cc1cfd2c44be8a78a650e1e31946c8ba5e23cda0e32fa2c4442a8a4c60a42e2ac102cd17a4cbcaf408b3465174791926636fd4989540c2fa4c22b534188acad5345d261695165f11456068f25af15bb34132c111a58c6c4fca2a7e8f8894583a1e4643caf1314aa3c438a94996213b4513b2146c4420d3254d26c18b823c2fa7647111462156657c59c3c2a498b250a51d534ca44a32fc6c598b3488a305f1c5234591c1c488654289ca631b4ad272f883a1e86d04e2c14f8499b491262c113991a5a20f2d389154b50761051d260e5248acc62221c25a91d85532f906999ca7424c9f265821069902fa7d3220d0e60a4493a8e730d8591541c2a65f2be2a5709b3886d25d2a40c5b527532fc6c49cfa3247d21c9b388a340d532f85f22eaf43d070d06096ca99b52609125d1d538190b183171824acbf5341a3d6ef5))
(br 149
(br 92
(k 8 13 0x49532f124a83a2b2315a4c9830513260a0e456870f21e82992fd06f2fdfa125589bd1e24a32a0afd45c5f88f37c2d32286516468f2cc48d1e59bf487c1d0e43c5b0b69941c9390598bf53f2d0f14797e495057f883b24f110b4c95a60c14979fe26ca92351f2343c0c246792c491a361e8290f8d887a74cd4a49194342e1f394c88591e87a1c91a1e9f8381e61e9f60bd45993e20a5b479073057e2fc41d7e2b5e2711f28395a45cbf415828d22a3060a3057e9ba2856a0cb31829f1193891a56a5d2222ebf1174b90b45d7f2d08f7ca4a2632f8ac641f48f8a8ff598b38c837cbd0b98c15fa93)
(br 127
(k 8 13 0x334f12dc86a0ac103351b2309966afea2545e32524a46d9230462c9646305257891b2dcf1252c182d14648834c8bd4788caf47aa653e4656e3e49192325d66bd192f58b91932491d4450a06f154882adc4bacc4655a4156e8349a445b94e2a5825991941482a32ad0929b54d8c836c943dd360ab7418f1136628835bc14348fa21482aca8349c652e13654c1454b144297a29e5ead1362a54e46b064624682b057f2112e7ca4a4e45fbe42454ec1a985e9ea8f1053ecbcad850aa6a32591847af4f52a2a988ca14c5416b617c63285532f17a7ac6cad87aa34a15497f2559c3c8299241441506c9062d4d2e23264b15f29891904f92f534cc142a8fac959d250a19c7b17e609f2732329881a633177ca0c496325143d93f4982acc152c54f93d515924cc8d4248c25d6623e47175e82ccf9b2c6454d6698c1526fd)
(k 9 16 0x20e87105869054648cc367eb710d5b84367eb7539bc648bd216c93790e20d032a65092f2d2a719283055ba3c53a0e2f8bd24d824ba7c43899126ad304de465055b8872dc934782dd42255271914929e8a7e94547c1481926f19786f25e5b2367e9828d07e9d4bea1182f14f9573f57e9b2165b91541ca7105418f141582414f183a1c46652b79f919414f108317e0a8c9238392346dfa972dc2dc8d329194e8a1143819429978a9e5e45c4be0e8bbc47e858a0d0e234fd4985b25c835bc145e90e20d6e25ea9d5c20ea6fd49c642f4fa9685ebc441e8a7ea350f23478970978d9fb1923629ea6515532d85f4bc14304fda987cc5d051424951b07a2c8c415254c9056092542c3ea5b2383bc53e28a949e29910b24b1749915133054fb044fc1c34a3245d195093246526fd5f85398c469fa9792e5f94e7b11e83a462c446d24f917af1a1966871172f6725b4a77c94345c305364958b2354e9241cc11e2b316660d4eb29f1073e48d39a3611539a3ea64a496d4d06b787b342a56e4c88bc6d2e23c4793ec113f079189c9530d153a5c551b08f3688f27d23076485bca429c2fa0d6f0d18241d0d28ac9505223050d46e429f25a48d9a608c95052948820d22b73068a8f8294345c3149b608c509f39a360f2320e41e86b722e272835bc351b09f608c15bd4e1ef5)))
(br 131
(k 9 14 0x12eaf10f45adc3d6be2e4a192559b34234792ce1ef5a3a7c11abf1e2879d85ca5cc908392bc65e25c8312e4ed068f21ac924a27725a299af15bc0c2e45c9b459a451e2cc48a4d5e27c27ca7431ea578913f57293097ae4f14393e284c957ace961dc464f143cfc3c59a27e59a1d732f08ca0a78895969a4935c92d415ea8f25a4e9724661a414932dd22415faaf4187a99a7b24c27e4efd13e4b5057aa8d7f0b0b912d4cbd51e5f95e252a2afc43d4e40c1553282ac47eaf51e5fb34548f109178b258a585fa2c49966864c6c54ca5ea4bcad9f2fd3168aaf3d9451063c54e59b344c52551606b917a7a8f5192b93b8cd3d566236068f20a1dcb3a28b36681668da2d25eb0f0c5a297223d06172b34b93b515e23f4c549cf564abd0e28cfd0919695b9ac9c286622842fa4f2d48a1e46cb97eb349c9395c969287398dbd4a1ab63d4f14ca7215e93972631727113a669728da482688d4297acd142af0ea1a4439dd1ab97cd153f23)
(br 95
(k 8 13 0x2e4ff262938af90c2d230a9153492e6464850b498858ff29e473148532f519a336162430b868a354cb102668a8f4a6867b11e24f4950d3a50d729f0a39384ca74a1ae6470b7ac444e9274c572214c54f417d0b317fbf43e446b06861834323d3624c4cbe46688f4d9728d28a5cac62e49c53d1f3b7f89b0a34dbe42e4d23344dbd4b9468b97c9bc669453d4b3579ec478319366d2cd1a0ae31d15f24c48b22a7ea1f672b6b33dbfc7e9455784cd15ea1b4fd23d7222c670a8c5cb32ba3c599edfeb11fa58422e69a489d4cd159a2743c933457a830623451fb31286f55c90f262514f52cd4210f2cd1b494650b577fa7e464b4af152f508f2cd5e22a2cd6196a65ea66a7436a425195f0d1473a87b9d9234cbfc8689f24d0d51891947474ec1b62a60d3d1e22a7ebe44c9b43793e1d526c1a1ae61725)
(br 89
(k 8 13 0x56c8329c8892f22b0ba7ae482a167e85ca4c5389143eb69f8db344884895217d0a99978a112f23d57ada14bd7e92f858af13e53a84bd14e2f52f4f8dbfc2f84c942829931b5789f20a9310597c0c416630b5c9037fc342468f04cc6cf191a7d1a10b2350848cfd4fa84f157885a0c264c1438fd246c14f90b1faa2c8d1e8d5c846c5d0304794542a353f23236235730b6684694f50c6c46de30313e3d8a9479454e427c87ab88d47c5c46942a9adc8dff2512d8b8971ff0513e7fb24469fe4d4f64f446ce45cd0d3f0f8d892a3705324968a113e43a364b0f858c125223cff46c9443d822a4274b987a364a23446a7446ae62215e7b0c96289946a7e364e446a7225c8d9893111b3942c6c4bb05ff5b2525c846ae4834784893a99284c911ab94f84ca84c957d0e46f5)
(k 9 14 0x32483041b060b0313f2316e3d9828c88323278a1f1521ec1162a2c8e4aaf04a5831b8290378a1e13f1428b3da64514f6b1236a2a7e4610e20e4f238cb3412f49c55e287a0a42c8183891b1749bc485c3c418de468a49e416c868d4f90523563239290b2163b9266f1f2334879e62ab18cae42de2a2661642d156488592616d6e9521683092c0d067b17240d1741b060a23613f0b92b0492c561e2a439a343d93e22a992a5421cc3daa5920daa93351a95145a48524e70f1b4a346992710f26491ab90879f86f45a2e8391bd48b9175191949816e8324df244663198583fe4af18184c91941481bc56e6f21642e0a127177890b5ca3c1170b8ca0a45c5c8b723e630b788f18789891b92a853f15216334b913f1b8c8b716e6f11792a3de22e50d87be446c97ca64a4192f13ecd2357245d2f09311ab781c95e20b985c948593ef587b044795e10f0f3e44795f171493e51a50a7e8a8c92f10e8b9728f122285fa46c46ae5829f98815d32af0de389728f1421e4a160a7deb23a1a6c8b9272bc5ebfd0f21f0d20a87bd6a62dc3d4de87c5d4608d47ae445511414ce27c8d8bb343c4b982a2227e2f3108d0c6f98b862952a14f9052857aff10e264c68b8a13153e46e4e19a7ea844fc46620c631592af0c68da4a7ea8427e7223c4ca84c597af5ff1915e4f9fe445420c923636ff98898c6d8af59180c54c96e88c6487bd4c7530f5648f11eac93190f51c5c3c50f518f13047b23278adc9c9fa7ab25070b12578c0e9e1724459a8d11b669730f15e6685bb36525cc142be2e8196ef11721ed5e12f4895e6d1225155e5cb060a2e4af78a1f0d06d09991abd2226e622632342c9f5c8a9adc1bd325b8da21f1b3c4f70b09f889693f64f2366c6686a7)))))))
(br 125
(k 8 12 0x45d0b0a985a2c8598283acc669ea5e8cd2a4c1529ec3d4cd13354ae454c4d1659adc7e824d3a54c1c1c526c1528a4c5485c1c8aa324aadc2551efd66845d0b52b04fd18240d16b709d839fa29482a2a7560a4d732b0a3889fa4845993a5cc44fd858a928d1325af512d599e2cd0a944d1622d46b95bc3c292853158211588a8cc12541128cd354727528fd13a788fd87a8c3c5829b1822334d13a429531151a96262647905f4c9490a32fa660e9d20e4cd2188aa499a1e9089d51b05ea12651493888bd24dfa9d20e4ce227eaa499a62469330eb3122a4c60b2b49b0448e2a3f65a9888bcb48ba233117a7ac8ec228f2d1ea499075ec9c5ec8cde5154d5049fa8b171457ec8e3ea35ca7c09936a9b155c9520b72fca4a922a28e4c61642e771551ae43d87f49abe0e24c89917a2abc2929d8aae5fac9)
(br 133
(k 9 14 0x25622a98ae59ab7111304fd2dd063f46096e838b8fd2dd1619b1112388bd4478ae4e9727fc961e484a9334b71fe5c93a66bf47f905455e25c8a140d4a2e56ec1958f5173111fe5cbf41113cadd7278b343fc9192599cc513509132673188850e4a526470f19a4150b337ab053e9b08aa0ab97e8465254c666b73f59a4952145d0519a5c9fa24acd2e66771608a517252a3c5297307172fd115508f14d8850fa757f878a64f9528a528325455055cb043c45cc15820feb95b8ff2e5facd9587eae4af64a4c4d91113252c1c4fbf6263f5fe7a83ba64789ec529e2b71fa1172b5bbfc92a5a6492587bd55227c22a78cacfa88c4c3a93e87bfc3f87fc961ef560890af43fe42990f53dc3c8a8f5968ff7eb255e17a49cac2de567f1fefd2224dcff92c3d9ab313a869e24d95e455720d2b95b89d304a913a4661a851414650a57c549da5af15292522292bd61e10a8aa74f117aa51e28a8a93c5158986f93ae42f4998a98225a994e95249d155cbd53e11583bd4788264db2d8a8f125a98c560e7eae592a3)
(k 9 15 0x2dc5b0b95ba2c7b27641d253f5323f57a17a9da527b21a789ea1a5728b5bc3c47cc5528f143cfa5c88692578a94789f4b9b58c529a5e9f4868fa1f57ab945a7c259163d95e3c44fc54fd22a7ea2d72c90fd1faff2dd1652c758b82b98c8b04c95cc6c13f4319161ec949f24c91a636089aa6431af5faff182252ff3c4c645ade1e3148b9727fbf43fcf649b0452d412e582b7958b73f45b8b73cae4f1222454b97eaa4788e23c4f6408ce3c449a34f22924cbfc8122ef142b053e9b07ec3cc93d81fb254fa6e620da4961e7b1fa1fa733d90f10b11304fd4da7d9a43cc909d455464da7c649155199a609527b7a887a6c8b152669ec1ec9b4fb0411f414fa579ec8b64bf5fe1824650acd0810f18ca159a1e2a5519ec7e9829b16e518b745860952368ff4b08ca153e27de2a33dd1c334c14089b4f892bc5295b8b722c609522655e24a7eaa5167b7fc3c1fe7aaa4f1458af28e0e116ff7eb262622ec12941ed52274a983822e933ea75fa4356e2dc9313e4996e9b60c4c78850d45215490f069a6c856e2927cd1521082c84faa97e8f91ec43d0ab7087986929f085a0a0a78a4c909057ea1e8d60bfc7f8414d3494653e45d26545195e8a12a424a7e0e21f5921e8ad24f91057fa2e93608a4a327ca7c509263e57aff7e94917af920a41487d045ebe68a25b15466a68f23246a928f8615eca44168a87bfd6ecd95acc26d3a5499a3351e2760e55c52c85821574db064633448d32a9019d213e54a4698d364147549b05fe26cb93fc7f90d4947fc868226cff2e60ac111f496822360acd5b83d65a1c62a930b9518f51214c5fe3e9731345add9303)))))
(br 97
(br 127
(br 96
(br 130
(k 8 14 0x41d250bb2b63687a067ac4d311f7211438da1e90c0440d15a09e229caf909270fe57c6d2124ef14f88da9d430fe50d4f418792140c8d91378a7c928a7a1899d06270f0af97945938ab2bcb726e6701b4a24284b31034ccd6a1967699288d91b13733a8c953580887cdc80acc46e031f12e5bcac97bec87a0228b2795a9e4249d1b2371f237251f76315e538af29cd2ad1428f89729e072b1363f83da564dc0d4f0f107509361428553aee82a905dda64a5860643d274d60255c8fc5447d1afd1fb039885dc4c8fc548393325e3f1b43c46a4e11f0f2454e2352e21e8d256755bc0e82b921e29d764dd07297133ed5e2370121e559173721e1438d9de029b11545a365dc1cb3c4eae2ba20345598b725e571b8f84994f372ae26ca72eea2a5c4c5054b48c7c2a52e538972aa26e968d5bcae0729)
(br 102
(k 8 15 0x9f1014795547d4e2031b59a5c548a9a4a524552124e81923299ba844f92e235274051e49d4e206a722a90bd47aa0693cac57a064b94e1531d11b9aa7cef1312e2a49f3b87729e4f1fa08a92662851f46c8447c0c47c7f4787f539033bc9e6eab0ab1fa5da852e157430c62acfe5dcad1e2dc8da56975985ed5543244852565ea3c8992795a5c4787f4e922ab089319522a642256632ae9294a854f0f12e1fa177494de6b0f4748ec9d1e4d55323b27538525fb354a60e142a5112468b35bca62608da287752ca60243cbb0ab878ab4f8509a577490af3195739095c3d03338a15dca64af1127579278f87c90fa4a72a523e5150fa49d63a21ea912e5993747be43d459abe6f3916e9391f49cfe49e1e49d77498a8a12dc524bd9788f9eaab9c949a6a5e42fb)
(k 9 14 0x42a2a8091b1570f7aa6c2acee5b8fd4bc7c87a3a8a9153f63e2730346d0f7a90f1eb1b80a9c4761e203453d63619c939529713e31ade2afb115819398791b2ed0b1dc2da9c95a0e6b78887c75f6454fd07749e82a4a84fb2368abc69a292a121efb21687a72f10a7918a7879e27d9e57a2568aa0e7dbc6532f12b818bd2bc2ed3659a5c256a950a9e462cc81a9c47d2e8d14f270a747d378194f14b1f8d9dd564945bcad370f210b254ad42a70a75092e25d1ab38793749c49ca99babc49e7223e7554a9223e7aaacbd3ca5c2351baf949a6a52b77dc8426d2e1ec8b42d5e456062bca71369715e144752f52efd9184bc7c2a4eeaf15e4b8971764b8fe99bd573150a94f846a7d42578bb25c3babe46fd09729e8303558972ec4747a9e52e3d56f1b7d8bd1421e57a571423eca15599c59abc2ed36b712b4bea23d68225ef52f66a55e522eca12ccfba48bd2ac5ea84fb3ca5c40d5622454a154224b032f42acce16c6354a8452c85a497b433ca9e1e12b2b49594b4ce0256d365255d038ea94578a17c8799884daec4bd77490772cd5e26d775794d142ed2e2ec42a7c2ecfa5096697ab9334dd295e897a6ea926ef94a55e22c99a7c3f95ead1faa1c3c9995798aee931521e284ea48e9a55850c3c87c0d4e28499c0c9f11abb1670f5b82de9a2d9ac44a9c27cb6559dc4090ab357c95e313)))
(br 126
(br 87
(k 8 14 0x1490b155ce49c8f6c92464147ba1a9c7890b64a0a414c953acca49232cd5248cb3648abc8df2bf0a1916bf2cc9789a4a9deae27abf939762ed4e48cb328659a9e37191f217f49157392375f64825d2a53ce646157498284ad5c25e7b1b8cc7c5f8aba0892a3f49828c924ebf05fd264ef18583baac53632cd2a6a0a6b058d93349c8c8812c4a925672cd26a4e5195ecbc58cd64587749d5624e6b20d77672330591c1c2cc91a66f9326820ab35d054d8c89f859a9e87251568294351e1f351e2177193269a2eca9166ad292c982cbc55e0e56cbb4b93f53c8ed219c45a37072dc5d88b2ee4697a9947106b725c5967e51e0632566a79e93346cab156495e246e33470f978a3291abe2a5571d166485e22ce0a42c8b91ab455a4a2ac8b82897246913a86b42c8b42b24ef13)
(br 93
(k 8 12 0x9199c87adc8dc6491a368c92381a9c47a4e23282a462c4cd7ca3cce4c4f95b878a0b031f2bd1f2a10a191aa54e48d190d25cc1432542819f44ea4d2f2b1425e8f90ab5097cce0ce1429d19d074f12314262a7d0a0a23aa0aa13397d2e25d0f414418d6c9106788592a60a931370303ad3d2e41827d2e5f8da856e2327ca84a90675097a9f067a390f29af1a7c0d4f132322c59226749828f11064bc152632491c642ad6213e6722e26f914d9799a27c9d22e264ad3382d254246c9cc8c9ca3282c9c5095641a9c55a7c4650a10250b34b133895232b14ea5d7b07)
(br 102
(k 8 12 0x82ac4a4a32a1286838ee28483a56bd33aac0ee955582ad2b47916675086707b3b8ce8b54afc2b8ee1425497a5f3e4ce0bd8d99c508852857a8b83a7c2cd224156243d2a16641c144a916bf54adc3c4ab3e6560b60c769524cea113992a3295af61e2331f8d9130f208589a56a133d24878a4cae0aa9256f981a9c8d882a7291ccd1b8382449f8cc6e3e1427b46d2305724d1f2f636459569f89824e8da9d8a59a4c8c89099e92a1266a5a371f11b5991e2328f232a133af65697)
(k 9 16 0x2cc2850333c4c89c1c2f4ce2f60e8f12b3e481cc64e0be22df2a12f498c0cce17299a2e0ebf25e90a265f8958c66750855663270feb95e8aa99c97c9433c4cbf81a9c95881a9c5ca1e5089ea42a7818b94857b2b2568dc1cf22e4c90a750992263032f5732b828a12cc99a6c81cac5097b231052f636458bd55a7e26173332661925cccd3f130c523c8ca157a19c3aa75432b5fa5c8c85b92f2b82887accbf1665fc644b859c6c6497e8b17e4d9670f42c4c828c54b899a2d7f07ab8a2a6b0744c1a6d32521e8d843d66b7082c3ccea725e5614e8d99c3ba2c3aa0a5b875414ce978991b22c8da5682a5e0f412168d91b25e5622c3aa5e27210bf288a7879072fd1641cb3166b78d89d31429cf626cbf2829e92713339d43da552f1950820aa79f853c3d6621e8e86782a852f2b0671dcb74583394e9d0ce5ba2c53cfcb38789d18a6718a9f4bc4c4cd2b4b91913389bc4bf256286670545c1e924145bacc91966bf05facd6e3c50f414b320b2313d82d354e16690a930524219e92c54bcac0d62d8f68a966751934d059cae83055389321e7b22c8785745acd6e1216299c7b4bc4e061fc2de2a91c0c23a753d96e970a7938a7819191ed2e9d20a1234d4f44ae9a3167a978cc6e3ea9))))
(br 102
(br 91
(k 9 14 0x9cc545f88978c944f53942c649291bb0915a58bf1e487c650b410952a55f1d2d2a4a7215efb3c6428a82ceae8547e320fb54c6d1509bd5d265784aabe7242c647887dd0552a4a323ee731db89d48a9615243ed6147e82a98e8af1418dc7c52a163214b192327dc54f51ea8fd0672254879f622d7ea91f6215e25fa942cd1f9ca5cc64552149457a3e42a4b190a72ce1e788932bdf73928d7c5da4e4855e15cbb24c246371f4b93349c90c0d7e24248a027ac6c5289cc852aaf7d842a0691089a068d9a64a4067221427cd2af8ca95e34d1578d8b32bc92c0e1e40c892069116657901a4a06a57888199c40d528b5fca42072511558d24f25a5011014acfb97a9b2113e87a5624a99c4cfbb4d0422d3e4ce0227f219592b87d251223e7da572104bc6e3e918c89715e8910353a4440caf2491f123039290f4ad0aa59489720ca491b52d1fa0974a489340d1fa09c493a3647ec6808f540e574d28640d668fc955305)
(k 9 14 0x2aeaf246bb4cd15116295565da572717629d2719e570f0bb3c9e22ac93aee9223433b1653031393b88c9f2772cd3e18b132331f0bd47e32fb10f62a724d5f247c938cacd2e43d0511f4692343d8b293e46294212e918fc654e414f10f15e880bee3e235eb3928681a5680853c15ea0b348c163f29141558f5879e21573549df6f913e8097614d80a5c5289759d5c1f5014bc7d221c4f925cb32bd5787c651f1b10554a16246322bcbb7d846ca47a91b390af0a94b91af511a8f0a746a16530527ea689727cbb9a84ba1425ceebd1564e52f1f48c6412f358c8af9cbee363ed1f25224632a117692a027ca522463248c48c6672bd1253692928b1d2eca2c0492246ab464fb9cabc465398f846557395e9c494a0a12e27d76918ca164e4cc49d3312f575292753a142ee4a2ecaa84b97757a6a46320f69722cab99c47aee52a111e5393523642c652e10680c9c851c5164d576bd0d685976252c5a2abde307))
(br 120
(k 9 15 0x11354a6cfb2cc770484b3a3c4ceeaf166958797d90f244c9091325674f2240fa9ea6319316ae9f89a5c43cf24ac959231381a9c5eaae819014ac5ebee5e17a57c060a24ca117293c0c2866681afc40d4e40c3e46d33a867a29e0abb1165da0623685236c59e88dd0e0a5fabe4a8f0fb2cd0a499425e8754144dc8dc4d427dc555255d2717a429e49390a50925819772f4151e21e8daa490a2631492c8d530318a54891aa656122c58997abb5391b42c90c6480a4ab324a8090559882a947b53d0c14e79414f60a27985cdc3e4a593897a43659bbec0d767338832ce6e2447f42c244f6a93b891d0cc553c4d5ead17a284bd9385ea7e663ed332f52e27c972324669a94a848a98a9aa32bd5d8939acbb14d8cbec8ac2c7dd155e22c9f93ebb0c5508f2389193150a9724a2531513f5498b25488a695659c95293168aaf8991b22ca715b49e5631471216662ab352f636972ae62a468dabc2458a2bd5228aa4a851abb82889d144ae8a1428b214db270a14e8509ed2e0bd5ca74a945ccd7f072367d846d8b133ed0a267130f2fb46d4226d1b8188d2167d9fc93a66a5a2c8aa0a1acfb3aa4c858838f6ad0d6c943e863250f46d6646df68512e52d0b3ee1e12f138da845f91b5994d2cd1b22e2703548a9131316267dab4469525689b62c0c92a0e0eb2f7d8498f71b126790f64191a3a99e26a15d90b1154be173741c9b8752167a535299796714a774de42fb1061dd2224a8924542244a686b92a258a20c4f9e4a10832ea455a1dc832966b5294b1427d8fb24592771926b42c4d5eb7)
(k 9 13 0x49cc526f0b10547a271b10b9b890a844eb263e284c989ab4123053263e43c22d22c989adc4154e5f864d3523454414eeb321e2468acbc3cd351b8289523592a75684bc144ba84c9045c4d927714d8288d64929414495619bc541ce5664d3542a710b22e1e4ad3709122e9b2f44cb16488b4ac95c6e0ab30979594d454b345afd6ea912b29f131eafb4b84e4a254cfd233e54e40458a752517a42ce51e2ae50a74af03caf4af9192b7ca9d5a44c97a72fb1394784e50a512a54f3f0859cbe56e21e8d81d646a992887a46ad90a9c41487a46a953887ce51e43c90c156f2b087a0aa756817e42c94156f138189299c9711ba9adc909032f65e20a7ac6eb6a70fa5082a606a756898c644bd293ea63051314a89f42b24a6a8a40c9fb488c9927525f4da9a856f130f549c3d50a978d9271397ac6d6efb21689885a66b144c8564848c4e321579ac6c2dca9a4cce0a0852a67f057dc1e2abb)))))
(br 135
(br 96
(k 8 13 0xbb10315cce2ad76cd10337a3ea32260f2bd51851cb4524f15ecbcce2f51f17a570ea559fc2ac5742cba2ac85af4f2679b8a110631a14292a347906bd9385ea3ea383a7c4a4bd97a861fd521e4cd858fd83847c0c5091241a7e4eaf1363f9064787ac4ca30f544952cd19a518fea510b5f318a52847f0b959a7c8319a8f3a841a849b02ba15364f11a44a8e52b710625f292ae9225a8e89fa3bf45dcbe260fd5091e484f5419d44688f3a8757aaac979fabd3c865454f528eab1568f92932a3420729b690393a943e9fa1f4814daf5464ad2727296d4c96d1c505594e63e2a5ea7512f939fabd07988a4e41d11549fa2bcf59caad9a97)
(br 93
(k 8 13 0x889fa93888972a323d0e3c48f4a4509364e52a479456f1522219a96a55138da4e4450e21a78a1d295bbe44a8bd4a4fa5b91e3890d4a50a3d425af97a9c494a16361724289fcbc4a50b47819eaa31624a52a25295215f22562ab79c847a744a50b1912942b1494ade2246c11ebd349732d29e4bea6af1452e65e47a745793b157ea5c1b494cad6e0c6951354a8bd4297d3e0bea30f59a9627104ea0d7a25652854b8a1a8cb9254ad252514f22e65a7107acd4fa19a54cfc791732d38832c35294297c3895a83438bd4fd0310e2f4e246a149aa5a93a3a0e32d7aac47e8f1244789e66a3d4fd5881e4e2bd21a8710e4aca50b59093a86f95251996a722932b2333f9ab342f50625935214a610a2f66a71256fd2fcbd1f07)
(k 9 13 0x59d452d5cadc8a95a2e56f3904e9ed2e5b84e946972dcff110711e49528cb14b97e4b53917f298fc1c2dcc50732b652a91526295f5bce63e49c93a8c7cadc5ba7e59cbc9b96f113fabc3390e5b8bd2ac4d57ab946c465564d4952f5733f4b8a490e4bcd5278a9392544ed248197ab9282a3a6a572731f8382ad7e671155588ad153a47cb3223155ca1c273155cadc10a9da4a062ae5a0be9f0e6bf26a878fc1c47cf25c838c7c6292b2d55862c4496a229ac7e3647ca14ea5d521667f20e59a368ea2220f49a9c7d0b57bf4338bf4e89f5187ecd52e818bf23c4391ea32364d5fa975e887163a4a066717e41c819f50e9d10ea30a39789d7ea3697428b72fc8d9fa9708593a3a94a8c5f842ce51b1425ebf52e26aa125241e6abd24e94a368551d1cae3f45ba5e475fb0316610ead9b9153e64e5babcfe25e1278ad25faa11157eaf497a7e59abe16f104e8aebd2ac2a4c5a2a1e2219c284a9a29e2877e855c447ec9c51485cde222cdfa87578f127f392723d4e2232bd42c6c7c8f246c5268e9d2ad5211ba395e3226e872ad8b110c5508f12ac95a3e733c9471571f9f91f5791f8dbf52e26f1d4d4518a125a5b6328525a5266a4d52d8caf5034791d10b390ab3890b2d25a8dcd49c9e28dc652f47135a984667e9ad65394a81e57a8f079274af479d6931f83859a1c968f257a3c889ea12d31be4ae1d4638fc6c2960657bc56ecd)))
(br 131
(br 126
(k 8 13 0x2b6a3dec499cc4c44b6b273a3c645153156448b350539c7c2e66212f49ae6320beb1a7cc92e4988cd9cc2e3ea30a15f90513ebf549822fcb72b627e925cd144d51e5f8c14fbc5464e491d14f14bc9c5193e254b94b882a7e5a8fc6c25ec951947126a3d3c8ecbca48952e49d9cc7d2e5644ece44ed245699a9522a4aae51e2e4a93242a49da4c757f0312e1e24e97297978a49dc9ca9297cac4bc959ca924557303478a12f4852925cc9c4d52a82c6d3ebb25a9aa3a1e3356493f8c9414644bd3b392f9234bca292f335e3274188dd64a912755aa73923647ea7194a91d0b1a7e5a9cc7c8ca3b2f13aa289313a428eb0b78c9e92af)
(k 9 15 0x24e9f15e4b84790f0b2a9533f02fcfd46b114595a4e42c4faa67f0513e4b95e5d8bb2bd2251d1f293271528590b82cfd4615596be4f525a0e3278f89f2b44bcad262e57628b1f94c1636c1147549465793f5d8bb24498a722ee92a31394755f371232ba3e47539578915185097a38a928f2bd77459388fa8c7ca7e4e4a30b1c652a38a463e9709cbd51f0e2bba288caf44652b1f489390bd9fc648f9ea4657af951a3c5dabe36cd17e8d8214939fa1c8d93f8cb3493afd2e49c930295072797a455e4fc48a8b2f25a4fd2d8cb35764a491cb459e47631315e84fa948596a6b1b08f2bd2256842d24af648850ee4990a5e9c45eae53f2751bc447caf5497603b18c7b1e52ea902165256aa4d6af0ad274a943aee5e2bc8f89719e56a95f847d1f2b08fa4c7447aed9a2fc9d30488a2a23e3acd0ce1629310e5fc7d2ea918232537255526296eaf16e2555e4bcb92551ebb369452151f09cc351d4b45dd14e25ccbc1c52e23d7647c949ad5e9511ecd488071a288f9cc9e3a12b555245fcfc60c7e535f1521e32d4a58a2371f5b91f471454e63e3595a6486290a5f5d93928a176859cc441be531dbdcbca48bf38866a3cbf468bf548bb2bcbf62c8d4703))
(br 91
(k 9 16 0x20a4751151ae5fa4748ca1a8e97614b194755f4b7894d414aaa7248602304512028c9a576294c12ee5282cb44ac80b04cd2ee0b110fe2892b828ea4e59af58d821d664baa42a4a533b349491d3ab042031b4369a224c53c4c194a8c2e46290af1519521e2792a48966848a24254be4351f4d578f5257052428e9219c9d582932369699a2e50120311434486be4442567264a16535912980c4ed205f3291eaf334a28a52b626f1a685694af1336627f0be27265142f143425a3d2e1d5050ca8523d82bb81cbc4f89f4b52e6681d5fa97609153f55e244c912e9f12ea90ee4553eaf1662e552414b34f92e122809dc9f57882a7d46c10ee1dd224ac406a64049159a574d257054b844c055357b36361153f92e273155caa447880a8e36cd0b97e8b9488915192128cfd4bb0490a5222545a0a7250539121245394aca4ae52464a6e20289a2d0460ca43f69a8ace4ca2729122b453f51eaf81c7c86a363e4971f28f04943522535395291b2929bce5f214d3e4f3392451eaf2a6062e4a32ecaf23628d726d14d415728da5dfa10b9c89ca94972be9b370af448af528af7c8af47c6d9a1fc47c0c8a88d9fd4aa922a13e896289f40c489dd4a3250aa31f21d48a97462ce494a14a299a14685226c548d351220c48ab448ce41250628d234d10635a154aaf1fa2fc9fa68de2bca10935fc0cb2115a4a1a81d1c47ce50a97789154351b50480cbc42ce496a06508971fd4a4298c5199a0c6892927d8a93746c4fbc47cc350a4e4b952d34788fd121a69fb15a486523cb92bc978f8f123e06750af4889e359039086545448a9547292028684b9464055e892072932880a2529479035cc158327)
(k 9 14 0x1219bc6d0b1825183bc0636cd048b04ad9b82ae72a326ead62c0c25f494e606192a323e7e8d9612730327252501b0d8cada2640e03454388f11f032031b4bbf48199a19a58c0e0222a7f206914a86d12e9112a7f0fe8f122628fe548959c9dd0a325011f31b0aaca52a80ce44e5f227485226c54494d2153952bc49c93980b3546484a2bc51520644d3978be49c820d13249f26b2ce7ca8de2a556855282a925e66a377b11e21505294ee1d4ab237054f9fc4dd0122b130fe3bc1636912268299a20a66c0497c4c8a46c8dc14cd9b85dc4d0da6d1494a7227e922b6261550b80a8c20689d050528652868406ef4355c858213a8325480a068f0835092a7712a5099b150ee4e9395250147913525394068a1dd018d9b43c6ce669495092a2ecee3c5064e50a2728ca55015254f12a5899a97d6d1e972021e2a29e491ac8975491522af151692c17ec9c2a60264881c059a404c913eb399c9740c8093e64838d55015ec9de215303888172a9274cf2f064cfe8ea310e1928797abc958b93c53e4748eae696172938188f2744054624ae63e9711e3c4af438a133864a8caf91846b34a93242847533a745195e4e833a7553452e450946548754553af13691d1495093a1d438a7553452e41d4fe21526f14bc9dfabf)))))
(br 126
(br 92
(k 9 15 0x5ecbd2315e55946235771713e5dcc45e93b1111a6693a2ec46a5ccd2752645c7b578a32ec1f50f5199b1f0f6af2a88f12393a0e8b0f2975ecd42de3e878bb8b90b2e301216f193893c8e3a4fcaf306224445dc9c5589f51c7e6227cab274559768d2f447d0f978bb8ba46990978b88ba5e0e91c7481a261469f8fcc45799a4e8ab27c519570f60c468a2ec4997aa31323cabc438875797a1770725d269d9a994449564988195f5510baa955323049723a4fa8c87a2f1110e5b93155c0c4c8bb55abc8e93e5da4cfa2bcb122e2be169916285a1c9f1278ba4d3a11711651c2d2336a64891514c46a48c51a472745c51d1eaa9d5ec5411aab338559f44654933a35522358223e889265ea8c25e62c14f8af6485d22e938af24e0e27d2e7d0ce8392e60a35770520621c979f88b96f038e8872dc8b2ae1e1467b15e47d7b23081b353623f471331d4bd46b723e40ca32bcaeab3381ee1642cb62e2795ea222dd26274449848796e798fa8d3e49c93c8c9386d8bc544fa5c4995e81c1d7695)
(k 9 14 0x28cbb4c9922eca34f897a5d2640c44c3c93a1e1fc8ba3aa449d3e51e1ea310393a2ebb5590f22ebb324649764ba4c47e8e28d12ab09351d164c54745d465d87523e9945d2e9f7890319c8b2ec4592e1524ccbc42a06675da7422e2a98845d1d5245d2f51d2e4bd76f143c4c1830f5589d304ae10f55b056e1e2b74b8bb3c49d18ac108f2769281c562e2929d081cbde2959890f21ec121e17a60adc5ea5e5e8bbc42f68e8ba76269b0bd8b91d1928525493a2f0147812f64a03458b8a35164e6f12f48e8a8724d3a1ec25cc993a3a9309393c2c3797a1665d9bd322cd0e49d1d49c5de25151d10f0f28a4563b171038ec1c60912918c940562192a319e1612b41524649015253b458ec9d56af0a349849cbc81a1eb70bb2bea71717a499c45da542cd6e5ec051e1124bcbc5088985c9c6091d44c5c1d4c5448894aadc87a0250879127194aaf43a92b43d0a2ec5dd3c57a252a99788932f5112bc8ec7c8d0cea118a5047b42e1e8e91a1cc918e67510f39a06674a9e493947878872560240d3f2569ac3ca4a3e81c9cce0a3c3cce39c7c99a1f1116e1accf0312aaf3aaa426d1a2be160ab1d26a4564e40e566720ebbb292741d6d23298a932b07f2ec8b20667a9c54ba1765795c8fa066791a6556cd))
(br 96
(br 135
(k 8 14 0x5dbd49b0ca3a8b34289b2a4b9435ea7b0a32bc2c26cb312ebb3185722e86ff07f98cce3fd2e18e2e26d0b45d46a513612744572bb2ccea5247f84090ac542d272fbd433a6c22ceab94c8a1aec97acca38ba7c226997a8ff25f133e87aa06755c8ff1fe25e267d07f478752252ecd5990d3d4cd252a50f63f9163e91544ae5463fc8f266f126696ae442de24a489478f55c82152e632bcbc47973114dadc5b87f1de2e4091d4b68e45d474d91751cb714628d6f1f07f8b96e54d4733a6e2251c4465693a5a2868b40e3a590fe33c7e0eab)
(k 9 15 0xb74bc265771712657845ade665dbfc5b9762dd46498bb28cb723a5da0293a2851adc8090b45d76935c905474859f34d23b0755849a671d116292995d880cbd27217fc9c11667998fe5192e13f3328c22e66ff5b849adc90abc2e5114787112624cfeb9a1aec498a54fa8e2e24ca34ac858a35590b2668f0faa349aec7a94a2933328d729f0bb28df207f5592651d2429526711ea45d26b98e87fd2471146a514649ae53f43938b727cab2cca595e08b1cce31d27e4e9313e5587149aec5b96655813b490fa3aae6971d498afa4d767f0734ad56498ff14949c2d763d4a5126b94fccc2ac45cfa935d8b92953ea383c5451e262de2a2bca30c596aee2e24ca3039a3d272b2264566651a7e4e23b3321a2e4718ec9c24e561463f926af8e8935dc5e8649c8ecccbb09f0c599add1618a9f5dc4c95852cce3a1fcaf16e9398a97808c55da4c4f89f6290129693a7d4aa397814333559332941d4feb949cac519337f9729f1154999a455fe57aee0ef10bb93a0e40437aee2e405074bc8e91d8ac5d260de3e69b2705ca8c8aa3d7717098a2acd2e4a0bd5768ec1d56334b9127499460eb2f49e671d23e136519545ca5e5e93c056f03))
(br 120
(k 9 13 0x25caf40c85a1e318ff3344bae6662670b1fe261fe068b0fe45826e423fc055e14b1d17252c052e9310e19c8736917206877c849cd52ebb147274af0de42c9d4a0aebd13aa5878a69ec3da64bd3384ba4d760f6af04ecd46f9389d255355162eb96492743c25b27329172652a3e47b25c7c92f275eae44751349e5a4645ec9d3aa54fa8c81a1e2071d43d9a49c33c3c8b93145572c95188ea1e9b2a49991d818a12648549a5c6684c90a5eccd030754c90a934ba2c474c94a90a11dbaa5a955c85e9124c99d9a2f444c0c4293233842af53f2d52a8e5e13e33a9427e267fa061725290a9f93a5c80b369ab721e3f8ce4cc9d893939fc55c3d3a24e9f43d2e0852f64e9f5188a91551a4ec911f1772f439570f578bb15e5dd1422cbb8accdfe2f48fa1f35051a65772d2664cc96a657651d2f0e73b1573587c659a25b0321e81b34af10b9593e87a2c9987f25e562bd929312f45e061ff3351526bb0998bd47ec73117a49c9d3e27cab24d760934e95e93a631564a8d7307)
(br 102
(k 8 13 0xc617327378f7012ec2e64e3e4b9275769309d102b980af440e5628d031ff218e9193e56d4ac8c9f2ff0da989f303057a5dff215d831a06f90877c8634baec318f6a387a647f82648945516ff4be6629aab156225727f8b93fe5ea6a2c40572a39391d5344b6031f0fe80c5c809315ccbe062e4338feab28c5c8f22ccb996cbe1eb7133958b78e9761f2bb8b93f4748baee4217280a1cb7062d15f254e2a51603178192d5144ea650b12e5ca167b18a45e865ca1c28d72b70f98b91527e7328cb3a392d22a795baae1f110739f8318e68b998a4acc734cd2716e444f955c0e562dcaf28c5151651c9c4c94628d6e28c5c81fce265a4d1557038e90b28a8a91581a1c99bfc42e662173348c7aa8e4e4448ba46f947606ab5d8a312f59a1c51adc969278e9f225b478c8a3cb4a2c7e2251c338fe1c4e7539aaae1f07)
(k 9 13 0x15e9d7c842a1d661ff210c64295e9d4ba64438b93d62e21d6627d2f1108892d7aae53e25af555c1c8ba4e338274a236c5e863d527287173fd0a1ea5cd1cff0b387c5d2747927173175188e91d85abc252a92ae8e2a62e24c8723c99aad0d85bd44cd3e55a162ac9f5192949cab45c51c2dea5791742c9d49ae413a4c8da93939352630b2a4428319e66a24c2f8da8b8586354d2666ff83c5445d273f9366287f26d3245c9b316225152d4541571da88ab1571d9693b23b178a9fcc58389b2e44390a49c89a628ed4424d72578f92350f454ea42990429215153b2f4392d15e4ec845cc562f111262550e558ab5c9271728e9177ad445250e21a8ba4d73454e8f5475178ac1d7610143a56990a2c04bb43d0e455012ee2f11051c74c937897c3cc91237a972bb4382e4f546ca51119258c54528bb5cd0450e5a43ca3a89492e68b1d55c1c44d161eab3478873d49691133a95560fe19d12a320e8b5cadd5303))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [] [105, 107, 103] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
