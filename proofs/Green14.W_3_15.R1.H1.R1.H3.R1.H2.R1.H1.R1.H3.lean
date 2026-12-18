import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H3`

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
    (hk : reject3 218 g 4 3 3 6 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR119 : Nat := 0x2000000000000000000000000800100000000000000000000000000
def rootB119 : Nat := 0x7ff400000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 119 ∨ x.val = 217 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 ≤ x.val ∧ x.val < 119) ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 126
(br 103
(br 93
(br 130
(k 9 14 0xf925d1749c35cc39a8a584d9ae89a9d265a2135318e3386731ce76322e23d8ec38f91d4c440c2423d3661d14619214b51111a26d0b497bae65efb12147572292b930d8e13661d146084f99ec6b90c14bbfe3e1fea2a7a1b53da596c36a3a23d5a519bc9ea9623ab9a1a5e4ef31ae35c2e693639e88d3044995763988b930c5cb5e5a3c4c91454b8be4c6c6b91727898ec39782348b8cd1420e63470896b9734307fa0e333d93c0c3e96a234815687ca35725bc8fa6a3ccb798d2c9e907278485ca5425d2a49d1b1f0b94a91a4c513032f58227c8912584993530a93268611349424c9a98518f6839a4a9224c9a5aac4487b0663da2464d96ceb9296b2b1e5b130c1939314d9860ba498bd64c5c569224c57b271364953193a06122c4c913e914245b91f4ba2e9b13620d864645bc7c0d2971125b4d9871784a3c4d9862dc4796e2f59223d065fc5e1273a289b11a54b0de207322c670ce33469934b182187573384993e679396c4f96a46992fb11a22d624d844e5a5d3253e22c9b49afc23485408bca635f45c338f7678988496c6310af90c68b93a5d7247c5c842a068b305533115217ea945d2408947c5e924c57a2dc978fc25ff33)
(br 125
(k 8 12 0x4bc58a5f1947c8497297a6b1b17a97a8e2f51b9ac4c9ca5a46d639a87bb24245ef3547c9aaf44a94b9a97a2f56f2d8992d11b3526abd6b92d2c496af45e899968952c4bdb19ef3561c5c0e71f848c73dd1f28622a9f2c6c7175c91b6b8b1096ad4d24f13a4e5313a90a4c5394b52b6d2f62651c4ec5ca1a8eab618c944c9b30c4d897899af1b28e20649a2d2e21592113338be935aae65f112729685bd8c5ba6a9cd9c9cac63e4c44866240c9319cf39ca74a18a7b1d6f2d8994f115a7cc48bcd63609649d3c32cbd9ad9c58a26196bf44ccf47095488f14dadc24d3a46c49a76264ab5e664248c86984cb45bc7c84af44e89723c49a763e58c0c53d498092d444bd26a2e4915756a93adc6e5f1d)
(br 120
(k 8 10 0x4ec49a649db249ab5c2745fa7e6a64bd49a8a35eb0c1932147e064d4bf13a9a91f64c86662f49eb241268d4493224c49a3573358dbfc9d8d70bd619aea322a3fcd78b8b93fca5b5c978fa5666254971265f9314d52ab926a4c57eff8dbe49d85e9ea9d4645fbfc4a96e28dae2d89d28d2f1f998b51525acbc25d6abf1ea2f4cea3101218ab20d016392d19cab25e3e950b9a18c99992f19e8e25e3397e3e19c7b50c9528dae9d819010ab2fe2e564c94b84ba548bafd73430de5589d5f8b54844ed724da752e28c9512a5ac856f310d281b5e371d)
(br 100
(k 9 15 0x236f71968d9f2bf2422757f1d09d9983097a4ed56369b083478e63dd3a1119e9cc5fa4e361524d92f4e97432d1f3eac43e87d4eafe664ed4f49c4d9193ecbde70908da3228699b2e2e2c63f4522e8fcd4aa2234347c197430ef33588770ef4316942491659f57f350faa188bafeaa8f9953a236f7222bf1338fa368b9175fa6c47888a2e8dd0d1f4bac50a13e559742074f1e73b4b9ac24e5a9ea762772d48511a1bdd6ab91332c63a88943213338bbd41f5621631f243039c881d951f035b1c4dadc8fa5de641ac6762a71b0b1938854463625e3ef39e91f22e90a3f4b1064d89d5f8851a49d23e7aa6d635599bfc2fd2212e671266f1ed7225a7fbd44f51a4e90ab929699a5a9b2c8f70f75cc6c495454696b192127ba374b1224d9725e8ab2e4915a8b926d0b2d359330894bc6c848b926e374b0913b9722f4853cd372d8f8f746c7b9495147bcd6371112fa291b9ac2479a721eb072dc4bbce12236ff26a7b88d2c7f85ba768da2831d1b97a3a9727c935ac649d84e99c4e98f1db388eb1cab5bcb4fb13)
(br 140
(k 9 15 0x7b9d423691518d77bbe412e559a5471d11e2069da3d06454754bac47f8d720699afc1be265fa663a1274bd7e127b29f626758896513189bdc41a8c98afdf22068f30c196594188f4ba6c81841c0d7e206899ff39559f5629d111a585b9f536227110d31d6388f31cff11e3ea756247cb93fc4d8b11a5fe5cc448f9133b8d265be444e225b9ff1d4b849e221634747e3b0311d96c4c1cdf288c6d5610344c4dc6cffa69a432d3640dfe752065892d40e3a3cd13889f57e950752a658a5e814d89d6b9151d495488952c48114689963453fc99a262c48ac4cb2122952c51e595ae9d41af465913a692553458d1489a757a09d9d85bd16cabd0b94ad35e631c2c51335d3a44d8e832fc51e069d8c7899bc998d7928ab4a97e35e2693206998c789ade3a31d1b2364eaf42c49d3068a3052ab909d999e649d3b8d94589a44d77c84c9d48197a9523689be447e0689c7493851d6327819394962616e4b9723eac677657fa342763a46e222f49d89d99c761254d1b0bf4ec74a9a362de26f948849871459012276540c444891a455024ebe57214689c748dc45ae206798f98da54bf1314b90649c4c4588322c8f3eac5feb5)
(k 9 15 0x1092e50b2f27c48a121139d997175c9fe8d2127a9133cc84a0dfeb10d79c86bcd6124251b79858a2739425febd0bd848559a5ea27a98906697f88aa7d73110bd4e8cb47d1247c99cc5137f8ff26239a8679c6c8d8834ec4d22267152228aa361ae27350953de3699a27315cbe47a865a24429eb092e44e9727f9137aa666a3d45cb2c8dbcc84a62ff5889ac6d31236cb7c84cc6c952367d0f5988ff428b94c53a3e944426365c9317fad62223a9d2e48ea23273cc1732f13a5c9ff278e87fc9e23030b9163098b89d262b94263a474991317aa12b17fccc7f9621334932e6a1724ca4d03159548b15c93334b2e3a24c98b2df216aff0730ee5f3e5724c53d7fd5d1722a7fc9e231baaafc4292a44dea2e51346d3b212f3048ce6265c89dc5d1384a04157134ed1b8ba666a42513227172261e68f0e69d849aeb55e869112bd1ae48a64b91ae266269d04cc4d3af51722dcd2951438186b35e363d51b51890a031b131a39592de3f034a854adc4a9a44e912b2a3e9989aac51a1214627a24fa55dae2064aa2651226406765d5c9131966b488895e856489add565c98431cab5b8ab51a24d2b509b4495232c81a368b5c880a54b53484ac6c4d5313ea7532bf8e810a998d8994ec4c4089534a6cd72061ec4a90a3dcee26b90734a8a91a43ea64855c89f0fa994eafc30d134e889c74c34aaac46cfa6b88ea4c9f13e815c90924281a26b935cd2b588863a4e8fbcc848955c92f3317e2acb5448952d4256b247e6b27bc8bf4e91f2fd362544a90af70ee44a3eab11f23e8924f794a94324deeb51314a96abf12e24d7e9d5cc6df32d))))))
(br 81
(br 141
(k 8 12 0x5257e992f424d7e4557af90bf7c85bafc9779a6c2b5f208d5bcb4256622dcfb1979c4c5b8bd798bf09e9a5e64fad6222b49114d9388fd2ce6b515548afdf3090b79fa5e2462a1033497a916287942481a653a444cb08d65a2226c2dce6915eafc5492e444bd39ad66e2a53316e3e4b72f52e9b18a24ebf4582764ebf7c8950e64bb156e91968b740c46b2cbd16e65a222dd7a9b9187ca744aadcb51362549b7caf5e31d25a102b59a8b5137559e2b78e81529e9a52d62aac4566e27d56408972ac5b94d2acbf3734ad622d7)
(br 101
(k 8 11 0x1867bc5c2fcb530e2282888cb50515234bc63b271863d44fc24c35e96213e56c247895ac3828c315a2f4ad828871cd6b097c8259269720a8c861a2c9d78c9c23493399192d51e2fc2fc653b178eccc4b50712288c9c3c4cf478ec0c13b0358c9b8e91d043a76720bf393caf4449013cac5ea0ca8d3c4589024653a2f5e2870ce19e67170f12ac9d9c88ca729d0faf199c1d861e2514f145b0c589120f2bd9cbd4275014e5021a63a4e4565e24653a5f5ea464f23)
(k 9 15 0x11d11f0529645cb6f120a8eafc0be991a44885f25e028d2c4469354ca2218a998e88a9e563277a85ebc45f13a7889d31cbe11a8f204829ea17d7af135d2c4793a2358e3d480af5e29b0692a60a3c5ea88a2c23e227aa0e4464e1f4ad63aad8723139919110d6bd8c8913e60a17b4b1672f6721ea5ece4d62dc974dc8ca5c145abe6a60bf4fc452317ef914e5e9118c96b3935c418fa6b9ec2f6324757e9b4e826e3a88c644455a20c46c753723054a6e3a4d52d3e49b56c158e27c8fab44b63a8892723ac72f96e13f56a4d1f7c9f4446728ebd4a589ca66468e9f20b72d47e0a9125a3160a3e488a0ab79f88486996c14f9a5b5d571307ca225e91162c24f5a5882a22c131488ad5ae17b4b011a4d5eade669b2464650548eb644523a5d14e616288c8c5897b192225b97a58a3f051117a8b50bd22e4e83849231334bc7d3623e88b04b56bcdd0222c5ea6c0bd9bc9e12212bd8c8618c35ec9e234b4783e5112f6127a9ae3d4d745ad4bf0b58f97a227112f69612688a2e4f194e8a5a4e52e271923a88c8c44549bc96223485b2843c4c93c258b0563bcc30cd78282629c9ad7a588a761c8c9ca8e61c4412d56b1d860c192a0498bc5af05a5888a3a9d0c335e0a8ebc51630c2b586b10c761c4424ec3568b748c142f96e54c449324b4d3437a8a3c1c1e52a4cb1d8617f0725c8fa7eb748c755703)))
(br 99
(k 9 16 0x192ff12149a6c58a3e07946c1447d2d8ea551b4dc8c8e8ad15a4556e838c84cce496c751123ab79191d25a8fab60a4fd4b4b425ab92a50a6b085569527d0b791899a5c7d9215a6494c28eb74188fa5a691f29c9f55a3d49d13a969f5934b23a24a96c7d931b55c4c0d2b5889193c45ba36b58e85aae42e53a5ac759282832cb496c1420a7b98a724190556898a72a39e49d46d438e8972647d2729d64bfc6492d3244a912b78ebd557030469929b5c8898e7090955b87b5495a9b13a588ad13a42b2536b9888b72a464ae4888738fc249688d41937138285888daae267d0b111588a5646b92c68d88da550591a269b8ebec4da9611f4dab60a23ead52d5620b4b089a663a82aae0611aa71628b1e229d064691e9b2061114b52a7322e86ab9182c51f1f0ad8fc14404834a8834e89a9434fecaa3c4c9fa7247c7d5b1104ac468613f56c14b147c8df6c312e2c45693258d95061f458bd4ff20ac30872756a569095883253ab911e62aa447ad5273b2d87d1924ecf95aae6361ea82a328308ead4c941526a913b349862369652d06a71525893b2972744d1b5aa5cd63248ea97050b659676276b9a5c64275652c632ff058c644ea5ac99dc0c4b8b964c6cf619252e3282a46a70b588a0a8ca46b12468c96e24e8290e7fa5d6a464c94154e3248d2228513b8c893c46869758d94464c9538975892f474475eab15ac05162ca594fb1316a568874e95309222133653291146cf6b91624b55a54b0df6f3)
(br 90
(br 101
(k 9 14 0x49c74648b9829627c8b124c13de2b78ea2c2c5062757e20d564cd261fe48a3de62228720a8e8ff46a3c5fa4c64a228ea86ab398692344e9271d1159b9230aef37fac517271f23e4e6444f908f9eb25fe444f912655b25720f24ec8b5ca34bd1094862e7fb242ace64a97ef948846922ab0f13384e9dc6b39a4c3f9164d4e699a2a950262ff3a96ea94587f49afc11e45aa4fab18ec6c24f115c827563237a87896288cf42b91a2467d58ce42ae8e48907317f893aa493a669d1628f20ea392d2750151d1f2c64eab272a3a66b78ec0c4789323c9d849117a81f6ad82a227ca4d72f7127648c99192788884af43dd723de12c919284c16a615b1113384c144457284bcc9da4e7a9332668dcf612c9349354ec4d5e63262e828f311b359eec99dae4f54691f15a4ed931b15a64cccf301950f338fa37097c8911274ed728d1155ca128d9a44691b34a5424c888965b86516469499ce361d46916e16469499ce6623475286a9a4e4ebf073999270849f527335cc163a97)
(br 85
(k 8 13 0xff0b1479111a56f1d1211ce3a7f8b7a5a5c9691d8891d324222c945ac5eb272126bbec16f4b4bc4c918c916e3bbe44fc44e6234ad2129f35c6ba12919fec91436bc467a4244f95ab93246bc449ba76918d7a19271d90878b5d1115a48be4499213486988c752a192ff588222711f46b649116b92d8ea5e271b242589212c5fe44cb18888f50c2dd231314956992b915a49492d0d9248531a3bfe0a4ec3fcee3c5055392f4346c64c1c41c97899438288a9a52aad159828ff58a3c22d59348629f73b90816cc948cfe0a2449789ade3b03)
(k 9 15 0x89c740ad325732f8886f16c97292bf8ec6c8d96e16f217f88db5c34bfe221434bd92b914e46bfc46b5e0a07d64bfd6216ef12c43a871469925892f8ac6e3a8b084cdd2e25d2627c4dcff35d0e58a5c938425ae9f1ae2c612979b8439ea89a5c4fb5d3a162977fd2c9b96e20d2e932d848ce64b909a5c9c8ec0c81ae4d617e2dadc172a92d99c1f57e1f4911f2b935a5e36126888f547c9c2c49d8ec0c82a3a20cc5097939f48f848b14741636593c45ea325194151d445af371027c99282a4613735cd3053264240e3213f230a49a6cb27889334063ab90ea648b2c8490a33052429ec44d224b094851946a3a286691f562ff09bc74b15492e4bcb14442de062d92658c760214946ae50935c4bb2435d3f112c67b1b45bcc35c445aef74f87127434a071d08ca060a1d4698ea22d717a2060a2c63a3ccf752e23094b84fc14c9192408d22468dc553f11099cdcb94651b798a5bcd1b88c2422b3740e0a13746cd297085456868da7e22d70699688a9e7491521a52e8ac463625c8f2de071d4590312e7ba069d1921229779c6c4cc97a0b034393346cce0d3114152e115a7c14b09013250b117bae47984ee4289bcd2e0ceb91cc9ba32f3998b92a68725f117b84b8e7118dc243396e19cb74b8b781917116b722e670752de26978dc7526fb)))
(br 96
(k 9 15 0x23646f725c2e62235cb982c0c6b97212e7ba6d7a0e70935cb912e2b6668f8975ea6e0a206d72126ba0c1ed4b4b8bd45456c1497a55ee4546b93e958da6e22fb20611b5bbe446d372346827cb78dc44bd7d840d16a724e45a7c46a669b8280c51d54e5b93f1139c6d035f84695a26475234ee7acd43a8d22b440a543ad94f62543aab53f1111147d1b968256767324f658cbe4399027f91140d7216eff2e51a2126ba8a732e4ff56c147a84ac6dae1f67324e6bcdc9d419131f2950ff99c1536bd4bbcc8fa0626d7a2f4919fe3dd035ea363212aa713e26d1ab90de46aa42357223cf63dd36ad8288b1ea8297b3317a82c0de22b42e441a76225ebddf6c31353cd0146879a353a0fe267053e52e951e21fc8b1170593899cd49abcc80a0b234ba343f891a1d2ebd4f89f1d4618c33fd1b0554905082becfe9f1ee9b1113e4a9a670584901444484d246c14a19e64d666f95ca5d5acb1f63fcc39191723e88bec569fe23488ab49f4069723297134b82460a4d5ea88c8c4bc4c39a4630c7325e2225cad82b2e4e11a235962353e242cb56cd43153f110e627d7e89be63627b0130c8cbfcb29871111a4182f906b74893d464b956c1606ab)
(br 84
(br 130
(k 8 13 0x3cc52c9b2d97ec31362e526fb21283b2c09fa59ad86558ab172618ff799251d6127f65c9c96856ae4a5aae262e4ab1cc4258a5ca4df61ccb93fc99a6c5ca4de647426693ab4f33c8ad2671d96ae42e43a9ce670965a5c10a33c9d0724e839235c9077891d7fccd8609f5c987270c92e478b0e4f2326e78973336585ccfc84a8a23573337d89b911485497fcfc62c9c5c8b17fd1c26c691cc659b86923572243497fccde68b08f1ce1226c56a4d722b58615b0930c3ed2646ae596f70f33585696d4e30c5c879a9d874b3d828eb749ae5f62e45ca3c3491a976583b84b4b96f1d13f5ba44c955865b0c61aac315861d63af123a7990a46ae4a394951d337999250ccb8ebfd1703)
(br 100
(k 8 13 0x17f33659e709156d7212808ab17e734ed144988497e733fc6bc6de608b5fbfd9624c9b32d5a07b81a1cd71968da6d3b2509326cab8984d9334b926cb1f62ae27110e64e93b44636f3849113cdae0fb6517e4b835d9516f316579a6cab1362cb2345b2dfe7505fbfd1635d097d87f93384a2de60938bc24212b14791b42516ff6583ccfb84a273322e6bc6d36850d745899a071d2126b91b8ea4df625e89a4c4dd1b84a2de62367312f131031cd324792eff23689b5d56c5)
(k 9 15 0x314bf7fc0c918d77faac558f1206ab919194e4d77fb0c4d9861969b11655b0e462469d1371b799191234682acfb038cce41168d25e32f37fac4969212c52e618ab89891a5cbf79848d161d495136b14b97ef32467897ec30974d85b97e4a98b2d4588d2544badc6bb1526fb22a2465ba5d2a5885d2ce9b92f2311639add7ecb9985898a8b0f12fd16c3246ab1e223491a5cab4a9621ff430951d517235fb2e4e2fcfb1573b17e5b9e6405562ac55936bf15679add2a1a4f32ad8b2d113559137d84051a4ebed151567da557209748bed8a9313a3c41bcd24dc852a09baa93750d33789d45b9227f8e68d5f84da548d58b2e3622ccb1162548f65c8c31519498b912a62cb5194588ca469565a5c5b986658b732d2af10d66292d898ac95c770fa48d8a47a868b0d2974a88d12b1958aac2c4fe4589330cce3142551ab92c52e12a62a4cc36b86716c8b0ce45a556efb0c54545bbed161227fd0c12343b293f91a644aa629fadd5648ca2c9d430b3c8d165bccd96bf81c742e4b130c175727b428b930d2a35cb930e2a126c52dc4988da2d6ed711b40cf749ae4c332848cf34dac4499361e4f71d596ad0f35b89b588b9475969508db5df6c54b90311d1d6269b0ea4f893a071d4ab2c4a8ff62845a7d3ac312a818429373aa6e36f35f8c30fa4d9d440d6230e026b8cb46c58a2c91a2658a5c91a5a58c0e3a9511b3f92e1cd13849fe27c8b61839a271b6bb155711)))
(k 8 12 0xd27aa3c8e9933f0d75c98a474f94ac6c04d9a52b1d5b88ba368d2371d5c825f1b80ae48dc757afb04ac756e3e464c148288b4ac757212b23246bd20a64aae4e2f4c90bf5cbe45f8ab2dc8aae52b1d8db2c4191b1928b53812d014ac7464c15570318632c93a06c35e91d3248e9928b11b8ea4c1ec9b999f64748eafd2345b0c8d91b09f4bc8d7a254bf8e9353fc46d7f1d64b2c3fd964883eccbb2c859222c93116bf196f5196958ec0d7217e99081a657f1d0bf8dbe46b8cb40dfe46d258eb2556106b12b48897e08d5ca2c97a6e46c3232126b9648bf32622cb17a24c9b1195eb0c64ae62e0b13e937131134bd5a58c2448d2f4f8398cb7d56b0c26cc324d5a0e24792a734553e21592b988bedee9d)))))))
(br 121
(br 128
(br 96
(k 7 11 0x1866ba3f490d32ee3eb91ae6192755c242acbb7a8bb2ac9b93b5cb4e3e991ae848f530cd715628e6f1f1569bc266a2eca3186958caf42648da4e5da7c5d96e5fa357226434cbf4c927559a446d567b09bc6d7e46d1f69a7dea2dc9f15932a8c7d9a627e4eb91f6c713e2349f9ec6dae18e7acac55c9d8711)
(br 145
(k 8 14 0x81a7f5948490aa4628952d536a30958e91d51ae41ad2e324b1818b12263627f21236b15489b2e4ab2aa9ea7e62c6d46f517a23e9b22e7e22c449729b81846c0cf511d44af636cd14626e9fc4448af4e62ac9b8182f6364ea6d2e23b3f26a8eaf435c0d72234bd2a41ae36671672dcd662a8c3d89d4d91b35a5dea40c8d86b5caf59abf19a5c8b99388eaacb9172a91624f572cd24e2c50e9d818cd0f2ab13349d16b923a2f5ea9d4bb2c484bf3994e2fcb14b90310e21c954b94e58cec4d45897a954bc757227cbf09b28d72559dc4d9464f99c3257255a1c0ca46a65726287964a9c2344753a46a6446b257247cbf28c4e6eeb39ad7a977a91d13e1ad1d4baf446d3e4bac59ad309ca06992229ab245554d0978cd950ab15c99ac7)
(br 75
(k 9 15 0xd38fa371122265858c7c4aaca58c652169cec46cd35897acd05da762e1925eb4e3e44636f517a64a220f6c94445e96b418db5c5653b5891945d355e81724daed6b2f17665c5d930918e25abbab85ead449afcd732c96ade6651458c7d3b4dc4dd7a7332da62f449afc668bdaa9eab7049ade8a892824be92b58dc7449ccd4242e6324651b5b9a73b282f5589170b19dc657a05cad677212127a92f6bc6c938b5849eb176485a97ad72962f4c92c64e8dbd623692425b85ac6c9dc851fac91f4b57a48463cbd92a09271a71f9a89da4eb92364ad1b6397e2e4bd69bd45c96a4a94643b5e220d755b1c2f4b939b4caaafc47e6e237555f92196adc35d7a498d7558c746c4dcdd6eb58ecfc5e9625b92a45d1911a6999210ad358c7c8d93f46cd38fc442c5a73b11a5e89dc44b74ac757209f2dd2b1d1765f96e8d0d39d88742ac442b2423c44bed361a69539af612156c910a4091a64ae48fa3abd6b832cfb8eadc34d0ab123a45e128daf59a34c5f9a62a65b1d0cb3c93384c5c9689caf4c919ab969c7c4d8b734c968f8c96b8c90cd46adce617e7317e5d9725897cd74fc6deb4d)
(k 9 15 0xab24250636334b3a8e3abf1625597e3348e8a32ae3eb93b90e23e88a3aab6bb4c8d8ab2c62234c6baae3ac702759255c0d861ea62c6d7e2fd9a3ec99a36bf0ab5cb5d4619246d7f5711f558852357e2349d64a9d7623b374cc589363153e1eabd2c4b909f58b366e2adaf1b0bd1ae33ae52a2f4b951842ae49cb0d3b58c7da61114e87ac452aab0d742442ae53ac9119978b93d4cd958b9334f51ea66d3e36b16384458aab0cd5691b1471f4757219a7721d622228fb5d56d30775187ab247ac455228d9abf0935c8d7558f51eb115891135d093d592c79f9ec5f8282cd3256a50556d7141669262fc8ead4a0b34e6b78d8ab2d4b399abf1418d8a2a83378eadd461dc3ed412499b171567dadd761564ddf71d6386ba831b276146777a99a28cab6bc7da611d5056ea32ec7a9aec70bb8ba5ebf17a588b751866c5c1959ab75d823b114aaacb163bec7a8f55db242e446d0ab13e91b478cd1366491a25562b97d8c92e4bd6b851962b93363ed3a6823c5721d9251ad422d6a2d546ab2361af111471d9b8b135d9211b6ba3ab528247e3aa355adc818cd7dafc5e91147d722c59a08764ad4b923eab6bb4c506364acfb156d70c958bd6222d42a5aeab8eb1e7e89))))
(br 143
(br 105
(k 9 15 0x31430ceebb1867aaf49c986b109d2143093a4297d3b3bae46297a5cb5c2429cac5363351e40c8523a9dce46197266a42216226d3b84ea6ca30beab6bcfc3b9ae3345c9857a11a4aaac9f0cd59d3e675d94e35ca714ebb028cf7554cae40f65dd64ee4bdaebd4e888a0a9f20aab13e5189caac9ca8cf2bd14682a658a13633ce4619fe5c99a5645193a429ee72772ae4d99a9f29d63310a32acee272b52f53e1feab628a31318189d9ca6c338b54d88166a7d6219221562b953c8c255625e864cf467146255567716298842ac676a75c8bd3245657b314842acf229cb52ee4229d47117a897ce5314452113e3bc149c90598ac5fe17649898a72574daf49c9fe3bac41de0a29b3909b9bcc57a535629f668b919a4faf441511b788897ca19caadae8909d292894d9462ec66a8d320eebb6185704cbd47a9d6422260a7755905172991322329d2e8992550539b0d4e46451d243c92a7313bac959265194aaec4cab2224999081551335a4b353ec109b132f51320d6999088ea7d2a27c992260aff1fe4cb357622282bfcf51ae66a7c445ea66a65824451d1574fe3b0523409d9aa3a6b249359d8494ee0a66a65720bea31ae5e5730517298a72cd1057f9ea4e59abb0d64a9311ae7f8455cd260a29aaca0b312b33966a242e67225f394646b973594aa757a2466b4bc9e913050f282cec1d6b22ae0ad711997a422260aff0ab88bd5925649cc7427711a28c9225394dbfc12a494d9557f86315b052547fa62852f8631ec5692a4292e76b90b9828ff908ff9cb356297)
(br 93
(k 9 15 0x46c33c1446e929c91b19c9da2bec9cc3c8b9495b91723ab7899eb2d2928ca428d921136264b15c9ff394e84c96e8f112ab13a9b034aac55a26922ae7313192f596a5c17a6f8c92d8289d6489693b5713aa75591b2745c9fe37c145096e559367acb45c99a2e4cd328cd5ebed123fc4699a58ae44859a5c889a5e90962b564a331b2321ed9232536325729d1575b8b5648bd4d9eb2d4bd344d5597a83d93e9728489a343b9594bac53a19c5356f1b05cd364e4ba75f65145c89729a8d7f99c28c4ba54b14fc6c4f89f3389f2c4ee234619ed4e2c4cb27d2e9d8c82e53e559dcb709f2c4a9a28977f88d162cd5c99e0a0c3ac855d5e26bd16e25cb74aa271d05baa68a56d6355c165b310ee3784a972772dd5611a5a8b52665364e8d0df6382992b93390549c4ab0e5a2e461cb424eb9a6a7b1926a98a7a4d4b50ee4ba56b30f4e90f25c44e929126244e6a227356485ad3632b933636f908d24e5ca8c5cb3425c7746cc48999a2aeb2f99a8b924ea3888a6ab2bd0a2a3663117d844d2499292bd12a61be65a3fc4bdfe75061af5474514d508b74689f4ba563213efb1bc81186ab040a7d9a102974a87719c4f9129746ae4a28cd0f644ae6421325c99ca2aa6624ec46d35458cbfe0ac1)
(k 9 14 0x126a921ecd3042d4cd8d822606c124687a36cd4d99c24e0a4151223a893e56a1f281aad0560844a3a7cad411a894dc147cc3d9a731fe8d88d292bd608f91828daf59a2549f98269182bd5585ca0a892b49f86b8dad49fa36cd4993f0895ac6c8d93f46d9a9b58a5c26ce619afb1629b40858a6c1951258bed720bd0be918ecfc1cc8717cca48a245e9f28eb155614e4498af92c43990f44a7e16219512f59bc4636a314e4984e8565130560c0c66a322256a64c6d3646c4d9118dcdd462741ed3f050963d93ec12d44bc44c14cd4daf42756ac94b8b546c23a9d27e569d56a970b79f84167eb709e8ead5124e91127f0527ef962a8d56d7021d8aab9f8a721c879f67f4e855c0c4394f0f3d90f3ed9a41429c9d4dc3c25ac514787a326ba766221c10e4cc158ad79f93f49df2ab0771325898a879fbed462070510581aac4d87f55c3c2aca340e3226c43aae1e7da7582c31373ecab16266cc4224829fd56c19389b027cceb982aa420a4aae53ec10674d8c12e53e1cd6ecd1521f27f1366766ac427d2a58a761e26c46a0ab72a4a6a3ab511e3f88f26cce5a8549424dd0510f233ccc59ab12624790e9d3060625422573051058ead4878bd09f98c14f93cb344688292ab93353e3357ac123a2f4c95ca752ecb)))
(br 98
(br 153
(k 7 13 0x698f530d46bd0f6c941428cbb8ea3646c5d99a3fd531da6854c767e2658291d0417669c5e9a334d391ce45d96210ebf0f6c314666ade7e60c2419ad31febf8d85b986a3236bf0bf28c9f35e3687b4d7a30cbf1fed35882dd4666a8466b4c1dca78d8cd13e3da8e6e5b9febf8e845adc609a649d76ff82cc414673848b543d9a6b90f618b5186c916e6199b0f5d88ea8c810a784a1e8f23a9d09f66c6da6f9)
(br 158
(k 8 12 0x48cc14dcff1ae2fd76668cd699831b0c3669394256a334ff425a6b10d721e93c255610f49d4660c266e34c84aedff0509d5f93f1af1b2373148d560734f932bf1411cdea84aad821fe9911330e5a51e62ab5d83da828918235cf6991fe2aca74388db05ae9f1317fac495b0da63d42acd2c12361a55646cbf34d62895ac4443d1b5b8b1186849170f71b6b92b46d237aaaca76984e8f555a2576c916e558b72fd9a414bf12749a22ab518c92ad764250f10a49c5c959866bc45a6f9)
(k 9 17 0x12502a64a7ab1e264158291d048b8619769d0bd51976ab045ad47928562c789ce463946549765e8bb5fa463353717661af455ac61e0ff176bd1aeabbb9a52f1ec69881c8d8eb182cc42ad925e925588bd24ab14485ea0a64c94f605da255628cbb978f6225630598855cb58309123558c72ee2648c69cad7e157274ac5d8ab28cd32ed1254cc434deb231373fd3255b06820ff2ed1291b1c22d8e2edfec1176c9182518a5c4d8e5dadc9f9824fcc195882b5e5a1a6f5918bb34ca912b39a4e54cfd2314b4394b2ed277a87f1cdfec1a0aacd24b41fe6b9eaab63cad233d844ad4a31569882851723143314250e08b50956897ab1cd35889688b34e573f21e2eca35597e4ada73161c4461a1e21eb730d165ac9b8c38897b4b5187335ccd256c369869b0ca2b357643d1124f090a3a59052d4a1459771363be421c89548969fca09f28760839926bf2dc1121fd32bf6087f1ccd754aae3608735cb755a63131562ad6f230d716e6baae273f0772dd570f0f95e848c748ebd4cd4c911222996b839c44156996b99b412c4f91327c8c09cccd44c756f1b51866c6c4b5471322633444bd51343e62257394c612b1055cc626424cd8dbe44bc66a4e2648e6235d0996c14112a1518a34c8895b86b90939a84548e72d0a344bd5562fc668e68926ef949c758e0ab96c3c19a7ca64399fe6baf466ac6631b14658939558994e6464c55915651d25094e4f6186a71aeab26ea30e666a4df31d0ee5187fa4d7e618a36b91b2972b5392314b55cad0f1169844c3c89ce43e5094e63b2f16e2f4c98491d7a98645c24e361f556b7132c789cb418f052fc25ac744aae262ac53b4c44849d3d32bf8d87ad04f92371d87cc5775b)))
(br 153
(br 88
(k 9 14 0x84b2c65aa43f96ecd28c33a128daec3fe42d31097f96e2751b22e7fc25764649dc249cc74ff69a5c2dca98ea362569b8cd2e5a7179c866c6c4286690a9734e0ab990890c1465cdcd3196699728dbec9ba4229cf58d9ec8da6e7da867aa5e134d0a98e85fa1ec319a4bade124144bafc7fadc2e59ad390cfc2369719a8b9d8ff22c3fd6a66a6e062a42a5034da743d536975f87aa3ca91393c916cd10390a329d65897272ff1964dd3e4bb348cae5a7231057f84dc0c26e467fbd57e3d49b0bf43d369d65882bfd864150f2dd46424828a3a6e7987a128f12343cf2b930c40ccb8788f10f3c92eb982add9a4143b96f0f28e5bbec2de367fa844e9475c9477fafc27695215055ca367fa5d7632c8ecdc9ca329d1574d87725d9b1b05d9dc8725d2a5350a0ce53d1c65a1e0ab91578e95782bfda731157668a13358612584b244757305085234975cc642757b0f5d85ea6c554ee4bb3416a82a4d9a6191b9da0425d314d9869d2623e926112975e9094648da473142ae5a610ed324610ed38b89f87b344256a4150f66a3c464c95d8932328769ae596f9)
(br 78
(k 8 13 0x2473916a32cd77d97e2fcd760c2487982c31961a64bcc5764c4a92ec975f86bcfc7fcc5871d0bb1766bc6e4212ed330c988933d5314baec91a3212e5dbd662bf8ea6425eb2246b913e61d661e176a3206bf8e89bc5d230acc74c34a9470f9c8b525cfb32c87b0c968a125d31878977daec60898c3d86a31124bafe1212aa3a3a18695accc497861a8eb2c117e2fd3634d73238caf434ccb43821d72cb2ecd7909095f84d9ae5ca428909dc85726b9212fcd784a5d1a224972fc25e32d30a1c25194baee5e1195cb4c8ca127faecf621287a327b61b240ee4ba6d7a12ebd5c8b53244ac3c5a88f648c950a44649269b11964926b95d9171725ec65ae21445da6bd29651a8586f9)
(k 9 14 0x2365cadc26cf987b0c2f636262bd5cafc08b98c3d235b90f6184bbfc4cc6d7e48d92a91fe5f9ae192d74b9f2b517e2fd3240ca12d56e1070543d863fc9b35c8ca1ec35eb04618c34783d5329b2d4c11ae7ab26361a4930897cad4449f24ecf524d2e8d20a263050d73d30df2855cb4c2331d11764c251e0852d48d84b25724251d8d9fe1057fc84a0c6c21335468f53fe83172867dc751222425e0a69bfc969a67dc744ba5a292ff2e5a7170b5414bf34c9396efb44845d6e8f20a64ae4ff4bc24225922844f8f55094e89698892d53d4b866addf71ba688c8ab9fe9533444a36374121e8c9fe16e4bb3636bd0952a43a9ea9905bbed2a43dea898d84ba55721125cafdff1d2329391d30c16d0249d269f5c8abc7445a1269c85ff0598832e328d9fe1fe8da1f4921eb9143099aa344c4f57f90f1ea50c6e6a992321864f9434c51b2111a27d03195c9ff0521e8b9fe09766c3c1dc9766b4c3356efb8d88146e32bd60884c5c26e3227c47ade1e3052d26ccd4b866a7da629d93450a334c974d8d31470f8490f13ed366c6c49e0a8789f13e8ec144f927194b96a097429269969885232b564ae5f2bb)))
(br 158
(br 93
(k 9 14 0x1ce234b8bc243062ef514e4b98296c4c4b5f240cf560c9c908c134e2e21e64956f93048488160a5e4eb90c944845d3f112358212d8899245e6b1316264c9d2e12f2d2331310996c5c879925592f277ca748894b297470ab9690598d5e2625a245f7134250593927424899ea3d47593a5cc13e62f6103a91b3188913227314bd278288ba4e97a5d920bf4e8c32dd2b2d44d2f04da34c396c5c24d2e20a8ca4d1a4b4935589d64c9df34514e4bc8494b69c5c55c9d122431326b1707d8ccbc4154d8c93b84c9d2e0d325e77192af130992c63282c9e62ff1494f8b18d6479f74916a60848a5d313063244d051a1ff170ff3d4b9a68b922663571565a8c12251ab712e60a929f8885c9ec970f623284ad52e57232234bf25d72235126d588214f544a5c4a8cd1d47d9a9117ab0412681a5485a0895216221a65fd5e6a1452d235eb314c82c51e7da243a8979acb1429ea2c49d9ea6b5aa5d931b)
(k 8 13 0x2fc2fc8d8dadc8789d5fb0c2c91e2adae0f51a592d74bad45593246cb55b90f2ad862d5aec10324f9849ae9395864bd646424d78b87ac8ede30c236471112b61be4619eac9a2835d829f234305ea235726ba646b9eac98db4c8188dbd56e206f53fd961fe8b46c7fc0c7fafc0feab23dea0feab849fecb4481ad371b3fc8489d26d0946dfebf4b90916b1b40cf52e423e0a23e1e7d88bbd556c35188d92ef540c1e4974d9070f236fb11e22dfe42636b530c27c919f28f87b2d9a223452af1b05a9f66e45c8722e7d558972767d8dc244ae224c606c322e24c9f25e36cd08d3b94e40c46c452e1f60a21c43a2c974a88ca463ca1c53c4b94f4591a366b22225ca78dcc50ab92224993f10343c8c91a5cd62233f1214e597233e88510b1113b8ca470598bfda6b1))
(br 88
(k 9 16 0xa930d3a9b07ca628f669314eb2c16b1165816347b2d9b31879fc13133a6d9643cab6196a0b791cc52166c0c1eb375a92340d9a3358648c988cd91c0c5493a5cc3d968b212669722622864b0f3ec92aad86a30ab89a5e49d214951214587c9d19495f213a5c9fe879f68d09b4eafc1dd454967244aae62bb0bba29564943baed034e945262ab84895a62ab0ae215033f91140d0e9d6191766895c4491ce52113b9187d7cc648890f21c674a87cc650f2ab1142843a429982cc5724fc1126720642a1e0a88cc5fed3226424aac46564264a2149530d093d52125661a123ed099dc642aa7ac46563d64b3f3d91324f0905c9eb4d95c441ac469f47aa86ca44e9b2119b25448f540c959f65d8f71111914b43d1a4195669c468a92ce488842cee32878792842e61e9d2f90534cb910e5cc6466c3cdacb0f544e8244e9a05546a548521ef588a26622aca30fb429428b146459f40f68d8888b4a890a6299828cb28c46a2c539ed0ab913f4194641516cd91849e1e21452c8b41ad6273917293c443a92344c65aab0f428cb82cc40c242a2cfa414469a6855c92761c648491961c95f2c7)
(k 8 14 0x7fc647f8b93fe332f20a6497e5583eb253b130cda091390a5a3fd139792111b110c941642938ff97a5b49a6a244c8c7509a60d23da54bd5591343d1a12b1141436a34559febd308639fea120a6f43cfb2fc909eaab3a834aaca29fe44c7b55af43358e7fa643d58e7f9411ff051eb11368c73fd328d4485ec3d130d35ecbca6a6a2fd1388a349a90f44d7a44e22c34ecc4286224688d5b891234890a153bfc3ee128ca757a17eb906f829a64457eff4c82357f17113134b423627310d64143a9ad4e282892262e60a8d3bc9d56c10a120a8c9be4e187258b8a10c95c8b5324a1638a2c653a6f0934eafe2611e45136c928a9aa62b91312861230e5ac726a96a32514c798a761ef9)))))))
(br 97
(br 124
(br 153
(k 9 16 0xa72be91a3c23d7a2c596256af28c8f26ea616c5195e5391e7b10a9b4ec3c578b716e53b0458aec4a98a1969539abe8a1053f916cd058d4d194165665abc163538c95f24e8bd4e0abb479fe11795976af149a9af52d0af296bd338f62cebd2bc93478bb2bea7194ea0c62865bdd821265bc157629c9312a42aecc5518f72c487b14588cb7bd4c58a8c45d632aa7284aed0216e62c1418b0916262d155e87479fe3dd0705da8cf7a2c5c17b4ba3a2e52c81af82d977673dc0bb654790f4ba9c649ca6228d17a4a6a11f4b4d433a4e57d6551a068a2eca4974814d6a70f1360ce3dd15ee28c8fa5c8d3aa1105478a2bdc7f91eb1428a2a048993eff10f95a3d8a1731311e5cc143b9fe4991eb120ac55d833a2c6b0a14394e7b13d9188f9583990b3d3dabc8ca2e2be8c99e2620c3aa3d62bb4eb241fd462f42f4f2cd089c557ac15387f22c5e96322d42a36291724c8288b62a852d25a28aa160af5760648b6b92b293af50f4b064ae50a49cf45397222ca72ca87509262ec3d9fd7b131265e85d2f54221d2745c8bb5cb6a34ebc41fea15d8f1538a1142ff5887ba6c4ca0aa75c87fa4c7fa6489a2a8ea2e4551da99fe78a858a28458bfc4dae57a1729b3dc3fd62770bd4e9728718a4f4777f93aaf3d85dac42e53a284852f5628718a0f75519ac52edfe2ed3aaf0932589d13a414cd42bc4d62749520a855da9e0e14e6bc54b110f22ad7429155eae46b845dae855398af123a4888b4f885284936ba754652ccd1725eb5c4f9464ad5ec511943d0e17b1d43dae28c5ed660e9d0afcac57c8cd6a71fe24c511332d21e838eebd4a893126992f59a14f5f27cc982aed1ed3)
(br 145
(k 9 15 0x358a2cad1eaf15e2ad8f1f02dc3d82519053358e2fc9fac72b5785ca14a123da71507b579392fd3d17e34cbfad8a355abc28e8649d1ebd0a70ea2bd0e6710e5ea8e2649cc71e28728abd44696a18a85591e3dabc4394ea31363d83da1ca355b1e3e9d087a8d9624e9d0833251e8510647b355e22c6588f28a9d50a8c649420cda29e4c94787b4eabc215722225ea1caf4eb4c2147545b1e8e32c32cf2558ab27542a308b27542c717a19d42d314e4a8c7274ab3e83da75422751eaf8a82ae7e23a8f2acf24ea8c274793d89d55b1c9a9639e8ab9f8a13244aaae72af8fac46685ebc45089f5ea7427cd6476b61599c93e878faad464743b8358f69d2ad0e1ad1ebd13a3d8ab518c947c45a62829e84393ac934c3a9f6735b1111fe78cf67e4568a45e732b27a4f4324fb39ad88bce63eab57b1420d3a2753e264a127c835b8af0a30ce9d50ce447d4e578b9275469112221d3ac913a3049d4f96f4b358ada844ca04c715a09ea19c94564a969d3d8a122221d429d10e4ca0ab915a4c93a2b4a2a7542c7458a122a42ae45095a3ab1c5151588a3e4287b28d425ea7536f7)
(br 149
(k 9 14 0x2629eb145c94b10ebf508bf499471734d5ec5413555a0b278f91120a2f5e3270bd538bd32cff0f8ab0420e0a7897e1e4f132d1547e1ecd17e3250528b0f1e21ac879e282a3d06334f15fa9e7a2ae3e29c9d28a5393aa10a787a0a29c8745de2830873ea2eab035a74ce65afe2a4f50527a2ae7358e2af128a54cf19ec3c43a0e3d91eab0f6274cebf62abc66a9619c78a9e7a142f119b1d4441431378a974714e4986757cf58a45c7d0b12f4a3a2ea1a28a12f5e20d753a15726728e2bcfa51d268f8ab4c6999aa587f24e0a09d89a8466bc4ab88f21562c922e58a26d316e2dc7899250a3e2e34cf113aa133d2e8e24c6093a2762f0f040b34ced33c41275090b43378679a96e20d1726aa2c9d27058a8b723cab16eb133452d2754cde64864a157245d57058f858a3cb92a6127a6a3e0a8309389a1ef111196888a5a953495eab10a96a2e45d26d30b1136b94287b0a22c62e8f4eb267abb)
(k 9 16 0x6728c7bcb419ab18781fe1ea37bd0c117278c93117a9b10a8b878852f463a86964d53124a3ea62274c750ce5a613a78a8caf11198b4cab08569855c9d5eb19e91903a8de3dc3d3aa12622969d92bc49aa4a27662d324e9a8a1928f6084a84eb2542b242ae4e1e293446863c4ab1a6852549d6b88510a9d1a655c46633d5d83c54622c45bc4ab5784e9e3476984eb24f120a649e33d5dc942ac87bc5461af4b1fe4e8bd78d1da6156951a6990ce9ca8ea121e2f5e29d5dcc46490f4e9560d655a74af156a32b6a3a2de32762851d3aa114213aa187cd418e87275422ae9fd05565f8639ae5b18e5195e8717652e8e9d7885e89d50d1da725050d2cd6274b931c284ce51bc51628d56465052ac3794633a8577278a850aec4c577530a198c3c98b4c2ee4ec914287850c948894750cc5a62a6a2c9d92045b24bba2c9c42a23318ca742ed9214742b4e62b908ca1e9d1d469a1e8598851d0ad392b1dee21c9b0f64da74c718e4c43dcd53aa127a9c87b2ec5892a4e49f4ea8e6aab0532d94b3d8ab57892d2d8e09fa5abe855db244fd4b51837a157628c4faed5663c163f13))))
(br 145
(br 123
(k 9 14 0x4e453b1c4f9063254e9d13e5393a4c972c117223e3aab4a10c950a9d8e3253b2f1ea204b9608a113150a0d8eb70a32767241522146b917a4395e9d808a90a124502af14e9d64823582b70c15ba0460952b926a5e9010cea717e830b633a7e222fd929da59ac4e6b664857af499325023242c4cd1d5322b71f46d65316387ac044cab443a0c5395e0eaafaca8ac94e9eca68ad828b1286af64945119a2a84464c9a2c453a214f511a28da6194d34569a1ea9d34d154cc4443e6235a23055c8af2862c49d98c444ca0a2874564a858e8b11a5e8f234ca39c8a38c86728c8b97a1e4831eaa143c453a47c2157e4683cc544ca15a7111a647cbf51af48f88598c157227450a6287264308eb0563a6c254a13255e3154607b9cabc2f582106b71ed5e2f4615189164d1502136c120a216225885f5ea8d72254873250504a94d0e418953d8ad51ac415e992859275639352f4968a6ab6a39ca62234bda2c444bd8a9a91910f11a29453db253afb)
(br 98
(k 9 14 0x4790553933032222ae5a3c44c90eab878a781aa45081cd92ab878a781a74648c94e84751140cf747559056684b50e3ba06a903b9ed525bb25e28b0794783caf45fa653a40c34cb4bd789012b480825af4b18e88fac4bd569e451d164388b4faa43b93e9955a8c2acf151916488ab0a781c14b1056aaeb2bd3c8539d4ab1571108750956b10ee1acab1ed0ebd9c8870d68f11f28cee47aac478853b90e7b4c88f2c41628b3b90e23e7947aac3d51147a9d92d320a24448bc456cfb2ae3a82880a3d6279ac89d3c4ab0ab889621aca34311651d57070ab8e8ab888f1829ed520a1ad9f6750f25491340aac4e917408a920557110f678a562548f9e556bd1422851e28451d16a911e51e3a7955ac672089d150a4e907489594787741c8720f333d8f145d6c4789ecfd6340cd64593d40cf72b0f65b891276b61ee3efb09d3d84e4f2b147aad92af)
(br 88
(k 9 15 0xb714e4c936672b699a2c8187ad0d0745aac0f52899d1621ef50f633c0d0e9d13632d1e14eff119564673ca3e0620a8f1335bbfd16cd08d0aaa19c845d43458c856c5c43af4f24145e89299d960cebd17a65d16328d23a21c21caa599ca84428875690f1f71d5e9e51e10b0508f94f05568fb43d7a795c89387933af45091b1713616465a3d1a405f64e456c6542874e90f1ea4ec0456d4709f1f4394747ceead55a8c41d1622c5ca8c45946ab3b833a84c917a2560642ae44062240c35a15929d0c93d946ab4388511a1ad0ab920eab53b4c4a9063c9190cb8bce54210aa164820d2a4ad326b32c3250a4c9ec838c9ada2dfe10a10b3966a84465114150a3ed7a17c809ed9a793251e06728e72a13243250f2b24e43bec0d6793251e51d334193946493a06a2b250ecb1060eb395087521d927b4e9391933d272a0a7aa1c049ca2a4564f5b047ce62e3250f1f1413c81e6b28f5e835a1c649ec834e87521c8341c2aa3c81941b1b2d2b4755abc2ae222ac8357853ce453c6542254cd40c4ac4602033a14a28b2ac2ae731d0c93d8c9458a355abc1ec8f959f70310a4a88b146fb1166d12a7b4c89555c468e2ac28df62d8a355a1c2593f2b339455f68f23a25455ac85b1348ea8a52eb2ad262853c95e0ee99255a60f2469d43e9452f91ec94e9ee3ec7)
(br 78
(k 9 15 0x20299a3e790d38bae42848faac509963eccb57c5e728115e81a3e47cea2631f4287d40c7fc7e2a0f6af11799a02f52731f9aa648c9194e62a0912bcd39c869ce6b3178f89ccd449c35bc66a256735980af4102591bebe32c5fabcea28c81cbc5197f595e93215223c7b32d5e750f665aac992b91515619d7b019390349e0e102bd2647503a9326b81cac28d7a9b0469d4bd26606579467b1a64caad4e40c89a841f60650c8496a0701099152979d4f71f63c745588d8782ae723ecab9fabc8b8ab2654ed315ac71562ad321ec9b27254aad0f0f8f852d0e51ce45ecbc3d94e5ea54a58879a68729e72f5808559eb390579e4a19ca045ca72bd27ea3a9634c8b9794ba6853bd6721e67a998ac4457851632a120e3dabc458d619d370317e439194855ecb9991132c4398e53c0c4f4eaaf19652e072516f2deadbc52757857bc59735808a740c53b4c3da2e27a7b538444f7131033d90365d650eaf04dcbd0e26d1e4bc54a7281a97593db1e3ec9)
(k 9 16 0x8b27cad043c0cf578aa447956c108f5691f23d56d30c92a5364c92a8fb1c2544a91ebd55854b3423d56264a963a563a2a49964abc12746ae4ab608f52232715703548475569520e5b9113d62e41d2755a34468ab4aa6420478a34ce96982bd5189522e4c833a3d7aa31324692a41d1e43aada63242b2915e8f528e83c749ac9d2aab0995ebc55e6b19240cc734caf95956244c929a55c044a88515a4a90b05349172ad0210a4086b3ca8c40abd7b152182654264abc4c8ea64b4c2e6066689117b015189940447942c96985ca0679172671e2cd10178972a323e80b1cb74b19a818cd4158e698c734caf25833aa440d3264972d328a0bf4c9933d7fabcd72b099414ce2f499668b90f2f15190563840a227908d88ae44298e78a65a69b1434052a47d070c99e881cf6b22cea5d053d80a3da6ab3689e97278c0ccd2067aa3e9ea8c308eac71e24ae0640d9a17eb95181d6b31f63cfc23d5a5493d20a66b1c8a8cd9ebc53222acd50abcf62648ca664f55e0f14dccd3d818cd19a56c663f0513d829564092b11079ac880a2af14c9451e333455018caf582a7)))))
(br 127
(br 138
(k 8 13 0x10315e2be7b130b6a68c728450abd62304af5e8b10cebd2ae07191334591d81826683332ac58b2d5ebf17a4745d9417aa64274bba597ebd998f51774d0c74cc74579315daf626f10b90cea9938af23a24c8b6bb1cab931a5aee264f5792bd210c15dcc44f682182bb47e62a90c12ee62b911620d5e16e214ce5b20d77499985faa4c12ec568a98e92f5da9c2ecb62469622d7eb725ec727ed781c142c47515e5fa64f63351e2b4288eaa10eab12962ec9b97af42ec9b22ca2608c518b4d15ef53da64ce8b8af11e3d9165dcce0e4bc2851613240ae53623ead55c4c1f51f568994e88b58d2d8e2268ea22a112a47aac44e3a8887526a979a60aad226465394c696bd105499564eae5aed3)
(k 9 16 0xf10b7050af82cf41e32199a741d4ab64921698a0cce0ab110534c90b24d615ec915257c16562229d23d56c515e8191340c756491340d560992bc4c4c8eb1969857b25050eed310581a9e7a2435f3c42bd4f050eed3998829e28ea230307564a0a55abc3b9aed3628d302d9d60627b03668c9212756387557a9c4644595f219588b2bc50b4e2634e3e20aa73c66610a66a64429ea29e0aa91a6959eaec20721958a711ad7898d319c3aa06a71a681b5e7a4252134c53bc6661af030b96bb4c978d7428eac98fa742be568fa3a4141f53ac909d5d9a699908bb24295abcd388b169a7b0f1257050a59d505819ed4e206bf20665aac65c156249c2446782c0d8a4641d46735e069a9132fe3af14e8992ac55c7d8e23e2ae060f69d89c648e935132f53148e9034ca7642274bd89bc4236660ce5bccd1684c157656c27c9ea64a133889a842fa55aebb0f6638512ac9923e89af5ae9d14b5e93e424995d826626d755b143b8836384298a992f44cc4c18b1d416af3333ac5a73105f957414655e22c4c90a9cabda613178aae69c4d761639592755abcbb0af3db4d8a0b182abc8b242a082ca6a8d788a4dad5758caf82aec314a09ac7b578f12c516bf2423249d13282ac4f62c51620a8f5db4e670714b16d7a1e4a5a845b828d34e8c72bc1d69b0324e81a661524c9ccc7a5c145c92f8cb4e3e2f4a6a225ea068d25e89bc489aac27e262225eb5c4c97a6797b4c5957a888d769845cd72dd1b4d2634b23254d160b1f2262345e909485434b0b74696e0a27c47d1a99092a2e7f5ec24b969ccd76c1))
(br 130
(br 138
(k 9 13 0x2b4bd0795684592669508932dd23490915b9072bc99d7d27190fb49a220bb2f8d641ccc8bcad6ea924e49d2b888bd2c6624c5114c8a124429c93439e4579175da669224c5d90749d27538ca3c2649153895244a94385092349464a9378af17648834b4d5b492666a1a65db5c54933270a4cd68a93c5e22ab0939592b5688517621562b7039aec835082be56834aa4e324fcaad054922690a624ae933512f1167bcc576b70a795a4e14e5da1663110838988313136b4e56934c860cbc2ee631327e93bec284de5b9318886f20d272b54b1c2b449a6abd1334ac916288714e5dcd57a69a48c510a659bcb713632d061d55a55d3149d8a93548bd2ec5397b352dc4c66617b319589b214c789a4d32f114918258b2e6a5b853962792662216c6f0fa45b4d264846f2dd0314660b2c7b8a33c8bb35d1635da6930bb30533114a85397629da67332c256d3a4c443f8a35d94e6f0be2d9f635c7baecde4cc83cada6930ca5f9a69921e639a65dac50a22e7b97ca48a798c3c7b9173dcd73f8851e4d749b4d7ab9)
(k 9 16 0x872dc7331c26de2157658f895a3c88aac87bc67aa71092a4c98f90963ac4116ad28443926a978847b4ca91aea355b1463bdc5b98e2e466bc443d725798e54c7c9597278887ae5463c55f3d538cd222324a98faac5690a21da6b931d6214e47d0e34daeab029d5248b2626f1628589f6c77b92f4ac15f1395cf45d972173133b889a3af153831626f15bccc2ae0627eb735d46578c935da6424849a6b926a9694e6baac34dae5b9cd762ec61242849d48ea12b163c7cf7a69ec176ab3c65615248bc6260549b4f1819a6a7054c4503558a978b144c96e879275584297d724ad3e49ce6bb9e8a71e249d7653974699763c4b933a4e34d4e930852c57240c46aecc578ade6629cab14e629cc2dce6cd0a73152229e1e4f8ab6ba8c3b9ae5ba12bb051ae5ae1cd4ed31424a8afa54c24d4932dceac78f8a32ec5da1eb91f6c77bcc4484245932d788bb1a6465768f1a658847b4d76b91a643c8b34d8a34d355dbc666173337bc1c17a56d65e25c863a649517a5692a6115b650959ce8a5658e559d63e10f40d563c4ab3aab67a26a42519a283796e75a6a3c24a3aa34ee53aac43d1ab926a5b83ac2412d1b592dd1e4c498aa48bd65e211faca6a8d5cccc3a8b94a93322e6b8559d4ef1f0ab3b91e37c0c35e1f1111e78add1b3d5d93308d14b99a46b31f1f727176659117dc5c7db1c32d114a86b9acbb46ae5eec1))
(br 136
(br 96
(k 8 13 0x875ccacf22b4439f5570f0811e55ad30c745d2afb04f57255cae1e4ada64ad2f7d94b20cab34c97becd70109549d2b879a613e791155e91540ab556a724e8786113e4bc8bcd55b4b6982e64253499988b997a55f6f712a454455069540840ab4952f45b93e3ece645d4d47a368a07f23e2e45a1e8d5c889cd5151173ebd556bb11f5147b88d5da8489a0e324655645cf710e9ecac8ac0e1e28b190654391ab90bb9aa2a10e53d2dea99699152265712fa2c5c3291a23497a0d3ef723e7b9318ab1df69d)
(br 138
(k 8 14 0x40c9384ecbe0621cb71172740c55abe56bf0aba3a2e7b9174e813a79a38a72a451d0e53a74c7a5cc6062e41e4fe284b15dd4c2ad62c795c3c9f86394e29d77319784bd4e63c7c51c5e962fa5318e5c99c17347a5a3c5c89963cbe56d31ae51c69821d5269d1cfe5d843a55ee3dc2ac32a64bdb483caf6ab474ecc61e2bcd317669d1cd717657adc4e850d3e4220c4aaaca158b1e5623c274795195e870795197657adc98b1c54e62f78f80cf2b1f53a146795cd3c9e8adabca39ad162efb)
(k 9 14 0x43cd34f98e9d21e559463ed1f639a6b109927a83162d342840b1d3abb11f0994ecbdf6152428833ed2ac71473393e265769d89bdc5f9562ae062c4ab1a5a6c521e34cab2ab2b3ec879f73d5890f08fa5b4c6388f06556a8d0efb8f84eb2421626d3146172854c8ad4851f13b2f4397afb7b8c934cfb192274a928df669a1c699f6bd23e9391f49ea61a68f1aea3a3aad8a25a953d49d15634d0ab105baedf62ae1e3d5a73d04eb1cbb7d87369c7c6982c58e4ea55f6f70a355850c25a6c5989b48ca1e4e47aa64bd2269592aab0fb43d3a47932255573d58827592ab43c2a49d4398efb085588c74eb4e3e324bf064942874ebec4c90ed323e20673a3aad8a3eca928ad30b17db1c8c9926985ad7784a8a877da75ee18ea727a1573d4a8d37aaec4292a438c74cbdc5d8ab54869ae4879f6699eec7429eab1053d2cf78c9473de1e7d8c734c97a1ef7418a731d769d2267b97e40d5640c4ec4da6c59885195e698ab1929d9e8d32ac274a169a33475d8d31f66988729d929d14ba3aad8a34c41976314a764a75ef1318a18aab8187da7451d56c5578a3a0c4b68eab5d855a547d956b14058f2b23209d3dd7663b26962dcaf192f712a4eb1df60f764bec28c853b98f4b69c7e9a7b)))
(br 139
(k 9 16 0x5d8f54d99733a09338e8508cd3ccae6b0f013ea332e92bd2c4f22c552524ab4c8b1146bd5cafc7aa3a26d465d94d4d49ad253a26a5daf52f0af4cafe56f10f1938bb2bcf749e9a16f214e493d056229220493a0c9d7a2bcb0a9223ca12bd022c43c4a14e8f36149c9c47d7657ce63a0cb4ebdcb1abc276961327fb19457ba8e6afb0bd9585ea15535049d17ab93c65e0bd9ca9281132f117ab9338a4a3e1029b1ad7b4b0b9206721734f9abed46d3046a75961622c6f11cd7f2b03253abf99b2c8a98aab5784d59a89bc48993a8c89d649210b31378a0c55e8e1acb195aad7614262ce4418ee29c3c4ea668f1509de66bb2ae1e28497421d9b39999498a8bf336032b69c1c47cea4a893becf18a9ea1ea2aaa2cccf53a88f2acf59eaecf71eb15a0895c652d1193a92709ba4cce2b4123219b498a8699f715a0a040f11d45d9e239a766755019abb479d45d88339a7667458c82544cd56668fa765a47c7ba3e9d4064b595e865902234a132d3a235730f09da58b9276562049d2e576d30d38fa2a52e020bb1328d76ab1496687514966aec2f45bac9729d99a2a2b2f5234ac932bd80bc66ac1)
(br 138
(k 8 13 0x2658e2bd035493f51c4c24e9d2ad524acab4c8bd5c881a4eaba0afc18f13bc9ea548c718ea318e44d56a92066597ab99885c93a9ac4e9215f3316f5588b116abaac328f222c7b28d429db5850a6cab09d50aeea7139cc3c5692b4e851c4d024ad7a207214bc4e98e55c4e7228c9ca0f5325689aa651b1d321e489ce449ac4aaa6487a0e0f295275aebd5cb4c8789d5d87b23da609d87afc87b351333854c0ca30cebb256af5b887a745cb4dae15a58942d31310cb3981847ce5429d0955488fce532af6384ca6b2113341282a4d1e4efb25614249c9cfb908f5978af24cf58989d5c849df62f656bf0c795a4f210a731e572f14e2dd3663c4d32f1)
(k 9 15 0x4b4818c569d1c699f616efb81cbc2c4909626f5d83c6af01639193c4fb156334b712ac77dc06072b12d5d896bed8e465454bc7dce46b96e2558f2d8191318f2f2273969c7caa8b17a98a2e4f13b8d313af1a38bf3c54e2fcf15bccc5053989a5642490a129d282b199869957494e63e505190a155ce48ccac8cc0c5c9e22e5622330f19c8c9e2a74eccc64a3287881a749ca32b1559a71f2722bd925f9a6273132730355b14f73f0ab43c87cb43db4d2a18f0f7a88b3a92b43c3a9ea1ec8f4ac0c9cc4d3a44d0f10f9caf4cb1f68787b69c0c87bd56226c78952669ec8c8f578a1e2e5a6bb23278a1e698cb5f889bc50f2063d4bd0eacba3afcce43c879ed4e57c8f2644ca8dae9d13a21e9d3a8d34a9eab1998639e4638955dcb4b5a662acc789c3c4b606878a32ed6e63bec558bb40cc78c9471af3314757d4635cf713879f69d1323d495308a34bc29cba4fc4d3a12b3958b4e3e44cbf12d81aac588ab3c932d343d8b310ab518bf2ad5e22ccb8791943c5195eab81857ce4cd4ac3a92b0369846626830af2853a23e070f087a74af899612c606ab1ea5095e23264aac98ae4ee3351ed35d8c92fc45c3c5d89d8990995b4c2be262be5643d2d48496ce606ab1925f864abd564253969d6d8a15697c0c3157e2bc4c93ac725e58aed923244868f032eccd69cae0307))))))))
(br 100
(br 93
(br 124
(k 9 15 0x9d8fc5c4faf4bf11e1a68f5ac1427cba5fc9c1a68dc962e12244c157a234b109347a256a4ea6c4291a21462afc51656f75088bbdcbf4e84bcb722e49a3e8f2b10a4ecf449849a3d1b276671f4d8428ea5ecac3aa7b1708f508f75bd4c3dcf69d2ad1b48c247b84cd1f054484f68b05049d4e5651636f727624c8f46e1243d1746c8fa2ac50a1a7172366990f99ac4bf22e0f649d1636f74e82260a7b97f2b46c82ccd8aaf09f31858a7b458b9330d67b23c47899a5e6b3dcd53a4ccd324c4088f11e33c7d130513e23d26f75a847dee28727147848f79dc7e0a931362c495a86f74b869a5cde15f052aab149c5d0ab91a610a62c5e6623e5e90941ccc288752f4ced39793d0b9af8b92beab330af24aa199a764f62ed358832d1b2b11b44b157eff09b4289b5e9354955e16f3326616e55ad6221ed5e13b335e9172dd0b79358a72748da7cab22e24d3a27c935a87b24d0ab9a183a9564ea444e99c2457ab7212a28b74d8ff48a15422242ae4a9113648a6a8d126494f69d14e4d93e49844a6c915bad426cd22be123fd1b4887b24d72858f84490a9f0b71ed423c51214e7b4e8b71ec2fa7c9342abd8b13)
(br 131
(k 8 11 0x932dc5fa26ab16e46e7697c042069db091309d899dd5621e9d3d455ad5734724a8ca4e50d3b8e94731c96bc62627c4ed26855cc145062650d6334c52d3e15e6b13a7755857d5d2713a389dc6c506569dd8c5ca124d5ea9dd0c2e69695b4e020499f5e3130974f9624ed1b090234e6bf8d9e2f512d09d4fcd4b22d5053e90547ae667172824ac508831ed3a55d5f1334e8e17f0910b4925e58ce41f6aa24f555795541543210a11f4f546d0666ff)
(br 75
(k 9 15 0xf744d092e48fa4e23f5f89aac8d91b0faf72971f89adc47cf723eb15b8b1172f74fcec448b7468fa2ab2f2dd1f5a85fa267d62c7457913424b94285bc4c639e29b1264093344cfa42ae56b050af9593d8d92746c46dea5155e52d055cbde8626c8fa7aaf0979acb142ae5a62d478bd418e76b910a4256e9b18a2fcb14289f4eabe663145ca141e28d7a98a0fa9d2e50a532ce0a13ea7ea63c4b9258b94999c7b95678ade2717236236f52367a95ec5898853d5a62430324282b4c90a73138f8aa90a5ac844250a7aafd0506b4f8692bc7d5b8f13dc4c1ee4257b1666ff24e2e4ab3c62646d3b0cb4ed7210a5a91b097a89d11b3191b49a155f430855c8858488520a7d9db4c9d96f138b88db4c7a98b137f93b49d2f276a98b92bcf515eb1a1885485a7178083e98a7ac6c3e89f1ed3b1315e5cc144e89d898a2a755e1968d41449996b55c94323c50d1ab97ac5def692265c91b0852d65eb9498f51ea3ec4d6e27693c84b116f135585aac4275325e96a62cbc5895716f46d573eb1626ab1212c6662f4f52d48db1626b78e899c750910f96a12699ef3b15697c9c558f15b86725ab75ac4e0a0af7bc6c2247abdcc74315e10ab92742c4b710b1b4dad4c733065c24fa414bf489271973b5c85fa255e9316a2e50a2acaf1569d172f7298f110ab924cce0579ad12ab112f15bc4e2e0f65b862c84bf414c733111214af3d4fa50949485398f89ea8b1111d44d248ec845595f4162c4c44521449214bc429eb139cb4dff5b)
(k 9 15 0x3dd452e5090b73e87d4e9565cc4c5b95e6385bcf4f78d9133de3ef50b94692f44d3a0ab3ec4cb17a86115e2acfa2eaa457a758b1d2125c93b1e31362c14266269e8752265fbd51a284424f5509744c9acbf1524f96f3d4293344c9ea5e20e666715e3aa9cc74e91d23e95c44132672dcfb2162bfc157275155e31c3eaae263dc55ad57246c31e568dac455c4c34e3e8dbddea2421eeb58fae45cc9c5597278c4e0a414c502d60a58d1cce162f52d58e930c5414c23153a9f082a432b15f13a39134163eab08fc4dea6287d8fb34a6d6ab78e89d24cab09d89a6c11e696289f4e8479a43dcb19cd150aaf04fa766a8292f2c50a0899a71f37a6c47a9c932ad6ab911b58857aae2623c7325ab97b9e2f58b8d30c590c0d2b24295a5f130b71ee26828672843e95ec590ccc898d39091115e69c860b1f10a8288f16e559f45594e695a85b9adea13e578d31719c7a8d257add8b3d7f8b90b93ba4c8fa269394eab11b7aa26b72266286717ec74991b14e63c4d560935aac49d93246d7a2bd2d46d57135bc74245213c63a2d57229c932ac559e2b789c145fa36157357d8f713655c143b91b3f93663a986311d2c636aba183d54e2fd3663998fb41457ac45c95ebf498b926c4d95e2bde2b70ce19d5e930a62bd6eab89c5c58e560b762cf63645c8297ea72de663d4a12745b98e53c6c29cf6af8984d8f72f18b2169bfeb689))))
(br 105
(br 98
(k 9 14 0x2366723c2268db5e5e7b2120e67b7f87b9272f11f3dbfdaead1feb120a3de461fe7a974873dc21d1e3fc92c250af95a8854bd051ea3e5aef708f4acb67d92313b133da1d7a214870852d8853dbfd629f25e49a4621c8ea4e0e13b489ae934b88735df2a70b14291b4b84f50a47cac2991f3b3ed0e22241e0a415f32b20e7d842ac53d8dc5c8d90547ced2614c9192e7ccac42bec27b1710a9758c6d3e12e63043a373d3991f4f5e25b2b625e6612f1b9e9adfe41547162889137c89723ef18290f3b24a89a0a47d331e24bd6e4210e47d2f3b46e7aff1472986b8d9471dc3d6730721c298d697adc8cf6af2462648b21cf9132891179d888a3b5f45e5656d3b9189cceca6d5e3e972991729cd711d4f56235d5a1eb4b47d32978d88712e96bd47cc24ff1264c93f505394bc760e15b90ced071fe8ec0c8392e4f5af1b057b5e7a4768f130ee1e49d6b8af1f52f1f09d5790e3fcaf3d52f233d8ff123579ae46c7d7fcf42972b8887991a1c6b9237fa12184978ec151eab)
(br 123
(k 7 10 0x25ca703ea153e4ba7443b1c58a0e11739ab447af52e28aa12c447ad5f3090f94f95a5ab5c48cf648d3e13f235abd41ac65a5e2e2223e50a65a746b91ea708b1acd742a5d0e25d072771112f172328bbe526b9)
(br 128
(k 7 10 0x40d3b0caab2d455a764bac47a8b9236f535e7a1eb2b4391b47d1d10e4bced63111726b8672aa1d48535c6c2755e515355cb2d2e474197354bc260f1707d23d0e2156221cb129c5792e32d0e7d10e3d9ac3b92e5387b23d0e215633b5c86b24a4bac63a1e2af2ac1ad5e4f94b559e45a897558b52aca73ca1deb23)
(br 143
(k 8 13 0x35cf54750511eab20a2755611a42ae482abc558ff579729d0ea42ac69a7b0b127e7624cab14f3b5c89f2beab89842a7cab6b8932269f2b6ab7a855abc5793e6729c78956d7828ab10aaf16a55b5c5389b33996b98b83d4855c96a9b27c2153e214f6af2423d672ab0ab26eafa28b59089b0f6af2ae735b7fa247a95a5e93a1353da76262ad6224c5e9629f113a2aa69d93b57cea7aaae221272f1969daac9f8285ca142755e5cb2e2e0ab3ed6c9f1361ea82ae49caf4d655a249cac5fe9715e5589727c3ca26ab09f1ee26af9c81e49755bd44bae49ea8a5143dc4e72af888af3fca29fe1ecffa5ab27912e4f85e9ed372f0ee4f92e9787725cf7134e89f0b947aad4e296a6c4d1d15e4e89f428ab1ed2f451364b8af42c644f89d2d53619c4fb2c2e50a7b578af0f6b94bce56323)
(k 9 14 0x872269b1f2d709748d366bab426dfe6bad41ec22ef942a1d363e52623a918cb8bcd4899fe4664615c6b8ba152eb90f648e3a7c92321e8bbe41ac7b7cc4d0a22f3d0f98b9ff130eb214babc5c897579ae4f87ac8cf917278c5d0e48445cad2d5732f08f5ac15261f2af1174ba467cae445d2e236af3d6467c9ac21c935c923579ea8f11145d124b9f2d79ea9c24c9f3e9722d5361fc671ad5e2127fa8413a7b4d9ff110a72989d21cc73dcec4eabc9e31d1318e84a1c2228ea74f67ca6c7c8f61f6766589cc9542ff2e4c2143232467f9d48e9fe65ad48ca4305818b93fc84a4c3ea127fa7c4f92648ca13d8a1658ff2749335abd0a2469da2e4ba6c45d0aaf0b54f93609784a150e11750a155e8110e10e7b142974d90745c9722e1ac7d7ca155e9d09321d179a897828972328ba4d0ab92762155e07b4b9d49cc9445e7292a1542ff99844536ff2bc82ae48489b7f84ba7484a155e27414b46e22abc5d2e45d26855c9ac9187cbfcab27e2249841646ff6585ace55e144930578d9fe9f429f44fa124ed1757bee7ab1)))))
(br 101
(k 9 14 0xad95b4b90983c5c4855e2e44ee42af4f845a06b9103908ac96632af43c8c91a0a5596e40c8da069b23a975a9234850506b5b835c0d5614d0343ad55e2128da5d262bc8711d3fcfe8189f2ac7b1ff0357d3449d268e9338ba5c4b9031251d68b3d57c8d3b1f11b47c9b116f5918999f60e046cfa937cc2449956f52668da06236b7236f59193346df29b206ff5a855c8d090ab91c449193324739247034dad4479fe28a9dbe4a2c8c41a671720641bfd42087231f291c6c15d1f91bfd3e851034ce0e2a4a2a147fc9cb194581d1c10f39b1a071f2328193e3dcce469d57ac44ec9aaad3a25d075a857aad0320ea958855a757e24e10e7340d5e892a69da5e2224e6710e7341ca910a39a0eaf0b5a98ab296870b52acf52e6966ba191b498f52e44fabc579e4bf15e5c93a8799a5e2e16e43a6c1364799c3da2deaa9043ad5729d021d3b3510eb55c85c9e28d9adea9711e4397e2d512214b535893a7c5fc753a46cb52149d95281a4e9d58abe470113a2e52e172974988fced1b5b89704bd4d26b90734b96eaf82897126b90a2a0b3346d6eaf7c85ca7443abc16ab9152f54685aabcf5a088289da2abc5e93a5ac2424d3a8296ab9a9a5c0e75313d84a8b3357be62ef7)
(k 9 14 0xf127422f334ea848d91f7885a90af12c52e10a3e51b4b95b2d5e28912eb157adc1e297ad4b7448f94994e15e8da249d7fb1c18b13445054988fa6dfe48c4e91691bfc91c057e1ec3d8977f9054989ccbc3c9124e9ee471f0a6a6e5e91c058e18b2118b130979d8c557ac4bf0c7958af35e031114d1733f958d723eaf3dc142d4d72c666474579727ac8c91a3a589f4d78082c62282abd8a8b058c8e661fe2be0a8923a8296297163238f8d712e5ac743d4fa25b2f2c63f2380a6d6f0312618a9d88da15035b8588b73c93ac58e8c53de0aaf1ee5bb1cf62fcb720a31488a1423cb988a3a939d8932371340c5a846d275b62c744866681c156e1ee832021a5457b842c04c516327ada4e2eaf0b94756ec74491b2743dcf6af1368d903459ee10b0120678b14a2bdc78a0623d62216029b0b1999ee8357adc49d3945a3e1063dabc8ea6e0220a7b1124ed14b90b716e8545c4deec791bec48dea5787b0f723639232b46b92e58ad49d9e8a92d48296a8d88ec0d1b12d46d6a895ba5c46e260fa973e478889c6d2e41606895babc8ea0a14340cf69d11d5b91b236b74bad69a23b139f8b10a5a755a5bc4df22243dac44391d3fcf69d91b1e3e49cc70935a9625fc6c50d475a9625fc0c878d79f88ead431d124bbd6361d4b581c441cd5e2d417e7344abc978dc5c242b58e9720bf8e8f69d11d5bad55e2d44397e58abdeb2380846cf68388b91aa47a90322c4487ac8d03127133ea5d6ab71525a91d3e5163fc5e92616d1b8fc4d2ed70aca8a8ea25263d91b09325c8d9ee3f136b89325c20479919260be47a052eb52468189ec6c82c0ec256d03218f140c2fa5e3e8908ec8d0390a26a15babd8aab))))
(br 124
(br 85
(k 9 15 0x1f49196eaf0878995e1464cb1c9589328e6e91abe3a4b15e15f23273136389cc8c446132b07d30a7239c75a675226273132271d63ab495a4e2fc98c4dfe49d2b44d5ebb12b6992723a28e62890f65196f3989b5c246af658cb698b735d2313b48d1ed353816f5b87abc518a9c14b157c4c44493849fe21f234ad5e45c4451f2b6bb4d8a14e6bc3c9dc5c3fe4e2de1e212969a45babc4798a6ba4e2e16e1ce2f091094ab5cff88cac95a4e24e8622249a549d988af6289d29617c934aeae93a244951b396bc4d773d1fe698bd16e16e49c162eaf2ae0f6bf41576415a71d091a191f2712a829a6d7958232bb5c8bf48c9c5895f4dd7f1d049afc24e831993848d064a23a49d22bfa1bfe3632cbd047a547d588a34e9374ad3d62abc57c9c2fd3d578b1d15551a7395e8d331d96ff06293aa318eb141463afc5f95e6e31e871d9192731cb724e6396e7d18ec526a5bb5c31d274c95a176a7176d73d88735d462bca32ed6ea10d36b9fe15e5dcac57ce56e28cd391af41aec72ee8631cd722c579aebbab96e4fd4616eb58da4e271525a4686b926f14b47f96f4b4a8af5881edae8bd4c4ed275c881848489126f6bd0ca9aae2be2e14dae5ba4e0a314c707fa5cb7127489724d55e5bd65769515e56976b124e6396ea38d84aabcc711b4b8474e6955798f5311d4252e63d0c9323a46e124398ea365865a5c2de3aa321e4e56227f1d3156eaf2627f832d5eb128e3ac7918af08787843ab5233fca6c716e21c9cbfcb763d2c87c6c21c43b161e43c27646ad6380bcb74aa249d09d78b15aea316e0b7a5c249dabe0a13a914ec4ecc4a5cf44888bd5d5f3978813b5f98a728113da987b14e77592be1ec91a9cd49ea72b787aee271f)
(br 105
(br 88
(k 9 18 0x24c246973d93119b554f866d55262d442abc9889b25c9f0d638a4eaacd12651466d553e7d2bccc088cdeab1d4d917578bd32c1f6aa9366c542d53e32d3620a932468291b9da7ca297644e72474958938399651ce519999390ce51d162a3167b175792318a5d9464dc5c628fa45d158d8cb4ec51a7665c5e6e9f2360c533cae0a3162e93668af18b1125f3b13957917848a2c5d9acb43a041eca34389310ea323a879ed362149707b91a2f1506b8c942bb57a744989d24d5e42497a771343b1c889262bcfa03d1748d8b88da3a4c579f6aa2228724e62093468fb3512705454b22347d255158e8cb1371720a454b2216627b17a216229da1e1e13d3589525eaa37c5c4650598a4d76b90439ad2e499231ed5e65851d338bad491a66bd4d8439ac579ec8b0ce284cb30a6c358672bd363e8af25c8aa2e9baa8338f6554ae9b50ce4ea4eccb0878ca2e1971719b199d8579ee27470f66587b89c548987d8a89b8bccd06132af25c285328b22e4c819e67555ea6ccb136659bc5084eabc4ba84ea444af4c9ec2f4998da4e3a1973752ca59963342db16773d16b9b91545e960ee9921d3b236bd1362dc5eab330612994b3385319d16264874ecf62228cced97474f9330f650c4c44d1d9993344e8e67262aa9199ea2a97267072aa285159ca662224999ccb9ec5d76ff)
(k 9 15 0x7d2559b151ee4e884a849d276cd53b04788a18a937275eebf047b36364e85349bd55498d91f1d226889368d911a5bfc95926cd8a887a328ab349d0611d536336768f7bad45a8af4e9354653d1338b91795a375566889bc51b17e4eccb4abfc9d988f13fc214b54569b132fc7f8f10ceffa38ff8aa54f75091d2370912a425ef3b12aff26651e568da76cd47aec2be261e31348d160ce3dd1c66cbc3fd5e3fd1766ccd760ff50afcb519a4551145dfebba593d08bb35022d53a78888a2ebb7f94c7fa2648d5e7b23a3de2287a3e7616b3727a8abc4214afa28852bde2530af8b8bf9b8af7899c1cc87849ae24d9a8f95913146af085538eecd19a4dd1757c5636c50ba7f82ca7cf1488595c82ca5c89a155e48c43eb291a1c43bfc934d82da7c4dbfc936b88b9172ea7c978d78ba4c4765e6689f89bfc2862e24e5619a934791312a47b3489abde233444cbc4fc4dfe26cd70de4f8f71311744cee6ba553b475d8919ac8f12f23d5549a1eb91234b897a4e6e2aa6f09baaa4e2f1d05da66aa12695c5d233594748c9347b3448d2e43c4c495394d97624eaa24633a36af3588710e9b46ccb10e2c8a6a7224c87aacbd3621e9667508bb28e9b99c9ba4d1eff11d4e895a5e935c850aeca5a6dfed78a8a32469b0cd26e6e9f0872453a4644d9272b5c9ac3d832e567384a8491a76465156693b25f1109b9d6772584a3c26e5e22b2b4989d2228acdd3ed77b851e568da7c4f94628de24ac7323e128713e4c51313f2f5dbfc3d9fe09397bfd761174bcde3d926bb4e889d2c45d0a4753b3b11f2b4fb5c1e5058483ca4c871e2555fe430933cc252a5156923a793c53a4951748c789ff1342abd8abd))
(br 101
(k 9 14 0x4bb341fc91926976684ba5546b930491946af02476351a55724cd1b3fc47d2b23578c12bc49a367fab48ba465f92eb966c543fc5f89d9273382ae51a45c9b2bc4697e9d830d362eb93fd2a2369322a8fa1e8d91b8bd0c82a1e4b83bd7d0f25c5b78ccd9abb08da6d6a21c9f48d2e46ccd0879ba8c5c99a8da5d26236b528c2369351ae451d3e22f1b4991b25e46cd3fe2a27c8da8c46e2e9b1058bc2446d2646c58e8ef14fb34a599aff5d91109b39946172a343c5c82a6e5c89bad59a937baf4878879cd6a4251d23b5348d2e6385aa1e82ccc4e59b235788d9feb531c48e0aaf1378d9052c70f9993346c8758e46cd8a8212cd4bccc25c8eafe2b1b4988b95f452e46695f53063a9895a32cd49c6c878b9829095a90f27a30c642b5730566ccdee17a45d2a17a1cd1a9b2be0a45d9b4515e2bdee66d4c2d696ff14216a98b3463a99271b078a6caf4a8409e29b12aaf8288d43c25e36b54148dbc59b335dadc3dd335b9264381fd273322b1b4d9fe22f1d0878bc2442ae54616a8f16e8bc6cff049c151a09345e86955fae57617e46ae449bfd8e4cc23e73232fc43d1e8321e3fc8f4191914641cdc2dd17a2c3c7f89b90f154168b2350a149c93b43899ce56e20dfeb557824ca30a347cceaa48cff0ea42a3d071905b8a29e55f234d85b4dc834f91751c3ca289f24c91a8e622ed0f3dc8d5c822d3f3324c24dee8d0a3879ee6f21e7ba0d1e1472363c142be4645c99ade3621c9cc5d4611f3b46c8ca0c3dd073749ad59ab1)
(br 93
(br 91
(k 8 14 0x13d5790545ce61177bc645791e39c1527450f74989b334af0b5b192da698c4d9ae8495e668af7ba4d0210f84bdc5ab34e753117a5bfc4492a23e892156a2bc9b508852242bdef4d4b8a991a98b34e63352623ecd1ee54c26e3226d6b4d8fcc5471b0af35e322125145c998791921ed74c44b6a71d06b2565a27aa4c5cbd87a0b0947839c5c8b8cd5ec644d95e26caf4791757ce705136424cd39847a0ca157c3e8a2d4578b54da5c5196228a4566c3e3617a82a3a9b0a1628a5a1e2dc7d2ad7116608bd8d91b3063ecd78884d2c47e5e9e91f66bc5ff3311a235327f8996389c9053c67b1f0de2bd06c51fe4e5e2d71322d5fe63899132d7244af78de48a3dd1b18e12a852f59a1ff3134d2c4598257a967b931143158dc645099a5798f05296459823163657bc69b13)
(k 9 14 0x42c14bf20acd22211f4ba059a25cbf5c8834cd1b578cd23e2269dc151942ae4df17047b3447e9ab90b92be5689d1c4d95e47d73171064b96b3b8c89b2bc424f76695e8f31c4686f42ae60a930935f8989424f55f1322e1bc979da4e32ff1157893a3c59a275ae0f7489366bd4c3362b1b1e3138b82bd098299a5144b613537b91719a57a0e668f25e425ee44cf72bcd7146918ca748a891335ee16a44b352f1b2264d9135791b47d9af149899a729899c989bca587319a4ba4e361bc9389c64419262364ccce6324d2a24d1b14f336687f20c6f15e9389bc5febd20e21e8297e910812770f2fe8acd13b878468734ac457e2548d1a45b8288d2048f5aae68645c47bdc829ee6f12a5899a51d0782919173057bdcc0cab93159a7ba5c2e686628f6bf4991925b1728624d6a87cec5354b7f91921ef79dc7c474b9296ff126cd5a8a3788a10ea8ba4d7f158d88bb34b92bc668775c93a28b171e25cc145c93b194689b10539c24ff5090933433bfcb95ad2c0815aae4f19794b3c5fe2bcff8b96c8b8e22d4b10ee8ba4ea34ec3c7889528e362755e46c25582f16692d47d170d65553129cec6696a2360a935c85327a14d2a66bc5fe97998a10719dc3c2be9b0522a8c919232719dc6c5f8bf1545350265828a6c648fc143bafd2a464304678f92705468455024ad356ab9236a5850d2d7e52d3d15797c5632ff0af3583aad4bd9889b2bd42334af6294b062cf51fababc4a87b7f902c12d84a97a6b1594ac7c57b14e2f108d1221dd722fcee1e1262f523318c84ac7c9323e5e9269111fab92eaf78a76269f))
(k 8 11 0x1ef3111b2762a7ba84c7088cc51619aaf5884babc9315e499f449a862a48c4b98f4b1314f6f2439155894f0f8f8a117e8c94546ae4a6c6c87a46c77badc1ee7b24e2a628f74f830696f16b862a0a2862a8720a936388a9ef4d21c5890f8a9ef531624fe3e3dc934b97eb90857b8419f4a18a882a2d8ac713352e3e2bca724e2a22499d348762bc56e21e629230f737926918aaf48997224c62af62a9f17a29e3e2e5ee3dc4b61f1f448cd21457ad56244c89a442866f1d8a8cd2bd632123347398c3c9b879ada671d62ade36a3)))))
(br 127
(br 85
(br 138
(k 8 13 0x8723a829627f24e8e91d49c9f24e7582962af2828e962c70569af35162889f66e31cd78f90732e2ed309f5ea224c469d266a4468209f35de3354445b9aea18bb499a7419e94127c50e62264f15064f1d5f807db9d057693131a5b4d631b0b99c835cf64cb4e6a34cb95e8d34d43d93f318285ccd44f8b95dcc5192322851f69ce56222cbb52c3eb4c5d95a6bc6c35da68dcf68234c4c5e235da6b98ec4c349315e898d1ca39ee0a26e7b8882dcbb4ccf43ea3616a832ee6311a0865c6457d0e578fb3920c63ab4bb5884fe0a16e83314e63b030c74c8ad828912b4d20d631d4e99a08cb4f8c7163579a69f0a0c658ead0af31d97395886998f390bfa0a43270b19cae63b23)
(k 9 15 0x14398b1caf06111298d2d8f1304eb1e6303121495199fa621841dd5b4b83b4c1af3b69893c15213041a60a1ee43318186b94c6993b313041827f2bcd613ec12fc1c7a95e539ae7b89aec12ed75a891abc8184e4d72357b2c264fa4f95ad358834e26445418db5c5b9053d4b73e91e2c72b0e634a831b6b854adc899a6d73dd34035abc933d5131b6991b49e060f5a59f43da36d789a5c2d6362745a93a5f88846b5cf56983d513410b5a097e06236b749cc5773d11346e6290a122be2220aa0b1c0e69990b4d5a31ca0c6c90a36d36b820b4995c452122234cc446ca5cae23415d905121a0c6c46d3fa0c4c6395f2327e9ba46d38e81214c696c15dc4c1ecb18887b90a3b031ae4f88911311112b11112ed033e89f39a664241513929138eb4e8e1a7410d3848695a8bb16b1b132d3236a9a0c44819524b834c257644d234255e48da70504ba7cad69ac67ac518e52d055da362bd1b899391399ab1c4d4f6d76991b20a9aa73130899a9132c672d34b88192eb712eb50f640d138eabcc727c8db5c40e324260abb02bd129f3b91d4e58e52d1b06d5d8796293a7b6b84493b52e72bb236d718a9f4bb4e9a18e5da371320a32cbba68b7119aba763b032aea584a912bb1329f4b98e274c546c4493a2658a7b6bb4e6223298af51109f88a060bb4ccd45d93f1169c841dc9727da678c4c65a86262bb8982a4bba6cc60631c9714d5151265c5da705609054d4a2c745154b8191d6389f69cc418e4bb4d631911d2755e2271d6389f1969d698af14b3d8a6c7196d358ce6471f))
(br 88
(br 105
(k 9 15 0xa12646692a509963dabc931161ac8b4692a296875e8a10bd8a9ad1f66a5c23eb94a9175a91f4c4972962650e44c5437c8d7a9b0bf4583d9dc8a96a574d832cee63cc5071731549905116990a1669ecc54b8819424ca2c45636ad9969323ea3a6e918b98aa6c8f97a6692a26f0962a5ccf1d12e45d21445121363da5c32c4c93a7b5785c4cf154dd1e3241c99a5e120d641c43c548965899284f6af0773d88fb34d6970af23e67918554fe5716a5e99c65a1e2a4ba6e727518a9fa62224639ec458f60f7134ed034d88cced973129665c1e8e20a8ecc43d87ba5c1e664cc7b139578c745911262bd4ddac4c92e45898af53612ea1445393dd2c21c939bb2e2a830a18a92608bc85722f5179cc54919dd3624c1ec9b8aa8490a12c513b5c85ece5371f4bab46285e99c22cce3d9849b8fa43a1497988af0aecb24298a73330f64d8a5c653965c7e464cc88a2c1313faf4ae4382f6733333a6c1315e99d365cc4cc451f3dd2c29a2f1b22e9ba6223f239c9378cb2e2a9f113173338a91326a9cc7c4654224e3e4648fce4e21a47d1265a532cd2aa82ae6431513240e0a0998fa665b20b21abcc4ce5a488ae419e97398b857a3355242a10994ecc44f92144849d6e731f4b84c9fc9ca5c26542579ec234b999a4e0ebb)
(k 9 13 0x22c8fa5c54931285164bafc8a8b74babc8299a5796a18a834b88e8af9cad5364fc5acc52324698ccc1f5065ac551614798a2b192628ac158e16b3148d3309b2e62b1d5fc0c19a8d28441c8933ad4bf0675a97f1b22a21d3b8c92b8292b5fb1d2651c5fa3282b1d0720a45c93c16d22be731541843c5423b154fc6c4653945a3ec713e1ad06505194e62a4e63eaf918b54151f16a63d1c20cad438ea829454c5398fc8ca09239ca322334743843ad57a20cad4760b1581b2c9ca62839394266645484cc50614c83236934ed17113ad8cd1f62a83ce447a6245d3b3eaa6822271126644627311268d8b94c50999d5431cf6498938b883a2e7d4c5521eb330a12bcf7130da42a4c8ac0d33415f93b56c4ed1b4994154c4bced1f51e062d627310af89c1c24ca12bc5789d50d9498af6262374151e07158c893263031525cccc8185ccce428b1264f5338a93383d8c4866683844d05194852eaf2624b93199c260abb))
(br 94
(k 9 15 0x25645636b7236bf23e5f91f5786092f1f182232751a56b151395aa3282b5c8aafe069b23692889a7d1d9891d52c35937139c835d3a25c9ca255e6b20a44c25e728c9d49135d3a4154b0ce8986797ce44c69682b5d129b8f86b89ca3a97509394755e6b0a14b95a45d3e2929f6bc6c44c4fd2e7213f1109f43d4d324e5724653920c554ae47c74d74e94925e98da452d3e0ae6797ce44c69697a0ad74486bc14439af2f49a6e2a0e6972bc9317e9f15e48d314553e5b11d4b933579ad8ad30236969d399268d93910e9d8189312a828a4a259a9f6989320a9f13e6689f5fc6c4e47f5a8872fd3b03057272874d91e4989cc5c19c669fe97374fb4e2acb099a269d9c94d41d31848418c1206978f9534be2a95049a5cea4be2acd13a60897262930835b9314bd4e2b138c9154e4a5c644662a22a934888ab045b92f1b19cd32f23e8da3a9c8758cb344c6329cc4de209f4ccc4a5ce4a5c2419c97a9c6422460a2a44d1c4c4ba6933a0e4e50913f191ad2e1314651e4b9444192e455366724daf2f0fe4b897378974fc4c10960a0e4e62a7f1268f1128a9ea975096908f4bd4d5e2128cb04a4ad28912a4796944c553ecd6988ca2a44d1434d128a91599d24424694a89f1cc834c9134cd1a099d16570925e95866b4d0999d24609a73144de49890911284cc6661333146454e67498a96c848672de922670911e4fc65825260e465498ad8e0abb)
(k 8 13 0x8b12f1f15ea6a0a16b413c5052663b1523a4ca0a35c2d4bfa0c75054d857c163e1a48916ac122252d3f8291d4166613fb58d7a5c162a8b5398a4753f27f3d2221ee0ac529a82c7c2d536476371549c0c0b566c75054490348c20c935ac4481c162acb12a19c5f1a62645483a2aa90d2255138886746a26822353130449a06970755a9110f74d469031315a8694ac4442a652f3d09320e2640d13a6c56321eacd22a20c979e898c4d1b11398ccd1b411391331589820d122651f4ba36671d7882349320ec72b09e88b2bcc1a6a5eae0f7311831fa5c4c9793d8a846ac66096cafaae978fc0c98a8225d311828d4c941183315484bcf44b95244a36921134d14d5551ac184cce0abb))))
(br 130
(br 85
(br 138
(k 8 15 0x89d048f93f81a264845cd26571d0af12735e422e58257aee561622e63a10f31474d73ecada631c1af6321e628cc9df6232af15231cd23d9625ccc431e925cc76061a56916193d0440d0f311463c881cad3531d162d25ccad5e5bc3a9f5a7491426b849a8caf9388798c6627472566991f7892b838a48938ccad5e31c63c0cd30a365a0669976b99889f8b969cc42c72b57849cada7498e8af182bb0876095ec7898c12bc2ed825045dc655f13172224b11528c9d55ecb93d4c5ca92609112c749578474b1a1abd962e4d71371af35b1abca1943a0c9df635c5c8b1d263a6bcada71717a444b1a1e5a4a9a389f4ad478cac55e28e6296227cd6af93835abcbd47d198982e68e9f8afa1c863b23)
(br 143
(k 9 16 0xc5a9cb41eca34ed8e5d87565c24d31ae878b723acb4b896b5d460fb5c8b76b94989cb46292b4ee93095d853d1c4b4f6d769a24818b75195e638cb2d484b1c8987350d63659472de06af3a93e49cc724eaf25dae55c4cb5c4b8f6b903daa58aaf16f3dc257613e1ed77134743ac244b9463db5c25d1e25d963dceda74d0a389888a8dae28c89a3b035b8369491d5134729c28e8e4ecf6c723a9da5c2268e3147e518c53db5da73f16e4b509a98a9a5c8e962c728d9631c17d465baa6bb7d89731c3da12bb2b6a594bb58c735ea6a38983db1c11e3dcb577531225d85dd1d1a4fcb1d1e3ab781881c3ca7162c70f6d71761cccb27d2e639af530a7479973b69cc48189f6581de1278c5da606956b4d4e13b194694b8eeb90912be1244af484972ad5d827eb2af0755790e21cd30962b044391d4b8b928c972265cc3c879199fc756e147134758e25c25d6244a6c23d4e910975894eb96984fc44a290325ca98cac427d1dacb155f23)
(k 9 14 0x1aeb530443d1748d72d32062a4a365931424b91f5a649d3f25c87a3323578a928c919232a5962428cc8e06af0a31b6261ee1248d5ec708d26c93988c720e61263033eb4e8eb10a9b5e5650c7d0b6a9cc4b735e2625cd70973ea625b9af3b87909938d734c95907092bc899a623e1257a5cc18b9274c42364ec10d7969a621f4984889b4c95a26af839411731912257c25824525a2e4d76995e84893a270915260ae422695b4cdad74684ad176ba12899098ea2489c1d6b4d20e183091a649ae4af0f6d7958c116e29cb15ccc60721a3aec22c87a8cb704b9bcb796aec8392ed30919a65a49a8ec724ea5949878b12a42b546153114b582696389f69a1e2643d2344d2711d24e8ed8512548a95887b3041a6b254c8d8f47578992862bea61a51d49a245da425064e4867efb07951869368af2ecf64b8bb1766f2625665b4b44c4c4487b0f644d1e264c496a628987a2ed36b8a3aa68915e34b049b9219f8449834793bec9e9473064a1123d98269969470a36bd4e631311124d2e08747a24c1a3898d1e261833b51e1e8bb4e12c5)))
(br 91
(br 93
(k 8 14 0x11f4ec19a9344a132b11d51e56476770304c6d2a4a6caf1f698a92cd4488b244609ee9b18224abe325349da2699a5c4c54d4d95e8914e4a9062668d4d95ec18487b95eb1cac659ef3b15e9d8af7da4c2be324ad31525125361333152334af44c0d1e41cb1cac8e95e3054d8491d418a9224a69830946ccce74525a1ee8ac641d5ee8aa653616344d3b58c6444d039891544e5e20c41c0c93958979da659a84b1c87a3e0b1a263a90d1c58e631f81843d1a8ea6c4491647c8fa2582cd99896b5c9da3eaf08ea24996b881a66892659a57d3626f1)
(k 9 15 0x9722a8fabc47d9a335162c52e47d5eb922a8fbc4c71224996244858d2d3e8ea1e47c2fe669310a5ea9cb15c898c5444c7c5097ac511f5398b0f0a1539268f8cd2458b3378891a3e8aac445b158ea31426b87d23c20e6ed74589ba8a5cd1d3623a35d319b8cda288d12e114953cc75721ede29b8f8b935c5c9ae7b0cda291335de227a8d5ca2c66846b34c15c91d2629e89fd663f2378a6d4e0913c9127b0579ae7b9b86ba267b78a2d8a19b3115f1913146515668cd2628ead5368f28ec70989e59a45946b95892f4cd4717e2dcfc5c99a2e6264663a2e53351e62b113b4ae420f6f189a3ac50f18984c572979592f4dc7c8986bae51618f2f4d8639315ccbc8995e4c59a5cac4639495cc76571549c0c35e065791d2be3e2bd26146d733447d12af6288926681b1457912628d733499abe2b492670912e57827cf2af8a84cd82cd2bd134521225715579315259af7408b126697162224b199abc588b53344762aaf49c0c66a12266b1abc3a9264192256b368af7478a32bca4c0ca4ccc4752e57832c75471f1464b95e4dd474ce2a932065195eb1182334af918a2a8f23458a6a8e5ea7d462762b69e9711b3145526f75c83c91545a134747c4b62657845a659a84b144c4669723ad1646f763bec8e97248c54c0c98a92a0ccd9a4aca3a8a9ec8ca0ccd5e152669cc26d9b031728793e2133340e3a9714d9991d8191191abe3e19a848ad27c469031d5ca5c8fb1d2615a2636387cec4690611acd2e5272b19a5cccdee206af26284b348ea125490f40cf766899c548cc8d5e8f10309f98cccf213f334595eb913b4adee8a8418da33cad2622a21e6347818cd152af12ab991b1d62cb))
(br 88
(k 9 13 0x43e627bb344d8fb2c632def3166aec8992b08744cc59ad30f724e95d1ea61e622af07ba6d7644c790bb25d37536994528acb28b6957c643dc9b4b833a5c7ba993111247d2e0ce4fc7e6353698891534fcc597090f74980ce5b4f9ef310de3dd271966842a32935782da4c971ee1219a578a98ea2424ea9a38cd2be2f1515f110b54d8832259a093339eecd54cc428f333dc5a9531d4d8a2c8d5e22a3dd1c7ba4c459273394757c8d9b1913e49a2e10f3b3dc25968f1f609f8aab42fa1ebd20e6f11748d36518673dd2643c8383fcc666794fb344a93eaf6584cd0390a2d090cb2157e3dd2e3dccb37c5c44cde444889023da5d2a9f0c241cf74284c5ee853791a12b50d3b7ba152e935d8a719aa313548e3e0e28148e76214ad88a5c4ba129091f48487cc6466f09b2fcce2068f97b1d4b87717e5799c47e3a97919ec5e8fa659551f4819973133888a069dcc61e87087958874591f4ac5d8cf31668ad2143ee9e43a2c3395a5da3a5f2423de3247662cd9785f29a8ab362e1f69723a3dd77319da4da6b91a624298ae606206d31960f7470f69925da73b4383ed46cd2e41164191f19a39475cb2c19da62b68b3ed462331f041b36325cd1d96870cb668a714653d1c69c7d7214766c64a3c855e7b9185c88319d9acb08aa54855c95ed315e5d86691557d1e5703041cac8ba3977130af424971067b6993141d9620ef75dced26c7)
(k 9 15 0xf1454c50b98ac0c4986127e8aa4c897b8931464993ef75cbec11f4555e93818af24cc511549bddf6d71ae28e4f9dcd798839ab4b2ae52e09899d729b2bc9f448872e410e88ae44dd26571709b78a7c5790f35d724fa24448f298a3a4bc97ab4a4a631d5c89590f4729317668b96ba4e2a2048f0525128f4fb344fb5c48cde12333a1e9b4393f41d1549ae5ee292af13b5789f6b92b52c4bcee128f13e23f3b57bc58ad319a519a633427e62b94b8c1126cd16a609a69b1728492643a1e8ea5c3f9822e52e69a7d1211d44a6c1e52624c5aa3c9f44b34668935188922e9369ae62a2d42a6c18499aa11730f09724d72ad7bb2c60a2a51d273dd2611a6f126890de49c562e225530ee578519dc6b99c33c56a69304da248cc565e30449a2435c49c7693158b96d022247b0cd8aa7c425129318a27c99cbc54eb649a6717449272332f14547693178a96d1e1178a89dc7d1345eb26923a476f2989318aa65e2bb))))
(br 94
(br 139
(br 105
(k 8 14 0xcd31466ac4424cd5098a24daf330b97d98af72220ceb913ecd9c86732e131f1098f9f6335af0128a9aa565560232c93284c526a9994b7d98b011722e5f662bdc2aca626c733389b51839c248ea02b913ecd65c7e9a971ae13f130f14fb341dd9b335d8a2c24669124ea7cab8f827ce745275ee24acd1763353ed780b0421d96359565d91347455c258a13a6b32c9c97221e129399865a1c9319a6b316030713e0de9b2ac439566b05cce51943ccd622e492b34669ae0213a5ca6ca37b86732ca31e29b1462bd62ab0f18993913665d659a9f8f855a1c9cabd8b23141448a39c91b3ecf22aa6b47d493c42b4f224d2faac444ad357d8d74f5c8555022c71f1ad555cce42369f9ad245d9968d88146cd64ddf741668b913ecd1732f6b8aac05412c61fc8124d9b494e63b15)
(br 93
(k 8 13 0x52c738f87320d6e11e9b49ad42be26ab05b95713404d24063a4059afb18a5aa1e7d8879f6669cc4ec4cde2d496a363355efb4987324cb116f1355d6c848f1669ea3d4af28c937b8894cc4d99a848ab7aa8c4e9563d56f131465788966a4eb63c42133344d6e9b0fb589ee2de26af1f654d1e405098d840c05e2cda6a5c4b95e226913356a19b3313b138c889abcf52664ce729ab35e23d44e68258abc2be8f1355c1c3d47d9cdee1cd9a202cd424a0bd546334a312a66ccd1311995a6692a5b5311e8d8fba29e32f1134ccea494f544d056e19a8f19b0f13a970e6a1226fb1ea4d48cccd9a89bc53e1128fc4d56c11533dc9d2d31b5a89f4ad3329295d4e1e524282a4d8e3a6b94966cd428cab24e8228ccda4c9df61471d3d5e315)
(k 9 13 0x23eaf3dc4ccf73156e3dcc523a1ad3f1519a4f92662c0423a6b8a9334bc9311d99a5e6b8098ab78da8c8091b8a91b7b8af20249d1d8ac6c5c99a4b927257458abdd263dc2e5ee9f202283278aa4d460cda0a26f720c25e028a94519b4d455ee931ee498f162a8d6e0a5a4e831cd83010af41927156bbec2371521eb75a98248d134b893c051f24e2dec7150934487324e028ac6c12a35c04c5a09155f92758c8d13578a4973153ec579ea2c5732344d46ab1368785fc048ec54e61369521c736091f4cc46d3f01136246794fac43ee2a930894d915499cd9a54c9327d1d15984a3a13f09a590924d9b1f1ea8e834d2447a37411498da4d9b1526a99909306961271b5f8c12e4ac869a0c6d9b014b91b4244244259a92c6e021731b8aa4c559264688aa4e3a1725f21c99982292798ac9d3e9d19a2ab194e5355c899a1e0e2e62ab15182824069ab74bccc21d424e982235411024b6223796f534b9cc7a97225cfb43a8c5a893bee2a4b4a6c645c9ea8d1eb414ba4deecb)))
(br 93
(k 7 12 0x11b12e44dae7b8b1233131366bbec7bb4e8e19c773dcd797a4c698f71a62c68e34dee8f4d8225ee50d2b1b44c89b4d5e28c69bdce69f097bed0315f13146979ee47cf789d4d022bd2f276f74781858244a6cd73d4455366b9eaa109b1cd12b5102424ea1ac63448f70d713579ea978dadc44d09069c4cbe897a84e92e6091f44c4c8a88f4b912b1579090f64b869a135b44c4daeab)
(k 9 16 0x11f16a4b97ef709b3056e6b82fe028aa4d5f0316a42446d129b1eec15b844c044be02c13ddae27c93049a560212e8962a2a276937badd5efb172314b99187dc05261cc91a028aae53e24c7da36f72627da361e4fb5cc542e6367dc0421d3239b156ea30a3a258a808798a94625c8ec547ac048aa02c120262a8c54c89c75122262a2241263a9580889a258aaf5b880c6d130c589abdaeab12e1123cc55ea12e3fc7c5bafc81ac5364048aa464bc9d034388fa6c8f9154064e81a1d820f2b91234f92e48d0f1f1727ac041e5ea4385893e795cc5546202970ad4ba4c9daddeecb030cc4fe3b8ce2d455c4d0943889a46959ac19e47555793555443926855c8a32ac971cc256895589791abc1d5372ae562ae1e8725e55b5c3691310f233d83d53a8735c95abd13476289c8ceaf015449aaae56262a5c4e4674d89b4b9af2f11328e30ac4ee28c589d4ad4b9aeab0f54e8f54486b95e893c946112971129b58a7c2bc4ed5e975889712eb926cd797a4e3e1dc9712eb90f648d1e4d4855ca1c2ae7e9193b48d2f1d35c8da5625cbf282146612b6628d6979ca1e46f5809231674f83390e4fa850fa3883112672369f97cc44dd322aa9912e7957c742ad2310f2faa891a5cab25e98a1c97a4cf2b909327cce1393d93f234b8a58b95fc8d0e0892e4ce4ba6c8797bd48db5e2a06bbee6e8fa269f1094f83051e9f8fcecad93627c9ba6dea2b5724dcb96bcbc4d89b272519ec4da7dea1368f5cc8deed3)))
(br 93
(k 8 15 0x12e4bcb1a6caf7d93b8188c9477dd36264ad130e65a9064bcec992123dd5e5b2325a8c1455f76323e52e562147ba542bd2e50b14b589d36a6810af4a96a7a94b0af35d2a58d4e5635c937d8d715eb181a3c256fb25c428971128d4a8358d2891d56b310d2879f7154d834caca6c4c95c3deac70e6484f5535121f63acc54d8f9134c4f57ba2a21f0921e4c8fb43d12255829b35cf546840d2cfb2763d6be1eb1757eb652c95bee9a891ae0e6697ac556a0a2464b53a896b15331316a4a9039da2e40cea2d48ea24c69b1627b9268195f89abc87bd52f1b2824ac8db5cf5468f5a989ec6c7a95e6ba8f2b16a62cee422122fa36f511f44abc95a128fb5d2a3d4d7518909d444a54266721eca69a512c51576b8be2249734ad425cd2a0bd626ab)
(br 129
(k 8 11 0x304b544c4291ab935c43c91bed5e44c11e9b3a907315a8a30795cb1c50abc8e95eb5a3ac451d8251d6a16a692c42c676224a19584492ac755d1d5e2d4a36bb145050e4a8c50c6b558897224b1a295511a55d15722569dd344da76a094e15e952c4a6a8e8f238e8a928c8ead4c16bc048797e559f648d5e2541a506b50b11e56a751f687ae66226451aac5183c9d490a5e695aa6c95abe3a1d413657136699bad50f12607957a4e56a3bedaf15)
(k 9 15 0x21e1367557bd45198e4ad5f1d0a3b1982578c11829731c2b221c752aaf3ac7c474f58790f60a9c2555e1154aabe3a0953aabdeb0104ca8dea08fce4ea8911d8a9a55ec50a9c7c9e97f151ae5fc04a9b14e63d4ad1eb012028ac75264548eb143c8c29e97f0191835bdc2fcb535c5417e69265ea84b14538a9a263e3d44dcc5ee1cc34932f52bd8b0f0855c923132bf2acb51328d7ac044c83e8f5254b53598b238084ccbe2b1d0ab47c55c551243d4e454a1264ab62b5d471b12e57a36638972e51b282184891d6964e4611d646c77b8b114e58d2c9cbdc7b8f75fae47b98ac723a6bc6d460ada5c7c2b52e1ec639a696c555c4c15f234a95313957c8d6a12ac74989515e8dad49323a7a89ec8d5e758a85faa4225eab58091b08ec5636b511f989538aa46c71064556a1429522ab591abd6212eb543c2b4e649c6deecb14b46d2e48d1363829d8d135784a9ec5c95e2be3a65518a322697256af4988dad48da5c5ca8c4243cae68ec72362d4978fabd6225c48d8e5351d21546b918251b5c609262154615242d8d1b91abe0223663c4c60c2414d42c6d46d715b44a4622463c8e721271b4babd8a54c63a8c639471d09ca8e3e91858d4ca0a722acc790c8e3aaf08d98e8918eb19188e90a892c54654d26b911b51b5e2a23d1b12a5a883468eac70a3a2a3628ca3a6d8f1318254d1e2a7310f73b63c248f88524e3689856a1f2d4e6a625a8324e764ec216c656a734591abc12f01272a2a9a892c52a1132326c930caa34284fa1f318aae5eefb)))))))))))
(br 130
(br 120
(br 101
(br 103
(k 9 15 0x2e4a5a66ab90b7b854975823e885aec5db265a304a324292aedea192a9256bb7f864a5cb0aec4fb05722dc91ae44d90312727a1867aba4aa928c14647d2b24d8ec24ce4abb8ea544750127d725184b53d938b7819ee2033d42895a3b3327a3ac9cf7a6ae43f88b3392705d4964e678e892c9cf78089348d3ec35489f1018593340ca391b0cff0ab3a927809234fae58211f39ae4958972de669b10795bfd768d0fe30cce4193e19260ccc9192f99a7c26649cae128ea852e083cadfea125699a6d7624680b0c30646f52527cc745da3b0951af4126a9324bb23a0ea8b54993037f88ea926912b2ecd219c714951a8ea2424e99c752ec97a8339ee8f1238e91a8b266939ee93206ab1923488a9a4f93e891c04bb469271268b8ea5d724bc4bc7c92b2422aa15e845926a92a697a5e7b2b04bcf60615981cf64e29a752dca6a4a9399c7612b5)
(br 93
(k 8 14 0x42455e172d2669dc748d23e85b34668132973e63ecd1ee1f49b97c24f54984551f4da77570cd4bcbd074f88a8cd26d069312a468fa519269f859034ad077faf44750f4c8970ff3da0ea912e4752d44a7d2a5e8ff23a92a4d6ac90f956890a35fe092a349939cec4cd0dea4bc534b1cc65f030b5a692e23f6398cec8aa9a7c8551e48b10b46cb66253613334d93b40c8ad0c41e7628b1525e86ad57824b2f4cd1f449434cd2eb512ead25e22498a0e8324e7625ea3cc60624a8fd8c41ce72d9990f25cf911a89a1a659ab7)
(br 123
(k 8 12 0x2b4508a130a024253b56a1c2b50f0b16a8088aae425e977cc255a9302673d8fa1c7c890cbd26b94b87c92b2f65e9712149d0a4255a935a8f5548f942d5ec910f22a7cab61215280c850b24a98c3dea2548d2b45692143d1aa9121469924851f56a1e975c87b1070b40ca690b8ad0c061a29ee86ad5783e55b1f2522264b0f66adc938a311aa9999330fe578de3356f4387887aa59220e8a9f422b49514ea49a8428c484ba8b24c97ade2a21e7f335f21bd5960d0d5ac3)
(br 73
(k 8 13 0x66a120ad849158ecdd870b0b528d1283854ca15e95aa30ab84ad62a22a47c3cd0e02b9334569925ec248f92d80cec4195a94a022b50164cbd2f270618f966cb45c95a30d525ac24fe07f33587372fd160bf8a9f217eb983af44766e454bf9389f2fe0ec351823eb90f98fc255ac910a9d88a9e50997af408ecbe5b1f5c92d66a12b74bccc2026d25c84c56563d5098588497266ccc8087b1b63b0b5bb1c05cc7d2e83ab59215a9721c4ab1d4709749e028fced561f298c74339920bf2f4bc7c97a8e99c557ad3)
(k 9 14 0xa32bc16aaf3a93e28a93a127543d1d27d2eab1722bd6ac90e65a819d370f27d9a2e509103abc7427e66cd4b82d63a66c8d5eb715e28cd310735a3eaf25d5608799a5ca1abd6e23aaf23ab75a92f2b40eb2743e8651cff56aac95a0e939354fa8e1369f13e56a1e5e7faf451823cdd2721c51916579f42664f433fd5ac33fc549989923a87ad460a3428d7231e12ad55827d9a27d833340c4cd0ea35e847936b52bd924cd0f13787be421d5b1515a958ad99894d5e1ec161854982c30c31cd6e2dd6a66833b0d830f1566193355d6e132b76696a10ec360c0c305ea256121e498d8c8ac256ec712381a1e2acb730eae09f30cb7abc2412b435bc762aaf3a8c3324558c333839ad4cd5bc3c438a9619922d44cb356f0310721d5648d1d43d86a308e8eb4721c3ec1d5643c7d0aba866e43d57a1b3586484b53345ac748f91fa1a3a66c3d6e2d592af44c2c6389731d82578c714795a4e8fd15a6216af0faa915e4bad45150b5792ead648c7276a18b9336470f17266ccd6e083ccd16a926687b04af618c312e5aaac3361e2a4cd25e66b716e34d562acb7a19645b85596f1d5a8a334cc32dd1a2dd9a8f10b5790769855e16a32bd86649f44b99223a972bccd5bc7d1252c63a4f5328c45446b064f430f595a76d3042d46b93365a3fc93bd4cd6087fc7da6bd20e5a9435795310e4fccd2e25cff47d0769b2430616306668785697a66b064ec33f891abc618de63aa442d5e5ba1448da60ff48e4ea912393a0ea3618975ba3448d6ecd15e334af5b8af64ad4609a613e2156f331564f89f91c9d2e49c42ae483b0c8590749e46cd51af4d701)))))
(br 131
(br 93
(k 9 14 0xff2f48baac6491717d266682f55649d144f89fa2c5d5e27c0baafa3aac49b3dea4fd6327e937f8ab48412757909355142bcfb5987c0426449ab6432917b1561cac648c16792d2f4564839697ab76689f1931708d5193ecf7a85e9828322ed308d549424c95a87b1c45eb243cd37acd58653492a34ad0a5d2490d951a67a84b18ba4c9829088d92bd48aaf5ff33056899988b71795b512992b65a2dcbd60cce2e15e7aaacc91933392cec1572d13b156933e81cd329396849aad1b315c894af44b69641add9a1cc60ccc498e633cb741cb42e93f4b533297a92109aa7eaf2b0e655e869faac988f52f4b2234c111a999aa0d870b0c55e8bd8aa4a13246926c318257af65224cab18eacb0c998cdbcade5a334af0afa5a7e8a8c596aac8a8c734e66c327e6695eb7a686697b3118f3315a2e4afa69495ec5459cab2dcbd98d2c3e87720d8607f1deae63aad02264ad498c707b1dd234b5bcb6163145eccd250c7618a5c2d6f2d28a2665b297a9295342e93294af43693b495222f49512a62a456e2f4639f4b94ccb59313)
(br 105
(k 8 12 0x852bc931262444895a7b62bfc5694e578c51f52d2b52610e49aa496abcd62e489926ad20262abcf6c918a2bd261ee87324bf24c1eb0137926a318a506021f28724e56af35862c4c808af62c8cf6bd0e2909232a60229d9218a47c8c24cc5548c95288f24d5b333d9554047b926ad458af0d70111e5495a57b1431e2a234c5549155795a9311e4298a24a63bd51a23cc5568a2ca4a2c0442ccd9aa795b0c5692b2b62a25a5797a56d477acaca69355e87b30e5ac917a44cc396ab58a2bcbd17a8d485274952d18651deb2b26a938af3d64229aa4bd47ab1453d866b96c8e02ab)
(k 9 16 0xbd0c5a5845a9cc587adc3dd7e4a51516348aaf2d4855e12d48adc578a52e65ac96385fcb49f11358e66bd2262e57a66931a5898af62a2e4af336421264498a9126262a7c7ac065ab70549a65a5e8c14cc2f667234a480cb5eacf51c2c31e0243cc76292725ac7678a5a4e92887a2ca39884ed170f9489f2b4c996b14146bd98a5295a5b15899132623d51396aaea32423e97a44d4b55e5aaf25a9d9ea2b464cb626c785aac24448a8c855f8304914fbdc5e9220ca48cb49a94996af602a391828e5aa2bdd1310f7b856dea42bdd522fd23518f524c91d6d8f333d827eb656c9d0f096c9cd701142202a563b3ca49210a6a92f580cb6b6a2bdc15b2743e2a62c4c509ea2b52d3d467a858e3dccf428f52fc4f95a4b44fbd60323ad8ad24c8789356a8454bd6d733458c524e96c04cf44d56266a712650a5a608f52842859aa7879cc9f9273583d4ba873fe6649d264b53367a2c3589688f284ce45a95262668d2b494a02cd538549428d12658d1e525292e516a567b1c2f4cd539262c6a529c39ac645a4e2a08f3147db1a4cab9ae02af95856c842859a9125a1633d4ea3d5134d5550a294ad6687aa5b5960ccc5252d455214f89086f96d654956992f725a15b152b32d4887d13250b3462aae42af09ba7cad7b937ab8935648509f2469f23116214d6bf99a8c1429323c8b2430111e23ca1498ab35cb54a40449b24f53e8535423acad1a284a7668a7226486b27556b1e16c3)))
(br 96
(br 97
(k 9 16 0xcf2570b1aef719f2d256899334acd7918aba9e1f3d24a42d039489192b99b3c215aef7019deb3340e570b15e50c5501a6820c9b2b35c47a86abc2c4ce46858ff011318a855e124f9fc479066731e56809296bb3e5aa519e43e1627c2a4ce48d2b4f8a36bb3c51a6685c0489a4a3b9ae4962e44d0b5baee5a43c0cec7959aecf28692bdc98a4a26717958772dd29899294c616bb50863894a84cecf43c4d99ed71ee3b92b6b887cfd335baee068d09b4fa1e1ccacbd5039592b2af0f94844cb53114e1075757cac22444d045194331a1c3e164c52525226250d2e4a2bca1a1c3dee2063ba6c20c9a4d5313a898c2e52992062de6659e2695885bd503988f52be8689131bca1245eb21150b94a857615e4b4d2a50d22be528980b342148d9e89b9484f8f6f72522be8223e7b0b3a8a510b52cb44065614b4385abcfe12b42d1eaf09ea53234385ca133d47c0d4e0ba7912d2ea84425452bd03479d48192950a3576ad24e4549ac5eaa44d2709953cacd620ccf0a587a9c3c8a74caee621295da344c5354a5768350894c0c8aa025dccc2ee1e8a9358bcac8494b0b478678d6456aa9f0fead0ff2b12950917469353fd32bb0a32ec7f94a7f4cc065e29451a64438d6f714620d3220d4a424a5569fc3f94251b3c4a493a66f956894a9485a66021fd3395885a3c56a1c858b68527a98a6a9987a9c4d46f26a37a3d4222e7bcd53222e7bcd46f46aee86bd)
(br 85
(k 8 13 0x989a717207270f52bc8f8bcac4b62a15ac78597618f3f52c7ac9c81cc442eb32d62c4c1d4c78585ca34a53d59e25b315a4a912d40c81bd4af85d658a2bc96bd6032317a5c8692f5ea31498c5c2e4a53fcf53ac7da60cf9ec9d292622ecada089b1763abd67b1f818b925a95a7b0923e95a5af58587f08d44c7c5b94a5e95aa70ad63c2c9692d3fcd20fe8d25d4a4f52d57b144b4bd5783ba35724b5eabb89d5c2965a0697f8d343b148fa5280a94da28e8f9fe528a3cb612c508fbfda70133cbb468439f2a514e5dc255b2510f858834ad0f628b523e94c0c819032be1683217012166297a46c3d6e29493bd43aa1703679170ba5eabc1dd1746ae41a5125ebd57743)
(k 9 15 0x31c29e1eb718a09557b153e5e83dc7c2f61e6ba9c20c89579ea4589f0a12be96d73db156ea318e262f729aabccd0f25255e5b015b88313d4c5ee9f4059e2bc9f2f44b55e4c43355e8912a468af44b153e4c53d878265eb2d80adc47cbd849577aa02cf51c2c9498a5e86ba6cf712f4593627ad719b0f3da9c2469494e8fb5cf64bc6ba3516c513141894d5e1f0b5b8529b4a3a573312b35e7a92ad47a9478489e9ec262aca54f64686b91d2daea367c0c276f703fa7e768f87b819eac55288fa6c809ac419465684dc7d0110655537154f9fd7ad31574965a226af6292b4951f2e48fc4d1a44c96a6b1f6687ac2c8f8a0c0dae42d5e2823dc7deb3d05b2af0b4d95e44daf2d2065794d4b54235caf3d512c514d496667f9310ee508ff8fccc98a3f030a185c4d3629aa124a94a3f036ba344d89b999332669b3b894a6e064cc20657d1d3389d34f523e28e5a948a710647e96a398c2d1211a51c7c23446912a38fcc52d2672527685ca532cd5b82e6671f40d0b12d8fa4af523e0e71f5c88ba3f3342d3629b037f9036ba359e33c46adc455329f44d0b09f2de26af22647d135b9794062e28616cd26223652ff0f24d48bcc489a3f3d4cbd44b85b5389ea63090f7409318ba265b0fe262b741c2d3628a4d5544cd94aaca50166cbc8588d5b819f5934a845ba65ea234a710b53a6485a844b5294cadd9a132b757d0d7abb)))
(br 146
(br 93
(k 9 15 0xc332464a5a66a6489986a305ac0d338ea5a2659ab71034791f4a47fa353235c539fe22c936ba646ba3e7e2847ba8c9e8eaad27a35cc7499fe4a66299619634b4949328b08d4f4f250552117654f5323d6533f5b9b4909210f735d32f56193327666c845088d54bd56e081adc73849ea899fe956491350d534cc4699b21099b0cb74699af518ac99882dd523fd32c3152c523a0f612ad08d5b932cda69ec7a8af3fcf54794626a34d3f7fa6444d173dd46c506729d17518f74cb35862625523d921226493b7ac0c18a912d593130c348a3a8499b331632d63a484f5469213d4266c70366cc425f034cd8662844d1af511b092131d5a9332670366d356e892268b93344c9da269996d3e28ca122699ab58621257c4d6e25a952d45a92ab764be4818ff54946137335b840d931d0b799a06ff35c949332dd92f54a846bd427dea7fccc7f9af031438ea5e3fe66b728d6acf)
(br 97
(k 9 13 0x8d2b444b343d8ad3ab1c2b4ea28ccd44c24334ad2164623cea23d12d30a30d791b4d1a21257d0c8f35d5b3d057c754a43c9fb1c84a8c52a46d34689fc0c2ca1423c879590aaf5692321e91a1cf56692b13798c0c14b55849a73306b35c9b818a70cf5731cd795cfd27291a66695a14ea30a799b4c334d72d15aaf918a6cac639331b516f51932d0cd47833696a71ae46af52c04879ae09131d4f23246a30f591a06b746891c3c539124cadd9a0a37aa1f4335c20c77a19426ba2c91ad6406966b262508a36ba6d4a24c4dc0ca5d0c3aa8491b5d5af708eca54a12354a34808d747652a551b3c3490313784ccd4a4ac44aac99a95a63355e2950311248abd6e1f2791b436849cadf30912657a9452a441e4f69192952b355a40c84ccc35e26919134cc56a1e6bc0ed68b12333d1a44889b5cf616f330d2529fccf19ed74589f40452b5cd74b0f993a2e9194a67aad46c5)
(k 9 16 0x3fd1d33c35d1d3d56f0f0d7628f535d9ea308ea94b5808b728d2d62abc14ab728d8a5391d28d9ec718e4a463ccc43d5e63c7d6e31c25a52b158ead0a3b155e24d16b75594b43cab05fccd6e55a4c0f6d7a592387a66a714a22c35d421ecf957d2d6e0f2d71f3091a4a3a3ea555b1547130c794a3e6288fabc63ab59228c48e3ec7558578a38eaac46a3a9b23aab8334da335231d9f855cc63e930cd98a1226e7e19a7b1fe849495354b89a2c292a6cc6469b9988b28c4d9162db36523fcf5475090f691b5e7aa711628cab1ae52a2d1a534cd0714fe1224d9aad19a48d46d7324f6c511a2468d4d8528f70956bdd6e256c71099591a8ead435d1d11a8eaa51647556b723a109a5b14b56ba8d9f03094b1cbf14656b154a24c5294656c7c56c0484a024f9ae24648d1a1c46952b5d462955ac55583dabc1ec49a3d569509394855a251d8fa942acaf2eb148e8c535cf647cc552ab592d3)))
(br 151
(br 91
(k 9 16 0x3248b31c1ec294d64dc74d7aba66a3131b18849eab50f558e8658e6291262cd4995519280ad4f711f330bf9f9ee9345898c8c4b48d5c9224049966a4d8e42462a94cd19b5505eb154a2f5723148966a7c9893d549317b8a0bd462cf4314896697a9ecc6c62f49498acdaaa44669577ac05470b091859014b48524e66214f528448e92b1a02cd7b91542c4c6162458aaa9af4b2aa8ea0333202f7519013dcaa992292509d55a80c2d8ec30b2cc53d85844a6e3e33466c851faa8830f748909438a3899ec529222626798aa5246c643858d132148d9a89a2e8e252cd42447d365253d3abdc4d916a710944d16c50f644d092e52e935687b42c5698ac30b53169a968b956a2c4c6162d4978fa6d9228a9b2628fa4c519164c53d47d36a733e3b030a39e8b5234b1af66223e9ec745367a2b693099988fc251d16a5e9214751b31818ad2d4a142ca296a5eb262622a8fbfd0913d15b4984c2c849318f9319092933d318ec0c37a162d426cde41af4c564c4d2229b2d2133f6b8a325a912844c498a7b1d2e844a7a80a3aa9a68a140d328d24289a3a44cf610693132a18aab5862d4a68f64b9f28d05d9490b7ca449489124cf64b8934cd137cab41bc83898f98f93f52ca723cb29ee8398a6440e4247c96a436110647e97318589318a77a684c6164d4ca259abb)
(br 81
(k 8 12 0x31cd734d0b17e699634250b44d769f11540d638589b21c93136f71221068744cf6c569885c24b1b349b0de4bc4d76bd11f848a54247ba122fd1691474bb8185ed8c42a3e5e85fcf5225dc242fc9f84929aaa02f585b3c6b85dc2e6267884af62a13e8e8bd40cf75dcc45097b15378405694499f330bb5ec54678912ed01448b1af62b0b9a8c72fcd323a35e267b20689a2c31cd789aec405128ac2d262fc6bb4c6ba034b15a8ea026b9ee7b15a6b99e809ee9b22681a2c22eaa58d3e58d5a296f53348b4b6030b528a73dc1ad7a4f4c5488c556d8c538a967c74179969ad8a5399e1ac9ea929b7bb5c52cf77a8f75e96558452d33790d34996c0646c3)
(k 9 14 0x8b858a742e06bf10b103529fca74d88193112d64ced1385a9526c70a54988aa957e23b1f3dc8ec547b94ec95c8c926c26c7f8ff4da7e2a7f2528a8f74da4d7ad30f59f885b25019686b14a7f24d161929186752c2c46a9e0624ca189f98a7a6b1ea98a7ac9405ee14f2911629453cae070b13ef76681fd7b1509ec8d1a4754a4a59aa726248daef769895a3a4ad5566a9c23c8b859ee40cd33f87ba034d474cd5384722a80974f734d26a563b0c25ab96491309ebfd318187f9b542c346899c7c31e2624d0398b0d9a19cf71fe5952966a5c61965669eea70ff44d2e96a02474c344c69bfe2a9f5eaec21642d929b638c523e9311f529721edae5398a0f795a3ea511f4bae49b12e25e56d749b2427d3614a9f09f1edee9b3f83252e7b6285b1ec455ee9b49af5a644c1ec937ba44454f9378f749a6c4bbfd76127150fe6292749a2c48d4e22d8b03115a7ac653612f714a18a80c9d1631452a470b819297bb34498bd2569362845656935393d314a4b5deed3050c4ca6c261610b52c05153f94922a52a8491b5dee40d4ec711d2e9ee1037fd346bc4c40ca17fc84f62848b9ee2e5ae938aaed86ad)))
(br 91
(br 166
(k 9 13 0x428c77f8932a4a4a1452cd64da8e2e292794b496b34234f296a6c4d95a2259a4c54946c242e98a50bfd77331ee50c4197664cc6664c4cf08b26e63331334ed52568a9277095acf63b03131426662bc224c54fa8c314cd98aee5a15a4294296c262a30c80943315019da946390a31d1a50d5ab9057a0689a1b34336060895299b03418a33dd3e33577319087aad44de5b330b7cde5a4f537aba8c9f88d6193f4d889668b52773d84aec4b533988c30da3da4e6ec708929444ad47a10651a86a555abc14a83a38ad15eb59e822612b513244b34af1524851284a9687038ec2c4fd7610362a16285774b988a32aebb31c35cd649977151466393f55d770b96862b1c62a3a27e12a315f8e89340e8e62a2c20d5a4251a16b31285364b50966aee671322a52d4618a8b26c4d99f1d14e7b9ee06404ad1466395ec50a58094e67c7435d8a35d9e80a35562bc4b6670115e35d4645b1451a9c1ea7b22e862bc8086d9ebd4d628c8b62a62f761866cb4f510a7abdc9894296b1c429427a85297266d1e5aa3052d12a323c5a9ac7a14a831d556af1ea6695a14b318ec0e1723)
(k 9 16 0xcf11d4bcfc3d5170f12162a3aaf10f4588e9aeab07b8f94f4b0389ec8b8eccc42846a7a7b8f8bd21442a2d4e62c3d471313149845a954e43cab15645448428ad4bcec266a525d8a539ee67a2c90a5225e3eab4684a5564fc8b98a4c52956a7094a948d51ce64a5fecf8e8a32624fd1fb5a4c4c5269993b90a3ec511a4a55a518b5ccd2966a9cf71ea6ba428eb3cf7030a11ee859993307b91bdeb614657b142348551a9c4284896e46f7a591d48d3313f89a4c51646f745b0c1e5092a4e628485618913345291a569294b59ac37b91d0cd908911ce3b310e64756aab8184054b2d1722065d52c7447642216668d22aad11a9e95a3d45299e44c0e3ab51ea4a52d7ba664c4892124c912a581b351630c44aac9315620d264b5292531d448891ea8eaae4630c30aad4a495781751284c74808a50d6898ecb47aa122e494c2494a46f59e84a9635298a914065a25296a457a2032910f7aa07312032d6689333c5796a194812659a3d5032bd4a898e9245ea96476122e4cd47496a924aa070938932455011ee11b7184a4411b094894a66a0d0b3351c2c2459a123295e8a12543351d424ea4b51d64a4447e7a968af2d63a66a24486162771d8ba264ba346684a909449233d8fa42424f912ac98e926c2244f51310479ec8385ca522bd24242666aea3451b3419e915a9034cd1a424458f641a44af4ac7435caf2467a4553b8e848c2c9fc4d0398864a44a396866c2e43610af2457a1224b512a36692916b1d4851b752e8f911d44abc1cc834895ebd2c635cc39f8d707336bd5127c92e8d131479297c92e47c57c84f510649c2d12cd4c894b3490a52c34748ea42859ec46a3a8995e66a5c6190985c5442e52968c316396b34669862049ea34e70999be55abb))
(k 8 12 0x1ed929328c2d54e48c84ad4a362aac24df23d89da5d133e8973dc7cc5c3e4ef0b488934547b578973e44b8fb1312e25cfa29ce7090f64ad1f4b5f224c6f4bae43d92e4a51f7ca2a1094fcb71f4a52d89b5d56bb07fa2e77628f915ea512d2bd4b0115f153f86bc4c89a4e8b0e64591557cad264ac7b0b6cd1233da8c2965648cf6af5383fc3c8b10e49a4621c379fca724df222e8f1bc672ae7752a8c1fd4aaf859232bc56545919ec2bd4591a2c334da4b4ac92637a8df24b54b0b7b8931ee6f1ae53626879ee7b1ee45c89a2ed73dd271508bcceb24b4de45cab9ee6f49be576c3)))))))
(br 102
(br 91
(br 129
(br 148
(k 9 17 0x242ad629622b5ee23a6ba24a5a7eabab6168b08b23c87a3a89528458e6895487322cf74cb2c4788f4caeca589123d76a7162246167b90b5d8f72ed1e3dca70ea5a5124ed3f30c2ce69b0916289126c9f9f5761226553a8c498c51364caec93978932427aa24f62244da04a9112a50e6998586516c215122154a6725679a4a6d5890b1224cb142662a9fa4c5790b39a244fd0a3dcc736ac49635cc51ae42d8b69304a3a5e4598231d5784cc47a855c934385cfcee224851025e9829b039af51248a9c3da5e52c499234385a460fb0b9fab43aaa48491651dee8a84710ef79f8f391ac4c223a3db143287b48e8eb113f22cc132a9c08979d2e624dd8a316aaa1c2c98a7e60aed468314e49853b04cb05b19d4f2b978c5116a727e938e8549d44da94996184d92628e7f5912345d542aaa9265162652651d0e16bf14e6290a29cf7286629af0b92889116a7116c51ef2514e85bb95728f0f07b20c9b32d626294e20c9b85d2c99a9624ed2a2a2cab976a3bdc10725aa937aba9709988f3496463dc3d93645946b114645a9c5888b6284264b2b49cdc1269b3fcda51bd436a1e5195255d43429322c6c30b9f8f71520dabd4d94347cd751a244c86551b144daed828d)
(k 9 15 0x41a2662536334509998b1c8e9219b83d94b1d4850909320cbb4ccc58ec52560c7a6d263a26e63d3632296422e42e6434911e63c6646049448933ca128116aa2a1e8f0f2486c242932b9126918a526596c798ac44594d398879ed2310fa0a5ec15c8aaa2c91a126096dfe2627929a8946426662c722690a122d906ff5d9092423ccc784d3495a26a487f91f2584a333f2928cc8cb490fba8b945a7e51cf384cc562183214c4494e7092627d9763db1c0bb9fc96125348390bfd8b33146089469cc93958c70a6c7512a30672be9a937d85a91a7dcc430572a70b991ac45a9221ce8a21e799ce6e23572894d8c72bca50c68f0ce9b1234d826e8d79cc419d1b4d3987357a259623c478a3bed8f3129a5351e24dfe891fec15dc7c9f91220c314e69918a53561125398cb5944cb6625349f9826bd5e321d4c524a890b12568992a06122c4c516262a948cc8c5186d17d322949932cee1d4790eab54dcc58e225232869688f9ae891d682c11e650c96d863a1cc8b11222ceabf4ccc5730b12b0b17da0d2f9884986716d234dcaca0a62bb8f8c5122892c452a4662a62c792851d2b309634d24a51d2308358cae9ac72e632f713144a92535433986ba628929b4910622536498d751c243d941858a31e451a2499b087b42eaea69cc294a3449628c897aaea6a247da4d52659b897a9a6129afb0f254a622b692536334513158a8216ab14c4b49f741448abc74b49f7314c897a061361478cb07b22cbb9995597da44752f2c51665985fe1634d09b2668f20e9b0911e41926a91764b4f741a658e22c58a8c5195e58a4c588b6488b11ae48d0453cbd260b72f4d887a2475136b1659e485881043459d63a28c4c4ea8b1366797afd7315))
(br 123
(k 9 15 0x5fccc57a0c929cc48c8ccccd621662b924a99a46c717e4195a2528aa625b122bf5c98e9304be2a5ba18b14550616d262b46323e9320c5785b4991941a3c488f92d90626d1a73a29431ea3e449ac4c2830e649a365220c41a4d8e24c378732bd074307d49b1e16bb0a2a367621f3185898c3d0b1079498e988b11d46147cad0645d1f4c48a8b1a0d1e8f96398cad0b49895a5f1512fb4ca43e449c56ae09944cb53187ae48a92f4569245cb998a522571743df345a1856962792024063e23c7387a2480a1ef94642a51a2a461838617c8879329295a812862a64a56994859ced3290f9568ada587b23e1e09998c6506c71124051a23e1e07598a6d7e0d70143d2eb999b2c5291f465179986b22e461973348c56887a94992450646c2c569ea127432b50f85996521ac8791a9b20c8ca4a43c87a6e630b0b63d91622d31419372363b0c56824d0445ed32f30512a481848996c8c235414bcf2234a4a032f44a334547896a8a4b54545c8c4065e48d1665ccc4ce9a1d4919890b8aa4d7226616285202af91d358efb)
(br 135
(k 8 12 0x1130c785c9422a29cb199ae5293d9291123289910a89398b12257343109989829498f2585a8c538479628510647abe664ac9b8f93156525304929cd2931e16c30671e4c10733c983454d93f2668fab65b26619c5b5163e9b5885b628a310630546650f962909449cc51ae4c715b5192d262c1418891cd372985bcca2a525045ccc5298588f133a2d0c3e94509939ae6862c6a29c51f151721334314a4ccc4e70b12e5784cac6bad6c6191b4539c7d1215f330418b73347e9226c8315e8faa8f431e629484d91e4318ec75b11a4f9361232da7c9b3c93357d1562cb0891e6a1be4ad968895784516c1cef22da14ad3c8f92244188d61a668f60861a26c124307494478f94fc8d305362925b4bbce5230d134cc94cec83a7f2511e197294bbcd8ebb)
(br 132
(k 8 14 0x252f30b59b893409730b0a6d5e163ed1e3ed0225a65a0cbf9494913f58982f33edfe25a9b97f0b0ad49bec7c982f332d733319652c93798978937fbecf317227c7d972f944b2e669723e7d8a5ca62647d296189307722483ab94d5a9cc9da86a5a7f2902da4eaeb9858398c1949435cc2c7f91e23cff41b0c449555356225e525cb2c8e972475fe2b45c9ff1da6bee66af11f089419af157d841b148915523b57588f34755744a06162ae4553f8ec2c30616f3948fb13f0b216f35ca8c2c71f2c7155a897d2c60c8489a3e978f39fa8c56a4a60a5e1f25b4bd1a2052f339493b4fcaa897a48fb182449769b337faec2667d8b74d4d88328c9fa924cc56c2e9ac33cc22c8f20e66cb5887da16a314af3628cb11565cad1327e0f74d4563a4554d3ac2c7c9294bbcd262d41f526b11f216d1ead1e697933a6a5d76c7)
(br 138
(k 8 14 0xa331d32c51223c8c74caec638fb518c761881132451ff630ff999337d96d771f1466381e6d2ff2c64a44bec74531ed32b5d82fcf62fd16a315a9494d7faec4fd2d41b1e264cca325aabca45f946b931e1607f92e7922e9b337da4c1223eae54658c979834521729266ff5daf43e52931d062e4c74d8a5bfca5a3c31e6611333a58a9224b131e568361849ae463ad47ca323065283858ff514516664b03cd1656113450b1a4bfe67695d895d8c95a5b4b08980a423fe927c9013e583332664b533a0a422ed33a4d0df6af28a94929b49f62b4548f2755c89f0f29ba520f29313e895cccd2e42ca2d0ca3a5651d134b08f2e656264264b5a4a8290a266f632523e50b1328939894c74224f9a6d151e224b11d573335792f0733cd144cca4ff5d87d841abed6978fb85ccc1328b58c8d8ecb)
(k 9 14 0x24c5191689146b123e57844bce66fb32c404a1c754624c859268b1aea379858abd964b42f8f39d9af3f12eaf15ec15dca412e897981271d9fbce0225683c643051a895d8cb1e68926695846a25e7012b6c59b8c113f3065691b0c8fb2c202c1ab8af1273f306870b0af85996216835dc1c2651225d265d89748d074588942cbb17e4ba4e7e1ac42a3e892ed82f3949cc798930a660bcc97a9afb9989fa4d1f126fb4b9332028fb2c11333a6bed5e25c58e5625e7699a2c3ec44ccd2eaf1013d4af1ae939589325de6556673f09723512c15dbfc24e16162fb32d070995fa24799f6c199825a4cccd968924c26471215e6b14b842ac444a0222d62fb182379622c4894cc2d4624c9757ae4458b516d365790b3ec5c9522154a6b8093342c809e6974984d92e910754bab425a7d27e754ba65760ee4050aa310652a466725224ccb8c8975c90725d328b0ee28cc33cd0a49cfc5196a3ed06af589290b628c8b7d97649a658ac7))))))
(br 97
(br 99
(k 8 14 0xa709322d631d4044891a45542bb10b10715aa92926691a7ea72c5158e833a8485c0c22d4315958508b66d1067b5da647b8f740cf608b58837a2c835da862a29d19525019188f2854aad21224cad5489348d3222cf74244997695cfc4cc8c1be16a594891ab4a9296024ccf723e3fe667bcfc858f79a8bb49cc45691ea506728c7b23e072358c9420e663589188399ac491bdd161334793345ac47a95e19c6b50a9e5627ea713f37a8c5295a22ab150a2e162645194e8d08f569134cd3283149117295665625e7fa0e66a15dc1c5694a296022842150346942a55884fcde9123447a6422c8f3c88f37ab42c48d2666283a8576f3)
(br 127
(k 8 14 0x528579a66b2ed831f1831914392a8aa0c042d91641cc15d85b1fcaf65ca453913a08af29453b042b4bb53d25198f93748c79cfc53b06530307b9992924f3347ca72ee5e0f73324f2b1761625da851669cbd5a2028b2468fa02af6581968b52c049fac4bb798af15f012665795a27d42bb20650a9d8222c95abcd305f9072b57820ceeb145ccc4cd424cd0669aee0f2112b2ee663ec8b25229e667b12914f333d9f645a955a4a44de668f11e4f8fec52ede613e57a2452ca596256a706b45c3da9e66bb60c2440cf640d160cea75d90313781a2c9394ebb0af7d92745d0d5a15e7b26657a2c9f8d31634999aee0e22ca11432829941d3e4049f57a248087f7d899c9cfb5da3c488f640499244b61333ca648fa24915da9d82555431067d9fc9bc0c93962292a19ad1f4484c93f373fabd9715)
(br 71
(k 9 16 0x25e79c243cc79a24a52565db0451976176c16994579cc42ed83191f679be64e132a50923ca7e892b2c111d565121a7574ccc40debb538ad2450e3ce6f4913760c66063cc9ba943a865d6512c11e652a47494c437be61e4dc304cb2b606305a7570b24f8fb56976a343e131f084c954e8b8af2ee4e1ac732be4649c95c1e1e14e7f12553a4e83abc424ba93aed061253586b5dc9c494d6a70d662c1da615e609a6890f93064e8b93583aec839591eaf946582a70919e66220e8bc3e928c9f2b1a283fb2c4592d568f95792584b143f95e20d163c8cb14d348c232a9612b19bccc9182265b431f3411461ada65d8a365d4c7ca0e6094b451f64b5173793865a0f2d17a246892c5ea4cd37acc961f011a634c939bdf22570f838a134c539435d9bd8249d3f2bcc121f2d1f22b4933990f3cd120deb11469365c266e0f39fa47031e7097a865c9c919e70314ed314e838f63cd370f43ca456cbb4ad4e29284a862e264f906db0c2519938af232a10bb34932d3838bb1a69908b99d62cb13250b042be565dc1c8a1ecfb1a651cbc2bd12358d348c6f53b04698d62bc579a73595c1c4cd5e2249f51b2d0e3ed2f022d62a599c1c2bd123fb044c89f43c935086f0ce6524d4a28c308de8b0c2af0fe556c26758b2e6f15)
(br 57
(k 9 15 0xf7123294d31522b2114b0115750e4280a6629d5745e2a4cca1c8deec1049c5e2a24c24e2ea5808a123e8ba1ea57bb2c21e3ef3052cad33808538a4a32a599a8499b2e2a48ccb7b933267355dc1c29c87958a791837a9443c5452c26161263794b0b7b885a1c3390e28d4f0315b09052c2d5af792853c0c85bdc47c5194256c2d0e455214cd4e404bb42def432564052b52903378a514e509be17576087712687052a9f0b56a1ef76589aa1de62b4bf142a71124cabc20d5a578bf5388d0bb90a1e6950cd428c7ba84ad4394e22d5f2327e7ba16539bc999331aca790a16a583ca46594a5795a2fc1bde665982a9294404f34397ea31464c887c2e6a42d339188fb2d4aaf44830602424af212ad306175915f350a3212f3858f37da94fe216a32464a509528af20c0cb09529de86ad256ada170709f296168187cab43ba06a584bcd8a07b3e51548c9488b84a9686ad0f6859f6c123224617070c23fa1ecb7b884c2c8a9eefb21695c942b6667bb2d2737)
(k 9 13 0x1834b1833f1075785fa148319d4f231063f9165188b1ee8397a944555a65851a9cf797a4c3ba0e2b5ee122ad0a15da06c15389fa1277182a741d466f0a1798a96590a29d0751bd443d4222d5a32d46116a12bccb14ec112780a8c93916ad918cb1f2ad49a1c498871829f87850a1c9f24cce15a9309124d5a870ad85a7dee19620d829f08aa4d9660aa44f8cb3ed26ad0f67da94fe1eecb0e22e90b7982ec54f76587f60aa44042eccd0b799961fd82a50617b8a11ee93d0d2622a5d294fe1dc96c9d0362ab51622a9188b52d0c48d3e5094ac10f64588b85c1c4548fa253e10b48d3e892c54211633a254acb5790145487a3a80a2a6f2945793e4564611d84c2c6590f1f2d7152e9313ed1f52a2421e2a48d0b3ee7e578cb29612b121e4fc8b2be2a4a483d643ee9294a965a2b6f310ead84b1445456c26164bdf610e8591d94a670906721d5b1565a4d4737)))))
(br 121
(br 93
(k 9 14 0x10f34e0e938675f907142698df274784b1bc814bca49397e12637ca460c3c8f8851f51fb291294c852eb924e3046717f072aaa48a194a3e44a5e42ff056cde4b91f2d879073e43799627e6fb2cc64e41c8b0a183a632d15a17c671bc734a5433f90b1c25c7c982a3a29097faf4253091eb0f478630999890f7c92c879ed8e49d070a1449dc87a0e2264e8f094a12a165b1c5548fd848523f4d93a12974083ca3c49d1e672ae939f647c4c68b27699dc1949fc849fc26524cd130aba256597c9c27e3142913215ca5c9081f4f7099da2625e4ec7498839fc8f2427b18e930891427b90a5dfeb11313e48ea0f01939071313e64e8f0851598fb061e2b31f4064e81a288397498b050911f4ba0e23e6f60c8425d26aa89398a024c54d102c18fc9d7209dc046091a5cc7d2e4ce0f2124a13335b0422583218f8a2c1cc180c9dfe9f)
(br 99
(k 8 12 0x12d2e447aa43a9270b07b1f28b56842c5b989ed52c526247832d43095f88b1167516a2532d0db095fa4e1632c11669a492622d97210f649854c74f942cd72d8088f40c42c3d91335a16699684891b0b81a8c42e5a42c2167b34885c94e2bf84a4c379428b62a9428e4b9f8fb518a565835cfd264c498be424cf30109749a827fca5161e549252a50ce3ccc5238190b28e8328ecb07999a16a39ee1e246a324c10d233d9461ac9d9ae7b2d5273f12e50a52126975c8a3c8d328b90850a2ca79032868ea3196518978d2a145a9494a5c988e220c4de4f3323b0ba68cb4fc32825cfd1a7b10b328e21c4659966ea592a4e12b1)
(k 9 16 0x8fa16106b194c0c5c82d9170193a7c5c893948b980884cdc52ca58a27e47e824dcb99893f94c0c4fd732128e29e8124e530958a8c4b93125e4e17a26ebd87a4e8f14a870c12e61e9f0b94f8b949d7a9705ca5e4e938f84fcdc338ad304b94fc3c9497303858b92521a572970478c194a5d4a2b4c10934bae53f2780823af95366f09049c85728b08198a0e212812e49193352a3d17270795c8ee3390951c7b4c451e6294c8c948a4a9b3384a951f03033a053e14b271dc9499c3c86333d1d1f0f58b2c1cca39f93f818399969784844cb5030a33093f4cd130910f033d655543c0d4a41d472920626e9351ae6160ff6087b1ac9332ca6893388cb609cd4a9707d9cd4aa380842e6ea3146294a394c3c42d4a5187749c0d8abf0875295a48572146b9292a5136bd27c4b8895e8675a890a5d72938f85ca8c1831f1f260c9e8a22533183277fa7e0211e3fd7ea509dc25fe9f6288707b9090e9709735e42214cb43a4c526668084bd263e24c9719642a1e528110e28e998f2874d93349d1f2468fb5c1272148e92875192323e9342423e7111a8949c852eb9035c773d95b3ed272147d2e42499a3f214fbfd62d3)))
(br 94
(k 9 17 0x7fc0c24e072f41c24e5226e2a819f61269494784a0427e0eb985a8c24dee25285c0c09347ca6069b928399f61ed0b81a6d82d705ca6c9f8a84550f2b35c9f448454ceb9498ff588931025cac54624ca33fc498b4a4e521ed23808872bc7ba669f44a3e4a3dca31333fd129f60812d51c051e8b88f4384bac5fe6b2467b83b4c859274988ba16c1398a128c519831708acc46b92e699ef294c8d716e4a930a33050794c2d020f72d9ec4c8b63d4425eb3192a4c499250f3073066622444c948acbda69f4788cc543d51f251a64cc638ac1c4a54254d2f539194253ec17faec5c9fe26ca385842cce698e6a5266a1067819a68ea1e8f2066986787a6c48e1e47d0e974482e61e2e5a69b0815a94a971828591742cd6a38087f23c97073508a5284ce872170f0b94d87352c05ee2470f1fe91c0cf710310ed33fa6c378d342491a2b0143a8d624244761333041ac62a17301519294052f272028491f4a5019384bc06664ad2f8ab4c4b915a488f368f945602f7498849ee93a4c7322e2c69749a16810a3a98f63dc368fa3cc54f549a3c4c894a931522a60c2542ff5d88924e84ac45883c8ce4ccb689698b15190943c44983270f3155da3c4490f05d3ccccfe25b01266934b88aa177506f8a9629951ae4465154257625f1569bfd3ecb)
(br 88
(br 101
(k 9 16 0x246af0419254a48d4751a1c49e121f27f7b88769a4c918299068752856a1d461332c3219194aaf212a34f82b49f84a8c1fd5af749cdc12634d3f3124b01b48d324e5210bb4cc421e47491a652a472981869a6c37a8caf07ca1448e92ada2a7e1e10650abc858d38ba6c2ee624a5457ca4dee4d47cd253108327e63252aa4cd3e13f338ed340ce19ca62dd351224aaf23ea35291d7c89f0a34f9772598d4c26ca38587c9fd262950f2984a0448d5e10f332630311657c8c4050ed34d8d31a68720e8a90b8490b48e1e6f5193324e87c8c4550951a1e6f4f88aaec8487f3cccc1fdf72726615b153fbdc9390e4843ea5f153fb4d26b91762569199c87b188745d5e27c9313e49a244393e0833299d27152c64191621d5ea508ca02af4393f23938674ec31c5c57a4b238789390f23818a312643cec51a56127278e9275dcbc28e2a24e6717848831064acbb404f72f0af54cc71712f22b47418671fe02214308beb55da4dee8f13340d1e15a418a380cbd0e2c68490ea385821d8c28f213790ea31474cd0e51d0137a4e15a809be2a8b0a6a3cf609747267014948fa036143abe46404bb1257ba0c988a11c54a20e2b2b0f7419313e5773b1ee4ec8ed36130b49b1c406462bd066988314ad348d3e1a6a5499072c69318e5855f2313e23e9f52a0e91b4e4215e6391f69a96122434747d238184cabc63a2c81a3c4195a870af9192f69a7c10c8ba1a4e2aff)
(k 9 16 0x1033dc81a46425f6a32161bc975c91747927456ca08f9a90b94a8a937baec3edee42484bed461ee20e06930849ee0640616a36382153e85d8c40cf649c973ed273f0551350227c7b134654488d1f48f19424ccab911a3eb1e9a1bc7b42c2499a06242939bc49a5d7225c8a86ba4e42892269f7f83d9f48307d49d958e55c49ae449906c77ba647f8ff4992728294c542e5267fc86ca106819ec5c9575a65252529a2a4deead5d849a3e8107b24daeb90de438bb35cf61f52647c6ba4c4546ba3f2144aec8aa429f7fa643de9235c6ba3e9f8489394837a5c6b9ec24e84a147d9c52e935c83da5c9f12e6ba4dfead69cbc2be0640d3640d46062cacd73da16931039190343ca6a1e56c252385a8d8e1af690f70921649ca424eb4a1293448f73da3c42cf61ed26c71214c91eff5d891a1c4f976ff69c941be162427b8b931e167b26610f4ccf3355c91543d029f2265244595f2199bfd763fc8506b1ee462427b7fabda707))
(k 8 13 0x2e45cc2c89a0e226816086096c9318333479152448911f8aa644cd0b9695e17493cd5eb070ea1d5222774344d1f4091f4051ac15caec478812564667691a3d82d3085c2442e6f0f40869aed1e1271f42c5d891cb60255e170f0979a90b37933498b0a247591c5572cb0fb28d5a28d8230485a8d7e1469312651c2d07638c50c59d8f742b04428c557c1da62ae12e63a4e3e2bcc785c24808894a4c785c3c28d2628d7e60855d2643c5d0b398c14792342c85a4d8f15080cbd0e18c7315e3790f458b82bd02831ce161cc9bad4c70e6ad49bdd9625f2b1ec8b18efb1030d6af8a8fb494ad4984990757a067b09397bed8ad31a6638af1a6938f84fb4cb513eaf1a663a4e2a0fb4498f211825a835a0d5e24d8f2780b2dfea5))))))
(br 96
(br 94
(br 132
(k 9 17 0x870739b8a594850e2ea555b0cd71a630c61a3c65aad0630cab57c5451843ca58621c4fa546196e6ba34e628c699ae9b408c31369991ed321e30d5acb3f8d324461a7c69986d735bdc438972668726639899c0d0f47b0d4223c999eea143cf330c3790ed311e7f8f350b5d362262352f8190319c7385a6cf35b8cb1ee99b0c69a3c495a6ff4f89143c1cd6f0b0b785a0d5642c20d6efb05d18616ab1062869f43d56c357a248190f55885a05464ad3342de62167fc0cf36b92b42c28656285ae4ae8a732963d65685a3c2dbfc15a799b6061b61eab61a9c1af2f4b899a269721699bdd3629c9f3fc9988981a3c42cfb5690b3ed3e736184192ea50ce3f92ea10f74d8694bab44ba7d960e697083105334bcdc8ca4eff798509063590b47a449f12e46887508a5c2d1ead26ef351b3c8593333cb72865bc2c8884f8df1711ab7a19e745398a30b646adc35cb72f0af1368d5b9e63dc5b8699be2e9b97d1428e2e28d9f531061ae83a5883a9c2d025852519e1a4f637ca43995e2de674522e4ad33679114cd3e50d030e7335b96c9e93344bd43d8e657a66204b741c2d1e0de910e74514e4891fa2d7caf24b337f839a349107f618a3398b748a0c4943fa8a87d0d1216e2dd065d48abd56bb)
(br 138
(k 8 12 0x35c3ee2f4513635cc3478d730cb73990755899aecd77fcc42945dcc50234c50a1ec31a629c7f618aba6cc35dcc51e40416d77317fa642ad4e0de40d4cab3fd7642c30e4e8f3fc81678519a7311965dc9c5da0424576ff978699027f9566b1febb83c6449d9e32cfe55d43a2843a6ec30d6699f65dc9d1e28c659fcbb2bd56f90cf155619fd06146cf1867f56a1e43c7f6b855b0c2ed57131f66197655c9c5597628586ff4883eef2ad08a42d5432e0e959f6670ab568c35d8cb10ec3186bbaad0e8a4cd4b186418c3878c334daf6f07f30e566b8d730d77430bb28d9e266bb34dfe1cc6ba0e1629ca509aa16199e6329)
(k 9 15 0x7fa7c93aac6b87fa7c47a3eab0c35185aa247ca45566b93c043fd2e478449ea8f559454cc3b91247a453e4a447a7c22586ab96aec14b2923d8630d561f2ab1af29858d73cc4db2c49d3ed30af2151ec307f21d8630cafa594323d1f9392eab44894a8cf329685842cad0b47b0c52c5b61aad4e32c8954d0b21627c6f13f117a834cc344bd68a8f13e27a9f186579ea69ac93d4b5f212298a8a41eb2c311facabc47e829888f24a9aa4f434c6d244436cc68af544aac578d75b9354446f618d785ca5770f2822d2791fe99988ab9e8ab3fe321ff314f4859114c51e7fa64479471e557590c32bd567fc657648d11034cf51f591ae929ff19678478f52274755aec619ae7ac2c489ea091478e6c32aeb31f444186266c347a8447a6c4dadc5b97685aae5a14f533fc2de16abb4cc5120c333cac6195f0f07b2630b5ba44d70ce29513418676190f55c36b0daea71ae12ea56585095a670dad715a8729d86216912b546cf1575651226ca13487fda4a1cb48a30cff276a1b5cb614341b5e16bb94c0c9e889a0a3224f6924e6ba249ebe491a6a32d23246d392c046b8d37a8cb34c5d997019a8f535e7b534788cb2c4d9f63ee02c3186d79b8cb34caf1965dc9cba86b32cfb809762967d95a879775932b0c19d5781881b3ca1c2d7621c7f14e73618c3186a569b5e520949f26133d4a28deacb14645d364fb4c3ed4357844c45eabb13e87976296659f6ad0d67da7cbb39b0e8af7)))
(br 86
(br 103
(k 9 15 0x39c1d0b3ec7fbcc445f64cc738f87549c850eaa950b0c7f98630c5d99661bfe4230e223ec4bb2c4ce3e41c4bccd97211961d5f632e4661c457224f3314aa110e5c9fe2668720e4ecb8c80fb4198b6134cb47d987112661468725e8625df6cb0f6618831ed2230d4a22693a0c85936619968734a865232cc3146d705cccd772718e8fc4df3150d77d888ae488b5d7635c1ec879488326d8ea11361b4a298e837dc4586094929a2d0cfb39b0c4d9334bae596f71521772d5c8ab3fca3875a78559d686b99093f4cc28e7f4d1565ccf6321465dd0d474fc3790620d964f434d0d57270c741957131965d848d0d56ff94c0c4d95611e97b1d86515764a54617663ca5e60c74da8450cac30ca350c2c28cff31d42f3ab8285872b1295098a6bc4c30c73639761066912534b14a151c2c8a8bb97bec21c83349024a5f212e5dca45492ec750bce5a2ac11a479cd8ec30e625e66bb176204871567b8993d1526d85a8e3e10650b0c4ad061b431e6e97a0d86fb0879497228d5630d8f1303da5c9f3a85dbfcc750bce22036906f71ce7e19e8f2928eb0cb4959159f894bcc5d9072599d54519fe3ed8e14641c2cbb266fb4792711f2d55d34858a9a8d0225d7223451a04690e65a9d51e25c61a4e8f55cf60612f3724e20c979587ca5e675513628d0e14b034cd2f1f1334bbec3f9061fe7543a859709)
(br 97
(k 9 15 0x2bc46885859f69f08d1ed8e9b14531df650a0c87847ccd5e0c7a6c544f8734790f458f842c3c31d5211e439b4e62ae7323d0b0921e1094790ea16387323ca6aaec757c5435d16424b94390947c0e1628a63a0c398fb41a54858f66587331d4287216515f69f7b9d435e520a9acb1e4208b96dbc4f421cd7a5ca65a730ca5c98ea917247a161247c5c8d254c849ba2e2e5530f0cb87c9e0247c26e3f3310b0b23e0de732e686cb28a53559909214be224bd1194bedee0eb0926af94a48f9967f9a733222659117d8854451e83069478f2117094a4caaf8a9fc34cd24ac84c2cde34d4a1ff4325685a3d5e43c3d8b951536f745447a0c4f4d74291ed30f236aae2231c908ea1ec5b87ae43d937453fc939ee2e61e6f037ae536d314b87a4e49c218b70f36aae3e23c1bce70b0b91be965b12a479ec6386f7fa6c4886d47aae06a7109564de1ae939a447caf2846925d64284d31115785a3e939bc5788d8f8752868f942699a8de1a483a36234539909212a29a488a1e819290973384914234691be130b4788306d0da6923a3c47c5c81a1277122a70ef07558505218f87f969741ae479a45d96a3f350d79695957c97a86f78f9bc4788f83c4572267031354cec61fc80cce9b1528a47e670922214d178f95e2ad4e4acfb6bc85febb)
(k 8 12 0x1f7153dca312762bcc848b93fb2c4ccc57fb4c3cd03459033dd36315460fe53a6ca320225c8b5384b51aa321296a2d8af3638f711f137293493ea703dbfe1229ca33fe52c56989998e879ee2be167565a9447d8e2e5a6212c78585cb4c31e130b11342ccb2e60f153f834c45031231f079c0d07aa93b4789f11e6d8fb4d4e45434bfc40d150d32d949f2a5079a07554d6de22c9721c859e673ac865216a50f355d1a439a65b090d2071968d329528a50ee479a612d36287729c2068f20e9734bfc4191e8b92e47ca1c0d4e2860e9108d1a52e40d1e50c8f83ae576ab)))
(br 70
(br 123
(k 7 12 0x9db4c404c2cb0732e57669a7c47d0351852d5781cc445d774513130b1d360fba2a6c8f1cc7d94753606c78484d215035cadc35d763ecbb508a31194a5ae5caee060a39484a4ce8395a02a514380976b965b3c5b8d7519762a4859f665a8e6e3ecd72ec1f6d751888bed3f3714228e021acfb4f9774539854a1c48cd67d976242a2bee229f202879769b5c903232a143c51b5d8ec3)
(br 129
(k 9 14 0x21e3fde6ab10e3fde621e1e6bb0c6b87b2ac968ce9b989335c8d784adc5c9564ad0f5a5290674d8e7092e56e1728719c79add860734dadc5cb0dae152c31726b85ca2c4ca3d86b7065c8d0e638278b7095baaceb0b04a5e6bf31d4a11639ced133fc116999887322ca5a8e52d708363885a8ce7095b8a3b1c41adc0e72979bfc43cc70ee5b93763bce523ce12a555b143fcb917277099a254251a3d8623c5c9fe9728e1b557619dd564c509106ab2264d9866bca48fa661ec8f35c9ba6bfd6ebb11e5d556638c70ab629e455a26d207b639ff33548f35c8c3186c713144952ff04b9a55999ae6424c53f0f363ccc9fa675d18e3fcc335ca59f8b520e634d093a0d565ccf63228f212a6a3cc4998ff2ae7f2505dc96a65641ccd724696b7b0cb45188335cbb478a3a0d5624b3f4cdfe20d8f4d0a3479720e6b755cf6121fe8b30c508a398e6b5186d55a44898a32ae121471349d4a8324e5c9fe3fd86bb085a94b7b484bb2cbb938a14c53d849430d75d7fbcc5d94a16cbb05d2dc813d840c7d1348cb74b51b5e52cf)
(k 9 15 0x3ccc305bc7c55a85867512b859f60eb5512d559522a5432b618a94b454a85e6cf156c50a3618799dd5627c88b0c444d68faac47972559973d8089f0d27ca941a5fe52aad8a30c4cd8648a7c4b91e1b4eeab5d8f327c1566b658b930c3ccee4ec79bfd2eab8fc0429556c508fa7dfe5c847d3eff2e58627c47d72971075c9dd56bb9089f3ccd71ae5c8a9152b961812287939ad1f55c0435d3b5298e55b143e53e061aca228f2e58613e478eec311e83ae556bb96b4c519566985b9fe9f146d7618c32dc4dcb961ccc3cd865ba8c79956618ab3ab1e163cc799fed31292761a5172d79b1c799fe1e6a36b9a69f14628c94a5af363adc1cd6e20d8e0e634a7da618e93c4428547638615bcb5e6ab6288b0a950b1c18f2b968c728e3e256c750ccc2054628d564ad8f131864b4a19988fa7d4663c2c4b84b96f4d9998efb25235c6b93851cdcff2de93835a8d52c75084590b51cdc295f6731f6810a52dd8a50b1e5af367811f3b8bd148fae4f33fc27c47a84831ff33939434d4b923cff4462e6bb0c3991e5c9134188124a8f28efb998409ff338f88f11799bfd42cf0a13fa2e4b890c9d1751cee29a90c9d174187362aac4cd36514c34cd1e11f99d144ce8b63398316c673558c33cc47e9b337fadd77090a35b899558ab52c55c9c16d7255aa58632c698b965a3eab11e22426cd228d968f23eab308659fd1f54b0e0250cf321455a8484972b7172cb31cd70accb66e2151e24650eb287558ab9967f5c98ec3858b716e29516c71098591e29696bcd0b63a8c4f88b31d4ad323e4a65a13c9e8a39a76f54e5a6125e124b4f90779ec254aab6283b9424dbcc23d366badc42d1ec303b8de9f7988fa229f61ae4418b75088f20e775c850a7c8f61aad770f)))
(br 150
(br 98
(k 8 12 0x26ed72fcbb1a620c7b4bd0b5fa94879ae9f09a22d2f1ec45c2d4ac7025e8b52c24d77d852b1de642431de631e06690d240d16a521211e45d574dd0709116419a54b0b51b3c4257629559051c2ce7099b8d7085935329142440cf628d03109799ce16a59484891352ca489a6407337c2d4b0963adc4c8888a92ed03b490f2ee522eeb2af1525d8c78192347d012ae8398f4769bd421642e8e831a70f2b2a3bccdb093490320663cad0118ef32b220e5222c8f1e87720c8f369a431cd395a0287d4c34e5634e1f4115e20cf3818878788763c2d4aab)
(k 9 14 0x8f5da7c2e4c7859355db0c40d0f85a025dadc1070b5b98e5093ecf18e5d88a9fd0b0b98ab2cd3202f3102205f24546121e5d21e8aa0572bb4f85d18e6f0c72ec54578e64cd0b1a6995ca244c899579520ca9911f55d07699757301099174e62651e2229f174995caed860c38aae440e16244af206d730e5211f4ba6c41abd0228c6190343d1651a642fe065d5ca24619ae4889b1f285a8aaf4086d47aed6e30c35e5230cd77c907263335cc546395244cc30a59ed46d7949730367a54799a62256e0913cd8e80a2a7f21689558c713efb09f848c779a068b32c7a8690f3449ce126ba8c225ea5c86910742d065d48aad9eb51335c90b3cc37b0d8e172949f2ab21e488b94f9066bb0c7985cc54419cd87011e6558988e65653f37619ae1866bc547363c2c18663cac9b98663bce122acc335e1e2ac87b0e026d252106c334ce635cc334d7234c8aa02c33cd8e20c31d2761c045798f0b55974fe4bd0b08b348509a52242b0c4c465987015c885b5e531518e54972186f3216d794c0c459964d8c327c61a4b2b09b7d942f399840d53859872b11650bccda1f61e67332ca996f0385839a4e6d6185191c7719c79a5cd23941c259ea5))
(br 54
(br 174
(k 9 15 0x6bca453bfcc714e548b551844d47091eaf712a53943033d8a90ff31e06a73ab3c18efb3cc58ce663c2e12424f508357bec42deabb7b8bb1ea849ff2f0a71d4bb4a850c2448ca58a7b1294188f31e12505ea4dd296bc2e06b70895094e4c9215487fc844ca521328f31c4cca6b303091bd602f71fe63853bcca21fe63a9c7f90b63aa4eb094ab0c80a42089679a47ac2e06129449a5211121a6530308934833d0b95925a39a5062a4ea79c258aab12934929618f57c8f962847cd329316420c795b0c5592b61b4c4a5a663bcc7d8f56992979b1431e5620c8b798cb3ce5e252f311663cad86cf0f532d4651d5e25628e8f2513b79ca58f0b848b71868f252c716e63aac5f5567f855c7c8cc2d8e25f4710b30eb23397f2b1428fbcc91b5e52a7092cfd2f0aba9cf6128c8691e66bb0c4ae126bc2e52cf047aac97c844ae1725848419172f18e5b9e66b9ec4ede66bc2e52c5818cb067b2cb7398fb0f9464eacb47a0c7d87aa6c4651ecb67cac30c7da8e5247925464619a72963b5deea5)
(k 9 12 0x2ac47d8655a9cbb0f32ed56c50a57f8c555c8452a22314639ff1f42e620d752c2e322330b16e61956bb232cf0d252b16d223e85a2485a94c50c32954e5d99e62bfe430304dc0cfb042a069b7dcac515eabb5b89b13665a959e28a7314a80b1d86f716e619e6186d78f83aaac5598ef320661b5e1620626df6b735dee29c819f6285e629ca36bad455897d1d064bde6a567c2442484c0d6e40c9b1aea367851b3c67b2c79885859970f0a37d89b20d96f70f532df2d31ee9baa703528679863ccabb5e17031033ed0b528618f965a968af71962fde61e635cc59bc2d6e1af0b32cf33ed9e2546990b4acfb41a95870939852c6f7bb2c7a996d30f77d8f75d8a72530b1eabb2170981adca2893ca6060219072b52b2c54d0b52c0e12cf14e1e487be49914f094a842ce633d970924e87a066f0d6d352b0d1e32cf510b29d4a14aaf3d58b0f21621661a9d4a42d2962c0c678879e74b25679c0e1623c7f0f381a9c30e4e42e06cf528692a4538ee4790ea562c25573d))
(br 158
(k 9 15 0xfe99946129f2128116e30c87add32b90af6193e1760f9a2c3c5dc25e69f14e454913d4d751b3c3dd0f40d454dd36107036b8fb1070b2ed5eb740840aec50e1e8ab2c5da1ef30de4cd3ec311f27e66cf11f879ee8190b57903207311ac619e71f99adc658f32ed7e3cda6995ca545c8a727c81996b96790940d6e15e6955ad44545bc0e1640c81bcc7a9e6d3538d312ecb10651addee2068b1aea3045a7d2f331164bc9f4b8cb216a9c0d468367885c2488997150a3858cf30d96f70b785c0c658f740d9efb1867dabca2865c7cfb9bccce61a71540c40cd34d90165bdc26ccb7b94f0f0a37b8a31fe2a42ca718665c561e990f733c7b89f67b2d2e26c3dbcc67b2d7e14ec3186f369ccd720915399f0313153c3c5391f3f8cb418809ad5f1555a9442d4a33cb70c55bcec6796ed7818cf938f314acf2de1231435eaef71866bc5427cb74186bb0dee30cfe0fb41a943ed3eb5678b70b74197e2fd2af362c266e43d031e69f11551851885a8cf34fc256acf0c5214f3878c581a2a20c852d612b74085b93e2dc5dbce1e2dccf81afcd307f32e1e818a769a9419e5bafc5b818b730c61d0c53bce1e8520667ad44c98619ecb34c8fa4699b0dee14ec32dccf81d74538bf4d8438dec317eb74a8cb214d3528cf5ac257219e53c0c53c3c8194e1f68b28c85c0d9e20d5f0911f3f85bc0c51b2d061fd5f150cf818a71f6cf8495eb50af3d61e1ec94c2c28d4b5d81888a9488abe2a21645a9428cd3438a1a7d5e8984b15565d)
(k 8 14 0x23f03172f709b27e127f07fb0e829889f84ccc6796ec717231c7b9fe63bd4222c37bae6ba4c4c716e186f7378c369ae6421727faec225ae31e16286d77ba66266ff5db0c186f75c9fe63ade12232ff1463fcc75b89f35c99bfcc761c262a951ee3fda629c4dbdd6e2070b455561ae8b1729f3d47c9729567ad4818c32ad8e424b9121619e6c7998b90c22bcc73ac243ac0e1624e284f547ccb99c244590703678619967d9cc428c232ceab92566bb1dee21465986f78083f956834ac1fd870122280aa4939ae14683558d340caf7f98f1903fccc3ee66ff4f8cf1fc9b8cb93aad07098aa943fd3e5045aa7d561473714ac77b8a54c60610b2a54ac709f69bfe4219ed7156106ab4ca962ac5)))))))
(br 132
(br 121
(br 93
(k 9 14 0xb92c676898519f4b91ccff33d1c26687b0d1a2ad455e8a2a548d186851257fcce9aa701365b0fa388d24a5fd366629ab19d8951564951158a34ad3167ec714d3e87fc957a2e47d142bd18aab3b85197a4956155b14a38bd62cc4329a67fd364e214b51365c895619574d474a493b284f5446b62e4ab266ffa6a347f8f242ab6bd53885d2c85d1d3311a949570f11d4cd1e399567fd344cd1da286f9488d7f87342d1d55cfd6e891452e52922667a39134bc94c3c87ccd4e43d134cc4295a3d51b295b91d276c507b1ce4a2ea344bd33a4a7696ab58e1734d18e5cd1c51a3a315565ccf4468ba4296156ca64ef92269790f4bd1e5c9fe2272d4be9208123cffb1cbd3f1ff278e8509f442a3465ab456c76522c4c90eab709f48936810b74295b2905a9f69a56b1c498851f59224f4d4fae4a4bfe669725216a56a5d722e52931e8e1731325a92a434927a92c767e1225f9dc0d6b55ca529716a468b54bb1e5e08e5f9f7471722e5367fa5c4d8e6234aac75feb712e2b4a17db1e660df4752d555353d27e23c6f25e7b1d0f52f4cba593d4bcce4ecf)
(br 99
(br 103
(k 7 12 0x10b12751ac499a6a40d6e1ec48a4c8b5c8f540c534fa81142ff12e81add625243da174d2172554a3430e564ac6f25d161bc5192d39cde1614288a2df6a50859473fcd28d53845c7445a354a4748d1f56228c8ea4d52c507d4b89fa66977d84b4d2468c55963b2b49841a6f4d1cc2936595a5d16b50d21294ba84aac0cfa23ca1618872068f206a326e7385861c4461cb5f644462cb4a494f95c0cf6ad)
(k 9 14 0x2acda950e67c86b4b89755a34234f93693b4fd2513b1cd6f49ec292cde3aa515a61856a3a7524a5694d8e9854a1568d2b413b38d74da2b73b8ea9652a70ad9d87ca34ad419252b63a11a1c54a56cec92ab6abcfc574a992843a34a58892756d3cda0faad12f49cfabd92736d34528fa3e4a5276ae952819ed1a22c819ec939f55b4f0359f645a9492a4e6da6ad68e2340cb52d564b1d1965aa3a1b64a0da5aa2cfb0459b54acb93d3414a6125d421ee0629596ad99ac40eaab2c52a126b146830ac55a4dcb102c69a950b1a6a36060e74d54cc42acb7175425895a534ad54856c7456ca4e73f3680cea11c45d469842d4ad92855a34ad949cdf228c9107524cba6d32c7a8ab22d42499964bd374fd3b23292a3aa497497a6e9db2eba6114957492d349ba7e2dc6f9dc74c24dd5527e4fd3b36d765224b4d2b46d1579b8939f8b71be771d3a9cc389474c64a24ccb093379567517eb1a6aa4a38752c69251cab25ebf23337a6c0d4b0b0738588724a935892d0e7295588d42c1ce0685adcb1988399533f088aa67eb13d88d125475426108d284939b90b5b9cc49957277c92d5848ed5496a3b4927e2a6762a52799845986164706d56850a7681ca44ad3ba389bc0d3b85c96ba0a93f9173b13b85d263a5d03dd6c49cac4ee4aad986ba07756a2cab93a0628c8eaac92a5a8ea4d534f08b96899a07254b4f63ec92cac96a4b330db2956d1a49df215d9f86f9dca49d8a11bcaba3c96162b73f4ec99961adcdc9da7f0b8e9cd4ac5))
(br 105
(k 8 14 0x13b4bafc2963ab907332d2ead15a30d1e1268d1271d5c8852d4c9256730a55a94b10b2b61a3c7c94912f30cf942ccd1d52ae42d4499b64e87aae7a2b4a512b3690abf32455e56998428daa5a5b0e52a725e51e5614e43a14979992f1ae4394e4bcad2708d2b54e3c927518a342d1c30849a9c8793856af52e12f1949d0b335c836c9c98d1d5635c9710e4bcec359272708598d1c9291dad92598ccdfe09752c747f92611c6b3ed4a6d0939286d2262242a344bab652b1147959310f5529f33d9387ca9cad2a443ac4a3a4e1ea819166d1ea915388f1cd0ea594854cc499a4e43a95fe55c4494b4743ca3947368a721d4a08f5e9273d7cc9d56c5)
(k 9 15 0x5358632c8f11a8ebfd6333047526b79f85ba3663290892fc44ade7e2b32d0ce4fd6f1d5287317e6199455e6e4396eaba6c2c529564c442cee3f87755cfd86c5266256b7478939866524a7394846a2ccb0bf2dcc5b2cadfe2349492e4a4752dab572cf1727f94d10af95b90347481a949585cc0cd6bf0ab4bb5e7a0fb4523aa69968f3fc2fe8a20651cdc6ba3caba6d1c528fa5f9962fccb3ec51b5e6e43c318b70325ccb12ed747865a2d27136459962dc0c5b9ae977f86b9b49755cf56222d0310e5fa8c3d4a6a151653606659ae8f1963e4cb49852adc52b2cea1034769ab7449cc4393d1f29314a751464954d3992509b9ccb34d81a256e6baac659aeb985839adc6baac1cd6e24ed755a2424ab739956f962899c644ba97130854588551852e57114b83e9af3d93cdc23afb9988ebec315470b9b9cc978d79590b1ae35d2f2b9f8871ce664fc8cccd2f4ae0627b595344952da5a564ad4b32e7b6193a3c9593f7d82263a7ca5d9624f4d127a6a3493cf4295971d45ae41fd2625c4ba4cb6296107219fa5df627b2765899d3453cf40fa93b287d81a341f67ab114d9990332e7b1d45bfd9eb5))))
(br 101
(br 86
(k 8 14 0xd331c40849b24e6266b763bdc3fcc75baec558bd535722dcbd3987394849d4cb90f643926bd2523a972b77b976972ae0db031cd8e0e64ad1f49d2f94a5d261fe85116c75892f0971bcc2a318630cc2af0c2c77ba941d4e60eb0b5a8b16388518630ceaaf2d45ca529731dee26cbd2969993363add76f908b618b931d6e25eb715ec316a0ca5cccc39d5d5e21d8f0b3a87c9a62858eab15e22d52c33f84ba8c1cd6eb51fe8ba5ed34987f93363add7634c418ff4594d43b1d6315081508a30de5ca6c9b8e65ca4c3a9721ec691d4e6975487b8b91ce669310ea30752c8d21bc935c8690b27539a5d6a28c958b999a4c970f725e562dc9799a6d76cf)
(br 94
(k 8 15 0x42c678559fc932c4cf9390b2c48a9fc47b3e06093678a51129b2ca3dee16e55a2439a4ccf4b94520649d2623c81a259f6107367c963a12e933dc4788f2052ecf6485587385a2455ac61eb5055cad0e45cab43c7f8ab3fe3e9f4491749c3e8c95c8e69725642ca445e3a1f5270871cea71795c552628c9322e9b21c889157fa7d6222a7ca4c3e5268f43c1729725e8f52b25eed30679114ba0428c5dba8932dc4996e37cbd0a2c49f88a3cfa16e972a699b3c33d020de895a8699dc6742a3d363dd0b145584df1733ca2942b7399272dc93c544db3dfebb)
(br 90
(k 9 16 0x1fe85a244ba7a93034d263f8eb533e62a40cc785aac85847bdd0b4490b25c31e17150e6f949adc3fc4395eab11721a3e7ab10ff4290b12f53968972247f9568314a559261a52e7d0ea1627d21658a95068f9eb3c5596e112b707344aae162948f0daab58c3c0de8f31cff3e8c73fc7322a4b9f56e27aff1cc4bae42e65e2e47349cffa69f59ebb047bdd0b9899e09a49bdc4baec2ec937c94b0b09726b3e5a25cd312ebb0a53e51e25c8bbe572f712f8184bae43aa3e66cf08fbe4cf47956b1a68ab24e39a4c23dee0d68f24e160ce8f58a945b97654d2f49a5c1ccda2949741843a3cb924a7399b3e7ac91f24b845c931bd2eab2dd1214d39a0640d1249a96162dd764f452d6cf924e24cb73e481a4ea54795663d3562224534fa930e2639feb112e4dd8e25cd38b87593aac4ac7fd0c44cbe061746390b39d3666b78a895a5ebb0939ec9c4ad2f5b93d4bcb1aae2ae9f2b4b87fcf64f031275289bd35253981f52e45a94a68ba935cccd9f1d)
(k 9 15 0x57b24cf0b7324daa924e57ac40f6f742d923e4cf085579773d099aee2e33e4f4d589f40eac30ff33a3ab10ea58adc53562c90b95b93153592f7548c9126ab0da1ff3d42a4a2e4aba6ac5a610b1f23e3fcb77dc745ba5c47d0b5590f4ad8647d0b4f8c324b335bbe488a167f9373fd111372ea232b47586222176ae755590b055aae8385cac1070bab8b9176671d5b8ab3fd3f155786d22a9329a7b93145526b729a8e88ed34dab16388f2e43b9727f8ff444fa8e88f10ab90f6c7a6ac413f177c89f4bb240f92dd153612e7cd155e22aaf479157f93b5358eb75da54859860ce5bc74338895bc2c4f5fe10ba6c751eb10c9458379571d4794d4bc38c752ecf13d998da30e1e5347323d92f75484762ea9ccc5090f55c7c648ff358939ae5240ca31b62a50cc31930328e3e23d1d05ba2e833691e184439b4cb4d99ac428e6e1154769b379996926f5d8785b9cc47b245b88f429528308f1dcda448c2ababc2c45d0b54d062dd0b0e6c387847c5d0b116c364bdd5e47c5f88bbe45348599b241f52f1d5ca4c5f845cbd92f722e45d274f89ed4d0e4765221d721b4648db3d475feb1698f708b36ac442d1536a4d2d2170f09540d564945b88f85d35621532b092aa4979dc7d1524a97ccc4ecdf0b49c758ea5))))
(br 91
(br 93
(br 166
(k 8 12 0x1312333b13e1656b1311a5690a9b11da1a3e56abc47e667311a4a84dc0d6a3ec97a3f0323e45e6333a2a3c1127ca2aaf4a87b35c3a9cd5a11347e8a610f65b35c548c273468591745b47467c2d1522685b5c9f889b79cd6aab1023a92a27e9d90625e6661468791d5155a9336184ed1b0b4cce612f81a168991399b3c1ce16998ad106a99d9ec89a67153eb1c9792f81a7623549494fb095234f626d9e4497666ff)
(k 9 16 0x1134ecad23a569f419c6316e2aaf0b5112bd2487cc5d3b42915569cc474fa3e57a4551f4ec3e57b17428f72d2974555a07c8f65bafcac4c52d48c2c619f24b8bd98c5c2be7a4bc7c12f638ac76c28f0256c2bd2490b1ec48be44a97b152e93d1f28acb48d15ebd4292b47c5855939c2c176160ba8f5a4b7150e62ab0b48be49756ca41ecfa4a57a1154a816c73b1c556b1d16a4889ec7d2922b1d24af4488e68db091d091b4c2c35c57c2e7e7b2168ea53152e83c9229723a85c5439be55aab1366b82d9065d2d2b0906f7488cf2f4ad17a29c83256c2254a74291556a44234bdb090a56a6e8a2b48524533081a6d6a2f4b1a0cc321623a6f20ec62f45d2dc0d236112a4297a1ed5a2066f3247b96cfa0b703293334d987454789ea673f10a8915d81a6606320d233db1a5c20e8a99a97157f84752a5a891226b546d845868e33cf9a497447e8a33cf9a4ab58f2f047b14f242875548c72ac7723d223d44ab25162530f0c2548ad255025b31c5691340d56911e8276a3aacc796a342ad224cce6bd9888d12239af47a8ab3fc7b3f448b51ea52e1699ca4ab13f51e2699b1df252c4fcb2a929ed8d272b2923fe7e16b3f6bc0c5598f131fe3fcc74d8ff39ccd9f2512a1cd1a5e88196d0f226a33e87f8936b95e6187d2b4a139cac59461bdcb70344e7e52cf5157630735a9ea909173f448b52b440af4b12c6afa345e95aaf27a899139495605bb1a4d037f9f52e58c2d93d50e5f030bd2b5023c8ab5a98f2b8a86bcad131293eac4569ae2d48f3ecbd9f11))
(br 99
(k 8 12 0xf68312a469066b26c36a6214aa958911294ad8acac4b92b2a4975898a12e9b2ad9e20d2b2b456d362b130831152d9d5362344451b310f67bd345ac55264cd254c51f1928ecec4c51549cad6207d2462b2b2633b2762368eab6288d2b45a91b2b28eab67c0c9da3e2968e4558a4edee6794747c51ccc9da66f726e162a51068d99b3e9afb25aaea8e206aecacada488d2aaa39b44be922ae764c68ea50611ce8ef90aba4b3e4a1264d8e66d1f6559ec99c541cc9b3d873678819ed154a89bc54cf5a8a330d0352c741ec30a6e0609b67984753992d4bd338aab69b0b)
(br 87
(k 9 13 0xb1454589f3291924bae4629254a51f7caac9597a2ae3e3243e95a9722a834989720c8f7b89723cff192a3aad8a4cd2b1571f0ad174718a91fa6a4c949fe4fe4a2426122a5d49556c58e890d746b831ad6573d0e31d23a23aff36c94958db1123e9b91f4d58c0c24e52999ee17a569ee58ca43fe671d8a81b5632947cf710395c56224551f11e5c9ff330c947972f7a6bec224c5a5894b165623e49caca5bec95a2e15a7b1aed7334794b3ec24e7f2b23a5696992a9b337fb0c9b9724dc83161564daad9483090f474ba892c2389b5562c22563b3710341ca443c75309592b31d4a4baab528969618ecdc518b635ae45e8da3a840c74e2474baab030a3cd706d244a32e95530c0d064744897557298a8894a48106d61a3c2a4ba40ca35a4c2ab12a6b94b25333479374cce616c5e98556f9928d710312a6141926519572248190649ad51e115206a5419d4999465aa3a6ba24e73722a56ae42e82ea25ae12689d5c52c842d8a5454bab53aaae9b0b)
(k 9 13 0x22afb40c7320627d0f858917dae47d829c2ce614619e8d49bec5254d859497db0d7224c1754a8b0673d847ccc999748a99e91458a724ca699e8d2dbfc3d87d99c974991d2b433cce8d4591d5189329d1533cb6b914a24d5a24ca58e822aad4994f2b6194d24c94bdc45b3d1a12644a3441a948aab467c9441d36167323a53439c763e0e68d4985d14b251063ad36164748d67aae06a9085126971114550621d26f77d84b8b64888596d0e9307d589134565e8e8d79ba2e0643d0309f4762a6bbec43c2d4612ec533c9d91fa6a2a67c742b51d55e92ac867d664a11a4991303112a3a6c2ce622c4b93b26c8aa0c937bbec4bd9e0b6872167349867d8cb11af0b22a4bd2b42d9f1d45818e5e8ea168922a9323ab14dc0d1e25e2269b3305b9594b2c53323b1511d99a56cf458a723a930b6b14dc0dfe11635d471312625b43a6943089a19ce1e1cc8351c2c1cc5b8f8a39cd8a22747678c5454cf8e875224a54545a5595299f2523a33d5b4d85c0d56b5))))
(br 136
(br 105
(k 9 14 0xa70a354b0c5a854a3d8aab15651af435d46b10bb468bb35d6a21c43d6d8a315461468d15652d46c56186ba1ea35889f10e5795356d562153e8f5ea242eca34698a27d5a126558c54fab5921468d1ee4fab5621e4499b47b91f4fa1455a3ca35ea5c4f8224ba9f6295a0faa31564993ead58851a24ad6189726c8f28c5689333946b10d747946c31861366bcad2643cbc23e9399d2f7f956214790f28947a7d7b1511747d3e19ca76190210f58a1c9321ec35c8aaca498aab1509b4fc7c19c971fd06648fb4fcf5fe18a972bc8a95e629fc4b9364bd16c7047cf79d92c9b3ecfe8512624d6224e5e24c8b619b55a0c745ab49f43d463dcff2ac629fe8d07bb250e325272f1925e98a9f12b56d8a3164e6394b4ad4ec347a9426294d1e262b7472a61b515a5cf489aa618a5ea7e97318f8f72ec6398a24cbf27cc717263a1d6221d7b4713e439ee23cb94b98ec935e5e12ec913125d6209ebfd3e9762d5c2ecc54f9315345f9528758d1c6481854aad628ad58b1c4098e11f5b5e8c717a8f64bde767b)
(k 9 14 0x12ed751aac044c9daea355abc0a5a3a8d56156ad67b1c0a38aaadae2261ce96976784553e51b5c16a9397b3dee35cf7578b10f6ff22a3d946ab089a0d5acf63bec4adfe648648249ed62af3fdae25cad0f73db244986495b3b1272b3dac58e1462af3b4dd153148a96262d1cf6c75585591ec50b9959f6ad1164995a15ab99784195b2f47ad424e563d8ab56b1c5156a5e98e55aaa18e7b2ad5a6ba8d9f031376b92f4dcad25e9bb5df60da673249498a29e2a24c8767ab4147377d89bbece65cbdd5211f4552a2258a5d0674565629e1e649b48a9ee3dd151929597787cf4ba4ad0f126c936a940cf3f4565647d2987af453849bec8b628284e6c53dcf60d3290d250b1422d92509854a4ac349eea18aab55e1293dd2d9f87dbde9a6d1ae95c544fd2d95823e527b9b592a514a9f92b8f8fb7ba341b63e27efb7ba2a08723ca19fbec929432b67ab58ec3057a14a11366bcbd2611795a4d6224e8f16b533ed3e40d561069515a7914241a1586126ff1fec30af29c9f7faf416cb50b6b14994543d3e2bcc516a9324f03558bd315868f11a3158643c8ac9c314fa46d1d1755a8d123fc5887d5e8b9569469316a40d1e51aac0a7537f8bd51a7d2e08f3ecac5c93d7f84f47d49cad034791351ad44f858a05461872f12661cac589870347af447893a568f28c49cfa4da0d621e450a144794283618a2d7c24c975c98e47d2463a0e5ead6783fd2e1862dda49fc850f5387f99e5596c6192d55c8461c3dae3144fd868d13f61ab58f2b26235e4a192ff30e5e31cf79d8d72f4c92ae8635c6b9fd210d7a3b1e57031ae19e9717e679934735d721474755c4cf6bb))
(br 86
(br 151
(k 8 12 0x173034983dd037da4d6a297031374091f0b51b3c9497229a7b9ec7fc541f6935cb3d52c31ee2e5624a44fac47f91ec51724f91ef723e49a0642a9d4a3141af294998abd18a4ad26c917219cada4dfeb14b8c523eb10f729e3e6b91ec304091f634d8d72daf62ad31267f8f925c479ae7b172a9897a2a4dee1bc24d1ef925c488916b9ecff5e86f23c1754e34dae7b9ed8616a812d20de665a5457b875244d75aa3c489361e4b52065b4792e0ba6b9ee8d2d446a5d26b967aec819a6216a31033db4c1ae7b7baed6240cd3648b1c2c47c8aa86269b08f25aa49ee9b2d92e2847d41aed9e08f81a3f4d1774922a679772d29a1934d8f8cf50aa586c7)
(k 9 13 0x18eab0ff24d5e638c77bb0c6397623e629765d1034cd8a40e52733dd862ecc92662ee7a7bb0c63ac69a7b053a168f29685b14c910362a855e050aace70b11f93b0c42d864d9570363894a7aa72c4f70ff2acdac51333dd1e11e63a6cab8fd35a6a50315570b6388589ea532b2aea5c2d1eaf216c7618498df0b11eaf90b37b0c93a3e85aad76f91378589588f51c0c1ce527fb0d521470342c3148f81aad6a15713064a6cc35491f39c2c99c0d8e24c63a6c4a607550999cd1a0e6671dd261dd224dc7c51e5631e664cc8328e4ea127e4f54d9385b9588318e1ce4f4d0b19396e664ce168f0fe9094627b034b5494888f256ff428ab28c81a168f5ab5d76cf11525d5613f25d9293578ab518a506d7dc9c285f7151f6328653daa429d0b24cff324e624cff8a8a5a2a8f3fc4394e733dcf60ba7ba44959f64cd0b478e66911542cf77d9944288f22cc2c9073629eea152abd8645c245f221f53584f70b1ae24e935c828d726f1726ba4deeb110f5654e6b9ee06f85a3c37ae5f2c31ae0733ca9c2467e87b5cf649c1bdae539158b9ccb57c92745c3a8d2b54baad7743))
(k 9 15 0x7cabc5299e0a6cce6e37a9526c716a23aa563855b14c712755ad59f0310aa5a064fcf907c9e44994a6d628793254f3d0a524cdb29958aba96f92eea585885a9c46ac49587385a958ec3192a693f8ea5a1332eb258a2c4c3468c50ab9498a915e85aaac46b0c998a751cf742c53ccc7a24c559ff0330d3393af5121277a89ec9d932b17ab789f13e8d2f45ea44b5a5c2c499864fccdf2085939ee6b98e5aa4c9e9eac325ea5c2c13d939ae7f31d1a5e91d42cd75ac0c5a9471ea284a97fc9cc7469275eccd9ebb0ab4a952448c911a5a98aab18a2ac99a7d12bd9885d85aa7cab9dc9c5e8a72ee7a2f65213ebd7bcac5e9864fccdf227621c95b1e529309ecad862d556a70ce4f9f22f50e4752d2f592c53dd4ad3022d8a91698b931e16217152e44989f5883ee4e898fb43be57ad331c1168381b3e8e15b8fb4c2e4c76199f0303e5272712749a5da661bee3a1a61eea124df6b118e2149369b0dae30c4a50a40af423d9e0c32d46f47c543e91ecf1221bd36975e92446844a3cc7618215021951e20489a0d8e8d679451ef2911e9497440d857aa10b933cba1ae8123cc74688f5ebe576085b5937374a48ea1ec713e49cc76187a97b2731d9ebb296296c3478c36391f55b4c6797635cbb94867d1c5898a67b5ca3aed5616262aac55b3c20d9ebb63c4c5d95629cc50b163a7f1d35c63912bb618c713363b151d16ad71ee6395f16b536baed9f030bd9b9375588ea1f292acaa9127c90f4754b37618ab2242c4bda3be576266a5a9c419222d4cf573dc7bcdd9e186589f22ed9e8d19ec518a2af378e92931522a563c2e4aa3))))))
(br 138
(br 101
(br 90
(k 8 12 0x878ba16bd0f9a2a3ab733c588893e56e176b70f743e16a59884650197962a59385894a5ba2433c6d1754aa91a6f98ea3c07d43abd1d588f94c51d5bb1c81911294175527cc765a08923e230f49c3f91f1d69887c5d4340443cd27c9f444c9c7cc755eab0fa8e92d1011fe0ed30d23aabd563dc294937bcad012ec3e52e14349cd2f749ab445c759eb90bb8184996ebbb192310e4756f0345844adc80a3aab232b15791d0874d926bd15a80a3aab25e2ac879e89b21d7a20271444fa8eac5a6ff)
(k 9 14 0xceff2ac47572cf30c5c88b61adc33e5a20d164752e23ab730c47e3aff1164bb3ccea508b9b96e25d9ead28e51d0e28f45474a555888cdd861574714a2c47f4195b377f82968a47c958ea24368838eac56eaf08f528a1c3c5266e26e7da4c7f39ab58608ba5e855ec0421d62618973ed26ad5c8a5129878a7ca55ac3034a4c37b0cb756ae55221c85a942570350e8ab714a0c3290f2284d345569374a5011199b8612a652ad32b0d5ef708f5e88f2a63a0ada2add5e20e1a54d99a3a26c37a4c3ca5d5acf5c8b745d2712f5bc0dfebb14a0938baf4e611d4d893a4d4abd4791d0932563c90a873e897a4d5ab124610a56a5ca38b87f10b01438493e51715b2f0a31fe8e979847949af5722bd1d0da25687c1d728eaf487a3aa511d49d2ead5588e9414c51936ac445c90c9d3ead15a51d1d5481f53e8eaa64210eb136a944f97641c5253e79a2887369073faf5fed31a6578bb7f85dbfcda116b92be3a23ad30eaaf5589b3fca28998eabc8eae56e1febb0a98e9727507f69aac28c91a2c51b4d7234dfeb15683fd274ce026b1327c90a3dc924a4b923af93086d474859f552750f943916262a7a1e80a14a4a034d3e88f0dea6a2e3a21c69a2d5ab106d0df1d1a75311669cbe564b51d85a4d4ac7))
(br 136
(br 105
(k 8 13 0x12f16a639063d8629ed5a3153f4b0ad16a9f8fbec294d7639fe2e427d0a4c85b484f6ff3e897a2e91a4e1ecf2b90935cb5c25e424993eff56ac463823ea64fa9b2713eff12b44b5d8a21e4f9aea313e8f5a90749c478b191b5c25e0e47a06ff56aac23c879aea3449322acff548a6b5c9f13e18e5ca15ae5f2564adae8b08b26cabb1c3d4a20f5523d1f3fc95b5cb1927a9c3c6392b93897cadae8b56b0c2468f558296a68f112ab4a64e0a343a044f8f28f1123caae6215a24cad42ca4428928923e93a462ac8f619e68a1264cac426d0a4c91ec326219c8f8fa4e9f1762ec1e5769fa5cbdfe2567f28c6b924618f70f12b3f946879e572bd)
(k 9 14 0x1532d25a398cf45956a50d25594245ab4679635b9535e97227c4caac33c9f3e8b156ae64e0b94bb3cb70f625c8f58aac31d2925cab368f2936b92931c9498e8321e43d7279132174996297a1ae7956aad86bb0b16b8af12d3db5d8e22ca2946549cc54ae4419ae23c8b1ed4a1326d083284d261142a956b1d872308f8b96e2dd5e25cb1c5d7215e2acb923ec7176186188f559731719e559873f6b93558c19d3db1c7d3f7f82a59e28d6ea51235babc48c4c68e80a8d6e2d59e5dae4514bb2a448e8a9ba8ce628d72c319e618b517294986a391b5dee16ea354c678cfa29af230da1465bd3e5a33c7f25b0110a3fb5d4a152a156b0d8efb14950e522dcab3ee460ab878ab579767d2f4a495ead17a5588b1ecad67d3d72176bd28eab1122a4f620d6231cb54d97222cb926cbb97adc588d254972cf9885d98eb10a315e639ed63231123c8499e5724c56a4a576b72522d572cf6b88308b5b96a5798ead35c0b6bd1625bcf65ebb7f89bb5c0fe539e55aaf08f368d74a8579ee96a850a1fc969b48556b1c4dcb931cce314a7879553ec67926a156aa4ab8ff1fe792ae7e97aed8703))
(br 131
(k 9 15 0x2ac4b428e3aaf55b1c28d721562ad5b1315e898cf284af5191349c758f0b26e2b57222c26516a10a9a6932af0a949cb422d262bd5625647616731328b50a948588b878a4d352d95a1422d2b42d0a578ab149465628b08f22e3b0b50ab58ec31865c823cf2b98e8793e88cd35420a9638ab2de531315663a52c329a4cae65a216ab30ca68bab72525c9fe1b55699578af0698991357aac7f929508aba84af55b0d8a2ac18f135b9fea10b9898ff2e8ff11eb9a6a4d6a2e424d8f13106c3226ff15e18e8361867c4dfe30cb15cd3431e265c863c4d6e31cb94a5872d4284fe530b19f2728aaf08f24d9e2169355ae4639565c8abca61713039ca48f116c75093516e49d1442942c741956c3048a4d2e1332111657ca6aa19e83a494989bfd5a16eaf44d0b15e51586476168f22622661a8e16ab19e12f294c44b9063c99f4999bfd7abb1262967b578b93fc2ecfa2e55a2e6569312b2e62e1ecbb7fabd621315ca3a93a4c49e0249d7696894d1e2651d532a6a3c7656af55855b14ad2944ae9a5683591ea52b4bb96a145d91d15a8f262b910a23d5b4514a5494d42b1e56931561497fccd765ac2b6935395abd860f6a522eaf0af35a1c4386b2ed868f14923d31498ad30c933dae45786324d76ff10f10f3ea1d461e4874795a25223e932b38aad7ad3)
(br 151
(k 9 15 0x2942b6525cb3c3fd325052956b0c5c9fe48445ca63a0833ea2d4a514ff2e45c9ff210a745ca55ab719e09b98a3c4d91d45bfd6eb504dc0c42d46b95b9ae1af292a451ae586f7096942cf5696e23a8b518498a324e8e56c4cd78589589b8ea94ad4b498bde06404d71171d23a96901246325c87b24c6b20d52b70a941a648e96e0ce45a6542a52064b506162679ef2919f1913633d0e41aa542ad61b1c5891d44cd72d59e11ea1252c56189b30c3dd36815e8b90c781bfc479fe25a836388f3fd8ac3136488c34788199ca711244d3e977faf5322071d35c5a4da48b0c4891e1368f5a8c34297b450fa8e9139691d44cd75eca416b1d4d84b8de7d0de918988361b1c5ea3e17b019e8a6a5e265a53d81bfd6e4a423cc77ca4294a6d270abc2e5233c37add8f130937c98e42d132269194b5c42d1e4b46f15294a32a163b0c7b8f223c9b25c4ba4d9e61ae49ea3e466264a52181bfd5abb08ec7d6217294c74948a521572d761821d1f7f9721b48f9271d63ac45c9fe4791d63b0c3fd86c51721fca723d8623e47d314995290c758ea54c90324c5c9ae316064663eb10a735d72638c70935cc7e428c89394b0d5a46456947290d72ed5aff08526c97568790bead51ae41ae6bada9623a6b925369586bab4b55da3d7ad3)
(k 9 17 0xb92bc2ad2167ad428afb5c8a36b8f942cfb2523cabca91f2a4857bed0b9499422e9254ae586f711d5162e44cd78583792e7b8f2b911742cf71e572d758927253131f24849194b5c2166f4792e4746948458d6af949ae59e25c25ec629e26505214a4f993a444c8694756a3cae41e69208f3c9a4b910ba4a46c224652d75592724e5ca52d7252f7226858678b84717267938b94a5ae0deb9515ee9314e6b9457bcd586bb0449f2bd2bd560813fcdab142c5191f24d0b48c747fa3a4888ea4cb13c879245722e4ff35c48c751341172a28b98ec84122931ae4890a5ea24f65884ba444ba2c49cac24526ab15f49bee3a85ca41d4b13e8ff2e87b2c50b52858ca43e894a45567f95e5d264679121bcab2ea963a15e899fe7b1262ec750b56aa44c4fa1af3185855c8447957498e87fa2d0b2620c6892a63aaba0ad60640c5891294abc858ad24df617b0b51ae4948ad5cb0dee2452d4c430d0b3c96a525231d085cc6262430b5044c616a0a24f96b8a93e49915e26523618eaaca49f28984295a7915aa94855e61d14569862b4bd40dae1ae0ca2ec855f038e88e9f626091abc4cabb5c28eaf1d85ca576474891e41ff693691d51d24559ff212423e94a15a93a2c642668fc7521448d71163ed5e4d9571da48b144cff0fad78cad4464579872b15e61ab68a30c7b7f8a0aae3aa907ccacc3a2896a8c56c2c54b0d72f708cc2d13475562269b1523cb0c428ab2b4f22b552afa293f29223f1d4c93d5251f549690b53ecf4fb44ccdfebb0af569f230caf548f91234ae9ec33fc2a6920bb24e7e579172b8c9f3133e9232a481bfc4b61658c4c404c24c952c35290344cfb52415f337da26f910624e7e19e7d9695ea98e8932bca920230d5a855cb1e9ab7)))))
(br 144
(br 99
(br 86
(k 9 15 0xc335d2d1f68fd14234c247e0262aa44ccf7619922e4d758a14808799d4c5398d730d7630cf331479aed222349b16e91308d32dcf311f5d9eec354835d46b11f6c93cc8fa667bb0d0b3f16e4bd4d6188542c5b986f73a81d50161cbcf310a214f6d753857922b7628538fa5c8f47bd146587d6187ba8dae14e7b5ca15632325e918fb2ecd37f897b4d925585cac481b144cd037faed6e4a4d71fe5caecb110a969967dc05e6971562ed6e57865c8d0b3241f562f3196b75c81f5628b116d30c569aaccb1064bd3f79841a8666bb7f89990ab1085ad916f729c538af284c25490b0b08e8789591d0f3c9564190b4cc459072b50aed870703ede729404fe30c81a3eab5398a1fc61a9c14f2361946658fb0f3648932332d16b113639a065188b42c9b3ed86f742a94559760ab2ec28cbb79ca54281a443ca5a9b8e84cd767da061ede6791767d8bb79cfdfe26c7d9363cd2ebb5c879095a34918190a591563cc7c1e5064b5e6fb10654883a5a690d329488a942a8586cf)
(br 70
(k 9 14 0x34c5892b14f1d2ecf6c3216152cf50a8c558d32edfe3dd0b1ed8647c5dccc2ed865299f0306b26e630b51c947a9235c8498f72b528a31ea2a5fe7b5590f4ac95a952361c446787fa4c1fe8367ccd763fcab698a12ac34d266794e4182ea15773303394f3313242ca552264852665d106af99d772b61891c74b1a565d8998eb0e170725623b0b55883a46ff3d420e8549ae419d0a54a9562cb09b8189b3992341d8640c9720f2911d83c2d264ac95a4c206a5958c38792521522611267d898a6e06619d5ee2848ec2cfb2564a5070367841bec41c0c10e461ee06498a941b2c87841a1441aa65640ca98eb0d62133032d479628839742a676f51264893b4cce6ff19e9b1335493383b0d76b70b906b32d52a55884b1ec699163da946994a3db0c5b97e152ff3d8b74baec1fe7b548a940ca1216462e454a95963d4a6a956ab199852a8450a9c0baa183aec83853a95230b235c1d162ee7e96a140bb6d9f893968a50ba930d6a769aa65213f83c742e43aa64e665cc4658244855f8de9306942a2e765854d8ea96162d4589e45096a3cc641754242ca43c8715a90a294a73385a90a694a526b914e51d3f358238ee3599c35a14ea1dc5c9fe6b5b8ff4c64a21c49bfcc350aa59ef3)
(k 9 16 0x1af0b16a6919e1e65bc050a33d6ab90ea23e65bfe020f6d36296a0f6858c9619d50142a941e7296199e30cb710755907618f530d6f0110b648549ed867f0c95c96e30d522bc95b0e0e9304cb5d565b86493426602791a454a0e5d61aec2ecf37a9721530717680a8c54bcd86cf4a8bb42cf30d779996ab1eab7172cf5a8d73cc3ede635d071f66bbcd223247abcd0b2907b798cb978f38582eaa5870152854a94b762cb419f2342e0e5153b799235b99628cf3202b7146173231cde65b996a9a68f32dd071e6285035bb3c3da0e67aa4ba42cbb0e65dc04989f6a94c865d3432d269919e3ccfe42ccb34d265d1265396e518a134d23037974739fa470b838256734ee53610ee53a6450975e69152852a6469a1691c1c578a326522b762842d0152852542936797458b2ca6854c04bb3144992a28522cf2eadd6b1d1761a65d9ed621ed86252809ee931a661aa54a24652b0d4630c64952429ec4b4852d5769720628586a508ead5763dc85ad4ea1847b25c42a96022d4a55884c97c8ea5cb562d356e42d010d64989726576b70859ac9380a94918878ce85529231ec54a969ab16589fa943d894a14b552c2c2d52e53428586349928525a9998aec3d55291854bd4b54b8cb4b449ad49f91619c8ba6a5a8552c04196853d8a6ad48591849916b527e325168552ac5e62ac1cd421cdeab7023cfdfe930b77fccc7f87f8e6bb5b9561cd273fd262de66cb1564cdfed31ee2ad8a086cb2ad63231627b8bb959013248312658cac96aee66c308b428a6ccd624fc429ea5aa5b335d92d14d4b50aa523ab525af580bcc558de4b442d2428d0a96d2c3cd7261d366216e1ccdf3f8ec2e0e7d)))
(br 105
(br 85
(k 8 13 0x46a0255e3e6d294369ae7b23ea39fe3d94aad23ea30f61728d0daad5885da568d1fe619aead9487b56d2962846a5c5291a6d14a1b52ead28c7f8979d9ee3f1107d448872bc3f90f3136a520ad9da5e3e2568fa2f4d11235c8c56a5e02cb1123d87f9ae6d588919ac56b5c5392e6bcae521eb4725c7a8b56bc8c4767e7a997278086b9eca6a246b94ea50993e91a35cff2455a9704c54db1ab6c33b846986a553531538a53d4506b6ff4b89fb0cb12d5ae6d8fbcc5483bae4f53fc4aabd76176ad11a12295aed5a5925a52858aa495aed1a6b94836abc3d43f92ecb4b51a5923a9687aaecc34696a6b096d6d479185aa4ecb2bcf51eb2da5857d1e567d808a3c8c534ad7fd2d8b07)
(k 9 14 0x1071ee80b2c2d4a514ec38f8a7192a92d461ab602f30cb41e3a35caf568af35c8394656996a55885d992911525dbd4d709da351d5f962a5798cb13b48cf6ad14a56856cae0ec3083b0c8d5488d474c35291d324a535c53b0d5af339ca410e4bd1d49ad59612e6f1ec9356849c1c49b2c918f64bab56223a6ba54a52643dab45688d2b553110f720256ccd1695977076184c92658c74a5132529f44494e25c5392e93588a748894c45528d0f683a3e6b8b14b82467645a5ca553ab453846c7d4ab579ae4176b14692947d4a13ba6aa58a18623562235766d08d9498a2963f1117e5c8a96288eaa48e9ae6d588d70fa48a5c6d5dcbd3218a61aa4af296b111d58a2c628c557846a5d6223ab111a3ec042bc93a6b15527b0b1999332966d4caee0e13380aa44b835a3552bf09780926b913e80ad440d1f24cda11649a466d528bf0b947cf649a5d1a10e9b27c935aac44485352a9f112a91b4b53387f8384fa544ca352ebb7982a53f1f16b0108d2553ebb246528a58e852a0f11264fa06749c9c9498503126a92ed1ab16581ed364f92ec915e8fb0c35cb93d9964fd0725e0220ec332e529313649d034589b27cf247d2eb1097a4d2e13e4b926a9186911263252e6d3db1411d2e19649c1cd717234a5d624fd0761aed5aff))
(br 123
(k 8 13 0x2dc7d95a83851646fb083a1c0d6eaf0f55ba8c097add0649cec5bbd5520fa56add5ecb0f5588a1a0ef55b8d767aec7d8af152a533d973710b57976216af658cb196a92b485aed9e42ca519681bd49d8a5658ad5dd156e0f72342c50a22fb20256b2c15b437d8a5404c90c2ad65abc83a227d9963ec4695acb94aa450e16bb619cc528af28cbb428cf5a8cf30c192cb678a913283a8d861756e950bb27685b2d92b5080b0c5186f61adc97a1661b2d5228c3265e85b2d6aa5968af28c58aec2954642cbb83b0c49880bed0b5190f4048090aa961adc5f9922a4de4b810a9397a5d6a186a92d54acb3e86190342cfb49adc808b712b50e02cf54b2c292a6a86cf658a1b3cc383aed1a12e49b2c6b84ba4d76b109332d52b710b152cb2ee0ec314f35df6286fb6193624c2875949a3449ad5962562346f1d686935db3d5ab9)
(k 9 16 0x16ecb3cc79ae483a220ea448895295eb7859e62bd0b07f46c045195eb165aac4ed435b9862dcc9798579aeb720ec305bcfe3a61bce521ea42dae57d0cc3286938a76188b099a3cb5eaf3558589574320ec315a41c97469314585691a7725e7ef35caec265fe5592d4a5e62e616534b910b559ff2544491ab42e453bfd1f42e62528ff0ab3ba9447d567fd3512f3618559868914a51dfe216a39dd56b16591d2ac45ae498855bfe9a5351d2e52985a2442e623fe9a930e6535fe234ad5ca9c4c47d475feb15b879b0d1d1f6ad1860ada19ce3b2904ba959615751e3aa55baac4ad6e30d1d0f64ad168d7995a2dc4ad1a4ad478ea2d96ff2228e9430b78eb2cbabcd1a1e44b98649cb55ab96782263e62a16b71f665a3acf0b17997e3cc4ade68b6789326c4cd2b67a2d6e2c45b916cf65bfc6b8a565845bcc2352ecb67ae4a68b18f887858a6a831f08952c2d6e28c9392ecb1ea7f9438eadd9eab5a8f32dc56a4e17dea2b5aecf0a9264fa458c930cb7448f328ecb2de621129944458e3ef32668fadd2e0ce4bbcc29b2751cd2cb25699adc3cab59eff05f25d3225d5a51d43798915b8112c3a6c7c7fd1cf21e6971eab72ba3cdeb4796aac95a8632446bccff998991fecb23a2249746bce6208d4bbcc2a51a4bb2c499434bab59eb95d87b2acff28699adc2de164ac56d0e524a547315fe0b726e2de56c394c44a3a3e8590b55d0eeea521630c4ad473eac45596e4b4f6c588c8c0b16590b0f68eb156f47558a3aec5b9971f16ec57fd355f03))))
(br 150
(br 105
(k 9 16 0x52b0c4795e4faf435e5eb9172a48bd2e66220e61ab4c93ce5293032622839f63258ec35287c992196c994a94d75e83ed87292526b986c95690725e4ecd788a0ebd12f4b9071f2cb49b24648a36b91141d5ac35cbdc5795a049a3e76af13ed75e923247112470712365a0ec95cc043e53e35caf5e844a3c83ca58623c4091eaf648c35caec7c86588783a4af752857a04126af10ea544a3d7a1eea52025da6c408ad1f2cb5c880a158e474f91964d9772f47a4c3147c94a612ed1e9f648cb3cc79a243e526448cb247071f2449aef33987cb2c225aef323b0730c04222a31236bbcd07348d70696bbcd122b4474c28f64b1417307568d747aed56b51013dcc59189da4e893147caed3e404c52ed863158e11e8911ebb1f301558b90d77b97623a8f31d8b491ae5dbe408f5e986c552849c754656ca65e08b1ec5a9ae4661bdc91923618a5a92a394935c8d57011922bd8651d56bb1866391348c39b0cbb94b160e1922f4b505f6b92eab44c7c30d5a5a92323a7ac1c5a4f935c9c5a8d6d747d57010ad6193e529326481c586a5186ad948a4a52a563b141dd313e64e264569931f4b8ad2ae0ebb79a4441e520d6f713b3d93ec51314faec44525a9a5e446769347888a0e2772997a4d8e224bb4045d98a6483da3ac552ca44052608f24e3a4953b3da958ac7798bb20f010c58887721de62eca7b160f2908924cbb83ae441e02495114a50149b1d8632cf320e3ce3e932221760e8f879c7c79c1d262472544463a4ef314795a9630cb591c1cd7010af47a22263277987d0ba7723e0ebb0da14a8f226a32267b0f6c7888a5c8c57a3b478384754b2727c47d867731c8779b1556a9)
(br 123
(k 9 13 0xc733c5a98eb71073e43260ef557883b258e6ba4c10ab95b90f7aa8c6b85798f11648a34459e4ac889ec88cec31d373121631e5631d92f50c997a22b95bc0c16b116b8d71af1167854a52a5044a47111134da2abc52a22c7123578a6a5f2344516122a949830a7ca7c0546b95bbec146b55c90720eaf09342d1ed75e8126f585c1d1164840e22b920ef549c56a22d7679032068f206c7122948a6a2483a9a79324f9a2abc858428fb0b39850e530b21703478a1244a963bd56ebb099a06b5176c75b90b10b4a899be68ab757821e81a0512b52a4404815ab3c2155e2530b0f68f54897a168f5ab25ea21729324a2be47ca8cc724e819014788098428cc28131df22232f64ad464a6e4040df3b85b250f9498ea952842952b716e679761e4a947e0209749ad5932f087aa56e4cd9e8d0a38ba1e22ec924ccf5abe4648856396a549762a4cf325ea2ed0f326630b5cb2c818c24290141d5e2b44fc4485c3d01548a3146ad1eabb14a2ec52cbd5a42cbb5b90b2ee0e9123e405f643e6e2b6162edeaa994887c2cfb07956b2c4a4f9568cb8790b32d9241c5e9071ed5b453cabc88a16bb21e43e62808fb888cb2467dc44566170794aa4e60d288a54bd20ead20e910de32e1e6ba1425546428791bd5abb20e469762dccb41d11808cb41d1187865a867db3d5aa95c87340cbb091c4662a90b75d9116b883cc5115c9f21235bcc511649234bd071f6a5a47113c8b73e5224d09bbee2248c649770b83ca433d5a48cfb3997654c058ec3)
(br 129
(br 103
(k 8 13 0x2a46ba8c324a9928b51ae7932431e3aa9a6adc20d1d3248eae56a474c32e552cb123548a5314a963bcc30cd72e55a4747aa26810b0a263a42dae8f0a56591d5baac23a972b596b95a85bbcc8f29a92aac5b95ab954856cbcf316e5690b79b158f490d7519435b94342d5a16ef530c48c9c5bc4d0a44c44d6e56a44f3639272931d15b130cb64a3a44d0a0e71d1465dc4d2756d0ca1bcd532915a28d6a548bb3cc5da8eee152b935cf618ea50b5648b52a576b99789498aa931d8711)
(k 9 14 0x295e62ad92cb14626ccb3987355adc3cd861ec39b2c79a4aa6aad6ea90b92acc365848b0d2929b415babc6388eaa53f5b8c32bc3ee3ab531e922dcf39883da3ab7444c70ad2dcc797861ab452b262231de6a994a4c2a58631cf630c61992cb0c965ad4658a92ade6c7988f330cd70c39792979b1d4a149565295496ab70b73dd345a9ae63a943cc912acb95b8b75a91d494a3bcd8f31498cb26e5ca523c852d25295a45591f2548adc295e621e33a959632c9bbcd86535254dc24686b9149565e7295baa479887659ae4954929b3129a49663375bad5130b0c3569251868588fd863a794a56e88879aac798f34466e28c3bbcd56c35486ba221af0b988934791d234c955add6a1ec558b4ab2a4c2c1ce165f90b55aa54af3129265224bd4d44c48cc4f2b763b1479894a5eb789a222ac619932f49430d1e25cc35587a93d5854348c9c7aa5e52f3092a245a98a42cf544d251e244af5591d1867abcc579af4394adc6b8f67996e618f32dd022bcc3558c95cc467e2dc474f55b88961a3c6489b3d56e618b762b1c2b4f32de3e4468eaba6865b2431d2251e22ab15663a22c3061c9d474794349d475594763bcc225364448fd851e152f52c292a4556186852d4489322555365132c563ade62bb))
(k 8 16 0x37956f965c2c47d560e6ab798a1adc918f9a1aac2bc735b9e71f658928379c52555adc1cd6e0e77549556cb08755bce1689079d24c924a88b5d56c5098c2d234450755842d2254a64a51493c843a9552ab79b1c8585598624e6baacc37cab456932524f94ecada2ade8618ec3061ccd8f31928a3bd42d49964ae44a626ab15e7a8c72772989adc57e56a1a66c383856ea72b30e2209f2de622f513692a5491867abe47cb25110f25b986ad04cbd4c31f35d1863e52365a185693248c4c4cbd6b6ab107548992144ba16ad48ca4549254c5225243249930d0a48cc49a524adc4e521229962b1de6bb))))
(br 90
(br 123
(k 9 14 0x859766ba8c6b976ad1625354acb15a5188ca2d6e1061ad5eb77d90724ea32b5a62b5762027c9f4445128ccf44994633cbd3252ef50f98b87cccd2b5babd974512b4ed03928f58b827cc2d340e46122cf22427da665b24f9938f535c29622d31aebb127529317ab2ea61a665a9424ad3192324a9c652667b2d4b270bd33ca59289f33e22d725e10f52b2cb7a0a4a13ed313f2388bd6ba13723247114648cb3c3e91a5794a67bec2228719293528529f2931d53ed3093206b74d907445eabb07d5b888d34448895b99331222cf7a87cadd5e43caf46488962c90853262ef952b2e8a8f1a624d961a649c445dc1c24d4acb588d324d072b5923d59e49481a56f54c44ad0b40deb5d256466661272b5d9f6466061f2444ea9b91d156ec70bb4f8fb2ecd341c69ab44792e858a5206974383e63e93a227d28aad49b2d9212f81c44445f69320e0ad97c0e22bb056abb2f889034ce3293b2d9eb9)
(br 129
(k 9 14 0xb919ecb11e558cf5cbcc4696233d0b558d7294cf63c944990b559462ad962acb90c752c2de6192ab31d6e3cc559728b1733f67c742959616285a3f3f7987910b8e8af4fe3e895bd042ecb142ccf4793715ec719eff5b852ac4cf65858a947f91a8e88eaac99b1cff58c8c4f5fecf79c642acffa688948c24d8e7fa95622acb90d75dbfc6b8d753c8e7a1163fe7f651ae7fcf46b9feb11732f67c4479846a2c39a6d6e08f69bcc9892f4767eb79e88ca232316f3111d525314656e24749465e73327e11345adc3e99254b2e62888b7152cb19631d52a58cd1d624451915a2acff88927798a0c4c7fc44a4c741f4da2fc656f3f0c97f91e2ad466591128f1305fa3c656f315d855ab415e87918a9464c97f93148d4d55b2c988978bb3269b3148cf29f94129a930c6b157adc558734d93f5d9231e596224a514aa769bce3e47d130b74fce21573f56c7427f1348d6e2c72365cc49f8a6a2d960fa2c51e8b79c649392349d6215ab997c459f4506b9fe8988a32324b7222bd9882acb795a474d4c58a1135b997311e618ea5a6c64a2a6235c65aacc7262ff368c73fc63d354b11588ab3cc2352f4591335cff4be7eb712f5bb141ff253cd562acff263195baec4656e798d74651e32cf35586b97665cc4658a579c65feb19e82e576a32b491992cb3cc98844a2cbb89a322c4c5639feb799879a4af5146d725e92c4c25f135b8b95859692cc49587fa2d9623c45b5e4a11a8b798cb3cd2558c64519164ac45c9d3158a5e08ba1a5692a62ffb2c459e19679c646b850e92f54c4af558369e4af63c961769)
(k 9 14 0xbb404a0b14559fe808ab1128f5daf44ae228c92b496674d196798529e665aacb9b08f31625d86d49b2dff3d0a58c89f2adf23e4b92ad460ab479b463ac41763aa3d564ed264fc7c3fcab44a470188852a4c29526ff23e2c32380aad963fc88a3eab31c2e67a8cc8c4f94e58a942f4858c85e9ea8f92be5e75d064a959613ea5798c932ca0bcd1241c7abcc4f9e71f4f54e09f3e9ea8f2b4cb41c3e6328fa7af35d8f92628fc450727a4990e6395624dfecb14a43863c64f93ebcd622acc910ef322279a241263af9038c75570780d142927cc75561af2316e51d0b48d57499282be16589f263adc698792be862032392aad962e450dea2358f2547447d2f411722ee4e9a85d8ebe5e627cb711f49d960cb8fceda6ab24e2e63ef30ab2e49f8084fae447aad4e31c525eaab58c8e222dc83a22ab16255858c8c23c53c8d571f88b4c7ca7a41cf53e491a674924f11588399a6ab8fbcc25de62bd6e2b683aac95a66b73e60241c15e6347c5c22d4a4d8851f26157adc478a4a3d4a4dbcc518fe4d9a6223233e55eab58b2c698445eb074f883ab51155899c74f507d83c4d6e3e49ec742de7f1f79aee8b0f)))
(br 84
(k 9 15 0x49c64498a542ca452847946ab3fe032513e24dfe4a50155b2c25e3e25e020c758a963225d2312665a3ea594bcc3e89720d1a23e80bfcc33d432d62a536c444760e246850b18c92b4ee3f4d0978f92652c75e62ac9f24cb10b1a6a345353d4752631d62a565858a945da027d2528f97680a3622186a720ebb1924b92b83a4d5b4508fa171d505296590b0c752b142acb931cea31d6262d04314bb9f87b23e6d295a729798a516262b1c7ac04579a64685398a8fb1e263ce3a156af18ed352ca64a2c4a711f449622354ed327e648639566d7aaee221e683b4c16ebb658c32ee0e31c892c4bb0bb9f85da35a72979a1453a3e186a746830e3e890c346ac446a9da62dcab30c1ec8f2adea7d1e649dea34d868d5dc4420ec3186d3539072dd76ada2c3c6797614a67ca63a4a49892958cf494a34294e31d10a48d1a22691a167a8ecbd6e2945baec30d0a4f51d5293191ac4247639e91a163529c63acf6585899e8523229ccf91a34294e31d79831d6f131e65b8b732d4b1f069d1d62678b7898851762ed6e29596670da2ecb165b4e3f3111a14a57adc57b2d62176294af23656b7162cb8f88e962b714acb67c669a4fc98d1c262cb2de8e5d84bbccc92db470c945ca59e7d065a96322dccb9897610e8b0a743b4e528d14e32d0f589315d99f3d88847e7ec307347e7eb71296988cc7d3f48d8648c30cb93da464ece73f5ba9c4fd6ebb0b921cc31cccb94ac64f519444f24642e52661cac5caec88bee7ecf56c0c67848e0325618a532487b0ccf6585f99e5b92765a9443d4a46937324fa2ed0b2467dc44cb39b0e5210f65a9467c9c6596e92a22f5478878b732e5232622a5222234a592b0c2964af56391121ecb13365b3c48cfb619331870f65add72f7)
(k 8 12 0x2b4a72ec5697b0711f24d5623e49aad723248f9c4855384fa15762c242aed7a20ebb27e83a4d5af30c3539e62ad010ab5e91f2b48553bcda60f58394979af48384fb4de685202798b783ab5770f19e4a48926244caf94864b3c898eaed6e16e56912bb252d39784fd0a034c769294cfd5abb071214ad539194c57625c4baaca70a761992a514e49ab63ed379c0c5d8bb5e8fb30c4c62e8faec7da0645d772f5b8c32ec23d76bd8389320ebb176b7176cf20294929a18bb83b0d5af7))))))))))
(br 122
(br 121
(br 105
(br 128
(k 8 16 0x88a34a5be409d7caac99156a388d746096a4d54152d46bd4f51d11f5eb347c9921f2ab919293363e2d44c92354afe3b2d0bd489415a85598e6b11a4c97a8f928a6aac6096b593363e8ec0c1729d304b5aa8b56b911222a6a3455be427e228e9933d3c86497a7b0c95aa345ea7d1d25a2d4fa17a5ad651ef94a83d91a3053f1124abd16a96c749b8be4da4ef9518969825e8973053e11ab57cd544c93b4b439cdd3ec55f8bb3045ace4aca4a53447aaaf99caf59b1b24e26b2708f35e9b1b5e86b98f1b236970a68b5a5a3e4b076482a4c34ab248d9124ba0e8d94c242acfa27cc34e8c327e83aec4cae51a30c30d3a9917e5d9861fc975586d2e4bb2acc33584caecc38fa36521565497275071aaa343e8bb13f4e9ec1253a970b92fcea2e4bb459b6aa6ba663b21)
(br 98
(k 8 12 0x12f4f463afe6294c6c519562b6a32fe3a4a64f0703c99b1f9881e4b59ece63a272969526b0a596afc5d896a6552cd94c0c1f2bb4e8c930d4e3e55614e8b2b6ab4385051dadaad1b518bb475412365dcc45dbe57e09f8d89927d7735176f966c3c30c43a248da4ef913d8da4eb504fc9d0ea9a285fa7b1b49d820ab87a1cada4e35e36a39cc4425ec91833526a4dcab9ebe64e25ec93e4449f252983358d88d2f49b852a349f8dcf62229cc311aab0939b67a96a965309)
(br 93
(k 8 13 0x49c9891d27e4e2f4c94851d24266ca52f1b04693a77182a713a978f84c93e46c7c52eee484c12d49fabcf6362d447d2e2649f60c864f1113d4f9924692e27c2f4c999a5cc10bd2ae962ae7a66be64f0904c636bd4767a1314aa4266c9c98ced3f9492925b5911a4c5395e8c14ccf4a0a52cd4863f0307cb351e5f84eaf48d3e46093d7ca7e4e3e5111119ec6c4e83e53b594a8aca751b66af4c928e56d479095b9eaacee133210da8e91a2653b31222c117e9ebe54f0f24a1568d2664209950c8466c9e5249c669864d4f94e9ff2525a5f99b2909d2ab29505fe61c866707)
(k 9 15 0x1332105fa66424c5239cc74988b930c5cab2a59084bc8df307043aa4bd4766213e4393d21eba66d65391393357b317cc3c4e8b91869d9092511a4ecc49cc761e49c529931b25e187079a9f217f1ba6a361217f230e66bc6c8ec0c5ca36043aad6b23156f9478609931b98c3c7c99230d1e23c938f9959ad7257d0f0b5a69f32755860a7c8d25e4fa94c98dc267aa710941e5e425074a88d4852d5292d2348e91aa912a6d325562444851aa921285335722069096f40e12a53357e11aa922283ce42a51a11b230c336a960630c8ea860f2110a1a4f930d2f368c33267a0f935ae497b0c8d936508d6bf46c254e23641e729689b95593c1e42ab10740e7229caaa5c4ba4e421268d1ad4ab9043a5c21d970790907969550d7070cb4690341cd72152afc2aa6b284359572d8392126ea3c1e06c34eca44c5298da4209d475215c86b5ea5c296428d91b35a9c16b395385c9822956b3d358c9474f22f4c12e4b54a84e97294a96422f59a9b05ecc4f25a9822a49d14e9111d53ad52a252a530642ab8183357a9f28c5e9721315eb34ae9b2422a45eb04eeab09b66a4213ec10cd1564dce6b2bd3ba741361e557233067230662504993045ca9642a78789d3044fad44f8c15584fa6cab3054f0f2b6938275825e9ec8d27e36a311a2354a234a514e9d618a55a8890f6618a92253e9d60c86231f))))
(br 102
(k 9 15 0x2c446d62a30b181b2c588a31470131451ac6063144894931547018dadc1338dac6022f529405960a31ae031b5b846df22267ca7532bb08da4e52264f94a5762828d14646be602b796a5c47c1fc9f84c2d7a2068dcc5294844b83dca5470958884ac426685cde12a310b9ba129088fa42b1a08b194c0d8621609721838329072ed3612b1638638df2910725e52995da84809122ec2ee4e4e6370108f5d85b996899bc257a46c839232030781a37250898d8bb2a5fe25d0763c844f52e19626dae31d0792d366f095880d7235bc6c8d9015bcb45d98a96c25f2b502b67346d04f94d8234e6519068985846d46f96291b42c8316a2635b47d2e9b589331ec5b83ccc4f9589353e53a9b05889f5ecc45eb041fd625b946f99bc2d8609723e1298af45a93a5c85ea74b94f8895bc2c494fe5b8929e53e27aa3854a7467469174f4a2d1cf33147ac59616f0b314216629094742e4ab163879112c72e41ed8e46c9741d3f350975ca36990f26080f28fa3a6b3112f094e84bc248b9354b88d5bcc636bd09d46e4228f214961228ec7079acc6e62b127251d1731c1331713e58d64f245d1b1b9884ea36990b993a369f9a89f2dc4493256d4f5bc6cc705d4f91a4ca765af95dc3c5ca12524b918b091014b8f25cd051a2631b09f2e44693e9d3fd77210c13fd7662d05322650904cc3d1b98a130b2128dc057a18a5dc5c265762749ba658b0f13e498a34d5324b42453e3149951cc6161acb780c6df240c19d1741d1a40a8c3e53626c938191b24d2e10b9fa4c46d1ac551adc44c5dc1d3a0db3f48c32d3a5dc1e061ecf945c3e526b7226978da6652bf)
(br 99
(br 135
(k 7 11 0x27498a8288a3496b249692d4ebe49283cb2e62117210f725aeac446a3a2342347b4a8549ed7ec95d89cc743d8479e576f903dd66122fe62a54e884c951d58ccc475464749aa23475588b2ad4a4251d58b149c89cd76622ae6a18658a744e89d2875d84a964a08f5288f88aa46195b51ce63a26aac94a565f29d0a528eb28914652b165b0b)
(k 9 14 0x26694a349d16a9c93a94c2c9cc744e6161396bc2ca6a228ec05560b124cab9bc2c2c6228ec056a21642d013db0485a02b512611a7b5489724d6ab11f2129a7cc537549314d582ab5f94503eca5015496b4d13985a035d64c6c08b5aa95624449496a5fa9450883b2d7e5aac53a2a53520f41050c1e6e08552c0d130bb32d3b075fca40ab4ecde53114685292511504156a14e99e888b516a5d80cde3b210abcec21d4b339484988d3dcec998bb94d3e361273e9334ad1b49d1ab111a28a548da8d94afc053a94539627b9999e8d928bb2c4a6c06375f648b50c57c90116a50b3c2555612a735096b0ba69b4649f2326165886d20258c6d27a69f42a455949558582ae529c9745899e85c9485c46da1566d33c2fcdb0b28a2671b49d6ab1a6a345591a18646aae5242c55b0e222d4bf2adf2484b521653d5665afd4a15d7c8a135eb252c94a2aaab6c45629d9bc2409730eb30952a3a7c88d3e48da26c95d9131928ec0c3e5425a87d1ac5aa254a176f94ec259e12f529394251b132271d628cb2aca9186bb29a46d4a6793750d3b83c0cada76187075292f93c24a69924e54d558a322cbb1525daae0e324b74b850aed9e22c2446d2a51a8eaacc352c4e522dcb52ac205565bc7455be4474f94b84a4f98dd2c8ec8556475253e57ea521214b2f8db260228c235562252a5197f370a4a14a952cbc558ab3982ae725d8b754ca51a2d45597e9d7c8bf2b2731255597ea9528cf2ac3daa4a564c248e844d34cf468ab2fd1d2ab291475589da4c875fd654a33c5f956a564c0e172d))
(br 96
(k 9 15 0x216ab27aa509d67be42752e51956bd099c5d21529f248622bf0c5a584fad67a13d5297b338b89d33d11908ab93cdc33cc50cf4b92f42d7e9d18a85aad4a33cbb1ae5da4e9d7ccb4484ea9ea5a26e91cc455ab32d19e32c7b30d3b215282dca39bce426651a9ccf91cc5095ec0c4b8ab7c89909d80a5aa52f44c94a5ea84628819e94a5ead5ae203592034d13d5ac442f52e3156a9f053512a3509394f56a5665b0b216628958090196be56e13a62a7c85a649789d999314258a4f43687f96d360226c5ba8c26e2e7f85a944045d87362cf53e85c444de229a89bcb61614a5bcb602f95fc6c1f34502f8b54dc453e2fc88aed322fd4b1b11f8591f5381e6229f26576b911b4c47d4e5038591f2d54e265765045dc44f962aae7a1862b2a55f956265130b156bb04caae82c596885cb5211862fd53311763d852c2539858ab32c2faed3e29c9c976ab28587351762fd562ecf629c87858bb27a858755dafd3e4851f61c449ea6a968bf264227352faad761465dcb586f94e8619565bc2c518ab61a9c4c51f61a741bc7b4b851cc489a7b275588fd65130f33d8daed7b0f)
(br 93
(br 135
(k 9 15 0x11d11b354451f0704f9cc9ca6a9e98d4e4f43cce5354b48f2bbe413f1f88a5c8ea5a03fc248d2764a2365b478388fa4f390a33f91e5f96f2d7c91313a3e65b1f4b8458449333d4ec844c69709099ad883a645fb245fbe686264649f33da7cb6faab16a6193e2d4549d5564f45acb5f22627d11356d572d6482ae227d5889c86f3cd0427ca5a3cab3ccd427b5f59cf239b244262e9393d96be430e124f4f22133d4787ccf490a3f5b39c451a24ab50a3d05599289ea3e227901ce63118b8acd1e4b095e898af4b111a117ada8e7937846cce6af90f99ea3e3e4b12f8538f62c51f4747cf3114ed140b59e858a34a725d3b1f888f94d45891a9ec9e1227c4593a9922225d3ab127e41e6a4f42cd6c4bc7e228d9082ea7946ce5212d4264ada36729d8eae496a224e63a222b12228e846c451d36ade7e4d454c44399362b244cf69f171113269e264c907b3caf4af89f2f499adc74e611a64a2536a71625e8732a51a8e91d36ade6232464ab227e6a4ec15d1a58a6e2256d554e63b3d26a4ec4f97c9b88c7d2e4e45766296c2c3bab245d63330adc45135667296c7df31b)
(k 8 12 0x99a36432913390c749c8851b4a1a3451d57079089fa0f2520e41d63211fe9fa0f1d5ad0451458ad64a94b245596e17e932dc49d472dd574113b26d26a389528d6f2946883aac2752e4856f1d12e4fd6e25cb751eaa2a44ba76b3294c8bf64cb410739add1a24e5b9568d7c82ae0e6796e7d5883e4e62acd32527b275e8ab33cf90b94289b4e9073eac42744bca59e41d564cc7cc6c88c841ccfe53d3351ca6aa8d5f8b50a15f92946cab589f42d54e4b88ba4e5b172975891b1cd7e8d20e899311450e73d7ccce2e1ec978dd7c1fd4e236a112a48aadf2678b9122ab838bd22f4527a94a453324eb54bd2d9212e83a74ab0a144a0e4b82fe0ea16790725d6f291070428f6bf5095e521425ad2d1e12e3ea44b555b2417e5191e8d8b85fa86525591749cac97f074ebe65b09))
(k 9 15 0x8e94acb0a6a5a6994828d4b2d858a30b64848929d0e24ca751ca51a4b49fa8e3ab714b10e51cde522173726e7f21d562431d87b0c4693aa685bc864687ac42370109d92865d665b0b5292508d276cb215881ae024e98b2d8e8a2c6c29aa52dd1b090b2d2d555294591a745b8b74690725d320e73b52cb652bf0a2c25390424d74b619620e7095fca51a4a42fe373103fb0e3f391259987346e02162469fc6d94c269a42c49ca40ab839ad7f0117ec596b2458a164b89bc2d4649444ce50118a52d1252d4a2c52f3d8d8a520e40452e6f0b5290b7ca8c52d622c66645e02970671527f1cd4a7c8aacf52f1b5f85894a11eb17c8bd324f94bccc326025356327658b729a46d275e851cf62289162404b164a22976b86bc94969339b8b148511a5a2c42e6e42d2fa5a8c58845cf54b88a269712d0c9234f947d2ec252d7208b32e7b4d9bc9d9e10792c244bac48491b4848dc267a2366b80a16a513a858a5459231129512e44b245267a90a944751e0ff375289093e464bac5362372324247602a551b5c212a58591d12ebd12ec912ea5809232950709d9094d84a1d62cb2368e88b46e46474538a344d05218f8a5146898589caf44b52ac908728d13411131d80851c758a08b468899ec951d11f7fa372113d9ba42536370958adc84891ce45391e51c257a4952124b095892d425924e49d9969ca74ff116b98eb3e061f28ea82a30accb50e26c8351c2c28e3e9ea9c518974d88f4586326c214979ea2e36b11160e6875584f6228ea244766e2ad1b9cbe546c50c58d87f14a7ca0e1614a9d12e3e4974eac536bf0f98585293a4d99c8b20e7c9fc44646475f28f58b2e1eb5))))))
(br 100
(br 120
(br 101
(k 7 10 0x5d9a64c52927a83c0636ff0f225caf43854cccb53599f2305bc3c4f636ff5d85596b0367817a5aa5e5e6b2fe031d0b741e3612d3fcc6061d51d0ff3d879297b90343c4a844ade7b1b3dd6a10687a54bf25243d32f71065fc1c4a441cb52a5f9eecf5d9232fc94bdd5f0b)
(k 9 15 0x21667c0c9983f94f1d1263fcb6062530b7bb0c0a74dc7e0689b4c5f88d618c3226a55790114f1369889a3444d1aff45c8bb3d7630c48e02d310f45c9da66ff33d1a1eccf4aaed1f2504752d4ac047f8c516aa791cf55614e9b2ac7ba4c85a157e42c99bfc4ac5c50e16f71134b9292a73d4c44493d36a9c5f91d89a5dfe1031ce62a712287bde163dc971ee898ba657644c4ac040ab6bcf6032314d9ea6218a9f9391313f3fa663694d476ae1e46b4c90b3d4b89eaadaeff69c6c4a52d13b96b1e16314b517e7f25c62a16af089cb616c7558f721687abc89812647cb54a29d1b292ae16c7618af29c8098aab202ff69892829d1a2446d3dca626ff236496962536d133352265fd366658cc3123130bf4fcce5b1711a254f744d7a2a49f1226295731d2aab2aa1b47fac99e4686d4aa665b0b5dc1c18aaf20262c3c879ee57b0e464a443e473d2031d0a9cf5fe4f63abb8d8a715e6393946d2e55c7c91a52f7156c514d94a4a1b65a0da5e91b46ca5fe0d73946c96a374d0d62663f3f8eaee261565dc7c0bb46c6e52297318fbfc26d0129ccf438cf12d4dc7d2a7bc8c4a51f8997e4c446e63294044b55625d365dc7c25d562774347d7635d16cf4ac7606133312524a6da8d2624a55e19f3908f7b92b294c576bd11f2ae9fca5764a5235785495f297b89cc8e1e4c44896a36a4c4dc8e373d12a54867aeeae24c8d31441ccf5da552233c4da3433d36286cf55a558f2d11b5a9574fe265f88dad467a2ca188343e6267aec5599ec74ac7616b7))
(br 132
(k 9 13 0x8d5bc0c5091332c50963073e82454307226b7468b71ee89a843eac50abb0b713d57c6d562bd8633c2aa1ad233d5350b1b26646c5350b339aa5230d131873396c1d7612f3d33cb126661823e7aa558abc2c51e4989886da6a3d525785acbd2ef72664b858ccd9ebb65c5c18ab78981756262a158622f33658b722e67b2d6a44cc3638a6a7a8f17a55a36c56993d47d2b17a67ccca9956244c789adc4a8b931d1a2ad7a96c1c87842cf42567a5ecce2ecb2664ecb726717468c55ec6d76f92966394a2bca5aecc77c8c767849b1c2c58e7caec4f55e5da16362528daec9497aaf25ac70c7949b48790f5d98e31cdb3117a559132c55e2f4ab5d98ef917626d8ecf5b86d08f7ba941fcb17c8f723d4a67ad426696c5cbd7c99ebb1179e84a5ef2d1573d52abd970b036ca58643c6d658b10fa55c4c5586d49c2c50cfa7ba16cb12b10a52ca4dac35790b11b588b733e7aab14d7b8b13dccf9eb2d6a30c619b42aa9385894cad0b61a358e0f68513e58ad40e661c3d2a1ed4543d0a33d6b3d0b5499562ad3e83855a26b12d59e16ca9c3cf67d117478735b8b516e61b1e0e0b543d7247c5c89add2e126399867f1870f186c73da3411e798789511e559e6967b87b89af57621c5e8bd9496d2f58b2f07b5d836ca44bd158b1318623d3e5587b25d761868d2954e16b2b26f1b49cf44398630e2623ccb1968727c529527b9dbdda711)
(br 90
(k 9 13 0x9f2ae7227c85aae5abb10e404c555b4c88a3618f1b4d8c733e063dc33d0b639ff0706f858b14f54d7f82452d7ba5e2f1b5d827e6280bfc62a02f912643c1c29a9f62a020d74fc6e7a27def1169a14918931570f3de1627620e9f39a670f222f75d829e470f0a7919f22631f0bb98cf5fe2b21ae7b2312af980c6c475233597614b96c05570710e978ab21c27c932acf235c6e7a1232953f3b7bc45a68f2224b51d80a1644c5398a31626ab11b3183ec6d6231cab3e626bb8788d88dcc61647c98c6e22bb7b91b26c404cf4aaac98bfc968ab2f6624e52d67c2c1ae8fa249199e5865b014aa2633d631d81adc7f896a4eab21e022ec558894ac2c5164628b233192355ac61e23ab10b18eb3c968cf2c63b011562dd9f0b818294a2a5e865a51f014c45788da3e630b2a6978cf2bab919e2834354e9a5e9a68f93898a6e938dc45eecb)
(br 84
(k 9 13 0x226bb2ac4063a85a4c2acc385844e731d16e61c444751712b0b39863c2d179991161cc5075dc3c46c2527b2ae5b076282970746cd72d8089ec3d0718a2ecc59cc4e3a2ec93a0e1af3d8094d4a51d4f58b1b7f91318a870c597a2655c3152e53d167b1b14e29d0f0f88b4c98931919230bba68bb4694d91adccb9483164647c874bd1394d36724a51f44c24d6e57cc72aeca4fd0720ebb94a5461a26c58e85598ebb3142dd8f0110732d5617eab62c8c2ecc30fe48aac97a76c783831d76955b8bf2559641cc591ca463891afcd74c93948cbf5b90112aab4a5970b96c0c0850da998dc2e6234c65923859b443e62659271b262c7888c30cb30e1e91887c6e7b0b18648e172918630cd33d88daec8db2c94b0cda26ec33f91b878bb30c30e9a8d63c467230c65c5c20ebb126cb8d8b721ebb14acb4798e0dab716f2329223c990fe63a36b230eaf071862aea992596a594c2e5af7)
(k 9 14 0x7b889a5e92ca606b70f787b2c45c45d76ff9885da3469af6527cc6c474839ff130b72ad2a2dc83aae262dc89aadf216f4b85c3d7641c85a3619f1d81add8e27a11ea12bd7b0b7b85dc6d0f1767b91d3fc2ecc58ec4d2e990ff5d9eecb062c4e3a23c7fabcab5ec1da611b8f99e26e167badcd3062d36263fc87c467a2471124694c2deeaf12981a1e43e964448895385c3e7a1fed314d7fc0d0f89894c2c5b6522849f2348d9b68a6391b87c45eebb42ce42dcab4894a2dd8a0da2157f0120e5bb16462fe1624683b0ccb129488934c98a197295282266b395051720ea9aaf2942c2dee16f130b72e444d6e83aad231d1565fc2c558ab45cf99e8992ad7e2ae2619683a7c92997170c583aac45e3641d56993c89542c8dc5d0b0f16e8b90f129509291ccb923d326d23683850ca59e9185bdd7642c67a165d98633c49c2d57071135d897a2729679ee44cf70cf55a5616b704dade267c85c96e891ee296362ee0f2933e1685638cb1ef0f18b1317655c1c3dd724048db155e15f017ca15a72d)))))
(br 124
(br 105
(br 138
(k 9 15 0x6b84ea7a87889968dc8c6ba2265a36ff17e0c150a827521cfe08f8eae4aa9aec199893a6f1d35d46047997553ac74d7638aaa1d6b2f088a3caab2e5626ccb2266b9ec55656137558da4e5e15e6713999a5c47b5c19747479ae4b9bc4e89d4c9821e45aa6d1e51996879189b1554bc6c33844a5e36bb25e5da9649e368f0d64bd01050a1e66d74d976c114a4dd6acb7faf4669965165613ac18984ec4ca29455acae5e09d5e96b2517a5f96b110cd4787b4eb04a332e464bc5a997231322f4cd60ccdfe49c5559b232722f68a284c5a68931fc9729eab2f8da7c29cc7898a79186d28c95a468f246a5946d79292b48c5293d3354e5099c6b98e7b0ff9995353656336468f09d29e46a360826451a1d5b9ea97230ce43d1e21e972b88b0c3c879609233d8314bd3ccf41b479afcac25cd791888aee4f4b478246c53ca5cc744e3612e790b591a1c956591b49c4e4fa6b93d46c5e8fb3962880a728735d3a25cd735c8d46ab)
(k 9 14 0x139306230f13e619570910e5a98246c66a36c14f8a6c24cd61830d470f11d7f8a3304bd15ecd4fc6c4b58648d255ec1d3b330ab89939334ab4b60e17a91049af6729d126cd8d866b0c83a369384ca483a360cd94c6dfe51d274444ed1e658bf88c3d133fd1b4f909445132230f22644ccd99c1d8627284c4c84843d1b098891360cf556bb12f13e55b062623aab8386394611e51af68a9d2d4c188891aac2fca34e96b111861473955c1c91888a733d272cd4f93d55b061e1760b2a39c96a60aac4e53a2156a4d58266a7c44c25ca79ab353f3327266ca63644d2f156c10cd619570711a1472f5157a14a9b846a3d572b9ec44498a34a5562b72f4fc6e12c50919769d33416a4e8d74b91aae0e1fe28c5ea5b4b55c1c5189d28d562d452d56a35ec464e12d60cecc30bb2ae5b0713b2ae4e043a758266b0cab958518a35ed4c4a90e13a62d6d46ab91ce421e562acc108728d3a13a7955ce64711878c1272cd1bc66a4c15f3966bfc5192d182c55f9234ed2d66a7c6292a52c974dd2751aae3701))
(br 135
(k 9 17 0x736698e89adc5a9236098f1106099a39c2d6f1b08ac8d1f5b9172629c85ece52d80a3eb78d89f132139334c14399466912739b97209966cc43157b394b636b72229cb1e16a3039c4451ce61611588a730b2548588d62a8c8a98b135a896a73011631f23ea3139518c55bc4c3156e3151b4444ece5470b63862a8c3149d439061399eb149d51c2c274c513aa1c557f2323e9e9414e49cc8e2b1360aac8382ac799ecae2222255a9496a14558a12ae2283a758e13231672b713395c1d9a1e4cd27a66c2c19a8f28c4551ebd3c85e8fb15559fc445393c972479562ad7a0f32b66a9c29e7244e2a66a5a22a8728d5622c9ca2a8726b1323e99a2aa350a7582c31565b98e45d23669473f8ab2d427a574c9565e93d3ab04c717a5c8b713ebd0a32dd1a994485ca7ceacd858b524696afc25aab5a8fea318623d435b82f6731b4fb360222f3d31c2f68a21731aea3a4462ab512b48e7a4cd238a9239a88f31e624c5358db3562cb00df3166a3b1b8b8cb46c54e8e88a370b5e8c14442273b8399660a234502fd3a25d9ac1a193351e0e28e22b910183896a6b578587328c176b3338bc6d3e42d070e228d1337889a750b9ac6c4d57e46d2751a26c11625f8952d4d70f64c9ccf23041cd4e638956b9ec2d52a20d3d3ca3ea642d47115593354cd731c969351564cd2b47ce54e50e2e26a37a75aec10559e63e2ac454f211e7925556bd0f21e62e9d95c442c4793365699c1d8627a28cc7988a1aae5b0b061c5e8a2bc8f2c42651ecda9cac8fa3b130cd4e52da989ca5b533984891a449cc54e5a98a6d4689c6d6ebb)
(br 132
(k 8 13 0x8fa8f130a38d9570b0830fb1351b3c5596e266835892b67b2c3797a32c4ea8d9e45d2723d562254d2f48f19a7311246aad6ebb16e2bc49b1c16ebd9ca8e162163692b4eabc2730b4eb1d8647c5b863a36b749939115aa93ecf51c2c2f6726792b58833512b7106b107d499533991ebd146cf8ab2d6a2dccb30494a2a9e8952c430d1e5bd2e168dabcc709127c4193f3985a8d5737137858cb2970b4888a8ada8d8b1b4f84a54663c2c9490b19b154fc6eaa11acf11aab01cca394a3637555dafc6389f33cab60849abc4899ac75b83059e910b5678b731d573917e5595e9f518ab3342ae56284ab85abc85b1d8622f151460a355d5d5e1569163c2c5189722aa35ab3d9613383c5c2fe0e9d13383ae45f835e4a83ccd46cf146c312a5a94660a0eab0ab9592931cab85add772d)
(k 9 15 0x2268ba0ebb2165a865976b5588405472d10131ad56e0f64e5469d2d442cbb4057e42cbb40485a025da75472d55865c0451976a103ec054640596b518a24e9b8bd9cc054689aac50d3527cbb8592580afc4f85faad3a274bf2acb75d8bf1965fa945fadc9194a0fea55faae032d60885a524e602a317a5b962cb06b8081ae72bd65828e02b72668b8a35baee5a9716e2ec4bb2d7a32cbb05eaec915b9232ed3f0b9882261618e02b796ad40aaa6ea34fcc44f9332d858a7132932ee522dc5bcb602bf66c6c51828d4a5ec8d964cd1316e26f0b67a8c44e66274d751b0d4244d1b22e4056e2753e26f0b67a8c244a352b2d7e25c1fd7a4ea1c918abc2d2357a4f3d44c919239389d0fe4ecb636bf0910ff39247013e97a49d3713985cb5234ea8d560d624e5a89adc5b8b90d6bd2de46cb2262dcaf1224fa8e160bd80840c5d3ea38d8a32bc2ab3749c6d96bf668cb03ece51d5ba2624c5b90e4e59ea385835e970b44d86a109328e160938da16a565afc4e4d78583693a1f49d4892d57d378ea8e364e626ab638951638ba8c5186d5bc4c54c9346c8dadd2a24c63a36b7518930cd28e36b74b85ba55572d1252872d85850c9626127291272d8dafd7630452d8eb711e608af1271b1134d922c75bc2c4f827c6697b399bc2c1f53e80a3a8b8935ec6d6e2969bc2d9ea3085a46a314d505239cc4d82ab14b2c51116252d571b47893b3d1325b0b17a4f896c9d571b51845a4b131572b11154e562f6731b0cd858cd8dcb56ebb07f5592325e3fe967f5e8a34cd9e4bca52ac4ccfab16389985bc6e96bd266b15d891224b0841cde9ab10f22dc970911e6aab0a3e36bd66b2d6b15))))
(br 103
(br 120
(br 133
(k 9 13 0x60b0c5c97e5ab2c6089a94ac199a2c1171d5b843a75962dca5272bd60c0c17b3983996256a50c34fa72bd6096af7055ade5240e3ac714d8b9ee45cf75e894bdd964552d1338aa62bd2965fcd4ac8837b97f298392d0a126d7b291594e63a40c3de9ea5a868394a556ebb09cc0646203239689f1f62a2652d0698a84bd378ac253e80d354a4e4a5a3ebb0c184a941835996880afcc184a728118645ec61f5824e9ee2ec7bce65a999a935297310a6cbd234c5324cd3748e931526e9782748160cd62e8fc24b8a6e4045b99cf791ce57a06797a0ebf2dc2853abd14a6289d5e8bd40d575ba0c3395608b3dd0a992356e424a1bdc2f92f3dd4217d6e675ece49ca9652d1652c5bd5e1255cc72aeb796c047ba5a17d3a28699c1cb74686741cf7106b75eaee524c53d22c46873a1cb433b2c30cbd5388fa6f596394f2f417c9133916995bce63aa3)
(k 9 16 0x30490a2e0f271ae938809232783a8c8e9173dd322f5821ef293fe0e13260bfc0a339cd51a26441af5fe13b2128cbf94c1e66bb17622ebb4c80676ba94bd17af780c8d461ef23176294bd5194d2f5ef176085fa7490a9491bdc1165ec0646a312b29652c72ee0ec32421820fac14c85f4e5015ea8e461334eaeca394849c9791af44e89d5d89d5eca62a1464eaf6121465ac9c5f96a5dbfe3acb028e0ea6a94296a39c8a3146cb98af64611655adccb1322fc48656c317eab839969d25611ac3539562ad6ec719683a5e4188d3142868fa1c5f46adcc30671ae3ebd9c85b9869925e61a94a194b4248b629868d1ee52e12bd808c32ddaea302ab072fa76421f451a763e0d261c8428daf1f4697abb9492f25424cbd30cab14355afd3a35d76990c75591f5da8c5a98e4e4265234314648cb5562769f8d7a1a557616b3b45adc5589ca5c8b5a89922c67518890ab2e9465f9643a8bab90bb2e9463fd7e994eb2e3b03))
(br 90
(k 8 13 0x24635cc7858aac2cd781d246589f85c2442dee256cb12539c2e122566b92580c2e07591498a892aec85b2dee083cc521419ae4f52580c8e0629acb24a52c419af37a6c2e12b109728d963fd7648d0b24715405ee42c65c8d0110b12ecb91ce60632c4e546272a39bc2e12bd089a42b7638b7172cb2724e44e642ab838559fe8b5b89d272ab519390a55ca2c9392e9ca759723139518894e48984963ac2695b8404bab908f22c975ca95972d81c741a417669a5b2c0d239d2d7651c2c4b95651c8e2a256cb1064dd470b0695dc4e1204793a83a5b2d0b48def11)
(k 9 15 0x30c5ccb42c5114d84f96c88a0e8b26d8723216246c342e2222e0e2234765afc8590b96881139405868b26c8a850af6730b91a8c83a2281832e3b03908ff1feb1090a75074cc744e80bf07aaa75332913a85c462a1f49d13acb1332772983a343e8b14ec46122844a922ab048aad2ab721683907848ab274b98e8a103692303558391225d13a48a4d430721681b2c89a1235c9181ade528d0b74d61628cbf44c0db07122b75584bb2d074ec0e3a0da4e86948c4c4e8da48c2c85907122b789c5411cab2fe0e227155b85b9950a41d3a32d070573e91ab748c0e529996aec89852947030a388a06cb91828e72272bd0a326d7a9d7b8aca9430e72bd81c8c7b84eaf54628c8893985bdd87375089cd2d132169190152a8c3c94612e93a8e47110a342d4a28e23090a391825b015188b90c8d4b0355827d9685c244c61642d234062a2acff81a6455a0628c81c06162030342596a521649cf76592309f91d5501518851567d27577115fb0445509959113055621242982c328c122a38aaae162ac6190155a9442c8d5591342d76122bb2168191342d46ab8382ad228d122bb2764ed7655c0c519135d88992a9155c2d6f291765589c8d2bb22681a72ab518899a44ed39819494e626915bc765ac7)))
(br 127
(br 120
(br 94
(k 8 12 0x335152723499a9726294a024a51519b01938abc749ccbccd4bb4c559861ac48a02ab69866a27392262359b295dc1c1231b49833c0ccd2bd8641c94c6c83a369d1064fc5501698539b48999a972620fe46906cd94a2b075da6414eb58190306b559271b4b91527a9cc741069185ca55e4c44f5138ece48189320e27295dadc8084bcff156181fd3f15405a612b314e576c113a4a483c6e1620e60c6e0247483c6d761654753a7f0ce1d4ff1b06d4e8fed32ee2acb)
(k 9 15 0xc519660a753918a18e5d8a95fd349d8389ea5455e169d65ca434c55cfebb2d636038a5e53131016293544d76d3216c7838c765a342d5578d8a1c545a9a65793148d3a771154ab1d971d1078098213a4ac542967f48602859dc5790169c1d962061a66b29cd78dcf441eae95046ca498c763634e0f21094a9b1b4b836d360f135d89d3044ea2c4993aaf23644e0ebb5fa642533d4e99a14244cbf5499a242999d53b29101698a75d853ca50b2ed8e8d83894a749491d4a53aaf6598242d291064cc7f4fc548aa526995f3d0fe6092f41c83c05a616c7f4855e4551341d767d0d63f94e698899b5075da344be4298a7235c468d729e7a6b12641916bf9490b2167f25e5fccc4ce0f219aa745da6629cbb9083aabc40ccea71394fd3383aee52cd4cb0c44d768591b809018a85d9745d9b4cd18a8fa1647c8fc857680a36822ecc72726b9766d10346cea40d1b4b895314819963d98655e1675578ab93f46cda955dcf4488931d52a42c8da7e931134b906bb4cb3424e364b8284cf0b63866c6e0240dae1039da968b2173f0ada4cda24d231b5da36522ec974bc5d93f4893f63c4c46e0244c98c6d772108b24e364f53f81880c6d034b8971562372135a3e895789cc4c25e7b1b103949211b5333f5d9031571363a549e91a29cbb9c846ce51348512b58eadc496da2dc8ab06ba46c8d18634c85afcc34c9729d9a834d8619d8e5ba3441da62370b5f9252670761a765242cd316e24d03638609fc35e668b22ac76186197263c55a72f01164fb4e67478a92b94c4c579a634d0646cd34f93346e02bfa692f13307f69cbd861271b34d7e99045cfe2647e0626e3644cbf85ade3aa5))
(br 105
(k 9 15 0x41c2357680c451d2528ec0c62a22276524a511809294051a13988c7c2349d9cca62613265a744ca3a46aa488ad67b1b1768093ea086d2765224e49d76504eb4b88a3b151012ec7110735a02cb468c5236bb18a710fe4990146b2e3a13a0fa9735d76274a9629eccb13a25d764fb06221ae3ba743b8bb4ba34314bb3e91a25c5d9ec8da7d3b350ee4b8c14553f1122a25cd741d7662d0441c4b9af1b5d84bc6d0762c7533211394a4bb929822ac19a2351d54ca4f631501558755dc1cc113560a5e28ebb1774b8887323aa9334bb83a664209d334eb071431d031543373398f110f63351e44c5ccbcce2bc5717e52d9a679b8af08366a8215e7b22cbba6cce0e998ab0c8896a23688b158223a9922283a3665865cf51d23626448906cb5fd54d74eca44f9ae4c9831f0d79491254854c760e2a46ba3a9d4c8972ac9f60b16425044f682aad245093b2924a52e0e0bfa3c84619fcb588996832228d9969f2366092f88b5ca4a0e8885f9b45c9fc83c8532484b531d971d8aa94335322d622274cd296ab2ee0e2ac88aed8223a9d2ec6696b01658264c18fce44c997298192912e83ce4888bb9484051ed72024ca5d079ca741ae8941e72b52722ec939489727e02cd1764e63e80b063611d579acbb2ac55841d9b335d83faacbb18711a586916a3ccf46bcbc3c9425a93ecd8da3caa8872fccdb489f27288aecf21e46d1364f9fc5a65233672bb50a6497a0288a924cc446aa4444dd4d427f10e2b9564fad672c104e93f692d8793685593f373f880a246686715d1e20d0f395ab2e2abd)
(k 9 14 0x254b144c5b88daae22444998b785ce57a44d332a562b52528891b4c91b2371307d83ccd62bf1562fd271f69a4049397341528b51565f96b0b888ab22655996b5273235e832e72bd1965590b4bd7b230998089f2ee6a404bb88afe36c116e65a0e608659834344e2a16242cbb5b889aec8355c445d99620e60c4d561270b16ebb162cb0cba1a26ab8ad056a454909828da6c9084a636938ab2c1338ac1c1f5271b5d89311b49c8449883476871565ac43062642d138a90b455010f611548a4d97298daad7ec7236282b111b9caf4bf5d84053f1b17abf0a0c552158ad5960bb949822bcbb4ca8457afc5798e5d8658cb4cabd7f1561b342bc3a97ac16191f454579830b5b8b711558b2c949298a8cb90abc23c48add760bb2456e1b49165c555f4110b4545d9f682c155829c6735d2f548a7668909d45e99c5ea42d760b0c8a90b315229084ac2ca712146ac55217b3942c5ec55216087b16253a2d9ab72422729d94a2a3349185b2e464745b996bd11e5b91d65ac42de3b210539265dadc21e165db2d7b39176608419768eac5960af9e8bb20d624e51a8ea256f415a885b2c496160cb5799a998a97a2dc42d3acb19b1b94a448d98258aec909212d56e18f1565c757f03)))
(br 97
(br 136
(k 9 15 0x4a483aac5e93a2c51d04599d0e85a758e1aea39182f6967f12380a8c1fc6da3aec4eb1d565fc5418a6d2f441a755e63851a742432b4eabc94a2a29a449b49d85b1d42217555fc24848d78a96d146bd9c8a908b9ca02538a348445d153e9d0a946839b057a0674397b394ea864626ea92468584c99e9665a7454851917234ea7c9bc057ef708bc55821fcaf2a4c10f68a915a3a2e9d7b822e9d17a7910eab3f93d2e4ab53b044ea028fb1c31d4231d1a41c18e7b4ec54c15591514f8adacb909e91f178ad4cc73caee561573d22a8faf43c95623cab5ea9c5388729d5650a7451443a74f62e44ca75162e452d0e9d4dbde460ab639ee9d0ab468f721cc72aebaa912b3697a2f4639b66231cbd52c244e5312e40f29d4c97b377b8ab63c544e89d438439f42a50e9d5585089f28cf33711543aad7ac185c3c275364f55627260cf6561f45ca3413f2352d1a5d8bb5e88094e4fc8e729d14a4c863a3672a91451724ea6e4625e834048faee96c17b85daacc50c555a52a50b94c88390695976a994883aeca955a344991a20f4748d560f6832ee522342a4a7958a7a5a0c39a7c3054e29e0ebb4ca76422268fd3460cf4c511347e9a4ae7aa505dca45dd2e262950795a3430656146c53de9622452d1e795daf61228c5da3d4707d41cbc4398e05e9e51e7f11f0f9e8a386d274559f6d6999087f133210d643b1e5f2b11e519212fcae099242af2f68e89338609425497a8915b4f8a352e029d13e80a1e56d46c54389b23cab2b6a36b8992942e8d736a144fa754e10e6b0ce9b0ce4f92f4ca2c4e94a35d427b080a1c4fa644faf6b6a37bc8e2ad3)
(br 133
(br 120
(k 9 14 0x2025b13a5499c3389d2dbdc8b26a52931454a5548a7669fcb194d264bd8a855cce6384ed2d098ba944b5325ec8e0226f1d25226e934d5324a54d2aeab40a244494e4e91a1ee8929d324dca73dd7b239ca8c28e5a98851a3443e62cd05da8e622265a2bca38ad35320c79c9766d0bb4cb3413f36d35762ec62a8cc79ca365231c264da9192d44a8e3a505314b51d0c780a3b2915e15796c05464048e9d58f4d52adc26f1d518a32a49d819ee2ac992f61e13a5799a7b947291471d4490f2bc21d124ea8e4627487887cf55e5183a9fd0f7ba64879ee19c873dd46bd8ab2c7b8996688aa5a9cbdc2f50655aecda4b5291328b13266aee6617b232c6ab9332d1325ec544ea5206fabca65b012ec468539124ec8d323349d0fa4e99a55a647baae8d9487bc8d7b3951880a94752ac1f5424054a2ed394699b2963c1c539464e8ea13aa38b843d469d5593d106cd157574fb150a3338fe1f5772d0b6368fe12c5da8cfa28d2d66d3415f014f480a8cfa4cc7f43c22ccaa34e91722ea343d9b354c95d50428d3b352032d0fe7b8a34f88ac4e561095262b474acb93aa034d52891ce50910fa0840d36122952b28723a4c549184794240c262f3509f335762ed4627a51a3ca709da1a1e1e51d172cb0f3fcc57ac1)
(k 9 14 0x2dccb28c267394e85ea524ece546f71465b85bce46d7bb3428e2a84828d7b3923b2d4e9030a557977090bb4c8bb5bbdc48d32cd11a3de468e8a5a6576a394812ab730612af1325b8bd1d5830309cb353213e39936bd60bdc206523dcc1335323dd7a8ea8e6e2248723a5d88d47436aed6e83ca45886ba24b1a6a3a4e45b983093a83693b150db092728528c9691d8aa12b794cdd8ea114651d76176a3639370a536d2cbb0c727e6ea314acb0a35297ac18488f2025da72a30a3aae9b9b51e2ed46c126ea38919dd524dc8760b2e06ab12d48c5bc76064545ec2484a744ce032966925454b920e65a7441e664249bc55469f7bafc669724c5154b51d639153345498f1d0c7559372e4ab4c9311031548d7aa39c83f9ae52da44497e91a3458a3c7ba2e43a8c296624c515518a0c555e474266b2a554850d04398ce5b84ca75473166cdc4e95222aaf4788751aac2c45ba350e29556c7928992ac52956af212173418a84d8fe9d98bdc2f66211a5883c9fd325ecc66ecd6588745cab1159e8b99699a1772d25a9d3366a991328b956a51420c29e8af1426766a0c4f9355096c27542a39b93d10ea355af5830f))
(k 9 14 0xa1202bf17e146ab60977150c1959465d8bb32c28d7ac1558a3052c0596af5fc2422a9aa760214a5e99a9b6093335c29c6b9288a94a60d2c5293560a6e6701519072ac4968f4b04c902a3a5c048090160a0f2b57853652b72264c5355eb044b52989a67075dbc432d7e0a95b901519ac5b9469b918b716e27525306034b0609f6029b129a6836a664a60aede2f713545426a79539773d6084cd15669eecb055aee7a8a93d52901196f72ee6a0ce3fcaccb2acbb5eb06863dc2ed822b2c180a2b2b1418aa022c4a0c5501668a0c05e213a78a6def2392c3c2ae0e2ac5b92b83956c78a82ae0e2ae73154cc9c96e28cc798a2a83aee1e27294a84bf28e25a90d1e0eab0b741e5a41e1ebb21e22451aac839e65ac712f32c2ad8f079684868f0710763ce61e41ccb91a744cd964c5210b92acc746ce61e1562ad332111a32ca355ce6462ac5199647c65a0e5bca6728d17e51d0755a665aa98192340c13b2340d139c853c0c585294dcce26d4f1597a6489898a47398791348d2f8aa8c43d3a2e481ca45da64948a346932a99684e956c5172548b92ad1a4ad374cc044a93a5087140d4a4e4714690313a4996533299090f0b94cc84c728e2b0769843d239ea74a512381a1e5f869a9cbb2762622c2fcfe5393b0334e5e99139998a712da694b2929a52cce2617a92a9b334bd2381903026d33336b94f2380894a94bd2662aa321e4a501519136384b69a9fc4d760a30d68b89c550152adc2a4a399851c8c91a76061472dd331587b2de31d)))
(br 133
(br 91
(br 120
(k 9 16 0x40d0f4fc349133104d9b576488ab638629a49ca25472d028dee87a03230db159e8af0dabb18236a8c4044057e931068951a165a4b42265aa346889091819ee5d94687cc59a09b20d824699a5b19a0e71b22cf7454ea5d9b44f85f226022ed391132d4051a1125dcc59aa3a6a641335d4568224628e5f1516a6394731a689109951c044f8a380d340d2a362d665aa510f2bca3918a347c4bd6a5799a5054d51c8e7247c60ce49c833ad4a397d361216a2655e50d47231472f8a86096a48c0d0f09524441a659abb23660a7217c6d4551b21e5db05321034d84a8e62bd17a46d07668cd2aea317a52abd06286f722c418b6af0ea24d7a24c8b3dd9a9119a25a95314cd2e87bc1d7a2f4c506b5e88d5088d6299e9aa30a1334ea0a19ba274d46b1e7255c2db3424c738d88d33606910950d6bd9e89566abc31543a68bd12f3588562889a1d363611a8906b3169aa5aba8c25455a965a66b1e020da1b65a9512220d32cd1397b94620d320f6ab96c3da8d2a52c0f639d0e965b12aab20d22bd27e31e0e3344d99a899b489b1c83a8e9a8d5dca413655c6d6a112b557844833c0d1b5490f46d154fd7640ca7c6ca1c3c949333f45835a251557cf45d8b555e0625b4363d9d2a43c49ad57e2bc8aa7ebb31e261130f0af8b97a22caf4ca531511229652225332d1294de2a13663a2494932549434dd128d96d3494a6e13244d3c26d1b59989311124caae6b9ec6c0be99989639189b2642ad5eb50672f8e68d44ce5471d)
(br 135
(k 8 15 0x2d4c123621c548daab92c240a321e4ab50ab92aa5132d16a496124953166ac44684291a62b1c4caee5a0a32ad3258abc4c956bb31e2a25a8a9a4456864b48d92a2444ce56a169928998acf45198a5dcb5820a344cdc1468d44b1cb91159b9729966d046081134160da428d83499284cb3440d565d99a51b0662133250ab609255ad2460cc62a2acbb1122ec899ead42ad0e9eb045a8b98a8812ad82a33dc5d8e6518895a844cdd06cd9c860cc4b2ce416a60aaecb2584af4a49120eaab2655228cbf968b9265494c62a22abb31c2bd12225324557aa39cc74639ee2ecc78a88323655aecc78488d11a41aec44976ab548831cc870f744af4629128a844cc5234552aab5a8ab17a21d57230ab9e97a836086d1f48d1528a982990b58e8fa468849a4992358a23576ab21219453a04ab60af54711)
(k 9 16 0xa312918a859c952f71221b494a46061cc9c9b44a536917b896c049c82fce6531b51b344a9ee25af7578bd17af76091d26444c2ba0d2a7bca576177151325ea3aa08992f67248c57c54629772d94c0c122bd9c8a1ca65af71024e66f095181b6129314d4a6728ea8c52a3a2442351d4489ca358aa30da48a4c41d1abb94cb58ea10a35482965aa36089128c9692d4a6962452d2825ea5288d2d2a4b546bb1224452a52e2625abb51b1e2a31cbb106a329625492a965a27a5ca54a38aa445294d474a6a3b1515e4758f2d4a82fcb546a917a314bb51b060630448852d549536abc4ab1c41a02a306b9b69a0da48abc80a8c80b1d4b2d84aac122cd8d8cb22c3694108b26c998aa7f2948b343aa02c181825ab9a0a52917b84cc5480c6c94a1229e4fe03298db34949722f937031292e62a91a5af751afc5192352d372ad5e25aab5d89b13733a4c58aec48a1cab638c12d20c7b4a365a2ecd78a8ab2c455a8e3a8925a608a52c42365b4d2f496c751218eb154cc4495414b51d44c044484b50e895292529b155893b2ae3b4913b2ae3a48d4b4dd7b3981941445314b45d925456822965ac77b8549766bac4bd123449531d2b28ec04a6835e6e91c55621cd4b2eca597191c557a2c5154b63b4926e91c44888cd1774b14f230d666a257b398d93d12b44cb4aa8f728d3f4d24a52c57847c55066bcde9ab111b4dc5daae7a1774b0698a88335d1235d6337a6c4420d4e13957aad122257629a6d11b338a6b34e6899baf612b5)))
(br 94
(k 9 15 0x1429b08f55abc91a1ecd2724461255ad44bc4eb34889239c889a0bdd4213943a7487a067bcdc4fc6d6ac104a55e93788f1334f609149abc24d5ef125e8d926cd4c85a89f7bc549ba1f0926240572406524dd0f84b348a94a3dcf627e5e4cd2f4c48dcd499ca60ef151afc5f83ca7c8787f21d46ab6091b01e6628493548e729d46cb94fc3c4393613b0f4f89351afd9a3dd0f23615c878184551f417bda47b89b0eeab87d248da062ae1f390873367214a7387c256a12666cdc6099a8313abf066c8d3e41d271b0ae3384ec8d0f03091a7d9a27d822629ca544c53ecd2fd3b0f1155abdc1234e97d3e3dd074990748d1543a8de2cb18220e51a4ca3c462a3dc4962aab52d6a4541e66ac12724c42bb2c41b068e4e4c19aa7451982ab051cc43ca92c19ac6c11555b5cf7a187b14e7bc5435cf27bb06a63dd47118789e8f73da3c9f13344c838a87bc55961fd1521e254ff3160d1c28cf73d8ab4cc2665f2bd9a831ee8da8e0e2ac2d8fe7308f4accc8322ea360cd48d8f7658a344cf783a4de2bb)
(k 8 14 0x17691a4a88bdc65852a764a263258e8a313a832ae230f156475262374d292a0c94a68d743c45ee23b1b2461ae2ea3ed32524a48d5643b2e064c51d156cb1572510e55c461eb514119663a37315a8cb919310bb28e632504fc6cc798b2e1ecd21e31c18e7d5f88b5acdc5196b230c75fa46879235ac76920f2af156bb31c32e6e32caf35c87478bb22c9321d8e49556b514631cb965b36822ec8318ea121e4e97624d8ebf09d43ad42e85aa1ed75d8a92758eab88849946c72ec9186bb1d3aab0851f437a7576bf94c545d92544556202932aca318e2074d5a956d718e2aa835ab2e6e24cbb176639ec2ec8a917a6cccc7aab2d7e22227455cc5968313155a8e1f09)))
(br 94
(k 9 16 0x424f111d404aa8cd236028ea4c315e24059a455ee9f1ee4258a8aa52304aa91acd2d412f4394bc602b78da8c15eb728e121154a636a32462028eca636b77891540582ab0f74544ad6f095a9251561bc83a9a66c1202849010999469f9ac25825a55b27aa34ce631b8782629a94f94a8c94a652e4cd311497bca62b1b12626a53e52a38d84ca7e6689c1c95a668a81323cccd3ecd98899a7e6ac178aec12380c6d9a304a0aee2a2b2b508daec48d3e4d946b19884f9e62a46e02cd2824042367951aed3ec18782669f60c3e121278ad042829745602bf11b51c3deecb1ee13e142c111584ad56f1b5188fc3d1323611f44a2ab784ad453a028ab05564543ca022ad630f12e8781e53f0f14b43ad421d123c946ab8ab0487bdd960ab2de967b846adc58aae12b52864e84e8f31513a3cb06a63041e62a60d4d562dcf70799e96213ec17bcec39c5c8481cd6e895a86b9ecf21e5835312e608f6a38dc3d761ed27196830f70f0f7498f73daec47c23cf6f73ca7c48d464bd270fe978d8af07b91a8c87878879468d4bd0124c978a3919ec3da469f7bce424c4faecf73c92f0bb47aac8713649bdd12b5093a1e8955887a253e0f68927d76112ab1469f8083ac8d531af2f09b28e4635e5e7b0e64e93b2ed1e9f7bb044ed260979ea960f2bb3d9468d0a38f8a36287b5dd4d561464dce4d713935dee8728a5196a939783ca2489aec28cc2c50e647bdd3f0914704795cf25192b43d0f535586591e7946d3e32c9b5553916b2b06743833c6d366b9ec5aa36930d78da7e5e136659460b54da3ca3112cba085a947392e65e870ce19d0f4050e274753152e6b89726ca37b9ec4c8f23049d1e5129f91c55a711)
(k 8 17 0x1467d090c762a8f94e4858a1125388a9a58b3d60c3ca988aa4d8e2032354d8222a952348ac756a3dcb123ac50657bc8c306a68eaac3ea3abf0f73ea3aa11561a41093ec553e29d156bc5cab9e834962d727e9a8ead48b956639014e50f7ba35471b23623655ad61216b471426088d51ce5ef1321e1530f7b91508d5888d7bc3d8e46c10e462a68f0f4044990f31d1b44963152021074387bdd6acb095c542ad1b0918ef71ee8a839957539e83151353a696244c7346c6d6a18f4318e2c6a72b12a58a3a306a611af73984b96b3d4748d51c6e1ebb)))))))))
(br 124
(br 102
(br 101
(br 138
(k 9 16 0x1293fcc71ac7fa3c5b8b79b8c31f4b7948c32dd23478b7638b716f371623a97a8f3cc3c0a38da7ca512946d5a5c97a9397842666938b85d8715349943d133350c8da666391f8ca4c4c9333597631d261ae33535b88daf4639d45c88798e51106995b91b58d7a8991a5c12f49c6c49cac8d98f2307f4c8af25d4a59aa84652d555271b15e51a37233587bcad5718f2f0a34fc6cfa30c8d9fe112bd21e755ca7c0c649d3c49d8d727f98e99146878938d8651cdee24c8763a9686bf1373a90e0939b9d47b8c287b08a326c18e2e7fa3c97a6e931ee23cc7a6847a8e728758847cad231374991e2b53939c5c4ad234cec231e728709350cce41847a6c892557624d5b4d5b8a9adc24e72a6c5d0b1461cd260673ea6d6e2dc448fa934bc6c4bd178d9ee2ab1b8e94b16e49cde128f3fd7ab507d23d6a24d461bcaa8fa9b1fe990fa930ca25e7d25f555c9fe8758821e668da4cb0aaa592468d9ac979fe08730ad5268f528918a3aaac445d373ec6c9b895aa8bd1fcfaff0a35e9768f4fb4c34d230af9bbfd0b3a93725cc74c96348d3318f43438449271b8b846ce624da6a512643a8c4991b91a5d7a1267f04c95d5e3fd1f3711f171a653d0b51e66870a7a728b91841a65fec75888b88f10e659ba8c23c9520e6eaf61838a9421c996391610f3320d2e14cc320d5e8918e5788da732328f3345ac409963ccd06bb1538da4d6efb)
(br 123
(k 8 14 0x45d0f47c8797e78b0c3c61e216f146430e530f4aadc8c88f50e1ea510b2669743d195956e10f4095ac30c32beae488ad9993330e1eb74a88da4c99a1618c85a4e36406a6b75a856c5d0b1199991945d0748a1e85ca485a1f3720287b1cac8b742ce63190149c6d4b2d1015b899a56b730e32266bd4a4a1b0e1e2d4c31869995e0d73324d6ab706f24da6b108ca156a4acc11c57e50cc3879a6a58bd148790f0ea43ad449afe161271b4650f232d3588bf3c457c3d8735)
(k 9 16 0x27e2ebb20e91c0414b97a562de67195d857bfe3e252af2ecc70f260ccc27c4fd5d4655d5e6389da7c99093136b74aaf5772d85bc41265bccdf63fca513e49d544de671d6996312e638b55bccc99c5d7624c5dafcf10bf5293155562d394878ca455d465797663cb616266b714a930932de6621cc35198efb1460934aa8d7a176955bbc45d94a224bb5b8a52c4589634cd12b712e4ce6e7da4e3ab58fc2425c3c4d325d7a568a55f8bf5bca52612e34cfb8ba4cff03c512519269722ed399a7c2d4973ee66126973c652b75d9233ec99ad4498aac5d3ed35886f17a4897628d3e890bd2dde231d7e5aa4c24d7e2d5624dc78d5d3f3585899bec58848a7cb13a87152d54a49174bd3baaad412e85ad5262153e17a3ee9e85136137633189b5ead56e2dd0b0de5b92e7116e85a244b98e9352cb42bdfe2fd2646449b4d62464bf1558bb4d3e2fc7dc5c4bd39af9f6635bd16031b13e2d4baae5e66187326e530c6950af4a94b3d0974a8ca5ac756e17af14dc798b93c533351e65e9325ccb45e8bf1bd3561ca45e96e565431331f3ed2a2dd6a46d5718f4352857ce494dd45e9293c56e85252a59e857a7d2914a4fbcc638bf57a666a892722be522bcaba7de217e57a9457b0c788af5ca7e6a75858c327c5aadc8594f4ece2a52533d04ad1738a95861c56f4580869ae4c71e685946bd10209b40c5cb97992d4d51b3c6169f1459584d95e8315a4c9ce6618c73a19454a5e6b75d84d9374f91e26e9f23ccb5518e94a6ea526eb50af948aace66e4a451ae48f4293752cf463869ae4c723c479e632132c32e461ca4ff351464f8792d5364783ea6c8d95e3ca3ce22368f1868ba8c34c7998a6a23e329f428792d49ba7c31e46618631be2ea39cd15630f)))
(br 121
(br 150
(k 8 13 0x8dadc87b0c5b8a55f9a62fcb784a4c21ea509f878d726e2ebd6998e06b8bb4cfb618932957e9d010a7387a252916b1b5b85655a52a522af37448ad3ec98a0d3b0f6184ec3c9bc6d7e2dcad0935fa94b563c2c5e83fa958616a7da958e17a5ac75a62aa49d46bd1374fad455d375188124d6a25d4abf11235926c71f6519452553628a639455ad7c5f8951828d4bd5c282b54dd3cd62149529e53cad8ead526b78dc0434ca3c3d1e5f88ea1f431271f4b88ba1647c2da3e1e991094bade5212e854d445da64c5554bccc12aaac052e5fa8c4c89d4f89555494d3d6f0f8d90710a5bc6c196622dc9d388fb609315553d3ec4fb4d0b1716e2749f608bd26a9f07351936b742c3e8a2149d08f7d96ead1f642a658e17987a143ed6e85a3e2f49308fa0ade031b31d6abb)
(k 9 16 0x28c45b1c5dad44752647c32a8d8628a5cd251f11ebd5d98efb093588c52ed3e26e9f5aa0e0935dca51d2960d74b3ec4faee925ed162ed314b4f91f2f4de47d2e1338eaf5f640440455602bd5a90113380af5f71d5b880823e3b0149ad480bed8e1378ea6a9316e28b5549ca50b1554993b14615ce60da3c8b6294e757aa9f6932aabd8ec057e57d1d03bac4a5a4858d552729139214935893b2c42c58a7d89bad43c8e2b1aaa4c5a838a3495aaaf63b0169c6c24d8e5d863a9446d8a5d9dc8591b628abca494c6eaa932f57e18623d772718e61cd446cc7628329ae5ba4c5baf6671d7d893a369f2d49b8389ae93aa8b99eac40b149c766e126a526a9f8db14588490a5216aa62ac5272969c246298e6989f5d8a50a39ee8ab118a85afc26ca2a7a9f58b4c62adc1e4b92763a2750b9a95509d9c8e345589455baecee2c46996ec52ec639863156e11eb12dd772907db150b5b8c51464fac5a628b3108d4096f295dcf4315a61bc85a0c796189b30c8da7d773542826e8eb110abb16230cd34e9773d0c35886f2dd771d5e844a6d1d0b74d8399e49d7db0c2de5212e9d8e84ea5cc313a9f9aaee3f0f))
(br 97
(br 131
(k 8 12 0x5dbc428d6253976d3129698a7789294cc3d916f72ee321767bc64879e44194648c919ed2b42d4ef10a3246b6958a75db4e6a85101959763dc4d555959770f41852ca48590b41cd5e243cc521f351163de4631657455f9094e50147491a667b13a4c91e3149628af135cac9a895274990ea4ca3e5613a479ff3599aeda6af0bb698bb8785794669ca44ae1e2c5a733048a1f193dbdc879e223da6bba2af420cd399863c8c69cae0248c919ac56e468b7b84cd5ed35d8bf2663dcbb4889963885224bb51bc6172d)
(k 9 14 0x18eb114da391fafa2e5899429c37c2d0a2f4ca62bc417b159185ea6e1e15535d2e2e1628122e1bd4e9d18af18980d68157927177db4c4de160fe9921e3e0f3354b50a10e5323c4dd1e7b12bafa52835788f2144a52d85d5487a16204af24e26c57888ec9c9388787887638bb43c32b1d1e27424e2a6551c7c80a2a24e8731c854e8c718c9908547c5d762ec8ba8d272d11525426a87298f69d0758091547d3a5da3cf21d48741abdf64d45dcb427b0b4391e42c63aee5a08f1eceb35429e44564e21e8aa167f2ec3f85122a995db1e5afb15742a3a2950b96bc686ad051a4e2a7b84550b63cb5f6177150fb42c99448ad265772d28a21689132bb96a161e117a2cc442a8b2947485cb5e225a4b52a3de8a8512a1ecbb4788910e94b1506af11f4252d5d91f18a44a8a85879152158e4544a91f0f57bec3293d5150a4a51762bc6722bc63a16f71464b5eebf11f23f094b5762c6a5a8a51c555e25a57c558efb11314f19252ad42894c4d1762bc69ab724e7b8bd2bc5dc9c9992985bdeae404579f45d94f5515e5da3c2ee5685d5c2da16275774304dc7d0229c57c04bb479e61e42451577270a34e82de1f53515772d17651a3e28c8ba4ebb5e851a549b87f28e9a8f57c55f60debd15787abc848f729e1e2476513e27d6f5785a144294a1ee858cd1421687a9d0a48d0b57cd45d93328c4f9475785cb5e229c23d4e22687a2ebb2260ee56a7aba148093a11e9d5dcb412b2d809ee5548f10f47a7576274a328e9b89d28e4e8f8aaf5a6c1))
(br 105
(k 9 16 0x1ed3aaf2263ed260d66b902af918fb8bac489835d2e2e13635a7646bd10a454c54f9194251758858bed262267da74b113b155e8bd0bb7f9e2969ef1917a2f5e3132724ce3a3dcbb96c5c2ec7d07f24d727fd544d9768f5ec55332f14e22a935f849a9c9594e4eca426e93aac555e2bc1c4998ea4d8a514ff05dccc315ff014b94e8504cd562e264aa9edfeaf08b9fe8ad548b9fec5338fb5d8216ab1780a4d6245c8f026662aac5d26475fe771555892d4753a9728a28a934788ba4eab2916a968ff22e93aac047d8bb22e93aa94624f2316a465554bbfd1f155e849dff4d2642154e58842c5e622c4fa2eca74782663b574dc42c5d8b3322e45d3b1f49db1493aae91cb50a2ec0ae49cde76b523abd47c04538b52f51e4dd272ab1751c553f1b13335d0f3dc8ba9d0a18b1746c8794d8c92718b2f84a0226cbb8b9013163612b538ff5dc651b4042d93d5dc5eae8527a22e8daed01aa9ae14e5dc650147842cf48dcd58b3b0d74e88bd14f146c9da3d772d4f9153dc35d3a7ba6c48d174ea8c45d1b9688f7b88f2468dcb602554d723e2a9f1fe1e27fa3755115a39fe8f4faed7ac10a72d50a1ff354b47f90e3dca47f8f6439e2c557829e467f9552026b3148ba8c43a9c7faee8a8514521e2e23a949edfeaf58821e464b09d3dc4ecb50e4cd294062e11f1d7f9ac25aa2abe467b08f15e637faed7b07)
(br 93
(br 91
(k 9 15 0x1fefb28615e478e72b9c885ce6530f2868c898871a1af6262133344c632641de1729031c3cf2bd8f857c4c1ff0999a2611b0b94c7d8af11268b84a94d42ca411e41a14af2f69b2b8c9330c199c5c8ba52534715ec4de222e24e9b57404bd133af97a21449a36531926645caf80bee3609b99c5d2911b31a5218c7311b39d5e2e850c68b88525652af11794af61f4507fad45aaf418e024cd5e2245ac057b1b7d94317a94c4c16b395eccc2f6662be531b8791b4a49945c4aabc43cfb22e4cccd2a2048945d6b1f1435843ca643cce4714a8999856abd78c743591e8f84aabc39af5064a48988fa9899a3d7a8fce428a8f5ed0e1e2668cd35172c628a2e2549716c93a6c7c7f88fa96898d87947af56a46c95824e9a8126666af1434cd1e24d338daf4999418d8ff44ca324e731f7dc54234912244692948912a321e94ab4ca4650b3ec23ea651d07999437da170f11231d0f4ce9e12e9112ea3112c7b192945c4f8e6c12f68b1b4291721e2730f7dd4c43cf7a9a3c85ca4a99f63ed2225e66136a998e1e2aa35a628f9f66551c6c8b91741e661373328e3647c41a44b1936a31373385bc52a31c99aa6a1c3c10999a3ea6638a38da5c43e72a690f47a362049129e9963bee2a5344e57ab1a1645d0b5942b50315a6d4c143afab48ad366685b1c44a2a1128aa8ebe57c1dc85456bf6322b4d3193342d158b8b1a1515136895ec6d6b2d)
(k 9 14 0x1158ba8c24e2a8390b3fc4ba4cb58dc6415e638d86f5188fa8e170f11546e2e46dfe4652f45cff42451c545aa2f1b49bec8c97e4b51f44de224f2f45c4bde23c61224d3b131e24c8f18bc2d464d484afd1904788d4650b3ba2c3c9a8ee57bc4a190f998f185cb60e23e8ba2ab91727f93346c649d97211b3344c5be6a96a8b3b4ea170f10943d279d8a1c2e5abf08fa8e161dc8bcb47fa768bc7e6651626f16084c9468ca5c4c926bf2d48aa8a13242a5e6623f1526425e3285489194d52d5a91f45d47631e25f91907760afe8a21462bc66625c9392e6912a629dc851e296c5d4624c3491a45d02a31624e58a855ad34998935f89329a9abfca2cee3223f35315e247499cb42168a4cd1f9acee1e9d23e2d41d6aa8fbc50faba2a3dcaac5c0a73ba18998f89323d5e5b0b8da7c7d96a14609599bc582555452d6369fac8399070b1ec3068a5161e5a841e1f331471378a7e8e13a78a8c6094551bec405154f93b0a9a751e7322aa38bc6cde22b193ecf116a44de249df6a3095788a3115a6a3d6a4b88ac5df71b498554a71268f8dc64252956084762e49ccd1ef125e112971268f8dbedfebd))
(br 125
(k 8 14 0x2b4c12bc6095e18c84a2a872bd622c52f45d26a324e127158d982236990938dc5c28e6f4e88dc0526bd51afc96915404ff8d87fc6c9ca3685a8d62c70970ffa6abe6615f336384592e6328e3615f394b428a5ea6cc62bd471b0f15788315ea396c2c46e5e43d1b4a93d475471f1328d8a3a68a38f91b106975e84ca2ca329a8357c551243d1b2144251b4552e46d471f27225699d345188387ce62aaf58899246af13222b4d57a0c08d4263e57ce58e47de22031547636a3628d74248a8a6c7e5a3fe129722a21e128b13229f15a6abc4758a17757d142d4ce4b98d1708596af6021464b56a404ad28d348e922992022d4798e922bd163178ac6d26b7)
(k 9 15 0x11b31c8d8af589262be9cd143c50a5ad35ee2d42d55e499f62a3c4b58fadc6395a08d99a1ed76085f96ac78d8f117af711f788f142c3c4196a236b55ec54a68d62d45aaf45a9068516aaf44cb56e2fcad1355557f1b08fabc13294a0dee85315e229a50e824185557b3907d57acaabd366eb51eebf8a842cccc720c4cd2a2b423a449895e8342bc448afc2be6e45c3995ebd8d88763ad65ab749c2c0f6a72757a27d1d4990f13d4e98a52bc5ae24d8e1626290794c3c43c60ccd4e55d334994d62bc429b292d55e2fd265ec556e2329348c2be468b91506b37c057a13784c5c45e2a911554de2f014988ba4c4dd7b011174986b1f57b154fafc78a1e5a90f4756214f0f0a7878935f95578c76528f899a7d0f21f291374995f1d6284ad3435af49ba4624c6b96c748c8b53191943c62afe522fd0f4de2f458091f0d6690fabd23293161425261f57abf04252658d34fa1ad02224818e9172f60226e8ba4caf2f672b58aade3611b96a34468a1a0e5a8ac3ca688929a9cc566e2f44052644cb636b510f8f8935e85ec250a21c87ca58a25441a265af121e968949132d78b1c13f171262745ba3715b1a665a12627d3b2d13e4ea37155eafe16a3)))))))
(br 138
(br 94
(br 105
(k 9 15 0x48c9e9eec34750915713078a6e3a8991d5c89b0d2bb7f90949d1d23a9b44d472f1fe0e64ecad4a294ab519474bc33c8cf718651c6f3492b2ad4b27266ff24e27a6b976ff9992f26e284792d50f4724e5a66e43d4e570947c946b9e27f84a9ee9f1fe9713ad7b589726c9f142c30999fe96ff3393328f1328a899af233d93d0f795a67090bba394a91c9c4ccb51fe96ff47884a267f28a52a75461ac7b0f69f226a327295a267f93e6ba6c6b89b35dfebb97b0451a122e65e7f86b11ebb9385891d24d47377d823d862e48f439ac57a3a7b10e3d93e6b87b8ea6c1ad1e0d72751aae4635c87172674bc21c5ac9e9621d1d35e5e8f95c44a9abe5a69e11eab4bc99bfe9a133a4bfd1311f1d2265f927454e92309f15533a4d372f9b87fa5ca3146ab25e9317651a5e8f039a158a508b528cfa4bd1e9f9384b92abb1ac7f1264f9372f0935c8ab0b69f2d2516aa9357936b111d3fafc9386f2aa938ea8e2f1b2560b1aacad0f428559272b78824e5e7f20297a78b143c9199c4980fab12fd36931372f3fcdc26e5e970fa2d527178e843cac0fa7f4f9264b89323dee07f49cad0f2f053d2b3e8e6934b93e133b0cad0f178483ed4b48d3e48d0f170f25a85a8ce87589264bc7d3fcddfecb)
(br 93
(k 9 17 0x2dd331571b2224ad335bbec4995624a51e868f09f2adf6a34bc518f74bd271b48c9c51894a6e5e26d2f8da1e4bc46e86a316f3d7884ccf2b722228e369b0de8da45f71d13651cb73984d914552544cd6e970e64dad49d4a45b91785aae5a33d2714624f3d47d1c489122369528d0a266af3caddf63dca31ee7513d2e8d2951462de66579e423e85dd56e28c9eade5e8d92f1433dc2d5a9178c24a388f4462e19c349113589d2c34d3ca3e4e43c4e91efb222ab182f19e847c3cfb588a714255943789f71708f7dc9d46252a13c5eec324e0933cade6643c6096efb9483c92249ab51109152cf21e4914aadd56d7048d0d468da5e0a36199e4f8f637a74a1bc68e12283286972851b11210637d0d22ab011cf641d0d22f15b82ad2f46d231916e8dbec97a360f2368e2915bbc5271325e93a2699841cbc939622465f1b0b792a362465f138c93d27a89ccc25e662a697899131322e9973d4184ba45272f7889fa37292372711e20c2896a851e56e8dccdf6ff)
(k 9 15 0x10b46d1e5194b46d135baac51afc126b78d8a388bec2457e274a116e8dc4d360a188a758665850c453926c84b2c5fc2c464a11224fafe4f1b2465f89d87c4d46f70673dd26538793f867a8e5e44c53666fb2bc50cfb84a3a424af252f789a8d6e2fcaf16e5fa6cab15a4dd3e33cad29aa4a7e4e8982c2938b99e0d6735ba47431555859f378ea8e360b739a474f12a5fc743dd6e1cc99a1d270910f7b92313349a466726f1b8e87f26ecf2668fa5e474ad9ba4e12a365bc446df647849bed0b11d4984bd267d4fc6c4e66e8d88ec6e26cf5184fc251d0e63c52612737518937fc2cab17ea5946fb11d519fe10ea324c837890f46ca355c4d6e11196c3d1b3fc498bf0b14d9266712f9b9fe362ac9522ebf0696790e46d272f4b87321c4a91719f373ec754609378cadef0965ad444d9e1427db3c878f7509f6d703ea5d6f134d9091e31314b4dcf11e31b8491989b3d46558971569688346d339b9e27f1e227e6e16a50cdcf167a8c3996a4ade2f73fd961f655c9c7d9e224556af0834e9e22868755c3c438ce14a509ad1e050d150e9d878439ad5e1e443aac3c90ef13fd2c5395e1570f0ada1bc4ff1321e7da4626ea13ecf1848fb9383fbc4ab89a8c09f489467310e28c9b48a75421f48795b4378bdd86c1)))
(br 86
(br 93
(k 9 15 0xd7126b943c4ba2e0fe45b2c2152e935c9112122e53a936bbeca992652e1652cf1999394f5337d90f1fe24652fb049a4666f16b88fd34948f763cb4a6896a530b46ca5a7b332ebc45881397499d34c6fb8488dcbc50e5e0998fcce7af12670f272998d7588793c67afb8e894c3c49bc4fb1f70b0695a89924caf7891f25299abdf74d89adc4786291f3918f434444c93a79879533fc93a2e4a5ae63a8c8ea32b10a394bdc1d64aa694387c4d422dc9d0fe4896eff29a8f2863fcce5b94d47d2c5791735c1b69b27478ff4a56e9528624d6e1e48547ac44e4ce5356ea1c4c45c5351f27b0847a852d9484ea048563a8df613248adc5b8b723e2ea688151875264a6a4a94d0e26287297ba8425b17a59ee19e26af0535ae5bcfc5098a6bd5e2650dee9378b0c8ea4e174691471d4d863a8cf7619ae2371d49c99a6cb935d2e49d092e48492744cff4888f5cd2d6a284b935c8f8d2245422e52727236ff09150c4e3221261d4c65a66ff0834cdfe19d864b5af4b1724cd1b8e839c7ccb24d337f8936ba54888c335d0a30cd750996b113650d068f9431726b99cb746d27137db3c35cc33ec6bd0e3e35e223ed0b3484b96f093fcc3186a1b5e961af3523a6badc398b72d94346cd31f12daba1e42697111721b5ae934a8c311e23daea124d6225b1722e45e371d1225c9f72714288926d7519392d43d906116d7a1a845c9226ba4e26ab)
(k 9 15 0x1965b86293b4b44d86a10935b81fe5b4b61bec0cb97a970912655c4d6e32d2f44c4b537858ab6583e94d554d34b8da8d9eb51f60fefb518ff6589b1f6a332d4a296a35582863644d2e9b226ab087849fecb12d14337859378d8a1939ae05d8c956a189a8d9e49c57bec93aac54d0654c8f3c88755c3c2866621e1e35c998a187a1d3a67854d02479e432d0eab25a6595e08f8babcf2fb3fd2c2bdf655821cbaa14e849e96a16794ea31f6146ab8f8fb57843d0e51a75431361b040a3678cf5ac24d7858a32dc26c938cb3e2618aa185b2a642e8688a75373cc3c16c7b26d824dc7312667a05462530f1164d913244f622c9b51c8c33cce51c2d3aa161919143372530f1265aae46199e9696b0965bdc2d926528a3294937d8c528d563140872ec26167d8972bcf789a4d6e29aa4a5a5354343a744e98a1e4feaf0a6a1d0a4985850bab9e55f3d1ae22e86ab821f4343a754249d263154d14b3da162dd5d5f1325244e9a126d72846bc8e4a1266096c91a1e8ba1bdc204a542884a3a5d212c550891c955e44d0b09db2bed26a36188710ec31868e9fe992465588710eaf3dd86750c3519ee9365bc43fe1650cb733df66587d888a76474f49d860ff4250ecb97813784a8616c37b8830d791942ab1163ed3a4288520c8f2ac8ca1691893a475b2ae868b50b0c43909558fb1fea145b2d62212939ae4250eb110a5785d1f6859bc8ea05425388ea12a158b0c508d71ae8e902a14e8d71431d42562ab0a18ea162ad86cf5190b2c4af15e8303ed0e8510ea15899ea310b5096e11b7da859e9b143534af789f6274cf0a385851ce44293b437da1c7da0c339235191958a2c28d3a9b50b0c9ca3651935147232d91b19ea350aae26c7))
(br 78
(br 81
(k 9 15 0x42449d76b935c8e887849236baac16a6097f678591d8d9aecf0fa7d8f71ee9f156c72fe8624b236bb0c8b8b935d3e11b3ead59e424439356bc4d563ed8618ec31e255b5e471f0cf2ac8717f1b3ee1227d7218eab2fc27eb6d310e8bbed8711020e26c734c4399ed7588d335d7233d762ec1bd76fb3c48893e6bb4d868504e612876397621dae35c4dd370b09184a3b1b2725d9ae3049b35c3d8debb8cc4d9e4e48e977091825f89c9bd8e9121c40a46d7559133dc3d90e3eb04444c13ea8b0f0de928439ecba9ee899be72525254e4ba9111747d3384a4e14e33cce811be26bb039d953548d0e4d4228a3233d843a44678fb43a2f092e90910e45d2333ce502d71a631df631cd38987d98cab33e231d61a843591b52841a94f63ed0b4383d9f628b178db4d3e11369a235b13950a3e3d869c053935d2c5fa270b043a858e8b843cdd1788bed861ac8fa2efb44c84c2c8fa273518f230d75294535e47250bf8b98f1b13e439098b9239388720d8f1155abc2ae161355fa44a50bf2ad8f1d8d845d7f1b0bf4fc2e6e0b95d9af1318e5dc6e321aea3a5f131770b17e2fd3e22e9bafe3a2e5771b78927474d71378ec6da626e93b0c699275dd1c46e3a93c5c8bb5df693)
(k 9 15 0xc7050d2d8e2bde2c324e7f9621623ac647fa2ef1618d728649bdc50a54b167aec514ff29727618af12f54e569352b4c55850d7ef73c58630c5fabc5591378849d0d7e915d8ff30c47abc95a95a617e1e31f4b45fa4d72bb172d397a64578bb4f83ed26bb588a11ee9367869ae4639771f18e5d85d91754d357b98e915f87b962bb31cd31761f58e7bafd729317e1625fb1d562ad33245762ec9f4cc9cb1da6af4c880b1c18eaf5893ed31728c8ff1624db3d1731df669aed0b1b02fe3691aac5f8ab20d62fb638bf17f4b043d2e6efb1720cafb28562c721e19c991ee46f7618b92d48e8c7848bf2d5722ad872d1722ac7961c3c67917618b9588ff0c38798f1d2e53227c9328a8798e8bb0d1efb5d89f14a4fc9c8dbfc7db0c48e3a7f8ff978ff8da6448d5e61858cdc9731e3a21cb146d2f7f9ec4ad262d53e21c879e443d2d868f69c447d8b94f9564f5862e4a52acc3968ab5a812e7b2459ebb30c4e626ab8f8d722e7f9224b572bb34c899f63dd132fd76cf27a5f9fe43d2389aac919f62ae3e21c9596b0cb61f6c70d796b4c699769f1137db3c5282ca96322ec89c3cc77d889ccc899fcabc3c29eaef7788d73ec7d9ae7b23da6c34284d87b48aec0fe3e9231b5f87f21c7b89aac21c6b94e7b0ea4399e2610e672467b7bb0d42c1))
(br 90
(k 9 17 0x65bfc51996872267f90f43adc2eccb7f972cf127888af2c4a344e4aab047996750d3479465b8ff65a1e8e4461ea51465b9175799619e44d262ad5ea31365187dc25134992344d5eb712f2968db3e1224669ac4cf7fb2e7234ccb18c4bd968714614689ce55eb708728d96ab028e5f093fd96cf60889a8cb72bccb16e46ccb226b73192f4399e850c64bd0e3fd135b8cb28d9e44d56c119648e8a1a72f7f82ae92d393c46ba7d15e2ed4610f096584267295b2d561728f28c849fecb6788f87ba4d1f4395f130fb418954bd135dbfc14b4ceab0b266cb3ed07095b84395ea32dc2bd826790b3ecbb5b8cf65bfc499361cc7d996876791b44cfb12657a26659f6830e6bb5b9131363994624ca35f99e57c2c16f1b4ce9678aec9397e6796efb08d9f73788b4d3f092e88f08741a8c84b2c519394ad96ab044d02c14b91e499564dd1b44d463dc52e73093fd96cf13651819f37859f7093fc95c4d06b708bc6da6126d34792744c47e3689b3cd32bd462167dc24ff1fe28e37135ba7cfb4d0d32accf608ab10ea5658bb11b45c4ae4a97a1da6a511b2e576cf14b478d32ed46ab93897b4c4bd0e8bb2c28d2f699769f12f3dea624c7bd4c43b1e1654cc77d87bb1d76b726626ea3858b77d851a1c419333dd23372e596cf0d35196e65aae132d057becbb46d6213e4dd26d3979172bca50d32ee2e9308bc6d262372714a57cdc7dc5da62e5769f11369aac126889f636cf5191b096aeca319f337dd9c4b5772f19e55899bee9b135b857aac679569522e45d6e28d9f2f1373aa2e5b9630488e6972dd3749c6d9ebf0cf7f9564e4af26cb64bd33266fba685b95649d3c5b9566792cff22ea523624cab69a6c479fe5b956af9bac5971d)
(br 98
(k 9 15 0xa331c5dbfc5d9a63ed46d71a651b0c34d3e608f2af1263047916ef157857946fb08588b4c57842adcc321ccf51bc6123045fabc57b4d4b3d047aeca71fe699423d8a5a22d347abd8631c53622d3588579a61fe955da3d56212c72bc63b5c40539579236baac6bb3c2adae2ad762ae722ae2234c50bc69ac3518618838487dd8d096ba8c849fec7093285e27d8a6a85863ec50a3ef16baec18f4d7d8a6a55561774d50abd6e2222ad6eaf31c4989388b4c559262fc48e4a8db4c3992544646ab57a8d4a6d10b46c46cd74990af15182dcd742926a322651a36ab638a50d734a8c49d4644e3eab60814d42ac53f1b1454f54a24c8514d9ba8d621ae93a8c51ac55711698fb34c1e52691aac879f655a9ab709f51849a2eb129a51a7da62024fd3451a273955c6c4b8a35f9f6558a52c49191e35d2751aada711051bed6e44d3d0c22ca8d56c1579f42fe36156a37d85fc6c5fa4689aac44d6e142ab15eb751bed8e254a121e23e57addf6795d899079578c3272ab50a8c529562c4a130c45a71d)
(k 9 13 0x47e26b730ccb196bf16e1253de5ab730c61a1427c45d378dc757e9351bc461942216a35f88f226b728d56284bf17f0b3ec5b946ab88851a26ab0914c95623b1751afe3628499bec7fa2e85afc5f9572d11e45d2e4b54230d7ef765abc978cb5f8a1196bfa38cb24f11878c344455a8dae3dd014bd1b32cfa21ecb30c61849a8d572721665c242ae2251b5e5a4b45195665c8c51bec658a3196bf318a3126bf4c84cc6d13126a3559145599646d11142cb5891b246cb5f894932cb97cde3ac7049b5cbf9688f20cd715f3d09ba3c52cab6ba8d8663cb64a4b49f14228c51afcc74984cafd5f1d8d82ad1e7f31ca321e35d1d5198e610c39e86bae4519eec396a147f89728e2e1af2d4388728d561af2f3fc9321cab638519ee992ad866d8892b43c9e857c5cab36d1451cda63bfc45d3e26636c5e57091465f98e4a43aa533731d1758c7596d31f624e6bcdc35da6b92acab95e8f99655c649a2fcc332caf31c51a5e4667b010f12bd462848361911698d343d96f72163fd177d92f1ff11698653c5862fd1310657a8d3d559fcfa18e4cbeccb30c63aac7d851afcd78584d55897c24d769857a5435cfaa3619fe5ac1))))))
(br 98
(br 120
(k 9 15 0x51b0cababc246b76b828d7b3961c3c5e85790ac312657aac21586578fabd9c8c32bd5a2bd8214693146852f442abd6f1318649d1f5599e2a6a3c4c94c2d7a10e5daf65e3ecab0795eaec49a4e24c7194851af686c356857c2c28e167dc7c2ed265e8a34295f135b91f42c8fcbd3b0deab33c438fb578af42855c7d1ab760c2430c8faae1e426161fe5295f0b6090b1fe57aecd3087abcfa13e5da8c4597655c3d3ac38389f13aab146cf0a367860afd567d15608d4f9a576ff182518c969a94878936493e182bf27556af8dcd428c579aebb14b57976519eec30ab29582296c335d46d38b899aecd31a6a50935d9a6af2563de66c383867a8c1cd3b468af4e9295b93b2bd922b49d47d3d55aec5f856abe7a08551ab449a7666c314a25ea3a769f294ab4693b15651a4c852be7ad38482d93ad729a4385090b4b6badc57a945090a57992284af52b4c579925346b95f175baec0f65696ebb16ec728d4231ca346d2657851a4caf9e86baec5b95ac709d6ba8e3eab14229aa15d8931163f94e854e89d052d2cfead578a1214126a16b9766d15e4994a9d0f28494aad51b0e2725)
(br 132
(br 142
(k 8 12 0xadaad7ea321e2759249e56c316e88a36fb19e139ada8d562c458aac58c3c39afde60554bab4b70a545bccbf16e4cde6a37db1c19e73518a3272b77d87da4d2717e7379ad48d91b799454ccb516a27cc317ab799d7d923cca1a222548d1e5e73d09f79afe1e17a35d5649d86a3087aae7a35e5eb709eaf64e61bcdf6bb27697a363fc2555e718393341c4fc6d3d17a5acbd1e2944a8ba47a842965e1cc8f2ad2a1567f31d626108f30d421273d5583ea4d62790e6b5798a12d45091a4beba61156529ae970ab9b8f37dc9d46d3)
(br 158
(k 8 15 0x8fa22c921ea3055c8bcce6ec98588f09c9b50664a1eb721e9ca8c5bc4d5644479047cad0f88aacbf12b3fc45cf28f56925117a5c453ac9618c3156a32dc52d0f95c45f6af17e1ae9f33cb77d8578f3aaa943ccee28c5bc3c679e72734a3556c10e6235561e69d3fc569e651b0cb72568fa4eab15a234795b9e61cd46bd7d88f17aa350c4f98623ca355c44479535588d94adc222ab17a7961bce1e1cc39a34479fe3fc8f57a1449de621f116191157a7592bb14e5594a2aca53255e2767f956795e89caad4612b52d5452b247f8a3558731aeab36a3413e6190f2b10f3b47821e769f7fa1622234a52ad8210aa714a539cc5194e52a3c45d260d71cd1b37889175eaade6d3)
(k 9 14 0xab28c88a36af30446e7260ad4639a679869a148dabd461a6a52ad835d0c72ec55a8e221e6ab28cf217423d5679c456a1aea30874f94e21d62d30e6bb428bf1e667a8c39aec50895cdcff46d3ed31a6518d38987f28cbb1e6735faad828d05fa7c8db3d460af4fa8df62bc57b25762227b1ae5787da1f0b44e7243cbb88a8c51839c6d2b5fa26c1558fb055abe1f0719e55c458610e39afc33ce6b51262ad0e3ecab2fd4ac713193986bb79a7431de661956186af6484a546c3236af2364eb1df62ec9d8a385aac5d895a16674a55ec387885aac4992746d4628d0e46ce6cf5aab4519e627485a56af618a31ae2dca35e93aaf1391ce16c7558f30349cd46cf16ebb23e21caf4e95aab21615a51c2d562acc71cde7375a885a0c5a9469f0e62baa51cd8ef307346aed7e3cccf2ac5594b0f2a5a7586af276398558ab1ede74b23ea5b0c55abd3a2967308f3c91342abd7abb6482854b47156d70a152bcc538ff31c63b5d6210e8f3fc7b9cd3e0c7799b44ed3ec1528499b5568d236798a5284a38af999e51e46cab5184dd26af1fe8da6e9f236a342af5a725)))
(k 9 15 0xafa2cf487b1c31e266b8d75d90f32586f70d746888b5cc32be7a18646d5f455e863ac48dabcfad3051c055e4045fbcd4a226518a38ea8aab1319e81e46f61a8c619e73d06f61c4e3a2ac83a229f07979946c3a2aee1e13e8ea02a312f4391e27d0151c442ae025dc1c8ba22f31462ae0e2149ec45e70f0ab3e8791ec87a02a32f4b49469f226c95789f17a88bccc952c6c2ad0e45d1343dae0bd79d653d10a83c4c1beb61bd567da8c518fa8e9112f67b0f61845cbd049d6d46ab8e9e428d56a122283a36c957ce5a635c64aec518fa28d0f6bb4c9a9234d54245d11284bd699114d592c310f898bd222a569864a7d762470705da14a31eda628c7b91c4587457ba747b8f3639a634d0e20e10a9f8db4dfe3dc09f2acfa4ec9e222ae0ed31fe6487fb4d2628d3e55c6d5e09f2ac80c6d5e46dfed33de4a3fcaf08fae827cab51abe4e226af9cb4c27cb7272ab57c3e3ab513e55855c4c4f95711a6a7a23eab1a60fb1309d39afd56ff2bc285e63cd7e69a942027334c50aed7e2dc50aad5e2fcd352c963635d132ec445ae45c2764a9ec454ad37b857a7c5f91b42d4669a945f95e47e26ab16e5583ecbba2adcab578bb28dae3ec8b28cd32d22be964ba4eab52cf61ec1)))
(br 94
(br 150
(br 123
(k 8 11 0xd70b52fe122bdae930cf938f133cbf85a8c49887a8d7208947ad4126f156a1ea384b2c0ee938d90b2dc7892e935790b4ac2dce657d4ca316a42c9f28ab739d0e1221ea989149c2daebb04da762225e51c5d1115b91c1e4e14b26d3b42c44126858bb2d7227c7b41c4da8c50926978a32569321e2ecb092cad26a98cb26cbb9784fa7b111224f977259da3e12495116bb4ca293a42c84d0caf10ba1a757e216732ec42cbb51a7542286ad32c2764665a165dc1de24944293b110d65dc1da6c3)
(k 9 16 0x176af10b2ad860fe9524ea335d3a146cb08898616bf5a827caf42d144d8b7578a2c4586156b76b907326ce09b2bc30b5d6f5305ba6e373322283b0c8e98646c9d4dbceb2951e627e8e5ba4e262b74d83c933ac879888de8f61a8d770f196619563cc2561e3ed46c34e8fb25ca367812e87a25971f21e3989d51c2c25c73798976590b51b3d6a16e88bec324ab9c8c3a597e24a9d51c2d5e16a2d65e8910a5d5594acf415e7944895154859e85bcac88c3c4f5e71739d1442d2a16f0b518939af2515a929e654d6e104d71546188a567aab0b520e6bcce4a44444517a2bcc55c967a494d724a495e69b9790728b110fb4fb044792e4c4fb1228fa2bcd2a49c3ce2e939cc1946f1e51ec30de9b51a745b9459788392e2ddf685518c33ec28cc29314d7da1610a694790b55add2b295dc244259630c51b2c8ec6e5227a8d8a53f9570ad529fe12a313955e12af8591b1470b0a383b0d3a41c4dc6c4d986c116e8d9969719649c4ac763642616a367821683a8d866516e12f1b4d9392170746d5e28c51ce4ad22ea396ec184a5576f10912165e32e123eca310942b2e2e515098391d0bfaaa46361af2f25e4748ebed47172730f21f1b21e8dc1c97a1e1366bcbd1b186989aef38b83dae48babcc383ccd3a425110f34e9571716a11f0945d366bcbc479e241d3a22f253067a41c2bcd74296b17078cccc3094982762e9b425921fc799cc9e89394a3c8495ef1077798af83a768e955d92724a172852d62283a1c2acfb1e6619566b2369393a8c2764a49d6abf20e5ca7624cbb1f483a366b236fb939ae41cf38ea5602d3))
(br 146
(k 9 13 0x57d2c4064ea3177130b652cd60d6559ae9d15eb55886b0932d95652cd68f35e0228a911e69d2d46bb04274b5888b52763299a7a256028f5d858bfd071fe2ed398388530457ce62f291fe3fc49abca347c0636d30bb898bb6b93751430cd794839b0e4632cc39bb045193644d762edae10e3db0448976a361a754228c46d469d5f8913049d0619373710e21cbb61ca58244c61936c128d3aa124e8f11144d82d76989b0a58da02a313a47b4c438d347b2cbb5abdc2ad5e16f334bca2a671325679913a28b799855a3e47add233d5d88583aa7a8f122ab2661dd074893623d5e9d5db2442d462dc39b3de633cf76588f11e9d28e7b96e9b28e33cf39396e735d844adc2ed6f1f55ad69630c65a16a30f765839bdd8651885a8d56c111f35d5617f0b64abc67893272a3858cf7991f163333dd96b59b895cdca39fe2d4c328e8798899cdd4730c4cd9651a1d421fe856bac42969ea3e4e4a60e16b310f633a849996a4f5928fa394b5a424d1e23dff336baec6193e21c1ee6e571cd426b85d9af2f075245360af374f9773b47bdda709)
(k 9 12 0x192950b73ce265193911b649c52b451113252a28cf34468a9d0a75b89cac59632cb73cd132369b5dad4389965183c8d64a9c57627afb1f67b0a13ee4ea30c3519194a9119ea3d3a0d6284c94aaec2868a146a135d2a9d9c847aec6589d5193949cbb47ccc93c056ad321e6491b7d84e52232c488f2b799a5428ca695b334a89528c4dcbe8afb047ac432a8e8a16e64ce45bab45167b114ac3d7628c8892624d07444f665946b10792c68a3cccb27a8f4aaeda62ec99976d323f0f0a38f8a3146cb67cdc8f8975899e49c1ce9ab0ccc2c29b99a4f2f5dbed6b0911b658b746d5e46c48b2da64247db4cabaa652aab1b518cb8f8c31868da8d4e46c4ce369c96a266d346d4352a8d3a16b1b236cb09493a952d636a3678b71ac488fb1fecba296b2f07119446922b55bc4c2756aa319e4e62e32e8e15b4745caf26d2632d9215b2f2ab1b0cecb7f884a5efb1fe848831c537330913c95f132531b5ba5576f1)))
(br 90
(br 142
(k 8 14 0x2852d24d33126658af5897f011963ed62057a753e8ba8ccb13e58bce6623ccb1475d11e156af51c9c5597f2d80b4c5b93965851a7c4b62e89add7615a2ed469f17632e2eb70b150996f39985baac519565b9e6bb1464e562cb8fc3c5b94669847ac451a7c569a624f4d7da4cb75d84995abb09d5dbcccb0895dadc7dcbc25abb4f8bb5ba8c518bb1f693798935b88ba8cb757996b1998b715a2ad461fe632ad6ebb0894a94624ca32ed62cb8f815b9ba4ce6a325abb1768d8b199b2c1ccc72569d9695b9bbcc2c636639222c52e13a5ccbd7639bed9f090ab24cad22e55a8c55d1799adccb5d8ad0937d9175d956b714e4489d2dcab5da8c4996e55b2e3e1424bd271b05fa4e36245f6b7236a31fe84909999338db2d9ef1)
(br 150
(k 9 13 0x2741e6bf529565bc0432cab5cb3c679564d95e1270b0295e69393c065e3cd7ec70b732ca3559e61e6bf0a3558bf9da26162fe023cc859e6bf4e88fbcc9b13e55ae5770f20e7989f3ccc23cc9b156b95d88713b21cf393a7c49e2249e0e49d2a51aae02d30971cd9618e730936393616244638b94f96e4d5d812e4fd2cbf398bb12ecb5c8bb25ef3639359e29ab70735b94acb0c75b8a5bcca35585194acb10e3cd46b73990b0b0a33998e16ea355aec08541c45f65d899a5cbb659e61770b15b42e6ef351b3d1233c2ad825184f906a339c2c42e5e5f92711e7d9cd9ef30de499334f99e4bcab568ab33cb926d4615d0715a47a449b79aed3b0916e678b71362dccf519846399e8585907444c90c29f28c9da2e43992277114fa15a64ec41c2d170d3309259593b80a1c8ba764b95e2e430a3d0e08547a944293b45d2eb949b24439334d93354d5e4cd2b54cc784adc25d22438851435253349a5d72cf65847a7cb710b9291b93b3c4796e9b08549893216a34f888d0c659498da0e9367ae576f7)
(k 8 13 0x1e66b2ec898f383ccc15e9d47c0434dfe34e26079b1e76a52bcff858ff2942751eaf808b1157131965594689b063f1b0d34e98e2dc2ee26cf488bb32c8f11e9f1234791363add362baa2b2c9f28ab7578d3030a3e76cb13b69a264ee175d1365189369a754af71965d8f72ee2e17ebb7f8b716ef70b74d9571f14d5baee26f121642cd3a38a5c2c9390a4dac439b3de627cc93cc5baeccf0d34f873679d4659a64dac4ba2ac672148f09b2acf32ed6e3ccd32ed1e42cf31268faed46890a334cf32790a3fc8f5dac51a26cab32cbb33d5a08fc6d9ea30ad28e3eab051b3e970b216678cf498cf50bcc27ccf479e60774f8775599f4b398c924cf34daed3b09)))
(br 86
(k 9 13 0x2c4a344c4a9462ae26c118e6b82ed82d78c86bc2c639866bc8c26cd749d3767885b1c4ec8c85cdd86c110b30d8e35c8b95985b0d3b2d50bdc5d82eb5cf7618cb30ca30c33a93aaf0a36784f58b1c6789499f0b618c333d96f79b91313a67a8c2c63e96b1c47cd79eaed5624ca72167512b42d4b61a742acc35893918655c9d3ac764c240c394b2d4623e6bc4c35e261af134267ac353844c84a8e5244c6b88524cfe1749351c2666c34e8c7142b732c4d99632e861163d93713137175089b1161d450a7697136bb0dee2530923e297296ba9b1327a8f9fe6b8a1276b2c7c27672d789aac4266624c49b5ca695328d3aa189b0d76f1186558ab15e50b0d3a13ac3079adcab4886baad3a959687d86bb0c8faae1e9d055a749ab3d472d63864b0c3a93afb055a7479a36cf518fb18655847947557d9964f133295e647df69758b1c275462ad2a156a31e61e73d5b91f55a54142c335caa4d53ab187832caab11867995646d3367cd430c46adc8faacaa4e8c33ccab96a55f6bb84847e26af1133ed8665a8c2acc728e3e30d5ea70ab649331338993351c95869d0a39491314389b0cea4ec99cbca32524e86f2adae272ab8fc4e4a0d7409ff1f1573b9576ba4c44d33b2887bed13133339e884ccc7da8626e66899c652b74aaede31d)
(k 8 13 0x40480a4a88a1e9d23e80888a8c24d4628d571b17ef34ecb49794649c7da372d5f8f35387994647a3628df6932bc498c32bd463ed7f2d4eb4c3246497f2b619964451b7d92930c5197e2fd62cb09d5191158bec4b9f62c44b8e6bf94bcd8e32d2f12e93a8c0927325de66594638afc4f51e4f4bf79a9c579460f67512f3b888aaa4ca179996b169c2409949cbda6519865b846da62369351afc89946c32de5231c44d56b70ab639435ba8e3ef1)))))))
(br 120
(br 94
(br 142
(br 101
(k 8 14 0x2ec5d9a651cb781b3428ec32de061869d8790346dfe2545aafc3f93346e6e43cee46d0f4e4ce254b55bb34a385cc427d9a3348dad45aa8e0249c1ae4e9f0cd2553e6721e519dd3b2313a5da3e2ee062fe1e80a5c4e9a65c891276122dc979785baec8d9761fda6ff4a8670fa3fb0d4628c910e29d0fa2dd230907d5192e4883fd1cff24d3ab912e4e8fe995fc54508b924484cf52e2466493d84a5d6a46c5dc2c8d91b5dbfc5d92e0f641a456f034a8fb09f2dd2250c2503039a4e364244bbee6681a74274a124612b55f91b40d0b12620d3a26b674889350c2546cf)
(k 9 14 0x3992ab526c6789f2d65e4e4b50737fa1ea7193579e8973fd9abb202334adaaf3d7fb4c12e9381829527036785f99b3314b0361824e7dca54a8aa4c528a566a75a6266275fe80cd43d99e9513d44dff155d8931f64db3c5293a3fe2a0fe9580b4c4f66a4aa2abb8da6461927918c315b49b4e122eca533e0624ec30a5618c369a4c9392761a74bb7d9090934b90f24d4b2914b01213152628a88a89352c5d7f0b212cf8d84e93148d4ec321e81aec98a470b0b581a16cf9ca8c8aa26216212fb42d26a50fe3c87f29caf948a184c55464bcff12f8a88abed4693147016987907729e264acfc379134987d943130ea3ca55fe9725e8992a3ec8da87130fb33a36a394897a7a790f2a384c5576ad0738586d4984dc2e1e29c98a4e0642c4f61680a2a2349544d561cd271b0bf8594e27e6d4999f035a8ab266fb1ac4cd1b7da4c20c4dccd1b7db3d2e2ad573346b04aaac83335133ac2c44d2e46d138aa4d5e22a456031b3ec07b2d4cd4a2d44a9ec5ca13155385acc41ec795ca131549c2c2524cc05098d84aa6ca527a0f6bf20e869ca4616cf5190320689a66ff051922959cc2c266aa46d6a3fc4dc4ccd9f9b444d2a44ccd19a95859ec80a624069a0f284ccc35c6c8da065855599cbc47e66cd1452d69b137f8b51023c8d29564a5c264f2518218f63187951906912167da6d2acf11b519439e8913fe5e1e4838992f236a344e5228ca1cbc46d33b09033d84c5576b7))
(br 138
(br 127
(k 8 12 0x27d7e534af236935bbec5b95e25e8593ebf0e24049fa6a16b78da6c27b0115f0b5baac8384fa5e899fd82226c12270757b0c5a85a923434e855b04a3a029d3f84f96a6713e9ea5e7f8db2c2b49f89857d2cab838ad0fe45e669f8d849afc80a1c8d9fc46cfe9f65865a0c4d8439fd969f1964dab65ed3098a931b41e6a2dd0799846e333523685ca52a0d38fb2c1d66a2ac6b1e54e5352e2454d5bc6e7a17159693334c44b8b746df7298989aa9b19182988cb3066a23ca126c6912e7da6c24b0883976d2a6a6434c8396e5db4ca65ebb)
(k 9 16 0x285ee84b2cfb1ee41cf751b0c274519f6123dd86bb097658cb938a3182f761c8c203096789f4056e04fa8d7f1b558a2a62b71364c5262dc9f51c6df60b77babc3dd824be66293358d92f25f33a6c25760fb091462e60227e131b15384856aad730717226c9f2b4a68ad4daee132f6983ca12a33dc7d90e424fb518fb50deec10d35fc1c16e0269a563dc50e9b09212932d3355dcbd871705f5d92f56a0e3dd9629421e993f90f439f582214a5087509363dca135a448ca5eba9493c9075790f6093521f297b9f5462367ba1ecb2bc26a5f1fd3e56a1ea35c8c11475fb2c398bf32cb748c6c6188f2fcb765c3c20d6e24e5e4bd86bb0b75285fc1c33e0f4b25e0be33afe0f6346cb1a36b74888397cb74f92f16e9b5d861b061ea3988c316e61bdc55d82838915babc579ee418f741c3d90625a989e4d6b74f8a117d5aa3099466ae9989f7b8a1a62815387f20c9383841a6c2f8f626506915baee2621cbf27c67a0c19d7f470f6a5aec4f91728d771b0a15192953576ad1365183a9fc50bdca361826cce95142284512052a7f034a3d0223c7f3ea8d76c113d9b97e27c938d93721d465d8a317651cd45d8b528656937bb2c7b92957826c83b1a44254d69f518511ec7512a6913639a04999e4418e614bb2d0cf6915dade130b))
(br 150
(k 9 13 0xf731440d3acb09f7b91b07b2fc1d3a44d1b15e55c1d8ad323623651c0c81b2e4e0cb8fc0cfb848a3206c14245197707618a30c351c0c6184ab2c8da9428596c351c1e46cf084b05075d846d465dc1cfb67852d35ee0d397a36fb237070ad4da36186ad7dbdc28d86cf226679454258214f4ac4e0ebb9482ed830914628cbb979298dbec1ada6558af3357634c35ccc9aaed87074e8b728c2ee5e5bc241a55e2ec30d4aa3978a38dbec28caf55893146579acab6993328caf0b7358713fc4d762acaf34c99aed870762c5c276a58da0e26d9e41d8646c84c0c84bdd9630c61b3c658a5619fd8246d0720e60b0c48d362fc7f5093ecb1ee49add9a286c141c2956e8d91383a443598a49866c1c52b058757578c316ecd0c18490766cd441c998fec1668b7304b0c1e2613e5b8fec18494116e83d9662951135ba9a9883dc4e0ec55d883a473914b190b74a89d2144fa969a2ecb94e483c66ca62cc4294c556923296c518ab79c85bb050731577130a6adcf60d6b70fe30d3a45d773560901047418d6b7314316928c9579bcd59e11e3f9026533c4f8cebf19e3598ab752c25470b)
(br 154
(k 9 15 0xd380b2c8d8c316a49d47238085cb2cbb0cb51976c38382ed471b84b3c4f84893f096795646c80a8ccf7d8990a6c6e1266a8c28e12cf276999465799b0715e3dc9509f9993aa38494328c4eccd9ac15d92923680a6480a8c9988d9490980c1c19a4ac25761432b7b83ec2602c16985dc044ccf74054a67a8c9992b699335dc1c6789d0bb26ca196d3b0999887a9c5da8c539495db365250c1dd423ea6cbb7b8bb14b50e1e26e66871764dbdc5d94aa380b0587171768084bccd99b0c8ca02d30137174fb4d334a93347cabc659a4665ebb6082454b4e880d2d56d31a699aee0e24ccf2ac4e9224fb4c948979e8b5264c197869a3d073059abb8d88099f0908d67c6c46c9147d3a48e02d318267a0ebb65bfc7b931335760fe7b8f693192cf212668f767aee3615f1b14b57aac7bb0c20dfe618c313394a0d9abb838999067f04fcce12f721e3dc83578954cdfe2c697a5487bde122bc3da9c22e5b39a7c53a0d9abb09f7b9434bd760f266aec5393ef7ab87bc24669ef293f853b344d94e4fbdc2d9067f9983ed3d4309b7b9290fb1966d5e1ec3608979075f99b1b033a6cc313ecd60c3c849313050766aec143296684d88750b0450b3e12f76593920e6794a29583290fa4294b1909ca7d3a2760287ae430c52d8d3a4e4af30652cd20e9489f2ee3687cc45f8338cac346d4a13a4694243d026513e43b2c399864aaed822ed010fb394a4408fa418adac620eaf019794f9cc5c539498ba6f1b67c25470b)
(k 8 16 0x176b70c37b976c1177073fc1eec1619a62dd070dec15d860b0cd332c8388d60aedff290b7236a3848cf91827da611e975dc6c49889a36975dadccb16e15a5ba46362dc25da62b6531b84b15fe26423e9b84a52b71324e51b5188751d962149485fa6ca324e3755272b50754d9465d97d6f3112a0f749c6d7e27d96424a6c64a1aab2912a28d0f42cc56e7b0751014d946952d56e27c8786b8dadd972313e29c9f32c27d0f40536b74288113ecb202339061ec8ca0d761c48151add2ac1048add760bf489ed5e44d3151823f654a56e7b146cf84b16173d)))))
(br 100
(k 9 15 0x1450d340e5f091ae8090353cfc698d332dfe34c80b2e130710f1866bccd3a18e69c7c619af0310e3d87ba2abd4f231234058e47da6a522644d7623e83a02ab0d75ba5f0315ecb918cf23e16f1f81a6c48e3e4f59eab1334f56e33e3e33e06bb2468088941d762ac9d13a9567b2dfeb5236978274af19cc781afc8fa6640d0f4ec4c8597e4d8cf2fd2657c6c31e0217f3334df634cbf14ec30f64db1e072f4c8bb46c49a5424d772f0fb40d0b4986d27a975d8978090b1564fd771f24c4ec85a3e80aad2b0324242c9389abd122ec85a12691771f24c244899089135d2b0367adc3592a43d1b5590f157014b87fa1655a2455a766240425d569d9187faee9a101426af1b0b78189384cbc4e90b488a9275ff210b78d943276062373d275fe9567b2d6a0956995e639ec6999697186a51566184c956c752c2c25caf2d6262d452b4d2a931866b96a4b9a626c4b91363aacd38f9135792112f4d8d3529296ba5494c4e06a726630e7e1a681cbd1321f23928ab32d6a23cfb1371f32c5587b24c89a36ab9f89b23eab91b5d2a9d56c742bd8627699bfd76425a61fe2bdaeab2127faec4f5fed30a96797e698122ff9eb4d5e858d8bb34cc31a64858634c87b0d3aaf15e52853b4cbb46857b4c358f6c32acbb4ec94578af69885aa485abd8642c9d1fc970fe90abc91b4d5630c122938995e619c42ad862455f0b5dcb60e2d4af1768d061c3e462bc57aedfe4244ee62bb2be173d09110746a16c35d89187985a455f2d5b8ff1f649abc48cb525d56d724640e4a1ee81c8e5a1ec8189f96c8c96c1d524851742c2dd4390a1e295459694b92c8d5ec312f8192d8390789849957073dc83c962e424242af3d957257fb4d5ac5)
(br 103
(br 142
(k 9 14 0x12a5f83eec2bf5ca12cb23e4985c977211febf28d96990d78189315924eaf038d85cc6d2a127093ec46927039789147ca12123fd098d91b7da4c284ba13148a2d7f031ae488bb8f92635e068d1768d8bb22e162669da2d1b7d855cfc535437f9ae8b1599ec6e06206245f72f08b819f6bf849a56e47d0311b49a067323e81a168d9a422c8491624684cf6368d81b5d4640cabc6d2704984a5c25e0208f4eae6065649304f1fd26b91f6132f046c8b81aa5194887fa2c49d269d5cafc464a9358957f880a1622e066b255728d051c6e165648b1575667b1b0a3d8516b98182fe4e8b27b1b7f89749c49cbc99926bf03ec9d26a3849a596b505a98f0330e5e1264bc844ba072f25ec3061c0e5ec71f64ba362751b81afd32242c709dc06431b0e6277214580ee50c8686ab63c2c4bd1625c8b8d845c858efb0c707720c73a1c84bf5590b4bc15244d36621125da1c8517035b92312684c6c9b94d153435ba3f0b15610743858a7cc45f96f438dc0d46a5)
(k 9 14 0x5dc1c424d75d8a161a8c84b04519823046ba8d8630430cd750a8d77291354999624c91b2d722529acb493146939eecb618c32ed1f1225db2dfe991462fc4bd7e8093e1a4b76ba8e3612363d346ba9ac11ee27c935fc6df616e60c24305061224fafd468508360a86161ee3de5e99116639ef0710b968c7508a17bb0491a16a361a945587bc5cff7d89ba8ca1858d72ac959af039287db5d090ae27596ff2130b1567da16a51073fd09559763fd968d9aad435d564cd861f6d70c155bfc41c4b6730b51b0c1af1b559861868dc2d47094686badca72acc30c353880bfcc335d562ae4f6728d89289e9c4835b9ce070910b40e7280b0c46e122134b16f1b81b5d468d949031571b06f2fd2655881a748b61c1c2ad8eb725e8592342d1522e8aa12837d956c111f9184fc1c94a6b0940480b5e361074d494495225360246daf29818a6c0c5365a6985a8d4ac5))
(br 97
(br 142
(k 9 15 0x49a64978b94a57e17f0f4dc7f8ea4d61f274cb2c3ec94c0d015193340c9493b1392828666ff3ec9087997c0c578d781c4cea4bd0f25e90bfc4e54e5da5f031764e8a7142bb3ac4c3ac2e7e4cc28e4a2655ea7026e7b0353a0244e16759187dc8457c4c24c57a66421ae8b05d37aec2cabcc78990b42547430d313251c05094985dca440c25432f0a9264fe1fcaf90946cb8aab442c22546bb508cb4e929252655690307fa1f2945d4281aec48cca212a125284c0e4aa332cb74690320650c9340e7e91ab45795acb3a84fe1765112af2669f863aec448f691a9e5f032465b844c2d5ecb1fe7d88985cd4284af9fa462ecaf32e1e4cc9fca607254cb34518a12bd8e2bc7da168ba4c29d0b5794255d3349b36120895198f0b12926616a113185c0c898cd2466b80863a6463ca444d8e9088951d3616af5b85f99b092124253b03095b35fe8790f8982759b3f81ca481c064a48cfb15a1469a94932286a31a651a3e1228cc780894a8cd37da4c69894c258ea113615284d360214663a4c9d0de5f9f68994c0e5ea5)
(br 102
(k 9 14 0x28c4b58ab730429af792a6456a5e2ed824acbb838b715e2eda7070af285762d936c1ab90f21e9b1a687aec5ba474b92891136ad20ebb96ca499849b4d0f28aaf9484788f92abe021a707494d640496942f74d87bcb480d35f6a50992127da8d123dcfb5287514f3314f0f136f721ebb6080d6a769a672b14269aee0f35132808a52664a29c84895c958a12146656af80a942ee324cd3d92a669a49d1741c20e60c2666a712b83b144c899c5d8283aee6a116ad0ad4e8c753a142b6b695a4c26469ab526132c753a8451d3989880a735b9183dab4c1a589ecfc60d2e56af1253065624a29c93a69ec49a2d5b0304cd355a5b92b0993069713579332b44fe4a9908f469334d53307305421322256f4d30606bb2061323aa755ecb94bfc28d8a464206b718319a6a142269b2d4c94b55d2d15a50d0f2b67a10f5ba64a1ab44e95e5694ec13ad948199683d542ed032bd6e40d2d5183bc1d3d1d55ac59490913b190518ff2f41eb21823148951a7cada6c5c20e825949daca64a1a0220e831079ba86adaaca54a14e5da2450a944e51252a8c18aa3968c70a77b98e20d769925aaba8d4220494a94a30892ed425fa655f071ee5190710f4c8ea8957b2c28e5a6585b28c94d0d5e4a45da34a550b066b0b)
(k 9 16 0x4044f501a094aff123295468985094b4b7b834e66a2d34509ae9d7fca485885216a38388560887a146b90a92a8cc1085838a1608f73fd9675949574b54d1269695f352469a9574295e41d262bca3075a3bdc07f98d0e6b0f65c2c499764955e122af65bfd32176459a693216485feaf0fe57b2c858a12bccb7f8cb5cd344247f29e960a184d3484c2d462744cd57b6943246cb0b8987dd350b7b8ff21d131223ebdd323fcfb19693a8a84a1c10ea12be9e91c4ca19f685bdceb2956820cd64d9f64ac9b3ed2657a744995e28cf794ab4839f6494fb7bcb43f9076987dc855e52c9b2ac5bbed4650c9b0b757bedef4d07d1acd73ee42899a65f8aa9aed3484bf0c745c4cfb49827cd7a695ad329a56b1d423ecbf1294968e484fb56c4d5eff10f2ad4645cab608af15e9d4b5322272d0a35cab68216e1475583a144bc57afca3aaa6489a1ec115e7b87f24d46ad94860a0e5ba2c2160e5b982f710929230657133ab1c3dd824856eaf0ca58cfa426aaa315e2bdee24d46ada6c2d4b150f73fe4a246a32dc51bdc699335dc1c5b92341c41eb2692728951c2e5a43d090fb4489ca2616a30a15d95e9693343d3a2ac90a2e85aec5597655d2d85a8d1b079a8539565d8489f55e15f1321cbf4ec1c57adc45a5a29c7f4e9a648d0757887c2d0722a83abd0ead29a2de7a2471321d5a751761a6a714ebb83896a856e25b0712389b4d5a297251f62ee0f2d2069a90796c2d468d9487f40c56a0ed320e17f2b2ae4aaf0ad6982fe5655c1c7dadcad57883cb4bf52c57aac296ad9ef2f96bed471715e4b56e4a55a4a4ab94d4a55f152821c6b255a5211a694069a4255b2d51c2d4ac5)))
(br 127
(br 82
(k 8 14 0xc7559a7071a6c105fc6d13558d731cbf47c558c756ca6061132fcf627e362b4d755b15a72515a2fc99a5e94b1c63a4e1618ea12bc2457f1b18e31d5a46daf1318e4189d4895b0b558af0d78997ec1099b1cb1883a5abe9ab70d7898af12e935fc6df627441cc1b29132fcf697d3406b83d2d7e831829f05c9fcc760b5c0f67dca48fcbd8e5c857ca58a4845ccbd26ad69c548d88f86ba4e5325819357d85791b49ca44d63660c7c1ec6bc6e4a0a14fb06121ac7b94b15a6cd25e2bd9a11f69ae42ae2609b49b4e5ec70938d9a6535434cd0b81afd3224c1fd2149b4ccd15e40ca14d9a640d2144d56c7568c718f1f2468991f7d8ab85abc5594e19a5fd342fe86ab85c0d6f1d)
(k 9 14 0x182405968d08fa7abb23f01a08950d33058f1394ab418265ca42fd5e65a653a32c65d04499972956c5434e4a34c5d9ae5ac6c84c1c4697ec19a86bcf434cbb9ec948094d3a8af24c690d28d5dc1c44cbf3a976c122643ab652c517e265962ec49cc790b2d6a2d440e7a1431b9091f2846bd5c6bc6e26bb2069090b47d2945626c71a663b2d5b1d08502dcf577256688dc048f8bb46e02ad09348973150c75587324444e4a695db149c89fa7a895d9328088baec9992b368229c57a4c15f13a6aec3ed76126cb4c8fb424eb1508d31c568ad9eabd2631c972bd561223aab4578d22bd1225d5a48cf4348e6495228d5db148da7e2aa46a9c35e9a9381899132af65885a0c5b226972422d85b25e7a75264819328d5db36522bccb15e44d8f0b29c46e2a1ed5e44d2e9326697a2640ca11ae819426d9f91f27a3ee4224d1f28626752652e3ec8f9973d253138aaec81830855c6e7a6d25c3ec7da7a6984c55261b489a7a4fe3225e12810fb8aa7a695d92115e8c953131168cafcea2ed0b11a34c84558af408d2950938d90b81afd12b50535068957943044ad69aa78191b3ec8d8359d67e0d67d9d43ed12b5a6c2d2631d030b58d8b5a6a242068d9d61680c8d963ec579398fa5c4992e4cd254c8895ad344c90b44d5e426073f5db363ab7))
(k 9 16 0x60c24183094a95aaf9485dc4c2b5390a383ca5221464050ec184a345788713b80ca5162bc56b1d5615594c2546a596b144497243d1b808919d4909031573594e17c8349c650b4d4c8912b4879269914e49a3420cad43c41aeeca05b499465d8af28cd76540881b051a9513948a4227ebb2bc8fb06ae32e1e40498a450fba881a1f31aa9d45688d2b4af5d8af2b52643d46c5948b90c728d1295146c50ad4288f90135d95554a8ad62860a549cb151b291064989f2ae8344923304890a35550656977294aa64113211329131d1626663c05364a45368e4a6028922ea6a52c551a965acd2261222bd552ae7584ab652084a0d47572b431e9aa110a3dc912694d84a272d226af52c5440caf1721ed5f2118e57c4cea1d43a9b426d8e57c8d2a32c2ed9657cf424d332114257c4e2a12227e45a6445ab4da1f6ad3d8af22c45a44498935383395f3daba651224465a069912222c935691b1273f4c9b4499227baa9d49ca6215e811a51226244a0469949318b8c746caf22c931032be868fcfc46c8b24e768fa0665cc5233a91b55ca089353a469f9b46588b28cc75d68224d4e4feae894ca559a24ccb42411aa724c569d59a0e4a69a4117133355a754d9b457884cf4ea1573d157413891b26c3aabc15e811a67b09a68659269b146668cd44d3d57a041ae7a2bc5c67a93669d672895a881903948af40d328b2062be2e1ad32a310f40d1611695226892026b6388fa06895191348428d066b2427557aac40c8bad53640cb52bd5608f4315e6b51c6c398cd8188999b3b26266c0d162d48b11689aad8e31cb520c89aad5e106af1133b855d0cfb57a068951d354b1d))))))
(br 132
(br 142
(br 103
(br 90
(k 9 18 0x6384ecd2889cc90a4e36ab12e4988b5b84ad334ed06b7638730ff19c975ba4e36fb05ec6d1108d4185b1742eae5272f0fb4cdaeb14791120e46df7210d77d883468fb49cbd5a4bcb146c95aaa969f7632564e5f68d8fb46e5e23c9758d4c23cd73ee5e1aefb908a158ccd6ebb15607daac938da0f211272f568a39aefb1767dcbc8388db5df6b1478c71422345d05b6bac51e2c52ebb0fb8d8c70ba5f9f4639a6762fdfe39a4c2c51e0fac98d85fd55fe8b0c53ee42ab5bc0c938ff14a588d33b3ed2e1a4fb0d258ced8e53cff17e888b11ccc75b88f2754b3b42e0609731d3797a425f92f484bf2d89731cd73b12163835cfd334ba4e16ebf81cac5b8a91cc4bd8e39974bf9bc6c2fd2e25e36fb4986b1265292d3ed372ecbc359426b85d35ca19b94d46cc77dc848896e1a4a1528a17fac5161ac7fac45088f97cb49d92ebf0bd99a5efb5dbcc3ee3693881a94b91f71b0932368b54a4e8185bbed765d97839a7491122508fb449a42753799a06a520624e366b09d418b7488fb4dca12949d458bb49d265d90824d3a236734baf44dc1ce7b1b4b9a49390613a7d13a8313b9389ea6f4d1f761998918d9cd2ea55f88b05da0d3a1e6ff1929d459333ec93cdd1e7d07fc0d2745a9562cb08f24a9d8ca5a24c6908e49cce2c27323d2ea56592756cbb7986baec52b2c9fa4eab818969cc9c96eab2ae8aa725293355c44adce737858a50fa9282ca4d6e732aaafaaeb185b92d52156694b8a193825aa51549d4a1a5250fa44adce6454a16bcde36a3)
(k 9 14 0x2fc90a3264890a4df651ab4518b128c51b2d2e484a355992156b77d8a2a6648b2c6596eab12965a362dd56a35fa949d9e646cab5189322d9217f112b4a3968972b5f6c525a32df62342851a34c842851a5151534a8c2ac928f3a29a54605b4792f0309a96e5b4793b33156a358c644556e444ea5165e234514d26512f889d64248465ccd62fb5683ca3c9d142a3142488f2c913a4bd2548823cf24eac68a49479d15471908f2b4b73c945978cb28e8f58bed7abb1465884dd42c30d65092ef31f62ac99a06fb5bc843ec97798a13ed86b12068591b4b885a067d55a8d4a3cca32ac799562230b51cb42c56e2728b79bed8a256c31772d0a5618a579c64c92aa3ce6e5549485d4ea84c596888cdc81d3c5b9e73b7dc843e823c8350b0e6e0a1274ca23caabb1064788f20d42c38c9030c39bc4441cec40cfa61ce5f6b106f20d4240cf31430b968bb3cd0324a9a94b0b8ca8d5ac7))
(br 82
(br 105
(k 9 15 0x19aff25a88b0c9d8819224bcbccd5686392f2f888fb5189e94697334c90ce93bfd96334a1032e7b558d91b32df6ff08e92a0ec315a41ccb359072a52ac90a35c89ba3ca106b909475563895a767340c50a76973357ef394888a8465a5e32d7e46c5ab2d9aff0a156a2283b0e2a931292373d47d5a4f52f47866a5f1f0d64f5568f25707618818bf50a77290aa91eb549cf5e6a723e7d97a07b47b0c7dbfc4b916c956a4a19a4f51eff12f17b3d47b263646ca28fe63cbc30c4bbfc4baaeb7212fca3888649ff1b1216488b1cc66a3d872b8384997b3d1579bc1c1fca731ca33093d2fce644493548934dd0766d6de6c518e0b946cc71f8c7a3d34a395a65ca52632ca6c6d3e12e63ab493b2e7612ead10649b2e2e2bc8194e63ab493a6f110af22e57076189741c4f8c9285364a5174b9033ed16ad09f31cea8b89322e52cb7f92b4ec498ff370cba28aba8463b2e6e9dca449d3e19a9340cfe24d035392f3d14e6392e26e3353baa9f69318ecb26ea1a6ccde6b1)
(br 99
(k 9 14 0x47c7dc544991b12b0312aad55b2426cab81943256934659612a5899aad266b724ea1b2df6ff1625193b65892c3c51bec65afcc9948932d50f19639becea2dc2867340d5a0e74340d6e65c84bf0d644a8d570b15f99a3e8590b878afcad0b162ad09bca616b750881c1c58a5e8f20294830a2d62ad64881a23210a190ab41de16a35592d2dc8ac45f6c301ed7ecd9684ecf6bf9b8ba2aca35683dc3cfb03bb3526bf07328d2665a5c56a4b3f26e1ac7b32d7e08b65ac5f74d9992b50c7fccc839963dcec5585f9ceaa1ee762fd9611655d5ccb50cdc658d64b87b32c658f73b5f94355cb496a7665c3c96a762c596fb9484ad9b2d23266b2c24e5d335261bc9765ad425a5d9093751aac658aac0e4a32c62aaa93093aaa5aa366afc2dcad977a7a9acd96829ecda6ccd96fb808a12fca18bf43e7e28c8b146669ce6f771f65a9422427355adc55d0fa19579b854a54bf26ecd9d93b4de9a254a32fc9b8a124eaacd9f9be16f3)
(br 87
(k 8 14 0x81c1c8b93785a8c4b96a2330b216b551881ad40cd7fd36668316aa37d88590b81a5450d0385c841ae16a355adc2671722e45e425fa744ea2eb16483ee2a1ce3f5324e2aabf2d4c9abd0c8aa3f037f90f324398ff19a9f419473716a11e399d506b70e6518a945507172ae2552139a0651aae16cb10b8c89bb150b216b732c94a1e9bc8487ac456a0e4dc9ba2596cd5085689d65c8483996b16482528b9ce5707216a3039d6e56456868594d4a4398ef1799b2d7e21e9bc445fa0707115ab88ad5d0fa18908731ae7a3bd5e1681b2c8794781a16a35581475b65c9df6c3)
(k 9 14 0x25d56c90cb6488b1fc3fa8d567db0c518b18c9117dadc1fd5625c5d13667799331fe4d99c97659330d662bcd0b5181ce5a895bafc42d4614f33404a909d2c49399a029707fa36bbd554e4ee0f03799151154592efb039c2e42ab21643d4e27a99a5d62f311f45512588f32f444aae16a30a34484dafd4e3fcfb58c0d6e3cd0b081a3d3a2429e9e72749974559034f51e5b849af4b7202f34846489d79cf52e6b06722a734490326c974e88b9ff2723679a5d26bf12549a8c878ff4594622ca38a8ff938f32de06b165ad426e8dc2d4628c8d9fe38a5c40ca1949fc338fe39946890998e2773991b4dd460e67109228ce7294ba4c28c938593612755358977da740ef3343ce63f885cdc3291b1b51b15e623e2d57a4a4bd51c2c51bec7f96a5f9f70312d3592d1ff5525a7dd366606b3ed4645a049b8c5879ce16f35b85184b8e73799d347d93e43ca3146bf1469f5e9030895a9cd6f0b094a4d2e818fb2fc2ab298093a979990b12e47ca61ef314209345c9df640d7e22c935abfd962528b1333cd173707399947190b732e0649c6588119485d0e5b2921665cdd46bf1e68184bd4732a3d3751bec4d8f3859f665c3d86cd))))
(br 138
(k 9 16 0x2d45d9a65ac445a9a6ad1a65ab2c83996bf1962d4af9b90732c4ba6e3c933aa93750ab5a62b4698b531d571124e50d8ecb7d899b2c56855abcc788849a66b5266af31d9633457b1cb52ad47371ae28d8efb85ac446d6a668931335ab2c6688bac4751123ab2c368e63a8aaadeaf8ba4cab1128b956a35ac2e6e18a1a56a55c0c117375a8b55197e26f4d204bf66c2e5a2bcc72ec2ecf33d0a163ac4578b163b1442cc73fece081a04b157a4c2bd0228cd2892361a5fe6311e4d89340c49abd1240d2e750d62e8af4089734aae7ab50b1498408d2b544933318c74cc999e44492eb53ab35f6b722297857b2ca35590b162cb5f89ba4ea37d851aac578a369ac58a4dc4dd02a3116b125aab0753c9460ca50b1d62fb097a2ca14092f3a822c6d49d547928562d3568a31392aa32d3563370a151afc4cd5a51b4c6596e08128cdd46272ad2dd8efb66b0c5692f3351e5189323d6a162ad23ca35085baac186a30ff24ec2cb50b344451e5184b8ab479d55a1b5330ff2c55a65a227f0fe49a8d42d30449494f5270b5b90b5188f6989516224d4624cab888aba69f596b59b8b7176ad176698b751c4432cb74a9a66686725cb751a8411eff6580d2899ed356e4d425d462bcd725d1e13657a256f3d88ad5f62bccb15a267535baec659330b7b0ad576102a169cbc6596ebf035a057e0d2bb34cbf508cb2ec1fc9f6597f0bb390b5ba8c448c305fa05865d9f685a8c18526cb12e5d946b74ab365abd)
(br 131
(k 9 15 0xaf40c19ac395b4c324c334e5614596af48c847cb556515a6c332606bb1a60b1508cb87a5ac713b87aec4a94658b4de610350d772d43c5d92658b4d86162d3163251036388f69a559243c81cb4c909d87f81a54a3968c387aec478978bf49a44c350b4d7a32c65c3c50b4c285a6bd21e96adc4b5374a937928af40c31d761ecbb40962a132eaac366ca42ecc39686393b51576f38c8b11868f69840d56c734d9234ccb0aac0d5624d032ab3b5d9a64ed96c913f50d5650d3f4ec735b8bf24e5d9f4b905d909465f9cd262c596f35a8cb34c5b96a5f9a6f317e28c8d2548f69b0d9a40c6199651b344a99a518a38c992bb1625f94623d9ad30af336c2206af3364ab55ec04192af558b72f42fd225a8b7908bf48636c95d8ab07b2dd762fc2bd6ea3c8556c98193716e5dad458946ab19b0f0ab8181748d63aace6518ab23576bf798a343cbb0c95d890aac458e6bf57caca39565f81ed23292ad9303618b11262c4a3559febd1fe16b2b46d264bcf62c52155b2497a8e26f2111e39a44478e74595b0c4be8a4ac3d9575b9bbcda6c5)
(br 75
(k 9 14 0x4445d87b26c9cca5a6ad090962c58888db4c498d288c8469ac55aab1f64983c9d48c91a34a55762ed623ed9a0ff5d9d4ab081bfd7699866bfe3f4d5a81cc7555c458ab70b7518b728d1943d765148da8da643ca6b34d3133a6ad59629ad31195d8b169ab423e99ad5f6b77f8bb16251b4c1461f4d73cc3d764ec35d6275315a616e519970f176fb5acf47d83c9d4b1146c569c7e22bd16a24caf628ad0b55898ab78185ea765595ec50ab4a98a5aa3c2458a2acbd5356ab75d88f1425e8b148622c50f2588a713b8fac52a2c49d9572162ab5a62f42dc9f1a5769506b2ad3a1f47180ad596c91a60d25bc058e4b4cb5d89f589332669ba76a6c0487933a6899c64fb2765149d4dc3eb6bb5e8cb35c56c0450aec7d895cb4bb4aadc6587da1f3d5d92d80af47d8772ca6b97669996aab1668bd2769392f45d1b43eb69faec7d8bb6687fafc9f91eb72ad363fd1b2adaeb11762327da7a7faec9d5e89b35c93588b72b67e2dcb14b45f963371265b962fba6ccc408bf2b52617e4cdae495e99616f03126ad9fc056af3)
(br 68
(k 9 13 0x2fc1e56efb1457daec31cbb799861864cde6a105e8d30b96a557e0a3618c718e51a356e957db3424ccb28e6e4dcff5587daec1f6bb40e3e99866cde16cb5e828daf37058b2e6e2c5f73325a156d72fca331e6f0b7993347c8fa930b1e68da6655c26d9a39dbe1737137858af40c33aed7a4f4cd0699eaedfefb5bad42fcab4458630c2fcab628ab5ac2d6e2f45aadc5a98aab798314b55bc2c5f9252dd1162850c959ac315618aa166849adc28e22d74cd01066a6c735bc2d6af39b8519115e88fa5428e7288ad42427355b156f0b0cd2f64a18ab744616c30548a339c2d6e30c85add9a42d8e186c70cd314e290add76f387cfc8899628c7db34518abcdd0f3fd96b55885a99a8f0fb43e22bb1f6878fb5d819d9b1b21655c3c559272722ebb5ab2d7a0ab88b1465b340b12fa5d55c458a284cb66cdc19b276592733546fb6189caac2561e31d8abb26e3157e2eca331df613ec587b345f93711f0f658a75d85f99663947371370f588bb31c65a230f55ad5e75b)
(k 9 14 0x79adc588753ce1ec3186c9216799461928c98562ab0b7a28ab2fe4abd17a2321d6ab0b5b863ac50f2fde62c4bf08d2849585c3d86cd21614e3fd630313749937588b19d84dd273d5e866a069b22ceb0b5b8a310b3aadd5607d126cd58b1c58956d71379e8cd3a8934cd0b58adde6b50c93c8c3518c740cbb5885dc646198efb0791b562d33a8818c728e17193242ee5e518c335d62d39290b404649626d09b81a74126c92c4dad3232968ab4eaec23ed3618cb34c818d331e3ec364aa52a16eab324bf3ec444f251a528083a92a4f24a611af0358b4c998956488fd16322565abb5e8fb34c18efb34d62f30f332e66c31863cd0b5882f4b7ab98f0b8c88d2857e2f435ccab169c944cdf60b17998755699d45f9762663fbcc46d7e69a8d7a40c24e36bf216fb5b8d33ed3717e69a6f3361a559a0d787aec639524aa060eb0f5dadc9b8758c863bce1ec314e4f5215b9ae176f30e60d32d5dc846ba3e5dac58eab0c761956c90c3878b7559925f85ba8d2f464888955bb24539ae478b7519621dca72dcd74ac3d76bd1ae4e511618bb5ba6e2dcf34446194642c88bcd8f375588da230b30c63bcd7e206273291424eaad86af04ae435529e222f4ab5baed92c52165e850d2a21e75aa98b0b5b937267192fc2f64b0f618d74dc63c3cbf79b367e7b)))))))
(br 94
(br 121
(br 102
(k 8 12 0x236d33ec699f6aca547f812eff69c9d0f46d9430cb77d8ff4dd1b5f9a6a50975d93926693d366e07da5d77277f82ee972c69afb0894d92ed78dad480887a25019b899d3565087a0d8642d7ea54ecb427e1e43d866b85d21e8d8977da157e11f0f0977d84fb4e2eff2671b5d8b9147370b56bc6e173506bc2c32cc3839af334e85dd2d6a41cff46d7e20c5dc1d1b87899a25074051b14252a0eff6985ac042de064d61e1b48351c2cac90114a9d18669996b111e30cfe698b739a24989a62c5427ba6cce6f25)
(br 105
(k 8 12 0x61c1ca3cc48d93398b5c1123fbfe5e21f459688912f43d1258cc43f91f07928ada24c125c23ca17fc1c41d1f2d0ce3b8f623e0f259994716246cff4f9568930448a5e7abb29a9d8972ac4b98283a54bf22e9387f9ba8e6a35c28d1f0792c048d8bf2c6220bb338f64bd1ea105b429763da7c47a36a3147a5a7aab9889793745cc99e9fc106671ee6ebf0c293a8d4a28cff0a15d9468f1353c9464b5253faae0ec5)
(k 9 17 0x28c29d3e449cc41e0243d1285236216663fe02971128087340c4da5d3b2d073296861cd432529a9e851c960222525039c96068dd3616b70979784bcbe025890f26f0329616cb0b14d9562ac5b9572d4489d24f014b4274d658cf52ed70fe46c42afc6b4b91b399194dd0b46d462844192647c0c284cb13afb5f8d6971273597e7315b3594285a8e5a1427f0b723d0649c0c47a8c8590b4790b46cd67313713e9da5b5e4acf09f28d9e42ccf0a167a8e6e0d66b94e35e0252c4f6366b67a5c2853a4dd1b67a8e3242c2ad4e85b0e1e09f659867f28cab0a355c044d92e4f8a19f70f2858627dae9d04ea5e26216b728546cf96b04889f629d9221697a3ca722627ca6a34fa34a5c44d2e93b3c468d24ec1c8da5e46c3daae96c9236226979ac951568da8d82678b3ced2f4b9130774e9ff4b8389d16c489369799c6421499d364e25f476792f1ff274bbec30507b788ca54a344c4654733a293d42e370f9a90711ecf0ab48883a44f61131ad22a114589a5e9b67b241924ea460e0519cd6a8f09b4ea859f1909d1630b4494783c3e4a25d252b288992c522e564c9979174d8e6b50fb568fb2d5464d9860c33ca2464b148783cc3e228bcf51e43d1739d144792745ec22b3079298243d2745ce606f50a1e8f6190f45c974da74a3830525348f643d2561d1eb241c5bc2e9651c316b651e870f22e85ade7a4f50b89aae5abb)))
(br 133
(br 138
(k 9 16 0x3346b91e10247a4d6eaf0ae5b8917faec274cf9ba8c658659fd8232d9a59ca9bdd2f0ae6b92f52cce5bccc94a442551e45d0244ccd2b9fd761028f33c872dc5ba0d4632ccd266c126648aeca38c8cf30ccb1ee65986c118627d96cd16e5855b9ca8e6ea12063f86ba3c47b0452d06227576b849c6522b7578d7122b70915bc65764b5472af1715f370f248976b751aac658b7669822dccb4891129620e66b7578b7129a1a4411ec16b94d5bccd7619c8726e50bdc7b976b751bec24d961ee3fb2d9a46c889ed5e4943de6f471ee9f51afc498d74d97625ea5b5c932ee3607dccca5c0d3655b5c54d1b8c8f77d93319e83a5aed1e10e3fcd29b2ad821037fa3614d9bb34e69b0813fcb8c6e320e70319aaf9b8f77da4c478e63ed4b7fa36bb2c61ae6b40c35abcbba5a26ab5b93726f1b29a1cc835ba6f0311ef725a7daed9616f3726e55a0c55a3616c671a4679ce6e9f23655aed46b5)
(br 146
(k 9 13 0x2ecab176b50cb6696a57afc6695e5d94625abb5084eb5c96aed5646caf202a35f9ec2c4ab6b851d961e07381a1eb721ecb4493728cb52fc5b98653d964a5470f6687b062a84a3274ab3dcb453a8e5b8399af433dc3d77310a35f8518612456eab2d28794628d8abf3255e1970f2845b8a7c3d9646d3751afd9a28c7ba063994b40d5651adc6694629a87819ee5261ecb5aa9430c9b5097e4dd462745194241c642856ec95d8f71cc43c0c479060836b8e68fa5aec9690146e964e439c066ea35ab3c30ca3478bb0b636a6dae28cbb176295468f13a27502d7418831cca30bb4ecb46b99e4e5961ee671cd8651cdd421a4671ac731069b83fa3c7327469a5b5c26f03439eecb103419474e501a589ca02cf9ba8d6a23f031ac2bd6e2dcaf43d2d1307f9b96ea3558308d2872049491e40adccb2ecab0d732cbb4a99a8314b32840a5219e234b4394310ea17b9374a59ac314e102b73089d6689f5da8e1ec1)
(k 9 15 0x29420d8211b655b94b0f09b15ea55b9964dd46fb0f621e4a546b732d1b428a321ecb46d1952afc5d9461fe1465dd2e3624c39a266f4d5b88921e20506a565ad415b87c44790f652b255e5db144cd0f5b93e266cf2b49f5d888a255e172949eccf518bb21e4f93327d7657adc5f99e2e56ea3b28bf27465835a8d6ecd13ab28b79487335e22274aba6aec43d5e2ed962ec3ed0655abd6e894a82ad6e1ec4197e2dd568988abc55a22444f6bb2225b8b7177113d99ea362849adc21d3acb1762065da3c669cc39cdc88a9aab5b9531275b534819771165a245d89d658b72733751b3d6a08366afc57ab4418ab5356a29aab578ab4a433455986034d51adc879923dd035a9034cd0f668cd43d46cb1465a9610da51a1ec557c454a05bd95368d19a88839a6c9f5ba0c2a6bba38a3176a11770f8883395e8328c20d0247aed6e9508f519421fc51b3c6190343d969d418af28caba1e7f55a941cc9d2dd3626c81a1d960739bb3c67a754621c28cd6b755ad5832d10f61887b5ccf5a8b543c61a3ca518aab8fe879ed5e19e3dcc93dda4478ce67ad4478f70f5d8931cc49a14af3345aa3223c6b9ee1ebb8d855a3250e1e123193ed9ebb5689319ec321e731ee8790f1ccf75287367ad48d8bf7b841a9452a7e1ecd0fb448f767aed962ad1943c7b99abf1065590f09d42bdd7e2156a2fc8366a940e71b5aa5a4e51b8c8b54066ecf518cf30c99aeca313324576274cd51a0c4a546227295d83aaeca38c8cb0e6c328e6ea110646ce626e73518f728d96b5296898bb1012766e2ee2f7d28546ab2363dccd659335d89532c2baec65b350614e4faed4619c8f284a58751952a1435766a0ca5946ab61c3d8335)))
(br 127
(k 9 16 0x2dc4d91e33c489066bc556f031ae33cd78d849c6d6efb27a20e964553d3989b1fc2c4ce9319e4a97e738d91f33c15c67a1e731581b2c15664ade061924ce2ab77d8ab256bf3ed86af06bad62a558ab25ea5ad48ac0d964658630df6c116e22a46d1549addf641c50b04fb61893126b517e7d833a4d6b1b40d96cd1155b99639841e6a9ecad0614cb79992564897b04cb41c9ec6c2e69ed4cb14be37152368392f6084eac59f2522a12f3520e4bd356acd8c85ba226792f535114bcf4214cf19a31926978d8cf16ad70b65aa5e2265cd432e4e16f53162938d89e99a3cadc318631ad6e6bc6e67157daec29a64c6c648b5a68c988a3c52ab452b2e7a12ebb4ecfb1766bc6c4bd7627abb19a9e96e368f18a2ed2a978694dd623154aad2528094acb18a5d8b5808bb998bb8dc1c4652a6682d50f4b80b066a13e5da028f202cb13e35c9f2ed624792965cc41ac953363e62a942543f93ecd5d899b3602c111e2c637079285dcbc4f976cb1271af1b4fa145a51e80897a3dae2c55a6d11e4bd5a658b118247a0eab0339e53e58b2c10eb19c9ac41ccb8baee9627d0701f492bb22a5e364f488cdd1b7dd142ee5e4dd962c52f8d88f1628526e9799b6913e4795a7911e0d7076093941c9ca1d96a1a59fc4b9ae1acbb8389e96997944a993e7911f4965e66a851e1e497962a15684b91e4394b3fa8583330fb4983ed2b1b4f9361365dd4c93a4a88a7c19cd74d89b1f5772f478874bcab27d8223c8727a9ac04bb65ad62ad3)
(br 139
(br 138
(k 8 12 0x33602cb196c3139405461471b2c34d0b0a7ce7115d843a3c43a74446a673162ab65ad45195e16b3365839926ab09f5a942a38dcdc4faa629a9f29a94cbe664cc5da5288d4d96019d8283aee66a161cb42855a0fe81609295d8b96594925f5312e57c1c4bd42ad1364b90e6193e55b04a9b2e561829b28c609468707f1ac9b97946c313e21d9673136518a325680b2d0e28d86b91828387f1ad4647c809ad96aba58a9abe5b13e49cdc809422ac9f6bd3636d3)
(k 9 16 0x8792946da62dccb1965ba5cc14a887b2cbf18227d968db4d4a2dc2ee9a9bb2ca6c6d6a30ca308d8891b23cb764aec55a36d362cf4569823dd6e2dcc1558a5957395190713e07387cf6a71113e254b55b89f8395911226d3b4d4a65f3312f25ecf568ab4bd82274ab15729838932a681274ab5195329aab5bc4d7629b3304bd64cd2ee669f0cf09d6498266ccd2e518a32d495a5c4bb25ee2844ea5c4888567b244493ab55dd4d96256cb1365589f65a2441cc1a2956bb11225ecb52bdc176ad28ccb4b9828395352ca42ad462ae0ec569843d02a3927290d3266bb83888902bb60a545199641d5e41da621e9d33d8214689a5ec12670744577451428799a3dda6a50d32ee0e256af156d306744aee22c561cb4569821ee9b1292759f4b19f1b5195613ec141c67a0e6090752c5698251bde2625c8c93f070a1518a32c51ecf13ec199d1441ca389a1e64ca4304a5a8e26ab13d518a3878951ac256869ea3d931b5d8cf2369321e3250f5d9ef4321e7b8bb33e36a30cf4d85ca5d0e274cd21e64aed3e232cf58ccd9613f1b0875893ecb0b127cfe4c4c58d8f72c4c519d2f46d5a2ad1b519011ef2f27d969713e97a944052e518cb438b7b2c57cad1b4988d15ab155c1c558cb28c9b27dee2369f2ad76c1698af2ec4fb4ccb15a1eed388996a514628d195db3c2ad5e465762ed2b69c1c5d92b32cbb878bb2565dc3d1a1cc9d4a5375085093ebb699432874b28c5d9471355b058735))
(br 136
(br 105
(k 9 13 0x1f6852944296abb09793e972a89708f4fa2507428895a864cbcc327c4f99287cf54af70855f91b518ab946970ad558896188549ca443cf6146c324c2b4c2ab83d1d6241d1310758945979452d6274721f3d5d8cb23c9324e9f226938fb9bb0c3eea626cfb35e6f2f7bcd48988f2ad1220eab58860b5e7a3049314d3dac42d5275da1e52d0f4dd3e898f8c335c9d9cc978bb1829f9da3dee35c58a1c21e569ae6d58aac2c4da3dd0a43cbb44b0c4c67695a4e532511b3d94604958a4c9790e9710e61a8c46c448f737ada7d0a0a128cab36cc430d1e1b557079284fa245593e51a1e2ac23d0e39a1435d566dada341b44fa152e11e4bd2e6d52b267a10e6d03dd3e851ee7b28e6e651373d9cc1866d5088744a3c478f644d46ab96b145a9ee518a3588f613721e964de7b5315e4b90e6bac5561cc51e9652cf74dea71f49c2a6794787d55cac28d27a9c6d3e147370f79bda44acfe52cf7369472d12bbe89ba968f929e46088f3c8da51a858611b4fc9c23cb5339ee1ef3951cf61fc673dd3e9b236d717e3f87f5c8a31466d0daa11267947b0ca2a8e2c34706798ce696284b595a1e5f15)
(k 9 15 0x931927b7db3c7da1ec3067a5f3564a1ecb19644cc315acb9697e878c325e51e5a8aa7c295870f7da8c8987badcbf16e3dcf6c981862a2ab722a2758a7b27cb15587b1156baac9f12d6287928c9f1ef538aaddf622a62cb412656bf0c594a3f0f15a958f787bed86af20623e8a9ef2f146cf27d9628cf76191f1471555827d96618619fca355c545191340d2ecf9688f88d9e9eec387881b3c7b947157db046789f2ae2a28c5baae260cf419af3d1561372f419af158191f0d796bdc4f94b40d06cf10346e7aa59ee589ae28cf726e5b9af1b4fc55f6081cf54b5bc54f712710f038a89740cf73a8f712746d26cf64cbc55855c550e28d9eb165ad4514b12dc9f2acfa16e8da4e9f33ce60b70f73e9ee2697d1433e7ab50f615e83a7ccf1561e55e399ee6a33e4b4b6492b4bc2845ba5e86f713d09b4bcbc4d91e4bbde0641c35adc20461a74f6f789d144ed2e4bd135091341d567f08f2ac9b156c3818c3274ab89a8c54d6e16f53478a9add562753616f2b398ab6bad65a11e891af2f08fa39aeab0ce519126092f7b8a326a3aabd2e9f1464491560b0c9792f30e8a23cd71cd6acf1471366bcbe5a12a3c9ef538aaddf62547b28c51ac46092e6bd4ca18735187ba7b2d496a6b711b578e651814d2a3ea5cc1a9a7ca3a5656686a58c1a9b0e1ebb))
(k 7 10 0x30cfb12b509f664b2c999375097ea318628d0306551b0c8f942cb968b725d157db0481a66899135b8b7519334ed1f15a609075196f135089d214c132c89a5e9a889cb62aad11b8aa8444d0a44e2ab77d88323c7326a44e4aa111310b255ba6d92bb))))))
(br 102
(br 121
(k 9 16 0x11abf21e6b90f28d7f0b20e60b145aa5a8790f3049741eda41cf64f55b6982434b83afc449824bb4dfebb21e5f8c18598a3ecd30817fa8576c312e42d7e24d0f0c74a8c762cb51a11e62cb4cb05bc0d5216f0320546bf18a5495ad311e638c52ecde2edfe22441e5abb40a85872909f25a7b4b98e32d862374d45c1aeb32d136658b79ff0731cd725046a14934b4d624df665cd57e196fb1fe8ba36bf19611b3fcc735d557f250fb63cb602236bf236d318f2d26e6389d46cc75f8a10e73746da72508b50856cd28f3fc4fc6da63fc39c6d7e0e25191b3dafd8f356288794681afc9685ac0c50ccc65c3e4a0b581c969a17e61c3cc59acdc1ec935fc6c18abf18aa19285192632cf6bf3ee9a12b1ed0ebf3ec5fb166ac785862b0c61b1c498c56198e0f6cb4bcb41ed8e11e852858642d970f12d35820c6b81a8c2866e8b9fc51b1e161464dc0c2ca144dcbd0b06b26d0ac3186cb4e842e672d0f631e164cc99b1cd35549842e068324c30cd60cb2d85a8c5192d639ed8abf02e90b2b5f834896b0e6e8f1261cc671ee6ebf21d8ad394a944d9861ed76658a546c296374d0bb7fd947f94acb7d840e9ad7127a6b2c5b9ae206b712ed7a6c6c38a4eff5a96518b2908594cc413f1b4291b5ad341ad2946c813fd0a9710332e528d8628d7297fa95a62b30329aacb5c94843c0c7f99b2c42d473295995b1c31c6b88b24d8e0d23688732ccd974d9bad450a8e2ecc70ca50b2e530f266a386bd363616b98cdd0728e839dc1ed3649b5c4994a87949077fb4e4ab1)
(k 9 15 0x5f9a632c56cbd0796a94698a12fcd352d348792b34e6f35157608ad10740aec57cdd0f50842adc2154acb5f88ace4ad177071760ee814db05a72921e4bc62d5e6e2fcb51970f8d8b510263a1e4a2768ba04224c59db1e5a1465a8a3808fb2aab53acdc5f96b1b1f6c7a68951d4a51334d8c751a342ab0395852c0c96a8e0232ca387afe520a165a249bb047da2e28ccb0ad32c3ee02a3328bf3eca18acdcc7a6a945d9966085798ea556860903394ac52ab66e4c428696abb04509964dc3396f4b92a961e43c2154ab7020eab3343d4acb5fca586099c55366198ead18ea314a46e6a273292734d8ab2c45d462dc5b95ea38d80ce9331e9ab712510341d3502a3051d367241b2e6eb5043a8596518938d8ad28c454aaa9506cb4e8b75c93512657d358f1913a8d865a0e52065a0d4b29928c328c2844ea0d4acb9ac3c1ee3b8f74cd0e63b2e6a2ecc728cb7137579767b98ecba6bed630b0539770730420ebb699f645d4281116578b732d7e182a9176a11265d8653aab5a729618216b55b97f0329a1063dabc8b948106afa6c2d0331e322bcb75fb0c858935090b24c8327c5798f015f9010678d98e935ab2c49c45add061867f24e65a4d5a08b99adc90b2cc780885b2e6afb15a32d3e196ad94856a3665a4c8388b5684fa85827d9fe2a13d3dab4838fb56982556373562b4d4a27acb12765a2afb23e93a4a8a9394960ed31866584bab4aac1c49aaa50b2da729046d27193ed7620eaf464fb618c7242ab98e55d279ba8441926b514a31c878abed9612e4f9af5b09f528791a4754bab41ed5e2b52e0f6a15dc1c2767b1fc87509154993ecb69cd562ff))
(br 98
(br 100
(k 9 15 0x222d3156bb0bb2ae0eaf0f36785ac45a61cca725d075da3479843de6bb8383d8e661aecaf428f7042c1c328c27b61abc5784f9f47330e0e1453ec4d2f3dc8590baac84f6bb88a7412644d56cf5a852a0ec3579171e6a5126478e68d8f62d5570769ab42457618648aed3a1feaf0e64bd113cd3abb9f8d352853b4c949febb095b0d5e23c8da4c7b2ada6ad0af6189f24cab08d39986f32967b5da760e2b44993a2ad5ab567c94156b75a847c440e6934454e55bcda60f35581ce16ab3cd6eb51564a4ab618c37f92916eab85abe7e0915b93b79a22bb0a9889e6d305493b115d81b6524eb0c5493aab24a3ee228dbfc24e5223c9d55c2d5f3f3d811ec38895aaf0c327ce627c8f54854c4439bcd2646c47c455ed3528a5c4423d5f1b1175796e24c4fa2e5589d2acb5afc4c4f8f6af88aec22eaf22e858d8a9234ad0873fa142aeca399ee6d88b4d2e0937d9110e649c6d56222a724e1ce369379ad59f3d0ab8381868f2ad762ada7078b8cf19ead176578b55599eb785852abc5f8af5b89d67c0c1ed5e2dc7b8186b99eb52be16ab0f64a4ab5489d12b439566d14795957070d23886b3dcdaa557b0c5b8b75589d57861ca4b2986ab838a91cc54a3c3dcb641e429d2acf6bb1578989f30c874ece614a870879dbdd1e0da8f1ecad0f647a9556d3888c32acbf085aad075b89d23d9eb510e56835a3d4a1863da5436a1d56d312f4793a1a4c35584e957073daede72d)
(br 136
(br 150
(k 9 15 0x28c51afcbb34c5197e216a32ed4242cf35a8952b4b52168aa065da858eb71ee2bca37d8a95f820c87338f651aa43695aaf0e647aed422bca30f65191ea10da51aa451ab5a6c314211ea1116bf5496a2b6a5bcd0326f0b518b51f679a858ecf19e1b4ad6189fd6451d4c5bd2c898ad51d5e160c760c2cc39a8a31e685a5441a1c28c8745a1e14703146bb5b90328d9e7db2aac5d82fe6e7360851b4cc711283ad45198e5f8d331d0ec155835d768f0d6899466b8971b4839c4819a56a18430a1c2fe1e51a065d9a582ab1822acc15186ba8e06304a5a16a3798a33dd767312e1ef033cc369830b39b1d6e2745195a56d071e66b9b556d320e9491e5593abb61a347d89740d0f558fb10fa9836a0d0f85aad5e0569ce1681a26ab639033ec4550343d570b51822df655b0455b1c1a4bf85a8d9e1cc4fa1e9d2a42b50f9492b8b956af0bf3de6e8b8ad43e522b556d3618bf021e16ab5b839a8d035fb0409f9bd2ca5c9d464dc9b9cd7e2ac7b27d0ed32265f8bf44d1a2a503276bf3d85093710f3f55d651310ebf85b1de6a5)
(br 158
(k 9 14 0x9f0fb34d0f2ad76579468919e146ab43d86a90c37d8c33cd7e30e1e9d1e6216a56192e45457a94c133c4ecff5b8c167a5df6087b0c52ade7e22cb78aabc4baec21c7d5b8a340d9ec155861abcbb1e6c1186a30ab578f32ad822ad767d0f34f887678f3528cf295869d5f8c11523aaac54b0c0faab8a92eb10ad38845b0cda1ac8309f799f48f1ea95a75504bbec4e92f0f5d83993e51afc5faac879f6518a521c20e6e731464dce65d8a3819a556b7608f330c10e6d558ff0daab58cc41fca343c7e43c5390ef336a944f88755b05a68d11e24c4f926d37f834d1eff55835d568906bc6ce621d56c1798ff1f440cbb7f8bb177173ce3612b2ecfb65559a4499569f87da4d122ad2e22cab609d4399032eebe7984b9cc24c7739a24695588915669988519e67310e3cce61cd0334aad828d5b9030d31b0d7518a385839c6de7370731a5562c455a36695189f21c731fe399a5e74b069499035591b39bed9eb5)
(k 9 14 0xbb33c42c3d60aac519a6b118e156b531c5faec528c155b4dfe41c851565190ad331c34c5d8e6bf4f84398ea30fe39a1ebf55b042ad8244ad5e61123d90742b4c69a1e55aed868d22619efba28cf2acd360841da6b10d383b0ccf429070d2ab0ab24c733ab3d6aad14b2fd5609f5f9cc5598e8710f5fa95e62fc63bec5f9f67317e7da959e2ac559ed0729441e1ebb21e5f8cf7dbdd869d087adc5fbcc42cc2ab6390f5d85dadc43d035b97642d7eab6082973185adc52cc185aacf35a8a594a51d4b83bcc51d561470742b0da610b5faac27d7e31d0e07146afd4af316a2d50e52b3c2bca35588327cf35f8f32ac7ba34a587b0d3a16f033cc579eec3182ab1562ae0e608a5c2c519566967ad4858a579c3c2ac9b9ee3ccaba3b0e0ed356c9428d6213e85aacb15f8cf2dc51ac5f613eb16984faac518a385a063ddf6cf1564ad4b554a35f9f6c34e861cd4126b52acfb6787b90e23c8751a85865d0a33ddf628cf769a942acaabed8e14b5510a31d06a169ac55b15)))
(br 88
(k 7 12 0x156af15a83b4c619560ad7db1e52cf1460a3679ae8f19e6bc6c51aad6a1292ae37154945a8b52fe3628d573d5789ca8c30ab421ea535d1a33d5b251ae56c558f0b049c1cad559864bc16eaf49c6df635d0713e252d74b89755ab5a6ff10f35c4dd421ed7ea563849a06c7253310859495956c1da62ac8d97e6ba247fb3c3fd299890352b4e7af3)
(k 9 17 0x236d312ead1a7072965f9a6c10879febb83851b5c9b9fe1466935c738db4c348e6bb6087728469896a1c731a58e5aa244b5766998f0710e2270f3493d2fcee0c2871cd42c155bcc7981429d79aec79a8d12137799fe55b4c3fda62ac87bce5abb83b0c2acfb63821cd750a8c898e6ab608ab1471b0e61cd470b236fb0ff428912367349bcd6acf0ad9e8d340ca1798558c7305e70f3ec56a856e4f4226d383ab58621c731b426ea7a86ada968751e5a81b047998e4e93b52cbf60bfc41c97488f343d2d638ab07351cf45d94621c7355cb455bfc20639a8cab96bcd82b70a34492d83855d0379cc4368a72b4a3428bb2ae5b0769b0c5696e2fc819e685cb546206691f64b4832b606735588595621689ce4f35b8f328cc156cb58ecf46ca441d5e41da6558ab11355986304ad157070ab20d82bf818b7305f7296791b236bf3ec63841a8d5633c5198eab5fc946385198eab18e51b3e4a31c95aac9998e81946cf60cb42ad5e639833517e22c80a8c81a02b76087d881cad0155add5e20256cb58e28c5f946c387ca61615e81aac5b982bf11531d6e60bec2533d8da0e4d5821755ad37f896afc818468a321e16ab9692d3ed9e1dd031433514687a072d5fb042175950a1e42c81a7481a357e43c34becaeafc2ad8222c8756a866a0d6a122651bec0e643c2eb289aacb291a978f615651aa50385afe5ac715a137aea4c39a8497a76a595d9bc0e520a160d7451ab66a49c33861ca54f039e8ad0bf34b045598e8b8c741e4b59156638d62a5465f90f2996b4de6a5))))
(br 138
(br 136
(br 90
(k 8 14 0x7dcf5a665a1c65a1634d3ebf13e858b1c2e7aab2063ecbb22e43b4c8b90ecb08365aae7a1554ea1c35e7aab13e6b94b1af3792d3616b108dd56969295327c7da36b114b59cdb0b9b82c42c4fa75216d781a373719617645d4655d4e361ee7528eb181841a1c20ec6752ae174b16354e3e57cab95855d4e36fb9e8bb2167da4c49537a69a4859f610f0ba5a5e23cfb7b9d55a18e24cf7a9bec349ae1a527030e62acd2bb24a15ac7a188335c939b86b9b43dea683439570b96adca597625e5fa4c1627d5d95a0fa6b4f93d6ba8e361768323608e43a0cad9ba8e1646ccb23c65d2c27d0b9e9627ba0c8d9ee937d94b4951b0d285cb45f9632b10e5696196cbe06cf)
(k 9 13 0x1550859d55e2bc7f41cf4659861fd8263a84236a34f8c79587f28cc7206519f6aabf129aa8af31e5631c9f15e5198f55a683fb04a3156af9ebeca38b1aa8bfa687f9e87d93f4d26f3d61b4c608c3579a6638c110b51adc1fd825787f69b0d062167da8c51b4d3f2d18e5f8bf558af31c5798eab23685a06bf176106ff63bed6240c28d8258976a103ea7d4658aac5da36176a3858a7aed2b81afc5d858cddee63bed9e3dc57d2c5198ebb18e831ee21d6231e562bcc73dd073712d9e88ba4ecb15e5da8e96ab13e2be56bf18e2ec837b851cdcc709f32906f7be8a399c8731ca38836790ef750bed869d0a55b881a16cf1465d98e50dee1b434902a3a5b0c818b733e162dccf2c596174cf4bc24ccf2ea8c4390645ac49499ef761cdd4208350b1d2d1465dd2d5631c24d5e639767badc5d98e4ddeecf1ee21c43a8c6786929652f750b0c12e7f5d94619441a84a19466192b41d558eb17d92f0da46c24e6f2945c9ba0eab3f98eb11ee2e8a33dc59528855894d2acf24ac2c66e938bb47d2d160a59ba2ef718eb150b0da6ad))
(br 82
(k 8 14 0xa132c89cb4899968da061969d30656bf182658b18dbec162b53dc5f96aa3658af2acbf0a71fd8247ca156b4d871711b0a31069d7b95e63b2c558cb2859ec11f631d5631d42ad9a8c318e09b81cdd6a559f6b707db0586207375b86596eb50b165847ac56eaf13732d9e5ba8eaa830508b77dccd8232c65becbf51821546cf0e621546b75a8a13ec39ad55e9f2667b8fe3eca1678ab518fb2855e32c58a84ab63ab69a18e5799650bec5f8ad509f72b29615b3763857a8d562dcc77d8af31d7f5594c2c32cc36084f55f0b27b035589ea6aab0ab5798f0b1374f4c7a6c0e32057a1e9b0b05ba0e9b0310352d0e58b2d6a46c48c0c4055e6389d24606cb5f8af05a88399abcc7a6adca69335fb044a97e58c6c8d91b187275794363b2df641cc120e65a0c9e91b304cba6a7c2bc5c996934a8a11432958ab5a6ff)
(k 9 14 0x13d274ad0bb31d4245d46608ab34cfb18e5192f7fa2ea156b0c8388dafc41d1b4e576a15198244c50c6cfb13721443a85470b5a85d926b521628d5616b0bb3cb4fb0a35a89b1eec35d8c363a855acf0cb568fb18e4b5f62ec7550c2d6e3ecbf1163d9762ecd751a842bd2f3dd427d9d440cb77d9a62ecf7508d33ec4ddeea13aab5863ec4b626ab176a112d2ab036092d136a15dafc25b130832de5af77d885a6e30df6c725abb50ab59f290d75187d5d8a36586bc6ccb1ae33d46659f451881add1e5589b20c4dc0dae28ccb26e6388347add5e1af0324c4dd065da8c1d66ecb2369b8459745b4788b24d8eb73e8cb1367505555eb79b9568316ed736d361626ecb25e32e6a8519667ce46b8bb65cf5fe284bf0a6a8586146a18d830c83a5cd5960fb419ae5da847dc0c2eb2e52cf23226c93126af5a8af1365a956d78d826d4d9ba841ef3950a068327c24cfba6a06bb5184fabcc30674d9861428c99d0e930999d4a18c9337dcd5970b0fb2d4858d899aecc38392f1395797663cd47d8fb40cc7418fb5dca596ff4e81165188f22d86a185b1c1b4a32ecc785c648d9395360665865b1dfe31c63b2e16fb23e508cb15565943297fb4d5ab1)))
(br 90
(br 150
(k 9 14 0xab92a2444d345d85590e5f53739a8e162eccb17660937518bb28d970b40865881b0455848a57036594725ac840d969d1469fa6c2d4acf083c053e2261610e49cfb2f18f0b679012ec85a02ab12e639762fd213987d45b3d1a31ccb19663c0456c8b12efba68fb27645b1eca0c7359f74d4688b28c35a5c35c9d3e2753710e518d68f0d645b1e5ecf0b75584394628d035fd3428ce681d666e48449844a4e9aa92425f89323c6bacc0d8f0b52bcc468c725cd24f8608c735d12ab18ea5858890814bcf4799764dd3f2ec9f9599bbcc2ad066b93d79d5c0e681d666e2b2abbccbb638439ccbba9cad130b0d643d125d8cb42cbb40d1e40cbb63bdd6e40cf313f53e0679cac106b77d97611620c8b7dcdcc77986bc0c6bc4c44d8ef308920d8f2bb29a47d90332cfb418fb0a340b2d5a6b8b913d3ea04639a5772f12b8992724f2b79a7c5595726ef317695957032b895c0c8b2ac3ce6ea33688755cabaac518a339cdd070b67c4424cb716ebb10e49b2c0db3b4993ed37b8d3126cb2ec14a4ad2f5365a762e09797b2c4e91e4bc4793a8d0fa48cf52ebb12e0479ad2eb734c4baed1a1431ad2ecb2ec5db1e5f0179845d6e9332c63bcc32d3aab0af126f765a961625f030959f622bb07ba3d7608348add570b13d13af7a98934cd03978ab2747ba3e16cb0c72750635845cdc97a169d08b9788389b1cfa6b82ee968d42c6b90e1ad232f47bcd9ec9)
(k 9 15 0x11f4f5071768f8ad44d037b8ab32cbb0ad2ed1e6bc0e7ab71ee5d8e69594b898a5847d2d3b654f606cf14b3a8872ad4d5890f5344d8bba6ac5124f4a5d3443ca6d2d5675608cb21c6387331c8b26f3d5b9973b1064f85566e8310a518e69f5bd344f5962250129654a073d05d3ad356eab528b1236bf11e9d94220c8f21c23eae736588f35ca53260719050962d75d873202a546d4623647a9c88992b735d574b10639901266872227351cdd9f0b0d324d1a2fc5da359e32c69d3440d0b34e9a34e5e5d12740d9669a1c698a6c2ccf65afd4a2ed030af33e6f0b176d388865a76bb13d25e49d0343a7596a51762b60624441a759643b3d921926bc0cbb20ed3176294cf65a740af64b2cd352881a3cd767cf562ff0ff136bf31c519564db5d6213785c44888b734e9a8d0ab146559973734c9ba6ac5120d3110934eb244292652cff23e228d0d343ac44ec6b2ec5d9969d64834ccba6a1d6333039a4d1a588d311a7364c060e40c81ac481c050b17e6998e52c284ba35b4c46afc46d7e49d9646da6285030dacb63ac66601950f0399cdc8ca6ec785d3463a1649853a0e6b11e55b1e060a6c9d633342d969d09d358ab2fccba1818d630313ed321619d62cb47cf54a0a5a9d165d98f3b05293a8364c0c4eb2c5da0653511a588d639ac21cea1b56259481c04b14695a19651a953b550cb528a50e652cf4d6234a5518c7216a32970332d0e214a5c0ccb14b819968758a3c40c698885d5289d58a845089d2c60688b5d9ef3))
(k 9 14 0xf330cb1079a856e43d8655c445d8bb559291475daad867f83baecc7798c30ff818ff4a586af1012c5e6c764858c2c63bcc57976a101ce175963aac8f8c37f863c04bb1426bac5e6d319661903242ff578a12028f1ff1f35da634c9da66f32668fc0d8ec9a69ec43d295d9ee2ecf70aaa8606878f70da42ac5a72961858aec5daac2ed86252a158b4dfe0ab30e222848f58aec12650b4d6333176559a701058a858e32e1e30c61942b169ca5e632c99a52c309d4ad8665abc2667b618a155b1c55a6629c9394a02d364c1c11b0b1425661e69ca42172987929698a72ec9d55c4586c107b9fe2ae16c3608ff11f0b0cb30e16a13255e23f290f342e1eb10c37b830a2d62a12021cc51984cb28616ab0fe5388b5890b4bd13116b130b258e47c1566164a9cf70fe3298eb109f31d62ff1294f54e31c63a8562f369a945d98eaa8bb31c85a8d1e2eca36b8b1216819768f418a50c3638611a576b1040a76232d1464cca31299992651b2cc37b89b256c363cdd4244c58aec88a2658b1c31e16a355893156153134db1d92cf)))))))
(br 102
(br 121
(br 150
(k 8 12 0x54d144ba460a296a6b54a5c9292a5aa256f1b0692a68e408a6aee97103549453154646d2e8d5bca4246c52d6921a55220e816185dc1c949022b45da54d2971294a96a895bc74448b4a253a11f69ce45aa266e214b51465ace636bd11b31e9a035c6cfb39afc4b97ec78e90b0fb2fd1b31e9a16efb2d4bf31e3b494485b835c6d8e970e64e98e18aa331e36bf1860a32d4978d9ad6e46c12e6b8d9cc9d5f85f9758f1d548b70c1658692b58e1a56e9711d42cb22670740d0b29f1b358c162afe52a5)
(k 9 15 0x25d6f1b23646da6b101a582bf2d6b23fcc719663d6414665a384bc7dfe41eb21969ad358c8455642504a58d90347c9f8a6c7d12838772aa932368547d2eb169ca45a8bd7d891ac4bd698a5818b11035b95513a60a957e2c5a7299085897a5bad4d31032f4b55b8a5172bd5f81ed72bd1464993e1d4854bac5a7550b5588b7528a52d45ad257afb16e12e27da685588970b14b8894fb4d7a3ed4a2c4a5272bd5ab5e373d16e0b151b5c94ade0640c54c6c8faca8386b9595b98f0391ac431eb2a527e2dcd78daf56a2f48da948d8a28a599e5263929aaa96066b0548a319e52a581b157e2a52913735e068d849c7e7e91a0eb11465a51248d079caf5a7250a94b8418e651adc6396e932f67e35c8da4ec79b89b8cb99a7f550b54b95725cb71493584b9acd2a50b92d52e121399a54a9304ea5d72bdaa85187349a958b1b09dc1c46cc73488d9cc9d31d52a5aac0d7e16acb1ae4ccb95b98f0317e31cb7818b735d7b1b17e6b8d731c99ade062e452a7452b1d9721918cb266bb31c12ecb91c9c5284badd2625cd71461ac894badcbb5ec6df615a5ea5d0748c18a69a483ba5d6218b574fc97499492aab95ec6c9d85896ad79fa464fe0f0320e1a4d74f86b9948d12665d54b558c85a71d))
(br 127
(k 9 14 0x31d7f1b18e5897a18e26641a955f4d2464182f69aaf9993363c5418e922f51d0892f55f4d17b1549c6d6efb1128a88d8c88ac75f646d151219fa0e8aa0c2dc47c6d26b523616e8ba36938abed620b58da2b192362dcc18abed7abb18e578b516a8c9f683083a6c8c24d7e7db1d4a3ec57c8d622aa5ac8cbd0bf2d483578fb48d16a5938fb41c5ac8c2d646b10bf4f96abd1269185b98e8b2bc937d8ab98e935f8a922454a32935aa963648cfb054913415a8af1271b5f8b72bcc712619c8ba0c9df6a50872468f24d6a48c8324df6b117e46d6abd8ab2c4ad5e46829596af5f80a2a557d35f6197230d6458af65afc2bca565982fb938bf1766394d32cad3053957bee2ac311f608af839454552508919c77498854f8c51394a68a854bc6c554854b813a6b316527b57c1c4f9458da4683893a7d17126878ab2d6241c475254e9233053ecb0bb839822749f65c545d9262549323d5e133429829d272429834d4b9394fc6d7ad3)
(k 9 14 0x919ac539262e52935afc8a9238d92616e49c6d1551bec4b8b7305254561e4548aab29cc6d6a2b28ec6c8dc55f6bb09748d3a608c14961e2d294a32a52d5257b8608754bd543497e7da949cad424eea5a9f71d0e65186b91927258d85fa74246825aa731b29ab98ab2c27e46519552d59627d8241e3a20f394dc87ca449c6e4a3044eb2c4e93940837a55395ca8e2ad31273dc939ef2318213a9f0a54e892a8ca560a3d970f468a2a964da8cb724e7b8a5a28a33dc52abe52cb5f8a514d52d149ba722eca2abcf7a6c55f604e57b15a59f6a30a35eb0507698cb49c28d1f032468394548d0781c6419723578cb939252dc54893d84d6554b2cb99895c1c4da56b71524e8aacccb248cd6cb81afc6385168e1e56e4ad8f4d818a2b2c5ec8e4e14d5798eb716193b2e2afb040abcbd4b4458a795846cad1f0383b4e3ac324a534b98193f1474d20665c8e361830f0ea62afc48e3648c62b0606215253061e1373b3165a8d9492540d1b2772d2362770343d1b92d6414737818bf8d98f4d23699923819460d78cc0d061ae62a0e1e28d7f29528bf3ecc726729065a943a9ae895a89328d7f1b252a684197f2952863d3647038e88b8af31c5fc0e9aa52071d05b99660c0d1a32c5b997035f84695f250af32e4aa53061f296185c98f192d48e97263bec35e4a9193d2471d5ac6c4a64a13a639af258c82de7e91c75255ac0c4e5465b857a8e3614b296588bd6432ed3292532392c3d62304b732c2e5961729b28d6e29acb2472516ec18ca348cad4294b765afc5b9964a5822dc4a54acb252c19689d4dc35ed2919832992c3c6b8910914dc8c48d361129b39c3c8ca8d6e113395a835a6c3b8f62e52935a8c9f95e935fc6d7b0b)))
(br 138
(br 127
(k 8 13 0x53416e5797f337d996a51966194b4ddf7111567daf4a0a3a588b1498529328e962af918ab618438b1568b14eaac164535412cc8d4abf0bf21d4a24c9d58ad596196a523e88a544cc9998699a68cb8ec848899655afc4cd6e8da2222c50d39919069d65ac5f6c717a504935582e51d3c8bb112f44e4fab15a8933157e1268fac4bd2fe6659c65c746094147636659214cd6e9915a658938dac42c4c3a5a368fc449e91b2de66bd7daec1a4b94c83c90e3144fad4fa2d57234d2e2246e3a11f2bd329d0fb57a3ead09b9fc93a74c5a5c458646d071368e93d2a5393eb2c83a22c523623aaf839356583dc7c45d963dbec9e8979cc6e229d11b498fb2e52546e3e5a44b93e798884ea429f31d96ad588972fc4748dae6aa7f20e9ca7b69272349728eccc4453e4e5628ead57ad3)
(k 9 16 0xc115ac710363ae428cb5588f73048d956a35297ad711b5e85aaf597271f62e59609965b0458aecd7a6856c3c5bbec26a9d2dcad14a4d53acb7dbdc658fb2ad4ac11321265793252e6aa34e87dabc51c7d5ad3618bf182ab146d31f64e5352374169ae46091b5d8c169b5c32c65ad47daa655a36bb1968db4e83275ec5c81a3647d177d91b15b033ec2d6364be064ddf6cf1965595a4b4ad7d8a925ac1246558c131df6ad1165597627df612e49cbd96b56788d9967dbdd7b4f5c85ab2c5d8b565a46b91a616acb528cb156d35caf64e2ac51bec40c97c6cfab5156304bb7d8ab0ab28d631b11655a9455976b95ab3c4b8b75a84bc6d76225f62ed5623655ac5a65caf5ae52c63976952c4f70bb13e4d9f48f8b8c13dd0e2564da1cbb246f74e9e49389d1e61e519761a49d296a563863d3c95d1c2bcfa62a8b3781aac2a4bd31448d2f51a8a9d81afc91a6e1fc67304af2ecf722e91a8c2ee5621d351825d9ee9b96c3c419721a4b956851cb4ab52b1e9e0797bc7e8afb11e5194b9688b8f6b1a291f08ba5c9d5a28aa92658a0a33e973275eb4d871115251976147233ecab63879079819d49eaad6a2d45596a1968dc5cb77daec17e4e9464918572d35e8cb2acbf3ec4a8ab5197f2d0ab2f65a16e792f5f6bb0295531b51a4612b030955b9472346d562b42a52b1146df6c70d78185dc44931ae24c8da8c8b52c0c23c8b52b2d522b4cb5cad59e2ac28ccb41cb75f8cb41d56a90b77daec889214c92d569462b427563117db1c26e7b18e995897e2c73748d462432b83b4d871d))
(br 142
(br 129
(k 9 18 0x464d35694a34cbf6199e3ec83b0c234797db3c4a99ec9107619113ed9e1867b33d92c5146107618c77996e95196b118622de667956a38c9117d883b0c0e265aabcc28cd67db3d7e15622d9ecb64a95520cb54a942fd4b19162d31f64ae3225e95afcd383b0c978c32ad962c52f56b253b4518e33cc32bc55b1e2231c6794a9998ea92456e156cf30c55abcbb14355b1e0e0a54bb3c52adc7db0c5e8bd3252a62aec5b89b29592c797891a0ec312acf0cf2752abd1223c8792453230ccf54b14488f312ecf1476185f6396e19eb705f85b1eceab54a9546146952443cd8e488b73cc51b3c31d56618a3679e66b19efb54a94649323c83cce225546a51331fd869954867a8c38bccb727e46cf3a7a929948b157f2d0975b8ab2e59e698af1f59291863a46c916e5d98ecf7d85bc8c34ca3aae0ec316e46e462be0ec90fb4c8fb48c5f9866bcb4c954b3d8a187072bc33d52b705d2655248b1c264c767a5c32d32534a7a929996afc3cd56556362ad1b57896aad8f23017516b7236c767bec6591b275325682eb2c41d56555498da65522ac3f9262ad3a992b58ec952c8412b5fd14a4cb5e64852d5b8c917f0b2ac5c9a62fd2e6bbcc64879a2292d0488cb51222ca32ad4ab79f8ab2f425d96c90bf2c6228da5a46e42b727e5b97a12ed75892f9685598f4990bce462824ee3296adc90b240bfbca068a90831d53555248cd154a5cbce0e2dc8f12f2fe92176431b31c92855a34bd388bb59119478cb3896232cfb5f94622c38c6e4232451c465aa52769fa5a25a8b25aa38db5c11b611742e92a3cc451e242ab24d5a04897642ab25a8f11a9714a8b65ae59eb5)
(k 8 13 0x2b4fb1e6bf111798af2ac9364a7448d8a0a579afcc9a2aa42a497528cf2dcc99797f2d0635b9564449367911798bf15e65ac6ba33cbf96ad4292f315e65c8d5642ccb1962a6aaf35f91b3ccaf26693b2df63ec1a45fa65e6970fb28d9e798990e6ab25d6ea99684b8af24d529964824d32ff1567db3c25a993cadd8a15e29597230f25d83494a62b3d2f2d18612a52b0e86c9192528f30f250d52cf968a565bed5a0a549bcc3b92614a93799965d0ab64ab56b2106bbcc79c8d6a192c51565e93b648bd32646b58d911162f322279a5c196b179c1c2a562126b51527b16297798ad18e549ec62a5d931ba2883b0c2a56af31725a82a483a658a917990761afe5a0c54bac424d8a991269192355c1c5ab2c1473995f2b62b0c3ecc5568b515ec583883ad596c90b124e8a2e4799a8977d8cb20e935abce42d3))
(br 98
(k 8 13 0x7fc2c88a46839820bb2660eff32642d30d36499e24688a7586f70d75e9076490761c3c1e6bf0a9528ff57aac2b2ab5287fafe52c18d891a16d730e1e30dee21e558a95f992a5216af21e5a867ad592d715e4461e274a95fa462a4a2a7592c38188392364abc16b2364881a373f48de6d702234581bce0e4e646c31828d89932642ff69c9428da60bf81ca59e0ab4c91e51b3c67bdc40d6e2aca315694a4f0367b04559e6c752851b4d291467badc9d97e7b8d391b249097f0b5790317669af4445a6c9111518a37b8a52a4b5222a381b3c15ea533e066385da64a533d830b05ba354d445462aca563a0628da6f36b8326225d8ab2fc9199e9922241cf324e17e0ea3558f3264a31e67f5fa94839112234f3db2553030fb1320f6a5548919ed929d88bdc888f3839071471191b4d872d)
(br 94
(k 9 15 0x85c942acaf48c0c43d764e8cb4bbdc6b9fe2c4a343d721173fcf34b8a3918ff30e0e550cbaa94648e1eb94e90721ca33dd221af230ff35e46156c33fe0e9192b4c3fe0e1af39879117b811ed308f4dc0dae67d647b9123fe0e67a44579ae28ccb7ba964ab509f9992227d6a1ad460e64ec8c8cad46b89d61b4dee49c698952ee16d706512a51a3c48ab29d2ae72c38790b48c9528c519ae146c335c6ba0e3218685a1ca35591142d6b031ae13ac3918cb5abdc12a51a3caca748188f51aad8642cbb30daf0f09fac89b2229f6b9271ee81a4f11619fed392b040cf819961269d28df7117b89d1ada61462ad83110bf14afb88bdcd31ee5d87f2ed830f6184b956a50b75d97f0f0bf5a97617e5ac445fc2d5f0307b2e4bf889e6d319e2ecfb2e4a5192b588bde7634c236a32d5ee14a5d891295472981b3c34d3e28cab07bb256a132a360b2d4a14665bdc42b4d7248cb91eea51465594ac161c4425ecb2ecc3186a38184a93551a45a6f39391142cf321679a54799772f089858c360885986c1216bb4ac3c42d5e25d4a42c4dbcd6a29444536b5438af222244a594b0444992b54ac0c156b5888ab0c98da55e6d30fb2ecd32065d9a6b588bddaf2d)
(k 9 14 0x88b052361c3c30c90a958e28d82ab0c32958ec918203ca742ecd2c188830622793255ec3879ee15ea2adcf333c0f311a2982c38180f2c188a46c312aff69a3c111608c191b0e1e123619fec704694ac3518f2c155890962ff2b23fd116095991b0da62bc7f95661b1c7fa46d364c7c1037999ed714169bfd1a33c26e87addae7fa3440dae40d8267d642dcf333cea46d1622091a0f5547da6ff0a90a5a8c9b0da3c93b5979c0e4612351c0d9ed7588515a6ff2464850383abc879a68199ed76488d9fe28d57431ee19e79da6068d1e69d21e7b8f3276a0c2e0619ef719f0305bc2c85bce0767216798cf3ce06d79ec6433cf3819ee42c44606cf3fe7aa921e14565a7606c9528a511252b5ccf282409ae52bcc2a47ba254a295ae2066391231d52a527a52b5de62244bd0b819eea913e858cb7b92b1272f42e06b91565c851bdd4ad767c4410ed3196f710e4f9572316e83c2d5e21679b1c49e067bb2d4a2acd310e97b2c65a0f0b1036786795649a3d7612f43c0c49bdd960cb3e90a4491a8769c45722365bc0cab0f788b4c2aca56389b2ada6f36bb265ab5))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [104] [106] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
