import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1`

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

def rootR111 : Nat := 0x2000000000000000000000400008100000000000000000000000000
def rootB111 : Nat := 0x7000000000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([104, 130] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 ≤ x.val ∧ x.val < 111) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 85
(br 113
(br 102
(br 128
(k 7 10 0x57ccc34d5b211154951124a88d66662770742e5a790d39f92d34e1e2bc54e669fb4e0e15f3f85ca42bccb5a9112772158c648893f8589b8972ce77217f92532d11878599a499c44cb8b93b24a90abc2be669db2c0af47ac66696c460ea9)
(br 127
(br 140
(k 6 9 0x81d1cd712240d6a7b132419ae3ed23411224cc747e9322bccb3a8489333b8aa222d4c29f13b21a422f67e16b3f09153ace0684a348895e8196a659234fc29e7f038e84cc844de469dbf53e485aeb1)
(k 7 10 0x27e4ce232522e8aa2226eaf11a7d8af22e0eb190a649ba464cc2cd63415464a4352543c2866ef390aa44ed3f9083fc5450952468ae9b563214766e294368d759ac64b0926e16a7b2c66a19c7d24699a7f0712725469a613288cdca3a7f0d08741d1e59c955224aa90693f92554da481a3a5898453b9440d3f92a368729))
(br 121
(k 6 9 0x11128e9fc2c285112f6630f25a9892e439af230b324c58c44bda392d42daf250ce24ca12f67e4852345888c2488ca4425fb1d5993f37246b386735c979f84dcdc2fa5c94b5d671f)
(br 125
(k 7 12 0x13348d1f2469f9238fa5c91a7ed709ac85454b6464b6869d854ab237c849dc667e396670715b9892d8896322d3f40c5eccc40cea6bac6321b48384d1c1164bb5cad90923444f217c6f045c84de2fac5324c523485115491d14aaf0fd37ac61337)
(k 7 13 0x4646593b2b4b153cc416698aa6228aa2e44633372769f93f19653cc68e4553b263479b840d36439ae538cb2f884932a79fcc6162132528e91cc61e2626d454b31c523091266621633136d1c2b5968aa46872329193b26caf9b85495b5365a5c8a931a985f9f884d4d66d78f8bd13e65da4992a4568a12bd322bd53211965789f58a462b2711624f8df3f9dc660efd)))))
(br 107
(br 90
(br 87
(k 5 8 0x4a412f3b9f8e9226a71f044c86a64b4fd27e47c66770748c19c6fa993f0b)
(br 94
(k 7 11 0x23a4fc544892a44c84a889590883a348f2545ba265a4667efb09fa54912868990bcc26283a884acd4b722e91a0e8d96ba420e918c830a35d24c51511ab325a9884da0c1cf24b483c849ba5a9fc744794e26cc512fd)
(k 7 10 0x4641bc9b3c9a7150de8b87d1fa61395fe7dc843fcf625c8d2f88245cb73f0b12362e4dc27cfa97192476b274a5494833c1dd28d12e37a24339173787e90d3e8334cb47e93b90837a2497968670ce692765b9f84fdfb1d9b88d11a9b9291d0d2449e35902dcfde2c927e83ba52b1f)))
(br 94
(br 126
(k 7 10 0x11a40d0d3b102af03892b07a1a7e3fe6e8b2769b88b24e6223f59476ca56531284ba20f434fd3b4dd3e7910790a3e47df223e8d3ee329121e1ff379093b13f4595f430fb45cde3a21e36aeca3a7e2eefb3fe6e8b246622ecaf2463e89)
(k 6 9 0x234b742c91a175743c50d0b458bb2168b276d33c9230df3b15930bcc22cf64a4da44bed23212868595e2333f50caf22cda4744fd3b50e42fb1378ba3e5855791be4f24a47cadd0b4652315))
(br 93
(k 7 10 0x3ec8436c547fa869dc1d0f08990a2a456223e48996c5c4890941d1525a8925a8aba4f90893e676a9bf52b1f06d4c883509aa1094fd22b7122d3568af23e9ea2e4953d47e7eb723e2c4891a65ad34a887bc448c241f29536cb51b23)
(br 100
(k 7 13 0x13b4f4ad23e4749523ead13b4fda66d8a84ac7e1248c5b1a66d96888a5447da6ad90888a5b5387a5c9094755d1528f2106da3cb61650e1e8b16e2dc8ba3ed32428491f41e5a554a89ac5450d0f2d11f78b4d5a0e31725a47da6f152a8c42e2a10b90a84909093c67b1f4a92106d8fc25aa91)
(k 7 11 0x1154fe3e950958f8952942265a84a362ea327e8b89dc5485c8490a13232473f22a90c5d42243170932f8cf3f8fa4405f4acfe3e91a16af23e2367621ee513b72c8434e3efd11a41d2343dcab11153f5219d8799687ecde3ead4b9213f5112870712da1c3d1641c9b90f48d4ea11a645cb73b16e7e9a65287e97c7ea129746c7d22b3)))))
(br 127
(br 90
(br 129
(k 6 11 0x23a15b6992d0445d1564a3a11da1a9cb73c83f913176993728283475cb3113b4ce4a51cd398a6f21053c35259f8a934e8e2bce59b89fc74e5a1ca42bc9127e83a38588f641cfd924fe3b19)
(br 87
(k 5 8 0x51d013948c886c868e485ca6920272ac4a1a669fc7441c978c9d29f)
(k 7 11 0x49491a32fd2c71514e4bc843ea7a17d1a34d5b1712e909313a62ee50f283872d04b18b890cdc41d1d94cfeca107489e42f96ed3396769312a498935884a61ee9469193a53e262c920f190b346ca52252834c718b945839bc8b9fc5453f418fea71074fd1a22b193a52a6734af4276a74dcc621e64a53152a31d486ce2428a9e49db4c839068ed462ecb)))
(br 114
(k 7 12 0x10722a2b49990a5c1f66290b2480a0ebb1412c62e4a446967219da4c2b6122a498aee2e0de9a9f48d1fb311070991858ab49926e83bf642a12628b87d2428d0fafd9b836c55213f67620e86a62bb1012830d8ba9e9ba62a999c449ea2a4dca0adcc92c6622dc24686a728654cde524a53d193318ec0c9991d485234a858933218088eade6eaf)
(br 126
(k 7 11 0x1070913ce824cd038eadc4466626b5791a76bb12143c81c759e4851d838cb2be46b10cb349327486932e12ad21240e3a1f44ca1254acc65c1e423a50992832d9e839664bcdd230915b9633f8ca3410e9f989074dd110c24392331448bb22c4a91eaf0b346a46324641a51723475d2bd)
(br 132
(k 7 11 0x48a0caf26e9092e8a8613ee467d1374f59227ac9349114f525589b49b9039fc748b9179e87d16e699b4f632d038ea94698cb4f89b34c4d93d699b5628eab416e4bced17499190db2348441c5d421773b4dd178886d26e92a4490a4aad20c9fc76068d)
(br 138
(k 6 9 0x3ec5b8d32dd769913b5d8af48c643691948a3ac91013d86d4f6821ed9227b0332e3aa510332e3a4f8910fe4d9e43c8c2d334ab422e6a43cc9a190769838a46321a688a2469b25194f8c94a63abd)
(br 144
(k 7 10 0x3d923589b51d284889f48895e4fd7620f3f4dd16fb0cb9a96e244649071b49734985a6ad27e4589969855474599a49b9019da7e7d3c8a110f3cd01599a459942819074de22659f5522849fa764de064652950adc50a764ed3781acd228d27e25483a34be5991d4491934c418ce34a34da2cc46adc64a52d31f646c6522bd)
(k 6 10 0x13148c74c7487a072929a8e97a1669946c644f523496664f61e4648cc8e8a43eba40ccb129819ec4360687d054a2a2a122f1124aa3c0c81a2265c3d1aa9)))))))
(br 132
(br 87
(k 6 10 0x1b616ef1f737162d51239b90e40d2e1de7ca7f1f23b032868a9f22871d47e7f0b26e9fc8d6e951f20de41ade1625c4489141ade3aa5)
(br 67
(k 7 8 0x7d2342b5de45d1f65a5c2455af920691852cc452cf62e8325291a1e4c62e1f48d0957c996455dead8fbc41231f7787ca4e2e15b434ec245de53d1e063bd0f263172222b4d3230a94a8a577c7d92077a963e2c62ec9216918ef8b88ad4d3d162a38fab5966d)
(br 77
(k 7 10 0x10f47c988cb9e8ad3fc5c9ba2e174679f59223e6722e42d3b8f96c568ef20d1aa111a3d96624ca136913035ba4420659d1cce174599f46d8baa445ca9a2e5b9690f45e2229e449c454cb6953be3e234a7ab46d22ea3c7606254ad43c47d5b0307556c5d9697)
(br 82
(k 7 11 0x25c1fe2e40d4eb309113d3893b489528f08e20cba7f8b88fbc48f8f9a190f47d17779b44ec7fa19a677c752e0cb8591d81d3c81ced4ec92061bc7f26e83286c648d0b12b1fa78e50fe8d1ca488de3fc2c8b88981c7676b7)
(br 72
(k 7 10 0x16f0b45c5ba1e1df318b85bd3e4655e6ea116e1df174dca1ac6b725c7c4768e1134313741d8d6e27f1d26e4a894cddaa6d64c0c3be2e13f3729c46c5d6608f36c5c23e8c91d779ad2a9723a40cdaa76491d097568974a86d476065b12e0b68d59912930ef3da856f3b)
(k 7 11 0x77c7c77a6f0326ecb0da85943878b78f877cc62e27c6f16e7f19c25d92658de6f631373387121e8fa46cb23e4de06c94b90b47cef5bd3c2eca30f2549469f1468f1de7f8b8ef2556e0c23aa542c71534cb7389de45d96ad0cb0c2298b6ef5685b4ab252f3b))))))
(br 87
(br 142
(br 131
(k 6 7 0x9d93ba88a8cee7efd1327493f94c544ed43518890f2bd1f2b17e8f95acb42d4919490b286ef137bcbf51232d3321)
(k 7 10 0x23f19206cf48c12354dfa678f8671153e56a9b3f5f737040a063be46951dea565840ce32923e4ed4781a47191193bcfd3ebe43f60677a256a972aaa1906037a249f377d890a2aef1328ca1a748b54b6873f858264fa22ae93e52a630e93e9121bc7c9d2671d52b3f28a7ea5a8abbe3e2d6a1c7c254ce5550d2f9073f0b58ca522953244d1e06b7))
(br 157
(k 7 10 0x25a810de4f9f48911f8a91f7c89f9188ac2cf952a1c12272c0c35bec48c7d6a971038aa3e2951512272a033f858910fae542d2317648c7daab70438de4a68ebd488b5112bd4f8b5454252715acb6024b47ec65ca244fd18c549de8f21d7707)
(k 7 11 0x1774dc23246652b79f81a4d599c668e465219bc0c22e86999291fb19a392117b29a9c1ca99760cf3f17a7ec1c48c0e8f1f1aa3e4d5488699a4349626abf44a48aefa385ebf45abbc2257afb4f8830aa98d4383a55762642a4497ea224ca7c7e87eb2dde6911910dded52c5cb23)))
(br 142
(br 77
(br 90
(k 7 10 0x45c294c94b8c95662e5bc7ca3a6e8b84bbec7cc5e7613f3892a4b5de978f9a40cf3f858b78f8478cf3f4548a9f32d8ba4c34e3e858972251522a34e66f98bb2c3267650c0fc5dac9273f5390d50c3ccc4309126586b484d297a3865cc51922af98b94314d4c6cf3b1319dcfc448f249d1d6f03)
(k 7 11 0x43c59d1c4a9662b4a53fc5c324898b8b33248b96e5a1931514a569de4abc456912fd8f85692ab70f229495355cac9818338b6952527c992ad65a5c6480b6b79fc2c44c5d261a6ad0974ab24498b6b78f825daac922e19c79a39453f67e1750d72ade0691))
(br 82
(br 90
(k 7 10 0xcb0895bc0c8192d23e81cfdde45d072a699c7ea222f3f14f536997c1de8911e49b2451be62e224bd5b91f0bf0332d2f630a2aa2a725d968f8f925e0641c77a5cb796d3c3966278aa22028fa4b3f41e521f437a245462e8f2a280a9d9241ca8c5df33b)
(k 7 12 0xb729e81a77293244b94e50e2e40d1f5bbe432cb79491729cb77c83fc05926122e1438ba8d7a12e51c5e7628c568d33bd92978fbc45b99225ca39d84b93153b244cade061de9765b94378a2adc42cef6492e0ea5b5bcfc648f95bd44252b778b4e3e324a88f99f9a672ade0641c34cdf170831fdf244add7a91))
(br 157
(k 7 9 0xd391a0f45252648c991c8494993031ca699178186924d6a41c7cc5d7a4853f2f48c93f94c0d6e5912e28af12a3158b8fd1d31512e2fcfd6f1f04a913035b850e2a44a55922dc254ada29a42b62e83a4c4c5df035a88aa461867e44adc8a9517cc5ca2c1d7a6f)
(br 94
(k 7 11 0x13f4c4b33247ec65292424648c9f2fd33cdc11294993771fa6f90a2a48e8b072b26491256438d45f31726e40e869993704d224f24c4b3a8d1c37861226ef3f2f8418f6465292fcfc94c549ba3e79899d45598bbe4498feb3226c642c7cbcc92c7e9eb7)
(k 7 11 0xf328e9fc2c5b8b3324a1893b1a66b725846a327e9a6b312ac90ce51d2e4ce2e839a6b522a45e66134939fadcbf1f28e5dd470559f9ca9745d6a394ef12ed564833d8c72cccb195158ce52fd1cb196b2fcfd6f03)))))
(br 82
(br 157
(k 7 11 0x3e474c7d2320264a06a90c99291751c495f2c940666b524a918f92028d8b8b18bd69a44859f221c7f5eb24235a6ad8fbc442d6e5e8fb42d171d27cc7ec610cd3569171ecf920e0ff318bc2c8fa2ed364a03151f242c5856b078091720e1662ef90da24ab5378fe83c2d932d2064dcb716efb41e2a3bd0710e8d9187f14d3a6626f5041f55244a0226a7f74a362e32cb520f2d10e287035bca616e5)
(br 133
(k 5 9 0x8baf61ef107790ebd40ccba1864af67f150c95489b5a907a1a1f2d)
(br 124
(k 4 5 0x54592b54b43ce468f8bd50e2ef1)
(br 61
(k 6 10 0x206b51071de87a9c548fbc48aa2291b9481a1e17b2347de243443c8dcb590ef788b7728d32dd6a7d24a778e543e2221cb781996a916a21cb7448e543cf3549932d)
(k 7 10 0x4896a811022e8ca7f1432068fa4e52549b4549ca7520e4b94e1a65497a2256b6326e2e45cad16a2a65a4b4bd78d1c5a95241e8653b2426f034b9158385192e598bb96a61a66f23c3c57a7f1462248f699163fc1c17cef81815a7d81b9596971035a9e28aa9eee69)))))
(br 90
(k 7 11 0x13729e4b67e4b68f0b077d1d970f0c94b8728f2c9538e51ed0b5b81a61b291fb194868f031373383a992cb21e4f52d64bbd2e5bc7c1e275ac9f264896b24e52d81f4ba56cec77a1f2d3493749434a0e0623cb71ded32825892d77b94671cb4349874d1c3e45f3c912c91d30f1121d68225c8934b959717)
(k 7 9 0x5d434819f592911116482eb248bb2ceaa91fa36ac47288fa2eb32662eb25521de7d1ca5d0671d45d50add22d521e8f9033c8cb8b9031f42c6061b463349e4348ea45cf2cb4b91747c859f30322eada4a1e4e59bacd22ad)))))))))
(br 133
(br 107
(br 73
(br 126
(k 7 9 0x12745c8b8914b6b71f4541bd4318ea9c9d17929434b439cd4a9cf63ef90da448992f8bd22445a5a5fa986d6395b29cc754e4e1cc53b1e3f31122475274852557896a24738b893a8e5f1bd1624aa123437a558f07)
(br 144
(k 6 8 0x63d1e626114a98c9c1bd16a78ada2e4efb0792be2a4493b15e438df4336837a2caf52bbc7da320ef37d0d125294331e0ee5)
(k 7 12 0x4c48f94180a624d61af90c783b949da863bc9ea4a8699af9ab8f9037a252a4697a72da4da334e511a729b58f2d1de22d173bc45cef36cc5122452508b92d5c2a66d31e6254cc792c9c234ad2f522368917798f1f27a54d4398c5df309074d5c57a0e912867c9b516122e98b98e263470b62af293692948d0ddf15)))
(br 87
(k 7 11 0x96a42ef16222a7cac5363bd423f43e9fa36b9438b353250cbd2d5122865b1b4226872107522686fd112b54a9cc26a84a44749fa36a848aa0e20269369f2955d884a5a6d1f672c849e92da1bf4b54488aa126d0491b52a3946d52c849e907a1bf4455de4f88927ad4ea831014c93e4787ea5a711cb014487cc043b1478b9ad2ad3)
(br 94
(k 7 12 0x1f309454a1bf4295f2cd067749e6368ef3a54ab509f1f28d668733ccef246e95aac47e9150f37dc8474c247da0e0bf4798bf51613179c850920e8fa62fd4892d3cc54e62fd25298ba496bbd6a891154268e50420cd350ecea9cc5097e90906122662fd74843d4c20e9642686b77c8449f32d0f9a1c2420c73a1c55debb)
(br 80
(k 7 9 0x112c92a28d912424449b4835b86d3f592910f358b3498962368fd1b496be47ec1ea61e44c4ea6d26aa39ce4624f3179b1c3686d538a39b43e53136d4c3f53236a0f433992d3a4fb1d283b96461d27cbf47ccb47ec247ea34908da7eb9506bb)
(br 143
(k 7 10 0x4686d3f52abb08d254e6c706d4a9214b5deb504692a736388d0737ea55761b4a55a9044f49e11c3d93c3c9225fa3a2e2629abf50948d0e750f963a4248831d361e5321cd2748be59a3a490a5aef5a85e642891a7071e64d4e6f918e226a7317e9347c91a2d5121ec4692a42522f9294820fd98a46952468d2943f56a898e93b1fb3d1a71731c2265a84bbcda5b)
(k 7 12 0x83a448391241d0eb514a8b1fa7ca323f66280b4c23448cf2955d8668f2234daf9588bb14348ddeb54484a9921aaef5aa242644c4da95638955aac44582ea54e6044bf46d2ea54b54184acc525405a691aecd32d))))))
(br 102
(br 83
(br 124
(k 6 10 0x24d224688d1b533552b46597b0719653d268da4f0d10e1b52621c931264c60691aa881a1e1f1f0738f9964cc8fc9d2701)
(br 115
(k 7 12 0xf25d2dca50fe9920651d3f41afc244a1265829293f86846b4e3e244792d2a9a666246c69c844195a4f9cb3383d64213310e73f368870e51d63217652911062dce69960839a643f9070952d0c13256cfcda608c19284a4db3f868c11093acfe3e4cc36ab456983194240ba91609e41d4e63c9034fd5336a666293)
(k 5 7 0x127989e50913227f0936c7c988adac933070c14fe522653f04cd0e52c18c8a530452b2e02e5)))
(br 128
(k 7 10 0xd7072fc31df611aa92957e3e60f2d146468f941c8397e7520e609f26b4885b8c736be4f34dc7c548fb26d6252abc4cd2d838a3a358226694a5a817c93321d4acb17e49df621c6731e3e45cc724e63ca44daa54a27f1f196e516e93bed8231c32e2f334b47d86b4b5418fc9df293)
(br 101
(br 73
(k 5 9 0x10d3ed191fb3120c294a9265150cec173c743ec33b9c33be6a63f42f8cef98bab4869f6e5)
(k 7 11 0x1e4a998bf428469c7d8213e5d1a651a049998b9c31d3251906fb051932ad8fbe4396a64cd8e21d3b49c7cccd3f071313e525878811363e436c2546870fe99569070de40be53eb1083988ad7ca522b454a0d3e1f30d1417cc7c99909739fb314d813f5599c1c8fa62c739463bec988a9cc68e47d3152b9d321f26082783cd44fa528cc8d1a75))
(br 65
(k 6 9 0xc1294e743473bec5097a73c1c548f92628a982e78c8a92dce524ef90da52b9e1a10e2fccdf69313f3e61a49df641c54bed5e2fd43052b9686b7818bf50c3d8da52c34529272872160bec52c1dce75)
(br 146
(k 6 8 0x4c4246626d304998a3569fb0707b0f2849b4a57386d1ce7b126a579a6c488305269173848953311471274f8491f94a95e6bf)
(br 56
(k 7 13 0x53c9fb9c1827573afc4fdce4b5f30d24660879a94c14d80fe3ad050952982e73ceb62b32d0489ae4e4398f3524e2b4f3499273ad05f31f11f2beb27c9212451d2b5cf071f241d3b47cd230507455ce3ccad5884fde71f121425e6e72bcea2dce71094662b4749c2b50e33cfd26fb)
(br 47
(k 7 12 0x24c60c342652973873a64ea4fde639c235ce758cafc7383ab9d22728e756c1c1cf4f9983cdce93049a65ce759f919a3bec7397e27ef30a38b98ead1317e83a90236ab491498948eb3f79a6e3e26236839b1d327d1ca485e6a17d89139473ab60f5b)
(k 6 9 0x2442b50e6d0912b64e99122508875684990e6d0ce9935bec969ca2b2949fd5b0711f4654748a1e47de6bf0f9608f34c849b9e323f4488c787be430bce3e9b))))))))
(br 112
(br 90
(br 83
(k 6 8 0x3e47b10e39951918a569c7c174f247d314f6b233ca5a1c0c175253c91574b9c21cc23c8ce398ad7c94a93)
(k 7 11 0x40df28739c4050e295ce22a9324281a1c92b9e9e9b1f24051a488fd4a92710149a06870cf1b6a6e74786d29463be5371f04067f2d25a90c7d0e9391d484e973bec3f898bf45691e3252b518f84fa0c8f578e973816467479075310e232e5324ad4aa033f31d270715e4c6068f8a915af99689dc651f25b2512a4b51549cc58e08790a4c90abe0eef))
(br 114
(k 6 10 0x31d3653997190cb93a5b0124648523439ce27e6d202649aa246c2892964efb24248d0e2471963bbc7395e918218b2cb31e6615e31d273f5064e45463c6464c767707)
(br 126
(k 7 11 0x475234f465cc463891a84935f8c7658c72fc31e1e4fb2d2a32d5b2524628f23438649b4893564efb27e48d312f89f9f29393849a44ad2ed0e2ec9fa7a91538988a79f99cbb3258f1f11f4889912ae91964fd5349aa63a2bc9da4ecb4f95a48451d459307)
(br 84
(k 6 9 0x21d1283d1c40ccb748c777c8c83a4ca6a7a39e3a27f1d4f61218eef3ee4224f0123ae9496ba95065a2506878ef648b4cb602a51f64852d4c5ded5)
(k 7 11 0x1f677aecc73243ed76d506d41c89a3891498915284895a8719650d5f070c94a92324d1a4fd22c777864a54a5119564c936ab5f72111d83863cc52377828e631d749071474fd8e48bbdaa122ef27ae952c54638ad9e8639b45d98e8d06d9eab64a0c75299f2512263c7dce23b3b11b2514b3d7493f0db472424867ee715a2254a6ac9df62b51d14a56a1c234a59db1ddf09)))))
(br 132
(br 119
(br 99
(k 6 9 0x1159684a9b47d98d1c468fa29e522b51d1f4c21b51d23e989f4ea49531818f911d248baa549cec9681f6628c9cd420ea7321e3e21c47e9a389cc8f975273f)
(br 91
(k 7 11 0x7d2bc3e95a2851a731e60b6911ce060da871ce86a704a91a1f5223181890a0c6d5094313f308bb03579d44a95a08d2b4e7434fc94d3df22de5786b39d0d3b22b4710e1ad5e2bca6a86872e8469ace73f15e398ad2f50e26c6b27d3cda9312620c8e9ad5e0baaf5288325292a84934686d2457a89)
(br 83
(k 5 8 0x569cc438ad39c7c1ccda46a841b4a52b5920e62dab58303143438e6bd0da3252293)
(k 7 10 0x12146444cb53527628cbda38bda9cc423a57a4eae4748317a4a8ea52abec213e732bc9697a7fa9cf429444a44939d87524c8927c568d24988d2b5424d57a7f398abad33d4d52157d0ca58ad394f39f85ea44f30fe58ab6861273b27b4b25a29663532422f66b438b88324415f3d3a91f28496a43034693d2067556b04519224b4224b1a1cc61e0db3192af68e87))))
(br 125
(k 7 11 0x2c29ec9c8731c4396e9327e468cf3055a27a6d4754ae72bc2f67e5b89aaf45bcb68e2bc9eab72d2b6bd93860d1c60c9c245211d5833f73a0c5b93f73896a4e8b0933686d73cfdaa2ec8739ea62771d29a4c4ea6d63a5447dce638bd27c52b1e4ecb)
(br 143
(br 101
(k 5 6 0x246951cea518f0f1e27eb2445d2631d363c4a51e2c11629e9b50ead)
(br 83
(k 6 10 0x930a510e49ab5823e5235323a11e439266d5697621c2b6867311939c8c9348cfc368a69b5222b49174c0c9d9362b4f13f4e6c7)
(k 7 10 0x2448d10e48ab4295826495e8f1124fce63e6069b14a438f1639fa304c746a5a31c63a6d5b5b0e75f9271d27ea1ce71ce9ba9856a1cb7818a521c2b4e66b1f254dce9b63c943a96222ef95d891ac451a24935f844a447cabc49b1d3624421d525187557adc4f4a378b244c53f36b1cd695)))
(br 146
(k 7 12 0x17aa9a068714a2250327d82e70c1a38c1ab8b739e9e9b12718236d1d263f48d509ce1846d28ec15e839d16b73241d31d5295ac10c24c4da1cc41a949360af69e0e6bd17a15a91abbe448a94818875e9b47391d528a55e84fb9d5ac1a1a9c19224d2241d6e4e1ce8b31e8e3cce70837c9ce8b1223cd0e295cf03a7afc4ec5e95a52d0eae2b45eba4e7a78ad18ea511267bf64ecb)
(k 7 9 0x18252a9e771d22e9187d2b62b351968b845d4acb8ecf439cbd2fd0627ead48d0f53887c5d9731048b05ce3045b8cf73d3d3629ef30c129e6d49b9d7e2ecc729ecf0732455ac113b50ca1cfdce6d5385e95ae727a4f4da56b959719)))))
(br 142
(br 82
(br 116
(k 6 10 0x5044cceaaeb0486873a9e9e12639d06bf2ae73a9e864fdde129aec3c448ea48cfe3ef1053b05262255e22f3343d96e513b32e52254a727ee732e6315)
(br 148
(k 7 9 0xcb13f8f99ca1c1c65b1c658f18f91f3bc43686e581a9c47cfb939214b490a5aef838fb32d8e6f0af47ccb40cde47ccb40cd247ccb40cbacf14e40d7e40c4d9133f3c63e47df64ec40cbd3988357d0ddeb7)
(br 100
(k 5 7 0xa1c844ee42fb3945f94e2fd4329e02113317789dd8453d0e3ef1)
(br 84
(k 6 12 0x47d073ec8195e498932429890da09d48973a0c8f9217da552512657a0e2bd6e63bbc4786f498739ec6f449511ca49df7413ab2c25b4dbc91f32c99a7ee72645f996639a6a24fcf14b68301)
(k 7 10 0x3c48f9ce78a4472b2c2b6628fb1c659062427f4d8ef39d4eb5053bc63e7d8cb47c8ba7ee780b042fc57bbd1f788ef131485de4f5a8e50f64349eb5aca247d865bbca9bee622fccb3ee423bc3abec779f715488ef29cc732dca17e53b9ca7a8621abf36c046392657bbc5192728d6e28c9348d8f1f7881f66d3ab2d0120245d269b1ce498fb3aa0c1273abc63e8093d73a9d8299)))))
(br 87
(br 131
(k 6 9 0x22477996419d420ccba8899b09f44987ea3d521de934c82ea1a9348b54969fa9188964844bf4ef49af472a2a9693f54d433a5fa50ca1aa642951928ca52b5)
(k 7 10 0x4047ec7ce9196304cf3f63e22c9f7dc9c5f8cb1e274afc78a028fa1867bc49f99efd8f91577c5c33cc1a188a9827522460a4d7e14360a04937db9c4067e434e9a78808f14acfc58e7e81a6e3e22df64b5212432324274a3e24289a1cfc2522f6c289a1c55deb7))
(br 77
(br 96
(k 6 10 0x23e81a9cc71d280c5c4cdf674d1c1fc6a96a898b9bc8c8e9468a756a043ce3e39606b72527da3216e89252449525d6a917568891748b9a56a3ed2916e8b98f1911799ba51a93)
(br 90
(k 6 11 0x4b4378755b8d229dce435011a477a02a920329465273f206659037394f47c3ecd281d1cb7a68e747e7e7b04923d267393124d4e27ee70451d6621d67e935ba2439df715)
(k 7 13 0x93234950799d48973872a6529465311d31522526119435cb3f4c51522606b71314548f92681a25aa2068933d2ac92064999619649a2465b3e2e73aa49899e3be7e47c9fa628aa04c9a9886a6272b2e661de7ecc5158193145526c7)))
(br 143
(k 6 9 0x12333c465015acfc7d9cf512065644994e80ca64ec12969186b678732fc8f0e6a70922d4ea9d9ac919e66992631cd65f9fbc47493f19c9fadc9fa9e62fd)
(br 115
(k 6 11 0x8aa7e5a849ab4e5355824fccf206679cac1a1a9c18e799d4932267e28674a35828aafc6089390a4e8abec9fa420e6c1ac9154087322c7f19ca597d2707)
(k 7 12 0x29cc70ef8b98e839bc98a32585d34720e41cc729e62c91432fc5b98e2dd12ef9f8fd2245f98894bbe2a3a4bf3ed821bc4fd926097ca58df650592f8b5394df3b83a4c6087e860c65cb435393f112fd5f898c851513d50d6ee577c0c24e323f4fb3bd92bd))))))
(br 147
(br 82
(br 125
(k 6 9 0x146489525a8a930439a44b53a8f349cfc7392a1ce49b04c92f6b6484e527a96b06028b0a63791639c5754d2fa84cb398fec7)
(k 7 10 0x498f15ec35010e741844b9e4a30473c34b3cb602bf0da44880dd5523053210149b05f22d4a779848a4c699e69fa3c24cd38685356a9de31f093405824065a434ad906bd0a763ab48697a31e5ac925b017890d18f2d25b0172c1c31d4e2d4e533c3987327ac13aa648920286aa5cecb))
(br 72
(br 125
(k 6 9 0x48449913551ce49c34435615557a73a0c6aa5441831e3e509ccea2851f2f4e74485f0bf17d177349d6c5490d4f5127c90d13b94d7457cf58301)
(k 7 11 0x2623e61a9321aa11f239e1a1f33d23473c3602bf16a7c8a11e22d5f2935685f284af056a1c5a9bd26f9868aaa6293192a12c220c6baaabdfa25264bc498be57b0711e2d4c131cd64c53f29a568d6c1798bd14e6993d9f9b486a245ea1b0733de24f49f8da678aacfd13210f21aec69f85fa993f54d13317e849a1c6f1460765f151869fa5349c1c4094610e1b48d928c738d8d01498b5799adf31f))
(k 6 11 0x7cc946ac04609255a89555441b2501788b5405ca20c951064ad54a9c95fb071827e8fd5d925648699f435ad6031f11f7e955193614350172b2c4846d2f4b58686d1f44faf6c2fb)))
(br 152
(br 82
(br 150
(k 6 9 0x1b4b52a460ab4264a9a3bcc5a8e6c921e54992cf0fb41c868e75b2f8bf0c28f26e4a50cfb41d0620cf3325de7f16a548b71e347798a98782e9fca32d59289)
(k 7 11 0x10332cf339c5e8c9659ce3bcd3818e939e1eb51de106e9a395a7985d55ae939cf3998e719e286839eba4ef87b042b48795b179d87f29c6120e53ca57a2b50f7393f0ff5111731cbe4a93f53ab63ef11e286a1e304c77995a3cc739e70d5484d3ecef1821ca4c6092236a9c39ea67d9d53215a75648bd1ce552d5132117a265ce41d4725264cfdf640cbd778b50cba1cf420ca760ab5d315))
(br 90
(k 7 9 0x13f4b4e718243cda3247399763789cc9691722ec965ccc45d968310da3829e1f5951cba224779d56e3a4ef64c0c339823a41a506890e73ecea6d1d2c1a383a91734be439cd26d3055a25af914e5ba259293)
(k 7 10 0xf13f52d0b11ce895f85899d9664aa40e6cf9689932c9f7eb1c4c99232552224449b4224daf36087ea851f39c4f4ba36a2a7e99c36b0522d51e23088acb4da50481a9cf240c9333c81b1d2210353bcc4a502f110f4cd0353ba582ad)))
(br 82
(br 128
(k 6 11 0x266267254a4dac11ce7d853a2e73db47dd34db2129a4a55a324c136bc42525d306da92a7ab526a8d8890b7a6a66422de52e50f918259224a9b396e7396159e0f2d)
(br 114
(k 6 9 0x14394a9c8bb2c9684496e539ce422dcc794bbc3a66a506368a87f224649136196c1c2dcc79485bd3e42fb)
(k 7 11 0x8dad51529af11df2124a779f6544f18f8e94a48da3e23ebd94bc44a5f715aa8ef23ef124a8aa7ae9a3a44909e27c88b4b49eb05de1336096a8acf5d30f0613ee42116fb8a8ef16e1fc5f63c7c63c1de23bcfb20e25a7340dde31df72918e538de8b90747d250db3d43be494a2ae960ab427ae95a8fb63815a6f94bc4a8c543bcc251cb60e50c96be44b60e8fbc4133b4cf56a8aba62ec9)))
(k 7 10 0x32c6597e4652d12272c85df470c14568627e7cbf63e4b5df17080b969e4fe3e7d92127e9340ddeb7206a19015f8809473f7db9c404c9394d64b4969ca7d1ca6d0e54aad42f8e565bf4e616b010fa5e86b23d6ac90d62fa448ca5ae549817d7a914045eb248aa5a8cb954707)))))))))
(br 103
(br 125
(br 155
(br 87
(k 5 8 0x7d106b745a945ba2a28b01549224764227d1d7ea544989f398472dd06b5)
(br 132
(k 6 9 0x8fa4491d14fd15b212a6bd9fa39d226492d32ce7569b4b1a5a65852d8dcf1d08b5b8c1738f509b56b9c46a858e83)
(k 7 12 0x2b4f32d638d560a0c888ad86ccc9683aaa47f73a94454fd8f8a965848636a916a60d0dce2a4609523d25244952a596c7415b1548526153216592188bfc47511133a8911a2c6d5247d11145545ce88c6d6a47d117e8b2c74ad22256b26422b43563aa91f2b596b84445515a9516086096b1d96860c7642f5)))
(br 131
(k 7 10 0x514e75311d2b6a61c3539ac6c27e8a516a626b214b69f23151708918aa5a16ae18dd1c739fa8a88ebd6421165d8e6f512aaf96d0c17d5225a79244a8ad4a1b05ea0e62fad5c23047a942c77f8489935316a384fd4aa7d5f33)
(br 143
(k 7 12 0xa9232709b4fd2d42cce612b032f881b5481c74d69105aa44546671d0e64dab4e2122b52bd2a2a62d4a581c74848fd425c2ad65870d8c4b5c35380a5c15ae15a8b348896a7ae136859d8e3a47666e72369182f8ce915985f8185f12a6399adc1e52a17d2218c6b4b87140438a4438a349a9fa74a32953981e4e69540536c7)
(br 159
(k 6 8 0xda41c244aa02e13fc406220a6954055e15e6b1c29581a5c20d423fc4c52a9b29622c708ca0e1216b1b485c2e7)
(br 153
(k 7 11 0x14354432eaa32ca8c0e8729183192aa16b29a1bd4aaa32e109630465d44e64d8152c152c0c5496a60c34bf31196384f50a952b2cb23d66a0e6319c4399113d4c69512639b2d2e4456e305210ba304b31d5d44fc45ce26c73c7490aa2f563d3c23af54468e5b921242f54458eff)
(k 7 10 0x202e118e5bc765b4f2121c3439a9012d65a40c80cb4da39c658b6a44bf03159a9a06a1cb63b4713d4d4485629532cb720688a5ac7a78969034b5aa58b846086d16eb596bd44b46a91b0341c2498ab2a8aba7a91b6593181c768f23))))))
(br 129
(br 101
(k 6 9 0x38457c64f504abf4e557854687257f9eb170f55aa9c4754a28e8fbf4e5578ad23298b95c210f5a98343385ea97)
(k 7 10 0xa5384f508ca52b58e92558bfc1ce7fa3a918c8b548c3c907337087ea3273294244b58cb8494a32ffa1a9c8b919a38e13fd259f879394912a4729527ab8473872ad54f19a78465228316a48a9c1fb1d489ea7fc9686b32122bc90b85fa7a8246865bbd45b8ce57bf64a2d4708c931e3a2455e6b4a8c92dd0916ae10e62669116a569cdc2fd1225b89170bd54f1f))
(br 141
(br 101
(k 6 10 0x45c46b0474aa47382358254ba63aa511d5289756c241e283a351d31834a3ab559a2eff0ad4f883bfce954b841f274c7474a7d2aaf)
(br 89
(k 5 7 0x27a9bb9483a323c64a91083ab52278c7c4754a1f30170cb46a96a24f014ddcb11)
(br 77
(k 6 11 0x49a7a4ce222a7012dc74b1e5b4f03ea1aaf4b5f231dcf37023a57c04e931a5cb79689ab85cf430539ce63a4c56a7a928ad53d4e121f24aa0297122b715ae70da99b1dc31f)
(k 7 11 0x6d3c4a6a6af91222b4e30920225af936b845a92aaf0f98fa3a1ca53474e7529fe515153945a98f1f16ae770822ca6a51124fad413e8bd0cd61d34553493cb474c74a69557c1c9b9458388ebc480a6ee196a2212220e935ab863e41d434242d54a48c9ca19075ab85ce8f056be63e8e94a2351139c24d2239c7e12445fea7))))
(br 145
(br 127
(k 6 10 0x2a43c509395063c509484e5b2a34b111d2c60eaf0b53064e4863a3c52146962f512a5996211ea98e88b99ca93051acb)
(k 7 10 0x52a12a12bccb15e236121ce3b1f08d5292921aa949d5f0723239ac60e71f8491f0a965c1dc2286cb0cb4aa131f0fa4591248835d0d2b0757bf4528a753d3747ccb848549fb0770ba42dd6625d9649d4e10958cd4425972710944adc9091f78a128d8b84888d3cc845d95ef109f57ad46aa3ac124e1e4b546cb60ef5))
(br 101
(k 7 12 0x11d242e108d192808c92a5298ed9c80a3a5aace4eff0e74d87370839ad4c17a959938236a3254c5357f85d295832ce90d1ca8bfe3b0f0e53052124ea97391d748a9304e51ca2948d60c753624eb51d25ab05ea2d4c17f9211452a31d4abf55f1704f1ea9f8787a88ab95c23955f530a9708951f55e9f8388eba42a4c18ea6c7ca4e14ae98eabc43d1d5a8475d2a560bd62f33)
(k 6 9 0x1fa59423506a1445fe49c2f8c73e4d5419fc20ce610692d45fe8d7a82a52d1d27d0fafd29a548ca6a7ea0d5f07))))))
(br 93
(br 125
(br 163
(br 47
(k 7 12 0x12a7e96ad712398b84489c24ac7c4651d998a92d4e53064e3863e1620dad55496ae196a4c8a9fa4556a2baa92d5fe08954b55c31124e465ae46523708ff35d2aa10efa09aa0deb741e3a49dfe244584d593a5ab53f5aebd0d58d898ccc91c6d524c5272a71b5a92760874aa4449321b552d50da952da74ad65af5)
(k 7 12 0x13f4b47f9ae9524698a4e1e46ba665a16b27246fd08b5ea231524f3f286938d249ce13c843b55532d418ff3d42c4d5939fb311af1123a7fc652a23e5e91550c9dde6d107299ae284bd444f510e2d5af2d17b0941831a7c88b5cb722a968d5939fa84a1d2a1432777a2449d22424f541848c9ddec1))
(br 147
(k 7 10 0x1670be41b1c9f887449f24fcbe2f43063e917789fa4602f329a11b619f97fa189ecfca8a2b434a89f06f17d8e4fa842f93ef511e2f93ebdadc8c3d4bd1b489b182655e5ed544cd44579eb4d4a82f9cc9ea9b6513fb2a4c418bebd14d3694d4498227ab12fbd6b62e73f2be02ff)
(k 6 9 0x6b97a7a82fa227ab1e66ff0f5a282a6b6ff99857d4687071e618f5b9187304abd5093990ec7a9c7c849fe70841aa48ca528d8384a91a2a48d50bfd8e0e54c92a3548d41c8daf3f)))
(br 119
(k 7 11 0x3dd1daf1f1255798211a34a3c349bcda0fa489bea72713d8495e6bc5c8f8fd0f72104496b5b37c3dae2429129cd715e1bc99ada2453b04244b5479aef99382f4de4f94e2f3b14750e1251dea07d1ce5a53bd63e3049ea7f1d0a2a433f3691d449457c8bd60a44484da53512424b57c88960bd64ef3)
(br 131
(br 145
(k 7 10 0x2f4fd0fd8fc748b931728fd2344c5ca835094b253455ebfc3e65a0a1a88c796a342565ad37892d44446a85cad7122458bd3f64a3e4d51ab1722d0627c631e27e9f2831fb434aabc4a84896b2993894ad52108ba1bc45a8f32d468358ce31a543aa528303eca5165f548a722da6f5)
(br 105
(k 6 8 0x6bc5c5e95f3f15e59dea255250f6469635556dff331ea57895495ae4cc338bf5b0c990a329522249deb017f8af35e2f4b)
(br 153
(k 7 10 0x182f912a5e8a2a55d24653b0da3ec05ca4ece524b277eabc49ace3052d9a9430953183cda53f35222a913e8da38809067f222a90a89cd2a21d06546028d8bbd44d6aea687aa36a21cb2724a4a87b1a506a93f66217a2a9cb351624fc9c579cafd091299425e9ea8daa83066a3d6a21a47d729fc3961aa93f419cc741831dea509ace645c9f29a36b6ff)
(k 5 6 0xaf26aa3a2ef508d29bfc6b8957a880a7e763d62f43))))
(br 107
(k 7 11 0x449f3170a7404a60de8bad9311fb192432507d1ca469b67f017f8538bcec41878c95094b4d3ad8398de31d4e864b521424349aa47d2546bc496a2af98b95722f3b21a8ccfc63a2f5b7fc8c1c26d226a62244ac5422495908f14885f29c8f5acfda651c5acf4466a21224456b3f9edce462dc92a1a385177ac8c8882fa55ea16b112f67ed3ad8318957a9d223e02890a147de22d446bc5217a9b6871b)
(br 143
(br 83
(k 5 9 0x1311f278a2a79305231c248cc17ab4c3c6120e7537ac6c30469d9deaf3)
(k 7 12 0x4cbd4e108d7a9c2bf1c27a97c385093051a18e8bbe5222127a9c28d508f31eb1744832a4470a2449df231e12708a97a9333cd0e8d5f8a99e7272463d5e68712d7ac5d1f2503e46d56cfde634c5bbce3a578b57088ba245abe44496ec17ac04799f2246c72de3a3a48b96e43be44798e5b8d33990ef1848b7127368f6bf22e8f25a4264679a1c6996e5f7a9472dc8a9121ae467cc5d5e95))
(br 95
(k 6 9 0x3d47a90f2d1eac10877ac8c578c17a9092bc2128d2a6b6f591c5c3d64e18231eb6f5a381b52aadbd62f1b092d1d3f84899b1deaf3)
(k 7 11 0x46c48deb0f04abd47ac06361eb251eb0179c9c495019d8873c4fd5e8fd5789eaa325254236367c983017ac5c509fa2225ec6ca39d30f84931435c21ca4651aa109f999e71107991a7ec951934af5fe4cd271e64c5a70f1e260a122d48d69c8c4d4d3a39fe93c6dea1d31b1fa79a1270a843cd0f84af686a7)))))))
(br 128
(br 121
(br 143
(k 7 13 0x35ab52214ac10e725cd65289739d36b505348ade3a3c43c8db212441f5923546ac36b28ead5ae16b1d1a48e847b4cdb2908734833a6d26a9141244934d91a9385aa4d6ef966cfc3e4d35a98235c60bd6422a4c93048e9f2b596bbc2467e4845acb5ea504912a2a1a5c48add9a3349105b46ad5ae2d42a4b523c8da0b343f87f35a464eb3)
(br 147
(k 7 10 0x889ce6b11e7d9ae11ea94459a9325a4756a890f54451a18ef58e8fb73a949692d39c545438ebd56a15b2d3d59af90c727dea669222ca9303f8d71d48b9df6112f57791127a3e63af553b043e9ae2b42fa3522152ff13754c859a968b52945891a1528da093ecd888174be35a45ce59c90d0deab3)
(k 6 10 0x1f6ff39cf519a24e3b2d23a27eb511ac13362218ea504fd6522c1738c131deb3329e4dc63d3d9a18f476b8c107daea7ab5059d1d4f4fd6ad714f54b36221216bd1c539af4f4ddeb1b)))
(br 125
(br 153
(k 7 11 0x11f19688888a6ca96391147d0ecd12665866a5c66a5a878f8b533622e1182529c26691d498ac9528cb362218ea51cae118ecd65d1c5b8af16ae1232cd16a549192a55e66a1cb788cec4fd5e29e58a6ab511ac1334c788bfc3865a18ea52d4fa294ff3855a0acb04f94887f52b1e3a122c1484245f2165831da18ff1525ab8622e7)
(br 143
(k 7 12 0x66c552d1c31b22a3bd0e14ac114a26ad48e8d2913368e4b45ac5452b05ce2a31d1f2cd386a6730ce6095e1834739c3367f533993f54e369324e11e3f8ce910915ba4f154b63a244b516b2d7083f9232725a93c74548938c9b59ab314a8e93f6695ea3)
(br 141
(k 6 8 0x2d22256663d1ca98e13368e2cdff110c77f8630e1a99cc7099ab3a3b2caf096b84cd25b1da3947167270ce4bcfdfe93)
(k 7 12 0x3f88d2c5272104487b3f8f949c74579ae669c311968cd0e73f8bdadc96bbd271d8a82ce76739fc669ae9d96e4edfe2cc579fec173a4e43370a3658304b531d9657d8c5a98e24582730cb39cf257a8cd6146475673b1828a899224b30e6c17fb2c418a5518b1a1b9cfe51c6a9622c5fe73d6c738ff21a8ed1ee62c47cc76776105292266accce398378bf3f51dac7793f5183394cd745d0d2727))))
(br 141
(br 122
(br 89
(k 7 10 0x2d521242cd11f41d1a1f2cd93d1447cd749ea61ec44b4e8f2d11a9494723b272a729488b4c95297fd0c8ba4e474acc96fe234ff126358fe91a186d534f98f8488a2d85515a99af914e2a37f3fd4e0f3b276a3894d1ea60daa9112b50d24ca462f3d)
(br 169
(k 6 11 0xc1a18c16597f270c12c4890ce93658cb0931fd828fa1c5c5f83ea4d968fb1c4697e305128f8549a6cb2d4fa126b5478b5a1847ac59b0718232d1e5348d1f2cd8fa9c6399a11e88a256ad7)
(k 7 10 0xf24c8659d4b154a5c3556e5aa245496a1432ea25aac126627da6a18b7152a8ccc839162253f4313ed32590722c9f46c8424e6e17e8394e8b16a9f9dbe46b93b27a9bd548f499374f44d8b1548cd46d566635ccb13647b047cb342349eac6d2ac9257cad68717)))
(br 124
(k 7 10 0x4dd672d05acb5c22341f48a4091a9366c7c708e149d9a53d1f31c295672796907384638c78fa0ecd65d4c24e6e23a5659b3365c5c8fa4e0be931ae0e2863363f2711659cdca196624470ad527073785a99b5916ac94f8528a58eb048ead4a1c5450d3749b362f3b)
(br 120
(k 7 13 0x11541d2a5288f60d0c234d614b4314b073facc35b5c224b55985ac5d1e49cb75f89111aa583a4c2fd072cd4a6bcb42d491938a19a659a5c5b9669121a46ad5af1f11f1ac932252a24d4a0d74323e935aabc27c5a8a746acdfecb)
(k 7 13 0x23ccb35c88850e4e6b9b676b31ae57a233f17e25d3741d661471ad32b36b8b70d6a1a9c0fe46c5cdabf0dab341d261072ce4ea5152cd2d2e11124cb5e5a16a6096e24d33639339ba6c4d94a2359aa705498ee199afc19a96d1c2d68e3fe8b27ad9479bacca0866d1e522d469ac4da1b4c74cb5e2211a548a793a944094a0f2c14693354b34a387f93a0e63b8596e5))))
(br 105
(br 153
(k 6 9 0x7aa9c15ae13d453b353e2bc7cb362ecb0c13d48ab85cf1f0b51ce7d578568fae77f8e515ab5708b57a8f514e8d15e65a1c7fa5c54dea57a3d9b07)
(br 157
(k 7 12 0x24ca72d435eb6890a75abe453b0422ae71272765890a646d24e90a247299a908dab11fd664544c91258927216bbfc669470fa936594d3e4c1778cd2d42d4958a96644d1c936bc5c658ef35e9e1826bbbeb6554938b56bd6e230f08d2b46d475ce0d79fad4c17788d2b5e31f)
(k 6 9 0x1fe579cf214752d167608893e4c177835926ff83c9c939ae35d27838305ea579aeefa385a982f53842cd1f2773c7c359de6ba227392765866cfe3f17)))
(br 153
(k 7 10 0x5a98254a9454b843d4569cae108d60b353e3d4cd2a49b3858f0f060a34a95292d2345465a7d7a83e95ae5708609cb53159b3a8ea9a7d9b07033aa4c1528c11513893646b35f20899e8f9a1ad4504f2cd0da2bd1233551112af32aa4c17a8af0894694154a944694154b35cb17)
(br 157
(k 7 11 0x294c115e49d821e4c173c7c0cd599e4af19ac19384c8f260ace42ff14614e63a1829cc63f89719aa739d0d670f19a5a836c84b515b15334f25790f4548922a936088919a6b242a091a9372c5c3f9273992d0fa7f0a52b48d60d147a94a234ef3ead52616a66d44af26b2d395462d4379b4539cc2359a70a5ca88cd609ca4b4e5369fd6707)
(k 7 10 0x14b150b58a94a19a5a8fe79598294c6b560bfc4564e38490a95cf1f1ea93890a5a608c13fbd454b85ce304454b33c8ce60c9dff0f0cd3fe4a8a81e51a66bd51d908b111e438cf5b22a6b0f2729823050e294c133a4e4f17)))))))
(br 88
(br 153
(br 102
(br 101
(k 6 10 0x10708d23cea5693f1920e0ff074f849cf254cc61ef511e8e88756bec8795a1267934cda4662a21c3fa7e0ee707b234a71fc8ba3e1e1fc9321d5a20469c8d3ef9)
(k 7 12 0x1194945493f22b0348e52545f239e333722e7a8f3928f540cf39ba6c4b8f32f84dc3c4bbcd522b6321e6479373109728d5a79d45f31f1328793e27ce55088712e714943e63e509ce5f569253e5192527e9f272c8d1f070ad4392e26c8f11ea9246f99b91d1214467e7cbcc4b4ff24d2ead388f539ca39ff1d1674fd32127517cbcc24d2d39d32e52fbec34eb61fe793943cc8c3fb4c763fe8639526a7))
(br 122
(k 7 9 0x4f9e6bd11b2d0a8c752a1acbf17c31d172fb2d1a1ec8941d230a6c1e8e0f69f43e2245c6727e46cb3eaa41f5527c85755311504ad9f251d1765d461e53498aa529117a8be63a48c90a243ec9b90aa4b3ca4a8be5e6b5)
(br 112
(k 6 9 0x40ccb46c8c17c977dd1c2d54e5f874ad4ff4d891a35970f0fb5a90716afb9a8b57fa7c7eab47384aaa5f6e5)
(br 127
(k 6 9 0x14e4c51eb52a48195e5484dc3c7eb256a29d3772ba48891a5e95a7e8ad262fd72c1c5697a31e421c4e944417a7d388c974d456a3cc9354863cecaf39dcafb)
(k 7 12 0x79a2e4b8889929532d5245c4461e649cb03111a3bed6a40ccb2042d62e931523e4fb5a88fc0d2e8bb263a9b20e1971941dfa32c7c892aaa6b32dfb0724efb4f93747d0724a2330749dfa5147d7490749df6b5649073edca1238ca3efd26e659178fbe43962ee924e24d234bbee3aaf)))))
(br 143
(br 121
(k 6 9 0xa93f47e9271d242247292a2f95a87b1de972cd52f506d9088e92164cfd6ad71324a67e1314daa4918879fca4da17c714b84992ea95993f24673cddf2cd)
(br 145
(br 132
(k 6 9 0x2a4234951c61e1cdfa9708f66952639461faa71ae3f4e6950de349c52f1d12e519c21c34d7d86729c258952b4e69715a51a1dfa6d24a6584bb34e235c6d4a91d325faaf)
(k 7 10 0x15e755447095d7ac3c8e87cd7474d461eb5046be5ae7a8e918e4956af970cb4778c935d5e286ef3a63a0da950e94aad5c315087cc552949197d88d2a27125a28ea2ad11e4b551569ae87a65f2cd07d262a91518e95198be423e3a56c659a2ab310974a96a4951b512aa3388f2247d234971d12ead708a299b190ce2552f1d0978eb255efd))
(br 105
(k 6 9 0x9742464abc8aa122256ad712a84952112af3844a87d4491141d1ad75aba429c978191d52e2e41c659365999c97a9864a5e76fd06d14e9766846b8453b349b8785992f09132498a34bb355ae7)
(br 129
(k 7 10 0xf903bea66d848fb2cc29ea6f966ab4204af136938bc740ef439b6128e8ef2d55ec911d8c8a6a7a779b6123350994866c644a996a918ee13bcfd989311fa66a6466a12709b431c963f4e6254ef16aa74dc745196a7eabcd614e4dcc457bbc59bd64347)
(br 125
(k 6 9 0x3f4f50e62a566cd0e659c2412efd37863cb50926e1d27398bf6a62a2fd454b3aa72d18f09a3c74708708e61c52697087639b612179969267114625ce7370e643926cb66ab449946c9)
(k 7 10 0x84909569092bd935318e73d8c66836ab6123255ea31093e59ab31c257a123be2a22ecd12621d47097c87cb356743152083d4cfad75aa125342a46bad4cda9c1c849076692554acdea22a848f53856a43d9b537c90909939b34838e70f09366ab5cf1b))))))
(br 163
(br 131
(k 7 11 0x59a2f512bc7a9fb2d22a11743969294667efb12966935495c23345a953297a8e1499152a4e53344a94e1f4a68bad42f5eb21a187a9e4e51ea7faa494a32cd59c6c7a95e5a99a44531728a8c5e5a2bc7096954bd64208cb2ea2cd14265b845163290abdfb23131495fa12a65bfe4235e5a3f52d918669c2e70b557ba636d3)
(br 125
(br 54
(k 6 9 0x8cb343f6333f1431aeef948cd22d3f8cc548e9ae70cb419315988713be5214649cfe332708897dfe6b8a9465c266c6c224fe40ce722a9fa4ce231d2a1265ec9c63c0ddf09)
(k 7 8 0x197151972716a2b4cb11a3e97cff1b07f3d8939fd660be2d4e31b4b90431e5a549ca7e8c70e29722a93a3654531466465f66a642f9de59866a8c8aad48e1cc49a5aa36b8f528c8dad4848bd91bf5034b9232cc4acb454bd48aa5a8db2c4ac0d8f1d))
(br 145
(k 7 10 0xbf848af2fccb0af65c0e32fd0e629cda668991a6486326d6bbcc25e124c8e52f4cb8eba449ce12364225caf84927668bf2cc2195e484cecb54894abd6af5152458e535cf54c9194c47ac863a050b1d1643b844462a444a190b5cda395153f48a89523d6a21dfb1922a72ca450cc935eba555438e9fa1fb555349ba875d3ec855eef)
(br 129
(k 7 10 0x4ba544568611d4bd0d2a9b232b327a4ec66ace322334f988849b4e9a1a9c8a9155788ab346d539194543d8db314d872bfce115a799b567371317e8e14c5d206754acdeacb23a90836c667e4a5093851d8a84d98f1d1c24d89b439b662ef)
(br 141
(k 7 10 0xda8984b9c7fa126686d6bbcc2a5e6b31ae659117991514e8aa7e6d73c641fc739375ea5caf849437288ea548d1f55250c35d123eabd6ae90a92d5124dcd716b434b8b4933214241569e92996a933566f5)
(k 7 10 0x98b1c1e62e9322ea3087bd5523d59ab32428a8b33f5157f8fd1eb2111d74c562e146398db31454b387d0c24ab332c90b5e7632c112b574b5e2e29e1e35c44aa4369f50f24a226628ac5dded30da7e8b390850e5af510959c94669522f4fd3346d929df31878a1a9c9fb5c35cdaef0a90cecd92ace4ef3))))))
(br 138
(br 125
(k 7 10 0x18eff196739cacd35c939437f9271cc4ac0c4fe0e56e4ea39d857a3a9715ed70d75195f27919ac0c99ba4e6d8490332e3a0cb56acdfe11d65cec65c9c5351d8493337669fc8499a41d27648ad24e779b4cd7293749ca1bfe3a28dae93)
(k 7 11 0x1191ce464c97ec1c8b9ff4306b997170daff988b332cd78cb4c9b9fe738d715ae52aae78384dd438ea54639f44edaead10735cfab574c6c849c257849b34668da1b4c2ff0dac98c931475df0306932e3a196cd14e3fd926d1969babc53b5e32222d71f31d14335abddf23))
(br 148
(br 102
(k 5 7 0x8191b73c648d95b1333779bd443dce26eb348c26cdb3f79c94969432ce366992d1ae56be64707)
(br 114
(k 5 8 0xff4de0614eff35e3635e46e925a738739fe6efb1f6799314249fc76062be46ef)
(k 7 11 0x1a679a46ef0d75e91b1fe8b56bec468bd7c8578e2fb15aef4b86a9f431e4a8d1aebd1ff1d2a848cffa19a725049c9c57d0ce2fb1f62b606206ad79bbcdb0920e7f9e61366d6a8f50b32f91d65bfd1aa920e7d87d7f898a6e1e0da7dbfcf57985e91a9695b3ec6c35bec9ea7e96bcc909538da4ef56b92523681bd4fb3cc9fbfe3ab5)))
(br 54
(k 7 9 0x1f6d738464aa4798f343dde325f6445aeb521e8b95e708b332dfefd034e2e9323a8bbfc779af2332662e504ed5aff13781bce322b50f3cc799ceb31e6d79293143d271a7177791b237371924ed267fc9df709)
(k 7 11 0x5150f21e553944394efd0fd8ca2e3f6469711a43cfaa91f6819e61ae951ae8d919191ae53c8d2eb51ae12eff7e87ac3d5248dca990ff7aa8a1e67dd456a2f4c927eff22e938492314f0312a9372c748ba0632c7ebbe4645cd33ec8ec0ca2835e2e895ac6c1f5523bd6a325fa729af23358649ae72a247ebe526af)))))))
(br 83
(br 153
(br 96
(br 102
(k 7 9 0x919489bd042e9331d8cc0c1070f1369f1a627e4e754cbd49290f2b63e2368fd64f21a7072231f4c86941e5247c4fdcb1b0ad30a2253c41cdd4372c0e32e7236186067aa1a4a4aac647a9ce65cd60e2950f24654e069115381ab63ef9)
(br 122
(k 6 10 0xa993f1b0f2449f2f31e627a3cea2792256a11d3ccd35152a6c1e4e95ecd4bcad27c99627cf979c9c1d8c63e4da43c7cc74f310d3ca7d6ad3)
(k 7 10 0x799ce3cce7568e76a821b4f8cc0dca48d1f23ef393a444651d819aa32d0323e7985d81c756a40c4fbcc8da3e819e71d56a6c47de226c5fa3e692528fc75e634c9ea3a99738ad1e72706686893d64aad463f1d7c91f40c69b9c43e7a1fd5b3b1438d9ce8fc75d2a50ad948bd8385ea22f308ed3d364a68703869032f4ad4745e881a6d5a61395d2ff)))
(br 105
(k 7 9 0x669fc5659a7911a499ce334918fadc1367911d8fa452a12e9b568f14749d996f952b241ea73c3d27ad8930a574b2c4fa1e79bd4989d2e7a7887bd4e93cc17ca5226b22b5d2e78f83394f3f8ec7392643cfe0eb5)
(br 114
(k 6 7 0x11941c7f99b1139c88a3231e62f31d2336363360ecb1222d491988c92a2998e8a54c5157491d0f6e1262474da911323c82e9b51548b363303)
(br 141
(k 7 9 0x83b9c2f53d5aba4a18a1b9d221f274b2d371d1e217af1286b5748bd83bfc3c9e231d223a48f95b47ea647d0d3a58e4fd456af501ed1b2983a3e0739fa44ad27e32265297a88d11e186aa2aa912b63f5950c5ba3a56a4df2cd)
(br 159
(k 6 9 0x2f5371fa384fd6483fe3b4323a749fabf14ac9488f9284991327cab45e95a7923e3ca459a464fd1d2e1262869d29b0c970c7c399ce4a51d7fd0d6b03)
(br 168
(k 7 11 0x64b845ebfc7f8e917ac92a8ff294528ff3d51a5563bc45e8f51eaf1639e4989d23f5428f91f1127c8f552d9c9f1427ab1de61f31d3f47ca34ad2868fa9e7f9253a4aaa581a44989d23fd7a8f9070f93a5eb0f65852af4e723b1f0a5348f2449f2f579ad427e0e196f93fe462b4911ed231cea5099244ad8c879244ad8fbe606cd)
(k 6 11 0x14a709ff1508d709fefd11f3d5e6b51ea8fa447a9071f2a393573c3d9a3d4fd4548f91d7c8931922b4c23e47b3aa6c8998ad44747b39e627c91f8ab36062b4bd3f48e9fe7aad5e679)))))))
(br 143
(br 121
(k 7 10 0x11b34c2b4bd6b8bd7a9e469bc46b9a6fd2068d9a654452c0d1b5f8f13e4d56487946ca559a447c9665291b2232149dae54479242a8a24485a693aa329141a8be5ea1f2792ce59d44d38ead440d5a1ece75290f2869ec0e3a4753d1e425a229ea248ea7a9926a40e7af97a889294b39de59a444a54d4f4da56a1e4ec1)
(br 129
(k 7 11 0xe13d430a7b3110e545f24684fdf2cd3d5093693d23533231f2335321f260bd4cd878d3334e12ea369751b5f309568d326ce108736c2593530669fa5698662336520ad3491b0908d66bf418275aca521d612f5368a53f4235227eb8448982f52a646b3533471362a2709de69d4eee27e7348d6e26c60bd41126198bf68f1d)
(br 105
(br 115
(k 6 9 0x182f5424cd06d1668d132cd9dc3c3f96a4fe771d19a166a523ab523487a36cdac86099a8e97d269127e9d94b46c2d9093f8cd31d4d3fac8669b446cbe912d526ad)
(k 7 9 0x15a66d048d4742b4cd348e93c51b1b28e4feee4fe3a3a5091225a92f5919d1b230779fa6da3860ba45abbe8235c2cdfa77d6436a4d1a16aef8ecec2b582564c95a89110f8e840a455ac120eb5748a3b3421e9966b043a46787a3a6bad5ea47486a3aa52344d99265ab5e353))
(br 145
(k 7 11 0xcd296f1157708f927759668cd43bf5150d71cd8e1cd2235d1d5acfc294ad235225a85ac3df226446c1ccd0f26693b2cd3f48c75fa12ed778d442de1e3d5dec11f27e897468fd369432f4ad235e24ee3b09)
(k 7 12 0x54c294cd879098eacca9873c3d6743066922f95b8d5a3891738ad15b5915b09a181b54a2b59a434ad335220be914687ad1d369304895ac12d44cb344e731ae3c612424d75e98e13d789357cb25223d48abc47abe56a22ae72525dd27a0a6af96698ea64245a89746b5cf924e2466a9d8915b89aa4f53132d51228da3bd5671b)))))
(br 138
(k 7 12 0x2a7071ff4334c50e3a2b473a443959a99137739b6321cea50e5598bda1bfccd83c6c9e9fa568cb8e836932ff8c9111aebd77c8ca395a3f41b522cd1cead3087fab41b5cf479e9294dc4c8ad334db3b72937054d4798a0d4a54ce15acf4fd26284ab5d22a6a3cc49ec8c9fa8e91c75df03)
(br 148
(br 129
(br 161
(k 7 10 0xb50751b61a2055ae50ef3e4e59da945a9ca6087c9833b39522244b527ee51cac14dc744754a5e8913bd1a3046d0e6ef56c241e6b346856a46125a58214a52d3f48c35ca4fcb4b04e55abfc244ad9f9827c84891b3f2cca509b48b05cacd)
(k 7 10 0x19b470d330426e32e59d8c109b6090d46522e511936922cd2d67f6715a909311233f849314249da7f1d7293b17a56c2582ef2422a2aebfd8215b313fdca2345691a830e64d9b6121ce9b0f948932b7464424da4c9068d0998cb959b37))
(br 141
(k 6 9 0xa5424cd3fc395d283cec35cff33633112a6334ffad8cd093488e73fa18ff286cd83b9c1225acf6b62426d3c4cd1ae8ead43591d234cd59a469e4745463a34cb366a460ef5)
(k 7 12 0x19a60c1c474ad6096b430ad60839dca77cc61e83b4c3d642424778d246c4442696e78786acc4f9122c10da3e4b3488ad608b35ad946a91aa14445abd64ef31427a8529aeef122f5908ff41d3f34d6a1de798f67ca94ff608839febd32cf578831d1a36c94f584848b4d0910787be59b23)))
(br 141
(k 7 10 0x52ba4f5122e51eac116a728a5244e5748e70cb2f6a69fba6131d10339cf55a8f5609ca08d5ea2281bcc3da0635ea6f5196ada6ea1b9e126d1fe3fd7a3fd96424ff7394734c234d5a3acc338b5ac9ab2329e87d4deaf1)
(br 145
(k 7 11 0xef3cca13d47488d5988d5fc0c7c9ea8e8f9354f3938d521c6abd4475d27ca961ec11de7a8235a711106e9878989c28c88374dbc879e75947606b50a140ccb7f90370bf47f8ff5e9960d777d2d2743deaf1)
(k 7 11 0x294ff23a3c9ca849ce870f0f92d4c19d87cc761ed3212167092971d878f9324b314a6ab048c9de59ad422d9239434c256660a8484982bd212f593bcc7f8912b4e59d93b0c173c247e9225abfe6e16aff28679c264a14a2952287b04294c11de5d38512306324cb947c9de9fc263b03)))))))
(br 138
(br 73
(br 125
(br 115
(k 6 11 0x8b424c12d4439093fb2c49d4a26f093fd2726d5a2b49123e4da659b550a5938b52528cab5fe2dc60a0e12237194259b472624cdfe8489532d5b93b9451c711fe4e51d374cd6e4dd371d)
(br 163
(k 7 11 0x3fcd70b756a4494a941d4998cb34668cd848d72442463212e3393532cda0914174fe7793666a123349b426ca1275295ab33048cb36826913654cef14b617487114a5a9fcb73bc5aa6e521fcb712a25ea62de06713be131d13148877cc53628c4b8be37a2dae26c7120e12d5)
(k 7 10 0x12715e28dae4b53684cdc84a828ec7c488974ddf210ef9212d564941355ca0de8b6b92724f6729e4cd1fb3ade3b3b26659c8ebbd2e2b4aa9921377b8e9be6e50caf12264bf47ec760f531ae26dca0b7ad92ae5232304d2ad232cda09434ce3aff)))
(br 141
(k 6 9 0x3fc9b858e6f3b93be47099a489962b66ee72864251d50e2ea7870b9d1d9bba4123270cba9c25e225cc749cb77c84ac24cd2445a996ad73c7c528913255e3a63a39d1d395fe475c307)
(k 7 12 0x49cff0ef3966284a827c8a319c38a5e3b1711da89fa324e5475d27f8ad3251d3960f3b20e3a4fd1f2475d29b8bccc35dfe8f8cb11d659cf1f2b6384d6394be65c1e66d308ba0e621cb3b27eb38c93314739e6719a787ca544a906e9a184db25473fce717e5985aabd06e99b884be47ed1c136fd98a1270d4c64a3a958f884c7470a6284a3a418bf3f18f5317a35494c756e63d1ddf03)))
(br 63
(br 125
(br 102
(k 6 10 0x6924499ad49d91139e66284e7ad8a10e6e740e6e51d5554479304a8a6a93b9596991276593149cda8e8a12952741c249d91d2a28e9363e4de064d596146b0cddcef9)
(br 82
(k 6 12 0xff4ec4dd0794a2251d1f41c568ba96cdc8fbbe624dcef20e13530c141881975221a5ca264639826956d0447ea632676f9063db6762dcef8f8b73be071d13763a0651906e7)
(k 7 10 0x911744cc74849326d099b1d327d0c739d32508a139d0348b5473936444cb266e77f8cb20673a4473a6e3ab51471076b324e79b8e79391f40ce726e1a464c0e8e73a6e3a1df1f4eca99de41a847786aaa66d9bc0c9a88fa1ea6cb0a39b99641b9e12304b31661a506a1132cb39dfead)))
(k 7 10 0xb345c17c9b73c7c1cecd3feb7073bca7ab645e8649e3e4ecaaaa6e70e77f8a139dc35b838f904762ea55f91d59ba66f1b26650d068f90916632536fd0e142506e99b831e131f2133717a4258f4777c0c40dde1928ead428e88b9d32cd1ce1a4e7849357c992ad8f8e12524cb360ecb))
(br 143
(br 100
(k 6 10 0x4892f3348ca314ad323681857addf73714a127475fa69abc9b1367ea1d6acb09b5a869b5d46474e14b8fb40d1b5452295)
(k 7 12 0x42416651adcfd7d85babd2a48d0312ebd16e7cad5de2d507146e70b5378e191a5d971d0b54d8545d2b5529c30f2e21a676988ef2563a255c253470a4e57cf54115e8ed45f214a2dd7b3716e950b78ea06ef84a44748b716ae91435e92af91619e8b5a6bbe462d4bd22e953bda6d7))
(br 125
(k 7 11 0x3bcfd2dc51b5c98a22649d232c9390e6bbbcb222cc11b4476062dcef5ea44505518ea62fd378c11ce476069123ab54d88eadc529c46a97a8316e9522250a062457aef84d1c7f8978ea124d9235b8989af3f7e8951ce1cd7b5b212cb9386597a50c9c8e8b0af5af23779ac286a6abe4e2bdfa4c56e39cb21032bd6e9525a88a0657cdd3733)
(br 119
(k 6 11 0x4a68f2728f170b798a869b884cdc2f46d4391d5bcc68f030af3851d35ec22bce135e220f9939c28e9d22f5af611af119e8d71aea11ae72abcbd0e5579c28eb2e8723)
(k 7 11 0x35da69987eccc1f6628ed0c99899b2e62d38b86bd0c849af179186b9cf5b22ecb1476591d8b8b56bd0c245c3378d9472ccbf22ea3b2c5f92a51c709fb3365cc432e8e45d47349f3430835b9fa295c33781ba49697a1ae4e2bce7708fd0fa7e9cae16592d25a7397a21d96324e557ccda707))))))
(br 143
(br 68
(br 107
(k 7 10 0x12a7796b2d12b090969c68656c955b94b4fd2d77bc4a992d598a9a86b5748630634896b530e2b378c6c25d660db2113d48bc44f5222f52efd1e28ead67e2d49ea2298bf52177bcc968bd2d6820b5599bc4f17a4fd6a5fad8e9425212a6fd24ca9cb4789fb174a8f13f4849317eaf49092d4854157ad5ded3)
(br 121
(k 7 10 0x12d3f477b047e9a69515278a94788909674d2f4fd48c9c5e86f5a9376086f26d2e24e9fbc52d27e92d45ce304b5152a50e62fa456f1d0979089112d77aa56e5983be9af91df4128288d14b396751223215a859d6c81cdc5044b682d536bbd82f5)
(br 100
(k 7 12 0x2bce110e40d6e474af34dde74a442f5f7210d348a3a6a848c9d2334d4af112224359244b0aa31d5155e6abf4698f95289134e4e3a49382d88e29a1ea649eee691035b9ec49e4af9578ef2a245d5ecb16e779fb0324e7e8b7a8bee3ab5)
(br 72
(br 94
(k 6 7 0x93b4c779a75d0c669d44939a677c248e92340cd398bf434eb684859a06b77d9097e8c1206af2070934ddf45)
(k 7 11 0xe99b9deb70819dea95b82e8b736becef60b5490a122dc2dcf67cabe7a2fcb38683facc3be0615f45425f6b78ea94738737d8fd9187ea1e0621c2131d1f28eabe06699bc69a067b1093f48dd15f646d36635ba543bdd2788d53e8e916e54ea269bd527869274c5fa16ef91fb031ce5bbee3ab5))
(br 135
(k 7 11 0xa934c54d6a6095369966f53844a9032ccef7a8b33be1270a5c23dea849c24d8a53844bacd96304b505a94a5fad936425967f69b9c1cdde17a733d4a5599034dadc30509386a6304f17785a982f53860687)
(k 7 13 0x304f14246a8f12a4fb451ea8188d69c849095e514f1484c17a8d525430606ef12ad3849b43c54a3bd5eb505ad655e34e12fd0af7e85ea5c9695eb777859a676712f5324ea29331c2b354e5a0ff7b28e1217a792bd0915e84addfb371fa9516a58ca35bbbdf63bca89f27ec5c3f64a3f52a282b51314a5412faa50977ade06304b515efd1fb070f13f52a5a8ef3f57a972a2969515a9e2608a584b9d971d))))))
(br 121
(br 124
(k 7 10 0x2ccbd0b78ea4e1233f6bbc41374fd22b78e93f13f519254f523650b79f9cdaefd0914de3a2f5eac12a2a086bcfe1a2ce7ea1c7eb5c9fb9c59adeb61278e9c49b3f4e709b818679f966b79bb3426cfd4388d26dce5ba6e1df2d4cc99d45ea15122ade3a123253be4eb5)
(br 89
(k 6 9 0x504d514a66a3b3719a970f5468cd29e918eadca2a425a92148b9c48894a3acd244b59b8cd2448daa64b272427e99a23522d7)
(k 7 14 0xf11925e8bd69a444fd32cd0a934ece1ac3356e9b818b725abd7782f8d7271ce5bc742de3a738d22dd3249471548a934c1224c97dce46ade52cd132949924a59ad79f9b4132cd1c4d62f8716b85abd4d777a5c94a3a2d5cea50d62f88d21cb74d89fa064748d5ba6e6e23b030cd349521231d94cfce2c1)))
(br 115
(k 7 11 0x549a674a943063669bd46086d7d9a7092121b636659a6cd11b34c4d2373706b939a725ae82792e2d4bf1b868c10f93392e3e4c12fc6cd366a44608e149d6a26e4aad493b05f612998a0eb506b66b05a63047c86d1f27f60b3425cda519533fc2596ad066be474b066616b2532d336997b4cdf71d)
(br 139
(k 7 9 0xe919afd1fa74a6c7ad047aa34304a9a89fb1d06b1229b3996af904ac74d63c483bf5ae4c446a948e9e2c14d92177b4c3e54a3e59a0dac906d64be61219a1c49b60be52d1d27cc248387525a61267517cbf63acb)
(br 163
(k 7 14 0x6b9ded31660cf5b41ea6245aa2a707748659667f4847aad425cd62f9669178c6c60895358a092b31294c14d96616a1ac9b36cc4a577c0c5992e0ce751fd822a6c139859a4636818166ada2a44c1075a095348b344bbf5323f44663654a5a4fd1b668b760d0427922a09a44891b1370333a347a9c24a52225612d5368a35ec5b92f038ea0efb)
(br 157
(k 6 12 0x3a58e5b8c77cc6c789fa779f2698734cdf75516a0fea5608fb2cc3350959b2c84bbd2e212fb438ef5bab4838b55950721cd23edaa19632d0e63c24fd14a3790eb57cb247da0e5bc747ea42d7)
(k 7 12 0x1ae8d1ead547426c6b2ccce35d1d244bef91314fc5f779670326e2d4912cc9725a849b55a64a3afb0c741eaa41d5a384c749c70c1d926b93d27a992a463c2469ca44b8b332ccead474d71f88e922749a69b49c33469c74be57a5c5155e34e4e3f63b0719ad7378c909b929df030709fb3383bed0f53)))))))
(br 141
(k 7 12 0x2329b2327aacc39dd27ad0c2a48eb04b5a39471829729eb708d2b582e738bec1fe66b9e321cf091ceff7d8ff39cf317e35567477ad6c4d9660a14899abf2cd6e136475674f63866afdcf251662cd2e3ecf593874a4b4f638f91fe66b05cecb046cecf524a3d53b3fd452cce2bd4886f196a50cba08b573bfd5a3559227ec12d45152239e4271494a9b2e3b07)
(br 129
(k 7 13 0x26e62c10e55bcec8c96e73cfc98a3292a7eb316e3a5824797e424913fd662627c9824667e871827ca7eb721ae74187fa1c2cdfeb70c166a12e792d0c529669888ea6d828482d5ce9b4267efb1574b8e59889dc7472a128721213148a6c5f8eade7eef2627a9212d4245664db05fe0d246bcc98982e715af96684d9cc3eabc4786aa44ad3cd36599b4a39ce7fa0e1337)
(br 125
(k 7 12 0x8b1ea73c8490a133b1464756a2457b28e124b4649ae8b42445acc7fc1c569e62dd435ee3ac190cdc73890b5e0e2d54139c3cd8219d6a8d7fcfc7fad624272a135b9d8ef1476b1095197545d6f064dc7132c48bbc6ba7e5793f84a8c4846f0db09ad9de8ba18b32d4c14b45abd445d0de72727e39cff54d3f338ff295ca41c7a94a395fe8d16af939e6a1834713f7fcdc60add364b4e53047fcfde733)
(k 6 8 0x34c4765a60a66324ad1eacb69c1c2b4bd2d60e1834315b3b65bfc2dd259f98e0c12cd1b214266e14f7aacc6392266b5c5a9066b85ac65673706b63bbe4ef3)))))))))))))
(br 93
(br 94
(br 107
(br 73
(k 7 9 0x950f94688f4a5432512d455de5b0ef57836a3d4283086cb509749312a2ff355fb131ee2b4b17f95b9d8fd21af985b4c3065e4b4a1a8e9fc54da1aa94c9c15f2944c246ac552215b97c34ada7eff90953355fafb)
(br 91
(k 7 12 0x3da24698f9379dc4090b44daa71a0c9487934cbe1ab4348ce37cab47a9fe246f96a8893a4f971a5446e861de7ea04ff356263fc235ff3f9193f46dc6a70f93bc833ee864fe4689a3627e8d7f88ba7e835048d1d29f9ec8a9faf971a84868a1a46fb38e42262e37e84b5072344c485f677ca51b3fd8299)
(br 127
(k 6 10 0x1fc41a649523611a9ed4e4654c8d35676a70fd4789a95348e629dc84fd4c9171c6899fcb32a284a0c9da2d426f069a556222a609bc4258a792355a2a69dc851544d233554e87)
(k 7 11 0x44dfa23dde7c8898d541abc2d8e341a8430506990830e987c96a68ba3e466f1028690d206268d87ea644c5137ea848c91a7ea9dc608397a0452e2669907350ef419a7478587d3543dd662cc6d96a42991629507cb04914692d62a847ba1e8a90f84a421ee8d5aa9e467b0adc84469a65aa55623ec62aa69492d86c8c314f2908798a9fae31d238dfb135687ec4c43e86899070b22a43e12908f75ac8d4e87))))
(br 87
(br 72
(br 65
(k 7 10 0x50c44b8c25f67438b3cbd6e3fcb793bec426168bbbc3d99e18267d9d0e939518b8778cfb3ca42fc641eccf30c256f13121466aa45c8cbfd0b9fa8642c93a087fcfd4750e5223e6a465293e449a244493594a327cc8e8b07)
(k 7 12 0xe316e4bdeefb13b649a70709f38c4560e7198cf23ed1f41da695084c8c7eb24919bcd38f8d3838633148b9fed3598ff0defd71c9419e8709f91a17270a62f8ee37addf64a5097a8c922a449bdfa0c28ad154116f3d20e59ca5e313226226f1648f138cf245da6ef))
(br 74
(k 7 13 0x41b047d8f941c89226c116f234185569d14a292309318e96918932ddf7333c8d38487ac7c89c749ac8c9190769d15e2490f134e3e20cd3838d3718d311f5bc6ca8897c66aaff38df7210ff84838e87211f709286f19187dc24f17c877a26f1127779c63fdf6899e62a42d13216ef16efb6096c2132333c84a24ca47d1923e89c8cf941da619e691265ba2506fd)
(br 76
(k 6 11 0x91c1c8596efb1f616efb8a982515e21c68924eb37ec4c21c6342cff1ff151fe71c84f248d0b78923246c97ea9c11d479c6798a88f38dfa1a5e223d82ef)
(k 7 12 0x305068713f4bdf610769a3cb392885d0c3f66649e170713f83a4e5bbed061073c91536b1420d0244bf42f906b78983ca2a4edfa45cfd84a3c8aa13291023ebc42f9064790a3e8d33ed134577a4c248fa2cc3e8fd3bc4c71bbd0a1fb072427eb8c9986534e8a7ec4cef44a7c3046d439234cc419826d1236490b48d06fd4090a21d12a7))))
(br 72
(br 137
(br 91
(k 6 10 0x22c6f089378f6e30f6ef0c22969f91cda4fc891aacf1ecde831120d5accf48919f292c8849ec84b3cc2252f1369dc649323c8a1609a63fcacb8cd53c67e5f)
(k 7 12 0x2cd9e7f246678a36a9bc8686b6aa7c5999e3c4cf224de0e33c6b2849fc6f2126b4fc5c499fe678acb54ff0ff48e8ae308b1e662f14fc1c50992409194683f5668167891a8cde514f1424d53d8d522478c34b54987eb8cf110748dc7191aa78c244f5e2c94f9dc27ea8a1283518891c6788f191a6a3c5927711a3f5926b4f8fb3f4564f2f14255a87))
(br 119
(k 6 9 0x107454419e2f90f9788b73e62a790e323ef15bcfc8ba0ed311722f313e51e949e2f510b27dee13f3b8b8a1a76733c56f091e63053e126ad28d02112a2bcc8a98244a7d1f27)
(br 146
(k 7 10 0x24649de66f1ea11e4ecf146871fa62a7c4385bc6c7aa12f73b8d3575513f467923509470947c7c27d82908ff7ec1c8d8d37e91b7a88dc9de646cf5425ee45c2fa4c8b9ee3dcd283a7dfeb313e2ddfa119598fd44a7dfee3)
(br 74
(k 7 12 0x21c49e32cf11b3c48e3261e919a621cd608e93b3c8747c7c3199e3dcff06b18e367f9ab274f818cef1b3544fbfd6e3fcd543bec48cbe9d9357a840d1431c6cd5938b293f197fc1c41cc94f85f5b907465fee3)
(k 7 12 0x69946771f234cd6434f17a89f1adff0706b1cd3e4388728c9f3d43053f273bbec8b9170e6f74f8399e30949ceeb308b1cd3e43b8c718f57d83ca8cad8391f24667c1c4bd265bbec7c86996ef91d907788b7398b76abd44a55a2ddf6838f759bfeb65f24610d7cc5d0b22ef5a1845d3f5bbfdc615a870be979334bdfeb71021826f21e1a479fe434ff5bc9df63d5271f27aa1ca5a6a34e8a9fbfe0e83)))))
(br 122
(br 90
(k 7 9 0xbaf10e6478494442cdff25b49e446cff9287f97c479a6871e68f927589ce228913114793c951e8694549636f90fa23c939ee5b9f54610e5ba254e2367f1f244cf6b750ca44cdfe51d078d891a1c2cea61cd62ff23633a4c9eaa29f939133ed6ee9)
(br 96
(k 7 10 0x3190f273bcb70d37f91334d0e9f1d21ecf20fb3bcf2734fa542dcbe485231a67796f1f0a76ac9eca266514d593d042f8b739c84939de21c736996f314488f1a6b31dea70e6b79ea644187b135899e644dfe6923624e4e8b9ccfe44c8f9cd6e3cddea1)
(br 120
(k 7 9 0x14e6922653b543c89aa632384891cd4b774a541a4ba2cd1348e125d6524a4b774a8499a462dcef34e624cd1316f1f16e698b7a1c8eca3fd1316f1f1671b0f729d1a2cda617d6f239e87ba0e931a646bfc469a7231232fade5299)
(k 7 10 0x692241a652a10b72f99653a6450d1f9d87727c4facca739865a7ca72661a2849f0cea720e5996262a65fe41c234c5adacdaa79089a849f29e363ed1b11a41d14e644ca2946fb22e8329daa0dea314e27647e8ad551a347c8f641a541fe3648ccf47841c8ce6a12a8cf47d1748c48d463fa1f5307f5090f1fd3e27d4f1b16692b54f309))))
(br 127
(br 67
(k 7 10 0xd344cfb0fd44a0ecb089af83ed6ae9999213a60e951c67d891c4d1a38d070d33ebec34df689c5483a26fd58a64899097d8fb38d13379063ecf10fa98c5462a3cf233cc146ab4898fd448cb6093322a7eb8ca2c8e0e9f060a135b91a26485c64f54b56d5309f83ccc3cb8c7638daaa7)
(br 62
(k 7 9 0x2b71924e49e6286b2c4a93e13f191324fcc64227cb71333d1324fc662ae316a1bc8f12165a7e4e18c9322c1ad2a9f5bbec788b090b155bc4c78878a368a318d323c5f4987dc54f127f2116a46d153f07)
(br 52
(k 7 11 0x22c41cfe20c8baccde9911737871c5cce19671a0e67458e344d073fa849393f2ce321f72798a4a32ce38b850b2cfb41d9e8f0f792860c95314659615791c6411e792162f31718c12243988e32ccf277d8f1898a395ba5cd4a3a97310fe8b8cf4583a7c599234586b18a7308e44cb67f1c6798e356d079199d3e2764f525a991949646cb2329e88b5447998b8ca3921a5c1cc6a7)
(k 6 11 0x45cde4fd6c2642dcc591a7eb6a72a692a32495194c676cb13b4f6469f9193f48cc54aa4f427d0a4ec589ab234c92346c668a8e8a11aa991aaa709916e7953a7e62e326623c6096a5099c4aa7e4efb))))
(br 132
(br 67
(k 6 11 0xfd85c948c88cbdce93c4419e30ba1a9c0fd47c955a23d464a94348d4f1f1068b91f7b9e2cb28a08367b55fa1ec46b05e313146a289f4483cab489a7d9efb)
(br 57
(k 7 10 0x20c799ef2510646cf792acc5092624c62a8c62a864a24d2b1f0cf9388fced0b7b86f11f69a4e2ecb23e20c4993e95142fda38cb13e957b88332c4c5aa9512a9f93bec24df2608fd43c8b9f7455090b2dc859e65bbe47b5194722a60d0c3062e87ced274fbbc27c4fd0d1f9193f236789ab4713f5313f4385887cec62a1f5b50de6a7)
(k 6 8 0x2cc498f14ac7c519064a859a0c9593bec7884f93d67c9dd23dc4fc9df6cb05ba8d0227c93a8d1e1ede2ef1e6788d51ab0f0cf949aaa3938a2bc62e146813556f13)))
(br 137
(br 67
(k 7 10 0x991e48692d4fdaab510b57d536ac543f83fc34e33c96a20d82e9117a0a5e5886122d51a98991328b6a8a2c8c69cec74a635371bf44f8ad3c84fcb54127ea9cc5d20f2a327c9564836982ad94848d3e42d3bb3aa68b9459fdfca89fa48d1a5bc3d32f1)
(k 6 9 0x3cce91d2651074f96ee30e98686f22e83a7c5193eb7719e427d6e38dde1264fc342473f5bb8dd22dde6b51295b8e34a5df151265453e2a26f27e2e24c62ac245662a2a7e0ef1))
(k 0 0 0x0))))))))
(br 106
(br 137
(br 159
(br 132
(k 6 8 0x48a6cb7a29f423f4d5764a47e8a8d2768fab4468e12349b10ec5b484d88d2250ec5518c5154a9162629e58f2d)
(br 140
(k 4 6 0xb50abcf62aff3ec55e7ae5)
(br 100
(k 6 9 0x3ec96952f3021513694d87554b951109ba2a2b0115e09198c5449a3e894d89b2548fa456e0772ecf5524f499cb58af1)
(br 172
(k 7 9 0x9396f010cf7d93179aa421de67ab0447d117d92779ad48599e3144c836a2552e17a862a1de72d1c280b944d8916291a1b53312a56b1c9ea44f24ec9f27691a3429cb63ac2d324c48fa627525ac52465bcf552f1)
(k 7 11 0x49d231ff4122a6090b78cc43d6661c2e51365bcb66216f3d11b4580841adc2dd373b11a62bd5e22d470b96222dc6288d25ac57a9c3411c3113c93304dbce5a3fd833111a85bc5336918a7a8d22bcf59e8c53ec8fbcc8fadcada66ffa089b0ee639221b45d43bc4fb122b713d4288327ab297d26ff989250e598c352d4f622a9)))))
(br 169
(br 127
(k 5 7 0x80c553b20288d1480a233d16992d047e93b55e2b31)
(br 126
(k 6 9 0x88a134516616709678b5254b116235d2a89b0cb455eb288cf411743d133d96d042aeb4a24991064d90ea99686b90e8910ea97286f20e1331)
(k 7 12 0x25ea2a7a4449394b944b5ae2128aa1e3efb12954927608628992a5c35915329969454a427c93328f72d84bd492a8aa0a62969318586b9668d1ea579ae9991853aa453b150b3d84cc544551f4da1662a044b6635922a549154b58ac94388aa6ca91ea57b153e1dc5f8be152c13bd5c5aa2a59b1c62b5d26f1)))
(br 139
(k 7 10 0x266c129a98a4ee511fa093199bc42be7a2be82fd23e2a5ea2cc78c8d5e23a46bc5822469f21d1f0de3ea46af11b1172d140cf225231fa2c242a67a13b438de5ba2682089b6d2d3b848a5a77097a891a644a984a0b144f90e35c9b5ba25e32d)
(br 179
(br 157
(k 7 11 0x27ca9266969e4394fd4489f83b243d98259a0e8d14e1ad0e21c599ae9313e43b24ffa58cc0f69f21d927f9094b5314556e47096912609750e4f89f1e2425e67ea1d0217cc735d260f64f9dc969157ea1d9223298c55fe5b)
(k 7 13 0x79c9c98a4e405198a8af47e1296cbc7a89f12d3b90a57adc78a4e5e16a7e98327799157fd047e92d2bcf5126cf20294bce4e33e66454cf2cc9688d72ad4378cf54a1264a7c3f63e21e5a0daa92dc8d49a265f450f5499312132d4a59e4c498a1294cb6164c4933d5e67fd2c939168487735dcaab95e21c94b3c3790f0b0c19799e4bde2932de5a4a4cf2ddeb43))
(br 134
(k 6 9 0x11115f291ff4124e8dad443d27ada8643d27a5aaec108731e665353d4c64ee52ae1e757a09233ce961c2771e687152224a97aade872d)
(br 174
(br 99
(k 5 5 0x4ccabd144c9674125a5992d4a59f4b1294262a3fc97a4d673b)
(br 89
(k 5 7 0xf327c9dbfc3d5e6678af4f8f34bc9ed7d27271264edfed7)
(br 79
(k 6 8 0x4bc87a5eb729c918998a88d20291d0cc560891d0cc51ca7d44d5c67a462473d454fa3d58a1f52d3d5f727)
(k 7 12 0x11f43a9c7a95eb70af9db5c5793d4558357096c2c97a769325a21d1a504da3eadc3f4a949a775b4489da1c93152f307f1b5e27dadd821466f129ab9ae7b2222bc917893b50d4584a52b79193d25eb7679dc9d90b24e6ba4cff2023f4f12a6b6b7449271fe470d79da82a18919e9742456e896095716e49d0c6b96f3b8a82bcdf2712a24552b728662a9e468b))))
(k 6 9 0x60a0f4b20f4324ecf1291c731abbcc99bfcab88e93bb6cc6964cc8acec9daaf31a6853c9c378d7182989dd26225154c593579e88fb1c9dc1c53c9c3ea3e3ccff98d5e8b7b)))))))
(br 83
(br 122
(k 5 7 0x9f2cc4f8a941dff331214268e7f909132c15fbcc0daa93d93e25491224835b9213851b23)
(br 87
(k 5 6 0xc940932ff12354883a3f234c9ec418ff999c687)
(k 7 14 0x127246e10b791b5c2da1e122f35f871a0e91386461c27b1c68710992a328388aa42f74fd0971bfc21290acdfe9186d3f5924656a2629130446c257ef33484d3f48d9237bcf479afc3e60238491966ff8ca0e8d42cec3fd079987bb84d7918a9a66ff0ff54b241a5526ba128d71c4417791b843c646d73d8a190951c2d0e0ee9fd0d331c26bc8d6e0c18ea44989315fa6de71f)))
(br 128
(br 157
(k 7 16 0x38cd711d4fc1c22e7f22e8f1dc878f8936b84f94c0fa9f29a4c4face0f4b16e47c5d44410eadb49218cbfc6b9c6b73c872a427938441d22789caad4688728c4396e9b07959a0e9f5a871bfcaf1f28aa6d92470f7079cfcf94564e7ba1d172de3e599ae45c44992455214ca32ff7196c838a36b9670f15e4d8f61cd0e798872172735c8fbdc8c91a8ec1d26bf)
(br 122
(k 5 9 0x2fd2627c90a648d59cfc245ae59cf44f9263056f431ff3323e16727608b32fc9b23642f3)
(k 7 11 0x41ce108ccbcafccdc6ff25e85b5c18285b5e5e3cc2cdca60a2afb938839216bc2eae930f3435464550733c8abe55a19ea0bc5150cf266b77d9e6918e8a1c2dae1f2b545424d32e570c7c1f73f4f5ae38ca289b9eccdfe2d5c3110bf49899598cf16e4713e4c92633d226fa186bcf42fd2641cfc78a43438582456f1b719071fee320e832fe66af)))
(br 74
(br 125
(k 6 9 0x84c9c4c53623a931127caddae1af234c6132d043bccb7938918e84da4cb721e131f18216f2d6b9318482355345425ff110b76095233c8fa4ef323e1f2f393a4d231527cade5a4c612f5)
(br 113
(k 6 9 0x3fc8dbe50716e4bdee212f98b9e621325465fe5b21283c3c8b91908544667077fa0c0914f8915bcee1227a8ca15fe27c41add5e2ddaf23)
(br 143
(k 7 11 0x2bc9b43c8bafc3d4af26cbf49878abd9e24d6f1b0935f8aca632d3f5097c90927e67c744dcc5e30b0ba648f526c939ea872d8649de1e3d48726d7ef307b2de122a42faddea0f151addae2fccf11932add5f23)
(k 7 9 0x1092bc57c64425e64c5097b8f38ca6c8ba3645c67c8d1ef5212589363e55e246fd3ce324f493937310f74987b98e47437aafc919e2848b706196c2df207ccf56f237a8c5106b742e62d70cf1ea9fa18c52fd260af5fa4c98a0e1622241bfc3fd065fabc3f91a23552f599842bfcd7152f50f5398c53f5229f0633c90613f21a1abe4707))))
(br 146
(br 84
(k 7 13 0xde2be46f73cc468daf5036c5dea1b4cf798b51094c52633d5e7a9bc837ba6c11b177a9fe79acc8ea1215f237b8932466d08744a4659a35ea3d44848ed453f3ba44474de9b79c7c48c83579e224caf7f8499b420d0e8d7ac1c57891bde122131116641abdfee3)
(br 72
(k 6 9 0x236931e27bc7cf51127cad478a12a3212468f33dd07499ea9f0b52f8f71f2d741d2648478ca4f94263ead2123e61a2e8f9484da3c46d33c84be55aaf)
(k 7 10 0xbb091fe84bc41ea7f9b536c1059b864278851a243ccff3cace122127fa6d828d25a27c59a4d1d848dab11593c83e5ae79968599e459ced1f4b6124a46bbe4205670978ab428dae46413e6196be5c21ee9f9b4b33e4598b334a34799667c9e44b4e37b85bbc63a7fa2536b5)))
(br 65
(k 7 13 0x15e10f437ac5cff0a97a886a62a97fc1c7f9ea132f52bd7e3d4afa184c58a45d6ea31ea996b87f9ea991fe1ed5ea983c8c0369dd363850943a4d2d2be86838226632d26448abdaf0b23a12d8ba4731848a3265ae26498aa44353d2a73154c45fe41d2357b8c386668a90935e5225f1d12f4d92f43c242de46e125e51932d79687fa7e608b53065e9b1c21c284cbd0e7faa62219e7fccc54c8deafb)
(br 173
(br 38
(k 7 13 0x1091f6b706d4cdf6e10e18fa0e385097d9aead22e22e7bc7cde24c7b3b90e10e5bbedc22cc84ac5ea2dce311197a46fb6ba8c1e4c17a88ca22ff7192d222ff2223e48996b843161260bd5f62327d0f246bd60e9f1c6599073ec91afc33acdea1fafb1263ed46bf22e63acdc238c4b4f72324dae99084cbde60b7314641bdc72f4cdfe1319693137b8e2e0e186cb496bd63646c2fc6fa0bce3e9b)
(k 7 11 0x1270747c49bec5f9ee0def38fa6c83a322cc71966a926d0a26e2224e8ca22fb49bfc3f887265fa48c930937da8d8a24ca35bb5c59926998994351947e4619e5b90ea908796a644b63e0cb473fe4e937db847893648c9b4883ccb56218a709f4709b5321fefb11659c8d52f5))
(k 7 10 0x1c28c91b48deabf13225e5fa4e16244729e29991b5c6b8ff1224cb5e7a3fe321159da22ff1332343e62e313f8588598a9338e760f549afe6623c9da8a8b91c1c978ff998b1266a98885b8f24dad4b11364bd3f48dc2a90f7709ae999691b12254c8c54ccdeafb))))))))
(br 103
(br 137
(br 99
(br 159
(k 6 11 0x1ea6f0fa254509ea7d234d69f0a937a4c4aa1c27cd62b4c92350e9b12a4993616556a6c95748933d522771428c96e10a774d87ac251a83)
(br 165
(k 6 10 0x133ae95a5452924d1f46aa44987accea24c5353ca36b52a2fd098a56223a63e4d53150b94a896d3ca5228c9f26ca1255921956d548a92b434a549f0a327d0a4aac5d32d)
(k 7 9 0x2128d41d6c3ec83b3ccc8da129891b49e5a1423a65a83978e51cae93ee674d0878e941cbece2a472c8cb11e61dc8391a3491a7eb7450a13a50649d2d9888d2447a8ad2848d96a0e6a39494a12f5212fd0957e88511c9f4d89f21c9354ba68b53)))
(br 127
(k 4 6 0xb3a2f4b54c838a8a0e2f3310e11d6f3f)
(br 64
(k 7 9 0x2355a5b1bc4355a8325a2b50e5bbec488919387726d0e234b11093e93648cfd6ef31621367d508729f44d96e26ea72d4a870d952f2c50b0874d9c35356ba45684aba4c99793e1bd62469593242565a4386f20e4ee908d588cb56c26a6fd)
(k 7 10 0xa1244e5107498659fd0e2456ead083aa4872466a41d261f4913d56e8d16617c3a6a646acd264f93f5b8e583c6c4291a3a55a26c931d28725270a3552235822dc9fbcc9f9e6873d56a192324933f45c1d49327dd3272662a49f938c90f6a9152e99fa1dcb0d))))
(br 101
(br 127
(k 5 9 0x598b524e90a6a8ba35264953da9c6c3491a4a846c1d1614254c9d174785891946a550f23)
(k 7 12 0x1e29988785a2e45d0b7b90f1fa72c5e3a9b13e3a5424a878aa4ad11f78a563a075548751d28ca0542e510250ab43a5193287da32751fa8141a568aaf117285ca54d2346c49bed5b0911f46d0d285ca06593aa51a3ec728fb84a0472c3445d362a51a3e5271b56b8423d3e2148d5888d3ec8f246f14a90f1434cce68d49d6af5))
(br 125
(k 7 11 0x126ad11f39a344fbd45b8ee3989f2b50ee109350bfc152e10f950962f54288f1fe9308f24dfe23c7ca4dc2a15a97c97891579230697fad47fa354211598a6ce127eff286998879f9672de5eaf0e14387096e9357886a04c74dcb55a8325e16f2f8e8569523e56b2d709ff01081418a93a519329531cc99b1e6218e9b236af8e8693e48d23c8fb1dea1079ac6c8aa429fc8c98907908aea7ab188ccdfe95)
(br 131
(k 7 10 0xff28612695a5abc4768652d4341c2c6395e31cf1235ea56dfe1359691af5878c708d50bfc18e691ec8d50bd43fd22205423e4ff4aabd073323a494831e295578a912aaf16246a85fe27cb10959089578a35eb23)
(br 143
(k 7 12 0x2b5273d4e1091a3612235ea24dc246cf34d93423cc75088f31dfa54c7ea1260922f9122f3568599371d3d47c952e10f18da47094688d8b38ea442856e23d1af51526493346df2e15ac942d4a2b95c216a72b861628aad1454fd231d2522368af579c0449e3646cf17990b46e9616ef51e24cd8e8da6e1e0b778bd478abe4695)
(k 7 10 0x78a0c4365b0f21e8ebcc1e2778e9251cb0d70c2c7b8a2bde5b1b0f18b8f187bd4858fd3cc79a864e22e938e92d12d8dad4fd216830a9bdd0b96c05c2083255ef23247177aa3c4955e3842fbfc7087746bd6b64b4af28a3fd8e4664e20274b865a21aa12d6235b8d8508a14064e911ee9b2b6ff24693bd5e6b3))))))
(br 91
(br 113
(br 87
(k 7 10 0x14750d330972f0de255a73b0f1425212458a5152d1ff211fee536cfc26489a2922227679787922444a544fcde41a449f9de7292a998e83ea6418d0a3ca5491226a1a76894fc544a89e2448e962953b8990ee959f91306310cee954fc8c25e999e4a1264404de41a455a47c8fc6c8fa4a9ec8d2af9)
(br 80
(k 7 13 0x45c8ba5e8304b5a9caef2363be761ce47090e99f9315142368a6f20d121bc838a83a5094fc549f86f9da24425de9f9ed2326291a7ef33e88d1413793e89212424fa7b48c4c22a44c5e664547b9d839a7e462269b226239ec830e539a9e7eff11348c9e48c4b69a98a47133b8f98b91307789d7c2b67b7fa3e5b48c8ba4648d2d89a0e7ed7)
(br 66
(k 7 13 0xfb3e4419f72f1a68d8224c94f95f589f65a48d317e83ea7cef8a91510d80a444542c55264cb6027d9fc4c27e5e45c88a7e661ed1708e9f9d84717d3b9fbfc7c8a7254f62272d09f91a7f3baf9474fd07090818c912254f64696213148e5f212433f4c91747df2d7)
(br 136
(k 6 8 0x4dac4368fa992124d93e4cb14419123ecd74262a2770935e469515235cff1a73b1ff45425122770935e468d)
(k 7 11 0x59e2634d134d10935e4a244951f46ba36273f13f89a2f3108d548914f848c24d74ac8c48c246a94693f48d2b133e89186d4ac4d0e2248d2c28486d58a55ae3a41b5633108d5a92af911d978989317cd6e2e5b4dcb448e26224448fa8d518438fb134c8569342268d549dd2227e989f3733ed3602f9ee773f3e484bec244d73db4c489ae43c8d2b1f)))))
(br 137
(br 99
(k 7 12 0x4750b4d8ee4591a470f1859bc99a0c93a8a788e17e862acaf19f84eeca70c749fa970b16a70ac65a4747ea5ab11fa3f6a24ed0d968f19fc2cbf3110610f2d23f3f095438fa513b89dd44abcb478cfcbf231262af19106991fac9428830ce850da42b8491123adaae9d8e99f9f54315)
(br 120
(br 70
(k 6 9 0xa926421d5284828522a99f9ec29dea1e486aa4ee20c77488a11ddaf2321207ed15527727e48e9af54389dbd4368cea1106934da2425284a85ae0ce3cccd0f1b536c1)
(br 86
(k 6 9 0x698d33bd9c4896b3f116969a62162663a9b216872467e6d1323bcb4d9e5e8e85a9233f55e17150774392217d5f23)
(br 90
(k 5 8 0x14b1421525d4a9021dd0d59c8e9eb1744d451b0368ba872455247c41a4d920eb0d136509b5d33f)
(k 7 12 0x778fd04289924fd231ac5f4c8a9144c921699368a9424993bc264da48cfcbb3d2466089b998c221cd73f851324993689b51cb4518671e536324e935c9b3b84cb5d262a49fba4997a8c148c4cd148f9d29157c74549324f8998aa4624caf15ed325a57a0d12fd1368490627dea3f55e106931faaf4a8f51069327aaf4882ed650913d2eca542c5))))
(br 127
(k 7 14 0x459b45f1ec87a663d4579ea4690a892ce5fa89332253148e8aa90a124c9f45e668dad487a662669b46b04998a8cbc8bccd12546622be46fd2ae4f6764eecf1506d20ca71ea5f5498219c8314e6b9ec24ed23d4939ea225f5aa2b3f)
(br 134
(k 7 10 0x264c93a450481195321363ebcce93ccb44fcda284af0a27717e4646929253237aaa44b65e4b5230de5051d3591d2fcfde64a5ea34c91d44a2aa2a0cfc3b74ad41ea892842f8f5358f532a658a3cd1ac1)
(k 7 10 0xef4c456c553f1222bc33a162a235829f0af7e8849829b46a248f91f8b91f7d9e62b5d32315a24c8ca84fa48ad45091a5a835c9160a34ca2a52d11ac115a7dc54848fb8a88d6096a81b385790a50c5446b04968afaaeaf2462a60995df292be7a9e623a912d50905f5a86f1dc5f48bce7f1b)))))
(br 119
(k 7 11 0x1372f23ef312d394c14d8ad708833ed5f330f9878988b5215f30f999cc4750925ad797884a8c849153055e4552d6bd0e1613f52e130b3ed0f7984b4e54dc74475f6af99ca44b6c64a93f22a9fa463a28c56851d0d1a7327a988ad8fa461227a830e641d0d5e23e21e4b506951cab598a6e66f10519271d0a124e8e9fa77098589fc2498c3de61dc9322a235f20eab598a6c87b8666c7)
(br 107
(k 7 13 0x729092b5f30b10156e4e4452d97a46fb1271332d24c56b4e1610680893ada5b2f072994914994669c9df6106af08d5aa8ca715e609ca8ba7e9991c348fa764f45092a771314b5f31791bc415b49c85f6126ad12a80a667629c9927ef528646ff0898e84aa25621e2234b17ad0ce62643da547aa9e4613f80a6439a9c809f6212f18f93f7aa55a71b)
(br 125
(br 47
(k 7 12 0x2bd1d24e91bd47a9264d9271272f3bc6c7085ac76523e4979f212b1f8edec4764e8fa5f67a2a0424c5493250994d30f97aa464e285110f970cb491bd68e47472b84489caaf97c34444f531811d90a25272fb3bfc2d50da38255371f8e81754291938a0a85fe3e5eac7)
(k 7 12 0x1dc3e64ef50f98d8e586b8497a669192749bfc458ee4b6ce2132d44456982af1237a9965251c7095f2f2ce21caf244ef2786899a466d2ce897f86d3e44b5113692d7cccc88a5b2363a0c49cee1de3e15f2747ece22b272443babc8fa6e3648c7aa623d64e6d639272633311d45521446669191ca0a7a424c197d9dfe9524e4cdfe22b1d3852715e88bfd121c32d47c2d5c257923277c832abc99bfd8301))
(br 143
(br 83
(k 6 9 0x7987aa2498a45a63d47ac3646236952468dad5f2632964c4c13e61e2248d26260a45a64347abc478c2646770870ad849ea73918e124442d224c9cda73f)
(k 7 12 0x10a46a8479a4669a6448cd34cb841e2f551831d0a46bd4e12bd432507abcd325189969c041237897dea4395e950a128ca97a9c21e234ce70905d5091af538491abc7e91a579463e55a1fa7523552919289328c609f2918087b18e78bd43d8ea40a4478a1c0c6f19193f48da6af4a9dc8d86f7990f3cc25af970c6c9a3c4c71831b9288ea16475e6f131ca5a1f1b4a93f30496a36f927e6f43e029b))
(k 7 10 0xf73cc7308eba459e132540617291e622446b044864a2cf2596cc6170d1e647450a5b312548ec0616f113b4a8f992887a2f3b80889304468955abe5eb1b1e64351b938a91e7190a254cc42469f39a8427e6679c45fe4344fa46ff708f32527f9e21e2d33061b230739190d69c6dea38440923214e6396373b094a3686c9d2270a8686a7)))))))
(br 100
(br 90
(br 77
(k 7 11 0x4ec24de32f06354d964f676ff1178f87ec5e8624419e66851e844d3ee913ef108bceccb4467aff0ce69bf6b7152168e9fe3fd4e18c47a4c9691e3fd1d4c5966f8b889bc48f196ff43a247888bb8e5a8688f9966f06922e779da7c8ba4e3af9)
(br 112
(k 5 7 0x1ec63a4c439263da3c47a8c478f69f10e4f88f204f6a7)
(br 127
(k 6 10 0x12a4fc1c4fb8c7493d98a9c698fe0fb43a548323d521fa4c4fb074fa1410efb4a8fb14d839f48f4f87b21c3ca7c74a626953c443d8a9a1d4e24e69a1d2acb)
(k 7 10 0x63a4c215111ac7724e0e38c719e3571e3073da7c629a67e8a31ec9f8689f1faa96386924ca8bf427c8f9ecee4f4d249aa5e287071b4e2641c638c793bbd13498439265f1ec43a9e3e20e899ec8e9fa5f1c6475de89889d34fd2c31d83a7c4f4ba7e89f8ea9e7691))))
(br 74
(br 127
(k 7 12 0x4648ccf443c4c4c5cb070f722a8771a0e27ae341c368a99ea9cd33b0a99ca7ba68719ee7aa10e33eeba29c9b20ea918a1314ccba691f5527b1f69fa69154267b1104da9c36a1e5e2326d1f6761b4a89f48ac76624243daa492bc67acb)
(br 67
(k 6 9 0xc723ef10a1a0f3b47e9a5167b2725a3c48ba3ee33ee2a3cce347cf610b3d4b5f30925a26ca96384062a84d353d09b428da54cb5c64b454cf5e313)
(k 7 11 0x38cf124c3c8e331dca1ac6778a7c2153e38d471de71a3ef72768fb1cf61263bcfb4fbe44ed4e659237189fc2dde7b39c24448c7368a731898a3e62afc44e3e41cf71e671b1e76a91ee89a84f60f6a11a63bcf138e7a213438e91341cfb3b4fa448ea2a7c853a24f97991b1dd1731d2623646cc789ba489bc48b91387b8cfb1171df1d0cf13789c68927a43d1b3ee3a3c4e396be53e9b)))
(br 98
(br 80
(k 5 6 0x7b54974485230d29a1ed5e708718f7217f9b4426a644c4fc1dfefd)
(br 84
(k 7 10 0x226f138c89a4c78c2cff0754383fcd2872fc8c488772bc479a50e21b2744c89cc5266d11f276ef246e384853c7cef57871a1ca789853c4ce37f9ec12357a3c48cff57a44f61fe7b4387d2bd3e4352707)
(k 7 11 0xf13f64a89c5c789fa3f52136a4c435c21fa25a6978c4d0ea311315189bfdfa4c4ff3bc5352d4f4d23f53d3e92d24e631378a7c7e8f336a3e22ef122ee310e3d9dc3f47bcbd0e3dc7c3ba4d4641c20f131c647bbd1241d133bcf73b4f88fa2647a25230da7488f7ec544391d498534fc1c8f925839de899ed5e9111f8aa5a22b1f489fa99)))
(br 114
(br 62
(k 7 9 0x20ecb2267791332e465451983abc13323438e320ccb11e98bbcab8f138d0f133d8479ec3da1c9f83aa46388325f313793f0933141d2632c659de3f626890fd89c1d3e32cef226771fef72267fc1cf6a1)
(k 7 10 0x508992ecf4579c242c7b54870cbd0b1c27b50c348993d4851205f57a641dcf6a1918ff83bf41367fcc43dc267a2bc699367198f13262e1969131fe892263858e7fc8c7fc1dfa8511d1972f22665d1477a3d5e0d397a1c7fa1669abd4e0ef44abca358883bf43d9feaf0ff4bc8ac2cde1250b498f73db85426d))
(k 6 9 0x8bc64ef246fb13e3e50751909385424da0421d5e3e6121971f495c28f12d13283d462647c50a2b1370b1c9da4a48e7a21d1759e26465514ce0eff)))))
(br 112
(br 127
(br 137
(k 7 11 0x1011f45398e8d13331d1b510b3889d28c83d93f98cced21ecb310e498f659aa44c4fae9a8ad427a24e63699f849cf45893e29cf73199b94699577293199850885284935aba49e91a4c50a99a8bf44f8d7498e5142c5448508935ad34858c83cb14277513eb953315)
(k 7 11 0x891ec512a422deb2324a1bc9f80a2e4442fbd63645cc729c3794ea13d646b30ad266763d519405258d853cec90bd456cf6a191b5c4c493cf55221a98aa492bf50a34c93acd2356880a4a891fa90892aa636b30fd9ec8d1acb232404630692c447a356633a4c23602405669f9393327e2a4b12f8d318c9344c9c65c8d0e48daefb))
(br 99
(br 145
(k 6 10 0x10d054cb616a8c94d710d4651acb08558892be51a21a92c3cf64b4cb43d6c264f643c7c4591a2a2fd39532106a91fa72a650f13)
(k 7 11 0x8d7ca2a59c5c49c7c454f9658659e4438f665cb61e17f178f9df330f64f8939bc92afc8a9f2cb1667c87cd1d7f1f49c6c4c428c72a662b2f4388d1152d9fc7713f8a9bc2a4e59f854cb4fd59c5d263f53f1316a4c91f44c44d5244d33317e84553f5093313050c4e7e98a8c519ec18b2d9886f9f9472333f8aa4dde1432547c2c64a778fd65a3492896a4dde101969fa938fad5f30b))
(br 134
(k 7 10 0x4c9f28d2b47c86ba25014c88d146928b34cb14f32d11246d234c8892b42b72342e4e42dae997dc842349327e4e2350e246877491351c4391b2311b177aaa43b88732d5a45d2324ea3a2e9322688a7c4be2648df68754844a1c49b5c93a16978898bc0532e5)
(br 141
(br 79
(k 6 10 0x4545a91af91f23e52d3d41456a9380a3c314749eeb59288d12640a22b580acc80bec454f9428f53e8fb2ccf946b2c4896b13)
(k 7 11 0x2870108d599f32508b50892c5d362b51e2a450952891092454222f4334d36f91ae8bacd1a56ccb42c9e847d0cb380c5d326f08fa032f5989191397a84878f59090172a65ae7b1668f91f2fc7296a48ace022cd156591f115a9b2e16494cb3ec48acc47cb392856be4b36599e8e4943e63f017b8bf1667cb2cad89d9be87011122a5667cc962e93))
(br 71
(br 145
(k 6 9 0xb58eac49915a5884662ecb46d146594e7b9ae7b1259f92532e2e1f26d1f658ab465a368a10665afc749f62b30f929253ee22659514b5458fd6ea687)
(k 7 12 0x43c2ce3a4768a3e4b53f42b4d28e91b458f8cb4fbec43d3f3b1fa3f51a22ae515192bf687171693c8f9848ef8a91f7287cc7c34e7635e97254c5fa1f64945acc5029f06d4295e6588fa4a3f6625d204d22632d6ba1c3bd0196a4e4fc8496a7ebe63e079185275a8617e94749e12f992856cb51510677ad420ccba39ee32e4efd98a4ea70b))
(br 64
(k 7 12 0xb325af91f2991095393114e6bc8c8f8a789cbd327b077899ee1f32d4545696b3107bbf6623f8582d64a0befd2d6630b23e8ebee8e1fa8925ab3203151cb3114b20d5a1dc835abe62e930fb44d1f7298a29d6a21274c8c5acc44191f3ed6af956a1c1f43f6267da85ca4251a628ef23aa71f689acd6a9f1237d899728fb2131f4651a11b191de4b5f6f95a8a3c7c47e5e8723e98967170de3ed1f43c8d5b45)
(k 6 11 0x15a50a7e2f88d449f2fb10f999f69f02d5f2ef4fcec1f2935f9062d488a3459ab6022b5de214ad1ca599f28d65c5c28c8d2647b21eb63ec7da64874194f23)))))))
(br 88
(br 127
(br 126
(k 7 11 0xc749e335b4941093790969c95199d9194c443cf646cb09189f9dcc5ee27665cc46991b2343b8c1165f22a32e6367439232ce2e0992f9675163c4c3a48b396764cc2848da8c4e9623c4fd44394f6a110e8d9189924da707)
(br 70
(k 6 9 0x93c452513c718e34392717088a1df621e26226e5425af3f0cb478cb43c8c3787a9be2e7b9252267d63892c25aeb3242445ca1f67349921214f532d0f07)
(br 86
(k 6 9 0x65a1c4286f49913509967f0e32ccde3dd2638d09455962327d9b50922715226e550a6c35cfe42836a128aa6d960fb8ab2d0722a2fb5d26d3)
(k 7 12 0x10f0d3429d2e5049b4d1224a99a2536b506b9f665a1c9310e3ed273f4d8e33a4d7242fb4a8a90fb698fb35d2a50869a7e874dad424d662671546d174d89328a9969b967a6d0e924e2612699196839aed34a8839f69311ecb5ac74848548fb4c61285242996989921448eb698a7a2cd1337aa5ea225291293f84fc65a616d52852528c93f8989fd75159ec4441e364feba1c66bd6ccb9eba56a7d))))
(br 122
(br 90
(k 7 11 0x671bd129b1d27c91f798f98ba462360e3ecf348e520f69522e9b22e83a4c9f8d9cc2563a20277a241ee621ee22a91972912691996e93e9251e67b127072532309392be51a8f1e641d3e3e49dc1d26c7)
(k 7 12 0x18f2d03dafe3624d8ea910f28cc703d9a84acd4e66398c31d3e3e509499fc2f89f0be931bd1e17d8ea996a144c98e4065a404ef2363f9de8919648636990f324d2396ca437a46e942849b2cef1967312345d9677a3cc78489920e9f13e438f645c8bc8cde8f10e3793ec7549f435e4a2a90a5481ddf28524a4ac24e632c32df2850f67990143aa448c7b4a9df09478790cb42be43dc2443aa58e8d))
(br 107
(k 7 12 0x46c4db8c578ad226779b4fe4251a24659b95320a139c2c2364b234791b38c3696a404e70b4d9bc508d34c92a2051b31ce34691385898ab689b9492a268d256467b21242d2347828cfab52128d1caad9484cc4c4a8e54c91b23638ad1f28515b2115f41c699b65a12ad390b9425a9591c25c68712736a628ea12115abc2d1e2426d2348e9135691ae5948ef20283b948aa12468779b48d72c4d8e93)
(br 87
(k 7 11 0x1428123c2469f69b8ca1aa669a461097dd4c7e90744da74510748da6e3438509a68528a71c24838d34092334dc6fd4f8839de7db4c3bd0a368737eafd26952263a5134aa8a1d345246e3268ef0fb38e124c89374a563a3bd1310748dc685102718d3838e391a55fa226e9069a471f41d323bd1374d1477ca491b8cdae5)
(br 77
(br 113
(k 6 8 0x1311ef3b12a5aa7c439ee16a692868e2548d88bcc339114f8d3224f94388e9b47ccb456c244492d7cad49892d44b94df17)
(k 7 11 0x11d203173dcab90b3ce8e425ee3e4112934ac7c7cb2d0146e2e730f9568439eead8a8873dc8cc5c21dd27cd4dfa113130a9c4d0e7b85f9a6898bcc5ca47cb315a87226454d3a9a371711fa2bde128104cea6fd10b45d967d5a8f74955a1dc5aa7cf30cb37c5c468775a87ca347cad62e938e8ad08977a36128f))
(br 132
(k 7 11 0x749f6c71464fb8c24c2d9ed1e3ed8e1edc6951ee31c97bdec631d1723ef79d84fbec63ba64ecb11e6391d4482549363cecf6ef12627c932048bb8ebf130f64f9261268d2b64a2b4936583f526f917e659c67b4a8932b4cb0f62fd0247e462fcfb49a563a731f6718479c68d2b64a658bf069cc5437bb2c48d96fb253132268b8fd1f48d2b46991a9591b8ebe87)
(k 7 12 0x2a4de4f9261d2fd13eb54082d488a46a93b9ec6f091a14e95a95741dfa9f718519326f13274887cd60e2146791a7c779d2545fa9363856b941e55a34cf35a86d2b5ca2d4d3464e97ea047ea167987297e462d4ad132fd8a8729fa79d943a52a49ad47eb2c7d8e5988fd2a5d32336b1c2355223474b4dca11991a34adaae97a76d37eb8d0f13)))))))
(br 79
(br 124
(br 70
(k 6 10 0x53a031b31c53c342ce761c677d1c77a4d2d182cb4dc74599257193d3c4e310a34d1e789c73b779f70922e918b5478b58687f21f092448391e53ad63641cfb32d8ef5)
(br 90
(k 6 8 0x8d9fa2861a254a8a027724e3a911fa86863c3c71c5e5a4ec3a8fb2ea4e3a9b12a4291d31cd250d012875131cbaf5)
(k 7 12 0x15e84a849191e0399fcd326eb62a2e9a1cb636638d326c8da46a712360b2e1af50fb38e1238e2a212e324af19e887a2e34e46853041fdeb1b099c95de83bc484b8e5a24448e4e137433ee362bd2d719e4515de7d92345cfb71b4c22f3b77bc63a42457840bbda74520ef10af91b8dfa95)))
(br 96
(k 6 9 0x3ec93c4e367f8ff14ef51331386a148991d7f9e2142a744e1ac514e3fc4ed2d4dbc626779277da548687fc05667d89b244789fe87899de8d)
(br 89
(k 5 7 0x10f44c48a263fcb511a9180c9c26cff92a02f718a5a85d24ef5236848ff358e331ced22a7)
(k 7 11 0x1fee30873fdf6232ff71a5431c358ef5771c4c285fe3161224284d6deaa721a849ea0c5ada769fc24538a742a22254a750bfdc6778509221f552770ee871fa48d6a2d50ea7899ec38cfb0a17ea9dfe38d013bc3f5451e3573b8a29964f133e877862c8dc73b14f1328a8dc9c53bfd2221e445a6a71fe8dbdd361ff2502dd9de31338c7d8f1899c72d123869217fbd4899f671c450e89))))
(br 122
(k 6 8 0x779666f25a54a3c4a51b968ef908c111ea92ce4e67062cfdf64d90d54a1c234d3a288d46cd3908ff13362c3582a7)
(br 127
(k 6 8 0x24ce30a74056648519718e5234a711ac789cecad8c7899134987d3da844393d3f577348e344cf621d1b11)
(k 7 11 0x3bc9555c56ab64aa1c97a161bcbf2f8733c52af70e33490aa71f64788f598a1a143e4c659c7d4e1832931ddf270de29e4696847c9c788d318d2234c5d0e72334a9e3e31d271d08115137926652464e2447b53852d3b263574fd466f24c3792691638f11e36722c86a46c705f3961a23480aa2a97885f63cfd0f13)))))))))))
(br 101
(br 103
(br 87
(br 86
(br 64
(k 6 12 0x1517ea02c907bd44fd0a326ca1a2b94d2858fd4fc643dca15a98228a85a8c9b72ca4f92163854247c6125e9bd4442ca5464bc92a3f534d91944ce33ed3f09)
(k 7 12 0x10aa126c39a5c1fa7b9cca1a26a9bfce34d854d143cbf52a047515150d232516127e99499a06386a67338d2e750e14b8c94a509418631a50b42a9428a8355e1a20e10ae19bbec64bf4ca1e4a9424f971a7c284939a47c8a5249c6522334549c72b861a1e472ca4f923f09719fe87))
(br 82
(k 7 11 0x1ca8aba4809ca58a3b290898ec84395d26490110ac95887db248ba36e94fcd4395124748ea0ce594a1220286bdd923248374c9c41a027291b43592588fb46d0d4fb84448e34384a9bd463249e8e1a19bca9bece63a481ca493992349d30d38d070b12a4f89f23a6f3251622c298e92d9f52ea9)
(br 74
(k 7 11 0xf11e2491828a9b4589337c907494318e71fa9bf43c4fd348ff3f6327490345df21b4859177cbf6aa830de1f2c12a412ef924952fd0922471f7ebc4eb1d08fd14719e33d34850e32731458cb8c9ea3af13a885ba51940b94748533e4e98d883106a34088dba5c646d0b78841e46f12264647991b8c3592741a05fa9f)
(k 7 10 0x12e4d93e1029f5889f0f14faa451891bc552c97ea144752742c9b4486f25c4ba7c9492378b24648de8511622c978692378897719d552384719d44252d409c66d1c627b27789171031327b0b749f4548758c8e9898811067510a879388570c3542e513d474fd8f9662247299241a0472878b26863e8e50e2c986a1d461fe8323241c9c9390b448818cb954222443503291ee78b2443503193f52eb5))))
(br 90
(br 82
(k 7 12 0x2a2811518790f7a9f6729cce307baf48ebfe4e3fc3894392c051a38e16890e50b341c9cd24056218281a3c9749e3a05996aa2f51ee72d5c72a9c60a8a878a72068f24e3a2cd0341bfd1a29c8ea3e172908eca53508f8ed44e211ef7938a323e16c90ff23a891fe77498869c67d1dd2e395271ce7da071d11b49e028ebfd1ea9)
(br 122
(k 6 11 0x23a87ccd130930e6952263a25e1e23a94a8ce3430f10e72d22e45d33399e24a5ff518e9592b27cd461e10e45ce67fd0e028d0a787853c06d223aa329e5327)
(k 7 11 0x45dc701395461cf290e794c74c911a3fc041fd2973b95264750f32496a36719030113753d53719023f4f6e54b8c9404b68e753b9449e026495149d3372c350f130d207f34a0c7b508a11278087b64aa51e25419e3a4a61e8d21e9b9ec8d833a19cc54592875387b2347d906484b2c643decb29569a42a2698c839a36525451b54c7526ff)))
(br 96
(br 82
(br 116
(k 6 9 0x9aa7b1b2460e71d85d5c20c8f8e8479072710b41c267a6d0868db1b728bd4353e2a54349c38ca63b4507aa631741885a0c8d7284b936732b294a3e3b330922529722cca11a85ca5030f)
(k 7 10 0x2362a3219b91f3ee8a732028f07da0c7da3e3a23a8f8587f9dc8b468a2a350b09726d5a80bdc4d92e47b94d3290e79a8e720e4e26c8720c8f85c244352e11aff49936131abb94848ffa8a531d2369386d49c051ea9))
(k 6 9 0x9390b44d0e9f10d389361b49b7288726d2a226874741a5ff0f5ea9c4051e25536a912623a468549bc8d34a4dfe09724e52e728a44d2742e53093fd0e08d8da12f90e640a12f73fd36ad))
(br 86
(br 84
(k 7 10 0x1c6a3071a343f4d67589a5c808e384a7c1fd1a2354e2428d212fb1ee849bd26ff212a888987525a5c6488525a7c12df65453d73a4e3624c970fe127518d82fa4e5ae712d4cd0146b961a29c59a344851a937fb8473896a36e7266f786913142937f9014c5093fdc69b)
(br 75
(k 7 10 0x22e999c69b09b8a9fb1d11a4d9190d273ca4e38a8e37e82626971d65190654694a34ca5cb13151909fa465cae11f654e261fce1498934d49aca4384963f62737329030709fb377dd4ce64dd3526c8f89f91bf5c709)
(br 81
(k 7 10 0x21471bf43f5924749b90b45e1ae17ccb48b87d1c7151c6fd899e410b2952bdc39d360f359464125cf2989828a4940c65c2e5043b9e261f66e3991f1cf254c48fd1442ca489cdd0247c4dc5c7ecddc709)
(k 7 11 0x3f5929f0e794992932b264a528724211a9329e5227d92a5081879ee1ce161f2f79990b43d1771881564c94a6269b136648692372194bfc13efd3fd92099a053e2a71f46d1749cb5f2e104b1a44d626385f71b226812469b8c641b8d3e2be9b8f74ddf6c911f4dce26f1c6834988fc6d1326e8bb8d3709))))
(br 94
(k 7 14 0xa70e92250941992a50e73a54a26e6523cf184a7c5394a1093c5ea234469fa3a686697fa9c73a961e28493a950642424ea19fa697fa9c3de4ea5649071ea52c9c71a1d3e8b2067a909509093d48aa127ec4d3e52a5c1d32d192fd898f73a54a13e8e8793a61ef17a8e7515373c43a54b1d11e78a7c4094252b2612a3)
(br 88
(br 66
(k 6 10 0x7953bf43a54a4f48d1fefd5387092d7aa127338d470f0f53854654846d2d47aa54b010e3384a596899a3ce33e8e37ea7c3a4e327c99a3d4a3fdfac9)
(k 7 10 0x11a790e30fac924671c3d1d52c244852a0e9939c309529b443d3638cff1bd2afd2124544f99309528404e671c84899c248e3afd46a8c7f9c23253628e5390147b84808e93ebfd1a1fe8d28c71a7c448fa9b1fe71a2c2025b193333e945468e98ea3d4aa9))
(k 7 11 0xff384898a370b948ea1e24f3d24ea2a1f43808891d4405fe8d3e87fc04434fd3a85d3f51ae570aa47491d3861239ce1235ca23a4fc243dd067391ae55187f9d28339c1a506631ca849fe10d74c9cff41909739c4949d28d4280e9a2a3e3a6f037a4c8b8691f49d1ee725243d017f8a2c04e547a3552a5)))))))
(br 88
(br 79
(br 102
(br 113
(k 6 9 0x2649ba630910b1921e90883c85fa485321d49914247a163245c7ecde126f12587889bf50f988546628ca66fd918c743cfd839e429489aa84b53344c04fa1f4792241fa7d9192387bbe62d3)
(k 7 12 0xef07f51d1c3d8ff331de931522951541dce28a85125f31b09887983bf498bbed23be121a71748c9187999cdc69c6df2811531fa932cca38b8a350e1e4050f8d91b3d4fd2328abbe4623254b9c739fa7791b7c91746e327999a3c91a0e41dea295ce1c28cc6d0b13b85a8c24cf3332161e633237cb1c83a3244c34d33198a892a4e790b393b4e02ff))
(br 126
(k 7 9 0x41c56a6c459f43e4e23b8d34aabc42a3c255c23ed1341cfac721e23a99cc62621c37abe0e4dc3c9a645c4c42516424f21e5a6870f222d4269abe46e31662a63a44c3593771c8d5e4ed4707d3cb8e0eff)
(br 84
(k 6 9 0x8922307267233287b2269190cde7d08f42885ba63a23d1b242ff31c444cb3311e63c2c99a1e69b8cfaa5)
(br 66
(k 7 11 0x1011e4993e463ba43e54a465fead1197faf438d123fd32648ff569195ec845e8f92cd5a4f61e1461f53d87b8ebe246e357c244790f45dc638e263a4c91c709438e95787134c939a6fb38d093249a831cdf3b4c61638da6f9528f911743c74c6e8e99cd4a3c9c3e9fdea112f50a58dbed093a44791724a98c2d8e5a49ba87718dbe5c32d)
(k 6 10 0x3ee3a57be4e907cabd2a3fd7a5695f47431df64790b38cfaa321671abd4a1f4bd13d4754a5ea2c71a3a3e97aa32ac2463a1231e5a22a9b20e59a2aff16709568f51c62cc4ccc5a6848d38abfd7a79)))))
(br 100
(br 82
(k 7 13 0xad15a3e8a738e3a24c7da3e71a1c8f5188728a51a3d5f0913d7f871a1d461ccff1c6d33bd166d07d8fb389a69310e34d27170d3498849bcfb57c2ce60e269cb493143389a645d231b61287718d37f8388c72d47a141feaf29d1238cff0e33b8ff339f5361eeff4388d91b749f6730ee8d9ee3dca769b8d2612d1df45308f722e7bb8c2cba6a27d47ad438cff4d8ff4586538d26246318ff719f51ea9)
(k 7 12 0x109212a2942af26ea2a12730c684a3c48d4247bfc1f51d458ff1c6455fe8b36811739a4c8736c24ff4288f3fc9b54a547e8fd43874885a2e7d47819dd27d71cc48a87d7cc753611222502a30fa9b0fa8e923a2a3d5e12a3f50ea707d3da3c8a93d2431d98a6dfeb5117518399c63ee2a22e737cc25263f48f9c61df451dee336c2448cdaff4387fc543cbe536ad))
(br 86
(br 102
(k 7 12 0x7fa9c4b441e52d326e8bc24de29434e530725af973a8c3dc424f940c5cde036aa70934e627ca05ce9b0ef44caba8e5f638c77f8949f281226c773a2c71a461237f9e54e3e46d0f2e34d89493147d8ef91c68b08fb1ce336c2546870f73ece69487b9bc7bb4dc611936bfc7d9cc94a32658a8a31c64ec77cdeaa989b43bcde69ca54a1fe6f5981f4e66f26e28d197391b7d995f293)
(br 132
(k 7 11 0xef146458719e5364a4c738d234388549be439c93518931fe6f2a6e7458e329c37a4d0aa5126b3039917719bd463fce74581c6a38b9bc56cd31fca740b9c56cf738cdeff4d91f4b447d3653cc47b91f73a47453fc8fa16c726250d3b37a46e3438fb0fea12363993d7f826e86f713737719bc7d9458a8733fc8fa2ee398b4d266d)
(k 7 10 0x1a6a508d2a26f18e761178da4dc2f903e5c7314d9e40f2e34d88dbedc2528386326f11641d1949b4c83a32850a9b8d3638d0748d0e797fc84459362947ba1cca1269b1a67d91d7ca94e6116a508b36a1d8e2629b09b4587f698d33ca64838936989b11669a4cc32908724d0a28a6d4598f197fc54439314d80f751cde6d4dcc5fe1473dd364c52343926ff8c8e347449b85f2fd)))
(br 128
(br 102
(br 73
(k 7 12 0x11ea50f2b31fe8b8c745df229c49d334b4f2c73dc7a24f173fccf4b07cc6e2e4bd8e2431b25ac723ef71e91752d4725296a434347cce6f10e46c3c916ff9391b465eefb0ee33899a269a3fe2a42d1b45df2d3)
(k 7 10 0x20453b8cc714646c8138d3649d3b478af28c46e768f236a29c69b37c5c4d890a5aa323671a6cdf0b0e6699c638d3645494c1c96be54621677a4329252f952a1c3de7638d0e22c70abc4851b2952892acc909ed52ff))
(br 90
(k 7 9 0x1174d926ff0ff46d26f51453689b0f22ca4cfa8cc540fa6f21d460ef35bd4949f527070fa45e8a24e3a46d2d22e4d91749d0deaf911b9e8479c75311e71d9e5a1f64b4b3691f61c4b3219489d90b2d515f21c69b0da9309dd6e5a266e7a2a3d52a5)
(k 7 11 0x44932ff2943e49918e9396859bfc479c72d469e47c859a0ef5294132b346bfe423e41bc439664b7a98e99063c6d132ce638fa59c1dea930e7b4839e86708e185da5f2a596a144986f20ee706f59bfcfa0b347bd451459cb51b47b8449945839210be2ad1566ff4689331cff1267186f7f89b24c99a3c8b73d1463a160ce7d994639bd26126c773cb54aa9)))
(br 135
(br 115
(k 7 13 0xff18c213439e97a2659a73042686f9046a14b599a94998f9a1b34e61f34331a3c839a629e268b262858638f87cc6cffa18813fe261ff3b46da69b0f94091e44d090eecd9487cb343e8ee4951ea563a8c9493534e121d33b7f84c9e49ea1442a34a97a86991a851d26d11e8faa54ab3)
(br 127
(k 7 10 0x22e819cc91b8c5e9fa7192344d8e8b2b64c5c69b1321fa669531731eb63f8e9a3acc8196616669d6cee40cce63892a629e8fd2a6a3030fd2a67b23115458fd3a4a9a8c4d4e1dc8f1515a99a48dfa16b3154a9dc67b)
(k 7 12 0x47cf45151b4d8a924acd1f274ad51f470e9528a54db8c50ce63a44c952f55981519b8f5d33b5195b4d89b718a38e38b98e8f11e639c68b11e19b0794931494e963a8e463850918e730854958ea30a51d33171a6e166f14e1dca7408b36389b718a70a722d4a29d9b2908b53a3c45b8c3bd4a2548d7088f66b1e4626ca70774d94ee314747b1e167b)))
(br 142
(br 73
(k 7 12 0x3a54b153f4234d352aa45f8fd968f53ecf98d9071ff313e5a6b50b59b8a9236b57d885a5a3e636b55f88fa9d076992c7e88bbe59a46c52b1d3741d5220e98aa47fca51922ef95a846d3654c50d537cad47eb34e7170e93f4e642c7c9d31b4dd1c83bfcde0a9749df470e7173fda667)
(br 127
(k 6 9 0xa3b4c90a2a7ea125128e719f481a7a40e8ea92269199c5793d5488aa6cb33f88ad0cd32630319a4851b54ace8e41c8f26dc66f)
(br 55
(k 7 11 0x1dce331c2bc41d02a30ce8f8f8af1028b0f93a502a30b533a3c45946c7a3852a2c7eabdc72307ed4ca38392923cc7ab88f46c4d95e51b8c519328cb1e8f0b03f4ce952655e18e71a354623e859cc3e59a8119a3e56ae34d9091facd1fa47ce996a8c4b51b47d1523e71d45f2b52623a54a59aa51f17)
(k 7 11 0x9b0f95aa3c4d9c62bc66a6ca3a3a047c9d22a2f93a63e23dc6a516a66a129787729cc72670b528a731c669d2479c663c2e8e2bc4595e8138c579514dd57514fd5496a8f16a4c92a334fd153510997c9d32d468335c68d45b1e467b))))
(br 102
(k 7 10 0x34c6f4cabc1f66f52acc262f94a4de4a56a1e4a298e6f39d328f00f3317ec8cf634c94c0c91b8d0e49d1b4a5197f9330c71b73a9c8b8f740c8cb8c8e1538b9cc9490b98c0c3f682e3379a616a36c6dce9b)
(k 7 10 0xe13998e7f8e9529b43fd364cc7f31cfa38431d66ff46aa431d0e18d1e38d0323dfe1c677a848f5787793334ce38bcec7391e71cc4a98e38b87b81bfd36b522e0faf94652717e698df455786f2168b88b2be468f20622e46c77090724a4c6326f34dfefd))))))))
(br 94
(br 83
(br 79
(k 6 8 0x112ff11371a1ca51e216e2a719153fd094394a8526a449fe43491bc4ff438e752b042327ccccca478797f91911541d233cbf5c6cd)
(br 100
(k 5 6 0x42c24d6aa5045bc6263e4f184a1c5293d454d229691cbd0e2548ea24a5a1d6aff)
(k 7 10 0x7ec8d9a529ec9390b398b5528893e59a9310242d4a2668da248d08f85a9496e7063448c14c891d451a49844ad48d16a9333bfc3f50b2764d6272f3d923213430993f9172f16b1d12991a35fe0e74342c7b22646860ced139a8cda198c3c666528cd8d889334a56093b14b438492dcf0f1fe5281b6327ca2c788e736c2450d3373b0450dfe849e50ead)))
(br 113
(br 79
(k 7 10 0x2468aa0ef1123789237e9a68720e449072250a50d514649aa868ca2c43b4e2a2250721dfaff0c90d31bcc2f91f31542a9483907454f2456321162c67977c55320f243c790de7f98bbc9088b0968598bf512cd)
(k 7 12 0x10f66a8466885b243bc756aa50cd50834e2aff5683bd151df45649064547cd15a6853348e8ef6483ec74839eec969ad54a930615299a0ef969ee454f769a94cd49830b3452ab44bd17698d389b250ea3))
(br 73
(br 79
(k 5 8 0x1a7090d342982a53347f893becef849f224efb1468f3fd4a0f28f3fd9b15)
(k 7 11 0x838f5335f74745c8abfc52c2c4248a964fa25cf9668f90fa975a87eb356620c3e59a609c44a5f67cb4c9496a22e8f8a91584bbc74c2d4b1d216509092d4fa3e50e25e7bb4c5abbc779a6f908f428770ce8f5ac2d4ac925247460c2c3792e85a2ef98491509794992f1252ff22a5987f7c8d3276ef4bc24fa3fc4bd2e23ef17cc24849e27cb050e34cef1df1d1f70b06f42cef8aa1260be54aad))
(k 7 12 0x11378a1c44de29f08f66a128385693ef189b9c598a9c4d3eff0a9b348751866c34f14fc2c4384b94ae70f923e973fa1e127f83fa1c206874ba8443a8c4590d43a94ff64bdc669ce43869a1439b0422afd8e9ce9759842e123bce7669ff0f325420e78f9a677a1645b3434d6647a1449cd35990b216c910ba8c751eb552869a94cd1a61e5de8f031c9cd37d898bf60eff14a41d9a212d347c2d3e89))))
(br 100
(br 90
(br 127
(k 6 9 0xe38e8e33dcf68f03c92f476a251da66f137339edc69b2620da89348a58e8a9a3c951c681a6cf640d4348c3ca6c3daa697d2d0ea7)
(br 67
(k 6 7 0x1ef0d0f79d8a791bc43c54e12e4dbc6767b0a57b8d329d021cb133bde32f2468c8f7868a59da62f9)
(br 73
(k 7 11 0x9723a8d8a3cc6163c419de331456260d371a673107ea263b1507d8ebe62e9b1526989e9cc8ab8c7bc34549a67ba9869c5c8d92596cedf21c6691b4699f63a2367b9bc778f729da6e3978670cefb08f33b4c7ba5a8ea2646c7741cf79d9be16a5)
(k 7 12 0x7ca3c1a4f9475c69b2bc8f8475459dbe60223caf7b847a940ea44cc6a6979317c8898ea6dc60894ed1ea50d644abc7c87552871c5d129b859bc1529715269a168f5287ea5c8f578538ee81b8c5390d3c4e33bc2d367b))))
(br 86
(br 73
(k 7 12 0x2a4d3a9a16f722685bc43c4fd89873043d4e3ef111fa9a2ee3849c2970f13f62648469a6efd70c1c718e3978d385839a1642216fb3dc4fa3a85b8e12a514a348a5859fa54c858ce4fa94877d869a12f77189b78c542ca86988fb4762a7e9e208728c77a5e3f3b0fe4d8f777cbc28e3e1de9728dc7172ae51c2e12f9)
(br 79
(k 6 10 0x3e5151c27f8ff12d83bc4789ff1535c0421ca545952a71a625c7fa12a91fe7f1134ba0e613e8ff0ef4bc250e1437f913a9a2c78a14f94d830a154ae3)
(k 7 10 0x38c28c97aa67cabdee2127795369a5c3e4f29b718e1294359424cabc7ca2a9b859bc50ca57b91503499c7f8ab8d362548b53bfc0e73b3fdee1fa7f9b54e1ff15425c61ac8a9fc358a33fbdca70a5428dae30e39192e29ce34d8973f9def19787e87bc55c678cec78898c5d2371c25f287)))
(br 87
(k 7 9 0x3fc859d43fcf63fd3e890fd50932142872767b20f0b7b88742d4e47cf725e8725e919ec9da7a37c2c9f44b943e50e3d90d7fa160db1510d979fef710d3d91f0b3a885bec47c7c34e7a96a428521647b951247c7fc24939a6859b485b954ea5)
(k 6 9 0xa925e4392f49891c2491b85133d952e50fe4987ba2e70a4d460f70b1d55239442d3643bc54e950f73bcf6384ef4992742c890da1b612385ca93518934bc7b11f0b428859d552a5))))
(br 112
(br 86
(k 7 11 0x21439a5c4351b21273379a425d0754a3425e1225dfa1bd9af90852a68a2a6661cb073e4fee71caac819d272d7c93b84873a6c83a7c938d92110e4992d7383fcb5f2cd0af839cea9126e586c2c7e9f2434cd23e21632e5425ce7fa9c4091926627c938d846ea28196be59a11f40883a4e371907fa88929972889a7c93126b30de4f89741d271b14559bfd5301)
(br 89
(k 7 9 0x3f4e505451a49aa63a1127b39ca38a931dce9372c7c7281fdfecd4f8e74c8cd39466a9c45a4d4b1508f43425d271b31dca0c773912e50c797a5a24f6944b354a126e731c738a50c68d7f8c720c1b51e8d49c9c11e3fa35fe1b4c70c7669a48d49c6d5301)
(br 87
(k 7 10 0x27c4cd3eef1ff0723a48dca3d8fd15339b950f1f24a50d1f9691e8d86d21aa5141528811cd32cd13d478992961ae509547bf4eb0b21a2259a21ae54c899b34992a446d0b968a34cd9a8952c04919013950e54c72c3616405fea7)
(br 95
(k 7 13 0x24c8698e8aa029921231dfa20ee7728cd4ca9c7ea1e0e68aa2473a9c25c849b63e232e78aa4dcaa1099b9d4e85a0239d171130b22f014783dc2d8e46c7529ca6a0f014caa4436162243698e1070b5487cc540da63be5271b1cf33669d68e14e7b42e1e47c84a4ca7728852364bd2d66be41ee6623d4642a244b90644aa602a5)
(k 5 9 0x46c3e667f9264fa9c498ea24c9f7e84f92624ceb3173c2c4b4fa4999a25c99a3696a4d4b01)))))
(br 115
(br 82
(br 83
(k 7 8 0x8090972a14369ca4348d13b87b4d0ab30993e59a7289344cd384ab423d9a5689323a73a188f0e5406a67385845a048ea3c8e9cda6c12361ce1e234cd1ca8dc75122368d07387a3ad37c91b43439c3dd2b5)
(br 73
(br 84
(k 6 9 0xe5404671fe891fe771ca216028f11e7b88f242ff80acc0db0b47c308be33ccd0147b0486947988758f889cb602c7)
(k 7 12 0xffa1a14809ca23c73428fb47d9a63afc21acd7c91b3fe12ad0e66388fa37437c88ec7e1274b048084064a88ad51208f5a88f6098f3346df274a343fc8dafd0a6391b1138ac74e54056a9b0974ca1223d1d3956a23cff20e8fc6d82d321aa3a025195a236893a56a1cc9996a2135336a3d824cd31202282989b582994258f0b))
(k 7 10 0xc1182f92a439952e51162a70951ab4608b5305f249c22e4f0d266c7548cd394c113669be469c2441966a97b88310a5491b5aa6c4251b60a7c073a99b5825aa3ca0a6254a12c7859d45188f7287134d0a3fd524cc8511e41aa43b91ea35f851bdc8fa17070729dd4633425d6d1f330e6519664ccb0c7d0b47c756a89)))
(br 73
(br 86
(br 102
(k 6 9 0x23e89ca47b9279490922669a672940cc4425198d9fe0fe45c4e53150973a919454a1943297f8859a63fca441c2502c12668b884a8d338f9f61c44cec71926e36f9)
(k 7 11 0x10794ad40df4594b0460c242ccfb18cd3428fb3fc544c9152d445bc459a628ab9652253153c5fe1f2851b47ca8c7c9fc44cfe69a5e127d0b539494bc6624b4e53c60e28a4cbc62a1432960915305fe1f28a9b489a16c11e29784a1c428fe11f78aa4d3368f73fcf14a56a0a2852d62a1e28dad5f29b))
(br 90
(k 7 11 0x1312ce7a868faff26249d158f91b49e1acd26226d1217552136699248a966839748dc94c19494311b94a668d34c8da6df31d0890f27d899fe059b391e3eccc2a4be3ec4cad9827cd0dea3e537011074c4b4a62949f62614b89cc536e5)
(k 6 10 0x13126c98b344299a404e5335461368491566b9542bf0729b44cd2b1d53901047c04bef55489993e8e90b46d1f44dcaa70ea7f88fa351ea966b043068a90844e02a925a9098e8d7a8a1234fab3)))
(br 79
(k 6 10 0xb30f91138d98e699a93b183537fab44852d49cfa548851fe8d6083c9ac839fc358c13fa1c9b13b8a982ff56c0419b0756909335830b069a668891e7fb35820c189a1ccd1538abfd5aa7)
(br 76
(k 7 9 0x475134d9017a85194f1d2168366afc3d43ab3552202f53951d0778ea1e23e7372b354ec11ca1d46b808a293b90c04a2bddfe3dc49e7a96890a5ad33e8f146c05eab30acc052e455fe3c51514ee53fd0e1eea91ee53bc4f918e538d33fc553612ef71027f889c558e7f29d9aad)
(k 7 11 0x19aa910f66a3ab52cc12966a8e0e60c2c2cc43a2450deaf90f97aa5c3fcf144a6d6a3d422566ff548b325c8726cff56c047c91125cf95a820c8f54b35823fd6656bdc549ca3959a404e526a43d017f902770cd47636635a8873fd5a4050f1e29094b2433b87bd566a7)))))
(br 82
(br 127
(br 113
(k 6 8 0x34c69b344f89f69c248182dcd62a50e1245509698834049f54abc81881ca63a456021dca89a68f29e1eb5)
(k 7 11 0x49ca3b4c2d4c19489f22c9b116b320d52334af10eb544c048d9063055a15737b048396733ad4c78e8b51827120e6096ad38a88531ccd30444ad4638b3908677daa6029311a0c111b5187ba56aa70a95a8b5448af30436aa45490d94ad4ea26c49b4c8d56885252cd30459e865988344ad4544379068f5a93b90aa602f7))
(br 73
(br 90
(k 6 10 0x7dd748dc3486b348590b45d1e4b5c6832a246c96cecb24a52d25b253086d4348d60c04309824bd4747d0727717a88a39479bc6ca8983174d92d778a741c98c5da71d)
(k 7 12 0x4041be76ad13e8086f1c636a5d5a3bcd31863b1508fc5cb331e3a1c677a166d56c248da2e638f70db1b20c5463f1d10b9686d31e37015f84192e491cc28ce26556b3422f01a28979991b2031711f28b17a19a6213252032d859b44688d7d92f333991b45c419a73323e8091ba39018ba166d4784b91b47cf745e867117e41a6c41c2c4193e28efb45d078eb4c9226c8d42d8ec1))
(br 83
(k 5 8 0xa8a348ea1e18f3338e032f0c1a3c2c819338095a8719a23686b4d829f)
(br 113
(k 6 10 0x27c8ea020309f66f2342d3f1510b4fc2412e46a1c631be760971bd0b3b8a8438c7571de85a8642e7a6d84ab486aba42c31c5d0612596cee0223c27a2a699bc699ee3ab5)
(k 7 11 0x99b342668f608a35f88f5acec8f93b8789f8d84bb1c5a89ebbd82871829f998a3a0234e7687073778cd2d53669886a0c7334d0e2770131c5dee31c478d343b04aea1ab513d57c241bd3620d3e43456a0329266c743b36167507bb4e121468d34d9a21247d9aa35f88334c8aa1266c2d5e11f37c8c23d1a6990147cf74d8a2c048fc74c71710680a1cae8438df0196a6266c2d6a89)))))
(k 7 10 0x4d88da9dea246266d38d8d34ca9d9ac10f11c6790f1859c68522ac14d87dc5463c2c8ba46e38492320e6387586c2c8d98f1518e26e370166ab41a71b8083ac34f1859232363f646951e28aa127eab5c6af))))))))
(br 125
(br 73
(br 91
(br 106
(br 72
(k 7 12 0x46d1549c89a3e9384db063b590bda0886c9ca2c6c609ee1b68b1f1fa8190360a8b1daca248f99e226823bc3be3ee598aa43ea1a36b248da3e8abe4989f2609277b873a76633be662149988b89b9cb3cee2a474f544e3635c8ac7460c4e072925e4191d4a43bc7c59e771513b8ac0e6e4a4a2a629dc562709)
(br 77
(k 6 9 0x19e7c8fd44a5411a85a293116c0b7598e9e42e8898e91a67998d73948fa33651aec511b2910341a24dac12321ec6d1de899887923a898a896cc5f2565454c444c7582b5)
(br 107
(k 5 9 0x22436ab48a92d25a6d58a143c88ea24f9969ca44d37848474f2892862aa3142c1)
(k 7 11 0x2063dd065463aa915a1e542428e519e793e56a20d312cc89b3d52424fd0da4193133e3aa9448e51ca7cad420e8e47dca4c4cf8eaa4bee10b14590a4051d3c91923a79116c97e8cf4547c901899ff1b3dd6a3fdca254a3a528acdd131ca64a1414c5b9ba5c44d3e72a8e127d06d4199225ccf56877ccc99a4e793dd6a20cc97e8ad96901324ff8a86d25d1572864a551320e1287))))
(br 113
(k 7 11 0x25e2bd095ee6e4f1627c98c97884a4676b31378489f5787ccb4ada63214ddaea325a1098ad9c2545fa7c867623b2d2b698c865e2be3ed30e54c457c765e424af35e6e35d191926bc8435cf7150e24ac76770322a4894f0914dcde1253d2f13e81cdd5f1b)
(br 127
(br 144
(k 7 10 0x536b7272b61af5b9494f56e032f0b360911404d74586bb0479b3c609e729a5cdc395371ae72d6e521a6d73962a2b48c8f2449327d112cd0af8c9334d80cec1de024a88eca4995e8951ce631c2668fa489dcad94229a7d1333)
(k 7 10 0x11d26f291093058a17c890a148b043e922b3948669cab323ac180c9c80901978e72f4b5396531b2361ce58d6d439392942494a135d9b9274a42c6535d9dc543193e1ecc133cee18c589dc8aa3a88a7c608b5306230d44894a631d27d7b33))
(br 64
(br 134
(k 7 11 0x1012b4579c27911225b694c532405f2cd08992489d44fa3e59a20cc94050b3e50e1065b0c94065e5f57ad498b943e64e7b951628f98082fabce594a44669ae05b17e96835787921496a666b9ca40d066d4d84cd278cb144751381ca522c1)
(br 141
(k 7 12 0x1271c25f26c489c2668cd454c12ce4e3349189866ac4b32f836b045989e4fa14914d93722c9f57d742bd2a47d2f89858d3484c566f031c24059a4047d26e80a464e474e116a911e648a02cd2f8c126e80a149ba02914d8954042fcdd5ef9)
(br 148
(k 7 13 0x26caf3d4579ae35e3a1aead588ad4d857ab4c22b50b1508735c41abd7a087459b47c99eaf5689b42c24475098aa62e505ea0d5e314850e5a2a3536c115e6993360897305ca4ec56b9e2a17a492143b906c11f267966ad848e515b09287152e867966ad7ba448e8f32b4f7394fa19cf54392217d5eb5)
(br 155
(k 7 10 0x1334c43c95e3cc506069160c7c7ec441d27cb0666266af2cd317ec74579364451dac87d23aaf7489b2bd1d7ccb473a3a26d12648af245d235c506d6a3b351d7cc548e99e1224d9b4af1671d8f8ad12d49ed6a3be4a3b9c5195a9f276a1c762b09)
(k 7 11 0x13b22615ae11827cabe322bcc18a9153e4c18eccc98aaa8090189a3b2f1825986690af980880be47ca162b271921ee44d9c4899b473ce822250946967182f3103a6d1e3a59dce33d3130459d9313262ef4065f1f)))))
(br 134
(br 50
(k 6 10 0x8d2b46bb1435ce1628d73165a7915e6b95a3cd0135d3290a14405c257aa46b95ee50f95691242cf354b344a4be18b1920699207294b846e83694a4c944893bdc7aa0693a27295992746df291)
(br 36
(br 155
(k 5 7 0x4751b1f32d1932109932642c523639e4210a7b96c0457aa2244bd2d58224eb53d65b29)
(k 7 13 0x4b496c4c09f3e5c34796c6c9884fa3b5f19a8ebcc3e4c1b2a9b0ba7898b347cb84305371da3ccc6b88523a649cb6519e750d732642c523a6bca6da3d44a4c590b5eb6474d78993319b2119b2d16a66922245361f2b52c90b4580cbc1ce912f84f9af31091738914fd6d122bc4cb349107748af58233480a52911229f1ea709454a522e75985a9f4cd2445aca45a89142c05f327))
(k 7 10 0x8dd3c336374725219a48c06362bc80b34f535e5a4a4d715e6b99a4890b0190cbc948a92d4cd2463635caf9088919a711f4799ae6d2165b370c13690a899299b8c12157a404adc2da651c60c7494a032f3e47c87160c2d2327)))
(br 50
(br 141
(k 6 10 0x1294543cd0a54bd49684b17dca474e52826d90b844cd2156962448b12b5f216644d6d52cd1c28e880c7c7ca52f5a7894a6eb3129ada02f993894d76269123a8092a9089ba249bc0cbeaf)
(k 7 13 0x6d4b48aa1c3ce4254bd4484da4c5cad725e25e852a59e2148eac62aaf0fa2ccf93dc679665d5687519e4c8eb4f2244555a729763a33cf946a4470889488a9669ae3848ea448ab5c588fd4453154b34f2062a24b333e428aa447cb344c6422b4858ab5d1623ae90bef510a2b552e11129485f7cb5c908ad7c952cd9693340440d131f25a8e88b90b3c3be9e2e93e47545244cd44c555f37))
(br 124
(k 6 11 0x4ac249ba02849ea913848aa6680b3456915514b53e9016690148c9c7091d7a88eac59a5f11d4a91d808b516a899ba6ca792a8090317e6eaf)
(k 7 12 0x2cc93a3a91166e12b680b344aa029b099669c28e97c729922bccd3868229e4da26b33d844d6c57922c11231573895214b51b4adb35621193ec4c4de2a62c245a98a3eb844de9a60abd3e4250112a5a97acf137150b52f652c18ed7426d2a4be26504e12aa1ee8f093266f0310120289978899b91f19f3757866ac46099f1d4056b1927292933e3a80cbe9f21))))))))
(br 87
(br 115
(br 128
(k 6 9 0x998c1938f93066e9f02fd3e4e97a6e8b0b6978574b76b9b82f8b547a1b274bc5a98248cde96b322a90a5216a810bf3893673a284a5232786894cddff3f)
(br 142
(k 6 11 0x4a49e854e16534b20e4a59f43129609f253e2b270ad244a9598ad6096a2d5216291b4359f2f1ff331825a8e115aa96792126e2a5752d4cc94c5460c858b37)
(br 114
(k 5 7 0x232f712149e1b0b2a64cdff1518224f7f388a5acd15145244e254b062729)
(k 7 11 0x29460a546296a7d16b0d0c59b87fa52c5418609fe839e8f94844aa6f0918a83244fa8691927f0b13344c559b552328d93f4b6fe167274cd06294b326715266cf898e93e5094566e11962a5d3f41c8cb3e864b499c547cc9c628f9424e31b11e7fc658229645536849b40dce29106f16ce241a26a915245522c52a620d526282da04ff38b041ad8a4dad652ad))))
(br 103
(k 7 12 0xa9898e2ad05338b2497c0497a0c8f91d8992f47e0212225ec58e86b569c44753f4bd8a8325f01b3a5ca78ad0e141b26664065ef708dcd6a6a58649a49f0a996c768627c41d4e670729652e3a4593ea98e12a509212ad1c3010e2549c2c97b85b13e8095a531c262a0d2f37)
(br 127
(k 6 10 0x9f9154f860a7e024fc709369f9b99c8a872a03679fa1c287152a48a8c19083f328ce304b6c53866e972664662a4552120c5ea46aa4552956921728a5c9c90cde3b07)
(br 151
(k 7 10 0x20c41a5d271fa909457ccdc7ca4e3146998ab13e52f1d25271b9439521a69279f8b521ac17cc049f8f940945869014354d0bf3f3e64e3e66e17d4d7bb24628a5244e54253f94894af4cd3942f6530911964bf50212327334e54b49f89113f629b59321868a53e490cfdc6d7)
(br 133
(k 6 10 0x4067f2943448529a790d93bdca188aca438e7721a78a7c364ed72a6998e53267e1c73f26753242969539d8c127e664a4e19fdb4e24cd064551d4848aa5a90b8d2b07)
(br 157
(k 7 12 0x5688fa25156490107d94b2562252ef0ef64a03277ca1c38d298caaa38e9e8f9010be810e280856af5df29202e3b388095a6f23a8aa429f9ba5c242efa68949c62a48495242ef728a6bbc71a6e9f80bdc18b154766e0dead1197eb24e52cea9c74e2454fd232ad2a31d28a71b952b071fa06d62b262a45502454fd478528d27c9626d16272a8c911222c2c9112b136c86520de2fc0dc6d7)
(k 5 7 0x11b44cef35c8dbdc46e4214e67072224ce3a15307908c94262b37)))))))
(br 89
(br 137
(br 115
(k 7 12 0x1c49b96a128525aa93046a9fee50ff9e8c14b515a092d1e709304e5a59b44584da12ad4288d608751b48d2b4528c50d54d146a8e9938e94a62a1026acb6962531d39606b515d94929868a5ca6064a6122262a91)
(k 7 11 0x4b51f4046086d0da4695b45549225aca44887f244fd7992d46e3a2d6afc6e020f25a9c2d518a40848b14ca6abcccf372022c49f23e14aa921491949941fd624fa04d579c9c18b2d7091d4a4819d872a02cd2f65e0fd9793e8111294995e62529ec6c315195ec55fe97))
(br 128
(k 7 10 0x1373349bb840e7a2c7c9bc6dc246ce725a8dcde3a9b26e458e14bcec454b52a51e3948da1aa92d5c25151507f2be5b47d059a2050d15a1dc5f86b9d23270f2729821525f1525bb29271379093b93a2d1b3b9374849093b8ccfd1b4b8a9a6f210478bee52d85f45c9dceff)
(br 155
(br 142
(k 6 10 0x11a62c85153f4668f94a4895a8e13c8cf2c4c54a5532d1c2314f2454c528ee1668ad1c2d5549271c33b39d222f6b597ba9c7dfb091224da3e3349126e2a39cd562b044865b1b)
(br 121
(k 5 9 0xcd222fd091b5c9c152a5334ca7195b7fc847ea424a50649cda3551162c242c4c566862c46131b)
(k 7 12 0xc10ff8aa4e8dad4939ce91109529c2669097f8e113646d0952a14c14f8ff0978acec97c0c67c7c3e91a86b9d235522a13667848ff3844198b092128a906cd3f82354a84a144db048fa36a91f2cda2896d2c60907031c31b5a845a07151c284c6d2347067c85c26692d39e124849093e70c267625a609ef1f0cd7cc552118a39cdb0914784c6d3622c5acda5a96b1dd22e793890a2ac11cf0922a90a2dfead)))
(br 65
(k 5 9 0x73d3cff23a25c81a424a612e73de9e7fcbc39c595fe234a9245cf5b2d897ca69727)
(br 56
(br 173
(k 6 10 0x4bcecff1fe2991b334e12f8cd33d1c25e6d849fee708522c771fc6699d5a1f48aa94c14f894ac4d528ae711e3f8be3bbfdca4bcff27c86b9d2327)
(k 7 10 0x96d3c9a8e196d1ca3c7ca3897245c33f4ec3f8ce3cc671b451d4a7f0be33a463628b551cf4f4fcaacecb7272421ff073dc5e8ff42491948cd38433a6e5b478d8e3232f71026a86d3169f0928e4b92173c745952e73bfe5e47521115485fe669c29722a1fb4b8ec1e776d))
(k 7 11 0x3fc2458a314cf47212629c27fb9c378ce3f8369bc7c9aa7f19e8e1fc6d72c9c7f8e14652d454672325498a70c6e8e3fce173897929435ce91162384e74cb964e1ca8ecbc7f91d97a5c3cce52431d97b9cf7086a3b2d232f79788c89b949b4c547606384669ea70a5c4b9423d56a678dd1eda5f))))))
(br 95
(br 90
(k 7 11 0x2333346c386375b3bc8d8939cc386333346cbe77a4449cee22677cbd474b9472560e1f31b305cf1d1de2533f2449fb4d0e30418b297acfdcef30739cc6a8d558cc5128c9d224ea509b73c4e52e5122528e123ad58c945244478e6a53351d449274b449e8a294e1969b4a3c75f301)
(br 88
(k 7 10 0x3cd01036ca676d71ae83b944749db5c8e9af213689792f6ab5c6abce12425fa4741c4e9948e1425aa6d72a5c48410e7bb5593093692751cc97e883b548d0739ce1239cd5709b5ca8b089529c244cf50734fdce43c25e62524491ea525ae113d3552936c25ca1ca7ba942621c6526d439ef096484b49fcc4da2132d3fb55ae85)
(br 82
(br 134
(k 5 8 0x3dc4fe4296c2c79ccc9fa5a60ca48d8d79698272c4c9099a33485969ca3e58301)
(k 7 12 0xc94047c93373c543868e798e54aa031f12a77a031d0485a696a134f3dcda1c48d4752230509325013944ba0f1d1077c8978ed1c469f28ebcce7291134052e7983e471398be97a38314e6c11ca2fa14799ca7f2063ba45cf1b1ae30a1228dca35c6bc5494b95094291f1ce6bc559a51cd724ee7608c9424e51f2729aec14a873b947cb3499b06028f))
(br 80
(k 7 11 0x304466668d9091c34535483c6eb63dc8ab55de910fd3bd2e27ecd4246a8e6c173bcc9484ca32fd05eca62a9111348b05aad717a7e8d718b09368fd236869fac50fad548b2424666838da092a3c7dc2124c17395923e86b2499c65aae5)
(k 6 9 0x3f50940439dea39e12f312a255c2c91aa649c2e51e673b3496a7e7089564872cec2fa7f4718b2f6ab5c234f31df4739ce611d62b24e712e839eebd9492f51d0144e1a3f4ef3848d22a84b15aa91)))))
(br 103
(br 90
(k 7 11 0x1fca9106398be1c68d2a54b1d242476a2242a89cd1a4852962bd44b63e8c9194743dc7d1e4fd1f4dce62671912256a031f475aa1017ccb48ea027b1013ba4439d074aa6e73122809928e97e36e110197aa68ea6e385ce21c8da5b3710396a36e78684b9013cd0f670ef372524b60218b2979b9d0220279a1c8dcdc468915492d70b9dab1326e306420ee7911d3bb06662a46291b294667e41e36ff)
(br 94
(k 6 10 0x3146a884924d562a4489909398839ea711eb3744d229f0fa11b094288d608713147fa268d23b190c64bcd54dd8a252d52047346c2484be522ad0834292211d94a4494b04e20ff9084984a458aa5)
(br 96
(k 7 10 0xf340462c744a86d6a9ee9b0e29b919121b29a5fe23a7720473103133fd22204730738f8868e64f96cdc84bdd36ad13e474be4d87726c89a3b29868b6a1b1d4548da66e94789b04d8ce3b294248f91b4dc73cce3ae93991d235fea5)
(k 6 11 0x13d434fd2032d242969513551b488d54dc7489a6f0921290a3aff1fa1b612484399c289d4470cfc8e9ce90c6c4be068fa6f0948843c4cff26f0954913242e12070923a349361c72f43aa592ad))))
(br 81
(br 94
(k 7 12 0x3cc7b89528eef23aa39e737849cc848368ef4bc255a25cf910b314ee4bc25e644c315aa3166f094f9f45683bb264238c699ee8f8a89f1a677a3c775a842cc27723a8f84a949f9a64b9277ca12cd10d27e0e17dee4252741c849a7453dcee13f3b4bc69d1c9dbdd2e9128e1f2a544d09568a2a0e1c68e97be59287)
(br 90
(k 7 11 0x7725ce70f94f89779bd489a4e2c3274783bb94ad2327c9f5aa11e791ce83b94e6e11ce1dca3a5e0225de6cd101719121cce33b84fcb4f724eef4051ea520234cf7649ca1a727798d5978808b32d3dc70b968e5f1aa514d57086d434e144d9287)
(br 98
(k 7 12 0x4fa8e79cb4790bdc568e49d1d79c244b8a933509212c914a9fa12f33b83f8bec909727d63096b994648d36b8c913b58b5e4210ec935c4fd0b39ab61248891096d3ceea554ca470922668f354c3496a2a8e8f3669474de1203c8db2f90a12b16bb8c7e89125c4889f3cdeb3f548970ad35e5b3f849090f2848b19db5e2ad5)
(k 7 10 0x1b47b8e683b847ea121fc9da7e2ad720e7c9153dc70cfc97c24da871a634d0b8a92938c8acde12a510943884ab5ae0a9369dc90a12ad242548369de133723c7293784b8d4a3e4474999691622a39ab4a3b5e13371099b93f6bb8d9ab1))))
(br 105
(br 88
(k 7 10 0x3fc7fa1cf71213c8da3fcfed70ff49cee1fdae9f0e56691d6b8389df090da4be42d7948a7b363619a335fb471fa90cedc6424e513b445af2125e9da7e99907276d7909c44859b0119a334e24297dfe97)
(k 7 13 0x1ae9b1fe950d749df2831ae4fa3c334ff21d279f87f99c875292e838868777fbcd82a90cd5290912e435296bbcd8224284a9592ad2127c8ff4188312f94bbd5a1c47c982950ee7b8851252e7d077c550942982a50ff46d273ba44869fe0e244b0479909fa48522d74faf44387094b533bc7c9fe87a39ee2369b266771061c28ec047d2951e42cc13bc9c9d88f93bdd3eb5))
(k 7 10 0xf923c94bfc4892e3f47e8db1522a85649291093e4fe90a7d82ad1828598a3fe2a10a608c1454f2713164238c970896a9c68b12e737e87141c1c6428cbdce30f93251938c548c87190a12c548af472a12968da3fa4218b214b89b9fc9b9cd9ab1))))))))
(br 103
(br 89
(br 72
(br 128
(k 4 6 0x1ef2f14a34cdc2b51d5a91b1f1c28ea26e7)
(br 155
(k 6 9 0x3a4f92f462a3a17c7b5b846a3b0911b450797ea127d0f68e8d246aa4ef1f11f4a452c761228a7d8a8a956642e7)
(k 7 10 0x46d210f639c7ca3947919291cef3237471c71d97897c851bad97c819039e8bd9a84fabc2367b039190339e7e1ce579948eb8e5e0ce70cfc94d144694a70d6e3e710811a51d11640ea29f9ee84a36462948197a0c5466a3cd039493d4c52f5b8989099a8e9a2a05ce39c8d4d48fcc43bcfd8f13)))
(br 84
(k 7 10 0x9b081c6e8e2949b2365f1d0ad848f32b5fe51d3d1372f8e9c41b61223c9b5689b0c588c2488bfde611e4dc2484b9c52936354e944cb41d5121d4fd45abe3b371361fd1a18e73a6c8d92996aa23f8ff3da363a2243f8f68d0d53b9ce9b79c4c5291b8e89b236260931b23dc246dff01)
(br 90
(k 5 6 0xe10ff3f8f74b5c2a107fca51a70a94a898a3d4acb84f238440abe3246df29f)
(k 7 11 0x9794283062d865a475cf3714ac71362f440ab55efd1424d9fa2029b968a113696d1c4d88346cfc2353626d433784873ac48d24220c4458b3784a94425e6a14582055a9b579b424296b1d1a1ce88cdd624f88f1ce44e5a1fa96a055e9b5687f09b96b1d21509e40fe41c24f51faaf4f8908fa7f0f53fd06b75081fe3fa0e133511a42562b7528e92343f9134f89bc85e6a11153fe6e89ab47fc053685))))
(br 77
(br 87
(k 7 10 0x9f3245b89f73c4c2a58a25a326428356c3429729899219b93707b94a427799bfc15b3360894ab61215b294ce2a25486ab65a213377ea04998952b52e4cdee7388491260b14ac9157ca548a9fead3266e7311d4a880ac52e06984b166e15b3712a489dd6ee3)
(br 91
(k 7 11 0x1fa849344aa026ac446295a5292b2d3d4448ff4a94a4692d28a99a5af34083ba0daac11f2405aa4ccff3b846bccc927a1438c4bcf9409c651489c25aa638f9217aa441e72d8da5e4448e9217ad0c4865af39ba2c8fa8e44e6211d89d3d479684452d84b8c46a3b139b885244489547923ac10da4291d3ccb666c7)
(br 88
(k 6 10 0xfd1fa7a913254a596c7439e2a7ea1244e5aad2427e8909fb374fe12f306d8aa430126e8086d8a8d54de123ccff2861c5119b9cce39089bc749bc45fa8b23a7f93347884c452d7189f3cc96c75aaa9)
(br 86
(k 7 10 0x24283212609154258f1310e38d5244c90c058a202730e69722677608424c639cdd011354a69e425512ec4d8f1f1aa5291a5496d26715102398f95b66e7725d82294205073115358e6f091524dc8ad3e528489ad3c2dcfdd31363cb45492226f0920c54d4f1d34b969372534f84c4d8ee7)
(k 7 9 0x242809cc8ea02c710680a5e8f83488324c751596ca43ce6e8991541c243d63ae908ea5d4a1dc3bbcc88a7daa38c7392d39dab1d13d88bfc8fa5a21cd225d4246dcf136291f25b1b12d436628eccc84b8c9692d8099239d2d8ec4d8ea9)))))
(br 69
(br 87
(k 7 13 0xc925e71a44548fd649431cc4bb8d3e20ee3489c44d52d838e79f94f3dc4b4fda7c1e463dcb710d38e427ed542dd4b1d97a0c38e5e23b211c6fd4185b8df033fce348a548482131d41992b7111919c6a9a289f044a94955b8956292354c745bb26420692058a4856e8318ae34896332490a12398e94255971c75fb370c9248ca7f9373987cadcc50a590cbd0b419c701)
(k 7 10 0xf326e113217a87320c4698a7ecde129f21626f096288d13f63c2c749ea20c3bcde12c560a942028f2554a4b50326f0962aa47e8f51fa951fb378e8954dc4de42ff798ff808871fc71c84fd4f91d3fcf50e22944f9f4a6a22739bc258eb10873fd2a3847d07d8ecb5035487aa5b3707fc76468185891b37799dc23a7797897a17294269e7fa0d4ab7))
(br 65
(br 87
(br 79
(k 7 11 0x38490b1488992fd0f94666641e4621315475211098e8c990d4d239b9cc9691530666232c1a2923464a2c54ac9f32d5a9097ea043e51960919232f74b56a324a1d8470a16430d0f94656a41cac9d3377ea12e3)
(br 72
(k 6 8 0x1092a2c914a5bca4999333d9152ab21a9834b15192de3aff27e25e99c747c8d345c087ca328eccd2f81b8c2a30991a2a1cf4512fa8d55018c8bd216629035bab65281)
(k 7 12 0x109474eac50849b479439031dceaad0f64bd1d224f93a8ff34ad47e96ebd0fd5e96a811594258a7087740d6e212c521592a113f7490b9492d5150a4756a4a494ba58242d1d1a43fd4234b248990890a1470a166d84a94515824545bcb4da1fe89296421a4872322b52d80a056a42d53475fa95)))
(br 91
(k 7 9 0x489c27a98c96b1c97887a3c0c70897438909e5090f27b92f84c0d22ad0c11ff214b448c24ee28ef51196ab85138194f48c7fccc485eb3763a844bcc6484c14b49ba5f093b894a131d1224291d5565284cbe06a5)
(k 7 12 0x40e12ad18a11d949d24758ac152909384ff25a7383ccb491c24ff63a1c40ce762a94245ce44c349ab093fe3210e790c643c258a7eaf55a3f47f8ff43a24359353150f29034b1e26709ff191c2f95aa5c7381e6263f4c584b1e5a1ab093f4855e8bd3d4316121fd1574a9582192a50ee4b888a5a810f2d54392d63c4c0d599bdc3d9e622355593e65ae1121a88ac903513c85d7cbd56a9f)))
(k 7 12 0x2a41fec754909102f527eff589133d4ff5aa5c628915e86ac4cf55a8f516a62c4d0216a7d3d45e98b0988a7c9689725ab50b54b96e2b4a52de0628e2c271648c91ce6e9f5ea463a222977f87325c4b89ab158e27c9aa7a975888fa5d5a51d3d5b9c4588734f8a12456f378482d53e7109fa285bcbc90d0e3a9525e25e7f01101439014b8851e497232b5405374f84b8f3211378ebf48093eb54a9cd5ee3)))))
(br 113
(br 91
(br 87
(k 7 12 0x4cdf235e46953b88914f91a76972d425d5a5ac044492e4bdf24cc97d553d50c7ca134f91a553e6b2029b897a3a4fd152d4254a0d69f8a8a2cbc37cddf2a30913796a4b91d23b03242999334dd129f8a93316b2f15a5acddf29b23a7f8a6c74424e94fc5481a3af99b899a5a81a9496a06f99788e9f33727e4683)
(br 107
(k 7 10 0x91a6f092464c4bd4466e129b19a7679dc545ea231b28628434d12bd9797b2f451c466e2549b09f3c9caa334e772109bc24f925e9ba0d0a26c9f263590c63ba244dca56a1f32f51cb44653146cf62845aa94909214896a9b20c90a8e6f03)
(br 127
(k 6 10 0x4dd3b17a888bd919679dc54a788ea027296c5eb4e5e1f4bd4466e11af3404e534e7721098a2ae52a32150864a42850aaa92428a9e4d38883ba0c35a7d7b33)
(br 132
(k 7 11 0x53d1f2068fa5b474f54322a16e4281cec53e468314d3e68e47d4353e5a0da25c9b0b6a52463b4d23f1548e769509f2589727c4b8fd549ec7293ea39d844c0c23566454a6a2b5d485033dced220fe4892c2d8588918e96c8aa8eba81ced4a4842252b1f13b2d94631c85b1cb42268a90c444c4f9a38245ab15afc0d3737)
(br 142
(k 7 11 0x394989e4b51fa8ac7c255462765b4b8e905b4abe4f20b6f95acb44b4e551872d1d2e25a7ed1d2f3c87ccbd475ac0c249f27487f4c92923ef9308bd40d2d136418eef9146895a896a07293a5caa5137908254699ca4d318ef332763a4f926c563e0c6518893d90618c7b0f64d97c8326d1c1b53164a527ccbe0626e1c53eb326e5654a4a9ec454e24a8de3b8a79ec6f2fa8c4ccc63b92f81a0d7a91)
(k 6 10 0x16b032fd1c40ea290cbc40dfa96a2240e2a90cdc34e225a88fb4cf7a2a0648c81ca5ca10154c465a27e2a1a640def4523ee50e972c54a786da3ada9b88941cb662a5))))))
(br 79
(br 87
(k 7 9 0x39ccd1542441e76979452466e4ed4f41d375abe44dca38491113784c8dfa0a59d9217fa4673071919ad6ab11662454a10e73079449aefe1dc730919e4a2245126b4a87ec1cd72943c90a7ea250648cf9134611228922a919625651148d12fd08b20d1274b166ebd)
(br 94
(k 6 11 0x1472770727664cdc34c89428a1c55225aa9434e2a1ccd390bfc22444b4cf2184894289f91222a8ea22899ba2cac912857e891c5406f62d64c93d913214888d86191d6421642c9276a1a7e41c656ad7)
(br 136
(k 5 7 0x10914ac7242294d79692312d62cde12425fab114a31612b3)
(br 150
(k 6 7 0x638f95ac744dd664756222b3748d8b091124c55218e8510ab57c8c531e12a522a2698a28c3c90ac75892307b3cd656ad7)
(k 7 11 0x4566e9b3fc31e47091378a842916c99083ec85625ab5c18b0939835d6a59b945998f093f6324dd0718a212736386498479348f920ec942ab44054a19331465aeb58a8b52cc848919f5ae2b5feb10589ec893e95ac990884922b3121649f2b5097848c93c9094856226f0948566484f95a9a63b3b)))))
(br 87
(k 6 9 0x246809ca1b491c85aeb107ea663a3f55a5151d48850e4295264916baf44a62a848e548562123215ebfc4550962890c05621f23f4b6950f938ab497a0d7a87)
(br 89
(k 7 10 0x404eecd2f4474e525b013b9eea504d488a3bdc729dc72b1d4a13739ac44652e5eb3445884a34c563a94df231114866e2433717a918e93727ea3a6eb18489b9dc4de1254b1c9d8c6972f59a062c765a889fc9fa5a12d4458b37849dc4262218b099d8c596b1d4af326e2330920e6ac541dc9758c867626f09486223cc8f1dd7aff)
(br 99
(br 88
(k 7 12 0x52ab6334d7388d74a9ec35cf69711d96a1266a2c1ccd796873849470df3b518a3cb5170b14a469194852d444f60e7094b51b4cc318f747262968f73f479114fc6b92d6687384d1d2e27e4466f091119bb3516f326646435cc990d3e768f9214cc4ac241f2f3394d7a7cb64687)
(k 6 8 0x4859aa113188aa41b485b5c9b1f2875689b5ab248f8f9234a931646277154246ba032d85872a133b11b3dc44a790b268a962cb5e6a5))
(k 7 11 0x206267117fac43fc87648325019da1c88bfd6222a90b24668da25e42b11473fcf626a7b3fd620631de5a81ca54a64ad5ae9b0a57b8809cab12f42a54a4db24ee25a4667eb16b811966ac4df0785856b246692172909649034852f6ba02b125a8a88366af50e4fc528cd588cd5e9dc5283dcdd3f58a5c242cd5898a871219fb5de6a3))))))
(br 88
(br 81
(br 106
(k 7 13 0x47424f3d3c927476a24c5ee5b4bd226465ae709ee7eb510b51c8b3789b5b9133853e44de627b1347592fd0f37a9c28e8b727cad3ce260f723112b76bcb410ead404c989881b263a3bc872229f25a1f51d3caddaf151290c943cc6268e9232ddae0d298c8dc2e505b4db314a46bcb67e1a4d713e798b76b9f4739e69b9b8a591f42e7f3106d5695b6bcb46b8d794d742dd0b1931f36d362709)
(br 99
(br 133
(k 6 9 0x13e569ca454fb130e2394ad438ad3ec2442521ad89f348e529b098f8aaab7097394d44d31297611ca7c95227cad84d6e5aa52824050e9d93158491d6e5a08ead395cecd)
(k 7 13 0x3cc9da7c5299a7aadc96a128a94a66b9c9a8b7968454fa668da80b9e4e444e79f84265253d558a9c51316e4fd6e766b06f3cc9f3e8e51cf1520709529ae17c9398c6f1cc318df236688499b2735d1c3ca2a2943d4f27d23452c755216e4fc4c7996e7c8f327cb4d3d52a51e6f5968a5729011cead111549f2f33959b330e51cb23438fd3352d14a66c04c919ae55b909232cd16ee5405cf1f))
(br 148
(k 7 13 0x1eaf314aad0c92b54a2964e294b78e8c92944494ab76b8a53d50b2119210e5bb15ae1bc8992d4ecda8739d5b15032a96020ae994fa46c44b725a4eebaa579992a90a50a53dcfe022953d475924852d34c1edeb3f7993f4bc7ba1c315119fbccb76bad48e8850ff11369111dc872dd8a2225b8dac516e8d6b836a959221431873378ef1c50e6d56c2425a46a7a56ced4a9888d2b61242cf32de3ae5)
(br 155
(br 71
(k 5 8 0x11d266f3222334e94246f18e2ae71fa93a2a83a664ce3a9f)
(br 64
(k 6 8 0x2a2cd3244c51d668f34765a474af5462af922a7e9cae9066adce73f8969b45ec768e2b4c98f8c927def09)
(k 7 12 0x35c3a509569bc88852c5509486762147d91a7c9f9112953ef31079a8b3378f9424e9528cd88b9c72866b94a3b5c54612404d796901394c935e432f3d890a131132496a12a525a296428498c669ca4465a44454a94c990a127b7988898c6f73862bd4d710a44abc44a948a95251cf7849f53e5443ec543c95f21202295e66b8a54fcb457b944b5f22067b44b356e65)))
(k 5 10 0x12342cf313f1ae79c9d23b49921ae8ec55f2711278ebbc8f8b5454cd9392d4563b01)))))
(br 89
(br 63
(k 7 11 0x80bdc49c7292956a0315486764449bc1cc73dbfc23ac74691d1aae105b9b93b7fb352e2b4e5508908538484996ab454c042498ee552adc8487cb350940947486222433749ca7a4ec75289bc249bc85fe11a509f47f8899bb344b509a786344a956ef30d520e859681a62a90a128510b2d56883a14fa10939cdc84b55fa9f)
(br 123
(k 5 7 0x8aa125bab44c54a25ca97099ae50e29ba7c7099b01)
(k 7 12 0x3f5026acbc84a42ff090c05fe2153f2713e79a5c728999699a4552d252e5369fa2023d916ff90adc548dae716e2ddca16e852a43b9b5e639e02c70cd5b8669c2972f8e78091b1fe79a2c6691e3fcb7458e75b24f0163d1c6686aadcf3548b74d9153848aa36cd4b89bbcd011e65b9ec9b16e3d4cd79a5c73908839094bc8c3b91e4bbccb77e81b4792a51a4c8a53d8cd4badc4692e29509478e539b9d8f1f)))
(br 105
(br 127
(k 6 11 0x35c77077214fa56a7c99a42971163badca3a023b9016b9094b9154843bccd6e16a90a667d4f8799216ba029766c4499a42484b54cd3ebd2964067e0ef3d20283d5666af)
(k 7 12 0x11512e6b90f2f15f0b22a4ce3a9f1031af2d528870d75ea655e404e50da90b5c4863a568adc85ae0fe8172cbc8493f52bcd2e21cf34d8d72bc2d8a93291256a956f2923a72896a42972bdae13f6ba5de625c7712f888fe222b5a3b5d3e1fc9f12a4f8e153d2e6312a5792e6b1114b53e819ed6f1b))
(br 77
(br 106
(k 6 9 0x3fc54206b7448b78abf43954773931207155b9b48487e8da873cd7e0c73315a72a3b035ba5ca908739cf3a388aced1140d2d6b8751b4b4aa27d2248a9e56eb5)
(k 7 13 0x3250135c9f0e55fb9c22c80a5c224f996ad4c651e06b727e4f91d4b45bb35121ed6af30d73cce73883dad4e580851daef328ee78d8f339e6e73099c747d2b46295a6d8a87f1e64695a6d848ad1fc739295b9b533729692361fe6f092d23f8af99be59a25c84cddfa810fa5699a236f339cfe2a4cd999fa1038a8f39f9c4738fa4567b013bd375aa3c454da908b5a38fe25c15e88d756a72ade66ff))
(br 69
(br 99
(k 7 10 0x3fc9da5b230e6444a125a88a944b4decd919113d53b26e236db2d79d1c3fc8ecee264fd3119b4127e98bfde66b26e808a53e4a3cc5e627673c56267f2624c498cb64649cada632d14a98b9c296b62952b3b398a6a83274fe270b)
(k 7 10 0xa191589bfc4fc8c72848e6efd64a02f7226404e70b06f918e57392324673c84fd398974083e9fc25616fd479151930921270b940e596c8dc243bf5aabf2028994a2466b5784487d529b47f0fafd408454da6b226799fc79c85fe25c7ea246d1fa551fa36a1c36a2a7e9f5aab7))
(k 6 10 0xff09484b504c94a5496b29192d54392f267671527ecfcef4bafc94885aa3098e9098c87f8a952a7e422d5213f509202cd8891d2531b07faa667217a898d1c31551aea7f4f11e295114fcde5ac7))))))
(br 98
(br 91
(br 89
(k 7 11 0xcd1ab094b91542486b3546454c104f1bd1b0911946b358f471323044dc96d04f2c74d8990f28d225463350918e7ec7426cf266ab4669c3014bc7c808cd86bdc6690d4dcd523a9727d1218ecd4687f98f09529fc24ee723684bd49da5e20c5f948279ec5f9bc0e8e48497c0c94a12f53f8819eb1b7b897a824be431b23a84a4329252a0a9e91b1e3e91)
(br 81
(k 7 13 0x15e649af2111a8e9128aa44505fa264892965a22c9f1aeef40e2a49d01474af35c57922c990cdc2a2992259a28723083a7a86adb2497b5d014de42294990a3c8c24d6dae79a247996c344d8f35084dc7479906cd4c83ccb509212cd46884a352222d2d103a3c254ac711d35c917e82168fa527d246bb238488ea12891098f9095e90981a462ad5)
(br 65
(br 99
(k 6 8 0x93d0419b1140e47470cd3d488a0709a38c113284c54ff3725a3fd1d5a92d8a8e74884b9e44ba659a2458333)
(br 106
(k 5 6 0x4da248a9fa40e12970c94a62a84a446b88eccd3642522c1)
(br 127
(k 4 5 0xb513f15425211ce15f213b93f33)
(k 7 11 0x1034b54ac112381a442446bbf68e33481a4496a2281abc66b0666112305d2a53fcdc7ea5a3a62a25a57a548aa23031d288b066614a4da2caf24481ad439d03aea5a39c5acb5038eb0652811c2324d71ae70936799090b14d81cccf74888925c4862296a067a9ec81a456a25ca5242a0a24a090348a659a14a40abc3366690c4490bd43f8997a89966cb47b91da3c0d830d))))
(br 77
(k 7 9 0x10d354ff2369b98c868c16a9fe47d8e4b51f0895a9831131ccc5292d23f1b1fe1dd033360bcc476664345a9224758329a391f2668fb1c7ba668fb552a25b11183290d794a13151c3331c24bcd584c7e6f031fe25297ad6364b53b63a163551b40c18e6e9db1e3e40c19c7b19263819344555a64a841ee1a7f8b39ec6b40abe6713)
(k 6 12 0x4b527869aa22abd26ef531852d6c954dc5459a93a5b0d0c796bbc4a50da18c79da6f219187a9ce7f21a63c2c369fa639ae26109529fcf781889122c125a28ec784a95e68b)))))
(br 79
(br 96
(k 5 9 0x34c939099b87f244b56b94144420e66f54ec6b8e652cb58ef3099cdd0622c8363966e7166d5)
(br 84
(k 6 10 0x20c8895d486767aa8c4d88925da71b0c9579ea4851152c3409256ccd0651d5b69bfc3d522d50fa3587d519363d49748d06c7)
(k 7 12 0xa139c748a1116a5102ad64abcbd12e22d7a1ff21578a3cb51525a653554663851a245292e51af4ab090d72cc22daebd1122848122592af9b98e044a2daebd6abf42943db24d38d90234dfe3261a4ddfa121424931b2b30d3fc3591284b557a51c849ea7f1cef759a444b4f6434c728eff8c828eb370c6cc713d8dbfdd2102510e6489027b090bfcfb1110222ad37fced92b5)))
(br 115
(k 7 14 0x19a5acfcb1a068991354a2c5496a8a890aa54a9b0474ff33533334fcad4184899aad4593f0ad4cc5536079cb5214ca2c54a6d4ac708325441a457a42c9093f8593599a0d4aaf18e5a91949d1548927808c131c914188d264355525aa6c7a9c28aa42971198aa42918f826a9193c344889170cddeeb3)
(br 121
(br 89
(k 6 11 0x11f18ec118f2d3f48f87f31e5a4459a23625a654466e7f98e7f84a943fa5a26e3e30446c24a97ab543f50951922bd)
(k 7 11 0x66885b065a42e12a50b5509523352d4254abf09faa296aa5821525acfd926a899b04cd1ae69cb4858ff0952a6c19b119fa5a848cd3f452cb43fc24ca25aa907b84b240ef2d5483fcec378fe4984a96521ae52cb61a232fd07acfcde91cb4a383d90e37cb67f096a8489527b147968cd9fa64668a99690b84a958ea3))
(br 127
(k 6 9 0x4cc7a84ee1290ab57ad3034e22b5648a96a9092a43f8a7aaac799b054a9b0438f69164826e831dd4a649ee66af04bc4425e36f5122bda382a63644612a515284b54feb3)
(br 67
(k 7 10 0x22a96afc41992af0e6244a92d457947099782b55e32484ab5466d15e212a339a457b2914648899a1680abdc22d4202a3384d797c85930d31c1aefd2457e22ac7569521117bcfc8aa5b0b0ad444c99fced46d5)
(br 133
(k 6 9 0x6ba8516bf0f7869aa354eea30915e86bca490c3592af146c715e1faa11ae9b12283a1aa31211af09456522872186abd921ae48afc54a6c3f5098f8ad96a8daa6f)
(br 61
(k 7 12 0xbf0918f9eeb32bc57b5c4254625c4babd0626416657cde13613f5226baf4424832129135d4631c84906a32a566d510d354ee1096aa8d7e35c4266ef757b248e8b5808b56b884d1c5796652c74242a54b87ba455ed75e8b52fc849ae1af2186a8c99a6e252916b845994817babd932f)
(k 6 9 0xb311aa30f52be4296c3420d5e07956a5d6612256a3b09123291230d51af41ee9131d163f4a90e67a9c29759854a1283212ad25284a4546d5)))))))))
(br 68
(br 91
(br 106
(k 7 13 0x5ea4440d22a911612a80bdcc640418d6a609231f42e262225094c2d4c18884056b4525a95202c14298e6626e4767b4722a48bdc8e91d1b68f1f81a6c509374d854c763e80acc5aa024f83ca6d92455ae1b5453f5150638fc243dbdd22a32221461cf6340d3648cdc51923231224452d305034dcce2a2f4e723a6bcb45e9cf0985873a070925e91b8491bd5ee83)
(br 127
(k 6 8 0xa10af3d831a153f3b2664cc6b4faf49ba7699c445990699b9c06b429cf278a869cee4208daec4442b9e6701)
(br 134
(k 7 11 0x44c5a92254a0cd31cea3227331061a645af6b72128e7989b20c4bd3ed31a689a2daf2d24e9985325e93acc5fad849d454b54a6694340deb4732506f70b5a28a5548cd384b4a950a4cc99cbc99a4f0b57870cb434d6b1b169a29c333888529c32d48448c9dcf01)
(br 64
(k 7 12 0x12d04bb35661b4fd4d9514b4af425471f146578fa5287b0a357be59a1931f25a57983334d88fa8c4754a7f84c54319164d8a53f96a18c9b99c6c0831071d51a94bd848af26d8220c44d013e95d88a8d6b2922227c84d9e7649c77c8d3b13733579330bdaa87b98d1e062068327cc97b8cd1b4c915e1df2d544af42546305671d23af38f80c2a334d5eb53360345)
(k 7 11 0x8f9ee7b819333dc79c7c5a99b0131a6c89a06809017ba2c4bcf927cc627cf6d311f9ba2680acc6b92228c73a44af4a8915290339cf966896a22830fe8b1ce57a22a380866922b328aa885f9695ea38f84f98c96a667b2067b8633ce028b0f647e6e89ace362a51d0a99688b0ba3d8c6a38ea94294f5549828d23a6b90a60af65265)))))
(br 89
(br 123
(k 5 8 0x72a5ee1236888714dd7a9f09124e9f24e70b966e4b53d1230d388e149d0621aa538602e7)
(k 7 11 0x51c6681bd07474757a49c7f6abfc4b53b9383e97a85244a3a384ee4ea5354fe9f15b93b9c3865e7f89da7e4e4745a54a70cb47f9c311a38d51e67fa949f3f8709ff2f2aa28ec212eb72773c0454872d15c211ae50cd4baf4d57e848b8470cbd471c2979dd073d87ea5c7a8fd4db5493a944d8a39389b7ea65e63542d4bd3563a4cd444694a4c8a36ac9c48b85cf1f))
(br 87
(k 7 12 0x34d7aff1fe9f39c4f9cf01143389fa698ff39c3d9069f4289f4d8649c29da1c9f0773d93eff39e03330f63250f1f0c919283438e113d709dec93d841b24bd4f89f242e5405cef726639cf7968d339c874786ba946b87bb94dec9106bd948a310a4fcde830c92964e73c0473c4e1b0b)
(br 95
(k 7 9 0x13f859dea514aa9088a1d522168752b4c3d9ce859de42e2654a2c6b93347cd543a162673f11e2d5ab0b14a6ac7de64b51d1aa9523b010638fa2b1373a6c35ce11ca7ea1ac91ee6bb54f61024ca5c96b5de60e54251b2913f80c34425e6456023848d27e7b7293f48b55cea3)
(k 7 10 0x32464a1c3190b6487fa34859ec85a2a876ab5d364448110e34de6404e573a9435cf60db3d3f50d43b24798c61ca7735cf611f649ec64c550ed551ad444c833dc4861b0b26635e3620c9dccdfe2430d859330e30d7bb4d3ebd)))))
(br 63
(br 128
(br 89
(k 6 12 0x3fc242669226911e63aa493a5af97992144488aa5fea51277fb54938e13fcd53c9270818ecedf29f0cd5687ca52ad2533b4888aa5af95284931d52b7)
(br 91
(k 7 10 0x64a54384cd518996992144470cb5069725a4c8f34348fa5a88994c754a942442a4caa545899698a544452cb506c1042bfc41b1d3264c54378a5335e6428a56388e99aa38f9333842050d31d4a48c9dcef9)
(k 7 10 0xa522a13e52cb4529277ca2ae763ab411e63aa451b254a39c7f8ff1a73b4fb262a4b4e711573a8c4fb4df2b50d54c86abe56a3855231c478e663a6c1af2d798e573a8d4abf04cd8e9b6a93226c88b5c54bfd3e3e49b2fc8f9ce1e6f996b1d4ac1)))
(br 138
(br 91
(k 7 12 0x11340c529aed32cc4de222b4993250a49d434ed3784bfc4b54a12252cdc4894ae7284de3263e122c94299440d5a264ad25a8fa55a63344aa954613ea5245668109f0793ea8d6a568d72cc4a5ae8350881a0d22d505ae6ea7c4c4899b33418a12069da4566c7)
(k 7 10 0xc71ae9698f0b2764d98e42566ff16a51cad17ea128e162d456942b37fb5421c698d388bfd3635463c2c63bfd5a0fd50c2d7ec91f21439da959211b31e5af91f2ad6086988325622c925a9dbe56a25a4de76f91f284b55669f13e28e8ead44dca3c0d3641ab58e2849928e51a957ee7))
(k 7 11 0x9f35d073e484a941cf290f6d5518739f30d4fad44353ec114a54d024b473c4e1a39d1e3e44c5fa35e5aa128daabf1224851f4b54a15a912950224ee722651daf2d8691320ca36aadc969ce2941caa593a2e2647c96d1d333994779b1c4f88f1294d87b51b556a60830454a95cae75f893a369f5987aacd6ef7)))
(br 58
(br 133
(k 7 12 0x1de3bad439d829f1525291e699333bc8f9aa16ad5339ee3cdcf3f4d916bf0a5738e7089c25cead4588fa7f13277334db1c4193639d16090a2e62e786848aa49b26273a0daa276f363adc115304a59493f86c4d1625e9f88f3db2486adc5292960b9d0614b2913e52c348f6988727c5ab8460b9c7b9ae49d3f37b24e6af)
(br 123
(br 91
(k 7 13 0x222819ec3890680cbc419672710112b034d87b26d671b2626689120321978b39381ecbe93ace363d4a5166919499459906212f5284ef40cc939459c065e2cc830af41c8d3b4f86322cb320dce81098ccc84a2b034d92f1c27ac8d06d5)
(k 7 9 0xe5598af202b3979aa26e1965eaf649ec34d6a48c5286d295063db255e87111419a660840921a9abcf516b1159a7c8a94a60881a6d7e1c2e52b418e4e9f23294839c266a3850988a3493a4224e90c35522b53d84a9566e7))
(br 143
(k 6 10 0xa510e19b3f799154fdce5798e4cd21295155ba6c1ed6ed30a5355e6294e11228ac75ce1324bb1d210ba70a456eb3)
(br 115
(k 5 9 0x26c5b98e83226978e1294910fa7094a435235b93acc578c15b96a6b14a1c252adc4fabd0733)
(k 7 11 0x9f14abf0d527e4eb322a2ccd390adc2ce4e2ccd28e8d32ccad166698ad1c5b9ac939361c29727da63047f9aa855bccc4f897454c15ba66af1525993e2cd6e384c110da28599a7459ead44bd6ecda38b74bcd68a8c10875f8cd63aa44b8d331d364fad44bd0e4ddfe4fabc528a55aa2a6089b294a966ade6711)))))
(br 53
(br 128
(br 91
(k 7 12 0x4b52131cf2950a24287d2155a4a91a3546aab48d3c952484e54ca5c7f9026a8d52044cd3b3ea54439365799aad8c93326cad23a956491b10aff4cc5425636638d7514e14288da54ad8a92d12f33669432b231ea3330cda3881a1cb425e81578af42d156af911a4c86a98e7f8d531e3a951aa8d18e4cdaa854d8955787fa359ac1)
(k 7 11 0x489aa9908d9edc263982a909f04bb94969e4c14fb9d8ead14639d1a0d731d36c9146d539cf631c384c99f9337ca2a9b34d0e1f32d1f2e71ae35cfa70a2b114fad4434ff548b57c9323fcad1c27c902b54f91510e1027b4fad592af))
(k 7 11 0x11b10eb511a3da16bf15e09da04f69151af407b48af5461dea35fb541c2354bf6b9ed4625e870a9819de7b57b243955e2f4ad39546e70ad5788db849d95ec91116bb556a1ea35612a35e9829f05493246b95de17c712542be4683192ef0e577ca50228cd319a7aa0e1a12a638d86d48c9b192a31c27aa0daab7))
(br 91
(k 6 10 0x40c81a2c81877a8c80a2c5691a83949940fa56bbd01458ef2129551881c651b252ef14a8ac05362b47a8a1c8d5e304ad73a074541a043be4625491818ef51898a46e13d506d5)
(br 79
(k 6 8 0xe13da0c6aa2aa334c39d0669b044f5ae23c47b4e7614669ced5a14c56a8c4555a3da0d5ec91ae0d7909ceb21a6d7648a30a39b9cc51b5612bd)
(k 7 10 0x8708f4388f3dad446a163dafc438d73d8404f6a35fb545f95e28f291ab0915e84ab546bd08710e85a2c52a064de46419ed5e15e529bc2468b5f90614a65204d53b9ec4348f5a97a6aa1d46c914a2953640483578a513b52c041ee02b52528490956af546e7))))))))))))
(br 133
(br 77
(br 115
(br 137
(k 6 8 0x1294c42b6524c5aa7895763c24a98a533e961aab50ad18aa5a0b1e3e13e45adc2de1a788729fc54b158ea5abcb426b61458a0ca42c4a572cb6af15)
(br 143
(k 7 11 0xcd163091c284cb44d64296870c6cf11c32d426b6a50a33ba2e4252da9cc458b3c1267b2126d5b880d645492229d9a9316229d015b9cc66bce422050d0a758b55463c4d521a24de2225ab590e28091d3954f293a56b3f16e5286d212a523b3149946c7)
(br 161
(k 7 12 0x11d86a03211522b4915b96a8482654f0d66ca420c955f9093c4d51230d5b8789ab2123a87d2c2de3b3f53cc4236cd4264a1e672ca470c8439439c854f1d06aad63b013a67e1093352db48f190afc4fd46878a73c642b70819d56e2451d49ad6628924a4785aba63647428e3ae978841afca32a45f98a4853254b34989258ead61aa512254854b8562cf)
(k 7 11 0x1251e26acc498c3480a7a9888e9e7679d896a428a92d98d4c98a2a8b1154c50949b1e8e18f1923a79922539070d08328e3280d6e7ebf1218089fc861a3543967e8aca63227ef31195ba0c78a54409e26aa1aa798903206cd4845891e949316ac264b4f))))
(br 95
(br 106
(br 72
(k 6 10 0x8923e50a064b10935e061ac75578d7235426f146428d73dd423dd5e7b10a44d422128981adc8fa5e9fa668d8c1639ae0b7095b829e430d16a36c95ee93)
(br 96
(k 5 7 0x4c4498a724e3f1d23b0107f1b5267bb5c1fd421ec932356af3)
(k 7 12 0x28c8d13f3d94e898a31428b98bf4285161324acb4a11f244c7d4645cf757bc48198e254539ee995187bac41ee428aa655e6d0a79887eadd1235cc98a863864bf6a71f0a8bf52198a763253b99d3c848fd3dc96bbe63470ea799218087eadd933f3da147ba5a46498ca67e4662a263471ef3b4cc78a535331c4c4ea406528ccfcf61fb3120235e63691ae8ed4424e3af1448e14c5f2b5)))
(br 99
(k 6 8 0x10322a4950d6b92d80a4c24d2a1750d52b244b6663d84050f3f28e193139fbf452880a94da4c5254056a48be526e1)
(br 120
(k 7 11 0x13f21e25a8f9ef3f79a945195e2bc52c35264fcaf24d4ec9142226754888f9426d28d4a24c51c7d2a0b73f12293226a15a84351796a66404c99fc4c1065d1449e9d5121b50d27efd4c9933127a96c250ab7)
(br 134
(k 6 8 0xc12d498bdc90a664cd1f2632f14a60d3e063351319af710a225221ac36ca444cda8960ade7ef327e8d8a5146cd2d65af9)
(k 7 14 0xf324a1273d495d3171e6d708fcfde6b7048942932964af70a58498214acd439036b896a2c122f9a18efa7a7f091334989da7ea19b6060d6f3428b6c15b86ba34778a592b35ee3dc1f3254062e930d7b4923030c12469e9fbce36454cd30498982e918235d9af9a9a0481860c5d2645e3e8c88d23ab5324518b549b8425af9a9849c6d2d8b85ab5cf781a964a51cd745e028f)))))
(br 135
(br 113
(k 6 9 0x53b3437ad662b10b1aa296ad42fab662c913e152cd5883ba8ca9628a712d40cded75a98ea508bcf61250e62cf)
(k 7 13 0x62a1c4065a92b5c6798a2127cc7ce940466a13255898281162102b14399e19260a054e16264c0dae23ef922c99bbc77a4a52e3f032763bd038fa9e735bca41af3b7483356e6bcb60233c6796e733ce3f1b16e476862ddde808b728662294c9182cf1deb78fbc40eaef988294eaef928a3b2470a1c4c4eab733e3ec7))
(br 65
(br 87
(k 7 11 0xd738c3e61ae114f4fd021d4f73a4f98684751260d0c536ae9fc4de22072f1254b5f3474fdc6b71e286913449293c62a7cb24629151b4ea4fc60b144653d8a9d56e1aef921a6bb0453d8a86cfd262674f1df471de89cfcf6d5286718e144e2e2b4c5538e30ee4667f4f27f135b9eecf)
(br 91
(br 129
(k 6 8 0x4c5df4b1825192239d0c779258493d50daed513f1299fb963a2ce53bde626bc344749ec242d6d2b1cc68e4c67ee3)
(br 150
(k 6 11 0xef0a5cc5de15742a24c589bc43f62614313266a5cc5ded51573ce270d1636b8854c68ee327e629576b9de7196c3be62f7)
(k 7 11 0x13f3a9130d1c64a5e286c4c97a4a50d3f94c24434e390a4ad703c9ee84a269a16b1d123093367e8a88ea26f127ed52266686d4fe3b0d6085a9dc89a62869c69f12f4c6c699bbc9491362a622149123ac186cfeca931fa4bde2609339f9293f471c85ae38cabca61221b3316a60cfc354f1a5dce62a1)))
(k 7 11 0xcf07943838e5b172459e0f70353864bc464b8c3790e53b5552c507cc34f14f89340c07f7ccb50386b5d4a05d27e6d49a9daa10f2d10e3c4d57ba859ec106f648539aea51aec9868a52aec97888e853c0e624b5036bb25c62243050d4c526a70da609294c5123db5daab5)))
(br 55
(br 165
(k 7 11 0x1af2d036b5e4aa11178f83e55e60c3460b55ae9312a2b4c94764a8f895047ad5d2355ee7cc95ae23c609c2d577c0c70a1a45d1e4247cc943b8f18bc063e2c5dea315e94a1a262fd6a8b53244c5928eadde313)
(br 185
(k 7 11 0x11711b48c7ca1d5c38e2a628811cce35891b3e424d0186a94d56084aa031b10164c344767a98b54474e21d2b123e9eb252a80b8d6ad71038f8989ae89cb498c0e1a11d9ea5a989cd1327a84a3b036a92d23b1b263031424c6069171adc89874a02d78d91f0f980b5d138692f1016b95789cf46099f436a86bcbc7cd1dc6af)
(br 107
(k 6 10 0x7384a0725115306ae454f79d9038fca47492d28503a38c18fc6ca9a0251de651d2581c3440d539e89e8f992cb4a9cc68e244af112b516ac1a1b543e53b8f839ac48b2bc57a4498ad68ee3)
(k 7 11 0x3c41edaa648e352ad422f316481b65b316a8f138d4ac50da39877a273f4c5aa24a809cc3bad5c67bac444c3b9ef43968899e651aa43990ec18fb3c2d5c622c71a86a3125406865b968e943495494729094c5224c56ae33be06262ef44d42b70e94a8c133e4a4b46099ef18083e4951e290c04e71740e3e24a893e427a8cc24a1c767eb77191521a789c61e32d6acfe26af))))
(br 165
(br 120
(k 7 11 0xb723a98ccc55d17a18b7a79de14f313e4a518ec911d8b98ecf2628499272a3ab78fa8c13f53a2e3056f1d4c6860c18ea62a78fa4c60a02568a9a7eb53d88923e4c67eb549846cb4ad0994a860a4d1a5ac756e4752d15e5396e8925aa527e224b58fcc59313)
(br 99
(k 6 10 0x18281b5c989f223a64bf4e5518e5048993251c3015abe5271f16e6496a2032d2d5c2ef0a5304cf728cf16a4fcc5fb13)
(br 106
(k 7 10 0x1fa67b1424d5ec11137e9ee778d77cadc1fa7cb5c92a27095ba34304f9928b777a26a12027294e40dae44d591af473d9194a4893e56e44caf0c1224b6a749ad4538ef44d6e988a72d4b744849abdf2c9)
(k 7 12 0x11f5bc0c7b96e93113678ad35c77b947b8f749a456e424d75085bb95924c5250c192bbc28d6267892abca764c7c748c1729fa17c7e9dc72a9d9313a9835d8369092add262de06918da045192540467a4afd62846b5ccf6087719f1735d923bc6bc6c6bca56a8f16a7087cad4e56481e45b8ea9c98bdce91121225ab3526f944d6f0d))))
(br 45
(br 185
(br 171
(k 6 9 0x2824be9a9332431d0e4b4f14f838e9b095ba9421c9ea5e936a88ed0484cb52f23a7891d6acf56ec11ae4d52f4991944d3f150e39ea6acf)
(k 7 13 0x639ab1719f1f10e4f53b4c5c64bdaa4ed8f0912f6392f6a8c971c5425ef38688aced316a88aa62932ddc7211c63be2a9da8697cb43956e4f82c5032f4ede64c5174ed2f53d26f706aad48118ea54385a864cc61a3e5ab435bc0c1f2b7a18b735ce127b0918e5bcee3e554d79784fa4cf713ed72ba7c8cf3e5224eed290ade9f1b))
(br 100
(k 6 9 0x8b8e3112d55391545dae23ab563a4ca1874a9515a9a7c50ce38a94353df2b71e655c8ecfdc61c663cfd53898a72de9ecf)
(br 90
(k 7 11 0x54d8e0db596aa1c399e69f23619dc6226a1a3e9893f8ea9daa4c49fb84f963a4c7198e24c63a1cda3ce3aa527e14a46531b3b8e7646c4553f9db8e9e4fc7cc6c4760696c3498a2a3a54a7cb8c6b8c18ea627cb5686b7)
(k 7 12 0x937093e67889b3d5ac7049cfdaa4f5314b43acd48167b143cd3e44d9e2bdaac10e3355261ee6d202f9226cf40ac4a7919475319f8d731cd51198aa62e39d8d51ee86c0c60d5c4c6d2849f32da1adc67896b3ca56283354ae358889b3c63a958253c3be133f0936092933439c251d8191d4265b430e33a54a35ce960ced6e8d0b710d2be869f1fa7cab462bcc9d8d5a1b5e4a3cd53778fd25ae53ce26a1))))
(k 7 11 0xe32af130f338e4238cf31c747969ee2154d22679b0515aba2c3c5e60c72d5f22de1325405c7630a7a392d679250e331e4b092763de632115780cb56e730c73d871cbd174f8c12bcc767880b8c429434347c1f2910eeb5928e390d3d2f5bc6c21a6aad50e234b12d4f60b5989ed9209192c251d1ec97a8e3950d35686c125e96836d0e4af925ea398e71cc56f03))))))))
(br 81
(br 113
(br 135
(k 6 9 0x22e63a9458a2a4a50152b345892d5299f0912d2b677ac4a7a8ebd43843d1d43074a1d7b5b8b8929df470c596d6d8e2f54f31)
(br 105
(k 7 10 0x10e27ce55794a2ae9f8491f27e96c059ab107f25b0752b242660e45d074c48ba95e24c5f2bd08e93f80c4c4ed2b093e9210932f63b3f23e9dc2522454f906d8ecfd5e12f8a92f51e5a9f0e520e5b1723a47dca41cfd4ab7)
(br 65
(k 6 8 0x4d49ea6296c5c818296af2d8989890252af59b2f0af909318185b90f319692d2073184d1c8b8c90a598add533f)
(br 55
(k 6 8 0x96cc52f2124253181866c1e5b4314a2959a1f32d84896bbe634716e44c5f9888bcb48fc254a22f2d2bc9292b097c82b2a57ccb60f3b0be8995e2d44b54ac712d529224049157adcb73f)
(k 7 9 0x96a959277212668849cb3b52b1c679314fc4c59b2f4990964a9ca789d964f39f91d3949dcb54a4755e4c47c94b430ef29ce657cfc4ad3e12b71ca47d254c5fa4c6422627cab4e54065a3146794aad3949dbce1287)))))
(br 137
(br 99
(k 7 13 0x33c5283f58aad3950f3f2a6ab93141e7647535212accb496d847ecc67e6f0f36682959a5e4f21ad52f396883d047093f317e91f41c62a95e233c94ac5cb4b0cf27d1d325fa788b172c8c13246cb53b3793f404a8a7ef314ac949afc1ae2a06f1dea284afcb15299ee7)
(br 120
(k 7 10 0x15ad51cab52dc56af4748953c907649013949ea5ac9348e5324ad84850ce9abc563aaf1096a88495ed56293124e53cf592324935e8849a66d17e808772fd267b12a649096aa256e910af2d4bf6a84c926bf7392320e935e9f45f894c74f35e85f16a771e664a1abf4992d1ca578eeb51e6475cebf1e60ef5747e3ab7448aeca445e773150413f5938a9a27c8756cb58aa5)
(k 7 12 0x9687784bcc5e95a66b9c64b94395625e92d5bbbc8aa12749e61e6cd1e72d0a579c24ee2b4e93cd1622c529ddca4545e96f2d1e709395de0e573ca5093a457b2417b1d3262a326121cf294d5cb790cf418b13b97e5ba9a042b5013a64e19ead19e264a952c041075b9f93f0eea5abbce5a324a88e724ad5cb0d22a16f154b63a2d456cb509455ce2632d18a9fc25e64c5fa284c925a80a3294ad5cad5)))
(br 119
(br 132
(k 6 9 0xa5a1e41af4588a5b094752c87d4d7a8f0af23e875889321d7a52d43286735bca44a48fcf53128ea591da1cb56e0ad96a534312947df33d13e3a48587cc57af10f33965e2630f2fe8e47d1d3167ec7)
(br 112
(k 6 11 0x96a4a98ad48aa5abf25a4c4ac95224df32d5aa3c3c9318aa5a45492880da559a1a626d12d43926f95a8af1ef2d5fb5449aae4c606728a93165ac7)
(k 7 11 0x79907032f4628c57885e98af14fa1e79cb4454c72fdaa27f1f27e72c0d6e5e85ea3c8391f2f49fa87035bca45bbc49f8a6c75285bcfc8c9e3230916aafc4f894b14895ba0d5f1d162262b17c86f12639a9d071035897a870993e8bf449063593f0f39fcc4579534f32872d3d434fce6b7948c518aa509962adc58c8e91ac58ecd)))
(br 131
(br 102
(k 6 9 0x2990663bf4418ad12d3794b01948a52f49f868404deb163be498853841a9513211132d868a72445ea0c23ab652e7)
(br 112
(k 6 10 0x98ab4bf24a23a56a9c8398ad42fdfa13193ad4e513b8ea6292bf48e8e798c56a68f1cb0d064cedfa4edcac7)
(k 7 13 0x15acf1fac91fa2fc9378af4649ce5ec742459233c5a9e29f3586793ec92f5064552d0e7948c9129b6a0269255e26b9d9294347e8bd73a3e3aaf23a94a1a63927475290af41a3b0d5a92943420e1ae70949fc891861a2c58ef996841b9e424a457ba447b9e2a475ca1924fcb49694c67a0c8aa529692da1896b9c96afeb63248b394a73b17a6495a324ad17a534a8bd41cc5e2a5)))
(br 143
(br 53
(k 6 9 0x1cec717e33d7b1d0e24a8bd14e5bb94ad398c91cec72f523091aa5e92364829d93097c84a92242502a7679010e578a556eaf06f3b94e3e53f5b9314fdce16e73cfd2316ef9868b739d8ecd)
(br 173
(k 7 11 0x15d484fd0d57e9543b9e43c4eed312d7898e31cc526233d8ef1478a9545211f23ce632d25af10f173b94eea522e39d8e15ac91ca64ac4739e2bd1aa648c978b14ee0ee639ce913257e0ad5e98a871ce648c567a454f090ee39c739caa705896f017c82dadde6739de52404e534ce729e1a2fc3bb9d8ecd)
(br 41
(k 7 11 0xc913f5b93f499b4893e44983f67e93369131d15a628749ce7c9dc43922c792848adc934a89319e5b9cc628bd78a1d4f091fa225ce29c58c05f2cd1092a284ba4f99288f31d2a25b1d25af939602192569ca9525a72c05e2a5)
(k 7 12 0x21e2463a245925b15398aa434a068f0f63ccc9294b71aa8924cee1f273a4d1e9511d63c046a8f6678cd21f097c9531e32110e4899b51988d339c8499ae59fa9c73848b54f14a866b9d233e4a5246529f32515e1f2d53c61252a543367e3c54a7cc04ee0fd3c62e73c743e4e7928a51f29339d2b094784499e57c741ce89729f2cd16e16f3f44a4621c4b7cc254f43))))
(br 95
(br 161
(k 6 11 0x27657c5c578a548992f713f538e9434f18b91729c294d592bdd2206d849c257a9c86c5cf764a4c3c509488e9434f15299ab71094891d24233652919f833526914751222492a4486c754ae7)
(k 7 12 0x1dc1ee1aa713f3dc0421a78add7a81898a9c86a25ce831c26a9923249fbcd263de7629cf75e8f78196e266a720c79a0286cfd15739ac739e24ece708384af66223cc71d279863c9d211aa63c25226d0e747a0c529aa3cd8ec59286ac24cd8c83165aa525ae110263b36035b))
(br 83
(br 161
(k 6 9 0x1e233dcab71923556e24c6aadce61626ab142c2ad36af50f0916a24b5347a1a1f2b56ab84405f24fdce394e786b342c4c944a2a9186d738d520458c759eaf)
(k 7 12 0x34ce721ee940423b3f73c3481a3c8491d86a0298bc41edced510992a02244455ce67abc73b365242531405e2262e748daa3243d99eaf38473b361a6b16e91812e1266af45ea1c4667eb736873add1220466c34f127ed53d85797a8b1022bce186c0d9e8316e354c7928c91aa42ade1a17b310e7948b12f4e7a98bd315aa63c946ac66122a68f31c8cb5472c35c231c73c359b5b))
(k 6 9 0x1cf1d1ee73a0c7b9cf191473865a849fa294e11ab097b8529c2b5425cf2523a4b5c223a92912a533dcf01))))))))
(br 73
(br 95
(br 87
(br 72
(k 7 11 0x1f274c545e8e7294cb290fa8f8a1c5d0729dd250dee465250e94963b4373c6c7391d5291347d7af10e73e6ba3697a3056a2f5a6092e7629c30d1822869e9bd1f4c9074559205f9da670745473cfe52454c14fe121ae93cf46bc2438c7df2d5)
(br 107
(k 5 7 0x3551721242494c552db49b486883d0dab2124a1f2952269ea65aafd)
(k 7 11 0x19a8cb9c7c860c84fd2d6b2d510d9096a7eb84479e2425aa3e4cd3861a2947eb8486b34a3917a1a7f09aaa0c54c8d91e869b62e1de74c553f0d5434db47538b53f60e4ccb573c742366d3550d908d5295e210ad5608a56686a9b4304d59f96c47a1a615ac045e91749d217883bcf144c5c77c1cf73850a45477c2477c84da10af1355fac9)))
(br 82
(br 99
(k 7 11 0x2344c93f949f284b3480878c4d014c93b4fe523cc918489125ad71af074042454784c95f25d27e2165a29c6bbe5824fe270d11b48992455f23265a0c592a4612e11e61019fbce5224b473cc96c05f2b5)
(br 120
(k 6 9 0x2ea1a21af34750136b045550679a02224f76491386a1444de6808898ead469a127b92724ef734e1a91)
(k 7 11 0xd71ae7bb3480a0e81a3e69a127ba4450e2e739278f8f739c5a687179291d23a918388fa0e4264a80a44cb1b09eba492a032d24b09428e73dd8223a79c948d85996836be583015aa3c124f91ee996693f1a7691ae4fde680cb4799af214293f39cf73e443a8e6b93f739ef21488e723a89bcc54d4793be4e95a92910193854cdb2d6bbe5830d)))
(br 88
(k 5 8 0x25a9fbcc7eb251d07d18e6d215e664c243547ea12c73696a80b8431cda1eed531d0ad7)
(br 80
(k 7 11 0xb51829fa120c1739ee6d2527f31d9af31c2c9044e62d57e8cd30431dfb073f929098d1e123865a8ab1cdad711a3dd9a464e9495078d889ad4cd3061a2b6b72f513425e23e42e9b4c16385d234893249fa0e0d28d175822f62b2920e78be5aa91)
(k 7 11 0x11d1f4d71066b86d79a362669fbcc8344e1acd0ca1dcda608f146c335139f9830d2fa44609e63ce1210680a14215aa63ad5c2214305124cc344cb1d9a1cecd0f966c6c1831d5a8f94251a810e75a88fbe59a3cd830d16af11923e5c2c726647cb63e51d8d85931d167b886be51313f73c75824746d1827cc7d1384b5522a7)))))
(br 105
(br 113
(k 7 9 0xa521229d4a6bb2472a42849fa0a798bf49fc059a14eaf5aac45299a2624c5f2fd6b90712f7cb5d5ebd13f2f931454369233f8e83e50b2d4842b48598a3efd13142c55ae53c254f6495f298d1c4acee12b7)
(br 107
(k 7 9 0x8fd0483a3f354c45698a45492c2492a62fd5e82da7d828f0da6299a489823e50357866cc446b04e913166be4e55bca415e5ec9df2728a52bcad968c52f45797aa50a5489ca4c4daad9088d1f2bd29cad12d107277ca95830d)
(br 131
(k 5 7 0x13f73c7439e62244e78ea9423c735ab84324bd1d8f13e67e54c7ecfe3a0d71b27e8f435c2af)
(br 143
(k 7 11 0x2b698a4498886a526dadb348f0449311e672ca4db5b3059a2dc0e52fc04955bcfd5e6b15e2dce7668cd0c54899a6d98857ad4809cacd4486688f1ce12789b5210b639876911293a4e6b5528e71e673a44cd23a0e63b79a9582a7)
(k 7 11 0x8ecc49293149460cccb5a9a3c3cce760a2a335f219b6539e6239c8e99b019fca4529f233632336023e4b9a06a574c6c579c229642295ca1b5310d2a53e59a33466a24f910aa55a827c917cb34a560c348da4e45527989094a51b928e546e321cecd3849a8f9b2c9e1b5b)))))
(br 115
(br 83
(k 7 11 0x10d47d099fa2a3c484b566291242789523c498a3b2115a8ec5522c51e235436a66f189879cf4ad84895242998d53167eaf20e479e2a51078d89f96daa918eb0435494a66f1898811ccd57084351f9fd64a920e1ad8257ca63ab522a9891f9f892ccd1f0c172d0ce649484c7e361129aa94a39ee90cc4448265cb293696a1cb4390cfe1acd)
(k 7 12 0x92a3ac12022f9e24b5274d4e91ac5f608949ab4f8ac4c9aa6650e5a70891484b58ec1c4fd9a0da56e82cd066d6d019fa62913b91508aab48a9959a48d9c48bc4454fa4c522d512298c3626b70b12d480aa4ee4766260880aa50928298a128f5291530499a964d541529de26c7))
(br 65
(br 87
(k 7 12 0x45d251df29226f1226244749b5af0d38c869c6435c22dca3b54f652d34a1886ba4aba4ef18990d1eed56bb0438e3227e2624294d0d474cddf15133779c64b496c5c4b61a6a9c72f0cd2461b276bbe4324f98690da18fd24e3f65af1898a3a9c5e9aa871aa94addde252b771cfca1a4e9f9292aa2f683271ae35e872db18d521ae1998d73a4a9a2e8f0c17cc34d51212455593bc69707)
(br 91
(k 7 11 0x952b49f9b4809e6b530460c241ee2644d6a7d131454c129e779c73f8e8ef27ee38488aa123c5099f9b47b3043da7e4fe12a989a447790344e1acd099869214b4e535416e5e98b8d0a1aa7b0d55096d220854fa070d35582d7)
(k 6 9 0x1e4869c6850bd478f92f61ac1091629090e2a51c6cd5e8d524471b34e10b29486d1a61a789c6a55a85a92936a9435d7a8117a1f26d52c3419c4fe265364e6d52bc48990e6bb5582a7)))
(br 55
(br 87
(k 6 9 0x10d354709933f21a789aaf9305131aa15a244fa3b64848bc4fd628b54a4395c30d192f1354d7070951acc583b8c628e118266be61a718f91fac5099424f94ab05aad7)
(k 7 12 0xfd31485334b10a586b0443492a1af96b8a5127a0a629db846694ae30e57094aef10735942324772854b135a898cfc9892d86a950727644e7eef5493b3943f4e59db844059a24b474fe122129f324e59db8c474c97e8a172c4c1cb134ed6a70bbc28f09778854550926280b35f24050772b5d62c7))
(br 45
(br 83
(br 185
(k 7 11 0x35e62f708ec25151ae98c85c6484749ee7cc96374f143928f19ad5c425aa3f58e8d87cc251d4c5e31f232809154851b71901394a535d8e44d314248aa1232642d76a93113d72c25e32f2366a9e2236e90fd4264a546629ebe49eb94988919ebc6b727)
(k 7 12 0x4fd531ac5bd0c4267e3262a50dee286cd7c9ca650cd294914fe868fc6c6b8e12953f89b1c22b3d0a19ea633f8991f22a7cd5c476ae8fcfe86d50871ae84ade9e22a4a613432124264a90ceeae122b79f9011135299ae597b8c324cd728e5948e51ae2d54a9f478d716a60ba48e9ae668912959270b961a1139fa626d16a8911d72b05aa1fb136391f044b25222154a304bd438a54fc4de34b))
(k 7 13 0x3f64b17080a3e2f1f1271e3172fc4c4548f1f2f18b9eeef38c8495e668142738499a57d0c2be3ad53c5de4553f27eaf1153e686254ef9d898bbe9e9fc25c6b70a97094a162f9304d61526d3062609f9cd6309162cd2764ecfe4391ea57188999b2f4ec3cce543cfddec710939473296a0a76e15883357a60c343e562c74f8b10911b5f2ad212628da35582a15b8899df153e4869aac11f28ab255ed7))
(br 25
(k 7 10 0xbf1308b21a78c5cd707125404f24959215370c948bc056a8f0c14792a3e592d719a578cd1f292a44ee3243061ae905f48bc626182e911a32be42bdf2d51f30d6badc4056a334e1589013c4e51dd4a3860e6b8548a93bcfc3f5c307304a589b1c5a8b5478a548464a44b5948d71825aba4708a564b961a2a4912d4729fa5a9ecc16a8e129483bf58e39509244324695aabc7b848b261a5aa95e2a7)
(k 7 12 0x16e294cd3847cc9452c058f1f10d3f42b4af244bef15b8b10eea9304a563c4c6087caf4c18687ca447cb544b5f30d5b95e2841b4cd7cac58ed71524883554f989b61232448c254a31c48c34868daa1608c11926b9b4409aa1826b86a45ee434b714ac931c1b542c1728c713f8fa62d57e8225224354a84a3a98c7c94a7e304a527c894364e3250d1fa898fc4de2a7))))))))
(br 105
(br 79
(br 113
(k 6 11 0x1251927c90952cf46bcd47c94a1aeb519a336425a9fab110ab73dcec42a125490958957424a535d9242442b5cb12d5f32d25e3a67e7c915294f939abc264899ae899893109164c4de24c47eb5df2bd)
(k 7 10 0xf11333c69e708f993c340e66914a6496d1e8dcec479e28691919a84c94409e286cc6b6e702d33d4c513277393f748bd27a98a66e70e957adc449dca778c4c122c530420d0ab5112bd47860c645a98257ba444983018d8305f3271f2af2427b9277caf47c8bd2bcc144cb61ad7))
(br 83
(br 91
(k 7 11 0xe94c48ca02899e27191335ca0a663967ecd868e30da8b262809c6739da141b4cd3b84c9dc3c50148cfce71f1314fd2222c7346c2267f0d66847662f14354ae721a458d7418a3b5ce64bd3f20c475319f9cdc703)
(k 7 10 0x1929116264b5c8fa942bc71c0d4a54c5fc35c20a53691a394a94059b29202e358a1c1b442b34e61753219b0720e4b4683358a5a983594d50e2b244a6294ad4c1408459d481424991164b0734c89ea3ac13c5d226a9eb0612510874784b4188f3c4c54588eb0447d3f86ad448a42c539d654ae7))
(br 87
(k 7 12 0x4650d11e3e57a5894b2517a3a493a2f0d52a0d0112a255325b91e398b73d858992891ec4aadcd71f1014c92a314893d8648f15ea443949134a029917a95358bd122c921a3aa95070710d41883103869027b488589cd014c8b12dd2a47b5c3b93f2961a1123d8c935a642da94224ee16f414f67e9178c4c20e6ba54875897a107031dc7283ac752a488e641cfd6ee3)
(br 91
(br 113
(k 7 10 0x8489ea7709474fa16a7b20dae9510e262fd6ba642126d5689da7a98c2552912ce122892567e2545f818bd1cb2d1af034389da14bd1ca6bcb4495319d8e5426af033f88ba7f2d1ae4c5e2bd1099ea4a51d3f98c0d06a5)
(k 6 10 0x66922770cd46c66c34f1548cd4c874a1a7f1d247de27b10386a0d4abf1d214ae78683a9129107f8ea95e31307b4a82f51620e07291d23e4fe2f52d40d130d5285eb04cd39480c6d32d7))
(k 5 9 0x70aa445ac435cf61e72d0fe78af50343889bc50d2626b88586a24c51e2bd24a86c0d06a5)))))
(br 113
(br 87
(br 65
(k 6 8 0x67d5c9e8bd33e6b4f052adc4494a3f5f29f6bcbc21daa41c893e57a3e49e9df235b9094b54b4714a23a90c1d3e6787544c8cc256f3f)
(k 7 12 0x264912423e56a48a7c3bd0e2649fa556e5b06ba3a955b90e3c5094843cbf4910f28c9f2b54fc8c1dccd4c8d71ca569af210b7729aefd2d52a50d4733d2222a7c912b70f9a3b5d074f9bc7295a528a55b99e55d4f16eef4fcb616f3f16eef1e284a42255257e9193e56a9f91835d3f4708980cfc2d68e4760e6ba54de7324242522245214f8cf2d92d33c55c92d1e128791818a74bf63a3f59b0735cde8b))
(br 91
(br 65
(k 7 11 0x1af2f4f48aa7a8995198a12a114fa0898c868e27b15b19131fad70996b94a2956a3f52331a8af410ad7978d72168e424a554cb44f4529525a92331a3c0c12a7d2a6121b45b2a458e62b552889a844663a89af498c0d233f)
(br 57
(k 7 9 0x1bc809ca4c9d25b13f8a8852265b3116a47c4fd4f03246bd48c744c4da4c853a849f5a92922b3d0bd266a33122a909cb2348b5c4954a50878a94a10fd50a9d0a0eea52063fab464a9c3694a4c51977a852309)
(k 7 10 0x12a4fc242a47295779a86128713ed722640e8e214919f8d71429122698a4a245d2a59d89fa9f09474d71ca8e8956b9223a54b3b2d854c24396128726229cda5ab5c8d952425134c5429113b8d848cf5318487c912852a65aa5b991321c4fa3a72a944263e5e90944d42910da2f6a127d225ab5e467b)))
(br 83
(k 7 10 0x2c4cf294849cc335628b0b5324e62c4a5324b73b0cf1ca8da956a29472a42d707336c24459facd58a842944094a7b588d72959227f0967c0c22c1b47f2630f45bc48dad54a20c4f90646d51354673dad48a93529ea3cc5fa8b6b83cc5494a630f4fc48d122d3314cbf59abd)
(br 79
(k 7 11 0x31cb122a8dad45a9ec639620f6d7236908f6775a9bc1e498a0273638cd19a7918a8b5890918f1343c8354883294cd192d75acb435d9235d6a35d620de91a1eb10a93e92ab53d87c992ad2aeb14582952d6bad5068508384a2625448d1713638459623a56a6f0f916a9539c8c836ba842d5068e8fd8988b44c96c8c90883a63477ea0daebd)
(k 7 11 0xd76499ead04ed4755e4a4a9ce1212da39ccb56bac44253b5491f4c5254056a4b53f27e4fe5b314ec55d3b51e4b0939a94226a1046be50e1aef937cb54a226a164884a624fe26a121248e6289cb5628b)))))
(br 121
(br 65
(br 95
(k 6 9 0x66b046ba1460a4448a9c236128990e2dd9a44de24fd13132cd86aa4869e24853312186cfdce21a62cfe5a1094c50e6bd0d3f29e09643ca67e97c3606a5)
(k 7 12 0x25b1312d5a97ad718251d7a1ce81b050e2240ba87205aac10ba46902cf488fd2d46ab044861a425216aaf5ae07b21e0729226f1121459ee7290360c354aa7142245ce8191d091a58a12b67f09052913434fe06cd779091df2d8992d2af036b91d18222d4a9fc4c4c60651e5ad786890cc44b6ae9385ecc52d9fc4de2b7))
(br 69
(br 137
(k 6 10 0x1826a8a539cd5849e22943554273b05223c5faa706d428a5969ce868a517a73a45e2b725e93896d2c55e5a84ced4a2835714b3b2762965a13f2750d2c93b9d8218b3b084a358b2d162a14c67ec7)
(k 7 9 0x21218aa139d2211ce752890a948491d0fa1a9c4a61287881a947cab56e212a114a98cb46094a8c8d73b63bbc379820eac99894a30452af53e2f4a5304609215e91d4e53c468a52b4de2dca44852da3c356ed7))
(k 7 11 0xa92c4969cea535c14f8dad48d8b59a9025296c25b0d4053d4656a6f6ba7c285223dce7276c7528912d5ae0cd4c93f51daaa10cd4caa4b111f4b6524fc9fcb61a2273f7890d4c4e724b3b63a950ebf18a5f96a608f135473848c73043569ab56b8c707f1b55919d42c10ce23e8f21eb252ce780ad46096a63afd4aa7)))
(k 7 12 0xcf294c992925a9872b3e3639c83868e10474849143ce6b712256a1e87a1a9c17a64952539aa91848e7578b720473c359abf0de12d86d1d5e51c50d7a8753886d1c948a7729d3435bb5c2fcaf32452d06394729af6924455e3a454896b9944250673a1ade522dc4a52222b4390abdaaef)))))))
(br 141
(br 89
(br 103
(br 87
(k 7 10 0x1b52118a5292154c74548a952c045297a50a7c20484a5a909e53626d0a2a526ad07b475014491d07d3c98a1e5c3010d27cab52620279203190939bbe53eb518a5e91d1a4ca2049ea3a691ee7b2b4898f99baf4f21c2a5508e10d3592068fca4978f64053f1923e406329285f26a8f96caca8aa8a3e639bbe56a91)
(br 72
(k 7 10 0x41c9a8f98acdc1d6122b6a32511aa88ad8ac648c91938cda0ff74a128d24e6978cf43c91a05b46c9de613d46c25e223484ab5f31f14f1fea78c8a78f9092125ac764a11ae589c0c3e66e92937496124648c9597ccdd25939191094696b257fa26bd)
(br 90
(k 6 9 0x7b24e63bcc16c7b3e8a10de29cb69334bfca8a4e448799ca691ca8d143496071d94889c0c88bfd52a50ff54880aa51e4f92540480b9480a4a16c799bbe449501548ad8cbfd26e1)
(br 84
(k 7 10 0x22680cfd4315b4521f3d0e223626445fe7d06a8d29356849c4c96a8b017291d0ff3f8b6ad3950146b848e8ff47474ac4de43c89bcc89b947fc051aa51261ab110ee63a4cf222f2d378e50f749ab5429b)
(k 7 11 0x1114dac43fd4ebd1fe425e63fc9b23283b85caa124229c49ce136c953784879a026925b1d7889b9bc8d2121b48d74a85caa50a10ad50c24da234469093a4fe2c516a1728ad1c2a10e55092d56a6cf2c714247d371e7131ce1210f53af4ad285fe31cb7252849d28d24e3a5621fcb7509010ff2cca5093a51a26e6924e9f7896d4a2343cab49ba4a7f863b94f389a853685)))))
(br 73
(br 128
(br 95
(k 6 11 0xb51a431cda16ed52650a5aa6c5aabc2056ae11c2cd16a3f929264da26c8d42a943148d7985f18a6696d6e11f35d1c165f2174cd24cedc291)
(br 75
(k 6 11 0xe106d244b5669ea4b5c3631e61f2917a8b52447c92458b8d9a2442b45a9f5f2491cad570cec5b85a9f454b34917993b70c4c4a6feff05696b19315aa334912b4b523a6a9b5c2af)
(br 55
(k 7 11 0x3959a3d56a9b2bc5295e0f2b51f249668f93862a7fc9c2d536578853c4b52a54a3cd9a2d5c3370cd2d4af7c9ea334549f2b570c5c469fe1fcb53e95e1fca9152b5528a939454ad5c30714a70854b85eac7)
(br 45
(k 7 11 0x2dc17d6f3f0af8f98e17d6e2a2cd2d4719aa8d53cbc2de3e1528d2d4be5394318b53c392f27e9727048bd68605f7ad6e9616a5fb9c5c7096e28aa0c5cf731efe45cc7478e31e26ac4d4f5f1156a86727c916689f354e124ef95a9e214a7895227d9b4129c3c4f99da451b37)
(k 7 10 0x4c952e1132d51c23e99ab1136578893ddea6687f31dc21cae148d2c799c22ba8ea6ce12bdaa31c33a459b37242304a923cda0a6e127cb7488fe3346ac843851e539b4529c27f2469623a1e4a99dc84669524794e6d1c27f1e23c4e119a71be676919ba342c8595493b4b5252a5197089b2bdaa4eca515ed503fc1e7647d5ba386717e2ee1a58a913657b548e95ef93866eb5)))))
(br 72
(br 95
(k 6 9 0x127474712349484cb1d8a7bbcc3c58a3e47cbc4e2bd23e8a8f7454a8a2b1d8b84b95e5323a294cd235f24f1f27a9ee5fa3b8466a4a8b8e5979154a63a4685f7c87aa768993c7a97cf6b7)
(br 75
(k 6 10 0x1c69ba2644e3ef313744cc623e7ad3d372d9133352f27b1d3e471a34beb7226749ea1c5377b91941d1327b378a8692349bbe63ee11ea1b46718c5b9b81351a6b2528a98c9496e26bd)
(br 45
(k 7 11 0x84bcc1c62a4bc8fbcccf2726e4f5378a9c717093c351f388a7bce4a09f3e64ef39bbdc3953d3d69e24f0d464f547eb61c66289d9ea8d948f39ed3c3e5e71f9284ee12e32124ede33d1e67cc9e6eb70819eb29469f227cf947471a2a9493b9ea3ee51e24a5fe71a356ea7)
(k 7 11 0x494e324aa8ab6c511d74a33150fe2828ec94ee1ee8d5e92544cf55bca49e9ee51d1721a8f9297aadeb63e4c518e5bca4f792878ade261e238465235eac52261754f7aca492bdc6394e979134ed2f5bc7c3f4b22a628e13cc7991d7cb34628f14267a474f927e4ebd3c8f90bd136cd71a3e7716e4fc9c369e33d5088cbcc2f8c6f95a8e31077b9c7512128e8b778cf48ca1274b151b37))))
(br 114
(k 6 13 0x8cc548cbdc66b8c49ce92a4c75299a709077f883c548ca0ef714a66b8eda7114a869158c9c68fd6c2d91f4659aa71098f83fc1c70a5cc78a866a9c52de72719a4d94a2d4993eb1e5313)
(br 121
(br 102
(k 6 8 0x31d8a7bc34adc7c485522b6c538e1231e53252a2282a98fa5313054ad46d7ba3e2129b234a9718a92d58b37)
(k 7 12 0x21462b04b50b68c897898589fc5aaa48d18e5fb15ea690f2909e20428da62cedc73725231d8b13848ff253135a9f45a854d1471c84b59b82da3416d1a855b9257ba6c1fe6e234c518ac73692718e939bcbf1ee5398e8d4288911a8e8c75fca44692593be56a23a31cf7469632511a5898f130f68e9622c55146cdd52a5))
(br 86
(k 7 11 0x2952114a7f116484709b5521c2a9304fea11524850a1525d1a45f3fa343f8d5368850f19ba0e7f4f8e38691f709bc3e4f1938e938e2e5b8e1335ee5b1ee53cff44cfa152d5578f9669212a47cb35c2971c624f378a9293e4ff6a8e947c7fbddc2b5)
(br 79
(k 7 14 0x14a853041f2494b88d6093711541d4a579f2719c438a5c2da350b450fa2c48391578a950a609fc214977a8f53c58a719377bc841f27fa8f251c3377b87f334af1474ee4a2768ebe66e9b718f91c2e913670c662a3a58ab5)
(k 7 11 0x66be47aadc5a99a27ab53343357f53348cd7c88f31d1ae1212709fe4844b97c54c94a77ab542c4bd294da26cf2315824a53d3148d28a9098ea554894bd49ba4af95a84956af93a4608a790bd4ea17a790c7485eaa9334f11257c9297aad4cf1d)))))))
(br 91
(br 83
(k 7 12 0x11d405528d1523cd0142a64809ca22485284bd8484c912c116250932857a9cc285aa1b4f12c42e87b36a8435a650a1e6795e87b1c65b1026a9ac3f916e53c51ad7109394f14582db4c394e63f89f3e4b6174f6a10f68d42a943c9161a67744854d150f252458e5549951acd0f923ee53d4cd6991f40cf225f1f25e9ebd472a5e8e93f3b2d846509729d4a50e65d5087ac8c71cec16e067aa2d1a91)
(br 113
(k 7 10 0x788f154cdd250b7010969e58e1fd4a4052940c928f99baf5231d27a0da3fa9416d0a9b0b6698a393c9d96d1a919282d8f73b0fea51e24b9cc9090a3e51d2358e9b1ca1ec732064f2765b46a466f091322126d13e46bc490a650a404f109a3ab943d8e63a8fe3c5092da3522d7)
(br 128
(br 122
(k 6 9 0x2c6428d29466982f919a1aa9760a2410a8d7889ea15829919a34cfa3c51aa90cd47552b491d949f2264c51fd1a4a4891fe7a91)
(k 7 11 0xd64c9e452a2ca92443c94a489527f19a6b8d5a38d6354fe852b6a18cd7c8f22355229472b8532334d70f75b1ac7f3b835b349b112a53c46b94a9942cb4224852353615a5b2352211a91168911caa50aea45e28d3dc7c7289b132d74298a2647b2a54a3943daa4fa2a416ebe4cb951a27ca525c8d1e446aa59b11))
(k 7 14 0x8d3547b3e41ad1a7cbcc6b87b528a548bc43e42f5e3133fc54849ae7099a2422949b8495266bccf99284b6b6f3898cd39425d9af38f84a5214ca144762611b1d2faa41e687aa51a4bb35eab110911ac111f46b343f82da363e9179896a3e9b2941fd7a18c7b2363e917884c8f3246535b0bf79a1f137ab149794f8c94f7a8516225ec6479c7ca38912fbd6b62b466bcc9f08da18c5234cd2f6829ea464af7))))
(br 79
(br 128
(br 136
(k 4 7 0x2650ae5232cd3043fa1e790fa66919564f2b5)
(k 7 12 0x38c3e56a66974384f95a99a8114eb7bfc2d5f2a51824884695a970b64b91a9129858b94a59e9a4698f914a66a24b1a38f93f8b534c8d3354e3347ca95c68522e6b8c52244896a6ba38aebfdee2445a9232f1aa52cedc6af035d0ab1384a5b484690a668e12bd6a8119a428b557d1c0ff272350a5aa95f32d09ebfd47564f20bac129460d651243c910fa2e91b214c9431a69389146d1df2f5))
(br 113
(k 7 13 0x121232b5244cd26e5659a2c48914f799fcac9d2b56bcb41e7593e5222251966874ad4916baf44de428493766c441e485244c627a910c737979251343a912710b5244e26b91abc6ba3245e7a1fcb52460e3349a8af295d27ca152121211af93c54a7f1e23ca32135f274ad4425217988d7ca466e2d49145cd72b22d49146d1c5aa1278cf64a1ae52a14cd0e95299ab519a9ea454f3b)
(br 123
(k 7 9 0x13d18a7aa4e122996bc34224756b8758c8bd4b60e7110d24719669fe465ae2473d7aa9c17a912d69652c7fd0cb619b193e6472515979a460777c9d489578cd0b691c9cacb5d7a3ccf95665a0b1a2c662337)
(k 7 11 0x2949116ad71324896aff0f25a81dced22f316a84bd47a8ff5ebc47a9d23c91d8483fd0935d0ae97287a9e41fdd2e513b7f8e96b9ea464d33da147c9eacda3ac44f54a3860e8984b90b455893b1e33d25a3849ea967688cdc74c1c7893b74c4cfe174cd1d27cced112f54f151823d59a0fa972bc9697a7a9fde211ae93cca3abc78af484a42545098994ef5488a71e71908da3ba56ac5))))
(br 121
(br 61
(br 82
(k 7 10 0xd7a8bc44488d174639aebf3fc04234fe20292d1cc754ac4449093e4fe2a4913b8a8a4b3b6384896a104ff511e3356bb8c242852445fad496bc5ae4950166bdc1b5425a88546a9c3f8b6334914687f1ee911093fb1d7ec5)
(k 7 10 0x7f11a890896ba9c424f54695214ef5232d75088098a7f38c564ff5ab5c809c662d1d36d518a35d1a2146d1fd424d8f519a29deb231371119a31ca746bfd52b113644d017f8a77a840632852326d31dae1acf711ae30f55fb152299))
(br 55
(k 6 9 0xa526426cd73fc90bd53251c7f1eaff52c044d8b5285ae4c88ea127ccdc9db1c8e91ad75288cb5d7ae3)
(br 49
(k 7 11 0x12e9b1367a8a7409017fa343c8f738d2231446bdce34d891478244d7011aef71476bb8d2e11ad711a8fa446095248bd54e9916a2027f29ce38e8910fe53ad5f231454a2444c639ef25404b67f29d1aa51324d89b20442952a5468f73d489b346694790b5d2eb111f1f2f738d22294fe2d51e44d2e2246ba5c46a7a44ad54ebd)
(k 7 11 0xa72849b3146b93635cf52e8f535ca79189b46509409017fa34424fe11a894b84491a4b9166953af45498a4d831cb6509fc8b0b571a6e5e1fca738e3a0b67f26c7b98e53a2d1aa511950835a147f14e63a2d1a335362128d1fe84c649b4b89b19a9723552b1))))
(br 61
(br 127
(k 7 10 0xc51ca6bbdc54933012026286bc04fe495017b82251b0153a9451d8a266022846ba345490b3d53b5469824b5154bd63a0a97aa9e1e13d548a966bd60240454c4c4067707728e51e4395219da7a6d1a646a1443cc746b35aeb1)
(br 151
(k 7 11 0xe33dca72762d5362151b010e531cd78a91d628e51225ab5dee22263a64639ee31cfea580b84ada0238d113966e38cee2a442a9472a0287b354e39446c05ee14e8d2648f9ea80a958e05b31d1a79096a025b31d1a69a15aeb114e29e1e314e315ef7488e3224b123246a9daebd)
(k 6 9 0x2d4c78e8bd48b14358f50da63b5e8eb119a1cb071dc46b1d4a234a51e2996bb8c7a94a3d4e14889bb85ca134893844cac5aef71ea878a91ea8d8e84cc646396a6aa35aea7)))
(br 55
(br 88
(k 7 11 0x71b3454a94d7152668cd7aa6c7c915748857aa1221280bd4f9669cc2b68aa5a6d2a5d228ea97aa02e117a44e0621480aa4cd7a89712ed71fc385ae234e583d1e76ff06bba65a7a8669c27aa2e8e20e1c55b6ba5cd62770933496b5dc723)
(k 6 9 0x26daa5e94747c6bad54a12ebd1e244dca749f2a53fc543d5fe2a4e54c8f5099359eaff6a83350af91479d9ea891fc548a9214cd44844952f53fbfd4b0123a2155a809236a91d2bccd35d7ae3))
(k 7 11 0x122c515122347749ea7b8f5446028d18a25c8d266022229b132d771b547b85ac04f708511a9123ab59db8df2a50a9748a5808f93a65a4dd018885499b25405eab11ee62a0251cf70b6889eb014684692ec508d4b86b4cc043d51aa76a862a03470d79288d80bdc3de4a2a6027f15e1a56a2227aa025b46a9d4a12ec51aef713d8788926a9ea5c6696a8d6ba9d7aff))))))))
(br 113
(br 91
(br 107
(k 7 12 0xaf1e2850f114d9ba7e2367b094295e6d07b4a84aa028957835c8c89142369e27b42c842d8789ee6e12a4494a2d8f73b699fc1acc94a9154f9154d901142f13d881a9c56cde2366e9b4489b2254ab525e294b6224e60b68d35431a25364a50114a9f9019d92950bc4f691)
(br 132
(k 7 13 0xb648abcc59fa86247474fe772527e4fe9f3d13d235e27cc7c2d85b7988d3ccf94895e31c81a3e629429123e3e98a1b47f13daca4542a53d8536068514a449425695e1e66d42d152114a5689f234f9509fc284c59da3e0daf981a44e611a850b640cda3e46d4295f454842948d7cb1c456763e63e81a453737)
(br 137
(k 6 8 0x8d27c8fa4448b242f61b1d10a5793b19e8acdc3d9273f3e92d2222965b2f86c044da3e2449b9b86b0a14891f5aa6e7ef3)
(br 142
(k 7 9 0x3945ebc4a18777c912b50f93c9034b93f26f151dd2d40d6a9b26e80992949591293b92af126ef95e90d49606911213c9434352227f2921a895a8a1a1a9128644ad495789370a580848d166f550895ac35f2af)
(k 7 11 0xad27c1527b235225693ef111a12f292a562f313d54a52e507b3e8992a62e9fc044bcd54892f3555a0d6954653e25d150fb210d53ecfe024648917c8ca54868aaa466ef925a1ad5a2c448b5452a2a9f0b5589ab3f1225abe4fa224f986c068aaf)))))
(br 87
(k 7 12 0x1aeb11f222d5a1a6891ad226baf4405ee83880bdc74a9e5e0df1d13f2d602b13546991926c33b4d6af9a3a4c7ca2a54869c059a3e51534c80b368a334d50c583912bd90844849c64de69af52220e7912f1907734c7152ba48c9a651d374dbe56a9f2123e52253c4353d2552f4741c7c9d3374f8f95692112ea92d6023c4e928e9b3163acf)
(br 103
(k 7 12 0x29e74a345ad0cc52023166e1d29758a6d0316a1f29f48af425ab59b98e528bd4894e24440d6a489ed2e2b46388d4bad44b98e2356a31d52a525e9f8e99ba452612ec51ca25d52b109695950ba55a2032f27d52c74dc4c44d1a25ca926c47d36c7568d51f53d2b58a1f447d2e539cc888978fa6d6309)
(br 79
(br 94
(k 6 9 0x3e41d33b5a9a6a507f53a0f13232cd03c87b42c8d0718a69a264220e3dd13214895932483c6483ba56ad7)
(br 136
(k 4 8 0x31431c62a42976b92d528fa29462a5d9ab1)
(k 7 11 0x3345a8f34d9161d28cad4f6d71623e56a89880aa59a1d278890bc50ac91126498eb124626ef3ac992455072daacc8dd2b56bcb41e480a5da6548d74287ca6ca9638972a58a21297214a94848ca6690b3418d0a33552c7588c741c83a3a910c79f8c98aa6c79b340d2c98a864d8491d460e3252e4f47929aacc64e90fa34b24f6d71924dd152353d74a94406a24dd0111f2552be56b3b)))
(br 83
(k 6 10 0x1035ab246b99a35c50b365eb119a6baf431d3faf82c6122c4b55299a9716a3a562d3a389116aa5334d397a4c6b849b1e7631e224d4b535d7af3)
(br 99
(k 7 8 0x66aa4489ae24d3625c8b1097ca6d5a54b242d5f2378f93d90125c8b7992f235011e68089b24b3b7cad526a5052ad48499aa93d8669ae7b4b84698aa50c579b351613779c24b51ca1528fa788d2a56aa5137798a980b3526b1)
(k 7 9 0xcd5292ef32529f87b6a896a066f1ec1ee7ef364ad412ef36683a4df1712e9fbcd6ab1092cec9d92552ad42d676b18b8c91ae4f62eb14b8c92d43699a5aac421af95a925405631715a56c56a94cd58a5d26d3)))))))
(br 105
(br 83
(br 79
(k 6 9 0x3e47cc650111da3a2a2449b2967ae90f95a93d60bd427b0d315eb5b2024062231474ad480a7ac17ab5c9d88ad7dcf13)
(br 91
(k 6 9 0xcd27af52b624473b36328087c88d35d3d5b7ad540e654bd6b61ae270d08d7a8e725e73a2473b05223943b8729ce7ee7668631cd4b1f2764bdea06d4cbd47a9ce7e1ce06d7)
(k 7 11 0x43492a0f4720e8091f23ecd728ad475d2b10e9348e95883c6131f24f0d97a3a294b57cb24498c6629ae18231a963e3148f9aeb52127cb0462a65ea3b89ed3ca392f7ac7e06f319a4d91e3c4b526c436b2913358a1363987348b1447ce6cd4c810a4cc7ce6cd5886296a9b13647ce64b5283d58a5aa6c314b58ec1c489825aa12304b5182912b4e566c7d26e7)))
(br 73
(k 7 13 0xf99289f80cb48cc0c358af2b4a52d456c92b14da4e0af2c68e6b4b8b119a709ea162cd79cfc2c5e6775b8b53048f15a5a9ac93d6c7a90938562129add15595aa6dcf1f0a52c4779382fab6a511f799ca80ac52e49458cf47c8f958c062e23e80a6470ac56ebf0ad738bf529c22a4b57a8ad314bd7f85f11f2540473a2e326a63b1f27f88e95b3f739154cc96d1c95495018b9ad5f07)
(br 88
(br 77
(k 6 10 0x4f8e981d3d1f1034b4e1749fe19b1f79a5d170f619b014f925405fe13f2124a80b344fad5e6d722aad870a135b1d284c54774fe3ee7)
(k 7 11 0x44c3852a4c94b1f08fc252a4cb5c649ae44d0135d3220f1d404d74aabc8ca02334bd1d2af3fc399fe70b9e0e1cf0915b7386b79b3439d5a5855b72a02e18f8b710335bfc335c272b9e2612f749ecff12133602f36ba5c0fa4aad42556a29d1c495013990110a44cb4b75b24a809fdae9f))
(br 98
(k 7 12 0x15a5e83d60e6ba266317e3d5ae899ed4a2947fa3e89ab5ce9707b83883bfc3c5227b5e8ff20e6b9ed9211e4894b0773abca39ae1ae7b648a50609fd4ad7798a544dce9b0af16a3f8bd2d6b6f32022f4b5adbd5ae9f)
(k 7 11 0x1ae23cd75e97e324bd39d5a97182324e75691f3a4d73256a9b1ae9f0952663eb70af5293e1ceaf838e516ed727e2616a57b5c4d92ef339c39846bc4e73ccd62bce714a48bc4f6b78fa245f83e536b52bdc21ec47d2ead2bd9244c454c1276649fd6ad74f8e1334579ec8d1dc8693f23e449dcf625c609dd3f35c4c0f59f9ed524cafc3053212ac128e7b276a39fc894fb5d6f01)))))
(br 121
(br 77
(br 107
(k 7 11 0x58adc5890327a9f17f3f5a9ec8f94e80a6e27eb62c447cce5bad4446022d46aa44cd8fafe7e890a7788bf4299a1fc23c6f4dcc64fbdc9ba9d6aa50f75299226e63404a735480b256a23a36c84cd26ea394781a7eb558a5c0fea527cd57b89509f3fcdd8a4bc62aa25acdc975388d26437a229f18a538fea526e8e89146ade02c1)
(br 95
(k 7 11 0xc52c43043568e8549a9c51deab711f66bdc7aa3e224b13166e2d46b224b14b87a90a6b2c42d6227ab145aa8231522122c527a4c33682589f31f5b83d56a5492566b142d4a9245ea2259b1f73cfc4882dd6a48b14a79ea527b93f3363f03)
(br 91
(k 7 11 0x25a889421424b58b2543460a2296c04b687d3caf8a733d0fa78cf9fc4c3d61a1f4a15887d436024459e19a7ad442128d60d745ac0cac9928499e5aa673f62cdc305ea40caccfcf9668c12d54e28a5acfc11ac560881a35127cb36822b2cd2528ca345667ee712966be5231f)
(k 6 9 0x7fa5c1dcf7226e754b149b8a11429789a3ec111f4b91373ac473a3e0a981ab59227a86a647aa7c6a90d52a5d822071f1ce7aa064453f0d5a8f1244368e767aa44fad443d325ab058aa7))))
(br 69
(k 7 13 0xb11625eb3c5697a5098a324a14349da06c54882f51e5098b094350152823e133d11f0113584b15ea4650f0d6ff1e280a1aa50c59d8c581a442de12548bd285823058af5a7a9c629254dcf74053e18252c056e26e78a945e98e9706d8193d406e64f5019b92ec153b5c31d62162c70d66bade02294b714a14a50d4582c762848a0262d34868f162a94245ce5088cb567a3550d808e794b054f13)
(br 73
(br 95
(k 7 12 0x3eac431dea89a84738e73e4ee638609dc86b1ea2a51225891f24a39cf98fa2735529c4538c10da1b54acd0f95094a913b94f81889a5ce79f8b129e89ca58e8d0b518291539133d4b5226911225296acd7382275d4346d52b043ead436b342858253d0d52a458ec5073b044fd6af97a884a3489b9c9fc749ba3ef94889ba659ab7)
(br 83
(k 6 11 0x548cf638a1609a442a9427d8a86a440e65096ac13e5ea18ac72d54a434c548cdc849ea1b4b519e6098a9189b9c3d63e21a6389a064dd134358e97)
(k 7 11 0xb509faa458be5ea11ab12a4f96687ca12b13147ac054ac70e748810a5a982e735bd43055b738e735b356f1f09f488be9b86b4b848b04b57384a4dacd18273a44669ac305ce4ba7e5f5b8a8a52a12030d0c125e0220253e52a8922b52a59e152cf122c1629ad8f13)))
(br 83
(k 7 11 0xc7304b516aa12ba4f606c534bfc6096a3e57a4681e4995eb066a4750d548c113eb562bd450a3e868bf21ac746889a3e86b04b531c63afe6a0bf3f8dac162a947884652ebd9089aa7d21132509b58248c970f2316329f2b262c0d6a4d55116ac525284a358ed7)
(k 7 10 0x4259ea90a92d54a2a59a28eb57a9aeb10cd5899e8f8589de266ba5c5a952142912d58a39c918982d6330126a162bd8cbdc3f8a14893d56cf715d50c656ac56ba7c35e7e2944c90d52b146b8a92d5eab163827e63a95530111f5288d27ea97aa266bac52ebf)))))
(br 77
(br 137
(br 115
(k 6 10 0x2c487b1443d8a588b725a9eb949f44d6c0a9a0a7aa8c3d8a18ead3963ea50b52be9ba7d5a57ca8b14e98e9cb1521e7293e45487aa491629093a54b51486d444d6b69491da8aa58ecf)
(k 7 12 0x74ac50f4043c52e53b2432472a5ed5538c93952f63a4c3d54e404325d31563a7c0b530652e90c1324d5318c9818f54fb154e455011429314a2853e47526c563bfc11a2054e4b942c12c456b1dca21b1f44443ea72d10f40a9c4755225f1f26aa8cb55ac774b3c49a2a43c44a7f017a91d11f315225ac042363e5086362c3c5053d80a3b3f0acb258a47d2d80c35e2b7))
(br 73
(k 6 10 0x29c3fe7a7b98e5b1eebf16e122f75f8e94a93d1f2b70b58eb9c6a9f256bde4a51c94a8ee753d0c2d8de5fc7c2a4b56a9ce8a9f2384609ead539c8abe52246457e2ae71225abe55a2bd9337)
(k 7 13 0xa19ea929ac7f18cc528e35cc6b124af711d5291d589927b2323de4a3dc64a9e862c494bd453c64355ef256bbfc1d292b1492bdc31a9e8631456bdd159bb9c4a89096ab13166e28ed71ae868f562cdc73a77435384652a538ad92d0dee123631ca7c8f918a7b4a8f53e54b53d1e3eb7)))
(br 73
(k 7 10 0x13d12f39d4f370915b8c94758abf1cb1f18e7b8cd24519162a93154e3349115e67c646695ea915e3e59ee18f9ac2d42d582e71197f9c2cf479371ca64bdc4a5ea3de76b71d23de4b1725272a3ae75f84251d4bd1c2b51d57b9c1515756948c95ceff53d0c25e2d652cf7382875f67a2ae78e856c55922d4bf17ee71ce52919234e748a9dcb13)
(k 6 9 0x33d1335c49448cdd13738d722a7f1eaf75bafc5897a315922c425daebd286c97f9ce23a7fd0d9e0c539cdc9d9ff4344c46b5d6ea7)))))))
(br 77
(br 121
(br 157
(br 113
(k 7 13 0x2dc9f2d4a316e732264dcf72269bb9509a68c5242b707b84a5a2b642c9988b57c87724ad70a389ade7e5991c19252b5d6a1fcb50999ba8d66282a30da22542915b9bc7b8b127eb56b9191622132547e7e6d21258a3aa55b8714dc90a5a9fb5c21290bfd0a23e8d48add665b0d590a123fc96b248ea956a334ff0fcef18d621feb159872c648d13316cc6b14756e97)
(br 106
(k 7 10 0x14e970a93d91247d2eb10a91e6ba8188f8b6a39fb1423ee53dd4e3dc891ee9723f3f6bad48f840a5d4ec108c86d90d1d624dce76281dc977fc860216c9727e90b9e3eb3266232c14252642592314938188739ca7899214fc9e91ac125264a32e58f873c7deebf)
(br 120
(k 7 9 0x12544c4dcb79287f24e26c512d1273f898bf0b56bbfe43010b72fe022d4bf212b792bdc29454cfd8a27ed75a8f923b3f5f88e8f769a958224ca525cd7079628a544b9d6618a44b9c8d242b38ad1131d9fd056f1f)
(br 127
(k 7 10 0xd726eb734c46884ab5921e4e55a982a7090a9490a12b792bdc99a7e2cc2dcb53e8dad790c043e925ae919224b34fd6a44d252a269c65fa44d1960859a7f2584b1439509948fd252e58982367eb53f43f4699b6bb099284b967038c84ccdc4bacc2d4d336b5e42b1)
(br 71
(k 6 9 0x6996a495ee1cf376288ccdcef12694a667bc95630318b0f16a6284392efd588b33c8bf7b8f739da71f)
(br 64
(k 7 12 0x3dc89c042c4e6395127b8f7225831f0fd4b48cd458a8083c9caa8bf63e4951f7bcdc898ad4884754ea52ccb723a3e9253692546ac436966ad848bf1ceb723a2fc9734cda4695ab1728d31423e4f752afcb31427390169880c452eb112e4696225c8973add9a29c2fd4e14f1f7ba94499ee628c524ca78eadd8329)
(k 7 10 0xb1232c5121425515398b0f18a58bdc90c7c589de808b18c852ad48892652ac41ce80cfd3244adc4c844a356ec18fd1447d6a6284ba94c95885a89358c7da60a5445629706d7c962f711f9f962e75f83d9262d5f34739d4e25c62a9462a3ec109e891831d0b53351247ca75290147d2eb12621231f9fb9d6f29)))))))
(br 173
(br 143
(br 120
(k 6 8 0xa9628d55996efd0c52cdaa738b32ddf2ad2820adb3abb29a28b79fc4c9aa8214ac1282b73b8a0cb41bcf6a0d45662de7ed7)
(br 106
(k 6 8 0x7bc84ad4b4598a75fbf439e5b1318212eb321ac1908bf2ce5af50b37e83f4f6b33be5a17e37a64609675932642d7)
(br 134
(k 7 9 0x21e7b90f34d4e6b93c3358a3e56e1eacf2527ca947c91ab7609dc33473aa58a2527ca95823241db9d6a252e7122f95bcfc3d545245ce5b8a925a90ca51936894c3c2d4a394ab32d6290f14654922e7182519bd32b3)
(br 71
(k 5 6 0x514e51df2d18a58bf44a51a7c90f16c97589cecd)
(k 7 11 0x12d5ba6477b5c9086796ef996bd4264de13158a6489282f95bb342ce90ac4b744a32304b74cd143955aae858b4cbf1bc90a1eb7668529629735cb71625b9dc2356eef96ca4728b72c5fa96859bf5ae25ac17a8e71ce992245f889378895bbe59a4c45759b0f1467a84ca8cd366cb65232458bf4324b72fd462dd2ee516e598b356a44469ce4a562cd0da348b7a088946b068a81)))))
(br 137
(k 6 9 0x1350e78781b566e784ca5430c11c7518785398af12aed584cbc2cdce9790d38e1e3beaf2d0304b6cf2c4ee404c533d0e2c4cf38d2e2c464c94282e351cb56f3f)
(br 135
(k 7 12 0x2132522273cc4f51ce7ac341b612265eaa2854a13257f90933488bbe52b1073ca59a13f37849fe7a8609cf291ea132649dcb739c9f98cb61ac51fe4de122a47915a1ce1dcd2a962cb41e56656b9496b0472982ff8687921b2d26f0921ac17ab3c19d090ff51d6721508a9334c50ce9bace220e6b13bc9f067a3ace5ae3)
(br 151
(k 7 11 0x17e2cdcf290f75998aff02352251a852d62bc42fcad488b351b546696a948cd3d6660ef29166f50b3315464a56ad796c347e8fd7f95714e5898aff2aed584c64529922d4c9718cf3c47bb541bd462c4b32db8e622c4cf8490118269a4c59a85fe33c6096658bfc6096267b55eb21)
(k 7 13 0x4450911184c94a29511675d7e95784c640a14c99e4f91ac12d44693eb72c4e62d4b10b194adc24eca51622b32dc8413f194854216f21968c14dc60c34e388886a4b11668698b7728699dd832904fc056e4994221ac17ac846085a982b72d8b5418c14fd2e69c45ff33)))))
(br 181
(br 143
(br 159
(k 7 10 0x1354b4fd0fd399aa78a54ef2b23148d10d5bbe582cd0c11f32d4866e8692d94858c84a916654b05aaf508d3b97e4b84dd667725cde0935abc451922315525ab55ce07346912c1202719ad6f1d25a16ee310ed57e82d8ceb70b6369fa5aa1de2d7)
(k 7 12 0x5046081cd626acc5fb5722621e7e96a7353d446085bb3cc17a80f2ad539ce632106ad44c17a8a8be4c18e8951e26aa9e633303c4f27298341878f951d354f43c54f31a88f51ab31908bf26260d04808f13554f5199dec4c59a7e93333890a247cad4f244d1d1125bcc5ca60bbc7e83f4b57c93142cdc2356a51d065a4c642b3))
(k 7 11 0x109719ee67d5c38ccf3de33451ca88a3b3f1825996e285113d59f2121a13790a84f5445ff33266223297784b52960c34a3a67316289bbd48889bc35ea73cc54e4b4c13d4968c17ad0d9e0a758cc44253162962cf71c3c0a760d5e524d65aa193130494d744c5c63059f4520258926718b367cb66f13))
(br 189
(br 153
(k 6 9 0x88951516073121a6aa52f521a8c9294345bbfe234f232183033d6526abbc1feb788b8c3c54e5b8a7182cf12256682b74b866a050d3c498b557e43464bc5a71f)
(br 137
(k 7 11 0xa28f19eb0478cc407a9cf0967d9e8a212f539cff2cef1a888b424c1abcbc29d29ab9298885999f51252e51e2c18f90d3c478a8a49acccf73d3c2dd8a80909474b2842bfea331678acb544392e5bbc63e1dc972628faddc73f)
(k 7 10 0x1253be52495c70f073d3e524748ca4b096a87bc95e23dd0186894bbc2a34f7f8f76ac946294e7bc36072f26a66a624d478cf478cc61e4f4378b7789ab317e898a52e51aafd09ed65ae25cacade3af19f93d182cf10194cfd31a284c9933126273066cc466b06ae2b4f51a660b368f290f54758292c3492849cf5827cb56071f)))
(br 153
(br 179
(k 7 15 0x16e56a4433aa4f7151568b77e9e4e53042a58a589830f1625b9829727a265fa1114cdb462a0c81a22a786afc8f90d88b4c5f92e2dca5338cf2dcf233dca0b729e1b0317e4ba6f1f60c74989f2728936092e3dc8f88986b057e435a6cd16a5f93717e8114f0d17ed560929435a6f5)
(br 167
(k 6 13 0x8cd952d4442c4c188a33031294661a314b730486c7519b290d968a78184fadcb530622830a72de6223aa77c9830f0e53054e14e8e96331818e5305debf10dab90d96a3ed3)
(k 7 11 0x23b5d3dc3fd0640d2e5fad240c83053b0429e1a8981afc2c4ee81a5ea21026ac0c4b97f1facddc77d1c8f825cd34de530d485fe23e868d380d34cf13e434ee81b063a0a5162975fcb44b99e7934c7f9aa33ca786b05ea19b293fc7197e2dcc12fc9738d4e9bc34434ff3558234d623c4d55fc866357)))
(k 6 11 0x2066ea72428ca5ef726e29b3711345408c1868f96ac7c21a4b4f590cbc718a13d59f0f4581fa48d458a94a4c9ea52a714a2dca760853d45f31f0f98f8b592957212a2a44ff8c873182d590bde0743))))))
(br 113
(br 157
(br 91
(br 75
(k 7 13 0x72acd3140642ff109468ad394c91df09588c9425aa8e9214760317096ac59280a3b130c98aa7e23a48a248a82dd567f093252b1f2ca234e53988d2bce55ac643f43a98a7b23494b55221ef290791b563095692d15ab1355921df3126e77ca4b296b1972a3b03)
(br 55
(k 6 11 0xb34fd1345d034041e52ac908d2c62e1b51d2c606e51153e874a951a47cf719272c0cf61ae8ec0ca144ad4314f6594da1ee6d2d84698a7b509129122a4951347e7eaf)
(br 45
(k 7 10 0xd747c8e9ae235ca4756b192122d63a47519729ae35c8bb96b647496b24e51ee81ab4428e53aad4bf311ae648991e491a0898c0e3a2d48cab69ba0279122c96ac54489e21e6023c4e58f8e51ca991094851a917f8d74743c91d84a442c66ee581acc47dca1ca8d51884a350a47472ba56aa5)
(k 7 10 0x5353145439612324bdaba792d62a1cc72bf46d1ca8d90bfd131ae648469ccb572c0c44e1296901908912b4e5405ee4951f44c39603199f9252024fe4af740c214b596874cfd158ea0313af845e5a1b4f184d35310851e4be39864a14a13dc54489ae64931232b31ab1572c0e6e47))))
(br 100
(br 86
(k 6 9 0x12ea92149f3fc7f8f14b4439ff214b85462f2d7c86f3fc28cd28727e2a790a32154a103639e4857c863081d3e2a873fd2f090ff6b8a511f4f62a9897e2e1a52ed3)
(k 7 12 0x18e4f83db1c9f3e8639ec4b58ea52eaa4095315a70923ae54b9461f552b112611d63a4c1dda69f8981e58e1dda6938183ebe51d2a296b5c9326e9f0f26b9bc29a9e904c50911f69aa89313e6c31d378f92953ed38b86b8eed339469a673d22e8c877202d7909f5feb5))
(br 88
(k 7 11 0x35c90c5c4262ea32a48095a2b5fe9703cab44bb5c1e5aef7908972bd1d27c21cda4bab61227d5216c6f10e7bb4c4255a8ea5dfac510e0fd3ca7e261ae931ca6ba1e061ae53cc494c046bc951f7b9371264396c399466f13e224809b4b33793143b4c42519378c6978bb34818a72bc6f90a2e14e9345c8bbe63a3dc3ba7eff45e0229cf7242ff131b486f74c5dca3dd1723290bfdae2428cbfca53e53eb5)
(k 7 9 0x16634d6b171ae72a12549092a58a35c94b956a4241a7177891742acc25b174f917808b0aa31724b038ead5f2a50fd16d268189f8b8af45c729dcd725dfe2a44993eaf0d77fa5d8a3fc809ca0f3196b9ec3e4ba7fa7c9b889b954e4dc8fa025b7ba4d6ad5))))
(br 173
(br 127
(k 7 14 0x9f1333b9ae2628cb4d3eb50f24a5ca455214c498c652945c949194c62e734192e25301394c92dadc12162a442daa4b59f8b11cab71cab5ab9a6932428490948592485624a5215a8ad1cab16792159445e124d59848d14fd1194a4e6338b715394998c919c793966f215ba84849a63948ba6f0926f2121e72bf56245c6b9ca424e5a2cdc9b9ae4bc3d664bd37202649cb3322e72a5d6f11)
(br 137
(k 7 10 0xc720221eb5126f10a124d5b150a563cb5932f13316a4fcb59258c5c43d527e93f848b17285b1dc9745c1a49791a5b2a5d2c796b3c99a8a22e4bd5ea215a64a867e1d2ad0851e61b010a331cf25a8258f73342b265ab7)
(br 139
(k 7 12 0x3341f2f13967e8a8f790a1f3119e1b4cd58c243c4e5678855b85aa0ce54999a1069f35449ac613570b78a8b7729216b89f668b326e9eac613110831265b43c2ddf3591f249d8dae22aad2ccc52c457c9f58cf61206f5ab245455a3256af91665ab54214269e483569523e56a9f049ad4ad3c9124f9aa2b4850c2b57cadc5696a7b8b574ac6632d)
(k 6 9 0x11116e3f51550a224868e13f116682d642b13e5af2f0a11dd9a224b5486621ed316492d424cd12f98b253e3c4fd4b459962e524a4b5119bc259f0f))))
(br 181
(br 137
(k 7 12 0x20287ac42d4f14b54a29cc78ab241f45d4345292ead26696ad59228a96b4d6317058c45a657bfc5095e475fa19280d5d1f23a77abe2a4f48acdd3184864a024290ca3968a10c9406a2850b52627925d5a3c5928090142cb44563a80abe66b7202568ad3c9ca578e57e91f53d37848c918ee518f01969510c796d161e2c45090b510f23a65a57ab496b24b3a2e6395e42b9666cf)
(br 153
(k 6 9 0x87a02cd474988692154a324202d366ac50f1708325b3747c314ad349630f98b3c47e3a26f2d07e9cb199bc7e62b716a5b9422dd150699bc855e262b12be22ff)
(k 7 11 0x2c4cf0de1f2d722b1d22aa8cc65e26f0967c7c1931518a589922bd9f219b8a12bc579a71197bfc455219b91523f099e8d34445aa0c456c69fcdcef98898d447cdb4648b558ba486a7ad396c5c285fe8ba1e22a9fbfd0fb290135d0f9689e909486b24f6a31712eb733cae9094767e2447ca128cc56c73722a9f8b78e8b784a563f43)))
(br 189
(br 129
(k 7 12 0xd31454269a88cdc5a8b56a85ad351d26e54e62ad648871bc9758c5c51e62324af9985ab95091195a857c8519424e559b5459ac44255ac99bbfc24a89d7e6607ca44fda89545062a7ca62792bc94b943e6be1672545e9b099b8f935c5366e9ec248fa7b1d14e779069bcc68eb7)
(br 137
(k 7 9 0xa51094cc49cfd9227ee5425631718a5a88e9cb3f57bfc455099ba6647e7e4dc8fcfc3f55f334a89999ca6abd092628fcfe8ab722a7e85b91f56c542b63e88bf4f23f61231c25ca97494288ac5ca4d484cdc8ca3b3f4cd5ecf)
(k 7 12 0x42444565598af58992594af67c846296a64c549b88acddfe67c3c3364a17c78c94ef9889b9df3150890ac623170af379a62944c4935a91534d0956b24b18b9372559f1f1fe2dc92bfd5e18cb733e3e33c2ddfa106b772cc48bb3434d624dd5e262e51013250a3c9cb4f5bbfe2333)))
(br 153
(k 6 11 0x41adc878975b8b3c3d9e2dcb10cf5696a5ba0c5bbbe2f310a6ad62e33cb78fa071d10f4fa2ecd16e489525a95e878a12bd034b9110b1889eda6ff)
(br 129
(k 7 9 0x63c7431e3ac918e4956a2d4b36a898ab498ad5924f49e9ae9511d35d6a66c95631727a3265e9f929254a706f354a55a99325a1bfc5165e3fcd724b094c51d9f897da4930de476be4249123ab59292e86b7)
(k 7 9 0x5a95e8315e969bc64a025b19e25a33ea33d97c3c8893d9685ac55014f4b64953113158c449ecb5a71710f9289743d2a32451ac4b5778936999f1f22a242d7243017b9578b818d6e9716e678b72d90937c943e56e378b74ba563e0a798ac4455317fa2e4fb2498b3e1f43)))))))
(br 129
(br 157
(br 123
(k 6 8 0x90bbc3564aa3a443564aad394455254789b8cd98a4ab1948c1046ca54ab524292ac5fe48424c8760c95aad7)
(br 83
(k 7 11 0x9bd1c5894ae728643c8eafce7948f539472b9e6eb70c923298b4cbf49856b250e2447926e94a3446a3a72afd6e3945fc55ce8103ca12e132526c718a1ed6e588b14b86b9cab71ae72a948786d6b9cab15a825ed3430e52da4d1a2b492a328abf59224474a630f3944fe528aab5ceff)
(br 98
(k 7 10 0x4dcc90a38f67963adc22b3725e32d51aa1230943ca3c866e89bd423e2e495135b8b763ba44aa6e2bcd52dd2212e37c4d25568a52c4b78789babcb76487930495495aeff15a8e915294fe455194de8ee7)
(br 88
(k 7 10 0x11739c729aeff1ce479aa394d77f9138a86bbfc871fee7949fc22b1716ab78e937355296491d1137fcc4899df29728e51b479252cd6ba4c35626578c93957e3947fc4c669ca2bc64ad479395aaef5bccc50e527a94516b298c86ab5d2a3d4a69317ec666e4653123d29355df47)
(k 7 10 0x394d32fcc735c305425a91d39448b5d7ed515a749cac91312ccc12d909304e55fadc5152974864bfc5bb562618ee91aa73c4cfe17e394a53892ae90bf5b98e1aaad6bc642dd225699215efd3e5af3716e63c4d2715)))))
(br 165
(br 73
(br 143
(k 6 10 0x2627c884a369a204c753d1c92848cfcb3304b12c2f9408c13e58f171663d51d1926ac269a324c7988b735492b1df32f)
(k 7 13 0x11722f2521a475fe1ef0d1ab2597d3c9491d869256a87ab550d29cf79788f8b90d0b58ec95ce4a494983190893056e53c75ff430ff8c89194a4a4962ed728e485ea1932f45c94b9e4a5351728e305aeff8c860bdc5a982ff27e1ee912b662e786cdc64a3a4651d3967a45c4c63a72bfe661caff23a72b9e5313))
(br 91
(k 7 11 0x2346f18c7b4346096a476823d922d51de9b8ef4de668f9134ddfe0f7371de72ccc3952e3d8b59f9671f6aac419a84bd66e3fd371ff13999572127b2451318e6abf4e98fb143d9ce06b9456a4f529429ec244b53045a637f87286d60872ccd29429ec3c9ce6098d02a71194c5dea1a3e4651fa2a1a494ef1cb1f6a9fef7)
(br 115
(k 5 8 0x94ad41cb1394a8eb112a92929899313fa8e1033123a7b53b1494a4af7)
(k 7 11 0x19a6aac440a9c648b116253b25023158e7b182478b36a8909fad51aa636284fcf98fd4c89a1c409aa6358892b55ef1716a252b5529211cb314a5924646ba94d52526ab05ee1ab37262a3d4c5695e5a8ad6a931648a93054a6323a4754e6b86a9931914b219ba267b62889d4c11d53cc519a78889fb199b8b51a6fd252e5899ed62ff))))
(br 189
(br 73
(br 155
(k 7 11 0x669fb511aa0be2dbddff212667baa23de2228aaf544f78c87f9aaf784d34669fa3f43d967513c8c9294b1848ff7bcc44899a639921fe73a9c6badc489aeb33c8ad35dee4bc5b9ecb1354e784c545a8a8c7d196691945dfa334d78a89ec7d154a4aec9612f90a3a7b095b8d73d5aa4248bb5df2c1)
(k 6 9 0x13d45c35494b4e8f1f24a6aa1a3bd1f4894f262ef47e8e5152544d3143592242f516e6a98eef14e63be489b9e3b2f07cabc89adc5bc345bb54c74186ab04c93957f33))
(br 127
(k 7 12 0x3f9155454f539ef2f21a9489507b87a9e63471295447eaaab2899234a5aec858a1ed624542c5cab33f8908c12a6a2c50c1aeca439c993186d3f4f7155382c4d56b8abca5ca7b0d55a86ab5d8a637bcdc18a99324c65b85291d6498c8ea1e649ec2a6a260b1e9e1ec6298e2733)
(br 115
(k 4 5 0x3de1b2f27a94c4c7c853c662b37)
(br 91
(k 7 10 0x5fa04f70c7989419b848d4448d14a2b244268b1d97c7c12e3a728a2a24d5aa8ef4dd13afccc948ef10f77ca4c798a1a4c47331cd54344bca63e5947aa135d3f47e9f26ac54425eac51123187ab54f6b110286a9e6f47)
(k 7 10 0x3f88153c3c6a98f4715a639aa86b2414f0f0a763c754a3147d434c7649ec2963e294c623ea3cdc8fa6e635891f3dcc13842b62a62b2447d47a990e5153725cc6b14098e51c8a8e1425f31f3dc7b89758a2a870f529b1399a3e7b98dab17)))))
(br 73
(br 153
(k 5 7 0xff2b4c907cc765e31e2e4dd4f7fa0c3d4c94765e47458b9472b262ebf)
(k 7 13 0x1933724a2fcd78b8bf8ecf43be5e9bca5150649ca9529d7e205a71f102394304e68d474f99491d86848ca4892cc7aa3ac13e5156a890bd486b251d978aba8b1f28a72bdc4c50247a6f158b91d21241cf44264a8cbdcb496b29455fe2a4910a956a3a7296b3d24a72bdc8e8e517e5ac74da4251d14ee5989f2214a92d43b8ce9159ca5cf43))
(k 7 11 0x384d52c4ad060a054f0f16253b24294c98f8c73247ab558a2a71f21c294c98f872afd379998d6209745355ef1727e9ba6613d4556aa7a982be66c52428a8c12d54a475434dd92a731bfca1863434a1a065e1928e9cb57145545578ecbe3e1ab4323ee57b86aa1ae10ef94c748f8b19b91f4dd02639ab170c522686ff99adc3168616a66c9494c344093d4a6863e5159b98d4e213252629bb95eee7)))))
(br 137
(br 99
(br 103
(br 165
(k 6 8 0xf2a908e93f313cbf47e8f239d52475d32d2028e88fa531d74b043a54211aa5285824c496ba51925a73ca55ae5)
(br 173
(k 6 9 0x3d456b9e6b0943c8f90673a6243e53454b42a5261eb354c474cb52e284f54b5073f04b5161e1eac13950733)
(k 7 11 0x5142ad449491f9a8fd98d4ca8a5239ca8bf42b5cf099ad3c4a6124268a434849fac5a8cdc2366e12c6b1dd2e1d2ad3250126236b944991b1d2d898d9501455073f2a2544f23d58247d1172ccc84a2a4c52fa893710d80cbe8a40474d4d371153a6a70f9694d0234c70f1ea8342d4420d5a6a92946b96676b)))
(br 73
(k 7 13 0x12d25aa8acca53045bcfc4c5cee532420c8d608e93f5518eb146099239dcb2927e2fdca07d435e2c93954a129789d31d39583330b56a862a1af11cf2d3954a12d4ddcf4b0793b8cf3f598d509143506b760c04789920c921982b518219e7eb74197e1ff1d1d29f2764a5fee5324b62a296c0433c749ab95cf15)
(br 98
(k 7 10 0x2aea6b54a51016aa1c2356a2a4c108d94bc54a3c4fd454c16abfc5a8b59d9426094a9f021294a35e31f26896ca5097a8849faad0cf0f50adc989412765ad44506ba2a6a31f87854e621ae829aa2c1a48ca055b518a8e95645a95a529fc6b0ad3fcec9d8408b73cd053b87d6c80d2e5ae7)
(k 6 9 0xff1d29f14a5a94514b514d55ae70a5356668a89dc553ea70a5999414bd0e14b3321b1114af57f8a5304969830d4f9294cc4b8f31f0854b9ad6e2b6b707f869418f8a996a94ad8d6b307f4cc55cf01))))
(br 106
(br 128
(k 6 9 0xc10449831799b942ce3a94894acc268da46b068a09f538792156ec1998c50acade3b1f9fbc418272d5d265788729cb79d8c98f88cd1497cf5cf15)
(br 114
(k 6 13 0x13b39e62a72624c5fe03fd12b52fed254cc563331094c54e4385fa262e28a84acd3173c7c4385a963310f6b373ca49d864cc5fe13258926b373c543b879589824b51551496ac5cecf)
(br 100
(k 6 9 0x53bc42dc5aa9c968a92467ec57885bc7c2b72d4f67ec57e9ec5a9fa13f8fadc8fa9de28906721c49adc57a9de315)
(k 7 12 0x1fa56e5ac5212739facf26296c54549625b95e3c58333115778cf19f0925a45aa715738a716a2d652b30e7599091e56f152669689f2de122dc939f896acc94c56e2c578ab45667e3bc31552e70bf2d662fd1ce5b89fad5261bce71ce932dd12f18f8a9225593c4aca333f16e78a5b311e2c133e6619e60cb45b8c149bc6522d44f9267f9ce991263bd6e73ca62b1d))))
(br 120
(br 100
(k 7 10 0x13347c5691527e7b5a9ac429311ed6e5a915578b52bc5793f42a3ab78fa242631721c4cc6b54cb4d227d2f57857d449890e692a67b8fb145b83dbfd5ea710a629fa2bc85568b718aaf448912be1a2b4852953e54d170615bcfc9f99ce527a4051f4f67e8aabd6a93)
(br 91
(k 7 11 0xc5454428f3331ce9489f39e2a2528547ce7538911e45aa349f39c5089f579154b5cf7162ab427d42738b3234e78f8674cc73c7d8a21497bd4318eee753c3c132528c146934af25a2d6a2e78f8770c1a5a7ef522ae7538e92544a5828d252b549c74998a2c35334482367e2262f432cc5691b1f14b0d4c88d3165301)
(k 7 12 0x49acc69b1412652d4454b963e24e522960227caf8a84896a4c5ca9312d43602a55f88d2b6a2a64338d62963e89137bd8849ca911cb2926f01a5a4d6625a276e98aab4948ad96c0433a3e14aad53c3d8ae7)))
(br 127
(br 138
(k 7 9 0x404539372d4835ba4c5699272a848ca5e94a66af1a62dca78789729cb7808a73f59216264cc52972cec94a02404e59e894c3d01394fa16b292663a1679daa73128254e62994644ed4fb48c272ca55ae7)
(k 7 12 0x62992a923a386024451743592b515a19eaf3d63a80b045399e3142c5ceb333d521014a5ced30a79893b3d492a52e7ad967515a8c5404cf60c3c67a3a1b4ad29c2a4c1214b648a1ecf98858c44648c16796331998b5324b133c29e7673c3e52e50935b99243ce521e72a64af0e99fa6333588ad43c57c74465428896957adc284afa894d88b258a39472c44326a299abd9efd))
(br 64
(br 115
(k 7 10 0x33c62c74588796299ead19ee50bf72886da4f3010b333e5a19ac5868cfa28911a6cd396530f145368b1162e52b65243c879cab10a7246a217652ad67c245ee9e474ad396761f51d3342448b2be6aad27e8a2835d5454515a45a1272dec6295a2fdcb579b86d0dab31cabf1d2c515ecd1d29484595ec52e859c24e94fab6a715)
(br 103
(k 6 11 0x4a5538aa1254e5aad0ad8a88596b24a2aa70f1019698226a9b8b13068b0f84bd4424af23284cdc21dd35356858d4e1e15357ab4c564bf450896a7c8d25b53608998daa31fa36abd62e5)
(k 7 12 0x1011fa8aa02b331414e8ab955e3f58a4555ac90c90f2ad3f47e95a36b950e22aef3f4e91fac91ea74c3c25d9b01978e519a3a4d372a262e34c80a2a8b0f68aabc2cd5a794fac42263e465098a88aab496a2b1d1428fc3e5243d094a5ea51460ca457926284af94c55d20c944c7c74993152664263e8acddfa24602b7)))
(k 7 9 0xc5324879d2b70ad2a48795ac174856b0443a2ee972b3c33d5a24ccf7285aa2444926b333e0208959c0469b145498acf87b9c628e564862c3ce95b8548a8a52ad60ba43d89745dd2e5678cf19ead19ee50fe498b7ad99f0116e2d6022dd8a67c3dce3b))))))
(br 127
(k 7 10 0x424a93f5627bc945892e2c48aa1ec5739ef5b12573c041ee1deaf33499ce2b462c2462b2439d5aa3856b9d8a49c6439d6a588772c490a2ae762c06774f1ea4a462ab4b30fe4958a7ba02b510172888c05255aac676d7)
(br 139
(k 6 11 0xad64bbc2d4c149880a4d622c5cf1f0c132498ac5de19284ac54b08958a4ce78f86b899ac5df31212749922c5262b5cf1fa9a04809ee4063e47e670d22a4c5ee8088eab54b1129339e3ef1)
(k 7 11 0x35cef88cc5191ce6bc34f110e3c50d4993f3306b880d14b17bced262b6e51224c4a578a42c527e528762951eb51126296223cf1928e147602b315a3c54a23c8e9caa55a86f29466a05621e2891e2c50e6b159cedcf1f07ad4c8f4353e266872021bca58fb9c808b38fa0421ce780a3f450ef4391f73ca6770f)))))))
(br 69
(br 113
(br 173
(br 127
(k 6 8 0x469fa4987eb3eae4850f33cd388ac439542285aa24d622423968b370a56b99f0f88acc3dc4546ac84ded75983fc5491c8441bf47e8fd43c3d4e43c83913210fe8c8d769c553ebd)
(k 7 11 0x1110bd5993ecd18a598539a67b1bc88a429f5eb5c9097a2f5af0725e2a59e4b4928629ce6ecf8483f4f6bd6bc3c10e63b961e3dcc79689f18e7b92c568f7589cc568a70ee539b56262a1e12444ad27ce52f59b230c735e5a21c9f21ea718a5eb5c58b1e5e2c49f0fd5ea9c284395d32d58b1e4713))
(br 181
(br 151
(k 6 10 0xcd10d698ded71af0f0d353a3a2cc6997aa76695f0310f5897a1ae6f5988acdd5eff0ad64866b94895887ea9d7a1927718a64a1cd717aa72bcc7528d50c534d5ac910f3254e6baf62b13)
(k 7 9 0x2bcd71fb1d40c4dd5e4c6064261ecf19e8e843a8cc729e6225aa51624b54a516633789bcc29d47048c66073f50e5244c3f562484fd5ea9e622428892167ac448622b3058c65fa9088cc548cbf52153af448552485fa122bd354b18cabe6eff))
(br 145
(k 7 11 0xc94fab443a120a798a1d9a7f8e94c626b119a848a7438a77f81bc8758b1e26a11132629bc244fb3562335671114a669377f93e44cff3344fdfe5659afd53af4122bd1cab11477eb54de43858b951d678546af073bc3e8cd5090962cdd3eaf)
(k 6 10 0x11d17a4456657c851511d0835ec845e953254f8a53344863aaf057c863acf3fe6f072126b88acddff0f24af302f67ee9929153c4fd988879fab12bc4c5fa8aaf5fe14e4d58ea51ae284b163cfde713))))
(br 121
(br 137
(br 128
(k 6 8 0xa928a94b34639aac113f5b844acd022dcb3868649ac7f31460dad8f2d127598b723ab39f85bd155d0b78ecfe7624eb3305ce0faad18ec12dcb31263fa965af1)
(br 148
(k 7 10 0x8735c6088d52b1c294ce2958e73acc3d51a73adc3f96e3fd6625acd2627fb958eb11ae638b74b862d2cc71ceb7988b7608bdc24a7cb4379cf271ce2466e2848d11a6a9bc48b9e4f4b59a4c11a6a95b0f54873c3d822449da22a539dca23473ab4468e75699456b54468ad2468d9db1e122969339de2a7)
(k 7 11 0x2cce507939d66d51ca325fa1ceb7324bd788e5232c13c5aaa70c1968c114efd6a873adcb319284a9de24ec4b582668a77ea0429d5239c668f2b735e5b0d0a33589f2dc96a7673a94fe1ceb317c3053ed7498a12f4e753bc4588f539c6692293598994254a3d44ca84e72328d1332d60b1ea2c5)))
(br 107
(br 123
(k 5 7 0xa73e4d506acc4a553b141f3254dd3e2872153af44688d5290d4dd7ab3)
(k 7 11 0x1f246adc9da5e928c11b446a44cd9bacc7ea124dd254760635434d26f1938a52b456c24f111140d0d529aac194a9c465227e8a563836b54c9295463f5095383491a6a9b45ba24a503f923374f8b727cd5538a5126a72329f63b064e11ab70c19ba9e06c524206ac854ec11aa96ace5e14a7cadc8e93e3c4c75293d4754ec11e214ec16aace4f01))
(br 119
(k 7 11 0x8ecec8f3546691e6a92743c9099b2363a7ab116e11ea32dc72a1249d2366b1d622dc84ab410698c3d6e24f4b4ed8ea50a152b054f290d55398e2c47c94ac70a53554ec193c0410e4a54aa996831e52a518ef56091d7e90131c6388ec0d6f296684fc9c5bcdc1224bcda87a94c15396f290f66089ba1f4752b1e12c5)
(br 89
(br 155
(k 7 12 0x16548b3c6789173bdc5059a234e748c04163195e9450d2cf88bfc5e92684878b15293dc629ef094743c4fe6297d4a2dcb120688b1449c0488bdd9a27a7ba02a53345e811acf90d952640427b3cf773a464f4b024b2946a4490a954e51c84ca47fc65621e2a5334488d30921319628245261e54f27486033b)
(br 167
(k 7 11 0x6aa5267bd43358a7ba5224696a12c5212cf24684ca5ea33c97c249dbfe336d09498e7fa34c5488ff1e2a586894aa487a4ec1252918d593c25eaa706aa53092a4498cf468e76290d5ea444a55225f29848cf3dde2a510d7ba52cda593d0e784ca67725)
(k 7 11 0x1fe7ec941222a54a2fd2e4b0f24a80cbc9e848a9e322ca3c4d59e9ef4b92848a345b1bcf519b1180c9c2c63208d48adc66b1c42652a3ac431d4a24d22c592824a8d4891936ca47f9ab3d5389129cf1486033b2124b492c0d4a1ef254059a495017a8295e32540435602f593894c9490a4f0114aa79d81fb255894e80cedff43)))
(br 83
(br 161
(k 6 9 0x182870c56798250a06912ae5ea06a51420697ec657a4a5251231981bfc4a4d51aab78fd929ce121b48c992fd21c465315e982697f8c9314c14896948490c054b3b)
(br 155
(k 7 10 0xf528a90bfc28522529212a4c17ac9c628cf938c12f862b3c93b05223146297c4a51a589011eb298e9094fc9d4a484fd17a1b6227a94c2956e5ea0dff4b212908bd3c909244a5648b1304849827eaf5422bac13f4aec258a4c4a512252b2443c7f2326d849fabd0b250b04a73b)
(k 7 10 0x252629298e8ff8c8a586d2c39e52928444e794d2e630f1118086ab05ea26262942912943561235582f5a5c9c4d503848ff206918c9033c61a27ac1425eb231ca879194f5298493d7e903246fd1297c98291c24d73b)))
(k 6 11 0x7fa4ebd1622958a14ac528eb1638b12122c68a7eaf59e2dc4c86d5e93e27c77528cd3058e224c10e693a956ec53dc39c975e89111aa55bb3d0737))))))
(br 129
(br 157
(br 123
(k 5 7 0x111484d5649312632372bbc66a2a324bd3fc8ab5642d7)
(br 83
(k 7 14 0x39c64adc6496e73b149ea8639c368b162ade6e7318a1d273c4c89d14314fd499193a5095b9cf378aa044951d73a3c1b6324654735c548b17ec3ce59e8c919298c4c649622b5cf198abfc5e9920c9579ae324be6d24435d7a6499450cefa3922734988795a72ac46baf456b250e1cab12f4c97f83195a1b5ca913347b19272ac41cdcb1d074a44e559a468d5b9191cb370ca40c4dcf29)
(br 98
(k 6 8 0x599ae7b11d89929779371ded53b9290fd57a047eb55ae930fe2ccf6204599cd1a3f4cd1cd62244899aef50cd24526ef948d744c89bd430652ef6aadc495669ba26e7)
(br 88
(k 7 9 0x24a3f66eb328a84c742ccff0f26e77a26e512a15ebf0b2879cab39b90f394ff1ce5bb5627151ca39566496862fc72ace6e43c3fd661dc9739d12e5898871ca9311d39526b777ca44dd6621c6aadddf47)
(k 7 11 0x11d325251933712e4956e9bacc908cd929219bb5c25cd772c4c1aaaf12ead648bf25d6eef07c9aa8739c74add7e2dd663e4ff354956b8b716e2dd660defd6ba4c5b8b75f8d5294b7599fe6e25cd739cb70d75997e5b9fc8e870a5dca4a47096eff252d56ba4e2715)))))
(br 165
(br 103
(k 5 8 0x3f63b234791d7fa86a708f354a77a9293564ab3)
(br 123
(k 5 8 0x48cdc578835bbbc91881434ff6491972a9c91937a39cab31fed7)
(k 7 12 0x35c7f96e39d67370b373c4c5b9ce11d52b9d1e48d1d2f5fe1febd15a72b248987b4748d395ae2448ea94c914a91a35feb726e2de26e794a9c738e748daa2468ea9dfe4dc91bbe8e19ab329c33566579ff37246ef072a4d131394ac4599de91894a1aa751d2615e6bd1c44dea44ddf2915e899af0d166385de8987ecfc89305aed55b886a4ab314e66cdc94a3a87c4dcec5)))
(br 137
(k 6 9 0x1ce4bdaa29dff3d0224c953bfe620e953c3ce50b372992224c953bfcd597c5412ea77f95751453c3c1dc5991c8958897498c953b965f29)
(k 7 11 0x3bc62a2a67d0c868ef1cec51ae77c547f8e73fcfd8e840b9cff8aa9c53b3e622cca709329d6ed71061aeb73fd4f430d615b1515f1d14e16d26d75bbbe533f0831fe6ac75ea20cff17c7bd3e1a11d7aa1b295f81fb318a9ea8123a879d2ff1452d26487721a7887252ffa1c354e16f1516e2f866a050f291c27ab55df2f))))
(br 105
(br 137
(k 7 10 0x17aff1ff010ee8396eb1162314b1918ad2f4b31ca7eac5fe314a32ccb17387fac49fc056e6b10e3c6762f4c52c5ce25eb7296e716e73cec762f459c0459ac5fe7f02456ee7948b127c429eab72522b62a80b9d0225297929a5b9de2a7)
(br 145
(k 6 8 0xef0f1839dec51fe5f866ca4ff839deb117e2b60e14ac977bdc2deb68385153eef9d8ef163078889f2ddeaa7)
(k 7 12 0x15a5990d5eb5c16eb335cda2cd220c12c68a78a7ddf270bd7ba02ff051e428eb1478c05ce7fc1c3153e498c95396216249d92ef09f5697ad77b87aafcd72627ad6c58bbc5b89f779666bc040e73da28b12dce794a9e1e0ad92ac45b877588b72c6cf010ad2545e94a4aa2456a4d198a8bd7b8b380b5dff3b)))
(br 137
(br 89
(br 128
(k 7 12 0x4553f6a8c7115515cad597a4c43d5239562465aa0991bc979dc55c2ff048cede243d2712d9dcfdeab729625c579c2449bc779d90f1419684cb84a58acbc8ac9eb656d4b0ff3562a235e248cecd61032f0896ac54f1538c74544662b37161a986395278d042fc5491b5836cf486d1491adc9c96961938c7514919bd2d26e7)
(br 138
(k 6 10 0x1ac539ec26e9fbf63a1fad56b9ca931374fe3a6b90a122f15eadc49a3a4ecbd8786aced3d6b8509267f1319db85caff1262de53cec5393d49dee3a18b5b29e1e14a49c9c49c646393d6ab85cae7)
(k 7 9 0x70bf4e511d4696e43d7af10f16b8f18789372b54879ca3f4e56aac47f8f15b8e543dce0a773c3c7f9cee5588e71522cf4b78c742bed52dde2d71fe51448d6d4b73b9527290bd5b9274b5ce28cc718efd8e84edeab7182788d553b9e1ec5)))
(br 128
(k 5 8 0x4494af1454839af5325a728c51128aadde33b14a9f8a518f157286294ac914ab778cbc3ea1ae7)
(br 138
(k 7 10 0xb58bf49b5463c8cad95e49adc325024ec93638d724531465aafd16e2b4b7408b70fd4298a568fab163ba41ae935f89da1c9f24d8a1fa93a4c53b159227cc924c8390f439fc84992a75e8af0bf49a443fa94d75bbc43e99a1f57a56852ba63a1fca7878b12fdcae7)
(k 7 11 0xd746adc84af45eb243255235cc97e869224c978893325cad525a325fa72ac439592246f15e8bd738cd2456e3a4e7474c91cf0f24673b9562394a51ce84856b5de22fce772cc50749ca42dd8e6a91d0d584c3dea0b184b1dd2087d6d62c721e225ae43c5bb5eb6d57e893a5a1ae469f13e9190710e53c8d7a5296f0f131225265bb5c438936b94e4c52d86b25e2c5))))
(k 7 14 0x51c5295b7ac3cde2b6f55bb1411a5498a6a9bcb77a9093d64a8385b8b7879cb5b7fac48e8a58786ac3dfe1d278a94a7bd48790f5e9eaff5ba9c2c4e53d9473956ef715e51d3fb68ff2bc7eaf451de284bd54e3c4e53f42f8af72bdc48891b2bfe6e25a9a8965964e3c4d557c1e96086c9dd2a542429e4e5bbd41a48d2c4be72bdc469227290f2457a43c917abfeb6cf))))))
(br 61
(br 113
(br 157
(br 91
(br 82
(k 7 11 0xa32024065a8524459e02b52baf111d728ada6e25ddee53e8d73965a3952d4fe03291a647d3f7896a4fd03489030fb1f72ba46992e5353d489132467d4b53e4a5230fb1f7284b8ee3ec7d038ec242da464b85b25d039e90196881cf52d9488fa449f13d91a3ee5ae82563ee54051aa9)
(br 107
(k 6 10 0xd30f255da75d0912f45192a8569cfc8a91934dfa2d44896cd390bfcae8a1256420e94a96c5192ad39fc7c5096a2d4e551922234952c439632850f272a444294e509254aad4b6284de255a703)
(br 72
(k 6 10 0x9fd15471f1df0312116a62c64b23244f52554a03291a71942bfc8181bcfb019f9013c87d3250169c4c4f9aa3e83eb94d50fa59a355227c81a8d8a3bd4248d1347d2b09)
(k 7 10 0x214712348ea24539dea11264b8fd2d4854f8c927a98b9542ff24681913808a125cc521295146bd649310a17783ccc54e4ac25ca8708cad48ca1490b24549155ac042c8a942b95fe2a4b50fd519515ac7496885698859fc06261468d192728977f8e581cdd1310a16d5240d2eef0854f88ec7dca47d92246e546a56127d))))
(br 89
(k 7 11 0x63b3496a9421296a7ea563c8c5292263c7c8e92229d3772c0c5e91507f80cb4e5529192f50166c1c4254a4c9154f871404a8a12484b5244a972cdcee404fd3960e13e80929485ca731217296d4eff23220f2d4691f1424f7e88fc54fe519514b53f14b1f115485ca3f48d9fbfcb63548ea4a8d0de6abf46a8cd58c660623ea525a90ac5a6d7)
(br 83
(k 7 12 0x1b4c7848ef235ca3fd527e87910a31cfd3ca7c1267977c74d726a0b64bcc5de13398c4552e51257b8979fc059ab11aa809e64f992728f327ac934890ac47bb243f4ff9f9eed540dae11a729157bcd48aa3b515290123a3ddae80ac59ab50b5529031fa799ee81ad5ae3dc3cc747bb5d9abd)
(br 99
(k 7 10 0x9ba4acd09723646a52462526d2127d4b54ac91ae3e48ea4a35e32f34f82e9f43892d40e4a8f52ad423447a544a8c93e8c943c7c64c0e122a4929e72d1dee511a6291d81a3f095292120e91aa29a98b2d6b90324af31e672bbd9ab1)
(br 81
(k 7 11 0x2264252147deec915d3b8779fbcc6a87d6689f1a689152775293f0d28ca7c1de5e22a96c4cf74fb24afb55aeb5083a7c1b592878987993ec58487d234d30649b4eea91e640e12c55284b8f3404e53bc4d0341d9a1ca66cfc4d60e314d31dc629a69f89cb52118b036bac4819134f91f1fa9f9a7133b90e10ec927e9125a3e8f12458a9f8388ab15eebd)
(k 7 11 0x3e90947cdac913d4b5926b8d7090b5dfecd3b8c5242d74aac43dcff44d924847291d2272d248c590b4c908891fe899dda6cd07766bf5623f47ea147f1fa7ba4448d1519a4898a6bc95ee55c88b5e26d35e864d5c2427d64aceff131405253b9014951ef70f272915485257b93526efd3151921883a7a98c5519b18c9232ff12dab8b11d67f1369b5d6a9f))))))
(br 173
(br 94
(k 7 11 0x25af31a70f0d3428f248de21a69f0f2a7878b514e5bbc59229de620ea313ed32dd23131222ccef87843e628cbbd3e09a44acde6cd27e0b6f734d0f12d469a7235987f3142d4919ea4689b4d3e4fd6ed7)
(br 150
(k 7 11 0x3cc5996e63c8c77c3c3f56251d662c458b1cb391c243158e18a9f5a87f2a48d3156610f69c0459838a4ac72cd5262bcd62cd11a1fc42b4d4a13f2f0c54fc8c4fa46f35a8a334cf341d0f0c74683996a9f628b327da7235896ed71e61a53e0ee83a7c970c534d3ed75a835e7e3ba8c5498a69a7d621f40b28552842aa4fb010b3a7eb53eb249795f9fb5d6f13)
(br 136
(k 7 11 0x33491c2458cd3a28d3235ca34cd7909fa495130da62cdd23848a98f33ba8c879ae2a5caa71524858a1dda69f66ac4849fa39642234a9a28f79782a54a669aef79184cbf46694784aa4295aed387acc729ae3f5211fa485cb370c910d72aa4ee4347d4fccdfe3f626b7)
(br 80
(k 7 11 0xd719e434cd4f9fc0facf7f99aa919a3fc53b35fa21e91884bcce551b35deb1115485096692f226f35190967b147ea32908cd0b6ff35e5e234a93f61e244cd19a48a34a991acc6b807554cc5cb2327f19233151221f5926b87d72c85fe4cd511926bcfe26b7)
(k 7 11 0x14e3f8ff5483fcee6ba7da6b527a7e99a449232a54e21e919a69f3e891b4daeb12466b898858c84fac90e591a42a925e9ba7f19101528d320d53297f83ea03514fc80b4e26b7121669ae8384fe322ccb78a8b719c398d2489e64284cdc5987d2456e0fa6badda72f7f835e4a2de633f16e14e5b97d5e2693)))))
(br 91
(k 7 12 0x47c2d54a4bc749b90d50bfc35d1d8689135e320eea535c4297ca73be6227a3961aff0b55293d48c765e20c729231d27a98bfe6612f1d1de4ac24d78fc0c778a8b5dfa2f442d5d1f34e2a4de123f50134e5a1a6bd25a4297a2d4fa48b2496c06661932f15164cce0713)
(k 7 13 0x638c78ea1225daf1f23f030d707735d6ac911d5287721e2644d9a3dd0f6bac41dcf75299a8989122652a0cc943af54620640d9a4c61eb110f669aebd5386bbdc31ca752c0d672f10364889c0c77588d5193031fa43d33484fd8889fc6466aa4fd81ac54e4849b9a7111ae538a529e5f0359bfc20e064dc9bac4b508d909fa5aa9cb37f843a8c54496b24e5588c93956a970bd43a9e26cf))))
(br 121
(br 157
(br 83
(k 7 12 0x852a4314d23d58eb5046c856a2ccc74755256519232c97e9546395d7f90f0ff8cc0d6a14d5a91aff1eac79082a662ff7e9e4628694056a2028fad54a3f4479026aad5aef7242528a521ed59e87aa64aea42d50bf77a94da354a58e8811ea731de485aed55eb044a4c96a9fe18eef52b942aaa69b6325764a7b852a3477c765217a8f1825f9ce7a10eae9826d1fc399aaa30f246b1d8b09)
(br 89
(k 7 10 0x2a41530992a32c735c738f13f5af1f0fe0a58fa14a93b8d548494b35ae2a48ca347aa4a8cd1d8eb11821832107c9fd4b2d9b85b3552d0932251a294fef16b846a4478a95cf011093f87eaa4914dcee2d4917384894a06d46a949184c9484c658ec5)
(br 95
(br 88
(k 6 9 0xf716ad711e2d4a9948c96aa1c7a94a6ba2608f54a94d73b890a3b011a654c7d139f9213950977a5c9f9254656a23298d4642152f5969ca3bd4731612c7)
(k 7 11 0xd7284b51dea51df1309134cee485ae4fc4fce53c54aa934d131f1ae668d59f96a21ccd5495111fa2a5278cfc11e78cfdaf2d0fe399e2c152c04808a9928ada963ef71094899a3340da8794b04788773de12911236087f48e12c75296a13f52bc499932c75483c4d5ae9dc84b1c1ef096a92563cfd46c5))
(k 7 9 0x2a46bac42d45e96af719a5aac444d19489195ab15ae9f07e9e2c528a6a9e2bd3b8bd27e4fceeb13162620634e52cd1e22327d225aab56ba8c7787a99a84d1c8cb5c51e124b926ef5883356227d6ad7096c8c9354bbd8ac7))))
(br 165
(br 137
(k 7 10 0x25ab52c44b56a4b582c513f808439aed54a5621de3fa1c50a5ad762a8c7383f95329588e71532d80888a4c78b9d8ab32124c5e28087f92664bc4d59e8e73c446a7b0994a9c212a32a4fa192b1304a92ce524c4628912d4fa80cdc3ea5b294081dd223ea4c9ba5a4c67f596a85896a9729dfecf)
(br 107
(k 7 11 0x1290f74a5672505a983194f8424b58cac48cbdc59ca49485a982a728e32c581cdc908b58c91934cef948b12f45997a5ac342856a5ec65ee3bc59a36021229f252639e286a8d8b2f27a51e4a34eb67789f0d64b6b6a36288ca7cb37b8c1484f111a62c254f23)
(br 119
(k 5 10 0x2c41232965240b35623558aa314a2958a19af558b1c4a5822532f8490918e485aac121deaa7)
(br 89
(k 7 11 0x3555325031d22cf92c3c3dd526287baa4a30ee7b9ce911ee97c66120ef2931c7bc35016692131c62c3454c3c53c8deb5b1261627baa4969e2c54754a0c548a24f78490125a81a22c524a88bdd9b3718a678f718a7ba46124a4969e284b1492bdd4a18e4b5034466ec5094cbe4af76692518ae718a67b1c4f58284a9deb4f)
(k 7 10 0x9f12eb507762a8c54b1c2c58e8f18a8c85ac651140c8698a2d50d508952d4c5888b526ec5819a5fe39d0318e8d2127fcd40db0d60b154a31c629670f2c7a8ad4a78c52d5517f90d43aa4314a98e95b9190d1533790b0453d7a62c25eaa7)))))
(br 137
(k 7 10 0x1f652e71ca3c6a2fd0ff47e821fb1f33e62234436a2a9182ef94c3c6a8a7cd43e91b454f65309146628a91525ac04b11aec54f89aa34a93143f5358fb5d672d07f9aab32fca33b8a32fd0e33d2e11b012c4518f15fb15af3f)
(br 143
(k 7 10 0xef34c47aa4c53c477cb4779a662af418a77518c52a4732526aa1d7e314ef10d54d442a4ee77b054e234869aaa91cec559bd45187eb54f125c5898aa33b8970d543afe7e3f453b05de484f11321fc8d78d447884c913316abf566d7)
(br 145
(k 7 10 0xd34fb5cbf0d7789fe444ea44acc305fe6b86d3f48d2f61215277ccd097aa9c35c94b34638a72ccdb099285ec26322a5ea19ae577ac43fccd3d66627cbda885e9eb3717b35848c71eeb33bc2d53e2d4b163b5e5ac5)
(br 135
(k 6 10 0x27b09222ff0c19ebd429cb37f85f91e59d1e1266846d44a97a88499b2977ac4142ff3d54e3d566cf)
(k 7 11 0x27ca2a42a7232909424fd2151622b317e6689289f88818e8da8c85eaa77fccc519ae3154e2848735cc55f8a34a46ba041fd422dbfd662cca733c2d97eb11065fa5ac5638d74cc2cd9a315af2d868cd26e21d8f0917e9b8a78685fa1d8ef51fa2c433562c7778b169b5c2c5ae11af5538a13d566ff908b13149121c8115d62b1c1eea159bfe332f)))))))
(br 105
(br 157
(br 89
(k 6 8 0x7fb9cb716e6b89980a247f842bfd6e3fdaeb1262629253fd622c50f80d1c4f913529033fd1358a024a4f13fdae7f0b1225293c56e14a48b143949178a25cf1f)
(k 7 11 0x5b95e8116ef123c24a56e3e9119a70c05eebf05abdd1e56e5278862ad449a02b71017284fc059ab17fb5c6295224c5fbdc4f8bd24d2ec55295e1aeaf1ca6ba5c4f94519b294ba0562ef080add1225c74add620774bac43052ec50e535d5e51a241ae9957946404d74b86ba256e6594872ac501314588c54f8b15bb5dfe2dc5b97e7f1922033f5ba246bb15e313))
(br 165
(br 127
(k 5 6 0xb52dc8ca02b1121578f5202af629112bd630716a57857b944fbf56239c9f2bd8b13)
(k 7 12 0x62c0ca7923ad92f51e4a80bdc59a328689f2ce4681b5c978bd078b5d5ec515eb191bbc2c5ae1aeb315e3f4f15eb144b95eb191892a451d405cf0711e23d5e6b862a946bac458a8c7b9aeb31deaf91877a5cb32bc2c4a377b5e5e1e3251e2955b8a528c294beb705f48a4a38602b373c7c4a5621aef16286bbc4b15b8c516a608f159c05cf13))
(br 173
(k 7 11 0x77cbcb723ee711158bfc6b8b32de3e0f559a4459a7c77b244797e5e89f5a8ff3c566d77b8485ea8493e27daebd1fe6bb258a1eeb31ca8499a6ba046b8cd35ddf293fd63231015b9ce35c62963232dc5196e59b9e520b573c04c5868bd146528bd3153e59b9c27f1f6b89180adde20cd3bac44a60258adc1f4cd35d6235d8a9f08aa24c573acdff13)
(k 6 9 0x49a0cef18a589ee53d0d97acc39c58bfc739fe83838a2abddf33080b9e5a94873a8c599fc3be527fac4a89ae64b165e21a78a1c9715eff0eee72de6713))))
(br 129
(br 89
(br 157
(k 7 11 0x912a4c712272adc488b736b5c7096e16e6aa8496a94fe35c16c6f6bc4c304791b4af6bcdd2715113878c78e83fcddca22a234b796a14cd07f898949fe6ee51421fd264c9e5aeb126e31ce78e9372dc9bb1ce748b148494a7a8af8c8f548c6096a54b9e3a3d494c4e1e194669825aca44c8c136bfc46b1dae06d98bfc2662b3706546ca5caa7)
(br 165
(k 7 11 0x679ef4f35c43c9799e73c769e4f519434385cb1f57894adc9498f236ba9c679ce33e1e39cf733e9e19e5ba442958e5bc763e2ddaf250b7b0806d46b5d2719a68cd424af38420522f70e1539ee58b965e29cf7315cf3715f9ea528f872ca4d56786ab3cc51ca48ca5cf13)
(k 6 10 0x435190e524453ad6322dd196bca416e73b14cf418833951d0a35bb5d4f3127a8a863a535514f63c75ea33cf7106a786cbca38d753c7c0b77f9cf510e7a2b965f13)))
(br 81
(br 157
(k 6 9 0x192c74dc8c8c723292b558a35449cde2a19a72ac4c52d65231cd535b5c648e53262a39c5bc3cd732458b9652454324e53b9aeb1192729aea7408b11af15315ab13)
(br 165
(k 7 10 0x19273c349799ec7192728e5578a3b1507370b7448e55898a3d472abd4e33caf35c7c4a57a5b8af42498a13476282bdaac548a1e2c5caef26e2c4639aac5919294dc4dd4e835bb5c99a3e5a531949334a6be21e72a9dce3945b9ce3954e8116e73b559f13)
(k 6 10 0x4fd2f0b79fb5c4fd335b85bb948131e5eef1ae3bca735ee615f2f15ecf35c7c5e9926796e1629729c3954ecf0cf5e96ae70c94ce8ab740874adc67b9c67b961a4f45b93d73ccdab13)))
(br 137
(k 7 10 0x73aa4358c573abc678c52d4c1738fd7fa9c57ce723230652ffa58979dadc1032f5399e4dd293550d5bb2425ce75a90d39d5e2bc2d4e757a0415329a5bfd4ee522a408af394c1949aa1fb4b4ed375b8c53044f529a5addfed7)
(k 7 11 0x1314363b4b23a64cec48993370a7978a7b5c7c9f929262508fd3968f1fa5870b14988af8cc542eca676d70ff25ce78e9920b52a4e1a5b3c15270a9e96af8f93b2bdde25c31d291930d3fd4f4b0c74b8c725d621df291ded557cedae6b05396eaf779ae3fc3fe32629fa5bb5c53511a38b716e62abe5e2d462a32af252b77fcde9683))))
(br 89
(br 137
(br 165
(k 7 13 0x101202204d5538409aafd3c5010d553a0ee51e24f5fad749cec628fd0af35daaf153c8c6290f7a862a049e8d78fb55fa089528a56b9231f315e2b71ea7e9ca1fb0f405021c2fd15e70b95aacf094a4cc533cf18e8a726acf87825ae16ab3c5ad11549c31f1522451b297288fa52f10c59488954cb602e7)
(br 81
(k 7 9 0x404e535c53b3c7a867cde5a4de3eb722a515517293780b9c2c5ae738b135cb70e544b9e3e43cd73946ba028127e849cad553cec25278a1b0f4fd6e25278adc9fb54b16b85399f0f2a22265b0119e53b95cf5b)
(br 45
(k 7 11 0x3f5010b132b94d711553bfc29c968a123491a2cddcacf0315275d53e2a24e5aa889bc04809caa715248b3e8ae70ff448a9588916787fc3c9fa228fb954e48c2c67e88bfdae25b0143c9ea8ae573d6c2c4425e2729fc939b90115294b94879ca6521e385cad55385463e8931432909395aaa7738810e552962ff1ca1e4897eb5449bc5af3b)
(k 7 12 0x7f9aa16f01314948e58f83fca51f80d15e233d1f11f8e867abc9172d141e467abc7fa463a729af517e878b5c949e21faa96ab961235ce526e931226b8b778af47e8b778c7c5b87f6bcec4291d5a9374d5295a4cf39522e78a847e4a3fe5e60d047a9cf3d0e53fcee1f7b))))
(k 7 13 0x2dd371527e9c214af15bc7c10a54bd68e3d4e53f63e35c74b944a4ff6b98e1caa53d492b356e549fb0fadac44b60ec50e93d51f41e1e27cd71ae35ccd608a93f6130fad8e93f4cd3d4afa5ed70e1a895f07a5a9c2bccd4f925489ca8f892a04f16b8f52f4f92123159a7f8c57aa7c84919668733c5eb471c27fb944dcff3c51a244b570b5eb6f7))
(br 120
(k 7 10 0x39caf04994ea973b94bf0937eb24848ef1dd07499510f284c3cc953af43ba1e80909126809ddae1af014f852c061a2b6a5c7c9329ddeb725a4b6468093b48c3c95e84addae0d25e95e8f92653d4d92c5)
(br 106
(k 6 9 0x464314b796a12f523e438e52773f5390923a47c48b15933f5b91f27f1513b9fb15aefd24627ea927efd18b2d079b5c556eef19e2de2a868e12fdcae7)
(br 134
(k 4 7 0x67c3c47d295b8a967ba487b9c2fdcee5)
(k 7 13 0x4b5154248093ee70d796a1214ab71924fb162ae919e878c56b8d764bf467962e522a848cd2a4ee25ae9a98b1728b777ca46ba02404ee33cb14f91f13f154066a17e891cea733c334eeb1728cf9f8af21e4f99272ac491a5e43c913256e73c7c578b7749de73c543f5922c5cacf0b72d5cf01a28e74d4738b13bb945e9095bbbe522d47eb243bc77499094554ebd0fd3b94e425aeb117a2bce153b3ea681)))))))))
(br 157
(br 53
(br 113
(br 91
(br 75
(k 6 10 0xb3a2f2d5891a4747e90196a34fb1323e23e7d4aa2611a8e9f47377c24809174391744c94a4301465312f842a12d527cfaff2428f8e55888098c72bbdaa44c394eaef8e9233fc8ec4d3eaf)
(k 7 12 0x12d3dcaf4246bacc96a43310af4c87d35d464f86ba8d1b3f1de8a828d624c91a6d24a1aea389a267e59d7c848fa5788ca4c956b8ef0d7499325f988994048ea562a1caff146d75996c778a38990e2644fad5ae47c8fcfc4fc555e6f0969ca84ac446aa50e2d53e1331d03ca54a21fb2544a7d5f23))
(br 79
(br 75
(k 6 12 0xf957c8d154451d2127f95f3d11a5ac64648f93260e2be32951154651d83a2e485ff01246ef15a55c54cfd6a2d4fd0f2cd11d579ae66d75622b59313)
(k 7 10 0x19a488e7071fe8b91d8392d4864a22e83a8caf8088aa7ea389844c4c8a889a8e5b07af91c2b58e2ccbd3f8cd15183a2ad75a8f92f52235cf71195a8bd489fb07579171154895e4059b07519bc5484a886d75a8bd2cd2231489245132547bbbc778ef4483cbf4b54a8f9488f43dcd73c9195a9c55f23))
(br 87
(k 6 14 0x21cff47441d9b0106f838ff4bb9431526d712e115475193fd0747ce2809de9749877a5d0ed5037c1c875689321c5153f839f26f4883f49137a4daebd)
(k 7 10 0x9135ca910ead0de41d2619a6ba4c8ca3e39626874bac43dcd79f8b16392e19258b5cc719a5696a22ecd58a5d262f4b10f941d7a9117a45d0758b34dea30569ca977f8589333d1624cc65ae0cd519bc37a4c6a88cbfd621ae66ac46b9fed549a5ce21bc3cd468d2446b8c70da3cb5d9a48a4e4a245173cc485626abfe02b3))))
(br 89
(br 121
(k 7 12 0x1bcbf07fa356e5b1097aa3289a5c4856e4c8892d4fd408f535daa12e73a4449b5de31f0cd10992a266594909152f511990b5daa46466c95136388d2dc5ba4c9f2324fe26977fac46696a78851bd5aa2a47f7f8790cd51a358e49ce731d22c510309395246b563f2118b097a84bbf46aad44b96ac16b8729027fa649f48a9c968d70f29178927485aa3c435427ece8d2dc85ff01)
(br 137
(k 7 13 0xf14a51509f789fe5b98e6ab143ca12b12124b58ae71ce1cf29408932dce7638fd0a344b9daa2dd1518e5ba4de31d1d217a4fc54c70798ab55fa1fa9314649adde2d71fe1fe99235ce22a9f129a5a4daa35449b1c98a52ff58b944b5ce1ce2dc55fe1fe48a343f946b778893234b752c2d8a373c55ab01)
(k 7 11 0x47d2508d2451d5e96e28c5b9fe976a8d512e48bfd3ec51ea83a522dc9f6a872a5c9f7fac435dfea717a588b17f8c5384d506bca632711228e9ca2528d385aea7048b5e5325498243438ca9c62c95cf03)))
(br 81
(br 121
(k 7 12 0x18a912a284bd4316120f74889162c24cd9284a612a70b735646c57a8f533602bf0976685ea447cb34ee071669ea3346d80d142c4a0add9b299fc7c3c4c74b8c79a8c79fc4c206b5335624f825d625bb34b594866ac4c5639233e48ca4b031fa8cc85aa16f1f404c50ee4fbdde2d7)
(k 7 10 0xe52f48bb2480adc8ab9c3d5261bcc97296e47501395cf2902be026badeba1924756e894045b992c58bbc4738e7808b722afd6b86ba7ce77290131439c9f5898a5ba262ed50c95494e2dd8a1264b8e946c74c935c70b9562c7286898de50c8e9ca17b1931592bf0c78e86abf592355cb1318e6485b25d623e5156ab5d262fc40a9c98870c74e58ac4dcf03))
(br 121
(k 7 9 0xa9036b1d62d710331cda60a9c6f078c7c77cc4c15b8c1162549f260ca58e5b0b13699a112b1428d517cf91aaa1488891eef95a8d5284465aaa760afc8ca02424f517aff5387ecc50112160c65ae101909018eb5450952424e55896f29778ff3c45ab1e2629cb71ee2dc7390ca4f114e77b563e97)
(k 7 9 0x3bc37a52325aad70ff8985eca4d577a5c649de548ef09777b244bb5d62c7058b5ce57fa524c4c1a5839ca442982c715a7289948529465aeff4ba9c7c9ca354a71ae72ac4e229c6bac51a3d58a3dc648c9395632931c394f7a6b55debf)))))
(br 45
(br 113
(br 91
(br 142
(k 7 11 0x25c59a345192a4b9f44a9262548d51b5c4aa2a4b83ea6646af1295694653a468a92123f1548c2aa615194e4c51f49cfcda1273f394bac2462a8c954b94540c8fa072927f193a446838a355b0959a4447d0394846b94f12c25862e917484b94663a348fa068ba4612a5)
(br 106
(k 5 8 0x404e512ec9094c7d5a8091923254c7dcaaf12e5699229c9572c248fa0640d461e566d7)
(br 88
(k 7 11 0x80ad4fd24690a62e52427e93172a1c59992809f41c4a7369661ca569c52e25d0e48c79accfb0913f48dcaaf098cfdca45c43c8e5a093989b44992a7d90b5c5a8872028d72846b95d24055212eff11a3894e4ab944bab612a5)
(k 7 9 0xe523eaf1024a8f2d72428aa3e34ce58ca4464a0216721133157293f57856c848bc54b31273f6b88ab9501202a91cae952cbc94a322ce024a459c05ca1fa2a49990acde648c4a95a9715a3e87129c9fc9522b38493f2a29fa5ab36b85aa5a47dca591e680aa43c5ae4a5cae91e67289fc7d1756c254a8d))))
(br 73
(br 89
(k 6 9 0x35c6386ac55214fdaf1f23a7287ecb4589e4e56bc0c48602485ca3cce54b88aa42790d58aa42e56bbfc35d124056b17)
(k 7 12 0x818c94fd1f1cb034b9ee32503206b16b82f8f95688f8eaf48095a72ac42a4d3112c52f91ec919218a8958b5e2ea31522a479212909b4cd5881e63b030a572c4cff5a8f71ae795ea9c8f8ff53862bfc56c7d2e395ee3dd1f23f3f6babc6493f3e4849ca6ba5d6223a648a8a6a62c4de72d1e7093954ac7))
(br 67
(k 6 11 0x2025e992a720272abc6b9924055ed318a22ec540433662e509788bcc6698ad71ae809caa5588ad5e85eb4c56aa48f957898b18bb1592a3)
(k 7 12 0x294971621fc8f52acc5e89731cd75883948d5696297069ab4c5648ad3248a9f23154b1d5e8cd1d284a9562a31ae6697a424a8c74968b53c6a2d72a30152ace2e6f0bd53852c0434a5e6a962e5578bd243011aa25d62e516252b5d66ff15a4c54a588b1478294b14b8fc6496a5e98a6f518334a514a91b39dc669fe9713f23d2f52b1c4697a90a5a9fb5d66f3))))
(br 105
(br 89
(k 7 12 0xd70ee4fac443dcec50993b8813c53e47c042c5fe1624cc045898a19aff80a7e4e1e29f6b87fac56e27c27e02890ee4fac41e61ec573d6c4488b9dd62132b15b8468914c9dc529128f73c7c3e4ff3c47fb5d4a22680c5c7fb5d3e2029f2456e7f1ce12948adc9f398a527d1ea7)
(br 83
(k 6 9 0x2dc80a1cada4c1df3d24f01aa891cf5d22dce78f95b0cd5899287162b716e4cb9e527305486d4a9f2c943899234a573860c3c2b4b564c8d3e8f)
(br 71
(k 6 10 0xc92b4a516a609de9f1fc5195e2f53e890649dcf735cde3ccd73250e738ff192f711260bbd3ec510e7b9033fdae93)
(k 7 11 0x2c4af12311b2958adc17af143840ac4ee1293fd62775783f662ff4053f1310e4987ca628098a7ba047b844b258af14fbbc57887518ef15a3b4984a926b11ee4a9122258a9f7f80fe629eec94fab413e8964926af0fe47cad49adde2d71467983c5327f2c56e29452ac456d2544d4a7f43878c5c8f962b735c1e2d779d6d26bf))))
(br 89
(br 121
(br 143
(k 6 7 0x2c4931ce485ea2c5ae2dd9a651823c5ae09394add9b410c54c8891cec51fd4a2524fde2c51fd6e1e4e520472bc52691)
(k 7 12 0x2269b9fe970898e28d528e526446bfcfa66b1c6692260b5c4953746adc8492d395aa12f097f8970991b51a25d5225d6f5b0b78e9fc25d9a2650a548972a4b736a4e52b113e4651e4fd0fad846b1c84cdd273f846522b70a592a26c749b143567e9785ab5ca8a5acda08f14883352727097ad8fe25c668fab72a2d749c85ff01))
(br 137
(br 73
(k 6 9 0x1171fa7894e204f18b8d52a2e163c746a9e3011fe3fcd5538d52c4e163b9474898a52ff22a96a964667ed572846b55e2355fad7)
(k 7 11 0x3f4f1314569aeb1404638c55e87aa5cd731d626f1125886baf472ac52e162d71626a94b01162e53f9011ab0f1aae553bfc5891d43d8a1dc978084b60289202234a9879cab1316b61623c5127711262962978f8235ca653554ee71fa3fcd57088115ed511a1e491335c289808811e4851c35b588892055b6283a5099b8f1355af151ab0122e3a5099bb14fe3143f87f2162a653554e9f))
(k 7 10 0x74c3cd73793e3a4991e52d3956eb10e1378d56286b9bd622447e9cab15bc7c5b874c3cd718a9f7fa9c295ce5b89962852b9d1e4dc58b5c8a89162adcfe4552924a9bab47aa4b1d16ee50d50e9af8db378a891304e594b5d2621e72bfca51fe1b5ae8e9ca930fe11a3cb5ce5499151cb2932872a1473a3a9139add4f03)))
(br 81
(br 137
(k 7 12 0x6487999247dae876aad4bf22e23e8763874cb4fd0994fd6c21d527ec7c39e53333b9153cce56bac41624697ec73793e22ef1192d511f56b1c3f58e6a9e2d743b143558a3c52e3c62e3c4848e172a5c315e6649cac75f881ca439562c71fa72b547e98af16ba4c5e99243935738c93958e0e544a4c1aefd9f86d72a1daaa7)
(k 7 10 0x29c569ee1cab753cdc5b9ee26f151cb290f2c549b5c6491d326127291d478c52c479395ae394d77b864a1c849ee72a4c8aadd4f43202475627b95d40c84aba9f6283558a2b6871ca6694ab7589de3e11d5ba4c890c73493f8e9096ab157e2327ca024fe529311d314f1a8a7f1f3dc2dd21588b52c5ee5753f62d6daef3))
(br 121
(k 6 10 0x4897c9718a56cc547b1c569210f24a58ecd5886d5b8b72027ba7d82d723a1de7d5a897304f92dc66bbc305aac55092f3145463a8fbe54a354f72143ea5a7bad42f52e2f50b0921252b9562bf)
(k 7 11 0x7e9c28ca6ea70d560a128e99272afc4255a64a3a72bbc9b8e53067a14f191fa7c9d3378a85d94b5c60a2a07958c54c16b8d71aa8e8ef64c248e8d56bb046bbdc35d62e55f89e8e594c646bc84569924a4ff6b9cb150b739c754f43096aa2b16b8589aae55f879304e50796b9ca650c16bb1d4f13))))))
(br 89
(br 113
(k 7 12 0x428f2489463993f0740c40d26117969fa84d8d033b88ba7c3c4914262e81adce73714a334d728cb78f83e65b254560e2d45298e5a99b6319a7328e2e29451ade066f14a3793f230b78f8b724a80a7e2ed3)
(br 73
(k 7 12 0x16a851e40c6c71c2657e9e29713d7e8a8bf494bc63a4a5ca3c6034b10a549225a8949b4a996a123c880d9d4f4dc2fc4e9618e915f91940480a5313089356427e872a45e31f4bbcc495376286d25c48cde5225c42cdc2466e6ab145b9ae44d2e244b59bca4bf03)
(br 83
(k 6 10 0x44cd31a69116a699cc69adc4088114a738f8949228a98284a04d589b9c2c58e6a8fd305094085492329122810c560952d5054a3652c73b8a53d473c251ef3)
(br 98
(k 6 10 0x234993b91f03070b9d2e25d3f1311ef313e7390f79d6c4f82fbd4e74b9170f248946f340d1e16f0339ce7470fd0794255af137878a5d6e3044bb4dce11e792a49128de71f)
(br 88
(k 6 11 0x24a14a6d2666e47c0c80c3c738814fc4c6b98e4f8e7132970e731cdea3898f52c67723de75b2464de061ea5f1528499a8f79d1c7c9ca41dfa424d35b8e50e1294dad3738852a48f08f66a5de71f)
(k 7 10 0x354b71a6e73cc9ea0e2dc1be07479bab60cd4b9be26086771bc78a1e39e26d311e518f13552ef380854b54a5132528d33e48e9aefd5e9bc399aa3548d78adc43cee20452bc5a6e70d53c4ee204d511af1102789aafd4b8cd3c4fd47bce3e89))))))
(br 105
(br 113
(k 7 9 0x17a62a1c91992a71923e4f75e85ec5d0ea306497a5f8b95e53a4c9898a3991548c77cc5257b8a5314529f2b51de92af62e2951735e269f12247d262b51329c3e9262b4a74897e622d449ab43ea662a2c489ad44faf46ba351227f130739fc7c8e93e2251b1740d4ab7)
(br 137
(k 6 9 0x22447d2e73ac4a70b12dc3951256b9d2e1b4912054e35cb739d4729035ca52363eb74481e55a9728c9f628bd0996badcfef1)
(k 7 10 0x24c22e930894b9271f80afc8f836a4e520c18fa4de2d708fb14f72c52e4f85697a5fbc44b8ed26ef11f4990e4a487c04879df311cf1f408ef1e65b9cf1f39a9c1ce0225ca720273778a329c57852b9d4e738f8f32ced70b730602294b70cd9fb9d4f1f14e3cd2e43bbe522943f9eed714a184891123fb153eef0ef4b91751c7de253)))
(br 113
(br 81
(k 7 11 0x8aa4af710e3e64b030e543c4c1fd3e2c496af50f072063cd17084a351d8ba06b720e9f398c92f4f32dc89a0e7ba129f3fcdc3e88b9f60225b07388c740cbe45d0726e89a8445d075e9151ca84a956e41d627da28244ad162269f53f07af89f22ec522a849f5ee10125b254fc1c62c5d1e6f)
(k 7 10 0xb11e62c4c59286f48ddea516a7c9624dd253154a48c26a860e9f077a86121bd3752adc32472ad60e2f4f3122c927eb591a9c7ca0e264808a58ea256e18b074f8a518a9f91abc819075e90715f6316e57c0e6e93))
(br 81
(br 137
(br 83
(k 6 10 0x395126321c2f4b531915a9843af612192589ce6372a7e811e662aa611a4098c739b5ca21e7ed5126c7)
(k 7 13 0x192738d76aa1cbf22e9fa661e3174fe3eb70876b85bcb4792a4e53542a6a210a54d6d33968f211a7ea1dcac72fac41e52e1e4be23446bc4c7379090c98b91f6bbc46bb1c87b550ec5073afd4a213155e8d71ae80c5d6e0e558b5c11572a25cebf408315ae4257e890e573c55aa7f0b73c496cdcbe394d70c5449ca1935320262c5de25f4b87987d112c578cb479c247898e6ab957e93))
(k 7 10 0x22a2958a47449c64e245ce73de4b4318a4248a98ac91eb1d395267bafc314b13f8c54a41e66f1503c9958a9483ccde2b4349892d0deed72068f97e5391f23e808c762afc4de12a70bf499214b5624b4796294ed71d8bf35c2fd8a53b1eb6f3))
(br 121
(k 7 10 0x35c8f1ae2fadc31cc1a5a9c22473162c777889ac5ae17a6096a811cc8f9ded5226c753a5c4064231cfe42435e0321368a108d9498aa5489195a8910b748cfc7b8a5728a560d14729ee608a51aac139c863e4fe264a460b14334529ca912d4c1949257bd0e06bf)
(k 7 11 0x4dc16f319b8b731d2eef26e3bd2ea1b5c4b8d79b9aa0eec935d8f1316e4dc9bca4b18c848cdd8a1cb2977864c8477c747b9ca608f74896a590bd649ca1eeef4dcd548c24474d73696a72ac6861aa58b9626bf))))))))
(br 53
(br 165
(br 105
(br 127
(k 5 9 0x20e89ab480890d6c66c048d838e53f626b112358890a264ab146499b0183abc3f626b7)
(br 120
(k 6 8 0x18257853a444895e9959b9c53849b5d5a45d2f48d5ec911341d8a39d6620ec557af444d0e47d5e11d4c92a1fca346c7daeb7)
(br 134
(k 6 10 0xe5579525692f3e56ac9246499f22b5eebd0b52f5aef315a29caf2b58a29c8f20e4bd1f41d4e935a8f32b57ae7073a4e3e7b8152f535ccd36982932354eb7)
(k 7 12 0xb51cec11de838728e766c1c73c4e66b11314654ef715e518af8b8af4bd174984c922b3738f51f4cd2bd6f1f0cd588f95a91739d5e16a48b9d670112e579462bd622bca743897c7d263bc60a9de6206a712266c7c6091d3949159c4dce29cd747c73c4d6e23a8091d989eaa71e681b5c4996e1669173c7c51bbc588f55b88930448acdcf1340ca48f8af8386baf453a1e462f5e60935ac7dce8f))))
(br 121
(br 89
(k 7 11 0x48d0e53251473342fbd6b6252cd1eaa7a7c8c94a02204d584831d1a62d6c6394f4f21a5f7acbc948669aab13de463dc8cca446c065ed704999652638bd6b92931c4251ad57a8d719e9109339d22f13564a29ccd1e23d5aad718e7a9ce9180c9c6a848b1c424fad5678d517a73bc4668fa46922c76292d19a5389f39d23278094129c73a445051a4c8a92146d31cb54994e234e748c9e5313)
(br 81
(k 7 11 0xc740d9f4f109a7bd45ea122f490a12b12ddea48c425632766bbc13f015a8ef588936292918a58cc489162f9938949aab1046adc3e8d29f96b16460ef91ac606d719e589ce5396e16f29404ee112c50e76ab3d3e1625bca5de25c9692d93b3d8e1aec5262808a962b1e7f13)
(br 73
(k 7 10 0xa92d4a7836982878484269f2f7a8cf304977f85a98ecf122809eac193a9c122315829f162c7978913043e562c793b5c4a4912d58221b3d0e760ca56e0d248b04974f9314b5014a494a5c49c8da8927808a928652c16389f1524896b293fc42529ae9452d6ced509153869245524d53f5ab1d9f13)
(k 6 10 0x56889a5cc15498a67b1c18ecf899ae9f1de27cf52f4a133e26b7081a1cda324bd4b89731cb51ea8712581a459e354c72445e93e5bb5c5a92236a1d82a7))))
(br 89
(br 137
(k 7 10 0x23ac51ae72ac47898a9f0d76a9263558a13ed531d623c60317063bf4f1569293f4f18e849a3ef16badc3d42451ae59491d24448b958e3f44491a284fa57b95aacf109304f14f9454d5314a5224a46798a94cb49e8a724e52f18e886a452d1264c91a12646ca522f18088522493a6a329f428daa63b8498846a4e529aa45cae7)
(k 7 10 0x12d3d58a38448bd59f5b35c7c9fa35de31f0d55898a35424a9f57bc59f07067a449f29d0211acf2dc24aaf839ae9f78bdc6292535d62495ce2448e922f515e31d232518e40a9d9e1aec73547bc34394812f8679cf294355e6ba9c488af336aa122c70c548b9e3a6bc952703))
(br 129
(k 7 12 0x33c3555e6385495ecf92c7c73858a5cc1638e7324469ce6ab944895a5a8ff54c759f1315ed725e4a5fe315ce1ff1d4bc6b99ab139c5a992315ce5f98873c34c70e135d8a35d7aff4b8ff18ae76088ea3cc70912bdca7aca44a63aff67a9c2c6263794f0be57c7d1335d2644dce0c7a7a9c8491d7a8a757c7c648d50a996b1e3a4a4d572c4d9ea3)
(k 7 12 0x2f4d52246ac04789aac50973192625c6f24c49b849f639aab11622f4d523a72ac4de0af78b153f230fd3c58a252f523efd15ef18e8e1649291fad526291bc5aeb713141d5a8e8a725a98a6a94ac5ca112b580b9c4055e2dcc984849728f515a48b9ce59491d4051722ee56a8a911170bf4648c93a5fa324e93c9532d25a9aa5258b958ecf)))))
(br 121
(br 137
(k 7 11 0x47c499ce39d1a5babb2928a55dca23eb331ea2fd26239e525465e0fe48a8a9f14e5e89173acc9aa5ec7b7898b1451ca6af090439ae5b4f818ac149d3d8e31c9ab5cbd1ae73e4d6635ce71514d5ce6b94f63dbca898a77d5d472d0ff202f131d2e4b45b98ec533d0625c315ae9f09f2859e0cf34aa436ac526c7046a7dae63accb60c56b96f0d0a9488a98086f62b1d473f)
(br 143
(k 7 9 0x86ad46aa1ac10e62f4c12cdaa166972dcd386c842c4a95f89739d461dc2651aef5b85f59cb458850a4d7e096e7518b1598b12a434ce6991ce7cc34a2946968b190ca56ecd0b16696a2dcd39084cd44b727ed3868b313159bf4ef6a869ab4b527eb708d5bacde2d7)
(k 7 15 0xbf14eff06798ac78c829cc51b4895f96725465221dec743843c242fcd343c85ea1ee466127e8f790acdfe0f510a48af6122ccf996c942c4b5778b169c85af2f17e21299bd54e2dcb128dae16aa71ee2630910d3c5465acb58ad74f899bd4d7778ff3d46b9512f5fef7212a29fa678f17b87762d8d6723)))
(br 105
(k 7 11 0x20e932dc538b53851f49b9c1c25ea4d5a39c935896eff0b37f8b37387d334c91fe78b5c93a669fc056f1312e519660ef62a8cb335c7bab57a12ead0ff4bb5d6208158bbd0e1dc4b8f94c8f746acd6f23)
(br 89
(br 137
(k 7 12 0x3047f9e27f212669e2a30c578a444b5d23fcc77e8d5245e205aca65a849f4e119e24ec1425269173ab44b62a126d57e842adde24fdfed70914b5ea08d7aadde24a497c548a886d1486a533548c9d2d73c046a93e44498a52937f849b1d236789aa7c99093264fa51535489c494a5a3fe6a4a47f9233549e8a8d0c79a8d59eb85cee5)
(k 7 10 0x5398abd1c27a9aed51aab115a729ea668a36badc3356262a7c399c227dea11b4513ef148b3c4696e4f8d7244cf19a48a7d021ea8d2dc35e4a9f78bdc2b4d73956e28a91678914f890cc5434f472d16ca25c4bab4d7182484f29f0974693e915e8c11ef45485eaff))
(br 145
(k 5 10 0x18abd354b135cc91aeb7192cf0e996a120691f65a84b15e29f19ee5)
(k 7 11 0xd2c92f4d5202649ae72ac46497a5892c2d602354f1629621aa1932d78b14b18ba7c6b98e3784f97af131d2e314c91924faf463ac62e93115418f14b992808789ab2d4fdaeb712231c63b865a12d56b1e1225b017a8c7325fa29c9725a9f962c772b3c336a21f4e13365a8487092c93122791267099b2d0c75159f09568b55443eade0224cb51262592966ac5cae7))))))
(br 89
(br 121
(br 137
(k 7 9 0x14196a2425c9fadac44fb1411aa526e9f6289f589fc3553709178b9c96aa2c76286692327808504df270fa3050939522e794a4c528a5948652f5021427d6a8509267d1ca4b552a563873ca42530973a0522cf)
(br 107
(k 5 7 0x6d11ac13349106d24acd94ac4498669229393c049b90224c9f869e2f7)
(k 7 13 0x20223def43084c961e1ea7797d6c3146296ecd3d6b65f0a533562628fe2950967cdc8487a99b29588f556c5492266c945299a4450384cdd8a4dc84a94949e240e124de329125e91bd59e12309335ef4f0c54a526093b29ce91679ee0cd24526c505a9533731cf14f54a2cb373c522cf0919b89178bde4a15278a94cd09328a9f66d04408e778a460327)))
(br 137
(br 103
(k 6 9 0x2a50925ae93f4a8b9424dce24c8d72ca47e8fd4f94513efd48874a4427d22fd8789180a0484893549ea7e8a109373a6e2248d20d4ee1126af72b543a552404e9969fa21474a3452a4dcac7)
(k 7 10 0x11f0d51fb1d6291d35c8e98d623c6031713d8e8e158a02931e23f4f1628f180a7c93a52449012a487c24e5588609229f628a528c9711262a463e11154ca452bc4d553896a7a4263e94ab48f88d94a7b1d0af27d0d48a5a49d3778c044c63e9492932b9526e7))
(k 7 10 0xb71af17314434d51eaf15ba9c9395ea7b3c9294f1f19e4f9ca6bbdc4dd8a20dee123256786288d53adc53b9c669c2334e19ba4c8fb3cbe474e513d539ee4852518b1d49b9c29e6229e8a11a529271d63b3e9e18e931294992953addaf03)))
(br 81
(br 121
(k 6 9 0xb113e27cc767b144fc9f628c767a0c2135b58896bd4cd4258aef091d6d6225b5b628b131526d7021cee4b5af5b5884b5aa78a1c1aa8727daf5b62827d8ad7498871cac70e56397d9f13)
(br 137
(k 7 11 0x1013143556a1e26aa1c3c54a44a7d8a404d71bc4ccee6314a44a7d62162d749c5c434d510ef10f14fd6d1f6292910e4fd6c3a4de43c7d621ae64bc54f23072cc47d13e72b344098ea55889719a70cc54ee70e543872a1c8d638c508d5ea0443b547e9cac74189321272ca43951ac721272b554ecf)
(k 6 10 0x2468fb95deb111f5bb149333c7399e24cbe2b4c939467a468f1cb0d43a9c1dc41b14a75b8424e594d0c62c5d26d7)))
(br 73
(br 121
(k 6 11 0xfa5098ab527c9709f9389f7fadc66b1c3fd6a19a52c9d8e8f12e3550e304b52f8970facf1824360262aa58f131827ca525888eb14669293e65ab16384657a60bdd011221231360b153ed7)
(k 7 9 0x39cc91cf1d0a96091d234e75ab948f094d566e8998e1fea5252ad67a0c7399e23c73c34be15a72a3c3965e73c350e31ce78994344c4fd1a832522c52989b948c906a19194a6271d7fa9c18a4757aa7262b17f93d4a5313e450b056ed7))
(k 6 10 0x4c97a529fcf73146694a2d4bd6b87ca32b57b8c12958a9f099294305324254b1d14a60a324ca128d27d8ab7091568f55091d234b7528a54f850ab42358e6aad44b5115a97a52a7e26cf)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [104, 130] [] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
