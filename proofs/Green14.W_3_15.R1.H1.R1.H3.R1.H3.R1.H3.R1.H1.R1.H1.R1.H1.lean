import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1`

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

def rootR115 : Nat := 0x2000000000000000000000000080140000000000000000000000000
def rootB115 : Nat := 0x7f000000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([102, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 118
(br 101
(br 79
(br 117
(k 7 12 0x141264588589f5434ed24968a3c9682b9049ebe792656257d17283275cc448c888bd4afc663646d158f8ababf1b05ed7e36789725b1724d636f58987923519236d38bbe4318998e8b921c919a699236bd9285e98c4e57ad38f8488f2b91534d5395c9d4919628704346e862e672998cbfc589255c841ae51a1e2bd2e45ca34274f15e9621fd1f5c98e6a54c5ccce3307)
(br 141
(br 124
(k 7 11 0x9109389a5cc7226a32662ac5e92c8d2e52247d8e254891f547631338c8ffa188bcce5623a9ad7e261574107555cd63e5b069aacbd258c74d88b89cdc8a8795548d9c8c723555988992ac4dc5e5a2ae6af5)
(k 7 12 0x4d582e927228e97468c73cc4445c63c9e624744c97b231323a97b314489c9d27d1e47493398a262a45c51af54a49ca360c2c3e942264b98fa324cc5cbc5125643a8c72873318f5b42c654a0f24cc662a23e8d22c4c91347d12a312b47a3ed360c14a091d9c863ae4bd91851d418cc148ca72bd5289ac64a9ce62a44c93272d360bfc4b85f44c8b998b92269717a8b4889ca2498a727d44d4707))
(br 105
(k 7 10 0x2add313047c564626737266ab8b83ea62f189be445d1347d8218333478b130447d8299558bd2c692b051378c14529828a939305024541fe3e485d2c1139466aa8faf53a12a4cc5445542c155898af489a3e98a72c178c2c5e92560882a32a524ac19388f11f9cd149ba3e7f8a84c87d9cc552307f50b0642ff)
(br 147
(k 7 12 0x5c963230faa184eaf5d313272529828a9150d621c6646ff1264c519999414644293212b3fde57160cc6262244994663a9444cb93f946c192860c4c1fea65c98f2b88931484a5090a6556107415c889264a0ae546c1a1c145cac610e2a44c74cdd1f6089348d8e0c73a57e4c572890e94e98ea51d2224658fb05470b)
(k 7 10 0x828c18589aa33131570b8a88cc4c4b60e60c2de2a31131823fc2d3a0fec15588f0a37787d17a7f85a741f6164e489a0e8fcd4feab8a860a4b050ff0b2325b91642d463fc1de33308ac8d177c91f8288fc8d21455fe4948cc8c9c9121bd333111f91a62f11fe98c5616c7)))))
(br 72
(br 91
(k 7 11 0xf925ca508fc9cf75292734e3a06750e32a512b8e9553d6529cbe636ff0ff5285cbde623dc4c68a57e3b1b7cc4c7ba366987bd3d1f236ef988d346cc752c2c779f647d0b116fb998ab3fe4e23d1f126fb23f2b1fe4787fc64f98fd4c4988f9cc93a9bbe36227670634cd4c97a3e47cadee1f685ccc5291b3dd2d4c91f55d4d8f152a622c8f9fe660ee47ea6a722c77a5e3707)
(br 92
(k 6 9 0x1fdd6932361eaeb3de263dd1b85a6c236f55e8f90c62366f8bbed0b1f2ef49a8c7fa16838971fe2567f85b064e0757ca3e36ab)
(br 85
(k 6 10 0x49c45e16d311b7da3c13e4e4ba1625e0e4cc958aac653527c6df31f060bd4f9898c185a0e7f0634ad8204361a3e3644cf969bfc4563e1278a915256331f1fdf616346e631f858f9455fec7)
(br 94
(k 6 10 0x4ba5411b77ca6c260c5441d0e4d91f250ef4b9170f977c548d91b7d8a8867aaabb1b7f8d37bc651ea5107948f17c84bbbc41d02789bc3d63646df68f35883ca4994653aa3)
(k 7 11 0x2329ac7e0e18dff1b0777fa0eeb2268abdc7787f93c8b1dcef1ee6f8ca94928ca41d2742c43932ef8a8997a8af8e31b34c8dc2c18deeff1ee3dceb7fa0ec321642da6995391721614f0b3fe42991f6839fe1ee69a9e1739049c5df6485fe22ea721e16e911a44da677be54ac1)))))
(br 142
(br 85
(k 6 10 0xa308f47cfb4b8b3c2cf93fccc3fa3e305157d87da56c17fc9c28df219dff1b07f8f91345df247c777fb4c4a9154e8a545532132bf85849a95fe22a8da65f2c7)
(br 91
(k 6 9 0x3f98e4ba548392746ca1b1ceaa508acccfe45896c54f14b88abeca1bfd0b63893093779cc999268b25e3614aff3e5a699)
(br 92
(k 5 8 0x8da668f31c9710b8da6c638650ca8911b7ca55460eac14ea4c1832746cea99)
(k 7 11 0xff4ebac7fc6c8391b3adfe1ff271f31b0e23fe32eb3aa943a53a18d296186311f17469321d43aceac32162167f1dda6216f13aa654e50d2741c4688f69be50b0d349cea34d32ff52b044e89d4687f275320ff271fe10231a748b61932eb5084787fcace61277fcac774ebac1cdf642d3627526c75284a93a94b0c839f293a428d0c728a2ea522a74a6546bf))))
(br 149
(br 51
(br 85
(k 5 9 0x47c20a85b05153fc9c4863e1266d47c6c858fe478529822631136c163ed310b98a2ac7)
(br 88
(k 6 9 0x82a2c8707d45a74a10fe9b121232eb7f8c642c4563f114391f3be2e29289454639733182a4c8a8f98d905638a53e44e519a9c55ee222870c649c5dd68f)
(k 7 11 0x8f2f475a4c3e4bd24e36126f975882a3498a4dee9b2362e5ee4c51563adc415ee41dd63ad862a669ca5193fd0724e182637b8ff0542d7aa11ee49dfe0f947b0c938d88f45485c9c4797ef712647c6eae41c3a62af71a623e36455177bbe48da9305a288dc14ff9089b24c8f1f2bf232ff7590b3fd0508ac14f739afd8ea5)))
(br 65
(k 6 10 0x98afd0720a0ff538abbc11ebd2c62a85b4c1567f859ff27131829058ab1c3d6221fe0e16249d4a50c65feeb0a17593382852afe161274651eb111e63adc1b4e952afe2af7)
(br 58
(br 117
(k 5 8 0x8f22688a6c0e6bd30e3e41d115f846c65fea71f29ca223fc7bafe32a5)
(br 99
(k 4 7 0xab9897252c148dc4424d6e47d5715)
(br 153
(k 6 8 0x83a0a85adc3bd2e5b88bbe511186a4c151e232f75fa940fa978f91734d1e5f842d8283a2abf14982c7cfeab)
(k 7 10 0x47c7f3bd110f95587ca0b451567f8ab4c4582f9b5263fca2c7d4e55c699b51e24c5b95623d8649d5c4145ebe65e8f9df454bc6c4585b95678a33054b911105445573109955c54ff2722ea19154c57e50ca1a64a28da936085391ec11578cafd4a4644c5330512a5292754d33155b8f91322269ba2cc572f7))))
(br 63
(k 6 13 0x1570b0ab90c1496a73110a99a72db0869a4e9990878a5b0589a223dd2734d3385cc478a22f91357ca4a9785cbd622eb055afe6629dd7070a74c89928494a757a42c2651ef9588f91274cafd5715)
(br 75
(k 6 9 0xb7222ab266f94148ba66f70862e4b72b8eb7b8c353cbc998ab2945ebde2a454f5888a782a3c455f226675cd4b7838619a6a782c7c82a0eef)
(k 7 11 0x26c4daac3ac7597252bdd3608d82cccf745afc242a5458c717263bdd36b71334581cd4abf75839a94b12ad8e2ada61a69b7ba1c264a539a4e445056998e039a656230d4af9232ff75845d4a55be4294c258c16662942d9d66316e2dd1952933589cc5e96ed37ba3c28b1f286ff39890c14f910e4cbc5a628a73113a2bc4a2a0a8aa4a6d7b8f944430d0e4791139c7c8aa0e88afc9a8998c8c346bfdd6a7))))))
(br 65
(br 156
(k 7 11 0x4c5233aca505134cf75289907761a95d6ff1de7b9fe2ac3fe323fac463adc58bbdf71512748dea294ab2dcb122a9ba46c77dc449785b957153f899274a3778a375c1c93a9e3dc93a0e7f24eff3b9df0b)
(br 170
(k 7 11 0x4ec660e1fe173325e7f91983bac5c98e294c70c75c94a58badfe25e0a49617270d39ba4e34ece3acc60b799c1cfb1d6ff1257fc9d1614228c8b25a730f92cb054a3a5294e89d58ccdde0fb4cadc7faac1f5324eac58f15)
(k 7 12 0x1153fbdcd33ac83a167f88cbdcff41c7b9a70b2c893c2dd249df67724626711277157b9fe16f154645bc45f62fc8abae0e8b0fb8a88f51827563153f9a63fc305465888f52c164eef26a92a0a16f33162eb3ed238884cadc3f9feab13a4cac62ac7)))
(br 156
(br 51
(k 7 10 0x3049712e63c8c9326c85adc45d0742d1a1de8bbed721de85a057aa320e1fe7dc9c83c6d7246ca59a642e4ec146885b04858c77dc5451a37074eaac3ed071a70ba788bbdc8ba4e8cbed1e42c7b9d669c5c3e556c78f95324e24e36771f62de3683a328b31dfea511f8aa2e1156391775c7df22368b2f4871d643a4cab7f9151172ad2611325455466d8583be3626b1f75a8e0eb1)
(k 7 11 0x1230fe63a4c7b9d69b03d62285cc50708f12e2fa4c7da9c5532b70c16987ca0f458d90b133150e660c5dee22283b0426e3ebd75a9c34cc78f93111f699113fb064e09e3bbfc8f11f27a2e9731e3623e9734cc720e8f9fc54e36999a63ed8e998aaac16efb47e222367b98e45adc63c2c8fb4e2a49c99c6c54c8b7fb4c1dea68bbdc45bae32a5))
(k 7 12 0x4652341ceb0ce3f98e44d317b8f5445d69b2361b4c77b89706322e4e3d50b7bcc507226698f542ce61cc7f31cc7154cadc0e669adc63afe2223c38a5c69bbc39b1c1bcff23cef9ba2e2a4c549828f712e45c9c23c8babc6c34d1e4b917338ca9407f5bb4e2a1869723e41cc67322e36253074551175a9c39847ccd2e23cff69894c4ca5c7c6090b98c9ca4a527489398d33153f91b1334cc558eab)))))))
(br 85
(br 156
(br 125
(br 117
(k 6 8 0x314619465724c1ed17889154748aa0e0e7f0916187324d321fc93609471f07f8391d60bfc9a935998c38f89130488a2eb92b9354556223f1126f1545cfe23288a2eb9305268f)
(br 141
(k 7 10 0x15e7d0937f9dc18ec3a39262635f9993324431986c7ad97c31e3e22c9326d5e4ccc315e9347cdc938a36b93f3e424e61d6d2f358f89719c499dcc77f8c324ca3479c42bd1fa293f12e47947079a9eab9)
(k 7 10 0x45c2c98e20d5ea50fe45cc4164f531666c10165070bb288d42c19d1b3d628a39acfc1fe6e28e2e2bc9330c3fa0c6b8af1fd06a39f87f28c3fb048fadc3c91622ca31fd828f1534789d2c4a941abe6620c19d224eba42be66b7106a363c54858978f83b8d62fccc83638999867f608712e4418835cc2c52c654727)))
(br 133
(br 131
(k 6 7 0x106af05c9cd231b116454fe24a6b20d5f3313f2985350ce65bc8ecfd06eb0833f95e2e475a0d3ea3)
(br 107
(k 5 8 0x731ed3f1b18ad31a634e1e20d5ea54544954322e34cef1f27d32eb)
(k 7 12 0x1534cc1333fcc56f27182eb1438782653ec79883a55f4f8a824a994fd0dd69b1d227e938da1e7593f43c75cdc2456f4f69849439ba54a60c3c315254c89f60bae86a718e18ea54c5154c90f315d23149fcc49fa4e879a6a54556e49c3fcfd0f1a6a760cac8d89f853cfe1e63a9487b041dca660bae8646c52b1c60bad260b753a9453b0453bada612556d4a759dd471f)))
(br 131
(br 117
(k 7 12 0x7aae4a70fe53b043e935495ae7123c608fe2183897c770868fad83a9628f29ccc21c43a7c7f3e89a9fcee2e4b147a8ca98be1fe8f9d4ee25c912354e2b699cd55347b0c35e7e43c3e8b2988592c4da7f9d87f99a0c3b8834f8674788f5888d1c54e14a7ac4438c74ff4326e54cbe21c9712f0f11aa997c7f3890f0cb1f1fcee27f4330d4e4d4d750c22c3b9e66ac354d1ec5)
(k 7 12 0x22c39c3c20d527895e15e8387ccc8786b57892a8a7aae4a7398a719c23d1f3fcce57d143897253c3e861fe879dc5ca7cb7a2c5ca5c5cabe6623454ca6710e246aa68f23e998da7710f4b922a761877494b9054d356b9de1e56c92a2ab122e6b479c5471b))
(br 127
(k 7 11 0x43d1523e95b04e91ae4543bb063ed3030686a70b39fe868f9283bb063eeb1ea928671ac5cccc93958f912e6393f5b2e4759f257535ad9dc496b68a9f218c9ad6c5375a3e3e3ac930ee4fc7c245272b073879d743538a51a73f455af1b)
(br 124
(k 7 10 0xf5758eb8ac7c748e9306563145185362c7dd717049d3369b5d437a83bb0438a8cc38f89b079628fe8f07f20ca760b0e570f0773a49f23c87a9e860d34fa9c7aa3e6e43c4f8c587a9c1c62e126679ba4e2ef555b4f587a3e5626c7716e62a6a5f2b2b0aaa714dc26b4387a9e3f1b)
(k 7 10 0x262609418ab4c304b3ae63eeb15f95a6e8f9313ad1b1b053d0c9fab6d747e3646c6190653b065614e29e334335c6087146cc151c7dd614e56e3e1fc8329e56c11534ada7151ae0c128eb6d330e3e3147fa1badeb0f))))))
(br 116
(br 129
(br 135
(k 6 9 0x4942751592a6c7c92553d0c6396e3f93f30515859363051f2b1827c88329c9b8ac4c16f494ae2a51e5a3165307)
(k 7 10 0x4a49ec8453cbe26cfe47c542173f1524a53b5ba17378a92d2628994583ca49ec8415f373987f26d4315a3a0c12b17968c128ea590a5241cfb2624ee0e2de6e8f106839f73f2174f8a88f29c9b92a444558e2164890b5b97e7e4fcc13e5fe2233f0c588be4136672debf1522a88c1cfe4947ca62a7c44a4a76a7c551e14a60c8452a9e98c445465288c5490a4a8ac2d7f2b))
(br 135
(k 7 15 0xd712d7cc7c39a672b25a94899a77558cc1c2bdae4d925254ee53d0c90a5a28296a324692d62a5c95a529b29c609de9e2930722a96b04ba4952d1f3414fc4c9d9134ed416094f35c99a53130434cc7f479372b7cb4c4ac9ec7447caecace7190e6206d325256286830e6419d439a367aaec854a24220e4aa760a2b0b)
(br 141
(br 79
(k 6 8 0x22a98c449f892d0d82ff2628a9830b26e2beab9ae268f8792454ef916196a629a8c5a288d489132554707)
(k 7 12 0xa735c12e9b959226bc7c499ae538eeff1076babc7f895bfc9fbed4a3ed8223e2a09147cdd1f1232b7c857a8e0e256ff2bc8f95f152869ba5623d22f926651847a8cce57c1f224714e478a72668f458ce6b8fb41c83b5d5e4558e304c7489747d91d2454e6b8910914acacd78f8959c4951dcd723a6b922a77f89bbed070a38a89583b5d5e73))
(br 138
(k 7 11 0x1fcaf2d2d3a3c4c8f851c7c7f1aeaf27e26f92329a899aa65627c4f9fc8e93551a6627cfeaf89c1c539534187f296aa95554d16bf998539aeb769835c83aaccc55d4789c8441d575092b355785793f0713ebf51c2c9b89120cc328e7e1fc1fceabf047d3c95a3b1f4b8fe45adc0b3558eabe6605f489cc830fa4a93f48b0ca32325189122caf5bccd8efb)
(k 7 11 0x4abe41224fa56c18984595e4b9331dd83137f9174ac306671d7d8bf3ed434ac3ed2b45946315a7310fe2568b2da539ce7e47cbf5193f47da657a9444cbf23aa727e835288d11a759a88b2358a27d2b92b061721)))))
(br 131
(br 135
(br 154
(k 7 11 0x179226274c74913a2a98b19106566362a7195248cd0dd63d62611e5cd24b69d689ca458879508a34693a48c66ea5d106959598d847b0dd629f291434989c9411e790a9bacf3754b69250c4ab0c3c587497c83392f13286a9a7eeb0735391e1ccef1b8c9c418759206920fa4891a3127df220c1f4c589d3c8997652c1)
(k 7 12 0x2aa206b70ff4396be41f532276a9ccd1f54a3a2275f50e5a92d2422b49496665265629f034ac38af34396c4475a3613a38d56662b3339289dbad1346e5b1916e5158a5554f16e4c9ccac903aa974b21454fe36a330e3f29))
(br 117
(br 79
(k 6 10 0x22aa2c443fa172511a446862871185cb4264ea5395150cfe304456a6a5a7e9924ab985cc4308b2524f12488aaa4b92e846ae64a2e4f1525833512da1897998a19cc832168fa8e7f19)
(br 107
(k 6 8 0x88ccce27326650ce651c7c1332d319470be2393333458338aea312547511389ce7ebf2764b68622e668f)
(k 7 9 0x11911e2f94f2924a1fe524cc58a6b3f8ca0c8aa222273511ac122a8fa66520b998a525f11a388fea7488ff13533a7ebf252164a1928998a9fd07470a71c5fe4fe3e4dd1e2527723c2873f3fa9d821cd1f252ff1fc8f629432769ba2c9887f9d8a7a1c0c1fc7b20eb21e6ca292792a51939cfd7f1d)))
(br 129
(k 7 10 0x22f2d153151332515e0af9da0c8615e8aa0cb32902bc714cadc5266696aa62a0b72a62a4328a62847aa62a5994d1c478a291139a9c1ce53335f91549427f252cca492a2a18b5996c44ff2b15e96aa22456e1d5526284aaa4a8a86579fd3a18b3f06b36946bf276a7a3c1744e9ce56555499d8b9152c5969fce31d)
(br 141
(k 7 11 0x19ca3186ff2bc899864cd164cc8b57840916af23d464712247899bfc99a3d162668b2668f5783bb5caf119388d75ca3d465d23a488464e3336b891091acb5c98896a6a91aca8b2b8f89ac649aa3af924a2652a53ca5fe47451a66d7579cc4d63229e623e68a2e4f910b989f25b5558c9266612e47cceb911a235f2c148878ae4a93e498a4a9ac65469f)
(k 7 12 0x9f4c4418a961cfc8990b368fb44cfeaf1197d919296bf1fc2a6969f899312a51985a8c13e5a4fe9985899017df641d1e8aa98889f35c4cadc51df6285550fe57bed064f8fb28daea9a4849174c10ea488a14ad55419aea92de5223cbf2bc488af41d5457a7e1c516d72a651a7e33330e292a5613ea312b92a5b4b1163fc9f4b89d4ac9f3fcce264cc5ccd45566719026b2b5c9fe662269f51cb616f1)))))
(br 136
(br 79
(br 133
(k 6 8 0x12d23651cc533152624c68e9f8f5496862fd46eb262464f52872544dd6264a98a9ec9b892a9ca1a0d132c8a744e96574468f36511a3cd6440d063ec1)
(k 7 11 0x4549398ac115960c7d191ae26ca723cc19584ba644794ec18fb4c18a5b4b97151ca39651f60c4c11ec18f893b062613747e8a9eb05150f3318d94345d132631b2871f0593047b89a3e6bccc998b16ba26a195d5063f2775bd49589b29e868f89994393bd5191822e49551c7dd635c4d93347cac8da9da64cca298251c9ca2c6e26f9))
(br 107
(k 7 12 0x519657cc9c04ba658a54cfe421473f11e5bc5666fb24e0f7214555e2bd1587c2c87a267a895c3df243caf85b4c8795e2e91f98a2a11a4cd64398b951bee7f1b04c8f31f0f28f7a88fa55255c899c4d2747c54cf245c2d7eeb)
(br 135
(k 7 10 0x8aa6e0626e174f052cb61627e60c0c60c2c5391eeb92847badeb43162165825b8b13f98e3e469d6d36182c52849e905ac9654e3045d47cac1cca58595b50dd6304eb6987c9d74330cd34d8731fca19d469b043fadd4e1751f1f)
(br 142
(k 7 12 0x53a949fa551575c7c8dc4c938719f93f27e7f1f2524f9af8c1a7a3c52a2a1fdf248582bf9587c9d660afcaf1d618b337cd7d4f89c0c294eba18b92656e455526284591f1b18a53df298c0ceb2c3152c83fa43033ad364aca792b3304d9fe2b3763899bae3efb2267d8899f6c14555e49ceb5fa3e48515a78ac964c709575c7c75c667f0b)
(br 149
(k 7 12 0x49d1b0bf53e068d9331fcc796cc41fcbfa59310d6858bf998ff2d17f212c91b8fb04095a0a7b7581a3623c47ccc7f2565af914990a367c9272c321859490b217c6292a734cd651b7d8bf16f3307b3987b2e9fe073f262549f2948790a7abe6781a8426cbf20c5f91f6d5496e69c169315)
(k 7 11 0x1d71308f18eb7999d6fb0a9264a38a9139382cafdd70b29e9893f968af89c0c2c6a2c7e368982652760c4c89a3eeb136479455763f1b7a889a4e8fa435d23e909d73d456164cc9ea8a9fc6c8da3eeb7d898bee0675))))))
(br 146
(br 96
(k 7 11 0x85a8c3b94e47b4c11e7b20c774c90b2357303046933133b87b538a0a9303478b9165070f2168188f2072923675a06b9489491730b08d5c90b11a5b4cc0e3a0ffa4a647fa07299591c5390b1435fc0e3a26f034190b27f033fc5cafe567310b43c11b1334dff49217593c90f11bacc142368eff079acc2d321fc40954204cb0b1133fa35729f)
(br 76
(br 117
(k 6 10 0x20658551525ff1d0a4a867f62c3c48616d720650e1e8f1fe26c7721e7fa9e8642d0f8f8a1c3dae7305fa75477f9314cd470431cea690d0e169f)
(k 7 11 0x2570514e6b87b69bfc879224e97e9b819ce3494a6570311d8188da431f2fd4f236484f69f85cc438887a43132430b40cce4fcaf34cda1a6d74ac8dbfc8b8d790a570b2390b23b03136a1a3f0f2067fa1e9fcace6a5252878d344dfe43d2b818a9a7d0f4ae1715))
(k 7 10 0x46c8ca2aff0d38ac3ca1891232524bb1d43c9f7fbac244a7c766252450923298a85ca451d1730f75c0c828d33ae1e81835d4b05041c54eb5fc2e3242c899ae7b2067a89127e16eb5ca8c34dfe525298185cc2d0398885c64b94a87fa1e81a9c8da568791b7fb5c2e61681cc43fe3211e3994c55222569991334e9e1ff2b39c654ab7)))
(br 141
(br 79
(k 7 11 0x3fe33153ac1e68669be47c8952e63e6b8b92829abe626a323220ad72325cc7d134b921465d6039d4d8a7ac2e622a27fa17198a9310c589c75f299069cdd4e2e42fb4c629a6a79586997d370f2a72e49abe63e3d5053143baa4538d6b90c51e48d9abe626c1)
(br 46
(k 7 10 0x232c523a8cd546ba5635df67b1f66b94e5563e2448598a7aa64be47cc443cee4648c9197f9f6c53d532232ff232fb47bac6ba5223e7fa463244c98aa2fb29d322a5291f66ba571947c542648d244be4750f242fb5788b4750f3b8aaa644ca523d5055ca454ec1)
(br 57
(k 7 11 0x2e4fb172d71725393729c9fa3eb9b0adc8f8b96b93709153cac11b199fb5c286aaac3059f92d7cc7d6e7110f5387cabe6e1f28293d7fa1ea7958af7d85ca442e4953b94f0f1313e572126751ea9153cae3e0a78cbfcfb03adb6430514387bac85cc5ae990913e5053fe560eeff2bdf604f53a4424c9aa869153cae3ec1)
(k 7 11 0x13710f126ff53cac3591d3bbec638ce2552e2653634c935390f3bc7c6994623e959f72120a75c6532d71f69589128c8a9d67ca3e3e2564927e7587b8aaa475ae489a56f9b093f2568f2e45551e23e2a35dd635e7f191fe2aa918f8910bd48cad1ef93892b232fb4c48f9ae7dcfd150b929eaa958aaaa2fb44e3af94c9214a40e25ca3df71d14e47d1e911370917c9c51e2448b53cad8247))))
(br 96
(br 161
(k 7 10 0xa32be3b1322644c41aa61623a7f2bdf72103fc7e0a28df603cd060a9f89c9c94a923b9f647e1611f3bc747aa7e26eb041abe2612982c865629cfb1527c9593e4b2a50ee1c51320d7e1e54e47b163b0303fa0ca79592113e13e7f3b94f358987f23c27ca49f365759de3f0f)
(k 6 9 0x11742d0f2160b33f0eaa7a2a8f20a8a8a78eafe061212ca6aa787cac8a8a916642959211055fcac62c7453c3cba0d61e54240d8b1d0b6698ce29c6b4bcae9e2843acf63fa9c93a42969ad3f13))
(k 7 10 0x4a5214648ea327b099908af106539ccac9ee330b2260ff3331c95cfe164fc415225d20a9981cc45047da06a0c7438c85520f6479064fce34f1ce320ce7720c7f1cc3c63a1f705908af8c9d532a512743e260a5266ca39c7606f9))))))))
(br 97
(br 135
(br 77
(k 6 11 0x2c4a511913a639e294a264a9ca8c7898eb7256514c743a0a4ae531124644c4d52d3198f1f4adf31b)
(br 117
(k 7 10 0x24a95852cae3e8f04ae531f4391f13918ab13897d2e1525741871292b12951f072362f64a23694cfe3e0f19faa7390f19f8bda9cd481aa63167f29838870753991e3dc6c10ac523653072531112941911439353db0656a7)
(br 141
(k 7 10 0x1357c982970a12555e4d47ca528c97c14a5338ce52e51c1c565f24955554e0e47c1d5f2c7a189cc1c2b2715b54af995a3c15345949559aa723e44a60e4d5f23b2b33f8f93d18353898839f2731bc8398c415461c4e63dcfe861352a5129ca5c50d5942929838a2a6a9cd4d117c9cc839f24b9ee56a7)
(br 149
(k 7 10 0x7b129548b1234c5222a94bc1c1fea94bb047789498f331fd06b7125086c1508839f29d13931a5c445394b8a2be492af53a4b588928968ce719caf5051ed4a8f1a64e9113c8735b93f08dacc1c629a6f94288f18c8720d821441ce0e85252b713a8f1063f91ec1258a10f12c935839114d5f35922260aa42747f7cd0cf6a7)
(k 6 9 0x206a714e44a725b844a8c9d29d82ef0764192577a063be8659c53c0c4ebbe2624aa1c4c9ca4a60921287392b3254e98e4e4539432594bbe967b)))))
(br 142
(br 148
(k 7 9 0x2dcef3a48dc4c7585092aaf748952444aa2aa95b8a92843aa9d82ff1de8d8a7112ef1f2988c544c4d6e3ae4a29c44c4d830325616e53cae060eea92bc47a8c3a8a19cd222a5124e51aa78d8a30916291aa72c29c94660aa5d707)
(br 58
(k 7 10 0x14ef93ec8d91b4e6e22bcc71529cc6df61f6a981adc1e6921531381889bc4af20647dd68da9df21f2a52bc3b906a97db0449d1b5292731c2be9354c6df60c17d917272271b0971de8b9387723e36a5236a77fba47d84ba72a92bc315f21cdd21dd3f9ca9e3614ef928b49819394649caa48c8779ca9dd707)
(k 7 12 0x9cbac778ef44d25236a981939838957ca8c126fb4855241cfb9c9f2c10af46cc77da0e18efb4844592653c6dfee90f1898af8d9277d893a9e54c44c11827591325819033ac57c6e0e1d7070a78dba453b044a952b77f91b3acfb40cf92067ca8c7f9f2e92067f9f6c120629e36112a32a5d70714e62853c5465315221f71554844c6cff4aadebe63)))
(br 149
(br 91
(k 7 10 0x8b1fc81a0e7314e4dc6c22d3f90bfc8a9fe81b1c8a91540d1e13653d7e362a5fe631032829fbfe423fe323a4a4a324dcf574dc43291e63cbe2a750f98d8c78184698248c0c60922d35390341d150a78da2af554ca44558e30491539211134924263c656229246e42891a645a366391b39c654a2b69fa0e29e364a582ff2368391f6087d47e227311141b1d5305)
(br 83
(k 7 10 0x444549e23fe42c11151e30560a22d308d83890cf5821fd214a623030e226d0a1b51e2248523ce63fc7fa5cf611ed3060c85123fe72970a9608c54286d479ccea4143fce6850c6c1272414968f48c6c03a9cd0a1d4f6ff8d8a940d8245446cd43d885628929ec854e51b298382cca622eb)
(br 84
(k 7 9 0x12f4fceb13641b1c4d9fc75afc3ac38a233345888c0ceb4392f3fc714bc1c83843afe063ed078d88da4620e7f217f90344428a7aa6c8328c558ee901d693214ccbe13383a0aef438ff224fe20e9d0fb8aa22829fd06c1)
(k 7 12 0x1a624eef43b0440ccee911b82a0683a8622b0311541e4b1b33a3c22ceb8892740c8392746622eb33afc4da0e6093746c90bfdd21d32120e6083f9941fe6f5574c544e51e555d3193a8699369707fc94f98d8f98a81c636914ce328f1d27f5e860a0e7331c8da4a88a3c47cc747d2446d1e892371982a941064e4eb38a5e0e2731b0cf0311b399164452f331fc82b1c7ca0e8891143bad1eb1))))
(br 156
(br 131
(k 7 10 0xef41ccc274a32bc4651e778a5275e28b99d6c122a928e7efb1522bc1c57a8fa288f08f5e9c5460e2a512e45aa42fabcaaa8aa73a851c94548ea28d7a710a1952733a8adcd55350cc6a748c6c4188917a712454612f8c9d54a252751fe2ba0d5226ea19dd53252465293a92948cfd4eeb)
(k 7 11 0x26a52b1caf8eb3ac6c116bd9193f14b277d9d649456d2e47c7c31852952713abec479d28f82da4686a78dbfc0eb1b538f711eff9b87c92ca38f91f0a76096eff77875063a9431e36a93a97c549360eac75bcdc5b8c123e468315e51bbdf71511f7b84dcdc758a991a0dea15241a1df711))
(br 72
(br 177
(k 6 9 0x22a8ca3eb722a8fb04478ff3e438937058fc6c8f9de7b853c6dfe81ba41ff1909b23cea43c55d212e4dc7c1c6328f8dbec2668f266834588ac0df612e5323ca78d91915253ca5d707)
(br 163
(k 7 11 0x3bc28cc141dd6a70f6a90d23dadc3ad1b839157d88abedde3a494c1d5246cfb2063e6369b5b87c9294d60f1b5398c3be2a908e98c84dba55241cfb11581a6d6e13625c6c83bad4e751154951e4558256483be40e28f8dc654a0ef83ca446e0f19226464e277be546bd)
(k 7 11 0x46c2be8fa7e718d891ba62afb25292877b04b78a83894f1b0a78dba4b78cbfc3ec6092974bbe2a3bc8da9c9b92c0c538e24656e928fb47d823ed1f14b192b3378dc140b72a62a8b9988b1ac8abee0611e9d4dc465f67107315a9e3626b25454979ff1914e60ca5d707)))
(br 65
(k 7 11 0x13723136f726e478fe2a58efb74c547887b9ec7aa2cfb6089ba52d374c4c998eb93857a7f233ac9b93675bde531127e17a8b998712348aaa5d707099adc7fba63249491b04e924e91bee2a4fc1ed5e1d28c96e305531545ccc4cd3f8cbae0f55)
(k 7 11 0x14394a32a711f4d5f247e528ca3c7a9f6818b0a548f9f6a98aadc7da0607754a2caf25c81a36a7899133bcfb1de8f236a78ab048c88f11f378aa423ec46e267da5d5240c3fd134b94339c6d4e3dc699ee63c5436a4263c6c8aa43034dba494a7e99830517338a87dc56062aa9ac64579521b54553ca636153150c153ca5d707)))))))
(br 105
(br 91
(br 107
(k 6 9 0x23646e1ef51293c626f909f912999493b44de2295150e63d8993594f3f8dc1498a5a1fc9f8a8731ec772b69f8dc2c3d91948515458f52951514a6b9c84ac54415163d8d6a59282da7c529ee36ff)
(br 137
(k 6 10 0x42c4fa2c4f9ec489324aa5a3d5532915f4f8f93b8a95388f9dd461dcf64752b35c6c3e8d6ff098a0c6ba3898a644cbe63af1)
(br 143
(k 7 10 0x22a6094a43c48a1f055390543cef3b10f9490f4450547cac7f95b82a1e24482a7d2b43d1e43c90a561ce7f0553c6c889d20da9126662448498e71b272f153c2c3d62208f29e372b829fe13f9cbc6166b)
(k 7 11 0x27df31b40c4ee062ce0e67f27e632544427c998aba616830f51eae98788acee060da3fc54f185812d2627ce7378da9c7b8f78793f0ff039b87f43c2caa6522aa989cc4fe0687ca44c5263593f43ce71b5385164ef94148abdc5fe627ca2b030b6454f939c3d1f2b))))
(br 96
(br 83
(br 79
(k 6 10 0x20b2b2161171145d0b32cdcaba74b590544d0babbc44550f9588fa570f75a3c1267525717257052f90b26ef9414e647c7ccadd618e271b)
(k 7 13 0x12f3f91e8798c8a88f242ef81a1e4550f82878cf482c46565b14b8f95995a266b1e30b0166aa5b77a3e18e264ac95a3e7520685a0a9139c6c89895a3d1f8888da731f8588f0df1b87bac7ba0a20c42ca6739b90308b81d5c4acb640d172f4e9252171d78887cec88a1f2b3ad1e1cc7521e850d647d2b3990525a4636a511f7888aa0a88cad1e4744163e910730ea8297e7e8f8eb47cae3693))
(br 81
(k 6 8 0x10513b8791b829dc8793b82a3c1fd063ba3a132778783a53a8d9e2774fc4c46e1e0819cc551b13f137c92923e0aef)
(k 7 11 0x113256415de20c3ea3626a911111b38c151e1fe829ae3e1fe6b29e7ba0e263fc95c15dea52365e85e9ed421fe82c6c2a6364c45ea84e93dc4cee16c8b1fe878ff899ec7c9414e5ff1b7783fcac9bc2c8783f8984fe673785dac42e6e3c537899ed0622c4460a17a8296c3293a3aa0b4587cac3d622879254ae0a7fc6c8fbad1e9f)))
(br 94
(br 81
(k 6 8 0x44c89a450f0eb8793e0ef0f27e263e50f77c6c23e0a47e1628494c7c8f87c94102eb42e3e22a8dbe5df39)
(k 7 10 0x1ec8f226d720a7fa26831aeaf1157a898c0cf52a7054091540d0f4790344d0578a6c8190343ce61069d1d6ff4f89b35d5e415030f64ad5352a470f22a13395c3d129f20a81a1eaf47c944146f1dd32274899ae35cf577a652e2aa9b10faabbc27f054cb5d5e44cef4c4779371f20ad715975947898f9779360f70b3d5056ba653e1397fbbc82a0687a6c0af0f779aeaf22a4e8ff44899bbd377ca7d1f1b))
(br 88
(k 7 10 0x10f20c3e6be3ae2e82a7c82a6ed712e538a725dae45d054fc6c3688ac2e6e4e89f7f836cdc41a76221aeff978ef1de53cac538f94dc3c4154e4152e4db5c1cdae3e4ee1cd4e4da7e36990ef35df28888bbbe7244c465de44626f94e83e53f1321e4fc7c98bbc8cb5e36a3)
(br 87
(br 76
(k 7 9 0x11b40c9288dbe5039ba6c2370b236f53a90b26d1b87a9c358e92468aa863a26e1e3c53f131ea11e7b22691a6e4a49c93c750f40dd24ccaaa7b1d4e50f8dbbc74a2688913828f948c7b87888bd5058d88d9ac909ee16d7)
(k 7 10 0x13f1335c899ae1df3943c898f977a7c52b5e36852068d840e772526e43ddf1b52a3c3bcd74f844d1b82b5d4aa310b8e90b4190b6b822eef7cc6c6bc2d3e464872769ba371727687c0c6b87b41819d0737438d78bc2d4ae9))
(k 7 12 0x3fc75a3c47a6c44cef4b8ff40d0547c6c46d2e27d133d89f25c4ae0aa547c449b9de27e364450347ba481a1e1d73935d0f24c7ca7e3612f2f14a7590f14e227310a4e4f23acee244235d68511f759e47aa5cae47c31c3cef27ce71b4c8992444a61e299cc24477a1e734c9234e51a474914984c9cd3f1b74874a4a88c0c52a570f1f281a0a3e61f1b3ad1ea7))))))
(br 117
(br 95
(br 131
(k 7 11 0x12b4fca52563aaa495a9c2663a0f14cccdae40d4e4744e9d4d754a2c494d747519509522071d529cc264a8a354e2228d549494648d2c2a2c454a8322a8ca521f68e112632949493a998e92929423a92a528c95e7e18c789ee5a996ba8c789255c8992e42667e968b92668b11469115493f1ec9991d9fa0c7897aa3859432229aaa73317278cfe329f)
(br 136
(k 7 11 0x3d4634a4539d49eaca92caca287ca8ca9274c63ac74509524a546d718e54a321ec95a328f3a8f915f39a06c735d0ea511644cf6485451f525172f54184e98e5d11e6393b238e93f13a5c98c4e972f927ea1c0e5623d292e5ae991ea44d274cdee274f73d6be47d233d50b438a99722a68ac10f55ca3c2a58e5c9ecea4554513af714391a66274b993bd45c9061726b51c2d329f)
(k 7 11 0x22a1fe438cc8d130c58e9ae40c3abfd528b1728a91d4ae26476069b12b81921465fe8320640ca51f6998e9136ba8c4f841a949f7fa061298ec0c4e9730b519031fe81cac8596710b437f91e29d8a8322628683286637f94710690d0ca385a7c2e616d74cc94294e65391647d254f8929254c92552c760620ca329448525418831ee56494c58ea6418ca97aa7e261069f0994fc9616c1)))
(br 99
(k 7 11 0x10307da653649c6c23dea3d4831ea8f9589b23e3e07f4ca6c8325641a3df7111f64f925272139505eb2b49895c5c1e5ea754fc451e252889d488a5440d1e42d37254cae47d91141919257151f649c6c3ee7240cf595c451eb1)
(k 7 12 0x466369941c23442ce6998da9c7a8266939e5ea8f8884ca9c8b898bd5329b8d8852928f20e0e222f5127888f5878f58b9194552d83a3c455f28c91983a7447919838a9262997ac6d46b109f8589b3e4fb131539314fa4b0b4ca0ebd09942e4a88892c2c85c44217254c9061d4f7074f8fb25a9493288a544651b7da0f3509f83c9546b9)))
(br 81
(br 107
(k 7 10 0x2bd0f13220a99579154856f2921e4ed293a62a83a7456e0a1ee1eb91324f9273e4a5c1d7e14b252528cc1d5e0e2f9266a5a5b074156ef10ef9988ba4c990a58ca0e4e62ab12fd3a4bd395cbec4493f48d074c9054644ca32ef529051354660a9f5c888bd477bec92a52265299fc1c529325c9122667f055b91113215e2efb0b998863266330717227e7308f428fa9f8cc15631b)
(br 125
(k 7 11 0xc715c638cc8d2068aa3693206638892556e630ef4998f170778e3558a89d46c44b1d4a13d57c6c29f2d2bb1d2a991de5c91722eb9132ef578f509a38a94224439c54a2247d4cc558f3902890e5ea747c9d29cd1460a7281ae55e0998ace421c998c93b2662ae915e9fa471163a0c1dc9b44e5e226778f9de23e77c6d72224b91de19d1b8fadd8e91)
(br 133
(br 99
(k 6 9 0x125132af24abf2721733998821e735b0b99ca4b314483bce456e7271132954954a26e471f11f465318d88928698a664a1318aa6672ef)
(br 95
(k 6 9 0x3a48c92574a74b920ef11313c60e13a5cc0c4e9732792892a2a9d74d54749254c8995c82654ac178c7482932748e92f424e6b1f62a994e9115c9e29f)
(k 7 11 0x21ea713f0710f0b6913b93f1f098a6c6b399194e57aef21e4fd0647c92cc52213f253d5324c57a106c14653182ae4898890adc6ceea53063e13f2d83bc4274b93c53e1124aa7e0e48c92a27154d8ad8e9a1c3d4e3a435ce48c92174891a2a5b9ca7490a321ad3e2244da663a50d552f435a66731b091d0cc196a3a8c8f59cae5de3a4448bd8c8872f5d29d20ef106b1f69e899034fe8683ae506af)))
(br 129
(br 135
(k 6 8 0x3bc89925485297782655e7b53d2ca18a11f34330494ba6264551d4a60f3b28677891a9e4a25ab72bdd29b)
(k 7 10 0x485de15e7b89dac9b1137491583cec1365bc9494a5e74bbe2a24a2a62b3b83d542370722a90a268dbbd6e9113627eb753825d2c93a873b26291a6d7e1f25095198afc3c52946df298ade260d73b2bc4c67629e36b783863a945798e93236631261b44a9ec8aa4a895bca44d9434c4a129c6b8da65df1d))
(br 141
(br 131
(k 6 9 0x13f3bc1cd123e8893d8970f14e4a5de911133b8f535a7c3bcd629cb714e47c649ca6a51652ef878b78e87d12a449ad3eaf)
(k 7 12 0x8cc3c5795b18ef987905172f947878a3274c3d4f4313e14e911729f7c88929c77172c727e0a3e4f54ec609f29fa9c4494a4e5f29b0f94db1e1f1f0778fa3a282a2a6af929c7c9de1e28e28a9a9f6be515314c97af94147aa0a7c9dd3f13117265398789f2c64dce42265a9c94594c3c4892a254c64cc744889b87b1c27e824d49f8cabdf2ef))
(k 7 10 0x9d48422d6ef1071275172717278a44829275f87b0f9b89acbf4e8445f2829ad7226299c1de29f13a2fe527c84cadcc178c741ec9b968749ed8226c7b1363dcb4c15c91f305e23a47d05eba4b92b6509d329779eca1a4a2052974a6d5f0f))))))
(br 125
(br 91
(br 65
(k 7 11 0x137484479217f8ff08f45c54fe53cb90ef9c93990bfd2e1949ca3c4e62aef57ccc3f95e4783fcad723e515256972bc56cf99ca2dff2704499c7f5295e2bd1e0fe57c743395e3fc45730325e8c92b8a882c646090398c4572f71038e8f750c62ce6323e622474145524cd1c3f95f3b12b54933114e62ac7)
(br 73
(k 7 10 0x4548da2b3922ad726215248c6e2a6089b2c6e26312e9892144457c758208999bfc8f08954c6e2a750951d57212f1d48499c55fe4bcff0ff42a2b39272aa9d4136793ac742f92e918da648d8b91335ccc515959af05)
(k 7 12 0xf71af1b15e4784aa0b21455fe4441d53339638ff1fe41cf915258c551e713bc9531ccc4cdfe2444cc7499a42d78dc4c3287ba2a914751f030ef4ba26122f9818f70b6579ef034784b98cf709198c0d7223e6328e7bc0d8e9b)))
(br 99
(k 6 10 0x4664631a64b114a2e4af4ca6c5787b2460eb39579395ca643f8f647896a072b5fa95361151ec974caa4af11525d1eb141c4491817c519192e1ec93a7e971462a99419434cd5ee9)
(br 87
(br 107
(k 4 6 0x12104c9ee431141c9082ba66671b)
(k 7 11 0x22ae903d545918ef1df238aa65361333f236ef1f260a2b171821374f18a4dd14b98885f18b3727e60ae47ca2aef8d9d52644452c64749832109da95d23bd1e1527524d831541ce4304a223cea304749833b11e40d82754188dc5462b043bd1e22d03609d42aa90c6dd22248f60c5d261fc6d1543bcae35a16a50953ca3275145486464dd1b8aa6c529214a88dd55193aa4d331d))
(k 6 9 0x11e77c6c608f711ec1528b949c1e5322e583038e9ae1fd110fee912b74bdd363a51141c749264cc7488a0ed710560897a0e9d4caa516bf))))
(br 129
(br 77
(br 91
(k 7 11 0x92a56496d29911b3c6424958e893a44444cca54944c44a9294932ef3e83cbbc3ccad1e3bd1328a1ccc7a3cadd31511d43e2628f452450f95be49ba56276914752b2d219d229098e89256f79784a6ae5ccac1e279abc757e2429924263a248ec944790b3993b4558ee9089265228ec6ddf31)
(k 7 12 0x77c742e54e498ff2b2bc5497248c54c55dec70a97788ec4d5f1b11d43d2b24d2323abf2bd1e4ac914c491a3a31506bf2bd33252567ca62454a55491d44d5e21699246292998a9f24b44cb1d4b2b5fc448a92f22a455524854b2b5f842e2a5ec3d5ee9))
(br 69
(br 91
(k 7 10 0x3bc90c4c838839de9bc545a4ff92c2eaa832365390b49506485151073114a4cc95de25325107158386589a444c4c589894a933f4548da524ccc5de236479c60f1d0653f839cfd4e14e65106528e954921539cdde0f74cd52735f87794e74cfc53b04f97f8538f9455ef4524f331fc548c293a451f2b)
(k 6 10 0x41c609d23be0e8318a2369977a0f1d24a74854cee0e105454c54c9642360e60a9c6089d22a8f4caa6560ea46b0460a0e578c550a663abf))
(k 7 11 0x24a74c2c14f4344cef5ba445397e3043058aaf02fd5d5f8dade2646c8da644c4ea50d3f9491b4cadddf1d0589fcff4189897c398bf3f3fd4e4c45496315478a2a9315122338a9264e73f7783e4a588a3c9789d1e622444ea9909d1d54ae90a54187131452a3ceac10c12e4ea214754cadd7e09958cc45896e1d2ef20a8f54c558f2b)))
(br 133
(br 73
(br 91
(k 7 11 0x11b4443be7e60c74639ee3be37311de7f898bbe3663c546391d257211e27aa32aa9b67e2e4f11df1b1dec7989692372d3c5823fc77c6cc78aa646b8d7122959ae5d4c82e51b8ccfcc118f31ac88d98e9124a5898279236892a49f92b60ae68305)
(k 6 9 0xef1deaf15e5497235d0f110f75f8d7578676386bafc8e9aeaf31e2250c9b22a8ebbc4d891475dec78da643dd7e46c46e2ea50678b9331557ba48e94e3c571415063dc4595f1d27d7ec1))
(k 7 11 0x26f114c96e275d315172889d24acf15bbdc5c8af2e622274af748f15bc3c3bc27c918f8a9a45de27c5ebbdaf311ae54ddf153985ea7c5ebbc5e890bbd32af91c6c22b2b4c491a1e22444496622fd4b430c550d1f4c6223be37234c898a647792b4dd1f3be628a9cd6ec7))
(k 7 10 0x95a3a4fc94a2a431113e7c89f1ee221f31b0f98da43474747a94392a370f4c892a5b0f3dc4fc547ba364bd2987be5d2af12b7b81448da29458788d48be636122a2be42453e95bdc4b9f2a1c3d72474a49f290c3de2b7))))))))))
(br 130
(br 133
(br 131
(br 105
(k 7 13 0xa9a531528f2d25298ccc1515aa428d2441224cd6642969fd5615948c854e58d471f22a0f12e56e5594f3105f55cd64229c48aae674f0d72b66a2b4839984c9e34795abc389065c845894bcc75468b94897d5609921a8990a32712523fa0c28d123fae4252a9468ab0eaa94897d6e2b452aaa835781824ccaeb28ec841332b2b6b254ca4122b72e8a560891428489cd3256cc54f3f)
(br 81
(k 7 11 0x13f512c453a3a56ca42a4ca04fd4d7e89408b10839fa6556555314d63226b5326a99bbc56cfe531515e4fd6e1626f29e58e86b73284fa3b4308357d1d3f8685854f1d197638d860de5292a457a64b15584ca7d1d23aa70991a53e890b0d1d3e79ac573212629a845e673117227cf32b6b32d11657c84fe1e6569fe5215ea50d6b713f7d05453ea3de65a32e6294d8d12f1)
(k 7 11 0x3ccbf1de29c79a8478a657e3c53ecb0c1a9a522e499099968999f92b3cd835990889cc5211724aeb32d0c15f93f79ca5e2ab08ca53152ab215590d3c490aade63c4bf2b220cf3a796f3f899465213c53e2a72b51c38a77555faae668b035c918f84c9748118b594f9cd562ab3345c6c1599f973214189927c2e4ea4f9ae731171314a1d66a588529d4b19f89f294a199a0d56af)))
(br 96
(br 85
(br 83
(k 6 9 0x9fab9250e689d0cff3313227d099288ccfc9fabb4c50ca1cae7e123435fc0c4f839a463f1b10649452d0d0f0f)
(br 98
(k 6 8 0x8b4f89f57c4cfb27e121aba2d3e2434312bb092b9ad5d5e29e6787a0c99a0648441c0e864749f8d9e6bf)
(k 7 11 0xa33cc2393f132124fde6fb11a2564734895d5c99a7e87a57432ea0c4fc4890733a193f79afca993e266560728d11595a668e0d2a108394a366a2645ca7d02cb2262bdf61fc50531408ad9aa7d9613e9f93f3fa1ef30d75709f3f89f5789acae1f4341899a074314f81bcc8fc6d7e750be21e3e3ec9fa0c8fb2cfe0a5176868357840e868d9d481903a191f8da445194f81bcd7e93)))
(br 101
(k 7 11 0x29434cde242d38f86d5f847d0978972ad3fa4c0e72b7ba3611b4c9271f69a1ea72a6224ad43e2e2b43fc3ddea32660a398c9d0f15751832aaea334ea7094087511f9392524284d0ca3aa731999fc4086b19512a35c896c4c3f9432b14687c7c2254643de731788d328e369f)
(br 81
(k 7 11 0xada189f07346add12ef1f67789fade6e16f310ef5bd0cfb44a0c578b93c53e7d89f8f9473cc4fabdde6b1258e93f798929ac489c43cd0248ae52616e4f99427e66b923af146c49c944f9de818fb9fbcd12bf13224c994893f53d3747c44bc4b98e89921e1e3c55aa7)
(br 105
(k 6 7 0x152b944d1f03fae532d70aba26f1419ae9f0655b92b7884cadc359af575c8d71124889149c7e36a7)
(br 73
(k 7 12 0x9f27e449060b6751cc7f5c8835493f47d4e112f1112469711ee8dd04eab94fadc4a5321fc3fbcde2474f327c8ca4636122a707dd0435ca479cc522f71fd72bf23289a561133aa24959334fe3a56a9c7887acfd72831727aa4a8989fca4f126690ae6566ba188125656ca51b1578989ad5e56f1629217d8892ae81a2a4d5374961281143848851d52590921abae5aeaf)
(k 6 11 0xbf07d94a40c3fcfd0f3bd321fc734fadc296062a5eebf79a0c4f83fa0c449069913741aa435e6e89a7c44a5278bbc77a9d6e242d73ed5e2dc9bc6d7e8b))))))
(br 121
(br 82
(br 132
(k 5 8 0x13f3faac9fb1c5191d0c23acdd3163bbc9ac4c658933dd335fa3617e615594717f512c58f25)
(br 172
(k 6 11 0x18e9917ef109b98f2543469c7cfe31c1cafca921a8f9a527510ab31cf15f95a549842fde2c50bf99a3608390adc28e067bafe1a89)
(k 7 13 0xb72a2b4afc44ea247e5a990bf7895250d3f21a31e4f4717e21a750e6895b98f3b4cc84869131ee81946bf788869e2639d45d14663863cfd7e7b0eaab2a234cde49dac868bf7898f3b2061eebf86841adcbf7898e0e63f8e4c517e879d557474c82fd698687563a655331)))
(br 152
(br 68
(k 7 9 0x78b4c26687a056226c9f5cb2ca3093818a9266b97b93f40d46bf24299877a4c5d5487f34c78a2d3e0ce2467f03122f70e70f4d8d7137030f1359067f169409e28b0ef998ef908ef879cd324349bcfcadbbc77c0d46b7)
(br 54
(br 85
(k 7 11 0x24c81aa417c83488899dd525d0fe18e5f1fd0f9487f84ab487a5284c949584cd274feca3924e17e7f294996224ca7a7f651555b65250c87d3c3b97e4d89b2fcbf3fb293f40d2743e82b70bfb4d1cea99)
(k 7 11 0xb1126cb28c819ee548ef4fc9ba9f0351afc848a324c22ca3a79ee811465895240cef4c9ce520b495251a0e7f03099b4bde1a126ad08b3a8bf4985f2fc773fa65e2b709350893588a3568ad5485f9ec6f1163fadc5fa4d32c7))
(br 61
(k 6 10 0x49a65de65b1c43d9627d8ead1424caf44fd466387f2a5eebf21e9f93f5f90f15243d33473a85fcccc762aac638c734c63cfd26b9)
(k 7 12 0x4f89fc0d36b7125408ea314ba176b2ab0939996e2444fcfe99a4d5a22c8d2a2a115a4687f2e8ea915587ba4d63290f71fd9640cf75f88b6389f87395bdc4192677c0c9f9fcc75b893a069fadc24ce61f73f3f9142fe06878fb4acfe5d2a22de8253d3f29e9fa4eca31d2143e8e244c510d4853f3b8cb939f67fac8e5569913e4d887a7ca3a6cf22ac559ccc79f8a78912167e93698991965fa4c9f26deeb9))))
(br 159
(br 68
(k 6 10 0x9485c91651a6e1a1ac9b8f90d2e42f85fb4ca48697321959211363151651ca5deb7094c35ee26cfe1070d3ed46bf)
(k 7 12 0x1fd361fe560ff217daac779f6c705ac35ee2ac9918aa96384891aab284a921a7ba64fe43546bf0ad266b2848ad2ac6389b5b90d559e49ba3646e1aa912b3f877a3eb71eebf49886a3eb73a96299a08f11330d0b6cad32ab908b70c73dd32bf17e315435bbbc5f96ef502faac4ad06b710a4c946bf818b7132bf7bc36526d))
(k 4 7 0x9f92a56f743c4991b3c53ed30ee4f9dea3))))
(br 101
(br 138
(k 6 10 0x3f946ad1de7305bc3cf7958a377ca45192987aac44d194f9dec7126265564adee4ada63bd4624c399469963d851b)
(br 82
(k 6 9 0x3dc568d34fc242fc9f939ef37127699ef0d1a61d61eab15a5fa1e24ed328d3f1b13110f093a89f58833c74849d454a7d26c7)
(k 7 12 0x27c4f89f51c9c84b4c95bdc1472da0a530f1418793f1b1465b89f13ea35c8935abc47793e23a56d9c9f4acef3f8bf7b86d0754c912f1041a7ca344ae61e17e4f9568324c4fa8c28e4e2249990b4c3fbdc24cf6c7b08d30559fd06568b931d3f3317e568894fc9c56bdc9484fac44fa257263c3e4b31)))
(br 141
(k 7 11 0x93538d74fb4c4f9255fa8c6b8ab34c3ba8e3e43486a3e27daf41063a6e4b0917e24cd328d3f19ada948c88ca9c909ea13e56d66329ba18a315b414740c5aca6d5b199b8264e6ab13e127aaa652256a4c244ad4993e1b54ed30a736912a38fcfc56d4e5f9af15)
(br 146
(br 82
(k 7 12 0xad314256d38693715f0d51a247b8e649c5f9af033de1a1fcbf2bd5644cbf26c5f8ce936385f95e81435121cc45aac45b1d8a9918e0af62aacc7818c77bc64106a315ead9b8ad558ad24c26d3e56d4456ac58f09)
(k 7 13 0x2dc2570d2e56ed324e878bf84a8c4cd033dd7e2e5a626c936390f24e878bf8199c879b47b55849c0c4fb4c1b64e81a6640c4cb4e1eab1564db1d5a49c948e64a4b93f98e55ccc55c3c59d7286b4c6b9092e49b8da992257e50e1e089a5a6ddf0321e27d7e31d0f40d36f75b8999070940c53c3c2fea28790f4c90f2b6126d17e5b89f24ebf49a254731))
(br 86
(k 6 9 0x11d15e51c641fcb528d5f290ab8c8af949b43d9135586b9fe067b9462e436aae1f310174fe87aacaf4c8f78c878902af2ae12a5)
(br 82
(k 5 8 0x9fa0d467ba070d2068788191d505de8951bc43a857c0e32848a731490a1e818ee7d9d532ab)
(br 68
(k 6 8 0x78a427b873262f18785fa1f3181a6c1ccd77785fca5ee1de4cd07294855e9321e3bd03025bbde30f9891d4a4175728696394aa67ea3)
(k 7 11 0x1dea317e1cca377c0c4ad06f709955c3c958ab8ca4224486aa429d564da663a2647b95e9b28c2a4912e90a4ad329394cfc3bd468184fa0ca77b8f10c23aae61e2a4b94b462c842ad0d5483f947310f1184bb595c89384c744692224442ae4c5acc644d9220ea5ca6ec610ab0cac419369149ca67e7b))))))))))
(br 123
(br 121
(br 143
(k 7 13 0xf928a6b256bf03694b2b27cb61c4b90a0ab28f5bd6cd6d3236c313e928f92c2acaa2a2a949a28aa53893f515723e439cfc788915c889113492e52e46d0d3c4b92dd6c3c897a489fd24be2933f388975cd156e129b1cfd4528b1b618a4a573115a2fa4a5250d3c4e33f09f47a1a2f5e35b049a5731a28971be7eb969a6c2e52e2c6d32a5264c4f9318b549d330ad12eb99898252d1656cb)
(br 149
(k 7 11 0x3984de8af94dafc5658a1ec835482e50e0e33f3fa6c928be41a7c3e56a5ca3da611f7f09b38cfc5151e20d734f5b94504994b6917258be68b2f659692820993fa6ca92de533f106264a96589b2a4995ccc45b9722453e528b716e7f4cbe57f0d)
(k 7 10 0x26262b1c4c58e2956e8f03fa95e243d1b5b92f43da69b06b1ee668dafc31d4a4bc949e29b9fc2fecf3316e2dde226d730f11a9a96ec798b2c2a4c520cc39b892a530f46c8790fa78a29bc249fe6ec308f2e65e87b4d364ed1b5f87cca426d437ca4a1d4612c66226ca93e49794c3d970d)))
(br 101
(br 135
(k 7 10 0x20cc334c6384bd25317a9293c48f2de4b331ea0c68f26e4a12e4dbd45294e4dc94ee0a539a3c971722d33186931a2a6e2f4314a264a554846a0d339a93324a23eae835b82dcb939a5ca0b042661a2b48d788972dd7331071528589cd4e12d2e20c735b8184b1bcd147f4dbe6860e6a70812e4969b132528735ba3da72b)
(br 86
(k 7 11 0xfe538a54b895a5c3fa2d6f3312e4ad361ff2b5ba0c53852cad1647d3b0ff2b4d8992952ed310e4d878a64fe46d16c321a21e5658c878f81b4f198cac92898ae6574f0f195c7cbe45c45ac72f47cde28ac1455fe4c4989f30d3ed1f05f989f24c63e8acacfe93)
(br 149
(br 65
(k 6 8 0x50953291426111ea19d4979fe47ac45b89925d722655217e75528a53e5630d052afce62dcb1478b12a58f15)
(br 58
(k 7 11 0x14334e1a1e3619abe42491e998a52dcb12e68b190c18c84797ea52a6b57c88f1330db484cbe4c15cd040f149ad44cac5f28a849a9d832905c97ef9a185cbe5158fd24538935f91f14abf39849a6d8e0b17c9338ca151e2869b0be43a4d7331)
(k 7 12 0x8c95231d4ca288f97e9b31d0c26e3e2d4a92951ed31421175a962f9454c11f260a2b4f478c17f8f93048916af18fa4c1fd322dd35133193983fa641fcbfab8a516299a294f3fcbfb49ce8623e4791f3fa6453bc5a64954308723e3298c7c458e63dafe6659)))
(k 6 9 0x2931b13749c54294992491b23d37368bf23e67190b1cc5324dce62e4712633749c3449d3388a36f50da49cfe4967649c45cbdf616254cc44dd52c129431cbe31d1e2a4a55fc666683))))
(br 105
(k 6 10 0x14af12e48f56a1f25053e669dc955a87a9c359114dc7c43d4e127194785b9268f3586096e788935ca9c292812e494bc55a9b0b6172934da3e5e17278a9c9f2dcc514a4a56f0d1694654a60a3e4b2b)
(br 97
(k 6 10 0x26cfb0b75f89aa5df617e854dc6c24b3353a3e18f254bc97a23374d81f3434986f48a9c8fa6e3646c389064243fd666e6527e1fe6e8db1df6ad07f9e3431ed1b539370f)
(br 125
(k 7 9 0x22b1b0938cb0446506454c149ab45c89b18230522938d93388afc52881a6c3dab42662a3da0e22c72228d8718185ccac456569893197c0d3646c8d91b95d2460a2a7112b98898cad82b9499192570d17263c4440e8e95cbd06b7)
(k 7 9 0x2fc5ba6c5796e4191146caf2dd374718e16d6e2867b1ad1b22d4e4c5291378dc6431d4b254dab42d5458d8f92955a1ac836088a92f52a6d8e294499328ac6c56632c15f853906450be2fc8f259c49797e7f96c7f90d454f938a2c9295e277575fa7e2630d2631597a6d6f2b))))))
(br 98
(br 121
(br 99
(k 7 10 0x8b2562fe4aab236931ec5892b44cbf55889aac95a26ad3c8932ac7b54889aac959de7b4ccc428f2d24e878e7314c89ba272d11f315490343c2fdf689c6e92a524e8d97e7791b7d83faac27de28b08b5464e8da4e26f9)
(br 105
(k 7 10 0x47ab4a90999c51ea520687a3625a8da3c4fe52969e27f958a50fe3c4de2b4bf3f8fa6c43e1a788adb5c529831f8da7c14a7ca3e560719fc6d276b93f13f3fcb492ccca3929adc3e0e4fd250b50ef33ac88f21e771fe535b0931c5313687f52d263eab)
(br 85
(k 7 11 0x4ac257598fccc9ba4a8988fa273113254a942bb339ba26c123e27e26f93fc9c2fc9f608a093744e6a9f2fc9aa831f7c94949499cdc23493398d7459c67f1b099d3cbe1372b3f8a7cc4f94784cc941b47f9fca48887392ccd7f0314a7c94756d3689826e7f290ee10e7723ccb49262265f21dd83418f92d125399133fcc49fca60f0f)
(br 97
(k 5 8 0x1167f4a4959168f12b9493f86c0c4dc3c0d699a2c7c9fd5a22c7f56d3352bc4458f956d1f1b)
(k 7 11 0x19d1e2233721a92cfcff0314b1b060bc48b93a369f14a27e60a4c496a29b81899a7c1ecf93989927ca533a6c174713e49bb04e6938dafc23cf19390d0ff2b81a1e1824adf3270ef4fcf930657031279f8671cdf260c6d2656cf926e3d4cf3f26e9fa8f03044a463f0f4d84466e1fe5677c0c89a6f271829fc6c11b7ca3e567da0e77ccd16b7)))))
(br 105
(br 131
(k 7 12 0x99a2c56a3c388a51331b22c8da6677a267b5488b1fe6b12b9087f35e5a7158894ac48da655a970d61ac7b448a3a66712b52e52d1b1872b47abc266963c51623c52bc6561329123494a569aa3e36a7047d4c87cae6a2426b10f9ac4c47cae8e4843ba6494ab28d03fd64e22b54f2b9f82a49998c5498a6af11332d0a74cc869644c1c4993f95e47cac4393251d4f47c3c4b825eb65f29ef238ab666ab)
(br 96
(k 7 10 0x3d8d74f23e7322623e564ae36a92568f8e252ab47f9e243d1f11187cad1e0a71f2b6d744e369f095a77032570f4787ca95e226448a7c47ce6938da9c8ba3687843e9f250e21fc8f43d4a21e791cd32a795843eb653c6c496664a61e8f8f8a727e26ab)
(br 136
(k 7 10 0xa556e36d712b35d6a126accad1f2068da67195284fc7c20c7152cad528f302525193089fb5c27d025586947cac4bc4ed223647a7c23e568fa4d52ad11e53a925263e44cf622c44d567f9fca3a3e73528d7242486371f0834f91f39cac4fc4d2e99)
(k 7 12 0x15253a3cff12e1b4f14552622a9325c9644cef3d8869c51623c43d2d4546d40ca487a5b0d3c536ad0ab24ce29895b1c54a3fc1fd4aab4c843cc443d0e38a951f250adc7d132424856252b5d2e0ffad9371f44c48b5d3e25c43e562963e735389b0ee53a4c7b0a748a944987d2053f152928c92b44d3e56e1a97568adb5c4489f1c54a8ac7c4487152a2a2d4a7282717ccad1f1b))))
(br 97
(br 86
(k 7 10 0x95c44f10da2654a7cc9c898478b7949e30799a2c4ade255d293fc8f8a849bfca5a568f99abc98a924365226f5126e99a533f1323ccc64a4c499cfc95c56230310e23e5623c479fd5647d370f03e4b636abd2620e7729d222bd1e2bc99a3d171b)
(br 135
(k 6 9 0x1325b8b12bd1e2dc39a654e2dc88a0e8f25cac5b91e9b1320a795a3e998888d12e9923e0eab10747d2e4d8b712e39a654e41d1f1b)
(br 149
(br 91
(k 6 9 0x444999fca42be6e26653151fe86c9c338738a8fe53c0c92a224fc8b2be521adff330918a891ad858a3e661ce3e132489cd4f1b)
(k 7 10 0x164a7236999498aa42a10d22ca944d87f5f94e2bd3341aa425ca78d86b47c4692e48a9e7e116bf29c972bc4595e4b9c6670713352915889338382bd133314a918da3c0e6a74b9118a845c1c25c8b2cc466612e458cf11938a522b2f0fe1fccf11818458cebf26648a3c4b89139a9e3699))
(k 7 9 0xb793bec0e6b1a95320a599a2e0e08f529c4264e6a708f52d8e3622cfb40c44c6c819f641d5b8dd8d6e9111e40cfb7f82ae7f0392892ccc97a669fc0d6e8391329c29e0f21115498ff0cebf23eb620e7353a4492cce371d))))
(br 129
(br 85
(br 96
(k 6 10 0x4aca394b949b429f2b0b7374797e2b44c95a5b53d5c29d162a526468ff2fd33211f6a784ca9c777f8592ae234e6835f93715a5b4788b23c88843529428357ccc29d062ca94cad1f0f)
(k 7 11 0x22ab50abc4e3a3e51595a6419d0f1fe7b0e6476a2a54cc945252da388f05b47cad0f98853a8e7b9f898899a7cae2b1109b2c8f27c9191e494a3220c9b1ee573f0e2f94683988b2cc64f95291505d3f9374ac3aa9ce6a514355e3af94cadc23d253c88f53cf643d4f2f87d9114d9fcb50774994e2527f4d9b44a66e5f9f88f13f53e57118a87f08ccde7e4969e8b5285ad0df2ad))
(br 73
(br 91
(k 7 11 0x86a32a59ed1b23217e41d8e532b0da339372fa6c3d8a735d13a589fa430d2d32931e564bcbf4dcc45787dd842fd2d32c1015e33ca6568997a367d89988c540e71916b1da1894cac95a271d8d91322b2b16a63c765ef9)
(k 7 10 0x494fead13f92a223fc8f60a9c8d8914c8911cc22dae1a522a10349cd22a760afc20d522232b223153e51e1524ce3294cfc979293fa665ac547d8a4ad636f95692925650d1149697330a720d5244c8582af13695a4a22b2b88a36c7))
(k 7 10 0xa50ce578fe8698eb70889fd3318321529331ae54a657e22256582568f6a55389ba76d73bc959119b91378ccc56889528bf23c52c35327f26e1df3b276d7b788dac97ea75ba2c5291522b114951e1fc3f98ea55683d9fc494fed72fc39a9d3225ec72bc789372fd0f39a9d6e9b)))
(br 125
(br 141
(k 7 9 0x1130a92657e152752b55f3322a31cbfa387344e3e9b12e6385ad0c7344cd62266716a97256738f85fd64a48bfa39d44cc744bab666ab097608ff0e2975685f12f1f3fd6e22c915f8449831d07120469a8ab55e93)
(k 7 11 0x54a933f2bd070935b847d3235e0e60aae7e1cc831829357c844dd07126c120ead57888a0c9315e15e8949bfd6e15ec10c14565656c444de5656c1d573308324d5a0ff49abd821fe831fe86a4d6e2b4c155c9c4cd322b44ca0e2ac7))
(br 137
(br 85
(k 7 11 0x3055f4b20f1512b2629f838ad12e3fb05e3330d74ba4a222a0cad6e24d1f1fc7ca7d5a22c7f0fe9f60c9c4c426df24b9e52d568792644ca964a2629aa5a9719c9a9fe0e20c409069f60c3c63aba35eae2bcc71ae31d7e8b2e843d32972a2f9869070ad9487154a5c56be56a102f912e99102c10c2889ed3f1b)
(k 6 9 0x132c715af1097b1d5a434f131d6f0f1322b55e22c8a9f23e6b71d13e5f95f2b0c70f5b89ba8ea8be55b0811f53ead22a7ca658f1b))
(br 73
(k 5 8 0x8fcfc8fb0449e7e7c87129d8223ccf2b0e249d32585823e61a92c742d63e25dfead)
(br 153
(k 6 8 0x4fafc4f91e53d0c39cdc4f91e2b4714b89f39c7c43e5250ea213e972bc4f9ceaa0e657a7eb307060a7c8f259497f95e1ac4591abf29ce72b)
(k 7 10 0x10f35c4794f2b0da2be4287c1c3398e099ac97ca72766b9c52f1f09f3594e2bc8f27ca731897908c112547d6ca4ac71f12ea7879073e4538e2975ad0c2357e25c996b8bf41cd722b2b359074ac1c60e1dcbf60d0e8e12b46adc46b04a991a5554987a663e2654e73)))))))))
(br 138
(br 101
(br 73
(br 86
(k 5 8 0x133109939fc899f6a31463f9df291a63fa3eab3fc3391f4b84fa8c973e92f2267dbfd171b)
(k 7 13 0x63a64778d38fd8c8da4e3ecef998a9639c446d8f37093bbd162fcb523d1f23293953558d8bf47c7f23d821f4a4c7c4456a8f6991f24e69a3ccf2b0e6388ef508c70e31b54847c6d121c4a9182a887f939dea124e8da24ce34d1b071549848fc9c4de36fb3ac746388f34cc7959337da0c31cba8d8a50cab1b08b10758faa6221a6ff23d829f))
(br 63
(br 149
(k 6 10 0x1f3554c463d2431c25ccd5277961939292ada74718e124a9949536090f47cc756855b4d27b0cd458a3e6396193929585a6b713334d27a99290d34c95331a588fa1f630ab3eb4e9311)
(k 7 11 0x3a95a3d93e97ccc23a9dc24892762b6a6996984f94528b4987c46671f21e52535518ad6985b932609cc34ea64faae670715a5893e4dd6e5244fb4dfe127a3d4c49ec23feae9f5591d16ead15256ac29f28e8ea658f1315218c734c855ccd274189398e998e8a33fcab08b4cb1d5afb))
(br 83
(k 6 10 0x30d1312b2b6325482dccb0745ccc56a8c28495c7d122a6ff27d1627d19025aa4e661cad1f1b11e7f87f91ea960c3c4490e41d2b47d0f39887558b79531f43d1ed3)
(br 68
(k 6 11 0x2dc21c9f51cdc2fca394a5bbbe668f8b1264b7879cc61a4e27d46878b0cada60ea4fbbd2f99a3c27da6ff1134d8c6458a92de3a0e69b2dc9aa3e972aa69a3e560a98fa8ca096e69ccd3f1b)
(k 7 9 0xc737a8c639469f23e9b09f69855a7d464ac96ccd8e830ad27dfe0df2f3fc89a7c99bbd8e8b1a649cd335856a8e3e4ac22d8e77ab434e229f99a1c1cc5b256b58d87320d8e878835181d56e9910646656879c449ca995c46668f)))))
(br 141
(br 83
(k 7 12 0x5d265071a69f051a3e0ead146d70b59a8a94ccb5a48c12b439a668b2b08f5693e55dae26ad78984997e8babf4922e978d347d1656224ad35d2b8f96c5548fad82457f1928cd383a264d549465ae15651a44ad146d78f81cc8fa2be41cd53a2c645588f6991f23d2749959c48893623c8997e8b17e735588cc0d13498af12273618ad1861cd265ba445bb5d4737)
(br 73
(br 125
(k 6 9 0x16e5a9d45489b4cc745f96e912263888f2be6ead23223aaf136bfa488f26e6e2fce2730426ab333a838c65220a2aaaa8a324738abd5ac1)
(k 7 11 0x18e912b49f13e8f13e1467d2853748afc4f8a29f5555782453699304b0adc264fa52519aa9c57e584b52334516c34c77494dc699c51f2b122b0a22244e24ad6313f37122713985691ed31473715a7160c7c4893e388715f828d227d47d6e4745fcad3217ca147d5a2858313))
(k 7 10 0x22c4d87ddb51e26ca4a3e561468f6bad48f9f626e6e2dc5b93361a3e5615e28e3e9b1468f6b9cc8f9ae699072c71f34cbe9b8b73e4992b6269f054ccc4cafc52666b77d84c9cca396e7dc0c47cfb5bc4d363ed134dd330b7949332de932b13647c4dcdd6e916189f2932b16ad7698b713e8e8716bd2423eb62bc8f9b91d0c65296ed7a4bec2fe3a2fdae1aca4b5d3f131865b9ae293094fc7d4689)))
(br 131
(br 105
(k 7 11 0x15b3311e35d121fe47ab5334b11e2a49928d127b0ad3fc8f3f94e8988f11e2c6aa830ff38ab6668b14e29d3206b57a64974085690635a6444aa41cd52a79488929c2d6c22b4a52a4b5a9d242dd532916e53c451f2b071568959c51e2644592ead5888714a8f0fe39a654eab)
(k 7 11 0xb129494adc6ba52142569af494a4fe17e6096f7944a044c95a2bce2539312dc4c6975129687cd4feab12e0b14fcfe8357854a32832fc7f87fac506b712e5782c906a9293353faae6629455aa49915e569aeb126e8951bec2ae1e2221cdde23e735bcfc53c3e56051a25533f7d8549ec47cacab2567308b5b9494a45bc451e2dd321de5ba2d5ab11163d931525de256adca56e9aa2666c3))
(br 136
(br 125
(k 7 9 0x26c8318ead16a63854b1c54aae668f15a6ba8c6b92b4cd06b716e26c47aa4b79585ba6b090af47aa55a6ba4c5f96e31cb7418a39073118eb1d26561c495a0c30cc7549314d61337569374fc58e6e9fd25ae7f)
(k 7 11 0x47aaca4d2da71f252a492915a529622c4f349b685f95663d255224cd74c49891e24daf495b85ba4e9926a0fa995bca4508a798aa43c8691e66a1ecad54893294995bd25862d4a3aac265364194e47d4c47ca4409562ad321af295b91f14f0f47d25a72b))
(br 151
(br 105
(k 6 9 0x1131272b5ba2449ab43e52995a3e25c6ba8c9b8986bac499304ad77a04898ad778936bbfc26e3e52dde133314a47ca527f29c988a92b6524a68a5aa4e568f)
(k 7 12 0x934c96ec70895b8ad35d265889b2b51d43cd74089363a8c3f8f6458b70fec74d8bf29c9331c63a6c3f94e18f214c49f8a3db55523d132949ade5613645a64a308f4593628c9b448ff23d4e26c4fe532b55526b712b49b1ddf031311375581840e531d43e260a9244892c56f290ef2de528ca3c589525687f252934cb1e56c3))
(k 6 9 0x1feaaef10f538a71fddf2b2562a61948f51a9e3228c4ae52a777c0c498ff618a5112b707f24d7e1fc936b8d735a054614256a4c2fe325ba9d5713))))))
(br 88
(br 153
(br 121
(br 91
(k 6 11 0x29265c7c24ea37d99627c8123d163ee1337121959217db1c34d2624cf24ad1f41ce61acfb5191f0d7214bae49592183921425df292561dca29ae3e17df71b)
(br 105
(k 6 7 0x2e42f8fe4fcac2065228c975cbbc25c819497217c989fd57070778d9495154155824cbe35a5d731f)
(k 7 12 0x7115a92ca42f8fb3f91e49e3e930fe4c4be3ed2e17d0f83d1c23e771fc1c4771fe873f3692b13fa19531f3ed2e25c7f292b6aa60f111063b8be47846cef1f4b855a5ca98393746c22e6e8f52b0c3e5568d9279592127f1b08f54c45f625292c25dec70893e4a5478e613e8123d1628a3be6e94cc50708187be4fe49cef21e6d08f54892bbe12a53e58ecb)))
(br 86
(k 7 11 0x116b712e3fd164988b46d8efb09f899117d8fb77a8c07fa1cfcda50d1b4b9294d51b7c91b83aac23c8b8385b11e8b778c722d6e16c5b91ec728c2964a88a0e8ba7845a9451be50723b0c8f94f27e623fd1b5292b47d2f46d2e28cb1a9e9715694a2e0ed321e15663c24fe1fc2053e49b4cbe15384a04499171b10943916c75287f116d38384fb1c8da2c47d0f389dea30ab879fdf2cb)
(br 79
(k 7 12 0x2e4c711e83c6c49483c454612183bfd32ab11f4ae2244cadc7e36d310f426868d90f46c3f9a70992892a04b924a102d38897e620d24088cc948c9531132a8cd31528c85f58eb71b23254b1d4a0f2518ff4316e69c6df22a48b28a909fe0ecb)
(br 135
(k 7 10 0x12d4f1b14e1071114e3e51eb71534795339c1e5625c428e24ad4339a9c3e6565260ea1a3e36c308da9d0a46d32256835b946d323620e8644c83518973e51e07988a3c990a74ae6a699357c94f524d3889c60eab16e538a32acee1de7cb1c31ddeb7419292e4958be34e0e7caacfe444890efa4a12424b6a51de2ac4b2d92b3bce23bd357abe51ecb)
(br 149
(k 7 11 0x23c14aaf34d0617c538bf3f10669a5d32186a547c444b95e2154e186a5186f947c6c1c47fa65563bc459115792e7125288a649aa3d86242889c488a65a70708b2bd3f418838af88a0df61cc47a2c3fcc7909ac8d9194a64a4fe224b61835c6c3f92eb969adc21e3e22cc7778529457cc6d1e223313e477c1cfecb)
(k 6 9 0x16efb11e8d88da660eab08d9c6267783b8e2ab2426b83b4c23e36cb206146ef41da641d564bd070b784c45f63bc2f9de3fc1d9611684c94d314acb0cb8492197bec7d8d3658af55c1eaa83))))))
(br 143
(br 105
(br 131
(k 6 8 0x149156d725265956f34ac29e560ee39a65570f055b5e962aca71129795c844852e264a712956a8c56a5e8b1b)
(br 152
(k 5 7 0xb51e74524a2934579cb454d5a35d6b0905ca6c58cdaab79c3c4c996928ab1124bae5e721)
(k 7 10 0x28a84c44f30ad15b0d0533ba7e8a1e66bc349f51c6c494f3968aed04a3282a4ad6362dc8da4b49136aed061e46d2584a244ad964ade64ac53d4d478d8216371921e224931264496e374923709ada944865649d214ee4a50496d24ad8ab26ec7290972967621a559c5253689b2e436aad332179858676c08a32d6a22825ad6d61a29c40e699b0c86373f)))
(br 141
(br 131
(k 6 8 0x50d2e12e711fe9939aac23e1e484a4c3d2ec30cbaaa5219763a488699663568b1c64a92dd3e4a5494d5aea3)
(br 124
(k 6 8 0x32cab073659864d5570f1267995643c9599d96b513227d9661926c709fa88f32b6525465a9a8849c4f31353196e9f13638ab692a3)
(k 7 13 0x39b2c39b0c9ba8a27e821dcdaa319632cce24d8e13f1915a4fc243b8e3495189315a6ba8c21479264798eaa9a08a38cc3416e8151a7c1c55284ad52e26c930f34d996b514124b094dc3ca3aba9aa8243c9f2529ad8e924954984a8d135b04c9cc3992779a5d560ce4baacc7498c721e736188d2049d9c438a94890d6538e244a64126777995a6b9b5473f)))
(br 135
(k 6 10 0xab21292a8c928558e7110a2a9d4939c1e56c309fadd362874714383839d0c9b9fc4556f30f3948c321296c4c3f9453ca5a3bccef3989494254a4c52d25b437c85594e7328e0ecb)
(k 7 10 0x65b1c12eb7618c326c5b8e2732e42c74938972ab0b94d9f6077549b556a379cfc618aab2c32eaaad24ad74fd463ec10ea356b2d8f0903e49756c4d562b4889412d956d73ed4628d2b618c31f6a30a3147313693f4b8817caade615a4f9e62e4c795cc4212ad51a959727))))
(br 163
(br 101
(br 135
(k 7 11 0x1293d5252d249692a529246e422ac3b9dea31a6a794c1c27ca1bd4a1c365a276a343469bbd1394be463a52276833cd131e641b1c733c8f30e63fd0e5a44c5588f7798ef33387313639ca451936b90ee36aada731)
(k 7 11 0xff07069cae6234e0f210434ab31cfe779b4479292e5265587d2a52d6388f22679b1d165f98888aa45189363c654b270ce699460db19152a49458cd6d4a3fc51a7e0e1bc5a98e51a3c339a644d8e464d351a7df31b))
(br 105
(k 7 11 0xa71e629e362dc26cfef390cac4252728e22224f98d88da5c46d32f922844c6d2f494e3131164da4a26de6ef25292a5e968f38181dea35c9ac36aae4e4952f28cb717255bce420d61ac738ca573f56e36d715695838932778781fde6ab099a2cae421f4a7089578972adfe6b15e4d5294b4714852e51b5e3707)
(br 121
(k 7 12 0xff0346c227294de1226e424fe361acfb46e4e2530977a8c0732e67f2b9089fc34ef0d73fcae0610681146b923e4e1f2b54fe360ee4b8ce9b87adc8d90643c45c9e2624e8f27e839591b49c46d27478833fcb5f64fca3256932428b77b1c9390f12795cfcda24e8f1f649e573f43d2e4fca1c3e0eab)
(br 129
(k 7 11 0xfb14938cac434868e6995b8b721b435684dcfeab106c71f64593641adc39956a788cc48d8959f64d8959f68342921b089b22d33315ba241064d9c443506855b94f4355a0d7359f6a315223c595ba2c25a6c579ae9388a945183fbed6e3ee5e4ac63bee36f9)
(k 7 10 0x15e6b22c4baac1372f2b45289f98c452551c244d92541d570f13e8695e2648f1273f1ae578e61ce861529f89c1d561f3431f33710f27eb643caf0d69f7cc4c2929fada7ed71564dc714794e16e9f35835abc8ca7c38a3daf0751c6c18f3188845adc77a5ea3938930736b96eb531c86883a3d3f6ba8e36fb)))))
(br 131
(k 6 8 0x4fd130b7798af34e57211e6152a730e5622735132d3558a7c4c53cac2dec73b65c3c25d5643c9fb5d462ac8b21ea31468f2188d32c4bb4c4fdaea33587fc850f2b54f1b)
(br 124
(k 6 9 0x11312b5bc0c4ae0643c40b5c99256b769cbc2049594f350fe53adc1bda644d6f2f87b2c43eea428559967f56877c25134989bc9d131970f5bbcc1370f8986b23c5ba9c9fa4e571b)
(br 152
(k 7 12 0x6d4441fcefab8efa5c4c899963bccb79c9c5461a958b76b9e621a9b29c4dbcc4194f2b16e4ad26d79f8f310653cae5e77826dae1fe56b744c0c89936559134ad8625711256b76991316eef7989599d0914e29cb744b4d970f)
(br 159
(k 7 10 0xff28cad21f112dc87893445256ba56d30ab4355a1fc33a4c56a9cb79588896e9b28c95a4dae30c9328cb744c0c29e5626cd328daf1b12e35d4634d3609b929b5560d351b5c9b25697888959ae7f028a665646c77a5dea6b5b92b1a69b3bc3f92195b5d26f3)
(k 6 8 0x113425270ff29c8f9589b28daf1b0a36992b495963cc8da8cd358d6f0f1e63cd0f959431e66b0ad2db5e260f389c24146d789c9c79c3c50a565386bc4d2b5a887c4d2b44c6eb697))))))))
(br 83
(br 153
(br 101
(k 7 12 0xc111639c6c8f91f8d8559e2c10acc7cbf39c6c4791755b4cb32b1f260a2e07faacdc4991af18f85fcad258dc7441de24ec938d9132ac838b789bc4fe3c47888f8db05a69f0fe9491f5589f1271f8d8259fc4c926d30fe45adde2ad11a3b88d20ea9948a1982699fc38871a1a5c445313c87f69a35561c48d0e3350feb7788a92dc428b744c6c294b749513093989f494398556d27161cac9a9a654bd51f0f)
(br 105
(k 7 12 0x30416e1eb70889532b87a3c88a0e24a97a0e5d445324992b16c6b5bae489a5e2631347e4a51cad1132b83bc416e47c3cac8a547c7e4a44d1f0c321d1f0f888b511e8f9d4aa91e8fa4438ab43f85f4784c5825943c3e0eab2568384cabcd646507089618a557cad1e0893b95b47c3caccae3f1b)
(br 97
(br 149
(k 7 10 0x4944bc4454e1f07252568929cd6e2a47116e549ce0e1fe94d0e233f24a2962223d2183abc78839ca4a1aac90bfc3f8e650d12f1b495726b07a989aa32ab3fd2988b04284f6478894b9214642257938a3254d4c5655d2cc44e71b)
(k 7 10 0x35956c115b47cb639c6c84a0e832527f91e818ef28c7f788a19fd565548f8dab456884d6e5e3c4ab47d1960929252f111a44c264a27f258dc7498865608ef41c54c4c78d0cf641c7ca0e09e719fa121fd83435595947d1350e370f))
(br 85
(k 7 11 0xb709f4c95b5109f3fb046091f56c2418c9716d092622e569a0a6ac1a1c3c3c9199fa122644c8a1bfcf73f2964a2573f4662221f314fc4ca7e52c44878a57f89fa449fa64e7435b8912ae1667e20c752457e53d1f19092a86b948add830328620eff182a11fe8f4583feab074ac56c7c568e2b54b8aa8d70717e3066a5bcac2dd5148c7c172b7305224cd0ce71b)
(k 7 10 0x24e12b910922cc15bbc42b526469252b683a868fa450f5bc6ca585bcfc1ec8f92a22af2863fd6e23c18d727fd0d5ec1959093046b21e779193bd43579ed46304418c19595b254449b84fe4a8377a2624a889ccff95add1703)))))
(br 143
(br 105
(k 7 12 0x2e60e264a524d832b4fc4fd2f5b9961967f608ad2b32b83d2c9d871a5c244fe22129acd160f0f1828393e26e8e2dcc16b8cb25ec19d824e5ec14442349118289acc1e5721093569223d4a49269a96d1226aa2d6c5dea6959c521529530e7472427acd4a2ab32b8389924c2464215a939a9dc564934895a6b88f2261f5327643c919aa429f093a2cad822333b564ac893b0c8458572226b2244d794bd67f1b)
(k 7 11 0x30465c24305e22b4d784a8c39cfc1f260d0d560c1a1aac888738388f2ad832b618c3183131834365c3c65986226a1aaccb16a488a91c55a93075245219583ac3437a6a8987b0d2e1329302fcfd6e4c895875aac658291159514a29d65687b2c54d3f90a6e48490a4656514a9be45bcfe1ec33989ba42a2b0c4996f470de3ba7f0f10a4787149ab446b5d471b))
(br 141
(k 7 13 0xd72b50f2246ba1ec123a87be47c982569af19111214ad5a8a98790f448f10966196e49933457c8a29b50f60cac08f5b90f469744696e8510aadba8ad0e6991a65ba168b0712b6592b5a94323cd74486bc95192ba34e8b2b608ad43d192ae24e8b2b7c96c498891cd8669889214a934d8226428d1a54a84519536190f2bda75523a23a73619574383c8436a5647aaa20ebf489aef5)
(br 129
(br 96
(k 6 9 0x2de6eab0b7929de2a49389d2c23da65588f112d75bcec2feae779575485d24da614b2dae42dda46bc856e2434752e232b1575a457c86562dc1edaf4b5185ba455743)
(k 7 11 0x109212459a72f1a6424d32e93752d2725087d2c6ba1f3b4acb62ae92d44a5c266eb72968781b6572f43da652e13110934d856a4e565592543cd728c928aba1ab415a4c9526d1ee571143919434d72225bcae6f3f0b79582b6333f42686f9))
(k 7 10 0xa5abc5ba22609113055f2132c578ef0ad77b04afa594b28ca5ab43be96d784c4c929829082ca1b218382dcaba39af0989b4c304839119f8b74d58359182a9618c32dc5695e60aa62618227eb797cec4949fc449a88723d0ac111e264e643c1eb241d1154cada70f)))))
(br 143
(br 68
(br 105
(br 101
(k 6 9 0xa906f5aa94970799bd6a3ccb1c3d5b5ca6ca31e6ad8f35a8753cca360a4c1e687a64c64c5614a51b48656b724243c7f4856e46d632665b485829f)
(k 7 11 0x13ef312f0714627cb79592c798a36096c14995adca38389756de66b14a2dcc1498a94b85b9ac3056e3cd26619dc61a3c56c775b8b6d7518bd109498a9424b6c14fc6c4853227d0f928b5244264df0f35c11e4cd66b72b27c4ccfe36236a5236bd13f37ad487a421326f9fae5e69b))
(br 101
(br 135
(k 6 9 0x2d4a928c908f3b1adc525594792e51890a34a34fc6c5a8a0a656ef104c9cd2e3cd36141899e65b4f8549de3fa7d46b9)
(k 7 11 0x27d73211e248509107329e240926c14fa8c13e799fe6e3041fd829f149555254fc257225ca30fe9f2dde33316e304bd508b73cd3213131ae4998a679b053e27c90b044fa4224d6b6112160bcd2e3bc84972504b1995829f51c9c25d6a1828f1266716e259266185496e4b1525aa4ec693a5e562dc60c845c98254a8d3f1b))
(br 97
(k 6 8 0x12b5b927799fc3ccc1548fb26d6e9711e5b8f30a938a452f1b2c618d638d9094ce3a1f73f141524ee1de7f1b79a8c12f079582fa5c38a3e3623c9fc6d370f)
(k 7 10 0x1ad2e3fdf61f66712b7da5e36b70f38784fde66710f292a8bcc4b5e697adadc19eb619e7ed78da6c24d8227ec17984fb04b98d83c4d627e7ef30935cbec2a54a24c774fde616dae16c4951a54c253f1b5f8f14cd271370f1334fcd64fd36f307998d72fb0ee60a1e4893e18c9f6bc6d6ea3))))
(br 96
(br 105
(k 7 12 0x27f1b025b292fbcc2b4ba4253f1b3b88da12ad3587529ead27d1f5b0ada5894a12ad558ad8dc949f8f399848902a3a58ad494999333bbcd56133485e66b23e564fc269dc911d43b8baad8dae42a4be0cf2b27d1e4ac95bcce21e27f1b4a99ac959c55acb)
(k 7 11 0xcb0f12e5e73f0f1898ad27d961ac79bee7ea31f63cd563ccad27c4c57978cad960b979aac235e2cb4b85682e9dc6b1c5e7411729151ccc619f6226f31e65d558b930cfb2262ca7179aad2e13f133cc09e7779aac55972fb518f315b530fe9f0e22a4b91727895b793fcad972709e9f8b7958b77993e24a5c8e2bf2dd222dc7327c1c55acb4b82e9dc38ab49f1f28c87794a45471b))
(br 124
(k 7 11 0x4cc42626a34bc63a6618e99c745454699ab612cb16a07755adccb99895adc5a93f5caae4ef30b96396a2acb92dc2dccb33ad65628cb508d51afc5256aa3951a0a52b77988d102468eab9113a0ad53e31cc31464cafc5190a4cae45597e17eaba89c409a2fa6c7718e559c6a294add221d45a8cb1c547510b75a8a365ca55b1b)
(br 159
(k 7 10 0x15a5bcacfb1ae9285f05c97d57255bb4c4d8a35f92b26d6e24e7f24e5454aa30be388388e426643295ca5d56056ca4beab26c3990a4ac95ab66b4bae5a6f305b95b193682fce34716e9f2b24c952f32b6a2485372e44b9c454972244569b633273d5093a89928cf31a6ad2c32125679bd6531b)
(br 152
(k 6 9 0x22665a8c52e264ad96c70cb928ab3c4b979ccc89a222dcab79833cad97271534acb94262252e4a2ad2b24e99a42b97991d4ac93a66f32b41e65f5c95b6311a3ec8596d3)
(k 7 11 0xab30ca331c88a32a8c9c4792765b4c8c9521dc4fa34715188f1c5a62a438c658f1b26665865ab5462b4235469f8d8cb638ad69c245652965894b2c658f22ac5c95a6b32da711938b734c5b899ae5a6f32c650d2993b2de23ecd3444ad11da194394b2e12252b92b43ccada88ab2dca92b4eb0d16e9f15a6396eb50b94f9272572956b2e3697))))))
(br 141
(k 7 10 0x2f85f5ac4ccb0b72fe261feb72fc8f9585ab2cb77aa242457e10aad658cb9282da3e5617c50afe26c105f9582fa6cb749460c64f55fcfc2c6915f9961e648afccb7a85f2bc5b85b4d95ebf15e2d65e30cafaba3e561123a8ad3eabc1bc9b4884ca44f33eafe26f9)
(br 129
(k 7 12 0x21c5cc352524a79afc418ad3cd37373bc36925a5b5c2bcf62fcaf2e53234c11e8686abcd756877afcd77982f9f50d35c869af375bcac23c79afc5b9e65f55847adc4dcdd1316ed7a585bbbc77a2c2b4be4197277b4c888871debf7985f5696f3f95cc42b4d31065cade562fe322572f89be4559434657e9b85b91b256b857d2cab89841adcd7085418d66babc468832256ebf04916eae10aaf99a3e56c1)
(k 7 12 0x4c5435494356b2c928ad778d7698c165bfc65869ab5de22234d6f3f306432b17e1de97658a93bd8e26c4355a5ab2da64fc56b4c34cef2fc9b16e5cb5e7e0bfb69af3f34d83219585c956d732c65bbe4ef30b5226b64ccc718ea599ca5a2e623ccd72b42b6966722caf7c8285967f296b7608609d426ecb3f9de57ab477a964c58ef31462be96d784860b2c558305373fcc596ad156d71ae988ab7cbce4f13))))))))))
(br 124
(br 138
(br 101
(br 119
(k 7 11 0xa331d7ea51a63fd1b4faf431d0f9490f25d7a43c41b1d32b709b22d175288fc6c971eab096169a3d7a4ad3943ad44f87fab5324acff5e9fc6984cadc438eab50fe94ab6661cca3132b71398b84558c4dcdceab51f625cea28cfaad8da4c4789f252933f842672874a484a3d464a61e272874a4ff69899a468b6389b22c4a692a2a4c959539ca3c19d36498a34792945d5636b1)
(br 105
(k 7 11 0x46d2921eab2943f9064cca71fd3e991463a53e0fe7d08f3c9133fa9c358faa34c853d546b2568f2323288f99a1e51ba54ac110d23d4a3fc95a267fa64fe2947f91e9f44af44d9165590f7aa1a12643cbd0f1fc8dac22ac7588a3e560ff2b10e5591b49855cad1e7543dd2b503c8fe9f0732acfb2bb392f07f97a372baa87543c7fa1e8327e1ab1)
(br 91
(k 7 11 0x11b1f67fa1e63c8c7ba1f2b162568f527274ad512474569d2514a8ad21e7b94e29e3629c7f56975232923647c4a95a48c6cc7498ad15a913faac4f88923e7f11e8b99849a46362247f24c7da268b1f72d1271b63848c4c1fc73a98a32b7b95505195bdc1fcfa792572d87a644589743c7da3e3ecf54791f95c6d1244c54e3f333f81ce575307d48c4deebd)
(br 140
(br 88
(k 6 11 0x4591e7513e479e44ad0e499164ac99c3d1e71087518710de4f9fe754589f22cf2ad1ee26e2da2cf713e4ad2f4dd1e39bac20d5ac728ea246c47bdc5693eeb43cf299)
(k 7 11 0x4ad7e7521c89aa695af422d86ad0c71231b558bf3045f98263a6487236ab528759165192f2f13225ceb1b56a4c9592e6091643c9f1c4aa89f43d1e8fb048793ee94a88d9ee75cac4f4f30f27d3221cab24c4add6c31ee2a66f8d946bf4887922ca31ee4b91651dbc45946932367fbad5aa7))
(br 154
(k 7 9 0x2c71f14f2327256bec2b5ef2b1224a91343d4644c8dcad6a0fe7fa4d5a21a7513644d2b3f9f5632918256844cb4b5528730faa310f4d9e423ce6459467110d3ec3cc7e721e55a7f58cec8d8798791f28cc717e7fa3f1b4988f18e519f443d467108f879e56211f9ca5630e1eb12443fd1f2af0f349133ec87a671f3aab4feab)
(br 77
(k 7 9 0x264a52b4ab0feb108327d323acf713f1b5895a5121a5688f4356246d0f559e44aec23ac63a364b28e7251c5295349c6dd256ad447cfe2c47f51851c7c1fd6b1316b236392345c6392b47cbc47a1a63c7dd644c2fce647cadee27c958998692b74afc7a9479583a8da9328e6e8f09397a76a38ad51d2ba9c7e3751)
(k 6 9 0x1475e96249cacfb2a66185e932eb518992ad271f15a2b4ae13e499d4ca558b528ead63c4c2d58e29c97ac5d6ff)))))))
(br 141
(br 119
(br 105
(k 6 8 0x2c447ad449a8c4c92e2951e538b12d5272b161a28c511eb5a48a311eb5aac7424e6eaf86128b270bd3e91ea3ad8990ea4096cf516249cdeaa9f)
(k 7 12 0x16b5f264e947c31d6218d6e2c4b72fcc74c8bf112b714a4cb1d365148bad44cadc4cafd26fb132498995b97a07d8bd254523f355053e2c493568e909d1ad3258926fb2825eabf1f9c89bd14448d658d265a89329ccb498e8bd2644a517409632b49f3eac494a2e4ca4eaaa3))
(br 83
(k 7 13 0x1a634dd262824586519a73918655cd61a1d651a4475946ad1a69f8cd6c4884fb4c28d5b1947839a7d8a30cd315aa3868a31567118655b14479264fb4dd33725e7f89328c9e51e0617ea34587498b39a989aa6e614fc4c27ca0a6aa9a45562458627dd61329151c7c4d93545c244e6bf558b745c3dafd860993c96a9b23eb70f2c528b192a75549823d8ac37588915f75a3da72b)
(br 95
(k 7 12 0x15ec324c6396a9b099458a52dd0344d3644ca29cd5615e5ba249d6184595e71073a288f5aa6d272b1464998a0791cd8ac31123996a93958a3cb4af893a3cad357d8a4aa2c589c742c689a4d5644d461322c7195ea8c52a6a49cb1cd526ab388ab17a4ca8d3609b5ea248e87117d32935ba449189b2ae264985ba2424e322263e950fa2651249c4d469f)
(br 125
(br 91
(k 5 8 0x26c4e4ce56aac99116b108fa6ca333851d7cbd48a2454d1d5588ea72ff12e33c7d3293)
(k 7 11 0x9b0be28e3e9712e56937589172f5468f1fe048d8e92a8aaa958f8b528c339469347aac4d96a23c993155a28c3aa3d6209b9cc7c5555aff55b1c47855b14c70b14dad42263a56a8cae26c55b14c7095558ab2c536b515649e3a56a8cd62ad19156c59982d4994d98b3924e1c517629371d2b44cce24fcb54d9d526af))
(br 137
(k 7 10 0x156ff1563a49969926474ad51abc518939358ca8efe9f1395bc7c2bd164988c98aaf2dc274c545926ad6189f698b5475393fd1f23a9aa7d565f0b7378991623a52628d326721a639d449ab55e0b67ad7c62cdd3e54c3a922568752b4a25ab1c63a7e3e9b)
(k 7 11 0x9fadc5b9bc19d6e31d32568b151abc69a7c49a062c4bd51899136752f5861d45196e5a97a9f6991d2aab123a9355a3c2acd34f8e9264888ad819a62ad26b5578b715f818af998b549aac489d63d537aab0c15e93a4e8a0fb5f0b2af998ab0ea4dd56935a95f13eb575b4d1f2b0ad26c4f936b7518c71323a8a35ea3d861273ed242b52671254a9888aa7494b9556393e9b222519279585ad4ca3aaa3d571f))))))
(br 116
(br 85
(k 7 10 0x47c23d1f3fcac6b89b1366ba061ed3276a785b91ead1265ba22839b94555d3b29f1195c0c8c85acfd03206c714a9a91d5bccd8a16e8f857a3e6b334991726e99c753b15f9993719ca3b1cd4fefb04727d39628af1fc67529294e4a71fd6e1fc9c9ae8eabd1f4989f2bc578fe7b19c3fa8e6b13)
(br 97
(br 86
(k 6 9 0x24ddeaf18a77a1c7d8a343a3c49d2377a261268b2bc7f95ca49593589c3415eb708157bbd265384091eaf22d8a3bd1740d130cb2b10e4c91d8bbecff371134d90326efb44cfec7)
(k 7 13 0x94a54910f295893a6e5b4cc7f1de899f6c74187f48a64112164ff2b4c8ef3ec5b8e647a0d2aaf0514a8ef48a8c34c834753234d1d4a89b48a9c9592b1de5fc8eaa20c47a463221a7b19c95a3c47cbfa996c8c9de554653f88f69cdcea21a9bd543f937479962ea5))
(br 105
(k 7 11 0x2749da3c275460ca8c9d49592b49a1c7794f1752b041468123c28d029f4a8a322e934e9192568703d95c5d4a0934d87f24d1f2b1123f9de5387f225370f1369f4cabc5144798c28d03294a94a44c24d1f2b4cadc4781d66e8fa39130871d51f2b3582553f3710e3aa3ddeb5)
(br 125
(k 6 9 0x8745c28ca89de733fa6493877c74ad4c8ad4762e9314a49d261de9151afc5552d56b1c4d8895188f1124895ac7318911e48f116545123fb1d32b7)
(k 7 10 0x10f3dc2d61a4e902af1322655a1456e24c755ab1c27e7626694adc99a52933185aa2c40abcc12888b13eaf4ca8c89a566397e2fc5fa942be8e938c84195a936285395a95abc95afc252af958ad97a4c4ad7ea54d937252d725e22c9b94c4c15b2915aa3a652628f4528e185ee51d27294dcad6f03)))))
(br 136
(br 125
(br 91
(k 6 9 0xa320623cff998ad6398c2bd034cc7f569063147f20d8e990fe8198e95a3e2be7fa9e831417fa9ead14645b5e66ab)
(k 7 11 0x266af28c31d1e569468707f3d87f3ad1e0ff372c71f51aac6387f31d5a31c63a64ce2fcaf0c740e6e2ae567f3d8ab206af18e4ae065595e589c46392b2b416d62d781cdd1e48d1f162144ff3751a6c4b916578ad63861ab4a518e9907f2d67e63a06ab338c32fcaf132c725699aacf6c5))
(k 7 11 0x18b2309f20c3a94e27d37239b9aed317e2c5aeeb08f1ad23618ad8a3af957352832775c7c499321ec5aa3d3613d28cdd6e0994eafdd6314b70fe62cdc9aa4e62a748b8939b47f3acd68f61826ca74ccdc53a7421d4a03b5794e7916da9cb5321d56a8f69823e1f3511f273144796e62c0c3396e47b4d572b))
(br 151
(br 105
(k 7 11 0x899176ba9477ad4899de2970d4dd133bdaeb109d899debd09d5182d9272b08f95a9c2c83f9650247a6d5e26c49cac7fd5562136a762a6489a560ff133bcd751845a954ec108b898a28fe43562831268f958b112b292f5aeb7)
(k 7 11 0x40a1a9918a86adc22c671fc498feaf4cb1c136af274a231e3e24d47266578b72bd8f390994ec3cfa2f463ce4ad13b0f8688b4a53b6ba8c5b85055a7d4d856a6d8a3149b14e49982bf17e4794e29658ca52623c2896b294dade570303d9657e23e07f4ca6e26c75691320c5eafd46eb))
(br 156
(br 81
(br 125
(k 6 12 0x47c5791f559c4619622c55e9b27e1c62e21c24c819b8e317264aba888727eab9a9fc57933af8c78fadc133375b96a08156932c33f8af15b96947288cac34e92345d621ae57ccd26ef)
(k 7 12 0xb734e473722e75a46d715b2971769899ab66bac44d88fad9ae9d08fada9c35e96ad9ae46ef09b29cada96ef6184dcdc7129dd71f07f2249d289d613a49abc274a249bbcd613b57957352dcd31325ea52ef3e8af43e1a21b3b0ef5896f2913e87aadae31c3be82992f49aaae3f13))
(br 91
(k 7 11 0xb557a1e7b8992d4516393d21f5355c4cad8d68f89915531532ef47e462662647c6b0ef43d3228d4c368fa328a32995b0c48e6e6b90f4a453c8e562530d35c4c9f626d307fa4d32264ab578931444987f41a642bd26424feab9984494424666ab3d58efb)
(br 96
(k 6 8 0x23f350afaba661066787b1423f2b44cfe22c479fcaf0f647a9ddec307f55855b144c933479fd5efb08323d1352895a3d5629449a3d4ed3)
(br 97
(k 7 9 0x44d1f3ec3ae3e9591f8988f20df67f12b878fb63a6c4c85d1f689a068247cfbaa92b44cfb328fb44c8f2567da749aaac45cbb373cb146395e458fe8f89d26e94a2d8a52c9b917334ad1e1fc3fb1df6ef)
(k 7 9 0x1372749b8cec72a24ccc743e6a4ccc70672750252c3d8aab22614c49a3e3e0ff136389b12647d56c56bbac4988b1fc3f91f330fe47bad561fc7f93a47ccc3a8a28ba4d5e2c4899fcab26626e4626cab899658efb)))))
(k 6 9 0x579de4f9ac499f40a29f24d3ad71265f8d7519134ad6f0315b8c88f9b811cfe8b1adde0fe7d898479fc24d1ea711e7795e174733f9ae56c31378185ba77039585b92b4758b4f1fe2828162a7e26ab)))))))
(br 123
(br 134
(br 101
(br 82
(k 7 10 0x1942c51e4bd2630d2f2d0c320c4296217f5f30bce5a3cd6a9b25a5e91f4ade6b725e1264dcbe2e169a29b4831070f0ea8f95b4c3a85ec6c8dd8d225691b22f438786d2645fa4c8791ed30b1438bf3aa0e5719)
(br 90
(k 6 8 0x15142a5c429473a9229b0754dac426c913192b5e92b44d439492b1372979adc7883fca55a25a50e524507f56cd5e626cd34d43ce5e8f87fd4656872a26986d4dcdcea93)
(k 7 12 0x958a3a57193c68a750fe1d47f46c9751d7a20d26850488ff4191f43d2bb2a8a854cadc958c3878619d5321d499236b72864d6361e2759cb0d22a703fa5ef3498419e66a097a8a4b49bcc0fe7fcad268342847c648ca9c257458ca6ceab108a589193a88fa1e9b252b71e2162f3969513a9feca26c21d22c31221e72d3fa4e6aad)))
(br 121
(k 7 10 0x18a1ac7b3ae868f07f499354fc4c3f98a3153507f89a2d5a25c835286f28a37a2c972269b8518f9fd36c316217d6a28b174bd729b8b91725a8b53fa6c52a3c2f8b5479069f95b4c106a53f841a958a13720cfe22e959fde2a526eb516aa2ae536bf14b22d29898ada6e3e263138d841a14419fc1cd064d8c5a091453cbe5054f419725b0795a68aa09c656b7)
(k 7 12 0x273110ad2d58ee926a1e43ead68a16a3c8a29f0a23ca658e5fc6c8f90f57e6243c2f68b4795a52b709f8989323c2e53689a7e3613f1356862a644f8754cc457eeb04d4f73921e3f98f43568a72949aab5d24e5274c5295b89b94e1ac8323ea7a1ab5d6132bf0ee4d94f390ee4d94ead09b29e3e26cb75fa4454d4f0f8db0c589370f7134f84fad5d224e94c4c9486b5ecad6ed3)))
(br 154
(br 121
(k 5 8 0x78b0c274c789afc32e3e2fcc789ad40fe93409131164dca51b2758644d8ead)
(k 7 11 0x49abc3dc448d98ead09f8d90263ba447d138891944d5a14a44d3ec14457eeb1d220d2b44c89a56a760b4c8c94344d1f609137487729cbf26e3614ec114ee9319110eb8fc3d0e29c46d4ec13a446e32ad94b0c2458243c89a1e916188889389d1c3a6272b2230f5a91343c44d1fa091334d6a2fe3275232875291323f3913653c3c9d90f2b588619d48fa273b0c324c918cca48ca1d5acb))
(br 150
(k 7 10 0xd315b0322256bac21f434d97f1b26e40cf318663d0d363cd7ee90b58d816a9b8bbcd7e3cd6e1325aba5a72b09b2dde62370f16ea1a36ad3cd871f049cac52bcc56986515e69b34e2e8889728650dd228ad395a6c3cc44d0d8e22656b78784ad2ab709323d0ab10b142ab4958b187a9632cb)
(br 158
(br 101
(k 7 11 0x44cf322f0f21f2b01fde713464959330f42889bcc47cc62af2995c3d2ab716e3fd86234b742845ce647a4d111195e986ff3aa9c44d0f788933fe3243d130b724de31f1e27fc652a263131e31fb2ab4a09174687fc3e32a5)
(k 7 12 0x7b57c4427d2b5c9e294adc41889a2c9b56a565f889ab52b5bc0c88bac2754e43c9952913232a510fa1a32a7609d244c89ce50f5b88f87f26cc589a04464f6459d6ff18a8f943316329d286144a19d4c589bc55ac31365382748f62a9c133192350a23ceab98884fc4d2b6083161ea7748358fb130a723e1f2b5bb4c25278a6ca56184aa8a9b11a62a7c0f71146a957e43d2b21f1f09f3593645c4d6ef3))
(br 140
(k 7 10 0x26d2b10fa192b698bf256a72869f75b040f64da64699d68e3ae1f1102fcf747618a769894c4d234d8af15e2be269b34e56e91222bcbf959d626f470bfa3cac95c3d3626cbf17e911370f61c6c999314a47526f1b4ce8e45c23e2f3308f8d9d3298784cadc988852c849a151ea70ff23d825f8755ea94879fe12624d0e8547ac656cb)
(br 137
(k 7 12 0x7d50c2c5964c9825b899304b63053b6d143658af609435b8bf1865fa6c42adde77912726d5e5b848adc79a4d6ae913eaf862afd322d5d214ac314abf79846ae446ad43f8deb11175a9a646a95961e64cafd0f10f4c9e6455bcc4318bf2dd322fc9b34ccb3a8ff2be724e426cea4ccdc9d4f89f24698afde711)
(k 6 8 0x1311970f0c5619a61d5962dcb579c445f8b6a35fe2865bb2c408cb252b798b4e1e0714dbcc609e6d312e4089316aa5234539621cd4ad398b2e2f2b)))))))
(br 98
(br 117
(br 121
(k 7 10 0x10327f0d21a43562d3046e6e8f86a26c701e63a9a93786a3d5a23c0cb0d47cac32c7d4ac310d52afc7a81fc8f9bc5d1b8686084cd2e1a9c9fe262522348f24e3a9a93c86a3a650712661a0fe3cab49d9ad063eab)
(br 96
(k 6 10 0x8e9cc8720c9ca3644d1d11d4ace64d439cf6ae1d63719529193d424cf23bc7532a710f9ea5244d0f9a8471f6738e829ca6399271f1353fc4e72ab)
(br 86
(k 7 11 0x43c87d0c87a2f3910e3d90d45e72a72328988b0f67fa663a1171346c1fd3647d0e1ac726a1e63a5a8ff2630f11f2711e3bc7e1a47cfb44d1d08fad8498ef414d63f0d8d8419272746c6b9f71710da1c3c4368649c7c8789aa5c7f24e3f139caac3c8ff23e3223e1e11e7f10e5391e9d86895c3c154fe45c367210aa713786a3e36c3)
(k 7 10 0x18eb109363834e269758861c3c46926619d54e137adc342958629469a9ceb2b14e1575b86c746191f55c3d1e23cbf18eb123e47d139c8fb44e3aab0bf3fe561ce1e4a5397a8a0d1d2b43e1a4ac9d1cc798ea9d331b))))
(br 129
(br 142
(br 83
(k 6 10 0x156790ab3c93a5aab44584e8fe992b6572f2b2a2c449d957558ab22e261fe57cce56c10ba3996a2d6271b11a1ad321e49d619294595707)
(br 137
(k 5 7 0x2bcb7388ab2dd334514723532569835d15e558715b8b74c9824cc7f31d5b51)
(k 7 13 0x5f95f2b3ec5785fcacb63ecbecacff5104dd0e3255c7f16cb515e235567115ed715e1e4b53fa6c264f3a296a264c11573cea27149afe561569913255adcc17dd242b4c1446320f33faac3fafcaf2663fade562dcab31df6831073cd861fd7e41cc15789b183290933c8fe45a6483a56f35b879cad0743c4788b1e4735fa0f571e7335588f15679add6a95)))
(br 158
(k 7 10 0xc13cc87ba45b95a60c4c5585696e9b2562dd36a70a774aae1e2b6273117e5b9562ac5584eaad4ead16e3054e73a183fd4741a1e1574f56a9c2ad5a2ad073774c644cd458c8a717e5b94e4ad566116e55b051b11)
(k 7 11 0x15707156b70a73a956e91473390687a648b8b791bcc41cb742891cad332365bd1d322472b14b3314b4774c6441de61170711a4ec4d373ee8f1111e4092a4e92b41c5796f132361d60ea74285597e254832356f2b41d130b62353aa74c8af2dcab15653a649d093348ab3aad5d329)))
(br 141
(br 142
(br 90
(k 6 9 0x1ec5b91749bec26c931029f47b4c5f8bf4996e4acef272a8c4d3ef308115e99c44ff3d9575b888cad074dd1e0b645a04479e55aab)
(k 7 14 0x155113619575d04797e53d76b64ad13a896c5288b8ab3ccc21ccee7da94249823b8c32acc22acaf7da56aa265470b729d335b3c8f32b6ab2dc265a6a71565b8ef44d4e5b46d148994e30c9ba3831a9c3b91eab0a73ca6eb70f08b79874c4d360bf79d6cadc4d5656d373bc235131349b1c1ccc3a188f9b8954dc88a9e567788d89879adcab09555abdf733))
(br 134
(k 7 14 0x47aac2266b24d5e5f91e21499282af9d54f2b12627469a149953a7c618a724d56ad1f64dc63c4d3e18f374785d2657ef303d9d499a28bf7d83ad150f618b72fc49b1de7470a0c4ca74d941618a0c3c47ad449b1d571f08f5589930cab4581d50aa70ea79a3c4793a0eaa742a7da62ac47bcc4fa4d8e29ca09d5170e247aad5f5b)
(br 154
(br 85
(br 171
(k 4 6 0x4ac87a9cbf13357a1e5693f07)
(k 7 11 0xc1227392724e44e924c14f9396386b0f6a71e627ef3339135697c9ba3d6b5b0399c54e50d1e19c8f5a826e26ad63c7c3ecbe41cd656d073ecee56c4fd0c388f72b538acd6caccad434787b1c4ad27e273327211b5b4f84795f393ccad20e89a7e6623f3927d8e2273311e4693e1c4e71f878878794794f2b1fefb11e9c9d3070e93ccbe4a84aba6c71f1e64acf327dd256c4d6a53))
(k 7 10 0x498b51453eaf15ac71132957e57bec47926529622949357846c3c4692675539330c6a70a760ced3ed3139a2913998b623c9b87847ac44aa9cad3190711e5fcad1329c42ac4ad94b0c2d53e2b4a5638a5618339264fad57ef3))
(br 122
(k 7 9 0x46ce418e8d9b84793f3744e6613e27de6b516e5397e44cbf10aa74fa36b74513b4f94e1d453c3d862dde60f299102b509c93f5b2f89f43d4e8d55cc4a88492d446d14358af4d91e53d465630c5baacb6c4e7224c9b2ac515515fc4de729)
(k 7 13 0x11727c89bcc4f8ab34e1e264858bd6c798ab878d344d3f330bf116af9b8ff2bc8f2fd5951c51dfe73958a3a9e1e2ac51e269bb4d3f192261134d92657da6753ce6e4dcfb44e661a73743c9188f5abcd390a79b8ab8c879a76269fadc447490a4c91a12c731a655ad4699568d22677ce4ce1f48114ed330cab8789916a493042fca795a0f631a6558a73be467f8bf3bd265b3a8ef16e5fc4de729)))))
(br 135
(br 85
(k 7 12 0x14e4786723e57110e629e670726a1fc97a193526b393393550d3a4cc57ce56e25345475358384eca4f51294cd394ec75d229c830be4d4fe53907390839aa7d83130d74789aa7a8f9580e28147cad136089b08147cad137489ca529acac4468a23e6b3383b4c3c936081adca60e1fe26067988e9a488d276731d089d754955503294d4609ea8684a9e438a74c19ad063ef3)
(k 7 10 0x13aad2ddde2bcad2aa8fadc2652e444b7264e6a70a7838514a56e4b95b0c57877b0423d2937896e95385291eaf1d28691e9f182888c18ba9e56d306750c4ecbd5a3c5291e4af5b929274579ea2de8ac77486710d3fab43f96f3913a95c45862571113da98a5a2a52e96987f23a94a3eb734de69b))
(br 120
(k 7 11 0x31d5a21aad27ac111f86a0e4f5821c56f3955c4c4e62605b57a67131273fc355a4fc4b917450ab9acce0ec308ba94ab8c855cf6260eac30fe22e43a968aaf2724d50d95a9c9aaae0ed314a156d34d60e2ac1fd574531e2624622e26c734e1af3)
(br 85
(k 6 9 0x21afb0679ac4c27e268e8b49fcc786d0c4e63a89adc475f64d626c12566990d0fe5793f454d627111ae7d92b28b3747e2227c4a68a4e49f9e92b9a9fe26f3)
(br 105
(k 5 7 0x2228f3cc8b89f8988323e32c109727e2279ac44791714a4fc4dd2af11e23ce93cd3eb5)
(k 7 11 0x48d0d1d25b9394cc4c50d5a304e957886a656e8311722f2f22ec13a55e15f0d5ba4c44d3a44d1644c13f454a6268b5b82c4f54d5171363bcc22d3221ca2a65625788f23a952325151d4ca2ea5749291394ae8a1172b86a3a995b889851959f6932ae9d2568f22643656435f67f1de1acef89a2d5a3bd2b3ec9589b93a7f89a2de6c3))))))))
(br 88
(br 158
(br 101
(br 135
(br 105
(k 5 8 0x853bd2b0aa28c9f29d0a1cd4b311727f9567d14a0fe53a7d0b0d)
(k 7 12 0x129378eea31567f89b949fc79842c66868883be62f350c30cff2b28679c7eea6701de861de32a32329f13e95add0a187174ac428e30d528559468d2dc5189f429473fd0deb2d1de978e621b434d4ef5193b4a4ff1367525ef507a28cd4ff091362dcff428b1a9cff266a184dab498c46c623ce2ab9a846a9c95a6c8f05b4f87353a168a29c3fa7c53a6c9a843a1aadea79))
(k 7 11 0xad23e9f1de89d5c8f91e5b917779133fccc1e645d3e858684fc5d1384b4c459a63c83fd7d1f968528f53c91a87091d14f27507f95a3ef38889c9bc569e67f14757e8a9f89833cb4790ce0ce8f79a344353ed38b8ff0aba3cff42a7c7fab632eb))
(br 121
(k 7 13 0x932dc9ceb094a6f174450d75a6c9391a77aae4dd0d52845d0a88c25eaa316b4a44d91b113a9090849c503171d68788fc3d0946c45eaab1d68791e43d1f10938a3e4e43d36079ac8ea94a0484a1e426274712da1c4445eaa12e5aa53f88ba530943ddec3022eaf1349e124ae0626e1eb70839b87593e20cff1110a1fc9f75c365614b170b995c4452841cb44fbad0b0d6b90f1721268594c25ded3)
(br 136
(k 7 10 0x1571310e3a9564cc9ba8daefb12b1eaab61c3c132b74646ba350a2bcab3a88d52c0c9aa328b81e54e8511aa30f296a3dae43c479d487bd556eb10d9b8eb4e62610653a1487a352d958752944b65629cb975a15aed3)
(k 7 11 0x9b0fa408daa30a54254626e1e29c8f75b0c7f9133ac89c3e6aab02964e7f13655c3d861173fb0cab7587d9d63bc87a2ed744da6851133acfb8ba9547391d626d5e21f133ec7d90f45dd6d75192b22c48e1e9b09cc4d0687852ceceb6ba8da72f12b22cfb428c37a889a067d90f40e5644da68521287bd4c6226819a611b0395a14f5948899f669a061072b87a1487bd532b7))))
(br 143
(br 150
(k 7 12 0x9f172634a4992f636a304cbd4b511e56cd636ab11b2ad1e4d88db1c38a8d5ac30c331cab0ab38a8e72978ab8dbac1370d758eb49c9b10d75a1e7f6182b50329564715590f5bbcc4f95a9984fa8e3627cad6382da7c9b26aab26aa1a8e1e4d479a1e8d17a95a6c7f10e4ad1a4c8f242c65d6cb)
(br 154
(k 7 10 0x3ccad8644d5619c53963559e5970f1334fc794bd395686314e8714eab8890f1fe3393b57cf33965bac4f89761849b2cc37f87908d5196a630e63ad86755388d13e569e423d3e56bfc23e1e0b68f5acad571b)
(k 6 11 0x43d2720e43d97091e621e65619d62dc7f28d961fd4a032a8d970946eaa23cf328c879464db2c79add6b391517592b25e9dd56371914663a4e879117590f16e77d56361e72715179bac84c6e52f5)))
(br 153
(br 122
(k 7 10 0xa31f6558ab3bc9a93555c3d87072124c4539573522e4f9564ccb61ecb1273bc939df294b62e32cab08d65cb61e4a4a1cb612f312b0c747bcc55c3d1a43c42a7d2b9a8a313b4d53ecb77c6c46d9657430c468fecb879e745a189bbcca312b7989bbcd2b47aac55b5e4e14eeb28c43b2c32c8f95aae6b11)
(br 154
(k 7 11 0x3acd3236c323689a32cb15a46d1351889a8c63a369f659448ca26147133ee2214f2b3bcfb44e3663226147138da0e23c9f65cec4651351847cac51bbc5195b138d8d30ad4eb0e0e41d1944d0f65ca4878cb3ee223ad2f444698f2cb8c8d383a1c959ae29e1e3ec87c1c1c6571b47835da7070fb1351889a7d2b43d9641cff0ff2b20e7da2623e56791fe712567f9463f90225ce24510f95a268c9d55aab)
(br 150
(k 7 11 0x559a71108f8d85b9a76588cac16a5bd1e594ff4388a36fb0fe11147b0caba18fb32d2b5b8af0ab25cbe444fef30cb3f8ef0f0a36594588a0c55b5da7070e223c32e1e4fc468a2568327cad172d713e65d142e93e3ed7243c8f27d97554283b8c3479971710a28cd33895a65a1d4b19)
(k 7 11 0x7fa354e47c6c28ccb8dbbc43ef221eab071a68d846bfd32518d31fd965bc4c3ccd31a6cb878b70d387b2e262dc3cc3c28d9655b4e0e17c8f43c87adc44e1e4fb4c44d4669996ef8dcc46981c556659a6750eb4716e0ca2f8c63a9f5a69f89c442bc559970f8385791e7507723d970f05e9f48f42a7e360d33aa7c264a323d5620c8f65c3e2319))))
(br 148
(br 122
(k 6 9 0x22cab89bcc5b8ab83996204939363bd465d1968579c24151478fe4dbce2e3ce26eb1964d846a643588d47dd55195863bbde71b)
(br 154
(k 7 9 0x87c346994f1314361a26ad14e1868f95829e1ea3778538fa852b6271b23614656c6d5628d1b25655c3d8646c9c91629e568da15a7070d348d0744e12232ff2731375883ce52b146ad8d89b28c47aac9da26959fc4491a4647f42a9e1ecb)
(br 162
(k 7 10 0x21eef0ea4ec1c50e3621eef41eab3922655465a3465c664623432cab46c4c46c1c22d97197fa6429e3625679c6c65c3dde3cc43d1b5bb0c2de36cb26246cd6d3838799ac7d1a64696b318992b20687c1c47a4639c6c75a3687b2e3285)
(k 7 12 0x2b447996850ab4b93b46ccb518b716ec334c51b2c2dd861ada628d9755428ab32c55b4c47bcd6b070fe10f4ad6ef320ed30d379bac699d62dcd387b2c32e1e21eb70eb9f8fe87b4de76542841a8c85246659e641cf369c2479bac659363cc84b2d6e0eb39215a70faa889a8c4ada6b70eb3a89b87b2c519964d90f5b89b69bcd6b0d))))
(br 150
(br 121
(k 5 8 0x24efb63c24a298e2570334e6f112567dc6c4d96e1972b3fc348393631d970f)
(br 94
(k 5 6 0x12f2567dc6c465864dcb946da70709f8d85193e4dc361ecb)
(k 7 12 0x10f40c4fb2c459966990f61c1c3b9964352b4d8d328cd71b21a21ea356a0e41e361fc83a7c232a3638f54fc3d973b0fb3ad03a19968d8af27c3890aa38385189b46b2e1e18ead46c2e547072368389b2324d60ea31ea8ca3e1ecb9d81470d65c3c95a8703186659a70711e26e5628e0e1468f27d971baf98c1d6d73ec83997571f6619d665cac839076bb4d0a18665c3dea99)))
(br 154
(k 7 10 0x3accb18e658cb75a0c65c4c8d996d325693a368cb0c8399634ca38d90732c519a71b2594489a1e0d775c464e4ad4344c27e135b51461a2651c6636632267591944d4683834c798cc3d9632c9ba2745466373b)
(k 7 10 0x45a0611acb7593769c4c34d361de7934d970f0699967506346a64f389c444ee0613f1340e22658959ac899367d1074dd468f12b47b2e37190659d4879d69925693bcc8da4f4588893c4463c246598f0f98bd498a4624697a6ccb8784dc8c32e8b2b7585bad40fab51e537458d835dd6790bd51ad64e3ed0f0e232d374ac75a2c6e330d)))))))
(br 83
(br 158
(br 117
(k 7 11 0x791c61e2761a1e632c3a1ab444e862730f44cfe2569cc3d1369849a6a7511323a944d5233a903274732ad4b438cb0417a7934cc13a8bd3053e0f2bd30672434ff568bd15ac334c255e247b061ecb0d321e69b06822549d2b4f215a7513e61a143a95656a1e2fcc14fa5427e87b4d82a58c89d2e51b11)
(br 129
(k 7 10 0x256d30ea4ed0a52c645b89b116b70b247a62d395cbc26c43c7f56aae262b4c128c4293b609ce322b4c143e574303d9d5458c9364744a8879cd4b195583ab4e5711106569196b82870f39a47195291748d1109b2ac73a18ab22d1e3fd0f3dc64eae9)
(br 135
(k 7 10 0x2869d936a316e14b4360aac28e8615a232a560d0d5616f3926b111823049d3f8e74395b0c5288ba95d2264a56089ca8c246995ccbd361731111ec12de56304e923c4aadd56d31434a875618853d4919fe755e91f287353fcf10eb0d5685bccc28c4c4a8869a55a1cd4b43848ab23e0969526686f11338c84ba1838d0d868f608a50e685305a6cb)
(k 6 9 0x30ccb0d391c341eccb5184ccbd39699430a334c8b42adc4bd169399c4c2871f5580ea7f2de3f33659a61aea32722adaed30ab6bcce2709))))
(br 148
(br 122
(k 6 8 0xd332c2fe0e8335c45d1365bac34ceb46842ae499aa8bf2d4991fe9aaac21572264a35fa345fadd231b)
(br 154
(k 7 12 0xd323eeb44c2d5221147f96ceb1b12a3acf1429193c5221a63fa1446e32953490732cf143c3a4b678860a54ad27460a46331b182eb3ab0c1fc8a4e843d967491b569a52a2368f122cb3a443eaac12261fe1e16e36ad3aaac16ad38385aa3ca3216363acd31395a9231b43d96272b5245d28d)
(br 162
(k 7 11 0x46c9d14626cd36596e9113a32cb748ce4378d3464ea46437995221d48d9de839bd2ac10af17e57c6c469a646d372311b8cbfc7599644d07699bcea992564ae3683877d1e263bcb7878d343c4996e7fc6c8dbbc7796e69c1eaa44c32da70716e69c3c48a464996f1b988d33ac87b2c81d0c819a643d97071d64ae861d5271b8ca14464b5489473bc9b34cea20c2fe322dd6a91818c1156d31461ee9)
(br 134
(k 5 7 0x4d96e85196b534c2d5365b8b769c3c4296a34d96eb)
(k 7 10 0xb7236bd2346590346d6e912068dab4789433bdfe34ceb28683c0d372663be3650e0675bfc50e064ac5b3be3693aa9d48daca15a465830320f1ba887fc6d0321f1f206878b751e369b21e41d438195550e366fba851d0d652368fa0e9bd561295196558ab24d3628ccb4688d24da632d1b40c308d2950ab2c851c6cd344c968d206698778da4434ab56eb5)))))
(br 143
(br 117
(k 7 10 0x4440eec143d3fa19334fe22182a515646ad6731d1119f89b10a3a8c352c663613632cfe51d46730d0734f8cb29451a3676186c132c3992661c6cea21f4318660ce460a7e4ec450e27e274ef430ef1b2228da3c46d393888f3fb055735)
(k 7 11 0x23a6188ec24476127f558c104a8ea7f84c75973304e61b2b6192b21a2b4c19ad0ca18c19a96f1355858cea1fd833526af1435970f186224992454628cc39c90f14a24489226755a8c32d4a39ca6c122ab39946b715152885097389d6ab198683188d27e76126971cceacb21e224911e4c6c311a4891e21e56951489c461926754b838a54ac996749829139aae6b1b))
(br 154
(k 7 11 0xc13a62644e36d310e8988d27e36cb069cae368c85ca369f89bac7fa1e8ca264ad4322695a86638db0c21e8ca26c13a489c6da67588f65cec88a0e2574318707091234b21d51ecb87a262568f0b79c60f5508b7fa7ee90ea4ed0e36ab)
(br 142
(k 7 13 0x1395446996f6523274d14b5236111619d72b7f83fe865bcae063fc7f156519965aa3445adc444a275b4e2630cd31a71b77d8417acba191eaa85b9dc65987172865b9de8caf446aad4a157432dcd33bd6a4311a56a8a18265bc434d194c91b451233fd325691b553a8b71df5528b192354a28c5e956b71a6cb1565bab56a5918709)
(k 7 12 0x9c89f1d6c21d7472c81d5a6f13ad0b1311a3bd22234d34f8ef34ceb1b1de6988db0c5bb2cd342c3c27d0fa190f46d6e1d29d1d27569c4432e8e9589113ea5218889d47585ea7e3687a94b217caf0d32dd3215e87a6487529348b8cb4398495a1e4fa746190f6591b698d31dec32bcb9269d50b190ef156d38795f21ed33be361064f9ae0e959e8a853ab4e2255612f5))))))
(br 143
(br 73
(br 117
(k 7 11 0x11eab18655ab445ce289a8d2f12d435571b1720b98ba349b55bcc254755c95a5290d2356acb182436362ad0d476222e4ab79c9c888cb28e5244c2353eb91115a95a5cb2de644c488711d55b1b283111725a922f355cd415663ccc558d751cfe222b45cb1c56aae36182a5075b1ae43aab59719)
(br 141
(k 7 10 0x2724a6aa96bd45058e2445f986639d5322d491282755584296a7aadde70d18e32d6a5184b946cb569e625c0ee717995aa308f9588f3a9e60b6811f47556ad4318cb388715fa443c8e23a8cb2aa7148b1d5735)
(k 7 10 0x9ca8c2ae3b330b78eb1c23b1363a66cb0b5558ab99bcc4cc2de72c7898ab7d84faa2a30ad27e7aaa9172ae3b330ab5291d5ab1d97090d7a593223b4b4ad864e55613360aac55adca3146e97d87aa6a89aade727)))
(br 78
(br 85
(k 7 11 0x89d0d07071a1a0eff0eba1a4f111115190f49de63a5073cc40a8e3a3a43895a74a065a950fe524d62264f5e6670fe992323fa8cee4d8652343f98f0d0f346cf48da0e5444cc975979cb4e2a51821fc8d388f321ee928c99305027f90f21e93d045964e4d91b3988bd46184acfe5f9c5e6445391ae79a727112a38a45464e475a1ca1889a6c778db1d5a4acad0a393a366b1d68dafc878811c5e67f9dd8335)
(k 7 11 0x3cc50d8279afc3cc529e6eb5f8a563a6c4d62627c8d7589f5c98e46c9f17a264bd5289da7e6b471277d92f445d71d35c4b50d4d636f35fa8c4cd0f31c8b9e6eb478f343cc71e6eb06375a3c1fe1e46d8e9b5682547f8e9944d55a49de626e1f4126e3047f3888d9e6630c15e9e66f4a8f377cb4759358dc6546c3))
(br 81
(k 6 10 0x1d6d70eb79a3623a77a553565a7c7494a43ad4799352553e48d324fd1b42484c5c6ba648dbcd4abf0f34a8968caf352b0c54509899097d84a89938c3c4cc34556524cbd63626cfb25a86c6de6b7)
(k 7 12 0x3cc79c6d7e1331b3a58e0673cd6a434f548c6c89b1c389ea1e25ca364ba55e70f5ba6c879d68d90946c2652b0f2124250f8e89596879c3c31c6e6a9f5c8ef26c75afcc75288da1e77a3c21ce946a5c87a3643d1a31d1b52a6d6a0bd849093fccc84b1d1b0c74d91d18f2d38c3d6ecb04a8971fdeb0f4c8eb31c9b0eb799fd4ac3))))
(br 78
(br 153
(br 85
(k 7 13 0x111464e90f679cac7a9359c88c9a63e9ec418fe1ad3ea388835a7e3615ac7060cd4ef0f06b9c9fc888c12b4a38e841b0487a8e6a9fa188cd1469a331d74c4c3ccff44519a28f307769a870f968579f4a312b579c41e687b4cee2267f3fd0f3eb047f8fe17e1ead9ac1c41cf32f9134747a9635beca9a91d44ebf113f831e3b4341c8ea6b1b7f8a341c38c6d5efb09ac1cf33889a9f47aa6a715195ad7)
(br 87
(k 7 12 0x232e920e232ef8d84196c8c85d1453e4d4c6145266b0ef419ee26a322628dde1193dc4c49d3595a3e222568f8d81ee8b194d60ec325e4ae220a5958f70f44dd212c9a9ec258c64acd73590f3dcb60e1ec9abbc77ba429493959ac838759b82f4e23a8fa6324e568f8db4c8ca5a5e887264bd51888a5e8d9d48c8758ea6526fb)
(br 97
(k 6 9 0x296232b0ad28cff1321e4bc1c18e7b22d5a15a871fc3f9ad46ef15b83a6e7791d22287cd50726b1913d3d916ef5686522e88a1f3d079b4e5b072568e87b87c648386579bbd4a8f)
(k 7 13 0x45c79bac8e8328d63cce277cb51d529097aa6a113b2cf44fc74798f34fcd572a320e8993e0ef3aa7d1e11f070d74fc4c8b9358c89f89bbd4627ca31466b13ed70ef4ae1e83a3d7a2271d2368391f2b20ef320ed72268387f21dde479aea35cb4c75811a8fa1bcdea13ea38984d612f3778a33cdf64d55ac7))))
(br 85
(k 7 9 0xe941c2bcd69513989a0e74d14839e68dbd43ce262b4f33a52a464e91d29c8bf79c4e8a3a4f346dea931d28392a226c141c0ef1b8cba68a46deaff0d743d3951849227397989cc4cf32871b5692b21f0744d8335)
(br 87
(k 6 10 0x95b0c22f23779353d50d35e26a30f64da0623cd769cbc1df2b61835e5a7b22f2b69c1c938839372d516062069369ba43d4bd518bf20e4d6568f618ef0d314519a2cac3e91974c4d271b)
(br 81
(k 7 9 0x7490747887a27356bb04a29ea236ef35d26b92261ac87a3e4641c89a0f45a3af41fe261fd0f4d88dc1d374792306b9cc4c2b69743226f377b0c5e92644d1a46c83a26f39a86b9e6934a8d71264c91b46bcdeabf)
(k 7 10 0x1828da4e06798f33047aa65d6bf1d626c8ea4e361ea86a4c44dea8d126ef79b1c839e6608f54c88f21e86bcd3621af346d26d3041e068d91d0d12b8794389a0e86d946390d44e4e26e1e26c8f8dcd586ad)))))
(br 141
(k 7 12 0x4696abf0b56597f430ad4789a9d57e2b597190ff12aaf2feaa2dccb23d612b56a2dc5596a8f16e1d2734dafc214b54dabe8a18c8d9acac50d6a2dc5bbfc1d596bf12a464eaaf1369c90a26dd2b5a288cd1ca39e6bf15656bfe6b130a2c4de6244c71e68ea8d72214955b88525475578af0ffa1aaacb56bbc2acaf15e47ad6562ac77abcea16eef0e644d6abf798cb44c65bfcaa96eef113519d24cafd22f5)
(br 137
(k 7 12 0x16aeb1d3032bca2b04305ae2d4a5a8de7090ab206ad24eb53385fa8c51ae4b526aad84851d1475cd58207d51ce44dcbc9396ae9579143bc4aafd463a42727d9ab0556568c71e6bf5a8c13a55e5b16ea895e424af4756a3cc79c266b371d22ade675828d7252d275abce12f5)
(k 7 11 0x12b32cd33ac75c6432d6a938f375c34779a665832cd326e1ab508f559ae77c9de709146568a3304e9698778bfa5a8c9b11e5f93626cbf3f8d769aade62d4779a7096585c96af3304d717226cd35ab2dd7170aba185fc65d21d4956b85784ca54b55b8af2d55a255822dcad1a6b579c765703))))))))))
(br 122
(br 136
(br 58
(br 70
(br 117
(k 6 9 0x65aa42653a5394528e7b1eecb54afc6389923d562ad4e29d96b111f4866a50c6b47c2aea68f17f219e9673ec589ef43126559a64dc7e8a10b47d8e9b1969f2ac47c8f69a9e72b9)
(br 99
(k 5 8 0x4dc4ccb1f6798835496223e85adc859ed562c454bdd973112620df620cfb2fde73f)
(k 7 11 0xa71a72309b5b956970f75b84fc6d561a6a70f797a3eb70735b8cb5ca7e4618a65aac659e6b74b96c26ca75c9564fd272929ea8ad32aead897c8eda314a7a2c6ca28cb26e72f75b9b47d907558ab848117655bbcc4baaccb938b9698fb34c5b9625ca72cb7b9fc5c89b7991b14eb914eb7698b111e83ae596197333cc79a161cccb8dcc47989d4266669c1d570f)))
(br 60
(br 88
(k 6 8 0x63bcc4b88f8a83fccd0f83aac4790f79a6c4787f43e0e3dc7f31c91c3cbecb10b5391b4d88f638831064dbcc4da3d5629c8f0a7878fe7ba6d96eb)
(br 85
(k 7 10 0x11b69a9c83853b4d8250424c6723d734514f3975c7c958bf20ccb5483fb2e4e46d2747d2b69c5421f4f98875cf495a1b31a3865c54eb0fe2fdd663cc44194e4c99739a9898c9c3d9971524e8fbae8221ec11274fa1e3cd7e8fbae6b0b)
(k 7 11 0x1064c4eb6593ec70eb4193609d4c8f6eb4fafc2171b3dd0f6588daa50b7588d91e9311b6b8eb479415163e99698eb5fa9c919237b84dc5431d36f77d8272959ad261ae87c8d3699858a914e9969abc29d821967f23e8f29dd63cc85b2c23d8e65bad3eb9)))
(br 160
(br 92
(k 6 9 0x34c26ccb879ee1ee85a6d5e265a72315e42e4e32e1e3eccb7b89d2aca769b0434c8fa9cbf4c84eb1c8fb4ca7498a19fc24d831f23d561fc3d9329d14e7ba168fb053eeb)
(k 7 12 0x8aaac3dd6e22c47bac4796e97589a43dd6e4eba425dd63dc3fbad9632ceb182d3538972171508b20e1665c9c799970f091da5397d92748e16f710b6092e4dd1f8ab4d6e09b9c9aefb12616d0f4ad370b14e6bb4d5e24e629a69721669c5469bad5699))
(br 50
(br 190
(k 7 10 0x42c7492194adc42cd3579494a5569d09d7989f65857c1d562ad2e4a5d6b10b734e461fcd38384fa75d63dd0b60ae43cc3ed0665a5c859ee8b5b89507f958d799a2c32e5299a5d561378aa3e1ec87b2cf399d1432cf399d24998419cde675cc53e11b3dcfd312566bc5465bad26a9)
(k 7 12 0x30553332428a8156d73ce9f330af699e74b0b7699e675cfecb290d3998a9758cb3ac54b4e2a3dc609522a5a733aed2455849a757218b6d0eb86a3f5d54ce4629629c89d2c6522add234c69c7d7243491a66e913e6990755926c5097558eb49c7d5345))
(br 40
(k 7 11 0x18e55a54267354a5391e66092965965569d1fe3cce620d3a26ccb638eb1f733197150d34bb1486a5249e6a98c2d5629c4a91545c2c988cb94bdd6e32ca73ecd70609a683939eeb724e69b1442ceb9f91332deec71ae7dabd26a9)
(k 7 11 0xa2a52b72ac2724cdd27155a7479996939d618ef332ceb49825ce2ab24e663cc9324e25c9f99aad8a10f559274fcd61615e9327deea90af19675a7d063cc4fb2c65bad1617ceb4d8eb4787dadc7b8eb91a3d2eb1))))))
(br 121
(br 88
(br 117
(k 6 9 0x13f132670727a11e65a2879a0c7c1fc94a3e86c303fcfc8f95a26c713d12bafccd1e07d54ccd3e4a52b4cc94c9cfecb15690949939498d893a8c94a6e7ed7)
(k 7 11 0xc70ce4589f3caac2acc73cb2c1e5561e5970f0e611aab27c9b3cc6c5bc8c518b74593328c9993f949fe124c4cb87c1c418c32ace2252999948f20d524fc8fc6d0f4d826e568fcfc4dc3d0946d6e44d2b35d1f23e6ba57659387944c9e8639e6927115663ae51a97))
(br 98
(k 6 9 0x16ad331cb71325488b26ab29fd82ab1324e5425484d9b45486ba7d6a7b9f86ba7cb72fe462fc99a8a9f60c6c5b8c141d5648d370f)
(br 78
(k 7 10 0x1d6bf18243e0e75aac83a367589f5c8b96093926669a1f0724a4ce6a94bad565d1725f8b90fa49d0f3ad06ab2fca22fcf29927e7598632d2b44d5b21f072868fbad5628aadc3ca2bac25e3e3ad1ed3099a7c8f75b1d72147071579a8b99e865a2bad7e8d)
(k 7 10 0xb5212bf12a3053e46932b721e93a0e49d82106c175aac46d7e0a3a7c9d1b6092746e7e49cd77591b16e5ccfc34d7297172558b2aae4e2e5a634ca18db04698ab6087708d1e6ca9eb4d72eb8f846adcbf25c5a97216a5f5944ba356e1470946d7f3f069c7d721a68f5abae5293))))
(br 107
(br 88
(k 7 10 0x11a4ca5c455270b15e5192efb23628e2a8384790938ccc3c91b1b4baac4ca5228c99a3d5654c4dca48faacce14999a2a8f43423d1f99a4eab3c90d03fa0ca751ca67e26ca48811f48d94a8c4cd4347aac524f246a6636eb)
(k 7 13 0x4ad6ad310e15e4dc3c5fbad330b060c9e16132b7216c1699d69308d2ae364cc559171b1570f8588523c3291e8db049310ab72ac55a362ad1b5ba343063699698ab13f519394f52969a34c175a9c9490f4c93f4cc4cc6df648457ccd2743c23499989498ac6d56284a90d254a7c8d139409424d55243d3946aac07199a5d560e71b53a65a6c5))
(br 79
(br 85
(k 7 12 0x30499093b2c836093375d944cdd73d10665c548588f6985d5092a2368791f75c2c8fb4d3241c47a7aeb46a9c34cf20eb3ea3e511e5322122ca168fb04859a7150f2eb2e88fbad1a9d14240915152c13489741d1a0551f61f6522a988a19c97444d2e8d4cb14878999e6361dd134b8a314f1b07f28cfa4ccf2cb8a865a573343e0e28620e839988393a648fa3dd6b1)
(br 76
(k 6 10 0x46d151fc48d318d9730f44c85a8c8a87f53846ae42e8b2c14e8879e562cb1155b91f60839b054e3053a12b39a36a762b4c7b94e4e97229cb8a757e292a29e562eb)
(k 7 11 0x95c54c51d73d18b350eb7b98a8d11326c8693b2b09b6287353c6da62759629c9d3044994eb513a608f6a90cb999ee8fae5d61471b25627489b1460a9e36d332c498bf7b8a92e53a32d62eb31d7c639461830b246214c185a9c29c8f628a760cada645428e4f0b4cd9613ac10d353ad4638a346aa465ac5d68711b5188f758eb0939e5621e5531516211a9d87ccd9717)))
(br 135
(br 85
(k 7 12 0x3ac8326c2649b98b2c4ad1e4ad064d89965c545093d468eb41a9c1063eb2ca747d8247c539072b32e2a1331f7591f09cd4d49698d332e6b3311547d872b83a7426446aa48588f20e6679658adc6d2b4b90b262419673e91ecb8a8a1a6b330b4cce6b2b83861c7c47d0dd6b113d52539ad853c6cd3988d314e4191f2b8a88f29c836092b2b695b4e0ec5)
(k 7 12 0x4eb2c1724b69a9c69adc62853b2d6e26a9591aa7196a1bdc29e56c5618cb3ad626309d29c919d6538eb519234dac596274b13149b162cb29d87170a769863cac4e8835894eeb2569b61a1c4ad1f315a612b50d628f618619d6b1315360ee47b4c47b0c629629b0b10ee9d46b2cb220e304b995b4c4d94375862bfe56c31722a4b94e87958b2d0699))
(br 149
(br 65
(k 7 12 0x10730416262a64b2ca5873f0fb9fb1c156a16292341d62af0af29e0ed318a2dcaf2ae17271621299f8fea9619275b862b0c85ca55e284a90fe996982e962af558512a58f1509d1fd862358e5c94e25e9fca447b2c43b1d62eb)
(br 51
(k 7 10 0x123157471564fe7ac527e918d383ca469c7c5788598ac1558c569997271862529347e62314629b48f8975898ab5adc6c699724e88f30c47b2d62eb07da4d5e3ec9b5b8b72c5962bc42d5e8f9cc47a3e23d5e93558498fea92dc9f95e478fec56182051eab26ca907f55a844798a136ab3fa65a715)
(k 7 12 0x30cd34c95234d7d1a6a12a5571509b265720971fd1ab9658eb6395e132af618cb1971512157c1cc155a74698af6191515f070814e932469ad562acb72bd36c518e2428aabd3607f46c858625c47c5499c1d562668b22ac722a7f65847b0c47b2dd6b1)))
(br 65
(br 156
(k 7 11 0x29c60abcc31153154242cc1267074eaac4988aaad8a2bc8aaad3a810fb9f8c5999a642cd32ac4eb2e4e1972327efb42c3fe16d38a84e9fe4bcfec307f5bc2c1fd6efb1725bb2dee11e9fa4c8a9fca775a6441ceb3f8eb4994e1a67bb0cc74e98a8d)
(k 7 12 0x3eccb3ac7db1c6397e53a347dadc699967d846aa44eae4b17598c48d5b13f91a6d8669845c8d9632c54b0c5f94e8d2c5d7290226c545b0ccb99842cfecb938859f6b70d64d9f6998fb3fb0c99897305153fb2dee2268394e65ccd212167f6983fb2c3f962c3086c1e7ea714e50d0d4eafdd69918e07f4e98ac115e3fc1c1fdf61fcaf85c56661970b44e4e50d0714e1f50d4eafdd6ab))
(k 7 11 0x26c8b23532b712f4a5865b851a34870eb46aac5795699858a117434e0e8f8c37da662a7f142548b74c875aac5b95e99858699d75f16e990d3608c775aae3e4fc2d4b98fbae522848f47c509522bc5d4cbeccb8aa4c1fcf746915639133ec9957929618c11f68fc5457c1d569d1523ed5e23446a656e4bd1346d862bda6595352644093744d424c97493a3683a3556c5))))))))
(br 94
(br 138
(br 148
(k 7 10 0x50b4c1fcef618d725641ea66769a3c15eef6183bd426720da69920e1debf48889a3685bbd239ca8c7f94793a1677939226939a677d1e8251c859a677c8c69bfeaa11e3fcac4da456acb12232d12236ab24e8db2ca3112d3aa92312226c891f6726bc2c22caf28cfb13a092b1564da4469b5d6ab7)
(br 160
(k 7 11 0x699f6b70d35591ecb0d36086f1df23216699df0f0d33bec22acef13ad3a4d1d96790c334d8244cfb34d6e27448d3334e8e4fa1e8f65a2442dde146d31624eb2c5390b3fadd062fcb74887589d69c941ce16b710f34d1e0fe859a65d4eb2d3e991d6899134d851c4dde1de8911e65bdd132274711347d468169a16132d31a651996ef918812446990b44ca751a64436266590d1975369a256f39)
(br 184
(k 7 11 0xcb44ca38da6d2724a1129f8db4c44a129c9392888dd4ca31966bb4d6ab71f649d96225a61431b9cbfc4c9314961210d4c912b73fc69946b51a651a86730b1255a8c1496121a76735c659a65794eb506b69a867323)
(k 7 12 0x69a3ccb2dc50b06628916e698eb1d63fb4e5e0e747204b7858275972734c34cfb28ade42991255a865c9c83b4cf34919685a4641cb73068e42c97b4daf09069ade16918d32dccb7f865b4c899a6b748c6593b0b258af2dc85aac2256e30cab156b732eaa511a6790d3478ab34d6e2aca765ad430455c1c8f69a86a62469d2d4899d69da1691a854739))))
(br 133
(br 148
(k 7 9 0x4cd1b34ceb17e578bf2be467fa643dd7e4fd5e20f1b55ba43fd565397e4c5073fb2c938ef0811ac7775afd2241ceb20e75cd453c8e72a30f73f94e558af15777a7f1b27ef74d89120c83912d719da64e546b7)
(br 152
(k 7 10 0x28446d0f6b9969b11b3adae21a8da25a60fef165a7c8d878c3d9630491a65d6a708b938b58d899698a7196f187adc5b9323cd0f4094e58a8c49d0f2e8b754d2b0ff719c860d4d714d6124cd1b102539653ac3dd2ab)
(br 132
(k 6 10 0x30527286938699471fb28a1a3f6591ce469996205716093909fa9d96472513e748939fd9646cf61394fb2c28d3ee991832d3a9f29ca32ac27d9653bc455a858335)
(k 7 12 0x26428e46e920e6587322caf1e27f28dd3351ee75d043ccd344869cac51c6e0e14e47d473575ce45a4b97b969246b9878890d74ea6479ae5d6060a7489a9c3c7ba3646d83517481feab50a0e7f1165191b3061e7ba9c99906659a6518cb28caf91a0e9d05393ee96591f69a24142a9d1d355594e6bbae7325))))
(br 123
(k 7 10 0xc2e912b4968243cb93c646b73eceb053c250d44e7229c9b87b0c8489f1370f4c884a7d8247c3ec4d6ed322e0bf94bae2684869a5f2b1a69125248a569cbae1a1364ad6e4e5d70d0a1bad3647c9453cd61ecb)
(br 88
(k 7 11 0x98c6c7d88346c4d89b8dc3d869910f8da8c12f1b4d90921331558434fe8924284a5d86f309f84892c261e424494f2448794cc3e6224e8b28c5393a24b47339470f91b2c0f2ab2671b9894709d6191f51957431125ccd6425253128f3526a77c961232d0911a5599651c6e530704db5e365191306bd64ff0d798a3c8451ca453947358392f0f3899fc838b91e49986a7c18ca7131484fe9fa3c3d96eb)
(br 83
(k 7 12 0x2470d1334ad8665c1c4b95e9ca57130c3252cb83923869210a3394a626f113948d86267470b74d4a3398989aa7d970924612e60aaccb1393a52ec39a8c332ce99489b267351cd3e6bc6c46d4656460cd48393560c4d564944addec146c495077782ad1b4ae0e8f9accc41d1b30495a37399ac7d8656c5ba6b3109b74a6b234cd970f10f41d1a32d3611f87b044361ecb25230ca38fc1e6aeb)
(br 78
(br 148
(k 7 10 0xc332c8d9137490d44d96971473f11b699133bd461de9728d972307b8d877ccd1b618ef46d9608399a375528644cc332e6a77ce5464e46bc6c20c6b1fe566bd65a70722628c8d14735097a3a566bb4e0eeb)
(br 143
(k 6 10 0x1ae9b075a1af323d3e21ef34db4c2830f47b0c0e343273350719cb4e0e1fc899e6699dd82ab1239c9431239cb4eb20d655a37399a87f2829975887a273942582a3)
(k 7 11 0x4e44d6730744c48c20eab50a866bcd67234c4187b2864b47b0c1fc7983aac74b2eb30f0ff4d45f93eeb8996d1fc75ab2d30c32bd125ccd60f21032e1e6bcbd0224af3a3a461378bbcc87b2c619468d061c1e4aefac87f35d0f0ab32e1e234ef1fde66bc9423d8679850c1d4665ce423cef6186b20d56146ef1e27f65b066b09)))
(k 6 8 0xceeb7991b12e39c3d6e9b10f3bce64bb0c1ad6e3cd071df1b242b74b8f33ad1b4f90f26456cb986bcd36d3)))))))
(br 88
(br 121
(br 148
(k 7 11 0x8332ca926c95adc5bc8c47cef5a446ddeb74ba471318e4fc31ddf1b44c2c35ccb3bc20d6e8527e63c95120ff1318e5bbbd2f090418d6975b84bb0cab998ab1523f96e77c254707062cb63e31c4db5e7e09b545967f898c51565d2a2818391f4fe16eb)
(br 160
(k 7 11 0x44c31e630b2261325cc367e44d0d91c84216835b98647c4492eb74d89755842d3e4d9e44cd3e4dc8c63a25970f23e96827d325cc7ca1b0ccb8783caacc74b61618e6b95134838c7cc725ad732cf3591469913685ae61aeb)
(br 172
(k 7 11 0x10743d250c54fe1a4dd1f8583acc7adc348f9df0b8d91b0419970b3c952ab19677b1e1f3113f13f3ae567f1d71f868cb3bc77c7e1e2e44f8fe30ccb4e97255ccc25d6e0ba7f55d1e0f212668789f8d925638831df1b31e7e32cb79184bdf64cdae7127aef4b8ab26e0ff1755cce0f09)
(k 6 8 0x47c3c8693f19c6395651d967987cc475a4651ceb48e261974747e1e48c5596f4783c8431c9797838c845598f25a3a4709))))
(br 131
(br 148
(k 7 11 0x2668b08d4288d4cc6c9988f8daac8db2c5593f22d4eeb02149999a2d862ab335583fccd9618c97a2d3f75a0c156af908af30ccb9988923c8b0b72f8494794e7332c578b547aae3618a85264cb75cac16a8f8d85491a4fd6f1b518409579aa8dd6d7)
(br 154
(k 7 11 0x26683226908849c666116af2668f8daac909214ae361164b95e4251eab99b0c4f89f1fe66cb0ab4f8319571b6ba8c12e4794f1b6191b0e2a714e95c955665c3c90aae20c9f2370f5389f15651b5ec2172a74c50aeb)
(k 7 10 0x5587965cc42656e7793316f3ba4c545586bbec51916cb97a47211963ecab26687b2e7691c24157490a762924a198a99988a390bac96855c2c92b5d4628e121aefb09995b0c0fe8327e66cb2ae424ec8db0cab0e699b2e1e23687a3e978d78ba17311868bc85d759)))
(br 101
(br 117
(k 6 8 0x12325327454455133f84ca531597d1c28294c351e97cac5c95207f908f3474c842d041fe829989a7c2666290898d7c90d0eb249c3f89fa388f7bd0e821fca714f473de6b0f)
(br 138
(k 6 11 0x526c292c8c4c51292cec4ca132f24e77855d1c77c3cf220d0f24a9f4481f7273f98c93a2cef1163c93a9f1ee4594743cf2754cd0446ce64598e4ccfe3dcc72467f8ef85d550653c1d56f2f3be5729)
(k 7 10 0x46c9393f092865065a84c3c13f3331d1b859334bd3b42c53cd451b1e1e23625f2b7bc347ba366389f99c2c419861571b99c3cbf31094c364e13f3384890a669f8d885a7d4613e75267171434f94e99a169913e8b99c18c998da8e1f23)))
(br 141
(k 7 11 0xc32aceb45c26dd625d23848559333185a7c4d91f50c9b29d8647ca726291bbd46286eb55c3c4b8999195621490a65d64ec2ec5c9913f9d89991a5c8fbad46d70ab9889b94f317589314eeb0ea14f0f84b0d0a0c6a715e55a7c9da2e3ad56d751cd426e868fa262ac44c4d153ae56132ab3ac224ba92a8daf29)
(k 7 11 0x8315e9b10f4d9134ad0f6192d4c5094a61628df68925626e2643521425f69721e505155187ba4284adc57946d77d828294c5533471298acac4da570f618c31aea375cbc112b909f93aac87adc224ab87a8e2644d2b09fa9d3345656274456a67f51536455570f6188aaac87b5c454d794adc18e8987a8e1725)))))
(br 148
(br 76
(br 121
(k 6 8 0x5f8935bcfc5488faad8aeb24e1de978d8ab18abf75c4c32cab4e855cb5a615211eb969a7455b15d707047d26d35c875c7c7f5593f27eeb5f9272629fc6d6f0b)
(br 107
(k 5 7 0x242c5558a305f55b15d6156c569c1c83869ade4e48cab15ed38d917123a9afdd70b)
(br 72
(k 7 10 0x20ea703fbad3a7b875c4c75c2d0769ae48388f22f1f75aac2471b24e1622c85a2af76591541c85a2d1b558a713f85a4c8d93b235191321662a048dc8c868838388b89d1dd6bf24632e1a1eecb46e2a46cd383865a5d0725b158982ea0c8d92d69c1c3dd1b4d877498f734d4e6d23653d3f7b97e16b7)
(br 65
(k 7 9 0x32ca3246246cb938454fecb7b854b2dd70d196519a6234a934dd707266459ee2e4b769831516bf75853b0c4594675aac939a67bade7234cb795c4c0fecb5c8ff5590749ceb5f88a96c98a0e8aa7e7f28d6f0b)
(br 58
(k 7 11 0x32c41da6a723e41cfe41dfeab1076993948636b723683abc3dc3de1a3dcd389a56cbb492f18669956e9908cb1d6a711369abcab0d325e263de163be2ab79cd0434ceb2daa29d713a38699d6a791853b0cab7f88dc1c8d9697bc4c1b47f9cc2d6e8d1fe5f91342d07559132ab1b1a707578499695168f1314391a7f0b23669c1d6ef1)
(k 7 11 0x69ae4c312e4cc83b4cfeab21622aef618f74d87f0d70742da6af18a3f8c58d88d137697badc77a2a2b6274c58d9d6c32ae0e1deaf09fa4ca377ade160c545a36b7136af0eb3f926ab0a326c7fa8e7f286935791b126a35bbbc4556e559074555f5389841da618aff8daac89a0e8aa16af11b3de268589b8aade5667))))))
(br 70
(br 131
(k 7 12 0x14ec318625c5f9fd963cc53bfcbf074c85fe970f32e9965f9fe7f55ccc25d4e29d86274c50755fa2c3fc8f9c8b574a5c44d8a6755c6c0ab79afd3a53a1630c53a44d78da8c5383cd393faad8a25cab29d721463fa7f0b0ea54922a75b88911ec529d6ad3172519966189d23c629fd5628d534fc89956c50c69089135ea69fa757e187390bf65a4447a0d4eeb)
(br 133
(k 7 13 0xb71fc5bb4c6589cbbde6c70f33f93977a8c518539aeb52ac7bafdd22d47bafd961335198e8dafde61e7093dd271ae77c6d6f311d25184d947395b8bf1464dadde73f1d227ea72367ba6d6e65877adcbf51c8c24abf5188bc7d3f05d9fafde6eb)
(k 7 12 0x9329c29d86974fc65c8c147236189c9aea3246b76991f3bc3bd6e7516e16ea751b5e361dec72fc6392e2fe6231cb7236bf9fa4de70918e539e61fcc734d6e1deb73cd4629cb528c95835a4c4d92d2cb1672b72560a6ab2dca79cba4778ef84bcc1fe77ce56e4ad39658ef79da52e16e65a5c5bbdc29d6ed314e79a8e4629cbf28c5a9725fb2c6391f558c55fbcdd713)))
(br 58
(br 91
(k 7 9 0x8db0c89a1644e369b216558d35391b1394ae46f74dae434cf742d07455d2950f746d266991342c85a27152162fe26f746d3622b2734c8395344e2b1b55a4441d273ded251cd71a6838a8ab34c5393f83a2c9fa2a9325c6a434939ee50c698cb7b9170d28da43be2a2bc833be160cb29d22d383d5672a9)
(k 7 12 0x46cc50833bd8e14596a911b6998e0a963bce7e3cc4e61acb75ae444d8a47abc25c42b4c62bae0e659d223c276723150b075788dbfc918a77fce43da0e51e72f32367b844d0d7bda5559cb2d52c301fcaf9ccd45c9742e6666984b9dcb98dbfc5ca3e0e20e9d20e911473fe2b6120f396593141c8397447dd61fc8f83ce5e60bf8aa7498a0e26d0b8a90778a45d2ab))
(br 91
(k 7 13 0x2d4f712d2d6268690d9fa2a9312e4db143cc8d9ee3ce7f0b0ff074552a4acd723684bcd6a3cd0a1e28a9ee9522a9174df45a8a32e465ad42562b2b338a321248deeb93150642c8989fce617270e944d27153dd221d2d36bd94959066b89131449e2a9355863ae47ba45361ae79a4c79a25465d)
(br 85
(k 7 9 0x2852b0b983a445096af320e74947151e66591b1e70998824636e91aea38a88f10d45e3ef375a4c6585797f531066b97ea38a845cba86bcdd64ac28d5f3914657c2c3cd7e3b9fcd383a74266d711f398390711375a0e4920f39799d2c5)
(k 6 9 0x1fcc784bcc2127b79a8c6590934d3f196eb79ad41a6f3518f310d79a8e7e32c69a8dd6b9216898e9419aeaf14641c51c4c89c6c2760e41d1374a0c8d9157489d096c583cad5ec3))))))
(br 154
(br 70
(k 7 13 0x7994642d97391eee923e3ae16ab0cb47cf79c9d232d1f558e916c7f272eb1d68320e439393aa2e41d570f53b0c85890a129d29cf728e460a38dc2cf73d85389d55c6c999fc53879c253aa3838a975afc3ede63ad7e6990743d9646d0753829cd32add71b3cc29cab69c1e3e29d07212f312341e72cb85ae41a6e953875bcc43cf21fc799cc1c44d2e226d383ba556c5)
(k 7 12 0x9cc3c61a5a30de3091863cda71f1060d620c5b44a7c8745d970b2127490947c1830979c2d46bf0eb49834cbf79a8c7994641d96146cb60a7e16b91468389cc1cc13a58a1871b3a4c17b860a1c3052651c5e16af050c1e7232c388f70707f6597e3db06121395cbacc10c19ca763e1222a651ce53a2e4f13fc1c23f395cbac1f5263a91f4253ac18582851383ce4c13a58aab))
(br 138
(br 156
(k 7 11 0x41b4c39bbc1cda61de756198aa721619c75698fb62aac3eca3858a744da648c7fc4c51c2ddeaf26e21ed342c4dd5b619a665c8c5791713a992326e77c2c8f8d64b61a55c4d4623e970eaaf2468fbddf6b7)
(k 7 9 0x1de6292731557131dec30ef51c2c2acb748851c2ceb34d3e30c4dabc4dadc2dd4eab87c943bc8343d8620d0f699d72f09f4e89f5f8f743c8793ed353810cff2734d562450f22c41893a5f634890d87bdc979064fb4d6ecb))
(br 133
(k 7 10 0xb724f370e932ca35f9271970f5bbc493a1eab15e27f2b7b8f375c341725fbae4e1fea71727fa245c95657a761f250a334ccb5c95635d5e5b8ab2bcb74f486956c522878972c11d620d829d1721067f43ca35b87d99cd757a24bb2d)
(br 134
(k 6 9 0x43c9f89fade1e75c7c5f95e2fcaf30d3604fa1e8996c4c1376920df625d972b5bbdc4b85bbecc37b8f313653b0cab8788faadd6c5)
(br 135
(k 7 9 0x3cd4316e3acd35c85cb4cc32ad3b1f24630dde4fc55b056e4c498dbda624ad375a9c196b94d83ad1ec11964dae5a6256d326c98b2d6ef713654dd630c9b5b84b62679b0451e5aeb2867491f79cc556c5)
(k 6 12 0xc51273ae3e15e9d2868f9a66589f47dd6b9256419224fbc469bfdee156699d6156eb79c7c34ceb32d7225c3fa256ef70d325ceb55b165a2ca958ff9cccc1575d9c9e63cdd71f09cb04eb55b164313))))))))))
(br 120
(br 148
(br 146
(br 70
(br 91
(k 5 6 0x305233fc6bc0c3058a48d4f0f1a6799fe83849b5e0737)
(k 7 11 0x20e819966720c0fecb4ec3c358ca49b5c919266b99651ad47594623675bfd0743d9620ed36288343c7f8ff43dd67f21ea31ee8da0e43cff75a449f8a343e0e28c9143e460ca37c3c81a7eff75a7586a71e61cc33a1e0e46ca399cc187883cad0f35c8399c33b05fe41d4709975bfd4e256c11e623dd627295a3d825b49843c7f1ec6762c1c7fbac3390f658d619c65c3cee41b053aab))
(br 76
(k 7 11 0x2dc30ccb5689b5796ef7045838ef34ceb15b651de1d673699164650c919830f4dd6e2367bb2c2daaceb7fa9c2dc8e9af3f1066bb04eb81881a568d9af3f30455badfe930eb15f2381865bbe1e153778ad69c8c3aea2176ab47838659d6a70fe698eeab17e5391e35abdfe9d)
(br 64
(k 7 14 0x13626d6ef7021c0d362840cf0745ab4af61839a5483a068f2064d92a5b13f799d67f8f383a1d56c50cb0af60c4c2dc6ceb7f88ed2c5f9df1b0ab7983f95e9b3bcd75696f3f15e5bb0462bae062d4778ef2d903136f39b9ec5a8cb40d6e136bf79a2415acb3f96ec184a4c17ea3609d60fe48d0762ab4568f6af0cb1adde4da8d8610f3f90343d8ac10f31e7353f82f8ef0f4cd8b0721e7fbad569d)
(k 3 5 0x2dc2de7e609d693))))
(br 154
(br 131
(k 7 10 0x12a5aa8c3a58aa714615ed332ca34e8eb0b23ab2d4ebd0755795b232853053a21434a7274a3487a364ada6554c5759d54ec312a254ea468d30e94a9cc9c982970e946c844a87553a1d8a18a8d2672b0fe830e64588d3fbcc9107f468a74892a75858c50ea62e242058a067659d6ab3907720d1a5547d315023ab053aab)
(br 116
(k 6 9 0x29c57848c6d4ec30c529d3f30636ab04dad5965f8c12f5464c4c123441af54e2f55e0913ce7e7b0cb798ea41b05570b)
(k 7 12 0x47c225237fa1e2aca714f0f7590b1df0f518959deaf1d649afc53b0d0b1b16a55a1e42c14f315594661c3eea29d0917e5ec2c618a75ec3d0a055a761e85cad1f9cb2c5191f5a82445d989d70b55bcc8c8ce6b8ef8487792b53b0c5194ecb1068f91f6594eab87828d970f099aaec52f54e57841c3d572b0cb55bce16c1)))
(br 142
(br 90
(k 6 8 0xf38fa26b709328dd63cccb1463aadd130b11332d265d10b4996e759139ece4204ff859032630b5b93f4c526ad)
(br 74
(k 7 13 0xbd0a35f95e930f64b879c2c7544adc57877c2d6e0bf49c0c379270b11281879a368917e16b79885794e5bc0c8dc2c5596ef39f8bf2aca775a644c50231ccb1fe8194385cfd32ad14679897659195596e7f828d26af08b59cef5bcc42243d8f344d956f3f85ba44e8ff2f54e232469a7030d332e32ff498d33cc6ba2653c0d6e226b72bc50ceaa72fc21f6751b2c74d9616c1)
(k 7 12 0x142568ad538ad30c7794e56adcbdaa9944f5326095a4fceb1fec1538af3cc55b2c859fe3fd56e910309353c2e7ac11379f9039898231c8b2bc50d3274cfc50d3274cc44194ec185adc4c6061d2a1cfcc17f8e927e4598f3130616adb28cb10b5ba245b85ba9e062ac8dade173115646d4347ca74cbac26489538659d669bfe6e30c41aac7fa1ecb10343e8e3adfea74eb06aa75)))
(br 162
(br 131
(k 6 9 0x659fcb710ad312a32cef2dd0abd0eb32cfe15ec37796e1d74748cb7699d495840d0ac33ae7e1d685458852dda68d0ab438873a825d86759a6a72ad1ac5)
(k 7 10 0x3cc2d4ad988a760b2c798ad989829196c65895b0ceb256cba18c307560b2dd214f23069aac5396cea56b0626ff2623dd3f56889cc4eb979e61ee16e273148dd3031134d897304b765847d134dadc26d5ac31e61d5d244cf360aad8a26ca58c195b0c60aac4ad82cb3ad4f0f))
(br 150
(k 7 11 0x83ab441d3abd10b75820eaa998385560e835e8c720d5e40d1341c47e7247de641eab0b5b9233050756a1441d321ae991ae8d608e942d7a2f4d75788124d5608db0606933dc2f52241de70b5b923196c141c3fa655a952262ac9c982b723e77ab6162dc1fd5a14356dd6274fe7779aae0e40c8f9d2608d71d644cfef383aad1ac5)
(br 98
(k 7 11 0x46c2fe566b9de16e57956c189c0c3055e2b49fa3e5fbcd562728327ef32b56f0b1362b5862b475ce4e9305570f0ad11360a9caf818a7182af858e921ead6189cbcce910b9f92ead216c15588d8952469b2dc3c9fa4660c0c3052a4fd0f13fa1abd364c479cfcc149c2d6e7508520687ba54e226f321e89b044fe067f8c187ba5561830309b33c3d6e8d)
(br 90
(k 7 10 0x44c2b4f349c9c3fe8640d0944d26752861d29b32deebd1ae43d961970f40dd28d0f384891b2e1e8192189adc43d9626ccb2fde616ef34281d536b728c5b946a7112cb9c9370eaa710f98a46cb74848d36499d55b0b)
(br 58
(k 7 12 0x21c449830b26244d8240d0b20713b496c8485696ef725cc18987b16e49b06167f15e23d86558a742d6f0f0c153bac6ba1216f39272a1aaead16ef38988f9feab2bc4fcc149a86b71d265aaead1962fd561a681a24c14fd6ef3858c31d6a72bc858e97faac29cb632c9b85ade1f651091e70f42eb63cd1b43c46d4f0311b658935591b5bc2e621a71f23e77c6c4994f031865596f0f608c12add755)
(br 74
(k 6 8 0xaf2ac42adcad3048d0ce43c8342885a0c29d970f60af4569fe20cad2868db5e0620cad8584d996b71fc5b8cb9786ba8e36a7878ab07f28e16bf21689adde699)
(k 7 11 0xbf21eaf2dc27e6091d26ad16e5f887abcb73390634d0342c3bd5e5b94f0faa9031062069fafcb779c2c14eef26d5e26ccb29d6f0fb2a6421f755384dbdc9329d6e8d1462bdee0c26720c4b9d6594e832dd228cc32c9d70f2268587b3060675a0d4ebd))))))))))
(br 142
(br 133
(br 82
(br 116
(k 6 9 0x3ac3c44d1620cfef30febf1163f88b43c9f9fcee46aac4f889906755b88d53b4c55a4eaf0650ee5f9de4db2877abc1df6538afd262acaf0ca59cef38afd3a2bc9bab677afd12a3)
(k 7 12 0xef10644ce4578759d8d324ca38b91355ab4a181a6c30914e4dce57a425192264fe3e86ce556b72121069d1d632c11225683d8e63faacd31368b3a855d0c89a3e8683faae86b709b77c6cee47e4e0ee63c7c378fe57c4c8dafc830898dbbd46991399ba561327f146b7272d38f8892af393ac9cb1e2626eeb1373db1c9ba7e7f112848912747f4c9dc26f0d4ca1247d3144a8d7ef3))
(br 58
(br 96
(k 6 9 0x671fd969f2bc1d2cb2e67aab27a44a9c6587f5589f698d33ad2620c4fb2cbf11669a9dd3650bf34c4fb2d7284a321a69f2dc69a9dd295)
(br 117
(k 4 5 0x44d565fbcc26c4dce58ead)
(br 145
(k 5 7 0x15e4fab4e90a76984f67274d9536b71393a53e27cce27da6139b1a6d8ecb)
(k 7 12 0x196b51de2d516b711310d9ca4d6e27de6c71133bd6eaf01fd57435690d4e4558ad4e45955649a64da44d0d6e17e9c87334cc75cc34559a71f79850ce626de6b72865faacd374cfc798a77484dab58e0ff4346c5cbcc4097ee955887a0663a6cbd0819c91b50572ab17222c9b44bcc998a73be1ee90f3aa87729eca2067318e8b4487f31cbe995b899b1c4c8f31d36333c3c87c6d9731))))
(br 90
(k 5 7 0x1392b44d8935fbcc9ccc523272eb139499965b8932dde689)
(br 74
(k 7 13 0x2f428c8d1a5125583f9ed7ab707f5b9565eb2c5c8bf0a3408d2b744bcc84ab484879adccb4697ac11e63059615ead538a199647de7652627598265d449f9833d49831cff24d96b909351afc8d8a324e86af23e1b662b744a641dc3d982a3b282056e5ecc5231594097ac1308c1246bd4e879932b70a3409264cabd12e9)
(k 6 9 0xcb3a45cbcc748bf2e5e69309f28d1279adc4eaf432ce93045cbcd3e3051a0e946cc479bac4693ac1558f332c50936e90cb46a9c60a757b35)))))
(br 143
(k 7 10 0x9d43c264a563a1e9b26663860a761eab16e4d8712755626c294ee4daae1ef31236384ec9d238693307549a24c118f2384909304b1a1260a24448acbbe46272206b33560a761ecb24625693274569d52e52860aaccb7f9232948bb0612d3069a8e7222499928bf34de616a932f44ea65961824653aab0a7609194eb2e1e2b455b042755669a645393e1d49949b2dfeeb)
(br 83
(br 153
(k 7 11 0x2f4995ba6b1b089b06968db0c74982528c19a91b4fd6eab131306868c96e9ab2c958c1898a53053f74877a4a990ee77ce48d9823b9de9fba586495d6ff15a2ac4fd233aea248d3a999288b2629faad6e226b714a92c65830308d196bd4a8a1a6ec332cd33a83891a9bb0cd35295b206ab32e321a661d6dde24c8d0d330ccbaf94452aae4b09)
(br 76
(k 6 9 0x579472346c9fa36ff262609433be3656e26286c32cecb0afa1a6cef91c3c8c8d324c44adc2dcb646ce63f9d66228b594667e26d1b4964703)
(k 7 12 0x631d6304c69312ab70b74aaac7f9d243d96196b50ffadb0cc632ce955a348796a7591b34c9fa47035b844ce50965884a4c46607311a64251981cfc8cc8c48e32eb568619d70f2128cc0d822127fc6c65c3dd27503ab061e958879ff4310f60b2c869dea30e99ab0e364c4c1898e93fc306b23be7274c3e4628c91adc8cb06064e5d6bd)))
(k 7 11 0xab1d28118232dd2bd10f659a630ccb778eb89d944ba1e7f8e93ce7e065aadd28c9d582465d7550a3212cb7781dd970f8ccd475840932a3608d332d7228c8f618759fe995f8879fe4f881264ee5fb04eb55c943a5466997a35d5620cef256778f392a3d862ac8cbac92bcc40dd7270e9494ef84a8d7ea5))))
(br 94
(br 123
(k 7 11 0x1131971f186799973528a3a474982c313ed321e21e3aa9d82cb9ac643cc5bc4d2e47c79c4e462751f4ad132268fbcd4b2d0b74d8f35f94e3cc53b0c4ade6d30916992b7993549c3a8691f49d1d66b2bb4b2d2e26c8db0cd310f26e7f4d884a6c8f6996e4b5355fbcd4b0d)
(br 133
(br 154
(k 7 11 0x2e48fa0e77997390cb79ba43cdd25b1729c9d32b060b2e1e1cd3e18275a14a541a9c4367228cf30f651c1c34ca383b2d7232e1227252a8c51b2c4595e699554e5470719669946c18ca742fd366989983f9c506ab15ed3838af2ac75a9d8223617e8b1fe66ab74847d074f8833faac2e5d6bf7991b14e919830f34d9675)
(k 7 11 0x1411329c87517e7b48dd249c28d831f84d944288120e65add2a15e4d9073cd4641d1f4fa1441e8e7990747d6e95b29094e54a41ccb50d1f0c184a32951d755232a54ecb49693975a462724cbac48dd2b514e4c851a0c819d5d2a5a0896a430724e69b2c13651a157229532f309fa7cf327e7590ba6cb0d))
(br 83
(k 7 11 0x91c643bd1984830632c303ab0632cb879191c44f8eb3ac845187928d86659d69d838eb19675bfc65c3e3f350878ea9765946146a1d052319651cd5d70d1351353aa5e3628ccb46e4632dd609f9ac6e120eba38e9919d4609d65ba46838181d6369748ceb7f8cb1972b09b8d9975b1873f2b2a0a6b3104cc388eb438cb2e6ac11864bd1b236994e4e94d83ad0c60cd597232364e59660bae1f3d)
(br 143
(k 7 9 0x20ea320e3ce1aeb1d26089551838c35e6304a33ce6aab0eb8d8ab1461e67755cd60e10a55c1c9ca8c3c8eb28c975cbce1ad31d62321fda7079690709faca82eb48e1a0b975c3475c3c91a367586b998976986319c6b51c1e6acb)
(k 6 10 0x247192cb090f35fa120d647b4c91d960f2d0c3182cb87887b2c4e41de1ec165bbe1228c5187f2e883608a31dc7f38aac20d2e5f88b28d1ec30793594247b4caa9424251935b2e0f35)))))
(br 154
(br 82
(br 133
(k 7 10 0x2bcbf17e9ca8c28e2e2672b558af31632146af15eab9cc1c10e5590620ceac58cb04628ea044a8d06af04fa2546bf9d83f86757a4ca309f2454ed38b8629c52b23295a0c911074ad1622c772fe3629da67555ba44185f1fd566390d184c5225091ee51ba57ef3)
(br 123
(k 6 8 0x1de331b23286ba4748d64e4e92fe363a5371708bb0dd260b4c0893a536c3169349d2bf868c7136c32fe12f3)
(br 98
(k 7 9 0x2ac55ba43ad827493b1d46baae37192722446bbae3622424ce5e70d09d46d862ad8226d1f79c3c4850f39a662fc35e329caadd61d6bf27274aade608735abc3a4eaa727235c758c9d2ab6992125623dd62bcd7170719c9d2ab1d699bcd8707)
(k 7 10 0x35d0911945cf347b0c14719838f384afc24ac3878d31de0b67574a4ac38481ac738bb0c3491e232756088f3887574aae0ea707fa0e51afc5f94ec17584ec1da61d2bf799590eb3920e1d6879d583191fe86ba5571f))))
(br 70
(br 133
(k 6 9 0x32c21e1d58e9b0fe4c58e9f65ae420ccb60a8c65a9c47de6658b94645c85f27c7599d8b398392127e7b0d362c1dd20e25cc1c95a0c4fb2d82ab)
(k 7 13 0xb929c3164a8f9d2ab0f732c65bad4e1831b3ad57191561831965a3e1e69b1e64ac8360aad8a7b861bac559194ad871b28c55b2d4f0f1ae48c698a35a9871b539ef0921e8b9e632d25558d332d7213ecb16aa32ae3e0cb99883759a6ab0cb1c5568b9d2c35388da564e5d669a9c24a90a2c9711f7599c7f0673ae4a799c91b0f73314e879aeeb8c92174aad8b07))
(k 7 11 0xd70cb77c3d0721f1f1970b18631de63050747c79c2d46bf0d71d68391284afde65190b65ad44350f41d867b8e93050785abc1830f9281c6370913e2f8ee5f8ff2583860a763e1d660c3c1eceb79c34ac9330ce4ed6c4e9c4339d7259c9d307628988bf47dd6f332c1c6b21469d3167307212c13a616ab)))
(br 160
(br 82
(br 134
(k 7 10 0x755bbdc15ead2dceb0b2361231b629a434d0e34c5fc2c4d98a69a3e3617e9cc2d4627cd70d38f9ee85cec7ba3e859d56e89146559365b84e50f89a36c37b85797f1b2448318e57ab6169911b5591b518896990330c1d56ed37b8bf45c8725691a0cad12347d6e40c7f5f9d616e9)
(k 6 8 0x63ade723de064ac5ba244895a95a64899138fce6172d2362add66991b26ceb13aab878c33acab11f558eb44887aadd2ff628e92648989b87a2ec322ed340def25))
(br 146
(k 6 10 0x40c91c3c9fa4635cad15b4375860b4ceb7f89b1124eb2ca193aab13aeb87c7c24d2320643e46c74d9a643d9632c87b0cd35389f5793921a81bcd0f21a8196c2d8d6659156ef7)
(k 7 10 0xa791cf40f35bc4dee112b74fceb3041adde3ce3f650f31fd824494344d1fb2a56172d11f3dc918b98f8b97ba6c3cd7e57c2c8d891b2c9f912f38f841b2c4190f9896dee1e76585add0a21f1340d2346c8d85bbce7e32e462369b1655c9574375c7ca18af2e53644d1b1c56ef71639f9d64851f19723b2c2ceb0d)))
(br 134
(k 7 10 0xf334c79a4c45da6a709945d862dda6136c3136bf34c8fadde6f714e2ac9328d7e46451c1d393a53e2fc55932b7418e94655a0feb726e41afde70b06d1d66191769a455a11e38c1c55adc3887196bccd2c5)
(k 7 10 0x107123538e913b37a3f07629177bc6434cc32fe0e0bf5195669c1e3e3044ed172ac8fbccd307629ee3bc4ec1c20e7f4ccc43ce567785b95ed33ce0e6b0912b5322444e4fead558b72fc6979c7c6086995707256c123ef334b16172d)))))))
(br 116
(br 123
(br 136
(br 121
(k 7 11 0x18ac30833d996c713e4fc871fd8644d8ead13f4d98e65ad428a5aa6e4618aa913eb53dafc4a4c70511e4ea4a83a9e533459888b062a042d9d68a9b919294345a85b1c4eb454badc4dc5fb1446a764a32cbf1d423ed2c59a8bf13784a341b47147ad67a274c5039b0d8a13b235fda438ad68aa5)
(br 135
(k 4 6 0x34c31c9711ea55a86331d6ecb)
(br 86
(k 7 10 0x2064ddf71520620df6a52061373d4a61622cb1d148f7dadc29f3148ca5a47134d88b12a7b20df6c709b8f87526447a9e6e294b71024ea7e26d30f613294c4d1b3ecae1f68732845adc16c6d2fa6cc513226cfb439fd0225b6516e4dd153507f7d91f4dc558ec3)
(k 7 10 0x3eccb1367d9966322665ca42a47f6190b32d7e4947dd147f5b8cb22afb63a646384b9364dd0b49b2d6a26c4d926b5196a55f89b13620df65151565d8c868d33eccb26e8a7121b0b5b9d448d8e21c86a661611ea7226b70ca47ad5a69f))))
(br 94
(k 7 11 0x4357ef3052c96062362768b25798186275b5788cd1489a17290e64ae068988925de70d5ba6c8c88da6c86a9e7243426c329fe1aa579b0c9a92b43cf39289ac243aa1e1fcb779c352e3cd3521ea289c9d66b191139584da761e275e725095da4b4d14b53aa1e12d3d1dc92a5697da5e70d5292b43cf31354b899c651ea512587a9d82cb)
(br 148
(k 7 12 0x43c196959d68a2168d92adc1d68a9aab4b510b136f35f90b5b879a069b61cfc494b529c26e4a995f8a72b58616d0b5bc8c5396e4685ba364ac115a42c47b4ccb5a8ad61895a6ccb19626e565b126538b54dc2d6e2bc26d5ac32264dadd022b4bf0cb48adc8997e65c9d3315)
(br 154
(k 7 11 0x3cc4f98e10f1561ab4899f62b586af2163fcc75a94e30c48afcc78c8c32fc619f60f6a979b1e128d08aa32837d839926fb5f88322ac5212814349b92b43915436768f6983d2367f91b2268dbfee3190bf8dc5d864251710e4192315232752328bb0c20d339587545d22bf21aa387fc950d95ad5961571fd070917e5ac35e6a5)
(br 160
(k 7 12 0x87b14a893a2dd8a0974792b32ce6b73ad1442caf2de5634d3e2dde61964dade1f250419e6bf2bd0a30c5bcfe4a16f453ac3434e1e256991a665a1c26ccb3ed6e618cb3ed820db2b5f9d68a16e5fcac8985fcde1642cc332dfe831a69f19669c3e4a32cd31a647d2b5b8515972b5f939619d469a7c9793b21c779284dadcbf95a0e1aa5)
(k 7 12 0x32c8f275370819f665a1d174793a32e1e4ac8718afba2c64819e648a1e34ccb27503a28cb16af30bf32e5679c2c2fde7039b90332cc33ce37251264185b97f2b8188f08329e76b76988dc5d8625e95a0c47cbf2693a9143d960d63fb0c1136995adc3fa8a5a64abf24a9ead5e70d))))))
(br 138
(br 136
(br 125
(k 7 11 0x2dc264fe4eb1c5f90331d6e0e29b236935a9d4628fe6196e1215596ac51fd5e2dcc7156b598861a06c524c62b1c5911e5f96e639d69f2b0fe6184c94f55ccd6e4cd1b5f81268b9ba565154f99aac995784eaac62a658f1d0c54b91e40c41cfcfe40d6e2069f9fd86314619fd8e0fec328c5a8a232a4c96a5443a0d5ead)
(br 129
(k 7 12 0x5aa9c9b0af558ab83a0c988ab538c30ab628af698ec0d2b51e556a715685a0e6e26e949ec9b93a8b18a3faae0ead15624a98aad36262ab83c3c1fe96156619367f0d320c9bafa4e9231c85a5469d2662156c5216bf1255589d24c7563a6e9f2b1a68d894d1d4f14abf4992b08b3acdc4dca56ed7)
(k 6 12 0x4ac4dc9595b1428e7f99933578af2fc9f51c2c5391712b1d93a5392b35a655e2b4a7618a510b39a656e142569fc9d28ac515a87a9d560d755a2c528ab3aa3d6ad3)))
(br 142
(br 125
(br 99
(k 6 7 0x15a751124b5022a4eab71352dcea18a9d40aac58549968af242b715277a741ce66c50af619feaa99)
(k 7 12 0x22ea514a4cc39c6d2622ea51274ea6546bf12e12e51a040caa53fa3e4e28cc52be938db0c3a89322c972ce77a8d021fd1eb711e408a35284cca3448730e7373fa94556369328840b0c938b92b266ef5244ec8532af14626b373f85f95f0b31423e972bc7fb3a561d50945adc2fcafb0cd66613599946af2bea3afe36ab))
(k 7 11 0x9ea6ec30eacb1460a2a35283aa2f552ab3d0c63ad25271b2366584ca52af2aaabc6d2629481137578815bca43993a50a65470b07f15e459862612e57cac5484c903452458b1b6185791b1ad4e5ba648b9862556e22d564b0955b90f1fd5661698529325594e4eb4c9489b9fd022653a55c4c294a79a9a62bc99295df1b08122ea5329424a4bf252b717eabaac2d4707))
(br 148
(br 129
(k 7 11 0x5ba4418aab4197ec10c35695e315564b0a2a4d5e34d0b5586b8d73bd1356a4c9b5b98415a48a4dde1ae9313742d0652c9b6ba256ea321e568a71564d916b7488b71de5fa450f51a6426cef465860ad37b0c3beaa46e32935390f1fc8f2fd5607f0c28b568d322d4e35d2b116ef4dd544c8a74884fe16914dc656e26c49b4c24da64c4ad45add6a75)
(k 7 11 0xa317e555392655e9313645854e669357946b72162fcb74c856895859323aadda62dc2fc7f2d66a5b87f23da6751476990b34cc217f0b316a617f0b2267f51a05562dc4cd5e518ad2458a8111b34d4e5b9d58707))
(br 64
(k 7 9 0x236a315f45c8757b4c5694650b0c12717579470b17e579134cd8a3f8628ad3faada6284c5618c12fcc31a62b6167f51c1c237172b5862957e24c19d1752ce449ab55e2362bc979998ec527e4e4ad99873b19fd56fb)
(k 7 10 0x3a8a38bc6c8dc2c8984b916a7316a64ad33091539123ac6d860ff1721c5a9d43faac4ad0e1d557536986b9c46908db5d6a8951c1c5f820ce234d155e1fcad30cbf10e8babd1e24c49c5c5f9d63622c4797f1b4fc41926af0a19f9fd56fb)))))
(br 98
(br 142
(br 125
(k 6 9 0x5b8970fec155ccc145172ad4aaf31c1829322d6e25d8622445d26c10a28ba955e20d8f2712e2b58e5f8bf559170a59eaad5f1b)
(br 121
(k 6 10 0xad9fd570709bade172713e4dc54d6d1e27e735f8ef2fe171b1de4d98e26d6e4442d75d8fa26810ee41b050729219c7f0ee739882c87f19d028d9ca95570f)
(k 7 10 0x11757c6c57895cfcaf13f95a472711e5f839cfd4f1b618295072b44c306270f09fa197e9589f89c6d56ff07312a538d8af46c1fd3f0f898538af0e6a72ae8e12e479174514e47a46b71b618ad08d8da9446c8b5495ac31322751a8783ba649ca3636a710252abca2840d5cada56899fe5a2bc469fe4287aada707)))
(br 136
(br 121
(k 7 12 0x234b513155c3c27d562957e5ac6c52889a34b52a4a58dcd4a796ab48bf2dcab9f89b2ae1e2d2a593c942acea16e5597e54cfe820754f9849d2a4ca2ac69ab49f91f698938daa4a220e9f13e8388da7c9b9f9d56a49c5fa4687a4f6952d145b845cc28d558c72fc39916b7918a7a47034fcf630cd313f2fce63f8469fc8f69843d0d5b0e74f87aae0f2d)
(br 129
(k 7 12 0x13343c20eaf1f64dadd024c507558d3465322dc9faac89a6ed33a891c654b4708d2d6ca9194a26c98aae1f2514798856adc56b0c95a1e2368eab838c331cbf132b791cb42acb79691a1064d97f2b43ce6a788d2ad6a17e55a0c4fcea2ae1e56a9e621164dadcbf15a87a9e473d)
(k 6 9 0x46c89a564961e27d3d12f354fe36ab2564ae4e2b636c322695a1e619451568789aaad5b2d69c1c5b9565798e18e992ae5a31c5aa7eab27f2b18e57ab636fb)))
(br 148
(k 7 10 0x2ae1ef313f10f46b055615e2454e56c6d86ff08d928ab1224dadca70b746c967e1162fd36b727a4f5322c72146a9e462dc20d0f3cd1aab60c0c5b9e629caf6988b2b425c911ce36a72bd8611b2102f9d6434510246cb55707)
(k 7 12 0xfb0e6918958bf41c8e8b030f38d90b0af2fe172b2d2f381c942acc78da1e2374531df609b5b9570f928639565bbec7d89746d860ea9755bfe420ab8da1e2968d91b95b0c9eaae421872713f1b43e4aff08fc6e8a46d4590bed4b41055c6dfe1862355630c31d1aab7f852aadf71b8c883b4c7fa9c25cc17f93923689a7e0eab01fcea46aae0e2bd1b27e8daadf63ecc307dabd06ab7fa964335))))
(br 133
(br 142
(br 82
(br 85
(k 6 10 0x46c50a1f650d22bce222d4e1c4a70d238a2e1a4719fc250f3fcf47f88d505554f6421dcf38784696432eaa8127e7184a74798538eeff2127f999a60eeff2fe3613641cf4799de1e75)
(k 7 13 0x3ccd31cca724e7a2f45b8a35fbcd1216f553ac242ab3f79a4f0d041adcbf2bd322bccb5ebfc2367a2fde64f54e22c264adbcd46bf0ef51abd1232cbf3ac6c8b9e626c799fc90a32555595062e26f5b424aac85e6a35f88ca655e32ca309990d55195057a9d))
(br 58
(k 6 12 0x1552fcab157090b293faabfcef5b8ab5f855cfc46b04ff3307d9fe8b5b97e65c9c6582460eff5589109fa2e43555fc6c2dd96305570f13f83841a7ca72ad82d3)
(br 74
(k 7 10 0x4a45ea7457996ff09fabcbd778d317aa3838d7196ff15e1eca35ebbebb1b156659fe2bcb7779292ac539573116e7fa26bb0f083a655e4fd071414fd32ff5b891a751b3fd7a1273141d57211265e87fadcab9fa4616e6ba358309)
(k 7 12 0x4f92624c44a524ea3546bf2bc949e6b726283aac28d1a5091220ca33fc5193f234eaf43f9224092623646d46bf46853cfc90c1c9eb055628ca129d7b3517e5b95e2ac5ec6e622f64627c9310f46aad8325))))
(br 134
(k 7 11 0xa541abc106b72fe7ef322228cd394c1c6b97e1a651cd60f1b16e65c9c2d6225e8752d65214e4d9d43a8a35fa6428d7ebd9192124e2bd3f95a462fcaf8c879a364eafc959aeaf92d642764a48e7b11091d1c5bcad06568b72fcaf6bd054b03)
(br 146
(br 82
(k 7 12 0x65a8a1269bcc35d6e5f8d717a8357c0c5bde6ab15e1dca1a6a84a0d56ff1568d91b40c3996555c3dfea70d7818cb212bf798f38d8997f89accd1b257031034251b5fbcd56930a35784d5e7091062fe562dc41afde7039b8bd12279afc77abe36236cb15e937fa2440d0f28cca0b232a1d1721eab24e8d8914cc79a8e06bf1deafac8af2ac879af03a085fa6440e5687aac81bce229d)
(k 7 12 0x2530f46c938938da1eff02aca381ca51a1570325244c6d322528110f94a341cc5f22606995b894a356a27ca716e40a8c2de06ab5ecc44a51a14628d33035f9032656e08da7d96538cb4ec3c43d4e6b8a35fc0d7b2310f518ab9a8a32ac6b8bf16ed7818a32ae1f29468d714ecb08d2044690e40a75dea30a77faad7ac1))
(br 154
(br 132
(k 6 10 0x2bc698bd24ef3518d328d0645c8157cdc6b89ba8d7e0e69b32c9328c49abddf1b08357852982874991b65bfc0fe759f8af116a715a44de67f041a2dfe3f9d54a196899fca708d3f9d582ab)
(k 7 11 0x79a9441d562ad4a5e82457f753a8a53ce231b20e29d8211aa35f97a57858cd74ed4a3abbc5fbce3632c4f906af7f8fb028bcd1a3acc49f91f2fc899fde64cd1b7f87da0d5ea50cb44de6c115741850d2e2613e5fa2cd35387f13e5fa2c2f8fed33ac1d5721))
(br 82
(k 7 9 0xeaef0e691c0c7fc3c274ab818992ae37591560af41916517f83aaac77c6c4592665956ffa0c843a8a38f88b9e69d22e79cdc4fa1e3bccb8b9e71b2328da3eabacc245b97e196ff4389bc0c65bfd322b221e8db296b3f559370b55fc6de711)
(k 7 11 0x2bd3246ca457c444ea5229e464089f29c4fb2dfebd20687a422367fa7c2dc8dc8e067fa9c818f648582ab5e90f15653c8652053936792367eb7206bf889d415665bfc7fc257a948750ff53a341564f93675156a79f9ec26c9f3ac8e22b5))))))
(br 83
(br 129
(br 148
(k 7 9 0x11a5ea0cad27e2de427527e2dcd391ad43a8755a8752d64634c752d60f0d11b1ff234692341891a7e9b2ae1e0d346ad45bcfd23305af2515a4c5071a65fc8d322150f5e91b4fc77c8c459a65ac1ceb45)
(k 7 13 0x294bd21e2755a2aceb1113a6ba1e43c7fb5d7a88c943a83ac6c87c96464647fc8448e3286a0cad09d4d89b1834355c3c5a9823491b909238ca1ad713b43632918ab8791b247192470d6bd654a2ac9b14790877cecff15e60a629fd1e3213a9b91a0c4d91914a60a634355c3c4fd6e7f93f4c48dc8d36d75e85aa34751164da94a18a51d6327b16a2b54aab236294b555cc4a5861ab4d78dc8e233d))
(br 127
(k 7 11 0x4b91d4d5173343c41ce616a774b899c1c9ad6d1656c1c4e7439fc6c44e9657a121ac8e9ecab0638e91d3a91d5e89755c26662648923431a7e4652927f1d227214b9d4ad13f8ea52918db0c608bd1d44991b29459234a61ecb)
(k 7 11 0x11334c5e8bd1d53d9a8bd2945e94b3d8ec6c4e8992f63621a94a3a4cc9723e4f97e739ac6d56090aae6b3321a948ad11f90929399d66a8ec6d862730d4448d888ab4a791e484fe752431f55cd51d10f5583a91b1d8dca5a707)))
(br 78
(br 148
(k 7 10 0x13f5597e60bcc48d7a2f5821ae89a5c49636c155bfc559252255e5f84953651afe4624a8d092a8d1abf24aab60c0c578bf11d5fa34bd518af6989992a2fcaf1fe061fde669d543a8819d63269d155707)
(br 143
(k 7 10 0x56d1632fb1364995a28ccb34d825f83ab050755c7426ccb2b49faad2e83c446b90f48c4fb0497658f332c43de6c10ff075588dd0cacc649290265b0546bd0a3136976587f559410cb7dab3191197da133d1ff25156659a71d60841ce679c6c7d92179a8d7ea5)
(br 142
(k 6 10 0xbd52b2cb28bf2aeaa1debf92877afd4a3bc5298e55b2e1e48ccb2fe22f31135493fa1bfc2bcbd2ad2e152c72fe462f4bf17e3f9feab6088f3bc7f8feab1463fafc77abd4afb)
(k 7 11 0x1033fc48df71917e564fb1a655a0617efba0d163243c5fbce121e709156578f35fc0e4aa5107b293d2067dd543ee83458ca12182ff24695a1e6bc0c32cab2fe1287bce4abd0a9798fb578799967db1cbf919651f679d152e157458382a51955a0c958a29948d79afd4b11))))
(br 143
(k 7 13 0x10d87bcc4758efb20e2fc4fe1ab77993518f1d7da8c212a53f8b711d3aaa52e1f6b7638425f71d1f68dbcd46c3242475f649d1b7f83fa664fa1ebd26e7f98f1d84b2c948b72961a8493583b4c7f8d386a1201d66b118dbec8dbfc79c35094b8cb46c44636fb426621e72721ad30568eb117d8cb24288a6a92aadfe4345fc45e71b2221d5172ae3b095289381d557358dbfc4653d528750eb278ebed8293)
(k 5 8 0x21af31963be360469d55656c6d82ff24a4956e5595a5a828cab46c958303))))))))
(br 132
(br 142
(br 138
(br 125
(k 7 13 0xa32fc8d982931dec34ec65846d46816181deb524e366915a4a8a324d6a815b98c15a93658aaccc3bc8f46e66935787f6187f11baaccd6e0ef32e6626e06b715a5b93346d96935a9d428ccbb0982bd146479333f89d236932667f4593381aac9d88f2b4cb3a9474dc756193b224aa9d56e083519969d16e659fd56c7)
(k 7 11 0xd332c4d5866985a946b7274a4aaaa708f5b955525567f81c1c4f672272a369824e4e94a2f550bdb0cf59641e0628c6394f99b2e161ae23cd7abcf4698a75183c96a8f285274926e20666206999d56e45c9ba66755293d22e254ad23ceb3749d5636ef))
(br 133
(br 96
(k 5 6 0x34c574eb1911a5e9562fc49b5e07252ce15ea525516fb)
(k 7 11 0x9f0ef63a4c1269ec6e2e7da8c8791b51851ced8ef30755b95a8f89497a50d553aadc518936383ad54895bbcddf3f1968f9f6207255ec8c6587d98ead23eb71decb3a8c70ad89daac6ddea3146cb8b8779f6b70a3778837fb2d7a18465a749f95a31d971918f1f14e56a4b031464598efb5589b32c99a368198ebf0449cc35a056e0fe51a757e1433750d8eef0ef63bede6a5))
(br 83
(k 7 11 0x23e8cb05070389cc7fa1cfc07b23cff5b47e6616d5b41e36c332c2950769856a4c6ba34bd14ad38dbbc1c43a96a52ab5111462a2b2aace3259f823ca34696f25918d315999c65820b79dd5455d0e0f03)
(br 143
(k 6 11 0x30c126b930cb521e99af5122f50f4cc3ab1d4a31dfecb14a1d53360b4c0cb60a4e4e32cab9989ba94c324c6316f3b13aab2f54632c3ac8d8efb)
(br 78
(k 7 12 0xcb3cc9fbbc11b51afc81aac8da6ea1b0eab07024d47033ce7e40d822068d186ef83c942fd822ac32cf617e8d91861a3ccb2fd4af31230f33591ea53057e17ac16bc0e4a0bd65a5c659867b186518619ede73f11b518c30d6bf7988f17a771ec389ad96a5778ab1565eb2c8917b2307b3feaac12229c91150eca19479bbec22fccb9e87faaccb15e77c6cf3aaa95f733)
(k 6 10 0x16a9fbcc8d85f9ae3f96e4dcfde635c2ad1b431373f81c9434caac6c3ab2c28d7e25d7256bceb6ef))))))
(br 154
(br 121
(br 123
(k 6 8 0x1fe6ec316a5e94acb2529bafc448792d4f62d54ac717e30c5aafd0221e3fb0cbf4e846a258f1316a2fc5f996b5408bf12544d3689196975e91332cbf1865fa0d4b0d)
(br 133
(k 6 10 0xfb0a35c97e43cea2fc5faacfe254ad1d48d63cc431d6a3bc8d27d7214663c9451a4a8d5f8bf1729f5ea246591b5f87f2fd5614377a4b3363a9428ca59fe261171b32cbf28ddec1)
(k 7 13 0x4d946b92d451afc7791b899ec9f9de97226c1092a351221ecb44cef4b90f186ef6091b43c43e4a8991346dde570ab87a0cf62fc28eb6c313f3fa1eab838cb06b2f64652afcd71254692e3d88117e8d608cb25c7b3051b4957a46d2552bbc2ad2e11ac73d97afb1865f9962fc7f5584bb0c1fceaab18655a36da2ac4692e47b0cf62e43fdbd255ec1e669d)))
(br 123
(k 7 11 0x408a563ab42fcf61eca531d5a233432fd830b07b89887a9c87c4d824dc4dd0c16ca16094a4a4f71356b0c27e2613ebd47840c5ca70f652cdc94a1b135684fa0c47a9c4fc4d82d318e294c30c31ed4ac756bec7f927af94354eae9988ba263aa958e0ea58c54970ea40b044d9164be1a7f98ea5568bd1633114e0c69d23c4793aa15eb0446506465fe25c8f2267720e1a63a961ecb)
(br 125
(br 138
(k 7 12 0x558ab51b5c3f97e6181c557336bc1c23c63a0d560a79c666ab6bc4423649ad43d91f335798612f33266af20e7f07f99a3d5646d33658408fb4f27f0d13f55c6d460895299c32d6a7563ce443869558933a8ab408a318e55a5d621fc6390e55cb455a4d4aad)
(k 6 11 0x17e8d0837fa943fe0e2b4f6ab2f448dfe63956658c331e8e18f4712e5e9077fccd061571b04b95f3355c1c838ab4ba8dae266c72ac4b98eff56ac49f863956a55687f49cc76583a93f559ee230b))
(br 119
(br 133
(k 6 10 0x2945a93e930f652ab4c124aa198e4dc56d5f1b8b858983392b65211b4e62aaf5ea8c8a89327e361729f878a563813e43a74c78aac4a514a60af546cb)
(br 101
(k 6 10 0x43c69a945698227d0f528145821ae0f3907b60a0f0f5e89f13e6391b69a944387f4fc1d63330ea5e8ad4983fc3c10f3351c1d632905d8d93360827666bd2668dac6722533346d5b15)
(br 105
(k 6 11 0x6b82f626819c92f5687f0fea360850947392b60e27c5a95a938dc5441e52234a58da9c4589724cada7e3622b3941c83ae48793e0c75b455af1b51850a36a50758da5c45c1d5ab1)
(k 7 11 0x162a72f450d5baf8adabe2e5e9af3317a35d6256cad49ca424d5a56c6b4f8408b5144fab16bc5418f1556820d7a9d17ab931c456be2757b1b17a22b392b48ab5d6246d272951c4c5e94b43d3a15a142af9cd2e526390703aca54e20d3ac10c73fc3aca516273293dab666c3))))
(k 7 11 0x4fe86a72fcd70a5569822fc538c192d0cd7022c7346d5667078daac998a79b97e15b3352c52982aba193310fa1a9cbf8d8318ea3595b2535545890d55573308f554ea29d5b1b83b0c42d062b47b46cab25c24b0b4fb05ae304559fc3591655ac60ed30d346d0f9490f14aad246285a69f1a6838591b43c4f92620cc18789f69843a958f0b1a663c563221ea515a9cc561a29c9f34e0ecb)))))
(br 136
(br 138
(br 125
(k 7 11 0xc711eb70a5174fe1fd8eab0fe4788f639334f45acc56e75126318af31d0e24c28e7e7f5589fa8c5b95733152c7418998feab266af2dc54b1c24d6e1c55625c936591e2acc74dad4eb390a9a9f853aada21c5b98e7516e85aae620fe998ab32d6a759e852a1ca9a9e9faae5aad09b28d620ff144479d56f334983a96f334fd56d7)
(k 7 10 0x27c6989b1fe55a9e1634c55a0c55a9c52a6e0665ab46185bce5960b59c9d41d692ad27da71f0ab0ab56906b78189cd4c81d1c16a759c89cbfd5b4b69c1c0ab99d25a629c7527e9882e8ea9b9ba4c859294dac606d7))
(br 146
(k 7 11 0x4dca58669bdd0b10b34dee9f1828389327443bdc36ac48a21c9faac4ea527b08b58c1cba2169eaad4aad216217436584db0cd31626094acb7bc3c24cb1698b10c1a18bf43c2e06d717e9f8bf1fc31d7e4dca3b1cfea58589b04dcfd865b9b432cc75696a7b0619b86163a95ee1ed0718623d0b07f7b98e19667435fa953a0ab6b9373f16e2527f69c1c13e47d666e63a9562f3)
(br 150
(k 6 8 0x1432960e18e5fbcdf69d1a65a9133ed2e0fb9b98ef352ac449cc7898ab2fcaf15a5587f2fc3db1de73f7dc2c31d4a2d4a556a7227cbf31de60a556a1df6f7)
(k 7 12 0x988978f9e44b87b5c847c0d3f5b8ab23eb960a344c42dc6bb4e6687a5cf230c859a634d2eb1508b917253cfc5c9ec899f697304206b9989837546a145089f216ab2dcea1eeb716f3f2069f9ec6194e9709f85879adcc37bb051a951a67d8ad11ed781879b5c3fd56fb9f814ed781cc4f644cf30f7a1bed2eb51ee46de632c65a2ed3196ff8f8752acf30ab9fbfdf6a5))))
(br 148
(br 146
(br 70
(k 7 11 0x8f3dcef15707055ccd863de263fd07698bf31ca724e06103aaadca385a0c3bd1b619a64d9563be170f1a62dcc17785fa8c4dac460c2ca716e2de7e28c5fc2d829381b5c1ed8e42c9b1ed7e53d3f41d5626c4d95641e6eb127e83a768e34c11ed758a8cc70c728d3abf9187bafc51956c75b8c718ea78731fcc726e85a8d7e4cd1b77cc41ecf75f9de4d86d6bcfd26f3)
(br 94
(k 5 8 0x34ca113a4496a0ef659a66750ce45a8d326d42142efac8ef33c3c29d2a4e96a2ac9b34d42d7)
(br 88
(k 7 11 0xa332c8b14e8516e83051a84651969d41865568b723c8da06a36bc541066bbccef518ad4993624c6baac9b081aad5a1fcef79cdc2ad5a22aef519e70b509b432e6e3bd0e10a832b5163bd1e2accb196ef08b9b92343b4d42196ef4ec1c28cca5a942174658b685a146541877b2c9b1470b8788f0ba7f1464f186519944bcef5193649b4de689)
(k 7 10 0xa32b4a11e628699d96aa196518f6ef50a7443cad20ef33faac25491a6dee8588908335d2b0baa8ab21644a8d6ab71de44c57c2c5bc0d0626cef16e2be16779b42d56e779ecc15685b93622ab730617036b83f96e0fea15f9df3107f4d96e77cfde693))))
(br 138
(br 131
(k 6 9 0x157030aba38cb30dfea909cc6d464cca322d8665bbc2b6a6a791b32ec6266c310656c0c81aaccb9badc2045d206759baa24ce9e2dea62dc559fc22d0622d5ab125abd16aaa9d68ed3)
(k 7 10 0x11b13720cd75b897b4d03568752b4276769c92734d5aff65c345687f9c88db5c2ac932dcba2d4eaad81c4c6582dcbb6d584c1a3846d62a32dc51b05ae093b0aaa5d099b2eaa75568d30c76596e2855551c2c5696e284bd083969428151c4e72ef))
(br 134
(k 7 11 0x34cb7296cb3cc69a06658d3838932dc34e0e65ac5e6065adcd358bceca851a68189d65887d6d2379843de643d9669ac416ea7819a6659d60f55050d4e6bc0d135b89309b0f743819a67556855c0cd383843d2ef741d9627e9315b4fd26750da23eb6899962dccb83ac5e6b5)
(br 150
(k 6 9 0x246608b1182b711a952d5e7130cb3cc85448d317acb3cd2e28c4a9470b1869d60bbc21e79bbc146bf30cab46d553a32c69996851466995665ad56307)
(k 7 10 0x2f5970f146092895bb5c2acb746bcc3beaa5e90b17e5bbdc42dae28de69346b04ad049bbeaa50825eaaef097779a6f35897a2dc4fd6e60a0c8991b2dddf0f17e2c449adddef346a146b96e659e61aeb732c559655bbcca23cc216629fadc3bd6e55b051a47c658b732e6230ca760bbeaa75085a9d6e8f86b95b03899e6b5)))))
(br 94
(br 172
(k 7 9 0x20eb11967dc7c3cd96f71e611ef3296723ecf34291f2369514e32deea560cf432d0a53a3e12ecb12f65bcdef0d10f658b169a368187f0a383bbc918d383ac5e6087a6c9f47b4c87b2c6997e65887d6d234dbcdef25)
(br 178
(br 146
(k 7 9 0x1970f35c3dd3f3b09b34def2308b6188b4eda655891ce50f65bfc468a53f8a57784d869c1d574713f235888f28f0d0f652a75eef30295469d778cb7b84f96e8917e55a95e627c91b5c539aec114387b2dff0b)
(k 7 12 0x43d3921e6986bc0d4e3edee23f3985adc8f8ff8790b3fe72cb113559ee51ca54e8bf2ac55adca585bcc3dd0b93828dde8d8fb04a190f7789d8f86195669c1ccb3cd6244ccb3cdee1569cadc3be72cb0a555bcc7d89d77b06172d1e627acb1eef33a8879af2f23f070f787b2c6992d7bbcd0b0d1466b9961ff334c52d196ef34e0e0d74acb5823fca99fe32ca385bbe7315))
(k 7 11 0x1393dc798cb2156232cf37b82d49544adc91b2c44bcc4ab06172d0ab26ca323de615661bfc4de8e7f8a727c8f91ac4778a57988f7fa469d9985f936f31a617e9d79cec538d64d84d96ef334d1f237b8cb3cc44cc4c110632e1e3dd3e6bc8e172509f35e669693348d314b6c213e6bcb582216918cb7fa7c91b5e4a30ccb12c0733ea6d6e34d1e1123ebfd975328e7315)))
(br 88
(br 178
(br 121
(k 6 9 0xab226c714a5592744d733d13e224a548d8e35c6598ea51570718f23b7c94215479686ba0f47908d30f7659a6a51d65e2de4625ea51073f96e4dd1e4b0d)
(k 7 13 0x1030d77d9239287dce50f10d7db5e5ea31ae22c9b3a87540cd37f8759191522ad725e757d85ca1a9b40c4362627e3ed32724d91541bee76b705b8eb0d35e061063aa2d86272ff1397fa2da630c0ff99ade2a8310d51b5df64b515494711a6ff55c1c27d0f98827cef93a3e87d6d4a8aa0e4547543e5e919272869188a9fcc734e769f27a92c3c48e4a8ace5fecb))
(br 146
(k 6 9 0xcb196435a663bcc26e63c2d0e27cad9d8cb18665994d379a942748f4d8af23e0626c4f91eb713ed379c8c659569d90f16e77ccc55b4de707)
(k 7 10 0x32c979971f1ae0c743a955a16f3327f0b79bec26737aa93752c1c8d9e63eccb46cf31f68d95679cfc7d9e6975a823d5aef3ec8bc6c22f3746ddef352cf446d07a38d3798f325a8fc1c28e8e79d550a2373f48c1c52e26e7e91bcd6a32c9f1f63dd96831f6ad0d3ad84d9b66e838d3418f765bcd4b0d)))
(br 121
(k 6 8 0x3db0c35b067aef049cca8f6194316f46cd6ef5fc944de5a4b5f63bcb71a6cb2068dafc779335fb1e4b0b0b565a724dcadb2c83968c32dc6196e5ab2c868b59b83dcde66bf0859ed7e65b1e4af7)
(k 7 11 0x1252066193b45c8ba7d0f65bbc2ae0646c92c0e7aa711b6993b45d962b5f71f26e93a3e3be36304cb43856bbe2e3ed560c765bbc2acc72be72fb968832b5031de872ae4b0b15a31cad43d961a665a1d3b197179e93b1a6ad049c5d5a4ee1ecb868818c1699968719627cad69cee4af7))))))))
(br 123
(br 136
(br 121
(k 7 12 0x3f96e47da69b1864957e7b09b2a47f61913639135b88f658a298e3c8fe990993fa84a95fcc427e26058d16735b8fa5c928bf96824cb427e7f0fe5fb145fa764a2741fe261ed7ec596da5322dc32d14c72268f9fe724d53116a2fcfe1eccb63cb552a509fad81ac834fc4d8e25d8645c296731f6582e53e9b2a49f94a0ea7b4cc2d7eeb)
(br 79
(k 6 8 0xfe7b152a516a439314cc2c9ba3e858a94e626d309b23c83a188310699898b522641ab47b23da60ea3191e3ddc4286834e9313aa657eeb)
(br 86
(k 7 13 0x24cc740cfb07f7db0c1fd3653b4c23cb65a84c8eacb3f98e1f64d94e65cbc8994e1d5967f1a68f36913226c713689a36c3226d332cbf31089addf62a6499d499658751b51369a5c4d916619a624c69c5cd25a46d206619a665d14c78c84598e61b1532a5226418ff12e439271f6588f9d44d92717698a723e8714392a6586eb)
(br 65
(k 7 12 0x75284ab98e32cb736ac4a90c32dcbfa28fb42cfe63a653f22607f4cb0c96addf69714518a4eda63254865da47da17193a8c32ae3fadc85afd32a51961274b53254a957eeb1866999616ea516ec514a7f12f52d14c77d9353145b95e2dcfea5858b930ca199647ac5d739)
(k 7 10 0x2fc5b90b5fa4c9b9318593116a57cdcb98192989a6c4d97eeb18e24d5d5a927758b72d45ac9ed2265192e68acb16e0caa563844d8e9b8589312689adc52b1df62c49716e24d8ea565858a5c62a95a61969326449ae422c8f21d9610ecb69ac5d739)))))
(br 148
(br 117
(k 7 11 0x419865f94e9904eae44e586a910ab53a83fa84a71222e4b53a8959ec6387a6d7a4ac3fe568314e47c3c3288b3a935428652144d9d4ff395894750d39245651d4a589b2a6aea385faa6a693c542e4ff254cb2c4c85f9d552214995c8cb5a869a1426c8f65ad562f3)
(br 138
(k 7 12 0x2164be0644d869920624cc7898b16989b14fa5a9d1361ab469a0616cd395a2615754e26a7ce616b70e6458fe4e8ad3e93b4ad534190f2742c9f4915e895d2cb4d4c589522dcb117eb1a8ea9bad5ca394795d8426d6220d5339045d2d53b4a325aab4ea4ac1693fc4eae4ad7fa88d52728e42d2b0b72f5bd4d32cb)
(k 7 12 0xd325689bcc5e8ad2dcea44cf35ab2c6190f92858b4c49696c3568878d39596c92c2d6e2c42a53224d62c730ca7a1eb70752157254942214a8a97254cafde6544204b150a3375163351e656a1f25087946ca2a4b19a9d42dd5a43d6224ceab565cc461858b4c81a86c35684296b2b4e56e136b1106c730c4d892a6d32bf04ca15064dadde73f)))
(br 94
(br 156
(k 7 10 0x8a9415bc4ceb12e22d5f52bcc5388d9d6a726c914c822c971327f52a6de6c309723cada4a5c875c7ebe9b7996ed321eb49415a4651d68a1d66a30cd33cc3bc3c9105b4e9e61ad229952875244878b748a662a1a63fa5c2e48fd7cea51d353fa6c3a89a9d6be43cff4ca9dd6cb)
(k 7 11 0x2dccb0cb4bbcc34cb732d2e572bc29d6e16e976595e7904fcd44fc94b779861c6c6197ef3136b72b84dc6c87add5e891a634d2e1254dbcc215254db2dd6b9186454a56596e2dd133ad3e26cc310b52b2c65add22136eb30ccb2dde69925e27c910918aa6c87922c38d8971332b0994790a4bc3c1454ea95154ca459719))
(br 88
(br 156
(br 154
(k 6 8 0x3ac8f03ac54eb6185f20c4bc4ca73ada6ad0fa26c8f3a8a2a1e83528751264d94f5f28695a0dd6cb)
(br 172
(k 6 9 0x1723ed12c7186659a70f1e7451e63ccd332d0b98c94106c77d98625da6186639dde6c50c332cd342869986ad3cd8aeb15a3ec69ced6e1166d25e83106a965863865659dde6a5)
(k 7 11 0xd34f8d332d0679c9469986798f33ed6ec521e34cf3a2a5c5b83698a9b79cfc619a64191e2264b3ed6e1d424a0d96a5186699f6478d342c25a17133ed6e06f4c9d47da0d9715053906c34c91e79847cde7509b9bceb150ea41a9596eb)))
(br 140
(k 6 9 0x42c61ab4eb1f72f2064983aadcad22a994d90f619d71b0ea9a92b20d0f2b54a21c41a1f418a8516574121e56cd5d6cb)
(br 160
(k 7 11 0x7527c8f12b3ecc3978379d636991133ec92c2d0642cd34f898a7f3b1d462a4aa2a665625641b4c5ca6e1eb712f4c9729591528a529d72b4188307f4d91e41aa4b91d68aa661ecb11e3ad9625c5b91e4d8eb659e46196e8916a62aa49626d1f11345936c327ec70f254b2cee097698975ba144489b36c9572f3)
(k 6 9 0x95a1ecb10f54cbc548795cbcc54cd44792530d3220c97a36c325ed35687dcec4d9064cc2d6e25a4be56830fe3cab43cc3d960b731e568304b6296e8f18a92a6c1e50a52b2de759))))
(br 82
(br 160
(k 7 12 0xd327217e61d7c85abd12186758c90345c7547c6c3ed5e24c46d269120d7e4bc538ee4b97e29d231b61a646989f25e92844bee728328838c6441aa446d86698c320df685ce4ea2169b12287b0c4e5f6834cadc4e8872721ccd330c938b90f5f0935f96e1ac54a327761a65221c4af8da490da912c238aa4232935f94743d869916e5c46d61ce4ea43c2a656b70a995afd06cb)
(br 172
(k 7 10 0x23c85adc4958a216b741bcc42c835b9e665aa43f9f620e066190f4bd962a2a121e63cb46196e4ad0b5f9976979a645785a656fb5b8ad044a0e76b7698991f63ee37176191f1328bcf445d869d6583b996c70c51fc9d4d89d65b0cb483fc2e7ab779ce46196e4ac8ba1f43658998d841b2c8b932c334e5f19)
(k 6 9 0x1fd7ef32a445c87569e66589722cc72888f22a62ab441b2cf350ce4499863ac831168bb0cd356830cea572ae43a0c9cd7d9719)))
(br 76
(br 98
(k 6 7 0x26c8313641b0c8d854cc420d52eb79afc3acff61a9c31e2625e837d9391f69143d8646c63a25e6b7)
(br 138
(k 6 10 0x20c4bd0624c54bfd4ec31476589127e36bf1133ee7297a1e4fabc42ccb44cfb9c89b2264ed1fa9b2cfb4891342c9cbed064f8c315789b2e1eb7)
(k 7 11 0x2e448cbcf326217c6b21e834badc7985cb2c5b8eb5cbce560b979bae3e5a65e750b94d96e30c2fd3665824c6f4db2dd6b92bc32e623eccb4badceb4504dda4eb8788327c3fbcd7e30d5e5449d0c77989f3cd368909f3cea231d1218d0b4ebad724c47990685a256f25)))
(k 5 6 0x3cd391a625d96b50eb9c9961d73961ab444cfb30e72af)))))))
(br 121
(br 98
(br 117
(br 95
(k 5 7 0x4e9520baa927652ab29455891a174125a2ae7f29b488fd049fca4ee99)
(br 85
(k 7 12 0x474b12a4b4827cfd0f3ba646ba3e4788f47c5a4ba1fc775690f47d1e8111e23e3eb13c88f9c55235c7f23c89a1f691379fa1e8f9dd33410418ef3727aa3ab6d741e7e0ef4756e1e1fc9ea3c778fce41dd0207f4daa49d0eea12e84e9165f1fc96a1e1fc8b2767e774c84e6c6adcdd4352d1f29)
(k 6 9 0x12b47ca52c44fc3bd04ad4c94a23c9c9067f58b5c899134982a271afcac1bd525295b4a56214a58d451b49cdd1ec726e958a92c50e11f0ff37a0a52b123a9aa951ec3)))
(br 135
(k 6 8 0x899fd4711d558d34dd6c47d4a47c2955669d6e3b391a6619562a42fa64894dd04618d34d93141d5729)
(br 129
(k 7 9 0x9915731cf254847b1eb2b11525453242e4b1d07b23d4222d4a0bf20d8f2d10b98a4a51e5b694c84c58e8f2fd53110d331e5e5f89badcc72fe462dcab838c32fcb71562ad7e5bd5c6b97e26d8642c85a6d6e1526d55da4558754dad67f29)
(k 7 11 0x2aca90c3569572915a5a9531124683912b11694d67223c7f88a9447c8fa7d5613647cdc8894b1f5b8ab2ae9f6b93f26f31153115f93f30c4dd1eb714a9fb5d160ab136939f9dc0b75b47d36244896ba7c8ea224454a8f6985894a6b17e89a4c58a2252d1d0b13e14a7b47d6d8f1b))))
(br 133
(br 117
(k 7 12 0x1fc3fc1c5e9620df5b35c7c9f23e25b414e5571734b24a419733b4fb5ca1935ab84f8fe9b13541848932949d4be3fc1e7e13c438ef3f1627f8faac15a6b4fb1c9f93f8ea2217424b114a4ba9d0549731127f292e9d5562244f9365193ab95e88321525153115284493b414a44ec449da862766ea389d88c94aa94744555a09d4a1a769f92d88a9532bf)
(k 7 13 0xa541c55d069f0a5226b6b1c7c8f8b7838a32f44454ab741cfc5fa628385fa958e47da62944acfb63a64839464d95616f076984cbed8e7116e2fd462dd0769a0c3aaaa5aae67f211564f89326c69a24266b2a58f898a7dae4fd7f1b1ae4c69e4449907f4c9132513242889929474f2629283f913594466ea55f8253371072b3f8beab1062565f4dadc5a891559064dc833f9292e48351afe7f03))
(br 88
(br 148
(k 7 11 0x18655996eb22665a0e1066bcfd078185d1d5d75121e43caabacea48ceb4fd6a9b08323dd61d6cb3a81f50e3fb5c8f32d6aa90b59f88f1164dcfe0626ccb4fe1eb720e90a1e4ddd616f2143c2ebacea1dc8312d4593f75c1ccb4289fa0e7f29f0f928a3284cb26d6ad3)
(br 143
(k 7 13 0x2e44da8c2accb548adaaccbac83b93644cb5234fe830f14a2e52e2243aa5ca554826cda51cfca525d6f1b0cb283513f81e56b5925711172197453c8891e56b414d93911e51d04a0a8a46c799cc4552eb27616a51a1f5b172970d63fa945cbad0727721ac89b13626cda4b50fada24ada5d2309325c65a7d0a5abae8215b4bd149fc842e67e2a4b9a28afa835b9cbae22d3)
(br 163
(k 7 13 0x4e61e8f25c47b1c87a067593f4ad0720e30e570320e6592189a56eba89fc14b0f3b852c6d0f4788f43d2e14b0324295bacfe9b11e2e96a23c499c447b2c8352921b28559f6759468332c91a3c4fd0f558759fd363ad967511e65ad68220c2d6422965a7f2368f88aa41067f9586bcfe3620f2d22c8d8b99592b22e0f3f909314851b097a08f29b1313cb2e1eb7)
(k 7 9 0xeb222752d4a5246888d732d6a15f88ce54a9b10f1d6624467e528a5759fc45a7e4fe064b44d996798796f43c4deb33f8dadc95a6e6b90f658491c46ba15120eb9b99641d649f83fbad17afc46722233f4bd0f1d572d3))))
(br 143
(br 117
(k 7 10 0x1325aa8c1c57a9b0a551913494b94dafc26d7ad315252b0c8393226450d33595e8811564489726d72bd1462ae861dd5299a0855a64a0a8a9aaa44cae6220ba4caae529d1a69681e552cb28223e2223e52d35a83aaa44fd564fdaf352724fe524fc9fd6c9ca8b5f88b4d7293)
(k 7 10 0x2ac4dae44da8c2ac1729f2f52e52b2d3b0f0b72752e2a45fa4d4a132a50a32dd334117e28d873544c6c618b941d235e94a2d4a94a45c996971529ca952616a810b728e0ea5097259213592556cb94daf512d3))
(k 7 10 0x87ab4b909b819d6bf16588a6a26cd30cb879d73540875aa5353ab0c928ea9a854a6a89c3d2e21ed31fe0e1fd0f09f974993fafdd6ab12b9f869cbc0eab7958b726d6b3f9092f2fc5f96e2dd0a2ac9b34cb7928b6a6d6b3f8189ba3c31e566bcfdd693)))))
(br 129
(br 148
(br 131
(k 7 10 0xd6a3b0c5893a4b5513f8d73b0fe2de8e1513fabcbf2de768b0548fe62a657e51d86eb16ea386b51c2c9fd3a15a8b23c75a1e3fa658a2bd0f0fe991513fab451e5aa8a3d62ab0d64fc9fd1c9fd449fb4e5616ab11625bced1621f592fc9fd0d564fc58d45192a423d56589474cb15d6a7)
(br 146
(k 7 12 0x97a6e8b34c544d39ba5ead2761328b34e6ed743c2bd0626d0b29d5a15e87d665628dae2dc5ba0c5bcacd75fc8c5f92613a45aa2b12569ba5e935685124cbf4c89b42d4614751106891069913742d16915bc544dcff4c9462fcff1ff37458bf17e479af3726ea1bfd0f4ebac9da1e28cb72a3438e85f9fc20d3226c5f56a4ca18f64c94356a9cb7958991267b136a313248addaf3f)
(br 136
(k 7 12 0x2d2c52d43a84cda58a5aa2c3d91e97b4c15e5b9b47f2d3659596515a2a49953da4ea1ec1fcf626c5596e8335c50a9cdb696285696e1729b256a1a9cf675136d75acfc4fe566b96a2fc2bd36b715e7b29696a3d8b230bf2868c8eaa72d6562d5aeeb)
(k 7 12 0x1364190d2d2bc24e1629c36a0e573f0832e51e7f86f3fd8e5b95e08751274ff2bd4e16ab907f5b8af62a0cb495115769368755aa9e7ead0baadc5bad4c545895a4c29e565aadda614e9b23abf05aa6d722dd06264b753cae7e28e9b147898a958656b712b5f857ac6754d90626d2b51e2626ca353a6418a698ed2b1a634caf22d6e832aa9b9b8af34cb717c9b8987516f651a75553ab62b2f))))
(br 133
(br 136
(k 7 10 0xf6a50b998a4c1fea7294a945936b714a3d95a1edae8714a1ec458f6a59589b4c4a509d5387f2bd367b3a8c50f651cc4eb0b728e322dca354a950616ab2ae55aab08b17e579699fa6e561565a4f275a9c95afcea26ca7568c5294505feb72869f93f29656bf418af4c45f95ea53adae99)
(k 7 10 0x57c842bd4a133599fcac989319fc748c82d662b926275a9e3aad0af9b8af5388aa651d5f85287b5e932af6bc6c4acd7ac95958a3a2832b35c5b8eb47546b95e822b415fa0c26ca7a0ab475a631d2b229e225ff69a0cac91a6275b5d3325))
(br 138
(k 7 10 0x26662a908f69898a256e0fe53add324dca741e32bd13b568d32dd062b4994d84dc3e2617ab72a45b8b1ded36995384cc4c29d329116226d26898af2a49944d4ead14e51b5e3614f0f35c26ca75689b87a664b41)
(br 98
(k 7 10 0x35c714945f94e49490cbd0628f19489196ba648383ca666226451d6e8309b9d932d7acac45488f2deb228e498eb41d4ead8c87598e50d4445c845b9313ad4e83c65331d0559ed528c84916c7f4853214e750eaa90fe2da66621527520ca72664629ca50839fa0eab083a28a12944dcdaab1d6d319057a4cea1067b23d56a91162dca72485593c8b9088b2846b9072d3f898aac8363a668f11)
(br 88
(k 7 10 0x10f35c879ae6d12b35e227521e6bad429e5e4652b16ad788cfc3a96b231413a96a2bed788bac35d6e568d788a942dcf2529d61164d97a1d53341978d74ad23075a0a9636116b748420e8b19838759164d9d46b8eb3aa641d4b5838a775aae2347)
(k 7 10 0x24d195688948d3f5b9d415e9b46e469913f48e3648c1e45942933315baf48c89fcc521465324655a34e5e5649915a6bc6636a516a215322d5190a95a8a3ad7458ccfc26d6f23232eb3a826e8a75c654b11))))))
(br 125
(br 138
(br 156
(k 7 12 0x236b72b430dd663a0c44d8e8d9d41d5967311663a7e24ca945d5e44d0b9684795e9344e36a5096916c72bca647861906c75b88cbad9615e8351857d8d138dac41fc3fb15566188f2b4a35783fa8c4b9464fcfec332cc711b4795a22546af5287591320d8ead1ae3aa0e24ce241a3c898c74fcaf41a8c7fb2d6335)
(k 6 9 0x12351c9ac9c4657a3ad3f1d7199ac1c126a928e15e47ab6b6afc666a3acc72a4369d663a642254a8c932910995791ead0b151b5e831b))
(br 133
(k 6 9 0x4ac8348e2250d4b83abc9da46c70296b2ab28e0e1655c9d41eca355a0e233f1064994a5b89aa3a8929546122a31fd9727)
(br 98
(k 7 11 0x9ca948ec1d1109325c619ae7f9f98e9907f619164752f0b14b8c712f4eeb6af52ce55a08b52d6422e329cc756f2727e2dcab2c499a88579c513358c72dc4bb0c3991631d32bf0c39faae8e12256cfd262acb735cc71265f156358ad47526afadc6c30cc707b559867f9c8c3126ab2fe361393faac4d50e4bb0e0eeb)
(k 7 10 0x2dd1132c1fd5a2bc9ca2d6e2f5461472313945a95972709a94aa356889863ada8daf1b2721fcff5687fab55627f1146dae23c56a735f3fd96eb16a4e4c32dccb3f841ce4cb6391926b39518d716e8b25cb520e9f855a3d3f6ba8c47a469fb1e3620e6597c6b9bcff2864b6224e51151a0e49d2d659fdd747))))
(br 127
(br 117
(br 101
(k 7 11 0x272889d4a52f4918996184cc444451e438632466b4fc653a4d51d0eb112229949c7c9c91923e91aa5324e57b150499e48b9c8b911624cf3393f89d9323ad05110f21c47545ce5520831ad3e9d28a27e2a57d639a9e43a89f4e4ad8aa2e3212747e729f69ac416a3aaa526085418ea8b5883bd4491a2d4e0a15e98cd31863195269d6c3aa1e8ac645897a49911619fd3b29)
(br 131
(k 6 9 0x1cc4855185a0c4a4fe27f1915153963390999fca686ab119a28a92c425d512aa9e720996289918a8594a9e7ec3058a97394b93952d569b84761694aae7ed3)
(k 7 10 0xc30c542c93c7d566189ec3c13a48aae6b3f53c6431cd38586194b3d5388fcd62a286ab30cd358ce45c9159c8ab948b94e55a2171d0c72fe161e55104ed6d5b6962d042fe1627ea727e1dd3aab62ca5332504767f435390b5f929252c32fc1199fca586a795827686ab24c132ad4eb0c56d4b47b4e3f11)))
(br 105
(k 7 11 0x24c8aa321172f948a508344e6a94c5672ad052ce6162a4bd8a842ceaa909ccdcd7a5a4e521d4419af3b12e296d749ca562b70a585a3e44d1f35e431123e948ab2dc94ce6164e49aa530b8ac1c4e92658827e173952923126a590a1e20c47c3c5ea7c4e66aa089394ab62acb)
(br 101
(k 7 11 0xb1c2c20d63231324982b53313458b10e256a46499069915a418eb294ec542329320d3a45815b2958a2e46186638992b517298ac9c918a951d394656217a27d62798a9291394667aa526a8c847a949954c553b0f)
(k 7 11 0x992bd3f18e5f96f270af5696f15041abcc752a0e16e2dd06a5939078a84454a9912eb70c7568c75bc5427294a755a5bc3e26ab22618b2f0974fd8b1112929e7eb70c557c1e5626445ab5250b763c4e2a272928c588cae4e0f60ff2555c4c29e5e9c84e552a794cae1ec3))))
(br 148
(br 97
(k 6 9 0x55a744b93943d1eb129c58c649590fa9a6e27442ac41d50aa79fb4c8aa6a1bceaa90ea4c8995489723d6223d560ea8f0ea852654ec5)
(k 7 11 0x18ca926a8a9fd62a31370de448fe53cfd460b59f93f6b8adcfe1ea358b4c13b54d467f1374eb4d7a276a3aa6a89fc215a6a758b2c22d4e20d3a4b53f51863152830fe92a2aa34cafca18bf21eb121e2c5067f51851cec9ca1f5350d1e55485c951528e3987527e77a1b1532ab))
(br 136
(k 6 9 0x4b41574328c8cb0d4e28cc348430d4f454e93f5142969758ce5a71f14e4f92d50d1f0993a93e2c50656cfd564b54b4fd7f0b)
(br 142
(k 6 9 0x2a22d4eb39048b0cea52c642a586890ab30c99296329d08334d565184e9124ca8d7f0b1194e497698771164b91ed3558a52a43ba6423ca714e7750ce4a888fadc6586c5)
(br 154
(k 7 11 0x3155629d7a588b1699e4294a35f9868928e85aa41e562b90ea30d1214669a94c31965194ebd8a89f11f3a8feab858ab2958a34d532e48aa168da3ea3196519a74b10b51c5d63391538aa161a6ad6284fc2d1f2aea9c548fa168bce56319)
(k 7 14 0x464d318669c5d151566998634c47b0e2ec5156106a35fc2c858a502a5966529d46619a71f3149ca8a34d0a34d4a0ad53b4cc362c5c315564fc2eb2b123e8a91f69869947651ae264a3a3cc469ce616bd)))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [102, 104] [] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
