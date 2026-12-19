import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H3.R1.H3`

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

def rootR111 : Nat := 0x2000000000000000000000000048000100000000000000000000000
def rootB111 : Nat := 0x4507100000000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([92, 114] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 ≤ x.val ∧ x.val < 111) ∨ x.val ∈ ([104, 116, 122, 118] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 124
(br 128
(br 150
(br 91
(br 76
(k 6 10 0x11f56861a54f7959f66b8a3256d33b9fc2ccfb2e8fb6b8e76191b1f5a66b01dda67f2e8fb1f6d70b324b4d0ab1)
(br 66
(k 6 8 0x1566b21c598fb25dc65d0a3266b17d90b71b1c85887385f655b5c8590b4b851c7c99a1df62ccfb10b359f68155b34998979e871c2d4625ca36690b2cc99bed2b38d62d3)
(k 7 11 0xbf3ed463ed034d9744f8cd4dab4a50d33ec85cf46690f2b18ead3f85192f3798efb46c46cfb4bc7c34d0e55c2cd612e51897609bc5190ec7719f4599c6668e36b98643da638c8b1632b07f5987f71c6ebe40d2b11fa6bec38d2e1fda71b318d32169585d30a0c34ce3548d33fccc69abd0e13f85d34e33dd5695)))
(br 82
(br 96
(k 5 7 0xfec32ec5dcbc25ce761a545599639d7625f0b46dc6871f67190338d0e73956bf)
(k 7 11 0x30d0b3fc658b330e1e8dd4c30d2e5f8aab85cf1f21e85a0c719f68595612f2f39c55bdc4ece17390755a8c41d36708518e73b386168765850df6ff25238d0e70c2c47d967db9d8e850b38d9217d8a38590317655c2dae1ce9b14643b844b90e51c2d9620c972546b8ee4da8c8fa4e4dbdd869917e2ecbf3dca355870a245f9cebb658ff1c69739c43afd8ead))
(br 127
(k 7 11 0x5d89559a7c2cce390aac519362c56648414e16a310e51a6417c53858feb17db1c5895671855c3df61c69f2ae16d7051bed621338daa4959fc959655360e6bc2d56cd1677d90b6b93b42d4b4f5214c88721e951ae8393f71a8c929332129e42b35564ec46cda9909b254a19289735ce32cd0a29f214cd4d62d32661cf2b879212c4f78d89731c5a9dc4bb8c4bcac4b9564cb5e16c3)
(br 154
(k 7 12 0x1af0b41c35d3e38d0732c87a0ed755865c3d1f61a8c7d9033ed3243c6bc2d3f2f10f3ec26d3243a766bc2d3e43c6bc2c71a1640c1c65ab5562866bc2d87210a911ead618ad55afc24824a64da12785b1cd3428c3568698ba9910b2adae851f661ab642b1)
(br 163
(br 97
(k 7 11 0x73a5423ca24091b5f9cead06932cc6479ce609d4858da4ad7e46d0b69d346588f2fcd339cea42cbf34e9a1365b32c8ca1697236bf34d0e1970f2c663c6ebe21e85a8c638fe43ebe9991b43d1f36a6c8fa168da5dc25d196478fa26cb31eecb5a88da069b35da647d2b32c9b06b9591f6591f4d975ce99)
(k 7 11 0x28df68189728e16cb1ae4f51ed31966994610b40d2e7db2c6b91ed34384d8e15993b21ee151b2c26e1e26e0ed373a641f6e1439ce35c519c6c78588da646b887a6dcf5369ac412a2e8eab3608e311951bedae146fb0d785b8d8e146609b4839f47d9cead15a334ca28cdb4d0fe739744388728df6739d5969f))
(br 64
(br 181
(k 7 9 0x2858e49da64bdc30b09b698fb1464db2c51a42d34cb9c24f0b6390b25f1919a4ed470f65a7c839ee43d2739c4d91e58c1da641c4d8fead1ee83a4e8566aac1965fc3d0b47e9a47c85a3f4b23ef71ce658ef214c91926ca90c655cc485a1e5f9eee11625fc9d5ac3)
(k 7 10 0x10fa690fa9aac23ccb87a0640d538fb0d2f18623d0e949275591f286a370c2c7084da4e872ace19294b11965bdd2f09ba1a57214c84d9c2cb143879418fb0d5ae710b5193e0fead1033fa168555871cbc7db9c4c9c30b6390b20eab39da643d1f0bf40d1f4121e8f91f5d90347d4c4ca830b23ea0b9d878f))
(br 181
(br 46
(k 7 10 0xd731c2767f2a69b23ee16592169b9c1aed3859ceb117e738751a74d16641d7d2a216a30c639dc2ad478739eee14d83f91f42ceeb511b42ceed32421c23fc7e82e74cb0c35e82328599c75f4ec3fa656a1973b7391949c93c2d069f)
(k 7 10 0x1ac59cec87a3ee16592b41da6e71ce1f671b1cd70d74c946d385ac424e9915ae197887b2c59b06761d499384d749e169f24e35e1e17f278d8cb34d1b38c71cee0e4cce37baac589467b97e3691b43d0b3dd2a0a273a558243c55acb2711b5f9627bb855ac3))
(k 6 9 0x43e9a56847c3ea6ab1334accb87a3ec31f658cbc232cb34d324a5c2e712924e99a9687618874a56235ca5c1ca9c9d560c7a5a1ca32c5c30b))))))))
(br 102
(br 85
(k 7 9 0x3ed0b34cb595b41464a6a7a45d1baa894c2d1ba0a328513b8c86bc5d076992946616af22e8d87d0d6858c87f2150215a3e90aa715a429fd6f0313621e8da15a62163252d430758ba0e7bcec838429ac429d62f333791b45c7ba1687a2f291073fc8502cb)
(k 7 10 0x10b2cc28d0f19206bf051a1e3e81bec7f89b8b857bfcf629c4d94f3b28f0327685a56af43b4c85826d0b8f95f217d853c0c44902aaabc45d1baaa15a6b119642ccb40e329f21612b94c2d1722f1969885a56d324e34e5699bed5e43d1b0838cc2c5189094f9998e9afb8f8959372914594c64455193193128f1943bec4bd2b4dd1620c8720536bf1179891b9b95f28b2995b4e06b7))
(br 86
(br 101
(k 7 10 0x12f1337da1c2fe82a50a3879254c497d3c43d4699cedf69f1ee8fa1e2829891f9aa1d6a22e8da1f3107f48c7d7ec311b42c9abed0e87931838891ae2e7baac8c898851b867b172831f0775193e43c666628e1ee7)
(k 7 12 0xd24d6061039ac65ceab0bf5d94610ebf232ab3489b08129616a328252d6a2044ee6a878c893c2df6bb8f8bf0a38cc2ce35788597e8727c2fe6aab16a21df621d7e55cec9e86b9ab8606d50bb3ed0b2de3e106519278cbedcec71358c8a0cad7e5048b8bf8dd75355a92b4dc92a622568fa1e6ab511fa0a6a2a5352de62bf8184f62e8ca3c176829ac7c29f1935937031258ba3e2c4548ff3d87cadcec3))
(br 78
(br 97
(k 7 9 0x236bf16a46d7e4d1192e94b23cb310e9b5a895974478ba9b25292a32d7699351248fa568d97447e6a5bc957f031351333d95850cbb3d8b899cd63e40c8f87b47ccc5fa6b2b8c899c0c9ac7c4ac9b2ec5e4ae7)
(br 105
(k 7 9 0x2175722e4a52b85abc9a89b42cbb0320e95b9c8190e45d19519190d73d73a641de763fc6bc2d175797d8187b1819aa1c53e4aff508b326d1720f2573ac48ba1e35e1627f2516242d35421c64cdaf0b3ed5e4ac950cab10e6bf262a2a4a4ae7a5d819ceb7)
(k 6 8 0x10b588a35ba8443a2e858fb5bc7c1625fc9c99a4f197db9c2fd197189da1c175069f2de0609743c0d0f8588596eaf1c6465473b09ac653e455255bc0df6d7)))
(br 158
(br 115
(k 7 11 0xbf1ac87a06b310a4a9322e94abb22e4784dc645f937178183054b171821367f2ec3e56c3121838385326f1864f93b385325d24214641ccd5270a962e1fc4d93b3a8fea387b2c0de9523c11f353fd56a110e4a917519f64a0d6452dc2ce1eb1428cb43c95c1cb7242ff4c9210b395c3c4c53665c5c6188bdad328310f95adcbad3)
(br 105
(br 91
(k 5 7 0x43ca79af0b0ee428719af0b3eabc87a2e43e561ae4d85a844a90a21cfa4acbb03)
(k 7 12 0x26c9a6ac3c928ba26caf285aa174579966f4c85790738cd7429bc8197563170de0bb5924f4743828dc67b20657942876a9035545792ed7285630b2623593b32c35c0cfa06b49e1687a144fd2785a1e21e066d10f40d07439f66a35c6ba0eaf06b8ba1ecb37aac6a93226cbac31622ac59ac4779d90738c9b9acd52aab10dae1578b1162709ec9891735aac21471936d526a1d42ff))
(br 95
(k 6 9 0xc310743c36c5d566191752b2c8c9865b8a5284cb8bb8c136d52950e1b5352955614ad522e5d618a135c4d9756f03)
(br 135
(k 6 8 0xa36a9af0b30c2cc3faacb76a92b26cb36191742cc32ddaf03156618995284bc2c9f0fe41b0cbacb)
(k 7 13 0xd506abfe2a8bb8c4953e5b8b78bc0c38ee65784d62a93b8e7614a5bc5e0629a1fdaa35ccb42c5c21717659b682ab22e618b72bc3ddae2af176aa84559076acedc6099a7c90a9699aacda13e832ec5d960d6ab15e50ce328d2e4ed56242e328d42d530c2853b90b5c1329f90b2e1632c870a343b546a8e14ec879a885a77354b9352165d41a7cc30da3e90a20e8728e6aab13642ade0719)))))
(br 62
(br 174
(k 6 10 0x11b1f7251f68dc648d9033ee3230e3f4b0ff4edf687869b5c998d335912cb16e4cda6e38ba3e22ed335c8fb0e32a31866588da7cc324a8daae6e23ec332dce1c6b72acd726e8f93373b0e32f7)
(br 81
(k 6 9 0x25e9dc8451d3f4ee333523235cd31ae65cbc8ccee423ed0f1c67da169dc666a990fb8f853cd471cbe32d5216839034ee3242c9fc5da61c32f51c539af3b7d883b2cfb40dcf25)
(k 7 11 0x1191194f96e32dc24cbece71ae39d96609a645d6e61845d9634d5e73c945b9cec155871b5ccb30c65bece70b745e7e9ab4d332106598725738d730e32f708fa0df66592513555b5492a6ac132e0645521354c728a2bcc19dc65c616a73cac85a1f35618aba7f352af2526a92d2c9293f4ed354cc85a687)))
(br 54
(k 7 12 0x282136e342d5e508a33dd96ab0ab28e1626d8665c3c6a8cb558cb6190f9a91b30dc2bf15648676484ab65865c3c28dab1f9a93b47d361971b47dc212f65c9529196276ab27daf2185bec4ae168b8485362c57f173ed0f10e55a9e7641c90bfc26642486570b044aac996bc5d5e14690aad960d643d079a921409217faad42d3)
(k 5 9 0x1294ae164ae2e87b4c35df65f88bac5a73b16e8592b618c35f9f71f054afd863ed3ecb))))))))
(br 113
(br 140
(br 94
(br 72
(br 55
(k 7 12 0x50492d14ae8fb92d1c97a37550a342899a575122f453886b4cdac4ea7a48d6b157434ed47908af1ae9f979437b98c1f69f2bcba22e9f22eab359ee28efb4ed461f68da76711f7255fcfc17efb57865c5d463dc7bc9557290f7949293589f20e7baad125449dd653afd)
(k 7 11 0x8b0ae831dc20cda38a1c246bf4393e559ac21c4396ea36986b648a3418a321c8b887919926b55a145b843a8d920bab730d0627a871ecaeaaa5d16efd5fc7c5597e2d6a32ad92f308713b7d9ad3e2746b5185ba8d065097ec7))
(br 80
(k 6 8 0x276a30b731cd606f630de5b9cd468304f8de713549a48d477ea2c2768e18e71152d526865aa9fa87)
(br 120
(k 5 9 0x152870a327e8e9196154a2c20ce29d16b277555193a851464ee2a4e8d330e7a99)
(k 7 12 0x24a495069d1461ada628d06991522fc5d3f53a1fa9d51cc4459922dc9f419314389f28e87153414c42d9fa638c73f50e1069d15e991fa9f35d465e7b8830de21e8e3ed0b5bb4ca8b254631c8b12345aa4a31061bc7eb0d169d5f9c431d1220cab428af22c1ae4145a253e45c97cc5474ec9eaca3a8c99da154635ca2a0c21d5e51b4d3321))))
(br 126
(k 7 14 0xa112b10747c814b9a73b438509ec999184bcec25e8f1f246a3a844f5424ee42990bfa3a1c4484bceea28179b54658c79d9ee32c4dc976acee06355e64ecc732e469f0fa428d7408de798810de40c1e760a14a97ed532e46ab021557337ba4650c9ea872948c5f91d4bd1e3ec30d781ab623aa3c7d363dd235585f9ef5148d2f05fa7499284e7470bf48ca656b7)
(br 142
(k 7 11 0x31c9d84b8cb4ed4628d3d4d9be2ec910325efb4edae2a33b40d9250d969f206085a8b2459b4d2a324d734d4614689254915f9510fb45081326073f7baac26e3e50d96c323e47c97cb5f61323d88555cfc1564b97ec135e7f5f45c7dd1e06b7)
(br 78
(k 6 9 0x4ec25c839fc0dae9f103439328b91f10ea16391726499a1daeb710347c3597e43cecc224b0348863a1542c91064b8f72fe3ec3)
(br 150
(br 106
(k 6 11 0x25cba428734a8a9214e216a51ced035117e2d71751cc427e8628a99934e65aa84204852d52e21d362d54210245cde73136599752ac10872ae168b8812149fc2e7721)
(k 7 11 0x13b4b9473113ef11211bdae6386b8a325d8e7d5b9516489b17ea925d8671064ced599081bd3f472dde32518e6b89db2c43a42519eed7558c72dc8710e9b06f21e76a30a3a1aad9226cab18e9761a144d8874b9174a87310e4ad948b857d152e4d9756e1d45fa0556c1))
(br 158
(br 62
(k 6 10 0x12383a3e819ec618d54f9928b0872de2e2af1748d4257a06ab103485ae2bc579bcf3a2c2c318b329caf25ca36a881cd46f48d563553e25d933b)
(k 7 11 0x43a843555216d162acc323ec9489d42bd03242a147daa95142439861143793d5611799b556e2449b2859285075438a34c864c7d221933b40c9dc7c3dacd2a12e5190ed527651b2485adc48b0d0a5d0d72848bb2d3b207352626b835b054323558508771ad32d74f88540c4ca84508d6c1216d75b88fa44a11271773b50a15926d))
(k 7 9 0x81d1c988b71f69f1ee9915eab6bcfc8b90b1ef235793581d1429d564fd2f18f214c8a76484bafca311b3cd7e51a9daa4bd2117e4a90ed510eab60cec8b9ee24f6516eacc55422ac9fa5efb578fb8f88dadc8baae075d)))))))
(br 158
(br 100
(br 133
(k 7 12 0x22c55d215ba144f88f87b1d642912153629d164952122f1f0ded351d1c8f8f345cab42b0c55cee09fabd542e8e242cfe2e0a14aa8c5ea745e94f558bd2ae7e855b9ac8f94a1f43c5212ca15562772147de64251f1aa42c842e9aa42cb62e97)
(br 131
(k 5 8 0x28c8357cd312242aac5dc8c48d766993f4b469c85374713b24296c5d36286855599697)
(br 139
(k 7 11 0x6b22c9890669aec7b92723aac5ba4e4d88b24ebb26cee49d3142cb4438973f93621cd328cbb3b8a3246bb09722aad0b3b186518529fd765b84289b7b0fe9092299975371f14a5b93e4ed4624a911228555af4424fe34c48adca36a8ab2ec9b07f5590ed310eb74284b1ac8b26c27cdabb38a844f8855184890a4d10a1d5225d4d8911567d1ac26ca33884d48cc443a85a6cb)
(k 7 12 0x10aab0ff4288b24485a192d079a5cc378a14bd2c93b2f45bbdc5e9519dbfcd62467fda43884d6ad047fa4e25dab21508b74ec5dc9c9dc845293a51d463f1516e2864e24ea12422ee4f3b7f8c32de3f09))))
(br 105
(br 133
(br 53
(k 6 9 0x9928c53d0eaf206969461ae6f25a8757ac443946bd2aea787d12e859faac788ab4a4872655e254589e2859696b22e4d1333f3f5422748b88628a657ab7)
(k 7 11 0x37aac93adc4c87b042b5d2a6f1fd56156951063fa64398fea15b9175052d519541cd5e1cc5e9ed6e2648b53921121aa942284b196bf496942a543d1c277173684c8bb031e28514b2d2c9234b4f11564cc84fa354b1294990ca529fa8750842aac96ac5ae97))
(br 139
(k 7 10 0x2dcb14ec238bb2e8b122b559d8b196a1445832a1d360c4bda15570310e458969cc6b5b9460fa8b0a2911313694a8555af44cd2d486a62acb7b58a52def629496adce691a842850e0de7d0de8529a94a1d560e3312854acb)
(k 6 9 0x55c852707d286433b17b1d25a4857a10f4f48d431506ac8542969215e93307d90d4d561425ea2c5097a96aac2ad42bb10ecb91c1c7f96e2ccd70d77f96ea3da63a137a0942ab1375590eff2de2b03)))
(br 120
(k 6 13 0x97bdc0c3b59fc9b7b8c3939bc1f4c379cd45ea7e35d772323eb74245d93e49d5632c35ca15593ebb91c1c5596e15755658ab21c9714f90b2c91af45689f25cfa42cb5870b)
(br 95
(k 7 12 0xa59dc9cc317a4ed4a61c7cf31562854a1ee7f49d7b231425e9238fadc14195b0e3f0912e458c31518fa5a50a944893a5094abd3f8cb246ab0fe4590e48d06bd0e260a95522f452cb455a864e12d39cac2457a50aad6f1709aced17438a54d452c5d562be732ad6f03)
(br 85
(br 145
(k 6 9 0x5b9272dcd6438c1284d77bc5450d0a96942494d514a855e997170b79f93fa79ae93c2c99a4215a8596850894956a8a121d8221d9707)
(k 7 12 0x3f4b72c4c122e599176b9447f87eb5cc19d9215ea064d5966504db2e2f550f73fe2a214c12a4b78ba84608751b55e0d6c181890b048bb554241c296ae83c2c3794b176591545c83a4e6f10345c85b5d22b72957b4107fa4f413062a4ecff838cb13658ab456531295968516e528a35093149d0ad50cb43b062e1826badc22c856bbfc60a96172d))
(br 80
(k 7 9 0x1ff21093936d57f8d5264bd5bc544d89b5bc5c8594a5b8b7295fa3f4bd10a7ea959622eb76090710e5ec5426d6f1715e11c439cd6e51c8325d470b6acb4439625b85dc853224299658a5216b76089da7c8baddaa32dfb23)
(k 6 9 0x4ac6bc2c7ec7c6a9156bcec7eb2c8594a58847ce23f4c2a565842c2cfd6190b20625616b707f8b90ea56091f07f5bab438a94909171af0b608859bd1f30a544d92b5b88398e867e8c185a15ab2d)))))))
(br 152
(br 129
(k 7 9 0x2848b96ebf3ec2fe2e2fd7a4f82157a968874dc5d56cb0a58b8a513a46d0eb79788729421e36b75f8a14b562d321217ab78f8871a72f25eb78d81fcb751af4ab8e842aac4f9574314658a6c5053a5893655adc48a5e58b4e2ec9)
(br 139
(br 150
(k 7 12 0x15a5490b330a55e94228497429fc4b9aec7156359762a4ea21c9f2ad122148115aa52ec4f992559a68915275aca8c4ed3e4b9561d4354abb5d453626cab1856e28ca126da72112e5094a3a82e9aa56a5c43ad6a5a88a52f46f47c5297ac744afc5295651936294a327c52a5c658ab6aa6c5628c619aa9b1168da94be32cd52955af716e1569728da64d89b10ab734e36b1)
(br 94
(k 7 10 0x31ccb28cb748c5196255642ab07f22d235084590f1b1064595727a0848adc41a36a9aaafc545464cd51157213f8bf2ae4e2aca30d69d5bb245b8b727cab908ab2dd0e4ecab5184388da94fe45dec2b4fe3896e7307f5753a5d5fbc428ea12950e10f1b5b933484b155894962ab266cb0fe43ced46d3)
(k 7 12 0xa695faeb2416eaba6bc42ad6e69d547887fa195218ef14d8bf0c64f8bb28e8628d214db24ee146558a32ae864db250a534649627710e519628569cec274a3649862ed4a30d525556e3c490b25371f0e26a85f946559aa7516e9dae8b11621cd6e9da6a84575920ad5fb0c2857eab5483dd5652ad490b253628c8717e5750ea510e90aada6cb)))
(br 131
(k 7 12 0x1363ab24658ea9f0fd4faf4ab1214752d4ed923ed7a3eccb2f48eced3e4752155a8c25cab9687e97b2335d422f44297aab698ff27cab64ac448c509ae1fd933b4f93b48d56f71fe0bd93aaea63c492a36c94b6763ecab2ec27576c915a9ab2c9697ad30a165bf64687)
(k 7 10 0xd314629ca390b244d9565196226cfd7bcb51b07dade3e2acfb14d3f50ad310a8fb2424e8fd34da7ea856227630d234ecef1f0fa21d3a7ea8430e3e3f4ad91b2d7e23e65d5423efba6b2423e93bee9a7ea864309))))
(br 146
(br 88
(k 7 11 0x216bd25a4b4bd40ccad725a5e90b55caf2f52d6baac2158e15e55c9cb76bbc48f95e274bd8b9fa81afc4a93a1fb553c4aca2f5742843bed553c55e1fb698183aa6c2bcb218c579bc8739a565a1669d22e43a8d7ad30ab4287740c2dd46852e840e868f9dc34d765b98e51a153ac9)
(br 144
(k 7 14 0x579865596ebf196f134c4f96efb1a678875648f134ca1b25125d0c99d89f6593527cb7579f42fcfb409aa1e2c3196ab44ab43a96ea18b72ada651c20d3e55d6c4d93e558872ad135585cb422556fd1f65f992518fb3253e2866f2dc5bafcd3325222fc93a16fb34c1fd0b53b2512bd)
(br 123
(k 6 9 0x2869f196c314114137a457a1fa8b6191f40d6ebf1611527eb5d0226d824b4bda0aac455864556ef1)
(br 95
(k 7 12 0x30c5193ab73263e2ad5e658c32acb778c24518b728e3e578d36584ed049396e915ec542dd464e92d47cd26585493f4ed044fd27a0a457b170c94387d224c9152814d556146418e655a448d9f6a0a756f03)
(k 7 10 0x71b0b2448952206062f62b413c434c61ad4c94889d22b2da08b7608fd50460cb427682d3282a392d2f60efb122c943896a067ea2a811f6699927ea45475921627d6a09157946bd09da0adda625a5e93f4ed05920a327d925bc5de32f)))))
(br 170
(br 143
(k 7 10 0x12e454358f7635fcac152bf8baed0b15e79858a5cbf6182f6430b25e1f74d4a8975fc556e1364bd415bc5490c2d0f4f01f54a5ed462b3b0d52dcc9518fb58845e86a530c61aa410248ab68215a9194adcfd5f86189728ca15bafcfb3264309)
(br 125
(k 6 9 0x51c541feb78a8c7162d7356164546a9ae63c2d0b2d2462dc90a5ed7858d30a34866eb78aabc5b843cecb78ac0c96a362fe2a0fa42d3d1b1fed329e7f9436bc2e42bd)
(br 149
(k 7 10 0x1292525bc6c2a2306b2951e26096ba8afc6996eb196c5c08bb0cab65afd5a7ec249da9e0b760cb43056e699934d4a8f13243e8875eb4e5e30cc915aa50ad48af4d32065097ab75fc541477ebce127f8c92ac132d37ea843e8ab6b9aaaf132558abaad0ecb05f35d572d1426988755af61721)
(k 7 11 0x4295e658bf099508fd21556579972191c249d96e978a319228da72f0fa2dcd35ec85ff15069a2c50d0aab90a0625f159d830d7f09485962772f2da5496e3c521204b169dae5b170d38b9351a7159787b152c325ab75f869cb56232d2d16e61af6431b))))
(br 176
(br 125
(k 7 13 0xa14ee4e8fafc57a364be3f3515e49d098fa0646d7b292661295b9ff3747d460ff2726af32dd7f1505e9445eb248fa06813c5461a621593035885bc0d7f1d10a578649564f9d5152c54213ec92685aabe3a09f2ac9a27cab9fa84859a65babd1d3e91f2bd5a2dc5bbc493a165b9a6a11424289f44b257b21)
(br 155
(k 7 11 0x2953aa2afc2c637350bf8495d8bca4818cb8b8ab7f9415352a13f352dcf11fed3978c324eab3fdee0cb52c5c50a6a93aac4b91f3fb0c5ea068fadd7f150bf34ca247caf32d6a3dd27214bd23684b2d1f6487bb0cb74249da3f1778c743f9a65ba6a568ab4ec4f91755992cb8e8f132445e8aa15e832d56b5285fb21)
(k 7 12 0x1631d12f51e060d797c5521859152771d8b9174d45897e97c74818a6a1d4315afb4c46e6a2fe134126a8482ad7b178e84397f3509a9f556af32c3794abd8abc40c934d631b9a93b49cd38e85ecfc3e97af190c1c9a992454568c32dd3b095f85054a09a5ed056f1509728cbb26e2e5bc74439e685cd5e31f)))
(br 143
(k 6 11 0x2fe467d99245c31ca352cede3510c92d4fd25efb0f79dbc6a31d4d49b8bd324b7a68ad1327d9ac845c4ea15a6ad462e5e94743cb49fa360bf6196ead2f6422d6859174a92e43b5e5a5361341)
(br 149
(k 7 10 0x509bcb18bcb496896bfd030f72c65afda8c74508c978a5a1ae35d42bf9a896b049689a9fc87abbc6b24ec9d9967f24457bcea31528aa0935515622474515a78943355057f090ff424fe698991b41f542af4b4bd5b9097e93b3f5591965ed0c4c9237ea8a7d27eab8b14bcb61721)
(br 155
(k 7 13 0x6597f0912f1e258ab4d596c5c5f88189950ac66a2c458ab4d53065b1b08da865e2fe6a96863cbea3151e2608f116f1b4fe9a46eb20b74ab065b1d22e7992d3a8ff18d173ccb730cfa46d7a32c6995e194f1658d30d735509f469af53220e1f5feab2dd821568bcb4af1176191755b2c44af55a3fc55c1dfb21)
(k 7 11 0x57c251b26b151039dc7460a2a21e372d0fa48d2f578739da5a5ec848d851cd62a2a260c0e3a35cc72c65a0faa14b445af6434303dea33b8e858c8d1b9a9350d71f5565ecfd439088718e9f2f456aacd51a6b10631d53e35d0e589cc55b0464864bdc3ac853e3256222ca35e8569832155d0e5b07))))))))))
(br 125
(br 88
(br 150
(br 105
(k 6 10 0x43c21e1f2f0599370f46eaa53d0726e8385ba7a66da5555313651d1e4aff10757851d534489595d54a3c950e2244fe432b4bc2ca38358a68722c508b67fa789722d7e4cd0b51e56b7)
(k 7 11 0xaac2cb70995ba6c4bacc568e74c88f42d0aab2868590b2dce74d89b224a196e85a14ca39d6d8385b2148fb9d5aa3266085a19ce163fc478fe1cd0f0b5d8b709f2ac63a19c28906342a06ad16da3c1d46d721e839764584cdb66a938a1a4b2341c5d88528566ff39cfe19491ab56e12741d16532aa929cc21d5a83a8e16c7))
(br 146
(k 7 12 0x10b53a3e850d385abc8f95e34c69cfc6baed426d15e3263e34cc981c7485885a84e7a38a1206d716e1fd36c914241d3f57a06d3b78a32dc5bb5cc72061cd5ed32892b1ce9ba18af246a139d7e9d20647ce763ab44892742d8e274a110e83a8da6bd)
(br 152
(k 6 8 0xcd2fe3e335ce5ed545598e18ca33ce3e33499d751d8188f936cd73b245753a5e869a433347e9aa1)
(br 170
(k 6 10 0x11b47c368e75691b1a65fc3d7b2921611225cab95c2d9a324cd2fe3e738a1c2d7b2106bab50a34c90a66264dacd5784b8ff55c2c4dd2b4bb4d7b15)
(k 7 12 0xd31cf1b17f1f081da63685ca40ca2f5e250c2e9b211ae57a3e18e5fc9c81b5d3a5690313f28abd9a25293a1669d1c94bfd7b151154cd5e1bc4fd1cff5e8b78f8a396f691564f9435b994558b731b26071d2464ad37578f34ee3e13f3695f2b47e9a20673c6c6b97eac96121d3a1b55e334ad81c551f9a89bc5469af40b769994c9a3c0c5fc7e3a13f57c543355e5ec2c2de9a5fc7e436d)))))
(br 93
(br 115
(k 6 9 0x2fe128c842cd52528b1964a74848878cab43f93e638418c6a94d43fb060e1829f2ac978a3a3a66332d07f4c94f4f84d9e6a52658e53d4303fcb6da8ca644fa55820a34098d931d)
(br 150
(k 7 12 0x3fc51b8428c519be1622a31d3d557fa641c3551c2519be1608aa0c9b338fe9528dfea50b52fccb10ad38da0e2b6160a569946232d3408d756c2dc222aff15a408a324a8ca044acb6ad70c2daa8711926d2a9392183897c65aa2332f0519950f4709aa1ccb076581ce1691c8485a0e7fa8d8e9f091c9c4397f076a8a323285c85aeab)
(k 7 11 0x13669a17212425fc551909f8adcc42cde9d0d71e643b4d324f8951ae5f9b55622a8e9b443a7592af14a2b616294ad4390b2166d08ca568f1d4fb2c8592717e908c6a7798e11e6c910b384da1c2456cef32132f56b550f1f)))
(br 133
(br 102
(k 7 12 0x1350ab2be57150cb5593f4c9925ec84558cb4c8ab3acb415e55c9e6a17a6510244b26424fccb27ea0af62b611565e89925abdb58c92dc6aa1c31e8abd0e691aac9a28c42a9c1bca79db2457a5aab28abd9fc640ad26d0e4c96755a165a28e3e658af10e4cc7c8a94390af54e10f2d12179b2490a6425d5e53af51355)
(br 81
(k 7 10 0xe19fabc7094b3b043c65c25bcb483919439254eaf44ee32929252dc8ca9d075eb24968a75e8bd1c32d4592d081439d48f8bd8ca9e7ed510e10f4741d3ecb0cb4f96e3e8a5569192151f16ea14e93b3fca51d65a23232a74839d57ac7)
(br 144
(k 7 11 0x5ba9c79a7c53a6435cea9521c4be8a53e6aa1a7631cd39f9ac34ccbac8cba1869abccb16e32d3f252ed3421ca9a5c9f6583a96e5294c529cd8e09a9f10a3aaaca56b8b769cb45598e2adae2ac3fa7d96ad15a48c699752e27cea35cc72323feaa972dcd654d5155479d1435d06458c939d0d4ebd)
(k 7 11 0xa70735392ed313ecb24a2245ea9eaa831325e92735d5e1424cb54c91063daf54e2f4c132c99a5ad74f89913abd1064b5a7295b9ac5b870cb55613aa1266bd1072d6b89697a531ccf36389f24a51cad8a90796d65964bd2b494ac9ab4d15e9d12ebd15e4bcb5a68728a0a1a6cac4cd97558a8ad1a69d8c8cb10e890ea4ea3e4a3545293ecb0ab39b5c5bb4e5a95))))
(br 138
(br 102
(k 6 9 0x2aaaf25a21cf38fa06d514626ca38f8878187157b2453a4e275a648e32bd1925e8206ce5866f0326ecb3faac63a3e48e0654481a3f414e94714731c7c3eaf54eb7)
(br 95
(k 6 10 0x6a992529cc4dc0ca38a16a94ad31aa49c5793b195ec8c8c91d4d8d327542578224979dc64d35ebcc6ba4e2454e247273faaca191f2f68e4b50347cfe47d0306b0de7145af53ab7)
(br 144
(k 6 10 0x2dca19565bb5c29d925bb4c9db2c57a3e4667632d1f4ecfe7d1925395e65c745594a16f1f638a52dcab6b93b0feab29596ad1a650caccee322dc9dc654ebd)
(k 7 11 0x4649b34d510ad8ca445e9196a8a3a77192ddae69a9c928da3c4fa3c55a7f09f2aea2266b74e88713b65a7c8fadcfe09b4f92d40d6e7faca541fd965e95613a9b23b3347d6e79844cddfe2aaf15044e88753c667628e2f4a17f923331121967f56a332347c3249f4e9123553650452bc55a1929d8cceeea2333b16e44961494ff474feb2a3))))
(br 143
(br 78
(k 6 7 0x39c46546b712f4194b10f79afd364753123b1913b3fafd46c9131123aec657a29cc7232a310e79a6d92475190a35e94d31cc56ecd)
(k 7 13 0xd52f4554102a343cc52d6a84bb2d7a5352147466a3a9b64d4459c9c1ece721d96e1146146879785e933515555d91955798cb31cb319a64a8dcf190205aa64a8c8c8c951cbd0e28ebf0bd4d5aa2f593197982f546c91464657a4cb35ce174874844dafc5454d41966cd26617aa6cc51d4646697a3e98ea294a8d6ea7))
(br 83
(k 7 12 0x335cf1b2365191b66cc428e0f250b0b9d4639c5b9cf3166c7439e0f2112f147472dd7a336065145e99b5526a9d9d891274175254ea8c41a42c10b7428ab9ab35cf190bd39cb7849032f61e10f9dbcce72de32354d32bc41841bfcb732af4e70b769c0c21d5e7397b19978e718ebd9088c8e651af4e712f5bc0d7f29)
(k 7 10 0x5e9034b919579035bb4c73a326b90f465a6870bd878e12f4e72de32a307f39d6e48cb728c22d6ed35eafc40e624c64a2f5031373b8c92516e34c831ad5f199785bb4d2a4950f10398ac31d04f96ed78185eca67659ca393b35b25cf195185b8a32dd7b3127627691a8d7a5b9454d4c728a9a9454d4e24d522a373c659b33)))))))
(br 131
(br 133
(br 140
(k 7 11 0x659cc53b4c1be7a6a8519d59228d7a4d54535d43558dc6a87564873658cd12dacccc5691723558ab29c4b53d43a84d7699345089ea84968bd66d0d5628455b344b676c95184f54ea169cfc26691a1c955583868e40a1da62f492b85468f060d2c91cf54225469a1daa6486494340cb46bab556bb)
(br 146
(k 7 10 0x1d4d52f4b1177231aab50ad2f6822c5593fc819682850ec110e51b2cd791aac4789693a752ad76276a5a8f2d23ca5bf546c91fa08747abca16a8479d5921967d4f52d12afd558519657a35c3d8877ea8562d3)
(br 150
(br 158
(k 7 11 0x4593f230fa509ae47b4c13ecb35542334d724666b555629447af49911e6baada65505197c7f1fe831463f982692b6529cc3f9466f55ab491823ca5519a7671a75758cfe23cfd3c46b9ff21448ab19aa334d6297)
(k 7 10 0x3aaecab0cb3792e559cc25d0e668b53257656d4b35c6b96266d0d572309fb34d719b43558b3d159615c57aac56a1d76831922b5568f84c9dc3a962bda1a8c518b14b8710ea44a64fa1d4a32568747890a94a599a90a644cac5aed3))
(k 7 10 0x1a634d6266c6c28de31f0b4aa29921c65aae7b23053dfaa12f5a634ccb28abd788cb2f465ad4c90faa1bc41aeaba1c8c6b9353eb4eda50c2acff4bb241f596f117a65c8c45dae2f439b2cfa2651712ed550b4e7b21))))
(br 93
(br 115
(br 105
(k 6 9 0x4b521494515357ea84a3acc529562ad2a12a509fcab26d6248c20d4b333f50f311665083d8fe7524699a384dac4a512aab0ba48d2b52a1e633d)
(k 7 11 0x13250ca94652b2d09f2cd1f4ac7420d4a4f93243cf417f2d1433d3aa2e2625abf50e2cca14f88ccb491cf532cb2324ce4a4855147c45e43318e85293e4cd3b465462d4a34dcc428ce242d0e5a28d2350ca1a4650d1999cc67a4cc8b90e9dc7c2156228d034326a9ea85fac9))
(br 85
(k 7 11 0x6bc8d1b0c1a191e811a64ce4a7e899c5ca892b236acc421dae60ab49889aafe8628c876bcec22f41466666991d3f6461aead9d8b10d347a042c5aead96a140aa3686d7ec8c43b4d1e10a4b53d4a93d36c8daeaf1a60f6d328cb13de5a05f58ccdfa4cc60c8c3f9164ab4c9189569cc67aa1)
(br 79
(k 5 7 0xb5096cc666a1b244b636a189599a845a8cb50c7ea3d9224a4a9eefd4f54323)
(br 127
(k 6 9 0x1072d2bc6aad448d62a11364c5235184dcc6762468f2665453d91cc50a4cd23579231fa7b50b244c95e1327b508af10a4f5427b4a8579ed6226c852bd0ed3)
(k 7 12 0xb514abf262998474651f51b248f850a5450afe621faa19e8bf28c49e5a8ea7a956489e95259a55aa2fc47b24d325a9e9faa1588952c4699433d4c8f134c65898b2da67896aa50a31473d27662c943c8c4b4b17891f2c49d896a827f8f996a55f865a9452b5da6254a326c8fa77430835293a32d462fd3731648b52fc2572d32d4a832764ce62c90b5528fd64c8c968cb6b84d94b2d14acb98b4d0f17)))))
(br 123
(k 7 11 0x6494a7eb2c9293b8ea369f1672312509b9fc76061c2262cb7ec8498a6e3f5931da9870cc44b54a1fcfd64c747e8633f503259d92d27681cf45690b310bd5692d98c9c98a3a1f4a0af64a354c19eaa42f64a8e9031aabd9eb846697a284d72688b2cc4f606c14784f59a8510abd31c649e850cf5316abf646ab)
(br 88
(br 105
(k 7 11 0x2ae567f14621556d70ae48cfeb31ce2467f55a848e8a18b8e745e562842b8fe5991a5c8b88b2ae461572322e2155612cab26dcf2b3f8e753cc44b62e7387b1fe9b10a48502ab5089ea4a96aadae156a12f52d156e798ccc1ce7335e560a14b95f2b2cc4b94e59b9c962cc294fd43a851609d43a8490a4a9693270b9d36116ad92d59c8cf747)
(k 6 9 0x3847f478af2f4c67e93d4b4fd262cd0c670b5e66ab0ab6691f8d87f334285af47256284f71f91acc9693548e7a26dce2cc509edae22e4d51d4b68e8fa6d9303))
(k 7 11 0xbf32464a8c4f4f673acc3249ec64988de31cb62e14a2f5fa70cc42663a17ea52665b511fa708a5a8cf6464b44b68e3f4e1a5cc498a764ad3b8e859c8e5b511524d8a9598bd264874b8992a28751cf5cecb07b26d4628c9b69843b24a31ceb38fa74668ab8d855cf44ed46c91cebf192465561318e89b8ccf5cecd8193d3346684c890d7d0f2b19aab9eb9da6a7)))))
(br 107
(br 140
(br 133
(k 7 10 0x4f97acb2ec4384fa259627a873dc9d61a5c0ea9f65854cb4bd275861b49d5da0c9e89ea750e4b481a758621494a756e4f54b2ae97c8c3d92e4784d23d0f470d6b75eb4c99a2eab93d27b574b49dc3c42a5a5e89156ccd0e2c34b50c4cd43428ad214bd44d54bb908acccd237b93313242d04429332117a4d55542a459aab)
(k 7 11 0xd6af4cd7a4ad335b841c7d869d242518ad2750e6a9862672d2873b55aec618428df3b55a3e276d323ec34e8b7276d353c3c6193e0a35fb0e3e334a317e70a1c41a7c21da61ac1ad0f1f5fb0c335a65fadd3a19a95add4f0324640d3e137ab95742c8d561573310a5ec8c459965fc0d86f7))
(br 143
(k 7 12 0xb712b5b82c56f030b1378b15bc3e46b30b110e5883f9bc8352bc4588254c67f20d4a48d0ebf8baec8b90e07f91a5d7a2849752b2c17a2253d4c94b2d4b8b148d7641c2c4e9122074b1ee2cc7095296c0d12cb11243d3a43c87cb5632b058ce681cf61e10f9ea76822243884b4cac65b0b4b835c0c1ac7b4885496e7ea1d3a4bcad7ec3)
(br 146
(br 133
(k 6 10 0x2ec4f50e5e9772329e2b6ae2f6820d65d96265162ad96aac538af5e93d206a72756e12a489ad562f4a91415ea069d61895252aa92a509b4bd186579769d0bb4acb562d3)
(k 7 11 0x4ac61976558ab28dc323256619762ed4225b334ac7bc8d562845ea742155650aec2ad7a96a76b169bfc16ea16984557ad34e85eafc4b4579474b35b4c28448af49ea15a6ab588d348c30cb12ae564f6472d0438fed3589573b32d771709f2de2a7b8b72c5153dd7e4a44e9865bc542447f29e7a94ac5a703))
(br 152
(k 7 11 0x918d33c42c495aad7630cbb1faab7bcb63aff0d308569aad6248c90b4c584ad52956f10a9386662ac50ac4a569cb469b2d77171860b352ceda62acb734d4e16655c8cd30ab598a769ceccb94869a76ab32e670f21e386829987fc3d4e4b495afc99a848ba5245d1da394243e5ad3589ef03)
(br 133
(br 105
(k 7 11 0x535214d541090d5d32485fb2d12d4aa5e2dcab66843d1d0915e3ea5a6f9092115ecd2f44485d4a92e4385d4ccb563550de2f4922454d48437b84449222dcfe4bac4ba4b491504a10abaca2e96ac50a142b72ac90942a514a37b85fa51c5a52d35dac258d75721290d4d294ccf413a4c9965229b2f51d4f8a87d9088b8fa6697b150db292b2264fa5ec86aa4ce8361)
(k 7 10 0x21d7acb15743d2d438bd17b0f29a3fd332d58b0c1ee8f25c87658a50deb112d4cc8d76a127a4f52a6683989537d0e42284bd5892119b354f6462eaa1a14ad16ebd246998a68e4b739b3682545215341becf43155428b74c94248c6f5886f21dc2097298bb22d866f90d5e5aab))
(br 135
(k 7 9 0x4b41a6bd58ca415cf1a8a5aa6869986879a855b846996ea70d34396e215867f0bd618a12f48569ac6ab151a628459a94b70c152b0cfe2ccd328278b0d3a0feb316e40cbd3fb0c5b98655b4d6234d4f3d)
(k 7 12 0xa170967232ac5092d30cf10f796aae3aff03fc552d5f9964b44f43fcb562a12761fcfd96afd7608b21d3a998a5284ff152529686b578feb113d4a4da3f8a57e822c87b49b47f3f65abb6984cda6b12764ce5a4b5fabb55c5c8a8545627f55e4616f15508476528ab0d7e14e28eb758c745b8c32deea053da68eb7b0c55a703)))))))
(br 101
(br 143
(br 97
(k 7 11 0x21c5a8a36492d28d210652a52d81cf52e738a32b57e7f0c951854c0d7e2d42b56a50d4628c31ad51ebf8b8bf32485ad50e4cd211470f0a34868709738a30e287146992422135148481a42e19e91721ee1988b345e325d4ba242d4283513f936bf326067e91d45e32f7)
(br 115
(k 7 10 0x13323a9da8c9b276276a36494afd10645d3b5184a98d361361d50717528831ec51936849bc9e9fd3214ae115b091464a94afd43aec96a4208751c6441aa4e19984ca5c9b2764aacca387891d449093d788ca5e94b438484d93b51b24439c2a514a0c641afd524854b4baf5fa89)
(br 100
(k 6 9 0x48c146bd4bc2c091578bb4da0c26d7642c9b464eaa337844a8c28e3a5da6cc71726a45d3648c81a67174ee324edfa87)
(k 7 11 0x48c9ea422069731e5b0b1424bc5c25cbf8b89707ecb52f0320e163f4a112ead91a1c29e8c8579ea5e1612e51c5cde039a1d2e890a346470cb52f0ba3828d0e5f9fc2a57e1c2874ba2646bd04dad4518c6bf8b822e7ecb55251afc21cb0c5dfab54487b0831bc878bad426c449bc37a0e2e22e7ed4d2343afd7627b232aa9ec3c4bcb616a5))))
(br 140
(br 123
(k 7 12 0x4b94317042d0d2f0b007537d1686a310ea18b86f2f616c925611f330752f49926e8b438bb9c51830561a2c5e668185ea17034ac99c5d421612b48f99c5e6259aac4593d137458b84a68f032662b6871798966c3)
(k 7 11 0x1864fd1c48a5c8713ec72b24794759c3c21646334e1a3c0c17b29aba8e2146f8b89f6384fa5cc712e77a18a1a8c7097a42cf51e27b171dc4f96b8b87343a84a397a2b2a1d5d4728a70c5e7a8f3ac2c31e3613f4714747a1cc7858a32b4a286d2b5c28ea64a192350a7c1d4859693d369438e94323ca17eb262ebb))
(k 7 11 0xc327cab3250317e81a2e9b0a15eb4c31d7e26cd38bb8439c9f8d8d328cad12373a7ca189b285a67eb262ebb1234f9235e8891d56a4b5232474f05188940cb6b317558a12ae8baac28e8ebd698bd08f3a97a770fdb08bba08a1d54a1aee431764c2c5486f50851bf5ce21689136752068dafcf139d8608f39cda5691754a167ed64476be2a62e7e94185a0556f7)))
(br 93
(k 6 8 0x739e69b2b450aac1a72d2be2e2bde648c2055a7ebce3ed51fa398fd39caba1a362547ea849d9186d3f4928877ea75e6c9)
(br 123
(k 6 9 0x1ce177a1a2c31a6d6f031361fa9d28d92f31174ade62b4b723a24b241d5223e902c1818bd14b47abc60a8646ab07d1231bd17435e91b7387ea6d1b8f8771166b0d23a8ba40a6e06c3)
(br 83
(k 6 7 0x2bea39cf432765bb4c305564a51f5b85bca5cf032062770f157039e92f46c5097b2b1aa6487b5ecee2a0fab71475e8ad40b5448906988a39db263ef3)
(k 7 11 0x30c5ec6c1569125d7af30f39d8f391c0c137178189da8c9b146c979821c8356a442455ab516a489034acad87aa45ae06918739763aa361c7c819e628e870d68d9bcf36990311f31936f364847d37033cc98a0650b4d6e48c38a2b2b46c454d703047cad1b26ce23088f46c9b1ad22e7043c0e965b49add43192f1d1fa5ea0e5621c83475368dc7d869d))))))))))
(br 112
(br 128
(br 105
(br 127
(br 137
(k 6 10 0x45d36598992cca36b82b562694b8991355553a9cac4ef3b20e4349a8979fcf4f64c53543a84318f64fe161b4572ae9f9ec9fc2d0e264ad0eb3958cb4839364b966e7)
(k 7 13 0x11549d0f2664ed0bb3a8c35c8749e1a8d8d78ba0f4b236133151af1b42e5a1e4a32367f1ac3dadc3f86b3daac15d4635a6446d0b6b94b26c5983a1d4245cb312585c1d5e41dcf3d1394c487a2f5513b87a0f35277154e9073ed5a4551b07714c99a6d43070771326d50b5c28636b39e86d4dc4fcda45bec2649736b5c8dace5ab1))
(br 91
(k 6 10 0x59cac5191f1f67b2068facd3a47c818bf8fc6d2f2913d10f3da7447ece7f4a83bc3d4643d1b1661eecf1f589151424a9ec975fcec9d9062fd1f4b89db5d1f23f2b2fe2b17)
(br 133
(br 131
(k 6 9 0x2b25691fa691f7ece4a0a9a52c398de45ac47ea1e8e534ad0f2fdacc9436887a39471bd5e0f2ab21d96284aca8f2511e55cadcf3d)
(k 7 12 0x5711ee71dc8711e23cd75593d28cae43d1c28e5228e5a81156204ae2275725ad73792d25b2b4388b4ae8e113aba3e7721e8fb5cf74d0778995647cfb5795944c51e5afb438ab15c3b9bc938ae810a32bd1c8da8e4b502874788153cfc3f83f840d2d137ece63e11332d3a42a1c36ac439d624297444eae9f9bc36a1a7ea0652226811469e91f58d1e5a97))
(br 139
(k 7 12 0x4b86f4dd2c4dc4c56afc4d97e89a8c6ba261369528e2a44c4cd96a383a6428c9722e6a28c972e8a325c98aaa3cad69b1464d92f357384dafc4ee63130e798c1cd712e5d94b505554dc7cdeb110d3f5426b9311773f898a139c26d4315958af46c3f54281a2c27492bf5429b8393352c3689b274a399883a8cae5dd4c36842d645d29699cd53b410d65d8a399b9d968708b2629b8182565d4d4814dcc5cec3)
(br 115
(k 7 11 0x1e66e55e572909b29e7e255671927659d032b258cae630f1863f5024ed2a07ea5a6d4d9674712f3558c7c8ca3e92a7a2aca32568709b92a3eb19ac1c1b4852b42ea744ece6b2224974081b53653cc49ca5a970ba1f6722665ab39d93d2b4ada5cb329699c1e6b13)
(k 7 11 0x2360f258cde062cc4dcdb1509b4ad630f19681843c0d4e10f3cc0c1fcdaa11428558c1e6a1631526e658588ff37598950dab16bc6c35d630f9daac35e360ee4ba048a92f3589859d2b47d1c2ec9b25e27358f86d15b3123e8987d1366d21e9d8acd606c3))))))
(br 97
(br 115
(k 7 10 0x99a5b1f25b134a42064e99c5c8ba3e8185f673294bc9ccd626970255fa2a4b556cae3e31d031fa56cae1e50d2b1364ac95a6cbb5915b358b897a6a5d25f3914628c8f26d355aab627312062963f6632b8f89cd644e92f2f06d4d92e2d52b4ecd626b3)
(br 101
(k 6 11 0x25f1f46d0b2169ac4c4e92f192068d89785aac13b35898a907ba693e9d04fa745d26a979b69a7ea5cf24548945c53512d7089368fa9751c3c4b83ac4d46225522255abf)
(br 129
(k 6 9 0x1474dbf51526a8a966ab13610f4dc5cba4ac2fab50215b0f9a88f4bd472273559ad442e3e2973542dae25297d6535899472dc8fa27354bd662746d35489a3efd22e859753697)
(k 7 12 0x43c2dd2e59c6c4b856d34de2b47b2ced71304bb5c4bace3620cbf1dc8a9676b89cbc4ae1e2fc4197f152cc9789cd44192735d475585d2c4d744c6bd1d2f0b13a25463c4c2163da574d4e88aa9a872dc2269ac74d9e61e12a47ab49aa6c97a8e9aacd6a112a95f896cd443e8e2fd6f1b232969711dd67a6c2d2f1f))))
(br 101
(br 82
(k 7 11 0x35cc785aec42a1c97216ab09f0f64b93f2f3c92f89889a769f2aa96c2d470f08594c893c87b8989f2272f42d461332991256cbc51e5a9ca4e99c2d0efb12e2cc96a1b2f0fd8bcf4f245d1f42c2ee2f33438892164c6762b49ecc667175190d10b4be7299cf451a669a8a314e1697cb626e715622a7e95c56d062e20c7b23e6390d0a6c7999675457687978a28fda9a66505071f1fa21e671712f96c4dcebf)
(br 85
(k 6 8 0x40c5068f1b12f0b1ce368ba0e72ea26967910b8188599a1c39d474ec93a363f60f532a673ccd0abf11928e8985856a5ce72768585d73a261e4660e43c2147d83cee2aa3)
(br 79
(k 7 10 0x10f3eca10a38ba2622666e71ce7da1e3e90f4e9e44b9f6738fb438691b47d39d4631c9b3cd1c42d0e14d3d9e65e39d0f21f2d4654641c3dcc496d3626810fd8b8fb9792f4ccb33c87da0e87ced4645cab8e7aea1f3b1f62b456d361f2f899bc8a93141e2e2cd1507999c1e3229e41e76a387896a5c878e7839948c9f687933739ecb992e13a978c87987c562735)
(k 7 12 0x1f644d2e6b21f1702ea5e5e8989ec652d51c2c25e832e91945d4625f1359a0ee71134ce0e44d2e226216669b284ad5f8a69354e88951becbf0651d5192fe2a17f353da8486a361753523686bee063ed1918f3589a5e5e28e9720e31d034bc6425ea628d3377bee164cca311785a269709b2b63e4ce2e284a389cc44e9467e84f5458b931a0a6aa399c1dce87))))
(br 106
(br 129
(k 7 11 0x57895c3cfb5ba2c5886b2c5ce45447d2e8aac56e9b0871ecb794873a6a9ec5c2b61e5aca54a1cf171f7290eb199f90f4662aa323651cb794886ca42fc6d4a21b291f71b27b199f9198389ecd62aab08ccec5a9f72f4f81fe6e83cec1fcb59ea1b47558fb4656e16b131359ec65ceb3)
(br 115
(k 7 12 0x9ea524e54a2770f1179eccd3998a8c9f93f579254ac4ba0e29e7e95974a55583ba7f2951c2caea1a1cc8342d0d7e9135a9191071f4b90d2669cc4c5b67f1951bec9589f9986d1f7531365a513431324fccc858b6c65257da8e7e1372b137170fd4dc7e6214195c3420d7e0da3ca0e57170da999514e47941c7d4abb0995d96a12a3cbf51917651c35f625f3d1399ead626b3)
(k 7 12 0x2d42971f5a89990e40899c7d3b52c5d7e22632bb045d1cb7284a6a16762d4bf5d8a396eab23eb51373f96aa159c6c4ee1e23f170f73b5f84dc7d6a1fe3da8c979feb350c4c4d942578a30a3a2ab4a38ba2bcdf3d8c8a387c2c7e88d8fe51cc61a49489cd4359273fc342de5e85bf6e624aab28c5592f2fce651c3c4fd4656c642cca77f8f64fc4e7612f41a9c4bd06b713217d4a4fca585aec5bace3efb)))
(br 107
(br 129
(k 5 11 0xfb89a321f6fd4b51b454358f251c66769f0a12d5471721e28e327dadd0b)
(br 125
(k 7 11 0x4650f21e7ec4c8caac27e2626b3f8ca8c26a8d94d4d627733287b3f57e4fe32a10952c616af051d1d35369474d52e4ec519772f42c28e5ebf5286d13e8915685a5cca25c298635fa968254c89cec22e2614a89465472f22652c2cf60a55dcbcb121ea313e428ca18c8b0b69f44c4dff2d)
(k 7 14 0x5fa771725aff14a3fd425f83689f99cb42ec3c90ab1a1a673b5589f25aab13d9da5ab512a4f5629796e1332d7fa85671b050815d4a2fe6b5b969ee5e8b92d0f6a17f8ff077508775a8ff4b97e7b0fa8c85b5aa7e76284b504bcb65e4b5192321fe5ab59da7c2644f932b52865aff5988c97e14b2d4650f2f45c9e96aff5dc4c08796ad54a43c9ec642268e7f93d52cb5570b)))
(br 99
(k 7 11 0x26539979624bcb18fb9c4acbf17f1f8b896cadfe13a52c7c2cd324d52f1371728659c354b2b73aec5097e25aff59c6c0da9b2ee5a2cc2649f2965abb9784dc7caa883bf66aa18b820d163597625c1249936a7d362c44ba65672d7f80bb394b8969b6624b54a9b2729692d52932b373c4c5894a1332d0eea55a9ce39ca1d2c8c9ce25c368baa596c4d3611950862bbc7fc4d2f2d1361121ddff2d89b9d470b)
(br 89
(k 6 7 0x3ecb50b596962ff23246c96c4d6a26c4e93b3ec65f69f1038c851cb486a330347df6b705acae3e4b4a2a76324ae1a1329d2d626e7)
(k 7 11 0x2329f12eb70b10831969aa72dcf61b50f0b78f92f8ca0d2efb1627ba7e0baa2a1eb74b843d2c96ac6160da9f1627bade06214e789a6c3d9071079ac653e43c9dc656e4ec26b2d8ccbc8cc5c535421ac9b96bfe2643d190f651cff4bcb6161368710b9fa327b0851f4a3a167f9b65a8ca5df6a301b6269f509355b55d13e4ccb44fcc56a13651a1df60e61b666874c5cebb))))))))
(br 134
(br 133
(br 144
(br 115
(k 7 12 0x51c2658a53d0c205362a67ea6c64bece62bc6aa6de63ed4629da73f0fb51c8c4d9962eca3136c732d321129e9e43fb25fa136bb29daaa50c914ed54d95627aa39fd960eac9518a728c3567a9fa5da707)
(br 150
(k 7 12 0x1f68727c2bc77649f655a64628fb3aa6c568639aeabcacad1dd33230d3438a33b8ab27dae0ea99132f163a243fd56c10d332d0e136f1638d30a3a2d12ab6b863bc4eea50a54c9362955a2b4a5a287fa6e8e3fd4755e7a1866d2146bbfc458ad578eed3448852658a97)
(k 7 10 0x79c646a9416baac5193662bc418697648bb788a71aa9769c7c558c1282d77d84ad644ab55a62ecc535cd32b277b563212ad3788750ea9b3f5250ea519252ea245d8ea9964abc4b93d699922ac25d32c97792f49c99c1df612a4c9574dc544a8bb4cc8c2f98b0725ea390e2868562a5de2cb)))
(br 172
(br 129
(k 6 9 0x779af2d04bb567e0a72e946c939e872910629c875592f55c4394f3f69853b4c2154e355373f73cac1aaab30ca377895d1c95d5d9655daf23)
(br 115
(k 6 10 0x28b270e648d2951cfc0f69b1372b9fbcc21c639a6a5958d305d28d3255d0ecb91bc4103430d3538c94dcfe52938d3928fb0eecb91bf4659461a74595a4b07)
(br 101
(k 7 11 0x4bc8ac8c4b85592f3d28d3225d5b2d14597a8e93bec0eb45778ee639479684c95643d5c43c1e5627c7712b918858aa1c4c93ec7142b3a5e5e0873d29a10e7a7f0ff4531e4ef10fb939074f47731e46137470da21c8352cf65afd)
(k 7 11 0x1191a6fd09b639a6f124a34c43932c71a73f9586ac652377843cad277d852b4c2950a1d532c778a84958d321ca38a923778c910ed30d3a2c9df610a871323ab2442843c1cead3788d30dac97eabc9ea7e4b93f698d36b834eae870bb34eae63c4de227ea3a8c2eca3a3843aeca39fb541133f43b4c48e8ed77d9231764dc4c4cb0c25daa638d5aba8ddf2d))))
(br 140
(k 7 12 0x51473b1c21e07332822db415566621c5590f03948ab2d68796d2c48e9ea386f51c51d0e4f9e4799478196eae4fc81d2c3794f91a8f690f327ed337a8e64d5cda1dec951d23a28a720e779bcc948e673d08727c979684bb2cbb30dde51c37cf461d55e21162ed0e5392f47325e630caabc425d42f363cbc5062a5060e2253f1df154f48ad065e4553f948a3a2af128efb063a2515a3bbe5a3ecef40e46a3)
(br 148
(k 7 13 0x3fc65bf49ec0c1ed1328dde7e9ff2d15a518874d92d57996fb12e1bc812a49d25ca36183a912a329c3a90a81aa4919037fa750e256791ae7dcb47ec7ccb14f0352b4c77a9e53cef4b5033c85a4a79f8ffabc0c35dfb2d9e8cb25d46ab0ff27a31d472312e5393651cfd0e55b9c39e7a0faa726c25e7aa50f2a338a4a11f39eb6a79374b14353e5ea5da45586f4e8cb29cab3e8cb52cf5fac9)
(br 160
(k 7 11 0x23e73cfc60c0d251a655ccc83a4a22a9b2b65aa324a14e4ea1d5a4fcc1287334953614663c8d3383d2c41e4640c559924bbbe5a2d323a7933182f1247038e9232566bcb5ff3d1e27d8c11ec972e88a982f13ec5198697a38639aebb12ec329e25ca1779f634e068791896becd37f84b9752512e25e9e9593f3ba65921e27d8d741aeca31f66b94ed31f6cb19669c0d4b2f)
(br 168
(k 7 12 0x39cd30e7788d37e9bcff18649cd755c8c3c44e92ed32d66f294ff196a6a0e30ccb7ec8e7a870cb9e94240d564ac99bfc92a560cb9ec1e46fd698cb0fd9eb4dce2bce724ecb7d8c728e91b2c5594ad378a54928e732cfb27a6598f07918ff14a9eb2cfb96a8c14afd699f67389fa2a6f256a514663aaf23788fb3f410a6f448892e8fb3adacabc8c31cd33e8eaff1366998234cd7305fe0fed37ea965b13)
(k 5 7 0x266958854ac8997d3451e562bccb97d141be5e5ad4d51e560d354abc37b2c4cb9e473d)))))))
(br 93
(br 115
(br 125
(k 6 9 0x14148d2f1361fe5e2cc8948d462845f29452a6c4b525aca62895fd1c59a4e1fca321cbf91d4428c9b2759228d564c5230da51cfd0f29)
(k 7 12 0x129095d454b170a116699359464f4979dd1f14acb4389eaa2a55fc8c1336b34e7e5994a14b2b8b84ccf4a39fc4c94b218d89d11241a9465a3e8708959887658878fa6646f107ecf52f106599ab2195bfc4fca55fa36242892944494abf1214cace5e2644490ebf918fd05fc8d0f454863ef3))
(br 127
(k 6 10 0x226d324e3ed2b2269b4391363843906a52adae28cc10aed73546baac9787b21e26d342cb428297a42c99592f28264a5b217dabc27c7b89869cf43da5f2b26e6222f3d18e53cbe82a1)
(br 121
(k 7 10 0x1135190e4dafc648d534c3ab264225efb438a3a2e8f25e895fabc13f17988991ee4628cbf998b33bd1729c26632c7192772fe5ea105050ec1789213c48ac643dd0443c8d921dc4bd0252a9da623c26ca76aa04539ec789363da943da824cd19137416aa1d7f1f)
(br 125
(k 6 9 0x9f21ca094265d1c8c9199394e294266bf52b2caf094a66bf17f2d52a150f2f0bf96a4e28e6f6b8af0bf978ad2fd2fa0b2d0f23)
(k 7 12 0x8fa1e7a55ea3230a5b2450a5abf25a4a53db4b4d4a10e52b4ca110e6aafe471723e32c7711f32d0ed72624b450c56b31397865b5c2949932d1f6b8c36395132d1f43c4e4654452a84609a691abc44d322474143c7e2ef111f6185b1963b9bca122644d3e61b2499a26bf978a132447de2295926f08552afe2eef)))))
(br 98
(br 125
(k 7 12 0x41cb725e91a8c93a5e9992fc087b28232642ff48cf39f8a312e870a344b2652af2a225650d36b794c0c4ccd7a0a869189f21e8e13343c8e0ecb1294b90a13729504da504fe25497a7497a2894a869790b9c4d90e3fd235185bb045196e850a31468597a66ca2649f26c21cb37fa465ba8ceb2d)
(br 121
(k 7 10 0x47c8f95f3309528d6f0311329d1644d3629ca316e9b3cc3c4d92f4ad5e2de3ef114e1ec9b14f034e9461ec8728d5ec913e46d1fa085b90ea328846696a31de53a2ca0a6cbe09ba0adc45a7cda1de9ba8c4dd4699a9cf6a10b626d6e5393f48c2dcdaa2acd3a1ec9b12a43cad5e2cd8ee7)
(br 129
(k 7 11 0x26c4bcff4f9291e4b58f294a47195ba0c0f347988b7948511e6464a5238c8852665a972b22de4626dfea104352c51dfe9b98828d8723ac8a326e52c913a4b84b8f34b5989ec744a8f3470f22eca536e7)
(k 7 11 0x224f64c62e91a8c39e46b313a4289ec4c4eb248d86f89a7e5e1075093a8791b2c518a3428216469d65887a75cec325a5085bc8cf15984eb25864cc26683230999192378829699c8cf69d64cf44ce2e2823d9e6470765bbc4c542284f6262a110e6392f2d262e74d895b9d66ff))))
(br 83
(br 129
(k 7 12 0xb715750cf29e81fe5b96e967999aac8992997bec949315045b9ff293c8ff89821e528b97c3c27a8307994bed6e7fb5c948874756e5051d7984096f297385721c56ade5ed326241ca5a09312572f5062a25f418f88926c3e9c43e8870f72f52bf652c9)
(k 7 11 0x5596ed311d232d54d8d3459563c47922695a66bf3dbcc3c5a67d9137f895bf489889a2e5e17ec795c544ae2a528f73379a846490e3edfe1ec90bec64915698811ed7f2b112608bf3dccde6af05f91525ea569cac265828e8bf34c2ea5daa9b1aa29aa55f941535927b79c7c3c5464844e9473f7d92b47c878977eca5e644cfb252878a523e9790bcdaa14b1f252fd23e1fa90a24a595bcda6e7))
(br 78
(br 143
(k 7 11 0xa6bcd929b2465b98eb31ce20e7b4b8e74d88da8a5d3f497abc73a2e9b648b30ee7b07f4cde24a5fa6b5bb4c4650744c7ecf48ccbcf6192f173941464f139c545fa5453d819e32343b2c3f64643e5221ef3a0899bccef8c89921f4d3bc4cc0c1b69ab2bf592c3)
(br 153
(k 6 9 0xc70ff3cd46c91f669adc518c94d9072dc7f8c92962e9b69d5c3bc8326cfb64835b25a6af09f4198616e83d2c3b906f310e6196e2de869b64c0c18f231237ec5d0e29446507a5b253e2964db2586cb)
(br 148
(k 7 10 0x3cc799fad31a63cc799f6a32561ede67dbf592af21e648d33250f7e9f6cb1132966b26da61a664a6d0f799f632c7dadc5999695b0c65895b4d6e7907bad9964d84d9965d9e835cacfbb2b25fae716e246876590f1367f3f425c9b3f8972ba94959f6b76987ecac5bb4c976189b27e2869bacbf59303)
(k 6 10 0x13641bcc4d88ca56f34381b69af3648b73fcf369a84799a6af0d330d0a34de64dc0c325e263a2e4f48531e46cb))))
(br 138
(br 63
(k 7 9 0x2268fb4c9597ecb18614a85285a717113968d350a3e14d97231961672f8d85fcbe2647ca12ac3a8a15fb2e46ef0b3558a16982cc97698c725d372d28626ff12f4a44dd04e232c41c9ba0b2532156cb26e97b4c5584dcb52ec320e4dd050a4bc91d449b9372911f9ea0e4dd05ab03)
(k 7 9 0x17ef31aa5f9e6ab1518b913157231571b778d316669937137fcb42cde226c28e9b90aa29779c7c2ae463fda610e8bb4c4acbf36b25e6af0d535d0635ca3b0c4d946d54b8a3214c110e4a68e28e46d55589ea6e97da50f6989f26ca32659303))
(k 6 8 0x39c52c7b91852b1dceb30f62bc97978af25c9b8b8972529b73b4c3255e15e7b1aa64a6d7e25c73a2ea6a6da6f309b4b99277885252a91214da5de6c3)))))))
(br 140
(br 123
(br 97
(k 7 12 0x12d47c4b946bd25a0899697a7d7789d27c96a5daf0b0772fd464d89f28c22d3645d1d4f8bf51a24b32ce45a5e5a12e59a6dce246a325d7b1310b22cab13a5a9566b778976b8a325c8b8983ea5ca3a468b0fab55988ecc51f2cc4bb153703)
(br 100
(k 7 9 0x14b13b2b14f0b16e48d5efb24629d1379891d16068b206918bd40d2e1423cd1e6d5787d207675a9295050b0c31d42aac2167312d85c4e7e39c4f9e71398841842d66270b0da4ebce2a27aa10ea9d13255c7646bb085919e68189ec5d231171d898a72728e8a139e7a12f3f96c4c9ec1e1617a73cfcaea15f6a3)
(br 107
(k 5 7 0x23628c51a7df72f0fba3aac4391523aaf2f4a155c8c4f88341c36a4297459764ccabc8d570b)
(br 98
(k 7 12 0xbb1771723a28e5b0b1465a942f309b29d762749751c4bc8d66e7097a1673bcd4e1e6859ce9b29cb2afa91a757642d133ec85cb5468704e92ee7598215172311345bcc9192f0b0defb51af439cbd4485e9cf4352cfa20f0b1471327e39d8283becde2172d1825ac75023ec7da069b206475254b47d7dace8e9f23691923505e62cc95a0c8b91f4ae3a9b8181cf1d41b0428e3a28e5eb328a14685aec8df6b7)
(k 6 9 0x2ec42d3623a7db9d66214af39d769912f7d87581851e3afb73a7c818ae8952967d8ea0c4ce3a9b7dadc8ea162468f12b8ebed5e1123ecf4224da4288f102a72dcfb1d81842bedceab)))))
(br 129
(br 98
(br 81
(k 6 9 0xc913229cb35ebcc5e9330b13b9b90735e46859ec51cbe1ed6a6490b4bb0ca386b649e6083998d67d9aa7c1ae859d8a3acc41b5c2f8f6a7a592945d3b475361674748df6b7)
(k 7 10 0x79ce45ab0c60a7c418b3305ce175454b96a99097598f339d4e21e8f0ce1767a9b25d862749710f4ce3a9b1164dcf56e7903db0cb7554ba2cc99c5c11e5da3a6723ae84ed661ee3e4dadc5b83dad5865d9e8479664bb0c99adc2d497619473253e4ad3347d6f4b0c32e88b1829b1ed6f3d8ea544d86b45899a7e2e12e9b2529aacdce2cc971ac4fccd8713))
(br 83
(k 6 9 0x11d0e742cfa8744c2b4739f66a39c870faab2e96f3d1565b8f320f4727ae742d0ed3276117294f4870b38e8859da8d6e4f48785b5c3cce74e8e789840af42ea7546c9)
(br 78
(br 81
(k 6 10 0x20cc92baabc8c739933f18679091a1cb7509234194726e6b64c544d86b16efb6b89f30c2827943c8d9607b4d8d63b9064924683ce593331970b)
(k 7 12 0x16ec90ba2466d43c9fa8f2927f0b0b51e4d76193665ccd0f590c221cc32dcf22dc83c5c0f661db68aaac8e3e10ec3136b719661c8c4fc1e6635e174b26e9188739da62dd0b1661327b21cb7699b5331662cc7b61ad5ae13e83c5cc342c1ec878fa672365cf48b986598c38a84566a4f89aa2e874db0e6713))
(k 7 10 0xc30e72867a4aabc6b8d760a7c9b22a9194748d96a30a3619e61aaa3156f3a386ba7e762f4354faa34f64621d173cc3c90f4bb0e3e0a59372daca1ca2a3a9512e6b9e625e3e196609ab474dcf465a8e1689))))
(br 125
(br 98
(br 94
(k 6 7 0x166a708945a7c2672fb08a72dd0f42a74514ba16c53c8441c3d0a97043cfec210e7d928b3a5c3c8c7070f69da4685cfd0aa3)
(k 7 11 0x2773f21e4fd477d051d9eca47c43abccb39cbb450f632d321f50e32ce74fcd410a9a8bb2f48d5e27d2365848d3b3373d74a2a1e998b323eb71e6962675d09f99da65e32ce7898b3cec4fb2d471d14625e167389728ce70a39fc2d0e1ec73b04aca7625c89b9e6b5b2b660a7f0b10e1f48951d1d3e20c4c8834f936c128c51acd6f2d))
(br 133
(k 7 10 0x594750973054e50c90a7f5515e65d1512ad12e3267e9188732c539cec9a2a7425c87a669fa748789790a26aa34ca309744c868abd1139c8b3a8e8a13ec141e971d10e51d8210e73a8cd30e74fb04ea1a73b50ca2a86a5b04a591f4b9cf5b14625da73f0e6698d351d1d132d)
(br 93
(k 7 10 0x17e519424b4cb4fd1c4b493b2e8e4b48fcc456aba4fe5a8943cbc579471324bd1d40a9c878fbcc252d75784d53a8765a3f230da22666274a70c1998da9914e4ea1e5e2849b5f92d9089fb549fb2487262192f344ccc3793f43c8d46e7)
(k 7 12 0x69a5c79a46af1325eacc9b10f28d6e2dc87578af2ccb728d7a658a37384d96e4fcec27daeaf035cbd5e5b89da470751af41126b51b9c325354fb2e664bcb725ecb25e2cd6ed38fa744e95e2b498c744fa767628c85274429e6895e844a7451d122250ad511242b05ce23b0f28c43abc449134ccf64b94659af4599461aa8930666e794860966b7266a294190bcc90b9c9ca6690cbe3ea7))))
(br 131
(k 6 9 0x99a7c266cb4eb9c9ea3e32d3a22651a7d8b3b1a7170cb07b519cebd62c8c1a6890eabda286f05e9f5a74719645c8c304ad99d667b0b099b2d3a5388f28616ef)
(br 133
(br 119
(k 7 12 0x65986f129687b249ea5aab18e226c95d94647d8628cc355cfc18e799da5e9fa2613a5ea7ac912f53b55e61968951a5c4386bb2c61c7e7a1bc972ac4dcccacc4c4d8b2d1d594c93ec396b04368a13e85b1e651a8496c3caba39390979f8a3a3cb44b95651af5021f4cb284ab9599f84db0ca3a3cb4df150d72f5565189ed6d4f14699d54568c74ed659723)
(k 7 14 0x5153d2729711327c27dcf3d62b049e9472266f18ec94e840a9c5392f135ec544393f4b844e7f5513d6593f89d5c61d0c61a2625d976b3789593d4b62653d96870f23ea7c9686d65a648a982750c39584b98f158986d2b5966f13d62976b227a28e5a8f17aa711e4388f4f89f28d8ecba39590bd39e2665a3f3d0bd62d1646f1))
(k 7 12 0x1969d47c27596196c39a84fc4e771514626a9f659331974761b145e83dafc9b8f8894ece70f71f23a3e856cc43d9f6768f93b73ca450a3e9d8ab1ec5f87b51b557b155393b39c30cfa9d9cf2947c4ee27154e82e9354755d42cc44d89bae8a35ec544db058af3))))))
(br 126
(br 131
(br 133
(k 7 12 0x39cc907328df6738a1a8d933b1ee51c8ca18e752e2e8f8f70876999651a7469ac6461fc28d9252da64d1ce1bca5698a31e5929d0a11e49569ac6c252c39d1f285a665c8e7b390a725da61f6819988b2466998469ac67235c2255651b268634d231aae79ec8432e461844f94644b2df6112a3738ab224ac8f250ac4a76989b4f4a327aa5ab23ea9ca8a259325)
(br 123
(k 5 6 0x1f6ab0a3495f658531495573b17e519664ed3d2769e8a198b555723)
(k 7 11 0x21cbf17ec902ccf679918cb34dcf3148448e7219723988739233dd2ca5cc49509ec8d96878fa7423aaba3864c4cab9d826d93137f890a3efb1568eb4dcea711d143317d8e759881c749e8a198c8d56638599f68f947989449193173931998e711655937313ee8e29c9726e3e7912313d45c5e729288fa56e73fc439163d9572398a85a6b1)))
(br 137
(br 152
(k 7 11 0x17e2c4ee43c8c9dcbc968d75088769bfc5097e40ca11fe77698bf1fe97a76d31aea15d8ff2fcd353cf44e89daf87db5e76176d734dff330fb34e5e10f4edad2f2a287cd5860bb7d942d51625dafde62cd5556ca8d4c598875d9975731e471f27613f2d7f8ff17651c8d3b246a16a8abc8d86f7)
(br 158
(br 80
(k 6 8 0x538694e89921c539ec9f3ecd429cbb3ea9459859b544fcf6d37f8519766d0da97648a7296bb25e8ba16d35283d90ed332e4739)
(k 7 10 0x58cb47fa16d712385b2c3d97627d661333b6a92d23f2361ad497a4626c91aee3e246bb65afc43889295ae2ae9fc2c42d3258cecee1feb329e0614b0b658c3216a5097a8c8e3ed31ee295761ac9709d5187b27d76770faa79d89d15391aec539a69da5e3e12f0b14abb2765292e1ec8791a7596c9))
(br 146
(k 6 8 0xc73dcbb9184fa8567511a61a6a3254a19184ab4d66b1051c8c5194ec9a892d1a664ceccb2f6b289)
(br 176
(k 7 13 0x45c2b9623d9871f2be5f8a51eda67dccc9d9022ce6a64c74296a242c13e7fb5cc34b967517b85994b515d87bcec8fc5cff052b5df635cc932cbd4b8a369c2d1254d1f58cb423a7d12e8153869a94fe13eb32686197a6f1a6a5206c94e863a84fb23a294e225ca53cb4d6339)
(k 7 13 0x27cc34b8c35989b2fcf69983cd2f6497e7b5384facd7607769a748558d4425c7b0f669a261612344c2c3fd662848b98e9991aec25d0ab1a8cb435cf64b81dd330b2cc6a87d649ed4e1233b9ec4cacd7626d2b193731a6c32cc2648730cc98fa5c0f677858ad8fc8d3a48cfb0bd61a5c284ee5991f4bb4d63392461627fa266626c971764ba9af345e3e34d2314f3f143648a769a24589169f88b96a5e1721)))))
(br 125
(br 133
(k 7 12 0x48c1ef2b91ab32d29e91a3e3de573912b3d8cb918d72b54a32cd34bc848fa5a3dc96a72978e8378a340d342069e8fa5c32cbda7a3e95a9451873a8d922c4a721da73f94d8427c8b4ba462c414641975aa13e7b6b9a689ac93f25d239c8959367b0a76488129da61bdae8925e6593f69a5e4355087698a329d9232e4725)
(k 6 9 0x16f3125ea71a6b12629192325e58cc56f1f099cb52558892a248fa5ea24ec9da751f2563cd7e29c8708b5fadda6b1988a721c5f9462c6768f9962dc874bcb181cc6530f))
(k 7 10 0xe72849f324aca1e2a2a3739a628d920ee63d447390e3b98f594f6470b0bf13d43c0e460954bc3d86738891cea51294485dd457e14a4ad467b238b839c9721e473d192739a72185c7c16a69cc452da661c7e0634c890bf34d4abb8b89dcc430d3b32d0398ca461c7e1e112ab43c909214f54ad309e9869796a1e534972429ea95a71f49616d7))))
(br 138
(br 131
(br 127
(k 6 8 0xab09d899564ed0b51b2417a7f598a113651cecbd89855ccc6297a3ec8616f109e9ed3a11f0b5783facc8b16951c2c8594758aad7ad3)
(br 133
(k 5 7 0x1eeab34c658a35053a32c4b8a337b169a5857a15669d1c5787d659bc4cb267af1)
(k 7 14 0x116bd1431b193031e243c3ebc68ecb14217e9e9b43c6a63493e7d658b087d42bc57a28c1e5a61e5ab3d818304879ec0d4e40c354f242af56232cf71461ee51a14791fe8e262b169a1e3dd93038eaac879920feb304e8fb593ca26cb7893d2c4589461f4bd5f9fc6a92a519630309b81bdd573b1960cb51b260615e51a7445af4659164d89b3fc0da717)))
(br 119
(br 135
(k 6 9 0x40cc328685a8c6193ecb17e9a99619681cad2dac865d0e436d14aac8654acbf3e9294e8ab18655cacbf5ed5417ecb17ebd618c3156658c34dd1e060bd55a24bf26de731)
(br 129
(k 6 8 0x295972f2dc52a870b08b28c43b2e7b230cb9781ed972f42e5a4ae46a127a28e7f28cf7968b14a66e1ef2b2c6a7ab21fcb19ccf646ab)
(k 7 13 0x22ef116655c6c61c4c2748b6189ea2d4615e5ecf5572327a06b98e73accaca32c251937130a59e8c37b946ab14a518a3a1a26979689eb2c65a5aaa86aabccb282bd9eaac32cc795a86464cc12f3fb0cb423d8655852cb48937d0c50d2da68af18e43b2c529364ccb6b32b15e30d7a0de8714337a469765cf5e30b)))
(br 137
(br 127
(br 94
(k 6 9 0x14e29f0f48cf163a2c7899225ca79d878a5a9748e16a325a509e2b31ae5189f916530fe90a252ed3)
(br 150
(k 7 12 0xd318e6b8f60c94fbdc9731c356629eb5e7612e69d853d85a8c7b84fa25ae6388d86d2da7c584dab14bacc34dae418b4cf469d84c74c8d731c4398ec95185b131546e6c94f8f729e20ec2c727a58b5d42bb1ee34d0e3258e19cf72a69face8718a9710f20d3ec71e8d331cda9b)
(k 6 8 0x449f49d1e264cf41e4d33e95111663ca5314ea142eec22e64dd55314e8325475303d9f4d569cd67aa121e648d70fe9726da703)))
(br 129
(k 6 10 0x112a569acc1fda626f3d65a5c64a9c518c934d9627ad33254e8702ce3635e7665a5e5a32c8ea6e1e14e8b32c9b64a7c9a93526a9787887a749aabe9b6984bc74aaa7592c3)
(br 123
(k 6 11 0x1aebb28e160d79da7d0b2161b516c34bcb479afc35c9b9d8bd4753b7992d294619be16f1051ced3e4f4a38586942de647c8561b24618a527454e7aa15d8c35992506f968875087f5ecf54723)
(k 7 10 0x4ec9b0f6224aaced3ecb25648d1d6592b2fd7ac301be9a9d09baccb4bdaa89fcb425e5aa50d331e5a29b2f659bec227c918a132eb287121a7aae9fa5ca79ec2c25c6f4e8a731c975e84bceca12f5e217a284bd53a2c8fa6c17a50a2c7b53cee1ef3))))
(br 107
(k 7 12 0xc314655b2c5092d3c6364b455a36bd13a588ca215129eceda614628da6215569ecec3ea7aa11422ed472d0b1558a169af64aff055acc96b0e369592d858ab4fcb308f5096623ca111e4aabc095b69bc87aba15572b91bdc7b9624ecfe4ed46918989946acf48593991cad420ff4ed13311965b9872b87861a172b15995a544ec899885b9fc53a1e56b10a52c4fe294b721c5b94eb124cf5a703)
(k 6 10 0x1231e62cc4bb0c649ec58a6c4bcf63243ca5d8605ed565ec948d0ecb818b330c78883648a191aec78a6def1f)))))
(br 142
(br 131
(br 123
(k 6 10 0xc951c2c42d464d84d9473b2065ed1df628d929f14612a79918a31515046bcc64757428a9bec1b51f23578b328cc924a9ec8d7a2d41768254646d52a29c88998b2606ab)
(k 7 12 0x1a7030ba69b9c918ab22e91b4e062ac10a3cd0557030f25e854556d581bec166ab81b4e8eb11666590f48c1ed46c98192128c31a8e9f7d90344c2656a90acccb73b14097b6d2cf67d9cf1f156156659cd9232e4628b411a63c8d3589473925612e51af4e7a1c85f70b))
(br 125
(br 152
(k 7 11 0x1ef233cc4edee9f1ee3254ee716e5e9962dcab11222d7ebd538d335d2d0aba3af5628fc3c27c3c8ca4dadd3a04d9e56e73d2d130c9328c944cbd4e09732adc5bb5d622ac4dadca3b5c4f956518ab44b25ef03)
(br 146
(k 5 9 0xc92dc2ac9f64a24859ce32ce72ae8e216cb1e4b54096ec12cc44ea323)
(k 7 12 0xbd59d3c486563b1ee3cce78999c4ba474323e47d361aab13dcb330523a786aacc7bb065609b60b151f8784dd0c3c862a06722428160a474f1ee90cae176d06d588ab7ba162770b8987ba4e6f51c96a764a4891350264c4e9a1562c53f4707995adc9ac4d66037aae56f70c529cb79789f112ab2ddef030859ee9f278f64ccb553c4d8361)))
(br 129
(br 137
(k 6 10 0x3dcc50f62634b4f89891e4bd2d86b50a8a7cc398c3c4f52e8b93125d86d318a4f535598b329d821664db1662e70f7b089b0c38f9ee9718a52dee9f08973a9e62c9)
(k 7 10 0x4790b52d2ec32cc5a898d2d9287a6c45da66492f10f61a552ecb0c35a94b4f5a642c65a96c34b8c30999eb4e5648d0f14b246a5a74f761ad4618795b94e2dc9525d62d398b5c2c53d3dd564bc2dd2e55bde5a14630cab26d63318788d9539ccf44e897628ab588ab7bcc6462dc6593161cbc958c3112ab98bdd92ef))
(br 133
(k 7 10 0x21e2469578c7c16955e46ab95b5c35e5a91923649ce182e77987b0fc9f14e6b30c4869e54d21ab91f9fa5c64d85e31311f878659bca1d1de21bcf106f61b24a1a7aab9f889862a8ccba19bc96a049fa8689b252e32ca1a9f6d1968fcf646ef)
(k 7 11 0x8bb5b0c7992d4f94b4b586b51362f5e62628b23e9b25d86bf09697ac337bc49898230d66e70a5b9cbd5994623c771326f5d8970eebb17a8b61c8c918894f89897b1713b9897a9f262e75188b0eea327c9761b2444ccb99a3e4c49dca4639ce539364c453cece794c4c2fcf62dc5fcc4c14dc7de70f)))))
(br 144
(br 131
(br 158
(k 7 10 0x42c918ff698ab48cf1112c934e16af0ff48ca1c2d5642d4611f2252f0b12eb169af409728cfaf18584fbc58acb1a66594e628699d47d9aa4615651d0c559467d858a304b9f616d31a659b5459b15fee7)
(k 7 11 0x27d8acb18ae71cf0b0d332c92a261642dee48c69c2d6210b48cff7dabc8593ecb628b148c2bd8aff42cbb4d2161f669c2d5e216d38f8505f6225e30b65ab422d3e4b897518cb28c6294f331cf1f14655bdc69a46a1855d0e9b0bb693347e623ec7ba169f16262a8e4abd))
(br 125
(br 133
(k 7 11 0x25c16d2f4f4ac10e895792b2254e4b857b5c659a697368c535c6286d225aeaf1124bb2e874d1ee9281bce6af6b857a24a525da61564fb5c52a1caaa5d96ad0a1a254e14a8b4f8e71f4ad518a794356db43993f3e881a1d552ebd25639c52b5c58a5e861367b17a56a24a539c5e9436594b4fda6970894f869d2d434b88b52b5eaa2ee7b9ce893064b2d)
(k 7 12 0x14f99cb46289f7b8f38f99647c4fb2d5a4ed230a9b5d760f649562a326c9f62bfc26d8ae79683fd3b45a9c539eea31ee1175562a5d7b1317a32c518c125d5b4f96f2d05bd6d2ebd62869adc3054e58bce3f0f))
(br 127
(br 107
(k 6 11 0x42c1133149455cae9a1565dcc458c955a2d4ab25c789661464bac5a6779ecec3c9065a92e25c25e36f7598a325da627cb155843c4c113312b53d89a94995d8d32ae172d042ac50b559a6bd)
(k 7 13 0xa32ec62a6cad048def313169a26ca72ccc534c3b94ec99ecec6a81f54ad5519a635566e7089aaa62628d50d66abdc1ce4b9ac9f9deab0b2163249735936c551859cee4bc2da627c4398e4c94a832aa3058a2c49da7ca6aca6998a6d762ec4f932c513e4cbdd672d08b539a61acc54c4a513b3587d85a5d4634c3ea5d66bd))
(br 133
(br 119
(k 7 10 0x14353c52caca1832d56a519697aaab48f9233c465a1e78a244fb1686286cb47c528d732d2eadaad344b94a27ec395875112a5a183d92e26d4b4d0c90c2949bcab52aecc5aacb452a4650ca394b2d1323555e65c8d5648c4f9561ad1f4db0428cde91a5c3ba956a24648d2ecb788cb2bc4bce49192e8da65933d)
(k 6 9 0x25e7ac90c19eb9c4b4abc8d56928529924bcb44f546e789bdc0f69765893a7e535124b85ea5a972b54b550f61bcc944865a64a39191f09964cec8b4bcf626f1))
(k 7 9 0x79bc49d97b2329a73c949d93b7889f3ccc364830d2e22d46bd918b328c52a6dcf3d05d9369f9d82fe76a326c9f9254493d52aee2e116b31ae4caec9d97aa391cb427665d34bd62a3e14d77ac44b87b538892c4ad4dc7de70f)))))
(br 146
(k 7 12 0x7b8bb1aeb13de36ff276a688929d920a358986f79187b8a30da9b5dcb44db9c28d7653b24508c7314f7968c54edce9f13d3695ab17fc4c588a139c6193ecb628f3246ad8fc3c5389f28d8a48dee15e65a1cab156f72c4628a3ced626da689f123558e76984fb1597471568f89f658d32adcf1b9e8cb2ac7ba7c518e769ac55b07)
(br 133
(k 7 12 0x2857669987574ccc728c48e7a97946cb24695a3e4fcc125c51c8e7aef0971a6873de8a99946fb0d32eeae9984ca9a892b54630ca314a9b63860cacad26eb214abb25ca30ee4db1e7259451dc49f89f26d83599e8589bcff32464a7e7b1866384db1dfe27c3aa8d928914d3f8ff3251258a5cc1182518a323c97698531dcbb0da9b63a96c313)
(k 7 13 0x23613f58ccdf6ff24614b2f45d2358852a1d235d86f32523628a34cc43a2e639826b965989173242db045894a4cb5c3eb1ea23242cd32d79eaec2cc44a8c9b98b15fe22e919fe3153ebb058b5dfeb326291b0c9889dcc62e15a3baee464ed235e88b1acbb09f98b142c42da7e76d77fa8def13))))))))))
(br 100
(br 131
(br 133
(br 120
(k 7 12 0xa7af42f45eaad13a184faf49aa64a7aacfb3d26a5e85654355a14a195e65a642ae86bd9ec541d53613e97518a18e6718739654351ceeda146752ad3919669895175561fc6d5d89751a667a15e4b8c54fb2c4bb4c3f92a1dd4a4f932bb0853f92e254793e91ea1aac5d936c717a4293b36a8ec32d026ceb217393910651a663e2bccb2642beb29caae4f0d)
(br 140
(k 6 10 0x4753b13e9da3aaca8c4fc842785795651937359f8a326d8ecd0e6285362859611e3dc4d761c69555bbc106995d86f0ee992f5461bd962669f9cd56f7)
(br 144
(br 85
(k 6 10 0x505477fcb457a5a7ed0c578f75e9962c31d2ceff969f43fe5a3fe7a92a84495fe1fa912ec7f28d4226c1d5462ecfd2ea0c5f579970d07ed961a1125da0ca3136239cd5e49d4f6593550d7afb)
(k 7 11 0xd324469906a716149485508739fd2abb10d4b5fe7d8ff44dce9b15986a5aa3a8c32ca727ce61ce734d86f25a1d5ce731dd461ce9b27ca1a5aa34a863cb51f09197d76a132c508bb65bec4cd437db9cfe990659cf670a3b0b1473d0e3a26c508bba19dc8389c5c4f8fb3d87dabca74189ed0d46bd))
(br 160
(k 6 9 0x2f44e97b251ef3d0e63edc65187f2553238e2e102a35e8b11fc2c5df4315e5e8b196a3cfb55c748b9562ec48a6d170735da645daad2a12d4cbfd462adef0d)
(k 7 11 0x3695b50d4663aa32d19afb1ce4fd567d8a37b8558f73f89b6388f3ed4681097518a3334f73f9c6c2146fb45c1126d57aad631d12a519ee668a72ac9b0eea33a82adee51d6428ceb7150c34a587d23c97899ee4ed4628c9298b130559473bb0bdd021f457a3c8b93240a8c2acfaf7a88cb34c3b906bb14e6293a5852589a7aa313e37956f75092b2ec8ea5ab6a4aa30e75d86f39d4669c5c50aad62fd)))))
(br 115
(br 93
(k 7 10 0x13b351414c68f0d0c650539485331d12b48e1a28c5198c998e92326c2989f91b1499a46d390bfc27c51a764a48469c9469a6b1b4c67a247570959293321087529353153e4cccc3f94398a8e5a1334310ed345c2558a255a72386bc49d9025089da050e3ec40a856249458ce5354f61245c3bcecbf276878c8a327c9924695a8699a044f85f4cd1e42fd)
(br 101
(k 5 7 0x26c4391d4ecc6a310e4b8835f94699a74698e68987f0ff234cd134f87ed4cd344d36c5)
(k 7 11 0x1339099aa70a76287e98e3e3144758aa78982c54e435194768ec581a6c3d9360a78ccce064844ec64908fd92ac4a0a3a4ed7e474a8afcc71f7da8c3f53a628fd588b1c7c963155e18c992828e92d4e2c4c5066cd51d31a9e3627444d4244d5ec53d87f51c98a9c8687f51e5a257414d50e2431d4c87f8bb144f6129a9328bc7d36d3)))
(br 127
(br 93
(k 7 12 0xb12a258a3cb3d04959366998af10e334ecf2114a11ed31627f5593e296c55181e8f25aa1ca598d37310c5a0892b15e22969b98cec1568f3ec51b168238c7d3ecc59093344c8ec8d3b087528d35593648c5951cb6628518a699fa8987ea3d6226462a7c9b90abc3f87f48d4649cd33f50628c7eac5561023e9fa672467f4f858c9caf90da5a46c527ed30a39c92390bf4f6a1)
(br 113
(k 6 8 0x18aa324251b4c2f54e4951d48546fb27a4c62a928a190a3a1419da8cb5c865a9b1429893da09310a398af63a27aa184896a6d2717a50b4e42ab)
(k 7 10 0x2f4af1315e95f15115a19214366613b33242c50c557a9e269b09dccca74d890ccc4ec63a1c5492a3a90b15f6a3266518fe5391d25b3328c3fc8cfd58aac98855a8cbd2bc7d8f64da7426cab5097a7f8a87dabc475f6a30fd5088bccc7f96a6c9892d0ff3d4fcfd50aad623ec5094628e532429ea82a6d6d5e7b16533a2e2c46f226a59a47b96a6d8ad3)))
(br 139
(br 120
(k 6 9 0x7f51b8c8d94657b4c899a68a93b18a58cb6668f858a7428d624fcb5c69b2b26992d5893b2632d08728e62bd71aac2747d929253b8b113134a1e3e4855e0ab4a933412c462923988c589a7e5abb)
(br 129
(k 7 10 0xe31c71b0d33f4634e88ca8c89a7dc62269f62b2c4c53a7e91538daa3352d3f5624f91511598ccce31195057e476971f12ec531a6c8e9fa4e52516217b2517e853fcc62a4b4338ff1d146069cc50ebd8aa3b591518c88726c9f98b35c6ab)
(k 7 11 0x13315e4db4c2133b9eaac988af27c6362b2c42521a18abcf6261573d698b127e66bb0989432d4d91d1572467b091364fc85965d89dc749ecb465c249699650c8556e30b12b6c54d8af12d62a3e9b699560694393e9d12e1a51d4d8489bca3a1d4651d334fb15961234fc4c8f93b50ac46a9518ec649c9134ad354ecb1a8a7b0909f89c8576fd)))
(br 145
(br 85
(k 6 9 0x10334cef0f196ccc3f91e2bddf3d11e50bf42632d0faaf789510bf212c4a17eaec5e8909629e98c9f789394b4659432177b8c778ef49e4208526303a89fc4ee62ef8e8a1143217e85ecf481c7632f7)
(br 79
(k 6 9 0x1032bcbd7da8c5e8bd7db8c869fa28c8710e24546fd44ca3890d453d3f98d8a4d489b14ef71b2c71a76494e31c64c4c578cecee21a77579213f42547d6287d9abc5964f50d3f542bb)
(br 61
(k 7 10 0xaf1a64f6327ea8c2bda62bd962631f51a745095e3f49a9fafb51ac444d4244c77d6d5e4eca110e89abd961f68197c7751b146598ee319641a5628cee639420a3989a4af32c628b13fcac4e8c551896a76c54a9dc9ab1de2bb)
(k 6 10 0x38c8db4c2f51f40df6a3232869fa18d350c71923284bf63e1fa9718c31834cc4fda9a8d8a242ef71b2c65a564c4ee1e2a31e29d3483ee4286899255e25198c4b55978cae821a6f13f562bb))))
(br 85
(k 7 10 0x2429b19617e66cc6067f206a71f6505394c45068626c9c9fdf634cef26e634781ac44ae5a34d5e3f4a39daec6592da1a762f5f6137470ce31936334ff431464c59a18c6758cee06e313b51898cec4e5fafb1513f873778fb7eb2ea624f531de4c4ff3b718a0a62ef46606f7)
(k 6 11 0x3edc6bd22a71b2c7d87b26e06254a365d1c3ee721f6e318a7d8fb718bb3edef391c719b09033dc7b9f428e067bb147bbeea238cf71eec51c67bbee821f665d1c81a9c206a37db8cbb1465dbde633b)))))))
(br 152
(br 127
(br 113
(br 142
(k 6 9 0x89a569727c50cc53b976a314d908afa9a6989a6c226427b962ab14e519365b8d326e2e2dcb13dd570314e24469c855634cfb2ad46bd)
(k 7 11 0x276b2cf4559aa1aa9727cfb9d85b9a6629b5434d0c534ee21fcd309f87b169b2d0c517d465393ebd050d067a15f34e261bc857bd9450ace7bd065a5953a28c29c79a8ce210e20c6b17d6ea342d957b1516e22f3d4d9462c5562c5211466987b2c50b3d9d81b4e2b2cf40ea6d90d35422c60709))
(br 125
(k 6 8 0x1134ec544e89da6a2a454bb4ac4ea6e1aa115634c1ad46b74e844a2ca353af44fd465890d47576e7)
(br 137
(br 105
(k 6 8 0x274478d63ba8c448ee22ca135a5c4392d4756222f0d4748bd358a13b99c5d3a9b22e2949d0d59da6d0ebb)
(k 7 11 0x30c475624f5eea31032f516a713b57e5a8695f8e9154cc99cb440e2f1d5883398f1510e6198f334e88ec0c28c44a5c43e86799eb9d4e4f54d474a68f19da3b2d0ce5392d43d7d769b17a27c97618a710353d2c4f92e53ced4611ea32769f29c4794ea15d896a064285d73a24738e7539ecad8d653a5d36c5))
(k 6 10 0x45435b1455bdc558c3629a630caba1a3c7985b98b4b2968981a9c0c581a9c81adde6618b729d562ca62a8453b9d772b17607b69b14bb5085dcadce18b672661cf4394d2e069b))))
(br 125
(br 115
(k 6 10 0x11d8ca8c65881c750d51bdc112cd41909474bf0879f8f71913f8ca2546244b5474cd4da9cb10a727c6d8c9298e891dc4f314ba19464dca61abb)
(br 121
(k 7 10 0x2669d10e6396eb10a36396ee329c8690d4e96216563c642bc357617e5887126d9b0917f19718a3a829aa742fe8f0d28e938b163b362aa10da29cfa44c8c9365bafd3a26ca366c7c2fc8ab1cb74e8bf232ab0c78ca8c51addc622c891195197f411c693a32779ec45cbd4ebd)
(br 145
(k 7 12 0x2fc5fa8c5891951b1c38d8e38c4cd9671a74b15f91932d764d44cd1f4e9767bc654687103588cb5d8b17b9c69f17e93893c65c628503589197baac1471f2163223e1948c97cbf81a8d3a40d62212a1275c6b7)
(k 7 12 0x5188797c7d3b14640c389debd538a3b2c454e39b8b1242e36385b538ef7bcec1df3351d3a5387171af53e1fcb138c1fd961fce32c607470cda397aa7147818ef9dbdd562ad1f13e5393abd1a624556519151ef2945cec3189b2ae062757a0f294a74818c6b109b81a9c97a42e39d9ec81a3e1c64ec0c484f728e765ec54f247c4d93a4ed47039497d6f1d))))
(br 129
(br 142
(br 85
(k 6 9 0xf728e7bc347bb2c0da42d1d624a4b10859da25eeef1173f96e0c63fc5cb75f8812459a12eb74649dbbdee1de850a7699b562e3)
(k 7 11 0xa71192fd4651d3626c62a3285162629c52ec30bf4e8bf5189728dc62c4c52149d4dadc539461ec89b1536e718a53826c7b53b9c7b94e43d369f8989f18a589ee2c536b77789f146698a35f85184d1647db4d9d2eb771cec539ce14f133bca3b2c53b8d3e3bcbf17e4ed46e35baf48f8f72757e0d6a31ee8b2ae9b898b12fc4b946b727c9b718bf18a52b0c71a7d9717))
(br 134
(k 6 10 0x314e70a326dce28c9b388a714e39d46772fc62a6e4b2917e4a5471465f9365bccd3a28c51936b7628a083dd2dcf2912b43947471de698771ed8b2f5387718aa09cea70835bafdeef3)
(k 7 12 0x274a7899df2917e6996e8bc7c45eda3bd1fae8b729c655eb144e8da66b8c6584fa832d10faca74215564f855add7e1cc5f16e874ed46bd335c679c544cd294e8a3628a313ac32ba5faadee23e32c9b99a7430d4627e26c503190e9d336824fb8c10ae35595d65bde2e07b53d745faf46196e4cd0e29d467b86198d7e9d7984b94648ca4f714e4db15cf19)))
(br 123
(br 134
(k 6 9 0x4ad13037aec6aaae2ea114a5587749c5fbbc218a337b141be8699c662ecb0539432b5d8a30c5a9a843ba4ea565b9c9c845d94e26a8a72dca312f53aedcef3)
(k 7 11 0x4ec64cb0cd9793b3148f89127455a1676b78e834a8ccb28428e5b3925a8f8cd50b548e957af957276a396a162e244851b442a74cd79b8c196c5738e71e765918abc8e5a1975f3cc4b93e51c8e9a24628e2f2d0ef6193e1472d8b9e74d788284cb9e8c327e5b170a19ebcc658cb51b9e323ce2a0cbafb0c22cbbab95765c5ce709f5d986ef0cb4b86f5194e4ece74fb163b13))
(br 121
(br 134
(k 6 11 0x26c3d936b2ccc5062a4ac8b9e92b48445a2695c5436c6c5f94733b2a9c0e3652b8ef3daec1ed765396e2dd2a22d0e1dc9b44d1751b144b94643e521229b122a76282265ea726d76e7)
(br 132
(br 113
(k 7 11 0x3dafcb71aa9b1aa8ba8c368fa1f5179e99aab066a5ca32449d3d91348d62335aa1461b52eb113651b550b3b17e66a26938bf3364622ea313abf156cda0889a8cbf156cd3d8428e22148b36d944098e3bcb736d3562a1)
(k 7 11 0x29c5093abb13d508a35eb1426d6227aa32f58a4f44d67aa6a84e71464bd16454c53daf54e29cc70a72b962274f6a15dc4c4a44b94217e7b26e775b17e53543475893d284bd5393b5d8b72ec5ea9d8aef))
(k 6 9 0xbd2744db145097a73a9c5193617a8b0a122abd459ed4f130d5538b190bbc5188cafcef3d8c52fd371f1163bd5630c7b4d93d2ba9ec646ac554226e3e0792748b3da9c45a8c77aad7ae3)))
(k 7 10 0xc50c58ba46a121e48d17999175d848d174b8914fcf58acb1625d9c634ccb2ec8f99647ccb4bb8cae34cc327ae362858956d330c4f58acb09f2ae7625e3e13e6b22cab5081c4914fcf596e336c247191347c8f90ae38b9ce177170958eec591b2c45d8ae786862a8cab1cec311230c9f4e877a742f5134fb164673b2c2269f6589f5e95610e971969f10eab918a6aac9b1164f96b51956bd8bb8e1ef1))))))
(br 138
(br 120
(br 134
(k 5 9 0x85d64505e71f1173ce9a4485b9a64dbcc4cc2cea3cc45d367da16a34eabc5665626616cb)
(br 125
(k 6 10 0x3cc58a144fb2c6590f28d414d50a2fca31ee692bccba68a32dd1315e9dbcc5195eff92a7450d3765a3e14d35c85519dc745193e28dc69585fd04939ecff14390c2eaabd)
(br 113
(k 7 9 0x45c62af427e46cb47c79a2e8e99648d178fc240fe51d463e16e6b47c42a3f2310a22d7a8fbce7a17a65d34a327d8af70955598e4752d4b94e17b5589850d2d5656e08e35aad2e85157359965ea667b0b)
(k 7 12 0x10922e6584dd05e71f0871ec9fa6a4a9e92525eaccf4146c526d0a57d3429d8abd798a88a730ca325abba6b14a8847dde9ad31254e8a331e5a9b7f87fa6cd38e825c99968535ed543dc974284bd0e3aaccf61713))))
(br 125
(br 144
(k 7 12 0x3dc5bbccff127798897fd544c83f8eac79189b7f9e653449ee6751e63fcf39c8891e7194c9b55e65c34215564c9961ec2dd0a79296771d0b721c8951a3e1fc69bfc4cc2cf3508a11368114ea6a4a891128ca655ecd0c54c89396e851c6c722638ca793bcc53e870b04fb8cceffaa941112ff42e4abd)
(br 160
(k 7 12 0x3cece7ba74658f79dc747b887518a371af428cb1a79c62dd7e28c3295eb11e6bf4e851b8c5b9e6bf5e8f326636abd031e685af59b550d60ffb9d9e9a5f893afd7a47d031c6bd15e4fe765ea067b66c944ecf7142f35753a2129d93b79ab2a3085245e6bf246f75e8ab28cb713ac70c79d8915ec2d9b190872dcc79192357a063cd238c88733466abd034d85bc8d7f0d)
(br 168
(k 7 11 0x256729ddb48e827abccb1e691a16a15187b11d4898e6b898b73cd1d5f9430a357d55252fd629d0c728cbf217259492528e9dbcc899ef0b8caf43f98e48d46929471fc9fa6ea331cf648d1f1428fa8c8f8f342d42c79c863c2e32cd)
(k 7 10 0xbd29a6ac344f9e65661719123a685fdb66a50d3f19b478c8c52169d2170d1465598e7f9e6156a7132c785b3672a126a9282fe474dc085bbcc3cd3ba1a748fa071d23e21ca731d255086d4cc3fece9fa8d5ecd9ca52b1))))
(br 121
(br 134
(k 7 11 0x146488a728cdb4111f29c66a6c4dafe820994494e6d17e539367590abc29ea713a53a6cbfa0c0c8c869a324d9ec106a7628a769cbca7ab30b0ead59c9139091731c55d03a7a9c20cdb1f09d438f64ba6c5bafe82a1)
(br 113
(k 7 10 0x4f49ed444d67b212a2908b726c63a5ca0a32a334ceca8a421b4cd276831f10a4a90b4d44cd042de42a0d34da42c42c644f69b410519bc876296f394e89ca827118e44d2f0b12e9b66a846394631c63a2c8fa8d42272a125e9dd46322dc50aac8ca8c5192f50d16a790820546991195192555a445598e1ef2753a2e82bd)
(k 7 12 0x837bd04284da0a75190f350afa092228c871ad437d4e8f728d7a0c6853542dc63428e26d06340e8247d0361a749d92b41885558f6bd5fc6447c428eaaf2844e51942d424e56218d0b909b67a2fd0f31c91136b107b26e7225e85df5358ca853a47c5197e4da84ab94690abd9a4e46394e5197f512b24e5420f6bf25e9da8c6ba8c64579465f90b53c857b13)))
(br 127
(br 113
(k 7 11 0xd366a7a0aba19bc9b9ca845b93626e6b284fe1ac359c437a85462f4cd17b25948cd1433d84d449ea4a35525968cd19b258189d13b37b3413c9f3f8f63686d359174bcf543410316773d4290b15627cab35d544f946c55e92734cbd0d3a697b1329a6a99a42cd32166b368d54bcf54321)
(k 7 10 0xd340c34d0b57941425428f21681a9c84a5242c43c0c99cf682594af42e429b13b518a71bcb131e162c5a614663cb48eac43a93aa14d8b10bdc2d4428d0a63847a15634f15e96a1a546069b9495514d5db144392ed30af86a6e4313))
(br 123
(k 7 16 0x246bb30c5062ecb252316462433d85c4c48d4290891a845bace0359fc8b5e99717a192314ad5508619467f276b78fd0449e2e91c867a4842745e9c45ea667b4162b8c81903949418b858d32a7d06170d226285c64f4bd42a3e29c2169ecb143b2ab294c4e1719)
(k 7 12 0x13b4123a45c65c8e1226c92afe831f142276a32169d2f51d2168b92594b36a22f4cd47c5e93a13e4326d1f66c9682e344c9c850d36d59490b14f85a6c2ddaabfa0c3466a1a47c4389ad6546cb23e29f412dcc34eafe4625c71adc4a52e659c650d5953a8c1c49953b361719))))))
(br 145
(br 140
(br 123
(k 7 11 0x23f41284439564c9e67d0e7284868fb34558ab28c868f94139de6bd14262a3e215f75d0a124421546bd89cf41f6559755e50a3e30cbb3edce3eca32ad7a11655a444ad13629f72126e5fa3e2ae567d92b89d447d88b5189f5d87d1b556a1b2bf47d91338d2b10afb0c32eca34cc7ea31d)
(br 125
(br 68
(k 6 7 0x3f471156910fdb2c84578ab5e8bb28dcef317e5788751c7c0f6914e890af53e139a3a7ee747d46c7)
(br 78
(k 7 10 0x66d1c5950e7396e6b03db1d9a21d7f412ba9a8e70e75514f73cd6e242c3ab9c28dcf29476a249cc739cb725e32dce872f84f9ce9adc428d3341368af3351304fb9cd62074731cbea33da443a96e28cb73d9414d47ed94a2a66518be22cc728d750ea1)
(k 7 11 0x146e714645adc0fa4ac743ebf6a24345fbf5422651d49ce7146c72f863d05291d47e8eaa136aec5b9564f95d2f4cd50b8c2849122d6e21c3590ea1578aaa826d0913d8fd36c25354f88f8912868e8706d4893e81add46c5)))
(br 129
(k 6 9 0x28ccd05f99aaf122476a266a8e3e89122122cb12232e66bfaa891868bf32d0b5084396ea333451986658cb30dfabf8fa74476a21071f13e50b2d46c5)
(br 126
(br 93
(k 6 11 0x44c44ccb6291e5963e22e73a648b9ce9d2269f3588151895a757f510cb4f8c5ac9aa1f50d1cec5b2c8431c4f9465fb9ecaa1)
(k 7 10 0x2fc57b4ccb2a2a306b2fc47a3e876594b07b5786b73bcca59e652d97331a6618876597e45d471f48844ca33d90f6550a744591357889a3c771ac89a5da610f1f618f30d6909431347d461ec9f28e99a3e871134fa048989d25c9f43947512264389f45ee2a10a12053e73ab2b2c8596c5))
(k 6 8 0x11f1562ad2e2f4a147d6e142e363c2c5f93a2bca316e51af58a5749d17eaea85c60e7489429d15e51b148faee1af3)))))
(br 134
(br 120
(k 7 11 0x1ce3b8cb69aec3cca30eea38d6912255e24a57b4cbb3cdce0bb755347392e43cac4f54b535de739dd96c51965796e28dce174a33b98e558579ce890d665946774cc2ca292b4f4698c51330b51895294875d9de831f)
(br 144
(k 6 9 0x9ea6495a9f2915e518fd558772bce71cec74ca2431df62dcaf779d49387398efb859a61325f1968b0bf368fa9ea85fabb12d898bb958b72bccb39df61a6a12bccb778971129f28c9906da6a85fac5)
(k 7 10 0x992269723ea32964b946770f3296fd73a3f4f2fc4fd337999631c35bcdce4acbf818ef17e51bf5038fa445fa3e508772fca15d87dabd03296772858b0911f2fcfb5b92b32d1f6986383bc0e4a751de8f88fbbe7a958ef40cee99858c73cd0b34d7652d2b0996192f52c8ecf596ef3ec478ee5b887578fb47c7751bcd8b41)))
(br 146
(br 120
(k 5 7 0x18a47c4fb161ecb08547e12e327665a3efb073cf48bd358b13)
(k 7 12 0x18a1ec774ec4c32dfa7da067f85d942225465cd5747c774ebf627510a32269d7eac432e7a18a35902cb3ed465f844a9ea30e730d3abfa88fb58ca428cb1162ab2067b7dd0444d3a44d8a718cd3ec750bf7d90b65a7465887958eec538ea20ab2be565fbec3bb8d62227511f6b11963f626771f61968f19677a8cac3f562bf1564f8b14eb8cf709))
(br 158
(br 126
(k 7 9 0x1632919687a3e22cab4ed1f58a7232d3b90bbc1dd4a5799609d3bdc63e1ac7714a57a2d6228c5966e8b27c519a645d76775083588727d42f71422bcd6b10fa3586727c7750aec1ed3e32d2ea6887b2b164313)
(k 7 11 0x8dd04f73fc25e161ad8a798594ef0b14d56cd6c57b8f712e1564faf6aa17a9927c976287b1a69750bfdc606b17d5e65c2ddf21139264618973dcb755bbc50d1f4b56e4e48523e994bb8e1612165bbc3cb8e1e21697216e717a77bdc2737151cb4858af28c97a189f10a975954d62c8626f1))
(br 170
(br 132
(k 7 12 0x775897efd05fac50b1518ba4e63aeca7acac57ec4c21d8a2bc8758a3e2ecc52a29d3344892a32ac44e98a0a6a32ad626d2969e23e57ac458b365639d4114abb15e73ac57efb14d908a1668b74ec629215ba85e647df6e3)
(k 6 9 0xab1c72d334bd14d628bd858a699aa14b44f956bd71bfc738cba68e7668b738c1c6855b98f0b5ebec4bcb18f92b176770773d90b2ee56a12563bac62629efb2b65d87785c4e42fd))
(br 182
(k 7 11 0x4ddff2109990a1ef10ab9a8ff50997092061630b256f7a08f728695ac5fa25b0b78871c3c2644296eaba1c2e42ef20608151d4495a843d93b44a56b17e9e21942ecc395a3c28e067e9dc81887958fd5fb2ce384c7c1c71f2c438e727b8f781d047bbc63a31416e7397e860991d5065193ee7a7c2e424e45bc7c2de5615e4fb9ca0ade9f0b13e439395056ec527e8fb8c23eb731e565f91f719ee12fb)
(k 5 8 0x424a09e24a5faef1397e9418e87eac612fb0894acb1285fa3ecfd84845d4f51cb5e313)))))))
(br 82
(br 134
(br 120
(k 6 9 0x31c9cc5d3645c4bd8651a64ef0b077936bb136d38b8a327317146998593979c7c2ec899e69b25644936d38f8c32edee29f41273170954d946992429cbce16e7)
(br 144
(k 7 9 0xf30a2bce3e3ccd373a9c778fd285fe1a71f798fd3cdcebb18639ccb939de39c89bfc22cbb509cef37ebdc44cef1df1f32e521fa6aa84cb5584ba84e77989b47c50497cb5867707f5d946e732c1fcc23aa85330b)
(k 7 10 0x1fe79cf43ce7abb1a62167f9e6a71fe79aec5599622c835dbde7b390659dc9ca9a9b3c87fb4cef438ef5f90b23e819965f88b3bbbdee34c7faecf705d956f74cc2d4218f2945c1dd46751f6818e769a9c958e77d9debb097659860eb0b51861a86835dbdce341)))
(br 125
(k 7 11 0x1131424ed630b4a4184b1a085fb8cf74ed1f78865a77692c53911f58d043dce35ebc6c31d14e2eca64d9c64a51f38d0e21671c752947d464bd411c71d13b38ca57e1968fd3447de239d629daac2429dfe29cf75e8e77e93b4ccf78e8ef8587e8f377c2eda32ce72f6ab21)
(br 119
(br 132
(k 6 10 0xbd32cc238ca48ba528eb8c8ec2c719a625586255971f06d1c61b56317a691f3c53b5510a8f8e32ed9645d670ef4323d1f0bb65a3e71a087732c85c7e424ec6988f61c7d633d)
(k 7 11 0x2868fc0c9e9630b216b090b40d6232cbb0c334e3e81ac5fb2907bd842ec44b1ec31385871c3ca1ac30b8ebc423f3d8785d9974347d3d08b47e7b137e850a3e2eccb2ae872d227550fa8f831d164b9568511299a1db46588532eaa2ad2d4eccba18c38fcf61721))
(br 113
(k 6 9 0x8fc0c44d3d50ea258a82ff11347d438591350c85c7e3af11e61f4a1c751f7885f8f3588f389a3f4d0c258889c2d1f78a76aa10a712c41b56285a84939279d87f1772750bfe7b09)
(br 137
(br 120
(k 5 9 0x11f42c55616a6c847b8892861321be2e9b0a3449deef6185cb45de171d)
(k 7 10 0x3dd612c432d1e8f9422247732ca13e88f32d1f1e61a6a72ee5ea19ebf40c3512c5fe81ca41cea718ebb798bb42dfa42c539773d38879a9c7eaed4222e045a9d426d79cf5630910b5e90b7f82867796c2dee50c30cc27d7e82ee5a25abb69a16ffaa8a72845db4d0b1625d88fa6d4e14e9785bcc1dc6594e9785bdc4ba865c63e2169750bf67b21))
(k 5 8 0x7b93a28d120bf3ec5d0bb0884c5d0b9e8e742e42fd))))))
(br 75
(br 134
(br 133
(br 159
(k 6 8 0x11f40c1dd8a44a8c78c5c2265a50606ab11f78839eb2899092ba0bcc389aa0d569abce74b6423fd2b53ca7a56b2a668329)
(k 7 10 0x14f4ac7993a62a8422f2b9c94f4f479cad33412266582ea665644ccb39e72f1089578fd658a5a87137994f0ba3ecf4c515e73a25332114b899579584885d26643131778182ea6eaeffa187baac26e727eb9e9f2925a47c79a86720bb1b1e73912d7b8a373a668205d0ba9995d1444d332d25a5bce5e230d131de5796765aac3b84c9dcaf2854e47d12f39088fd2c4bccda0ce52d1de89a9e7fc86535b))
(br 123
(k 6 8 0x46c8b89b0c21c992ae820da8b2ad2b94c0c5591918aa1987418b917226770734c90e89cadcecb282949291428f9cf217e8a0cad6e12b73d1632f3)
(k 7 10 0x39c176561fa7b5092f4adcef320617ef31e6e71e6738a34c9563dc0d4f2925e8e9293c5ce226fd3c62e0f74d252516b6a6a24a09e29d79c7c818cb34c8da26f111394c0dce1ce61b2cd3273131a6ef1a689bc62e1a7411a68989b4ae072912d89c85fec5)))
(br 140
(br 159
(k 6 11 0x1568986f1ecb725aab71c2c47d176984ee3ac589bf42546b28e3aa38a73165223ac3062b0e97178f855c5c2fc952449d956a3a8c75c64ec44aac2cf1d71a8e17031136195644cab30e16f7)
(k 7 10 0x50b8c55a264ec486767d226a171c2c4f54e4e9c61dc9a87b9d84e9ed42e384889a745153589af471a1e9784cc4e2e1addf3d85bcc7991f1e6a14e83ba528fbcd4e34c32d871762bf47992b51496c4e2e2f52b25e1351390cf45198689cb616f7))
(br 137
(br 120
(k 6 9 0x5340f3979f48fd96173d29a3cc6998aff2864ec9ddc4fb0b9ec848b8f77f83d9618b97a225335b85cb439d4e8f9c67b8358abcf4fb3b4fe171d)
(br 144
(br 158
(k 7 10 0x42c38cba509a64b4619a64c9f6161e4851c6995358aff11f2148f975367793f1f42e9714cc5e16f30fa26542778ff42c85d944ca731d5358af718a7b89b58835b14f729dfe3dca70a14ecdab17989d97479933654d616fd)
(k 7 9 0xb17e9e71f0d37fb8c9a97a8e89d97b4b7e89fbfcef96c2c1073f969de17a3ea2cc321629c6b9da8c85b2dfaf715b1871f7e8a72b71f38de634c53ab6c518a4b5a6e37f8992f44cbbc3d8895ebcc26e7e298f3264bdadbf61755))
(br 132
(k 6 10 0x3bc65bf47e8fd9eac47ea7ac538ce71c64bd394f413e65c5eab357ec2c0a13d9ce1ec8b97cf54e3bc4fd179ccf5621cf3909b3365255d3f95d5497a2e9fcf61621658cec9c95b9aa85c6f3)
(k 7 12 0x389ef3d27ab11c67b9174ee176122e13755798ff475ee22d3b162a11a69d04d40af4699f456ea227542276799b563558590b45d2f23f4d1624e8fa8b1e634ca797a867a2569ec5c4ed621c46d50c2d8afd0859c7617f829d84ef7b8a59ac7d3160729))))
(br 113
(br 132
(k 7 10 0xcb46ca6c851d19b2911746d423c4ff46e76243176592981cdc90aba2c4bf4e93f32c18ab1b4c0e3a23a2c6ab3b22e7f96579a859b2b143858a1c2e523ce562425d8b8ff45c8ba9a42c95d96d2859d84cc8442e428da56f350895c2c157431e2909f616504428ba4cc84918bbbd973d21645e061371778a9b1f)
(k 7 11 0x2153f53447de62772d05d0ba7d4ca773d0aac7d9a4ee7af329e9d955668b0cee5a354659754f0f21e6d33b9ebbe164ac2848ba9ab69da1e4b42e9327d356173d7fc844fc95858c7d3d9fbc6164adfe147b08b14fe832b47e071d))
(k 7 13 0x45dfac309586f4dc5dfad30b1619a65192925e58947392ab21ad8d378c2c8e91d84a53031ee42c315466998629709adc5dfa81b2c1ef176593d1629ca431f13d47cc58bc25a623b298184863efd13a4ed6217aa727657ac67b097984f53fa0853d3b9ea7f1d788cd10f65cf6124b4af11d17532cb909cca092947613031556682eabd3b9e9610cdaacac4297a45d5f3d84bce16ef)))))
(br 68
(br 159
(br 120
(k 6 10 0x495e68ec4c18b4d14d57a77251371d1a64ccc74dcb626ff0ef9e85793e4dc4c55bbc55b8e5a2ad13156e38ec2c85a9a3cc90c2ce7b49173cc3a9570b23e85c76730d)
(br 144
(k 7 12 0x136538a755c2c17ae3aa91f0a326547579cf0b86bcc5da3a798e73ce1a1572d39e16f71e60bf0d8580d31f2b6c54dc5d0b15e4d91f4ed46f389bf45d9a65390bb3869aeca742eaa2bca320c57a6d8a34c7d25a216ab5ed5427ca39697ac57191326ca70c395a16e72264a5372d86bfc534bb89a1a2f462c35fe2bc31ca79dbf453c3453af61627ca70bd3ce16cd27685bf485857a64a726ca394c35cefb)
(br 140
(k 7 11 0x28e07170f796c2c3692f1ef170bd334e30b9c873a2f033ec73bf50b30d8445c53cee2642dee13642d5e4ed144e95e2ad0b3317efd11d38a8e06276e70bda2c2df7511ee2ae063f42fd87038b90309b28e521faa39dbedce15ba2ca48193d42d649edc45ea062f5f75117aa2d861691)
(k 6 11 0x1131fe81ac43ee1614f3b8984d94e1ad3a26cfb34d5e4ed4713a883ed466d1e66988bc7d1351b1562fd4345460626ca33bc28cab85bedfa1cef34bcab40e1b29))))
(br 173
(br 120
(k 7 10 0x1fe2771385cf444e2e314fb7fd3487a2e13a55e9b137fc94b09ce34ca338c3dd56ef0c74d8b3cec1d6c31751873ced3e2bc238eea313651b1d331385cb428ca726e7225b134c9565162e22e42d2f45ceeaf7992f49485ce5cf0d)
(br 144
(k 7 11 0x4f986832fcab19626e26fd0a7419a655889a1a832adee25ae31321de96c30fa86aadde1c6ab27cf724e8f97aa709f5eb1df70b0fb14d8fc345e92957c2e8a2f43ed6255d1785abc9cc7e2609b29cfbb2bf47dabe58c4d0f15e1cc7d9ed4f0b9dbcc34cfa15e9b34eaa2bd8a314558ab5ed55c629aaf1a6bd7d90b10cd326c4dbce1aff)
(br 140
(k 7 11 0x276fb19669a767b9291473b7db9c27a28cc32156196c4dee32c65b9c6aaadfb17102489f6514559472d7bc2c1edfa276fd17a4e61b7140887a743bcf44a52f8f9ce9dbf44a5fa5e9c429cc72ecaf1aaa37ea06a227457956bd07b878af1de173d4342be5e7395628eaf146c528b1f3dbf522f3)
(k 6 9 0x3ec858d37f88314e63bede71311357a3e7f91f7984dbfcf373c3473a1e1fe52e164cde6af186639367d90f79b9ee21e6ef47cfb1e665c5c8f840a9c51b9cc77dc2c43c35fb29))))
(k 7 16 0x89bfcfb13d8b8b18f85d9464d9a64f6ef173fcf34bc34e2e16de6b189bf41a7173ce3f0d0ab7d8e33ecc57f8b143cfb22e79c7dfa3fcf347e1b291fa8690d7d832e868fa26fd8b828c9b8fc3c26ca7a1a3f13226879270f697a9e3efb0bb44d5f0d798699ac4f95e4db14aa9134ad8ae34342bccefb7fc8438e1e7d84da4b13799138b8d32a290a5ac53edfe45c958c597bce1af1)))
(br 61
(br 159
(br 134
(k 7 11 0x129284799f63ce3f411cef10ff898e77d87fa3f414a606a70d34adfe7983bbcddebb1291f695d0444cd350a5b217f8a12bc57cac9b25628ab2777984db0c4db4d03136fb136f373b141cea73be422ade207590a82994a4f33b8bb066b9d5ef314eab9591f3bcfb8c866aacf3091628614e8ef66ca45083bb36823ccff3ece790913789d5370b)
(br 140
(k 6 9 0x89848aadc70b18a69a26fd0ab8585b8832ad4629d9b0b719671470b39d8b0302853a6697aa7146718a35eb1e16136c515e4da74668cd4ea9c2f4754a54e2849aa52514ea8dcefb)
(br 137
(k 7 11 0x5086d11e3ba756214657bcd0b628ff42d4efd0a714eef3ee1628caf38cbb17657c2de62ec9da3a69b8c4c8eb0b16743b1457942a77fc841a6b12eca70a792a5ac57f91d1372d23aa785bc44bc4bd5ec513a9eaec1de762fd42e37985dd554b49c978bb38cfa6aa9e1709)
(k 7 12 0xf142434ca385bf484c0c8190318a2be7af38490327a84bce16ef1562dca74748eaadde25b3d47de225b3d475fe819251fe7993d24a2de5693d5556851277985967aa6c85fea11e31f11db3853cad2566c0e12e310b94a4a13e4da56334bd71c2e424945389b2c47ea9e4b2907ea8dcf1f14679b141471f4da570b18e5f99a534cd90b8e12fb))))
(br 127
(k 6 8 0x3cd3705398af350cac9494e4344354257c858afb25234d76242fd53896bc44394f2162c4c89a56226a12572d90893a849ea4292cee12e3)
(k 7 11 0xfb09d8689ea3f0912a4ec35de44dfa16ef14a42757aa715eb1226c51614acbf97c7c8fb8df71d08fa9e422267d8a153889a85c629e3f218784085b5884da56c54f5424f450aeca790c4dfa2bc4dac44e942a72ec94857ac67aef12794bec26cef49e7650b8e124ad330a71dd8b2f1de4e97662a8450a52a08a790c7e1af3)))
(br 140
(k 7 10 0x2ece31fa819f72908327c53aae071d18a558c5698e37b86b1293ddc6ab81c5c5057669a0612c5398c3149da0a6a94a0c318b8ced350c7414e93b94a8df6e71c6156e3668c5106a7106e35188344c89a8cab7b87ba0671aadde33451c7c2054f3b08123d4638c834f956bd040a9c9f419290d67551b9df70b)
(br 134
(k 7 12 0x85d64315fe2ae172115729236949ee39cf38f88323e17410ff42c41bcd095086b156ef1ee5da16831cea7908e778cf43dd561ad0e2441e2c37395e9d16ea1418bb42cf330c859eeab4788588773aec73b4cab53cac253030b735bcc3aa529094fa0c2d4613a4b3cc90a8294c2da6122a3146f709151b158648485d04ef142f313a4fbc576771462ad4e4a461bc5414e976bf)
(br 113
(k 7 11 0x23f412161625a67b0b8ebc4629f62ac1bd56ef13e2648555bc453bee162aaab0ab9ea56b70b729d06559f70b156d306f5193ec57fc84509033fc41c2d4e227034f841c2c8fbed46334a10b2d54fb90a5222f579ea155709)
(k 7 13 0x1a661890c2d46fd18709055c76068486f30c3292d556562148f4b67aab85bbc13ac3043a9e763cd3d42d42a37e91d788629ef17162618bb698a7176519873d62bfc7b976f30bb162aa8f745d2d9ea8cee538a32bc9f29d070b9091723e62b0c28d8af303bd553d518a741c2e13132264ae161570b9491318aff146256e7578834f89920441cad4f0b90885abc9f256a7216ab2429490b8fa8e12fb))))))))))))
(br 106
(br 128
(br 115
(br 126
(br 105
(k 6 9 0x2772b044c2e564a53b8fd6c4da56538b713b58a6c518a158a9e3f3f0b19584dcee3f3123e43e5243d1f9dacc90a2e1e450ac495a1e6b07)
(br 133
(k 6 8 0x22e4ee425a4b794a6c4853683a5624f3d4852aab2d24860ebb0a79b45b9de5225ca50774b94b4f9084a5353bd6c1b54e44cfe3ea3)
(k 7 12 0x16f2921e485294d479464b525e3f3b1312963e5f5198389526c6f22e41e76814d443a6a8b843ad676a595aec86a522ac9b8b93b13b599ae33031660b51e4bea396f29868bb18c9aa52832b63193b9fa8c2267694ace3e12f590d653a8c5f9472dd472917618c53cfd4659cbe32fb)))
(br 134
(k 7 13 0x94a2e54dfe9b24e2dc90a6dfeb312959898c5d294dc4c978b794c0c14e5d9b4912dca5bfe5697850ca340cb3a3a6cb794894aec1e56ab393bec81a568f9132de5244e2e7fb4c5188fce4a1a57214b85650e8994739157215293d2b3214a67f0b)
(br 86
(k 7 11 0x972dc41863294977da0641ca589a6c8c8419b6161f73f294494ff0781aac9aa864da324649acc49da6aa58991313531c7c4b913197d9171dc3ba7a892327d88cd163f3f23ea585a8c26e86465257d9358f92742d1944840a831f45e62287172831f52841d0c8fa6a4d4c73383aec47d2e14626d631f9f90f2771f27b1713b5196b13988bb26c4dac49ea643caae0ed3)
(br 158
(br 62
(k 6 8 0x4650711e8392b0b0a7858a589a8c95a0ebb0b7879198189f2642d4ea9d98e26b326229d124ad2e29cbb0baab8384cced66d3)
(k 7 10 0x22e45e0f0315f130778589da9626a306b8c88f41e16ab0a58ba164cc52d0e0ebb1364c6568984bac42ee62872ae0ed3095a76d38793b1d46b89acc5a88341e1641e0614b130973bc2d460d7192323fc1c4b8a541cb30b5584dcaca1c1c41cb30b5d8558d647a249722644d2a45d133126247c1da60d32dca787cac0af1941e77032524a4ea9dc4d665d))
(k 7 10 0x2dcbb2cc4fa6a7903fcd50b559195d9072b32b69a1cf721e85a2e276d32730b10e9dcd63e276b34fc9da2e3b9667dd6e32a324a44e6221ca3167139a87daec89ace4e40c28e3efb5b859a570f0959dc7c95c5c4ed3559c4da75d)))))
(br 129
(br 133
(k 6 9 0x1acab30c3aa6cd72569487193b95cf438cd79eca54a4d45bcf5830f27a21cb70ea25dc6a32b2334daab9f82dd2b3d3358319147958b711943cac5b8b14bb8e7ed3)
(br 139
(k 7 11 0x896b97e71a8c71b4c6185bb8da71b0bf34e2a6b1a67e96e528b76090f16e9aafc71b4e2a4945f93f3583a2c20c978c843cd4a55a91324b0730da611283a2acd163350fe7ea94b75fa6c4495a8c94b335365051520c52a7a66a6e6e4f519182b74d47ea957e1ee7d286ad0c1283159dcf460b35c6233454f52517ea5cd60eab)
(br 151
(k 6 9 0x26a22a8b778a57eafc43dfa778ef1c6fd7da8c5991b5a8e3879f69f0773bc6b1324bacd6a2957ec3083256b387861c6c51cec8b5f841a94c12cdf6b7)
(k 7 13 0x3f4d3136779a7471366997535136c11473ddf6b3cfc5fa949f9ee3f4d32ce59d8259a7f3b136779a67e8978c976b225d379a871a5c7e93b77a1cf7528fb1c70f09b7ea7a66c644dc342328796b3b9ea1a26d9ab3a3aac55d372b89ba5eee156c19a8c10f2b3a38f71ee972d47e9e426cfe44afd4ac310d559a60ca912148b4b8916093d3f50d5289b12eb13347dad69da8d66b7))))
(br 143
(br 133
(k 7 11 0x1bcbb102529299fa8c4b94a60b0c4fd462ecc31121b4819fa8d5a27ea366c64a293b4d49da6b4d3b895d35870f0bb3984ae9a3367ea728ab7418a714e571bc0b5439b68aef51bec51858cd5474b96e22e95d1c484db350329b4ad9a92b45e72811394ad2eb7a685391951a04578755192e6f1123ba327b2de7e4d60ed3)
(br 139
(k 7 10 0x5a97e9b102378a326c81264a55a84cd134da1c9aa324da04aa831cce82a55faec4acbb12e60a629b1764da956a12f2b26636a6d7ec312e4ed134c93b12f2b2ed0228a9712e2c55f2b2ec66a5689844cfd07a5a6cde264a32628aa6c976184bcad6ed3)
(k 7 10 0x5faec3f5f6a30975988314a778c6a32cdf60c61fcfd42a5c3ba45a6b71464ae6a46cef4acb3a38ad5b8894acb5256bf52b0c15b454cd6e1de31bed4609998df7354644c4a57dbf5763ed66146528774c92eb52fd872f)))
(br 87
(br 105
(k 7 10 0x2ad13226272959ad2e17f3b8a89b266ab2ee0f1712145c2ee4307a59079984fe9b2114d41e96adcd62622b1322ae32ce76ff1170cd21cb116ea39aed32b4b88ccac90a6a8c8773dc4c2426daab8e7e21c8ca3c9e9fa0e6872ac7b66a860f0b)
(k 7 9 0x22e559170818bccd7ebb0b78ca5e19b152d5fee309b8b90d7f8e325e7facc8ba6d6a137175f84550237cbc5dc5e331315651871a1ca312e484a3458b74acf48392ead16e4b88750899c1d3f55b36330b))
(br 80
(br 133
(k 6 10 0xfd10ecd71a9c0c125e7ae38c8837dadc87a3248466c652ea321e9f8cd608cd838951e54aab08c9de261dd272ddc609971c84909fb2b4b92b1fb3503ecd48143a9c9aaae0ed3)
(br 127
(k 7 11 0x9945acc3d91b5996b4ec9d9f43da1ecd7182769ac55474f037b362ae37d9fc5990d7d91571adc4dd6644c89bee1a9b0ea38d074391346c90a275f4ecf62cce312e5b8994ed673d3e87b296532967702fccd0e9b8689720452c85a68e39d9ec7193f83a1d9ad3)
(k 7 11 0x1cc53c4c4656e83226a30fe7799a7e9460fe455decd3f57e116a54f835c6d6ee31f6266369d8afc6c3aa4efb4ed6eb313283a6626e2622ca32ac5193e559fc55a6c99adc5b9274ed567d039a1d7e4cd464d89b1bd56cd7189dcd426c6bb9a042f9de718cd83aac5f87d71adda717)))
(br 157
(br 66
(br 85
(k 6 11 0x45c7e8d350e368c93d85d64368f24fd2920efd1e4454b39ec64d24c515466db470959a67a3c93daaa82a524e8b9073c887a676d8ccd493a528c8fb2528cc2cae4f48dd7459bf6be26ce33ee66b7)
(k 7 12 0x28c0da53c6546232b7598811ec51a1c7eaddc69707312985a2a33632e3539350657eca51513f4d50f19519661197eb8cb322aa30c7335bbec4b9365189b528f614abb2269b14e52b8d0e1199eb8d6ebf09b28e624b89728c878b87da8c1edc64a5f69727eb493f8ca9e1638c9722638e2aa327a89a6cb37f898a2aa329c97252afacd6ed3))
(br 52
(k 7 13 0x4d4a5d442cda7391563ed360f74d1f71551921242fd4b99410e4556ea30da87a2a977d87ec3c87c5c6b9257dc2d561c6ef1c6b726d7e05bbece32fe6636a8ca59629726da76921e7d8d326afb07736a2d46146559674b4a859c3cd352c879f669ac471966699f7354b8d32268abed36791665185d2dd5616ee32cd2e0d73ee7ea32ce9610ea307d71a5e6a25cfb2cd3719)
(k 6 10 0x10b2cc5989f71a5c27a7ea7dc627ca55d9463fd66b50b771afc9fa622662e26a871464ba66162629b132b37f96ed3)))
(k 7 11 0x11716e19a6b90e5bb8c21d9aa34bc2c22494a6b4f8584f53585a8dc6252b759c3c4ce2e137178992f0a55d91635c5dc6bf0bb2dc9728c86a6e2e26a44e6317167277f93509fb8d46539554bca4669299ec6616d3)))))))
(br 140
(br 113
(br 126
(k 7 12 0x9d956890ab4ed2e276975b93b8393b2acb75197f51262a88b34c41475140a5e76256971592fd129ecc68ef30a32849f9889f12a50895a8895ac921545326f10ab7598f310e4fcc5132f12e12f473885b90f3b2f42dd471f98ca44ed2a5f89727e624ed59132264fa25c9959d96425444ee425f89f89d954323)
(br 129
(k 7 10 0xc112e16743b067633466b068eab12e51adc4b897136793ee8e2ce5d41ca098347558a32ccb49469712ac15bc74518a327d1634c4b982b74d883d04a127a21d9ac155c5c16f3d508a1a8d0250c5193d4b8975bd5e2a28c51adcab13b28546979f866aac55e7a4aadd830b)
(br 125
(k 7 12 0x5142dcbb4392e2dd471f0b6a28c19996a29c9721cb727e8151ceca89514289b25ca38fc7497a6a91a3e2467b10aab28a998ba9aa1e76cd0ab4a68e26c51a15359d84bcac4ec6f2ad2e28d6e28b0743d9c5192f3f858c14fe5f2d0a710f45a7e5e22c45a857e2ac9aa9d9a284811334ede6a721c59add46bd)
(k 7 11 0x45c5152159957231564b857c8457b04fa0979689757c86aa28caaaae978f94522a2ad824ed2e3051557a0f2d2f48ab35430b13b5150e4a946246af848a147e1e0b35597427c9a89a851f1422bd3b47ca14b8ab29d1f28445abd830b9e93b47e3a20cab1521e5162d73151c3d7af3))))
(br 93
(br 126
(k 7 10 0x5988727e632f41c10e55bec39c9e45bce624ccd383d1c2665e1478fbcc4fb9e626f22e799ce276e71a673bce621a7172669db9e0e8123e73a7627c83a2e5589f73a54a3156bfa893d1074f8b34cd964323)
(k 7 9 0x2bce747d130a728c9b5f891afd5e205234763e544b32a3232a29ca373114798c85cf0d08528d5627e879790735c838819fa1e1605fa5e8153bcc98a16455e6878f853a644fa54538633cd36bf1064c5e62053199a1c9193f27e4fc8d0221c8198a8dcefb))
(br 83
(br 121
(br 64
(k 6 9 0x9d94228d7a73cc473b04518a34b88eb9d830b0bfa28bf1fb2f44897becfd9891d435831f17e5185fabd5a12e5fa14af47e1a0aca2d07130899b48e25c832a8c6a312e4ec6351afd7b15)
(br 46
(k 6 8 0x429565ea5c21642b323e224970f6a97383e912975e83d9566142cc45fa2623e7b2ad0b9e8af47e1ac1)
(k 7 10 0xbd8ac842ac9e4395e1ec877398420cab4295e1f5cec122a9e90b4561a1d57aa117e484bf55828942a32fcf615669a1499a84af43921304af28451af53222c16685359469904f908855faac3f54621a855f9ec73471f68489ec84a1b493d5983d956859f5824a44f90f3d9888512e5597e5ad1350885284967d15ead0e22fc50a8cfa2ac7b42af62b35)))
(k 7 12 0x55817b358aa85470b13b2acb739da689bf40f65596f298e9514cd9a16f297e89fa1a0e7594d59b0b50844cbc2dce32919a334e68993f4eca151c2d7a2632f0cd418cd205a64fd470b146b78f89c8bf3367e6d22647d9b4525efd0669ec895491d3358208966a268342ccc18d2e988226771f5987526b312849285e9cc63a88ea819fa8dcefb))
(br 68
(br 133
(k 6 10 0x30c4aaac4d89926c97619c42d4976184b92d47d0efb25aef12f0313b4cde67db9d46810ef12f0361877cf4aca1d56c1)
(k 7 12 0x2fca355bec6189b28ccda3c0d2f1f628cc181c8c48d2b4b8972fe765652327a51d1e0627cbf25d7af313240821c8179a5d7e21ef305aab51e4ad2f03618959f6e712af34ec3ecdf2f11d4a91e3cd2f470c14c8974a99b235983cd17378d33ccc3a39c4619e6c11a63057e814d8fb1f74748c34cfb979038b91d4bc98d1de61e67dd46462cefb9da05471f))
(k 6 11 0x28556ef15651bec478a326c3beb2a10ef5193681438a16b8ef26c28df677a856f150a37da421f6779aeab1dea350c8c2552128557071f65095e20c9961850bbcfb23d56c1)))))
(br 132
(br 125
(br 115
(k 7 11 0x2cc476a24c5faa30657ea5e8e89fa8cb3a084c8f6a32cc5fcd459ade52a707ea8e462ce4e2447f1124da8e4a18cb31365b9faa38f82dd2e4d546ad2f4fd94ac44a6ce26caba9891a52a39fc2c85a464c4a528707133233f898a82a52cc8e9468a4a50b0c685c7c4f97f23519292475509e5112398995fabb)
(br 94
(k 6 11 0x59c7c558b7519130b04bd070b3cc97da432a8d0216f69988632a44194659ade82a708fc3c914964e7e8ab15a32a8e1628c42e6aa091f98a5da6b1)
(k 7 13 0x23a7eca47ea833121671a53551467e8a93f65e2eca3162b32a45f9465d90725d62fd9183f69a5294687129253534ada6970b152a9e162c419aa71fea68312a4bb4c5f8c6a312e5894d4a946e30cd41947231c62549b58acd6f1f11d48c336a2a09fe2a2cc3187f55c8c2dcc655c749a951918795bc95622dc5bab441d47559475bc75c703)))
(br 115
(k 5 8 0xd31e6a705fc8dfa29e5fc8c59cbde6bb0a585c4c599254d95634e3e13191bf57707)
(br 129
(k 7 13 0x4dc5cc348c91b4c545a601466eab4eea2bf2a2d3056936d32ac43956bf86d04ff1542c474698d3a3cd4699572383855936bf34e4ab119a474cda0852c5cab04bab6528eadd7e256929f4455458b9ff3725651e522ce6a2de4b690cd59a3f4105fa054a59d55a6e3)
(k 7 11 0xb120e5f90769aec1135589c2c1625baccc38791330c2c577235f8be994589e48bd55a71f17e15595a3f0b69885c7e1e0af47d622be4355226276972ad62294ab5fcc646e309dbf457b3495a63217190b08398b8e1e05eacd625dc1c9891548458c9458a43319d89dcdc58c955ee369bfc2c48aa9cbb5f85fa9c2fd76af8681562fe766598898c3cbfaaa1425e4612f2b12f235fabdc6f3))))
(br 144
(br 123
(br 115
(k 5 8 0xab4c44c956a546c26cab4b8ab52c2c2a32b4d8a198bcc42d4613b98a3a868a79ea953713)
(br 145
(k 6 10 0xa89fa899de156bd839f4838a322cbb89d0c899272dd411fb6571a845453e618ef5197641cef42d56d70972acb59d89f0fd899dea30852c5c69720eab968519572d3f54331)
(k 7 12 0x22cab71a0ebd1c67f8e383cf46192b5587fa6de70d13b7189b13650b8dfe137292f4b56182d49ea854a60c4c3f49b50c35e621a38e4e46d3b779fb1d21af355cdc7f886a6c30d36bf21aab22e7fcc4da42c284ab85bbc1dc835d9365084dc5d7f1309b2fd8626c94a0e161dc9b20cbf5d9570d5285d9570b83877a0e86c2c4c49898cfd7fb8d2f2d)))
(br 127
(br 113
(br 105
(k 6 11 0x4c459a62771021d421e6283a05364b86b2cd2b2d089d54da2ec9b8393d5552e59abc2cd324c4b351af45982bac48ba049da6445a2e874b84dc4c268eb0729b3128e3aa9a5cc974c8599dcf4f6a1)
(k 7 12 0x4ec45aaaaf2d69da5635e172d1354b8f62b69dcd52766841d16b35e85ec1dfa41c4ad2e60a0f0b968304d645abc83acc214d658ade46a126e9190b26d5e4f440932133373dbf54225c30cd23aa6e5ab51169a850932b3938519574bcf6170f))
(br 131
(k 6 9 0x75969cf0b11b39d4e4ad1b2569748ce758acc5e897858a12bc2672d988fd50a6ca3acd62d313613643cc44dabda627ca093e4d9d49989b69a1c20e1a9ea65cebb)
(k 7 12 0xe74dc2c1372b73aec3cd422cd0b73a9c518e74d83ba84e759843a6c1dcf61dd673d6982ce7a7ea84b5136e753826cd32d04da1e5a57b4d7614e4da845350ed38a8a52d42bcf6d30bb5a9671dc6b69a1ca71464db9e171327644d4211b4ad42b35381fd424bacd6225e1614b2d26576d7)))
(br 126
(br 113
(k 6 8 0x9bbcc579424fc8c2ae7e4f51f4b88f9ec9da7a8fa5da60ab4a942b729e9791c2c2ac9eb4e16284992f498aae4707)
(k 7 11 0xc352a4628da71313d6995707107699e617ef3898972950714683b9c438a5898ab21e0ed385a9c919a6167230a126de6bf0a58ba460a1579dca785b4e261ceb3098a8646ab1ce29ea185885d3e7a1572398b4e0eb121612d52ad4d348cf31669889991b9e1a14a4ccb42667b3b1e6bf21691a2ed3898bf13196aac8b92d85b4c4a9324f93155c8ca390b4cd23a792b4cd2398b9e0ebb))
(br 121
(k 7 9 0x2cc51e621673b9e8b328e3eef1273d9164eca113d3dc7ddea71561175756ce22aca147ddee314e305ce4f447d3b9ec3dde2f4a147dc70b1ce2fc8fb4c26e8698b9d7639c69a844d8b55789b42dcf1d1ce26d7e39d6a50c4d4f0d)
(k 7 10 0x48c69a9c15eab15669c5d2358855c5c579572371c1c1328ea8c4ed0e2bd1d5bb8e5a0eaa315ee348d4230c2651d9ea8e1e2bc9b12e29c7543a8c136c143b0d6a29e9d9430f21aaa943230ad25e868394341cb74f483c34ea4f543554a171cb5570b)))))
(br 148
(br 126
(k 7 10 0xb758cac34ddf171a64b45baf49fb9df70b1c68185ab5e9616f0312e6bc2e5a16e96ac5037dc7c81879a4669c5c23d1f2cd630f77825e5a11f4bac6470b24647c3cacd630f71cf451843994b5538f334c5ebed6221cab0ab4399451c7c32af5c73105aa252b2fdae2472d0e2b5a78a38e73786b2fe46b5488288fb1bd235ab9e630d)
(br 134
(br 129
(k 6 8 0x39d230ab5f93648e167f2b291ae23351d554accb6a248c619574760a24969471e425eb2b52dd22137472dca5a089b12b8eaad82f7)
(k 7 11 0x2cc97186bf2ac53b4d0b17e53e8226cbf6093124459d1c51c8cb773bec3bc9b559a634ca0a6d7e0bf779a6a787923504b55794128269ce50f8f94111226d773f43dcef304dbce825057e3044cd2b55d04b5578618bb26d4ab58f90b3ed155065a1572b146245573f05acad57310977daddcef7))
(br 138
(k 7 9 0x13b87bcc38e6e17b415f851956bd9191396bdc9b8d395a2648c28daeb792c0c2947bade3a12e5bac55a1ee93a7f0b26e93a66b79685691db0ade0648c2c5470b079488939bca0cc52558aac4b8f748853dc69151add7afb)
(k 7 9 0x1131df3b39d1f87bcc30498a94bf39e26f70a9618978596e296265a458c3c16eb1b4d0459d85de42c7b1a6a0a942e93da394aab12e969a6b771c0c96a3e5e8b77387b39c969666f25aa5898e7157471464b962136c17bade0640ce751c5989b60ade4a0ef588bf5bc3c5baf51f39e62fb))))
(br 152
(br 126
(br 88
(k 7 10 0x2ae464cd471671f798979e6891e6bf7d843cbc4388b5ebfc5ec8c4b88b50bcc48d2d44aadc70f13b0d3a3cb55634dfe2771f73857cbd4bb4c739a638d2e21542b317e28aec42a5a2547f21542ab91c1c7b85ec8cf35f85e8779dbfc5994723698ff16651c8c4594659cbd4313)
(br 113
(k 6 9 0x9b25def2d1237bc1c3fcab23ef3518bd30c246a13dbcc22e46ab5f8ff4bd0f0f14e5293e508511fe9d9e64ec8a7b25a22d2f50a967a28c7f8a726e76b509b7fb4c978a379afd1313)
(k 7 12 0x7b1ad3b2f56651c8ce70a32fe2628ccaf31e673897b4cfb3ce1e8e87f8a1798b534e773d898e71134087b21c89a04ca28d132fd42f38fa9c0877fcb491b9e1a2acbf3fc215562ad7f23156144ab4ed2a43b9e0e4b41f68797a4679c7c4388769cee26bb18639cf3868ab13b2855723838c317645c8cff3cc26d6b3b1fe91a8626f7)))
(br 134
(k 7 11 0x1861fda63ed137fcb43ed137fa842fd41798ff0d65197ef35091314687bcdcea728234de611343844936875a83fc5c52d334da1da6ff96855aa2fb0a2a0bcdcebb05fc6d2b17f1309b2ed6aff968fb2ac2ad52504754dbcd4228c5b824682634d897a826351bec49ee24ae2ebb1f654e36ab0ab2ed52504a14dbcdcef7)
(br 138
(br 125
(k 6 10 0x13b09758af42c4cd3de765eadc7b9621ee51d1d534297a10ab729676ab0d35e83196ebd1af3b51856cecbd89bfca3a3e276a71de69d1d415e8a32fc518975faf44b92771b3542f3)
(k 7 11 0x718a3cb5a717050c6ce3a091b4ec95aac2dca5276a371c5e5af71270a145a9c1ed4e5f9121465faad7a8fbbc8f8bf2ad7a0a39a9f4bd33542e387bcc09b9dbddc644ce38782f66a4b5371327a10e8b28c4ce829b26651cee5a22c5ba8d7ae35087f266b144c3592d26c5ea850e10ea12f53b51b8da6ff))
(k 7 12 0x5ea773d77a9d1f23ee309dc3d4758866cb5c707052e7b13738d713389b4d621a72d39d7634c136d389cb5c6ff0a5878d35ea5a2a2e75d89f2dcab13e5596eb116e53cec4f9ae53af444a5628d76e79982254e4f946bd17e10aab66cb5c6136539cf1343e3efb05bafcab3ec4f956b59d891986b53ee3e30ca32fc619764dad471a46ab3ee5a14b4dc4dcef7))))
(k 7 10 0x103206e321640e7a73c4ca88b549512fb1033fdc626e264b5de0e350bfc38d56f73f866a8666246cd47c2859b337dc547f87f858ff42cf35090314281bdd564b47bc0df61fe79a9c44d361e6a7a592d7dc2d6b0d)))))))
(br 94
(br 120
(br 133
(br 140
(k 7 11 0x1072ca9725a90862a8c47b4e0e25b674852e4b483a773db8871cfe3b4704b5f6c54b899a77674862ab71c638cab6998621e9d0799c865a1d0a25e9cd6cbac54b93b13229c87b0d3e2a264269473a98aa30ea62a1ca19c61e4e751cec2ac8b21da6315474f83cd450c62a2e9e0eb394f543b2844cc728ea34305ba64d63a9434ece63a1cf431c44ece44ea666b23)
(br 131
(k 7 11 0x162899ec63a2c89a8e7fa8c315467b8ab10a368caa3132d358db43fd46a0cf458889b4d4a156d328dff611359e828dff4d0d328dfe28e9f35b08a7a8cf74f683151165183e94725b3d509fce36596144c51916284b14bcb41fc759e8759a9f5a627c4f92e7b09f719a627e268b1434ba8d8b21)
(br 113
(k 6 9 0x5594f2b44c5589f29cb7418c727ab73dcfc8e92b50e42898a7a5a872de7b2311f97a268ea94979559089fd852389853d0e53a873510669ade7b15)
(br 137
(k 6 9 0x4852d242968f74d0479172d29a9fc852e0d39ed4451897619a7618abfc9c812f21b8d6c51a43659ec8c5183fa5da60ef4313a3aa3c3fd5586a5)
(br 125
(k 7 9 0x90d3d2b25626ab19194f1ef2b8e8b1968ad29b2b246529434bd3e436d0b18a87fa5d2b2b54f90d542968a1a7279687ba5c14d467ba963a27e5b9ec5896e34dfe97296424cd351572b0791cc5b9fe6ba6a82ad23a2de9e484b17f94e2b61)
(k 6 10 0xee7b4bb4c91a8c9692b316422a673cf48791b2c10f1522b09629560a1cf462a8e6a9723a53c4bcf66b1509721e7b236580b655d866b15256a78879ec8c47a9586ef))))))
(br 127
(k 7 12 0xb13dc56c54589ee8ad44fe3dd52c311548432cc5461069f23c976192106b1fc979da373d4ad66c5022d3f35a5c3facd6212f216288b21c3592145a5e2ad3027e36b362851d628b059cd52d1673d58aada707090a2a8328d4e10e4752d4852ed35880a6b19ac5427e6641d472d0a6d3d6141ee258c858afb)
(br 121
(k 7 11 0xf71ee28d3d4bc8a93559c3c42bdd8b1909f21491a2d8a23298aac55a7c3c9628b31c45b161ee322a718a327c972428aa328b7b98e13991c645669b1562c4c4662a4851d455624c44ed471517e91a2b19719330975fc54257154bac5a65153526a91c644ed334d54658c558afb)
(br 115
(k 6 9 0x65c7c599191214be32c565c3ca29314ee7a48d1d878cb18a1ae328eacdef1326a16628556b16993b0f72b12e599133db4c1fd3e10e2ecf491c85134bb2d8b07)
(k 7 12 0x95bbc8c82fcfeef8a8ef58c3c17e89a2d3a4c8794f94ae327a48dde2a4ef16691c6626f7107629562c448d155192ec52364551617cb155c1da62b687b14f71626280ff5987cae2a7bbbc48c52a468b7bc4d861ac8b45421d868d88c8a321cbf98b1c1e6629194ac34591917f3155c3c5183c96246626c7458519535050f3155c1dc717)))))
(br 140
(br 121
(br 98
(k 7 13 0x87a2a91a745488ac94f28f13a2128351a64b08479069d2669f106a37ecc45793222c41c554e811060a3ab27b3ca3d865b8e74f95e214ac96efd035d05357d9071510631df723518b709596deee71352b8d65ba0d66910479e44551641c4d8e3f422d0315113204f27b5396e2dc5398f3525f591fb311f61be5e1fa89a3cd23dc8d46a1)
(br 105
(k 6 9 0xa3097a5df62a4af1f67ea76974557e89131ac95e4b94628c3f65e972ddf61fa9a96f311fb2306b7e8b77dccc4b8975bc557e9d)
(k 7 10 0x2740bf98a8d3afb2a24e9130b14e358a7840a9e76fb5189d29c53e6a6b08153a8c9aa0e2618c4195c7b5fc5447565518914f87da8d13106bf4e89f17e9d918bf1061ed7ea72269f4486b44c4d6269da8cbf8ab8c17f4712f1f12f0b44885c4c23c8398a2a3f52ebf4e8972cdee2244c5069d07944a7c1fb3148aac55acdc6c3)))
(br 133
(br 123
(k 6 9 0x4bb5c89bec1dc90a82854ba8c5194523a95a074714562a052ecb0c5658916bb0c61847d1d964cc399874712babc8daeab)
(br 125
(br 144
(k 6 8 0x9fcb5232669da8a25e9741e5b65099628ea456874120e639ae41d1550d4e2ac45abca727cea106af28ca1a9c1ed329f143b0a5d8b35)
(k 7 12 0xa6813aa1cb709725a48d1d0e5bb144384ba7c87a39072e9025bb1c2dcd74187b27421d422e96ec55189725a21e6b070a343cfda74b0a725cb79da1248daf2f14531d029a9358aa460c7b0cd67f1302748999d54a3c9444cb6e24549113f51d4fb093aa19a89d0e62e8a99acfc21cb725d3b232c292c5682cd))
(k 7 10 0x11f29c91b5c508a1122e39f8b709735e87358a8a7b5e473d0b74192e47d427189765a8c578915594e5b8539af352de2a2845793ed791b345062a28d2e06b51a04479ae27a85584d691558ab0a766b8c21d8e13a8766a8d42ef)))
(br 115
(br 123
(k 5 8 0x7d92eab12ec311324216d232b0a0a5e4251522fb62acc45d2b4b897a8efb44d66cb)
(k 7 10 0xcb19659bec48c99d65962fc489acb34ce0628ea30b36597e911065985fd153f51c7c388cd639472466b5190748d97337da743d95626a5d26273224175471f7da9c9092191835a432b618359672f0b39dc85a61424fc859618659c4e061215794f3f22697a5c899332de5e4ce432322644d214fb2c44d221454ed2f1f90acdf6c5))
(k 7 12 0x13148e6648e3e44d8a44c22d3abf71bf434cbf25d3a11ed31462c347204f29762c0c598b332d1f44d2e22cab91bdc28cab7181af292c31f6999661a743588ea5c83a46a36991d2469f65865a5d86c57e8c3091b0cd64593124669d044c5069f2662fe624bb0d969d0509ac834f865a5d86c5051cc5965b845a84834f8cd10e66c1c244ba9c85bc750b3155b8e0617ee31234592ec30c34bb2c71aadef17))))
(br 132
(br 133
(br 125
(k 7 12 0x28735143452425142dc87a7c84738831ad6f41919230fb2110639c7c28ccd14639ac6462b414d8b4f90d0c798cd419a63f4a2a64e72b4b891cacf76d12ba293b4ae3a28c28d2e52c7452c9d15a081ec4b9e56e911a634e5e51a26819492f4fc7d16e52d0e43610b11464651ca3a46654acf62ac8334c63c8c8151d1325)
(k 6 10 0x2850f2339c2c4a15064643ce710343c8d971f21e097619572b143259188a9fb2b123489432569b5c25d23699cf1314a9585bb5e7a14a95cd4156a519647d4697a0cf61eef))
(br 98
(k 7 9 0x4d4f6f326245d627e9fe18ef350c8c658ef619fe4f451cc49ac4de70f1de10e971dea322a91b0e2e28de641dfed325e25e42699212c56612597d8420cae48d1535d3ca3c1d460d628cf29107b27e6aa107b226a2b125691915b0d05e6fb)
(br 88
(k 7 11 0x3cc2cc91aadfe73c1c2fd860df2330dfed7125a39432fd25938f37ebec156c38b849d2b478bf3dd1de6ef1f6838ef35d5623f3d24683d055e598d71ae8f8d79eabcb34c8e741c7da0e3fcee5106b77a0f17518fb1cf1f1124a51f51cf21f7291ae7dd1ed24acbf1dc3ecf2ada0cc43be2e739e67fcf52e1de6b20eab12e77bcce71f651d3d83bfd42d3)
(k 7 10 0x19677c3c658fd3bd86bf39c73bec28e465f83f57ec31de7eb2c61b4e2e296909234eb2c5b8b332a0e5f8a9166fd44bedcf1f246146cd7d877bcd7e2fcfb1f6ef2d2d344834daf170c30a195b4e2eef20eff3fc54256ab6b8cd484ab22a832cca37d8a32fde620f033edcea7))))
(br 144
(br 125
(br 133
(br 161
(k 7 12 0x27cb729c7197c8915e0da85204a52254e35d564f9cc2bdce2bc9f6b8c55b9072948953a0c53e0e35d4f3dc55a242bc1d023dcc79188395c2b4ae4fb5d4a2956e8b11d2eb4fa094f9a839a668a0ad39a9c26a734c902c50a6518790a6fd264ad39ac6da44cd710a22cb7628ab1cca358d3eaa13e4b0518e6996295c62adc30a942aca61e5065184ca246b98a5339a06c297)
(br 150
(k 7 9 0xa50e6ab0d744abc44a4683856adcc752a2c9f93f7195a83a8c9f89fd846bb8cf65288b31d1252e0e9f12b11fa2a7ea5c1eda4ac56ac434dfe89aa93f20c41c4c62a8c5163e41e9608e298be819fb4ec297)
(k 7 10 0x1133b45b1c35d0632abc418e33d916b708948ca5458f635d0639a7ca290753edab09414beaa9714f9a88392f350872965279286c24d64a1c72f0819fdc425d8a4fdc73529628caba78c7a294f23f454bca6aa7d)))
(k 7 12 0x69c7c69a4e49cd34494f150af9391524f0f63b8c0ae97699271464592ed3588ad41d272dd4e28445b5caac9c2650ab715e4ec83a7f2d51b4dc61229f15e5393e0d74f5852b4ba0c1ad2ed30914f83c8fa574bacc9d92f3e9232cd0704114cd69796a8d8aff041d47331471f588b747d4e7b841d2ecb13e4bd32488a7c4d074bacd8ae7))
(br 127
(br 113
(k 7 10 0xc32cca30f26ba2c858d64dca74590f41d4622d66a10a18aa0e30ca3c74fa2de2e18658d549aa167ea7ca1918619fc3e9af0b879352dcfd1ae83c2e5aab1325989157843d4d3b25b0b5187d0f29128556d3)
(br 131
(k 6 8 0x42c95a36b30b335d625392d0fe39cbea109722c8396b5e16ab0a3ac51628e99ac55628c45aac4fd2e5194745cb616d3)
(k 7 10 0x973592d8584ecd685a5d8aa318a7390b4c44b6167d3152ec312e50896ac4a79a9fa276878b12665a97256e762acc4c94a1ac438ef0b5189126489578b139d6622c264a16292d589ac9f93f3587d3bc2d2ed3256918b7878972c65a07985a2c6292b858c542e1e46d2b2570b96a5d863f44b6570b558b72cc24562ab1621ad0b89a5da6d7)))
(k 7 12 0x38c166c569850b1596e7034cd713588c322683b4c5092341d3ecb62c5c41d4665852912d755828e3b0710765c4d2e18a32cc750c4c62c1e4620ecb7384feab1323b0723e83883a6497295ae2bc1b4ee8ba0ea32c29789cb5a70b15689855a46e30cb4ba4632d7f138b8a320e30e26972266bc8c8392314b2d6baae1644dcef70fd5894e7ba161fa85aacbf15756ce251d3d47d4385c3dc6f3)))
(br 148
(br 126
(k 7 11 0x699c642df6b1156778e7959f68f8d315669bbc39d86699971f8b84b5a673c7c5896e29c69ac444d2cf7408a33dc15d5a7952bee176124638c894087d9ae7114681328fb2cc53e172327e39cff59d8434d2343dc67dac4f3250bf39c71bfe3a30c7fb8c29d0e3bcfb38d465f99438dfe739e61f31)
(br 138
(k 7 12 0x25c58aac34dae77a26568879a70b958ab132d37182dca528cab71c5d7f0322621725559175fbdc2de9e2a34f898ab28dee31ca7a8cd326a91aad62fb0b1559a62ac58b4e6226a3ca2c42eaa87885d84b196a5ca7ace589ae29e973c858d5451a676196b4e2622ca31324949dcdd3151b4c28d25408c31873748a62ab718c718e8b2cc4bb4c274c5a795a10f4f71a8c28d8e29ea362843a8c9769ac5f6ff)
(k 7 13 0x14a799ec3cab097619ce14aab39e16f722695873acec22c4b721e7912258da42dd661c54b419e8812de4a0b138ed2d317e718779c7472dcca0efa3b0cb73cc3c34cbf6196f4139e63032166284b966c5879ce0f296a5cb36981e4b1619670f21658aacb0835a766225d62d36b85ba1e96aac8589155b4dc6ff226588b312e5b8f728d4b0b133b48c728cb196bfec21ecb39285b98e69bfe62fb)))
(br 126
(br 142
(k 7 10 0x96c4c698d33c94658d1c8994f519621865ba74b15f8a31f6b196ccca59f629635a5ca33289ba748f14b3c9629728ca2274b15f88997e9728cb196c7c8f8fb2ae6634cab06f4eafcca34ca328e7d95669ac4bfb489f28e5ae3)
(k 6 11 0x3ed622c52f628bf8f8a30f64588b50956b10f6bf71c3cada3e31c7918ea10f6bf71c4c3160e0f2c52c5358fb9c97845cbc9aac5c638e0e166894ac599a75b18669ccc458a728d4269b8e26ff))
(br 138
(br 127
(k 6 11 0x45a6ae31134bcb4ab18622e2671c3c4386b4b88da76532b48912eb16b8ab838b72aca99569da8dc6d316e6984b90ed358856cd444b4e26fb)
(k 7 12 0xab1de71c3c9b92e274b16bb4c34d2e6bafc65851b8c2150e51b4d5609ab2e0e71a84659c70f1c6ab0fe38e6a5bafcaa8e3b48e3878419c6b730c335c6ab3fb4e071704792eef69913156ef07945956e387851da6b144c51d2e4d43dbbd8ebf1475994620c58a84a3639474b9565bb35f6f3))
(k 7 13 0x14628cbf2c4a73d9573317e3dc7c459561e4e262b8ca39c7071172dd7e1969734c95996bf8f8e7538ef186972ac4d4ef61afc5591f51d2ed3588589472d035e96c327aa5adcf30f147478c34bb4c29c9f89b9d8a34c6696e69aadc70311369855b5d4e25cab20e6bb4d624ac4b96669c6c699ad8a1e44b546d316251aadc6ff097698b72c41ecab44a9e6643d2d8f851b4dc6fb))))))))
(br 115
(br 88
(br 128
(br 105
(br 89
(k 6 9 0x2e91f7e9e41dd3a4d43ccedfa9112b8793b8f93b4a53589a1444d1f21f599d844d0f3c90f44d1f969746d3f65289)
(br 131
(k 6 8 0x4b421e4a515254f49ea4a5d8bd6447d5a0ba9b136ad9283fe4aa14c67a43c4dc7e5b4115e44c8753843d1443a8e165d862a3e751fa4e8da874d8a5a573110a7ea855735)
(k 7 11 0x6b47c85a2e0ee35c2d17959214a53d4b45693b3925a4d6575b8982ea6c4c9ae3e971292532b85a2e09635a5c4a53b7e95aa70961be769b8fcfc44d0a9691f7e91f45c8fa5c4b9465594e895681ad2e51c7d1323e89887ab4fd95a9c569357e9414a487aad172ea6cdb31)))
(br 97
(k 7 10 0xd647d7655c9c9b0ada6e2626cb722efd21ec51fa4d4c58984b8fd6e569725626cea139a08799aa6e2ea523e5f8bf22e9b8183fab456a6e2627a969753916ead10f94bf6573121e26a9b89847cda9724444cc6252794da7656b3)
(k 7 10 0x15b8f92d89c2c5b9fa2b48985bec4d63e117529fe560879ac7df60879fbee16bb26a7d875264b7252fd95acc838da21645e06fd4b84b90713b266ca9acad0b2d12b9485b8ba489e4554ba859dbf566c5)))
(br 131
(k 7 10 0x2432d21681bf43ee42133234edfab3085a6afb5189abed563ecab0a79aa6e12cd11f48e6a19ccd17651d364c4b355cb4284a59a90bacbf64248c92d1d1f11b47e821668daae6a4d62f3d8488fcf41749933c847f8a7a766b251472b4fe28a9728c9b8f8970fe9b6288559cb5e2d3)
(k 7 11 0xf34dc2c14ed3256b3186599a69b94bf42cc4d966c334dfe30cd318a9b2cc62bde5a3150b48cd33cd9a1672f4d430c9b34e6259ca426e5285bce121a73d4849189b34cb37fcb41a70b96d65e31321614a22547331669931462bf4898aaaac44a8d2327ea0a5a2ae6a9785b364221ca522456889a762b6526bad894ab494bf4a6a313a7eacc42e861fc89288975585564292cfd314db3612fb)))
(br 82
(br 128
(br 154
(k 7 10 0x56c4ca32cc17c9b43a2ebb12d1215391f3d2b61610699a1d76c111f42d139689987787a14c19e88fcec4ed4642d07171fa875d91f45c2fe3e20e2f5b07328e2e89a3f074eb2c3f9134790f44d1f4d859a570f5584792e504f14197425cee1d51ea31fabf12b4b9314d9e62ec3)
(br 160
(k 7 9 0x47c5bc348baec2cca38f8b386bec4d91f51c2c959318b8a38f851c3c9dc7c8fa570d1064f547175493349c8723ea385b2c17e7f8689b32c5693226cff2b8790d0ad99a56998f89b09b425274ccf49cc344d8a1cf50d3fab62ec3)
(k 7 11 0x619970f44c8690d3f6421fe269921c89a433b27a868ab32e4e0cb4cc3465bf6430b050a0d7608f63b0cab0509873d43656bb3f84e61a56cc49e9430f2659873986cad3615abb136c7139869339eb2e160b599b2dfb17)))
(br 134
(k 7 13 0x3cc79aec45d96f71237e9e629efd051a25f665a64ab3ce1630def21123a89a620c7726dee2ec839454e656d385bc4a8895bcc545e6bb16a2d596f7988d32163dd32b5908bb42c4c93646d137bb0c8592b26e3ed378c742ac95a1d1f538a90bf78a475112330de3430952568778b4d763c4fb2869b28ccb12b20e7329de2d385857cab549434dcc4286772fc214993ba2e9b8db0def41)
(br 125
(k 6 10 0x5d9ee1474cceabb256f798c74a0941858bf2831f2830b63c244b51d3f5763f63e1613a94c3aa6c8910e44b2c25e5a1d63ac1858fd475ef21)
(k 7 12 0xfd18626da6599ee3dc106a779cf64284885cf41a6993ce1632c9b2cdef210c332cafa2e79a769b7bcc430c52e629b7b8c734e16f18ec4c486160e64c506f10a7215d89d2424ee62bb658538875dbf44f54e5dc2412e5f5591d4b4439333d5d84b9570b216a72963f90e2acbe5a942bb7ec8414655c2cac9593fa424c50ebb96bc5a707))))
(br 76
(br 142
(br 131
(k 6 8 0xd319a659a71f0c1334a38c8ab25acd32cd390c2c485a660aec2eccd44e3232c328c691aecd32ce42c5)
(br 140
(br 96
(k 6 10 0x2270b21e89bcc226b362c0c49d33629764ccbbb38a72ec53cce5e314a78985bc2ca73159afb1665d8b38999624f474e45b93e6586355ccc37d15f6f7)
(k 7 11 0xcb334659f69d29c65bdc3dd22c52161572b30e06186f71370362cfc659477d8a31e2898f94e3ccfb5d831cbb4aa5e8998491628fb0c332ea232de25d206245f60b69195addeeb3133aca7a55dee1f69d1597db147dbde821fa7bc7d131fa7bcaccb2e62165ddd52b4be9efb05db1ca37d82ccbb97b15fb43a889d08fa8e1abb1a628d970b3dde323))
(br 134
(k 7 11 0x14f2cd0909fd3d2b948a7ca52b2889fbdd6b5127a9587726d2b9f8b729cbb314f759a474109b5d91332dee3ec9b28f2b12b29d2ecd32e1648cb31666594b7da5d8a1e72b1967d8c33ce5697256b32163ed8b230bb3164743a08b344cfb1f64d89b32e166287f225ef59044936bb79d0d6b2109b8589b5d859a26f76190b256b348d96f1)
(k 7 10 0x43cfd3dc2172378b2c4f6166290b34cc51feb321662b06521830b13d8584b9673d62bfc6598226cb362bde422cc7ba16ff1669198642d8214b85c8cb369cf5e31310ba7a564ad8a2eccb242c5598a19129581ad0b4bb169f21918c548485cac3a8f716685c865618a66cb4b544d8582fb))))
(br 148
(br 128
(k 7 11 0x146cb226c32568f83597626d32265188328d9623e84a26813fd862570b43c4e6cf131471f69a245d84daec43bec26e167da8d8e48485d9c9693b51c7da73f0d39ea1a1a6a303e93b7d899acde28636a6c89b14d37f8a33dd6e3ec8cc4c89a42c518a24632cb23e47d2b9095d2af2d19695a96ada773d89b4cbab30f78c8ff8986f176659665d166b79e87d99659d1c7d96635adc89bfe5ac1)
(br 134
(br 144
(k 6 8 0x3169efb29e1de87130c3a7a2630dff2b0ff859f67987fcad873f17665889bdd863ec7fcbd8ab319630ccb2cd8a4f52b53d7723)
(br 160
(k 6 9 0x40cf348c638b72cc21d8a4ad9b23798cd7bd3c2cd363ed6e2cd23a1c2442d468192b6192b59a4628cab30c6187751c8c7bace86ff)
(k 7 12 0x33444d8a6591332d9a9714666c8c19723ab8ad26c669ef19a38f7147232267bace86910f331cc39f879b1ccb246c3a58ff30ccb518ff14661996628c37fa5c286c57facc2ccc332c3fd12a3a1c8e261569710a4896ab3166cb7b828d02f31fe79a5c28e064ac9b79cfc5b91920d4665c8d9b51)))
(k 7 10 0x246fd09b6693d7b862cb459cf5fe25cb348e131315a314304ffb0c2e5a7ebec216c731626334628c559c4e064bc2ce5e917e859b2dee122fd166cb0bb275463149d89b1df64f513227033ec44e7a66bdd8319)))
(br 128
(k 7 11 0x18efb28c314ba51b2c17656c334c5d841cac51c2c20d0e51bed8e0db1947da73f03dd8a3dd6f451eeff8692b87893cac34d467ba6e3e0ba1a73b519ee9d2073d8cacc6999632d4656895b4e7a16751c7c95a3ed33165b07)
(br 134
(k 7 11 0x48c7da4648c9b4660ebb146254a9c84a38392191c2c59bdc26c3fe56b314fa1a33235d8f348cff85b1c10e9b48d7623e9b25c5650350e32b37bb0c7b94e32d3a1063ec9b3994f0b9f87dc2e46cd0977b92331d0f0b37b9e691d14c21e74531e723343ec5bcad66f7488c3256b312e286738391941d4f9194f59bec418bb9198659bfe42c5)
(k 7 12 0x658ea28c59b2c8f966d35dc1c1830b3141563049741cac40a6e16cd7d8751fe196fb40aec2cdf6c50c57fcf60f2124624648e16cd7d869cf60f090b387a16818bb2465999651a740c12ed554e14620ca363c8d3a32c9b246c710631e474562b35f618665a7426df665b35ef19)))))
(br 142
(br 64
(br 85
(k 6 9 0x3ec83b4c27e136671981afc669960fea3334d383890bed830b1f683aec66a1a8c85fc367e2068da570d3ec95b2e6224a81bec11f2b81823d0b337dc6582f7)
(k 7 12 0x19a0eb07658242833a9e6fb60c2c09094cea79bed8220f313ed96bb044a32fb60bdc232756093141d3605346582fb243075d88cc4d2123290bf5961ee89cc43de46266fb3dc3dc4d831979b143cc207314dbdc53b4e1a09b7bb34256f729d06c17d8970fb60bcc4b9f625c7bcc6063dde69b62adc26d761fa972067e9e69b62844d1765a5c8990d40e7e46c25e971398a6deec3))
(br 58
(br 91
(k 7 10 0x1ef31304958f724536c5818c185c64859ee26c4e946b33885fd052917f231033cd4e46d2b7bcc48f9eeb3488f346d0b2172378c3431cbf5184dbdcc7988428f748522c5598ab10659a5442cf741a7d82fb)
(br 97
(k 6 8 0xbb11f898bb47c9889b599be1af316612251e629b62c0c26d8a1372b5d84db1626ff13a2fccb558bf44ccb519660a5c4dff3106789acd36f7)
(k 7 11 0x10b21689a0ecd1232ccbb3087bacd221671341c59bee421033dd22b32ec4a99a7ba26f398b1442d46898bb42de2cb22606b89b14f7599075d99629689a42c52423cd2abb23290c2c44a32f77db045d860c65ee2ec7da06f721a839414c421632c17d9768e183073ecbb20f0b9a885c1cd30cd7db05feab)))
(k 7 11 0x304cb0fb638f165879a25830b0fb60bdc3f4f78c891c6531305f63060ebb0f3449fe3ccf638843e4a95a08896083fa671317695166f798b147b85f8b37dd04f14e84c52ab31663ce629b62adc256a3a8644c860e3ed8212b51e6259b2cc17b976ab)))
(br 148
(br 64
(br 97
(k 7 10 0x3dc4b947011fe8c889a5e032d0a326dee2ca43cb59acc602ad26243c3fa5e0225c43a429b62bf417f2b3f8f74895223d561fc4397e2826d7bcfc286f7a08f78ccc5362fc9b4fc4d9ed2309b7fa254610e699fe38a24136fd43b1453d432153665bdd2f0d)
(k 7 11 0x4dcb447bf447946ad2561ac959fd361039fa1e6d53c347e8a321e95a2e970a387a2f31808977bb2c12ef786b342fc3cd5af78cb04628c1859f6698cd2fcc1558a73ecbf51862bed2e4044ad037bb34818fd9090366b1536b7))
(br 91
(k 6 9 0x7fa9e98c34fb167010bf3ee4628cc759a745999a0bf81c6428e32fb406ba1467720679986bf07395a323bace1a9120621a91368808bf3dd230d081c3522cd988808797db1c48b15669b)
(k 7 11 0x13181c3460bec879278691960859cf5a7011f62cc4f566d311ec180cd4598b38699a60bfc869ee809015998240c23e7a9693b011ee42451937317992b81c368e40c24489a756660c066a3de462564e4c189c04558699acbb4ad3a44d464ac9cc4c244d67b947434dc35fec3)))
(k 7 11 0x799f71947cfd34c7da323360e12d3f4cd90a330755c2c2326d7d896a7cfd83aec668b0cb5f63ed2d8cb144e4fa44e5a45dfa0eafb1f6c514ed39f85a8c30daa3929f492a761967f878c32fab4659a6256872ad86fd9884ed4618a3fa1e6689b2c28d333f8969fa8728c2e9fb2169aae0f01))))))
(br 121
(br 88
(br 120
(k 6 10 0x8ec2c638a0cf58b09216115a6a3b0b6394d62c4c12b36d362a928b723a555258ab4c0f469a6925568b78eb1e7622725485154755efb22a8e98b1f)
(br 132
(br 125
(k 6 10 0x5396ec534c87afc336ba4945398e3d90e5bdce9a2562fd4391db434cbf3694766cc6caa124e9592b28c9396f0b12e93b8d9a224779b4539ed8aaf)
(k 7 10 0x286628c7316770f2fc6697e9187e93162c8ecaa11561ecab25c31d2f3b29aa1878819ad55207312857e51cc511595d54a394a3598b3d22a28c9b25cbaa38509b54b3169bbc4ecaf4b8af559314ecaf5f86399a898cd90838b3663230459b6624dd2366d34629653fc8118b2366d0542e3))
(br 144
(k 7 10 0xd342c9889ecc67629acd50859946cd34e3f0f085abd565097e5553d284a6c7e1ee3031e765363f0f4b87fa46cd5089b3f57f1317e2b4fdad92a1c65fc74ad0f2fd349422dc4b95e50d642b6768eafda631cb70b7a1a5d1f136558ca10baad6471d0d2eaf15950d4d4b95943a859afb)
(br 148
(k 7 11 0xc314ec5034acddf3b08926e629ec0c6198b1f1c611f87b35de9710377aac5b93b40dde4c4af40d1f7eafc539364ed1f1479889e85d98d5e3b0322e1034ecf3318789d9e63efd77b4c1e8fd6291d2dda65f851adc5b92ed32fc16f1d3f662c73484fd2b36c548eb155e1fad32fe3efb)
(k 7 11 0x43c2b4cd9dbec6985fa7429cb731e76ad14750b35f7650cd7785ba748fab450b35f74107740cfb38c285c62ccbf8fd361e2768f9e4bf28626fd0bf8990f2fc87b4c5b98efb9d92329c5fcce0643cfb22ed32fe3f1d)))))
(br 82
(br 143
(k 6 10 0x23ae30f14a5c6bf0f185878c75362530f256fb3c443536bf3da9c919f678aec4844a56b0d9b9210bf4d8f72987b0c4d5fa2eca78e8988a7979e44e912a321abf9485fa24bb216a79091d435e2d3)
(br 129
(k 6 8 0x9ea3ad3539ef310f75f84be569ba9da616a26d7ea760ca447429da687c5426d865097f33988ab2fc4754ed310f53b0652ef)
(br 80
(k 6 10 0xc734d0d3dc3bcfb90a1a638ef10f0d21b0b698779ed7ea71094844a97f317d93d3f6261e4950eec734cbf86aec16f593e83ebc53163a124c5fae3)
(br 157
(k 6 10 0xa71e2bb42c0f70f94a1285bbc4ce628a94e112f185bec2fe122fe622aa98c5442eda98c75e2e30bf2d54e5d90b7791d1318abc5c638c9887990a9df6c1053cc61e8491d29c788d31542df6d3)
(k 7 12 0x155079698878ab26c7b5fa9c5faed830d42430e1e43e2614ec1869090d2aac4c538ef5dc357f211fa779c6424fd1771d5f90f17f1338eaa4250f21e5fc4c87a127eb8c418d399c344351343d4e34d767bc74f3311ee8593525e9aa133171897a9c5591d4dbdc90c2e1af1)))))
(br 76
(br 148
(br 129
(k 6 8 0x6092351c642cd2e5656a464b56283dd36ab668b70fa9707d7b99aab2d5830d0c155853a1c84a3a6b335a6ef)
(br 87
(k 6 8 0x10d1ef190f771a1aab05d7189b86ad42de1afb1557189b38d56cd2124848e92f8c9955508990ab5f6d3)
(k 7 10 0x43cd32461833d87b8c5553d87c4c5b936334c14b86b3dccd55c34436a22cd86698974089731cc534d2243d131665b956f760c6429dde718e31fab323ac18c844d0ec55a84492f191fac5304256a0b1e32697d8a718aef16e4b93653beda73b10f48d463f5f628c51acd6a43cb51c687a32976185ba5d9a21aaac3cfb25e7bc6443566b5608cd0a38cbf53f48da71f)))
(br 142
(k 7 11 0x15efb08facd8a2bdc6b518a34dde2bdf61f6af71c2429cbb27a4dd061a29cef38c779c6b534c539c6fb9d8779c6ab17632bec7b8fb71ad4d357c843dd8242e2618ee344e761767bc344dc4c25e56d357837a6cb734e3ef1113859c67b8c31352dd22c5598d31ee27cd65cc95a76819aea247cf7a091f40d02c59190d40c9515e8fa06f7103629c64dd2b40dee631567daeca88979d90b38cf757c4d8319)
(br 154
(k 7 11 0x51db461cf5c6f121e858a72ee263f4ad335f63f48fb0c9eb04878c72bdf65587f9f73f2b71350b35c72121e3154234c8a98aa1778af285f62147d956af10e628fb48caaa7aab66a85c7090a15d9c60bb509f4ad8a93a2752328e21e9f156989d1c6b323e81c55860b3489f48f9229d62889862c0d0b44cbb3d1c662a062ee16899f58319)
(k 7 11 0x47cfb1f671a3e8a81f6af0daa1aab8d9a0972aca166b8e7b2117662869cf62a22acd7d8f11f6af11518b2366a85c7090f72ece3176d318a42d03609767a30c7d8ee42b147db4d3a48c8f95e81c555b191820d666bdcbb0bb6392351b154233429ebb6390962891b159aa1b292f166639831914eaca872118a5dc8eae274f73343fd4ec1818c13147892eb748c6198216ec1509235a8b778d3e3f0d))))
(br 142
(br 97
(k 6 10 0x27b414c45f89b78c4c598f7315031921e28d45254c1a0a32464c15b90f0bb519ee5fd044ba1e1ee9760c65031f1565a9a64542a49b7b96f315f92b1a62252f1f16eef1197bafd0303)
(br 91
(br 64
(k 6 10 0x4548fb048fa2a1e486a7681a3ebf60a9c1334da3e3060741207195fbdc1f73b17f1f60b8c29c9b8c8668f2fb0f27bc6582c5)
(k 7 11 0x9127477a3e7da8c8f8bf81cc42164217e69cfd2224662789b4719f68fc5463847cf30f3ed8ab302bd2a8314ebf8c841abd1f7d89571b0418eb318e5fa5e3218eb325c8a8a3335664b9c6823ece334c254a341b16623ecf738e4213afb17f1f31de210af73144f5e231c7d4bb8d8269))
(k 7 11 0xef8796a8c8c738de2216629c6c77d9a4106512447ba043dcc248ace326683dd6a55c91bde3278c4c5dbed82af0a78796a0f7989824096ac58c9df03054936bf1a6a7869de19b0b2ec3061af709b60b8d5e29c136bf29ed35393109b40b05ef0d3be06ab)))
(br 148
(br 97
(k 7 9 0x21f3d13b1918a3f69e7ba0486a6e4357e69a32136873bcb3878c11768f2a4879a65fa6c34cbf3688cafcd344a8c449c69740c7c2d4bf8689b21abf7b89b6288ccf44557e9d10e21da65a8b75fc34eb03)
(k 7 11 0xfb1a65f9f7411a69d17e699f6910a73be1e698af7da2c2bd1fa695a3dcc58699a8112e3161e47df66990f3eca79f6d33ac2c1d4c51f6e3518c12fd3638d2e21ad34e9a4718fd8c8bf2ec3da9e1a1c73d10b9ec645399b0d3a87bc34d33344359a3bd193ed82755785f8bf7b8d32fd4e42c53b4ceb0d14e60bbe06ab))
(k 6 8 0x779f6bb14166b8c60857b8d9b0b19a608c1538fb305764647ea8448d5e50b35c64658a9f0ab2fc9771a32818fd0bf4d92f2112e56c663ec3))))))
(br 127
(br 88
(br 105
(br 128
(br 150
(k 7 10 0x2771541c5d92e25dae718974dd4c224b616d0a21c43a0e81519394852e5052936cfc2270b9f8a09ec9b839dc989138a90b44e0e8b0da44c44e728b3a83a9399d9fd2a2ac2eca5121b5324d489a37652268dca50ab3)
(k 7 11 0x1271674117659cd42dc9771967290928b39ccd53a2cd9a0793392e9b3ed5a06d98b8c5b92efb09ea56829ab5c4493d2facd0a26c9712e593145187b4bb5c1767a175394e95b3127a504976691b4eaccef3b0ea1166da7a72214429b6ca4953908742907929571fe73354e885167254e442a736566a8426c4dc1e2e0a64d8d63da7435b3494a6ab29b67e13f85b8c276731326aa0c1ceeaf))
(br 131
(k 7 9 0x849fb31263171419289ac85256689cc5c2ae43659e92548c5593717595faa113da087b508c53ee120ef3d78abc4589b22cea26c8b1ed322c3351fb65438d72cca1558bb22c5d9371713f486ca872ca8eaae6216645d1c4290b4cec33524a578ee42d05e32d)
(br 125
(k 6 10 0x4552516f29056c566215a44a8c9b929a44952166a844b9538a9219fabc8e8d72dc971ae5b9d444a64a7a629fa1e424fcb0a831578816645ade9f6111659d56532d)
(br 113
(k 7 10 0x2272d27b030b392a7afd0a32cc973b8772249719d5e44c89bf433a2f3d5087e9b4ad2cc4bcfd2396c8445eda45eaa4751711750a949dace7a48c1de76b392c245095a22e1b6069dcf49da06ad848a140c91cec81ca5fa9689b2ac4590a55cb63b31)
(k 7 11 0x2b4a10a140e7a56c242742ad0aad9d93b81c545962b2d12a519294b9571d06b21c4e9427b5b89da5a9528576254a15593b5182147f8acec4a4fe3bc0d2d59c940da9b2b6769a93b7e84dc5e3a0ad9ecee671428ec5c92cb64245455e732d1666bc75e20ef3b136554eeaf2764daae4c69703059d5ca39ccb65313)))))
(br 107
(br 80
(k 7 11 0x16e8512b41d25908a338cb380cb43ed46455013da749088abed235195659b340f7132626691531c6d96bed4648d2b22a90cec5bc6d665d95765085968851767f0a34c9e2266032d368b32ec59a027b4e87da8cab2cc5196655c259b35)
(k 7 14 0xf70f18a59986f12ac13d90a02b387826aad98a424fc9f80a8df64a501558fb2ccbb22a59adcc51665dcd5e33b1664ed4610e254993faec13ec52dcf627cfe252c52dc8aa473543843b14b73ca8df6052cecfeb32ec27df610afb628fb5ba8de20f67189f7da8c4ac429352ececfeb3113a5a362665631c9985b0d2e2ec95a5c8555cb416c7b9893b47456a3b294252f03))
(br 98
(br 125
(k 6 9 0x49546146af2864224b412ce02cd47425e424d93f26b15246838872652f2112583bc421e7e0a74f2258f295184d93f0108551901484b73b264429364c8854bca5672d)
(k 7 11 0x859c6a325a81a6c5995e2ce0e1572dc249d95f21252fd718405673b0e394c0e1e26d21147071330105b21642207297eb8e5a9722620eb292d80a63135189aa1e3f6470912e5784bcb5472171a8428cb344e7a226a330c07e859dace5af1))
(br 97
(k 6 10 0x3fc6d0b1163ba6c4b8ab98cac789564b89795acc479364a5031362b91b26cfe22c9b7b88f85cb52e0992b516a893685cb5e3131314b8ab2628085bcc455a56b3908b37ea5e5ae3)
(br 102
(k 7 11 0xa183896c2c1fe6a85a02a189a8c4d54225e52838b7236958890b6779dc3c49e76a180acc48428e5b0b4b822d4e59c9c9ac8c85c04b293b9aa172150b8c286161672d21684c8e0e2428b25a4752d4b92d286462432d83c2dc6ab28215671d54519955e495654d54238c5992eaa8ff512dc839074bc2e5a494b2a4aa11465547171abe1222aa338cb3050ace4e5bd9602fb)
(k 7 11 0x12d50851a8577071e2509fa4b4a13c616080cd65a7ea85771325a1fde21faa143c25ea294cb4a8bc62607f2de572d80acc216ad8986951966405420d6a8a6a85c4c438979494c898a6bb24220e5f10e9494e16246535ba8c22e4e5b8a7a8ea105b8aced293face5afb))))))
(br 82
(br 129
(k 7 10 0x26cf71eeab1eeb51362ac3de869b53b0494a16d32a22d6620b54da9d8207f4d88715d132969c4c2ae6216a4b957318e894cf51323a8b8b797a2617d0f3169b8c718fd286698d39ac549e9ee71a2f1d9890b27a42e96791133dd86519c69710b8687ecc5121fb319e8b3958b328dc6b50ad899319e93d71b4e52d7)
(br 80
(br 105
(k 7 11 0x1f642fb27b070b39a8a69ed37132124dc34435f6898ab83c2c7d884a833d0673da542664f96a2e5954133c860e0571ee43074f4969fa22a7b9ecc5ae35c8399c6b9318395e26bb282439137e8939418bcf612e3)
(k 7 10 0x20248e427baac3ed2a91aec29c9b4d57713089cb602e322626b138a94e14e1610f0142c96a1a21e0221e17134d907242fb48c1fb4d299013f54d4dc4d7620e7da267f21a22c6f89aec29a7f4ac0566c72267b93527b418a8a6a7aa73dc41e8244e6abb0754193b25b4d265764ad570b908b32dc438a6c850689c2c21e9a9a93543d1396b8e0221620d2d5dc85fad7))
(br 150
(br 113
(k 7 12 0x898d31a638cf4f78a8959165d8d77e8c14d88b4fda713176558bb2adaef78ecc4979ee35d2f7d8b52aa972aad32c2d7306269eca49aa1629a5d87895a5e2626b1529a42c3c54a6a85c4dae1772f16a4bc4d8301)
(br 128
(br 97
(k 7 9 0x26c831064491395936f10538da16536561fd369713642dae5989795aac2a50b4d6261044f94c638a942e9a896b83f87f44c6d6642cf721b4f4dc339ee2d4f16392f134d96c2564bd3535898b50fe978d92912b4bd361677)
(k 7 10 0x242ab1f689aec5d90b4d84bc2cbb1e25a92e9b898a5a6cbb2426313542d1642d37130a65b82269a538588597c972165b4da8df62432b0fe9ac4c5b93644cfefb59b1c16d521fe6a0ff3b5985a96e43cfeb38d9350fe53225f6226a9227355d844a0cbb2ae16d7))
(br 93
(k 7 11 0x12b1a6b313606990a629b6389b30485b1de223a1fd87171368769c4c1fc9b909e22ad8244c87226f114d98c85a70712183a4e2552113683a1da6216a32c31324f3126a14cad85c8485bc58efb10d2c3134f65228efd21c992164adfaab15a85bec10487224b6d39081564d8eaa48ebf4458831fc7b4a90ed3989072427bcac459133108ea26622a289899139596de2d7)
(br 123
(k 6 7 0x13316b4394a6c3b8459dd2e4c490a62b54d845acc772629b78c4c46c4bc2c78a2d8623695bc5662570d3f495c2d56d7)
(k 7 13 0x11335c78b1c4a50a4a546d31866993d6ba0e3c5f60c77d8b322d6769859ace86b4c86a6ea226d83294c49d8c7136c357cd3b093b26ea2f1899fc2ae5631e520f14db1c59d213b9294b83bd35e2c334e2631cd38391348489bc494a269b053b08f144a8c29a264d956c10b725e4278b4df60c38993d86ca45690612f29265862dc9722da64f5074ac34d168955c85af0b)))))
(br 157
(k 7 12 0x3c4879215a9e31324244c4c4d2a38abec216ab2ee02404b53c4bb8984869b01227157d8559f71571b045050f226fb9890f4c5fa2ac9ed04859fa7929a1773542e7a4ddfab590821e99cf68285aac8aa42fb166b58081671b0ef134869a9ac04a896ea0883a8e6b1578b5c949762253d07f28cd2ad8a9154a5213c62625290c2c7891398a43157d8d7283151fb29425c6d3)
(k 6 9 0x42ce312940626859311872920c7971c3c83841e17216b860ca4609873171aac7184cd3659a270d948439ae8388789aec44dfae398b4c7b91542e0e2631d8989b42e02f1)))))
(br 76
(br 97
(k 7 12 0x26f214a43152e34e5209b42e7b1d78c4c2ac9790825c7795a5f2114f9984b9de163de872986853462cd56a1dda63dd2f2110d5a8f742d2e15b2126f1569ca48a9153dc358ad3bc2e9af1898f74ac1ee9ba1c5459ca444d8244e2b3507ba6e8646e9e20c45b4c97898832ac9795835c4cb31ee3dc59b1e269b2d89b46d0b2362b46d89b4c973bd36032d1410a34b8a35aca61a0fe7b96a69ca62703)
(br 85
(br 102
(k 6 9 0x42c8194125b2985c344fe16fb096c861653c1c4cd578a93547541091d566a1b682a18481ae82af24e69a164fe6a08e359b682a19093750440e833d55652e3)
(k 7 11 0x4b50d41cfb48c53a02b305da6a3ae31038ea0240e1af71365988ec8442e43011428186b4d529858a1a09038ecf5c60f6858a14b6828ea54a383b4c4ae424853d5d90b7b8d342e022569ec849094642cdb019d834e032d25b0b1e238e4280a173512d909e31d176859ee80d050a2ec5dc84f728d42d7))
(k 7 10 0x45606256b34b859d05430d0a125b2b598b369c049084acd72160923505424846b276485414752985cf485c05a6e315e3362a86899a028a98e5a2431540480cb69a21618d8b2d8e9552bc808b3246a36295a4dcb652fb)))
(br 97
(br 129
(k 6 8 0x1131ee598b59592b07bad662756b8b516a879a73189c741ac7ba6e6e9584ae96793dca36b83dd0297097a5ad44bb4e2729)
(br 150
(k 7 12 0x62c8490b8c8ac043de862674f1ef434d8a1d36024d50b0eed32a4478eea318e1dda69b0fe7b98a978987ba269b0c589a5dc610a304b3809c6ab2026b83bad46b8eed389a8c4562680889ce54386a6ceb2915616754aec8dbde624a5214ac26cab4089b266ab7bcc5c6166609a63051578d84629524dcc422ad32167b9c697b084dc544b936f7136e398a06271d)
(k 5 6 0x559e21d454aae631d2620ee9b7890f262d394c4c4b8ab25e52e3)))
(br 91
(br 142
(k 6 10 0x10b40c5994e60aacd30a759903518b3788a32069d698a755b5c4e86562a5233431cc13a99a95c2c26cea28e52c596bec2ad82818a325c51b5c4cd365592ec19690324298cb5a6e3)
(k 7 10 0x28c62a6c206c54da5c669aeab0d755b8c136c557848536c596bec6b8ad7d896a8dc6d30d7519034d92b256819e5661662bd032161acd25ad75589d2bc18b4f38d4631d372d7d8a7ab646e02b31464eb5c4b496d3d464ebeca6a7a4b53d51b8da675))
(br 142
(k 7 11 0x42c59936c134c85c1c69a16d72161314ab4d762eccd7d842cc44db04428eacd719312623de82851fa7887e9a6bb38c7ebde62696bcb426d826990b2ee0e7d88134c31936c171abc538c17b9095049899ac134dc703)
(br 148
(k 7 11 0x26ca7484f714353854cac9b7bc0c57bec3ec85cb642e309b8684b6032171b4c7eb5c95a026b884a2b3715e40d2b3da17550d785a832527642e5b0171b34539664b4af7d9c626cb31664dc340af40d226b2ce7ae3698d32cc2be7214eb342c344566e2167a4b602e366834a16b0cb5ae75)
(k 6 8 0xfa56a5ae310b25b01142bb83896897579432171b4c859fa808e345501518851faa190b5c83890c1e16282aa9430925a50c85c6cd))))))))
(br 97
(br 142
(br 129
(br 140
(k 7 11 0x34cab0bf48a242de528f879a38b57bacc99a3e2fd6e2d4bf2ae2e2ae8f3113a5a95647d7e2fcab7bc8c5a956c1089bdd662acd3141245ee979f8d7254a3156f791835c2c1dd6af760a644b88ba5d7e3044b89751a261634c4fad44aa2697628b517e55cc45f95723304458c54d8c547d3165a5dee81)
(br 152
(k 7 10 0x10f1a687ac45a8b75fccc2fed617ea36b92e52c9b5bc7c32d6a2dd7e52cbf91bdc1faa5a58b716b5bd057e2965bafd2f1df478784db144d88f1fd7ea50d74b936b169ca444d3612e4dad44094a9aafd97171622fccb3bdeeab)
(k 7 12 0x2ac85ad4928c12967a2c31321a2c67b0f4b90d27a95bbd5628eb325689a7e992049ea94c15a8ef47c3c8d758cac2048fac52e52c4da624a5bac48aa041c67aa55fca48f95622aef055e569758b5da645452c7c8fac57f09)))
(br 101
(br 120
(k 6 7 0x10f44c77a271521e89b8c4f94689c2c4c62a0dea326e26f722a44dc625c8f2464bc4e1622a8692f6b0fe0ef594bc4dee99)
(k 7 12 0x8a8d79192152c2c62a16b5212bf0ab226977184aa2697628b52fc12ebf98b8d4afd11548626296622632d086a9617415590d26f131ae8f8814b9662649726d824f50d52ca444cfd4088926d4b315a88121aa548494a2644d0245ca93bcfd52cc57e18a8126625e273112eb31365590b103134bb0632f7))
(br 143
(k 6 10 0xb534c918b54b50f94871a05238c94b058a965a9194b87d352998bf41325296d063f52e12e60c6430697174d88ca822966291ad576f7)
(br 150
(k 7 11 0x5a9572146414743778639d463a6452c5e26f10d7958b131626204bb12ee38c913314b10b1878a525e26e398bf4788e39890b8c82fcabb5d4a35d2e1e2a5598f18ad8478862a052e1d478975671908b2ec1dc9b5293c653c8858acc626f7)
(k 6 10 0x2332b094cf61e8cc2c77a26267139884cb14bb8cbf477889ac61e1d499294ab09712e9194a774c9434f4eb1385bc46b97e42de21830b48e322628b26c5fc644f616264a54dbc626f7)))))
(br 133
(br 82
(br 120
(k 5 8 0x3bc90c4c95a021eeab565de7183b84b9de2e2a2774cd64a186918e5192e7747d36272d)
(k 7 12 0x2432d0992ac506cf2996c34214ea84a52224750fe3ba656a1970921a6b90a1bd972155bbc34e3e34c47c99898ab1164b9063ba65af2d908e316a69c7c969a70d94bf46b9de86c0c4360640c47d462ed056a4ac4ad1e6bc0c25d4627ca6a56973cb2e1e20c3b8979dd3294ad4a0913958b3d0471d5e52226774ca5c5368e5b5ae93aae5b01))
(br 88
(k 7 11 0x91a5dc6fd11587bbc4069a31d2b12b80a46fd4b8289dc12cee9705f05da69dd2f0169c7c425de0878ab4c4a67a976b92b80c0c48c89a5dfa15635da74d04c8ba1dd2ba6c7c4cb5cda0ee95d349962a5e032d27a455de534accf62604d9b497acc4e5af1)
(br 76
(br 120
(k 7 10 0x358772ecf4a6a6aef44c53535566561365b7785d48e272d12e3bc86b0497a390d304ba9189712f471de958978992d4844bcae02256978697477a568992b1de1b23a688f4549e90ec11194e88771a5e6acb)
(br 129
(k 6 9 0x4b9831940412f3d84847c8cad12e9d8ca0248cab11e3ba5e1b4108f6091f35e463dd5635da621aabb2c2fcad2f29)
(k 7 10 0x4641fc756092343d132121232e3296a428b9aeab090cb6264a42dd5994cb61a2ac5b9032d1065592ecb8cbdc0a394c7e46242e344c94a431f095b5e432d4bbf48c9a69681de5ad3a6886d048ccd54d0ee6ba272d23296823d2b2ec3c44cdb2da6b2d2e1970f4645b8559b432a565d9acb58301)))
(k 7 10 0x28c8bab48cad41af211970936aac454c1316330325a23f0f2272da6c04918d72c31310ee34b896d6c96b8e02fd0ab779fa28c973bc434a391bf63e1eec11df230f7869fa976582ce9789bdcef1a6a689792159eaf134bc065a3bc56b5c28e465592ecb0873dd564ba6c25e5f2b818cb29b2d304aca9e2b26bcb443946cb55bbc28c86a6e5a2ad96f727a3056a35c4f5156ba75a62473d27f0d55c0ceb29))))
(br 129
(k 7 11 0x2d4d64f49e93b594dc0426e667b8ac96eb12633529602bf24625c58b4c52afd371f16a69a462951634cbf1a7018db5c2951609740ca46092f3517e69a9537132322028cd652316a5597e27b31a3919919d43dc89569fa81948609d44557e4ca74137315a92ec59a88fc24fd12e4f4fd5582ba8c4d9e61e5fc054acb)
(br 101
(br 128
(k 7 12 0x89156c115a2b512534fd4ba0428d565a83bb152e990ab2d44e98a974c895aac36afcb50da44d8a9740cd43c946434fd0f2519fb291fa4ecd44ca73415a899a8c4ac19d3733a69fa798787788920ca325c2f9e53625c999dc8354d34ad10647bf57ea5)
(k 6 9 0xbf26a13a71afd4b090b52a2bf94a3262bf48c899a8719048c557e25d33471823f52e819485aca486a26908852669b536632d0bf9889710abf86d054af7))
(br 143
(k 7 9 0xa50a30ee9b136a584b4c16f29a59414653614a91ad576f712917695cd4a55a8b152c296669b2628aa9b2b5f84dac5151769580ba9b4ba06974d69c046994d12d58a6d2e4d47b90329252b1918b522694cb5231761fc5f4db4d4afd)
(k 7 9 0x7194a5d16252a2412cab26dc6226b126ae384bc490a5289a32fd0f171a32464f189bdc948bb2b25da95e208550662e309748e525889b4343b8835d90d4dbc54b137b81071352aecc505da95df292c5fb2d))))))
(br 88
(br 105
(br 128
(br 131
(k 6 9 0x29a438e63d839c5daeaf27a92a8251c9085395a069a29a6d10e9d3f66aa11462834d3dc7c398d72e88fcfc4b8bf2b102b59dca3a268ba689928c89a5c93a2e6b2d)
(br 75
(k 7 10 0x818eea7ca52b0b794c7c2b68a2b4992167a085b4ca5fa451418f93b19b1faa9297e93b1af039e95b27f419697435d2bab92d3f4ad8f91f29e56bed132aa2165ae39fcd48d88986b719af5794832abc328daa1908fb15e3bb142f96ea195822e8ee335d2b2569fc4e5a1ac408ee7b2de3f4d)
(k 7 9 0x54df671adc12ab7a9b5c71a2c899ae2de3e770a32bcde28cee2054e40d130d72b25afb4385b9dc3bc4cfb1414b5552856ee33dcfc4b50215f5515efb35eb22acaf47c2bdc67da1c38eaa8f9dc4c86f45d5e4ed2d55b5c43a9e9a89)))
(br 120
(k 7 11 0x4851d1561b52f2d2128eab248c9796cf44b845e434d2b291cb51d3b94f1315e0da90d353d508b08a39ca844a92e51b165b0711d5788aa4251e3a9723ab79d8a3a1c9fa8e972dd0796bec132af2dca322697968b729c5bc8c4a94ea527ab0a5e3b1f)
(k 7 11 0x25cee53ca50911722f094b90e47ca1143093b94f1323e50ab221caba3e97968af314a116e1452f1f8493b2bcab9ac5792ec547c8fcb652e325a50c1c24a9ec25ae27a970875392ea5052cf525b4c25c70315e8f852ade760f2b725ca0abc5b99aa1ac92f16f3b08b5b91d4bdbc2255e50946122dc53e569fabc23b615552e53cad5bc7e5235c872dc8fa7e970a32950e2648b5b91f4bca65afb)))
(br 107
(k 7 10 0x25c4390a1ed5729b474ba1f010739090112f219d884a52909cd5e2429f10f80a429796bec296029192d112af28e14b2156a1df6bb23a9692d9592d48e4a4842872139abc94cec224972870748e432d7d88515f23778af20e99927485c73b06d25ea641d274fcb602ab)
(br 102
(br 125
(k 7 11 0x2bc96a1cb716e38d5e4d84dadcc725b07519bc71a3e44e7627f3b21c51a665a9708b6393b2652e25caca9cf643a84838afaa84392eaf4b67eab16e4ba3e4d48fa4b4d508539cc4392ee328d5f0913f8fa4a0ba979691327e5babca39214b94e5bcec48437cfd471f16e2bd134bcb69b01)
(k 6 11 0xa726c2428fc8dde47c94826e534d8fa8ce30c541d460caa3d345d71cb602970a391a120ca41d4641dc687d3602a1057a5c50a06a715e819428789796b8c50c1e02ab))
(br 98
(br 120
(k 6 10 0x564874ec25e765d0b720e8993671d5c3ec8ac1c37c4d465bcecda113aba76a326c42c04bb4d05322507638b74d88512eb70a14593e4bb1dc620f4d1f683ceca6c4d472d)
(br 125
(k 7 12 0x8f8971134ee866557851a5ca72dd432111f4b828d2e53cecdb011219d91f4ac4ba3e47cf249cb748d4321a691f2bc9d9e49794bf41469a41c5850a979d89b28e3f1d1ee4ba0e09739a472b225076396e2dcaf27c90a3a977185babd3618e4fa5d0112e38d8e5bca5472d)
(k 7 10 0x8fa06a311f252af7eb8c7e94610ea38384ee42a389855e52fd7185b9cd0328c9ac4e032d136519c6089c1d5e4ba6c8fa2610e4bd1c899be0ea3808e342646a110351825e52fd71890a1247e3aa37782ea6c3f69e3f45d4da8e030f)))
(br 125
(k 7 10 0x39a274d109474a280c7c28469398890dead41d461a44b9ac5b2524fe42a32129092156a3a12f217e9cdc73b14749ce691a2683856a3c24e752990739a7c875d87b21c9fd8411e7643ab507519070f645c9c459464f93b4bc75c72d)
(k 7 13 0x8fb8c77883a272d8090f2524a48744e032d71a5c24690b8dfa0a383889d34534df0771cb602a120e7794d11f2d4762647cef161968329be3a4b55b1315a1b5134ecad96c1d462433b23ead23f1d13e51844d43554de23d34a1c1d169188fc5d1320f3b23e874bcb5c6f1))))))
(br 82
(k 7 12 0x40cf113678a5b01096c0486ca450c8556ef04069a8ec7d2d4192d284a6fb12d80847d2b2d475e2e3078a6e021e2a3778531429b05b27536a37d92d284809014a946fb12d476864b51d8fbc5c6c710171880b8c96a0df610b21116429c70155b5c788f15392b04353d2b65a509fe42fd6b8504a184cf4fd3c5c647c8fd04a125a8f91fa0ca496a3ef123e4acad9694d1fc9750c85f6d3)
(br 76
(br 96
(k 6 8 0x1011c7190789cc834d91913d8ebc5c76b2027792d23b191ee41bc53648d1906d3592af171cfc465c6117034190338d0127a86a5aef5588eb8df729)
(k 7 10 0x1de71aac4a5fa78b4c71a32464fb40eaa47c55bbce39f8719f7217e90311641946fb1aeab34e5323055c0cf18689e98ef1718f12adde34c5197d1d18e146359b5a7297dc543ed9a47c0bc6b51bbc96a3e23a6513f1951bed8a23e6b07e91f94cacd6fb6988ca8c285fa485f68cb144394627a7ea3a5935b4dc697))
(br 142
(br 58
(k 6 9 0x519ef230a326ddf0f2066baac6b9c6d30c248a5a5862a1e646fb136718e322afb69bc46b9563c5c623e8338df6c1)
(k 7 11 0x4fd2922e18e66a5e5255d046b9c6779290f33b2ac69a5df72113b0f2ab4a5f6c11f67185191f50d2ae36384ee9efb47da6f125a47d2d7d896beda623277851c65c6971217191551bec719217db4e7643c95a3e779c69734e2e1eec123f0f1063051622ac52427bb053651bec53946d30fb40d8a28dc69794871b4c4ab5c7189b14ce37db055681))
(k 7 11 0x6099a9b28c518c54dc3c2bd060c141abd1622ac521a96b05361b546fb14f869ae35d9aab21a25ae36399a3ece321a80a067e99a9b62a5c71829e9f0d7e91525df633471a5e02d30cd3060626c6bc0c51936ef879011c677b04d75591f4b457b5c51b1c45b05f635c275ae28dc7010a7a8c9d8abeda675))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [92, 114] [104, 116, 122, 118] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e6)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4
        · exact e5) h3 h15
