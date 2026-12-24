import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H3.R1.H3`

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

def rootR115 : Nat := 0x2000000000000000000000000080100000000000000000000000000
def rootB115 : Nat := 0x107f441000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106, 120, 96] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 90
(br 132
(br 142
(br 103
(br 81
(br 119
(k 6 11 0x1399b86939a4c089b0a4a674e84b47a94adbcd0329e4cd3955cab9ce6f0b27a2929eaab15b19495553d93845c5527529374cd1526e9f869aba4b3d398449a492a35af1b)
(br 128
(k 6 10 0x1073c865a2c8f38b2447851d1e65aa4fa4951219697097c569648d0bab90b8193793a3ce2a52062068f75a0e12e81c348f17e6b93b59cd6737990313b52d4738893449ce4a8d)
(k 7 11 0xa79c91111e7129c47926cb54a16eb06bc6e721aeeb1666bbcce23cceb2a41bc6975a354e0e229552eb65c348d93b56c6b1ccb2aa34b0e645aa5e628e710893894ea981c1c35d3a35d562cc8f2bcd708f4691238bae7223c38a7417e6bbcceb38a342966a3cd1a85a24e608d6bbce4e2fcd71666bc9ca7c2e0725)))
(br 101
(k 7 11 0x8a95222e4e8f0fe75a4c38a3611f013bd0d1e73d939d66b0933f849975521669122c1f65d8da4ce63be4e404fb3bd2f211e62a497398ab11e4b9ceb22ac1ce4e8f15277a2c77a5d4a0b91cdde92ccd1b24b2749c142f47591b49ce6a54783dccd23458ef1fc77c9d26bf)
(br 121
(k 7 11 0xd712546d3ebf1f66b89f93597b5d2e25d0318e79137639751e26e791cc9753847a6eeb1cc75aa57e7b09731c808e26b7d8174fa5318e4f6366b778389ac8889d46cba9f6b8529ac4f53e5e9e4a4a4a77c151e1de5d1dea120a3ca3d0d236a59d66b13d4de361de5d99a96d753a2c8d9d61d7375391b5fa0e0e71b7d95b3ecad97749c739ec6dde9315224a86a2e1e20aa96390142e064064eb3)
(br 86
(k 6 8 0x47cfb1f7031f63bd1181aac4cd1b2bdf641cef3ee0624aadcbdd6931f6416161568d24c48a3e06b3)
(k 7 12 0x23eeb40c81c2c2e5262fce6147aac6d379aa16fb052cbf399271b7d829cbaa909dbbd1652d567181c1c4cd5631c9a9de919266b8713bc9339c6df642cc7598afbec4ee7aef2925c9ae1af3d77c441165d549df070d79393b778acc14bf85c960640c47e22790f6359272f22a54846c8d1146ce681afdd68f)))))
(br 128
(br 146
(k 7 12 0x48cd32ceeb1d669c1c75b2c29cde0b346bacd3478fe11aeb5fbcc41c9fbcd2a32c4d88f3cd1aeb5f93313b2f646859df5726f3f5182cea38fbac5e9e651c8c3ccab9ac1c2fde73fa59cc65849946cb3cd4a9f851c2ccb3cd67270bf519664ee4650dd62af3b0d62dc6b2ce5f45838a1a4cb70932de533d51451d567f03)
(br 86
(k 7 10 0x3acf316634cb383875a9cb379d2c599562ad022acb34699240ceb32c4b9d6f39e9ac9192e2add640cd38387b2e49b3ade695103408cb1264dc0d6e0d6b3469032cc81ca51764cbc2acaf8a877aae062cc9b13e1ac7947bad1a5155106b75d8459a0f290b3578b34dc5d92a3)
(br 121
(br 46
(k 6 9 0x7f11e40d7e40d4e5b89d29c939ad3f23035d2ca951847d2da628ca724c9dadca1a7eab81c1c55916518ab32e4e81849916ef24e6b63a944684fa7e6b39929548d72fe06eb)
(br 56
(k 7 10 0x25cab2dc27cd67585ba54bf12e81a8dae13e77a8cbf39a045397e1af232ce4e136bf23c5194e6f2de062244f97e5b9ace61bcb72542acb7358ae53a8d2e8d0ab4b8ab938ab818eb40d7e2745f96e559ac5b9fd46a5)
(k 7 10 0x23ca716653a345594e9514e379073f9de31cd3479ac1cea277afc4b9a62ce4e77a8c2fe462869dc0e0eb712f1deab27cb735897c345b86b91d857a25c6994707286eb0b734e4634c77a8e0e75d850249)))
(br 101
(k 7 9 0x1de5b992972fc3ad02a30b73252e454eb9e889244815f8c924e8151d846488b9de97528a55f811e37cee2ea514aab519c450d334edd628c49bac55b4c7fa58a5126eb54828d1e48cff4591749a964e2768ba94c92ae2a5d)
(k 7 12 0x6593835c9d7afb0bd4d94a2f4a5136c9578324d6539c5670306b529929497aeb0ba518ab13d2075955c2e7e918970ef459f648d154dc0e5eb714b3881ace2b314316e64d84649ae76a317a0e2b79d8b794a2c1aca323c5d0fe579c6960fe5d90aae0609329d2a11eab2e8ab3591f2bd474b69881a34d30a934ec2a30e6818a3549a65d25e40d7e20639d9c46a2cb0ceca23a829ce677112a3559c5d707)))))
(br 83
(br 131
(k 6 9 0x28d1a23493549a6eb05ba8e3669897b4de6234bf759471574324250d3b5fd5607292061a71116e6497aa3a58b0c0e5f15)
(br 119
(k 6 11 0x42c12e6b9ec6c3cc79a36a34488da66f34bd6c24c4994a44512732b61614a7522455cf49eab60646d473f1a679be485847851d6daeaacf63715)
(br 143
(k 6 10 0x739989cbe61ecb1668ab4c9e91a1a649cf469c9413d57435689f27a750d350e929faae222fcbd24d961273917a49c94ad35d46eb)
(br 134
(k 6 9 0xf3069cbde6819ac75afc6995b7989343dd681a8c46c518a34bd6de62de062074321e8ba8c3597e2f5471b126cb08d2951e1ad3e40d7e1a4732b6a387bcdd73d)
(k 7 11 0x11b0d328eb628d670b48c59869a94b335eb613e46f3129878b3cde16eb2469f9d60ff3cece9fbae7a09b5ebad473927e2531b7c8ab3cc6594679a6cd3758b7918b348c798a547946eb859cc1feab11aeba1849a6c399366badcab3ae7a0ff26e86f90ffa1baca196f3f94851acd233ae1703)))))
(br 78
(br 101
(k 6 9 0x4cceb0fe8d98e3bd47390e23ad1f4d8ff4b2462f5663ecef42c5992651c7d4b270a514a49cbc7f7d8958f849ccdde9720e27a8f1267f14abf7d8ab26619d46a514a3aa4ddf15)
(br 81
(br 119
(k 5 8 0xaf35c296167349c2f489858f352a0f030e63ed1b5785142c579af1b4f917528955e87d22d5715)
(k 7 11 0x6bbcc49972579aefb1667dc2c35de61fcaf10b5793df739107799d67d86bbcc7cbee66222fb0ab88855d2d5192bae3e3ee16730ab48cb30ca559e6a52924a89f5cbe4bd7dc9c2ae0e14a559c4998c655c443fc1c2acfe5797e0e3274fc6df715049afc55936af22a7f7d83f8b949d0d1583864a6c839fca1a4c6bccc4d9665fc2e4b03))
(br 121
(k 6 7 0x2ccbf21e3faac1ad661757e930c77d893a4dde2adae14a935fccc31cbf15689295de35c3cacc81afe4b0b)
(k 7 12 0x40c3ad571f0ab85acc26d5e59899cd50348556fb103559663ad032ac8fa5255acce307133759230eb9297b034d852bac3ae4a839f61118acf5de93578934bd8e246296069b09d9cd4a04f8c725999cd1aeb11b7d892be494c1e06935f875234bd51c8884694aeb2170392afd668f15e40d360c66bbad3e26d073bc3abed260eb85a7d661d641e074b22a4b9663ecef8190375cf556ad))))
(br 73
(br 138
(k 7 11 0x3ac998d375b2c16e95818a37592f28da70724e8d8b716e57c14a39b89bab49bc1c31957114a882a3c7f2668dafd96fb0b0c9cb09cd9626c28e2ebf15707d51d54b1a3d573d8d88d91e6b11e9b8189ca36a30ab9c8ab8dcf455c46164cc81899abd47394442b6ab9ec6df6ef)
(br 148
(k 7 13 0x2ebed0716626cba5fbcc2bdf6a30af2ce0a51ab405d5ba36798af56be4eb7d8d30e6a9057d1eaa1fc732be870383a54519e64b91f9f84f598fb0bb1b0bf7dbcc8f9f657ab5f23ec5197f1b34e0eb907f4b927598a5cbc51c7cfb7c84bc7dd63ad1b83b2c75883abd4646d0b3993f2cc8d9e669be48fa16eba590b09b7cd0c8588f2b686b341e0725)
(k 7 12 0x3e49731c1d5de82c9c7785b8a3779cdf33310565a0ed30f9398b94b873998cb93bec4795a65925468cb5489549431a2e3ab2da6eb077a8d562fc9ba7aef798ab40cf359877aad1723692c1477bceb615627a750ab88a256e2ad5a1569b0559ad6e639cc9ea944f6228979bbe7e1e7370ab92c7dd70b)))
(br 68
(br 133
(k 7 10 0xf3adbecef15626cab28e363bd9627eab24efb799c42acb71965b8a51deb7559ae7a3ec4555b5591aef51ce42be7a31cad8b79fbbde608f3a9e4779ac8f8ef799ae951dea355c44415561acbf7994631ca31565198ef3ada4608f559e4bf41446a8d663cc5f9568f08f46956a375851acd2307928d1e5fbae0725)
(k 7 12 0x206b70a39b92a2dce31b0a32fec2cb17e13d99d7d6e14f38ccd3755c441c566156b7818ab51c1c4f456d56a38d93316e55a8df627a8f09b9eadc51d56a381bbc6389b518c72ad072dc778b733a8df62ac558ab59c1c276a55f9568f24a3390d4ddae434928cf37528d755a8dd60c745d7e43e0a8f26c1cdde3f92e3ac4aa5d36bd2469998eb7088a5d2a1fcb0a5e0aab0ce55a8d971f))
(br 63
(k 7 10 0xab79946ef17e8f8f327aa37781365d55855c4546ef9f8d311e4d89b5fbcc5c9dea3ada9428d3334d960a3388b74ac0e0e40c2f63685a8c414bd47946d332c4799682846cfa8b51aadde32c2ae222ae362556e65ccc88855d1e36156712556e2ae0f030a24451b6b871254cb6496e276829c4ef528579c4cb28eef55a8df715)
(k 6 11 0x3ec23d6675c94508ad598f32dd3627293d6d1513e55bad1e1a68f2cc7996669d6c77cfd153acd73d03cd16a577c848fa86a8a9222c2ccd3ada2a8f9e88f4555a23c69d6c23e9634d27adace4b05))))))))
(br 134
(br 154
(br 131
(k 6 10 0xa33eceb196498eb43eea3ec6bbac87b2cd358879a157f2906b94aa38d89311b498c9519fc519c5f654ca31660ab57b5c9f519c5d64bd4b324d72b4569aee969c542cf3b48de687a36cf)
(br 87
(k 7 13 0xd3081809eeeb15b80a26699f615b1cc35d2e03231ef13040c050aeb92867927ad8597cc4c5999e53a2e2ceb9d1e26eb12740a528abee72a306b809ee22eeb3ec97a8713498205462ccf7131ae4e626eb25efb678389664dc4cd322afb64ab45e92e28c3886bbacc669a156228e6b95b371a651a9c7115b9c8bd18d0a0a731da55b138a8fb12642c4c538b16ba8d9f1b0bd2b626e9)
(br 43
(br 121
(k 6 10 0x7592f1b08f10b3f43d0e4fd0f51875a157f29097146b38b8c991c0412f2f23d665f88ba5d96f721e97881234c9918fb29cd72fe36cf)
(k 7 12 0x1eed317e879eeeb097c064635d0f759397da8c97859c04f76991719e7bc947bd0dd628d434bdf6ad3a46ba1e5f90f32475b5d6229cd72fe2a0e6fb17eeb08d205aea367c6c75a2a49d2f6787c88da873d75ac4cf276a1bde1e1f2933dc7592748d0ecf5695b4e52524efb24aeb1ee43dd7431622c6b297c8e022470124efb3dd92cb))
(br 175
(br 121
(k 5 8 0x12e1add7170d6639a69f9d70114e09ea71fc8ba5d964957ef707d43ceb8984fc4c42afe36cf)
(k 7 11 0x67a2aa32729782fce6cf8dbec28e7233cb12fe36eb10f6788aa1e64c6d255190f3ad2546cd725e29c8a9f453bae36cf569d3131ee29e728d9134044fbde4a3dceb5691374b4c43dd625c43d62f921e21eb19cbae5221e89bae023e487bac4590e49a949794387a5dee43d2714628cbfa8c6c25d928089787c4d9ecb))
(br 32
(br 103
(k 7 10 0x7d9d6ad10f3de261023893b2575a8c44cb935c737d8fb162d72fc42c4dd609f3ec4cbf22ad751c6c388932cc8b1666b428d72fce6126519d71317e55daf1bbabcc3dd5764957809578788b25e977995124f5b20249d935309787a024ed9279d5eeacb)
(k 7 11 0x1131ae47996eb038c6df6899f246dd74714624d5a3259674c5435a2a28c899aef317a2b43f8d67164b2d2e19648de632cf389897979d4930bd97913568bd6593f4bcbf799ad660ea35ab4cb3cc5197f2575c0444ca1accd356847946eb92859b4dd22fc18c5b10a6b8bacde62b5011f2f321eb109b759664baf47c88f598714bb2596f7))
(k 7 10 0x7997f130b379887c6c79c5dd645c3ad463cceb89c3e52a711b7d8cb7c847c6c29e1ecb75ac46591779897d4c97a1f4b09f35d6d660cb5894353c3dd7012263252e34c64b2c53936f37c874c4cfb08f24cfa3250ecb136296adcbd0ef3598cb2972509b29e1ef375bdc2b69da1d4614751c4dd67d851a273b24f53658eb35c7d9cc5c9af138d875d1d4f1970f15b43cbc5387335cd65fc6de6cf))))))
(br 148
(br 131
(k 7 12 0x5591621c53956b18781a4d745956a951bcc25caf1567f0bf3f9529311a3f8ad498a964a8e7efb058cee1ecb0d7519475592622c67926fb2ad5217e58cec588b138bed6e29c49becaba1c0c4692632c53a34799ae7158851de68d5fbac1d73951864cdc5595375953102876592f35ce562d3)
(br 121
(br 54
(k 7 10 0x1a6ad102648b758ce44d9a63dc6badc21d4e6bb4d02648a91aed31f6898e66badc4ba6d637d1ae2cc75a9d522c5361d73d698d726d6e7512e818b323c9b1724390f555d64da9d0a093a8a150310faad2e4a3ac8712f4796e6b1664d84f4794ea313653ac6728d)
(k 7 12 0x226f91f275afc588eb0873ad6d4f0f28631cd326df214e8d59cbc4ed1acf15a2dcd3324428fa328e2b1be8658e34316264a6cd32289e8d3979ac25d92871965bbdc25ceb9e9f6b13a869a069090334e5e6b07164a1c428e2b11662dcd34d8eb40d3f6b8eb2073b22e87d6d4ea31034dbdc53a4a33ceb42afd1a57))
(br 101
(br 43
(k 6 10 0x939d73d087495a6ab8972cccf9384c56251d5e1e2047556cec7f9277d8a3102b175ce458840a5ceb5e95a12ef76484bd2f273ac59bdceb43)
(k 7 9 0x569a469a0433e4e2c475a4da612256a4cc9a19149da96296a1a060233d9248af44d939698a723c3fda68724d6621ca5a1f13296a9a86f74b84d91eb124dd6751ee878d328669bfc56a1eb77c840992a322e24def430758099255e1f134b8ff2fc9729c3fc819cac4b091f9ca4dd62f493a04933259f5f))
(br 91
(k 7 12 0xf728e8087164ac5360e6b128c1b5629b0f65593743539015f94b6bc0c8f839d2d3b53853d2daed30c935d461ec9c9ada63e4498d63fa4b5f0fa6b9b4af45835af42be067512e57a1e818ec35b1d360d67f43c404d63aabd57131226495a25e021f347324d74065e2bf0328d133e672fb)
(br 86
(k 7 11 0x28c6395624e6b5988d518af0fe46a8c3f926ab15e87a6df214659a3493167437bc4c5999e226ab9389b44c518d6d733ebe0af64a6c46829dfe8744ceaab1ee324d61b4af49ace87030b333c93438cf2be263249351849abc49acc49b3e5e126af20624d46aba1bec24cb346a721ee53b244da4e5ed3)
(k 7 12 0x14b0f73a8f746bac0ea5e9633735d360f73aacceba1c0c192a724d0e4edeed31a64e62644c2f48d53d6c12d1b25758d3053aa59e579233ada6b10852c86782b955672734d02bd2723ac91b4ca1c0e4a8d808819d73949421eeb9c881c8e4a8d1f634c468fefb3ae7292a05ae0d3408819ad1b6104ba1ccf469c433e262cccf818b37dce419e8d81c9592a3))))))
(br 124
(br 138
(k 6 9 0x4f93729d1342c6ccb0cba8ab489865d4ca34d851c8d135b823ceac969c9424d968991b3ed1332ca34d8fb0db135b865c5ca5a5f1b44da739)
(k 7 12 0x2dc5393e64a8c3f9364dd394b452937255bbcc197398d93989851c6c4e52d4968ef344c898854e63751468bf0b35694751c4e4ecf051961564e71b3ac09f51ac6ab4b064d65472792826e4a53a8c4396251bac54546cb10222e93489123a95136c4e731f075569d6978852768bcc52d65832d0b2d799472b2a5bce4af7))
(br 100
(br 172
(k 7 13 0x3dccf0d33cc9392ecb7b843cd38bb2d133cd1b538a949d9f3d1e633cf765a743ed46798f324a21c8f38b2d4a44d030d738bcd2e47d2591853a8c47a4ecb67ac4939e65b8cb2063cd434bcbc65a4f3d38891a5d2756891d2d2724628d6667c0e4b01)
(br 184
(k 7 10 0xf396c0421d5a32cb70cb4dea6d39cc544e9250fe538a733ce33b45e2a24679cb52580a8c1e665d14e234c34d279db2cf340e4a136a3c0cfb34c52a0e67bcc67b2e72b10f30cf9db2e5a2768bb2e62f7)
(k 7 12 0x26cfb34ccb23679880a3e8aa6cd365c5c808a5c04b14565a3dd1598867c567221e9b12e5eadd1b236fb3cc8ab4e7b2f14e598f729c7f33d963dd3f41caac556e1155b8af809ac81946799fcf71e6a723e809eecb1e6518a36584b94ef328d1acfaf829ccb7bcc453acc9cc55a73b)))
(br 94
(br 172
(k 7 11 0xa3202b725a103af9a72f9ebcc404595196e24ecf22e97c05962c50133de73905bcf54e197516785ba9d123aca334c69bcc79b2d6216f2f0f332c9b2de5f394f60285236136f31e69748d622aca38f865c3c96bcdeee923e49d9e51c1ad4a75936f37b875a4e81cec57c8c26d27659e61ec6b2cc9b81cbe0325)
(k 7 10 0x41c7badce923e93b2c74867cdd2d21f2579d1c1971fa2a5a9888fa8c8d8eb8fa9c678a32ce3ecb9c8cb1eef31370350cb749c7bb4e4b3b17ea58b12bc69c1d0a405155444d89b69ac457afe4a515d323))
(br 88
(k 7 10 0x15648d371334c146a723e36eb1d667a46cb14324b2734d4648d6e3accf24b2365c043ecd35291b6789cc6dd646ce94944dabe469f13d8d87da8cd3978e916e699372591b5c639a635c9b4b85bb5c389d29b9f92d7584dd1e461ac979c4e90659ae2e8dce4458e651c94658cb6996e26d461fdf63ec9b32c46dd2bf116a7259b54a2945448f1d68da9d4629d1665aa59ef3)
(k 7 11 0x34ccb9da2ef71a68d8eb8f88992751b2d9e44cd322e274cf9db2def0f23e28dee28d9e46e2e57a7c69a3626ccb0cbafcb43890b21207257b82fccbafaa59ef32069393b2ad6e0858fced2315f388b742cbc97a7b2765835d7d23485e649cf324e5b9e66b23e32e4ea39c893ceceb25e28ce6a5c8c97bcc2fd6e4ee4ea1c0e4b01)))))))
(br 150
(br 88
(br 107
(k 7 11 0x9f25c1cd5e4fb4c2028f758f3115319e6fb3ae6e1139cd2c2496efb1433891a69bae52a31d65b9e634cf32de521ccaf3ecf310b4a6464566e92c0caba2aeb47903246759258aa8ce92067592ef34ea6c42e8e256221139ac1cf33a489c46fa26aeb34d07444e98788399e8d23e4aab)
(br 121
(br 71
(k 6 9 0x53d431f2fb0a49cd6f070fb41e463e62e28e7310b399234dc0e4b6d1374959e3e4eb3ed8e558c745d9665216938cf398974daf451e464ba0ee9)
(k 7 13 0x2fccb11655997070935f9964fceb4dd0c80a6e3ad7e14a75cf52733d0165882d262619e8b2ac75afc45b2e0e7d206a78cf6587321481c0426e0663c957e27ccf12e93b1e262fcab0e255d0c39a52b70ab3fb4e0e6b09d12eab4d9962257e11655c460ee907c9fc970fe67a2c55a6e9f9987f27e4e1d204785a2ce2ab9f8a4a9e74a2d8efb))
(br 100
(k 6 10 0x34c2de266b146699d7071a640d6e9b0a550d5e6791f50d0775a3c3590733ceb3e88ba16952668599e7d1ace60d6a324d0226d3a2627d129b3a2e3dd273ac73a99751ecb)
(br 79
(k 6 9 0x1d71f44c3e556fb05299f0b47c9469a2622aab33df711105859a61ee8f31df6b71f68989b34e464bba4358cf7d8889add644475a273522289aa55707)
(br 128
(k 7 11 0x26e4667c0c23d9e4d47599e6990311e4957ca67242cd320685a3c69a6e4aa306b33d461ac46afdd622c47bac1c4d647c0d56252a30d6ab69c1c4d9f69d95734e52b71234798e4e65229449bac8519e1175352c9c43e6a41e5273408699d7531d652b1c948492269199e8b9a99c454fe4a447d4e4e759a649d2f6392cd6cb)
(k 7 13 0x44c83b4c13663c7df2cb2264d91e1371f65849916d32ae0eeb0b728da644c69c1ce955855bad1e28cb73a4d34d819f2344d162a546559f445a9442cab998c7a19cc3992354a6c1f556518a94d90b3d4e94792d970f))))))
(br 78
(br 136
(k 7 12 0x4553703206e941c649e7131d6555e615b3726f4753d557d879d2e273519279a0e7d86589f7d9cc7d8fb44d5643d96970bf79c0e661365990f65a5c2cc9b79c0def43065bce4a1e6f733e272709f3cc5198e52d5f557d8ad2ac59b3cf392c2c558ab8191332c1cde6fb67863bcc79a2411e4f79a944dce6cf15a4fc5616ef)
(br 124
(k 6 9 0x40cab2ccef26e77bcc3ee6e3cddea308d3dceb40d1e19ec951840d277b99e8f24eb379c945588abee6a3ee4e1571f4d92f0fb67bcddead)
(br 100
(k 6 8 0x216eb41c0f69b8188aa6dd6ad11e1ed366783d99f033adaea306b778ef4788f67846a8c819d64ba6daef30cf93a7242d279288726d5a1fc9b4b83ce4ecf12621c6b79a5ddecb)
(br 94
(k 7 12 0x57964469df0732ca190325d369393b77bcc5596642c56cb2b340c85bbd4620eb3116d7799350d6f310e40bbd97390f35f88fc9cb3aa63bc2d9614b398ce3bc2d6628c8f32d2f10135d37230d74693693bcc7985fa06e30b3589b42c26d46eb166f3a38f30a585a8cac94acb77c949184dbccd711340d1f4da4e77966b2e9)
(br 82
(k 6 9 0x10b3ad0310b49d0f92a72a324e8593343ddecb1378592742e260b381c2e4a58423c6b99c95def310f15701659e63cc97b2d1319e57bec3cd13b7c1e7335)
(k 7 12 0x2ceaf898af7d8af59ce5071665fbcc93a72cb19e0d713559663e8ab33ccb438b357ab425ceb1cde62bcb30cf85bbcfb3cc6796644d570721644d2f80929838fb67b2e723ec5799f1320e44cef3ed9e4f15759c9c839de7d9671556cd42cc819f691b5e722870335c51ce60e20f397985997e779f6899aef31e63cca308b2ae1f1383ce66a8d))))))
(br 103
(br 101
(k 7 11 0x48cfb07d51c4c4ce0e2b5f620256d9d0f899fc89a6e246bd26f35a49138b89a94a5ec0482ab43e95ac9a9c9c21c8f52891558abca456cdc2948193992569579cd4d470b1e66495a3ce4e24c93d4cf31023cd0f334b855902ad51bbc478f32b60a23c779cd923dd1349c731464bcec2ea2c25d7255c3d4aa9)
(br 121
(k 7 10 0x8b3ebbc44888bbcfabf22640e0e31dde6b0ef4b8a93bc891ad1622d8efb088a2d3e5188b94b5c1170b2a5279b89393756e162725746a8ca9948ad2a58eb309ac45279b90342c9bc9e4a24e9d8f7174bd45cd60252d11276a5c9dde8f)
(br 86
(k 7 11 0x42c89cd4899de26657a2735206ef7d88d75a4c94885c4d07216ef4083bd0f0b2169abad1ea3077c467a4960a47d073bcd751883ca483cd46bc4626ab2267d8359571393892a04c98590511ec95490331c2bcbd2541d1ab3)
(k 7 11 0x1de6b96703105599570b054becef458fb498a9599371926bc4ca907dccd3f0b3d9031379aa16fb10385c9481bbd1f111110b999cd5f6192a93be07072168990344e0e1571317a88c2dde10e46ca44e51189aadae2031341cef20a4dcab88b5d121025ea530135d7e0854e5031305ec051394a6f2720689aa44064a23e89ce6524966f0b599011de9488d6bc0c9abac8fa6e77a222a70127cc992c2d1ea3))))
(br 73
(br 148
(k 7 12 0x56c8d83bac2688157972fb32c2e4af40c4c469a6414bf20f135b996911075b823d5f3932d0727e32e0eb740c04518d306b69bae0e40c8fc2c1ad5f135b88512e7d65b24659662ce7e32c5491ab3378839f49b3f8b33ad072dcf9478b73e57ef30af598d38f8f925c7cadc7cb2cb30fe82abdf62731515eb389865a8c65cbc81c4e0ead)
(br 128
(k 6 10 0xcb10a2ea1c2eaac59bcc8d0c617459ab50e3bcfb286ad32d0744d5622de68115e5b99632e6a31877b2c2cccb56cd50e2045b9a6ef1dec723de6c9)
(br 138
(k 6 10 0x1133acfb839133ec55c1d5a811f67786345d3e1a477a055b110ef888912b50e3be2e2b51f55be4749114f834aac44e5e8156c142b66e638eb22ecb2b51ec9)
(k 7 10 0x34e2ec928621cab7d9d6f90d33ed6e3a53e32cd356c142695a1f6631f705a391f2231317247b2d9211e59a87251034796674cdc63c4de6f72224895a44cef32e2e14665a9491444ad558cb28f2527e3d966ad8287d90392a3c50e4a89b1c2d7054467a20a8f24abf44cdc2acc788845a06ab24ac7528a327f03222c744bbde70b))))
(br 68
(br 94
(k 7 11 0x9780b2c0e6b7528b757879afd37370d32067da269b5b8b3aa61cd6e970ae9b65ca4598b765849eb697b2da62cc5bb2d2e40d0b2ccd357874bec92c2c87b2cf31de48e4a79b4c928871ae03034da3c85a061fcd323e0e12785a3de623eef24e7f136404f377a5c79b4c3f8e64bc3d9642c8f9de6ba0279d848599620277c2cd62aea9c2e273911f9b877d5d6554e17255b9d2ab)
(br 70
(k 7 10 0x94adcd31d623c47a8c9b69875bdc51c2d6655c3c34cab9c93916669957070e69cade530111e42c4bbac47a6c889d2ab87905137291a6ab5bb5c4e49bc1443cabbbd5655d5563c46160f64dafcb331dee2dc6996e710d68986d41d473944652f3)
(k 7 11 0x113207013ea8c32e1e3ec736b87331c8179c446591f3dcc634cfb32e5279be435cf39b8f347825cfaf340c142dccb41e0279851a27399a8f322ad7888f31e6691ae799b60a16f1f7caac42ce649511a3885a1e72808b31cde6171808b387a8c87b2d722dc7b97e43b2c7dbcd8e19689a3e85a1c5ca2642dde1570b65c3d011373bc9cd26167bbccfaa5)))
(br 63
(br 138
(k 7 12 0xc711ea510799a26b70489ae8f5bc0c1ae639ec8f81a269b0d71929b20b1317f0b20a35e22fb9b885af480992a5479073ed1394a8c35d3e20ec92052a107578e6c92f41c592a54783255a74b1c52a3d36d30e6489012457a0915ea3d92cb23e26f117d888a8dde444e944e0e222e94d8d326b0120a74a451e17a9165877c4477a0e74a27351de65c155aab)
(br 128
(k 7 11 0x25d07055c4e0e811565192e2ad03838ab17e6ba8cb716e970f340d46699570746ca4798b73cccb4b8f3102a334ccb12243aae0ebd20679821e663be76a99e6cb4b851bccd332e0ec91364ec11f0b40af54628c83cd55632445cd5e6a5)
(k 7 9 0xbd32455c445b95a88844556ef3ede73f0639360a88851c7c9c9e64a4ab3ce22fb9f9ec7d87da27395b8a31565957a82a3e4a43cab888b711ebf10f4d91e77aac7d9de4797ec779a9432e4a7d8cb8fa261a665ae426e06c7268bf34ccb0f352a3c4d9a665ae67a3ec973e652f7)))
(br 128
(br 100
(k 6 10 0x13e57a049d8d35689765ae44bc31abdd61c497216a3659e60f3a5c8d1569a3c22aeb40e5e25de6c720e1a69b16e3791e97a8c51a5e83abd0a4bd0732cf31e665add2e16610aa357d0c69c1e0729)
(k 7 9 0x79a72510e24e47128a94454733890a4555a2cc63a7caf28ca58af89aae728120e28caf1cd6e4bc59916f314655c1cad24634e0e3ccab3ed2eb746ca448ec2234a249485b889155869abc5b8a34bd675311f2cce620e8f81aad022bc4296475a062150369c1c5192ecb15e398852cade52bd))
(k 6 10 0x49d133ee2274a2a9f22e444f9438b31a71f22afb8291347e52ad0d38f8b718f118992f16f1f1438fa3d96c911e638c77492931e26f3))))))))
(br 94
(br 146
(br 129
(br 107
(k 6 8 0xeb116bf142b7035c2d1669a3c7590b45a9c5390b34cf6b32022468f9494f24675d5c5b9d7538590b48e2a9b)
(k 7 12 0x2ac6b1d250ca55ba9c698e95295e43a868f0e985acc2de522de2a53d5785a6c8599e9110b4d8b713685a86a353966c914e1dea3358b7a18234b2a35984dcbd0b24e5193741d5619e91d3e16a190b59a045593697a16ef2b243a5226e5e918cf48e166b47c042adde14235a8d7e1163bcd6a529e77959a19cd4e4050b33c859a635a86a7a4ea520299a163bd9e7347847c2d661d6a72870111ef742d36f3))
(br 138
(k 7 11 0x7bc8d1313d479ae1ae8f858b789aaceb2a63be66758ef80899a3ca71d69b64b2c9385f9ee8f85acc1fd3642cef478952cc85a3d3e3ad23808673e491c044dbad92a31421fca30ef54cfe854d87f0ab6b9926b4a8af2dc9e99c5789b2ccce5bd1d014487527a26ccf4727c4a8f23ab244f4fed712a44c051ed3)
(br 147
(k 7 11 0x67a3cd7075898d66b9e63cd1eab0b17c901274bf1e656e168f52854e163bde68f67a8c2256e518a3779ae1deab3587c9d45789121d568947b4c1228f2dcab448a31de8722c559015b9467723e80a164049d518ef7987569a3d4a1dea987379a3d9ecb07ba3da63dde615c6b47cf733d963fc9b9ff3554ca9d2616b3)
(br 57
(br 133
(k 7 13 0x10f1535baac87b2c4795365b4ca314f55e6aa9aa23bc44c16923fc7f10f6594b77aaeca40477bced2a52925786b6994723153368b88a28fa483aa3da64dcff23d5e43c40c0546b30a723de646d960fe8f51b3c27de62cf1f33d46eb)
(k 7 11 0x80ccc7f8b73be670f0b38fb4c8f91f0ffa1c3d96eb11a47c6b4d9d6404b169c8c659534d8b7558ab17e77a8ccb4e8d714a4cd12e93ac9ea1e64b2c64a8d4e15669997391234d9970f09b34df29f35d6217e77a8c3f9decb67c6c8d9d63e523588d72fc6b8087f17e8d0f953adcef99813e53cd636d73bd9ef3))
(br 66
(br 77
(k 6 9 0x224858b6a70b3859477b923538fe18d12ff0a375a16699e629d0b8d95c3a8b348e022cc35c8cf97b90f3cc919a679cbd128f)
(k 7 10 0x6ba2c5793e1ae79a354eeb0809eeb75287b9d70143c75bcd4ecb1fe5786b9dd3e21632c6b7ba94af47b4c29453bac47b3e7a14eeb3265227cf3588873ac43ca5370cb4395e8f80a8c33d5e33c349d6a7468d71a48d0d627c8f3a8a33dceb538ac338d6af858295ee8f1ac57a25a6b3))
(br 156
(k 7 12 0x77116a726c4d996998b7458b7698cf7595e6b07f52843ee30b4d885a255ee90f355996216b332c99a2679aae1e1965bc4c6bbcc599ae99c2d162cd5e15e892c5a632dd60fe9d08f40abc42cef40a1d464f1462acb732c43a8cee46c87c4c43b2c6bbcc57a8ceb538af3ac75a347595e51c2c3ab4d662c452c2c5290ecb2cc42d0e57a8c3ab4d1e16448e369d1470111f7c86d91ac5362b)
(br 39
(k 6 11 0xd33ac42d66519a62ac6793aa3898d3216b3579d74710b5984ec4d9628dd614f1314659c2ceb55c3c599d669b5c29ca34087f1669135d3a0fe75a9c35eca3acd79ac2d563dc9e83a9fc96a535d1ef3)
(k 7 10 0xa727459b3c44d56598b715e8f699d7470a72743baa70b5592933d963dd670f0b33ad4e678eb1d2b34eb5c2ccd34789aa449b65c044d6162745ba3dee13a47cec4793ad73f859a7419e6aab23d1a1ae8b116b30fe1fd226ba3d9ef3))))))))
(br 138
(br 156
(k 7 11 0x3bc9b1aea71564d9a62c49eaac97b4dde8f1de0d68f69c1c97a7a34c9b112358faab89adc9a9365b9de0e679136b144e3642cb73be6626dd610ea126c9ea3da6cb035a0479648b242cd3599423d4216674395eef1de69c051e142670fe5921536136859a60ce8f77ac43bd5619c791651e7f21644ccb26f0b2bf1b77b3cfaa3)
(br 66
(k 6 10 0x406069b34c9a8b326c8f64a8c1fc6b6487fcd602cb23e89853a269f324d79894714e9f35ec227c698d39ab5c4db267b1b1de4a5a632c659fc51b4e6b07)
(k 7 11 0x44cd322644d3780a8c0d340d1ed79e8c935e6226e8f44c4d91efba8c6c08fa9cc53d649351fe47cbe02cb0fe519de6994734e521967f44c80a8cd39ac1c1572726c97bbc6bb4c77a8e3611e51b4e0e26ca49defb1134d8637d8f74f4eb4727c7da2626e060fe9569b5d015b9294059761)))
(br 130
(k 7 13 0x11310b44cfe47d0b2270f35d1243c89a06d753adc226a4add12678a733cb14f8a494f1f44e1e23dae47c879af1321e26cd36bcf50b1b11f678a733cba47c7fcc53d42b2c26eb0cf64e4dcab908a735c67c4c12f3567bee36f30cb9b91e5591b197274d531196558ab6bc7d1246c42d1b9e8ff98c3c81881cf636d7039cf636f3538733fc6b9e69aa246b9569721e6bcc562e9)
(br 122
(br 156
(k 7 10 0x808ef67a0477a748595367a5e2dccb898f342e7b2714669853a8dd685c7c2aca332d3a4f54e85c6c8588f8099e33ca724eb7a744499e5393a29c1ad470132d1f53b289d33e8b230d38390b34c55c4d6e0fa4bd226b11233cb359d028765847b3c8d2740e66b808cb23c93a16b36781db254e812854729)
(br 116
(k 5 7 0x48d0b0b791a5d2710b599132630b559454f5970f216d728a1cc9749e7af3)
(k 7 14 0x54d1b22e8f8b11de5ba5e5f45021693a05973d50e026ba8e29ccf648f941d6f292024056e24297839e6102c946c80adc908a78d87325c8f8ba4ef39e8f733c8d89b8b9013ce4f3d19628ccb939016990129d6f2924d8494864b2cf39e814f314fceb9ec6c8d864cf62e3250194b2c91a7e6791746e7af3398b73cc67b2c528cb67cf64e5d)))
(br 116
(k 6 8 0x2accb35c8dbcc35e3612f1b79cf465a8e44d234f83992e89aadaeb10e659a721eca524e57acd3e48cab2cdae1471724f370899bc6de70b22611e42dfeb34f893cdde6f7)
(br 66
(k 7 10 0xc926f010491665277856c9256cb32980ce4759a629c31b3e2628cd3778d733df71b1924a51b87867b25f642c51b3dde09bad8ff291d691966ff80b2c7da2654435d4f3d8d8cf0eb89a9c6795e6ef324243a5213ea334d623bd9e113519967f123adb4e0307)
(br 156
(k 7 10 0x659470b25c8d843a5ca365b3c22e91a4e87246679d6b165850d5b91d4cadca5470113a808b36796234ceb32e5e48c75ca51b51c1c2ae026791b2ac46cf6cf798539365915e4d9ac67a844eacc5884bd4d1b679f54613a99cbc9994f0f1fc758973ea364eb3d9713)
(k 7 9 0x75c046999e25ccf7d8fb51c6c87867b25f633dde1cc8ba269749e02cb0ef4062e938a71decf8dbcc6792f070cf8d90f4059651ccf4060e1d71746de63bc878eb80b2c67bcce6146798f711f0165a947990128c8f65b3e4e5d))))))))
(br 158
(br 130
(br 121
(k 7 14 0x5593cef2146ba4e8996727eb677a5c4cc7bdbc65887aad4e2adde169999746d47d2d0392853a7d038d9033be4ea51292b6a78794b7b810e6d47c960693acc949de1368dc0c8d9cd7e0db1b6b90b2e5661df0b12e3bcfb35cdab155cfc4fd4b1cc99a068f206b992903948214979ac4c1c47b39bec13e539cc979aa16d78d8b324a59916d732c47bbe4ecf)
(br 107
(k 7 11 0x1a61a7475bc6c7da0669a2623711558ab0b725d571b156d38fa242de0640c88bec4ba2aadc6d4624aa33a5562ac9b237151d28969ac4a59665c95622f4b698e91672527eb781851a073f08b46956971565b9a7158da9c56a4a8d87320669a3c8aaadd30b1562ce167da0652cab13f49e4b035190308d89aac9a91a494af93a8e36cf)
(br 135
(k 7 10 0x67972495292e61633e36a314314a8f928b1a95d214f430a7399371f8d8b707d67ab626ab11e749113a66226ca752b4c19f2f49626053a3e9693c94e985acc1b51245d5b2cd4e5b87d0ab36cc56242c2aeb2a4a244591eb11164292e4c4e6a75293349c999cc4bc4d9ecb)
(br 86
(k 7 12 0xb722e81aac26d6e46d271de53c0d573f0d3b3913818fb1f653c0e7e7b16e4f849bec77b4c49b2dfe15e932dc699d51e2dc7795ed3408479fc4796e930fe3aa6c3a9268714e24c7d997511973b3f9a5571509326d6e6586923e77a4c3a90346cd2a755a5c1274795f0b3a88b0db273dc7f91f032bd26b30fb4795644e362369710255d8d961ee51a4ecb23d0e3bc81a3692aaccb5c850c4cb33ed5ecf)
(k 7 10 0xaf06b23d5e852166992759c94499135791b40d56287035988da275b23f1523eb369c4427f1b859f646e2626c8a94eab22afb3be0614b1f69adc8183992f1b40d5622a93c0d661368f11b539667323eab69ba41352be971388869c7d277492742cd392856ccf548fb47d2e1a69b44e2b4919e8a9154dabe36023d4ad38fa4ee923e16f331465bc7df71112e1371f3ee2a09a9ece6fb67c6ec69f)))))
(br 138
(br 136
(br 58
(k 7 11 0x73a9aac3695e9377c6c23657a4ddf0b0733de3e196779cc5ba6a77a4e3611ecf2dcd715a54d5f4785338aaccb99bec6b91f4d88dbeca4c7d5285bac5593642d6616f377d90b538afaddae11ecf2dc5796e9b16e57a4c47aaddf03166479ae46c35e068f74829dd75f13655d4e3e11f1f40c9caaa6bc6dded3)
(k 7 12 0x26cb31a71f32c2accfaf95f5bbec858cf7d99669bbc57e3e75a160ef3e8fb67d8caf8d91b2bf1f0ef8dc5da6216699d6a72fc69c7c4d43892a5d5599efb99a7c3fca12acd23ad171de7d996870fb3bd16ab1f677b3cbaad1d62ddf623eeb26afb34d0e4d41cd1f0b678cb196eb34e2ec91337d9d62c6061f681cdc819a6ff4391b8b8fb1f675a068f11622ddf1b6783ecd43bd462a6666997556d7))
(k 7 10 0x18c8723692c2c92cec599a63accb2cc47b4cea32ca9b4d0e05d47aa59f2f27229cd78d87123e9b05d548eb4cce28f65c5c5699232c599aeeb0eb56864ab53b139782adde58cb1b3df69f1f6c90ab33c8b518cf42b5c5586b95efb3bd9e3ed92ad8d89f35ca38fb58a3c2bcd34f9af1b2167d8ef8daadd335))
(br 122
(br 136
(br 121
(k 6 11 0x43c3fcccd31df1b21eb325c45cef51a366989b32c8ba9cb3879173bd2f5b1decf236b3a2eeb1362ce865b91b77836ca6173f)
(k 7 13 0x55a2c9fadccf0cb47ca775853bacd3438eb14e58b2e2e1de3bd176594e59d6c8fbad5667c3c858fb3aebe4c453bad568b90b67a7c34d4e494b7498eb318eb1decb34d0e2cc57bac7d8b385d9c7d90b59cfe5226ceb2cc4994ecb8b88b23cef67b24758972ac4bbec2551e51bad621a71b22e46da6eb538b3ca454dd6ab8599ed7))
(br 148
(k 7 12 0x3accf34c5bcfc8592f494b109fce61669a05465b8eb2b6679d68165c0454e36759a634c939a681518a74fd6ed71667599e33d671d7174fcae45d3f13f59e8e22d265ba34daf30a359869a3caf7581cd470b67869c7d0bb391b3cc2eb2e2e152858a78d8877da8c36bce7ec9)
(br 100
(k 6 9 0x54d5b4fceb11e3ad9687051a3e4a978ef42d96cf19eb38eb33ea73b11e67867bad0fb392746e7ef30a97588f35c51a9e361d693acde612e712145d07d4994e67df59717)
(k 7 12 0x23caf33e722ae1e08f9ba92eb13b0f1962057e478d677ccde7251334f8ab87c7c4f83b91e539df0f5593f3bde71b03be66cb8091b878eb46c4797e659df3379c5c32c65bae5e4fc65c5dd2196cf928ab21e6bc5e3645d1b0eb8b9cc8da2e9779874a7c659ae3ae032f15639a4a978ab93bcecab1))))
(br 117
(br 154
(k 7 9 0x2870f3fc6b8cb7f9438793743de76f1924050f3265217e6b9ec479aed321ea7798a99acaba3c318a746b5d9e8528e19f0b8090b6b83593a53afccf4fde650c2ad4eb31562ad4e8f2164e94e67b5e1f4b)
(k 7 10 0xd31570b1368587369a92f321679c0c42e7233e026b8b335c8f879439f8a1c04a1bccd781ca45be1e27ef3a5a060d739d5cabc0c7995387d2e1654c87a3e7352da71109b3a88d42cd34986b95f4b4e8b3c2d9ec9))
(br 103
(k 7 10 0x1275988f2cd470b0a38992752d0b59996f70d746c39c2d4611ec965bbc5c90e43ce642d3549ca55087349d1e297352970b49d664a53f4cc64c9c3beb2948a72b67b9ac6daef30ef2cc588ef42d4a8f8088d4455a2fc3591eef2cde621729445af03)
(br 89
(k 7 11 0x43d2744c234c9809eed3057b24ea558af43e5251d0f1114e4ead315b9ac9dfe7bc2c23c6985a7e2e45261694a6b4b7b8a59d45c84394b4b47bdc9d286a5949ada9e1e4d4c993bcc3590e55927798f38888111e26d26751027f9265195a799ae2cb439fa365303)
(br 82
(k 7 12 0x42d112ca32cd340e227514632477c3d9656da62b30181d7c519a60e651b2c29d1f03808d305d47b2d933b1d29c8ac9d247a86ef8788f32d0380aac2acd34d8d32ac74a6dde224a11acef65839ccc27bdd1b1d2564d7035f93509d459264d5564f4e445a365ca1499a968da1e730abacc0d4e1c42349e6b1cd032caacbbc77ab73504fad91b2c48da06a72ed24b39de818add2d03889b51ef3)
(k 6 9 0x49cf74e50f146698b165c0421c9e52e6a3dcd3b3bcc55a521af112022bc4d9b55a1edaf2981888a5255a6c4990e46ce6234f61cd034dafc8889b2de5226a9d3db5de73f))))))))
(br 86
(br 130
(br 138
(k 7 12 0x23c972bc69b5c9b5b956751365191146da626efb44c6bb4ccb5b93747d311f68fa2665ccc8f9df49559fc40cd35b95746d1120669c5d56a72268591f8d92f5988fa271b55855a5c8765b3c859a64da3e659de47cef07cc6edb3742e8e2a489869cd5de1a7533ed36593a87dbfc3e8ef4389b3bc8fb2cfeab348fb2272f14e7d8a789c6d0293)
(br 103
(k 7 12 0x11a9331d1b0af93a923ed0b24ecb98863aa455996efa28cb0d792bcc8dbec639568d8ab538932acf7139a9d4639f649d96799132bc2ae26d78d93f15f53216478d78da1455966658cb46d272792d443cc6bc6c59a970b40e4a28d0b8f80f6af4891ab312740d02a323679a4c43972cb126469031af1b48aae2615eb332cab10e57a4df729)
(br 148
(k 7 11 0x13f206a18fb9f9ecb31a65989b47cfb32d6ef701a53fa1c0d5627e852a4164694fe87033d8a1c0df22268faad2ea72066989b47cfb9f8d3133659a7671ff0315f3f3d91332d2e3ed1347c3ed133fbcc7d8fa4dadc8fa66cb1f6af7c91f1e685a26819b489abd6693)
(k 7 11 0x42cf70b30ff34a4e8b1f08f31c4798e6b7b88112eab5391b44c92bdc3dd272bd670b156439371f49d4443857c0cf64b8cb25cd32364b9a6938f8499370334c7cb2c09e8779a06b31a71f0f649d66fb7b89395192acc639563a5662e4c73dcc61675))))
(br 138
(br 154
(br 100
(k 6 7 0x25f012964ddeefb19659946759a7071ae1d7074390125e83db55e3ec4f926b325e87296a8b5d9f13)
(k 7 13 0x4dc8d9d749142690cf2ae367d8979de32cfecf2ae26f90fb3bc59cddd25262624cab11b89b3eda751de272a37d8d38388baccef15e51bed11035d9ea334dde7dc6c3accf519662cda707a58d323675b3e5e26efb7b87d94b67ccc24df64a54667abc1aeeb67cbc67838b3cd633dde538ab33daf1b1d6699663bd5667c1e2681))
(br 124
(k 6 11 0x146fb196559271323e599f619ea32acb389c9c48d034bc59bde4a7d851e5297db62640d1f3ec63c4cba9b1963ed1331956b7067975464cd967d94908da8d9e55ce626ef)
(k 7 11 0x16f131a707103539ae25ed383a2633c3f96e937d97440e5e3edee15f532be4987d26c6b9c56f03899d46996e35c87778b73489b13e52d56d31a694a4b6110e6795749077b3caba58ab74d54ba11e599ae2acb343cdca73bc659f65263e13eb334c7d9969326e6ef73ac44898811e55e2149724cd243857851beccb438714dca4ba41d2509b81cbc8f8a732e62f716d57c4ceac9)))
(br 148
(k 7 11 0x167013dca7136539668d0f7659a63dd6693166658a332469858a32cd1acf034a4d2a2cccb43a2642cf332cd333c46acdef6f24610e57a04f95187f33c8718e9b166af89ce43ce7e368f72bd661e67bcd59e14659b3c930fe5bbcdf34b06bd2d131d821eaeb380836a6cb341c4dc4d262ac934fc5d047a9c93aba7e7b15654d5f4dbe446ace8703)
(br 124
(k 5 8 0x47c2ac932ce2640ccb3ad0ecf1e6759366592759bdc579568f9ee143132cd2714655bbd9e9d)
(br 100
(k 6 8 0x3ae3e859d4818cb8390375a7481903838579ac8f91f4b15f03758a31ac81a1d6701206659664989d1d657a4e263cc81acceb1d6cb43893a070127546cf)
(k 7 12 0x1e6659569d13a7b13aeb0579d5662747575c2c758f359bdc65a0e1ac8f758872bd67010cb2cc57a4c24c9e42bacea284b315659946d74e90732c8f15e2150eb380b3c3ae1618eeb1e6b37b8b915651b5c5386b899aeeb67a028d0f67594b3ae3e858eb40d2f12713678eb2cc5cd2d0316681e35ee33c67bacf316667c9c67c0d3b11))))))
(br 78
(br 146
(br 190
(br 119
(k 6 8 0x399270b1d31322a35e262ac1cd3ecf85a8c83a2a0c939c6d9e2c44390f39a948399ec999b2c5199e2ac85a8c35d1651b3e9642c0ed9e33d973339bcc4462a3260e324acbcd4a3cca31628f35d9f03)
(br 133
(k 6 11 0x499668f3a4b39aef30bf35cb37993ca78eb28d1b9b91b3ae7635ccb998cf23eab2cc59b5e96731374ceab151d279ce452d7e32447ccd39a79336b864d544388f5288f7587b28c8f204a559d666f03)
(k 7 11 0xa344c5f873479aef30ee479ae22c52a0e7c9ad7f0322a35cf3919f26493906d79cfcaba7f03948a522b1b44cf31f2404c935e2b03afa6c659e68992333c998af80c1c5596641c9499e8f758f719eeb658bf29435bac1ed9e1ad1ad7798f47b86b17e8f2cc99b5de64fa590f48ca5ca475a47010f33acab8381fcd6f35f85fb3c5fbadae65ccce735)))
(br 182
(br 154
(k 7 9 0x3cc33d96b124685a36a32671319635cb332ca355864b2c75a3cb335d9e33c59a346791aeb21cb920e99b5de74b14b2fdd617ea5bad1e21687a0eeb2971b5190f19f1b19e75ccd9643d1b20e7588f32cbf49ccc0bf46dbe6623cd767d2de673)
(k 7 12 0x87136f31aecf09b9182ae8f0748ccf79d9435d4643d962cf0b40cba4042fccf39936f31034d89b51b5d621e6206f74792f65a4c558f34d996b13a8559aeb12fc58a2651ce45191e799af0346ca433c42e96eb47826e2aeb10b539364a5ae67c0d460eb4db5c5391ecf79907454cf3ad96c909b48d1322691a7cc95184fc6ceb40d1e0f73591e8d3bc81a6de6f9))
(k 7 11 0xf326a3bdf3133a44d9ae658eb32c758ef99a36f35f879a1711749cc3dce95986baac7cc6c5f956679670b5184595667bbc8f35cb3798c92931108f528f7679673565c9c7c867a8caabce2250d61556523a491324a78f7a1bcc58b5ecb03)))
(br 138
(br 182
(k 7 13 0x7dbe427d3935df6b12267c889cd5ae2c5013265e236ef3ed134a427c9aa52d77d887236af26cd777ac47d9de3bc9b2be26f932672a325e649133ee523ec55bbc51a265986ba8d622cd9e559c66b071f68987108f808a7cd5f64cddf3958992cb226658d71d646e9)
(k 7 12 0xe913e649ae80a8ccb1f294bed132521d2519378dbee721aeb1326a29b11194865a6efb44e730b2228d99614f51ce6263eccb44c28cb344dae71839134bc75c1c58992cb80cd48892f2368199646c6751a5f1111351be67241c8d88799b2c3ed3e6ba02a30d751c4e6aef))
(k 7 11 0x3cce9217390cb3cc83996555e7653890732c48ecaf3a292374ac444c8f1568f99ea319ef39cbe420ed72caf35891b0e70717d8b96db3bcd1a46c80b2d072e8a18f332e4e8114625e0e5945f92f6d79a36c23cc4bccf659132176d51a049f9f25d20e2cf13798d744c48ece7cdb5468d9cca426693c4e7294851ce474c9eaa1e687d0cef1160aba1ccc559d71f87a368a4cc972670f25299bcefb11)))
(br 70
(br 146
(br 190
(br 129
(k 7 11 0x3246b99253de70b3dccf2167b90b33d927502ad0e42ce68f26de621667a9c9b6484dc2ccf6bac42dd2226ca741c51acd925544797e59d2de655d3f11e51d2daf290ee5f8529654e4d8ef2fc77a8c94957073589b252a36b87b28d660e62d9c45196467a0eb1059ceeceaf8eb26eae1aecf3acb3a5ca51f01)
(br 57
(k 7 10 0x41cbf35c5f8d317e47bccd758ca4162ab8d9d6252931366bac5a71f077a8e36146d77586b266a5a3677a3c4a546d779b3c518ef1ae5f9df337990769841d335f907a5cd5d701126558eb3589f28ccf4792321f3131c4faad3614655a2451b3dde1d69b6b8eb23ce928d670b)
(br 66
(k 6 10 0x34ceb1a65993623cb94987ba6c88a9dd67509113f75c3c4590f3dceb598912fecef3538f717e9321e79a9d372914634cf3529aeb1)
(br 156
(k 7 12 0x64bcc839f2d328d13083aad0e6bac4519354ede6cf0ab2cca39da4648da71f1a6898a7c4cb1798d751ca4699e63ccab33cce3cd270b1e655a1e6986bc1d470126642d0f47c5986b6bbcc9ac1e968990133d1f42d46eb)
(k 6 9 0x11f33cf70a72ccab79a24759922ae6b011e64d957290d7519d635de634c4f94ef35c8b31aed3162858877b8d72ce52f309abcd124d4ea94bad1e26a94b5c8993575c3c1d7358593f94bcd564f)))))
(br 129
(k 7 12 0x1ed4e828f3324d758ccc4dbdc33d9235e0b0b0bf399365588726d1e6b85ccbd93010ff3ad135397e17f554c5362fd0735843c1c79cdd1e25f574fd663cceb19279b1c28c8f55a3617eb71122ca3d3693a19af29)
(br 57
(k 6 9 0x5fc6c8d8d769855c1de6b114b798bf43cff7584f97e6b0ae2fcd6b316235b5e4701146798bf146d7758ef2fc6b23cd78db3c638a3678c74d88933dde48ceb33dae19ea331d670b)
(br 66
(k 6 10 0x116759073ada6a70f734d4e4797229dd6931ae1d68747a8c3a8b97b8b967907808a73ac9394acc2e5ee11e7fb26023ac799d72f11e5fa4e529b)
(k 7 11 0xb324c9b1e6b91d64da3c67a0223d267ca6aab0eb26af39b8d73ad1e14ed309abad26f35c94743cacaca9ac2d564f26a9498e74841e6691b4c49bcc55c4c67bac67852d1e51bacff9ac2c9e13623d472908735d13678a734ca3226ab296b38390723ca375cd45891394be45739)))))
(br 122
(br 182
(k 6 11 0x8da46b120a850f382c84919f33916e23de62dd0733c838cf4fde63ed6e973890146c8d8b328df675917070cf2cea233d16f32263993f4dadd0a1f659acf130a72ccd73ed079fa8e7329)
(k 7 10 0x35d13374bcf74cc3cd6288c848886bc45121571111b3adaea73a563312023cd9e41c679d72f48c97a46f3588f31e6b142853c3cf30eb879e6b188d1444d92809ae2fcc935e362a4539c49ba7ed7888eb34c599a6c927ed7838a5c4c9da9e9ba7e570cf7d9ae1746b9c4a79ad4e4fccf3ad7f3316e2a48ba7e97a892f69c1de729))
(k 6 9 0x3ec6bc4c4a5f61af2989adc4789733ce2429ae3e4b133df71b2166790b33d290931262ed259f1b7d9350db2989bcc44e66859330d743d1e55c2e62e9)))
(br 130
(k 7 10 0xd71157d885cc4819ae87ca626b732c4a59e4cca4a6b378a9291494d5af150712166acf89c6c4844999f297d828f358db3c3699f2989bcc4c6162ac4de167da264de369f1de9ba364dc479573185849936c72ae2631cb74cc3ac6df7471139ab5e2ae9)
(br 124
(k 5 7 0x4d5f61766e2c33789c6d2f137518b732c499373fa8df6156b728c77b3e2739)
(k 7 11 0x1d3310ab519237d9233bd0b67ce4779f6266cf89844dd6cf9784e546ef0ef1c59f138d9961d47f1a6931a6388ef89aac99a36cf839d244c809af2f27227df627e264dd136bc6c4cd2f80b2c35d0a32cd344e729b8eb32c99a26ab22e67889a2d56a338c1c2ad4632cc72acea31c839f689aad3e2adaee958cd41631b0d732d63397d85bb5c7d8c7b395781ce62628ccf1fc35d62a91133a8a36bade0f29)))))))))))
(br 116
(br 123
(br 122
(br 100
(k 7 11 0x11547849c555e63bec22e94c555ea306b8f90d31e264450d14b1547894c2d1110e9dc5497a528ac354ed318e1ecc70f6ffad9231a72b22afb2f87fc8c98a530b5390d4a52d89acc14b27aea7a25c4922285a2e8f166ff98846ace5243e5a1279ea942dc712367a94a5e1a19443a525743496a1a1a68736a3e2acb)
(br 94
(k 6 7 0x89a6caf32c42cceb310d518ff217252570d59a7c518a5659453fd6628cb332e1a2469b136b332e430f)
(k 7 10 0x1a68f8acf431d1bafd74ba9f12ea893148c9718e25caeb3489314f4599970f88a34498af4d885cc5156588aa4c47a6ca34f8a325a98a2acb87ac42369b87889a6c89b2c436e232e1ea324a89a1e8a94186b4e763ecd312589a2a86cac435a70f43865cf4276a34ad960a387b2e7b1b121a0a742cccb9e92ba0c362ea5)))
(br 127
(br 134
(k 7 10 0x31c94c3c5bcac899270b05fcad162d32b4dc0c4d935129a1a6c949ee26324872829a9d4a1af5292829aa527b958ad26aa09d4a8af4326bb2985acc1d526214479361d49149d2c64d75f2256a39d49132566cb)
(k 6 10 0xb305697a63c4d3608d3d97b132425ec2d6665cd44992324c3e531ae8c742c4d034d85ec2c5c4bd85a7c1ee26484a1d76170f1f25291a10f435ecad6644c932cc9e91aae8b393cac59c3d9725))
(br 137
(br 99
(k 7 9 0xad16617c919f29f4da349499232465bce232d0ea7c83ba2ccb2bd6227c9123e4fa1e9b46c94459361e68d43caf5989f26a9326a910a622de665a1c4fa1e9b2bdf30d07f49843a1e8b24c9490ecb5890f1264dd1df22ccb734d9315)
(br 78
(k 6 11 0x2f4c90af649e7110bd2b2a2985034d8f9488b113659af55e0d327a062ce4f4552c9432d2e2528d2f56657434cf7457c969505211a693d154b0d19210f51d143ed25f22bc752c457b265315)
(br 50
(k 6 11 0xad2bcb32f42957b2507d32d625292956c5427de613ed332d622cd7b2d0d62dc9f69821e95d14fa48be43ce3e22e1ea56586494b0f0d685a7d66454529415153564acd5f0d)
(k 7 11 0x43c929f2af252598757c821ea2f90a51d53f1150482145649e71f08725ca5a08c92de530f24e9687126d6669a7ebe4a5111a61f56ef928a3eb24a2aa24ad0fa0a94da324326823262226c5e94a64ace6b5b24e5b89d97b1b4dbe55f0d))))
(br 87
(k 7 12 0x26ef917f270a764c5449451c354a4dc47a4e2b0b1f25297a2dca5488f95699303095ac495a9426a94c9d374ed175192749b262afb0c9818455927ca1d2921e4d61abd95822ec93e62a10e8bb248ba94bd86cac4d5298abec4387117b2547c2e4eb3)
(br 82
(k 7 13 0x20627693c2c23de7039b82975979c2c146bf79c0c6991742cf35991765c9d3a40c87b2e372523643a76146bf11ed321e95b2cfa2fc570b334d031967d1926d4395349e2e34cc99da3e7a28c3e4fad31a659c9d3b1512b4d8928f93dafde61e6bf51864a8d962b6a70aa9b2ba7c8c98ab2da62169321664a8c1ad1ed308727ce25183a9b51eb30ea5652221c7728a8f64b2e4f0d)
(k 7 9 0x19234c4ae2eb37ccb4499a613e69be48d13e47b256665c3434e1e818b732c7d2b62a43cbf25ab127c24d96578d888b4c8aacc1a70f46c944ad2669b2d1e15b1119681be488a5a1a691c3d0392a358e9b))))))
(br 105
(br 122
(br 100
(k 7 9 0x3494aa310d2ba6c8d8adc7e1a83a4c8695d07387cf44ee7b0d8da9c27e368691b435e64e6530b026cfb4587889a6ca72ba9ea7e3627cb326d0744e5ac514e498ba23d4a14a4ecba8f46e7a4ec23cfe4a912f94a65a112225f3394a61b15)
(br 82
(k 7 10 0x6b20a79a8c8da1a9b073878fe27aac27af388a0a9308d8d93986882c6c86a365592346ce70f9ea9c5747f29d56868d727cab3cd110cb35e7b058dc2c85a1e2761c45987cf5418683f21c87aae420e2f388a749e843d1f3d2750e4ac9d21f3d55837a2444a1c87aadf315)
(br 70
(k 7 11 0x35c26e7ef32432325618ab348e73130d78d8b34fe730b045a3655cb6de2ac1aeb655cb51b9cc1c4f6364a423eab8793f8dcf50da88b7095cc63e5452983a4c4f956c596c1493a6643c9f23e53bce431113a28e49c6c79cb448d1b83ce65213f1b43cb6ce58af9)
(k 7 9 0x1567d1567993e85a530d22a24c43957159e89d24cabae97446d8a4b4969755629c86a256e0bf1b49c4ae5b3112b96c1d27050f341d0549841e3686a4e522758a15e5b9572b1965393355c3c4ad3ba389b44ca78da7e2af9))))
(br 130
(br 107
(k 7 10 0xab0e655a0629636a715d5590d4a6060a54fc348f9382bd12ab27c5794e4f9492073d47a96370b13641c49ea2a58689b2dd074c4e611b0721e2be5a8955ac429ca326c7d0fa9f296362623eadc9e93d524faa54792d1133129496a7a10eb1a49f55715)
(br 137
(k 6 8 0x7d62a7c95852c7e1f0d13e26c8aa7d8a21e9527d62c72062a55d40d15a3899cb50325b1595929089a3b14b114b1f12db5c561eab)
(k 7 12 0x47c56a2e15a5f254cb27aef95c544555b031629498e4445d55c3c9e84acda2247f3ec551e0438ff0f3ec555614f3d12b47c2c8f88f2ae7a47e1b0f23f1b0fa14987a3cab46e7b159da94538c529d667787f42c47c565641ca720e25a951f656b120e15a7f27a56a4e5715a2abc7c912598b305151f1549bbd5e46c1f51222477996939ea3c8588f8fc354b27)))
(br 124
(k 7 11 0x2acfb1310349c26d8f13469032672711ba38919489129667134ec94649079489b58cb44e62693c344dcef8da5643c59a7c29e1ac911b45d3a32cfa45c65c6e1aa59d8b310e2753eef09d599dea59386486d4d89f3255e0de4f8fe7521d4b0d07552a742ae8aa4a1e2768e21c3be6aab9c9f62715)
(br 131
(k 6 10 0x2b42b55713064a75292ae2627455ac5af2d0ab5784b4ad55cd443b25298991b27456a632926a94a22ab6bc545049aa52506176d21612339949298ad6daf0d)
(br 129
(k 7 11 0xaf19244cd758897c4e532d08d2c5ae35c565e646daea752898c4c5999227e8d5393158b5e52095cec59c9d1ea5166af14e9883a93a8f5289d59b5e17250799236ba954e44c2bd925893f53b5e5211ea5166af053cb635a9d4a5995ed785c346b856cc4d788838a629b0b794c4c256365393b4d96ed758824d4eaf07b9d88789a629b10d46d4e46d364eb5d9225e9d1534ee1a4eb24326626bc454b15)
(k 6 11 0x2172714e4861657ca8a426d8fc354a49c4fe5b112568fa3613a26c9f58cb5219185651236c7c35a36b19f86d2232152c35aef3))))))
(br 129
(br 138
(br 107
(k 6 13 0x22c263294dc441f65214f3728e9b47c141f56e1294b692779f51e868479f53a48d1151e364ec9b15277c6c9d51ac459894a2d6e09192a7494c3536c91160fa9ea6c4ecfea38d90b8693d28d3aa5)
(k 7 11 0x15a515bc14175563a8ab56c4447a365f96eb115ac90779f5564450b16e47c14256ef88a16ab45a364351b216548b126ca75ba2c495f264a169d9da943ed2b5b883a570f5894a3ec62a9c62acc4e94f86a6d921f2932c44eb24479f658864ab526b71f258992c515a82bbe8aaf25a4e858d1c933143ea5a57ade52126c721e1de8b46d5a96aae0a0ad49b143e95ab77c95f2beaf15ec513626c9357add9313))
(br 133
(br 134
(k 6 8 0x1211672714e17ac9598913254aaf1254d88b5f8a548d4e51c912b43d8ea53b2566ff12b46d254d89b29caf45a461fe8b14a9d2bd66d7)
(k 7 12 0x11117e4e53646c9d6b858b5c2adfe3250f4d83c9169b6ba340fed722d36bd9889b2522f53ad717a2528d324bd4593aff1925eabd6617a8f11e77aac438ea558b335c9b5ebfc1413a9629b6bc6c43cd79e93d2257aaf2b2595110f36bd66ee91a754b251662373d4954a294b393812529d1f3db4c6c94acdae2ae6305))
(br 98
(k 6 10 0x7f9d457877aad312cdff110af6489b059cdd133bd92af88cb4469922cc3f91e4a61eab7f82cd3f4e51a3253b294d8f93255f250912b6629e93d1132ce1e7988d48ca6ba21e9b18e55c4c56abe5b05)
(br 148
(k 7 11 0x43c21e48a7567132865b87527f0f14e4eb2536325430bf2ceba8d48bfc5149117ac94d9f20c949a6d66af09b4e85546859a35222cebad71132ce1e799ae24d222fca1a6c2ddf313286a716e7ca4e8b050a713653cfc3484695d22b37f848a762613f5ba9c27691a7f6d4da4e9d6b89b29c49acd0757c345e992588b33ed070b364d0e8a2cc48bee4e24d0789851936c91228d1239d9234dac5af2d)
(br 153
(k 6 10 0x3e488c4cd727a3fd1a22d7a50d133fd560c945bfc45a9487992af35d621ff1148c1e711a1a4e77a947995f89be53b252562ae1e7988f10f89aac87bfd4f05)
(k 7 11 0x2564ad3744cd78dd0495d15310a52bc91a6e8a20f1b9cc3411b95a1aaf4d86b21a9b6bcb41164db5ca1c354a43cf3246598ef26d4ad74357a236d7888879e6a513f87a36ff2bc8db5e0a17e43d4e49905247254d92b49556ff125435364351621af35fa9429cef87abc46e0a8692307f4ea964a24b2d4dc9d43492a0b1b51b5d633d))))))
(br 135
(br 101
(br 122
(k 7 12 0x88aac4ed92559fc7f8519de362ac5e88955cc5153fc2c6497a0899e91b512227955891cf5fe1931548e1a42cada473d8da9c46885c8d7a48d330ee88c2d1552a742ae7a31e5a28c8b20a86d454a28e58e167311285a8c1cd118d98e1cd573398a465141cd36236672d0209567346a1a0e68d96d45f22a30d222ab2762ab1)
(k 6 10 0xb17c82dd63632c70b82a6c9292986a0a11b291f4488a8a6d630d2a3157cc4c275e63e62a23c4494eab46e0a11f9dd451b22c8d94645ac49d86a94919664950d16691cf54e22c7348d622ce16ff))
(br 89
(k 7 9 0x4db2486a952310d64957130ea3fd275e8ff35c638ee91468a58aa747991a11b13558f5444ff12b7fb2486c51ea28cf62a4c5458458f69d0c545aae2644cf579a9c2b3291ae4c54aab8281be4aa70735398aab14a5ea229d7a888bd43698a17a3a9b5164a4bd57c95ff0b)
(br 85
(br 137
(k 6 11 0x23ebd24a86ac44356214e4ebd50d52d04435fe83ca44c51b20f5122c94a5d4e5892d2a28941c43cc58b0511f2a3314a60a0f62996f2986be483a524a4ad4b60a3bc94addf315)
(k 7 11 0xb13160e77abc9d93a53a9429e0ad71339590549686ff0735293d888a5444f94e83bd0c4b90739d446ba6283aa562136734cd4e444f962bd44c41ce6299bfe4a35c6bcc444aa298a960a0a79ea22565514e64aa50d729e6626ca73988f51cc5ea414a51334adeb118ac2c3e51f4d892a724bd6d4e4b60ef3))
(br 81
(k 6 10 0x12913622a89116b129e270d07cc561a3e507949131ea3d5137ca9c82a53073be3614ef53be16af21a4a54182888a5282a34a5029677517aa0a77ac636d7)
(k 7 11 0x45bfe4a8a833af5eb230ff11a545435ecc64a8a9170d729e62bd7a9292953125315829cc116b131476315fe4352921a43652f91f23253b155788d22a4a51a9d05b90f157c83e8eab72348fa1e0ac563c4c29d4a41dea89885a2c58a5c869ea734d98ef3)))))
(br 138
(k 7 12 0x658b724c65956499f4348fa24d232d11b3ed1c1f4691d556ad89c1432464956af15a4ea6c1569d338af1369d49a444f90e65935559f626f90c99385b99255cccb357825222e6a7d5884f9565b9f5f3392364a53b4732626fb1298999627df61629d27e222dc32d2644d6e912269f7c84dacd92f5)
(br 141
(br 73
(k 6 9 0x94bd50d105899ea7fa5c1f494a35ff3111a629fe3fc3bde7133e8bf44c899fecb3bd223bd5e4e43fd960fe57ce6272909f326ba2bb134282764a86c4cf59cc7d36f9)
(k 7 11 0x3247a9feab0ff226798f388bd51a3cc47d4789a6c9f222495feab7c8f32269b64a747987f8ad98e3f134d8f91357c91382becf34f84ba52ff1fe7ac440eb134bc147995a9cbe556c520a4a5ea07ca7e5fa8bd5e63fc47bd5963e4af1524bbd4468f93ebfd56b1))
(k 5 7 0x7aca4c91eb130f594992ff1fe3144f88d79a75eb110b344ccb3d42cd1a89bce530d)))))))
(br 124
(br 138
(br 101
(br 105
(k 7 11 0x9cc345990e23d932521a4e5013250e1bc67528c746c95a0361267393ec4c44d2b9790d87bac9290124abd2462c67697c34ae21b2f2032536bfc99a3692a5e4cd2f3e89528d2f9690f3261a166479339ca24175365192a7f5ebd428c6b4990528d1e4aca344d421567f20a933e83fd852b1d)
(br 119
(k 4 4 0xc746c24e36ff2362c61ef5)
(br 91
(k 5 7 0x2463ee36ff12387a36f52a24588e95b1b22d8e4a5ef13)
(br 77
(k 7 10 0x1474bd3b276a3c4d2311b1259da52f78992c9692f759251265d2b6375305d47a5e2254a64a8c759234ac75c7c8dc4cfa3ad13568ad236518a37b95e1a8ecd4476264adea4bc87a5e28e36f54aeaa28d5348c75a3b2b0da24c7f2ebd51e08752cb452922bd2b463c763e1473923e5fc6e1b51)
(k 6 9 0x7b8cf8d9f4ff12a43443d62679f54624ccf56bac8d9561f475a369167c7418e932ac67956911ee87898932adfe18e55856b1d0f130d248a3aff22644e1e8dbd6a27f)))))
(br 91
(k 7 13 0x8d945545393dd1b0d22147d2ea0ac74dc4c26cff9b8bd14e4152628f61445371d9588d82b4fa48c6e0a9322c54d5f8da6e270325227c8992b4de0b1db0905193134288ec151356a2218c0a2af89ca672fb0af4a94b414a50934abd65625ef5538509eca723a809926b89b4c8e9a63ed46137370934a8d72b47cefa589fcad1f828ad4942b5022951d448f24886b3ece626ab)
(br 86
(br 77
(k 6 8 0x3dc639378dc4c759eeb308f4bdd63dd132442b9a55e930eb44e4a1d65e3fcc73487fa36798eb2475a064951b1d68ec4696828794948f9fe9bc6e26ab)
(k 7 12 0x1667dc74ff14628d5e97a37130b347cfb51867cac9cbee9623ecf97867cbc1acaf97d9f1b89bac758cf28cab899f6123254bd67270af28df624c0b2812755ea324a24636ab899fc1eeb32adfe24cfb0f23dd032572f408d2b3578af13957a4c33cfa43a4a24c8b97acc46cfa34aae2623cb6a1d253dc25ca7034d45538da4d9e4d5571318e679672f75b1444d56ef))
(br 81
(br 105
(k 7 10 0x3d43d5930d087a2f39808f53ad3b14b2792acc7ba3646cf77588dbd4eb538a5276af25eeb59857c8d170fe8bc6d373707d88a4a059a59f6721567d46d252964e296872ac3faf5ea8ebbc7793e434b0c74c99783594259a7497c349d97a559f67215f86b264b13)
(k 7 12 0x8da731317e59a1a166692228da727d8f8bf7d89d23b1b0fb3989bac2ce028991f3ed138d91f8885997eeb44e4b272067d9254e6267f21e8091d13a42c049bc6d251d689ce57a13a6f1127ba3c88a4abf528891124293aaf64a6cef))
(br 71
(br 146
(k 6 11 0x912964f2b7bacc0962ca96767f98b0312d275ea4892f4d98aeb025e7bc9e1a4e9d43de4ebda28c913e27cc94397497a96bd7a9234ad2716964a572f13b95bdd4ad3)
(k 7 11 0x3ac33dd655c9c819567f12b474c975b147aa3e2c4c72acbe1269dc0e6e9b3bc25656778648af5ecdc579d72b97830c752782b4c7d9de17efb1f64d527759a7014e877a752d528fb3bc3bd2b69c9c819a6ff20247d2b939364ada6eb3e9273bcd3079599a69d7a84996655a6c95b4c6790355a543acb334cea3ad9f2f1d681afe3b11))
(k 7 11 0xfb3ac2555609d648f752a3b03afa6c7aa3ac51ea4bd3759b4c599366992f779f62cceb9683fd136389357bec07d6795f139a98aeb25a3ea1a4f9923ecef44d7a4143ae6ef713e64c4d8e9b1ea3d52f9b90d3d54e2f5273fcf5778c917a64a6ca721a1394d9fcfa9f89b4e3685))))))
(br 123
(br 146
(br 174
(br 121
(k 7 12 0xa762d15272364ea6c0c28f6999628c9d5f8b39389d31ca2a4eb389a9427626215275093549c5994ec54090d4a4c534827cbd4284d9ed3a40d649392f4d98b451026911a4d9a6a530bac598bf32c27acc59a9d1a21c43c0c854d89b29c0de6d5289b32c5b4dd1a4ea3da6b9)
(k 7 10 0x3ac47b4ccb1d69187b32e26b31a64fd3b10a519664ed0dd623c1dd47134dc75a26b3a3a7c3fd96126599d486a1ca1996cf759431361a56747898a744cb316e49a6e06ad0d332dfe40d5e137030b326d1e49b4c99b2d724ec4ed1e51c9c99a862ce4f1113bac88d5cc7dd701))
(br 150
(k 7 12 0x34cf31967987999659a6ceba196e4c4b93ada66116e46cb92f536405594684c50ecb21a9b23c4facda6852561729328e8634d6646ca7c04f329ead4dc0c0af2951e8b818b77989d2b5031375fbacf35188f6990310e45d1f2b0a323d1a4350e5e95b8bbac9bbcd6727)
(br 162
(br 94
(k 5 7 0xeb46c358cb14381a6e372b21a89d1c599623aca526d3af3)
(br 134
(k 7 10 0xd30d36589f51c5c958eb32e02870c54f847c9d4b95821686a5b2c4996651bac2768f9390ad380a3450d1334c899d6b34293b24c22e4e4add6b327695b4d1e0b380d0c95b4d967507baf8eb628a34d88d2e22dcd3ac9815c6bea5428b9234368b3afa9696f3)
(k 6 9 0x8988f8b88f81cac7590e8ba07011d62ccb7c8d5f2cf2989bcc5c917478a32028f81db44d927598eb34c2ce26f340cf624c8bacc62bccd31a659c9c678529ae02295e7034792709b79c0d469d)))
(k 7 11 0x75a26f31e71b16619647c35d64a4cf8985cb2c86bae021a6b914a5c8cf438cf2fd3a0f634a34c559c4c8690d46886a3da662bade74b202798ff5e9133fd5b03086ab626202a35f8eb3cca334d1e404435d626b0d95a3c5ebcc43656235227fab56727))))
(br 134
(br 101
(br 66
(k 7 10 0x1d444cd350e1f3111a5b9a729236a188d10e9b2967623429cd4d375cb421d22308f358943282b0cd495b4cea2872d4bc4890e5c93636cae03451438792b1670f4ed4a4ac8da57310a543ced724ac8f8fe6796c67acc26cff372029582dc7ccf79a1e264a51f4adff51)
(k 6 9 0x52bcc4996ead1435448ba574534c9214397a6f454b622611d64d8a50ea9bb0896a6b01047b4d4ac93ce222349b2dc278b93fa4d5b4b14a5b9314d52d0591a51a4c4eb51569351433acc4a1cb62297))
(br 121
(k 7 10 0x1a6850854ee5210b2f0b326cd342cae8ab910a0cf42cae8a1eca599e51924a8ab421cd24894aa2a166a1a4b92a26d94c4c949295144bcd494a6b752492d888235664bcd55a2b64693669cb49b846a7c4fb4ccf95d150aeb)
(k 7 9 0xc912b69adca187b2a294a8caeaa29b8984f90e3aacc89946cf75ab48088f9b8a5cc469c9e264b4569462870147c9dd711031a765ec3d2b4289f0c649a3c33d26ad2864d89b0cf98b16ba4ad0f2269fa2a15d62bc7595ea724eb917e3b93508a858795a25d2764c4d471b)))
(k 7 11 0x9f8991a8507b8991369c4444ccf7590f444a1c4d66ad1d615a1169f3ea051b111a2867ab4fa9d31e26f325625698b2e2e09242d1636172f314a5cb2e3f0502cd730f65842c5de615a970933cd3626dd68549c13685acc0e3632d3123679c9c286cb87bae3e0ad75859ae4a1bad970f0f393897ab4cb3cdd71f26ea1a9e2ccd3938d349c4f8c724e633cd1e23d9f4375c46032d)))
(br 129
(br 150
(k 7 11 0xf33acaf26c958fb0b188aae865bccc2aa93246364756e24d5a2e450d271d83ca4838eb2224291e24cab56ae68693b3c5788d34d720b326d5a26d474317307878af9569b286698b734d5f4525623ccfa1baca1a5727888f32dc2de52679e65d28ea789b0b3799568f33e86136254a3a19ecd3aac44a486b1bc559fc5c922cfa1ab63b01)
(br 142
(br 128
(k 6 12 0x136a1ab4f32868f44c137254796ebf16e3ee4e4fccfa1a8c1fd3a3155e698b329c92a6cf20f2cf4a8af136578af33cab236967915e69a5493afd1e27e67d0d461f64d98c4dbcc89aad6f45)
(br 103
(k 6 9 0x13a5691eb909cc1cf63ad1e3ad464a55a8d16695c9c3ac273114e8af8dc4cf60952fd3b25479130b32ac9389ce55ac5)
(k 7 11 0xeb4acfb156569471313a4ad135ba9c479461ec5fa3ca34691328cff558468de7fa734314747b4d4e147252273949c2e97e7995a9b34d264ad0713657becab95f1309316c89aac8b488bf17e9fd0d36a75bca42f95a29c9b2cc5bafe4a0ab45ab62614e929e49544c4a94e83857cce4a8f14e3cd073ed2a929292ae26b7a287dcbc21eab2bd5a5bc4e72c5)))
(k 7 14 0x59a27273143fd628988f2dc428eb2bd1e5bd144291e4eae65621433d7a8f2dd222754334ceb798ff0b331543b4957246731356ca43aca779a568383d96f2b19e629433153aad16e6795ec989ccc28d3a574ad052a3ca34ed155e234147454e8ad57a6c428f647b4d722568f11e5195ab39384e99f4375c042de621457dc6c5187d43c915b82fc6caf56c4e523cc44e522871349d9e62ab64b05)))
(br 117
(br 98
(br 121
(k 7 10 0x29cab236273907d8082e90a8d2746794ead89cd48b8a746cc72ac9387ba2a762725067c051e23c9b126b3978a733d2a5f95115667ce6271d0932ad1e4fc8b8cf8fce443d674b438ad31cab33e2628aa708dd667248e8a8f58945125469ed7f0d)
(br 86
(k 7 10 0x50c9cc951714393847ca6819cc342ac8f8e8ab868479571d18e55857cad1f43c36722b23cc7c47d665595f0d45e4b4b21e678c7272b333e3a92cbc978afaf9562ac9c85f8da4c9ca36a76795119e55ce63a10f0f33c4bc6c5391f4395e24d9e126cf47d5739868c72acaf15646d392366b4989d53b3e4b13)
(k 6 11 0xc729ccf0a7588c72bccf89d74578936789ca9d630d1ea2fe3a4e4bf86901273172721a6578ab3cd2cbf80c34204614a97e324752ac699664d8e68d3caba9cc764a8f)))
(br 105
(k 7 10 0x9b88f95996214cb89ccc197179290f958cb3cc49a4e879e6a32c61a14e29e1e9ca8ccb89ca48790d8988747413eb393a8e4a0a393acc27e1a21d1f2b1398683dc353f1388886caca714b4366e52e568f798ff14e518a758c3d9701)
(br 77
(br 128
(k 7 10 0x49447eba55c444357ef343c3ce3a4281863b2f88a4b4515a2b431e3e859791f9284294630c7de656c87d0c5fcae232d0a392889a3455af5ea12931e3e87d6c4798f2f2ae5a23f5f2ac958538f88f2b4cba5a1c65ac44a61e8fa8c5d63e57c4e1b39)
(k 7 12 0x4349689c9d61acb25a86bcc24cb14785e94f1d2270f518bf43c9c90d87ac447513979fe9365849cbd0d43c49a1f1321abf79ca44d5e68883d94f111e7359f9254d6363d479c745859627e6125de70d21aada8843a3ca30ada8a4c28e3a28c932c61acb14a1ed1a4950d4391146d1332d26c70ad3cd0e126ad89962ab9c8f3494599562ade6658cb51ce415d9252a14a8a4c9295a9d0f321acb9cac65b1f))
(br 70
(br 103
(k 7 11 0x21e44e5243cbac4e72f51434bd5a2ae72878cb8bcb4519e611e8da8c478e6cb113b0bccba196a344e720c78f9f631e27514055b1d1e614ecb19653a8e722c453926cb3cca34280f3354dc87a8c4d5b0d13f8f8275e6bf24ea386a2e14655d0c28d931b2762725)
(br 128
(k 7 10 0x1398f93989bcc28e3f2511f44cf647c4492a3a28c798f91d89ab44b6be12f2f4789f23c1763b2f44de62a3134951d4b55a12d8f95c4be8a54497af64f1d51acc30a4e4745d79851c9e4a51496d7d2788afc87886d8e7222c929e68a043c7e730d15b1da892f146479394bc7c58c3c88afe5acb)
(br 143
(k 7 12 0x2e95a17e5195689274a788c7428e7e28e3617ef317e8f28d3b2510a9295b2d1469a88f2cc47aac4b4874bb2c65a8d1215aab44ca35392d14629c8f65c35633923a32c8ebccba16653bcca325a8e8a786b2e724750d1468ea9d5b51)
(k 6 10 0x25a10a9ca9e1acb2263ed1363888a3d96475113fd1353ccc2fd25478ab10f97a26b329cbf798bf1e687a9d461ea89cbcff11e51926b121a8ba2617f138d91387a9d9729))))
(br 147
(br 42
(k 7 10 0x2c488c0492a222471180afc58aac318e6cf09f21e02b311e44c476028f67847c7d5647c8ec0566f320209d1d53f015995667ab455888a5aa8c7d3a55c8fd04bd13a5297abf8096224a9b94323b3780a3c204bd80afd9ea3)
(k 7 10 0x2022763ead101519628f0b18d9e62755a10196a1ab147b1c1e5514b63e1471d0a38695a7923e51a5f2d80889bcc3c9138fab4a34eacc8889f17b0151afc46d4613a86ab45ea8e2652c54e1b3723a88a1b431632b47880a8d7ecf))
(k 7 11 0x28c51aac28e1a898a8ac73921b1b1472d8fa4c798fb15b13998b32fc56946ab8fa7447966659464455e227111665fbcc5fa553e23af33fc31ca39cc7d2623c89ab44b5398fa8d570115e4450d47889a027d5191143c51c3596b10f3959433ccb1ce63e2364ce5efb2369cc7c8dcae228789d0978d98e28cad558a32b53b1d89865ac446d1e43d96a32fc46ea2a28879cc4e1acf))))))
(br 105
(br 128
(k 7 10 0x8528d071eb11113868a344ca2cadeb3911d799254e5119187ace51187895a154b10e8294b55ae45592948d4650443c8e964960af520aa5c760f2d07d4f90506b2ae9711478adacd1307ac452535bbd4644d6e4748ea0b2b13a24d3e5188f55bbde727)
(br 98
(k 6 10 0x45957071eaf313e3fd114792b23aef79c9c538f54d857c1c4fc4cf63248e9d4f31eaab12b579372f107495fe9524e8e9eb05478f544c3d5de9b84d4fa9f89d7427e262bcf5adc350b1b)
(br 148
(k 7 13 0x21af31e642c1c97a0e1365bc4d2b226cb3cc89c1eea10d89cbcf32270742c3c7a8f565885958b108f7ac14579fe7aa160e13a5ea3a476ba61216271b16689c9c3fe0e1fe35a461a0819b88d4da8e3a46d0d41dea23a7aa842bd4653acc518915bc362739)
(k 7 9 0x414898a18dc9443d9683cb4495117a90f24b050f587c4eba051c4eba6114645cab89ce63a4144697b2515f2d588a715e446267b1de3d60e1424e4fb1d49626a312b8787acdd2b889251e72d83a3d3b33))))
(br 135
(br 101
(k 7 10 0x5c9472d14a5c90b052264a9469ca231d20a44c8b2271b8e88b2a3051e4a3868ab085a8a35eaa7046956f53c896ae4958851fe5af58285c96705272f512e29d163fc36262e42ce0a86c4c88a7296bd54701064a2c86a8d4a4b423ec99cc353657499933aec450d13623cba28d0b2d7aac48991319255ae4436a25195944556f53f9130ad4bae42a30d4b50a157130e6a39cbd51acf)
(br 121
(br 137
(k 6 8 0x314978c5a0c3433d2fa8c744d95626cab6284ea36a89ed9f3515629d164d8cf3156631485a282e95a428ceb3a8ca426cab3e84db143db3e3a1164d956c533dea1ec4dadcc533c4da8e1b39)
(k 7 10 0xc50c533e3b070b9828b326c82946ab8ec7c8f851a9e3a2149b5cc3433e3a2ac9d2c4cf96867c745899f2d2e90d19f2d428276831f14f3324e2868f29e6745888315664d9de539e4628a767a1c26d4e77a8e72f5))
(br 89
(k 6 9 0x1114bd37010a346851ce5114dc7c22d1aa73143d8ba4050a20aa762a22274c533d5b2b18a14e67cbc2354e4e87b67ce5461569d12f4d91655b142750d3d89155b3d5b13)
(k 7 12 0x31497a3631d1d10f0d9cab48e885868c723f1b828a2c6e529cadc53857a9ccf83853bd63e12d4e5eb1f7790d05bc350a9ca2486ac49d13613a4cdeb5d8d886abe72a733e26a319e8f91f19f4b4a87ac7cc52b60a3d56247c7abbd4628c5398a8eadc9a8a71dc62a3ef55b8779f4449622953a7751ce414f0d1fe19e6ac543848c351d4eab626ab))))
(k 7 11 0x1fe7aac50510562a6c4156e4155aab07fbd51f49962cb0f2828f5588c55f9372e45885593e5f62bd5277d9def309ca3b294d8c50ff3bd8b1d55836893948575267527d8a9b4282349f62a6c1359c9f49b629392459eab568a5c749c89c92293aec7cb16582857f291723eb3c4f88549842d745593f393eb15e713)))))))
(br 130
(br 105
(br 131
(br 138
(k 6 9 0x12b4d52121f3112b35ce349156256ab89852a3c44512ab6bcb4518ab23d5e2254a7f8952ac8f6baf422c8f3884592647cac95ca6c31d116478d7558659a494abd26ad)
(br 84
(k 6 9 0x2dcab196a72c4868f66595751024d5b297f8932c449ca68a2b51da8c6c1fe5db68a2c7ca29c61a314a724e3b21047c2d4a44d6e5598a44d6247419cda42bd4889012e94f569012fae5272d)
(br 165
(k 7 10 0x1aeab126ff1ae95c6c6b90d1017a9aeab1ae80bfe423ccd796a248f88e9c5115588f0569a4c2ab96857a3ed78dd242cca329c4b512ab1633d65a4ae42938f8558d7449272d0d792c861613f4ac7749cb602b9)
(k 7 11 0x1de26ab2931b11355947bc91335c8ea266baac6ba3e9247449bd447956d79488094785aac5261694a4d732d256524b9908ab0b9a38b90e3499fc2c24d732b9691d1ea6ba3b291ae4b63b498d9cc46c8f9690d46ed246c85a022630b2570149cb5725448f91e49c6c40491899722dc937acb65285))))
(br 138
(k 7 12 0x1f4ad2531d0d7478ad7f898a3cff4489b23a95a9443936c721e8e84da4d5aff54851936a3a3a6b95b1309356cae532f07f29c9b8e95a314a3d253e2bcab29ca327dae2a48989f4edaf498f84d95f47c742debf1313e51d6e47b5c8e8c523d5e6bca6571b1de07d4488f2a444cb54b2b93899c041f5531f7f877a7c3393e52cac1e4694dab66225698a7a89263290b723e568dd25af11)
(br 89
(k 7 11 0xf71aea708f62ab418a9b638ff4f8c5558892e546216892563d4b9a5bdc2bea2aea570f1015c8ab628ab44c9c539ee53e170347c94234a511e23e172714af73a83792d47cad0114952a5f0f448a514af714b0f53b2c87a421525c91235c9e022b4a527d037b83491240d2747aac9f11ea962880bdc3d6bb0f40d4f11)
(br 82
(br 92
(k 6 9 0x9b11e659e6ab0ce3d9e61edaea311b32e568e9e6931e66b91b3cd1e1bc870ea8f65c2c478f34d90f27a90bcc49cad96f711146d1e485e6a7)
(k 7 10 0x3dc8d9ee9b1e665a9c799ee3cd4e21ea765d448588e91acb5387d58d2426c4d91e26ceacb7b8cb1e688c7c8d9e688a3d263bc3eb2c8d91186a6d62a925a5456929e7a32dee4852d23647d663e1af3d42d5e12b88a3c43e4a889e6ab23e95a271b1deff9983ce16444f38faac8f90b81892c2c88c7e1e8f23e7aa26185036bc6e9289))
(br 152
(br 101
(k 6 9 0x5c9214da4c4dac45c92d47a2490a5a17e663696442e431d1363f8b72ad12434ab26d4e26d630f0937f849bdd361ee93a6685a4d72ad)
(k 7 13 0x2270f162d7226538b129daeb718a204b9538a75b8b929d1f1034d9732b49ab4156ad34847956a71ae5391f0b1fe26d8e5451ef70d74695ac52c4f22b50f40e5210b56a4d7213655a170f44c944f9036b9131ee9b12762b5d5a29cb114f0f1728994eada2913062aad12d72e65b11))
(br 159
(k 7 11 0x3dd0310386bcc6295b86a9c8d8ab5687bc34c57988dc34ad1eab753cac2b4f3b38f362bbc0e624d52f34d91b09b3d9264fc4424c949526f4d93ef311254addea126a3146558f32b51d4d9ed731f20231501ac858c6e922b458a8cb7949113cc7989f8da06c53d842c6c1eb498dadc17d562ad6ef314e23f1b5188fd8c95a3f5923f2755c4512d7)
(k 7 11 0x434b9136ff24a548b71eb251ae7ac46bb0f13623e62d745490b0f16f2b8988f43dfe15d94a2261215af1b27a1728f9291b2dccb94847c8f99d7623270a320248ade26236932dc92aadea19688c05721571b156f311e55adc4d92755c45af2d)))))))
(br 129
(br 121
(k 7 10 0x27a92d244dc528c5acc9566242cf77c9c29e5242d4a0ef85d2424d6e5997f299f894a3cef494a567c7423e166387ba957e2954e29c9fc2c9088d9286b1365f86bdd664a45394349d0b59c944851a548f623c8729c2daa5672b3bd9eb916911bb4a9347588b7628518b762cfe5217eb3858958f72d0b995a5a42e37491732108b95ca59ed7)
(br 86
(br 103
(k 7 10 0x227432264798ea910ba1843d0d26b91de54877952935cc444ad5e2ccc70f2ab2bea3c6e2646dae227433bc899de935cd2429e2646dae14654a1c8d23ca1a456646c49ed2b92455617257cacfb048b155e18a5f8dc4d2729)
(br 138
(k 5 7 0x3ec62c4e52af0ff8daac6b956525361272b44c2bf458dbee5224d52b7)
(k 7 13 0x8dcf4c53dc6b8af11e53bfcd7958937d8c524e27291525c90ba08af18aab10b55ae462b5e9228a314935596e06d1c686ff2874553cac6295efb09b5b94ed794cfc62a1642c7fbdd8e49827a94cfe86a70b9a1c2c25a9b3489b3cb155625262a4485b5c3de5242cf73ca6d6f3125a1532f4595e858ff1272f95e47911495fe937b889d242932f898ff2ac94a4e4a1266988da58ab3)))
(br 136
(k 7 10 0xef19e59c4c33e2698cf49b94e33caf15eb719e62929579ee2619f5f136af5cc341f45999eb9ae85cd74898a798ca61a4567b2b1365991526cb31fea733e5631426e631577c3c5b87796f3f9e8b711ba393f4c652a35885ba6d8a23ca531447946ef26e9592b98ade2a1de93a3cb312d629ec8da8d9ed7)
(br 91
(br 107
(k 5 7 0x13d538c542e622de9fd262a791368594742c1c693158da242af134ad3f8d83f87b53cfe4b29)
(br 72
(k 6 11 0xeaa921621a92bdc86c2ed2890ab44c8490a3692a268ed24113258590d495ee4958b312264750d1ff259fa6329028f618eca549253319589b22ca4c6e2622747525f715)
(k 7 12 0xef1de7da9490a52a2a629b2625288aa4c8b3e92957c4c5251e1fef74d894bfc42e923fd4594a6e7e161899f62a5a486c84a95254a2c2ff294449433ca6e621de2f9299f8f798bfc0bf299fa629b294b32b2562954e51455a95de29e2650c98a2a94a9d0b4dc3c85885d2426ca795a4b299f85d585259881c692899497dc6c51df657e562572997d862b1d)))
(k 7 12 0xd710b879af3114e6290f476167bacc8e9aecf1f63ed2208a314e34712752bdc1c5ff29958a56b857e931d09351ca3893afd263b2b292d78a9271f69282e8e2fba4c749ea8ea4b5d9e3ec94c4c9e9ee4fe528a92167cac468cf4552949a4442d154db5d0b1b22a23d9e3ec2a62a67c4e3633c59ca64a19f1314a539312ce1667c961e252a713f454a4a9636b12528db3daea3)))))
(br 123
(br 121
(k 6 9 0x479530111e23d6665c9c28a28c4dd1642a55f895a5c4468a90a959617f1b4ac23c93a5e56cb6792b2172523e26e4a95d748690d4d894a151146d149ec9d66b9)
(br 101
(br 92
(k 6 10 0x95a5cb315a0eaa9598a4a672b11a2fab66293126598b313149cce5628e1e24e54acc4bd2b49527b4a4c24d533380a944b893a3c95a1ca95996310a2fa349592ba7aa499c9d26cf)
(k 7 11 0x24c28e1e2a4338b29395a3c1b656c718e046a3e6293ccd121274c65680a3c9da4f0d12b49b1d52a50b34c51e23d9e166499b4b22628f136444fa52c6ca19530d31e1e4a45299e2a495c9d668f31e02f506d4495221f31a192b15a4865731455262a4938a0d755154d0d66ff))
(k 7 11 0x4797e87a9486abc52ae487bd49897246c27c4dade63252b52610f7ad0c5c95a172bf4fc95470b2222bc9f4fd364444dadcc62e4cf2bc850af2e53e80c4411b8aca4b957ab42fa2a26e62b7498af2e4ad115579730151bec2e6ba4d4c511af5a58b99389350d27252af1522a652ff56857ab445536579ea5cc45f608fa59ea5c8b993c9616b3)))
(br 135
(br 101
(br 92
(k 6 10 0x2cd0b1567f14a46851d6cb3ae83386751a9459a365a8909513350ce68d5588d12b10e66798e7630e689c6c89873a1cb52ecf)
(br 82
(k 6 8 0x39d44544e623556cf13328d56890a711acf558b129ccf8d98e5452d28c4594639c6d134912e45a1628cff46d1251439a6c5251ea322d6222c2ce8a7311a44aad9ea9)
(k 7 11 0x1571512ecf19eb30a891639a9e6244e2a14339a9d66ff2020e6ab07355c2d1208598d44790ff2cc8fa8a2446aa54e4cc2a27f55a62890a955a1b075884bd2493a86734345452e46834a369244512ab67bd446cab3fd12143a8a9c4951139952b10e69498f0b988a318e558c738c4e2a9b)))
(br 121
(k 7 14 0x12983a2c4351225e529b31c77877d263e4cd25112071a4a2289315df2d22729ad88f98a5cbbe7e29c51d117aac47ab1489ca60eab24e5c84ba6cab1730b4490b54485a528b538c71ea9391154aad8ab320e2168d9cc8b538c72e4639727b22d66cf)
(br 89
(k 7 12 0x495112231f2221c4b92ac0ceb93d957118fa2423e228fb142e4c5234a983854d7622a7156157494a4b92a60e2ac45b1cb988b3c678cf0b95399ea397855b3c5399ea392867a2b4919e4698b292e433aae0f131292525ca8ca494944a525ca3e4b0b)
(br 81
(k 7 10 0x15b49117531172911280838ade5235ca79899f0d2e4809626788aa24b133e0e92aac7aa2644cf55b9116b88fa0ef520f1325256e92d7588d704b18daf5b41d4e14f13222ac9219a979a8b5d9f1b08f3bd565c87ac7e3633d312e4988b952a3e4b0b)
(br 85
(k 7 11 0x430ef29e62732b42628f9993139c942db07398172972a51f2b28a7ac1c5c9eb1f9988f0c533cce314cf4b94c7a9fe25dae35d9e632226785d2a233ca72c69271839ce871b151468a8a366a54854d05510a2d4d519aca40be7f2c4cf3e9af493887f1161c52e4db148f91538a4a8912245a9d6e4b51b12962cc42f94e62c1c94c542b27946d5138b3d5b13)
(k 5 8 0x2365b9cc56825e1a7fa243090a434e3294556f13))))))
(br 141
(k 7 11 0x1fefb26e3d6921ea579fefb1fe56c7d5629597331564d95a5894a26cab14995a3acb09b4f956ad8a848ca4a967c4c9b8a4a4a5ca463e959152de262568ea94959138ec5596930b14b8b15285ca4f2b1494de3afb28e9bc4d9ef3)
(k 7 10 0x3da7c629266792933cc559cacb702ccc526295628e849a66a52ce02cb21642df63bd2e1964ed7e77c2c54973015292709354a4f0112b5267f0b5985c916fb10e97a169592b93acd9ef3095a5a56bee222b449c743be56808938e95a8b2522c49354cb59715))))))
(br 122
(br 105
(br 136
(br 121
(k 7 10 0x43c256eb47a7e405df4b27e778f23bc4e8a2c8d4e798788fa568f27c4e53e27e3e87a9dd73d13653a0e46d016b849dd741112529d7391d7451373f8f90111252c7ddea30a799a5226c57d55499570717244a963f21)
(br 85
(k 7 11 0x20e6ba3f330e654c6c22479ae8c554c3c8f90127e261d701a5c9c8693a3149d8e91d0539e66275cf4ba22487a744490fad91f75cf54a52d3d1de8fc4c8b14689adc257313ae7b0f46ce447d6652c6bc7e0f2101e4bb011493cc769626695d7454c76424e4790e20fad744952a5146479533c9767b15)
(br 67
(k 7 11 0x3fcef45cf442eba4567b2b0fe9ea167b98a41cef10b2b25c3c3e93a49d3f1fcba4cd3f4e42cd723c9534546c045490d4484da1b3946b5c2350d2568f538fe23d3a3dd15314d2315529f1ee3ae8a0ff6594f1524699a570112f4cd96f7ae89b4aceb10aaebdc7f9373fcda3fcbb159e8c519689bde1ac9)
(br 148
(k 5 8 0x284bb2b40429e1ab721ac90d7278649396ba9c4e65e8f91e9b3584dc04c935d468d)
(br 49
(k 7 10 0x11f14e57c6c49e021af3749e2a23a64d2cd70c9a5bae3ea309fad88fb269632c326971f75bdc5394614689236a7236c5196f798849cf7a5a568d27d6646d2b2361ae56b727ca5a568e92b9eb262a1468d27c4ad1e65a4dd75f)
(k 7 9 0xd64f4ba89a6c3f885539364ccaec5475a2b3d47a9423d662026b3dd3635c4e5964292d4e8d06b8aa024f48d539eeb71d6908b33ac7b898899edee9f20249592494ce4aceb9e88da2b2b2728ac74474d6c9979072dccb9089b32dee93))))))
(br 94
(br 156
(k 7 10 0x8f22aab11e5593651ca48394a41e0223c15e8f51a047d146479e62a7f0899ad6e11eb311542cd6b7528f310ecb22635adc3c90e8f559362ac7b1013590e8f08f35add5e8906b5586b945013d9150d63be468ac6d074789b7989b21eb322a4d9fc528f28f20287658a507152dbc87d64389232ca52acc05469d)
(br 146
(k 7 9 0x57536c923e41cd720eeb94a7487a36ae949938af0b393a3e970b2568594987bdca58873dc998be6b448890e693a5593010b323e026b85987947c3c9f35e921ee670614ab5e520f21452a7f13647a259315)
(k 7 11 0x93a3b010b33ad962263683ca4ac9011073fc55924bc89a2b1b0958ac1e525d1d63acf78691f3de4248490bcd07809233ad2f11f85a271b41e52095a3cd794c6c2549d57887255564591e283334a52f51c1e2a7121a8383acb365c4d07949491af2911d41e9235e527f8a8f341d274851580859a1a8ab2def61)))
(br 100
(br 121
(k 6 9 0x32d1f91a9cc525228e5b070a53ae7a28e5a28e530b23e93847a8e5b0125a42c4d9471f9c84da8e530d)
(br 148
(k 6 9 0x7fdd489d84868eb89a2b2f1966ba3e7fa271b27e8d8a3146852a65a4fe2b0711a449074984ac744a9468d8da2b25057c2d073589b29e2641d0e16796a3b071074091246c354739)
(br 67
(k 5 7 0x22691c5444d0d8acbd252023de1a3fc504da86cbe2acb0a582ea16832d808a0c362b07)
(k 7 10 0x4a9ec23f3986915b2cbc2027b4790732d2549c741d70f44d4644c919d7014564a14186bdc9cc55963fc8ac7636632161762a27c44d8a9b21a8aa9e36454893dc255138d9ee4bd254e62aa75b823e167ba248a9fc8787346c474de52a3e2a4f5153de1aa76584e4ee47a244c53f8d886a26722048f1366f8aa9c85a1a8091b495398a90d40515319fd473b))))
(br 82
(br 142
(k 6 9 0x8f32c29e4214ecb8984cd1f9c9729d51cec4994e24ca79e851ce53a2a445947398aaac9990d8f8524b935a8e16f3)
(k 7 10 0x3cc90a7aa724a9088fbcccb9ca744c59692bdc9693b51e4213b3347e73130f3277398f82161f2f7bc348d86bcecab92851996871ae87aae72495e70b0b9878f786a2a49c35e5b0b0ab9e93b0f08f879af1592886cac22676224a755c3d962ac8ad24b983890a2a9d22644e2a226ab0cb41d0235a1e172d113858a38fc367341))
(br 142
(br 70
(k 7 11 0x2e5292a49f93f839664fdd61d73d39895a0e35d079fc6c44e52eba58eb14665ace4e54d445b92365853c8de683c844c486bac94c1d260a38f9af231565191f0714665acd3a09b35e1e89c8c65acc89c1c659469fbad4e1e49189b29dd6f314e55c1d8b39)
(k 7 10 0x4a4ba8aa9cc527c565292a51553adc779294556e3ad1565890ca4454c5a5aae0e3ad0b25a90c1de6931564fceb79889a0e0a355c1e2b61a490724d722971b1d659c9c4bd1383cb44ae0e4ae5f159486596e14eeb79cf441ccb3cd272f1965bc4c8a94e1dcb32ad3a41ceb49a8e7281))
(k 7 11 0x216f31fe89c6d074e8f38690d44c4fcbb0720f010a38f99610aa383bce5a41c83a5ed78a8eb0fe49cb442d077999651a7449907518799969328c8b0d9c84e64b01175798f335e364cd1b52e4a2dc8728e730b27218b39808cb2de57130d7978a39c89f9ac26e7f2127eeb79c3414659cb4c244ca3428a711353a1552314b327ea79ad0d2562e90e29cd72f2ce6286f59c4c23c7f6b90ea39cc1d1b29))))))
(br 117
(br 136
(br 133
(k 7 9 0x52d3f24a94a4e9d26294c3451a2627ea727e8b2a70f9e867a7c45bccd786ce433e3a33c599aeab9ec5480a1e18e694f9ae44c2a63ea30b144a3d56266899ec50ca650ce68f11d4e61aa367829e373d44c8698e14f3d8d9a4c92669caa5e75d)
(br 147
(k 6 11 0x12b173450b18d9ee15689324aa116b1192f754823d568923654a4c64bdc7b8aacf368b94ed74679ee2c5af0d0659e6c728cab448b332d264e9494e59f1d)
(br 161
(k 7 11 0xc72ac649575d2ba09f4698f3f14aaf35c044050f4a43597e3cae492da51a9d1674fc9d4348da282bd927d0c6890e64fd1b3eaa6bab124a8689f3245993e648b387a368a27c2c4c6438c73daa6baf71e62e53e6488a436d247672cf)
(br 84
(k 7 10 0x27b152731f23e8d047c567a94bdc5151a8688f28c47b2cab9eac4958c723d019788d11e2f95c3b91e2f9b63e0f31f8ea4c11e7d58851ac4930f651a9e7e16223d9217d0f46cf48fc3423d271d3c84f87947a4c46a9ca289faea1ab18d8326635d4345ccf5ef5f)
(k 7 9 0x4344996264d143de5e224b9236c98f9474051f95d74a4a52475931511231caf21c579748f9e5262949f53ce486a6225eb93245c879809e62cccb6497c8fc3e8a31cb32aca30be934042cf1f3ca3687a9e728d)))))
(br 121
(br 148
(k 6 12 0x4b428cbf40c745898a5998e5f92d6793933e5618a4ed152d47e2f13045d2f51468ab2fd8a2351d54c1c5fa5a2c6a5a3e2e26cb32fe7f0b0e2428b15489711a85968c52aca3146cf22651a36730d)
(br 128
(k 6 8 0x29424e792265ab124e929379caf44dc85a3cc7968b328d0719e63c2e4ac905269693a04f218f51449531d)
(k 7 11 0x2c46798a85b24648cf42d7b2518a6792585c7462a2687a1631d92216bd9289d24e8913d4993a2aca344c2c0ba7955b163a216bd0a89c6b2b186d0425b1326e44d372265b0b528cf19e63c2d9233c5399e4fc2d7a15f8f853c7e16a514e8592b67af61a44c558a386a245998e5594641d1f4dd1349c2c1aea38f887abf0d9e90f85a9c44d562acb3a9d1ac518e116a586b3e3b39)))
(br 101
(br 100
(k 6 10 0x4d91b5489b8a894a2a87589157b9292e6032f236589317b9273de2a476028f1154b5317b83193db79ee8f58c3c94a3a12e5cc4d171465cc3d1a24c9b88ea323e4ecf)
(br 142
(k 6 8 0x1011533b45c5f92921f3953a028d20225d0f11594afd3a43d4ebd24e15293ca65e4a4a8d8483ce6be930a329493938a8a4f294e51acf)
(k 7 13 0x43433e2686a0327020e6f498874ecbc89b3c86afd2222d0780a348790f808f7405154348aa0287a6e82a52be9799e56496d244353741878a2c3c93cb5151432a6272980ac49799e252137295fa74a489d20652f733d2224b590a1a6e4b4987897aa6894a6022530121ea722686b3e72bd)))
(br 131
(br 98
(k 5 8 0x8aabd132fc45e261753949c749c8bf94a34a0847aac25c8f6b9cc9394ac44b51d4992944d66c9)
(k 7 11 0x9d282b125a6497b0127280c745188f9dd5628d63291924760214e55c7672226b3097a88a7324939ca8ca8afe528d10d1268d3265229446a9c938eaa45257a4c48bcb59222e55d444de2a92d263a0d72ace6126b942cb45ea3a42a4a2fc58aaca33899315a08b10d78aa0489a4c10aa357b26522bc5e857aad4a64a8c55c4e730b))
(br 81
(br 156
(k 7 12 0x4a494af48f91d858d722686a171d468a0c0443d0daf8ab8ec7c23d570b5291d47d0b64a2442cfb44c8ec7d56931294688fc2d7aa71298f95329e1e14b1d0816bca61a204a78988e88194a9c45a3ea1a3e16cf)
(k 7 10 0x5152d89a2ac912d9491589c7435d627b99f0f226524b919ec9968a991696c4e52252974fc4b6c294c9e3a324a98ac0435d625e9314559217e2a54f0b1132fe93158e90b44ca724c42b24d794c6c19e27682a513629c85ace92bd879ae2b22ad72a52f52980811eab46e17494a63a47d151666ba3f0111e23d5f0b23e49dae47c8ec9d0b47b3d9325))
(k 7 10 0x8089385c746ba024e63a8d11f29cf7878468cf35a24b9808ab0a6d785a9449c2ea6c67a360219f3d25616c921a9c96224b1718c5898a85b5c85b1d920d6d714e49aad2f254bf8e895a4c5f9ae8d1534ad176bac43dcb1578f72c49363b265217e6bac4898c5216c798b24588932fd1a44caf64ca50b1b))))))
(br 123
(br 101
(br 100
(k 7 12 0x33d1319e514cf2c36947973170cf166b987a162cc59ae48f8ba372d1438b91342d661464bd0c5191a50e4f1742d9f290c62151b3fe1e215272a62e22e949fe8546e173105b9533d2c4920e297a085999f2d15250d2e50e4e25cb3a5dd6530d0b37f8a34791310ea338843a8c6d42c5425e8a2dc4ba345ba17159e9414a42c51b4586818ebf1b19f2f4cc45c9ebb11)
(k 7 12 0x11522a85d3c42e52cf3fc33d4a5ea66590b333c8ba1a4b8ff598499669d67a365222b4108f2762b490494b9454bc9759ca57a9109b1319d825acc3386f25a8e2e22d9f59529130cfa198c8a99ea358886a43590cf2ce4a8ad257a4cc2cccfa28cfaed0e230f0b90b98b91792a435952896a94cf11e3ec5562115a99fe895e85e92546acc89b3e52514aec9c25e8aaed0c2352e52cce2301))
(br 81
(k 7 10 0x43444d175297b1b0b985c943ee2e67854ae6e3110bd4d925899258588525ca5292bd8d8a1c6d0b88c3c9385ca94bd4d833e8b1189c047d894a1afb97886c4c578b323d9f0b28aaea2afb88898a9c4f6229488f8aabe36c9)
(k 7 10 0x2531b22e94c942bd931114a5e8a52f5298d8a4af495ca56e8886397a1ff2b40652b72031189a6c48d3e5297a2bc57a4e522bd9213eb1242bd262c921a8da2a0c645af52224d93295b85b99e4599491936525271521a3c90d549ec44d6e678cf0be8aadd26c988bec2f5362f529958bd4a616234a911e404c93db14236024fa6c8099225301324f713047aa4c564bec18f3119f258792964c2e22b3)))
(br 135
(br 101
(br 88
(k 7 12 0x44499a4622d4a1cc1f63685448a2a1aa3086d0ce6ab67d649889d8a85e9e667c852d09331ba8bd089519564dd0c8f9287999e8d8cf22515559f48d22a67a76234911b23e468aa5a86863a1b31428f3262ab0c655cf441e8a8d88aa419f11ae88f24731454cf13128bfc45e631b9e898c6e5a5061ac9)
(br 103
(k 6 9 0xab12e51c342acba435468d42cac852ce61a0feab11a975cc749087928e7249492d6539a283c9473986af449d02558975c83c9cd0b14b274ec441f52e538969cd465c851ce61ac9)
(br 83
(k 6 10 0x25d1534aac5bc44ac92e9c8a354851a6c9cbce228d2361e751226b29ca94558a8cc6362bb3d26351ac9123c8799caf44c4c68b9e62cd31469154c57a2cdfe031cad179ecc6364e43cc561ac9)
(k 7 10 0x32444556a30ab28d4a6487916eff5ec54558ab4a87711b1714a47aad470b0bd2ae622acbd51855c44c92f60207988aac51b2426cba4a8f251af62a7f2721f4b388851ce448c8f2ccf3114692112e4d93355c4c4e4ee0ae25d2447ae62e55a8d4a564598b33cd244348f2ccf248ca551ce57a9d))))
(br 121
(br 136
(k 6 9 0x5898b45172908a39ca74558ef26d1b51a431d11f4cd4e156599e44dae53a58885acd9f5d136136ef29e36236ef5599e26d0b315673d)
(k 7 14 0x63b2467c7420eb147844c2c46a16cf59c941744f54e4e91262a055629cc52256e0f2a7274895e8ab26c4590755937251564dc35624b50d64d042b2a58f87794e8b2ac1cd6e9b5885e9ec8b67c84146b714e448b34e98aab0a359ad6918c529d6e8d8e8599369d29c85b3c31d1b2e91f33e262cd471d528ab42c26d0b59a74559162e9463ca9ca28899ec8b86b3d7a42ccf236a718f2d11f5398a67c359339))
(br 81
(br 133
(k 7 13 0x2ac91a5a23c9b3bca798c6c8b8b3678ef23d5613114d56ef26c55a3c2962e6797ab3a4823502b32f4cf64855a9573250a54793619e5ea75662f636294c92f6a60894563aab0b7204ab36af5df391724e9394c48f08998a2aef5599f11)
(k 7 12 0x27426d3b1f29ccf139a0a5e13a5393741af847d125894f0d09d8f94eb39d91554c29e730d2757a67877112164fe2963e41d634111f448ef4e99f1d55c4c234ab888a52f5114e89c952b711b111234c4c68bb2464af54e262c9092b5ca73be623be475923e2b6ab9ec45631b))
(k 7 11 0x736bac445c956497a58c6c2257a58add1108b31c8dd7c53af56f1322a5b8589133133c0f73133cf33908f99c56222b2bd0c5a1ab64860f1d27a14e449e6631122283ac6360592c4fe7798b4119e62c748f9013f844c758a22d4eb789aac4da5617a878590133c64aa48e92b64b160e2a467a2c4ea6c2acc51569d8f842b154e67cac4799e2567f9538acf46783c9754f5d43c2e22b3))))
(br 141
(k 7 10 0x588c689ca431864c543156f2989a6c2269742d1a2271542d4a23d62cb23a456225887fa3f294448ac7626ab22e85992226c542c89c563a4cc55c7d0b23b15888ff23d2b47cbf12e4762acb12e2fe2b1394a4c899114a4899deb14b90b2fcfb9f88693388ac45fc2d4af3)
(k 7 11 0x33d1f23b333dbec474a5559297dadc126b394931588a580b2c27e5f86f59a346597e44cbf59a4e5244cef4fc86a66a5588276b21763aa58090d1671324e2568b77c459ef30b132616116325294d92947557135b84ea3b0b04acce3a4ebee222ac9313b111392a5264b51d44899a26894e53aa509d80ac59715))))))
(br 128
(br 117
(br 136
(br 142
(k 7 11 0x55c54558ab46d641cd0308f3ac9c27cab4d88f1d4ab69a4f15a48d30a745ace34cc629d568dac9e44f889a6c35b4cf60f2d34987925457c4cc608b1e64ea2a3c47b1d9ec90952fe660f6bf28e7e2ac6794a7f9568b34e2a1463ca4c23d92cf15a5f9d68aa9)
(br 150
(br 92
(k 6 11 0x34ca51668d11335a7c46a4c24d5e4f97e27c46afe4e23c9f10a3c91e49d3ec905fcacbe8daf98d2911e28d12ab2262ac939384f9ecaba3e16cf)
(k 7 11 0x5891a7d11aa1a4f450d32c48d3e881c2d431172752a241268f11e35d3e10eb1578b167c3485a1e83a4e89aacfa11f5f15f0d52ce493a165891a1749256d431c84698433e866988f589268b290699969d12754d5a4ba3cfa184af23c47d4c38b1d4a1ec9b28269acc87a4ecb1675796763c4e8ac9))
(br 134
(br 162
(k 6 9 0x18e7934e721d4b18f7350f28d0ea1e51ad35c88d1d5531f023c47b4d1b5909f23da7693c8b11666597e755484987547b4d7327)
(k 7 12 0x4952b49c42cd34093f468fb2907b9d4b13eaa44951a2a5273aae440e5628759294ac9e64a27ea193f46d66536928615f438582c475ababe263fd3f0872c51623c9f3cd7c1267922ebecf13e47b4c1d5362c4c669abe5628c43867d8d465514bbaab2790ea2c6bed38f87908f95a268b0eaafb4e4f39))
(br 138
(k 7 11 0x1a65253a3ecb349cd31a675569e4a912f4cd274792f07556c9d667d92734c3c9ee1d5a6ad08f698c74da763ec90c91929b0ba7baa67aa5079318559e47f956894d8799382ad627915689698699fe8708b47b3c47a3e93aad527d)
(k 7 10 0x99a4e50cf35927e287592969693a74a1992ad099a3430a4e2868f2871f2fd1a89ac826c8dc0ab343302d31664ec9d735d14a3c9921e4a50af4eb253632415d6647cff40d5679468b919659b264e1922b53d3c9d46497221483a3e733ca35a745)))))
(br 146
(br 100
(br 81
(k 6 10 0x8fa1e7727c599ae4dabccf0cf6596613e6b33dae2710747ccb0ee21d36d74e8d72bccf9b89320572410b9858aedc5298795d29469ae51d938a58aa3c252cb33e1e564578f95134d2740e3b45)
(k 7 11 0x2cc2f64659a0679a6c8a8cf8588f18a932cc23d8aaf20679a6e5e6b1515ca8a49d15b88af11e35a7e7624c56a3c9b799e432e2a0d34ed2e0e18e69a3c8fb2c18b413aab48fa368a127b09856912f4d4c22cc7338d454a1af5d17a93d442bc4eb4d1f0faca1c4d824d1e9f698f363845a3d9e95))
(br 148
(k 6 11 0x6b122873dcab27228a8e9c68611e8715e952fc2be72a38590d4749d62a04818f723e51e1ed31471d30922267592449fa6683ae6d25a47f9868a27e69a1ca39ca34234b265a3a32d22bd)
(br 92
(k 6 9 0x216ad1565f9470d21e24c3caacb317e5599e2fde673a88ab9ca341ccb3478f3518b31acf72fd1a2744eb2cab26af34d879afc545e655a8e16a5)
(k 7 11 0x85a0e86a24919fe52af4a8855d463a4cc558e699d44a8c751a24e9d24f0d21a4359e558bf4750d79d454a2fc4eb2d7a3ccab1277991f40d2755c7455881a8c49d1e8faae3a8d3cd6415955a1d5a2ac42d5f0d51883aac869562aeb28728d1a21a46a1c7988f5599e23512a35289a9a63fd968728d7b39))))
(br 121
(br 142
(k 6 9 0x59c9c4fab5020bf2724ead12756d46b279040d84b0a1a559c6a28911a1c42ad2a5197e494095d103752eca433d7e2b51a1754aa9)
(br 134
(k 7 11 0x9c94a4e57a1a65286b28d7b398f93f91d643c9529c9395ed043de3e2e4549732ba2a5a21c2f5471f0c58fc4e733519e47ccf4fd0e7b88fa7f0b34d465f871215394693f23e9fa1cf72fcea272549f56329)
(k 7 11 0x9c98447d1355c9ccf40856acc89b3d922273946828e6ec9147395ecd4234a4ac4f22945894a2ad7b494488fac49791f44d5625f1363cd4558ab5197a2acc758d06722cc2ce265f1bc599464b92725d3b1f23e9bb3c1ef2b2ce3e8f0cf89b1d9225d0316267ce449d024282fa163f4525e9f99e2cc498f9f46797e117133dcbf46a46532d)))
(br 131
(br 142
(k 6 8 0x5e956858ab69d242fcea27e5d55aa44793e498af32cb32c2a39d86b13aa35eb24234c5818d32a68b29)
(k 7 12 0x4a4c915a44d1b3915e2c556598af89929518ab28da6bd0aba4889aae721a6ab5c828d1355ce51a0ab9ca24b95296926a559a685d241f557395881c556895e92f12f1f4dcb9648409927121489a7f3911a62c0e532d08b27626324c22ac5297a64acea615a8714aab2f54654896ac459b258a21c4e4faab08b3eac4c92f5a715))
(br 101
(br 142
(k 6 10 0x24e8f33c29c9731e3e67c4c9393b18c4ed661928f31d863e11f6722d9ea30e68a88d294a393867a948d54afc11a5ea74ff31d12949151472711e9493a97648639d42eb3cc94a5532f)
(br 134
(k 7 10 0x2720f269ce63e4e64e91d6426cd39c8755489ca6c2fcf73aaa54a5ed048f90a234b124e4e2949333d725143a99ea528ab15488994658b3cbd12747d0e1e48b34d635f9ccd4b08a1c9ed20fa48d865a15b93cf5471622457a3ad2c5e9623ad0eea0972a91669a1c5ea8c3eac67329)
(k 7 13 0x48c7c94c3c44993512527fce42529324e4b9ae5e27264a8b352e529678528249cd625ed24294b163ce46791a52ae412e9d0973ea3caf99eb9b0b243248d24d6663ca63e0853199ec90b3528cf64ae425c914596697a732987cb49a93633cf70ff3a99f3d548d307db0d243688b23cfaa90a94d4fa9687d69ce5623fd7a127a2a3c23e4eff11e23cad548bd4dcbd9315)))
(br 86
(br 100
(k 6 10 0xcf11f47acc26e1e89889a166b638a0a1d3b5991328d9f2d0d66389759851abe7631c8f67c743ec8f22c93628754d88ea2a8f23aff5987b13693a2a871d58e4750344c4751a9328d9f2f)
(k 7 11 0x978ab4bc21d571315629d9e57a8c69a8a14ea3679271471f10e48c4d56799c8614bc24cab28cc644da7395c90f4bc23d5f5999e49c0aeb31f2671355ce4a92260d689b3e8697ae51b3524e81a5e08f28c9367cbd531d))
(br 156
(k 7 11 0x9d9572d43682a513635e4e859a62ae8234e2a2266ba3f4186ac45786bcec47b3c3ec3ec4c34cfb1f40aae5a468ab33c8f95667a0440abe1b351624686d21658abcfa5c86d1139aa16af11357b4c2bcfab12361b2914e598af33c434926b296f2bd)
(k 6 10 0x1124d4cf2f6925c8bd11ecf64887c0c81d0c87c9e532d067aa54a1aea95897a10e6797a7117a9b64c545291f11a6b6488d0a9bab2652127248c3295e92911681a3d9f1d))))))))
(br 105
(br 131
(br 142
(k 6 8 0xa90bd6483faad734b15e3f95654c4c5c9290aba5a9f2d89c0c35cff6489522e271517a24d922528d388ff2acb94a45396e51b24bb21)
(k 7 12 0xa30f31114690ca4274d628d56b108d242c9a7893234659574f96ae42f6422e42c6722c6526488d5cdb64a133559f62a1929d2e52917294d1c2c4c94e891949ac2c5114a4d6ab96b5c234cb9a97a111a28b12f4fb4b8abfc5e827672bd12b9c95aab8784395a5e851aacfb358a840a1c438b74897257ca4245020f6af4eaf41225c9fd021fc95a06af35aae5b13))
(br 138
(k 7 12 0xab3ec4cff2267faf51d22622e9da26af099aacfad751889a76af09aaac86cecfad70fa6badc3e9fecb588cb226a35ece4196ff0479d55e09ea6ceb3b7fd1593250b12adae4cdfe2061de59c9e9652d5b64abc5a4f22c55264bfe8a10348e9264857acc3a8af559928fa59e455a8e3b11)
(br 89
(k 7 13 0xaf3fc408c546c4c468408faaf5ea8c8e9592e428b0f438ff7b94729081d64f251c751a3dca35e92721e8708f57ab4565ae215728ea4ea364c944697a193452ae2623c9ca4a47d0f9aa34478de43b2572485278e843c9d13484f77fb2c4362624f0d6b893c3489cb4fa49c7fa4f2508d2ae4e89cb57215f2708f5c95f030c94a50a818af27e4e96c4e8a28c2a6272d15e47c0e3b11)
(br 145
(k 7 10 0x1732d4346391e7fc74868b99692717b218ed8444c51af66a2531323428d5ebd0c5146af899aeb196ce44b41ae0690c35ae32d034b435d3e27ddf218ebcc15f27868cb44c26e7a89b5e5a28d132272d8ec4425a9992d57a76c95c858b2cf77f8b111a40d6264db494a44a58af28d92b91394d8a71ac4786b3da6e07596ba3b25)
(k 7 11 0xf321e28c5b95e52d1f1193c341930f5c9fe2b2af24432d92b993c9424ac95c85ca8cb70c95cb2e4e2dcf36ba261967b946b935c2ad5f1388cb43fc2c61ad75b886abc9dae4a0a5286a6ad7519292e48d23ec923a47d726ba8c579fe8e9036bade4a2ac539364f95a531aeb7035bbe4e8e91d6ba8c6b9ee223bc8692140e3a9b1925890e5181ae4e5f5596e4fb5de73f)))))
(br 129
(br 142
(br 81
(k 7 12 0xb733c4b48b2750d44859b3d924450d1de47aad52a513f559924b49d52ae49f89dc8d3f13a94cb51a24b173cd4a27f295b896a34a567b5c91892ca67e2767f1bd923257a17488a2d2552894a256e9b2162256e1df0755859528b333d075e87f1f69314e8b0b7b0a4a88a2444a6d92af)
(br 91
(k 6 8 0x1e53f4889557a4c6b97e4364617b618a854d145fa432983a2c112af4a91541cf22be26ab12f9192f8a87905d94cbc94afe7e9b)
(br 86
(k 6 8 0x4692222b114daac55893598af8399f290b324d9ea904b82ed2cff3f558ab25a9367ae46797211685a4d5e55d4322b132468acbd36c9)
(br 121
(k 6 8 0x4b45fc1c29516cf17296a7e33c67a7ed74a8b311ab926cd73c9ec4d93f1e5662955622c52d159e11a5154a9b5f9c45f9292e5661365cacd265293f558c7127292e59e5d)
(k 7 13 0x1e4ea0ea932ae2a0bf54a959e01e536c95798e1ac7959d7c2cc1ad5e933c9d42a65610d3ca6e7eab1122a4ba324b92a52a24c85ae4d73cb3cf7110bf33ce612d1e17e7f18a77abd262a49497a11b29679c516116cf18aaf0f22a5163155eb33d8478ba38d2c968cf0b27f0d6af38c4c5794a3bc7f2ec855707)))))
(br 138
(k 7 11 0x2be57e7264c94598b39ca0ea9057195165f9ee518589ee8f2fd52b710728c26e76b7588b75e8589569b3be222946289b5bd1592af16e97852a8b2f6490708b26e5e17cfab7a0c4c969367794a294c99294124b3b5ba0e07796f3d3ecde22d7)
(br 146
(br 107
(k 6 10 0xb78392914ec96786b3254a8b0f61ae46839293259e33cc90feb952a8c4e8a39389d29ca3468af85acc889922f4b112329162793244e53a57d66462f4acb25660d68f0a34eb254a9b)
(br 92
(k 6 9 0x11e9da9441d265f93f1e55623d3b59a342bd66678afa7c2c29546558f314a88a3ca359c9c3dd1a15f4348cb3888af15eb3648969ee851ec3593a50dee8f11e5fa8d4a9b)
(k 7 12 0x5b936b111e23d9ea32d24349d3deb289166c92b2488b73a891a3ca1936a32dc5b94667d65622722de529119e59d657a4345b9de595289b28d59295922cd2913659a527520e29d9eb129477936136ad59b268aaf19e2f5662f5220cf519628f2cc5b94617a2be1b69478a359a2459b254b27)))
(br 134
(br 136
(k 7 9 0x32433cf23ec9b64cbc19f2b9c8ab33e5a0f68d0755999f2fa2ae4978755785f2fc3d8beaf5992b169afcb54a1ed2907ba1cb52b67c4c9e90b4fe522c48d282a514a51a267b96b5c518d72951644d5608742accb723c5bcb65727)
(k 7 11 0x10b49d411669f8d7678cf19eb116667af55f29226938cf5891a648af15e4db257a28264cec64af4458c935b3d4b2f07d8cf2ce87271662e48d67c4e525049da832d4a41675fa2cbd92ad24e898d79fa4625e90d64a90b128d5f3952adc6492b9c8852430b504c917e67ca572277592825b93f4d98b2313b5b98a85ca5aef3))
(br 150
(br 136
(k 7 12 0x1f60f649a1ca45987b4db2445956958654ad4b270fa638af558af57d662bc870be0e26b57aae0e2ac63957692a463b254a0ca56a4cab28c25ca93e9ed9f13043ac4ca1927d3d94ad717e8392b6796650d3619e83aad5a15707256cf47907324a50ef83aad4633cb3166579ae5599f4320e4d84d91a791ad6633e9e2bccf899af5f42cf6b9)
(k 7 13 0x282a502e4439663ba059f1394885acc9b19eb916667c4d92ad093a1e52123295aeb15b8779666bc3d4608795ea55196f4103ea8d9f2989ce44a4c9579725b8b3878c72dcc917263a945e95ab3146cf89cbc294b3938a1ca494c2daef31291625e835ac65264ced5e234a532572274b94a5ae0d6810d6ab2e4c91025c9932f1721acaf9fd574115f4595f15f4355ca62707))
(k 0 0 0x0))))))
(br 123
(br 101
(k 7 11 0x13b1312252c9cff0c91930f29f115c8a50a5a0a52b34464e32511294b310e24f451fd0244572cf89cb42cdfe484ff13a7fc9d4a2cccf08b8ef434d89328cb393a95732515f8988d5c843a1f1311146ae45c927648459d552ff598a314564a5c4ed46871522352eb96794124f2544425ce21467193b244b6769396997aa54b0d10d5482a54659a964e7f8a4ac4bd3262715)
(br 121
(k 7 11 0x1530d19e4b4bd13aa559c9c0b3a2a0459a74c79a92914abf06b31502cf088a8294d1502b311654b1e5a25c54a94a28a0c7eb6b30adcb5519aa524eca9514fa2a54acf86c4c598b34691f2cd362cca911a8888552a6e1ab9)
(k 7 10 0x16e3259ea306b678a556c3db3e1a2530d0a586cb5371125e14b158882d917257f8b94a4aebfc5cc9c548ff9492727aa2bfd92ad959592a49a93596b252921a33cb99687932464ab28525a949eca3a2c4626b30cf949924356e4b46796625ca55b859abd470d979291668ab2412651d3e5ab905f95f290f6cf96c4e22fb)))
(br 135
(br 101
(k 7 12 0x67a0433d6694a34bd156638436468b21a9d83889d9ccee8a735884eaad451930d22a96842aa4c94e68a45c8b2a4c986ced46a51664ea5a26cb30b39aa22ab3c837b241dd3aa551ae41925cace4a166c98a88d444496468ab24f203e95d172358bfc4589c9dc7f25d3a4a452ccd1f0fa7f0c94b946cf968559394e9f4bd09b2de722ad52a53262a25ca30da4309d4bc7c52a9c7f12e51b3e1b13)
(br 89
(k 7 11 0x1fead445070a59ca0e93846a9ccf6ba8c6395e3fc865385cd752d3fe222529a94b45838cf56cac9684a6b73951a222b25ca1c5cab2649e45ca8e4b0b11a13b3b33d4a5e85290d64ced292f4cf978234cf116ab9c8cf97cd455a5f2921a96821a6e5ec956953545452e4259163da74ab18a4e957150ab67cb60f13)
(k 7 10 0x13f31c529cc495fe0afa58e725445af23115648c72b264a530d5bc4c9493a1dc9b17294b5ccf9686ba762a0a59cb5c378a52f4f622abd324c6af33e1a11e77a94b985a8c96867ab425aa5479dea39ca2228c51a94cf9292d2b467a2a2956e294ad9358a86767b5d47390548b13fd0529969391465d0af628cf6b85f14cfa7118aad9ac1e26ab)))
(k 6 8 0x89cb46491394c3448cbb1d0c94a4abcb62614a22c93599763af325a57e1a8e8a558b2c49d1d1118ec8d661fe8ec45f615739474c9156b7898175531d113475124b552a50a93e9fe224a952ac59715))))))
(br 123
(br 136
(br 121
(k 7 11 0x26c359961accba18b3294974d93f69d144b89b15ba2c7c4dafca28c53486b16d729f5986b1fc8b0a9ac9b4ae92d4d6d24b6b62e4c9a28ff5f528439470b46c4392ecb145a7a6e4b4fa7b67c4c698ada3769236a99a8575733f09f24d734b92a5242ccb50ca1889afc4e5aeb)
(br 100
(k 7 10 0x1271463fc3a9172759c2ca18a18c79b9ed670311e23e4e28c8f5c8b37fb4c1c449cdd5e51572fb0930ea8ba28d324c2bcea94a2ed215e931fe57a2d6e0874fb4c3e94a43acc9aa52af33cf60a5af90e9f20693abccf51c4c6786791ea919f1328a69c9d4a11e49d2c1d68b2725d722a447916a524e54acdfecb)
(br 86
(k 6 10 0x610b344d36c50b344cafbad1a33c9d1fe5793649dd675b49e489a5a26cd313713226fb24ecbb4ca433e2622665cd52922665d75fe2ba754d48fcf5d6a9045dd6d3469261d75d3a99eb9)
(k 7 11 0xfb216b33ad1332c5793679126758eb2267b598899ed3649d96a91367d8579ecb789927658cb75ca449eba3f8aea95362bd26478a965ae4859a64d95e93a26184a3125309edd62cc51baccf1274b493da5d75f1d659abcf23ec9b49cff19f13071afbad5249c8fa8d729f))))
(br 148
(br 121
(k 6 9 0x5f88d4dcfcb3196cf19e126b31463db3cdb1319e5885459e81071a8a34b11e8752baa8a34b1298a326c67a5c931364b91f4995c929b4d2eb)
(br 101
(k 7 13 0x4688d568ea12593310c95c94750dfeb30ad32572cf21eeb226113a5913ae88124ea2ad12589c3cae9134ed4352eeac99892721f13286ff598c915a64ae59e43dd75f2568791515a64acdfe24c972cc64b3d7226c974ac51c3dd657)
(k 7 11 0x29c64c4c5794e819f6235365199e09333cd31359ab417253966127634dab47f95e29c3894e9b5bcae06172ad4ada62bcb97dcbc758ff14b46bacb7958d344c51d46eb87885a4ca30ff2be16b31664d97275226819a6678ff59a355b25)))
(br 160
(br 146
(k 5 9 0x9d224af599d6bd02ce1e8942a06a505ec0e5679da4126599a67542a06b9)
(k 7 13 0x3ac898af44d92a314e8192b6992b15ec989adc4b569af98a57cc52a5d6f31921fec9afb2c28e361370328c7fb4c2f5464dc4d6e4ac91051bad625e8a952c3c2a54a2bf134b9133fe2ac965864acc59aa464a5c4bae45897aeb799c440cd344d6e1229592651a94296b2af1622bd5f5297b1309144851ac4bd3c8a554bacb98d875887d7d1727a3b9d54aa9069d14eab96582c4bdac952eb2e5e685))
(br 144
(k 6 10 0x21ea3136b719ecb2766792543d4621f3b5b8146859dc3c9165a9424aa32dd3e2dccb48af45e842a4b470cb67cec21e4ab952bcc44de629d6ec9)
(br 100
(k 6 7 0x932ccd328c2f94e3fe26b71622a489a5cea8a8699fe5724e7fd7ec2cb0b32becb3a93b4bccb438cb7f851926cb34d72ad)
(k 7 13 0x2268b24c9b34cb314e5ca4a8f24a44e1ea3136b712587b2cad11b11787b2d0a0d29f43e4aa509b8991757c3aafccf499a6598499a65997ca70eb599a725479252270f5189110b0f10f429e43a8a52c47542aa59610f510eb67869966c512b599a646e2665da51a7914e8987565aa55b35))))))
(br 129
(br 148
(br 81
(k 7 10 0xf3172c9474d719e26ceb35d4e550f375846db5ae22a7f24c4e6a6a1b3e2624cc95ccb41fc87898c944d1d4d8f37584fd924fd6ea708111ac99db3dae8b0f37589ca35ae3e9722f42ca3467b263a9d0a789a0e19f1349d5a2dc24b6d4dac5ae2242264a29ccf38d644dae59259d43272eb286cf41e3aaf)
(br 91
(k 6 8 0x7dabcd71aea70d33f94e2452d1152fabd271306ba3b3f4d90b12585a6c4da3a48a9d16bf03e92b34a2dfe23d5e6b8af4547f87316daf3f4c536b1)
(br 86
(k 7 10 0x579aea71564999eb911d4d95e2bd4e15e93126cf5ccbc3f8914e8b32bd2621731928af2749333d7215f0b1fe57d0d4e870b34e88b11a48accab166559926b628ab34d4e12faeaae1228bafacc315668aabd262bd5325ab4d0d9f13)
(k 7 11 0x5993633d1669cc426d5e69ae4358ff4c50e15e67ce45599e57d1e264c45799f136489b6b9ec2447fa62751a6d74391d35c8b2bd7e58845cc4b910e3ad62d788a3c1a68eabcd650d471aca39c438b5e422e4eb1728f5f838bacd758c1c275666997e34d4e1527b67826c719f99e6b2fe3a13f27e935994e67a1c4dd1e53ac45494e4d91ebf758679ac9f93b4fd9e872fc47ac5aef3))))
(br 133
(br 136
(k 7 12 0x58a3c90accd7075989fe2fc96a1daf3717e518f2799ae35eb233d93251922fd36272a512b51cf33108798ab4c97f9d6484f321ca7b3dae0ff3ad574b17e55a6cf38ea9c6b956799551e7596783f95e9b21c75a9e6b14f8ed2c678e22bccf3dc84eab9)
(br 156
(k 7 11 0xcf3fca38d7a9a9eaf15e9084dadd6226ca7abd46c91fe53d2111e5b946b157d0421ca333c67a9ef319ed70b26babd4a2dc5799ea3648af33ceb1d667b5d635907fa6c2ae9b56a9c8f35c2ac37acccf569e74f3c867d3c9eab46795775a3cd64fccf0b929e7e67d3d471d)
(k 6 9 0x47485192ad17e9b9af1b1596ba3a2dc67a8d93251e646c67bcce212b324d73cd4b5992c84568af2fd3711e5895e5fb5e364fceb798799af690d752ae453936569e629eaf51b264b41)))
(br 138
(k 7 10 0xb716e1633b69ce45e9254e54a2733715f070b14d946d71ae9cc4d6e29d1343cad13952b5da61d44fd1b51b5c838d78d88b116b71af1b89a95534116e136b71fead9889d9ecad15f4da8c539476b849abe791d536b79c8d3097a275f4d92f44da6ad14e6b89389858cdd134dadc2bd362dca96b8a989a8e82c9)
(br 158
(k 7 15 0x11b3cd3910a2c4cf15ebd9c9e75915e5b8b75291b0ea6badc75bcd63410798f3679c64244c2ad5a5184dd0d6e2ae7e1e74375a9c569e629d46cf9cc749ba267989b44dae3fc3aabcd70ab98c4d8a1660f3314fcaf3d857ce5d7432268eb4c7f93f4dadc759522aceb156d35cab44d98a4fda6d70d72e64675bcd4e0eb1d672710ea429e6b914e6bb142194a24c53a147b3aaa59f11)
(br 88
(k 7 11 0x14520e759f4a53894e89ce429c29d9ec90a79cb5d462bc45a9438a629ca6c9c936d75b89b29ceb35de75914e428af29d13152d7518af26cd744d6e2f4ab156771d6295aea338d043a9ae5666e1d4ab2bccf8984d956753cd4f11)
(k 7 11 0x89ce45186bbcce3210f3acaf444c9cb5d46c9027489519c64244c559167123c89ab4599ae8994ea39cc745194e1ac388f7215c87b28c9c9c4a90752b52651c9e271107920e8f2b4b716e679567108d1d4f235a9c5bc4e7229c9b0794dadcad23a97a273916f21648192af35d4e6b2be2bd5667c4e22c5))))))
(br 117
(br 121
(br 148
(k 7 13 0xa725cab24c4b9272d22c4b94e47a7e4fd264fd9e6b1135659e286a5a3d561111c67e8791eab3a84499e7d2451a0b326e162158a49cfc5754f0f0a9acb3cd287126678cf13f67c2c4794ed3408b323ed712669a3ccf29d1aa31462a48528d1a2228d96afc88a722a50a0a326e7e42d17392a4fa4b4d2b1)
(br 136
(k 7 11 0x9ca8632da611b69abf3953cf49f87905fa353a2fceab90eaa9a291b1967914628d7289a2457cf28da9c50d5f3cac429cd629d4629d62d39cc7c9c8892e489ce66a5143acd4958b18fa273954b3c14e89c7428475ada7f1f9c88f56d134965b0b)
(br 156
(br 88
(k 6 10 0x23f4728e56d1346d1f51d04898cf9585f13767a1ea713ed72b618ec59ba3e3612642d031b08f32ccf28c5a7909f40b4c69a963f59)
(k 7 12 0x45cafaf48ba6eaf87987c74159538d6bd14e35c767a50446cd4ad8a724cf31d8991d2f4295a69308d34d0252a25471f117476964dc59d6d4641d3e4dd079f829c6b8ecf4b7aba29c9f296b21bc8727eb71315615c6f1aeb6a38fc2c11eab408a721f130d729c53d2cf229e271d46b143695228e161ad5928d7a2943595b539aea3286a398b139a84b9271311e56d4e898a56ba8e3acf))
(k 7 13 0x4fe168fa4cb497275044972719a9a604b94751389a759071a8ae63e29c429e438a24a8ae61610e3caad8a8109b25cbf4484492f5126d4e27cbf85af49681a6a23c9c4348f285ac849a8f2b47c51c8d52b1))))
(br 131
(br 88
(k 6 9 0x4ac28daf2d19642838d4c6ba8e8288aa42ace64999632c38a7c51d1f38b5d4624ca7156539c4a3024d4b1f5390ecb69ce41ccd33a8a3262d387838a8daf29)
(br 95
(k 4 6 0x8d47485af4528858598b4144529)
(br 81
(k 6 9 0xd744cd434d2624ca544c7424da629553410a722673111525e852ce487b4c49aa66b1505e91aa722672205112355a4fc2c24e722f454e72d304b44a361e275af29)
(k 7 11 0x18a2bcd385ce41a7150af92c2e73351a629e16628d217a529c51229d53411524e6171108d9c9a68590b45455a165e85c94f0b0ad55b1503399a8539261564f94e8d8588d62ce63a0b4a9cb9858ab29d8a8114e85889275a6bda088d34c3ad14494ad559393ac2e2279))))
(br 127
(k 7 10 0x11d4a4156c529cf28e88a9e68229c879cab453853aad3e29c2173953cf4ea42d1f0f72b14e9f27aad43885a7d7e2ac6991e7558c444997a4544f54f390559c8d224d232943929152a75f87521f2909b3c8594592626c9369ce562cb)
(k 7 10 0x2c42a50a56cd456c759f1b0bf9491d67b2c52857ca52623aad6289b9971d21c4d55a28e9765c4d9e0add7e6a8f1352bdaea332d633912635d2b1af290e265d1d62163390f69594789cd49192b9c8752fc9cac63622c731ec939faa59f11))))
(br 121
(br 135
(k 7 11 0x19ea9324838a741ccb678cb8fce4599961c54e47c48d4e9b3c8ab33c9b51c74558d32cc47da69b32d3a28cadb4d4e0f6b312ecb67ae4ad8a322e462ac4bb2cb30890de9d56d66a38f8cb097a0a6d6226c64acd8a136c51564dd6c4e8a95398ab39488da8c1f5467b32d9f13)
(k 7 12 0x8993f8eca48e854cacfb5ca26cf0cf8993f8ec2c5286b07b5fc2d72126a5314cf89c6c2b51f42c2b592c523ea315b4482de7f5b948c92ad8a859ac5193e4d89b28c51adcd6b16b85393f8fae453c749fa5e4749fd64f24744feb31f519232942dc7113e5faccfd62d78d828ca78fae49490785c744fe52859072b33f8fb5e42d3))
(br 125
(k 5 7 0x898f70b25285adc85b2c32494ade2665c542bd9e2c4cf919151574733e271b)
(br 105
(k 7 10 0xa5c7cc542c62a168744c65ac448d964958a0cbaea731313165ac6530f23e4e4af296ab8590b4a444e528f93f85c44f620e8982a4e2896bc2c899aeb15b885a5264a7464ac49365c848996e1164db5c64ab65e22658ca447b264a2ac90c2e0e0fe26c4a4ae8b58c3cad1364789b43b259715)
(k 7 11 0x25262acc2ad6f13136598b33d889aac89a6d6e56c2c274758592394962cb0c9192ad898a52c597150456829cb2529569154a56e14e94adc4567294ab5561414a58aad59894a7464a9c192a545894a2e4639ac5970f)))))))))))))
(br 105
(br 138
(br 78
(br 122
(br 94
(k 7 14 0x284792922bc9b27c99a96d74adf23de72511f3010f9508f24e54928c6c418795987947a361d68397a6417c6b1e4fe153359fc859d683578289d679045bae82894a4f625280d4d1e404834cc1c20d5e3b4a53f93e41d0f20e3e65e8327dd641c48e833980a8c25eb8a2475ca443a66aa27d0f21e4fdbc264ba4e647010fe4fbae8227c8f0fe43d1e4fd04a21cc4f9444fbacf2cb)
(br 89
(k 7 10 0x13b14628ddb251dacb0eb112163e6762065ae91961af250fb3951832aa5d20fb3911ef92a454ba4eaa51070f70f74852a2596ab08f1be4a5060e1be5e3dc749b480c84909ee2a52d74c3c47d0f90925445eeeb399071d72f1d6a314175a9cb492d878f775a3d4a41ccb4bc4ad96808f28f19628e229f2268389cc4e5e6f3e8405463dd6c838f651d2d2b0ea51a1f0b20e4947597bad5e99)
(br 97
(k 7 11 0x89be5292530710f111ae2731d0a13aca60e41ca5bbc99a0e227b29675a364a5112be88911a5be6562232b0eb1b0eaeb5381d6732f52a3c839365393747d0744c2ae72ef2c8ab87877a3e2acbb113e6024a5aea32024bcfa1fc77a0eaf3592b46d2f1df4b25ea54784bd1e75539074bc7592f95c450699)
(br 98
(k 6 9 0x94c1c4189eaae3ae913e29cab74be44ac832e9521442ea1d3e1ec3d9d25d55c44479114193e07d3fbbc9f55846d3e419cc97851889d68753a6427341838872ae222ac53a5e834c855c75d2a5)
(k 7 10 0x44e363d8979648dbe44ae5ea547843be529518ed205d2197291ee439d31122274bb423d9623c8788a955247c44d372231f8d8f6e923e47444d5e43ce5dea31d23bcff948873a6221644fa24e9768ef3fd0f52b2d56c7)))))
(br 116
(br 142
(k 6 10 0xaf32c90a1e51acc528c755846dde89b1c4787b28c95a3cc68bb255e11e89c3cc722e9b89f89a8d66f910f5794a22287946a559887abd9307)
(br 82
(k 6 8 0xf743c9f043d33197cb147685b28df24ec8cbb511548f949c7cb5e2eb30af4c8a740e7624f114bc752652640c4d946f949c4f4a37cb5e2ec9)
(k 7 11 0x162548f90fe2aa8ab10f67cb253651d2310f27d4655be4ed3ec4c20cef5890749e2243c4e58e7d1325593e43c8327cfa49d15f221e93bbc42e1e4facdda40d131034d84dc0d4e938812067b4b62683954319261ec9381d1592af107589f242dda1461166f1eca49d55a1ec51ca4408df175795592d7)))
(br 124
(br 81
(br 107
(k 5 6 0x8babc52acc808b6d2dde1dec389ce46199221cab45d4b25)
(k 7 12 0x4747ba3ac30af75852a3abd192af4d8c35388db24c30c9a287152a3abd47cdc24b3b528406b72327292ced5e4bc45d3f2575acc4f54b9c92546ca59384daf63a49499ce586ef1de21aaf6493e17a2b66f29d670f17b1d17ac9978a5075d1d669f28e4d831abcd653b264a064d14d6af26ca50af2a94b0d10e5790f3bd86a115e52acc3bc6b5895661899599f67313))
(br 141
(k 6 10 0x11d57a5e5894e4bd1f3712fa29d64c875cbd1f2b1279593e8ebbc578c927e8a52831a7cfa15e6b29d3313)
(br 136
(k 6 8 0xef0b375cac1fcaf31d36079579ff015981ad5f23779ec2969921d86136a5cdca5bbc75cad5e29480a5675a65668f)
(k 7 11 0x4f906c511357acc12b75cf5863ad662bc49cf34b1665ebdc4aceb618ff24cc9578993ad661bd233fc57b257b3da2896af49398a6498e31dd6870b39392675bdd4a8f14a9582caf5ae0f2af06b75a959220c20dd6b111d4ad1eaf06b52a9ca291e5398e8791d4acc743d5e16cc72570f3e92b75acd332f))))
(br 128
(br 136
(k 7 10 0x65ac4a31467d10799bfc3c90732c95a3d925253219259256839ac4ca3caa4ac27c7f58b2c588ea4ad2d4c956b33ebac15e619667220e65ac55210ea94e5321d449d1f75ac449dd6b311e52e3ec33c84193647cdc52d371f11f75b2d93451922cc3ad674b3c857a65471d)
(br 131
(k 6 10 0x659534cdf562186a30cb14681aa699beac68b4129689889b0d4632c5590ea35897a0d65190f6d64cd41d6c9266263245995e999086195e9908f619ae57b25471d)
(k 7 10 0x1131ee899633510e91859abc53b0d3244cb322e55b0c4d9ae35d66b19a97aa30378f77f9477d4c97a1ec53a8c7fa3cd70af3d83aab4438f2af479474564c9424cff3e8ff126919fe7d15226c873fe73355897a3ac56962ff64875a663acb)))
(br 118
(br 101
(k 6 9 0x8f27d4a0fa9f89c2c465395284a51997cac8c91f1fd32ad232c975bdc325625695623aab6384fac4ad498894854918e868ab77ce4fa485494345993b56c644f89f598932649f56c95d6ff)
(br 136
(k 5 8 0x9bb0c45d0f4bdd6b30c78e9d661cac5054975c7c2b586ef)
(br 141
(k 5 9 0xd73bc8f8ef9cd14c71867788ca731f7fa1b2f1363fdde25cad6bac4a30c67793e81a1b13)
(k 7 12 0x1ec6bac44dd1f61bdc7ba3e42e1a77a8c589568b8f775875acd322cc30cd74a8c37b8c30af27e8ac9898c975ab4f6166f7478598c989c2c2cdd64d8b352891a6cad61bdd47250eb3de322f652648588eb479dec729c53a26af226578a52327d7f919232f775acd3216631dd644d5e9907d8cac49ba2621f1318eff4d9ae75b24819de14547d2b2f9df39af91340d0d3de52c35688fbdd472f))))
(k 7 10 0xc9186f716264a52ff06494b3b89a8c32682948c3192a57b8c94a5ff2f17a2f47b946a59ca5264c9435e8244d931b0eb5897a649393254a272a52522b46b9cac49c9d6bd25252d539c952c97fb2c2ac90b0cd7a0a524846ba7264d2dfe4d42a5621ae87a8d4b414a5d707))))))
(br 94
(br 66
(br 141
(k 7 11 0x99294d71de44cd66b8779f46b4c8ad35d2aaf1966b8629ac89254cb64a5c7f835addae619331fc3be12a29ad5e1ac35cf465c154a8f07f4a8819f27f8988f2bc35e0a7f38889be44ac25929b0899e8f94a87f91f75b2c869fe14d5b84b5d620eb9ac243ea1af90fe2dbfe2623c84c7cd782a7c8290542dda1d67f3bc8f4f8f93b592a3)
(br 131
(k 7 10 0xb70eb7fabc405fe990fe1fc3fa1e1a82a94408873254b22c4d602eb7f87f0cba5bae1a970ff35cc3568a5a566b42d5e1ac84cbc7fa134b0fe2951305a9a3c43e1a2bd13252eb15a64c24fe4249abae02a3)
(br 101
(k 7 10 0x26c77c244c887529367309cbac7f4b88f8eb879bc43dd67f518759471f43c7f4d88fa2f093e4834fc343dd051eef9528999473932491c06128f1124c8c92029943844906a51061f4fe995b83ea951e21d361634527685c3c4e53580a4a2c6628fbac988fa419fd3eff)
(br 151
(k 7 13 0x6b59a0441887325360d6c910e3ec3c21e4aeb59bfc6b9665790d1d664bfd2e3b4f70c53dc6b20a649fcd2ff15e4e4c920a64c24fe810d6425197b95d36ad0f63fc3fd93133581fd0f52c34ff418ff1fe3fe1ea5598956badc16c44a2c959ad4a2566b5788b16c649ad5a3dd373bc5446ba1f69768ff324d7515f235cc984c95368f082a131f44cef40877bb49dbdd1e2b476a0e1aa3)
(br 146
(k 7 11 0x1ad32af0af15e43bfd32b3052ce5098690b19dfe9f13d3dce63de1a48d3b2265a6776b19dfe9b14a4f89521b13418733fcd613eff1fea55989f255aeb72127ba262bd1f1d689a0c588d6b3052cdcfe9b86a8c358fe2244ce12a29ac7f1f327a584f8fe52be414a4d9fdf3099e9092129b24ea57b87ba026b1864d9fd468f)
(k 7 10 0xf711323eeb868eb325fe97162899137b9fe9f07f3fe26205197ba6c4dd017ba3c6b8d611f7f9ae7a23cb37b8af21aa51fe7d89adc44cef4050223ea7c4c89abe1ad5eb321e5793744cfe9b0eb87a164dd4f89a0e1a1de809ad1ea3))))))
(br 60
(br 81
(k 7 11 0x44c759ea832cc7abbc47dd6769de20deb3921212a7f759eb070f58f8759ea7f8387a953759fc9f6587f2bc8ebd5df1b0b11ac9c9fdde21d96ab089ab4d613eb1598569927f27c56a5c87658af226ed1ea27337759fd070d0af30cd60ab77abc77b0cfe8f)
(br 71
(k 7 10 0x7c9deaf30c92a36d71ee27cd7448af3fc2427cc94388dbbd5e47cef61877c6dae1569da472532d1b7adbc8d88da72ab0cb46e669f448ab3f9f4a28f5998b321ecb3be5e1ac2b58a4496c76d16363dc6d5153343e4b27)
(br 76
(k 6 10 0x1061deff35a5ceb1fe7aacc0ad35996ff978cb8d8cb16e97996ff7c8579672f32d1b7acf4779663bcb37f83adfeb33be5e10e4fbfd961969727e3727)
(br 86
(k 6 8 0x2dc8b07fb5d6e57956951ae41996494cb55845adc878fe47dd6cb7f83fb5e369f06b9fc59bae1a35c83bad5635c35c1ceb08b97a0e75acdfe97)
(k 7 12 0xa108150a5c38aac1f6723fd3e0ceff236559fe84ac244d09226f99c9f42adf276b5d422ac1f6268fa0eff0498d9fe55b5d2ab709caad2e1f3090923b50f39bac1f2b71627ca1e72ff508508fa41c343b4f93e83f9f6127aaac4a8fa254890e20ff459c9f69242ceb41bfd3ecb)))))
(br 54
(br 146
(k 7 12 0xad84a2c225293e5095b916a10a17f8b1162a13f894c255a9b21e2ccde10e35a6cb17f8ad0d6b70eda2a62528a17a9017fa6cfe224aaa6c809ac3d512b357a64256a57c941285ea848ff35c9b4247c9ea84abc7fa627aa127f095abcd77c9ea849ae5e438a29ea991fe849eaa121ea52b5ee8f2365584da843fa951ea3)
(br 141
(k 6 11 0x162ef226779ad5e9915a0f9416567aa64ad3fa6c8489b4dcef32c95abe5e224959496b9c4cb82a3c4c844c4d9232c5a49eb24d6997aa5c899de6588f648ef4155aa3)
(br 131
(k 6 10 0x22c3fa84829424bc4494b05a9a3c7a9969704dcff094584265e3266294bfd2e18a3fc151ead1fe30cff242f5b48b13accb202828ff58a2c7aa026ba9a640ad84a056215a812ac8f11e5d32cfea3)
(k 7 13 0x2843d5664d89b77a64ad226a312e2128b0af26e7f84a6d5a10f4d9ee7ad6d134dc4bbbd3244c6495b093dc4186b64bd47aa12ef51a044b8a1155284fe9b6589b4a41fd364b917095683bcd6970c94496232d1335a2c8fa2677931659fd32ff26e3883aa94a16592b256504fa988c97aa24959926b09b3de6e6589b779fd323bd095686b23e779fd468f))))
(br 48
(br 81
(k 7 10 0xfea104da9495284fe1fc9f3ec6c6487f10e71528649fd42404ad3e420e499a9db393ec345092a3bc40672404ef84c1c43b2cfaab0ef4155a44cef948f564864a6cef8d89512d4d60361434849925d116ad838779f4899ac438de57acc4395e43537759ea830fe0fec97a9377ba023d50f77a6e7281)
(br 101
(k 7 10 0x7f87d1ce1255a8486887558870c61d9f51d20dfe9f02bbfd621f2b12ae5651d1d13ba4a3aff4f8f5474a5bfdde9b0a19483fa84a527e1a2b4a52846b1393254a56942f707d4f9530ad2bced3620f4b54c9295b3b509fdfe8b2128692f948c93d6361f4a51d48e93e95b08ab21a7ba847ba96721fc86bad5a97)
(br 91
(k 7 9 0x35c44a7c40956950225fed74f86b21eb31567fb5d4a8b23e32626839070fb3990a5c9b8529ac559f43ea8626474a5c4cff14a4a942f514b54cd7098385f23a7a953849537f9ae3e2248da7ca11fe4a5098da55ae7f)
(k 7 13 0x284508a15987f55a2c4bd21414f62ad0e4aabc52942971ee3de5e3fc7fa7e6647529136c98792f2267ba7dd63fc8292f8790975a6c4a50940a555e22683aac7fb248690d25eff59992eb4b8f725a3fd3550ce441e0a50a3b2901ed36814945792e22677a05372f41e5a1633513729508ef46e0b09084a6e5e7bb24fead))))
(k 7 10 0xb74bc3fd624bc8f7bb2d070ad15a6b2c4922c66607559992ad0eacb75a5c5092a3e84f9f44e6028158a8c6493d13f498d8a1659355260e1931b15651c1cba2544d90135d1e810958d94635d6e65a86c21467d1923dca347a041f5963dc6b5b87d51a86720b241cd32d0a33492ac90c93a844e5e83cd485a6f2934a855a7f)))))
(br 86
(br 130
(br 101
(k 7 10 0x12f492a45598e3fa645589f63c248f887a3e7923e7f558ed1fc1b4ea3faac9963a6c25cfa27c934250a0a38f9de975587b22c459848563a948389f26cf210746cd293548b325e931163eadcda8789b0eaa913659a148b638930da9923e47ce29b1364f91b499a4feff)
(br 141
(k 7 9 0x11316eff1562952e4997c4bb5c3c90a156a53fa9c3fc9b35e3e2dcc38393f54c719591c16d362a52635c3fa9c8f91f539ae5b6188f9af3f2532b5b8939fe84c7c3fc4d8e5d13b3fd0910963a6e3e2bc8ea6e5617ca78987f28dae9f)
(br 131
(k 6 8 0x166af54c28e1622c936b98729186a596653caf35e168f29e314b31854a43ca36b986ab04bd3d662de961c46196e7b0e29faac61a2e66ff)
(br 116
(k 7 12 0x77b0c2dd2a3bc6d49b5c4d96e858b710a6b9366f17caf0f29f59a0481a3e2949d8a595adcb631566149a790aa509395abc87b5e168f07f4d9ae0ea7f61859a6cd723e1fca79fa9ec33caac778c326e3e0fe57cac9d84fcd6b6a7c4cb62bd66c7)
(k 7 10 0x4acc3146d7252294af35d6e26457a6ca359a048f8a2cacb659a3c899ae778713591335d1618aa91de7f1c5362270f23e899b566ff0950d75b26e3e46461ca65631494a126b26c58ace261f4a530c3fa6ddec712f25e93d2dde1875b0c230cf21fe9b54a134b8f88798e9b30c4798f2706d94b5e5711)))))
(br 118
(br 84
(k 6 11 0x85c6c948a0adcfa29e8b0d0e9579ae75a3c779367ba3616e51264c916f414642862677ca48fbae5eff1364791f4a946136ff12f4191eeb7b84db0dd2c7)
(br 60
(k 7 10 0x13e2644caacfeff21623c85c4d5e5bc8f92f899967d7f89f22c4793e45bfdaeb70fe1fd021d337435135789f12774a3dae24b494c4659ae2a67f4ddbdfec91365391e515377b88f2269ba2c9b7f8a723c23e72ff55b0c7b8d723c47a72f71498fbfd920994fbfd96eb)
(br 66
(k 7 10 0x35ceb58947411ee590af5b8a344cf761ca428d13858b131ca9badfe4a5ef190a29d5175298e11e45ad250c0c3f98ef761ba489913758e946dae1d29b44e0644c2bf314de72eb7b892a27414a48fce454cfe26d8e52d139995375cc5fec9)
(k 7 11 0x7bc445598e44cf77fc943be064edfe589467bce449889abcd75b92b1ef3761ca48e863d24fa3bd134dd31b48c30459d4956bc2cefaa8a49f51d50ba444cd73ac75a8c89abe1622c25d622be5eeb1164aa5ec77f84bbad297bc6426cea292811d275349133a63ac9))))
(br 116
(br 123
(k 6 9 0x31e6b131135989963a6c89853d15924d4c9868a79b845c4e5244c832229b63b0c464c94290d23c98a3e11f459bc44daa5)
(k 7 11 0x752ad1d44458b1c4ee623e93b4284d8ff3b48d531028689b63d95922bca89b461d4c9da2698986523bc57cdc175361754b3108f2be6e77c249488b0ea8f11e7f9bb5e230315e528578ab849af1110f5592ba2c7422daf295b88528caf35d6656cab23b1b1164450d4a6576326a1e63a889291171199845c44da23d473761911214a323aaf10a2bc8f3686b46d46c311e45d46868a394b5d9307))
(br 132
(br 100
(k 7 11 0xa344c75d2c41dd7351fe92a2283a362231f44c4992e47c1dd75f19613e47cdea54d56223c9b14a4dc7c46dd67fb2cfe204af2954f3b0fe5785d978952c5fe7bca486a0226e65bad2f4463e434cb46c2bd2654cfeeb83c5c8fa1a89a0e07f0ff3b4dac5139284b936b123ef721a8fc4e7244d1b1d72f1d7079a92f47c97c941d76754dff3d888f714baecbc9784dac4957fc949795f1341e5275)
(br 148
(k 6 9 0x1865b8cb499a441c83a26af142d75b8ef41d1325e899ef3761a0477a0e08b54b0cca186f7509d44992e11737618ff3bd361fdaeb1)
(br 136
(k 6 8 0x4bca32045d2c440849974a550c5c4b8ca0fe4bac42ce3ef750859a7c579aeb73c9d430ccb3f8eb5383acea799e8ef518d741d1f0a13f9164bbbd62ab)
(k 7 11 0xa59ee89a5e4de3683b0c7bacc7b8c72ae2645e5e44cef8d8752768ba1596146cb2ce0ea50cb7fa1a32cb3809de31cab898eb1d7179793735cef8d8559fc7f95625dd6b383ac4103398fa0e0ef46d02799e9171d70718e61bbe5e2cccb0938b957070ab83c048dbbd471d))))
(br 128
(br 100
(k 6 9 0x3c946af30c23f3b4798eeb09b5888f2ce7aff057acc4dc7d8e0f2c310f9e9467bbad1e49d1f4cc26e3e4dd1f4b7fc448998623dd64cdff07)
(k 7 11 0xcb93d2d3d0d23ea0e9cc4c2ccf728c59986799ccd43ac93bfcf21373cb0c26cf2ff928a330c1e66aeb2a64ced2ff839355041feab3e87d30c91bacffb28551567d9a9e672b126651879a5a4e11e7918ea927aa59ee99618b11323cd2dfe2647d0f263a3d1f0753c96224e8f9e5561e532b375c444c913126a3548b30ab59d2c51c1cf31d))
(k 7 11 0x1071ef191fe1f4c37bce48994652c89bfc53a262850af79a92f28cf78ca94167a9946a54287d3c88b2267f20c7d2144d8eb3fcfa799a93546c1164dcedff2f15375c1e32b113b4be720d726cff3b9886bac52f44e8208b1e5624ecff3112f12f4d9e6de4bc7554d043c8ea18c753fce5fe14b3113b52ce5eec9097899467b92f3dc9796264bfe6329))))))
(br 98
(br 116
(br 142
(k 5 7 0x1263bd3eaf08b839deab09b9e96655a64a5087a65ea1321c4969f557118391b31e0aa9)
(br 150
(k 6 8 0x13b1367aacc7aabc7aca43dd3693c4483cd427d6213689c3d5612644abc4b92b49936b136863ac4931f55305)
(k 7 11 0xb13e4c909399d6261c141cd1b23e767ca0aa50f927d0f288f221f3182826cc758bdc52a1e1853ef91563c95263846e272b4ee9305ae9f48190f8295e2c4a72a4ab618389df05528f916653b25ea41482ac457b244383d8ce47a1df223d1b8291b23d92a53691108f578ef55be427d0f47852a3d0677c14fb3d)))
(br 131
(k 6 9 0x4e53526a43e63051524c9624455626454b24a57a8879ae8926498a02222ab87aa60b2d0a13c87f1d6a74c83da5c8b23d1154c741d6b12961e12e38ac4a56b939504529527b087a5a3d930d)
(br 136
(k 7 11 0x47cac579864bdfeef20aaaa92d71526b8f93248521ea97f8af29ca528453a15ea2a4588c2f90ef448ff54c14fa16255a243fe0aa9162528d755be418c52952877ab24db3d26e41656257057788f08f31d52ef9884c52b44c15af2d14a175531d)
(k 7 11 0x879d663acca70c759859bfe7af9043d667d7c887a3c87bfe0a2cd9226c75ace3a790ff8ea52136c711d43d36ff1164d9760aa90eb29d864f9564359227686843b5cdaf9529332503ca649d83ca9d32c94a5ea0ab47cacef2564754f2f2c44f933137c8939ff1f44c4f94e13f1d47cac8cb5e0b1b))))
(br 82
(br 84
(br 118
(k 7 12 0x839dac44ad06f71ea868718fa8c6b89ccec279d56e46422d66419aeb77f88fa644c946b33bd8e2dd1f2f1ae77a264ac23d1382a7cd78c8a39cc6c6b9559b847b1dde21cb1416564163f1112b21737419ae35c894788c88326ca2754143a912ab618439d51941566e9)
(br 88
(k 7 10 0xcb26ce90cb6488532e0a83a3621c838888fa57054dd1b749b43a8ff418cb4f865748cb41d1b16e27d96ff23665b1e0a7d0f7518b335c9da72835b88cced3574841d4ca3838429163fd2f2dc9f41ceca0c5d970d)
(k 7 12 0x10716ed7086ba56e8313ecb27a829d2445073a5162830743acc64a725ba2241596444e910659adc8689b63b2ceaf72822dc47b2c47abe0a16e8b9571150441d6647d0717d135b8b72ad97053e911095c45568dc165a3a47ba26518d720ca397a3628e0f4186a243a4953bc9b21a74a0c435d2d76183bd1f88895416369b0c997a228e8878688dc760a8f6389590596898a3e9523e3a86b1d9693)))
(br 66
(br 134
(br 139
(k 5 7 0x41ca58cb7b9db3920e65c24e91860d661b5d468d90f27d96f9)
(k 7 11 0x1d29cbb5351ae3dc8dac475a8e73411964d541898cb7b865a376f20eeb589234d5d248c7c9272f23741c192f21274cd444d375091375be446dd67c883a3f4b46ceb9cd06be750cb6383ae830725e83c650927292a5ef93a5668710e43d4e43d3e13ecb639091063a94ef925a7594e27e132519651ce41d4a78cba5665051913f090b3ac465bdea651ce56f3b))
(br 118
(br 156
(k 6 9 0x103132ff3d43e86bc5d3b92ac43fc8f5b94511eeb5988f132b3132cb63bdc4ee3228851466a6e908f31d66659066ba8c6392506b63cb41f4eb7fc656687)
(k 7 10 0xb19d8c78b8ff82cc444cea82d0451a561fe835b895adcb388a649592f1423ec6e265048dcb5ea284b31662665a50d1c479432b35e4af911e43d8e1ef0f7f8d72c4a313f131af058d8ff2a32b18e51d1c7fc3c43dfed792c644c492a57452d2a2a048f59835d2b11f37a89d495c1586e9))
(br 150
(k 6 10 0x58acc2c56620e65ac4e73714628cf79d90e1de95c44b741ccb82a3c4dca32c5f244c7ccacd782c6c8c9271673b928f98288fa27392365065ec93e5eac7)
(br 158
(br 100
(k 6 11 0x1fe2274cdccb0c306b3a4ea43d4dea0eb2e9d4877c875a1dee8f22e11eaf7ac6c97a228d9964bd111af1b32ede47ccb16223cea43acdd6ff)
(k 7 11 0x4248dc148793ef90f94fbfc6b8a74ca7221317142eb888b13dc36a1ea774875a8b110f7a2a1ee932ce614e870f9b79093e5d67514e44c151e21e4f90ecb10f659f424a7521df2eb7facc44932848f7445d207f47ba42867274a6451c5df2222ff23d1b82b0cb490f4c9092662220c35966677c85f29c7323c8fa266b996ff2566bc6e0ab7))
(k 7 11 0x3fe3305193090c78c87fc66aa31deaf908cd1cd77cc94226f99b9ea959ae23ccb64c6c3263e95843be49992c447c8959cc49a3e0a196731268f64ba4599055b882add1e2270f63889be5096591f4acef8890516282a7cd78d882b0dd21aec3256748b11ae63a4e3241ccb4ac44a3c43d66ff196c798c16da7d)))))
(br 54
(br 116
(br 100
(k 6 10 0x4ac87b2c4994e30cfe24c81a16838f67357cdc216af49883b0cb3b7a3c29cfe3e4af47c6c0ea43926f9a28f99ea430d)
(k 7 13 0x22c23dda21e2c5066b9454c4fa0de8335ca2ed9d88f19d322ab0935c849431d26e2861a47bb4ea23c9d87f959ce0ab70f7a3890a12a18e88b23caacbc7ad1ca3aa6f924e9ec74ea4447ca0f1d4c86bbe457e371d8b92b2568f46e0ac31233dc57cdc42e0a769ef534091e22c87246a347429d534091f05b788321e2eb3))
(br 136
(k 7 12 0xb128c599464ad1e65c14b482ae429ebd463a4f05958284b39bc863a1d44d9fca787a643d5964766e30cb1779ae2dcb195be49e92f26f2d105a3cf5064f455a8e3b092568fa0e11ef93dcff9e89928cf721c1d6367f92b30cb347cf5eac9)
(br 146
(k 6 8 0x1091324b61e86d041aeb732dfe4ac51a430f4c8b131cf70b3879aeff8cbb408f9b9d68e32cb7958a32ddaef9)
(br 131
(k 5 7 0x1670510fa0a0b1912f156a38ec244de2e969ea5061ac90658ff1d3254699)
(br 141
(k 6 8 0x2dcc9192730ea64b2c26cfe499050ea82be44f4eac947974829f28e9ae23d92710f99b9497a8a732c51c4cef8e9059599299)
(k 7 10 0x192c71093aa0ab70831d4c97f90f1d58ecb1065b8649f28b658b1116b77f8952dc4592643b2d8e2a663c15091eec93e51e5d08ec25663e4f510e1fe770d64882a3cb121ec76593b233055b9c48994e2cea64ac829f35347864bd4f99b8b347465c3cc97f895a4cf910f8cbb58e99))))))
(br 48
(br 91
(k 7 10 0x3e41aeff978d78d8d788c147c897c651125e4acd78da233d829f42ae227c84fc6c8f0ab44b5e0b2d0c79ca121074ac24ea3e556226f982c74445ae0ab44c9455a0b11a492f12e479c44591f258c9137c87bb2c6b9668b1ae9d9568923e72ed)
(br 101
(k 6 9 0x10d1f50ea304f9f5fe3b58e25e752733b86a2c8b91e31c97aa6a3bac3a94f3b458eb13e64a8c4e5dac743acc4348f9de4edfeed1093e5393e8ef49c758eab)
(k 7 12 0x1dec720ac31fe5598eb3166415562ccc98e83db261b0710e1d6873dd660eb2f1f27a9ae83a5505618950ef8e89dabe1a21ddb2f10ef72230563a3c8da1a54d1e4751323c9b23aef639091df17414479af1b21a8e88f82c1c35e929b8ab77c443e89b23e6e89ce58644c714e52510242c6b27d1317137495137c937435d6435624461643d39325ee445250f563a1b3976a1d66a3)))
(k 6 10 0x9f82adc20d864156e5d18e27c5b956a331d1231d6228d07106b71068f3fcb428cc32dd062dd3e28d930d075a2d4e28cb73bd0720e61ba4ff1d)))))
(br 74
(br 118
(br 101
(k 5 7 0x3fc2ae2609f8dbe5d64ec2650a9f325feb111e6392131dfe3d47cbfcfab7)
(br 116
(k 6 10 0x8db5c5790b4a5ae4ac8fcecaf24ed7478f52bc85a1e8fb5d56b7252559292adf223aa72ac8d956a93a89bc4d0626e8dac436a9c8da52a364894956f91568dc15aec315e20cc961a3a1570f325eac7)
(k 7 11 0x4189b5495ec70649af2961864bd58ea30a74ac42c4e5247c879872b4791f4acaf3d58e47d137f92923c22cc2ff6badc2ac7793247abd8e0ab6b992a36190f226af11e638c97fa52c31fe638c94785f308c743c50cacdaf51f247a525593b2527c985fed75bc9444cf55b8c31863e5297aade562a4c30a389ade3a226b74f8f5414449524ae52b76b8a3113989aeb11fe4dd2b47dea28e2628daeb72a5931b)))
(br 130
(br 91
(k 7 11 0x8f23ae914f8eace31cab74c4c264a923ce98ec1c4762631e5611f2b83847c763611e63c75d2c308f232c795a260d647cae3611d8f87f28e6b89b1c4acc28f7491f1561d24c9fd0b63c4c4fa26ff65855c4c28d322add31d3fe0e7d2527f895ca60e1b444a52849fc44a8e360da51ca451aadd2d7)
(k 7 10 0x26d269909395abcb115e898ab2c49f8fc6c4f84da3aa9256af498499b47794727e267d58ba4879ae23a95a4c5495eff4c824d3247cac51b5e3621e23e026bcb45794e519524cc760e16254a5b2b15624d46d705d53863aa4a5a36a349c75d2c30ff09b74c75265589b11b4d9fe6d113638992a5097f9f562cb))
(k 7 12 0x21e80a5e83b0cb71d26bca42464f6568f35d1b3a5861025095f2893255cf487a372d5bbe40cb49aa4e96382ad022ea8c990814a4a49d4c20fe8124d2351ba5860ba1a475174c3290a394956f914e3aaa436a641fcca49d1e29ea39495663ba56f1d11b4a5462366d4c91d7492946c8ec1d520d6c317ca911b5185d3f92963cb51d2523a9321471d8383fc763623cc7749b56ec9)))
(br 118
(br 66
(br 88
(k 7 10 0x142285dec33ac7799659ce442d5e44c82cad864dcc7435d632c9d933397fa0c778a13a4509470d4194e43422e5e92bfc86a2297bad670f19628af98d90e44d5e4951b13243b2dfe23f1146c4ae8e7fb2dd69f0a11ae264bc50c9461ba5064bceb0d2ff598285eeeb3fd96c90962d9d62de1628e1a4edfe42cff41636d7)
(br 84
(k 7 12 0xff0574d90620ca2a6c46d3641bd47abbc7acad2623f111eae94fb1c3fcf5979138db246ba7214595a9cd78d92b47cd7889051d51110d3d67229c9ca569b20e8a5174b0c29d862cc9cc7dfe47c4ad1f9cbddea4bca36b894c34ff0f651c6e26b7)
(br 80
(k 7 10 0x26e89bd4439461f4eb3fd964dd298892b10f0f087989eac997913514a88c994bd5d2b3106899113a5de21c95bad4ec32323fd13948af30e8a32495992c335e6222695ca446d2f64d45ea46420c9f98a64fab7)
(k 7 11 0xef29c3a536c90ff4194e2bc64bfcd62268332cfab712524b4557864d1494a8e26515394b4858519ef539ca52c97a92b227474dcb49934525e27def5375885abc7bbad8e09c9935b51c6b97da40fc6f97d4dfeb3))))
(br 62
(br 84
(k 6 10 0x3d4ef18e4644ed0f8cb1d332f1de61c6c4c91e47d561deab61c44438ea828d73bd563d5192930563ba4292f559842d6274cdc61cad06156e946e260eb0b272ff11647aadaeb7)
(k 7 10 0xef2ac55acc61a8c35d56e932c1971fa0a92889493e6c21968fd15d2b715e1066327c47a26659b56e51569554b49473146495a6f1159a6431d0f46d324acd7889114c463d24879af69749194e46b9de89be48ca724ad137cadc525f21264fbacff9cb2c4990f20d461fd0f4d9134f8b0a927f156a36bba4c212b44d0613f396badc1d74995820e1aeb3fe722ad0d132ff4fb2cf2b1))
(br 84
(k 6 9 0x47cb3077a3e9b6387595e4dcbd669912b539668f8ff46e2644c2cd1f9cbddea0ff45cbdaeb710f5588312e5f1ead75b89b20682d151d28e29c9b9190d97bd5861454db0d1d028cad1f4dbd58ee9)
(k 7 9 0xeb47abc4a63a7a8f574adc0d27aade4a2ccb788823d517aaddd26d055ba5864946bba5115b9e447d131cc32d212aa4ded2e939bd56e4943a4e6f51164788f1565e88bac494e963a6d663d490c94ef1d693c4c53936479e55e99))))
(br 66
(br 76
(k 7 10 0x167899de6b0d63689b9fcba9b29c7d06b0f64acd6ef57888a373d53b0c4f54e4183e4bb3d0af959926d35895c048991195a0ccb3eadc3594e3e857c044067a7529d022265232488a5e7d2227c89b09b87a246b64cf5feb3)
(k 6 9 0x3ae22b305d889f21d2f93ab0c12b979d6520a253a525d7cadc5089e9d622a916e4bcea18d3b21c8d9661ad6e7516e3fd1b578af21ede15347a36af759767a1ee97d7c874a43fd1b9e9d552c9))
(k 6 10 0x1d2c32cc1d4ab0a36bcdc83888519264acfe632adf2b71d2050ba4f75b9d622a91072571314b88bbc406a60ff11959deab2a586474a95b911474a90ff809e56699)))))))))
(br 132
(br 94
(br 88
(br 66
(k 7 11 0x1aeaf1ae3fd1f758d73ae5e4348b059c4e6a86bae0e3bde68da5c3e885a1d662cc9aa1acb26b0720e59c96023bde625a86a6b070d6972cc20f353fbad5a4dc57c343e4eb2e8b322e97bacdeb941a8c7587c9d70d51841c34d72ce4a3bc42e6ed77987c9d70d1259da4616698cd6168fbfd9643475c7c998b675b5e369f)
(br 86
(k 6 10 0x22665a2c48e4a32e0a9b0c34594b4953551c1c4349fa28899966ba0e7f1966ba7e6aeb13e27d463fc6f45acc5ca5241cb347d0da292f41c779af631fe75ace6a47cb335e0a97)
(k 7 10 0x35d051234d9af2503fa6c9f929748f9de839072e8919d621e0e2028395567359c84da34879e6809b45c8b9419667992a8c4593679a024351f4f8950f2808eb4fcd4ba1666113e5c93639c3c4dbcd0192875bfc7f135184fe9b065759124587d3acf29f02ce6a554087596683cd4fa10f253ca8e72cb)))
(br 123
(br 101
(k 7 11 0x9aa8428ca114685868a13ce4af91023795a5092512f494c33911f37953324fe8551bac215921eb0112a869eac9b0919435e628ca2c3451cd4f59c88fae447d2fa292f9ac355a97035a3c97278870c94e63e978b9454dcff1fe97c344ce323ce4a8f45a949791628cee324ff438a2ca5051d72f4b88fa5e7542d1eb3)
(br 89
(k 6 9 0x43c913dc4c47e8a87adc89a3ea31ea23e6b4907abacb72b49a1d6a35ccbc8fa1e4f92321b0f1d6ff27d5a22c2e69f0b13f4b5b8a3d2c26cdb231478792236c2c48a9236a251f25)
(k 7 11 0x13975a8cad9d69796e3ad466b12e4f851dd70f0eb3bab49f1d647cd7395196f1314a44946052ce49cb26b66b8fa3c8f89f9d93b818850d6a39b64603bc3d0142c947ca4647dd739519354bc4de4aa512f8fa6a0ea8f92c8c9aa5e3fc7f9fc9f92bad5a21a6f24a8f12f8691e4fcdde69b)))
(br 128
(br 146
(k 6 9 0x2442349155936569ac32c8f448cb23d2227c9b216648d6b342a1c26caf91830aae0e13f1f35dd69523e368869668d3088f21691abc839fd0aa3)
(k 7 11 0x2ce6a6b2dc7596615f232cceb11f759fd0a235eaa327a204ad2723fa32919a92313651ca493a47614e5ea14765147292730d10b49eca94cf45993e12e6b569473542b2c12eab358ef156d70ff374a8ef51bcca383fa8e5248d294a896a6e958e92911b397a8579565198465a5c558af2ad0e3bcaf23c7f51ce4308c935ab4518a99fe6b56a166b07))
(br 133
(k 7 13 0x5093ed723ccb156508f332d466d09ea0a8f8fa26a506bc95135691f519e6eb24a7a9253d5134f88f5799647d132269eb2d4a3d47ab2c27d0a19643bfc8f36a1e9086748c956606b966612164aad13ef3759d4a390f9e89395e52c3c52a7e0a27a82a3e360b37fc944aa26f508f92c156e1054fb5de62cc3f922ab1e643e0a8f1214d53d7f8797a88582a7d9689)
(k 6 9 0x7a8911567992848a1f2582a3c0d67f1b4917a82446d59c960ab712a0eb3cce50f9288d9fe7f4cc92c3e0acb21a2cc7f9d69f9289b2dc56e1ecb46e0a85)))))
(br 86
(br 130
(br 89
(k 5 8 0x24b0f31c7f881a97253abdc8f89b92897978639fea52069b25cda4a49dbfd0ab1)
(br 82
(k 7 12 0x8f10ab91335152e42b2c2e50a226ab25e92ae489c6cc22e4ab23d1b1026d0711ac5b5ca167a24497172850fe4296e3ea7092ae51b53a2626c8b7786b0da4ba6e3e18e7fa2c639b45ca367f89f998a324e3e8565ac4ad8a723e4a495960b68f2966b26c54d0a4b98ecb8fbdcad8c78f8c78984fa15970b)
(k 6 8 0x2b665c7c5c98e65c2c276c78f996f7126538b72c69e22292c7ca77b87d1629b659b42e63e658cb53865c7dee0f78fae49b35d6297)))
(br 142
(k 7 12 0x55a950722e6487565bac40e0f2911f32d4a296793a56614b3caccd722e5998f1f75c2c3252e3bd1f216819de8fa5477a073d3a54a23681ca60e22f1f23e8bcf49e8758fb2dd6a71662cc11e55ace4a2ce0f4b3c875bcca5c1c8f9e62a54b83d145759246a4f2551847a3eeb0c9a594b8fc1d2b01)
(br 134
(br 148
(k 6 9 0x91bcd251267b9ec2dc28d72b1428cb4bcea32cf39aa5c47cd63249aa4a8d1d5ee35c36a6d62b32a65188b25c6d051b0eb665a156307)
(br 154
(k 6 8 0x236eb10a3252e26f1b75a9c49451bce4610ab11ac7fd6d6626f2344dd70112e528cb75874c4c3ad622154acb8b885196972ccada2665a4aeb3a93708552b2de6f7)
(k 7 10 0x25ef308565c5c45d4f1f045985964bde629cc72cc4b93d37b2e2ef70daa29072ce4a48cb341c2731f4f62e9dbad0a196f713e4b8fe41e3e32def1725e45d2f9ebcd4ab1029cdaa57989b8f91f13b59c96020cb79852d2ecb8b845a9c83116cb9da95eec9)))
(br 88
(k 6 9 0x2acf34a4799570b12a4d917230c32ad1a498c335d0a0936b9c450cdcdb07106458fe1427f21431d928b3a89f1fcc779a94429ae22c45ced4a117292ad36b3)
(br 100
(k 6 8 0x2946b9e6eb14a598b32bca5a3dd6750f352929838f375a4c6195e1fc8b52a9c52e0e10742a3d1f7587f9ad6701)
(k 7 10 0x3dd0141c5392f3fcd62027bcdd1e6bbac809eeb310a21649a84da24e0e5986198ef71ef230a342a07072020ae9b245eeb346ca45585c8a755bae7a2145d10a36a0e930f73d9668d949072cc31cc242baceb11075c7c88ab275cf54e1d43f91328e22acaac4794e65bce1617263bcc5998e18ea1889d5eea5))))))
(br 122
(br 70
(br 91
(k 7 11 0x1f31314b1b1ae48d1bb793b46d5241d1b49ca41b4a31fcd64a5058d92944488d4d56152a79dc7c9d9131219dc8d0794c048f91f9192989845a9e76f7222828a71d2b3c7c88a5282b5e6223ea7ca64628ce927682a5263d9c4960a88d25670b)
(br 89
(k 7 11 0x23f1108fa1e4fbadee47d0f4bd4e4060e8524a4461641e0242d3b216873ad4e24652c95ee8f21e4963e8092513e87c4453d0e94ce5ee53c9dc3c35e5282a771f1ae6493b54cbd4ea308f125a9c3e1623d0d31deee9)
(k 7 12 0x858a38f8e920c44bbc4991275a3d52c720220af7528f70ad9de3e77a4c799468891f74a25523a48f11eeb1d248d1e649e479992809d63ae72a30ebb3a5c51aa486905a891141475bce7a3a877bce528553b0c3bd261ad0d538ef14e779ac1dc6b26cf71f888ab12986a9e0e21b0726c80bbc77897ca61aa77988dda44d94e26def2308553be44aa5e7b9118fbac5592f75c1d1eb9)))
(br 82
(br 123
(k 6 9 0x44ccb2cc9cb1c4ee1e649b42dcb9afa76172cb6485a61eb982cf431ca7a0ab35196e32463c3d972d1d22dce915b87b2e763265f0d)
(k 7 11 0x3cccb2b2b79b4853ae1e2dc86b2e2643cadd1c61cbcc92b687993533bc9f8dcf42ce7627a754ed921b43a9573d88892cb53d82c7c44d6e47d136396628d0f31d9631d374c4da46d69157111568dc1447a3eb91e6c90ab8793ecb1d23a4ea43892c3e0a55ace7a1594151f2520ab73cc31d3e5650587b2e5b0b))
(br 62
(k 5 7 0x20a7cb1c88acc0eb13509f242cf782adc226f75095e4043abdd6622265bdd52c9)
(br 74
(k 6 10 0x759486bd6d3182927226a77c8f346c25e8f9ac9351ae4989f2b764cf459e0e7996e9a8b725c5b97289829f228cb723e35d1f41d6e7f16e54a4d932d)
(k 7 13 0xeb27a94a047ca52759d54ec30ea59d0d949f2b70b78693d8885bcc4b382aa441d264345bcb4758798f61a75948554b3ad88fa4dd73d8890d21a9ea9df22cc49be42ecb60ab91ee3dc2cdee3ad0749ca41465d4d57301968af3dc19647a4dd6a90899963593747a3ea326dd64051f1294eecef74b8f759ae67ac9)))))
(br 130
(br 82
(br 143
(k 6 11 0x4446d4f46396e4956691149ad9561cc7b23d8ea98b774a228dc3c3e9524298e29c4cd0acb5b9669f2969d8cb978c7122b3929d31d)
(k 7 12 0x92c748b913a39038e9e6172479847310232d1e5ca161e2b6718dcf421f1396888c4c8dba5254b68e3cd1125ea9ba43690f42aa6cb166659cc87835bbde621e8565ae45b90f65bfc539971b9eac41733d798a71728f1e663b2cb392bdc495194756e31c1b4ea44a3c1b67a87a3ae9598c73a6262e431de68ea3c639d30f08f46d0a548a963a7d970b))
(br 70
(k 7 12 0xef13e6bc4c29ca9618d71e689588889e67910f88aa4975cd6c24c74a24a75498e1cc4d9066ba8c63ba4f358887c4477bcd7213f1f2171312947e962246d85b5d6f311296b8f7079cf50aa75c89b16e87c4cef35d62f90b729e262de3e18e6b93f132971f888893dc42a9c51ac64a21eb142dd2b3)
(k 7 10 0x4f43a51b6b9e6c30d777a3e47e4ab90e958887b2c2e844ae50a36bce7a196b91e651dd2b12268f9aeb796cc41af1347e363bde62dd9616f1f25ab174a5c32c58bcdde1973d8991b206476668da9c5cbdc8d8d736ac64af9)))
(br 82
(br 134
(k 7 11 0x45c64cbc9dadd1b3a420cc97f93b2de1e18441a153ecb2064286d4d89f65bcc44c9dc3d967491d3263623a5509dab72f41a1440e768da2e0ecb930e5e6d79a9c46c4e562cb41eb26486b28ce98ec7c52d669d892cd52f1d71717223d933b5192f4ed6e30c97a2eb3748ad9f248858ced073913d56e770f2962c676c96589d916ada9c4793641cdc2c4c797b2de6f7)
(k 7 10 0xeb14b5c9d4748b965c5c7798eab1d22ac9ebcc753a51e3a56665863aad178fc2c22d1e3ccd68fa423cccb156b70c325d1a8f47d2a4ecab2dccb12a23c8b2e8ef35bce7a1e646e2e4d2724b8b3889d436cf5d2a7))
(k 0 0 0x0))))))
(br 84
(br 118
(br 116
(br 89
(k 6 11 0x1051478991d06f17d4b4f2be17212262232b4752d2563d65b05ad84690a82ced4e35cf527255c76170f14790921579214b495c36270321e42d1144c95c35eaf7)
(br 145
(k 5 6 0x9b3bc539df1b122528f54fa3c43b0c6183ab0d36c7)
(br 82
(k 6 10 0x5152140e6e1ef2b86a0c20e1ad71ee869128f21a23a57e830d3a9134350355826c83a2cae0ac326e8f9de3bc9b8d89b3bd5646447e1e8da4f054451ec5)
(k 7 10 0x7ac442dcc37ace444dea10f89aae0b2d1ae415de266ab1124fc6d0d8981571d96bd47ac4431e367bc34898c322e4e0a29c656c30ea6298ef58dc16b69723a618c3276b77a90b23a31c85addea61cad062bc1cd6ef507541636c353847d560964acb72763c15de21a61bd5af3f))))
(br 136
(br 89
(k 6 7 0x909471d23e57c4c43e16d71390b18fd150a25e95a1c8f52bac11b1f518a728f1347e4228c91a56874161e4852943c4351f46ce5eef5)
(br 98
(k 6 9 0x9330c7b24e215aeb10adbbe4e871eaf720a47c7aa3aef44cf72123a26c8f95895c1487778ab405ae46c3daae272d1013bd0e58886d6ca548e2745)
(k 7 12 0x56ceb21a1069d7a875cac95c3d0d35d0a8710a1468d272857aca4778eb7a94aab03dc7ce63bd1f5591347d2b86c142bc82b0cd71051aea38d91b879eef5ad84ae0ac32568f8958758d9b54ef511b7ab5e7e27c4ae1a83156d723d4ab707ba95361eea54788324675a3e56514f511b9f8759188752d5449a3dde246c30a33bbd4a51ee1eaa29e53647bae3ec7)))
(br 141
(k 7 12 0xf520b0d1d67a85690aa725e8f86cdc9f8a5090cfd4ec38290d415ea75cac61889147397a9194a5454e5fe15a53b0c58642f59f850545adc144660a8f5284deba29e430b242ff2770d75c7c2664228d21868732bc8f2429f2b6ab8595b2551f465fed709ec76060c590cf5197fbbc2de5218a9920aad224909ea82a7c56c352e26c90a250d20a9f529d713)
(br 151
(br 117
(k 4 5 0x4ac1332989bd42a6995989b2ce3eff)
(br 134
(k 6 10 0xb335c830f535d66a70858786396664bd4a59cd6d131397a90f35c9f8d759ce50a4e490a733b528a744c599746b9e420d4a7abdcea2270f28a90cae0ab71eea286bcfc7bace72ad)
(k 7 11 0xc923ab396ca44ac90a74c77ac3c48e3a2524798f1d77803795d3256d15672989c0c6290f599193bd1f2432b63c1420d6e23d663bcd744c465eeb34591947d13242ef0f78c90f89a3eb33d90f1196388791f90ced535992191a6536ff)))
(k 7 10 0x869fe6298e972972304dc7dfe80a1aeb085bfc7fbae321673531429e6a62bae1af70ea23e86a248f9aeb34290f27687a16f77a8ff42c85acc47d191070d9dac43fd66f752adc2acc77a8b33d43d58f1f8588f1d6850b346bd6022cc61bac598c375a1429c8346bd43890b41a961aa3)))))
(br 130
(br 98
(br 131
(k 6 8 0x8ec6c7f8931748da663a21e959c61b2109345a1618671868af256938d94753c809c4e90ee9926289c45572d)
(br 116
(k 6 10 0x3bd1f56ebb2743c87a3f2d08fa3b5d8791d2268f9f50f96aac93a3e89859c9eba0de88a64b10da9396b1c51d5b14a8f959272a2f58f87b112970a53e9123da7e271b)
(k 7 10 0x10f4a48e90f4dbfc3d95d4752d17536c711f44e526389b30c9396ab4ad90f1ea38cad4a08f52cac1f52e52c7d134c84fa5d5b1b04192747cac31e62ef05f2369f99c4e5b11055c7c8da1a9b18e55bbe7e47ca721a63cb66221a9b086da5330b6c7959498fa3c2232d63bbd4af3)))
(br 88
(br 82
(k 6 8 0x32c43d974720e65c7c839360fa9f65c6c8396e43c9f65bfc3cdde4456624d96c710f7489b3890f898a344495ba495bdc83c2d06116b725647e1e6f0fa0eb2743c90a4f0b41a7d970d)
(k 7 11 0x1074c483a62e911b3cd078f90732cf39891b11f9fd1426e8e8fcb5d26d0f33a47496f3f368ab3fe0e7d1128386f44566438e92568fa5c779113a6573f1113a420d8e86ade5647d1179cc4a29458690d458b743e3624287c455707618b31de41966992dd070ce4860287b2dfe8d))
(br 83
(k 6 10 0x3a9ee87c3441cf33a44f45d8f9d31b6188f5ba548d886cc5074889120e889d30d23d6605bc86570d1214f61b1b618f320e852362dc45728d20e4d95e43428a3b83c6d8625c8dc1d72ad)
(br 73
(br 131
(k 6 8 0xad474868cb56865ab653450b94451a1971f42e1b2105f7a8855799646d8625448a24ad11256c2c4290b56ca44291a2ec05732d)
(k 7 12 0xe93cc0be57ade1a44498ab5721d26d6391b404f74d9312951f2b1d227eadae5e62e4f517261d6e363d498ae446d8ea54792f46c889217993f8dae474a36c74dc7c5c91f6392140e2274899bd4a5242b979bbc08fa264e46d0b47e5ab9ad92b11f0b28b1f08f85a3ec75288ea5495a4221673639fe485728d25a909ee85a945cab662cb))
(br 68
(k 7 11 0xb716f0d05bd461a484fa750f71e683c7c96ba58611bae8ab2e65b1f3a56e950a4c461e4464213e47ccd519e92186886bcd0716e4fc6e5a3a51b1d232e373d11e79a360beab2e60f2d1064b60f0d85841c351f4ac86bcc8fc447fb2deea52367984c51eb965a0e49d2d196f70c308f99ae6bb1f8885bc2dd28d)
(k 7 10 0xc7479ed2b0ad3cd863cd4a9b0ff46896bcc63a1b5121f3d52b2c65895a3ef39f90f5992b47c8ec860e0f52e56f1f0ab27d96a510d2e643071d2b38592b0f34dc7c2e4c75454acb1ea3fcf597acdee75))))))
(br 122
(br 136
(br 144
(k 7 11 0x29431cb33d96e3bd468d20e779965182e4ee77a363e930cb948f3619295b972a711648d3647dd643d96f71565291f10ec31ee77a3ec71137ba3eb33d82f9e455a9596106c314e7ba3eb34ca741564f21cf620eab74846dd27521c47dd2ab5291d1064fa7532c5)
(br 174
(k 6 9 0xa732501224324997b9f421eab18e87448612253d7ba94538c78590d3c82ccb99ea14859ed0e434b923ec77b9d447cb92ccf6166793dd9621c59ba465bdd4a106c31d63dd1f87acd329d)
(br 162
(k 6 10 0x47c871d68691a932362ccea86830d471b1865cbad1aa709ec3d0e74b1447e1e21e79be82fa1e790a123e6687468639664c8b92ccf628eb3659e43da1c59ba4ea9d)
(k 7 12 0x6494a1d47bb24fb3d18b1d043c2cc53dd4a31c89bac6391f75bdceb0d112172eb5395b31c3d91eeb7b8b930cb308f448b332dee30d4f0f21a558a75c91eeb2167bb1cf2266958b92ae7b0f186eb31d0e32c8f24c6198e2ae1e3ccab5ba24a751a349998e4cc2f87b3ab1c264ab9ec3cf225f0f438c32b665ccc8fc3c47cf665b1dee9d))))
(br 100
(k 7 10 0x10d27b0111b4b44e5d71d838f328c958592986a4c05f21e728d47a1a4f51d1329ca3636a704cc750d8d88ece60e7992f435074392d12d4cc6c1ee5b0789b148692d25b0f11a96c4c295470d9c859ca47fc4d0f0759cc3596f7)
(br 142
(k 7 12 0xf36396e65a4cc51d4aa8a344e5a90a9444cea5288391352a7486a4c3aa9cc5908c513a62a965a7116e3c91f314a35288393a53a264f0c7479e4a346ce4859072dccb49875a1e90a354e30c838ff43e5eb34e90744c909e58a9913a10d276428d53859a74a50eb398592110f90a5a99093c3eba90a958ae9)
(br 148
(k 7 10 0x7992125487839969d1ee3ce4221cf332cb79cc343ccd71ee654e90718659a74c596a647990e518b728eb3236a71d629de68714ea325ef7428a748cff25e4b43a94f2183acc4854eb74c89731ca70b786a0e41c992de264f09131d6e226b33ad96f720e870ce2ccf629cb337a8e728d)
(br 154
(k 7 12 0x5742760f21236658d7839e72d1ee850cb4e88dc2d1f3de1a2271f42c65bde5b3910b3de1ae9083c85e629d4629cf710759c050a21e7588743c3abad7261c1c90a1a404a76198ef314e434f23fcc7435eecb10b3de1a35ca76190b63a8e721134ae1af742c898a386b0c89b1dd28d)
(k 6 10 0x31e370b0ab44c3c32dee276262668fa760f2113a2573b4bccb7b851c7cc58388fa74f7132c5898f728d0721ecb3cc51c6e172d0d7839e62ac9ccec90bce3e2632d46e161d29ccec4865687cbdef0d))))))
(br 134
(br 98
(k 7 10 0x47461cbc40cf797b248ec6c5150e58885a27217f91326e89c8457ac60622c6195a47a6c98887899edef1123a1aeb1948ab23a649edfe1d495a321c642a51539c895a1e25daf414a4e2b175c1c6193624cc93c89c8e288a950f14aeb438759064da95ee112c32aed71264590e41a9453bad62f3)
(br 82
(br 123
(k 7 9 0xc90b141ce42833b57e72b722620e7621f1359986e909b0a33aeb6839c8b320c8f64c442e53613f3716e5ccad06f310621f41545393a897cac909d30f32497ce6761264d9bc978b9350de47cc42dc6f90a5a9acede6cb)
(k 7 10 0x6badc20cd75b8752769f13ec965bfc97864c86223ae721cca2a4c4992e7545c5187374aae0e112a309388c84e92c5e71f043963390b920e7f2175865c9d390872ae0e2ccd720d6e2ad97217f823d0f1146c419662bdaee98184fb5c379214fa0c90b2c74a3de70b))
(br 86
(k 7 10 0xb724c4f96e2028549c443ad66244a3514eb20228e5285498cb35c879eeb924683b0ca29391e7019a94588bad4e8d07b89880d154e4a501328c37bb2447ca59d70b17228b11758eba5c04f240c888b39cc046591aeb89883c7d0b7492921e2cd8e75cd5ee75)
(k 7 13 0x9f063a3c809e67b9ec7bb2e6a8d080ab6859ee8326cf665b243acd731cc3468659e72341d921f4758facb589943dd01186598f763843d15d7111d6639861e6c73ad0f5cca51a21f0708332e8aeb07d7f9d641daeb358a145c9662e48fd15d640ceb3dc5cc7cb3173133da36748eb0f74194ec3136918f775ae5e630cb3186a72e475c2c90a3a5cca60e26c3dcaaff126b91ee58bad9675))))
(k 7 11 0x47d0714b0b075a0f45a591f0eab389865518969d70747d2b0113a2760e08f64bade60eb64bdd5a3cc6ba2635c3dc4d921867758c1c18f13438c313f13156d758c465a3ac28aeb3bc1d1144c2e9923fd33218e89e859c0d0796ac426f039ea943dd4a41e6b21098a47033ce8a25e77b0c4fc4c95a0e89ac65b1107b222a57992d1570f2363d87755a172183c75d2c5)))))
(br 78
(br 122
(br 156
(br 89
(br 81
(k 6 10 0x24685a266b86f9da348fa947691a632228388fcee1e27caf1bc94a3e46d144a4df2f8983f13c6f29eed85a6422685bdd0fb79132b61731f9dc3eb21bc3795f5b21e8fbb602bd)
(br 101
(k 6 7 0x13e97c4c42dd227e272725e4f89f31dff2125611e9131e160eeff89bdc26b13808e98585ecadef0f)
(k 7 11 0x7b8fc6394b2f41c8f855c862642c4890147e434b839ec878752f4f221e8d29485af5ee8f2168991397897c4e5a444a2c4c48c2dee47d013fc55c4c8fa023da5651d0145957079083dc4cf706f3d9e44acdf2f87a644ec7b87a268591343d0b3e418c3f87bb49092263ca51a2de755289f42d0720e3dc3d56e9)))
(br 94
(br 128
(k 5 6 0x41c41e426b0ab8390765a1c65bdc35a3e56535839f2a3)
(br 172
(k 6 10 0x1ae4eca18f92b4dd1f4794665c6c4f996294f951c4c5186bca51f9092199c1c1ee663bd1f26de65551f35d3221c8da56793dd1e2671307b99bbc8dc1d1f5188f3dd970f)
(k 7 11 0x15e7f20e56e1f2f19713113998a58fa8c3f88f32c8da1a859ae7a0d75793665c3e5e32e2644d073b44dc7e4223ccb7b94455897975e61dcd720c579ad3223e9bc6d0b03b7c8f74dc3d074791343d0712f52a0f0d6593346c99a9689a5f352261d99635c8c919daf92aa1ac71a0a95476f)))
(br 92
(k 7 11 0x2b68720e932229188db0e0e751e623686a3e7b9f9294751122280b2c88bcd2e11e21e8f65ccc8f91f1d9183d9967f83a34b3a3e4456747e7e44c8ebfcb3c452e28c87d142ceef358a38fd6c1d62287cbe4624c8f47e0e9904b93651c7e7e25c97a3e562163ce1a6b23f2144ca31d8a33cc658ea4b53243d2f79cf48385b1ef2b1eccb97a1c46cfe51a1f712786b26ca322285a1e8f10e3dceacb3cd8ea5)
(br 97
(k 7 10 0x88a1e993cc95c1c41cf92e87535cf220e7c9d49989c6c8891343d324ae0e256ada9d070f7138dabc80897226f94c88fa5c87be5e609229e1f1323e474ea469332183aac8391b243073a88786b90c1d5629c83a5689a0c83a1ed74c863a0e87cbc9988d8fc85e6a5088a275b44899918ab2531b8390f46df23cd4aa3)
(k 7 12 0x1469a89b1e729468a321ee9768f3226e921a89b2d2e44c9b1fe87b2d4a3bc3bd47137c8ed1df3f2362ae26f911b4ad1ea557b1c46df2237594049741c26c8787be51a41cf94c8839f29323674a0e8157886a1ef31e7111d24ca5c7984cc4e36f92663fa1e46888c850f2e91335d3307558479d2870ca990fe87bcc23b1374933117211fe0e47de644ce987aad4ac5)))))
(br 144
(br 76
(br 75
(k 6 10 0xf30d78dbfc4f94715f1d748751da9f8dc4c3bcb332e563bd130fe77cad062cd3e798eb1120232de66b88340461bccd718a6bc74922acd74587595691acceb07)
(k 7 11 0x1113cd1b23629e1f6903dd1d2b89acc79a3665c8c59a0e2bc8dc4d07958b920eb33a8c341de6167076bd2c47d3f48de61971b7f85794e59cfd2323eeb888b348c8d9e665bae1e4051f2028fd2e0e7304fbad7a24ceb5c8eb658a313ecb4bd6727))
(br 116
(k 5 6 0x156c70ab4688ea1eab52b148390f44dda94889bb65ab3)
(br 101
(k 6 10 0x80a229707f7594b49c4acf388a5d1a3cc8752ae49a9da43e223b6763fd2f948a75293e27cff43d56b310d43d07ac92341c7f93eb38092f24e9f43dd6bd)
(k 7 11 0xed4a5deaf2ac51e26a5acc499d6b903a94a976192947d7252c4694a88a5d562ad7a1d4a52f45994723ed71ae8926b015e88facd734b3dc1c41d110baa72958615980a257a1264d9743be226b2530d0eb29536234a553871444bd2952f1f5cbcc5988da4a89125879e6b95288fc3ceb4057a17444972a5888f344d0117b070ef79c4696294b914ab311f75af45c88d59c464ea3))))
(br 150
(br 92
(k 6 10 0x4951b10f070f943d138d91321e0e47441e9e77a5f2965a346591e12ecb9d90f43a948e92b46ccb858832451d8391d11e1ed074bd6665d04f98784988723c9791b2c89c1e0299)
(br 89
(k 7 9 0x89ca442d4a14689769f3251f25291394957070a53b51223cab2272f94b2c878ed859413b62644d0b43d960df0f978eb48ca5a16a32031383a6476844ddb3b1226ba0e89ca51a1db0f559130a49cdda7bc3d32e9)
(k 7 11 0x3cc43d134190f6ba644c9f21af293e444d8a998d89923e77ca48798ef979897132c583887a2689659293b489a5d073e5d2ab089bb4f992889ca4f98d8a5156f9051a0587298393244d07264f93b5d2af)))
(br 168
(br 141
(k 6 8 0xd727e83851a04bd75c74e912b41d1e6288f25683a26c58e85ebb61af90bd8f9ae32cd77f8a33a60e31d1d25e57cae2729)
(k 7 11 0x4342e5e6294b365894acdd30b094acdd2294b365c4c5c8a35985eae4f979889acd970102e4b351c2d139290d0b34f8b92ce5f13658f947c388ba8fc3447d730b7988fa4b354744bca60eeb1138e880c9d2f65a0e4744cd1e62a4ef97985654a32d7a8911a768eb5e9e4468eb5291f23c51acd7ab9929270b376c95d30f))
(br 136
(k 7 12 0x991f23ad0120d32c324e83844e671b49df275aac1d65210189d0444ed251285f274932af1f24a4b24f87b3a55643c44cfb271ee9795e39bad32b30873dcea20cf3594899ee754c8f30878088779e051ab9075accb93a847dd6b34f8b91d6b324eab878eb1d68f2cc599731f172234992ad67278088fb0c46ae5e679)
(k 7 11 0x3cc42c1c27cf342c6c43dee3dc878eb43def415e874c4ca484cacdd30f768998b376c4d077cc944891b3a4cb2364bdd72b8989108e658cb4b8e6eb83ca42f63e769ee41cf305c97b2379cf44ae36ed7c859bb5d30d05cbac4cace3e43d967988fcd489ca49ac3e0f01))))))
(br 118
(br 101
(k 7 10 0x9297a56c048095b231671d15a4864613f2d4847ba45671309094f1f23c4e62e5ea7e1651c8ccac8893b86ce5eea52464654a7ba364bc52ac44654a49566f79c89f13e5ec8c9cace42ff23e23ead88945868216be15742d153f1321a5897a47c9c928792cc88ac68a4d52590c7e0221a92d1459c85feeb)
(br 116
(k 7 10 0x81a6cd70f925e2625e51be5aeb113f858a73be0644c8ca1449e2681a2f257cabc3e63a24a9b90f77be55ec722e232a54e489a57451256ba3b0b8784fd15ee4ad2548449532af24a4949290f97e168a90c4e0624b1743cf710f89c0e5ab3)
(br 141
(k 6 12 0x61c347c853abc539372f484b186cdc9f8bd29c8f7ccac75919485ff1f17a58919243257fb5c57921528a523292abdf225f19485feef119485034352e529d64343e9365393e13ea313e8586d15f313)
(br 136
(k 7 9 0x4d91e48ddeaf0b11e5218fbac0d699818a3257218e897c0c52d454fcb45793f218992b44c52c94295472122e9789f4be260e6998fd15d6b31137c9d64954511e5920d0e27355494779013acad8fa274594877a267b11377a8d56c3)
(br 146
(br 81
(k 6 9 0x43cc32cdd627cc313eb389bdc272d78b84f992eb49e26f923e91a1e224f99390f49c3268b1f75c0448d225788f5288fb25d6276a52bc4cbad670b)
(k 7 10 0x12f14e29e5e58d54579ac53c7c5eb5c859fe818ff7b88b1bc27dee73085579aeae43d0321681c84f73d8ff12257c0e5eb314e6b851324b14da5e215393dc26e47033d9132c458c0cf7598793dca5a4f5175ab43ae1e81a1640ceb15f2d4a90f1f303978859fe4daf475acdee8f))
(k 7 11 0x35eaeb10ff8c859bfcc386bdc0a5a7ace1614b0b8f9de24ef90af5994b0b86844a475511235e4643df227648e2ed759cd445d674580a8c2ccd78791d4d5458988329d13869130eb41ac4528ef44ca34191e4b4ff6baf443dd68f887d1487a071d4b6264b4f72aaa9bfe32b34c9273ac77ce45165689c0c4b9672913b7fc6481828a7564962971aeb39cc355b2f))))))
(br 134
(br 156
(br 82
(k 7 12 0x41cf32227f864ba4a37c8cb35ca722e831aec518a5c99687a331d79cf4838588d651a1f5b2b30731474c75e71f083997217f8316b2d718b3b475e61ec57ba4f323e070b1031473b12ef34d94e5988fd2d3b08b1ee775b658a332c4ed1e5192b4ede64ed534ad5b65ae442ccb3a90b32e2eb330d062768f0a761bcd8af7)
(br 124
(k 6 10 0x95a4f4523a10f49d1351cd523290f647913519e7011133fd663fd7a3cd86f707b4d9861175797446eb264af4aa08f30c9badc6cf344e3ac5)
(br 131
(k 5 8 0x56c619722ae064850f12143eb2d795ca44ad860e5ae7fc7c8e9216b9ff0b)
(br 89
(k 6 9 0x44d290b95897b590cb588d751a27350af89c44476d60d7468d758ba6b288c0c27e6a47d0f13e3a9f44697a9189865ac4bd44572f70b93a93e44d5b3d84697af747889aac3eac55a2430b44d96ff)
(k 7 13 0x40c87a063fe6e9b055bcd865cc7c3cd9227af35e9033cd8ad7053b0cb98884d5e6b94685c9ec7ba8d92172f35e8a3314579013dcf315ea3619731109abcd728d0b979b247ba3630c4dae5e6bdada247b9d23dcc59583fc0cff172f36b8f38f8ff2564462701226324c32e465af68a62bded23fc6b8c335e36f32222c66a32d7a30c5e996b93fbdeb697)))))
(br 144
(k 7 13 0x4b8ff35cb9a5c7d0b4a45789f5997247c81c4d922530323a6b8d75c9934b839ec4442ea2264a9d86589230e292d64c95e82e8e23ae22751268391175c95724ec5e9868911f88ae48f8acb5d3b2eb254af31076488d29566e917a648bd24683b24ca1415caf4b144483b264a2168fbcc93bdd4aa30bd3268a41c5ebae4a42c83c7c3ccc9aea4e4bbdd4acb)
(br 162
(br 123
(k 7 12 0x8d1e73511f30de6c90b12f4b9325962c4bd32442ae5e60debd0eb47a1ea592d0445dd64aca5256a08819abade7190755992547c1d55b27759173ce321d66591e8d2b46591f49dd6750eb56e3ef35c8a547d1323e28c8f93d6c8fa267b0899d4f345d4acb64c445899232cb352ba427c2e4bd95a3e4a4dc27d463dc4e222cdd225ea74dc14e8512e8f5ccade6f9)
(br 128
(k 6 9 0x2c4938812c5d6cb11f75bcc156b332e4e24a1d6d32775c44468b332c8fbcd6227f0308d1d63e1d64eeb88ae444cf332d2ec91275185191f2744e2217258bade6f9)
(k 7 11 0x123889d3031d695936232eb658529d31d44487b254ef3222749374ac75a9de6f917a4450717a52bce32445030a561bcd9241c44eb71b08714e7975bcdf2c51722e56229741444f23adfe3ac758bd5189758c64528bd294b14b8a32c61e0ea3cc44a30be35ac5d6b914a30cb94bb25e63cdd31f)))
(br 150
(br 82
(k 5 8 0x40c2e64a65bdc25ef741c9d98658bcd0b19065a26c97b8eb79c447991113761bcdeef9)
(br 92
(k 7 10 0x32c4057aa32b511095bddf242d01649621eef91ee80c451a246648df415657b250877c883ca480c44439eef946897a3697196b31968dbac97a36f912975c1d62404d730c6bcbc4d56b80b2d1b14f5061e6bc1d7a85)
(k 7 13 0x1ef3522687a5e83901888c379ca4e918ac925e88a0e7993544442ac4bd8c8ab1aeb32bc35d0a92ac5d23dd253159359156618af2ccc3408e91d2b346855946c30f7759aeb37c8c335c569d251abd9232d071e71909b51b24acbe57a5507cac50a2cca3464b115e2270112ef756b247bbe66a7d0acaf413eb330deef9216c99291b41c5ebcc5e966cb20e8cab66a252ad234c91e647af58a91)))
(k 7 13 0xe6a5c1c1758a618795e95a30d465883a8f4d75cbcc52d1e2f4b1295462e427d62ff659d327135808acc064a8385cc8c51973352473d0cb7597252cec2c5d6246b15c94b5d7988d2c4f9295d30f1620872f6b32347849ae42c57323295e60b958ca60e24459a34b10ab85a95d30318a44ca544881af44b9d649ac481a95720b95650ab129632749f31b)))))
(br 116
(k 7 11 0x10b40c40e77194454a40c81852a3e1ef957826df255967131922268ba8ac97cabc819e649cf740eb24993944c59c9e2ea59284c89b649075588d24567130358f70764abe5ac5021f3952b15e62269384915679879330abad9df0f2363d957139cb15f22cc55a52878af11655c3e722acaf9688ba94b32bc2354aab90b160f1d)
(br 124
(br 98
(br 162
(k 7 11 0x3ac1bd6653c4c5994e3d8a79785993eff2962624e7bc6457a527ba030347c944dcef438b37b8991ee271126e2648f958a5abca57791d3244cce453a7e271b15e898a59e4950f64cc4c2be9689c6e3a2bd1380842c4e1f070873dd4a41cef558439eea52b243e7a7bb0c45d0f42bad4ef3)
(k 6 9 0x21ea509952bcc79a0f351ae95a2644e3646497cade60a52be567f46d0f83c7495a028387b89888c4e7a23679c5d0720e8dc4e4a4f51725eef10f97c1c3f956444f630c7d4cc4e3b39))
(k 7 11 0x81a728f272f31ae1e73d358ef518359ae991aea389ccc9792b3bc8f232d779a362648507b47966b92b22548da8d1ec317252901157334a52ad78389c9c4509aef30f246cf34aa3c3fd6644d4a9911b77a2683a72a38e8f322683a37471d7290a35091f331464788f79bdc7994646e8e11f1b9489180a662cc27d47137bce4818f78b880b0e0e4044055e61c1d1e40d1741d66267076bcb64abd))
(br 98
(k 7 11 0x227352641feb32427b8a7abbad321ae1ae46758ff59a64f652cf71eeb30f74c8af64bad1f2528a0af10e9f3dcb62608d26567452272d7bc44568d7558d72b4a79189552c29e3ef775bcca2846d15d69094510b1308da2bac2457a64c866a21c9499295272a0a2211b5711655d3e520f6af649234453313968eb22652d1375d141fc64ab49989cb4949925448b4cc863b07)
(br 94
(br 146
(k 7 12 0x10711ec33fc4c992eb0b341d5e41d862cd076b8b335d1f19635d321acd747d932175d641467bce68228e521af2341c65bac258bab32543de729091481a4f19aca448c9924a9471d0909971f4d87b07b6bc1d5e26ccb41c758de3acff1f518f720628c2ea7359879ef2341d1e1966b196b111ef728d66b9)
(k 7 12 0x20f292e43ad963ade63acd7838a0acc3ad9291b2d075ca1464835d1340e52911615d6522067ba0ae60e951e6838eb32d07518ba95590c1d2b1d09b2e64624449eb6af2b6b95987facceb0b93dd1396a4212e4fc7dd76124689848acdfe1ff5b5cce59611f5c9216bcfc5c9af230b98fbade609232e26971734b15e325ae759728505cb2d2f210cb1ac57ace267f87b2148f6b8b107b6ba1ca35cce60f35))
(k 7 11 0x970f251c9d030c989cb4619721932d83a54838a365879264c9758a33cccb9390781d144c9923d8af30e46206c38383f90748d5e4fb25d62e4c317257986839d69925a93a0e49d4b28b6775b251e2e496b245c9b428d724d87b23d87230cb5c9fe61c1c0ee35d2d322bb5952d92eb8f8ab2c457a656725))))))))
(br 144
(br 54
(br 118
(br 116
(k 6 9 0x244a52068d90d06b9461b5f52b0c42e7e1cd0d52abc87a0614b039ba5210b4ae7ea1083284ea9da961ab70f5948f52bd0342d0f3988d2961ab3)
(br 101
(k 6 9 0x10d192ff48c95a947fbac4947fa66621229952adc9b8c98d880a6dfebd0f51229949662ab29e4365e3aca52463e245feb3)
(br 91
(k 7 9 0x8fa570540c59a3e52daeff10652d03538e30d23e9b8a5539312962614a4ad6569575af1b226257056b94b46d2b256899ae997a8869a48fa6e53a266ba654b1111342e625991347cb3879279589ba1b27055da61686d2daf25)
(k 6 9 0x3acd755a84a50d714a7ac6c6babc818ff9290f35e369b5e880a174b15e7fc0c8793757c447a9039b8a7a3e977fcbd669923e29c589c61a1deab1af0d8891f3bcd74364a43d133bcc910561b5e36a3))))
(br 122
(br 94
(k 5 7 0x3cc4badcc50eb92996f7172658a325e0e7984b8d63fae483bfd3301)
(k 7 12 0x15e12f1f29d5644529508a715e539cc47cee6b94e974c8e92641d4f37493d4ca9c4c9d2f752b0c468ab14e80ca441e02ff4c8f752acc4348da0e939489925474932a710d958d6445058d888c9c4aa5d56898f845c4c89ceccb25286cadeeb711f4c835c048391b41d33291ee25d4f114689925c5b93265a22f752ae42260a1c6522aca12948988883ca51111b88a95d2c5))
(br 130
(br 76
(k 6 10 0x3fc8d95641dfec31865791b23eff23eab6badc3fc8094e8faad8623ec32456e2acff59a348f86b9971b858ff7ba948f996948cb12f0747c58b5e3635cf71af1f09783c05febd)
(k 7 11 0xe655b0c24d6e4c596ff2362ade6838ff65898cad0747c94b5c559ff255ba542cca7296af1017f9aeab83b142256e46cab79996112ab25e0e11a488f332cb744aac2ad224dbfe4abd05e962f311f55a8c58b2cd21264354e62974589c47fc9632a5))
(k 7 11 0x4f50b03ac760e2ade61464cae426ca35c88955d664abd064acc64abc46e7aa574b14445e63a4f353875296ab25cff276278e627f114bbce3e41ccb3245cc9443957113a49d874adcb99fbce16192cb173251971122264ba42e6764fe22f37b852b242c4a538c1d8b0d))))
(br 72
(br 118
(br 116
(k 6 10 0x2ad2315e618951d56e0eab76498a8907d5790b40d567b21a1323ad149515ec581a5c315325590b49a2ea521e314a581a163dc62c3c2349962c0e5a0ab92c0c4fc2e2eb3)
(br 101
(k 6 8 0x7fa942647d12e95989592ac9952adc21731558f51eaeb2961a48ca53adfebd21a7f91342cff328ff7a84fa3f0b3fd4ab3)
(br 91
(k 6 9 0x1374ad1f156d723e52d1b6b9ec5e9272ad2a35d1320cf64ed052f492a72ab2fcc44ad069703de1b2b41839aad4e24a6115686c9d396ba94829fe3fe06202f523eaca96722173922685d2c7fc0e4ab3)
(k 7 10 0x2bcab0d75797a46d8aeb0ef44c62a9e36970a76298ea511347e963fe0623e85ce485d2d036390312e75bfe5eb323e47d8e29e1a3bd130958f9de8998486a5e3642cd7404c90c7529d72792823e571eac746acc599014963ebd0c759a9672a3))))
(br 94
(br 128
(k 7 9 0x7a88face4aa31ea2ce4ab7082d661a1fd0d9b855a7dae434ab2e55925aeb8fbcc3d6463fc4b8feb975b2c518af25dfe0f6af28cb0a724ca5d7225c96a0a891052f9fc3d52e9c9fe5649ccd4ff2f9ad5707)
(k 7 11 0xf314b5592f070e2c5103969073cdd70b14a2cd6e25ca5799962b2f332dd6f70f68d9562e4ab7985ba5e0e47c79898a256ed72cc55973078592b1371f24ab37b91b12f0762c1444cfa79a0e2e50d12f07758ff46c5992f076290516e659f44354643d0d65badeef5))
(br 98
(k 6 8 0x11d1270d3244a51aa712e64acc828b31c61aa50839071d6f58dc754e1fef512f639ff0559a644b5922365214b1342c6493229cb394c1e3ae9)
(br 122
(k 6 9 0x112ab2dd1d04badc7bacd327d08392f295b92920af71567fc056649c80a64918cb75a0e24ca71966b4b8f716ea759ca5728d0b38f886acdeea5)
(k 7 13 0x42c839e61d265a1c5b99674aac20e7ef3858e90eab732cacbcdef0d156618b9798c3838225ae839756e2dc97a0e29d6e405feb30ef47cf629c539de29c932663ef32dd2e4bcb75982faacb329c53a5e0eb946853c7cc70d723f0d4487353adc43507859037bacd4b05)))))
(br 118
(br 117
(k 6 9 0x14e5ebd636236a709b35d8aab2be4a9909544d7aa3055a289c932ff1019c89f40533453e90d3fd7acb)
(k 7 12 0xcb1ea7fbbc8db5c869fe51e37130d78d8ab298c33d44ab5d463fc2acff46e0ad75b8ef10d46c5bbfe96d73d8992dc6b9df1b1de6b9eb1121ae94bcfc92a72073928ff9c8fab1272bd658649866bc956e314bd20a7a8ef35dfe974c885adc81aadd33108da658a28c9957865933450d78db156228c27dea7fb2d7b23))
(br 94
(k 6 11 0x1fe75c7c758eb92c2c5992e3cdd6f73145b855bccff2e63e46c85962f3112b76b9316584cbfcb91fecb1732559862c74f3132d71329783c1456489bad565983faac97838972658a272a332deef5)
(br 98
(k 6 10 0xf511b0512a272ab46c74558475568d2c4e30d09b9cc7faccab8e88d96655c75ea2344ac7fa3ed78da5c25d570718e23b2f41dfeb382a643d5564c83eabd921564cbd439966578a5a349955c1e3ae9)
(k 7 14 0x13129695a17078e88094ec31017fadc4ba623fe0eb10b1405feb30f632cf3988cb2dd114b8b72024bb2d660b7859fe77a3e3faac3896ea716e9783ae51b0522282880acd3241453c752a1078098eab0ff80acc1670165901ac875aac933dca788ae51af5))))))
(br 72
(br 150
(br 118
(br 116
(k 6 8 0x12b40d1341482a063bd031ae77a6f177cabc234f632c65c4d2e1124bc1435c0c998d6f94aaac8192587a264c90540c2b9571343d1a3d50515f0326e94c4d8ab3)
(br 101
(k 5 8 0x8f216809f2a31f285a947ba26b71de808a585a26ab1ee4fa024948fa8cf7858810d68faae26b3)
(br 91
(k 6 10 0x40c80a16405ae43d0b59a8c85830a3e564050b8f880a527cc3d0b6ba548f8f559bdc55a364ca53052521ecd71de361ae892cd5713)
(k 7 11 0x2171921ef50ab31eb62acbd85c7cef17b0113744d5e47d1944d6647c3bdf3192531351cbc4f95e1cc438eb7ba0ac7599561de8f93921566c7518a31399195375c3c49d315e9564ec519ef3159c2c5795621cf759c0c2176952a6240c81a25670547c947ca268288f30d4a12b6b8998fc151355811ef94acdcef1ae359331357885a0b1f3bc5ec4d471b))))
(br 98
(br 116
(k 6 8 0x13526425e0f1d1026191e6392f05094c1d0220e8182894c4d0341d92af23a4a51a3d483c7532253133dd03253076484692c35a060ab3)
(k 7 11 0x3cc579594654a79a1c94c4c23425e2e79a94b8ab28caf55af70f77989486b23d7b0757889c1d6623440af4992530704d9668123d7af756c048990e44c89c1d66f513e47d2b23e7ad254a2821a6b24c692a592894abc94ace0e2241af1b31e92a579863a9447d1397a0eb34c847d2d2715347a3640ca525cb363a6421e8fd3cf74790322699638978dd244b96683ca55b05))
(br 128
(br 94
(k 7 12 0x11324a79a6c7cb2c92acc899257b847cd755c1d2a26caf2ad3b1572724eb7156f317225d570782a24838f341d2a26ccb0f34d91f65badee35c6bbcc2e5af07828cb0ad5c95707899fc32d0794851c1d1e32d722ac93a8e4a2bc4a55af70af47dd647cef93a8c40a8228ccb2e66a29f0794c4d0a3e4f311e21d1d44d57074a859c9c3e556f3053e926128e9755c1e0a6b)
(k 7 10 0x2eca4f95b88719683a0455a357211ab91eeb72cd32f5099235727c8c31f2b7798ab1564aadcb31322e85d4a91ab983c142e66a18c2e46983aac51bce3a24659a0e8121a32d07359668d949322e4972cc4c8c32ce524ad0b5cc1e0aad))
(br 123
(k 7 12 0x21e9292f49632f91663a51a22665a5cb3949254a46108993659985462cceb5695d7a0f344d5a6b16e5ea3c112f35ba0c51a4a9788f30912b309cc7d2f35847accc2cb52c345c844c9566166b910d5e8309128f5bbce56186f38fc144bccb64a0a2947484d5d31343b249921689ca492c15660cb4351331932c913989ca495c156ef5)
(br 133
(k 7 10 0x226bd20e799963cd4689a94598af2ad2a2e50732ca099289518a509cd055664a2626f516e35cf63cc8f31c89a654a4a494adc57956b98382660eb72621fc6f2bc5697e0eb9498ab20e1edae9591ea508f83acc4aae45c93147886b5e3627cab798ab252af83af51305)
(k 7 10 0x41cf5081c1e1a3bcada370782ab43a474bce1a2e45b97307083d05562dcb33cd92897a820e77ca55ac305f156d756adc8da7e98852cbeab46c2fcae0eb90ab5b85ba5572292b708fa4acd4a2369f26c92a0eb323679a0eab5ea260b1f))))))
(br 156
(br 118
(br 123
(k 7 10 0x7ccad1f3d41d68f166c73fe162ccc730cff1667fbae1e2cc3ad66c78bc9461a4e26b53758ad196a50fa21c9975acdff191665292916665c5d5a12e528bd75ab447dea7f9d6b32b88bab443a2ea5418eb1d6564eb5e8a58bab58b0d)
(br 116
(k 6 9 0x57be6370d15e21b595295b14ec532e370b0c93d857b251219c55c2d6614ec5216b35288dc3459cadf30f2522bcb310bac9062354e59a964a2cc30cb3aca961b03)
(br 81
(k 7 11 0x6b9df25075c9475c7deb0f02cceb47c9519ad8b3a79273d51d166eb8fc2c45d1f4b9121371f35cadbe489276b387859c3c5ec7dd70123e858890f5216b6b3294adbe61e1565ed6c7cb2e3623eb330c658798faf5d70d)
(k 7 10 0xaf29c8f91f859fead32c0f6c55696f030d740e4a7a86badcad314af86865c35f31b14e31d661d70f0a5215670b47813f0d75af4b365a1c2cd32658f58788dbd45694a2cdd71f06b569661ad4a2bcad132b375c65fe15aef818af29c81ab42ceaa7a8a73cadc7c94a93b2e1b2f))))
(br 122
(br 94
(k 6 10 0x4bd13057946eba5851bae270b08183a362050f4365e1ec9989b1447d4616e579469b8b35c8a31ad574189c0411e7fc9566658ff8787d252eb89894a3453d1f4b87b41808b31d6a33161af7)
(k 7 12 0xab89a6489be4c92167c87bc2d139492980a345c889946a5a08a5237076485ca05410eac985852d042ccfa3ab25ee16646cd4a520e79b258a1ee930ea3cccb28d1aeb94c34519d23ae3e14689966990e928d6e559668d294899d2758584d94a9311359bad4e14f1b167070b387a0f2f1331314a46859cec579666364ba58b1d))
(br 134
(br 98
(k 6 9 0xad4699208175abd7a7905794f3511a5297b5983875a9de68704a60275a34819d6bd2955b130eb52875a9c53a95e60eb8ba34a520289ae225c8facaf55af7)
(k 7 10 0x949073ae167ba03351d67f935858599d7177ba0209749c0d0712e59bde528d0eb838eb28d1385875b2c1accb9ac4c93a8e020a14da244da26973e444e6aa2acc56946eb7baf4798a346ceb8391746ca0c1d1d44c1d62e64ba4648cb3a6a241d1359858b332c4396e1e632e2e85a88b744a0deea5))
(k 7 11 0x2b441cb3468f70f28d56c0443eb21fe852b42acd6cb898b315e8fbad462b447cae47a8c759feb37baf418eb37488f98a59ca499568ff23d1313e3fc8f579563ad4632cc524628c9f75c7c3fe467ca3c759feb37bc057b250ab8997a2530723e3cc7585a94295e614a5395f1b83b15d31d))))
(br 118
(br 116
(k 7 9 0x1922de4ef91f23e5022ccad94bdc4dd866485b95ef9939274ad2f1933b7bc345694a30e370523e2cca595892abc9495b9284b95acd0a3e64f0f20a4ad139487cabcb72ac6196ea52de43ceeb3928828b7aca9495a5eb348e1b03)
(br 141
(k 6 10 0xcb40d0d0994be627928c32e528694a98c4c958712b7298f90d89c141c49919677c94f232cef519250ee659463890b0d1426710a4c9f626f9)
(k 7 11 0xb495a51c342159244d333123e0992b51b03958b389ca42f62621f2b44d6e16f132570d42859cac59c4d32f907b21ca342844cb394859c4d177ca149da96959cdee2273129486a26f99392b324b31f24c6967915947a1c1ad66989f313059ca55af781c9486a0247c94a62215257cc4c215257cc35eecb)))
(br 98
(k 6 8 0x2267baccf315a44e3b0711a46d075ebd45e9031e6f7ac8f78c843d033dd4ef364c3456887c1e3ae9)
(br 128
(k 5 7 0x11f93a0f0524a3e8b924ab346bd42cd1a17279a361a2cd038e92741e0aad)
(br 123
(k 7 12 0x22e2ce52bd21e21f255ebd4256ad8f82b4bd95c641264bae55a5ec7de705053926b0a94bd658a5799195688d2b415b1765895be519799d2a51e62baf6a21e632cf37c8f974a947caf49a1e665b24b94642f5962e5e6f90cb1ac9352ba4eb0d)
(k 6 8 0xa574c3446c49cbeb756898bcd1b41d730523e77a0e6591b7a89591b8f9de83c155b291ea264e914b1d1035b849ca5728d23681ab60a3d50514ae90f351a0a74c3e1aa7)))))))
(br 66
(br 150
(br 118
(br 82
(k 7 10 0x59c4495a3e9badc85b2c4e495a6e89c45662cc59a7d968127621e85acd0e24b0f2724c64b0b5e85a64a88a260a8f0b744cb111f05958ef1371f23e1e20a89af53e2c4f5415af1b13153e4a7aa3e2c4f713305959174153e4ad1f1eb5b167253be1ec7)
(br 88
(k 6 8 0x42c8fb0c8f88ccbc80c456618e9f23f0165bac1669f9b8c927e371322e8084cade1627c44c1636d7)
(br 89
(k 6 8 0x23c42d8e6b08890f74a6d1a3a53ec515e5b84fbad964046151af47aa26216eb9b89b1eeeb10e579ad023d4eb1d2890b78f95e6b398af11f7bbad8e99)
(k 7 11 0x23ccb20a89c6c61880c7dd643d01080bacd698b2626a3236113349927ca5446cfa8988332ce6997a9863e4bd414a321689a36996badc8b8e9878eb10b4a9d2831f27a92a9b9b862c95112061ee1ee91927ac6dde2f485cdc7ac6dae46c7a91b44d6d2311b64bae26af))))
(br 98
(k 7 11 0x89a6c3ce2283b0c4b8874f90341d86b10adc4463c4c64a27034dacc889625959212e49c460eaf13e5787ba26810d294a355a20eaf0d275a267bab49f5e8f320e79b5c6ba5c22291d5de69f58c346ba26192eb13713568f722283c4d6620ebd5784fc444bc1c5160eaf35c4a48d83bad630111a41d924a53220e89ca55ef5)
(br 122
(br 92
(k 7 11 0x13551c1d9221e83d053212f64c4c8d9d70794a0b1f0a324e0a08987c154a166834c80b547290d624e8259e529964c2c868618790b1670f2168688987a968232c65c4c2cd330b648c99490f82bdc9c89383a6a41df24688728c43d46cb08751c1d9247cb30fe778b387b2c49c1c17546758fe1665da0ce53247cb31f259b2c2dcfe23d1f49c1e0b01)
(k 7 11 0x1e682a24f70c9858c980abc1e680ca47ba169490780b2441e02f94a9051e61af0d82c2c226b210665a273b9cbdd4a27a44c2cf706b32c8383a27291061f5966b92935c0532b709cc7d3211e6127264a9485a0a44e5280a65ee4ed0526512b3))
(br 130
(br 88
(br 92
(k 7 10 0x10d4c498c442026b4b88352c4c224a58dc7c56d69528832b50f9890143df2cb0fe49a1a25c938f825c932fc7e36096a32c6a7a4c876593185c1c31e5628e021bca527685a8e1eb30d68da1624cb62571114a47d2f1b23e8da17073f91b4055b47d0b8794b0973b46d46d7)
(k 6 10 0x1072cd0f18e990b38793ee91d23a58e7d22604b95d160eaf074ab4f38f82de1af322d1b838749f30d18f3347e56c321a43492acc9290f1e6879ef3b86b2c86c1df2a51d23cd017c8b4a244bba636d7))
(br 128
(k 6 9 0x20e5696e59c4c5bb5c1334583abcad9f2598893e4b392a2247d3342cb328c8994b4aec643a167f196a5a5685a4e0eb9)
(k 7 11 0x4f966565314daf416661a3eb2a511b14659c1e1e0f7076bae48688dae60e252ad23683865cc529569076bae63e930af31c57a4d322be520d74f90757af42dd072be1a41ccb47a95124c46b8a356c1c839aea5196839ae9320e4c61e2af076ba25730b05b9965998e990b386a24256b386be54a43479c7d8613165a3ead11214acb30c3c7c8a52cc89132abcc4f965cad72f7)))
(br 134
(br 94
(k 7 10 0x2bc7f5293e17294bad470b10e32e260df1323eeb226af10f5c91f758eb899fd470128a35c12e0eb93f8f341c79c7dd61d6f31968dbe53e2529cbac87a02b918643d015cbe546b11664d8ad61865a6c2cd3b80a8cad5c88f26c4ad39569e66b0f332df261186895283e9737514a4066aad15b250ee56d36f309b25e3e1367f87b2dd6f7)
(br 82
(k 7 10 0x9da0cd713e45d0645dae27d0f65be46b89f65bcca08978b8b179c7c5990e8b814689acadc32c4fa0eb2b179c2c0cb8b8b19dce506106b7272b34f8449732513b41ce49db2e1e2733b113359064d9665651965c5d5a16e8f26c61a0c2c6327cb2de6f7)
(k 6 9 0x1294044d95e0adbcd36f7618f722e935ca04858619d65cc45ee8087bb0c7bae6528d051c1d863cdae12e4fc65d607f8bbacb29d645e0ea31ee83a5d72b1)))
(k 7 12 0x15e75b2428c6b64962b92328d91b958b96584be1eb9598c31473e966b9838f341c83ae5ae1672525658c65ee35d530b16b91f7590789cdc7586b2ce27291133acd6589133dd6e2268fa5c588d6b30b387a3eeb518953dc6babc8fa6c8fa8cb39291f2248fa266b10f3782ce1e8f9bd46b111f75a267f6586b8fe75a542b4ff130d74b966b12261bc9a9fdd6a383ae602bd))))))
(br 118
(br 117
(br 88
(k 6 9 0x2562663f1111b31d37858b3132cb7fc64659ae14f0f958cb9189b9fe2cea6998c81552e5394ccb28e3f0112b43a2e14e4f9e55a35c3eabf1f518a78d89f2eaa294a4922e8dbe5970d)
(br 94
(k 5 9 0x11f11b98be45195e4f8b3878a5858f77fc9451c047b8f28d89b10ea50f29f65893b2c3cc7d470d)
(k 7 11 0x23642cf746d32c51179b932af21e8598a3d4ff1314651f40a8c3fd118f83ed4e3231e4af71258ba1e7f93785a1d32b31864ad1f23f0d14645d0b4390b3fcd7251379e93d1adfe22f5320ca9a65ef1959a940eb1f7f8a0a4ca5052cf63281248ff6490132cc73248fb0c32cea9f3c9015190f45c5998f110c52c84db149f3cc3454d4a8bc65eead)))
(br 82
(k 7 11 0x3d431e568f91b31deb1111a23d1b23e59b1e1628ab323c57dd31b166c7818a9a3d1b08747966c787835cb328ac485bddff250f71063ec3e568f8ad96caf8d89d90f5910e939290346c40e4a8dd0443dd27b946832883a4a33b166871671746c349e9d221cb17f8b332d3743498b1c63bfdef19)
(br 122
(k 5 8 0x87acc3a91b43d4e1d30f59b148d95e3dca343c97236f95b8ff2a67fc3d6699)
(br 152
(k 6 9 0x10d45d5a4344ed8f1762bdc3255a599df0321a81b0c1fd3385b5c4368a24d6709b289624cbde4aff)
(k 7 12 0xad886c3d66405de42c8d8d6ef9392306b81acc779178091b9291b86be68aaf21a14f3f48e064450f15b4de370d7cb0c48e165a4a386a362dcbd27a8146d0d87b5c8da96439ee2f46ba656e3bd5e1ae6591e4dc8c86a3e9711f4b9ac869238fbdd5a3bc9192f1f236d71f2cb5884665e42d630f08795545289193ebdd66ff)))))
(br 122
(br 134
(k 7 11 0x9ea52a746874b1ceb3aacc46d0f22294bad4ec3075889f242cf794adc12e75bdc3ade6a71e6934089b20e4f5d6933a87ba6c8792975a9d1ab910f7ca221475b3ac75c1e3e4ecf385941257714ec4eceb8fa5f5f7ba94539292cc75a9cba142eb24cea1d6f921e75acd1ac5)
(br 158
(br 136
(k 7 9 0xa343ceb1923fd42126c95c9147521653859c2cf75090b166f764a94758a121eaf628a511b4c9e6a7619293fd6643c49bac499e44d9465989b23cb375b25725d1861326b3dd0f28d6e073206a67fc3ca9a52eb59843a94b31fd0f1663cc7553bad728d)
(k 6 12 0x8d9730f13279c2c898c5878f30995b966579477185b2454cff87be428cb7216af2cd9214e5b9665b14e57835a656e7f085a2659add7250992a311364bacba29cb314e7f166a310b598a75cbad1b29))
(k 6 8 0x62be47b98ac91122de0262a64859eea522222275859ee628b9808b718662972314b975a9c41d1375ace528d)))
(br 134
(br 98
(k 7 11 0x5795a811114d95e619d46b986539668d0c335d2e598af35cf71aef344a0eb11014b8f74f9033dd36bd13e53846af5366b8b16181d4bdadc6d5ef91020eaa724df211e4dbdca72cd2923659be51a2b2ad1412e88d40a6d7a4d49346c9a91f226b3070accf48d53bcd62eb)
(br 94
(k 7 10 0x10f13e52bac3f8ff4a45cc7dd63fc75c7d3e4d5293cc578faf951ac43fd3e5289f758578feeb51c2c3595e2d8fe196b1879273fd1f22643a6c5890e9f759131667cc9c47cd647cfeeb51c044b8ff599121864dc3d457c87120449225d65c87f8a35cacc5c8a246a6c7c94acb16625c9f8f89723e7f65baebef7)
(br 82
(k 7 10 0x11141bcc41865c3c79996eb50be443c4ae2283798f322f0f7ca9c7590f17258bade61351d5173cd62eb83c7c3ae82439033ae7605cd0696acbae2e79c2c859130eba0a6b2bb88b7282b99d8b730cb97988ca82b912b4facc28cdecb8b85ca6c8ba9c16c7b1aeb675c7ca591f75acc9aa827cb2ebef7)
(k 7 9 0x61973292527b8b980cd47b8b98087b9d73d4062220ec30c74ba0eb994a34619d62027bcd475c468a09b226a724e22eb5c9d47f83de2e12e76b94b8d7598c32e60e5144f94f3513e4b13e7d26a490e21fd46498ff4bae5d6b1))))
(k 7 10 0x2e6528d2c4c92947fa3623cb394a8e46c6bbfc8f9991323cb37b8eb35cff035acd3221e8716675bdd362cc358feeb51ae435ea626c51abc4d946eb9491313e46566f72c5fe1d69726cad8eb3fa32a35ccd602bd145649622c459a364a1d6589668d1023ad1a58ab4bd8084cc4c759ae35c89bad4e26ceb59a344f9134daf4758eb408d7888a2caceb8788189cf5f2c5)))))
(k 0 0 0x0))))))))
(br 99
(br 118
(br 138
(br 101
(br 86
(k 6 9 0x13eeb20a7b9469b13946516a512320cb37f88cac5d6504f90574cd0e82c654a85091a1c94a727d7f8a8a647bc65d69d24e4a84cbfc4c90ef9979462dc65465ee91)
(br 88
(k 6 9 0xeb3fc42e724ee324d519758a8ba5eb2b2462767626495275d6254851d29d7aa0c45d05938b708745dd32742dea133237f87ccd44cc9c4e95342c65d69f)
(k 7 10 0xda934dadc448ff474c223e77ba48cc2cff48aac1054daacb33a87fadc51dfeb34287bd4c93a4c3edd251aac7fa3285acd229903dd2f759fe99598fb0a33a5f71d1274f8fba787dba57e77bd459bfd569d12b47dee25505999051274663f331fe46dde93232475dea3558a8a168f26c2149d4c842932598ccac275331d119429194ea7d7e414f71ee829ff0b0eb958874ecab48c6566a5)))
(br 116
(br 97
(k 7 12 0xaf2062bdf6b31de2ae561b50611ec920cef42ac4959f63ed923bcfb5791d09b7d90377a455640c419923a9474dd22fb5ba5411b3ed5e7d11675478ef2ccc94d9374a9272067d98c7f27e57916ef1063de625469e9b428cf1de870ef2188f3ec7d9ee8367cdcb348ab405fa7c0d2b5994f1eb2b0f52fc7d3628b2b25aa2c0dde26c832b45260a7d1227a92d8ea548ea0a3d51d289d5f6a9)
(br 125
(k 7 13 0x16ea319e5488b5b9554b5561929529eef518b733d671d083236ef4c95a23eb72068daad2a2743bede8dc8c4a9dea38ea6c9b89bab49d3266626cb328c9516e1ec5d4ea0c4aa6e41ab4428834e91748b2417d225687d204ad41ce67620c52592246aaa3938aac9cb305b9dea3a78b7132ef2a6ab338eabc16225592a3938af11b55a74954d8955b828e8358cb43dd334194552f5)
(k 6 9 0x3d49b23aef07ac7d36475deab096a74b70ea96aa5ea91acca797e46dde15737097b249d92a6c4d87b1f5568dbbc26e9e9bced5f03)))
(br 141
(br 119
(k 5 9 0x5ba6c0a24cc0d364995695246498ad55ac43d55e49cf54892756a3aa3)
(br 125
(k 7 9 0x15a54bac81a6c4495a4dd36c324e4cdfe2b587050c6918ad55882a3d86b10b145956919318184796e9116e505527507f5b91ec90b72a4f63f91ead61a542a4b73e88b2a55a151adaaa913d4e249d194c47ac7d2aa3)
(k 7 10 0x7bbac529d6514f54747bb255e93064d7d6282b0c7a92a2bca90c328a32ad7ba0a9b03dd5293758952c5056182563b031ea3d52a82b0d372b0b1498f529491558f924ea52229dbd5461f2a30637cac505618931ee82856992ff3d52ac32627aa8d371f)))
(br 136
(br 84
(k 6 9 0x3ac9bc2c15f45476063d616ef166939d65552d8e858d55eb2b0ef618f775c7c224ce568f741883266afa284397f4524699a576d75861906517a9550955793b414b63afb)
(br 119
(k 6 8 0xa52c4a4c15230b22754f6192b8e89929663030a3559554c852d2a9b13255a966227e9328deb0b15a20651a966225433a94a2a74ad618bf09da3a8e3afb)
(k 7 11 0x256eb1062fcf75991f51bec9292b75a3b0320695939137a3a56997da0a40ceb3d4aa8b37acac23cb2fb4edb447d2b6191f13abf75c9c81858bd4c323b03958951ee28e3aa50a34a9eef512a44b0c99abdf6b707bcdd362bdf6275665f92b1eafb2cc27512bf4387da6f3917e2cd3a5b8fb51a25564c52b1558ebed330b)))
(br 146
(br 89
(k 7 9 0x5f90f51a94878bfaa93196a64519eead06b48522206a32069942830cbca356b249d92f75897badff1913b186933de06b70ab1625fa3ca35294927719568ad1d592242af1ee5fbac9dbfc5f9467bcc5330b)
(k 7 14 0x992fc98939325ea8f49898a4d234d8c91397abbd470b2564ad6e478c95f8ff778ad2645fb2416e5197e35b255e2bcf756cec1eeada797eff16e2dd9256cc5370323e15a4bcf79bc0d363fcf90f6830b17c9ad2311e1655b037783d5628f43656c30f7434ab4d83e4c9979eeaf4784fa945789b52a657e42d031374b2062a667a6df32f1498c88f47d364650661bdd5aeb))
(br 151
(k 7 9 0x4cbfc9889b7b8c920deb2b0d677877b3e46252f5153050a982ab656c31375990620cb35b87bcdd362a4b716ec30c95696e9b9584e4b761cad3177c0c2a454bde568f8f747c7bc65661eeb3272107197bcac4d9662cdf27bc7d5aeb)
(br 81
(k 6 12 0x43bd616b31871f2322247d5b8339f5521334ed6e54a949b09dc2cb75295aaf26832552f5388af3d506fb14f1329b8e90b3ed5e2630323efb619eaef)
(k 7 11 0x13a9b0d68fa1667acc5998622ce29bbec7f8cf3ed86ef166216b33edfe1f68b10b45a15d61de8b1de852327d8ab3edde9d61ac41ee6e8f8eb7d9194da0626e9b619190ff3ae163899454b25664ac95bac619d6fb41bdc3be06858419de912944894a8b266af7d9031feb314a57bec22dde81a562bdf6c35891f126819672b0b37aa7661bedeeb7))))))))
(br 144
(br 101
(br 82
(k 6 9 0x9d90e3fd0b4c9591369982cac4660a9f10e8b8694ce0a4b53301055a260275887146bf9188d4650b202ff59a7445c872648b93943a35661c4809fe85a248f925779ff192655691)
(k 7 12 0x16ef50514144acff4288548a656e1f5051fe48a55564e47d027cbe837fa15633109958c8c3fd014292a2028b1ea834e89921c42ce4978857fc0526203353d43089993a7493863a1a32854fbac202eb49883404eb4c9223d442cfa2ac9948bfc7fbad3ab3))
(br 116
(br 89
(k 6 9 0xc33fc4d926c520657895bdc937fa643ed0324aff3a8495370322efb6488d1f6818fb7fa658a910cf25693428a2c0c7d94595bfc7dc74ea256ff6292b7aaa45788d48cfb4ad257f85485f46cadea9d)
(k 7 11 0x11f3bc989fe77aac4744ad56ff4a84d9070d1de3bd2395bfd52c3061aa64612b276ef4dadc4a9474c8ef48aae63031fe2ad863fcc30c354bd51211d4a922b711d2452aab9884fa5499274912663d4c39faa48fa66b74b87baa6462549d12a4ebd4c32444653a0a71d4a89162abc2544aa6e3a61aa59efb))
(br 91
(br 89
(k 6 8 0x256f523ec309995925a9bfc3fe063fe17570ea4292b3ed862142fa349d9568952841cadeaa90c33fce23d4c5419039b85d416021ef2b13b7fc2c98a767fc0e4a91)
(k 7 10 0x81bbc314f59cbec779460c58e9feef8591b21a8290d4148fbbd532b61cfc42d8a30c8198a4aa6e4a3ec9b4c862ce49c993250ab0ea9b2fa652212afb12baf9329b2075705781899828a3a6e16ef42cc42ac82b0e3e41485a07571463fe06994d8a30e6475470b1564dc0c3a92b82b0dde50c4dc0c504ea82b0c8088948a8df6a5))
(br 81
(k 7 12 0xc324624b0d10154d0d4b0f186cf19eaf0b1294a97a9364c498a96163250124b1b61c7c528a585a46bf0714044ed37258190149616b32464e4296926b49467d0c9ccc60640d0f8d829686991233185bbc2551f3bd228e9923d452c76222c49fa349d1221df2357994618ef57a1454bd45493e2449f3892380a9672fb)
(br 76
(br 89
(k 7 10 0x4044054a3dd364049d202852a5ff2b1013d88d33e5619c46a44854dc0c58d538ca061bc6354c489de02eb0752763a3ed1f1532b75c44629363fe5623f312a6ff8591f3dc9da8e196870b7590b2bc808f740e56eb4e84edff0b1fe9d9564da17032a2959477bbad2325)
(br 117
(k 7 11 0x2722b27980aac2232b50d528310b40e862869f405398f92243440448c950b435791f4ac47dfe809ef2f23e86c6d529b13f4cd1f4aebea189b9529b0c59c9621dc9b5498c4892e2bd0a193455494e36fb11f316023ed1f2072b8892714386a7429a1495c0e4abf)
(k 7 9 0x52afc4fd4352bbc23b2354a6c5f8a542c7b46dde43480a56c52bc2565b21a5154a9537030af8e84aabc919231238eb3d529b8dbec3ed5e40cfb5284d923310a54e8cf26d2303928579fefb12252bbc40ccf3c8cf54a6e36ab)))
(br 136
(br 66
(k 7 10 0x206b33ed271394ad3618acf2a44bac50611a629532b59bd429e67bed0d10677bd67247cef87867a9467a86b313659906a995b0c272fb13e4a906f5a18958fa4a13646accb121a46d2fb69595756d7aaa656eb)
(k 6 11 0x4740f29b1f681bbd5e40c186cf3adeb4342c41bbd561eb4342d669d1de7d842cea52c3433e06ef09567bee3a414a510695618bf4ad1f12afb758a193f77b0cb30fe7ba3efb0951ee83a1badeaa9))
(k 6 8 0x29abc13e64abdf68b05794aff77a4c127055299e3244f9925f26e75758931f6cf1f6c957a6c07f9b92aaf7d87da1acf21e3a99e82a9536c3)))))))
(br 84
(br 117
(br 136
(k 7 9 0x2fc8fa54588855f9434ac043d8958d8852944ea5666fb0254f7337da3ef712b23e92f510a1dcb32bcb13dd4a2bc17c8346bdc59d0a1f6853a9e5eb391437a927808a09625f87b3cc063e1494063e872668fafdf745)
(k 7 10 0x47dff1d09520ebb19079919238ca8a9cc041dc9b2563a8684d9063da54f78c9192568fab30d04dc36967926a3161af79c89cbfc59c646489933e328fc065ead23e7a858c2cf78c8a084dd268f0c64dd269b9cbde1a187192c4298c6434f661bddf71b))
(br 141
(br 77
(k 6 9 0x7a9feab0e97fb0c648a30eae961a5c8888cce52d7b8a2cac9f8282b9ee77a3f0f51a9430dee1d31d11d4a9ee475d2c37d82ecd53723e95a6e4fa1b4582b3c77a5e7b8fb3bdd323)
(k 7 11 0x8bac4f74154a8f23a94a16ef1fe0be244a538c14950895782fa25ea7fba5f6254b123a7fba5deab1ea276a53d4b98f91f7d8f577a8c33d5a414ea14628eb73f3dc3b92f1f12a4466e4a5059f9fc4ddee2b60a4752a26a9bc144bd151d74b3df6c3))
(br 129
(k 7 11 0x21b2915b1d11d52cb44a51d9589b4ad2d19e1369991c760219f0186cbc7da5622f450a551c9e028e84ad454298ab3146a51667d8c395b3e1b390cf5c8fb1632b5290d8e943136314f74f143a091d3dbbc40467ae69e8ebec8294a918b323d9f2b9685fa94cf0af97a5ab309b97a4e91c344d956294cf48cf6ef0fe99a461e48767bee8b111f615f114ac61cb5665141d4c3a2c3646e9)
(k 7 10 0x13912d7aba488c7ccf95acc48cb333d5a4ae5e26cef27e5999e5bcae723bd1f26667a7296cae22c31663d51d518808a58f9de2cd1f3bdeaa39c92b48c2554aab23ea32ce230b074919a891943672ff046c35d2f59588348c9b6188cbfc9ca22f58590d464314a5869eb393a49c98627f397ac45f6f7))))
(br 78
(br 156
(br 123
(k 7 11 0x1365985f20df6af1064d996465030ea4ccac1229992c2c8ca16cb59bfc1f7110cb59c368a1666594646c347fc654a33c9b236858514da8c81a5685acc3fca3528ff59b2e4ab91064656640c1ff25a1a3e17ccf86c6d364351944488d15f6c314607549a95963ed5e14b1b3ed8626c32e5688a1e8d42d66f5)
(br 129
(k 6 8 0x26c3a51a4da16b30b392a567d8ab30cb977b3c42e567d89b24aa377c8c2cc9b80874d1451a95f62868f2cc518af74a6e4af9)
(k 7 11 0x13649d3b2b68f14a9b1eaef51c2c8f8ff748b108d7aba656276a385acc7791f3be460f71f4cccf95b0c588ad4bce94d891ae4a51fe52ac5963fcf52c47795e1257cd0dfe07d26e86f97aba5562e47723c74a6ccb07cbfd62ef4993747cfb0f5435372f05156d31be51eb161861be4f50f92961e67a6c7a8a53d452c95f31f1867a972fb11f3d4fb13f0d52b2c4d9723e55e1f2ab7abbd471b)))
(br 150
(br 129
(k 7 11 0x993bc3e5f677c6c7c9d63aca50f6919d649d9eb995844a9523286eb29ea1be60228c7b14a4ac7b5cc8c5cb3ddf1117e4d8ef9192b3bd9e26d437c84dd0c50d2b5ca3cbf758879228d0f7959229b42d6725092be55ee9)
(k 7 11 0x42c7a9871b1563a566445870f2228590b14380a4b1120249622cb758fb1de8fc2cf98dd2c8791b42cfb5787cc6c519670f7a895c4492a868da570f619191f695c450b24a6592b1674388c05d685196889113a61e186fb8da5c11eeb30e4a30c7ca56eb88861be48fc2c55986fb8d90b1df1b0ab7c94a4c93efb518fb12f246bf2c602eb658cb3edd327))
(br 162
(br 129
(k 7 11 0x1290ef8e8f90c92655aeb80a1b2f07bbecef94856ae61b1b0ef9192386ba448c3ac9e1a26ca1be4a1bae023ac94a6e9b1f2679d7437d83cb3c7d9d32377c444c8ef1d27ba6e4650c74a869b7c88f3bd9e21a87136479e486afdd63fceb0995f962245467ba34519d27ba6d6725)
(br 141
(k 6 10 0x24711156f923e9b9de2e5972f1f288849a3cab30e1a65ac44d89b32cc64accb49856a6d86f71277c87cc953665a3e2e45cbe5f63e5dea314633d365887fbbc7c92e9b558fb3bd5ee9)
(k 7 10 0x12b5889b48dd2b325e3bd272164a88b0c25661c961e3eccb868c332c9494391bee22f711d8081e55a8fc065e2ccff0ad23e4e8fc04a588f2fe4e3e50b0d9290d12786858ae49924a798fc059647c47e5e3ee469b0fe3d89298cf23e4809e50a1ea808ab929e491be4c34323e50ca1a0d7e2026565c9e22eb)))
(br 129
(k 7 9 0x23646df674d543ac9b978990cf4aa5ead958cf46df71d2528d9d30d1325f8c32169b9187497341216651863a5fe8ea35660c312f46ae51f2b0a346acd9e156832fc5facc1e6b22bcb32e65e2657e8f29697ab5d725)
(k 7 10 0x4349721b271197fa032f0832fcad21686a3e4f252020bf2c632ff0a58cc0421d5a588835fc364ecb1278ca3a256b39784d91f0b11ec310b58946b39287f9eab374c3c26ef942c2e526618f933d470d478f54947fc647aba474c353609f52c2c2c5d652bfd963a43d5d226aeb5898cc323a244f993a8df71b)))))
(br 72
(br 156
(br 123
(br 82
(k 6 9 0x771d68f117868c38cbec09992bace22b58a5b9193e4a345ccf46acc3fe163fe322168bacd1a21a732cd6ecb)
(k 7 11 0x24a9926286b2cea9b28c928a386a7e18a316761e4ea9b19642d36494da99989f2b70eb478eb40d3648c8cb3c29986eb7dabc42892a64ca28cb7648a310da2885cc41ee86ff1fe85bae4a99468435d69962acc8c8a30f6b320d1a2dd191964d9061ec75a0d668d928659f2265d621c9959c9426567453286794607e6b598cf41a350a131819eccf05f98acc8c89986bad8aad))
(br 116
(k 5 8 0x6299efb3bc61ab49b8ff77aac55867cad670f2467ca1a2ce4a2cd8b03)
(br 81
(k 7 10 0x45d1e65865aac998f9df0b11e0ee92d6c30cf538be63e11a4dbe5970d093d5545328c32bd0a7a91752bec6191f3be3614a8f0877a91d3d6b6b307a94b5dadc7c7abbe170f0f9294cfa192d2bd6648d4515e85295f648d3133ddf03)
(k 7 12 0x12531449536af07522e3aa7d72cb10d3a903928fb40d8ab71564b9d640c3d8c6eb62ab440ceb598c315eeb478c3167031270ff2b47e1a3ee2e47cb3858b3286628ce3cc7e96eb5691f2b59687067cad6616e3e55a52b2e360cb14a998cbfc1e63f01758b321b3721b2b16e56bbe072f))))
(br 150
(br 116
(k 5 7 0xb304baae36fb41455867cad670f125578ef5588d3156703)
(br 146
(k 6 10 0x43d0517242d6e4ad66f710b32cc35b8eb5788c9f2f71eeeb59a1482a0285d2c559d6658eba188fc2d464158727075d0d1e958a32b24caadde193313acf94d8b71f28d31447c2d6703)
(k 7 11 0x10b23aa5c0c87a0685bdc8098647d017589b2cc91bbe072f117599eecb0fb949f249e322970b4148298b03b08329ea82ae4558fb3bd4693a06952e8f925c55946859f22960b271df03388f73ed030a3aa99505196a5136c54c826d26618fb3bd46b726e4ddf677abd0b1b)))
(br 141
(k 7 10 0x49456cc432d32f91039b9de3e5972f1f2136c31f252b2e961f29b81bdc9b82b572c38f8b90ad67ca5f70519e294cf479054363e13f9490d7c9c435ae5f61330d3e59677a8c4ddf6325de2069b5585f157373bd5ae9)
(k 7 10 0x59b3e572f08733d864ad6651c944954319f2b59ba4928e916e929d34b959863a5f60f95c89956899235662354b0d65bdc568af519ee2ccef0cf544f759cac3250a4c4f92cd324c52356a6e5e2ac9b1372f166a311e779361469b59abcf79292509b91c35d303))))
(br 66
(br 156
(br 82
(k 7 12 0x8fa028cbac95c0c21628a325375a06578510ce96a6c0d75f2ca3566872062028f7598630df63ac9da170f599190a645d271b65ac423250e4aad8d885a3c448f69b216b387a8c26ef50ea30cb20eb8fa375f28c3430cb33b94725a08f54ec619fc7a9869b1964ca76b712b45e4a21deb0b968928ffafaccc30b343be51a46ccb3eceb1fe1c4cb495d68712575c5c49a6632f7)
(br 88
(k 7 11 0x1963dd66990cb2cd327d1963dd6687085a8dde28c8ba0df6af2325161a4ac47c6e4a40c286f947c6cfb319031df0f43b0c7d90d3e51e1f76d10f0122e838888f97c9f1164f896618c54384931a3d5a2cc46a3262a0d321330111a1e48dba8792366b0d46596eb)
(br 86
(k 7 10 0x25e41c0c1e58a144cf41bdc4f8b34383cc0c979d31b20659bdd36ff0837d87bc8c8db3d363e4cf519033dd66af13643d033dcbe3d9033dd660e277a8c81a1e1d2578da6df22369b21a8d67b0c4f89f2bd1f33d3646426cf301979010629e5374b2021647986a175943862acc8308367a6c41a7deeeb)
(k 7 11 0x3d43dd36c525e7b83fdef314da64989ea1eef53ad8a0752fbdc263257bbfc315199791942cc57bbad32b30eb4993e33c859d68d9d5ea1f43ebec42ceb24ccf3c857518fb28b37495ee9b1467ba3285acd32af))))
(br 82
(k 6 8 0x82c2c92bacfb20acb125446b2445321d6f78ccac3e5ea28cb330e3218659d6461c664a77c3c3d56649e0612750d0ef917e97c65d701)
(k 7 10 0x3d48789328e3681887a6c64a167da8dea206c961adc619d642dea1d2f53ad8a25e47d0b5f92b7bbad32b321e4f86193e8948c7db3c4fa02eb4a937203433a480afcef11180bec87a02b34cabc859f642c8dbec449f2cb10b87acdea4acc923e598b395c3d8611e7dc6c8ca02cb1f62565628b4380c45d6b1)))
(br 98
(k 5 8 0x132eb1033ed01758fb40dd2ab0fb40dd2af2067d90b40d36b7)
(k 7 11 0x2dccb1ea32dd6714e4658655191b32e0ab90ef579d6202af25eeb2aa0a9921e4c606888e99a887992c33ac4ad364f839a6e162569b81ae64a222878cb4fae60a26c4fb2cab2c464a8dea8d15e6191175851ae491abc5599ec3156eb938559ec5795689216889d32333c44556eb398cb44465a2274aac8d9f661add2e106991565b9f633ddf110ab7591167c042fd465bb260695))))))))
(br 138
(br 86
(br 130
(br 101
(k 6 11 0x10a3fa7cb326a3fa1627d524b51b22d6e264b37f8b72169f2c6127d2221ee997f8ff42a1c54d133a92b14255933133fa6c2ccea10b3bd468716e77a2d622a66b226f94289722c45c4c45a8cc2a5)
(br 141
(k 7 9 0x19e58a8c8cb0c67a6c4753626d872b13611f2719e9b5187f23d871f1860fec34a8a349c9395e4fd3709266ff388a31ee2144a8952ed54fec39bbec28c8b05f678fe9b2e81ace254a8c1fccf9ba6d3f13)
(br 116
(k 7 10 0x33c21cab998cf10f334194633d66fb07f578ef3ec43ac613030ce5b91605d3fa455633d460a99aa1d3616e912c418a8148936cf59c4c8c8859a86742499a2dde53c77a2d6e4ac5d1f695c443a87ca44bb356787da56b71f69592b2aaa8bee6e471f6958a8cd6265853511749544939f7559b974fec3)
(k 7 11 0x16f294650119ea90ef5899e3152b16c489ac5b94f62a2d6633c628fe4b5516797537130c54ad663dd37030849ae3e81877a2c678fe9b8993f0feaf22e56c312d818b3127368c254b0e561b4611623fa6457986a9054bdccf2a6619fe6e2a7458f8a999c25f711))))
(br 116
(br 125
(br 142
(k 6 10 0x912bc9bc4c1024cd2e5a0af424bb37aab0c4b459a6522c509b2bd0651d4f52d8620d66cf25a508aaa65222655e2ad369d083132c33f93ac9)
(br 154
(k 6 9 0x28ca9a0c7cc4c44cfeab08357841a06121362cd228189b3c22ca33ea12b10f93f8a7be47c942816785092d46d1e8528d62152a13ab0c6795e1fd8644d3626cc2c9)
(k 7 12 0x7d30c28e261272ea449b30e8e44c3ab0e460fec32442da6eaf5bca43167630c3fa464e2449da6f510c52a6a3bbcb73e9233989be44cd375785d136758483fadc3fbbd871124e28b2919f3b49cb71067f578a323c5bbdc4c92a7f61898a0c67c4d36c9)))
(br 129
(k 5 9 0xc315e3bd862ac77a33472de27290c526cb789be42a47f3bd863be13110b3579860eb131fd36c9)
(k 7 11 0x679571b1164d957130a326e365991f3bc45c8c4766f1b6188b28c43a6c544d259461cd4fa8514628d5e2ac81325361029b3ea742acfe30cab26d9e9189be4598a905799f2b4184cabd16314a943acc9d8cf2de52102cf9aa6e264dd1f2231b1397c845adc67a6e5222c9b152750fe4dca420536cf9ac4d86f7)))
(br 124
(br 137
(br 72
(k 5 6 0x7ba1cab11b619569d1865053230ccb439567f14733a723ac9b97850a6e36cf)
(br 78
(k 6 10 0x314779365b4fa3bcc51fc9b8e99c2addea31d6338a3c9cef26c41975463bc9b84c941fd86758559169aac4a30ff559acfa3243ea04ab4dc6c19e8375877a1d462bc589f5661d481325372f)
(k 7 11 0x8b14a6505bca497cd6fea1324464c53bd165052f4d8b133c3eaac32cfa99294e21567f20c578c52f96f3fa2c17d9e14aa13fa6e6e20c358ea8b6486728c2949b3394739232cb09b32d4a64cbd0e6d192545622cccb23697a6cea15c6b2a27523735349390b79cd944f90e6791b58cd4fa40459a84c92a28ccec9d87f9c919658af0d75197a1d4a85)))
(br 123
(k 5 9 0x11f09793b92d3d37031fe26cff81acc5990346d36c3276cb13624737419864dc8fa3292cbd66eb)
(br 88
(k 7 10 0x3ec45b2c20df655883659667d0ef3eca7a3caa3bd1b3eb0c2729aa1497a74fa4bd1f202b3236fb32caaeb064a3d8659859c9e2e2ccfb32c59996eb438fb1f6a32cccb9da94ada4a30ceb18675a3cb39b99628cc324675acccb8f8b74449bc6c43b2df646c43b2caabeddf09)
(k 7 11 0x40cc318aeb49c1fd4a3eceb30cda4ec444d9de9d8fb7f87f3144d9b49175ce43fb2c928cf05d8199e9b19e83246359371f7588740c80a6e8fbad66132439fd972f24e3ec4bcfa2ad23271df091f68f9df1d4e826e373710930c9b8dc7c4251d8dbbd9ea3))))
(br 132
(br 100
(k 7 12 0x25e7b8f73d8c6eb30c3dd864bdd6830aea3dd623d871f1460cf91bac3fa9f0397a6c81881b3e5e40d0b23e97bad621172310e47bad0b7bacc439861fc8f4d5d651821e533710e71252837b8a38d83aca94a9476728ea7a3e19cb6aa66ef788bec85843acc5ba0c9b9d833d2f54a1c22ceaaf19e9b9488322c41917471476753c4f99f1b4be6b13)
(br 136
(k 6 10 0x3ecaabbc858ef26e0614a8b2a43199e4dd3f4cd0f2d7d8fb47dd76720675a3e40ddf2f24685a3e4dc650672a66ea126ea7cb5f6f7)
(br 142
(k 4 4 0x4e99ea312d80875a863f2f)
(k 7 12 0xef3ec7dbdc53d66969431304db3e271b226778eb67cbc518adacc91beccb7b88cd1c4d89b3f89b28d9f6753c9bc6e261d687267171d6cf97a941d6618ca020fdf642dde3bc8c94261898c344c59a26eb97875becef8d851a1c9da2c156318e4fa43a7596b11ee4d96640d1b42dde26ef77d897cb4a1898cb5552d2362ea85621f63eccb30ddeb1196778c332e5e26c41beccb7b92f1fcaf106ef89a84eb29))))
(br 128
(br 100
(k 7 10 0x75cac9594b75a3c26cf775c7c47dd6958eb7bacc54937a28a326ea7d2cf79abec49cff5998675c940878f9ac1fe568f61889a3e6b0fe54a3dd60fe35cac35c0c8fbad134d8b11d68995b93935b69133de8a7508745d366b14b579134db3d672f)
(k 7 11 0x1f6ff3ac2459e55c4c7f9d661ac418622691469787b21c7d966750ca969a622a9127272eb8884d8b332ceb40cbb2f44e3a3147d9967f1f695206a79fe93903175d72f2c44593a978c518b533ee7313a0a643fe721167f9d7399791307d9cac444e7244e5ea5a0830ceb7b8cf19ea389867bdd1352963391132a6eb438eb67cbe6b19))
(k 7 13 0xff2072f09d7f93946df7133dc51a2656d3732ca330d137b8f78c83fc0d1328c9c9464e626fba0a9414646df6a54d6724bc9abac65bfc4590a1668b21cdaa58cac4988b78989d94f24627397d85bcc4c314232e6a53d6f137b858accfb2ae0eb395b88b97c4c2c53a4ed4b7bb2dff29042d16b15988b898b310713226c37b843acc3fa6c57936838188190651abcc344d3111e458daa51ee93a6289c6df6c9))))))
(br 78
(br 116
(br 142
(k 6 8 0x1271b1de5596633ca331455bbe26f90756592b59875204932a4c589bd4579460eab367859a44af4c8b318b3306b40a8d562bd92fb)
(br 100
(k 5 9 0xfb1f651a4f1326c4d89b8991906b18c7b9da269b81828b294ee3293a0c89a6df6af)
(br 124
(k 6 11 0xef51937466064e5f6af106559472a697a8e6724d5e2ad362ccab1669348843c9f8c93977a8c28f195193649abc3be72ab3ec4c55849accab899274e459d1df6f5)
(k 7 11 0x1193bc3ee32779f42ad3ba3a7248d0f091f6af0cb2cd5297bd4091408bf3bd2ba2c0c1664ed46910efa2ce502fb5787513233d0249a44499663dcfb40abc57a1e51df6102a3a8ddeab24e8c9de2ac931f683578ef3eac6261571316655bec59956752261f665d1e4eb17aca421f033ed5e13f48df7551337dabc919f63aa6e1246c93b2c26e8e4a537aa8b395bedeb11))))
(br 101
(br 88
(k 7 12 0x3fc949458cbac9ca5208327e82a94a5d62a441ca5397f9f48ca941f49ccd62644d237f9191263f906a975c0423671495114fa022267dcd4ef0fe8ca1677a1c4393347a967309077d1c8589377cae5240612028d1cc68f1fc931112fa7675a0d52f5)
(k 7 12 0x16443936897aaac44d2742d661ea8ea4d52273130ef28ebf7a939494a4a3b137fca42fd364250f11559d42fca928efb898a0aa5d62acb30b32fd2242cfb417f8871f42ae4e914448997e51c76029912f9183aa6e261d48f49880a269b1093587aa128e9ae764ca8c84932935f885ce497c24a90f63acec35c5c87a029959859c8428288a1d26bf2023ee728e885a4ef540683130fa43a8d56a5))
(br 136
(br 122
(k 7 9 0x8323e3bcbf85a4c549392a5dec31f6314a995a16b309b498fb4192b3eca925244952ef6192b42d667b095bae664189590e3ac2d262169317e97a94b159858bbd868f08ea6c8ebbe367d8cf21cab2fe16a3)
(br 132
(k 6 7 0x326469b1665fc2c8d9d71f14628e1625a21e72aacde06ef147325ee51d3326ea3bdd1e26c61ca4632ac77a1d46fb)
(k 7 11 0x48d033ac528a5758eb8ec7ca293918737b6a3afb11d8d851d471d7dbbc4764615664a6cef17e778ef4ad5e4ad371d81851ccc1368f5f89b51c7499bfdf64aca594b47946fb1464ad1f27156479469b0953daa425f4f5150e558834cbbd8623ef9047cadf68fb2420d7e598b12cd1f2714a2bd9255a6cb691fa28834c91f12a7bbecf64745f47aa5d701)))
(br 141
(br 81
(k 7 13 0x9a96252a3a6491949df2af09caadf31f1191c54a15ef9424f5588f530e3e8f0f94f9225284faae2623d861ad190afce5f27157bec3e54a4c838a7651e26f94f9138e86b49d13232af29592bf089c754a1f65fa047b64a6c26c24df2af9c9494e45094b09136a495789be63aef)
(k 7 10 0x4d9d58729282a512661ac4c90fb3bc1ad26325371357835c4c45becef58be44588ebe55625c8b0baab3dcb17d9132c5de2ac49d1386a4d7e990f558895ac45898dd617ec917e2fe06a54d8a511d5fa6c7b92b58bac475ea869f2af499093d49527242592192f98fa56192637dac5868f))
(br 146
(br 81
(k 6 10 0x42c85bbcf50af59a6444cef5798620e123bd0b7aac477885bd501a0a942fc1ed5e1ad7e9b81b2440e7651e261931393864c0c52993134d9230ab9cc4ddef9)
(k 7 12 0x2acef18621b1355a0c819d63155755afc43d0ba0a5249e0213b44e8f190eb97c9df2b32127a8b3758ef618c33acaf4c8c32fc3adee3ac935facdf225e4257eeb30d9220624e35a12c3649f32f0c542d1959bdc859034d901276f959afd4a3d495a1303085c9d3b52acc48d16a58f595b0d628f))
(br 151
(k 7 11 0x4ac62c4cef1fe80893c051e77b0c47d5b4ae024197eeb23240d3b3fd132270fa089dbfe521d693c4c87c65f23ac899d7532260de5d75c9e02b313223c9b202ef619013be063e4ef1662657e28f293d4a3be5de8b4ec409924eccf52a6e26a3)
(k 7 12 0x11f057d6df2205663e433cfab1294e23e5571315648855a055e2ad4a2448730cc6fb10191a064062657c1f56252965f71916614af57d84ed5e559ac67ace270b1f26190344cfb648cf11f3ee2e67b0d4a9b2267a889c266a2ae3a4c850c4cfb226ab7c85b4fb130a13391341c2562ef)))))))
(br 98
(br 142
(k 6 9 0x1051665584a9ed531110559896cbc3ee370554a64136a1319568293926522b7152153135587ca0b135982beaaab15657a541614ccb4af5ba4455837a47495851b4caa5f6e9)
(br 134
(k 6 8 0xf920623d627cc6c7d8b32ad4a40cb33ec6d948fb10b137cadc3ac835889b5b89b40475a0d661069b46d52216b344c8dbac8dbec5bca52299)
(br 150
(k 6 9 0x99226a54d45bbd42462615e5ba45f63edea1522cd22fb9aba45290398c441369989a361533188824cd2af12e49ac4498faa9206898fb2632b16f1359a45d305)
(k 7 9 0x82c6c43df2254a10cea52460ab709b06924d2a54abc24e19e26b340a460ae91363e5d63dd661f64e626f907ba6e0624567055b844d3ef91fe4ac4fa6627058d88995f033ec1134fac5f73516257956f91277d8914c60643c54891578a95588b46d3f5d89c15d27d))))
(br 82
(br 134
(br 101
(k 6 8 0x1ef0f24a54c04146f7878852a602214a93a95c8c90b2dc7bc6496a3624deea9a08509d5192ddf26d1ee3e52699)
(br 141
(k 6 10 0x9ba6c47b0c1c537479367da8c30ca37d875a4c9d952a330c648eaaf47ac44da0626d465045f26e9b61bdc818994952624a9f24ac951afc27df24dc4289338d1c5fa449fa099313)
(k 7 10 0x30c9bc0c12e8313081986af4b4f7a0bec4ee064de1622d0916e85abc85a2e56e76f77d826d933b10b2155e1ac7bc7cdb414d626a30ea4053222d9e406564052b6189d932b3166b720264a6e0633d3b2dc2d93626d169989cbc1329b42c89adc4b1124d91385a8e822070b6485bc8c93bac5bc4df325)))
(br 142
(br 136
(k 6 9 0x81bbc5f946fb19e908779f7094a86590b7d9deab33d46611366584cb0dde32442cea55c252a24c4d88b77b3d466d1365991e90867a3c8951855a244d966755f9014c484c7c67a3c3a8c33fbed2aa9)
(br 101
(k 6 10 0x9121254859917274c8bf41513859d47d8ef2dc55c9d222acc23ed3b45c4ccf639aad52039ced5285c5c992ad46890f5416164148daac8da65de2649cbd44a947090952cc93a368f2ec155293)
(k 7 11 0x1131f67aaa47a95267a6c5988b2cc9b678136cf91a0701112414cf4dc4c40d138288b6788b4cbbd472f202848849f25d8293228c7cc4c156f589946fb9cadc5f881987059584dccf61c14bf17ea37d8559494499ea377855bec1deab4499ea319e7da66271b)))
(br 150
(br 136
(k 6 9 0x2023e5df551d67cc945f8c37d8f733cbf13638b25664d2023ae723bca7bedf2649b4598897da4e43e62a9196649de53c4dd4f99a7df709)
(br 101
(k 6 11 0x1669101f353439c4da3e4829650a2ad23012728088515301a086b21cbf3dcfb276a37ca244e5ea49cef1573580880aa60a3adf29313e4e5191ea9dbe50a22c80a1cda0fa42c1552b1)
(k 7 10 0x1ac44dea7cbdcb111e40d3640d664d49d9ac80ac5f64d4a7cec33cab9ac042ae82f589a8c40426602ef618ef8191f17e4d96701758679370f1eac919e5b88b26d330189cbc44cbf23cb38490b055ade731309949dd701a082269b2830b42bd44891f09648eb156ef2fc919868190351a6c6192775a3c4ee325b8eb93acdf3252765260a27cc923e7d97eeb4ec26e2e3bcbf55bd5f31b)))
(br 62
(k 7 10 0x1532f0a965cd44c8b3132c328d5222cf76589593ea91ee8993f198dc148d832e035597a72f9044e33059592b44e1e2127c953373d44dd4982cac2dd4628d52233053e50a9f8d846cf754c145b9def9425975d)
(k 7 11 0x51c82cac6196643c8cb2546213050ea87be59644d2b46487be5332f137828214997ccdc65bd68e4dd49958919ee8f12651afd931b0284eb477cc9424d337a96623e9b216cb216ef19677a3ea9878a49964aa0aa9958a91531f2cc6789554bed9311)))))
(br 74
(br 130
(br 142
(k 7 10 0xcf24c2a5f71b0c344cea47e121fc9323e7dc24618fe49aa4bab71565b88fc24a949b2c46e16548b70c37daa4fe2bc9b32d1b236a949a64579135b8a92260babdcdd4b7dadd862bcab30d9e2bc89913579b48daa526e9)
(br 150
(k 6 12 0x67a031312621e992a62684b2c27e271b256938a9988fb84c44163097d87d93677c260613e6192667abcb724eb12a467a465633e1ee9)
(br 62
(k 7 10 0x26656c328e87c4c7b899a7e12cb13e0ff093fcc37d8a49099aa7e2624cc31293f92667c4e571b0779370307f84bec57a3713a3a1ee910f2324ccad8622d0928c99898f70a34fc25960ba911269385d618cb89cac32c99898854993b2dd469f8d846d5e84d1c24c58a2e26618619fc89986cf24d5f2b43dd35d)
(k 6 9 0x4248198630d135187fc65096590f4ccbc9585d48c6c7d9014ad863bd1f266fb7fa4e84c4430d6e30d9e1f68330ccb58834c4c65a0d26e9))))
(k 7 11 0x4ad565d15624d6e549d411e7dc455228cc35bb24749f47496246ca928c8586b89986b73a5932d1861931b5191330c24d3b2ae26619756e2dc44aaca9658893243a8a155aa6221863249dcb626b72a5d31d))
(br 62
(k 7 11 0xef7c8f91df1b21677ce63aa30ea237291f62bd1b89947398e83bd471b08dc765255c4df2b70b77c889ade3ae90285d2758eaa45492b44d665189f8d89f13e611f2852a5963eccb0fb4ecc2b72a5d2b1)
(k 7 11 0xa93e42fcfe858f728d6e1ef1154b2421689abc89adc26cb78995b44d2585acc4bd1b49aa59242c648fb7ca52b7044cb351b268216727545f216689b26525d58cb418689a856e16727236b77c895851a0d97292364a56ef911b4eea244d2b94ba5630d)))))))
(br 122
(br 78
(br 136
(br 117
(k 7 12 0x959d48f25e95a66cb10e4bd1f7b9ec51e824cd1f136cf11b299587ba66fb17254c7cf622f333dd296592b15f95a87331433f97f2914789b3de7212024bd1347cea0f2811e76509b3c9337c97275a1840692790eab93e66a3e44193e4a53379ae51a166235728517e58a3c234755cb2e4e2148f0be468eacb1f68f9ed534510628689cd52547c32d2e1ed53334f91350de709)
(br 132
(k 6 9 0x11f2d27ba66cb19e4e54665c4c44e6694a3f1b129a391f12e54ccd3e3de72fb15628e7e196752ad6628d9f0b1276787dcfccf949434dd2724f3f858a2cdc32cab439874353e66f3)
(br 144
(k 7 11 0xf6658eaab1e6b10cb7b8a90fb799fc2c9523cd12ab998bf1dca9314ef1e67fbba94899e61565d144559d479a5697a365244dee8facc59894d0cef6187b2ccc310ea37d8a1a4e4addf292873379cfc2969b28651aae260a54d85c9eddec30831ed8ab3958ef1df2b798af21c9b2acc30aa6199c2cca22e6867b3cdf6cf)
(k 7 9 0x65ccc589eeb310a3d8ea879eea510a3dcf679cfc33d33799336584d98a44d0f46acc898757db3dee4a53313e4dde73f0fb4dd1399be637452263a889da54a28e7e26f331571f7c859aac55a1c65cbc9991b8f99e50e16a3879772cc4a5f73f07b7db3def39))))
(br 116
(k 7 13 0xb38984ba72ab8d8ab1ee93accea12e9c99eab2721e695c34ff44e42b346ca411a629accb26e720ab89a6ccb87a7e11aab21ec5598fb44c236270f67c74435e625b0f49d660f392a5b0f4259eb116647467cbd360cf1d55849d9e62acde63cc45d26af09f5195179ac44a51fa592e43cff05f26d1b1f9caae36f9)
(br 121
(br 124
(k 6 8 0x10d26f1704f9c44fa168b131513161a17f29156c589c6c33c97b15664b5de15167cd462ce6270f25a49e4a4951349d9e1745f9b444e7293a0e522868f3ec58bbe6709)
(br 82
(k 6 9 0x1354b51d19e3bcfb998469df2f5c8cb4053354c84809138d91311662a16b332e1f3924a8099e4b496c94da25a92d6421c6b6587b1adde7d9255fcd66709)
(br 88
(k 6 8 0x10d75d044990da38b9a082ed0c67bbca9acc8433ceb388b392c24869095982ec259e22ecb28295974a39262ec35d729)
(k 7 11 0x10b2e59f391524bd66152eb113909d693acd2617eeb55ca443d01ac91b1671d9c85fbae5244ceb2fc92acc5f92759ca6128122652d2f19f1387889b3e423bcbf0eb89c2c1473959b3e12172cf16699a162e59f398e8a3c342cd9f1309789c6c5f8bf8692f33c54afe26eb10e3d91e3bd5619f13106778ef3591f2f5c88f28d665fc26528d))))
(br 101
(k 7 11 0x13912f2a5d64bd6655ca443d095592742d668112e7589cbdd668e889a5c7f9454bdeeb3226599525fbae528d28a4065a3fe42848b94bc5ca17258784fc4c51d062e6824ae530d4244d496cbe270175ac4485529c8f744e1242e828e92d13584c044065a848235670f9cbdee21092a602eb979171398d90b45e129321e438bf4262ea31ee4690f85aceb643c548ff9cc4c2fe130b0a95f8a387ccd56a5)
(br 81
(k 7 11 0x10143c3e4cf87c4c80a1e166528a555855a133567c3d1d898479de4d8cf59c3c5296293c26172510f55a7e67819e6b0b598c308389986cf13b4a4cf8990f33e16b3468558ab46c4c33c46aae270f7c89d89b6795713156fb037acd9e55c2d4b391299f91a5893744cbf23f3f2131721e8e90b47e72ab529133bc55ce4319350ef9ace5571f1f68f9518e88f9deab9cca5f31b)
(k 6 8 0x8bbdc87b0c59c2c3e4a580a12eb05898dd6256eb498a53e49490f7cac58626c5898c3ae527ca4c2e3399a8fb44e5210f47ac5137cb0d0b1b))))))
(br 150
(br 66
(br 88
(br 116
(k 5 7 0xb395c342cccf64c4c3ccc944889bcd2e3247dbcdf31b22644de64ed2b599970f)
(k 7 11 0x18689a167dadc618c9898a32ce17252161d70d45d063acf94f875c4d0b8085ca9498a24a39437ba16b33e61ecb0a3146cb8787dda4eb27632e17311f665be53e50d1f2fd134ad931b1264c551126b35489316e21689da4ba89a0887adcc521a89a1ea921e75c2eb2256a0c2d01649133ed4346c24e1686a26eb9487dc6c65c3df2f3))
(br 98
(k 2 3 0x4a5668d)
(br 128
(k 5 9 0x67ae45bca4226b732d7254c14f90b789a16759e6c91963ad1342ccb43935678cb829e6a5)
(br 68
(k 6 11 0x46d0f23e30cb3878eb1464d96675c7c579665186b5bbdc51936cf8981ad46b72cc7ba264a53744d5b51abe16c91173ce1628cf3679392564f8c32cccb87d648bd0485b25eea5)
(k 7 10 0x135325053e49cc2c1535952a0a135599d71342d92f7192798b374b3c416361e682a4e1642d05035c4d0b64acc32d0e46ccb8ba0a44d1b64a95ee216c922679a959f510a928c5b992b33adee2dc75abc89acc85996758f98dae430d0559aa526192af2e59f29)))))
(br 84
(br 116
(k 6 9 0x4d4930fb32d12f741443d2a2267d996893e88bcac598892cd970f4688327c9711ab39a823d1a972ce0ab1)
(k 7 11 0x62c144aac43eb2498a42a518a3146198a975892f46cf364861cbc58c6c41562cb202f3529c418679a559246880bcd4a2a280a9485a528d49852bcd8a216b71865193f1b32c5995952bcd63610899471d85859b2dee0b751a240da33ade269311342d66f79492922651c2c4191e598faf764851a2489a3a1fc43d4689acc2d0111379b141473bac8cb9abdd4b39))
(br 72
(k 7 10 0x3ccb32167badc8e901829564a5055b8a33cc7d956e967842d46b91e6b764a547b8f328d9e5842dca364ce61642c64bdccfa88659d2b32ac59a8e528d0cb2ddee6782fde6c94e61627264c2c9cbdc79b3ea228c79acc42dde798ef65aac518e689a167badd122cca32dc858893e556cb212829498e9f2f380a940bfa4a72a57988ea0ab3748f73a474c156ec5)
(k 7 11 0x216b724e4bb2c938e2f33a47991214679c9479ba5628d129448f332ceb0f374a5d629505b9e62dca39cca51a3cd053252a4e501529b41e63ddd23dc44c2d46b3196b9468389d3351d31d1ee1ed263cce9678f380c141ec8925ccf51b252a216732827cc9c5064e7c9c492842d1e59b254649c55a4f0f6590b41438a4af979a35620714e482ba5568d12679ac58a79))))
(br 132
(br 70
(br 134
(k 5 9 0xb10cf43e263dc89c7c33e27299ca36a323e7b9133ee52b70899b4b19491367bcc67962e9)
(k 7 11 0x163110bf528a558966f3166e91f685adc4ce163eceb1d69fc2e223edd233d0b799cc43cb789a363bc94c4de653d1327f1f4ce2274a5c948f346c7bbeca4a7e59c2c3dbae223ed1f74aa47d8cf3ec889e6eb99850de729444759672585847ccc74b3c899f688ca52e226cf42c2ac7badc6786b23d26a336ca67208f75c447bba5536d))
(k 7 11 0x2ddee751ef050619d71f88b244e636227391e682c942267f7989cc4ceb1185885a8c97c443bde72567865c448fce42de8e50d0b87c95eea520a3ccf924e85c16c22c42c5968dcd4ba22623f138599e32deea519e7bb267212767ac5d27d1427c83edeeb719ef36487599e7119ee9588711ef39276978cf3de735d0f79c9b54b0d))
(br 144
(br 70
(k 7 11 0x11d67aac7b99eb923a47556c511179ac47b889a0a5cbcce96798a18a973accf19e518935b99619e5574ace529125675a363ad963acb728c88ba63e1464ad1b3ed6e3ad97115892928c94b2c27f397d9d61d68343d97112262cdf66591b3eccb88ba5eea91de3be524c45c8c2a8a94899f64a50595acc9aa525b622eb7b89aa0a94accb96792b3cc3b9663dd06a912eb9588b722274acd8a85)
(br 142
(k 5 8 0x9512a52c041567b28e227494acf0b35b89115649aa5d2c5)
(br 134
(k 7 12 0x3dc949ee0794dae59e166f71f679b3e0a8516e79875bdc598a1a6d72cf88889adc5baa4508f75b9133cceb49a16527515230cb31662cd970f0cf7da2665a7c4aca1bec4a686eb88859cacfb5b8eb65a0c1fc5cadca9a388b94bcd0ab107d9d4679663ecb33aa16223ecb32c459ca4915bb146291b8f83a90f11415ee489053cd1f2224ae0acf14246ccb82bdd0aa5)
(k 6 7 0x21e893144293b898cb87bdd01196799522dccb0a39dc6ca3a02f342ac4659e60cb7baa54a3cd6705))))
(br 84
(br 142
(k 6 8 0x87a37314045288d9d6953ac44e90415970b3163675d443ae2644ceb8f88f3cd130ef4694aa38598b39)
(br 134
(k 7 10 0x2c4c5135445123ccbf41444a8e161e665cc5621e71162c6c85a3e4e66a32d620b12fe7ef39481eceb1f2270b11fa2ac622eb1928891b32d0510a2159616665a35d33511b29a8857ebb1110a3ac7b888eb94a349da6a88a94478755b8a551b2672f7)
(k 7 11 0x7b8858590b9cb2505043a948992a75858eb808324ea52ce45289520ccb3acc5ef1107b8e9589930f0ab3ce36588f364c2e6243c799970b4066a829f43a51158a1642c58a7311758215970b10b292668fc443ae222273994db63614649c6c59ca4e90cb3eceb88ce5ee8d)))
(br 156
(br 66
(k 7 10 0x3dd0b3143a8757b98b1121689859c4c59c2dee8dca419e2ddee750eab9888cf236c57c851c6ccf07dade22f71377bc2d9246c87a26cf14689c2c42d1144d4242d92f752d7433d7262875b3c8d96644cf35bb15f22ccb71ee3c8cf3ac75a369357ae4445d6222f759888bdd6ea13a82ce52f719e1667599f297bae47b966c546851c6c57c2ccf0ea448b330c3fc4d4246bdd4b0d)
(k 6 11 0x18aa51927d1d67b82cdef2985895a26cf3161e8d06489aaadf31b3ae3e3ae16166c92528d0b7a0a6aa57b88d2958b0d2163a4f362889a8cf3679130a551c2c29626c58d92f2166299e65c4dd71d))
(k 5 8 0x79b3c234cb94846ca58b1b06596e33d462268559ca51a3261af7)))))))
(br 130
(br 132
(br 86
(br 103
(k 7 9 0x77bcc266e955c4c4766e3ce66fb14623e3647d132ce1613f1346d572711b2ae2620df628c88bee9e9729e898ab779f7032a2545f64a5de3bd4610efb618898e41ec5b1ca35662271146c7d9298d95189975360fb43b0cb323689a6ceaa9)
(k 7 8 0x819ec44de6226f393a06a514a2a56610ef32cc4db2cda75186798c30c247cea7b1f6b354892a6c9bacc98bee06f71863ee0608fa3c0d6627c4786b46a8c3cd13b7a2cc220c52a2c4390659c0c96c9cda1ace93ed1f1de3a62625b117dd3d2eb1))
(br 70
(br 103
(k 6 9 0xef40d1305d8f9f689c6c8da162ce0609159c2c4f9231323b0351c94598e244cfb2e47daa4ba10252ac429546294da40d22b392bcc4cd37309663cd1b07755c4c2ad42a88eafb5494743c40bcd62e9)
(k 7 11 0xf320640d67250f925cb379c4c494e9ada260f92ea449f8dc7c8f8549ec7da260e6ef44d26a50e2b3798b71ec7989149851d3b79afcc2a50eab392c2c81816e3dd1e629fbee22039d1d670b40e4a10b14a6b1ee4abf24ab379bdc2dce959836c9427efb59c4459ba50644451967253a61e25253d478994f51d334fdf711216ae8b3186399b6db2525a4b85f9f673a3ba5e6b1))
(k 7 11 0x5b9262dd113a5632d1ee46cf3498e91f674bcd633f0a92dcea0eaa97b90323e98aa5267b0f30f37dba65a9705d12647cb151a7e36658cf2930b3dde624e4fe3f110b342e8e87859b3c1fe6e9dbdca38bf9dc2de7253682a5962cc92b2e1e1c51144c85c95e6b196854b2c27e9dbbc9dbede64ed4924d96184599d64b0b23646c1851e48c95462cc85bbcfb79b3e3aa5)))
(br 144
(br 82
(br 84
(k 7 10 0x4d87b26ddf0318647d013dd672b1f64cd1f95c440cf4dc366e26e563ddf60b961c363f1b0b1404f75f8752c495b3c93a57013dd660ff0142c59b3df62025d11d8582ec76027377bcc4d88ed4496c052623446a4d62cb)
(k 7 10 0x8dc7c8cbdccf404b721a80901a4a32f31f62aca324d7e3dd0b216935991b40cfb25eb362a6419f378d9e6658f38092b2a2f31e661236799969340486ac63230cf31664da4c23679afe16750f386c053242ccf216f71eef321a6111b858937b9d4959964adee0cb79bdd47af92b3ce66b11e62ccfb27f0b3ce1a96c057285))
(br 98
(k 6 9 0x4755226d034be623ed2e206ff12785a06914447b8910ce9b81cbd66992622069b4b93125d2224a9b09e818750b28d92a4566b7)
(k 7 14 0x7524c61cb480c748582c50af37b87996e7f24cb1968f38ecc458a5c256fb8891f519e63bcf38eb3c5c842dde935484d9723ecef2fcb9798b924d970b25640d0b928b72e4a96592b2fccb79bdc20d9679ac6621863cd72b14b92b47c16e993a8b9799970b1f6858852a525959e6f712f4c96e43c852a5962572f256b73cd8616e9799679a1572b15984db0c92a36a3122618a92cc599de935cbcd9e8d)))
(br 84
(br 141
(k 7 10 0x47c9b0c38fa4cb11363fd1d49b145889b62a5c27ea2434ea26e65c351f8588fd45ee1dc47a8c21b2747a4c1f50f51926cb58847cf64b91d4b50d4caac89a6c9ba3e89a4d8aa50b94991d5185ca4e568f84a65654486d155ac32571d4d8ab26ca29623a88d214ad948ada8b0df611aab1d29328c748ea4b4ad62a522142e93eada8a6e26cf)
(br 123
(k 6 9 0x25680a9495895a3280a62a565cbc2b606262a56584065ac34c5f71112d254cb988679672b5c986f3)
(k 7 12 0x2cd1132d0b0e955911619e665889bcd113a56630cb344489bcca892f4465acb52ac459a222cdd212d77a94b379b1405d56a6e261672b8885592f4b537137491379b3c4ae62598799dc832a296a547488f46a5ca3acc889514b50d25b2b79a95622a2a52ce1610d52bcce90525dea57983d93731888b31373174cb58a3bd2b1de2cd2d95bcc2bd5a44cfb28f2b96c459f03)))
(br 150
(br 66
(br 88
(k 6 10 0x9915ae91d2598e9679f4af11b4ae1e13244cfb949f2b779867967290fe46ba4f92dd5ac31963eccb7c91b3ed2e26a88b0d9e59ae45b85bb0ccb5693187a022cd1f32c65d5df2a5)
(k 7 11 0x3ed1f948c37cab47c966b908fbe6a2a54049894a2948fbe45c8f3a8cc5ee809fc196b9989d247df21e6a5a88913ce5280a4c1ae2646df67494a262f93a426e62749317c9347cc042ce4e8986961ca55a494599f64dc4494c6d72cf))
(br 72
(k 7 10 0x46846b0c2cd1b03568f952bdc5b8b74a9030f961a06f7568bf44d1f4054a7f2520f385afc79acd0152a4c23e36928b3799d23dc8da5c55967272562ce267d92977c0d5acf1e63a55e236fb11614a8b93bcc4dc0d5a3ec9894af314a26e63035b913103234f244d034cc9453e4e4ae06f32562269381ba566c5)
(k 7 10 0x2ce167b99eb90fa11f0f222f361972b1098a4e1616f317b8af2e4978091b3cc5ca031112757ba59e950b330c2cd1b037b861a06f7404fe2cc971ee2ce0693b0c47cfb4bae5621864dbdc4a8c34693c4da5c959138dc9c4ad1346a16445df0367ab42dc4b99eab19e21d2ead06b22e5e79ace2646ce913243dd2b316625e264c606b711b4b93181ab53633d5ec5)))
(k 6 9 0x86a963f1b1670125689877ab606799d24745591a5291c3a63a46a7c1c94a5448f9f72923ab636cf04ae32f31f71b468850ea991e6464b74ca961a19f1b256184cf8cbcc9491b8cc0d5af7)))))
(br 134
(br 98
(br 121
(br 117
(k 7 10 0x19eb14ac3e5ee2968714af75488d1269ca1457e565142ed466ea958a3c9ca5a45d2b9f8429533f0774c8f9469e6961521e65a8f58895a2e8f7bacc9c99f13042a64a596837a64ab0ee55a953a28ab12949488f20ed21eea2aa3373ba6552bf)
(k 6 10 0x22cab2a4589522a566f711a4c88d43d662cd0f2265fc6e3a912b22fcf78c91d566724bcf711981afc156499c5f24ca73134e88712d59ac48dafc4ed1e5f87b59bdc59c4d52a5))
(br 117
(k 7 12 0x2ccaf122a508997e9d558554743de8e95941809fe850be52a7424cf25f9217fa4566990a93a91a2a53255962528bf9192633c15645afcf9a38932fe3a9989c6c275327c87cc4e36041a1d329d26a52a332d020c7f89c7532a9a182466a1e6b28d11d549229905992d1af905991e4b42ac489a9672ad)
(br 129
(k 7 10 0x1524e85bc4d314d95e2268d226b72265fa65232904699f135688d2428991359a456e1669b2a49d1362fe462fc7959a45331d06b25b131fe98bdc0eaa94cafd360eab31064e91349b3d5f1108ca644ca744caa426627398e8b70b348a66b2272a2a5aa928a9ca7622a5)
(br 125
(k 6 8 0x14b3927214b397badc0a7b3d5b2d89820e56ff29f13476431115e4d8cf28e9b918f733d5b0cf4dd1e271b)
(k 7 11 0x809624ae5eb30992a5361362967297ab424566b78085696f397cc4c136992956e256b34bcb728224cb385a27117fc8410b134dc6c929fe19f25398549f267c442631154a644459e529f2ad1113e50ab789852cc45b8929ed32ff2222b539528a3c85ff0b1364388724426d0a45c453222c54a1d5a11142a6c8b5bc4d66f7)))))
(br 82
(br 123
(br 84
(br 154
(k 5 8 0x44c3ad134984da15871b1f630d3b8d85721e26a327628c93afb2ca883dacc49b2ebef3)
(br 136
(k 6 8 0x11332de73113f7985f44d932112f46d3a1d4c9368cb44eba2023a9b70b390fba78f332e6219e7721c4d9fe272d)
(k 7 11 0x9dcb44ed2f4ccc43b96647ce432c7113a999084ea665a1e697d743cd132d1e665a7428ccb5883dbcc79b2d3a6d9c93923628ccb9ccec2fccb90a32f311e599364ecf365cbf0b591f689a761f6c32cd6e256b326e5e30ca324c1d4a29b8d88f274405328ba4c599267565d044b519658c3256b326c3aa76cb97895a2646597310771ed661cc7b5f92f65c849da26258f665cb5e765)))
(br 66
(br 156
(k 7 14 0x7d9fc4c9730b132b704d96e752c9033acfb32c3aaccc3af89b1fcb74c96c85881d7c994d96e3f8c39a844eb30b1e6b72273537cb479abe4c93537c6485a229a88915f3aacc4db0c3a912b7a09414d632511667987f2dcd63ece62b47305f3aacc44cae2fb0d36a12a23cd622e475c453516679be6be8d)
(k 7 11 0x1325c879a35f22868da449aa56f38cd144eccf21e79ae51a19e27ebe798f34cd6542276afa24b9122284ea99a0848a644bc5fcaeb2f38cc842449f44856ac4990a345d224fa26b225e8da830f28288c0461946ad5c94346d2f446323ac49b2c75accc37c899162448b74cd642fc9a4e9631915b50c75a356624cb165be5e72d))
(br 78
(k 7 11 0x256b330c44d266184b16c6b1ed66f32168cb2c3ce4a50d199089b24a226c988a3488c668a611131fecb4989dc6c8ba76fb42c4693713519132168c91acb7983d8d7430a29b42c79c64489e68d59851bec22de6b326d873924a79859a64f3bb88f2cd9f03)
(br 72
(k 7 11 0x3cccb0cb4987cbccd72d06b618799aceb5986b24d973924a908f90a3899f646596465e76fa2846a16649f26d9c9843ad0b9296e2fde64e499659cc25e874ec5f966f325859b248d3d8ad071acbccd703)
(k 7 10 0x75c943ab2cf33993b4be0628c9db2c3ed467989322c9b65d7c5192547abcc215d40d5b4325af31962cccb79a072f1d689a764ec2de5ba1cbde64ee07252767d8f316f1316ecb7c8933248d11e7f19656a6cb7acce4db09)))))
(br 128
(br 132
(k 6 11 0x3cccb26aa32c4819461d51d495357993550d965b944819251f6712a54644d5a17e899fc8eaa5e650d2726a9caa596650cb3cc48ab5399acb45493633ce24d51340c7d8614dd0d5a13703929e6c9)
(br 144
(k 5 8 0xa927e458994e899146799969d32d642e855275331d19e928598554daa5321134caa5e6c9)
(br 150
(k 6 9 0x65ac52f1369795b4d673130a96485492f4dd3c97c4e8229f232728511e21cbe5baa62303132264f37c8f91e64cc4c4c99679afd222265fc44cb22d253e50aeb)
(k 7 10 0x264cb3cc79aa492c3c0bf5c9474192c0c2c656085265172f89892a2279ae493a64266264ade688aa5d62822b5258ed444bd52af1e65064a889115492717e7f222a94c9929d81d1428d3a10e58accc39582ad329d2bc8b899132168892b4bd13a0a741ae82558caaf818a0a166d2a457a142bd0ab111657c4dd739))))
(br 103
(k 7 13 0x226ad21225685a872188861ac413242ce68f138dbec28c61cad1e4451b7d85691eb10c94cc8492a8c2a6572f5992f25b4313256a3651d1c518a38ed462703058cae72095ac6364ae068f3ec4ad0b81acd3a0a38d9d68f3ec21e5687acd520adc64dab3162fb8481bc774e88d42d0a1bc872167d9dd52b39082665a8da1459a75090933b8874250f59aa626f3)
(br 133
(k 7 11 0x9bafc2c6722b2b32c5132fde6eb0ff88847a44f3ac89d166af5183aa3cb35892d25b1126f1b2a244492d665af35fc0c1ee225b8195fe7b28ccb43859adca332e76274751135ba7217f599299691558a9206893244951332d2691192548759fe22e2741429d42ae65bfd562fc48ace069d4c82157f470a92149d1fd7e0e64297cb99fa649fc75e721)
(br 143
(k 7 12 0x48b2c36ab51d2261218888cd152165a75d648ceb097a4e3acb84bfc11348bac24cc344cea4c9231b089aae369d9c91b0cb2fd22eb968cb2872d1562ad1a19651d74c24ece644e4f25055a8e367599632cb789ce612f9)
(k 7 10 0x3ad1b272fb40c7dc2410aad5988d0d7032129cbed461f2852a5973b0cb4e8cb2cd0a10947b0cfe40d095b8c32cccb549d4a290fa888ca14a996843e5a2fe3695a144b9262566b4688b1acfe9d2422568da4eb288aa6be465512332d16e21e7717d1a3fce43f8eea912e4991611b133fc24daf3))))))
(br 78
(br 58
(br 132
(k 7 10 0x24a91bcc91b2ce915a495e6c90f71c48fa294349c7ba3c50deef392be41e6cf979d31d123819555687f1d69c8eb81d0c162712b50655566a9798b32869348d972919646ccb19ef397855966679c4cb2a2ad898899664bc3dd0d86ad083548c33ad66f332def35)
(br 162
(k 7 10 0x32586f30b959c0cf92361fde665bac75c7c475e6818f31331d90890beceb173038892f1d64291124d33137c88dc4cf374b3c25f1332e1e446064951d4d4f923e5556993c45d7010f37c859ae4eb88824e36f915e568e95988d33d73114d84bd1b499fef9083679f23db242cd5e2cccb5c8b33e4cf4d9d711a1867b2430d138dbe66af7)
(br 144
(k 7 12 0x598a92a8a1926b3282a1859a3493a3baccf5c9032cc50d52eb47442d233aca3b3e06b93dc4491849ae59e147556871146dd6217410a1a17035cc44578f7475867fa4f2f59a648195625267c4d1d2529159ba45052959923156b333e2610b4cd0440d73110fe2657f2975901172cf42e3af3)
(br 156
(k 7 11 0x113226f31366187d89be425651d5b89acca3ab6cb7f88dc4df22e51d26b13226cf79c3c808e944c2e68e7fe16528591367c0c33d72049c4cff59a441fe8d5984dace82b9928b31fe618b33cccb899f4234c359a466af7)
(k 7 8 0x80afc8792f8d92f7bd0465913798cb3cdd6256b33adef2924a4a59623aa9799251fecb1fee91228e972f3879133ad354742fd139abe6360eb48d734117e89c7448c89bae4a2e4c317eeb798ff1669174ca60751)))))
(br 66
(br 70
(k 7 11 0x32ca3196ff1669b13e12194b2ca19ee162f9162992a68f11419114a454954889f34579bac3fcf7878ff286f74189aa224d43d9d74794db49aa234579b0c498485d681ca4759f2f733d060f6c30f797acccb87842e06879297bacc5990649b3c7baa2f912e40c2fbdd6624c83679114a5d72b12997911909ede6b9)
(br 88
(k 7 12 0x19eaf152c311996bac65859a268d8a91ef19659e65f758eb578ff61d1493a160ff5999f2f1fe2a52975b2c81ba44b4a9898a9465d6f3b287facccf3ac8daa444cfb9ca36f99a9f485841c64631fcba4647d9967598ccf20675ab43dd218cbceca43c96bae6ab9)
(k 7 11 0x4f88367abc59867a0c9f57952eb0cf419e6c307967ae4899d6598ad618c31353e90fa2b3c5d5794519e80a1e7997572f9155505fe0ee59c2e222bcc30a9a0a52eb15e618b32a5d7590ee3f87bc647f41ae4ba1662cd527d02aa0ccb13b90a8af354bac33cf72a506c32bc1270325ecf3dd061ef1979ae6ca99)))
(br 146
(br 129
(k 6 10 0x1363fc5c9229346ca44c93646bdc484ad7fc2c4a53685c8c1ff294687f2fc89ca45fc2d32eb276898a8a0c1ed72b310e1748d5c9628f958871065893264abc20c7b8892664ae686cf)
(br 147
(k 5 8 0x30c2e5624cacc1968d2c49959bfc2e6224cbac51c61c7e3618659ab45fa3dd6f9)
(br 156
(k 7 9 0x44c85992a3172f31eec30f76191d162c32e5e73f1fe3fe1611e41ae5624a49099674bfc949099abdd1ab325244cc39a89ab0c1ed1a1ec8364ae5e6cf024456a6e863cca39abde262bc47b0c55a6e36f9)
(k 7 10 0x11319ef308dbe686c31561ef2b1f291598598f6b97987b19ef33dd868d1ef0b11a8785cbcd0b908b144ccb1623266a46bce123e423d668d75855be4c923b0b1f244c899e709438ab758f93ac3acf33daac23dd6b32aa36ba6121e10f8ea44c310b90ae5e62e51f7c9133cc488995789924c79a3572b303dacde6c37b87f2ac948b94a5e68d3e43fa527b9598f8ab24cb385a65d74b))))
(br 154
(br 50
(k 7 12 0x46458aa49199ec90f646cf3478c349d46f92321e6c354848cb312f43569e6eb23679b0df32d0c3244f37cd441871f7c9010ab7cc7e1e11ab3196ff2bc519e6c37bce48d9961ee8d196b1388a34047d9e665bde7211367b245999e1fd8643ac55b09)
(br 42
(k 6 9 0x33ceb25e3ae2230ccf23eab8d83daccbf1ef4b07189a5de6f91d6618f9518a9658a8a125d798eb88a34798870fb131e661bdd5a52c3bc9d46c9)
(k 7 9 0x8da8c3dcebb087cd2cbaf30eb58b2c1d6791d65191b3acf661a2c441eec91d64be4ef9089c6d2f93c24fa2127ba0c649ecc2ad0cb589fe44d1b7d8b330c33d1ab9798890a357a2661b3c1f562244c346acdee23c30c43957133eab45049189a8c4698655bcdf339)))
(br 162
(br 50
(k 7 12 0x11119ec9202f916264a23191d64799615ecf649f27f0eb679197b92d48d277c8994442a62681ba47f98675ab42a5d6cb2122a5d64b52f4ad86f35891f3dc3ed5ecf64d94478c351857b3d922032723e44d9ea94cc74196ff8f861bcd9e4e49cbe475c45ee8d)
(k 7 12 0x1ef11156e90ff3ad118ca4e09397c8f20e22cf22240e32f7b28eb40c67aa5274663a9909b0fb40d06af2e6227491321d1f3dc41936cf5683dcf645becbf1ee834c877206830cf3da6c33d063bc9d46c908f20d1f1f2f74c85cbde228d))
(k 6 11 0x81b0c90bfc90bac2b2f3619fe75890a64a93e8f359612b119e80903619fe2332d0ab2175c4442e72908cf84b24132eb5f9d2a88bf3a6121e64cc2c1d28357b3e431d))))))
(br 132
(br 88
(k 6 9 0x22c7d95661946cf08b23e6aeb07541972970ea9287f9d44792e439966a790ea1c50e458419d52e6d)
(k 7 11 0x1d47d9e64d4d60f64bcd4eac911a11a611d5922340fe3cd7686757c8c9234751e632422de68d59913759847587b64846acceaa99abdc4be0225f454951a3a8819565228c93c95f211e41bcc4791a23c8754acc43a8c7da269b649291e48d9e61469f21cca3ccfb3db243c8c32cd520cac326c7da264d9d65530a528d1e67b854cddd2544e9899d66acf))
(br 84
(k 7 10 0x1034d90e899d421c997592f15b59c4ca2c0c28a993c8af07965a7e26eb3ac0444420ccb26e623fc899973159ca4ea0f6598c33ad068d0f6759fc989d6069a8a3566759abdc80a221464dc0592136c916654529619d68d9a8af3ac28d1ac332894a350a0879ab0c7b8f61ef354450eb311b899d27ba6ceacf)
(br 72
(k 5 8 0x103226eb07f7c933011194e4c21ec96ace524c8469ac5b91a850899867f928879ace5f2f7)
(br 66
(k 7 11 0x750eb010ea1867b0be4a626619feb33ad1a2dca8a3430e5a469fc757cbdc749720c32e672f79483ac9b7b9d6223ec51937130eac33ac9a91b2d7cb3c33e6a4388b32c3eacdfe28d7208f7c874a3d9f1b1f6f76185cd65111ee4650b45bfc1f28f3e88f5ccd5d63a49f272949d287196594f90c69751ae4599f211b1b6786d3e4cf51b0c1727f466ca33c65a7c8fabe679728f9a8793e4b946bae5ab1)
(k 6 10 0x40c2263ade67f19303b28eb9abdc7c9923ae6a1d6f9324d701093b24f9808ca1f264c066acf103439724d5d6b1))))))))
(br 98
(br 116
(k 7 11 0x2bc912a408d4dbe6262352254bdc122b346c8448459a451a1f281bfc8788d81846c0d22b3103889037cabd3b2522257a564448795e4459eb389822c43acdee88c4de64452711b679669c9e7137d92922657c46072d06795efb4889b2bc7c9deab4e855bfc48d3651c29d6d56fb548f90a91397ca7626ab2727facc458b348bce1e08d89aac1d656b30af67bee431d)
(br 124
(k 7 10 0x44ceb15e1668726caf1f6275d07d8990311346bae4aad113888ab09f2ad5b138d87d0ab2fe26eb21e8c9511673989a95e6206af07bbce26a51367595e26c79bad1a10330a3c9917ef352d164a2b4f315e40c266a2eb59cbc8d9d620675acd321e4579373956c4c49d3279a361e6295335181afe3a9d)
(br 142
(k 7 10 0xcf13256a4ab3132918a8a654a9d0bf889e6978ad3cea2a90979e56e2a62244c679e55a0f2cf25f234ccb42745985548d4554cbd3228a96d0c3f95e4b59f1305d4ea8a2665b2f5684cab45995a91156529234ca7444c4cafeba44c4cafea2a979bac4d8bf7592b3ac2a8f3235983ca656f21)
(br 150
(k 7 13 0x44488bec162a988c0c889622652240cf352c9c598916796e798f32b56213994a8297acc24652cf0f350d574bd66245164dc8d3215eb348c42b3e2226445bcd4b130428f255ce55a4e4ab11f91ab42fd2255ca5320f3651030aa97b296542ab4f3588993cd4aeb)
(k 6 10 0x14a2a49d75bcc3fd6622c528489e59e9b2ae2648c4ae327faccf30a533d364e5662cc8b79c4dee2a45288f58ce5d6ad07b93252a44eb569274447fa644cbac40cf38c8eb4ca953b25)))))
(br 142
(br 82
(br 128
(br 132
(k 7 10 0x91c9cb72863be5e24eef4a87d9df275197ef32061de7f922ab5b943156a922e55c9d963bc99a5a732a496c9c979335f877cce9e3bc61d6ceba1dd5e65d1561f66b798f30cb93a065d1d6658cb79a066b978f333d46ad1e63cc3ccdaa324679afce642c4a946f393877ccc51d0e0725)
(br 144
(k 6 9 0xb7172f3077aad6e2ad96274a97997444d431e6fb32cee5989199d3f19e499943f99f2d1363b966c9548ef12354acc548fe50ddef30ef3bb2d3a99)
(k 7 11 0xcb2662649d7e0bf93a64cb2265fbcea228c1fd322fde626c2656647afc4da8e4b5181a743cc91cbd3226697c468a254990ee23e4617e99659132fde75175aa44b859afe4e2642f9f3112a2f3818cb15acf06b2b6922b6322b5f2f31465fa65223cc97a643d91e23cbe5bc45532d)))
(br 132
(br 103
(k 5 7 0x23c3cd16ef1d69b206799ac359f7211e626cada06b392a3e40c9b9119fc2c44c6ddea3)
(br 143
(k 6 8 0x1264ccd6cb15a65bac2acb724639b2d1232d26951272a4732749365afc558779451719677a4a48aad124ecab1573927655c9d3aa3)
(k 7 11 0x3cccb1965f92751bec5199605d3d8d76179bbc1de234d6f3479963cccb3bd46206a332cf32ad7f25196272fb518ef14388bec77c84ea32e2e3ecef1490735b9974377c842243ba75dea30ef495464dca949d96bf5589fbbc1d66e659277d93b2ab3f77a547d93f77a8c7789d2266e92afde70b)))
(k 4 6 0x22f2d24a7d8a3778ab1ac77a8e2628e3e9d)))
(br 128
(k 7 11 0x1929725e4ac9c2b34b13f2725cf22269f64d144fa5e3cd2a0aa790cf649ac64a552f2d079a7e8a11f2cceb459783cd3f458983db3c47a64c94aaa425e9199e951d62656725a883f8f335bacb391e7d8759ecaba1b3e5a0f2751ac4e9521fd92eb12a4c92225e7b2cca354859946a964b3e8b031230a93abad861254dc0ceb6489b11e4dbad9e33cc919e654954648c558ea64a5c79bad2b09)
(br 103
(k 7 12 0x26a49672912261e675cbca3030c9ba39231b9cc4e6a44d0392a747c8ab28e9b152c37d859bce1ee91662363e1ec9b30dde30cb326c40d1e4dbae4a06959bcd1f09b4191b252064dd255563626e16ef5189b88d7d9949d1e64d83bcc293a3c9b619d5d309)
(k 6 10 0x1e69544ceb24675966a5a267511f758c924675b0cf3b38ab0f39196681325463bc75c7c919d6c9978ff3ec79c3d09749133a47d9de2ae262ae3f3524e81a5e1568da8ca3c4d039cc95f29d))))
(br 132
(br 129
(k 6 8 0x2750113659c2c59b3c679438590b0ea9b7bc445893a4ec50cea9b7bbe4a18da9187ba6d1350df2276ef6787bcdc85cec2be167bd0d6729)
(br 147
(k 6 9 0x43ac444de621665bcd623ce02a523e46cadb0cf32ad62f90ff58a164d55980acc4895646d8620235c7cef518ab20c6b8993b42d66cf)
(br 156
(k 7 10 0x4047ca74cf13347df2808f9216a567a8c75899a3ef94e8509663e4db6d1f252a459f130cb3accf294234ea42d9eb39a8b333c8d94861a7432cfe4d91a757cbdc42cab32cb3438a19de46d9e59a745b9de6d618ff0b3439b54ab1)
(br 48
(k 7 11 0x44c89aac5894acb16248d0b7bacc235223dd1352bcc4bd13292f79a8f733c89c2e2233d1364bac3a96223e80a8cf73d9012c4f75982b2a32cd1a912bc899ee9b6784dbdc679ee8d19e235ee3dd1385c44c9758cb2ccf32265195644ceb79c2c799d6cf1368994659845acc7b79bdd4b5d)
(k 6 8 0x11b3cc59c4ceb0cb779d71f0a5659861b4a5799233cd66b109d3d98623566658469d5d6f71d68f87f236263dd23599decf)))))
(br 128
(k 7 13 0x48ca533c61a3c61c7c7f90b0cf43cae4eb322220c6b32d72272b37f8b326ca1a3e59ce586f70d60d6c326c5c99f4549d1e33c94bdc52a5f2759c0c444a53252a7b84099252c64cb030a753e294c933d374335864a74cf1e6f742c7b99e88cac24ec94e896ae4993252a4449cc2cf219f2d978a5445ef434788725b2f0998cbdd661934510a7b8ab264f339192295277ccb63eeb)
(k 7 10 0x14aff3ad032448187b8d826e271b48b3c13652d0cb789859a35fe1fccf28650a3244d1b2948bdc4d9862a913489723fc8bb0c8c937137b9333de0675a74818d62459e2768549d032e423e0623d0ac358826d86f749c93baca1a667bc0d3b2d))))))))))
(br 117
(br 78
(br 132
(br 146
(br 94
(br 133
(k 6 9 0xd70b38799e4f8831aca399c4da157ef30671dd7e40d361cc39a7d662fd1f358cf26ebf13f1f208a1c3c27d665fd1deea3)
(br 77
(k 7 13 0x43cc935c9187319e57d2d154885d48cf70b34b1cc41a161e23491a6a518090324622a06a18e967286bf142cf47d92a306bcbe027b86326e9fa8f0d284d767bcc3dd29a1a5a4351f50ca225ecf25e7f97e164ff430c71f6490f3cc5fc7542cb)
(k 7 11 0x7751c4c61a1b0710aa18a32161abf19e50d0d5f93ecb09f659463dd0ab30f25091f648d77991d4bcff23e97a6e99b25961eea310fa58f735b2c5199642a963cc344289f79b5e6a2bcc32fc1dd566b97e27d0353bcc8fa1e27c833250a81a8c21d0a47d0f3fcc939b2e867f1ae206a73d8a708386afc4f97ed720eb30835f9674342867a0c4187340cd6474c950afc81a9c13f1f39acd468d)))
(br 138
(k 6 9 0xd7166750a3afe17113e40fecb35c6b99641936cf5692f27644cc71942c8191348ece9b578294879191348cc69b24659cb39ae771911e51c2d7ec9)
(br 86
(k 7 11 0x35d2a3cd2c3d8f2851961868181c74678c32ae8619432e667b9e66a33cb385c440a77999f3542a06f91366b863226755791328d9e18cd733c4d9866788998d5f231ae9f19e8c87f27e8633e6acb4290723cc333cd715e48d9e9b13643d0747cfecba5899a16af33e06c9)
(br 134
(k 7 9 0x3cd7f1d0a314647afd1b290a311a67afe3a3dca5afd3f17e51d1e529b0bf9d8f779861956a319618cab51afe3a56479bddf252c2fd46ab1665f9fe8d94d0c11a8f5f8a31fe8da0ebf3dce620267a8d133dcabafd0a4749491eaf41e9735)
(br 122
(k 7 11 0x252879ae8f21ecb1865f966f30f9295721437ca7c81136a511e798d751a357e21693216a505547a3566610f767879ca43cd0f47cd4658a547d0d8611b235447c8d73cd1a3cd4b431e626767478f3a19af355f90f47d0b599cc2ce220eac30f335c9f5f9668d296864a45f9671185847b3caf1964794ec3047a360279afcd713e3191a3288d53ace6a85)
(k 6 8 0x599962cde66b10b3cd662cce633e06a3156658b31ade650d19166ab11e8fb3c26ecef339885acd431e667a3e06bf))))))
(br 86
(br 138
(k 7 9 0x83bec97acc8d94b83a5e30d031d1354be0e8fc449787dcd586f91369790b8888f41cfb20e97acc22c633f96741d3ecb196899f64bdaecf9aac48995113f358391f3ed076193744d9e4651341c8bc6dae12e3f93ea94649ba3e97a3a9b0fe41d3e67cd596c9)
(k 7 10 0x194f91963a92da58ff29c679e50a46df225c7f19667d5c8cbfd63351460c33c9d4678a365b268a1f647b0c7db3c4b9926b031abcc364854b0cea79192a39a8fb1fc3f8d6a72068f09f25e3ecb08f32cc68bb252b1d))
(br 136
(br 122
(k 7 12 0x172cf15eb30318eaaf2fccf428af3d93f42d1748eaa831439091350d1f9e8cb19e5fd1e6641c3dc4c5fc6c8990729ccb2ceb7179aa7c908598b3a1bdccf978cb41c859ef439a81d48d97acc8da5ecb9e83d94f3d8fc3c4d543998cf2fabf9488ba1ecb21eb324285a3659e66bf0bf3594259a9e7af3)
(k 6 8 0x2ac5fb3d070ab518ab3fca75fc7c9e947918cb2fe6632428465966759eaa63e0ea64cccb0cbc64cd60f15))
(br 66
(br 94
(br 154
(k 7 11 0x10f1f6c92b3012b643e1a27b01978c912f3fd133fc047b864a5a7f80c3e86cb089a7d0f868c97d89b9cdaf1b2de9ba461ac4fd0cb309f468fed7898bf1136797e6313e29d136793b5fa348b9fe1af31665f93e4a61a10d288b2832028aa8cfe1070d17ec93cc94c3cacc04c707)
(k 6 10 0x434f325b0721b4520244d1f4559222f1f435964553d8d94513f51e1b2d4f5e69b11fa2a522fc87d94649062fde64a60e4ecc9659fc64a1e47d0f659e69b96d0d0b))
(br 138
(k 6 9 0x162d70af4da32c9089afd3e6b85fa545fcdd1364c6c4054a4648d9234be03355889ea52a92a69dc644793e67a5e55d7f3564b2c64a522fd3b4a4752db0135c6195e5fb266b07)
(br 122
(k 7 13 0x2373d11b17e599af074699446d2f9ea5aa513d79879b0cb3a1be424e0e0bf468eb07a3846c1ccb8085d18675186598732857e8d79ca430cb33a8599445d0a22cc8332d013c98d620f4599454a11ec32fc4a60eb346822d7e41d668d20225f0119f0f6589f35e3651cd74050f83ac4ca19eb910f65906c33d90f22e8785fc8d17abbcc879e64f9af1b14a46c1d4f35)
(k 7 11 0xa19522770f8cb2d0724650e4296a32f327648e8683867c8de613f4de2e24765798bf2cccb9d996b2b13e4a18aa93b5fa34aa9d50f838276bfaaaa4618812357f4379ca43fe024f8f787867c8d1716267c3eae2fd3d1134fa1e28daecf8d8cf14ec30ea89a1eb30a79dafde621e5fca60f35))))
(br 176
(br 138
(k 5 8 0x41af45e94abf14a475015ea6c4788ea049f5f89b5ec6c97a525ec1c6797acb)
(br 122
(k 6 9 0x11b25b0713654b2c54a7a96bcc3ce5a508b31e647a9654afd1b292362668d22f3d16652d7f2979be41cd4623697cf4acc85e64bc949fd96bd)
(k 7 10 0x203032028fa53071666bbcc89a3e4051f4db2c32880a16f320e8fa8c8fb2d2a12f83b0ccb0c3838b3799966b0a9276738396741de60eea965afc2cd1a4da1642c65c7ce6a352c7459883ca57e1665fa34f9146659e6bda291d2768ec1c9188bcf63a96bcc4b53654b2d4b0d)))
(br 56
(br 138
(k 6 8 0xa52cc6bac428dae1ae812c44d5469f5fc6c4094a2026bcd5624a5355fc1c26abf52823cbf9dc04839138da7d62cb)
(br 122
(k 7 10 0x23d862a43e5354f9ae735fc6c17e90aad179a897162a994c1c6b9721ac58a3c35a9d8627c91d2ca913d4b54a2672346e6a0c63ba3481949f2735fbcc12f619d6524bc5fa5f35529431e6879cc43cf3478ff4b07f23c9f32aa562cb)
(k 7 10 0xf3599966b0e681a8c8391941d67799523cd0781afc588f94768a163553a8b10ea21e8f27d62cb19e618f744d0f59bcc58c1e6a2c4a327640487bdccf9a93b33e3acb41c358c38099e4d5ee12e3f91f5958bcd4b0d)))
(k 7 11 0x474f51069a91f4da331521a7a86bbd51d3989b17e9517aa78a89a857cd51d9ec345fbd44de5e12ac99ec551f1b2524845fca61a2fc9d956a58e84ed3764d462a4345ed2c5f9cc86aa46193b276a35fc566b072024eccf8e93d12958d544ee32a523a50e1e1d4791fd53358690f4a40ff0f9aa52737a88ccec4bd37a895345e7ac9474aaca48e91941d2f80cd62acb)))))))
(br 122
(br 136
(br 138
(k 7 10 0x1e596b1236524a3ca646bf1462c49347acc65851c7d5511d3e91e266ab495f9672714b54d33133475f94749d2959c2c3ed2b418833d8a71f6834c8af2648f598830ea4f53e8513e8f28aa39274ce92995f83a9e423c7f22c834cafc4cd1e5153e3f93d3cac596a9)
(br 144
(br 84
(k 6 11 0x14ebf0b32be560f28d53a143ed434ad06538a725ef759851d333dd0617d166529d7e990a720d867b12b4b8b13f8a1bde1e11a529434ca0cf35f93d4cd3ecb)
(br 147
(k 6 9 0x832e479a1e45a561e53e14a46a5c95a4c67a669f5cb2c1974746865a352e4facc599168e8b94a6aa2655547682bf)
(br 161
(k 6 11 0x2653e95a0c9b13ecb12b41936af0af3592b41895b3d96c31473ce5251cf33c932bf0ab4d87727c9746acc3f8bf132af33d0a136cf27c31932678ea7f398a54b84bacc9f13e79afd1ab9)
(k 7 10 0x12eb913f51d3e4bacc3cd3f51d4b3294ebf2562ccf7256cf4a65e32ca39e6bf1e6b328228e753c8bf4bd1ab903a9e48d5c9672bafa6c99a8e0a746b0cb34494717e59bce522529999e3cd338f8f2469cc46a5d7335))))
(br 162
(br 84
(k 6 8 0xcb23eb321e79b0c9514e1ed06871962cc3f9334fb2ccab12024f9e627d013cd1a3cc45a7c91a0d3232c993a87510622d968d2654ebf)
(br 147
(k 5 7 0x47d13282cb11e5554165ae41965f27c8f46acc4683ca655523eaac04ca55682bf)
(br 154
(k 5 8 0x43c59c0692790be926022fde72910197be445ccf328ea33ca22c4bf4691733c8d1d4f2b9)
(k 7 11 0x25e94acc4ca527cafc4b9294bd661cd7eb921e2bcbf33e4645e5212e7dae4bf0754a50ab39787c8b11d45fa35732f22f29afa6c1e4734c86327d6211ec32fcab0ab33cf29f768b92acbf09f3189f41abcea1cc4f8a24a5621ccea6509f5c9ecfe0eab92acb14d823d0f3992eb930c978658facc47d3379afd1b43))))
(k 6 8 0x2945997e7517e2fca232cd42c56627c655fa3c619ecac8b312748d2f32afe929903a994517b875266995f87f19562cb))))
(br 101
(br 84
(k 6 9 0x1ee1957e07f2fd0b2146cd411ea52348aa657f1d08aa1a8327c3ce8eac9fe422ba90c066ab11863dd3244d1a45412e568a9fd6222a20ccab12469910630d1639a357f29)
(br 92
(br 144
(k 6 9 0x12f2f13e9a9419393651c87a0f353faf41c5274190a4ac9f28e9a98cfeb10fe4352922687d064e992268388525eb233d2f17a679fe6a2fd2f12e499fe528d)
(k 7 11 0x3b43b66a92d049ac0483a2e49cc32926a4ad0724f17768bf27c7ba644fac483bb41fd630fa08a54d40633fd7e26ed0fe76a660240433cbf4688bc9d329194cb45290f589da175138092d4ae1a41c2fe4f0d0976797e3fc4e5208d6797e51d673fc4c59c1c3f94a46c3e4b51))
(br 148
(k 7 10 0x33c7f10728713435153f90d4559ebd22e7b89391e4ba365eb30a8c351547893c344dc4c4dc559e46ca2a4295a14584f389d2c89a1b27454feb10618991ba8825ac41cce242a349990851cc713a5913227019383aac42c68e91a6c1174758c9e2abf)
(br 76
(k 6 8 0x2cddb210878ff419691d8089728e7f1665fbb6434325a8e8bd474ed8a85fc760248cf325eb11465997f1d10127d7eed908f751c28e9f588a394b155f9c45e947589fe8327)
(k 7 12 0x79a02bf10146ace6a202bf768714943fa1e86d443cd0f39891166f343e964b90d43e4f2102ce8f4193c557a49d15127454fe76c8491a4e76c0489a2e9389f9092d4d61e1cd27808ed8ad2426e4225679c350143ce648490c050b59589e414e47a354a24a43c9f90a356644d0f21f010ed4f883a7cd67d96721038a7e4e4dc557a89)))))
(br 121
(br 144
(k 7 13 0x234a087f10d35e96399c6b2bd113a09430e22ea6eb2b102cd4f350fea5618a5ab32512a359c41fe96939757a8914e0ba8d5988d5f8919c45d1269192563290bf30cb30d75e956619cc33cd75e96697a18bd12989a02b393a645e86197f433882f4b12aace4e05d1ea82bd2945f92eb14d8994bd351666787352d7f2946ae49485f96694a151a2fd4a1c56223e37acc1bc864ceda53afd32a9)
(br 168
(br 146
(k 5 7 0x8d2cc39b0cbd073618791ad7a8917f29093d057a4a51ab9)
(k 7 13 0x15230cbf7cc75290975ec3428cbf204b19488d1e45197e49cf31d0a38ec5c9a8f64fc4c8da3f0d7cd845597208d47a8c294e6869ad861ac435f2a30f98e94b869e57a4a45c92d7ca530d5892d4d52927c4a51d839cd7e7114b11da58ab399e6b25c8bf2cc4351b43d139aa3a969845f84acd6c32c4bf3f9cc4bd67277c846d7e7321a89d2c59c9e525d))
(k 7 11 0xbd2e66b1f132c586827e27358091349449d3f0108d9e8ab2ccbf6299f0d7c90112e548b12fce7071665f99e91c4e53450795997e2fc85acd3224e99588892660221689afc85a4eb110a146894353221480a27272eace52051c7cd647b0c5063e2661abf22e8791f86acdf32d)))
(br 131
(br 84
(k 6 9 0x214991ed4b21059cae2aed0b1808851ee433517e2fce24cc7430d7e2fc853a85fa151a1bc930c337926710b330cde49a1562186872c486afd3329)
(br 138
(k 6 10 0xb1524a9963291625e820c675faac7f4c8d710613e9951afc96ace9221a59aa6bf94c2c17a52a245397e44d6699a085d15e59cbc59c4c4cafe52c5)
(br 144
(k 7 11 0x12e2bc9f99a3f41475290b1264a55f8975e9fc0c24baf5121fc8bac44baf572174399c49721653351479a842afcb3ac8c34485ea2f594d57223a7325d321c45997e731865fa1459a5e528d1122ae3a52859d2c972257a2165229c1dd565994e7312652a5d32c5)
(br 168
(k 6 11 0x494518c32c4e32912a2948d27e87a02c32e54647d250f31d0c7295f929589cc23a7328d7e2c48118c8d23d662948d2c5734b094ac51e294b910d58b0ce297)
(k 7 11 0x25662c3423e792e66b0105f91d0a4b88728c4cac4bf39ca4999357682ac99599ce164ec5a51b5f42c1cd331d09dd857335808b30a3c2eb2af847acc5cafe96731da589123153218ca52657285162598792c5721669962a5e822cc5c90d5796658a5e532d)))))
(br 141
(k 7 12 0x126af09f39afc22a87ac4bf7c8fb45652c315952962256a77685fc5461cae52043e868f58b0df285156157157c85d236523ecbf29d1523e53c3d8627d0f5c8bf4750f27c8ea1e2fd3f215744f90b8ea1e730ee4a51d5fc9c17e9f7ca53155ea8c96a2a42c27d7f158e876c345fcb428ca3a7d7e62c55f24ac48cb415e5f7d91e53848a2d7f15948bf1ae5fd0c5587353b14538ab2268b5faa64299)
(br 146
(br 81
(k 7 12 0x14193c4c76aa30b0995f92759c551d1278ab5c0c6475322357ab39383195694932bf1513291abd13223cde3c9515151ab30c6c38f876cb6170111a2962e49d0b4c88f94e599e442d66995e986294a1a3e59af485a65730f)
(k 7 9 0x1565f9671f44c6b9670f1ae5c9564548fc4d7e17e2fcab150aa5851b013dd67270835f96612d76a8294ace2b0b19e1724dc7c41c2c52c557e4547921e8aa16f722a85afd6623e8ac0476a6a14a4cc04eda1c3d868f))
(k 7 11 0x5ca5261d54599871d35d132b6308b333e4e3e52142c3c47d7e59962438236274511b2117f2794927173215ec0461a5235c52afc4d94ab310f404ba91af5f315113a290f18b010c32ce8662a5c5c9135f94722729113013dd67279691d146d70af2fe4630cb38fc0428dae51c3ba56f759c3e422fc2c25589acc59aa45f9292274159b162a99)))))))
(br 118
(br 101
(br 138
(k 7 11 0x4dec258bec649325f9630712ba4a5218d537fa6c5684f97b414483197e5ea7c4ae0e569e6922f4bf2ce5244d1f15b0717a5f95afb64cd48695a64a5615a6324a9f7f864962632f5297dc9c4f9924d459cdc59cbc5988f58cecaa48d334ed2f4ac1c6829f528cf29c67932ad26e9da5e8facd2319)
(br 144
(k 7 10 0x2cd0d244678bf33e1b2b17ec909ac7d3e2cc4f9274cafe3a27c3f93eb1232bf64bec4c8b38c91f4663649d5359d473264aff2862c458b2497a8693a668a13ebf2cc7fac43fd6287192bd9a88924e599275fa654a3fcacc7e4b01)
(br 168
(k 7 9 0x4bc5f9931317f1d2530d1622c65f192964b859a5d3e21ab93f899a56730c74b5fc1c2ccbf8ea1a0219557e58c9e321cc186435fc9e4aff2968687f25ca32fe3a2fc4bcbe3212f4bd144bd2f3589886af4494a38689f1dc9989ae44d5254fa5ead26aaa89952a1a2570d92afe4f01)
(br 150
(k 7 11 0x6797ec944424e99a4a5259e2222e9f474a9aaa918cbec2cd4b8884facd299a9498cc1c8c8b144e4e11193ac4294d63fc4ebe26a77222929fc2f4fe8517259a5c555755a5355c97b279782668ab1135b09454cae49a8858c91a4bacd258f91f44c3990b35464aa929292a9a64ca92c9d7f01)
(k 7 12 0x17eff41c525fe83c94319365cc3459a562fd9223a2fd93137d8bf7f93583ca45ca5e9493615b2f3de86494ad93c444bd298993311141d1f5fa272911a4b8ff2faf92f3fc2c4ca4692b6489f4acf31f25313a1825f1f44d924905fa16262b2858f9e66a13247d92ad0c627cea978995187589ae48f89986a22b10a9a26634c84c90e658884cc351f92afe4f01)))))
(br 131
(br 138
(br 140
(k 6 9 0x2a64fabc9a94645aa697b0c9982a9466311e51d4d9222dae2a7334fafc4d55397a6e2fc569ae87ac676b3)
(k 7 11 0x12651906af292949920c6419750d4cafc43cc630c38aacbd4491d0e2569e692167132566bafe52054d464727e92ad64cd427cf24ce2235c265161328b27d0627d46bf1464dd2d4cace9211328e92af2fd930b15e15a41cbd862826f44c41ac5661cc88a0c20d4a20cd75593e71135a08753265285116324c641a657ea9))
(br 150
(k 7 12 0x146b9146c32869dacc88ac44ec8caace2bf1722e54624c85a8c635795618c731325e9562f53e59d3531a8d7e17e51a24b90c639a65674b085accc3888c9808b39487b55e32851861ad661c459a66a215657972619ec850b92c586599c66a45d3b133498ca5c5565219491b08b312932afd2515e4957e7fa88bd2ccab07f8eafe8703)
(br 162
(k 7 10 0x10d04792a3a868e6bf05fa663a0ca3dcbe2211d405465f9ce53430992e62208589946b310e51b0c308e611c7381afe528d1498e81cd86792e60221653351664f8c33c92944485222ad4391116641c356213251cc342ca5111331d4357ea9)
(k 7 11 0x13317e97d54818b39797f292530d1865992f52d4625264c0c81a657e1265d30c81afcea2ac8c8379c652c317ec94a84c9866b28c54932bf52c7421e2646e1a1867916661aa45797e28cc356b263a2b2a344c5cafe533515618d5e5f85d59847b0cb30c38da7ea32fce607324ca36bae451afc5c88d4cace962e4949724c992bf043cbd86267295fa360725))))
(br 136
(br 95
(br 81
(k 6 10 0x42d274650d21659a264852786d1c19f2347e868c91522a9985925435715564e9f2260657c8f3430f992a1b27a290d90a2b1d15542cca28232c9e8b01)
(k 7 12 0x90a8a8f929929254a61a7dd1c4a929b68a0aa4a1ca6072b09b4a4a9a2c040aa2fd54a53a88fa1a92d1c50e072b9084951385a4e496866524e20e872b9691340c81d0ca908b21a832deb298ccb27a291f24f2b8aa641ce660b93e6562e64b43969251f68f92795d262a27ca1a4e3ed0d54c748f95b93c068a8f))
(k 7 11 0x26607439689b2a68a1ec51d434191e3dcb44d89b7b87da3e753cd159eb920227f435388799ea722a8f9588712195a32a723e3e2bc8f2152108597a7f4515a1fd064bcbea925a9fc65f6c325614af797844e8644e162bb438c994465434f91f2b96889a1a50e56851524ca942654b259090d44d1f21e8f8899f76d3de5e9b2028189f8990f7b86529e3f432a68a4ad25256a942e2ab3))
(br 141
(k 7 12 0x7d91d495157c89f3edae0fb498c7374942a53e24a9abe4c71357b241f29f3b94e4d8324c69b579ae2bc90b5ca74c8a74351f11513f457cc4c64bed46bd024df72f44c498ad4dbdd9e23286a26630a97da26935792535d46b925628c50d3531ac5f21fe86cfd2b5386497c18d6297a3df6c3)
(br 146
(br 81
(br 138
(k 5 8 0x14b4bc17f0364a6c2831f2fcd77cc9c97a767bc646489959859d1c9f3257f0b)
(k 7 12 0xbf93a2e1924fd0d2789d146ba5a28a611668504cd15662e5af4b87830eb3212b3458f85163e86afc5cb5e4f0112786856a152789943287452161ef70a9a1abf93893afcb39685297a4f932b32fc5fb26430b2160998ecfc5163aa0c9c8090b64d9d7e0a12ce5f5128a86c9e2626c539725f8bd4d9048f1925ccb44c966808af2fd93212526481e57f1d43ce686d168703))
(br 86
(k 6 9 0x59d2dee8195980d0c1ac873dd87270649670ba58cf2acc39386199eb909b44d5e67b2607512321f327465865444dd159315)
(br 71
(k 7 12 0x2067bb3c64abc2a28d24e068a894d15157bacc42e5a40495a464c9437c87320cf30da28a99fe1e551869cc7f8a4a7e165461a83938491e50d4b43c8a533d7255d611bd33518183e68ac927c3e6566b92354d334fa962abf1fe8790a116318b9808f95461abf938bf8a8bf12f2fe525cd4606c3)
(k 6 9 0x35c4fae43fa165ca9cab0b9359ae40d4eaf089c9d1540d564550359c42a074314593a870d24ed741afca585f8fe0640e5e1cc3bc0c90a5e8da188527697c563217f15484a1921a3bde16b3))))
(br 151
(br 86
(k 6 9 0x1924399f1321e11e8b0101e58630d9301a2867c0c7cc4cfb19301a8c744fd9e265fe12b67cd5ee556a3190b347c59c4df233c4cacc59bdc59bfe3315)
(br 76
(k 7 9 0xb9172cf2267d9522e48f8cabc28df615541c65fe4b490a244b6ab2380880a57210a5958654ae0289c760644d198aafc43cee5152d486065152d28a25ea31d1ee5b5012a923214685d3dc2ec747bc8515548a92ba96a14555fe56e1e7bc5632b3)
(k 7 11 0xf924e428bf2ce2a43c8fb25ef1924e2168a54d47504b0d162a10a2168b29193151664a4cf5fc7607131ae5166a28b171ae6490a3268b139488bb26422fc5fb2494b0e3a49c858cbec18df62ccd787a3e29555087ae57b35514c235c5eafe4e2955512144ec345818b0cb48997e59d150b01)))
(k 5 8 0x10d4740f618507357b8c34ac64554a918667c9e32192958ed4447c64c74b4c360345)))))))
(br 134
(br 136
(br 162
(br 103
(k 6 8 0x7b172cb05fc9e8e831861d4995fc745f8bf2e5ee17f1b44c5fc9df29f22644e064d5277bab42c4cb2fe46286793e4b92a62626a4b9e42fceaa94663ef3)
(k 7 11 0x12d1965fc8c27d666597f271fe1e6b948d1953cf41732d8987facc7fb2c0d6ff1326594665b987c9326589afe4f0125a92a6a17e9f3ce363cd254d62e049ab5fecb1fe4f91eb30ea19532bf93bdc4951a1964e50c32c9d321875b1e6568f35f966a717e25d5a4f87325de6cb8c83aacc870eab107565a0279afd5227c319330114a1ed1af31665f8b3539d5731f))
(br 144
(k 7 12 0xa724e50e06834cafc7985f4cacc3fb2c27d662357e106235e6bf14e41b0cfe13267a0c5fbce061433193f51d434c94367a0c46bcd728500f3a3a8683aaa657e1e4a923a3ea65664f43c91b650fe132bf33e07555c9d42bd322fc5797e992a83fa06993cc96b3d73251862fd322fd5233d7251c5fc2ca385ca0ca3a1b3e061e63daa42fe168fa6556a5)
(br 150
(k 7 12 0x25c794948c994132af27d664647928ea58fe995fa148396620d7e132b325689895cfd4741afd0a92d645882fd3258d950a28d29464b10f37b88367be66a7d08f33d861ee835796946451be420e1680a657e5505d22e8d264cf92823caf2fcc6b11865fa345995e5fa642c43c97656cf42ae42e4b330d1e232b34f8832cd5e42cab0a3c2d0680a644adf2f35f8f32323fcad9ea5)
(k 6 8 0x998ea52bf0bf46879ae4ba851415f8bf24ecb3e849d964cafe3a25293bdc79afd727511995a7ea083fcae7aa5))))
(br 121
(br 144
(k 7 12 0x1dd52b32fc214978cae42e63254bdc2f8599466f5f89f2fc429bd730b10b2a4b94285ca151a30c24daeb92fceb2905faa4ea216b3246bf4cc74a0919b289b27c4992ea0a1572b11121bc48d1d234c88d28f0b10ba3a47415c8928913fd0c5ca6eb2bd13620d528c899859250a950e8e4fe1755152859944da172d08525d0b33e7719ac8a913f85a663aa5)
(br 168
(br 82
(k 5 7 0x54cd51d56417f1d32a5a990589c45d46a5af914658826e432565b81afd3319)
(br 98
(k 6 9 0xb329c39a0617cd709347acc8ea9e967914b5385d559528714e308cf54c4c468555645591b1d2e82ea3aa9091948811bd238ec0d32bf)
(k 7 11 0x5045897f2917a4c92317491a657f1d0bf5c8bf2e6522fe3a48c48d63191035cca440d7f1db29d45197e5942e4eb415897a13254c4c1cd32a30a94cafe3a48c5f9cc5887126626977cd1444d665e9725f8bd0babf2e4e60f94687cc74f25cdd4ada583caccbd2b446ae52e235533517a146bf09b5985d28d7e7917e3caf6b217a732b3034c83caf48d5c95928cb32e43f83fcdc3f91b3f81afe5325)))
(br 150
(k 7 11 0x2ccbf10b9298a3caf4b11258583baccab2fd8a9926b0102ccbf9da96b22fca1bde6b1911a2fcc555848a3448a65660fa8558ca433cd719e4292e9b5e8832868f618792c4f727a23def1710a3de870f04c9f4a55650a4bc7d66264a3947a1c957ef9)
(k 7 12 0x21cf7246bf4c87d58d04878853167f290bf2f4b99a9132fc7517e8fac5520b342af47b913559133dd662a57e99628a5504548b995cd44c9531d809231665fd047950c4ad865997f350b12e59e27a7ba7c8f43d662568f2657e8d166358ab438ab21eb33c97ec57c85897ecf14a2cd4611a29d4a852657e0ca95d654158c7c538e2589f20f2619c4ad8ecf49592ba08599c45fa14ad9abde3345))))
(br 131
(br 148
(k 7 10 0x62a648e9ae8786f81a8cac8755cac431492d6606bf1622ccada8e1e172b14b8a32fc87a14c581cb45e9471527d58947256a39f45e9474ca457f150a93165615f030c54c953429fe6e35c62aa67e10a8d085468ba2e4eaa90995863a2f49948b168e2bcbf142851228eb14aa9d68721)
(br 144
(k 6 11 0x2c50b054a95562a53359075196872ad4a3150b5e8a18a554c7c20d528cc542aca72ce1e29cb3489aec5073488b34f9066bc2d33410ab2f4e24fd3721ea74c855aa454a66171d)
(k 7 13 0xaba5a07253147517e2e546a50bf125294e6a38f94b2fd8a9926a5c94ab10a9958990792fe6ab916621d86a98f8569322cd7a792fd8b451325c85ccd5438f8b91ae7317e5c8b36ba16160ad55966792fd8b2d13526a915e8a5448bf3145f9470b4c85897ea554c5435d8a14a4b50f9ac7d155190b133411af352a31d5f8a0c3c9bd449aa172d1451f4a59da829ac556319)))
(br 101
(br 140
(k 6 8 0x27c93afccf21e253275f95126b455888790e4553eb12feaeff2524ac5893252c3e822b418d7e67caca1c3e6af7)
(br 148
(k 6 9 0x17e754944deae246c223e5fc050f42cb4588ea3e8992f5231510f519514b51558d6c24e4e42848cb66a25648d1e2a0eafb10b2126b2da187fc564a7f)
(k 7 11 0x2f44ad2d47cf71fe48c54fe9923e136a5515257bae4529132fd3258899295157baa43f8b1296b22f454925454fe99a08998ec8423446d166a4ad2758848d0b2d4944ed4a5ed6452a4b410a5c951a968631d68b355c852d0451682b15495124291d6414ba8c94fe48d53411521fe42484a5a8abf93c753301)))
(br 141
(k 7 11 0x4d51d0a93e9725284c9fcaf2fd8a26eaf2c4bf28f138ad045297a4c82b6be43d2b2b59f358c85e9364798c9328c0ea4fa14e627d46bf17e7db0e82f708ea9d9e8a8a8cd447d144ad1e4dc55621625ca3ca1a6c51abcc37b95145431b153507da3935a889593e8528e8acf135a8a2aab8988e93e7311595b0c8e91d9289f8aa8c22ca3a39190a3a39fcc58aa657ef9)
(br 146
(br 81
(k 7 10 0x5297b41081afcc35288d11a55afc7baf4f3592163dc40d7f0ba08a8a951d0bf2f6a290d6602990a2505323dc90ad2a0a5a28c057ab9049cfe3a6ba1e2462b290a0c7e862f47ba3e919391d1274fbdc5997f01a28a292252c9e2af9)
(br 71
(k 6 9 0x2e44cabc8e9f24cacc61a1c5c8935784cd054559bdc8e8b9529322068a972a522a99a08a1d5d371ff1594893c04f747c9592b1872780d1426e463149b52c55f2bf)
(k 7 11 0x4749dd646187bace161cd1562d045595e2bdae2070b3154e44c85bdd664a4949bc2cc837cc9c318d65151511b0349d06c55fd5c4dc5cb5e06898b9858ab0ff33d066ba9d8a7b0775595e514c344cf728321538a0a52aca8af759894a42851697cc9c858ff94c0d7e20c41afc8e8acc9d0313e3bd2d22b3166af3cd0c8e9724c8f71ef27455f2ad)))
(k 5 7 0x11906b28e331d2069698a8ea64ac87d8c8cf5cac42e64e4758a10ec3172cf13e6195667cd65af9)))))))
(br 124
(br 138
(br 141
(k 7 10 0x538f74dcdc5e9ee26d6224d5e61cac4d9625589f5192b61c7ca4a8e09b67d1c4f9934958bec136c915ac55789aab44dcac6493556d4c3ee8e9f67c4c3252b27ce647428cad8631462957130c545a56c34c84957a4ca2c89c7489a3292b2451e3e8ca7d46bf)
(br 136
(k 6 9 0x97accfb02c4c6b3af99f2b1565f98618cab59c7c47830d1f5b5fa4a30c58acc54d1ebf958c309f51afc2971d31ace3f27256256af6488795b1725e479d4ab5995325f2328d7e9b)
(br 146
(k 7 10 0x324cf12354d7e5999e8f0af64a8c23d8614aa35f8a323c3ca7c5191e911467fa942fd2f4c8bf4789927d465559c9c23c48a8d5e26e95a3d861aea32569192b56cde54d368f5f893a6e671ee4dd3b4ad7e8f132a314a4ad332f59c6448d3b15e59cbed22f68a2cca70cebf23221c99808bf21dae17e6164a3d4ac5)
(k 7 12 0x106bf02e8f795da480d04796282a974f78cacc2f57e2f5662f4bf0ce37ace3e05d67ac44cacc67932bf0b5d44de6494a244ba91af62635c64abc6494a4cafc3dd32b38ca8c475924ac49aa620c9b2ec4d9e44c47592a319e8ba4dae45c15caab11ee2ea6566ad))))
(br 150
(k 6 9 0x2cc79a3ea311f4c93747de6bf06ba3ecf0fe47a06c34a9112142be32a199f0308facd22106cf30d732792ab44291d7da3e10f52c051f4c9174051f7984dc7cfb8d91740e4abd)
(br 162
(k 7 12 0x30c55a8c12b39c05e64cafc4bc2fccf46bec52c4d32798f31672710a8192389d0e4abd0bf1cd231664054ef717e7b8b330e2e2fcf780830afd17648af1acbf15e619e63a8f9292f132bf44c92bde3623c4da26ab08c8f2734a90f10b199e885899eea70d643c8f7bacc1862648ca7405251331981afde6c5)
(k 7 12 0xa58d913226a579cd43252a1367944d8a23246accbf06725c2e97c5559b142f54aa30990bacf62ab65e2fcfb0ad62c4e3620289cd423ea311a8c9756640d7ea51865994e2cca7358c3226ab0beb30e6a73c829e57035fb15e71d))))
(br 138
(br 136
(k 7 12 0x1867f1125198e927917e618ea41cfb2fccb438c32bc51afcc6c911f23d860f752d32ad2c59605198c7564d14a5292aaa3e959171d5f83ca644c91d3c98d6727112256a4ac48faacf21233a9234bd3543abebf2bd929b0c32cdee4385996c2da0d62106755f8f7196b10cb3a95620d32bf328ab292991323aae7451323ac74f23ec831367d91eaf13247b2c20d4aa28a2aaa83658834c88b47afd92a9)
(br 101
(k 7 11 0x2a40e3418c8bf17f3b54a943c93b548a58c93b276a94666ab10ad488a51226315a7f93891122638c8919f4a5548a32a451891d857f278ea641fd1d295121233fe3a0fe9129683274caf44d8ad9a9351649a9acfb2a84788723c835fc642651ea911e8fa6d4a8e9274d52f12f5fa64ad11f5691f5fc968ac9)
(br 131
(k 6 10 0x2a32f15e5f9473b0996495217473132b30bf39d4d8a17f6717e89d4c52a8e33411024c992629531d2ae4397a0e2a52f5122c552276a3097946b32fd022cd63538c8b6a1461ab59335)
(k 7 11 0x294b12f42fe7626d7ac91195892b08f95a3ec364ab4464d64790623d1f4ad8654c35b0c8328c891278ea832311951a82595f94159a642445f966a38c9192a6c54c8995e84ad4a8f11e4dabcd718a09b91aa661a951e4ec4dc8d1f2a72751afd9325))))
(br 98
(br 146
(k 6 11 0x1458e91b5923a08f5fc751a0735f90e8f25e545455fbcd4b190bf238e646ca4206b3978b32ae965f8ab2cca79094b484e62a2bf918bf282b37ba6410e3cab58611e615f842a064707947c8d5ec9)
(br 121
(k 6 9 0x549935119239852c64c97bd141ce8a1665d44c186ad408c31cd234c9e481952918e6bfa8c743dd86232f759913559194a4c92657f2d)
(k 7 10 0x2644b6467b88323d86c915211690c8d7e40d2752d45485662ce5a32464cd43c93b30d924cc755b2f0e64694a23e89aa4c9a88b32aca532464af6422ac4bd2b818e69915256933450f2234e229cab2e88b1cd33218e9293248c8b0c0e526491c26556294c95f9ce5b07)))
(br 94
(br 146
(k 7 11 0x8589b17f0b49e82b90cb24ebf1361ae1693a8d72c911fac9961463fd7f1d0713292f48d1b594c847d7ef317ecb103a087f32a8d720d7819e6bf17ea31fe28e1e28e3ecb64d443cc3fb2c39a06938c63f91a990da1967f3291ab9ac84dc0c59cd68fafc978fecb0fe4db5d9321)
(br 150
(k 7 12 0x10b2924e9aae44da268f86b47d7ec905d48eaa1fc8ec9d4a99085049264c98ed5438a968628cb32161625c859ac1c5545f8fea54c826d4abf64bcc9483fa1f2928e64a46b94290f4747123e9b5292910ac907f3287325ec242ae66acb)
(k 7 12 0xa5b0b247f851d554a990a54cbcc2fdfecb1960e3553cccb44897a8ccb64839a066b35c49d0b1ae144d67faaa95332108d5c9922244be1e89ae4c96582363e89ae4c979907038d64c24b90a659e68920e798329fd96b90a383842afde60a28565b264335)))
(br 142
(br 86
(k 6 8 0x1d53e792a4990ba3a92740e324c89917552c3081a295209789d1532cb0d651a4a11c899f69fa2863265860d651d1596c9)
(k 7 12 0x991038c9125491e1ac5d2242eaa5e6127a89751321693c84a94cacc13351479073ce421078c9d490a644c912f335b0c1ad219388f5486b48586cb1e6558c34486f30caf4c857a6592a3151449924c8a8a2438a5a496a319276c93992524a55a8ca8897d45121de469908f9593b1d53ecb938890b244a3c92956a313ba892ba2912f30431564e858fe998183ab2c88bcc9188365a6552bf))
(k 5 8 0x1d68a5cc442cccb93a0688a644d881d0d07358439466347893a3d1f618a321c7f9ac4fc7d96c9))))))))))
(br 84
(br 118
(br 141
(br 97
(k 6 10 0xff0715887751c1c5195e2443899f2b4b84a924b93f8ad28c8e24c4992a7b126852f87b214a3146ad3bbec9f91f41e52678f73a8949213a99e852b656a7)
(br 92
(k 6 8 0x10f1f6899d6227b28a7aa5e7b8ab24d194452a8f13e1ed9e1197da1a7514588b3d26ad14a0ee47c3c83b5d56a3)
(k 7 10 0xc649a3e6e1f4ad899130fa5691efb679131cc3ca425892a9b1352544fc560e7aa8daec91322c49c87f90a653614a324ea8b08f5898c899ec8690d9b8b1838852b5f62b62693578899ec89a42931cc154f226e421ec9b23e32f76793908f6bac483a329523e475f613daf2126a4cc4d56c5)))
(br 131
(br 138
(br 87
(k 5 9 0x4a44987b5f94e418a9cbd6630cb31dbfc0ea41afcf6ab13720d7e20c8718c7b0c75324e5e8f)
(k 7 11 0xb14b86347941293191fec94388525e9928c8f3781bd468314a56a1c56a3ea2232b144ca9a8e49cbd16b314697b0c418f65191e5263227d0d25e9ba3e8212f4390647956a20d720cad90689a7cfb4113214639a7cfa264eb4910d4cd44f235c83256226ab99a7c6ba54a2a8285099aacaa434ab1f473a3885619d516bf))
(br 162
(k 7 12 0x1e44c90e58a26c511e568935cabc8788397a1a88846c7e0244495a3f0d56885264ad8991108d95a3f015884c9bc6314a46c0429e76832b546b31111c487a14ad4bd0e47d0d4448558855c7429e1f2951b0c2363e11c739492b8683dcbc42839d1ceb29888a52350d27e3abf)
(br 156
(k 7 11 0xaf11d62aac445560a795a3eb386830d0a62ca47a94a4286b9e58a1ea8d215870daca1c1ec934797222c4c91a8f24c154af479fe87598b961cbc15e8f529199a8c31aec515ea586ac42ae3a1f65230cb121aad09a53a34aa0de61c350a30d0d4754a0de318ae8d2e4c921e64b0deaa3)
(k 6 10 0x11912a3a8e20c3388b32ecbcbfaa8c512ac910f2ea366b290c3174255465f9ce521c4997f93f17f3b4d5571d1378c8712b656314a318a3aafe530d))))
(br 136
(br 92
(k 6 10 0x4fc2bd3f8c9f6951632bcf6750ea59bdcf5087cfcf752823d563a9e4a37ace423d7e4fd4619ead2343dbd43ed1f3d9d4f345)
(br 85
(k 6 10 0x27eb30d717410cfa9f998750aa8b939579fafc6188b12b3f5fa8c1f67aa02bf9983d49545afe4e1498a9e63e8f14728f1314399a7f0b0ea255019fc7d7e7b)
(k 7 12 0x28693afc93c041e6031f1664cc3dcfd7efb07a95d1a2642ba8a0f6737aa357e20241a5480a8c878f53ed068561ca423a3ac2c3a92b4297c35c752b50e2b5ef1f132af598f521442ca452b3d8612b4050a3d459906991eceb3f1064294727147468ea1ed4a1eca735d2b42c842bd3f91a4f455fc344bc24e5eaf272f75988094a404d74a9eb3313347d2ba4c545291a4f90680d157e8f)))
(br 151
(br 71
(k 7 10 0x59c3c7d8fb8184a98a997fc7457aa22be7208726672b37f8c92722c61eb333def19116578a34b88723eb117e23f3959a649ca8a81946cf2a88704cc651f9c91fa2acc3cb3d5b011033de568f8b304ca5c8359bde3315)
(k 7 11 0x4d9aeaf206bf2024ad1581acc4ad66f7166a31367d8930550d35d8ca2a875989cc75154658609b2467b2188ccac91c7501318a8b145741afc0aa57d1642294c58ca3a2720df514e6a7198aacd32ff1456789323ec32bc67a6e3223ec323e8ca9546b9))
(br 156
(k 7 11 0x6791ec50eab91fec31fe2bccf12b47e96acaccc386a1c24ea626ab30eac37f972187353161a23e47d66ff23e2af704650d9f8ab8fbec23a7ac7e1aa761887a3f2907a94a6f9f93f11aa7135a1bde1e18c571bc37cfc53bde3f0d21622cf787a2e404a1bde3e8f59856cd4f52461ec86d063e10cf78ca9572a3)
(k 6 8 0x9f91d57aa24d51f44c5188f3cc768b011ee0ea9f30c7d9eecf5c81a5063dbddff1915928cf78ca82a287518623c9b67b16a30d))))))
(br 122
(br 70
(br 136
(br 162
(k 6 10 0x2cca3146cb1671f10747d865993f5fc0461887a3e8717c8f59841d1cc93cc418fe479957e23c6565ac45f96610679b0cb32fcca22f3d0eb1f8691e1e43dafd72a7)
(k 7 12 0xc32cca31296196665a4c5997e1fd96b127e47e364fe1a0ea7b3cd72a728ef700bf0b29e7e1e63e1d5ef0d59853c6c3f9ee8fc34ab61847aaca711ef71e6559e5733907f61887598b15f861c6cb9538bf29d292ad4614ec314ebf3d88321eb929d1f09))
(br 76
(k 6 8 0x30e72a74044fd4e7b8f721b23618a7286f7203455fca4378a72fe46159a3c850119691ca68ab1202c9)
(br 66
(k 7 11 0x2133d1262e51b539ee9e8b307953ae490afcea11eb3212bf80cd41d48dcf61251602c9037acc86a0c5f9668f0c335e36a7848bf0ae32a9e42b1039c1c3291ef35883b94e79c2449963070b124e0e79c358610937c1c48c6cf307f84b257e17e8b1625fc6c4aeb29cbdd9729)
(k 6 9 0xa714ebf14e41e028f16241e0223d291954ea30a71268094f07618538f27bacd1e2524a5ee1bd4eb30de3fa0253b0d4619279252a321e0ff2986bdd9739))))
(br 142
(k 7 9 0x2ad7e388bf659d45742be97154aa646597e454e227ea4a4d3210161a8c4c8734351b3fafeaaa517e3e88db0ccb4a88da648da5526c917e242710f25289315e7b23d9339838bf575397991307d956728a9e422c8f46e4686afd32c5)
(br 134
(k 7 11 0x42a4cbf0c34397ef31ee5fb2c314af44ca322abf3dcca9904d526d71d60e26529798a3bcd35196425e7293e92120e41cea425e72910714ea3c6e133542ac47b9325544c4cb5d515624a49927e799ae9aac50a11f2bd0ab332c7b9454c8f7658831ec20e8e79a9d0abf3ac4427647de7211ee28d1b85ce6b2146899ef399a832a371f09faccaf9cc2c196429cbde22a5)
(br 62
(k 7 12 0x8da9423ca31e6364a48f26a7965ac45f95623cab5888d86ba0287a1d1e55ac4f250c44398f628ab14789b27c7b15e5fa3e3621e89a224463643d1311f172a71b84ac44592e47bdd96c926246c6542413b32a163619596b19a8b10f31e66558a3c1364f932755f8f36184794665995631b1661fd7e11e6558aae221970917e658b184c6c0af4388b79ac4f7478f7196b18dc45935d)
(k 7 11 0x8a9091470b9c8bf8db244c8ea42c57a37153dd4a23d1b64c441299ca15923254a10ab126aa50af35c1d47b94afd0a2bcbf47b263624c1cd1b42ac428a940eb099487d936852563645d1b23cdac9658c9294528eacb05c9d4f20e70917f1b64a1443ca16195632cea4a51b0af49a3d922e51b236c9529b6233d)))))
(br 134
(br 98
(br 121
(k 7 14 0x1af3f44cbf1262accf8997f1d0fe479515157e2265fc6c174fe478de5fcac5fc8c87a264fd7f29b4887a1c47d66f72528e9ee8d82eceea2a2afcee28aa8afc5457f2967a649c8a2afcf78ca9443929504fe0ba52d4545478c335cb329cbf2b294885176828f25853a2c9ca3cc208b91cc4539394793629d175927e45ca59eb1)
(k 7 12 0x19f132268e8b347686992265296235c2ae827f23acf2fd3222c8f0c3a0a645f8cf47a95ef1b01cceaa7475322b4c335c2ce8235eb2a54a50e0baab29c7115624527290ee0f27755848a52750793bc75661d4914a43cc754e9923a15e71a0a9642474a51474ad1d9b94e995f8619c413345a082668b41a38a59c9d41bc7322d4f0f0713984852b4a55e7149b5d6307))
(br 82
(br 136
(k 6 12 0x11b162af272f72426199e146b919ec317280afe7e226cf24695c055e10679c85ef6704050b0a31f43accbf9f8b12fe36202bf20cb3578bf272cb11faeacdee751e608795ce60244e1632dee32d9e8b)
(br 101
(k 7 10 0x4cac6bf24e8a917242f34251b8fa4c1068b9da2e5f89322c21a8e834f8a8a12832128dd7d173cd1eb124217f1d13e2c51e49bcea21d63611eb14589da73590bfab8cb3547612cf2b21bc5720e6aa0847c9723e2b410ea8b9e735348959172c4379d6734122a9ccd632f7)
(br 121
(k 6 10 0x47c51b5c4d926cf23a544156433f859218f86546447cd5eeb320267841cd5eec32428c9012029ba7f0b08f4cb3e3a0cf84a166abf08390a3224233e735508390a726527642c66b2b1)
(k 7 13 0x8f9aeb92168f90f08f9d9355050b43a2e8335d62283197baccc311e2c458b3c4719e7b9dd863dd722e47b99ea319e0f74dd04ea8507bd04ea995fc6c484b32e5262fc598b35197f418a8ac8d7464a3a8a2a0eb3f90acc41a428aafe164dc7128e2151a51a0d6307))))
(k 7 12 0x47eca9ea9c47e8b01145899d465a2715087061c6e133d538b3858a5a26b328a1e713a8b2e021d43ad0ca8bccc332dee1271314ec31014e49bd4626519eecb67cd45198649a1632e026782362651b3caa09359c4ceb1d053a028d42a6a10e21e7aa723e93c044cb3e8a13d6599e59d1487057c051f33e8b132629abdceb11)))
(br 98
(k 7 10 0xef074543dcfb5d0b32e91321cf710e7ba3c4d65f1564ab489847b3c67b243fea28a861bfc7fc851591a665e324c30e2478baab1fe5584c9e68a294c92645d909de0e4fd4b44c9fafc3c8a55f9132fd575112a264f25fd15e71d)
(br 138
(br 86
(k 6 10 0x3cb2c7f865a4c32b3cd2506031d049932cb1267bacdff1109792e4bd0eb37f8f70f749acc4ae5ecf478619967f12f49b3c4989b35c3ab2cfe44d9f1b0fe2cc4e56665dc4eaff0874990167a3e12c9)
(k 7 10 0x11b192cb4448885fc6c399fecb22233c8b99ecb2ea3d933d047b254633d96196bf27655a8df626f55126c983c749aa22264cb1ef113289d97e679932f13b7f86497464b3d1ecb2aa3fd93119e847b3c11ebf32992990ab51c1c578c945c4433d1e7fb2e3b01))
(k 7 11 0x10b23e2344a9d586a7051cdcca47b3c42479a0ea58c997947456184a946cf2cd1e0b311a4cb0e8a79031c7cfb61a55ff01083a55865997e4dc5faad4609f373fc93658bf85847d461c53747afc5188923d7ecb6782aafc4ed2f67c244c9e641c2cc8f5fbce1337222659214cbfc2fe124dd3f9089fafde688aac2ae0e798cf658cf1d451a2e2211e2a916cb4cd1602a5))))))
(br 72
(br 118
(br 156
(br 81
(br 92
(k 5 8 0x3ed0142c228ab30caa11eab5697b3508f558575ec94858b383927868771ae3ef5)
(k 7 12 0x8dc7c3e636cf14392b245299242c2061e8398c8ca169920e92c5ea623e92b2497a3e87a365210a42cca9913245c9985a32a51328781f8aef78f93e8d86acc1de3e4648d83886c7c52bec52c1ce22accf2960233d9653b0c86a16358ab0ee358e33542e0e49447e6b294356623e83ca483c6c4fa3f0d659014948ba371f43536bd))
(br 123
(k 7 11 0x45df6af29c20cc957843a2ea559a3c09fa1a6cfb5791517226e85a9c648ca8650d0642cca43d1728eff42d1b2559a644da8662917869f645e3245519678a747cfb619170f9439326524a45c9986a343fc814388bc34ff54d331959ab4434cf5297a25725286499eb0d5c91907721dfe4d4ff0d1064cc555a21a7fcd44d61a21dfe8d1438f8ada56a1a1c997fc6566cb)
(br 144
(k 6 11 0x6b9377dabc61a9c4f87303cd4ce649c6d4e558a712564a6d5e1fe8b21a7fcfc196a650cb6af11a4dcca7fcbd66990ff5e81ce3efb23f0d3fd66cb)
(br 151
(k 7 10 0x3d4cb08f17aff61a941f71b23cb96789724d962f447b3c4566e8761ab420c314f29b9b88ba069b31464c65f61fea9973351731906b4086b47b160eaf1194c8fb41c5cc655e0ae994784063e83ca481ae48f87515e998cbfcd61fe8d0fb8ba1ec50358ae651964cd553f7fc650eb3)
(br 67
(k 7 11 0x1665798b1742c24b078fa1e3154e18b0757ca44d432c2d6642d5e30d5a16657c1d0b62a3c13538af60e404619672556aac41d562b4851326515a4ca35660659aab58630c1963e47acc83a2eaf628599942b49932a2c7965c34579662bcab11a9b84c9949da4a8d86ace0e1670b15e15e6559865235870d3fc59aad5a2cd370ca468f30d3fd974b)
(k 6 8 0x29caf2ac18a5c9ed5e11729ae5570715e679254555629d864dd0d62ab43fd7a4948ba1a9b5c831c555acb))))))
(br 138
(br 101
(k 6 9 0x95a0f190cf8ca945090d28e6a4364e28ce627dfebd09f23d923fd1f11f2f8cacc1fdf247ccf8c8632643193267c648f8636789318cfef98d9191327c9fe1a465fead)
(br 131
(k 6 10 0x2ccab44d057a44e522bc44d0a38acd933509f28e8222651d049959847acd930b2ce4faa654d2f6193b071a9cbc04740abc9fa9c4d6719)
(k 7 10 0x10b579564d88699e9b51af423e4e4de32c30a3abe267b946264c98593b8cacc26ca35e84ca6cd71ae3286b1924735d03135788f61817aa3648c94ca6c238992e8ad0ba997f8ad504a354def1959cbc3de6e92854d0a9b89857c4c2ae2651bec7b8ab8991333d469b35d7a1372b5ee4abec7ba9d871b)))
(br 144
(k 7 10 0x4dabc3295118b5d7facc8fa8c0f2735389b5790311b0d216a8aa6ff598a89d55630cab51c9412afb618fb47c9ac4d255e83b936bd09353b15320fb0e6d74f946bd0936289ac4d2564abc4a8ee50d2b53b0d0b1b14a3ec7309726e3e4f8ff0d1354fbfd7a26efb1cc4663f0d26a8cbfd66cb)
(br 101
(k 6 8 0x495464a4c92950239af447d0a23ce247c9f46825e5e7bd4d378cacc9392e27c9932927928f744dea23ec926c7ca7d2ab9)
(br 131
(k 6 10 0x4a89351ae49489298cbd5c94ac308531652216361868540d1e25572af20220642cbc8194342a8d139494b1272f44e6e44ca35cacc5c847a8c38a329544cb34b95150e062cc92ae696ab)
(k 7 10 0x2324dabc7aa3240d0162903214f52e90f7bacc5e98640566202b330d1e4647d89589a3ebd08d7a9434650ab39484c994953d572a315e1ef37598899eeb35c91355857a6c85accab23e6b97ab95183156661a1461c9c5c9670347c945e95e558fb618fb978c31f6af7b85ca3c2e5f31f35cfb5184c94154d0aaf2ae271b))))))
(br 122
(br 94
(br 138
(k 6 9 0x27caf29294992bf3143245f8d64dc2d5e42c2065ec559a6426c97acc92afdee2fc47e729786495e6e9b67a8c9385294b64c9ce6cb)
(br 156
(k 7 10 0x113858409ed8aaf2cc38a0244e16ab10b26d5e42ca091b010a9a065ec55985cc3d0b44d9e9913e136b967885ae5661139aa7c4fa24899fd56f31025c8b967941294b37bb2c8f95e2e65e253251436510d59cd456e3e9792f658506263d579adee26c2b913659134bd073723e89ca59ea3)
(k 7 11 0x32c7b98b1b15e18a9959894a4e4bbdccf5195c8d8cf7983fa1ef733d96730f380aac5992908d35a66022fcb328c37b2dee3cc4db2d9eb905593e46d255fc2c26d72cf7984d529978830e69b92b3d4626af726a45d234dcc94db3d9709)))
(br 98
(k 6 8 0x1924ca944ca0e1e51379a9c528bf3dd13648812948ea5ac983abc479394552d9490111a64a144563a4a65a4552186a660e25b2913229d139cc35e6b3)
(br 92
(k 7 11 0xf932419e859a93215f1328cbf33c95648a0b245f9965188397cf957967290cf949f2196cf64a54bb2d0579d6527c890a5b294cc3455a1624284a154e4850921e89b2d9e2fcab12e42bcc96b2e021eeb333c679670964880cb5f214ef320e33e26ab20e7987ba5e5eb319e59b2c53afe528d)
(br 95
(k 7 11 0x2945254aab14a08d94a14a9a94d70111b649014a532f71e63ce3e2ad2989894bce16cf11a4754a1d48d9488d08d94a144760255a1b274cc8433ca7468cf7c82ad1b46a1b35528f71519b8a394b3d930925232df226cb35049789f2ce4e41e167d4c8f92a67f107a0c2d4a0ba13e59d4d0a46d4b2d12f67c759315)
(k 7 11 0x2363dd0b47814689a6cae286899ad023dd1f2d4291333c89c2cf73eabc1f30d04da169396ca5320f7478f744e532d6487b92644d014d8f724e1699049c4e5244e167bb24fa23cab0f744e730d52853a167bc344caac4c94641c90bcc4b94ea38f884bdc9397ca51ab3)))))
(br 134
(br 98
(br 95
(k 6 10 0x4a4a517b1b15e4954a2951e4a453a3494a82bd42c1c52bcc8d9418a883194a0c5441cb54a0798aa068106b1de5aa52a2ff11635c1c52bcd6699)
(br 87
(k 6 8 0xa50bd7bc6c46443a3b39409191ee43ce54a0f3395eab41ed7a0659ace459986294bd9cd650e10b2910ea52f64307)
(k 7 12 0x7992a36235e6a71073cd4e2829ace479a0e2f5359cd655a2948391b4ca9e422942728ccd50ead043cd55a505e622b414ca9deec31ee2b2798f894a1ca3bde1e22af77f8f74787ba334317a89823e533baf5ee1943294d19438f747ce55a47c478792363f39132348ad23e87a648f3cd2c4a51a5e94a43ca0aa24bbfd33218393910f23cf34b27287c4c2650a234992f4a59cbdde6b3)))
(br 94
(br 123
(k 7 10 0x25ca31466b3ec8a8570af250ee4bd0d5a27d4621452a6a9f10f2731f9aa5de6b308a8ff254c9152869da1630c95460ea2b933254d484a15e6bf04da171522735136a39c87f26c3cab45f86f4da8e4a4d4fb2fc8a831947391ea6e36af25a8a89b9292724a52d0c94a13353584dc24ea2348a9fd32cb)
(br 133
(k 6 9 0x52de69f10627c3c9fde644d5aab09cbce2628e9fc1c52bce42b328c8390790a2651abc3f9468d84969642c844c899a0a53158394129444cb5e6bf)
(k 7 10 0x59ae687070f2968a8abf4156642f320e2829ac4c8493293c945fc6d070998998639b2cff15096accaf3587f5f850d5e6b5686b2728487f96c4c1fe5abf799132fc4b66a2735123f2d4685fa2d2d939ac5f846a1d5a4f9fd9627caf20693afc5648da8a5a84c7d4701)))
(br 82
(br 95
(k 6 10 0x96d643fc24ac846cd61242cf78c8406133579a143cd0110a519e649d0b96a26b2404f7147157c8f7156799fe13251ee456321d453c652d20e8dc561622a80cb4fe99)
(k 7 13 0x6b4bbdc21dfe930ca468f78ca9c8c94e28d13283214b50938939424934690744d274662a564a344c7ccb4849f28d8084fa3e96a7e1ad5f3911e5788996d65130ab839324fde721858a346456d0c28d0e23ca38b92742d33251323b88d1398cbfd0e2731947b2c85883272652366a4e632f37bacc44a2a2acf38094145501908cb1971725a939434e6324b4fe992b21fc22686839abcdeec3))
(k 7 10 0x46b2c236a223546c31353e65a4d4f33e6a247612931132bd670b2a210e79a34cb0f33f9f23cc8746b0e6af7085d2d1d11e538fe24cc32ae4ef9928873cc439e6c307bd7c538fe879ca128d1664b572ab9ac045594b3dd8644d322ae930a7518539fdeec3043bfd2621c993fb2df315))))
(br 138
(br 94
(k 7 13 0x65a5e8dc4d0711335d5a54e0e1ccff13f35659fc648559fc8988340b3d5a4dc32626192579bb3d4647c7365a6c568a38985799ead13767a8e4b0b15a2b59628c7fcbd2517e47ccf518a1326271b4d822651d418fa6ea35fc6c5f966559472593be45984db3d4609ab3c7f3165e83cb4518995f87f578b37bd044d98633d4628d7e12f2f2fd675340865d55fe28c448fe96c1d5701)
(br 86
(k 7 10 0x55ce4438876195654d9f1947428d5715667d4c559ff418ca9423e7da5ec318ab332e829920e7d8f75993741cfb19e7fb2c479feb3528c32367fb2ccf8ec248f87f4969647dee08ca665eff10e5595e7f81950f3711943bfe5e935992f29ccf19e7f14e498fe13532a4d9f1b11943bfd96f9)
(k 6 12 0x10b4793732d079a8b341ccb2a655d060230c47acc8c92792afc35b2c618f74bd664957e65cdcab1962ac995fc6df32d0a333d7e2ad666487dc6d073f91b4064e85c748e94a0f73eacc83c7532c5)))
(br 132
(br 94
(br 154
(k 7 9 0x5c907949ac559e66590f44d5a7f24a518a30d6b34286b56a3435cb315f135694644c4faccd724abf79c2c89996949fe0c2ad146598c957a166ef716792864c9596172f32b5ae15aa4c6df632d2925e26de626d96b909f28d1a13e6b26d931b898f332c3ea8c26d466bc941dc7fa590a26c8330ab66ecf)
(k 7 14 0x3dd014a4ff430cf32e524a60240465a6e94bdd2a9b15a4dde70b19642d4a4050b4ac745585597f37798a165901196f7a1827d66a31293fd66f714656b3d1a32c4b52a9094635a3e6b8ff2fca359c0428e7215d291729bd9cd7429674dcd739851a34a119651b26a2cf25a32c5cbcc7a32ce62350af74d8ad07f5599e4f855d1d7ef317e7b91f1073767a8e1725))
(k 6 10 0x41ccb28e3e2ad038088f32c47a8d9ec32cc207017989bbcd1b67afc6790b80859c2cf70b946b3c3fc46ae4d62951e1fe8d59c066a7c8cb11a8ca3e65a9d0b1f69b91b65b3c9a9666592e81c063aad))
(br 124
(k 7 11 0x7f9571f1e655c04898ff2ae0229ccf8e8b93dc3ee365966e92b3c5999e30ccf9b8b3558cf47d730196ab4678c32ad0125244e36cf1439495b8d9fef7928cb46c9492f495720974da4e9549636cf22e8d865c6e3e92bdc948cf32c4d966146632ce3f2f4957255c065abd)
(br 142
(k 6 10 0x2928c932a5132c514a1e667c655a24ea5314734ccdc4a97e79a0eab0992bd8b290593cd5617e59a0e65bfcab4c879aac29596ff14665ca4995e838ca483a658b21)
(br 150
(br 94
(k 7 11 0x25eb3166ad10f5997ea319e3fb2c518994d503371414d43f92a5fbcd12ab12315f0b4291f2cc5fc2e4a0d63fcbd0b0d723136358fe85c953220e41ccb89d8489947399a8ad28c47d0b358cb2bcbf3fa142fe1725a0ae45796623e89a058a43c67c4d1f28e0e3274acbd4615e59a14428b34bcd459b160e0d667a8c9aacd9729)
(k 6 11 0xab2e43ccaf0872bcc30d649cf28cb3e6aad408399ee49aa6b34c93b33cad26ef305997f534cd054a1e64692f44c734cace52c5))
(k 7 12 0x2cc8d0870f2cf40ab43fcb965a0e20f292e51a1ac8732ca30a344d5615f1328d73412527f93e569722ad0e27cb37b90751a3672bd04cacca7468cf23e59aac8d2827ba94a997218a79ac9ee9956846acc41a0e7fabcab09b32d1f67a8c4d9962527fa356613559a363ef71460f344d65567f8acd548f8d6565ee8d5cc857b25)))))))))
(br 87
(br 66
(br 98
(br 156
(k 7 10 0xf93b476b24205f2205da11345eb30d5e9193e592ad1625e9ea10e8112114f594baf48198649ac61a43445cca40a4c58a9c9791758a3ddb0706497a8b89889b2489af5361ea3db24869f2bd192b129835c1cd723c5889ea26f564a847c97a64a6cc621aa112efb0f958a3c3a8f72c4963da9d8607564bd433e26f920e56d377dbb5271b)
(k 7 10 0x83ac48393694af44a56246d92f520e41c2f5371335c8395389b2636ed23223d9294c049484a61b075884bc1d294057a4a44d55a5ec059223c3ca04bd17a24cc947c945e8f744d5a2f51364c6df3151925e8b12f61a25249ac45657b0d226878636b84d9271364bb63721))
(br 118
(br 140
(k 7 9 0x195294dd1b24a136c98dc84458c6518a359844d5a589f451a96821672f41c18d86ad27c34b26a7150636188728cf7649533ec9b1378692f7facd3223c649f56220ca70de35acc145fe54d1e4091d4b39)
(br 133
(k 6 9 0x5e8bd3c9934108f9293780a228dcb44945e9334386a37210a7a18839b8a3839ae2761650e4de2ea50cabd24a96a6566494a1a4a9bbd59339)
(k 7 12 0x9c9f2b123610659ce60ebd1010b23cc1e72ad272928d744e3623647ce60ec90fb44e3617b2983843c1e72237373ec2c52651c1d9246c9932464ca413e6b9931b248d72fcc92b8bd27cc932c845388690183af546618bd4187fc959339a19fc67896a72813fc6ba02bf4c892d0428c847b9fe80a1b391023ee372d5e9391f64860220494c56272f09ca87454091e121a9a87457fc947d89abe52189c6d929b)))
(br 122
(br 133
(k 6 10 0x15d0b988a52444cf4a5933d4341932541d0da093d88a531511bae864c945ca531113e649271b9ec245285cd05294c9624a48f4dc47c945c91f071431275b94c6d932d)
(k 7 11 0x75146c919ea51099e9231925cd0529969090eb2986ac41732d0995cc850da08f71f4849925ccf495c362254d3f21b2b949fc499f20798685d1e59eb98888ad748a8b980a532d1423cc35321728793d8993d84a5acf4049ca229492f46ebf1564a6c5c85cc451b848c906319612b13e91b4e61a41c4e51b5291b64bdccf192528b983c04808b951c5cc04abca60e3e5298dac65b35))
(br 134
(br 94
(k 7 12 0x3dd1307bd4e26a31460bf5198e13250a79ca131b21229c8487f9ca8e52162519c4519fca78ac1c2cd3e3dd0151841a42a71069f0acc8539588a0ce60220e52a338907186518caa71468326aa0a0294cb441e53210ca4d52996c24ff43080afe4a2027ba434119e7bcb6863de369b236838f2949070bf92c05299694746d07909030d6b30d6a3194a0a6a1d5fe52a0e730b)
(k 6 8 0x7ba0267c247928a5c8d22e4eb110cf9aa32f90b13dd06404f733e8633c67d0cfe264ac9332d2766790135d33211666b91733d0650ce6162228da9c83a37152425fc2c266868dbde32a5))
(br 94
(br 132
(k 7 12 0x1470119e167649ad468dc4c1f4d71ae809ad6307087a7292a8d1b898329728313780a2aa3839ae22680994c9147839ee146b980a532d10343cff1954e7bc96867f0a38986b20cad1294dd4735a1a3614ea31ac830a71ad46b335e4b0b1064b60233c35c05921010d71364cd46486b44d032d569158d92d1fe2ccd7409441ae162e4d767b264a9b)
(k 6 10 0x649ff1521610732a8cff16248d46b99a8b91fe5cc1c146c95c8b37fc964242c2736d51a0f290c9518970fea39a84196635a8e1650c87cbc32687254dae65a3fe2b01))
(k 7 11 0x511f288a373d11e8dcb49e91ec917e598a08f9a9a772541d1e4dd3b17e59cbd077f8f98dc6492a6e89c2c33c3591ec928a24d1e7face0221d010f2889f27526acf06b2cc9da468f80842e7ad767b26120f309212a50fb41e131109330ccf9a8529ef37276ff1272f46e32f926a3de3211f1930283cd497d144bcd64dbfe024f52f44c9dc649ba270b2268391e44e3625f233de6f3584b262aad))))))
(br 132
(br 86
(br 138
(k 7 11 0x42d113e4bd20e8ca16c90fb3f9664dd073ecb3408fb26b078e90b8893509b40cb57a3fd1b2324dcbc7d907a99258d88f204659ba8c7da6ef721646c819ac4d92610ea1f61fd1f35618899ae9a9fc89c2d7a35d074dc8f20e1fe6e47cd489c2c6791b4bc8f3aa6d9279)
(br 48
(k 7 10 0x444859ee1d526528f761892a059f350ea7f8758581e4eb01618fb20d9f1d03da3c638099e0b30c68f80cec44e167522624daecf92b244352512d4ad0c7ba2644d3e1ef4335d2b353f8679357bcb44959ec94d889cd44d90622dae22c8359c9616bd)
(k 6 11 0x67a031d14b0d10e40cea6797b250cf8e97a1135ebdc5ea9c4bb3d019a87ba16bd4a8bd3dc4d53d2070b5ea9c64c064a19f454345e9927c89e4050b81c94324b34d91e278bd4bcd4ea79)))
(br 94
(k 6 10 0x89a867f10b1397a8a2b264a9b40842d4a9ccb44e616653e88592da1d844b687254a822b133d67292c2c9b368f733d152061ac8329e724e5258a9fc9c8b392c2cf2a3)
(k 7 10 0x2229b42c51a0e52d1557622b11291aef92c51e4a4f95193d88a541f62a4743ece5254785997ea31ea92a5a2ce3a8f858bf0fa5fa8c3d50d40586495928f3f823d931511e55cb47da0e5991f1d0b351a0f0d38853c745f91b4951e8386140e867f1ee3dccf51867c74e3190832fcb35188bbd455a2f1d47c2cdaa5)))
(br 138
(br 60
(br 86
(k 7 11 0x1114742ccea3ecc52cd0335067a6d353166e7fb24629f626cc513621e6a6918b1d4083fb243fb0c4d50ec5478c32764665eb31664d8fe5398b37296fb7fbe4186599b8fb18664c1e6a41d13858479af2525e7dc4d3625f534de32ed1da7c9320ff48d2ec542c838a329d139ccd57b0d)
(k 6 9 0x4fa644cc2c92a224e4a35891942c978fa9b4cbb47ca2226a8f1238ea65da9521a2730d5190d0a386c1e6a21a832cc59a645993986a8e16bd192475f2434c99289c8ba23e1ab1474c92f60ec5))
(br 48
(br 86
(k 6 7 0x83bb444e6a76ce47b945808b31470d52897a76b376c64838759c897a76698c895cbc48d467bcdc7bbfe02c9)
(k 7 11 0x25685a9442dda4650b5287f42d7a11d5297a64ce432672896289516649a1a24d56a50837f99255af4e3070b1768f9142c91f283ac58a4a51924af94a8f91c4a4a33071262c5861db2f2c60f390bf3261615659be58a8cc9480a171152a3c2adda3b5623b52a3e4c9032992718093986cd445c76a1d6664c2c388ed9c8ed92c654a12a571391070b3e92aab20e92a5242c9b9c83d6729b64a057aa3))
(br 98
(k 6 8 0x496329ca94284a592be4c9086ce54a2c6525e993072725e992136cf21d6d1febd1fe4e52f43a95f2ad)
(k 7 12 0x52c9452993071626489cbe447b254a5ea8c23d0d5297a2fcc976a643ed2f46d0764ab44e5114c88da5e9caa2997692a2044052b9c8fb406a2995e8409febd56a6c2224cd245196339838a51669992899272a52b61a4a489107a0a222ce729911b4a537518bf44cb34c93747b25eb0b0b11921667d9ca65da166991ae64c6c86c1c4c8ed59c94132b376ce54a3255b19))))
(br 144
(k 7 10 0x216bd0bd86b1428d624049b4c8c523a92a72a32657af50bd11155a55460eb034646ba26a1c2c81a6d32ed0ed5094a314bd17a62bd45282aeb2a562c360e14a92af442e728cc345089cc654a4a90f4e50135e4aed14a2e4795ebd54624abd20285c3443d2e4dbd48592e09b9bcbd1128a86d0c3fd372581bb5326d)
(k 7 10 0x26a42d46b926420276d0c9cc2d32f51f24c8b944485c0c8f265da9520e92851cd672207430a35c9af0b769f2bd17a8184c8b35ec35ee17a2f66b0d678868cf5cc44f93243268b1d19267cd602ad1122f61a225264a88093986ac42c672ed4788132420f595ec355ac5)))))
(br 81
(br 138
(br 94
(br 133
(k 5 7 0x92c3c59a7c2b4c94d90941a26cf1314a50d0c91e662ed8394727c52b264abf)
(br 147
(k 6 9 0x2fc43cc994c4c8f867cdd063dd663d50128e52be4c95fc948f9f6051cc2717ca7c678fec95fc6c4a4991e4678fec97aa020f2994a61acb)
(br 154
(k 7 11 0x46c3268b1f236fb272949922ad1b3cc1c658569fd0f83a5247d1323f5b08b46d0a2ac1c839062a9073e9e6730d0859c93764c044bcc95681fe0e899f67227ca487f56e1a9bcb440b24aa2266592a9f4bcbf07d89b3c4de364e44be6ead898bf839fcf227d2f20264afc65897d9e2646c809072f9bb3c9b93989a0e28907649fd0b09)
(k 7 11 0x2048dc7c4e52f9ba0c9c93747e3621f2546cf2a728e1eac98d832502552965ebf11f399093d6362829d855a39e61acb2721068197844d3740b3d924a46589bc059e2957f2d15a41a84529422fc7ab3d02c9309374a44c95b1b17e4065a8107f398bf1eacf40a84da1ee84a6e86c7c64864c2484992f540cbc569925fc6ebe9b))))
(br 86
(br 100
(k 7 9 0x4facc8fb3c4d96683d4c4950e26a49a1e5e272d710ecb3f83f963137532bbe432a6a3f8cb20c9b2bc259f37212809397d9010ce3ca1307a987f20f0121618d264e4ff093dc928797c831d5e127bb3e6e8f04f8fecb9d86ba7c848da42a3c7d9ae54535659fcc627c6ba3c425ae7f8b88f9356b87f65a270923e89be59f1b)
(br 101
(k 6 9 0x4d44650e978873f91967be48f89bac4fe4243fa328fbe53e26b0926a8cbe59f1b067c243f93e4259e799a835cd50919f195293919f197687f26e9dc6427e7613e7967cd5f30d)
(k 7 12 0xf28fcd67247d372a72f8cc0425f1335e6b0911b8f91b0bb2f8984bd064797442cd66ef90ab7da0e1fc9a880ac483a3e97bb633634787f5390126b073ec8f91f8ca9d0e29c9a8a52c4f98ca3c475358091b7c94ecf20284917539397d879272fb29df27f9bb0c1026b139464c2ed4f80f31f43d0e20f534fa0418d3e3b5354393783c343086342888a6a873ca3d62b3)))
(br 82
(br 95
(k 7 9 0x11e40b3c9d956892369786b1fe765588dc251915347b259e1f47b1fd326d1f2889193e48da22896b93b0eda4b3d3e2249693b9ea3d92611019d885d05014c8ed8c8f746d9220c8093f3511b9d93567b261285)
(br 89
(k 7 10 0x10a192858b9326f28a4261a05541c3493a16818ba7c769ee47d2f9b87bcb47d1626d3b50205532a7c56d1f9c953495ef0f86a1c93a8224e8fdae6a1f46d3b65e21a80c9cf7a990f8590926c2ac9cf742e2e3b43b64b0b086849c476956768f)
(k 6 12 0x2360e23b50d0fe328f23686a7c3ed0d9388f4dc5c4de3e4791986a1d962726d3d43589b8f91f4dd1e44ccb26e833ec248ca730d67ac433c7d15667a3e321019ba3c8bbecfec3)))
(br 74
(k 6 10 0x13d476227c91d4c91d1744c5492a9369924a8885526e5ecf64812f2ba1662c913e6499e9da3c419ae64ca485a4a88aaddabf)
(k 7 11 0x2fc2232742d660ff1d27d7e992223e511196889e64e85ac40aa85936b313e80afd3213699216b364888acc8db5c4ca5217592cb21e41d930b58a141e4d75f84fafd321138793e41accd708f4188f49d3ecb5884661e4f885a329f5fa644bd0798a8a26e524b485a2cf759b249c90d8790b20e7ca4ecb4f9ae44c26acb8dcc5922374108f6493f538cac50aed)))))
(br 132
(br 94
(br 133
(k 6 9 0x3cc4f89b20d9e44d1f52ce480c749ca8626ef319f3989cd45763650d134dd1f9cbd408153ace1e2ce3e202649847993e80992855f881aa6a159c4fc7c5393641cdd9f25)
(br 63
(br 154
(k 7 10 0x15b130b156d2c8d9cc3ea1a3dd0d56a5c89901869014a6873911341d5a41c67c4e729298441d5a9290d21aad4b886bdc89b3e72791e64361e32d371069ec4d9e44c92cdc92a2f0d7b91b32caf93e29e1e41c4d0758883c3cc994897c4c50d4b65c3c87c1e0285)
(k 7 13 0xa2a047a9b44050264a1433cf74a6264e63e47e3a4e48107cce49ba26f39eaca94a1467a961a32429e3e32653397ad7c40ca58691b3cc79a022fccb47d932f089a86528fce5ea4dcf751414e5946839ca4f7509b47b9e64b5113d8d90196a4a0c965a7e3e24af725a92c065e21a7aac496a4b1f24af77c86515a9549492c063a4044690a2164a50d65473265343))
(br 77
(k 7 11 0x12f47c9292542afc404a250a1e3783192591bcd7ef706f43e6a7aac44a90142885928f346a9c1bd0246c34c34648f5b0a72814b896992811f48d39896a9450bd439c94da25a86a9479a72f515a9ccd4509922366b253084dd028d4943995f4093745d53405292bcb43ce7a20e5222691c353780cd457d023991f4942c8d7352bb250acf)
(k 7 12 0x12f10abf0653c89f3e90f1969f42ac46590f10b2f598855fbdc1f4b3a6e8565897a157ecf0de4f97e1ac47d2f4b93eb306192afdee4d441a1447e8a43e6aad5888e9253d6728095b3f10d4960256c7c4e525a9939496523d6361e49c9548586c3c3cd0142afd4e0a78fa26ad2264de1a8508329e72f517e106ad9b85150d41ce627350bf4dd0a0d64dd066da8c959e8d))))
(br 122
(br 70
(k 7 10 0x43cf340445de6a712367a0233cd727f01a593d4a50142afc7b92953acc478928e642c0494bdc91a4a27e8597b3d7e12988a72f759b2438a224b9451e71130829e97112a90114e59bcc8319e1cc8f59b2447e5a9a9534351b9eb5d0ab1)
(k 7 12 0x888a1196963c88f46c32c44c2b10935597e29cf3405861743f9b431afd92950f3618d730d425c84049dca5732d13626e169a9661fc935ccf5924353d13b4a4ba7f13e809ae33d06404f227d0f35d013293d64cd47996641c2d628526a3267a23ef94d65a47c9acb430cbf968cf404da6510a50e5a36b24fe22e7993567cb45899ec94d8369943cccf428dac90bf2aeb29acb616a5))
(br 86
(br 142
(k 6 8 0x196632ac1027923e8d61a9d0b11a27ccb9d92f2cde655c045391e1073724a80a3d9226e831fd96cf)
(k 7 11 0x18646a9c599930b0f3428c2f70c3479562ac6b23c47ace6a2150364c042354e2148ca6a816581ae8d23cae23d066111e15c8f9ea1592cf09da2e617ba0232d9e5140fe6530a948b91f48e868ca156229452cf4528438c74342ac5f223429d86f71177b91b45d47196f7ab91721d4eb10651843d9fca787c04539964e40d68d18e368558b3e6b0d))
(k 7 11 0x11e3fc5d864dd662fd5626e8d9e6bf112ab859372063fd1481afc599035fbccab80826f5747b0c8fa3623692a3489278ab81afd9e2cc5fa7c92c749327292a8627ef350e3a25c612166b0108b9e665598f36193b3cd7ef7071968f38c88f9e6b30e2cb2789f3cc6d32ac4659172332346cf311965ce56255c659e64f40c9aa142166b255fb3e1aa5))))
(br 66
(br 118
(br 156
(br 94
(k 6 9 0x1670f40d0b404494a787a1680c7c949258dc1caf9358385d4ba9c6374349df2144831953219e4fb2cf30d)
(k 7 10 0x83b5c7ba0e8d87f22e9f2367b8f2cf86b2c8d845e36fb41c8f91f0123e478fe236654fc3596b11070f3434794e435190a786a335f0c643c1d5a3eccb41d92c31ea92a8243d4e45c8b22e4961ef7a28819f6839eac9949170c637c7c5894a46892a35333f10b2667e87a2c14f4356e1e0e6319064c9953ef78690745d1f15358cb414f199da168b14e324da41bdd1eb3))
(k 7 13 0x13e67a52529014a53251485a0e8f4a592bf10b449f21ae3223d921ac4f19532b3041e6aa1acccba2883a330f324d71ae8316701202cb4787c88f64b2cd78dac446d3e20f29878a2c95922eb2980af418659c961e8099243c5ec04809f69790140e86c99484cafc2657e59a7cd713e80b2c5f9861e57a2026bafc80879a3af53325868c327cd72162f4c37db263721))
(br 122
(br 150
(k 7 10 0x64bdccf23e378c92951229439a5247b25eeb314a4053294894c2c5061641e6b0164afc42d3229485a661e0971bd665fa66020b344c7c43e82f742c42c9918e8294a6b0164ae48793e4788f67845df33d11b7cc7c839e664ca50b27847e6a2ce17591e7292523ce3e47e02f93292932464a023263f3522687a3f271ae43d967f20279c2e82b1)
(k 6 9 0xf786853a3652b31294053252afc46c79ca67a50479ca61a2651ab104cbdc5067ab187858cf5e680ae41fd4a6491a404265130b14127d3264bdc2651aa75988121a99216809eea510b9eb257339))
(br 134
(br 94
(br 156
(k 7 12 0x8590b22f5f9e95927eb994a9c1f35f9e91394bdc40d4e3f89915c7f7bc044051f5049fca48fa36f93de860fa5cacc3f93ecb20e4e8584f9f4968f2b99aac41f4809f2af9c5964a44cc05361247c9c42a9e485a655f5384c8b32d1e445df29492945eb29a8595295d06cf)
(k 7 13 0x4a4185f294bdc65932ac89ba0ccb7ca52cf06599e79ac8ad43d72949270b9b890f48cbad1e63437cac419ef92e64a7996d14af92645f8feb965c042e4c219628e7bd0d4e4f90679d641c61e79ae562494f324ab9125938f7a1d66024050f41e5321))
(br 86
(k 7 10 0x3e50b11130bdc3e597011f2cf26a3c8309a47932e3219667d5c98995f245c635cac42e502888cf5285399f1114ef99e84694b3b33e021ee8fa3233e177d1f28d1f2a0a94388a79d8792e4c615c631950e3de2e67cd56339)
(k 7 10 0x9fc04f710b47d127bacc67b0c8c91641ccb35e363dc7f42d19a0ac43cd62678bf2e6163d8b113b5fc2c5997e2ce1e2fd3ef7a0c84809ae13e893dd6632cf361879c2c4f91979bdc28689a168388b3c4cc057e1125c8b99c8f38c8cb35c8cbcdf24f0fe85d05632d)))
(k 7 11 0x2e4478c947d9659c044a51b6782e63eb123ecf9689b972f71633de524fd733517210734ca415deec91921967eb99ac849c8b1192bf23e89b3e6e25e878fe5f91350d9f6d94826e1e8fa5c939bc9aaa69091f649fc59c92c7cfe494d6bf5ccb602bd))))
(br 144
(br 54
(br 122
(k 6 9 0x76a549919e3fa9453a344694ab309576929468929a54a203274cafc0fef752ae48fa522361fd730f7b99e2370f768a512e32a644ca3602bd)
(k 7 10 0x992ac948998e8994754a2644cae64abd2224064a2cc3289b42e82b19c89cac63242c79bdccf405322029946441d05730d101325322c48d19232cbf9390f226c94068699328bf2ad2a19f112167da1b392369cc645fa654a21aa51ae26602bf202c30a12661e80af64aed))
(k 7 10 0x405321cc65505622652a202bf29c8094eb146bd45f88090d4fb2d6232ca709f86afc5faad1a10342d115faad2aed0f3538f37b8f36796232a4a47c1670f3ce3eb12722869ab2e1ef70f34e61acf7a88da4a9f14f0f11f3ee36c923e65ce5dabd))
(k 7 12 0x65bdccf0cb33e6ab18692509f868c95cb2c3ccfe47b0cab21acf80ab49a9ee4d5624d53967886bdc86b3df2bd24a2fd321113ed1465588655c9031111cd2740d7eab2162072564ae52a47c81a4e40e86172bf85c957aed17e504f90f980d2ca09f3275887cc04ed21680a4e39966c910f659f280969196f9388d740532b1468ed1ee1fe022659e54ddabf11764ae52af5)))))
(br 132
(br 86
(br 134
(k 7 10 0xf747ccf26c9ec64404cb9ec74456a20eaf7a1be49686794f454691f1ee8ad1ca548ea240496bde86bd1ae47cf346d3612689c6c9dc7d23a8a321feb3a1ac45e83cc3d962cccb8a92315f4fa1f13809430a587b2dee07b46c4c7988789af4428ea1d489a94e21d4f2cb6791722659d0c44d9e6bc6c35cc659c1d6335)
(k 7 10 0x1ae65d7d43162ab0d72cd623fe027b8fb08d18d93130c989c6d9f3514e678b332e031d17a6599229488a46b11567faf4899fe47b25364ee320f758acc89a0eab031ac4c96b99627c38b3c6bb26271b10759bfe6b15))
(br 94
(k 7 10 0x1ae7f10d4d51aa725e3f855678d741c29cf27b9c8539fc9799e9b24bcc3d5024e66a54d423cd3e25ef3202798cf64c4d1f0c94392b610a143ce536cb0f3538b31967f16665c368633c86bcc67a3e2952386b2d3644c89a9c31b5c13f1367859c4d0d538cf2270d80bcc0ea2bc4d9e2be87a9c9f3fb2c5994e2ccc63fc1e6a85)
(k 7 11 0x7f61840447996a74ab0e3a226f3044e6af367ae47b883a86f358b0c22f357b8f75cb2e1aa508da0e41e1ab14281ef0d61a944b53d52ae435cf39689f35d073ce1ab138813c9552b0c45cab33d4ab91e6186839e68586ac4fe102648a752ae44b50d79ac5360d744d9eb11292c60e23de623f0f88886c4d9eb90ee22eb3ac51e445073cd4ec320253853bcc4066b0742acd1af5)))
(br 138
(br 86
(br 89
(k 6 8 0x9f23f3923f071921362ace562265ee8f17a2c66a3ddda3e4bd17b353b59683c349da4e1e63e4ee0e23f399e91941c8c82bac6725520e8f9e65e4bc97c7deeff)
(k 7 10 0x46c52881a9d135ec3458901648b13dc54e6b1386889bdc25e9b319261c4c989be636cf222227391e57a1f22f4f30d17a589137cce58aab03324dee14cf71ee930cf24ce264c4df247c7f17a7924c5e92324ca57ccf476a6a49bdc9c9274c9357cc4e1acb))
(k 7 11 0xc30aa5e83dea655769390f59c9e43e9015ebdd8ab30ab628f5434ed5891329c53a157a0c93d656b1162fb0f59e9eea761c6c1b4ed5888f23e7dcd58626ced59c44042ac5db196184c8a9c6562ed59879166855e8992c4a53251d2f42ae5a2663a4e57b010c31624cace1e6bc358b0711952827697a6632ed599612528519e76a646189539a6a5093e7f2523de3686a6d7acb))
(br 66
(br 150
(br 89
(k 6 10 0x3dc9323223eb2b11ee8f88f91ab11e6f7868358ec659e7352047b96235ae602bd1262e48d808997b8f321b3521a7ba3562f52322c5022c51eed20e43d1341dea4bcf723e022c4bd41e1ac5)
(k 7 11 0x86af4b12e4648f90f93cd070d21b015e86b18a8f1ea4d43494a7f8698a83589431369acbc326868dbe42a9362f4f98d8a5234a1af4b156c34f55cb3c76a02136cf1fe1a1370110110649bdc90b3d4b0d08bbdd4a4c82ba6d9ef55c85297af702b973595eb3c33c9386be47c87b88d35af5730156b2c7688c88386b2dee4343d58a21f471731f86c1cfb08fc3d077a90f3ce1a20f5f76a3d62c3))
(br 144
(br 134
(k 7 10 0x14e7699e29ccb7ba943b532b30d7938f7a19e6838c38dac44c90746cf358879ac529468cf23e67c6c6591979bdd4ab9035ae68e7f8a733d1b1e4a294af7a18f73b64e3dcf314e5cc6d36bd0ed538126a74c8a75ed0445ca60ec5)
(k 6 10 0x41cff0ceb99aaf46288d589660c52354ec30a761ac6360b35887f52cf448d621e566678cf6595f256b6d65ee8d5cbd4445666587bb15197f83253662af4b107fa9e567db0e36ed))
(br 118
(k 7 10 0x19e27b1b65ab4a71feb30ff568838678fca43163e45c34ff59a1c86820e1acf32d5a30c8db154e7911911a62a328b2023fe32555988cc1c839f621a4360f5f2f94f1b61ac45e8fb29d8615b1917a57c8356c359645ca991f111369a98b0d0c51f46293255a9c6566f7)
(br 122
(k 6 8 0x86886bdd4ec318a23d293dd1a2648d3144cbde1ab30c99e8679e4f7264a58692921f3d40495a7a86bdd1ab9)
(k 7 13 0x44c671e5630b3408ae7fbdd1b089a9e362b602c512b8099e30cb38f98a11b0133c59ac47f9621e659a34638f93567af46788fc1d66c53c8ad19ebd0e229d1ab1315161725e87cb3cbd62c4c1728f17c468e262a9d86b18d859be41c566b11722e596077a1a9c308eacb20d86a513611aa7618569728d1e69b1727f65893d7c813fc0c31fafcd566bd1f25897a29d862c4bd59b15ef0d)))))
(br 144
(br 60
(k 6 10 0xb10b32ae3a990a7123659e6cf4c8711ae0ea1d63aa735e0e9962c34388b10febd798bd65829c7b94f0f46ae479ac6220f74056629d628d14e58af486a36c54cbd411f62a9c62aad3213986af596ed)
(k 7 10 0x1964b532bd3141e6c31e6b93893933c67ae5963dccf1437bb0d3214a7162c342ac97acd3246d0d65bb42f452b160e29ca52cc8daf5e6294bd658bd0fea52523cd0f88a35722cc3dd672717a5c95659d0d32f5))
(k 7 11 0x19e234b111a2cdee679633586ab46595a558fb32e362b4cb196f715acf19633d5b3586af430d6241d112224db2d723ec4ac445e8714ac1d56ed20e769321328d59819f353b6728d5c8f341c9958bd486845dea80b0ccf478f533cd74c87bc0480a1b075986b8b1265ea265397688d11eb12660307558c9192cf26aab159469311565999f595891333cb35ec355ac5))))))))))
(br 123
(br 78
(br 101
(br 138
(br 97
(k 6 9 0x4e48c9db472334103a9fd5293a3329129a3a0229e8b52c678ff539ccd494a4a8fa327a83ac654186c6c5f8bf9391b8c867c45215491f19e3acd43ac9cfefb)
(br 89
(k 6 9 0x264bd1da1dacf48c4c678735897b09216ff0ea4c9625e8992c552264b12f496a569cbb616f52328b8a926a88a8327464878ff9ca8f0b479272a50b28e9ac659ea5)
(br 94
(k 6 11 0x109244f513b42ece404f59594912252d844e5017fa133511753c2c84c66a6731355387f4b8bf12335123194588b18d371313633c874889ccd41b50ec98489cbb5ea10e45a6c42d928f1c54aa3)
(br 88
(k 7 10 0x1273fbd43189b21e561b4f52023fa3ea673117252f5139548e94964f3bb98f5294959cc9da57630b63f8a55fd4e168309a98d360663b4c931afd171314a8481b97e8a3fc3397c7a94abf9084ca2ebf36817e8a3ec4c28c24808b29468ef53fa4c404c92b63e1930922ea54789c993092126d3f89da949dc24f544d9ea3)
(k 7 9 0x122c92227689164a4c405ea28d229913b23253d4ce61ac9d99317519172164f498e949464a8f0b2028c93b515d32b41a9476932648ed11976a64c98994619219e3fca5db132224c91976bfc3f8509d62264c2526ad)))))
(br 122
(br 103
(k 7 11 0x2530925290929486260ea6524e792872188d1c74a164b5298682cc36432b2228990b5e9132565ea5249d2b76c3452c2d115c9132529aa232726a89a3449ce615c5299d470b59ce42872f619664b485c24a1c856242486ce5215e939139a1a1abd29284ac4a49434ae72b39a85897259d0e230f)
(br 89
(k 7 10 0x4e51a54c4d0b093ce61a4e6222f6120eb0d4270b2f13595a2e27294c35094464e28c9cbb6168f252516229589ca34a989839ce616ff162293395e84466a96ac488a65524bc30e5f592431109744e4244d2b9ccd51a05e9333992a56969ce170f)
(k 7 11 0x8da2ec32f426446c455222276a648d5c88f1fc9ac3d1330d7a972be5ea2e4253921f2db8886a167fce5da4e4e94449ca829b27288aa47f88d8789120d7e0ef433a48d21ea91edc496846dfe9b42e72edb484ac99c5c86c3d2eb92128bafc87893c057ea32368bb0eb6a5)))
(br 118
(br 103
(k 6 10 0x119119619253a64f111864ad4a294b924ec39c8a530c45e7295ae4c9a2c3464874c9452d27488b964832d0c9b56ca456c468a1672b3264313)
(k 7 12 0x3fe73252262f58622286d1572971112232d48519a38a0c352d485199587fa2e6708786887858ff8ca2e8311e5a61a145197f946bd1179289328c832361a4ad171de32b930e72a51398c93992888d0e8a47d8626b454851f8980b67511b25a1a320e72585ce451e1695c85feb3))
(br 134
(br 82
(br 162
(k 7 11 0x3a447ce4972232d12e418ca4b613351594e4e93287717e8364c9c1864197c5b9c90f12ef321e8ba56b996a6c5198607395d65115c93b3cc418ef1733c45ece45c45928d236958599e71f1271b2232727279c5c8b97f2b3a91b4ad1622f434ae1f19)
(br 140
(k 5 7 0x79c84a1c3c908bd42e72ff25a90a732713779887d955945e86117adbcc55cea87d0e6b09)
(k 7 10 0x46d9e9d853d0dff3925a9ac24106cf2fed2106cf51c9c10f51ced279681dd473b19f270c353bfe721929cc9d2521e4ee2f2d24e8bcd6135b1434d61293921272879e72d15990a728d10651a1293b259e50428e7693cb4aba1e0ef3b51ce43ccacc3e5a2a59309ad83da9c20e2e45cbe20c9b45a5c4da6aff1434da6b092969a93564c9ed32f)))
(br 103
(k 7 11 0x28e5515a5897b594d827335588ea7f3ec4c5e94794a2246487aa42a8fb399a93925f212869cc942f48d9ccd6b2c312117a46ca50a2232d2429ca364ab91923ccc99d93b928f31393fcec9dd6c9cd4c97a77579ac244668e49d19236b226cc3232753cc465865cd1c465e7595e820cc6a11e44ba731915a15a817991744e73099a87995b132323cd32c30793aae6224d47d4244e5113aae59345)
(k 7 10 0x26484b2444d36bd26a22264d1484cd54e1d5454d57ac312b6491a42ae42f51e133450ee9189847ac448af6120be17a8d87a144788f46c9484a4e8794549c889cd1e755c87997ca29d43ac7ca5959a18849d48d9ac3c44535a29222465e287594d61ea7619090a3d765242521b2a148585b122849ce87250c32a8fa488752f61335141444ea287114c839923435ed15feb3)))
(br 94
(k 7 10 0x1454db3e262cdfe3fd1342c87a564ad17136819c9e71952c9426d274654a28622f434da9414a8f939feb392825d867facc8ca4256d199ca966b01059a1495408f3516b26488b1473b2731921e97a2e9b2cb0b528c33cc4d899c3cf385a948590b87897a6de6cf079cbe3250d2985ace4a33c0d6a5648b3808cf2cde6852b6167432a667cce3233e273909b5290f142f367830e1f4959c966b09)
(k 3 3 0x1092ce4d566cf))))))
(br 97
(br 121
(br 134
(br 77
(k 7 11 0x1471fc4d5419ca5b5b12e54851a86721fc5e8f5039288125af925abd429112f4f96293949490c6416e6e4b93f378391ecbf2d52d640a53790e5b14aa39c86294a6140c850a537a2c6794a44a8e5b4f25a94943979479286f45c29eb32f5291350c3fd6e6b092222c8b3a091a4b4bf45d2f25a46cd6122228d0eb415c837a94cf23e978c892a374146442cb5f345)
(k 6 10 0xb308f9fca751845e6a4265e59a9e966b166425390d6598bf2d1672f14629cb3a2c7eb67b15b53c6c1457c94a5f899668b))
(k 7 10 0x59be44d94e59c24538fe45d3622e6b2268bace8a1acb347e5a14e59cd42cd399ac4c5f94e215034d87b59c961204dd65278f967254d602bd27296a6a2fd662273514b250b32fca78c829cbf258debd232a592d15f2c5))
(br 141
(k 7 14 0x1ea8698b390f645c3c0faed3150a4cb2440d2645ab43b4ad678f522aad579461da7ace42bd3276b24befb089933151330d4888b9154cc3592bf2b6a187cd0c4b878c90910eac98696d3226a0c70da2be446593155183796d5a0c543593033da9c8c9ea4661a7c89199e17cbd2e4a733e8a45cfe850fea39c867bb50d11347df276c552222c7ac5e1e206ed0a192a1a969138abe55a9b)
(br 86
(br 125
(k 6 8 0x4d4948cf9a894b3e5f0d0a39a8a9a9f134de53150cfa2821d924cd158a33e2b110b9888a1d165248c41c54b322a8cb3e72ed)
(k 7 12 0x22aa724a57acc4d5193148cbb64644e2a44c1fe97437c9666b123213435390d314628fe6b1f29c8cf8897e2618b138193524681c64a931424af93b492a8b1189b3d667b06d3e43fcc51fe2a7c9ac76843d0f353b62a4e5f25f899668b0cf929291673580a2249451c55f276876a127c9354a4f99ca228b0fe67c5e2612f86ca443c444e64aed0a392be6069b))
(br 136
(br 125
(k 6 9 0x2e49f9fc59b3c8c8b34fdea5f1da8aa2e1fd39678cf1fca2cbcf54c8af166cf3da0c9a899a284cd158a1ec9aa8e2b0112151452a8c7b8687b28e2ac9)
(k 7 11 0x3141fcc564afc62886a6686a70c580acc3d459b1515808c56491721c45602648b329e7299132454c98ba8eb66b123678a51fc2a5eaff898629ea99206cf5987aa668999c86b248a8a2b14f5247154cc057e8b0529ea2a58b0118ac98985799f13418c91935b0c5435933f40d4e0a93155f0143c4e62687b3d667b09cc4d068792307f80c0cf62068ac05469b))
(k 7 12 0x599f6c50b381c54245664e52128264d15f70d21e4e5f6f521a2ce1e2ce0221a818fe3e4a1c36b73929681c04d621e80a9c43501a198a8caccf644cbf045647015facd172515e2b6af9c89cd6c7f8f84351564d6d4e22d015f88ac953921e19f3514a7cab63fa2d179cc4c9c897c550d80c0d361dac914b0126a52903769ea18d192849b8ace5f6a3)))))
(br 89
(br 121
(br 134
(br 132
(k 6 10 0x1d43890f42947929228d252a90b95ec6416e861ec8b8ca9411a9105bada969e20445ab6a5a44a589cd416d9e4b91e3e47525f2519e5fcd4ae9b)
(k 7 11 0x85a64b12f48d929192354b39096256f90d711468a084b16cbe7ccae3211a770b68f11a974dd14494c54d67224a879dc9796896c44504f9489415cc9448b14878fa13f3948cd47a2225b15f7ca228d15b8fa1e6797e2f50f4ba6c489393e54ac51391f49b3c8679c4857ccd68b13))
(k 7 11 0x23ccf4dc249285b1954a22e2449b296274514b2d7c9352e4a51199ac4e0210a9b2944dcd418cda5290b5c93551d2f2066d4dc9612bd1013e4b6404f9a289ac052214a808a57cce488cb42654a0b6a57484c93e7d0f61ed3ea57cd1626c5))
(br 116
(br 122
(k 7 11 0x14b29259e4a9b0a2c458a9387f97d375b10fa58524ef0f4dd0c4854ba3826e87254b61e143a0af5299cc4c4a62a2a52f8892d8b9474e626fb21e868ed54941938bd62cac8aa4e958bd4564a94892bb4cf0ce369258792351af451ca6730b)
(br 132
(k 5 8 0x7326d2f8a90b92ac449c67c2e2b1111396828b4743d37230ce4fa1e0e771a3c2e4abd)
(br 137
(k 7 10 0x9ca8aff11a5ec3ccf2422f4c59684c9564a4a62a4852d07b20cab25768ed1114a59e8121e4f95a9910f408ed3daf68aaf08ca04938a826e8b0d137157c896c5433d374576a44506424e493d14a0c861a0ca8c893a0d148b919678655ece64a51d454e62aa5)
(k 7 11 0x26cfb2522f58a04b92af6332b1f222aa35150227cad4c89f5e87dc548abe52246428af995a170d27a4ae8b1514145e565654185c954b27085a56992f64227319257217684861675121429549105b20c9b90a1695a961a1633943c0b7432f672a50ed9ca464a0f64dc0c8c892c657e1070d25325a1cae8aff))))
(br 136
(br 133
(k 6 10 0xa32264a5ea21a7a9d4da314a53b64221a7ab3d47390af1ea46a3cda2e4a527c40e42753b4928daf54cd1c848cf51ab44264a22b3d13349495eb0f)
(br 125
(k 6 10 0x132a30a37684bd1e753b68ab912d515da4d4c52952119f453d831a7d47130c64d9530906723e465165e4d43dc853e1d4991326728a7b2468fa3e7227d46f5)
(br 137
(k 7 11 0xa52344b957808ce9b2723fe023aa2c19ec59c87cd16025b2023167209f62ce44698b4b358a545a648483aabc81b3e8a22d039086794a753147f8752368af59c8a59da71464a5b153e29545314a2bd6027b28a9a952628c50c5424da7b18a5b5785b2c42db3d36ad13e27c8c8cf9aabca53d9162bcbf33d36a3)
(k 6 8 0x4644dae48ac9c92c241cca2c9d1a0be99242949ed522348f116991327b629391730f1155891b014dbd44264a1364654a5c9d426e8aad8681ec9b57d160303))))
(br 146
(br 133
(k 7 12 0xaf11a3aa5228d7a4ca44a514a48bfcaba5a55d4351e422446d4b51e2949f51ae41621f9cd1e518215469f2931528f218984797a11b474cce5feed0a78369457b3976848a2c7b25a9cbb5325250f1da56d4f0d625d0d7a4d59e94ce546f513567856c0e521b491171369234703f39c3c17f4748a1e4fa8d7b09)
(br 149
(k 7 13 0xbd232a510f7681c69e4b2be1a3b4a2c3536514ed8cae416c918b91780816d4a48be62a4d42d922f986c9c869013b61e4887cc344dbb68aff09b2361e8abd476a9e7a95e575fe20276bfc76ae6320f9404e6ff6282d25b86d6416d222468ef9122586027ad064e99076b3d224a48ca64ab92748be55ead)
(br 129
(k 5 8 0x12745cff15e4698a4350947d2c264cf7c9da1ed5e3e44251eb14dab42655e52a4e25ebd4a61301)
(br 137
(k 7 12 0x13922aa385b9c8a298b39a59ac4698a21632234c5a59ec465272fd228b0d6498c53d87c9da99488b133d36ad063578512647118c93a7252a353e4d42aa13190bd19e4c97b5b9ca2a91294f62fd162fcaf0573db3d36a3)
(k 6 10 0x4dabc43d36ed02dce5da80822c5badc04c511e9b8abfc3fd1a2930f4048788d2f602a34dbd415f5b9a8b1294cf2b6bd8c848b3c6797e57af45894a6786d0671b4a3475ea3c67ab53709)))))
(br 86
(k 7 12 0x45422eaf15b578a389b3e723fe3226d6242c9125685bfd1394c3422697b3e6a10bab8b687cd4ea05b67cd48aa6d63092722464e273358984c99f13628c519e9b0ff4ca0695cbe2af911928729119919199591985ce5fe51626ed)
(br 81
(k 7 12 0x2929b87bd49a9ea8ac0480c0c4d4a54254580bec849da17b098a9ea8182f4f6af0bd8ca7c2327ccd4f6cf162455f2434f94c99e50d274646793e10a3c9ac404927b57cd57b5b8985295e4fc344cbd47abb5f64d4588cf5297b150cf27e2a19f139a89f52c34ed053d0246cd59e49d7a2f48d94bd61739)
(k 6 8 0x8cbb44665653df70d2bc456023ee1b271018a91976a0614542c34a2bb656ff062c7e2a8087fb148788b90aa6560b920c919cc35f6f5)))))))
(br 95
(br 121
(k 7 10 0xf924301046be68a96959146c990c34137174651e809210a53e65620c429cd1a14a67a3c854dd161ab909b628c57c85296c1f27f52a4c3f90a9b19e7ca8e1b1306b92a6a24aa5858853a5351233193f48e07254d9254d449450e072d529473b0f98ba6e1b09)
(br 81
(k 7 12 0xc94d4e9085c253e26e03252167d92724a5c84f99327a2c6df244d9e1928cc2cfb0f94648d4f88bbe5931b1930352c34296162e452c4d3e64bb42167490b84a7d015284453f0b67bd48984893f478587ac2e2213efb2524c9da52c2c42d5e42c85ced4ac974917117471f2529ea464528faf989a7c4aab64ed455794a89b263715)
(br 116
(k 6 9 0x830649b51b8aa4c8a82f68af9454a08ea4ed36a5958919f3452951564c0c7a8f50a58a8917a9c5361daa524e47c5526fb)
(k 7 10 0x11549c2c8a852d15157c8ed25285c348b4c884a2a26df2282426b29b52a3e03032021928aa4e161170d091a3d3701818c9136670a5a2a1233dea247474062a8f7dc44869fe8982f62b477a840d7a910cf429f32b4d8f5042c4572cf3e47f9ea6790a0f95794b2b3248ca16914cc55271b))))
(br 103
(br 77
(br 121
(k 7 10 0x14309145898a2a5b137491926b131464796f7485718d432584af4c514a514a28acba56d84c942a50996a32a5588908c59cc4c4be4a1de27095e85e91b2512b466436508cd957a2f6b2465f288d15730d)
(k 7 10 0x569ea46d113a4e6419153d47a8f548af5470b1da888b12f5d21dab94255afb14b17a7b749173a47b568bd1114d61a76ab456a523b48abe4e94668f2b087abd0a17b2909157d1dd2638d849672e945487a728baf54713))
(k 7 12 0x1725680e984c54f558a8e1610986ac4c512b42e1ab979a0c10d5ccae0610b46e1a27e127aac485919434f5a1af5461455cc348697b0979a3c5e90d31506236b94988ac2c45616ad2062da16b151c4c84847ac5ea1ea50c3d58a7b579453b4bea16f55cc442c4a52871122ac93b55ee9025f0da2b24ed579453b5724d612ad419131354555b092528889ca43117a88dca51928b1176ae526fb))
(br 81
(k 7 9 0x264b17a9133d5191372576c8c8d886c9626f909ac4df23ec8f20642e2e835289aa9c9aa8afb26aa2c4dda20c85a9c8ca16748a78dc4c4ed3e2229ca0e2efb8ab248a9f246d0b22e52d0d1e3d4f945481c049a90b8ab254e325017d9093d49a9ea92c0481a2f152061649189be536bd)
(k 6 11 0x76be515076b251e1d31323e2b0b14a23e2a28a3b6728ab249194a97915569152951e314f71114a45592e941bec7c891bd56220248a8b031f240d1f1b24a969eaa28318f71387ba57a9b)))))))
(br 84
(br 118
(br 92
(k 6 8 0x9326c87acc8598624c4b94a837d90520b0b25e3d4759cbed66b7186272fb30c4aa0a9b67ab43ed6e25cb3829ea23f052371910fa090f96c44599367dce54aa3)
(br 127
(k 7 12 0x12b22b0b043505486072b44d6e5fa2c48d3e5fa6c8992920a94ab4e93d91523290ba53650c4dc7c3254790a2a15a64c5653138db0c8a9364588b81845c3d219588b0f594a0a43d21415172b27290c2d6e12f8ca530f4549183ac3e562b63e923198590b8ace55a141879232b075459394acda4ae1e48c6444cf648d134d90f51e162828727a9995c85d2b3)
(br 71
(k 6 9 0x2468abec5b915748b71070d9ca94528bf5192b458419154894ab72fdf72702569da0e2ab72fdf621f0b22a4a50d9c9d32b256a7096d0e16293234bdf64bc87ce4e995a0d66f5)
(br 57
(k 6 9 0x1f6c310d81a1611594a16f559adc1ec41bed8648d0b22a4f8b39cbedeb112067d9661478aa22fb61859c2c2fe4f0330e1ae926e8fa4e3ecb77a8648cf488c951bed871b)
(br 43
(k 6 12 0x136c3223131864ad66f516e74851afc95ace1626c8349e0626d862cc7b2b407559d1d3b908cf4566aa0ba42947590a5256c46270d2260c98190f458ef1361895b3c8fa1e67b0d371b)
(k 7 10 0xb77da0c41a8c4588328e16106b728df7270be17d6e749110a364ce6162fc4e622b305f599514e506b7192a37dbd49495a0a559d05d288c4c4a62645897a72b72b438a26a37db0c15ef57d864abe262949ba445799f130a75bbd5263d467c4d462b69ba9c318ee4e494b25eafb0c943c754b94a0eb354a5418a87767c4d871b))))))
(br 122
(br 101
(br 70
(k 7 9 0xb34d5292368b8ff878a324458c3e1b3103fcd61ae91357492f3fc95c3d6620aff10542c36632108f59905324b198886b2459ac5321670f4d5d32d19288a5246d29252ff0ea94c3586295724bc8f12236bfc86c3d6739)
(br 62
(k 7 9 0x2030520a7507588a0ab7101829053aa644e535328958adc6e1f59969012247582a94519054ae428784c9e48a9942ce4305ae92b404224a58dc3e5ab1061a64fe264da1250f3d88b5291b4a461c352e1b43aa444d6727fc3d66c9)
(br 134
(k 6 9 0x1314a42cd63351574acacaa30f98c14878ca25687c860a445920f64191648bfc459664ed470fad8654b490c14879223688ac5d3b51b265ea5)
(k 7 11 0x10a992527505fc6cb90eaffb4a944b8b3428ff52b2443d624c93123d922168aa5680a1eb121623e2e1fe2a59b250a098a162e8f2373510b050de5f9722fd0f8d9354b2d12f968a51fe5c9d53d8892111e7fa373d4b60a1fe8dcc49595398a5e9dc5498c441cc5f2951e22afb14f3114a8f8d9312cc4ca768f7fcf42951e2b28f8dcb5926d))))
(br 89
(br 116
(k 5 6 0x6d14687a349aa22ff27228e6a858528db594d6570d)
(k 7 11 0xff115949217f93910653c861b2b25a4e61a2730d90bec2528d132a51f685b2672a320a415293d9314b464ca616042c565282cac5ca0a4a52186bee5e21a0eb0b7fb24434ea256859f6912167d9b4a346ca672b70ff429292e4ff1f65c90b7fd74da2167da0d01106829932907b90a16ff3e87b3ec7d9b494a8d0f4683ac847d87b06db4c2c90beceb3910b1314be96fb368a551b261b11))
(br 97
(k 7 10 0xa33a446c445ba2289ca474a2226529918e913294c4626ff25288c344ce227491148d7e2527fa1b113a6268b0ff74939888ff2e6469b2224bce9444fe1949e91b114a423622b91322d2b74d4eb0d9c92f1cc97c344a473888b7869fc27e8d94a1aa364bec948a5234949d67247c9ac4e1e1ec8b1263f91751bec3f9464c51545afc9e91a86a9d931b)
(k 7 12 0x8f1324ac9146e5223d1b82adc5893221ae913f1b5fa6c74852ce6225c83da1a36c451b6489f28e455928b13e64c444d5118dba57e0ca47c8c6492d32c4c9688a8925f8da1a1927f479729325a2228a9fd1e25c296a63291e7f2a6488fe8b8690544572835bbec265294161a4352921b0b21e64c6d4e18d1b14a64c34b97d8992348887b45636c9088a7cc98da957ea3))))
(br 130
(br 86
(k 7 14 0x16918667ca44199731166618c379898b0d975124e455871b09333d6633ccb84850d26b35788b166cb25ea1bec98ab247c6796743a8c344592f7d9962cccf8488b15e3f946fb32e5a8acdc7da2b1b61994244af5b884b3c9359a3c22d6e11f8dc558622d2b5986192659c5596ff09332d2e25afb126c31f679943236c396a6c0df2d49b2d9eb9)
(br 70
(br 101
(k 7 10 0x868f1cc49962852631120226329435e64050f0b394a6e86d4480cb4cac322221f514854a4852b0e661c3e624ad2143d66ff2224a467c651119f2b9992b2ce1e202959fd0f9688097c7f2240be9342b3e42b9)
(k 7 9 0xc32cc2cdfe7b21a5cc2c8689320d72fb2562ddf64847fcac84972fb5990f404fb61cbc2dcbf529fe5c90f61c6c46c809070d52a124a445c351b6192919e98aba855cbcc59879cdd0d3fd8630cb3458c38d820d6709166b930df711))
(br 98
(k 6 8 0x3fc8690126dfec30ff2653643d871b1f661c44ae9274465a30e3604cafd0653cc4a0a6a1174f9690f98b0e1af3)
(br 82
(br 134
(k 7 10 0x30c3dacd0b14641bec5185bc86063ec90cad6661cbc61c6c3ed064fa031115126a22e6f5961a76544b925ab48a3266a28398bcc798834ac95d052d24e8d927809e7513690151941277511673187858c3c57d474be629dbcd0113158a0e42cb)
(k 7 12 0x47c598ff659e7191663fd9646c7f962cba0cac798b716eb33cc58b2e568091b202cb25688997318a94721e79c7c3cccb90cac518fb2ce8e2ce5679c66ba7d1fe21eb3166ff256b99781b65680a1e8f119ab92b87bfc8ca12b96588f2e465bfe221f651a7d0f1972b8dcf40db2b405964045993e80c466e4ae3644446d117da7d0f083185972b0fb5b99688c05732d))
(k 7 10 0x2e4c34ad0119661c3c579fe61a1223e7da36c3196ff426ba6d0b13cd7e658f340d1b2e465bfd6e1e680d748dc5586236c30cb93d759e7d0f35f9096591f3ec93c6d6e236f30fb88a4f0161820d6e89202cf445732d)))))
(br 134
(br 82
(br 101
(br 140
(k 6 10 0x4e4c92870f26455e5664a1f171264bad21bcff106bfab9414888330cb3879d495a1e2a6a1aae73424499172764b3ca8921286a3c3c1dc8fb19364ace66d0e637a6b57988b2ab32f4d612f3)
(k 7 11 0x7b2452e4d916c30f645acc2d3274adfe87a0c3b91e23f3b45cde1bd9ea312ba0911111aeb26621933107764a22cf9088ba77418a9094566a691064e52b3cc8d88fa5b252624248a643252623d666d0ea79957485625ba0c863cca0ad220d220bf1787a42c34b879b0c87acc49d663cd86c91329d99e79c85160c387c5ccf1415887764ced472f))
(br 121
(k 7 13 0x4c52d08398cbc96cec8484d2b685a0e620f641afe764ec898bf9dcb45f83d91665598994191f31b2b2420d3242abab49921861dd666508f20d6262b26721066522641b26424c41661b57f0ba88b319e20cdec345cde3204d4ccdc619c45f9671316e5f9868327645b165b590c344e7256467db489d766253d132dc8b96c4421c8f598a308f194f64d9067f5f8b326cada0d8735)
(br 136
(k 7 10 0x49c7da269f24e8d847947317db2420e0689841b0c859f6b319e9b3688333cb7192c33f88f30cb7226cf51ce421e163ed0ba38fb44d3e53c51bec67c4e02216b330c51c4d932d136195662cd13a39134f9130bf4cc2c89986fb4191b0e63fbec8b07789906a3075899ed9321)
(br 116
(k 6 8 0xa0a0e26b714681afc20e824849ca6b2785867ce50f8986d4d4419353abfd1395acc8d9214d836d067248906c3)
(k 7 10 0x4585f3fe56485f6b31367db0c21e8723c89a16cf59844e829b3ed861664dc0c80992fb97a8c9d841a6481896a7290a0df73bac82fd4620df73b0fb6190342cfb4188b599d4458831067f7da6682b704db0e1e24c5fa8d3e2fcc3488bf09f5fa8c6790f42b0e6a2dc95946bf2424889b87b0e8217cbf12651a3d931b)))))
(br 98
(k 7 9 0x3fc899feb310f1fcba7fb0c6186791e9b30e3605d98a6c988b34c6821fc8bacb0de6b11f610ead59845ab429d331b618106913d916c379b244c5361555e1747f6181fe269b2bc1a4fec3968fb2cc89a6c64b0e4311)
(k 7 11 0x2cc6596628d9e8d065d443ed873f2cccf9491154443d665cca47f9865b87f43d9632e2232c87b0d93313ad944bd264bd862cc959f68329c284eb135b87f2dcc31fe879223fa65962572f32d6564c542bccf43cea3fca30ae91468751227fa3446936cf658750653d90f598a367a358621ca316665c2459abc1d451994f68ab0d9335)))
(k 7 13 0x79c654b5d2b4505fe30c61936ff8c87f845b0e6e3fd071952a233d1131e6c38889b30c26c8b79a1f1158cb479861b255a3cc93a27111e68f96c048887d1871174911232e917e67b2c51a2227c83748bf659942de124252b2030397a222327d2333d7492742428ea73b65a3c2cd6e8893b65bfc27eba32d199ec6d4a4a408b9bb0cca4251e7fc44479fe2ae7dca48f18659996ff84b255b15)))))
(br 87
(br 138
(br 125
(br 141
(k 7 10 0xa544c88a5229592f51262b6267a9e41c5264a6264acc97a9b44f95a15a52a4cc3938a4ca5ea7f151568ad2f4a544ca8a92f564a8c2f493958bd17ac54f84aa265b20a7122337568ed21aa511ebd26e4a626ad315934526a94a2e1da82a827d9b83fb0c56a4ca0a92a393864af476d0529898a4c5c95ca5ea91)
(k 7 10 0x3244791386a9464bd4968fb29106ed132649454dc9dc354a2469da0ddaa314528d0222f0d6488ba0d3776848c4c508ea64c249bbb652ad11e54d4591864a9451ab456a6c7ac2c0faf53db166f111354465a4455a0f67f42dda4ec9aa22768ed294c564cdce62569dadc5ba443d93551cdc76a220f651ab4ed9ad1502445351933b45d1e0b74887f64bb41934f518b74892b1665fd9313a2ab652e9))
(br 89
(br 133
(k 6 9 0x4245e929869da9143c5e8a52f50d8994f7aa8c52a5211e51d470908f28d22bf5e8a3bfddb251254a5eb11252649da6289ea64cf26b175289345c89ca55ae9)
(br 149
(k 6 8 0x14a4645f9ea45e4e8f5ec947c93586a52122f99388ccd464c0505a2ab43258a3e48cca4a289348cd55a464bf45d4ae9)
(k 7 11 0x808f551d6c1325ed6e32109ada3cadbfe032f1379398b1110aa2a121453fd32ed1fead1fe8494542632bd4d8ff62c9408fa2d2c489ed8a2f5370302daf6467c84399e5e9ee6a94816c575ed6c5297b1926d461ec5e9da9b1da869fe26e52ad17e86a52a392849d02f91926294a56cd456ca5d313)))
(br 97
(k 7 10 0x2d87f8bd6e36a72227489ba4456d4a62b2636bf14a5ea1a1f2c5568969acff435295b94b40c62a1a8b9284dcf7470c645cd456ca5d2434f521b3924422d359b94ead14a215da22c9329d5a62b263713)
(br 81
(k 7 12 0x9b16e4dd373b074c5d1e86892a3c5e95b29192929179cc369e494f52730d14e325065fba66f0b0c97a8294bd45b2464a9c56a6e6e294bd10d4654a4ddeac95fc6c9d9423b4bd2b65242d3b8692932435a94ad03d6ce9b153ab9354a69e325013d6ce6b40af416e1e4c99aaf435a967627c5286b5ed4e170d9c876a52b714a2530b56b25d2294ed2f49f21aad26a5f842c645295b3535b263713)
(br 129
(br 77
(k 6 10 0xc5202bd1135b97aad18a4052544cff4257a7f1fe3d894c4d6f2116e2ddda2c58a25e9296f2b4e57a256b70a282a32bd56d1420b4544d6e4947fa1b2f226b723c95a6e89c6d7a91)
(k 7 15 0xbf23c1d3138dc642b48389add0b23623c833252b858ad3a513629135b818a5694a8123ed32b3fc6296f1316e47c24fe0a564ba44ee26b79088f3a4ad24a748bd2b45e95ac98dc645894a5e8bd2b592c5082d9d0654e26b7a282f58aad192e91da64a56b716e4acbf5ea3d228b))
(k 7 9 0x2047aa8467c341ff195eab415e52505294961a2f5257fadc33e524ed351ea67ca502e90e27aa72265222f55a434ad2f45ecd4a3ca6560fe488b6814fc6c3a656419093d49f4ae461029f12b94ade2614ae923691132478a57491356b24252f595886a6452d5b2989add270b))))))
(br 132
(br 86
(br 130
(k 5 6 0x14392c0c67c2c4da320d64a4cb2585acc296864de22fb)
(k 7 11 0x2e5292068f16efb2263e52a9b136b3051d0ce926e2619e4726df63ec309f7011371359cd425aa524e5bb24f94a426e9e4b6b674835a949b136b3a1cd62649d2d28ac9167298192915b89a873517a64a6a1c4834054b2f7dc343e4bd33d36294cf8586b10d38a9c89a2d8629435b3c4dbe60648c52d9e949c448d9e5ea6c444ea678655e94324ca194c2d6725))
(br 94
(k 7 11 0x1014dc0c08525a2536819470ae910a30f85acc4887d96685808fb6489f1362530b59c3c26e464ec91a6e07019289112242ae48f10b368f242a9c7c891216469b0214d723ad9364d4f549616b39ca8c898f91ea0b94fd0e4b234d842c05f6b7166137133ec42acd3ee9)
(k 7 15 0x9d8cf45d3b9c9174d5d25bc4c97a770316e3265efb081847c2d66a5929f7051924d8a72fd2350cb76188b14a7b3a4202458f685409621950d528458f68564a8c91adc74a523a562204b988a6e2616e589932322ea51929b936cf19252ace1605ba86224b50d52ce42ba6d0f6ae9f6225bb25f6f5)))
(br 72
(br 150
(br 89
(k 7 10 0x4050d414ed1f6f50a57d90181886a94ed1354a626324a53b616f59ca8c42c8ca164708f829c54a3b44da170d2e420b2744a3d7a2f4ed4158b2526a9488ca94990c24655962af5298687da172982895c9df2ad1927685526d5a10340bb447b258ae9)
(br 125
(k 6 10 0x80af4ed14b0525280a0aad0a5246bd40e032f18a0895b8b762c354a264a57a91976ce45e8bd45d4a30caca94cf829397688bbb50529476a65eb1b0cf629dae9)
(k 7 11 0x15a2fd4a0f947cac74afd1345c0c8591e324a533c3d4ed9199e46d0d529ae26294bd17a0de35c6d4b272143e57a52c0d7ea308b1da286a5869d26b8990d46ce95fb0c2f4c242867bd6163d47ab3c9921abd12e40972ed898ed10d56af52320a46d255ebe6069b)))
(br 162
(br 118
(k 7 9 0x2871b53b0c286a5868831f29b92c0c45e4a4949b81acc29490b3c4c90af98d8649f43e64f0d4847cca5d21466b22c7b1d2b30a1308a142a069b92c4c19f438b91b3a62616e6526f1b9091b8282ce2eadce61afb)
(k 7 11 0x1f267c142059e33ca50b394c9602294465f6cf094cae868cace0aad1364796604db3e26a3236fb24ab37a8c30cfa1c6c4be56b30b93091b67bee0abd20641489af5f661913117359160b6a78db0c418f620d160de712568db24d64ad1bbbc0c8ca5e264c9466365053545d5b9cbed4a4649a97a51ce426cad316561d452c04c57dcbc528795057b2514ae9598e930c5bc4c5f8a761c6c8989b8daf5f30d))
(br 144
(k 7 12 0xb33ed1b7a859bfc59ae60abd17a3258a264c5146bd598ac83f98a85ce59240e822660b690b7958b33ed0ba1a377752c3440cc328d4e48c7fc0d360998da5d23236cf898e93249ba47397d886a8c42cca40d0b7fba566ed)
(k 7 12 0xad40447966bd0ff598a12cdf211f171194ad67015ec9444c8da26a3094a8e2685acd7af51ea42d358c90b26ea1c0c3fe16b392bb4618f5315925e8bd40c4c89376bec3b5f6c34b880c0c45df68324c898c97da8c1ad5b46d4e7db0d4a07a3caf485bb476bd48c91942d272aa940f2bd56b14859d207a812943caf55a42cadbed47351461f7353b6321da99329428559847c9d1b30c9a97a52c4df30d))))
(br 66
(br 144
(k 7 11 0x46cbf4ac8685f8dbec7d94750e16434ff0a29ff255eba6563147dbd42169f5094a27d3264bb70ab30809926b18a7b89894a0b2b20a4e61b0b5990d4151b20b0b44d3621a9b90d9c9931117a4e5da3b592e907324d134f9931b7db3c628a3095ca6267dadc4d85b98b397dc44a189f7dc6dea3eca32264e5f71126e7dc6ddb23)
(br 156
(br 122
(k 7 10 0x4ac8993220df6324a55191346d875b16e4c9452ce95aa66d7d8b7315862e4a513e992267db24ed51c8c26e161ac629ec9b192a38990b43427c45f6cf21a7691321a3ea5a76c2eae2221d6269b314144ea649db0b3692326b2b1ff0b878b91371312786a26fb1329489976c2d46b3)
(br 118
(k 5 7 0xa320c3160661a9c85a069b1364664626f1949616b32228687d314a318b4591851c36b6fb)
(k 7 11 0x14ab3166f91622964a4ad3713659c95f24d50313589a8c3fe1e51ace02bd17aa29662f64a2c481966bd809134f48dc9445e7a5ed15f2c526a4a535679113a8757c832acc2167da859f111863ed9eb116661be58a21e9b14ec3226a28ff1163dc4e1eb310bad8796789396f137ca8d7a28c53b0cfb2cc7da764ad0b3ee2e8306b899f65991733d072d2167d8b330eb7191f62dd864650b59a854b0d)))
(br 89
(k 7 11 0xb911e3dc4418b133d8bd47ba443519569923d6032f1928095a44d0ba88316227495b1322685bd493571013b493a32f9928613b4c58883e65664af5d24a50d414494c31121a31622e956d1426f0b3ed3e264a52f602226e93b4f56482474544d026b0a52f61a749855aa31ea3a49b1ee26173251f2e995a170f)
(k 7 11 0x5f8a2cad13458cf21aa541c0c0c98dbe5434787ab257e3b435a947a9db230c935b3e26a30e95691b3a4c51ad923d57e48d1321b5b41b0c568cf132f58585e94f56be6063b48126486af45eae488a525cc8c88894c3cad3d5d2cf89a6c9497a172cf829d24651b3a6564652948c81cbc18acfa2c4602fb))))
(br 144
(br 54
(k 7 12 0x3b43ed6f051361168dc4cfb12b2b5bbd43fc3a9930d5b9d2c50a2a65da17ab71f64da65eb231263d94628d061da7aa6476992e97d8e92c474af4b91393a5f67325d36cf0bd749464144dbb448d36f54cacc1667242d922031910d41ce420e1ac951822e72fb1058c90d9ca0d6e1aca71038dafc3aa0249d0364bec40e3225e8b93a16b34c8629da5918a8689eb162242cfb76a0c3fa1662b25d2a5)
(k 6 9 0x26482a5486a0a74b14136e91331b899397d8a32664631474a559eed07da64f5918fb67892992990f54f9929aba566bd))
(k 7 12 0x13e64a64e909f216c94cbd4958cf7d8997a889c3c9f76a54618cf5184fc94a2a6ae959af4186237057da5c76a0a9b5b8ed2f4c974b149a935808c90a39ab3c3159209b28d02cf2f66ab3868cf8889518659c95f23ecf9136cf069204d662ace0aad))))))
(br 138
(br 94
(br 141
(k 6 9 0x86cdd1f0bf7c89f8c99211ecb1f24959e1c4d6bf48c9c32c67a6cbf489291fd19568bf15acb93b0c678fe33cbf488bf4f8cf2fc5fa9593132924f879286721973952592f5)
(br 101
(k 6 10 0x7f21c7da144250a2b4fa2324d9bc67a1c8221c631926b1bc7f4c8870e27f0c9439e44d89b8788494b2d4655a852bc3449e761223d592cf859cc939093d61610a1c54b0114ac906335a46768f)
(k 7 12 0x4253626d1f23203032127aa069d823e6f0926ef5858adcd50b16e1fe169923e678914a5364d4cf5995c4361e8f8fe2dc7f359093d54e4ed0b26d9e43c85b3d668189ce404057f094091e9b9193b2762b49dc06129b818512ccbf0918c97f29091a089b2fe8e2de770d8985facd291391e5ea26f3951e128f0bf48c361725)))
(br 86
(k 7 12 0xa5325070b1319ba369b2164d90b3a51b64c4c438cf4da4e10e9b8185450e4da3c43a4e9f7d8cf26ca9a1c295d327129588874f8928fb3767c261626a1e616b14a41d3352c4a53261615d36cf89acc13b45a6d6219e91498978fe8b16244d9eb34384ed168b9bc86a1c20e1a8b88759b3d4acb10e3ec21d16cb12a40a9e32116cb117a8becfe1fc6f21c45a2e5725244d3f40d0e6787f8ba0536c3)
(br 82
(br 89
(k 7 11 0x8b44c989397aa3289c2c3397e1f7051f6739e9114e46119673194fa76d1424efb20b0b4f97e44c1cd930b67cdc26e06445414d50545df62a687a1c54e629cb3d0585a3c26a8726acf8989aa2f397d867ce423c8b67b26170d)
(k 7 12 0x36a0c85a37132269b07d678326372d3b441c34435366d8b86f1363eb3c9da3d16cb0cf8987f7d9196589921b0f11786c0536c310127c9d94142c59e733b86a0e2640d1b21e80c353621a832450120a9da7df6b713b416168991b2165ba330d4891111ecb24b0d808fb22274c2c3a4f9466bf1b4f848d0b4ecda4ee1ae92171125a2653b2a6abab7179e8449547f86c6d92bf))
(br 74
(k 6 9 0x76c944dc451b20a13b76c4cfb948c90fb2a71f76a4636b711b4152933dda87a02236b723632cfb0fee994bb592c3)
(k 7 11 0xbb1109b21e4fc2d662169126d7e12d41ca42ea1b415ba64b11965f966122bf2ce4e2fe1644cfb5152917f1b5bb244190b2fc48a02b74c8b732c8999685c3c65c05627d1924d842d670f27c5997e5bb25ea3d46793e96c4c4d89f899f659add2205f98d96c96188316661c3c237134f97e216f544d669910646e2665ac4faed)))))
(br 132
(br 94
(br 66
(br 134
(k 6 9 0x3cc97a6a8bb2c26c6b65a942fe06799f73f0d64b44d91a27e6b5bbaacc13701798809e66b13b2888146a6e2654c8795b3b65b3c50d9619e3fab49f2530f899254dca3c4de6f9)
(br 146
(k 6 12 0x26c59a470b0b3799f2a888f2cccb58d145999e166ad17e6794e59bce7a166ad3cc6530859a7c67966ad588b380cdc9d8bf2c6464154a7c90f40566b90fe858ad43e0a33c80afc89a0685acd1b29)
(k 7 12 0xf319689b248f881899967f19689b3cf915365859d4e265c4f99b971324f95c9849b9722b596b1087acc4ee72cf898ad7dca4276b912f5992f65d4eca1f665c9c32d6743166b794c044056633e262948ca26b333d96464fb19f13a2833e273916743948309ec30acccf19f5f11332d4a3a59e579bcd432d5a538cb589e68f85c9844fac5f705)))
(br 48
(br 134
(k 6 8 0x1031f252c4c4bb2c9c9ea12f59c0e4a8d2069c9ea44cf340e4a0ad3cebf2d52a6c2ce061f28b898a57d89733ca565c9c4953756de62cc3588115d36cf899f735)
(br 92
(k 6 10 0xfb32d2e7ca54a19013265e25f01326c25690b32c9b9ca947dc145292f59901252a2b26c210b59b2672f5095359362457e2959621c9127d6725)
(k 7 10 0x968cf9ac4c4d62621ef585acc9e880c9d0b96b2c919d27d9398f95b33d238993940e4a47c4aba4fb23ecb27665c94e74509b2772742d4a3a485a47397a8f32b60a24ead0b393ba66a091858f340d36bf0bf4d8bf27e16b3272cb92cdc89a027d95a166fb978b31eacf13650cfe9765833e273527665bd6722fc5fc8c48be426d42cf0ae3290b46ace4b29)))
(br 129
(k 6 9 0x7d95ab944c3ed728995380a943a66ea1a2635a549da5e2454b0d1e67dc149188f7c9661664d91ead0b3a28b39bbcc479362349b59c04da129514da52afc5156647b3d2325)
(br 75
(k 6 10 0xf325a33e6a5cc4cd75b2273b1011d3353d64621ae914940857488db398982e6b71943486c4de69b101979d2fb2a64e62e2948bb3e4e19f174d88154cfecb)
(br 57
(k 6 9 0x1e69b26f3b07ace4e921f25598b367c2cfb12207958a3d6647d257c90f325334ec7a8b392a459ecb)
(k 7 10 0x1663291e8d04f9ad664d4f9295967d24610e53c3c91a168f598cb13635c4d9e810b332c67c4e6a1668730e4a33dea790cb2e5371968f5284dcdd290b34391eb992846c04c97a9b442d7e7d9353d6464149b9722e4d658c95f21b49111e5f9fd4a196870fa408ad3ca3c3ea7c4f9ad661160af3785accbf0f380892c2e6e8f09da047d8095a3d445a959248b2d9f27))))))
(br 134
(br 82
(k 7 10 0x16687127649f22166b1708708574b3e6a49ce926c33e4ecb8bc4c4399f030325668797bec7496e5f9f627e8333cbf326060ad389942b53643ce32d13549ce2c965cec6783f8d63ba143ba5e2649442c4d7e44c40d7f3b1675b418bf17e8d0875997f190bf9dadc2dcbf5ee5a469174bd378ca6cdaf3)
(k 6 9 0x2728d226215964fac44e5f6c919e196cf19e8d94889a35f211ac9a28f3276cf19e50d66818b346ca4a188549d62f9928439371319e25c61799f6b30a7429f267b0c5992e67b2e6aad))
(br 122
(k 7 13 0x832cccb87a02b11065f99659a7ac91723d847ac59e5d17e94a2230c8925e0a1cc9764a542e61e45c856493921461cdc43e0ab90c39b9725d96a948890f8289716f272529e93b3ed2342eba85648649059e8acce65b5327aaecdd4a6d0a5599294156e42cfb216899970f08565c05627d145414899f7295b84459285253275f833e7242a047d9cd8622c67c4c74a229cc2c9cd141f685648fb9cca5668d)
(br 130
(k 7 12 0x3ed3ebf0cb878bf79b0c3ee5a3e8a73ed2247cfb5cadc8fa324642cde725368b9216a18f340d0b59cdd1f111a3bee5a2dcc32fccb1e70317e2cce67b9ea9413759c9616819117d8a7ca4619035f90316253a15673779a344d92724f0b3ec4799f03598fb6189719f2719e2cca533d0a81658cb10aa525d72ad)
(k 6 9 0x4dcdcb940c5ca6ef34a47c86f23e8752b2c4790b40e6e2948727c8f79832c2c9b23652b31364799624685a3c2b32d85cdc85ca566cf)))))
(br 72
(br 118
(br 156
(k 6 9 0x33c8ca1aa51258d936294f933d96bd1034d94e295f6b708bd15f6858a9a1b0b7aacc19f254d8a57d94e43596c3093a3e972ce1a2ce4a32c85acdeab9)
(br 162
(k 7 13 0xb930c5cbec8f93b8bb2c748a53e59627d662cccb0ad2ba6d9f130cf47e367d917659cc8999621f233ec2527ca34ca2350313598649dd8646d133ecb35ba147d897a3f0d44d9616f137485bc7c3b93f138da5c2dc35b3e262ddf625ca533d972711322653adcde4788dc4d9f03)
(k 6 10 0x82bd513113678a75b90f47c89b3d871b08344ca75b885295863d4a3c4d670d24a899133e4a5226cf658fb3250f6191f3ed131034dc6d6e4947da16f510f94c4d663e497585053d440cda59c95732d)))
(br 134
(k 7 10 0x41459a0a2de52993241f2a75b87b0f73f3e57e1924e652f559a3424df2599294149386f9cbe586ad1213d4c94b91f25c89a4e9f2fd6649d055144788cb2cde857c865a5c9c8f59492d5c935272f564acc9da4e9c8bf3246fa2be4c2bd126308971857a43c234c2870d69f10b3ccc28f5986b32c464aa0ae6f389dd8649c93c648c8c242e06550f38c8f9929d28d5f81f9e682a0d6ea5)
(br 122
(k 7 11 0x8288292964d157e20b451133ee8a9cca5668d08d2361848da1616c94057e13680c8cfb1393a66a5c88d94c4c19f39a99724e6530b59846e26c90bf858bf2cc9789ca48d9f7055bcb419f139488d95c659238d9cc4b966b99089aa36cb19701196246b94a5664a59f1316607b2967c2e72bd)
(k 7 11 0x1292944a48db3e72f917265a3e44c9cca64a11a8cce432e4e47e762e6432514a6785ba5d7243e761e66b32cfb1967dc7e4e26a948d64a459cd59e8116691ae6272d80af42ccc34684d97e7d8d6679cc59ae57a0fb39a341ade60b335bcd1b8f8617daf45299e59ab68a26c8f0adc2e62a1afc85a06b34041875b7983bb0c14a891846b7cc9e371f1035b8c3166b9978c38dbee5b05))))
(br 66
(br 156
(br 122
(k 6 11 0x294c92525054a648fb26c7da0ca74cadc1762211342d0f96a1b414c885a1f2d08941c354a22685cb53f64ae4878b991846992871928793e994a440b3e26435137d876a1c4fa6494a1a47b3e16b3)
(br 118
(k 5 7 0x17a67ab43ed6e3ed0b5991746467c34ad65a9446cad4d9f653996c3)
(k 7 14 0xa51365291b61be489867a6cc32964a22652c95f21536592d9da943e953529299ac4c659662cc59b2e5ab980af432cb3439365c87b4c465b3c3fa6af9618264388cb5b598b367838d65f221eb30fef910238932cf4d8993ec4c25eb62269b28656b2d9e515f2c3159506b621e25b2d0b59ae57a1865ecb430c1972744d06b174a349ac6459a26658cb2de024f889adcb341d054b0d)))
(br 144
(k 7 12 0x2472989c3cf332464a5301044a02735291b09b9bbcd870511b44d3e30d1387889996c364bb421d666797a2dcbd4d8a732c5ebcd862cc9dafccf16642cfb41a7c898cf65c3c4d97e5990689bcc3ee0b0152c342ccb77d82cd622c61acb0a76196f1b87894b2e02f510fa08b725c4351f50e1eaba960a2cccb20b017a8f309b79c343ee7e9192f59c057ab9)
(br 122
(k 6 9 0x4c941588b72cc65ac6b21670b14acb5c865ac5d30f2264a4b965c0489929858b34c4294b385859ae61f416587b8d8cb2cc59c4dd2c9)
(br 92
(k 6 10 0x3e47d8a0c4d1b32e1e21d3b8095b0d196859f62ce1e808f956c14196529670f8691f276cb16650d1965c3cc97c91316efb226b3153529f259b2e02bd)
(br 97
(k 6 9 0x1053b489c347ca1acb1f20adbe4ef1f828772fc5ea6e1af309b4a519868cf7489b07f8da62cb7cab44a626c9)
(k 7 12 0x162ad1d24652980af48dbb45e95a10280af479a1e2c55b0d21e64bb5668717e3b56e08f59b3d5a1d2f312946dda2cccf86c3c94c057a9b13144879afccb112b347cfbac87da268ca7c8cc3dda11ec9808399033cd1eb321e9db2df2544a8bcc79c044f93179a2459962a88bf2ccc20bf79d45322cc79afc41add135915a8791b56de719056a1f3b65be61aa5))))))
(br 144
(br 54
(k 7 12 0x125294b2a52276a50feb992c043f89dce5623a539679132cc67a76cb878cf1725fcee0217e264ca5cd643f8b367c45e632cc32e4819d2bf19e43acd930d0599f61e19592264b1494954d853a270f325861f64e4e986a0c899670f52bb42dcbd398a1b2c39c04f36187720c79c642cde61667380a654b050a52656e5c97a32c295970d1235e8a75bc6c1fd4a5eae61e1970529448e525caf602f5)
(k 6 9 0x12a1968d619730516225ccf2652a1661667365a02b146bd426d6e5f88d21e64c6d86ed2464359e3cced1e705619722cd391662cccf65c3deabd))
(k 7 11 0x33e1aad0cf748cf86af476867cd4bd869f43cd627692a2048f32ccf56a6c4a90f325da43c5f8d6f35e88d893a067f33e6ef90cb0556b0c5697a17b257684fa544d9f665a5cb382ae459972136599968d0cf65c05621d2bf1d2b325592f5)))))))))
(br 129
(br 84
(br 118
(br 138
(br 137
(k 7 12 0xad28c264c32dcfa28d4225c3ea2c67a64ad28d6686ca43d9160a161941599ec8b4e859d1c96c748ed042cca557071477d942584852b586648a29225187f2be6f47474c9a0c6c0672f8fe57aae6630cb32ae569d95197895aa2ab82a5ae9)
(br 127
(k 4 5 0x139524163375b8bf116b326e5f0d)
(br 142
(k 6 9 0xb728cbf0c926cc394864a56360fe8d956c311ebf88cac11f4f5188f17e9d266ab888a38dbec4a4f6458c33c87d956b730d2a3ec8b19e3faad7e3248da948db0d4707)
(br 97
(k 7 13 0x28efb4ac74c1c1d33f7da0f4907d5b84450e82acc9b2fd0a20e3ccbd0556857accbf0fa428933a95a5f74cdc9ba0e2dc67a14ad95a9c7d885509110f3393e879568fb4acab74bbc25f0d568b6a74ab16d3395afb1f6145509ed3a55bbe224be0e1eca3bec77cac3d93695c34998afa3aadd34f)
(k 7 13 0x25ee941851a0e0e20e562ac8f7dadc8690d97851d1ccf8394774a0ab320e748e995afca094f9ca367d82a32f41cdc99bedd243c55a4446e722fcc994db60e156832cc2fca720cb31329b97a370d0f623c832cd162fd57072428297e4cdd2fb11b3ec3c9d2ab5bbbe8aaf)))))
(br 162
(br 103
(k 7 12 0x2fc9315e89acc958c32e5f677a271b21e10ac33c8c3116b312d80bed0e4057f11186154b908597b0d0e1291e58662867599ec33aae26256ab23a8b5fc1c52e0a21b2b4384ec4d6646c7920a88a524ae1a8761ab4538bf14ab3808c3838c37790d17eab46e26a3)
(br 131
(k 7 11 0x74886ced46a5146b911b519171321e15ca78e8a35c86f89acc45afc8ea521d2831d2937d87921ce93d88f10e749061e4bf3a9cc9d90f0d45abc3ec8588911476e24b4fb46ebe0e25690b2b3ec7d90aa3256bf94b0c89a2e2823a68f2b8681ed4a62cb622256bf44e5244ca312b39afe3aab)
(br 89
(k 7 13 0x3fc5395489c148ea52ad0937d90510a20a992148f29898a32b42bd325691e0291849ab4568ea43933011164e8c957c861b2f15a4356251ce42c4809f689a8e8e21c8f0f6af498af15f4b22d4f11123061cfe8e49cae1a0daaf4b5238884cb144993285282a504319d423ed2b4dd13a09d642e9)
(br 145
(k 5 8 0x9b236ef3ec4c88e9de9b3ee224add2bf10d3a43bcfb3395b114383dc44fb4ae52c3)
(k 7 11 0x10d3a48da22ef0b95b856a4d5e17286cbd86fb16e4c95a8d9d246c80aae2221c9949e1b1310d97a369c91b2370d7482acee478fb41adcc3047d0602bf8890d4e47d9df1b0af7d8b728dde26cfb5fc448d89ba57419091b888832fe1ae9bba9430e5650e3a50c77aac61972fb8887d95711a785fc743eca394c6c46dde2bcc32fdf711055a0cc349e22e93985f9f72747453c6c5696e74cae1b3f)))))
(br 150
(br 116
(k 5 8 0x7dc9d0687abc59a1f1320a31556c31568d93291)
(br 131
(k 6 10 0xfb1330c584ab5b8911567d89855d04915791114624557615c8c924444657553ed86951864466e3ec7b5ca3617e59d2c8997e5955a945797e44d6646c12e95949ed8630d1d1013dc4d56c5)
(br 141
(k 5 8 0xcf12b2464e8e8b967bec244a3528b967bbc23a89528ab2147b28d9f13)
(k 7 13 0x9b2fc23afb459133db3c89922b30b347905296a55c8b930cb33ecef9ca8c2fc5ccac8ebbe7e415662e407fa0c157223a93a26710e69955d0d3952adc22cab26dde7da2628611e8777a267da5443a950512a53d4344d4aaba086198b4f23afb10f21eb9a79438ebbc53ccf80c4cf61869d23c24f71528a567aac23c9fadc47b3d2a82ae65711))))
(br 144
(br 103
(k 6 9 0x27452c34214a586a8c3ed2b61a264e8c52547dabca555852c7461cae1b1125630df67792b15651d1e271b)
(br 89
(k 6 10 0x618c344d3a51c87b0c50abe1a21e48ba5fe85222748e94e8b721ee9558154af51e7ae97f8831d4749164e9445b94628e8374a361aa522221eab3fdd2c50ff97a2305)
(k 7 12 0x41474b145b8b72fcc3749392271109e9567689ba556226b716e6197ee97f8ef44e3614674b0c17e2641adcbf8689d3fc505d2ab16e5fc7488a370511b3a5863a57e17cbf10557943a8a0d6f0dbba94216364c9113a4a35f8a74a58723)))
(br 156
(k 7 11 0x3e92293abcc30cf5696eb915667893c344459eb95692930e0e873a4939fe3fcaf30e1a19f2724f11b2a14589462c45ca8e023ee3a1d251a342cc978fec37491b51d561aa518630c9b6496274849d5f0d474f2c5)
(k 7 10 0x2b5732f22612e4f54b27749138dc1421e95a95d248c52a0b1ba0c347d8a383889ab45f98707868c34345991b67c4e0b290da5994a2cc5c96651b3d5a4ac2b53a478fb5cb3c959f7239792b3ec3159f138d85c9863ed922bc4a4dec3aaa542feaaa51562fd1394b160f1d))))))
(br 130
(br 86
(br 103
(k 6 7 0xfb29d5e930af4991e2a31386acc88897beca2cae1a0ba86c4c49bee36c30a76194b46c538be4b51f2b252a287584bed26b9)
(k 7 12 0x1430bf0d3eca8b167e53c5d8aa4c2e88b21a838594e10942d73310af9594e3fddf3f1fe3ec8f57c5526b721a9f8a8c344ae7e84aa3315395114f3162837a2c7f82225d45bbcfb329fc959d28d8ff4d89bc6df6111959f7373fdde9312b8d9fea78ab0c2bc6715e9116c96974b49230d0af48c2c4895e479ff15498c310d3fcda48a4d8ab3))
(br 98
(k 7 11 0x8f16661ca48a9518ebfd0d23a488a5475133fc17d264acfe4754ec31361762abf4cc6c9892b90855cc4ff9e92951e1a2bc30cfe33caf3d91f2b43e5b1109b94e9b2949bb0e1a4dd1b4444ca22529870d18655bbe5af30ab99a621570f18620c55c3d4b159e8b316657ac457a4c959e6c32b2a38f343d473eaae5ae9)
(br 70
(k 7 12 0x30c1f7511de7dc2662256ef9fadc798b9244bab30e62564de664dca8c368e8352852cccf35f8f31de0ce5bccd7f2b6189314a44484a1ee939d1d66b11464585b22d6e1e67b4ad1b6185b0ba8da22799ed7210997a222e67a5b0e97fa2d66a70ef55a1a1ce124dd0d528855c8bf8d82e5123bd4ab715653d46bf2525ca1ab37985997ea51070974c2c868b903aae65689a16363bd0d2528690f5c975e6cf)
(br 82
(br 103
(k 5 7 0xa35f8fb4ad1f1b12b8aa5a4ae7a4ae1b110b99588eae5de2e61af3)
(k 7 11 0x3cc59d1c44656798fb2ce8f2d0735b92b8d8b343d2b888b34ad0f74cf4a28e9878a8a0c3b91e37ace8f0d0b72cdfe4789683faae630f0b7a3bed2b8889b0befb2568f0febf8d9494c50f0b32fc2dcfe3ea0ce60fe8343d1e1fc95a1e5d55cf5d31525a1cc5ca263a5452d2be1a2fe362fc5fbbc7797e5989fbbc8f5cc740fe8323d6e59851907515fc35e623c8aaad1b435d30b))
(k 7 9 0x2dc8ecfc6196e878c32de3aa70f35f85c9742e4bb3126274a256f0b1563994f1ce7e26274cb5124b52eb11fe8da222648ec6d113a5862acc32441fd225d05d3f9627d1f6227292267dc6cba3ec7d97d331d5bc542265d216360ef4ae528db0cb9798b11d5154f45ca1e79cb622cf)))))
(br 134
(br 98
(br 88
(k 6 10 0x2bc45b0c49b5c29c9320d5e6b845c1d1b61a145294580a1e26dae8f0b34d87543c7f6191b41dae990831fd7e538cf2fd4a19e8b0a7959fd864e5572a2969fdaef3)
(br 95
(k 6 8 0x8511152a3c4189b8d89b30c83798d70de9142ccf458c9106d7111326629b12d4d906a523a0eac99795179b0cfe99)
(k 7 12 0x679ed92ad0de678fe991664d8326727f6185299339578949518eab51b07b578ff118988ec1c559866b94e156a53f8a3b0cd7678a11164db255f1111b498ab2369b3f8b326c64b0c83b5d1699909741e683975562b4696789b27290b5d3224c4593123b394dab423a85ce5ae993cd9279)))
(br 82
(br 103
(k 6 8 0x2663a64c6c2fe3a24cab22eb3070b16b91e29e9596d665fbcc3ed2b498859cc9596d664848f11ebf55858c05171109d92cc9599ae222bf27245b5e024e4ab46e26a3)
(br 133
(k 6 10 0x23ca32bc2627f1fee92b279ac5064acb147adc3a48b5b95ed71622c487889e649ca8bfc488ff41a2dd25186b906e957acc486222ac2aa0dd24dcab8d91d26c831fde63cc550c99bc6d46bf)
(br 128
(k 6 10 0x64accc30febf17e3f90e4c9134be72a30998e8b1116515625f9d45f8fb22c5b3fa64aba0adc1332d515922fe3af32265a6569382f9b421dae899fc499133fa8e5a15e871169fa8c2b8c33fafe8b11)
(k 7 11 0x16e3acac9596689c3c88a3628e26d713b5b9d288a0c459364b47da36acce48dba49c8b3a2c46be1d2b3116419667dadc5454574d967612b619ae7f16e8379d1c989197493b10e498fea31665fa65920fea309b2c664cee5e3ee0e28cb12fcd78dcdc116b706f1fd16a3978d78dc4e8315))))
(br 86
(br 138
(k 6 10 0xfb13a49acc24d0e3fb0c21d86a712f46cbe598a75bc4c24ccf598c325ea7439461d451d574999e51d872f14e3fade272910743849916a720c67acc4c6ca2ea6e5e12653d0498d96261fc6bb3d46c9)
(k 7 11 0x88a3a64a9c80853a8e526510112653ca51a850af30c84972934391110943ca54e09fcbe8ac92dcc321e28288a1e8ab3808b72bcb3859d46191d445663245ca4c43b0c2dace5e32488b0c16cf6b389861c751132546cf))
(k 7 14 0x30d4e9932488992cf15e619d217457a657e2cd0122264b3e8a650cf5c8618d759d953210f3ccd75999f6558845afc2fcff33ce635cb65652987acc43e52c346a14948af41c41e3a88acccf18633d732f20e88a1c8e85cc449990afce9aa85999f113a45c8bf8e86bacccf90897ca612f3b28b32233d186475e62fcb388c0444cb988b3e8a750ff2bc94b0d322130728b410d774d95622659315))))
(br 138
(br 116
(k 5 8 0x13b1ae8ca5a9d1565798611e41855e24bb3d529094e8b32dc3fb0d5b11)
(br 128
(k 7 13 0x579869d14623c5fa765e83a940cf598cb39276b741c2833b2ea3d4a4eac441d3ac914a166cf4c93a29422d9e51a3c64a742e85d1324b4baa56785951aae0f1d1664593612a5fbee6607b4ed54fb0fa254f6c503da765f45619ae19e3153252a3c5989961861a657e9d0bf99aae3b11)
(k 7 10 0x12914735e0eb10619ee0ec917e589922ac8b838cf08f6796d331865f9fdf71119228d1b25eef0cf5f8ab51c1e3a2632d3244dd66156b74a8fb23ccf3bd465fd5622a51423ec2dc93348bb078e8cf30cb71d45d88845a9c4991628cfed7226af0cf2bdf65c6269d3fd92ad)))
(br 98
(br 116
(k 5 8 0x514539061e75996ac415e6194b5514f19a285f95689a6c8b956af15a79b0e5b11)
(k 7 11 0x254bf1561ed8630cd74c8c32657f110c37984b99eaf1366792ed70ab3887f51532c388ac44d9133d8619ed3a2c4bf41c5fbcce6c91e633cab2c44191e3fafe22a5030e5e898c35fa653a41d56055ccd32791e6888c333cab4ca5479a2248d32bf968cf48c9d1924ca521755707908b319249b3c89ab46794af30c9678b333d7f111561ec8b24c49aacd22ccab11655d3c734c87352c1e8b1d))
(k 7 11 0x14e858b3679e44994e20e6567a8c7da4629c9383a5433c67bec41d6e67a3d2a2dc5b9870711eb30935c91ecfa2c042ccbf111559e6ef858ef3ec8f083aad1ebf059d260e77a8d9e0f32eacc1bc7f2eb0c888834c9e6bf0ba30cb327ebf7985f9472d13295c860e88aac8b8ab5ba0e545e62dca333e22b9156839e62ad4641cf3399070fe67a8d3223cbf19ea3186678b733d464cd7e7388d1602a5))))))
(br 138
(br 98
(br 116
(k 7 11 0x48423df214e52cdd92829b482a443ed227c895c3c4d922b78283e90a36a0c83c3d6210648c154a26ca524443c914da75933b04da767613ba4a72810c69d2adf2484910c948bee525748325255c3cad14f40a460b131f6398659c96221e7d274ad8887d1b49d7c84d8f649a759207b23cc939ced4b45)
(br 136
(k 6 12 0x5117443d130510fa7cb4294d62e8ab4ac74ad0fa568ba851054795626f4920b47121416aa414ada4a7b6311e3dd3dae7f8b1324a5a29b4648ff4754543df29d)
(k 7 11 0x1233b96ce416e16f3bb8cb4939cb242dd9243cd244cbf32497a265faf52329107648a2ab5078ec0415b13948791ae26d5a6d112918dc143c8a9a06262532b3ec55c4d6e4ac459371312923d0f95843ea254e728127626ad9789d0f2bd0ab24d06514a5808a56b9b4252d73697ab711e7f8939b83c93a5d3fa66ad928fb4acff04d9755b131f62b6267f26e2fd2f959f689d1636f9)))
(br 91
(br 118
(k 7 10 0x3a68a858ad49430962e99da0c1930d90879a29453fc9089397c35229b11d2b4c91d8ab146589d33b41c1c34949495393c8ab26dd224258ce5fe5263aef0833a5079d8e9242829114edd3459bbec2e848a4e1a12555a850d156e9879455254b284fb8e858556a124294c349ba524d8949f49155ba68e1265f1f6830ad49a6d9313)
(br 94
(k 6 10 0x3bcd74344892b010fb1228f236d74592143c849e46d20e77a567d8fb89a455642482a2691125878ab15d22954da241470d4190941d2b4788f255ae7f)
(br 86
(k 6 9 0x8f4344dc2c3291e1f68f6188f14a64c34528ea82bed067f0f9326264260a3a51d22674ca474b248ca1274c14c241474ce423d065d13264c34da06594ba43ed023a4fb32c152293)
(k 7 10 0x22c8336ac47d91335cfb2e9fc3a5060fa36d16564a4e96b890cad1b8ea4c7d9ae1d28335e121572d48a3a890ab28d121f67f05d3a4fe434e93ed22ab2f882a3b2b0fefb1012466e85a2c2260a74aad1e23686a241113a66e86a24caa36b9091d24ecab416127f26e7f9561761a890399f4a22e85d86905272849d33b36ac506a5))))
(br 119
(k 7 11 0x3a452c6c8ea224748eaad4a76c1c4453a7688ea75262371d4c9012228dc754aa323a76889ca47dbb55a4a44a54647bb64a4a51d28251d56ed8385092aed089425564ca941edf69091d4054687a74959f6ad88882a9451d2948bb426e8f829da4e652ad74b0c479362cf093b54648c516529cbb435e1709928519ec4e52976a12ab8394544c8ec2636bd)
(br 133
(k 7 9 0x13d28c09182c266e4dc5e9929b6bc6d110a7a8d921464e51f4f769fe2c464d3dae17a2759288d3c56a221469d2b5922ccd75ecde132514a4ddda146ad0bf51a7592416124a5052c44f60aa508b24d5a244934eb25aee9)
(br 140
(br 116
(k 6 10 0x1eeca52a8c174f69b4eb245294719248947325462e93d52ced3af90a2a4d5a1923ec3ca310264d1464a453b2906d2454a24d5b05)
(br 141
(k 6 7 0x21aa50a742af482ab45f97a44d9214ead829b41472ebe62624c9b9760a9111326f05489052f55a6b853ced090a1a985dafc4d92a3)
(k 7 13 0x5899221b410bfacf4580a1b3b52889ced7aa324608f35cb31ad46a50914784da3c6b55546bd14527546c99d923035966a329e8f5e85e95a4ea8d933b84813b3b53e267b0d79e97e48a3c919ae898b112264af4ad05d4888f2cc5952a7676a37cc94435567da521469d272bd3242c54a64835aad7b01041d9d9e5386797a52a8d625fc367707)))
(br 77
(br 168
(k 7 10 0x3264a9908dc4c8d9fe4bc74c6e8b2564a1435e36952367495658889a369c9454264aa307b18d22184594ec95a4a63a2ba5929d0979d34512b44e5e74c3c92a020c67b4ea8d92ad113518568c951c4c4e91e64c065e27a954352b212a2cdd138d8ed3fd09122a28a384b264abd)
(br 182
(k 6 10 0x2748d92188911122ed3e5d24a95a932c4226e9428931f67b29e898fb1f713339113ecf6e912974828bec31c367251435e2f4b0de1ecd6318ab3b92a8d3a4949cc4ce9075a291387cbc4ea8d5ac9)
(k 7 13 0x444ed74a7444cb376a6476ac45682652a4ecbd1b5fa4c8d89192815d22a2c950a484898bf92a128507b44d22a2ba446d393a415c6ba2a1325408c64dc74c4c84c94f6a34e86b24d0f0a2cde5e749fc358fe0c67b4ea8d5ac909ba26ed07b358aec99792b13984cdc86c4e36424424a2ff0f92668a2ad22ed0899f2611469da282ba8d221fc4293aa384b264abd)))
(br 116
(k 6 7 0x7ca0a933b46ba564acd728e76a512b5283b4a59ba3d5ac31373edda5155a137a2a76a3129a2bed3ac9)
(k 7 11 0x4acfb21b1311d7d8ad2f4a589a8c4ee6e2845195a4e9ae2608f32602ad95cbc47a2635ed64a4d744e9695c943b52a23cd74354a4352b35d7a2fc5fa4d0a3ed1311e5d4355a2b47d8855f9cc5fc368a3248f2fc56c4c4dd92fb19252b5d471b08ea4d3a435322129d5890d23b0952842546ad14684a75920998eafc5193b8eb25db07))))))))
(br 132
(br 130
(k 7 11 0x16ed729cb142c2acc3519d23a4ef35d6e8916e35dd253a5c8da4a23afb35d6ef91253a6160bae94467a27b133bc9eba68e2dd1b19e85c963aa525e8d8b142dd246cb70a359c963a19f1b2dc85ba5aebd091598ba174619b449a5cf92868c9dea5538e91d26d11e77a9449ace161ed0b1af1b3ed9ead)
(br 94
(br 146
(k 7 13 0x7cce4d74749d8fe7787ca468f35d6241c3e5079ca3a6b9fcef4eccc6b8ef32850c9b4e9ecb364ca4a1a964fd338e89fa0e7f2dc59a6e5e16e77a944651e35c1cb39d8b70d629d469b91c043f93b8cb3cb2ad27491e35e466794309d51cdc478c94dd3d670b)
(k 7 12 0x16542c0433e26809de4054b3909580adc12a529ae0244cfb67ab42c49d33e325b9df0714758ba4a28d708cc1d63474a43fb3c28e86595599796f01428cf16f0152c3433d465ba0e12aa32dc7796f07b084796e7914aa39c8a351485a555b1d))
(br 134
(k 7 9 0x8520e751073ac7451a4651cd783883a0cd767ac44a52341c53b3d46c920224ca367867a8c67907aaa145b94b4999f250da759486549428cb392c0449546cf64ab451cc95892527664d0c92a5e7f122b7808a346c8cc1d9ea5)
(br 142
(k 7 9 0xb3978f92ce7a67c94599866799229c5b993011f659b3cf3452464ed298396667894b249313b42d3a8db3e4aa30935b98695055afe4a77943464ef5392515a1d53b92d142fe4a17e7183aae021667545cab8590723259a8d9ea5)
(k 6 10 0x1746d48c5bc1c85acc85b3c91849ade0e42d667526626d4b94a1667c449499ef92026790b33d2919f2f3f835a4c52a2e662749dc050b13a429672910242d0a29cd74eb3d46c9)))))
(br 78
(br 118
(br 77
(k 6 8 0x3a43da17251d2930a39c90d8da2214739162245935103da8d9258d164b2325a0a3b6c444a626e9a28489473910a3d91e2736751d164af9)
(br 119
(k 7 11 0x1d3254848dcb48ea4a8d8fb2ac7b88842cfb518f7113a65a2235549492ba4aaa4aa39ccfc7da364051b4e4a2a73252229cbed4628aa3484f72323a2ae222ae5214b519d27b2966b24aab9c8619aca5a767b0f623aa391d4674aae5b07)
(k 7 12 0x2acfb08dd154e5f9114a5f73f11312b1d9691d4047d957114a539a2c1c5ca5a9ca423ed06cf17e899f621a61a9c92a3abf25286bee7e4dc8da3afb44df208356bed9e12a52cb50d49443e4b132522ae4a86d1452d4655c760f5123617ea355885264ad1f2e914a556467ca8c74874d25f27f7dc9c869d292a863a66e247253a57e4e490c4451a432513b90ba5670b)))
(br 134
(br 82
(k 7 12 0x23c990d6a33a4c908351b3c0d699156a38099e7119e2fcab4c832a8288c046b906cf9c9d233d01649fc1c441a8d9f191394465a8c992c511e8d87f13264c86221fc912ef217488f22292afc3290637acd470b)
(br 98
(k 5 7 0x1070bf83ca496a8a143212ec448d93946490ca4909235983af4908cfa2a0e47467d155ac9)
(br 103
(k 6 9 0x88907a8841a15259c9fc464f655c3c1e63a648fb888872c63345075a1926444c93d83ac450a29c3aacd3321132232835e8d75885564a36558a7a9e16a3)
(k 7 11 0x2b4e946c749ec3d95a4a64a325d2910e94dc3c2643db26034519229c9b5e89925285b25121014c99258d1494c94daa3056ca4a2a43113a87b0df3b0a3359f7272231924a3a9222227b9089151c2d32217250de4d89b42e7292a8c8c887d665285ba57ab3085a8c85c85458889b17b0b8d851af4c94a451c2e4b230fa5c83ac668a4b43ac843fd449d887a145c97e75a8c665307))))
(br 142
(k 7 10 0xc92cc628ad9f851a66472f27e9185ec8c85956a551893264c917e51a945f8f251ace8b2518a0bf55cfe8b1113b519558c8a37798a2447f156a3a88b950c55a771931455bbe8a3147928c5e9c4a19de9990c1c89a0e7d88dcac8d8a597bee4e5444cd14a2c444c8b33d9675191f258c945254a2c953646d072667da2683ce43d8a50a29347d158af9)
(br 146
(k 7 11 0x26483b0c4cacc35b248887b64b1464a945290b919212fd6629e26eb3234789dd554f0c590d660e1df0713bacacc4da172313b8c8594647f3beb264a9546bd2226493312b43cc93dd157a4a44a68abd598bbc2caca22204918c992c552ba4568d767a02998cf404959af33516324e4a3273452b4a2ca45657a599af014d8e924c791fd330bd296562960264d158af9)
(k 7 10 0x28a835e94a2ae233f1132334588843e8b1974be45293f48e5e50529464ef8392f46cacc1df251cc9121b291335e52555644cd474abe499a8e51e0e20d662332b43cc97cd15d22f4c914a1ed93111072ae2241d9251d29325595eba58b2d)))))
(br 72
(br 118
(br 156
(k 7 12 0x243371233e5f640459c35361d23cc1d6e2cccfa1894a3b0777d147da0e41dde86a023bcb31df0748cca17283a1a80cbceb5526e7d8e93f90d3a6161d2835ba94648b7909074dc23a9383c34f207792cfb83ca5d2c520e26c6b1ecab778b341c77a168f1de59d2d0e23c9b112ef2cd462ce4226c85accc514e59a95d325)
(br 144
(k 6 9 0x13213685136998689b2dc80a65f72f1377d9de33e271b1567fab22cd32266022cd932529e8694a31566e9)
(br 150
(k 7 11 0xa509b2cd3218a7b1ac9b8988ea02997dcbca1a6e77a271b11d44e86106a3174b0a55135b89514a990f6324d68577889a028562c1c479665c8429acb36488f2acb98085ba3ca7a6cb37cc94599256481adf72720e89add2a4fcaac1dde1a424cc344ca48108994b258ae9)
(k 7 11 0x2271b1924c95b1d25e0b34291d1b89823c4e0e10acf2ce8729236192b715a4cc065f0d0f628d564d836c066e14e7f07b94bbd0e5987b33c21536f92cd932520ea1850c1cf9898f929462ace4a1372f4944b88352c9e1ae9))))
(br 130
(k 6 13 0x86cfcf9136b351456a9c8d9d2047aaed28690d23d13251ae44a1a8cc6ce952852c94e959c2c224b0ca452c856e53c4b967295688174b145143ee8b2925ab9569131455455afb35e36cf)
(br 134
(k 7 10 0x41cca92a4cbd23a4c81ae5b2f4e448e5b255e8992dd432b3250ca1fca32de833952c042ce52748909927fa47255e890c6c90c94908b3518a321eb339087acba54b0b27214a49ce63a46444ee2acce57a1ec42e7290add92226ad07589adc5f8fb90c1e52c5)
(k 7 11 0x11b41c41d7e2766b519f21026b17e9b06f35a8eca33c1fd3635cbc558ef464d7074a8ab52c0440889ab5072265ba0ebd948c974b14648cf7c823d4a26459933459488f2cdf2ad1562e48f20eabac86b518b72ae4246435a64225561ad73413e65abd80c9446cad6785b92d83a552512555a944a56e41d2347b144a91e5c8839668123cb9a2ab6031d))))
(br 144
(br 66
(br 118
(k 7 11 0x14b110a586adc52ba453886c4444c6e26286a5779d4779662cc7fa0d4a13662accefbb99e3be47391d27791394874c4dfe2cc4ca6e1b0f0b794a1a33ccb0125ea187facdd28d8cf928c51f6cf48e8ac9)
(k 7 10 0xb132464c44928b713b92b2459d6572948ff1aea71fe41e5225d92c574af42c50b528233476bc6ca397aff17ab9b488d9732b3ed9f050cf1d62220e67d656229c74946b328e46eb2cf2530719e62959808acb160e8dc8d7a46420d6e8cac4958e220cfecf16f01075285665f8b76b851b3d0541c2d4b0d))
(br 54
(k 7 12 0x4c867962a32dc46e16998291b50cb11434cc041fd3220ce2cf0f651c2c2168358ade1aa50a55191d838a59291b1af2533e0a74af464867a526485dacc35422ad2914a156a53dc360e444c920eb115941a94419de52c156e2f49ea95d2c518a3154a2acb12f49510d41a72a5519393ec9cbbc779251f73941a956e4945ba945f9de4d9397d9666717e599d42ce8ac94c8c52cc5a67220cb387a95d2ed)
(k 6 8 0xb74a8a32664667bb48599e33e0a748cf76af49697a8e91d869053b50d17b2341d6e32464bb5d2c5)))
(br 66
(br 150
(br 118
(k 6 12 0xaeca56920274a4b5120e77a6e43e8650d8a50c859f33793937a7901899f4127371cc83a3d0644d2564a1f5910b929010ff399ba36a508344cef2cc9b878b12660250d1b226e9106599234dc959345)
(br 98
(k 6 9 0x404e90d3111454b8836788b2529380897595d2b11292536574b24ac9710b3838b19ca4e89ca602594368fe99a8e64d648396664ca5d2bd)
(k 7 11 0x1f20d6b96494b012524459e27283133010bf4385fb5d330b33d4b0d15a24a35e86a58590f16e52a0c5a4e93e52685b5d6220cd72b44996685ae59f051460b9959ae894a60a12e51c346b9064b91983ba4958d67d82ea3c31ae5066bbe562236518fe85c34f96783265e8396e7d21a44e536d2945986b2fd134dae4918fb9385fa0e7f33c2961a4660e6b9d835c1ccf89a8e02bd)))
(br 118
(k 7 13 0x91a5228e4a86cec92bfc7f87986aca4dd3d629f4316524a6021e43fb161a2cc62c1e4b591f685841d1e7d944833f8833ed6ea51d22f4e92c9325885297a592c68229c83146539074316274bbc74a6c5bbecb32885b8b162c1cb3328fb10624e0e3e5f6b711b83a46ef26c24d1748cf99bb14f213659c959345)
(k 7 11 0xbd44417b37ac87522695ac4bda2be47c8a53e55a4a5333145898b45294a294ae9162294b951c057b250b93a8aca84751453a850b3cbb112b2a2ac58a21662acc94c1c87a8a4a459c2ccf51d0c5197301216679f42c4a733e1e3f9292c501106cf51d657a1fd191428cac450b3c888b7a0c04564e94188351c2d4b0d)))
(k 7 11 0x990e987c14679da0b14193243d1eed92843dd2ed1f2b133e0abd0c94747c899324d7258085ec344bc159ead09980861ab59e1564796eb90ab8890b4cc75da95202768ed296bd20eb14784bac45ec3483a4a4fd0747672ed1ae8ec156e09b86b244baf505568586562ae1e25cb356c15d2c5))))))))
(br 94
(br 133
(br 116
(k 7 12 0x1ea9d0b7519367a9b43ece64dd064753526b13ada24429190818cc753aa504d66e8329d4615392a0442cd536cf1199aa4a29d25030a8d0242cd453a94899b8529b48521e894793513e47c95fe1fe40c953ab3)
(k 7 11 0x99a468b54cef2469b0f2a589d5f8a782acc35ce61cd1f1b0cf419134d83feaec911e7952d1341566ad11e6b89e8c2837788b899431eb2320a89c55367dadc9186b20d4a569013bc2b92330a53354150a047c3cc9a1bd49a91d52a2aef8d8a196765295350f250d92f50b78abbe723bc5a5dea522a529470fe4ea95de8f10540a32404d2204694dace4aa3))
(br 125
(k 6 10 0x3a451c6c979d22c44d626a9947158d95c7796244c9fa8c5bc1e2a2dc28d2345a7f2f809ac8d9d20619690a8ac056f331d252c44d0b1b3a536cf)
(br 97
(k 7 11 0x67c6c479d21060d739ad89d3a5573583859ab4e920b190cf569d256cab83cd62621e4ea3c7491ea78d98c5f9374951e10152c5d3fa18ff7488acdc7490d3a6b641686a72fe36202a328686ab4e9899fc3d91e4949cc1cd61ec6b898a32b44b66707a19332c5d2ef)
(br 137
(br 81
(k 7 12 0xc905f98c9c9926b8386b7cccc42865216721ea4ece477a161e3e55a3d592a70ef2160e4e4857c87790b070fa42be53eb11358395a25a56c8e4e2469d13596a1aa53d67248d07193294dc9196658459ca4d72d06fad8cb0d42c041f63649c928a2acc6b9ad2c428fb1b318833f87aa0a61192854db3c26c679f47a9926b26aaba4eb34089b272809926b24e8cacd3a2727d5585bd5d278682ddf264c363715)
(k 6 9 0x1224e98c31a14e909167ab43f9de07d48a02245af155b8b174aac214868d7155b9233e486c5486c04928b397a36cf56882b3dd29b))
(k 7 13 0x41cad202678ad8d699c06329389cbd492c05464e4854660e2966b296cf5698c7a89a88691cd701428f59c84053a67a8e4a1ac0df254088197b3d5a9b2dc1dee958a2a1d2b1a18bf23cd799886c54cf0f958886a2e7f8aa3c435924eafc9aa521ea6b23d6267a2b0714382895274858783090a4362b3756847936f564a9c23a9d4e6669488ea728f8abbd471b)))))
(br 86
(br 97
(br 125
(k 6 10 0x7cc153910a44ceb0d10d3aa741df1143877d14ea11b3aaa4b71399fbbd263bc94a0b3f3fc54a5c0424ea64de961c454cde7ecf)
(k 7 14 0xcf2ec1c82bbc4ec4c3a54e2a515839de0ba9d4a50d89a4629c38c1c275299ca1b1320267c8cd75b22623a9aa52829d2ef41d2321b138a9070a586c4c44ceb2380a2c5992548d4e25254a4c3da743db3c4a4cf406ce6b29e26275011f294a269cc55df4b09d22e82a0f15478633a492a1a89be4a19d247c154f1b))
(br 89
(k 7 13 0x223057da4c25f0510e82bed27151f616e268c8f294852cea7928e3a4654a296519acfb03ad0e1b1364c0413e142819cd2e6a1ae4e24ef94550d29705389055488abe4a5c153616c6494aa352c409929b9192f3a488a5f05122275524bd374b7db3c3c9467495728c2466a33e3ae98a93529529146c93fe4a06524e6e47ba423e961948f93c960b0b)
(br 125
(k 7 10 0xf91d43a9f2931f285c144563a25489c56521271d2669493d52e23153a90b22a25e2eca5f29382adc8093a4994652a521b41854b01868499114ee673d2224191141d268712999a371309a9fd0e94a8e2ac90c92369f898f94742aaa93a854cbd1b94c148da3a44e2ac949897c8c5cccd06cf)
(k 7 9 0x1f282a4ca514e41cd722ea78ab246ba0ecf1f28294a19e5398c49e030d0cf7c88dcd4c715648cf075809f24959e26b0d8ab253713202748e91b5de496465299e44489ca4c98a8e93bca51271533e0b0b))))
(br 78
(br 122
(br 136
(k 6 10 0xab3ec9fa4693c2c4ce2691a162ad0b09b89a16b33ad1c599f21022ec4cef509133e43d93361a85063ed0b33c7da2685acceb39156858cf7d9669f0ab618a73be362ce170f)
(k 7 12 0x59889ce52567a8c4062e559133ed9f0707b2ad1b0bf38bee0e30cb34942ce732d0c39c9aea151861c6c1acab46c38bed87073aca4859f6558c38d85faaccf8382fd56679954610143e2e67b0c8391789aac55c6c679570baca946ba0244c519372342e4a12661a3ca38d851b0d1b26a44d1b38aac4a5aefb838fb19f0b74ac435d2502ea86267dce5461862967b899567dcd44a626ef83889a7287b0e36f9))
(br 138
(br 81
(k 7 11 0x7dc1d1b0a161ce44e5f72911b7793341d1b7d90b156fb74c7446dde30c872ac9f7dc440b389cd602233674edf63a511495dea5202b12461424f9af2514b9a93677ce6264fc9fa67117d8bf434fb13f1315649bbe36f904dc963626e26809290ff0709b137299fce441c45f6c9)
(k 7 10 0x1dec342c499254dcfb61889b240fefb64a4c3ecfec342c6c859de1ed4b0bfa29533f9df1b193337dc445f9298996607b5487b77ccd1b6191d1b49111b499fc4197e20d93337dc1c156fb216b38e899bee22e9))
(k 7 10 0x186559f667c1c13cef45d8659885acd175fa3c4cd5659ba441e368590b2adf645cab77a8c41c80a8e462c4c9272a526a938b6cd67249e4af93a6262533915228cfe67c1df608f26cc6f94f44d8857db3e370d)))
(br 82
(br 134
(k 6 10 0x22a80a2e67851c04cf59c8c3256249d398099e273013f8cf748ab5bc4c3254641d132fe2a1fd1945d4e30d9f1b13526b1b0a5a8e6b398a92726b392de022b69bc1d9efb)
(br 142
(k 7 10 0x2770133c1d2ffad88b1d3179b9253a5de91b0c5f8e953a0e77c6c9393349cfe445070fe49ba5524cd6e46dde156b7808e967bec2fd05479051067d9deab5b8398cf41aac9310533d223fc8f36acdd222e679250cf36ba60b3746c1851577aad470b)
(br 150
(k 6 9 0x404cf26f150ef35b0c8099eb316641451afc92a22ef2ce6f0b22a67a0afb11741586455017d88745d0585a3c44d0b929158889a9df1583913404a1a267d880a1e8977c2d6eab)
(k 7 11 0x414899ea7db3c6791b495564848cba49b8b75587547c945fc6e0b0b1f6598b642cfb44cfe106855188dba5111d288a0c46e6e5990585d1c7db24db152267da3644cfb7c85baaafb888fb216ff1117da3d1b6490b3ec89a164e4c97dcdc49d157da3c444daab22218651b262e455571b7a8174ab74ccc74c2c20dd288bed1b1563a52585a37472263bc8f6190b59c3e0b3d))))
(br 122
(br 62
(k 6 9 0x1ae9309b67a1654acc7d9111f689be62a808754a494c1616b71f68099e0ea7b252b30f6cf85b2442889156f933e221067f2ae0e22b0b08d9fe2afb5b89f35d0f7490521426e2685b3d46b1)
(br 74
(k 6 10 0x10b5b9d505049c6e0a888a344485add12444b74ba2a0b750c4c88bedf33d1d21f7072de5242e0a20efb7c835e1635df6b71f7073a5632d)
(br 134
(k 5 6 0xcf1f644cfb3aca42de267da36f925e83874a2e2635cc38d9f6b1)
(k 7 13 0xc333d42753e48da16c92170504da84b3033e726b26d42810d63e4cf3253659ae62632505444509d26bcdc8f22233d92b9093324da3f901325472985841ac4679f22865339162d725e1eccf94b25f60eb1110230ceb290a735e7f0510f35d124bac44b9293da2ac98dcf45ba6a33e0a7c84db3cc3083ca5154989b67c4c5ba2e67c2d9226a54d6c8b30c23d470b13e6bbed632d))))
(k 7 10 0x49a8cab126fb42c404445077da16d74983ecef42d12a341d56bf077a0e938d9151628091b8aa6c35e2a80aae2635d0713e6bac4888a324e3715405f62151b494e91566d11d74c5616b725a222fb46e7a48a8e3bd07236a787a021d31556d2317e53a0f1b3ee3ac3))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [104] [102, 106, 120, 96] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4
        · exact e5) h3 h15
