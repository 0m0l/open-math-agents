import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H1.R1.H3`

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

def rootR111 : Nat := 0x2000000000000000000000000008100400000000000000000000000
def rootB111 : Nat := 0x400007400000000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([104, 94] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 ≤ x.val ∧ x.val < 111) ∨ x.val ∈ ([130, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 126
(br 133
(br 152
(br 95
(br 92
(k 6 9 0x34c43d6ea32ac195162dc9155a2443d46545e628d3220c8b44a9c42916b114e3b832a0cae0ca8b12241b2c25af9a390f918659a87988b4d0e9d)
(k 7 12 0xa12c451a44489625aa1c34c9350b5c3a9e67c8f324546256419e67912620d1679a254e20d1325679a9d330d045a9c8e9e6a37584a8eaf948bc451d0620de62647ca4d221f2936b89a9dd1140c91a068b34c84b2c3e5223e5ae9343a74067938be9566947759ae49cd7444b748df251c32cd491a56121064950e6ba75d21065f35c439ae9d12620d095ba4512ab))
(br 105
(br 91
(k 6 9 0x3c4ab2e47cad42e50a928833e56a1725f3e52a6117210a4a9e44aae4be214b5255f3510e344c24d424ab5cf238d3225435a65731519a5ca4a8a9132650a35d132ad6a3fcb92ad2a89)
(k 7 10 0x3fc65a269f121142cd658fb38ccb4f8b9478fb12a8f38c22642588ab66b2ccf47176878fb38c5d521a7b2c7ca968fa3832e229f226bb0226d3476599c878cba3cb6ce870915d89faa625ab9a395d46484e1498a9ddcff55867242931732d43c1c23c89926ff508871f29544d3a0f25f13b25224b926a499fe25a87a3a555651d2f0f27cc9455896d1ce65cdfe952827fc4d3ed7))
(br 85
(br 116
(k 7 13 0x10e53cd418506b51628114e29e6a14f3556853a2d6224c8f5a9d45a8f2334793a8758be6741cb70f248d163c4e6a735c87aaa7891f5aa1cc221d0714e83a2c33ad56295073338be1e31f43891a1c5f8387592b2fd1c43c1d06184836b86153a74255163c8439ae654e8871a4eb35d6a89)
(br 102
(k 5 10 0x8b0da935384fad50635c8892691a9c91add2b6916a24d234abe45089a9d52b091024892ab9)
(br 165
(k 6 10 0x20dd65ca86a724e5b9251ad0e5c89353c7c5a939224f94a870ce4f992870da54e17c832449f5cc1c448419852a488a724c32984891d4499fe954592524a792d293867a9a553a2d2a99e4a9a256ad7)
(k 7 11 0x20e8896ef942450dc6b91967189523cce505771128497347439415a55583943504b553ac4454b520e95708a1915a3a0dd66b9410b751daf2d0833cdaf690f25aac5122ddf250cf112b2d5cd9c09570da4f216efb4b5121f7358488b224952457321))))
(br 90
(br 116
(k 6 10 0x1e47fa543c4419e2694a87cb8cf3510a720d3e751267192321ce147ac449887a46e353a243fd0e10e2aa0dd620cbb29dc227c41aedae9d)
(k 7 11 0x12b11e24d4e7d8a3839c69f35c5b9ae384d73d8e3296a735dd63ad9e830a12449d89873588916688343c6595351c8c5392609d41a1d474b3cce4274952c4875d82c5c70f19a6b9ff4b10e7f538a5a0c7f9c6a75ba2443d3a43d623c43ad46831ff0fb387738c70a9c788a77f8911464fbadc68397851a3c51c1c3fe0e83a5891a9d9af9))
(br 120
(k 7 11 0x3a539091c1d1320e830cea75d8a11f234a54851e474a7596ff18a44c5196e834c8957ca441dc1de0e835d92310e83923315353ba0d4638d134f87916c4d64e9f94b133210854d4eae9a3a0c1a58b2353bac2443ca753e4d41ca744d61e27d067f51841a7479538854547da556eb9)
(br 125
(k 7 11 0x1d228526cb08f74962255130d74ca1274a0d3a25542bb21a5c8cb2e68e384b98389544c4e8e33cae5ae9f17224c9f9381e5729f838719449319b073b85cd55354550ea3112aaa2a4561a245c61ec4fa0ca309944a2d72b7)
(k 7 11 0x14e6b8a77fa2c087b3a3ca75ca8c5393e0eeb951b2c53d4709f6699c67d0d4e077b39439aae546e31966b8cb28cb7286a735d724bd4b14e4e93ee97f86b9d22259aa719a9f10e4d64e4b68ea371a0c176519946ba764a23c32d069d4a909176eb176d7628bb09d20e89b150ea320e9f1fe669d670899424aa1feeb62a9c4aa26519c6b7918d70d75d996ff0d797853c553566b8e1ea1)))))))
(br 146
(br 160
(br 124
(k 6 8 0x938bf38dd62dcab156ad51dae690a3afdd61926b1066997f476ba4e910d32fe2a34cbf448871062bca35fd1ca5a4e1a24d56e1)
(br 100
(k 6 9 0x1231314e5595757b84122b7898ab70c8d150d2475562acd36b85fa4c6ba26d328cab488699468f112ab70c1c5794641cd72fd3a0a1a3a4ebf1264eb5d56eb)
(k 7 12 0x6b923205d669156868f32469f359ae0d34f9e70d44b346ba462add645523089a766a34cd72ae9648c21e2e49b4cb3070af5a956eb489230f20f30758aadc238ca72c4eb45434dc686a259b3919a7087194e44b3486956e1918a70f25793a71ad44eafc719ae8b8d711b35a3aadd6e9)))
(br 124
(k 7 11 0x97a4451ae4bf272554d79db4c6b9921aec9a1a732d12208fd4d0eab708ad2748baa6ab6b84f9564eb5c27ec2b9649092e455b5d6f4b2c247d07a585754eab27caa95a426ba87a18ab94ea59ef0910e41c41cbb2b5628755858a1dfee19cc8c838936b94b2132d4182765b715857e13ad72129ccb4709fe5cd55a614e5fbac3dec2e11654e972b0c264747)
(br 132
(k 6 10 0xa3afc51d570f0bfa3b4c559ae29677156d7649434d5475fbac13a5c91f4b64b3c11e3bd5d479c8ffa19571ff4351e5621cb727227e8677a9841a1cf70cf7fa9e6b23)
(br 156
(k 7 13 0xd775a0eab27470cb428cab4887fa4e8335d160d69157a2674875b5c83b847589f28cab83a445193ab9a5b24aba8e334e18a824eaea5d94a5a9f3519aa5d4c384cd2e48735e974783b4c1c669b362a3fd9f0f0eb0ef43898f73ac3ba3f135c94355c5ca3ea1d2ca1aaea9c4c39ba63a1163dd074f9ac4fa245593eb111a2d4a123562a76687b15795aa68708b538478e9469166715a8758aadc323)
(k 7 10 0x2fcd3a3c54eb0ee7b94f23087d0e2a29e4613f132fdd6c919a52d353485968e2c66abf165a3a6ad35c86b8eb559fe691fe455073ad56912aa27dfe24435a2556e11d68a94e2459e29c9f2ad12b964c843adc2a5864b3c5f9351074727420e8eaba5bac0d6697f9471a5d616e4bd4e38e8e83668bb29ca31534ae8eab70c8ea2e9)))))
(br 134
(br 154
(k 7 9 0x33d071aec9192455ae29d13758eb7884696a3abadd26904fc6bc562741648d722aa59a7133ae72910cb4f94e10653afd321d68352c4194eab0812450650b4e7220cab1d6bf06b4f94f2374b34899465589d698679d69d88855947271465fbade2b9)
(br 156
(k 6 10 0xd73accd1d64899a750cf899fe6b9d64846b9d74b44d220d741bcc41d2c839f244b4d9ab515644cd724497946b9648d72e44488350b35a71508334c69a1e266b9d635d4b1d6f112689b4d22c5)
(br 160
(k 7 12 0x17e6594f1514f2f22e53cac53c8c2fca7958a791d3c2fe5a958a797853cbe9e17e49cbc97ab689074c5e66908c52d65b073e6dad717e499922fd2f1f2749932b113210854490729c5fa1ceb23aa9334bd233262ae1044b5ca7558e935d154197e4fd47908b53165a51c772fca1a9e46eb05bc8dd248d3f64891ba50a1eceb0a74195e895a8eb24489246c962899093abb262b13)
(br 150
(k 6 8 0x3e450d931316d215f2d70aa34855888e335c41afdf2eb0af0f6a3226b74195a2fcb76bae435c832fd12225f21069d17e89146b912f69be50ae1)
(k 7 11 0x1a6324d39985ca2c2e5565fabe8e1d2cd2e67f6528e9f9731108530a2a27c3a57e64a9cea08b32aac9f17ea744b84226aa0bf75ccc41926758759ad475fcfeca1f32328e386872b8ad4448dfe48dd61d689bc4579fea39e620ca7265af2134849de2f948824d5e27d062fd4e892742fd127ca1421c41a9e4641cd769c55c21e2591e22ddf6699115fa15734d)))))
(br 137
(br 120
(k 6 10 0x48b15924fc5dbacaf74d04749734d192255732d0b729e46324e975c74476f224453d459223a95d45731515e48875c74b94a89f21caf15e915a84aa1c3d93e48d0e5ba458b39)
(br 92
(k 6 8 0x2dc35a7c96a2a27ca79ab2425a9a9ee3e6bafc9a87b8f88babc4aadcd62dc3dabdaed31212f31125b514aa2a35e6afb)
(br 113
(k 6 8 0x932726bbac4d5d6e90b5a0850a0e732d26a2ae6ba083bc7c66922a19c855cf24e9169f74c8c5053216f232ae9fcb672d3)
(k 7 11 0x314b50be28cee22c519de962bcd741b2433cee438775bc8c5d9062dd164d52d49bec29ab6cb535848e9a88832dad30ef239c86bd446bd05391929185d9af2d4d5f709123a09239cba6a60e11468750c8c6bb4c4e49591c244e51d91ba49c90a09194cee35a44d79ab26c29d0893a52664939699510e99ac84658ee3590645ce646ff))))
(br 143
(br 156
(k 7 11 0x11d78a4c5ca8c2ddc6206876581ec738ea12955d909334b951c8c6597651c3c6ba3a8488f7099a0b13dabcb70ee8ba8d72d3296425d26693f3a4912e491b366a0e1479c466b2c66a9d6a29690b84b916229ceacdaa8919d779091ba42fd2e3a7099b851d24897248d9b351d6939727087566d552aab)
(k 7 11 0x2e509222256120cf3ae769fc46aa48c325d73b4fea31d0b933cebb28cf13b78baeba3ee9a3845588970b242ae7e4fe9e93ae6ab2112a8e84e956a8be5c22b49516e1cc398f6d35795647547555c85d9ae14755c5d67bc8932dd23b0a56132d0d3719e21d6f11d655c85924745fbac66bec29dd65459b23748eb17f611d71103f8f6a35f8952455669c857335))
(br 131
(br 156
(br 105
(k 6 10 0x5fcce879186b90bfc316c31d1155091d4551e52c7fc86aae122e2ac1c49555a4e427bb5c1fe672566b35d56cd)
(k 7 12 0x23abb24c5ca428ea8c1c2e94b47fd2d6a35d1d484275c27fba592244b978a0c9fa4e96927474cd25a9519a74cd515b093354e5645d1d1d6709538ed04f14b686192d73fc910c990b84cdaaaacaa9222ca9d22caf245fe2aca3254c550caf8e8951ff435c83e56a08b33ac6aaab708cb28c588af3aaad9b23))
(br 144
(k 7 12 0x6bb84759c28e845a4dae890e1aaa8249a4611a5852b1d9aba4508af4493548b24348c948835a6434ba441b25d6f12aa24d224fc74cd5476694714774aadd650d471f669a647da46e98e88ed1c34d33356bb8c2aad399878992831d2ab34e7e264499e291ba66aff0bf4586495b357d83fcd5aeb9)
(k 7 11 0x1933ba5a471d17e7d8cd918579d6c93a4938a32fec2b978cd47589f32572286b917271b5df32d14b3dd265f88aaac3a5e27194f27579151072d1072775871c9c71ac234c932aedb2d26b156b849c9c4e956c9708ab2fca99c6991610bf53157675189d2ceab5fb241468f1f691a74e326aab3cba63b41)))
(br 149
(br 138
(k 7 10 0x1c2f72729aaac9caa23de467d9515354f69ae4938b7a78d7334ce48e86e323af105097f4f91866a0c5fae5f612a1a7475fae5e3610f9325ae35c90c9d222fc993263a2fc5fd4c5893f51d7eab7089c9f2ab272e3668b712aab0cb2ad0e32466aad4e3ecc92adaf430ab21da71711d49c81d3cd620cd3a3afd7355)
(br 124
(k 6 8 0xaac447492f334e95a848bfc74b5c558d77fb841ad56cdaace45a858ae479b5ca9c252a17ed7386ab2d)
(br 145
(k 6 10 0xcd3a5091c28490996890a5ae125b09a38b94257e8709a973093fd1e5fbdc8483496c4b1ce3a474da384558ff9cb3455a6b093397ea71393ece9668bf3a63a4e5fe29cbf31612b7)
(k 7 11 0x87ce4698e1559c7411ae10ad75ca1270cb4384a3ae65a2acf11e6b95f883079ade2eab079ae6422e622bf0b990a22d328e5b8b7908b988bec8e95570895215732d44d34324f14b50638df61732d6988f14f430e133672849d267112224b94252a2d5632d55884a7496921446aab923af10e149d1daaaad7f3f))))
(br 125
(br 170
(k 7 10 0x1411c72148c9c4c893aad92095909d32757c7471912908e324291aadd2cd10e156c93a6462229d24eab44b844ca2a50497c44979572144b5c47499a4f157888aced234bc4396e6bcb6222b4b7112d749e42b9)
(k 7 10 0x50647111333c572a8a83152a216ecf45676a0c7457a3a47444b5dc6146bf5cc8419ae33245f8a2b98a8e33c4579aec923ae91964ac246b97eb93d9092e59f3519e26b099194748ccf8e8873dcd79085ca1cf70b990b5e2b43))
(k 6 10 0x4d41d67099aa70ee4fd4e879c8cd4266b230e135d122aa9ad1dd63ac0daa766c8dc63ade32113f4499e4d4c92fc12a3acd54ef17589f1dc0e7579a971273659fa9e471d)))))))))
(br 127
(br 117
(br 155
(k 7 10 0xb525c3a56a45c8b1fc4562e6750b2c3b8e97187198b2f4844759ee941abc498539982864266c550623acd4849088d8eba5c6ab0971427f0af9099a938a850c551d71acc4343cc769611a5ac75620d36515650ac462c7642143213e4458a1b2ce42ce731d6692508d1a6cb2148c558f248d654696578c75d2a7)
(k 6 9 0x53c3410e835d94f2b27307015c8741aee5617662c860ec9151748a79587493e4350ebb0e92d59e8aa9d962ac6721a871dc669314364215b0d74a9dc72319e9885d94f1d9585d98b2113390c560ef1))
(br 93
(br 139
(k 7 11 0x1239a8b19dd6c69a468693b2b7238cb2c99b5c43ce62550621e23d627b9cc51d4b4aa0df254447ac4a991af7918f759cac20d1a7c869ce5194a923266d358869cce4307132133359074d515928c81ae46f79c8c948c78a32b31928cb3ea313)
(br 73
(k 5 8 0xf7098b4c43c6676cb08ccec7cccda6d71a7072622625f41de24c63313)
(br 51
(k 7 10 0x38c6b8adcc4adc65c72f262749c6262d36b8d33c54b83ccc2632f484e9a79193a4a8cc5963a531117197182ab394266ab127298a6ae914227cd698c860f23107418f941de238ca68f751e8a516a2f98c8a8add073de472b)
(br 40
(k 7 10 0xe31199da56cb16622c9d2bdc61d2572469f65c9c2bc98b4dc620c8b89adc9588b8994d2133924e95d1632f713a459a620d0934c69a468b3486b11eab34c8357c1c227391d24aa2731879138c84c5072f06154e629514b45c4da6d7)
(k 7 12 0x119539ae10e4f9172383d2c998b721c424c20d261a8a9c1a5170791ba40c2adc8d4e285191535bb4dc646445b4daf2f0a9cc420ea7395b8d3839536bc4c0e332d0e9d10e71a0e6ba544c5199da6622461918d74351aa7318cb38c65835c8dc62bcd33de26894f88ccbd3b09f2354f235994b20e2132113ee95395120f0943c8c579a7331c6538d36bcbc16a789935343c4c776f)))))
(br 101
(br 123
(k 5 8 0x48a4c2466eb50912b66e14359a36722ce571914353b241233749966d3)
(br 113
(k 7 11 0x24c8ea6274aac889079089f1a4f98aa8498a722ac8ea9c9fa893a3a443a85172305cac66244c39916b1336724753174c3c4faaa3e68e3a4cdb18539625f162cf08574be6a210746a7c1f3471f33741cdea106d25542b1458e9256b14ec648989f9184fcc5199d89892266a7c66a4e6ed3)
(br 103
(k 6 9 0x2c4ad1e246493a58938988d20dd2272476328d2d5629d098d0ce63489d0e945c3c45c8d1a21e8eba48ec8de250c43a75920e70f073589d443a261ce86c92329199d6aa7)
(k 7 12 0x7324c33527190e623b1749ad44ece70f10398a0eab1257ca6283b4c8ea1e6987f789f20c99ba320fe9f69cec27d1d53c8e420e6b52070f464439727aa332327627ea65c94721e3283b4d6219c419e45594e49ad49ca849cc3c448d653c8c9d89f24e6ed313e7c963196689b9fc3f8894590e83a7c9ba4c284b59c88b64a9e2715))))
(br 85
(br 113
(k 7 11 0x1371378ece4f911d839f31927641e4624e6e5945ca7ca8a7e8d8cc84235115c91541ca18b39bc767210683a7c8d145554eaa8c7632cd07cc750f92816c5f45a9c5099e6e0aa8b274b598822e73234749fa8e226ab218384594e4787cd0d0e7510e155169f1314fe3a50d372ab3f919312cb07a399e32b108b9189d0d258a2e3222e3a48d0f474c22a2a69a490a3243c6791b3422c9d91c751ae9)
(k 7 13 0x1371f30711ad73a43c923476a244448d1a88a3b393253a08d33a5e4218433a34a1c0dd22a23c9d27cc8d9aa71374ad194b89779845cc41b6332b0b59886d8cc0d4e1ae0e3e48ea233727e989f32b1039b93f3e656a726a4f9a70799ac429e061af3340d23909392e44fc648cbe59a24e1e573431195c8679bc0c9ba8681a9c48e4a9ba32b341d6315))
(br 69
(br 113
(k 7 10 0x1079ac847c9664fc4435cde5393f151663a54e10e4fa9d432313e50c93598d716d23539152cc4f96279a9d4219ea70a29f41c641125721e5e215d21433133d624f88eba453ac5670f1ae4dcae48cf92253ed3)
(k 7 13 0x2cb19079879e22c6324d5197bc4c539ee234b167c8c43c24d2f195384bc429633153c3d1914e1d5131631935d2e508a764cee2a324b314b8cd0d9f031194b84aa42a72cc46847c65374bac59e2cc4bd2b86a26c90a72ce5650e272306d5381a686a735d2e6784897343143b2aa32551567197bbcc13ecd44c83ac425cb789a0e2dc9f6b944671ae938a82972f86a4a8cb5cb30999cc4deed3))
(br 53
(k 7 13 0x33ca735c67d2c48c49a5d4e29d9ef319e4852544e2a1425951af7958f92c458a5c489454d5397ba36b612f3925e569229cc8c2352f25d22f318a172978acec29b455951a4b88362cae323ccc52271578acc46a562dcb31f2af0b31224ea7d1b3b8cb8c5566648e0e4fc7badc62962af8993925f1912e5b9ef235991915b25563071ee4e563131929cade96d3)
(k 7 12 0x44a9c5a96e3e53e578a7232af41b8c4794e6b88ea9cd7a58f712a7badccf79824542b7246a187535e76a716aaf7189127c4652eb1126879e648b3c4c61e2c63212eb191887a9c9ca3297232d789c54509155a8d719a918cb8c579220cd2c54f4371945026a5e8aa1a2f2314d4792f197bcad663dc4fc4c12a44c5444b153ed7119489aee307f4f89f628d771acda65b)))))))
(br 121
(br 113
(br 107
(k 5 8 0x45a5b13166b514e316623ddf23dc9ba84acad567190a3cacb52464266aac484cd88a32fb)
(br 102
(k 5 5 0xb543c98a7efb1f63ee1eb326e2c70f339312cc5cc464eab)
(k 7 12 0x14119e59d641576591a9a48c7bd35592f8f7254b706f4ea8cacaadf2678566cb2559c644a859d6451855be4cf2ceb31993817d5695126a39b96f1d13e5b898a7ef126267c65271315588835a7ca724248d627bacc838c8a32cc8b87897a4e8b1475112faa92a9d0b345c3c5bc4de22cc4664ea312a4f946b77d853ac4a3a6e5f0674a86758c9c4aa445b8f993a8d56b9)))
(br 123
(br 134
(k 7 10 0x5987b1ad2e1ed7f4124a9b83dafe2639c242052e648731a66b4692f4587c9454ec650a1f2d392ae41f2b35a8f9256b31ed7e25da6cd07ccada65389d5f8a70a749a1427e27352d52e25a9aa5c4bad495afd66d7)
(br 92
(k 7 11 0x1394840d659c8e120994f91a649ac22d1ab389835c8d118fd14898a89ac8b5997e28da72505152eb3958cf2cc7ca574512e488b342d94b29674acf9a28b392a74d61673750c951ae599a7250a1c8d2b4792b22217e468d59d151719)
(br 155
(k 6 10 0x7b05b5989711695be432865538ae3a92b4eacdaf1928a1ecb36282ceb67b22c53cee4a35ca726ab326abf95c2426a4089727e56b32d89f4aca6a229ad2cf629a59b5d1713)
(k 7 12 0x7083d98b2384c951f2562330913564a46326828c97f1348896c7c4b52e4d64628ca0a6aa764c4dc221252e7215e831314b59c65ae9d1666997e0da8f2ccd32fe122cc5997e538e709958cd1115f9a664b863e257098c84bc6462b24bf3362745))))
(br 143
(br 85
(br 88
(k 6 9 0x1334dcbe7922425a3a918792268ee11664b898a4a790b338ce43abe51ecd26e5f8b553bac669460d69522290bd52eb9)
(k 7 14 0x25c98aec464f69d2225363a89272aaa9af93ac788e12e4eb35cf62445d926610f2489d424475a7e5f35cf29d14e6b92e2456e898e927384eb2e4d77cd6447a4e4e5ea75972a312225cd23d8bbbd459c9c5cbad1a0eb35eb270973551af2d1734d45c46c4513210b324af905cc94953ca25223d4649317cbac7c91ad74eafc2349bc74f216a4acddf2cd))
(br 93
(k 6 10 0x435d655ce189cb44ec641ddd63ae26f109512aa75aa5e2dc3da9c789de27231597a92a1dd622730d3c4324ee9d89c3c4793a275ea275c2fb1ea2c5c2d3)
(br 117
(br 95
(k 6 10 0x172b112a5ca743c4889e4ae055aac34b94dc9abc4f6a70889f29d3b91326b374bacc1e66ea2899236a26287ccdca72a27c9dd3aa3)
(k 7 11 0x4dc9189d15e6e4b4f148cd61f3373c43149d9ba46c93ba8c2e5e228c19d2637a8449ad66eb314650939127595a858a267b28e46a70b929e4628c59ac66e44de22e5373c4ce48c59a42554f54d6a337135ab886d655590a7255535a8bc4f214f2326299aa2f14e858acc589465f13922567132565a97))
(br 61
(k 7 11 0x17eb327e3b92ea31664b87725d471307922739919f643cfb2fcd3a2889a5ca7869210a73c9115ad6453947399bbd42c57e26e9d5990f2fc4b93ac953b840ce9d598772c54619e6984b5fac52e2747923451b249712e428f2a8a56bf53ae4465134e9a62e44dcf2a72552e2e57ed7)
(br 125
(k 6 9 0x1c22e5122c4e69712e5b99e132cd465a6930b71324e88558cc4be4fc589194e9dcb736919172b14ba8c9b9e22748eb3491448acaa2a2a45328c89728d72b3)
(k 7 11 0x232970cd9ba462e4913361e1e4cd2c52eb326e25d1e2e54e1726f25d66a3066962534bb4c478bf2c52e25cbf59cac3c5664653b5182e54e5b8b18ba76a391856d4723151275726bc646bcb427572f14b823273a293a789735b5f835d2a25e5fa74b15ca5c2256e0af770ef2b9ccd74bd6da66b))))))
(br 103
(br 137
(k 6 9 0x2d6729d1a44b96a25d9214e1dd2f519bbac0c54196737a892711a3c992774ea440f69d538910f67da75661ac954349f0b7b29654bc774fc9fa8a0d2eb9)
(k 7 12 0x1270f61eaa327d0d4590d7589da8cb152d1f3710fad88ca1e7b2321e4b19190d9b832c650da1a2d7222c86c3c86ad5ea4ddd6a72468784ea6f0f3c497a4e28c52d67629e5219bc65221ad212c4156a24893b190f53cc3cf15cacc8c89720c908b139cde1212a58c4425ce60e69786c85ea242b308ea32b126f21398a8919b2a2e769709545add72fb))
(br 98
(br 117
(k 6 10 0x831de6ea321a8991391a9c26f1351b24246a3868b39064bd274dcbea30aeb3272a789bc44ad2323b37848d729e2625699d0453c8c53d1e1abf)
(br 107
(k 5 7 0x8322d0d03dcdd4264a9c7d9a63da7c9b87b5093abf)
(k 7 12 0xbf26eb11ec16f2b5fa24538a7588a75fc8c1429522f135d883254498f125507135b913226ac9273113756e122de266d0ee7b51898a4cb726236a8c899467b5f82dd4683226879f63ed13ad9e4464ae1e5198e89384afd66911624ea1a24689a9c4c5114e4be3da8e6e14e8b2b698a8cbb2b63cace1e16f0d28a44c4451c25f628da647423cf248a2284c8c2f8f6adcc57ef5)))
(br 153
(br 78
(k 7 13 0x7917655a547da8c22556bf0953ed56232fb51c9c91a628889197f0d2b71105f5fcc5322630f45c2fecf11ac9114c49b9df239cbd4869234c47cc354e3e49f29e56444c97db8415d7e0c6358b125a5da617e6b3ed464eca32322e8c94bc7a93192d64f21e48332546a73dae40f6b92554e0575cc342e657115fbac20d4e1acfb3ad3e45c955593145d1d4657ed7)
(br 88
(k 7 11 0xa711953a5cd3126bf07d9cd2e5192b3edc234d9a75cdc21e799893f1e6223ed9a8f12b2f8f9668e10f2f55397e0797ac45197daac3c9194b8975f88f11e7da5d5610b192ac4951e7912efb518959117da5da6b9)
(k 7 12 0x11143c55ad45c8ab8e92b888ab878f521f313ae1a790d61735b3d8d7559d7630f61e52e4483d9570f12b5f9f30d708892352f0f6792fc258792fcf68507c92f19358bf3da8d7225cab6b9210919e6422e57f0d75d44246f53ad4e34cf57783b9de6d2324c97c4aa25f6bb)))
(br 93
(k 6 9 0xb110d709237a9d6a7246448f5112e12fbec4e9f23e4738490f45deaef10f125709d717599211c27ac3d2f538b321e9797df63ac3ad4e1666f1de2e9d1f64d53187a4648e2f0d25e538778bbc62751)
(k 7 10 0x2e423cb9778e1424b97da8c81a2ea1927958a322c84a32977d87f0aeb977aac4aa4a12e737a8732adc20f6975c92b2571175afc9b84bd163243c4dd1695c444dd2b4bc25ea43c2864b0970888a132b758a18f68d2ac88afc92c3c40d2b4ba4a2627b42c6572a7))))))))
(br 139
(br 85
(br 138
(k 7 14 0x20ec91de8fbe4127358d36bd05123aca9c76724751134d722dc359bd1f7c828506eb34c7c88364a7475aed476709cc7c779ac8f578aac7cb3759117a8b323ca8c3c9db4d72b111d4492735d1d64972474d77cafc496825c850b4c8f8cb3ae6e932aa32e4ab19c90d091256ab1f7cb342ccd7555d68f8759af4192857aa24deaa892e5eb21)
(br 143
(br 88
(k 7 11 0xf542475838a359a0d62fa3492a3c69a5573391a6578f92cce675c74819a691a32516563367217c34eb3374663a1a6af3d44b92347b3459baeaa751ea0a696a248f579d6bb14584891d5491cd5722cdd6ad)
(br 68
(k 6 8 0x5a99235e5b591596b9217a8968ae9584d4c848875d939445ae8d091759ae5c9754b612f904b489ae5c8ac9cc57a4d2a3add22aa9135caf1cd7f1d)
(k 7 11 0x35ce928a6bb2465c24232914e59a2cdd634dae8d1928c82fa55a621291659392cdd71d1ae84857a54b58e99a32cb549522f91ae35d421f2874785790f070a6eb10e39be52abb1ae7a89584874bd4acb5d09468d7425f22cc17c913785f499023e4e6951f265afe3a9d)))
(br 93
(k 6 10 0x95058abd51919091f29515eb195a3c10687849097a921254b1579d608d41bacf599c1c839d6ef1d6495f24b5122447aa2642106eb12b3993335a2499be52ad7)
(k 7 12 0x21acb19695c748397eaf0e983bac448835551d74bd4358f90f5a08733d63ae975b5c9b8755f85c99b193d596958b93acf50cd9c9d4478f535a7c75ab60e1a68925c514acd55255c8bf2868f5786b0ea95a4a8f66911484a2c25eb230d34a9435c884a3c6b17d9a3a414cea33d0d5e274af29b097ac1c2985377bae8eb1))))
(br 93
(br 120
(k 7 10 0x22aef4ad1f2b64ad06778d323f234aabc2cc90c549d4cbd410e8395827c934ad2c34926838389a9bc919c449a46958f837a8c8377bac419513b8419a73383862b25390c9439674184ace4c93bd45d647c57d456713)
(br 134
(k 7 13 0x41966e12bcd714b999d61097cc7c84c1c13a8d83d66460d6d76989d34d961f220f5991a745abac4ea250687043b2e1248d097a8b31927cb2dc24b465c8dd6a30f5659a6f71d6107395a8e1244cf648a5acda65441de822750946d6e4713)
(br 78
(br 140
(k 6 7 0x166d315f1d424d72a24eeb210e48ad4c5a6c4c918f913eb310637b3d2244c41c1cf94391323a7ca0c8f859be6ce89b4d5f45)
(br 105
(k 5 7 0x20e77a3eaf1668fb845993e1126b43c4c8992641d0e495f2d7)
(k 7 11 0x1093e4495d6899bc20d0e37843c4ce110ed79c895a3eeb385f2b51063d596929421417a9bc112f54251a87ad8f5284834a88310e4f9ac23f394251a509de27231de35e4a1bc1c289424f941a1e570f097a1d0612643b2e3e20e0e24e912bc3b923358cb41bae4a2bceb7784f8894bd0e6b1d623eeb33cde2349f919dc3acde3150e67a0e26c9)))
(br 71
(k 7 9 0x932cc8c9bd0f0f5a88f57b91984d0c7aa3e20e0e244af8cccc508e121d1a6486b9c2b50f97bb26c243c7cad4c9a9cac21dc225612464466a3432130716a4251b1fac909384af588e14ad193d45a93e67a5457c95ef23)
(k 7 11 0x2c647251631910f324d3928b38cb2c589ef2b1eeef0264a3359668d918b1255a71f0835794658851a3451b2495a26d33583bc8c51b2457926d38f8ad07769abd8a23ee10a344cdeeb509132c470a8ccf24d6612384c7c2550620d0f2b0a12cdd628dc26b95f250ee509395a867a0c519427764c4ea681)))))
(br 101
(br 103
(k 7 10 0xb52348309d46a445a8b52467aa34c94ea3c4e8915aa4c11a3c906b94e835b25229f04695140c3dea2d492a3e20e6ec97590f2a220d3b1909d47b2522a308ec651348886c3c3c93a84cddea47c2b4958f88374cdc3a4699183cab48396c35d613f210738fa548cbdc8695135c4d7297)
(br 73
(k 7 15 0xe133466b4c2866eeb14219d6a3366e5f9a6384f50c970c1c475d23a592eb4eccc848e16489693a9ba8a48bac568e94eb84aa8d39cb351a334eb2b5622449cb349ca5ae1425f2564aad4caa873accdc2f8bf34ce648d863b1f109334f54b9667cbdc7a93a869210a13cb366e0e13c9f3554757e474eb1464eb85922aa9db85a715)
(br 123
(k 6 8 0xa10cd2b4e6698b989a5c3e572185224ed1364a8c172f9519191a72b44c8c95395bbc54cf9969598cc7d2e87)
(k 7 12 0x39c7c23acd8aacca9a8a479454388f8aa841e57269a7c7495186a2243672545592571115583a47394651a12f133ace13d6823249c993418a891aaa96a5cbf3242b3231cd7248dc28d8f8698831ad2e25ceb64d141ad2e69a551912e69993154fa7415a8515a8151843d473b47881a466713a752b50e11ea32cca134d3eb1))))
(br 117
(br 89
(k 5 7 0x272f109d4990d0cd49cdd6a485e3151454dd425a91d7884bcb4509394756b3723a7cbc5271f)
(br 81
(k 7 10 0x143070a11724eb244366af18383fa0c6b0f24ea85df1503592d4dd2341d4626cf12d86942283130ee15d07376490d1a4e91233915189b25e2c516a7889348c90a6a9cbc5223c5231e22c64642526975687893a5c97c48d3a499dc2e4de918b94b9ad931f)
(k 7 11 0x2546b10d3a66e831ae2669d086cb44eb2523a8b3d069f1720d74353f334e84b6292311d4e8694bcdd9eaf11f3143a50d448d641ad435ea6226834e92144c20d8ae99bb2422677d4d8a8fbc55e434e912e5a8f135c7c4e56a2049d64c4d9e93)))
(br 105
(k 7 12 0x41d1324c3853a5cac4439aec51de272972ce26f713a519394752e112b95b8e1334d749c7c4987b8a36296e2616c93779ae4546ba3a46c7d673b14747d5e5986b4b862951334b3d162a6b107998173454e9ae8e1f3458aafc2bc58a2a7bae4a89ef131ef0935a5d0e106398d6384cd132b93fc5444e1a3984c9ad72f75b8a131462a2a8304a9ce2ad70737bacd3f2b)
(br 89
(k 7 11 0xafa09f248858d154156c8c7b8f52e59e8f85cc7e06244cf3dc2848d7b8f12c63e1e31f8e9ae6b89d2c9b923465373c626ad90f0b589d459e3d45aa47258a8f1226669f258c8e3f3b0afad8cd17e669625b0b1919e26b8a84d1c44bae63e1455ca5c464b52d92e1ccb991a7def2b)
(k 6 10 0xcf23abf35c3599e8391e6bcec19e8ad0c479151936135c1e7621a78b14cf0ee0ad3258af1274bf3b20e314b93c52e13ef72b63493ec52c6463250d679ae26a3)))))))
(br 124
(br 145
(br 113
(k 6 11 0x43a5e177197ba444893a428ab27d2a2ccd32ad6210f2b978b334deeb916a41d5623e951a64188b3ca1c21d1e1ae0e86a3eabaca5e2766b7babc2ad4586955588af9789f2ac4690656a9dd2eb)
(br 123
(k 6 8 0x1732b10770a8427e6e77a0e27e568f19a57922385092be562e56e2e484cad3eb316629e86958af28a92c248fb853a2bce1046a1caf92c251ebb)
(br 93
(k 7 9 0x2629108786c244550e8f850d1453aac418a7a2a75d232c5396e5551543a0e1ae10a3c35960872fd1ca7958869968712a78a1a7729e3eeb0954f84aa7eb22b29d13a2361a5586520e8b09438a2a0c55a5455ac55f07)
(br 88
(k 7 10 0x17e51c8753c0c5f93753bac518cd59833b3484a1d968f0af06b4c60ee1698e1598bf75a74538d625aaac7dd62156632cb34682552e53baccb5f82fe8f311acb369ae477ab624eef3594e32d370ce2ab318795a2bd3f079988f0ce57c1c2359aa70ad3bcb9254de9717726307339092aacd3a8531aca356a1e3eab)
(br 83
(k 6 10 0x83b85d24fc9ba0e7966aac13e7966b2c77bac2dd662128765874d1c86a1dd623ae90874e8e121d6b590565773ad551a0eb554ab35571f1c25c8ab172896686695e5cace5f15)
(k 7 10 0x166b91667591e869721ad56bf2c277a1acd15e25d961729709737abd661094396e9105b9ad2a5fabc848f24a8b50a695ac9d29755c7c21e0e3bd07699d615e2b274d15c30755875bbcb305cb4d0e475564ad2528f0d75afe2a28c978e12e4deb315e2fc83a54ce2552e1c26b3bcbf43aae3e9d))))))
(br 129
(br 103
(k 5 8 0x2560e9d16ee30b38ca0e8f89dc65c6af097296838c8cb878cb64ae43263eeb)
(k 7 11 0x11147423d9a5cc6428ca732d0e41cd74dd265b907276a723287a3a4ae22b155ccc0a7aaae65e2e56e57d3b558b751c29d9b3b8c9534ed2f92c54a5a6e1c275a7464ae65e166b95b8a71c2324b74b63a23caaafcaaa5acb98d4d571f1665385195f1934d0e35c75ad435e771934d262e4d71ae979d32b5b8246b288ae48fbac4ee0e5bc7556e3))
(br 117
(k 7 10 0x2c5151c7111c627e5638c5397f4714e29de2cf86886bc53726e54e4b418ac9c4b61a719e29b8c9213373c6763c4e309d519c67b26e719e293979371729bb244995e2554653bc43a4953ba5d9e4dcf1324aac45571f)
(br 113
(br 131
(k 6 10 0x98ae4d78ca3a35d27471224cd065a92778b3c3c6b223a9f24e6e2e48cb5c35abc5797213b1948a8cdf3b23a35c93a1cea4ee4a2bc8fb5d261af431ae8fa3a5664f5308651cecdeab)
(k 7 10 0x5b8f134d732f1265651155c9c6b895abd6a69a2225ed3868a3cac2ed6f2722a172d32868ed78cbdc4ac9390e6bcee322444aabc51ae5e22e4d71462bc7ba45273b32e6e2b3272dcb9044c766e9d96eaf0aac66768735d571f))
(br 105
(k 6 11 0x2ecb14fd1c5c89f669af1512b5d85b93b6bcae2a1c24359a9f2ac872dc2568755b5e670f24a1ae8ccce8f070d7928d797827d9a6bc666623284a1a9f0be92a1a132b35cade56f7)
(k 7 11 0x50cbf1565bc7c2fc66c34b95bbdc19e832ae0e35c2adaf2d1072631f3bd22709ae9d878f113e4356e0c2a9ba4952c5572d0f7489c20a784b250e325574395aec58a2a19a931094b90eab8f8b91721e59b330b1a3a6612eb93362b3b051ac48fa5c4459aa79daac8488fa5572cf8782e59e0de49d2cb93c63f3b15633d722ad9b338392b27695b344559267ae5eecb))))))
(br 136
(br 103
(br 125
(k 7 10 0x4bac44c8b51e53a12a9f12eb139bd46489d5d8652d44f9e5ea276128703baed3a4bd6721a20dc7474f92f1964a96741d1d2eeb29aaa9334fd2f8691d7189910a8fa250909d899334bc937bb268a4bc9f0792552f1d11649b266eaf04756e58a2d320d6c910695578c928e834e90f09d9789d8ea0d2e22c44a5c21cf73292e25d069d26a4bdea4a8958a9e53eb9)
(k 7 9 0xb31ea5cb2c27d72e30af8e89d15ec5898b332d3738e1e831138183d9134fae5964351347dd6971ea2749babc4ec7421d3abb8990d75ad4658b9434cb818b975832d2e57c345d90e47dd69d12e65ae626c9))
(br 85
(br 143
(br 169
(k 6 10 0x11e59ad447966f52542c4bf8ea6216e2babc5da1c69b5eb2891c621e6b9e5121553cc3c4792a6758ae42fe3ac9077a842c66291a3cb30ae6b90e897a84492efb48d2b09)
(br 88
(k 6 8 0x49ca6aab372b6aaab30f2b2759d438cea5da1c3bd3f4ad0f2309721df66995d5840ea8777d66464c523718fb1619f9df2338dd747)
(k 7 13 0x5d92e254976b8d72b889176955b85d9af593ad0f3b0d7699c747084897669d4bb35ceb9d8d338c11363425f6959a75b0ea69cfc7d9c6eba3a468d0a6abacd11a4992a25512b79d82fd1a4a8bf44ade461468117214e753ca3448d7e9d05f1cdf67595d5844ed66463adc6950499c65f123ac9cd2a5fa268f1d)))
(br 138
(k 6 10 0x43d9a5fcac51c9f35e6e9592b4848eafd12224919f64749f9b9e573610e39b8a9b34bf958c92e5f7350fb09f9bc8d2b7a83c95ef544a721546d04793e55aa9e572b1)
(k 7 11 0x3bd2b3ec0b933597038c90349c0da3ccc50f23778d340e563344aae4893ac669d64ad234fd2d5ca5c4f9763aa1df6b12566b92b13b4b17e59d9695ac66232d0d4dc4c56b2b8190d35dd62753512e17c894644b8f53cae68e334b912ef59bac5f7330ea4c4950d74aa2448d374aae6c2173233ac5799a759d41f723579d695588759e458ae66ae3)))
(br 91
(br 113
(k 6 8 0x20c5dc8cd3142132857d8fb47c85455a6d718a8a88e9e48ea0ca2b4d12af0d344891a144f9e40d7554cb4e2ab9)
(br 92
(k 5 7 0x12334e72f70d38f8d33edee890d729e5625c795988969825cda4289f3ca25f715)
(k 7 11 0x464ef17669c7c598d38f9de474bb89857b1434c6520d5e897d8f735cef1095dc7c5dcac2ee3e7bc4c4c89521d123de12fba9a04818b30bf44b4c2bd12fb8f8d307b6bc0cfb8a8731f6d710689889205f6af62cdc29cf22ec7d8c989bdcea1771f0af898d33edeaf7448449ea6bbec12e8735d322fc97449421d48964c4d8b0d)))
(br 79
(br 113
(k 7 10 0x4dc41967190cd7b8438896bcc626d31312cd7232c8acad9b0f0448f3152cd5e10a89455ae35c1552b47758589128aa2c439ee9d0eb9aa2a795cbeca298a262870a74c8f255758d320c8e9e55e4559a13a8d2aa8a9e57323)
(br 123
(k 6 9 0x91c642768f2ccd769cdc34d1218a6bced2e4b566274b991c4c8c896a469d116b9898f512e44966e10ee59abc45966b90952e52e535128ab5e6efb)
(k 7 13 0x34c65c3c32ddf2304b6128735d8a21cb958bec3be4686853c8c83958a1172b17dbac19269a2465a5e260af628579ea991c2c92e53a7b09d4397259d37579ae8907ac3473628994653a0f2cb2c572977d92b13b132c2a38a0a6aa2a76ce6bbedd73326e658b9958cb34d23778325732b758a3bac4aa6eaf14575a1cd713a254d73cae5f715)))
(br 73
(br 151
(k 7 10 0x7bb347db5c81862a5df6af1a615e893ddf634c21e8e6bbeea6334819f6af1f6d79ba04555f6325d634d13192fb3ac7d8fb41aed0e47c4bc4caabed5e9d206324d72ee2621ccd2bc3d512d77dc34759193ecd3668fb57850acc7dabdaee3)
(k 7 11 0x11323a6bb8c6bccc7dc549ba267d9156bbdc8a8fb34c84cde3e44d761c69ba84449153cbecd36b95c5d9ae648bb226c914ed7a09628710d7587ab2ce37b8d31a6e33ae3e20c86b5cef1ae41cdc35e6e69b8e061c28e99ab519a3d4eb3345fb5cf646a842f97621d92a312e5dac5f747))
(br 67
(br 151
(k 7 11 0x45420d5efb064906bf4ebac20d3a18b1328efb1eeef18ad74b858ae487a569d5fb4c1f69d454899f6c541862c4cfb3ad92a31065a9131f7534ad3a4c45aa261abb12b9188b8789d4187d8fb75a0d461f675a0d5e09d4ca0c75a3576e3)
(br 145
(br 88
(k 5 8 0xeb3d4c50ef699967199c275d6275964ad13698af719d4699c70f01552ae323d1a4656abb)
(k 7 14 0x1a6794ea1a2868a7189d38e72751c70f1554e97286862afcf7a2b246490d5aaec539ee1f6868cb8fd15554e88f274a2c35761774571a341967dccc65c7d3a34ca3629ee7187da2683226c90899644d4ea345aa5577531967d8eb538fb8a889a8c89b4d8a3edee4850d32d2b1eefb44d762ecac9d6a71063cabdc741))
(k 6 11 0x44c62d4ce32c45d8e32ec978c91364913698bb34e1f6f0bb5aa1e35df64645dcc5a634ccb43cd74bd647b8a32266bb4d8a43d627191316b315dcb4456563263e718b11929d38df6eb)))
(br 151
(k 7 12 0x59bdc34dae2255ec50b1519153dd6626ee1538eb5d8a72cdae29cb12244bb155e811ae5d903538a70bf53abd1212eaf35d8b0d0675990910653b240ce795997623ebb6497dc2758539e4672ec2fa2653b244ce267da0d5e9d0b329d1244cfb47d3a1ea971d6699666758859c3caaafc8f897aa9aed323ec98aae42cc8ca4658e1ea7668770ceb308b9192b4c61ea75c8b31ee87a9daee3)
(k 7 13 0x2bcbb26609d5997657947778f9c6771962e52a898fb26e4ddf73347d6217e58abd8a9722a71a1e9f8eb8f8899c6ebab8b332ce33ac6722a8f9c71d1425aaec89b26ee4cc90c5466b8ebea711347d37599c62731f1c7135d8848bb3ee8aaf1f6e164bdc2c4b92ecaf338d323eeb146fb32d2e1152c5724ad314359b0338c71a628f92b86bad4f47))))))))
(br 112
(br 145
(br 123
(k 6 10 0x2c484abcb71723253a4243096243ab49ab25f6a325641c899ecb750835a5e3e424438f70747b4c56e7219ca713733a74af9583da04b95bacc495426494529d258487727626bb)
(br 93
(k 7 11 0xa32c4e90a7979467487d8a189adc51a1ea6811d2588f60ada9c3d0e8f2263a513538773790914e41c3ca9c4d0e9d08d2267b3b94e34cac9d2226822765e831460ee539072f4eb2444a350e28c418f6a1106a75bc3495a3e425f6565213a54eab)
(br 88
(br 85
(k 6 9 0x8f2263e9757c29d1a25d120f28d47d1c4de061ea4ac0e3e52d394cc468a14950e45d1e0e67131ad8bf116a7a1a5624aaad1e0e19ca7096870be978fc3c25d1a41d161f68fa0e551b50ead)
(k 7 11 0x508eb9ba9c4aed225e3e8f0ee3392e9d0538f54b92e3a29c978789729cb333ae4173134b84eaccaf08ea74732e5662e5a6978f85fb4ccb1967d8b983a8e8e6f0bf7591e28ccb4e86599c519a70f14665ab57287))
(br 83
(k 6 9 0x20eab08781b2c86bac3d91a8e88e9edd61ed962b434b247496a6693b1d55c7c8e8c9a083ac83429930d9089d2e6262ce5f15)
(k 7 11 0x34ca9b2c48884aa26696f1d4bacc1ada6598f6af0c9246b225c5652287a98b716174a5e3aab17e5b897598eb5792155c545983599659a5e262bc839f6a31074350ecb26e7d8a9a6b5983aae660ac9d489b252ed31534b864d4c86a350ecb22697acc4250e8e843d4eb20c943d4d1d74aae3e9d)))))
(br 151
(br 134
(k 5 6 0xd33ec59c7c43c45b26065a4b9325a7151314561e15b43a25f6bb)
(k 7 11 0x14e7b3dc8a85da9e1e2ccd38f884aedf6454f721e7d851a1c50ade26bba981fca78a8b37b9ee6e8122a75869a6e64c5459c7e0629c6bb4c95aee1e2630f28a28c832ce6b097d88726e6f272812de84cd42ecd36ba1f590d651976a98a31353baeca73d9330d7154fb26269d25a4561e6496628cb722a64a9cb38186bc3c35d3a58c4c274f71f3dda609f64c551f7588ea3e98a7428e8eb13ddf6b9))
(br 157
(br 85
(k 6 11 0x8ec0cad8818f28f98c3c11ae94e5098ea4b0721ebb10f7d9551932583ccc4de0619b2b4c61e21e35e82792e487ce4c983c544dd4e52e0e425f6273154c61f1f)
(k 7 11 0x1ee6bc4c838a741e0627626b523e40d538389d89b24d316244dee28b098fbec44dee8f889b262a45607372263ed0f1f707a3898973131f707998fb06ba5d3a3ed731341dee4dd0f34c698cb44e1f39196b91ee89b262a9f23e47cfb16625d0f898933ddf753408d3212b3167159b8c940cb31eed31667bbed72b7))
(br 142
(k 7 10 0x8fbac64c0c7489584bec99893226c98a82e662cb41ceb1092e562fba3a7c26f3925681ae495b262a2c4bb2748aa3e5da048f9079c84ac7e1274a4c8f90747e2ac9a98b3cc44ada70720efb256839f64e63f030e98396350d038f8e9425f6eba3aac4c60612e3ed0355a24819f6938f9135d895c0c5cc4e2ab7)
(k 7 9 0x41c8fbacfb20eb110f41e661770f0c975c1c64c4e2a4ac7dcdc25d3b137b865c3c27593073ec7dbae8e9f10d7d869c945893b33838fb2ec4ecce1e28654e570f25634e722557248593078a8fb3aca19a6691f6759a6b10879e6b2748e94855964d4e3eab)))))
(br 142
(br 103
(br 117
(k 6 8 0x4b52f1f3ec848a3242af1470932cdc2256a7d8fb849233ecc974a742249bce56a7db8c7d90653992f1)
(br 125
(k 7 11 0x4dc3c873458793a51e1d29516639a2a99788e94ebd43c4ac932e390859907499c44b96e830d297cdcf28985a9e3592463796f194aa4419d3e28e9f262b34e85892a64ab3371624ac1d1612a8322d6e1ac4ea5429eb3c4ea2879135ba0c978f25892a8b4bae444d9248d2f24c91a6a97a0d2e2274f4cd3b17220dc72f5b8a9cd490d0c74cee0e3a5594241c5269788322cd224c8b4ac866eaf)
(k 7 12 0x74bc458ae45cc1c57893126649ed3a52d731308394e59cec539668b4e88fa0f23147a5ab3194783254e2dd6683a2d730321e2be46123190959184aa4632b50932555e5cbc676e320e3248c9d298c1e26bb0879313a6469d1164ecdc2549d74bc5ea234719134ead44e9c719119564a387bc41ac8f51b252212a9116289a7440d2a4b49d89a5d72cb)))
(br 138
(k 6 9 0x47cfb14f132ce9b879244b3bae0e32c27596fb5fa27410b928e3e13e579ae9d1ae35ae6273920e0939b9bdf721)
(br 98
(k 6 10 0x97abcd74ec0c2bcca0f6af1533db5d3b130a3898b781cfc819f644e763ed3f07023d4641cd69f2dd2224451a7444d3a9f102b757c8c26e93578735190948c74a2639a4d3aeb)
(k 7 11 0x57c0d3f48c1d3133ecf63ed56157031263dc4e7e3bcfb919133a4bf75a74898e93ec5bc4e462be0e13b1341dd6bb0a322451a74a7176275462ed4f2f3d848912bb5b8b52069d9762d5077dabc69b5c74a763c451cde5eeb49875a4c9117e9d24a74a25571f))))
(br 103
(br 88
(k 6 11 0xbb274e31766589bbece70919613afb4f82354ea31164eacccb87884a3c5a91a9d5dbd4719f65dabc7da26275969b8792d45aa054e71bac06383a7c45c3cf222c45acd1a0d6fb11f35bad2eb9)
(br 79
(k 7 11 0x6b1722d47916c6b9dacc1ae76e3166434f183a26bb0e9788f242483c4d0e1929d38c35a327abc52241c26a7983d652144d72cb26e485152b290c35ea58420e9e9ba0f355c8f78988341c5cbdc25c8741d1c9a873accde12fb0fb848cb3ece3053d1cd3211c6e986853c9e26eb)
(br 151
(k 6 10 0x5cacc43448ae566719ac234489730f599c68b11321c42a12b7192af4188c992af45966fb083848772a68693a87898fb13ac93c55ebb1f6418ee2133757946106812e49ba2d2eeb)
(br 70
(k 7 10 0x14659c1d1913a28cb30ee9d48c4c11ea311341a757620c9159c247d86b5188789d9c97c9159833a9ca31139c90d74a75964e5213dc44e729d0a33dd134ec2576f51f6719512759643c3dd3a9159ae43b8fb44c86b2d2e44d1f4dd4644c9ba3f09116418a356c354eeb)
(k 7 13 0x4654b44cf73a5212b44595e5da642b5f644d37758ad65a5c649c64259608586a0cad75a9c8f98a748e64866e0cb3ad0242a0cad10940b261a3ac83a2de24251ea302dd72848c9899d2831d2b37d88f28c970e9b8a1d962bc9cbd49cc4c64c25762bca3226977588b226bb1d69710932ceb4b88323d76ad0898c990a0c8b7d9d63ed76af0bb418649e28725d9647a8cd353)))))
(br 117
(k 6 8 0xab9de26bb13744d2e2fc5fc4d0ec51324e9464b8a324a84a74a2bc50e21c9755c7c2e64223e9711f789414ea1e26284b924a9d2ad7f15)
(br 92
(k 6 11 0x21a7dc8455c7c435967d8a38fa2a34ca3978838978f91f89b4c43a26cb0eea33d90d3ec1ae27154fa7422a8f9ed4655a9c516128a86b22a4fbed462dda6f7)
(br 132
(k 6 9 0x21ccb2ac51a9c3d90d08d4ea1cab27e0ebb1539a8d39b8358ee81176285469d898a2aed4ef7145435534bd0e19453a7450b4c3b9064794ebb1424ebecf634c83a26bb0d628bed3ec5)
(br 87
(k 6 9 0x47c699f655a7428cf6a71210875193f597db14465f697a42bb22a13e3dd1632585530a723d2b8cd1576f707b5393a14e35bc49d62835b15a647c205163dbddf61a43bcbd532dc7b27d7713)
(k 7 11 0x23286b2d1506d17d46c510d7d89aa760ebb05f5191941d76f717e47cf72ed6e0ee35aec35bdd3e2b653a8c35b4c34cd61167893aa353c54204f13149d51c7c6994613ed328d3af7132265e227ca2c352b4e89d29c20c774e94653cbc54d466940aed0f13))))))))))))))
(br 122
(br 120
(br 127
(br 148
(k 7 11 0x9310647526af099a4e3acf2264842352657cff1348895c84475f695ba495c4d06b310723afb4989ea0c7111ae94e92b53aac48883a4d562d54e2268e94395ad445686899fd3acb0ea32d134890631476314f73388ebeccb2aaa3c1d26d312183a2614e484e94188322e26a10c65b91369a64d21ace944e3a3ec8329ccf1eeb31330708724e0e59c4d1abb)
(br 142
(k 7 10 0x1f689a87152564acd6908cb9793d4ce2633c988b79eaed2b791562cccb44d4e0d64ab2d9e0b38da674f44d77390b353869913255967f545218a890beccb67ae48d99612b4eaae661664856efb10f4eb2d9e26667266a71f689add76e9)
(k 6 10 0x2373913a9ea641fcbb8da2e87ba45999633df61f6cf2ecc5091ce576d383869ce6260c58daccfb19e7bb2cd31322cc34c1dd2bb9ac841a72349c27cbb3f96e2eda74d4c95116e32cfe69d357315)))
(br 115
(br 105
(k 6 10 0x47d0713f1305ca8e3e45451ca60e1335cab31d2673912e5987f95ca6269d2720d6af83825c915793e1249159ce626c52562cc48c7ccb848910faaccae1a25291ce4accae26f7)
(br 101
(k 7 12 0x151059c4c9ac1e52246a3c9e2a9d25210313102a3c3ea22470941c99c3e6aa71464d44593b279189cc9e124ac95d4451c9c3996751967431214f5674f8399e54e2449d599094e54735878539232cd3a4a5473583b3c9492784859a44679672b868a3c9e2af7)
(br 117
(k 7 11 0x2fc20ea2a30998987126451ae61a8aa121355f9470744e529d069227398e91394939264206272948d1a47d0913994c1c8fc3e6aa71462b29ac36561aca38f90f48c48e1a2731f87cd54ecf083ac8b314f1394824626af21e89acc249353ca9e72c5)
(k 7 12 0x8eca48ea9c9189dc8e72f724e5bc542fd3a4cc47e6a7353aac8f8b9455ee1355c565adc9c43d39ad85f359168d6788b21283a1f355393921ee9628793a42bcd64d4f22348374b3c1e66aa726a8abdc748e94194ec595891a53394ac9ea72a0a521ef394a51a9d25228c8b5ba9c949d21164e92b4ba0479252919cb1626b3))))
(br 139
(br 93
(k 7 10 0x6b11a770a32651ab322a94923959594a63e2435915651ca60e71123a184c8da60a1e5610e8d83a0c84935426568f9412133583a541333126b094552a252eb519157bbbc56642848c113e4a9a44ea663a09da89deeb11a4cacc35a1cb716677a4e5313)
(k 7 12 0x6b0cf27e761068d27cd62e63633c6798ae913ef79592947626b3077ca5264cd094a494ba53aab0794254620e77a528fa8c4a5deab1414749f3f92946acd3a44c831d2b3226711139491f4a5d28d23e8a9139494784bbd264d48d1354fcac46c7d9e24c50506af0ba24dd2b312287a8d8aeb))
(br 145
(k 7 11 0xb0c842edf659bdc5cab24ce5e16e999084394790899a2d644dd464b893b2d3e4d44ea354ee975c3428ae94bdf623428e6e53b15d70912b539762744ed0c2dca7518a749cf33916e46a5627686e95981de868d12e4c54f3508b53c9d970f24222cfb12193b2ea631419c510e23cd66cb354f845acca3242cb0a32749543aed1b07)
(k 7 11 0x95b2c9b9376296e4ddeefb1d654c932cc837dc245d8f7484a36585dc85f7070a36592b5384b9dca78f84194eeb0c1275d2095264de25d0eb22e46093a999ab2e1e2bc930715c93274cd42b2993a61e8d24214ae987addf71d)))))
(br 90
(br 148
(br 105
(k 7 14 0xa5083348b2a116e1eca5598872455e1ac8755a24599474785b16e6b1ae7b50946f703ddfe73acc35abc8728c6baaede2724ae26e7ac97e9d1fe5650e106b75090723d56bb1118f881c757e2ed1b56e0e4745dd6d377d883be413d123bbfd962430711d9091197bec7dc0d0693)
(br 112
(k 7 11 0x23c8329c7fa4e8194747526fb09d819f644cfb8ea8c46d470ff2b2467fb5dee1af5b2561ee067da0c4e50648c4d3a13b230819199d4e113a5c0c8e91348c6c8ebed26b313a2764647521274b17d8e92c636162590d69112641d3a8313aa781aac24cb78991714eff16713a5850b5c46acc928ab38a3c46a9c8344e4611b1144df6bb)
(br 91
(k 6 8 0xa720c47626a31066b835c6d4eab057c85036788d99e46df29115f1d49bec20d4253a361dcd720c3dd1246a9e4619f4b48e2620ca128df6bb)
(br 147
(k 7 14 0xab3ac83b2c3ed469b94e33ca70d658aacb328c5d4b28d8b133a4d971d03194a8f0bf2ca96936588f3ec49b2d561fc3ece797a4266a967bb2d1359a44ada2629d5633c4ebfc52ea3176593f3e424d9689c5c9ba26cf7589d1d2174e97ca4df6830b145d56d70adc44ff19f13a58ab10eff7d88724511227391c44e94e6323646bb)
(br 161
(k 7 14 0x47b2c8b99e4e646bb1224191eb302ccd65fa453a41e367b8cb33a4c2fd26598871cef70d6cf22e9365a5c22ecb4b88bd4465c6d1e24cb141c41c5cceab0fa2c875b3d0624b175da8c13b8ec4d4652d663fc4ec0c92c6d5644d762064ddeecf226e711d1cf1b45556ff659fc25eaf7586794a8f6597622e83b3c67c7448d9ebb5187490358bfc52a46163454860e8ac5d5671)
(k 7 11 0x67840bad4f391f6157179991141d17b199c67976498eb53cfc2464a2ee221af17222ebb490740e729d196495666b9233ed135dbdc25c8ba4d960bf4e9269159895ac556538f72c5771b1ee4ccf77d867c34bb10e5d9672b46c599d2126e986bae2e14ebb126cb0b13a526fb2cdfe14659b9ccf2568b93967a7424d96598a721d76ff8981eeb395c5c5d996ff22e7fc6c958ff504e78e8ff5dc4cff51))))))
(br 124
(br 138
(k 7 14 0x9292a8f3ec4aea2cb0ab91bbc24cf232cef3e8ef4e87d22e779e51e1566b32c99a3cfb24e32cd327cbb99d84659bc26eef759517d9763bcb755c7d2a5452738475bbd63672761f4699d6799b869c461e3ad234187d937496369348afc538cb3f91b112fb5b8eb236cb778ff4ac4dd273ca4c8969b346999624cd314eb30d34992e3fb2e361a6cb7f895a36b317ed33ad3b2f)
(br 143
(k 7 10 0x13115612655d064e5b9dec124a40d1b5b8a0a1f119388d9d6798ab24d771177d748da1a1d7370f248aaeca2cc21d1aab23655c9c55a36b717644556ef4488d9e7271372563ae111155bbd3b3902ecff3b8790f8e8a09ac79cdc5d8bf79a9e1b51)
(br 103
(k 6 11 0x4351740c5d9970f22e2cccb87d4420683a1e9b9ff398ea4a8d20610f0f7dadc20c88a4b4b5d9e629dd727)
(br 153
(br 88
(k 6 8 0x5dc5c5dc6c2557628ccb13abb74c3c7da8a17653a6f4593c44246bb839698dc944dca7939c2778cb3eea31d)
(k 7 12 0x1c2fb12a438a3c1d1d1f7114355ed31d27d86b222fb4a843d2c83ba506ab26e43c91ce60e77931475f6a30ab8d8cb19a65c6ceb5451a3ae4e21e8ec0dc27790f4450d79a9c7da1e8b92534d6710769a47611f6f34a88698487a2f5120e7d9de9d5189529c43954879fce1748ff2ac44a3c6722f5121a41d56d311741cef339173b87fa468bd6d2543a7696bb))
(k 7 11 0x4448ebac75888a3b378d9f69308d53926cb127888b18e9258dad221ee91d30d0d39184e912e92c64f112468ba0e2c63725a290712a93c3c2561e41e971b2b6a1a0f239c8a71ff0f45c296873a6563a54b93c3445d0f3ed46588a5a56ff262a1c3cfb4ac76a2bb)))))
(br 116
(br 136
(k 6 10 0x3ac6b93b332c4f71762edeeb710ea09264f8eb08375a744eaee6629691aedee282bb8f843d12cb0ff2f89344aec5153a8dbad632709e855c3e8a9d998a9aae3e35dee0c29e9ec9f13e3da7576e1)
(k 7 11 0xf7b4849ccd1fa8d04b4aa325020d570346cfe5bcc5210cb2ce563dd3e2cc8daac53844cc562cb87b9c236b311a46e7aab32d4e1561fd9731588b332dee162892cc89a46b724a98a9b275dbfc47c614e94e236ab58829cf220d3b0f5d85dc3c8dc4e4a156a71aef72467faee42e1))
(br 156
(br 103
(k 7 11 0x4fc8c65b9c2eccb47c74798cb7f93b2ec7fb2e3a1e665c3c5997665a3aff1ce4e8e7409ff13a89fc435e640d1319675a074724e3a23c899969d9184aaec3cb2dfe8d21a83853bac41aec95976b309d51b2e1e898eb44d1f26ef388c9c25683818ff5d88d17635c75e6b7)
(br 93
(k 7 12 0x45469a364ec8d1322612b87a26e12568da26ef12b878d78da0e89b4c8624c3853a87256839deab21a22636b7a593b48c709a677aac55a36b78fc4448ceb539de2751b5995b14e5bc7c4f512ef888a786891a9c8dade26f311d878599af1b2668da562cd15a9c3c289c28ec8e7a46d2320e59912d39092b24683a341bdae83c769629d0710f0f48e26ff)
(br 138
(k 7 10 0x46c4fa36658ab46dd6ef1264e92b1af1b3bd07218b72ac938fb4c59d212869f5595323b43658839af1b2ac2ad124e926cb69bfc1468f16647a7432cab878ce8969b9c559462ccab3ca3627ca313b5193e23d567969847a8cb308f4f9464f55644d66794e8439c489a0448cff599214f556795388ea770326f1b44d26e1)
(br 143
(k 7 12 0x27646b320689a769314e48e0e81aac5990734d5628c1ee26b34e94ee71565064a48ceb8e8b328c3bd5659a24246951e5563d9d6a78788d93a6d07b4ec7626234a315743146b71aed386bcc385562ac77badae1ec709de79798d33ac384ef9b9a6f3498670f62ac733cbcd3a3cc79aac919e6b702f8e6f355bbc5b8d755b4d1311)
(k 7 10 0x47489b9c35d56ff1075592765843b2d1341da711256479de40d0d6bbcc2267f9e6462a67fa3b0f087aadde70c8c8611370c747796f11126ffa58711ec4aa247587b24eab2f90f48ce679799270ab32e1ee708d49d56ff09381956e111d8195b8793d485674ae2286bce66a7)))))
(br 68
(br 136
(k 7 13 0x673dc5d966559e652c5d9975317652d96ff2acc614e55d551b2711f2434b7d9e6b70a5b2cbba990f45556ef1e68fa427b8b715e8724e5e4bd133ccf646b4c4957687856e36ab9087997655c8447cd71b3dd6e2c4bb1565dc7cf77786b90f47043a74ab5d9e7330f224cab90c7cf769d644cc8a9eed7266909eebbbb834e66830be2dcd343aee9624e69ccde635c6b8635d9e72717679bbd6369)
(k 7 10 0x5dc3c55aa31d0bb3896f0d454156b71565d9c62a3ac38aee1b6916622a7f1c5965b90d69b9c819518e8899acb49e4cd86bcc34dfe16f1721ee73fe4a1ce7f99f8908bd461f5960cc48b8cb2ecab7f9e614e5723e29de6731e68baaeb216655c3c5799659956e73fc14e73166abacbce4a39c81bcc32cce6b9e6ff474798f355d04799033991f55d658321))
(br 172
(k 7 12 0x91a1a3061e2ece13bd033062f310cf60c748d8f381875d4479a9c91ac479a2ebb87c944999e2549f24e36868bb246b155c849e93a5d9ee29c8f35ceb5893d275c21134f956bb3dc999ee9d698aec3d1b3dddf110a8aecb187a06544a8ac63a8690f0d387b9c5887fa8c5e6225c7b99f0d1765885d96665c3c79bed9e7321e7997658aae4269)
(k 7 11 0x3fc245ff211238688ab4e0e79835c8c8a8bb86d1c2ecf7868f792a345d9662ecf349847966ab2ee8e7f0ab8abbe2f410839fe719088d977170ba4993746cdf3b0bbb0a9b2323627cd755976ff8ab841a70799ab635e6e959531634752e6213a19e3ccbf2758d1c1ecb127e6e9dc56ab11)))))))
(br 132
(br 115
(br 70
(k 7 11 0x771ad6667a4429e7af30eb67848acc2cdeed317e53966eba391346d2326aeb878eb0b3a3ac44594629dd6cf79c943ee8e4953d87ba444d9e0f7399b47489d3cc3c915990f3dda60f38da9c69c7d5644c919ef43113679f54608351b3c3c8368c24b51a9dd739)
(br 105
(k 5 5 0xd6b316694aac13f133fc549c835a852244d3ef7)
(br 91
(k 4 6 0xf71f72922a7b94444d66558f77d9e6a1)
(k 7 10 0x6521e2cceba3ac432e3691a2679a9c65966f714b79848c4d967d8b3c4d3775b3c48879b3d46106ab11630506b3272879e6a3508cf11f3dd6667a444d5667c99ea325233e6a2ccfba3da4c7270735389f19f0f89887a277d1393cd644b8f76090f1464fc4d9e44e0f3565865d4c47e1ea3273132268316294d0c5f8a74e6be4a60e44d4341cd5d6183350bfa3ac41433589b3de67f))))
(br 121
(br 98
(k 6 7 0x989744f64e91d842364628451a3479878a369ce42766a23446ac68a2748d8d79ba84398da4ea367b11)
(br 103
(k 6 9 0x10675cac75c4c9ec9c9396e26e3ae274d15b89ce45894675c951b231464f93b3ad5b539275993b1d72f25e3d9674dd3e46cd6270f1374fa5e09789d351a44d6efb)
(k 7 11 0x49c8d1ae79111908fe519d6a12361dc734366ebf13a5592e5f89793e7f2dd4251d351df113c911222eb46c3c928a12fcab2e893bec1fe9b3749855c852b13a43cf2ef888a72ac51459c961e4ad4d75a345f956ef0b329cef878bf096399d6ab9b9fe8eb114e1477ca5492acc3bc4c509273c8eb46a9c3e51a3e4f2a3bbe1e49da623691a551349df6bb)))
(br 124
(br 105
(k 6 9 0x2344de721b42fcae91a392f6ba8440c2fc8f9bc6ca3bed2625617ea135e6f0326e5fc6cff150ab24e87cf4f2156912350e49d0f48ca3c6d2abb)
(br 125
(k 5 8 0x419674748c51c49d353d4a6d26327a244a3a68bb88a348f848d1cd74990d4dcb9678a325576b7)
(k 7 12 0x65a4d471d6d717e1fe8649a3e2fc9ca5641aac558d720d268d22a5f94e6bade06206ab22a58bbd962fca6a7292a3423f3923ed7558a135d26ef75cdc519295594b5d8b6ce417eeb4e9465dc951a15651a9c4a946bb5bc8c759962857647e2226295aec95b3e8a2cca3246ab14221ca34694748cf2bb1d6cf9c8a72e4831de20cef37a225baec77b2ca185593a79779471df1146bae7b0f)))
(br 139
(k 7 14 0x8dca54735c6b94628dd6658831ccb72749328e29a5d3a4eb41a564f9fc449d68d0e69593e3adaeb155cdc28cbb176ab27d6e28cbb2a64fa0d8a26ae926e2cc9d28cadaee8b11122759565191320d774d46c8c598a3196b39e8adacd8a20c95acccb678c119e20d833506ba57539ec45770f)
(br 136
(br 105
(k 7 11 0x5dcec3c87b98b373bd43471ae5295e4dd6e5153791ddc4497621d4a518892aca32952635c6ba4c779aeab2dc8390677a1d435306ba56af4b90f5194a44c3152ed7106b71ae93226419de8750cbc2fc871eeb724c2aaed42518d707944c7cbb55a343ecefa39474f4556281e6367f28e2a1423eccb3723dee9f)
(br 125
(k 7 11 0x2749513a510f74e9949b8eba399e7b9e45192948d2b5d88794635dd6b11ae9314775a0ebb24251bde6a8d1124a49519f37b484a906bb28d4224c5cbdcbb46adc234a19b86d28e52146418e6a10da8d9e93754e6a2bc9f0734f87351a3439a868a14620e1f3d4d45d88728d3e21f2f41d153ac5)
(k 7 11 0x4f8d73bc9355877aad97370c1a98b927b535983be767933d9613d54d567316e27d8ab38d86bcf4598599e44ea367b350792aea6a3a3eef75c3c589d63dd4620e53aac9d23c75b5d76534509624555b3dd134fd748d938972fcab1461cd76a11ee5da356e234af13e9713e46a742b74546942a309d46aed8b23)))
(k 7 10 0x3ac32891628911225da856e2ec44d234d46bec7d92e274f23ec971e53e1e5621654a56620d76a1938fb25c1ad465da856e1429120c9f1463ad2e4eba53962841bec2e54e4888b4eacc4f86b3ea8c20d13a688344e722764abb14624a9ba2ca353bad1b23))))))
(br 102
(br 121
(k 7 12 0x3bb4cef98c3c1567f3be6317055a567f34e82246d37cc344dcfb5592b0b94bbeda61d68d5fc445b88997297599111a6bf21eb30fb599d62fc6f235f2a31a6739112ce721fc8d7caad3a132bf26e27286a0679a0aac5061a2b74188b4cfb038d0488cdd567dbe5271f2062ce1e40c59a4f0f3be6222446ae4999085caac5cacc47d46598f90f2b955c9e22b1)
(br 115
(br 105
(k 6 9 0x2dc558a9c3d4620d3e4e483d1cff508a123695abc7f9964dccb47a7d131515992883aae3e43c32c8328ce495be62a41d1312b83d66529d13e27e2a2569727e1af7)
(br 101
(k 6 9 0x1c479538eb41d627bcd41d7294e90f2ac9f28d622c5ef2724e7b9338393d26b33879411d29ccd529899414a4ff1ff518a9fc48ca73dce992a4244c8d8a79cc1e528d)
(k 7 10 0x43c539154ece45f9071f28f5886d1e41e66b331319a9cd4eab0ab28d627b8ab28c44ade2afb0b17d894a750654487841be62a22683a0e529d2c54622a7c886d544583fc35074794a757e1f244e5291a3498a3e4e62647e1e86cd54eeb)))
(br 127
(br 105
(k 7 12 0x4d441e724fc444de22f9055b5d272925222ccb3ec97d550628432eab2f16665d4e722ccab87850cbdae28eaa9d4659f68313a55c3c55b5df224a41acd132424e4f999b5c28f0f1fcf2cb4fc548988b59929445ae2cd96f7)
(k 7 10 0x7b98c7badc29e527ba356629c53ca597232568d8b31f293a7cb10670c74746a9d970f28643cf9819262528d2469ba6620e52f94e92924e48e6a9f24ef9074c8529919113e491cd61e8d5388d17311123959af290e293a524f622f958aac88911485624842acb3938935bbe62afb))
(br 124
(br 138
(k 7 11 0xa775996ef0b7598275072713eef7586f246ef65c3c81a363bd9624e7794f2375afc8fa561fc8d8d78ba4d23a190f504588d73594f2393895236915baac4392624d562c323246ab28e93938244de4ba256efb0ef51e1e2660613991abc7d9ae87adc8da7d1213f4728ed71f62adae5110ebf4e90346ca3bed26d3)
(k 7 10 0xfb093c8d06ab06bc8e1a15707126fb88b4c8d8ef21b3d91849cef91cf54787a9c047b2d32798787dccd451f675a1f3d07955c9e22b105bc3d6614659c3cbf758b77d94116f3124f1116e91ce5571f1174996e1265bc0c48c6d7e272ab3bcb71034c9d229e728d91891c1c49c6da729))
(br 139
(k 7 10 0xa309727d962dc5b9114fa356651c8c1294ea8c2353acb252b3489aebf09d5187f24a4fac566274b165c3c8892b9487920695d457211b94a44d749835e82710b388a343f91ae91413f8eb41cb348ccb46ca53a495310b332e2a32d3799c4449499c44f359083a468f38963544fe0b387c451ab90fe46a566bca562ab)
(br 105
(k 6 9 0xab5093e56d2b32d330f19632e724f8d77da4c659723ed0644d079c8acaae5628cb321c43aae1e26e659670f44d3e9d1662ccb79c83d926a16b93744d3ef7)
(br 91
(k 5 8 0xa0a5d0246c2e49f91bdd1ab308d8daac8a9eefb)
(k 7 11 0x11b13d87a264a5d68da9c48c4bcce1e21e95cf5d69d1d62cc8daaceb959ae4ad331672516675cf61eb119648d66f721e7d8b95890f999ee3ac35d627bbed0e2fc6bbed260cb3ae8e0f2cb99c3d3e2364e53b330fb3ae824e51b1f11b46ca428e6bccdf68d875ae61eb155cd4041a753eeb266cb878935f84ea2a7b9629f91875a7475ac475c543c93a5063f3922a48ceb58ae45892346ca55727))))))))
(br 96
(br 105
(br 124
(k 6 8 0x6b25486a1c8787dccd2626697c3c77cac77c6cff1510d3fd42559331df1524f0d43e7a41d0e0939ec552abb)
(br 136
(k 7 11 0xa51265d85b1fdeea111e418ee43887879133dc873fa7455823cea35e7abb0f64392635c7323d3ef71069b9df15509e4087478b78daec8fa4647bde7a242bb19677a3e7f1969bbde2a11e41944654ea64a08ca1fe975993a1e6571eeb71ae39aa697a4c95a1c3dcd75d8f75b9ed422a643c3cf307d9b96e439ed561de899333deb233a1d3e89)
(k 7 10 0xd66bc34868932546b5b9571f1de435f6bb2262ac55c3d138f8a9d0432d13a0a6410eab2761e27627398a848673157bb9c52d763dc27d76892664244c509533cc54a589990a26bb113359135d8b365bde72ff)))
(br 115
(k 7 14 0x75890b3d969f2bc4eaac2663ce4275a1e794e483a26e9539ee3ac9c9d2cb67cd47595e13a67a7d960f98aa7489996f75989d55c9c44d4e226273139aa9dd63fc899d29d1074cc74c4e6aa7658e90e9838f387a9c399e71f27b15559fc55a262ae3e0a791a26b33ee2a3fdeeb7)
(br 125
(k 7 11 0x33e3ae919e4e8bb8e8a0a562af9047527218a88eba5764c521242bb798931239ea3abb12b157cc9c3dc4468a90b3c41aec41c553212b3121f1106547e222ec49d2dfe49ccf2831f79c85123fdd212abb33c4ac55f2b7)
(br 135
(br 93
(k 7 11 0x89add330d11d4d4f967a2e9d12321af326aff538ef2a31b113a1a4e9ac3444e6aff4f9e43cd4e4883cd12ef20c939de8f29cf21f283439d2ab0f33b8cf2ad0612b1744453a264abcc599e689bfcfe1af233cc799ff1321a835b883236f344ddea1)
(k 7 10 0xb32ac2267f5989f13eff658f9222446428955c5427c97659133a5663bc3fba5569d1664d5960f641bbdd63bcb716621d571f7c8ab7f83f9163da84275d68309397d12ab0f64d527558a8a6a7f3bcd22aceb2a9e5e6a71371ec49d4e8b79845844e1b3541a9dd607f4d4a5868e94ea7d96cf))
(br 85
(k 7 11 0x10d444778ef4488aa6681a262e4e55991a1c88853c351713777c467a43477977173fc5da66938bb77c4696790d224c83aec3fcf33fa9cf23cc889fc7f8f347e23272065d8f3538f34463eb744c848fa4e818b749e4620e939debb0fe48e4e77cf4f24ad1f24f3340d2343be481a0e2de3e2762e4cdfee9)
(k 6 10 0xcf2cc65bbc0d6cf798f759adc3e56e75822c7b3c91144e4e20d6ea724249d218883dc84eb89b3de611153bac53acc5387789906bb14e29dd6ef0f71fe338e6a75991335c39a9c835dade46a1))))))
(br 138
(br 60
(br 124
(br 105
(k 6 10 0x1bc933fc2acff998b33bccb9190f157331fe559fcfa1966bbfd030d799bed273d15e43d3e1fe9f12eb33f8cb35d262ccd74ecbc1f6874e926bf1f62761ea3)
(br 119
(k 5 8 0x75afc275d70f0b0a75d665c8c57e8621ea65191b499274ad1b889435053912e585ae53cf646ab)
(br 112
(k 6 9 0x23e9ba367faac8dafc8d8ff65b9c5187155976658bb51cff9cc3c2ae82929699c865956b12749eaec5da8ec323)
(k 7 11 0x32cbb11e43a8c254d74f88735d6251bec49afc28cb4a462e24cff438fb6baac51851cdd5640c55bac246d31b5f85d997473fe1e1966bcdc55cac759967397f47236931ce9bbfea27f10f5d89bd045dd86461ce91d84ab14748e7b0d24649cddd639c55926bf8d851d844a98c91a8e47547b08bb2bc51dd69f2ac75a4c49a8ea2a09c5f727))))
(br 136
(br 105
(k 7 11 0x9717e5991ef735c2f95e6bcbc286a65c93a870b39789d286a6ff1473fd53ad8871f4fe20c872be5e4bcff2bdae9327a0af1fa0a3a3daac3f8398fab335c46c9dbfcfacb0fe51a1eef2190f1de7f1fe4ecbca33dcb29f)
(k 7 10 0x1962ccd775a6e137b4ac646ab28e6b8ab8eafca3953ae9534deaa2a6eb32e830f19646d7e13ecb878872ac32cab288b332cab3397e7b91b84658b1558ab8d92747cbf1565053909d2c8fb3da9c3dd621e5f962ab0b155a8cafaa6a3bae46ef))
(br 112
(br 156
(k 7 10 0x12703a0aac978a3b2d3e4ed4755c3c43e5e3ded620687aac9fa3926d325ea991b13b13b585091e59b4ccba3b9c4852f19659d4cb4a6e9f6992f27c69977538784eb4ccb73bfc5590e1bc879789d1724e9bcaba0a3a44c6b92e539447b99cf607ba2753b0acc4ea8dcf23)
(k 7 15 0x1fed32ace71961766b9ce5d0d758a4c12ecb35d0341d5641c23d57039ba366f9d85d17627ca3659bc938b85d8b165c3c13e48ced96e72629ba6632cd79db4dfe5047bd842ecab6bd364769156276cb8793b6990232ca0a1eab34e8e43dfe14e55a9a92d04ad99655d8646b9))
(br 127
(k 6 8 0x9913781a2648ccb0998ebee4e6287d24c9969c84559ce40d13878ab15665c3d23476862e4599975311b3fa674d13d6ba6e89c75a739)
(k 7 13 0x274b93ec5c88eb167323137908a3276b3246bb17293859a658a2e5deeb21e246b977b2c2245d494b93f86b9ac4cd2332e8693d1ca3ae4e22a6b1bad2377aae8317041d1d9628dd6898ab4c51d1f62fcb37592304bb0d1d963ed574193857d044e55e20d4eeb1324e447d2220dd699a0acd8a4c4a3865d4e47394748e93328e7254e1e4cc5999723b7d05a6e7)))))
(br 80
(br 124
(k 7 13 0x4ac3c8dcdc275d68d8bf0735fbacab106b312abb21e5da8cab270bb9192b2ae06176557d8bf8dadc48d66819768d891aecbf176a3369610b8ad3239e92351ce53ae111b55976146ab24aa2a75d6ef25e518935f88d8bf2c9fca33092f2548728c43afd3ad3)
(br 148
(br 88
(k 4 7 0x3ae6e739fcef0d71ae95964fe709de9d)
(br 55
(k 6 7 0xbf4dc7bc8c2ee46315f6ff2269b85daddf6cf2265f91320cbb51b842fdd6385663ed1312775a0d46e7)
(k 7 12 0xcf390d39093951a26832467d9373ecae2fe5e2adce1ac44d267d248f734a44919f6699ee5f8eb97b5c3a8931a69936aec3868241d2b3bc41a4a89b85a62fc95bdd139192b3ac5ba571322695b4dce431565d887518bf156e73f8bb2fc4ea8d8a0bf39d22b32ac89aec5da8dc228cbb2adde2fcf71ec77a572f3842ce5eff22651b9da659)))
(k 7 12 0x3bea7412834d0c24ec447796e7f8ab2367badcc534dce534f72c5c22829bbdcb188da4698a322c3fcfed387917226ff5da64236b71d691bbc2ac41cf72fa4c874eb4e222270f0ab2ee46b709bc44b2d37f8a9cf45043e9ee46f710f7fa4713166699472f0f75d8ab1ef23519371772348965c244c4895651adcc51135991351b8443c7f21ca34eb4dcf39)))
(br 160
(br 78
(br 105
(k 6 9 0x39c47d0f73cf48f89f659af2f0892653973c4c7b8b97083fa1ed77c9131ef6922739739443de723dd3228efb7ca4c43df2bf)
(k 7 11 0x1f28fa2eeb0bf2ae2f031d71317e2ae061c61e35df6146448d77caac559fe2f431175d8f945dd66584a9466f7d865c5c759f6f95f9290bf17ed7388aa35be55617e59bac2cdd6ba891b0bec9487f4cb2dcf271f62eceb8b95b44c5997efb11244ca7106bf4cbadcec51135d9960deb332d2e226b3112cb7393908fc0d2338be49ea2556e1))
(k 7 11 0x4b95673ce4384c52c8d31a45994869964499a6717c82068b5593b2ada67f5ca9431435b4cb70fb69a4d5e39d4e2bc49b4c2dd5e69c8556890fb39cbf126d38e85199623da67f29e1e34d769917e558ab8b9ce0c53de46970fb3dd26bf0fe7bb9c5faacb22ccfb1665cbac599267c972bf15eab8f90f196bf24615e8981aac7599628cbf16e892e5571721e558b7127277d97ef905fb15f6315d665b9cde91))
(br 170
(br 95
(k 6 10 0x29420cc2811062ac38b2e2e1fceb73a7424ce2124de236659571739cb29122299156659c288ae44b8fa5289936859c6c3bcb78da4d22f9)
(br 105
(k 6 11 0x9d1326706d7ca4c4b93e8787799659a642644cae4d6970cb7ca4cda444e724d3b2f049ca44b9264fc45123fcb94cc8439d3b3f8fa27d2624c94b9d3aa3)
(br 115
(k 6 8 0x1625584cc8506fb18a2ad06132c553bac588959d72f418eb53acc1564eca64e2949724494a729d70b2c709967d894c9dd6a3)
(k 7 12 0x13910ef90eb888b332ceb1d6879ccbc445124cc8475a7ea30e1599d6b109f2e4999087c9724ca2c599d665a765e25f511115c9f28b27288a75460f92e4992aa8d2f0f1fe88911448915c86b245f2222890818ba919be52247294e5c2919088b24cbb24494a75461fcb358aac5c8992c65213394933211213898ab17f8909468313790946b7888872c4a31123092247d3751addf2fb))))
(br 180
(br 40
(k 7 11 0x1f2fb0e770a2c39d1232dee5f87cae52a58a5c1aee11966bbfce75287ba24954fb4c3dce72e54a3eccb21ed31a6bb4c9b43fc34def239c827da6f72fe2215675c8cfb34c7d9476986bbacd33ec57c8e7a951567dac4127277d9237592369afdf29d)
(k 7 11 0x3e44ea8d212c42cdee2756255c8c44512156e1444f94a8889f28b1f29d5189d58c3c0e2f72c6520e2b17f844ade2235c4e92a58c9cb77cbec9c865a25c208f4eac4a3948659f69ba8c3fac5f2e714a4e855997170aba3b9d22385721ae951b48d8713be469d12650d3726f4737a45f2bf))
(k 5 8 0x3ec4fb4cc311484991a6b90eb9197e7da1e35da643cfb13abf13a4ab4cc2f9))))))
(br 78
(br 156
(br 135
(br 60
(k 7 12 0x13eb3107518e7314cf5992c44c8697c73538419c30344c99a3eef5188d4d56647c9f2cda67b09f39e663fd1107386cd59ecb2a68186bbbd27919e621c6997c83a0c798e643a9c88b2c919fed79988717c4b90eef35c79a46a70fe6991ab38faac708ab33c21e568dd644a9a68dd1df20f956ce6a7236777989f3e43b94e899af530e66bc6e461dea997c519cc1c269d6ede87888d338439945febb)
(k 7 14 0x32cbb2ac6bb4ca10b3739ff131fe39cff18b2339ba4888559ce46a30aca34ef40d56315762eda61de69aac6b906508f33fda6bb4a845a9cd332c1a662d6dce67acc799febb898f917727315d2222ab1de3bdf32303b3b94ef307b5091acf5197c3d8f3459a64dd135188d076c51ce5087b46b3d660a346b3d972f15b518d314e83883284f6a31d2cb0a7509ae74aae6634c74aae3e3e576e1))
(br 115
(k 7 11 0xcb15648d971b1221ef2b6591f1ef2b698cb34e3646c3fc7c2fcbca379c346589159892ccc259fc91698cb0cb49666d3438b3748d3116929f228b599ac8d470723e6299e0d63b924af27da60f645d141ac7b22e5e49cc5a29b4a1a4566099cd4eaa719e99a7c36922b3658795bc6592335d0c8fab64a60e67941234a191d145999e91bdd4713)
(br 105
(br 81
(k 5 7 0xf32467b83bc7de711141528f63de7613e7721cf791c4c3e64707)
(br 63
(k 6 9 0x47d1d2528ec1d1314783be45990e3bd07559373bd133dd3e41c65bdd271107725cd78691f88bccb48ab3dca232d26ff)
(k 7 12 0x2044b9d47fa0e89a0c508f948cca8710d41d13a08bb509dc4f89f2187f97c875d90d44c8da26ff0be5c9134accb43c452e7925e8993d44c79c7c7fbdc18c7b246889fe6b4b8f33fd1f332881ad2e5a516ff07923e6b4bbcc4448ec1e964467aab0a5ccd2383a2687b78f92967bc1c7794a3bcd77c8f93fe0f33499243e60e97a263cc8d942ff23a10ef93de467fc1d13b78d740c52bfc6bbe47bc1d2691)))
(br 145
(k 7 13 0x1edde4cdc2f3141474f97098ab311321dc2cb0314f6a7799130de4450744cf6e15987b5da841039e8f289a9de623e7b99e51227435993333d961e47fbdc83a1d135d8cb27a7b8459de26b306b89aed228d0ef36870c7cff1df1107cb863e1f2e199c1e9614e43bbcff1de26ef970c0e7a2064ce0ee174aac3be3e32d3747cef888cf29c77a1c21d1a3da862610ef906f21df2a110ea1a360ea3)
(k 6 10 0x116444f64451367bcc33e26445e6a30f98fa1a3e60647d27267113860e15f81be48dc44ff2224351d444f99e877c452a51bce6eab)))))
(br 168
(br 135
(k 7 12 0x117a08e10be1edc20be7f8bd66625d10da39c44acf345e823fd174be628ea24256e73cd17a08cf8eae493a5628e6645e6225e51cf2469c63af90fe4693e3fda60ac97ed3799ff3123ab303fd65e673bacf22cd475cc9428f331672b0971b7c9fe8b832d9f170cf65976b8bfe4a4bcf91667599655c5c589f23ecb32acbb3285db84f93cbfe62e9)
(br 129
(k 7 11 0x504ff0f38fa368b91b45df225f1f45dd3311136986ba4df62451b47d5628e53c6df234dfe44d9e0555d2839baac32eaa6bafe2f290d78b9fe1d65cd05e669c9429dd64a4b906b9c51af95f8d719e559221567175d1df625c3fb5da71d)
(br 137
(k 5 8 0x23a92d641d6e71d65fbce4a8eae49999e759760af0d6a72cdceeb95ca47d9cee9)
(k 7 13 0xf97dccc32cd7699292628ebe44ce52e97dc6c4dc3cd1d8dafc15651a363ae77cc5c8b9fe5c838a35f23ec798fb7fa2f3322e73c6c7cbac7c87cc6cfe3fd173e6663e4e775d2cf212747d2b75b9cd31473ae563ae4efb4381ce9bbe5e71f03ee52eb73c9c5589ba3eeb73c5d4646c1731f2532775a36e745c8dbcd7e4cc4de2eeb1ce8bc6dd30d))))
(br 136
(br 135
(k 7 11 0x1173ac62d6c2ad7e32e2f330d33d9f6559d71f0972fcd35c941749f2490bb439d249cef7c98417e74962730f393a465f246699f687a38699f29a95b3eea6b3a2e5f1565d97e45d967d9cc5d9a67da1e6769)
(k 7 12 0x14e25d9659c8c41d236592375afc48cb3249d2ab1d25c8492e66a70bec7cb4c9499e919f61df2933dd62ac99b2c99b4c4a90e74bec2ad7e32cef919f6eba3a0c998a31deeb9196928c9abadf64ccf769a7c8f83da844394675a36463e4ab284949f28d7d87b90e6d2267b90e4969aec358fb4a8fb34cbf4c93d4ccef34c99c9df2234fb146d308d75afd72f3))
(br 148
(k 7 12 0x3ec7dcac3a5f653aec7ba442acff958fb2fc59bdd221249133e3f0309597641ba5f63e4ff6992528cb12fc4ca4af712b1468370ba64624659afce91d68324432cb3588b374cadcf0724e28cab0cb2cc7caeca346a64468ab77c96461671b0f938892ab08783b2d7e554559672b73c5c759ce69848a34fb34d7713)
(k 7 12 0x22e44de64ccf75c865afd0f22611b235191f3eceb5fbcc9590f91b9d3217e699ce34e3ea3ae64b410c50ff93bec28283488c5b4c3c6590f17de6bf21e7fb4d333121a24693c35ce18b0f7f883a07232470f1ce506470d70ba48b947879d251c3be7a2fe8f17091b4e66a3c1e4a48ceb3cc3a65651e4e0e24ccf483ba646bb053bae4ecf097a9e463ed2334d0e20e9bc8d4648cab74cce1af9)))))
(br 72
(br 144
(br 148
(br 80
(k 6 11 0x40d171fe69d6c69903116498936994655c1ec21a655c1d039ccdc2dcd32ea0c3fccf5d85999e75b9e7313)
(k 7 13 0x937fbec3ad5e256919fe6b59946e70ff57926d30ea2a87f8fb5b9a6bb0e25b9a69336aac558698497da06af28cab15e51b9c759965d95717378bf126d320eab1571716651956e78fd0420d6e4b9a65f8bf39cd30933b906972468b99e739ad460d741da69323669906bb558f46299e5d8b918a5d91767a65661c47399e6b1ee73519172ed568d))
(k 7 11 0x2cdfebb33c8b9e7411667b87f9467162b841bdfe174799ce8bc7d56312ff2aca0855aecf7709bc505f667bced28905d99f0f7991b2adce19f0f39c599eed37f869aac699d6c521af7069a255643576f3a0841d26d31ee972ac8d8b37f8bb559e5c3391e62cae71a6ff7b859bcc879f669bfd76234879f62cd1aff6786988fc3566e71a6598adace6aff62a642acd3a0889a2f417b83ec6b2dcb346a659eb9))
(br 156
(br 123
(k 6 9 0xa31025c8997facd1a0d6e141d13176ff50c8c89923839137fb4c48d4114559ca53589889acc3eb4c94b2e1ae7)
(k 7 11 0x83a36ab0d732dfe83b4c2dce7598898d6e76994114a3be465bbe43c9a6e755840e82ab1e6d349c7c1472381a26878879e51326e87a261d70f34e1aa3799071a675c34759a60d70d59c4dcec51e6838d741d1391891c1c46d6683bfc7fc4da6156a391b918d346d6ef9146434f243626f319648c91be5ae59a26ff87aec16f0341c3cc4e46196a315e3cc4dce2e4670a34191a50a2c5c8b37f9e61ecf))
(k 7 10 0x69a263e1ceb97b8bb314f786d0469a4a08b9e7412a89ac54ccc421ca38692334e4a67be47b9472dcbf3dc67c7e0633ce748c7388db8526bf1a67d8af2cca39199ef7838468bb439467bc8ce70aaa4e3632deebf8b859b9cd307bb3df669aee2729)))
(br 54
(br 105
(k 7 11 0x559113fd427911111b888fb41dfe93578f316e4dcd749c4424e22ff508739e635d412350788c7d568911b4dde635dee44479c6c8ebfd769912e559eeb9099aa8bb20d1a508445129718aa50d71ad6e225665da64739fea13397e3ec4bdf6d740c475f6264a16bbfc234a17fc1d2729)
(br 93
(k 6 8 0xe6a329c265fe266370f1fe519272347fadd32fb1ee8ba521135bc463612641adc94b148d7fa84539295091722c7dabc839ae53c6d12ab)
(br 87
(k 6 11 0x1ce5581ae935f9564b926523ec9374a94889c25b8ff384b72227f8cf384b78e9ae937d8c52dca7738fb35d1f55a249386bbed6e99)
(k 7 12 0x8d0fb7b8b30f335bed9eb706bbdccf7d9cea51ee6798aa111b839f66baac43d6639cbf898cf8190f1267595711246ff9391139d8a4dc4690f93cf5e6a719e8d9ee1eeb3226889fe878b379a9d1a3ed1327e8dc7c1068b7db3c7d92b59bdd6e156931666bbddc24a435d42fb0e9528e753bac3c912b362a5c45d8a67873a9c73b3e3a3143cb3e1e33de6a3))))
(br 127
(k 7 13 0x739e6891134adceb31c32324c155663a93e32cb3a3ac491bdc878937db3c55849a7cc533df6af0ab46845a9c91acc19d4eab3ee6a3ec7bba4539624970841bec1d4924cacd8a97272749321e8d7ae8a727d312372333c35d324face1e0ab2f9672726b0735df6bb13235c5f13e89050cd6662be8f070d74cacd7613b6ba7c35d324facdeed3)
(br 85
(k 7 12 0x4451735c75bcc73a2e798e11ae83b4e22891277990f41d037089a9c29788a9c474599233987175bce060799c2a745975251c61e45c91a2f3326a4957570d1e0e2cc75cd48f8eba3c9e22b1079a9cd7878d30b16bc8ceb888d77d869d1c91c5e0ebb)
(br 92
(k 6 8 0xb34fbdc888e1919ce1d68d79a9c75966798fb4f88890f0f518759663ee6b114bac42354e43c91a6afb1f7114f92ecf)
(br 134
(k 7 10 0x4bc8f9ee2fcfb34d260d77bb4d3f111c2628d75dc8c3ae8e499f6888b2c9c56532c523646cf10f629ee8f90f978cf8e8a733e464ac2ccaf6299e48d4eeb13e53b2e8ee71665185993f432359e1134f9dd7611b5107344b854ef3)
(br 141
(k 6 9 0x2cc5fa4c87aec629ee2bc39a9dd627d9669b9c12f59a88bb0e6758eb89a9e6a69bcc4b9661a69524d5e1c4f71f6bb4fb8439865a5c53bac4f8e657ace6a27dc21aebb24da711)
(k 7 10 0x6291158a5c3dabc7387b22de6a71ce79a8c28d6234dee9f12e3ed5e474f326b0f2ab1151b3c3cc9f3e9ae3ed5e1a6819f675b5c7a3ceba93056d4ef31967d8a327de6cf87889163231f6385e63dda6971967db3e2245c53bce0673)))))))))))))))
(br 134
(br 117
(br 98
(br 95
(k 6 10 0xf6468a329e3b090d790a5a78c2c4690a529424c91d20d3a28ea0c5452932a3c84acbc522e713a07fa391f3b9ce9d598528e69d539592468fa62995149bcb496a3ef114e9b923a3c2546f3)
(br 81
(k 7 10 0x7194a3afb0a784843d1df72310987846a9cad20e4643c9bc263acf04b9e48d96877474359068d8482c8f3590f284a34ac9a4349393cd05e31724678c2c8494e0ff1329c9ca13375084292331141969e448ce44766e1bd664dcee2148d53c261e29c9c94f1311748cf234cdc9cc7de2f3)
(br 83
(k 7 11 0xff1093cbcc899323ccf2a2a2a20679908791eca115a3c8ff428b0a4a874ea3613231290d28ea470967820d3a87070a76a25951d908a1a1e12797f88b0e69c8459a6127979c3c10f4cc850a0ea2648541c8420cad989c3153c81065da8b84994a53ae72b2297398592b15a790923cce5ce0699babe8b0d26b21222caa2b285349e5e6f1)
(br 87
(k 6 10 0x45c41a272311d6792111d84848b8642797fbec22489a144850a569079c9e52e2cc948f2834e889a434124240e727948b9c24cb30f234a0d138b848ce61644c48acc9ca0dcef1)
(k 7 11 0x3ec2b49b884ab2ad2a9e439e5687418fb27256c2626971e2425061e50e05f3ca1c834c9260933b9e48ba1649c4c3fe1e7d9e2874e841c5c1e62e7f1e6486167750aec7d90f09ca4c9789bc62e10f15b37849e44b89787c85fe04ed2cee7907f45e263cbc5e60f2990994a6263ca74485224f53a7704ca0e5656cf21ad1f89a5dceb3)))))
(br 133
(br 95
(k 7 10 0x284a52bc3c63a79a9c6b9222bc51d7244a44f63ccfeab13a78841d7335489ae0ab5c94e8e8b19a5a9e2204794e86b1dd224fd4779a8ca194b9384cc74f324e40cd7559f9512bc4c9e439ea229cf296d9c83cfc55a2e8e83)
(br 115
(k 7 11 0xb93f8949729d3ba8c334af4194b2429ca5343242968969662b470b9a0a529d51c1c5794355c91a6a6b1294e9dd47130f320d72263695a9414c59a2820f36998d1e2a26299246988a39aae5e22644cc74f3041b3512455253c9325950b4790852dff1d948793c43c94b47d0e89946b508b1e506518830e7437fb3672a7)
(br 120
(br 83
(k 6 11 0x9091341e6607574c7442c867e47521a394728f871c75593a0c4d4f2296421679a94b1d47dd2ab0a5909433a63a20ca307960a4e4e28c938fd2c3a6aea38ab8b52168ee9718a0d5e265463f23)
(k 7 10 0x28c49abc5d9467717617cb95185c9d25f558939e4a30794994a2e4eb2107590a4ee941c1c51d213a55e5184895a5f1f2749c5560a3adc9c2164223a91a7dd33f13a295464b53d3a5214f92157d1d06e30ee41a464e49194a7727317578749dd7713))
(br 90
(k 7 11 0x2bd130d7071234fb8c4fb5c4f95e5d923519dc28e9f1ddc62623cda4444f33914b9ca52a313ecd282e9838ab22674abc9c9d29f6ba0c1022045599d5c428b688cfc9e99a74d1d061e48fba4cd55898da513106cd14741ba6464c488a6369092a2283a38d6e91ff290b628d5e20c51a048d2a8a1c751f3cce696a7)
(k 7 12 0xd710ea31ae9f13d44ce93aa42a714641d135d828d0e28e0f152950627c4c89d304cd28f1541a9e46a10e91d3390f22ac8490c5414ac12749a9471562279335072d8394714b1711f90c1c4552143c8c28c9a9e4f95693f14a9ad1d072d71896a2a79242911f2448f274a74489263a53acd6b91526a528aac10a574a748fb34b2a2a4d4a5155821e54b2a2e94e88366c8d4eab)))))
(br 112
(br 138
(k 7 11 0x2269f14f230cb20e2e9b8a32ec13a83438f6a791a8420d3e12365be54627c3c87966bfd4f0f0af90884d1c7f51925669211f2cd59947335411124ec3e0e246794843cb354eab21e1fd223e646bf0bf5093e26e8355865c3c43d0740e8e83518a117eab12e51d22b327a9b8bfa3abd1212b9e946830799eacc94a12cb44d3a48c518b3a8c9ba0ec643ea68188391d1c28f233c8892149d286527ccad4ee7)
(br 93
(k 6 9 0x1d3550653ccd421ca37c92374d1457853c3c53aac42becf32124e22279a38899e5e649448dd29d19645d0651df6857ccb414741a1c7727e8fa8ea7918832867728a9aa9d478787fa1c41d1df709)
(br 78
(k 7 12 0x93aac5454595b9c3a8753cea20aa831d4f3a2c8c9684b90ecb918b9106af7d88914ef910741ba557331f65399651a26294509d46594f0f74853c3ca109ac3c831d54ee714e19506ab66850d37819f7471f6559970f9685399641a1c41942a344e132922e1ec8ea9caf918a7798358e679a9c84a8ab3738b321e79a9d571f)
(k 7 11 0x295ce4baccaf0f248aac7989150866acd56284a3bec66922ab94a4c9291f3a9e61cf1f2464ad4773a1f294287512ea52344f4ea7905091b3723ee79e88d9495439ca588da3c3e5285849471fc8b25c51dd239df243ce794a14215ce103a3a7ee745a247491220d0f94a84494919d512429e59aa7))))
(br 70
(br 90
(k 7 13 0x27af1146e31235393e51b3c2eca779a22791132fde64cd1f14553d7e2289053cf4d633d1f1e75114f3d5187faec51b3c1e67f97e3aa73c847d0eab10e3ca9d13390cb4b94e07fa22bb41aaca74389d8997e154a8c74719f4679a5472913a0eebb20ccb246a743951111165069d0d3295188fa7479a9d7ef90930aa9d1565453ee38b88fa4c9d0d2a714e4fb8df2274e31512aa9dfee9)
(br 66
(br 78
(k 7 12 0x12d3c5322232d7485197ea39764dc7497f4787cb6536d22e738cf819f229c8339c9ac5cf978d642fe2221c9b87194e7dd1e4e29e46a37cd1473a5a788acbc4f2444f33c6263cd7eb9129739e67f92d4a44194f45af88bcf421dfe73ca43b94e41b3e6b09)
(k 7 12 0x849f2bb12351d064f9233a50956b3c3e65a9aa8ae3145789251ff4519f3584a9c166539e4e912353ae64227c3483cc8d72a7788cf26aa7849d428af9425761963b9069f106a3678f13a4a2be5c65c8799feb9069739e67c8e73cc39ccf35c8d72f10e79a92b7fc254f3d1ce498cf39c103308d291b3d065b5772d0cf41c25461a47fae4679fe26b0f73c254f29))
(br 154
(k 7 11 0xe3226bb02ac3d76911461fe739554e22e83a8c89ab4a75d8ad08389a8c28caaa767c245d8ab29d0e1567a13ecf7486794f093a546f117659884c4c42626cf4f871ba556c1145474789553221e2acb5591fe3fea291948f11e47dc4c79afd7221ca3247132fc5c94e898d444d9f250d689b06129d)
(br 146
(k 6 9 0x91aeca2a8c2e5e62edfe1fe91aee12156bb969e4559095d9c691142544cf4f859c7cbb38d56c10b99685fae451d465fbe68a39cf33fea214e6bc8ce71d25f94737246799ce7fd0e129d)
(br 162
(k 7 12 0x29cbb0aaa30cf41a26538a3b9d233fcbb146cf2aab423e8ba46a317713849f215b0925c7199e8b3a8e333c67a5c56932bb2abc47199e1fe7ca1d135d843a26bb2ab0429c5cc4c4cafde617e2aa64b98887d899718ab132bb4194e8724e9184464e91a0d372aa8cbf7c93710e89b06129d)
(k 6 8 0x154949292ac84e917e8888ea8c8eafe5274a742b4f22ece348853ba478a12ad2a871065955fee91d2f12463fd2374c253a75))))))
(br 147
(br 124
(br 42
(k 7 13 0x7f93e73acc7d89d73a8cab1ce1fc3ed465fd1d334e8919bc872ad7648ca316743aadc6830a12d443bec7f99e43a0d7610ee315a10ee335ce283558b53c4a126487bfc9f2ace759833d0627256b8d572d43cfb0ee41b9d475b1fe2fca34e99f370419cea327cbf4e99e2fde2b9)
(br 56
(k 6 9 0x2b51528a51e2afb19aab0a3a8d3a67b9c4f62a791764f8bb0cdada4d237d89d13ab3739572d14e3c90e27487961a3c5546f1)
(k 7 11 0x9338c21cf2bb12339cd627c8739cbfa3a744999f37041d1d3752d6a5f85f9474773c946784fa74cf968bf33de2b915a5f879878bf17e3ca8dce15a51c549bb054239cab4dcb294bac88728cbfa98e72fe8f25156b90d65692b50e8e83968a32fc4f50b59106932945994e5fd1de27f)))
(k 7 12 0x2ac2ac8ea8dc717034a1ea727e4609d51b2c4c93a5291649a9e3acf08328e914753a1325ca7426acb51b3de2e70a73a5163a53a2649d1325453ab31769f13e9aa3a5a6caa73c8bb0939099ab30bb90a7df612260c843493ecd09f419667189f539e5562cc9d738599e4cd059b061e691069f196e709f39e7254dd229ce79495542111b48e79c9e44994ecd176538a74fba56aff))
(br 63
(br 154
(k 7 12 0xcf22666bcc32c899468367850e12a59e471a52cd7f889b3d1f047cf6551a4f2a779c3c19b1f29de611d53d0c8ecddfe474a59d3413fc96c460eab0a779afca3a6e21c5993ee9176a5a8e2e2fd1f1473726e959598fa9de6f1109948831134fb2cbf23e9ba26a38a865a269f19689a8d9e272cd0f3150f39b91b4a6861e75f89c24a193d7991f51bc54ee7)
(br 161
(k 7 11 0x295e31d0a78788ac3d1f5583b9970f67be444e3e11d1a4a578c7d4e0a2c75671f33e6e23eb306990a9c29e56bfa3bcc4a51d74929252ab66829cf31d87bfc214ba13b1d5292146d2ba391d7f8519dc1cd4f2b8f8264556688584a9c2fca3a8a1296a765212981a8d9ee7)
(br 115
(k 6 9 0x32cbf44c7f8a1528ff13781a7489c2652a709d958839bb3c45e5629441bfe6e334a32fe8f150a7898ab7984e94b1d2b4514a54ebcd471f)
(k 7 11 0x13743d1d28e5f89bd4d47196cf87a3ef9226418839b91f14659c3c7491f59856cb5c6ab7c941474899474519e8f8a33a51320dc6a526f1578c5c43cf135c3c63aa0a5e3e35cbb12e55c7e2e132668a751c7c8fafe8e2fc1f29d518f159c7c496b21a54a40e8ea733e6ef31061e66950937174509c68712e4de8ee91f28e92b4deca8a947929e61eff))))
(br 154
(br 49
(k 7 12 0x1e49d99aac0bf4e99a9919a19a9d969e4b9a3bec9b90f3351d27d3a3ec7da1d075d85593ecd3a5c6ff12e12eb30aebf4e976f32128f8519095f8f45fa3eab94b9c20d1307941a1d3a4984759737518789f6872ae774f843d373bc4c15b37898f174a0c89ae52e22697084d7e269f10965a8dcecf)
(k 7 11 0x19ef313a1bd665194e1ff153053e791d294879276822762235ca77991d27dfeab13e38c94a8e2e0a74fa1ce97f8a327c3ca9de6b50838ee9f2ec3cb8c96ca62213a4fad59efb0a33a63a21c83a6e8f9c6a30ab28c9f7199ee98b81de3ea311f5184fae4f2a779bc4ac97228cab9489d335154e4439463cbc44e96b2953851bc59ee7))
(k 7 10 0x3c49f0bb7dca47d96a265e31d16a19ab58e92548d1d74a52ff13e1e2bb3b88522c5d16a6b1728e9e54ef30832b8bb33cee4388a90e79538a317648d46877d8f311f51b3c29e46877887191548d4e8fa1d56f90a32ac5788324547294e86b13a449cc870896693a5a878a43411e2a2be50b3d06b4e8a321d6b29538b50e69d16a4ea7c909e2af1f2214b594a8d9ee7))))))))
(br 121
(br 137
(br 98
(k 7 11 0x519ae850e7325c26ba8a112e135ea239c53b24d79ca7464a724e86951bc459a4629cf728c9d5283fa75af091ce87817cb34c9134114698b268a2cca30f61c5667913151b25e22246b97e7b1e2b3848a111252adc508d69f141789ceb315b4fd312f96635a8e7291)
(br 133
(k 6 11 0x9aa66a3410b59fa624c54af1296ab8b564cb4534c125aa5ab8428a3529dc5f885294b541ade7f2114a295920d6b735ca70cd244a55b89f6b94e835a851a95e22947b22c52a8dcf39)
(br 112
(k 5 8 0x484878539e642969923ed0f48e12bb0f624cb38d92d1130f325771f)
(br 91
(k 7 15 0x11f03a98d2e3fbdccf0fb679c68316a668bf1dd227da4c0497b99f454b83c4e723483a2a64739e2a71595964233d1fa2a5d0a25cf139cfe19a9338d6a6b19e7ba967da8c1e4f12a8e73c50a528c93c4e77ba2c3c98227d0a27d6a14f59d3fa08b58e97d22bb)
(br 70
(k 7 11 0x52cfb2825b1727ba2c5a8c148aec90a5a14e7b045c85ee9733d923c47b99f215c851b3e135f172969454b6222b6b32b6a3122bb1cecf122f79c8519826b922f709728cfacf84cd44e91d5a9233fd354c8b516a7d1ee5da46724951748c39dee5d99f358483d92345a9c4eb3d7351)
(k 7 13 0x4248dc7c2d54ee30bf2d4e759982f70b54f89f2e53a2e52e51b3c173412d4c9a2a5a1669121e992e6a20a741ad420d4f0f39e720ee7896af733c5c916a709f48aee86711454b53252c969cf5b9c84b4aef726ecf19ee78482cdef4b1ee8b122bba18498a53dafc8d866d049b92d4b97e5709f52bc5eeb31596b8b53c4bf52a9c27dee6694aa316a78aec46e6e73b3ea27f))))))
(br 107
(br 90
(k 7 9 0xab1669e89f2ccf25fa7420d4a0f290a255626697b04a54fc2c2747f598acc85562827946438907394fb8c3d92e1ed3e08d4ba255913e4bc6566f709ea426914b9cc744ed64d648c469a46094ba6a471d0b38c8895bd64f21acac9edeea7)
(br 144
(k 6 9 0x23a6099a8912627ca7458ad4b885aad22750559ecb348c9417eb74c92e089a8becf742d3e42c70a5d4e850d37b84fb4c4994741afcab32616a5)
(br 102
(k 6 8 0x2fc3dd2e3dc9d5f95735156b709d07f4992d41a957e1e4912e4a509199be5570b1263e48926e92bdd3e42cf707f99a254a1ec3c925a0a447ca727f1125c935296720d72324ca57cccd3ad3)
(br 72
(k 5 8 0x629e49a94a62a4abf0f24d632465eec11662cdee2ac7ba764a5289f62ce43d8c54d525465ef09)
(k 7 12 0x494c518a4dc27d8a85a0e7a1c662a7cb3978d30be977b8832cc85a957e85049b4e720f6a596896cf412ea596bdc96afcfe1ac40d06a71f63dce635a7c930b9a8afc9285d9e9255457eab99a742766a4283d9129f29d8a24b374bc4b8d34f94f2b7bc24538a7099cc5094189753a14a59e8419c65b0295f2834f88ca0d4f3397899a5ca712b4fb4deec1)))))
(br 127
(k 7 13 0x2ecc50b534a9c8e9c29c867cd434a145994ec58484dca78ece56a4cc8c9927092345123392570935cf4315665d9091165d9e43268a999ad4f2f0be59846acc95842a0c8b7dadc1adf6971337da4d9e1dc3ee6627c9fa0e46b7718919cc71a2c48eb66b26e9353c84559392adc6cd12544521458bb5a829e428b2ed92698b30516cab345cdc22d672f02e53e4b96d66046d4545b2acc276cacf45cae32f7)
(br 57
(br 102
(k 5 9 0xab172bf1722e57e24d6e518974e4f92e5571f1563b89f2dd067dc2c11f2b6987ccad7ef7216e3)
(br 112
(k 6 9 0xa79991f3fa74910c529e12969e49b89d2470928e9bcb5f6a3051b165a14ac584afc5589f859762243a9e43c9ce5fa154f21)
(br 132
(k 6 10 0x55ab70f0e7a3a3a9ac6c5fcac2b70f48d4ebb12128e6e4dc9fa6f217db3c4194e4dc9bbed464dc528f74729d7ec50bf29e56f7)
(k 7 10 0x1f70b0ba5ba16a70f17190b7da8c3c54e0d2f162afc3a98a5a8d612eb59087cc949b9f6c55189d3157e16aa716a7887da64f94ea8c3e56a78afd4b1d0256f9a2bdd22131539d43aa44518792fd4e859089f14a0f6792fd0aa70a74288b25e42cf10a5292ba2bdde227ca73dc78a8abf1f639cfb85a8d3ab9))))
(br 47
(br 102
(k 7 12 0xa0afc5fcd4e10ee25efb4ad2e4ae2ed30a32dc2dce1ada5ce70b739eb6d33592d1f29d55c7c9a9355f84bacd6e1f2bf23e45a569769bdc5183fc5d56e31a67d8fb5b8e745cb7559690834c9733f13a295120ff6d4c89d28d73310a396be57f0b)
(br 112
(k 7 11 0xc962a8cbf0a79e8a79990f0a77cccd4639d17087a9e968b8c543eb2790a791a2ea3a8a742ecc55190b146bb0aca148d51b14f22cc5d8923fa666b18a559767928e8ba6ea34ecb4558ab28e162cd7622c9292f4cd5bba933429e54f21)
(br 92
(k 7 10 0x4656651917457ba443dd2229ccf2825054d8cbdc85cc55942c845588528c1ed0a792168b538a722d9e256b328c8b12e1ad2b429a65192b45d15eef104bcc66b9986b7b86b1e48b53887cd487a8b19097a2bdd663c4fb0832ac650b22e7bb4d460d7330fb42d0aa3133266f185a0d7e9d)
(k 7 9 0x7392e6b0ea1c6ab2ed6a2ec43ce759ce58a7911a48e324e66a26f3992848e334521e9bce58aa31516293f85afc78853c2e420f185a44850f14b6169d5f8910859dd929d0c5348c5978e37ca16f1518133514e96a42de2bf1393e56a42c8b34c9d78a8e3aa5))))
(br 167
(br 102
(k 6 9 0xbf2cc771463dcdc55a16e7166f71464e6167badc5597e3ecbf3b8739ae3e7189aacdee27c41afe162cc4c9466b20d6e37)
(br 92
(k 6 10 0xab1ee8b14ea319e4648d538a5166f714acf0b7358f64ccf728c96a778a142ac898588b28cb37ba4439cf7598f71060c73343cf67903e666832cc6e6b53831a3c771661c4553da9d4626685a0d7e9d)
(br 112
(k 6 8 0x41a6e539e4738c9538710c2c95188ca8c2958abf48d145f892aec2cd46c53c8f92cc7739d374ecb497859c9491a9d7628e5ba0c5197f2517e1ed473714a1ac7b91a9d8b09)
(k 7 11 0x20d25059ce58b3723e85b9c41966518b35fadc1ac7928d9e7b83c97e146bf3d8a39599b96e792fd66c50bf958d32fe4af748c241dd3e599095382765b311ce324ef3926e3b9063149d87bc41dc34a0d8b095182d8f6c525a84c942449d62a1683109418f62ad3a5aa9d7e3145fcadeea5))))
(br 177
(br 37
(k 7 10 0xa31665197f250c55994647d7f371667189d3c57e2cce31e2bf8ea943de4a314f79b8bf53c243ba6e53859a8cbfa2831566a32fe5a26ec529e12e111f5989d2154e2acb33c8b37b8915f86b17e9d13a42a9d46b91f622ee3558e351851ae47bc957e1ee7138566cd)
(k 7 10 0xfb38cbf1c6598f95fc9462cdc538fb518c529c53c2d7e2d4f11e2bf8ea94518c55987bafe4a3dc598f67db166e3154f092669b94e14e6b156599465fa468a28cbf18a792765a24a2ce6ec525e9ba9e12e101e4d6a733d2e29d4628cb34290b166f748897079539ec3da167da8c5186b46e7a7bacd3ab9))
(k 7 13 0xab2cc972dc418c59ba4a3ed254de96791c69bc845458a85afc3ecc542ce35b94e2cc85a9c9e1fc85a4485a757e29c5a90b78afe3aa50b3628b320d3729e7a33ca790849522c55f9ef091ee2fca2bdd2e3c859bdd22106b7079679eeb309723642a7428a723eb31e459bdcbf4eae40a530438be63e71aacfe8588fa5c9bafda63ecf71561acb34bc7d6ecd))))))))
(br 127
(br 73
(br 125
(k 7 13 0x85cc51d0795a9456099b110cd8ebe4898875a91360ca41f2912f9663e48c9f29da284894aa2cbd824a50b3e4609e56a464a3be59b270d73c90b8c9337c86b933a3be59a4a6271512f5d9aea28cb4dc9498b2f48c249493214d596b65717ca6c1c418beb70be875d9113847093788a249929a97c64858a52d65f29aa8792bc62a645aca49bc263a4645593e8926462c24215154f9e5af21)
(br 105
(k 7 11 0xf999a16216ad90c1c4a4f7486968584893a66ca489156790ab35be666d71274beb62735511990cfc14a8317eaa0bf5b9c9216bcbe16e32720cd1e673539395b9796922a48515aaa732f8587cca45694a7cbde96cb)
(k 7 10 0x14f031074194f0b44c7cb2c272a735c8b819560fa4899a2451a70a84669d27bad597370735a8f748830522cb122458b655d6dc60ab9ba351d8182162a669156096c32d8220cab2fa4420c86a589fa0d0b2110732c8660ad61719)))
(br 85
(br 102
(k 7 10 0x9bc0d3305aa0d3e2e452a0d161ac7d488cb10669c1cff0b246858f999a2e16641c3c9490b8c9f291166659fe869d0d22667f508f925c42d334ea0c81a468b2884b96c40dce7f28e4bc3c9f91da88f2b5a1a9c9a88b246524a4e9b28539d4d7252910a2838584e5063fa749ca3291119a1a3e3a3a43c93a48c653ee3)
(br 116
(k 7 10 0x7d42442d023e9122ece342cc246b0481a4640e665d81c4f29f0d227c7f3ea35c6083a1a348910e44a946b9c616d1e65881a7e8f27ca5419f616b512e5151d424870e241992a53f93338e1e28f250e32b48c52ca56a38c46cce2e9d)
(br 144
(k 5 8 0x2d5130b266bb116e313e738a51f66bc54b585817e66fb5d82ad5460d1448d3f152d5c67d)
(k 7 12 0x29e8699a7420df2bb1394e982106f95ac2caaa6a42d6a791f242d4a1397cb8e8a3ec1e686a78487f0d7448f928450df2c9439848b93e859431f691a666b7ca447194785a463e66612e53a7c53c2c91be68624699be62e798a8939fc719664e4439ce5d418879754e29c7f21d9639ca738d0c698e220ccb1c5c7174e935252e709f262e71c659c7672889e56b3d))))
(br 93
(br 62
(k 7 11 0x10719324418f234c3ca0d1e305095151aad13560823566553068a16efb4290f16e1cc8385bee2a9921e2d48b1fd9e44c84a2a5aa0d6e44c5aa0cdea10fb34d239a8fb34e8a1c70f48cd33ee2a38cb35a87dc5471a470723228eb5454f27bacce24e4508f26496b312466b899071423ed0f3cc55969f)
(br 139
(k 6 10 0x8332c93b8d191c6a9c3ca9b4c3e6b723087838876b88916e514b543be50623c35a7c8765d2c1bdc669bdd13)
(br 40
(k 6 9 0xa127c2cc8332e4e9d10f3c915424aaa713220c989c2425392a9bd3a0553cc3cb553b5c849233c945474a10e29f29e422171910a84c3c90a8a84c8cb57492b34dee73)
(k 7 12 0x1cd43091f669a323ee128525e69942c11924cd23192879e9272dc8735e5e89a44155d2b50f9468f220e324951320d5e0de8b06f6ba0c35d1338d1241a1d3a0ae7f1ee6f2dd4252c318f943c3c4bd3d484c64bc8d3e50f235381a72544b8cb344ccb073878c591a9d3e232d318a791c67da26af0c9489824d4c53ca645ba848790f9986325e2d5f28791a9c38d6e38d0e10f2353a7c776f))))
(br 101
(br 83
(k 7 10 0x3fa84c919a3250eb514b39e5e51d4b879070f29991dbc6099a428c939cfe10b23908748f266d554b20747878a5334749cd6a510ea4f992324e73f83f8e6a10f97bb9c8a8a54eb268a4241cd3a42ba430447c54d24f4e6792329ca8ecd878cd19a749cc6794b64a1d6b43)
(br 79
(k 6 9 0x479e4710cd87a0c489ac43c66cde867f12334d9a608e734e721e49d244699fe2a34e430b22a455212463248646454a58792345da6e3)
(k 7 10 0xa112284a728794334d0f3fa7439d2239cd356856a84d33fbdc5094a4296a44c8cbdc87ba53acf0b53dc699923a4f75ab8c5ab3d4a42c30515819a6f714a2886b60b8c6096acf50884a72f706b9e86b1cd4b4391d39d9a464c909159b9def430e68e9232d50f46c5d3a8f)))
(br 89
(br 125
(k 6 7 0x4851328e7cb349d10997a260f36f90b1443d45978992449f9091966b8c87a26224992148d11a5ba2e42cf)
(br 149
(k 7 10 0x1e67a66d0cc510f4296acf0a78c8a787b8c1fcb53e862a7c3aa5e322144fad44d4fa9173bdc43dc626ae7465ee0cd53c650fa188c89173bdcfa8b151516121f642304853347ba4433dd225def4507d216ca62c8632274173437ba443ec85ce6b)
(k 6 10 0xafb4ca299a3e4e727e2a334e98492f2b49f35e432311939e06069235eed31539c922e72528ac3e2612fad92f1bea6d31213a6a70f7191523a2de1ea721ee311d2870f74b3e468b)))
(br 105
(k 7 11 0x3ed0e1c6fb122334875ac2d06112fb216d745a947d8d638c4896b0b41a842449d38cd62449d1228912f486a6a57d839906a52743b90635a4616af0f789891b9cb5cfeb624315121899aef74586b056b142e63a9d31ccdf6970f72b689a46e345925272711337ca0c1072f9c8892c25190b8c485929cc4e164c5513e4224f94b98c4c512484f999c542454a4492ec51828aa430b2669788990b8df69f)
(br 113
(k 7 12 0xc119aa72bc91a7c5395e830a5214b5418f730498d0d4e2d55e5b05b8c8b53a4cd13e53c86461d2b52746689f8a93f29c5a90a9f2be432319a4889ca7ccf5a8912bc4fa16431941c2c27caf41895a0cc127caf9189ca75926b14e0852da9e32242a79183c897c648d42a6aa787a2c8a88b9084f4a8ccd06793056e08a9e4b53ea867119a90a0d5efb)
(k 7 11 0xf742c6badccf1ae64897c5452b350622ac922ae73f8e746448e7b4b232428f78499b2ba2919226e752e42484873a44e9834b0793a5068587a9c45666216425a825d8b0909f8a899a5d8a795b8b72744894a4bb144f8cd0d32152c2d5e22643cf29712eaf2a287a75090f225e26b51530f2c54652f21678578571ad6f150918a85551252abca588942a7e430b21e25c4b96f5390b3d16fb))))))))
(br 124
(br 90
(br 102
(k 6 10 0x14eab0a70a74fbde563dc8ca9e36b33ec498f73fb2c237398a89f7bb4c27da63ed26224e94445793e5ba1506294a3122936587922491a154f0b)
(br 87
(k 7 11 0x1671b3ec46e8ee348c33df61f68d9f435a25c6b70b22fe2a4bdc6d32663ece35b93325ee369c7449912244d63b9661d455a44245c6b70e735b4cbe4acd311eab3ec5f9ef1b9b851d671b38c8a9c6d342e4a34ce33ec9292f3a54badc2d0642d4f27)
(k 7 11 0xa399b4c8bb8c49483a5834a0d465457f0b24a2ac92906bb2b2d3438bb176e313e49ace5e24abb13e4dd26b37b9255f8acaac7d906d3166e908f6992b25616e369f59bdc7d96642da6bf1233ee6e928691fc9d41a8d4b27156598ab8f97617c5d9c68332e5e47d7e1f6e30c29d2fd4b1d)))
(br 138
(br 102
(k 7 10 0x55c5d0f1572317e25d221f47114f330e25ca45571b0b729c9c8a7ccce2d75584ca0c41a8d7f0b0ab1fe8624c29ec6998c8ab14648afe162ea9170b2c11e419d43f88335d2671528a527c24a5d124e43fac32b2570f2662ae1ed74eb4c216af2cc87922b74495339d0b2566bc8c5982872737a4443a0d47474e82de6649cde84d1d26fb)
(br 112
(k 7 11 0x9587f6997665c5c489422c323558cb13a3cb5da70b042a9c5161e9d4194248d1b598a725c4b97c29d4a876585bcacb314acb09f25e662761ed769cbc266cb878a72ee4628ecb85a8c1ae87a24c20a7959fca343cf24ac5064b1b42c41b2d22bf)
(br 132
(k 6 9 0x2cd2346c48bec7da8c0f25facc2fca3bc566f795849966bf8d9fc4b56691848afe36147377dadc9ba7a2572f22ef7a2841c5d1b3f946d3)
(br 107
(k 6 10 0x1567bb4ce348c999a69b97efb1c64bda691a670b0e348cfb8c82fd3a55c3da648d4713e4899269cbcf72fe176325a8c961246b88adb4a44f234ce316969c2e5e34dee48c4b5270b3ed7f27)
(br 147
(k 7 11 0x4c82a8fa795696c3ed3e3ed5a64a8c71906538e32ce5e142b31e264b8cd37b87da7cad20c5689d41bc438b254619241a1e9d1fc41a8d7ea51c62ed0628f690fa49dc4f23ed233582dd92e39782dde264b8cb37b92342c64b8ca3a8a46479a8a9afb519370b38da17255fa44122bf558f7598a521e9d6990b3ed46b9)
(k 6 8 0x2165faac7bacc5b90f439eed30d3979233ed4632d1b3ecd35f8b31e229592cb34dee38cfb1479592b8da47190e228d3a42b4d5f45))))))
(br 82
(br 133
(k 7 13 0x5f994648c90f76bb4d3b39106508d36bb045189f20c7bb5da61a6d76088309f35c83439eed319241a8cab0febf4ecb4698f728d2d93848afc30a8e62f114655848a4ca35f8d72fccb6994128f5549c24da7390714e9124c5473fcb506cd)
(br 113
(k 7 11 0x34c2ab2434ca33dd9345214a09f62ac51c9d9224e999068728c97a2e95a8af769a74559f64bcf769b049389f20cd7698c9146ab1ae9289f35ce245d06d34e92f60cb4514a7938a79791f49d462b653c9deef1)
(k 7 12 0x8eb2e2ed32121c2ad35e5afb0ab9190f4b5a621f2d7d84f9260cb2738546fb0ca4b92f45d06d30591c506ab99a744e99a4ad66212e1658cd8da9c4ac5fc6d6616e70c8c2459b1b558cd19a84922e165c7c2fc1ce4ee709178c6d66658599af4b19248a66cb1165152d2fc43c5caa2e4cb4bcada6f7)))
(br 146
(br 78
(k 6 11 0x99c8d1b1aee323617f1b3dc7b9cc8784973430e71cf477b9762e4af17e39dee918d848b25c7270bf5cc2c22ee34cca58df2748899c7545578f71932d5c92d1ee85923999adaed3)
(k 7 13 0x384266bb70a246987bb4d4234c7baeca346851c7c659a6f73cc245090946b0410745d768f8d785d2ca31a673bde722ec8da471f17e739a6f7848a39d497946e30bf39cd33abde8a910b321270b2dce1c6859ee9f28da685))
(br 66
(br 162
(k 7 11 0x51d46fb24649b4c39e5643d2365a36a72366585ba1df6cf04692e2e5ce5bcad662452b6589f1664f96f2b69bdc3ed464acfb20c7da568db4d5ee311a11b2316efb34e1227c0de41d1d237da8ca77085b9d28325e43b4d5ebb)
(br 170
(k 5 7 0x1e2b334c38d0b96b5c498a385865a7cad1f6a35db8449865c3d1b53893146fb1464fb4e16cd)
(br 178
(k 7 12 0xe33de3238de28785db8493a4df74724ecf25a19f0f19b2b659a67db9c879ee1070f5d9a63c5c64ac51c9c4f95a5d9af3319f0f7dadc6094b28e5a49c384d74996f3324ea37d8a324e9f0d793a4c27e566badda61473117248c9de30b1e24b55e4b44e94ef15c8c129652eae74cb5ae28e121a69d16ea714635c9f69c2d9b23)
(k 7 10 0x42d173049490b3de7acd1ef09109659a68db9c9389ea35221c64997727518c133666fb28e9894334c7dd1c5d9a67dade7b0f12b848859f6b751c48a4e4e0fb5cb3ce314632ca3146d348c2e62f128e679c628e1656c7dd1c568e15dd0e521c4a1a16830fb42e8eb91ae51df6e14e87b9c69f1c6a30973fa1e89236719a69dac90b2168332c28df665c248590f35c35e168369996cd1ee659a685ae67b2d))))
(br 162
(br 58
(k 7 10 0x91a1c95bdc1eed3848a75c95ef1024c645fb4c8b9267b9c55e092713a5c22cc4adeed35ca7445d2f0e265a1d761c5c64ac4dd2695acce30de84b4c84b2dee910fb45d2324da615665c8d1b538bf32c4fb4deecd)
(k 7 14 0x2ed0e74b842250e67869cadef09049aac4fa4649b4d3a1a69f7bb34469324bc389962650687196919f6a3488c114251c259e34caf065a865709045ce72596f2b59859cad7649c60cada665a45ee1ee43841d1d2304697eb641adcb220c51b2c4c97cde9171891a5e17c37c9d461cf277b97e9118217eb684a1c096379c576e1192325221064b1ec4652d419bce2af0f7598a333df669ae53a55))
(k 7 11 0x1c65d91229d82d73848593e53b34859f63ee662fce98791f48d310f25fc741a69d5c95e1ee85b4c55b8d232778887cacfb24e95b4d23848ab32c55bec7bb4c69c8c4f91f49d26a3848aaca727e470b668698918ebc43ed1b49869a7e1653b36aa75)))))))
(br 120
(br 133
(br 137
(k 7 10 0xc910a6296b231724c5924ad0a244c962857a4ce915ec95a9ecb89395ab045d92d4cee2959724c54164c548e83f97ed307f56a8d724ad1d7484ed84b089328c8ba1a97311064592653d059220c9315e4fb4ca6a8e72a5)
(br 142
(k 6 10 0xcf15e1ecb748d727517e2725faaca32f93d3a49128d5e1e4bf5ccd45f88329ccf3055eb51261729d518995f84595420d0238a75d2a5)
(br 147
(k 7 11 0x649a4418be608835353516ac9ad9f45197e48d3959442d342aca364a73352fa4428e6a48438c759aba50617c8f12149871add0651a6498a5a28e6ac93a6b632474b8c6096a42a4d4ea508b2ae46156cb398751925bc542fd3a510755597c4d53ecf2950609147aac48a744791641a95a620e8519213a9f3266b1529546b9)
(k 7 10 0x1211cc5ba0c14b21458fe48aac3d95a1ac39c873aa3d564e8b72fd4ad310748d0a2754a29b3348d2f2a3358aa8c29cbf28d321072106941a8c41afca7648b7043afd3a4fb2c908fe26a7548aac2fd4a2fd3ad30c92b62a5281fcb741d1cad42a8d7331))))
(br 115
(br 105
(k 6 8 0x28c59946911133fc545295b2b6959ad5e2cc9f2b4a0ce44893e1ad2ec989b1422e93a45662945994ab99584885f52d0626f7)
(k 7 11 0x16b232943dc7c244a5a0bdca09931509135852d226b6289ed6c2663b4b3a54e15e9f23a56e1e8b6791521e9191f8ea9c9ca82f715a294919cb16261731f0855c9153ca9c275d24f49d5c88ec84e957b3c1cc6ba2a8249c4e64e919abdca289f2b6b25286b3dcbf44d22c595acc5294e14a294e6a78daac28d722cd2226b0953891c24a8c4e2a22715122b37b80e92168a8791c2421f354eae59ecb))
(br 139
(k 7 12 0x1d20d6c5a591531457b3c4fbde5643d15122c51225cbde36b322aab14a5c92b0bf52ccd8a4ae2a4acab8f80d6972cd732b7bb4c28c398c143a0e1223a7108fa29228357aec51a5e234325ee979d21ef4d48d6e4e055a75d2a58eb8c2cd8a1671f13959bdce327264b14d6266c53dc0d69f62acce3958266a2b310e4cb04b509159b157713)
(br 142
(k 6 8 0x10f0cb8da26a71133d857a9cb791aec12eab34cb791c7c13ab5488a352b8c659c624274acc53b8ccb8d8b51e4468a55bc85f6cf)
(k 7 10 0x11aa317243b2cab23ed316e2dc713a55665a9c2de1234c5193257922b789aec2bc9f6984f94d53c4c53522af5d90724e84bec56a9b1351b14558e95289f24ea72de26e325e518a34bd3238ca36491b7484aeb2649a4418e293a7c325f65dcbd5e32c20c9f32d0aa31f621d972f0b75d93565ba6124bd21087a1642b312f21d3a13b354fb2d72cf)))))
(br 123
(br 115
(br 89
(k 7 10 0x4ea94b942457c4c819097dd1c274852d54a23345484b55789d5ccac26a93abcb99583d8b935d0484a733589a7c52851632851e55e32ca52be12ad1414d6564ae3249446a3234cb7a0d1572286cb4ac94bee4e40ccb1379abee120b635ce45b91a5aca40d6ad8494354d4b9ccd41ac35d0cc59cd062691)
(k 7 13 0x10915a45593131222459a84a270302d73545c54648ad08d84b25399a939a0d6e2607d679398ac4e1617289a5c4d61290a949b9354a64e32627157da8c172978f89712e8f958a528c9f0d6a5935ad86b95a5e26d310a34d9a45e128981cec6285a6cd42455e52a084bd4e6a12f5364c4e2a28a9c9f4a30a3648a356c242152eb9678458eea30c939927519c451c2c4ad2e47b4d4acb))
(br 133
(br 137
(k 6 9 0xa32ec2ee52a0a96b522a0f25a96e5aa5b244851564afc21d76122a12956e32546282711f4c9224774fb4c16a52b5cb99692d30422e87159489322c24e2a52993611766ba1642fb)
(k 7 11 0x2fcfb035c557e7da8cd3053ad52632c9328e5a0b929652a3196937d93922417d26398d6c12b62728765a9422d4a09d96b2546b969c9c23248a4d7e24df64ac5094a9127da6cd0bf818fb5d89132452afc52852db4e2fb498912fc932b4a51123ea4a4e4306db4138a7da6d7))
(br 139
(k 7 13 0x8d4bb241ae9609f5a97f27122cd2e6360b944d2eb7066ba56a8ca7e56b30a36499a89b8c44d2e5985094ab72cc1ad721ae26971669f95b4c57a1228a518875acb4245925ad2c43b4e26bb0b53250e28c2d449a454ac9388b912ecd0879aa57098c8b312e59ae45a966679831346895a5c66a1293182529333252b4ba1da6cb)
(br 136
(k 7 12 0xcd0b36696ed3046d6ab338d5e3ed722fc2ce325bbed9b470a514a515732f33d3a1972707d67c4d6ac90fb2d4cf89aec819f634c719a67b1f69397b5c0b5938af49ccd9b893a32b56bace3669856dae99b4dc62326496a7111ab910a60a424dd6ad77d8b534cfb3242ccbb96a6e7db3c7492164a6e294b305b59a5e5a18b217dd4e269f)
(k 5 9 0x1131672b051a842365a84a5d5a13a5ac4c93c2592cb226bb093324bb8988d2de12fb)))))
(br 125
(br 133
(br 144
(k 7 12 0x13d0bb27eada7d95511324fd5b5511d448d71aec11aecd53452c75114c86ba266294a91948d7245936119a1d6aa18293528711ac264ad6b9e58a20ca6a4c4190e4f9263b5ad2c4f8a54396e16eb920e2bcea44b84449722fc9394c9eaa1c45796e8315eb99593118313112e15d822c835ba64a51c61d48941a7c93a4dae85)
(br 138
(k 6 10 0x1519aa8c9ecc4324b9519359e92d554c912d43d9c64afe532712751cc9ad88b34d7ed729ea39336b88916e992e6624d632cd27e10f3f9886497645d3e5313)
(k 7 11 0x59c70d1cd711335ea2b522627c52a4daec110735c77232874e8a0abc41add12151306334747434d4a60b5d26cd014685b28b92666b69669695a838a24a514b5ab06520939aa44a313598b344296a8913e4896ac1a8c9c7099a6b8cd214a5938a5106cd12f43842a1e8ee144c24c4e98266a0e8ed7998b91315d97c70a8e44cb94f9ec2759b0718a51d3a4f95aa551844c44668c16bc64274a56bca56b2d)))
(br 103
(br 137
(k 6 9 0xb51729d172970b594a6a1e4b5a89c42d6a226b0f96843d0ab990873d150f84a344e8ad26690b244192737242e757884ab51d43d2ec505ac7460c3d2e4753343c50ad4f22eca8c3d0ab7)
(k 7 10 0x2dd0e90a94192216b32191a5e12138a7c64cbe222d413749adcc53cc863aaf10a10b2d9784684195b235ba1642b927e9ea5e042d664687a29374bc12e4ea0ea68787923137399728d24697a6e5cadcb2a528eb164309))
(br 115
(k 6 10 0x1354243d89159a8c8ead42d444cbf94a82915b9092532713548e8a48a125053566c653b151c215e852329da28c909f579ae422466b0d6832dc486b2b328e89afd22c5)
(br 112
(br 98
(k 7 10 0x2244beb2146529c59256e3221d1912351b253b4512e4f8acc8d4614687ca5194e887cbc51c8cf32d0b74be9615b23175adcbcde25c97a46a33c844adc35d2e27d132f1472342c84167295b9370a34b96683a38a3a5c41a8ea5176a3acc25d0625c7b519675b978a3107610b325d0689ab64709)
(k 7 12 0x2444268e8521e5190f192a38492351d0f9692932449911224651c41d68e21e226b4fd2c43d4735e5e91a1421e9735c9f9684fd1d273599a743796e21497a744890a4b53b232f8849d42750f4512f5793e854484fcbc3c83ccb50951d1d66bb))
(br 136
(k 7 12 0x11335c44e5a05c99b47a2c6497b4c4388708343d1d4a19b474bd2e83cd6669d05a9825165eb789860add5e214c1484b56baec29666044a7d0a52b5e5a25eaf13a87a2869abc42b5e4228e51e8b1934d9ae30c95790e44c99b5e5a112af1594cb5e42c5)
(k 6 10 0x29441d7635cb7718a541d8b2120e24cc552c24629c60929aa1d3a2ec4f96ee35a81aec29124e21d8a1e56e5aaec4f9565b8b56bb8e4249cd7172bf44d218a8a3454c52ee1323))))))
(br 116
(br 129
(k 7 11 0x56493514f6cd8c8cd5bc449181d54ecd94b9c4a5261ce91a150912f48d4741a1ecd538a39298394564a1eab065d159287cbca8a1232cd79688707b65a5c879064cd92a7a2c8c21f514b652e74eb84558cb246a73a853ad50620c53c841cea541b35c248cc92fc52ad5af0b)
(k 7 10 0x708afa1926998b508b70a9c669196b8a5515c29d91aac55a564ad1b2bd9eb30ab6ba3a4759e424d791aec5789d25b110b555c5dae2ac55c5d9a21ea2a74c13363ae30ab39d4a384709d428ea370a16422ad820999c4835589ca7c9caadc6d75a88348c274aaa0e665564254e72ab24294a6a9ca8d9b0b))
(br 133
(k 6 8 0xaf15f2115e2656ecd0912d55651a3c5196a4748366a4295866a94a3a1a9c518a3418cd14b5145452c842451651cc69ebf)
(br 103
(k 4 8 0x46ae4b5274264d63dabe56b315e8ea128b)
(br 98
(k 6 8 0x1130a59086b48abc52915485c2aca9c15e6b48afc1226b57b4c12e52c855e1e49d7094728628a9cabeb25f9ad22b3)
(k 7 10 0xaf2fca30e14260eab12289a12244a370acc334b5b48b598866a12b73865e19a5aadc5aa963a2dd193864638470a749290b09155a3a4622d6ecd19ab594a9c24612898af424cd28313698b72bcab0f248acdc212351b344a62666b4c87864a266b51b853a10955cdd2b16e51c4c94a82bf3f94151c89a122659ab72122659b1911643d5695b854f15))))))))))))
(br 120
(br 138
(br 124
(br 158
(br 119
(k 7 9 0x1230cb42842c8ec248e9eb928e2ae47270fb5ba46156d31f695a46afb0c74978bb34cab958b716e4f947477d8519272f4ae170913e27cde28c3ed069fa385329c831ac49e8efb28e97a4e7d4984fb8cb0a74a1a9e46eb)
(br 140
(k 5 7 0xfb38c56a8a3ed2342d22af1ee699c6116f7919234ee16b90cb9da1624df624646ff)
(k 7 11 0x2767bd0c11e8f270b97bb4c7b8d3a3a4e15ac91a74784c2c4394e324fe09f59d1e4eeb1262ce5619655ae509a18bb5ba4e16743126a3c9dd71f055946eb438ff28f0985895a6f093fda61ccd320c848baa555b48a74489928e848d6e8e9393851abc2ec938fa456efb0b7568b78e91d26ed314648d232712748c2d5e1466f122ab2dc27d9227e465bbdc48e9e3264f0b5c848d0e53d0d0b0ad64c9dd6e3)))
(br 123
(k 7 11 0x15e4fced27146658915d8cb9bbbc5993b7193b659095dc7c424579723e94b3ba893b1a727a68438cb37d0d27176ef07d52b4e8a4252753432c4b93ed33e92f51d234ad16c32b0d35157234ce309159c6ca3cae4e34c50e468dacc9bb2dff19)
(br 95
(k 7 9 0xeb1224261624d9624eab42dd743049a463685c642ac48a4cb38d94328f2775c7c23e8742c43d1d3a4ed09474a3c9d26fb196558cb1ceeb14aab398cb3ad06295471561278b9c54a7f59852c2c5c90b529fda72b)
(br 151
(k 7 12 0x2deab1b286eb24e32ce35c848972cb7fc64424eb29d762e4eb65852972439d69f2bca771887106a5095a2abc43ae5a72b1225393e659a651852d863a17669d3c87848a3938931263f8aaa1e86a3286bb75bbc2bca3719095d9092e59650ca0bbdd71f)
(k 7 9 0x9ba4eef0b985c647590b848ebb08e337cac6589da4eab7195175c7c96927a08d313e4b9cc95a4e96a0c939455ba4ed62ac52a4c559768725c4766693ade86fb22e4b475c9c75cddde49e3250d3b4cc4e96e2dd273710b4e9262dcd7277d875cdc75d1d414ee3e42ceb47475c9c9d8b793beca19475064e21f510f21e687559dc7eeaa3)))))
(br 127
(br 137
(k 7 10 0x1791f69edc417695a995f1764ad4e7a25c49addf71d1437d93b1165d8699f53f7fa6848cf6e31908b69a1e1967f25cb729e3ab908b5d96643c859a6ad30845926b721c8ea5df72916e29d9620c35906b7315764c567485a6c9)
(br 125
(k 7 12 0x2869bc7535083678b75d88cdc465d3484cd53e027d2aeb9aa6f0912a43b26a62cf4d04ca0cb2b0dc48ca13358584192637a54c912b098ecf42bd06459a6106af2ccc927d8a2468b232579335ba0cb367843ccd3f5d89dc6420da65b94d85a64aaca49bc752721)
(k 7 11 0x2161570b9e9ee8f12f5d8bb8d92324c5aa1f4385a9c48dce48e4213e5dc8d1b7bacc39cab9229f9a828a7ca724d43287359789ad0dee177230f721d76d32169390b2c42ca1bacd398a6a1565db4c49a66314c9a9bac263474cc326ab3f4185da1c5da2ca9a7e2846ba39969369c2e4307)))
(br 133
(br 132
(br 137
(k 5 9 0x10e4f96e9493fb8ab40fb29a7a7ebb0d694a6228ceba8a7ac91223dd273faaf2b)
(br 119
(k 6 9 0xab0cb3edee51cb728e5baae7a7316e1865e2dd7e0eb472de7a8313f0952fecb479892f122bf2529abde8628e8e9467a9309aa5b190925bcf420ecb31a38ab15a8712241ade86a3)
(k 7 10 0x1673dc498bb2b546a713ecb14628c9348afc51ce69191721d06538aba8e83192a72fd5610e3254e559cc27b3593a0d236589f2948517e6d22e27dee439fda72b0bf4f64e2ec9f1354acadee32c65bdcbf3686590649cf449afc4a996f7488f70f79ad1c20d164f5314fc9c5b93b49d3e43d9d46fb)))
(br 92
(br 154
(k 7 12 0xa7c645390e778419a6558d32ad7f61958bf28c41a7c3a8feab83a336719641d462bca76788f0af3aa54838ae91559415853b43d0c5f88cd3d0e8395156c5fd864efb13e2fca5106a71220fe6987992a342871a7ca72fcd30e62da8d3331)
(br 66
(k 6 9 0x8334c1dea334d0e50ceb53c8c7583fab5461ec835fa9443ca37d8ad719a644cfb41adc5f95345d4657898c1cf66786b262e32aa98bed6ec9)
(k 7 12 0x24456a1c17d3256a2c1a438d953256a0c4c8bf34c9641d13133316484a93ee33bd6e29aaacad315287f21c2969a7d10621d5b3123298a3eee432a2a683fa8cd3a0853d36460fe9964964579465f90e4f9562fc7da5683146d32582567f5fb4c15a875587ba2690d0ceb53a2c4193e10ee31a67f56a8d4a3ec7bbbd134ae4614648cc447546ef1578ec4c28d064894f49d4745bed6f61)))
(br 137
(k 7 11 0x4896e3ea8649d337dd844fe3a95cc44c441a447d5d84f9767d0fa52d36562bce70da20cbe35ade3b7917616f4f8e85fd36565055198ca42ec9f34848d3e5d9a5314384989351ab443aec3de9a9f3e94f50ca1a7f5d4f47ba7e42d35231925254c3492252a16822d4eb296a210a691eeab8d6919e8e72dca70594f94f530d275d4662c9)
(br 117
(k 6 9 0x28ca70a32ac9f64cf49886497c35b9ca3a8683519274cd4351c50d2a15e4fd5506c990851a44a3a0c51906c95fc1c0bf28d0f431465fcc5324c652ef)
(br 142
(k 6 8 0x1df311de90acefb2425fcac5f85fa94fe086a54ade43ecef5184996e911dea55fca42fe5620ccb255f6c9)
(br 147
(k 7 10 0x98849afcd3090de54a83838e313e9d07148a4df60bf52d345fa6232ce334ed33595a644885597e91296aa32d5b055917674896752d55f622e3ea8c32d22bf98ca434e567d9072aafb15651a5451a6a8f27a9a8af42a0d224acaabec4194e4acc54ac9)
(k 7 10 0x3ed074ac5fa4319051c1cd6244499f57e32491478569f441cfb519c6912fd6c24632951c617f29838aa9c5357da945b94e10a832b5465f871adca7126bf106a34c88f2fc9786d1a5465fa0c9529d9331)))))))
(br 115
(k 7 10 0x256b324e8cb2c6596653a3eeb14e29d666584a6a27f315d7131928c88ca4eb3166d3958ad4ad190fa95ca469b2626f711b34d5e3241e566c575862d04166c534d0234d932989c1c29e3649d35464a9c6d236589da3ccb41cf769854e0e7f7593b1294eee2ad3262709)
(br 139
(k 7 9 0x51bac5997675cac4ae4e8e877aae624d451cdc97cc5d6e30419a72f1a6bf958bb14595b4c9793151baddf091762766b2ee3e212bb2cc4393ed395bdc256d35c8ab1c669956b998935176c59d8d38493507fad894d4c54e629f778c962a8c15ec962c85d707)
(br 103
(k 7 10 0x1d70f1970725632caf838af3adf721075b8e1f2f1377d996f71617d88cbedee0b93adf7211097dbdea64ac7b98afb213194f90f256eb2570997c8c8f8a30a775b8e1e0a1abe42710832e642116994aaddf71d)
(k 7 10 0x47c659d6898ab27dc70f0934dd321d6bb26e9338947698e312a38a4e4e28c4192a912ec935bbec53a568f85da1c972dca1a9e2629b13848d347c2ed4e1ec9f35c4c538b92456e44d3ee37b875a426713f2727a62869a1a1c5193ef7153a1addf723)))))))
(br 142
(br 133
(br 82
(br 116
(k 6 10 0x71a9cab13e8314e93083679c649abc38c754a893bed434ad068991310212563348db4353a2c1c481b291f3bc89a2e52a30bf3f854d56a707dd2eaa83408bf143a5a0cab2968fd048fce4e29d)
(k 7 11 0xa715767958a72ac9359e3e4244595f217da545c9170e7b394b8ba3c778f8572dc3093a9f2ce777d85bca4a1c25dea307f699462ac8324c51cc42ad3a49bec0fea324ecf1fb2877a0c5bb4ca3a788324d6abf09d59d4620c20caea30ee41a7c4f97e938b8bf1393fa8dce1ec831167511798a3e7f5b8a5a468b0f6499173147d4f13))
(br 90
(k 7 10 0x29a7b0d651b3c89bac89b04918a3678bf2274ba689544d83190e344d23146cf1de8fa26eb38b240a78f9c63addf3d358649df3d4c51919e758ab24d5f1f4a83adc6778eba1a3eaf5189f1d6911f4418f62dca749abe2739)
(br 74
(br 117
(k 7 11 0x102551a4a30d32319e2d88b559cc539569eb8c2bcab29cae14e2053a51ba6624244eb267aef0ab74839a9caf0e6ab109738aea34087729674a9e4622e3ba8d920beab49c7c988a32bca79c8a727ce791899296e9498a327d9313)
(k 7 12 0xb92743a93a910c90cf3939cb748839d565b89353bfc64a72911565bae4bf311765389f3e97244ca32f3215784e4e93394eab1765792251adcbe2dc89aec0ce914f96e7529c898b9b09d29d3dc8c40853ba5fe3e8832269357b042bc9f5c84fae43a8d24cabe461c651906af5b85bbeccb7f89f29ca327592cf))
(br 154
(k 7 10 0x33ceb2443043fba51a48aac90a7a9f0eb5fa741e4e97f8e3578ef47c46932e975a9c909d22fd4e3a5213ad5e48ccf3ad4628cbf4e994848b9182a73c8fb908b93ad7e234eb18275a7c7f88d75a9dd275)
(k 7 12 0x9d0bf3a53b3f0932f94e2649d5ccc415eb709d41bfd32cf0ef4f91f49932eb1165793a27caf1fe49aad223ec8f9c6a5ae41cceb24e3ea73c9313ee4215791a7c91a7ea1a9c9315e0f29353bae262bcb93ad7e13e5693a4254e7313e2fd3a24c8b27a9d53badd24c4eb1223c97f1913a3fcb73ca422dd7eb91965389375ba6aa75)))))
(br 127
(br 103
(k 7 10 0xcb15efb0eb53cac9584ca0c937d8eb538991d67a7913512e4c926b77dc842968b2ede6658eb2ec2751e53b2e5626427526579c424e96265e6b77da5415e958afa1a0c1cc528ea83a1a9dd626eaf0af266a541addf617657a649d106a559845a9c43e8675a7596e9)
(br 93
(k 6 10 0xb726b3d0b37993d91c644196612acb20dd632c75a0cce2562e0fe46bad4f2b12a748f94ccb526aeb3382fa556efb1515988c9454e24cc117d6f13)
(k 7 12 0xb299690bec297657d996e915e5a8b352c4c2ac2cacc75b2dd22bcb38985c93efb2ae669d1e66581ccb5a1cf44267af332cb308d1e41cdf2959ebae561728b252b332e26094a7a732968691aac60a7acb099a53274d66e1c434a3430a7a22d1aaba1badd2a7)))
(br 132
(k 7 12 0x1dea52862953d4ddf69325646cf325677bae7aa72567d9964ad4e1459ebe4958418fb4729e7aeb779232567dbe47da7ac112f51df621f3d7791795bad2abb1963ad4e1023ad1aa709dbbdd693a28d3274b93bc53afce952851856be4c149bec3bdf2cb34c5dc8c5385724cfea182994eab0929da4ddeeb4ac7c3ed726594e1f65c94e8d1967d95e59a467a4d4f214b1f5188329c9d0b77da95d2cf)
(br 135
(br 103
(k 7 11 0x910b74cbecaa820c717da7c47dd6a72ce6a791374c453d0d1f7591f52a8c4cc37d0d9614e51bacbb146cb8f8a31474347dc60999aa7c9711641addf6950a1a554612b272354e2cc29e868fbac75916e308b5bbed4ae9)
(br 113
(k 5 7 0x4f8e955a945594f2314624e95558774fbac27dd63ad7650ce955c5c16ab3489232cd7228d4af3)
(k 7 10 0xcb14afb1f677bac73c4c1de7b0f352bed462fd5665ccc39d963cc659d6e7518938a57d87975bcc8999675b9d661f2919d6529c475a55571f1e67c96691891cc51f2ccf35283be8e3a6469acf47987f4d41ccef4373c7dd6a707745cb716f23077b24b74abe48bacd221d2ef45c1ed2a3bd514f8c13a53a7723e5451f79a9dd6bb)))
(k 7 11 0xef1461d6ef49ca475966cf28620c95958af09598baddebb04aaade65d824cd62ecfe9512651bbdd71f0b5358bb3acb523e989de2a31f50d5675a95461cc559f44eaa28f4644fcdc5a8a339d0c5196e5d9571f4ab8c5a8b75d848d5727166518b92553f4712ab771897abd2613b3347ca2b8c2ddc6b97989513a4b96eb91234b9452d56eaf6781dd3f3308d9b92e2456e9302fc8cc15baee26fb)))))
(br 150
(br 133
(br 117
(br 137
(k 5 8 0x2b4294eef332464afc39d8a3155a31592af19224cc94a8a152a7cb299221d8abb)
(k 7 11 0x8ba8caf04a972ad172c9518955d9dc1dd4679afc5c9f20d26b1f592628a327d0a18a28d0a832e6621723252aab8fb8c48506106a52555617c64a54835d8c94a46497c95052ab5473f93ab92ce1849da58e3a3929a1a0d46146c95fc1c21c954e862a0c419273d578790ab20e2e955d8299352faad2328e91887a1a0d4620d7eef))
(br 137
(k 7 11 0x2b4af2460f6b9649e6a30c93ea7c4e81fe12c141ca9c8ee2264af123358fe4eae68227c34a12bb20eaf15a48d3e27592b9b2a5414d54e46a34f89f15abb27256a8d0e3244f9275715aa357b14649e63cd6e24cc920c64c855e20c932148b2747f4f862a0c849720ee5b20e52ad109a6bcc3b87798b2546a5)
(br 132
(k 6 8 0x18254df29529427a8395864a563e4652b2329f658ab0e657a4ddf5717e659271f3477d8c90a525592b932e3e16e42be456a95dea3)
(br 92
(k 7 9 0x13e21592f91c651c1c7d8bf95a946589f71b3c41d06718ab34d1f41c55b8eae192853ed1f41d47270a527d9e27cbf4e82fd3a850c92dda6950d3908835fa94fe15a0d27f64a144ea465b89d64a542b434d44fe27cc24ea954731)
(k 7 11 0x3ed6c832549596c7da3e83a8c34e56839de2b49f718cf908e33ec8b8be2b52b0751cec7d893252a38382fcfed31a6559cd219586997e9328c2536751a0c94bec558e651c7c5fcae4e0613fa547c992bf4844c869185f2144315066d18a6964a8e62a5)))))
(br 132
(br 98
(k 6 9 0x1073ac418d7131d6cf1929c841cac2b6b3135984fcac98ceda61fca35d889c8caca533975c5c3ed2b3d94a758fb13f2b4188bd65359b8a327ca53ae26f3)
(br 103
(k 5 8 0xfb3acf30b3959e67d92b75a0c3e6567d93575ae493850ca475a766acb)
(k 7 12 0xeb1d6f90ad77877bad138bca444cfb3ad0614b13648658ef75b263e9d22e24652b9d5a1dc6b649f639c8b9f2b915a4ae2f1359889a571706b8f86b89856c4d66e71de95be5a60a3648f956b9d960bf95a5450c772cd4b1379bdc3e5174a8919f2955182355a551de949e67c9947c8f33e4c295a283cd1789a34838f9a1a54304ad28c4ea562eef4d5d6bb)))
(br 137
(k 7 12 0x51b14bb0bb4fb8c0d6b727da6314955d8a50d6c551bdc3ae527189f2557616649946ad146c910ebb06b5187f5da7d8a0ad62a8cb30d3315465996c59946146c9a08a30fa62a5cb34f9ac21cc53689359aedef17057b4cb36287d34c4f89d1ad47231a6a505b1ec3e9ad3e1ac62a527d2955ab37bb9c0a327e8b59535ee27c7ba2ea3629d60c93087393f393f93af727264b154af3)
(br 131
(k 7 12 0x5189f67c8c558ef146c59dc5c62b9c28d3a1fc95276a3718b334deef91ee6798a559a6718e745c254c5ac9ef23a2826646cf39e421f2e313a678c962c8d46af0c291828c957c985c613e6167873a2e7f0e7699973324673a2ea34eae4949c638d290e34fa766a252bb13ee377859947396291f4a459b15ceeb)
(k 6 10 0x214cf27572f93cc34d463bd2ba28d32cccf274215464eb8d720b37bcad1f26e9896e5984ea1d5626f3b51b8d4a33cbb12a988b311aa39bb8c5292b1f0a371976949314ebbdd717)))))
(br 154
(br 132
(br 133
(br 149
(k 6 7 0x29dee55dd32312a34c835f9d2a51e621c42cf43faaee941b3c919a62adde27caf21e874189f0873fa849d6584a99c43d0d4ec1)
(k 7 11 0x176a7146cb14e65cf475a2e28cbb91d0c2558228c51a9e7b33c2da1ec153848b157e33c519dcab88328cd3a7a7d97190a38ca6224c50e1ea3528bb1760eae9559cc45cfe87a0d821062ad2643d473150dd6ef09f5182fd2251d1c48d2251bdcf628ce917e51d2751cc54a1424fd9c65bdd9efb))
(br 103
(k 7 10 0x246b323675cdc8da46cb13946d6623c39a9c314fa5cacde643d1b13973c8d9719276459768d96521cf7246a365c1c1fea12bd061d297a0dd654d2f27d9627c75a9de613d429e4f73a5672b2324389bc6d199e9ee3ce5e0eb4fc8dd2fb)
(br 123
(k 6 8 0x2ccd312b59b2c1671965b9c182d32ce5717256839434ad075d95b4dd2b59842a8df72307b9b97e1cd4e4dd662fcb314a39a9e56f3)
(k 7 11 0x28cff45c5fb9c93074acccb27a74badfe3ac39873659d71b48dce0e6853052b79a9c2cc65a1c95a4675a9ca59d3077f859bec39a9de64ac4ac1c4c5d6ef8baec28d0a1a641d765d07da7da675966851d607d9a50a9f598eb5dba5fe12328e0ebb1de83b4c468e94facc5d8adc1cadbbd4659bae2e2b69b9f69f28c758f6bf01f6a334a15069bacc5987b3994a75a9de6c5))))
(br 140
(br 127
(br 123
(k 5 7 0x699768f17612e6979a9ca192667b2c27cbb9189722cbb79a36244e727e56b3)
(k 7 12 0x19659a4446a4c7487393e59c6c87b2cf39ea9c41cb34f8cb29e5e2cdf62cd1a234e99485f2ce7abb1e61f6af27da629c4fba57646c48c84428f257ba566c51f67985a94e49b2c2464274accbb2caf346b3c305560ab9d53ecb09f838c153aac8394ebb91867beca732ce61d429caf90a1e511761547521e9d5597c5093a5395ecf4189f3ec5d94b4887590c1da614ec116a1d64248c1d270b))
(k 7 11 0xcf39cfb126699c61c7572d8e324d6a9094641ccf0be932b6d348c2c4cdce7d84ad66e73ce1e09ea1662f3538559464f9667dbcdc632c4ed3b0f13afb6789f10aa711657b3c4895e29d0a750cf4f97e41d4629c9f2450f2fca3a78a31330f98a7616b9))
(br 148
(br 127
(k 7 9 0xfb0bb2accf4ae173d17639c4990669c2eaa15f0b43c83aedf72119659bdc34841db51a2adce0613ecd3075d8ab24c6594f4315665cac4ac8b558a1a954e50d2b57a0c23c95a0d564c9421553153aee16e9)
(br 133
(k 7 12 0x5f9a7755594731069afca3aac1ccf1d220c48a4cd35f8a5c3d460389de9143aac3b9ee83a8c4adee8389334d0ebf9d8a3106bf0c920d4624d7f5b1c649a9e4ea51ce4acfbb6ab61ee5fa4ca383849d5c91778fb38c9ea0ca7146529235b93abc29e86106ab106a328698a9dc62fc98a9e3e29caaaac54c8d55ba441a8c28c834ceaabf8393d15e5dba441afc57a8ddeeb)
(k 6 11 0x74aac74acca346bae2e0f759946a511b7dabd9e28cd30a79089d5f946eb73c1c7d9965999e45ccf5289bc5c4e92e5391f51b3c559665192b53b9dd70f)))
(br 127
(k 6 10 0xb90fb32d9e2e5391d6164e4995d98b071d655996049c2d5675a9cea1563ac8b5395f0b418759967d83aa0c3aa4e0f0b3dcc54f8cb09526662a73ec2650e57841c2cfa266fb12a6134c1d76e9)
(br 133
(k 7 12 0x1f6ab33c9c8ab28d93070ab28c5f9a6938f9f6938932fca710a4cb242aca36493e1d50653ba662a523e24c8b1927583874a0c757191f3ee76af20e4ed278f90749df614653a14990554c90ac914e4f9567598ae498a86146c95f8ab29c5194f31147748a364cf5c628cab2bd5b0e355946b914a5c8b9b3a9e3e50d5b5b55523e988d60ab6d74d9464b1429e62324e9aa9d60eeb)
(k 6 11 0x518a759bac1763da64b99883ca9dd6f38f93146ceb71c3c7b9c6628529723ecc557a7d9e0ab71ae4af0755d89f7188d62bae2e1168d996cf1a6c50b362badcf07))))))
(br 132
(k 6 9 0x594b2cec3d88329d9e75cbc2cd27b2bfc8fa561dc8329ea63bc8329e5e1dea3126a723e7b14649d06cf07729e3eebb2c2c7596624cd315aa31ec7797e53bae164ac41bed9f29)
(br 127
(k 7 11 0x85a9ae909f29d76699d6c90b719eaf7d867bec48c2d261f6ad0fb4babc9f69853cc413e5153c8d76073ab52e989e47393e7d1134fa44429226959c6425d6e578cf1230b4992b2bca775841926fb44c75a9d7612efb44da60b244d228d1226925675b9d6729)
(k 7 11 0x79829d9e29dcf2975c3c2bca329d0e5b93e1ec9f5964223287acceb738b3245e713252126b72fcbe6789fc6427287518739ef193253e7d17e20c9327ebf5ba46261199fc4c49cfb231c6cf5782fc835192324d4ee90775195ec91422455e49cef5189353ca5d70b)))))))
(br 124
(br 138
(br 140
(br 127
(br 151
(k 6 8 0x20c246836baec25c9320daed308b2ee4629e36b31c222d9a48845b347b926919e972cb1922e5061066bb484fb245d996834896ae3)
(k 7 12 0x42d3729b270939da8624d3f50eba3844b9a6b9aa825d0ab9a88cba28359570328692c2cfbb3ac4489aea38fba28a71325cca6aa42d1b14781cdc699f727a6b3429f1b1c727a28e39f89338c8da46b328e94b2e8640c42b8c478ad45926cb9bbdc40e6e3ee4e17659926fba3848d1e1619e719f4569ae38ccb48a4c39966498fb2cda671c9cb48851966f48c96761736906b9aed29119235ed248d0e473d))
(br 102
(k 7 11 0xd72449f15e236d332d3e559d4a68cb4c8b74aa9c2cc5149683236859f77747e8e50cfb35c51a7a2ac75a29651f9183ee8f4508335d569113e40ca1906fba3a8c2ae064edf70f37a741bc3c8fb47a6828dce55a3ce228c23c9f738f2cb196d34cac447d2242c93c6d3e1070342cfb2aa938917dc6e8e277033ec55c2dae93)
(br 112
(k 7 14 0x9da8f3d55451c9309f4aaad1b3c851966e734cab21e519bc9320d3a39c8314649afc5d926ab489c427c833e89ea4c499f4da1b53a2ac95849d1e073746cf2127031570b0935fc6d234d142284955a92b34ccb24685aac5f8bb2cdef1b3c8f72167ba4c24e17772463de366f48c944b8d76985d9964993751a3cf2106930d6d31debb16a699070bb391b1469d14635da6b99789328c47aec6bb4dee85)
(br 107
(k 7 10 0xe3274ad214568a738d0a691821a6b124e6e2c556719f45f8932ecb37b8939b8bb2cc5990b49afd3a48d0b216bf558831066b4bcf771a4429d164b81ed6297428490d342e9a6d2143dcde5f9c53a12335b8d2f2fc599c685bdd22b9)
(br 92
(k 7 10 0x2c4458f74b946ad08b28cd3878cb56a646990b3ed0620d2b27e461a67dd1c3de8b2b1f70f378698ea4964a744b9a62b4d320e4621f3b1ef23378cb2bc7d9ee71a8d9234c41992e329d6e851965590638e4e0e351b24b7428a325cbf2ae3e17efb32c9d8ab28e4e7bb8cde91)
(k 7 11 0x1ef232ac7ba52bb12a275465f8bf94bec23c937b8ab24d7e59c6c648ab9196ee31f69797e23cab38d3d4bcd24a51b19e49cdc4fb8cfa3ec4b9ceb338c28d3a49afd2238d3328c7ba52558f78d9c66927691a52558f78d9c67d0fb948932ce362dd2371a464e48c24aab166489933b17f2b818952564ad35f7670b38d892acc719671b2ee4638cb395bde8aaf))))))
(br 146
(br 112
(br 90
(k 6 8 0x34c559a62468f5dac47fcbc34d1e2548f95879418eb48afc2468f5d88f698488f28f59bdc42d1e42d0621448d1ef71e576a3)
(br 105
(k 6 12 0x13f3735c6bbdd1722f2b42c5fc6c5594a2ec5bcacb0b5d426d0bb4ad4223d0b450ab24c9f658ab13eff6bccc8593ea3)
(k 7 12 0x8323e46bb28c0e647c8d7648d37519e43acf746d6624d96518b31eebb176a391a4428cda28d4a0eb3c922952c4a39b8eb42d1ba086d0c2488b729cbb35cf33d91aac659d62be5615679419ae57435cb3b8cdc75a36574448d77191a848fa468586f94d54156eb2c71b3791b8fd0522bf05594a50afc3ca9dd648c479435312b5393e851565fa459632d461d67917e7ba4566e7)))
(br 105
(br 107
(k 6 10 0x10b4ac5ccec4e94a509b40da4ecbe1691879172851726d9d85ca5491a74d62952377da421c95528af2ad7333)
(k 7 14 0x9528c2556a1c4594e85dbbce31c6959ac8f2cd0b451c62c495285965989f254b0a84d2ff1124a9465f88916a43946832c92b46c51e7a5197e27def3b1473dd26ff28e2fe57274783ab047f2d5421fcf711e3f906bf27693a8d66a51fe2ceaaafc23d4a51b2cb3a392d12b5514a2fcb34eda656274659c6a364ae4294a3418af24ca3358ab10a1cd2a9f1ee5fa94428f2a3479422ed450e65c94a7f28d6709))
(br 119
(k 6 9 0x2362c646ab17629557271375590b5fc2442d2355b5c5d909518bb2469ba8d3a2744f93b2f5a82468254e6e35e473d1538ba4e9ba46a35592b13a83246aaa457eeb)
(br 91
(k 6 10 0x42d56122bf8d835ad4c971c9c5186123e91558a32457eb904ab24a1538e748cd60938da457e4ad1b59c2442cab246bb5386b718ab39d66ff12b59a165d8e364842e127903ccf55a9155885a457ed7)
(br 133
(k 7 11 0x35c08f65946a523871bacff41ad42d4852459671871cf471cbca32d86bb8cff282b942506c914642452c5d270d6d7968939aea5a0aac2d4a143871539ee2bcbb1c69f27aab6bc8c528aa984aaa8e6d24572247478484ebac4ea4c49a8691aadaebf)
(br 147
(k 6 10 0xf714ae72ec12264afd56049a44a55abdc48afd671b192558b91aeab968559673d28e6e28eb37389d2ac59b9d7eeb052d067a3dd6a2b52f1d68fa8d92e3)
(k 7 11 0xd7246eb0b1b4bfc22dc655976236ab488ab1ae9f75871bad46c9048aad722adae23eab48dd6bf065bfcd73ae6e28cff5a891295092e45d99675cf452a125ccbc5ca1275a8d9228c52992b926f0923eeb3fd5646c46d56b928e46d930935c55bad7e7f)))))))
(br 119
(br 158
(br 85
(k 7 11 0x47c3ccac4761e38469c251d95d7c4761e0917dc24254c2488fb3cc763e17e514b4849e6575314354e566991d49dc615596d4dd7170b735d774265b0b079276d20c260abc6d182831e428ceb3cc76c256cd7122eb14e35d3ae14767235c41bac2beab454762323)
(k 7 10 0x75cb4659768f1d69d176658b4a229d759e4a9a1e91849d4d0f48dd69711712e51ae59642c244af5c93b2375afc0f31d28f09247271265db5d1e3acaf14649b3491926d72a72d0a33ae12669694892324dae794ebec49d2b4f895ae432d4ae3978afaa6aa9af2b8b8d723aa2cac28d7247b2e46d3))
(br 170
(br 102
(k 6 10 0xa309f3f96211e25e36b5236bf49b2c5194e28ca524d234b853c6d6a1fca75fbac4988727e56d308f58899a3e859cd26fb)
(k 7 11 0x126eb26e99bec3ee3a2add71f13342d23708cb22ee334d233ee3a42d1747d230fe49cddd6a3156698fb246ab8e91b26eab758fb34c2bcfa48e3aab6b891a3c91aadc225c25e46ab1565192ed35cac469922254911f695abe8a48d2b2530b709231572b12249c6cfb8e90b16253c8dd6bf176759a634cb524425d26eb8d8b524421d4628c9f5abadc6146eb32c51afc1fd2e51b4d732f))
(br 176
(k 7 12 0x33455899ad576e135ceb157271d649d571f0d751d3e55851d4584a84a3b5e2ed308f2868a32cab51421d9655ad44ebac8ea8e863ad1d8fc8c71849a3c84a84d7698cd13e49d8d4f0bf8b9cd961c25c9aeb12fd562bc91a8cbf2ac2ae3e51d2f509ae9375cdc5d95a1336ba4e75a52b947562216a3cad7e19641947232dc6ba4d9afb)
(br 188
(k 7 12 0x1431579ba86a10ab2530b4bc7bc8e872d0932ad0b216b7a1a56699274cdf61471727c5faac25eb58e9ae932de6f4d0fb5b9378b8959d73797895cbe474510f58c55b5e860d33fa8cbf3346bcbcf79b8eb49e3f41)
(k 7 13 0x1410936989724d967595628ae3126ebb391b4790938455bad422aceb6b8a324c47527112c45bb35f737272334a9b8455c9e831f097a14214e32db48a10d7b4cb6521264fb2cab3ac85cb4659d70f10e759467bc8e7217655c9c55b5c5590f6597651b844fa3e428ab25e9f37bae8343)))))
(br 125
(br 91
(k 7 10 0x49c4292269ae4378b52463eab091568a2c9d3335b8c2ed565c89bc752771a8c246362455624572bf24e20e6e84a3e47491266ff1224bae512cd0910f2955d8579b48e9e49126f09449272a64fccd237f8831466112ac10958e9e4939fe6ba148fa822867956a45c73d)
(br 105
(k 7 11 0x13317e163555ca534738c9b887649274dd336b85191d5fa949bc24389552d4ea41b3499b5e8e9328a1625724e6e7185184ea8e7aa5424d7a3a7c66a7e252a5a79093344b50eb9a392b13f336b8e34f45054a49d864f0b1370fa49d556212e35d273709799d559a514930c943c87a7eb64ac9c4990e4b85512a974fcce7aff)
(br 133
(k 6 9 0x14f0d6a78ab28e1ecd27f093fc28e12668a32fd727fd1c95866d06c227c3990649bfc32546e39ec9c25271a7a4e51c41cf4da50d554f522286732868387821eceab12641a7e66d7)
(br 147
(k 7 11 0x53c2aca35c945504a3a467fd452b4314737252a29471e6a22ed4748e825506f55835d154d7f820d5643927675191f1ac935f8ab24cff66de4ba8389f51d2e5621474724d7e2ccab28c14671a3a4d9b611c67f92d54491d84a88e316651d3effb4ac271ad849dac558a358838ced26ad2462cca3b59566f3d)
(k 6 9 0x1ff3d334bf1727591d499fe571462e51d588a30ceab24d9b370a32e4eb156cd9694748ca0ccd9238ccd3fcf2871562ed624cc93668ab24d7ed7)))))
(br 143
(br 112
(k 7 9 0xbf3f8bf39d224dc4be6f1b5aacc48ce7538b95f89ba4ce759bac23ca75a89323d1b50aec1228f46d4229c50a457e21d2324d2e46c246a68f73b2c2549166899d05ce2cc9ea94a0a6e939d8879268f27a4f56f2ba9866a7b3919a9ed8646ab)
(br 91
(k 6 9 0x59ae45d89159c6c48a3626f0917e878b996c760635c3cc7448afccd9182fd1248ae4a71769595aaca091b9b8b9476462e4a7a4e28cb58ea5556e3)
(k 7 12 0x5c9c6eb518bf5990912ecd12eb96591754c8b9ce9bced565721e28ceb5f8eb73a6455a5a879cf1d19e24ca72ec2e67675a8d92122cb1963de76a33ad7e10eb1b34d70d721e1e45d473b0da879374888f51c7491bad562e4e314659977171964b91b5f866b2e6e9326e2e509474cda99378baacff431c6504bf1d737498b923675cdd0f67875acdce534a6cf50f4b4a885ccf6bab38cda9d0459b9d5727)))
(br 149
(br 170
(br 112
(k 6 10 0x1692c453b34bf0834f92a50843c8c8badcd63ac6697f290e24297f45a39cc359615168e22f67a98659a7371cf1d5167a8f0bb2c4aa39cd6ab10ab9)
(br 105
(k 7 10 0x2d44a9625fd1421c71a54858febf9da941bd2a5f9631d252718ab0feb4b8d2a23b3d4bcbf156b19bb5c1324b93e5921761449472176109fa3964fe2cccb58b343185995f1737812e8e35abd0e0d6995b8b1335561b53322eb120610b454753b8b9fd2eb9)
(k 7 11 0x11720c8786f294ab156b98bacc649ce5f8bf335570302e4d74f9571764b8c5d9c640ccd3ad0635c87334a5538a3baccd658c9156bf5c9452e453b245994a53afc9da462954e2e4cd8b9aeab38d0c6b88735d4e33466ae56635d760f31d25453afc53b346b97e6f558a7b5c3c8b51bd2b1d71adc38c254cd21962ab6b8e32acbf3346486b5fae69e4a4b905952aac55b8e770b)))
(br 158
(br 100
(k 6 9 0x34c69a9469ae450d967186b23cd7699bc6595e34d7234d43a28d338e4e2e45bb8dae851965a6161ae35c5da7090d750cfe1728338e4eeb)
(br 80
(k 6 10 0xd326e2ace352c9c34e6e558b742cd371a764de4ed721e38e4eeb2a6206b79b8b75144f90e8f26eab69c243ae6e274b89542b723a29ae724dc2dcab699b4790d339e8e1b4eb91a76c2e1)
(br 60
(k 7 11 0x34c849c269d4c29e8648cd66b9761fce15988eafda69d0d7759961f48f13ed76985696c911fc93c3ca3bad673707f34e2e878d722ed3889274746b9bc9b94f095b8cd35ce147646ab24e48dae1f5a6e3)
(k 7 12 0x156e128a75c8c58d9a2adae75c3c1fdae27c978492f2c6adc8d17a2b4c5b9568784eb85ce2dc4eb86461324e9ac9da8a97145398e12e4af479af4769da48497e1c48359909478eb1c2cb0e13adce5f92eb313e5ba8ed39b86596685d5c56d444b97e51da7695c9511c26ba137d27688cdc599719da135355835aadc72d))))
(br 176
(k 7 12 0x156bf1e4b51572716627d425f956e11c61aee34a99a2cd7eb719a979562fd6e2dc5bd1e0613723cd7a3a7c4bcd6a3addee14d5b9ac1ce9b47859512528ed1c93a3b4d28e9bd162ed319a40cb35b91d0d6478facd6987bb4cb3938ab0f747b4ccb16a3cacdc21c22fe4ea51c293d1dd6e70f72d34f2d8a11ee6b8ab669c33936835b856a385d62d63a17eb71732f16a50bde8b23)
(k 7 14 0xbf50ca11c6858b72d2d3a781c6d2b938e872d25a5a9922d4c9a98c9719230cd3dd2e5f8cd2555671cb4b515675afaa99c6c9a184bcbe6f510c92c87bad4979eed31d6488f75cb250a38d0319269cbcbf1c269a4ef737d342e4d62dd231f57e39d2334c5096a699f5ee66860a84c916e3dda6971ce919ad2b45))))
(br 158
(br 105
(k 6 8 0x2bc2c92747942a50a32cae420c955289d25572d71fe3fd3e5d8ff9c8b09e63a1e47f4cdae5507d7f9ae45d238e9174744eb244eb5d726b)
(k 7 10 0x1feb71d66b8d791c2c4193b9b8bb2de47270b99387fa06b749e6e2dd171d66bc2d27968552b453d6e93a1c75943488b78e9e45b9ae939ae46ab085a4ea3528c24e9714290b24e85a2c35ceb8e9e404793a8ccb528a35ca155a156ff3ac42ae47ba2e7f1fe5cadc4b5235cc2cd6c9))
(k 6 9 0x759fcd32dc1fcb78e9d71715b271a65b93b35ceb8b8b734dfe0d749956eb93a5416592116ff35c51bae8646d6e4ecb909f8dabc65916ff35da72f1ae22dfe2e4d7196ff3f8ff9386ba7da6f7))))))))
(br 146
(br 132
(br 105
(br 123
(k 6 12 0xa31ac6592b2561e676ef4f90b48d3b51a3c438a3a57292b8a52169da4627c57a3a4487478ef51c9192395d14e632dfea1049d1cbb5084a87547cdcff4fb5c95a5e4bd47739fe51e46b3)
(k 7 10 0x14665234d720e9ca8e6ba84359de79879aadae35dfe28c9328449b5e522fc6b10e39a844facc24cda3fb5e8eb112b9e8ff41d1b3f8a1254579662cd6285a289f2cc7fa85291e67fcf522bb1424f54747896a1c3b8d75765893a4448d1d7e4f441cbc58cc42455e559ac5ca4696d1daf0b))
(br 115
(k 6 11 0x166f307ba52a314a7faac53bac7b9923ddfecba19fc359462da36287293de063dc53967477991f1fea775a3446d4e7badc48c8fbacf35389cb2c28e8ef35889112347bcdeee1)
(br 100
(k 6 10 0x95a74fe519279bbcc3feca21d2712275bbd3a3fc95a4eef9eaec1fc9155996245765181973749bbdd71f1463ce4e40cf328d6ecf055da67a2ac832fd3a9188f0a3a76ce832bc5c9564eb5e970b)
(br 95
(k 7 10 0x50ca12cc831d71d216d70b33adc277a16255aeaf10642de6a31233ae3a3acb3252ab958eb6b8f728e57dee8d3bde62acf328e8328e2ae46d785a74469de40d264bcb751c4996f371c3238f85bc8c3d8d6f37b8932dc5bbcc49b5d47286a3c8e1691)
(k 7 12 0x12b10342cf351a3c1470b3990e9d1964f8eb7f9e627af393858acc48bcceb1d6a3468a3778f71e6a3708b33cca35bcdc93a3e35cb71af271af57858819e6b10ff58ca409577bae771f9baac3d90e4f9431af4b558ab5b9290da51ac442cf72ed221b52951a85c223c9d17659946b10ab2ccbb28d63291d71f1ae14e5da765e1b56247d470b1e6245455d9664a49d51bdd1b23)))))
(br 90
(br 127
(k 7 12 0xeb51d0b1d6659195d8bb32c69a4c98aaaa18a155543b4a0e172f156156599264648d53c6e52465764e42768b19718a5237190a521e732385ba46991b5988cd1449d1c8da459638c59b4ca2c8d76f71c6698e323633a9c4ccce384f28d95e8f55869ce48e8d3a3c6c4e4ce87658919a7071a6cb38d76b1)
(br 112
(k 6 9 0x2ccbb47bdc519a62468f5dac434d7e24d662ec5da8c5dac6732911b246f7598b128ef769891ac5570705dac65a15eb19c8a99e49129491ac556147ae8af27c91a3e72b18d8589d2a5ce6530b)
(br 117
(k 6 9 0x47c7188faac99a3e9d88c9c2ae3e47c55946e38bbbc4e52746d235394b2ad1b77857cbc91ba5c620d7f0b)
(br 87
(k 6 11 0x276cf81a3633cab71838e6e7bc0cc71911f559c6b715627cab71bbc41d172fc83a4e5223a6b5890771b4c2fd26718e32388f698a5a3ce91a71b38e4f0b)
(k 7 12 0x8fa5e2ac5d9569d4a97e51c8dbdc7bb8c0bf8f9ef1b38d270717e2fe3671c2e4e912364a4e347cf71ef1b8188ba36e35b85fa2e83ca445d46e317e47bdda638c65bddde0b37bbcc2cc8f7bb4cab1ef1b0b32aca38bb8e4e17e51e972d29674ce46588f51847d2d5623da6236f35fcec749465f8bf8d84ea8ce971c9e16a5)))))
(br 96
(br 105
(k 6 11 0x4a8d61ad661de598b37b9c7171c70b93a442ce5e32c48acdeeff20e4e8a113da3a3e1623dc638d2a196a11968f7ba943dc85a527faed4212ae3528ff2167fbdd3e122bb25483a16f70ff599ad3ad7)
(br 115
(k 5 6 0x29ccf14eab122538af256ff7bacc166f77fb2ceb)
(k 7 10 0x1d623daebb2cc3acff5da7c3ac35b5d7659a741ef457f865a7cad176719eeb348856aec48acdae17681a16216e971abc275c6d741c64598cb529031eeb32664cd2d858b791aedae24432def450f765cdc5986f2dd77237f84ea369bc9c5dbbc29e470b75a8449caf3ac75cf4f241d1724f1920f330ef75c7c83a523ae3e4e6174b24e759032ba4b55b0b25aef52cf50e11aff21677bac8da1677a95d2ab)))
(br 150
(br 78
(k 7 10 0x28c47966d3266ef2ae51c9c325478c9a6325df4517655a6609f2ae173398b5c35c41956e31312adc71193871a3f594c441a7a71c45de59cbf85bac23451b25c60fe8d256e7599d620c51b2451afe1642c3dd672b146c922e85b5da6b90e21c71741d1b938ab77883a2ea320f331666bbdda628c47a626bb4c41946ab083518f335c8375afe16a5)
(k 7 10 0x2c45d9c68fa548595627a99aad760ad55a55c64c562d71563bd7628c5193e8d1deab718779aeab38e16eb14628c5895e4fc6c439ae91aae16e128a3acacb5dc6192a35c91b146b905cc2ee249c6bb4eb2e330870a7c759ce69abc34deea5448bb32cb935c28d7270b9c2e4d69896638cb96bb4d6285))
(br 156
(br 78
(k 7 11 0x91acc5596643922ff20651e0e8bb5c4699222eab0a381b254a45dae1ceb323a8daadff431fe559071e671c5c74c6d9273c9c5d9564395e28cbb11f38d9291aae2eef14a09f6bd2d92156d715755bfe470b1170c94794b59c75221473123cb35294728e4acd71712339e0e49e168f20e8bacd5e176858e335cf4f707f59ac5fe12335843c8e8f07071529230b0952966b48c5daed3)
(k 7 13 0x38c559c70711740d571f0bb24e5b9dee342d5613e47d5689648f369a5438e0e858778d673abc49a2e85b4e52a303262ebb33c648d769c2d1e2ed1f23e77a0e24c6b6bc2d574b19269a061deab17671c8c57eea57b245d9c6d38b871a3e7fc8c6bb4e173d1fe35c70a3cff1ff375088fa8cb332dce1de65a84b309f6bc2c85c1da6f7))
(br 78
(br 105
(k 7 10 0x28cbf1e6f70c93cd72579ac166b946859ac458b8cf7398b1176f72667ba8cb3810b22fc3de2eb35c85120e8ba3659578c920e59aedff691de35929478a52bd66490c645cbe358494c45d9ee5fa3cde1ade623c5dbdca3294b291)
(k 7 11 0x2fde67187bc8d66b91627b9222ed0eff0e78d81ace6e746e064a42fe531b17e73bde2f431334f55651d7e1d63a5c7111c71746d922cc7bc5dcf27107488ab528ab3255e2471775bbc2ccab0832c8e2bb1c638d5612347964495da1dfe17ef338c47864c0cd6a3083519eeb35c88f2cc590bb1fe91caed2711925597e49578a11768f2cc5196452d0e1bca17b8ab2ccf35f9d4798ab1c94338a552319))
(k 7 10 0x32c51a96ab206bf1de83b4c8c859b4e2e83a36bb11b6490346dce4fcaf46e32cf041cf63215f594f55640d1b6490740c9ea5e559ac9528da6e31e6519965992316717698cb40cb33cc47967415f86b28c83acd1a28c5fabc3aace321671b0bb4accb8b9cc918de32d4a8f166464d365bfd42f7)))))))
(br 142
(br 90
(br 74
(k 7 11 0x3adff2b3ec2bda61cd961f74b10f778937dbac9588324df6ff5dd1c2acb11febb1fea79589d126b143dde52cf31fe5baecb17dccc5d9962ec7fb2e562eccb8387fc648d9feb77db3c45c91bfe56065957439cbfe6e24f612cf3983a321e74d305f6e31822334d3065a1d62adc71743ea226e9192347d86731f)
(br 119
(k 6 8 0x9f1d67da4c3ad4623d62bb13a668bb275463cc478fa9f26e7da4d63331f6759766589323c9d518eb4e43ea8d571f13e3ad463ad62e3)
(br 83
(k 6 9 0x23e69a8a3446d9a8909260870c1e736d1627591f52879275c24cd29545074645b95649c7d9a6508924899a368fb34c2162ffa895d545113c98355)
(k 7 13 0x83aec4bdf695b3c818bf34e0e958a310349afcb17dca458851c5c959f6b797b8c6994624ccd2fe523fc3b9d67da4c479117dccc4797f47588f32ccb128d9e3cc79966ab3eceb8f834d26b10eb9ca8dc7371463fc93306525d89d23d2f28d9e15ec128dc6831222fccd2a2a31263fd56b1468669828d24632244bb38c49ac5a6cb))))
(br 82
(k 7 12 0x11f1cf4351843ceb8fd457e9d2569b8ef34e522c2ae96f395463ecd0a738c3acab538b771ba58234cef1565b9de2aea31f087bad033f9035b9de32ceb2a2ab8fa9d9b551de518ab156ef146fb0a349cd37d8bf335de9394865b347792e5f87f1c4ef55a4c3acaba18eb17e51becab939de9d8f8a195669a8dc72d14e0e269a8dc60fb69b8d1f23ebf24e77ba53ac9)
(br 74
(br 102
(k 6 9 0x4acd73bcfb0fb699df2d0ab3ee8b1919628b2343d19818919cf0343cff758eb236cb13a3a4d73caae66a703ecde9d518a7658bf146fb499231d6489bc5ba9c9994675a4d571f)
(br 96
(k 6 13 0x32cde759fe498eb4f96e3ed5ecf1f643cfb34d1e3ee36464d328a556662674ba8bedfebb1194b8f332ceb73a9c759ae176918ca748c879aec464deaf28a1bd5eb77d86badda6e3)
(br 132
(k 7 11 0xd30b7a1bec17f2b4ddd67d9a61a707122418e6919a72b1fe3fecaa2bed774717e698399d6bb275924dc55976658ab275d70f7787fa5e93aedf73d1965d851b2ceb9b9723ec518fb49bacbb4e8b1bbce149d2d0552759296d947594648dd5571f)
(br 78
(k 7 10 0x1ff2b21f1f3ec2a8e33f9a6c9207190ef918ff17655b5e1e2662ae1ed7698e31de8fa44719a6d764ce450cef758d338cfb5c9220d6458f6579245dd51579c438a463345111248c2233451118cccc7da8d5e1a6799c67f1234ccd355c3dae26e8fc9c1c4e7431c68fbbdd72d)
(k 6 8 0x28c2bd12ab13775b3c266d73ad568daec5186f47dd6e31c68f8cf13737b8d1f648cf38c779f63ed9e1f69b9bdc6c91c628caf67c668a91)))))
(br 162
(br 50
(k 7 11 0xbb7da7ca72fca3069de60e9ba56b117226eeb1678c89f7dae5460b35ccac2ae46ef11e51c46b8d6737465623ac37927295f8eb126998bba3b85d29d089538958a37d8e944633334e8ab34c3845192ed3a3c1cef46562cd)
(br 58
(k 7 13 0x12b1824ebecb1122bf3344e91e3599a206919fe719f61f70f77a74e23be221c67d9ad833d17e1968d3a5821c246883aad62a766d5414f033ecff358af5fa2274824a74b166834cfb4eb3582156f30fb38e4e6f30432cb349b3449afd2319)
(k 6 11 0xab28c990ab779469113228d22cf02ac9f3bccb8ccf47da6eaa9921bcf38ca8d22e305591eef46ac45f841ba4bf8c92338c5fcdc7dbbc20dc65f88f10f38982b33a66e77c667a9d)))
(k 7 11 0x43d0921ecd087a74e33fd0643d4e3347fce66e790569e4e960c64266a227c7096eab448e31c470cdd620e399c644f9568d156d31fe679c69b906539e487ba58211fa8a9c43d1b257331271f53a24a68e13bcd3248a30fba8a3c7da4ce2b1055ccd261a69f07fccd1e38aad624cc75a671b11b030b18d9830f539d59b55)))))
(br 150
(br 90
(br 112
(k 7 9 0x25717097ba4855dc64558ab4e895a3d770f23e7b88cbcd3921e4fba53a103558ab79a3cbf58cdc8b8e94e8428a1275d30f45d7624c51e9a42bed2b85a0c87a162ed0b30820e16a32ac4790b41aed3aef)
(br 117
(k 6 10 0x41cad1f065ac51f74c3c718418e92cdc7179bd7c2eccf47e1f4311a4a498b8d063ed1f38d2a33e6f27064b8e3f0b10f13a55c5d7624d1b2ae3e10a9f2ac4ea8dc610eab27451b8e16ef)
(br 102
(k 6 8 0x3bd963cd271f10741877a4e3620d570b097659662cd3e79bdc698889f5561f6a31394451eab1f6d39b9110fa46a3ca324d96b1)
(k 7 10 0x2accb47d0b1394e90b38cc2a30cb20e16bf04de2ee36992b85855c2ce33dddf3b2567d9c642c51b8d0647ce32fcf79b8f738ddf270b34f99227dc64acfb38da64acfb8582fd270b38dde3ec589c6d30b13e90a1a52b1909f71bbe8a126719561d31b9b885b8d0638dde7d1a6559c620e85b8d0646cfb4fa564eaf))))
(br 82
(br 78
(br 158
(k 7 11 0x1273848ba1ed30896997e55c2c43e4e7091743da737071b2546598b335da634d7eb910b2e8fb4491743c7db4c7d9c62ad3395c2cb2831c643cf613e79c3d117d8fb43cc935c890b2837582ca0cbf85956ef23e7d8a3878a32cc51bed06216832168f2cc93a2228e1efb698cd55885a3ef311e2acb33f9072b21655c3d7e71)
(br 182
(k 6 10 0x87bec6997e2469dc3c69ce547071174391751b8c1a659c5e5634e0ef71f66b8c920cab12641afe86334bf0871dc83186224ca8e623dc41afe570b)
(k 7 9 0x55c7d071925590f6997f3707f3dd6643cc95197eb913230912ef107699561d71f5f9c48595645d0f9b90f21e51c2df621f4114311f5b51ce60e1570f3aca38f83ae3f431f63ee8f271f695a0ed3bc8d3216ab21699b342ae16bf0e342e2220e724ca8e6265)))
(br 113
(k 6 9 0xa349d0b2163bd0b659271070b51b244bd0e2630b263175192b41dee28e98a4e6bc2c649064f9af179eb4c498d73ad062dcd34a84187156aac6bb4d0ec1)
(k 7 11 0x21465966cd22e2fe0e3ad032134349c5f99ae13be3e93146304859e86123ec1335568d877a0c51ab4d794841d46c92528320ed319abf1465f88366aacfe3ec7f2bc5ca36850bf8db35130b1a642cbf23d2a28cb334d727790b256d36586f25cef2b469a0e46ccb8fe145c9de658cb738cb64884bbda73d42865b9c6b9e6bf07395b4d9af7)))
(br 74
(br 78
(k 7 11 0x49d0b1e6445f685bbc42d5643d768721620c8fbcc9f518f320e43cf37dc2d1f55b347d9c65f824b250f6983dc3c3da16c9216445f69f51ae44acab3ed0b418e910951a8afb4f869d1576af01ada7171565ca630b9991717f0b3f848cf634d0ebb216779a638aae1ed709f35e2e47e1e13e4385d3987338c3e864ace30d72b9070f4464e3248335d312631f8588fc3c38d3e4991f55c5c9ea630b445deeb)
(br 102
(k 5 9 0x1e63cd5693069b5c835b93e2bc77a0e9f8d8f3262d755c2c7995e34d3ef7)
(br 132
(k 7 9 0x12734c759f61cc7d9aeb969d1c9e87d917779ce8a1df0f2b51155aec659565d851ae4ab75a4e3eceb77c7c9e8cb34d721decb3ccd39b8854468af727a5890f55cbaa7b53558a31067f2146b9064f985730b)
(br 96
(k 5 7 0x9f22e71aec5d9c6d71f642cfb3ad9e236a2bed761455bbedc6af)
(k 7 11 0x4dd1b38c699c67d8d35dd147790f45e6e22465ac636325c6eb11716f0f9b90b32485a2ed371b5c32cd34b885a0cd3578631854628c6bb4c67bec28d9241b8d6eb92167195a5d8e355c7da1671a8e4e2ed3721e85856a633324620d6f0f5daac8589eadb0baba663fb8dae1468bb3c858ef35d76ab04f95ecf42ea247caf44c6c19237a8c57cef9ea7cab8b93d47e1688b8dd679)))))
(br 66
(br 170
(br 92
(k 6 10 0x10b1a643df6b7448b767845d0b6bb4c6b8e78c891867a3c3da6b358a6421d9e03fc3d19378c6b334d62971926990b1968f9f70f5888ba1683325c6a3)
(k 7 13 0x16645d96b10bb42cfb2163868b5b11742d0f70b2d628f0af448eb67879996759c269c5c69c44a18d7698a370c3d633726e778b1a2885a2487ac59a216b175c6c20e7da0cefa290b3bdd628c85a0d9a2ecaf10342cfb49ab41271965a6e2ed0f42dde2ec5dc3d0b7da8dc3291194194528da61179b9069327dae50c4f946ef42dd6e3))
(br 162
(br 158
(k 6 10 0xfb3cd09166464d37185db4df677c442ecf3598b965859c9cb71724eb4e5628ceb7185dabc5da8c47a629f77c5c56ceb3bcfb519662cc39d464fb2d623eccb2e59e21c20d3a77bad770f)
(k 7 14 0x84a1e0b77d9df0fa18cf38ccd3dcb19b82470f51ae4589eecd8380f733566d32de571728633cb7958bb33d472ddf70f24e45c7bc8da707bc86690ed338c9396ecf0833bd4674aec939c269ac6622c4719ee58ae42cc59a7d3a58b363265087d0c13eeb41973272dd9e19274a7c3796e4f9e6a37182cd2e4fcacf315ec97b85193f434643cd46498e321ecb4fb4d627d))
(br 178
(k 7 12 0x2dc32d2ee11729389d13a34d627b8c951ae44e93ee391c1c659de1d691a5ca35cc24274bb38e764dc4fb8dae24ca323ccb2745dca5c238c58b9cb75cc649e9464f466ccc93a4638e8e1c5262e56ea37d8b92bc5da749f13e79a8da6172f71c61c6b71ed72a364c2c5889723e37a46a319ab79484fac4cf9b8e119a709c47499a334d79ea0c3ed0b3ad463a576ef13e67cdd3b0f)
(br 158
(k 6 9 0x1cc2b4a377c248483be8e1f74787c26528f071216833bd9a9d0d798b8c47e12888b31cecb2dccf87883146c91c66bb4e16b9)
(k 7 13 0x22470ca494a3ce31c2384e224cc977a746b84e962a387ae47789f7084f94751a9f072360b328d729d1965cac61f4321e2ed41759471fc292938c878d34b8a1a3f0f5189728d6eb9bc8e138c830cd38d3e2eca34ebbc47ccf2c52e51ae662650e3ad99628d721f66f2dce10cb8f8a3a1c2652ad)))))
(br 162
(k 7 14 0x2ee7a58c442e4308e2af11b43dd2ebb690f1179595e9914748e1ee91a63ac41aeddf119ea740e987a0e4e43e862fc87ba6562fce99b93143d1121ee97788c8bb87ba5c21c67bcad0f0d698887a1ca32fdf620eb121e4b59d1c95c8c5f96628df6878b31defb4fc457213ae96084c5df4d0ef43b047bc46120e987887a8cab256839de9f1def399a744e9e62cd073bd3ef71074669a4ace234d1988ac59a65)
(k 6 12 0xcf2ece318471933510b721f0b98a2438e3232ca385ac419f4724e6e7189bc3d1ba19de3bce385bac42d1f448ab4dd62e107d75b044989f4489ba7ca6a729711aa311934e2e32cfb85a4d62cd))))))
(br 162
(br 140
(k 7 11 0x23681a44164ea0ab41964ca3ec419477da8c73a464988f4fb4c1647141aae669d032d3e95218a8a3427d6621c91a0d569d2c88dacc87a564ad07032068da1e21e8d4f5fecb42a9c1671113e85a38b332c99a7ca3a672b19613e59a15a70fb48b332c8da7c919ff2ba8ac4698915999607b478d6d320620e6b1ee462e449cde36b30939b88f24e66cba38bf1fecb13e5bb4c1c4ae57ace56f7)
(k 7 12 0xd34cc14f2383c6c4c90a2acd32d5631715613b2346c8553869d1d630f286778b73fc2dd4ee7958cb2fc98893aab4c659663bc43b2c6b2cda62ccb155cae2e0b23a96a42a9c246a728dd6659a6ef11b708a732dde69cae1e0cb8db9c6591b55c3c28e867ba62748ef29eab230b5b68c14e50f4ad794c4ca146cbaab4e0f290b36981f531275a7071a6fb9988d9e81ec6b69c1def11))
(br 82
(k 6 9 0x45d0f0ff699570b17e558e7196bf2564a5aed32ae2e0d769ca4ab8583393a2ad82225a72987a2341)
(br 74
(k 6 9 0x5baac4e957172465c9392dd2355c2c5ba730f0d33ee4e8f86f2dcff87c242acfb5b8a5afd230ab8fc3c87a12fb85c443ee4e27e6687aab19)
(k 7 14 0x10b43c699f61e4ff87c24539561a6938b869bfc919feab8589f0ff85aac3c982a78793348d29092b921eff8cd5434e2e2567db4e162aab90c1aa9a6106eb32cd31663bcd3659bcff16653adeeb298792b2dc41c2c8596efb256d388877a56d3146fb1fe4e8f229d1b0f84881a9c81a4c28e1640d4eb914e2c4a787bfe3285))))))))
(br 132
(br 146
(br 117
(br 115
(k 7 13 0xbf2ccb3b3c1065fcbd13b391320d428f8cf9a8519571f2d251d29508f2a7a19fc5f96628c4eace3e51c5c93b3510aff4a51f53841a8c9aa9d9e8d11f1ac28d533fa84b38a8651468d1478fa14409372ae8e4f5fe7953b8408e9929d3ba8e3e14689a84a3d9ca986b94851d4e1e54e8e474b4cf5ff431463b8a3b3c7d4e47445d1d7f0b)
(br 145
(k 7 13 0x33c4dd465f8ab8f97628d9e1e441a3a9d4d47fd0d4e8d0ab9de2650c06921ea679a1ba513539475f85091aa71d2ab1563993a3a68e2765e9f2fdaf0b0af44976194559e4a108532879559fe8d53b843fd0e3b81ad3aaf6b87b146731ae43a757e12a4293abf13a7f9e43fcd2274f6a12354ec5)
(br 135
(br 133
(k 6 10 0x8755946ef087a5a861568b28c83a3afcaba96a9879284f328c83a3851ce71b0f25590e284409e4e621d47531563a506284b49e4e6ffa1a9c5584d5574339906d7)
(k 7 11 0x222bb1665d894b854eab04facca9ac64fbbe221533ca9c9f70d1c129709dcd75d98b2f03c9dd8a5d862cf53726b4351c7091a21d8b5353bfc3c94251d1a28ea75d8a326ea3acc4d66e0ae73a3afc0f2692366aa3a9d8af31961950620d421fe8329d1a20c8d09f41cc66a14246a9d8acf))
(k 7 11 0x4bcab14762bcc8e9e62adae1de83a3c2c1dd4650849abc67a5285a8d021af0b5c91f1af0b5582ac9f77c44839af1d0ee6bbcc3b8ab27daf0b4eb24a3a2a315e6204ab7081dd926b9069d1aeb91ae5cafc8f877aa69d6baae172d077c7d3a62820ca72ce8e9322a53a3eab7099e2cc70a4cc924274aadfe384cf14e5182ea7415d4eada8e735fb15e737))))
(br 121
(br 103
(k 6 10 0x116a71065985391e8b10f4ea0cba13a831ce8f51a94216e710b4eb254e7311a06746a9d0a262a723c46acd3ab91ce24cee226b728d061cea34784ec64165268d06b7fa8446b9d6691)
(br 98
(br 78
(k 6 9 0xdaa312644afc0f719418773dd1a5facc7794e14f235188d4757e731921070b5fa94236464f97ed7)
(k 7 10 0xb335c4f97e59a442ed42649a623aa3a4d7e4916628e4648c9628d4a0f6bb2cc91a8c5196651cf71b54abf488539b44fa45ae8f19269852cad7e3de4648c6bb4d0f16ea3afe362c4a329cf71461ed1d52afe8a4f4b12fc9ecec4f4f7b4cac5894e1ed3e51d6e6e7309ea0d6e539a643c8c9ee3ca45661ee3cacd76ff))
(br 123
(k 7 9 0x274b91467712b69a3c1b6461472350836c8ca573a9c9187b69b5c478469633b42d262466b42d4614a58a3cf6bf1464e9224dc7fcbd47368a308bb7a86a79182d88b91bfc3d95b2bcdd4224491a568f14736cdc35a757e1726b1c27b12270a2dceb3)
(br 133
(k 7 11 0x43ce734c2e4a3b5d3abf28eab14e2fe8e15658afc97b4d2d6b85ccbc69a1e73d3d47989ec49d5614ea396eb916e915f8bf6982aecab751dce2b6a72fcef87a2420e1e28d921164ea9dce6983693aa73bd5629eab12644a3c418e747a757ea5)
(k 7 11 0x2acc96ba745fa148797e7394289156708a31e4853489d1e4855cacc5597e385ce64942a517e4dca722249b5cf634cab448ab0ab66a4d111561a6321a61eff598ab19a51a3cd70a12ae9a9894528c469b646a70d35c91b27f2b3987f6bafc6b9232ad0f66822cdb190da8d5c87f28c459b5c2b3a3ac47790f48ce1538234a13b96f130e187a9c55a8eef44853c650f23291b841ff278c87787a4566bb)))))
(br 119
(k 7 10 0x2069d2073f41ca520643d7613e51a9464a1d9647c9ea528acac326528ac0d562768708ea9676930bba3847cedee8aa7c454b1508af21d12ab69c441632945556244a3534894557647c8fa950745596e10b721cd75594354c419975728cabaae5a274a325ea3c54418e955b06322ac529cca18cd0da876084eaad4a830654b56952a8e1f0b)
(br 123
(br 105
(k 7 12 0x17e95c8c35d3e1ae9f708b373cdc2cc7346859a94a3329472fce724c65a1c89a162fe769595c85a46959cd43290bb27c4ad3ee19d88727e4648c65cedce4446ba4c95a946ba572985a3c35e1628cb373ae40c14fc2d236b8a16592f48d66ff)
(br 115
(k 6 8 0xa711ead0ee2e53e4ed5a276ad8189f2b54785a8c16f4b4d6262b7192dc3fd16e10c670abe46b3146a19664ed0b4d672cb)
(k 7 11 0x1352876559a06ff08f6099f0b02747362d143ba45762ec3996c274ff62a44539b5660e66b29c39accada3d47230d74de222cd1370895acc348e649b2c4ad9681c65fe17665926ff13b2d85824473469c25bacc1ce8a23c7348aec439763850b48a8e46a11c2122b328e4614649a4449b5e16bf)))
(br 127
(br 115
(k 6 9 0x14e2528ea9e06ab16216253a3453ade06b304facd62d321e5281cd3b4359923167439481fda73b48c15c7f698c970d4e2acb0a1aad4e11e4ed3ed348c9cd4c2d82950a9f4196939d0d970b)
(k 7 13 0x4ac9150b2c65976c902adae41c2ccb8a8cb83820d8a91176629e4cd08f3c8dab159c64558cb52c3c5d88d558b314e6baee5e43d9b231564f48a94b672cea165a0e48dae1e46baec4693eb159b4c658b155885b04429625d87320d8ab312b59b3e322744e996cf19655c2c56e8abb918539ae4ad070b15b30523539aebb25620e169181dd3f0b29e86cb06935d6224e6935d761a493a959e4acbb62ace1ee9))
(k 7 11 0x47429d239c86b0febf29d931513a2ccae2cc64afc97aaea5b4cd61568326e8f2fc5f9a7073f9433248d0c939add4f2908d11eb3c654615a565231959b3c528c914b435388b20d1d5fc2c29ee748d2b1264197e91b5e16e9))))))
(br 138
(br 117
(br 100
(k 7 11 0xbb4a97f2b2a6a1c1c5fcdc73c4c2fca354e0e6b88bcac73c7ea22acffa19fc89c2c4ac4ea6f1309b434f50628cbf12695cf44ea7b135090713b1317e55c7d2ae11465f8d72fe6e28427aa2d7e5e6b898bf26ea34a8859cc45e6e4bd0a9d3fd06c5)
(br 150
(k 6 10 0x25639e2619e2ace73fab66f3515789c2c898e61179bd853ac517e2fccb8f8832ec9f89b844bc56d4658d2624ea7174b97e27a7d1119e9255625e4bd4628ea717087a1c2d42ef)
(k 7 11 0xef315f60ff3173ac4629cf2f246859cebf11d779ae47d1391838657235f8ff3bcc57d87dcd4e1739447091f35dde5f8c52fc29cab2fdc31f44e461379ebfc9b93d7fb14a9a8eef7d8a99377da273542c4e6265453d8fb85ce7911373873c4e1651c51cddde4dd8a5852b44c14f398fa26e70fe49a8e95a9a2ac89a5e58a5ca39ccddc2a1)))
(br 125
(br 81
(k 7 11 0x27c4fd345ba4e24e6f1d0b76493b16e49cde3a1064a8933dcfa1eeef3995b3ccdd234fc449f9672a33f5c9271065c9df470f791a5b3fb09271934f02850687b39ef3f94c2c949454a4d6252ad5892910626a512fd928514785d853ae7)
(br 72
(k 6 9 0x1cef712673afc2dd0ba694d2e8b316e85b3d5a790c57f94d858cb3bc5d9af1329a73afe52a109f7f891d36161ee89cd5cf190838589ec2d29ba841abc9f428954f47fc6441ade9ac9)
(k 7 12 0x44a7c6ba4c88a544f59249d37172f7958ff6ba2c7f92b5b9de444ff62a5c2e84abdc5d9436bc2cffa68e75693b0b76bcde22790cf2ed625f8ff42dae444cf13f0b95a148590b3fdaecd10ba69294f58a4fd4714785cc44667e9bd3424cb7216ab88a3b3dbd9b47f9ce88834d4264c467a48c64b9e262dcb08bb53593231425d88f255924fc44e77b83db251d39d7f45)))
(br 119
(k 7 12 0x88c0c8ea2e13e1edc32f0e71750b2c1ce2e45e361631181aac5d881cbd176592b40d5613e49b2cbb0da3fa0ca312651afc4fd4351d7e51e7aab85cb48da5e2ec9328c48afc5fa7a51aac8385c64142b108f2266ea39af3d5593d27b2b4f8d7256879794d28b5f4ac2636995d4e2ed3)
(br 123
(br 140
(k 6 10 0x4ad2f26e81b9c2749f1ed669585389d89d14679cf372e5162cca723d77231168188b6997650d96ff19629ccb7f8a32fc51b4d730b)
(k 7 12 0xd31a6e70479b4a369847b157723064b860669c1c11e5fc2d969b9570c953aec50ace461729b9fc2e95a4dc954a6c36905093e4d255c25a62f4569cac509920c9a993b3b1765099329708bb28cabb24d32fe162a6adce429c6b648d3384f685de434ca185d845d835b25469d192599a6b9918a13241acb39c8a70d3a29ad92811929ca75cf13))
(k 7 9 0xd325e25f4d197391a92f938c935c368cb2cd234d21681ce67b191a648d664f59607f386a6cb34e0e2fc91a9c2ce8e51d3b53cdc538954dda64a453ce5c3071061aca7708d36486b29c538d6ad14ec99d8538d6c994c4e06e7)))))
(br 154
(br 123
(br 155
(k 7 11 0x1dcad116314f6c90cf39e263fccf95acc3d9162fcd72ccae22c45acc7b62bcc4f9de25cada7dae23c60a84d72ba0e3ccff2b711628ff39d66d30979ec23d462b52d59a7c4f9926ba8e93708d71926ba4ca3a5e039a5ea6d790a7e220e657922b324d9e0772754aa32cdcefb058ab4c96792b34dfe14659ab5cecb)
(br 127
(k 4 6 0x1672b12a2ecf3256b3538cf2cd9719)
(br 148
(k 7 10 0x4ac85845ed2d395a0ecb1a67d869cae2e14afb85bbc28ca7468bb35d4209aa364815546c9c285d9226ba34a2946c90cf1be0ea14e92316317176cf19222d5ae70a15d9436bc84739fc919a67d8b3739233ed7629592a3328d719ec929ea1cb4858599774f67bec6087d9175359b9caf13)
(br 162
(k 7 9 0x45d2305da5646fb22256e470700ea73a1b2e2e2ecfb2fc839f6950bba18b339cf3ada9e471907379860b4cb38b90717657a5479a9e472b051962cf91856976b18b828cfa8d79867b24f318267966ad738b31761ed46c944435963173cc28d92799829cb9d3b13)
(k 6 10 0x859e71948c42e329185999e608f71907b598b345c8ce789a4448e0e10bb4b4c5d967239582ecc951c8c6499659b9c28d922cc64942a3919ce9d8992b24691485f753)))))
(br 117
(br 98
(k 7 11 0x13148c919e72b1139c8b312e44d92af10f77a26a324642ccf87a9d0b2919e1463cab45192620d9ee91173ceb645cf3a3a14ca33cf339cdc7d9134b97e2267b24d5e24d661e667c3d2353c6c9b943538b3039cf50aa787841abc56aec488794995b4bacdf6ff12b418cf7d97e10f0f48c246af21e5e85923469647da462167321e1e7910e44d4620cef2471357b250a9d)
(br 133
(k 5 9 0x8d2fc2fcc998b5c2ea7928c8387a620ab8ea370fa1bbc6b8b39dc57b5d925f9cf13)
(br 103
(k 7 10 0x246538a394e6b4c4359729b9ff670979bba5072b12e43ece4c44e89da5aa767738e79b8e959c41c3c28c9f6589f35906e73f8831726b08329d024e8835cd9ce946c4ca390f4bcee44ece15a2b562979b841a745ca7c4dce64989141ab51afb)
(br 93
(k 6 12 0xa714e6bc4c83aac2ccd729c8314f2995a863bc97a0c7f9e6622ac899de7914e445de89a367b0f10659c5793a7789947227177792983b244bc8ed1e8a2ce7735c88a3b47a98ab94820d0f6741dfefb)
(br 88
(k 7 10 0x754b91b4317e4b94f2b17e3e9314dd6621473acd4f0f22ed70e7a18e7988bf9591b0c654ce649a54444c6b93bdf61ce6317e3fce7539cc39d5aa314e6ba4c7f9ce3fce73989724dc2b39bd1c1ce8ba553a4289d12e29ce73ed3e3fce75695477a14f211777aac56acc73a9cbf21e8bb5d1b3d)
(k 6 9 0x41cfb51a267b0b3519115fa342fd3d7d90f89b9c898d79b851c1d1364841d3770b2451a35f69317e1e48d3cc2cd1aff8784ea370f7383fe1e5597e6511332b9c73a3652a7))))))
(br 125
(br 103
(br 72
(k 6 8 0x4f49bc4d2f1725992f739196599c4667a9793713ee725e267d15b44ea639e369b82bd4c8d39e535923a4693744d8a93)
(k 7 12 0x25e2166e631fe22c74a5c792166ec515e44523438309e60d661568ad3cc92972229d26e2cc9f7393739de685898a12144f9426174d14508adc6c20ce7372e53e20c3cc7439972f34b8a53148d49c84418e64382c4e69d59841a744eae4889161f47342cdd3e22c5c9cccb10e3ca0d2f0f))
(br 133
(k 6 10 0x15b4f9572128c4e9ce1229f6b84e92251d3c73cfd5659d4712287b5ea61476739c87b5e527b0852453e22c915589544cab34c42a0d5e252a324494b4d2643c3ba8c51a0d3a2758aa5)
(br 93
(k 5 8 0x4468e91869a4695093adc8449a45ff07127107477091b44de624415eb72741dfeb3)
(br 98
(k 7 13 0x3fc7fa95071fe1e6ad9bacc48cff4b9ac5151b919e61a6977f92f146245669f1ae14a5992f3746d3f11097698ad20c9159bfc59bccaf5b0d34f8f35f8852fd0f17e915992911d0fa39c453e79cdd474720e28e8e3fdae28cb37991b3fcf219279a145294783a8d3a0a52ce8ee1166f306b93f5b4dd2e59bfd2293)
(k 6 11 0x972cc559fe5727a898c9519ec64a8ee70a3a9592384f61ccd73fd1a9326e6b8571fe6b24d2e15c935981465724d664bab44bb5d0f9484baac7334cb311120f1d9ba8e8eb1)))))
(br 121
(br 98
(k 6 10 0x489af191af1314e4a97e778952fe5629e274517e35e322cca72fe5617ea5778d789c6c14eb38cbfc28d132fd6614f136789ea7c5f946899ee22146cf1461a48d3cacd5b37)
(br 103
(k 6 9 0x1468f13a274e6a71064889d5cacc359370b39ba44b93ccac39e3628e6e39c2cdce9d1cf1b12641967374889f42c41b9d4a10648a7c35a5c27e1e4688573acd7313)
(k 7 14 0xa6a745c9ae8511b4ace6256733a8c2384879cd3a0e75b2a8b935d0a9713a2a87fc64e742acc5f9ce22c7f50992a521e35c739ba3655b041cd4e0ab9eb05de0571dd229d46e26bb2568985ca9cd7304ae29ca529e6baad061ae35d831917f13b788cb5c6bbbe370b)))
(br 119
(k 7 10 0x56d29122878bf2c652ab07b146b11929394b2c8d86bcc50725ca392f175884f8a307bada7d0b112528dc5d8ad30d78da563862615657c4451926559a7178384fb4c4ac5d82bb09143d06899264650f5185f9572d122c91065584ea0cc551c3d4a2850f32c8ca1e83041c3d0e74aad830b)
(k 7 10 0x2ec599768db1439c73abd665da36cf0cd2c4ab5992f2c64618a32cab58c8c58b4e0e34cbb2cc59b142b5673d8c8a7253072cc83b4c91a7acb0cb60c2dce123588a73046b94f2385aac4de5629c9733e46b30836790715653a0c83a8646bb10a529230855287560b9e165d820caaa167b2dd2ff))))))
(br 142
(br 98
(br 119
(k 6 11 0x25b0b16e2bc7317e4aa5c92879221cc6551bec9690b2ed933f1465d94769c1c28e2e4b61626ec928e9dbed26eb)
(k 7 11 0x5f9a615ab326ecf8cbcc538a75689d21e91a9e3e3fe0e324919e6bf0a36488fc8cf35f92459947390b320e8e8fab66eeb1464e86124479569454a824d5e79126a3a3ea31624a93a28e7351c441cc655182ba5cf2ad9bbec46d235990f5da1615e1d50f4bbfc27acf87a747fa8a9507951d6651841a5c9d67cddf641d1f3ec4ad3a27afb7fa0ca710620d5e20d4653849d1d665fcddd6e9))
(br 82
(k 6 10 0xf33acd30eb8fa570b21e94bbc778eb3be3e6786683fd35615fbbc758ab77c7c5fcae172d10b7590b21669a4ccf7d820c9385afddec9)
(br 74
(br 143
(k 7 10 0xe90cb21ebb28c48946ab34cf632d2eef0c14894625c891ce49c1c4e977233068afb1232fc42d46c939ec2192a345c25caf70c8c385f69314ee7a287328c939b85350c5fc2c81b84379f626f3b29bbd56eb)
(k 7 11 0x77aacd33ec7d97e9b8ff2ae86eb232758ef3cc46bad4f3d1f6256eb0c943dd6ef10f2458283a46256ef75bee8e21eef182fb0ff7d8ef64bae7abb11928efb3d92b4667e3a4fb919192a67fbed82444933249c89f9192d77d0dd70b))
(br 162
(br 50
(k 6 11 0x3bc3ae56839f63eddebb1de126ad1fe5d90749d0df695ca4959f62c632cf0972bcbf126a37d951073a46a32fd4e8d1625fb85d60938c9a6b111775a8ddf1f0cf8c865c7dc22ac9309375d1ddee9)
(k 7 11 0x1f6275d674aec958b77d8e98cb3c758f33ac75d1d1f58879c659f370fa33d922ec48b3e32cb1625d8b11464195669aee0e28c21ea32ad1abb275d6ef1d2709921d319409073bcf33fc444ff9e88faacff56bad1aa7166538cf7d853c8d0747cef15afb0ef7dcf4d60ab75a9c69bbd6227e67ab4c10f39c89756ac4658ef7dba63275))
(k 7 10 0x3cceb3bce90e134ccf838eb8f9f63acfb1d6a7749e455a5613d55b05f61f64e92b55c2dd220ee73ed7223ee7216275d6e95390f3edde8d1d23cd4e4f53b7789c9b467a45721072ccf258ce4c121695ba5ff19)))))
(br 150
(br 98
(br 119
(k 7 11 0x2dc8997675cec5d9d72f0a3818b71ae930a51ee8ea37d8931461ed4b2f1ee28c8f1ceb69f69883a7c8992f699ed77111764a5a60651e55e9313994a8dd71715b5189d27d1213a4f947113d8bf274223377da8d4af310f5d94658487947114e8932ec49bac52a8e530b)
(br 155
(k 7 11 0x888b370c0c5982cd3f1313ed388bdc1cd5a2dc27d61126ad59ced2f7089f06512a734f8b733e1e1cd2f6ba5c528b328cfa28d066b859a7ccf39d1e22fb1c228c87acc70a72938bbac9795b8b8f716347b888512b47ab6b21668d27c69946459ae3ed2b39ac622f3)
(k 7 11 0x9f7dc447dbcc29616889d21eca579a3c3ae163acd77990709739bee229d22e22e4ec645b97f2b798e92468bcadd648c88d1c449421a55a1ac34a8d0b291c2949d221e9714a33c9f398a343d1e229d7da0c5197633e1e1b4976b8579462252e5089724ce464a15d61ac51c8d0b21efb3cc8ba160d68735e46eb15728def3906b649767d9e71122e888b370ba53b13)))
(br 82
(br 133
(k 6 8 0x2fccb106f305cafdd71f1465f9962b44eb25d679c4c41830ab64228e931069d5194708394cf61efb15e51942648a3192935f85ba8c7f07f56a1d561567f224958899ea7506ef)
(k 7 14 0x126e11c249bec879921c2ad1a655996285d6c949bbc156659d6ef8b92f19655bbc97badc21c29d73c7c09d59946fb709e62cc73a3da634c88bed2a16efb25e73b4d72070b9d46771921ede6bf08b9e67f9387f5b89f6984f9fc9d70ace2634c88bedde32477864cf52b69c5c649a6e765bdc2cccb3ce4ecf))
(br 74
(br 133
(k 7 10 0x779f6589ec2637587a247db0477a3e1cf5389bac2ecd7899e6225de485f62c49d75d3435de61af13758c121e892262ae7aeb7796f54df7110b727df6324204c92b9069d3d8f321eef24287bed121ae9d07335caf7dd4d823bd1f13a35c39c929f5cc4dd765)
(k 7 10 0x2b2f34447d9437583ece675afcd779d1c1aeeb3eca9a8a9ebbe2254d3d0932addeeb8b85bbecef79aec1965d95975bbe2e3adcf1f13a1965dc7c64977138b8fb2b444d4669996c9738b2cad1326ed779883c9c7dadc5d9962ecd77dbbe22f7))
(br 66
(br 162
(k 7 11 0x44c47d293ddce79d0c658b1738b179c640d7137b9e621e799771320c67ae5f6b71f62c5e622ecb19212f172dc4bb9d5ab97bb4c8f8bb418ad15b1f65b847d9267b8b71a689a7d7647c5dbdc87ca5c2126d31464f926cb126eb22651aee2e28de6ef)
(br 178
(k 7 12 0xe70bb519dc28e1613f0b65851c2dde8f1e62ec3bb24f351a1e42dd621e64b9ce110f324af0b658a39932f3cc408a37d97e2bd930b778cf146879d70b41a7442ccf7d9de1d6878b751bec2dd46ef5d875c1c15e20546771f5ee0d6a32bdd71315eef64ca41465bc2d066b855d963bd0b75a74759077ba8d92b9)
(k 6 12 0x88887a7d1258a3c3ee8e28dee679ce0f675a8e16b9196758e73ae0e0a19ad465d90733cb356bdc87bae26146e742ccf2dc93146bb51ca3c3df610b64a4cbb3ac384cb41d26ad21e5da8ddf29)))
(k 7 11 0x4f9f4a133cb1274709e60bb27cfb137b846aec41a75f628cab3dc46902508a327cfabb77c4467828cfb0f5883eaac3be2270a8576444e14eba41f6a334ccb4b88d2dd6634ceb3842cd1ae7226f35882add68d5d8acc64b767ab4759e64a561899293dc89bce8639c53562f38c8e73cc24a222272956bdda63cceb3ed1f16657bdc3a5768315a48e3ecb708e90bb8bc7c88a2ef721e568c15dca5de65)))))
(br 158
(br 98
(br 127
(k 6 10 0xe6a7758eb5d875ba5670f17675b2433de65d8a720d671934c3987959911498973ad2a242e115e4e92b74927484eb13e4bc3d0b6512b878a190c4506fb)
(br 121
(k 7 11 0x93a3288cdc4de4e34c8ba23379589d99f378ca3c9797e3bc75c5d1325f3764851967277da1e33cb38c85fcae229d22e53919324fb14a59afdc21ae53cdc2dca79bb2442afc52b4c488e6fbac84699250cdc9bb4cfb43e231b)
(br 117
(k 5 8 0xa10ee41a26c91f61dec93ee762fcfb08789b265ee121e1372b93a93226a364c5c4a61f0b)
(k 7 11 0x42cbf1922271742e3269869c466ef71468590b2ee1e226bb648b124ca315b8da7c24cdaa52371769bbc568e64e84ea0d4244d92234b10aeb70939b893a7eb644d673b122518b38d9473253b2f70961142294cf64ca61628c51b2436a842559216642a7d1a1b54210a9f13e4ab2435d16a124c6c4f8a32cd1a2548350857946a533d92731261764fa3467b268a518679cc8787a7622fb))))
(k 7 12 0x89bccff216799fefb11f3ee8e79b9c559de739e63a5ff0f222859fe79851bcda628df673894a8ca78790f3ec3ee8e87b9c5cbcc32e1e32df6ffb2a149c869bde2e21eef21efb8590f1f7477384996f0b798fb25dfe43cfb88a548b9fe7990f34cfb1f6838589d2ac7da56ffb48a70da14eab41c2c3ccdae109b90f659067344841a4cdad30e7418b334c9f7b92b7f913799fd42a5))
(k 0 0 0x0)))))))
(br 116
(br 142
(br 127
(br 102
(k 7 10 0x11b558e72ad96758ab99a7411b0f8d94316683a3490a6723558a1a46ab10f59a468d658ab1e49c94387921586468d75a9c579d618291a7d960c190bed2620e75890d554a8308d16e7922cea4e53a9513a1e52a48d1aa755c2c29e428c84e94e4fbac5393ecb8789989590abdf618490921858ff552727921e4d6428d0c187c6556e3)
(br 96
(k 7 9 0x12155b8c38cfb55ccc4b95632ca1aadcf2910f12afb5d85dc3cfb6784abedc639d0f12afb859e42accf156e390832d0755c2e721f687acc38a6e65a4aab94a340ab46c2ce39c8e34a68a42ce35161f19)
(k 7 13 0x71adc5d9264b94e26e8957d545b89385a9471a4e24e162ac4f92ead29cea1f6cf0cf5baecae857c9eaae3045c8d0f3ec89d2eca4fc39aecafaac2d2a1c66794e5dc8ce7075abdc62bd9e25576fb9a8b32ec49abd8a790fb1cf29aa86749ceb0cba192b32dd7296492b256e348cfb43c719f6af8c87f1cf0b10f859e435e4a8d0cba18cb9390f52e16c9196515c685c66729d)))
(br 125
(br 102
(k 6 9 0x24c4baac91b9c28c255c2ab4e92d14a3a983333ad271f15e43c22ceb21558294ef331570f4ec2c42d4642d5e1d667243074dd56e3)
(br 96
(k 4 6 0x759d4758e342d5e9524e5b85bccd0f48616a5)
(k 7 13 0x17e51a3633e1ec549c22592ef0e30f6679cf3362a4e0f6c9779278cabc5994747e0e2ad1f1be46e1111aaa822cecb4dc9531451e22ef49d92eb0955d8af1619abad9e3adc63aca36292728a33d2b193bc24a6651b1424665a28a348c51acd8ae11c27792738488bbe8a4a98aeb4ecb45195e16ecf16ee3a2842d16cf52857b3d1b216ab1274deaa2ac9f2eea616ecf3aca9935256870757b8cf321)))
(br 131
(br 102
(k 6 8 0x39c53aac48d571f09197e73a75463aca30a59ca0c1d6432355c2c27e428ca1e25aa2a74556428d26a46a3285a5556e3)
(k 7 13 0x55c7c57b3c579d6c521e5184aa7ca1aadd6e3087accbb123459270b8d8d73ac73d1485a96520ea445234a8af9ac2d562342ca62a8d0f155a1aadd62adae579e5c7211ae1c695315d6216a30beab21ed714662abc146ab1570ba0992a59c8e70c573accab38c558cf464c573abceb123558a0aadd6e1a2a7425ce72ad5e6b885aadd639c85aad4ac1))
(k 5 7 0x832ad0f48c29ca39188327ccb13aa38784ebaca324d7ecd))))
(br 146
(br 127
(br 102
(k 7 12 0x2cceb13ecb1177188324d9675ad42353a1fc41a35c6ab129608e311b6b83ca34854fcf446ca49d59c64558a72acce2acb729d062cc4ea16ab6b8834fc8c29d0b5585599c8308385a7d96e719655894b2c94bad4e3ac94841a7e16cb2529993314a75a0e16ab4e8a72cc6594375a7c235d63c98211b114eaadc70f)
(br 90
(k 7 12 0x8342c27e562dc9f0d227e6252a0c9385b8c718f7958694a491bde36b30e359841c3d4eeb073963451ce5888f24e173139858d1485cc50e19287a9cd214e690574790e49c2d4acb13a26694c6c27e37355384a9a4544d28d718a3a0c8f2ce20e07771d69894b358588d95e8958aac8789d24cda2173111b879a5122363b23667918509a49f24d6624e70c3dd6bb)
(br 96
(k 6 9 0x9f0a3b2e6e13ecb2cc34aee46a113e267238586946aaca98ab858692745389f659665da16ca42c37a846596655a36530f0a755895bdd6606959bdc558694fc2d96e7)
(k 7 11 0x73a9ca528439dee8589f2adc6262599d70f5d95e791662a6a38873c91aa714a5994775a7e1e32c53acdce17671a7d928510f679231070f75875a1632cbb3c90b55c3c5599e4390f2f87f42e7275b266242c32bac27e16cb08387aac4cd0b55b9c459965587720ccb75a72c9528658bb27dd6508b155c3c65862c3d66e71d638ccb2aceb3f8bb3ad8ac90ab588b373c668a9d))))
(br 129
(br 107
(k 6 10 0x126588a79196f1116658894d2ceb498932ddc7170b5399163252619a60ca50643dc65786096b2938d6e09d52a4d7f0b)
(br 102
(k 6 10 0x3aeae97c2c719ce85cac53917156e74e855c5dc61065094653ca453aac4a94653b8c4a541528eb888ebaea76170f)
(k 7 12 0x1931739c8d8c942d0a42c8ba16ab216bf0fe62a16e717e2248353946c94e8b715687c2c538a75bb9d822367f39c71adc88bbc4794e5f8c1276630b5aa9442ce79591709da2b9d0b418a728a9d22442d6a3bd3aa564abc156ef4e98a15764ca62238c46a7413a71b2546c58b843c8355bbc6494328e1ee309d41afc2d6ae47e722868723e5787a9e16eb)))
(k 7 9 0x9894a9d2622629d75c3c988eb35c49a96d31b23291a3635c5592941bae1ec12524a4659469d87839a9c1cdd69f24e36cd09d6b8eb708539271b143292759b391961c2bb919c645c67a2ea122eb51022eca34e9c7232561669d4fb9e261ae2fd4a246b57086ba4d9b2914a5d8a549c6e16f7)))
(br 150
(br 136
(br 123
(k 6 8 0x2cce3166fb04793ae15aaec5153a7185713ee33e9030ae3153b13578ef0c54ec4dc2c923671a6a2ed2a2ed6ad7)
(br 125
(k 6 11 0x2dc2de5e9585153ac533ce34f8b75dabc6792f14747719621c7475d90f16d4ed1c4faeddeeb3344bd2b43c499574727d3a15650a5e4fd1cb75d851d4651d3e851665d84bd6d474fa758ae1)
(k 7 10 0x6b99ab315623cab6baec275926b88127577130ab77962998931271726a77aae52eb0d7558c5a08d71d6a12ad6221443e8e8b963191ae0f347758793e99b353153ee30af3250a1c2835a91915e555d6ef1de9ba26e1095a0c55b2dc3334e895bad1916ad758865bacd7464b7718235461069d59b844bc7b4183da149d64abd8b03)))
(br 140
(k 7 11 0x10e62983132521ae28d3f3b046ad5aeab7192938dee3146ba346bac6071719e5898a28d3a2cc13aa389c1c28d3a5898b0318a67a5e2b65228ac51e66afb5788190f94a759ae70b38b8162972ce534716227d8a4eb9c2d56262cec2d6522ecb34ecbdf60b394a4c25cb3558d79d8b38b8b373a7432d0a28cab35d6ab10835189d59b1606e1)
(k 7 10 0x1768b9c27395c569766b99491b8c21e5dca626738c52ec2dd8a5dc3dc2fb075a349d9c655adc5792938dd6c58b857b15ce1662b546f710a5aa4c20d5e599374a546c570c0c758e7a18e31c71739c8b8af679cf299a85db8c7d1ceaf3ad8b07)))
(br 154
(br 144
(br 127
(br 93
(k 5 8 0xfa41a846090b1924e2164f9f46983883abc83a7d0afb0be21c9327e0e24d66b5)
(k 7 12 0x2350b55c1ccb156e30e353899c1ce35591939d6614eab156e3236b3a39d4758cf7d8af7187594aa727eab12652abe1638c5595f0b21671c644fe16a5c4e7211aab32ceb073a954e57c2e8e831d67191912e45c8d662cc348cf314f2af7d90b55ab48da46758eb10649c1d13182cb3ee162cdee0fb57acd8a1673720efb16a45c8c91badc69f060a84b57188b4ed1b5988da9c5ab8c21c955ac2d56d7))
(br 125
(k 6 11 0x57c2ce10e162a1667888baccd71d54558e35195e0eb6798a71a7c3ace1629c6a319e20ca324d8aaf42871a8cab2bd6ac90cf5793f2bc797589f2adc2bb)
(k 7 11 0x46ce31c73717e529af0b19e7388da6ec939cae246ad0a551996c935cafa46bb3292371c4c899d624673c4c51c2cbb3ae523ac6baee363ac709d6a72ec668af22dae0ab6d4c4c1335d70b5583ae2e6f1928ca0c669d737060bae2e282eb33616ab085305ae2ac9f66c8dc707)))
(br 136
(k 7 9 0x1f47b9fe7924e162fb8d8ff998eb1d7312961646cff237377bda451dd63ad764a475aedf629c9f19675ac441cfb30aedfe2cc65b249f1febb7bd14859c629c89a4d37465fe0ab3ac2c2be668db8df612eb3113599c69f16671b5deecd)
(k 7 11 0x22e0978db85f61c7171667d9562d2938db860e23671ce44ed5e6b9ee1646d4517658849acc977bda47189758ce5feb519e738af35e0e2bc71b5e164e43eda4b51c667d15fec1156739c67d8a738dfe071a9c22e0eab3ace6162169312ecb22e13e757facc4accb7fb8deecd)))
(br 102
(br 162
(k 7 11 0x10320e10687a9e06e112744c91a3687cf54e71bfc24c3da7606275f62cc59c8dee28efb20e91c0c81a9c65bddce38c65929538cb7bb9c71a7dff190cb2068da9d6a32cb34b84ebec1ed6665bdd7e09d3dc65564dd1926e1c64e9ee330341c4ebed0640d1b38c1ee3228ccb2a6ab70a761e3ace324671bdd3f11)
(br 136
(k 6 9 0xfb0eb5397e7dc2c50a947da0632ceb10a41a1e6bc0d4e46c41aac758cb3ed26ff85846d669f35deeb5)
(k 7 11 0x879c70b21e6b8837389329dc215675042a9ceb5511b5f9421d471558ab41a94b585c0c2aca74690a1cea727c20d3e5591b2154e75aa8e113f2bd070b09385a854a2accb1961a4671c556a72168da4c469264fb8d6aff1f613e4a4e353c8c93859fe1cf032367193e4e88355c2c55966658592154eff3a8fb22e71bdc1ed2324dc70b027e86b3538ab27dc60f2b349bfd6b19)))
(k 7 10 0x7183da5eaf385f6819fe514819f6e109f2ec2ca0e8aff8ca748da167190b08564c4464a94eb2529ba36e17d8468f2e1216eb81849abc7d966970fb15a41acd2e3acbb539e424d5e59891bece32cd3e24ceb53a15ff21))))))
(br 138
(br 123
(br 93
(k 7 11 0xef44d291df6928c3be36858ff8990b3fe4b1914647a4a8994e5b92b2c31f49440c4cf7231de1233eabf130b329c8f91c965248c85a4657e27291264f92347c6c59a26ff8cad49187148e5623e3e47d2b538a11464f9ac4ea9e26c923e95847c7d2bad894a84a39fe4fa3e4a27626d3)
(br 105
(k 6 9 0xbf41cb32268391e44d5b59ce459a269f23e2841b52e4a5466b89a0ec911616723ad83da5c932269f9d889a7e16d70a15b8a123c9d598b323d3f2b)
(br 89
(k 7 10 0x11939c12f392329135eb72307fa4697081276b6e79c9af1309f5ca261264fcdc4fc4d2550844e528ca44d75f89312594a32910f6d72329f5ac6c4be329ba462467b27d6a2dd7e079b0da4a2c642bc8b408794793b3909d23d6a50ca5cf2b)
(k 7 9 0x1132dcd72327392b46592a70d64dd4e285ae29d923244a519489ae46592bf85a4c77894afe1613aa139e26173134f85fc2c85c1c29ca14e88522d0b5c8bf0f6a72850248c91ce485a46b929f2935c4d92a3))))
(br 127
(br 140
(br 158
(k 6 10 0x41916699962849d29d772f2760e2b332cd78d95d55e269f06599d3ae70a75592624c5591649a749f21849ad435d26912cc2c49916166bb38a4a27457cb6791565da06b5116499b672b1)
(k 7 10 0x13a588d648526d309f89aec4993ecb12342d069b881b35215384f94e85658ab2ec4ddaed309797962b31424890a4eb2c6b692465d9a620ca73352117692ac5661272165c9c2154e32cb313e36aac4bb4d621b41069f65c3d3ab9))
(br 137
(k 6 9 0x2a2a11e44992e30ca46988b32e1eb914225d57117533e8509fc939b88b2ec5da0e460f250a2ccb0a1a9aee1f3914e27da629d9629d76c9)
(br 131
(k 6 8 0x106cd0cd50b2c90890aadd620d96c904fda666242b3a0dd614e41d4d9626e90bad66e71564e4d7336364e49ca63692669f8ab1123c96a9390d5616d3)
(k 7 14 0x559770f0a1c2d56c92aa1e4899e888a249a2c4ab9b90b419393252a0fea525cab27455ac572d30a72cd6a14eb52859a28461588739a616665b9c4ab4ea7550739b67a4f429c7f2cd4d9aa108daacd32ed1e162bb6b8ab2eceb53966b50b3588e748e7a12343ce775a9c919a6285cecb246699ce58acea6799c84fb2c578da3caac25485aa8f2d35c88f156d713348d76a709f29cf220d221069f42b2d9325))))
(br 119
(br 133
(k 7 11 0xbb09d2829c845aaae50ea309d4a54610a9d8ca0c2759644cb15d843a041e50e8f21e9d51a842ed3d47891a3e7248c24d63394653a2ee36b5079b488ba4e3614acb15e2463a9328e5232ca35cafc13a875181ae7949a8f4114e6bc8d199e8a32528ca457e505191766ba4c438af6bc8d62ab)
(k 7 10 0x16a0f24ea8e1e5fbac10650a7493a38bf8bb2c10f506eb5311d3cd0dd68daac8894a5389721d4627a3da9ca310e10e9d4bb2e4620d2643d2b1431b5b887c74a39373f91d49a8c24739a9a825063b3d1238e89c9e49d87ac55703))
(br 129
(br 115
(k 7 11 0x20c42a729ba9c9ba72b313a4796e0e29c93db0a0d5651cb09e4558eb4e9ac38ac5664e56127294bad4f2b0831ac8f57894d1ca0ccc58cdc955589bac5661fc1ac75a0e529d5184a51655557472049ca94c92829c88194bad4f071925b89d5185192f29275661168127494bad4f13)
(k 7 10 0x14e8127429d42215114ba24246a74092324e6f3914e284b5838b543e272914e20ea329cf2083919ed2eb90b98fa0e8986b20d1351823e7b97a74a365b2448d4e242a720c4a59b3714353866ca5314dd4341c3c4a9431434741b260eab))
(br 100
(k 5 8 0x2749313a9f2bc41a42ab106508b957956bf1565c926628b93c95e26b4122f2910a3ccc53aa3)
(k 7 11 0x8121e73a7459931a9895496ce51d5590aac738e72d2bf408e74e8a0d9caac85568916a73854d4e29d46e74089ba668319ab324c4aac4222256a7753ca9d573922e2cca35aa1e2ab0b5f8bf2bc2049d28506a71134b93ab308ba3953409554ea8dce2cc48a3a2861f5307daac855729147a097e20c790f251aae1eb9))))))
(br 142
(br 125
(k 7 12 0x58ae4c528a2acc907525616b93cc84558c564828caf37b16523149516624e0f29246c918b19a2a448c8eb949199a98a05cc8e665191375d844a4c962d36a22e529444649d73d17264a3232622951261c4de246498c97218a4abad92a3a2a745793a0714ed1632cd1115352d4e84cd3d5192a9da28a8c7c2562217ceba8a74918ab75aed92146bb2261c5469d11eb111328e5f2de9a4dd1324a4e52b5)
(br 121
(k 7 13 0x33491a1e88a742acd6315465899a226a708f91ac50b5a8912744f5de8991f1379fa473d4788113d91a754eb52492312388a9c8fa7aef49473a1e91c4c8f9de85d844f5de89c6c0932767ab588cdcf3390b10b15acdc91887aae6e9d9c8a69669d9693d2c42cd8a910b38193d47e229da2c644454e85847e7287c8c4cd1fa2c453ab9)
(br 119
(k 6 10 0x32c2ae72eb1464e99b2919229ca39189dc64c914eb54989da36935b84e56b3d048d0f1268f395aac5570310f2473d16a4ec4e72146c51464ead65a102a323227f295fa4d9b0b)
(k 7 12 0x147071195185cd14b535a26b34cc95c2c23289a4489a7566c51072329ca05233253a13ac90b328e87295a9072dd2366a9c4e8e7949465582758ae759996252e75385a9931713ae7898cb126b312691a9c2d4cd53aae3e157215140af29cf2c57391f42d6a0b516a79a3ac557390ab8598a554c590b2428c49ac67212546b9cb55559a514c51235590ca60eeb))))
(br 136
(br 102
(k 6 9 0x1292761f071374667a0eb2ca36522332585bfc25ea2c653a46616fb09a9e53a4e616f320e465667d891acc28a7559b4e7213989acc89b4d3e44c929e5e6f7)
(br 150
(br 123
(k 6 9 0x1e6bf16ad71354e8f35a98ab30f3448c58c973251461465ac2d76ef126698c5518b3275e60f6972cdae16aa12757610a5ac6cb911959a753f131128c97221c5aa4d232cc895d8852d5aefb)
(br 121
(k 5 7 0x4acfb0ef44d1a0795acf53ebb064a8d3a44c41a753ec523611347558ef44d3b0b)
(k 7 12 0x1131965196e54d56498a3629250c9528a362a745d95e44d3e465292e5468519246455b267a2aa98ce5191063bb253ab585bbc6b92f25f1912f438a5994a54d53eb912fa3843cbe1f294e92921e106871729fb39192e68e9d09f42a26164f49fa8e10f2f4eda44ec640c2874e8a3428eb2cd6b2913e895d842d264f92951a142ee528ca758afb)))
(br 90
(k 7 10 0x12932526fb0a72ecf2ff1f664bdc324937d9ee799ec8c8a36489d5d83ecf6c97b8d32cc53aedff2f0f309564a32fb998b344cf33bc59bed76226126a511e4e9edf6c90f64b8791f567197ba7c0b32ecf3a2bde3229c1ed0b799d73d64897a26ff1ae4fd23246b35dbde5325)
(k 7 11 0x2467da323ccfb64845d92f719250bce723ecb91333dd3f190519eceb0f675cbdf61ed3747c27c9328cf6fb7bb248990744dfe7985992f1923e83a26d37bce66a9d051bed922e47b9e625ea327df6c91fe799ee2ecf77d9e66a3dcab1567921e7f8a7798d37bae4215fe2248579b264b21))))
(br 150
(br 123
(k 6 9 0x85aec58a16930e77da16a325e858a30ca47ac4c51de89a769a7b0f3479ae778e745cf389834e5ed70c524d0aad7da5c5aa52334929e5624d489ad53a26e89a758ab3)
(k 7 11 0x12927a94a4c1ed0a5356a9d2522ad3b4e8a316a93858b327459b15cf032162ac8f4f57624a7911e4ba144bad5621468562858946316273125c51acd3af30975c98a4e8499624bcb187a5e524a494aec328b9429135aac41e641a1546a2897bbc8344d6a9d0b125c9f252a34291328d3ac5a68172b14ba155afb))
(br 102
(k 7 10 0x5888553d1409f9aa759628ca72dc9da4e0685bbc4990f26b1b589350939da46a3891a8e7173d153afb12640d0f20665889a7d673d5388392559d1c48cd32cc59b2e733d58853c8c83c9616ff28a14f4581892c2d2624cb71459ca5c47a7da613e0eaff9ccd49c8932749138d147fa5258c9566f7)
(br 146
(k 7 9 0x9cac4157239cc2cf327a1673d42e72166a742c9ea264f566bb24683855c1e72b15a8932170703ccf57662962b390bfc3da0e236ff4acf35985d98b2341c9e8ff3a98ab39c93f41c2caff48ace4217651c8c7b41c49a42a284691e9f236937facd6af7)
(br 154
(k 7 11 0x65ccc98bcc25d698d8bb1762558a91083ccd469da284998b4509735d6239d8b1b90bec58858c6d6a16ab19c834e8eb10be24566bb1662449f5db1642ff1463887b2cd070f64f9cefb24842a9a7b0e77da5d0715a38acd221671b3fc4b907698b11ed761fea744d6651a76724dc2ec93579074f89159c6c4b8932b69159bfe421feb30f63ed2e83a1451453da4922fd356af7)
(k 5 7 0x3dcfb0f2ff236a2945799457d84ba4c2faec90acdfe9108ba16f721629de673c0e729d)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [104, 94] [130, 106] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3) h3 h15
