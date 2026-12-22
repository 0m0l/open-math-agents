import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.R1.H3`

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

def rootR115 : Nat := 0x2000000000000000000000004080040000000000000000000000000
def rootB115 : Nat := 0x17f100000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([102, 122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([104, 116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 124
(br 141
(br 98
(br 96
(br 140
(k 7 11 0xcb0ab5693f1312622d5632c65a2d3f331565152620a9310a3c8daab5697632c7f88b9aaac8f9051fe8fa1eab9aa4cea1746d0d343916499d46992634c934d4a2854fa9c15f334ad56414a3947aaa8a7549bec5596e28f4517e55d54ea34ccb1974587845b2c4794ed34f85f9ac4fa9d7699)
(br 130
(k 6 9 0x27c75a2699a2c47cbf43d564ccd34f86d27eeb43d26a705da4df621c3aa4d4e51c7dd55374ad164dc5dc7d554cc8427caf9996b4cd322ac972dc20526af7d90f2dc9f15a932654f39)
(k 7 11 0x16e51521257154e5562674517d99c5445c853e650f349887bb43ba9c8b559490af7995a5b8a9e46590f3cd2634c3a90aa70d3438eaed22cf34f9531dc3a8fa3689f42a9c3a8faed16f99a268b558811f425c933e9022ed325d8a8499f45d8bb49bec1d52642a9c27e2e4cd568b13e5da664355)))
(br 88
(br 121
(k 6 11 0x23cef499364fad4479de8b0b544c94bbc17e92fb498a4ad445e57454dabc44d3e2d49ba5f1322a94bbd26c710f4d8a29e4b547b0c8aa622bd1347e525249ba675151622ab)
(br 86
(k 6 8 0x53b2cc30a74faac32d3e7789f55a2c7d98e1171314e851c55697031a9d9631c89a668f43cff558a4a629b22c75a3d8679)
(k 7 12 0x31d1ecb2b625355a28998cb0c4d92e1cc77a2c61a5d321455550a4caac4794ecb10a4cb0cea0ed398ff2268f5aaac478ff3bd26cb15e7f849ad51ec333cac4d888a3c4794e8511e538ee995589b226a4a3c3e8f226552a761899a3c9b28e2d51763947398ce9311e498c63ba9d970f1110fa990ee9ba260a27353a1556444991332d93363a1499a2d969f)))
(br 136
(br 76
(k 7 10 0xb0d1c5d93e87cce8b19099c56920bb8fa1f6d9c85594f3943c5b97ef31175aeb629cab99a8e9f19626c9f5389f5faee8a8d27e658339764f9844797e4fc56920be4797ef313669a7c4d9164faee8a226addd430cab32cd340d9672b5)
(br 84
(k 6 8 0x21d1ed322ecb07db2cea8ba4c16a28ab50ec308f5a85aa3e5647c47ccd3e32e1eab08f328bf23d6af3)
(k 7 12 0xfb57a2e27c89933126fbadabde647c8f32c590cb23e669f1f699bcd0f0fa7d8258735f54ddb3955a348b91332d2e2a265a2e935693e23d1f23f39047d95970f11e89a7ca8827cdb659cab5560af2fd26479134fd245593f390bfada6e89d15e6b505594e858c945039aacaf95976266af79bec2ee8aed21e5d93ea74684f84fcdde6428cb3cc9f40d156ab9)))
(br 144
(br 76
(k 6 10 0x25c4bad4ab1867fa3e77adc4b9365b9570f0976197e2fd5625c85539d430ede26cef49895aae3e30cbfa399c3b556659a69f09b29c71318ef459470e763143a397d3ebb)
(k 7 11 0x2fcaf29cbb27c44b0c40aac61a528293e5590520b3944972b713e54877ce50f27d022a487a6c3b6729f44b2c126a908b24d52abaa8a9274b71969321eab828af29c47e5687972ab469c42355e21e8d5548b5596a12ec316a5555e931175da7d12176fb2d446a9d7285))
(br 152
(k 7 12 0x1da8baac43d9647c65c3d564fad48b98622cc33c8adb0cab32d6aad176235961968d4d88d21e9b3cd6e22ebb4f8b716abb10f4993ecb11ec356a242ac9324a7221e79c5c8ba4c79a1ec33888ba4c4d91643d26c356aa4799762d8ab29c673cc9f2ee8a3cc4bab448d3b659a69f2ee6629c670f28fab4f375855996ad27c3193ebb5a8631364f89f5d9235396e611565b94e699dc27e465ba361e99)
(br 168
(br 64
(k 7 10 0x3ecc315e388ab2d50b2b1a626ab96596a4d50a9f045add362d53e26cbf44cfb5793516b0d4291715e55becc338bcc2be66768ab18e998c74cde6af7d8659e6a92acaf61832d2e24d5e5599c2ad1ef31e69f5ace42fccb299051e4ab1573345832c9e5f95e937d8512ae999d6796193911e2bd27290932ec556aad)
(k 6 11 0x26c79abc99a7d125d04d94ebb2669f8ca6a8517624c8fb0d5a0f3235f69330c8b31d5e11b355c899a2ced08b21e6ac30ea32caf5684cd5efb79a4d5271))
(k 7 10 0x5153505dccd331512620aeb4cce432d5230d5e4d44cc553e2d47d987354a41756b15569291f6a2a6b0d1868f9337793f4cdf7157985695e47d56790f35789f55a347dc144dd1f1a7073ecbe658f313ed377ad67281)))))))
(br 83
(br 143
(br 81
(k 7 9 0xc909e46458cd4b73b85da6491305df55093278ef5108cb267616a64d955513e6209ead1766f2fc5da34234893190d224ea1b50ec99ad4c26a9dd552256826d8759879592fd761bcbd2324eea29a9d4226b254a1d933f)
(br 93
(k 6 9 0x892149928e912d44895a25291485314c8c12dc94a4298a64e75313e2f499778bd264ab388852651a2644cbbc4d5565553271398ad2229931ccc1c66a4e5114c61e254144e28926642c3)
(k 7 10 0x26ceb15a10ab13053e13e990e6b107727e6ac12564ecc64fa46aa13524d82444934893c569355649395a5ea24d40e24f48935879cea6ab0c12b4c99a919071a3a5e4251c4455213d3f8cab5d62db3f242304739ad4e1ec3)))
(br 152
(br 118
(k 6 9 0x990d39f87377aec1cc8921479589329f18669a8a28a71368d35a883a7e8b9c546c91a609e635889f55899132512be4d9df175d8a9c1ca28999fc456e91)
(k 7 11 0x3696a51cfc9f16a45d46c926a5b93554d7e11a6f3262e9110a086cb2ec56e2ea3af86491165d7d521f73f2570f8c84caec37895d7d1ec909988a7c9dabf0f69848992870894ed1a5e93264aeddf3309fadc469df17488ef10a5ba445ba6576093a8aa4b746484cd55b29))
(br 134
(k 7 10 0x51a244f97e910e21d4998887348d2228aeb0934f88f27d16244e687b2c7593587b0d634713915b2f17644c9328d5b513886598675d1c5196ec916e4ca7c75946ad5884cd149fa6f5126f4916e64ce52315)
(br 125
(br 93
(k 5 9 0x13251923190a330ea3210c661cac28ea226c7718ebf392be1bcaf8cccc518cb28d1a6195735)
(k 7 12 0x445353b488c54608c6499875104c8e2af549833904658345618bf75d1c20a5596335162304b1aa8afa8c666611688983390a39bd462aad0752329a9b52612b1123c2568a999c44992ac1398ad30426b5138a222a51960d1488ad44397b334589ba5e9a93c97a6e8b1518ac5c45539af911a89338c8879acfd46c90588df1999921465397692b09f374e53f8a8bf2ae6a91))
(br 71
(br 170
(k 7 11 0x27cc908b2a59222e54b26a27104cadd962dc4caa44c8fa6327da62dc76b4d3555a44848610fac911657d6f319d66a13f138c8990fb35768ad2649117a3aa8e2ac10b72568d3be2a28cb72a4ef9493b13e45dfc4bd333192f4593f133bc87956619d72b8c89f2a428c91a898e6ab1)
(k 7 10 0x2449f43c455a6ef1334fa1e34ddf192724f99228f354a693071450c3afcd5924d61e54e721a69f22e8f13122568d364a2e24455ab4c94588b182d34fcdc55935698afcd4ed272a4933ac939a9c55824e535889350639a8ef466ea8ad2477a6a566334558856c648d214444e65598675ac434cc33aebe55cd6a32b))
(br 62
(br 170
(k 7 11 0x24aa4ad3244ce7227d29548578e74727d33210b775899252b75195f0ed94add35659a62fc6322c9f55a445490a1269f758c35784295a572ad161c485264e607a731338799546b123218e6a48484b4c69bbd190699dc4998c8b3a957359983190e55cd5da3bca9152d328c51ab43bcb745a462ac1)
(k 7 10 0x1352b22e234eb271a2cac51eba19271a28ed9acdca389f3260f6126a20b35998919488d244ad8ad244ad29a3848a1e2573356993530ad3063282d1e6a43c9f245130914c9832b0ba4289f245324cd4760c668a4553513256ac499a6b1113564b069379))
(br 53
(k 7 11 0x489199da6a3bd1999aec69a320f651d7e6ac913334e0e8984fc4e334712669957779fe5243aea335afcac1fe71468855c8bb17e4f93351d77214c875089ccceb190e65d8ea990ea22c6d5da158210aad156658579df17519d67527d621564c824d731960a7c4cd391263195735b7bfc69bbc9ba52304ad9aafc144bf20f175d8ed69cfd2355)
(k 7 12 0x1125d2149f8bb779160af54a4c8b1d6519768921445d9228d768da89c4548855c93351c9f28ebb4cc84388e61b53618cde0df754e48b9c59621c731a66f09f18d729b4c89b24cab0c6bb22d5a22ebb2ac55a7d0a17f3f3bc469931710e45cdea922c37996898b94d5de6351a442a4ea1b43aaa50e2a5160a9499d53228c4ce32699bca89da34cab1c449ae4eb35488459194fccd0ac1))))))))
(br 93
(br 95
(k 7 12 0x7b21c309173ece29322231e1231df64456a8d1364f884a2e715188ba8d2ac91261dc8722d3a47c49d26fb4ab044d9de525550ba56ca4659364c46492637d0ce3518b8ab06d22d3549935559c449a6c28ce265a35f617265a356a912621167dc8c9328c558c9431237dc64e228ccb2e4711469546915172914d92d1464c54349ca5de99)
(br 101
(k 7 11 0x1a6775a87713246a5c9399c3c28c2771934d0e5ba66aa2dca3cb457d0f357dbfc3b5361bd462441bd22a35e8a9a456e16a48a6c4a53337a8d6215750e529daa66f2a6b74c812331a9a871749bbc2865f4c8445051be87518ba121324d53948d553108d5c8b963d0dda276ef34c8d31c2393b7785346ae6669f)
(br 77
(br 119
(k 5 9 0xb122e9113576a4216a8d58838932ed45d235543445d072a69976cc41e73b5a809291a99bd331f)
(br 143
(k 6 10 0x91264638998c9c4989466398621437a24912223c91224cf34897d6a444378be494cd6c5a86d13e998cae448612242896193148491263115a9214453295)
(k 7 13 0x49ad4988b586b0c57d6a429329f2428babc4cc3c619292656a45d212d46d2f491264de2249121448a653e2d4c316e428e22e532ed87d0c46448933453886d2457222a1b4b5246a2f322a9957cbe23224e572157bec485861dca1bb61e4848bc8cd3579212444c9db4348d3f07)))
(br 92
(br 125
(k 7 10 0x939fe8537a8c214c618d329710aab0939bc4c96a5f2329ac7c8ca6aff31a4c4c94617799935446a33f26aff048d4e6b1f3184cbb454e6b1f1221933f51d44e287159438ce21c9e21c937f8f3264de1b55e8d)
(k 7 11 0x45c60bb488ad44f89f30a122356a4a4aec652d4c891060c15266111b0911ab53bc7c3b66a27c5ac7d1a69c1c4d68610a484ea930ea4862e911628d1fe99aa861424b52663e132265832d4d5da122931229914649ac652ef))
(k 7 11 0x4c45ba4464a145195e7124298a64a18998fb045a8b561a1e424b50632f93338a642dd6a9520a1c6125a89325586778f8c3051b0cee712de0e1feb531c4389e4d5fe9113555455d452247c6f3fd461866f0c343c7c96bfd8e7110e21e3e123357f95157a55f608b2d51749932913044cc9145a862663e86ac5dead)))))
(br 118
(br 101
(br 79
(k 7 12 0x6984ca46ab3717a519d7430bd2ada65189ba729ad5463cc4519d645d8f4321d6c4648d4b6864d537aa9439c9ac096ef34d7a26451bbd624648d2329ad55724448d34d5733137137438ba4c6388cc4c5cc8cd34c863ac44d58eb93184cc657b47)
(br 72
(k 7 11 0x9731e5e77a6c608714657a58a8cab1562dcb1a3a3c17aef4d9311df4308e2c4fb55518994c5435b95650d510b72acda50d32264b12ae675517a58863d0d6f474790c2d4c66981beaaa32adfe25cb1143318bd25a8dde6b16a3e9f60ee9716e4f31eaa0b1aac5dde3ec2acda0fb2f4cd541b4ce63d0dfe93)
(k 6 8 0x26cab0b54c95615d3358a3c5b8ae9715623d623bcff49890877a8cab40ad672671462aa6d182a313260bfd5675)))
(br 92
(k 7 12 0xaf1291cc4ca4d6eeb25a94a2225e995444ccb44cca511488b1584994455e24440d84714458e9b23e4a44a4a8c64bac7aa844687192872d4d53e3bc9aa5a998ef49d0c8f25a9ac7e1e091aac648fcb53564a8c479558f93523c60a231f9594323c9ac7e1e4b4a2c4460cd53eab)
(br 77
(br 87
(k 5 6 0x51c1c12745979612166b1316140a42174995893927e2337)
(br 99
(k 6 10 0x2731f2eb43286244a90c99caf490a6a2f4a9246736d8f9c4272989c63f5b13e4985a97a8f61cdc2f522ef)
(br 91
(k 7 11 0x13927c2f4aeafc8451c448fb5f31ac44e5470fa42d7cc61f4891c57ac90e657cc62542ec4ca5939a9aaaef949133bd390a8a8a9ca6257649c57a2bf1123f5355a4447cef23e77cacce24288cae1e4f85108d3890c0da3ba4d132b843ea663559352299)
(k 6 11 0x24cc91de8727caaa62991391c51e244aac3ca3a7d32bd058ad4a187144ea6914782c4e24cd5424cef4323c58a231f878b14faac192a30c258ad51e192a38f8bd28e8f98c88cae1ec3))))
(k 3 4 0x98a44af15ed3))))
(br 88
(br 101
(k 7 12 0x5ba64930b77f92324e2e9104d9bcef5191763ab4a48938b9f624cef23e562aaef5687794649c5d3f1509f23cb61dd37398bfa7cff11948a3d163fc33a1e930de3387787a6c96894c4d434aef2226a190ca19cc93c3a3d6a26c9316a87a3d8623c48a2c47b1df7470fb1462452755979474ad1e0a3479841e4611946f479113eaa53e13e5f146499dc9596f57e868f8789da2c63a4c43a8ddf33)
(br 77
(k 7 11 0x1133bd091464591f4bd2efb0731dc79c45224488ad8479c44fab51e63388b0ce39ad6562b49f8a82c9cc5a91a771de7d48a648b917489d65a9092643389188ad63e2d4998783e96b112b48fa653eab2425a8ad3789712e5bd4733ad43ccc9b7a8d1e13f64a8e3e1758cc7e1ec311795877a6f17132448b73ead49f93764a8e2a44c89aba994243c8fa2247d89ad68eaf)
(k 7 11 0x205f62668f3ed5e47c8f13377bcd8e932121927111e7dc641bcafaabbe66424fb1194cade3ea304d61e7723c9f8488fa5caf23df6234ff24d32ab2263fdf64cdde4cd3721299c4c3fe66fb21218df71f266ef518fb11e779f675a2d6e1028887dc7e6a6323f0d1338c9339a93531a7d560dea31265f0710718fc6546770851e63218e6f5ba3d86ad)))
(br 78
(br 143
(k 6 9 0x9125df69b1f64652d4ca8c848a37db1c18e914d926519474fc9979afc2b66aa9961244c126c609e6bf3e8bf4caac2232b2230f28c888eac74d847bac60a8c2053647b1d5ac3)
(k 7 11 0x30903130ad51d0c122ada4a56a1c5c2866f4d8f32b57e47b0c28cc3478ad77851abc2b58f0911ec34d877ab69ba8cf318e51c2488902c35f848a3c63abc31e721868f18651abea2ad24e51e5abf7dc541e66128d5e3ccfb08ca448c9851e7db1c9586123296a651ed35c8a8becc70ff27c99a19f6ab28647b0d5b33))
(br 73
(br 138
(k 7 13 0x2dc2dc8b98eaf388b731c7d98eaf4084793e57cac5b98f1f16a558675b9175793e63cde2231d229b08f548ea4f8a327d822a4b72d48ba7cff3bd22cb0c12643bd02b5799173053e22ea30fb79a2e8d6486593628dde554e31728ea9bed22bf186999f624444d3747cfb5b9de815a9516487da2e4c8c6545167117e579461f6b73bd6a811965fa44c12e857ccd5144428ceba8a048c91951b04eaad)
(br 143
(k 7 11 0x26491558731121f72b4c99c3b9327da456e2a4c31922ac8548ad58e9b091414977d838a32c115140922b55581dd52eb0e2a361ab4136852ad6a2adf610551984b508a5456aab99890922b74cae44f87dae47148848c14369d43ee7ef3265462d58ebf)
(k 7 10 0x4c4614ca6c5496acb22eb90af2fd3226ccb5491715f090bf90a65727522e5c8af23c5788147ad6262dcaaae5de22eb90b740ad477a657ef303bd5f331dea31522bd6eb540ab45c9174d84cae4ad779330a9aa8ad77c5d960ef5193256c5d7e91)))
(k 7 10 0x16ac94d8bd658cb1feafbed6e9111328d8e618c32befb5b8fb31cb55791328cc316e61bed5a1acfb16e5a9868f65d4424431ad43cdf6971cc7d8b75ab1d362e48d0b97db245a9053cdf63fd314cadd4616cc723c204ff3b91ea30b54b864d4d3f518549d4c963a6d871f))))))))
(br 117
(br 136
(br 143
(br 92
(k 6 8 0x13f09f4ca748c95d93b0453cd47694f3d11a157417d8bb2353253c8411e9b6788d5d86723ca37d8815a94f51)
(k 7 13 0x324f316a6194f5108f6184cbcd7e538bb1414cafc7995ac329ec29d14e1e647ccea244c6bccca8d6e8226cbf2825fa8c8fa58619da4c96a770b1305da505325aa7e86ab04193649ab499299357983296a951328351899232a353a4e30cb59cc345a93947841bec41a268b94cb508347b0d5ac7))
(br 103
(k 7 11 0x12727230ea32b08f99a724348691eb5a8c4c9caa28c92f4fe6afb12b5d820e7efb56889c5c9fbed629b21a4ccada872755b5c09d516b6a350c28e7b4fc4e4ebf1364ce324ada6a717e3b4a8ad6864cc5acbc3597e2d51f278989b1647696a6b16a8f436564cc64cbc908bea1a8321a93a8cadf6b9)
(br 118
(k 7 11 0x50c5397efb0b16589b6b89935d7e8112f5b92b538a1c8d2f23227cbba48bb27e87275fa74938fb9c8a795a1e2dc3c933a8ac5ae8f196c7143879318ba66286bb292a1b5e4eab14743e5e2869ea34a1a32992869f919130912648323eba5c68b439383ad053d1965b87545d3e47d4656b9)
(br 138
(k 5 8 0x2dcd34cc2adaf2717e43d171628f659ae11f177dcf44d996538cb30c53b4d1f2b)
(br 93
(k 6 11 0x29cd713653932fb04cb5c4c96ea7868fb5c93c938d78b90d959172575f03cab499a19473f7d9fc45d361335ca651765886c8d4e9f27a93afca19af0f)
(k 7 10 0xc32e495a46439233aa2e48c3acad35609234ad7235c659fc65a7c958c16ba3e66a70a73a9452d48d4c89b256cb35de62acb91e69593e87b2c28e7e27e9b2362ed70754f93f43cf246a9e7a2267db1c23df655ae4a704fa9d1e14e9f55b5c4bd5f3f8afbcd1e18e790fe650eb194fb2e66b1))))))
(br 121
(br 139
(k 7 12 0x15112d436a31f23f1511e2431f55976b921a26eb151823502b155b5c5a97658847ca51554b2c4f54124e3e2c4936589087f8aaf4339373f87f9fac5ae1752667f1f5da6c8a85895154a3c3c8ce545314565e87a4d961519ba3c4cd2f2a526cb6389d26ccb5d8992745696a8f6188f1825a93747e1a93094d2d374cd1e8fa0556c5)
(br 137
(k 7 10 0x1474bca3a5ec527251e428aa5299063a75725f84dadcbf08f93ab62a126992fe3e13645adc45aad8b4108124652585494e5290932ad8b413c915162c54589588f15ac797c5462ce44d891205725899e4488162ca6a2b5)
(br 138
(k 6 9 0x12f027e5b0d87a5ecb25e13f499394999b5c33ccb5a88f61cac90947b09392b4c3a884f21a30d3a6315b4da7e831f)
(k 7 10 0xd74bc30e5267cac959973328e5d98a5a8b72e42657ebb13f4cb16822e45bb1462ad4588991fc8f62b0c25aa8ab586cf95894a6ac31614d8c32658b4116a6b8992d58b390ad1129b159569c68208156b0cb5a889b58cb63f0d04c96abb33d36434b13159609b31682ab09b18655b16830d155908609dcaba0ae63f0f))))
(br 101
(br 135
(k 6 8 0x1152eca193d409174551eb10b13a8a9318938b88f20532c5182266864b517589172429962ae4264795d8918a893126810baaca7998a658a4d5314f45193da1cb5630d)
(k 7 12 0xff372672f13397c6423e6f150628f34713258cb61a584266c2bf27c24476986b1aba3c2c51f2f8ac8c56848aa4ad29e7216e2453260ce51eaf8a3a9ced5f8b128f15172ed0b9afccd3e0549c454ce6a26088b589d458a72505518aa4499a2aad97c4c266b14ad1e48d334f8ad146ed1ae56b144cd1e4d82bb5d46b105898e5c98355488a915240ac5ae56a4e5f17))
(br 96
(br 130
(k 6 10 0x1ae5f94e5caec618bb5c847c653953ccc2e4a77da1e49e2e14f39899450ad97d4427d725555b338cb3c899139a85ba749924d271565dcce322dd439089943c55c4e72c5)
(k 7 10 0x2e5db2b11e264ab5cc7c27682d70ab9ca9c2b46ba8e5f170ed4f855b167213e7694ecf0cf116c529e72ab9ac4c8ba6a2fe5ea192f7d84716e539265d6284ad1f170a32c47dab59f2fa892f1868f0ba3ece6cf27e6624ca350e3f19))
(br 151
(br 86
(k 6 9 0x2c48a962a3131629418aafc46489c158a2d4b0a82998aadc8b899906b189b1c8984da04934c8a4a6c49cc4102535185349d462e45c9cc4c5453a245515cc65f608149b156acf)
(k 7 12 0x10f455029326cb1106485194b5364851949ae45c91e31447ad462ae536d310f4658a12d39a6d62d72262268fa0cba456465aafc5e8c921e22d92b1679721da2459f550752f5da3b59ec95f8ed33c52515769f64dc718bac5aea31324a462ce6261361375b4cb142e49d4d899479aeed878629624c913489929b2fc4e9dad78a91311343d366bac4879398990f13ad749b160ab7))
(br 156
(br 86
(k 7 9 0x504a7a9c3c8f85055681628539f75167c4c5b9560e248c7d8e4ac5599f1319e30d471f18e4dd1e22c619e52d3f92d67bed03150fb938a787898a247dd459e1165a8817dc9c2de8210341a8cad8a43c7dcae2a2d4a8902c30c325889544c53b88151d063f0d)
(k 6 10 0x76b3c87a3ebb0ed26576d724687a260c386cfe3ea710f21e7da262a43d7643dda1770d0ab7dc540e35376c3dae26c2d4c6829568121a8a83bcacd787a269962869c8d131052ac9969c3d4eb7))
(k 7 10 0xc593c1451c9f2ee4627cbb938c5132bb95c3418b2748529a893b1309935d761869d26cab2658a11e5c9564ccb4265366bc85db0f09989accd9efb8c9231323ed624c551629472d59f2725aa88831c4b9a0c7e1a50533898968bb33e6211f55b14bba0a645d99e1573162ad44359e47b0e1ead)))))))
(br 135
(br 101
(br 138
(k 7 12 0xc31fe86a653324695aea6712351e920efa2cac47ccd2f58899464efa0838aa622790f324699778b71e6930de51a64ff2ac53de699b1d22264b72671958cb43bd323fcab1567fa66424cc4cd2ba4a8e9988b4c698c377a321f4930a99993d95c4556133232469d93c4994e29d326198c9da7dfec1)
(br 98
(br 96
(k 6 10 0x24ca0a7c4c8995391958a3c0938b8308df4199a053e26641a5c7f4cae44f9354bd26243474cbfc5387f4c92610249c85359e9354451945e66ab)
(k 7 12 0x1325acc453d32485873d26288ccc2ad3b9095b9585ad6c45d1a448adc5d0331ba99c0de9192b49c34ff205322568155886d25195888bac4408e69914e2042b8c72311e4d94e6f4c91749c3449b1c4cc99c5d02504a1a671749aae627914e4ccf3498a94f82d5032b2622a62333558959cc5aa044093388aac446de49ae427d3d90bfd32d3))
(br 93
(k 6 10 0x7fb045c9fed3286798892c56a09f30c34ff12a4fae5332d25a699623bcb71e60e29ba1d048ba12b1868d37f8991334308558c35733d16229cf21628896484983435c9091122352258cb58f33)
(br 88
(br 153
(k 7 11 0x143464a1cd48cadf110c222e6f1865a3bca1aaa7f84ae42a5193bd1e3bd3e4c5113f8714644797ce628c6f1c47f0e2a915649946771523fa7e5a27c38883549de8f03e96c6554a3223ddea3156409fd834509398a1204f1bcab398bf43968611bd2f8c84991e7942622c7)
(k 7 10 0xff1459899c9a945989e44651e4d4937fb04a19e617291286ff4c83fe867731d6a18d872d29e61888c5c24dfe55b0cce4d445eeaaecc4619458bc44f224679c5c958932796e7fa6495a86c3969432273511eb925a28c8f26c9397c36121f477a3c30e869aaad833d))
(k 5 7 0x13144509132d3156c1111479a609f3acd519608c134d5733)))))
(br 121
(br 77
(k 7 11 0xc32f47785aa456e3bc7f61d1c50d3a28723287215c8a394151eb72d28642517adc8e1abb111506469795b34e62c5102287215ca1a44c58a270d25eb98482429d5dd0d86cf28e91a5e25b4728a86c8ddf15061ac4968bb28d1213ab72ece3418684ad0572505571f)
(k 7 11 0x13a5b1867b13a2147125a98a661abb18647a1a454cf6391533cf6135133318392d77c3448962c75d9074549a89f1de831f55ab4a18932645bcf5332ad621213dc4d9e48493837926a1cf642ef5d82826f778a09bceebb2825aaae3eb911330c34d3f3b2d89d0b54f9114c5330713e4ca6260bbd764cd0744c9c94f988c11061e51e81132771829fa0c7d56c5))
(br 93
(br 131
(k 7 10 0x76a6c99932a73144466618aa7918c312b61a6ca7132c5a2a74183354466618261cd4ac8b5a1c44ed95aac3b686698a3ab32d0872ac9f60cd51199876cac609454ca7e46b90b52b2c395861a12b104dcb53284cc6470d)
(br 136
(k 6 9 0x5598aa709b1063fd4ec109929ae58b2b0ad6093a5c89d4dd0c2dd4e31499a9d56638b526453a46a35cc7c50d3229c57a66566982b49549cadfed7)
(k 7 13 0x12b62a9cef1fed711f539ae1af23132265ae54d362754f2b5b9271de5ba248683ba74ab31e3e434ff959c44ae1a63cc47f98e5593a91568ef23ea71325393ac51fed760ce40774e932c513ad721a4e884af41be1a9991a6d6e0c34489b4c84cb5d56638994e86f2649d42573410995598f310634c8de3bd86b1568ad0ee41b144cb5c424ee3b48362aac3b65648d06082cccf69f77ae58343)))
(br 105
(k 7 12 0x3b4cf29cd709ecad4eb714e6b8a9972994d8a71054c54e3b449a3c33d5e812e5369995cbc6b89f1053bd1e5ca9e762dc49a3c9d16e4151ea7132126c553ae656076cad1ec52569ca9d56c113118698cf498a6c99aad4e07d4354f2b172ab040b0e569b678c3096a705cc85314ca6c266c19aaad8b07156838ab6b89b0995a952c529c679da6b823c9b4c983491da61932716294eab03994f3d62ae65711)
(br 97
(br 77
(k 6 8 0x18d052644c58a5899ead09d77881486261027f2de57391533be4621b1f19e57071328b9630cf4b0812748f3fd4e5711)
(k 7 11 0x21d5a23ead51bbc13989c54cf56877ccd4e7b062d0d1e4194e4853318b3927260cd626ab09d0e699156388992a49d132ab41c444392e47d3347c1d8a11147ccccf19e7b10616260a228f3faad5a2ac8f09d5b93554cff60ce4486a62c61a3066b0713a4d4c55593d156c57fc454f2b))
(k 7 12 0x608cf9c8a715ac79d9153b4cf2421f582a73d8b709d488b74542f58f1fa089d90ce47695d51562264a291586adc8ab1e832f26a848c529c84b3e43074d84268290c7c2743cb168258ab48f88fa2b415694e4848162ce49a8cf26ac590c1c54d357691f4555a1025324c8323e18e668f628975382058a9918aed29d3e22a7d1419a94141532c526aa79cb055713))))))
(br 147
(br 121
(br 107
(k 7 11 0x45c441fca9458b17dc544588b4a88b778378fa459f71522a9ec26c29d08b5ba2e212b74a8af0d6b177a7729129146b1146cf8482a58a8b88cdc8f838d3d5e2bc9f4e91545c4cd162668b54933116291729ea1a6ea4c4562ab)
(br 98
(k 7 10 0x2ac5caec23d5694c5c5594b16aab2a24cd068b9b95108b1fecb372e65616aab2ee3f1129228f45418838f88b0834eabcbb2ac41a92c77d8d311e4e94158502af0b12b516a4b1c4c982bb77c545a96e14b2d9f6930fa7d8815a93e7b57835a4d8e16a930b58b93e7f13e3fb1d5620511156c116e445564451563ac51713)
(br 92
(k 7 10 0x33c67c4c89a2e4f54984bbc5587b6383dc1511679290c19993305121505264fc2577432128b9564151707b30c25114e9091ac88aad620d35ac44698933dc259e8f0d6518b5558b524227e83055dc7c9598e588ab8f837c250547d76fb)
(k 7 12 0x16b1516acf11e4eabc4eaec4793a4acfb3f88f4a4899f6524488db4f47c55164a4455028f3ed5e3bc3bd468111f1f50677a74424b53f9468f67877a75764244f8fe47c44bb11e8ba272914189c5427e822d6a31f5582c4cf84cdc58a2e20e2afb1628abbc94827cab3ed062a67c4d8ead))))
(br 105
(k 6 9 0x67976c119e5d8ef9792b2ec47b3e22b91de047cad562aca92653f1388889a56a92ec44cf6479769f13927e26ab60b1456d5e9796e1471560a22d7)
(br 93
(k 7 12 0x2641bd3a55b5c6397e545318b831a0cef16aab282b98289892b10691a8bee1a0c7969c4b184ab44353243512244995190562838c2451df70d56ce42fc83629ae3ecd7316720bf8cc5c99c245f9de24c6f41c147d91f27d8a5faac7d9de24c8b9bc9f48e3228d214ce1209118e83651329f82ae686c115a4a9726b876ae419c4fd0d3251a74d7918629aeab22f0d0c541bfc3b8ed41ae65711)
(br 125
(k 7 10 0xff3f926b70ad3faac16262a0d5ac716276a8c568ad4987f0c582a4c3155a8b5b8c95782e5dac95185853a86a4c414a4c65614ea1aa36bcbc898815798e24c3faacc7156a38f8ed6b881304c708324e0ab71022056e60aad8b39)
(k 7 11 0x11ec119f114e4102ed102cf5fb248a9152fd264559225e8b5886b16a7b67ab4a08ed132cf8883fb142d48f679da0815ad25411173562c465645418ec52bb1fa08b594d0cae85ad46ca1f48b9ac455a2669d47c4456acf1026084795a815a95316588a7d321fc5f2de4cd0a8f45b1672ab)))))
(br 138
(br 121
(br 99
(k 6 8 0x15b046b16b72f0ad3d8ad45bbc96a66126a90b0d3d26b197b2c0fea99684eb1666fb1414ec4e52656d3c30e962c4ad45997479488b1162a4b149b2e5f13)
(br 105
(k 6 10 0x1339fa9ed711e23e9ecb04c9ec9b579415e8a7a7582434815abbc28dae2a4b5778b565cbc5b952558fa6082bc8fa3d1460d3d322ae664458609b32e42994456b2b)
(br 153
(k 7 10 0xab038aadae2224ba3c7f65aa45597635d5e2bc4f95e2bd56d73ee9233cc30feab1119595f7dabd0627c2c51e8b65b14848b165916578619aca7a2c48e7b614e8c11762048d57b1460b2e8a102ad2ec9083dd6d2b40abc4999e15e5d28cad40ac652ef)
(br 93
(k 6 9 0x2fccb3bc122ef86cb45f94f6594b77ca465967434fb0712c4917dcfd3613f7d87f5fa64c162c8c909562c48b9414c9c4a8a461b1f)
(br 87
(k 7 10 0x156458c518c8b0f65b8a340bbe97290bf35cef9e851b5c3fbecef968d726cef94c5c35cfb27e9bb688b26cfb628a0d6c3d90d3148f45d2ddf230bf35eb60712c49fa05465ad6d372f0c526e8a1f68d90839a6cef5a87f514b54869621aad106c535eaf2b)
(k 7 11 0x67a6cfb1864ad6eef07f5495a5bb5c15acf778fb47c8fadc778e256b3d363edae15667c4cfb35c97b2c67996efa5a5c56c408e29b978b9d2c94d6e2e10d84cbc4d8bf1fe97176b821a7f6b97f3f7d81f47f5fd5e262a26b3ec3892a4ea6e3e2b6918a0a6e3f3f017e81619ae6b8b9232832989d2ddea3))))))
(br 101
(br 105
(k 6 9 0x13e654343885aa6622132a71aea928d828f060dbc5bd3e7218275978a92644cd1ec111f474fc4c5a95226582ef1822d55220c1fe469da8e9f2ed32ff)
(br 99
(k 6 7 0xad146ff18b3326e1534f99bec424fe1c5262729f2b5122b5621f65ad441c68e2f4b79c8b756a2d2313)
(br 153
(k 7 10 0x17ca3a3c23d169f09360ac288a5c7f15315a2fa2ec21176147851a3cab4f88f97c642c4f22a47309f4c9628f458ad13255aa49f60b143f917518a32a4e62a4ad21245ac65224454946c10d73f8c345ac51eef)
(k 7 10 0x47c4d1715248d2b5b92345d2b62d3d2f16116a8f43646ef21a1adfe19cbf0ad589fc7faa42b51660c662645c609db19918d71fc56afd2f0ce3f8ad35d52ff272efa5a8c949578b8bf0912c6af0d9194152d3923262d5c4f94613e51c64c5abcedfebb))))
(br 136
(br 125
(k 7 11 0x13d0c729c9f87f51a6e72102af16255a8daf371869f87f93da999c31add7626f4b4fd461365055b370ad51ce58f1f1328b89d5d83fa8e7f2303396eab5d83f94f5309b6794e0f69b3fcdd3f0b7a991f4b57cac2ad1e35d4629c6ba8c8f5498b33)
(k 6 9 0x29c8f47d5ac523e6b89962aec8f85bc7d563144d98a8f11f1f61cac5b936102ad45c4b9169962814e8f97e9962a7577231ae1922653e9b26ea735e4629c5aa3e56d3))
(br 151
(k 6 8 0x50464902ad0bf2b6a2a08ad2fc3d9092c516a7ab8aaab666a30a79c91329d926b891b5d6e29c5796a9b2425396ac54c851b5c9d89995a9d82d3)
(br 156
(br 96
(k 6 10 0x1564793b51bec47cfb61aa411e7f28d865dbbc9593328ca3b4e262eca312b4ed1ed3918ab2eca38f8b726651aa5f6a7049aa4b77d89bc8c51bfda6d712b48d7648da61769915ecf24299aadf6c5)
(br 81
(k 7 10 0xd72771f040b4d1f4d91f539ae2d4bd0439413aab502c377c8c549292827533dde15e3f99f3718f1f4d85e992712454f130c913699192ad192a938891abc0e35f3f956ad0c643956d74088fabe6322d3f23e56b1d22fb)
(k 7 11 0x8f926ff77877a4e5691aec18b234ac99a56ef40b0c19e7f2ae6619e8119e9b578c90cf40b0c33cc540aad8f130bb2bc7f9566d156298f67f4cce222c5aa66af408bb488c310623d871f4cd8efb0c347e5615a41a6453a3e245aebb1326bb4e4626c4cb14314c916a3fab696af048ca51f4d8c555b1cd389861a6489a5626e46af23e3fe46bb23e89b1df6b7)))
(k 6 8 0x2b47faeddf330efa985392a47bbd872b11e29c4cafcd70834cb15772314e1fd5a4ad56484778aaab53f332829dc8d4713))))))
(br 132
(br 143
(k 7 11 0x30c47a0eab056ccd56618ab2ddf6970a58ab99ab499a96c9618ab07f03baae82ad9cd2e2614f39082cfd8655ab44fe6e5cb25f6a327255921444388a340a23394d8998aba1ab58604f5b502544e216e89a0ab45c96d56c45f6c702344ca6cce51c44559730715663addf62529cc1d110952e56b4317a25652b791888a8c5cc1c5692a5cd0c31cb9a1bbe66bb)
(br 137
(k 7 12 0xc322cab19664a5e539da1e6610d63fa043bd5ab194a8ca38c976879c859e1973915551962ad1de1029333c67bbd4613abf0f6ef57bce534b0b732c2c4a324d722c596f30a1d5d62ad948a33cc2728194840a6e5ead67b1c276c99782dd5283948cb09f9bc4423d932f76851e232114e4dcbd9ed32ca173113066a304cbaa838a2260a9e724d432ccf0feb194d555a1a68f31c69ae59333)
(br 145
(k 7 10 0x9b57bcc3a97ac328650e423cc79add43868f334c3f93f435caec2bdf63ec5dc1ccb3ce6a13b478bb5ca9da73320e9c8812c55a2bc4dadc26d6e26d5eb1799a634cb16582de9ecb16d3f8992c6aaa7c1c378fe5fd0d772917e4d90709d5f8bf27c7f5cd0d7604f9feae5dd0c589733565851a5e47a9c88b5c5d97a17b374fb2da6ed)
(br 139
(k 7 11 0x252a18b94a5df0714e50c5dc1ddec30d7a598e50d761aea91762c4bb6bbbe66cb09b578ef5189b3f855ae4ef35c63b2c116ef9ea76660ab6b8ab1ad7e4d8ab58a04558adabdae52d5b2357e4d9961975577a4e521fc9ea52b90993f92946afccb2b627f29a1a6c282b99989394bbd76f3)
(br 125
(k 6 8 0xcf15e6788f6bccc9f9076b93779897b5c63a6e4dd72f3678b91565cd0d7641c888b983996bb0fe4d5555cbcc388af29c6594eb13f8cb274a754b5e6721)
(k 7 10 0xa998a4c2bc5ab4d2634d9e812c4a18bf15e99b5d3a35ccb588d74c59f210bb6588133c544b751ac498962bb799a635cd3888538a735da627cd7658ef2ad29286b95dccc2e455b5e6626ccb2e5622e49b6786b1de5fd0cab2872928e4a53d4d686b95dbce4307))))))
(br 144
(br 121
(br 137
(k 5 6 0x2fc7797e2e4a367d2c3e9622fc7dae696af0af9499ec7)
(br 139
(k 6 11 0x14b4fc5cabc274ab6b8c765ccc18657bbe96558af4d8ab13665c8d6235c9b18ecb49ca47d8a89c57e13e8d6582e5f73f27f434d8930c12bd73334a5debb17e2d6a34d95625499963a1ae5771f)
(br 131
(k 7 12 0xaf34d564fa367b111a6578b95dd1c588b9678ab4a4a1ae576b50ef4d8a35f8cb58a3e26d9e2745aa628fa86955db0c32cfe8f99e27448afc9ea3e9532c46a6ab95dbec2bd3a2869d5d8519069d2adae1debb658d31f6af1a67789727cefa1aed7333)
(k 7 10 0x948fb67cbc1af3f132d31aeaf9487dae59f2b0d32be564d45dd0df62ec25e933f93eb165ccc585365c89b3ed469982ad0a2ad3260ae5771f1720b95893b3d91827a7f7dac44db3e6e1965cac42d572cf9589b3ec2ad733308d04f46a64b55caee3f11))))
(br 101
(br 93
(k 6 8 0x4cae4fb14f88c8c3be6691a2227c5cb06871712329e77cce5248c779a733132c53ed73071ae629da08b4f69f079190744656ff)
(br 105
(k 5 6 0x1ae4fa9c5a9fe1fc9127e26ed16a5494e1fcff55882a04ab3fd3ec5)
(br 99
(k 4 6 0x2c48bbb441845c4d3ec5045c4d174893f33)
(k 7 12 0x2267796e44d56ed1de3bcce6bb1445dae5391352d3958cd79489f35ddaa30b92ad2e35d4628cab0fe62ae53e4bcd70ab18ab9a78c52a4b997a5c24626839fc44cfe2c4518ff11559115ca7ea206faa9ae4f9073fac65a27cef03785d4ca7c2153eab62a5c558fb828a727cab8389f899fd821fcef14e5497a62a7c1aea927d8a24482a7d62810fe35d5235d8a77ca51733))))
(br 131
(br 93
(k 7 12 0x2d451dfe992e434d7258cd3539451114cae4ffb58ab4a4ff61cac7f8c529c3193eb9a789d2e4a1ca62f230a74c89b314b70a25151b114d4a7c8d3a5593f4d5237f9351561ff514d4c69741572fb1564c8992758a2ac990c34e9feef4a8ef34c91b04778c162a146098b1f1222ad8335538ff0fb29a354334c1c499b2b153512d2d59e4cd1cb2ab29ac142658a4d559a1bbd7333)
(br 105
(k 6 9 0x136c317333266d70913592b4ccab3ea9c4d86b5389b5cb3c5a95622caf29c2e5329b2262a666ab3a8a72acc1136558b52acb226cab33a66562adaec5)
(k 7 10 0x62abccf19e55666a318a31428d325ab3e9626aa71fe4f95e3f87f17c9f45b1666ab13622e2620c8b18aab998c533c3154e8f9fe9714e29c4b956712258aaf95b0c14ec31af4b4b82e6971f518d70e62345141a9c55a4661b14b1840cad0661b3d5e2ac2b2a8aae56b908b106afa9aa22bcff2deabaaa9c579460e2af55b5e66fb)))
(br 136
(br 125
(k 7 10 0x2e4a7136cf0c72bdda678b72ac2d502af16a54b1d8a1473327b3f53ce45ca7e2aca799846db4a8b3d3311b3d57cac1db4133d0255857bb44cb14b133e7e18258956a399b5c2dd2229c4a91657aac0ce8d9ebfc0ce831c58a53a7532255432dc499564e932c56086326695a3eab23e990ceb528633a3572bb)
(k 7 11 0x11f1ae2745c98ac18faec4b84cb15fe14eab16a2d4ceb914e16e956b89ea658aff5dcac41a560995fa744c96ab913214e5fa653a50d72c535d7723027dda9b9183b66f236b89b29cb995b4c9e82be969b136538cf14e4da649f62b4e8e29c6793211a5aa049955b167231431557331362ad8aaf18a5cb4e5713))
(k 7 11 0x13f4cc35e66af1fed31f61da58bedae19e2bcd353c4e72a31f61295d84caee3f2b23efb82834d4e10329116992ac94956af156c762ce626b7067cbd1f4cdf62e4d330c314b95dc7c24e5e5d85794f2f67a3e2bcbb29c33cbba1ae666fb828a18a36bbec778ef13a951f677ae686bb8b88fa8c5791f55ce45593e1573513555b16733314e15ec53b462ccd563b5475707d5389f62b4e26c1)))))
(k 5 6 0x32d7676c64979962d4bb33de70d12b67832cb999aee4707))))))))
(br 100
(br 119
(br 93
(br 96
(k 6 10 0x11742c2453e0e69f4a89ca249aa3261212ed508578499d93531ccc9db4c98a6a849fa4c6167353c6c9ca32ff1254c498a7a7d0c387a163ea3e267358ba254e23e1ce624ce4aa7012e6b3344a7d2af1)
(br 131
(k 7 11 0x21a27c9b29e369124a8da848ba1a27a99ced358dc242d65a1da910b25392ab51da9ed0cd30e69dcce373125616a4ccec39c2c2653e4d54f338d93b27667a673592898a5b0b14e4ccce2ef109f9a6997893b50e1234dfa14ed38d8265e209584a6662a7109bea866729)
(br 121
(k 6 9 0x86a448f8918da6c87a3686a842e61e12e44cb496c7e1b4112e292898da1686ca450886a6c49e8243562b9252a14b89387f94a859f0916213b86c3c17c97879231b4d887b1c87a131b21e8dc354331)
(k 7 12 0x33cff21ef10589333b5433f8c8a194a1213e9526c9490976a8662213174a44ce32769fe466164cc9194cfc5aa1a13639cee1e24c4f94e7385cc5331b21e136a1cfc50de331859291264a94f3f126246a654c934a87353cc636b708b2be661ff19435a614f298d917465291099a88994c6c8f9298db4c788d34251b5c91b50ccd2e47c5cc5d9efd))))
(br 105
(br 103
(k 6 9 0x2444ed4ec11237e9e70d25a929822e499ab447b04b59cc4c3f4d63f537070971b47f5093b5396a06d1fe52a12268fa6d720814dcbc5c4c2408c1204eb3b14260cd455c7f4d8259ec9b50ca55b09)
(br 118
(k 5 9 0x10904da3e1f251fe2be52244a127eaf8ca1298c6c1413dc3d42d526249d2f46e1206d8dc254ec1)
(br 83
(k 7 12 0x2e513131098cecb6c147c3c23d83091314d4d7070b2a1e465842db05319d96f41cd52b43a8b796d0ec19ac6c9d92b0b73b478fd1830997860cd431a6260cee371f1718da1a4348dcc60e28278c8c9dcc435c1d1e48d074c4b920ef146d323c5316a8254d72344c16e566ac3c9dc244c90e4c6771b60cf42632f849237e836c24448dafd8d878cac7ea6c258d64dc6e0f29)
(k 5 6 0x10d14284c6c4b941236bd4f8fd132b9262b54d886bcc5ac6d271f))))
(br 97
(k 7 11 0x435090c11ee123b460ac51733091bf5624ac99c24919190b1286530795bf54e76abc84a26c712a5389329ced08f508f123d4e4b9589a93136bc478cf4ed3d9233cc3f8671fd633d099919e71f3b5370f)
(br 121
(k 7 12 0x10d44c31eb709117ada7f1b11b1270f5bc7c56d1294850b1cbf2de621365792563d0426d6f318784993650c6c578da2bcc750ca45f96e63cc49e9722bcb794850ca58e97236c184c2c8d825d370f0974dc6c94a124a6368b5b8fd43d0b43492c244590946d37295788dca443653092133163ac43d9fa22c58a26971262b4f645c9c5688b50b1e12cf)
(k 7 11 0x4d529838abca5e2af11267b1c3b60f0f1da9a8ed2265229ced14e48ca60f1b19e2dd8e928919d4c715e4b88963adc5b95e63b5445c7f2d55f077884c56f2309991c961e16f311225ac1c4a4bd0ce9fa652213331879315ac8e3621e15f439fab421329638994a67e1394497278a661eb713294b544e53d4ca2e94884a3299267299f92945c9998c6d270b)))))
(br 99
(br 77
(br 103
(k 6 9 0x26efd8bbac22325a189295c45d0922e6eaf51c2c3ad2d2be4a0ea40ab446902a384c4c4254315e3cce55a1721067956bae2247d1727719445fafb)
(br 138
(k 7 11 0xa9a22b7089425173b5471b0b549a3e47c52526fd8bbac5f838a4c9ba8d5f0b0ce4791f15f92a931b318ad2dd0615e8951bec888758f861204a10f6358ff119588fd05111123fc5df6c31023889297aaf28c97a76496522f682b74481f6915b947392b4eb13)
(k 7 12 0x44c30cfd0c34fcae3ee631b3c5131f10f959f630d0f47c2533fa4a244a5354463f318daec8489cc6e1eed017b1b8fa1e89ad91f43e623ec93112a39f87d8fa754a49ca4a28e3650450ca5fa895787d05ad0e7e87a3e9716e6a89ac5d297ea245b90f2fd4645dab3178c2c9285a9728f8b8a92d6261f6b92d43f62e5484ac456a938f87e85388c7c27d1f7ec5d767691f2528bbc616eb)))
(br 95
(br 117
(k 5 8 0x4451ef73b44449bbf5163f976a113388892bf57676a7c85888a0c267113aa2deead)
(k 7 12 0x3b546fb0d53f5470b17649c6c46c49c2e52f30bb8d8bb799f624c444eaa304ac2652f3859ec798ad3b5f624c9da4e0eb2736a8e160918db548d8f6468fb48a8c79a85773107ea8499ab5f6285763ec3d902143417ea230b0714692245d2645cfb3ac6d46038cc5114690b4a8adc2d22a30fead10b46d262347f5da843faa5e715))
(br 86
(br 97
(k 6 10 0x11b3ac11f1b4483f5118fa3dd6b1035a1c8322d4244ceb26a88a62fb4abdc5188b89888a5475a56a1418a30fe957d8184949e66d448eab73f43ae3e446564ad177d9fd1f15)
(br 81
(k 6 10 0x1132a2252618dc7c9ca829fa6227f3b0551867f4145e2afb23e7988ba129725a8cc562646d332a3157dac41d52e448890eb15899311ec7e9397f95e897dc2c8582064b1509aced0647c2626cf)
(k 7 10 0x42c89bdc9988f89c5458931465117b85095339282fd4462a22a8f67a0c0c27f2a4fb079888fb84b3d1e2270912b3ee223ee12cf0a99d861958af7dc5506111959f73f0fb93cc43ee7f0b0fe0eafd2dd1e11eb742e262bc99a3c8ba7e7f7dc5516f3099c4488bdc99c551e454cf7d8455e72b266fb1153dd1e455174fc4d163dcfb1ee33e568f9f71109a98d627b99f130c24ad167dc5506eb)))
(br 92
(k 7 11 0xbb3cc46e3e45c92a36618993946c85abdf6a322e42c2c6128bc4d463f48dc7d7616b2b44de697045d0935c2d460b58fc4430a12a35d9e62bc858917690b3d91b3f512a37dcfc4acfd5d9113f5f6285291425a9f7110fb24cbb50c25e6cf11f252a123eb507bcac9ac7d1f177e823d271f14c478938fad62223cf31e65b917504b547a4e26088bdccf47a85f6eb)
(br 93
(k 6 9 0x106cf3ad1b0ff41bf4998a6419868d8eb14c9330c75a0dfa424c3212619dc8351c7c75a360cea19fc5ea0dfa2368aa9e5f33c8aa4e7f79841c5441a2546fb)
(br 125
(k 6 12 0x11e2bde71526218641bf62a2f5d6f711e0f3a08f39cc555e8908322dee14f4595e3fbcc8f28e2a354f3106fd0a3a8c6428dab314488cb5445c45d6b121210a45ac622455e6cf)
(k 7 11 0x22a1ae3e858b12242c6762bca99497b1517a5789c9ae12cf89a8c2f4af85857a0c49c4e2a435112628aa3c4ba2b132227ea1211b2b8aa0d6220cbd11541abc23e2a8b10624b515e85ecd6270967bcc449ee146889e7153f4456268b08d3ce2a2145511f157ecac4551f1b58b0c479173f889b54899138ba3d2625638a6e8f22a47c45cae22831171358841bf57aeb)))))))
(br 94
(br 93
(br 83
(k 7 11 0x1231c48aa84426527f947252628f887cc6563fcf19190992adc3ee2a455197f90942de2c123e7d8c145e5611750c547d9e27fb06661c4c10831fd17518f6a13c646fd1423f4a321323869fe4ac94a6b3326a4f61a98c8de3071314488c9b5323ed8245d354ac9ac1c9ac7ca8a324adfa3066a63998fd1fa63919313043f53260bece61433f0de43c5d471b)
(br 77
(k 7 10 0x91bf495a630f13f928b795c5447dd647e124ac50c5d1f7e89fa860f291e62441fe6271839070d398bce1e10699254a184889057a26827107f38906a1245fb0d12e1330f2a2fd4490f958af7d8998f8910913190e579c60f1b087a132347d6e47e3619f171332b16a4a5331f7e9312521fe46b526a94a470926a1329594c5e0ef1)
(k 6 10 0x41bf4c11827e92e3ccfe1fe7f5190d3b854d2b7ebfd071f1fa798fd418831dd46fb13e2653910709869fe1a67f0c63b9323acf6951a65f1332ba0e5307)))
(br 105
(br 77
(k 7 11 0x5ac6c9287f19e730f3f4988fda0830abe4a18447a3641e6243682715a8979fa79d0479aa7090c2256a9a3ce250c94ff15047c962a2a72f849394961e23f534ae36ed2261534091350c2487a129997851c4d0f9290979878c8c92a131f7e88a8919ca6325153518a5cd5533fc260ecf)
(k 7 11 0x799fa8321a8d9fb2b11307182358994499f130837e87346cff6088b116cf47a7c75a2a3ad0b8384b3ae3e4951376892c54acc24eb0d675c7c359d71326684c1d9ea3095ca5320ff0b12b47bdd6e33d5e3ad46b913e254a10de4596a898a84a52b3fa643f95297132af16e7e982282fd46d129f85895aa71b09f8da6485a1e7f8892548f8dadddad7))
(br 81
(br 103
(k 7 10 0x49e13374348789fcde129b13784afc49ea2465822962a68bd2d368122ea184c4c4a484a05062133f22c3f65278c5d3625278a354e1e692a4f311fb2913250903091faf15fc2c89845c2d13131929fb174d84ca4b0b44d7eeb)
(br 83
(k 6 12 0x50c2483bc4389431530443e628b84a67efd263075fc2c6088b2bd3f3062a21a5ccfe12fb0468f623f534fd178ad44e22a68bc1de226422d7e719886f22c7b50845aa5831b)
(k 7 12 0x5fc345fbac54c84cfceb5c84693f22d1740a6d5e0f122f1b989c48da0f612821c5e2fd12540840c544950250bae821c525988a124a8184907789fd7f0b1152730740891a0e815c89113f48ae56e48d3107f9c48192c544d62709115408819882067f0794bad7eed)))
(br 121
(k 6 9 0x8da6c8d845a369b5b88d923a092b3fa6d5e5fc541fcb927e87a6d6e5f88920cbf2e44ae724fd2ba0a6d5f0b044e129722d42132b95793f22c9290f40abc8783992eb99fc2536cf)
(br 117
(k 6 10 0x10f42c8d8674fc7f94c1c8fbf49f0c13f53e4fc85a2c8aa2efd4db3c496164bd1b8a826e52ed8385483fd4d43297eafc769f64550b6b89f226995f91348c7dd4c9fc2c85a1e899534a5318dbb536b7)
(br 125
(k 6 9 0x1da538ed33a6c4951b3f57e46c84a36c127e4365e8d91efd538ed1fe44dda53c6c91bdd6e8b08f998993f57e3f448dfac15390b182112c17ea9d064544fe8227e40d062a67bf536af)
(k 7 12 0x141579725053139c3c9f892c54f15789291950656989ccf187adc578af78c1c21a8b9f9091af4123ef18792b26e25317a193f4565673102434a1a068278c8d5efd045a7cbf2be462bc4fb5ce71b11525e3633e1e20f5711e1c56b1510785bc48a9db1b22a505da67c3d5f13)))))))
(br 134
(br 103
(br 105
(k 6 9 0x3ce1241d76a10f35094eb926222644cd75b0ee4faa69b1363b93f3b84887cc51153ab4252ad40a622b622b5)
(k 7 14 0x4e53693a8c44507578af22dfa04a55f174d95a5fa049514e4457e8b51c2c7e81632f45bf55e0b9889fa16d5a937bbec919ee2fe4e3d8a125443e46a184c4ff2d85a660e264bf08b4ca6dfa2229551aec4a43ee7f318593f2bc8b7e83f9473f1dc9ba2c4e54255d5b35246fd849071dc3ba6244c7784a6e1ef3))
(br 93
(br 74
(k 7 11 0x424f30bf3da8c9888da131f236a7b0adc8f84d9d447d373b5b9e646d1543c1d54e5aa2ef1147b2a5a45e7a9ac260e7104d94e28d7f310bfa1bc636262fb2831f262bf798a116e4fd1b4b6173112342e7af183a649593d136759183dafe4e7b85f26a85a9c48d4e9f0f6bf0a736c7e37110914f9095184c5231b4253616e858a0a632b47da6f70a3889231b2466992338c254ed5)
(br 79
(k 7 11 0x991120e73b488fd245aa0bf2b293071314460e4c54118513430c248a22a48791ccbf234ca6c247494cafc5fa0e518891418ba45aa25c7b22446e7296c1ca4a821b67a44c8d32b924612334e76915b88da4669a45aa4ac4c51595848c66375316e8aa1e7ea128dc8d32a7)
(k 7 10 0xf32d52e47d0751ae4355393f512354b728c6ab4d22a721e35448a8c8fbcd2e3ecc32d45a9231f12d163093a9fc79c3e0e9b2528887b7e9091ee0e43de6a104ca0dfa264f37d84ad237eabc6a8717996f3f4d8a129241a657e2843dbf48db54448ff48add4e8b)))
(br 105
(br 83
(k 7 13 0x7885b9ab3187cad13050a7dfb2307d1b50e444ea212713552a2dcd54fc6c4493983848d849abc44b92254c44448f13552b413a84bd85419dc7c26b719594125c356833f4c676f71419fa623f51b0ad4abc4eb0b2161753946e761172f15a38bf68250c5456895cfd6e0db312573f6a93941e2a1ab31286121e48924428c8f49a85fb29)
(k 7 14 0x1094ac798b92b52e3c4968ad2dcb528e721372d79d05131f1093895227695a049522438a6d6a1473924c7e9e6839fc2ecc48793b8f8a389826e767f24c26d02459d65e48dfa35c409371f79d055a1fcf30ad3fc2451926c350c543cd7235d13568505e625ceaad3e84f89f9587f9d6264548abf5aead4583cd12a303ba4e52ad13ed75ac2c0c24c4f144cec8496a44d87291166188b4b9d55af7))
(br 97
(br 123
(k 5 7 0x4443d916b7098c44fd8b85acc45687f53cfe5efb0872bdf65f898aa54f1b)
(k 7 12 0x8dc7c0a19587da571154cfdfa4fc8fa5e48dfb4b8488fcae1e1c51922297117424e24463ea31395087ecfe22989118faa636a704bc244bbf6962b4f108b508974d8a325d4efd9f85694f2b1529b878ad14745a3c5192e4ad169b0ea3ea9e36b10f33f92e20e44e5e8da7281519161471b8c887a3645cc456ac4518995f88b2367dabd5a815b8839f617e7f798a78dcc5522c441a924da044990653a85fb15))
(br 121
(k 7 12 0x1627f1631b08b1413fad62a22aa958a8c5189b11547dae4da8e7e22a5063e9b8787325c588fb44a8c7da4e3646c1de564d9156bcfd16b7094cfc8dc2c265094083fa652b1551afc9f89b3f43edfa0e256912814dd047e8fb4acfea18a91125653d179493f4568281226285064d8a0c55ae8b8590910941a84d7115a0a129b2a47e9474fc3f4bb154da2d62af)
(br 125
(k 7 10 0x2233f09fc4646af42448d5224d5e2dcfd4592345c2beb72f4fd471b11b5b8895188941d5eb115e2828babe7e1473993c2c4fd465789fa8e0e0a39fa2c9c89f90323a0abdfa465178dc5446ca0bf62a09e3fcc4273153fa0c41a264bd4e8b5b91512a53cc57ef7)
(br 81
(k 7 11 0x53a122bd135b10958894c254f23252a084594eb79cc548388f225ae1fa890715ba544d67e91a6283aa54e1129aa233f2129ca6b078f8b523298a9c2854e5656309263178ac6c41d3f46d321333f4d8949318acfd1b5389ca251541c204752851683115253078b83f53944cdd169b1174a53946d12a75789fbf429e631b13f22cea46c93cc4a0a2294941444eb3f4c9ec1fe2f072628d850923417ec557f0b)
(k 7 11 0x21245a5c5492358a5246e2aaf048d6e8b9f88b13e738d93f2a48da2c5688b7eca495a2a8382fc44a2bc44f9174191a26990fda1a3683c5d5e116bf116af0a1d3daa116bf2bcf615f4f1ae5fa2c7ba9c57ad56f2914346d5b1707f47c4b89e3fcfd6e2446d12798a2a7f12a3551b9891b8aa2d7e35cbf2a4b8943949e22e5433f6828157a65270b))))))))
(br 139
(br 97
(br 84
(k 6 8 0x43916f70ee7da4c3ad133ed26a11f646deebf091bf507588751fa889fe2a9b051c566e1471141c50bf6521464712e1f65b43c8cf7131959317d9ce36a7)
(k 7 11 0x113226a1092bf53744d628f11e23e364fde223c589fe2a5da6c8a9eebf16247cf73887723c933ddfa47c75a3c7b82ec962afb3f8f71071f71b9a90f28ceb469414a5fab150828cad3fc54f75f81fd5b1511651915224fe46cf341d1f0bafd4bac536811d63ae3e23451a6e2a0fb3fab5ee252772369b5d9093dd2512e7b8e6253095191f111362ee130711f8ca6ac1136444a89c495ab6c19ac6d4e95))
(br 93
(br 74
(k 7 13 0xeb1f6679d7113cc53b042fde610a4cc24eb24475932a1838a71d7072fc41dd6679ce232920e2a2eb9288527e2fcfb7ba129911f75a8e22b909b47d4328e2250d0b26a85a9d822a2a714ec125a990d62347598a8e0ef120e7d89729e1e182a718248947074f891252246626d10e39b057f1b17e41c36afd3e3cd232248fa5c4fbad3646c1ce375306d4f91f4490739ccc83a37232368491f60a8d4ed5)
(k 7 11 0x8dbec1facfa9867bf64679a6c2658246d42bf1e22167ec6d821b460891cd66291225aaa712520f1b132f1143839255264648dd6d54d8a4a4b1b3c42460e60b557e3c41339aa25e228636c107d1b5324d531488464da3fc8c8ca6b3344b554e47d070889dc6b8fa0e44a8c849e2a0a229915184a820d636a448d88b55729f))
(br 81
(br 103
(k 6 9 0x4da05272123990709b7ec250249448a54568af4d9255fa065226eaf22c9509a3892abf29de30b13718313478713f48b2b5364442051e2258256bf5aeeb)
(br 95
(k 7 12 0x9f236a90735489f21c1c7da3621241e524d6631b539da2869ea8309464a18d72941c6a9e24ee363564f31858fd3ec42e52f3035a354e27d271b8a9b47d91b1f67f8a8fb07545c6d4e7681c526810ea409e21d5aa8b1fe16c1)
(k 7 12 0x8106394a84d70711b205425cbec8d9157d91545a3c46c85bc51210ba091b3f6524de2a8940a6c236a136871285820f17e9d512a708927e7f2bc7ed2e523f41b623157d88127c952a21c6624955eed1514a51260a2a0e28f548891ad3eb1182478c12255e3052a0714391e6d0714391ec154a9e360f1252fd44c7ca0a361fa815ac5498bb49aa4ea8a5246e2a0e28f5495b4fac5d6d7)))
(br 77
(k 7 11 0x13e9f9fa0cea922c9f5ac6d0f1378a895236ed5a843244731fc46ce26aaa44fdaa9f58bac29d0b45636bf12e8789bbf43c64a7ea22b9102ad75b3c3f61646e468993f2931522a7f27f0b798fd46d0744d3e3b4b129c42dfa3fc1c3ecf339c54538f30eb113f4d558c8d5203fc2444bf5e7293b479a263cc4c8bafd448fd83c2c56a0e3edfacf20e7d8236536d79c5502af)
(k 7 11 0x3ec5a8c13548f58b5c8d87e9aaf722a4c5ef1b5f83f62a8f1ee5bd4f1b5787e962cf758fb07f8aa3cd779a2c7e9827d9e63f5d629cd711e2b440a25aef311b5391b20512102fd46cf760a2afb57857bf45cbdc133253f44fc45724c47eb05112e48156bad9e494fd1e2c11ee4fc6c9393111f113f5ee09198bdd158dbec8d91557bcd7e93)))))
(br 84
(br 149
(br 83
(k 7 9 0xd726457ca42bdfa87a369b1165788b2be2a355ee10e3d9cc454c157a4e36fb0e61fcaf949297ea1e182931ec5148fccc76c3e72970a18aa0e60a62738db0c5093343d8223d1b3549ab06325151b11f87b56624551b1228f93398943079488f14247ca44893f57d1f9988f5ac6c6ac3e22d3)
(k 7 13 0x3fabc43a5276b0c3f88b20dee4a54b47c88a52f349853e52f32167b91549bed5e25c1d516f71113ccee4451547a4da623e46e529361ab4859114c90b28a132511ecf3444fe49c55f6454b53b5a64fcd31fa9712f0f22a879fd869b1da3b50b458aba1f0b2223ece26aac4ed4d8af1155bbb5a6304eb11588cdc88a1687b549f899bce2a75ca526d7))
(br 159
(br 83
(br 125
(k 6 9 0x12344488a321119ba8d078a9cc9cbfcd513949863458873547e90eaf9ec7eb043b68a999227ea64e61bc439cc7b26a9198d471b)
(k 7 11 0x17e4a53583cc4a147c1c46d0e2c14383ab0516d71063989911f5bca52611b8393246e7641e533113625c7d470b1fe41e521469b9189b87b14739ada849c8e7312731f8db0c445078aa1e1315ba0e73262d514329858872628393347cd78898c446e67311f1296ba3f11b992c35cea4c4f23e8c1264e63b13135d1f88a6e36d3))
(br 95
(k 6 12 0x424c3222fb25226c99a2c579164a5d683131445294ca661ee9e7da8ceb0b1290fb39c65117580fe999eceb94c4586f716e1d72983982ed)
(k 7 11 0xed07f7dabc11b3ae5307305da3ed26c3088b0dee34e2a1423eb4e161a70b3ac859d6838f8262754a5070b838f71fe1fc938aabdf6ad1158383f66f09858498f33fc55f66983fc547e8677990751ac5869b1163fdf63acfb4980e26ac2536f33ac4d946fb5888db4cfb3addad7)))
(br 83
(k 7 11 0x119109609fb232228392320f0b7eca422da62bcf77da3c42c42cdb092770f69b543ee46272af838af23d8228c51c8c6194707087618791d5260e28751b049e48c4d89b6988751887354a323ce707113498d3478a334d0ec1a989b182d34f87dc8d3107551b05171b)
(k 7 11 0xfe56bec48d07858d576a6c4591f4987b23e89ab5ee35489b05dad301ee3707305da4a52646ceb2372911646cfb43a52f7568fd34c83a630f1da8fc6d36c31293cc20c9b22d5e7525279a4e164250b3ac6aa4e75a36fb588a341c7d9d6d576b5c204ea1fa569824a51eeb7b907305dabf))))
(br 79
(br 154
(br 103
(k 6 9 0x12314f0b20e49456ce6168993734c569831384a040daa72128885b89ab5a60ad99c4434d5a929db1375a3c2be1641cfd5d9d6b92568f933839a608f99c45d617253bf4a330616f1)
(br 157
(k 6 11 0x42cbf13142c6a91ef75680db0944d0f478738d8449b5aac153b4c5f8bf29e0e2fde241c84afc48912a76a848afc28e4b073f484b5572bb)
(k 7 13 0xadb56261eed595b4c2e5daeb1ee142af2e5da182d353c6c1ab0f958f19192383876a1307182a78daec2fdd646c14d7253ccd763dcbb1aaa769883b548fccc1ab0f95b4c34c9b6ac4c2edaa1ae5f8b1479731144e662e489b55daeb0ed6990726d7630460aed4f1b31d7c225ae0fa83ac4bf7581ab0f958224db3d56e36a76991b29c3054e3052af117e2373353b544cdaa51ae57687)))
(br 105
(k 7 12 0x1190c1398c122a67ab51e2a70f12367c4d0b409e33910b454e62830f479e32510b409718c8a12048fa09e2fd0a7878ed29e26d546c11e634986aa6d7623e8f0e71b15a26582f1142488916091f36b554e3c59f11)
(k 7 13 0x5b8b8a8288a2a788f167c2d5e2e4732bcf144e1e8da6c44e8288a8e26e2a7b9da08758c45ae2e4ad3045cc459eeb23641dfe43c8abf488c6c2c93d4abc4838913f4eb88b55362231b1fa88a3eff07d22532f120e889fa46cfd4d85466288a4446511319b63ed553911164a08b18ca22d50fd42d1f78a828c9650db3d88a6572bb)))
(br 83
(k 7 11 0x3dc31c6c879ee8da4c1ce7e78a1e8da6c1f5e2444f63c478c444c5e30711f8cc6d321eeff1ff1b5b8f123288bfc9a9cd8241c98c2d1f3dc26a91318e71b0c19aa62236638fc3daabb12e3f9414c5111fec187860a5c3066a738db0c4c62a9291543d8283898a3f0778821c7560cd48fca6364fd1f1e260c4c99c1c3063298c3daad3)
(br 91
(k 6 11 0xa090b43d1b98861c3d1b22cbb3ae2242d82990d38f898c9d0f8588b25c45a4c7f116758a85a9f7317bab45d888aec8fa5e36758eb236972ee1e9b)
(k 7 10 0x3ad0f0f13ccfeb513226c93569074556ad30ed3ed3634c78a227f4c879a5d6a3ac889253ed367f13647b4c9756b3c949da8aa2234c879118a9fd5ac3035a662221e83a36850b946e224450778a648fb55361fc7fb04759727fc44a89fe3ae530746d42bb))))))))))
(br 96
(br 94
(br 101
(br 83
(k 7 12 0x4c5190fd3acf146e6223e332b216548899ace43f8ab3c6621e3351e24b3e8ff48c7f95925cac91c5c7b84b28e663c67b3547c3c5492326b134c4fe464fd2a63624689a3c989fe1e48c789531375a7c43e3626b1b4ac98c8de22326b3ed3a276919acfb26a7d7faec8593542e360e71b3aea64d48ac6487c2e462332345d0b26a97c6c8dc3e66d7)
(br 79
(br 118
(k 6 8 0x18cd344c6c34d131511b34cf247cc44e9323fd1b2267f9fcd344c84236893286b236938ff434e869ccd1f09)
(k 7 14 0x48519418fe5d0f6464d72310544d093fa2c3be1261242898891fe1e28d0f1fe120f187a366f09196c83879d69911393a368ba388920c3c9323bc552a4de8f3ac1bd1e49d0f41a8c3f51e8b109329fe66b1044d544264e69d044cc653a2924ca25fe48c4588969d1c8d9ac4c923458ef34cdf3347c542ad524e89d4c8994649ac252a2129d3fd130b143449332648b4e89a93191a55e20999ca25febb))
(br 85
(k 6 8 0xfb09cbb47d7fa1c34dda87a5c2129d245da4ad1343d8625ca4a72913e9fc51c849f43f8959fe1ec35884b3fc4264e9a9a67d7b91b22b39425da8f)
(br 81
(k 7 12 0x10758c843bd63192a677c54aa9134550ba08b142e329111e20cfe30dde23277c8cff8a9530fe439321e2753ebbe1610ba18ef3fcd64551b478fa69265db390b23f91e2128f0fe26a83244ee0fa37986ef0df1747ccd62274ff8a87d1fe170f0f13f8789bc1be769a9de1e0fe37ccc1f4df1b13b277789c9f5febb)
(k 7 9 0x41c8cc2d0f10eff12eef084a0d76465161061bcff438ff3c4febb4c81fe1ec3083938879fdde43cf78ca651eb122a999153f90b065186751bd131b1ae7da752e21f09133ac8fe8cc5451e1e2128335c3fc3e66b110f9cbdd1ea9)))))
(br 107
(br 93
(k 7 11 0x266ef44a5c92a32465de3bd129915e950ef4ba842be42879213f4e642c45dfa225df59113359990f91a9c29d124c853cd63212e54cd34cd16a1089a9a9e72ff041ac52e4252a246832464aabd3248c8ca647ea1e8d9059c91b8490f46c8dcce328953b54132379ec870de438f6a79191524699c24538e25bc84eb398999bc991fe8b699194244ce1290974244eb93869d4e1e6f23e87a7ea9c8d069d)
(k 7 13 0x33c8a99e858cf42dfa7308f2332f3fd4e5050b57ccc465214b8909fa979fa4e27ea9c24548cf40c855e832126a885a2c7324242c7b22e129d1fa33e12d5085a25171b4f88b46d6e2163da244259ed557bcc859624e890c1c67c15aa5b91b48c4e90f6aa0c7ea0a4cd5346d39859cd4eeb0895488908385a656e0ff152123f8ca8d9ff0b4f88b20a8a91985a7c4c90b45add3ad3))
(br 83
(br 93
(br 68
(k 6 10 0xb716e4d60f6f0de918aca847d3ecc618c31c658647c4c5faef39c6c46e6a47cfb16e7d909235a43ed4e72ff10742d1b2169ac3c91bf6623f5358493121e999f48dc7c27e638dbee32d5)
(k 7 11 0x3ed6f2111535a3f390838f9f70906b47cfb328e3191239891b42cff263230eb351413a90f1f8c87d28e91994aca829a9844d6365184a547890f3ad1b1079abc4f23bd0b0ff77c548a9e67248d253f4779239ac1c859fa4cca31cddf1b84846eb3150f638a7632a111b242ff3e90624b0912b50a3f392362dde26acc61650491bc498a42a0a85fa3fc4ce3e95bc41ccfb1b7783fe2a791fe46cff8a9f63299))
(br 65
(k 6 10 0x12126b3943c4251927f316a84cb54a99cc2c3fa1eab15b2ae662ae1e1fa78a5c479e2af12e23cab3fc3e56c308b1fa97256af998af1cc9d1fad59fbec1aa899a90f549357e878a731f4fe16eb)
(br 79
(k 5 7 0x1e44d50b34a743989e9b47eccd163fa849185b9532111339898e6eb)
(br 135
(k 7 10 0x26ad53d85bcf4ed47e360967f1ec3e94287859314e5d6a308f1fc979988f25e26ab1de89877d2c77bc4f626b13558fd0a61d8c7351559aaa713131465399ac7e3646d394c446d398fcd5d611eaf0c60fa76cd4f69725e9c8ab272f1259fe56c3)
(k 6 9 0x11942444c738d87399aaceb2467d9235786b41c9ac4e66425198d9d6c30a9909d60f349558779fa3ad1b9ad2498aa5861fb41237358ccac3fa3e5187112ea91fe1ccaa96e368961847e2685a25d739)))))
(br 80
(br 93
(br 119
(k 6 9 0x10f6186f8c83b92e154df3384a744ca322646f9c86f3b5594d6131b0971fc1da8e72ff043d17accc484cd4c211b84cd461ce53af1)
(k 7 10 0x45d1b11b266f19a9db0f10f4e95642c9ac3de28312e3f53e414ff424fe2829ace437c64ac92b093b88ca744c93537bc4ab41c7c56445ce4e256490a649189d9ac252a1867e8ab699dc7f9fe4a4249abc49087f9aaad0707236558713f64242cfd8488dd1c67c8cff08b38a4a419be32fb))
(br 103
(k 6 9 0x20c242d54b8d545bcceb25677a262128f212f111989b553ed3077a1c8b1a6879d6834e92b12b41c3de24cc95b4d1ec32268c92220e1e425e610b9ba0d0744c89a3c8a89d85bbe72a3)
(k 7 12 0x8f91f2b0ff8a9fc85899bbe367fa2444c34c1e429d212ed2728a88ca2d3a43ddaa310b1ff153f88f46cd53fd124848dc25da9f11e4f87d3ed224d4ff3dc7987d4268e7fc54fe1fe8b4e8d33ac7f13e41aa43f90687c25daab1527793369a1e3acd31a6978f820d2e69c84a32570f10f4790e3ad071f21e35887a1dde0963dc3d1e22c9741ccd3a7b91b10620e1f210ef998ef87c25dac3)))
(k 6 8 0x2dcaf42445662274cf8ca12d330c16f0b848cf0eb0b8ca8c8d9e223e8dd648dcd6324d51b11b9abc612bb)))))
(br 119
(br 118
(br 132
(k 6 9 0x1729f43c27d395cc2c329431b21e50b0c8d93746d42d3050cce0e13ebfa18995c9212e44fa8636bb093a37395196227493a365ca65762671727254d41a1c9c4cd35aac6d3ecb)
(k 7 13 0x49c658a385c5426546142995dc6c7f84cd554e354a923eb98587fcac28d331b236c5095a87052661e8dae5762a50f6182768f3551b87a9da62ec8d91b5ca7c2648783a2a2661682a8d97390a187a362367fa0a9f28444d3a2650f6a85650f0f8da9da621f4b4ac95a85864ac50e0a9d1431b0c528532ff5d85da649f236a30ff4c89f2ed621334351c159721))
(br 106
(k 7 10 0x29c87a733347c908a19cb3c43c4d5fad7538d713e6ba746bac6661fe872663f1b1312b29ac661e2e450a628fa9e730b15e5f8147134c90545c859ef313e4cc21d422663ea34e889a8d9e4ac4fc6c2647590c1c0df33909218fc14243234c91b4fc4c48d359d84fcec872d898a7a8725c3d4ed3)
(br 130
(br 133
(k 6 10 0xa34e97339266578871cd4622e8797e27d1f56a8d0214e9912587a0c65ccc4c90220e6aa34e8282a9a05472d08915e814fcd573092862666214244a7cb1266562663e659354b48bcc456c7d46f1)
(br 93
(k 7 12 0x49c3c62e4c61e2650993d6c496424860e485258789d2c469a7c4853a465215ca664e0995c9ff2195d1c26676a18265732179c7c4e493a3284cd45893e2e93253987214e8972322c8a19bc83a56564939be866390a64ae9099a82da24a0a447f90a7d722249923f5d0b94e93950892a2f6944cd5e24e492925555329c8632ae9f5cc85ff33)
(br 101
(k 6 9 0x20484a32610b2548519764248451ce5029914654b0c23e1e23c409e28b212909fc9391748519aa94187a8e66b1099bc61e34c4f89f5ccce42c5)
(k 7 10 0x2c51f272cf18a8f845c840f69d2e64e89c259ef3079a8d9e1469d33c226759ca5623c1ede26d2a61ea702d917354e9fe78ab666c32728c834a3d860b339465215c8c30b644a7e3e13a78972990a94e92b47b0c2665f1f538b929c9090f1e3139ca7d8a1868ca12ad2262e4f195a9d9ed3))))
(br 88
(br 101
(k 7 10 0x46c9d246f12d8a3a665b47c3c848849328f30e1e22a84a3c8493a424ca4950978a7e667f08cbf64679a36237593c51924278c1c4ed554f95a79c26668b092bc4ff4c89aa0d3a3c478a253ebb21e8b878cd63641d0f918a0c8e2a4644cc8c84a1f4110943cd4878656bc5e6645c991598da1e16a3)
(k 7 11 0xd72dd214242dd8a8b15a798a713584879a2f5932891a1cf32aa78c5cb6d78da16a310687847abe564250f10278a8c8a847cce128b56b0c8d828e1e7fa37358c9257888313584bc4ff0aca6b334b87751c6daebb))
(k 7 12 0x1213c479997091461133369c7c659a6c5272788b9266cb1e279a2ea384c2c15a65a3ea34eb0c30c84b4d5a4e456d0b96c2485bc546cf05b51887942c31fed33cccb8a87b0b641a1ec3087cacb644cd6d3538454b953b4d8a1724cdfe78865ce50f3cca72d8950d68121e9cbc41ae2aff0d6b93aa8e16069a87213f8f637c3c24e471ae8e8fc244aa2e23e6d2561e47e16f11338abfd7699)))))
(br 84
(br 136
(br 149
(br 83
(k 6 9 0x7fb0ccb09f21c8f99b4c3d8a139906eb0d57e89f2e441b55d77521e43d1b658ff46d861729320dd646c8f93f3323eeb43da75b1da34d0e27e2e1960a1ab311d699c64ea8b)
(k 7 12 0x3cceb083588b9798ad314b949abc459265cadc11ec54c91f1328f0d523d2622d3a1e73746c8f62a7e6676b4c4987d4e86d768fb23687bb5720ea8b2fa8c9f44790f41a643ccfe8d88357bec50bb58aab13a21c8311f82a4c20d3aed50b0c4786b91e932667f8a93324e87a66162648b24c3f9069f13299a3d6243c87d3c87c5c25c8b4f92743d1e5f5053fccd8acb))
(br 139
(k 7 10 0x5fa26ab3ac62a2acb133658cb4983fa7586ad0a727c4e94e62a5c51a668f18a998799ea2a9365c3c5f9963ae3e28a9aaaccb628bf262cb8abcc28e362c4a724df614999a6a23c50b567aa77585bd3347ac44c93ea724d96d7)
(br 154
(k 7 11 0x32e1e7baac2fdd6798205ae89a7da617e50996ab3eccc3de0a2ad430917e6596213ebf1193ab5e161967983ac4d573362a2c4e89d22641bdd42274b165b0c8d828a4cb127ebe34c4f9af1b42c47e1e6bbad0e1e465a168d8d747dd7193a875a0cad19675a7c8f8d3629d60aa7)
(br 144
(k 6 9 0xc517eed1ae5fccc539da62944156973e8799fdf6274c5458b72c49f1167553994768b16594e34cfb0b2cb628fb29d730508aa4c61a746b8eb4fa9cd21d6a76a8ab14f0f27ddaa1)
(k 7 9 0x2fcd714e2fd470b10641d1f5691b53b0c42e0e52d4e414998f91b6bb4c4dd1626e832fe1630cbf11658b5e36f318627cc38f9331ee4ea6447d3eed5f841ac5ae2848db5d310ea465331f53bac35d6207b79afc20d4ed74c83aab4f31fed749853a0cad3cd86fb)))))
(br 118
(k 7 10 0xfb03acae0ab711b1270f95aac7d91f21e43e0b2b5590f2370569b147d8f234c9b8c334e571b82a9c1c46d10675558c309f8db4ca326a227358dc3d4e2ad7e30d1713e30c83aae1f3550c243fd131fe82a269f6989cbec4e44fd0e0a7721e50e0a8355861cacfb0ab24e1e4fc4c27586559aa8350887a267dda413f1b8f9397dc14959f66a8959271b3561e4fa854e3ac75a7d7f21)
(br 106
(k 7 11 0x45b4c4eaac24da6558fb4e44fd0709859eeb90f311951bec8ba428cbad6228c41946eb8fa16d7232828832628fc3c4590ed75188488b8db5df64ec98a32752430513543d0b26b1798820e7b0f9091f42e32d775889c844c92182c7c84882927218f9d423f3b46e1246d1f82a7c8c91f98a5690849d7d3b256879ac3da6a7)
(br 130
(br 144
(k 7 11 0x4594ecb1865c8fb3cd7e27c5f89bbcd2b3f93e9d659471f6831969f1267fcad4f3305c8ef338397e2fdd629c3fe66ab08357a4df6236a76984b932ab10687a4c69a360aa8120e651b6669f65b14618d36297e34c55926fb5c895b0c4ae5e8db4d4f1f)
(br 156
(k 7 10 0x1070559a6c545c4c7b8932766615389a368b62b2c659eec308f3fe2616f41e675513f5b8da9c3ee163ecd3628eb18b1b53cfc20d3246d4e32cc321e57b1430e6a43d267fa9e661a6a73edee284c52645bbec87a9e172b)
(k 7 12 0x47d171431475563713998cb7b8a11974385cd43792f49830c93acab4699f7471d62fc3ee66a71271f8dd567e133659d634c17c9f99b2d265114e13f1b3acf713f3365ac66a13a539fe6196e0af998c5539335163f1b499449915647a8a514b62ddd6b195c648fa1e212cb9385fa0428e167d9d679cde7e11ecb19653d142658aab958bf29c55887bdd334790b3dc87a66c540b2e2f31)))
(br 88
(br 154
(k 7 12 0x90c1d1623c87c1cff4acfaab0419f4262848f28ca26367f9d586a70a70fa45d4e5b5191729dd6d7126448c34e8ab3fc6ba9cfa1d68dc1d0b1570f236939d67b89f23cab28c9387c5e624cc9f04796e361f5570f23685a66d78487122499a3c9d13e30d06459d632cb)
(k 7 10 0xf323290aac3e8eb3293e1471b87a9c4552124df642441c85e626efb23214f3f45ccb1b51895a2e6510653c844cdf685c65d6d71e61471b3adae16cab25aa324e1e42d1b1570f21f1995887c548da1f470be3793e1f47993e653fcce42cb1ae65855cae1e236d78487d9fe1ff2b3ee36a70ca799d61471b7db5c1fe9322ce21551248c879fe3d3e8878c6a32669f32b2e4365))
(k 6 9 0x21622d174cd0f62cb46b8b98f88b45c41d13699972d62c8461855b1487a167bb2e2f310d70bf1e8a2cbaaa5a859ef09))))))
(br 139
(br 79
(br 101
(k 7 13 0x2ec759098dbb40eb118a884a235b24d33588448ee9d2e57655543157310ab2e4aadbc8649884995766376c9c8889aac44788ea1c1411eeb958656b87587c466719091a66a72ee2211999a3d62fd09ad0cd784844a8c53aae630b0b94b8888eeb922e4e1da9948445c46362229d12244ae576172811728ccd50504ce3232d14ea2933328b5b40c461ec5)
(br 93
(k 7 11 0x1094d4feb920a76949628d5444f326a4ce2276c1c28699cd60a7684cd42451335094e232b5c9dc8c89126692132a1928a121c82a22915c91b10e991313189aa471f7eb552abf2623b48ac46564c6362231920a76c2cc5a9890a364860f050ded52ae839ab3515b4ad422e4856287f8fc46661fa62c1c62c6e46a7)
(br 85
(k 7 11 0xf31162991f1137b8ff2b3bab48988b628ed3fa8433ced121408fec5838cf3b4c53bae444dee4cc89bdd623ad9e264b91114d5ef1362a3c55e661470b9389d3163608f2dc4deebf1d6135509ce3607f58883a365d82d648392b8dcd4316b6959d711998f73ae26a7)
(k 6 9 0x173437ba36bf35c426168d8bf5c91326e6ab5d16f3256898445272b22313478735383f485c6d4e7312747a4daeeb1273cd1b0ea2370940c2d7e2b6eb22a58c6daea3))))
(br 64
(br 85
(k 7 9 0x3dcef0f266769ee8f051c2c4c9fde6bf0cbac8cb23e922928f132cb878991331179b143c9350f72c8f311a491f13abf0eecf0ee239fc8f84ab43ce6675a161fa93c45ee213051d67dc459e1fa32e1e79c458a43c87a4f2b425dab9)
(k 7 11 0x65ac432c2e6167d916263054d5eebf499411e23c9497ec444592633d1f3561ab44c9e63cc315e6bf23c85b5c7e8b935e42fb4988f61abc30ccf5688fa2a2e61667ab49a90985bcd7e0ea9a9262766685c3d9626a7119efd2128fa2a67afc22465c256267995aea3))
(br 74
(k 7 11 0x14479464b90bb3c853946eb2ee3223e7daed72cf0b97990b6b8b93c43ed1f5c9e3235d875b3ca743c49bcc6794ed71154f6f6bb0a3938bb46dfa47e327588a642bc6ba9d1635c35e46995193146457947111e6266a198e22871ae518fe53a6576d5)
(br 76
(k 5 6 0x21689232cb2fc799ae1da6d5da846597e2757623cbb3cd56c5)
(br 88
(k 6 8 0x7f4cd0b0fe4cd1ec320e7daec23c47ab4f355b1491a6a88949157194888f53d5aa72327e8c58d9194e853cad1ecb)
(br 106
(k 5 8 0xa301c692bb4eafca12328585dc650943a9c48899aed7e46542ab)
(k 7 13 0x9d29cbb3144e89d8c8a13ca4c6787f5697e4d4915398aab19629cbb9a8a7285fa3f8a12ad8a6915a464f15391523cc5176bf17e47a9d5635cc51197d9d6a7679d430d5a44d7e6585faad4e0ad284fe425195fd6ca732d762332b2fc95a9c75b5d9e13a930d2227578caad8a17e55d1b538d22eaac8da4e17050c553865c6c5f90965a752617e39a227942556ed)))))))
(br 79
(br 154
(br 118
(k 7 9 0x55c2c41cf31b142878eb46c7f91b82b2d1321156414792254e10e315570b0d2274b23fc51c6d130565875c1c5d9d655c3c32d0e55c2c3ae1e315438595531465d0e37055cce491a168992344c44c6d4e48d1308fabc9c2260b1b65887a4f131972308182c6d7234c89aac5591369c6d4309)
(br 83
(br 106
(k 5 7 0x9d0c29513a50867b4d2a391a62ed2b090eb1b522b919e18d7624709087a0c3d1346da689)
(br 88
(k 6 10 0x7f7887918cc58d862bc48f87b2c46cf743d0a48a123dd0f2b31b348f2ab0851d455ab6323c512eb)
(br 130
(k 7 14 0x4651b85bac65839bdd0f858508897b98c34b163624dd75307912b18b5b8d9a5560c262a84144474e922b905648e638da5683a3e895d92b41dd6274629a47922597330c58d862b2e1e274b923dd71313a11e9d13aad236c53483aa3cf211f34a3c4991e6ba3eadc6d12d3)
(k 7 10 0x4ec64559e41231b5592b123335d83cc7dd6b9236898bb22699aac56b4c2ad5a4abae3224475ab475a54f2236ab12299aec20c938fbad7275126898ad698c62e4a2508cb3acd343828666bb17665a36d313a47972ebaf91b1223fccc75a3c569731f21e998f18db146998a2e93d2aa855669))))
(br 132
(k 7 12 0x35cbf8dccccf09d2e47b93a4cd62ad28626ab1ae4dc5f912d50f6b967bcc0c2afa18f3508af20c9d14699ae45c942ab898b908b998cf51a049988151a757e26e812751b6bc2c28430a557ebb02aa25622e49d1762d9162b4893fac66620c0a6ab3a93aad0a340a5459d433a8369fc751ad02b9097358f1989ae3c4b937a2616cb10623ca1898931d44c502892ed961d5aed3)
(br 69
(k 7 10 0x274a3a668f58b2c42ccf2ecb2bf2224163223333266cb5893913a2c475559af1985ab424b075d90520ed567a8442da62ecd5508cf11b40c2dae0c6b11075d89d3c4d399c1596890cb8d865c6e22233372ae79a0e1624265cce0e20a0d339559e72723299c6e26c5)
(br 55
(k 6 8 0x65c3d1b42c758c5658cb698cb58cec1970f62a166abcc47e1e47de6759191e28923eb9858a332ceb1024e89d5cc2c225966bb4e4a2ec13b1b8cafc1d49d5f976b9112478894087f224c55cb2e6705)
(k 7 11 0xd32ed2ad520449976691a632d022edaa89089215962155ab121e8d849d0f4197f0b5187bafc3c572cf758a11aabf5d905355a61064ad641fed72fe3683d245d91bacae46a8d3478788f2cf3ce931111335cbf5190f47cabafd762ec55e0abf35dd62748f414d569c666661))))))
(br 144
(br 118
(k 6 10 0x758ab899fc41a26d30eb5b91f0e6328ab3686d8da85a6a717644dd6bf0ff5d90f3fda64dca78d84caae26c51fe19455c4cff153a1c144f687099393169844c144cc4c8dbfd8acb)
(br 130
(k 7 11 0xcf24abb0d38f99ed711b4cd3a6782664b195dafc49d19998f30febb8fae48c9322747fa243fcb93793269d1d762e42a8653fac4939273f9a61fcd345a7666cb17618c938d8b77588fc6c659fe661af1b13244a371f69a9c22c734c899ae48da66a75d84ca9da62044ccde89116419a699a6596c5)
(br 106
(k 6 9 0x212f33ac67a847991b4cd3a44cf3678fd13248d2b195dafc226eb678530de91119368ea995dae4466361fa8ccac7ea33330998cc8d762dc4cbf489a3f197590911fa091b91a65a6a7)
(br 136
(k 7 9 0x509a45dae46597233cbb2c4a650c24266594257e628c5424679766950a2c5891b6ba3e3f48fb4d4234d1b8488fa445d9d6a15ca9ca38d3316662fcd71a6a72545d99655b145d8bb3ae3e47d8ab9a085597669cf429da6175571505d55b154299)
(k 7 10 0x32cb93fc5f973131d669a9c32e1232e1e7faec32e1e34c5c9ff3389b1434d4e2ed7e8999644de7151565d8ab3fd25699d644de71f1e6758899fe99628ff233411021653a832324ce12650939966e8d8997fa244cb15960fe6521e8daac55bad4eb1)))))
(br 118
(k 7 9 0x41d0542c8593746e0a42c85a0ad320aeb53834cc58dc1493c2d9617655c3c96c2c9396e85848c6d0f6295f56462907712cc1573390d38d8d3878b70f24cb4dd611f1b23675ac493a36759659643c82c6d8a43c69bac1a6732acda995085947c659771b43c8f8c647cfe5bbad7311)
(br 76
(br 136
(k 7 12 0x1070b06d67a8487a36a711b43e7250502a4b1425542284c50fd35c7d721cc3c63f3311b39d654ebb099b16363148598a5d8fe592c64e217591634387b2c14993b15565c8c58dbcc4191e2ed42524a99cc8d9e2511435953b4c588f1679418f850bc447e327e91f3fae666eb)
(k 7 11 0x1568d9e243ceb8cd64899fe44da67ea32d52b21ff2734c5b9a6f71022e56f0b16e40b16722dc62a066216e7fd751b14e5d8a769a445d8bb29e362b2a77b9b45bbae33051021ef2734c7bb16262ecd318acb8786b98a50a3f3924e5cbce1647c6993955bdd0f176fd08f2e5ee8fbae3341))
(br 83
(k 7 11 0x13152443cebacc6443d963f47f1171b0fe21a930f558f110aab2e4284d3595d8751e4ac878d7672a49a5a61fa8c9a68729234cf24cd1f8c972751a6cf75c445c87f34c8ca72f70938c9a64e51948c6c225a63dcabcce32ebae824d8b391e428ab27b9d7190f17588cc6d268936c14759fa44c9cc15a61a6951a62ecd34a8832eca0a0ad3449b632d5)
(br 69
(k 6 9 0x217311d6acc64d50d392a6233d0b0b724e268db16721b4eb2b31b8cc14236f319e8f0b2564d283628829e61fd56590f3858eb10647aad6279568eb214f307f3ad9e5d9642acba349b54311)
(k 7 11 0x6b996b108144848c65630517669b545d99e2365db2d6234daa3c475c660a56444e8262d24a0c648cb54a0840b2e6234c933ac6d8cc146a8bb32c79c2c2055ad31a6b226ef3a48cb12abb33c2b5a6659d7058cc466661)))))))
(br 74
(br 106
(k 7 11 0x1e6bf16e46cd33acf349c7c2331f699223ac282752663ed3879aea708b798a329da61aea329dd6cf2325c84eafc91a66d710f1f848752468fc654e34c931314f54e49daf2323eff4caec5d96e3cc265aebb5788793343e1669cc4859a69912669869c7cea21ca3a6443cd44c90f1f5dc654f2b)
(k 7 12 0x56b0c909e2cf0b94999e12667abc67ae6561762dd4f092e419ea73c8bb29caf2dc78b3e325ccaceb1113d4554243cf310f5b85bbcd4669c7c32cd36ba9c48d0f3ed1f5c85f9967dc551f7faee8243c65bdc2e61ebb21f1f23e79c2c2be165399e525415da2a16f3d456fa24f371771b19e5dae6ca0f223a4c85a32a7232b73ac465699))
(br 98
(k 6 9 0x20ab71da1f6a1888cf82aacb11424e91b2ad63190af2de0a4dd1b58a24588eb44d6e22282a751b5d8772fc5f0cf131f689a0d5699)
(br 83
(k 7 11 0x2ae66390bb35c721f4999c53a50b543e9223aac4559133ed621a7473a8ab23683b557646daf090ff354ab24635e368998c6a9567f9a8751f6ab27ad52c4899397dbb56e0cad52c4a17e86ba745599ea1699a43ecff5b99e1feb71fe938291b3fd6289)
(br 80
(k 6 10 0x1fd569d0d2930f34985f9a556bb15634e6ecf1066197e2fcc324a935d8ab1f683a759f0519e11b3fcdb2520d76991565f8919a71141d9ed51f68992734e56ed)
(k 7 11 0x79c44ed414c32644ca2a245daa30de49c48c665e0b241a74fe2edfeb1067aad2226a44cfb93a32ab076c4e8eb74e8911564ea0d3241448aac83909938fb266d58ca74276467d8fb46d238c9fa995dafc46c828894cbecf35788888379b3d461ab3320acf0e23fda6bb2dd3ad7))))))))))
(br 120
(br 94
(br 101
(br 117
(k 6 10 0x8989f82ccc2653e87a9c2c31341cfe137134165e11b9aa4e7ed1c1fe0a7eccd3e27c7f29e1eb10f2838919e61ebb)
(br 131
(k 7 10 0x30d091de3be529a834987353bcd7331fa4f93587932a7109949098d8979de9acf61e3f494bbc4ea127f99ac49489f3bca31fe66265a613f338dc2c9591b519a621f2b48494bbc2c4fb359989ad3d33424948a73c9333143646bb)
(br 145
(k 7 11 0x42459e7259e1f331471fd33878a0a7a99a7ca2b12724ce327e87eccd3e0f2fd87a9c8787fa98d39590f12f1b7790926286a649ca127d4fc2c8c829c991f4bf4f85a127f884d9c3ccc61e4249f43e1abb)
(k 7 9 0x435ef2721b2b1434ae7a2766626b2b7bc3c4a52224eb74cc2c8c92b8692b1197b93b3387825aec9d29cc38d90f09d4ca7c51bbe175b0999e61e13e4a5df1b1323cc3d764a49490f84a043e87d4f94e7907310cd3a392746cd35ba661731))))
(br 93
(br 83
(k 6 9 0x12e46ceb48e721873548c77a6aa3135ac9c60e0f7297ea848da0e47c779fb3312998c6cde3bc8dcac4a6373f14790a53077f91b3ad6e1c498a1ab71659890794c2c94c6494bf64699)
(br 77
(k 7 11 0x213070ef46bf41bc84c8cea524833eb5450447d6eb59ca3247d4145e52910ef9ca0e1df297ea845065647e720ff1f9088fa37659891b107079488b9a71f46cde09f97e1731107073ad6e252fd13f378fe579176790f4fcbf43119426864e48bca5fb1f186848a2d65298bc1e4699)
(k 7 12 0x2dd07252fd26442dde12e4a4f6ef8d9350bf291322d51794c7c45d1b94bbdfa48d294d49c9329a87fac9c4aca124f53216aa7bf49994a5430dfa4c92b4853528c771a64266acf2e92926735485fe8326230e6a1ec99a36a32aa9994bbe0ea1)))
(br 83
(k 7 10 0xfd354b70b73f5721cc834cc8c83a47131fa6a9318d89ca53132167e92e4d4ff3383aac4e44e666246d5abc2d061234c5ab0b46e1ea312b1d6362349b2bc87a8e0e12346c468f32b47ac44e66641a85fa43cff4cb0c8d9474a50b1464353938cd60e1f49ca52a1265aa24679216918b9264798fa0c47d2b4187b2666691a7dfa2656eeb)
(br 103
(k 7 11 0x3f484b544090991a64b18ef2530708b4189d77ce54245c3be73094d893a5284a047ea3284cd57ea31392729b2fd4642c8ba6daa2168fa2e9b13585afdfaeb2164263e7793624650c2477a665e23e95c2c8fc25aa26d1f42dfa266848833be72a12bc48e129b83b4c41a1e51891a1e9b7e88792b69a848792b69a6e0ec3)
(br 123
(k 5 8 0x4ad36d346c5f91348d36b7094a570b48d134d884a6da6d5)
(br 88
(k 6 9 0x1faab10b7e9aa9b1fa4db0c1ab0b4d84dbf5872311348d29117266530b4d8b542489a8484ae55620c55c3c9b61c1c2664215661a0e524d972eb)
(k 7 11 0x5fadc4ca521163be66a19ca12d51a65c851a05234d899107475fbf494a2e2e4bf172d399c1c10746d22ab27c1fa8dca522a35f894c5c5fa2c7ea7228cd584a0536246b728d7275186132d330d2e212b728c5196e285aa4cb4c50b0e46266ab1098d91b8f84fafe664e616a30a111e30ae6664cb4c518832fe66c3838bf30c27c7199987072dc50b549088fc85295fa65d69d)))))))
(br 99
(br 117
(k 7 11 0x197054344ac5a92b45b2d6216b2b67c441625698494847a4d72b588c7c6299e11133cad61888ae47eac5272b4784d52949bf41728f4985ca6ec7118fc5ca184a5115ad0c938f8fd4457f0b142444d58f8ad1171115ad58585bca44bd6e56c158a2565cc44d52a296899c452f45ab4499334fb2d6313)
(br 103
(k 5 6 0x12b08f3bc88cad42c323e4d88ba6dfa2845da6daa3bc5da6d470b)
(br 152
(k 6 7 0x4144a5fa8d09b44b545d9eec301e60ac58790d20a569570f7bb2c4155a3bd6e4a5fa234468ad40ca45a8f30565851ab445e5291156a10878decb56a25ab0b)
(br 159
(k 6 9 0x15ad52226a919123295b9cc3d87545d297e90512b295b8bf285aa9312b3bc8890f435691f50d6e2174320c47e169b09156afdaabb0fd5092b26d5ac3)
(br 75
(k 7 11 0x43d97330d544666a8877aeccb45cac88895c4562163112dccb94c4c3f4d59584fc462627d0f425964ad29355df0b1292c626859051170bb09a1ac55a0c52e60a94c4c4a56a45c2d6e30c51c2dfa22e84c7c51c2daa18b0f2525a94384c2d975b)
(k 6 8 0xbb42d4642d97350b75d98630d1342d4624a93c251965ac461849a8c4dade2624c77a8e163fd0912651c2d97290ef5696e4d89b28e164250f42d962770f45d76d5))))))
(br 119
(br 106
(k 7 10 0x27489262918d744a9c91ac48395e4152948d471316351889254ad26294a9d6e2362b6668b19ea35f8a71471712651a655f0b14ed310b5b8a4c144ce0f290974ca670b5690f46c8589987c8c3f91699c1d62cb)
(br 130
(br 101
(k 6 9 0x24c9f42d0f25243e66267294ae1697087aed322645da16895acc434d8a1332b5da160594caec4fb141ecc3908c39a9029d14645ac66707)
(br 105
(k 6 8 0x11308fa64cf5ccbc5dc9429c40b162630c934fe5e92ab42e666256c3187335399e0e2a72b58a4cc90a657707)
(k 7 11 0xb7ada8c51c1c579464b44fe73294c56e102af1314d62e4ce52a383c2c52c41d5f2b9499e2642c5170721ea327e2928b83ab666c31099991f4ad2d4a430c9395ce55a25298c2d6e0b20b3333d91f36a64b716e4ccc4cf9284c9872b1314d62f0b11a4c8ad17e992c9624e5250ff30d3aa39acce0ebb)))
(br 88
(br 103
(k 4 6 0x1068b99a56c30a3839fabb)
(br 131
(k 6 10 0x4ad5f292530b25229d334a63685a8c2532b579464fc56ccd16c32363f813321aca6a94ccd1648caca6b3342c4ceab2951b2c92a4232c3aa2ea39a93b15b43286a330c56cce52bb)
(k 7 10 0x49d1b2374919697a1b4111b2c8cb2b4fd1aea340ca446d4642d096588daedfb350ff1271b24ab7252ad5d90f61cfc9ea6a94a26252b785894ab494a6a266ad252999fc6c99a36fd5da5c42c539ae99a1635e531b5192b266ad22e15f474ce32fd2564dc3d864350b10baea4a99c6c448ea51c7f9d9254cc3d9723)))
(br 148
(br 76
(k 7 11 0x28cd320c2670733d46bf0a5c4c838899cc2d4626ccb28c53a44d78dadc42cce0b27b25c46d0b9eaca89095538a385c1cea34daeaf0af9f891abd362bc8b618839fc976583dabc65a5d3f2267ec8c53c1da6ad11727f1b146a1c2c5bc1cb241c9fc2c54d65929558bc6cda12b4ccb24dc1e424cd0942d1b05f8594383adc46e7e83bfd2abb)
(br 64
(k 6 8 0x19ea32166992341d463f462c1d86af08b8599646d0b51851c4d86b715e5b899947136185bc2e7e0a334e26c3918698a399b0e0ead)
(k 7 11 0x3150aa72bc44a8ccb1765384aa255efd2b42b512c312a15b6536a4246dfa5190b20e8da727ea2c8da9d22b71a634ca3619073f446cfd3d8858fe6783a84519396192a89578af1aea311653a456e42c226b71b0a74263685adccb0a732cf229c9b48850d8667236a350c1c29c9b488671ec50d870750bf5768d)))
(k 7 11 0x30ccb34c43d09619973310f4d9a71f1254c61e2262e50e3ebb0919d5464c5761769748d651d4a1a3e47e1a899c92365c2c33d4642d5e10787b0c1a70762844a8e16af20e29d0969996b911bb0899b16729288bd0c5094f33266c33890733d0b26283853d7d1744c6d4641d0b43c83ccc83c959643d1746c69ce4a12e48da2e897eaed1b35)))))
(br 79
(br 154
(br 92
(k 6 9 0x11f0c59985329e227b08ba4acf29dd68f0998a7072fd764461647c42ceb0758a8c2c61218a58cec750ea44c14decb)
(br 88
(k 7 11 0x3f59e2131b0a7aca9284cce0eab041d1f448fad54daec889fa19f171f5aa2151141c8ca0ed56b9193f50746c7ea3c44b554eeb1d649636a310941636224632c27e9d4511fa8493328cee4643c84c6c31516518fe1fcc587cce0e29c83879889fa8cccdd6cb)
(k 7 10 0x33e22d332c88a7234d1b2670750aac8d8cf69850c44fd26d0785abc33d0732cfd28e1641c65ccc98a4c83a8e3624acf29c88a75d6bf1424945092b0724a495424aafc50912a73d9462549120e45c48cf65153a25aa2741f53a20f394458a910c59c9fa929258291b5c53b6aa2596bb)))
(br 136
(br 149
(br 92
(k 6 8 0x19e9b18a2a3338399eab0a73d90711b35c7c234759ea6d32bb09d1fcbb4cb2c1eccf5a899aec41b3d321ed4eeb)
(k 7 13 0x266cb18ad30899068b2858aab08b8599eaf18a9c942bb24e33d3662ac41a6cf55850b3ca73156a0f6a15d8cb18b49589a41ed76628bb4888ba5c99b3c57666a4bad63190fa8594e2accf57886b2d7633c7f136eb0eba8c641ae7f8392e23d9e2b4a732c8f14e8bb5dd749589e41a7214668e9f899a3ed3ac8578cb5dd7456a76723ae8233c33d5e9b32c3f54e2354254d234daec1f4cb19e9b5db4e7a99))
(br 139
(k 5 8 0x12e67c7d0746c26d772313355c4c2333f8f858b5e66eb)
(k 7 12 0x12518a5d99e8b2725f8a15d963330a19e8bb998bb3ae3e20e75b2d626904da0e8faeccf3156a2dd4eb91d648d7614f5dc8e7a6785893b2726e6bbf4d39991b34ca38d39f8b9a0bae3e990cf9384796a4cd8e3e0bb9f939264a3758a769c7c4c8cb9cc9e16133270b593bae262d53d12669cfc9c869a9e7aeb8d91f42cbb0b99edc42373d506165053d5da645a8eb4cb3e470d)))
(br 106
(k 7 11 0xd326d1929c67abc48d1234c7fc6532265192665965883a0a9126536bb07bc4d054d9fa3fd238cac46797626d6219e91ac63219ebf0a7759363ad2365ac44cd1b34d235387d6588fbfd2abb4cc84465d617e4ddad761194c91f4daee4717)
(br 130
(k 7 9 0x48434e172b24e758892dd8a316571312b69893133472ddd725141879212162e58b2b4b8c521b0b98858d1c90ccdd6cb0d33150d9c886ce4698ad6296f494482dd0b4caec4d9ae16e892654ed39f86badd3342dd71b1d632c65aed1a44d3646ceb44d6e2429cc6ccb1724857665ccd136293307328eb3171366294e5c906173172731b51c361707)
(br 88
(k 7 12 0x49d1b213231969282eae5fa4fccf3ac83a3649d97234cc844244653d42d3284c36461ae2130d65c8c1ae53ade1a85bae363ac1073b7593d91c3447dd632e47217e81773315a5cbaca38bcb495a3646ceb8b8eb28e16216a343e470d26617665cce472183d642af0d9190d758cb44d2392865bac86a25fb41)
(k 6 8 0x227211d647e170d04dc8ceb878f73ae27250d35390d5d90d85b2c4ac9b2fd764c426ca791c3616fd))))))
(br 134
(br 88
(br 69
(k 7 10 0x44c44d2b4b890cad9e4add7110cf8589b29e464ad3f14ecf75bf4759362bc565873f3ae564bceb898eb244ad53c6c56976132bbb692242ceb48d4e4442ecfe75d6657072de97a0e49c93927a3dbdd6cb)
(k 7 12 0x2b44b8559471730e0e2aca3256c3678832b45aa2ed7759070b2eb65d645b94656d244d91b6b90756997091461471b6185bc6cfd5d90b28651c6c8dc4c2ee3695b0d2e0539ce1eab16e85a8c46d0b51b2c5aa2e84aec1d4ad8d976c3838c32ed9e77))
(br 130
(br 64
(k 6 10 0x28c83aacd315a10732cfeadac84dadc83abccb9cc2c5f96e559a62b4b565bdc5688335cadac8cb27f1119644d1b6991775ab6921135ba2c2bd265589715a9365ad672c51165f90b5796acf)
(k 7 14 0x2e423ebb34d12ad0bb5185dae55b1719656a9c448d2b5056a0f1729cf214eeb14f075caac698eb88b3c1d6a75c8b51a6272d328a9d12b708db1672284629eead44b0c28e360b598b2c8db0dee32c8dafc93a36b785a6418ac333d420c333e5630c61b1672a134862976a12b4f217656b0c93a2651913978bb2bca78da4c89a0e2bd3f8d8f797add1223665bdc89a362ecb72be0e5fc2d328b))
(br 136
(br 76
(k 7 12 0x20cd70978d81c94e3a93aab1aebf75c7c32c4eae4bf488b71d6bf418611d69d568ab1169fadc839d6bf17e4d92a45abceb0b093aae26619274bd969fbdc618c324e9ca56eb4190b13951572eb3a9aecf11b909435048d95e9fcf6465048395e67a7f3d9589fc6c65c8c41d5e42e7e67cad16bb)
(k 7 11 0x6b95a0cf5ccad771712e5d9ee2ed9ec317642cf72ed0e2570755895976a167a2c33d56156314cf3dd86a1418b52fcb72ad226b9a433c839d6ab4a8a7116ab1395263652491c6516b748875aaccf20e6789333dd6a75c9d44195a33dae1a73f48c9fbdc3adaecfa481d56e41d568b18ab520e7bb0c4ad865ab3e7281))
(k 7 11 0x21667a8c43e0e658c3388d7429fa21e7b99ec39c8cf84aac839ee2ad17858619a7073f59eaf226919170afa19fb235d82de46bb077a1bae3e22695b2c47e26b77b85dcb457847e5a7775ab495a3f3909b29e462be56fd32e1699))))
(br 139
(br 64
(k 7 13 0x7594943d469b07ea4c8f75946b51232170733d0f4dabc2be0e67a1e19e83abd36444fd33d0743d8aab03f4ce4795f29222cf50816a8594c1cfd19e2cc458a26e1ec30cf558cf51afc51a162631b216a35f91b1470723eeb558a09073ae233312388bdc9891223c4fcfe9b9184595ec583ca586ad089588588af62c1d5620eab18a111a8a8d9eb525215a6aa6c4459ea3a4ac5d6d7)
(br 74
(br 106
(k 6 8 0x3dc83c2ccf15a6bafc1cc89998aba18895184d99f2911a33d073ad56798889b1361fd4e8d0fd2347f5383fc7c2ba52cf4da6646bb)
(k 7 9 0x126ab2b41aeeb498eb33d563ac93146cf5d85dbac839d6ab0a35db3ceb1115e1fb2944556878ab28dae11249652a32462e453a266afd0e251c45768d2161fb235d8cf2bc55ab475b5c50e0e29c8fa6dfa50d1b49aee5228cab14eeb1d6cf1d63accf2868fd14ea0cfa1db54594aee2299))
(br 107
(k 5 7 0xc519e54e3633c6aa22274a19ac1e66bb0999491167849ab5073f58aeb)
(k 7 11 0x2d442d2344d36b114eab1ee899073f49926ad585afc3151e12f508eb4cd1eb10b17ea0ec561831622b511175ac44ce2283b0d9e46d1141c7f09b29d624c912fd1fa629365957cac41e1620a4c9aa83c2d7e20e7f075c46268f10b4ce0ebf5592910782a22c5226f708f919d63f53383ac586ad1363554e3549933d7e284bf29c3f8995f99f3326695b0c4d94f5255b5789b67c8e0ebb))))
(br 74
(br 149
(br 106
(k 6 10 0x10f3fc29cab8799e29c34d4e9933e4610b4cc3d2626b2915a4d956679e6222b4a7232997faec948d342c28aed3222ca74b8bb29e0e12569c1c41c2c5dc3d9eaf)
(br 136
(k 6 8 0x85abc5a94ecb14e4cd0f2be0eab0758388fbad2620e7132c5c9ed1a1d499ca485a8647d43919432675983cf532bb1567585a9ec3f8ea94a7a4da6576cf)
(k 7 12 0x30da55122577072064a2bcb97ecd4538cb41d6a2d50a44c2467faed1b079283f926cb2467f8a149aec49abc102b54b8bb83aadfa15e69a055b291433f57689a161fc3dd563dd9667ad48f8fd85a0e498fd46d077faeca19fa42d1334c934499e83abe5299)))
(k 7 11 0x29c55c7ccf20e6790789867932bf16ea77585ba9da629d9747132236b78f8eb67c3c46e521d6a71d6cf888694a5aa1d71f1d68d9a657a9ccf4cb5c1fecb3f444c1c83ca51a43c5bc1c41e52ff4c826b3383ca441e4648dfe996a89991659129509a41a56ab913f75a66136d715f43919238da6622bb))
(br 131
(k 7 11 0xbf55942bb0c32ae2232e0ac50a1999a6cf136b10a15393315682a857667899b2ca1589a45885b9a7471a62c58b3382a242229b285620cb69d1c6597f335d9233f450b4d9e992a6a39425891228e6294f1b2ed6a2fcb122641a84a3b14cf24626656bb61862942bb44e9e284a732c284d7b28d7b6bf4264a15db4c50956538ab428b165b166729)
(k 7 10 0xd517e2fcd729e5e2fca735e7f1b1ae5f8b1658c518abf17e4dd8a6bcfe370517e1ae5fbae362ecc517667a6ca794234cbb34a9c4a499589762c58acb91c445d94e34dae106c32eca70b75db5e7e91bfc51e222c4a70af88b16462224cafdd713)))))))))
(br 92
(br 136
(br 99
(br 117
(k 7 11 0xf74cd3e5451f1317623d2667cac4d91e26c8f49c7c7b895a6d9e2852611eb10544f32b47a4e2e530ea26d764e96e23e9fa0c9706399a3d62244a10ea830a6970ea9b26695a3c544a6999ed9efb08f59d961ac998cf24ca68f9592b11f337d83a9ec632c4338634889b3aadccf0c649d9e9fa19455063eed1da5d83dbb43daed3e11e7b11e9f67879c4c6781e6bea8a4eed47cac3392b47c7d26b5)
(k 7 12 0x6d76c7c50d1f8483a9ed263b5470b17e45cb58f87b24e56bb0b59597ef3091318975d90b4ccf619c7b418c52ede618c8328c29bcd62fb1257b9478489fc26162671f16a26ca72b5d85da8489c244ad1eb5798a19fc87256339213f686478143519f93599c84fd79a0c4aca6478f7242811d6869b0b59084b93b09999edf6cf))
(br 79
(br 117
(br 83
(k 6 9 0x56d1311bafaaf2b16e3dd9c0ff214c92b3da8495a3c8d9214d62624c839593f4ac5b8f647cf6470d07e20e8324d5a5749cc35214c91f1f)
(k 7 12 0x4cc1e6519de3e2360e3548f99d3665aec899361e51ecf17e55d2716e65d7c5b88f16596750595b997050f61e51ecf9591327aa2a6ca2c7ca323ccb8bbb44689fcaf0250d3f2663dd338cd2447a1a4344ed763f414884661a7511aed9c8b133c358bb2c49da18b150ccc5089d46c7e4299093c351f0f72b5d91f0be47cad9eb5))
(br 103
(k 6 9 0x578fe1fc4796e4e7bc4c43e569a899425370b286484b50f63f94c939583dafc8ba4214e6b079983b4f2d520e5f8a14da6646bb24256c5313626d432184890a8532127959ec2a34390aed6af3)
(br 145
(k 7 10 0x32c3f65686aec42cbb848bb5a8752ed4e76dc47b90b5794626cfd27a5098b212430d5d92165a6421c519cc6b0871cc7f4ca9c1fc916a8469b47f245329b5d8c5236ed0799eaed3365c5c23eb726ccb588af62862c5c62ad447dfa1b4911d5362458a4f52146a6576f3)
(k 7 14 0xb545d3517679cac1da8f9ee8da126b55c4c0c58b97c878d8bb274ed1328bb164ecb0ed424870eaa3146998591f4ad0b12b244c62172b245365fd0c46c738f97f3323e1366da1b544b97ea31425a850ccd4e4650b5f9ed762130b47c42d36af2fc5f836ad448a663ebb79cfc799762ee663cc3155665ccc16b439591f15146d0de60ee8d15eb1c1666bb908ed26b3332c8fbce1f07))))
(br 84
(br 117
(k 6 10 0x2ac4e83ad25397bbec47cee2051eb51431272b5bbb42448f5b9173ec2dc9f2b23d0f47c86a3e754987b24c95a0d1aa7)
(k 7 12 0x1264e98afb29c8d9ee2ad6a53c344d8f355887a4d97171563159631424d8acb5a88faadda53cac5385b89753a4ca3858b72fde60999fb2b2b43dbcd26af7d84690d47daa5ba9da73f1da2bcea538f314ed332d1a1eefb1a67da9d6f2318a26cd33ed4e136699f6a73b612136a73b61f07))
(br 74
(br 103
(k 6 8 0x1d6fb0fd79ad44c8a17d8f30fd34aed6b210a8922f77d856a4c2152256a6dd650d33136751363fa647da4d77171f64d857aacbb9385aaec91a6e1e16a7b15a4c8f6bb16a9322e769f64ca6dd72b)
(br 117
(k 6 8 0x1da4c9fc24d6a8f132bf047bdcea16b1f22e8f49aac4c9f676adc4acfb16b1f498bf5583fa3f1712e3fcad1a1fd32bb)
(k 7 11 0x8d5d8ab2dccb76cac5d84a51f79aed1a08d8faec999f68fbb5571709b28e1624c9d79876abdf61e68d0f7485f64da64418f346a5c2d4ee5f9ed773f1f65183aa3476a653626ca33cd7e4243dd3651a647bbed6e3b5961f619ccb8b8fd486563da343f823bed5e2fcf64ac50c84be4ad0928a65772321e47ca14240ce579b49746c857707)))
(br 134
(br 59
(k 7 10 0x1eecb1623ad26bb1d6cf2367b9075d99e27e9333dd6530f39fa3632ccf7b8a0c2ccf0759cbdca0a329d75a647b895cfd07256cf698519a73f8d889afccf0b712293adcfc34c8355926505194cc7c67cadd6a725232cd348976b5)
(k 7 11 0x7bb2ceb162a30cb93a36758cb3adee6794c8d93f7582452f1b1063f5e6af62a160544f69790cfc9f93f1275195bad9e19f2f7bbec8593f0914bc6d8a4fc79abceb678cf282eb27e4e54175a45ee991ee17f3f3ad261a657bcd8a05f579a624c9775bcd9eb5))
(k 6 9 0x62bcd36af28c4ad8a8f9f683aac0f787b152ecb20e7d8b13b4f7478b52b4f38f8a324c97162769ee8f65bac7e9ee3dc7bc4d3625713558879515695195a4c545494fd2295a6dd6cf))))))
(br 144
(br 103
(br 121
(k 7 11 0x5da84af27c275de6f15e415355dc1c594d54d51a1371f26b1317669c1d421a69b256c70a69f82c9487a2634c77aec57c4ca3c3d1a25cbb0814dabcd350a648389f34c4fd7669bbe0ab507b89a0e5f87b24cbb779131354dd3f5e93f230af50cbd370908d4a93f264fd1324693f41882cfd36af5e899cd58efb)
(k 7 10 0x44d1710f69cbc48d762470d2331f1638fc5dd63bd1f69846cd46392e57922bd7dbf452d5e2bd5625641abdf629c929329b2ada609f58984b513e9913599bbc5a9a67d8ef99c1577070af5588fa0f3309b4c846a653f235d91313f2516b50e1a89a6448d3689c5c7e8975e93ea77590710f4ac9440c2426d7a77a6420e9177a9da6d5))
(br 117
(br 83
(k 6 8 0x252994148da7e0ea9169b544156e4690d20a47cead36aaa428e72235aa8790741af423683ccca0c7d3241c89c6daa1fc58cf56e9f)
(br 76
(k 6 9 0x16e20c7f65a7c878fd50e1a83aec659563bb14659565d8bb5f84647f65a7483aed3f3320a1a67f2fe268385fd0cf3868cb2ee2f29141a38a0a058a1dd2628ea0a7d7627cbb5f84daf5a71f)
(k 7 10 0xcb21f2f0bd27e3ef317662a3f3904fb2d625d8d38fb545d8cb4985897afd176d54f91f197051aa65c4c5f93f0737ccc5e865a7e0a35417ef328d3abd8f90f41c83b544cd3f055dc9479879c7d5613f075d89d136499334fac42353ebb10f49b1597171622c57631cbf2acbb998bf2ec9323683a82ab18eb12f45ea8e3efb)))
(br 131
(br 93
(k 7 11 0x355050a11f7354682fe8686943233fd322128ba9e91d0c84c344cc7daa951233f9fa246999e68d9a8911224c8eb2d0f38fa86652862663e8d6a862a6b3382a7c50cf34cc99c148494f29468f345c4b8ee3fccd6220b4713394bfd32ef)
(k 7 12 0x3ccfb0960debd26536d3099a8c99b4d7a0f6d32529b378bd7d8f323ed3106fb266cb4ca747d8a38fb3fabd3646cfb5188fbcd0915f332665307f4fa6499bed564cd0d3ed96b10b50ce4b8734fa65132562653f33266fb558a393f1b43c4c9561fd3f336589969b14152869431b518354994f92f1b55959094a461ad516e4ac9b6aaa5a62f5f6a7))
(br 145
(k 7 11 0x45d09083658d332dde991962f5f73309912254b5487af5462f5f62a43a952d569a9c7d90f25c51de6af4d89b3bca71df294cd46099a3a669f13e87a667f0994fa8d96b11f66984cc3cb7132972664ca7d96c51fa3cc4268f431fa50a1a42687294c81fc83868afa1a65aa266cb2c45397e2134165a641fc8d4ca7a99b553ebb)
(br 159
(br 125
(k 5 9 0x10611b9aa0a9151858b1c82abde7331fa8d9253f539519e71f20a2c5464c9e6bb)
(br 93
(k 6 10 0x13282c948f97e779099488fa7e0a47cef588bf17e953bd331b1055f90512984a34b121e2666982849a561a997786d08d26d3e4aa663ef314e213434351f4a8bf4ac82d0c36c7d3ed5)
(k 7 10 0x2c494bbcbf12287a9c36c7c5092b8682ec25172647792b3bd4382ccd3a0b782a1b2b23651bbc3bd174ba6d6249443ce65192e992fe3ef32368692b0994ebbe662658a354993cc9709944a8c1ad32b78f87e932ef16ea920a8786d86b554ed3)))
(k 6 9 0x3f4d513b1ab3377a56d31295bc4c99bec4ad1345e5213e34d1b05354424d377a657620a8d095c150f7793e9962b2c266994e887b2c4a51a4a532ef3ed7644c0bb2984a2e42666ef3ed62f3))))))
(br 132
(br 88
(br 103
(k 6 9 0x31c6a9fa2f5f63de2620f1387a6c869134faac31cef7e89f3be0ebb25242cfd24a9b5e9de11f254a58ef3)
(br 131
(k 6 9 0x568fe8794632cbb3ccef0d0cb2ee6a9f0f34d9961438da673526b295dbbc43c3fd1cf34d92921f3555996bd)
(k 7 12 0x3cccb1365d9969f0ada46a33ccbb86851bcc51b2c3ce1abb778bb146cb1e665bbc5d8518ff5b65cd43cd770d4f90b3cc79aecfb19649893282811f641cd4ed51d6d8e1fa48de69b13ecb5ea247989b20c94bcc77868b70fd86c7d3e13eab156f35e8f31fa4a5358d9274a5e6bb77856c6c3bd470b106fb0ba9a8ef8d9357eaec49e8223cef94bcd8e97)))
(br 80
(k 7 11 0x156699e72520e34c63bcd9e91ce44b892bcd9f0517a33d1a29ccf2ecfd1762344baf59ef328879d4434e0e18f5179b3d033513f48e5e274bb79d0434d7a638d37792333c7ea0f351a70d4fcc741863a3422f234aa657618e77aec4ba4c6986d7795763b3de72909f2ee3610f9aa6c9aaac9aaee0eed)
(br 160
(br 145
(k 6 10 0xa3435da2e990a2d522e811aa42d4612a44b55767990b3b5969f07ba1eb70817bb5536216815188f26da623c99a7d0f659e6bd)
(k 7 12 0x10b31cbb0d34083be1631e3e8151ce47d90d69cbc868bd8f976d522e13f1743e8631df6cb0af3be5232c9b26abb8bbcc7d97621699a7d0f65887c34fb6a9274a5e63cd1331c2ed32ef388bd3b4f30bb24dde9911f86a2ed508f976993b5de639c47b9f610b87a8e3e81ada5c47e16355f622e939ac2dcef94c3463bede73f))
(br 64
(br 103
(k 7 10 0x7f3dd0f31c31e4a7e9ab0b22686a2eab092a6d8efb0aaa6c935684d926ad9a9aa1fa6aa6d7a13507f9cca536ad77b4c18f2f828ef9483ed5e4d93e3ed8f354a6a248d25056b1e0a27d1b3508f63ca6e2f3)
(k 7 13 0x3bcc722679abc970639ad0d79cfc82a5234d131f07b26af3578f332d8e0659cbbc82cd54615e51c5c32d3e57cd6a23bc7dcd52e3545f9f7351e72912d82849ab46392ef394d843ce5208979cd6aa4d479856a8d0729051ab6532da189ca8df7719f832d3f352729aaf6470b1a66592e3ee7e26cd391bdc24643e0eaf31d3623f1b11f8dcfc8dc1c5fc8d4641d5610777ce491a7d96ed))
(k 6 9 0x638baed14e5192a1e651cfd075489aaeccb3cd3ed51e628cfb112f39f8d51064f936f367af4289da1f679b3c8fa36ed6391f33c519965dbb5de3ec699355d9e614552d527e8390b32d1b63bb6a271)))))
(br 140
(br 117
(br 99
(k 6 8 0x45c48bec1bd1a24a9d4f925282cb498fb5bc14658ad09f82b2e66126cb12b49bf62e1cc8f1967ea0df6b11064893e588b13ed9613995a4d0b3ed6eed)
(k 7 12 0x46d4e8bc1447ea25462e47e82d5139a0a64768a36a85bbb5222ec5da64d53b542952664363e918a18b92545d338291b494cb9a85bbdc65ccc4490d4ea649990d8fb568228299a64a716b6a9fb1716b4192248d4e32e2e356830d196266796acd5621494ca4a9cc146aa4b170cb488d558cd5da9f07bdc5292860a3ec434fba8942a76a89ca8cb7355daa9))
(br 103
(k 6 12 0x3b522558bd31df6f734c4f84e6269143cfb34d7a3ecd397a642460a11387a6cab09ab1e86bb58ab417a77b4cbb9385dac61ed50ef21b235d8bd6982bd6248af5f6fd)
(br 145
(k 7 11 0xed09977b4c272ed51bec9498a3bc48a7dda58b2c86aec1354fb2dda0a39aa7c28d3ebd1da50bbe1686876aa42c4ed48af5f71b1328b9250da48a64ed45cbb4f9522643ed22b7136d35ebdc2ec5ea46521769f2f562fd)
(br 159
(br 105
(k 6 8 0x14eb71468d9de2dd53052161be3e5d94128450bbc50a1ea953b541aca12371f77a6447cde24532bd)
(k 7 11 0xda4cc7c2c61f3315277a3eed132418a0adce61526389987adcd50ef998c776c6d2626c76ce4d517a4e532556663bc35c7ddb1b51c2c7b9261b5333f55e2f54620c488ad24431a2562a363bec7690526463ac55a1db2b0b163bee4a31d2913e63c14929f6b11de9909977bb63628d412c41863e5061a7da5447cc258a7daabb))
(br 75
(k 7 12 0x868bb8bd443dd7a3de0a22ecb948fb32dda911fa6aa846397a6a8fb7eac44e53232ced18a86a64d587886912d51de991de32d8eed3888bca48b9f67b863beca78dc142dc7db2d12bd23e5ea1a62a645196e266363ed96ed488fd3543bd769950899177173ed2f21ed52667dbf44ad354f8a35e89abed8e77c6d635b)
(k 7 9 0xa9435a61f70d45d76d52f4699765b89926d961de86a64d5226659a6bd87d045ba3646c9f236b78286394628e36b711b4fb2dda2dc7db2c1bd6ed35ea4447d0d778af21ecb1aa4caec9aa1aa34f8fb1fabb13ecb1357d9daa36384fb2d7ab1))))))
(br 117
(br 139
(k 6 8 0x13747d0719697a3755050a4dfa494d56787b9268f65cac6a8a8c7dfa6587f83aec07ea051f516583f5268f6383bd44545025888149a3d56f3)
(br 134
(k 6 9 0x2c415667ce4fd408a124532b51ee4b53212d4cbdd9650daa354997982573f47cee930a748adc8f86fb6a067341)
(k 7 12 0x204912845d96f071516795147943131962dc8f942d553865cad6a2dc89b55daa9105244489de8612313aa84d95651c9482a0eed29e6a41c26ca32668650ce4899561bd4625e67c9483bb5364957e91a990b07f2fca750c1c4d94e4e5471f9f8970ed3f8ed4bb2ccf13276adca795af424d6a32c4788f49cae0a3f4b73ce1652424d9733126378534d89350c94292f349ad626c7)))
(br 141
(br 131
(k 6 10 0x14eaf32c5e867314b129e562bcad8baac316665a848aa54ed3050af4ef9c95aa31228f89950896942992c5debb)
(k 7 12 0x244bd539db351dac714e24ca95a8ff76cac488ff9991376bbc3ccb518acb7ec5c28c9b3bc579466b24a5aa2f514083a9daa91dab722e77b541bd36bd4889a902ef0dec72f5628917e4d9465d83bcaca73bd8a16afd4163e2452b26692a2ef30936392abb50cfc29cbf2a6cb5e8cb2ee2e146ed45ddf23))
(br 126
(k 7 12 0x28491a9c34ccb40ad44cd962f4ef4cc6294f2b6991f2850d3bd77070f734caf408612d6a22bcbb5085da84a706b1a6519dccb40ad61a3dca114ed516a8154853a844ca447b95e69cad7a33c40ad58f0b136558499470b32d5a2ac7bb2e563bccb31415e81a8a2449902102af91ac5e628491a1a9aac486a6a2c52e4ad434ce0e50d3367d457717)
(br 123
(k 6 9 0x25513197170cb34e56898bb32e870d21a1ab0d6985dd0cd52de173f0d38684089ba1ab4d58592b0914d9a68f15645d36435a6ad2568697ad589b3c9592b698bd0d55089ba1cae162b62f23)
(k 7 12 0x42d1326707067a0672245aa838815ac3437848867a06731312291c1d32ef1e614655996bd1e665b1c7989ca8cf3358991daa33ccf6ef89820d3f4caf479996c7858a32ec2ac23d9e4bd26d35697665ad61a02055f4356a16a32aca1aec22624ea2914b8bb91b2c2ae2665bce2f27)))))))))
(br 88
(br 132
(br 103
(br 121
(k 7 12 0x1aa355169b35c4d89b28e6e1314de424967e9b6aaf494a6e899fa2b25d22687a0444e4243e5b474a418cadcfc50af47722eb32f08ba3a7e7ec8d370d1064ee264c521495f624e8327685c4c92a5afb56b1c2ec8b1769ba38a4c142b6ab294084ce6e4cd8f25045a849b97c84908a140ca6b2ef)
(br 125
(k 5 8 0xbb1ae569aa839372b49fa9dfb0d1ae23e4a8388f2edfa22c41a6cd72edaabd09723d5ac7)
(k 7 10 0x35c519faef26a27625ca5df0711f41d0631d5a538aaa0cad2eddec301fd5b174d89b4589b5e8d713626d3e07f6aa6d7b075dc8c31d5a4ccc7888c726aa722e5ea6dfa0d74daf4c76a88326ca708156bbd470b15a43c9f1338b94b7793e4558ead5191129c869114d53e4951163ab556146ad15a23d3ef717a86c3d3713)))
(br 75
(br 83
(k 6 9 0x17a86aac3f57a54b0c1fafb869aa8307ed2d866a956136bd09961aa4ef8dc3cad21617b2f7d851bbe36d7)
(br 107
(k 7 10 0x46c839aafb3cc28e36799dc5189ba48fb418fb0ef1b2470d1f651957350f34dcfce2a91e64c846d23a4a6c79a167da0daabd216292a38da7c16a4a53599aec266b24ce6a1025d94a8e361372942c9493dacc6de6ef)
(br 86
(k 6 9 0x2ac44d569f0799dce22ed0643d57454b789c349489ac6d2926a79c3576ef23e4d49aa1a7124ea7a7e8fa0df642c8d9414a686bb286f3779354a5332521def30df43a0a6b5b25aa4c5626c7)
(br 77
(k 7 13 0x79aec3ab0c30ce2186717e9aa4191330e1e1ab3f79889bce2e8125e4792344cab90d9fbcd5e8b057956869c5fa6a8af4188344446d8655a1a710c3889961e45ca3b0ca4abc8895f3f79aa42ed46135879765d8385d79879a248121a837e85255ef30ea1fd12bb6aaf420f0f89844c6d764fc2eaec94adde6ef)
(k 6 9 0x242f32ec30de65dc345d9e6c70bb5e8bb3cc3f947215fafb868c33cc79bed8e8311645c8b618a344488bcd8f130174962825d45b1de641c4d4c6499294d5471b04b90a6294bcd76ef)))))
(br 68
(br 99
(k 7 10 0x5da8c5d9f6fd1de868fd4950244c45a0ca0bbcbaf31f61f6899def34590d4d5762ec77a2c8f619151df5b23e899de505f647d133be168104799a173551ab44f97a54877a1ea324c46d0b438432166b9d86aa6b551f54393a7eb61174d541878979dd2779a4c9a9da43cef3b506a32a69994618c1e8aa6b93a7e62cb)
(br 134
(k 7 10 0xada4645d233296ad71aa27d0f2b5471310622d5a2d47f1538dabc4fe3683a5ea36bbec22d360839f91748cfe46ddea36b8ef1f6d711b9f8579187f15eb622e8e9b57bcc4184d94f1b878a322d5a22ca328f0f2bc7f79b0c106839dd5a1aa6f2bc79a0e7f20e8b1fa6aa7d3646dae2769ac6c1fe6294bcddebb)
(br 94
(k 7 10 0x21e9b27af30d54d82929e99e369b79b5c1371b8788dc3d3246de6c31fa8384dbf477a66361fa0cb233fa6daabb11e262731fdae1fc48cfe9b5d87327a9b23c1cd4ed58792513345a3c2a47f99b553ecb)
(br 84
(k 6 7 0x6593345de7370cb879e632c32a8daf1b1f6798fb5396509f3acd52965bf43ec1f73f32a8dae43c878a36bc5d96d5)
(br 119
(k 7 11 0x28c35cbb3ce43290a322e0e8f176518b735c518d779d66922ec1da6350a8e6a32c9328c9f35c6bbcc32aee431b1960f314d3e4db2cc33f8569e6c324ecb4590b30c4da36f3578aba96adbcc65a164cd5b42de73719649617530d7468d7508d75ac6d4681)
(k 7 11 0x226659f68320ebb0a122665ca4fe57bcc2bccb79976136f303fa6de656b0c0afad8d71b5182be36a34db5c2d5264d8828ca1c56ad72b66ac3d46cb40c5c242a3658a33cc939333f8fd518999fc2a8fe7ea8ea6cb4084ce6acb47865a0447cd5218d9230a34cd96ed0a365a0449d1b0aa3fccd965dcd5aa9f))))))
(br 131
(br 40
(k 7 9 0x15efb21e57aac5eaec4187f27d0f55986a7079a2d5e22c9aa7cbd558bd1fa77a2d8621a8326a94bbd76a118622c33b5c339169f8d89d26aab14e731e67f8784fa1f1328f230efa3bcd5e1fc8b27c35506bd21a8da52ef5da6c3f53e22c3fa7e6610daccf53587848d367f2763f93a4dbbc48e1a6aa7d76cb)
(br 33
(k 7 11 0x17b0f0bd8784f8a932942d78da8c51916f304d99d3e2f49f878389431779aac3bde63bca726e1e22c4cd16ef56b0c458a12463b95e9b5e832c6cd52853e2770d4a44dc6ddebb0de18679a668b28dde06551c6c558ca45ccd3e1df333f8bd3bd0d2273526a77cce1ecb)
(br 69
(k 6 9 0x30c1fd56a70ab998ab57889bbc55e470d25321aaa0c28c7f4ce6a4d5297787f1e61aad16e518d62bcfe3be66f315e2acd52470d3f90d275debb)
(k 7 10 0xcb30d1b1063f87f4daec8fa529a96a32a8c2bd3615b1b3cd4661899a8d960ef1b434419965091b4ed37295dbbc57986236d7518a355855c3c7f28c31abd362665190f4d9fd96a911b6189ac3d566588791779aaccb3f8ab1f689a46a39e69b578ed4d4f35183fb2c418fa19d1a194fe9b1063fa8576bd))))
(br 138
(br 33
(k 7 11 0x2369b29c79a3628c2ace2f340b5c28d3ecb14e6591b1564d88f65a7f116baa45391e6b81fd06d7798a49f596bd226564d76584f9174bdaea38d852d468db5ccb79c343ce260f341c4d5a46c569e713478569fc830a4a7e4e7d12f4ed3379a3d96c722617b0b92933658cb126bb155af8d799a92a38d80d681a58b58da8c938c799b2c98a8238a4aa111b99a5e94840b1d0da0ab5e6ef)
(k 6 8 0x46c26e369f2ec7798e1169b35e1ab71de3bc77a1a836b93f0ff0d21a8dbbd36f30831fd521fd7a24c97a0d8e434c74f91b1e6c707154ccddecb))
(k 7 11 0x1133ec5d8fe4a51b3cc90b555e9b09b378d52750d3fb2c65906a716e3554e0e257bf4990d757b55360e2329fd96a90bb6b86a841aed326f1e64c9aa7f1e64c822d53a3d05aaaf4d91b3554e26c8322c356627f65af45d8b721a991213ded2a9b553605ed4c3ec85356accd969f))))))
(br 140
(br 117
(br 99
(k 7 11 0x1111115dbec444e6619264fa3c499334fc4c4ccfb6a88fc345461aaecae228316e20dfac511e47c8722c8f7d899a7c4ccc68f8991122c524f28f61847a86fb2bb2f1f63ee8697cd47da261235d8f93347ccf95c4506ad09120cad97899822bb5272b10e31a451e10593a2eed20a44ede10711afccd3ecb)
(br 79
(k 7 13 0x1aa8344c5251e47c446672b41888c5c23e673589ab47e95a4342570d88b3c48686ab4c82663ebb33daa21e91d24a09db2b44d6e9b27e999323b41e51f33a488fcfcd541b5c45d1f4ad23869335590d5b9234ac95ccd1e23d2b7e8a90b79f9cc89a668b6a91320a9323e54e56738da9c5062a0f28d9ab2b2373545dda12689d7c90c9c4e8436ac5e66cb)
(k 7 11 0x4fc9fbf52f25ecb10d33d3623d4e1fa5bcf786a3d96910cb978f7478454f79ba3e1aad16e3b4f7478cb979111234d95753b559f2b1564788f43d3627e911fa5bcac889ab0f5386a9bc4d522127174ce568f132889ab0f658a32dc999da3b5465b996712169492f46dda9905bd1f33a492f50c65ccea228cb7083868e6a79fc4423e2e7d87923c8920dda32e6654454d131b0e6499073f53b55aea9)))
(br 103
(k 7 12 0x2457a2ad3ef708b7db1c4d9f643d3e7790f48411ef74da457a3ec9988b4ae4287b0e5e990ab4f8bb778a1aac41935a1aec19d06438a1a5e834e91ec363ab44597622c2ae269f0fb4193347b1dee186c787c445d84daee421aebb87b545d8ef1df2361814f3f45c344784dcfcbb6aaf456b1df6fd1de3bd862ee461aabd27c56b1c9ac3e263bc53c3e16a3)
(br 75
(br 141
(k 7 14 0xbb0e262b0c5e856aacbb4c8c5768c561c7c22b2b61a3c2f45497b1f1fb2b61a6c618715d92b31c916289fa8efd28c914d89f9fec756bec7d9565d8a951b5c15a62aacc39587dab58e1db2b8ac4c5d8bb4589daed320a350cfddaef1862b516778fd28c993557a09987b0c0e73f51b5d52a7)
(k 7 11 0x43d762ad3e44cfb63ab426c3fcc79091587cad864cc53a5628daf217dcbc284d75d8c74ae2613e5b176917b92b14f0b87c4447c9b1335eb5d763bca78593328c56b1df6d50c72470d1164c97aa12469b266ef5d88f1365dc8c428ba5e854916836288f435362a54f2b618579eeab17a4fd52d527e4ad2f7bc345d95a41b1df6fd))
(br 68
(br 99
(k 7 11 0x30c8f3f430e1e4d576a32167db542ddf6c511e418835d88dcd4ff5188da2c8f26aa361ab450533379290de4f91f3b2f516769334edf646d3322e76a675513e27c9337d0c4ccde76916c5146fbad84f9268b22e7d8d5999bc4850a6abb662cb)
(br 81
(k 6 10 0x42d1b1fe6a9224355a8b21a27e91484ca44ccb478fd2170f6a890cfc48a43498dbbc16dae23c99906d512d4cd2176995969f21e6b9fa1d453995aaa9)
(br 93
(k 6 8 0x2f4fd0b73ec57c8dfb0d1f6778bd22c9f659417ebfc3eccb4584ca6ccb4f84f932cb5e8fd2449aa4d3377c6c4597a1fa99b2d3ed5)
(k 7 11 0x1aaa91aa3dd0f898879faaf8da6c093c35fa90a2d6e494b7266499af1b3f55efb2569985bc855e7b85b14e19c142779fa2caf95c86362f4a926d1b87b0c13e90922ed30c7ea2a575155e9ce360bdadc6c29d52d58780c75347af5ee126ff11317b232da3c4f9fad524e4c6a63bcbd7e9352f52290c6c7e8e67f91347bdc94a5e7793e1d4911fa9f4789f13efd6accd16cb))))
(br 138
(br 101
(k 7 12 0x3fc939eeb794197851a0cbb1d47e946ad7fc348793346dda2649d90887d061a9f2367ba1e4ce52a906f1d51e1528b09f28a7467418991465661e831ee1332b21a3cb254c8321c87a1aa98ed95a3c23d065da2ce2bd11b3389313a835d8711d4835192346c94ccd16ef0489bd1e4950f1db2b4cc99bed06106915693b4cc9d88b23e8efb08b4ed045d92f41bb4e2c7)
(k 7 12 0xfb15626687d4dda44e429f1868589b578c34590b5190b5dbbc4ecfb4794956b1c15e734d94e26663bec87b0d1e2ec85c3d46bd17a638832b47ba1e9b18f2b61cbc23d522a4499f661c3447af4ef2d8a72dc55a3cad488d72f50d29299bbd461868f08facab58f1b1de4ad5620cad26c2b666ef5d854a9c5e98f1f12394cac16f29958a32be46ef6193f1365391ebd18f3b17a63d05f6fd))
(br 145
(k 7 10 0x17aaf22c7b91b484fd57a6c5b895abdfa7ba36c31292434709f13ebda3c9c5685e9aafd4fccd16cb1366584ca6ccb4f8fd3541c6427eb2d7abb15e35d762ba2461a8b6592f2b4b77b85e91632d3e7796c4d89b5d996918d8c31ae30d4e3ed331b2dc5db548d89f5da66cb908af15e3bd161de8b3dd36c309f47d36bb1474cd164fb2dfa51)
(k 7 10 0x879defd2b42b58e1ccc74ce1f2b1aa88929445fa2b4d73be66bb0a95b98e0a95598f11126d587c2c2f57645829dfb0d7b8fd3548f63bec3ed264d90d27cef5d873434436229aa7d562ec8b14ea915a47b1d871b08b31e6618efb0889e58e24d1733938c727c99bbc57622515219ad7d2f8d886a2c7e88f48aa4c77b84cd1c5498ef712641c2c54aba778d58bcce1ecb)))))))
(br 148
(br 119
(br 141
(k 7 9 0xa1102c72dc4fde63cd129324a6b8d72ae9fbcd5e9b15a25c50a25e66ba8c0f2ad1fa5e90790a84839074c62e9b2e879284908a39a8de49c5c509af3344aec20e8d1e5766b94322a83a8c98a2a9315a6bc8e2e41d2b0bebb35e66cb)
(br 126
(k 7 11 0x10708f19d1622d5f2309fc8d16ad11508150c1d5e0513391e5bc54abc1d172b20e8b93331cf24ad3345b2c2257a11541d8649cad3345899a855ebb08192865aa445a069e08145b0c22e9ec728eaba9eaf9589315e8aa049995f238b94b18e792bc2be8261cfe1af3)
(br 138
(k 7 11 0x992dca345c4c28caf15a8b898b728e1642d772502866656c2d4628c958992b6668b6192b14656ccd770714752cce18f251471730d334e893c8d3345b2ca589721abb3c8c30c363977470fa4c9874b103334e89330c186a135a8c25c7f24d42bb1764954148d469b9f841c2cbb13292a6d5e18ec5242a105d2deae48e7e9b24626cbacf09b18ea12e87956a0516f3)
(k 6 10 0x116ad11682bccbb22ecb19e5b9aa658c333caf26c61c342267e67c15e630c51c4ccad861872b79a2c95a6c99b2c958cb99aee0f21))))
(br 99
(br 101
(k 7 10 0x8bd3c3de2e8f21645c7fc2eb68912253d254cd062a454b1441a665947845a742c91786a455a2b4fd216629fa28dfe5908d7eaa4fa1bcb715293125a4bfd131511543513223333f8499f4839788992b86d04aa9e695ccc4991111a9379c5d1eeb)
(br 98
(k 5 7 0x1fa25c8b56aac5b8837ebac679152869bbad1e257114350645442bae26f3)
(k 7 11 0x99a271175a3cd51d60ce5f61bf447dfa47e4abb1fa4dc8a9fb2b1fb0d4791589bcc95855a56cf14715898c3355d625689c8489c552779825d1561cac29f1529f1195bcc47d86eb7ea0ca1a664953324b1f5d90b518455168f79867a2a8da3d8622a3f656c32568a854656fd86bcd0628c8ba5c7bb3c11655a050d93a165bc5626ad)))
(br 84
(br 107
(k 7 10 0x6ac2c5196a15f2b99a2ef316a538990beb55592f3fd3f2d483c5ca751c6c1fe6642d1145517938ff41d3311f178db2c4ad3f5a91141ccb4ad3f998cb24699246d511e4d8afaa6a8a3d964f5490e6499473f53c462eeb)
(br 101
(k 7 10 0x1aa7fc6c8ba36fd24e4351721a8bcadee11f2b8dcc428e9e99c8c95927256f7a7879c852b99824d1f2b3ce2f150554dea325e7f99895bfe3707058e0f2145cde256c311695cccfe1e713257332224884dedf595555179c5d1eeb)
(k 7 10 0x22d1e41bcc20d1e2372b20d3220e75a3de6ab10720dfa13f46e567712b9f9d6834cb0c11f1b959e62267f1078d9d68f3ce2e46cfd3cd5e4ac7ba64a307f9fbcd869b1aa1ee9fade1627f0b46d461169fa4439cadd61d683111758ea5bcad86a7)))
(br 94
(br 101
(k 6 10 0x93c8c47895a2e8f2c845d1f273e86745c7d2fc543f5763f41ae43b79fe661aeff8dc1c39976458fe35d4e11f1b3dd3689091a27412df333f8a32828ba6e5eeb)
(br 107
(k 5 8 0x45492a665ac1e36ab24e4963641d2746daabb09b83a360fa41aecab26c8da9daaeb)
(k 7 11 0x1d699a8c8a83fcce0e75aac22d324187592e3ac41c1ccf2b7eb0c495461071f7e84c9fa831fb2583aec7b844d6a8f8d917758929fa6a9332b57889bdc44ca9c8d231767828e0f153dc4cc6c25e56fd6191523f1b28c759437ba36d52368ba56264838fbf49298646e47075da6c51895b0ca33adfa227476a8a335448d8695bf44fd2b7e88b6abad06a7)))
(br 69
(br 144
(k 7 13 0xfd12b79c1c619e618657bf6564d4fd83a0c618833cd5f130b746e56256c32ae0e2bcb789b14798bb11146d3297b0c79abccf9592316e2be2ef309967b0e0e0754c9aaaf89a6c7e96e1d68dadc75bf512a707e97e9e7f90d44cf32227ed3d2f176ff8a8a7aec978ff3383883a44a0a66f30fa62cbdd6cb)
(br 134
(k 7 10 0x48c4c91b2c85a5689996f71278982b5470b8385bbdca349d961365f29e8344ccb79c5479a4e20e93d54f32229396e49cf362dfd1e3cd9e0c561c1ca79fbac1365f9589b1d65d97e0e15e56c2ceb0eb5b99ef39b89fcaceb1519fa0ec30c32ed434f4184fd579595b0b27eeb53891bfd96fd)
(k 7 13 0x196931454fc912c8cb939076285160e65965fb23083c8c11e7ba36759e6db114d82f91147b2e4e1e65a9231162d247e90744de6444fd1230708f5595ef3628cf30ca311341d5ef34d8ab5686f23d968108f538d565867b54cb46ceb15efd9587ea6ccb5d889996f746c91912fd14f7ec1d5b35)))
(br 64
(br 139
(k 7 11 0x1d644d0b222839fb2351a6c46c47bacfd618fd2847ba367ea3d561faaf46cf73ad372b1073ad56224c322a839d6ab628c328c444612e946af4dbcc26dee519562aca1a269b22641e164da8d9ead0455e6af46d563cc83c6d460ba526228f0ba88a8dd6d7056bde6228e0e1cca3448d70c53f551799116ba3dd6cb)
(k 6 9 0xaf2267996e859faa30f38a8cb7b8cb7e865bf5d7411462bc2add6c5799ae3ad96b512b3cd2e3f55e16e568977ecac51a6e7e7b8839e6c532dd6c3))
(k 5 7 0x41c2dd8630de73f12e5d895b0e7efd10b519565d9972718665a7e26cc32ed9ef7)))))))
(br 136
(br 84
(br 107
(br 117
(k 7 9 0x811f4526668f14e4192729333478652d4e35108ba3c8bb2e7a0ab76c9d33a49e44d91e26a9b26a8f3889f23d96146872649ec5d4e23c478fa53a7c5bd1e1cc7d4fad6931b05ad24714d83cb550628c1e4e71b3554f3f)
(k 6 10 0xb587aac3561e2d50f4ce3643e46cb1562ad176587f1219991b2accb8b99445d3f5263646d46b521c5415eab32e6687c1c354ab2661613f38ad5e6485f616a9b0b5a488d53a8e3697))
(br 101
(k 7 12 0x11b3dc93d1c8dcac8da7c638ce27c8ba56ab31cf2355ee4cd17576370f10f4ca2f232663ce428b93713f1b10647b1e5648443d572b23663a1f172fc5427c909fe662929ecac99cd61f0718e4cc91abe4ca0b4726663a1b2b266f33f899cac9588bd2666f347846e62a722e8f878990caa70799ec5c479063e87d1e68f32ccd3eeb)
(k 7 11 0x83bcc79b1c11e658a87723d2e2572125679ccd0f83aac41ce27989743cf320d32c30b5257151da2456a978d9ee4c52b8790f22f314d5d6574ed22679c5c8592679bed5e11b3392e3fcac4fd2e3fbcc2f8959c52f0f61a6c4ae262661612f2b7d895a370f6184cd1c98c3c30e36868756acadd6a7)))
(br 76
(br 79
(k 7 11 0xfd3ad050cb28aeb4793a197318d9563acab3fc98c6e575d0eb1ee8f2ac8ac6d360eb6b996ab1968f938b52ad8a18aab11e25ccf55c9d1b454998cb4e8a735e36eb95d24919ee22665d264e0fd3c96b312266ba5e3624f490b53090b3f4f33128a7ed05d70d16a7f8c53993a32ca723675a6c8db15562ec6b976759cc4ce0e6785575aad4321)
(k 7 10 0x1f6979fc85270d74bc6c4b93167bdca28a123ccb2369bae9153dd1b08f65c9c23d9667956c5a4862a162d52f1b0cba4c9c9892e67bf49f99eeb8692f1fcaf33c41c97bad6e3ae4ecb08361883245965599ec50abac8ab33cce25ceb2accf418af33de60bf2b3ed075da86428b))
(br 164
(br 60
(br 99
(k 5 8 0x2acbb22cc31169708f61b3c9581fd1e8b89bac4695a4f8499fc8f07f9992776a7dd6cb)
(k 7 11 0x8f61ab423cbe75b2c578978d867ab5ee3cccb8786a95acf35ccb75a6c3ac912ecf34d88f6582ae2a7b97c9711e61996eb56a2c458c64d92e1f689a5c89b3dee2ecd716a45b2e4e1276599e8b75c343cc24e7d6a91eeb6b822e4e41d133faac0d793aacfa4594eeb5689ac3ca397699a462acd78ac9c4ac79cccfe1e7330ab173b64eeb658f33dc48d9679c3c8ac6c46e6245e463551b95bad369f))
(br 44
(k 7 12 0x19e9b32c9a9965b5354dc5c4e8999214ce56899d6ab3ea7c6291513eeb65b1c4b93643d96650cb7b8cb26c4cd970f838ab2eced13f8d9eefb18a479367ba428b30d2e0f345a6c63c3c23df6f7679134ac45d3ed712f4592b4cd3ecb22e2a7174f8cf45a6dd70515e6287f3fc5f6582be467ba6cd721e7b94617d16cb8b82acf38ab2d8e8d)
(k 7 12 0x49c67bdc6bc6c2ac55ab433d56d732e2e810eb9a96e16b1541c41a5e47bad96454cf62a2c518832ddd65594e1471b10d3f96e93a7e8dbadae41d1515a479062447f32bad9632c4ade665c5479b3d8a9f22e61845a5e4f91eeb65822de67db3d8ac7)))
(br 60
(br 172
(k 7 11 0x54c5ac6c6599e42d570f3ac23ccb26c79bf4b22ec91a631b3cccb1d61fa5d79996594f8d70eb3f55661ab4879ae23e5d3ade641d5a9b20e26dd6cb40c5c8592e3dd9e20dd62173320c972667d986cf3ad5a27c98a56eb65b1c4da16988c74b93133dee2168d9969f19e91ab44b8af4d996f37e85d9ae79a2e67c8c858a77ecc4a1a7e1c47fa8cadd70d)
(k 7 11 0x1561fcfd509365151e659647b92b67cd408b55cc525156568ab479ae22675d15363ad3365c5cb215667c2c33def1320ecb11320d56227174d9134783eccd176594eeb9aa7c23c9733ceb2c8959f689a5c89a56cf9a95f24e75ccc899867d91375cd55a1db4345c41cd4959171f75f9abad96c7))
(k 7 12 0xeb46c0fe45a84b20eba8a8441ccf558ad61b1487a3675b5c839d6cb40c5c7d8eb8f8eb11e41c56569b996c724615a6b94e978d9ee08b41c8c2dc7fa8cadd70d11b4f996538cf25c4b99e7726641b1c759f64dde62acbb3eceba19fd4321)))))
(br 84
(br 101
(br 117
(k 6 9 0x27d0f09b20a933890529c48c5dab5120e4cde611b07414d59790d3553e8b1ae41a1e3ec419e687b0cfe2647d4fa746b8de26c9329e1e1126f1f53f1b)
(k 7 12 0x43d1b3f493a2e4b61e8d86ac16665f10f20ca322cae46c8b5392743cfe21a8b0fd4fc6c1fd326ac3e8e13f1799c8c43e8e7fa4620c274fa993f41fc9320ea23ed334e8833cd1671b29330994ec3eb31527a2473d0e633d1e1e2a69189f9acf445987478d84f9aea30de1bc694fa2c559164e9fe6707))
(br 83
(k 6 10 0xaf4ccac4cbec61841abdf675c1c57bf44590f35d46186519364c4eb49c3c25c8751b5ce20751f4e62ca7d91d5439c148d4cc6c0738db5dd6d5)
(k 7 11 0x95916c3116ab0cefd21a7f8971de360ef1b55a6413f078d899878f3354997590f28c8d91b91a649fa36fd07f25e8ef3618fb1f6fd20e91a6491b543ee7e2668ef357a6c20c7d518b53ede60ff99c6c3b5d6b71337d9d61f699cd4ff55c1c8b87f4cdf6f338886bcc83bec559371b10d9f8834e89b1f636eb4c8eb26daad7)))
(br 76
(br 119
(k 7 11 0x28c51a6ccb2ec898a113f4d9423b79a2c79a46af08b618d741d762468b65bfc8399e33c28f2357a6c4db5de620a839fca324683a2d96d51764350f07f388fb151333fc1d969d0f3ac8d745d2f3b662838539da35e66a31da99b2e471b)
(br 69
(k 7 12 0x30d2b1e6fb41c5595f13083958bb7d8c32ac6727c83157472ee0efd26e3ac67bce0e33df648c9ba2683d1ced8d883abca3a933f4bc91b3e1a33daa9b21a48d07246ff24683c6c51cb24fbad6e21a8a89f75a74d511591bfe4ecb0c332e0e3accf12b83b0ccb868c31972f27e363ed1b41d56c5)
(br 79
(k 7 10 0x11b92aec8d9d6938feab11b7995652486a0e8375b5c2ddd6a73143f8f357923286eb27a8f99ef3398bb19e76badaa2bceb559230c248cb639c348fbce369b146414ab24eff3f83fc3ca31fe6aaeceb96818a85a3c36362dc28a2a75c9d3acb)
(k 7 11 0x79c3d1b21e51e37070b7798f361cfccf14619c4ba0d864fd1b5d8eb538eb11b38a4ebb6b838a7446c6d9619c1e66b97759869236acfc1ccbb7da263564648c8687d6ad1de6af12f1bc83912af35e8e0cf591be3e122eb76c6d36bd))))
(br 68
(br 126
(k 6 9 0xf322ec7196ff0a720ecb9ac6c4fccf2bd1641c45b2dfe3bccb4acfb45d8f69063abc41d9e8b7d853bac46d8ecb4f9234ecc71971b5d83bc67cdd1657c351b32de759)
(br 146
(k 6 7 0x2ec5da8c5658e8dbcc7d89127e36a715e5b9469b90f4fc29c1e369b20e9b9077f83ccfba8c558e17657d534f89fa3c1e36cb)
(br 66
(k 5 8 0x1073cc62c6c8dbbc839073ce1a314ef8d9fe8b1073ce1a2dcef316367fa7c7991b62996c7)
(k 7 12 0x4dcc73fd0d26e869ff07136629de3bdaf1b22687a8e919fe97a0e8d8bb29cfb22d1b9dadc1fe839fc8da6d7a31cd743e2ecb0ff43d1b6589b798f346c63c3c8d8cf518fb30cb579c36b20ee75b5c638eb97adc26ca7879761de3ba8daf1b1d661875a9c8db0e1e5d89b6bc1c31c63d0cc5879763fc539471b6bb2c15efb146b56b857af433caf1fe1a8b4dbcf1271))))
(br 164
(br 52
(k 6 8 0x27c75a4c77a0e75a8c77a0e5b90d415e62eceb6aa0c236a37791b22ceb5ba9c4593a1f48613e4e97e46414b71aa82bbe0e2f56111341d053fb5431d264e8f320b2f459c5d6cb)
(k 7 11 0x4b9d6b73cca3354354b74e8f34b84196eeb0eb3ebcd3e4ccfb1d67d51b5c9196a0fb67c8eca8289da5f65414409864591392b3d4657ced4ec5d8eba3c156e1df470cacf2c292d94a3c15e63ac41517473b445b3daa9b22e27e0a45cf39188b11a9d13b929e6438a88ba46bb1562ae363cd774725e3f8a310e61a75df338389b31c1470597a2c4cced6aa7dd6cb))
(k 7 11 0x4cc5593e5192f070eb4f92e20e9f3bd4645a0c9984fa2c99a762a22c6ba1ea32be97a1e9327c4593e837587f2ed471de3fccc3287f3be66a328e1fe669f83b2c458d727ec2428d720c8b38a9c7d9de1c4ef8da4a43515045c34fb38a4a7f21a8abbde63cceb15675c3daa1c4d5494519763ecff4310f6197735099a2d863cd1b5dbbe0ea1)))))))))
(br 84
(br 136
(br 98
(br 76
(br 90
(k 7 10 0x1ee8d856b0cd39f8772369b13e6bc866e48597610c32f8c334e6e0d347a4469b5d973113634d1e2fd131a67bb2cf64b856b0cab242cb2fd241ee35c918da5d962368b12e673cd8623c4d3cc10d1f4bb5d5671)
(k 7 13 0x13b331a737165619a73f1a69fca430cd39fd1495a7f31292197271fa488eb1b0fb7e922f78682ad3e699d68b1918669890d64087d6e571b434e244ccb2cce430cd321ecb2c9214e52b43e97494b85927d3983887b2cf334e6305))
(br 97
(k 7 13 0x24211bb29ee7f2954531041cfc8dcacf6ed22a418f71570f05b568f69d4388d9ec7da568bc552619c833cd16690976591f12b48c99a855e698ab7b9eccb4184fd6a4d543391970f0975a84350cacce116b510f22c67228daa1568652d420d5e87a85e681)
(br 85
(k 7 13 0x3ce2a8389f4b90f7ba047520e3d8409ed3e0872b47905196754b84793b0f20eaf3dc44e0a3aa5e9e4c5074562e7d2624ac95bce2a4ce0e26707349073aa2c4cd5b3a895df62a256af22e0efb0958cb879ae970f69f0d76584369a2a83a3d02b520eed)
(k 7 14 0x3b5131052d50245443c8d1e4cced44cf6d310b4586998f3922aadd256a46c8b8b88f0c795a0c8b17e958bfa48d331d067b99bcc27479a2d0f31e9e1d463bcc4e9314098f059992356ca7117338bb2c459f6798ed29c8dbec5385104f4e4ea7b0a2ad7d88379cfc459f7155789b226b53b58e29c4d91e53ad4ed699174144f62e9aad2511f6539167521e45c8d8c787ad50246ceb311e68b8a25ac559693))))
(br 83
(br 97
(k 6 10 0x4142850d579360f64ccfdf610d47d333f7583d932972bd0f23e87b4c86bae56830d33ae322760a47cfd4151934d3247cff27475c34a2ad)
(br 91
(k 7 10 0x39cfc7bbec4c4e68794b7bb2c27f0b3ec48c6e7246e1e1171b6ba8c8d91b52e4252d1f43e56091959b44889e47d3e730ea4691b4897c9589123636d79fb4c8d894d1e4651ca3c4d2343e42252a3116d31323a9cc94a470d2bb312361ce46d79f93f07f0ed489ce7e87d2e56eb)
(k 7 10 0x7f9444ea7c989ae2762e3de1a9912e1ec9325e0a21e7b28b544886956847bac1e46d47b4d3e1aea31226bb2c3acd36ba3d1ab519610d41bad3227eeb568cb0829ecca264cb4e8e6eb4fafc1ae9924e1626427e713aa566b85156a4df611e932345690b1371b6ba65a6af)))
(br 118
(k 7 12 0x5738a3c4892a1a648c7c69a1f2b38aac879133ee42af10f95b0c47c47cacfb8a91f11e3d8e34323e4f9272b75b1c2ac55c3c9f5793f0839fc3c27f1b3ad0f3dcad86a121627f23286a4c9dd62167dc54639ec20d325b8ab27f2907ba0e86c73dbae8ebf16a8589fa051516e57c6df6257155588f13647ad44ae2ab76989528c8f1c49fafc11ed324e5622c7f1cc939faddd6d7)
(br 78
(br 97
(k 7 13 0x10f3d97c19de621f351a6879d699c8425e66879d72b1333dca275cfcf68318e75875c1cbe22a8112b8798e5118e3fbad06ad0f68383f9ec638fead40a6c2868fbad3222c7f0fe4cd1641bad5a2671507f9fbade6bf22a8d89722a7f9987f7b89725e959fc45906bf7584cc999652f6750e1ecb)
(k 7 13 0x2bcc726c479365b97e63bcc5f95e4558efb142d30b690a1e27e661068d63b2c23d9610620d1e1069f65b1c79afe662dcbf7dbac5f933659151423ac1c79afccb55875afc194ea3de0acb5b9f4499334f8fb1273fa4275b2d6e20eb719675a7c75ab57e8b0eb4995e2668f47da6232829c47d1334f89f878fe24d2b4352e4cdd6ad6584faac4fb2c3dd968320e4fe2af3116569334f9154193f79bad7e99))
(br 73
(br 138
(k 6 8 0x61a843fd5afb09f34e568f16a848eb3ce2e6189f85195abdf69b13345d2b799337d9093ed6ed715627e2e2358e7d92b45dae114991f68ba351ecb)
(br 117
(k 5 9 0x8f0c7508f747c4c5bbec2a317478869f67f43c87a3deecb35c8b8ad44c955a88311740ab5871f)
(br 75
(k 6 7 0xd321b131a71f15efb1136392943c4ae528361a84d729e424d78793522f3109197c35ee4c48319448ab652cb)
(k 7 10 0x8598630e1a8347c7b95efb0f320d8e3ec3da0d86a1109859f64258e6991b3dc639a71f61a6cd710b10729638836185ac2cfb10647840ad4bed31a62892940b0d5a23ed311f6987f7ba1ec307b61a16c74d92b21287c2cfb6b91b13e31e1f0b1226391709e3db1e1e43c87922513f88321e7b478b51873521f172fbdd9731))))
(br 123
(br 58
(k 6 9 0x1f68b0c77da0cd31f689943919132271726a47e7220e62fb63a6c45556156512667b7d8999f64cd1c4c855d26669f75afc4da2a132bf7590f4b863c244ba6a20d8efb45c2fe668b289a6cb)
(k 7 12 0xcb31cb704ca2d7e659362bc4cd968d2dc26ceb32e52c317e9941d1c2bcf61ec8322d6e136816187b1965fa2c619a657a6c5fa1a831d669a3d32ad0eb4793618f3165c3c5688f20c99932bf75882a2e811a6994da7c618c32d422e9b61ab50222e9b32c65a2daa30ceb22afb129999f6cb468ab1f64c50d41afc8b9f6579325588343d869b22a576623ee6a30c9186b2ca224689a6d3e7f))
(br 63
(k 7 14 0x8f90784856cf655afcd7998ab27e9b8b8af2acc795bcceb1e613e8b99a12cb19632e6226e3ec3133459234cd5e4de2e2ac26d0255abe560f340afcaf15ac39f91f187370c357cac4395f3363bec4aa264acc765832e4e57898c9d0f958bf9fa64918bf35e4e75a2eba2bcbf35c0faab27cf2cb99898b1caf17e57cfc54e562fcc79fc55f64c44d97f3f14322b3744d3665b1e130b)
(k 6 11 0xd322c830fb41abcc71f6424fb57a6c698e64191613e4aaac4a9cc1cea69b0e28b20d5ed70af41d163ac45946575d73f4c9f62acd70a39f98ef399afc7fa1e5f93321a994253e13f093ed8ecb))))))))
(br 144
(br 106
(k 7 11 0xf346e7e284d775ca41a655abcc75093624683bcceb6b891c2517107418e33365a7444d3643d13509aeed136459061d699a7c91916d7659132532320e87b2c86a3e47e6291895c7e0ed32628690f6bbad6e0ea41b4d5ea7)
(br 118
(k 7 10 0x31d0f35c44d4347e1e6bc6c8f91f3ed4e6bce435d2314e6ba2a29c53a6e46d31366b97eeb978c529c51b5c4d8a326dae35cfb53c8c2acd729d8aeb8da6444cfb1134fbad7e44c8fb4c699471b236eb3ed4e1471b45487badaeb7)
(br 148
(br 76
(k 7 10 0xc3156758af79afc5aa6c30e1a7fb2c3ccab3ad7e3ccd71d67f8971fe468365a7420d964d8eb4aa4c46ceb5587520d860ef1b41da620c34d2e37a4483b5d96c50c318a83b4c83bad0617f1b18ad3488cb3adaea7)
(br 126
(k 6 9 0x2ac314a791a36314a72dc5098a6795b0c618bf1aea32dd16314bf35ca3a566ba9e36eb1de35e564489b28457b5d26f303fcfe33a362a4ce0e848c535e36cb)
(k 7 11 0x14761a74c511b619d6a70d33ac91539aea30a5a36c33ad7e46ceb6b883b4c6bc6ceb53adc3f92613a629af07998eb6194ecb186999074cc5f93665b0d3a49bcc519a61e6af314a3998b71a73718b135a8d311240bcca31e60ae8310677bcd3a49a84c56191541c62ad4759232bf078db0c274c51fe0e41e0b3365861a8c1d5a675adc6bb2d4f39)))
(br 130
(k 7 10 0x1def3132bf1de2fc7f27e0e75b2c65a0e3fc759967da75323fc83c6c83a7672a70897989b1868929e0e2361869d34e0ea74cc7c3fc40aace226275a4c83a673965869a0483a7483aac2cc6c8da0eff1a68d95983c7c7590f25c3fc1ceb659073fd1b69d1d32c5)
(br 94
(br 83
(k 6 10 0x99c8c99cd42bdf6619d6712364ccf64346bc6dd661bf43fd861af1b75a6475adc3ad063fd0923f1b87a8c4ea368a89d46c91bad334f88dcc4eb4544ea373312e3fc8daecb)
(k 7 11 0x18e30cd3838d379a6c3ccfd4d8fd1f6b73cdae31c4fbfd962ac8b8fd3cd869b1237e899a0c7144de6bf1e6d70ff30cce45b2cff15133266fb2668b23ec33891f1ec30e3e2fe6671798bf5b8246eb41afd321327da0c8b9f6711f61fc9f6bccd969d))
(k 6 10 0x619363cd7e6b9c4fd10f3ccd738a727eb2c285865fc7c35c9ca1ec33892d65b1428cc38f97e3ed9617ea332d4e8d))))))
(br 132
(br 152
(br 106
(k 6 10 0x859e61edf6c70204938fc2c51e3efb63a6c85b5c18e7f08963a2f0f8588bc3deecb20a1ae87b2d7a20aaaca4879456ea7)
(br 130
(k 6 8 0x2173917e53a6442d4eb70d34090b63ab4204ab31e161364e526c77b863ab652cb02fe7e77ca45f9de65b1e16f3)
(k 7 12 0x3dca71fa3f5ee8110620d261ae937794e31cb73a8419de65bccd71353bde68d136539ae659d5fa1ae4d8c39b8c334cc74189365a055a48cf30cbaac5c6185bd95e73f053d1c936196eef4cca4204a1799713f51218e9b1e64d97e265af371e64fd537ea0c79bbc4b93e24651204fe2bafd44b2e1635c2dc91b2ca3390d794bf48593e6ba654ebd)))
(br 80
(k 7 13 0x24c893dc618711867b798c356a748d98e31d3a7ea344d461cfcc73bde622677a4d46126833bdfa112c3568c70ff0708ab1e72a315e1deaf3f9464fc42ddf1563bcc30d066b9e6fd46ca44a5e65684a5e739102ad9fc146b9e629c558a7619a70722a26a63c2d122acc331d3af328e724d47790b419af297eaf46b8619c6364fcd71c60eed)
(br 64
(br 176
(k 6 9 0x4a49b1dabf0a38f886ca5963b477ca5ae4a494b5e7e9717a4353f94851b5ddb230bf32e662fcd776c1c5198e27cf35f8716b95b15)
(k 7 15 0x35c6bc6d231054dd134d97e15a6aa2523658ad32c8948df61aa8948daf3517e48d966a9237d8ad26acb355132d0ad32e6a1f63dab4cb3565a91bdc9192d8397e46d236bbb435cada7e83ab513290e256844d1b77a3cfb1de2251ad79cc54479360fb1e70b4696ad716acb448cb35d0710b799ec6bbb5053891f1f685b5c83b2daa217354a4b54142d52635cfb448fb3dcfc8fa53074555b51))
(k 7 10 0x8363cfe0aad19632d8e20cfb29c799f6d79f8cb83b543dd1f2ac6598e9313331d5b3f8288fc34859e73f41c264f35787f5bc8c4993f41d5e5b8cb196f31f64dcfd8f516a8c32fc4ba2a83a36ef236c714e5f90747d445a8d5859a655b5dda71))))
(br 118
(k 7 11 0xd33ac699d7612a23aec26387fb0cc79ca8c244699c57a63a4631dd60e25094ebd31d4613f62a45331b0638a331ec31510f35da68d8bf20e173f2566bbace22368a9d642ceb2571b2371f9fa9c46dde9f9d6d748adc3aea243d42d5)
(br 106
(k 7 11 0x24d17262508fb1967dd44759f6a14eccc559a645dd60b714512c77dc7c7591b23e6bbaea21c4612672926443d965b9d46990f6596e3ed8e899890f3ac8924d430b27e5791f35cfb43435cfb999473f2843eca35e8a342d295bcc6362166588969cc61e2ddd6a7)
(br 130
(k 7 11 0x9d0d356a4c4cb1431662cb0fb34c63b0d5a42c63bed6e139264da99830a358f3165bdc56996948ea4e98a2454e0a33913328ab51215a4da4c50a743ed5a891864cb14369461a6b748a9e7f1b034b0d5a2b66a1c45398b391ee4e98a993784cc6c62ce4ad1539c8ada8b2d2613f5f9574fd4f0b0a79fa7295bdd6eeb)
(br 94
(k 6 8 0x1ee710f75fadc4a536fd32c6593250a747d96e267152e339658c732dfa8921e28e723dd0f65899146a114611331878fb6b9c63648c1af1baca5331285faa7)
(k 7 13 0x9ca8ccb1862acc3658859eebf35ccb1ee8da9c8d9d6c35b8c316e2dd9661cc55a2acc34ec6587793665a4d865116e917e88d9aea30eb53986b712229ec2cb15616ea7758a745d9624d86fd468f73147ea36a70eb5f9a63dd966f1ee3dd1b53adc34ceb419ae196699855a3aa4c6991b3acff237235f8ad14e8d0ff629d59624c65bdc699ee8d9d6a75ba453329))))))))
(br 132
(br 80
(br 94
(br 121
(k 7 11 0x77b0cd31dec71138689b779fc40a6a31d130b0c72fcc614663c951a494fe1472577863a5e1617ea324a7f24ac72b29cbbe2a9d09ac960e18e8927292a74aca831577aec48492bbd3a4bd23869133bd8e44d312662767e1168163c9492a6f21828928a39ba6c86a6ed325e1763fcccc792bbeb207f28c3eb1e27390fe9b8bb28c8b1fc7d63c966acf)
(br 81
(k 7 11 0x33d2342c2b26967b4c698ef859074e90b41cef6799c539074e89b2270d31d9e33d0726a9ec6ddb0f0ef3e9062168dbbcf61faa1a3e77ca441b1c1f54e137293b5df1b4b91f3bc8f9df256787f252ef12977bb52321e7799e3fcd60ebb)
(br 76
(k 6 8 0x19e53b5c22d9e6ba6c679de4cd0646e1ec320e8d90f20c9f19e76a6ea6454cf04dcc50f8dbb5ded32467ea8619e77cce0e4c52941c83c8e1a13e951faa7252224ba76bbe36bb)
(k 7 10 0x23636c344c3f977431f61fd5643d861fc87b0d773518623694ccc94b0d76ef08da52ef5d89b4a45dcd59ed31567b8d71aebf85a5250d7634c31cd344c2c7d98647da62fe46f70c73091247d2341cef94aeccefd18e878a71163f8879fe0f13558c70fd46d4e67b5df620f533bcc708b9998e8dce45393a76c3d8622a7f10f27e4a899de890b59cb3c77bb5a68f))))
(br 99
(br 136
(k 5 8 0x3dc931273f25c47d378da162adf646d0b11afb79c54859334d48f26ef37d8f353c4dd1e26cf)
(k 7 11 0xf727456a2421e19e7313518a8c4d5a79b3c236c34788351915112c303faac9b8989b85b3d5a0bf9fa4c9722422c6b77c54899decf79ca46191e11342d9f39518a35d8ad97689176cf17e2fcbb77c55e61e70b3dc5198679976890bb519e6cf9aa342ade62b5ee28d1b26294bcd2624c9d4b85d93985a26a3027c952f55e6a3488ba6aab26d0b3ed02ad13589925485f624ebb77bcd9f05))
(br 119
(br 118
(k 5 7 0x34cc31864a5770704cb5c9f5787b20ea322e94a4c42a7c5766290a65771b)
(br 130
(k 6 7 0x33d5a4e467ab5470b09d99a5228d9ec314628d3abb21627ebf216af949295d892a429d17e5dca59ef3)
(k 7 11 0x85976890bb518d39790d79c545d99e2ed122ec7b41c41d76cf4e8c31e65fc2c28d7ecf40cd4898d769a161fde644c8ab4c4e5470b1154093a44bcd1a2369307b468a34e87f27ea349822681a5936a367bcd7e11333ce422499a9669b3d02ad056d46814e840a8d9ef36183fc1c3fbcca787b49bf43f8cf41e6a4aa8c35e42379210f69549a657729)))
(br 134
(k 6 10 0x97a0e79b3c6998634c519363f9a626cd367c4d5a1133fafc4eb0c3fabc49b4c3f85fa8caf4d93769b3de7291ee4662a798f31fb235d826e26ad09591aec2bcbb4d8bb7ebce5299)
(br 139
(k 7 10 0x1fa8dafc89a6c46ccf568ed29daea311b8a99e2b4d783aac7b91226d9e44d1687b0c2fe224685fcd6161024ac462a07f36912a31868b1865f95f1313a2fd269594bcc5f91b6ba0e2b71b41d4e48cfd3cd1b25c889da9ac1d2abb)
(k 7 10 0x19e89888b3da679a051b216798a78dafc83aec3b60e24a83cccd344d9eab0f36192917e7b4994e2ac29e3655c3c8db5dda236ed20e20f293da340ff299191b1439193f1fe0f293da65762acc3088b3df68db5c1f66bad59ef32467986b9333f8d87e933292669193a34d571183aed162bc7e83db3e22d316af31da53c6c83aec222bb8391367aad3f21))))))
(br 144
(br 103
(k 6 8 0xbd2d4ab3ec9997a77aec5589f35c77bcd4613b2327c79bbd76bf1de5e93ea717e2257a21e4fc4cfb25e9fa8ef35792923e38b55769b)
(br 93
(k 7 11 0x1ae65c3c539ae77c6c3ce1a1f68f94e779af3f8da2446dde46c8daf54e0e277a74d54a446ddb3165a5c5f8bf53d961aa8d8d541b5c7ea9c87b2d7a236a71dacb4f965236ed0fda7a872914386a368913150e364a61a575656a9452b230bf26e8e25ad513a6acce4629ccb2d48b14750e465ba54ef94899aac4cd434aca62307)
(k 7 13 0x27c83afc27cef578cb5eb5c4182fe7e9316e57a25e62ac5bb2c2dcab79996936bca410f5187f619a6894d97e1368d956d36bc7c03551b4fcdd4357c8d365f92365897a46d30af6995634d6b1b099c5d1b98a46cb6bbb434d138791b34cfb5788d92747618ef1f6bd41828a541fc9748d96bd6b8cb34d3ea7)))
(br 119
(br 152
(k 7 9 0x82bcd46bf1e66591b6994e3b48151af432cd74499e49897b4c85a2ecb0cb28cd36bc6ddab51e60e6a343e164a432ce6498d751bb636b711742d3315d7a24cb74a8734a4235465abb6360f387d0479ca61abb)
(k 7 13 0x16a46d76ed08dad465cb5da1a65b844bcd0b57879986659a6ad3f8cb216832962feb6f351cb65232ced16e618f35f9371507f5686b95b293b50b57905519ec2d5969715a3b56acfb0a043cc79aee1a2d46ba8c85abd02103294b8f323e9494679c2e7e08151c4c40c2c102ad69cbc23e6685b2c2dd2a5550245d2f15a57c9c579fd332d51e52c96c5d2f86bce2b41))
(br 134
(br 160
(k 7 13 0xa32bc1124dabd2717798af25e27290a1cc61ebb04c6870f658837da26f72271f09c9ee2bc971fc8b28eaeb7898bf27caf0a31feaeb779c545794628e3e0af17ea31f67f79ade2a15b3ec894dbcc5aa9626e1f4308794536539295fbf57723)
(k 7 11 0x4b496b3d150b7aa8bf22679abccf15a659e67f19633d0619e9b79a8e5a35cf332d6b2916a24ef733d1f177236a9230a34d96ef31e61eccf5691533d371305fc8e4e7bb2e5361123538fb3cd9e51ca1a4f655d8f33dc143b2c8ca251e32bb6a8cb1433f577231fa5bbce5331))
(br 139
(br 136
(k 6 9 0x35d1309b579294557ef3115136cf56b0c4b8f74d94113f1593b2c50d9653a0e6789f24ef38a8f311565c9c76d0e62ab19648d4e4588aaad2abb)
(k 7 11 0x143aaca4798af28e0e3b4f742d972d0a747cd71aa35c51a1ecb40d6d1232d2e196f38a87eb0c4dbcc8ca523ce2acb2521364fd0daabb91d046b89328c51bcd7e46c8da6d8620a8123679a4ced558d72fc9b27c4daf4955d90b5387bd0c2eddb191267b8d77689f5dc9c2ed7e4f8d587c2d9731))
(br 152
(k 7 9 0x18467a046792748d76d509f8ac6c858bb3b451a9e362eccf176d723646e16a7398f335c9b408a714e37aedab3f14e28d0634ccb4f8fb10b398fecb2161b44d85165ad5dad36b8658cb29e367319e33cb2946462245137b557753)
(k 7 13 0x41867976d54d87da0c6aa36bb538f36bcfc4f9762ed4e2ed9648daf5307d976a726e7e3ee92176a72092a3cccb354fd448b246c83a4667d4c5dcfdae611068791533de6224cf4fc67d24998fe33d6b6127e1f665a750b91d05ae81)))))))
(br 136
(br 76
(br 134
(br 117
(br 148
(k 5 7 0x27e489274fdae49d3f5dad483a3e2fca79fb0c2ecd729e7f17)
(k 7 11 0x2825fc2c4f8899972756bdc6b8734f93f48a9c49cf21cc939e53ebb14b24f47988f74868209f7badcbb9c89194993afc4fe8227deeb70ab4faeeca4d0a76191f3dc23c935693f6bb3d6a24e49d1f9fb3c938833ce7f0b09f20e4ef75f8f721693cfc29cfe254a739a7d766113f0cb93bdd6e24e9fb3c8ca830b3dd7e4fc9fa8a7927e47dee254a726cf29f5d9d48f8a721622e32bf9fa5632ca4afe4e9d))
(br 123
(k 7 12 0x26cbf286bb25efb25e1fd5a5a84896acb1968f1865dafc9f8d8b717e5b9774312f46d3f48c64569762fceafd7d85d8489073f5b97c7f286418465229320cbebf0e69f85cc453a1614f311872f7d831557274a45098b398988f16e5696a30eb72f65a5c2b4bba18bf4184e55b2f7d9274e626cf)
(br 141
(k 7 9 0x10b1f6465366baec5d94661a9c30d8a465762fe167b0fd5d85b2b6fd244b56285da9c9b94e9f11651afe173106597e8b628bf2325aa7e1629cd7142af0f645afc2757e1e59653a7d77230cb858cb5d94e1d49135c47a2c659ae619dc6ba2665a7d8a97)
(br 147
(k 6 9 0x628af28d9f132260f6bf16ab72bd2651c2c8b84fa5c35d6a8b6284e4fe5f9e4b585b2c6b9062549f8d72fd1683858832543db5e462fcff12e918f228b234ea7d96bb)
(k 7 12 0x67a8c51a7462a2c6284d97f2345aec41c50c8d763ec9b67abc4ac8b41867a6cb7798cf116c57d8919f6c5255435dcfc244f3518f314ec3035d6af36299e136b7246bf85a2c678bf85a8e7e29c9f93f9484fa6cbf29c7591c2c8589f9d5f6cf5788f94e9f09b29cbf91abc9585f53c288bebf91a2d76fd)))))
(br 139
(br 79
(k 7 11 0x10747d1b4d94ebb0d7759462bd3665a04759968f17e266ad0818792ec56588aa364954993afc9398a314facb0eb8c98aa75da745094e2fca7998a34cd960f7938ed3dd3662cc45f88162865a6e8d2c937158d9d649c67bdceb898bf2ec3fc54839498ab15e6ab)
(br 64
(k 7 10 0x19655b5c559970f46c2b58665bdc5788aa3d5619eaf2adae5f89d3b4f765c9c56855b3daefd2367b8879fcf75588b3dd5a21eed3dc87b3c569e71557a6c30ccb33d5a21e1fc8b7994556b0c459ee4bb2d6a46c8d95b87a5d0710f61a26cf21e22c7f79c5556c5)
(br 69
(k 7 11 0x2bced33cf719e39aec4fc47d149b246bb7bc64898af4797e13aad2ecbf23d964a4a4bb4cf6bc9c2ecad7d8bb33d365f8cf478bb266cf6bbf424461bcc79b5d6a1ee6597e4ba0f454555a1fc41d7e9d5d88391e2f99e3148556c5)
(k 7 11 0xaf1e6a315a79b0c579ee9b32c3ccd75abac4d8cb26ef6bb0cb33cd75a8cf578eb33d767308aabd8665865986b575a3c5d94e29cbb17e623b45b536bb136a7918af1865fdee2a2d4c329dd71b11e8791b2f88f2bc579448d8935797e2a8391f23dd64f5154a4879ae50d76ed1d59eab))))
(br 144
(br 79
(k 7 11 0xd326669aec69867a6d5e26c75a9d6e628a120e8fa369b29d76730b576869a84b52fd9e32cd362a045d85d9a675add4e24ecb2ec48ced51d435b94346bad7e0d353b2c95a865068abb62a746291f2ed333160e41d1f1366295334d432b2568fbce2a1a7136789d2edd6ab)
(br 69
(k 7 10 0x1e6af32c91afc5799e2dcbb6591b2ed7e6b1765f8ed27ebb33d3633cbf7ebec7585fbadda2373f1a7075d8b567b5c5597e49869b5dda1ae5f9572734d9e3ec8d9ff2b24f4f19e7fc1d76a10c334ccf24469a36d75a90725d6e35c83a9e5f1fc83afd764542fc1c7db3d56c5)
(k 7 10 0x7f33c67aac498fb32ceb3fadca70ab6796e1d71f48c559ff2b5d99c1e6a35f867bcc4db5d6a3cceb5b8a135ca19ccff5dcfc1cd4e50d760bfa1aee463b4a775c6c798d78d9367d8d73ed435d8ed28646df6286a1236516baee460aba1aee0e2ec83bcc5d9e655cac4ad56fb8a861cacfb2ec9b09e95aad9eaf)))
(br 79
(br 141
(k 6 10 0x32cd728410e92c5062b5c9b29da6315e73f0cb6289b32d762ecaf9cc558e6d353cc4272b77694eeb2b21a7599e82854f5f9c8f326c26d4e8d2d69315)
(k 7 12 0x22ad314eeb19610715699d68120e314d326693b2e2a2ecad75a7479a6633ccb9395e48ccf272a4c55a7370ed31662679317e89ea82a4ab3330fe8f97667d0cd354e1e4e53d2729b8c5469649ea72a10c5a792734ea7310b24d9e7498aaac62a0e6595314e83ccd76ff))
(k 7 11 0x1febb156cf1865b9565392357833c7c91ca4ff5dbf415f0733d567fc3c23d5e5266e30c6196e8b0fe26d0b9f99ebb186859e6af9487911f5d99c8b0754dabd571511e2eca5a7eb70ce6b99e1373f5dad652eb16e579da53849eca6d5d8c32acb73b4a702fc7d56bb988c327eb71ae5bbb4658e6a7758c32aca716ab71598faec5096a28abe2b1b)))))
(br 99
(br 103
(k 7 11 0x12b227272563ee6ad513747cfb99a57592569b9135a88322645906811133388529a86ab7d8fb07313095d0d3a4aea27122a5451595a269b61ce4759864ade6146bb498852568b30d5642c56c4c89bcc79a4275cad03291f68987dab445aac4ad397592b87b0cba2bc45aadab1905abacc38f8f39b8bb3cc43e32c3958ab2d47bb0e264ccf7267154844ea2a62ce5f669)
(br 117
(k 6 9 0x8d17e5aa7cc31864948344d3e610834f97e4548b559fc5f8bf559869d23e47c47c4d6a931061f63ee66bf083299871f559262153e4948fc5cc30fe33bed1abb)
(k 7 11 0xc529e929f6bb1769f24c545435db0c9c85dc64c224c2b586f711abb948ab11abb3cd8b311264e98a1069327d769723e106c395890aac2f8c541a0479853d56f32f91f29e1e667afcad068d7d861a1c7d986ab9b879c954f4dc5d88f49956618a8a9e8379cae5246c61cdc5d956799872b0c320e562ac3ddfac39cbecd315)))
(br 79
(br 140
(k 5 7 0x3ac7595e5d984558bb3ae2eed1561dad39b8ab41a260cf69a3c369ed4ec5)
(k 7 12 0xeb2ec8fa4246c8f95b4c5f97662bcc479564d4c28a8931d6a711ecf21a7faec22d7653aacba2fcab26acf6a88f355da3ac8abcc959ee2ee1e2d46d8d85dcac5dc5dd69b19e4ad5679c2c8fa362ec3b48f4399e455e6b595b4eb27919e5d841c90cdd139992b4d4d2ab1133ccfeaf2ed162050d19e33de624c79b14cf69cdc24ceb34d9f135a8d30f6c52ed4f39))
(br 134
(br 64
(k 6 9 0xc533c679e461a165459eeb106f71865f93a16af334d9f21121458ad1faf38b8f35a8419e72161ca433c3ed9e8b55879b3d6a1165a9f6cf5787e9d6f70ad3190e559e6c515e699ee75b3d8739)
(k 7 11 0x2ec7d9e675976cf1165d9198d9ee465d6c317e558cf12e12f3969b1431672f76189ca529325224eeb3caad7615a5dafc8cb0c799762ee72cf252628bb29e0e2fdd61d7472432b24e95ce59eab459745a8f35f8459d6b52fcad67893b3c53bad560a74b916fd0f3678a77eb4c22d8b1b14e2731927ed367bac3d9d656bdd86691074588b56855a2d5ed5))
(br 139
(br 64
(k 6 9 0x46dae79afc6791ac3156618c32bd367908b8d9eec5186558fd578559153dd8630d9f51568eb6b861a745fa4c57915a8b15e729)
(k 7 11 0x6b97618655c55e6c51e6619260ae3f9647bcd556790f3468c5348c30feab26e898af2fa34b21e6932ac5d8d717d5e8d3685da9c79cdd1390895b0d131865d95ef39aca4899fa2ac91aedee75c641e68d578f35f8f322a7b99eaf55853c3cf3618a30769dcd7368d77599e931d667927465daab0ab8c87f23e6ba0e6794a357695))
(br 144
(k 7 11 0x2fc46aec46c53bad7e5791b19eaf558f3618267079a9fa690ce8d5dca45d8b53f92b17707698579571529c838ff958fb20eaba7aec41d56c50a74e9073ed2b559aa186c534e6ecf9c891d3c5d8bb418bb3ad4f070bb33d5e3f52a10ac320e67aad061ec8553cac48c678f633cad8630da679cdc2bcbf30e4629cc534e0e75c4e528b)
(k 6 9 0xcf23629ccf2ae1e75b0c798cf6190733d56af2367f88d9fe51498ff468932367693f3fd865451a7b9499e19c8521e679ed56bb)))))))
(br 106
(k 7 11 0x42d46893ac75b3c2a2792747da2d9eab21622699a2d1b28cf628e4667afc7798e34d4e4841a67b77c3dda12a26d8e20c7b90c4c8790f4fb4d9eaf1164b94631cd34483edaf331f66f23687a9d3a28c87b4d9ebd)
(br 94
(br 126
(k 6 8 0xab256d330c22c36a65a68908db5df661946a72821de6794844a2b4126729379154a5fe3fd4122453ca646bb)
(br 81
(k 6 9 0x3b44cc54699154e99e910a0c553a13b1342d234d59f3911342d4e18653c5453b3d3a26c9fc951b76c3c3ecef8a99e918ff48e7226a91bed1f13f43eb625e3ea721a9cbbe36bb)
(k 7 10 0x49c7d99ec71870f19e559f6f709b8a91367b4c34cc34493a30d4e768fb9187d86d31e4b712c277aa6ed5662b1b1ae3dc6bc6d364ccf70ce53c6c8dc3d8609726e5e25e36890ff26e5e27e36ed11ecf699292c21b4ceff1366b9de1239fbec369135353c6d7699)))
(br 118
(k 7 10 0x30c57a645d8579565da664243cbf30c5397e679614caed2a3fc90aac8f4f8bf24689a16af22a67aeddf2515e265235d90f2bc48df626656bb4a8ab0d744e42af14e29d32bb4f89927c1473f469324faeddf1b)
(br 130
(k 7 11 0x31d9ea321a63bec31d067793f33e4abb1764ccbb33d4721022e160da837d986ad86892c2d3e1564cd9e61ab58ef724217e618fb4e59e30cfb22d26ad8693e63bac132bb30e1a63817d32bb126265762b44caed870d133265769f14649986c79f85f8f761c349f0c22acc34e98a49b1dd71b)
(br 76
(k 6 9 0x3ac1b55e2be6e2ec5dc85fe2bcbb86a244f97627cbb8689b2fc45936c31febb77c547e8fd4f89f9085dbf50f15a45bae1ac50cf5d8958b85dc545dc6cfd779273dcbb28ceb186759415dbf61b29)
(k 7 11 0xef31c2eddf1b08dafcc3236bb778bb4545da24cf63a8c29d7e579861d67da56c72471748446e2aef5dbf42ec5dccccf0c767c3d461f6bf2bcab1f63da6244a46bb18ec318e8f1764ea52176ef3d8c32ecc744a8e3735)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [102, 122] [104, 116] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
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
