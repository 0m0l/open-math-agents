import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H4.R1.H2`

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

def rootR115 : Nat := 0x2000000000000000000000000080200000000000000000000000000
def rootB115 : Nat := 0x7f550000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106, 104, 100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 116
(br 90
(br 118
(br 107
(br 134
(br 138
(k 6 8 0x9dbd43f91e1f92345cd627e3671077a2c952893b4bd53210852354e4252b4a84a91b354bd3b4d9614e512b1)
(k 7 13 0x2368513e830910f49d173911f8788b93c044592746cae4791b55aa42ac7b8f85b962448f6772464e47c4acae1e28ca72da0712bbbeb2ab2bc7b2b26d8dcfc8fa565049ca7c3793647aa636116891228f938459414bd3b77e142b936a990a944be2e4bd2b8790f44d0b90acca0aa223c85a7e4e87893bbca9136c320254a7e4225f4909f80963350ea43d061323))
(br 89
(k 6 10 0x48d2b1154fc2c4f49f8483da7e1665246878ae44d21256fd0651bd770f4cca44e62e203392024051b29878b7a0b1743d13968959c4a18a885c5c9f20285a66429d2261ee1656d2948485cae1eab)
(br 119
(k 7 13 0x1092bc9f09921e1221899199139894a49d0f9192b4de2a8f101968a590895c5c58c162a9d1fa1971f14b84c4c95ab70f4494a131a3c4c47cae2aab2428a94a0eeab4cc26cbb9da6662554a989921c632ac55aa6b6890aba5c56131b)
(br 84
(k 6 10 0x12b22b0b14a426468aa3c2953e44427a87266233f485ea456131b26a9f92152847a950922290bd62aab)
(k 7 11 0x10142c949570f0e64e89fa25322754a55c5c4553a185272ec8d8bb91a16734c9864fc7ac555615e7307344a644555e4dac421331449314262aab8b8fd0ab82a1f2d20b3f48c82a1646dfb312b223cab989eb1595a544c51585a5648d172628ac2cca2571525685c853a42c82882d1e2a85cad1e47c7b12b888e258c55561fcfd14b0506d84a0b35099a5a5b210124daa79e93d2b66e95c5e369f)))))
(br 122
(br 149
(br 101
(k 6 8 0x22682a5e5f2367b92631e9e6f13249855be6be7f1f2498c15594a15652d042ce173114ac12c90d24f114b5228f)
(br 71
(k 7 9 0x41482b1ca943448cf986cdc859113061f491667c90b98a5448cf91ef4186a52888c196c4c27ce251d5f16e52cec9921e4e1365116f3b16e498a161ca40d75f3393e8726299309371f21b5523c8c738d262315)
(k 7 12 0x20a9f2ac7c98e2dcab16e55c7d2a6b0ab26455a7e929b87ca7e364c5233055a43410f0d4fcdc4fc4d4231c5599c85a1a9890f7cadc4b5f298c6d2a770f98d8f72bf151f31b4f8989f31b3dc5292657ca243933159784cc544f98f5b22a958f863ce44f952a548c264ab2aa36f905118e872665e31e222851156c561e9b0de434ab31d0e2648da490f10ef72f86f18e86a1c86a7d2a4349d2ae26b3)))
(br 89
(k 6 8 0x9690d31e430f11e9fc2c4893213349478994ea52244ad43c9f86c8c4251514187c365e456521570f96894d1e4313)
(k 7 11 0x8aa36a70a92ec8da7e1227ccb13f1f8893b2ac13e53cfe371f87855a7c8d9570f89c849c94a91828952a79f9414fd234555a32d76246a72429ca831f054c8676a0c4e1e2831327e4466f1b10f234fc344d82ac9f2fab45593e951869da3c256622ad3b8aa6e3e10d8da4596c70bb27e2a868bb2629f1762461acb11148843a9d3f378d891a36a787893ca52123690a4e9f28225f518a8ab90c3e26f9)))
(br 137
(br 85
(br 149
(k 7 11 0x45433d6c6b13ef722a3bdf27f09b3f9034551ec3242968f91ee87acc7b90a81b0515ac854be4b310ac1a284fb155f3be62871ee3f8f92a2aecc4c2304f92cd1a4c4f92ce229110f3bd0e3f9314451ea5)
(k 7 11 0x12d1373125a848579ac7c9fe0691206779312bd3e2ccef2630348523470b3988819de89305862ccef2630348ab42cc1fc9f4895f4b2a64222e86a14a98489f23caf16e7c9fe070109b90a66305152829dace5a26c7c9825516681a46530f))
(br 71
(br 149
(k 6 10 0x1052349f1962cca91663b952f74d85b3dd0b4fa1c599f2217054f860a2d6e9124e868c10ff158194526df2454c182b0c9891543498a830593a22a5)
(k 7 12 0x7b22b0b1273aa949b1115490d939114ed2981a447c8ef3e54a1dd1522ab33bd034d9052629b4f8ef22294a63032622dd271de52f948d1c8aa1227e6a18259c25de305150c3b7957289333181844b0c3dabc5ba461aad08aa53033e4a4a8aa0c34f64592f2a32d1f329505370f25a5490949e6a2470f49e1a4a43d917277c894b0426e52f94c60701))
(br 78
(k 6 10 0x53c044aa7c1bc879595187a0225a97a571558a6c4d8f62cd3e0f6b38083dacc50c555aaf10d2cc43ebaf9166a2c0e523e49945e4226c9513eb396a444893e26e1e2ce56a5)
(br 50
(k 7 12 0x87206265f2b72ccaf0ee42c7b59a7c12287acd0e087bdd1f309bd365785793703146f9619210ef033e56f2924226b557789b2bc4c6224568e9f81857c7f95a8e87a6c629369f7cc6c9595a49e022bc87a8c3b90e9b588952456e10e3fcac97a770f5292b167370875088726d6248cd53f0d)
(k 7 11 0x12b26aef15e18d4f0315e4f89151d0f53be45996e5395e46d3e215030ee44c9e021ec3e4b39da36772261e48d152cd5a21c8295a8da7e564ac45ab4a51424a95a1bc7b44abc2bc95a7c58c3eb68f891a56b1256a53fa6c770d)))))
(br 132
(br 89
(k 7 12 0x559219d8654f5374344d92256a3444522569769997c0c23c67a7a430b1de1525dcee4297c3c7787321c675790b4f82bced8e0af48a5e8d27d3b8689f3bd57171032650115240533494798e2728714a4050e8f2169f9b90f10f8092f48a344894e5da7e1b23)
(br 119
(k 7 12 0x30c4c9cc8ba6c46d369f063ac48da22ab4889dc7c4cc9d178084dc7c54d1e63a1b27050536439d6724e61f1bada2427e6e163174be1a47d56196c723e66444569760eb0d4dcbe064d44d97731163398dc5423653539210cb19d17495089924450922654794743d1219d3d48446d0d5dcbc46d3f314da9429ce66385292761a2d3b4799629487a1cb0a7a56a7e362771f45c9b8599e887afc6d56c1)
(br 101
(k 5 6 0x2ed1714a296470d0894da0222e91ce48fc9d22c7)
(br 143
(k 6 8 0x244a914e4da7c55c5ca094a27e2a514619364fd06470d12a1ccc347931202a487554a732322238c5536c7)
(k 7 12 0x43a7c13e4ca2d3b91a36c710191c348092746d3115b15b9891c04ad1d8912b50135c0c25f1581a1e455318b881a3c4391e3b8ad4fc34c791a6c81a4648d1e485175591bad9230c11b53f1b0ad8a83990e9da3e4623c7f27caf8dc0c54a032104f8da7f2be37179b82ecad8acbd1706327eb71b21e2b69253c9b36c8e1aa7)))))
(br 97
(br 119
(k 7 9 0x15647cac1d64624e8f95be42ae5711095a1e4e2568f0ea9b2ae3f0112a569361cc4db1e5e4c41851195c551f031319792d9592b9386391f2b8a8c72ac49d1595a3e3f050a30ee8b9388f1154d9772f818a321e470d)
(k 7 10 0x8abe50d46c558ad8dc0c434c791a6c5b9310bb4acfe362631b21a2fd3c81a1a63cbd3645431c95828afc9df31b0a4c46624e5117ca46185118ac0d1f2b063ab6222b49113656b1dfa454ad244a91224c51511ec156b1e0a4ac910be4aab61a24e9192198a54a907b4a91e4c44b4eb234db1e031f))
(br 87
(k 7 9 0x3e446df28ac0c7ca428ba069b14f81887a2f3b46df2a709b9ee068592114f0f1012b94f1712290c2e76b303694b0d3e6361570112d599f3170a633c847cc6e7616c2461a7cc6c3e60248901449ae4eef)
(br 82
(br 152
(k 6 9 0x53c0c539964ad1e8b0735391e40d1626c609228f95871237215dbbc8d91b4d895c151e9f25691855c851181843a7c95a3e162ae2eb3)
(k 7 11 0x23e2cc5061e8f95c141c4b30decb23e57152568f91753895be5963f437c0d0b43d6614e46d370377c848da3e23ccb07147966561c4ad8e29b116a714eb30a990bbe1e29c77b2c1c50eb321e43cbe378fe77a6d761de65a2ca927290acd230d08da1a9f778f90a11c53e48c347c9161c55221a889d4488e3054fcac82a1aef4784f51e86bbd9727))
(br 77
(k 7 12 0x1b4f9888ab11e5598f0511ebf8c797bde2b2b0f996c8c559013f52126a47c14ab4f9011454551f052adde4ec32e9711132fd25a1c62b0513e17d563f5214cc058f1f2de32d8e7c901908c78a93b12f32e2b2b7bc5c9781c68e8f2524798f2f9582faac2fb1c8fa7863cbc8aa3ddf032564bc56c7d8e47d3e12257265de8184acac97a2ecb132af9398bbbdf31b)
(k 6 10 0x2dc85a7c2dd1213e957c862a7d824c420b0b4fb044fbe51f2b10d3b88f11e7b63885b0421b593b9ed3f1f1114150d458c53053e09f50be576ef08fb1c49932ef80a1acb)))))))))
(br 124
(br 134
(br 128
(k 7 11 0x3ce8b2b14f9183791f2b7b923082a4e8b2b87ae44b64623e56c314595a5203fc14a9a287f9ccad2387935565238ac4c3dc3795e6b8986b172537786f06f1ed12af1229f5987b8d649d2d3b152172489ae9e146c32bc459f45ba45135b20a6188d359ee49cad1f27)
(br 123
(k 5 9 0x9b22e87b2d2b09b2967643c4d91ef3a79410d75195ae427d662dc48a3e572730c4793e4ae1f13)
(k 7 12 0x48c87cac958f5839971b09f59c9c619ea5c8693d4b924e43d275c9ea933087aadc87a4e935096249c35987230a744d0732d62619bc89a4eb71fa87a4e9348ca489889c3cf3136579872bac92b1bc937a83cd6e30cf54991446d3e61cd41ee2623d867509f4388f27c8ba4eb33a8931fc8b79a95421fc6b11ba29464a851ce512ef15e89a9c4ad0f89b2c1f4c24692f43cef658ef3cd0f51a6d6315)))
(br 126
(k 7 10 0x24cf71293de2e81cac5455d24e530f043c860e4a61ebb20677929252bb8385dae656c316651e6e46dde51e56156a73dd0f18a7bcac3bd32bb5c8659de59c940a69fa3cdc7b8a4aa3378acad4b3b20648d29252bb83862cac9f13e998631dc9f43aee3646c9598e8d92320658e569394a6c7b8b35d8bb24e522644ad0e93308931669962ae61f31)
(br 150
(br 122
(k 6 8 0x43c30c1c0c2f3236919269183ca45449b132b323626572cb878b3122274c295156438ab264feb983aec9593e879e6156cb2cd8315)
(br 92
(br 93
(k 6 8 0x13aef12f43d9677a6c21e1f4f13609d87c1526558b390f659de7f0b3879bd332b1562476324690a6d3205d8294f3aa4cab3b94f13188cfd0f07)
(k 7 12 0x2b70720e53c9b13226ceb07a3881c1e1e95a7488a1e45d0f95bdc8792343d96555de1de3be624eeb70f4d82b6819d49d4d95649c3e9e26465a1cab24c9395624e1f5311147a7424e54d052705958930b3a58a9ad9ec4994b48eda1274f4ea6c29f053bd2688aae0f01))
(k 7 12 0x5da7cb73bc256b7809ee8f12b809ee27d76b3043c6d7631c87aadee54d0512343a3c91b1c88aae029b25683a522372b257118a85ba3cb326c28b2b41d1e5993699103469563bcb393a260226d62af2364550177891c04949568daee0e2571520e28a49ea6992ae5701479170de47c1c5591547cac80bbd36c3)))
(br 78
(br 122
(k 7 10 0x95c4463a524f90595c4c2ee0e4ad4789c84909824e449ca522798c14f92b41d771b2824893960899d252b888bb51e430f16e3e879d748793e439e751308b34dd2b888872ecf3508918a78da7d0f3cd8315)
(br 138
(k 6 9 0xb3222894ac9b95b1673b80847d1656af15617562284b14ac46963019da6c959474d94a10e449370f4aeb214790c3c5bcacfa13344a575916eaf2469b1f60313)
(k 7 10 0x11b0181abc4d826de717a7a56b908f9591759911405df27252234c64c8774f87726cea4a5339c8c11f5172527bdf65713083ca43045dc068b2b8783ec1e362824ce724068b2b938ac8fb472b35113395b049ca5291136b1252244accae7216e8928b2b93c062705)))
(br 70
(br 122
(k 4 5 0x29d23293143ccd63cc88c6efb15)
(br 138
(k 7 10 0x2cd3740458a036d13758a9444889295663cd2b257012951f271365393e14ac112b57936415474dcfb014788f1f44395e892429b6388926c2267699a56870b7909826916e2fb4f13f014ae6a7d2955713)
(k 7 10 0x90c0c4fc6c83a228dabc83a2248602b91013051e26d8e4ac40eba90c0477ce5565cc4c4adee49e2214f26de695bde0640c81abc47c9c13703ae94f26c57c0e42b980863ac48da66a3b1481a73293de2725129878a3c4e3624f011226283bb1d62246522e4489732980c4ebb05)))
(br 62
(k 7 10 0x10780c8483c6c80a731318a7b90380c9446d8a80c146589f9b94f4dc8dbbd5e08f91bbd861364f88b26c96c729e9da1e9caae27152364044ed8e55a7e264cc89d1c629ee9f22e88bcc8185d8bc064a11b58c94629631302251f1393c060a1570f13187a26c57a90108fa78f37aa9c2430f7ab2c61879b1c8f46e4eef11e49cf54fcdc90921878c716e93a3c12e6aab80c4e2b5d)
(k 7 11 0x1374950530d131964542e64f01779019b88ac3c5cc0627731136194a0a59da9ccb3991332d8e4044550580c4d0f47811e9980c95734f12180a623cc79c5c80c0c659df1b92862b1c94a0b0f26a4a60b0189a6c196bb8da26196bb1214c526c5878cb3cc9bc6c29e7687c4e2af5)))))))
(br 130
(br 134
(br 131
(k 6 7 0x4fc5067f1f0d78fd2c35d625063f2b23e50458d16570f26a27e3bd45ea2ed0b1c4a8a4457ac68b1b)
(br 82
(k 6 8 0x49c0e29f8d91b09f8dc45761972b46c22d972758cf423e5635e362c49193c2c5391e2c5365484f9534113654d461e23c1c49147a7e4f1f)
(k 7 12 0xd74ac3f9ea2ddaf1f23e5886f2ae8f1fe03132267a9af1b16e2c4b76b88fd45417ac3c899ae778d730c5ba451f271de0b78faadae35d361625bb5ca7af8b142d015791f23e2457643e02d73d85b858a55871f186ef202569eaa723e1e71f43ea230c8fbd6228088fd15629b0e229e225649f8095d4a54954562d736cfc48a220df0f5397644c37c3c3786f358bb4fc9e020de1c4914fc9e16b3)))
(br 99
(br 89
(k 6 7 0x49c56c4c6b12b8788d2ae268a84cc4d2780a7444d3249d2b0df1346887ced132275b2182b62695a34d6c5)
(br 96
(k 6 11 0xef09aa566b43c4c89bd48fae421d3a1dd26cb18a2442567549ae4f54ea3c227013b935564912e45b926c39589d7aa544f91347c9155844cef45844e6a7547c0586ad)
(k 7 13 0x4ac80bbc4d8c32e4f526a88a6cf71f0959964d9b63e0618934d9b5332d2b60223e9f13e4d95a8d0ad4b4fd8f9ec43d034d9b58a44c899dc16e5f969fb2b226c50fa43b2d63310f3227014a879ac41f626c50e2988208fb1380a3c43a12cba78b11fc25f132bd626b08b6195eef0fa57b1443b2c3e95e1d5868f9585b2755a1d436a4c988cb3be224c6029907fac9312768e44e02889c53715)))
(br 78
(br 89
(k 7 13 0x10f27c3b8d65392549d2b85a346b98221e5387157a3434a7c974710142d1e2026d0d744d0f0ee47c9e035d46877b5d5624a4fd5d939ed3e5d1725244aa93076b9822b25ca346ba66026f25a979ea899012ec8d27e4f1113d8b8bb42e4a217179590b4f64ea5)
(br 119
(k 6 9 0x44488a2495847cae4e898b16bc544468a2ae27070de2c49f2ae8e28c899ae9f2aeb2c129247c4ae93339281b43796536b10659b6b2c14467aa5)
(k 7 10 0x17c5d24c57922b716ec103eade2a16f1383982b103d636c13b88db04b0a37156b86b9227ab043692216ce2a547a7c4051f6b84f8bb131594fb5d820ded78383789facb5e2a29cd713d53a7d4b1713629452972c11492555f159593d2944ac95c2e4a29e7ac1455ae28ec10d726d6212b5960c562703)))
(br 92
(br 89
(k 6 9 0x13d27a939352a65a49cd70111e40d0f439fa2533927ad740455a170f46a9c4792a3f5324ac3aa0248cb43d8d685c9c12cee378e688c3d1ac5098a233d4382ea1c879bd32bb)
(k 7 11 0x314f73114ec10bb31495a2e24c55926bb8f97e6226c7ea5ac520230a4c4c956438770a25f49aec62a031783895a4d829517680887b15564cc4b556c5093a289596c04bb838a329c8088d62aad824f54aef08d26e3e10ebb24cc518a7b1762b5265114e8d9892b0ea07556cad274546c4398a3bd17101468eb2b4987527e875dcb60e24c20e879eaed4aa9))
(br 85
(br 89
(k 6 9 0x6ba261d61f0108f4484258248cd49ea94eb0b22e87887899eac50d72e94a20f1540c98a530f4688bb5dfaa7)
(br 119
(k 7 10 0xa541c4c5073e9fab125649424d632b8790729e2f3d1176192d89b1483857cae1f0111e1ae89a632d2630944862975356094b1f0a95846ba27358f95935d0944e5a28f1341e621aef332c444a587a3c4388f2b68a51e27072be5715)
(br 84
(k 6 9 0x14a8f2029b13652b2c41d2641d772d08fb0d136289f17cea21c9f2265f5882fa24bb529f489a3e8399621f31444934051e8d)
(k 7 10 0x10711317e0ea735c578932ec8f926b12f93f47cacc3c96a2aaf4488386ba63078a97c2fa3e4ae1e41cd757a262e9522a314a76086bc56220d788c5462b06561ec899365786b8d744cbe7d58c5431626c19aa7c8a852a7b255389f1dc3158229f498aa3e561834721ea3c562703))))
(br 71
(br 129
(k 6 10 0x46d2911398b1435e4a958915985285394a6d6bcf52b6092b35e630b0acc4c2be752367b09295820a526e9e9f2264d986ad35c4dc3e6235d494c498cae2315)
(br 119
(k 6 10 0x88a1e4c64e89b144c4b39393b093a2cae1f011861130924495b0c7ea1e9b9889f30d8252c7c93a2651d5929656a59131d4c32944da564ad5293a2849cea809accb26c578756189b1ac7152caea715)
(k 7 11 0x56c248d27a44a9435e364548aa36a7316264ec9b18252c6e3e44cfd49c44cd798c54a511a7e83ab5ca59e95ac185a7c25b4989880c4d1211b136290f53852c5484c952943c448a5244eb2785acc4b4da404c520230a4e0e14557987014c62a608c114b0b09ea2aa560a4c8a89160b153e1364894a4568e8928ec52b25288914a7593c2d66234a522a49d664fb147a8ad9973d52a4d532b)))
(br 57
(br 141
(k 6 10 0x2a4538c15252a49422a7d58842ac436b054f3d4fb5c454c16b83d53653cfd531f060a54cba289f254cb938589769522a9f6b8a5305eb2b15307)
(k 7 13 0x22b2b16260c7c93c0495a4e4c44dcfd078f8cb3bc58cad070e219d1158a6e2a7d1de1df2f1de808e258898a4e1f2b15224ddf1f4d9031de81cbc2949377c7d4e1d438a9480a65673d12b41d36658ef4ac7792a59c1d7643e0216283aeccb20e9fa6e3f2d08d8a85799c937e849a6c5793653b5e0621e9b2bd0b0af2e9013790f88a656729))
(k 6 8 0x2bcda9b15f1335c618775890749895aec83a4d0e4ad0757a54658932c5364ac7aa27073b8499769b43aa43049b8fa262c5ae9f))))))))
(br 136
(br 134
(br 82
(k 6 10 0x48c9f93f9eaed0b0f34f8d754c7c6b9760ef43b5c8f54858b5d1327e9b850bce7af54fc6c3cc83aee8a6b89bb5e17030ef0ea9f8f88785c9c44d3e47d76515e6f7)
(k 7 12 0x1131df1b226f71df270bb95a3e778b113675a285193f1f3be4e16ead4acf327c959e68d7a8559eb1b044c6d62f309b8083da6e53036bcfc569e66b98642d3e40cef25af358842d3ed744c27e0277c9cea40481b5d1315b80a17273d51b231133a87abdc3de263dcbb42e4e754f8a722644e0610e3d8af5b1ae4f0103aa7caf93c2c8992f7abdd1ab316247c26de6b123e47d5675a29eb07))
(br 150
(br 84
(k 7 13 0x41c9584da64ab3b8b326cb94385daadaf0f1264697c43a0262976224a39dc8749bbc3bd36899ae9f05cacccb7b859d1498aac87b5e02424c513135d324ad570111b55aeddf530d77985ccdd137b8c335cb9172bb8393c44d096591e23c5daadaeb7)
(br 144
(k 5 6 0x2269d2262651381b14f720e173073be12172992adaebb)
(br 154
(k 5 9 0x35cb3819e621289213152cd5b371152ce4f2b0f759c4c554da44d16425137796707)
(k 7 12 0x226f7131809ae89a7c4499689b1c80972404b96ba27030b92622664e898088d2662aef1134e8b95d9034ac469332744e0244deeb31e64bc7f35c9f8b8d7264bb17301172f759901262cb4dc80c4c79cad8e2b415e99808bb5cc1d2b02e5773da99012e68ed72ab131012e6562e5ae40480d2e275d8189f18e3aa4c4e901449728d262848d72e5762e53180a65de6d))))
(br 122
(br 99
(k 5 7 0x9b24c9f1265d27e5f62a1668ad74ba9d2ba8a8baad25626e7e3dd662568f07195a6cb332e2a8d)
(br 89
(k 6 11 0x54c7bae4438cb2e4da22427e875dae4ab52895d744cc84bb3d09f7b92b87a7411f4913a94c4d3221f2b55ab443d1595887a525ccf4da45692908f729d528d)
(k 7 10 0x83aecd71764ebcc275226bcbc4e9570f0bb8d91b2ac1c5498da6ca493a49a3e2a176628f346d4e732ac53a76429f11e136479b67a23d5a0ab449f443d562368f11f0f27d2635ccb2ac95ae5773d528f711b9fa9c47e5629e7e8919624d1e53c54479966b8d753cf51aa9)))
(br 138
(br 86
(k 7 11 0x29c4f91a55bbc1328b27ca9b1869598a709997a6aef84a6c4c8b3126ef9388b933373be12af08f459522031f11f376388f28a5f11e63a6e8b77b0c9488d27e36292a3a6f0311a3abbd1e27cb326aa4bbd56d7)
(br 158
(k 7 10 0xe23cbbcb31668b859a9e0e29e062ed0343dde23c77c6c43cba599013bc714faad37311074dcf34785f26c79a3d1626d523cc9b20247de68f77b0c819de549039b8b109fa9eb3032b2ef8d82cd1254a94458b14f9527d55b5c4bd6635e2e41d3735e064bcf309f2ee3f4b0d73ccda3ac6ddf09)
(k 7 10 0x2023bd1223e57271599fb5c1df0147863c3c9fa969f4d84da0f3f6bcc49b9371e7079ac243ce4a83a4e9d1de40cef4ac2a72b80847932ef81a6e6210195a3ccb2cc256a12562754a8f79bbe4e18f013cc47c8f80cac49c1b47d47cae0223de6ef618f301ed373f16e47cae07292064fddf1b0ef4492b51d3f3eaadaf5d)))
(k 7 12 0x11315e4fc9c16691938819ef31b48c32468aad0ef0933aaa4b3162af10781923485dec3a2881aa6633d085cac9b81859a3cc7939494d61290890a069b1ee81c4c958a52ccef4ae9290c9d3a1454589d4fa947793635d2b93cfc8184fcee44937034390385cc41322e51b27808bb28b012570b818b926d137baceba2067788195b87a64af1ee81a95674510359c267b25)))))
(br 88
(br 134
(br 82
(k 7 12 0x29c7f35c9f0bb35e2a7b827c9fb5e2aef918cb35e16871365489b29ccb458a726d3e17691cf5df3b1965392226d3e455af171963590b2463bccb97a571525844c543fa6d461233ea2c389093ea7c91a5e3bccb8792381a3646e126d9ebcc4f89f6b907538fd1ae4ed76ef29877b5d460876bbbd973509b32e56116a71469b116cb8788b1fd3b21d763bc9ea9c29a369b4f8ef40daf41)
(br 131
(k 6 8 0x1e648d7610f35a2b0c9191b9e90f2ee3e2443f90ebb9ac2421c9b5488fa6a94db48fa164dd24ee15696a134110e55cd52ad7)
(br 145
(k 6 8 0x27de684b5c2ed013ce121dc539365ba55ae6b04f9361fc9fa1d47596bbbc28d363bd0e1aea38ba52c3)
(br 138
(br 154
(k 6 10 0x5328e024fc4c21ec25192aef22614c8984a9c89a3646dde23f0151a6c4d843936ef84b2c9da3e27e2646e0626c9514b29946890a642946559f5ded7)
(k 7 11 0x499367d2768909b2ecd743893798d7858cb35c9b14e6589f255ae4d8fc40daf1b9ddf435e3632e5635e1632cd70de9b14e4d9af1b9d9133bc9532ca735c3f90e45a6e5e4509b32d2b1964dcee0232c9da5e9b879033bdae8d0a7578954d8956b8cb10f379269b35cd329))
(k 6 9 0x4252713da0a525063623527299bc35cd6b70d729e3610184a3527298d751cd426aef5791f3bd86256778f361d648fa3651cd53640479ca477a07351298192979addaf3f)))))
(br 126
(k 7 12 0x9b4acc7236ef1371526e4f93577a944f9de21d030bb9e93243bbc4d63e9f0e641e07292064d5de4d53eab4dcc441c83a6e0605f55cac39957074a92b6391f45c8ab1ddec31350c12266e26b0183a562e45d1f135429355dc6dde32d8f09)
(br 138
(br 154
(k 7 12 0x1094a87f0a74fa1455a2e7a5d095c1c519264f8d732d0e659ba521de5395d1367794f3d6bc0c53a565d8956bc1e364ac65c058e6d14e4d8c59c8af26ca59584aaae0211b539370308926e1255bbc84a55ae8d1de1766bbbe0640cef084bbd46498b0b5d3f373284de36d726f0141ce628c4fc4d1f13ef7237032068dbbc4a8ef45c1d5604b2ae031304b49e02ef21280b2d8e7d)
(br 148
(k 6 7 0x9d2628d09b7ba0f170cb7bb1c2be262bd4e2748d21ea3c4d074d88926c9512a5388795e6d4da35af03)
(br 172
(k 7 10 0x20679a6ccb9ecac4bd3d7791329c79bbc4ae8e4f67ed781c6c2553d2e9033bd1a1e685cac4ad3d2ec5c79a2653c0c27a5d8bbbcfaab12a32cd78b913095adcfe43b5e062bc9b0fa27af33f92343b5dde9d06b8984e9273ebcdde10124ef33ec2596c7)
(k 7 12 0x25495a069b18f090d74ad5212ad729c45a6e062adde32d8e8d15e4d877a6d4a9d1014d9ae3dd073cc9d15eab1e69f1e67baa65620ea72c62744fc6ce29b26e4ee36d78182b93b2f1339ca93237791325e91bbc84b2d8e7d))))
(br 146
(k 7 11 0x10f42d010d785a363dc55c251b9aa7c49e021369d137297bc5c12a9aaba0fb5d30c4dee47ccb808cb84b1c27491c3e021019acc49d87d4f66ac184bbc61a264c4c13cd3d7794f2353d27aa514a44abd135393512946cdb312364ec8c46c9d9ea95360da57c2c2b3233044fa967b1b1829d04dcc4da60ca5af03)
(k 7 9 0x60a0f0349c9ca3449c919881f58f1360d7426c81b5e1e4d455a6c5498ec335e3e2dd235043050755cd41567f8396f030c19484fb066a1dccb91b1e26103608c141e6b3718240d1783aac26260d3c47e4e8965b1e132d)))))
(br 82
(br 154
(br 134
(k 6 9 0x8f9ef2b27c5caec819fad71ee3a883a9c359767bacea247c549675144a44455e61fd7642c29e2a9ebccbb4590b3dc48a9cbb5988d9df151265dc9c1266d478be53cf53ea1)
(br 126
(k 6 8 0x51c7c93236a7172bb0d79b85da9c8ba16d755a2c8a9ee53d0727698cacd785976b3166538ca1aea10a1a4a6c9ea9e3629c5091f609d51e9f)
(k 7 11 0x1e73d13f0b093a3d3e59a122cd56f70b9a794e6b92b2251e2ac8f7b895976798a76ba846b8f72125629daec19ec0c23dee81a4245cf3508bb27c22d57211de4587326e85c6d3ea112b1e66bc1d16c13e854a3c47a7c83b5d210fac146887152511de35d523bca74fc6c32d5277aac4f9ae2ecf320ed755c8422cb3959ae5ad3e2c29f47847de69f8da8423cf307547b5d164fb067b15)))
(br 160
(br 134
(k 7 9 0x1232369f12140ca2d7256136ef878a96b95d11b4dbbd3f1f11e2072b3a91b4f91b11238bf446ceb036bc2c2dccb23cea4ad1321489aa61e2cc9b23d3ef7090b5d099e89b24d721f4a9224b91664f8d7549c50e3dc91d44ad91b91cf43f84daa42f8e2b343ae67620e891aea93bd56bb)
(k 7 9 0x44d0f9584fa762e90bdc4ad3a4adee25646daf69256878b9275af219ec0c4e9562753e2433d27566f50cb29cd78b8bb77885a4695a3c9ea571b4f8bb3dc4ae930b1ee85c5d6646c538ef59aac0df176b93e59a7642fd))
(br 134
(k 6 9 0x59c3cd7152f32ec3f9761ea4dc6d4e9f08b2ccef8a8498ef3fc5446d4f3d4f84f9f43f9b57613b4bd2b36c544f91f36cf5e6a1093a3ccb0af23e167bacd3a42c458af59c951291)
(br 138
(k 6 10 0x7988da9e2e9f262305315387118246a3e561b49f8984e8a136c6daf03055cf49d262fd38942b315f11e9945e6246c47a366d5088b1fc6b9e69d60bbc3dcef257034787d5d821d1e7d4489eaece2a9)
(k 7 11 0x11b2370f4243ce1623dee42cf78b88789d8bbdd66425de27411e959aec14e9130b0da43c4ea7cef29cd760cf607251318583064a98c2c5ca3635d833d8181ae9d60c948d91f44cc5de47c32cb326c8fb5d3a44c944f8d760cf62efd)))))
(br 76
(br 148
(br 89
(k 7 11 0x87c95153d489891819ea2ecd743dfa43e020aea3e26f740447c0c55c1e8e5d1ae19c7ea4a772167b9075da1e1e3f439c3d274544050f5c8fd4b5230347c8c2b626495ae4560e455217a87a9732b1730f172bb17685b5dfa14535e1f2520e56c6b89cb45ca626bbf6026f)
(br 99
(k 6 9 0x1234da26f715d87c050308999644d372380cb4579866588d2b51308f4695af74dc542632b619235c891c7c3dae4ee20249b0c91ae48fa1e49cc536fd)
(k 7 13 0x10725b1332c44cde3fa6cd7089a6ccb9189b8a8f5137151eabb83c84809ea2b4989ea8d8a89196e4d9af313d491ae4579ae7aa25fa1366bc3cf74b44c60f151726bbf62e3cd073d444e46172bb83cb48f92b47d36172bb839aefd90a5415791c9498bf4235371595843d474d95b158984dcc4406472d262fd6b88089b5c87f6ba272d28a98c5498bf60f03)))
(br 126
(k 6 8 0xd70954d8af425de40495485ae89186479de46c25602c74dc8c45d214593117709778426028f0af4996e2eaad2b071eaaea421ae9d31cde07380977093d646b3)
(br 122
(k 6 9 0x12744d0743d2522683cb47b9318787bc4c185ee2e4731726f5dc3e5a84acc2e49d8985c93b231ee51d235dace1e31459a745caee0f21)
(k 7 13 0x2e444dee2ce0635c6bc6c4ae3f45206254ef2cd76b983863a246397259bdc558ef2cd72bb84889acd2341cb920e41cb35ccac24cb75590722691a0f03246ef12b44cde91acd7261136619aea90a949d8e4c4b341dde16f1348e070980cb420248e1e17606b35c848d724ae26f712b7bc0c95881966b930c065a2bc1ed8eb935c35e062bcd780acd3b25))))
(br 70
(br 148
(br 122
(k 7 10 0x85a0efd16ebe89320f7da8c542b485b5cc242d1348acc4c4718a859a2b2b24626c708f32c952ccde49885a0ed73cce22dd2324d230d0b314f2386895a72a3ace2612f4d99cf38a8b31268b0959589579c560f21)
(br 72
(k 7 11 0x1131134d9ecb71fb070b726c81a9e4683c34137254b6027e8a726e0613653c8e1a227392270383a2c0cb60a5b137b89b8192386b1c819ee8390322e91c0481a4e89bdcbe21c41d8a32d074e9dc3ba0ea787885a1c41d8a859ed5eb3)
(br 92
(k 7 11 0x1030fe49bf4818c71aeb37e87bacd0706b4e94f238694714f3dd3653c8d0728eb3909c49187b1134d9b507818fd24683c852a40d0f276fd20693c8423ca72be6a1bc8f14f0f2bcb226ca72bca33959c044d5564a8ad638c520287aac40cfd40465c3cee83a7566c1)
(br 152
(k 6 11 0x21eb38090f21e9b35e07251864ad3635d2b2568b1aeb383827649a8e8f4dc3cad0b723d4ed781c54449265688929c93878b340e0223e83ab481c05861568914f0321e85acdaefd)
(k 7 10 0x139869fb0120210b35acdaec10c344d121ae4dc8d072cc1cd2a8189b2268f0e63dabd66898085692ac309d819fad760954838cb26d8e598c722af741c6bbf46b9ee79a0f0d38859a0eaf136c322a1571583c4e4243cc335d8269)))))
(br 128
(br 92
(k 6 9 0xa71573f10739a54369231b4c11570739bbc0daa79187b2128f9898221c15cee369d4a797e0f0314ea909b37883c25274788ba6dde11f0315f27628ef3590b44c3b91f0341d4eb3)
(br 134
(k 7 9 0x44cb461937151525b67e919132e2892a62a7d0f749ea22b6ef2266b95eb39c847892ef15eb38ad644794e4da463bcaf599232cd522261b6468f2067f17193bbc8aab6af44c24136539464621293bbc35d656691)
(k 7 13 0x27caf47c8990712b153e85198828d4e122b298959849b48383190f3110f598a8adc9e12ef13657acd123bc951eeb7a12b3073849ae9f608870cb8ab5c226770954a3c83a2e4863e3bd5e41d154c48ba3f5961844c5c4f95244c7c47d13156b822b6f9889f22cfa489448ad66261de891deb313644c545991777b0499a2a2bc7f8ba262bcef28c1e12ab)))
(br 96
(k 7 9 0x9f31e26f70d785c0c62986314c78990b5cc84314954f863916ab3e89511e63ab58613f1b13e8f6bc5447cef5697211f1513f0b6bbf46b9660eab327d1e7b84fa3cb30d29b8c7899dead11283a562b09)
(k 7 12 0x41c6bbf44acd78a8ad35e1a7ed64818c31ee9b09b28aac4da7c3dd3661ab423e062ae0ed78a8569af151ae8927a455ae51848ad23655b5c559864550b47cab6b9843dd365c885a3e896b945fb3113e425134e49f3ce3644d093bc41e273909b8a9669f3cd561e62bcce891ee9b639073cd73210fd41e3e27c3b9ed070e63b8a657ace162cc89a12c7056d45670d7b82ce170320683c858a91))))
(k 7 11 0xb70c12466a4356f131165984791241c799a5161dd230d1123051e29cad45923035bb5c6090d8388f10341e8f2d4356625ac721b0749ae4838226ad26e5b016392d1074dd138aab60605dc1d156ba2c4db1dfa1265b8be47a245b926a1087509266924683a449aa461dc9383ae61ac3)))))))))
(br 98
(br 118
(br 126
(br 97
(k 5 7 0x529571f047a952b2b2560ee47cae36f908d9dc8f95c0c2c4a52ae3e91a06ef)
(br 87
(k 6 8 0x11b20640d374f0ad23e3685852cee073710342d024dd5333d22b30ab112529633b87a2e4dc9dcf636ef)
(br 142
(k 7 10 0x11f4aaac45d5a47d5627d66812627c8c722f0167a4259a6433dde11b77b3d4e33cbb4f89f246cf59a44909de46ebe2ec9b2cc8b9da2e3048ba5677a05563bcb3166511f295966779d51723e77aac962548da7c52d22b31618dbbd9ea5)
(k 7 11 0x1572b1626793f230ab90c0c95c6c414ab4fa4214c2fa02ad63c7c4596619623e568b2ce7222cf91572b21eef21687acce6242ef4dc3f91f2b819032cd2b242ef5d8a5ac6ef2461575d95c642ae421966f47c9f23e570b1372ae43030ef5d94195c6e62a5))))
(br 96
(br 122
(k 7 10 0x8f2cc93a369f1564788f152c74189311e8da7cab8f9215388f2ad670f242679214b490a5b370879ac6d3e4ac8dcd44f9532d15267c8557130cb4fa3e89859ce48f2ae1e4ac958a732d139aa7e362732b46c55c7d8f05)
(br 82
(k 7 12 0x11345c54840853a06bb1d8b84b99653a051b12e45952ab23632a7e430b08fa78ab9591323655bbca790c0c29e423bd2b8792711b5391b65c762e4951d23a23656ab89be45064e45e621530b43cef40d1e4ad0f5592b44e3705)
(k 7 9 0x414ef32c4f88bb1e0246c4e656c782ac441501639012730577ab42cc9188f95a7e0227e171d14e11f0312d47aa487a2ca39f287bbd562cca712b4091ea91454091e8da7c9094f808429fc99a428d95854d3d2b87aad0e2b4a711ab311e3292740e6e8da7d2313)))
(br 84
(br 141
(k 6 10 0x3d48e84fbe5ea40c4fbe51f3720a43df267936474f547cac1232730e0a58521445eb1f24223b2b7cbbc1b4914f9ea90882a3ccf959de4860613647cac90c74479454dc3c9ba7df313)
(br 99
(k 5 7 0x4460247e0a7b16640e6e485deaf1373d9367c848ccf8fcb6031d22211259cae1ef5)
(br 85
(k 6 8 0x3d50311e8191744e5b570f589895c4e074522644d0147ccc6792b4d852b3d668f92b2570140dde19e9f2cc67d1627212428f95e2cd1f3be3a256f9256b37a867cb4599f267d16270f)
(br 71
(k 6 11 0x4443d91695c048fc150b15189a22f72230309193a3a899ea4ad1d44d9f2d037a3e8cced4a2cc294b3a4cadeb0f2067c8b3226f9226cf808ef3e493a264dc0e2345)
(br 64
(k 7 12 0x96a32909191372152cec41448cb5df272164e44dc852d878a54fcb382bd4809ee4767215f3b19e4fcac44e328b15e4f99e7b90895bbc89acc8324e77474f596cdc938f58991f25690c4e0220c770af3cc861644c9dbbc97acd2b25e91a569b29e959374114a678f933d367922247e424d9461e4441dc9b909e490937889460644c33e5647d37010ee4dc0e5b45)
(k 6 8 0x4dc0c59c2c4ee02ef0f924e1e85887be4b380cac136cf80a171f051a5a5647d234ae0227caf25711818a72ce1737))))))
(br 72
(br 144
(k 7 9 0x54c77c6c32cef5da9446ccf8987b77abc498cf48d1b2b8bb22e8094c4057645d2ecb408679e4779451939a9c43dea85a0240d0b44c33d3243ea72da291394833e570115f039b90f12b67c044ecf64cc0d8eb3)
(br 162
(k 6 10 0x10b19f1310b405765299f2b067bd62627e95c2c296cf9ac4dee40496a032b87acc7ba1e80b1c33d1193a3e87bbc3690b26313809132ce520b13b95aef0ee0a28156cdc4d88156c4e2303)
(k 7 10 0x8f4f9670b0b3478af27695acd8f0f12b8287323cc792c0c15e2e5990f7790518659ca60619eaf11781acc80a0ab163d744f9663bd039488e9ea9f3be3633c77abc4050593ac4b363cd445e168192b25659d6c8da2ea73be0a30d310975895e33d5b2780a04658ef8d90524e89a7d1725625e264dc0c8f996c75893722e81c4c44bbd5e24681a2f312469592b80c7487bd46784793f039bc4d672d)))
(br 144
(br 60
(k 7 11 0x30c1371d3d652474f58da34439ea17667a6d023d4e69907c8ef4b9f62620680cc43f91387be4cf4d8a79df0312b77a3f01618f933c44df30f7aaac28b034da6e09b46956f911a4092acf89880a5c890534690f44be5deaf1277c8ef87a1629c91bbc3da5e9b8192b47c85b2ea652ccb257131565794f039b88fc2c89a56f92570320687bbe36a5)
(k 6 9 0x1ea8d1365789f43dea811294dd1b09f89bd55e8926e8d90312e2ccce2ed97531032ee771b1969baa75d0bb32d1502a5))
(k 6 12 0x89202b116440d6280cd4166f585a0614f8babe02811378189b2be2e2bcf587be420281a6c2549f40d371311381b0c89bd5562055e43c89a0643d1380a6c81abc89bd5662571322703405632d))))))
(br 142
(br 144
(br 131
(br 76
(k 6 10 0x1e4911de14e91599cc559669712a77aec9e87327aa451e3613ab30feaba5852956790e6898aba7a752e1ecab26d522e4a73bc7f5dbe4559762a5370f19e5d92233d4a33d86405134a5368b)
(br 97
(k 6 8 0x204b9172611762555e26d7228e8d5591b2e477aac45b3d4a790a72ecea45a444d91619e559747395845b3e462bc24c9ba3b3e36a9)
(k 7 10 0x24c2fa2685aac49976558a92ac3c8de33a959e8b15e136755489726c953bc8b5584b916379d477916ab52d04122b32bd1a2bc4daa5261361e4c146cd481272858afa5a4d5606b9b9734b0cf1fd56408cf45c545052e45c2d4b171220ea45d2c77c6d261e44da541371352d029d55822d824ed041d5172ae7a2cd7222d9e795293d53c55a3685ce43ad2ca59299ca444087955c54809391174b8ba751aa7)))
(br 119
(k 7 10 0x2ac1c4774685dae4ca9d27a48c99c4c679572b46eaaa91564ac29a568d2ad5e2a4ab6189945c9eaad4a791529388ad86661325cb2e460ab2652eb92bc55b0e570127691829d264cae4af296362bcb929656fd)
(br 137
(k 7 11 0x28b5f51c63d3c459525993e578c1a7dac54966a795e31d3f5713e33e56515364dc4d916c7a7bdc4f94515e20d53559589485fafd2c1e463aa53253d1d3615e4fcdc52aac4d8ab234fac7a7be495899274c62ad1629d29598a746d3e15e8d27cab6390f1bcaf0a7a3a7d52f5)
(br 149
(k 6 9 0x559161373b4c867ae616f713b4f8c322d563a8ab2e4b34c9372e54afd2664598613f232cc5cb3d33012661cc37a94b90f254a6d3246d86f9)
(k 7 12 0x10b1f287a16274b9809eb574bc80a52409172a57245d015594c15652bdc276034b8b8a53e61e18f0191a6c529fa3f50f9da46294b93f616b327645d1b7c84686f52ced1b879231f31b2629eceefe052bde771718f0f04f933014e86f202995c81bd330163c8c2acb35c9172ad4b0ba7b2c65a3615e81296930ca9ea962e2951b13f237e86716723809234edee13ecb2468da9deb37)))))
(br 126
(br 124
(k 6 9 0xb92965648d2b5992b257074e8b91568ba966e81040aad8610a678b330a6d322ac9752849082a6d86559494c98573310a749895a055629cab19683a564b2e54ac1)
(br 119
(k 7 9 0x1c42bcab4a932c309555986405260b387984aec0532b90599e6621e54138a944993e27c53b3cd211b67a9cb33a8731726f48d322767346c9da36cf52a44539665794f25d15123a7a57695289dd3c5992f1714b335c88a87352cac4cc8d8681)
(br 139
(k 7 11 0x4a8c14f9a44f9414c901504c14a9744f8a726cb94c9bc8085ca560e14e4da0f4b46d9e2964bae582930c12cc9f4e95625c9f8d89120e9bb059e30572a52162cd0a8a92e10a4bacc4bb048fa6e26e9f15282a5a73072589ca9cab2ccc123655966973b83dd0159a6cc3308a5256b310b9cc1c17d4f4bb057281)
(k 7 11 0x61932b92bc4795e17461a052eab10539a36558829cc57a04ab2593106f82b0572a522a2452e60828a0a4b52a7c5754f87a0e1726f29e8108b24662a585867d3e460993785cd3d4152c3c3a9324ed3f4dd4f4084ea0471172679e49152c2e9224a9f1224d89186137cc5015ca64244b933a9656b311f12f2b5589722c9f2829d6089b46c3064a935c891a57411568b40830ab4b326248d2b80ae532c7))))
(br 96
(br 82
(k 7 10 0x22c83cfc14ef307323d4ef79aa7c4986f4b8f74151e19e9723c4191e6f549254f86791f0b2671545cac2acfa32d073793e4544e95647ccd16116ab13e4f51545bcc4f53987a6627e370553be48d89320e975c8a720c4fb2d3a22c7f5590b4cc2d956f7ae91b14e65a0e9d08b53aae2b17)
(k 7 12 0x18ecf22e22c817c845c04f963aac08b5491b53be52620487be44cd0f4090f59a9c44e6687a2d5645442c6c539fc53df30f4f85595a8b12643c53d2e4599f13559f58ef5022d1ac75694e18e8b1ef17598b308145dee8da9d3e9104bc5d6625ca767882a1ec720af90f94ae6632e2ea922e46df2a74987f10a5751a3dc47ccc42c3d02f91331f52e47aa487acd56b9))
(br 138
(br 84
(k 7 11 0x79ccd451173be9e516930f0fa93b1c859070833be56f9a28539def99989b3e58f6114f959de3d4ef99849a6447a04a58789b3d58f311f230d02586662268f8f393a0447d9e99a283ebe41f5564da049963c044f87ca7e959de5b31d0f4c8ef26e8fa0e77d15864ae6711)
(br 60
(k 7 9 0x558ab4a8c30fe87aac87a95de44c95bdd0f59cc461853cdc4795f2b7c85b22653867a7c3d664cc53d3caf1f2c37794920f4b4cc29c29de69ba7c3e2e8125677826d031726ef928e57bbcfe586662acaf061cad5e53be420586ef2ce8b01)
(br 48
(k 7 11 0x15e9f15e8d11aab13645d660f37cbd49b538b345c39a9ec71f287bbd5e18f4f07f57c5ca74f8a7116ad61853a6caf1dec31868b07f43d3677bcd56811660f93fa9c3e4feab2cc568f940566c74d88b09fa6e7f53be58699)
(k 7 12 0xaf7ca344a8b33bc2ae5630e6ef988a029918e558c75994e13e8b0fe4fa64a74d9072cc46a9d5e3bc53be5868120222e9f2cc2cbbc950af80be4e23bc56b1c5989b5150f136c7a7a2c3e94a991f23e65677ccc3d5f22b50777a9c8395e5553d31d0f4dc5d029d))))
(br 150
(br 84
(k 7 12 0x24d8f3109b30c93b08c72ac55ccc91a0e67a5677b0e02101a29cc49ae449aac24e02c7a09133bd2b22695cce2275025701a28af26eb7410f380a0b4f1ef174f88f1ef1722c4fcf62bc8f17d0f838490bf331eac74b9f5561df013d45149248c1d868118641c9f99f01a290519f012d84fcdd1b24647d111be564edde8f4883bcf644596910cf80a6d8e1cc9b24688acc8fa2683b3e1e99)
(br 72
(k 6 10 0x26463a2e9b12b101a7bbd3ebb20e07b45b0c971864c902bb7788b25c4ba648b932cf63ab48b98e30dde45d3eaf15d679112268792b5751e40495a26f74f9de814ca2eb3)
(k 7 11 0x951115598e45d664aae431d723bd115590143c88a02c759a6445cc32e5ee2be0231dea186ef0ff17838f71eec71de8bc3d668115e5c88bc1ccf1168baccd2166f5082a033b2230f59ae5320be9f26c22e9b4b917839deab2ec8b9de45e0eaf1164c8f78bacd029d)))
(br 156
(br 72
(k 6 10 0x236a744c67a268389ba067ea909f234a52061e1d492b3deeb304db3dee33c40ace1e44e0ac7087a054e528b344e0a102b32942cd02b911359b1dee83c5c46e0e266ad9bc932060aef)
(k 7 11 0xab27c8dae8ab9a984710e2f922643d661eb1363861c1dde2bc559e6a77c87ba9c9f216971eeb33e5078ba044f8e22830f0f5898b344e0ac720ef915eef10f599f28390712e4fa1ecb52c5d029d04f9265588d9573361be44fc65c5cfa38a966215641ce2752968245d050a5858c38d96c7cd144dd134c62e779f3330f73d62682b1c44d4f56c8ba4c99a3eadaacbe598f94fd1752c3d02a9))
(br 162
(k 7 11 0x1ee83cacef3e4295ee839f281292639de4cc8b29c8ca65f3111024c8b3132f97bc0433ca585a0e20e77d061e27c46d137ca6441e7e77d047789bbe636c326e7ccce222047533c9925677b0e02a90958cb46d3f0b1df0f7984ca5c77b3c4cace023bd0f8382954e9f19e56b1c33d1611e9f538405032b24a9189f43d03494cacdee91)
(k 6 10 0xa09225058f051374091f4dd230b0b3409327cc0447867a2c8f9b9721f27723d5620444d36f963bdc29ccb859134ad41829f31b0a5488a5a087ca4c56cf742c63956f52f9668119e5ca96630f))))))))
(br 126
(br 82
(br 124
(k 7 12 0x2a6a0cac53c6cab08fa79de242bb24690ce60e1c445d0247d3e56c3242928bb8ca2e45c7bcacad86f23e5677c3c2cccb3bcdebba988ba832b0f23896260c944d96627cbb658813054f19259030818aa068ba7c8ba072b10232d03609630f0e222d82908a7c0cef33aee7b3b20a55a062ad762668da1d0521eab2588cd14ab9e88d9df2b23281a0c32e328daeea731121329254c60ab9)
(br 130
(k 6 10 0x45d033920677b0c53e0614e92acccb1024fc7e2e47d257793911fa4bc48bd8485d06573b2168788f1bc43e829f2168aa565608b95c544ace31f1730f778b33bca730c8aa174f4960731)
(k 7 11 0x4951927214f038ccec4fd2585a4629e83c552504d94f4f9dc660646d250bb46e62608cf78a4715778ad3c525277191024dd1f205e3398bd64918c13c487a3685a7c5591e1453e939589ba464de0ef52168dcee4213b5da571b08dcf4e6237315dc3dde205073bd2b2722ccef78cee2f41)))
(br 124
(k 7 10 0x14e812ac55a2453953185769921e8d8a28ca0ab1083d04e25050246c3ecad622428912b379c426e2e53a047793653ac676af09941c4ca631b45e56265070ef4cc6d7653c2154e1028518533318792929f2521f3182ae48d891aee9e778b14e48da46bb83877aac494953b936418ab77ac48da2e82ae656c3)
(br 130
(k 7 11 0x21ec723e126c787cac24ca7a7c0c959de8a966af1175988f89cc2e2e910955890b4090b599832b1830fa7899c7c3be6620693a7c3c6394f81c9662b929e5662e1729b4ae062e458cc452e2e8fd65dec3)
(br 88
(k 7 10 0x10706d186832b23694c0c29e0641c7d14e5646dde45c4a9232b2569b29c44bbe76af11b77923819254e52d8ba5246ca7c1ecab920e41d23948a0a0422e0e20c9cc04bb598b848cef2b101ac86f2be53078191f14bacc5c4390745c8ddec3)
(k 7 11 0x30a7cc721eb32169081cd030f48d2159bd48b9dec318e59877254ab246ad6188b29c2428bb3d4eaf0ad4594ef510f29f0145d4eb91077797d95873558bb11b3b99e915390345c1e6025f1de81a2f7d5c92340cf556b0d0240c56b1cb310b48d66f515a3a916778ab2b4ee1de91404ab2b59ec3083c0c90922ef1215d9222461eb3329472ed0f29f0196ae53329)))))
(br 150
(br 130
(br 97
(k 6 8 0x22c55a54569626d15a818ab2b5def1036c4e062c4b94a823d16ad77a448fa0e4ae261d57224437a249320e95a26b11078da2675788754cc2d9f556a9)
(br 122
(k 6 8 0x4ad0f46d13113a790f22cab99932a90de0c1a99be1eb319633e2620489bc457a442ff1f78a62a93e860c4d16c7)
(br 137
(br 86
(k 6 7 0x1e3411e34f1e31706f40867a74d2af14131d5216de215667a053a7d0c799867b1e2e4a458902f11023786f67b1e9e91)
(k 7 12 0x2a4b331c8ba9e9f2ae638b1489ac2466a245de1f459962559ac9b63d6c4d5560a683cd56222d17409fc0fac7a7b3c4893a5c98e2b74953d030f07d244b99a84088b19e7d9ad3d8f010f1454fe18ea912eb12bca7aae6613ef131c4fa3663aa4b31361ac634b966b91111de813faaeb61565999c8f2bf4920260d3d9f2b))
(k 7 12 0x2acf12a507152264a95052563c7c5484caa58f0f29f030a9559577892b47ccb63c5c92a0223eb60a93da574f4963e494a7aa4ad77895a9e9945c95c95672722e45dde2cd1595833e4b2b938b35642053a2c552789f48ba469eaf152929338f854cce1e32e2e18f1f1de8bb2c56cde408c14991f24ce6305972b9388bcc4c122eb39d854898b2c9963c7d1720e51d6624cab60c3e9eb9))))
(br 136
(br 97
(k 6 9 0x1e619eab19e8b83c5c48457a445d9366d83857bccab9592b40436ab6270308948848cd442922815692117656a0556ef03993e0e41e5e44d075784ce6b07203131363bcad9e26e55a65dea9)
(k 7 10 0x779f4639079092581a6441c92bbcfaaf08ba6d0a45d2211b31cb98ba6cda41d0f12b4dd053312b41ccb4dc5d533113f4966e4d5176590140c678cf23d5ef3958a5c5ddf2713213717839332a2546ab175682bc7f8b9321167f4cd564cd9f07958a94cd0328267cae0313))
(br 154
(br 88
(k 7 10 0x30c8b32e6e558429527d2458f1305cace6e15e5cd3cc39594f186a7c5627030c38f8b92822acc7a7dfc31cab608c367dac4f93659b2e270107d53d721b5331164da444895b5926e43880aa59f456184b97c6f13635abc7f15259b3e2707)
(br 70
(k 6 9 0x4560283abc40d2207d55c1d821f49180c4c40a0233d223bc89c044850248c1d5e2b26120e77bc556c320e1827d30e02b924215ec727cb348a0ef5)
(k 7 11 0x2ac789225cb0c8090141d5e17707090d3e0e2ae3f015c8998fe67c1cf72761073eaa45c985560a6a967c06262accf0cf45c1dea40c3692a27f030d70748abc7890aab20647e0219f01898771765f0ea33922cf83aa48387999ea90ef67a46027aab58681)))
(br 148
(k 6 11 0x83ac444d8e2e5df3321e0ad2cd228d89846c4dea8b18e77a0680840d0743e4280ae53a12744e02c720eef40ca7a46b348a644e50789c5c1e2814846d136918b88d2b489aac91c05de28b0744e06c3)
(k 7 12 0x4ed8e9588d8bc4c95848d3978a362f0724a619564ca463046d2ce764dd4f41de61fc57b1c911361bcaf4889b44d3e2bc9b799b48a2472b2268ba0c89a0e9146c0c3ce1e4ae0e25689cec31e9e61c8e0224a89cbc609673b1872381d944adea17289acc59bd61e28a8993a5cc860e2746118689aa6021e32b43c44e568bc1c2e5666389748d0731cb378861c7c63c4d0754c056341)))))
(br 158
(br 122
(br 124
(k 7 11 0x4444cca79c85595257cdc49952b9958b927577070cb29d3e4ac55b2ca286d1fef653e4699a9de71515e4d9662668a4ac8aaccc12a51e132b3177074e838cad562426f265721164dcbd212764da621e69b40c8d4e2a4908fa992ac90ae5970f)
(k 7 12 0x156294995d8bb53c1c88c3c8293243e8211b82a228911b82b066a13246d4f1190a7c3c413e81235e26d85891a56f1889118a9079094187acc4ce2a0bb90c1e6a484c34cc3aa6661bc62247c8fc9c14f3f2da6613f4fa9cc336c6c47d1b9f95d95c3e0aa9))
(br 97
(br 84
(k 7 10 0x14e77c0c9b94ea283c4db358a93590c1c99a421765f2bc4ad56ef81933485ee41c5f2572f2bcef33de31117253a6e2bccf9592144433c55de1b42e656515772183be4999275c85f545278d9270db2b07595c6de305)
(k 7 12 0x22ef90f326707409112c49b9372f94e812224dc5f29d0229d626d81841e6a814143688b30c444087f55ac5de44488a04338ab79ac5f3150a7a6ca714aef8185594a791726d7c89ca562e47d5d9e44ad4a5c8b95d9b60f2105595a8f1234869e9b246a70af908ad0eaa72c4db07818252ad368ab90c1c5596256c15def1))
(br 92
(k 7 11 0x7ca66229d0872ac93879458894146d0f10f98ce60aa9053a96062a499a5c43d4e931668d1de59887a95529d8291743df2c11623bcb303ac6eae0eb2b99aa60a29c779f622f121611b290995dd060e29453a345392341d332981a221267d12e43917498973eaa45484dc5c87a2e8399687529b4958f683a748b9034e90f1971760a35f321)
(br 87
(k 7 10 0x105058c3d1b82aa4829f24d4f34093726ca758c540fa8d296061564f9f481a2ea57cc8481a0af1092c15e22a4f9478f9243039b87ca0b590dea55988aa2f5910f8aa42a51f2829f5df27053aa4464f153a06224552514f1152883aa43e90f3cd4f0314e444faef588b11bc4ee1e1e4851029d79a9c46642889f5f345)
(br 82
(br 147
(k 7 9 0x2049ba36b11f27926f211ee81887a3c87a2eef4ddf232e0aa923e27e6e1f282a7dde43d05658ef40d053e51ec11194090b40d82a08f34dc8f1328bacc79a1e8bbbdf232cb3106599de3bd1765a0437b060a9d)
(br 157
(k 7 10 0x81d4445d0f7c88f962a8c3d1b82aa4829ee3bcf908f82aa61e13e8324a8f0ad47a1e4dd06a781b0443cbb2a5ee4dcef8184f94f031de65c3df32111719653cd5ee26e8329e9b145acaccbfa9eaca9e0626687d4cab1971b8284e94e8bd444d94e6590f54ac4bf94e65c844789f6587d1749f0a68153b05f315)
(k 7 10 0x205350f345e366d0f254c9945cab7cc8425d9625d4e4851621e8bc153e20c90a9ea781905485dec10de2acf24cab62248f659334848dc3dde27ce209b8dc5cda23c8397c22ef9416568322e7ca0acb23690bbc7ca3632cef55c3cfaa9)))
(k 6 9 0x59c552110340a0af128a9091b87aa4829f23e61f5b16240d5278a0c829f24c8f910a9f559623dc87be50554b2c45d038a9e21f281d151b3c5523e642a7))))))
(br 86
(br 122
(k 7 11 0x20a88a751511e82b04a0a2282bc42271b60cd48c89f9d453ccca2a6424c8b17caf40b0e2223c9d14e61c6c98bc60aa90a5415e22948187878a9487aad161234521f154cacc4d44699f29898a90cf89ce495a3e89b043e860ce54189bc60a33c99a2e22c7)
(br 130
(br 138
(k 7 9 0x9d46cf129ec71172d966103172658e1e34f89a6c4f8f25647d548c73bc9dc5ca709d63ada7d40abc263174088b15345a058245c1fd023cd25e222ca7a3d1b1498bbc4daa511e1e4a4bc46d778ab1def123d1611649bc552c3)
(br 120
(k 7 10 0x8fa94959de16677ce52256d1f3bd4b270a51b656839dec3256998c3948b32bcc313eb69f427c6d85966a5a0857a04be9f4588b340a4440d174089f8589159a967313045cb659a948b91759a448f91f8b9669b4089330d5227cc321659a94db31)
(k 7 13 0x49c1ed224db1d1b09193869246269d2360facf638c310f45c67917598b377c9ea68118652a3d1b16253d1767966c748840656778599decf48c9c4093e2448167c4d3b3919e469034088b12717938a71de81a3c77916ab46d4ac1)))
(br 138
(br 82
(k 6 9 0x83c5cef0458fe4940bc442d023cd172c5e26d2d245ccf5882354e3cd164ce2e813c89f22e3bd5679a2d83350f114e61a2e78a04db11)
(k 7 10 0x5590b4f8ab45845a169f5891b4dc7bb1d1b3512922f111e645dee81cd6c622e5f1328bc05661e281ca53589a6c33d4e45ca711380d9c81a033b9a853a049f888793c5110fe9998f3546abc77846c0e5240ca2bbc2eaa4479de8b8883f89226cb64dd1681116b10920feab125de45a366ac3))
(k 7 11 0x44d0702458f3951626f70c358861d15522bd1330cb10be5391ea54889da26a560c0c206c30af798f333d86a9a2c44205362055e19e40c83b0ccfa2a0418665a2ac42cd0394a35220eb4512212327ae91319e33d8727a2a055223448c4d8301))))
(br 78
(br 122
(br 124
(k 6 9 0x133112564fc4c227114c9073cc9ba729f53c6c0f68327e2614e4caee0f2114e099a3a0c3da7e261394dd3ea78d899d3d2b79c540ba46986a24658251622236a7266425b50508f89d76830f)
(k 7 9 0x25699c545998e177070fa87a0ea590d0453833d6681459214cca43e8a91574145887a66a921f214c93f2a52153c447886f22e720999fc6440ce5521164cc9c95c3d6630445ce444d39608ba236306273940d758f05))
(br 130
(br 137
(br 174
(k 6 12 0x12b404879474f8654ac9b809a42254f9c8a995a023c5014d89f4055f5920278939409f4788f980982b90f60f6cf378b3305029128213e9ca568b609034e51b4888911b9ca569f245e2a5)
(k 7 9 0x1512a32523641d2b78d04258de21cb92e8872e552154809a5f229c8325644a1c8d99e9b245023e51752ce43c69243d033c495c567627c388f6f910e21df25d1bc3ea2e43c9133d4e811e2204de3e448c5d4e42d2745a96737d))
(k 7 11 0x92bc424ca59cc3c2028d4d88d599de1673911759bc515958a71bc995c885ce460923191e32511595878d25418f88bbc64b5d52cec4ae8256ccb3bc43cf9378a545cae722cc37abc3bae43c656a5929172534f0de529e3251de32d25183019592b1670b32e9f39be92b3bc1747ca4e02126c760ae48f91965820ccb8c9b582a5045c8b9c86f23e4ac1959254e5de1ec9959a46bb27))
(br 138
(k 6 9 0x1362a50110280a6c539567d7cc4c789170f367a9d02888348fa790c240c649585d1c453a3cd28d7cabc23495a0719409454cd824ed2b45d337883da0444a9e22f51959c444cca3ce32c17ca22a5)
(k 7 9 0x2e481c4c33c80acd7233cb389a6433c4cacc4051759a364e242f740cf189c4444446c055e243411828d5c91926c5988d579572b236578fa9f89be43c62e45cf1222f34f8f1599de544c1446064444f9268bc848cb05f2a5))))
(br 70
(br 138
(br 174
(k 7 13 0x4c65735030aae57590ab9ac043c54e1850128f0f0791de63916c19aa0b2b559f481a42638f38789f24287ca49087987aac59a42f121e55b1e269b1024141e66b013cd5613653c0cef58b0c4069e27e264ad01ac88140463bc4d231c828817c89dcad019a9844d5de405f2793eabc4ad4f23678ac4da43c78bccf219677bcc479023bccb45cac3fa7d82a5)
(br 182
(k 7 12 0x1250f3172c440e1e90a9c87acc99a2e4490f4d8f343e0e26c609e34f9da949b8b326e9eaf1e2638af1f277a42ab3c4a62ac7d2943c9e2af44855a2d011570f838f113e809b494c3d21132c74dc4c47d4f20279c1e2e202791b606294b10f6af0f158a2cab77b0c5593e43d215998e102a71e5f2f5)
(k 7 11 0x1391eb374ec77a067cd3c24ab1262a74d8819deb16193b4dd5e4acf3529b445d039d95e3bd034d4a5a6ef98992b25703101a5ab2ef619ea7f04dcc6530f159a78fa184f12cd361849bc5c789f55e3e5eac7)))
(br 122
(k 5 7 0x1f28792225d4b36c8413f0b41e6a4a46391f46d3f3509f88c86daf1)
(br 130
(k 7 10 0x4dd3c52cacef23663c4cb31039285992552c9c495398bae42e64a9ca5227e3713aeb0420e80c5c45d339dc7e6a30e5247d1345e621134f90379a249da7e9b26b4f9284ae2e77b0c598b35791f1672552cec95a8e51e52216973044593ea5122b39cc4ebaf1)
(br 146
(k 7 11 0x2e60258cd4578b189be418e81d756248c639decf2ce52404528c759c0e6a9104da46062acb980a224042bd726d7cc8427c53d2b9a9353e4faab8992b21e1de064adf2ab5c90f27c42d0343d1e23d1b4f9572b52b044d8959362bcab0a6a710e90a6e9f358b84da5629c4853659bde9f354a606898b344e22f1)
(br 120
(k 7 9 0x9d95198c5c2532b81a0283b0c2461648c5797317244539726d80d3c80a2e45e760ef1b57301a78485de9bc0c19f4f8bc049b90190c1d876d0af8590b0ef5cc7c2acaf26e7633cc1a792b53c9b98c5e035d)
(k 7 11 0x10744c8995e5c88b9865794e29d1759ca45992341cb381ae5230120e4ce262cc55c4c59ae602c120e89953808b944d82404a788ba591b9cc1c83a263dd0ba7c0d2221680d2c94c0cda0faf942c13e919b91b1ec4d99e27030b32bc3e94f26e62ab3c9822529bacd222cc5999e791b4c15cc06bb21))))))
(br 62
(br 174
(br 130
(k 7 11 0x9733c67ac442d1f479014e541245724ecf96395b224cf162a51122e54b418784e626b110f8fa5627d2b1130f89d0636a922631ccb236559136399c4ee57495892b0a963cd6031523e928ada6622e2b2b6185ccfd1523e95a967614ea0c7dea09652cac80899a9657414944b89f52ce626f1)
(br 124
(k 6 11 0x4fcdd1b4642362c58e872accf9ca03130b9908a560c94909219c8a94861ef525e9da6e1e72f15380cdefa2bc80a42a923223665a7e6eb12e8cf2269f3cd019a81e71954ac4409572112779b054b15)
(br 154
(br 82
(k 6 9 0x5d973211e63dd033be4279089c65217b93144deaa923245c558cf2ad1f2b7b9137a890d3d2b46606c11e620c8f9589f1e620e56cf8594742e06f1)
(k 7 12 0x1033cd0129caf2426d057994cf809038ca4409f2accf89c65ee2ad13227197a8f330c8aaac49e3ecf24f4180aa4819eac11e65d9228185b4851747e025793722f0140d8633deaf1095c5427d0233c9f5589f63c4dee0da2269f30c54c1818534c448952cf0da54c54c122a42c9dc5d1f67bc602b1))
(k 6 9 0x609e21372b257031e301136bea324ade2f32270b8aac425703609e2232a91e287c85ea20679ac41066258aa44acb63fb0447e2e778833bc419decf95bc62aa5))))
(br 130
(k 6 9 0x31d2f4cc61863ac429ea963c06273511e4cca3c3d5626d8f3128220f419991b45c8bd3c45e9f0747e6a4fd3592899c7d1309b80c5e62f1)
(br 138
(k 6 10 0x18f693c44c53378a943c489986b10ab3c94f3bd0778a94961e683bc426d0778a0414c9b41de2b167cd4b4887aac89b3cf2f918620e77b0de311)
(k 7 11 0x9cc048983ce83474e63646c808ab33e731360be49985c94518236ae5770718254c4e822ac40d075da94f32110b2668f91f4cd77075288b95f4f22e8fa6c6195f0723e29ecf41e2eb18091f41e22f12721033ca945597280be6421de81a958244c81cd4a5445e325))))
(br 130
(k 7 10 0x204a52524ae362bd8eb124e7a90f47899c4ca0c9cf5638c314e61c4c29cc3a8bd636a90815991b13e53a462649d1b528b332cc702053f3553c6deac109b8f9174965615252cad8612b4393649522b108dd065692a7c9292595a962614ea0c7deaf1)
(br 82
(k 7 10 0x14ef1a7c2c45e9f033e4859137ba2e7991367c642e64222ef722ef923295c0d8253de32513b45e064652b7b88ca05e653ccf0f3a7a3245e56f77884ade68dac481226a78cf23e5623c9b4adeef1ac823d0287102f37cc5485a322045988395bc62a3c45c9e287c86822372108733de30b9a91b11f0f3cdf2f5)
(k 7 11 0x9f2269b30dee22e9f30c8ca9e062429f33c9d9e667c2dea4ec23d5223d5e23ccb1725353d3c579532b22e8fa2665a6e03350f5538408f590abd12136815c89babd1330c49bd48d90108f46d4e9f89cd552f91827889f24c94a6c3bcf3a7a563ce323e5863ccf94a5365d8a827e26f9065b1e5661936f718648983033c42891712254b0cca22ec378c066ab1))))))))))))
(br 86
(br 118
(br 96
(br 97
(k 6 8 0x67c2484a0b1b22646d4e13589a44fd47c0c40d1e20281a0a8f958910d6a32568da3e3ec72027e913828a7a46fd18e47c162a08b63a6f2729655c7c55c4e12ef)
(br 82
(k 6 9 0x13708b53a048988f9b88f26e89a9d03031099b9058991d3f4cf22641c16564aca71fb3746e2e9f02ac9f8fd153d157494de12ef)
(br 122
(k 6 9 0x4ad0512744d1b82887b3d059591b09cc16570f2fa7c9193589882c3e5603a97c7795c3d56b30418bf1f828a0c7d2b5261ec7)
(k 7 10 0x10345c63c7c8b88f8189a93b67a3d8f370ab46e8a276ab18f2746e6a23e99a4f494de2aef1370cf84c6c81aae6a19e55bbe8a33d03292a2bbe2b131fa40c41c5c9b9df39849314a45998f1d428ab212c712f84bbe8a49ca2c4c93a26590ef9391f45e624c54589a060a1670b404808cf9b91b77c2480a3e31e6e4145d9170177c9c5983fa0a8146d6267877c2459bdd0355c4e6a91))))
(br 99
(br 119
(k 6 9 0x5f4ec55c3c33cf645c9c4b99e8788125c8d89991985fa8aa6c416727ea2a45532af0a980a0a818cf2029499f237e903444b18ab0c9a91b4b9662cca9444b18a848cec48c6d9f09)
(br 89
(k 6 9 0x43c4bd0f0963db3e77091ee47a5e4261e1ee7ecc5094059e9b0914565619f2b87bd49da1e0de3da3606af)
(br 77
(k 6 8 0x19f1743d031fa1d612132fd42602202fd2030967c8c7b9fa3dc80bf6463d4ab4b89d0a940bd62a2730f3dc4e9eb1567cac4e42fbf5099884a93980bf44ac264626280bf509678465ea4ea062b1f)
(k 7 11 0x276489872340c3193e40d321d58613548c24c367c6c9da06831ee22c6b33e4e2acf743c87b3c1fc6b4699e2a454a0507157a881a252311f1533d872b20208d8a99f3b41855a033912780a0b4528b0948847cdc48a5412e569da0c33d2215646a450f9c91154854a362a5f7a9150f6a92444a922ab2462034b35a8c488d69587b8da3d871f))))
(br 97
(br 84
(k 6 8 0x4ad11425030ef0513fa0941456be4fe0b0d07ac54c613651c8c2d8a37ac54ea81099a6e97bbe124dd058d91b1264dd148da8e1acf)
(br 119
(k 6 9 0x10d415030cf80a0a81ce4588444f34581851ac4a186c543a956828ab15737529274bd330ab4096c45957378a840ccc9a89aa04b71367c244565620467a2b398f82da04cf4a646fd)
(k 7 10 0xf529e4a646fd0818d84e5457aa0428dea4a891a5ef5459862a47cada6f1b1159a88b97c4c5291323102cf84889116a548d230d0a723e2a24491bf5159582be8a9111b47c24109309fd1f159b882a949788998c24116671f4fe25e8b2dc562703)))
(br 93
(br 119
(k 6 9 0xa54a4274f73322a94c0c529156bcac33e128a833e0291a2867a465233ca50f652a461a454cf1ae489ed3b2719e8a848a94204a124612cf2289c8afa2c353b1b)
(k 7 11 0x10d24703048aac4088b48a961a1332381a9c4b82da17312f99e4347712acf12a5497dea14548c354a1fb3148c5492b151024aa944a952cf4dcac8a9fa5484e5231b247094542a682409394a52258c3e1ad70914c883404b124695b3d3a2841ec8348a94849aeb186897a1e529bc244fd5292384b3c1be1ed72061013dca52f87abd02b3))
(br 91
(k 7 11 0x35c0d74e953498793113a549231d85894c3e26b31662cd3a2cc24566a51662628e9852ad77e8899ae9d1164eacc3c8c258a562a25cb308f6bc55532b085c9c22c795295f159b855a96564c4b32a455c241fe6f1527627031153c82cd42f52bcd74e875415153d489abcd754893ce497047c9d16a525642ca2c7d3741903539af3f28a848478be9d15cf63bacd230d)
(k 7 13 0x8129491a26f513b1314d5029b30c242764c646814dbf44090d4de127eabc45d1398a228087a95f0d11386c2542111a28fd98a72a522af522e91837d162709226af40a147b9fa8e90f25f135784094313142f725e91a570f7aa7425e91a0612212818784361e7b57aa410a54c4e8a4ae1e1199dc5c8ec8dfa4dcef15648cb3c4d3b40cd61291))))))
(br 130
(br 97
(br 122
(k 5 7 0x8db04969e30d236222b93c66646cb98faa447e1244d82c7)
(br 45
(k 7 10 0x40c13f54c363681a9c53c5d94f3f81b5c8aa4e456062e4f199bbc434ab456b656c2dca7adaa4ab9981d54ea9136c78dc7c1fe1a778ab31e6252903266ef26631e9f3560878956ef13597a9ec78a88da1a4daa455bbc26b5b1574f4694f4db1d9f13)
(br 177
(k 7 11 0x33c1367f2ee06d71768ba1b0720633e2e4542f8fecf0febb978bb938f12ee66ef14b86936435760ee3fbbc7e92295558ab26d8f1f0c74189b8f85ba0c77a2c99a3e41dde775d83692a63a0c5498e8aa6d9e0ce2a4beb908a99dde57bc52612ab943477aac67982c73f8b11629f9b4589392a458bc526116f15dc1c244ab23e5a2bc8f78a2447d1e2acfe2e48f49b042acc796b3c8b2b)
(br 34
(br 188
(k 6 10 0xef4e4a9424f10b1968b17e8a2c34ef788f154c1c1de63ac5fa18e1deab31e6ab14450a40552cf095d2e5a4267223eef11e49cae8a4648dc1c24c8fa2cac2a4c7a7c7e6ac1)
(k 7 11 0x21aa7ac4a70d756e3647891558ef14f3f78a2488939588ab2eca8c6d22548bb29eb17e91b17680cac1164997d5277ccde3072122248bd45228092b122429568684d922778d8a363cd562245092a622cf24e8da56256bb1763faa244c7d01ac8789395c91f2b4991b236226c758ccd1f23f5108f93c066ac1))
(k 6 10 0x1fa254c78a9847798e2c52a49c8399f2d514c786a1481a1a639b47791f63b04938c15c8cf639070ee63c7e36a9)))))
(br 132
(br 119
(k 6 10 0x23eb1294c723e23ef14496352aec35ca59e9334f562465761ecbb2ae3ec1156788d76089b2c58f151362ae2e52c9b8f87b172bb9384d94f51d565b89b3c588f15d848c4d9eb3)
(br 89
(k 6 10 0x93a5e8ba1e18f2f25e5b5494d4cf4789ac460889a3cf14489f43d630b21e78aec45d27859354bc2a491a4a3c48aac489394db1e26cf)
(k 7 13 0x19e5791e55c66168da9c8db5c1f6365588a99e85a7d825cc4c8d9135589da0c2ae9ea7157131e28db5d8242d1f11385a3ea507f858ab8fb044da1626d52cf5cc5c0b685b054e46c23cb985cc429e7a23e16c1455ae3051589c0c8984f9824bc7d62055a348f29e186b69b2d83aaa3357ac4d9ec7)))
(br 139
(br 92
(k 7 10 0x131304fd2727eac483a263c4839df3958ccca5a7e20e60a4e5a53dfb1f107306721264578c0455891136a90d655936859c94b58e5a7eb3c2641acde49ac52e608832369326d9e9d09112651a150233c935484b95e4c4fe95126a97893d27a9ad3c4ad0740ce5fb0b)
(k 7 12 0x2ad2713b1322a7ea1e204ab454fd52889a055e274ab48acc2c4934ea36404678ff135589309f8599e47de28309f8595713156ef05f2626d16de222d56a7528294fea32368fa169f24c4e9e28da9daec119e1fc3fc053309cc055e4db3e5607f78c0499b3e26156912620eaa93f59e8aa6e3ec7))
(br 153
(br 119
(k 6 8 0xc7182678bb33e3a162c133e2691126455074098eaf294258b626449eb69312260b3c4c9269d3d87b0de498f70f19e52c7576b9)
(k 7 12 0xf111b49b045596e9122a7e88f608b124c8faede2a5048d156eaf12210f46cc2936091d788cf2ecb1214f106f49b0433d265b85d37a765a53dfab9083932bb7a8a73c429e3678aed221770744c5bcad5e20e930a73ab3c6796e0f6b7838b753cfc11ec112e2be0e609bd260ee9323d9f2b5caa4229272bcb94e8cf7a8b133c9d16e1ee7e9898267ae467bd63e3d45882fac4af8a9824ac17cfaab67a7626c7))
(br 83
(k 7 11 0x23e898d78db048590f4e97223b0b788b98d81d5731b9aaa42528fcfca59d8cf8989ece449aa45c9ae4894abb226cf8d86ba271b1454fd731f14b5163f2f78c3435e5e1af4b8f92987860c3e7629494b04f145626ef276a78c12771b1832914f43e17316b9294562703)
(br 160
(br 96
(k 6 9 0x31c27e3e54c49c9c51656f18597c859620fd43d2b2b40d26d7152b910b46c23e172b4fa067782ac8f95c2d16a5)
(br 93
(k 7 11 0x17c4bae4af1629892e9b1fa78a944b45c9ea52bc61a2629b54c7c26caf309722e5520775cd150f10f7aa2e1b070897e85cce44e89d5ccb48fbc61a3c44c4a578d24952e606d71ae3f4f1528af1ae57a7457bc532b30ab2a67215e812e4ab968d74746baadfa4ad1d47de2ef)
(k 7 12 0x1273c42570b7e87f788b33d444d16414eb5c35e7e4347e9532b83abc42d1f78a94a29454e945548d744e062a4589532d869f4409324fe3e15278c7d0f24e95abc59c4e0258b1c0ef37a4cb109741d63394281860e5b8a29bc9758c35030b12652ec74e84b90b83c344ae024ae16162498fe51c363e953bc58b1de22743a92b87a4d52b9)))
(br 167
(br 69
(k 6 8 0x18f1524e89ac431e27010d760a4c87878922b39f848ce4fd14a585af159589124ef18692724447a944a93e47b5d830b)
(k 7 12 0x9b09d89a7c2c68a2c53a2029d5489d216912c45492f0186adc12e7793a7212e67a0e77969e242e061564b927011564bb3dde33d52b91138a86b49d1f22b131151ed3b0f809135892747c404b19689b2762b2b2722762a4065b1367b1c4561614a488d685ace7e203272032d3f44055e52c565640c7e9e2ef5c915095c5627012c44dc7d8e99))
(k 6 10 0x1e28a90f2bc7f5d8930debb54cac23d4a578775c89527a98ae5ae89c0c4886f1e240abd76b304fd771d789278abbc0ef3fabc9b8a81fde21fe2b2b49e02c7))))))))
(br 122
(br 99
(k 7 10 0x1110de45ca447487d0444983133ea1244d09445871f08199840c4d862843fa2c4ad573308d40b0e3a26f0922c1fe568fb0e231512b868b3306262dcab1563aa2d3323e99a26c38e933226c3948c34cd1388bdc30e1a0c196a062649c30893dc503138491322a25a8ac4d02c39491522b1304b2ae27331155091360b0e3a1ecc326689c2622cf)
(br 134
(k 7 13 0x44d03350814e82853b1d504fa3c5112a485a2a454fa3dd1552a0494a451645541848f11e229516455393c53a81222a92529153adc53849d0453c44ea50478a2445a8453a454abb1e2506124a478c4478a344991aa91fa7b911213418f99e94a054eb912d42488aa42866afd8f82ae6b137ba2a2844e66a814459e1032d14224689a8c469fd0315049cac6794f2340bf652c3)
(br 89
(k 7 11 0x1132ec5288ebf4ea94c2c296165d8813a848ade521ef0f55a2c8989d8a90f45430bf4f185885d3ca4c4dee28288a7457bc57608143cf2204db152741e662fd1fa96a459e990f72ec23e5ecf888ab15648d2744c6140b3e6b09)
(br 84
(k 7 10 0xbb23e2654f0b0a7409e3150c3305025c9e275053add023c5329d22a61a365c8999d58230c8d2647578cac5c829c7720d331f5b8419235386d7ba65860f15da642657733093226668ab0e57110a75c8a70be17d26c11e6c3408c130c4f91f3dd86810bb6190953ae4eb35)
(k 7 9 0x1295d90767a4c3059e0814eade826f078a9576295828b0612edfa4c62a0fe57aede2991139685c87560a46bb7e830903298ab0c0c31540885d05114e83c63b0b03fa961741084b3d4a55846d4f131161fcfd53c2c899af0940cd5829f)))))
(br 142
(br 119
(br 93
(k 7 11 0x43d669933c7e8754f612a511f7e878a94cf8489980ccc6789713255b3e5a7884cdae2a172a57e8c3454fd83cac19f0114b0fa282ba4480a0e812ac99837c069e9d9692f4ce1226cab4a44da762af30fa1a59e559321330712288b3c9ea948a15e9329c37a653b1b)
(br 103
(k 6 8 0x11b23618676fd277091156189ba7b1b84c444b515918a913261cb4514c761c565645d090953086942952b99dc048a8ab26cb384899c2455c5586a1)
(k 7 11 0x2135b4a4234ab429392a4f13a8f152a9c3c5329d14e2553241d26214f12569755c045589b4c84d9d44dc5495aae0222a994eb1c3f4f120eab538a91fa78c8e0211683cdd11081a28969d58e4ad561024c9fc3fa2c548f2469d66f011564592344cb64ae6ef128a49a862ac3)))
(br 99
(br 128
(k 7 11 0x48c91d3c23de61868b91cdc618f630d56212619329b918559ac5186b47b0c7ea5a4b4fd2293a9ba5c7c2ad8233e8a1534907567cd65a2cc991d5e21d409d2fd3cfaab33c4dd02c319e998ac4c8a8cf16c9b10a1f62aab1454ba2ab7348fd15679cfd232cc2566291966f11e65598715408b333c67a5450c5532454c133c47ae42a65a2466125dfa2662a78a6c8a88f6091567b0ceb2b)
(k 7 13 0x78c7d134dc11795c551f7ea744d47584861c465610930e3ec17eb3c05f9da6e9e0d6424993d956910b635ae4a5956c309d3d86152e628a89991a6e3e27715212912e441b0e6e102612e478c342cd1a678b34cc565648c4cacc09aa15873946932cf16630d822159f2910a26d5230d82789d428d9e60a741335d09655d3cfa53d3761c5626f7))
(br 89
(k 7 11 0x6bbf445dfa4ae0e8a8559ae8b2651785a7423d2257c042656e4d8212813aa2c9952bdc8692b7890141c1be5235d3b4915e3f50137cad32bb1fa3f48995e48c06ba20e7ea029b24448a962e2844694a9115686c0612cf)
(br 134
(k 7 11 0xf740480b3c5394187848a9cc32830f838cf245ee22ccf30c29c8b4b99ef780d142eccf30e3630c48a5ccf0bb539868b94248a95ef39107409075da3e13750a95ee4dd9e1359db3c9ba3e67c8e030916e618c31e635cc33aadcda12a8d2ecb74b8a72ec29cea4889fa9daeb730e4626e85a2c12abb29e8a14f2da6f457b8b9172a7859d54af1)
(br 139
(br 96
(k 7 11 0x549019a83c53ed78a8d7126b94aa3427cde25c9f29cb92ae6a236c3152b9256a5a16d7499d452cea3f50735e5247d3d1fb29538ab2568996dee27c3a92a22d0aa78584fb5d3a05f4990b4f90b22d4ed78aa042ae3e7b8272a740c2c84a73379e8a314f1b26e53bc453aae2aa5)
(k 7 10 0x80cc446d4e3f603071320ff1b2ae6a4a51b3c52635c3fcdd031520284a528d956cf11f849fa0d73fa6e818a8f726e40c55e2a51e242cda4b99e4f51f2127ec2ccf0cf849fb019a878cc47e91a9723e80a17071facf4a842c24fd3c54ab9))
(br 149
(k 7 11 0x7eadc6085db04f15c9012448a8d77e9856f3317610b78a95828b0af8a8bb7e857aede29903acb5764de2a246bb455fa11ec120e91bf4558af16e7f9bc5602c319e33cc145457bc6162bd1f33d1b13761c560e3048d0ea514752fadc47ceac31869933e0207599ae49b7baa451515809ee40445933157e88b0fd85b5d829f)
(k 7 11 0x23e1724dc7e1e8abcc8f94f0b085a9de229c9b5c9159bbdc246f15389b28ab98f8af0beb79bc04116f35b8a2a36bb4c987070ee458c611b83ae4ea1aec1798d714eb9469012367ba02751075d94e41d013abcd8626c8f24c04961c1e36213015ca34183078d883a4c80a6d727567867a3c33d1e8da9c7e8fd85b5d3f35)))))))
(br 126
(br 82
(br 154
(k 7 11 0x11b77aec8b1025091f46d828492b48d1f16250c351b619d44f91b538a75c91f2e50d46d773b095b0cef8a85f29c953be363be3eab20e77884a049f2cc4dbbe463bc9f8f8b127c4de12ef8db3c216764890d4dc86a6f3b589073bd371154f9de1569b9e54f3b14e46d3ed76092b52c3faad1b6188129f5108546ac57317)
(k 7 12 0x4f48690d33e47452720ce818c86f86cec97a16918cf42c78a328d858c242ec918ca9e3f3b036ac59f238689910d5da36cf1098fa333b11567c8dde2771911f4353758ce429d0a4ecb930d6260cf44348db0d6246cab609e3158bd641570330c8bb067a10d619d44ad1b0db0d9ecec61a7b1758886c8d1b2463bd568d89dcad2386cf576435231064793243d572b45e1741))
(br 154
(br 88
(k 7 10 0x33c46dde24655acc8dbbd9e29d071564ee36ef3e90d48c3bd9f1b4dc2446a0677a6642c10a8d53c369e19f0d48e1226c26e462ac9b67cec858d61b5374f8bae48f8a78d90d31c20d4345424ea29f0723f639494b46d090ee2f9025c98f4f8b8ef47c778bf07558b952cab46c5d8bb4d8958dc34c70518fe9b91bbd9ec3)
(br 70
(k 7 12 0xcf2cc20248c5d9eaf23e27e2a2cc9f8588927e2ed71234895e204f76389bc5d1b35d830922e14f48aa3074c4c149835d3d0918242d2f17808639df0913626e9e26e771767840a030d20e91c0c4ee02ef53ae43de62404a71d5179192909b91a36a7091a56ef22e7281c060e2050d0c7509034f565318a823e03233dd822ad4b46c125030d23ec72962029b91bbd9ec3)
(k 7 12 0x29e1dec1a2b0c5990126e7798e5d9f44059e9b848bb2368ba12cf57885a3e8aa7c94956bb6b92929e60c5c8f87f17cc18ba1aab11e4d88fa174f217172f91b42d179db3d7218317212609d498a0e60aac8b898a6cbb91a36cf11b6b91719f237784dc8d1b8f96d8681)))
(br 148
(k 7 10 0xc72cc468cf455322668aaf2025893321a85a0f4f408a72668a26445cf245d828d4aae46096e0ea3051a8922f0d4a9651265b9d44a88b5ba362ad70255df23436b231d0d22e950d315a7877a0e608f12c646450ef8398231cef2564675a283fc8c4063ec70f7257234aa2b17247031154990733d154090723ca791c36c6c3)
(k 7 11 0x1debb6b98675176236bb6b95e61a5481966083d05df4513b2561a515de9111b77a1a9b84891bbc4ed4f0d12b171de8d93b8689cbbcc72050d91d957223667c3477886a359f2312a24640c551b170a29e3157798e8689e8efa29d42161acf91d948d8850ea9591891d3c1d646ef2dd0586b1))))
(br 138
(br 136
(br 97
(k 7 10 0x35cef25e52e3ec71074ae060adcce0e95bc55212b3faac264daf12474577d8c40dae8f93f4bc3fab68b7796c4587f0fe8b0be32899479b606033a054636a84424fe8b778832126786d80a3c779ee8b638a714e499171714e9933d5337)
(k 6 9 0x1766d1e48bacc599df2713e5d98e45d669b099cdd3253899a1e2658f2b132ef93abc4fa2e4de0649c9b2bd6646c3f8b6bb779371de9b63c243bde2558b308b79cac949099bc0d6ed7))
(br 148
(k 7 11 0x2ecc710341cf74ca2eb3067a656713077984f16391729d02284813c532af0b30518ff3546a2c4cd1a1fca758a54538a745e621271729cd28160823606a70c3335bb5c468ea4094f2dca118e40b04d241e8a1e70d40c86a0695c1ec618ef7040a628d3f87f2628f63c0c779164d4da51c1e6ec3)
(br 154
(br 99
(k 7 10 0x2768f0758d91646d56ef14f28c8b46956156f713e679574f08f9d99e55c266f131010ea3f99f09212b340a6c4259e40c30c251aaf1de157133bc9b2c429ef7898b1305de8d2d8611ee84a847bb041fc8f8192d2860233dee8111641ac66ec3)
(br 97
(br 155
(k 7 9 0x15e479dea30c14a9167f0679b5420fe9522d82a50da5191b15c652acfe45ac44795e539013f8369468f2068085b22e127f3a85f2bca59fe2e23c479167f5588f1fc8097c479463f9d42bc8f3688f51a859e81)
(k 6 9 0x3052a46d528d103479031165192b3fbbd56214a923e77a8c23d426d08d589fe1b630a9808bb1fca322d6226d038d88b3bd561bc7b87f80c7c6795713206d70f34d9564588cd15093abbd025b))
(k 7 10 0xaf294578ef44d012bd0248d3b4c4a152c24156ef51841c253e1f44b93b51c5ca714e7793e59c254a1de1bd66a32127f4dac445855a2d4226c86956d716646ddf09588549f43bd4a6ba2c579aea716619eb335cef2dc2502bb07f9b8810feab778a922cb107f77aac33cef51a062645c8b94e9520e81a2c44e1253a7c9bbbd4a1de4253e9990751c6daec1)))
(br 88
(br 178
(k 6 8 0xb71469bb1c638ef67a744ea629b0cf8990d40cb39da948193e7794e99b5c638ef0ca40c0c2b2f13fc3444cef45b1e5e26477b3e46c3)
(k 7 11 0x18e77a1b1313e5987f40a6c4f9175987f77b5c8698e16dde8990913a45cef3fb3d362128b94e811f477a2e7f6b86d22c869fc3f9168698e22dde5b619745191622d1377913639362ccef6b840c5c559e2ef0ff0d31d868d1667784f96677b3c41e1717a990b8d8ef2cc28e93177888b28c7f13e458679bd668508b29d091169eb0de68b845d072b55441a8519679b61aa5))
(k 7 11 0x45cb308344dee2ee161b566810c31170b868679766d7785d883679b566a116629c619fc22c7f9da5677966bb409173bc5dacd32f10cf0fef34a83ea4c3c5ae7f20c3fa541fde2a78b8cf2ecb19fddec1)))))
(br 82
(k 7 10 0x42d17186a11ee45cc350cd54111659a0630e0eb11ee35d275d9032ed4e28af761a2e91036bde6a1b4bb47e821debb06d9b9661b66acf5088ca6a89489170b610649378d229c89a2cb335a143a9e68b88525d9e6d58c2422c7f29e6d91853d14539b48487f16cab53adc29d2a4ecdabb8f858ce4978c388d15ee29e8b226a71564ae774145e16f1)
(br 88
(br 132
(k 7 9 0xcf91d1448d076188d26ea2b0d9e8512e59a0e23f4591a5423e6da29010db1f4a8255ae61c1c5d987232cd0b4124e89a3646d2e14e3f93f01919662373d8388d2e43bcfe9b0fe519f49392e6d0a728d8629ca31569f3ea159f35)
(br 120
(k 6 9 0x488fb13176d70b726ca725e7e53c47d4f45838254df4110aa2a9d1791ae45167e257458394545e46c3)
(k 7 11 0xcf4e48b99e83851c8c8ba5ccf29f0796ae483845e0eb996b5c28e7e9199e28e0e31ccf41e7226a96c1c9aa5acfa2b0c6793645c4b94591a0f415c9072ca7d45dae9d06392e598c383a1459a0e45cc33286b8c377cfd072cd0b359c8b2a6a17d164052937d3c2560e7bc5c4a8f39fa461be0ec39693524e8b29c47e0e91b0e8a91)))
(br 136
(k 6 9 0x45c2ee5a2ede2d709f2ad8e5056e4b59f1313f41e6a3dc40b3d0a102cf549e2c321647d764b60244d160758d92378ae54e1de83aed1f11f79bdd0109354b3d8745)
(k 7 10 0x405223dccf19f014285c8a9619d467c068a3dccf0cf61c065a187072ecf70853ab3c9192344d9e33d67018489119e19ec37b867b0e03390c32e59e80cb47b8216a2a167861c8c91b3cb380c251b350938186795e19e815c85128467a0e8161a142ce6a30c972cd0746a467211740abcd706940b0c3aa2e20586b922e41c91a0e8d61a465b29))))))))))
(br 96
(br 118
(br 122
(br 89
(k 6 10 0x23c87b1c4ed2b8789143e269d2264390f8292b0cb8993585a568f10585a04ea48c95c3d0b25b13257054ea7c8592d4ad21246261ec898a9959d495a161eab)
(br 101
(k 6 9 0x2442791ea589be446d56c70758489ac240be859a86d95c163646c3ac9c93cae162448514ea52429d09142aae269f)
(br 83
(k 6 8 0x26e84c2c3dd0b13226adc6c8da1e28e2a46e0a4245d93e425133ac6e6aa912346e12204ab46e1e13ea989c84479464de360c64593f151354fc6e2653d2310b1346e1ef9)
(k 7 12 0x42c8591b87cac43d562ad3f1f11d548ab27e6a0ea156752faa49f9091b274a793eab7cc4c46c3ac2c2ad0b134f8559ee67c4d0b145938938dc148d95614b414e60b0f0ab858b727cab89a1e13f1b28b0f4e60aa9958519533b13e9bc6c8290f2730554cad8e4ac525570f09f43e3a49e6a33ca328e9f8ac4df28f))))
(br 82
(br 101
(k 7 11 0x13a23e414fd2fa5c27b09329bc8ea724767aa740c5c4adfa8488324e8f2b249c6e0a49c32cdc5fe7a9bc6c958ca9d8ba7c8a85f1bc2f8de4fc762e4ac4f23c8aa7e26f904ae37317e91745425683a291f278292746ca292fa49949393e5dcf612ef)
(br 83
(k 6 9 0xef1f246dde4c51d4e62f6913b779053f62ecf15626303478f910255c5c55bbca74f11b4f88da7c7eaae8da062e45df243d212ac4193f378188bbf50940c47c3c87c6ddf3d)
(k 7 12 0x22c41a7c293152930913f213287346cab95bbc8a927474279614593f1589892a128ad3c369fa84cf44969f13819092671546ca2927a4889a370913f15b09948294727e122ae1f3d77822af993a3a7509f30c877c931475fb5f4ec878672a51a40d0f9eaac1cdde54cacc2c93a4d3e5053924d530508da7d3982b3e568f)))
(br 97
(k 7 10 0x3bc89a2d1b226455137789181aac44c8fc2489a3f015492b11e23c4890aab67c4df246d131254d52236a3e060ca95c54fd091559770308f8fc04a09414d4ee2273532c25dea109a9d5058d810b4f55c4c89c6df248c24557137789fa26ab2271b2ee06a7)
(br 132
(br 62
(k 7 10 0x43c5b99e5588146d4e2268d47aa44554e2c4ab65c5c22a9ecbd4e29c89aad1f0309bced520feab09bcd522b165b1c29ca16791b236a75889ba7b1b0ea9dc7c29f3548a031744c4b53d4293d53d39a2c3d56ef)
(br 67
(k 7 10 0x26aef10f5491b26b0b4fa3c21f3b5598e27d554566eb31034790f2064050f8bcf54e13f1765880a1e6d5989f40446e7aa7c3dde8513b8093b4f51b538b331c9ea92a7c5d9622ecb10b4facc9e88bc6eaaa79b9412930f28b01115a4a8a6526a81a2f558986391f6b0f75b32c5094f3b2b6aac6c5563645d1b9daadde75)
(br 72
(k 7 11 0xab2cc47c59855acd432120a50bbe8a44c286db4f9a84e62e93855a3e07370ab9ac4eaa750a78ba0627ca12768da9cab77843cee8123cab59a141df35508639deab03ad3e6a9f6589f3bd3709746c4d6665)
(k 7 11 0x8347cef13e27e9e77acca78a79d8b319ea70a19ea9e9f369170a79d942ef3fa1432c4861681a468ba9e9e32c42d3eb308f27e9e4492146d179e99ea79b8a927cc78f88da9c8d2369f0cb8ba3e8daadde75))))
(br 137
(br 62
(k 6 9 0x4e99647a8c43d9ea71033e53a3e51eb70f940e4a40d1b29ea5c852d9a867a1e4ad2ef93bc7791ea9a28ef4747799f2b292a2c3e2aab)
(br 72
(k 7 10 0x90a5a9f33c4fbdc45c47be4ef5196e2567ca6a8f216cb4fc9c415661f3450ab448cb353aa5c44a621d65a52e4a0ea9f06b2851aab29e6a274ab23ca782c0c2048f5987733d4e14e9f3bcb319659a344f9f277b3d5685)
(k 7 11 0x10326a1d48d8a9318291b5164a49d1b4dd3120b45328a72368abe498a6b05aaa7c4e8a2a3d521949f23d6624a98a5b57485331eebfd15572b2922ce528d93b12542d0495a6705558166657c8b395a168b0f129aaa0a19490a66ab24e99a3e6a2743aaa4958657ca168b01)))
(k 7 10 0x3bd2b27c7ca069589f85adc7791f90847c066a08f4fcad1f1764fbbe4aa118e3bc9f8b89a87545e4a9f85b2c9b8c78f84f98e8f18e45d0b4fb2c43d177c90b4fa9c7ba768788d85ace9e4dd0f0e65d8b32a95553d613abf4599968f8c758647013b8ab13e0e28d55b2c2adf2214559d53ea113e27cee13f0b46ace571d))))))
(br 122
(br 124
(br 138
(k 7 10 0x14e5d152559672d0ab998a16193f1fd0f53c749ba3653d3326e28e36c38ea544799648d0f538ab8ea9495996798cb878a5196ab3f889a859e11ed74742ae3b1346c55c3c8dbcd4e7d0cf99887b5cb3378a120c8da26296568f1e6d73e88319e8f2cc4cde6d7458919d45d24628d2f4cde687c654e9d)
(k 7 9 0x87a1cf320f050d73e88f45a94ab07d89887aad3a44caaa9f0f8e8f32ac79a76659570f9ea9c29c4fb2e3614a4ec844ce428d97c539fe0e13d52ae453aac2ccde415161e74741443c6d4e9d87aec05ccb6670f0a74ec860e0eb1d1f4204fa53a7626cf))
(br 82
(br 84
(k 5 9 0x4f4458f13ec7412b32e0b3d3688b30e3a931066b996bb106479190ab95c74fa1f4cb23d169d)
(k 7 15 0x14315196bb15399a2a43e7aa714ecf2ba1771b505fa46d333dc51c545cb3e3a33d0b4151510b5c8b946cf13a8f1678cf8ac7446e6a8a8a9cd4eafd95a543f66a3f9763c48f6783a9264eb5c1e28aa1e7e93b3b13a49c16568f0fda09265db2cde4dc7b99e8f1265db2e1242ccf1e2a11353a92b67a3d1646c8e90946e7a11e78c2d1b7ecd54e9f))
(br 130
(k 7 11 0x19e6597606d9ec6d4e9f21e1bd092253e5d89fc2d0f53acc4488f0decb498cb2e57613f8dcf44fc754ea92367898e3c4c72e8b718e95a4c87a3e5991f4ad3ebb146cf968cf14e67cfc5c9e28589f5d99f2b8ea5453893c2d6610fa0a4cb727ca912d5b8bb4f966549bc32cab99847bc447c3e1617c8f67a2e5608f49ccc14f49ae6666f22d8e9d)
(br 142
(br 58
(k 7 11 0x2048a9ee1fb4185adcab1137b8c38ab1c35c409e2a75b9862831f6386f2169f2e4c759cfc67a3633ca58c79cbde262cc0bea778a7e1621667a3e957ecd4859558c91542c639567d09f2aca27ec9454b0e9227cf720f2d3c41bc7d4ebf6832b1ee35e6619e95458a126e44d8eb718eab3e87ba2a67a558613d798ab33e970744c4fc6d4f21)
(k 6 11 0x22ac7053c553e8515667a6623ca74f89f2ad661970f0ab4cd171363a74559664f53f538a73e861bdc51a4c5990f45642a74a86b9666f042de74135d6e559f4659668b21e4ee7e3ccab90a9d3a81))
(k 5 7 0x7519f2d2133d19e1aea32cc91a363c63ea77ea544999e549562a54e7d)))))
(br 126
(br 82
(br 119
(k 7 11 0x10530c4ad3ed717211565c94458fa8ba0b3d6ba745ca3e2ad1b8a87313a6b9ac8b2ac6bc6e7aa706b409e24549746cf15389f65ac43993b0a71b4f8a72466b2ae8ecf10645890cd49ed04ea236a7558b920e8dcd59e2544a8c341d8c9d8288b0e2909d4b11173d1193ea7676bb)
(br 79
(k 7 11 0x14c14e2f3b1030fe67c5e7622f1d85cdc4ee4a14d1d8bcac1d6167b99e8f89395a3c8d89ea567f24e2e3c51b45e3e26e8b2564990546cea1953b252371785b5c2062e4988fa7a815893a27443c6d76cb1e222f0bb491b3c59e4eccf8c891d8545216565179dcdc36c6e7aa7)
(br 74
(k 7 11 0x53d1f11d9b8f18fc5c3f99e47d761066b9fccf19ebb8a8f911fb991f35e9f353a99467a3e46c8bb3d4e21ef921f1765c644994e45d9e2e57635d454251d23e67a1646ccf5dcd4ea28f0345d62475031378d9af178ac1c21d3b3f97621d2629e938b93746c5dbc48d9e24b1762ee762ed87533a8619ac619fc930c33f9268d17623d27538a87341440a36c34ed632b)
(k 7 10 0x13c9e9177b9cc29e3243e7a12643cf60e95aec8588329ed75d88d8d79bcf54f0311e6b8bb65865c650710f2ee473d5386b9f4c3055c1e7aa7818d709d4bb2c8393b32e329ea9e2e810be3f97645495c2ccf4788b9e29bc5420d3a78aeca787547c2dae23b07246f927b031074cd158e8f16bc5d4e14f1743d968b))))
(br 74
(br 97
(k 7 11 0xf71f2930c78ea52750eabb0913aa6a8294b8e91b83848b3c1d653017794f6ba8c1d51e475292ed0247d1923a5dc1e36a70ef5d8879585dc1c20f3194907a2cace61770708798cae3646cef10524687988829b483a2cad8eb1)
(br 107
(k 6 9 0x2faec2edf2a122ea31e2a723e4161653a7c1bcba41c5dcac42e0e45656758e841cbb297c853a4b0304b4df1d4e9732b82adc27cb38591d0ee2ce0f358092928c9f49917425128d)
(k 7 11 0xe67505d2062e9d09d204eebb11e4eadc0e67553b3c2169f1ee80a366a0a740c5c7ba02c708123cea910a72cc8fa7cea738e88911785a1c8f9ce0a1054652226f173bd0e812368391f46d378b9cc32d01438e6c758c245b9074ad263dc95a0e284bba7a4ccf7c9294087f212932cd1ab9)))
(br 78
(k 7 10 0x14ef924ab315992aab171077c837c9656bb059a363a1773329c5d8b795c95f256499863a074f92a2f712569e92b9291d43d2ba7be60ab9045966b706f59859d3cda8d1178aa06522572520e9f9079087d959d4499154fc5e3a41c81a2f252664dd3b8187d95a2f157c9032ccf925685a2c778a79be067cc947ca064953d4fa9c379462169ed653e49c5e0ad7)
(k 7 10 0xea73156cb1177b89f80acc22e8dbbe6a1cc8fb1cef478438ef39c044bd17a5bdc8791e23e9e9bc2d670907cc941f527355087c9672523b1710177c2556b91de55880bbd721de2e69f3547542c321624c59c7459cd4f95089311f46dde8bb2c4d5de4a477cd4818ba25461fc9340482a6b1f42d3ed7))))
(br 130
(br 78
(br 107
(k 7 11 0xbb1dea327c95a06932067cadc1fd0f4aa067c84ee3243e7aa7c0c4791b43eb2969272b929bc5997612b2b49852d137c91595c7444eba1be4a915b91542d3d23d4a8b10f7c90f778a7c942955936a1f3d81a9c13f0b5988747c7f5191b07f1b67aa553827a774f8be87b2d2717)
(br 92
(k 7 12 0xee930ef3d90e45c17e672b23e20e572720e95d3d264acf91f223e57335b98441a2e5982ee7b33778479671d04931e4e2a61e831264190e5ad399388fa7ccc41966650d245c21e3649ed7332e91724f339c879a4c99ade9e779580bb2d43e5695153332568bc754f839bc0eb3d549035b94aa7)
(k 7 11 0x514258c2458999754f5922e4a854a2f3943d4e8116e5d8b7479175985d96f2b1465dbbc5ba3c5b90b8bace4e28cb310223d6e8b898f945c8ba071353a4427ca9959de2668599f2b27a9dbbc85c4d163bd176591b267074f50310f9ebbc8c9398990733e3a1031d9ec5d4ea5)))
(br 70
(br 97
(k 6 9 0xab0ef5894631d1e07567aad7335146529b49683bc7d262365f2023a9dd9ea908b20f5b9a90747e7e224639df4f41e66173010dad74769635d078d92922b1d236638b758cb65695)
(br 132
(k 6 10 0x1314d489ce442ccf8993b18e958fd841aef131d6224c77b3d7242cc740d1e27655d1c4d4eb0b59d3c7790b598ef47ce61e28dc550b47dae890872e5de28c8da169f6b86ba1eb113e87c2d673d)
(k 7 11 0x63a8ca92ac911f2959de4a91b65a9433c9392b32d0ba7a4d52b909f9a9222cc8791f78926a3126b16b87c99eab5c83e67a9333cb11de4a93e5352c944ad4a2959642d6612b789fc78a4d0b6ba2c8590b48895a0f152c44fb3c93126cb5287888952d1b3fa8c936b8ab1fc4e54f0ee4555b3c2629aa72a9808a99ea4d7317)))
(br 82
(br 142
(k 6 8 0x41c53e6629e7a14e47cf62af90bb12b0ba088599e8f46e7a0cfa298699a562b2b0936590b4552a33c5492b0b5c9332c30b20f150da40cf54f17)
(k 7 10 0x14508fa3c6492a9e14f1b8cd44a29e223295c6cf14a8f14654eb111e2068f458aea3d3e2e48aac62d9d44f9c5f229c40cde4594f6f17227d0b6590f53c5d0208ba2d56a709354ae4ba109a2a36cb28a45d03399038da9c3be4e29e1e21f0b81853a7d038da3cdb3d))
(br 142
(k 6 10 0x4fc4c5b92661c7cb31662dcb341d726b91b31d873f19e539ae53d255c93320f3f61be4455010eb0b4f99e4cd0b53c8fa0f4b49c5c2166f22d262ec5ca3663a4d8642d6635d3f2b)
(br 150
(k 7 11 0x2c42ccb7166b192a2e404cf116b189a4431d6247ce6226b12ed0f0913e23cf15b81ccde9129f0958b5c8089333e565d92b8d895b3c95a4d8e20e46e3ef314b8fa2683c048db5d46206b720e959cc95c6c8da261b45bcc49195b1d62c311f618bccad014990711e4386f49cad9e20e8725683b0d763e483b0c9351966b9)
(k 6 9 0x24cb70a74f90f1335c9498e8192b8db0c44a3f0911f46461cace624cb72cd8e5d11b515864a5ae30c7346c37b1d224d51918f2513ea7c2c63c7e12b1))))))
(br 82
(br 142
(br 139
(k 7 10 0x1134dd2b47c8392b14f4f78c2c4194e65bdc5592b19f075c9ae27c933dd9620f2142c8390755a2c8da7c99a76f953cf43f8499fca34a867947374184f9fc936b8ab658cf11640cf54f151ae27cf76593d21e7b93d7cc648d85f5591545c1d4e9d)
(br 124
(k 5 7 0x10707bd16327d4942270f999ee19647cae2aab27a4f54e21ea78394f35ccb07f99cae2af3)
(k 7 11 0x7d3dc65c250717620e8f67a2c6794e27aa7798a77b879a328323246e7aa732e129f21e29e16274bb83cfc197099e8cb44c9f7b8bb33c1d61642cbb54cfc508a7c8ca7a7f4b5391314eab3ce2a858a129d9e8b83c8455845a3d3309f47d759e0934a9f46ba2de62e4cb23c4788f5588f3cc5c91ecf4a9f5ee4845da2a67b0e0f2b)))
(br 124
(k 7 10 0x28a878a3a3cd751c646b877c65e75d12728dae1e69db5ca9a9e329d11751a1e22ed715713b088f32cd7a7892a2f7d95a3430c3ea573b4784fac4bb6588ba04a385340ced4e0ca4794e464fa9d1166194e3e853c8d0e29e760ff3b8bcddaf3d)
(br 154
(k 7 14 0x29c4fa841fccb328ef27d1e33c7f1093fa7d421fd611e74f18699cac678fe3ccd749c1d2a8d04788f679ef2b2db074a8b112b47b3c43aed5219695bcc5385d94f2128c9e4cc5394f52d77212f91e4cd9e4c51335cff074585d9072ed4e6bd3e061fd4f147192673d40c1fe567993d5dc1dde7d)
(k 7 10 0x6590f4aa348188b5147f43ca3779f41e2d71e233d532b2562067b170a755c0c838a31feba204a94667aef3e86bbc43bc833fa7c779176ba04146d733cfaa91de8187f40d0f95a0e95469033bc779163bcfa20e2ed70f78b9decb27a3c62e77a9d3b59))))
(k 7 10 0x9532d161d54f290954594ef91960ab5b99487a8f197c9f43a95631cf95b9031d116498f146502146812cd1a25477ccc32cb328eb3171de3fa1e3bd467d588484eb013cc4f88d2067b174ac90a2f078e8a70eaa11f45093346cac1465ba2cd23e9942a93b3ec65f2d7))))))
(br 92
(br 122
(br 78
(br 76
(k 6 7 0x4a65a9144491a168392d95bc420e52839414a65b2120a8890710f95a0e939090f0913d8835dc1e5af9)
(k 7 11 0xd31d16e67c144852d21e0bb2d83a4e66f91056798e484f1599f24144863a82aa489a0ac7091486261474ad232d12f2183be66631cb33cc9598e59c1495be425646839667518e2560e43490c1c5d90595c3df293166a5a09bc1d59e3c51110687d651a0ea48adc90a94a492944491246f186a428d5991d26cbb46d217c878a2290a3552a7))
(br 70
(br 83
(k 7 11 0x10f24509252fd127211e620f4b27ea5bc4fe3c52248d0721f59428f13cc914b9dc2049187897a47358490743c94c2d237e9237893b90accf921e9093947487c344fcea87cf636474912470f23a6d858b321e444eb233e4b6a9)
(k 7 9 0x3c50d1114d612b30b384aa432ca5153073e4de1fb0761a4c30d362a6464352b4b8952a54a27b0910a21f4948a6566f724278921244f110757cccde43cc7113638832452d59cd6121e24a522b309190be53248484a427e9e30d096a43134db1d86cf))
(br 82
(k 7 10 0xc321ea7484fd06d7b99f093e44745d9b64244c95c7484c35e219e5dcd5fa95042a65ee212789fa42c55cf61e855388719ca7212789fa8567887c24538a71bcdb210daf125691bf576b323a1265dcf50d848f72ed86a9)
(br 74
(k 7 10 0x3f443e830d4741872b7eca4f927e86878a65fb0b086bf65230c4ad06b718723186972ce3af720e184f94987ecac8ea0b1f212969fa4fd1f90c1d86424fd091a0e7f95bc4598a3a3f0f41cdb214caec21ef94165a7ea3a4b5213c4fd92889a0f213f5863f48e9fb213c532cf)
(k 7 11 0x142c329c8391167aac1770725323619054459e7518627a94c1c489e697538a129d0967a0421f3d539094143c5871d14f113aaa449913186a10ea44d869b67b1c8492b7b90f53896aecf71fb0b0fd5d90b3f50f7bcad32415112230920a8eab2a7212475e23c5fa96a659eb321a256c3236a754821e61a0861c1d0fa8aeca8b3e5af9)))))
(br 126
(br 82
(br 88
(k 6 12 0x838b8214cf1759ce492881a2ea73bc45e16b322ecb9ea0e45d034dc3c67a76415f281843c95664f51f77aec3f8a79bc7d4387d9d94f1bc5d96e7d30e0a26c9ad3e2f2b)
(k 7 13 0x10d42521176ef1ee21d76b31254d5763c44999e28577354a8f721ecf24a1b4859aaed6621e95bdcbb7cd4443cd7539761ae87a2ea7142bb7c843cbb38cc521778d722ef70f91de81c15178792146d176ba9c45e1ecf25677921509033bd2b82aed0221ecf10b48c8bcee1e6ba9c9194282aed673d1667c8ef11732be6424748ea4a8bacde29d))
(br 74
(br 88
(br 131
(k 6 11 0x14f048ea2f95da12aca0b2d20a53c77a5723bacc4187510baa7d1d337c93308ac39487353e0b4510e8b887619010fa43aee9e2ee1335)
(k 7 12 0x45c59a0242d774f11b2de3e2ad1b26a94a62bb779232368ba1ef9659dc1be1e1f30f45d964a48da47317790f21e4d6031721e1ae022668e21c995d9011770d67c8e9e32c4cbbc91c5e3e9b2528b8aeca56992951415251172168722e97919667ccd4ae8438eea112e8da8ca69e30c2cd232644ba46c350ca461967051964a4ba869332529987a0af9a28870da42d669920b3330e632b))
(br 130
(k 5 10 0x4ac23e97266f941d7641e1641c9b679841e50217667a173130892b3cc348ca4584ba495e29d)
(br 124
(k 6 8 0x8523aa79426122e286669d14255a4a18490ca41fcc3514c9071fcef61aec1774f878a7aa32b8bbdc8d8aaa451d8ba1e45cc329e8bd2c2ecce0ecf)
(br 142
(k 7 12 0x42cf72ec78b3c41d2620ebb3dd5648d072cd322ac78a4299679843f99e33d265255d22f61284c222ef72ed22176b333c5dc1e432912b484f15b8f167a74264ef8f84d92e5999f4b16667cee2e19e47d2f178584c92167a6cb31864cbbe4645c4cc8c8bd2e0e1fc83a4c4badc2dd2e4997647cef23cc2ab2965d92ec30da59a665701)
(k 7 10 0x45c52e026b9235da561ed0733c5f22b0c1662ed9e61be85dc85019685dc8c35976b341d42990cf53e421427f33cda53c7f24c98c3cd706f24cb7aec04f28d0be6790745c46d072857620ebb67b0e5217cbb1334251783a4c8fa2e91a0ec31236193b8bb3e022bc4a60e9333c2f94f3c92615ef125d9e0e6af3fc051b35)))))
(br 66
(br 124
(br 88
(k 6 9 0x46d0d4148bd3c83236bb0cb988b33bccb9e8bb32e9f0f0a2c3e3626491b0d77070af4c50f998599270fa791b6194f92a2f2b)
(k 7 12 0x5449693153e0a610af95a9e8394553dde910c250a7435d0f2062e53d1741e6643c87ca60645d0726d1d43e462630f20e94a0a918da9c37899a36a7559071bc7f3bd8627a4b6562ce630f256257454c60e77c6c59a0f234caec496568b898881286569987bdc2451d8b8b3878bb52e0e12337262ef091a2a3a98c1e36cf))
(br 130
(k 6 12 0x19e4ad294760e989292c6ba51c8392b4ce62932c93345e6aef23e5891f67b1c21f29539761bc78cd61642d1767895d748bcd562b3033e131f20f0f77a0614f0f23a95c2d66256b14f62e81)
(br 88
(br 154
(k 7 12 0xa714f310cb3bc9120d4645c8ba1698a470120d4e6d08bd3e1642e3e4c43bd3e5623695a1dde970978f88345d4e1ac972acbb77b3c29c838185f1dc8310e50aee1a12cab2eddf0721683a4642e4a84842d2241c362eb3)
(k 7 11 0x87b1c5392559a0f030a69689dace7a92c5c6594e59892ace9e47cb322e8fa168db3c51997233ba0f0d0b31030748d4243495b1c38acc91a864b292368191b203237796648c30e0695a060e33c83a57292562ed9f3b256405e283c8e1b65))
(br 142
(k 7 11 0x9741c80a167b9351bc37c5d9e42d0141d1715985a033553855a9d0242c83a47012761be171715e37cad32b313149a3e7ba022cc80a6d9ec7131266665163e176812629394899585313c59e264559332b1332306f246a7469024ccee02ef)
(br 154
(k 7 10 0x1e29898e9312253d0735e0635dde35d291226bc2d66a71e22cd22cf19e33d2353848cda83a9e0627717424a5a469da9dde4242be1684a2ecf29d670105f49846d0794a34d75388d9668ba459e14f03434b3285762468fa9c67c2426e465993b6793f41c53936cf2bc5e0281)
(k 6 10 0x2847796686a450109b29e46679234c6064c4a1638a12450159c949586d8392b19e9b639de48d0b59a64999074ad862ed2b20f01a7859a648190177a9c83b0e8a81))))))
(br 78
(k 7 12 0x4999f17133405de991de244a17c93358841b1cb33e420ef929eb348a02654cd145992333cc714256522809aeb30b36bc0d1a20663c8c63b3c0ee37d3d1a4ed06b3588789013c532b38e853e972b35cbb1af037cc943d96e12e2ee0e67d2467965de2c4cf6388d292992172506f85c5d6620ea7a564acd70e6a7dc64a9124a95a8a4ad0fa7ac5f305)
(br 130
(k 7 11 0x2048589b988ef839f2930b34084f52959a047790f81cc4f2216b37887792581ca522a7262475e220e599df2948b3c599de95a0e42c98cad1f41ce66585790b4bcac40ce70f1de5c5f2204b759a469eb1)
(br 154
(br 83
(k 6 8 0x2165326c1370336878a07013c880bc44d95183c0d224511740d6225d039490b2073b419072cc85bc49711e23e7703808a79b4972cdae55)
(k 7 11 0x77a2e81a6cb325c41d0b5783b90983c05567f01dcfaab4b891284a7a126bc348b987031864ce02ef839f2930fe2bc8a2462ac9b839037c966454889b114da12f0113b78a064b966912467c92e8399caab10ef3390626cb32bc1e556731de59bc445dde978089b3e441d56424c34dbbc8bacd22cf))
(k 7 12 0x1de81c04123177cb3c678a5c8ccf949234c429c57a6cdab18184d9272933c95ac58e40414e712850136901202a73c8cf206a748ca49590b4ec9b2172b1232dcef4f48ac566207214a424ccf39a069122e81a5646d0348ac5f325)))))))
(br 130
(br 78
(br 120
(k 7 11 0x12e47d2b45d4f8399f0d0b74b88bcb60e1371712d564bb2b67a546792d12e83cf53247d4e8b8cb2ec7b0b65d8f6cf2950799bbc3e94e0ba5ba5ca527aa788f95b3d0799aa424a99489254b437c9d46b3)
(br 150
(k 7 11 0xf9266267178386bd05017ca4c81899cadf2b71de7c962cf20e405f241d6e4459e12b4996ef933d627d054c1cf9256b70952a60e41d2b7c9868208f26c7b4ab3c8393395be52225689a5cb3141959df0712b8791d53e0ef9808cf41c25d6e950cf95b1c46cb7959ae83be44ad0683acd626f1de20288bbc20e5665b1d2e8390114687cf437aed664ac46cb795a0eb10c34114f87a5683c05f299)
(k 7 12 0x95adc176825061f01444869f254895c9e0243507588ef2034f16280cac54c1e6614b2b12b86c1c818cf29440656f993d3c2dca55498e405de53df3333e832d2ec721e93a02b312280be53233cf93bc97acca91527cc6c7ca530353d144b88bac60e67a0606f58a5c4cd263dc1c5db3dde2020df2b58a5c4892b58b3d8e1175890f41e026f12287a9d662dca54055339)))
(br 70
(br 120
(k 7 13 0x1094c499c1c86a663bca92ce7aa710d254b326853aa4b39e8eb0b0ee43a1652896a54ef8389159ac416d3312e839fd2a20e9329d5224c8f9ec9741dde3bc6f1aca759c0477a3e83a5626d2ba7896a6a98d2d491df390fe99cf449cb647d8e1bd223bcc799d3cbe26663c7c9ca564e60317b38c72ce4a2a42a45594e27a7cd416d4e4d9bc3be128e92786a4ceacf)
(br 132
(k 6 7 0xef27b3112e59a9c9e94a1533d9890f59c2c137672dd2e1de9143d66b115225e9143d6653c9b638b159c4d522589d5decf)
(br 84
(k 6 8 0xc396c0429ecb80883c2c65c062e4c49120f0161a4c8792221f3d98861cb50f80b3c80a362633d40672a7)
(k 7 10 0x27a7107f21ecf8b812d319ec3d4e812ba499179a89ec5d0224c85c5e1ab11de14f0f598678a759c3e1b0118e29d6677853ca429d1759ac44d8b195b3c14f0f59c06ba20ea70ee59c2c4b8a759c061a91081678998088119ec719641ccbb4be44cacd624a47c9de59b3c4ac9b14ec631c774391726566b11f21334f4ccc37789959c05232d))))
(br 82
(k 7 12 0x53c34858cf42c26e1ea79ec5c33e1e4f4de43d4eb30b30bb9da66ef8e91d43d0310f888e243c8521d02ef10a8eace7b09186379094cd0f6797633c28b5b3888da1e8fa6c83a1d7627a95a0e6f85d05113aaa43287f958ef4ad0d3a9624ac2826f8f94567c35522ec42ac566f1)
(br 150
(br 128
(k 6 10 0x4da9f0f13fb09371f12e12263d3d9e59c4c5ae662de82618a9133b48a9a0c3df2266ab21cb730d2e1571d156f12bd25152c36786f265672b1337c9de0e741958a0cac95c4d0e5056707)
(k 7 10 0x41c83ca484816ceac354895be48fa1f31043cc66707309070f941ceac34892b41c93265e2bb04d90f439866210220e5d43985292c2754884398455936439d5e2cf026d234f2672b7c91347ca7b5c8fa672b4b92b0bb99a1e0e4ac95d8c898f10d625a1656876794733d66b1))
(k 7 10 0x1012eccf2c42c4fb3305b9f56280b0c4c5763091f42c913a821d86bb24c33cde61927869d499d7602a912e2ce3b0909ac1d6240492b3eba27e7b1764fd6e97176b30612e8de3bd2b499453ab3e3a12b8097658a5c42d625dacc45e565041bcea58d163f071279a895c967ea2b3e1af1)))))
(br 134
(br 82
(br 120
(k 7 10 0xbb176a90bb37acc798ea11e753cd9e5d94c2763e2a4953a91f4188bd3ccf14f1f79891d3cef23679c7d769b18607f67976534a88f09b37c7ca0bdc37aec8b91ecf548679bc7b99f1759cac9588bc2c4da56cf7987d45dae4ac47e832114e0faa91e50e4bd147f14e619b57707)
(br 132
(k 6 10 0x33c33d5214e5dd04b17792745d66162ef29cf44bd0f3bd768f859a2f417b8a14d59e58a6c8b90f8d9621367545cab8f9232ac8ec6d9e27b1d4d43f90e55d057707)
(k 7 12 0x1622831f33cf73ab0c83a9c26dee83c5c41d4e14ef78bacc45d4e10f4e62e8d588a2a9e2222eb3a0a74888d743c6ba070b107438debb27a23a6f4d8879be56f7a0aa41bd76678ef498fa26c24ceb071de59cf54e25cbb0ea79a9ccf0f321e7a7d3694129ca09de7d4e8859764adee3dcdf411ee67b0d5321)))
(br 74
(br 131
(k 6 10 0xf14842763e484f18597610f4acdf2d06fa2bc5634125a2c5e3170cf8d8b133c919629492943aee5a252bb152cf90b0c474a0ac63f09)
(br 77
(k 7 11 0x1092128d80cd4788c32cc977b890cac95acd234fe031d11717680b0e5a246c390ca4968c35d895cb5ee29f2d80be42a3414e87f2bccb1ee809bc97b0c7b94e5a23f23848378a73f2ccab9763ce3e404ff2378ac490935475e25452d12b4066a8ebc62e4b494c8586cf)
(br 149
(k 7 11 0xc31ee94962b70a95b9865d9030db2d3c563231214091a5148bcb48bbc5629706b80903484f1859762dd177bacc7b92d809299095129e234559d4a71d28a28a10717a894e6ab178b3c7b8f743e0245c33e36c3a8830c92298c3a8b3ca0bdc126559f4679bd1e1bd6e33c6b5a525504a661c065af9)
(k 7 15 0xab778a5ab691bbc63c4cd7010752c5e30b11e42d66f72421d5e244e0279b3c25ddebb1011debb3dc504c33d96f1f9f90f46c8bbc59e30d1721e7bd15f220216e55c0478bce3e7b8f3858815d89758cfc5889d2c4d60eaf1859772325a474f32ede290b3c247012ee5a7b8bb87be69e77))))
(br 146
(k 7 11 0xb11763d93695c441ecee95adc4ae067892d1013bbc51a4ac81a8a969e27711b3ba6d632311106f9cca51a26c28cb79fa1e771e26f58acc508b326d628894f51420c9395b1de60ef1d78b3c4adee35c9b08f2ddee67cae5af9)
(k 7 10 0x379417999ef9222444a0be526202889e24061ea746878acd071414b6ca7d246678879dc6f59c5d628523a7c8b71f248cf93b91f2dcb183d1446d2b7c8b341d6e48cb328b07589be821e323227111e27c8f188b3c1e235c8cee59a0eb753858c8c58acc88b3e2e75))))
(br 78
(k 5 9 0xdea91de54c4425c4da0e6f45d521bca71ee85c5d664f4cf0cb3377c844cc7d95a2e77966f1)
(k 7 11 0x9ebdd071177bacc28e164f5ee41d2a1ef175993d778cf42cf741c859ee4ad075d9d45d8f759883aedde20e7cd2c839f2978bcf4db210a7bdd1f41c83a3e958b8bb3dc234f21431742b3d6646d3b4cc99a7abb10a4ec9b36b3c99c7ddf09061cacef45d2622f2b2564d9d5ee12b26cea6f5d887cc484c444b8618df0749c859ea9226136758b83f92e1d51f0b958bb33c8b93626e56755484dc7dde45d66f1))))))
(br 118
(br 101
(br 132
(k 7 11 0x31c7793e6386bbbc9f4292b150ab4288525446d0a9f8b848a544ed56244d78da15de1229563a2482889c150222a658d81bd02d713740a369f8b842a044f5356bc6dde26a97b5c4893f238684aa4491a7d8e6d17645cef4bd224bc89a4635e2e9f1ae43bbd0ab3246204832aa9127a1966e8da7e2e49d371771b7789f13b8ca461aa5)
(br 107
(k 6 12 0x10524f0d1f28688ba7cb340505434f942886a94b34ece45984eace0a45df32d11b2ac8ba753e27cab1de1fe569d8287f2adf23bc9ba767f28e1b15)
(k 7 10 0x1173dd1b4542ae3e0ae36bbe36fd2028684098f0142e623bc9f91c9c2ce0a8093a2472b45cb31670d3e52222c7f14f438ab3e49ac14fa9f8ac4c46e0a7ca1a4347791b7ca1b45489173dc49d0f0d13e3bc41a7e4f054e8b32571708fcacdb0d097a1c9590e6f9dbe44ad0eef09d85885c9e2e82a7e2a11f39a372b236ef11f958bb77cedfaa5)))
(br 99
(k 6 9 0x8acec40cfd415872b20a4047ea2b052ad861073b46e131f11b5798698891b0dfa30e2a4548090648a249784bbc43e764ed2ab3)
(br 97
(br 85
(k 6 8 0xc2951132571b47d2a971033bd2247d1b5491f23eef84a241fcef958ef6bc546b9fa548ef4891b4a9133bc89b5d0af9)
(k 7 12 0x1033e495a064dd131372b7cc6c8da564ad1ba08d72465f0d2264ae2a47d1312b9bc550256d4b1232b868a78d909455452067ca122de2b371f28ac34818a77cc6ee2631234ad3622c81a2b2b9b895cfc6bc5453212a2a2b2f28e1a21a81a7e7ca9c9b2ec4dcacd78da1c0fd4565695256a98d877a8a912569392b8daa61b05))
(br 91
(k 7 11 0x29c95acc3e64a35c6b9f62a455093f4f940d4a3e5032069132cdc899ae43cbb35e7621f3b8486bcac1b55d4552a21eb335d4b3b0b352c155225e1af3995d7c9f9673b1279c8b3a2c15230d0f93b84fc54a18981dd23135987ca648690f59c15ae9d)
(br 107
(k 6 9 0x87a0b3942487aac8092782a162cc7ccbe1e9d21691a5e84882a464e4ad2315d455064250e82cbe1f0d08a9f48aa129586915425df1b)
(k 7 11 0x9da0aa51dc4561a8d94a57a124347cc6d093ba5424b2f13b3b8193b266468d9452744565f0d46c1c61a8dc3c4568a57e373195a6c455275787ea1b3b4154a21b274bd1b8491529452c25421fa8acad0f4349d13213af99dc6d36ef033c1485a4686a1c48dfa818206332f8791508597c3e1a43d0d43ced4a48d0f21f2f21687a4697d1497c3612b3))))))
(br 126
(br 97
(br 74
(k 7 11 0x24501097c369e9b14b8ba46ef0ab6389b2ad22808a5c35768dc7c4191b2ac8758d2240e0246d233bc91c0c33e470d5dc1c9487d0daa515e918688a9f58e18f054a4868baab23e2adde25d361cd1523e9783d4c25d153a91548d079488ab1c8f9ce0a25d564b09fc6d2e46df291858cef5d93c4163e97839de8a47c5d18f2320e8f9ce632b)
(k 7 12 0x53c1ac773895b4ac53df2bb2f92b41a0307042c34ee1ad0120d8f1f21210e6b22c41d166720cbb0f13e92f19c43c1e8b2b4294aef09177871a591f267075585560eada4636a711540837c1d4f818ab22a56646f177883c24a325c3792e9186833c8bcacdb0d3c447cb68b9233bd1767a054a9b))
(br 132
(br 99
(k 4 8 0x3bc91acc47ccb1cd125988925e3632e4695)
(k 7 11 0xcf2ad670b41c32d374f89b13740502b367c8c9bc6c2cc8da9d374091b4dd4a23e818291b4de6a13e4aacc8da6ea565c5c1973b879378b865a94cf0cb98a8b058f8a5a7b1747d564d49da244fa944fb3c2054a0ef414d52abb8dbbc8b8ef0ef5da9456e1eb326a3a839acd0a1368d4654acf9d89f20ebb26a4f92f4d536cf8d8cb11f65a0ebb1970114f41d0a20e39a14a55988d4db3e470d))
(br 87
(k 6 11 0x9591b4adde839f414e5646c53e2a5dcac63a365377886cacbb08399b3e0e950994a99e9b1f2a722e216952167d2172545e5625681c54f913acf4d8831f252aedde2370d45d4f3b)
(br 82
(br 157
(k 7 11 0x10345c86a2f1f16f2b0835dbbc43e822750d3c69e40c9f9290d46cf1275de29e92c35171e2ef67a6c2461a3bd0d67a9c91a560de33aec95c2ccf4589bc550f19f192330d538bb40d2b42e4a4353d495193c478cd62eb313a8f845be5174361e7785311b9ea168f93d8ba04369070d2753e1058f93d8b92b43d17245398ca0413f3d8b9f277c6c45883429225051936c34decb)
(k 6 10 0x59a0e48d2b4550b65a1c81a565d90b4ad9632ea7051235992377b3c6592b27e81a570b11f65d4e0a216b3679cc1decb4399f1b))
(k 6 8 0x11b7c90748d1b77b3c46cab77b2c82a2a2ae4ab320a6599e20ecf32e5233d0221c9933c43932bb8d883a455695)))))
(br 130
(br 78
(k 7 13 0x264ef0cf3e9330726c77936092c2d0345d0f37acc2d30f257153eb2d4b3b0ee488f95ba3e778a32dc28cdea5598959de0ca8317d3e7d65c9c2f92e27c832ad9e1ac8b5b89cc95174d85ba44a5598c72dcb310e4f916a565c4c2ddf2166b737837acd322962e43c991de13f3952b2c529f241cf99692b8aadcfad7)
(br 70
(br 132
(k 5 9 0x9b2ccef47cd710f51d3567aac67c6c6b889779173bd9e33d66f1048d3d66c7)
(br 120
(k 6 9 0x40d174ac81a568ba6c47d4b3b09159997270b3a495d4b42cd9749958cba3877acca59cc4c2953f81888cfd15295de5b91565966d7)
(k 7 10 0x1571335c9b0651cd6eb30a75b853add670d0814354e116a56589135c43e1aa559a146590d53cd75988699e9b16e67acd232d166658cb55896cc4b332d8e29c52b2e3629459997270cf968a79cc4c53b0e1aa913626c53abcd720677b0e5212b89b0cd722e959aecb8d8c335c6b93561cc4659527d558b329e3eb2d8f15)))
(br 82
(br 134
(k 6 9 0xa713ecb14622c9d9bc9dc5e1eb30b329e162cca7a2a4442865a271b19727a88ada3e89c3c65c9eba22c67a3e4db0c21f1f4d9967da2aa446d2b49d9e5142467e29e8a5b8f90724e5324eb329e16f1)
(br 62
(k 7 13 0x5ba9ccb39d143993e65c6ca2a3627cef4f5970913e65a1442d27658458be87b3cb721e93a3e85b2c4d99673a2816d9e145426a6aea1e6f27e3e9b11f4ac2fcf53ecb8daa49991f35e6a928959debb12b77b3c4d99c77a3e6ba8ebaf1)
(k 7 10 0xb326ca7212cb1134ad665390965885a2b2b1531f39d146b94e4d88765c6c899ae5396649451c7d3612a4dc7c43c969e22cc312a5994e56f122a29c8ba3ecb84877967091664259653909212b332ca7399b68a1970909f5389f659b465aa6373d)))
(br 134
(k 7 14 0x1f28399f1b1670317630eb67c966678e231cb333c639bc81299964996f2727689a4e44d3b26a5bc9ea223e95c3c8394e47d2b61c6c2ed2b61c9e8aa918630cd72cd0733cd23e4cf41cfa26caf11f33e563cd2b83b0c7ca0e4046f679f55247c408df5b3e4b318707161938b341d1f259023794c3e4b659add232d0896ba4e31cb79f92759a0e49d9ef1)
(br 150
(br 54
(k 6 9 0xc318689b3c59a56b732c8fa0e1871f95907949cc899495065630e0f1b19635d6e678cf59bc46591321eb309f84b2e9e266ad96b67c4c67abca7a028aa3e67b0e56c7)
(br 62
(k 6 9 0x1dc9b4acf941c3b8913c4c32dc489528ab1e562dcc38397c30e0e4d8a93c454b1ca60831ad8f2b44c55c1d0acf)
(k 7 11 0x61d1463cc49123f091ae898b748a628498445e62122d730c879229b8f9452448fcc6575323e1af1347ec21132cd8e6b166cba788fb1c63cc461d1447ec29195c9c93a62898851bd86cf21e638cf2bcc3a28cf35cc398883abcd7788892ce1253c459872b41c6714f47e4e5316695a0e41cb33391f41d2b2cca64b21229a04408b37892b2cc8b63add224d)))
(br 62
(k 7 10 0x3e50724ecf19e5598ea90259b498b3ce6558a3c4d8f1518e1e6a3b1e2b0913526e2a8399ef10cb39956638c746d52849e24ac849ae2ad863c4ab65cd4779278c93616e5f1b657451de8f92f4d626938f38ca56c78a91b0e72726aa913561a4e31e27153c59f5d)
(k 6 10 0x3998f270ce8b9271b0bb32e4e32c2d99727638cb8daa44ad866ba2635d138d8c335d1b1874539843c4d8f15095b2cb7898b71a4916bbc4559152cde24555b8d897a771547d8f09)))))))
(br 134
(br 82
(br 120
(k 7 11 0x2d916859d44dd1f419666bcec918d79dbcc1fc77a8dae4bde626deec31e69d88fbcc6b9de59cec962365bceea635e22bb079a6e76212832ee6a1de9bc244d9df3b3f9174944dcef41967270599df3b46d3e4ede709ab88b116951162da6cb317679a562cc951f55227cbb12a53bccaccacda5320e9590b117075396685a29394ec4facd46cf)
(br 132
(k 7 11 0x7167a6c5dacccb0cf4d966658cb7996c4193e79a8c226cf4d85b5988b27c6f65c3cab8bb3fa1e13e3cd162da1ecf5393b41d663cd1965a149d83be764da36cf32d3e4bd3b5061e32d3b4dca3236459369b8a726cef9db3c284cb97cf5e66d20e25eb3232cb7b8ef48d3b45e3e91)
(br 138
(k 7 13 0xc335c67a9ccb1969f19651a1e8b19e20ecfac90f8bacc29cc345c928c8a730d17a8883996871666b94e32def3b136598bb77a0ecf10632d3e879076bc5c6b9251968b19ea79d867a7b2f61bceb21d48725e9dbcc146d765c5df26d1664d8b32329b459193e8b310e4fb2e2e9d1194d89b1763aacc9d9e75d458cb24e24d1a51b5e2e26caf99e798cf4dd146ba8d86a9)
(k 7 11 0x19ea714e518a787b2c65a7c8394e3dd968b1eeafa0eb30c322d0622d962354e29d175990b18665166659863cd3b53c668a911412ecfa4ec9cb3d361d445b3d1759821f41465ee8b45d969d09ec0cf79d89b21e51d041970ba0d1443c9dbde835d3e84657667c3c506baf71ef130cf19f5d59997274593927d0f0f744cde43daecb8b86d0da9b236d74e47b9e75d19e3cccf4dd1586a9))))
(br 78
(k 7 12 0x6796e9522eb304fc5d668ab2c8386b20e2e2dcfa3bca0c1d2a12b92a2ecf4dabc919f25199e4a99619e9519e8357895a1e9ca8acf4d89b32cf13e492a2eb3488f13e497a46658755bc54a7abaa2a5a9c946cf3ec4c24c919f259d646f9292312d236b3158b92341cf90cb2de1e51c54fad7)
(br 132
(k 7 11 0x5044bd1b5dcd497863c9d174bd1b9aa5c4bdee4ed2fadacc5665e31cb70fe47e8a2cd8f599d880b1c97a4ebb1368cb2e6b151e21bc9f1fe2a43c5b9fe022dccb26e3f23246978a2cbe2a4bcb89ae87d063f07)
(br 72
(k 7 10 0x8db5c3dd1b9ab0c1966a2ddf3271299fd7461880be6aa49c7ca46c38cd1420e45aecb7a7a4a3de2e49c29a5c799ef3f48c95be4359768fc1d872d1023788b42d3b5b9174964622f1f292a2c2eb211b4fe3ed749e6af1)
(br 120
(k 5 9 0x16f4531e2a8384ae2f5920f4567abc59897d662a2dd2b40647130b73faae3488ab2cfad7)
(br 84
(k 6 9 0x9b14eaf35cc30d70e655b0e5a19f2dab965565495061e48c46a3315156cf639f41f6261768599e7d29d5e4ac7c9de83aec7cc044565ef32561775997883aed019a8bb91b3d8745)
(k 7 11 0x1451f47794ead9f28397629d0767abcd71e66b8fe3cd8e23e77a0ebb3ce8ac328a4ad1941cfa33d0f15992a2ec75790f6b8c70cf959075d9e74561845ca7579af5915f452b24d68ac308733e6a7d368959ae79b0c7f1970f12b3cd86c70733f865d654987895d6535639f4c315)))))))
(br 78
(br 107
(k 5 8 0x77a07593e425656779f33321e9996e6f0f395a0632dde4adf27d20317)
(k 7 12 0x45cef6793b10767a2c9dc5d6613ef33bd1765a944cd174a85da85de3bc45e5e31de72b41d0612b7ca0677c947cc5d36af196284835794a4d8b732d033bc65a5e91b1cfa41d010fa80b1cef25f0310f0fac7a78f792a6626ccb48e5a2dccb42c31e072faecaeb232cb3106af1de45a6e52254b32bca512f679195196e7d0e2518a33ea6df313))
(br 120
(k 6 10 0x29c61cac30d36a914e4ad366bc5c4190eef10767a5442d074ad9eb30cf4446789b8899ca3a4843aec83a56cf9a877aec95c448f94e4d9de14c419de4a99e56cf28eba7d08330e567988bc1dae8d)
(br 141
(k 6 12 0x8ba1261aa477a3295a0e30d2a539363e596424c32064fa84cb1de4fa9e7a6d06bc8c5d9cc9f32cda1966ba8c4dc65527d0cb30e5679879b0dae8d)
(k 7 12 0x465527d1528d09b46507b689b19e79c652bae88bc1c53c0c83cd4619ae84c44f99e9b41365999673548a1494952123cd86651de818a1889f33d13659a3e3e59640cf93ce56838f316653c0c65be67a733692b40cf919e5dbbccb20e959967314e65a1432ce60b69b32aa4fb451521ae65841a8ccaa93e8850cb418c31467d6baa51a25f0325665bdc95c1c13f0935e7b111ae5b8ef65be4db37)))))))))))))
(br 98
(br 124
(br 126
(br 131
(br 107
(k 7 11 0x4f44dcfd472622769e506422842c982a52ae4a2e4ab17255cf62f4b21e186bb24d422630f558ab0de3ea4d5e2b661282ad9314352a65a4b5310d4a9973d52894a4d4b54424e4b470c1156f19290f21e8f61a2f3d5ccac498ff5650e11e4ea2ccb102499febb508815784e9fe21de32532d4a43caf07f4c9174990ebb10e49b2d7243c4e55f593fd5733)
(br 142
(k 7 11 0x13f22f3748c959555089f9ac8b2ed8226cb909b4cc8c1369924d732ba8cbc9493fa885084f4cde40cec35096b6114e5093355a3c845c95e909299f84bcfe37050ab4c8ab5a84c4ff3b8ff3099e992b6a14d9255284bd2b4c8952056b515845453212b515acc42558298c95734b)
(br 127
(k 5 7 0x12958c6c4b9264dc848d84bb0c4d89759a66461ac630aaa649390bbe66bb)
(br 97
(k 7 10 0xe34594ac43c6473d484999364cd56415590f25791723adce4869290e2af3bd6220491aaab106757a84918ba3abc67a98cac26e5291a364f453ac65610aa712643c6cab1628b0ce9b98c3c4149589b91a1e1e13a6b10a952422152aa1578538ee42ccddebb)
(br 92
(k 7 9 0x2bc3f95eb124a8ba1ca8cbc2bd2f9299c999475acc49ea524cc8cac499a473d4be8a32cab26c256a2b52a29ea16630f2665592652c4dd1d514c94b4cd0e0c63da648ba4c52e5e98a6687a789521c4385d97a668abb)
(k 7 9 0x4ac659570f20a4cd5618532204a5a56999849943aec30a0621d0a4952b126b5a9ea3c3cce2f48710e3fa65769b13d958cf19e6f27a67a9d022ac8729d4243c8d90d14e7322e45d273995956712563789b3e99d62af))))))
(br 119
(br 149
(br 107
(k 7 9 0x12915652c5479953879413c6222976d8bcf4498970ce3c4de935d888a2ef153cbc408cb499565293d1335551c78d0623211322ec9f29cde2649fa38a72ec9f0fa8baad0251d150cba9cf54a2ac559769915e2657653a049894790ae48bbc52705)
(k 7 10 0x4f60a485058e8ab1da7327a99a5c38a0a90aecf198a94a289d99e424760a45c589e3459eabc4a6628ea1e29cb5888bb12625ca7a4ccf210815dc760a297294f62eb90812acb94a93217278ac4a52522ed729929690a84ce4f48aa234b415e652c8ec151ec3))
(br 158
(k 7 11 0x4542bd3e2e4af79c8c2e53b94857bcc8f22ccb91c3c879055d85dcecf357867296f3618ab32cf320a90aed7209d4857642ced4b26655a96f313e102bb3047952b2daf17099aec43996b1264ab0bb4c956a58aa22ff)
(br 68
(k 6 10 0xa397725177212361861f3125286878a54b14164a2ee42af25290882bcc82c3e62b91290b93c667491e627d97378bb5c524a5a5f418a92f8d92f888d7177254c642ff)
(k 7 11 0x4cc4752a3cd4a1ff4b4ed3f23090a557615e9514a8779a3b1b09535cb9a5a7699c5c3fd1d3c92f869391ae8e9e5219b8c311b98a94918f38d9334a62e87050bb6363fcd72e476916a59bc8505b09944a5212431d0f32ee3687cc5726194b4cd0f6b91b2374b26627e8f217f9dc86a2a4a499c551d7f89f22af3476464c4cb41498ac61e52c35e5ebb32c48502ed0b9a5ca62f4f))))
(br 107
(br 149
(k 7 11 0x27c5799c2be94a77154a93b4467a29461926b9115a7a9e0a8f1698a90d1564fc7696294529730d4467a0aba5c74618a7a054f158281f526af2a24650daba9e5ef30b94997653853bccfe2553d4153e1e73d4155e17221c9ebb2c6a7040d4526af97c5ca0a622e4ed29c539728f15652b2e7a26c2055e5ca4c2e4de2e50ebb2522061aa7979531022bca749ca49eae60b0f)
(br 139
(k 6 10 0xa594c14d4a4e9734f14a4c92f50a6c608a55094b0baa15ccf42e4f19da6626eaf53cce4f5374cde610a49abc429e29b29e2e512bb9793b4cd971913752de6205961729314138a965f0d)
(k 7 10 0x78c544ed4e2755f190933c55e2954f0d0999ba1a26c9f4344b93e55977199d91127b2599bfc8ea324f54b26e4a14f210b9a789f23d4f191324f54a4f8ff4dc96761215ea2c99276a70a59ea32264a9a52a14dc966f030cb9983b50e554bb3b97a1a14a5594f3b4ce630f)))
(br 134
(br 149
(k 7 11 0x5114e93053a1c97bcd262ec972cca721ecb8ba9445d4a1266f126a70a19ec5e8aaf16a28842a9ca8ad5260f79d94ba7d462eb90a21fe2e07f24cef4b8d8af1627f798879449347b0c29cde10e52a9d1b16253bcccb3f9511452e54eb10a529840a9de73d578a5a7aa53dd1eeb)
(k 7 13 0x4bd1748c47c3c2c498a54b9918f7978b98bbcc2944dbce5e26cbb14af391897bccbb8d8579724651752cec4f88b1029b7992f5dc8e9ea71762ee5e276a52e62e04a9734f3da5ebb91813197aeeb72387acc3da721628b0f242a9c27c7f4d91e22c30ced4ea509b8b96a11b27a154eb907f33d3633d4e2d4a747bade73712343c2ec971853e8da1e284b143e2f3b5290f5c8f3758a5177252765dad5fecb))
(br 140
(br 101
(k 7 12 0x9b0c791a2e24679a2e8131cdea52468b84d92f231824acb3a8a431737ae48d8a5172529d72b7b8a72e4a579a3c142bd29c8daecb14d89b94f4deb2b7c8c4098f1746d4a9f16214779cc431d633b5288f24c9dc5d730f13b5284fa8e5dced37928ab2949f2c44ed4a50aeddaff)
(br 149
(br 71
(k 6 8 0x2bcc3186512b6a3a667d246eb0a59d85cd46628e89375cbc53d022e4eb60c145287326e3a53d72295d6f7)
(br 87
(k 6 9 0x1453c499a9eb91269b10e4ea9c25ea3c94c3bfa6e20435bc43eae69e670fa538f12c4a62c49b162a77986f2827d29e5e85)
(k 7 12 0xeb8da9c5991d043d450ab953cbc5389b29ca60ce9b162c30c12c68aa986778a94429e619de25dae69e29458a6cb329c529365456652449d454eb9979bcad94e7b833a6c5da8a8329d4a20ca7618871bcb117653cbc54e8af75cc3c17695132a71517bc753629c5999c53b054a9f)))
(br 155
(k 7 11 0xff4ec7f8a75790315eff41853cecaf3fc264612052a7b9629b4fd1c978a723c9b10b3314e4795667badef1d13b539033dd3626ca7978265629b1322e4eb2ea9d9e11641a947ba6d3e116a520653a66b90f753bad1ef3)
(br 89
(k 6 12 0x53c264ad84cae69e7b5dc8c1e240abcb92969e56c254b95dd3e4653c67976678b81ed2abb7f88f2c61f3b04cbfc4cae5761515caec76c3c14576ff9d88ed6dd72f)
(k 7 12 0x10ccf2ec8e99e5dc5d0f23a4f977232763d91f03162948af408a52bd1e15e812853a45d2f7890f2770309d9ec5d72f30a3a5ef32ee3608598a765d8788791f331732f7b83aa3caf919334ec5c9e32f24613f23aca2e530874085dc5e527889b10ebb04f43a157222e30eb281284851769914a1ad72c14ebcc9da3e9ea7)))))
(k 6 9 0x1e68f17252d7c10f1b5296f4da7c1828f31d051ef175292b06f2ed4a49c5d734f0bb0c29ea7e762ee468ea36ff))))))
(br 96
(br 118
(br 122
(k 6 9 0x1213fc10f3795856e8aef93c44284ea4e5214f92121e571b11e53ca99568dcae42025a06568da9c43ace5f0f1324453e29c93a7e6e27dfe2431d24f11558a7256ab11d9ba8ea295b9aa7e3713)
(br 137
(br 149
(k 6 9 0x23c478b34b8cf5389ad15567d1e246d2e1d51e1e28da5c961e3174f88f1fd56a51219b92fa289f8d9375144fc6d0227d270b6a947929495111964fc6d562668f156539fc3fa6692a7de287)
(k 7 9 0x25e4066f4514e55ca44b9374fc8497cd427dfea2887a1e5227c8f8e8a29ff354765e23cab1037f95678a7e4b4f092aacf14f8554be1e29cab7585494f453c481a8a90a1eab3e89723c47a7c1eccb4fcdc87aad4b3d))
(k 5 7 0x8ba36a53ac48636ff1217f90f75c0490a22879feef)))
(br 142
(br 137
(br 79
(k 6 9 0x21481538815a8851c4752066618e5ace453c6c46eb22a6a256d379ccccd2f52329b9fed70c253916638c746e0a31e2ea5)
(k 7 12 0x2d51e27a259f52eb318e8789729cfe17281444630b940a234b07d8cb1d1e15259a3c358f6977fa64829324588b242998fe990be3fc5d2e07f35a65052544b8ff1711e4153a8b5386b0be8b23d8ea50ea4c88dae52e46c8f2654ecf0979a90240c8b31d4a29e1e266977f83ecd43ec459e1972b2726596af5117073f9393fca292b998fe7583ec44815ad2c2d5724ccb5889fe852564590f3acb559cd51eab))
(br 131
(k 7 10 0x4fd4b4f4b524a8b96a24c8ba94ff4a84e94a7f2d60b1b20a9e840a2cab4169f0f20a529562e41be7e733fd320ff33e9681a4c3fe96ab5a8a5cdd3d14b9ea9449b5e2e2ac25d3245aec1ddfe2d48b2f89d2e4de9333c5c9570306f4cc8e9f21)
(br 107
(k 7 10 0x75a1e82a9422d4a25552930fe2067fd3d2b908ff4ae66971265090343c95c8572242997f87f9ed2f4eaec274818b9034ae0a25e82a75e64bc87c1495c85323cd0317247cad26a70f38a88191595a760a3fe429f)
(br 122
(k 6 10 0x7fa568f2cc1e6b0cce2a87cf431c8acad1e18e45a94b5658eb598f346c8dc3d4f2f0ffa784c93ecb29e6e46e572121e5390f46d96151798a79cc3e9e16a99c6e5705)
(br 140
(k 7 11 0x25e9bacccb4c956f720624ccf4a90f979034ce0a14516e56102a75d88f25d969910f4293347aadeeb913e9b905156f71ef37478515e647bdd0f5392b4cc7ba5f0f65a942673747899a4c4590547a959623c4ddee97a656621f3d41447bdd4eeb)
(k 6 10 0xff3ac4c956529fef71fe3fd96246f70ff7bb2c2ac4f94b55bfdee156f73cdd7373b82adeea7246157337bb2c7b996ffa78cf11f4b41429cde1bc992ad1e67bdc55cde67c843dd0547bae5701))))))
(br 158
(br 122
(k 7 11 0x459339c8ef33e566b8995dc1c264a70fe779f60e14eef27e471112719f21a38a7264cf2ae560eb53cdc9d2ae721b5214fc4c598a94e4855154e478b312fb7a9cbb4e8499bc5da9c65976995c89ccac8b26454a4e9c9f5570f1e6be84088179a9c95a1eb31e6ab3e92f1e6650ef43d3232d0e43d56799f54a14f37087cbd4e810d71fd0f97a744cc97a567f1030f53bccbb15)
(br 107
(br 92
(k 6 8 0x10f24287a4c3fa6610e7d20e65a66429708730a2e45d0f3790310f0f103aba0e4ec8532bb15d2ed033686b25ebb4c887cad26a7)
(k 7 12 0x1522ed3a6f21e9916224e9ca6692c4c276671545d3e152539743c4ba9f12a29cf142ac458a34835919645d0f588f345c9b8cb3cde2b10d665a654e7d24221d1e0f645a7c45eba9c836a3cf3819178aa9e6e2428ca6497a264be1e83a1c83c5c8cbcc4191e43ceb53c153aa5))
(br 117
(k 5 6 0x29c97b2e1e21ecb29de71908f5988b8fb3955887d5c67ce54f13)
(br 92
(k 7 10 0x90c5c539964eccb4192f2cccb5d94f2cccb878cb0bba7a76a779c648b85d95757156cb156f387bbc398f12590f558f343d9629c9914e875d843c3c24e1ecb04ba34c65592643d0ebba7c1c9784cacca7a387f0fe6786b77a5c32cab3e94b4ca3c97a467ba9e5629ccb2ae1f13)
(br 82
(k 7 10 0x1151033ccb9c3d4e45d0f65c645d8bb87bbc0fa27666f313e5d8f355c5d050ab79c3ddf270ef3e93e5387d0ea4fd2d1e4ac4bc8b87a56a70f69f4e87510622a8f95a9c9c8b64594e9f9b88b91e3fce49da829ac3d5713)
(k 7 9 0x4448a9e32b22291ce45391655c3c53a764e5078b88b32e5e1d50f27e464e452ee24cebe9f88d1449d3311f579585d9c89993a2368b250fe99ce449478c1657574fd644799e5892f3bc24a3c47c3d6620478ac499538cb13345c3f966233913940c3d567d))))))
(br 78
(br 122
(br 130
(k 5 7 0x9ccac4be6a9cc4c95a7e4cc89d064f191de87a5e95a0f211325a827e6a9cd6c9ccad4f1b)
(k 7 11 0x95c543bcc25a92b2ecf353c6c4ae228d8f335c8f8ad2c8790f4ae228c8ef21ea735c834ac31d4a6b1de6b96643c95bcd4e5d8acbc1066bcdcf635c16b15b6cae5e4ae361f4a50fa872644aea221c9980db60f2119e438ab3f8cf21c52d1c52ce50633c992ac8a9519aa1e1e41c2ea66022729a9ec439325a8428adcd50e5b10e4b53c6d3f13))
(br 146
(k 7 10 0x46cff3acd72264f8599ec7f9d68f8085cacd760daa508752a7daf190a72e453c4c59bac4854ed79787b8f780ae44393f1320aeb22a27e2682b5d1e49ceb10e4fc4e372b08789a0253c873fd7621daf07)
(br 130
(k 6 9 0x10f0ef2721e485734f2529aa73132266b93552941237355cac22e6032b10f10f01898bb6bc1c46eb21e759759ae24c47899d0475d74de995c933266a7cd427e264bceb6bd754b19)
(k 7 10 0x11143c90c04878eb809af2b11b53880a1d6a09f3da1d2fa79394bc558b54f84b18c3eaad4f1b95c4c759ae3fc53bae8a07b89b3c7fa26ab3e87d21e79b3d722acf352c648d9762edfe21c4cd0ebb6b84b18c53a1ccf21e404d6ab89c1c202ff779376b87b21e6bcbd1b898294879788727e371325e79b5e561f4ff35c43a7644e3679a963315))))
(br 70
(br 146
(k 7 11 0xff1d67fb2c4853e27d4aef35c778b93fd960b665a7e2627dae20b2748c9da66ff173170ff1fe78a953f1329d3c45d1b6589f405fe1fecb7589f6b9dc8988ab5d1377a362068dae4eb0a54784b1f4a555c4c88a2681a2ad7b6caca39762ee9e272ab8981ad0ebb7f87faedaf07)
(k 7 11 0x87bbc87a430125e27c1f51eab07d0fa8f5593eb59585594a2acfb39a7c4c89a1e9088735cff1571399819c5f1ad5713156ff5ac1c43d666b8a7c85721d72195a0e16b350d252ce6270509997680bfdde53d010f399a2eb6cadae0ab564a512e559f6734f2b26b8ab528b32acfa10eb5b6cae2715))
(br 62
(br 174
(k 7 10 0x1011fe759af1920210e6795739a7a33130c7406261e6a56bc545895632c75a9cb135d260eb539666f29e759ae932026bbfd32196559173bc43c4d8f4f28e6bc654b251d648d2f25ef38aa364bc67d1d0114a29e93cd55667ce626f5)
(k 7 10 0x91c043de1f2b10e90a9e7f8a52c487485af0714e4792e5288dd6cf74394f2b67bcad5629d9f131fe256a76b897a2c972944be9e872ac9592fa7b3e27150d7226cf5387fa3d563acff35d2646c759af4b4e5154c88184b89d3c3bd572b41d4b25))
(k 7 10 0x9ba2f0126b131ff25117486024be2613eff162d72e41166789a2ea592d3c4f9fe2a4a12aca7758b1155ae29cab5c892a1cab45cf32266b8d747c154b191273cd2f8c9271564fc8453cbe2620a9f2d428e97a7f1982a9e36f5)))))))
(br 101
(br 120
(br 92
(k 6 10 0x89a42bd11b8290744d119e9f482824cab6b9770744c548d74bc467b331365587d4987f0fe7d1bd1b25)
(br 107
(k 7 10 0x8d10d4565644666454454fe9f9184e6561bc21e62859ea3626a727a3ce1a1f49ec4d3ea90ef958a78984fc4d0799aac8a89f2ae7a5b64a11346a1b595382153f137680fe9b92c1d130ed90a6711077ccd0a8889327c9b92c54fab1)
(br 117
(k 5 7 0x2c65f190a77983b4ff5f95c34338a913945ac4a73ac4cff)
(k 7 13 0x4aebe3ccbb97c3479977070a7378b110e3ea9c76aacfe136b12563e87f76aacce28a7f1625ece495a1c589527d3a8ed1169292b225da7f15f1633d3f8abc8ced42a9c768ed3f8af9fc852a54e9b0a95384167ab13f91b0abcace3054941c60a9ece49ec466618c752f505a39f53f1308da269f3e8b11565083f926a39b4ada8e7d58a7c5089b21d1abb9282ee371907f4fc4ddaff))))
(br 90
(br 142
(k 7 10 0x9c87bbad0a5da9c10af748536b910f3990a43d215c9211022ec1490a55521525d2542ec8542931ee4a9264791143c88bdd215c8779acf727290a4c9520a898b0a56b97ba3d02ab07f1dc937f83fc850f0fe47c6c97937a5bfce61666f1dc7a8e68f758499fc8f2270f0fe0c30147bdc1dc6f5988da567349977215c8879dc89a0a1d5ee8f131878932ee423fdee6f126484f7809fd3699)
(br 118
(k 5 7 0x2968083fc6d3713236ff1322045da6636f522686a02eb)
(br 134
(k 6 8 0x2548f12b7ba1eb90f743d1e8110f5c90f7a9fe3fc4e60b0f75a4c7a9d643c4d93154656f75ca34959fe22c95a4c877587f3fc9c939a2c3d36b1)
(br 70
(k 7 12 0x2ec7bc0482c3c23d4e11e3fce5115592b4050e23cc74dc4c879762c60246e4a4062aff21e4c51e92891a268f3fc9cc3e02eb2362551387a22908266025dc860a404808ff5dc864ab910f98a228a93912b8a889a0673012720d63fc04378febb4cc86daf5)
(k 6 9 0x3d4899018a9ea851d67f95626d632523646d13a2a422c62a156b90ff8aac64a0a7899d6b19c89b2029326280a14415ea26c40aae27390ff58c96ba7d)))))
(br 84
(br 94
(br 153
(k 5 9 0x8b03aa945d2f8c70d72eae4de77a5c31d4a6b91318e8dc15ea9f1055c90f415ea6ba268f)
(k 7 12 0x2149f25c87a3c3792e46d3e3fd1346c9ec3d1e9904b91f234be2a27e3625697c54a0c6eb64308f899298791313da3c3c47bfc4bcff8aa425161f6b4c91b047cbe7b0f4846b90f5288fa3c4e821d690a5c87a6e2e5725e7fa360df2f1314d9eb058786bca51b3fe42bb07fc365e23c86c3e5644cff4153d90842a6c9722c87a3e3af7))
(br 134
(k 7 9 0xf713e8510fa2a2a7110a3a8f74ad0552ce4799ee7593d10b3b27b2f1ea9dce452d061e8b06f4d95625c9c9761c5ee6f528eb21e3ace26f49863a1e9b35d3f17236758eb35cf58790f14587bac87b5d624144e61e9b35d3ea7)
(br 142
(k 7 12 0x13322c12a88a3e667bbcc1f49b23d8f0512e2e4c737c5c8b88792b3ea3e66ab053ca499bcc408eb38c5c8bc84ba484538de714a9510e3392365d82a4c4ec6bc5cba23688a733322aa2a36a7898c746e0a9f26288883d45314652a237514e45461f3d446263bc9f1bc77254528fa3992f6b93c35ca36990821e999d68f266c73fea3197b9291338ca26c720e90c6e0a99)
(br 158
(k 7 11 0x4fc850f26e43d1ea521e27d0f4cbfc90837a4e1eb9024d1f2f87bac25298cbe1e8a840ac33b4a45293e54d265c89f40c5c408e63ba6642d710a2ac8f27c5c9be663d4d7538759ae812acb98b855b5c6ba9c20d4a2ad72485af17889b48b9397b9314bc4ca5e3cd1445d5739266a2c461e1eb6122627dae559feb11ea2adaf118a9170d753ac4418973fdae991aeab0d79b9567fa7e427d)
(k 6 10 0x79c5489c144049a8b999a5f194c4f5378d744cf553a148990144e723de428286bcac27d631314f9aa57018a82664282bd44ce428b84cc84b191c04828b1429322ac27e4280bd48da03059cc4eba7d)))))
(br 138
(br 88
(k 6 10 0x63c944fa1f0d18e978de1f497a6cfe1f61e26a8729463a367d4fc4c4665e2bb294361eeb10f27d014c82147f9da8e9f92bfc1fe6d9294e3e89308786a947f8ff559f4f212f86d644f9fe559f50ad7)
(br 80
(k 7 9 0xa5132ff35c4f825a34937589f07f9b91e8d6b88b1e66d27a869e54aa726a6b89dc95fe1e46d5284d9fe858eaac458eb35c15d16a53fe4a43d1315647b5ceb132ff3c87f136571cc52aac8e9d60fe9b10f4f89b1c92bfcc2bd)
(k 7 10 0x92bfc4787d11b30bd58e7faf44b8975e8ff4facc3887598e8745c7f88793f4163af4c2a505290ad78b899a22d73fc63a94c214a7f98427d0f3be7292c85113eaac3d67a5e85ed4c7fa360214a831417abcc43dea7faec23cab3fd1b013c879a942cdd64ed377f8b37aa347589f7f9ea31c9752af446cc723dd6778513adea2acff80c74c299)))
(br 144
(br 54
(k 7 9 0x12529c4ae4b013b4538809cd625c8733fcab2e64b5d1fe404d74d87f404d75591b3fd3f4b28a8d8d71c44f9af11558809bc711568bc45729714a45dae14a81a283b662a53d636237253b5fe495171258ba9572bb)
(k 7 12 0x21e6baac992c44d92e1dd330109b588899eb3929ea39af25528d7405335d1293de564e61e26c7f92eb329c7a9feab808a529ef53fd7617725404ff21e80c4eba8d0d789a2e22e89ce4bb35e9e1af17778a745c991d66bca49caae1e35cbb7fcf41bd4a419762adae31cab878ab2652524abb7faf40ef5da94eb26e94956d78b8a72ad4f899012edfeed))
(k 6 10 0x3b4bd0eb22f13096f71eef3538d73dc8b94f1355a0475a0e878c71bc81898ed80a6455886c4d0e6b88d75a84978fe4f863a7cfa6b93d3b44990f53c35d6b1))))))
(br 121
(br 120
(br 131
(k 7 10 0x8babc9ea9c4d4a5c95315c837cfd8630d256b9b492a2e4d88babdae7f13d4157241456542539254653b3d61855cf5af3314e3c9521333ca354a0fa8b92b53a4a7157833d3643ac5862ec9b2c4950675d90d5490a2ac9b0bebb36a1d7345)
(br 107
(k 7 11 0x8ba23250ae9069e4bd361d64ecbe32296a886ba78b1b6a34a8ab2b6a76571514f050b18c86194f2b0ab0feb13ec962a0feabcac1fd625ccce233d24a53823d875b24c579627f29e9e93d9ca9e5614e6d978589fceb25697c562f0d)
(k 7 12 0x4de8a1727da7c949b9742e94f9a893a674f92a742bcc395af4818eb2154e0a742ae66f3d1451ae462ecf78b92f2b64bc851262e1374591d3d4e3ad1714a4f5d68b1360f7a2a6d1b5c9194f5d6a711e2c4fec39b94529c3793e3f9254794553a9423c299c4a7a2abc3799e28a835791e0db510f72c48742d154eb911e27f5967a8a564b13fb0c2c4fe30d9e5051726d5e30d1e55c2c6735f53bae570d)))
(br 138
(br 119
(br 122
(k 6 8 0x24699d850115741252a09334aeb28709d2ad322823cabc91a6695a9c93aad033d0a916a45a858e22cb5504b19fd4f2f)
(k 7 11 0x4cec21b4c72764aa48812c67a25e82cac40a233d8ea941e5275887b16253a785ad85595251226681156b19e8b527a82c748089ea9cacad5022ac5b08d3e94e7158d1656af27a05a9ad0e3fd2e2e2254913a55d3c58cf64e2ac94914872969e8b516a3f976b2a2a7656c32562534f4f488a532b3691728e9fcacfe16c8eca4586569ea7666d7))
(br 107
(k 7 10 0xa712aaf08d5397a790b64ac7d75aa497a324649b929274ce024ac8ba567f11612a7195ccc53849a54959755eebb0a7445cf54951a2849d0a1959ea8d539193d4c354963290eb93853a4a38a526d9588f06795a541c4539fa1c3eac4479ae66ab07114e810feb195852e567f256a5bae2e5665f0d)
(br 149
(k 7 11 0x19ec31ea9f0fe1c45d40875a14759ea5d4e94556517162c386abc33caf4e94f494c3142858691d53c9d4342c5ef458092f7aa6c5e85abacc38689b3ac5590e2052a82abc5089928479a5a0ac3808409428326671405ea8f28a758ab20a7bc74a7a74ac9ef45808a7b0c4e53dafbac1742e9694650a871c50258d161a1433d03f96a81a8cbdeaa7)
(k 6 9 0x48d2f43c61c348ba47012469793b0da4ea7b453ae3208191cf44dcbdea30d3d081a2a74619338ec044ed4a61c34475239e88b97bd69ea7))))
(br 90
(k 7 15 0x14e29e5627ea2bdd3725414a59d63adee1ef4f5383ae6e4e8f34b414f720a7ba9e5613fa793f95a6ef74dc745c858ce48096345758b9a793f27c8d92a979117ba15362972b1423acb9a0a224dea31b43c5145cd4656f747c342564366f118d888a032ba5a5e236a74ae0af509d434b130c4052a2065eb9a29ea2a32f40e3b072468e91d222f58d90112b23e6a2848992a744066a92a0b5d25e82c764eef)
(br 84
(br 134
(k 6 9 0x136c31620b19bd442c68b5b36a9c8d8a8b5e2e22e93162a295f9ca9c254b1a2986cf95bac4292f2c68a29d05a894f04dcbcb153d6e730f139879394ed2f53a6e14e6d3ae56f7)
(k 7 12 0x1075148092f10fa7a6ef78cd74446325150f8394b3de029d0992f499a3693d763305087a3288a750e2373982bd40cf3b9ae47c0430e0295a583bd079cab699d8487a73312326b8eb95a0f519784069e83d4498ce60a26c95d4423e6e1d72ba8c05ef1d))
(br 78
(br 168
(k 7 12 0x4347aa3b01046d2b61c45ea1750f1864ac4291f3753c6e1a870538d687c760e206327acbc8b8ab3d4a53582ea958620ec335d3210357a0c8ca6c3f9365798687c1c5595ed720e4ee327a83fa1f1d35d19819d6a740887a228710d465d6819ad733d08dbd47a9c4995388cc9dae4760f05)
(br 156
(k 7 11 0x1ef0d21ef522e35907434f27b92530ca7828d721e82bd6827127a7a93d4344cd0ef544c44838873de1a7a8a714e6b3dd1a21ef520e27aa73be2f613c92b35d073bc95a9e0a8120a7bc0421d5e4953d43d866b89989b8b94e619e46b3de3a116c743deaa1)
(k 7 10 0x83a4aa09c429cc3439ef1105d43853a348f7bc04838e208f7b9277acdd078888c8a71be3a14f3788bde02990bb4d90f3ac8ba56f753853c35117a9de21488aec3cc0e0e41c579769b20c3dceb39a064c91142a9e3209227e329515e539e44dd2b53bde0281)))
(k 7 10 0x3cabc23cef1033d3c90e405eeab1d621ef597880badee3d4f710f45cab988f535e233d4ca9c7a90722287bd67a29eada6f2f26f3d3de3a3dcc729eadc3c4ad4eeb86a848ba0e43c4466ed71ae61c1e7a35c53bac50b0e1ab1))))))
(br 131
(br 120
(br 107
(k 6 9 0x87484478ba4650a9d1562c68e15f47157314691721c99aad3b2524a9092546913227254ec149992a30c99aae262c47d92882a4cc31867b2ec99a42ab5ccf452cda49438c5cff0d)
(br 93
(k 6 10 0x1fe5cccc578ce49c94172929df339ea0a2753d90b0c5c95e7f9173fd3a29c43ae499bfc28aaf3be564466621cbd91b0e7a2bc43ae4a2b0e1a71)
(k 7 11 0x8b9564697aaf21a828afa2b0c25dde378fe1572557c4c3bd0e1f4a7578a2cf5862bc3e9fc3f85d43c96268511a11a4cd87139e88d0af929873d398a515628b2557a342ae26153a2c955e2c4ab61cf461af672671fe29d5e28ea91b58627313153453e8af24626ca789cad7209722c8fa38a991b0c7d2e57a0c321c8f117579867195d161a75)))
(br 144
(br 76
(br 78
(k 6 9 0x7f9ec4c4b9561de7349bd4498b345956294c335c745392614a93459570f24a8e87330c5d1ac87a2c04498d63d8a5458ff55b5c18c7b5c8a50d6c323a73538a2a9c809ad0ebb)
(br 90
(k 5 8 0x1233fc919febb1de1fcab808ab7f893126ab2ed7222c931267761888a8e7f1bc3bbfd371d)
(k 7 12 0xf53fc559f430cce6b976bd1fe619ea528a51ed2b1fe9b1feab3389b2ae1e3fcab6b92921e3fd1491bfd773d14a46d4e1ccff598c327aa51cd760ef1fe7aa5077a5bfd563fc539cd030409ff6b3faed371d04dd55455e87b26cab0d7458d719d365d974459365daf67a2ac3d96645d1ccf2ec6b8c31ccee93176a71fe24cde67a6e3aa9)))
(br 56
(br 78
(k 7 11 0x14a6795713156f515667a0ac31ea1868b2ae7b0f1ea82c0433d1622c9314aab8b893126af1166f25d861866b22c4b2ad4f1d20a4b97a619174152624b3355b5c55846a9e8a2e4a52f64a28aa514a46926b918655bd4ff9e8d7156a7057caec2c30afa5c5e3abb)
(k 7 12 0x24a7aa341265d234a595956294ff5dcf4499571d1665787f1af3355857c6cab3fd455daf44ba965d8ab2ed7a24c818af4b99c55c3c7a86195ea1a284690f175c9337faee7a6d067a2d7a24c7b1867aa2c33e5687aac948a7246c3a29febb9e8a72ac46d8655a5c30d7667a2c9c94b14f1b20b2b2ea4e3aa9))
(k 7 13 0x17680ad4549f42ae6a82a4a3fcc329443ae5053d45cc95763d505495ae9d1425c8c3548a5274948c33aaa4ab9c8a5aacb96b87a9fe5cccd773d11330e7230d764a4b96b93346cb98285da7480a84b928e998bb9190137aa5ea156792029d92af4548778bebb33d160c233cbaa10b9255378da262ee46a914246d23b0877a867279618b912a4d89b49aa41d52667a856b1d)))
(br 90
(k 7 14 0x237351478da1f4510181c9421d02588cf89ce426e627f81568587d4539899319291120487ac4a5a2701a29457a84968f4b2ec266630f24a4068b0315e899eb39b6a348089490e82c051e1019cbd480d15329d10a9c9511fcef5d88dce49196297a161f0d08b8988bd44cf137b0a62a8a542a6a3131394fea3058d8a2c04679452bc9b94cbc4a68e13b01a29659cc4e071d)
(br 84
(br 135
(k 7 11 0x9b10f1113d44d164f66619e8b3790d589c49e86f26e3a990f54c67a246c3869234bc4d917138ea147aa3a48d2b53d339e9623d5314760a13d94a2c9b26aab141ada8f1b89ce45049b1f4c3266560994d9772312948d872b4ce7a29c8b10ebb282b5a6e5e0c71b26aab14e8b13233a6e2745)
(k 6 10 0x6d2262ecdb3d11e23ccf4ac7429d299e8718e88c8c394a573d2271d3391314f89c76022bd77452724e57a2a29cc34ea2a3134163a23a15f5186a549989921aa7a2a1c3d51da8c15771b))
(br 78
(br 156
(k 6 10 0xd744c88a03450a18e8a1929fc1fd423d4c344c899c489a64b25dc6ca091d44d41265021ea878885dcbd131568da83053889350935416030f)
(br 168
(k 7 10 0x4354b44c3890a8b881619331d10a1868bc74e24c89982aec80845c9930d72bb22e4cb5e7a30ca72e489a649ea275722e35d327f8ec0c24cc326d7222cab27b0325ebb3886f19e43956a711340a2c48d2b9e96f89b0d0a2e48b2ac4154543aed330f)
(k 6 12 0x1e4a157a9689a149940c50853a04a127a92c46071d1860af53986812850a1e4e24bd32bb0ab11ec34a94f174378fe9989c042572f44d0a4bc7925e712657621e2244e030f)))
(k 6 8 0x44d1d18657963451631b17b33113558995391321d421571335d627f26648d334395b29e5e35c9ea1ac358853d1453a2c40a6ca3c6c9aaae270f))))))
(br 136
(br 76
(br 78
(k 7 10 0x25f1d0a74dc7b23def4500f647cde8b1d7bc04929218e9213fe7aef0b325683978a72968dbbc47a5e9ecad0e13f372372b90bd495939515ea2728307b3ea7e7a4aca89454e6e64cd51515219e9949cbd4a2c663b13)
(br 90
(k 6 7 0x2629b22aef44c97a26f50f59b92f95861cac35cbdde23c61cac27e72f511e3fa6e271d1494044f9214dcdc43bbdea08f4fa028726e26ed)
(k 7 13 0xce5d9ebd453a024bd3d77c746b9138e8d709f1fe6e4dd57266ab9f557139e897bb4a99573d27b137a829cef9ebd4539378093d77c762a8504b90e4f94e4793713242d721e485de48545899ae8c9f67a35c6b89ea8f6177c848d94b90a6713226f78e890b5c1450ef544c6b91b89c65daa9)))
(br 71
(br 67
(k 7 10 0x18e428d74ac8936c54216562e4da63bc44490f2a3015ca742da1e46d4e46d2b2266ba573d9992711335d372311355ccc9ca1e89c6c44e3693a6687caddaa9112093d1573014e893cac95a7c56e4e95c061a4cc7a9df1b44c9ccaddab5)
(k 7 11 0xf54ad5e6b98c7896a751ea4db3c6b94a1daf109b2e63ab53a8b567877889266ab6bc54619fe2e5aef19e9ac3a99e13d3d6668d55863186cf4e8631dacf2ad520c69f1d49587b7ab3c2251a4ad3919e35c9deaab5a89f13329d3e14b95c94ed4698c2e51a539d49c8a7958ed11b3d99aade3130d2468f12d4ea16b136789ba66ff05cad66f270fa789525ac4d56f7))
(br 61
(br 137
(k 7 12 0x13e6ba84b915e50850b0d3355a142bc870facf4185599ef52a29ca253e3d6029d13652966494c31aeed57857942528fa4ec9455d4b4cd0eed4f8ed4cd3935d56f109f4053a48539273339e9398684fbc5da127a2a42ed1564050e2be9a97d3f337aaa44488d27d3626c87202ab13acf1364e54240a7deab5)
(k 6 11 0x4f4f740c4055248c80c0e4a2027f21ccf618f123aa29eaa97687aa46819acf72024fa1d6a9b25e4de062bc9f91acc2029d43454bb64e0ed909e27515b4fa028791821d52ed8dbbc9088778a06d7))
(br 141
(k 7 10 0x619375b11d5a8eeb910e6187545ccf139868ed7aa1d373713e8c939868ed1e25aa730d9584dab70d3d44adea8797962a70b54994e434ed438ed58bbc53853a7d3a29d39868ab27c679395593ea730c539364fad63a4745399e3190e2fa7ddb13)
(br 151
(k 6 10 0x631722ec5aa6ca235cb92bcc75f22644d5e29dae44d37171165a94e256af26c87a66d78ba4c579ae3a8af35e2eb11ea6b91335d164d87ac550f958d75da1c1e2af22a7892e5610f53bd51644d36cf)
(br 51
(k 6 9 0x4f666d724eef2963fd039e82adff3d206ed589ef371da35c6bbb5621569bce46b9eb153c67b2b27a7684dc75275a845cf48d13f3731c8e9174ce7aab9c81fe5627e673d15e4fbb5e313)
(k 7 9 0x81a9c7b96243d0eb3162d70af33d6243d0f2b1562ad5f1304d9d48697287ad8172ab9eb5e6622e4048793bbe9627a8697278a1c86a2a1ded778ac6562d433e023d53f4528af71566392786ce4558694f857a3495a7c9e8af27e56ab3883fa672b43bc62653)))))))
(br 141
(br 119
(k 7 11 0x1391422bcbd4e5e2548cf5a99ca0ac244e72435e2751525a92a142b508122b419caa6269f112959727f8ed7a8b92a4b504b7aa9c5caee5e4ec95d14b93fd622728916a538fa76cac76bd626852623b47fc944c6271d5a835903139c8aebd40e6b5aac744eeae2ee96ed908ff296f5272a0c4e2a99)
(br 137
(br 76
(k 6 9 0x679feab043bfd8e31d9e454852d4fe9b0fe3b59e18e1ea713a1da4d99d521db2b26d6a43d1d63a3c31d525a94e2829ca147f91a76ad45ea3a76aa5369f)
(br 66
(k 7 11 0x9b3d425e67b1d36285eb3914e30cc718ea17a931284c74dc74538549428f3188f26d8f0f1621f4b533d562d4ab57855abc558b95e9fc1fd8676b3d360c23e96a7698c474c23e8815a8793c55176aac5a8764d878bb556c347833ca6c321e22a789febe2853110f516792c8696a4dd9e87aad4f2b05496d0e2acfa4e49c9e250c9450ad4ed4d88c8b5285eb331da44936cf2f82bf154392c7a96c54a6d4e9f)
(k 6 10 0xb52a429553390c35295630d423b539788a0a727d156ed548c70816189ca05572b5a99c92a724e6a25084326de27511d139a09f4a723aa0a6aed5487d10e7aa044da856a9f)))
(k 7 13 0x21e5e58a144f89d4c89f43d0b1903acbd0af52327a93210e9f21b4b2724363b2f13e994d897bd44e61a7527d1f3709f438c33d69658855abc40a7c78b3c4f99e870b5578b93f8af7ad2c8b9da5acbd3621b313ac2be2e55830c9f22a4bafc350e2c48767d6421e628e9eb2f5390548482a74ed07f43c9f26c4da9e42f54c8454b543a7c2d61b4b0ed868a73b4a8ad5eb2f28278c151f2b)))
(br 146
(br 71
(br 120
(k 7 12 0x5586194b47b78fa27b232aca53b5d7132262aca724cadbae570d0af29626234a59c81daab46c4e56670a589913227478c875a84a508d898f786ae656830ab29e269f1264aceb538ed3fd562ac7f12b4f626eb509052571306d61c0d72d7)
(k 7 9 0x27c4f9c49592b75a84176060f28c9fe997bc0411a2ebad421c4a14053b392268684dc4c9f988759ee4fc3542474819ee9b1ee3de3b2b24e0d72b818959368d7bae43ad051d64dbde3a9980ad44ae4e7f9d66b875a0c9f35e821d74b123758b37fbde0244c4697b2b0da6392b75a0c5aa7c8c8c32b2eb958873dd370114a428aba59362f4fe10f5d75b5d4315))
(k 7 11 0x1d61ae75bb55663c5c55867a6d8f13113a2877bb556227474058e44c9dc0455b5c4daedff211d629477b0ceb399562cc9b3bc4d94a3ec4d8e1629b1d6b30b33bd0a9f1de5988d4dc0477aedff150d729c9f3fe0227ccf1aeff90889d047789f899af211ae5987fc84ef013d8959766bd04958ef3fcb95d9af2197a742e566778872e6261726f202ff4d9014e880acc779dc29e9b86f3fe8af780a6e3ab5))
(br 137
(k 7 11 0xf52cc75cdc8131c3d6722e443cc752c145c94a2cdd71da8a742cd164747ace4f610e37acc8f758476a219ec7ae931a2c3d36a908f06b5c9d66f21d663b4989431d4dad429c3789d409fe870fe879d6a5a888343ceba087d5888cbad8e43c7f31c31d0a3f964a09425899d3715)
(k 7 12 0x2570f166eb04dd463a9392b878aabb49bc75d6a917a29d3a4dc4d966ff76c844ed4a2edfe275d7151217f8b319c838a8a71d6b32b6484b922b4595a6e1ef51d623a7a8bb162a0a629b9eaa49e9ea4752ba8a761e27453bd498a6e95c748ca6e4ae1e2edfeed90b5c829612d63a13776c5c4ae53059084aec31d0ce41a56f50f65dbfe2aef))))))))))
(br 120
(br 118
(br 101
(br 117
(k 6 8 0x4152112baf8958fc3457d1f86ab42563eb32321ff197e8c7809138284e6375f2be9dc7e1ab106921a8fce53647d6620286a44795691340448d2b3fc3542bd)
(br 127
(k 6 9 0x85a36828b18c9191568990a7c3f48c9b542568694f85da6c9f91af427cad8f84dc8e022c4ad8cb1c568bb4a90b47d134653e1539689f90c6522b3)
(k 7 10 0x18e5eab4b11195ea7c2acbd8fa020fdb1a431f8292b48c9593f1b86a6c908ad868ad48ca4912c116255c844acb134c353e0f2ad0ad27eaf235e885a7c2b6925244fc85127d11e4653e9159c4c23eab2c60a2acb19082ae431b0b191a270112e47d1344c153e2445395656cc458c8e1ad7)))
(br 96
(k 7 10 0x13920a9f20ac7222a913e63966ff0b37ea16eb0b375c04459564454e15652a9e060ad2fa5c55a3ca7548892b447c447f8ad47d5d66032d24a92262e22cabc2c892234913388aa6568708bd265654a953f13)
(br 126
(br 107
(k 6 9 0x9f1562adfe0f244aac44a7e372111b4f88fa255652519116296531566740ce42049f56cfd4a25ead0b6a0672a52328faadd717)
(k 7 11 0x45c67cdc8bacc33d36478952c566a52562f4cf17a67a6d3d91cc45eb0c2b62e59858cbe56eb2762f66e177231773b59bfc619d630e063ae1633e2f0113e63889598695e8890918ca545e9e444ab3051361e57a525194a8ad19c8f63867245673b5284f9564daf441936c713e48acdfe2db395241d4cf5390155a5419d2a56962c7121418955593748536bd0912252a4e46758acdd71f))
(br 86
(br 146
(k 6 9 0x11340c7bcdc40cc7488c740c81c4d124509fbfc82bad134489158acc0e3134fa0647d8e2c567490b19c849a44eb4494524448936b12ac9b98ea514a55bacf30d)
(br 136
(k 6 8 0x86b0c958a931ca58fc9c48c7f2461ad712242899a968945919055a4a253e2534528a91598a2a7d5313)
(br 141
(k 6 8 0x44c5ec644f8a98f92940e27051056b8eb47c4b93ed73892f4f4b114a2c5d7599b8488ab3ccc482bad4e11f5912275aa6270d)
(k 7 11 0x817b9629d95e23eb175c6505117828c30fe2ccbd8fbad630127630cd7079aca94eb9585288f75cacd79381e54b3b0fe1ec8f3cbae3e2cc4d9af310f7408f22a93b276f7aea8aa50775392b828299fc8f97d62eb8bc3440e264c51f0a938c4e0a8c8a50c32bc922bc45a94f22bcc354d14579314d986516267f0ac9e66244e828c88b11facaf45ea7f179ca445794a4db1e1b2f))))
(br 136
(k 7 10 0x56d371378693f33e56c30f78c867a0a8f958a58fc9c11e898182bc8f44c0e8e246a71fc245662ad528f9589722e55a248c912b312244843c8c26d0ea554a3c54a1a51e0615e89082a951248536a9a49ed3f130ada25231124891baccfc0a9a8a9444d6e3691a3c55913529ee1ad7)
(k 7 10 0x20282cd4828b389cac2cc8989c0c348f22449f44c344f9056b8bd2729f2a656819390bd9ca449f15e1e54e2ad3b54b5e1a12275c34244eb86cdc7fa1b1f44c44cc326289a4423d52588cf53bae1b2b0af2a42d8accfceb43ac42b73f2d93f47dd6ab86b5d0b1b))))))
(br 136
(br 97
(br 119
(k 7 10 0x4295a1acf73f25255c1c1ad22cf15a33eb72306b0af8290e7b4897607f44c1419d16b156d2cab81fd5aaba3a9620a91055cb512d70a13d8449fd16adadc4c92a5a274a99e8a5bd42e4a936cf50a116559fc52972559b44b4d682a451e0a7368893fc4cb10b25486d2da7a9fd1305569152944e54252bd5fb2b)
(br 84
(k 7 11 0x799dca70bb3b8bb53c1c1b50e90b5c267075d905568852b5ae5f2561768783887538876b90715aa710ed727883aecad1165db5cbf2f2264a4ab6bbfc2acbb838852b54eaf09eaa30d9585d19c9105d95bce0ecf)
(br 134
(k 7 12 0xad9e6770bb5cc1c9590a2055aa714e528a74bb5c102a75694541de629c4deb3512375b6b97c45d2e538bb43cbc2b47b3ce6e4ad139784deb33915af313d546b32b05315b1b1ec52bceb2d79f9fc3d9e62a32b1e75b83abc83907a88ab3cc48c16b68f0419b4214b35b10e58d465628b374ade6cf)
(k 6 8 0x83cbc83b3c1e6a56ba262ed3f33e0e44c2566b5799f0740c5c47a5623cff1728283fab5633f6b86d0bba2cbc9795e67ac467c860e08956a9457a5ea3c1e2703))))
(br 139
(k 7 12 0x79aac2ce3e77aec8fa6c9b9de296bb3cc54ab60eaf19e77c9c9687f86a5e41d1507f8aab426d524cd3f2d27e1fea30d5881fc9144ab4c1828ab9089f2ac50882d2513153049ca82a896da490d466b2a57eb5c95957919514145792e459362bc55e727f4cd572d8384fa744e53b0512b4b9564fcb58209b8392e599648908b5392e598b34dac43e9369f13627c8b44a946087f83aad5b13)
(br 83
(br 137
(k 7 11 0x32e5699c147a92b92a34959194f8a5244524d254a7dea40c4f89f65cae0a9d20a4960624a5977952ad12b59907818d72b43ece41f5168d0fab11ae3aae5de2cc3ab053e1d52310e3eac5533d15b2cca59c847a5eafd6656569530d)
(br 122
(k 7 11 0xb37ba34434fd359ee811265081aeaeef4853340ca43f50d43856a7d0d7bc644692b829ee3dd6641495a1dde4bca8cac419ae48d061a6910a0858693d21cda757788559ae42b60a3dd054f88a9831b06d9ecac95ccd0ea9)
(k 7 9 0x21d0323eb33bc4897648d1f79c348192342e1a2cc8d2b50d8392377abc48d2b3bd0e4543e8db3d10a65c35621de87197211258188586ac446d218f8afa8f6955e5705b682346d95c144ccfa469574ccdb3d206fd25646c469632b4b843bf46d5288791c36b2d7)))
(br 146
(k 7 11 0x1df231de7d166122b33eae4d70b13b8b1958b1568598ad32d629118e5992b77a95123de32256b35cc9c6392f4dc6bcfe06ff12b559072947b1820b32b2b512ab7789b11e52d4777aad163046088956a958e1234715f2b03ed251a5888952ab5662447d136691ee998ad2747da3c6499a7a486822444ad1aa5a48c752521a38658f62755b493ea253f13)
(br 153
(k 7 12 0xa5a4bfc4b53d58a42d70a582c4c5d95af5082bd55ac71fe1771f10f2b10e82b2dea484b16b897295218988723c3da5c3fe0e65a269589721dae47aac0c63dc14ab7f9454f53710f2b32dea4f5ae1d6269f549f432d077a852ab5211054fcae262430744dae8b)
(br 69
(k 6 11 0x3f8ad27cab25cc1295de2a5e6d710e4bd270ad77cae0a14777cad56f515a0fe815589b2447d589054b4ef20b4914b0d3485293e7512b4b4ff0524e49d213e95b57e5aab4482ad3f0b3dd5313)
(k 7 11 0x2c4691962fa24515628288990c7c4850595bd441522224fe1568990c4c83a3e49d2b47d5623e89a7c89c148711e3d5134faaece415130d2f52facc4f51313eb1558cb2268faaece2c427e7a8727a89a3f05113ada7a2b489112f58faacbe524489fa8912648ae4eaef087839de3fc79a56d725b13b385da1c89a3eab23e47e27052f895cb490cf4eaa9)))))))
(br 130
(br 146
(br 92
(k 7 12 0x8d2443d9d667a766a4c465c9c93a7e4ebad270d0eb3f556126eb33d075789b40c609d623d4b2b2d93f30460ccc659fc913f50e2ac9b3f458b2e4222e1748f959fe32e4e934ea544ad5e10d95a3d4a2948d4db1c0de8d6088319c914789527596404bb4ac95bf453a8eeb11a3da460eb3)
(br 68
(k 7 11 0x4c4182ef15b8db2d3eff13e434ef61ab43acba0da94a3662504fa1dec344ceb1034fbfcd2ab0ef32e4e32cc1898cb2b4608c165a7dfeb1071839e64fabc5da8e98a4e0da6f51c9189865a7cbb2b4910cb4f9765255a7d7f8ad2add6b312d798ef7e83d91e9d20f214588f1fe276771f15a478f6ef15b134f833ab475c1c7e9d648a3d66a5)
(br 60
(k 7 10 0x1073ad032624ce0eef15ac71fe899d6b30936b9fe3fd661e6ab1567711a9b2b6622ac910ee59a74ad75d24202eb4693a226b33acfa2b4b341c5995aeb4888d2b6633921a9098e41d660e6a794c9b10d31ca64dbcc4589b2358e59ab692a5)
(k 7 12 0x15a7d1623fcb33ad5a9114e27d5e598b33b8b34d9626909d3492d1c483a749f528679667d10641d16468d2a55888391aaf2b4b3166a51fa56ac41dd072290714a8f869a453966588b15696523391314695d1ae9d348952342b4b26d0ff7e9a56223457962fd0cf478f69d20eb30b236ab52329))))
(br 126
(br 143
(k 6 8 0xf34ce6214f4f22f3ba4a94294ab27e66ff12b0d29f3bd4e4ec52d262ed70a5598a548429576ef12b4b956bd998b353867156a7cb62eb9)
(k 7 11 0x8d82954e9527e2a8bcac9d93b819319985ccfca3cc4538ce99a965613e5dccc448295167961849102225265254a8b6bcae2a257158bbbc948459872912956cfd7a1fe61ccdde22aeb0898acc6562c449a9e910a73bd233914ab092b35eda1ae9ca94a7989e43aeaa2cd0ba78a59985894aeb45a2485a8e59e66b99086ba2496ae429cb975ab2a7ce62f07))
(br 96
(br 139
(k 6 10 0x12d11b3113a46ce4778bb2b60e41ca91331fd3e63ce626a51665383fce626eb15922680ce4fe75b5c2ce7224d390ff354e93347e5ab9)
(k 7 11 0x1d7070b93fc7c7aa5625675996a983907295de12f54bd441d52a51de54ae63e2e444eae8d9139ca7c56b1c7a97227cbb52bbcc3331ea8383be670735e2a3bca7a066387f31ddf394bc77a5e31e72a589a2c3d446deb35227290eb35e520818d926f554cf4da23e13f5995b5c2a636f513e3d5024e54b13256eb4e8f5126d72955aa7))
(br 86
(br 84
(k 7 11 0x3be767b3ea5c16c7b3ea3c16c7b3e8f537a6c2460e75a2c95a4e989e6113999f4a78da7c48891999163ae2e21a97a36f5256eb53a4c3d8ba7f877a272f13645c1cde3bc95c6c46d0d9e91b3bc1d26c3)
(br 68
(k 7 11 0x9104fcad964e49ca5f49899de7d21635d9679a3644ccb1d707598f506196a961a05b899f43f8daf5294529629177d048994a44c913d4a4a95df332262b72b11e3fc4e1a08ba4a1a8acbc99c1ddec3141959de4cc3e94b4183907988832ccd741c294fe27e6627e17133be724cc89bac47e6275cbc6bc6e9317)
(br 60
(br 156
(k 7 10 0xbd3e88d2f5220debd7aa5c3d6560f691938911bc7d8987d2462eb311a3e922226bd435eb0710d4687d22691226c35e89135c9b40cc40febd2349645cbd2e826e631729d02eb1ea95a0e2eb498986f29e1aa5)
(k 7 11 0x14a49c52c7c52cad0244c99cac7ac7d7a27f2b86d0441dde2bceb30d7b3d1174085d234a586889c1c458facb5ecc495a662671f7988d21aa5274f5978bd43637490915ea664bd074594e3bc83af58729))
(k 7 12 0x3ac35de7151ae599d69d0fe45ac425a973ae5e436369109320e6f116a586899986632948b95b8991345e0e6f5e86f04fa0c7f22e1aa5588529671322696a2d3312b35c27e1713528af26e0e31d665243fc4dd71740883b5ceb20e276267d266458b34ebd429e1a1d67f1be5614f0d45e0e17c7f20e6f898598f71377a44b33909b35d161b54e30d62166b12f533162117075ed3c83b0d2329))))
(br 101
(br 83
(k 5 8 0x2cd1a3d5310ff130f2eb40913226eb58ce43d4d73ae563acd7908f535ceb868eb27d5271)
(br 69
(k 5 9 0x12f0a92cdea6b9d72b1ea6b92f75a670716254c9c2c67313)
(k 7 14 0x162c727ceb13ef513ab91125989b5c824d73395889726c9f24c759c55217a4bdd6a90bd54ae6666f04d92ea92cc6397a1d5524b521408b331ec2ab11354a7e9e1667907f3bd5659a240908ff1f95a5d7a77966b91214d8c723e93a434f4cd563fd134faa4ba0c73bcf2ab20eb317a59ae425c8f5593ea9388b331c63a7c53d2e4d93e3aebb2146c27d7a598b31729763c4e727d)))
(br 121
(k 7 11 0x42d270691e43889b2eaa62b2b0891242e54a75ce4294eb458b92a5865d0a5565862829cbad4e7195c3414f15958b90ba29ce35b46e1ad706195e4d9533f8a835ceb45c565635ceb272a713fadb0e1b071525c827d234f3e8715382a49dd24e2a52e6671f)
(br 131
(br 56
(k 7 10 0x22d122c857a24b92a4eb2b1294e97a274bd0c33bcb5530124214f90a36da2bcb3126a99694130c5995e45d3d7a5048f861d6d1f95d661a91049a555e15f1723f0d55b5c3ad664088b908a714a752b6d714a85a461a116ab27448a957b39)
(k 7 11 0x8b30c9091699886cfd8649075c551b0a980cce6a2f44cd7680aa67e868bb2a4750d7448eb54a2e425d05caf642186b98684893b1377ce4868792e4899590d30d332484ce026bcd50d1d68d9862f4a999cacba4ac40bbc3391348af42e5d66b90b48c36728f))
(k 5 7 0x4fa1a81c4c435224cd3f1f21ad718617ac324852c4cf53aceb2b))))))))
(br 94
(br 126
(br 97
(k 7 13 0x11748c91c64486470129e979061fcee2e52f47cac2c652177330792ec7a923acce65f5b2f84391e90ce44e91e1166f23c872467948d6443ca4e24cc4d92250c844b8cf4593948ac6024ad0111e4da45730712f2532b8a850a1c0f35b3d89135a3e461fc8325655a1e2eef)
(br 139
(k 6 9 0xf31f3bd19077ced37ac8839bea641d9eaf1599ba560f355837ced663cd37598f820491b694a17c71acce60eeb23e488559371f9c91f7986b2ac909239da6e02b9)
(k 7 11 0x294f51eacb1417a88fa5dd7391d67aa0f5911b25e7b32e3e4e60e9590755ae45c8a50f2f58a89f256a512b4bae6321fe758795297297838f53bc1e64695c34759234ad5e13a3fa6c91a56af34859bd495abceb3cc1e826f122348792b34f0a7a6f59918f397c6451d33acc1d4a15b592430142c9792f3486f26e523cc1dea4ad0d16667c2c1e6829489b97c1dd68b)))
(br 131
(br 97
(br 144
(k 6 7 0x26a51cbb919245da025d116489421acf21d49133d73391562a4ab25e67a850e13c48d765f1bc54b3d1671)
(k 7 13 0x4ce72672669122a26aa12ae67010ab38aec94a46153154666621494ab4da21c6b75cf44b826a8f99d6cf60becf45843b3d362bc79899ce4cea11423888f3cab44665a15f5986a44d625c875d86b75cbc33d162e5374288b56ac4aaa7a4f52dab9390de5791f2b15e47ab68a17c3a95a8f9985326c8f071569ad2313))
(br 139
(k 6 9 0xeb2a495a72b909512aeb13655ae63f592264e5d72915a4a4a94d8aca525d579593ccad75c545c9d625745256eb09b25dd71facc341fd564d95e2a485abc55936b91e69b92a5cbad0b35)
(br 153
(k 6 11 0x404f66592b16254973012e8ff3ac4053ab942875cd450bd6720d6ff3ad1312989bd55a97097142529fc54a1dea7faec2e4899ac4d572cb3f9534d49ac7c2525d759733f2f913479214d5feab)
(br 160
(k 7 11 0x9724421672690f32b62a2b5ea9c9e426c9198a261214bb2dd6a90abc8d219a84bc8c4bb2c489d73996ae47a8f61ae56296959ad5e15b4b4ad660795695217d72976580ff015c9525d1132c87f24573392b53612e8f97c4b85d4d9d5d66f14a7aa2643529157397589ec4c4895af514a4555aeb3c89144c8aa1a85bad528b)
(k 6 10 0x2333d4e49ea73212ae48d1396a2a7ad642ee42202b956459c6425caf8097721248f32450a23ea3a17219ccd4529291a47936a424a5224a42a68b2317667c85ea486268b)))))
(br 121
(k 7 10 0x4543dc678b97bcac30d1e4fcde0623c22d1e7ba94af85c64186cf23eeb48d627b8759243ae3f5946457936b93de6a256eb30c4ed627ba6e2b011595284dae44ad16eba08b907f98a6c9584aa6e3eeb8b92f0fe47cdc1fcd658cad870d)
(br 101
(k 7 12 0x173011d7150974e93ef52020f52b6af2312b5ccbc4d9d71f8682451ea92cc54a729b136ad0f5349529f8983ddeb0115a4fc4e666f1213d6162562a55a9ccb4f5899130b944e832d14f908f78fcd6025245587aa5d5a791ea898f54792f5053644cacbd52ea98a9f42b5ea22b271ea9cc8e0225f23868910eb7aab43d64675ce6268b)
(br 141
(k 5 8 0x2b47f877a5c29a7c8f89ccc959df1711e0ee47c36561fc4354a284795690d48a3e26c3)
(k 7 12 0x46448deb010eb58a7a7ac2c6191fa084b9665291f75d662f0d029e8b24a94b10be3f8de4a54140d0b359177ba465a4ec5296647dd7170b3418687f2044a54135a445056652a46759e5eb1322630cf78a820d764dd1345a948babc17c619ba6c1bd220b3593fb0e1a4541e6821fd870d1278ca1a2b2979ca4607f3d8d631d164dd662a75c4deb2f))))))
(br 88
(br 86
(br 148
(k 6 7 0x47c53967131de63966ff2061bc37bfd669b1de24aa781b5c838a722c7f919230df078191513745c1ddec3)
(br 172
(k 7 11 0x47c47dd652c5e72fd23e8381f4b2c70b317526272d2168d9e6405073bcb33cc5446c52bccda4ed66244599e6a5116eb638f741c75bf62f1913626c56cf7979e6a51233fbad16244a52568da5e918911fde6d7116eb538ef44c9b14e1e65f8f91f05d4dcdcfeeb1073f92229dd6d70de3f88b06f48a0e3225c6f10629cb69b8fcf2a58b877a4479a2c2c9fd870d)
(k 7 11 0x9cbf49ccb4295133fcc34493b9c90316713a4c941fe91116a56384ed4a9f3fe07191d661897a77190cb46cf391a5f4948949464f32332f24b3b52c347f87d246262ce4a1f62a48c3fbae1a1d67525a7e9f4639de86a2e919c88bbf50d22a3ac97a961b493c875c2c85c4d070c72cdff2509f3e94b150ef7f9d6fd166294932766f48c351341)))
(br 101
(br 134
(k 6 10 0x215ae9327c1fa6c839d691136b90af9fdd68b1076b9075cc94496462b24bd1f48c8dae48c9ad7ca0c7dd6a7)
(br 126
(k 4 5 0xc73bc95a3eeb1194f919639414a5deff)
(br 150
(k 6 11 0x4393e2143ae0289a0e91166b9a09bc5990b44d8e4ac808b383cd50a2a5827d13989a2c2e6024860e31dff25)
(k 7 11 0x2726bc1c838eb41cb98f93b91c046ba669d9073fc54b5e6b152264860e1af073fe6b250459af6d838b38088b2ccc73be2a404899af072026bbfe4a8d216273233045863eeb8086b9fe3fcd746b04202959f556949e65d8a90144c7798e4d47d4f89f24566ff92d745c89096677ae44d4ea79bac949522a642d7838b92427d07d4f8ef6bc95ff3d))))
(br 96
(k 7 12 0xfd3bc20683969fb1941c4f8a725a8da4a9f3691a2ccab24a2be97cac759ea9cfa25ca727d4b1307d157258091923655c9459cb4fd4fbfc22f0755913639135047ec5d664050712b83cf48b92995bf54eeb0ef999254f444eae79a372d4f9251f42dcf54ed7)
(br 121
(br 46
(k 6 8 0x10122f1f41d2b2524a6bb2521635c61c1e073d1d626f174d929959178fbf49298635caf0c29b13775a2c9b87f97b0eb2136eb0fe75b5c1fd36c313649ae6830d)
(k 7 10 0x8f8d7818eb80846c5e0f2d1078b885926571522a63a2e35ccf8191740e0f251179b8a53ae568fbf48a880cad1f35c578a961c1e5a1125cc1c30e0e6bc0e7a23281a9c29dd72b47dfa0b95154f230775491224d73410b9246d726e95bad4e61d661a85))
(br 126
(k 7 11 0x95a03294646391959bacc310656522b91297789183875a9e323ae02812528c93e13f19405414a4ba9514e10641d2b53d05d64653961848a03595cc3440d179b9175991780875ca65627d2b31cb309b5289cd65d7178f8752cc75a2c758eb30e532b0eb9ca521742acbe0beeb45ce6b3170909ac9b61c0e0e2e422e0e8ba56c30d68dbfc8dab62959f3b10761ca5de67)
(k 7 12 0x9ab5cef1de6b94e30c92a9e6f0323f0b15b489d61dc75a9e5613f170fec322e505d60be87aca9daf0d09135c59c066a2026b8b3489733546875cac5497275152d79e8a0ae42e66a3a84a9ad226bc5d0315e4995645aa44ba267f8ff4891775ace5a30c53ae4eb08bc2d726189ac5c59d05d69106b61b5e1b07))))))
(br 82
(br 160
(br 126
(k 7 10 0x10d45ca4a5459a0e495339591727dae7785dbbc8bb5c83d9d2a12a45c3437bbcc745e5e096531846f26e839de41dae7b1ae77a0e6790a248a8834ac97ab61a26c90a2e8b254578deb38391722e8b25686a2e956b87521d172ac8b8ad35e374928e4355a4cd1b6bd65de79)
(k 7 12 0x9f4acef4347f831c833de566bae61b250c7868a4c55253d40feab9cc36261df154948d853eb685a3f398984da048b11635936c745e5f0d3cab485a269595a45463c4deac11563062e8690d9c89d22a92ab49c8bb35ce226c8b9d68b56c34f21d6b33bd211d690c343ae5a8692145967394492d4355354859c94599210da875485dc941fc875db052b2d03f8b3439c5766bc357307))
(br 154
(br 96
(k 6 10 0x21631ca94e5ef1f206ef2172b216f509f41836a7d4e3ad033fc8ba067fcb52a978952a4c711e4acf3539066d275ef1909d978ef1332f9335caa50e2a45dae45dc652b07)
(k 7 10 0x86a9cc32061af4b1af2f3de1b250b990a1a1d4908d64aaecd7558bb42d254cd0e1194e4d6cf0918c95235d729524a2a6668747c1c5395218f4f8c919818af15da7a3ca747e162728124a8c8a7aca2c5caa44691996a560e14e61a3c978a730dee4929e3c90e7bce420c954e4b98b8a96197410f4b5c8f74ec961af3))
(br 126
(br 92
(k 5 7 0x4650735c4b9aeef31c21d76b31ae798ef47d763be663bd1f3cc83b5e2e95)
(k 7 11 0x12238c849da2e7991718e8bbccd623d0e27c4ed178faec3594e2ecc2f34a863a1c8b8a779a558245c8bbcc539668713b478f335a5523191de63a2e35c53916f3868af232839de8baec8ca452a6918635d0e558d73bc85a3f4f1df339d88ca1aad20e31cb38fce49d8ba8688b9cb5e2e47c9ba0663c646b9161854f0d7991f20e8ca442ce3e83a1b390a786bcd9e79))
(br 134
(k 7 12 0x276d730c4386b8b843a9cc345d7630d176bc1c0fe8fa171328a978713fbde2e8c8ab156a710b298c71fa36838bb26c8b31e5f173cab45681e506ad959ae4dc9d184bb42ccf1ae9e4e4299038393113f39516567128a22d224dc8b3cab54e3dca90e26d2568b61937254832e4548834f88321c12656839fca7258c25c9c43dd0229d3731c53a6e8b3cab62ef3)
(k 7 10 0x304ad23631e730b0715b643071de81855a2f135692b46495a3f0b2664584e53f0b8bc4d8211f2b47c3063303798ef40d2122690b0c908cf549df330692a4b93895a25c7f17254a1c49a55831783cb45498e31dee45d5a8d853a9e1528329def2b7983bd1abb35cad256f30952e8951e4a93898256c5e0f15)))))
(br 148
(br 70
(br 146
(k 6 8 0x25451697170af779662bcd71459ebad2b0711e97859d155e515864f453a55af030b32bcd74052aff06f4a8ad4e62e51dde818b335dff13)
(k 7 11 0x22663ab41dead32e2640e5e798ab2b444dde176f590d3e0e8b0d760a3635de65b4d744d4f1aea7c5455e62a7cd475a261de5357d160f1725e35d138d90140de6659151131e5361423cd155e75cf60e44d1b048c4d66cb0915991321c56d3ddf077aa9c1eaef8991597881b5d138d9e62ac44e5a9ac5c485139ec0c4889ea1656579130e242cad5627a715d8f527a7aa8a7956bbe0ec3))
(br 58
(k 7 10 0xc141e5a20e8b9eaa4839070d775bf62eaf15e7f9ae7aab44f60e3f5ae4f49ea2e90bf5d61defd7aa9c9e8ff928ff7e87fa27254b43fd2afd3489510e4dc5c8b29e8a1df0729deaab081226ab1e683aa65a46cf31522a52536c1e7a0eea720641ddea17e8899fe8924622c798388b2a6274525e89bd55ac3)
(br 97
(k 6 9 0x1130a99689ec8496a7a712153b0712d4f60ef308dc0d079e90320677a2e95c1e5e1132f2d23bd039ec1c3d5df3989ab44049fb5c9ea4307819010eb97cad078b91512b83c5c23d4e56c8ddefd)
(k 7 12 0x56ccc8586bab626978d7798d724275cd467bd52d24235e9f3d13d6bab60e266ef2b4cf1aeab7ea2c1e66bc1c6b9d65790a60cd53a3cc67c1e5a5688f89183bac578b6ce480ada5d55b5dfb170f31d7071d7353d53a3ac8da0e799b67a2bcd73d44dc4d5a1d7173bc77da48f9de7720677cf47a8f37591f3bd176baac579ea75b3dfaa7))))
(br 154
(br 70
(br 92
(k 7 9 0x4a9670b16651cbb90c1c809213be0f332364e61a42a9c7985bd0f0d0be678bb2addf2183b0c435e6095b3855bbe970160c5c48602818a78f3758f3ad8eb30d3180d2cb4cbe1a4c4a7a6290c0c43a42ba8da950eba38bb98ace0f25)
(k 7 12 0x32d073043be0e1d70d79b0c868f32ee0f250a7869766b8852668097679839152ccab20286a9c454b329e562ce023d5767965983591ea6b8d7539864364a1a429dae29cf27b9241ae8786c95e64550b4cc6b9eaa70d726e1b2565933494d760d248588b9eef3166cb30602494c329c1d66992a3c619ae35cc34499e75bcc3ae4acb868eb3d52f075c5d16297014cdde59a1ca7a4a3bd01618eb65c860f39))
(br 96
(k 5 8 0x1195d9f43ccff8c853aae0eeb0875494ed70ab29c7ba7d1b4e6162a60ef5)
(br 156
(k 6 9 0x1e665a0e2bcb33dd227d03dcf7017995924521121b6b5c3dbd60e42d0765a747a9d633ceb20e851228f0b33ae563ad4ecb4395b33e5e32def0d)
(br 66
(k 7 11 0x6bc354e08da1cab53c359647c75c047598645cc357931256eb1e54f0d798af2cc3ad2aab21a435e6809e60f590d76186bc354e0eb30e6e0a6873dd4f0d14e7bc05e64050d65879086bcd4e80a1e0ea90ab998eb41e2e1ae53de70d2754e26e1d69d53bcd8719)
(k 6 9 0x3cccb4f4838a7799970d05599f4f23e0e2329518653bdde620f4f659f43e8d7618c32026baaccf0ea809ae8f83885a0e80aa483a2d962747922430e9e30d5f1919680aa5e65d)))))
(k 0 0 0x0)))))))))
(br 128
(br 88
(br 101
(br 84
(k 7 10 0x27c9326d053cc90921828c7276ff8a89f3fc9b1164553e4dcd505ae9f48395322dd62629f2429b22e6a1063fcfa9f22c9b8aaf431d3e18e9f2cd22156a9cc5360faab6b84f9f44dad43790748cee997fcb4256eb4986f4585a9dc53c8c4ad4eeb2cd22454174be444db313ad370d)
(br 138
(k 6 9 0xb313e27d363bc9f6baac9da9211ab5216720ada0bacd726cf30d0fa75b1c7783ca227da49258c856b1c9f2f532ff)
(br 66
(k 7 10 0x3bc7f972b30c72568bd16325c9b42e58e3adfa25b191d73976a04599da7e859a64639fe9f96af424f5d608c1232b341ceba283b5231996827d8231d671335c47d0f5397a63bae7217b3918e59cb573351fa3f453bae52226b311676887cad4eeb9c9730d)
(br 57
(k 6 9 0x43c63d3c9b1726d41c272a79597a24286c3d164ad1f63bac3ac49d26ff63b045384edfec14c843bfd22b3)
(br 147
(k 6 9 0x9192526566869233adda7905697c63bad2621d662224ca73230997fa1ab34fa4424c993ba4631dd6b50910ee995991622c9325a76a458e1b48b2453ec1)
(k 7 13 0x57d1f3bcd73acff28a9690d3fe42304eb94a347fc442ce5a266421e4917eae43f4103174d9165f3ac87accf20a72ce2675a0414f0f75c348697a59ae475b1d2221a63cc445c1ceb5a8c76083f60e93182d7122bd087bae1a8b1565cacc489721fd1f75b1c7b39))))))
(br 131
(br 126
(k 7 11 0x9593f2af0f81ca4819de8babc10e459364bd4d0222c90a069b073a2cae521034520677a43472675955b0c54e42272bda092b4844fcdf5394bac9292b619458b89b3ac972453215675ca4819665ed6491d950ab9)
(br 150
(k 7 11 0x5aaac429111fe67cd523191821d68b4294f4ccb59f860a5e425160729039bfceb4ad663fd7a51d4f51606116599cd0325e429912ba086bc3caf27eff8889913155b5c4ae3ec313355936ff3b8b51374f08b2ad32c367aa45997a1d64b85355af50309925c6fa0acd0ab9)
(k 7 10 0x4d5031fe126ab2a66a2660b211de2a5324d83f99eab45c549290510b359c87f8ffa5c14759ff359089aa53210eb60df68a264909115f5029ace62a8d0eb60875cd672116b309b3acc3558ef7f9b44288b282aca6cf2818aab426d72415521566b97275cd50a1fe92a664256485136a92b222c7d4287d54aac26ea69abfe2abd)))
(br 121
(br 138
(k 6 9 0x4ac9592b53845b0dde40d174ad36811174ad4e45d1f4ad3616a99c5dae45d1f4ac5790f2777aac47d23a089592c5393691b3c26c96679e6b30d1dec7)
(k 7 12 0xef26c47e5b2724a96b5c26dfab91529688f9df2909b819e429ddeb97e93921a63cb48fbf4bf3121a26c2d61ad79690d2bc53936b97ec8c3f572256a75791f21a9391196cad864b42467986bf44465aa94db3c969aec111f5e98e4651f958a71366bc8c5a986272a2abcaca8acf53cac4ac1fe573953c7e1aeb))
(br 126
(br 51
(k 6 10 0x43d5694cac87a9f031de4ee2a67abc25e564ad2977b0c3b63eeb21e23f2112f2b19f033bcb5a4ab39d9034ae2233e2eb9)
(k 7 11 0x1724dd3c2e55985cdc4ee06ef115579865ccac2e54e0b99d9d6a727675ace32568a2a5c4a6624bb0ceb0de1b4b3538970deb34cae65633c679ccb9079263034087986ab537572564ae3e1df23252a2cad5e48c36a2a4bcad862ccbfcac242ed9c863ce53f1673bacc7dd62cc4b8ff2b3bc45d66216b31fcaf9592377a157253))
(br 96
(k 7 13 0x13b3ac3b5d6ab2164d5118988fbb5d6c7156859d648676ff01f55622d8f35898b3759ae166eb768ff35e4a3b46387d55c4cff35e22670b33acd73988d444ed111459f489966eb5582b44cbb516ef08b9aa231312759a26eb6389f0994664ab37fdac59a26758a91529727cca166eb35ce6116ef44c2330b59a26eb6389f13ed73bc928ad76acdff57)
(br 136
(k 7 12 0x51459cb4b51da1ae9733c44d9e7facc89a1e44d9f2b96aa440e8a3fc55b5d2b8a91320654b5c459328c9273fca6b306d25cb3106cf938cf31e272b969192728125aa2a4659aa5da4b467a573912d95d5c2e64e4ae7219f2b9694e1a851864d8ff42889cd434c343692e233172656667d146389959cb522ad)
(k 7 10 0x4dcb4484f249cbd48ced2ba90bfd22b316a2e4c748463a3290a5abd48b3c4d9ff150868b363a465a1e4c33fe2a2f5350b37688b53bac5998e19e812cd362058631c22d4e76c35d67916644d7a328eb14ecf19eb3408a725c76acc3f94eeb868b306b59a2c599171316649d231fd16eb63a4672ad)))))))
(br 76
(br 144
(br 131
(k 7 12 0x274a3a9e99cb414f3b99f39b691f4dd3f53ecafd1565c8de7f8b93fcfa5ad592a2ff4e8a3ae529151a595199bfe5b051fa8aa6e25aa99489b1fc975c9050ff594e85dd54b3cb525455febd13645854ca4b99f8b51365d95626d165d172930398c29b3acb9b5cfcfe187471870326f23778b324c24cb3a5ae455b0c8a9529b24673678971fc9b1564d9dc4b94554a9675284918a99fd45ff1d)
(br 101
(k 7 14 0x87a9f23abcb47f83bcecd73d4438fe4b89d9746f5998eb960a2a3fc5c9ff2d9884ed6654bfdd705172639fe53c7fa1ef59190f47cff7583fbd44db1c9dbfe2abd27627cff6092b4ce2a75877d1c4f92e45877a5c8b35d3e4613eff18e7fcc47fc8eaf1d1fe2d58e2acc74b877ca4c7176ff9188f9fe63a45662cdd6167290faab0871dd664fbfc0ef4b7f9d693b1d82ed)
(br 126
(k 7 10 0x11f26cd72cc4b93659ae44db1c4f9365984d96723b2cdc778ef1d65ccad8e1ee9f3bccf48c67bae6f1d23e758eb6b90348d1d35c1dcb38fbae6e19e9b3ad8eed1365988f9ecee1ec959de8fa9f3b2857247c53d3d9f29)
(k 7 10 0x256ef5c86f53cef1ed3b050730e6ab7a8ab29cb375bb42e4a71ea29d724edfeef1fe85b5e0a09f6b94f4f1729ba262cdfef50fa6388d49ce62cd732b8e87fbbc39a9c7fa567aacddb570b93fe7e35cb93fd822e4aebfd6643cff758ff26c5c89b639fe911d659a757a2cc59bac3acf2ab0c15597659bfc3ac9b558eb59b1ddb25))))
(br 130
(br 138
(k 6 11 0x12716b2b256eb12b3bd8675a741532b45cb34d883c5c88bbd8675aac1de54c4422e6707618cb03fa057b0775d4c32d114d861898569fc93a3dd6c70fe938ef4ce2216b3f4ce0eff)
(br 96
(k 7 11 0x4e40de76cfd6623e771feb3226a7ae58f2d05d3b437957173fd3e3fc9392744e72b527eeb599394952d778eb11f4ae3a771d6ab12593a72b309d92a7244e5ab963d745c8d725673166b98e88e9cc1cd66b996a5421f394e95d545fe3fc3fcf599a1e9d226c74392925641e7f1d3b5d6a9)
(br 150
(k 7 12 0xeb25d5ac727c31e26928c7798b983af44aca6aead6839077f8818891176acc445de32d114b85eb2dd63be0e44c7fb2d2544475c1d669d1360d6558e65dbbe0e226c77590f17256d221ad0f2704fa05564a911769cc3fd0e37aed66b511177877a3ef34467e44ccb257114b87aa4f0f44c95a27115992b0ffa0bbe0ea9)
(k 7 12 0xb318e9588f1bd52eb16621f2b75c945492b2a5d6f30eb6393149d6641c4fe3a2f64aeb27e7591132d67274e893bac75bcc4fe4f112670754d4477917152196a93be662a49f3bd2232d8f274ba0e06f5a95d1bcef63c9c989319d92b56e4e56caed1e270f598ed23c5686fae9dab5081568ed5ab1c204b987af42b4ed4792987aa5d739))))
(br 123
(br 136
(k 7 11 0xb322a96c0c459963f52d4db1c8996644e0626cb925ab36396491a4e8a84e9824896ab30cb48936c78e8b37ed249c93f2cc47e7f518e881c762a2cd177e89ba26c72270396a042d62a27f518e9031374dcfe5aa9)
(br 142
(br 126
(k 6 9 0x1234dcdc23dd691acc2ba817580c35d9ba6e46c70b99d93b26e3f170eb4294748c60dace64b8254814789b4fcdc4788111f234db1cc223c4ab04972cd732b)
(k 7 11 0xeb63a3c47972a71feb3031cad1e37847c9cc745c25d023f8599d681478c13acdf2bb08b331dfecb09b2cc67966619d61fe37bad36955a8ff0eb3fd663ad8f5d0b35ca55832513e3ad8e3accf304b23acc14a9520eb54a3c75a74c72e4de1373f454958a73789bb1c21aa51eeb40863a3ca717a549729ba6e46f3))
(k 7 10 0x79c548aa4a9d1e61d6c72cd972d1764b9d68b8eb63843e5691bd4eb59bf42a49d9c8eb16643cff75b2cf3968639fecb1d6f38a89dc8ceb0eb919ff2d1fe3ad8e851ff1522a758ff59a764a22a8c92b4de82f509b2ce3eeb11e25a8cc8d3659ae5fabd)))
(br 137
(k 7 11 0x4f9db270c72a51eeb12b09d5cb1e467592b21c6b59cb418e81a3c9f3fe3a0ff23e929f2cc47aa5dac11668b9272e51563881cb6521bd232525493af54557b392daa2a3a23c7f33c8ea826f17a4ac8e5a5162a8b82d6629687f33c4e9be8b1d81c1c9589f28aa97684dbb6061fc9b98e9f06ba5b3ca8abea5c0e5b11)
(br 74
(br 126
(k 7 12 0x40d2394b3c83b5c47d1976bac1dc59a0f53a08eb23f31768c103996b1f75982771864db3e520b53da0e608949573f0b58fb1dd67715741d36cf8ed2c167172a72341c3d86159c7c31e3e8b8c791b3d3645c3dc7c47c8d07246cf618c141dae0772d63ec720e1bc8f8facdd7590e62147f9185da8ac1948838b333b3c39a3c608f6839fc599be3a4745104fd371f8ead45d90a41d1f39c66b2b9)
(k 7 12 0x2566b92b7594f1d72ba5c7431d7a1d6ab2cdda12b678b9598b38193f12752d1f2b75c756a18e7faf62a256819d64acb335ceba5c7583250eb19e13652d1f2b75ad463972c18e86bc765a11e3f84794f2b759371d8abcc514a5a7eeb8e8bd0ff3ae971d8a854859a1573410c15cca43fe821bc7f4ad038e91d12b3bd6b415cd2e5b07))
(br 67
(br 172
(k 6 10 0xbd17aed1665ebac468ef4e8c718ecb1d7075ec54598bd838b94dc53cb94d966c71ea83bbc59a3283af64620ed70fe77ae62efd)
(k 7 12 0x494598ef83cb4798c73bcff65a0f150c73b92b41ea6fd18e3f56615d51572fd8bca42764a077ae4ff91c1e5a18e7fb2d078a8a9c1d0b20f171667791e2e60f237eaf47fa2eed0c73be5a7e8959de4ad071da852d5672d13b15256fd409150ef7abf692454ed20e959de7fcb55311))
(k 7 11 0x60a72ed22e8fbf440cc7799fb1d22a3bc2cd1e7789b29cb367ca5fa20e4799f0312541cfd4799eb324a7989b7eb1e3a452721d7397688f40ceb41e3a2b51d8a83f9de47d4c918b33ae523ad072ce3a77033c7d1794b3dfa810ff3ae2a1d7397688f33c4799ef320675c1e3aa9)))))))
(br 96
(br 118
(k 7 12 0x29c3fd5a8d14e65a4c75aac55a723ac75a849194849a8449a9c759eaab3c87954c845693e2b4256c79ca44959264ac8324d8e4e556a97a82adde59ca4a97f823d1ab3256a975c1448d0b43dea2acc72cdd63bc94acdfe0ee95bac4e61e91a4288bd552870ad59854a3cff4f917524a940e2313)
(br 130
(br 70
(k 6 8 0x2b49f2cc75aac495667f9211d759559e455859a74ab16655d74d3390839de8b5596a49447d2b41ce6b559ca44b8b55592a23c6f10f37c5c37837cad1e1e49d3bad566b9)
(br 79
(k 6 10 0x9d11d4a899bcd5726b111ae398a7439453a4745da4e9d48c6449c99c752515793cd444eba24ef535d139ace53a6908b08b4ecccc73483d53b11439fea9)
(k 7 12 0x488d2c747ab4a9172a70694e88ea9cb94a8479bc1ac8f17572b563832d8ef53acff0cb3a90732cbab909d8390f65a2c32d731711e5ca9d529323a26a790ef479a55a45c7aa3a8b548f50ef459cc564b254a1c1dd174394e2274f1fc83c3cef459a53aab)))
(br 136
(k 7 10 0xb3152468bbf44ea5a256c72a4969faef5c8b57f89d3f5eb4b09f19e4fab66a27c3eb3d1d8193518e4fcce5b130c72a51e10ec70b547acc23e66a95591d44c9296aff26a5396af54f89f22e5cacd1af7)
(br 142
(k 7 12 0x7599ea92e423d4e5497217cb955845a3caba9d07679e42cd8e55a520b953b3c9fab8b9172cf12eab83c84639fe116ab83c4c1fa9723d560e67f957192a53ef714e22c45a9ca949853a4c67a2c8f55853d16ab27e2611eab1429f7b9a45989f2cdee116ad11345aac559fe2d4eb47accf21d6b3167130eb59a54ab9172d60f21948f74844ba548386f8b8f792acd728d)
(k 7 12 0x1663aeb22cc22d57398989f2cdee690ff5987d41cff10723d66eb559e490a2652c4e4a5c1d5721778bb25d2a21c9511f3b8871bc8f95a0eb5176378ee55c85a3f214bc5d66b912d3f4ada58fd41e42484ff44cb9558ad1d63ae4253d0789a2c2554b15665c85726b93989c5c44e064a856d5c5cce50759ad4484a7c4d162cc955acb4438b34ac951b29)))))
(br 84
(br 136
(br 123
(k 6 10 0x8f47456e665dbfc23c7b99bd421cf713087414f3a0a2e9b16645cb54d897659331ea2ead51eab16689a2ecf08abcc544ee7b8f99ec3)
(k 7 11 0x5ac341eddeed04d9ec8f4ec547793623e564ccb583cb41f53e4ad1e27c3d91ecf8190d19e47bb483a1a95cb50f1325a8ba4e1ea7f9870799856e1e9b30cf511f2795886a3cad933a889f33e972d8984cdff151fe5c84b9dd87272e91749c83a4f131174fe0f33156454cf798369670f47cad0f05))
(br 121
(k 7 11 0x15e678af478eb14e3bb3c67c1d0e4352d1ec4fe1aeb33e523ac53b3c23cf62bc8f75869679e63a5ed2c6184db3dd62e4c312b86a2aeb5e84793e2d536619ec538de47bac4dd36cf8ebdc9892b3bc56cfe4e49c1bcb59fa671f3d89b2bc4d95eab30c87838c3136f725677c9d9e30c93a3aab31e2a22a9fc1c4e55e4795d67cadd705)
(br 131
(br 130
(k 7 12 0xd3154849d11512e45b2e6abd133a38cb2d69651c90cd69f2d12d9493a23d7a54c96ca52644ceb40875cfc5597b337f9c47f9194767e878899d62f6628eaac23dd75327e99bfe2a54c8eca4a5a66ff909747aa262ad4130d4f9683e8f643cd45c93a43d1e6f1164d91e5d08b478f533976815ece430c2f91eeba9844e9e61cb65226224e6b15266a5cb5fead)
(k 7 10 0x96a1c65a5b2125a29d5a10f2d2b59f130cf568999869519e3ac4e5b290b50ea951d65d558696789b22c7b1022e96a75aaccf898408b9498773bca5a7e5f5599e5d90c7426c971866b9d68b9a8a0c54a7a832d2428a9762648d39133a0c541ff339494f91a832d1d63fd13968eb8a85d90cd50ebd))
(br 101
(k 7 10 0x584bb21157133dc3ae1a21a5d90a272913eb08691762623def1d1ea7f84d974a7bfe6210f4d95b3121eeb4989b25c3ea3c4d898a05ea9f034cc5727a886c3dd6939cc142047d22e6a5052d17539898959ea8f21e2ea6c408ba970deeb08f25cde0fa97409d739829334843d6661be433907d4d9164b91f1512e45badeebd)
(k 7 10 0x4a467bb448d3e8b87d2450d0b74567847b3e5225c9ba6c3ea3d7b132267a98667875a267acd57af7127ad91742c9ba79277784f926972cc5395e47bac3ac54e629b4089b639273ad1ecf958af0fa9723cc309763a1a9f09b409470fb4f47b3e2705)))))
(br 92
(br 126
(br 94
(k 7 10 0x2bc8e847a74de970f74d9223dc875087b9bd3a25683966851665598418536185666f4ac9425e9e10321102f78e8b31ac4bb2c4292aab27e48c879b8cb9da6eb31712e4892a23c8711e97508998ef919ec91a3d3ac3)
(k 7 12 0x41c5ac2c4b90b1707b61829a0f675aa545a986a793353e1615653986798f95d19f458bd2c2ac935a91f53d86284ce2d5972118e7b90711e37d2c23e967baac8bb3d2a30d3345c59ad41fc8f53e0641e2e30c47aacb34ad2c3bd8655c842cd56f740c744fcef9193f48e2e4352b45c95bbe9630c59aac8682ce3f458ba05ef11))
(br 101
(k 7 10 0xa10fa9d20e415d6b510f4d94b1ee87a6d6a10236a6c9093a978b841d6a9d25dde05d878f71e51eb516190a5d668d04bc34ef21eb34289720459a722ce4a8d1b64223483a04a7a564b52183bbc8790e49cf524e879ef2b47acd6aab12e1ee1f65aab1ee9b428a10eb7ba6d221364b8ff439853abd)
(br 121
(k 6 10 0x759ef0d2f4408a74688d29dee1030d20a8d07599e9b7baf6729112a839d6619053dc7bc0cef4697a9d11a11b352570d103b0c750243852e6a8d12b41e971d4a867c75ee0cf95a54c73be0ab5)
(br 131
(br 66
(k 6 9 0x4d51d1353be5a870a0cb56647607131038ea5415e599372329e136559846fa0a544ac579666fa0c4e5abd)
(k 7 12 0x476c292cb4559d6226a5ad42ad6b2b96acc55bbc5054f4b89b27672bd0c34e96a11da5a26b555861c4d370311319f4b5a8872567e25c4ece57a4cc4ac8dde4746185ea764a5aa54274cf6191d5ac4e06061a74b59c90392a3499a5b2941440d865ac7412d4d4a129a5e6640c976186192af6427b))
(br 136
(k 7 10 0x16b0d09b5a8ef29cb453a2e8198e29d662d59f1318e25aab0a68d5992d408b514e1af70fa5392230d3a4ac81a6c86c8c86a064e656cf063414f74689b438672267b9b556b35aa3c40cfa13aef40d8644d3f31c44d370d13667c0d6a7b)
(k 7 10 0x10d103a58ab7bc742d43ae967b9de1a26ccf14b958f74dc8e0611fa59ee9b2b2a59ef2b59a345a93a1d72b4a8cf6392d24f39272274b533cab93cad6705246678950a6f759829acc7ba6d223dc879ee61c8d3abd))))))
(br 80
(br 126
(k 7 12 0x91a44eac31292533161af448a62ed0778e9da0a795bac55b5c8f9de47d2347b0e5241d0b45c839df233b47ac449188f85a2e3d5df29439313d4619ea7514e23d86254691744aed28155c7481a2e77bb4f34b045e92819b893246c30eb41e3a41dea81948619eb19091d3d1661ca57a0eb8ecdd2976c845593e3ac9f30d02474f510d8fb0e2226c4552346516f523eeb1398fb0d7af7)
(br 156
(k 7 10 0x32c3d4c33c96aad1866588aa1cf779843d571383a744d9ea65a0e1031356861a5c32d02eb33e1b2910a32cf310e22d1789c1d3a2750d488cb1171309d215de215168794a348a83bd87153d53a4d62619f130ad61c54f57b867c4c938cf89986f786c44438f5a087f2ac7a90ec7ac86791f1320e1d6c765a1c43467b1e6af7488c33cc91a2acb1ae6195930cf54390f1fc8f89c1d3abd)
(br 136
(k 5 7 0x3b50d28a9d2d41de639a53b1513a5a830d3b452d6071322a2b4cf2748ba0663c54d227632f7)
(k 7 13 0x11516b291da7923a769155ec6494956435352f5eead23a1db313ae8a3ad6a2f53113e5ec8e420bd8aa1c4557af70eb7697b2192b2c53d2b8e90e067d2cf233def1d2d29399f295a84348ca74ad34cd44a8c77bc7430e568c875a6deebd8abcc1867b32c859a8227039aa2a815691a14b03fa048d4ec4e8a4a56b032062968195ab3154863a1768ea6b2913a479598cc557b07))))
(br 94
(br 156
(k 7 14 0x2cc45d663ac8131c8f958c723e26ad11f070af838b36584e91f0722e206160b34098e47c9ceb95a0ead8281ed3a47abccb14f2bccf94875abe1a25ceb33d8e22c61c9ccf47ab6266b08f3d5134f861bac971368131c9192567a3d5a26aeb19647d051759bdc3b56632c42dda8f4f95923c47c1d5e87)
(k 7 12 0x4a43dd2759c64ad25a2332d899ee2cc91c6642cb09f13e4d95b0515af74665af326e4e9137f89fabc9740c8b206c39489d3fc3892e5dca643072aa45c658f74d90d54d1f23a084f8e65061a950eb2ce82f7a4857a1ca4a829594923091a7e99a6f1d30eb29526f212826185992f2b275378ebde32fd))
(br 86
(br 130
(k 6 8 0x256f74cc86c9c5998e86d443cd0794cb42743da3dde2356663875b0c3acee779668d86875c34b31d6839de931da2d4ed639de44d278bb3d0339)
(k 7 12 0x23a813b422efd27335409dacf1fe32cf30b37595e1a40c41e07451353b6073940a348ba069c840c0e0e16a81a5a40e0e25b2916a51d4f8c8b52084d3ccd672816793945d031078b939869392070794a2c8395e4bacd1b130776191722e22e61ce66acf408aca7279a230d08bd651186a2c33ca2c75e68891733e728122e67acd1af7))
(br 89
(k 7 11 0x3de331d3b44e4d28cc14494b545dee3b50e4349d24ea5a3e0b1108710f194091721e2276bf4464969fb113b50ecb23a49e0a768c71da811da7b23a969da8f88882a532d07b81a431d839110b594a0426e528cbb5facf1179ca527b90e2bcf64b51d41445e532121492a067b839614447bd644362645dee43ce49c9e4538ed4bca5968d)
(br 87
(k 7 11 0x2560f74b7790327d232063b502638f6cf899134ae0b1109ba53218e9da8893767bf4959de23ca70f6ef438cf4a87b33c4e656eb82bcc948469e4a5a1c36c15de23ccf4a844c879ca43354141ec6b7792981cb49094b81a2242c749490367bf50307)
(br 83
(k 7 11 0x949d433e6e444cf94bb446a46679d6f323a3a889c0c476532146c1c7788d21e1a4351311d799fa4c61af74f8ed4a886bdc8ec1c4752a1d70d7bbcc94ab24a9eefd40a1441dde8192b7589dbf44aa2703678fd4e47691345c8c899facf4fa3c87902234b088ba36728e9da2351d1d6ed3f652819090f1317ba1e4ed4b23e206573975a361a4c53ecb)
(k 6 9 0x1071053f511779033be0e7b08d3b90ecb0ef3d89b7e89b3bde62047fbb5969f0439d6cb408f341c2eceecb4687b18e9307bb2cee8d4d8fd22623cf382ce53eb5))))))))))))
(br 118
(br 96
(br 122
(br 136
(k 7 10 0x10f46c48d2fa48872ae1eb309ba1e7e2368741656a90a5284b213eab4492b13f370e71f13f134c81d4e643956a1415532126e1b4b5558cf2ae8a4ad05878a912b55cde422269f24289aac90a649cab25553943d52878dbbc5288741427d5a2155632d4a599c8ad1dea5a489f10eab44895c14778ef95a1d52c7)
(k 7 13 0x132f70c7659df1b42d0508f3ca5a3dd3e3dd6611ef763863bde1e09f419de539661d72b4792b5584894a20d532b63c3c27ca943e571b82ce46591f8d87fb2c2edfeef0cb7fd3d1f1065389f65852ce4a9638cb29e372b828bb14e4ae5ea91664eceb538a72cea62a72b558a52a4529532b63ce42a63e77c6e1e25c559fea915228ea94fc6e2721))
(br 137
(k 7 12 0x2ac92a369f099495eeb33bc19c7fab49fab96a2648948c0c5489f9b94b13e87d5d5625c4c91254a7dfe25c9f1474b8cf5393f038dc844b47d4dd1b958f78b855a7d271328da5e427794523c9091295aad1b548478f69f2425387b4fc6c33c8f3eaae071110f438cf959662cc87a1dde29ccf818ab12256acdff29)
(k 7 12 0x10b4744153e53d2b2b58ea53ac525662249952529638bb90bfc4e5ee41465ac482a7e4e4e4a48f79ca7c82890d647ed247bce596c713e47aa54a4e454966638b390c2c948658ee9323d8e59bf5d631cb30a92b4ab63967290a925d662cd22264a94fc85ff1f06b588b12b49f2ee0a414828ab4dd1b81c844c882a432b93c454a46d0523652e0b2907f1dd5648889264a94f8a4d854f5dc85feef)))
(br 136
(br 84
(br 137
(k 7 10 0x4bc671eccf097a6e06485eb450b325d324ac9b67890a5aef40cf7292069395124f455694519f1d3dc3421c82a7c9b528779ed2e40c9f13eef10ea726d9f1b13625ccf3e8cf428ef1367ac743d4be4da7cf6ab29224f0da890da2a5a2ac4dda495b3e068f)
(k 7 12 0x42a2c7b9fcddef1d16630c3d8f747c9c7bc766e4744191f2795c347b8b111ea593855bdd871f27a56881d15864149c8adce5124155b0d9389ea57218ebbc2ac878d8b148616d723e7793247c294b331e1e90cac23e5653c6e0a0f72314b1575b77c9c27f399b842cfdae23e565153977c6c4fdae46cabad9de2a31b2a2c795c3d0e12f86d6d1f23aa893f31e7290cddeef5))
(br 88
(k 6 13 0x10545e1a45e8a11914a59ce61a4e5de871ef1765889c84b34ca4444a323bcd74650215e619af3986a149c8911ded76593232d131ded744ad4619191de2732b8ca0662fd)
(br 76
(br 144
(k 6 9 0x2932b26c3bd764ad1f4bb5c95840a9489a5ccf538f544d66911de47c9b32c67bbc43ce6b37a9236b8b326e26b5)
(k 7 9 0x89aac2ae26b31ae2cdeb390b3438f544d366ba047b889ace5a3d513a28872328fbdc96c151340a442ce3e20a7321dde4ac6393952d671f4d8779cc59a6c31e3ef78e90509ca054b1714a414874b93d8dbbdaefd1362069b898ef2cdea0ab44bbdae1de9108777bd448c4c1568977b5d02b5))
(k 6 10 0x1030f594bbc27dee43c3422703a48cb1ec9595acf8690394844d5b0d44ad48ba0630c8777bf467956659fa2ecd72d4fd1765abd421aef47d133d9969194835d6a7b32d1321))))
(br 88
(br 140
(br 126
(k 7 12 0x95b2cb30ce65b1caf25665a3613ecb6388dc7c8dc8455a372b4dcc45e897a9e9795b0c65819e6e65a062e2548fa065626f2f47d6625eb323e1eeada773747c25cae5e8332d8eeb26e1229b31d218f80ae99a9a449da1566276c714748c8596ff)
(k 7 10 0xeb17a4fb5c6bbfc598b37f875b1c5e9526390f097a9a4566ff978d70eb48c146bbfe3699063c2d0d7585f29cb34dd1b21e2f917538539165997dd70d0eb41966c748ab405f9ccc422cc79ca94f225ad73acff42827dae9dce49cbdc51d3b638bd266a61669990bfd22cb))
(k 7 11 0x1ae3ac9b7fcbc759de3ae263ac82a5daf1b059bfceb4c8b59c8c746c19d1224532ff77bf4529d6858b31f491a6c48cf2a51faeb9586d4f898c94fd08fc2ce6890ff599d6994891f27c0f2ab989d7050f30d13e224999883fa6e46ff6b90542d2321a53e161e56582cc447c9186bae72cb))
(br 84
(k 7 10 0x95a05d705186265d621e63bd467bad0226522f70cf8789b136cf30dee414ff7587ba0a89a44758eb44e0a1d68326c8793775acdff514c881bbc3ae0b191d6948a71674587bd42edde418bb3d4759771959891c651f4dbfe432f15b4365e35e167f82652275a9e0a1d6852b4a3a7d2b8987acac7f9d71f14e859fed709dcf5feef1d667c4e431b)
(k 7 10 0x11b23e4f897cc4eb7b8912ec9f7fb2c30c3391e8fa948f91eeb4a82ae7ed708540956eb8b91f3fc5d92e245372f1fef75e85dcec97a3eeb17625e3e8db5c5d93eff176aecc43ae3623e972eccb7fa4642fd)))))
(br 122
(br 96
(br 136
(br 153
(k 7 10 0x4bc93b3c9391b8986d3f49d438368a74ec14f715f3fc9d30c4e6a10e6ba3e9990a7c44c47cad3a5684dcf69f32c44ccb3eaadee1f4879e69b90f8389f898a723d0f95a750ea914a44d165256a4dd2b157138e9371564fb2c4f99e55c4d5ac7)
(br 90
(k 6 10 0x811de2051ec7079cdca4b2d8e9308b24e959b4d208787cac5c99c21ddef30ef34ab502ab26e9590544e723de929f1de23a7e99d6644c4551b9ebbc8fc846ba2679d253e99)
(br 83
(k 7 12 0x159415131138d90b7bcd41a5054e887a0448d2f7b92b4bdfa87d253247c21e570f55acc4392f21e2a10f234ad2f7e8d70d74ccf49cc4c50a1e36ef13754d1b47c77d2d32564935cc841ee909d4f34f8d7242734c87d24287a750ea9)
(k 7 10 0x830fd978b99facc82a368a905879fb2b1055253a9e92b4bdfaef12709d8a84fa867a879593d898ff33c7e91b9ebbe9721176225561ee8f10f0f59882a7c1de639650e274c782a948390f95a262727d1a449e268977aad1643cfd1065c8fd9591543c7fbf692b310f9e9234ad2f7ebbc5d8cb4ad132c92f1fcff3be968fc853341))))
(br 130
(br 144
(k 7 9 0x4ad2f3fd1b0b5558a52d5723fcb922d5251d1f28e8fae5332d29e294a73c88b29d5246cff4c93341c499332b5cc745c90713e5dbbe6620e87b2cef45893224b95a852ae48daa54e2970746c8dcaca78cb1be56f714e27d96838ff77ccc8dc7d329d)
(br 156
(k 7 12 0x43c2061f1b22643d1346d5a23287a0ccb44c34a9d3b3511b2d9d62b444d4f9aa569d87aa44d44ea052d48885c9d6a265d61029ad4e1eb313b9689d2565dd4c54e7a54e5aab87bbc14a8f27d5a23c8321d3a052cae1ead4b51d3784b62647596a510f95847a96269d10232d4aad4585593e32d266909f5690f4ac56ccf2f8d7134ea056ac7)
(k 7 11 0x2571d10256a3a7907fa7c2d5deab9695a8926447c499a55a21f3396a3aa925635cb329e7e9a840a372b03ad172740b1ca92673556853d533315297cfe3a1b49f09f53c6c5064e28e9f8dcac95a667581b53ea78dcfc9584f865a5c870f68f52986664fc24d032745b1ebb19)))
(br 142
(br 144
(k 6 10 0x284b913e3fc53c1d26a916a5393e21eb51e443d6a3cce4a92e556810ab3e8ff29d3e14f4b89724d967d6391318e7521eab26e83b3d16a51238390f5c8a710767a2c9f9b87727e361dc9f2cdfe99)
(k 7 13 0x999a55629e37392264e519539193f656f712b3fe6641dd6878ab2729f2672b898a713e55ccc4194e95a65eea92565a939898ff0f216b277ba26811d63dd1387cd42e5fb2b559193fc8cae45ccac85a1e1d52343dee2e6264bd137fd2532b326e8f9fe294817e8b5196a521ecf97867a9465aac9f7b8ab9f48111e1d51616a11e41a04a530cec459d53e27d4922c53d2e7d558529f4b567ce626c7))
(br 82
(br 160
(k 6 7 0x55c1c9a8b3371ee4e62632c53cdcff90a7c3f62a8783c8bb4cbfc9ea5ab990bbc464b9479de1ef151ef0b2430f65887139559f44be325752d9ca2e26c7)
(k 7 10 0x8acac22e26c72361570b46e564b427e36fd7791542d8f31079a0c7ba3c36a7e562568f32c45c4d8f1914e6593927d23898678cf45a7445cb60e23645b5c77aec8ca7dfb2129e18e8b8991b1530f98879a3697853a7cc77ba275d25e4cc8b89cb63212e7790f639f421c2f9deab33e0e8b10f3ca325ca9e4335))
(k 7 13 0x2327ba269f1bc43c89c652120e87a2739559f48c854c860e1532f4861e04b49e72ab89a2c8da1e1530f9089cbdc3dd3b0f13e67c4e32a71fa43c226ebaec641f61f154b420f533fe2a879234ae32fd5983ec5483a1e89cb43ce2a87bf5de1f432c7ba3eb329d035313e53cdc59aca44c5dc1d0f2ea741df07398ef3eaac8792d2ee0eb911f5d93e2ec43cfaf751d1f59bfe4299)))))
(br 92
(br 136
(br 90
(k 6 11 0x9127e8faec3f5e60f69348a042050d9c8bb9f865a1c999193d4860e23ca7256932ad9eef12613a8f08f95a4d9ec71760e70f29693a44bb2888523e4caeeb22ac7ea64ceb3105868932ae3aa9)
(k 7 10 0x2749148495bf48ea1e4890f4e89d9089712e877ebbc4e92290881285fa21f394844090e4acca50bf5de2149143d2114a40932fd59952a70fe4e8bb1ee4248d2f47c979519fcadfa13b2125621e46fd7792107b4ec14f725616c6d9f9de87a1d52c3))
(br 144
(br 76
(k 6 9 0x25dff2f11d7fa1f1b09125d965587f5dc1c948a14ee3afd22648d3b7fa1e283458388d4748ea1eb506f829fe87a765e4a51d7eacc75847d2ea1338a09664bbad22bd)
(k 7 11 0x2d6c2914744cca659aec75861152539985eaa49d61855a056b390ea414c32d51a4083b12e619ec5aaac8ea52bb7787547429d2705186a5549332ac2a50ec35e9c483840c14bd17687528a90da4150799a94de204127392ee0e1dcab59a356acb1862456a2ae3a4e4bb19f1d528839969710612f0733b0d7afd))
(br 140
(k 6 9 0x4148586a9c8697ac309cc365e0bd48ce60af3054a94bd37b2c4e84e5360ab395992e915ea645284fd397b922995998e04bbdd229913a4bb0d7afd)
(k 7 11 0x5a9d70517a2456675c4c548ef1de5ea7425ab389a453221689acc85a26c72730d5ab2c638a982830e568fce61af31522461a157134cdde264a90919caf482c35d70717a41c8eaa54e126c75a883cfca8cac54af5871b0ef4c89316699143330f386b0c9598e14ef386ad5022641d72f50b0d7afd))))
(br 136
(br 84
(br 153
(k 7 10 0xa5af95735097296bf2b11f41c55c4cf627d962747d4cc8423e56898ad83893a7c63c3d9643c7d0a74e6b643d399ea7456d079c82fd6c8385fada4cc3a8ab49f0511345841cdd133d95631c992ad96f7087a566ba0483aac0faab95a3e7a26479cdd071054fc4c4653247cad3a87)
(k 7 12 0x21e8dc147ba7c8689ecfcf74550f4291b21f2b22a5b47a1ca29055164e8a93f7b8f78782aa2a7bc74a3a0a7b90e9d13e779ff3d90a6427c99909514e44993f0d13f8dcf60a09f26e7aab23a9ea65ee095a3ca74f9ae87a044f9f4798d282c350eb5077a267b0fa2896a999091347d2b43c95a3f218284ca9d137b8bb2372b236d73cc9ca566bcbcaf256a5a2aef2360714994f3d95c3d0ec3))
(br 76
(br 144
(k 6 10 0x5d9661563a91156459292ad2317655d2c539771b7791f3fd66fd14e14e3b9f56624465a7ece1672b46e1e2acb320c9f20e77aec5da4d169d0ef234ce4dc8dbbdfa43c9986b9eccf9ba2e3ab5)
(k 7 9 0x13a2754f153f4b54148d96b131062449d4544a616fd53887a74b516b150a79790efd95893a1e9d4544bdee93a1eb529697a56fda4acc44e3a56844e3a814290546d0f4e94946ca48ad475028dce56a186b50ad5acbc8784f9e73d5aa1e2a4ad2346c45830e934b1665935cbc56e4695a36244f3a5a1dfaef))
(k 7 12 0x4849ba26c70fd26a959de86ce521558c7486668b1fa4548e93b3925efd77819e49429233909749bf61a4a642a721e6786d0f72123e1e73f4be56fd86897bf43f6523394b3dc85dec30f321acf408fd226c7436522729098f3744c2b672ef44826e6e89b1c22d9e8990eef093a5a4e21d139cc34d2b5)))
(br 84
(br 144
(br 101
(k 7 10 0x43420e9d9ccd41c65a5ac74998539c526267314fc142adee3dc3dea7054593b2ac1f58e8dc1666a51ee21ebb3dd162ac41d2f2f18e6f27e66bd0d723a5d9ae4f83a2627c83ca51b82882d9c27e0b3b7f89da46ff0774dc6e1e99)
(k 7 10 0x2f477c149b91d77d848e8ea4ce0a4dc57c4d0552899cdd135ece46b886a1cea1d63a157595287f94ac307754d8653a4ca3a66ab8285d9573315643b0c8b5e9c48e8599d7538284d94f53878ef2cc8ea6dfe23ad73bc7793f1314e8fc147594b0f8d84daf44e88b2ec9b5eca47794f0525213661a384d9bcd79e877a4cee53c760e99))
(k 7 11 0xa52f50544c82a9c4bd139aa149484be52c389861a05ee22c97a371309b4089b97bdd7a3ad1b091348a740ce60aad04e48540cd499ab2a54388329e0af317a2049ca9445af626116a5116bd7b8a795399ab45286998898ccc56bad033982b2c4e5ee4bc9991d75bdec24bc97996f74166217b13065cdcff8ebdc7f95a5ec152299))
(k 6 10 0x18e5e8bd17a99979e611661af4f7485fa8314a14a5ebf51615a3ad0b0d2f5862f5333709c92f2962af3869217ea9c31c5e8a52f58f39568c72f63713)))))
(br 92
(br 136
(br 119
(k 7 11 0x44cbc9ccdc44cc46bcad3d25646d2f2732b3292b82877162909272b50a9c5589098267aacb34c882cc447636cf498a5a735b2ce87cf50eb505dcbd3f8191fa587b918509b4a595b0c5d8c16b91f12e43cbb52cf68b17)
(k 7 10 0xb14dca730cc72cc4dccba2c5c82a425889363820cb35d8f34d997458bc7c6090a3057624c9929521262296570581b5c295ae22e27e774ae62a153897c6428536214918c891a7ea13bc7c4fd5b4b94ad725e9fcad861e63fd766ba056b0d))
(br 148
(br 76
(br 119
(k 6 8 0x53c799176b91f45d075dd9c4860a414bb52666a7cec489122acbb599830f0f64852e2545dc8582a1)
(br 131
(k 6 8 0x26c26d768740c244b12c8bb21d0540acc6092b42a0621c8b9fd76950a14b8eb598914daf4489ae25c7f5d8bba887fcf54321)
(k 7 12 0x3cd2331d17206a7103a3a3a40de73703062e6f3cc8fb3a0a11eeb176c125e5f2b0ce958738790f3fc60d3d7643cff48d22b30eb978bb3cc54512759832b0eb95977214a88323c429229b5e91b25c9591975a0c4ace6a784acadd68f12a82a429b63882a427b09182a3c8ea56174909bcff5dcbd671f041662818182ad1275ad4c14a846e328fa5d7ad7)))
(br 88
(k 7 12 0x31cb34ac839666592b10a95acd2a32d07498734d84ad2f073be666f10d4652279a563ccba244f39181dc674d92e499e48a4ac83a56eb26c4d90a3ad22cb37c5c41d261072b4b85ea07073bcce15695c1c49bbd0ac304e53649c3467c0cef3c8eb12b41a5c819de3bcf29338883c0c8cacc79bbc48a56878eb1b47779c350aa7)
(br 94
(k 7 10 0x57936910ce75a84414e226c7590aaf48883abe666f242488911564d90d4752b4ba04509364ad2f23298b30cb8e8b3a5eb324656971229b37c5c2451e2049710a955588106f82a45362468f2468724243a5d42c3)
(br 64
(k 7 12 0x4b9360f2af4988526c42a1c8ea5c1e67721cf23391d4b91557170d7ac9d62ecd73ce2e43cf31de75a2e916783bd9e791c48f20a40e32c10f24bc95a1e328549a9c5994e23ccb08f7594f1f21a214cb2ee2e81c1d262ecf3256799771f13933957545475dc1c1ccbb4a92b47b5d56b5095a2f633c84291f634a883c5c478cf79a0f0d156ef438b50d75593635d427b0a18399e42c3)
(k 6 8 0x1de931272f254348b5a385aa54ba2ccef378892555613ac73bca720647d8eb5498ef12290a558705)))))
(br 140
(br 130
(k 7 13 0x4ac19c65a5cbb52cec9ea8e2774f4ad030320e5763e0bb25e3f3b8ba0627e244c125e9f5b27e29497a7ccc5863a9d8af25c93a7d1cae858d555d4bc7e56950875591e33d335793a19c8ea5717162c3162994b89d932970deaf0de40a6d22bd1962428bcee3e11f4d91f47a94264c1a7a2e3064a9395b1c978919f84752e5dc7e76292a7a7ef747e56b3)
(br 142
(k 7 10 0xcb8bccd232469fa8f032c69b89b0978fa6f2b4a93f26e6b4ac35a6d7a4ec6b23c9b1832b6391748c545325ecad672f166639338b8c125c48ea2b316623d02ab18e1bc799568f4a8a725c4d94e6f23d02a506f4baf656f7)
(br 94
(k 7 9 0x1629092b7bd1c958f74d99626de723048ce7479289b2cc59ac496c85333b2467fa7648cff4ec4bcccde48d2f2422cd633b4c9232563d8d64dcbd87652062669ba044dac5e615e4bc84215565792e816b825e666f1234da64919234db0c3dd3665c5d2359)
(k 7 10 0x1032771740845e5e9b22f1f4a843887484df2325e8fced66bb1030bb43c5d02d709e10e60976818b88f204958198ef322e9da8e45c47e76b319f0348842cdc57a543c99629d0b0d31d0379897a772b24667bcc539fe67c0c3ae5e245399d89dcbe56b30799fe93928b34cb1ecab1))))
(br 144
(br 130
(k 7 10 0x49863ce459cad4b4f3fc9da0685885d3c779285e9021bd334795b5c40d3b1822ac9329d4b2ba385dbfd2b99bbc52d4f03d9265f48cfe164e4bb9994f16a999336709b2bcbbac89b5ec968f0715d2ba979d8a71feb313b3d9329b4892f19ca59674b8cf3114a33cee560be4ecceab29c61a5dae2ac930c155a0425662839669907f19d2a0be9d9850259a95771f)
(br 142
(k 6 7 0x4baf47f9dca7c0c5e9026086f1fd4b2b097999474cd4a0f6a14ed2b4cbbca594b53c98cfe162645a932a1a3855a2e810939582cd764f98a66a307)
(k 7 10 0x23e830a7c1c8bc7c9dbbe5abb25a1e5021567920f2d4a9172673b77b5c3c8979971f4189932d2243433875cb52307b2ac48f9473fe0e47d06265ae47d0733907494c312b6b89783a65d647c9dcaca5a8f070977fb5c659ae8fa5683bac8399ee20b326d231f24a28e7948c1c2771f4b91f5590757b5eb2bd)))
(br 152
(br 130
(k 7 10 0x4ac85c0d071479594f9da66ef206958959775b1965dccc53996559774777c3c43d8e26c4a91e791664da457b2529e61a6630c2d8f65d9973377925264b56392d4fc339225dd2d6612530ce626d234b25d7b1f)
(k 7 11 0x23ec740c8f8f38dbbc48853cef539e5e70d2066385d9af1b77885b5c4b676bb0c729cf2f386a9487a3e0e76f25e161664da44f39191f13679c8e9628f0f1ff1f12e4cc2c599074b8994dc8d6209b32e0f2347c26de64cd1f4bdaf1bacaf441e7e778ef41e06204c72cc4b86f47af49f98e8196695a569631d033bc2b68fa04952cd322d5518dcae5e2cc26d4a4cb1def1d))
(k 0 0 0x0))))))
(br 96
(br 107
(br 79
(k 6 8 0x4aa431b24295c2c8bab245c5662e878ca940ee9990c744493242c2967b1b14f2b43c449891246cff4447fcc5322768da57252568bb2c959598da9e3305)
(k 7 11 0x10320b17222a108b1031782ab4485119b92b45c4f69695c0e52a7077c847f8e69506f43d1627b2977a7576184bb09b9ae33031299588dcf494cace69508bcf5119493d4a49ed6490a7b118dbbd4e99087255761de4aaed320ff82c0cef26e0953bd32bb7fc84539fe1bd1719a784666e8b26226642ef254ba2367f9172110e4a949465171711710f1bac879a4bbd96a5))
(br 117
(k 7 11 0xa50c70774cace3a14b59908539571716ac72ce531f132256995992b948a72ac2ad628911f3fcee9990c1c32d265392a47c4ccdd8e265662cca741453ac495a94da4bd160cf47d571716223d4ac72565752b588998eaccc213f47d4f2b1e611ea595b1c8fa3a95acce719)
(br 127
(k 7 12 0x16282a52c720b21082963251f49d891ad8414df672a64ad3d7699598a9abac728282c85971917646448a653e1225da6549599252d48e9669963c7c5d90b1335359c1c27c4caec41d4a4cc868223e9f132bb0bb27c91448489dd332182855a24b52622ec6b21e9299889472ee52ef)
(br 82
(k 7 11 0x1321064f977598f8959e4959769977a3b2118e564b1415de33c8b4ad03196c720a22a8dbceb2ef3c94f2232b2062ed2b0731c5586b9191b41ca0cace64dcc7a7bbd33311053696321d3740847c152a416424dc88a0aa781895a3c4ae82cb6388fa6e9f256416068f2361f656819594162ea725647e4212a82aee2ecb9d83991e4fbdc4f92a3dd031720b03082cad1e3dcaea2e9565b1e3b19)
(k 6 8 0x265668bc7c4c881256522c32933cab19e9990c1c2ce5e23f2b45c27e57038291706745d3e55cadef19)))))
(br 88
(br 140
(br 101
(k 6 10 0x256a713e4361e8b2564590559830a053e21c87a2d8e29c87a2c4361eb3061436728aa7c45b1e76a50b345d4eeb0919190d4867617b534864aff)
(br 127
(k 6 8 0x4ed031033e89f4ccdc4853225d871f06b2ac9b5ec1c9289f3e8834dc4d923255696b48c2bab68fceceb26eada7675a4532b3)
(br 117
(k 6 11 0x106c31294ee3e2b67e4a54195a9c25e3e20c9b9b8ad27a8553c5c2723f2154e839379793767a2c489177989729c40abe56950bfa4c33d598bcdd1f41b1c8392922e429333731e5e13bacc5e3eb3)
(k 7 13 0x12230d042b8f37b99e8b07986a060f30d56a9c2549f558b3484bd254e699206638c716663b3d5a26e53c0c53c34c779808badc3537568959ccce9b26e22e1a639032568f9cc45b1cceb304b9170d56a9e76a5029d16561f48aab6674d8bd40d178388da569da154eaf22e91a0610a4be3691d6d4e244972ac90c6e3e10255d4d172372110b0d29e4a92953c0e0e26c4194f1514ea506798887a2a5e56c3))))
(br 148
(br 127
(k 5 7 0xcb0ef8389b2459632ec6ad23e0eebd83883aaccb77d1c1369db2e1b0f)
(br 117
(k 6 10 0x4dd2b053b3e6ef332c5096a14f2b618f333e2f1f0bd4850d1599099e722cd0d1365992a2f99753488359664d9962be4b53a044d95e2552e53d1c9b8e24d94e658734aa4e5707)
(br 97
(k 7 11 0x98cac95bcc25e5656d2b7992b2f6371f1395588b26e468d8cf29ca39ac87a6e065e487272919c44a89353cc65707246798673ce9624d3106750a044992c498ee563ccad2064295a33881799b43b903368bf0733d1641c98bcd56ef)
(k 6 9 0x4bc7d072cc87a5606fa999d22bd0de494a787c0c081538de7956a1e19e8b12f43ccf3ca9de70d0f3538959224b94c4acda4ba9dde2f495a54ef17a7794c2062e256718184b77a9e0eaf))))
(br 136
(k 5 10 0x9c932c315e1158b9e667ce49c932ab618b5265feef05396b3115a79b0eb223e95b0e730d)
(k 7 12 0x83d64838ef41eb347276505d698cac5289fac852bbc3be8e4da0b3113783bac77bfcce1cc82cc48fbac4f922ff65a248290d9d95e4358647c9ba1a5589722ceb077589b0c78bbac758c30beeb558a0bae6f0718eef339050c78290d9da94eb65ce48d91b6191b31c8d853936499fe6f07758914148287748bbc48c1dfe99))))
(br 136
(br 76
(k 7 12 0x293054744c4cf4d956529ff37206a718e4d92b40cf78e9feb31fe4bcf361c7c27a95d04e64389b8a595c863a4e497d25312464585da06633d14b2b61835d253d0ad5584bcbd774b06b21e922967b1b7fbbc1764dd16a58b853cc44ae63058193712e25e372f09795a3687129959e68fc15de23e971162af1b77a9642d7)
(k 6 10 0x5a88b10ea752cc47ba431d10d3bd6aff22e0a4a062a52c5ca4bbd0e474751744594e8ba9642d725625f216ba3e4bc97cac9c92e478ef1f86852e568712995c85dec3))
(br 94
(k 6 10 0x8b1fe992c64388f4eb0c5d9534da2e2ec974c843a6cd74584792e438cf6954d872f246529fe61bdc4c93b35cc33fcce35e2f21)
(k 7 13 0x18f2f1fe75bdc6b9d67fa6248c847b91f3ccc74a92f13e63bdc29cb279a3e63a56c61173d22e23d8f2f18ef79b8539971722c9f1e69531d0e0be4ac1c2ecbe4fa6c9b9377fa3e831164fb5ca723e7fb2e42a507fa555622ed73ad16206d7102eb5388ba1c4a8812550e756193d1d6954cca426e818ba0626440a958e31c63d8d372752a294513ac264a29f1325588b52b1c13a81758ab52c5def1d)))))))))))
(br 118
(br 96
(br 101
(br 122
(br 124
(k 7 10 0xfa479571513e1bc7f27c3f9de4fc45024ec52946eb21228e2a8747c8c51a421323ec844391e4ccbc264fa97a76a38abfc3e89f4bd1e28c539472faac6c518539fc59bfc45566185155aa3d3246cff23684a2a8f5291d4044554e3fcad56454998ee5910a40acc51e36998a38aa3d3f13)
(br 119
(k 7 9 0x5d93f3117721123a485a94739485331524e2ee7699a57050879592b9085931c3e9490fa89558a4c04519767d4cd2e4e23c9f2acaca7287296554b2998dc44244489d55623c75998559f482a3e762ec5d9244d6aa7515a5dcee3709)
(br 94
(k 7 11 0x146256b37bc2c25663a3e4e23e370503ea8dfe7bc54266968da0a2373d12b4793e63c1617310b34c60a898bb0899899c4e5225d9f5ff2102651f0544e4e44c9c9124cbfe430124644c8dd7cfe49c51967392363f92e63ab65e24e8d81a692a391ce489c051e48d2711f1307547c6d3f09)
(br 99
(k 7 10 0x1648923c478fa3fc379f48f3aa8c8d82c842e732b34c155a9f11b3dcfe4c4acc6d3e42c486733b2631b7faac4860a46d11484f2242ff42e92099a1d1f1124223e37050874151f0b049cc4e246cd622c9323b49484faff9c92142d2746e12a5)
(k 7 11 0x99425050bb52bfc8d9d64450e237118988f4c5114e411f5f9cc6e0a15659d0f0b24e8dc2484c4c23d0993a262668f42637059a8bb2947fcc6429f03ae2284d244ad537bc865e42c42515a4c4c97a56f747843c8c21481a292d4853b134f84f915a7c2c84a43135590b44d153dc404912ed324fc85feb3)))))
(br 128
(br 127
(k 7 12 0x167918c7276bd8fce45991f48d8e47d7af149c4b49aa73099190929292cb4779666393f398fa4eb108749d7a77a3a27cb0bbcc78fd2c96a4f0544cb0859c7ce6584a5c7c8fd3e7209fb9c964e53c509957721)
(br 117
(k 6 9 0x8f13a639e29f020b5795bc53e1f35747c4c17a9abc44495ac723d3f270789bc8f5985e87b4ca749abc53e13e49ac58f1f)
(k 7 12 0x23c4ad358584cccb552862e9f0bd4f8b152d8f1f296999768f8b10db4b88bbc4f9de27e3f211278b9f2154b590c74a29222ae8f2f4fa08b27cca1968a979084ad1ebd22251616275229f938a2a92b3082caeae3eaf5e3132468b851c8d8e2f4c73f8c729f2344d1e49d1310a45d353a893c2c63c8d1732a1d3e2c23c55ab30479cd6abd0ca5a8eac78f93b14643ca51f0873988755c5ddf09)))
(br 146
(br 86
(k 6 9 0xc77b9fa911de5e84590b5ecc5491ee1165982ce58ea518e5e82c8d3054fbac5a57a49e6a7888dcd4bd948a527cef10528ea6bd1467ba0a8ecd67251451c543490b5884eb1cb37bce485c9e92ff)
(br 68
(k 6 11 0x4fc2c958ab24ebd489053c53f1309f45dfa16647a3678a7e0aeb1214881f49151962c7146ef2cc55af672264939b48aa4f4926af14845890b46e4282ce53eff)
(br 80
(k 6 8 0x113a3a56bd17a22b134853f0b149529d6fd09f599295e91b778bb90bfc8d91b8e91746dd617c959fca7a5643a3c8da7e264543589fa3c4c90c6dfef9)
(k 7 9 0x4443c6571308f5e91d4ad8f0b0f21dea5a4bf41df31177214c85293a3bd32bba4851d24c71464caf44cc84242b385d3e72ff28e77a3614a59bde3a46d2f7585397c3c54e4ad567f0ab2aa363c515a3a3e264e45596651c741ee8f529661bc8f19c7751d1dfef9))))
(br 86
(k 7 13 0x272a5424eb014682c2503175291775a7c8489f7f9d6b3139529d62729f7f83e87d59a2e9714a9f84af48887eabb315253952894a922447d9caac4a53933a8ca4a729f7f89f758519414c60a9f25e82a5e12c7024556975987f1e285a5d7a292a51e2eb26a2054952c253f1303ec5428e2a8dca5fe27c58a44147418f8811ec834deaa28e9217a40c7e7aa516223e99a8e924cd1f49d1b9e9f612ef)
(br 80
(k 7 12 0x264ab1fa7fa12bd0a5888a53fe429f08f7c8ff598195f35548855acca78eb2967af98e8f712e3c4ab538ab3f875d151547be656135456165387521488a129a994fe87109aaa4427af978bac8488f46df27fa953f131317e898a93151495dc85fe49d1f262bb55612ef)
(k 7 13 0x9184af44269e4267ab314615649bfcfd4269ec714a4c87748c4c12152c7e167ecac9594f7f835a66295774f0a55dcf612ef1054f8fa2ccbd44c9f75877ce443a7e122d4265d648acc215325189326562245562456ac712e55af45ea0a489d69f25e2ccab478ab16abd4887fc5452ec2abc153f1305aa4482a7e1222a47e0a9f7fbbe6289))))))
(br 119
(br 86
(br 132
(k 7 12 0xa723e7aa0c19eab8b949938ab8f8ada2c49d1f63a527f9ee6652d3d8da8c2ae4e8b8bb22c1de4e8daacfa4ed2f5993b0919d96cab8fac449c47b0e7a0f74b0b63d9573b8fc149788b1ed1e30e524a493a53115589da5f454f42ad3b4a4e35525e13ea19abd63713)
(br 122
(k 6 10 0x25e30cbd2ad47151570f08f95c14879394951f82c0415741448813c95246c27cab95a365f49cc39c82ae4ea344e9311)
(k 7 11 0x4e6ab05067a8cb1272ab9a9055ec041760640e2313226a51628a82c8c754d5495a3e0a48c89c0c4e9228f84e54595a751f059485720c81d262214993c449e87b2ee66918a123e570f2964964e9c9531f80b0c156b108b236ab3ea8e2a828bb1665e91b44d569120a89b0e522967b41602ff)))
(br 80
(br 122
(k 7 12 0xbb454226ab8d8ab46e4a147899fca32b31b10695cbe2af940491a562eca310e1534589946ab93a1e21cab2648993f458dc448989b91f479793b4bd312264f90f27d0e97cd6370909f9b87b2ec33d163d976c34e90127cbb7f88b1e49d1f43fd5c5da029d827d1e267b28d5643c9f14a4f93b4caee3721)
(br 149
(k 6 8 0x10108792be455c847e93188911293157c93746cab90a9488a9655c679092122a98ca410f1510e6594bf65ec323623c872465222a8f0fa3594555c6df313)
(br 68
(k 6 9 0x122c328f133f48a89127e42ff156455351f48994619c7d3595749a3c242ae1244e4b0f0a5c950e4a4ff24a3a9ee42127a5a66c33fd4701)
(br 59
(k 6 9 0x4251b1fa88a12554bb8dd2c445867f880d2d1b84a8c1d47fad5fa2ee3620281b0cff92c84a284d5f211613558d84868ea791b4fbe50343e4b13)
(k 7 10 0x439ac8799e4f9ec978ff90aec84a4240d0f92aac24b211563598701ac8fd202c314790c4c4044caee42ffa490155448c4c48a024bd215dbfc2ee5e51a2643d0ec394890a9487b0c4be2a90bfca3a1e22a90d1e4a456aa1ec486669fb0c4df226b1340490a5f4924228c809aeae07b98aee5f4f1469787cd562651c26662bb90d861265)))))
(br 89
(k 7 10 0x1cc9dce42ee2f4f14b4be0616b39246761cc8743e7a890871ce2e0ab8ba1e879dc047c887cf4fa2443ed1c92c3d131313e242bb3e851ce481a4455a7c4faee4a12f2148c10e4bcee428980bfc2ad3b8f882a43398781ff394c93f1510f0f91851e5f1511e55c252143e26f5)
(br 122
(k 7 10 0x12b47c55c042b254d165705091a592e54c4c27e46444a2cbe564be271512f9d9574be270923e559464ec7c9528aa732b47c3c8792144d5929690a267daf921445092aaf91767936898a7a6d5288726b134f8a5a7f214f48727b131225dced331b)
(k 7 11 0xc323e3e93b47a3709122618915a915484489771b28a8dbf455a37093ecc44ae068292146df2988a7c5490c0d0f244a5236257157c9f6261770f0854e93947c0c2ae064adf27d25655a2587250ab23cb111e879d9230fa4e90547cad8701)))))
(br 122
(br 89
(br 137
(k 6 10 0x2129724288a649f1157c891a5f494ac2b88b3ad4ef9a2a3c88887adc8a92e9f9084fc844f8a397c544565f0f7ca7425ca990a4a47e22ab12f10f97c55f20d654d5e42ff)
(br 127
(k 6 7 0x54d25ef5b24a90aec8aa3e43e5e8283bd1c48a031f12e4c90ebb90cec92896d9e0253d31272a4c95ef0b)
(br 143
(k 7 11 0xa990c14244a5d4e4263c24908a5c86b245501485332509f26439aaea62a47327cab1d699a2c4428e76858f7276a32d4eb486c22dc216974090f4893abd2aa5aa668a256859d53b6383ae82f716aa0c855739)
(k 7 11 0x53c88bac97863cbe0b2b03997a43cbdf221e2225f490d697d3e1223e032328e3de5651c4e5ef2b4f863c752d59d2b9f89cc944e547154269f0b176496164bdd6051d4e732d48c43c94758eb4e98f2fad92120a90a173921725a790b272f729c14f39829537ba3c2ee424e5ee25e17c47c0483a2ce60a9d2227ca2a548f7292879caac10f3955b1e570f))))
(br 83
(br 124
(k 6 9 0x1111471525f0925ea792f2ac10f2f3ea048f95c3c928a925e4213f574be1227c5188167cbe2a27a851172f87c4c4bc97a448887390a7e6e2731111143cbd219588798c774ac9aa7e271b)
(k 7 12 0xcf43d1321e21f01ab9158880da79acc463610fac9d656636871d6f70eb43d1e8dc1672216f71770f12b82ce489c249c850d6d1384c6e6a0e655a851f1428fc6e429f25e446464e488cde36147398f90125f0903e9d50f286131b9a90f1d687a0b39049c6dd687c4656236732371f10e8fa74318ea2571b4391b4c9f642a9))
(br 86
(k 7 14 0x63cbc638bd1d6c747bdc1a479ac9ee828a341552565014249fce57a0448f25f20e2280d6488aa4359067b88f14cf220c38907410d64194b299e5473916a106a3a088382c258f1f2228d863c465e31c2f51e63957397b888aa44f93a5598e21f558d8c74188317a54c051f3982cac1a51ea4847943099a888a6a9f54823c565431b9ac257b13)
(br 137
(k 7 11 0x4795621ebd27e370928a1571b23655aa6232b0871fe02157274890646d2e3fd163fcab4f84fc6cff16e5597a5708727d561ddfe751864b96e9d54c845b85f0ef0f16a7f8d87f25c87b0c878b53fadc51b3d3a1dc7b22c29e9790a2a6b7f9472368ab0c2452ea39872313333cf635d3c3185ed1d33a0891a2ad51e282ff33c19c4f35d3d5619ea3a3cff0feab1474d4c23fc6d3ef9)
(k 6 10 0x84af475a36f909f85a0c909110ea41c855221f2109951c05095ec7c87890a64398f7479560bf118dd653e11b87c85015e9010f211e795588f2ad0f115491145461c3c9790f90c6df32b)))))
(br 89
(br 127
(k 6 10 0x4fe17231d71f2168fa8d0516a264ea25cfa25cbb46c843ae3e4ec82bae4a7710991a1e899352d6424d4b523eb126a5ac8487c16722c50507a2ac864a89139919393c64a8f8f126b234956282a26ad)
(k 7 10 0x27d1f23ea304de2e91a1d3e4ec878783c676a3272b18fc24788ad4ae1e2b496a249ed549595b452d51e23c4796b0388c4c49521a3a6e475219f896a14ab3c44aeae8f8992925295c4442c94416562535b55ce61e2c44c93e5899c8f04f8de614e91e78a8e3eeb))
(br 83
(k 7 11 0x12b4f4a33c5030ab3e8ea5ac8427e4629e87a1757908a31e24fd5e2e0b6458cf35d5e070909cc3c829e287aa6564dca795767a1f2b81b0c33d52858b128c9f8f89cbe44153a21c9cc151e78a7c4454278a0aa995bac23ca5ad6063e48791ea910540c85879628b12b4e903478eb78a7eaf13)
(k 6 9 0x13eb123c3b98e5e87f33d0f6189f7585eb0c618452a5d70547cac1633575855ac478a8c52d870563892a8c7f987055e83aa8d0554c7c5489723d7a4c48f4f8a940e2313))))))
(br 88
(br 101
(br 124
(br 127
(br 157
(k 7 11 0x672026b92277125435194192180877a6d7620c7f0fe9b10a52a8dae57080a1ab54d8d74a848a6c48966955e9010ca911f4d70fa2a9254051942acd326f0d7243012b880a6cfe7b89521a8ca2c86a02244fd8cacd7687086ce522809aeab)
(br 145
(k 7 11 0x4f9ae0b4914e4d7299fc6b08b4d9494f52abb0b0d2d5753e623ae6e3f67a4c456cfb259cdc43f8bb0fe359015ddf44f4fe35977711ae4f57651438bb404214952d6629edc4de35cbb2ba646b97610b0135c4da4422d36bb37851a7a7f1ac45966bb43816cfe4c5763913d3f93d5d8b49ca7a5bc7ed3d5b98886d15310cb5db88bbb293d4c6ee6f2629ea8a27a929b4f1b29753ebd)
(k 5 7 0x6f5e90f2f061909354be2a4952f78c4c0bb4dbbe6251e4a51e331b)))
(br 119
(k 6 8 0x23721236fd1fa516364862e4848ca36fd9da94ae9223fa225587f434ab8ab5ca4a7a9893b868488bb16b394dc363709)
(br 79
(k 7 12 0x869e2d723280892cde1a42498b1c92a3284bc475c36e2871e263a6484a1abd2668493322a929224550b37435ae31c95c35d7170bb29d0e57d3684857e730d75c6c90a124949ec24c227b09429350a11f637478a95749492a8b110fa24a9e9f5322447d5ed1de313)
(k 7 10 0x4648ca032309352c5c245e31311940509919012a68131e2e12548bc6266f10d9183ae570d8d90d3c50112578b5c4896a494b5309454250a4ac164fa155ae515232578d7e267f1218b92b2ee2a4c43c65648bae3212b9cbdd1b04da468a2d67331032ce5224f49b5dc261a2a27f0fef110a555e291899171152154f3712a28e2b0d10e89bc5af2f))))
(br 132
(br 134
(br 86
(k 6 8 0x1e47f17a4fa14519161467d35d0a48acc37889a7c8992310ab39d9be2ea508b92aa78f91b48d1f0f242c5d3e2969dc7ca9a760c73bafc6cfeeb)
(k 7 10 0x1d73d095918bb35e2a1941fd3e6b922957597435cbb4a8bb5289b14abb12a4db5d6a7126a978ee1af1b13e48daf57282eb14e5dcee3235c404d7abacc5da944fa36eb9ea143284593e9b3e87d276855991945c1fd224fc6c2f53648a771f75891166831198ba7d4b39))
(br 119
(k 7 11 0xa4a7ab347d2722e14a8aa7cb332cdc93a3e4be2aff22e8fa4eab0fd2244fa2e43a950249d1563ccc24501085aea26622ed4a1bc9ca1d2145d1f59cec4f443d554a089a0943198a8a513e4d9f49da544296a1253e6ba245d89b6ba86631b)
(br 128
(k 7 10 0x31cff3f47e8ab242ff31d6a27cff4284fc9c63c7eb68922e1464d9bd7a2729aaf5e227c22c9f9a8852d672bd7f83296b3963c8c4d53e48d1f23eff5e91f63bac91850a162e4840df5742c8dfe2163eb3)
(br 140
(k 7 12 0x59cecf1246c70bd919d62f456aa71712220d5ac798942273372722455ac7598bd2cdaf2f0a9a062e26d7a16e91598832b49c96e9163c7c54c8b1dca9b5d7a10b392b443aec1950e2b4ee91246d75988312a911465553548916ad63bfc3694a139a9c5c36aac90bfc2955a4ab1e62224a52de3e13289146ad215ae0815295a45d0a32ce49c9e245d0b57598791166d215429f)
(br 143
(k 7 12 0x27e229cd2431dfa9c84e503172f448acc88a369f122254a54fb1d1227317117409569f4dcc46b97a528bd17a8ba7dd613eff3c46ba15673d03792354d3ea53ad020fe7ea7ceb5e87ea7c1bdfe1f5e2a32456641545083488ff550ff4907952875a0c7f48d758ead)
(k 6 9 0x97af45aa0b170fe45d3f3722eab25e45d3f1b13e224ad16a8aa857a48d66ff12f6b87f3ac37c5cb356882a2e81166ab3c445d05408b3559e3110449d6ad9ac6d3f13))))))
(br 140
(br 82
(k 7 13 0x12b12b7b9fab3256486169f1fa85b1c97c34ef26e8da261de9397a1645521176fd2933991bfc5998e31cef1226b88fb1cb39c819d06ef22c96aaeb35dc85fe45431e2a75ce61a0bb59bfc41c7cc723f2b10a5dbbdfb3b1314f8c79094f2a7397ba1a2729f1de509398fcedfb17266868eb1b6422544ee42ff11642b1e2a47d1b11f9db1c3bd219dbfdfa09ca7d066510624e834f9c53b05)
(br 117
(k 6 9 0x4546b8ad6393b0512a56d666390112afd9dc7c12a918691f4dc9ca02569233b59901276832b44c91f9da458eff24e8f9234d5273fd0e4ca2e2a71755c55d5398c9e0a9f)
(br 152
(k 6 9 0x1124cc544362a7923682953415fefd24410d3fd3e798aab431c3fd77213682ecdaff7e8ad1fefd48a54489154148ac35ae10ea315ac72a72d082d4d8e225de86ce4a990577bf5fe85)
(k 7 11 0x12f50cac959429f8a8f159c4c06543c553a1fab321d0a10f23454b7a02b32a8909e22f5fb232424d53b78acc484c74ca0a22cb310656b1e771534bfc4e90a27de223e7fbc5215984293a21d46b310d4ad0aaca7c7fa0aef8ab5c808f17f827602869e2d70ee22c775e8c722c9caf499379354e4994f96f2247ea550eff918654b48fbc47b9e313092a6af79c9fa10e959082f8ef3b96bfd6691))))
(br 128
(br 117
(k 7 10 0x853c6267f25a504a2a4347788859189cc14c715a9d242216730d0be43672f193a7c9c89cc364e91bfc4ee721fa15a639ca8d7a0919c95433a15661e49cc9c28a91ce4ca2f66af10f15e932264869e232af672854f8289124ca4c9c8ad7889942a7d8f1f)
(br 89
(k 6 8 0x4848290aabbc489a3e2764248c44c7de2d71398fa4648c3b9648fa2691a6427c6f42a265a1552527691ce49e92544d5e42ff)
(k 7 13 0x3bc4fa455642d8e4e5fe27de32713217a40a1a859c824c919c97c638c7779fe895a855a144e5567faf47fb1e5a272929f4929129128a8283b912ab3fc7faec7fa3e73929b426ce2448ff4c83fcee4d964639fe899cad64206d55c7dfb3124e6b92113f2722e7793ed74ea1a27d8e1495e89963cb42656b210ad524995ece5fe272bd4344e57b35495e323)))
(br 120
(k 7 13 0xb33ac0ada4c5448489b0a929cacdfe4151512182a22b36b8c727c56bf5d71f22215aeb82856d662a9086b9169513f1120a0ff2b8aab6931303fd2a4fc84c78a863bfe460a79ae5693e7da4c4c8aa4615b4989bfd67251230791f55a4fc562613b9cc7c2771f49e93150ad3ec8dae1354fc6c9ac9c9aa229dc7c255ae47d274f9270f31f56d24af93e1f43eab64e26a2467665276858fce5d70d)
(br 136
(k 7 11 0x2b4d722cb331e0b2f0d74c91335d567e92544e0a9f1226b9211d6fd2628a94b054f93927490a729159856bad8f1f18e0daab295fa93921455aeef14a7b86b8beb50ada296aa593923909d62cc46c4fc9e0aa51225abae730d)
(br 134
(k 7 9 0xa53c9253686b976715acc4958ef9393b8f8d797c54eb0ff4bd270fb235d85a89b529c448d363ba5475a2a7d6bd248292f276ff57c91528690ee498ef4d9656a19422e5e8f9de9b1ae98cae2a20a414ca3fc82a7d4a79245d739)
(br 152
(k 7 10 0x63c7d2b44c2acd7a789111b2ad6ad7276a58fc2c5853940895bbd1f16a36b5d562732b3ad8f0523626c2953e48a245296b398f9051771b77bf45289f2ecfa35c4f9ae5dc96920fb152440fb15a3a7cb3a9e46ddebb12ad74c81371530925488771de4fa6cf2829f6722d3151bc910da4c927a3a7c528792362a3be0a2be675ace4488da4e4995ab5d12ff)
(k 7 9 0x10b0d72ed4a8abfc859fe1ff153ae3e22b613fe26951ae47d4a3adfa2245dacc5d9af233adff3d0358faff9c84f942ff5d84fbfdae4150b13a85b5d131ae28f0b5da72ff5991f13e7bc9d1335c52542264a3a77494e4fa2773944bfe2b25)))))))))
(br 107
(br 91
(br 130
(k 6 8 0x11b4ac85a3646456a428cc6e569f24a809213ae322733b7f91f78acc52e42788f10ee44c86928c849d2b75a7c43d0a3ad0b48ace730d)
(k 7 11 0x101424ff1d6959fe97c3487a2a43d134351597878c4d2b92be4959d64aceb868f92ec80a1a5692a89bade20eb86c263663083524899084ac847fc65015490125a8a9199ca423bbfc8f9fef1598a92cc7f052c8459ce6ba98a0c9f966989de1b3b0ff989122a490a55d63c4ff24b0b5991321f2b1febb1134665e88badf299))
(br 86
(k 7 11 0xae998bd2cc82bbd222cd3a21a8dc1623390ab266bb7793e598975ea23150ff5987fd25375e8b3267157791f45ceb868ef888b34dc25d7aff12f0d978ef0eb55a2f0d09f4483fa7dd64baf63709095465258b87707f8d87f91aee1a49566f1)
(br 81
(k 7 9 0x21cab10a770ab8c8890fb152961a80aa487a222267f3fe4af921aa59234d89c9dd56ef2265488dc247f9098dcc5de1318dbbd4208ba0455aa51275ce6021c443994548ee9b15243e122a5099791b49d21888808af75a04388c6a92b6779ca261ab5)
(br 76
(k 7 12 0x4d956b505ecb42a67faee7f213c4da2bc9b09d3fe5a78a42bb7c87c9574e9232d1224ec847fbc5672504dad6121f241567194e89716a9b04ac8662928bd2a4f910e37acd238caedfe49492a55e32f1214c52a2133d1094853e4252b315a93149482c64256629ec257b1b)
(k 6 10 0x45d0525685cdcf12725a89ca9dd678c34449093690128502225528690f7caac27244ad61a7888b97a891313ad2a4b91743d130d0a14b90f4484ac3ca175cf61214ea915277aec5793e44af6331b)))))
(br 119
(br 86
(k 7 10 0x9120ac318e2ad1b48bfc618c77fc54123395e5fe4552361bf44b94a8988ac1587111661571f43455976ff246c39c9fb0108daae6a82886b0d0a2445ea6d2e5550d2971f44426c8b86cbc50c6e2a4445d98e86cbc8bc6d4a4644ee731f1fe8692e63cbd6709)
(br 126
(br 80
(k 6 8 0x136448ff4ccc461c04a28c3176ff9292b13e5dc6e62f90a59889d2ad86276bb7fc6445d1f8084dc7e628c90f2ee3709)
(k 7 12 0x6d55b0c0ff8a8bb8dbe64a236bb08da64b25ea24558995d9f66222abd13a3fd1b3eaee3213a552d6029b1564c51952901464ab31e122245d9f49d8ab9f577197facc106c74489ebfd324c4c3808aabfd3d16a26d77317c8bb18f3112b63956c31224851b5dbfe32233531378ba3eab0bb9884bd563e8cbfcc72623e497aac6e1295))
(k 7 12 0x10d2ac55b0c8aa8a84a8484acc899fe7c87caed0f8484893d87c354e27c8c91984aed431b16609b36966ff31e423e45dbfe2a2ac9d31e224249d212c71662a491272b54d898c54207254dc841f643195dbfe5e0f99287cc95318a895cc56a9b242555317c8bb84a545d836c96428482ed37315aa8636990c3868a5c256608592c054240497c251543c8f8ff91ce5361f24887cc361e9b28636a3)))
(br 128
(br 89
(k 7 11 0x8fc249ba3e91bfc958858fbac3ae1e4edfe1d6858fa8c8f8bb4e4f11e2ad214429e2a37fc9475c44244a38f8339471f7593715b31e470f09563c7e12fd10b4ee1242c242f192cedfe2333f26eff43d134add6b7)
(k 7 12 0xfd0b7489868905bce61a4b882ce66248d872b12a147395e89ca5d8e0a35e86b2ad8f397f8973f6122128948d871f44c3c4495e27e9464626286a3f393f52e9b0bd21e4fcac2157a4d48563c7e721355e98f1f7ebac40c41656eb88931424eb7e82461a81ab48fa8d8610d81cc489be42730d95bad6ea7))
(k 7 12 0x40cf144ceb05287fa0d2275ce5158c91323eeb7893743d1747c4588b63841a452f2f84ab44252213b63c255a2135b87a223c4f99290b43c43cff9da174f08ac26762149175c7e72a310f4be267f92b75848c4c95bacc648418c9156c252511a3e94a4290910f42a9506087a0d4a852755a119baa1441a9478c9523399d89c9e22728354a949c9398ca442bf3995bae0ab7)))))
(br 94
(br 101
(br 120
(br 117
(k 7 10 0x109509d428e7f4aaaa9107cd1d2a51d429f0fea4a12ad2461214aebe7f2662668e3fa7e270115f3f856a56792447f4fc349e8fd958911e4995692b12ac74d85693c809225698d4612232a7a2565656a5d6610d3c92b2b4f43cab4484c29ea6d3f1f)
(br 137
(k 7 11 0x1f41e4f93e9661fc7d50cac434ca3892a4c5494f47f3e81f29b3fa547d4c9151d43e4b0c54fa4d9fd429f0b3abc04518993f83fa64a2c243cd24faad1458690d0953fcae6221a8515a8ca55664650d555f291)
(br 127
(k 6 10 0xa326c9f09159a548a966a12468a966ad0f92ccaa2ce122153517656cbc4ac8662121508bb4ac545992a50cd55534859a542cd2b3555523190ad2660a47d2120b3b5989ea145183ea8d2250cd64701)
(k 7 11 0x9aa430112e4e4ee569558cc341770d8d8954047e933058fa6c42e7a42dee284ad97856cbc569764fc6c4f9761fd2f56c8e1a46531584255228da7c2ce1b391152a7450f2c74b8a3598c74d8c725cb348ab63e27b2702ea8fabdfc216eb4f51c8c42c7e0309))))
(br 124
(br 80
(k 7 10 0x10d11b399772513143636b50489fc2ae66194fe9f89835e2680d2dff210c28ca1a44c95c35198d84be1a27e2635ceb95986c21469b2967928e4f8eb959ae6192c547781fe5eef5d89ea55156bc241ff154248dcc5de35ceb2469dbfc6bc5c43a431b928ff3de32fd)
(br 72
(k 7 11 0x48c2d5123f52b1b1df170e24c90b131d67f8eb35c5dcc62e89c9501272273310bb4e662ff8d86115647a5e26f51ee2145dd16360ee858491b20e730d24a979ee3ddfe25cbb9084a94b3135c7bbfdfb19)
(k 7 12 0x8cbf43acd73d62a8da1213f151af0989d048b917969395a84fc6dfa27c429ead784cc4419312367fbd53e0f2a51fef56bc848996a90c043892d22e89ad46b9eb09988ff1ea465febb18e2623ed1dfe7aa7c4f8fe3d652494f57fb5e420ff5ac860299)))
(br 128
(br 68
(k 6 12 0x2d416aef8b88f3fe4f0916a7e87ea527f98f353d493ad6128709196a13130b496b31968eb1ea9d2d67305031e625fa787aa5c6ba74c74f9052d4eb8f839a4f2513b05246f52c29cad5ff21)
(br 76
(k 6 9 0xf541673274243fe428489cc150a45d13226ff4e56b311fe89a4244d1747e12b316a4f67207d7fa8cabc4e5a14623d0eb53d6120de3b8feff13e7fbd643231133f9052753e7f9394963eeb)
(k 7 11 0x11721286a325ac9c8b87784d2c48cff7a96b2112d94a3212e4350b612b613131d64b84f9de8fd052d18e56a326b4286d1fa424fa971fe84acc4e5097fa3eeb3a921097a7a4f097aa8c3ae4a5a875c964224eb5848d73ac45d239a92123f295ac25faa1)))
(br 132
(br 80
(k 7 11 0x25c8d8ae1e5d65190d3fc544793e455fe24693a7c4f9233fab61a2b42949551662fd09f3096a294b551523618f899c9cb0a5f1f77d8c4893e7f89f246ff12e48cff2f8691749d1b1223fcbddebb0953f52f3bc56c4e9245632254438fe21d3644d1eb59886d22e3aad67ad7)
(br 72
(br 122
(k 6 9 0x42d1311f231df272262a63fa048f91d8457cfe4793e52ddf1b0fe3dc4b8ff2318eebb186116f276bcbc77a4625cc74c4a9c8ceb9787d236eb51847a1b27465ef39)
(k 7 10 0xa2c7d1314a215395a8972ed35226853e8b0cb4b51ae47ec68523677a3efd4a94129489d153556cc44294a10b355688312f332367faed2b190a0984a2a5c6bac74b2469da5ebbb093b5144f9674113e9b2268b8ff91a367710719428830ee4d9f67212e6b25ebb1fd5b0d))
(k 7 11 0x6bab47a89b2cd5a5d859cf5191d691bd5ae811ea246f55d93d46491bd5af210fa7a844d4c8f12ac74f9213bc8dbd57610b052ca9eadab50eb828f20ee3fd7c4123d6a950fe7591b3691b13d47c9d6af56b863c144b8ff528f575905639e55b31)))
(k 5 8 0x4fa3e7b8d751d270cebb7fc8444e167b8f70cf2110ea37fc544563e2ed157f9eefd)))))
(br 107
(br 126
(k 7 11 0x4c5151768dda55311f33a2f2123e0eb8fa86928c842d1f82ab43bd6a47d0b82a2485a3e8da5452d2f4856a46e6aa198c244554228656988ff12252d43179280a15d99dff2108525c48942bb9da5610a8b2566b0ae9b2423892250aeea72f8cbe44492959a66858495374a696b38b93b24a5ad2c50bad171422d5130b909330f62156f1f45c11f314c84b9de120e72144c2d2b01)
(br 141
(k 7 11 0x1131332145438915778ef9e84d9c4ef97a264650d0e2f590aa43be324e4b71de226264d5414aa161a0974a9de8f7a8951def52270556877a2689112b70ef4dd3d44d128f0f23ac9789ab552242f54653d12a7a820a6c8f5a96f314c89526e4aa26a993777a3c9b9157793589ab45a84be62ef7aa654309)
(br 146
(k 6 10 0x27f2108f4ec5485a46484859d7055b94208f8290a48cb34ece4415224ecb47f93b214cc044e88f8a92d485224b41c53a7fc8532f9)
(br 151
(k 7 13 0x7fc8456c547a85dc3d157f8419eab790aa459844d12eb548eb5088925ceb15b45889c34ef3d92e1023dabc57599d6910634b91e15d16524f6a1568449eb5b23e7a95b89acc778b589cc42bcb3359364657723094c1662525537abad330913124296c654a4aaaa2430f0f24f543097a8a5bfc2ee570f2a225612224a18ac4d6ef9)
(k 6 9 0x3e85ac2cf544c844c922415130910d3d61ef9048616993589924eeb1330b82c041ea79262778ef48c1612ad)))))
(br 119
(br 128
(k 7 8 0x1eaa912bbaa4e9111f7a87b33d2252d6648d36a320a2cd322653a414a34889d13b8289b51a444ed5e4c53626cbb7fa665b250a5c25665094b2b2af246aca62c322e4b5318fc252a14b8f850d2e46c311fa5c2546fd)
(br 124
(br 80
(k 6 9 0x1ec9b0bb84a2a990bb26c368f28f1ea51d36a38ac944acda878ab26d225a87ad144ce2684c3d4617644eab15425331b23225e4bd371b9892343d864c44492f4dc55197fa12fd)
(k 7 10 0x1450fe519522a4a37f88f7ac54fd05dc6e1a11e43e1b1b14a84bf5134113927e3646dfa4b42964be729b8dad42d4bb97a37090bb26e36fd4ccc4505318d90d3d47aa1ab5979394948c9c49cbd5462132f49492a32fd599251318493196c6c8d820ce65dd563210699c64b6ab226eab1b98bf52a91))
(br 132
(k 7 11 0x23246487c36831b0c78a81bd3647c544db3d02ad232a49392ec82ab6c22768327c12a7e96b2f59aee62991ea12959bd47aa8e5e464429470d146f521a8ca62958d89514a828972ed2b197e88dc349ac644bd3982d8423697c3497bd52e47d0d5292f59d055a9109ba39325d89128c244ae338fe9b21abb5689abd4bb2b70f8d88fd251904fd2e3e8dcc5faa1)
(k 6 8 0xa0c55391397f8a37ac6c3d467977059c889c6c7aa832f8aab43fd1328c9986b26d472f22651c6e2a25cbb28c989fe61cbdfaa1))))
(br 122
(br 86
(k 7 10 0x10f2264da8c50a7e3fe46a893744e3641447936f79c84dbdd1b04da8ec220ea32f8aaa459a3e05991f0fbacae0a415530110f1032359a6e504798f9191d7312a49b8eb8f88359a26910eb418a0a8b0d89a865e254508f3370a186c4e3709)
(br 89
(k 7 13 0x9ca444252520a419f216757c8d0f3fc41c7e03394888aa128323284c3c486032550a8c9089d80841be5214243da7443d3b25508f9424a2a42a5c9484895c148fa8e033948adc48d1f84887a3e8ca0a91274b580921143159288a92187be4878eb1850620d1348c265e99)
(br 80
(k 7 10 0x1f23e61f130f9899134188f1ac8395adc21e79136b0be62a20e4243e1299242075c868f094a84c9152551ef9958b726c7ca3c84a429f9b890a2b1911e1de1e4d53f090ff28b0f3b89595248d151e22b474fbe6271b089be5014e87c9d71323f01909611534acda9b11326c8fa39452dc8f95be62b25)
(k 6 9 0x1521c4917cc6c4bd2518f394888f9c438cbc3ad233b9194558f3954a8c7faa60e69ca8a914564a22af911f98c2448a3e43d452a6572197909256988a927e3f21256246aa98be63699))))
(br 128
(br 86
(k 7 12 0x1d644a1415e879fe47a1491a2ef1598479750d68f42a44678f64d9d6a98fa8c3ac8bbc49159811e6b93a44c30549230d87bae57051d6358b30eb9587fbad670548c94858eb424d62451e3ad09598f18f9231d684acc84850d2d8675c7d46fd)
(k 7 10 0x1ac25648a25d70510991a1e7593b7f823cf184c8c4a50d84c3eb61f4ff07d244eeeb08f3c457489329b8fa8c9092d486624e44293223ea3415232d485fe13a43d1f48a8c8fa644c89996a15d7251122452a51851c7e620ce1432951c7dd647c9ba1c50a8c91a2e8793b52d498fa5612fd))
(k 6 10 0x25d5a28c579068508f4195e44caead4893711f51a0e730910f5b8b7509251ee51ce522f911f518a52bca33ad5a23ea32568fab522f1))))))
(br 128
(br 101
(br 76
(k 7 13 0x84bbc44dfe8b84790f2722f094847fa226d779051113694b485128763cc4204de3fe421464388128ce4112d7b0c85de21d8f2311e48dfe8fbac859de7fa3e5262647dd63bd1f84891bfc21cc791bbc37c7e42b30eb91a2e3fe423fc7f3ae26f9)
(k 7 13 0xff3d4899feeb0ef47e968985590339908c73d90d44c4ec86464e52710ec775852d3990aac45d2b9ca12875989cc85137ca447791f75875ccdf25ba8423d663ad4e3bd360ff47d668b95c635191747c3d6a6ef31c8fbfd2631d6e22ed723e89cb48fa263be2f0913135dfa3d4d73fe732118e17c2fb5c8f77c9d561bc8b9fef911e7facc7f88f93b1c95a4635d098b840cc51193bbd0e89))
(br 126
(br 89
(k 7 9 0x33cd62564d4395333d2b291534a88fd2e43092845599e2bc6f19d2a33d461ed31216d7091a173739c24eb43a246b844a564267a81438448d79ea054647c9121c4ee3e9b26eaf0378ef3b8fa16d7908d73ac1ccd72769b8fcc4359770913675c752a99)
(k 7 11 0x40c2660627cc7266468ba6c4d931619d72b14630c244ee2f91eeb1329b4ac7c47c94c0e6222f094492347c1ad231740d9e4add6a71424e44da664615a47a459e4840b24aa663f3107326e3f0944bbc5594242cf61cc8b42c28cab8fbbd17449d6d7))
(br 136
(br 137
(k 6 8 0x869f247d53451532d2566b8cf45c2a68a27cc32be930d56c9c5392b7c8a3a3caf5987b24ea3a3d9f03)
(k 7 11 0x81a242cd5e4d9ae991ae35dd61deaf3acd742923263033ad361eaef23e28b2777ab47791f75a6c4d95e75a9e967908f9590f4d9310cea12568f7792b40c8691eeb53844cc431e56f521e95bad6648c8bccc9fbadae8701329cace56f535e1e23cef47cd7939270911530f47cadd70509fbac75c3d664349cb0c9b8f90f297277795b4cc9390d8fbadaea3))
(br 86
(k 7 11 0x2929a909408af86a24992a498a3e23eeb869174c475c343dc7e96790b38782f936b330c1dcb78698e224a92451eeb95a2e15f0d0af2461a8f21aef93c141371f778af5990f45d27141565d71f868c30cf8fbad52a3)
(k 7 12 0x43c95c351f1ad2124286c1424eeb1ac2264f058682a48b9d88b85a2642d707fc8dde22e77a3e8919e7a9d6a9538eb10d3b9272b70f45d1623f0d246ef0b3ccd5352cd71740a244690221f5b5582bc3d1f75aa5ae2468fbd4759ae4d9eaa922e8f8d73d5023d53a48d0b47dfe99109918af8b8eb121a4cee1e35c9b8f8af216877fa2566a3)))))
(br 124
(br 122
(br 101
(k 7 10 0x12f44ca3254226ab4092f44c3789e4acff214c964486722575f88828e731b42455c4452957134099c8d898c85febb08f0eb47c450d919217f83fc55bbe9629d1d2665f3107fafa5f0d8d84c98475a162691)
(br 136
(k 7 11 0x2b31b47cdc879210fe3b98e4fc6e6e9b043d6e464850f95acc14687919394c52f1224fcde3622a9ca3c6791543a1656a7095a1e5e2631b26e2ee36a125eb34c92b1362648748cbd1e14b21f5b43933232724749f98c6d46ef0c64c99eaa88dcdd3349d3e95937484b0cce3b13)
(k 7 10 0x8790f5392377a8c53881284409431d899de4ac9486b31c4ca75b91311d50bbc43e5642450c55de9b2128a915426265261eb34ccbc214992ee6223c4e6628909544d0a912424dc7f8bb07667a5bbe62994d890889a8c964fa048691e44d0a912725b9461232f42cc54e10e4fc4c23e56184b727e265d13731a5244e8a98a149b9214c5de515551649f89a65431b)))
(br 119
(br 134
(k 6 9 0x43a26509312634b44d36505314ac6c1224dcbc48a5421677138da3c43d1d8d91d49e2221e899ca8c2ee125088ec6d22cb)
(k 7 13 0x45c1b5371b44c8989c859a5a6e372b1365590e4291321d1e24cab21d96911096585dc26361771d12b27e96265771b7ea544d9151fe15d371d4c8454a2aab094866e6721e8eaaa98a8c95a3e2221ca326e9910e11795936874294627c90aeca5a6d33318d94b4bca3147491fe27c5294b27d369913e878dcc5fa424ff1fe4da6495a3c95a1d96a1))
(k 6 12 0x142854e44bdef112564c41fd331d2452a17c7f3fc1d54a4890e8f509093dc47bac21e36759fe2cce47faec7b88f75cac5d9459592b2ee22a1097bdc2563a57e571b428eb3de2246c599ca461acb)))
(br 132
(br 122
(k 7 14 0x10f44d2332c2a6471115243ca940cbc33e3e47d365992765b1c59891a65ae44c9b29ca5a3e89accd7888bb35e36246d72ed972124e28e3e16ed7091ab68998d124ecf65999ead979454dc43c44ab4d731cbc8987718d4f3b8d95f14a49cbd970d0d71222cdae9911659a2a67ab65e15b1f25e93c4e22276996586ba64a113d448892493d878a5cc543110bb98cee36ef)
(br 119
(br 80
(k 6 11 0x11d35c1664dc74bba4a648a96667ab411f49978aad2e6e44caad2e63111374bc8f5293547c43ced661371f98bf41ae8f4c94a43b2c435558a9615554a10f5567838a42bb35e631b)
(k 7 12 0x236d72ed3331132265967eacca09224786bcbc67ce54665c348884091388a64915988f88f4d6269167ab42cc8f88867ab68123e8dc4451c3416537319c888a373d4361e1571b444485112235b9e89b0630cea6cb46c9091eab98a65ae4442ae3e8dbf452d56cb0d64a91f0d4894113915f3db0a828129247d1b9ec4455a455a89))
(br 107
(br 134
(k 6 9 0xad91f75a46a32dc5062a59a472f1564f91e4390290854dd644ce54138c6c758b79787b1528b8ee89226eb8d8eb2cd9691)
(k 7 11 0x54922ad2544ca844a8b344491166759968112288aad5a2cc9f50c5c4a93d50c84047c45533d448cb222659949eca48f46d422ac8dcd4599d655c5d5b1323623e2666e55d256632cfd1faa11fe2acff089a9c2dfa52cbb97a3699908ad32ca120a5193d2275522682d26221bd963ae5e8da662f31))
(k 6 9 0x21e15b3b8fa8c26d522863a8789133d5b2f22e2b4915989092a9113648ab58e2b62614b3d26c529676116e3faecad09ca2c9cb1d4a2154b4e5d623c7759a461acb))))
(br 136
(br 80
(br 122
(k 7 11 0xd72531f1ee43cdc4a4a353acc0f29fac9134ca52227290a8c54eb47a1d532b12b47d4e27c4d93e5baa66e19c911329f2a627210f79b93749e2633c319134ad9ead095b3cf29f2eeb21d66324c9f21d522dc93ab4bb94c3424cc6296892a50e52d2b49d2167827cbb8dcc49bc8532ef)
(k 7 9 0x11f226f725e568f7033ac47e2e47d6614af749ceb86b2c89a5647e4225698a048fc85fad715a5544ccc6364ad1311321d3749137314784be931d09921d03317e83c9531d4c45691b26d1f032923b912224cf56c9c51c861aef))
(br 84
(br 122
(br 68
(k 6 9 0x1130a497d5a2b5df0d1362dd4f1f1de31cab87acc43e7a4dc29d0f2b3be72136670c63acbeada4a3c2acf223e6323eab518ef1de4ad33a4a3d0ed7)
(k 7 10 0x871ae9928c518eb5ba9c1e4518eb3cb5e928f08f28d1a5588f4c93f4bc97bbd0eb312b759660a74fe3e9bbdd13b086923459a267b21a26c4cc8ceb1ed1e790a36b98627ca724cbe81a4ab427e1a8f89f47c3d92b2ba3d361491d691ce536871234ce92a3485ae0eb47a7d4e71))
(k 6 8 0x23ed723a899866bab448d36448f723a48c4c958a38fbad6611e1571b77a25ae30ceb23675b5d5b0d))
(k 7 10 0x262ef0fd59a427791727ca4a6e65a26b31faef9eb5c579d68992744dde08182c5c47dfa87accef6bab46b8d722a90a6d3e4a40ee46859234bd2b87d2497b2c90c4d664c5395242b65e19e971508924c6c46e7a2569ba4c3c47d3648dae4bcab59c85def5)))
(k 7 10 0x8ea369ca8cb7059942ff2369cc3546ef04aa8cb77f91b10b2aca544ce444ade1ad70a735ce20d79f8d7919c6360a52ad12d710f8aa9c87ace7223e9b0a5256364bd1b87b5c97acd3221a8aa9c4a8ab44b5d6ef5))))))))
(br 120
(br 94
(br 101
(br 132
(br 93
(k 7 12 0x12f1079193d21cef12e3986f4d90f0d97804959cf4fa9f13b54d3d27a373ea5e3f45054e3e7aa5c6f105284f54bbbc8f9ea9f3e83ea7d0f3308fa54a1398992769723ec141cfa48d364344352b074391b48dea7f1314642ce3f0da281dc971fd5b2d23f0d4a901465079a9232474b3ddea91)
(br 88
(k 7 11 0x11f09f8f98226a9126ca19c91347d050fa4dc555b490a19c9e641c83982599d71f166ef56cf48f9662b62a2724face6b190b3428a1133839f62a2467d20ea11227793eb39ac048f8877788326d0123e9109b83966ad378f93ad01246f309b83a4647d2375ab4fe22b2715b23236919fc599d691c7d3f0d)
(br 123
(k 6 9 0x2866a8a89aa3ceb1923a142c12ce6a49e2b01060ce51e3051597bd493856c5479936f997c34a98ad8a847b1d82244a2ce5671f)
(k 7 10 0x7d09b4fa54f5284ac9314c94225ef513f373e8f528536ad09f89826b23b3a7dea464ad4753d8f848cfa50a7cad0ca9e882b1d5356c7c44d5a9cbd4ff0b08f7aa1a27c9aa850e48c5713e4790777ccc305fe47c2d1f5189a91348deaa3086c8d3645483c8cfa2473545542873f842d46912847f9de47d2386a14569424cc54558a7c2d4610799a1d4335246898fe2651e26b2777bd4d701))))
(br 76
(br 122
(k 7 12 0x4a52b0a9add064f87d2a64aa6d5b1509128e468991e7f8a3778898ef91d2d152269593991d74438ef51cccff0110b3fe762cc8f488b34f93327294a2b6707f80a1699a2b3b2dcb29d0b3959222cd5af70fe42d3e42c6fa790746dde14f90c8c4c4b390cedfebb)
(br 138
(k 7 11 0xf9b09629f0fead0de3f87f4f9235050780a1c9883ea7cbb9ea02404bb17680a1c4bd76698c9011f4878387f56bfc8fa562571f808959fd3128301838989fd010fe7d56bac3fcae2426f8f86f3fdee20a58a427b9bc875d8ac9fe4dec2ad0fa8f8ff5655a50cf48fa0e7fcc4a5aa69dc04fe9b)
(br 130
(k 7 9 0x830fe9f2ec26c9e9f577312628f837aec7f1d6b13eab4839130de3fc1d62859ee4acb34c44e92b3fc1e3eb92268f893a5a83c7ea647dde21caba0e9b0fe83966b90feeb9594f1fe8fa6c1fe56eb1d67fc1e4301)
(k 7 10 0x7f9d6550ff809f485a02b90ad7b9762b4b95885c8878cac48caeccb4510e4d87f154658081fe83013e87ca0eb13dc7fc2c35a3e44d1f3f9fe48ddf015ca145c9ee13f131d65cc1c8395a4fbfd62045c1d0e3fbfd76950f97b9190d647d2abb09ca529ebe626f77f89f47c90bfe163ac77a16031d))))
(br 69
(br 123
(k 5 7 0x21b1d3fc489f21363e9d4ad8ac4c548a98a94f3fd66f5)
(k 7 10 0x7d2541f4f2ad284838ff8ca1a29f294cca97aa74244a122a2cc7d82ab62644c2b4d6ff8c83fbae1ab108f14789bfcae091899bc8f063d1e264e4b0d3e46ff35913146f52267e8899eb3383ca43d64622b494e626227397fa0e693fc049188acbd238392f8e94f29f077a88a93d486333b1193d6c24b49ed152183890c65fa0fda7a5f19aec8dfebb))
(br 62
(br 167
(k 7 11 0x44c54c5447c60c741bc9754c55463d454c56261eaa325c2852e6910b48d2eb935c048a8f945626244ad475157a8978091347480c1417e027fc543fd464551d59bd4c244c8eb05153e4eaf722a4063a21c8ea2a9f7f8952b49f2a5eabb091ae60e50626404908a3c8573079a9130a35ca27073e60a1012b4de2a4f94fc4cb49f2304ada4bfe2ab1)
(br 153
(k 7 12 0x1054547ca0a1f2754acb0a7c4b93ead8ac4c414f94be2675c1c8e891ae4eb41e6a0ad5ca27574e477a5656cc44fbac89c1e0a27d6141e2b010c122a794b90b45449ddf01518454f244d07489fd5622a5d9e53e2ed52f5)
(k 7 11 0xab8ad9cc4cf515ab90a341d727a8abc8d07899d4829058e84fc2deabb226075a2cacf92ce1a304b37abdc89828d732d8391341ceb828b309f59c4c13e858fbae1ab118241c9b3d4d27c8ad17627d5af53c8b12ed531521a9a9ea44c89c14f5408829eb392c8f509f42ac4d24755513b5187f4bc141ad2e48d1f41d47355c9051158989f75ac43ae6a23e9b8a9d55301)))
(br 55
(k 7 12 0x9b136b12a4910a94d8f7489c47b9629516254922ad0bb1fd1f1d53626ceb589051d4eb548838718fbad1d21a41ceb1348c043ae1a1371f8390d7b84d91e439d6839d41fe4689a3e8580ae456828e4689a0489a4602123235d9eef516223b1348847d3f01758548851d547012027ca0eb15c8ad1524f94f2ceef44c77c1d470112e47bdc4895a54aedeb33)
(k 7 10 0x101101aca8450cc4968a11dead4063a910fd25e5263f155089d4056e0b250c051f4fbac5688fc1d2a42eaa13140646ef16e91c7dfa1fd0147c80bbe3a28c4050a2dd5a9711f4b96e9d82ae41fd2f3bc5d4b8979de974e82590e7f3bd4624610f1b0f31522b13ac9653ef5))))))
(br 119
(br 93
(br 86
(k 6 10 0x10747c4a5ff1512f0d097cf4a58691b1872f8a9154a5ea7918630e1a25e9b3fcc38aac4252af2962e2943fabd3246c8fa1b2f84a54599334ae2a52507293154062e4be3e45e1b05)
(k 7 11 0x455190fe951fe849360fe9b8aa84137314f52a4ac9b13715508957ac6c21a7ac24c35096625ea10c397a6c8ba54e2255051364a9294c5431525699a36f54cc1c40a1a829623d5325989930c61ac5423d5293e452c5c5293e26c4554af53f92b4ed5e994abf47f9ea14a6187fa5c7f8aa6b2f5093346d2f167351cc848faff2328fa36f509f8c91b28315465097aa952ac1))
(br 103
(br 77
(k 6 9 0x1170c37ac8c84a4623a7ac25332f11911e51c048ca1a80b0e462034b2033b8bbf430c1746e3fc5e564ad390fd989eb0191c1c8a9fa8e93123b158b89ace49ec76131b)
(k 7 13 0x7ea369f28c3e9327b0a509980bd5466b00d68dcd50f0912f84bd58214b1d0d63dbd532135a591d8dc241330127309a5bd54607ac8cd625e91915959ad0ec10d63dc1c1eb4b35a8d86a10f69583d8d6c3478f521a84c6c8ea02fd4bae4277193d49dc5dfa2468bd2e0eb3))
(br 88
(br 86
(k 6 11 0x146b930c86946598fa46e1247ca35c9864b13e5996c0fb1f3b8c31f4feab22a598ae25f453f482a442ccdea38f897c54869098acdcfe9b)
(br 126
(k 6 8 0x10d25691b0d37011fe95091a1d86a1047e8a918c91f4ae6a11991a0f3312e599371f9c93923e247638bcd602b9)
(k 7 12 0x80c8cf90d648d1f4dacc2e52e3e4284ff154d8c30f935ae4435f291a2a9b51cbc7fa120ffaaa54a18a9151728586c6c4251586a0252d661f44650d9ca030930d42117a5a668dcd5055c8849ac424d6af122ab10935acc5596686ae50a2026b0599ac95a6e0250c5533071098086b1f52ac1)))
(br 128
(br 131
(k 7 9 0x50b0c3dccc1ee664a852deb234cd467513226c26e9699bd64626e2e050a6e9715849fc2662a8b8a7cb54b296f59184cbfc94932f522b094a88bd2c52deb235984cdfe61a13351fe4ce131513991bd5426b)
(k 6 9 0x11716609b52e3ef591a8c2667aa850e829354148fa46f55187a9ac3fc51bd4d71945eaec103fa6d4b918b98b87a9733311d167355cc5c4d8b32bcd6994a93345c618c309661bd6960eb4b4dc8d46fd))
(br 78
(k 6 8 0x1073f450c551f09135a764edea2cca35ca643f5ea8a97220ef526a7abf4519fb1550b0c41cf94891b4f835a5c358fd0f70761a3c475f23e5073aa8d721eca30f63d51d4553547b0d4333)
(k 7 10 0xf51ea991fa27e36294af958a32be0e09fac9e50913e997a88ea564c4fd4fa6536950fd0ffaaa653626509839594a47d1464f93699425eaa11fe89a522bc2da927d30cf230cff0b7134c89b46c8d96e122664ca5491a66a311394c1c48e92aca531b0fa7f8be1ed86424b38ba994dcbdeaad))))))
(br 122
(br 131
(br 93
(k 7 12 0x2bc5f116772524ce3f051234d4ff20241b0c9497e7a266832524d4d220d3226691d3cc32469935c0642a1292246823fccf45843c8e124ac7fa47014cacc909418f93f8d89919ec395890a64909744ca1e469b1359087d91a524fc7f23e95a467da08aca52a199824646af26626e467f849154a44395f2b0614395e3fd414dc853295)
(br 103
(k 6 9 0x12c6b2448326a84c0441880a2e461166795b0c61ae442c48a028b91a56b31014ad86146488a4a6aa380c8e129b)
(br 78
(k 6 9 0x97051964b323e48c51c7e02b9a09bc16650c04d254a2c1c6528088f5c82f9073340460a5c80a3d42c310648d1f2533f48445cad6699)
(br 128
(k 7 12 0xa58a39aa7b2345491a664e51595c4c26aa199c844252a4e5352974151c7c45923489862bc915993327e9988b28c4595b4acde919c9255a04b97c8facccc7fb0d4215f2354d358487fc8c99c7d3f23e4f55f2b4543789b7f95f214c9ac4d491d65420acce5427d5589aa849aae5464ac8fd4c1f499a5c8c488af26d32ad08f9186f2663eb9a09231d648d37534d6127f)
(k 6 8 0x94a12a12528494b08b3c932eba0ab44ad394a54220b394a55a0fa458eb2bd32ada08a10eea322a7d22ceb0b)))))
(br 126
(k 7 12 0x14614b85a3c8099e7fa6d162024559e9b4ccdc8d9d69984c98691a3c4ca6e2a4844ca557626c6b0d68f8088f85cac27f0116712b4f4caec80ab624499a7b3e464a47929e95a6616b30bb186b228d42274a3146615c8479064dcbc6789b3f92956576951064ee024da8c41901106bb5093b5993b4dc85331f)
(br 141
(k 6 9 0xc35693e4dc550b04a55b055da2b2b086ab52b478a123c990949d52b47b0d3b1313a2557615a972ec829dc95a3e6621a7f1334aaee131f)
(br 151
(k 7 10 0x212b728c4c8c322e6e95a3c4aceb8fa0c9593b130759bc919d6998f848e3e959adee67ae43ae3e9590d4ae2611595a3deead11d8a99e7b91589819ec79cc263e1030922a86a3e95bdd5a2a6ad4ac0ff1595bdc84b3d329b)
(br 156
(br 86
(k 7 10 0x2cd1f28d05079478a5b78fa47dd64248b1f486baceb1321691a3e0d72b14648d1f3f94148cd75d8991382c048fa0abb03eb052326e6e42d05436564a484a033b48e3e0fa478612f90d4acd6a511ec148e2605f3ca2c89a029920a7d21aab89f5198566f7)
(br 81
(k 7 10 0x3ac20e1691b3c4ca12425224049b935809ac833ec7c9198275c4c23d4a75847a95233ae260de6b11e41a9523212eb8fae4426462470113b52a46f789848ceb37932849dc84b1e3e9b23e2b71329f0b7b89da64a79fe8b4e809a671f69f0b2031f202134204ada449a4d4fb0184c8d9eb3)
(k 6 9 0x42c85cac9e93331def1f23a95c4c91a2675acc8fa263dd138481fd4a919d7130fe4e9ee48cd71f5c8a11d699101909229d13245bdd66b7)))
(k 6 8 0x42c48e028489f31e168f07ba3e3a8288f85cac4748ccce02a489727c7f24e9ea3e571322685919476023de12b3))))))
(br 92
(br 131
(br 103
(k 6 9 0x1ec84a0c53e1628b1795acc4ac82c6d1ec327298a5a9ea8a2032327aa2cad8648c43cd6124062e9b)
(br 88
(k 7 11 0x11f15e5984dc7d5a9510b51d668512afd0ad4a8a31fceb1671f42d0b0d2161752347e5647cb3a38519f51f5691922e26cdf1f7e891a148ba4625ca326cdf1f42e1b450ab3ea3e5992b2027f147330a3259d659d1c4dc7cde4851f7fc145994208332ce501083a3884c6c43b0e7275518ab2cea32170d47c8facd0b35)
(k 7 12 0x15a959849e859d5356a573130d044d4c317264478579467da0a2e21c7f23caf1fea0a2ea7a8e6a1474545c51a2f4f869d4b2887a0899a1ca39a92142d23504fd1469090e22e9521cbf3522e45e161369990c14ff0109b3ae3e1ec37a8c828beb72568f999394b485c348fa030509b2cd0a2366f51cd62e4b53d12b1ee7b054c8a323d0514246d2b47ccd869d)))
(br 128
(br 126
(k 6 9 0x26c4b93651c7c8f91f99a2e8523a85a3e47c678d74f9192b23b1f99837c762e950b1484ab28e3e26d1f146359372312e4db3c67a3e95ace2e4ad8735)
(k 7 10 0x11f44d550a384913618854cd945050b0d04dc8ceb8f967351660eb3f9744b9be561bcaf1fc3fa3c53e1a8ba8cb789c1433e4633c868c79aa3e6e0de9199e951171bd0b0d10a12f0b4cccf4acd44d95e0ba9d1acbe25c9d478c367c16563dca32829ca430d09b9f9d6998ab26e422471723c4d9d66f51cd42ac9b9fa4299c163ef3))
(br 137
(k 7 11 0x4741be1a850fe21a9d41a943b93a58c142172d4354a42dd6750a5a08a54c88ba8c52a3cea11f231464b93647a95ee0feeb58ab4849323a9334e897294b37badc758eb23af9998759f3052467c9d6a31d6ad58cbc1dc7ca3e6620aeb3e5631b)
(k 7 12 0xa3246ad0c395a46f32367992b568f3a7857cacb38bc2c9596611ead5292b030a955a9b978a526c29e6f4d91f2b79bdc8e8c34788f959fa20c849868f25684a6de6cf0b148d462b65e79875c6c5191e4bbccad0519dc9b2b6728d84b9464d9d69d799be823f52f1d65584fd3a6f4d858d152ef38b8b7294358a548d372f46e131f))))
(br 89
(br 131
(k 7 11 0x1d66f24284bfc8b89526a918490545532af1222be0223291405fe434455330175a745684dab4246964dc7e1213284c7c809bdd64b4859221223e9dc3e9bd5b4f0ad26b0191c25feb109b8f94b8494f21c2569e13d4ad3d0f237f89ed3c8aa531705167a874aa0299246246970957aec918bb177194c86f19c838b848a2cbb1471722a9920218491a65764d505255229b988912ec8a8859ac0612cf)
(k 7 11 0x2449f47c42d3e2450913e37bae3eb111e4fbdc8f8a585b3cb70a53092b45d1f5d8519f4eb0be9158ab448d7667a162ed0ba0851abc858a38fbae2efd2123dc6b0ff3ad3284a563a06b8cc266a46513227410d6679ee81c242c4489ac9da8e2ea0c3475849eb7091627d51cd4939273ae561ae260af48ab4a38bc1672123171464aa644ccc428c954cc748fbadfb01))
(br 131
(br 133
(k 6 9 0x3f9e4990fa3f87d47c4c8f90d08ba0a2f3916e993fbac3b9153e86b4c83eacb154a516ff2821ad32282949ae2eaf)
(br 93
(k 6 10 0x19c8498677052cce12579fe61a0c26d865f22e6188fccc912bc7f4361248d294153f7f914308295327f4d87d45d5e619294fdfe71)
(k 7 11 0x1f5291d6505593e9e47595e44d3d4c459e625d4da64a495986c241d689d069214645bacaf26eb2948af0ba9b4c9c451929425653581fd3657a65094a8c3255fa13da9bfd652267595284d0475a1235d662a252711d64da6426661ca4e20fe7d245326b82c04518836186f2131f4d87d4351314655bfc17d2eeb08b2adfe28cdec322955435150eb44cff3fa8c7f9153acff10d54e2b093fa6e6eb1)))
(k 7 12 0x11d18705113a0a12b2a1a11742d2260a6275cac3ad223acfa1fe631382ce48e851aa5094284dc2423f1d75a652a0fa3de3a1d699accacac9d71f8a82b3154ccac4fd324dc7e0af323e23e579d6994a88fbad62fd)))))))
(br 92
(br 122
(br 76
(br 119
(k 7 14 0x1b416483c860a1ac4b9644f6468f8e9052271d53ccc12da092d82a3b5b12d89c8e5e8d91d7e86d1135687f244a33ad752188c7c8e848d2c8e93a9ecae22cf2223f495a3f1113d88a83079092b4851f8288dabc41e428ea3e7f4aaec28c958392b2b323246cb8e883c860b01)
(k 7 11 0x32ccf40483aec20e7f5dc7c19e57a846099e8f47e3a1fc4bece6b1d652a3c83c7e0a3dd014bc4789b8fc1e832b12347e2240488c2d0e23f112329694f8ec2dee23f5d8290719f1d10e3795f012ed2a20f41101929fb1d05d8ce6d9ec4412275a76bb0523a4145791e37c064a5060e7ea565613d15f2b48e0ebb15e7fc047fbdc88a0ecf107a0a0a1d69d88c7e42b3))
(br 82
(k 7 13 0x5688eccceaa720e52d2b88b3c0fefd90aec959ee23aa38f9352568f1261ad2e5191f1f1de959be662ec679355091f2b928bb2825dbbe129523e47a0e434ef2ee1244cef43586a90ad0ea82a1a7ea4cc247c1bc96c24ea8f85889a566b0979be568f15a61a6dee2126725c95bbc7ea6c3ad3b8f9119592d4744ae0b25444ea8f67b1c538f733cce13a6f33c85a56a7419073f576b3)
(br 70
(br 97
(k 5 8 0x10720e88a8444deec70cf267212670583a22ef105446568e91b41d76679ef0d)
(k 7 10 0x2472b2570519e5dcd441d0567976b31de46d079a8c723eb33be2243488acc88bbca70911e548c7202b39291b41e120a5c05672533e3a2a4a2a72aca92ad1de59c24578cf63875a756725829bc7e8852b6362227921d0583939475055b88510d8dc7423f4556c148f91f115488f1fa86a271d20f05048d1e759ea3f117790b2032347443a0b0715643c441ee82cad068f13f82add66a7))
(br 130
(br 78
(k 6 11 0x928eb11f334996e9510749bbc1d60e25686c1d2a54907779071672567841cef0d2a4b35b9bc598a92cd6ea711341cb24be1a0b290cac6092183ccddec3)
(k 7 12 0x27f1d14e8f91147cba47e5a8ebbc6794eb307529e3aa923a7ba3e32d074989ea6aa291b3b9d54e33cf761c340a34ce0e678f742d015b97416f1f968b34ae3ac1378608eb2d1de5d84880adc9311e8f9d45997633e5641cb38097433e5659c764a9506f4988f9d55230d8e4cd011271f778931225b9073aceaa730e1aad))
(k 7 11 0x2cd4eab21acf1564999e950de1666f29d6e24a6f29d9e9d07bab58647c85a9d6e48453c34549dec391824d4ea91ee85a261bd2661b1d8231cc1679d45983abbcad848832749f8b728e3e6789eb050724ccf7791d1eead20e75c3427add527553886bdcad1de9d18e4adde4eb3d8711)))))
(br 130
(br 74
(br 146
(br 78
(k 6 7 0x1ff072cc83b3c9f9fa35ccb939fe33c95c05d6930cb41d26478f93b93f23ed744d0713b8faccdeb7)
(k 7 11 0x2950720e56b049fa0e609d53d1465b8b63ce4219d6689049bcd36598ad23e5630495be4b365bdc18459bfe0e1fcff6583fa642d90e909d42b556484874c94a616baec79a5653e0ecf11f56e1a35d4a1133fb2c16c7f9eb5df2678fd2668729e7fc860e2ec8524566b10af9595675863c7c75caef218f1f1d72b2d9074384d8999f99f1f0f675b5c4ccac96c1e4224e8ecac67899578eb37a256701))
(br 76
(k 7 12 0x498fe5dcac9e82672b909fd76ef15e3e4eb3fa17132669e8d745d215d898c5c3ac8457cae170727e5053f25e799fb311fa9fc851203faee42d71faef52877a8cb76088906744bf5664ad1707f5dc860f1f1de95857cac8fc85e64aca2c5c96c860f01)
(br 132
(k 5 9 0x65ac65eef15a85c4c5b8127612b5df5b22e295dec197a371f)
(br 139
(k 6 9 0x1ee8fa36a31ee8fa36ad2268f9133be02c11454ec5592652b5e3efd05da266215a9b296bb0ab24e962c275a2cae3e28a60cacbb12b86a62ad85898ab60307)
(br 153
(k 6 9 0x27495a253130412e75a3c308df1f79c0456a56275f31319615b3d9792b47465c7dfaef2624792b25690b2e3e44c95a3d1f02eaaca595cc4c213a58a142c49d95bf4fb07)
(k 7 11 0x3dc44ccb24307859ee11256a0f0d2cd218fadc35de63e5968390a21707568d741d829311b41d0a46c95c1d5ab111335e363dd010973bc7c8fb5de61d4932c59647ccb2025d07f58a160e162cb052bdd0b33e568fbcc2c49d1d63f0719e58bf69e7d))))))
(br 78
(br 89
(k 7 10 0x41ca303bb2ca358883a3d4a7d24216f015192116eeb04dd6e3ea39288fb5dfa24292c04d71d72b839bc92a0e3ad1e41c8f52892cfc85a971f5ba9c89917838a9bfc6f9286f9591725b1319688cad1f2261dd22519d725ae92522683cf5f22766bc7d2b06f80a3e85c1e4299)
(br 84
(k 6 10 0x1131f44752b44eae44e36a7226c308f32cf3808f989824d5b2f32dde22256d2480a563fd773d83ccc6190738907436232111b4ae7a5253d89921808a733e1aeb)
(br 119
(k 7 11 0x28c4ce3e8bbf48bc4499b2c1ecfa86c1c96a724747fa6a7b998c31823e522809ae962be7623f2f41c5398641d3999a3e562659614f2f41c7b32d766315a4c91e1273365899256fd7c92d2565dcf49eb0d823f495a3c2ec5b95b059e44c80a6ccb2ee0e59)
(k 7 12 0x1e63dd1f2b2562dca723e8f1328e79847b3c3e91f13959770704796e51e371311b4ad33899af077c875ab23ad0aa719651ac45688fbcc8fc6d07379273ae4a1d70728e2e932168f94b53d3f3ad4eb729e75b3e1a77))))
(br 86
(br 84
(k 7 9 0x25a9712d85abc7515ebb0ea2fa16444b6a717617c75236959bd4ec323e42d1f4485b3ad4eb71de29e3e174618eb53a34538be859e853c348494f1f44861a2ea09760241c5154f0d27e14f45838a09bca760c7cea93)
(br 99
(k 5 6 0xeb1314a3ac342961af703aade1b0123e519133bd1f11f8bc352eb1)
(k 7 12 0x176d716253c8da0f1729cc320e8dac8a73dc9fa8b1f88875a5c41e3ea31258fa441d4eb30ce27f498a714e8515b11b4b539fc42d62915bc3432d019384baec6ba9c8f20e939587d0f68f99a3e4ac58c4d1714e41e2f3304b513094ceb69fc7e922ec97a9d012231f86899b2d3f1823aa9c958c141e2e4cd3f3063ebb21a3b8fe3c92b83ac4b2ef)))
(br 82
(k 7 10 0x1847547cac9b44c266561832b6792b58bbc8f92b21667c1c7ba3e9b8682ed1f88bbc257492ee5a3cd1f2eedb0720e1bd06799770d44aa444d1f19f2b888bb8386f33c6787d3f63e6720e7eaec41c4ee429a8a71be92fd8fb5d1247cb70eb6ba563ae0e851074191f6ba8d62b3)
(br 70
(br 89
(k 7 12 0xcb09b92c045489925dae0f257c96028922e7ea4a8386f06b438df6b28e37c1d32494996583b8d642cde8fa656eb11fa0df172972583b3c8b89ebbd0115f2b0fd37c7c7cc1d320f643a664abb095a162235dfa47c7ecad1e4ac899d72583885cfc858d7a5c7d6ea7)
(br 84
(k 6 11 0x12b23de701202ef11780c1c32d0930e7a41d1730e029323e7792d4d5454f60e65aec41ccb3e8c141e3e30e1a751862ed013ccba4c5820aed253d99c7e228905b3ad1e43475cf50aa7)
(br 99
(k 4 5 0x2bc67a6c958b78989977996b1)
(br 119
(k 7 9 0x1330bb9d9177cbf4304eb11266cb11e45c99c84fa86c1c659075d8fd41d9e41e024055e26486c1ccb589072229923d4e63176658bb33e0e1964caeccf4053647c4f52e992667cb2d621d42160e7ebe54e59)
(k 7 11 0x13520e9303ec1d9eaf093659350fb4783892d1daeb10fe48a9c2c5ae3dcd71631314fa394e1fd7645d9e1227d2b33123e67077c8b7214798f747ccf92a2e3dc83b3d86ab24a3dccf61a6c41c8d8eb92cd5114293f53d1f5ba9e1a77)))))
(k 5 8 0x31cb323eef0cf45d1f7791f33d6641c8fbbc8fa4ab358cd499859c1d255888dc1d9ef9))))))
(br 126
(br 82
(br 119
(k 6 9 0x28ab10a72763e4ec9d99d9f1d10d588892c63ead13a274898fb5c2e86bb293a276a5c7c3fd1c3d8ff33909454d5621fcb12252abb)
(k 7 10 0x47d0b4aca789531d9e2c4898fbcc538b122ec78fab429e9e95a3e1374f22f1f4a88733d1f59aec2c52f51d7667895ac4263213f90ebb7c8cf1844ae6a8910656ac443a6621e4a4c88314e2ebb4a8cf42d2b08767aed67072068691947d3a07f20eca4ec8483aa2875d886d4451a241fcc2435174d512bb4a917117476960f6bb2764251c7d66d7))
(br 74
(br 124
(k 6 11 0x959e653c4999725a3865bbc55a570799ac443956276a7ac4f32ac879286b9df338b87f285312cc8ba0ed715e4c53d3fbbd32bb1e645dde51c9896686aee0ecf)
(br 142
(k 6 10 0xef5daac3ccf69322e275decf2a20ab959df33167250cf2ce962164dcdeb31780a345d859aec9db3dde11f4ad825989b67974358fe5659e378cf499cc9584d95e6b2ec7fae87f16e6bacc8e0299)
(k 7 10 0xb347cef25f0725e51d0b9087d436468fd3c65a3e8384bc65df332022cc9dc7c809e65d8c8969744da0e1bd5b4586c5c4999e5d892a4c79b3c0ae765094f92aee7a45d121573308fb3a9690c9490867a588f99eb317808a78ab8fc342171786a0c99a4a8bc048ba3e53c80c5dde29ea147c5d99eb38399c83907998ff92b2d6335)))
(br 66
(br 124
(k 6 8 0xef23a8ca2ed714697843cacd721af39ea9c4668e41d17418ef0c69dd1c2ce0e86cf65625697c35e6b11e6475de51e0ecf)
(br 88
(k 7 11 0xc705f8fbbc9c90191a5692acc41e062b30159919445de6d0932848fa45de1671f15635c5e03351719a83ce464bd2bb5d149192b33e6b4f538f333d8616759042cd73715b1f15b07acd142ce162ce3e3ac59c2d07358b84aee34f4ee4b0d)
(k 6 9 0x1667792b0d74f86a9c274cf838cf86b0c5461a0d6451674b80c5c80a5e35c6ba02b39ec9459a0245cef5184c99eef97c7429d6622f1f33dde1d69333c51443cf51aa725691a5e67b0e1b11)))
(br 70
(br 146
(k 6 11 0x10d2470321a59cec83bfc41c988cf29e9f010a79eb5e062c58e29ccf10e8baec17667a1c799dc047fac5673525f1d107434b35d8a39ff0735d3a0cfa3c1e7a176a39477f8bba7c1c9da9e7fb2d62f9)
(k 7 11 0xa742d1f869df110bb45e0e86a7af911783a02223178fac44cd1f16629c062e539071629ebbc8bc049ec35863ccbb35c869f229dde59cf4484c63b9670115e55996b13e93114f3d14e21ddf0114e3e46bacc53bbe7a10eef809f4ca2bcb1035d1e9d77ccc869ae2eccf4360e0b29d2addec31de0ceef2ce0286c5c2750e3ca9c8b35))
(k 6 9 0x1de5d0cf77890a65671d22e45c33ddec3888f321acf21a2568783b0df2404cb58cd419e83c0c9dacd624bcb38e82c4875d9ff07099465079e843c1e66d77cc9431c3ebbc4ee1a63c9562ad)))))
(br 134
(br 82
(br 103
(k 6 8 0x2b32b0c3acaec7b8a746d073a8b341a143dd8e4952a255068f0a723e568389b23d524a8859aceb4ad8ef3)
(br 123
(k 7 11 0x13659a8cb70d65390331d1e23d369c86d31e56752161bc899d93695a0cbb1364451e4952a0ad96e768f117309869b63ab44bc9da5e12a6f8ba6e9e29c2126b63a3e6e8f82a4de9b28a92a3ca58f9a2a9e56f3)
(k 7 16 0x41cf30ad41cf3a29073ccad36cfc839fc0831f47f3b45d461d58e4ec425467548e5e2ecd78d85da2463a6e4a22459a9c51c5e224ac752ec92a2ed783829d372f0aba0c6c84a2e05196cdf418da0e4754145e4a951461466b58b1d5a22e92a55e71f256568872ae0e1763a8bb2b557070de47bce9e2b4b35391b1770723a14e6f17eb2f30fe63ab62f0b)))
(br 74
(br 88
(k 7 11 0x283251230de3ad0748cfe5d8492341e4acb0771fc6b1f2a0a76799761223e9120e7f92adc658cf45e0e167072dcf711ba0a2f0b48a02494cb0ab8fc6c2cd172ae3f076b884cf48bd14a2c949fa4647e0e4bd05e6851419fa0e1fe4648e120ff5912e14cff230fe938b90748c4d9d448d364bcec41d2e4dc5cdead)
(k 7 10 0x2ecf345c3cd77091126797652e032521232c8599f1b19e84bccba2dc9333d0a2355a0d63f9768d1ee3de02b724c26de653d2b47b3e4b1d1e665a4a12b49b2c4ad26f32ddee3cc83c5c4ad1e3ad4579c959ef9))
(br 86
(br 88
(k 7 11 0x20e91a4491a8cc70a7448a7c1d3f419b41fd1a3bd4611148cfe6d246774d8759fd3a7507f29c9d9569724dde2dc88a5c25e225bcfc12cab8fa2e88a17070f35154e46cf34b86f51c8cee246a325d8e85)
(k 7 12 0x12242d0112ef722e1dd2ea742861a6c8d2dc9308f5b86b14e7946c8ceb1d22e498f761a4a29c7b92f08f9dcbf3d5454e8bd1431e3e7bc951a24c8f93f7bc9444c49d163e7bc5c28e3a48e2641c46c8e8a0ef3d23f1375a9ceb11))
(k 7 11 0x5049199f1d186389e648e0ef90cf8b883add1327a95bad4f1111b41c67bcd861ec61a3ccb2c483966a39c8b145ca710e8b9e667b0e2335282236cf5398620f1711a43a9cc33f877c1c1bd62b33e54619ec326b171e63a9f21bd634175a142cceb8099e43a5e16e4999e778e85b9133acef1f27e59bdc75b3e2224653e0e679dc28cee5b8a33799eb3588b11767994195bddf325))))
(br 86
(br 142
(k 7 10 0x35c5151a30c933a865c2c92933014acac35cf74985da6480a3460a4ca54ac5c1e7235389292b234792515ef312379a4a8f959010ff988992aca547bde261326d2edaf0322620c9b0a54c9253aa3c4c982cb7b889a3cb71ee1ed2a9980b1c2031f46932428bb404994a88ccbc80c8cea2ec97c7d4aef)
(k 6 9 0x11e6bc1c809ef170d75d8578fe95808279133fc1c294fed758841cfe29c53c4cd736cf4f788c0c889ee47e02246cb12365a8d62c7))
(k 7 10 0x1563abe423d5259a751f18e23e563062f0b25623e324d84d91ec79c9032ccc78891709b47c0c95136c711eb392bdc45d1323295a75f28f8b3097a65fe8bbe490c0d76d723e33c8ca566b1ec9b0d61fd2abb4c92b33e3647c90b3e22ef))))))
(br 122
(br 130
(br 86
(k 6 11 0x849271f1de0f2549d4999529d2168f89ca051199a248d8aba8a9ca0656a74f88fd042cce453aa5265f11f639de29e7223eef84a9424b337791d2ab2f4b52b4c552c3)
(br 78
(k 6 10 0xd7236a70996591b11f3926447a254e4acac4782ca3d3226a9fc6c446568f2671f53aa49291644d1f0da75cad4e1b4eb24a3dcb675cad32b32d29c8bb06b23d4f2b8889ccce26133254ce3eef)
(k 7 11 0x18e77aac4f91e859ee4491d49aa423f3f0be3acad521b5de47c3c9324c5532b8ea9c2667a8086d3ad124ac9fc754eb30133bcc95de6d53a945063e8d87bc248fa1280a664a14e24cba4ad02890bb77c24a902ccde499b4e624c5d43a667a2cc49aa42cd0b404bb39895aed0143a645dc265a1673f0a74f94a14e935482b2499b67a809cca54ccae3a95)))
(br 82
(k 7 10 0xf72eca733c539354759f192b2a0a647b8a789884a5429e1684d644ad4ef79aa7c25576a90ea2235d0eb1d898a3276558ab35c4d5a069678eb1d3f47bab51ec71418991b465fa232d74e8a0c2456c44a5bf444d4e9d8f84ccbc6b8ab568ad3f54f410ad1faa7a4c462a0ad3fc4445509a09099aa55764244ae5f1520e84cd4a5a5650c459eef)
(br 136
(br 86
(k 5 7 0xa71f493126619026302fc4cf74f9d444d1f6391f0a33ec9d137788f29c5047d85c4e56ab)
(k 7 11 0x2a4c73bcd70997bacc77a6a35c54887779d4daa70a931d425389fa9d671d10e5593232ca73a84ad571533c4f532bb099959ae5d8a3246fd0fd28d1254cf4eaa77788914e19cd744892cfcff3bd7699599f44593244c7bcd54e22cc332c4cdee1432b43a9d521767d19e8b26467b0c5d854a1d133aa9dde14e9f13e458faab12b2c8f73992b20cbb3ea65669d))
(br 142
(br 149
(k 6 11 0x67a9c4550153aac7d0f74f95667a74d3590f75592f67c643dd3a4995614f1314ef74089f46d2f3aaa453942598d70f72cacd3a1eea70de929fab33e90116635d4e7d2168a959809cd2a99)
(k 7 9 0x33c758fa26a11ee217392a4eaad0ea67a542b4958f91b4bcf7539ae1ee4aadc7ea7a24685a9d2a55dee9959cfc1d54228c42d4ef74f842d4e4eaad6629c539869d0cb559f4658fa29d427554847cd7549d49f33d2b35))
(k 6 11 0x2ca745d90e6ba546b9763a9f44f4f7598438fe4faeca74a8953f6161eeb389cac519fa1467d3f62a1b4fd0fd3a9f54e4f47fa5576ef085a7c3eaad962328fa8dae3dd6619f0b42435c9f8dbf54f35)))))
(br 86
(br 82
(k 7 9 0x115414464da4569222aa7409311071f4ac5c7ec0c8e9fa29e0a3f429cf3054f88b2547eccc518955d9271f09522c9fa4c562e20abb81b5c2ec8fac63208b9bac64a23f098284dd1629d3f4946420a8b9984ad05053888b9bc262aef)
(br 107
(br 130
(k 6 10 0x4acef12b49a2c2c49394c9440c9c89e9e6b32b4f91f13f95c0d26a724a989318aa3f170949b60612b9ed65dec3129929478991f8b92522693cf41eca3a5c7ddf09)
(k 7 11 0x12b8a8ea147151fa849d58622e9520e7e8a92cd1798c54212955d9272546ca43a884a7c84a364a2a4b33bd2f11b77a8e2b1108cbfd5212afd958812348aa7c5192a938b89304f96e7aa712abb81c74519174252a4f87f08184a8dde425665252914e1fd3e40d276d1267d09594c264ab1))
(br 97
(k 7 11 0x4264a750be81889a3d8e1d5531d2c46392b54c144994e23437ac4fd818a3093aa8bb98c1553071133fd454248d206520bb1fd1a1fcbb158881d516591f4ac89daac543ebf5622741fc4f66692a56bb4596420a3e0aef)
(k 7 11 0x8382ad47157788abbdfe45c77aae27111de0a72adde59c464a08b2adde63c5428cab7798e59c95fe41d032ccc707545cab51bbc4eca72addf2584ac492a26959092a49314554a36031d031d9659c962209f3a92b195892b0a99f81e64a9f95c063a2672b152262a78bc1c6396654c060aeb))))
(br 126
(br 107
(br 74
(k 6 10 0x13d47d15406b2791665d92653d6e53ca453a6245e828285516653cc652891254ad3d5388bd2d761de95cc51d14e5993125659cf4ab295663e47d1d80a645da3a1debb8b8a7c953d11a9ecae2af9)
(k 7 10 0x1f459a628922a166a39a828e929ec55f2a10a392a3a2cc27cd244a8e6b0126a94929565321f5f226aef2322de4af9978449432911335142f943892c5ca5a36ef129809133510792a32f951a0a9d03ca2c41c53e97153ebe47ca7e4a4bc8750883176870f353a2c4597451a7e32a5))
(k 7 10 0x43aec47e56eb23a2524c92b58bad2a26a47616255358fbad67011565888aa3e954f83ea5576176959f5010d65d93aa16181f62b310a72edf22ec2ed3315988b12ec5dd66329513e53976a152bbc23a5dc9492a744656224abb43a543e4ea589767d7f9013e48facc47e56414954fa9c2531f23f194aac5d6cb))
(br 130
(br 128
(k 6 8 0x2a48fbbc8b8b128dded71328b8ff3ae4ab30ef6192b759352a4ef65893a0e41e4aeb59883a4ab31258fbbc9aa769cc5dae9d113439132268ecac92acdd64d4ef45dae95)
(br 74
(k 7 10 0x3fc92bac7f91314f2575829e57131333fd3e3ac93959772543b2c5d8a725ebb8489f14f2b4391519e5dc954aef1098f8a514a51c54fe28d262ae995d94e25af94247ca12bb14b84c7c2ec934692b8e93b29928b72c4599626f0f95ba2c598bb43a645b976236872268d96d6259c248fa369591d25e8dc24a22af132af2b1331bac92b47d2627f1b75a9e7ad7)
(k 6 8 0x52be44eacc5293ad71fe759094f44f97731275de13e59c94959df31275960bb77c243bd175191759cc5ae89)))
(br 82
(k 7 10 0x8c9064c6564bd767d2324ed064f8f9959090fa96c65315da54b69093e6baa10f9928f92eca61f4227337ca845397695958a714689a74bb8c81f4a695a0f491074aaa451c645088745c43d3c3fcae4a4ec8725ef30e24ecfaa38cbe62ad7)
(k 7 9 0x1fecb1fe61bbc2c6028381f4cb25465f2d70f913e5dbfc7c942c3779136592523a58c0454c1c1f64a0fb2f3ce32f96bccc7790e0fab3101349013ebbdfe202ef618405194fcd43291283c5c9aa52ef24a8cbe5aea3))))))))
(br 122
(br 96
(br 94
(br 89
(br 78
(br 90
(k 6 8 0x449a62b5911ef92267fa1608f2cd662b390734791d29725485271fe56647393b89916495224df01)
(k 7 13 0x1f283224288ca0b3152ee324850f3ae0a43c35c8cbb13987c7ceba09bc35cd63fc7f9ae0241cff0be37c3d7621f39466168b24e49c9ea3f210e6f72891d5554124a44d0b28e4e87c14f90831dd22414f739c66de23f0543d1544c47dfa7324287b5eb223f217595512239c649ea42929274850f9cc160299))
(br 93
(k 6 7 0xa112347e129509f8594f919258fa6448895438fa21c6f45873242972023e8cb4060a6f0fa80a1d32ff)
(br 123
(k 6 8 0x12b090cb4b9f448a64438958f87721e1e254972fa0485a5632e121eccb3e9128f21e8fa5643d2747e122dd2543c40a3cfa2256aab13224487196999c8732d499184a224b1914f85997393ea02ff)
(k 7 10 0x872548f08787aac97a269086bc84faff28241e6a2548f2aea62adff1f21e27dd60fa8f3fd4643e3243c55a7c526969e93589a3e124ac1a50f4588f3ecd44f8872129ca1f0547d4c89bfd130b0a39293b4f5358491244c1f66a871ac1ac87929474d6125aa255624b3916a4fd3b51c5482c9c1974747d1235c85ff01))))
(br 107
(br 93
(k 7 9 0x43ccc4a89182c9c8fc84908832de1f5324e20c8787dbc4a93f3bd2e4cc4ab0c4f64299143093f93f12b0f43c6c87a2a08930e631b4569646e0a22c1f4cba39230a145cee02116a199da40d7014c933438cb45d4e42ff)
(br 78
(k 7 11 0x21680a64414879cad4379333f5214c87fc2d16970b58a8893e52a454919e665c04ff46e424849dab68fa172716a4664b1b82a7c23f413784051e6b4c905484398f61dd534fcd7015a90f49c35c548292b0b45adc4860e87a368f84b10e7c984548f37ccf62a0f74b1fe87a2e02c3)
(k 7 11 0x2a42664b8da5c8d9fe9f1fa077a5c9f99d66361719c985fe13e50a1d212377f26e8dcf4ff151524141fd3284a556e1d51b116ff4b839c24226373d237054fc2c484955b90b11624f3d859953e0b73fa550512316f275a9ad1e2550504b96f3b52d1665c85ff01)))
(br 101
(br 93
(k 6 9 0x9ea76ef4b90e4fc6c9c89f21d3227d0f45a7482a423f88b1f480a750e1133124a8dc1498a553eff)
(br 123
(k 6 9 0x1fd472515a53c51cbcff9c9353fe0220321b39ac1fd223fc879fe771413a8c2c75192e7d0ff294fa256a54c892a3b3b18e54ccd2b3790f0de7fc056a8f)
(br 128
(k 7 12 0xa34cc27c9721e46990d68b2d444a1221c9128e895a90f24e87bbca39352e9fcfaab0de4ac0b2614e9123ecceb24c45d226379de6ba386f24e87a2c549467d9ab1c358b0c4c7d9a90f3786b16a871221acde3e96aa391a3c4e6264ed464149aa76a3878a3a245593e519fc6b9094b48435c164eff)
(k 7 12 0xb510e610be3f9de6b20a44e3214b054c90543d6a8f0c74b9562aaaca8ea0b1cff4f8792ac21e669f2d51e18e971fe9f05d3fcfaab28225e87d65233fcf2a307f9f546b53f8a311e3ccd68b1063591e9906b3f90e47ad53b1521e21dfe16a3eaac3fcfaa33f8891947f8c74f50544cc53e2a4a5052c24ea449f4a9a564fa648495320b2b9cad51f0b))))
(br 80
(br 119
(k 7 12 0x61ce5190fd4265e426264653b1f07fcc4acc648dc252abb1f231e72272799acbb84b3c9792f8ca1228c619ff2f0a37f8a391dc6720738d86133ca3358f72f48eb216a4ae5f450ac9fe565dc9448d0e51e2631e5e48cff51ce5f223c28d1e639ac20e7d3faacbba0c548aa0e48c55c3c454d655c1eb20965dd645da13314d52a3fc2731535c8c3d956a5cd54701)
(br 137
(br 124
(k 6 9 0xff23cab25ec718e5a88323d8612c83458878fe4b21e5d272ff99a74266a3b1e429e83fe97218383fcdcc711651cd6ff9cc046389d31c6198e4bac8c723e8ecf)
(k 7 12 0x1ac75a0e5f59075276731d13e8f91597d0491a82ac9232364bd8f598a91542c55bdccf8c93d23a8ad653980cac31c27e663fd461ac35a0d8e6107f558cf47483639f480a2c4cd3a31e022acc77b99ec39c93918e9cbdc30d1e1455963b3c63c0613350b7639fe1dc9727e3631cff0c73fe7231eb27f8a83aaac63bac7f897489adee27cab26ac713935bfe02202ff04bacad447d06c34e861a7451b1d9f21))
(br 131
(k 7 10 0x1ac832ac7f92b478849fd57150c28a8ff4c91254d3f2569fcf6730b1165a887619332d4548834bb0e4225ca9495f29d04e516c34e91547b3c1872520c5f9e89d3fd2a12ec30771fc6792aac1dd871b13345bfe42bb14625c872d42f90e8b13548d0ec34e851a2c8a9ad1e11e3f9ac30e6aa31390ff4b9aa1d561565d8459334b35c85ff01)
(br 143
(k 7 12 0x4e51b0eb46e7325232fd0c39a9231563dcd5ee2652a2aceb51c045ba464049548eb2a0c242368955bfc264b530c7627685a3735298ab30e568f24aac8ff4c9153fe424ad0b242ff9c8890a34aa644e546c38c84cbf452c5191f33acc94a3a467f932ac851b1e6b39809474849292a5da0353849ac2ed0ba2861cad1e256c34e93b25f2b3ad8e83)
(k 7 9 0x3fea648d1b7cc541ae12f71523de32849539cc2c8a851a2e462129528e167b88abfd232729ec2cd701033e43017990985a0c8c85bcdcab23ac78083de6aab31d1b8783fc051542c10f0f61a7423b21809598a897b3e1ec7418cf2329c84a9fdf3151399ec2c26632f71f24c8d621f23438ab7bc051f2b)))))
(br 86
(br 71
(k 7 9 0x273131ec2f9866b1863ca2628c619e4ff15113416122327522682a2516113133ec2c2b2a344e3227293a260b0110134835cacde46495c04fa2271941612f713b1ef2b37889a03270a38c8f3153e8acc6493a270584847c9cc4cd74b4ad86cf)
(k 7 12 0x12f42c13982b1e022adee1058099ec741cac464cf3b8b3a8c4558e8b1fe45a129735863a2c3ba8c8d897c5501272cf639fe973ec4c42d0133d46202ff4b84b93545bfd76224454be8b25645a129755c1c67837c645dd062a33c4bc56aa33c4bd414bc55013ebbc1df594252e4f8773bd022724b9acbb7f84bcfa50612970ee2b33b419014648c8f339424c335a8d8e113404ef3ea5c4f87d4ba25571f))
(k 6 9 0x1ad1947c27cb61327f274f63cc47ad47ca8cd7150798a9153f632257157cb3c47839a2a5b11e4e9ed3e4d5231ec82a3e3e49935d2d47011313f9317f8ff4f93abb))))))
(br 124
(br 78
(br 107
(k 7 10 0x9f48c27e4ef3296908a399bfc132a3246873ce03190b711e992ee4f0506b2edfe1174b4ac22dfebb90c1c97a7230d074e60241d7641d2f24e9ca8e670f13e28c5394649cbcea20ca7174a327e7626622d4f2f296a34392b48445a566194e4fccc3f9de4fa8de715)
(br 89
(k 7 10 0x9da8c91a56254a39da0a6f0ba8aad43ad1ea714e1bc7d29cc6256a782adc4596a4ad0f53aac8283ec3e7a1072ec845ac4ca5a763be4ea32263be4e87c160216f212425aa1f2f0fb130f62466f3ea8e2a99)
(br 80
(br 103
(k 6 9 0x1df270c32e90f2b0f395c550f13995845d2c61aee430707ba383dc7423a9e9ccd547259470f6b54e62230c75a9cbb13)
(k 7 12 0x3fd1b3cc79cac46d0e43de7070d64794e29e7d202b52568da9cc60fe87a9de6b703b8d73383835bfc7f899de41caec4c51a2aef4591b53cef43d4eab21e29cef9082ee7f0744d0f9e8899137f9df212724e66a9188795c3e023fc43d4e1525d92f218390f8997c43bbc43d0e3acea8f9990f2367fcdc87cac479e64cd46ef23a2e8c711ea33ac4e2ac3))
(br 83
(k 7 11 0x3bd77210f397c54afa5e4be8f1b2460ff0189897c851579d9c89855a5c83cf45b8fe379df01909134acef8d9352140ea4cc668a9eaa5398790f44c4f61f2f08b89a76a346c9e8b543d2fa794595bce2a7d08b899454ccb5958ef0872029ea73052dcac8b87891c4d0f758633bc82cac9f456368f)
(k 6 9 0x2ec5db3c3d8a33591e5db0c7783b12e43aee0e8985da032b203131e65d90128c90aed323cd86ef3589520a6b2271d2370f031c15872b25675b3c3796a52ca5a1f2b3ad8644c872c3054cc051eb9)))))
(br 103
(k 7 10 0xfaa311596ad421e99c1e0a4f51d8989323c8eaad6ab912f4750a22b2b102b79d71335844e126d4751e2124ae2af324b071570f11e3ad0225d57133ea9c938929d501898991274bd7275093a1e75a15725d9e8eb11589aac878b590ae430cb589b1e3a44d3d119455de28e26c71079e81de731189aacfaa1)
(br 93
(k 7 11 0x2ce5a8706b13ecb8d8b31671d5cc1493a465585d127778b321e1e995ccf40d66d8d8a725c9f21cff658cb3bc8290e59087369ad723bc95a0f1d25683cf542285aea524e919214b52383967087c760ea12cd72286363bc496cecb2cc43cc2d71666bc75fe95)
(br 128
(br 62
(k 7 9 0x28ca910f639fea11457991e75a9c5187fa8cea3fd0e79a4c8986bbac47cac3f94f133187f35c9194595a9de6b71231ad4616e7f3bce62cc870b796a548896f13478509aea30d64b676b313b51b2dfe990fe1fcff359de3fc6b5989323c839fcef276ff43d9627a90cad1343d4eab)
(br 90
(k 6 10 0x14244d1f274841cd321073b8d6995c91e23c6b4a9672d1325c94e20a851e495226994787f27c939d68f126b931cff509671d)
(k 7 11 0x10524f131665588753847a7c4594eab3a9054c8a12cc4566ea7132b92ecf42e4b3438479ae59c3e0b2d05cbcd4e50932558c713e47bacf22ad1589847aacb982c744f96e4554e41ce613261a84b35c92712b83c3d1547859ae424e4e8aa3c5bbfe3a1466b18677a4a83a3c9b9fed70d692ace5a95)))
(br 83
(br 158
(br 62
(k 6 9 0x48cf33ac959397993955c1c90c4c7983ad1c55ce6270905b4784ee6ed7196479d6462043aa3c8ea72ab898812ade71512154a7228e2aa289da57155151e4543cce5570f)
(k 7 12 0x495130ba27c8123cab156f399835956813fc5489bac6b8c317c8747895a3c875592f53c4748c5d5cc3c35e128a8879d76f1ae79c550242479c54e622709186439530f23b1547a5487a2a43d2644c9da26798ab3ce671511655c3ede48c4fc4c9cc3dd6a5))
(k 7 9 0xd71e67d1558dc143a93eaa82ae6a753ec4c9b8b946c8f82a1e2aa812e487aac2aea257539214ea8f1421d4a9444759851e9f89c74979468da264187f28dae4bde613928e2737226ab2569787f23c9f89c6e3b15))
(k 7 9 0x28d3d15611e995ab2c4a8f35189523cff52b5ca1065a654623679bbc7fb5d4a44d2b1e6d75b8ef1fecb559f48da560a3a5bfcf36b8424e221c9947a94b51fe27d1d8da543cd8e3fd465a90f559f59693))))))
(br 130
(br 86
(br 119
(k 6 9 0x3b94eab0694e88f61a122748f8cccc2ec44aae131f23249e7211f1307b47c9c96a8b1f84b3c9389f0d2ab30e56495664b63f01)
(br 149
(br 156
(k 6 10 0x2661a53a17ca51ee999a51e3dd3340a7c999d6878a74cd3e61aa44f90b3dccf408a721e9330d534508fafc6ca7a1e1a4ab30e022cc8f8590f495ee20c5aa4a61a3d9ec7)
(k 7 11 0x514a520443d2d44aac7b99ec7034a74c711ea9998c767c442ccd227cc313e69479354b4791666955861d646963823d2661a55722e48f08f34a7c87a5aa2b0d5301054cbe9f25cbb18e5c986a99995549541939338d9331d68b13e24d52a730e8b19))
(k 7 13 0x2633330c98a9c8d91b4994e4451b61c7c2d53ab305f23e668482fc6e3e1fe6f6591f46d4e29d1347d8623c23def0922d6608f89ccc2ce732507565966479ef0923e47e36a714e7f8899851ea523647e1e758a949d1b3684eb2d1315f59e268f156466371f9997c85b5d3f3521613f0b404f765847b0c4fc2c4f987010999850930d1ecf89846e66610d25cad447b0c3ac263ec7)))
(br 78
(br 89
(k 7 10 0x85a4ab709cc2d6e8b10f65890a1e9c9a443e0e89558eb119a29d64e61f2b11f95a97215ba9c448819c93eb51274951f8886f1b49caa6028c888a724f603272032d778f71530f1271cdee75c6475c443695223d1f1bebb019583fcb71be4f01256f72761dc6f0de7ba5c7e4299)
(br 107
(k 6 8 0x12711953c6c8ccac808bb8cbbc458ff3be8e2642ed170743c4596a4cc9e022d4c329c8d92f77a663f21)
(br 83
(k 7 12 0x23e27241479a417eb68f91e892229ca3646e3e4651143d452331b26b394782451e46e3f194acac4ad3f8d92b4d61e46c4e5114f8654ccad1e4463ea912b47e029cbbc3aca99592b8d93f4bc95266ef3584aaec4ee361e65fac8f380d74839e64ae5e8daa63f21)
(br 101
(k 7 11 0x87a4c2ca7c52a3c5c94a27c4ad262335d4ad4a8f99b1c52a66ef1262a43bd1ea5998ef3fc2fc3d768b06b908ab21dde2ac931ad8e2951eb509f2c832939405112caa51e26621c9f1567f1ee999dece591fe6b9088793b51e430123290ccdde99)
(k 7 13 0x11fac9530118699c6423d1f43d8616e61c7c379868f8c9070932dcde1d5871f9089721c8f20e8f91e6f1764ad06256838fb0d5216a930ba832ce978f32de9e24c873096a619ac127339c9010cf43e6739378a55a933405868f2665a90103acd51f3361c4c5ba32a083ba4d6a2566b23c8361c7d8e484cf0f6bb184b51112c88fa5cbb90a643f87b1ad0e13935cad1e5db0ddeb9)))))
(br 142
(k 6 10 0x4ce02cb1393aacc202a98f88fae54e6b8c70ea539014cae5673f14e599274cc4b51f4a967015c87bc645c9524ac058e8dcac2d4bb405962e53153895bdd0159895405af21)
(br 150
(k 7 13 0x30d53010997faec404a9838cf2edde04cc052b2b14a5da02ef359092570b18e548994ac051e1265da941d52ac3146399de5da6449912b51df094063eb912b23d524ad3e2629321275638b52a477952439215ca660227c3bd72a55db2c0bb90a652a404bb77895c2cff46d3ed72a67f8b954c4ca12758582e4ea44c94b52724e5255acea1bcff35a66021727fa6576b3)
(br 158
(k 7 12 0xa71568da242ac8f659ae32cd78dc248fa3646d96a911e8d91b4493208e47a06724c48f2959646dae264a754945173014acac1129f378ab4586d256eb1722e5030f5390f080c9ce66d4c887a65014252a2641b53289102a75aacc0995c9570110a54a72a709526572bb878bb22693b3c97c7e12ef)
(k 7 11 0x791de59a64a911fa99fe14e9f8da245386ba3f1b3fd2a05da54a98fbfc6b8958fc6d13211ee1666b98f258591b11e55bbcc78fc245d9ae2ec4cbdd661ef5351447d3e9fc6d4e13346e16679ee8f08f35d1fa9a36a752846d4e6b0738dc7c1eecb18f0b46e8e236a795a3ca3a5eb34ac6489854b1e564952b47dee13e47b2cd71454c8ab1567fa664ab39388fa9cb32ac6b99659bfe4301))))))
(br 136
(br 119
(br 103
(k 6 9 0x2b62447525e8ba5d1448626ab28a4ad133e84596b270871ec7997669acc853aa124e23f099e83d977214e82d6971f48dfab924e1ee5e296c349d4647d2f52c1127d55c9e26ad)
(br 128
(k 6 10 0xab2644f887cac3f94947dfa2d64f4b558fd1af3d4c9e430de649c93975562acea13961c8d4b49d32a30b92744eaa6cb9193d958559f42c9529d021aacfa4ec9c0faab2d4a795bf69687)
(br 138
(k 7 11 0x43d02a72a42ead421f5346d4ea5102448894c8a1236a752bf45195228d4a14e7f1fea34c9272432b558a723654a948da648fa361fe564ae1eab9e8a511b4ad4b4925689142997e9f46184dcff4955a5e3cc529d4a48feab51ab41cc8712b41cd22cb0eb22d440b0e7215643a2ca730c4fad6924845113eb54c8c329c50a1d529d)
(k 7 11 0x2475b121898fd919e74b1732b2428790f95aac4c95b4fcd7878d71446b9e4eb1b11b5293a29c9f30de62125ca36a721253a7cea15d8da8c9e9fab521e5c93d8da9c92a7290aaa272a38c96a9d4c93d2d4ae9f452d4689ab43cc753c91356a9c9d55c7c8d8ff2569d0992c6ab3e93b1f9091f17255cac1e54e0f2d74cc6e7abb))))
(br 99
(br 86
(k 6 9 0x55c7c61b3c3ad2b67cbc42d3365a6e33cab30e3ea30c39b83abac61aae3e2ad96f70a53a82fa7c7ba66ff16a84c7d565754914b252a22f93e55ad4c31554495d3ac259f13)
(k 7 11 0x2023ac7c558a5678eb130a567a5633e3eb9216809eeb32027bb2c95875899725991f24a6187589a843a8b967a3c47b2d4a0cf9593790a8449ae56b1d0b9479962848f2cc52b2d6afd09ba4c8707521d1ecb9992b44c55acc52b2d161a4cb2cc5999632d02890774986b23d0eb95a88723c3dd0189a3e6b20c898f3106cf95ae5869d))
(br 89
(br 85
(k 6 8 0x16a3ebfc7ba430f212a58ff52e6a1fef790c4c4d50b898524fa8f7bc9c42ca74f88742c27a8742a9e1f2b0fa52d3a9a9fe29ea71f)
(br 76
(k 7 10 0x40439cf4fd11f3a90f5392f20253c7ce63dca5a9d1e7d2164bdd64bd27a48eb44d1f90a743dd1d4f67e122f74056a4851349c47cee47bad3ab91ee1ce3e1cc2ea1e7a2e5017e92f47c87a043ad4e7ba3cfa23f2123ef711e8fc9c4bdeeeb4ed4c4e5ee49cb3cfe16ff)
(k 6 10 0xaf9fe29d027d12b2054e29ca29d095ae49ed4d4e07ea323c54d1485bfcfa24a7d0a380a2c4292fa59538fa9d3a7515a4e91314e47d6b53af847ab49d4247ba264653aa73aa7c29cda29d6a87)))
(br 84
(k 7 12 0x991ae7510647a94659ae21cf75389930c264757b90ea7172a59e9b45c92b284b95387ba3cb952c740ee43aacea0ea892edae10f4491eab2659623cf330c8710e79a044bd167b88b519d487a3e21675d15371766bc6e7e43d370ea9ec6e5699539f432d56438cb21cc244ccb458771f48f4c844d0ea161850a3f210c63a932f708f8c9428753a7429de63a8cb424a77b83ac4c53bdd3e3cd86ad)
(k 7 12 0x2ac7fa2a2759f371766782faac41b3d3b0744c5282ca64f34e976cb0bb7fb5c8388aa1e5e4561e297370694ea859ea723e6b996236890a78dc267a23c759571f0739ba3ea77b836a8430933458f733e12ad0eb4791f096a58da9e261771b08f53a74448b520265a75320b6879d6a711b53a942054eb53ccf42764e29e37139588344c2665da653acb0ff8ab5c2065655a364dd1b5291f4ea9e429f)))))
(br 142
(br 144
(br 89
(k 6 9 0x1ee7507b9a4fa45a7497a765ca9c7fa7c22d3a4ac25e274f12b4ead5ee27d0f53aac80a0e4562644d0f558f740572404f72028ac4dfe99)
(br 107
(k 5 8 0x40427d2380a0e13f019ba74539771b0c612a5dd245d916a93a82ee4699c0532ff)
(br 80
(k 6 10 0x1232e480879c054f371768a8ab2e4c70994a8cf2e8cf35bce032b0ea5c8734545caed32294cf29695aac80a651627424d4e7554c1c0997f9ac7f808c72adee2e4ab538a931c29ceab7116ab4e99f13)
(k 7 11 0x4ac8099f130a54584a972935a834a8c34ad445849c54f763a9424e2a808879a53a54aacfa13e87a744cd3a771fe6b254549f532cb0ab3491b4c9521d4f333cab22a9f264b90ea4c87520487a64faa9aa90145499a7b1b21e4faae62a7))))
(br 99
(br 128
(k 6 7 0x2cc4aaa449986b923e599e4958a999bdc99861cb6af131132b32b50996196a344d1608f568f73cd429f2ae6669)
(k 7 13 0x1970b4543c952f711e3ccf765a942cca38599e16b517b865a8c3e96af78a9a4216a36590b59852dfe85a8e3e1723acab50c7c3a956b332dee454528faf7059942b7204a59d80ee693e916b3285569d096d7461ae63e2ba7d116ab598618faf715661cd5427526a0a2a54788f5c8eb4d542cf89ce423ea34bc99c4d3a1f461a75ee44c85a5689a3d9f19))
(br 149
(k 6 12 0x8acf48ac4c54bdc898cf2adee2322ae7ea7cf214ef70f27baa4d24ca3c3de3254ab2a180cdc898b32accf7b9fa2dcc323e49d1e990eaa915656532b380ae42553d5da2b1b)
(br 89
(k 7 10 0xa711912349859d43dc5396b139c93b8ca7444ceaff10b9ca327f880a167b9d5722769d276539ee811194e83ebdd0b7f97275a4adc274459d440a9e261f4b524b0f273130fa5ac9dee44c3ac0445a741029d25c8f3ebdc878879a5eea79aaac7b91321e89a4ef755972216a310f5bc4c27d0f409195bbdd3a24a9389f25c7791bdc7ba028ac4dfe42c7ba171911951c043dd0b8ca02b907bd3d0785bfe7e99)
(k 7 11 0x80ab4659ae9d096c2e6e8da5429cf33d050ce5198f91f2173726e8f53bdc0aea3cea4ec963229c2959e4e8b49a4569e54e8f0c23aa8673131334989991661c4d3a5d84fc6c8d902499134fc3d4e1431f23d1332c4fa9dee1ff4b44cf71ee698090b3dc79c7c5d9322ed870704e4ea4cbae6e4e4f75c840933318da9c9ba362ec95202a37fb5e7ea9)))))
(br 82
(br 154
(br 132
(k 7 9 0x47bf483889bdc4fb3d1e254f744d4e46cbb24e89b3dde61107242ef5d828626c720e2864e2ae26ef6796744e162a49f31dee7514e5d8cb21ea74585db2d5232c8da9c8da3d3e2e4ab46c5cb3c8daeddf3d)
(br 140
(k 6 8 0x1ee5dab408f89b3eba33e5a610a92267b9b6ba43d2f44cf756890aeccf42e5a750bb7798e28d213cdae658ef2427b88f89a7d4e9d)
(k 7 10 0x4f492bdc5d8a7859079ec6c3fd3e638a99ec3c46d76678f7348419970b196f733c3bc9f8da9cf2fd21e51865a8c3fd5af707533d5a4ec4d3e1731f216cb0ea7b99e2e53b1363ce41de41a74839fe8daedae152779f4f70779f6367faed964f4fd5089d27a13f1b7e9e422d3b39538bb20e25cbb8f9bc8f8ef5d91367b0c3992e5da9d7321)))
(br 160
(k 7 11 0x3f4464fd47bdd1320e8c8fd9b9729513a3fd7621e9d266ff6b8bb5089ec254e29c7ba3e8acdc4ae3e47d075dae48f9ae35d1f5dbfd2a29c47d4f3711f53a7465bfd3f2110e25532559093f48791f43e133d11643d5715538ad242a712a90bfc90ae576ef172568ad172569ae2610f0b1ee3de172b21e85a131f0ea4ec4d1e7792f43c43d3b1513a44ceb0b126358fd988fd119ae9b51e4ad0f3ebdd96c7)
(br 144
(k 6 8 0x11f35d4e23f3b5dbf433cbb968cb1e6a714ed72edfb510f363865b1dfb1518e1acbb778f32a451bbc9da0dae2d479a2c4565e455de31e1e7d65835e9641d0f465e68b08b34a7d4e9d)
(br 119
(k 6 8 0xf34f4bb0bb7ec1c5dc3d1521e7e97624679bf59e0b25dbf45dc3d3a264ab28ef31237eb3e2b19276186665d93b4bd9e8a8bb25e8da9e7b09)
(k 7 12 0xd7056c3ea68d87d10f4eb2cb954899c54ab46e62184a7274a919e79a54f71ee67c4d1524a55a5e53e770f8ccac5c95a2735d2e41ad9ead8988742c2b6723f93b3b23e4ed094e62623ead24b2b4e616cf4790f1e622cb51f53b1510e4ec2c1f6724550f98bdd96c7)))))
(br 76
(br 119
(k 6 9 0x97c245c85d55c3cff0a32ad863fcab2e8957e8a30feab3ec5422a87dbe7a7e9150f32eaacfaa70fa5c8951333ec85febb)
(br 89
(k 7 13 0x42d0922a87a1290cf43fe3e17475858b93fd772d04d7b87fa1c8a9ee4ae16734abf48591f7ba2a20cf7454859197b9d48f90f12a519be1643dee1466f43e2b534083ac2c9ea9c95bdd1e2431f14f0f558891468fa1616cfd7b9d47b88725e42bb7f9f442e5a8a91323ea31d625f0fa487d3ae56f78c90721f3d15324687a2659ac8879766f3ec5444ceb2cbdc83a2641ea67fc7e429d)
(k 6 10 0x3f53d24a7ebdc4ec4c969197e8f749d2d296fd478fd3997295099976591fe6b4e84cdfe9d6b94223e659ae9d4f91f52c8fc9d1522a5d90945450c1c83c7d4e731ae5dbfc2dca5a4e3e5dae52b21)))
(br 103
(k 6 11 0x1192e443d8621e31e26c39c8051ce51f1330ccc4e626c38c847c4c9f0a389bbe12ad1fa87a7290913486122ba9cab487a7632a7)
(br 83
(k 7 11 0x55bf6163f44fc2e36214186793dd5aa987cc42263ce0e87a24fa10f5590779a2446ceb32c8b87a26a94ec8444d1b9e91b7e877a1eab3e91356c24798f32acfa4bd0f42d133dd5a44c47e1ef32267baad3b19)
(k 7 11 0x19655ce4a983a27211de659ae89c6412af39987d49913558a92b456946b9146f311356aad871f152518a9438a97984aa270911335e662ce133b13d659aef34f91313ab30c765913599f42253d65a270955c2c548879f5564648793f0959861c655af7))))))))))
(br 92
(br 128
(br 89
(br 76
(br 126
(k 6 9 0x1d729446971f23a8896b85cfc879218fceca9a7a0d6efa59219d88cd75259fc8c9c93f47e5252e3a4f6232b)
(k 7 12 0x475114944951167895a1c929bd764acf94e88d16e9d20a88c3c95bdd23451de43df23e64a4fcf910a2752244c2ed2c95309774183cb440a5288a0a14140cb42570f82d74ba20b5d2ba5d5a8912d51a44c89a235d11e5b8df054e8cf1ac829ee51a1e9d5ece493a3e94846547535ec244a5054e85d5a89da4eff246ef0df0f6594b4ee4a1764ba345dad60f21))
(br 90
(k 7 10 0x3e47ec440db115092a7b27a4b60e4a5fa811f232d0708536c44ba4f51d32c53c1c23e56fd40aac41547958a71ec9ca3e2221296d2c416573910e82a1452e7e7b83847c7d0727e4f6571127f1d7e8793dca58d6ab21e47a75968d)
(br 83
(k 6 9 0x444445052ecf51d3f44ae0a54a427ca748e888a4b454249590f3ae6b394792b215fa1f2852a56e8d)
(k 7 12 0x4e49ca74bd19e5b9fa3f41d6722be96915e8731b435a443f50e2f95e479e51a43c7c8f795a3c5d8d68d11a50b3d0a2543e5463e53a3e4754aadc28d2148851abc4aadd3a10ea17eaf4c2234a32427ea544a4f2828f9475055b8b723ca35ea74df25067cd50a4a4ea3bc48d0f7e92344e0f354692323eb72762bccf9194c4b9466f1351df29508a341ccba09857b09))))
(br 94
(br 126
(br 48
(k 6 10 0x659dea30659dea391d5429ecb2569b3be4628e166b132254f716e6b4b832a54f74d84e586812644d53961d55471f0266462ea5cee485063d87badc9da6a3bc9b91a8cfe26b0720e77c8d0ea1)
(k 7 9 0x359bd36910de48d867f0de61a8c358912743d43891275ee1871f3ad0751ce49188f0fea1247092988fa6cde0d69b11f4dcfc4dbac57b3d324ad867311e6591d77a0e23c7b1aca38f9290f78fce41ae3f214c92114f9ac8c90c7e1224228e6b1f11e3fcad8697))
(br 132
(k 6 10 0x1073bc4b8fecb0cb89a9e2dca32464cd233fb2ece779ac899253f8f3678cf2a67f8390777a8444d9e52d13197539192344e0e8f09b23cb7246a392a0f1f)
(br 144
(k 6 10 0x11f0ac8de978fbcc4b89aa5d430732c7589ca860e12b4bc7de6c32562970750879a6cb720e4edd6a38fc944d996257253cc7fb2cd63cd0750875c946786b4bbcc4bc1e3e99)
(k 7 11 0x414f7196414a383d9c2ddee23f4151a0a23ead2bc7fa3e77a8e666120a7b897359053dd361ad5e1d4759ad466f1196791323ef71d7053f9251d76735a6465887a3f3f21e8fbae4a3ac8fbccde6188fcfd2341c3d99641d47331057992b5b946839bc57883a3c6b5b87b5187f4cd2e9920ec39ca74839963dc47c1430a8e7215a20e7551ce586a9))))
(br 124
(br 90
(k 6 9 0x485332344c23d330f12b49e3af304ca864220a932aca3296416568f96c1c9588f8e8a3254478ef0511a50c860f2508f3be4e24e9d4754649e2711)
(k 7 11 0xf30a1798a183a6441d43251e60a637cb64a2422226ba2a6490c951a912a40cb49a3c87a9d521fe87a6447a0b2517148d32136611bd1f0796a141754f7992143e0e11f2b5b877a9e6b23c43d1f070b79591e23e0f2537887a3cb7539070baf30efa5a8c89a56b721e4ad2596a3d861dc2de56888ef799ac41513a2a3d329d))
(br 119
(br 131
(k 6 9 0xbb2ae0b2d04caec4693243b2e672129625d9723296558a5c8d363f40fe9b2ae0b0f95a3c4e8a5a43357e895c863aa1)
(k 7 12 0x4141d652829324a4a096a4ea6646a304cc9d2e2429ca6646cb11d234cf379054c867c756a19e8d4a40a74b9753b0527e48ec31d23a2571d6789fc76469990a12f31238788d29cc38f923020696cf84828e972361c7e5228c2652e25e47218ebf4272890d72333d6a4fd2387830e971f27b2b14b538126968728d3252d3961c8dfb11))
(br 99
(k 6 10 0x859fe89aaa8fca4958cb99a1247d131fb2b61a5c519e64ad6f3f2222d5e66592b16b1f7e91344492c156e11f1f61bac82a224ade647dfa26d1f10b9b94b8fa2630c4e502b595a3d5acf)
(br 84
(k 7 12 0x14689ab48987925461aac47a1e0e6594b485e68d053a12850c34ece4ea16acb21290bcc4267a8985a9428fce643074692b1ee519e683c7d5b2911e4fd217992183c745b921799550eb95a3e7222612653c3e568f2422349d0b52fab68b1f83c147590f95851a851f9f855a3c4690f3f5a98711)
(k 7 13 0x4cc7c4fe3ef31751e7358fbf41fcbb298972ed4b8f89752c46932bb50c1c16acf4156716a90a64b7359421055ab3c82bad1e33ceb19e75ad492933217993d4b42e90a5f085879052beb3d065a8f05d2b5865a92d485331f242a1838a123d1f0a123e0e8fd141bd1a43d0761cd430c999184cd2e0e4bc75fb2b)))))))
(br 144
(br 143
(br 117
(k 7 10 0x23427506c31364b89761911504a92f4e3071864d5021bc41b0ca74685999d4a136599bc12e83a3c24c35ebf44d92e25c2f6829b3783b89d41a5d862a54ef31028886f30cb352897a830914ba09bcc35ea8c296a3a444ba75660c248a6c37acc598d67992241a5d7a99)
(br 131
(k 7 11 0xa3c6c2954e0baab5a986255332b141566568dce4246364cc49a9c4a97ac3266569714e1365999e724cca72d44da6656167052f5234b0bd4b95684888a4d6a1613ac6c25cab449054996f2b6189aa0b1b26d4ea912a254ba3a826cceb51592a4eec329d1a30ca92cd4a2827f2cd32bb)
(k 7 11 0x257113f429c99a3867264bb2a6a71b13d4dd33888a7a3bcc13253ade56b32227e87b126998d882a234b1533b126294bd54c6d464ec0d6c388cac92c6d6e25c30d365b92e9d2ec27495294de3f5325aa4c9596a44666a979cfc2ed6a17b2f0b35a93b114c89b122265115d9eca5a76677e84ccac3ca6cbb02f4bb2b619329719c4cd764450d95a4de6cf)))
(br 103
(br 121
(k 6 9 0x9b0b53584ca74b58889713a4fceb4bb0cb586cac6195e435263d9394d899a54a14357707276a593630c991764352ea510eb51763d895b0d369dac850a5cce4cc4c888974995acad26ef)
(k 7 11 0x44c24626b5033ace2628f137c8b343e5e284779669d0932acbb77823b4b89a566759ad6229909b0994d8ceef17633ace46fd0c32ac869332b9c8991563d936a10b53d92b4f5474cace960a143586284b34ccad231321329526aef50ccd7707))
(br 93
(br 89
(k 5 6 0xb506f5ab2c225050de8765a9493a1e958a7bf437b2e4621e57caca3c8e0e99)
(br 119
(k 6 8 0x24c84a668d13a990b530de646d114ccfc8893d7985aa341fd6a9965be4659fa798cb3cc889331b9e8cb3ccfd99a94a3a9625c7f99941445298692b0c395ca47eccd4307)
(k 7 12 0x46df223a957ecac20aa952887ad4a50fe9991821d4a5496a4f532ff43df2cb16a1b43fad51a1c4994e923197330af79c94fd0fe994a861ca5055491d2753d1264c93c16a6724cba929fa4ca548e8c34e91aa9509414444ae3aa092b88d4491ca61b07)))
(br 123
(k 7 10 0x2a6469b052ce5465ba231325e4949929d6e7ecac4c8bd7ea263f453ade56eb29e3ad461d66125675a9d6e1571325e4be1f2b1114be1eeb4cacc43ece8691359d0d4b93951d0f16a4ccad664bc59c3dd6cb)
(br 83
(k 6 10 0x2d46d2264ae36799ac4f6ba4ba8441cea1ade63ce520d6f34a6b21e72b2529ec6d26ef1078894a758f329f0720e79d644ae0e931e683bae530d083ac90743dd6b31460889d4f327a356ea9)
(k 7 11 0x86942fd20e658ef41e122dcfd41d868d07fb2df221b2b4e45199633aa60eb516e435e64aceb83835be435926ef25e8392d19727a7acd3218e9b2cc245669909583a4d6a223374ac9cc4ca392b49c1c91a9641c99959e6ef618266360de972bde72b1323e5471311b4c89924f1d4e54604b9272b35c15e6ef1d62f4b51523ccbd4bb0d430720a3bd4a5e8935a82ca0eef4cb2e669d))))))
(br 136
(br 90
(br 134
(k 7 13 0x3dc0c655ce512859ee24f495144ece59e0f34b4e6522ac24cab3ae3ea344c9fbdccfa8ab4438a2aa28d226ab4163e1859c90e24c59bf4eb35a3505948eb7ba4433e564fe3e48c29e7b2b0a340c7dfa14f1f8dbcc2573f3bc82c7e361fe874164e47deebb)
(br 89
(k 6 11 0x27f1d0338db0f9e91a2bb1f4adfa8907c9ed1a3ad329d0ab0879ecad1d428ab48a9c26473256871ee1e1568f2967b489272732323a525fb4b4accecf14a21e774693221f2349d3f21e7ecad0ebb)
(k 7 11 0x28d271f082c7d5a46a9c414a78f8ab29c75a4d1f2b2269ba564ad1f9f88f44c4a5272b11e245271f759131272b1275694a8f8812944e5d75d8993995a3d9ec712b48de64f5762823ce7e8911b2ed3f9ea94ae9021329b87c8e3e4bc91bf44988f55c9d9eef23a7989111e35bcd3a1ad7644c49d1e9d4759ef9)))
(br 132
(k 7 12 0x25f672844994e8f067a5e8f95387cf4da7e90b2ec47cd43d91e97a3e4f61ea93ad1ab31663dc5691b1347dd63f423c9b89ab59ec72263ccbb0eb678cf87cbe7a4f49eaed1af92365d94b15b27679671d4fd20e8d0a2aaaa5b3e26ad9484e54e4e54144d6ca5b3e3eef)
(br 97
(k 7 11 0x1dccf08fd6ccf89bdc838469de3eeb12354e7aef252448ad67b1c79a1ea89397791b3e4cf11f8dd4447e7e52d2b67ce441a56eb63a74978833cc1e65d428f7469de3e4fd2f958eb296cf0eb94cad8e2744ae7aa50439653b2325e52e46cf77bf441dd63ac43ccd3a3ad0f5390f5d8638f32b5d6879e42b54e44a8e3e27ea125f0d07751c7deea9)
(br 83
(br 84
(k 6 9 0x474759ee23eebaec34759ee1d74582ab41d51f8d92b75adc758eb3c90e4bdee20a41ceb17d5a79c7c759f295a3e668d)
(br 126
(k 6 9 0x3cab46797452e3e8d25e33e6e4f53f8f8eb95a0447d1247d2e4f53952c999193d5284da972367bbc17723ac91f4add6b3)
(k 7 11 0x28c4ae7a9495a46d1347d2b3abac8399e4fc46c7ccf759dc44a1eef11347e1a4ae1e2d68d1134acafc7ceb0d75acc7796624cf78684a51f9fa56eb081568ea469dc8fa1eef08d75ace729111a678cf7592b266236a31b12e3bbadf24e5de2ec97a264363f391770f0a3a7e7547d0fa2bad669d)))
(k 6 9 0x2cc4acebae89320abb33dde33c5d99eef11ab34892743c8790facce441bac43ebaef10744d1e59be53a4bd2347c8593a52d772b0892ec8fa46cfaebbdfa99)))))
(br 124
(br 93
(k 7 10 0x4248290d41499959df1b11b20b0f53882a7b0f24f0977bcc7f9054363616b058790f84b2c4949996867a1f2b48d66174852d491c261a27b095092d2cc95a468dc350e099434c32d10da282ead49996a460b07)
(br 103
(k 6 9 0x43c89a1f0902ea849114793ad423d430989c9499a5620447966919694b44e130710d21b514e90f4356a49c3591e869354a53d50cbe12f3)
(br 83
(k 6 9 0xf30b7548b3a89338393d79c3c2853a8e8b5949194a423cb52a6271d436a31b04bde72946897bce1a51d0743c92bce7b09)
(k 7 13 0x11b41c8691a911558d91a3cd1b32e3a61aa48d92721497c342151e57891778de8d79c244752b979964250d7992b8d879c251b83ad414595c1492c4dd623a9912307968a112250ad444d2b47b0e3644d0711d979468d9e66b10f4ae0e41de63cc79a574120e79d44b0a6479ac2a8b0ce220e79d044dd2b8d90f839e7513089948a3c41cf361849c75255aa86669d))))
(br 132
(br 94
(br 103
(k 6 10 0x23e971e69b06743dfa4c89b7983ca3c9b56a0423eeb4b86b579054bc7ba0a89a3c4be266b1d71f4d88f19c94a6566911224c94b26e0e3bc4bcd5e6a1)
(k 7 11 0x1254e494a5f510eb97a0f4107f8987f65836952a51961d53989c8d1e2a63e2444888f2bca33ace4494ea4d4c30f59c2c4d99647ccb4b8fd09b23e72a0b1c47d1e49d97535288f26e460cf3912593a468f8cb48e5e9124a97941918c30f5987f4bc92c3c2833951c7dd6f7))
(br 119
(k 7 13 0xbb226cf10727b275d8568ad4ccbe3f4125e49d760ea8111f2f49c4f64ef36789128aa0ab63f050815684db3c8f84d89b25cf6cf89ab483aecf3b38bb2b689176b3135489323f4f316189ab502cf9d89cc7c9c9e70d25e65acc89c1cea41c79c345dbf54329)
(br 99
(k 6 10 0xcb2cc56c4c7980799ca3d02ad89b3c4e4b709cc35eecb23ead52d047e847936cf568ad3a875a1b2f3dc56c4d1b2912a528913a91f468a532d1f3dc23e268fb3d5b05)
(br 134
(k 7 11 0x79c6c8da7abb0f35092f44d02cf0bb12d2ce7297bdc518a3759669794b3ae0f1f52d0479a0e1e6839dc9796eb3488fd25ef3508599d7391672f3cc8fa4697c1cea25e838a724dfa911d63f483a26eb4696a23eeb3ace43f5469792f89a4644d2f67a0ead20e41ccf97bcd0329)
(k 6 8 0x20e29d1e8d0a74088d50a1414e8f40ab44bd2d1ee6d4c90f494679ef2f828cf0a733cdaa50eb33cbb83a346792317667c3d1a33cbb52bf66ab3)))))
(br 140
(br 126
(k 7 8 0x33d1f63967510cf77886ab54e3cc79a14ad618bb12250bbcb34cca4285ee33d8e19e8f1031f285de13b4ad02a70a4cadee9959c7426447e724bb0d3a0e64bd64a8cbd9e26c8f997332461bc48a64e6122994bcadeebd)
(br 84
(k 6 9 0x415131264ea3c8da0b1f20a47c43a0a79a3d4a610eb3dd05568599ef1d1d7055ba9c8991d4a61a4b48e8ab3cd4a5ed447b8f32b71d2f475ab546818f91d2f542c3)
(br 78
(k 7 11 0xc716e52acc4989310e47a958e414a577ccc14a8f639de23d7a19e8f11ec71132a32b47af452ace4a2dc79a730d1d652b1c3ac515bacc3887badcf328af6826f1055b9de294879059cadd66a71412852a41479a958e3cd1b21e21e8f28ce57ac32261b4cf48889a0a526c24be3e915990f20a8994687a0c39828c8ccf0bab39ca457a99)
(k 7 11 0xbb508a38f98e102752167b985671d0eba0a3a29d4f8291d415ef0d13315aa7408a73dc3dd66758e8b30eb53c34778cf638cf408a733e8aad828b34c889129928599d4891bc999cbdc23e4a79932cf5ea44308c32650b252f740867c752912959a65232d))))
(br 126
(br 80
(k 6 9 0x25ceb1265dc1c5a94e4aca72ed32b3186c714e61bbc469265a8f34e4a5a7229de65da35870d1ee42cf70ef51cccc23dd325bceb3dd86bd)
(k 7 11 0x31cbd3dccf2ec2f60e2f5970b0c70c24caf6166b1d68392333c48c1d7a6384ad86999230777a3c5456a54586102b530d8e77891184992a2c35ec7c47d2317653cae0e12ba7a04539495aa4616b303dea28125e839d6914689113927e67a0f51568a73dc934889329ccf79a056a52d232732b23e95d45870d))
(br 90
(k 7 11 0xcb3cd0b41489bad1b0eb478eb8f89350c1c75a0e23683c7ca19faa4257139793f20a4ccac4c91aeb9290b12f7bcad96177234fc95bae0eb311b2b4f332e162cceb33e263ac2b63ecf2ce0ac724675a5e1055688d5dcb60e7985dbfc48a4c544a1499a448a34579e629e7e59a0e678cb28c8395ef375a06730d)
(br 150
(k 7 10 0x41c82a2683bbc548a96591b2ed0544dde196a9838ef25e3ae0f0d09d5981d5221d53b3986ade826f11f41ca4a768220f4f25e83d25222048ea72839774120e828a7b3e269177a648fa3633e2627313267077791f548639d651c7d1315b2f41e1ac3)
(br 156
(br 94
(k 6 9 0x6120a9920e829ee670fe8f91f379074151347e4a28666eb12b7b8f761aa428e66266a09c491378914c883c6d869d)
(k 7 11 0x7f99e5b8a740c747589929d228d0398ee914ca6a9d23e244c3468b730c858c389b3d5a256899bc82a26c34eb1c4c907539055691346d0a14e61cd53aef0ad47447a34de4749d2b47b8b644d3375a354e5542b54675c7c83a8586a91d625c5bacc20a8116e4ad1356d6d40d050aeb538a30a0a04a142bad870d))
(k 7 11 0x6397b1b18e5eccc6397a599d621a44d7aeba0889b1cbd999bca7089b1cbd8db0c23665c2c8d99656c4d0799889c6d0761aa41d6f323f1b1665ec96161d7411de61a8492a369118646d4ea98982f586a117a9114e47d86a9141598a754bae0f45)))))))))))
(br 128
(br 126
(br 76
(br 148
(k 6 11 0x1574fd67230b32bd123acfe1259e1675333d7619e59d5cb741cc29516625c91aee0e2cca12de3f2123e4792b2b31f4d91f59bdc8f88fa6ca11de3ac9b8faccc22cd2ea3)
(k 7 10 0xa5a1691a76b31061dd230e6b71bd6648d41484908cf8c9cc509074d87bc65666bce421cd64187321d66246a34dc550219e9522a59bdd1f530f62bdd64e99e284d726cc20d6509af211d667a5428536f73985b946a12967ba3c48e4247c8f7ba6e2b37))
(br 80
(k 7 11 0x22c619ac1c8391f0b09d83c8c4d6125d5331094bc1e5247c91a3f09a5a549483b9294bc7c84953839fc9aa468f26691bbece27e4d50947c1cef2728492991c7e96a328e53c4dcde464a4177295aa127f838b751d3516a61ca63f2116613e0f6ba9b9b8478ff374a436b1c949849498ea793e8791547a2cb5959292d4c32dc94a73232464ccc261cd63ef7)
(br 68
(k 7 11 0x4cd3b43c4789d659672313583a16276474b10792a562a6b391a6a1ec8fadc4d577079490b41d1fa58ef15eb31666bc3c1acb39286b2ce47072123ccb73096b1faca5413a4fb2cb39184e957351ae2d567298389b13e55ccd0915659936b58fc846588acdccb22b2b478ab1ec5596e6b23caca6a9b8f887a6a94cad1f08fa0c8d66f7)
(k 7 13 0x12a7bc752124620e19659a748f91d05467b845cd6433924623e762ad2326e55c866a26cb31667314b1cea68fa0c245989733cb34a923908b34742ce83237bc64b28b3438ef23e9b32c9f857a5a12b35191f2cdee0cb99bde322477521691d2c48d66f706fa9a7e0c32377a8e8248447d3659bdc398c25d96667a556b29))))
(br 156
(br 84
(k 7 12 0x2ecb72b411eb542c478fb33448891f576cb0c705f50c4d1f0c73fc9ba565750a3e9b23d5a044c3e0a7d22a8f65bdc286524a5537f8bb3e64623e6a8711f4d8ff6591f0fa8fa6c1d72748cfacb18e4d5298f8c37f92377a84eaa3)
(br 72
(br 130
(k 6 10 0x77aacff31c899ad312628399e8f20e95a269b0a32653a5583e8cf45cd42ed1d1e15e6b33d022756e274bb44dfeb307fc860e85a1e1d685adc35bce4ed7)
(br 123
(k 6 8 0xb3b6a3492a842cd2b92d045b8b7508b73fd6656a92465336516647ca12cd461fe479555a2cd9735)
(br 81
(k 6 11 0x574838ae63c7c99b2c4ba3c479fe3eacc2ac8f3fcc729a848f8569bcaf40956478973e58e25cf97f9ac464ad24693a3294acd022849b6388b47b3c3bd424d54183845a85f22829921e47a2d669d)
(k 7 12 0xcb247071e61febb2ae0e2247987b27d6ea116e5da0dae0ff5ac1d362dc9959859c1c7fb2d0e09b265ff0718ef329e7fb2cd72111e504d62ac67a3d4223d6623c830ff30acd6e11e3f88f67d744ca52a08c73fc33e128f9a9ad5a27cb312393a3cff18e558aba791e7f9ad9713))))
(br 90
(br 80
(k 6 11 0x9944c13b232060e798993f91e23c7f5b9ac42cff13635c8d1e4a4a5ab626ea7233fe0e8710e21eb623cd654c40ca48f678b7137233fc3ec54fea3)
(k 7 11 0x1cc7f6590e1ac7fa1d1e2dccb0f3246b76b889a465f659ac204ff31d96874e8ff1e656d5348e0e6b1fe3fe0e874da2498a3e1471f9486b2462e9fd1e1538390e519fc897f87326c7791e3f8897fa1d964a4ff0af409ff5b598b321691a426b21e11e551d67393c14879fe3fcef4fd0f91a1dae99))
(br 78
(k 7 10 0xcb998f32dcde32c8f1fe8791eb31e63ccd641e0ad74586bbcc8f61a244dcf67996e20e7f9de87518c70d63d91f070d6f318e15dfe454fe0d2f947a8d163cc63a1e8f10e47a8d86a106b5ba46415fe39847c8c44bfd0e146af1ee47c26bfe4244d533fe1e519a56641482c3c24759aaa3243cff82c85ae99)
(k 7 10 0xa09f2a12828109b44847d33a0a8cf3106b750b1c155659669916e54d3b51a85f2ff26e2b65232c9b638a0cdd2926e948873dc59a8ea6554c8ef4d420e7f28e6a28ddf29135899e625ccf5196ec70a33be5221cf70fe106816791ea3a99554309)))))
(br 146
(br 72
(k 6 10 0x46459c1487927a590743c7cc9e0a2532b7bad412aef2ae763be5228c1fd562851f4b3de6b0918e19e9b2dc8faae767f859c6499829094666a3cd073fdf321)
(br 76
(k 7 12 0x73095399af271fe6107326cd75a8bb0bb1f259d74db3b7f82ed06d72cd3b21065aea5223d292a6a3a4673368bb095a99cd6b090b7508f748d3654c247619eab27b84923e671fe96a9ad51e4f49d921a99f2b50b326ccb7c985fe23c57acd3b15)
(br 80
(k 7 12 0x83947373fc4644798f593e4d623dee5644dc8cff518ff1e65b8b728df2c730c5431c8f7b93554cc74a54613e5b947591df291e65196ec730c2479877a1d4628d6e52d1529e3fbcc7f8fea30639762a8f459153cc43a8c4ad233fe2a8f61a747b90e256f794851c55217c81acb747d4cc74a612b5)
(k 7 10 0x7fa6cf3156cb1367995a2ad963dd1e1f2ff13e4db1cc3150a5a6d1e2ad9656929136c730c2421d1e52c3dc878aa3d962cd2a1fe612ed1523ef308798b2c7b8873de2a8f4dad4909598a89b7996e07f999ad9610e7bc551e276a5c841bd6e47c55669d))))
(br 121
(k 7 11 0x35ad4a913b231531f1f237835e0a893e51628d522542268305035b5c952ad133d5ac9c3e4994e8ef4ad562aca0850be67a9d256c74a90724e5666628481a089d91bbd47150ef99a3233ccb0ab35b5c1ad3551a7aef93823e6b3791c248f9962a4996b9334ad1f558cb6395d2a430c9b3f93ed716a518f9358baa10733f89b6787335c1ccba9b4fa666f21)
(br 131
(br 138
(k 6 9 0x54d1f0ef848a12d4cb4c837a2d3f3bc55d4d13331522742bc7f4096f374cc7416b534753228f2189a66ff)
(k 7 11 0x11d48d33050a8caf998b0be56a2049d16b5e536ff4c844942c30ab65943330ae368d74e88b7fa652e13b2313a50b0c94912b513a489293fd43330b335d3a48c50ccdfe995d871264b50e2a129e879fecb2463fe66d754c8444e6a08f99f4b2a6a6812829aa3e464f51326653e4277a5ca92ee5309))
(br 176
(k 6 9 0x52d13939ee4cceb1ff23909330b3a0c9c77ca447c8e129124e49d238483fc8c7cbfe4211f231de7f91f271de47cce2a9922a84a66267155187d23deea9)
(k 7 12 0x224f7119225172711344ccc9904cc9c778de4f91f33829463adeea9129489291c487a6d124a4829ee519c55243c47c9d32b52660c77ca444ea24ba2a49d31c5493f33152b53883fca4a5a769193b98bfd33210ef9384ca3e461fc489524ca3cef94889c9d8f09)))))))
(br 124
(br 103
(k 7 10 0x10f08ea675950c4c59856613135091343d332f047a4411f2b50c55097789d12250a8c27495a72b550831e8f2748a3e27251092128aa6487a45364252145442495c54bb591154ea6e63d1d42f327211e911472ee4a23e26a18482eccaa12b2147459875950a764307)
(br 93
(k 7 11 0x48c90bfc908a177c6c92923495aeb7093a3686a6295109267154aa85def310d9184aa863646c998a39fe4729848a7c8c57d1c6bccc99aac4953350c6ca78d754ca4918951c433a8666ff90c1c5aa3624b212d5fe10598c3d090a31509f4544fcf5ff214c9092468dd2d214888b20c6ba247fa1a21e8b6b9e498c1552cb)
(br 138
(br 80
(k 7 10 0x5ace46396b250b59ca4ab716a9924a5043cce5def316a22c8711661a3d4617c970ae5a92b61a3de611eb55ba74899131feef518ef3fc95adc958838989b3fdde999782551f371464c91f130a35aa123fd32ef8d92b3bde63fd1b27c4dd1c7991e3cd6f2b2561368fa3c4c5bb5c52de62d51e3fcf351bbe4a7f)
(k 7 11 0x12179b5ccb0f223e829085124a3be5e79d04b54d81e4e34107d7fc8596484eb4ea646ba369c897b5de64e596388b34943adaeb70f2309d65aa2631e1ecb1961d69d6bbce822ab2f2cc4e88b4e5aeb73cca7a5e878599254fd1c6b7fb2e4289))
(k 6 9 0xa32dd071465ba0f6f2a435e0f210c350c6c89a4a8dbac4781c643076b8c31867b0972ebcc5a91b4e5868f20e89a8d4333))))
(br 132
(br 80
(br 119
(k 7 11 0x46d132b6a091b98cbc9ca8e4beb235d4794a824cc8129497a0e79d1cff1509b0fe489ee2649c89a97295181fd1f1326aa39282067230e8e7b05d56a6e5e1ec9b4d44dca60e49c3586b4dcbde6cf20e4a63641c86bcd1b11b83ca52abb)
(br 137
(k 7 12 0x31e8e8f26a9f08f9ace45b8b7a38c7569392442b31563922ad478c74951b4f92546e1e8908fa3935878eb28228cb73ae530d4d672f715a97a4a9c8eb135ada4675ce5ee51d39858ad1064a44ee3e8da5f5956c362a7f13523ca3638869330f13675a1a565519aab65e1848f28c146839787f2b2a394c3463a5230d1e1e46118e7d51cd67208f9ccd60ecf)
(br 65
(k 6 12 0x979fb3b18e86bac868b73cd8e2a71f41cff1500c30d9da8c51c9431d3675cbe3e4d48b839072429acdde6cf2ec23e4a496a70b)
(br 74
(k 5 7 0x1ac4d52992933166f77e9d42663e6ba0e7f16e598fd12e3dc6dae47c6b9fe0ebb)
(k 7 12 0x5696e519371f11f449ee9f2baa59599ca161d6fd2b5ee4e4d70f74dab62a7f09b5689b8393579b3c56a726b9e64be2a4f6162b251ce4909279abcd9e3b12f4ed478f91533d1fac81ad4a8f28c35adc1fcd747a648a847d1d3943d9e5dd64919073f99e1fc1fe3ebb0bacfa39af29a9867a0e4cd1c79a0f599093d2ccd71234d966f71ae83aec9491e63b3e6b25)))))
(br 72
(br 103
(k 7 9 0xef1de1ad5e810eb4191f14697c4cd6c72763be4e89a3c3d9324790523c54626c74a55a12e47897639f5469b0992b4519321855b534090b47c9c8f792c8c0562ddbe73131de51e4b27478992b4ada4a7799e52b3)
(br 93
(k 6 8 0x11f41c4a60e65c8c4d9536b921659df1b094c1dae599de570a57799632d667307d16e956b8952b5deab)
(br 123
(k 6 9 0x47c28cee48d1f130a0c7dd607f569fa81137a4a3e469b0a0c34a4a3e2648d1f7e89aaad292469aa3e4a21b5b23eeb97acc63a263f9331672747886d6c92bae5e2cceb1cc869849aaa61ecb)
(k 7 9 0x338b32ae52fd24a77a268f20a2ac8f1d72f41e82ad0c746d4b3d9052551355adc47a3e3ac6392347a26260fe4795f4b041ce513056b8832525591f1315628e7547c944949591a3efd5984fa1e25cff6713e3fc4d970b))))
(br 84
(k 6 8 0xd713ecb0b76b847a053165894cc4869031311e8fc155a890a39c89b1368156897a430f2b596f71314c883a65ae4c55a20b311314cc8596bb)
(k 7 12 0x22a7f2ec3bd6a89079c54fe0d7a9ad5128f06bcdd1f399848a8c220f159ba3632c4f95a65c54368d75aa2427c835995acf1fa5b9968daeea651c5aa2494b3c8daeddf310fe2bc8f1966b9fe162b5ee26c9da1e4be8ab367847cf733d670f0b367a0c8ca0a30caf3cab41fe16d7a98fd2d45a8ff1515a798ad9db3dde8113e3ad1b6b89f7b8f3106a2a52b36784ce0f2919654c4aa4b476bc6d7721))))
(br 84
(k 7 10 0x569971322a30d5d25f155693344d059ca244cd16618cb4ca7482aec2ed2b08b50c4c17d168f568c328c994bd361164ca3d96f71e63cd062de2647c1c5869d2ee0e20ebb13b4dd1f4bd46f74d93347cf32dc30c8b8396e4ca744d90f46d6e266711069983aedae13e7fd1d3313299a7443c7f90f3fe2a67244faf729e4353e4c5234344cc6e1e14f3ea7c35d1513238cc6764c6468b7faed9721)
(br 126
(k 6 11 0x12147c9d2ec26e56f70ff908574ccc73ce5e1e71512f334e9215d863cacb326c9597617d12677ba2c909468f8959ac9b7b9215da649c8e68a92e3a9230a31525d3a19d213dd76c3)
(k 7 11 0x33cbb07349cbb92bdc97a26227337bce44c8752dc44d12997b8f35d8f367c8441a9e46cf39992f1aef34592f46cf36189b3cc3599ea331e4a1debb087cbcf340889ccd1ecf4c88b18e45ab444c9b67976991134cc6cf31324591e3dca34d9e6116cf16e8963c94db1511546d395196e25f3948435e82acc55e633c67a3c5999e8aa8cb792887d64aca271b22a67bcc679598aa8d869d))))))))
(br 96
(br 126
(br 107
(br 93
(br 74
(br 92
(k 6 9 0x22ef922f050fa45c7ca52a12ce128d1028e881949077c82ecf60ac323e2e9fe4990f3fd0e3fa6421e6232ea2265212428787f8bbe67aa5)
(br 127
(k 6 10 0x2525554984c7c7c84d6128da4c1c23a8d949f24ce13251120c643af43990e9991661a36524143f8e64090ebd849072425b90f4f2253331)
(k 7 10 0x2432b13d84c7c4163f310bd4488ec1d3d257257ca742f44ba3499205de24485a1f319a91743c87a9f0b84897af49921e8d4b49da5630ea70509724e5e3bcf62347b24d964ad6f4b8fca45e91729d12224539cd3243c53bbc879df351861cd331f9483b925a9af51717a4cbbe131b)))
(br 130
(k 6 9 0x9da74a5098a657a2b3194ea244b9191872124aa382ec3d179ebe53a0cb9ea054ab90938ca125c8ef12ebd6588ba4c7faf512ad)
(br 67
(k 6 9 0x3fc329febd0653fe4a9929c2e4895045ca03358191921e2266b015e83fe4ab97ca747c8fa1f4ff32e3227a95935a7c0c8ca0e2062e95be572a5)
(k 7 10 0x99294b311b949f29d0206529d295de25ca5a65661671913a8912ead5e87c929275133d094a857b3102767b179a94ab92ecbc40919495f2464ea0de1949f254c87fa249922a1bc6592844cd6029d1314966a404ba116677fa857a0ff459327d083a2dfea11532793b7f83fe9f3b45d97192063f87f779020feef4c827a0c7f8bae54b21))))
(br 138
(br 124
(k 6 8 0x9bcf422f379e87f1267323c1f67a9d50cac296734a88bcdd4a22e6511b2b4e845ccd3b7fc944dcff528f31e73310e3e9e73b4ad3b19)
(br 148
(k 6 8 0xbd13b190ef2cd1a5ea242cd1a4c52f2357aa10752351659877a8cb54088f25d7aad24a9885ab0c935194924b594742b5965a91216f2b49cc51a95)
(k 7 11 0xff8297b315049ea631121617b014e8ef15a4a8bd44cc6375916a1ff210f22b50227cd2a38e8ad16a8ba245192b1d468a12b4951ff21528ac912950ff9da172111baca357a14a46e56a111746a243ca3646d46ad88d24243594e89b9fe8b08b32d2b82bbc5654e415269f528a091baca244bd3baca757b19)))
(br 128
(br 94
(k 6 8 0x2dca127c9709f819354ba74378650cb8bad6b21129f14f41e52a1242aca766a870654f96e20f1d478894e8972cc8fa1681ade5295)
(k 7 11 0x41e7e8ba431d0eb3523a23e84ace52476aa0b3a58acd2d47173bc598b3438d703929030b943acc5993e0fa3291317a592ea39aa340de99599114753e27ceb1214fc2ce61664fa347793e1bd6699a58949d44393e8d0b3458b3858b335a6606b5117848975c85bc2445d46225662cd6a8d1d68590b47e96224b5818eb42ce69994853c5c5cc0c52e2e1ae067721681899a5c1e3a95))
(br 133
(br 74
(k 7 10 0x4ac4ed3c296b24cc7cff20a52932b923e2448ea36925667a574b4d2c48ad4cb17a3fd66539ce4a2cc972dc9326573290a5d865a52e52a49059e8468ad3acd42b4eabd92c24256b55b9094b9092b53d4ad3e27d2b40d2611b79a9505236991021cd332953894a3442495c1d025cc148191b3fc73a090382a649493225d0239af51331)
(k 7 10 0x5acc44f967250b38f90323aa54d444af66240cb30f29f0795095abd92d2c409174d53e11b3526f1114b8fa1f295992916b3181cf427d6a5284fad4a59e844ad4a59887f93e3fe06a507f5093abd928810b54cacd73211664253e2cd0916a2dc9727d7b314485eca44966a8bc255a29f3145c4eacd7305))
(br 83
(br 148
(k 6 10 0x50cd4195332524a3e51b4ac9da7f038cc14ad2d440a9211b81a56810eb1acc2518eb46ce69998845e9e7529e9992839a643ad1b849d43592b40d6e45d0322e8fa1f2b499767a95)
(k 7 11 0x3be62424f99289d25ea58c9848d91b14b1977a5c8b881c1452be63245ec23e44c9030521e959de4ae063ae2ea55c8889f24c87cd754b52c5c90852cee3288c0e6e41427e22751092e66a82a044152a9906b8192a7788c96d3ea58dcf446dde4662e1723cc758dc866a22f094663a1d695ae51b8889dc6477966b90994fc6e0b1f))
(br 78
(br 148
(k 7 12 0xcb1424a88f1dc875cbe4bd10f24b1f9dacc46d1e46d0eef157958b78d9cc46d170934ac765630cb58f828e2f350938ba3e950b78fad69245c24e2eb99e877c7c2dd7a77c6c519271792d2c2f4ef8d8c38f88ecad1b8389da568dc16329720a24d2a8b9191272b6187120ab916e499ce4a4ac4aadc83acd6b03)
(k 6 8 0x10792dbc779f31905cc1e4210e2f4d6a58ca5c4957a5645b92659ae60a30c994152e2f42f52ea513f398c34bc16331f))
(k 7 10 0x27a04ef22e77a6412dde4ca5c379094b8a5d4ceb2967b4cacc41566b709945e2232cff46e0a9f1323fc6152ca59cd662131b3fd3e26482c252ebd0a51023fe0aad4f921424ff20a414c2b91cd2a0f951a843fd1fa5a0652ca5d3c730c2cb5088bd2d469508bd2c894aa061bc1bd2b1765ab65293)))))))
(br 119
(br 92
(br 93
(k 6 12 0x97cf430d3a1ad1b450ab28447d565994297974509ad1b3509d3588ca227c9ae7a2748dcf642a50815291f4c44ed2eb3468731dc7b4ec1419650a34991310d7094867aa53f859a349ea952e95)
(k 7 12 0x25c829112056aab21e79a642ce2e5a88712ef35292b244f34c82b51e10556d2e3e7b122799ad869d1f24ae0a1294869e9dc15322055a4d440cf56a087799ac1ade61f65656c7c4ee5621c960fa8723d561f2f335cf54aa713a5392e2d505559112548c83dd2e3f05568398962d4d6a70f6294f935a5de6cf0b34a88fa2eab16a1ad87032122ce2e979a932296874d48bd142349998ad62301))
(br 127
(k 7 10 0x46445a7665a32951463d8a36592155a842d5562928cc7d034e88192e9558a4465a6626299143338a8a146499932a4a263e9f25228c8292942696ab0c394a22829ee3e1373cd25194a62a1558fc2459ca45592945c6562ad0894f83eced662249703e9fc67468754554b21508b323219e131f045c9612948978cac55a1f284d5484c7c42676426a725252449333129e44a5c4cdf24ca128ca7d2abb)
(br 97
(k 7 12 0x3eaac8f0889960207d20577590b228d0239977458ca741fc41b3c99a06919ad1647c80c8c7992380c56b612998a4498bcc9a92347e5301a58408c745ac40eb298092925a9e561fc3fa944088194a9c9d5da546393a4d4a2c4452963193e848c65232d63e2ac8091482a751ead1099a92394923213350874866a53e4729444d614b454a4ab539353e49aca4256f915b11a5d153a12953a5494c8576a1)
(br 132
(br 57
(k 6 9 0x4bc12abb0959ac062e27aa51595e94a9514e14abb4a96344c163f3b1074bd76678889f45a96382a24a117a4f48982a52958f814255c1d1b3526a8faf6034b0f35393d2959e29ca1255771b)
(k 7 12 0x25a9ccf2c447957012368fa9e174b123e80a5676971422857a0ee37966b15685893e814aaec538ab80888ab59e0ad469331b2ad7631c15b3d4c50255d2c4692a61156bb589f40c33b8f945276ab46e7a2ad1b2b59e0d61ae3663a5432e3ead5883eb2c8c96354e7a952b4ab04a94ccb9dc6d76a52968da6694859a244c46b4098e95156999f56246d9e52d2943c948286973555c5e0287))
(k 7 10 0x3ea9c952849291723e7a242bb50be428a47cf51f5385151f53bcd9e0fa8b32d6229c4a9627d1598bc7ca15dc6455a3623653bcd9e5d8f3196bb2364c94521f1b8ca9e7a2644ca848db3c5092abb12b3ce8a1e67321e3655a9e2a46c9510e4a8873eb2d6331)))))
(br 101
(br 127
(br 140
(k 5 8 0xad828a5a48952b6bac7292416a6bd092a55627bbe48a95351ca0c8c4a88b52ced7721)
(k 7 12 0x12125231d72b512a292955e88f24c9fa78bd4483faf430b1d5b090b13790e2ed29177095e84a8fb15212bb908bb7cc1c2e52a4f92956898a8212a56d7652c716221e121a48794af4589eef93085e98e2c5f347474e617b4910f5e98f2913ef98a8891294687d58acc172a50d25ca36772110598a924ed4f54e12254a194af44ed1b4abe57725))
(br 117
(k 6 10 0x20e40507b79fc95a028f08ba676f8c8bd80a7c2b452c654e0a794cac24c409bd4f174a853ac56614a8f14b8b83389f2b5aa4d8e1a509225192234b1624654a614f8404dea322e3086584a7d7b1f)
(br 92
(k 7 12 0xb524a256a15ab1c47a3e8788f43c92c7e0a950615096af90f95aaac7ba024984ad267ba17254046386f59c7ce623f4f2022cc81096958fc5d2e21f2547cf923f1711f37acd768d0875d86106195a2e9322e43aed2a4ac43aedf213b929192629395bdc4ed1e4e92b49c7d8ea5)
(br 132
(k 7 14 0xbb1292ee375f23685a7c918294bd4151e9f85d3d0f14a5892145d0f5d9ef1921e9e93d2b50f5891d2b50f948f92f4a7c3d770704fcd4ea1ccc75887ba3c27d124792950a1c735ec04244935685d8499ce2eb14a8b15993e1cd8e0894a8ea9706f40aec4a895ac9cd7a4144a94232a7c5682c55a814f84b4eaa492354e329e93d23b199da04734ac5c25c9f5daf4a78932c63227c9756b1d4b1f)
(k 7 12 0x1cc972ec42e9e8f9ac4048bc7d2ea310122f195e9f2f709d8c88f1bd1f949194fa541f4a147e4a41d1fa489f2f4c717a4fa5647c30bdcb1639e42ec63c2c63c7cc24ac8b2f49f31e2b4998846d4e7b9768ec95f22427ba845758e31c53a7e420bb3dd0263d3d0f95cc48a94e0559863b2b7ba3c5e8bb1853e20a95277215388eab33b8bc7e32a5)))))
(br 128
(br 92
(br 74
(k 7 10 0x4ac6b2068f16b1f07f5d8bb23e7361a8441d1f8ba06176f71774b95c748186b4b90722e33cf361c7d773512e35976b3041a846b95a0e0e6a5cac95a0f034784796f5d2ee3e23e37a246b2ed660ba1bce68325681adc9fa2e2ed4b95c7e3a99)
(k 6 9 0xa5a3b2511b3510723d1a48532b50a7a1d7610f075591e2654e6d095b0cb58888f11eb54cb1c10f3b90e478deb54c85d94b81895bde3b251114751fae86f90ad48fa064b8875dcd51ab3))
(br 89
(k 7 10 0x11e559e42acf3591595ec6425d1a5bca41d5252d63e9916212eab23d2221691a3c5dc3d0e42cf72469ba7c52c4ed1a5ed652a2b25bced631f39c2427c8f8e88f839371074c86f5aabb3f858b112590a349da52bd11a2f48d2c4e7350ea5ac463eeb)
(k 7 10 0x1eebd08f5ec2463895a7c8fa5688b1c838ab8faf4c2eb0952c60622cbb2ac8f5e829e6b94a54a7ac411d3aca43faf52a8f958752748f1761fd5647af426a7547b1e3ec32224863a3ad62484a792995b0e062d42c56b0926a51656eb4f91f4ac67cdc9d11995a3c8488f47dd628b2b61ca419eeb9b91e21c95b0ceb94a644852b75ac52aa7)))
(br 92
(k 7 12 0x4ae7a7d15a42e3a95c7c476427589712f2185885cc430d2f2995a545593a20b2b3ad4e4c42653b1d85acc5a8955084bcad3a14a5aa0b2b16aab538ab67be42ad4a7c8a724c5091f1b16aab94847c7498aad9f030fa4d4a54163e04e9434f9a94b2109acc54a878189aa0a92a1ca512529642a17c84149743a35661fc8727a4e9f44690310f2b52cc43b8a7a4cc341c7c1fd1a52932a112943cff43acd2abb)
(k 7 11 0x30c61ca4252bb619d652c8fac49584c5c8e88db3cab23a58c642d6632961c0c45519528a7ac6bb8486b42c85a8c85a2c41512ab2124252e45aedfe7588b2ac831dccf2ed86bd14e8f89723e16234995d88fd2c47e96bb8482550ebb242569770b7f897c74ad21647e5673162859258fd2dd6b3))))))
(br 107
(br 94
(br 128
(k 7 10 0x7f2ccb70fe9f0fe918a92cc9537925414955bca441d2a0ee83a563a3ce2a44d572dcf321f078281be06256467b1865dc1c1bd2ab792a742747f4a887a760a4ccd68f2320d72383890a66958e9398a85da2ab11769dc864aff)
(k 7 10 0x2949ea543fe4a23e269e88f95a8441d2a8ea2a56482c744aa2aa19e93347452cf505456322dceb06990c5412a6b5b9873392a74839fe4ae2a1cc9d9e8b31f44fb2e3213a6f0733fd2a4e922b30a628eff65a7e4ab10b12dd2a45484c9542475151de4760e50cf452a3a8aa0b1920e978be379df254e82563b0707196a2b1912150843d3d074ac95febb))
(br 130
(k 7 12 0x9d1764f5155391e4a51511551c81a4e75cf54a1d7292ed22654ec64227099488b98683c753a27a9d2132992a5483a268792a22683c745ba351e28cf3132077ada7e4aeb45ca7c3c194779cc4c5dc1d3b010b32163a9691d20f2d8097612d43d773d52859c048ba1292aed1a41c838eb8c90392ca496a323ba0f0103ba8ceb93853a2e37cbd0787875c9eba45d0796cf53ab9)
(br 138
(k 7 12 0x43cf4a110e8bc95190fe25f3d28519095968fb253a899a34659467d438a724c7f28ccb8bcdc5087d10e90d3e4a21d3b8cbfc5651d4a83acb4513e87b5087d2669da2e51899a8d0e4cc93a4622e676179c044ed4b9089516e8b16e9f998a522691d848ba464fd2d47253281fde6a112999c965628c97a1d2914629ea597ceca384194f4f27ca7a7aef9989f51bce329d)
(k 6 9 0x11945c1accb5c92a50a64f313a5c89ccdc81ae48ca767aa70957f9212542765e4a841c1e42990de3fc5d72bb))))
(br 101
(br 94
(k 7 11 0x1ff254f41567d89cac8a8739e88abfe320fe7d4249c82b9f68eff92ac41f62a2848f9e8ff8c87f2acb30de52a3c1dc2847d31a3c3bace8eff92bdc46d4a46d072848d943258490712d439214bd17190874a89f50c95febb18e23dee3dd052b2272c723cfb158990f31dd64548386ba7835d3cfb2d1219dc95ff01)
(br 90
(k 7 13 0x1151078ea84585eeb903dc899ff153a9f4454fa5ca3458cb68e147589133fe2a7d9c9151153e9728d4b65615694a9c1fca7a3ceb3fe6e23c3bbfd66f78ec9413b7fc54fa23c455fe7d16610af792ae51a21c58a447d21eeb10f829074390555946b9968ab15629cdf4f226414f795a3c5187f89bfe3b01)
(k 7 11 0x23e2621e8f75c0443c6b3dc87aed66b913d14f1343847c6453c95d64652b41c46a4af72ed72951767b8e22ec29eab333dc8f8c92d3dd7228a952266b176b912b7ba3e7a4951914213ea19ccf446cff4a9724f542bb0a123e7a1433745cc79288f958c710563a568f8cbde3a11f3d14e63a84ef14223d1b3fe5a13e63a851a4e47f9de11f3b63d1ca79df2b3ec9427d4243d1e23cff96c662aa5)))
(br 119
(br 94
(k 7 10 0x3fc4f92eb127458a7a8093d4ae2a7f2266192946c96cf1154051e2752e226cf233151ff01519ac8498646d4a13f257faec45448c95623fd764948abfe02b319e28e023fc97c25762ec23d8618652a3e272b14a3e9333cd1361c662aa1)
(br 130
(k 7 11 0x6d559c67aa50a58c85923e029d23280acc3596630c2ee7b09398848a72ed4b3d4084b586cf12d61c051e23c910f341cd643d2b47b0d3a950cf29cbb1acb32e887a4ebb5282ce5ebb4ad0119e5dc1e5a1566b2cccf24e59aed1a21e8f21e4052b90a5a1472743e7a990d647ccc5dc1d3ab9)
(k 7 11 0x2ad72cf12a5081d5429d13aa79983e93aa118689a559f2512a7f87d23447a764e20ec32cc88a0eb996c044047f9872d4a9420eb254045095653d3c61cacfa254a1119409f427cbb92a021f632ff03ebcd2a4045acac51c651e21c8f26695a32f32928ca8d42c34e84ec64097139591b3ce327d11a96a321fca71acbb3cc8f9ea54538bb46a854b15)))
(br 92
(br 130
(k 7 10 0x2cc3cd3a5e4f33588ebdd0f479672b08f5a92f43e7a11a8f80855a359e25e830fe6b24e87acc9e9014ad0343e9e5aa3d3b130bb969214b443e8abb4e89593d87aac33e5a8e8a2a5b2b43c92c753b1b4789d29c87aed6707)
(k 7 12 0x119554a123c27679957039ea9cbb232232992ad1e1d435aad42f71562557707256538752359e0ea7707518d1f2b4e8770ab28cee28cfe18c18475b0aad1ef708f55a9c3594e2751ecf8e847c744794659a74a7090c751b49956cf838a7083db4ea7d16695a0e9d06b5586b11ef741d668d07f898ab838932ad4e227030559ae9e95bdd1e23c9ba8eff59c7423e564ad6630cab83cb602b5))
(br 89
(k 7 11 0xff109122a3bfd7ab129c849febb25a5e847cac47c960a4647bcad0724e9b9171ef2595a7e3a22abd21f0508e90e51cfa8f9588f83ad62623c4953e11e23d3b258292b257115ac9c2d5054e90547c4c5ac3dd649451d378ea2a41c7b8d7374ed4792af44de3a48448e4af744cee83ad5ff01)
(k 6 10 0x2acfb13033de67d2848f95b0ceb1137588994595a3e3a4aceb44c30ceb95a266b22630ceb1ef1d95a3d3b0512b2ad253e9257593b27627656a10f795a3cab1265b9567d22620a8f95bae3ab5)))))))
(br 101
(br 128
(br 138
(k 6 10 0x584438aa31d0d3496f53c99a9ec7434fa0fa1f51f470fa1ac7d5591f4fb0c4c91a664fa1eeb0a98688bccd56d713989892ce6462d54f14653d473ec9676ff)
(k 7 13 0x1250eb11e63c4e0a45cb186a14589ee43d07aa92313153d7307276ff9283ae1b2b41c5b85893b3ad46b9a3c3c439465894f41d255cc8c5ad3248e9e21d2392bfd0b2d23a828b917263a44ff92c847ba1a1ef1d1eeb910f58b5c6b932a7bfe5a3dd0f44c4b52144ae487bae0aa920e8ba424161e31c871f49cc362628d210de3f94f47bde3a21b0f75939475250a59fe461370d9dcb5feb5))
(br 88
(br 127
(k 7 11 0x11b13d91a3707133191298395d4ee32fd04a8cb3b9486b919295ac343e923a48a11f62613e7d246ef9e909868998cc541f62a0fb15aa8674b44b50f2346d761df3b262488338d687508fb232b71b9c89dc844ecfb156b84c5366b9212ccfa5cced5303ec848aace766f07d8aa268da7e8f25)
(br 55
(k 7 11 0x11743d19059c96121ce621254c922bb21292a6daf2907d3aeaa1ce631b0fa8487d226628cb1c456266b84f9226bdbc245aebb3de2e28ceb1454ee1e979de98a6d6a16a9b27c4d90a6513d4296a9584c3435d0f4c90921a51e4a914d90f2444b68e4351928f312133d87a1546b9)
(br 145
(k 6 10 0x45b1c35cb916a8dc361e779dc2e5465d85ca8c8496a9b259fc4550944d0d17284c1cfe35c86aee5e3f51577a1c49509869133ad8e9f)
(k 7 12 0x4ae1ab51ef2521e8a8fe46d764950d7bcec559462acfe1fcef438c746d3f331363bc86c3cee43525638b943487a268aa1b3b20f5309b9d92cfe22f0d24ac74f851ae477a6c48916c711559936d70b9518b521b154d9fc9ea2a24ac799a7eb25d113638b935dde0fb133acd724ab916a35e4a631725a8455371335cb99292cfe03f9f626c723292c6d3f47))))
(br 93
(k 7 10 0x2329110f8c9c4a11314d92520a4acc4a184884a64912a47ea2aa16bca438a3a1371d4254221e631b08b3892f2548ba1f5121ef74887e96aa51de5b93e48cff0950c34486324267a929094949090eb59890746525212909514f65b314c890c64514e331435521092d52b31133190f79692d4ac9497a967bc352222a9926286ad41fe1a9ec2491a3690c9542ff)
(br 123
(k 7 14 0x2e45c9391525ad85431d05b9664d94a8975939899723ce420fe7f91f130ab23e267f9ad2211ef311ea526695a26b751c9c88998e8eff50c94878a92cca1a78a106f4793335a463a495158988a953477fc647e94142861116a09c5523fc8496b1d11e3fcac3fbcc9d88f1fe570f50842a72750fda4a72612564ae5e971fe8c9ad230d)
(br 68
(k 7 12 0x6b94b190d743d1e43d567fcf42acff9e89b2aca527cff929843ac55b5eb24647f8d62a51f3d529c413ec775a2646427e8f257f8559ff3d6bc844793e97a1e8c9de4bc9f25ec7758732ac8f6b892bbe12464aaa72a3c95fe18e47ccc7f87922e1e571ac9289f35cfa849fe26a1)
(k 6 9 0x4847113695890bfe7a954346b9fe869de43c9ba7cd7898ff1ff099e8d71ae792b2879592351c86a7a51e4aff1fe43e1a3fe4a77a8d36a1))))))
(br 107
(br 93
(br 126
(k 7 10 0x878ca1a12937c650d8b9c4a79174ace64a61a951fe24214b2f38d4e3214f1ce62ff4aa647f929838aabfc4bdfe4ad570f988296a72f1ff212568bc16324ad174be1a8909d9291726292bfe4227420dfe4e974959cd2aa1)
(k 7 13 0x1051058ca742ab2d8cbfc84a4219437a0d3a1632d42480c85ff2526250915416028688acac4e942415331915248c365e2649092142522952423fe12a192adc4361e12a929221c5622dd2380a742dd2221e7121512ab15248c34264c391a66ff968acc9499aac4aa3a82ca49189599a4aff908558a4cb53d7fa550d042a556225a95488ff50c961307))
(br 88
(k 7 11 0x13a212909ad73050735796624637abc48accd642440dfe914dc944b897619663fd0d2422bcb330e5a9d3589d2a4495fe994d8ff55c1c2ae2a4544553613b3d455334fc5c8689f26e4a2762b592e892a2a7f172971255cabe8e172af26c4550986a7e46f3)
(br 128
(k 7 11 0x115099c553a4c9ac9389151e270510a4e903488912a69992a828d69d5b83796e7fc8533250d68292352c2b2a3a7697251564ec164251c4dc8c55ccc8e9565c8ab7fd2e5b0713a5c89b17292a2a9d2acd61564e8d7278289d2449293d296a3c953b210ab2b29d44c552af3)
(k 7 11 0xfd12d8391720707435fa951724668e1732b465fa8381be1a91296959fa75932b95bc144e482c0c5bd2dfb25095465e62e448a929583850cf497c663a20e8ea5483ae5197e890c4c2551655891359870792ccc799334847b21e44e668b3ac51e4286ce422e3225f1786bf41de52a74ab9e89ea74ab8c92b1173fc8d2f86bcd122c2a3a724e8899d695c94feb71564953af305b91f2b3f8951551d4ebf54315))))
(br 119
(br 128
(k 6 9 0x2469b122296a30d68f5a8a3c9c51c8c51bfe5a11f5911e52d4727246ff8ac949c8619734711d4e895215732307f1ae96ff96c1c2563a8290513248d0d48a565a1599588f93b0c50c762af3)
(br 88
(br 126
(k 7 11 0x1febb06b2ee8a7112319105309133109d1849151849184e30d212455feb3186849557f8c3246324552986a6295147848454c233a6dfe20c8761a8425ca3a163212b4b92351cce620ce8bcaca2c3e52b9)
(k 7 10 0x2122e44da8c639730937cbc5cc1c42572f320e79a3630d3d4a67228a5aa8c948f39ea16130d0ab519e6266b52849b8d859943391664dd1c4caec4d895286b2a3bce13251fe3fe121f47fa6e5e21a4365e28b2321b13246ff92a6d461ff5528450a1a3e8ff425329b8d8af30c9590d1f68a84a6de715))
(br 103
(k 7 11 0x23a998a9fa9b30c7eae4848957e96a4b459c24236854dbf4b5448c728d52424fd1e6a95ccc4518fd8c91328c63c166241c89c951959892a374520e41d1b92cb48c91b98bf52a04aa6e0f2d1e7051174a91782bf5729128e145849761a31c89ce42ea74479468dad451863984bb2ec264a44d0908f28e4a4ade6c323679879974478ff3951a6e2aa1)
(br 93
(k 7 10 0x48c95190e3311230d10924531448fd46ce26b1123ce1b051fe3fe5e11248cbdfa83acc185fa454b53f486c268220e79c245a8a53fcc2fd988a508da7e62ff4c8a28ff969251673184c1c92a6286bcc99a5245cc38ca1a98bf522950f32664a2130722af326622aa53fe96fd4a87b1fa8a97452a644554a1c4997f9fe5ea1)
(k 7 9 0x30cb906b5cccc30e5a48e2e24e6b46435ae6669122e494a5bf5860c24b91921d86fd1872599a845647e9e6a54483fa9532113929fa43486a7e36434ab11b436129b79a268210e899469b0a32568f61861a3c5d0fea34da7430cb59291b2332f4c92f7e89d1372f79a254315)))))
(br 92
(br 131
(k 7 11 0x1032830f20687a6d2b1431b48412e57cad0612b96d0491478fd50ccc0ff2b9687f90a122470f28a515fb2b94841abca325cab9988328c972cc518fd4b92c495fa96a064252e9ba3ac44a9474cd4b829039281bcc3ba97482a6453cff3094f81c9426cb71374748e6217e9e7fa165b010f62151e46c830fa869ed5e28f0310a48d2c4b50b2b5992d21249499969fb4b1222460aa91fa8488da973196a1536cf)
(br 128
(k 6 9 0xa909982c8440cff4792340d364348290a30d3a8f10a29e8f4eade5648cff0de9d0be85598eb40c3ccff9ba069b0cf2bde65bcac7f8ff4eace4325)
(k 7 12 0x21e2de56fd1255190f4adfa79ac415142cae367e9371532b79b3c1225bcae4a4a52f43c429455462f2b7e8852a5370854d848d15514b81bc7d48d155147cade6f715245d3313d82a653a19f0f8490f11ea4aaa912662149967c750d8d859942a323c834744c96e47cac998a35885d678b77ba44418834ad3a0eea7cccf733d232108310648a8c5796685588991428f67c264b13)))
(br 131
(k 7 9 0x2847f91e1ad5e9122643d47848246472951dfeb112d479138784b5218ea755e7fc0484884a1e1e424309329d57896a7a80a1dfebb2064ad4b050a76969b8e83d8de9d57851e6e51e4b4b848a3a450f4e52142626cf)
(br 128
(k 7 10 0x1fe9920a3ad138ad0442a3a82a2b17115474ff4c90d3fd4244ad47f84ca15d641522b72061329f33c8f93a3a40c518d68ec8d5e10ab72bc2756f277594754c8a90aa9cdc9693d1ef378ac8c4551e51cedff25)
(k 7 10 0xcf3dc9113744dee6786f4243786584ce42589f3e9224dc9562a30eb284914e90f212a122695a45eeb7122294a18a90914691a6e97bfd622630f48d4b1feb116224442ac50e4b95f2f5d99e43cff26e95badeefd)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [105] [102, 106, 104, 100] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4) h3 h15
