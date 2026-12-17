import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.R1.H4.R1.H1`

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

def rootR115 : Nat := 0x2000000000000000000004000080040000000000000000000000000
def rootB115 : Nat := 0x417f100000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([102, 134] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([104, 116, 122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 120
(br 98
(br 124
(br 97
(k 7 11 0xf32567557a3c6591e9708f0bb839c5561fa8f3a85fc6c3fcade6a52365ba0e4ade69d15e23de611eeb2ecf7298bb17ef75591348d2722665cacfead15a798ad32c4dd168f3a93911f0f3cc938fead07f6597947cad0229c79893cf53956a1c539273742ac423c7b89a561770f11eeba192748d6e2fd2b11e9595b3721f138d8b52570f8391722623e6f1b15e14aeb3fcade689)
(br 139
(br 121
(k 6 11 0x8f1365595c34d364f9566b292a1a629b9371c6567f1365c8e2bb26e2be56930af4983c90f428ff3155898a6d775b09b97840aac44d5a38a966227caf2fc56a7238aae56f71567582949d38ce5771f)
(k 7 11 0x6bb4c14c9334d4abb11f54656ab14e256d355869a9577070d746dd635c1de568394f1b44d564ac95bf427ca795c6c14f2b3a9af073dda6851135592b1aefd75a3c7597656d1f10263047bdca59d71f9cc4d5647c558bbadc6d1311f23dfa8dbad26ad))
(br 90
(k 7 11 0x46d3e799767b32c559262ac933a8932ade68511622d1b1ee8dd0c91bad1e1d6659d49f3cd0ab10b79c849b3c3abf4ad2ddd64ad1b2dd7647d2f48c5c96f414e467cd5e68915a11f2b4a92b1eead898679568f3f4b711e5f91f55ab5d641cb71dead5d8ab41c959ac4f897a4d5abf08fa57517588b8d9ee247134ad5e8f798879eeab0ee23e56971163fab59681)
(br 83
(k 7 10 0x630fd3aa4c8fa3624e56ab0938db3c5588daacbb3ad6e9d2b47e889aad6e12343aec89aac3bbad5aa502ae367542ae44388f095a46d33f891bad16cb3a875adc75ab41d5164990ecb3c91348c25cac9cc6c34ceb3a99f37256a7a1d0ab1)
(k 7 10 0x69cbc2b59643c4f93abb3ade71f176568eb5b99626c4da742bd5a449729f79c8c23ccb15ef3958cb26e4fbce461763bd26fd11eeb8d92b48c24cbf7e9d71b3992334cf32fe9e25f130bb3adfa0ea9f2b596294658eb40ab434e7ab179c8c798ef2fd5a32d377e8f31566597ead75c6eba8b)))))
(br 88
(br 101
(k 6 7 0x1fc4f87553b4c9296ac708725ef3aca328b21e4589b2b2a769c1c5a89323d862d58e24e3cd2747dbc7992724f393fd7d16eb)
(br 86
(br 140
(k 5 7 0x7593769c5c48d2f6993f75a9c45b0c40cd353891618c334e2f11)
(br 68
(k 5 7 0x24c16c6f4fb4c799d68584b4eef3639a68b1a6758b64dc9116ceb459133acfec3)
(k 7 11 0x1e63cd8e55891bcd2f69a2c639a655c5c48da648dd6a7206799a634c8d9a697ad81b5e6871e68dcde7e1e66394e8b0b66b87521d1753a6c45b0c29d223ccfe4592ed39191b29cc32468989ba9e368b75d2431e166191315653c2c2448a44ca785b4d2e42cc313e3cb4d4a30c37986111489654e14588ab25942d16d3838ab31cd329cc32265385f44ca72ca2dd739)))
(br 91
(k 7 10 0x20aa74d90714a44a0f4745c0c15e9f9c92641c9c9d50545c2c319413a882c6e7226e1ec320e5388da274123689a4f059c89b29e1e6bbac2d844a4c9b5a88da3c9b61875c4d0713652a468389b7593f1fc4f44cdd16f3)
(br 71
(k 7 10 0x3a8b522e0e4ad9f0322628649657036790383aac558f76795e638af31e2e5a8c718f2341cac83de6f5995b3d16f309740e5a13995a0e44a055e2bc9712e5a922778d9374645a9228945b0c6790726e95c6d86638fd41c4dd8689ce4958c39b92b67bcd16eb)
(k 7 12 0x1129f222a0a6c9313e4d83f9dd271713644b0c44d37a4833e5683c4672137370cf9bcac9bc1eb28b0a76998627c8335d5630e461aeab4b93914eb967867c0c4190353aac95b0c4653e42e7295b4c4194eeb7e8c329c6194e7514e912722f8ee4f52b4e51953a7c29da629d56d78d8eb17240d4eab14e29d226bb4c29d22c383883841a7d9f39126892e5e685)))))
(br 130
(br 92
(k 6 9 0xcb11e495e66587b1d68f13af36782ea85561bca75b9dc24d4232cb74db1c8382ee0e75488b73cccb1e7074e9072dc2bcbb92bcd129f)
(br 68
(br 91
(k 6 8 0x21e9fbac89a0617725799d66f12e4d90b49ad446d258190346d273ae261d71379a2c9c92149d37b88a256c519788dc4cef1de82c3)
(k 7 11 0xeb2ecd315b4595e5d8af38b0c33e0633dd6698b52450f61a3c3dd1b14aeb13e27c7752aec3090f4fabe4a0feaf458cf5a89d0baa12bc45a9586f315e24a775d87f2ed16116f30f33f9173dd0babb4d3e17657c94578df1713f46d7e57ad48b4988b2b66f0da931222d8fe4dc5b45a9586ad))
(br 60
(k 7 10 0x236b715629dd65d92b69c1ccb3cc46e821574334e2e14b2b4c54ead11340c29936eb20643dd6775b99615667a84244ee44d16a579887cc445cba40cfc96a86b705bc94ba21f2545d02eb23e22d1796a4aa556d245b9261767731d4a15b13136759261dd4b253788f17626da642d56ad8b85d90755a8463a7e44d6ead07733de634d135688344d6ea54582955a65d4ccf0eb529dd4f39)
(br 52
(k 7 9 0x758e23d996ab09f3d88b7988b47a94b514908fadb0d4a20e75a3d4e9113f7991b8391319e75a3ccb12f47ca63b93f3ad7ef3a48679d68f1d646ceb61c1c57895a2d561ee776190729f2b67bcc75b2e72a1)
(k 7 12 0x2accf30c9124a5a9114b84dc9443c7f92ab5d616af367a04578935d88b5586d3ad8631cc35284d986b713ea5488bb2bc69977171964ad763cceb25685aee7e24c971265da7e3624d5eb520e679d61d6ad8b85d95669c1c9733c33d56eb45833de69f1565b996975a9650339)))))
(br 136
(br 92
(k 6 7 0x12341c699452573f79b3c4f8cf4988555c5c559261dd074f89b24c9f3aad42accf419ae4f8699dc69a44eaa7)
(br 52
(k 7 11 0x8399eaf20e67aac33d266b8ab3cd3eb519e5583dd4f4588b23c8361ce44588ba791b5fd25e6a518667895a3e9faac61b3d0622c40d1b53a4a5a9ec53b2d3e47ccb44c22e2f4f0f6bf26e55e7b591078b88b2bd8641ccb5ace5e6a10c32dc85afcf61a665986a7196619e6b791861a068b34e0e22cd330d1711651cf761bcd4a91)
(k 7 12 0x11722c5d9e6c31d45b8c345d5a2ac8b156c33d8c345d2e2bcab3cd9e8119e41ccf8b86d25c9bab70733d8645d4a2dc8ba7ca722e63a952241ccf27e15e5dbccd38399f171e66589f5d8f357ad48b8a12bc478fea57992b20d9e2bcab10e55a2e9712e2f95f07156cf2cb0d033919e55a2e3f586528b71a68d92ea71032ecd353a2e61a952319)))
(br 82
(br 160
(k 7 14 0x75aac56e931b2367592b6995685bf44598655adc6992b558f6236878ab4ee3ebb42ceb21643ca1c7dd6831d6525772303f4d88b55c4c4dd0b45b4d5a18e87c4c50e76bb21e91a26eb2168da3e22e26ab5b9e446d5a45dfa3f6161dc56b1c6ba2dd622efd2b5a6494ad6190f27c45d767588f69bf4758832568fa16535d89f6988b1dd86ad1235d88b758eb61adece89)
(br 172
(k 7 10 0x97a36ad23633cef91a16fd1362dcc7569ae15e834e656f315a839fa1e5e74f02b50e918c8d22ec419aefd156b70ab858a9a2e46ad3ca9c679371370ee7134cade6c306998671838911ae5d9c5fa23f4926f391ae47a0e30cbb3b9c5e620422d2319063aac85aee862ac9b22de6136812168b699e55b17)
(k 6 8 0x45c87922c3186699d630cd39c89127d13250a730ec23ac8baec7334c12eeb38b0e730714b5464a30d170d72fe968dc969229e50e7675c951713683a564592b3bb0e72f3)))
(k 7 11 0x45c87922c32d48511730eb30708f5a850a9317112c32e88938823eeb5595e5ad650af316acb2069199e7595b33ceb798eb26d9626cbf0eb79a26d3250509dc9b143077999611ec309b35d9ef322e61c1d5e11e798f334e0f170d33ae0e8b19656e0ec35581c59f2b0adc6d868f176758eb61c1c27cab2be0e27caf67bcc758c383b2d6b39))))))
(br 101
(br 88
(br 117
(k 7 12 0x4592349c93a36318f345a3ede49c215032b24e1d535959febe2925cd0489a46a74f8a1c8d414d61f3d095cd44592148d4eb724e29e5683bf53e256991860eaad41d332d13e499072b532539e42b53261a7495893ab60a20e7d256ad3aa2cff4703295a793f8b94d86f0fa9f6987f2829b215321261d5a69f2f54e1364798d6b1f)
(br 124
(k 7 11 0x8da4695a7c1d4655d891a9da64261f3d15d91891a56992d57625f1363891a9e1e3f44296a82ade374721e31e5a8d9631533989ca6a6351c6d4e1763a85918d229b4ad6a10f4d8813fa46750ef51a1e852d6131f1374e63e0f34dad5395165e26c2156e3fab65a2d4a89fcd3959458c8c310f3b90f4d961959f66af7)
(k 7 14 0x12708ba3bbc9ec3c77a1c5c9d49296a45bcc5a8b9a0af46390a9296a9908b504ea52456ae499b2a6a524995a87990f492a28d9a6b992a126d21222c994256a2e64a265091093aae6ca21292ae66a5124627c26a56c96766ba127f3be9628e8b0de425354f9dea38d896c149dc9428c8b9c932b51de5a9233fc257658cacc6c9ea6b09109b2a6a2469ac24c3aca761e4949ac25a707)))
(br 123
(br 124
(k 7 12 0x1095590f53a542fcc35588723695aac8db0c46d867553a4423e879368584ae423e95aacfe25424d4795d163224d11226244bb43e8695a9c959051d4de1d622075a1b1c9549ae536464a1a5e9b2fc44d2b3d5ba645398650c87b0eca1fca7425514aa0a18637a6d190bf24ea254c7b24cc3a19fceaad1225b8c22229b123353a8932561fd5a812368f89b9b89395a66a2b5)
(k 7 11 0x204d3116b70ad2dd064ac7779a641dc4c96b2b7989169af414e29cea911093aad65ec30adbce5e44d43938799a6bd16a829e6991325ecbc82a6b0f95da45f96a24abf558b924a818e8ad2845a95663ae60a2d42ed2a5a8ea9b0951d57f0b1e68789b2fceab716a214952d4a226d192268dadd0b4988dcf45aa4b51236755fc745ba162b64e18e9b1434d9de1e0eb4124f7995c153331))
(br 133
(k 7 11 0x69262919e49189731c8da7e0a48d7a0ad4b93f0537ae43a91b5f891b4d3e1e57aa70ea2049398e692e6a22fc3a8975ebbe36b512b1deb7cc458e8e9da570723e26d3f235d89f3bd1f1d43be8e44cbb24c75b7cc4958b92d5365691f5d82fab44b6829b3ac8d8e15b1f0a656a7c3aafe4e0eaa32d477a5d070ea77c8e3699)
(br 93
(br 76
(br 143
(k 7 10 0xad4ac3ac64b18b7545e7071515a8a0d2d1b277514b52a4253b1de8cd8c50cde25cc7499c4eaf913b79879d05364ac5f95a5053663a193b8cbac3ac8756896a54424e24250f434d89d5b90716a75887638eb21cfead28a4a96a16cfe1fd8e9ba8a3323)
(k 6 10 0x11d8792d3fab4bf12397a1e247694460eb720eef08e9852a55487d14eb1920e28ab1cbc2f936425f30fa191b48e3241c4ba0f1b77cf455e3613621c9b3fdbe4627c9dafe0f51))
(k 7 12 0x27c5c91914e792e622752220eb3ad048ec948da3e4767aa8ad672505253c93b48c87a0f3584a044e55a2b56a50875a74f23bd1f13a9f5cc14414849d55a11fb29944594e754884f90ea725e87a3f094a88da448da3e23e87a8a056af90fa7c8f24aca19d6919e54e46c5192250ce4f95a83d89d8383f9dea3272b54ba0447ec64ea8612bd))
(br 143
(br 78
(k 6 8 0x3ccd312679c3c2f5a62e4992f5462f49987c8c34e2227e0a4153229c87c257b071722b4b94f893a329f4c85ca657aeb)
(k 7 10 0xb52e4ad102639c44c863a65721fa692e44da656aeb1d6a88b92b63617ea32830f172eb1222e4eac74c8a3146ad0ad3aae45b97e2fd7256a6612063488973ac6c3ac2456d456af923a1d679424ea0eaeb4f887c8c4ae2248d3eeb4c889ac67903aab4f24cbac5689f2a6872729aaac754883ac44932dd331b7c858df291c3c7c90991a8c58cb23aa5c48d324d5233cbad7aa7))
(k 6 10 0x3aa546989f75ab4246759d55af911348e1e758eb4faf43ac91a6b0f27d7aa10a325e36098c75233e55b430f9a1c64839f291ade1e99))))))
(br 107
(br 103
(br 121
(k 7 12 0x24ab12d414a7125489578af3ad7217e4e51e592544aea2712e451b242067118d4645a256b35146425250f940a549292a99579092652558a6c4c93b4bc4aa4b1b578995c81648940cd42e6371111b5193d45b256afd)
(br 129
(k 7 10 0x49d3f172648bf4ccec2c64e91a575116a5d9530b1318e3570e34751c6c8c87122c425024950958838c6d92a39ac1c4ad328c8b50f73f5264e46451b245a94eb99ac4464a2213e51ad4892e451b266afd)
(br 117
(k 6 9 0x14eb12d45c933251623989b918224e2b5136b151c6c4c9468ba4e95858a8e3626453ac4b92d647110e6299462e4b59384497335446364e535112b513549ae62efd)
(k 7 14 0x92a644094a212815182af514aa6d194cc8c5885ccd4102719ad4ce623a8894a711de91a65760c94484266a8c9f48929d6226ac94a98c2b69bcd6121962e92916224993252a9b12a4c89922c95579070819aa256a20e4d512b5649c44f49aa256a5651748c539193e91729d133558bbd471b))))
(br 93
(br 76
(k 7 12 0x22e31a8d110ad22444a8e36242890ea319c490a564641d3d81adc22d1f52c640e24a94af94465681911089ada63418dbf4146839fe2e2769ca23630c6a38f88fd4c9395818e3e5fad4fd17ea38d93f20f3b1114a94a92cae063ac8887136a9438ad48387f26e229522295c964751282398318f75b5193f51e06ef)
(br 91
(k 6 10 0x48c24289426828e8a72d62275084a5636ab11275919116790775a9168952889494b558cec2755a3e56240d1b1f31f4892522ca73c8a74851305)
(k 7 11 0x45c7ca0eab23e9593b81a3645da60872b27f69c5e0ea50d35587ca04791fa89529ec5887f3e4890feb14664646455ceb3c8fd44d444d9253f9deb1819174948f9518bbad0349848cfc4bc7c82a4c3aa0a92ac422e7f3c90545d12112950fe818fa95a6ad0818f90f2fe36498f94643b92a1dd6a895288913531c642b71b4252587a6c48e127f58852c6ddea3)))
(br 143
(br 117
(k 6 8 0x1251067994699051a7d263cdf22729fc45414cae4504a544ad4519e62b434e2ea3408a341c4dbcc4dc6c5191779b4d3eb1)
(k 7 11 0x20e7309b58a5e36ab1092948907fa5c8c4e612f98989905698c9b58a5c4ca0a8920a9ac1e36a31325a8a525c504b54da2636f314e498977e8f33f89322491a9d4629ca31e6932ad7209f4e9bd0919220b1b4fa9d6e2ac4d956ad3ccb724a25d0a11b77a6c53a5d5a29d6f7b12529d6f2114a20b4129d0944925425178394b91a8d62d3))
(br 88
(k 7 12 0x1651f2b29d4759070759d54f1b2371151cd4559a648ceba089328cab4c883b4cf315669c6e1244d033acd346c34e369f53a14838af159778ef53c6e4655844a0ea340cf31124cc8d3623c9b2ddd6b50b779844cf348cfe24b1348ddf4b22625b0781cec4d6b64260e2256f1b5193f233075589aa7c28cf341d32539fc225325a91b53addd747)
(k 6 8 0x24cb72ac2ae36224eb5b9d420675a7d73112261d71348d6e0ea2ad0ad33ad72f90639a9fa57c7589895246256367569b24898a38d8a33f491c460699)))))
(br 95
(br 133
(br 121
(br 76
(br 152
(k 6 9 0x5ad124a94b1d50431e8e2baf746e6ea7856912a51065ca14308fe952baa7a82759fd9440c419733fb58f728e9f05)
(k 7 13 0x819457bcac5165620c8996ddc50656294a12243f9ec9b9b8ab14a44a4c5d8fe9b18e5d8fe7b4a90654521504639767b1ee1ec875d9b5733f117519214b5770703fa6c837b83f8f6955d88d9073b4dd46cf0bd5063e0b5da5419fcde3a2833f9082c9fc52c41d1cff791d489282889f65aeb))
(k 6 10 0x1e4892e4c904ac4505ac93127e27dd7415c849ab5927d10a0b93acc4898e8b95e89b28d92224c90a39b92b5952c5c5092a44c95448499a42b4a8a9f114f9d572b5))
(br 131
(k 5 8 0x3daec578416c6995d81868abc92d88a65d683089458a8c15354456a26b4b58e2ea3)
(br 126
(k 6 7 0xb9172eb33c3c88bd0512a5042a9d72bd242988adac8a533ceb888eb24295a2531a0a6426606498ad2254a28a9928d9ec9)
(br 136
(k 6 9 0x559334308712aab538a10c228a51c64ea954ca945c90e113a3a2c9f8ad8fa9d5628b2727ea3cb532eb1d6132bb132eba1883083a1a66064dd46cf)
(k 7 14 0x8c9928ec0cf704ec844ccb522146998ebac415763260624cc97b8c9638ab1765798e991595c9515656b053267e4c4aca3264d1455b1ca352905294828276ba778e83b87563cb6829975ab4294995d85396a9b22c852b44896a991274cb3c22d6b3f81848a145aab49091d3aa648b8b54ccc526265d61134349c64cdc8c9124753264b3c5ca3e9bbad471b)))))
(br 123
(br 121
(k 7 13 0x13b12a9296b2b22635855e124ca967627456932c94d4509255293351958631323e56b2b3d91f4ad13559fc9aa368f846d2b4cae42e4ba45d1b2a31f28aa8cad32f90b995b3c4a89544a94b616a283514ccacaca622648952c0c2e64a4c41d4894cbe44cb3cb69f9b87f23c224fe854ea6c9d8f94c6260739dcfe3e4c636b7)
(k 7 10 0x2ec1fdf2c3206b71434c9861365bc748ea962623a2ad4a2771d67a3c959764ae0a26d278ea6452c44cee3ab781c944e9929ba4e49d9e136993249ba4ef989c448e9195285bd045bc75322dd922d51926d9e30c4cad44c9871911e4c53b4ad434dd329b22661addf31b))
(br 103
(br 121
(k 6 8 0x8496a92aec2e64aeb1d64ed2b16a2ed33430a19293351819fc9792f27f1f5d89ac944ccadd62ae9f09975cfe369b0b5265d697a06324c32d44967e9ba7a98a6636fd)
(br 117
(k 6 7 0x30d191329b28e136998e8a32e66b2527e2664e177438191d8d883099a8c0c4cb0e5711051d1e4e17ab92266a47ca3c9e22fd)
(br 129
(k 7 11 0x8da769f2371d116187513fcac22240cad16475562e4ea12531cad3e224b941a145d841bbc8b648c92ee5e50cabcec2d9163bd772f1df1b8e8a2c645dbf49fa562ee867f88a649d9110899ac6d3b4f89aced7650d3b2871b8e92724a84ced92a3)
(k 6 9 0x16a4fd51286a8a6d194caec214fd398992d4449331d1d5863f4464fd3bc4aa4a8bd0d26995d89f26a5d8892653d8ebbc295124c837a057622c9564a6d471b))))
(br 143
(br 117
(k 7 10 0x14a5e91d44556a7089529568f1fa29d4a494a1a9d56ad12244831a753e495565ea8c44972444812964a5abcc5d888a82b91772531a2618c8ec95073f40c6bb0c69da1c450625a4e9fc9693a635191124b512829b3f5e699)
(k 7 10 0x1329b63888d2d2751be45b9fa839f22643253a32512b726c4fc1d471b02dc9b51be636f314e1f2935c8a51fa97be431c1d321268ca64a30997cbf6360893244aa64fe172994dcfc0c6994d8953fc1c5a8fd5c8994b51b4abe5e6bb))
(br 93
(k 7 12 0xf32867e9d679c1c7c94a295327ec6c44875ae6224adf21dead408ef28cfd1faf3648b49d4b507ca3b2b444aa9546441e568dbf497a0e1d53f41e36ef4ccf42220eb92c75114ccac3ae4a10e7f5692579cfe064c4a1be47c926ad1315c84c94a8992bce2e2d44da8c4d662fd8d85a946568baf91423cc448893592a04508799fcf21fc79984a344a944edf24960a4952b88a660f51)
(k 6 10 0x2647cc4c2de3a888bd0b728d2f8ea66624d495c460f030c38e8bd23a51a644d546c998a0f1b236224695b9f241d1b44c3d9fa61cae222dd7aeb))))))
(br 119
(br 133
(br 131
(k 6 9 0x236b70b73a932264b564921418c92f496a6646af12146d6a52cabc6458e0b21a797116359273358ba8c2652a0fe751ec995388ca945aa2ec912145d9282a64e61634cc85062b32d26aacc6d46bb)
(br 141
(k 7 12 0xb72b42f59e5b8b5918449928b2aea7075398b6992d4af81a6c25d3221c9914a44c5d5e931164a8895a94e2955a33c98d94286cf4fe429511990a9449893298e6b54caec4d51d2955e91917988a123aa706f5da6d9ea3)
(k 7 9 0x1d55f5b4c453845ec6b12f536cf12d5d8a30bb4191d415273f9cab4968ad5a8a30f244aed4e2629fa4c4751256aed322d44c592112b58e9d48e88925cea23aad5aa6453af427e9b29e622e52e24d1312d476b6a344c1672b7)))
(br 103
(k 7 10 0x1331d2ec6485e97258bf676d317a648b1325161fa83a7e76324529c4fd1079d8474be8997a64a35dc0c7e89f5a8b549855d0b1d14ec91364fa2ebd13eb1698448692667b1d0998e93ebd26a4fac5462ae9b1ec4d87c9c52afd08b1cc934a95324d369913d4d52a4247d0bda9aae6f4da8d771b)
(br 93
(k 7 11 0x97ac4a58f89dc7dfa83b4c1862fa64ad97845cc5fa133214b5358385b9fa812f497a642f56e4ccfc9ac1e7b0309cbe65e2b4892a69ba0851cd5412829712af95e84c9a69715a4cbe6764ec9dac4255079db242de3a5053b4d5621c4fd649d4102a316a714d8c94aaf45951d4a83242f92e7126e634128626d271d3aa667b1b)
(br 143
(k 6 8 0x11b25ec709cbe6124e8588ea44d049c93a4e512f98da8c6497a0899ca46a35889196c25d235883a92a9764897d8cc952a6d5ad3)
(k 7 12 0x22e72f9123518fd41d170315a48d073583e62691ab516c310744c7ec8c3ac6d3610748d471b05aa6e47035b92310397a46ad6187ca6a919d485075979279d93b1d646ad6994b2465ba5e246b1246bd1331d21ef951c4c48d621ec9b4c87b41d7b031f215b2f15b235881d5fb2341d92d3042a64bd16e89926919d5361d483a46b12462563a48d1d3aa64258eabd51842ac44a8eac969c6d4f3d)))))
(br 92
(br 83
(br 94
(k 6 9 0x2dc2aa645b9d46792e40d068504dc3d0a838857e91340d6eab0855b93641e060b28516e758d8af85a8c07542a6e364adfa1c4858387510f9ea156eeb)
(br 79
(k 6 10 0x7bc2c132738da26ab1252b4fd25667c450755883c44828eab74dc0c13f88cae0621c759191b09b8dd4c494fd4465683c0c26e4b234caec89a0e478750ea795686f27295a4b1148d32222754156eeb)
(br 59
(k 7 12 0x31a5c42932731f26792e9328c43e3611b7cc3d6f130938d9ee5191b67c2c43d368590f2228d8f65bcfc88c1d5624d9f030a32167b64aec236f90ea428ad2163f11559055b8fd085418853ac459e47c428eacf4cbac3f6163f51195858ab4588eb3aa1636564f90cfacc144e4eb3509b568855592b67c44c983883c7d0b23e931073ab254644d1b1d61d69f0b1059fc7d6ed3)
(k 7 11 0x2643a933231ef132263f656d30912b60a2ec479329123ea33a88926cad5ac6c2649fcacf75d854c8fd0e6aab28c4caee3612b888ab7e96f3f19f1b758750ea439564ad9e856988308567c7450d6e26c9faaccf889d41a6559d467a0d0a1d48756ac455892aee464fccf24abb88856a0eab26d6e9910e2ed3267b26066d))))
(br 103
(br 131
(k 7 10 0x8586326a9f3dabc8491724af357a369b1061324a93e738d895c4606ab1254d84ebe4c9388f91453e96b1112ac93d95146c42d232f8fe1d5369f0755462226d92954caec5092a2c49d255762568f2555632436c2442c5d36d3)
(br 77
(k 7 11 0x1d5d68f1565e951555113aa142f50a236919d48579c24274858296231c9d25593250eb48d8e36863d95112a8771e691a229f222c73a91107388c2c88bac4be5b230571be7e7b93f5d95ef346d2a4452310b46ceb4ae22751d683106238af958eb3bbcd0a99)
(k 7 12 0xbb3ac26576559271b34c13e895d9d669bcc0e71b55976265d66982849d1c57669c9449a65e61a6ab125216a8ad4f71124af31561fd2699959dc9594f3e8d3495fa09d9cabc2bda61d73534e5725425e618ef33ac2ee1679877465d71f0f344488c94aa23b253fcad32832362d4999589702d6229296c929fe570355895c0cf70f695b1de620c9f26e8fbcc5aa2e4d64b2b75895aada68f)))
(br 93
(br 131
(k 7 10 0x752d43ac1421d2af905d85a6a3f49ac247ead5f213a8ca167d2a2b588a7c9a9354162e8489a8f3a39dc51a7e4ab11174266a4451727b094a89527e4a0774b9ec8707d9ea7d6ac928a09b5aa1c7f368544ff111093fb252a5440ab11324e70b1fa3cd238597c438e648cfe3aa6d3e99)
(br 143
(k 7 11 0x3e4c909f448eb42cfd12ed33b8a0a7c649bd36192274ab3a9dce2f312e7c9052543bbac8ba125abe5260de9b4947cc1562ad0932c4c94489f9189f2c5d645d09112b57ca8c15a7fa19fa256322568cb1c1fd12954194121c7f0da12f91d052b3fa5450dd628c3fcbe46c72362249179a7d3699)
(k 7 11 0x3f4ad163250f75458e990eb3e90b5456a3e4c97e89713a4bac487a5e4156293569dc8291206f97a1ef37c8a36486d0ea775882d5f258ab656224246ad3aac4519e6c9a783f8de6d12d3f95e951673f8bec7092cfcfe4f88957a5e2aeaf43c9eaa285cfc7bcbcbf2b10e3786f326621bcc9449113cdf210e44ad4978da6393e75106448ea9591d3d329b)))
(br 123
(k 7 10 0x13f4c4899da16b71f247c449f3135b885a258e9312e256f37c9111118991185a658e1e7092262f4f9799bc488da40cb623b3f85a656e9b0b74c84dbce7e44c244b589c4447d22878935ac6c8fa56f34b82d63e2d6271b2565bbcdf2ab12e2ad5a47c45e3e970de9b7989b1f2ab4795b0de92c4d6ed3)
(br 133
(br 90
(k 5 8 0x3b9fc1d67588a7c13f4c9dd2619249cfc4cc7c444ea9f4db1c88889112c907b4f9d536af)
(br 139
(k 6 9 0x15a1d69f798a334ceb8f9ac3f94646d2e7588fa8d1b3f4f3699dc8d94328c64bf58e13e8957a6c32464a646f4d9051e735558acac428e6abd325a707)
(br 76
(k 6 10 0x4fc75c7c4f92e88d3c20c75a6e7e1d53e1369f0369cd373f2369fc7e8213aa3a7adc47d3f3b83aa7c75c7c1d4e64983ac46833f4db1c48c95cfd4f4d8ab26e0eaf)
(k 7 11 0x41d3e5ea8c12157c1d62107579d622ab0a3589073cd7a64b4c0eeab8891f27288a7c83272889dd460938fa5c8faacc71263acba88a7caf7982bd3e639d425d5646d3e63c155a1d68da8ca1ab44d9d62369b3acea1d6a19de0ab712e27c933a875adcc727e0a1dcc764bccdf41))))
(br 143
(k 7 10 0x2366f264919f2212f941e36a309b8784b912998dbcc919f24488911d4c993233e53626447ac43aa4dd6c71e6132b14b8399471b839351e623e36937c9172644a8ad3ccee9375aac25c114758bbad26154839d59225c2ade65bcfc559054dc1d6209356b252a0f34d8eb51c5c25d0a0df073ad2351ac57ad3)
(k 7 10 0x69a8c518994d9355596e1d69190983a8da6751e640ceb23684bcd6e3e4eb0ae3fc1d563cd4120f0969a14106af12620d32b77988d91313226f911e2bcd72320692a3707518b775879cfceb23695a4a53d2590c1d5747)))))))
(br 133
(k 6 9 0x17cc2bb1a6a70bb34cbe41855b4d4eb114e23ea72d6725163216e8b0fe254bebb3acaf4cc442666229c41a66b20a78ba8c8bb4e73050f35794629c4b95e51c5da6c9)
(br 93
(br 130
(k 5 7 0x274a4a1c7f23e57892bccff511221ac5f20d3230d3ab727e5663ed3)
(k 7 11 0x3ccee51d44425173f919458c33ccee6124697884c7c34d2baccbd23419232f93b92ac4a292a34e4a28b1714aa7494f25154f5645296aa29454ad0c2474f2fa3e5794512b593fd45322d6a3a468fd1633111860ff6b51c96a629da47653a93b2645bbcc8493253c7c7e94645ca73fd454a246a745c5bc24994a8992243cd233fd456af9))
(k 7 10 0xab30c89186993e46187569b247592b559a6246751fa3ad6e20da6856184ada72f48d4e116f33ac959fa8ca4aab11b5184fd22b73f51675b0e8eb1079a5ca33ad5629d0922e4191192895c454eb109653cd6204954db25a71f)))))))))
(br 124
(br 88
(br 101
(br 123
(br 149
(k 6 8 0x4e47fd448ca0b4526aa290f9882acda93569391a74582a9c428853683fa6c79a3d8a23c774cad443d265140e293acc3cee5b48cd64206b31f438a8a0479a4c62a9462d651f17)
(br 140
(k 5 8 0x13728aa984591f5315a93ae90f61c6c55c49bfeba539862635d5162f43)
(br 86
(k 6 10 0x6f0df170de1868724c9e20a878b9b443b1c26c93879fa489dc948993c8a8c7e0a1e7090eec3969fc3ce5e44dfe8b)
(k 7 10 0x2368fce47fcec79cbc4e63e97a4c97a2c43887ca4a1a9238cbd264a5092529cc5d1e47c47ca52fb099444e6296898ab3439791346c5396b2fb088bce447a1f314a42d55222d8b2fb99dc1861e187354ee3e3ce5e26294a5b0f4bcee57c79cbd1624450cdebb12f2f91ef3276a5ab6a1c3e2e9b))))
(br 135
(br 56
(k 6 8 0xef395143acb43b89328e3669a9c51e36c312d8a9192a452926790814d926d39ec5c8ba5e4ee3f09)
(br 177
(k 7 13 0xad4f4fa329fc7723e9f0f39e94b94a4c6992932a6c5187ea4cee0353fbf536b50a34d8ad26cfec30ea3c85abf418cf2ad3e87d1e5260632cbf43bab5224a46998b312564f8a334cef1942a9c9792da3841c64c57f83fa6e460e6a71de8ca8c9d851d1cc691a6cde25b470c598cbd2699)
(k 7 12 0x136f34ed2b0859d865a5c244ee3e1dc4da8e8f1b1224ed0ad30ee4d849c5cca2643f9434acee9bc386f28e778d92309b1de92b527b17698499dc3b8653fa6e1204cc6676a330c5bbcc4ee3e1de8f1b16a9ac24489fa42b4ef2452463cd234c891a6e2e246a1a64c396830e6b1f14e61d1e3626c4893d42a9da626c94ab44d6964d559a1cf6125b)))
(br 141
(k 7 13 0x47cacad22e9f11e575091364158b174fd444652295937069a950e9bc5d3e22f37778aace44da5656d65191776197c544d9054991644cbd3784ee324da8c30c998ca4444d6a61cacc74784167296a6e4de335d4fd1c3f4b5959072aa0b2a7b1c652b48854cde43ad5761266193c30c9f2b27dd613b4d52f277193791e631222125398d5a29cc3426aa9c93c4c91e233554d53943bbc84a7d462b4b54258f1f)
(br 117
(k 7 12 0x4a62622c7991861caebe7f2564dc829c48296a8118e758b92b3ec918e6798d749c5cf227317233371574e6bf2b4588bc655f96a3c4b68e1e43f8f29922cd389a562be54a327e87d69cf456c562e9f2521acad8c8752b52915b199b89488b9ed74fb918a3ad49687f45b0e56ff15a389368c8fe264b512da48f3ac84d93eada8c5cf31f)
(br 105
(k 6 10 0x48cff252b510e3793d4fc5c9d89d9199ba7b5d9189f9589f1de4fcf5298bbf42143793ea513f139e8851266594c24499fe35826d6b2f10e52d534dc5ddf15)
(br 99
(k 6 9 0x2d456c5c8b87dab65a4bd190ff4ed377dab51715149151b99c5393288fa46ff19494cd447d0ea511651c555b09)
(k 7 10 0x8ba2c1fcb2b516f15b2f55d171515aabcb4388ca1bc511fe40994fe22a7d1953e47d2945447dde555153f9955a454549de4e4fe656b889cf47f93e91c1c38891d5491cd5153f9deadabc248fa5e9583fc7cef5a9f68b87fa2e8b7e89b25e713bc48d1faabf4b50b54565e15a3296b438f87113245ab45bcea5a8ca9b919fe12bb)))))))
(br 98
(br 121
(k 7 12 0x8f5591b3ad264d9f626c75a3d866519e1dd561dd6e156ad1dd8e2468d91b778f789d741de6d8a92f7ed3d1623c49916af1a657a6c47926ab8b84598f1b7d9e424e5e9890f9489925694b0cfb9cc14265163ed262dc77a4c9f358ab0f2b74d88ab1d0f25631cf24dd16eb25e95bdc13749979133be721966e95c6d1eb5)
(br 105
(k 5 7 0x53c3d2b23687c1c4e54e87895bf5066b9172d429e56fd11953c6d3e85)
(br 97
(k 6 9 0x1113f5071f675ce4116b79393f22c3a96aaf7e8a723cb775cac459ee4e47f13747a2dd6ad12b5b9fa4f475c7cf7a1a0f0f032a3d6a28b19a388523c8f99e579665623c8b56857687394c453d261f1b)
(br 117
(k 7 10 0x264a715647d8e1e59e44d1f5394c8b9168f0796383fb1c95b3df62ad4f4311756847d328323d8e20d9e47d234648fa46ad4ad4efd15a22ead43d1e23d8e0d69707d9327956a6c95a3d9e43d2b12645ab54f1b0fe29cfb20a8b5689b29e1e1e5aeb7)
(k 7 11 0x43c9ca22f7079539325ac6c879ee4589cbde222b50f13657cac429327322e0ee53a148f5ad0c9595b1308fa5c8b56a4e36ab01574363ab46395e2bd2645ade4e31d470af5acac4584bb3c8b63ab636fb)))))
(br 107
(br 117
(k 7 11 0x1171f65462e9344c2962e3ec3294a82c5e7e1c65a14e3e8e31769a8c24f054c9f6b70f29393514a4296e7911f4ad23539967e49c853ed1796c4426e5a42a0a07f9689b9f9a75527296a9426cd3a493938c562ef3)
(br 135
(k 5 6 0x5ba64425471325651b4c20a995d89b2dda72f1095d9a707)
(k 7 11 0x2dc7da8c09b389dea38b8af27e96a8df6f302f6967f8388a8ca4a52faba8e2641c97a8df655c3faaeaf1239699242894aa467a6c52e52ef3291727f234be2aa379c242dd26445562643ed2691ab420df6b75d84162e84c4c18e6a529478288f20aef3286520b4797bed47270f317294a8e2e0d6a39380fe718bbcc136f31024483fd2d3b388fb398ba8e2a253134bc42adc91c1c4dd4b8ba4697bce12d3)))
(br 92
(br 130
(k 6 10 0x3ec7dcb4759277dadc7d9a72f1a70713147c779a7298784ad6e997bbcc958933ee5a107309c48b932264c248a6c48adcd3a495d3ee331b)
(br 66
(k 7 9 0x1a70f1e7090bb919098f8bb34e56fd0d32ae6b1b20e132635584ccac31c1d7645dd611b63d1c31b3df64ac559770769cb45755618cef45d7647d171ee8da9dd61de83c5c418f795897cec5bcad1b87a9da6545f719)
(k 7 12 0x3ee371915a3ed093188f67b2423dd610641cfe995d8ad1fe99558bb3eceb1f6245331b4d93747d0726c31e8efb519a63ec51d234c8d38391b3acd388d16321093fa6c8f136ad1a64dbcc34e2e7d879cf53584a8d92177094bc69a1e51d2384bcc8c99277884a321dca723ea2a33887328c4399237aec96abd3669c6eaa75)))
(br 86
(br 119
(k 7 10 0x19547091169492987897a2e2a22a28cc7aaca612f31090f33fc3d363f493c4cf345b0c28cc793a2afb09ca87277d88acbc556132979aec5d89a936bb155a4a72232a79aa8d9e1165d9e458df6a4c6428c939c8a39bd562b1b)
(br 125
(k 7 14 0x1767f15191a8c50e46c705b9fd864d4a5414653fd468995116e47d1d0610628c630ff3aa0e8ec7a1841aee5f27020a6353a44388a731a8c47b1e8e44c25ce2c767c6c5d94e28cb725b1105320c633cd0cfe4792d44493ce5fe11f3912b9f93796d0c23cc71b67bac25b513fa6a5b86f0a744d2e4db3c57e6a53a6e8f8d8b7256969fde715)
(k 6 9 0x714243190519536a7146ab06526d462ae1ef30be79955415323f62e077279fe7120c10f0f1fe866584aec3f5761dc4fdfa8b07738837a6c6353a8e362ac41aee1ec3)))
(br 83
(k 6 9 0x28c51c3cc3272147237ea0ed309143d463251569c6c257110f22dd17397586307375b0c5a9d623347519d44bd055ba322dc8f232998aa442d51e5b8752331551b2636fb)
(k 7 11 0x69a8c69cbd0705199652f31135189cb4e5e4a4514b55793d69c8c1fd7645cb569cbde7150329fcd3519238385add42da648488296d325ace42d64745246554849335b949fde70f08b918c9294b513f4596a2bcf315799152469792f8a9c45aa8da6fd05e9a7554d4c93a8aaa8d4532887a730912f147394d576b58f937117aacbd3516e21d4622e593c8b70bb84a2ea33284790e37a8cb75ace62b1b)))))))
(br 136
(br 98
(br 123
(k 7 10 0x30c5165e9945c47d7629c28a64e60bf4c8995aaee8607756c7c56afd871b11765b4c2b55645a2e5c93926a9cda41c673415492724e51273414c8a8ab49a9459bc756b130a2619164dd6a9889b22c8f0b54f91f371023da62264b59bafe360cac35049faa2b58f80e2a932ce4328b9264a9a0cc62ef3)
(br 141
(br 90
(k 7 10 0x1a6a28508b15a8734867a2c9321ceaa90c3678bf23de6116cf2bc9f0d32be728fad856abccf2269f0f33d96ebf26ea1a3ea225c3b8bebb8fa04186925845dd6e8a47d5b9c941075c2afb431968f89f9b963959cea299)
(k 7 10 0xab9faad4599423caf569132feae2ec9f2fe8a4dc47caccb7ed044aea20eb197d94eb91173ecc3328fb8c8539eccb186ad11632cd353a7c24df62bd1647caf2fd86f3a0aa42ec9f2fc2fc4d97e9fa296c7994e4da565fbf40a29b1365fc4e8e8fb1e82163a4bf427ec7511474f8bf5dd163299))
(k 7 13 0x117045cfcaf61858e83172a2b917eab8ff2731fb1a65772b15a548ad4393231d9630cb5197172e42fd1647c2dd364194f4f2fea2995dc8c2ecaf1968b9185aabe568fbcc2d46b9971740b4c275322b4af5a916106992d45fc8d762b4ab13a5115a5dad44acfe5d9130b2bf45a64568991ed06a96185491ec30959727547ad5a727)))
(br 123
(br 101
(k 7 11 0xa72ac569533515a5c8a745d562a3374b45592d46573454c9d4a397647de65a47f3ad454c94e0f39bafcff2a31f618f38ba54a98ee3cd163cd8620cbb2368fa5e791d663cb4a195151637194c896afd1f1a72f8ba94488fd34cc24dea24bc50e5f6312f47d26699e68728aa8cdceab5)
(k 7 12 0x34c8fbcc193130d33ccea22a6e8b1723e5d8754da2649d1347dd62368fd05e6991d626e362371942a9c899e6699361433bbad1334cf3a89132eceb3ccd326ceab505c8994aaed2632453a458613b43041a76872747dd62643a99e2a43aad4f6262635b875c9d334727a16b5d988ab9aab452e6226e6e1ec8f9ac74c98987589930e97311565d9d62d6a31f25a98c5c55e622d66a0f639aa49b9bc6de6bf))
(br 103
(br 92
(k 7 11 0xa70bba298efb8d95126a9d7592b69c6479a4e2744d9d4958db24136998d91b4ad17759a631c27686eb7dcb4969a649c54bacd33a91b3ec408fb4ad0abb11f4d50295bac8da56f334c34e3634e4e24c9aa8693a568f759d6a2b5)
(k 7 11 0x32454ad44ac8f5abac4d4b504ed95519bb1c3c947969430c661927478d8b2aa29520ca79fbadf6ad09530c9594713938a326c28d2ac912a458955196a990c93cce61f43e9d43aaa264a5546a98d8a32b479a564adf6952d447d2b53a2621d2aa925a89a3e44e4e50d47546569975afc579139387dab49690a4b52a992a5d6d7))
(br 93
(br 92
(k 7 9 0x8b4515617e9317e57d4636fb048c6cea42a9ca1a324663647e4e7e8a0a56eb2331b1438cc9c5952a256a7d948dd14eb2da8a646991b49c8da4f1f3a83d8fe990c6358931fc7b2f8a68109b75a3647cbf939d6a2b5)
(br 86
(k 6 9 0x30c4a96a55d449aa748d9e6618af2fceb7d89eaa2a58b89312a21d963ccab2fd456a8113a4645fa3e47ea28cbaca89af272ca5abf4ea99)
(k 7 12 0x910eb41a64519223ed4a1d4938a3cb49d75a0d32bf08ca15223ac516331b4ca9c8b8798d38ba9522257511ff2d0eaa2c6d32cb09fc65225184ccfdd62147514e8ba9452a65ae2643f51b8f8997fa95967111927e57a6e362d48da4e3f49b48992a30f216cea9e9190a32da3f273f4c248d2709b3c8fb2abac3a8f643c6ea2995f88b9ff2d3f45f8b52663f1b6588bc8ca8bf44c9f68bbadae95)))
(k 7 11 0x1a72322e2fcea1d572eb19630c2fd6af39f98e2ac4eb0e4e0a96195a12b43d456acb22e545320eb515aae45a8b53c85a9e6721334312643932a39fa9c28c52a645cbcd7e9d7583aa641d58eb50754c98618e755ab2c618f35a932bf1320e643b0c52a657e9d1862948cd8d564b8c37e85caad6a26475325464e4499872b75a9e371f)))))
(br 72
(br 123
(br 101
(br 90
(k 6 9 0x1294c45bcacbf0f63aa6ca28774aea251495d463a8526245d1f4ac5592737a889b2fe92fd0b73f6928a87f47d3509abccb71da8ab45496e4a68626c474fead0de3fae6a299)
(br 97
(k 6 9 0x2fcad17e0de2e9fc6b56cb442a2a3f52a569447ea8647ca4c6c2a4e256d0e5a1d4a9c567226c5595a7f0dea99b99447d1743e860eebf11fa99be3719)
(k 7 10 0x12d38a327516e8cc5454e3e2fcff95d444aeae2b65e28aa499449945a9c66361ac44e2a47d2ba8ab6d6a712a3a89b2c7198a94a29d0a1bc8a9c6724648cc3c878bd2ac935fc6c7f839aacf35f87d185072b7e88dc64559d463a563ba948a9f48c89b3aae533411021d4de2a57a23e47a1479c544797e81558ad1195c97f4517e56c5526544a2a72a0bf4a915349a871934d4b17)))
(br 95
(k 7 9 0xc31864cbac106eb61ab45a8c35b88ba4c8987753b0d5a30ca9126b70499d5729b4cc6c3d91726439aaca1b0e3612ba09cc8323e16b4993b0dd6fd0b7618b75a8619fc61add5a0c21d5729b26ea90b64e972b74c95101cd3f419bc6c5a8a29f4952d6832b28294c5dfaf3)
(k 6 10 0xbb042d049b29dd6b713269cbc5a855ad5d645ca70ab47ad5a6fd053addd645cb529c1bd36995d89f099359495454f1f0b589a3d571b0a2a099209b4cd044d9574f82855bf4d309f3aa6d6af3)))
(br 138
(br 101
(br 141
(k 7 10 0xbf15628cab4ddfa4c9f426b1943ab44b8fb5b98e710fd146712b4de23e77d256a2a6ef8b9f62b4714caec4ee3215645c877e9645b92643956710ad43a7655c64da18c9b23f191fabfa4895adc9b27697c6532a7)
(k 7 10 0x28c7fa2ebb14e3f8b5a398656bacc713e5192b878ad27dd6638b53ecc32565fa647d9864cab4fe4e47d9c45298ead13626d193bce256a65772d22e7d8ad264266c6b524c2da26b1a9e1e0993fadcb516ea70fead759172a6a713656ad44ece2993ed76792ae16f472b4930c33ee8e7f9fdd62fc569fd8e2fcef246ff4bd768b))
(br 86
(k 7 11 0x3ad130539fe567792b9abec2468b5d93f22d2b6187922dd6fd1772f0de4789313a5da5449c4d7e24c4c89945d26bb778c324ca314689bbca084cabf41464ba528ab9abed4f1b16e3f8eb418bb1fd2a8983ebac8b28dae28c8b27452d3f619fc45a369316a45d3f47d864d541b19174be9ebb7785bd04a894f77cb42ccd5f6f3)
(k 7 12 0x999f88cb0d1f1b08b449861471b112a7bcd763ec2dca3265771b538a33ed2f3f43f89d4fd6e4b5172c71f4bd76f31265c4b8944bd26449bcd6e2a6b717aa3265771b4dbbc44c899f7395b88bbadfa1de558a0bad36bd1167dadde6d7051bec4ab0c5ba9e363bc9fb0ca4aa29abede609b3bcb31b0ef2cbcd3211622d77233cca09165068e22d86eb1464dcef4985f1469524eef5d88b932a353c6dfabf)))
(br 143
(br 141
(k 7 12 0x13b146659535d8ad55cd44d96e4d5fa4155b49157391355391952456cd57e2a67565b0c65972b58bf17655ae449b2d6a1328992abf32d860ca5aeaa5a94b3b4e4288f232d6a619573541482c654f510b726d194289306353aad5a1769b464b74c89330ca92dc2755189a657e52456c640abaccaea27106d2a7135590e2a2aeacb134ca4c54e76bb65879adca71e693226a332c3ce764caeddf41)
(br 117
(k 7 10 0xa72249d0a555d4451ce40b531a665a1d4790ad51d4672cb0c3186a31322954e32d8615647ae449b2d6a43a88b53cbf432d8632cb95a85aa6b3f0ad3f89d4d8e32da08cb2e432d873517e65a9424d96102fd5cad6a2f3)
(k 6 10 0x1e4a318630d473f0a213ecb30c9d956a73293b8c8cb26ab95aaec4d9563bd864e4fd187075d8274c34d8a0a6ca0ab576ef1764eae5e61e7592861c5e693163949e5970f15616eb55d98727)))
(br 93
(br 168
(k 7 11 0x8b9fecb1ff0713f7d84cbfd967986b997171f72b9cbac0fefb5687f5f837b5e732709dc660e2fc2d4a7658cb2657e2d572ff9584f9fecb2e44c8b94f916bf9187f12b65a7c95afe2efd12a2f8288de55932fb539410ea4cc6443ad5722648c972ae8871a73b266f221e2ecb4f90514a991329b0e64d92b4d6c65bc95a6b5743bf57f1b)
(br 148
(k 6 11 0xcb41c658bf79a72eb20e659e630e6a13249b2e321055392ad732d6e14f968f24ebcdde3cc53b2da70f099a19ae77c9c5397e25465438cb2fd6a35c9b29c65ad5a6fd)
(k 7 11 0x2fe87234ac41d725385684cd6d36f377826ce25688c984754c96b2d65c3c5196e2ca4ea737156c9c24cbf55e562fe462fe4efd0957d8994ad070be28a9b464defb5c905265715387717cb8a326f119a0a7d962da99133190f3a0bf57f1b)))
(k 7 10 0x35c4cafc4cae42270f49ceb82adc61a1ead16e56879c15ae5f89d43cd33ac8b96a2d5a6fd1fa3be1ef35c845da6fd09ccadfeeb12b698b92b4c315a3ba56b5b1c3d96931a62acc31864ad6ed32c669b2e1e32c4ad6f390b79f8a8cac8b4fdfe8bbf5d6a7)))))
(br 64
(br 160
(br 98
(br 126
(k 7 12 0x2761def332e1f291764d8bb2bde72f065b5dd616d630ef7d7984daecd397c5c34d1e34c97aec27d77431a7374d845b0c4fb4dde21e7922cd365c8c55a1e30d1e27cad1565bbce6e27d963ccbb77c6c26c8f548c32ec55976618775aa4c4291f174a8f334e6e2acbb0fe7fb0c559a661a3c698af79b5ce21fe57aeceb34c57936c31a67b95ef34188d9a67ba3c45c8745a7cff236699ee27ec638c3d972b)
(br 141
(br 86
(k 6 8 0xfb30c5797e2bdf68b0ef2fc89d4d17571965d8c357ad43bc3c3b9f623e7726e8f6199611e9347d5630cab22d7eeb)
(k 7 11 0x798ef32d53453ac30de623ebb13a5591e57bcea27112b579568784dadc4788f1de3eab136af7994543c4bad57616a614fa144b847ad58643d565f8958eeab1f63badc75afde63cc30aac87b2d3e1de5fad50f5da642bcadaad1e5d8cb075a3d565da2c47b0c429962b6ab30ccb47ad4962bc7795f453adf63dd0f0c35496e56d1f55bac9b9de65ad4ef39))
(br 135
(k 7 12 0x13655b2c3289f298ee4dbccb484d9aebb9794313695d8c97a56f7658eb30cbb23eab32c47e7e4bdee2acb73ca6de69907779889a568f91f79aac50d0ebb2c6cb3c92f136f34e85d936f357ab41d655c4d5a44d36448d31aebb2ace21c59632c963accb16e55bcc65b4cef39)
(br 117
(k 6 10 0x11f1f23f4315a6badc2872b7b847cad1f9cb2c2575f3f8afadf5134c55bdd1e26cd716f2b9f827e619194595a657e1c456933510e24295a2ff514ccfc3bce63ef3)
(k 7 11 0x55abe267dadc57976ad0449367d97471246979f6ad5784cafd1f23eef246fb5d8779747169bcc4e52b5b88fa2f3923ebb0eaa8a8a1fe732b6592b47c4ad3a55952712568f855df62e850ab258a92acef3922e5f85fcad1f2d8b72568fa26ab2268fa56bf3f92b5aa65e6f7)))))
(br 93
(br 86
(k 7 11 0x3fa3ecb23ef346c79a3635ccb3ce1f35212b193d438834e91f46ceb1970f3888fa8ceb43d3611f75cb45be468ba3e87c24ff4312923f516591546ceb7dadc7f83fd1657cadaefd25e28694c2458de7158ba3e23e50e5af38789328c79926518afb1c5636ef)
(br 92
(k 6 10 0x28c579568523617e1bd471ba890f25e75a1e38bdd1b12f2fd1f51a1e5ac268625e4bde70946dde99)
(k 7 12 0xfd46c519fa47d0f798f397a36990af10958e2a9979869cbc69a53177e8af266369521e4e5464544cc3ceb5b897c5c255332b7eb5c3be36236ef798255e68da6c4ad0c455e68dbbd32bf0b72468bbf54a0519be763ec6f438871a6519be2e3bd434ca94e223f090ae8514a7d8a528e12712465a89f8bbf44bd2328cb524652e3e7f12f50d370f84851a6c878d8b77ba652acb)))
(br 123
(k 7 10 0x4fa65571b1d68d8a8a6656b70af20ab74c8b734d0af31d61134fa66362d4952a45789596c9d5b952254fe9979afc5a8b54c8b92d49643c2a4b930cad062544d52aab2a4828a2a6d0ab9096254c25cad5e60e2c312a4caac3e8e2a90fab510a0ff514cae4eacb)
(br 138
(k 7 11 0x3ac7f2bc23d463f95ef311e57c6c246fd3cd863f44dc6cb0a367d82da6536f35791b21e8912a44bcd6e1463f44b6969fbccfec31f616cfb1f693161a59f67f7982da4e36af56bbc0e21c4fe22546f312f79bf55e28c22e97a4de6af56891b4ceb3ec899d67d98c8faac1fc7da8ceb91a3ef35bb5c3ec77a6477a767dab4419354aa2658ddea313a3fa3e89bade628c9f09377bcc990eb5b89377ab636bf)
(k 7 12 0x82adc5b8b779afc87ab434c2b4d751a97132262e56af384865cac8b9feb57e89cc4c56ddef30a916afdb19a6cb8784cc145ab2c79ae5d69319635ccb4fd46156ad1af391365cbcc79a8650e12cb8789309749ad42ad7265c3c659722a4ef5697e4e879bbc56932bf44a8e3623679afcd7151569725ab2dd71f)))))
(br 152
(br 98
(br 90
(k 7 11 0x6190755a1446d0f5591b61a3c8d9ee24c8f87b2c4797e41ca19d689a3d5620e95a643f51656e368f61843a3c959dd96752263f5a69f0757e96e5f91b7784f9336321e0e0d69925596bb1862fcada3dd61771b0c3ad97eeb2f8f719e5f8b733cab47bae2622c87a4d96ad)
(br 130
(k 5 8 0x1ee176f332c5dcae1e44d2775a64699d643d9717)
(k 7 12 0x6b856bacd33ce6e898f3a78ab215071761c48555bcc5da1e26cf375ab62e0a3a2f39878ab3cdfaa507520dfa22de6a92369588f2ac7f878931168f75ab586650bf8d865d5d5a2b4d732dfaa785dc9c55e26f71e65dc6c5d9970f16e87d3c8da1e7591b3ae6f6b4c8993cccb196a509b08f1fdee879d6f34c85b3ad0f42aac2acbb32eae2acbb32e1e75ab62e79)))
(br 103
(k 7 12 0x236a34aaecb50a35db5c83875aa5e63ac6496a4ac6d4611b3ce5a7512d51a545d8eab54cafc2ed6a12b43d365aa144d96a998d91b136d3838f746d0f3ade61a6b57eae43ccc37b850d370f3f431ad5760ca828c324d6aa91f65a986851f65a9e5d63cc7ba1ec312d959f679aec1e4ea8b92d4e5f64b586eb3f884bcceb2131309583c6d46ad)
(br 123
(k 7 9 0x20af33ac4acb58d9e6ab1fa4ad054daec415e67eb4c3ad5a45cb70c354ab48992661976998d83d956a91365bd14eb25657e267f79afc968f22b5160ef0f849862569b14382aa4d38b8bb0f6699dc55d1b8e976bf1a67e8751325921cbfa8cac5b9133f8bf17c7f49ab56acb)
(br 93
(br 90
(k 5 7 0x2dcfb1fa7d8fd34e0eb913b4abbc49cef4c9432a2849fd5abf0c22fea241cfd43e52cb)
(k 7 13 0x32c2dafe5a752145f93621e93b5cef44c14194e243cfd6b877a657e4b5051c596a50619691b49cef53cf21c477a142a2bf3be5a1fcf2998b986192a31e64c9ae65c3cfd8483fc243cdde85146758fe997da544150a11b27a8df64b451b261217e77a1e8d94583cb5054cae421ec33ec7ea2d093292724e7f132eb1330f3c8eb0c3438de9396f0f0a3a4f753a8fb32d07b294a7f9691714375bee0aad))
(k 5 8 0x3f45cbac35d6e5c95a65c3d0517e25656c3d96b5)))))
(br 168
(br 101
(br 123
(k 7 12 0x3fcfe3fdd647c25a713f88ec7cbf3fcb72bb5a641963f090fe2fe368f83aaa4a52adfec3043cae3e4acf32e51e5fc5c4dd533289aa771d2ecee4b53b4dd7e0b943c7cff11e7fbf41fcb2999591f2fc959fd5ab5)
(k 7 14 0x4245fc5c7e92e28cb58d89930c56ad5d71f1ae958b56983ec24d1f1747e72a91398b89761a9491a56b708b3fab447e7223e5656ad5d604bad4ea8f0d324e2e9f8db14919090b628cd343c5d3e2768bc251b5f85a9f684c8d2b7f8eb13e378c575c5c555fa48d3b3fc24499093f8b94b8b92b49543ad63ebb))
(br 86
(br 117
(k 7 13 0x6b97ec511347ed69909ba3e89a3d8a28695a6e8f5b97647d2b44d9e22ca318a6797651d0c51bcd7eb512346e6e1963e958f747c165359bc6c95bcd7ec316a44cbb23e2d51ec322630d1e4992b4db3d8a2ec8f28cfd22af36bc5c4dd133f91e20d13678bf256bb33e8626e8f2fc26cb627b3e36fb)
(br 93
(k 7 10 0x1275fd0c8bd5c3ede64adee17e7dd0e4e8d9b437a3e425176790930c5fbecc622a6f23e8ba36cf4da8c7d84ad0d7e20e5f6285f5bad48da4646c5ac563e30d172d54f22eaf95bf47d91f7992b7e85f9f743938fb1e613c65838bfa1c8e127f)
(k 7 12 0xb72ac0cf4aad686c324e2fc2d636fb8a879bf47dc9c619562ad7f1b62a2c44c8341c0b6b549c6df60fe23d6afb3f50719f1b61895bf43ee36c5236cf2368b88b45cc3958af96c9ed5e264d5f62fcfb44d6b1579abc5a8ab899430bf5ac6d8647d3722e5acac58d37368992bcb52dcb64dd133fafc5aae5e6f72266191b8f9172d4c311e4dd133f95e48de623cbf2be36fb8a8f344c6196a5fc6d9ea3)))
(br 107
(k 6 8 0x11317693bec315f6eb1d6424af898bb7da8c91c1c8b9f63ec57c5ce2264cf456120e3171174ad8a9975bcc3ae3e23ca318af334e2e1769915e5dc5e56fd)
(br 95
(k 7 11 0x75aa454972a30a92e50951c1c94a0ab70fb30c891458d9d6c54e8225471354972f3127519ee47431cadd63ec5aaee0e12655916c514695a6c5a95e4594659156758cf51a7c12ab562936bb8d88da2aa32ec5d8da2dcb65abdc5b9125cbac8d8b526e9596dee4a5374add6c512347d379f9153de2e3dceb959151347597d13319fde699)
(br 98
(br 121
(k 7 12 0x4ad131769930c47c5c5d95efb05599e5b4c98615f2b8b8af7dc6c89a562949b6191f0a32b4c92b8bbdc29eb72acbb4c9862ec3b91eab2be2efd2262ecb72ad3211eab2ee2e47d2b61bac3ed264f85b9767d89367a2483a5627ccf3a8cf1fc8a6b4c8d31a657c6c30ccf4c956eb26e95bdd1eb5)
(k 7 12 0x12b939ef1323a959ee9cb0c264b595aec2ec5ace64efb1f6898999587fbed76eb1d62aeab2eceb4c84ca6c4ad568f8b98633caf2edf60ee12ecf2bc9f95a148f92b679134fa6434c4de7295aacea34d3e8f5ac6c30cda15ec313ebb18617d76975ac1c41c8f94ca3a3d6a4193e16f2346c144b591c1c30cca5ac7d7645c28b0c2ecee47ad656fd))
(k 7 9 0x84bcc519e646cf355c7c4ad6e79bdc2653e958d38391b7e875215e6cf1564d93226d4653d1f3ede648c4aa8d1b4b60e41caac7c8bcadfabb12b6791f5d8bb838d3798ab33cbb1fd324ac1a74f4ad1ef32564d52b83aedfab5))))))
(br 98
(br 90
(k 7 11 0x46c8dafc5b91f1f16e46d32fb1ee27e363ac4cc6c97a36f35f861bacab2ee3e46e0e16f27176a3c6d157d97c558d65f8f734ceb46e3a34d3e2dcfd47cbf1458dc1d761ee4ae36bf1d67b8618da3de6950d39ca4648c132f35dcbe2a116c32ecd3938933cc1963e8aaec27d1ed38dbbc34e524e6564ad1f758973bc8f47e364bc3ad43a2cadeecb)
(k 7 10 0x11b35c91a36cb0793dde648dfb4f03caede60bf91aee4e50cbf256cb23e95bcdee1e5458d92b23e939e495c15d69913f9189f9a6fd28a9fbae564ad432de4e1ee939fc559e6568f725c8b54bf43cd4a10f39568f332d52eb32b0c17723798bb061bbcfead0c324d3a4595eb7938f32ee360fe67ce493adccb0cb56c6dd6fb))
(br 101
(k 7 10 0x1feeb16a89c242d5d684a371f24695a3e252b57e851a64fb17e3b92e438c2b58d93916b3b2768fcf45555a23f4b4a94b50d6b2984aec15b432a49eadd321fb1f14b2f8491b0cb1f61897a569a9d4848634ac7e9a677a5ca56af7)
(br 95
(k 7 12 0x12f287232265dc7c44cef518bb4a9135aca45d8fb25f09246978932d47f95abc3ee6a2d49977aede7151923ecc3568849fd760ef5dc249d5188b3ec4192a7787f568ef51aee5f2713f2569d569150b58fcfde6eb0fe256eb5b89a96b2947c5153226a955acade6f71360a9a3d1456cd59e26cb74d63e24f49515357b85b9df454d62b1b)
(br 107
(k 6 10 0x799a695849fa49d9e2569192384bccfb8aabc93884a4c82a765222648de7093ee2ab71f68a893bec5bc8e12759fabb)
(k 7 11 0x1d68d857a0e4e7eaec75a4e4e5358db3cf724e9c8b59ac547e9a63f51551a3611579cfc8ac6d6e57869cbcfd25f1528b1b5d8849e68dadc34c69c6d9e3ce2ab522a48dfa93b0c454286971de5f09798b542636bb4a879891bcc5ac6c2b9263fbee2aaf1299385aabc4ea8c9c9e67f8ab0c44d4645636cf23e7e8a7cbcfb8a89ca86fb938a322ab58daed5aef))))))))
(br 56
(br 168
(br 92
(k 7 11 0x15667cd4639d65184caec2b4fe54bdd96838cf22eeb3dde61769d1265b3ac4793615f4149b1c1bca78fa8e367522e5b9565e85dc5cfb236a78ca141ee75a6656938f71e695c6e822a4971265ba74a71ee8d9d63cceb46cee3ccbb63a64a2c5)
(br 101
(br 76
(k 7 11 0xc78d895126a575c7c4b946758833cd8e15aeb28d4e0c791a0c8fbcc31e468fab52b3fc548d92347c8d9dc5296e35d4f2b23ead75b14236a3146eb2469db1e3e25b3b20f234adfebb0fe24c63a94b75bd1e2567f3acc78f8752ed1d0aaa3cadfef7)
(k 6 9 0x8fbccab2f47fa2e28ceb31e3e931e64995622e8f08f8ba4c8b92e45b0dd68db14699172dcc32f5d623e36a711e1271f106ff1e68f759132a71f4acfe0ea79a4d8ef7))
(br 107
(k 6 12 0x44c49d6efb34c2ae2647ccf49854932fb5bbac33e267d976a307da46bb84c1c28c8ba46958da22eae25cfe51aa62a3142ac95add8a9918b1775bcc26428e3f17759e62bca70934caee56fd)
(br 98
(br 76
(k 7 10 0x3fadc50d1b5696ec718e31e2644c63adc938daac50cfe7ba3614b4bcac95c6dfac31521dd562372b5396e16e5593c7e9135b8c7a19fc3bc7c49b3d5aeb0a56198e4147598e935591b256f711e3bbad6ef30eb3f63e1fb231ff2b46d4e24f433cd1b7d828bf60ebb)
(k 6 8 0xfeeb61ab43cd0752aec7e8fb8da0e3ede6af0eb82875b0c8dbede6b7053bad43618a70af498eb61ab6368388dbec8b9f6c711b7db3c7daac75b0de6a9))
(k 7 10 0xbb83c2420b395bbac4752b1b4eb679771b18646d4e46d9e28d09246fd5d8eb06f1fd8e1471b0ae3f926f357c543a8eb1fc951e7154caec4558e24c89a6226e6e9ab1e364ac7b25743087619271b75b3df6ad)))))
(br 160
(br 98
(br 141
(k 7 11 0xaf3f449987470a9758ab15e9363ce430d1211eab132cb34cc32b69395c3c549864ac935789d1163ba656e47c7755bcc3bcfb4490f31d32bb1f63b85b916638ee993c887a3eeb31e7212f47d2e57a4c8fa1e57b0d52ad)
(br 126
(k 5 7 0x5d9a72f0cb2ed4a116c32ed3323045b0cab1167baed322ac459eecb0ee1fd1657b0d532b)
(k 7 11 0x25644d2b79d145b8bb28b2b6584ccac4cd15e6f729e3b95a2b6562ee5e11f9595a9914a4cbdcd3658a92b45d95665a65e70f21e6b891aed320ba991de8b568d312643c9daed3256b2e5e1969a956a90ad6397655875c8d6e9979c54132f3196f72270f97824d330f065976a54c96ef79583bc3c5d99661bdc3bbae3f39)))
(br 123
(k 7 10 0x1d64be56b713643d56215771b05ba660a26e8af30ea529563fc4f4c7a1a9576295152264a94b3d5b8952649311e415264b0c21949b8abcc2662a52a0c4588f9fca5c3d8624c9b639d5522644c952752124da1572cb)
(br 138
(k 7 11 0x649771b1e61bcaf8dab451851ab63609356c6df6136bd6980ff234c82dc5d1b49abc8d8a322c87a6d12b779828e12b1c6c5b97af310f47d2f799638da6576ef16e2a54634c6995743e26a39792f3adfa12aaf12ab713a3ac7f4daf422d92ad17a48d6e22e933f47f57aa5e6d717a5594e45c97a3ef349889adc5bab48fa1e8da6c9192f43ec62ee37190f32b428e968daee122b4bbb1bbd32cb)
(k 7 12 0x42413b234aed2212cbab8cb979fb0f12b46eca1fb2346c9587eb264629caf8de0cea32d2f1fb2b109a19fb231971b4c90f46d7a1328dbeccb3bde64ac2dcd3658a189579c3ddf2d19650e2f09196fd9eaec4493a758f30a56595aeb9694b2aca5b0ca1aec1d58e8790fa5b2e1231c2dd12a32124caec2652656849aa4ea5db2c3793284ae6371f))))
(br 152
(br 123
(k 6 8 0xd352c5c89b0c4ca9c325e6137458ba123254eb920a1530f61896c3e120a9aba862b48fa9a4c9caae1e519a2a962ecb)
(br 103
(k 6 11 0x11b3ad7aa70f29f8fb30ca78da12ad12a29cab62a641f68d9d48dbcdde236c3569ae3ccd31fa30de6eb14e145871b62aa45163282ae45c863c6ca735d521e70f12e63c6c84a8d5ac9)
(k 7 11 0x69c4c95a46fd18665895295a70f2729fa1eeb12a3cd4a2f5ae30c79bed5a539093cd7226ca72e5921d45ba5432cef96a953230cfb2647da9c4d8c91e6b74a9073f4f3528a54cbbc4261ecb12d424eab99eaec2b4a5047c6eb6ab8b87e90f6596eeb46d4e1e6758fd3ad1669a36a96182accb878a3ce5d7052367e88b96e49aaccb1173198ebb878f35ad47759e532c5)))
(br 83
(k 7 11 0x12b48c48d7669cbccb0d31a7132731597a3e12b49456470909fb0cd3958bd30cc991bf444c9cc7d2f20b2b65bdc89a464e53f8f9393f49fadc5e932cb95bac3a95a17afd28d7609b4ae8a5b0af3a976a315aeb4c8c50cf8a8c324d8aad1458c8a3d14fd13b4263ea3aa9d5523ed931b)
(br 98
(k 7 11 0x152d33cc63867ab4b7758ab08b8db3c938eb8da4d52fb13975875cad270fd9ea8a1d4ab3ce72650fd49e7aa294552c30bb958cb2ee46286c305b957433f98efb938c3256f325e31e3e51656cb7b8c78d9051f67924e919471e6574511fb591b7dce5d699)
(br 101
(k 6 9 0x46c52d4663c24498c727a91a5e959fd331512b4be2a8d93b23f3d23f4384aec4e5864bc97a57454e4256b750cb6256b73fcf532f7)
(k 7 12 0x754ecf3a3a3e31ceb4caec4ae727ea12938a93249d12e49946898db3cf726a4d673152123f58613954b1c8dabcb70b74dbcc27a99798b7272c77dab62a069a369b3a93f46c957989564aa4799867d89b24ca38dab59e1a68acbc4cc6c3ca3246d154cab446d32619272869dc7612955dbbc848eb4c85dc263e49ceb678d348cf324e918f397c249cbee2ad7)))))))
(br 152
(br 48
(br 76
(br 98
(k 7 11 0x3cd86658cb47936a91433cd3ebb21e7ba3632d1b75a9c4bc13653d8e870f65887b2dd622ef73ac26d525dc3de66f15618ef743d963dd1b43d866b94330d76156638ab5fbdd0f415e6a504194e5fd448b5da4e32c65976798785fbccfd7590f3cc65a7ca713e43d4e5faee3723)
(br 123
(k 6 10 0xf31e747050536752ee3626de6930a5958bb8d849a550520aa579afc16a9b2a4a1aa719378b554519095a6e868cae5262ecc32562fde65d96a63a1e9b2a54acb)
(k 7 11 0x44ceb1055cbcccb0c3232cb879d68da9c1e6eb5c87ebaca3172f337846d7e9525a8cae52624d6acf25a8d94a2467f31c26de6eb16a63a3277c6c2fe37272323bc3dafd6afdb1877bcc4d8fe84a1ecb212fd2d90517e65ad45ac8c2d4955ca4c6594e4aa950ebb)))
(br 92
(k 6 9 0x3dc89254499d441d4e3cd3e1a7073cc49b2d521e69312d82aed465d0c7498d346d05678cb3ccbb51849c6d4e3dccf0bb33e373523679a4d568523233cbb1156afd)
(k 7 11 0x18a9f11b43e0ea71262ed6aa31de5d0fd3ccbb4f91b3f54ebd0c58d82e8f643aee0e3bcf7315e618ad310ebb3cdfaa511e1d49f35d46236c53dde614e6798ad30f61467567c6c2fde62549329596f7248d7186a706ba8c75bcd9e7bafccb0d3479e61d68b23d96c52e8cb186a71d679b3c8da564dde665bdc35dd66189f2aca51364f9167565947282baabaf779b15faa9)))
(br 40
(br 100
(k 6 8 0x28c56c3c16eb5448f31deb7212a34aaec6984aaa5e61a68da54895189731c8da8d5acf0bf5b95af7)
(br 76
(br 98
(k 7 11 0x15665c3d2712375a4f5110f6190f7988ba56f375cfc2ecc3a1a5e799963ad2744c3f8e72b5bbdc448933d8b73b89f39c6c3ccde1faeb32c5dbce8e2c6cb3ac1567733dd633cab87bcc799771b49887b2cc71d6bf21e46dd6a723687a4ebb918f325691a3646de65b1d68dcdd6e79)
(k 7 14 0x11321ecb0a5b2e1ef30791dd966bbac2ac91a56c32122567acb879d68da9c35ccb29d0a1513faf475a36878a1c2484d44fe93d943cd1bb2a4c24e5bb2add2a3bcbd5a8894a435cbf93d460abb03cdd651a545dad4de11bb2a54b549b3c4bd7679882bcd7e16a6f16a7f6591b3cc8d9e6bf18e5a8c72d57e4661e2e4fecb499052362ae56415e6bf2562d6a62567f5c90f9eb2d6ef7))
(br 92
(k 6 10 0xb71e665946751e629d465ba24628870c53dd96933a8a327cfa18ab73cca3449745abf493a1e5389516a4a8ea935d89318e1ec9375aa45a8fa1bd2a97678a707549ad5eead)
(br 84
(k 7 12 0xb73ccd712acb18630c931868918695519962556e43d1b56a9c618c3568957996e24c1fd265b8de9565bdc5397e34cfd4492a3bcbf1ae5fa2495798bf236a707527cf35f9ae890f6498de9551824ceac30751e5d6a718651926b507b30c937587b1bd469556b3c256c37e91730de613f1b43c5a87561bf59614e9b1e665a7c87a360ee65ad48da9dd6931d67bb0d5ac5)
(k 7 9 0x3cc850f37798abb0c3628934d8f6b50b54d9a6778b51870f83a9c27c935d89361877b3c46cfd5fa4d6aa31654a96a46d8a9badc30cfb418fb30c33e6a5bad52a18cc5898c3126eb31c8b0b567a8e6e43ceb236632dd4ead)))))
(br 100
(k 5 8 0x254bf0955496a5181d5471b212f318efb56b3c1fca52a5e6f7)
(br 76
(br 98
(k 7 11 0xe627eeb3dcfe3ad0f196f71e71b3baa44acbb7e8bb8d9d61cc35dd67754c640decb31dee8787749c79d453975c1448c931bd0a48c898cb759518da4ceab518e6b86b799230cf4d957130fe87b2c43d96bb08a45c3b9370f37bccb632cbf26cbb10f6582f9ede6a509b7989b7590f659bc3cceb4a9de1363bc3d9693b188dc4ccb12356baca8a367b86f15cee67bce6e79)
(k 7 12 0x49d0f3ac939d687d950512746ea23ec7eb5c18f2f4d9093fb2c7ea4e1fcc71d6a241652bf3bec625e7583ccf61ecb2127e92993afc2d5124abbcb6bb17e42a8a07551afc4aab475ad4de23651afcad0bf3aad526cf1d65b92b7e8a5254758d8546567f0ea797986f2868c8b52b66e931864d952a5256a990f9eadd96f7))
(k 7 12 0x2d45a94a33d46bf19e5db5c5d99ead0a52b62e459865ab145e96a3cd4a2d5461766197c951f68356d8c4149f106899f6cf30d5a5a8853f4b55e8fd3cc79bdc79b154a5b15a1e6a57b8b52b59e2dc568f35ba2cc30935696eb562cdc2dcfd2b4f332dee23cfd0f2cb0963f4def31e61969f1a665a4e2e3acd33cd163cd865d628fd20a1e68b30d8a20aad3e9759ea9)))))
(br 160
(br 48
(br 126
(k 7 11 0x32cef24c35dd63ad0f46d964ad1b61a9c958f39b8951e73765bdc46d7e46d4e3cdee25691a36bf5da643dcbb5f8bb28c7d53b246991746d7625e95aedae0a3419aeeb0b54caec28ceb46e2a255ee2d4955dbcd7e89246528ab156f31167b89f8db2cc35485dcbc52c6c61976538bb30d4a106bb2c6c37fcac29dd6618bf20ca75dc8d32c5)
(br 76
(br 141
(k 7 10 0xbb12a5489f12abb8cafc43e3e7b95146576cb12613e799bc3aa4dee10e37d0d7628af72761bec6bb8cae4225e68f976ef1526198e5f94e32d3e43cc75d90f4ac63aed4a2fd0f17ef308522d969f136539455faee46c5)
(br 121
(k 7 10 0x5d8bf7bd0c498bf7baa44a889a6f5150cfe6ba245d905514979bc3ba4deeb921e8f92f43d76161b1c8c9302dc8d5e898abbc4591e4d9725d8eb2ec2edee26e1f2f378c708f639365d8a95fbac5dc3e46c5)
(k 6 11 0x11543cfb17e3dd095ca3214ef7629debb2125d858e5b4330ca1bbd198792b1870f2edee18e87c243be5a3be12bb28620a58e8f434da32f75c822e4695bac465234aec70f10f8f94358e5e95bdd8acb)))
(k 7 13 0x17e62a7cc9089b5e2a29c9f2ecc98da8c22a89255369a81fc9d8992b15135326264abdd5211354c55ae2a49505198ea923691abcb58aa25de27c46e462eaa58af312b3cdee4550946cb6cb0bb5289f09f629debb8d8bb35c578bb4fb15e635d0f2ec1069b49956cb0f747e1e5dc6c3bc57a6d264d49355bcd7285)))
(br 76
(br 98
(k 7 11 0x1772f0ba20c8963bcc48d2b54576fd1e64bcf39f8f34e8bb1aeab15acb1dca19e648ec69b197193cc3c43cf24ac77a18d71ddfa0fea931c26e461fc41afe57692e44fe568f9dde6eb1963ce3e196ff169a186b20c7f1cde6b79585ba0ca1aecf397bdc30cee18c6b1cc399e6619de8e13e731e6791d6399dd6e1dc3c8ef0f3cc3caed2618e75936791370f136f31f65faec358f639a7e471b)
(br 93
(k 7 11 0x3acb51065399658ddf150835f9056b87d93e85538852d44e65a2d6125b77a244ad1f46eca4bd1b237510631ae1343464fd9183ecf25b5b9fe9505a9bc9321323a191f21f237989b06d4dbdd0997877a2636b9)
(k 7 11 0x65a5f0f1ae799fa30c77bcc4aec653b2e1e2fc79ae444d6ed775ca432d3e6b943126cb13af3879d624c9d1367796e898dc7c14645adc63839a256e9b236a77789f11228d263fbcd7e11987a55960b731e6e8b1135ba744b913459d6931d6a756c548990623695d1c930891fc8395adde62dd3d4645bbcc50d2b5ba0d9613f1b0fe25506cb0e628b2b5bbcd72f7)))
(br 92
(k 5 7 0x16e9d4b44994e5d8b7136f34ec3c224b72ac8724e3f1b)
(br 68
(br 98
(k 5 7 0x9f0c327d0af316a2ed3efd17631d3e1e6eb0ef1b61ab43cceb3ecc34e91b3ae6eb7)
(k 7 11 0xa71ae5f976fd1525a97625c9f6b8a90f7549ecfd5fbcc1e6c3779ae16379c544bd2379c244fc6c49bf57ea323646d0a4ad1b7e85f889a8c8ab4d0f3adaf5f4e851c6cd33cc9f9a663a0c519156991575b5e6eb7176638c331cb628d1b3ac8fb1e6e1d6b7236c32b863bcc53bac4dca775adc7598e3bd463bd16c3af87db1c5dbf45dc3c61bad06ad))
(k 7 11 0x3cc9335c7b8eb3cd1b3ddfabf2724e56ea70fd418757b89722d4e20d3749b2c29c93519965b893196f77ea543bcba13f1b6589326c4ad867b1267b89f8db2dfac508b5b88b18e75a0d863cccb30d8a43c419865bbac2468761c6d4e196971138aa8c799970f043c54da1d4c362c6c46e2a4fd1b628758fbad26ad)))))
(br 76
(br 101
(k 6 9 0x919e695d5cc72ae6384ee3e919fd7709256799265392b1372d5d9374ad8aeb0595391d4ac63a7d8a58c95a1d771b26e2e5064ee3a3fc9da871f5d91717b1f7988dc7c5cafcb5bfe56f7)
(br 121
(k 6 10 0x919ec8720c5da6c318de7f1fa41489ad4a53fa2426c52afdd6d7082a967614b1b9ba5608f5ab1c75afcbb91b142ecc73ad8a47d234ac91a56eb1373da571b12695bdd6ab9)
(k 7 11 0x5c9af3b8fbac30dd62e42e526bf0a73dbfd772b0b929d7e314a7618830a355e32a71364194eb914e2d572bf5dc8c619760ff958a71065aae646bb7ec1c628bf9588994e2a495a6d2abf18e6188b4ad7e5592353b1424d6a969478cae4ea3aca309b28d7e6f48d3e27c44927ab8f64aafc2fc9b3792b498bf91ae48ca562fd3f91a9d771b)))
(br 92
(k 6 8 0x750ea5da8c28e37070933ab2c4d91e499124ebcc848b57ba0e34c49936f77985dcb5191355589598d26b58da1427d8a5a8bd23c5591b45d265ea8d2a2ac55c642ade65dad50afd)
(k 7 10 0x17e629af61069a7d8a6ba3c28e1228e3707027627615f85d62bccb0b2c8e8bf4f829cba5dafd461764fb150a1a6619770916a51c6e0e2d42eb0c9f2940fe7b14aa38986914644d4a7f2eafc7590ad779852aec5391e5d81fe6ea57984dde6a551afc5e91717a52ced2b5db5dfa89))))))))))
(br 132
(br 88
(br 101
(br 131
(k 7 11 0x22c2b5de4f9351fe53ab43fa7cd7a58a92467f3beaea310628c4a5fe8b0fe9b569ae1234d9fde6d31364eca5cbd162469dbfc5be92a5cbd0e4ecb1a972f3b8a34f8a5cbc3193e799594a477946c73b2c658d6fa8a97233faec159519e73b4d67a0ee77cee530f)
(br 82
(k 7 12 0x1264788f8c9363dcef0f09e7789dc3cf73ba0c4d98e0839dd6cef1ee20eb72f3baec23d3624cbb25af73bbcc5198e24c778ea8f8783b98e875d91934cef4f8a921e7b9dc9f3bd061367721c9ea7c8f799942768b4191731d761fb1926c43b4d3e4f5e6a10ee4f89f5183ba8c9f429263bc1473b3ce1e7b9dc4eda64ed469f418790fc7e9df172c6454f79b9d497bcd16116f72ec79b1c918efada8d0ead)
(br 138
(k 7 11 0x1de871524dd27779fc77a0c2ecf33885d9c6b29acf4116ff3bc9f51891a0d8f190f32ae51c6dde9b1de7b8d727c1e4754593ead9388f26c8d9e73d5a84593f3b15b4b08fadac61bc8f1fe96ef5189323c549de93a0c41c644ed063fcef458a8c4c89c9cfead6390c3dcc73bd0626dae4f9231372f798aa893b19e7410d331ede8b9d41ff7b1de7fd5d165198f3505bb1cd3a08ff8cb555a6d)
(k 6 7 0x879e63ad943f53e6b87f29c9387cd43ccad3f8f39791926c4d94352d267787bdc438fe3fc5198f1f8c91f4d84db4cc743cdb23))))
(br 107
(br 121
(br 105
(k 4 7 0x8ac6c1de38d2e2b1715b4dcbc3f92e4f93723)
(k 7 12 0x13f0812469f51d2cfb12656c4567efb0b544c6d4611738c54a3a530755aa427c5b519f61f4770a2898dadc2634127e98d1c8db3c45e3646e5f15044c542d89665a5ca546ef24606367c8c18d9f2f3bc2b86b77894c1d1748cfe2b2653252367cfd4645c16c6315eb72f19e33e7f2357a064fc3a96b5b2ae1c4ef9f96d3be5f1511e56d5f471739f8d59788aaaa9298c77a3b3e369b))
(br 125
(k 7 10 0x26c9301c59e9b8d9cc4d93249abc9392748daa33e4a48e0e7f25e264b2a160e92c844b8975d9074bd234dad47f89fc6c49e623be7f2f1fe97c1e7a49c8da242253255cfc4fdaa92a5f3112f494c64cc8c3283326463279ff07a390748c3892e41d39355128120e2be55cfe7223ca714e896aaa44d63692bbe2aa3)
(k 7 10 0xa32dcbd115496971315b297159c91548e4a2ecab0a38abbd5a5ba0ed30972d57647c8bcc425e829ad6caca2e13c3ed5c5a8daa79ab3cac887a08cf21e6a0bb594d62f1551853a14a0a6b5b09721d471569c6c949235d93f147234d891a8c51aec55e7e4a4a391a6daa34c3552991a6c9494f91aee0e2ec8aa6a41e8e91a6c1460e21c9ba7f4151e2a2ae9fc5431937479189fa8e0e2649aeaf3567a8e3703)))
(br 92
(br 106
(k 7 11 0x4faac799f6a334c46d467d8833eca7559033cd373f1f613653d6da61fc7727d768923e27251c7da625e9b799f69713622e79a5c40cea8b8af79a6d0234d7a23ea326c4daed3f23079abd361e61b4909fe074755855a5c649e69b6982e8c69712e770a61e5369f5dc1c7d847c0c81a7d5620e9f5d85ebec288f2f34d89707779a6da6cf)
(br 66
(k 7 10 0x2f506fb0ad818752b6367da8c29e1e3ee7e4b90346cfd678fb1355968f0383aac4ed0624c971de83a8d5a29ca3146539271b20eab87b4c779565b84bbbd076999ef30cf7da0e1a7073b8cf0a624341319073ba5ddebb)
(br 58
(k 7 11 0x79aac9b192a309b28e067d9e73f16e2dd365d9a60d394d6ca396f657987d8a33f2367d9e64d4f369d6d46890c77da5e176fb8d8b734c4f89fb2a6de7231f6698bb26a9b9784cd944d89b6991f358d84bd234dd95e6cf2629684d9565d9a64b547892e8699767f192a33893226c81aacbb07f4db4c969921fd563fd7669a8e6b07)
(k 7 10 0x33d36559a65dc1c2b71b4ba46237472ee0e3ec7dd6c69c1e72a31f65d9a6fd17610ea33692e34d9ead1e63ecf32eeaa64907246679a61a66d17669b3d3626c41b4e0ea103b93ebb34e0e2749f26c8f67b248b25))))
(br 119
(br 86
(br 138
(k 6 9 0x6194e5ba2c4a64a978d38392f27ea5ca5e67f20633de7570fb46e325565244d2f3cd1ba0897bccfb11e23d9e5390f1baca8caaa067d88b2b2a38d845ca5e6c7)
(k 7 12 0x4588751b1c459f6c3031d865d87569cd6b6890ea2ecd38f8f334e5245cd34a66a9724e30cd32ee5e21e36798d32ee2e50d3b0bb4fe4af3a38d31a69b22ebb8fa9426da6296b222ed39a845b0cbba3840d16c3136d32ee530713625c3fa6da646c979f6798a38da949dc96b234c9b0cabb948c328c51a9d570fd55e7616c9f25caba6ca38db4e6acf))
(br 77
(br 121
(k 7 11 0x649d49fa0eb50ee7ea94989312ab079093f92d1c32450a94594e26590827a9dd95927525ea58d93f51e4acf2268da8e8b9470b65093f4f4e3591a65dd065f151a63a883d549fc94ca53caba07474fe2b29)
(k 7 11 0x1151f64d49aa531589a8c3ed461d6061f6a30838ab4e72648b52dc45606a35dcbc8790f949039fa2a34ca367c9433ca3698cf7dbf4698bb17715243471932981c1c899a615b5562b412e6a4ab7355188b2bcd34f95b47e1e0e269a5d0733d9227e979039dadc2d60649a642052e3ba8d771b))
(br 80
(k 7 10 0x67a2c678cf64bec20e8327d0ad320e7d916c308abed06a3077458892958e57845d9445cec519174767941494a0cc456438d05172f8a8639a652d466b22a42a2e52f319e1c5fa1134310631cbd1b4c8771fc970de4b8ff15236cf5184992e3f994214c635a245965ea3885949dde61fc3cd3e4b9033cd433f9466b276830f3a3885949de0ebb)
(k 6 8 0x14b43c4d59e56c4b87c6c4193e64c0c14689a5b0c24d3e0e33b19e1c67b1b7e91b22e0e21f1b51b4c61844d1d4640d0633d92fb))))
(br 125
(br 86
(br 99
(k 6 10 0x459062827514641b55124d4d54b8a325c899e68b23d4b471069abdcaa9516a8a8b54f311f1ba083f91f23ac91335447c6e6b150839d9193f64608f8dc566acf)
(k 7 12 0x33cf716e8b1164bd235d845c952f7b91557d631aa92d746ad460625d15106bb0eec32de4e4bcf327e8925e79a94479275b9e71516e2ede72312f48d770725ecfbd9fc4585d99f354949e46c2965ebba091b22d4efd159504a0a9497a3649d1b41c9e7f86d53cd67a18cf30ee1fde641cc6c327e8392eab08931a9e8e1fc5594e6d22e2aa3))
(br 83
(k 6 11 0x2366325f1330c4ee2aa327e0714598c449ccc38d92f16b07819314552341d3f51d1c3f4578fe7ea430728e7e2dcfd7b851c1e06831aa5194a2324c53f9ea8cb7354da40caf15236a8e0e23d9ec9)
(k 7 10 0x3f9470718e52bf415f073f8a57e935455464558f3904baf546454b54953216a9920ecf38aec4554607f8aa8cda18e8f52863a3d9ec915e2958e2ec8f045c9642cf116af4d8a57e8b52b22ecee63995411074ee4a91c54fef3)))
(k 7 12 0x11b0c621c7f22e46bb0a78db0c2a2bb3f838aeca30a5aca5292c3d361fd0f5bbcc30c8b3689b25a5465229c25943579aaacb1923a8aecfe22a5387f33eaf3551c0c4a46f4d87f28c83153524aca4619ea98fe2e713f8de9b408a1236a31fe970cf43e6a94a6cee45d234bc55bfc0794d9fcff9bca516d3))))))
(br 80
(br 100
(br 138
(k 7 12 0xf340cc31063fb4c33c992b60640e4a1599da6b03838a38d8a924a9b1fde6bf11e6788b5f95e49507176f33f89fd6d4757d5926af311b2b66b072b32515246e6b39519592b31b26af30e24d8cf4390633d1e3fce58efb)
(br 148
(k 7 11 0x33d0701eddef3177079c9077e840ddf57126d30819a67f779ec6189328c9b679a65556cd428cc334c9b2ee0e22c53abc5fa8d032067f34c1fdde1fd7ebb3d83dcd50334c698f35dbbd9f251321de699ee4a176ef176bf798c334c4caee0e95)
(br 78
(k 6 9 0x8fa8c5d9ec3bde6971f68f8a31de7b5dc1c568f33ec20c9bab8f6ad9a8a31fc8b3ed2728f35236819165dbbe4acf)
(k 7 11 0x7b41c4ca9483a4a2ed4b1f0994754a5864a0d356d6e6acf18669891bf47e9df07146bd1f61dea530a642557e485def35d8fd3cdee2262ecd38dbbc8388f22d358d847b1c7f92bec9fa76988d31164fd3b3fbbe4a2ae3d9c66af367d9433d5a41ccf328c334cbb3ec5dc6cf3186698991c577074a85d8febf1ee579763f5162ed273fbed4b3d))))
(br 82
(br 93
(k 7 11 0x1f679d244ca541fe5eef09f358de3db2c265de22cef658ad41c77bccfe3bc3f9f64bd1b77a6477bcc39b2d8e24741117a4907357ed8c4b92a3b98e0fd9ebec798f3b2bbd864bc4a98ecb7b9c43be8ea8a3e1df470ff65d451fc9879bbd8721)
(k 7 10 0x83c0d1b8ebec4fb2c5591b6191b2b5a61a663a4d971f20e658cb4f845a4c31df6819a67f56897a6a9313118f2f4d5de565355f9fde7150ad3fa0e20e56b4d031a71b77897c0c25cc74dc6c57a0c3f98ead7d8bf1f63ecff351169b34c638fe4591234c7f31eca4d62aef79b3c7e9135692544c8ecdde64bc8308397a4a1fe6a8ea2aad7d8619a71d20c4598ead18e08f2fcd7179e91d30bcd96f7))
(br 94
(br 101
(k 6 10 0x4944fa1ea71e687bdc22c831fea248cf623f510cb3d1025aa6a91ca49d4b93d1639dd655b52e0ebb07f4f87b1fc9d0de1f5463fd8d760971be5ebb2744d65e919fde715)
(k 7 12 0x20d9f0334c7bbf47e8a722469b3d3e1fcc70fb1dec344ad44e91222c7f67c963a30c44b4e1e8f0bf29ccf819f620d0f61a6424b074553a0c383a471d43d4e2268ebbd9ea30ee3789b18cfd4b87ed8c4a96b214c82d515b1a648aa5259515b1867a047b4ea8ddebb125379de7b84953abf037aec4d9fec64d53aef8a8ef1f62b32f77c54519a628ea37789dbbcff251f677a6e4ecd59ef3))
(br 76
(br 142
(k 7 10 0xf72ec918fb3bd26cf0bb8391226d272768dbbd9e5510330cef538f37b87d9fc9b17e61bbd9e1de32c9f3bcff631df215da1449879afcf62325faee4630c538ef3d9febb83a543fe0e679033cc3fa0ecb948fb4953719e8fbbd12b5)
(k 7 11 0x29c8fbdc3ce4232e46484799fcfd3becabb14e7b8b29ed76951de658f37b854646bf32c8fbbd76b508d9e6fb32d3632c9ca36fb8c8ad236bb26297bcddf1519e5d90319ef31365960ebb5c892c0d1310750e06bb26e898bba18bb48dfa09f9fd465ddb536f35f8f720e25d157b88b31de67f1ee9b65851a431309333d5b0332c146bf4990322d9ef312e678f68a89590aeddf29))
(br 64
(br 148
(k 7 12 0x2acc32ec67a6c6199f3719e5da0c499075d9070854d88569bcd9eb919e15a931469d146cf618f32743f5074a90b215dbbc8380cf559fe4b0319e4ec4c81bbd5a4bd251df075d8af09b4e92667a8c5ecab9363d9df3b67913495567f1253f89d485debb79afc3dcbb1fcf68381956a932ed2ecb)
(k 7 12 0x139051b0dde5fbcc3f91b3cd26ad15a2b43da2af35f8bf2b49765bdc65a2e58c9d455e641d5632dee3ec79bbd86bb05d9f6ad978ef40cfb9285abecef8d820eae8ac0c56b4e0e237570818ff512764a5449d8d9ecd3083aedde5f95b1579b3c698f30f35f9de7b0fb32cef79a5c9098622e7f0b93fd0cd30afa1b0e7a12ec34ec1c4955b799de895d8cb09d5f92e44bcdef1d))
(k 6 7 0xf332c8d9f64a59616acb2fde6930f7798a783aac8d8ef7984ecfe49cef51afe4a17e7d9ec7da4d6acf))))))
(br 100
(br 144
(br 103
(k 6 8 0x4caec5e8fb12557bcd36d71f651932a713a4c83f47e99506a352afc2764a03bbcd376512f4eeca4ec949ead532b9)
(k 7 11 0x20691adc6b97ef32070727e930bf619a71f236698b71f7070a50e6958da64fd9e8b725e993f451d4381c1cd594a9c41cb529452a641d43da9532a71e6928811d5255b83aa95074ca55de24a9d1aa1463f98c73838f33da54328ef30a957e12abf3bc6aa5c94a961ab691e765a3c1d72bb))
(br 152
(br 123
(k 5 7 0x11530cc733c5b9aa97a9c7d976699e612ed36aae45b9aa1fcb72a5e6bf)
(br 103
(k 6 9 0x1130b547b4c0cabf51894bbd3223693252a356c0c978a52a4ad3f8bb5a8991154dab58efb1ae13232a8d7e55d0f1d572163a3ab68aaaf3534d5af3)
(br 93
(k 6 9 0x35441d2a529c441cfe991e61fdf60ee3f93f4783ae44a94a12a529fc94a2ac74c89907b4092732a5546bf14a4a8a3a6c51d3bb2a54e2252955b897295e60f652d944a94a5acf492ca532ef)
(k 7 10 0x2fd5b0316e5f8bf2dcd35689b5cbcc698a31275b98e7f7d8951f6ad0ad45de62b479aa5f67f6b8a318e51bcc20546fb0b728e9612b3b52de6107a3a55f67f5fc54698a326422c5aa6d6e255463bd33298190316a6aa2c8a9fc8aa8df630c83b4c8dbec1fd3f7dc54e2a7))))
(br 160
(k 7 11 0x11f3dcbb2527b48c6ba5c499767b8f335d2f610977b8f33547b5dae447d5a5c8bf3bc5c9ab293dcf62e4569fa6aa9cbb91846cf34d8f39a91b3cda60a38daaea720e32ad8a8a71fabf22a1fcd322d4ead5298469a3625ed346d4a186295a6ef8f8ef1e612af377a5c3f5dea55d83ba944bae5ee2bcc70a38da9c54879a6d6a26c9320679a2c53926519ec9756b5e2a71)
(br 64
(br 176
(k 6 10 0x5dafc40cf36b90349877afd767b9ec0635fa55461fc952fd77071e66988d9e6955d9ae9704ec9492af43ce7a94ad5ae4a4751deb515e3ed033f947255685d8fe51c957ecf)
(k 7 13 0xbf2b45ca4c252958389b25ca7841a647128c7ba3c1d721ec28e8f075faecf720669857cd5f61465ba547117a9b2721e67f20679a4e6aad6b93b3549aab4ab8bb518f34dcfe595fc541c49b2f479946b56b9251e692a657e136519a737136519a73b1f669ce4419264d8819151510638d5d4669cd55a4e45d8ab91537251574d8972268da6c81a269f3d84db4d1e11557136d356cd572cf))
(k 6 10 0x12e5193b69883c751f27e3bd4a83c6e7aa7053a644c90746cf34da9446cf341e7a9577aec29d4af727615b3b8e85395b3b14b3f928539d6721171b2b4528a75abbe7acf)))))
(br 92
(br 106
(br 103
(k 7 12 0x46cfd4d89b69cec4b9033cd3e46d37351767d8559b5571ae7da0e7f818fd2a5e614f3b127376983cd36a920626afd2d636773892340c2ee46fb13b16b358d89b15e8391bcc4b91748d36d340d44559235d85dd4c7e96b3f7d84ba6c3dd3f25d3651798f32f4a912e3f5368169cc46989924e0641cbf12e69a6de721)
(br 123
(k 6 9 0x3ec819e69b282ab1a61fa2056abba88d31a6bba0a2493a3a23acb34d023ecd3196f3a0a5c2dd362adf679845d36812dd962dda63ecf334d2e3ccfb2ec409265bb4d1331)
(br 93
(k 7 12 0x10a499ec4c5415194e890e241de69720e1fc8727e2ad2e91946821233ce8e519885f9ec9790a5481a468f879a24a19e72320e29d1f41d1261a89233cca3c1e62186429f1074d9079d8d741cbf16d484a1d06465b60e9b4c84492e9b79a3e0febf1fa518fe9b1236b97e7b16b50c4d9f6513f84192347cb741123b18877d9454617e3b9556a8922e919fe7d89b79a5c50d23b4897909fa25c9f5ac1ea281)
(k 4 6 0x8925de681a4c24d566592341da71f))))
(br 94
(k 6 8 0x24683c0ccb1131f03c9eca33089928ca2a71e6698814bbdc639fa4951b3ed361023a90a9b6989f23c9b215251021513da7c9b28cd5e6cf)
(br 76
(br 160
(k 7 11 0x2ec8fcfc50d772328624cf640cf346d1f1f68d9e646ddebb44844adc8f9769b50e476511b3ce7e2064620cd71debb3ceca8512f8187b7991b48e3e27cf37b92f46c51ddef3051779ec79a87235da5479a3e32cf37b85fd0c63a469b0f344bbd76b5)
(br 148
(k 7 13 0xa192a5128683cb481996206bba18bb33de75524a4a867c0eaa20679a6c4b99eab32c2fd07a1aec2ee464b99f55408f7137031e6c70935190332cfe3f5075da54a3511033cd3612ef355996254755d8bb1ae2dde72528cc455de6a792f41e5a50cf3aac8450e067999620ecb3cea20ea6bc0ccb0eabb98883c0ccb28640d4383aec4dbce42b5)
(k 6 10 0xb50f729d3633d232d883a54fe2474341c718c87b8839fd7695288bb1ee5d9fc50d76715ad44236cfaa92a5453d17e49b3d6b21)))
(br 64
(br 148
(k 7 11 0xf323d564bbdc5f87f2560e3cd074baec147252b6066989b2ec23cefada8caf2d5e634d1315b03152145464797e2d55ef33d877bcc2d4eecb4ba4c2aead8184296afd093428935aab5a62727ea6c272794d915251264da144bad5e6cf)
(k 7 11 0xd350481a3683a760e30755931505e7472366585fad5e645d237e85128cfd1a6b583d448d86d43cb579855c0c4da36f3ab91313e5693d5ac0c4d91346d3e4f4454b91b3c96af33d9073cc4792345d36fd1260ea794dab5a6cf05196a79a24214b579a5c659e69f07f1c4d383aad7626c79a2479a5def1d))
(k 6 8 0x12341c4996a71126512367991b1eef39fa474148434e0e214718d84d945e63ce42cf121798ad3cd120a2f398881c1d562ea9c9456f29)))))
(br 76
(br 160
(br 138
(br 119
(k 7 10 0x3ec63844936832b45acb629ec638aee072f32c51851a253e0bf2bcb65aa4d5a0e6639467158d771b0bb4d87f5f91b4bc411265d96f314a95a2d74b176ad8a3a5cbd1b1865dd8c874485dc5d1346c5a95e5b92f16b1b5d9cce2f3)
(k 7 9 0x1771b0af368a73f8611e68d9c58ead13e3ed5a5d881ab4bb9789f1638caee3620c950fe2ac639fd3b1379afc419e6568569c6a217679a544f95a5d9e64110647d2f5d863bfd5a799c56e31cfb3de32cb))
(br 123
(k 6 8 0x11d22644d063f5762553712a6acc5e6bf1e616a9b4661e1d50f3541d67a3bad52e43c4da32bb21e6396a1dd0650c9b254c75d9c54acb)
(br 93
(br 119
(k 6 10 0x1d44a5469ea54908b6484519c49796cea14e5bcbc4996ef346d2a3cd1f4f437d6d6a890892b40c649c6e3eb29c4ea2b4895aa5c3a92f46cc25692f46c47e5e8dc851231cb1a068d93c97b0ce2a5)
(k 7 10 0x11b10620c83230fd4f96a28c616aa24a5044bcc26d4351c8cc63cc44c8c3fa94c29524627f1b81b5c9192f17e4dc8de6cb1aa14e43c643fa6cbf4a8fd1c4cb29cad4b87eb5ca714e8510631ce253b549785b93cbf2867f2875191a551215a2fc50cfd919fd2a1233fa54c738d1d4afb))
(k 7 10 0x3ecc3077a4d5e61c6c186659c4ea9711bb2cc46199640d06186af43c7e9df1b40d5aa51961def30ef65a5c818d579cc5261ab3153835606833cc2dde6d70b779bbd132919630c35d471b0ad8db2ddf1f))))
(br 144
(k 7 12 0x41d2a1437dc1d1b28c7450c355ae5fcfe461febf9d879a363bc5ad0e0f1d9e88326c81a32a70b583c7491b5c3bde6bfa3aec83c7c6397611b8ebed4e2d43bd6b1d09b7989b91b55ae13641bccbb1e68dc74818fdb2b547997640cf35e83ba9477ad63a895fb3c619e641ca71e683a557612a40daa83031a5646bb1deaa8bb4a83daeccf6a85d98e895abcd7e20f03296f36b8ef2c279c8c91c1d9729)
(br 152
(br 148
(k 7 10 0x8b26c7b9153dcfecb18626e0665a9c818d72fde61fd96ab1ae2557e49d43659debb1e65385fbccd755877c54953557632d6e512065f8cb879ae2fc3dc7f5faac3dd2a8aadde632cef12641e8e9196e955d915569e46b996b5)
(k 7 9 0xbf0ef799fc818fe51a1e28f031fca38aa9c46de628d0f5389f146f35f9252d5aecf0891de5ba3a2a35c97b2c9da5e5198e4ec24e51b4cbcb6efb2aec568cb2fde617ef30b59f92363bed9e1510c7b2d1e46fb1f64d9962a27f3f57ef35d845de6bf0931e8a5288932ed0f5ab2deed5))
(br 168
(br 56
(k 6 9 0x79b2c2ec33e46fb56891b3cbb6b87bcdc7b863bfd773b65b5419e6d1fdf617667bed6a0af369233f946fb5382ee0679cfdae3dc91bfc3f9471f1fe7bad5971d)
(br 64
(k 7 12 0x26d9e5d9e45d8bb475f6b511b3ce2a46d033cd9e224da1378192a8913a5951812b2947606ad206bb0bb91a6e4a62644c9fa6e8992bccfe44cfb19e1fcb21fd12f324a4aaed6abf0f3137039481fd5ad56789fa4b0348c4aa8c8dbf5761f64a5e689b3c5691248d2abb5ab5c28e3e28c1473b83895919fc5692ab55d85aa95eecb)
(k 7 11 0x65c74d517e57d5c839e6658cb8e8bf2ecad6a9fcfd0f31ef1317e41d3703948fb32e4e2fc3fab42fcfe16d36af0bda1aee476913e6b9235d84f929799295dafc5db5d12510bb91a0e0febb529154748387f8a99e176659fcc791b5463a955a791072869db2e3a35c81ab4a732c9f8cb9daedab19)))
(br 176
(br 56
(k 7 9 0x32c3f98ead18e77aec4bd960bb8acbd1b77bcc2d48ab1d5a246bb112b56b8f725f1565b54779962ed2327b6912353976511f6798cf818955d9e4fe29cbb1278fc654633c659de32dee679d4a191f6b87faeccf77a256b1d)
(br 90
(k 5 8 0xcb22a94afc197293d99ead035cfe7b41e523bcbb8aa541557e6b9590b68fc75de89)
(br 81
(k 6 9 0x475295da548f99e8a90745652bf2525db2c94b5c1e6bf35c659debb94da46787f5d8bb27ef394894bcc94aed2a136246ff938a525ddebb658cf27c4be2a94bcc779aa94aed7f2d)
(k 7 11 0x6b87325caf77bcc9b32c2523ccbb97c544d952cf5f8bb04dcbd4af7658971763cd032ee531517656b3dde5b0d592a264a881a26ad2ec495ee4767a8a85da5652f35f8ad44c5da55ae19f03094c555ef312f7985b56b0c25aa54492f41c97bcd2a2951556aedde246bb3dd967f))))
(k 7 12 0x12d4952324a1c65b0712544a0eef35c8da4e91afc6b97e24f47276bd77b3c8e8798f32ec83a1cb52524acf5f84d8e2a565bdc0fb44daa839e72d26eb713b92a37275f879d2d474dd3977c5428a0e6786b97ebb25c43943b1c1c5f857bccbb77c546b8f35f8f340c9daeddecf2c82ecf35aafcd70a389a06799692872d5dbbd1329))))))
(br 106
(k 7 11 0x11d3dc1c4935ab3c33de629ccf6989324e7f0833fb1c9883aa0d8ef71314998ecf7dab481a3e12626cfe51bcc459262254628d3703146498a3538812dcfefb8a848448ce2af4d88b2429b8e29b8dbcd03046ce28b5abed9ed7131498938f89f35cf3126ad0a0cecfe499ae799c62a204710c2a50717995156c5479871878b556cc5eecb)
(br 82
(k 6 9 0xfd638713ce2a474f367a6c27d1db09e619ef37eafc63a3e273411c4389e715498951fa8311e79a3a612053118e56c3bcc61e4d5e68e9c5eecb)
(br 94
(k 7 11 0x33c41e8e44d1b9c83fd05e71514628d8628cfd475f6a70a34fa3a7e8c72744c52f48ec27f22af711e4d87d51b3de6bf0bf26cfe2429b6783f881a2d9e81478892d444c556ed710725d4e2d5ee35cf34e62acb)
(br 142
(k 6 9 0x16ef320ecb079d6dde65a4c4985ac1d6e2b45119641d8641d6e713aa9c65c7c7d9e643c61ad596f70d73896a08b28d4e28cf36b9c438ab4eacf)
(k 7 12 0xa096ad70935aab45f816a718795b3165bdc1fa8923c51956715a97e276ada36899f6b556b3c1ff073f452d4e4da8d8630ca3c0cf33f455606a75b812a44d84fda5addae31d0730d5a4552309356a46839844f47726ca28395b31658146cf32afc26c8b4497e2acb5478b551877a26892ad6ed70cacb09b679133bd073a90320c98ac3131e652e0652e2658682ef8a8cf41c4999f135a90765ab50329))))))))))
(br 106
(br 100
(br 125
(br 123
(k 6 9 0x1fc0b63fcc4ea9326222b3b44d4e8b11607f9ca0d5ac70894392f53aec52a222dc18d2629ca5c4d176931e62bf)
(k 7 12 0x8b0b5459232fd3f51c6c6388b1ae45a8e4e22d3f818a30ef45adcc78dac44fe722fc2fe62b724c508bf98a8e4f0b11681898afe4e27ea707ed0511a3afe36bb23613549afe0617f3f0815fc6d46204a75d85a8feb70569fd462a4911c449ab4895bb5c8d898c6ca39fa9c4c55a14e894884994ea3093a494efd1fd42bf4588317641bcc98942a308726d7f1b14111358ce55a0c21a672b11e67f50a2d8f15))
(br 119
(br 133
(k 6 9 0x27e8b0a1458991d536c70a79d439a660e133434fd2657483c95e6af091a9a4626d2118f317988ca4298a6498bcd271b12d4c93b48e424fe5303)
(k 7 10 0x15e8fc6c485364585ba2c9394c0c5f95e8f91b12945b1c4588dcf536af58bcc46c97569231fa2d9231e56b1b07d1fe47214d91748d0f2469dc84388fa3a830a72b544c6d4e40c45845bf483c8536b120e4edfa87a9e521133b46c8da2e972764ee36a723629cb57e8a590a6e3ed3))
(br 107
(k 7 10 0xa708b8ac4c2055e4a49949c2c276b54d89b045ade56939483d9366f136b5252908712b44dd6e51a26828b8a84ca4c5f95e9b85c0c2bdfa8f845936ad08951936b51174d88b49aa62a2fc9c84da648b90abe1642c81a3657a6d62f3)
(br 95
(br 121
(k 6 8 0x454bb3dc8a9177b9767f23e2bc44a8e2a242b9242955da6c23e5dd8e4228682fd08aa8c7f5087ba44c71fc8ba9e8da8e6241d3112a3fcfd5d08157c96430b)
(k 7 10 0x8a87590c2c91a2a8592393aec8a89fa8cc71464fd4e4c9428b8589f224a508b90a648a916915dbf42453257445d3e52122a726299294955dbdc568a31419fa0e995d8909d45ba7f292522964299858b7295ee117211421428b90c945d9362b51626e5e2a69b8d8ad5b8990931fd128b51d062b03))
(br 92
(br 93
(k 6 10 0x4babc3dd3e771a6798a346c1de72f344851bce7e91c7c47e420994fc8dfa48cb581a6c225237e8262913b89f44d0cd37ba9c87a364a6067e8819e685a652525a5787569d3e4307)
(k 7 10 0x9b28d0310312b7e936f313707589ee14f90a0616af0f34da0e3cc4dc1cee4ed4e1e6839dc81a4c83a9e5212e9f91740bf4449364bbcc4b94e3f5214dc1e3e254419313ba8caf1078ba5ca79174a67ea785844a9c1f65653a5deed3))
(k 3 4 0x4b8b14d94ed3))))))
(br 92
(br 144
(br 103
(k 7 13 0x27c79a0a9b0c2398fe579a6951066993640cd33fa845548cbac4657649c6d237e9de106bb2ac42a4e0627e24c6b9de95a5e3646d3657d544b95ea179a645790512eab24e362469925c49aa4857581d526a910e41a85a6a715e4f92e46c54cac95bcd26264850ee9355835cbf41d02991fa9f5d9a6b5)
(br 83
(k 7 10 0x1df13036a8e7e48c499473f0e641c1d5f0b26291a0a48c932469b7784baae0f1b1078d9231237ec6d3ebb10b4ed2e23e9782882a44a98387d1d51f24683ca5ded30ff13e41c1ea24f482c649b4ac54ce641c1e7e13695af477099244e649a7e360ea9125649aa5a6eb)
(br 93
(k 7 12 0x8cabc83b4c75aa248ceb8c91f48c8f8fa9769d04a88eb41c9b408bf28c9f26cda49d0b126d33e92742c9f8f683b4c30d452b2517e409191d653e465f41c9b4f8bf2329b11926d3e439f8839d69b20ea1a329f1fe8389b75a565a0bf79cfc9748d078d85f9367f9e73f1ae1ec7f5fc8d0757a648da0a35c9b9f89b27e460e33d10248ce217dfe79d452e0fe991e69726c48cf3a8a7e0eb5)
(k 7 11 0x777989fbce5697282eb1a6799252643b93695a8269bcdd71f14624d5e20e756984fd46bf12e518839d55f4f4c8eb41c7989b75a4e4a32cab20eaf34c559a69135c558772fd462bd36750774ba4d6b0b10757836a0f0b6988fb4cf31de79c8c8c93669bae823ccd34fc1fcd32bd4307928a30868da468383fa7dd6cb13e5051936926ab24683abd32b1))))
(br 136
(br 83
(k 7 13 0x69b3cfb17627e366989f5a8af46cd350bf4698fb2ecd316a6d98893236ab4bbdc1c5263d88f91f9f88395a4cea020c9356d453955c7cff33c4d8ab1d5061d4834ad2648cfcee0e63f87fb19f4b1a361371f7b9d4a8a362869b7ba453eeb)
(br 90
(k 7 11 0xea55bac7ea0675ca435d0e5583ba5ceb49891c0c55936eb3ac2c2accb34e622accb4b8932ac9f75bdc17ea30e22fa5d021d6930f675a8c41d0e41ceb3aa6c558f649a5cee18cfd246758f73f4eb3bc7c91afd0720e759229b4faec40ceb34d1e3ac3baed2e544bb1d47e9a6770eaa94992b22681aac1e57e83a56bb1572267b6ba3e95bad3ecf)
(br 125
(k 7 10 0x9b28c2ddd7052ad0b07f26cea55a1621c498eb5187f4fd364ba044990e4fd5695a8aec2a27f818d72edfa51d3f28e26c97a8cadd6cf1365f93f3694f176569372f0915dcfd2e15a4fd367f3f59e4fc98a5a9fab5d6f7)
(k 7 12 0x122f70ff4fd7652d434fdee50d2b4fd9eeb09f0fe4faeccf7589f24675aec759a6cf7e8cf226ab2ec4bb2cd322665badef17176699fe2eccf8d8488dabb42c94c8d07157a7b3e0615ebb1965d99f177e91f42c5b91e35d1b1568b9e53eb113e2ac83a7cf21fc559dc83a7e7ebb1498bb3dd62ecab176658db31196971135597669b3c568932ac89a869f3bbadee7d))))
(br 152
(br 123
(br 91
(k 5 7 0x2564f8d33acdf411264d87f4a93f2510b699d64fa9c97a3aa989320e56fb)
(br 73
(k 7 12 0x9797c3f92b2f92b4bb2c5ab4c959f68da1679912bf1f651de626e5ecf0fe2acc250a5419681196755a94e2ac8eb3df6a9079d3c82c947d1d522285fa2acbb0becb878cb42d4b26d6a2d55d27ea3a972550452d4792a82f3759dc5d9d6505e69f)
(br 64
(k 7 11 0xeb4ba0c3cdd6ab8eb95a6c55c3aa4485a267f4dafc5a90620c29906977d97e46c830bf27ca627d3245cdf43048c5ed282a82f34daec1dc5496b2b4787f5f8489d63fa6492a826f0bb10d2275c5d3626ca1cf52b4bb2c4792e1e697c5d36d3)
(k 7 11 0xa71a6a92c454aac26d7675a7c34d4e29d6219e4b9d6775594109b488fabb3acf34f974698fb3ac85aee8643d17658d3979171a7417984db4c163435d92f6589b799a6771d679a7eb26f0993ed3626d7e09b379627765826d62775d887b2c7da0c4e4ef1317e494eef35584dc4d3f47))))
(br 105
(k 7 11 0xf33bd26519f479c5c4ad3b7e89dc3ddea71fa2ac3ba8e1e49c95c3d26256fd1522dcee21cab36c3d4f290a77e8cb798b52c4ab22e5aa044bd3f95a1e0ebb20e8b883ad42a5d64adfaa79f82d4a795bf69f0b09b28495928ab25c3f9d69b8b8fd1530f5388f25677a4d6acf)
(br 141
(k 6 8 0x1de9941c559460e70775a9c798fb2d5fabb1e6878bb7e853aa4731f6977589727cab12e4faec7d9de935ab3c26ca7758a35f8f39f88ba8c4d94649ad5df0b)
(br 150
(k 6 10 0xfb1074ca2e7dbac12e4f9272722e9b15a8c9474dbedd6cf0bf4ae4e16b4348e0e17e95c9c33dd6957daec5193f2fc5fa8df62d51733dd70b)
(k 7 11 0x42c9489f95aec1234fa9e7a949179cbac28e162645193e4cbf4fb5dc9c538f367c3c32cfb959e648d462330712a3193f231234f97f2b5da4e29d0b0a23cd074faec7d92579b3c91a56798a72d60e4375d4428e1603aafe16a312651aedf616267bcc419e695c2dfa8792b20e5b9aeb127a2c70794a9c8ca2e958f34ace2bb24e8ba564adf679b3c5a83a95319538f38bc2dd73f)))))
(br 140
(k 7 12 0x5190748d762466d67c0c678eb0e3033fd7685dac2ecd31c5fa0419c63f3b75a9c48d7648c4f9bdd7170eb678955dbec28e3e3ed76246bb8188f99669bbd03878a747c1034cd453ebb75d0434d2e504fb758d346d0f3ad4e1f6eb67a8477a061f72704da66a303369271de7dc6c85a368190b7dcfc7d903a8c8d461a6ef40e1e2ec519a6a719e699774f45cfb7e8a326c2374145ea23ca7dd6b1)
(br 88
(k 6 10 0x6996e4dd046790334e0e40e460de9b45c5067e7ba9dd6bd24e34e1e7e90b16ed306d4d9a6f317636c0e7e3dd0334d9e40c5b8b1a9da70f839dc26e7e5791729da6ef)
(br 80
(k 6 8 0x1171960decb0feab75bdc3dd56698d375a9c698d34b8b529c951e6699ddd6931ee818ab1563db4e1e27a8326c6993649cac4dbcdd6cf)
(br 72
(k 7 11 0x12711f3ba0eeb40c2ed6a3ac92c0c2de4b051d681ad481d04873f10775883ad6072d1d626cab2de164990326d76790cb879d60ef0513655926eb40e4a2ad238b893126775a8ef20eeb3f54ed329e32e8695853b4c3b97e53aec5397eab2861bc977996e9b9f84c8de9b29cab0ee9313653addd6f7)
(k 7 9 0x799a62d576fd176699967992b3cd9ef719e838569766b9fca392c0c4988f24c47c1d5624c6ba25464ac4c9530753bac34cf31a665bbe1e48e061a65b9dca9758f34fc55bac75addee34c798ef8187b69cfc81c8c6989354bacc341))))))))
(br 88
(br 107
(br 140
(k 7 10 0x49c9c7dc6c8d95e26cafa8c0c32cbb938738d89b132bb81d5c42d1b4b90b57941265761f49981c84106bb81c3c9182248753932ef8d8af46c9199e9981843cfc9f9df1b7da8c7d93f0937d92e7910e44c6d525051729d3eeb)
(br 148
(k 6 9 0x11719649e262de1675c140895aa8caf22e20e7eeb54bcc1e4da2a4b7a084dcfcaf17624d6e4d9e64a13f44a8c75a0e41c7fafa7e1b55e9b5ac0c8789b81828e069b9f89328c81a6d5eef)
(k 7 11 0x12e26d9e25d3f136cf7dc6c8d9499f9493c92745c26e7efb9c82cce426d6a8b9e53e0719fbed52eb10b438759e4b5a49471fcb55489f23c54a8d9f03146498fa5a94e29c499f43e94e2447987f77a6d6a59a48eb1def321628ddf1b1e642ddeaf9c89b32ceb0cb3bc3f964714dad446ddea7548af1df3f13f82a5a2469b5a9647592e15293d1c79a0f5127695a5b0b2189b25e361bc93579c53321)))
(br 101
(br 140
(k 7 11 0x20ebb49d0f1feeb0ff3f54a116fd9190f056a2e36ef0c715a8b9dbfe2a31c87a3e9f1517fa64918712b5fe8b75d0421c4fa163646c2b5feeb4589f43da6a7123295fa878a511f239387922c4fb4dd7170ad45a4e3f57625e77c6c478a543c9d4629447c8c23e8f156384192356a2dd6fb)
(br 148
(k 6 10 0x12743c90a1e1e4d322dfa24e8b34ddf23056b1de64bc654ac9b2b5ee136d377c541167f4d9323f5216989929e1f0713653a828b83fa6c3a8fea71ee45cf28f5491f0f747cad8e20f6f1073fd7d16eb)
(br 144
(k 7 12 0x44cf325f2b45a5b474f477c2c7f8f33fcef4583ece479d24a969c54a48830ca7f5497a1528b7989f26c4fa5645bfc45bbd332315214c9b4581fda69f09b4acb28b116a9539271532b26d32eb1225094e4591b0f32ca2cd3a4853a2d523cc759bd2310b5dbfd3307)
(k 6 9 0x3f41f672f71397b9b48bc8c1ee69d6cf21652f9c89cbde2ea541c3ecf24ad271a50e22f27a492b2564ad313aa0b630754588f959c5520fb31d7c93a570524e2d63e8715347c5e72eb))))
(br 119
(br 144
(k 7 11 0x24c8da8c4f90779a2c358cf4a516d308b11657c2c67c6d4611f48d074892341d174b27b1b0a58f8836791b2967b3b69a9c858a3966060b2a39f9398d90b14679cfc27cf345c6d9e40c838a7c1d1b91cf444c464b30b8a92926646a307f9fa46f3579052a42473f79c543ce763ce473d25e9d93b79c7c48cb250ca5a69b)
(k 7 11 0x81a6c18e9328e1640d373f14221679c55034dabc8aa16455e615ab733e068b0d645849a2d5a43d4e4e4175164987f19e4ed3f3fa2e46f34db4c4d52353856c568208b06d9cabe9ea30a356c6e16116fd28c46d4645506c77d857a36a314656a2c3c86d57a6e062ae29e369f11536946ad19e8dce49dc3da719))
(k 7 11 0xeb21e25a8b6988b34d5181ca453e068791729c539a68b75c643ad5667867bae563ac41b1c31ceb41b3e7212b45bac9ea5622ca926d2b67c6c9cbdd4e18e55bdcafa7eeb1d6cf06d31dee1fcc76791375ce55a3accf1631e506c7176679d625c8b638a33ac81a2ac741ab428dfa19e8a9179ca7e8b759633f449baca38da9e32fb))))
(br 84
(br 144
(k 7 10 0x42ccf12667a8412675126996390b2655e67a6c4d841e9e8b2d61621679abd2622cb567b5c4c879b1d6a18eb5968654583ad2a9913145542b549b2c45889a2d1b5b88da6d5e2468b21c932bda61471b15e8dc2ceb6b87b04890dd7510bd75a2c3b9171b09382b4d96a7)
(br 136
(k 7 10 0x2bc1fd36b585822e06b567b5c1d71f5a83ac7cff85917122156710e2758e88b25c9356ad5eecb27e0eab703aa0d5ac711747a5ecb7b8931d6d7126ad1511d536c767bec3ee7e5785693e2b4713a9aeb5252b775828daefd12e9f88b24d9efb8d89c85a9d63a1ec94a0a9356b2deea7)
(k 7 11 0x1033adae65d4475cc431cd377822e83033ad0b6b8b7106c742df6890d732d320ad8ac6cd71d6879158db2e82282b742df6931de6b88da6c2ad4256b1df6cf1575794669845cfcaf7ea1e1b4a34c4a10d377d0435dfa51bee361ec8fa4c1cd12505160e669ced0538addd6a7)))
(k 7 12 0x529d62fc75ab46595f3924a20ebf459f6ab858eb08327e7b491d63ee7b395385a88b10ec756b2c122ab52afdee10b7b8a32564fa2e06bf08b5a9d6083a8aad8efb6787b98eb51137b8fd40e56bf20642ccb7bab65210b7db1c6391651afc22d5a1cca322a85a2cfb5fa4c206a35f8d317e56a8dde22a818ad8db1df6cf087b2d2e458cb5189f09f8da2ca35f8d357a9e32a1)))))
(br 126
(br 100
(br 107
(br 105
(k 7 10 0x90a244455aa50892055a22e8953ca40d6a326d6a2b4a549890a24972954f1f15e53a0e2e4ad15a754b889282ad29d4b0b1175688f5a85656a89908bd2d45e8a50e253ad6b2498579c4a38ba248b9263a8753895f4f8479368b9267540ab68315)
(br 121
(k 7 10 0x25ca0a9e9aa4b3f1468dc7c578bf22290abd4a1168da56af4bc2c5a95a4e549488fb9084dad438aa44588b3887540ab41bcfb45d5e25caf5e885a36af45c9345a26831515e2bcb594832a94b90af4c94b251474ed12b52364fd5efb9091f26a9ec6e22cf)
(k 7 11 0xa0c54ada2aa70a79088f27b6388b3c1cc83d8d5e8d8a525c5fa2c948a54ca2eaf49c2c5291bb1849abe162bc44922a708157a0c2dd1657a4c579229091ba0a8e2a2c658d0649abc26e9ad8ce71b67beca0a4a2567b44451a454e839215061615a48ca42dca34584d9133b57c8422456aa4bf458579ecb74d8b74989fa2caf46d47418a853e2335121459291132151ced9f03)))
(br 95
(br 136
(k 6 9 0x29cf70a33a9e70b14e1068b2eca71064597622d4f453ac8c56828d167554854d1532cf19e42ccf9b94e7b93f3dc20cb2990cfa4beca73a851cfc519769f19e7baa67aa5)
(br 144
(br 82
(k 5 6 0x79c5479aec79c2c5d95e0da7f5087f1265dabd1299125329063ec3ba6512a3)
(k 7 12 0x594f3112bd33c5d84caee8e8f84ca0c91a7e44a9e166788da163cd9ea910b45adc6792222d12a307f8585d94e5991a0e22d9e28c8b2bc9195ec744a66ca750a3aed0b839122364c9468967c94518c71e6859f6a39f8a319491176619f6990f640d6e40cfb51a241fd32368a332a8516224a10d6224a13684598e893aa655f15))
(br 160
(k 7 11 0x8daec50c2c20e56f7206256f37b91b0ea24c7b1d48979cad2985cfc26c9928c8b2863628d259482658e9b0f63f84ccfd0631d12a3132244893aa2e16116910f6a1112418a550a65772314622c8f1ed52107031271b1f6858758d8991d6068b568f313222d5b0314f9fa36a34489f0ea8b0f746d524f8a3459952240c495470b24afb051cdec71b11e42d468dd4d4315)
(k 5 8 0x4541d46545a0e29c45a8e7e2a428cca8b8aca44f54a27b718a822d866d030eca8b8a99652a1))))
(br 92
(k 7 13 0x1078b99f0b19efb34d62176af0f2488aaa71e651976136a369c5e524fc40d4e7d8771769f3eb3e2335069c1c69b3d62017d32bb8389b67942af34c5688f678af34e0eb194885c1c05357955122365795532cf90c94177072465247d7d28d3d27e57851a05a7299090b29c9748c4f8d33bb3e22b5)
(br 119
(br 103
(k 5 8 0x29c34d5a810c77d9164d91b5d84e4e29b12e4e536ad69ac41128b58952236bb4c94f21)
(br 93
(k 6 8 0x15ef346c6988bd6de69728226642a51178da7707132448c22244491b52d04e21a75b41d22a71298389d9e72147d4aa1)
(k 7 12 0x2bcd340c4b9862f4b52b5a71f0974d8f3253034589324679a2d8e05acf5e67da6d5e2849b2bc4f52991a2d8625225e83a46752951f38a6c22e973a89b22d4a8f883a6c45c8b3aa5e52ad69ac412191abe7a465211362dc7b45ca606253031f6af6191715a47cec236ad52a42123a0a7275588449d4b5282a538cf40eab156ca5a6a7)))
(br 125
(br 83
(k 7 11 0xbb1e497a2c48e5f1b13d264e63f836cf51551cfc1172654b2f61bdca08a39d85694b111c4296768ba8448d1e1398b8ea8951ac51645c4fd0b91a0e75091c6e8290c555222b414857aaf1630b138cfd16116b1c44b15789dc84a3c4606cf)
(br 86
(k 7 12 0x8b30c9f88b52b1c4fd8e20c918899fd041d6471157c2c26aa15788b2bd8e18e57a0e322dc8d87f9fb1c31c812a420e4640d639b9b4fe22e8b28cb7a0d124dd26afa0c544998630d2b4551944506f7040abcc79c89b0e29315e63a0e22cf)
(k 7 11 0x28c51ac48a94af711e518fe85845a956220cc37bb1c2835b0ba36ac4266de4e62e6b272264f3b79398b9527f8a88328c51c5c52a642269ef38584198715295eeaf1ee3cd1624f151167ba94de14a6f9788b3f845bcc22e8b52a655ebb)))
(k 5 8 0x40c4a6168da8cc301373f949259cac4ee30c1fd371711e293174dca502d3))))))
(br 136
(br 92
(br 90
(br 76
(k 6 9 0x575394a44c4973ad2635d8a129799ec46d1f79a4d9e1f6cf252eb48d764523e247515d881b5ca8aed8a123a8beca8bac1ce468fbcd9e252eb3cdef7d)
(k 7 10 0x2ac659a6f7065ca6623eccb4b851c7ccb75a4c95a9e3ad239e92313e8fbaea2bb13e98a462ac38aeccb4bb14698f33acd3478ad315f640c25cf6f36bb3c29d2e758971f6958538eead8fbad2618a7b48c53bad3e1d681aacd31d67da4c81b5c2fcfb4992ef311b3da7d9e69))
(br 98
(k 6 10 0x35cab18e5d9af311766ba5c40e32cf0d733e06798f7256971064dc8d774f176659e62eccb9192325ccf69c5c5d8cf2ac67a0e06698ab34c4caed42a7095cfd235092318e489af3f33e32fb)
(k 7 12 0x23e589769711f2c4f2eb33e2e19f0334c27c8aeb1564fa854e102bb2c4cf7dcd42c475a4ccf8b8b17d94e0eb41ac6323eca73ac539f679895bed76b11d6418af3dde618f655da65428503c914f72eccf8b87b97667a6b517d8a8df53295)))
(br 76
(br 98
(br 103
(k 6 10 0x3dc85a067d9e68b1f6ad206ab216799f620e067b9442b49f35cc38d8f746df61f64196e07191564991b40d3e23ec3569036b91f46de6b5)
(br 75
(k 6 8 0xd70ff9588fc6daeab11f4194e46daebb27e1ce5e4fdae1ee4852345aecc7a7bec418a7beca75d846cee711168329e56c3)
(br 82
(k 6 9 0x95d44398d73fcfcf70837b8f73fc9522d762b4bb63d04618f7419e631c833ccfe11fb19fd7631cc32ed16a1122244a9819ee5d839aed8e16cab20d1719)
(k 7 11 0x5d8ab9f8d72fd17030bf459ee9fc2c619e64d89f2ed4e1d57e56daf1b1e61af6b53e0635cbf459ee2569f1868f29cd718679afe3616ac715a2b495bcd6a41b0c9b87795885b1c7f7d9aeab15650a9c859864ad1b79afe7e7b0a0b1d36618c32fd1647ca793e8dd0c7da9ebf5d838ad45495a53b0cbb18e5d8bb45afcf609b20ce63fadcbf0ad4d8fb41b1c4d9062fea23ecbf8daeca323))))
(br 107
(k 7 10 0x1695da5c3cb3ca0bac42cbba08b2852369f8f64a5d642d1b67898c2ccf79a3e9511b236f323693c0d9e11b9e9e42fe0657a37418584592b41117195da9426ce24a85f1c4955d8fb28c94a7b031374e4e24abcd9eb5)
(br 95
(br 82
(k 5 9 0x2ec67a1642d1f759ee3acfe2ed8ead0a7308a93a964a28f32ee7a1374126e85d14ea95)
(k 7 11 0x42c4dc9585bcc8590b30cf37b8f73cd0b3a84a606a72ec4a8793ac2c24cc326ef38d8951d616f72fcc44192a0f25a9ecea15aaf28d4e2147529c83129544be4f54f544f63aa55772312a28283254ea50cc31869520cf37b8752544f8f61ed2a41bdd7648d2b1e49094195a52851233ad145da8e95a554eeb054d14ea27d0a5a8a32b4ab90348e9ea18c23aaec7d85f91a37470a3252eb9f9ee8dbcd2acf))
(k 7 9 0xb50f3638f357c2cf7256919219796322cfe254a557aec3a8af528cf5a8c72bc79926cf9b8a29d43aa95060795299f3d1193ad152aad091a56eb232568af4fd37453a8774293d0f7619dd4a2ec2ac79a2ab52aa7))))
(br 88
(br 101
(k 6 8 0x85a7c8d8b59397c3ca3224e8b13ed36296b230f20e2a91171914e4d89f569e4ea18f1f0ea4ade68f5abac20d5222d422a4695a91729c43bfcaf9e647e2e9f3c88b116871167b9a63cc5e32a5)
(k 7 11 0x15667906794645b54a8ca8448879568a12d6722bc792d55208b9ca7ea58ca9c3ce4623c959e671548368d33ed2e45cf352ce5420eb233cc3aa5c9c8d34f9e6cf5a8adcad1712b41b0c4ada62ad2b81898a566796c970eaab8da9ca3883a78afb1bee32c5))
(br 84
(br 98
(k 7 11 0x10332c91a62f31165a903539f60eab51968b98857beccb4ba4c8d9e625e2e09b3d9d56a1066b9e73f7daac3ecadcacf33d8b1ca49595a87918459ee57a0c9fbcc26ccb3f90e57ab502262f32eb0c6ba1629c6ba2e0626d8646d3909bc6d26ad0939fa068db5df611646d36c33ec9cad5e6cf196116cb8b88d9ee2568314d5f411ee65c65f623e833cd86a5)
(k 7 11 0x11722ecb11b5ac7c458d732d6a4fcaf7d8fb498458715a95ed715e22d06bf32ceb0b0755690b1062966ef35f824d5a79ad42fe6224dd67511f2fceaa565bdc48c970d794bad6a2d66a2e8972d4af081906bf758eb65a7c5190b4fe0628c8b9190b48dd6b73aa9c1c56a136499d55a1d628cc38d9f74704dcfcf710f1ba492af35f84d946459d4a51469520646de6af047a2e067988fa4eeb27b1b51ad5aecf))
(br 82
(k 6 10 0x42cf729c5397624ca72ee3229cbb116cb9ccf4236759a679c7cbba484893ea715a4fbdcbb8c984539867d9568b91f79857becab23ef31a62ecaf22c7f79a7f179c8ab45c8bcdc7da1e32c5)
(k 7 11 0x933dc9ca52bb025d263fca56a27d76cb12a32c75a4c9f5a8bf0c353a5e6a6909b9e6bf7b8c30eb4fafd4e4a5765d18645c4387b32e42c3948858d310679b0cab9f90b98df672156618ab1e6af7d97e27d4e7b065ca445a1d872334881a7cbb3cc2ad0645c819a691a9d3f1922f290f32ac79b0cda30cfb3d8d33ecc34bce4bac5))))))
(br 88
(br 140
(br 98
(br 148
(k 6 8 0x1164fe56c325633d16618ae9b445b3d4f032561dc49a2caca4649a9d5ad30c72dc639868f29e56eb21e75879639a607575a3d16cb)
(br 160
(k 7 11 0xab30c8ba3691a1e9b11e3bcac358ee2fbec918c311eeb958f731caf7da0c31dd613e8b69cdca192612f1b236a961845cfcaf7d92b13f1b48c95a3691ab5a615a5b91e8b75a9c22cc7256f708b48a56eb4782a49345c6c91b4d3e3dcd33adfe03b98e793de87314ae1ecb)
(k 6 9 0x30ccb0a781996698a734ccb918cb8ba7c93a6e978fb3ac63916cb9d86594e8b1f665b1e461172314f3b69ab48189da2d96245864bdf747)))
(br 82
(k 7 9 0x9f43cbb0e2d310f388d328efb2ca9c8b8fb45e7645ce2cb24629cb1bee7634c1e596758799193769d162ead1765688b5391b09b2ee067dd1c3a8d343c55de152752ec3ba0c639161e53ea109121e36698610e51613eeb31c4593ed33cab59741)
(k 7 11 0x155075beeaaa708b3beaaad1d646cd322e46a2b2c48d175c99648c75b2e8248d3f3aca708b46cd391bbc459a675b2c5c8d365d6465972bdaaa143a8ad0246b3039d93f91a9df62bc56a2cd31365dc0c2b4bba0c6c2b53d27eb1d0646fb7782b5223ab0cfb0da2ec3bc8f91a0d0f389371167556d059715)))
(br 148
(br 90
(k 7 10 0xb70774958669a44619a623d5623cb74dc3c0f2eb33c8947936f30ee3ad1e2dd3634c83936eb2f8771d655a3c5ba6e6e539d41272b8785908795a8469a1e9b136c59189b3162a0c78f94c5094e3155f56d1f2b26dd654455dfe8b13626cb250b4e0ecb)
(br 80
(k 7 11 0x1a65d9033cd16ef1163eb2c34e163ac4ad8641d7675bfc878d3568c722de641ccb5dc8eca28cab1eecb2ecb790ed330c18cad699073bd774f45e6a850f2458da13f7f8c3919d6830af91bcd0a32c55996c730c8b18645b4d5a3ac659d7471324587753cac539970f08b6395e31cd33bbccbac5)
(br 60
(br 98
(k 7 13 0x31cd31034d9d6698d33ad0f659bc658eb565e60cb40a6da632c6999667a6e463cd27170ee1dd56678f342cab3ad8e990b7858819a6770eb5ba6c69ab46391e4fcee4d99ef39b844abc9345c47bae5640ceb15ad3838d315e6399ef37791541c8bbad968b0972be160ef636586d1570733e0620e65c8c48d5b5924da626d3d1230727a5ccadd6a7)
(k 6 8 0x2ac58d4f0316353d4ed30ad4593622c33e2a9b7988aa6c458754dab5a6ef1d69291749441a9d0ab910f928a72b487a6e462564d9f4ad8a84dc5dd629ceb13653b4e0ecb))
(k 7 11 0x40cf34d8f315a484bb44a2b034589b20679a255e21ea33cc9fa468aab5a648ceb13656c5596196c73ac63956618c7799d73f24616f3f858c77985b9e73714e47cacafb2dd68b21661841a25e6af15a798eb65b4d8b41))))
(br 144
(k 7 13 0x3cd1b34e5e91854d941079fbee2a42d0b595388548ceb0ff34cfb156589199e7593f2beb2855cd542bc91a2a44a647da9c0ee9b5b9a61dc4ca6d3ec5246cbacad42656a13ec51e662ae6caa112b388af4484dd4f8ace54248c91cf4264a94d94240cb1bec4f6c6f344c55de2a51513695bad963ed2308b7da573f46ceb08315f2b38aa44d91b31caf7d8fb2ddd669a258b41)
(k 5 10 0x1250f2c50832ec53b4d421a72511b5592b41ccf819a675a9c67becf335))))
(br 92
(br 94
(k 6 10 0x3ad4f2114e3eca79a8919d755596430b3dc29c75a069f8f38dbed25988859e69b29c41bed6506995e95216ab2590b3c53a2e14661204539e47ba864b29)
(br 148
(br 76
(br 90
(k 6 8 0x2ecaf40dc52124263830922933b87baacaf156759e6cf1072f8d6bb40914a19261564627e932ec5db3e060f65fb1c2bd1e6ba05e62a26119e810f7544c2bb05540b5c3ba45d77d)
(k 7 12 0x75cac579eebb3cc950f7a185d9ae2bcbb176eb95a041fe56155e66b946a22ed3f3de6212b7bbac95c2c75926f31ee3fea2bb50c943f98e272a15d8f31223f9fe67c0c419ae3ccd723f2b0c750c94e64b922eb0378ff632aaeea2545212443f89b63a867ec5))
(k 7 13 0xcf5589b7586ba4d4629f434ad7626c3ad26ab1d6a39f895aac3ae569b7b8a31bd5e0c51fdd6ab1d6933c83dca6ab2ed43251365195e3ad5624cf22ed4232c95aeca315a51b4c3ad263ac56b4d9e792866a075bcd56790eb799635da858b17151959ee23da6578970ee14e56eb6583cd8a5d9ec659e695a5c3bbac1a6d7628d35dc1d562b45dc1c25cf6d7206758a7a76ad69a3d9eb5))
(k 6 8 0x32cd316a7daac7d8a8cec83a1eab5aaec0aa9f26e4a46df627aab2ec8d9f63edd6819ec47b4d6acf)))
(br 140
(br 80
(k 7 12 0x9f2eefb1508b6189731df61fe7731c4598ead7586148576c5048d16c340ceb10abb62ca42c73d5d8cb3edee2ec9db2c918874de36bf1764a91663bee2a23c919d63de567d8c7658bc4cc842bcf731df631dd669996870c7658c77588b69cdd8aa51f6698cb256fb7b89d8a33ee831514729538a32647b4841bca73ed418a9c576bd)
(k 7 13 0x15e619966ba4cf70a32bdaecf1ae30c8bb2d22c519e3ed121c48929e2abd0eb3ec459f6bd1ae6591b3ed329313b1469b819d63be362bd1b7d8715ea9e2a32c659f7157b84da56c3122fb23c8791627e364ddeecb1ae4184dc6d8618f1b2c6f77d856c6c8da575b2729ba56f775a658b4110348c5fcac4fd86913a9471873f29e29ea39d587312069190f35efb418a8ab122c320635dd630ceba0a658b29))
(br 148
(k 6 10 0x35c6b94e61c543ad3261b14858c3959ae79ad45f99627eeb33dae16ed732c51ceabf17e65b0e2a4ac33de6d732d6a1ae5d1d6919d58a8b18a40cf332942af)
(k 7 11 0xaf5396a4ac2c5397f150fb42d2317eeb459233ae36c50d732d1621667becca4546ba256a15ebf32c7da06d7041adcaf46dae65c2c458299066bbed5e2449f35e36c5a0a948d8b55546b99653d96160ea79afc0539c4cb65458f32947999536d7678a70b71c5ae5f871658710d2a153a2c3897e53abe2abd)))))))
(br 92
(br 152
(br 123
(br 121
(k 6 8 0x894acbf257451bc4d85bcfe5640d7ea2a646388f5b849c2d7e558488e6994dd3c2c4899c875a6e7e2acd332e9725)
(br 101
(k 6 11 0x17ea111758a6c5f92f43cb51fe562569b3b90b4ad8e9916a8787f2d4ee54a4c4796e11f2b2fc95a6cc7136774c9274dd2b43d26eb12622e5acad020de5aa4c49939a9a8662a64ee97)
(k 7 11 0x2ec9b34ceb3ec33cc77d8a1a0511759a68f2861dcc7499f65654724c5fd0dd62aebb81826e86bb11963bec93bae22136bb97a643ad9e5d843936bb2ae0653c13f4375a172515263bed060a9a7a4b030bfa1c2ceb28654bed262c49329e8169ab49289f97e24a914fa6e8607324a914da64a78189590b4f89f92d0dd605d53cada652c16c83a1cacc71472fc0df6b7)))
(br 105
(k 6 9 0x44426e1ecb04d9be1ef30b516ea781a4e0cb49ad5251523ba9e1f2909fcae22839132232b41ca90b54793681569e6cf19e4ac2a54f079f8b714e51c94f341e9f0b)
(br 150
(br 133
(k 6 12 0xc522e5e98e3ba563ed2b9f93e77a647d85bc0ceb4cd0c5699e2c48926c75946ad4f93b2065d9464cd4c2debb41947475fc9426576106bf27dd65656352d4707)
(k 7 11 0x2870f1074cbac26687031d663bec43d072065f87727e1e9ba18fb15a9585b5fa664e1969941ddebb1763ad0f31cbb4d85ac0e222ee0e0d71d532eb40d6e45c9b21f2b41d96c51d610662c0c4b93e588fb4dbae2224a8357c818b5759f743568a1aee0ecf))
(br 159
(k 7 11 0xf312b5b9e6eb20641dd67d8992dc4ad6e83bac879d64ad8ef362893a654120efb1e692c85774707b8189b1edd61363ed0624f2549bac7d87f2a6cb035685d937253ede6cf054a6cef798995045697e50cbf4dc960650483c95d72915a2b606132ad758eb1d6b70fb1d7753aa8e720e6ab132bb1655669e7da8c1cc4ca0ed628e2eeb8392b41c5dafc56532fb0b4a44a34cc0c2fcdea0bade70b)
(br 60
(k 7 11 0x14e92a2ec524a8bc2c95a0e8592b45c44ed67dd0c8bc44f367d1433c5ba4b0b558c742df642cb116ac56587dac50b16ec515acf7592b2b44fb2d7727097ab4f35d98a15a4dc9456ad44ac9b5b95a2dcada5a9e522dc5169ef3858fb29c7d94ead3cd9f031e61d6b7126cb3cd8a2ec838932ade66596ec50f392ac42b626a7a39133cc41d4e206638a73bd2e4b751e665d8e530f)
(k 6 10 0x485e683c2c6390f658cb4f8cb3cd562ac87ad6cb16b659e6c74cb143ec853cc26e5e99818a317e9583ee8ebf4bed24ae729993aec3ac759ed6a8b9f6839e6cf))))))
(br 136
(br 103
(br 125
(k 6 8 0x971627f27246eb7350af4992ec516548636759ee9b0a3a6cea26c935692179aa453d2e4792b3cd0e2569b3a94f13662cfc4e9524b91b4dd1cf6c7)
(k 7 12 0xf334ceb103a789d759f42b69b24e36899a65154975c5c568c54a65611e75314adaba8dc4c47c0d5640c95c9c3ad0d7628f1350c4b91e49cadd612b75a373512e4991e3aaa446d26c57988f69ad444e3615b56c6c9fcada62ad1b2ae90cae062731315b9aa731b2721ec939fcadd6a7))
(br 117
(k 7 12 0x9b4ccac5a817c9f1febaaccacbf4cc9c0fe93ab49b2dd3e27d3220f2d16f2b7d8ad0f2b753ac49f92d05fa44ee9d05bcaebb3f4c895a4d6a1fe1272b9f9dd4f29026d3f434e6360eecb09fa1afe4ef7)
(k 7 12 0x10313475132539f69d0c72ed3235c9b5a94e7d8d3adb14699e6264a713695ad6072911f8d9e67d91f4a6561962ae2669c9c4f8d726cfb29d62264a72d63e02ee732b40ad45d9a69162c6c18d767d996699e6f7ada5c2d6563ec4ebcca18acd0d8abb0a78fb4e4307)))
(br 144
(br 103
(k 6 8 0x24d0b14e7da6c7d821536738d8fb50d762567169c1c25c93428c72bd1b2173f7d90b15e4fc9d75a6c4eb4e4af3)
(br 131
(k 7 11 0x92bcccb3ac658a775b1427c633bd3292aec5d8eb34d4ea7ca450c634c99628ab285da66b27324aa38d8495373f2ede6296a9ab32569c7c50cb51599fbec9fd3d0a2962f363a3cb4b2af345147968f3102bb53cfb9f8af1767dcfe57594c94792850d0237ad457a7efb2b32509b1f653a0d5e4fc4fabc9d5195969d3e730b)
(br 117
(k 6 10 0x26cbb314629bc959365d84d90f3bd0d1b62a642764e4d86b89d3b98e9962c94a18c58da9c34e72265e72927e2641dc9f4ccfd4e1329f6b8929e65a53fa1a657f0b)
(k 7 9 0xf31e63ce5729069d3e72798ef1e6afa1c2c699f64ac42a4a16b8ca5d331f8d8ef112fb0753d9134f0d3a784ba6686b723f1b858bb17e2be565a8af7dc2c3ed3603ba4e169995a5c4acb5948779365da663e2fd2b2d45fa569915efb85a25e73f))))
(br 140
(k 7 13 0xcb34c2c4bbadbec28a2c6730b3ec3bb4d5a0a9a7ce4fb34d6e65bdd03089a098a3ed6215a4caecd3132a38f848d64b6a3f418586f12e5d98e5189748a6455976499a621d46a718efbad8d33ee0e514fb67c6c4c84894e8f1be722b59e504a2c1c9ba831b093539413b98e678d745d3f39858264ee95a4f432571b142126cb2de8224c5ba7d63397ba52eb)
(br 117
(k 7 10 0x41c4ad0740943390b79ca0ea726440d2da187ba1e42c9b2de7e9979887a6d2b9cd041dd263dd0f4fc7bce532126d3308b717e9905bcfcf74c9dc559365189d5baf52213a9b3149cc2d422ac5ba6c85a86f70bf33d36147819bcfd0325)
(br 131
(k 4 7 0x2b2732ee56244b16992553de70f)
(k 7 11 0x58a16798b73ce1ea32ec5e902588f317b251273916f2da0b4c85865c3e2679865c3e5653cb529e2bcf795a650242cf334c95a8679bdd2210b34e9f2712d276264ad9679c3eb697282569465ba4a29f39858a0962a32dc95cbd256983bd2ba08f72f05bcacf7258192516a4ca84b11265bd044b96a63bdc53c772a53677c3de73f1621ef2520669ad440d4e69ac55a31cb516b0343de6cf)))))))
(br 88
(br 140
(br 117
(k 6 9 0x2ec889eea71ee33ea242e0ead061c1e725b93916f2b4c85b8be1d51e8b56b149f89dc2d3ed723623e7224e8f3fc9fa888b94854e56ff23deecb)
(br 141
(k 7 12 0x26c47d4ed3145399a6cb23ec325e479570de4f89f47a8cc709f499534565847ce4499876362d6c4c95a1c5f62ec36c0cd316da38a71f63ea36bcfc5195acf0cb15aa315ad3539357d93911f56cd58707)
(k 7 10 0x8590b7da8c958d73be167dadc3bca785829e173f7dc1c69a0ecb186699430b762d6c5d8835b98e27e83272ef51d1df645cfb1f66194745a959727069ce4b78584c8835691e5ba442dc8f9cb1df631c6d2ae1bc8ba298ea565bdc06da8beccf5687d8fb4ad4f3f2baa8a9447b3e2303)))
(br 148
(br 101
(k 6 9 0x49cb19ee69c3c2ecd3909472dd2b4ee1f0718611630cfe47c9ec24d88b30e0e23c4192661bfc1a6a7abc3e56eb)
(br 107
(k 6 10 0x2b61e2253133d471342c3bd32f327e98a0e44853a256e494a756b4c2ec9b4ae4a448f323cb728c27ea5c94da93988a367c0c888b529d4629d6e2f532eb)
(k 7 10 0xa769c3c859e6838bb186ad9391334c1335b4dbce1e26caba2cd3136569133f1e656b3e06ef107878cf818c733cc318707759073ac8892b43ceb7fb0c75b1d3242cc30b6f32aea5916a8895c2e7f0309b5a9326194e49d16eb5b8799870f14e618c39f8a767c0c61a068b09b37891618934590f53b4d5ac5)))
(br 136
(br 84
(k 5 8 0x1474ac6988b7989741d3240c67bcd1ec51278f9ee257273deb649c79936f79889b4add63ae0ecb)
(br 156
(k 7 10 0x33d0722eeb27e4dca744d9e50dd71b0cf899ae65c9c938fb0a35a9f653b5d9e1266189345c6c6588b38b4d8b5b065917139389733d3f2b6362369b1134c916539f6ad41dd74723626291262c71365391e8dbadf631c6d08b63a94a187fb9bad96f7)
(k 7 11 0x41e4b512634715a545aecf47c8191f799f62b4f31366d65bdca28d74ba7e314ad0a33898a4db5d9f1b23e236d71e6fb9f94328d9e1f6d71a6cb83c8413ed78da6241e42eb15a40d276b81fd962fbde6248493b5c899217d986c54b8d732cc58386ba0e1af275682db2bbca7d374725a93bddd699)))
(br 101
(k 6 10 0x1327726d2b25685aa2432568b34c09987a6c237794ccae8eeb26e0a969cbc2a68b2b8fa163ad392a45d9460e641dadd68d87f1dc9f1bec6991d679a2e8f07)
(br 98
(k 6 8 0x34cc32a422e8f3911b9f9d630e0e9927e759033ac24daefb30d1210649c2e721c481986759d532b7)
(br 107
(k 7 11 0x1e63ee0e710b53ecaf79a3683a143bcd326cb24486993659928fb4bc75c6c4494733d36f313669c1ce22947dc1ceb1d67da256f491de3ad6e69825caf34ce30728e77bcc579a6b785ce47da361de932dde651c5b9e70b9889b2367d94b79adca3c2e0e23683d1dd699)
(k 7 10 0xcf27254c1c20e168527254a8cb71fe85a6442d0a5196e4ca9c22caf79a3e28c57bcc998590b28ef3678a3bcc51c2e0e3ec4590757c2c83b4d4e34d0b51c2a67e69b3c85c1c42e7247d0b15f47448d354a8c20e57a7f0b9c8af44adc57a6536ef)))))))
(br 136
(br 84
(br 98
(br 121
(k 5 7 0xadcac9fbdc9b822e63474a657030e230c49bec9b368c33ed4a30c47ad59f1b)
(br 149
(k 6 10 0x15b07120cad9ed8623da647d97271418f959678ab32cc316ad3adc6c29e6225a715644594f31a3a530310630d035388fa0ca74c881d1d1f38869c1d9721)
(k 7 9 0x30ea30324ecb0c796bec4b6b31b1864d9a620c3de9e9b8187f3dccf7d89730c9327d976309b4c96a22c4dc6e263dd1b65863a644dad4a78182b59f1b0cb20cb231ce32d7dd1c45d0769861cdca732c0e29734d6b5b8d85595165c9c23c9f33ca7adc6e260ad67c6c8d8c7b18c7a7bddf739)))
(k 7 12 0xb29975afc17f4775b2d4f1273ad9656b0c56a4c5f91b25652c9d971f2260ff4fd872b758eb818d312f1b8fa9c55986418eb538b724c4e8fec312661a9c369d663a0d5a46cfb24eeb3cd7e3acc70ca3b9365fd1c75a0c1fcc79892775ab4f365bdc51c81cad4e2bcc715e63c6de612e5794e4d87f13a87618f705b38abd26fb568eb44c29e3689a8c93a367590347cac21d8651ab48da6e89bcd7ecf))
(br 76
(br 98
(br 131
(k 3 3 0x22c61a86bb)
(br 75
(k 6 8 0x3bc9c658776191f90cac97a42fb24e6b92149e861275bb192b1dd871b1399581c5176913b395455a4ae3713)
(k 7 11 0x15a5d8ee4593e639e6f707f25b47558731fc914d9165dc0c459e622c5dcb606287037b861c6c3f91663bec4de36f30bb488fb29c9b3f8d71dc9b5ac0e7e7b1564d9ee206b739879aacfe106b721c43906bf1fd76103909cc7ba06911ee52559546067f3b8c31033cd1e5b28f212067f458fb24d131265dc0c8d8cb7bbcd8ea5)))
(br 123
(k 7 11 0x2eca715e3f847cc52f8c8298b72f5b8af23d364dd2520d8ead049ade8e2dd0618f1926d761ec9d47cff1fcc7569e61e68f1762755aff75b2c3ed033ce621fd471064daec8da6ef35281069da1c9dd6bf)
(k 7 12 0xb712b51dd6bf2b489a4e818d775a4c4ad137586bbae06a719630c52b2e4e18ea514e978dc7c1d681a0c27f2b93a327d23e3ad033f95e9b6b8939d68325e9b09713d6e50d274f9f59626d4346c9fc0c40d07271039fa560c63fa0e4eeb13651c9d4f9f57e40d2706394bac2632765d8c3f93f3ad074dc854217cb746495917a8bac8caa30324a6b87f22cc765c9d5abb)))
(br 98
(k 7 11 0x81a374909f2ecda32d8e48c6481ca48f8cb8ba064fe3647d031e71b49c67a068dd24d219f039492724f1b27e9bc0e335119e9f8cb94c8418645c4e4e0ab9bd645670aa51f618e69a8b3c488bb1a56b5b8d8cb3cc63bedef39)
(br 148
(k 5 7 0x1e6939ee25622d76cf8189fcacbb27ef375afc939ee30dd6cb)
(k 7 11 0x13f31c65c9c4e94f1b1d681a4ea893a2752123690d46923ec32e3693d467258c93d443d9d69d8caec274a322c7f20644dd68dd2428e36819d7195f91b48479d248d9d60715693744d371ba8ce4819d7197db3c758cf3ae9226f033ae322ecad05597e7b489774915e4197656863b3d3b390f68b9398da5f197d84dd1663a953113993bad96f7)))))
(br 84
(br 144
(br 101
(k 6 9 0x41d2d21694a4c4ad2e34d27858fb30e0e75a7438a7246c9d4ca9c459268788b4f89314a8343d074ace227ca59c8eb41c3fcac274fe4c4eb49c3c9f0a5958379566275a0d32c5)
(k 7 10 0xf305d2a27179b3c33d4630c7d916cf79867a8c2be170711f6195e67bcd36ef1f669a369c8d330e0e40cfb5b90b3ed32a70fe2ca3e1d49d1474fde6ef858af46c9d53afc4f8c33bca79c842df6ab30ce23ecc30ee4d89323ec39f855a1e9b29cbf75c6c42cfb558a761c1d32c5))
(br 141
(k 6 10 0x62a6453ce49f1262649330ad626f595ad861ee49c9df6ad0716598a4f91f3148598b3f216eb56d046598a4f849bec7b99e49b0d5aa10bf7b9262fd1241c89538c32644ca9d8a91)
(k 7 13 0xd33ec4993162b2d0b20e658a8b0ccb2b653c1c5392630c9932c83a3eb739628ad679392fc29d7f0785bac3be166798a26275c2c539867db3d5b030bf5b8ab9d6638185f68329c71b4cc430dd7511f72f18630ca70c7348c728a0df7395681d4c5ab98e4e6a2a512bab98f31093314759cbad96f7)))
(br 101
(k 6 8 0x2ec4e8c76289727d315dc9c27d26618bb18e4fb154a83c6c458a524cda294fb63bdc4c845d6d8a948832b449b1deeeb)
(br 141
(k 6 12 0x5d99ec30c34493a8582fa657630e0e0ad9ba56f77599e1764fa144f9769953afc26e9f4795a23d4e23cad6185dc8456bacc74cb14678bf3152233c6299f5b56852a1490a6576fb)
(k 7 13 0x619f7271f6f703eea26d1766194e91216a39f8c59899f031513dd8633cf77dbac15b5dbee4e10653c2c63bedee33c2f8c3478fb30d9ec575851d32fb1df0b51ce4909863ddf72f0bb28e162edf615b5594e12256cfd3961b144faedd707))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [102, 134] [104, 116, 122] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e2
        · exact e3
        · exact e4) h3 h15
