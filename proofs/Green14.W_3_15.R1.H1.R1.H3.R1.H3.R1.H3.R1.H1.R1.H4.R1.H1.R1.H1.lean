import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.R1.H4.R1.H1.R1.H1`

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

def rootR115 : Nat := 0x2000000000000000000000040080010000000000000000000000000
def rootB115 : Nat := 0x7f540000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([100, 126] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val ∈ ([102, 106, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 122
(br 94
(br 123
(br 89
(br 92
(k 6 9 0x9940abc3ed0e28aa4a723ed0e6140a8c75a12405324ad4e32d2327294c2d2b22eeb30a5c9ca521d7298b8308e7297d9454e43094f47d2f35ca61291)
(br 128
(k 5 6 0x2fa2c97a6aa319695a3c2ed4b9189fc7dd625e8fd2e5729)
(br 83
(k 4 6 0x12308fa06475914260895c352912e51c7d0317)
(br 101
(k 5 7 0x11e12e8111e9194c5c4b891679fe2d4c147c9c94a1e7f88b2d51f2b)
(k 7 11 0x519dc51a1c266724ae830d272ff07fa1c733084cabc759f6a321675a5d0225e95a4f4111eb525675c5c4091efb4891d60d243ed2b8c895c36822570d22e721764ba465248d412733545c93a2a2328b9cd4c9c917a0c34a8a72ffad84a50d3fd2e6111e4cb042a6b5305320a28bcac45c2ceb4ba0449d2f7da562828bc2c94bac75a2f2b21875c5cfb9aa46925f)))))
(br 101
(k 7 11 0x30512a705da2d4a14a2fdf662a2c4062a608c131a3d53531762a51e2a52f4301cd828f5283991ec15388f54867ca51b14e732e46788bc25828f4bccc4355a23c8ca2d2b52b4c11efb939378da8611ec19d88eced2726aa52328eb04eb3b92746c4264e1fec18c9dea64ec7f91ea510d23e76cf3ad164a4436770f2fc4692240b3c52a2a4cd432033b679534cca7a873508653c973b60a3e2ea3)
(br 105
(k 6 7 0x2ec9718a86a7c4b976172eb51880a5c84932a112f4b946b935c7c35923455014585ca026b8f82e533390b58a8b94bc06568f)
(br 93
(k 5 7 0x22c71404808ee2fc7c2453e458befb23e0e32b48df6c51124ed4647c7fcae46a7)
(k 7 10 0xaf18e18a53578af152735f9c422aa16395e5f8af2fe465f0a991a9c116c7116b70c52e4a6af7d88d2444ce92252a19ba2d7eeb038a6ec70e2a10d6b97d93717233e6f0b07152982fb47927283151299b972611222951538972fb14a8ac6c84937a08fb0e66b94972eb5f88b45c9b8c14569e12eb9adc2c9f8f64ed3747e2a60bed4ea3)))))
(br 116
(br 93
(k 7 9 0x4ad1ba89c45398af108dcd54ec1129434c25051d2572978a648698e0c2ff46ea260a243f847d0753338fb2530b43ea248c8592991d3c91a6614d5195bfc91a6695c3d1642cff608fb1372509f9aa9e36a1)
(br 133
(br 81
(k 7 13 0x2e483abc50923434c2295e2bf182cb13fa59e22924ed33b0c75251e3352674111b5120e5992f298ba9c13530d8502495824d445ce5e214a46c5d25a88389e28d26445a4a8194b3c9288b11efb292a9c94ce2ce86136613c57e18253d272b9023051e78860b3ce73512e39ca62e75)
(k 6 10 0xa732c53acc49529504f14d8a511a44a5d96504f159ad42264e514e612b9f9cd361322251653a04459326294ef159abc33d165788ba9c44a7c9aa5d9622457c9425cc2458af53cd566c1))
(k 7 13 0x47c41e2f2912e5192b0f18babd8a49445bc59eb318e304237072ccc127a7ea3266af538816284091739abc09aa0ea3174f8614db1d9efb1234ce1e8d845d2f3321e5462ecf51894c5d6a45c224818bb3d82cb)))
(br 95
(br 81
(br 103
(k 5 7 0x1292527124e39a5247c0419717424e61972747a444d5294cd27859d6f1)
(k 7 11 0x8fa09c4a11178da66f10614d88f05322e2a6b488911231518f2718e61a08479071726e75a2de211f4121a294ca5c9845050991a1a247095ca848b93245bc4ff0b2821f73f283070e71538822e9699c2c45c6de222c5c8e73f50a9c17247b2e4614a1ce7f3726ab931de61162969e4dd2c57ccc45863cd529309533f0c3278589fc949b93f94c244967e2e4553fa6478a2dd701))
(k 7 11 0x1859e9aae44d839d4d422166b59ca42ce828ea6a94bc4266cb3f8398fe9b0fecb8d87dc5485a3294a03234583f88b62ca48f88aa2d8af12664d52945a130175aa4758991e28b13623c9b7d8f1459d6163ecf1538711d6f1136378eb4590d7da458a1670b3cc4591a91bae02af0613c4fe7d901455e6504a11170b24e8fc05d6c7))
(br 81
(br 83
(br 128
(k 6 10 0x85a469dd8c91a770f17622e8f65ccc85a4618335838cf23c47b041a51e971fe2e8791d4a63f4b1722e4a5ca6173f)
(br 139
(k 7 10 0x9a93578a82611e230632292f19a88f2850ba09d42852e13f85a045ca85662b47da3e81285824cc4d5e30b67d4448e9e9b857c8e1a46d3348de31510b48d322e6a241c6d33ce23ed1b2cea5c2c4ce96a0c8d0242d1b7887321d4329)
(br 84
(k 4 7 0x4ba0f6128491a1621b498dbc49ab053f)
(br 172
(k 6 10 0x78c8c40a82609e3331026091b78c7c436469993f4248dbc63e6123e8dd449fa3624681868a0c8de31511b38883a3e52e1a9fc8c8fc6c8a9152795e9fbed0248ca4c6de329)
(k 7 10 0x11b304919498dbc48791b52e3e4d6664651b23735a8a2a10d47e467dd2c7da3f1b94a048a94b949299aa8460a361f69aa1b4b31840943151e240b3c7da6ac1b3850982a8ced2f598a0bee7e43d332328abcc57bed1b139509e22be820f34b94c3479879306468dcd4776f)))))
(br 103
(br 101
(k 6 10 0x43d1d20f2916a92c2c49529838b522d2510247c26464a52559e17531254cece43cde49d0f45cd494a130d1358493723ea223e021e454ea28d2a28110247a465317)
(k 7 14 0x20246902839ac4098e86a0c14e168f04de1a8fc250250d1f8088b78842ea32545c1fe468bcdc849a7072a24067e495a64a5395454584c7cc215192d0c91c5d229b2524ed0b2332329e2b73b84a4b290e60839ca8b0945c93a7f2530d8420e175140845e524d4884c9070b09a5a9172310691c5de21e28d1e26113b78a6442d23a994b9493578a0602b3))
(br 93
(k 7 10 0x1d6304eba59ac8b87f298ef073ec3fe0e8311b839fe48c8dc1e1e1c5012a28dbc484aa36712938a4a80d2e3e9b043d17a89851a276f140443b05321fe835087f93522b310623687529013c47f8b387a361862f51468379cd22cb)
(br 128
(k 7 11 0x11f05383906a11168f25e8fa6c87a3e9791e4fd270de47a3f4b23e6194acc8ba1e43c8b47b2c133071071f5c8831a675c1d4220e8fb4d3616a45b4d1e21f6723d967f26642c6595f171d64d91e57c1ede41c69a3ca584fc2c4fc8e66cba789ba6cb3acc3286140c1e7e3cc22b5383bae5e13330a964b1673b27e69a6c9fbae3e6b)
(k 7 11 0x1a70747c8f8a59d73983a8438902204a1282613c5a69b2822b499965e2608b3ccce2cb0913b8911ac535088fc3cff4d925598fb4dd251c51e1dc9712ead11f4958e9b24ab321e3c52ecb109a1a2e8fb388fbacaf106a1084a2f1f41cc20aaa13c532b926c92a1aa98a1c3c788975c8e733b3b2cff0b)))))
(br 151
(br 105
(k 6 8 0x1393055125254d8222cb5a890d09b86986822bca99ac94a82a11512e8f1a9a6cff152824e486d04c212ea150532142438d69b2cd16c521e9488b8c84b9371fa898226de2cf)
(br 89
(k 6 9 0x47c25d02a733c40a530114e80b049592b3ecc1538799f7511f741628b94a47dd459e04cc8d726b80abc1ac97948915058a15e4252f292e602eb)
(k 7 10 0x30516a7182cf0732a666244a89cd9e0e7511224dd058aaf1295058a80883084a0e3e9b63880c8d6e26cd7404a99727db155e22e7d8836babc419ae97048c5ea6439172e90991a6d9eeb080bacd625d4e282d722a60a9c3ed0da0b15015788f0eb35c058e2125a88cae55e63d4453b04638c735c059ef3)))
(br 67
(br 172
(br 145
(k 7 11 0xd32ec6595e6990d46d767119659862a2ab35784cb144db3da68116644847b2e2ac117641c1a70730cd50d6798a0bb53c1d179482ed4e65d3d1f8abc423f4b4b95e45878a5d9626caf32dd616a4f92e5f11f156989abc57701)
(k 7 11 0x4a55ec518ecf236eb236cb23665aec18f1f7591b65883c6c8db148db2d7743039953194555e314d7759173c48bad48d839a9e2ec16591b3c4cb10794907305e247c9abee36a75dccc2ee2e2bcbb7d856e5317097948b5305e31f75acc94a4a878bb31636d3))
(k 7 12 0x11f638d726d9eeb09b266a75a8cf29d824cc405de67c8d2ecb1520e6a5659234d8c1196849828dc8d4ebb0a09e31533c20489a0c042252f295a88b89794c7dd640582122f10f14c9234530576b30a0c960e23c52b2e462ee3646c7fa9e838ff9bc54ce759071074d93223c7f50c8e02d3))
(k 7 11 0x67848de2c565a3c33cd775841cefa0982ad2e5a650494a82c533d9697067d45412a4c17992922f5150494aa4f1282c165a9c29d6a246c547c47c2c918998fb3da6116a7608c511f0b47c8fbac85b052eb3)))))))
(br 99
(br 95
(br 121
(k 6 10 0x10d3ad621d709809258acbc24d66166529ae021ac10f3f35d6cfb8a8a55dc5c5d9258ac6c518b33ad1e28c84a4a7b469270b)
(k 7 11 0x4954a931ee495378aa521378ac5d253aa8c26f27a0a4a50442a4b1510a3ea1292ace5208f529829322a6089a9ad2506b4291e7552a8c4291a47a1a17deeb38bc2ca4949a091714b411635d21629577499287ba8c39946a51177ba3eb39a83da8c4d88d21547150b14283dd6d454695ab394bec7d91f319014549ac7d0e24b011f71112f8a893ace17413a88d2a421741428859f66da9a8652eb))
(br 89
(br 123
(k 7 11 0x16b1f0871dc8f466868b8c34745ccbd294d44191f178fbac339464795b5266a143454e4adcd63efb094cfd17a492d0be2d57329a1c2c459f6436821172f21f352022963286d050e1427d143410b750952fb2022a51540ad652126af0da468a12aa1c1528550885529495451a5f2924197280a3e2f2b)
(br 88
(br 62
(k 6 8 0x1de419e284c7c78a8292c2c18485508b7215263bd5329047c2eae1e30ba09454a4428f341183352a65701)
(br 70
(k 6 10 0xc32133510d61ca421a2ea5e2e22f574597c398be619f617ccf45847c5c75cbd1f84a0c4b8e63c88f37a127d88547d86b9252ef0c23c88b22e859193c676311cee21e48b28c734092b43d0b4266b25)
(k 7 9 0x12e45d3d0d1461ad0b45a0421e1a791d67d875a17352aa245491e458f11de434f156a1c933c8a09e512a50bea79d624d3f23f2d959f628c731175d2a488a2f354188fbac8b9268fcac406521cc5f8bc2de285)))
(br 116
(k 4 7 0x15124e5656df7150855a9427daec205f6cf)
(br 151
(k 7 10 0x10940942f3256eb2a2609092a2b575951304a5a76d309592f518bbad131f08b1d717418759e7515064a3acadbcd2715087498b58f8891cc791ac8f91e5d8b95b47dd645d150818a9745062a8ba2456d0e9322a3b9de6b79c048fa224544554a4398484c05e6cf)
(br 81
(k 6 9 0x43c9da131f176678cf9390129ebb8bbcc4fcae23351444c18f91f5dbec7d89bad97224f41424a1a3f1780820489bad6d4314347a3f4b2869dd9e4b0b)
(k 7 11 0x47c5c45de28888bbad271f24a253671f65f9f925879171d63f0b0753ce564fe168785a8ba5f23e2e45d298fc0487a1623e2e445f6cf0cf9d844a531521ebb287018b8fb2869dbae3e4ad170a6ad98249c54bb2564ae2e87c0487b3c789018b880cac7b9493f8891160c7e9687))))))
(br 77
(br 116
(k 5 8 0x1131f0b58d912bb0b56992515ac30e278ad4a4c5e5616a71204a17dc541515cc5df6cf)
(k 7 13 0x889e31f02b4b53dca4789d4a649c2c47e5230e2f011f656b3c9487f25e020a53f90135cae2a0b544ca42bcb52ec55a608fa4d6b2911547c47ad52717758ad10945d7245d5aeb67cbc47e362d495d4c2d63f43758bb33d4319e837d85262a80ad5a62028fa5c97a3e4fdf71561a1c4de2a4b8f152852c2e0247c8fc6c8bc2c85a3efb44843a94ff13b52a2b1f5d81864b1f14a4950956c2d9ea3))
(br 86
(br 125
(k 7 12 0x4598c2c516f3092a3d6221deec3115678cf10315748eb0f242b3cc1117155889da6e4d5374aeba6126a94a324fe228513e3d9126792b75ce46093975aa495a6e61c55ee8327e9ba7627643d449fc44c18f89aa7f1f294c113724f414ed83155888aa3c529dc3b915504a7272be164e494d0c9aa533f2524a50f3722e8ea528acedeea3)
(br 97
(k 6 9 0xe91d32b1d64bdde8f88f1458a83ca3e966b22a455d61fc459ae968795c048d845a0c1d5168f1163fb04434fe1dc6b43516a595847cad1f75ac443906f7)
(k 7 11 0xf724b1f24a849fe3b86795e49ca73715f4347c2c42ccf0f214d0f1f212f7a1867cbc13f1f8bac450d1f84a2ef741bac21ab145897c04438f2cf1628b2024259ea34783ad6228d9f3722a3051145d1522b0d58cad060f645a1c3db3c18252d1d16b177bcc2d6368588f7b8579d72f3a42528f5a8186765f3ad0145bde564049785351c948589719e8f15967a0e7675c246792f4edd633d3eb58f90133dded3)))
(br 92
(br 82
(k 6 11 0x2ecf330c758426766b518cf699871f0cf6997661bbc5190133de64045aa2e84b3cb10e6f77588fa16cf3dda61d695c0496a6ab161a3c2ed0e4e4c37b88951962fb)
(k 7 10 0x479eeeb1e6619d6b11264189f9d71f61a5c11b5db0cd34b894bddd6a11017991e45cc38f89fa25f6a30eb58824dd68f17675a0e2e27c75a8475ac4de272eb1d2cf1292c5d6a17d87bbac4788bcac47c7dd6b161a34428f2409de3ad3e12b47dd72f3a52eb5))
(br 80
(br 125
(k 7 10 0x176608bb304af44a8c8a894c5576e910a57445ea28d8a840ca442d05d60eb399874152ac4459461766314a6092b759cc43b0ca33885d98c5d92b4ddd6730a943b0cbe475354e53f3044ee2e95bac54aba26e9dd4545186759533946c5506f7)
(br 119
(k 4 5 0x47c79c04bb14a14a8b79986b1)
(br 65
(k 6 7 0x851fee93dc588bb455d2c30e93de56d3095c0446c565e117151f48558bcc54884a2e8d215621871f27717119a09418bcadeeeb)
(k 7 10 0xeb09fa2d62f334c7baec4fd6280b0c1ac537587d2865324d7651875c241824b9ad6e7d698c14fcbb1eeeb1466b61c7c45d099ba4a28e1612558a9445c55e63045322da62944ad1f52892cae2ab106b2c657016184de2a8f89330e032f28630e3e809414266eb10a64594138a6e80bddd68f))))
(k 4 6 0xb13044556247e36c316ad316267946fb)))))))
(br 119
(br 93
(br 95
(k 6 8 0x42517086a94c19ea52f31fe1e31760894c9d9e3c5250b9578e72983ccc99a7a26b3328729838459f5831b)
(k 7 11 0x1070a59d95712e4354b4b79c5d1f2228398241da72b20f330d33cc469325a94a44d6e2234d5b16a4cc1de260c6c959e61e289295078d91b3fca0a6a94c354226694c6cff2228789aa527d8dbc467c359649c3793f3b3cd664d46793512e3fc6caf8b90d4d61261a3433cb3a29112ce7a948971dcb39aa1572b1))
(br 105
(br 67
(k 7 11 0x1195ca360c19ac6de243d0d24695c4488a0ef122278c6e7a94a9c1e30d297119187b26e0ecf25232e7252c5bc53d2e8278c8e1a13b86d061e8d92b16b1b23695d2c368b252d172f88b1414f4b888a5c464652ca5c8e0e2ccb92567317259a161f01)
(br 60
(k 7 12 0x2125995e46d4f2910d5398b413044999e4ac3ac6d4f1125629c8f2ce470104c89967c8d6646d5e137232232b46d4ef1129869824a4cf88862a9462ab426e4695a36a778cbc2028b5694a19e4d602ad4b891a0e8fc04cf4d886a528091167c8c4d8993dc7d661cc4a4e71b0619b4cf47901445824a51b4c9ac9b22227b2325f2986a2d4f4b)
(k 7 10 0x272a5acc295164b966c513652d66cf06d88982ac91b434faa7166948f146c60bcc751664bca54e435413c52913294c458a0e6a711159a6d9e21461936b503a9329791acc6296a25691c0532af28224c2488b30b1491b3e22a525e8f9119591140486bcd0721a78cbe46182758da9e7a6b)))
(br 101
(k 7 12 0x13b48d665ccf48d929252f1629110b30ea97a5ca6025f88b8ea59d1446d3345966838671fc45e228b91cf44cd078dca562a9086a36874b8971163f9e425e6693a1e0227b271239ea5d9e404f10ce24cfe44467bc5173d0f191a0e21a8b52d0562b510f788a547847a959e0f14f91f0f13e479fc28e67a3e4e8d89dc3d1b788a0984a9236f199a2d62c1)
(br 121
(k 7 12 0x888b38bd2c67cdc4f622b9091cf51f4b91f2c61f0d05b9173d88c6c116b394a221672980888b0c4052e2972945acd0e46d7e46c22c6759d142968b59ca562a90971cd4e56a6e08b9ea9e36c125262a028d92b46c5398a59d6cc1052b14b34595b8da4c8d94123691c44c15394162a02799e92318b1b5f8b91532915b9ea7f1b05acf53f4ba6c998919f4c523e8a4f6369492986a2d62af)
(br 97
(k 7 10 0x25251d2962c8c78862a03234392b58c3c3d9232951733095c0445b1450536b187845a3d0729666b50a74c91e1e28707ba5a3e1e514f10f1958f199ac516c118a58ab624660a2c8b9fe2fcb194d6e661823d9f46b10fa0a2243de2c50ffae919445295488394ac578ac656af)
(k 6 10 0xcf1622c45b8f83c9825b53c3c314a70f260cf42dac67616b3f4d8b129c80ad488a02c1a5a5c948f14a478d6d8a2b6f180862a034b3590f27a80a534b538f167a2c26cae3583dd6d8a4f54eaf))))))
(br 134
(br 90
(br 82
(k 7 10 0x14f3d1159ca92912b21973d84ac446d0ba4bc46988b449274be9213e612a47b8d34f8f754d9c2bd5b4fe5632ca78d8cb29e468b9ec4469838aecd34d9ae48cd3538bb43cf71fe87a2d96184bb1328bc2c18656f74556741)
(br 70
(k 7 10 0x29c5c67a8aa049c92d49d2fa4a2a910c332eb284ac44569224f0b15f230a74f8a745c6c43c59cfe461ae65c5637599ebc41a71f9c91f11795a375b1f6baac33f0a745a7e32c439e68ba9e97239ec4414ecf45829da66b14e6785f59bdc6594e3887132c57a9ec2a34084ba2a8393b1ee5f59d2432d6632dd3614885d9ee699dc35a2c17cd6b388845a6c518af79a9c8aa0e67b2d6329)
(br 190
(br 148
(k 7 12 0x32cc3112d31262ecf74c84b94669d6ca744acc3dcc234d1216642e7e32e4f4906b59d2cf3110894ed4628c519ec99459c43dce959a443cc67b2cf222ce22ec8b44ac415e937d8972bde625cf761829d164bd2d2f172f75989322a2ce96a7698cf1ee97658d72cc4eec63ee7e19696a716683ae467b2d4614e659e45398665ac4619a62e45f59996f72164fdf66591549d162e4739da8c8a81)
(k 6 11 0x2c2e90f19792767825cb3224cf51c9e1625e2cccb93c45ef490cb878278fe878874bd2e5630cf31e6d3978a72cccb1a66591710f4b59cadee1e628e2f2d8589db4c538a7458a759bce2b41))
(br 34
(br 64
(k 7 9 0x49c9dc7d1551ce41a71f9c91b48de35911542cf7598c529cf7698a7314f71ef17658c5196b116691cf4979ae59c55e74115e53853b4c97abcd629ccb588fb34cc332c2facdee42cfb32c619a68b0e65cced4729)
(k 7 12 0x1267905dca5d27b8cb5892e911463dd86990a33dd7650451c45a6891461724daeca34c8e9282f748911504f29f033d96b13c86594f2319653c552229c5d94e629632327a7b96297252a0c542c62294b3ce22c4f109b9e851c2cfb3ce723ccfba494f1114e26cd729e1635ca779863146f369d05128b1e21dc519ee7b30839ca43dbdd224442694f414486594f4106b45c44f2b3))
(k 6 9 0x8f840c7d15a59d3391473c889588589467bdc4599f669859d2cfb5392341d976140ca44b9121f479225660b34cd6cbe09b44a2ad39b8812467d0f79591689538f71e47ba059741)))))
(br 84
(br 88
(k 7 10 0x57ca421e9b22d967512965909177298387322c7ba3c4590f3dd1ecb599f41eeb70dea30459f56f5b598b313f61a8c3dd667d5388b2531508f93a1e7b986b341d968d034a0c7d4788490961a6ce227621f598bcf448c8bc6e7b1146596a5)
(br 123
(k 6 9 0x4a48ca7230c17d66fb94a84618c332d2e45c9a9294d62efb42d6623cb31f6831c49ca32cb52d8432e364e4994a6163149a94b97acc4bd864652f59cfdf711)
(br 81
(k 6 9 0x78c54599970b1961bc8759aec3488ac6d224fd8623691444f12689d90f1b0a6c350a9c48d1b538758589329e5207f9dbc62aad03fafccb8583fa6c41afc8bb2d76a5)
(br 95
(k 6 10 0x26e7b20c48e2278a2c20ccb859fc22e4ca6cc38d8fb30d5e3ec3ac2d16c5019623235784f6232322e21c999fb0cf38da9c419235381d4bf233c532445072228d29596bb)
(k 7 11 0x599970b15e22d6622d96c5059d2e528fa364a64638a9c2cd4b858b353c4429d6623691a9d96f1061a361674b94a2aad49891abc8abcc27b2b5787d45acc48d2b57897a2246cf636c3538418a6af0fb29d5ef312e3ed5e17d16b32564ad5e4588ba5a1e4bcf127b118db0d8a106539ec5390714f1b629c57687)))))
(br 105
(br 62
(k 7 11 0xa0a2278cad1b1d2184798888778c8c43e56444e93c646bb079569665d8799ac7907591a76e953c7c798f208fa9cee4ad167574c2c5794e5995acf095a0d4247ca0cad4e2c33b33c67c455a4bd1f4ad66f7)
(br 69
(k 7 11 0x196bb1ee67acc50929212748e233de323ac926a7142c513d918f3978c529c4ae770b3dccf598539972310f65cad763cd86a513b978a7c8d2f3fe523fd0f0fe29f5953c8c9da5279cbe2a29ca30ea94ba616187291718acedeead)
(br 97
(k 6 8 0xf728c889e28d0c52ee462ec978fa56a114e798f70b795a4ca5a4695a9e520eaa3297290e93f8a751c54f75689727a9c9394ba847bab58a81)
(br 83
(br 73
(k 6 8 0x47d2f25e4a63f4b03bd3c8fd2c5b8af51cfe530b25e21e7e4fc6c3cd293c9071b4a5439414a5ef2b)
(k 7 10 0x4f63691a7c2bc4b26d5a8114a2348915a798888d246cf1d5e228ce950851ce4f113952e5361091d2e53090af749152c3293c8a09419dc5491ca546ad25ea0b15023b12321d4a2b4e22948593d91a35e233c8acec9da16919231474bb8a13293144a5d24edee57862c8ccf455293c8f333d2919e26e2b3b51ab50359))
(k 6 8 0xaf2cc59a944ecf38a93b4bd2d24e524a52b85ab4839298f9072cca55d8b3294b9030a52a39dab59e2cdef09)))))
(br 93
(br 82
(k 7 12 0x21f4112f1722e79b0c47d2383923090c328eb667bdc43a2214f1b7894226cbf2e4a0b2c9ec6c8dac7093dcc21d2a12fca732d229f0910cb9d8be613593d3a55e2445c996618487b24433d96611f695d6ca0c65eeb31661e6fb26c959234eeb614c7b3ce9eb32f8f73a50621cf3246e953891bfc58c3c58b3d968b)
(br 70
(k 7 11 0x21e67a6c7ba847ba9c4d97e3dc36922995c93d53891444f165a7c25d360789c50f235389f2c596197235f8cb67a2c56e5288885bdcbf17ea117e7bc4443bc5322b62bcf7419734f424a73d8871bc88a2e7dd2450a7683122a75187f9848728cf71f645ac596b3)
(k 7 11 0xf113d78acc14c7b32d6613591a9dd227d0724e41acd7e9112b48d5e84a365f91b2528b7495b14e3dacdeea119613f072cc3b9262cccf283074fb2cc22cc59a0ecb48ac4439ee1173d3de2221de212b7ba7c919234592d3dd66611163dd67114c88b28250e72f714ebf508444a4c5c95d0566f70a4906b34cafd22c5)))
(br 81
(br 82
(k 6 9 0xcb1871f42c4b52745d3b65bdc45e1608730ac484b3d964edf69f0f10d6378a6b13c8859eecb4887bae41d51e4391acb30acc2b66e244f122a93ac50645418676f733d968b)
(br 86
(k 7 13 0xc327e79a36a71661362a9dc8b2ccea79830a92e915f418bc2c619124b8fb32d66f70974ec8b388b3508b31626f29c9ca4e8b3c845c4429e9693a04a1368c3172619367722cb330ca4859963cccb8493f53b3c9da72187291867dce5424643cca5624bc8d95945cede22470f13e7f1549792387a2c18420cc35d3a85fa2ca724661b2cfc799234ddf685abe8315)
(k 7 13 0xfb35ccb2bc7dadc50996c31f6455e691867a47092bd1b2790f3ed1b48d3b3192933d3b9f88ab0e2ea717e9f14e3d878a9e4635ccb1225796253de6a7142bf8a885a9c53996b12fd9e8b10ba78b18490b43d3b8b8871bdf622f0b1eefba491722c67c248abcc3dc8ba7a2f0b162859eefb41833e4e879ef176592310f79a463b1ee8790b9f8912171fa594b25d159dc5d4eb3)))
(br 87
(br 89
(k 7 11 0xc533e5e14e7b9ed6c4d88b90f91cf4489432fadbcc9c848a4e2a505114f58a45450cf54e4a453d04ad94f357bcac1754227ea7948918a897a0491629116789495b9ac9c48a132f7bbec55d3215d9fc44f13c8f1293275f927283290509228d94a6a4a67e23e4f177493529e8f111a78f7272832b1328bd0def0b)
(br 121
(k 6 10 0x4d94e7dca45398b410c5a09e429e5633d157da1c4787d4d93f455f6041976b72f137234ad4eb1048c554e678d727e97bec7120c88a9cf219e4ae2aa7438aba0cfb26c576466792e8aa9d628b)
(br 97
(k 5 9 0x11e25e48e7a9ad6d4f1b0ad8a96220d8a1e33d2c54f2b14e58939629ee8abec4197e8b)
(k 7 12 0x2527d266a7411d23a4e71722e9f14e3a94f27b414c87111e3a53d83a062e930abcad373991b1e467ac4bf9191535ca749a2c2867a284937b9620cf979cc9ea164bd8a49d622c62a4bd9e49ccf455ee8309e2647b3993d8da4e7b8918aa4d0222e8921653c8ccf12f3dd27390b1419272712653a52859ee1ed2f679cc9ca824a5414e5424894158c5516fb))))
(k 5 7 0xcf14ecb0a0cf65647c9fa9e463a48b8e94ccfe16b30b129e464ac8b8789ea9c53ac636c3)))))))
(br 89
(br 154
(br 120
(br 82
(k 6 9 0x49480a165d8bb0fd633b12543e022eceb8fa1c3ae3e17651d443993eb1226162ecaf28e031720229819e2ea3ad8a3858a7c2da6cf)
(k 7 12 0x87092c1d1f43d0e319533d2fcad99619ccb5482fd364f99d7624c87a9d82b111f42d1247d0b45d2628c92b4d9e43c8b10b8b91661a5c33e1e22e462447385a8c47e2eeb58a14247071770f0d3538a34588b9d8af28d9f0ba78a347c21c796995e4ec67d2d47071464392367c3e4a43d8621c4b89747ac457ba48f8afad94b53a027588927c7385a8e2e8d))
(br 92
(k 7 9 0x272792769753b4c25d4e6790e33c67c2dd2af10e58aec678b1518611b576a5061a8a221d285abd2642437a8c873a57614ad306f40922af678d31a6579ac69a1ca3808fb23e8bbac75a0c8597675c1d6285)
(br 148
(br 86
(k 5 8 0xbf10b404cb29bdc3d8a49071774a8c406b242d7e42dd229f0b3ec7da2f2b7babc0c2a392a12d3)
(br 66
(k 6 11 0x1d71721250d578b8d33de9e61a0d071d253d7e7babc488f750962244b165a034520e578f717e7380996531a65d86f21d462ec914455e2026d2bd035b)
(k 7 11 0x7ba443dd22af0f65f8bf508cb58aec29cbb4397e23c45b2d627baa4578f72bc35aec92a12d33d86f33d9620240abc1e502d314e7496252d4353dee97478ad94e9295b80c8c929f71f1093ed2529d0247c39d3cd70b10250a5aa8a7f072b69294b859e62be463ad3f838a725c6f35c5d468d)))
(br 71
(k 7 11 0x12729c69b3c9da4e4ee2e29c69b3e47011a675c7c51957579d619f4f1d33b698ad1d5830b2869194385bdc44465c3c50d47177b87bd3c28cea1f562cb08bbde56a71f68bd26161a67ba9e3e2169dc5c8bd0c29e1e85cad1f80d1475a1e3ac87a46d324e028f8c10ad609d4b185901424fb7b90924a80b4d9f53)
(k 7 12 0x45c28d2258b3c32e1e888cb28695a0ceb8bbdc33dee4291733d1a3dce93a895a0d630b061d0e1e939438b842c5e570122e2570f45dee544518af33dee749d6168f832d2b3adef171970f19e33d070b47d622570f09f4acf7578a751c5c3adef1f8090f3dd1f10f3b8b12f8e92c4a33793f0b14648d1f69c043a61612325425462030969b3ea681)))))
(br 164
(br 148
(br 90
(k 7 12 0x122e913b468cf40a8c2571715f0b40bdc93854445d5e9e6f146cf2ae9f8e928e4eaf858cf4fc972ecaf0652e4de43902a30de57946eb8bd6c23c7bb3e161d35752cf79591511e67c2e4e5327e49d071471742d1245d0b5392728d9ed70eb83845d2cab9ef2b0f7a5873a8bec544c24887b8552a5265f40bae2e1d645a9f4b49e232f)
(br 86
(k 5 7 0x1e29725e3a65685abc8ba1665a8c49452cc278d3e16d30a918454d2d17858a945e56f7)
(br 70
(k 7 10 0x22cf710b789ee971073de562fc78ba4f78583c952810ba7ba45f6af0a594b35c5de629f271528bcfd2d09b1ce2e12351a7d2e1629cf714e7ba05f6a310b41d7e7b857c5c95a774f4b9171ff2b35aec959fe838b0d3e16d3)
(k 7 11 0x971113c55e22c2a8f278c5d2e891763ca64759a6a7916538bb25eaf7d85dbcc8932e2e91117809177887d9d64d1d50e3ed1722cc35faa4889177887949c3ca5cbb4c845de61ac9375cbcbf2562bdf63ec25cbe5791f1775a16f7488cb1f685bdd527d))))
(br 120
(k 6 10 0x13b0a341e7693a57154449d8875053d176e995c3c938a7c9d9f0b1718585dbae4a0895197f0b9688f22a11eaf62ba65717)
(br 127
(k 6 9 0x5486194eaf628e95d919475ef2b1195d860b4d278acec49d25b887547493c444ad27299ae60d053249c69c96770b)
(br 92
(k 7 9 0x23a891a6518875da94679ee42d2b539a60998eb4c7d92f4ad4eaf6290b5aa0443d176788eba616475177b90f45d0b4756a464749ef1d62a4416a3ccf6563dc3adee991eeb593869b14cf1d616b4b7dbde5f11)
(br 71
(k 7 12 0x10b14b9290b96c5c32ceb8089da8d9e3ac1d62efb7b8a92443ab0617270cf93a1e978eb4be2229cc533c95c04f78b92529f2b29f2745c3064f3b85d1445e02628b52bc97a2eeb498d36790f4548ccbc45952659f675c5dee3dc8bcb4a7c9c51c961611775a7695c5497a4e95a2f0133c95a2ef70af3064e45e5a28cbf92c2d5a0b57591557a4d8753)
(k 7 12 0x85a229912d85a4487a2e85893c2d17808f74be227d0f742d22888c32571780a3493a1e4ae5e3dc938af95c062e3dcb2a2e7da9f274b5258592f3dd07126ad869947418099e2832b7bc3c10c6b33e7715054a2ceb22aaf6292b49c87aa4a380893a8d9e1d7271232d15e4fcadef1719e27caf8b874c3cf795874abc87a8e4a0c557ba45793e67bdc33e9ea393c2ea681))))))
(br 139
(br 64
(br 148
(k 7 13 0x4fd528b0e96594f8590b9f82fa021e54e65aa6969712b2f9969792b42cfb11ecb54bdc5389129e3e7b8f31ee53beca79370b9f8fb0e70b32cde42c50d4f859f6f72026594e5cd2d1e0e64dc2d9ea315b7993f0734f541aba7ee928ca1bde16181429533d1d3633de562b73d0a797cfc979467bd15f6af12212b47ac52f3de824951f16265d6c0ba97589ef2ba285cc7c48c96962bca5a8cada56972a67aeb)
(br 120
(k 6 7 0x13b474859d32d1233ae2a28cb185d0415f2d8588ac7c44c95d612eb195d442a48ba5897588a0c8d4701)
(br 162
(k 6 7 0xa311f53ac495bdc97a7a32cf73a97158c2458856c962a2bd8a56c42cadef411961ef2b578a5a4e8fc2c93b2d4701)
(br 92
(k 5 8 0x2a2910f7a8a024bd1d4b58a1cceb9eabc4f5ee41d62a30e6579464be3a1748d9ea12b5)
(k 7 12 0x15725a9e8a7405474b20285c9c58862d067aeb0eb48e8252e5a52e7af7092a8cc1ac87bc7c419973d8487595f5b33d1f10665bde3222c4aea3154f443cf79eaa48aa8e020e645c2cad98a8590f80ad48598a17ccb58bacad8e98595b62abc8aa0249c47c944795e7585a8c808b5304be1f695996c13ac75a8d1e4f95b57bde8353)))))
(br 84
(k 7 11 0x1f465aeca74550b21621657010b1a28a79ea32123b0cf6222a73d0b128d974580a3c2362a455018e8c596bc47b8eb9e845bde9628c8b9f862a3e53c8cb521675bdc7bb2d2e0cba5a5c6292653abc65bac7d9d665bdd862165f20d0132c2bbdd5b29)
(br 54
(br 120
(k 5 8 0x42d013ac970ce6097ebb28a47e5a4741ce97294b527859d6a3)
(k 7 12 0x60a0ccb4048c90b10ba7a56f7a08eb14ea3888a3808489424ae02851426592b80a34e7450be4795b4b83ceb695c54459d6971cc3de56244a1b6ab61ef2b80a155e40443ab43791e3ed0b52d4e42e028d518a7132af25d772918a7b8f74887b8d72b0e70b252a2bec7bbad5e12e43bdc186a280a954625aa30af80a233d0852028da2895c05119ebdd76b9))
(br 174
(br 120
(k 5 8 0x295471d48c75976458f2589d32b05d9f5622ee569d9d725)
(k 7 11 0x2027ba847b976809648096240475ac48a7d0a5dc67a32cfb1eeeb1d70b0a38094e7bc8e8223e93a8ceb9d8519828332c6094351c048c8a380c96a610157885bdcb1609f43e8f23dceaad20228d62851464261691a2a3c8e830a769eaed4a27a4751228cf3010e6448f3115a9012c415f2b80cf525146978eb2ed624bca8cadef1927e7b85d9d6b1a28eb48c57cae7b112a280c750ab9))
(br 44
(br 184
(k 7 12 0x2c48514615aa33a6162bd266787d28c9758825d1b454f495cb5ee8f0ad3a8bf2c4fa1eeaf11530a8c3de0265a5d1a0e643a8c919ee39abd0a1f4992028d5aca44c8bb28d4a20258a5d1a3acaf21ca308da2a5a2032b9ebdce942ae433c934285dac4fa2ece92c496a8d1af1)
(k 7 9 0xb12352e7915a3e897469843e88513f80ad652730b17590b879457b8b140456b069611af72c52e8f0c22d4973c8bb2a23ca5d1a25f1114657ca45d95e7bcace942ae4ac93f52e524fdd60a35888d5dd1559918e952e56f1))
(k 7 13 0x404850c1589f41d5322fcb13e84b946b112e1954661468994285717e6794e731ee51a5d23290f7398af3de2aa585a95e45947271628514661568af61830922a310a46865d0c95d3d4b3abdd2e8f0a330894906c54887325c74a451a256af28ce912949d2ba290112e619ebdc518f74bac50ab90bb25d1a304fa27c97428af5f82148d4ad5f29495d21943ae4a4194e5c98546f1))))))
(br 149
(br 148
(br 84
(k 5 7 0x61bac53a2c26a0253abc29de24fd4b809e46192e52ca7d5d162167eb102fa2d0af7)
(br 64
(k 6 8 0x29c978fb588a0cbd6aeb1f6215155abdc7496a21e964bd1f7591f544b8d3dee970875c94e52e0240682a7b4c4fc92d5e1610b1908749c565e31493749eeaf)
(k 7 12 0xd32bc2d53242cfc48ba425d76b10ea404b14683aa5d22264af42bdc759ee10e852d445a843ddd680a6442ab5a613d5710ef75d8a2893a8cbc42c9378ba41728550a02f757853d1fa5a1c46ac442ba4a7bdc53e8a3dcc32d6a2a5e152e59045a5dd63a57629da60e64b893428a78acbca0ba55e0a1a0a0cb929ca0c05ee6d)))
(br 120
(k 7 10 0x445412648a901a091f88a1c9191a2146990b9fa648fa34d652d2542d0fa086194e6303e97cd6990b22648b29cda54a1e233d14a43d8a8aa16e921e22c972ee468588b4967608d43cf62225cbb4450b0fa80c3e82b1)
(br 127
(k 6 9 0xb153c2c6294e3a616970a958c9c27aa9538b13a6170f0b956ca7628e985abc889115056210fa8cb5d2bb04ca168547e7210e8b152a728a998c85a9332d1f682f7)
(br 92
(k 7 9 0x2770f42c3de1e1a6813a442bde173903cd5f5162842aed6225e8ea65ef190a727a7ba657610e8511aa710a99698438f28d2155e4741aee2a9cf56b0127e0d343cbd4ba8a722bc5da9cc308522479aead67b11)
(k 7 11 0x57c551f42c7591669c049ca02f71d657b0c127153dc7bc2e724551f3de320b51eea987cf41168727d6b518082c6b70f21f010e92c61f0b2164061ef7a0a044961e858a11ee811ee3dca7508a73dd030f142748857bc2e724ee321d629cfaf718a0b1409f5ef0f1627bc2e822c48788121e7358cec2bcf78a8811ce1f2f1ee8588187d060345)))))
(br 64
(br 148
(k 7 11 0x23e83b4c3de121253094ea32a633231462d52748e1208748d4657c962af3119938f30f74899c5aa8e3e2a52f83bac579465a8ea2c5521e43aa8cb1848e94068228c58943519ef09162749ee51d3e8b0b16a21cb129cf75493d20e8ccbc8aa0e51616e9578438deb115e37c2cf729d46fb)
(br 142
(k 4 4 0x1511a7011ee85bfc809d2f1)
(br 160
(k 5 9 0x46479a47011e624a809aca7919f715119759f6f70a33deb653e4e1d6470b)
(k 7 11 0x10b495510fba88fb1471f9dc6493a4648d0192925a883c63f3b42d234be7365080a2a67c9c33d4658c9429d015189119c9728d631f9d93d27b272d63dcb184cb61611f53ce4679627bc2492c0445501519ef1991dc41e339465451464b952a2c2e3e454758cf3ddf7199787d91683232b923e7888fbc62a84a32a716a8cc064759))))
(br 84
(k 6 8 0x29c80c2c29e461ef3985bfc4751f7589985887186b129e46f114e3ec8b589ee3cc2d6b70b4b84595c7ba84f121301568fb1f61ee8575a0c8f9635b29d8729)
(br 54
(k 7 12 0xcf25b0b0fb7b99e85a0ca712775a170112e3ed2244469a84a79f6912f89128c42cf7508fb519cd063ed0b28cd35395b12e39c2603292b62535b85894c2d4eff24685874c2d2e75896a530b0a7a7c8d1f69bc434d0b3adee44488b4d9e34c8ed76022bc75bdccf848af28c4bc2c8ea3294b4d4e61888a52af28df6b9)
(br 174
(k 7 12 0x2227dc9c33df72314e80a4f0b2328e8889ee58a8d4a4951f07dbde332f0d38f9ee80c8c80c741d71f1d6f74c9863ddf71142892a3b012469391d8fa5f115aae44ecc18585a922eb34e3e22a8fa1c5a8872647b3ecf4b191bc4456464567647616ff)
(br 44
(k 7 12 0x45461a5c25d1a3e98480ad46288580880a14b5949cc56e527b92985bfc5196a2028d4b9514445aa4b0142ae416b1f7584b96b2985a46f11323e90a234ad0e6af02b9851aa30e69721430a02b5948b13dc16329adc2dfe24c589f44999e9911f42eb68092392a35e22d4a512e8d216439467491f53d097ba157371)
(k 7 13 0x14f85c9c7b8a36794e58c8c3e8a34690a0bf28eb653c445f9ef014c8a3588831f4749ee51994679ee539cc1cd469748ca42c4f729e460b194d6ca785bfc1f5321330b5f82361691a5d6222b2313248c2dd2f10a3308fb1eeb548848bdcb1468e92468f9ac358c2f718692ac50ab9))))))))))
(br 84
(br 139
(br 101
(k 7 11 0x4b9d72930447a7a23c4ba1f3d53c446b8974792912e609268fa5c04a58bb4f94346e1e29d1ea30bb3791b8787d3153e14e5f2ba8da9494c5485a024466646d4ac127a9491999bad1eb1236454eb9484d62280a32a54545fe7aa4a32eb27a475353eb051ef711541e5222a60a2e364544a63699c1ce63dd1ebf)
(br 95
(k 7 10 0x4893652a8c2bca38593f4dbcc8a91e22cf72b652fb2461cc53c8d360ff153dca751c6c99a028a8578a37bbec9b22e5222de20fe48d16c508b38ac426e4639a9c9ea9239916f78db0c609234ce2a9480fac139ccde228622cf7ad9c49ea9c41cc139d2636bb)
(br 107
(k 6 8 0x4cd2d22a30e034922a839d729182808c33ae233d053c6de61e30f1156294f1b6189f75a1c78a523ccfb3ad268082d637153054ea3)
(br 93
(k 6 9 0x20cf708351a848d91f7887d0a5455078d9c56207f32c7d469b252788839c6362471b7b8f71f71b51982a7)
(k 7 11 0xc523c7ba9c2c51e53d4ef304f66ec5418b13dd1eeb0fe4998a48c73538a758853ca5497bbec788a788a02137759f5629b0b54988b28e0208394bedee24c0be41ca5f6f750843bec7588724df65f1d625c8b3ae524ade2771f6759ee83628b131425c329fe524a5e2b50a38f8889e28728c4a4e2b127b013fc8d364ac28e469b0af3de52fb1ee509076293f0ea50a0e264bf297dc6d4ec3)))))
(br 149
(br 123
(k 6 9 0xeb1539ca9294bec758837dadc94860d25297da9c0befb9498a3fd2953aec9ba364ed1e305fe53e52cb)
(br 88
(k 6 11 0x94ad4af083ca56ac30f34193614f798c68b47838ca5f620c41e527161b144a5f6233454a5e61827d31586a726a08f43e7a21e7d9abc48a8c187d160223c75b16322aa753ce221d68b07f83c6e52cb)
(k 7 11 0x4d9864f447a4dae4f5964a49f1ae7dd254f1110b0eaa73169232c4994e27b1b41d8ac394bc4759e63c52941d861f48f22279a534b65c041e69b629263cd4e20c8f3ec7db142d91579a9d5e455191d70114287a3280d1431439a9e231b0d729e3624cc529e22314a75090780ca435e2a80883ca4a4c458a3154ef1618ff46c61932f12527fa3678b1457a3660a9d7687)))
(br 159
(br 95
(k 7 11 0x3acf321247519446664451579888b143aa9df648cfb619cc91907999e62469b1163d94e737d95a41c7b8fb53a8420dee1ed8a48cfb53c4445ac5872921613e399173330dd6f12469489b799115253330c52622fb8a9291f7491464d9170b3a87d9cc9b094bae668b2b6a4b0d8a30c628fa8b0e29b588438ea7328c3a90e4cb0d4f1b)
(br 107
(k 6 10 0x44449ca46290749bac8d84593653c6e52c33cc8d9d6253157986294f1b1f609a2f8e2c529e372961a1c2d636619f64dc56ca52616aeb808399295ac6d4ea3)
(k 7 11 0xc307bc7d86770fa1d6f78fa0c11b28e5293106f761bec1e6835b929041ca5f6f761a844189322294a0df61298d82fca5d707232888870be9394bec1ef19445297da0d86c52863e98a445f6588931e2246813c50ec520e518ff38ac5869b0c52c493142a3859190f72308739c6c1ce0f297d894c1c4dc8c1ce0e8fc6c5191910f118d87b28c518e70794bed86a7)))
(br 83
(k 6 9 0x32c94c2cf32b68fc6c8f91f0f3459f636c11574ce5204f9eb0c27a8c9f8dc1c619767b9371ee8146df626ef7186a35091e26f09404a7a3e43bc48d93b4f60f293e828cf740ca49ba3e47c055b23)
(br 101
(k 7 10 0x42c23e970121680976a311b0faf13a96723e024a445c6d76bf0be479f68390946dd641ceb4688f5292746c93901918c13ad078d98c4d9167510922dd7293eac49ba3607f3e8bf7dbae523ac3eb051ef7)
(k 7 10 0x8310175a3c809629b0ad7b962fb20e3edee28d36bb107809ee20f013dd4243c80c8d0747d36c32021870151b5c9b8bb2c6363dc3eceb1b17679b04478f72c636eb8888fa36bb42de23ecad1430946cc30c33a93742cf745bac998fb30d62284fb4cd77079483dbcceb142bb24641ceb94c24918754a5d68b23e91b0e02bf))))))
(br 79
(br 139
(br 93
(k 6 9 0xfb26ca718291a66bf0bf32e869e8bf29e231b0b14d9335391b4cd7ef127a4889ec8d8a4042026d35cf48f9f6f719e36afd1a236339cc33a4c5f94c3f90e0ca6144a8d4ab9)
(br 101
(k 6 7 0x7d99ac48d88324d1e24eb156b0433e4e11ecf608cf568388b2a524e4390742a056240480a9572a3)
(k 7 12 0x24e50deebf0fed70f120e67962735788aa6c2e56274c1c74b5cbf499271e249d1ead2e4a7a4ebf51c2c49d1b106f76088aa6c16ab1162cf4d9cc33cf72c4e62c4cf3dd023a4f749d72830c58d8c52e5621378ac6dd27ba4d5e2367bafcd714ab951bec3dc40c55f63c60e23cf12e454d1e5cbed9e16a60cf48a953276f167a8daeeb)))
(br 154
(br 103
(k 7 11 0x1e2bf266b926650e1e123092ec52b042ecfaf191b2c26e463a63ed30a1cce221972384878c963eeb14669860a9ce630474ab43eac50208356b0448a8c3a55ad3478af1d2bb5c85fa2c32d625f9f4a778c2c2047316274ae55e2e576fb)
(br 67
(k 6 11 0x88a36f757bec6b8ad2c57eeb0c13c66649c83cce0253b2c53b4c24657d5783982bf32ca78d88b246a72667d78972bb)
(k 7 11 0x23eeb0f1589ef2b1465dbec29d1e2ed720a346aec3eac5e3230bb518bb748af0a73ebc5627bc6c172fb35c2e522bf75860ac5963dda646ccb0858dafcb95d8cb0a89d31b83aec5dbec3dd333ea122e4b12edf6eb31d7c29d820c1858c10c260c6d4ed3748c13c423d5a305970b1a7015189b93747ab447982a77b89395ac10faf15884d94e730589f596f10b128ce952ae5773b)))
(br 123
(k 6 9 0x57bec23d6e5cbac8d9fe46cff2fa02505494058a538fb2d48ca02995caec20cc529ce616e830c14568aa7408a516a80c542db0456bad1ed3)
(k 7 10 0x6babc505116bad4b91a6a716a26c8dbed5e2bdd62e48fbc51b266ff5d9ac759961967f29da62a688bfc48e22b90fa46bc5768711b1025cabdf62e480972b77587d1e24094ac1658839fe78a6c283073ade2cb2e576b1132216af7d8c16591b1326291b3f9271547c288fa504f14cc2da622a9b3151b1234d996ff1155a94a5258a1f596f1091a456a52ae576e9))))
(br 64
(br 87
(br 125
(k 7 11 0x33c41926f71ee5512f3cd0649a3ac514e14f2312653c1e5285897a9ce9678b929dee73074cfe160be75a856226cc324d8a3adee67a1479946305261830b24660bdd07272922b33f079a9d6a62d2459d467bd16524f41fd4256a8c2850ab13de8315)
(br 117
(k 7 11 0x9ea5ec525e33d15285469b12f4f58a4f54122ca0ad50a42de22a649cbe2a8f18a4f4b14d8c545462cf44ce3214285949e25cac45cbdd1f2b0d63e90b2c515479515054224cc362c1c6299e498859e878b3c5ac5546d7)
(br 121
(k 5 6 0x18ab923c6095b4b91b4ae2aa71121e4b14ba2a9b09b6294e454f246d46d7)
(k 7 10 0x2d62aa1a3c3a62a06d44ba6b6a71126084da9c898ab5c29de24dd3d137498ac1c41d157491250d072c4e93986b0a723d1ab120e60912e911ea1bdd2626c60a3ca78e9ada9ca18ad359d260551508448baa7914b547c1d470b08aa84c529eb612662c1caaa923067a0977492eb6a78d8a1162808b13a62a8f0a4c551ec512946cc19ea9e56c3))))
(br 81
(br 103
(k 6 9 0x4191547ab41ae76488b5258e6a711e56a6c4d83887647ad5aeeb06b488917490a608d74f50913352daf295a92526c94b5d5acb)
(k 7 12 0x2143ecfe3bab475a0e7dae49b0a7a3f23306964d8e98d84f7da9c3ed4e2868fd2e0246e0e6091b3ee2a2c51522afb2971f75a3c12926f418a91b3ed4e8956883c044f65280a248d91b3ed123ed82a75ab5c838f7609d624f0113d589537bbac43a12c1478b922453a0323286479d26bb061ecb))
(k 7 11 0x23d96b109b6299e658eb11e4d91f284c50ba8f75b0d622568db0d4e97085a7a7b9cc61a5c99a163a67a8b53841ac432d16a70c329ccb7ba4d5ac108f3ed2624d4e1ee43c5453d75a3d629309e33ce6305eea70937ba5d9625245b1422a8b25eeb628c1454fe58a3c2f82fa1cf7568eb5c91b3ad1e304eb65a4c3b8775c8c52c51e65a5d86b5)))
(br 120
(k 6 11 0xc30af95b14216af51852b1494a6680ac5868f09bac5d685875abd9e43d865da6c0afa7a8e165da9c5262a2bc2be2a4dcc12d59ea375846a0262ad4a361b5c26f15306361465d53e16bf)
(br 71
(k 7 11 0xcf65ac4266b119e4cd62a565b047594e678749eea5099b06ba1e6a5b8ac596b507ba9429e7a7bc8c5293726f5358c55f618b2f1f6f726eb17588acbca7ac5e6af11219e57ac50a1013055e4d9d55a4dccf19e80b5c3dc186c2cf9d9333dc35b3ea6cb52a8c5696a2567f22a529ae022bceb6294f28a25ceb94cac6b052ad6567f25665ccd62c3)
(br 141
(k 7 12 0x62a2a3dc49b14beaf137579769b0c52fb2c5a9825d93f2126d12e5dcd4488e960d249f911ae897294899a87114679a46926093d5ea70c56185a9fd4626e45692893155e454398f38aabc2be2aa30a59e91127f498ab054ed70e6519254dca31534467abb918444a19ea4aa4d4c73292bb12236a8e2a284a7266b12b582bf)
(k 7 12 0x2cea79f6af19ecb162bf182a70fb5794f3ed7653891aec8abed7ea11821e6a732d6a2d433cc185afd4628c75a1475c555e29c65ad4eb2bce7371763cd5e30c7d17667bece919ecb13661b5d6a136af5686789130c572b62aa30d79f8a3454eb30e5e1d6a5b2cd767ad44b92b4bc999d6a38aabc678cb5faecd62eccf26e2a65195179a85f60af2f3a4a34dabc2c59ecb17651afd0b29))))))))))))
(br 98
(br 117
(br 144
(br 101
(k 7 12 0x54a362a60e2570141ebe7f076a5c4bace762a4619dab39482049d2e5262e52f4b06721d3a126671266f5cccc438b94bcee2f1f1415d94a4d9474ec4dbb57a08caee8287598c354bfc5888b5288ba6d52cf)
(br 91
(k 7 12 0x48c943bae424a7ba45fe3dc975cacc8d93abf17e4d96737091cdd36598194c64ca2c4d8e6bd5fc042e6562f5422165eafd361164dc0d5e24c4993b81c9445a57334eb5c61a4a99861ae43ac9497a5d66504809733309b2cd2240d3b255ec1c4d809b97d26528d97c498ff3717ab948817cf6910be9326c4daf494a3624e6e8b57831afc978c6bd186136af0ee7f2e9335fc0d3afb)
(br 76
(br 89
(k 7 11 0x2032f41c1232f8c97c50cbf8f8459761cd22fba488b25e9fa865725e839ce0329151566323783baa36f0ce1949e930778cbde5e1eea90594ca878ca463e5fcdc9da6e979555263e4de0eff033cbd7641d1f3dd22095d965e7fc645465f070ba7bc7d2eb9)
(k 7 11 0xf24587f8daa446e568390141cff47d3605d5e9fc838831de3e975cb4c23e975c95217ab925248e6e52636a94db3c20e775c88397c406527f9dc7fa0d52c30ff9587b93b2f7d9293fcb98f89d24aff2e60ebb081a757a4584ea37192524ec04458ff41bdd52bf))
(br 61
(k 7 10 0x33c3ed9e6186f1dd0747d769d10726da647d075d8915f8c32f572a12063b916136d324abb2fd7aa50837b85f2027723e4e8ff7ba0d8611b7da6d9e2530127e8d901459cc4dd16f75faa44666e3b5254d878c057e1a71b40dae18729272a924abd8382e522851062f9014fe528d8939baa4299268b2469d8cf276bd5c8284ba44d0c97d26522ef294ed239bc0df6af)
(br 51
(br 89
(k 6 9 0x10709348a0e25e3e25c9b80ca4838a527725122ed8fbc42bd4a3b4931db1f3dd23370631bd3647d2e4988baed4ab9)
(k 7 11 0x54c8fa0e15383a3ebd4db4c29477172d74bb3c25e0ec30a1172529364ecbdf6172a127420d7a3ba963e2069d294b983aec0735e91691508832ed4a30d0322c7b897bece6bd4eafc9b97e15392c5d036b8c30be30cd6810ea1ac18ea69b92af60e20c934dc1074149a04585064daf5f6af))
(k 7 12 0x1431863fd671f17654d5e2a58707059bc4ff1869d8f93d50c9d7d84acb3a0bfe3283045a6d9e106a926c21e328b5f88b3dc5f9ee915983e922acc64598fb071164196649bed5f3717e3e942598a15647d17a1ad029157c9467822ce66f17a9d5f8929f65fa7576116a91da975989bd748ed547d9172326ef757c043dd7608b9760e9761824df6815788ba5d662bc7da6d7ab9))))))
(br 124
(br 140
(br 88
(k 5 8 0x8551449936479164bd444d823d0242ae52e610b3428a2a04aa933a29f51e23d96a9)
(k 7 12 0xa8a25762e52e07fb2d0ebb17265a5d4a22e7f8b7979ac47d768716ef705bbce82bf4e87b1665fa3c47b2d526115e3fd3a0ba9d1666115e59aa445d3a2bcba5cd465e19c4baccaf2b456c5796737a0aa50e172970af41a7423c41a6eb311ecba0aa5ee810c235d52073176920c28926e7316e5797683819785d93757a0c5ba3c5d9174b91623d52cb7b8bb1e6929869d0ed47aa443a2d7ea1))
(k 7 10 0x49d45394f55f1722e8d99e7f826cad8a85d8ba744e62e454f197abdae5fc944d86759859bdd1e25c4d88720d4abb788bb1865d97e9d928790b347bdc3dec24ccbda8bfe3a1965d97e2fd86a1272b109d2d4a5a4bc44b8bb4e89d61861a3c9b102b35ad462b1f))
(br 94
(br 95
(k 6 10 0xa9043bed3a45a849988948c739288948c8d9cdf6912361ce56292732469d0a611749494e71b7d8632ce0f410ed8fbc41171d4a5521237da14429cc928c24ca0cac86985839994918e6698ea2d3b01)
(br 123
(k 4 6 0x913b8b94bacc8abec59a2a4de3b01)
(br 151
(k 7 11 0x9b2832b0bb13a10a8948abcb32a68da069b94bec4d9295d8d30ba9b2ec2649b5d9223fd172e52eb3a88bb05d8ba6de31f1424a4b92867214a4b937397887894c3592e45d36d32ce83070e69189b2748a9cc9ba57233582ed3b2513695c54bb01)
(k 6 9 0x1f69d2cc5060e32cb38fa5c47cfb4ae2a34cb332e2e0d38bce41fe2e9fd060e0a915e9194bed0113665827597175d878c5d671f23694a4a4a67e34c3c5dab38bc1eb287))))
(br 129
(br 95
(k 6 9 0x2a5364c8f14590b2b32314948d331d4ec04524a91325b9e7234e8997fc642a53626cc322d421acb71013f916c34e87d9864dd4949516751490d73745883369526f48854c04b2aba91a453329)
(k 7 12 0x30c3b9f6b70ff5ba6c948be37acc509372e6a226c9d2a215e6fb6aba4da4426c775d96e1026b57a86524dcb9125409532924af183856bec94a6c398812a4ba4c8b3174579acb19de532b14595c545662a92a530780cbc9ba52257158084d9673926f1513625d67298385b9bcff1362e506af33e32b1))
(br 89
(br 139
(br 71
(k 7 9 0xa52055e47d2f51139488a955d6a1e31f244ce54d3d1231957a1c4dd2508a2e902b9838a9122672c2788b9246a2978f9e44a57219c9ca5e3e137aea4437aa632b12962936356c4ad2e48ae497d4e32f7)
(br 87
(k 5 8 0x2a707252fb2524650212329176817d89305da8a05732f1073882a4bb191730740cf42e632f7)
(br 143
(k 7 10 0x151244588932a48ca450e2eca927256d2b7b99697a2a0421491295ee1e4b137879256f70ba33ac4408a2cadee21563194bae44b8852a4a88cba5a5cf2132bb296972a415363aca9691438a5a5d632916b2733b0cf4b439514e5451844bae562f1)
(k 6 9 0xd319e6e811521535b3b92f2908cac52eb9058a4c97bddf6174b13dc9b8a9948975ccbe325f1f62d4a9838bb20e972525b56320e9bdbd5b40d04465025cac65e6f))))
(br 149
(k 7 12 0xbf12f4897657a049ca025449f85ca648fa5c049794c7c28b019784bd25a8c1c5fbee531502baa51e4a63e2a4977f82bd1f4110a5482d9d4731b46b48ca57e20d25282a4aa301202588bb25cafa8ae65e2023cd732f26e265fe49d512947d5151f417bc649480975a8f2810d69194d44a28b525caf2a65301978549232928280a657e504978e647c05ef1d)
(br 164
(k 7 13 0x3ec2fe5223d2f13723d32f7132bf8ea2b010f71524bcedfe2a42055248d6425ca9245fef715216eff23d22bf9382942652eb9a89841722aa6576578f74b85d3dd528107352932408c255d530113624f292e5e69197c642945c8ff30a65760f28f2525ca643ca6d6a1f6619e47f91ef754887077619e45c9fef74b8acc6409a99409864b9e48e9fef71864cafd231f)
(k 7 10 0xbf3dcff0bf94c2c4063a15e48a064b0713b5ca02788912ba61922a994c7c1ee9942849a1539578b91321945f42a1c4285f5bac4bf1069b972f74882eca47bbfc5f9627ba0c588f7a0cdc4bcf7a0c055319))))
(br 84
(br 139
(k 7 11 0x20c4d89eac51f3713d49c1c10740ce526fb23e26c937db3c4195e1dc837baec2c5061e49d3dc949de3e0af9493b2f0bf1b7d93927e771294e50e4e52e4e5265f83b0c103391755e3cc3c83fd0539439349ca0d36d708194a82232cf15b4cccf8ca3d620818ca5c4cd538ca3deecb)
(br 149
(k 7 11 0x9ec7c499e72f0f221c809e4ee23e792c506c3083439eebb119a088ca0d8624d017d91b41e7a4541f51f195888ca0deeaf22a3c5419e8459fc4ce328da3d6223deecb186266824543987361c1c2645d1ce9222c7338c6e521167b9220733d933478ed43491ef371ee48962838c852d048cd14a2ca41ecc3948c34cc7602bf)
(k 7 9 0x4751b47c6b91912f45c0480bed36cf2326b84d98c938384192f49c651b7dabc12f499ef197d8870b6ca50e475265f83b0c19e48d33018e8c31cc30e371f40461c1e5210622c8361a7417d163dc6c619013d9ce32bf)))
(br 64
(br 87
(k 6 9 0x9b25e7ba3c4e4ce4bd361165893c8547cdc928858c85d13c1165da08b99ca167ad71064bd862146713942cbd26fb2724784dd465e5d494a836d126fb272b95885aa4c38972d30e24951e2fb0e7b07)
(k 7 10 0x838f765a5c4b9962325d69a6c678f7619960be47ccf1079c9fcf29b69ab441c4bc7c8fa3d8625d96b505c94e0e1e71f4d848a0c246329b6788f11f1f122fb1225a91e4e45f23d2f076186f33c8ca3d96b10509367b93afb2b2a8c1e5e0ce4ea0c9b083232cb4ea1c41bde3ebb))
(k 6 8 0x11ec30b13dd1eaf19e4bc489628f57cdc2c51e2c59ecb09b5a8a133cf14f55ed701625f49c6d5efb))))))))
(br 105
(br 107
(br 144
(k 7 11 0x1da45986a126c858978d936af09b5e91b77916a512b465011de8da9c85a36b94b86b25c41936bd22d4a25c2457a9b83a6413eb509f8faf42652eb9a587f40c4b93f1f9d85ca5c9b24a76abc4968e8fa7e362e49f276af859ec47d2e284892453e25d725a84e943153e54e3bc9f22c2453e459074ad1f4baf54acb)
(br 67
(k 7 10 0x23697222a5778a527495a5df2b91364553eb504fc5c45c3478a22ef5284053b0d101504cb4ec5c8693ea58a8459973321e32e2f3b11e274f197cadf2a712b1de95c6d2e4948da5e1fe2ea14d8acc6c4ec5d3ebd)
(br 60
(k 7 10 0x9b08ba05363bd0d4bab4779415e88bbc516a51294bae4798f3819158b8a577a9c45895abd7a7c8ef1165792e2954e49c36822bc436b2a721a45d16a52e5e32f07d116a5a084bae5021deaf1f2a72e5e33d)
(k 7 9 0x13aa520e8111245d1b408815c94b0d0f395865a9caf8bbe414b2b8881854a4ebe62e8dbbc538a725dde29c4b92c7b22e53a6d022729712e18537415e8a5086be5e6a7458f11e31520e8115e489153cd170d0af8b9e6f90f125d4a3e49753bbca0830d052e46d2b0df5357af4d72f))))
(br 127
(br 119
(k 7 11 0x88a52870972ccf60a13c57a972ccd6264509074c9fc44a0e975dcbc928819487d24aa543452c6e822751b7885a9331b88cf446d3e10e5093f257c891c351ba0a2225cc394ac44f93329e6b4b844a0ea127c9da957625cb313d4b96683aed32050ccd2eb927627a9799abcb32361ae961f6760a70799aecf62ec43a7d9721)
(br 131
(k 6 8 0x5d89985c8432e429494b4bc65a16a5cb6830d2524941769baaa6642bd242928671f4630ce3ea1e820fa61c8e7a2e45dc9666f9)
(k 7 13 0x1e4912f458be48dc844edf24857a8189f17a81a6e6e1225886127a995ca6ead9411ed2f5dc8c97ab6242991ed773b5985c94a7b962f90bb9dc85971903bc8d2f35976136b59b89096248c944d922b559848a4325136b565c3413eb530e1a1764dcbcf7137215e92f2c4f707727c979dc85671f)))
(br 142
(br 116
(k 7 12 0xaf122a51078085293248c2e9240656b314a202489969d1231b4f899294912e5661615c9395395f071225cacd031712b58495a3749488af13baeae6022cc4594ec323695a0eaf14e4b89925e02b940bbc31a764ce2ef90a726eb3488458ff37528af29c539fd3a41cf913246d2b499334ad2eef12f4b9224cacd7321)
(br 123
(k 6 8 0x196f948c2e62e25c9f0e68f5ecac4f88c917a4a448b932b95988ba44b95ec7c2f44fd2e4cacd7301)
(k 7 10 0x11eb32f45e89b7cc1c409078184bae567010bd839077785ec1cef1027785145df25d509172cc94cac5e8912e49b59c7c818b97cc1ea23be232f1034d8b965a5648e6e2768dd2494d3c998799dd848d93e5995f37097295332b778539de67c6c95ca429caf17a9b3fcdca799e52e72187394a68e9bd860f21)))
(br 97
(br 167
(k 7 12 0x95825ca795c5429c8d0740c5c8ba0e2448f9192f45c4be2af322a4bcac4b8974d92f538489ad1f234089b23d170d0bb8389717c811dd3648c41d0d40cbd4f03246136b98b88f2469b8c847c8e1a10e8b88baee7b2312535cce0e22e533cc8f95be4798f648517529177c835a9c8722c7b919232467b12999aee0eef)
(k 7 10 0x4650d1d297a2e505172832f86857bcce91e687a3df32b25e455e63dc48ac61b1f116959033d845a3c5095a7b91847c8d2b7c93d4ac4ad265922e8b52bbc466364be1a26cbb14e27ef34d91e48cef0d8f8bb46c506370d28e0b994a6e7f0308f318af8b89fc6cad8d73343be60e47c7cc5c4c90e478ad2749921cf6294ad45c8c4e646273233d9335dc1ddf59))
(br 92
(br 167
(br 124
(k 6 10 0x12b3c445d4258843c1d1778c947b83d86b25d0e6150859cbcf71234acd64ba1c53a06a225c49a156319049d2c43aee0e0f74733e060cb9bd4465976a5cf62f21)
(br 94
(k 6 9 0x438f7545214cacc85a328388c9ad3214c7b90629b2c77996959ae2e9706b97a42af22e1178cd44f19789923e94c5e429b)
(br 89
(k 7 11 0x2335123e4aecb2112e4352114f194389b679194853323090c8e1a14a2d8f6cf818b187833ac5218fcec47e722c64a266430b2329084dac49922897a5c9924a8ca1a8fa6cba4f44e52e4d93245b88892a28709726e728ca0441ce9466a299be8368ce8710e7952c5c42890ad53621a8fd2d2b07937c2d2e22e38a448f53939244979d3514853329)
(k 7 12 0x6b26c214bb2bd362ed4e14ccb4bc8c858d64db3c5d893659370712623c7b4d8cf5392e1393891ea740c342bccf419250cf419025d06b67a654e22e814dc0c65853ca61e4a61a32cbb2466b8b8cf29d2b16c8ba5e53a566b05383aec1765383a067b1174989ea53174bb2e42ef))))
(br 157
(br 89
(k 6 11 0x3a5014851f5ac4c91eb5a9c3d895a92e94f61e8589b21e1a1e5218fad433e062be16136790ceb18fc942ed0e589d221c4b9365f1768f9be5e21c9b1de97298bb33d1f3388fa5d9717)
(k 7 11 0x14e25d964dc8ccf11926c4bcad4e19e9b197172d479a9cef0d13612e7725ea795c0c4e94e4d8b527b1786865c5c47a9e3232c8f29c27443a1536539de4af91178f92b5788ba5d964948bc848ba1d36bd1321742da3c8091b90a654e13216d4f21b58a4a7b1b27b0f998a725c9ebe4cb2ee2eef))
(k 7 12 0x4ac4ac8f32e32f921eef09b7c842a6ca5598b326c6f5ec948f8a525caf95895a5c9312b4b8f9579ac52aedde294979de8f8af4be56975988f8de9709ea569777a1d9615e3fcac659bd371713626e0626d7a2467bc650147d669912b4650d24646d9eef11e4651f4cacc21e4695be6ca4ac4467a95bbcb3528cf25c1b4d64da57030da4ad1740acc94a0288bbc80a230d10e46d9e275e63bd2b8bbe4baa7)))
(br 87
(br 157
(br 119
(k 6 9 0x45d1b14248899a2496528ed3dc848da2e45d0ae92563e49720c963c4b6b10972ed021e45d92e81a088da5d6214abb909e33d)
(k 7 10 0x11724a3e8f98bcac2d6568f0fa7693733e2e5e8788f995ba53e9b2563a425e1a7123df245c90c0447a068bc644193633c4b26e9eadc3445e1a80cad02a721a9089b12e6f404f233ca71ec53a0286aed0e1dabb29c44922478ed29d030f122339373d91f0b10214acf78c5dd2b3))
(k 7 10 0x25f0320317216479174dcdc46ca7ab7238692f3a6061372346d19236e97ca9c978a714f1991a16b30f9298f95388b94ef95065e9e8f914187a17714a5d32b22e14e3646c3e8a72b588a0a531b7490f1771716288c6e7aef))
(br 119
(k 5 8 0x732ee3616274a7cb378c9445e7a45de2123308733ccf6830d11778a1a0febb29e3721)
(br 89
(k 5 8 0x23f211254ddd2244b18c9cc74a3c928cf8b833c5d258fbc49086f3c8a71166f5890f45d0f0d)
(k 7 11 0xbb32c8f21a8ca2e9592b81a9c14f0314f2145dd22eccf28a33e6e47a9e321373f99e9b23ccb24248d212443f87e67ac6b232e2ea786a2c8f91e2830d4652523f2121d3647c871bc8f65af44659619645d4f0d19653c650e4ac47c7dee0da4d94f0d1e2486371f32d624dd1f11f78a6c8f32c5888f46ce248a9dd29f)))))))))
(br 93
(br 127
(br 119
(k 7 10 0x10d4ad3314199c6c86a222929ea26364a4f113311237412ecbc30c3e5076395a362934781831ae44f4b9298d70799c84296921f3631f3338e83a8c7338384e922af122a72769f1498195331a5e36e912f41c7b95a3624294c1e66bf)
(br 89
(br 157
(k 6 8 0x55c5785aa830d96a1c2a68247d19a8cbc21c97968ed29d0d1232557c848388729caa1455e256908de9912240a7e5ae9)
(k 7 11 0x4365f0323e15130922bf92876c8453abc97bde7a10a4c997192430717e5789ea665b0da0c8c2657e1074b90eed1544954a48932bfa88879f4294915fc94a7579633b46b10e4f9325792f210f649532bf0854d8b94b9221532a973514cba65a3e5215445453248d14539224cd245494a4890e29c854cd05ef2b))
(br 129
(k 6 9 0x19d372104e9255796e8329e432b2324b536225232925ca6e56e907d21448e3286a0e8a14a8322452a6692bf)
(br 149
(k 7 12 0xa5ca52114b18765908873de832d04bd7ca22d4a74384490a9b29c7ba42a11069d3185293a875fbe45397ea98a094729c29ae6430799853adc538a7a5c1c3185543b2e469f151979ee1c4cb20dd21ac92a6c4db2c74a0e5abd123439490f6439c57e3e50713a5f90e297237b9ed4e1323da1c978f6bf093d05233dbdd062367f3dd96a9)
(k 7 10 0x65c8d1f27a539970724a197238c829cce3e099a0c8c539733383a7c48d364859648e3224b531073348e3e83af42369b1218db2cbf928bf09f65cec1ed4e5f88729d97238c89ec8c32d3e494c73b0672929ea7507338f93b0bf1868252e7b231724f64b3383be4b193e295252d6a609e7b97e83859451873d464a5a7b2929f2114e658af1368754835c1ccb968995fd06470d)))))
(br 92
(br 124
(br 67
(k 6 11 0x610cf510ce0ca678ca5f21032e2e32e669f26cc25aa240e2a736865bdc672668ba4b1b30a944ad1941d2e2571b4da1499897c8d3322f2b3590729e3647d869d)
(k 7 12 0x16a8ca0461a849d27c909ee1ed3a242e93dd0a46d3d2428ecac77a3f33af98c5387f92876a6c972c2a8a9d023dd331ee832ccde2245396a4864a814f88c9de8fc844853ae93dcc6142ed07bd463ab528cec57aa22bc4ad0b5108378a2258cb341ea25d9791f23247eab33276579194ecf6424649dc7c2168a9eaa32b7bc5c9989b1765e29deef3))
(br 89
(br 123
(k 6 8 0x15f2b8ba5c7694e48d2b4ba1c4844865e6143a94244893190e47c678ba7c47e92959234bc2f90f1f09f3990f2ba285f27e4e2575107386c4497c869e99)
(k 7 11 0x2a257c5c4065a1e719a890345d5e222672bc205361bc674c90715f2b4bd44bb2f12545c4f94f4ba665a22e50d4f4cc0cfb0ef266073b3387b214429755f2127645c529db2322e9d90f76cae5a23292c5c4664e97beca292f52eb71f277073384b94e6d2447da155e87021e1f5116a76cb43dabd2221e871bcaf4288399c8790f76cb44bd3b5390b7692b4bdf6af408674b448c43cee1f5125a33c8532e9))
(br 119
(k 6 9 0x2bc8d8939788dca51d7492b1332f23695a9f2913d8d90390ceed2971e288a7a74881cee42a52722674f27297a2e94976424a51d25a4a6368ecedd307)
(br 79
(k 6 11 0x65cac40c74cae764ed0e14c938ba9409da7a64959f65d9089b0f72b47c8dbed0e3ed2b7b84ecee4dcad217487dc34999f72111b2750f1765c8c8693d5662e4b52b7495f1328bc764307)
(k 7 10 0x101464f7136890a77ba1e47cfe26ca757c8c17497c764253c97cecaf43c1c2bd1b1964ed4ef74b91925f0115f21919392728729f21838a111752cb41e72f10e79d3cf629d172ea7445d3b30d2e3cd4af73bc349489b809f69589b3ce462a28526e0e15f2b2944c9362be567dc8c51d431de3a19c9915e63a7c1e424aca5077a7c8c4869e29c771394b5029b9dc1dd303)))))
(br 97
(br 119
(k 5 9 0x45c349d3c43c62e4be1a6b21a78c84e913a45c9d909d2f9129958af13aa7122949de6707)
(br 124
(k 5 8 0x929d34f07b4e923869d2a710e74cac10242abe427495943c1c7ba1a8d834a1d3b1f)
(br 134
(k 7 11 0x2daa2cac43a4e29e375b1223cd0247cf620c9b05540a9c651ad3247c8bd04a91e6a12423ed4fa0a64bb15050922755b86b3d8ba505591364194f210fe459ad322a4549ec8da5e17d5245a650f232424889106b29e429905fb1a3687acc1c22c548ee459765e266421ddeea5)
(k 7 12 0x4ac958f708fbdcafa1a372325614ea7abdf63ce3f150a72795f0740c5c538f7486023dd218f9152945793a8da2a20d1b52c85f60ee53974a28838aa1e5610f1720253c860ea90814da567d9293c60e2749b078d3d4f2b09d9cbec789475783b936f1a7c1e4214afb12997a9e9b25ea7a9ca7c1dd303))))
(br 142
(br 141
(k 6 9 0x1f29f4945397f2b0e9126bf8a9219189945cbd52bec95a2e7c8f974818e56a790c1c076ddcd74352642274a1a24a513b83a45d21271726483ca57eef)
(br 148
(k 6 9 0xef3ec599de584fb83c8429d66e911654966bf081406062cd032e8b33ec978ff079084c91242922b3748a90a254922b35fa6c819212fe564cd0325874bbc59afe4e45440d0249c1c0ba8197acdf6af)
(k 7 13 0x3bcbf1ee74af45494a3dd42f91f21665d808b324659af44ad6677a445997aaf74859bed2b097bed6612f7dace2e29e56917ba047d85798e56998a4996e9484f913374bbe7607dabd0249cfb3491f30ba491bdd7a3dcbf8b8a3c1cbf818fb20283891af5f72123e7da0f1708153a4a99be45295b99bbc7da0e294fb3bd079097f03b78e940cef45c809235faa47b9d2bd1d277be68a9d)))
(br 147
(br 82
(k 7 12 0x3ec122e9a4accf91017b891405d32b1f2bf27679a22ef05f4942a92f013b8fb1215e9f31f4187b9d290af5171d29f658995f85fc0511485de9d1de7d8af19677a2e42132832bab325efb23ecb438264be80acc2cd327da0ccb7b85486f1ed66995fc342f89f658e977843aa48ba4a9f3bd7f1b)
(br 72
(k 7 11 0x4851547c4196620cb33ce2a91c6422e838a8972bc9f59c343b9234189d27d96252fb47c3ec991f7292f997190654c8f665c35668713e81894c6dde2168a8a79de99a9a042f95e77ca566e9027507194364627486a36a921a526369f8a90d10e4f9cd66bf)
(k 6 9 0x54a2e7cbdc4eba44e9215084f9165f9188321a9097d12fb0fb408e91d3290f72ac351257417d168154acc3e894a368913b3ea75d2ef10a404711ed5222d421f26f21d3abf)))
(br 87
(br 157
(k 7 11 0x29cb30a959d0441bc478c1c5391b40ddf211198b91522b0d819038390329c43606b34ac14b03b4bbe422cc8bc3486a570722e4ce0e41e36ef9e9ac46445c349ec5c3dcad4e494a712f95c049ea5e3d92f4f46579c35661f4b329e0e8713d8689ec34a795bdc22d4a207153e536236f940d4e43c7cc6dde236ef40e0e1368122478a94495e2a9a4566e9)
(br 95
(k 6 8 0x2cc6d12359a1c779f29d116a1091becef36a1a9112f7da0246dde22a8522a5d2367b9587b86853c6438bee46a9)
(k 7 11 0x4ad1b48c24891bed424e8fb3bd0b17020536f3868f1505019587997b232cdf72f027a7191c352b5392f0e28cc8c80a7b2b5991b4cc97c8c3391b38a9495acdf68725e91848c3501599237d9413ec2049186a2e832828bc04378c63da9e56f707dc56062951b7790b4bc494fb48cad664cd2b46df246d0b10a12585acd035325e52bed7ae9)))
(br 120
(k 6 10 0x92bbd0d12b2a6021fc971dc8b86877a2e4a5d0b326e028f88dda5df21202958799dc832ce3e1f5252ce0e8722a3e8ef4590346e4ae9)
(k 7 13 0x405254643dc80ba61f2b3bc4ad1728a3fa971f4bd0e26487968404bb2f29e77c847999687458f3141978778fa0def0d24a1d29f5389090e74a7d9624af945d038389f8f835cf4e9485df1b1030611750e4bc04ee41cbe10390c95014d895cbc45ca0bde56a79bc8b8ef1f41881c845150e41c043e50d202bd3cd03309ec4ac8730a654e1531f0ef0f06b3a52191a7d96404e925e81c85de9d))))))))
(br 87
(br 125
(br 89
(br 123
(k 4 5 0x4dc39cac4394c959459b9ec4590b2f)
(br 147
(k 6 9 0x10e0f7293cd2257116488ce79c2c949293d843a0481ca4466528bae4ce15b4050b292e50d978812e5e693)
(k 7 10 0x113370b9449029b2721ee4695a6e91088c8e7a7493b90b3c9ba56799450e22e4f641ce73b43922a70918684995b3da465224c74a42b9a7829ce72f10b338a933d0b3dc842465221572e99d91910288cf422e1643526bf091858918aba486a232fa2cfc53e729b8cf9d97e12ba2ca53b7484492240a6ca733c8e9215469e43511a2a4e5f03)))
(br 69
(br 141
(k 7 13 0x13f94a2e4859e79d644a48a953119e9ee749110e6a5222cf26e4f4bf9fc8ec24d8a11426d17ccf4293d4bde74522a979032433348d7a22a938b897d24a4c859f1d14248cf33f9ee14cbf10a74a527997d2727)
(br 134
(k 6 9 0x1233dd272464499e2955b2f1262fc53cfc90a025fc9e464ed2f819ec24c839389381adc5164614288cf467ac67ef3)
(k 7 11 0x33d1740cb7029c054a4051154852a1d421179c8f78cc8c5e96e79c5479a5ecf40d1414e998cfb19cc93032c84ea5ec0cf640c752f56f3725e3bc49cfde62dcf310a39a06215e73f1e7153685667e81cbc8a9595e9de81926b71def3448f348c77c9c919218accc29ce6499e73f11574c0cf645d330e2428f679cfc97c0d9f29)))
(br 77
(br 129
(k 6 12 0xe91d235cec2870794a2e91a762430748e5e5893b74a040a724cbf29839294ee2a4a49dc84f6a92025f9d21ad434ee42bd)
(k 7 10 0x4fccf03ccfcf67312933cf39fc543ce2a24cf342c5c8aa1620c74962739f9071d2850e9b19028dc562e3a44890b2167a7c4089116348c862a202bf0a6e905f1cc6b9185cc6ca72142af43d8b14ad178a93729e0e4859e29c45e47378d89333c39883081209ce4258cec50453c45019787b5fd167ea9))
(br 73
(k 7 11 0x51427cfc97c9c8d889938f346e2a1accf0b95ac6d0b172428e890915749631b8b888a3a42c84e967a7c05358ca64e23a45c75a0c9d4a0bf2c64e86ca490a8b119fbbc14d591d50e90849cbe7158aa42fe222fe3a484a7a8b2f3a8466a2809b4a52a3071394dcce8dc562e1b41c4dabf08536ac4ac8bfa2a3b1523a2866dacc1e52214a1a3aa7c859f03)
(br 97
(k 7 11 0x274910f64e94a283270488f70d94cfc214b194c8cdaef14e40cd67b853a3693c5c35a4e8ec843594f2f22ef74e90329c91a2a8348a0410d5fa44529062fa74fe455074fc7b5391b54c2990e41c5deea9)
(br 65
(br 64
(k 7 13 0x24f0d45c2172b465627985ea53192525ec3494c2cf33d855275133f1424493a127909ee9497a7b0d67b94248adec2122b7589e7231424e92121c81ba4f737848add622c5e71524227691a7c9d868b1ce62e2462a4be06cf)
(k 7 14 0x10d444918916787b52c8452ba48697235ac44450d7996220614ce6a510e9d2cbbc909ee4563a142274a240cd72110b9f8852762ae922af722a9086d8686d5cac6764fc86c8d154393f27f438b8892749089c9d290a947d2493b610e91b676b12159e9f0854f83cc343a602909cd4a10e74c043790b214e8438cf90ae522bd0658685ec8d152950d12265ae886a433f0a7237788713a26f1d8abdd5aa9))
(k 4 6 0x12f2565397ea917ebd2224f636ef)))))))
(br 121
(br 119
(k 6 10 0x1172b71b0f25a9172368bca4f94091b10a93a0479a09814e6233d1119593d8d9270a74f22488a532b10d7c94b3d45ac4958f91ee36bf)
(br 107
(k 6 8 0x45cf92328ba3686d0419e8b86bc445e4a80867bc44d9170186886bc4436b25ca067a7915245c52923255e92f0de3ecadf2bf)
(br 134
(br 157
(k 6 9 0x45ac53d282f70815a9168f078cf4cf3c88b2d445b3d629b0a922d4219f0111540cf4f218d2b22d0e4adee4ad030f9296568b1f267a6d62a705cbc52f3c88b4f46789153cbd0eb3)
(k 7 10 0x15b46c14f0395892c2c1eeb39ccac3c4f2205629b5cd3c42d432475b5395b42d6642d7e3c4505013a8bb2f08b0f2a72eac49294ebf4d8bf16278a0c7b9e258a9c7b848bdd664d841c057e2447bc04f15054e370f953ae65745))
(k 7 12 0x1033e5629b22e153454ec4d9174f7ca06a717256c7c9528f0a93e68a832e49d8a92e68aa7588a29728328aa77bcac0ca910a748a3c45a0448ae50e0a74092b48d14b97bacc95a3611729e469b46c5888f48cae8abf2568b92b1164667695acd0e1154dc5d031452e4a736839d162a52cad622cd171458ca2b2b7b830e5645c8acad524bd2b59d157f01))))
(br 97
(br 149
(br 148
(k 6 12 0x25c319212fcf7110973ecf478a2a5490a58a5e3be4245d0f444fa12c8b2a47490ab33bd234f27a4547b2cd7e25c6d5891574d14144592857e286421666b2fd213a4971d)
(br 139
(k 6 10 0xf150d0746c8a88b78a3c83a1442cbc3590638939454a2be51e88845a3e4eb123678aa646c526b68a9f28f93ba450447be64f3d)
(k 7 11 0x90a32466caff12e4651ef91d290a36484e9b0c74a290743ea61630f41e822fe221ac3bd6f2110a3d91ebf122e97f847be474a429ebfc3fd1b909d31daf98c83a1a21a83d0447c8c548faf958823df3192030d5f881c35270a1244f6ff909072d29ec355f979d4455e24be1aa9877a750d3c62223c8dd0490c464e21e8f46c8dd052f21a8cc8e8a87)))
(k 7 11 0x41cef0eb0310e86887779172ccef359072a48ba3223c92a728b9ae0ef927a4e4d68e8858bbbe675b10dada064543e51e80a1b2340d7e08f93d6c4f51e94ccd0377a2c869191ee58a5e9ec34548e98bd0d4e08722eb6a93a50d5f89308ba3d032521a7cd6c9e9594767e8193d8ba9e0f1b))
(br 89
(br 133
(k 7 12 0x514d7573dc1e4f7abab422d7e50488a8275283177ba3c2a9164d8bf33cde7b0f642a5606747c9d3f5fc0476a7e5fa430708f3883c516a53c847973013c45cc850a11692c845765290bc51220e33c5ca527c939729499e7b4880e72babced271225cd3c3794e2b248c9c80c75175b0bd4594f4526e45e8624b71a7c0ca2a428ebb502e9)
(br 149
(br 123
(k 6 8 0x7ca4697919436828716a516460e23d90a55a0dc438a024054ebd08ed854547840d161a25c851ad7317)
(k 7 12 0x1c4b922a8ea2ee928a93c047f8ff4760e1c51dab89b2947d10197a2c40676b5819ac1f5178897286835cee0228a93c5cb99e8ff23d015f837c3c2e6ae2e6c693c5dd35b10f45dd225f0f17f17a291117e23cf12e5d3179392945cbf4848bba63a9310280840ad42ca94a92e64214a7892e54bfc78d167aa7))
(k 7 12 0x43453c651d21a8cd14ab8853bd0d3d88f11e911457ba4e814049ebbc1ae8b0d45d6c538a73d915359014351945840a9c6b9e88b054a2d4e7b90cec15248afcae4bca2a76add5cd6485012b59e9b10197897d15160d624b174a5274318b3592949cbc17b2f35c8d36544568869025c9ad37010d61acce294912e4a721acf3dc84409124893616a9f116a5102912e4d653ba67703)))
(br 129
(br 77
(k 7 13 0x3c511142a890d4954f78c1c10b692e5022e57a292aca9e4b2e4f3010ea9d8b92457a338812f480a2d0a1ecb74948a8b791c0453952318ea5bc341d69e8bc1cf21daa114e29e1b231175cc1cbb2128a22b3b9ba0e53c5cc1cceb117a2f4cebf25e8ba523e5079d8a1c952920f3b24a5ccaee2e9)
(k 7 10 0x3bc7533c7494e6b97f0b2865fa0e77c6c8e96a474c64bcbf3a853d1490c76532b15a42d6e2dc5bc849da52e92772f958ad4ac16657212c4a7ba54e4a4a785bcaed33b2564a512b123652a52e97788da76959ecb76b874a1b2f28a2f4d2514ea27f291f27549c6d7e8b))
(k 7 10 0x12b54c53e1a67a2c4860e67a7c404a7958d73b64258aa45391650d2b74af48a88b3c90d588bd45d2b748434e98bb3c95c56c60f70d28695ba67e832422a4b519e8b869014857b23107908539ae35d170d162a9948589c48f17f0114a4f5218ab5c0f144a06b62fd1d8aba43a52110a815cc1e2e93))))))
(br 90
(br 97
(br 75
(k 7 11 0x2cc29f239083dceecb26e2e26e070116629e754d9ae24ef765c341d27b9dcf61534b4d9172a49e9eeb3658acaa4f98dc7c99a064d99647637070ea22d328b8d70774cae41de52cb0fa3b8c63a9325d908cb23e5ca6d2708d9c552d7439010aa715891722c45a37271f259bfdd32b)
(br 89
(k 5 7 0x77a1a24e4e8b0933c90f0f27e1ac939789b2529337c0c8690d489014349e87b97bed32f7)
(k 7 12 0x11f3ec43516d726c2649b8189d1f69921a8723d0205f4c93a870e68f7782f996809fc7d9de4da1d524accb0cb43932ef45c8c1ac5f7d9ae4352b4784352340e9e9b21ea7b2c4f4d6568874db5d1624c8b10f23e5f3f9169b54c545484daa61e0be4acee9326e070701ad0e45bbd3a1971720e14e568d91b65a1d260813ca3645ab49d4787f1630f40c2074f9290f95a2d36f9)))
(br 107
(k 7 10 0x4fc5454e3699b3c6785bc543db3e430311529645e7a97a9c81b3d16f310d39845a5e424fdf67983dc042de2a83c86069b102549de22ecf458a71de54a3c9b22a67a2c979e84bbbc4bc350e26c67a2c67a8622c8720e8199a5e42cb)
(br 127
(k 6 10 0x74a7d0321642e1e26c9fcad0b4b83d87b9dc849094394ba6060992dcad0b7bacc48cb10b191d061e7b83de1a8f26d522468f7788d9ee8f07498e369b7c90f13d5051e43bdd66cb)
(br 92
(k 7 11 0x10781877a431b40df69304859e93779364844ee663d899a4f213a526770ba2571b439ee814bb2c678fb33d0b4c8cb1d30b19e1e0f63a4ee9929c678811ed3274a7e064848f99c52e4695a072d13f90c749589321d9685c9c42d1f90881bbd0d3591f43ced2e2164790e990fb16e4e9f21649d1d95a5deeb3)
(k 7 12 0x45bec1e68b77b3c33d163dd5221ce93dd2ecb25e23e5356c4999e8f886ca6b74b1f72f438cf42c4fbeccb3bd1f9091556c4fc2dd248425d1e40d2442e930d7bacc7d82fbecef81877c0c40c99a372149bed9e33d073bcf76592f1037da6f210fb4ae6ef759847acc2032959cbc599967d85bca6068dc85371d)))))
(br 84
(br 97
(br 123
(k 6 9 0x292ff14e7fc65014348b14f1b2367f89d808a9a2e978f845e3f5949e1acb22a54d3f107174e83d94a2447359cbe1a29e36fb)
(br 141
(k 7 10 0x2b25667a43c1cd725645afc8387f4d8fb12f072f886a5caca1dae2329b3e412c71959fc8b5fd6c43a1a21c978f89b0be8fa1df626c4ca5c4fd15aca1dae565150f69b22a8b5fd243e4fe4852ecb0931ec872d8fb41d0320e2fdf32b10e21cf64ad1941d333f3992f4853d1238b824ac3459fbed1f0f67ccacfe4ad1911fac9078ec8483a7a792c52ea7)
(br 69
(k 7 11 0x87b2c979663cdae2c5062f89d5f9971925617e9e196b1878adaccd70ff2b9790348d7f010adcbe464bcbf8192f4ade643d970d22e2473d4751145e8a48d0f4451778923126adace521967f3cc97a462c68e94c0e1aef)
(br 75
(k 6 11 0x13b0147c08ca0d3b3352e3e4cd03839ec20e7b81a6c29cf62c4e20f6872c65a43c8fa644d91d5391f419ecf24bd1f43c5391f419ed3b2b1299692945d3a20e7523e87ca45153a40c5cf2cb)
(k 7 10 0x3bc779ec3dcac7cb2c4accb779665f87c8f72b3ed0e0bf779ec7c8792fcf72b10239a1a20d3afb32cff271ae5396621ca71fe561e2a591758a4d9652c539973d0cb296567f19d370f07712b3bac5264ac3c93afb1074ac17e52fb3c9ed4e4350725e3c8671fd7f4913a3ed073ca9c9594753e5a4ac6797c053703)))))
(br 107
(br 101
(k 6 10 0xb0904838414b94b4114387a3699bc422e662f437a2b2933ce67990d47d0f1171749d2c13e49c54cf9384f9267f25a0def1204f220ca71f53a9719e8b998a513f0707353b3e3721)
(k 7 9 0xe71b2030f24c49927398a509397a66cf4585fb3c4dd9e53a6e36fb0ce19d1b45853a2c33c9953a4c789298094f3fe429b3c84ca6c7c99e8b5fc0c0cf1b4d833d16a726cf214a4bd9e8b19e2949fb3d371b4391b20d7ef3))
(br 127
(k 6 10 0x95a164ad0b87829e7f2b162264f30b4b8524ae85a64ed0f2a781890a92436832b42deeb30e6599ee43c27e0f1b3dcfa0c64ace71b0c659bdd4ecb)
(br 142
(k 7 11 0x14efb1f6930f290a6cb0a0209b4c9f7110e62ec065e20645ca6424ac11f2b42c39bed323ed9f377bacc1fe524e87d1cc9b20e4d9fe360b367cdd1b1068d92b45d1e23d66a57bb2c0738db3df61ee45a456613a94c0c33ca77dc6d36bf)
(br 147
(k 7 12 0x1e6ef19e1edf6bf0f7478f64c8754584bd3cf78f85b1ee7b079b3cf79bab68b8c85896c7b22cbf77885a2c5f99cf77d847bdc6791e8b1f64dc8f8c8b14861b5d0f67d832d8467d3d3d45bbd4ab30cf4591508b47acc8cb3d625048ba5c11f1740acc45a2ecf7b84bc0449886b3d1645c959f49d99e8b47ac40fa9d4b8ef33d172111f33d2e22d1747bdd4acb)
(k 6 9 0x3ec7d90179a6c404ef67a1616c8b878ef81acc4d90145877a1b414052e25c4dc6e421cc8b13e4651f1b5890143480a3deecb))))))
(br 78
(br 123
(k 6 10 0x2fca720c5fbcc29e1a2962e1f619f3b47516474ff539cc4054a5cbcd7acb196569411e72f538cb2463ee2a4ba9e2e43486a02bf4588d97f192363dc7df2c3)
(br 97
(k 6 10 0x21cf345c3d93629e56485ae21b3f5f9174a60f030873cd17958bf8692b45c8783be435a02959963cc4350ead295ae3e57e8b07b32e4e32e1e3e4ac96f232951618c83ca606ef)
(k 7 11 0x29d7a45a6c4953667867a2cff5f89b16f2122e94afdaf030b98696e5f853a2c4fd170d2669294e45a1a14e8b8bbe44a57f036bbcc3bdfe435ae35cef0f36ba2d6e24a99a7c21c3992121cee66ef5c8999e6d753890ae48b29d7acb)))
(k 7 11 0x21a74b3c6bc0c1d30b8b916137231da49e2f2b090cfd2d8bc2c485038b91f76ced722573d4848594ee97facc5984cd0ead6b8ed27a90ccd72cb0e953895ba566137033e49188795acd7245d0d12b45c8483a564ad16e95288dc5d03207012370d0ff8dc1c2e88342880a04f92370d47cad62c3))))))))
(br 116
(br 82
(br 94
(br 93
(k 7 12 0xeaa8982651233494e4d892a3aa7609252c31d80a7492889778ef23b254d87122c8723a896593b4744d9132553c6c16a459d49d40440642b39d91f4ac99a57018ebc40878d9ee459d44d5412ac04891e280a76762849ac064f0d0c1277518c9498e94920c576765ab2ca714f3390853d36599968b196544e2b50d238912a79c9210e250d44c110347d3648c60d4d967799e4aff)
(br 81
(k 7 13 0x8f2a2bf11e1828f6597e750b32fce25c88b5442729aa14e2609d596f724a12778a0ca89c525858bf23c9b11f371c5258d8388ca4951947b0596cf1825c8f14d8b9216831fe93c9499bc57e1a44ccb21de9624a6593b05969d0267610d63fd65518ba3f351961fd724d8cb212663069681c96760fe2fc60b2ceb351661dd4f6597f259390b32cfb1333b1e28b15e9f9824ec963b01)
(k 7 10 0x8b2744bad4405ae2254e35c6bc0537030c16784cd1f0114e679124ea0d5efb08594e7b9c44e913210e64cdae93c056a24619f3345d2c404cf45c9c4582cc948d8cf2764e65479cc47a364ea5d82cb0f1878f1819ae15e4e27c8f35c90bfd27858ff7b8890e2486167dbdc5448985b3c47a1a2567178c055eb3)))
(br 89
(br 93
(k 7 13 0x11d7bcac3ee2b270fb53e2b23246aea8292c3ca79272469249475266570b09995a5e1eeb519e8b2664e33c17cef32ca280a2c15542488e280abc2d4a2d39dc34959234ae3a474a7c8ca88af80cac81c9676f10cf4186d4390112f92d453d4c8b51bc9920e4061e8724a544f790b3d0ab9216544f71254f50e8b919455244c96b514f44f532bf958233511df3d4594676ff)
(br 105
(k 7 10 0x45c45d0a39cec0e7179da9c23c90c3676788f1588a5c5d230a11c61b3b53c548ebdc49437ac4a70de479d6762832514f1d4853213e3c4df3b47486972d78bc2c41e3a4762e476464761643478c950f24b0b03f39a1a5c9152c48978c5e76cf)
(br 87
(k 7 12 0x544f18b832ced0d819217d83291e78cacfb498fb53c54515f64747891e931ae5610778a066b29e77012025a91d505534c90d8b897c65152a7177dbdc202739bb3c19cfb1bc495fe514494e044c9e1a525414753578d6c78c0cd78b90d5052721a7fc94a29fe78c75214c8d70cb4520290c3432a0e44bc59f0b)
(br 81
(k 7 10 0x21a91484f121e8ba467d9173ec7891f3b8aac48788645d0349d3f2b9032073f35c0427c8f4496213e47a242993b49cdeb18b85f9fe894c88f49c93a4a90bfceb0b22e22f5b9189945e1623cb97dbdc11f3b8b878a1a8b2b665833a3e771713548a1a78c9646434f123d214943991e78c74434f123eb632d25a7c9e16cf)
(k 6 9 0x10349e6e4fc8b4861a48d3b78c5414f3b878a0a6ad7107538d73b818571169393c047f87fa2e4e1e35d1e349878ff0f73f22e070b242618909953d27a9ac364e485fef7)))))
(br 79
(br 103
(k 7 11 0xbf23e9223e6f1723e6b9270d6d75fc9426cef23abf9288b21b2591aec1365fc957620c5322d2551c2c2c62e45c9743c8b86545c9c9286527a718bc6d8222c8687d8dc9576cb11e2468bd3d3646d17778244735887346c8f60ced4ed323a9098257921172484918dcd576fb)
(br 139
(k 7 12 0x182579ae9324e305ee20c9357bec4e95e23715405af031e28088da171d217275f89d0d7010ff1b6ba8c5393a46d262245ca4c93972195829d27624d0b93ac546cb0ad1e29b8a91224a9ec6c85a3e1267b0d3c5623053a0e6532365b538a77b89b9fca72763a46c78c7c8dc2c4ed2b2b5e21fe37151227888360a75aed3)
(br 67
(k 7 9 0x14e1ae8b29e0303101454f757bec3ed46cb07f8a91b5392b7bb4c46d2ba28bf32e4e4ad0354dfe14e7dd14659f72714e29e7253d539e8a732e82ff9190720eb5202458715aa6c34cfacb23e65873a1a0e0e7438da9e76bb)
(br 157
(k 7 11 0x41c8f26c6ba8c2c546cb27a1c62a4487d4e8b5136659f56221a5332c8f12585a3e5262a3067b1b53b4c4890a44885224de5a92b236ef1361b5972327a9ac1cfa2448953aec1ee737d946162a36585ac543ea741071f9291f3eac48f91b9e8791c62aa76984da2cb50894e972a75d8fc202b5819461aea30e6fb57843562a3658d726c8924a778f14d90d65ac5a61de65a2c7fa361f5e25cad57651)
(k 5 8 0x34c22e028a977030cb93c6c127278d8bb5cbec405964ada68d88da4df71d)))))
(br 69
(br 103
(k 7 11 0x32cfb3c465cdc6bc6c9e865a8c53a6ed39d95e1f63c53769a9cd713d9392724eaeceea69b86508f9dcf636cb60c5c698d327649e46cb6089dc9c9d9371b5dbbc32d7648c47c2c7794ed309d9db2d630d)
(br 139
(k 7 10 0x47c2d031468d88328d5347bec1e3154d93722a9ec354e29e9d8eb4c3bd26404a71a6f74ce76274a9a3c4cd1e438a334cdf3b5889d16223e6649c9c23d624e94f3b60b2c29c4eb2e664348923703182868ad78b4c60b2e2a4cd038090f23c47abe16d708f12b78a1ad73f88d892c9d1f2b21a78bbc46d2727b3347b2d624cd610a3a59aca5a4f0d1de4d9ae4cd1ef1809eec3)
(br 76
(k 5 9 0x77b4c819532b48f7dabc7b886c8e02c31f677878c04fb43c86d3c4867aff3bd36bb)
(br 67
(k 6 9 0x8aa02fb34cad22a4050f2074f3fd769b20643469a069d1ce762a3037fa9c69853a6b151370181b5c4569e4cdde2c4bb3ddfecb)
(br 58
(k 7 10 0x26c47a1aa71de3bdfe1de90a6ac153aec48d1e203237790f0f74787729e1f0d2663060246d76ef9d88dbe47bc35fecb23643d0346e6614653a6b038a85198303808d3206c185b5c2ee0626c8f959ae3fd1b24e7bc3596779274ac86cbc77c8e02c3)
(k 7 10 0x39bec1254f032027b9822b67bc356253b2c3dd623f91540c8ac354ed30cb27aef3393348d031de7380aec6b8d723d8608f61c36b245465c345d9971b9a8ef3dd1517661c063a196bb7f83fa02a30fe26d62d30d67b93311b359ef0d58b2c7d885a247f22a809ae06af0ee2034f4d933778ff0ef0d65aee7651))))))
(br 59
(br 93
(k 7 9 0x49491a4292cec338c3496a2b90bf9388cc1e769d0f18ea324ec9dae49dbc4ce60841ced3aef1724e8de2fca73a85a94e9d2e50ef90899d94e47d8612393a1ccf16a3e9012454f3b4e82a6b995a1d3b33def0d)
(k 7 10 0x3dca33ec435174b9013e50d8788ba5c4b9270f6090f13b0d5191728cb510e4767618251cee2ef97bb2c45d0d3f880a6678c5d823fd174352e3ec86a2eb14054645c8bc35eec304ee4292c056a40546182930993ee0245e16a35f8434ea8bac41fc795a849afd4660c058703))
(br 54
(br 119
(k 7 10 0xaf0b124e818e70157bec8b90157b0c404cf39b2c5399e525454e8539732111b53b067a23e4ee7a4b11945e9e6b32d62d308da1b355888ed2460d153a2829933c3f90653cee0221a4ee3741404c11fe9dc867abb)
(br 129
(k 7 11 0xc32e4578b95dbec45cfb579073ed768304ea1a93578995189ac0586d7046e2a85a02af21680b052626e418e3151330b1414d62e4cc05461d43e915405f68710da497243602995dafc34c4ee429aaed724ec80a2aaf2edf6a7)
(k 6 9 0x13a5884b53b4c53b2c6594ebb0835d9a66589eb4d4e23cff46c29d7669c3586750bf5d996162d33e8bb34d4e8714b15f2b1435fa0e95c6d8635ca76985fbdcd330451ac59717)))
(k 7 10 0x4d91b4cd27499014bb2c19e7313a67a5d96c120229c93a6640e02937d83992b47c04b161abc6091b11b9091b60cf54e13b5392f213063e484c1678af2749758b4c4b82757e4bc9c5392eff3a85ca4e275ff214c89ac9d9e11b4049d3788333a6c404c139860a42834ea9e76bb)))))))
(br 90
(br 92
(br 89
(br 76
(k 7 10 0x95a921ac87a4cbbb8ca43dc932ee1e09795bb4f78b89fa578529e6bd252585d44f110f308612167a48d274b4546b32527f292c89493f3deb26186c048189380893858771adee4a5273fcb2cbc969a633ced7721)
(k 7 9 0x10ef729c40e424064e931ee41d175390b3de42789590ee3cc9c53cee028d2767b9075d8579e32749a142932d4961e2a31785886a2f2d22eb2c85ee2ec42d3b3b90ea70be3ed0b40d5e2574f87a4e5245c45ea32d2bb2921640caf8bcd5da91))
(br 124
(k 6 9 0x2ec3b9a69d4d43dcbb274ed96925b8895936631a6659767723f35a8a443e8f747d2214e7d1ee8fa450e3dcbb2346999618d7691a88d307b3193343aed3b21)
(k 7 11 0xd314f03146406069f11f69b1c2ee56858bb81831932bb32dde2ed3e1273fe568daec95a36c363a5c2ee0253a6e2ee5613acb24280b4c43aee1a1364bb2c4cb0dde3ec9b13d4d69e95bc47d87f4da653e2744b932c31214053a4d5da9b1323b8428fe994daed8f231a66183fa657630c14e49a6d0ba7b4c94a76bb3b8931aea326a4d64648dfe4b50d0fb359daed3f07)))
(br 107
(br 89
(k 7 10 0x9ba44f116d224860898bb4c4c937032b8acc5d3b1599fa6e9dc0cd70101ad22d38b848b4d2b41c95c3e527fbb44a61e2253b69890a2a94a2606a721e4a5217f88909794a4275b692549d0d11329ac83dabc9f3fd230b)
(br 105
(k 6 9 0x26c9d23e42e0f0d10b40d1744853c5c53c0d8221a698aa2c8d90d46eb60accf636a760bbc8f91f22f0b6091b1364dd1b539a62a9f)
(k 7 12 0x1164f97a73034c550dac88ad653ea30c1112a79492b11253b061612e2bd827d2260226e53a0248a24ad8a81fd1701112a7518a741d0b1252b23eca67e4852983c048d93e90a03154dc0c22b0d14699c5d1630499a5dde46d3313353b048590ba1844b0666975eb2c8b877ccc4dc0e023bddac3)))
(br 127
(br 89
(k 6 9 0x1cd123c9413ac8c4f4f742d123c8f742ceb212868190f485da5044350e895d9ee1bc4b9254c9cc95a5292a6e1655121768a8917392772d5d9ee4352110d94d0e1691)
(k 7 12 0xa330c0ea76be4ef61a3c349293e81dc0d43518348bdb7a249121a77a067d5da9c12e46df35318e909215e9257c92d86c8d7607d53c8428d2345c3492a42bd8588b3e4ef3b4918f98daed864e52d484ed27290a4b0b4a6069b0a5ca50b14b949768b8692377878c8c51b057a2c4ed43ca9aec8da9c3c8ea1dc892a89b1dc8934a8df2cb))
(br 97
(br 172
(k 7 12 0x3e4c73ecef2464062e1f3330a334cc735d2e3e15ac78d8c77da3c4560631c5da0277c36463e45d9a70d11580b1e3e3ec63c7e360ff151167c9deb118e818fe1fe2a4bc062e9b08b8691f2667bc5d1b7c9decb2064c9da40c81c5d260e232c5cc7435eeb3)
(k 7 12 0x1e217d8e48d0777a6ccb0f15689359822c973ac3435976f122e7784bc063ec74d863c7c7ca1b2327a7dc5d1f6d196116972c49347825e030334c3e5628b20ebb12d1ec9780b1d367d0ee459de658f922d1e15f293b4f759a44183013b9de22e77b04f91154584d7c9de91478f722cef65845522933dd6727))
(br 147
(k 6 9 0x22cc74a582fb2163bd1745451926c17da3c10afb42eb24a50b1157da175944acc10d4ea2c6092eef65832beccb12715252bb11e8a8cb86bdc4352e5787b9853e47c2d6691)
(k 7 11 0x4542254f0322a839074f97a455f64a5073e431c54809f22032b8a9014552983dc4236ed83bbe069b0a7a2c4eaf53620ebd3e51e18283af44ec0d4ea31f24d95b3e5de05331be54ed310e3787b1be160a3809db0308248c2cd6234478e6892454eb3))))))
(br 66
(br 87
(br 125
(br 89
(k 6 9 0x8f93c2c5063af72429d9218ea8acf0bf4068a5165e455014a443ae64ebb04751945657457b9458186723d6114594a4480ae64e93)
(k 7 11 0x11b11d49bbc51906c72f4112ed09da2ca6362c4ed8c88930e2e26c5157a83172a2a8e173f0b99a89330c94c0d024f840a74ed2ed7b070518a161a062e5144dcee061426b1fc95a6e9dbdd8e484b12366390330d024863aa12e84da049f48c5441891126811638ba7f0148536cf))
(br 133
(br 89
(k 7 11 0x19c732246b206930f64988933c938ea2c5d9122ec4995d44d6d0314f5d927459488ea262e679bc94a4e0cb5d40e6e7b835a451d0de3d8d61bd26b99590123b37494195264dd252e50135cae8a99047ced178ea4223d453fe4aed)
(k 7 10 0x1ac3585cc1d26d714f8390751a3c8394639a6c455364acd722abf36c0c4ad0741895c548bc1c92906cf4d88bc54cf6ba7c1462a35c8f4489bc0e52206bf26d3209328eb68924a4766f158b8d767a2c495362fc958cf92a6d324d5214052576867c9467913371e256c51d3e529bc0516bd))
(br 129
(k 7 12 0xbb3b50124a509029992b3bcbf588d726d178088dbbcbf76cfc95a86172a2a4c6b808931adda24f293fcb95dacc6b9622a241a4a5ccad7626d3776be46b8bb4ae7661c1c4ad665f89b0d65dacd074ae764dc8bc6dae12b49976b3256a7a6c4dd4f9a89128438ac50197afe8b15)
(br 141
(k 7 11 0x4f9f24957b2b173072fc3fd1d5152e4ee0e0c64dbb5f2ef08aa2c8ac5cf94793f18f155f91526e92b3dae3b51783a8c3b5f23e48ac76563e60e1178aa7dae3e4949db1d13d76d15ded31421457cac5074797ec3)
(br 105
(k 6 8 0x45e0ef90f641d76ef0cf202ed5991977a2f3b1298c88918f150b95dacc3ebe61e4760e4cd010d28ec562f2b)
(k 7 12 0x35c048385cd161e204a2bc44c8813c62e918a91d516029323a2245c9ad328bbdc8390f3e45cc1dde0a17ca2a4050f59d147c8bf8a87ca6c488a09c68a2534592ace1f531f25045fc956683bfc23a99839257c91d49566b995aec2328bbe60e11ef941dde41c11ef98ba0eb120ebb14f8bc5656c3))))))
(br 92
(br 99
(k 7 13 0x7b9b546fb34c7bb0c4d8c328dee101485f69b1ed3a06d43b0c7da8d623ec8324a7da747d97ea31869b10148536405215fa6577230932c44caee5620669d3d178091b22ed32b6c322e61c8e3e971767b826e36c38fbe44ad264ac8b9ac938092b2a3253ed76256993ed177bacc494995da3643d171df1b22e184f14064a9b69899274a8a360af3f80a6df6cf)
(br 93
(k 7 12 0x41c94c3266562657e1b5f72327294a421232fd3e6b0714f4c93330c9927735839071218ea771b67bbc47cff3bcc6439076791b43cde41c96a6b1f20e8fa1d861363ba1c7f91b8f98ccf92be496a528ea422162661e7fd442661ed39288399df6b3)
(k 7 11 0x32cc309ac5e16b317e2f5969d0fe9f9ee32d2e83880b5cbf8183dc8c7fc1c8092ecb5e845d6245deecb10732d6227acb7bb0df22167d88f1be2eb13dd66a32168099e1ae659365733e6a2569726b078189b137231014dc1c999328ba5c53d2e4749ac5d36cf77841e369292b4962eb13dc4db3df227f2545cf72160df0b4ee2eb112342d174cb3d66d3)))
(br 97
(k 7 11 0x103103257153b58e142fb7bacc20c83c0c76bbda6204fb4ac30877c7502ed0fb50bdd8ead1072b48f11f23cff7cb2d46514ef1dead698fb05f20e2a20d2f2b1f68da3c23cbe419dead10345cd64ad267bacd8eb107da0f0320e3791b8f86d22c637fbe4979fe48df648d15958f911b4d97c978fb1c83bbd42bb)
(br 107
(k 6 8 0xb319e24acf4f901456060cf9bc5d035690f33d0359a8c95a0613f378b88e91b9abb5de06b8ba3b01035c5e6eed09f9bc2d66d3)
(br 127
(k 7 13 0x26c3b537032064844961676c0d0751afc5897a2f4495da49562f951b2c929160d6c77683c9254d93750d252a9214953f48a8e164ad0b7bacc9593d778c7266efad92b099a79da40c184bec72f64a9b0ed50525639258193d20e42bf102908ed5eb2e460ed39bbc508ed49546cb12b4f5da236574764a9b7c8f923699bbe0e4949922c8588795bdc9689942e4a28a998ca0e5521695c747692d92a4566bb)
(br 142
(k 7 12 0x8ac5ccf4a4ef11b509de1964957f1b4faec11eed33d461db2d5d92b28afb7b84cb3c27681b0bb5a6b3048e028db1d460cf7db1c404cf638ed33dde454cf3bd018bb4d5a10167b1c4e93f808cb4950167a8d7a11e67a8c498fb67b1c22e779adda27f0167b4d662cc455072ce562cdde8124a21e77bb4ee3f8c746d3f3b08dbbcf948a0290b3c6391b778c746e42991f627d0f3be823ee42246c780af5769b)
(k 6 8 0x146cb0cf4553ebf2164550b216cf51865c5ca2bedeeb324a8aa8a94873166819687daccf97b89ab2cbf19e7cbbe36bb)))))))
(br 58
(br 107
(br 105
(k 6 9 0x3e4449971712981a3607d9dc643ecf582a7083a2a9d8690d0fa53a7606b71220e6409548ba1e85a45dab316625222e6f1581887a368fd953577885d048abc61aad)
(k 7 10 0x16e9d12981ab44584eadc3fc80bbd16a781850c45a2f335ea9d9612653ab5864544bdb49159b047c91622ec11fe87acd962fc224d24889140c5c4557e56c363629c86c550122a4552953ab420d01839f2184a7a2c494b2a760880cec09f3b5397f4f8aa7606a3))
(br 127
(br 162
(k 7 13 0x26c29c9b5ea0626d8e21a29d0b3b607233e57ea30ed7c87ca9c85aa63b5f2a360b2c48d8e60856c6ddac32567795b4d94e26ca72fc0612fa75365fb1ca0c34494ed4d94ebd918cb29c5094e5fa32ef608cb0a319d3a9b246a7092c6d3abf7caec48c21d464bd0d4e3dd0b568bb40c5dcac244c192c2ddab3)
(br 146
(k 7 10 0x1030a7658a76189159b0440d3659b1c65a169c8a1a9cb32fc85a6e063e45fc0cd217f031965fbe440dda2fe16b348a8c2a8a36089b2fd3a2f4f93488698f2314240d4ec13e886c8c2fe064cd4977b04f92cd22bb)
(br 170
(k 7 11 0x103276998ed91aec9c89d90c2c4650d2f576206a330c83aee664e52117659d06162ed0b4b41de9d2657719769542c44eaed0b45890a1a48e067ca8c5eaed4e18eb1618bd3e450aecc7305da690a330e66246bf5d90d14f218587ccb43bcf95dc65da91)
(k 7 12 0x59996399368b0f25d9823bd034ea9cc32662fd4e6193329c63b0d5a26c459867710b4592324291c0d4e1765fa0ebd40e6661a8eda550a71eeb390a1a17e8b29d3a910a732cc36098e21a29e0620d8f2341c8193377b05767d))))
(br 97
(br 162
(k 6 9 0x1f29b29cb309597f032ce2a256f98da84404a78192314f030f191bbda6404f747d1b21b23036bed0647d2f80c558e11e8d880a3e2ac73bd82ad)
(k 7 9 0x1e225e1a48d1563a3448d1563ab4338e6206d322ac112f4a62ac756db42c4ad639764b8ad609f4598b3398cb206a778825c6d53b4cf786859ca5da910c75096223c328dabf518c75988f0ef5d8ef60a85da56d012023b6aa5262ac7135808c722d0677b055b27))
(k 6 11 0x1037dadc1f29d3b87777aec3bd3a10342e4a77a75161dc9a9f2ef5d811b1b3291e8b0f9929dd46bf092a8a466ab71183494e8b14084797f17868bb11eb177b2c7ba1633d0b51976b3))))
(br 138
(br 86
(br 97
(k 7 10 0x8b92b40d173fa04408a77ca8c809e256c7ca0f1b2068bbec3fcad02af08f599172568dbe502c10f11e30dada92b69234d6024349ac0491bc4aa304f14063a8b0fe4792ba494f0aca34ff1f22f2b2f89386d8fbeca2a3b2b4188f9f73528a204998ecae02c7)
(br 107
(k 6 8 0x24c9b8a722e8b869174fa8c578c185acc8b91608b9bb054f03055475162cdda1e30d25303538b31123fa7c9b91d78a2c18278a9eb226ef18ea062ed3)
(k 7 13 0x1176998e256919f6c7809170931fda72b78a6c17e8b11683858acc2d6645d294d5f609f22e1669836c2d6622e59a04c77dd643b60e2054e4d8a7698a327d0331df6691f2194f14590d3c56626c26512b3182fb639567614e7da044c9f62ccf22cd033ed03651039bbb40fe49cad3706581c051676840c0d4e155f735a283c4d39bc6c8b9670b09f6989945d672b27260895d14c780bee3aaf)))
(br 78
(br 107
(k 6 8 0x26d024fc5c58e2e45d270b22e28d3ecb0a74f9169490e20c565129ea9c4f5024ed46af8bb4c5b97e37916112566324dcec466b3295384dabcbf27627d8252d7e4da8e2f03)
(k 7 11 0x8f0b18b9172253ecb14522f5511b94883858a38bd25162ecfb22ecb4fafc27d9632d6e5d89f1f2909171f665a4a2d7f1d1f229ebb2fccf45d1645cfb63a6c14717838d331d1e42cbb13251c0d7e3e431a7703083cee06ed0ad90751a0677174d8d310b519a717117699178dbe426d1a1649b1373b51c0d4e20c4da8c40a770327c9d903419294753b51b1df6af))
(br 142
(k 7 11 0x4d9f2a334c27d22bf0f922d4608da8e2ed74fb043ed1b5394245b0c28c9dc1d4e28cc3509362fc9b2427889b2fd22654592b42cfb1494dc6d3e46df2af2169d8af7d89734caf95827e2ed31ee51a4495a167dabe6e15f371272b78acc2ce567d8fb4d8fb26c49cad86c7)
(br 107
(k 7 10 0xf1137a8a72652375529214eaf9dc3421ad35b8f96084fced170a79db4c34c938bc2c4591b53c0d5e69078a2d1b51886a52b711780a522771778acda61c5013c55e102819f2a303f91265c5e369f12678acd83590499969f6090317f1b51845d270b12626d4f03578a343c2bd272b14f0305757c2d6691)
(br 97
(k 7 10 0x18efb32c8b98e8f1222bdee49acc2cd22bf18e31d1e4d86995f0d5389b2fc26acccb1e2a748d3c20f1b539362fd162bc8da2ea726c5fa2e1a434a7a049b1013695ebf8187dabd662c4fb1f6b326d8f59)
(k 7 11 0x32c4f88ba4c32b3d46bf19e33e2e498a35facc5f8bf8589108f8b99e4cc2d6617e8b27cc70aa49acc59a45f618efb26e44acc5895b405129b2aa86a9c9ba0e31df64793620669c348f539a47d820562554d88b90753e068120669c354e404c142c809e2cf11e40a9d67590a3538b1206a74d8a759a4676af))))))
(br 146
(br 94
(k 7 12 0x9d5cbec4488b6793a3b43f9f29d81a6c3e476a16b37f887acc80c744e4618ea753608391d4448cb3768a8c8e02651e47ca7572a310b25280a2d1b2467c99e9d4d88128450be490aa28911696acdfebb0a70734d966cf468a73e48908985accf249d0b3ec809f3030a1aa681a2536bb4eabc14ea308d85acc398ed93b2c4e832a2d4247512bb7f8b329c8d0bb40d4e89578a714eb3142538734eb2daec1)
(br 78
(br 124
(k 7 10 0xa726cbf0ef29c9b8d8d72e46bbb62ed31062dcaf4d8a7a6d4e5f8a70a343b5e6703057a9c8e95e9b4089f1bd122047fa3e6f418a726c8dabc246e290ae420cce5fbfcc640c81a66ff2044d97f1b0bf8d994554384dc6d9ebb)
(br 103
(k 6 11 0x11b1ae93c2c6b9275f9623eccb34c479966b97f1b4f8d7136859f6af40c5c46d365d893c2e421964ec57c2d37395892735c5d8775ccede30d0d33ed722e4bb4db1c58976ef)
(k 7 10 0x26c57bec5b8948c69b57c0c26d5e0c2c75cb4c4d9a65f877b4c2529b40c0d5e2bc5dc346989b5db1eb6891de21aa331c29cbf8189b2fd8e86aedfe2e2bb0b30317e2ecf116e3d954ef0d0c2818831ed76c75cc8c5f8ef45d9645e3a2164ae66a4afc123035fa8c3bd03538875faec28e422eddecb7f8a322e1031751b2c4ad1b45d3e4edded3040ca5335191953c0daec1)))
(br 70
(br 96
(k 7 9 0x47d3ccb8bb0c6187ca4dae3e5fe3e63aa11596b88bc2ccf1feed4890122f0b33e3a9f1da589298e8b32fc7cb2dfe23ccb619171670122e27e36cf6ba8c5f893598ef2cd8627e99ced1d22f277d8a317e8b27c44ace162c45991b5fa4caca2606af)
(br 87
(k 7 10 0x1f6285de5f94f81bb47893b81a9c404f11e31d3c8fb3bc76b1caa891da46c76c5da614e4d97eed81be43ed0376848a3b293ed03498fb40d4e12450954539da9185acc27ab326e7626cd78d8a31368b27c24922b38587318f39475f6cf)
(k 7 10 0x162c30a742d6648d861eccf3e48596267acd734f1661f2a733cb35ccec7c8b92ce0233c4ac9b8099eb378c745b962475662cd861232cea2ed166b11f634cfb4db3d72c70d77c99e35cc3ac859c0426d66f18e858be45fb3c206ff768bf8592767acd22a3)))
(k 6 9 0x819f2b72c458b1c40a6a53e062658e1229f67aec7da063ecd3117034485397e2774f4dc0df21f69167abc618619f68f5791b45c61d2c77aec619ff03538c32bcbb19432be4619767718632a2d42c1))))
(br 154
(br 94
(k 7 11 0xc233d8e22c81225769b10346d3ed708b3ee2e3b4898d823d831ba28890cf7dc063aaf1363b49b579010b341ca8c8d1b308f2ed51ae41668d57859abc85996b9166ad4b8839f62357e42d6646ca2c0d4eaf102b9518638a71fccf51881a36ed57880c7576810c72bca367881abc9da8d4e8d4d853b5c29d72a331c80aed4255)
(br 86
(br 42
(k 7 10 0xc3053c6d0d6191b6ba8c40c94bbc86a2d86252a1305aed3117819034ac50bec59c2e5240c44bbe3622cf70c39394f2ce070186abc25c0ee36d3d2f0169881c0546b910357869a5d723b5014d8c1142f708791c0443ac586c7)
(br 50
(k 6 9 0x33e36d729241e02c313e41e067cae41e48b985da187238084dbed9ec71da80867a6d7224ced6b891a0f2924683c5d86d326e7688bc0e023dc8bc2d663b5038399eaf059c2e4e819ae22f013dd86c1)
(k 7 11 0x22ea8902d730c6ba3a8b08ba0629ccf8d985ae61972a31a65188099e614d823e2eb140586c708ba82b890733e524940841c930380abc42cb393a061179489f8fb4c6992759c2d036b84090322cfb291264790145c5d86c1)))
(br 70
(br 50
(k 7 13 0xcf4d8cf63ae43dccf2462e33cf763982b316633d7e1dab38e91b2cc8da2ec16b986a305fc2c5097e3dbb41ae77cee067d9174ee16899f9173b4f70492462f0b59929217171292071749d3c4e6171d11276cee0e46c9da2f0b609071371b1ae4d96635d170b3ed9eaf)
(br 42
(br 87
(k 7 10 0xfb29e29e77030f731cf19d99f1d0b926dda679ee3ec9da06a744c6c4596635ca726c8b14eb39d890a3a93acd9f0b1e25c98e3c459ae67228c4dbb4b11369316640536cf398b32fdee2849342c4dce67895b63ced131725681845a4ecf85895ca50b1a685c062e14f29405870d)
(k 6 11 0x1ae45d86a7216b310d91a3629c9b588ed26c7694e85b5d662c4d712645d6245d4e29c9b67d3c53ced72d3186508d730d66c11865c8679dab94db1c26cc78e91746d0d6b829d0241e1a63a8586a3))
(br 87
(k 7 10 0x12b40c2e48f26dda3c50353c6c8590342c7b9131bac8459670ba791b1f6459670b93ca42e49b588999f71d1367d4491b0b385ce490a370353cec5397e1a65f1473b4490b30c85d3c80c744d9473b838f742c5cac2810f224c0480a16f11ee76a456606ab323c89126619f5831709b9da0e26c8bace1635c9b8d8909cc90a2f3b475f6cf)
(k 6 9 0x30cb31666b883a9d860b18b99e9b27648a9d72d30ed2c41e536cf5cb1c305ae22d863049b30e3a2cc6b986a714e67a6c1cd1b67afd22a3))))
(k 6 8 0x18658b1c6194232cd3206c353b04679075396232cef41cc1508671de33d3f1b5caec8394f81893a06fb8b9031729bc5e1627d5b4f48189f5dd0c499a641c8981cde36af))))
(br 50
(br 162
(br 78
(k 6 11 0x3ecd3282768bf8588328df72716e3bc8cbed5e5f8fb4dc0c2e576638b9819de50499868b90f69b1f645a857b232062e5a61365ca1ca110e915dbe411b5dbbd22cf1de17ebb32dfec1)
(k 7 12 0x1229f061bbd82a11de81abc40e027698e40c3fbc5a61846d1db0351863bdc2058eed91831d86f723a5195eed598b31197da16af202c3608c1136c71f659abd9ead09b458af0e26597221c7c966b930a8dee136811513c55e99678c10cb47dfe24659ca572a3236af76816e65c8cc29b0be3c461678379024a50f5320d66990cb45837a2c30be5234da8576bd))
(br 78
(k 7 12 0x1da8b9f70733c67c9c2f666768bd15e5ec1c65b3cc18bb5c858bd40cef999daff033e2ef15790b4645061a5ec6c809e240cd332d83176bd648b857c5d0315e5dbbe3242e1a45c85c9c99bfe4291091c5e7242c999f68bc8c8bb3e42b90bb7798e3ed330bb77bb4c63c4ef31c6bc853221635da73f41e2e3ec519973309b5790751c2c22536bb5e8ef0d38bbc4998bb7dc859f1d)
(br 94
(k 6 8 0x7d8cf4db1c475f61fc89859da42c8ebed9eaf030c760249d230cb2ac65da1371d67a8c2328da6d5e4cc20e91a0632ed7f9332bc25697a2d1b30a6e3abb)
(k 7 10 0x26517172d31f64c9072cc8ea262eaf172435214754649d0357983010af2e62e08157c5e72166c70b348abe3215e639b44918e6115e7c8d359a463aed11d0918eb4d662cc8db5c245671d51921474909827349d5ecf10d4749945d5e1662e62e475a648d8e61305da3059ead))))
(br 94
(k 7 12 0x539422bd330d0f2ad19e5d8bb4ca335103ed7651a9c50e168ca56b30af538b6acd7653c5dbed9e9b4c83ed36bb10ec1508a328457a655b29146539552bd364c8c156bb429cbf182cb7f95e106a15c8fb085c76aa8698429ced4ba4667a05369d)
(br 86
(k 7 11 0x3b476acb3f48c3ed5e305861ec8ea52973052333da6ef11d368f733cf2b32027699e2c43ee3b0109925e3aed09b69c7ccfa78d323afb236c37b85899f4f3ecc33b646c70b380881c04f10c6439329748cb333ecb0d)
(k 7 12 0x3044dabc2be7e91c0c4b97e4db1c4dbe45f8cf172418832e657235d8b926da64651d48df6266633048db3c6787b5787b5cb4c918b99991b76b2c8da328ebedde2dc53936af2fc7d93653876a1d7e3ed7323819410a7a090e29d329748ccf868bb1060eebb77ccc67ae422d767699e9b091a36875d8ed81afdf29d)))))))))))
(br 128
(br 82
(br 99
(br 95
(br 125
(k 7 10 0x1473996679d24b3a9249e4b3f07b9383d91eb33ce574522e9f9030bba2ace5627f099187f2ecb324aa393d043da0651c33aec51d3f92bace60ce890675da3e871ec3a9093dcc28f5984950abd24e7551945425e735)
(k 7 11 0x3d90d4ca4c47532475278bacc8490945c2850da0a6577230a35e89323c214d6a38b8bb11e3dacc931255989b49d258fa1aa34cc2c8ea4e1d41acb330a1cbd9294f284b38b886a4c21c7f86aec9b2cd3303035cae2e2b30d92886a4c4364a6b26abba78929ed0b2ee12f30a1818875988f47cf323e50aec9b282b34c91f23e47943238488185391dc459a6452d4790a6af310335af64aeb))
(br 89
(br 117
(k 6 9 0x12b0f79ba56af1627ba3c3b9153390e3dd1f1f2325aa1256888cacad3a8ad464b511ec3af89295495b0cad4c9092a2a4c6495c55e72f)
(br 149
(k 6 8 0x11f08f61ac45061a4345d8ba3f2f2828bbdc2a8f29093f43d1f23d632712647823cbb2f05f4592647bde2e1e4a0bdc3cc7d331d)
(k 7 11 0x1351e72f1ee9b90b96839c5d0b4364a42e3e2b49b24a8bbce5f451267d9232931f4c83595b0b3ed1f8b81acad85c5d2526efb67c744793648d0e0d70b3987dc64770fa9b54897d1497a474113243d0d7709282282753cc8695352e4a3e94ec210e578ee8f954459f6a08f33dbbd1256c91aec9fbee321f6870574499ea30f221cda45ac55b27)))
(br 92
(k 7 11 0x24c1ed0ebb132c310b3ad2651851a65860ce3dbacc335c7c45d4649495d1484cd5e61632b6192518692cad3575a3c798936194f29f434ac97bcd76ef13e26abb4387b9ccc34786b24a8f51bec81a4624a9aa5b031f66791d4d62e79a59230fe8bb0c4957aeb14286c0e5e4743dc9492c348bcd4819f6bd5186549448d0bacc3442a8475c7c4feb29abee429b)
(k 7 12 0x90a46fb40c9083e9e532c3033c0d762566b2c586187497981826b8ea6b2105ec8d352574526a8f39986f7212424c39aac5f6a11037d853478ef0fe8f3ede623c8aa4efb1f64386d5888f7b8d6f3458eb1d6434f32307f1ae5f034d8475090a72785a3c9b0bd8e88ecdd2547e8a23c530ee5747e4efb51858878a4eb177a2c0d68fd2cf251a6c868144da309d5461a47558a3d86ad))))
(br 134
(br 81
(br 107
(k 6 7 0x11f0ef0f0970caa99f94f494478ff17a5bcc4be96454a99f8af4fc1f9ec22e6b1593bec19f4f9d8a5d3d3b9695953d3b928accd64f03)
(br 101
(k 6 8 0x8ba3f4523e8b88fd2ca0c3e470911e679633dc37d2e3e1bc8f1dc8b87cec568bf23c8aa7c45b3cca15a5f9d4651c4459a57b27)
(k 7 11 0x42d0323c81bec4f97acf08f26cee45b0c1dcf65eae48184ca2e7dd147d83faee470930ece20691b0c858bd1ddf7273a94f30d2727cbd92afc389255c858d5b52e5ef317647e9723848cf2bcb1a97171f61de0657cbc448ef3f2b70f27e84c7e7622445512550da15caa22c8f30ab64eb3)))
(br 93
(br 101
(k 6 8 0x11748c4d696a18bfa49179ec9c33dee2c487106f7ad9212c4a73b22e8fa562fc8733e4e0dab123e873de7745)
(br 61
(k 6 10 0xee3cddeb909d98481abc91c24d64adee48ca5ac6a2caca7a570343a9c21e4e1df2d22caf9da12b312b48d3253de6bf)
(k 7 11 0x25b1f48c53d09b28f72752522eb32f1497794953cec1fd094ee5e162af424f75088710eaf0ef0925e95bdd4e0ee589ee43c9c3be5a57cec41c25667129222cfe29c9713a832127f22e5e515591166129e4b4af27677211661fe9709358a727a95acdee0c236a9c368c22aacd0e12736a1c54a0c549fd7e99)))
(br 87
(br 89
(k 6 8 0xfa448e27316c8a9e25660614dde16c5315d5a790e25691e2b52b2d8a12b4712b8a66d0359e55a1ac734493b4bc1cd2795bdce255)
(k 7 11 0x5fc5c154ef2b5062b48f06d47a0c938a9524fc77d8d09514a12fce6fb0d7499321261547945cbd5a1f6ad2b290a9cd73dc0c42d7a5482ad3cad818ef2a5262a4ef14e6bc0cf628aa79f6ad3bc25d03456764ed2ba2a9cd745bcc2066d2a5f6514b19586d2a454cad7ec3))
(k 7 11 0xa726cd720645b0c40d7e3bc6ba2d86276939dc8b65a740eeb9618485367b12e4fd16f330dae1274250e40d273c9cc8b07b23c8b93bdd664ec91a3f091630f0e64b8adac49327acf45c9c4b9162cc61a2eb6f765ad46184dc0c4b916f3116c36b90f19e7311e67a2c93986f7598c307f4cc0c79986f75f86797e4b92113eb133d1727282505630f22e8f93d17a67cd64e9dbdd96a9))))
(br 92
(br 94
(k 6 10 0x1072d10b351064dc95d6bf1355f9eecb1d63dd9697135b39171d642c2435a6435899cd63e61a88530d65d1033591e7da741ad0a1acfe61928929ad660de851357da745f8de4398596a3)
(br 89
(k 7 12 0x21665a7acf0e6ac93b32c739e86721e6b0f121a5a6a27e7bacc0c9ea6aeb25a4ae423ad279ebdc7b8f79e84ae964ae772d22e77a57450f7959df3d2c89dd448c8f795d152d22f3d3692f4ec9e9099d8673dc30c265e6b27a4b5099dbbe421543d99d090ce42ac43690a1acce879aaec21c9f9093d368851f64f62e6d0993b93e3789935c86da1b46121c37a3e9fbcc2aa64f6a3)
(br 79
(k 7 11 0xfb13b6bbac9db2c75996970eb67ad4659352064fdf6d79d90b2b29aa8afb0931852e93b2e2ea307d338f64ecef15992c0c28e4a28e7b172c9433ec9dbbc43cac0a66728e8a9ec5cda3eca1b3c50cf79ec5c27509539360724d985968f881cb5df3b9086d17e43907284495175890f43ab99c40d0e7b1f63da8e6abb)
(k 7 10 0xbf17e96a3a2d497943acaeca3929644b96a21cb12fd7629e92b5d47351864ed762fd465085f1fccfa189717ea36bc84618c34b82fea2a2cad4307b5385f33d060be6b3ed0e0d68720d7f4f5d8bf0fed70653f97efb519b43ec9b1363fb0c3992ecb5a85897f3516f9da3e50c849e857ed33b908cf4cd079a9643387b4e8c3969b576ef))))
(br 120
(br 89
(k 7 12 0x579455da4a8711f4ad76bf09aa5a57d9d3b494d6a316a0af5f947518ba8215f2b4ed271e6eb9293b5049ac5e92276b51169dc5c40e772590a242257e4949386b9dc5d46ad05d9d735438a0aa5623ac8b27677aec28abe427d)
(k 7 10 0x13b3ea3ebb0a922cfac30759ad7a4ac4d857d3cd703162ef61ab448433cd703097c8d7abb8e8c104ed3cd66d0bb36bbd86a7216799860bd17aa3b3c7606243671b4bd27dd63ad0b1d661cad17478a32ec2f49f99a4aeb8fafc22e654584d62a90aa449435cd517177985f90747d464ce429f0659aa42a97585f8ac99547170cf19f4f5189b5fc7427d7f250ee458a7b0caf3e8b2a8c579175932c8606d7))
(br 78
(br 107
(k 7 11 0x45465a5c79ad4c319651987170937d897658872fc41a664edf721758eb0a21ae2efb51a7c2425fbad0645d3548475afde6bd15e26697658972bde649d86ef0937d8164654fa0c93759e64859626cbf61aa4618a72b29b4387b0fb41abc3da9c3eb0c3f9de9b908af26c3b95e895189926c4ca8cc30ce45d4753106359363289f92cdd7f03)
(br 101
(br 119
(k 5 8 0x4397e879cc54a4e2c68a8b17a5a8c13ea5c9d899a87170d260cee421f5623ed7ebb)
(k 7 11 0x12324e30def171ee5193628c6b61a3c61c3c49935a984bc84bb1163e906b128e763044ba0c9aa8d0e25c2fd26bb112455270d6bb32a8e2e9f1ee8788fc84f721e7b9f52e164fb1f458a0d174f8f74789b22e618c38fa0c8f5faa40f795a2f6d494b2116399474b1eea90878faec4fa3e5f87baa51f2732893a4647a1e771219190651a7c9388f21c51a7e7717b791f10651a7c49d467ba3c75afea6bd))
(br 95
(k 7 12 0x7dc0c51a7c47cfb75af41dc45e6a6d2f6062ecc317af317aa3b38bb28cbd1d64d97661aa63e2a51e304a2bcc4393621cbd39986671868f13e5ea8df6650fb51891a1c49947175d87da1dd6075398a2a6506eb22e246834caeca2bccc35487da8c8f9f620c41a8eceeb5e857bec959f679aedde0832f8c33aea22b26c265d65d9861bcc351d9c28e92214672cea3a2bee0659)
(k 6 13 0x40c338bd3cd3b2eaec79a0640cef09f40d0e3bde623e35984895e9ec7997a1f67615448e6a4fa2e95a065943b043ed7a77a657653d2b0bb2cbbd86a7))))
(br 71
(br 84
(k 6 10 0x22cb1beceb3cc99a4e1f5ef611d63fd2459cac28dae2c45ea8c22e4e95aa6f765d1c45c8baa6f765a5c2bd0e32c65cf465d1562ef)
(br 94
(k 6 10 0x20cf317e7bacc799662cccb43879b2cb37bad4399ee0e6f765b044b917a5892a763895b1742865b064e0f79da4e34ab66e16684a4f0b14b359ee8488b93b2ea6a3)
(k 7 13 0xad153659ae579ac6b88556a8c266cb5196216b4b35b0c7d9962fc0e6bf30a1292917357596a4ecb7a969388b8ab3c6b95b1751a7c619ee2146d0dabf256f75794b4ec7591f454619dd24368a0cd54930ab546b3065c9d09398fe4b91630c58b2d8230c3ccfb36a1c45ac55eef)))
(br 57
(br 155
(k 7 11 0x29a7c6d0d68b7da840d6bd07b45c0d5ea70a32a5e6304bd10ea975afc49d032ba16678fb7b9035a8f733c6b0fb1f9c4671f6958f25f92b7b89d885a2cac8ca0ea2c0cd6355787d9ee8599e425412f4d6351f63599e2bccf2f617255185ea166f2fdd6b3)
(br 89
(k 6 10 0x4bd274d47da865f8d7171ee9787b5fa1f2b0d65fbbc3de324bd3b42e7a21c9e9ac2abde56087388fb45d0b2b5fabc3589d933731acb2a3176678b7976ef2c87919e61ac4faa9)
(k 7 10 0x6b04f9166b5787bc5d761822eaeddea111613b79a1dde11979bbd8209b79bbd76a721e678cf6088b9bc3ec3c3eb3d5212e43b04bb77b2c368eb40d3e45c428eb1d70343d9cb20da2c85957982ef1335d9469f19e3f8bb2c87f32aa5f602cc5d76ef1175da7d42bf)))
(k 7 9 0x9f20ceb10353a2c26c7992181a2daeb5075a6dae20c9b5faa414c54a4c8a952837d9d622c9320c8728a90ab26b2fe06af0fb4fa0624ecf5e824aeb819ac3ad523ad275ec7d7e3ed1727c7989f7daa44f8995fc0daea3))))))))
(br 90
(br 92
(br 89
(br 81
(k 6 9 0x790771acf60ee3791e6169937217434fc4252e47d2c4f48283ced4e810d61acf61ada68506bc7caf908731e50e0679d831ced4e5534d0215449caaaf43c5749a2ac7cf689)
(br 123
(k 5 6 0x13714e265a67723a8924e25f4b4fe3b2b212939d73d)
(br 60
(k 5 9 0x49d031ae24c6b81a7c639a6758e656d0a23ac73ac35b4e961ee069b0f6579a620e449ee06a7)
(k 7 11 0x2144b94e8109b978d313246a7d9e53c8434cee35d121ed36958f32648fa56bb2bc57c0e764ed094fcbb256af34ceb9e8a711a972767595e3ba7a2be569915e3da6e5e6b0d3908bb1772b34cba4851a1cc12f350979dc849a670c64d93b699851219c5d94b65a7695a5cfa3eccb2eca70af93cacd3409352572112795a050a87))))
(br 99
(k 7 11 0x972644b90b19c7b3ad2634c4bd26eb35c7c49879a5d76ef0f60c390902874c89ab3ceb4fbec25e7b7989d25d860cf8fa574b69895cbc3ccd5d68f1d63d9321ec852249990847a247b3acf21a681a24970fb25f1f9aa422247986c8d0e9b)
(br 79
(k 6 9 0x3ec3ddf6cf1033ca6c839073edaea309b10e7b28c7d936999189abed9e2068728e0ebb107928bb95847d9e7928e6aeb)
(br 119
(k 7 10 0x1074d94f351966989326ca734c5389b69d2e6a871076189733c25d025d5dcbc1972734e2e34e4612335b4ccb09735aeece12ecb09d8ba1abb22e91b4e7626ccb21e1f3d12e26465d0d9e2ecaf29c65a5ece2ecaf24c91a6c5d996972f834caf4d94f2333c3cccf5d86f21c8165a5e7721)
(br 64
(k 7 11 0xc311ed31865da64af13b4ada65da9c69a7e4d646a31ee51a5c30cbb4c87dabc65977071f6cf49852c6b56b4cbb538bb10e7bb2d2e32c8f2167d86b35da634d961fd768919653a5c5d85dd0d4e659ae42d1f0751c5c3ed074985dc1cd74b8ad15e908933c9ed4e3ec57b5c41d5e0f7250c73b9fa9d4703)
(k 6 11 0xa1a0e41d9e870cf9acbc4b8c32ee0e67c842ca8c51b5c518cb9594e2ed03176871122aa8cf61f47923414640d0f439853a469ec8933da70d))))))
(br 107
(br 81
(br 132
(k 6 10 0x6793f2119632e0e67c5c39875a5c759e6698e34b49d02b30cb838f3599276791f75aa42972f799f70d)
(br 142
(k 5 8 0x698789031f75acd2120e41c65224731713622e9d9fd12276af788650caaf948653c59f03)
(k 7 12 0x732742766a6514954d4b4ed130d12981881ca62e22e81d4c81ca6425047325c1e43aca67f0386db4598ee2cc759dc59a6cb227c4593e852647599e813291721eb321e33e428ac0c79a064fdf70d4490d22a304cf454f18b8cf908cf86a2c23ed33ccfb86867c8444c560622465b3e2e8108926469a361a4bd0f1a71f40acc8359)))
(br 67
(k 7 12 0x41c991c434d668908192a5a434539cc86a5e5e08153936651a681a26436d0eb4d8a726cca32cb326d1224286acc9d0fb3cd034588b204b369a9c90a3e971a681a2a5989d4b91f75a6c835904bccd9645de67d907698bd1364fcd51f75c244cd16197333cd2e878b319e304cfa7a2c598f683a6e062cc9f4451f7590d20e40e1b2520f211364ec5da67d)
(br 60
(k 7 12 0x77a3c549de1ee0619f294dd16a707f819de9b1f67583ec951d8191d47d1769a7c2249b9488926e6eb31e6619de30ceb548eb59cbc26673455278b8ef45c6796675aa6123bcb322234e2e2ce4e9f0cb679d6a93ecf4598b315233e96819033ce6e8b5393234cb34f90727e5ba6ea99cd3640c9f4ec8424e579cdf66589b22aaf7989b8193f11713e40ceeb31569844a9c9f0af3da6c81a65670d)
(k 7 10 0x4dbcc54d7aeb08b8bb0c7984ba05d6b312e264975989d08a995164ba054e27c59916409e2973e83f9df030f64c8fad31e24ea5d372126683894acc69c36162bc65ccc83a2a59b4e2e2ccc33cc4b9861f6c11f71545ccc52d154e883d2d3642d4b4cb4c4493633c8926de68385793b3b3dc0e4230c3bc86a2cb34bbcc5792e4d88159bae5e6b))))
(br 132
(br 89
(br 53
(k 6 10 0x9b3ac919d6af25ebb15e1a62b5168730e965da043bd161f57610e9925e8f9c52f0d12ec70cf9189b4f61654e0e21b233ae5e73)
(br 67
(k 7 10 0x549d42a58626dde790f224c574085499c5495ceaad19e52e1e19d358b93d5055393867978fb3ad5e19c4b952752b88f0eb2ecce81839f428c83a5cea1cc972b97652d4e1346314c57548eb20f539a9355053d21e91a4e8f94c29ca62ecfb2bcbe1a71)
(k 7 9 0x9b6395e5319e3990f3ad5233d5b93cf4479366193f47dd629ccf39d2c2b51e10d1f4d8f33ad261ccaf6794f2f13e52d1e24c42a3ec633c9f2828f939d61dc40a5d8650d5b3eceb57bdc205762b447a155e0ea57047e96973aa3d360eb0b21e97aeca727a54d4b83b3ce6a3)))
(br 101
(k 7 10 0x4b99f5308f4e88723e9ba9af460a0e41cfe8f99f2103eca61e205290711f502978f8a99cd9e186c133c30cee9e9369747c5c4e839a3d8223d9e102874bbbc13677878c321c8fa6cfe52d1e49c4d62e8f88793d6c1d54647d0f234b843c8d3d09728ce643ced9f0d)
(k 7 10 0x971a633df64d46999e818b8fb182c334dde30c799d69763828df72733c97868f31f68726c63bac8fa0e75b0d52ad11633da64fd0713e7797ac12963bde6859f6cf3984587351b3d523cd2e4850d25c94c1d76a7)))
(br 142
(br 77
(k 7 11 0x23ed30f6c711e47d8eb31f661a0659894c0c4fd5794acc599d681b1e92264639e552252b35ecbc1ad0a166c73c84293b17aa89fa5e77acd121de6b1378abecca2dc9f89d9186b59cecfb2122e818a5a7f1f23d522747891e711957a24a27f252b4af2909ad463ef123d66a3)
(br 117
(k 6 12 0xf728c6188f67aa42bcf135c0c1529933d1e23dee40c47b0c6333cd6c71297b97acb13e4786b24c2ae6f23caf25e572915ac79788fd844091f072b48f95e47a25464ac2be6e8123c4992b4cb1deeb3)
(k 7 10 0x91926f71037da8c1266b8191540c937d9a622d0308d2c8fb40ce2bd51a9c44a0e2147d95895ca4c7978890d4499f4839039595b2f3c84798f2b7b835c1c3d90227f2342d3bb6a2440ab546b305f4e830b1d1e45422e5f0311ec7358c718efb7b83b91f17518a33dd9624c4ad5e639326b3dd66c3)))
(br 117
(k 7 12 0x11fac8fb350c333cfaa910726cfa7d84e9e24bd02af33cd70308f26e3e12b8aa3c9abec97a6a25e9b56646565871f438acc7c8fcbcd611f151a661c7deec70479e4f73e84b9464dc7d7acb097cb63e20e2065f252531f2a857cdd274a41e4f7938c797c5428c9726e524fd357893569878cd52f8ac7eb2296814a5354ed2f1299ec2c4fd2f15e47cae531112b949294d5ee97c7cfab3)
(br 97
(k 7 12 0x1ac459447d08b31d0e50533590fb070ee23c6b41c45b0463c548198e55b6886a2c43a047baa422cc79ab0454c1cfa31c43bbc3ed021dc8b868f71f6876388777c8c4591f3ed8f15acab43b8ef21e7b92f17b68549170f3dc45dee971162428b608f74bc9cfa08b91c348a92e60c5c43843a7582efacb2c4c92615d1f15ef70cb22d0e7ba4cfa47c4bbdc40d326b097bddf681a4eb2b3)
(br 87
(br 147
(k 6 9 0x45a8c79bbc14d1621d2656546fb0ea1d4e2449370799e95a930fb4ed0b209411ecaa89ac89f2167da56930f60f6577d86315e56871167d90d95bdcfab3)
(br 89
(k 7 10 0x10322a869e35b13db69d43aa8c3a96d0e68951c2c224399c4aa3052f14d150f7033c8410893995546a7081a9e5222b59868339047d206789550e43473082f151b3c073abc2e524bc39d5e1a1024142d2b7892f4844dd66066b)
(k 7 9 0x7892548e1ab11f686c843bc9b3e8d64790313e40c55f6206699f48ad661aad21a21dde5e844882a34083da2c813e8f34b8fb4dd0d8a83988d2fa2c631ac16995956427b0822867dca5211130d2aa8e06a7)))
(k 0 0 0x0))))))))
(br 66
(br 92
(br 94
(br 81
(k 7 11 0x1323791f070991be4a4d5f6eb11daa841ecf35849558ba4a196f78f91e7f1660d25326646265093ed6e15e532649f966759be762fc7dcfc57acc978fe378995f95eeb929ac0fe3e878759acde41c83a3ed332cfe49c4d6127d9094fe4aeb5f91f2cc9fbedee61)
(k 7 11 0x7da743ed8e9b2aa9713a3ad2e31d3659cbc19e75a6d8e1d679d552e5784bbac75b1c959f675a06af979ac639666590945c8c90792a2f5969a1c48494903acc9437cd5d62747d8fb495d69b6387986b819f69b1093ee461ae4aeb57afc2cd322cd2ef7))
(br 99
(br 125
(k 6 9 0x12727f2114b2573f9493f90d9493c94486465989b67c744d85d4387b2cd463ad7e23b371672b7bd1433d3622523518eb9589b15e5fa8cf735)
(k 7 14 0x91aec67a469ab4cf3055deeeb4fe523de3a1d72b9091f27e3dd671d26e2ce5721b587b1e669cac9b256919ee96aee9e21c59a3ea3246bf2d640e9f21aa84d9668723e59a8cbf25675bde8a9923a2ccf317f0b26ed30f759cae8a2fc359235f8cf48d36651672b296d39ac5c34c9abcd121a72b1ec9b132bb476461a68f1a69b678ac9742be5e34d471d0a33d92195c9d660bb2f19e4c9e695c844cafdd725))
(br 89
(k 7 12 0x6f12f379dc41d328709daecf78b8872c4f784a5c7d9762473d4bcd67babc1dc8f2bcc62ec29bed0e1dc1b5211fcbd0f2bd324746d4853537a8c21d32176872466b5793507f2f07f3f43c175e66f2bd467b09b1326f25c96a1c4b90ef75d84beb66b12947517a2bdd5f2b25a9ea1233d0926e95c5e8a1366b17635a1c35a8e4a47d2b48cf75ac9ac244ed1d959239ac96b6d3)
(br 119
(k 6 10 0x8799b2c26c5f9ede62664fe427b7dabc9a8f3121319097997484ac52e50d3b2125fcd60e1f69b67aec25c9b9a89722e9b4388f35c479ae8712e919172f9ae7a14235abc83a4c1ae2e84a5d62d3)
(k 7 11 0x35a6ca319e41c9795aec13665a5ccfa286bc1ccf48cf39ab4c5195e34c97962bb2be562bcd328c2869e4d686bb838d31a7170d6994d8972bc3ac7b4ca8dae184518da995f857c8c57baccf07b578af519b5f703)))))
(br 107
(br 120
(k 6 8 0x10309f759de2672181adc759e6116a32fe06af067a8e3a4854145c758892fe071d4cacc75a2a3e82fe7e90bac3c9465fc0e3aa9)
(br 155
(k 6 9 0xbf17ebd1038a879a2d9e5984d9665d13f8ea12bf75aa421d66d31f68191740c455f675c84f240d7eaf13e2fe2e564acabcbf8188ea12eb54867a0566a3)
(k 7 10 0x1030f6ef27c2b2a3819deb705d21dd6a925e4bcd643af475883858eb27ebd7993542e06bf17a3ad52778a38b86b13ea313b90adc8199621dd6a91033590ebd2168184cd0385af5d6bf4ed8440d6e59892a757a1e4871d6bf548a092183bac9d9175fc0d462f5a753)))
(br 117
(br 89
(br 99
(k 7 10 0x4a63e1331d1331f3cd2c8a91d95c8442e7e42d1e8fac4549364fd4512742e8a8ed0542134578aa894cafc54c813cc90a664a7688ad65451f6832f23a1f6824fd435152f28a8ea832b4c9354dc47cadf6f7)
(br 120
(k 5 8 0x890930d649c0e3a49c5fc76174123e23ea32bcd649c941ac938ea0e8593f34e3eed)
(k 7 12 0x8ea8a5d1595150e3bbdc9ba8a3b5094b895ca54543c7c509966f132266b24fc7bcbcaf9331fa292f2827dbde3a5f0fb41e763ed0e5053284858cec768c2872668a9f0d641c9a1ae6e1ae8a4f8358bf2f28b2b7babc508ee2f8bb10785cfcde4652b41ca2aed3e4dc3de5663095d14da83d4d7e73102568af5189347d0e56d1f42d7e425623ed097b8d3112af3de568f)))
(br 95
(br 99
(k 6 10 0x2840a1aec8dee85a2c4d95e48d672a85526e3e5152150a643590b479238fbb411230c0cf34ea3e2bd1e50c9451d3f91a06fb)
(br 94
(k 6 8 0x24a84a8c4254673081a7efb578652bc7d9cd472904595ea335a3ef12da8f9f61851f3ee6a47cfb0d67dc76aa0d26147c8ebed12212585f7351327dd54b29d)
(k 7 10 0x2745553a42d466b13afb252a111e7885923e7dc8499863af88b1f75348d0f354ea7c2bc554c8ed2168b4e845a8c4386726b5745a74d64749493a22ce74550851ca4b091daa935a2a75f7030ed3ec2c8ca8b9a8fb26e78a652908b9ba0622e6a47e7ecf8e84ea2c95a3c85a5622e06a11db1f11e3984518d034ebee8a1554e967284fb39a533f19e4389d33d2945cd612a9)))
(br 101
(k 6 11 0x4388fd156213a6788fa750e51ab483a3eb19a83e9624ecfb1f56e9d3c6429f14647d075891d47dee0fab13de56252fb13e7d0cfa9a530990aa47d91f3584ea7cad4389d7b92741c485599ac7d46bd)
(k 7 12 0x40ca312990a06bb07bd165690851d1606af27ea5890a967bca51dae8f7a0895bde8ac723e7d91e3dcaf1eed395848e7aaf13647b3c4799e8728c3eccf9abdd5208b359373c54597abccf8189b28c15e6b4d91f24a33caf849acfb51cdc2bcd6f15e9033cc67a3e26c8f3ee96791f6459034f8fb22e468711623f35769357dac49aa3a23e6e28a837dbdd8ead))))
(br 87
(br 89
(br 162
(k 6 10 0xa326e93afd3d4bd2b19e4990b33d4624d7e40d2b35dec2ed0e51a7c6792b256bf5d88121c99359cc8b9177d87dca5414743586b3c95656f7)
(k 7 11 0x143093225165da162ec937dd6417723439ee7d051b3c6b399230a1438d6519ce5247851b3c6b78cec4098e90867cbcf226431932379ac4dd677898ecf518c73c485cdc8587395a474109395a173f5f8a0bec638bda0cadef1d06b919ee3dccf1ace64fd4327f232861bd06739490b2467dbdc7ba4d1f09))
(br 95
(k 7 10 0x12951441d5277ccc508a14a553231e2478831172354815c6bada8d8e28d7b0b12384bcc5d8994d94545851af478a65453591d0bb8ad1543031525e88b2a42249d91a7ebdb09230bd2a6133f9492349c9589991a4f411473f638a31cc639527b18e54c568afb)
(k 7 12 0x1a66b48418f5157565919099f831def1d8a8a34568a31ca0aa3234fd45bd87d9ac17c6d7d853e52f3459455d9a6b177a84418fa22d1e3cd0e08b47cadee09b8198ea118e45a3d4618ea334c47433e9f4597c0cd62247b33c15d1649a1c63a066b0acabaa8c8ca611f1728ac741926f708927c811b62e15451819272b33f638575ea8df6ad)))
(br 132
(br 89
(k 7 10 0x659770720ed31a621ea334cbb10e5188769b3e464fa6c589ee698d34385ea8cd34da3c2c61643d9e7b89fa1f0b1f6f70bd91a16cf5193b52d434bc50d3b8ba5f450de43d2f3bd33535d8679e46b13eb13dda673)
(k 7 12 0xd310777aec5499e518ef69ab45d894c8c519525dbcc2f546548a92f646246a967bece6bf0ef2c57648d074e83f9770733d5248d0713b211765f8da4ba0f173bc4e88f5195abd4385d93aef1dea914624ca324e8f54b3ce6cb19e19ea910743d964fccb196cf3295abd518bd1de3bd7a97152778655eb3c8b97a77c1d761dead08f51af5a69b))
(k 7 11 0xfb63840c7da633c4ad8e69c7d6606b95a06c70b34097a2cc94a8aa92eaee5e1f6c71f63bcd6bb18eb3909033ec2667e8b90b22afb13f4cc8d8f1f2065497a7f18e5e852e16c78ba3c5e90b48d8e59b3d46246459668ba7ea313a4ae52bb03dace16152ae94699918b32c7237db1c4ca2e3592926542599237dc0d7e9b))))))
(br 58
(br 132
(br 84
(br 154
(k 6 9 0xaf0eb838af33df6ad091a8d5a9b1f6608f33ed9e839294353791a9c7d9d619ef33eceb51b5c298ee4d9233ae0e15e5733c518a3adc34f756acc26d5a58883c3d4650d3d53deecb)
(k 7 10 0xd72cce628cca29c75b5ccb1d69b5eca465a7e3eccb6792f0a73b598a72cccb14665a6e470d0fb4db1c26ca758859ced1714e2bcc759c8d0e14e59c34c751d543bca726de628c8ba9e16304cf7d8a36592d45c87ca451c7c799f72f5986396665c7dd745))
(br 75
(k 7 10 0x40997171ae65c34c714e4d8af2c5a665bbc9da1665a4626c8f09b41c9a730d34dc351ab30b31965390d18536a3409211372931c4a5214bd370d508659472923cc70a34dc366abd0b37b99647e1a166cb2740afadace462cdee8f14353e46c72b648de648da62971749d2365c366aad)
(br 57
(k 7 9 0xb72bc8399ea70b16593653a2c3ed07578699f6a760bbcc71461233066a9d53875cbc679d6a34d8a30c7919834f4644bdd69b50af426d46588af28d1a1ee7d4c8539ef2f2170f2164391941e5e77b04c72767da164dabd42b3)
(br 147
(k 6 10 0xc31465798efb16e638ef42c7bbed5e23c63bed4630586ad15e116f321afb51b5c1357797ac14e8cf43423d8267af546cb0ce458876388b15a793dd5e232bd19656e6aad15aaf35d46b3)
(k 7 10 0xbd116b314e47b04758539668708723d66f7608a129c7b8f2b321a598b37bab5a6284b3135758c33ac47cd5eead6385388f59a346389b32af433c87a7e8facd3675ab44d50d5684950ecb1076599e9b5e93f13656a0487c348f59d2d4661)))))
(br 117
(br 162
(k 7 11 0xb72bca30b72be568f8a37dab48fb2c95a165092f4cd2b7d8c327ea326e3ebf16e5786788b579ac2bd46fb56856aa432a8c9d0a94e9741f66554942735fc0c7b8a126c61a3cfb1f661c7c4be2af75682a4ba7ba744591547deead5fb1c30c97478f742c7bafce61825192f4b84092e5d54c7dda1471f2bc4bd3645b1c28cc28f32c88bdd5ab3)
(br 62
(k 6 9 0x872c55a6bc0c494589ef3556b1c26e63a6af7569ae4acf765aa43dd523051e13539b047baa4af9b8553dc7babcc10ba2575d7baa65242c9ac7d8eb3)
(k 7 11 0x554fb4e9433ed5b032524eaf48a87dc0e52b3081a757e4951556b1c948568a16b8a11657f034e8b312f8aab43992f8a92f81afd8e550f11ae4d5555fa76060bfaaa84652b4136d72fe6b3723e658ed6bbc5521464d97e73136659255fa745fbc57a1da2766abf0fb9aab58e69)))
(br 107
(k 7 12 0x8d2f4f11de8189dc562e9d0af28d1a147154ec3440cef14622d5f0d46867a2a733c50d54869a1cbf5e8bf28c5e915494b2454ca730ee115b8cf4b34f22e77b2c1949b8ac353a6912e54850b4caf13b42e4297a5ca95e92119460a0e3045ec1e072521b154edb4548973045ba745993aaf358c1182b310d61aa50e7d)
(br 97
(br 162
(br 138
(k 7 10 0xbf22c539961957ea92569a92b97acc7b87dc5c97c0ca5a5f2b5388f2a5962664d52f95aa42565997c0d7e9d1330c74794bab9972b8b859c5c7dc9d33a08a7c0c81c352b9793314fb88a7a8ef34b08b31caf95cbc7dbde6aad)
(k 7 11 0x1632b22e54b2c45d2f818ed8783ed7e7bc9c7dcbd2b5784be1a7bab58eb31de25ca32cc5395a549a6ef07da8d4b4bcf756b1e3e3bc2ecac9ab2e1e29cb314629d2b146654eb2c1632b3ee9e7b8f722ca365ab62ec1))
(br 147
(k 6 9 0xb128c86afc65a84b321a31d66ad0c17d83bd1e9d13aa96589d5f88f22b0d08f8ab1d5a690a97d84e9527b779964b85491622d627bab42c5de54b2d822bc9aa5263b0457bdd667d)
(k 7 12 0x2fd16165529d117aa88b3591ef112b22e2a22c5197ea991c345089ac555ac70c141ca5c8c306072513d91afb154e891c0ca992f63c555b6d069bbd031968b4e8ad6387da048b5785395e5f548d340caf09b3395ea98392e1e24ebbc9a865cd65278aa4479968b13556b1d827d)))
(br 87
(br 162
(br 89
(k 6 9 0x47a344ac63c9d2f7d927bdab428cbf508fa730f2979465f89dbed1728cbf276959f72f56c341565649df6f7)
(k 7 12 0x2066b3dc8198ea37da845891533d0242cfb4ae1a10efb3cd521ecc177845d3c8acac9b2c43699ea381a9c7d8fb34cf38b8f33edde3ccd386843515459ac454d69b22a2cab4cac9b86bcc54bee5e0f33ed174f1e6859f6c722a78c343690d8a99f035191522cc708b31e2afb7bab4789520f6235827318f150e6a97d87db1c4daa5e653c734347dc5606bf))
(k 7 12 0x455032a4435165484dc0c8abce5e434f108bb38d64dc0d4622afb7bab48a89b28cd38b90d45844a2afb1157bbcd7a0f630515418e6fb21a90a2af3549150d6552c52f07b9b9e60ab1586c8606a71a64fe423ecd358bbc3987da4b29436da0a70d206399acfab30a37d83bde6873dca313d4388b7b946fb56886a2caa847a2cd30b07b9aa82fb5f8aac5c15d1626aa0cacfb7b9f56727))
(k 0 0 0x0))))))
(br 138
(br 86
(br 117
(k 7 12 0xf72fe3b4508b35a3af1095a3d1628d537dcd447cfb21d2f23abfa28c31168f2a628cbfa2bee6aa90a38f93e4dd5e0c2811e4318934d68a4ee3a6d4792b78acc5f87dd1457cdd0208b5f8bf619ac5fbed3b030a3a9834caf4c9166b78af49b93648d7e1872b35891cdc45a4a2c5872b4792b49c44887204d72f25ef7598bf3dd252464d5eec38f8a2cac7bcdc4d9161248b47cd5f6c7)
(br 97
(k 7 10 0x1ac8f11e3de3e2bdf6812567d9163ed030328a147458f95313a2fca332d15f6a90f157acc2a4d249c2be2f2b4bc57946458a32a48b328ab35a28af23ed32cc2b687266468bacc34a79238f88fcd5f6514870d236ac656c7)
(k 7 11 0x2cda69790332c9fa0663c8d469b17e274c725e5fd14d64ad3b8690d053c3676a36989d8b29ef4595a3c1ef4725f654d6564ac2aa56a79dc35e606badc8c2fcf78e85525e8b9ae8b2b10d67945434f135ced660d30d21a34c9d1d0359e46b450acced458688b28d8e552b222d7e2f50d5193b167457b8a5f6af)))
(br 94
(br 142
(k 6 9 0xcb2ccaf13ad71f624737aaa6c59cbc7d96632cb375bdc3ae0e1967d9343ee6e6395536a304ccd699759f608b4ebae6e3ade23ad8ebf)
(k 7 11 0x1f60ab039b855869595984ebed7eaf141638aa1371f23ef1659371024cbc56631c99a3e48c40c39d4e4b2f0833335a7431d321642cccd3a555fbac26cbf2a82fe66eb1173597ef334c29cd621d064d9335fc0eb222caf057a6e425fc0c4ebac28492a2e9b90b4e6e0bf7dabc4e92144b4e1ad7))
(br 78
(br 107
(k 7 9 0x2be5ef310e4fde6a90d328e764390d79a2c1473b6993b17f337584d5473b21df69f0a34d50e1d733798a72bcb70c24585b53a8e770313e27d4623c3ed024fa8d5e0a340a9c1fd4e4193643aa58640cfb3cd7f17)
(br 95
(k 7 10 0x2069b13279899818a9146c77dabc3cd8e4de062a49f998c79293326650d1d5f0d68745845855419648f0a2cad3e154af819ad3223e40ebe6b09f6596e4d5465509b318e651d1df6eb06b285d67da565244d92b3ad065085b98d1720ccb4522e20d331d5488ba075523c81c3457c8745caaa10a38b94f4ae063dd038699516c3)
(k 7 11 0x4391ec308745d8657d142ddd60c7a797c63c7d86579546196e578c72bcc37b84dc5d471d0fb1ec9d9f6a31f6515e6a91f6434fb3d8591514850d9d95547035792b13251c5c47e6626cfb8b897d1656a91477da5626c6b284439470da7c0d86a713623e47aa44d5f69f7588ba3c9591f7990f8baa586cb)))
(br 142
(k 6 9 0xa72cc979ef2b26c33d1739afc5192f4d91740d7f550af7b84dc5d032a5463eceb27d03186a95f994579a60cf5faa5d61f669a6c918bf3de567dabc4cbad67371366199645dae23e8ba6c90cad66f1)
(br 162
(k 7 12 0x1467b8f33ed031e6f70fb9d9032067bbccd395c354e22efb21b035f8bf3dc592062eca79d93749d3b7d92f3de56412564ae2e9d92b9795566af09b3ee2e8190d9599610345c357e5989e8871ae564dc5c40851cd52f86955423dccb22e81952a715e22d52bf32b0c1949f5f8cb13ebf958bf81897cac61cd566eb)
(k 7 9 0x3c453c345f9672730c819e286b5c3dd8621aa321d5e152eb30d9628c51c3486b0d4e3ed1740c54a2ef11525187da76a357c35ae6917e276eb5983ad3ecb0d38bb5c8f9354ee0e9eacde20bf459a6c31033ec7da068b5183f94f3b69b5c45c9fc8df640cfb146d70f24d85b15512b39dabe1b59))))))
(br 146
(br 78
(br 117
(br 94
(k 7 10 0xbb2dca316e4d857c0cd625e8192740d0649d033f99546b910721d3e4db5c839275bd3e21c3fa8c9f8fb2c439365188720ede0b7b3943234ac97909a3bece618c731ae8328e4e5cc4c959474ce2969f99461519ae06bf)
(k 6 12 0x2fc5c97e0659f66bc9d473b212879a8bb35c3ecd79dae4bf90a7c908f397a965f82eae4bf9392f10e41afd76c72a6a892f2ec97b1c7da0e9f5c87da8d2f568b72bc5ca7dae484aa9f66bcd57f03))
(br 96
(k 6 9 0x39bbc49d0ebd6584d57e9f14e65af42fce6ef5dc24658bb1cccb0fa32a2c5890e59778ad63b0c93a2e28c45afe0640cd330ccb77869a06872fc2c8caa34f843c0c43b4d7ad7)
(br 131
(k 6 9 0x196bd34c7313e5e8bd69d2c3bd866ba76f115e29c84afc2fe6ab94f89b2bd7a25e949873352d3b77aec968bb4ed722ec79296a309b5eafe3a4d453d4e4da05860bf51d2d3b0af408615ea6daf03)
(br 145
(k 7 12 0xfb3c4bb146aaab3031463c5a62967b5d8bf818cb17e86aed3e52d03132418833daed8e28cd31cc2bcd7035e90d27c18546bd9dae499a9652c53c5cef14f0340887bc5032ed16638ef2ec5397f03acb0c28e76266a5a7e29c9b81a8c3ee06bf5ec745e89b6390d2f69621aa732d7709)
(k 6 8 0x14b63ae4f1086bed4665c9c26ac75c97ebb146112a3398931ae2e512a3938b90b9639273c55e7b7986ba3b4b1aef169851a6c4d546b9146af0bd6ba5e26ca726ad7519ee073f)))))
(br 94
(br 96
(k 5 7 0x50bac1cd32d708f4c912af142196d73ac5d9970932a1c1cc8f46856996eb15a21c8f50c24caa3)
(k 7 10 0x1ad032067f1427314226572285d60e6cf0e61fe06eb4db1c2660634ceb2cd0e14e8d5fabc50936212a72cd0ebb1d66b9365c8b9438bf17e9f1d6a123a33c5fc8e122072f2fdd69b63850bac47459c265e9b212875d89fc74508cb19e731969b32c24408d31971d424caeb040d3f3dc8d070bf27d32eb32ae54661))
(br 86
(br 81
(k 6 8 0x19e60c5c9198267b1c5c986205d6508eb305f7032124264667c34819724a44fae4a5a062ccfb93b1e6a112b90895c9874b0b933e9e33e8b030f667c9e1a55)
(k 7 10 0x871668186b19516c30f14f966eb16623e599124ecfaf15883297247cd45cc34f2d3186438d31024cb0c30d0343a6c7991f4397eeb3f9271821fcb191b0c978995fbad1652c75c0d2727c4dc345c8f3173233d98213547bcdd6653cb1c619663ccfb2cd0e3ec44acd7e2cc539e4639026b18e5161abf81869bbcb314586cbc79a067596686afde2af))
(br 70
(br 81
(k 7 10 0xcb1033db5c67a7e4fcaf8b8c314f0f73b514aaaf81a9c53927328d70cac18b92332c67b5de219ea719e60996061966b97ecf86a2c758eb5f8cf26ac16ba7c578e61acf214e810f673089578bf84c3440a1a2cd14aab3)
(br 87
(k 6 9 0xd71129b0f33c50349acc9196681a9c45972538fb2073b1a681a9dde14e791e297ab2a295566871720f303538c12ecf177ac45d8919d66099491c35161cc7915566bf)
(k 7 11 0x2c410932a2d7ea11030e6eb5fa7c758f14581550e5f9636f206959ad0b39acc20ec353840d4e795c8551ac33ca743891c249b35a2c358b927ad7539e56642441ccf81966b958b4c2fd364850d26626d9e2fd82ef10e41d2743d2f39ace12284a7618bf17e9f087978874f8735facdd6033afd3e59924538a73b96640cb35884d4ce9f5f95572bb)))
(k 6 9 0x17287172639e241cf2206a760ac45394231c438f2af5c8d331c5396665bc453b05633516226c991426722d7621cb157a042bd6631d82285d721)))))
(br 50
(br 154
(br 78
(br 117
(k 7 11 0x2bcbf31c8b1ee20c8b5fa7c4f95a22c9f65845b2c8f5f98c5f90356a1c1866728d7e2fd522fd172915232cfb4f8ad45cec2fca9999162fd1f61865c846597f2384bcc7da124f95e3b4fb5189f6b8849f69f12776c7d9620c7322c769f645b2c76967849f645a8d7ebd)
(br 131
(k 6 10 0x34c659768717aa308791a1e81877ca481c5e9ec30a36598669a06d70c36997634d030a181a8e2e28d7b1d10f6588ba533348d77091773b)
(br 145
(k 7 11 0x7d94e4f4fb3e8fb93abc51863bec28d4eaf5ec744d9a626c4faecce2ec77ccced176a718efb3d85f90ebb6586589f5fbb4a797aa7127639674fbed46b91f62a5363ec9b578a9538a7982a75d8a32a4bb6588d0e69f21c3493e3190e8b5fc24779522a4f61ee5f9468d8b83ee066d1de5fa2cb0b1d0ec3)
(k 7 11 0x146b93c465947271722fca38eaec26cfb578f35f8bf206af34d5a2bc3993e8188727df6b91e67da06d707da7d72895185cbcc5cbecd313640dde2f503539277dabc698af798a381b5cf73f050d0ea71e643afd761cc8b8ef93a1d9621cf73bc81946439eea7152cb6191f42d031a681a1cbf0c38ba064fa8daec1))))
(br 86
(br 117
(k 6 9 0xa30c7438cb7b9f417e9f309072fe066b19e9392b19f2342c45c9d8e2fca354a3c6390345a762fcaf5e85498f1d1532367bec146614f89b24e9f63861bdd531f)
(k 7 10 0x4db4c6388f60b0c639a619ea34d84fa8d7241c8ba8cc131d86611e6619f620cf330d8e30d823cc578b936bec868cb508611fdf72323ec115ecf51c9c61982638c70459374f35abe5e12645abd7e53c6d26e1aca7a7c8c8ec1cc115ecf51c0c7b99629ccf19ea34d92f1f6f7116bf578a32128bc8c51c1d86a9))
(br 94
(k 7 12 0x31d726ba2444a6c57982a70d331cbb84972a10c12ec32cd7ac972894f8af2ed4e50a1c2a59612379976af53bdc4f89b5095e13645c747999709116eb54afc7591d4d85dc2433d3647dd6cb408eb0eb45afc8ea12a74691d01feea9b9198283c254228572a3)
(k 7 12 0x1967921d3eb917621d82a11822e484982a126c83a9d7611f30d52cb186a77b86593653aec19e8b53abd0e13e26d1642483ae542bb2a2509032edde1d67b30516af1762ed5e22dae19e8b758eb61aa57e30d0910761c5c30c36abd4e2bcc16b97f031ae5fa7c35ca75788bb5d82182919d72945ccf1d66099f035fa2c75883a9cbf61907196c13accf6baa5468d))))
(br 162
(br 117
(k 6 10 0x2b5ee5fc7411f95ab4f251879a74a13ed1f23f2b5faa42e4419e6bf4e92f2fc870bf93a7c9591f97bdd5ac70af5192f28d724dd2b10e6793efb56893a5e9992f7dc444a4994e89933d2b46c757f03)
(k 7 11 0x2fc3ed8e2b5a631d0351ae43cdde7d8d6264a940d4e206a7518fb3cd035fabc2bd361f621c4ea8e06af5389b10d7992f819032a5f6af56881abcd328c799f6c75c899152fb15246bcd7e7b10e45ce613aef5d8bf548234e654bec53bcc5397ebb57854c5c3ed2f4ad5ac7097a7494a84d63c8a12b50eef61b042bcbb5c89b176b90a353abd1a31c26d8e611e665c9c3cd365f946a90fb57c0d5acf))
(br 94
(br 142
(k 7 9 0x1d69d2bcc71a73f1d669cdc2be0675881a6d772f246658af246c77d89fa6c78a2e0626ea9132c726640d164c92340c737da75d6bf1234e8fb5f8fb41c7d9ec54b3d3614e206fb4e89f1fcc3235c87d9e222e6ebf32dd6a3)
(k 7 11 0x48cd749c2ee6693840d2791ae5462e42a67e93becbb97c64057d6666bf3edd63aca9a7e97db4698995789fbccd320f033ad3b596b90331caf34c65c9c6395efb1a653e161cc93abca37dcfc57b3c27cbf2be667dbad7321))
(br 78
(br 144
(k 6 10 0x99a4e2fe132308b17709658b76b8d753923132eb5c9092bc45e46b90bf45bad1b5926e45dae4cd098385f8d74c9f72f75df413e45b5ccb2fdd62fc2fdd6d74c85dc1e2f1d)
(k 7 11 0x1d6b731c5c9debb1767598e4583fa9c9b54b0c3be46246bb8b861976ef0af8ec0cc71af0d979ac699275d9162e58e0af4fd4f1981891b0c34e46b913d91abdde4fd2386a1c6b97245891a7eb963830cb935e6693c6429cb215ea735cdb1d8193f2132386a8c30c3050784cce2e8f881952c33ac54c264642491c349f93d91c5e4e3eceb40c9f8fb7792f4cc75cfd2381a6428e7e83c5e3abf))
(k 7 11 0x27e4fe5ea59ac77a06172bb8ba1c5b9035c84257ea127d8214f030f33ece64fd0d4de06bf5789199e819de1d6a10bf7592642b915e84c35761279ba2c4093745c5c9bc0c9186193a423eccf48e130d518d729c61909475aea31d64de121d7378eafd528d)))))
(br 154
(br 42
(br 86
(br 99
(k 7 11 0x304eb13e24644a8d7228d3648d860837b8835fa7dd6611726184dcbca32fe3a2ccfb75c0c2cd623acb35f895a3ec33ac458f6fb2cd0e47cb311245bed47270a7b4ca35c90e40c7928c874d8b347dd697)
(k 7 12 0xb3519a709146c32bc61848d0f136574b94f56e4f0930d464bc79bdc97c0c8b986225f72757c34089a5936791de58a5da65790327c4fa2546b909f518eb5f8ef3ec77b0c7b90e51b2c45afe4e1eecb1eed34b8871a6b118653a8c618c3869f675afe069d))
(br 94
(k 7 12 0x537bacc9b1eea710e5788fbddd619ea7c24eb65909538eb1667d94b86c253626c4d9fc4ed2ea75ca8c32cbf4f9362ecaf53883acca72fc8e9d69b51897a5c53afd728d0a31ee43946776587b32ca34d8cb18283a8d4e106eb22c20c8b75b2c424fb22dd6a35f83ad23979ec418eb65afca35ca748497220ed710769997094397e53c84a6cb9518a79235fc25eea1)
(br 78
(k 7 12 0x9b35c83a4679afc284f3246875fd042ec3b5d72b5f90935c21ddec353b0441dde2fd3e18675ac4f70eb45a3e22d4286afe562ecb96985da1cf721261afd4ecb1ae1094fa1d761128715e61bdd4e1f7031def318e31de72f5c9ec6b891bcc83913175f84db1c9f1dc81986d73d9a652cbb22c308b930d0991c343d91260a4683c0d4ea3)
(k 7 12 0x29cb90d322d960f175b2d3e3054e3ad36b10ef5d8ef5785caed7e20e4dac4d71031764bbbd62b9698b329c3ad6626c975cb4c19eef2cca8afd7275aed960439eec32e576a710353881a9d6621aa7438b37b90d5fabcf62bc5fa845fa7c2bcd78b8619cd421ecf10f71ad0b4ed2b4b9ccfab3608b3089598224c24bacda630c81d554e811cc42566698d730d0953c35468d))))
(br 86
(k 7 11 0x212424eb30b4caf21275a5c22ef3638eb4b8afabc638cf57d3c4e89b63c7467bae072f0b32e447cc667bac47b0d8e1fc8b40c75a129769847bac4e91ec360ac43cd6622c9d25d9625da64ac8b152fb246959f6b3578cb33c6999e9f10979acc7db1dd62a48ba4c59a2c639529d61bdc6184fb1ca9044cacc679a75d6126458894ec0c47aa55ebf)
(br 78
(k 7 12 0x4ba06af2ec40cf6d713e3acc31862969b63cac99986d3478c315e69bbc47a7c478634db1c2be06246d32edde18d3e18cf3639acf6b918630e0e2ecc31766198cf33d8c360a9c548ef13b75a7d721d669ae44f97275aecd630dee1a6b930c4ad86c10bb849870711e4ad074fbad62cb1363f9064588b3ce8248cc3186eb4785dc8d0708b23d524fbad9606b47c8f4ce56eb35d82bf)
(br 70
(k 7 12 0x3e8cfa288f8e8d332d2361a9c698e64d89729d864ed274252f579d6b30758d384a5d6634cbb539ac61875cf47b34c7d95f2b598b330d4ef718215e79196a90c359b04fa1824b9a6b384ac44f9765487d966734348f57afc588b332c59bacf226ca716216253cecf29769833ac4bf5d8478ef3d92f599d6792fd5eb9)
(k 6 8 0xc3539aea92e4578bb2bc658f6975c9ac4f9264d8a9478cb23e8798ebe29c9b9d8cb2bc9b2e62eb1)))))
(br 86
(br 134
(k 6 9 0x146af1e6699e22bca381a4e7b25693897abeca40cf332ca32564ae2ed346a5c4d9862566b57acc818978f903978af28e4ecf)
(k 7 12 0x12745c4e8eb4b98f1f0c78fafc31e3e25cb38bbdc2bcc125dde25ceb4593b445172bca33c53e3dcf15983acc2f71f58f5d0cb77966788ef40d3a26c7998259abc95966c31da2fd3e575eeeb63d247d8b13dd6609f75c0c47dd697358f1081d3d2eb91f6579413edd647d86c7b284ba069d3c45789f33c99758f761b1e3a6d))
(br 78
(k 6 11 0x1725f9cc5c97f270a726d5e5c97f030c7434799a6ef1ee86cad721a679bbc3ce5f0d4d8f31e6f75388bbdd969705d996ef84853bbd86c111d5f895ae4419e6bf638b911d95afe06eb)
(br 70
(k 7 11 0x9fa9c29de2b30bb608735992b75a845d8ef2cd175788ca56b34bae42cd4630497a4eb33acd339893bbc93a66579a7174bc57afd735519e29e0633c3de56eb4f8699e643a5ccf305de26d194ac39cbc39ac48c92995873a4bdc59598bb17657ac48b9194ad66f7409f42fd460f6bf578ef4accb25e9b0f795a9d2e0bb97ae59e2bd3b24e2fc57bde5717136958afaccbd670d)
(k 4 6 0xb325eb916645d964f94e3ad36b1))))))))))))
(br 134
(br 82
(br 123
(br 101
(br 140
(k 5 7 0x5892b30c5c8fb0c8bc243093a30d5229c43d0656ff18688a2f27)
(k 7 12 0x46d1f45d3b22e53cacbd2cc8ba7695a4e77256568ff33cca8b1fe4b6762844ecee56cb5358489ac9e223eca724e8b30e724ecffa0d6c9ba762b47722f2b9c92ba085a9dc20cfa38aa461a2e7a424426e2b0cec4797f279a9a42fe368b853a2ebb9588ba568723c915e8c32764ecc39ac5c88c9c24cbba0cacee23e49d9ebb22e7da8d6657c9da570f256ff33d1745))
(br 92
(k 7 10 0xb330c8cb4c4caed391662728c9b5773d18645cf34ae8a8484ae8a618c8c71865d9dc3991e6986d5d946b39cac46190b3fe7a2ed0b3ee7214e36aec59b4c69976b10d38b94e619f69da2c446189331cc32ccbb4c8859e6bf2ccfb4ed4721)
(br 89
(br 56
(k 6 8 0x42d2b3ec8b84cc46162c53525f197dc9c16b53133419584cc454185bfc17635cbc35c5de67dc243d857cbdf6c3)
(k 7 11 0xa1079a2e3284ac43ee8b11257411161632b7f8911f45d8f6a1a28579a7451e7199b888a8222d42990d345ab41d46188922509ec308612c4fa56a3eb65f15b79879a2c9945c7fd065649c88a83458593525ec322e9a963270652865f097da0c142af1e628656bb3d90b4ac3ee5e95aed32184652251ea7))
(k 6 9 0x1245530c2f9068b31c0ee9338906bb1110779c9c54622aaf41ab461a9c9588da8cf39b8c32ed4e13279cac8ba2290c2d06bf))))
(br 88
(br 101
(br 105
(k 5 9 0x11712222cdb3b08b9da9c4ecb78da3e88b35c8dfe13dde871238f9fe22d5f11f5bc9d8aa0e769f)
(k 7 10 0x879dc9390f49e8e49eb6455272ca2c4788f33e4e26c8f126479ce1e27679d1c49e8e5921e1f64ecf45aa48ba4627e0e22b237f8ff13b3b0e3098f8cf1528f08738a7e36116591c44ed178ca3c9193d9d9de1e56c913fc22e331522acf93a8c4ecff358a919e7727e8e1dc831f6b90779ca427d4e89327c28d3e878d8ef33cada330f1de67c9c1be7691bfd161079ea3e26d071deb67d10e419c612bb))
(br 86
(k 6 9 0x3688b23cc21b5864950967a8c22afb518849b41bd1247d0e7905f3fe168b5988f1de8b61b1c418fe45837a34971fc15dde8b308c70deb31069f1de8b3c8932564248ad06768309777a2cdad3)
(br 81
(k 5 8 0x359e434c8f308379e4d6711f66191f21261c1cb3279031099daed0b30dfe31c43acda6b9)
(br 71
(k 5 7 0x6388aa2d5efb17e63877a2d5ef31162e58ec3109878cf4590919e85a2d8eb3)
(k 7 10 0x2fc26dde2bd4e31d673b17e4f543091a65d98e29c41c252eb917e2a4fa5083ba348325d72c309f1b55e2bd4e2ec40d5e27a6b69a9c4b9095d87909f9e985a69b7791f3bcc306110e6d8d814c778398612bb27a3bd8e21c4ae8a3e5099ea5cdad35c90311a1ad0e3bd26c70a920e6184aec4690e2348730887368cf11fa5a06ef3cb4d6671)))))
(br 138
(br 144
(k 7 15 0x1533b3ede6831466395e4fc105473b2eeb20993cd5ebb33d5249acc3ce4a7d932bf08cd64935997ea70f30f70b276fb30d06276af15ed7538c72ec6395e99106a35f96424e42cfb47e763fe4a15f3b9b8ec4c85551a0c698aaa75984e8b357a641fd327da8d7e1033ecf3579a67b28dae8910b578c7498c71e6af7d81b532af5fa844b89d518655d893b3c5d952ff4591f3fda6cb)
(br 120
(k 6 10 0x389274994e448adc8c5dc7c56c9eb2b30714953e2b5165991b619354bd3b1665683fced471769821ca3ac9122375938cd48fa374979b5c4ade6858d7187278d8c728d5a16679b5d12bf)
(br 160
(k 7 11 0x28c51b4c4f55e18546fb27691869c96962bcd39e8bb2b28ba254615953c8ca7c0c6997653cee5eb322e34c5da7d0f9d8877fb2c92a7a11238b4e5e40c2d4e2d34387da068dcdc56c94cb112910ea3ed1b4393b46e2e7151b5c92a1631cbb176495f6af9190709d30cbc9b8891864aa38193730c51b5e36bf)
(k 6 10 0x13e45d64499e66188951b5c5d8af389128c893a5907464539766527689acacc465764ad07a588c99546cb135b8a9244afc46cd322eaf9e8d346434c8babd67399791b31c619e68cabd7ea1))))
(br 103
(br 144
(k 7 12 0x57a9c3c8af44acc539f64f612b91524b8b32169da0c8957b5c29c9eace3226c5d95e81acc59c9e9235c20d76bf2c86395eb305559c9c57916d744859ad49707f4db1c1fcc236aed7299123849279288b23e818c33b20c85893cdc830c3259da256640d1b6ba8c1473b8d88cced761649296a2473d459964ecb)
(k 7 11 0x44ced2322e928b332e12a313b84cf4639761727dcbcbf048de6b35791769cf68a42c4f5471b40dae35c45acc32d525dafe4f1123629e462ee3e236d751869a6c25cc77984db1c775d8185373b08f63d3da6b908b79b5e5e46c8da8c4caed7ef1))
(br 133
(br 144
(k 6 9 0xbd0bd5c8bd206995983fa657e65c9c2e4cb5e87f40d32ff2061a651ae4a72ce7f3b27634ccb5e95752d3b16a1ed5f477987f1668b25c164894988959abd32d7)
(k 7 11 0x69ae4a71a634e82d71112a60645888c7d8e1ae9da25a6b308dcec599ae991af17a0859bfcd70a2abd666ba646bbce233d061a0a22788a0927889d4b0a82788f14464e7fa2566277171a74f133115c8915051165a8c919ae18e5da06ff35d3235e2e5e8a912d7f8af6b923a29455264e9929ef3889451454c8a38bc9de2bf))
(br 143
(br 93
(k 7 11 0x11b34d099e9ac79c84308611a66d9e88bcbd3d8888d9e669cbc4da8de23cd0790ae4a2a961433997891518f14865a56430a8d2f84837cbc7b69acc8d8ff69a121226f5190909d8ca45114390790b2c242999584cc26468d9e6bf)
(k 7 11 0x6b85faa5867f09b8d9216199697212484794492161b1c2c2889e2b391835e224ee433f798b91099b97292afcd78d8549d5172424fa7596a30a73c946508d729cb530e222e51b1eccb3cc448cb53cee42285112729e909446966b13b9ca22792762cd2288a8c3f8ea5e9e626c891fca79dc84c230c618c390a74a74b8b32768ba9eb913e59b5c59a9de2d3))
(br 93
(br 158
(k 7 11 0xef12784b2c246ff359deb317e5393b265de3fc3eced964bd3b46c46ddea70879db2c4be123bc969ae76b338d042fe46978698eca38b85cc8e9e4adff11109839fe939271fe4648e772120e34d6632d1632c1de5e5d236699ac79a36bf308fb21e7fb2c8b9e67d97eaf1965fc6c4ed17598ff65b4cdaa1)
(k 6 9 0x5c94177a64bd3cc31d3279893a653b3cdde65c848389da7d96a31fe3e5114864e49d1b4ac1fd8f234c92146c3dc8de6bf))
(k 6 9 0x32cb30b1a2ce61b5860e290bbc909428b7988906b24a844ece67159abc1247935e2235c87197173cc5995a48e433b30891a36873cc91a568da971716639a964bcece22cd42d3))))))))
(br 90
(br 92
(br 144
(br 81
(k 5 8 0x1ec974ec598b33c8771232ccef3b40ca43da744ec8a42d1fbe8bb42d1f3b86b18d6689)
(k 7 12 0x16679c2c699671f14ecf20e859078f8891dd9e9d246b3967888b3166cf9dcf424c2bcbb449026b18e792287dabcd3256839370319e29d673b46ca4358ee3ccc32ed3b9e89330cfb2ec6b26c4d986770f72766b2aace5215e63a4c9b0fb639594eddebb24a0ab2923f599dacd12990ee4d8f31ee84ca4cf24667ced2ecb))
(br 120
(k 6 8 0x1e6cf0bb4e89f8da1c4c91220e1dcf644cd53aa319e5d8f32bc65a751b9a891d3c8dcecd62469d46d473d)
(k 7 12 0x2cccf12b3cc95b4e1f3d1a60f634d1ea715e933c883a4c38996974392b32c4aca6b31a6cf7b87714f230a614e553bacc539261fe3fd8d770751ca41079cdc4f95652f8fa160a7599e42ecee1264d59a1e5205359ca434ccb7cd25ee910bb34cc72ce520f73f48c42e9eb33c85da3669c7c938fb2ee9ecf0ae9e56729978b3166892524e91f42d13673e5461e42cccb93d25ee19628cf734cee4fd9e7b11)))
(br 107
(br 81
(k 7 12 0x2243ba130712e225663ec8bbcc4492f1b103099ea9c2052e59865c1d3a2433b3cd1b44c7c1e68dbc41fe7653913210f346d4e4f88da262e1c4a754d04d22b47129c9da2e0e32f79a0624a0d2ad53a04718dd044d8a744c841172f798ad9967f29c3f9c636f1acc542b290a233f7994714e599150ca40ca4d73b8192113d195e35912e54c2636cf)
(br 67
(k 6 11 0xd32cc6598632d2e20669acd4f29186878f34bc7c0e34108b79bc52134878ab4819a6116f340cd33f9c46996689ac8599c48948c548d9965984f5171b7989dca606cf)
(br 53
(k 7 10 0x30cfb0ad8abcc23f0b5992b2174b79a5c85966af0cb67877a5c25e78d662a29d9e8b79c6c8a8b39490b13a57c54cf19e9990c0c41ca794844a6ca78f84855f072ce165b411238cbe822249b90d662ad3)
(k 7 11 0xb30ea4e9f4a720614e8b798a76996689103538af26c22da681a9d1242d0311e4db4e0e29c29e72910459a72fac92341057bccd31123dc0d37218a856a2422d963da9d6619679d8511045bcd035396665c859e79))))
(br 101
(br 127
(k 6 11 0x9d09b3f87f0ee47936d34e94e7909d6994b2749b5da1ca085794a2a1f5f234e0eb109b21e52242a09a62a599157c8146a67f07720541a5a1e0ea32827c94350566f7)
(k 7 15 0x2c447c549708f7bacc8f9151f31f8d915136b1878a1c3c4566a9ec7dee12e9d243152c48fbde4ec307d5885883c90e51962573fc8c56d4658c3c49ea61dc651f4879db3cabaa69dc1e5212e93d2c13bb0a1c9d1872940a8c83ac49dc863e1619dcb45999f2922e56cd487d05ee126812827115b3aacc2c47139b3c8b8ea0bbb1aaf3b9491b9ac1e7b09))
(br 89
(br 132
(k 7 11 0x2c21d52290c7c978af7d921679761026553ca4538a7a0a433d14b3ed5b268579954ef712f12ea30af4b948f33ee7a25f2915b94a76a0cf5764a40afacced5b94a8d2f2773d6793d2964dd2f7dca535505ee71)
(k 7 11 0x1212b26b242485124f52135c2c28d021472927a7d3891548a9c948155472925f3940844a8d3d7888990b3c49921112a38589bcec51c2d9e44481222717b890c2c8faec42eb2b092f2e68f11f0ba4bdd23270412462a3ed039488b1ac1ad0e45d3c0e2af9387197bedeec30d38f844c8438912a38589eabd0315e45a1c85a8d4e0f6445419787b9ea1c4a5412aa8d7614f94875a0c2c9095d94899a0cadeeff))
(k 7 13 0x1036197657ac43cd5e619076989711b84a77075dcf4798896992361c7c48a425e8449cc8393948512a3409034f5de7f867bcc4ed9ed313d40a422ec1c49ea383839c6caf67bee12a70cf3dd411151ede6698a751a04f149d5e1467bb4dfe2750720e7ca231f2b3153dd8641cef29ccf0a3679c612ad)))))
(br 86
(br 138
(br 107
(k 6 9 0x14e14f593cb4c3ccfb46c4e94f3baca8c34ca324e5e5f897b4ca90ea4ee2e4991b54a8cd246c79abc7d9254bde64bd3b49636a308122e5e06a61518f2d3acd043cc79a2f1b0d33fceeb2f1)
(k 7 13 0x11722efba289386b29e76fbac88d93f59c7151becbf0a37d8b3a8e2e4bd5228cb30e22a883494fefb0fb40a9eb33ba08fb0fb519ee5f9547b8a33ddf61f7415fd15425645fd15e2af2824646597f41a28cb34bfca4a8226a7ca84b1504d20f728e2e56e6a8ca84b114632d62978fb46d035fd0493a5e918bf95bc68a34ca30d3418fe458d315e8714ea340d04369a66388332d3ab125e91bc6b2c3))
(br 146
(k 7 11 0x6bc7cb2ae461a068f87fafe16678fb22cb313ac358b1c7889b5046bbc4f23c441d3ac327294bfc5999f0958b4c678f19797eaf1365c87561865859ceda7390b3308a14e9630909d5cbc63e272c335cb90a13d9670994834bfc9cabc58ae6162b2d71274096135cc258c259ea3)
(br 154
(br 132
(k 6 9 0x25d1b1275195732c7b1a69350ca4cf1662cc59bec8ba4ecb50bdc6199633c43acc59b0d8e08a6d28f4129d461b49724626e0e4b9d425c614db3da6b1)
(k 7 13 0x22e7d89cdc517051ca4f79cbed023dd422fccf3de8a40c5fc2c42d671715928cf794bee4eaf053a8c45e72d35893f0facf3e47d95e699466d0cf9797e29d465588ae479a065f9032fd5e272a0d65a645c3dbec69c7ccf1a67d9e62a63681a9d46d70a33090f46d522fcc734c7ca8e3e2b263952872fc9195983a8e522b3073e4959232ccf93ab1c94a465660ed3588888f6fb18e56552b310e79be5eec3))
(br 162
(br 58
(k 7 10 0x2bca0b0c0bf85abe222fe827b04db4e3e65a5c889e234cf118747589098f85fabe17231fe69884b1ca334e3e222a0bfc889465fabe1630c40942af445eeb3051c8e122127da048b93748d2f7dc455ecf)
(k 7 12 0x1fe57c2cf722278a9c2fe161871b4ad1f539ef65141b2a742fcd3186a327aaf53830e22a0d953b230c728c50a22af185eeb321288b3c34ca3538bf28e1612f117b99e091b0e3e6789733def11021e46c38f9ee264fb67d953a55))
(br 58
(br 170
(k 7 10 0xd75fd0451b0c42d5e34dae35c9eabdf61a64f51f51b5c40d46ff5387cc7c63ac586690ff4b93d5787dcec78b5c69a06ff4e863c7c54b3d0e2a4c70f185abd7e34c7f9869d589f446d5e4b8cf47d0e081538f965c7c5c502cf51865c7ccf28e8fb1c26d9e8fb4d6309)
(k 6 10 0x94929a1b0c6b8d785d043fc0feff30ac4f7698589eec30c39490ba0bfd8e3dc509029d25e7b927409255e33c45942bf1662cdfe2ccf961bdd527d))
(k 5 8 0xd328c698cb27684a9d4635c88b0d3b1f15e1e2af5f8ff51c2c2bc8da8dae93a12cf))))))
(br 94
(br 138
(k 7 12 0xa31128bacc8cb2c598751f69d51afc565029088c9c68a1e4539464c9543c8a7264ab59224929f62246b8ba45663c4915fabc23e4da868a488a1484a765881a16915fbfc1c6b29084e912f32fd21579211122253b59698599e67dabd22d7)
(br 58
(k 7 12 0x1233e546bf246cb2cc5154e15428d0b3dd03451ee91598f1245455fabc5f87cb2c2ed22b320685afe4a2ec97142b3146659a47cd154eff0bf5792154922d71767b833d46cb0a5b2d769b19e32ca34ba9d022ecf710733d4e59c845393619ecb14326cc2b351a04ca32c65c7c3da4211f65a6d46bb1f623e93d851965bdd4309)
(br 50
(k 7 10 0x1215154e2ed0b1e290b3cf75997eaf1764854e1eef9a28a32fd2192bfc1172167890c2c49642cf57889275a6d7107658658cb2ce52a3538a129c28d3643b2c40942b35d85d9a63995eb37b8af2a44d53b51596a325e2cccb9d8f34ec859f09)
(k 7 10 0x14657a9c2054e389232472f50aec6597e3e5721c4b959bdccf14e5f9965c909504973e5429d1762e546504679ef09b2850a1c65bdc4250229d722e52253d271767b8ff0950a8e521f684b2c8499e41d4220e915ca8d3b3515e26cb9518a72ed1a4489f17eaf08959aed222450910733e42b94e8a31af4103ba8e3e2fe1628d76911074e89d678579a6b944c848b25))))
(br 78
(br 92
(br 146
(k 6 9 0xee7ca8c2edf267afc9493983865c2465ce59e09230d6430e4e5ddc5f2b120e4ec9dc6c79d1d9f211863e5e641d9613e3bced7614b9daeca7a76d32469f3e63e1969f276484bf2a9dd9ef1)
(k 7 10 0x48c2edeef912e918a37ca8426d9e47c48c8cf95183cd071914e777b899186f9132cf5fc443c5e631df631d8653cc369833df7113c42ee9e30de26b3d8bf44467ac4f16593f41c84c8d0f0de4f92341d6278cec30cc647de6f951878bcc4257667afc1ad3e45cee41c61be5424fcf988a8cab35))
(br 107
(br 95
(k 5 7 0xf31e633d158191561aa479abc41d1533e0624acf0f124517158d848c55f6a3)
(k 7 13 0xca9932c3d83ec852e7c84ae42598aa9c485419f93b2660e1f42f997073a851c1cf99289d9e6f11e651a4422de6898aadc0ea7d699e6788d322a488cf78bce5e1f7290752660f0b1e62c6a99cc8324ca940df6cf1e627695bcd4e3cdf7159081e27f8ac5c2054e4562ef313b53c0c8a9328494f1b0819488122e918abed46af))
(br 101
(k 7 11 0x10f3bceebb2fc45a2e22e50a2d7f150fa309520ea7d5da0e8a883ac4bf13e4397ebb9280fa43d05772322a83a8d4eff07726c875d8ff43cbf1527f1465dc7e4609721eb6bb8383ea42bb26a5143f23ceab167c247b8871528fc5d2991851c3e0e1464d9430f3fc8da4e7bafc7b87f5faa62ac3)
(br 95
(br 97
(k 6 9 0xf153a64a0a52b714ea30da4595323207071e63a9234ad279ea3e7bbe4958a2cac46e922454f03368871fc83548a3146489e2652851715)
(k 7 10 0x99858995dc8c50c545d87d79be45197628df640c49bec91aec9188da2cfb8a9f2a348c9c5050728294c554624220e83230a791a8d76133414a428e82296a39b92997c5606ff0831ad3248c7c94e9299ea38d8a348d07176cf7d8a33ed1b177231ee49576f92365db3de709))
(br 119
(k 7 10 0x31cb71f6af1297d9163db0c8492f5b861a132f3daec1f2f35d8bb7f894c843cc7b409e33d5787da473d0bb9ebe507176819ed86a712f25ecf25d762ed8648484cf55e30c3ee7aaf3d858abd1e4253b3ecc3058c9653030fb57bcd6e9b)
(k 7 9 0x51adc4956e41d77091e6518d628caa23c519b47b3a8f3147172a62aaf1462bcf62bc8f17e464d492c260e1bcaf0f65f069a7a8a8f8ab0c27e819ec9fa2aa340850aa44da3281a286d27b231528bc55860c351cfc30caf509ec5193f579770733e12a7))))))
(br 138
(br 107
(k 6 8 0xf2a72bc9a94b949398b82aa728ca9e76a304fd1b8ca9d4614ea32fd5e9108729ea39aa7a14717a4869cec6193d53c6eb2f1)
(br 97
(k 6 7 0x28ca91219fabc489e2b30f754b2c2be4248afc32cd20af8bbed19a28cb2cc53e5220665a4afd22a1)
(k 7 12 0x4fb2c95a3225ce22ec4fbdccab31465d88bb2c49a8c4199646e92bb32afc4887b23cf307b40922a39d879c84a91e67b93b53d46551359cd14915083eca79088929d473b0a75184494f3b9085dcede3590717892f3dd434525e7b8a7519364ec78d3de69159846df345119a2ac47dc8432a457eaf14ea292222c1673b51a9c2454ea965850d148ca524a616465492932981a457eff)))
(br 58
(br 132
(k 7 10 0x6395e6d15236a4628caf2ee0e67a9c5d897a4467c854e1a71f2ed4234ca10cf5d8d34ba6c8f58bbc12ea748b5c1df652088728c7b9f4c22ec51ac2a71465d9a71f3dd2223d6219e5da1c48a8cf71a65d9461a69b4bac4e214ea314e14ea3ada5f2914626da71f0d6588a751aec7dbdd42b3)
(br 107
(k 5 8 0x69885afd5e47d3d51c448da3e67bc45f9460a334e96b3538d328e3e2fe1691)
(br 127
(k 7 11 0x57a9c58b0cd32069daec27aaf28d4e31ca30fad35889ecac1f4a79ec8c5196290ced7625247d4f88a8c51622b10fb2185850a432b42deeb31ee3dd86818c722c94a8e161ed0b40c94c8d76bf1ee41c7bbe47bacd4613992ac5a61167ba9c5f8f958c9576cb)
(k 7 11 0xb191b2c518bb919f2bf0a32fe162fd763edeeb31231edf60f70b177233e57e222508f742e427d0a385a45660f6a929c912425d8479f562ef12242ccf90ace76444a133c26d62ef08594ea1217119e9eeb324614e5da17232ce227cafe8aaf0da778b1659235f8bf2c494a6af7598a73dc41c539edde2bd7e484b13dd667d0ef4d94e5f8af47cf759a469e2cc91c6465bc68ac3))))
(br 146
(br 88
(k 7 11 0x2bcf10d35c95e89172848ef69881976ef579470705c97ebb32cc62bd2b46de628e3ef91726188b4257626da626c9151acc5ca12cf1864d97214e71578a3172d32bcf229cbf1a6cb15eb91a65cacd2235)
(br 93
(k 6 10 0x6110983909599477ca44f10ff099a3c2452e133b8392f4ecf12864848728e7709598af2e44ed665c97f0967d943c55e7f8398aa48676f15ca247f859a44a1698872fd5e41ccf0a151acca5afe1329)
(k 7 13 0xd32bc6ba12a31662795981883c248b20f031ae1e681b5cff4894384acd462250717284acda6a7083912a713b224f2b3698a732c7c912bf1fe52dae44acd471f17e122b351879a76b390c2c5c89b09b90ae58e0c23897f092125fb5d4628c3ecb344c8444bc55ecf)))
(br 50
(br 162
(k 7 9 0x2cc8711159bdc166bb438cb2128599eb3518bb33d7e1f2bf2126390951acdee6114e598a732c30afc29dfe84acd460a353bfc28d4ec35484da04425667ca84f15d878a9c2ec88aa4f153c8c284813c576124a93c54eb30f159b3d5f3d)
(k 7 12 0x46e12a318684b4c2792330cb354abc6198e2ccc34fc61c6c48d7e59c254629c48acc4ed66a369c7c16727518f388a430b0c3409171f5429089dc1c7fa76b33e5224ec839f33d84aec5785195f196b93d8490990b3c3dd6628d7e14677c5ca719e29d467bbecbf578a92bc8f88dc5d9e2ccf92454ea36b85f90751ca457946a72ec2a49159bdd8614e59a8c838f759a442cdee94a861335))
(br 154
(k 7 12 0x5399e638a769ae459a1667891444f153abc0f6c734d6634d4e2e5766b0c3538af30d66f70bb48afc6187916661a5d72212b95d83bd7645d367dae453e06a75785c986c71f661abd1e2e4d365ac42fcfb29d5e6191f29dae2c61220ea72cd22a319e5d9ee598bf30cfb578bb10ef15392965835d0994a22a721241c93a12b394a847d8d753a254655)
(k 5 8 0x1a651a9d0b0a3ad8b932cbf91966bb172508cb4b8a159bdccf)))))))))))
(br 140
(br 95
(br 82
(br 99
(k 7 10 0x12b49c58a562663648c99758b3112a37dc7c2b5327d8711d64ae42236ff3acf330a264b1503b8c28bcad664ade616699758a37dbdc3ed0e4bde611235ae47b92ba89c62e21c389ec90a2532504a09245f16590a84fa12142ac442a84249c424675d0c44acca1a89864abb)
(br 84
(k 6 9 0x7f9d4a3a2a7f91f3ee36bb2364391ecf11b4391eb1176759867d9233adfe8d91f3d0f6478ea26d9e25699bbc4c8c13abfc2f8eb1b5d8ff09b9b859419cc8f58877aec9b1e677a0c41b0d3a7d)
(br 93
(k 7 10 0x67a471722e9187b95acc958cf99bbc4f62e27b1750be47c9de19c8ba8d3e1dc33a7ca9a8aef3ea7449ca2a7a59779251f5094fc6c1aca11f606779030591f683234f9274bd5340c9292f38932264f72b24a849414cc8d66ff0878b9514ce067788bd4453de7333bc7987128e2ef93b81b64687242cf0aa368c24cd9651c5d3eb9)
(k 7 10 0x61be44499e9f095a7e714ddeeb31f66199619e773e44399e9f75a7445ce67991b3dd961624e99e9f758cf1d6832369381b0446de6236938185893ac3236f313a2cbedde3ed7a3ec9312b7f91e2666ef759abc5e9fe304614791740c3ee2e9f0fb478997facd123e4934548b865a37515e9177cbdc5e96647a36cf388819f29097a9d1f25ebdd72a3))))
(br 66
(br 117
(br 144
(k 6 11 0xb10b11fe63aec41bde822c4a0bde6f652be496a6ed13a4f8a0bfcaca745db1d3231de68927ea1a5e1ac9eaec9ba7af719733a98ed2ed333de82a118eb9)
(k 7 9 0x9d13b1f132f71457f93abb0b12bcbb252a0bde56b31762e4594e959514c3576524ad334de2b031421dab114341368589da5d96d7bd06e21da5d9ee611eea113eb1aeb1ca09da18ea15d8418fb1126e6589f9eec32fa853a22cc30c746eaa3cd29a29f562a9))
(br 138
(k 6 11 0x90becd70ff152af388c350d141ae7fc0cbd1ff21519761feb32f55e24e505f6af23681bfd8e551ae7f8bb4f8bb2bd662257a2ec7d9c55291)
(br 89
(k 6 7 0x2c4a31daaf1f62be56244af478a2a2c2655f2b7fbdc2bd2658854656ff76826656ff7bb1c516561578bd16466381ee8b2b106928f72fc8dfebb)
(br 131
(k 5 6 0x2c4549f6af2365497aa32530322e81839ccddebb)
(k 7 10 0x1723cd5eef1268d9f679b1c4d95ebd1121daa961849913298188da4c5ca8c8d8af9498e5c9ec579ae5ca25f73f18e242610bea11528f8fb32e66514e88b30c45b1c424a945abd6230c7dabcc724292a8dda17a84bccc321228d5e618a35cbedee1ff2113a7fa7c59dfe1b529a28af2e667032524e9fe8daa41f4a10fa50d15fe495173ec50a42995cb1d7723)))))
(br 138
(br 86
(k 6 9 0xaf20675850aa5860eac157d145195e2bca346ceb40dfe246a0c0c618d745be53a236959417dabc2666ea288b1ec83a0bad8e55)
(k 7 11 0x939fe1664fe07291f31b1d6c7ac8ff3ac3e582af07521df294a868a1b49f2cc7fa8e8dbe45496643892acca9948a92cde6a148a34155fe638d754889578cf0f7479fea308b11efb44abd22bd24212f4ce42eb1e681a36d7ac860a1c505d6991aef32a87dc0c8b10e9f136459f6bd4884590e136bd3e5033a8f961d141bd7a26c2f9bd169112530df221d8e5e8cb45955429d))
(br 58
(br 162
(k 7 10 0x2ed0320625691bfd76f915e54af42edde3fc735989eaec53bddf23acaf29d52182ef2a419d76758f761be53a28cf75ea8460875a7459a4477966c1a487babc758eb3cdee9d7c90346c60aeceb1cc8d826ccf234e8cf39cfd527d15e1eeaf3ad821eeeb308eb1d6a31eeaf1de59b064e1d69d8188322ceb182a733d52ad)
(br 127
(k 7 9 0x40cbb2747b976551166189a91152256f7598359372381881a748f88b20deea9758a9256ef40cb35d9f4578611ce3632cb39391f0a37cbb5d6818b346c7c9672b40ca0c8d77551d619675bb64e4dd43818f940c918c13ea2c81a5691acd7725)
(k 7 12 0x94abd030f94eaa446d523e53a5542c4f78d93a479a423d8222cb3248735493a7d5787d0f72ed421165daa4b33e9cc33d468f0cbaa8bb928bb1827ca2cfa9d48c9c28d1e33c7dbb4e633e361f2731f7271e661aa460a522b59f034eb5c1db370fa4952329599274dc45c6df28181ccfb1b5483e8bb92be44dd493e8cf4ceaa267234a64b0315a6588dd052b107553eaa53aeb)))
(br 146
(br 94
(k 4 5 0x911f68d93333e4e2253333e069d)
(br 78
(k 7 11 0xc72ed0333c639434ce06eb24e5da06838c726703759820c13ad769f3bc4cc448fb297599e224499f5830322d24659f68d873758cf26667bae4e1f507172cf18eeb5d93333e07212361cdd62b654d4367bae4e8185cd0c154c679a8576f9)
(k 7 12 0x3eceb2bc3ae42bb0b16083ad1b67be4b319f03519033ac8b2cd5e126b11f675bb58e1fec12445c9ff210ff5089f31d722e4a17c9543990928a8ea129b166913888da5291304fa19c915c915768d162578679c4a10cf759ae20663a2572615183ad123e8eb30d743ad9f2725267c0d82ad)))
(k 6 10 0x67c0c172a331d5a610cb5d98e31cf95c8591eef93e8c756ac4358e647cee2f4a1be5063bd033e4519971721cbd5083b9072740d5a49c33982bb2467599f030cf33be4fa9d))))))
(br 107
(br 81
(br 82
(k 6 8 0xb90ff5988bacc9f5ca244ee068d9ff151862068332d823e44ccee4fc85729d0f3908eb8b8a9bad1e0f341c0d3a2a636cf)
(br 66
(k 6 9 0x2062e4af27e430724a5cbe43e5965c89945c7ca2eb9448f94ec7c3fdf281a423e5212a923151f63e4e2658eb0eb40acc3fd6721159246a67fbe64aed)
(br 138
(k 6 9 0x2cca91663acf37c853a6c8dbce068d0ff7ca0640cf92aab44ecfb4f8eb14ef37c94928e9dd45415642be8ea7bcc6194e45a6e069d)
(k 7 9 0x1f2a7236cf2366588bb2d9e46d4e8d0812e62e7cbb4368b92dc8b909073cc53b3e069d048a75f22747fa9c8db3e06236a711e40ca98db3c19f278b8cf81a748d966204b32a62e23cff7cbb6aa750b33e5221f259bb440d66a70654890359982cf4687ca9c205d618481599f2ed0e227d8240b3d5a2de939729f1d63ad9f171d6798eb3ce4ef91d61767e4ec4fb042bc9f9dbe66629cad67c0d3b25))))
(br 144
(br 78
(br 138
(k 5 9 0x13313eeb276fb15e20ca727bcc0f357a0c9b1e64d8f6a79dc0c24a53ced4181cdc4ee06ff)
(k 7 12 0x26ca71f6619a675a84838a7609d67d14e3991b1a64ba6ceb5090716e40d4ec10b932e66eb133659f6758f38da06cf32d5432e0e17333758f341c57972ebb2a148d881b04eb186799a62bdd6f999857badda29c4193e81abc75a36b967c9469a3608357becf313eeb272d30fac30ca429decb998eb12ed330e3e1f625dd68326c75b2d9ea5))
(k 7 10 0xb975a1434d7244a94758af1128b1860634dff15075549828a89ec6c5c8ef27e36d3079a2e36af52a9c22c9f1365953244abca9328fb5c8af3ac29d1644c6cb952b3c8d8a9a45662cc8aaf5a61fec33ec42bad1b548eb24a42bec75c6d5eed))
(br 67
(k 7 11 0x9d46d6513a76a14a51e67da0629c81a6cc38dc544ad8619e8b7984ea5d963bc4544bd4cefacb2cc38d85399446c549ba36a581b0424ccf5283aa2aa91f24ba2a54a069d56845c552911a54a52ed59bac8a87d266bd17ab94e89da56b37684f5828aa748a89d4dd1b9ea954ed3)
(br 151
(k 7 11 0x970a779c6c10a39ccd7a59abc56842d4c815785793a5ca24733cdf24a515172246a6ed59bac41c8540853b05de173170a75cbcdf24ad661da296a260d4cb95eb4c79966274a76193333c7c99ef31e6b357840abc214f357be439936a922a23ea12a6912e5dab3758813bc5053a2bdda1733b3cd4ef90a17694eb31da286a65caf5a633ca7067a2ca75e8a714e9daa9d46998659c5430cd31e68b53a95825d)
(k 5 8 0x1f29d05290b17758ef7dabc14a32d3b1799a36d308da75de7c91b3e54ac1)))))
(br 101
(br 123
(br 82
(k 7 11 0xff11b7fc8421d1d505663cd5216650a2ca75ecac1168f7593711653cadfe0de45bac9594ea0bfd0e1428b29d7a2e48f79be47c8f92f5421bccf328cf47c894e81846f9ea5c871dcbd0cf5d88751acd722cca18c199af44eaa493152f3172609165987328d7a54d4d1f17)
(br 138
(k 5 8 0xa91f6508fb22d1ebd282a98cab323e8db0c599377cbac2ce6e3e63623c5496691166872f6a6ff)
(br 162
(k 7 11 0xcf1722b5822e59e0b142a849d146ad75a04798519231f7d8a7958b9182519962e0b94ba1e2f8a1a8d1f17428c31feeb56acc5097228c3295a810872a8eaa1142358ea915985ca459e11e6521c50a4582bd0a77f88ba85d6162bb25d72244a15e92b1fe22eb947a8c5c91eb10ea4cd0e8ba850af9)
(k 6 8 0x154c30aaeb0ca5e8eb959f29142424521758ff043cddff2123b2b59819522eb14250522ff47461ae5f285))))
(br 144
(br 82
(k 7 10 0x67acd1b08bc7cfb5da74116eb0c2bb276d359bfc7785dcee3634c1666f29e761b57abb7fa843ed1f4e8fb47ccf11669a9d823ac67a8c53b4d661acfb0a79da2f1f09f3bc84c7e771b1235e8235666f29e76212b343bfd76650c247ccf4b9a6166b10898b90f1f518ef1dc1ec8730a7c368851a68730acd76b9)
(br 66
(k 6 9 0x83a2a9d2c42ce1247d8648c47df25060f1b7fa8c267078486b2cca121dfebb11b2753e4ee3e47c44accafa85feeb23e1177cc7d4647c3ccde9291f8bbe4ef25a3fea284acd76b9)
(k 7 10 0x3acff1febd24e21d072672333e1248dfe22f3347ccf75a74608cf3fd463fcb95d8cf09da85febb5e9272ec8da6707172cf0bb4fbad3b250cf7591f22c9f30c4fbad3a54c2750e5ec8c34dda15229d168d0de53af5420ca9159cedff15)))
(br 88
(br 124
(k 7 10 0x10f1338b98254a3c43d4651636c30854f99e8f848a1461854cf62ea547bac34cbb11e8b29ca38a99eb0cea54ca1a8a34cbb9ec8d0e27abb29c69977253b676ff030a948ba154614259a15a622e6f49430a94378ff9286f8ba1576b9)
(br 119
(k 6 6 0x15d0a545c9c46c9ea3d4aa91367f8b321572274ff0b39eae54abb0b94e843bfc59ae50a2142c8dabb1fe5cd754ad3)
(k 7 12 0x7fb05150b95d9a6a526676bac49ceb609a629422d4aff0c276ae576b308f52aa45c93a568166555caecc10b951982ad2764a18254b0c2755b090cf23e8aeb3a81ce0e1cd670930c1bc87a8cd359ae43788b204a947856943454fbad0a2e45cd743993a591424e8a334c519769f5c9b447aa54b17)))
(br 81
(br 139
(br 186
(k 6 10 0x911d661922538a747853ceb37aec4d9d6cf32a344d8a733d02ad02058291938bb759862ed369d1760ca5993d54a3d9ea5)
(k 7 12 0x19f2710e1169d23d22619733315a10f32a9c3295acf11abba8856a04bd0ca910ca56b065247c2c91e8fb048fbaccf4ed1433d223ad296090f26eeba8c942e5760ca479859e2e4cf2ed1211ecf4cd1f4ea9415a4e9a43290a4e95b457588529c9d618a2ab49d21612274855c8c134c5caec9d2220ca8f60b3d4b3d))
(k 7 11 0x47d220a72a9233b7fa3475ab48f91f4ed7667a94608b9488bb20eed21276c7c9991b8490993b3ea6bd0ed4f830e2a2e5da8f33e3633e0e187330bb529733b878a52e4a7172ed30c215733d8f915286284b92b676ed1da53829ea33b5dcf5fef9))
(br 158
(k 7 10 0x27cb37f89d142855c85cc5c9da3699bbc3cca8c5d722df3b7fbe54abb050a149d5c8ef0b35cc5d4ad323e1729714a4faec4fa762e2945ca5c5091f13eff52aecc17cbac758a55d9a61666093aeb34c4e89d2157227459ae54abb8b84bab449d1b67a945c966d3778eb14a5cb4c23ea57f8850c2a55caedf287)
(k 6 9 0x11514a970cf3e4ef52c6c568cf528bd4ec9c2748f982f9568305131f3b566eb14a2757a29d665cb4c47d2724e84d4d7a3ac2cd0a529dab97c8a506b50d3a5ca7c4e8bd2768a52c7e2ebb))))))
(br 119
(br 88
(br 82
(k 7 11 0x9fc7c5cccc5c831de67daed1c9d88f276662bc45b1c0c28b3febad32ee8f251165d9364788f99d043055a3e8c12c8d32ecad368d31a73b126f31a65dccdf21162ed367d54d14618b35495e18456972971724ecb959a15a63fc9d2cc4fa3e59ae5773d)
(br 66
(k 6 10 0x7f986d3109699763ecbb1f6819e68b1f651d165dc855e22d4541c63a8af961a84639862bc7ca4c12e3e424d6976987ca4c3ce128ba5d76b908b3e845b0c7dae58e2e57610eff2e5a6b3)
(k 7 11 0x2bc5797667176a11429d0a126cb3339827d11622cdaad18e578b35d83ec9e30606af11b8399e508ff24566bb468ff31c22d86c1568f933c839f2a119e7cab53b2509b578b317657952c37f91e116c30ff4bb4d5a19c619a65da8469ab53a75)))
(br 144
(br 82
(k 6 8 0x5c91b7d91b9ea9c6389769c7c8d936039a2676c75989b2ccfb34d72cf0a12e4f62cc0e676a1398509673b0f64cbfd12173332673b0b999a7c81a5699d3c274b9166c79d9037fa24d6bb)
(k 7 11 0x1ff3d57a9c63b3c5c8997faec3ce121f6cf5c883aedfe9d15e5d96616667b1c2cddaaf09b638a3a6459cedfebb468bb2065d8c1358ed3e9f6a715e76899c1ca3b0576a14ec941da8b40cd35995e10733d36282bb50c263620e7caec69966ed7f8bb0bb8493b46c5da06ff3ea9c3eced5793361899c1cf95da853a7507dabcc326cb94e8c318eb376861ae5072cd7685))
(br 67
(k 7 12 0x2745399e768ad186c14ec9433ced639293b55e2bd3a27461a06a7609946987db1e3e0b3489833b67a94609275983aca49d1274eb058624d1f3b4cf6385cca4ed14a5cb3da72f093bed664ccfb61854a9cc32b622d3b46ca55393af310a46dda4453a46d4efb57852a9cb30ad4eb0d8229cb310ab911b60a95a73d)
(k 7 11 0x13a52bec2755e5284e9268529572d313a46d4a237115caec6187da474546d4ac114e5998630c67bcd8e25ca72cc0bd4b9676542ae4539113059ea5698911868d9fea70ff33eae8da6c6191b8491b7fa842ccf942ae4aba6619f5746d333988d9fe6124512a55d8c319eb314e61966c11da67b1c509723b4cf598a553b4cbb2f))))
(br 125
(br 92
(br 99
(k 7 10 0x6110b5114a4fc9da471f4e837a14a55d89fc95daa313b8f891a768d2369d10ea567c842a8cf4e83ae764f27e599d72b429391b48fc854ab112b2eea228e523088723c50a0d3a17cb3286eb04e97e4623dd61464798567454292b13e5991e51ce54af7)
(br 93
(k 6 8 0x57c947b95e85075a146d5799f032423accfa2890a3490a764a3dcb112133a1ca352a7c21cf74694a3b493c947ba941ee6143a167228c51bde8ab3)
(k 7 10 0x9f67c94850cf2c4a2bdd3e5ea74544911665ecbc9190367c848b97a59bdcca2c467c8433e4258a7c4bd21679dab325e274cf90af64a102b1166f742abc2c4f742836abe0622e4ee429d2953e2c4f709fc7d624fdee8559892bb44ed0e253452aa9c4952290a757aa3)))
(br 83
(k 7 12 0x10311740c9b518b3295ef1d06554852aec3a8cf3294b1b90c245d9ee819663dc97c6c1d6368a8a3a2cfd52c31ee0b7a3b258ba0484902bd1093aa2aa94e8566073b4744ee065515275058954a91669fa07599dc56522a4458a99fc263622a94cfd170a99f854cfe2f3d27e609662cc6d8184f6ef232cc39b062ea31238bbde8aaf)
(br 89
(br 99
(k 6 9 0x9fa76cf2ec578aa52a248f85776976424a567c845655e528a58f9da2951f5da8c9f9d68494119f3b4fd4ab10bb184ca56846b0ceb8a92b23b390c3454fd0a4e53f272959c54af7)
(k 7 13 0x20e97abc769628abac3ae2af71d6579036792b24e673cd7648c60c9d1f5192715f2b0a1ad8bb2bca3388b7246a341a05ef4515e25eed2a6b175941061b1d142bd4fa2cac95a124bdd75328a8ad25ee8f0ed7592710a54bac97a4ebb0854983e8ca991c438a157667abd0e10aeb588589da5747c7586f93aed465142a5873f1454fd0a5f27ea2a0c47e8a8ad25ef29))
(br 86
(k 7 10 0x81bac29481bad821d68754b3c60846dd69327420e7ef754b0c4988123e2e24d4781a8c22c819e854a748bbb43ad1554a4c81b3d0e3b44cd3b032f54612641cac0da40a0e8b177babc27e9dc54a9678af294a2a3e8aa744964630e7e30e2aed51841bac759828ab0c518cf92a95621464e586710810c267d768a30ceb8aa0deec7)
(br 99
(k 6 8 0x12547cbb13b2755e61c5448c52cee2a4ee3f2124e848c323eeb4293b30ceb8a8714954ab10bb2f8bd2ecaa4742fb0ca085da0e8aeb4291b48c2f906c328291bae2a0e27330d4af7)
(br 87
(k 6 9 0xb1176589218a8b124eed1d6bb1767bd162e81042c5dda212852956214b177b9175da2c58835c84b15d85f20ca2c5dee9f1334e9155d89d0e63d89d2050675455eea9)
(k 7 12 0xf709d5ea064da8c3dd224e9461ee9328d5281bac2c6060eb1b13643a743a8878aa4c4293f8abdd52c309b5e89d24e75ca45e94a3de8b1f3b8eb1d72140cbd2f85e8a2a4abd848a96194ac129e93c548b95110aa997bacde2372114a515d6f710a52ac53ebb)))))))
(br 89
(k 7 11 0x2c4cf69a069b1462c494a9ccf81ceca49038e84f643237f9234ec5890e852460b12ad4676a55caeca4a42485178f91511329498a527e9daa685252830a952a2b3711f42ae56245ca4bfc92a2eb95d82055e51923251255190a54cfc4b9765487551d25daeb)
(k 7 11 0x3e503206eb2065eb4c3e503236a9618a9454ed152c375a1c61903759a6b10f92a5862bca514e9b818a73fcc3186a54263623f1775a8c46d4611e9d2f5a62bc9f7592128cb113a58a86063e52113e9d1628189f909f57634c4f5425e8a33acc390a747ca4c51986699d6b120621ca17caed0a0cf5eb4c3688fc5c8fa1df228c8b9f2b122f214faed4ab9)))))))
(br 146
(br 107
(br 81
(br 86
(k 7 12 0x3b4758618db3c1e3157588da972947582528f11e3153b4cf4f94b46d151f665b0454c9cbc5da5662aeb1d665b3d03170cb309fe409e2212712128167acc4758241cb32d65210252d05298a99f03103538ff3adda13a67c0eca3fc67a2b0322a7688167bae721daeb4f867c5c609e31f19e3c63eeb0f183ccd96f9)
(br 92
(k 5 7 0x3e445d3ea529ced0eb949173cdf20657ca448d9d6f123641cf999c853e9d)
(k 7 11 0x8db3c46e2a16b1b678ed33d3e2d4c140c5c538ff46c818a8811438dafd9f0305a8cf2fd1b29296818854894af13fcd63b42aa12cf40acc19eb330d0a19eb319ec1206a3afd1a52be47598214f2945606425664547f996a77c90a2cc34dfef976832b04bf0c145c5c3b98275a0e99a2b0320e8ba062fde623e772fdd661be53aa1)))
(br 95
(k 7 12 0x2f445966284b95e93f0b07340d3ecf17279883ccccf81833ce7030a12b6068b12740d0622c2de667350af4399069f75a740ee93819030fb42d1b40d3aa110b49a06ad458ad33c9d4f875c2c49ab566c10fb2670b40d160e25c8ad294913ac2ced2757a4a4ed10394c2d66af)
(br 144
(br 92
(k 6 8 0xd33aca50b35794a93048acd6aa7081acd6a166b52155ecf16e29c1ecca35906af5e8cb28e28e7328e832e8f140d2b35bad3e9d)
(k 7 12 0x8d8c12cdff0b1823c55e0cb3c516a511669a06c108b9eacd6aa71a63063640c938ff81b042bcb781be457bac5b95e4fc1e6646cd33ae3e15f073ac3fd16c185a743ad6e27278bad5e34c85abd66ed1661dabd8d845a9c3f94ebd608a7454ed17b1b0fe76bfda60b33ac2c8da9c7d9d685a36ed57821d16c111503bc7c6f2ebad36bd0d327adc1ec79a069b40abd3aa1))
(br 67
(k 7 11 0x45c78c1ddab3081be55a5c86593ead75a745689b32c40b0d3a3cc8ac0c87a06b353846e6aeb32cf30ad949e303206b367ad44cc454f195c3c53c6d8647d071864267a22aadacc6d961669333dd61154a55a932b2a70fa56b3e06c10b920f334e84f966a517aa18a8a5a84508f143d22b3768a513e819294f5dec127681a56b313b8bbe54ed3)
(br 151
(k 7 10 0xd30aeaf0bd579863bd369d0ef5b972578af3ad66930f3458f3578ef2525cacc78be5a6a71867d9e630666266fb578b5102af117498e6f9136bd1721729176acdd62128a8ad8ba2c53acc245dabd699ac6995e2f4f94e8b334d4e142d3166af0d35ea747995e455a6a7a089b0f37cabde25d)
(br 158
(k 7 12 0x16a6175a7cef2ccf91f2c1166f11a60a5305a69f1e6619d6818b8a5305de59879abc7693aeb7cab4758eb4f842a4d66b92362bc4e93eb5408b33e5821a6b346de23ac24cf375a043aea63ae669f1074ad0b5790b69acc197336095e45dd6f9568b31662cd5e813c5726b)
(k 7 10 0xb91f2408b92b53e5ea743ae66948b3539172f443d4eb3a8859c2c812f682b50b394a925e9f222e8b27c85a52b308da7c8f56af6a22167715abd3e682d316611556a7cef2ccf96985b903032069f3bc56be53af115a4fa16295262947d13e0f70345ab4659667daf54ec1)))))))
(br 119
(br 93
(br 95
(k 6 8 0x7cc6c2762e8dc9c4a4f950859ca52233c7ca75e31d2068d92141e66ff1277d9e650e3618c274c6c103053b353eb3e6709)
(br 88
(k 6 10 0x2cccf1fe614696a52a6c3fd294ee0e4259e2527fc1c2053584b3c7fa95961ff3d41c33a6d667d0b331d4a9384eda681a6cb37fa244d8c33fc4dc25f24ecff25309838ff31d4aa1)
(k 7 11 0x7fbe47cc25410faf10f13fc83909609f54e1a681bc53641cc15047fbe4998c194c2542236af20ec326629636ff14a60c267a6b0f33d9323c49d185366591b3fc4eb2d823c48dc2499bfe0e276ff5991b1f4b31e28191f8da952720640d333ea3e59bfd1231c13e4dc7cc752ced27276639070ea31b053b0923651e56998b49f4609f2679dbfd4321)))
(br 88
(br 132
(k 6 10 0x608c767966fb16631df2f320e679f22767fc9d82cb0b37f98ed31862749f22d963ecc3638cf20e6099e7d2cda6ad0b330d823ed5e638b326c4e4c242be5a6711f62cd8e2cc42c1c42be5a6a1)
(k 7 11 0x11b40cd331c47d66f11e62527d216362960608550b4c8da5241d424dc0e76af11667845abde62bdf65985f912cf294c165c9c69a0e3042b583414e61e34cc71a61a6ad879f345428608f94ec5e4e0c1659370f41c60a0e8bab5e2274f113a63bb44d96620e609f6b32981b0c579a625278c8c4f82cbc536d38d8276b390bb4225164dca606ff))
(br 103
(k 5 6 0x31c48566f1103598a565c9c196bf78c745999615acb6087dacd8e29cb32b5a709)
(br 118
(k 6 10 0x61ab481acc48d5a59b4c0a72849dace43037f8a58949f49d81a9c40d274394f3fe42a112740d0ead61b0440d821f68124ec19e850982fb5f91b13b53d4259c0e42af)
(br 143
(k 6 10 0x4d89b618f1236f92959659ad413e7f658939fd86c1136598fb52d86c70bd4d96652922425426091d3fde230d093fe42d3)
(br 83
(k 7 12 0xff1f65f8fb40e42af0e24bd4230a42d3212619f681b046989d61bc461903206b33ec41e067dafd5e2848915eb3698fb15eb334cc360ca45a887b0d82304599f65696a3ccfb40a43391fe224a58d9022d4e230cfb609cc95a36f157878abc294e27894b60b0c60c25a73d)
(k 6 10 0x2cc40e0e3ed03598b35fabc2b55e488cb206c32dcaf2fde24bc41e06bf50840dfebf15ac36087dabc41d1d7890349d82c318620ec33ed5ea110930e0e2128760b2c3ec4d612cb60afe669d)))))))
(br 101
(br 94
(br 144
(k 7 9 0x11b1154e94b2711b5286b3ec5dc7d3aeb11fa984d93f1f69869a9566ff11f8d8a59388daec9d848b6922ed2ec5fa75d64551f42c1bd222ecd352d1c2edf22ed4a8a88a9da8fd25d73b7fa8469a1626d9e41ccf17e678bf27c7f8fbad3ab9)
(k 7 12 0xa513eeb13ab9172938cf2531f758ad13aa18492711f4d93eeb1d693ab4b9aca1c3fc67a6c67a94c22cccf19eeb4083a909a5a4e8aa1c67a95821371d0b33069234c8ac6df2ff0fe839664a5536091f7cc245d89d1026f8f91b115426ceff2a707109b3c7cfeeb509071423c922ed14a75a0e9d5ca8c509720d67dd04b9063438fe45a853a3fca52e47fa129387f75a8546bf))
(br 124
(br 93
(k 7 11 0x1e31d3ac46cea46d0e1a49116290a9676ff28a0eb098d8eb1465f8a34298c51a7a5f9d5fea117e3c4914f9424ed1746d62242a123e4f5fea311bafa9e67a3e7fac50a1023fd12a35a84488730c8442ac54ab9)
(br 105
(k 6 7 0x21c84cf43c4a17584854a897fc542dcb3758b72cdfeed14f107429fd7213d43c8c455664fcedfeb1)
(k 7 10 0x58c248499e8b18627d16c114e52876c84bf509093fcc31fe5fa2d5a454484c71f33c849fe44ac56b1b17e24d6a4f58223e7facc7fa365fa8444ad62a2ccb91423c55ac176827d82ad67bac454ed33e2e33e0e4ec2055a5cc263e27c2e44fab6131f0cf84c1e664548abfc7699f1725a60a131f75878c745fbaca1a76ff11d4690942a84438b544885589dab922a3ad9e4eceb3fcd65088498c9f8fab636a3)))
(br 89
(br 81
(k 6 10 0xff13e7f8558fbac2169f42a444f99e50467a3e85d251e4ec85c85fea5087849d610e2a923497fa843fd094394aad06f5d88f21c6f5892108790ac54a4851f10ebb5a9dab9)
(k 7 12 0x42c9333c2b562c11fe5c8c3609630f03fd12918a8ff768a588990a4456b063eeb0b94f94a3acff425423c4c1224a89e284ae50e424f12a24ee5a4d53b84ae4959099dbfe42424a513e43bfc2a91a4284691255185214254ab958aec5c9fe0a53c51f759fe8929cf21d65cc5d073fd0e08752ae4ff5891f3c485a3eb90bb9dbfe42d3))
(br 79
(br 144
(k 7 10 0x5d9a69d14347d771b19e2862a2754b2705d93b50c6d4a4ec245d93b5191f2847d69bfc519821fe695d90a0a334aed3a2ed4a1db1b10669bfd420c68baecfaeb0a55189d06746c924893acf0679a53a33c8730a957614abb19e8ba75d6b9)
(k 7 10 0xeb34cc1176304a5939fe2ecd39dac4758f15dafc5d869977418d8eb8aa1c244bf8e8cf3064e14aa35c91b759070a15da94eb3045c92258982cf8485fc745d87d5fbac2367d5d946277070fecf17eeb3b53ab978cd44e852a757649d62162bb0b152a8d7214707454c110b5189d69850c6d76a53ae8317))
(k 7 11 0x143271d667c247599f1b176609d61d62ecd350cee2aff19e87a4e43d27608b941cc1136cf5d85aae461c8c37c1cc133d463b4609222788f1bcb5ab6a599c2b65a6093d471f0b52b546cf7588a9774f16a454ed5194e49d628f1865da2a30e530f11593986bf14a758b13eb3d1717)))))
(br 125
(br 144
(br 92
(k 6 10 0x22eeb11252a0e27cbf2edd73308ba8c61946c79f8bb598bb838bb176599468918e4ed3e9d75c7c8da662ce5e47d3340c81cbd17758c72bc9d0af81a249b9db3c31e762ce4f0b)
(k 7 11 0x14a60c24458eb4f8eb63afc3b55e5d91f3b66e0ed4dc7c4dc2d8eb309f9cc79c5503578af14ac759852b1c5d94663afe4e126ed2ec4898263c7c49e0663a36bf75a2447d8e3b50b40c4093a63c555e0bf0bf60d852261a7447d4ac7938ed2ec4ecbc31ca9abe2b3b07f57a3e52c9ed4d76244bb2bddb177593318f1f09da8cbc63c2c5797663cd612a1))
(br 132
(k 7 11 0xb12fcbb0b94389d2457e58b3c5d9d69387592f2fd5f29094cf55e51a9c57b3c2e546b19facc6794660867abc30a8cb0875afea29d5c853893cfd3aa304dd4e5ebb50af4274bb5189cab5622474750c58a533f1625dcd57ec7)
(br 160
(br 94
(k 6 8 0x93a8c52b1c2ce4ebb176115ac9c54e4bc858c153a8d5aaf22a18e57ab42bacdda0c12bd032f28576eb0a738a3a42e4e0d70328f153b5d6bf)
(br 99
(k 6 8 0x3b50b2ecb114630ca558a8476a164550e45461a3aed42d4614ac358ab44d4c18e885a964e14aa4c55d6bf)
(br 89
(k 6 8 0x23a42d4aa312625e9fa4451b05daeb0ae2065776a160e28720693afd261424494b0353abc5f8eb948eb2bd02bb)
(k 7 12 0x1622c54aa12168aab452aec8eafc5d8a32155e146af538c118244abd5a8114a2fd46236bf17f275d851ab55e2b410e9d76afc5faedd69f0a3758c1085305da4ea8d8628c4ec542ce8151bb4b1578b14bd760c3609f44bd5e4bd869d2954e126c10eb30502a31155bceb5151d4bd02af5689d11d4ebb4a2c548e8852929d75ca57f03))))
(br 148
(br 117
(k 7 10 0x18e9b17b2f2062757aa31262971f2bc91438930babb3065e0ae18e3e8925ebb51acc0c340abcb39e8af15e4eb0c2c8bb40c0cb39785d95e8123e5dacc5765ea5c0d4616e474915dcbd7aa11162bc9d2858e1825747c8fa2497aed6615e519c433d721cd032cd12911164887340ca34ea857abf)
(br 142
(k 6 8 0x102af2f4c711b5197a25f5181c1c5fb3c2fd76639511125da6c45e9681a454615197a770357acc2845aa9e0629cad3c8599cc8915ac318e81abd462bc2bd1a4e9cd7ec1)
(k 7 11 0x31eb258c542463ea04c15692f508a158c0c5e8518fab32b50217abf2cd2212f2fa044bd030317ec717653acd422fcad2041ccdeb32f41f57ec760d140f6af33d7a2fc81a164e9eccf63843aecaf136a359883a8cb331c564b15787f51c0e76b915e5191548e0628c9d2b428d3aa1639662ccc7608bb2bcc12ccaf97e2ce5f031361031556b1eb2c3)))
(br 88
(k 5 7 0x2e4af13a27eb35c98e45c5cc0cc757cec27cc75296727)
(k 7 12 0x8babc2ecaf8bbac619660812463eb3758b30eb8ba055e5458e790af2ed3e2bc9d2e6061daeb2ec4d6b2af598599871f544a16382be77151d70718647d8e49d764f55e3b4a122a76ab5d71740a1c5c85ca7c30e2a2bcc32e60e448bb2b476ae5d6818b8af0a2abd02ad0af999458aa849989f76ae60624475a3b370ed29d5f450815397676ae56609d6189dc550b5794aad176225da4eae48fa168aa858ea3))))))
(br 89
(br 117
(k 7 11 0x5647f89dbfca4bc4d6a52425ea44788244a5a4bc452de2c19dc7c908ff23ca652d8226b5117f412764f4bfa9dc4c1484eb0b12f2793e2125ccf52f5a8a5c2d293c58227a97ca51557a4c4bd02508931ade22967899c3e9cd8252ca0cbd224fcaca924a67f3b52c23d225c891154ae85d4d46ed0af3fc78a52bf9589f2bca4bfe764a4a8ae65ebb)
(k 7 11 0x12b22a678c360c0c19f093c4539dab9a591d2e6062e616a309b818ed29c4a4f181b3e7627aa79592185abc206b11e2cf4d8cf19f0947696958b1484a5c7490bfe16d32ae4ec5fcae3a8488aa95e22a32f42c97c8c858398ce43cbda74b4ac3b65aa58b1abced7229eabc8d3b4adfebb))
(br 95
(k 6 9 0x1030ff46884a853abb0cf8191b424ff518b90fb1b2664d6370925648666ff5d860bb49d133439034caedd69f20646d090d651e36ff51891242a31125187f8c2894893a6b20640d3a2449d51a85d6bd)
(br 92
(br 94
(k 5 6 0x5095eeb11f90b4c9094e7688f27281a848fc853aa3)
(k 7 10 0x49abca312628dda61bac578fa30c75d463e15e8550aec5b95e5194f4ed763b4bb4d8eb34c76962c324258aec57976813e857ccc51897aee7628dd7290bba7c85430315e679864cc76c0c4286347a3f1b518a70c6b12364db3da610e8510aa329443a7418c87a584e98e668dc7c8b851a748531a8576f9206485d623d464cca3296999625193390c7c7885358933909f4528a558a85769f))
(k 7 11 0x2bc23a9b57c0c24c9e9e29f40c3b4d6bd57bac8d9d60f19eabdf23c475a04b181b0c2bc9b5eb4c618769aca147cc37591b0d6eb4f9672ce59284a530c30c9b94c741e26b76bae063b4cf4747699f1b2668db0df23ad0915e3b5d7412845295e75b057aa3))))))))
(br 92
(br 125
(br 144
(br 170
(br 103
(k 7 10 0x3acc71222bcc72451a5a8c742d74298eb475125f8854dc6c2255e2bd2219c7b236779953a1ec99244895a857966992749313abf1d65798e9b428cc638734e5035784db1caf5e88da6c4dabd0a18e8dd456a1ed394bcef1d68ec6d3a5f)
(k 6 11 0x15f0a319e47350b559cbc2742bd3a5dd3c518f6bf0af28cb781a264617e9d26a9f15e5faf5d733061966c728e7e4d49945c4eaf5d71f17a1e65eabca331e7e28cbb31caf4fd670b))
(br 164
(k 7 10 0x27659a250b1461fe1667b1c194c28daec9da3e858cf88a3a4ec7798e992f477b3eca9d085b1cf61769f216c7528a72ec8ea7e0e206af29c51c7d0b2ec97bdd6614c4f9034386714d263dd3d0718e0cf3b59a259eb5)
(br 176
(br 90
(k 6 10 0x15e4fd4e26d8e10357a4ca759ca4295de41d3f33061b1c59a8e7e83c7c31d121469f52966f7166539332cc7b4f8a797c29d4526cf)
(k 7 12 0xb133c6790b33cf6af31c33aec6395e15546bd08941c4cd1f5ebac778bb32b3cce0634ed3e8917aeb518eb4e52726653d9f033da742bd767789dc8ceb6393b49d6626ca35e8bb20cbf24c9ba76204fe9b6783fa8cbb20eaf176ef1127591f42cf6c72cc2fd3abd12631caf1fd3631cef4eb3e6a8513e184b3042cf732986769f51821c7f30a7c30acd760e6619664ed46f706ba1c2c51c7d8ea5))
(k 7 11 0x28cc716231d3a7b97723176b3136959435fbac5f8eb31d36cf0a8cad5e1268130d462cd770709da8c43b1d6227cc74ea94a990b33e9624cbb33e9e29ccf9d8cf27cc74e8af4fd0733c4db1c9fa9eb3948bb20e67a7c3d99ec7091539265dacea2b5))))
(br 136
(br 99
(k 6 9 0x11f252cf27e5991f758b326d9e7923e48d3a5da8c474eb4493f48ceb4e842baca55dafcaa9d64ad4a1d72b9aac49ba522742bb29a2a14a5b689d2d692f7)
(k 7 13 0x53962af1622b54ea3112a7aec2c55e1634f5db3c518a31ee5dc8c7b976eb33c48d7e9da28a3256bb5283ddd667d256a2ec51cfc5d85f98e662fe3e8bbac5897ecf9aa7c1633f57893256a516297b3d76ef19e2c5d610acf578eb42cb129d4611f33d2c2155e224cf2f5d9454fc4dd2f5ad25eeb3))
(br 148
(br 90
(k 7 11 0x1ee930f749abca720e75912a315e53850d3b57d854703097d752217681a7f2f14ea34092b41c1ec8717681519ef510af979ee91a4840a1c3b4bb276a740a8cf7b0acc4793626c84a37512050e1668723deec7)
(br 66
(k 6 10 0x4bd266389326d7651a04598bf3dd5e51a442ce5e3bc75b1d7e4fceb2cdeea12c44fcb3508ef15e5d9ee75cad034089b2bc9d27ea35e8c72bcb118e42d665ea8c6384d946615eafe6b61)
(k 7 10 0x4dabcbb31c5ebdc56a8c5798e518bb3dca35989d26dd74917a85859a8cbb3acf78ba061eeb3103a88f2af1d659a8c50a743bd9e2bcf759a4692650bd31ca15f830af54621cbf17aa348831cf24895a31d3ab117a63afc216c75682aa9c9d5ea8ec335)))
(br 132
(k 6 9 0x48d2f0aacee3e19646c723eef0bd3bcc78f8518737baf42f450ee2657bb1e474519e77c742cd4631c915f91b48d6335)
(br 139
(k 7 12 0x22444a449d13abb27e3c93ac70c2103614493aa304493b3b285470b0bb3ae5e2cceb48d46059a150ebb296c71668395a41d3aa39a823e0e75a8c97acca5b1c224a751a16678895da056b511d62cccf3ae8a5866a52428ec3350f29795104f194ceb3d8546815abb45283c93a57d866ab1048903617693a0e633946b30b395b1d4af7)
(k 6 8 0x26a5abb4b125e58b3c28d2f598bb14659bae6a4d4acc0e4615eb32c3038ec1c589467b8af1279aa7ea33dd664749a9279fa8cb13dd8f0b))))))
(br 119
(br 90
(br 144
(k 7 10 0x1493e50717665881a374916707b2b3c29da661943554a1b3c4cc1d7619e44a5c4b90e9da75973314a4ed6632c5dbcdf235d9e292b6a94cf0cef94e8b334cb6bcc4b9f2cb44c7c699363cd7626c97658d346c8db3c8daecbe08d98cf34baed231435d9a6cf2ce773d)
(k 7 11 0x29233e6a40ce467c44272a769986658c32cc3f92ecb8f91f26b1b1971167865be412ecb40ce44891746ec33576a1c7c8c326a8eaede234c7caec698699ad665db3e232f22e8791723f3b84859c3c43c6de233cbb1e6658a733da7671665dc3e233d))
(br 82
(br 93
(k 7 10 0x4d62ef1112a4c444ce1245de22863ea7622bf1179aac48f91f2b30799883a574714233cf3a1ccc348ff1fb089da2447cbe9da3a2372f4cc3eceeca6113267a2e9da4c8447e121177cc256230c8bbe50f1e687c26221e6f922f6711ba1a3e59cee433d)
(k 7 11 0x9d1864259e8fb1c1aca7788970a635a9e420f1a4cbcb293a44c863e11f9aa3af1293111668fc859e47d092668f91f4cec3212368fa2f355882cd1f84ac424ca5a6cd78b9861cd4e46d1f84c444d8f665a3e25dae59c867ad3))
(br 66
(br 158
(k 7 11 0x30c4cd96971213e52658966af0f92368b8f984b3d020993e5869d24ccf8891146d1f788af11735a5c3586b7ca4cb358b4c23e9b2ce423e51b42484a3721132425f311359115f827717424d659a5c59a4d62bb)
(br 170
(k 6 8 0x3c491c847ca424bd214ec7c7c917888f99097ebb212424998884dbc44cc465e2ed7e2748da6e42cf0c388832e3ed319e7caee2e17e3baec8fb4e12b1)
(k 7 11 0x4465e42563392222857e4ccc3425632911f33cbba58bb33e9f212224e85dc5ca144450afe521871123f0915e1ac59b2da65dc5d63452122768a24c26d0761a744d966cf0d6bb90849ca4cf13583aed7e23ed31f267a0ebb0b1a6649967355d93569c5c7c96683b0d6361)))
(br 154
(br 50
(k 6 9 0x9b24ca703ca6ddac7121225294f54e40ddaaf1a66193626c4db0cce3cc99b4c48cd63c50ec33d821e6661bc5969d27a4e87ca349d358489428d09f33a757ebb)
(br 42
(k 7 11 0x1871f22ecf29c6191f6997665ac43d98e3e576bf2f461835cccc33d99632d622ecc332d7e9d04bc7da65fab447cbb3b65e2668baeced5fd24a78f333c67a76421969d2ed7e176619a6670cf25da6ad0cf5db2d6355)
(k 7 10 0x244599962cc9b638b3484bf2c55e24c45d36cf29c65ac5a61ac368d333996b12fd768d15ead1764d95a30c99986d3478c31075f962bb12625e2ed36584dc7c9ea3c84986186634ede26b0c34ccd68f9ae47d33266f333eaa1acd79ec84f69d)))
(k 7 11 0x34cbb949da21294a848b99f114ecbc4453a76afc888ad12f48e2234cbb8b8d32ee3e7db69333b48d89ddc63f0907d8fc46aab10d35399e5d89329c53abcbb94884a6caf17ebb768cf3e40f6bb7ca846791730e3f114e8a7166af2ec69a767a1e69e8599f33d69a9c63b3c4d8b357bb4678f99e90976aec1ac8761911484f644499c864617ef11a64d9971117645d972167a76aa65)))))
(br 131
(br 90
(br 144
(k 7 11 0x619765f0fa8f946cb14351a9c51b5c4e99e13651c5d762ee8632cbb3e851b0c42d4661aecd38f9ae7713646d0b5192b48d3345ca8a7b431471f10e7d5da7c699034994e28caf14e4cb4e1647ca1a9ea4ca53d23e7f89797d457640cd32ed9eb3)
(br 158
(k 6 9 0x29cc314ebb2a2930eb29c438decb8f90b46ceb479aea31d645d2b5d9e29f0613b535a88ed33c69a12bb4ec54e530f22e21ca376a6b514091f48de2b3)
(br 81
(k 7 13 0x296a48d71d665d9ec2ed0bbb3ca4a185da9ccb8f9ae42ceb47d442cf292c9af030f13b5ae14d769f0ed2c28591f10e59e2e47e776176a06727881773bb0a06520f114e5da06db1727735a88eb4ec7b29d0b25e9d897d4652bb075ca49499502eda4acc45c659773ba891d47c871da5da3f3b9aa5af9)
(k 6 11 0x40c9f21667acc59859b2cbb408659665da04f996a6a8720630cd33ac45ea247e92bb409292534912b24ccf5792b4b9a67585d5dd45672f))))
(br 82
(br 93
(k 6 10 0x36ce4a1c84484ef4907729d094392d1873d8bbe4908772427d19e9094e6621d4e4d49ec86124743ecb45f9962c4ce4cca651cd429a373d8ba7c484a745d091f92d4d4aab3)
(k 7 10 0xc308ba7d2658bac8190361830e6af1065a7e2e20d7b2175a747c91b788cb35e42166185f3511179abc445dd68d987218f8990b3a89e290c5e163e50930c9e84eee339187213e6db1758a8c1973d21df222490a74cf5e88590eb129c85b3d66d3))
(br 154
(br 158
(k 7 13 0x1e2af2ec3c55e16694a2e2ce7679166b14b8b12fd768d04f985464bab4699862ecf1146d74fa745794b3e4b36984f9849d5189d78830d0e5fa343c53e9d5d99413d465d9a627667ccd090bb43b0df245c4997667c2475b0d6685)
(br 164
(k 6 12 0xb33ad4b29e9dbc45d90334e9e236bb9da1c6b8c3508c34edf23b5174f88fa2eed2764fa0642d1b3ad0352d3b8bd455a29c658b347dd6ed5ea8c3e6362eccf8e876af5d6bf)
(br 66
(k 6 12 0x2cd0334cbb19e5f8cf7c8a35eccc5d8af3acbb9085d9a6811d6b3588a19428f9ae47a045daccbd5197f171664e94f3ad6221d76c3)
(k 7 12 0xd32ec32e2e538a72ed8721081abc65b4c2aaee9e206af22ebb9d847acdd6b1176bf0f243875abcd30aabb5889f5f9f45d8f65182ee7667ac487176bf0c69da8df2197211d65d996b11da8ba8c75afd3e9d1a647ccf42ccb4cca7908eb5f88fa1699a743c93aa73b546bd))))
(k 6 8 0x29e84a6661c849c851cce52848a31d6d72ce42bd1219985dc852961c0c27ec308733d77339091f177212661771f849868733e7af9))))
(br 107
(br 143
(k 7 11 0x759a651acc2133d75821e133d51be4242eb4e8bd2cda645d213e5462cc4997e59bac59b4c45d66225f2a342d5427d96598972cc9f2fdd63acbd2cda627c2abe49d22e8551cd4759213c53a264c30f965c5d4614653acda6a514628d3e0d63cd4e1ad12970909ed3253b4c4693d4089744bac5384090ecb222eb44a8d66b5)
(k 6 9 0xed1e64753581a7413f1b45d3a45ddaeb20629c93799d62430b2429ea9d66af0f92f53a3e535166a553a16d310222eed4f9210439c4579ee5242d0f45e7aa71d687bb566b5))
(br 124
(k 7 11 0x9097f551db350426ab212133d3dd0a3dd4a971da1867693e6a425351868ba13552133d428bd27b1752a8c9a92b45c9ec250a4249ec5d4abb012335ac98e3609e4ed35b0a042768bd45024d52d31a25460a39dc752d7b8a324d4f4ac9b14628cc659a2642b5)
(br 89
(k 7 12 0xd32ec5162e61a5c4b946bd0b148576699860de33aecf712b969eeeb34e2e4f6128510a47889519210de34ccf1742576a512e1026551bb49ea924f62290844a046f1ee76a1d463dc76cf47bcaca89217ba252eb5)
(k 7 10 0x33c9189b67aecd3084a533d428b128e6aeb0eb4983acce3acbe934b89da252314bb0a929ebad46b50bb67921758f13ac5d92b195d717a28bb3c41f57676b3c2899e8b9daeb9a89ea42930978ba7499a128baec2a33348ca58899dbae2ea352a7c308529eea312ed313a15a6b4b93651bae2e26ca514b3dd2e67a2eb0d16121e29d25c9188bd153575a8ddabd)))))))
(br 86
(br 119
(br 88
(k 6 10 0x5999624efb46d8e31d1b1298399e4ba6da709166658cb22c47d233aa6da6ff09d1f68f111aaa7a8b608c11294dc1c1fd3645c8da6246fb4ac3ee731f63b0c186c734e2232cc31117fb4e7aa5)
(br 95
(k 6 8 0x22cc33b4cf123458cb78891a2d869d1331972746e1216681a668b7fb0476b1c91a3613b09998f33ec4ec8c3a90a8994845c8d033eddaaf)
(br 67
(br 158
(k 7 11 0x30d5229d5e710ed6196624683b0c45accea2ccc34256a214c3112fb12376acd5e811fe8484eb0d1b54843e524ebcc9fbec49c6d5f1115e3b56646c84c9c4ea369765895a3d2929c4255243d0993a7586c106bc6d9644428aa79194595c3d86f1)
(k 7 12 0x5791681304f10c378a6a32c83b0e72196c184a7430cb33a849b2cb35a8cb30d824b8919824bb2c87b0d3a3ec52e22c363c7c8fa3626b1b8492f88b3c8d91b7c86596661a5e819c8938c18db2e12ed09d41d8679857bcc60a06b34484bb05961828dd66c329))
(k 7 12 0x4a44a5aecf1869a89b5a94b1f1363b58630e6a33c63a254a22cc326d6a3fcd723e76b0c8f99ea5a5d24444a733c57982ed0d33c536246d3304f1618c114f113c55e75a28af14f5393ac3223099a87f986815051119f095a834e36a733d4b3d))))
(br 125
(br 176
(br 132
(k 5 10 0x679ee8115f2919e2771f48d028d8bf5153a94aa4679eebd0a38599e03aa0eba9cc8d1d4a5eec7)
(br 136
(k 6 10 0x35ceb09eb3c9d5792b26665cd5d69f11d7b946758cf3dd5eb319e4ec0c4ddee106f7618f733e3a33c9abddd6c70a79199e29c9d3dd866b87bb3e3a17e9d33c9abddd6a9)
(br 148
(k 6 12 0x7b8830bf9fa067b18e8197a8915b85acc7b96ac193abc1ec54b06360937baccc18bb0c2a56a658af858b5304cf8bb5c40d6b1d)
(k 7 11 0x52c9d170a7918d7448c752857cdc5fb2dd71b13a2fc8ba8e164eddb1d146678a91463dd5eb3093a8d5ec711d63b3e162bc4f55e8916a518b16395eb32165798ea5040a8ccb162c78f8639466718e65a2caf76bac57857a04f23ad62cf0c32bd6667881758619d68332ca79a8c752bde2f39))))
(br 158
(br 139
(k 7 10 0x51a941fca98d9292b31b0750eac153d15462a49d087278fe53a05eec32363cd164dd292b31b29546d7127515025154249cb55149386d2ce8aa10a7a2b065245527a08d716629d16274a754d1622af13a13e4dd5e692962a0e265943454de7227452c6c65d1622eb)
(k 7 10 0x1390af9ba3675c44658a321288abe6e222274a784a1c2be12cf8dcd4424c17b84466ea551915445d64251127288a2b5322242672127114295b2b70b93ca449e160c13ac9e125062a58cf788cdd5eb311591a16455420f74fd5f0b0c1539971b94829d073ae6b1b2362bd1b34c56822528dcd6121948d9ee2853ac313346d9e1967f0908f99a7e29ccf8db5c4ebae22a9))
(k 7 14 0x22636d726628e172711b7691758bac859da5fc7449d376384fe4665d1435e7f1b11d5497b3726ec7519621d661c8d274757f150455168195e810c38ab1d0e4dd3540cc745d4608b75b1d633924e8f9415485fc2ccf24e8dac66a1470b33c11f23a091b10659c9e6ab163c248195e2bd463ad1e4ad350eb5faa5034e8a5a7c67c0c5188ec54cf5faa6363ac2be16a31d6bf18675ac58f11)))
(br 131
(br 158
(br 124
(k 5 6 0x2bd2321e4b8d726f093fd46cb1234ad5e32d46c3)
(k 7 12 0x30c4ad1b61abc46d8646ccb6b91b84a8c46eb2126519376d146cb6b94b84b4c8a8b5848b59cbac2126bc6d461aec125c45daea36591b07d9996a46ddb2b093a9c5dd69f1360cf3b476d751851a6b09146d765821d3649c6c95a36af13624ca78d88ba4d96a36193b13b9ac2478c7c61c54419266190951c5dd6a91963fd2e295464ad0b5786592985b5da625ec30ed78c7c9bc5dd647c6993775c5e12b3))
(br 164
(br 81
(k 7 11 0x18676ce51b25a94ad48d9d7352763fcd799c547883ad6af18b84ead65a2d6521d73b4cc619af298adb42672943c6b9871b9a8cb3ac30d970f2528d93345ced78cee2b5922a3fc8197a619988f46c4b6168abc62e61a948d876acd039491722abd4a476a528acee8230cff46c6d609170caed22e94b0d431d)
(k 7 10 0x3b6069b32c8599eb3115759fe8eb4c578af618c347606206599ec9b1668ba3a6b698ed1e31f75cbc3fcaf40d660936096b1b25d9640c578f92a6375961878c7c4d62eed16646cf1acc55d6870c38da0611595a16b322ac3579354749989d768a961c55d6bf))
(br 132
(k 7 9 0xeb2831b051a96ed1a6cf9187689b67a8cbf133438a32fd9e9f8dcd4266cb8f85f8a5bfd46ed0c33fd464bac64633ca716ac3182548a919e58a15464bb2e36f9141a9858b4c58bae6e146cf0a951bb49aac63717)
(k 7 11 0xd73acff0eb85c5c27ca9acc6c2f49ba371726a9dbb5471d0b118675afc6b9fea39990397a3b151ae618bd758c315961abceb43891d4d37518d33ad622ccbd7fce430caf9c9034766e2bc18665ce63e8ea8dfe2b2c327667c7636f9057bb50e565465889728c6bb4ceb8f8f95651f2b23ac5e5a5b48bd662af1))))
(br 107
(br 143
(br 158
(k 7 10 0x2ccc33ac8bb4c2049d9a8f18a8813c56a52d243ad4628c51bad520f34d946eb7c8a334d3e2122fbacd359cdc5191569846d82c313f8da8d5234d3e146f37ca9c699d626c970cf3ae2ea3548699d7174d53e1a729109518a369a04ff1daf15984fa1e75b0499a5c848a9c25027f8ed78a8df2cb)
(br 151
(k 5 7 0x1170b3698f175ce48dc443c5d6f92362f4b3698812748bbc5d749)
(k 7 11 0xbd3e51765ccd0f0bd659871b2128a91578bac13f94a2b3b549091e2ed59899b2ceb54478cee2e3cc849daeb1e2cb7ca8c4a4f96187f25d9616665c5dd63e4789f2a515259ad4598b369d24f23ad1b4a478a52b31392752927294a059717186204f13fc78c5596f951d2c61a361e2b37588926a22ef1aaada7122f370f1799d68dd2546bf)))
(k 7 10 0xed0ff8d8b587ca51523a4765276860c762a7916a2cceb34dda23af18acbc3cc8b9daeb16ac30fe7592e3fd0ecb34829d3f1b45c5a94e65c3c35c2cfa13f1b035abe6e7fc2c4dd1b6089f69a9d4b3d12630cfe4550322a59aa485b051640c3e526f30f18aa16b35791d078ccd17153b5d6bf))
(br 124
(k 7 11 0x304a30c15290ef70a34f6122d6a228d4260bac04fa5a8c51ad61275a0421c63618f709e96a2b5975a131b0ed146b575bc4968bf2c53d758a92d5ee13b8ad24848b0aaaed426967bce484cb484cf546ff)
(k 7 10 0x19f0909ec2582f734c16a4f4993621c6713d46eb1d612e8711d76bade23ae6a28c52b4c699464ebae2e9f09b30c9d8eaeb9e8c313eeb5f8c318675c5d463fc8bb0c8bbadeea90a3439d621cc3948a2bac7b851d85d669c250228cf77f85250e76bade2b30eb408a37fa520cf51a0443b04a58489b11576bade2bd))))))
(br 80
(br 119
(br 170
(k 7 13 0x1272232f12b7f8ff42461a13074ec8490893bce2284ac4425e6619a641cbf083a14839d5ff215d907060cd57f0923691881976ff42527609093fe0f214e8f91ff1b0d32edff071f211b42b4c8daee0f0958ccc1a68dc465e34cc721221495a66757faec618d332cbb30d829d908ff1a6c31370958c7c8d9f234c3fd764eafe3a4ed352c493afe12ed)
(k 7 10 0xbf4845523e9491197893c457e909f45998646e5e5f8bb0bb7fc1d1b90a4409d61b0652305da0d3598c360ca48ebb65e1175991746d82176b30cb2ee36c132ca57f451363058627460ca51f0c360bb50e3b4c30915d93b271db1d5fcd40ff90b4cc78f91d18e7fc4488a3abf11f6393b47d337fc8576a5))
(br 125
(br 158
(br 82
(k 5 8 0x2763de2e9f08f2a71b3ce2e1627346d3e3dca759abc95891c462e27e36bb)
(br 66
(k 6 9 0x1ac815793f0af8bbad522ed672909d548af30e2f1117e3ad763cc90c6c41e6e8da7c5dacd5e3ac8daec3190e9d549f42762230e521ed079a865c1c4ed96eb908f72ed6709)
(br 138
(k 5 6 0x11b04dc5d5e2cc6195ea988d142bcce5154617ed74583a9a488d15529d)
(k 7 11 0x1071525d88da4f494dca7579f45487b53a0e59c2448ceb21224c57986a794cfd522bc7595f114256615e48cb330586445d68d15eed8bd14579762ec919d69cabe8a30ceb1cc515d684a8c223457587384aec1b47384867212730e66da2abd6646c85a361ec4cd5e8dc1cb39a9f42ccaf29e7e15e7b2cd079ac240cb7585319d5f1715f1b94a2284d155275))))
(br 82
(k 5 7 0x1665fc54456425fb04858652fe2aaf0bf48636bb1210733fafe2a2fe1619d1b0ce8dafd76c7)
(br 138
(br 78
(k 7 12 0x31c54b0c578b98aaeb35eda2ecaf22cbd488b72ecc710681abe3a2570316ec761c84488bb2ddd620d5e31c6561bdc15e5d22e2e1bc7f20ea7902af818a7abc47b0c57a6d8e41c9b5ea8c209220c68b90e8b146c72f4aa0918e9d68b23a61aa451b1ccabf)
(k 7 11 0x1450bb2bc5db1e425151d5191722eaf30dee2cc59a8cbb2bca913661b1c8d89f2ccbf39a449a0a7a2abc3de8ac31766195f1d0af2fd162ecaf4f8a33dcbf54830d7e57ca53759a44ca8d1d62ecc72fcf7136a38e8f728cbb166519761bdee5f9cc518a37ba3d22bd))
(k 7 12 0x2f44458e5510b639f43ac519eeb3948eb5e8c12565ebad3a1865797e30caf598af30d82047bde57171525ec6dd7291d7113a851abc54b0c3dd87110af948af15ef78e8f788acc2a4b35798630e22c107bc5c5ec6e52176bd17e9d8e8c740ca988baccb451765e98e136489272aa8cc7176859daaf0651555e61bdd661ae8ea8cbb067476069d46c94a668dabe0f35))))
(br 131
(br 158
(k 7 11 0x18632d5275069be45d9a612f291f2909cd82b31d69aaa4ea2b6d70d37fa6eb32364e9a6cb429f4548eb2ed7e598e213ebb30cb3539962a475a0c2746f8bb2c485d665accea3acbb27c41b5c759da5dacc8d8ff7c8874a6428bb2d0b091a65d8cb2bc65bac7faed3e0733fd4eaf12335aed66a5)
(br 170
(br 144
(k 7 10 0x217410bf4ebac61a82ff22e5d8ff8ac743ad0b4e87597685acdfe832064cdd6475673711b2f461a763a22f1b848bb7fa9c26f178e917759fe2668da12a3162eb212bb428c30bf8baa53a26c1fc9d99b5ceb3fd7acb)
(k 7 9 0x4ecd710b8b86ba745e8bb7cbfe3f390d73ae2e8197a2f44f9665481bd3aeb5ed0523150852f476be54627485146bd1daf95fc748ea3617f230bf4fc6e6a1761d5db231771f085519625fc6df247cbb1965fa747ca6ab10cb9abb62f09))
(k 7 11 0x11f167294847d1968594647d1761876a8e760ed31a2e4e97aa3176818bd8dafe3b3505fc0d3a3fceb5e8d730c59bfc9d0bb7f86f75af52226e7f8ca8d30a9d1864c91b8b93a13acb5ea8c4693a234cabf8ec548a8bb978eb46c5e8bb59bfe4219675b0459abc7faed7ea5)))
(br 107
(br 143
(k 7 11 0x4bca32fd1113b212365fcd48d91b28c51b4dfe28c8dafd3b150d37fa94275d62cd171027fbe5461395997ad313aeb46e5e3cd1b236a32364ebad7e3ac8da8c8d9d62651769af430ccb3ad521371729d7a9d90d5460952425463acf94e860be44bacc519d665aa4ea2762a274d3197094288db0459b4d4b3d)
(k 7 11 0x57a6cb38b987151d669bb487a366191b799154a452cf5a6a70cb998ff8593322cc34e9da0d3aa9d422d531509722e7aa5538599a70b167371865989d8a94b491fecb0ea46d4aa727c843fe421a64e94aa79e8bd236a923687cd65243d1b7691b12990d253d8aa1c909da85890a23378a8eb1d6458b357d6c46d0b3e94b379e86095e4cced759d4a511e22d3a948c38dc5692bf))
(br 158
(k 6 10 0x166bb1f259a8d4e76bfc549f2768651a6852762eeb1f25987592f1b3dc4b9d69d54b0c10aeb8b885598752a62c6a32edfe857cc245d8d314ec12ed3e2ed66a5)
(k 7 14 0x5e966911f2599f44e9821d6bd1dab351828ccab31d6bd7b8eb5fd1449d7e13b1d16627552c37bcd4186a31fe619951a3fd7a2f53b1522e6192e2fd823fda63fd76a517a2f58222ea9076995d67f88561936f91027facc32936bd518849a69f17669acc5dbe56218675a12a92f44ddd68dbe57e49c7cc245d94669bfc8d9fe4ebae4355))))))
(br 107
(br 82
(k 6 9 0x22ef90b35a94669d04578ef45da627cf93bd1e15e9f3be362cca334dff111666995e3bd6a29c9f15e69bbe3628c3bd6ad37f8759963ed4669a7c539968b1e669bbd3b21)
(br 90
(k 6 9 0x1e632ca77d9a4539f44d9965394634ccb196a71f62b2fb5384165a8d0317065a5c6990f658f6a73eacc26d9649d66698f187825ca73ec84f18d89b33c8da9e22ef)
(k 7 11 0xf2b36991722e53be4878eb34e2e8aacd46455113c55e22a9f2cd828d24228c8d94b49e2ebf10f7c8a34f92177abe6a3cc65906197333ed4669a7c2de66698f122ca779be41468157983178aa74484f93bd6e13a78a7c889e2ef5796685)))
(br 119
(k 6 9 0x2361f5a65d9f625278c3d662364ebec5dace4eaf28246e422ccaf2ec5dc6e4ea50fa34c4db2c88acd6a167211662cd7669c454aff)
(br 125
(k 6 10 0x1212cc4564245566af090a2d964a44296b0b4547d295672713e274a509d88a360a334a74a590a7c5d89f58851a056a52c5d96454659f4a0a229ba9566eb)
(k 7 10 0x8a87d599f2ff042ac5f21da691f53e2d43c52e7d59bac45d46698ff2757623c5a9a6ff59a943b5d63e434df2ff07d3b460c5d3eeb6585dca43ebc457976a514642d5e1f33b48d2b5d83ec2da6ff1215287d2962e5043c66a409f4a55a878c7d1776bad6707))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [100, 126] [102, 106, 104] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e4
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
