import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2`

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

def rootR117 : Nat := 0x2000000000000000000000000200500000000000000000000000000
def rootB117 : Nat := 0x5ff000000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 117 ∨ x.val = 217 ∨ x.val ∈ ([104, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 ≤ x.val ∧ x.val < 117) ∨ x.val ∈ ([118] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 120
(br 103
(br 81
(br 119
(br 133
(k 6 9 0x6ba5d5c4a52d5e8a72d4509eac12623eaf672830a711c8b9ad8645c4d4d69194b48d066721d7a9126e5a97b1d)
(k 7 11 0xb512fb1a8ebd10a274304c3a3d352d5089c9bca5a6e37825cdd3141d1d7b1723a8fa4647426b637ca3b1f17b238a9272451d35e3618a314d3493d4418d662af49caaa26f63a494917b2d4e6962f68b1f8bbf49ca424642847d5e89d48843b05af1f94893ce44e53d49582d79189ec9c35d3ab513d3c9474f4ce284834eaf63b03))
(br 143
(br 129
(k 6 9 0x18b2d2247e9f52518a4a51da1a54799225d8c12ed2a3152723b4392a3c90a163ccd74744b8f591aec46979545fa85af52a2a64a6b04f5fb477c94352c4bdad479489d8e8fd27646cb)
(br 139
(k 6 9 0x17a4ed24489af3711aa71368c98af91225d86b8ec2ca29631034b3e9221949109735af52a244d79b9372734b538d72444be966725aa8a5eb6fd)
(k 7 12 0x5d9221accb23aa712e55b5dfa8593732ca72468e9f2d78488117a732465310e9b1facb09748dfa2a48d84923859aece4f1766b9371e69712ed74d5234744b9ae9abe5fa4a53547433b2e1e4e4bb35c65a6f2926e6bc8c2f66f1d8498c4251e424fd359093f448dfaaf1093eaf5969f)))
(br 107
(k 7 11 0x5acde36fd2369192d8bc244293d475430f0af8b857c8d2f8488148c1fd8aaf8791748ca922ec549d4381c942958a106fd5a9274984c53a2d6b30f5092314a3e903171024f4fa4ec3d5e0a52751e509233ed2423d0235c944ee2eaba0e07191232b73530484a52c58b92313b350fec122e919099ab161ef5)
(k 7 11 0x2064764e8f125465313161e43d1906b3166af58b88cc3e86a712242c4b58a5ac25e6117253095ea44f34d81be1ea12bc9e95e8e9e7192128e90b3161ef55382be3222c5797b6784c8c14e8b62c3c7a8a745c2c57834a9d826285d48d7b1741cdc49dfa46448a3a8dcde1224b2f0bd8ec9e064dc6726e4729c49d7a49e468e8bd275514f66af52069ac661ecb))))
(br 144
(br 94
(k 6 8 0x14e275970f18a2859648e1e26c53c9cc57fcac45d0f4f84f9e4994e84da847fa1e79a9d2e2749b5d881a4d5f1f)
(br 93
(k 6 9 0x10b1194e9372b15e2ac3c95ea910f48a74ee45d0b3fd371f11f8189d879fe264469fa9d2a68ecb02bb4357c3c8bbf52a12a81848c7dfaaf5483d4e343083a1c0c8bbf53ad7)
(br 87
(k 7 11 0x12b256950a56ba161d4d7284959e84d9532b8e9348588592a549a4f51fe85a52919e887d0d2b8e9744d93741883878839583dc0dae4aca7618c348d430a9a3c0c1e532ff65a747a9176b865c0c3c8b64b9fe9da4e3efd)
(k 7 10 0x50e160b24192d48d0e06ef2167ec7c8e90b3f67e47c81cac3a9038ebbcf2a90972763e42c8b98e837784a47987a75ae1226d21687a342ca329d122fd5391f3fd0309347dfa9109781cac53c3c919177ea06d754b1495841a74912843b9062448b3586724542a50ff3b8ff508979ad2b81aa5de49d3725c4ba844ddfe776590f42cfd1fb4910f3f52254b2c87bd485a1e8ca754ec3))))
(br 74
(br 93
(br 143
(k 7 10 0x3bd5e7b191ae3fcd62a68f1d09d8ca172d0f343859e471743d3e8d2521f71d4990f23b19232fd4f83bc7485cb491bf55e6528626a91926770be8fab92242d033daac50ca63fc87d0c43cfd38c8cc60c7751c60609629a75e697)
(k 6 8 0x47a5f0b43c8c87aabc8ca761ecb1528c9197f88f15e838b82748e8387cac4e847cad523f5033d62e4c525246f50997acd61ed725e7f92f3fe321974b19735878fd0d32d2f4f540e2efb))
(br 94
(k 6 8 0x4746287b20dde971f68f8fb0e641be62e26b1f3eccb87a7c4e5fa13b317c90f948c12763aa728626c87b16563148ebf44ba6e3eaf)
(br 87
(k 7 10 0x466167f90f4654f430914d87cc9485a1e7fc6507371263fd3626e4ec642473d87b15072b286ab84893f234d833a3aff1fa33c0d271f1fa18c838788ed0e06d71238f84cc748e907197f854c8c1de86631023fa32838792f12f0f2574747e06cb)
(br 96
(k 6 9 0x6ba6c1fb1f799ae0df1f4dc9bbecd78ea4c81a1e94a32127031e70b9684994241d444d841c0e57298ea94284f54e87b1427ac2e7a1271f3d4a18e8f51263cc3ac763e7a9bdfaa7)
(k 7 12 0x1172471f3ec8e83dc7df61eddf0309c99c918f91d245df0b1e67e847e173f1593a9e63aa909d8c89d7c88ca2e91a5dfa47cd712948e3f0f1f67792d4a63f031fa12933becef1de838186785b1ca3a2e8790f6ba755610f92a741f66baae1f3d2364dc6f8cbf552c5)))))
(br 67
(br 151
(k 7 13 0x35bf45ebbc57b2c7e952bb0f326679c7d523cc835a95e2931f3bd26186a926a659064e52b49ad49692665aedf719136659ae5f6564b465a56f38c85ea6ccb40c65891528e2938fc248f861bce6e20ddf0b1f66b88193eb51034eaec2753d95abc40a6abd41c3c24e3e43e4a26c9330e6e35d2b4188faa4b513ebd7785d95e5abe59715)
(br 158
(k 7 12 0x5d95ef93fc2ed3a5095e245532905ab5e062edf2276b516b0379819d024189da6a811a5e6b523ebb7fc6454906153710afa49a52247ccb5d8af1fe8faec8f9267fa8e48af5f3151f6284af418c35389f0834eaec41abc274c1a1a9df215e830f62f686a77f8465428fa9de70f09d2bd065385a95e833cc41b0e6e1cd030c153bce3e27e8fa9ddf0b)
(br 172
(k 6 9 0x12d0ef32d432913b94c249f92b35cbb818a69fab50d781a75f21968fc0c9ba3efd79c6447c8329e6a14f1f13b41cacfb94c3c12d79c666e4e5197790f1cd030a76096a5dbce3f0b)
(k 7 12 0x50bbc2965a4ecdc6b9771926e196938fc248c92532e3f031ae35c57cdd0653c3c8a91547d3e4650f13b1f5d91911e5da7441a7d6a4ad1f32d5ef90fd8f8489771f3be2a1de6599c4ae9a750a11029d5a8a68559aa755e8311e41996bb8cbfc20ca78c84654a839ba3e186914e5df0b05a9532b43e4a0a912b49ad51e2d5073735c5a8fd6093aa709d5ab2e32f3))))
(br 151
(br 53
(br 82
(k 6 10 0x4ecaf1254995f5d2771d3d4495271f1251531d958a98f91d77c0c20ddf0b14d465091071d5a94735d824650945d86fb)
(br 87
(k 6 8 0x42c8cb2c48e124250341cac818929dc40cfd38a5e460e2c725d271f0928e227d072324e1220dfad7)
(k 7 11 0x24cc122c49a46970f98aa129f0f38f85eb0df665aec4b8fd0b71d2e897a388547c84b2e6a2ec6ba6ca3a4e8b11f32e127ea7c9791877c7431e3e25ddefd0d78ca3afb24a65c2526a911623d42246690a93f4849c68e23efd42646750e2779968d4b87ea13233cc834f8cb2062a6127ec7c425194bbec8a91622a978dbbd26b5)))
(br 60
(k 7 10 0x1de8aa4c4199618c8377a5c95a3e3f4a4cd5f620cfd455de9f1098f8bd7d91526b091094bc7c8e93584bec8f8d749957204ee65c653abb0499a48786bd5dfb598ca2a536121f625c938fd6c618c349cdc40d86ef8eaa49186323e958759bc8c934d887a2e8ccdca19099a89d8c9094558b2b4183f502630714dc8c48e328324dae42442657151424ec6596af)
(br 65
(k 7 11 0x10f45c7cc543bcfb4ea7c45e561dd177d89d9dc936baec286bb24e4a4667a466aa4f48abbd0b5091935c2f66a7e89d8cbec8ca2aef4fad43be3a0fb84d7477a332d2568cc7582182465494ec5c779f6671dd86a51964651731e562847eb1c2461e57656479b90f3f491c65aeaf)
(br 77
(k 5 9 0xfd1ae4fb04549226babc31e3e26b093f5ae7daec3e9177daf49691f32d255da347d8913ce16a1)
(k 7 10 0x84bcc9f0eeaf0cb05f8b82daa4eefb4f92b4dc50a449d47b0c3ecfe32c5b19692a34a9478799dd2b0eefb0eecb4faec508a11ae9f5a8c711e3bb0d4a0cb4dceec354850e1ed757a2c638ee212c795909455ae2a4bd2d5de6585495efd08eaa51e23aa92d4ee6bc266e2368ca3a2a4ca5e9dc476133735df693)))))
(br 60
(br 158
(k 7 13 0x93a4c7d90665a5c28eef7c8fb20ccb87a7c08fbfe2a85d2485a1f5923ef90409deae47d2e48daf194eaec7a885d263e23e9723b477d84e9f2c56b8c5216c177aac4659621e20d43199b8ff1070f95881d2449cdc40d3acb8f88fa1ef948daeaf1451766935e2a1970f35e3235cfb1273711f3ecee6baec77b0e3aa9)
(br 87
(k 6 8 0x19c4741cac1ae9238c7c4d8a19dc42cffa191d073711d4992347481a2e91c6506d7115959378ca3ecb)
(k 7 11 0x454658cb8f92d4551d4d45266b177d8fd272f9455de9f17a1c63e17a717d99623c4788ccad066599c7da3e21f578c9dc8ea2a1dc9320d238cb5d3abb12b8482ae774ecd4799aefd2566b8c39b9de65d363227cbb35e2a35c958938fd6c61cde3aa9048d77196b87723d498f896c2c6393b19455deab)))
(k 7 10 0x12f1f0ef49ca79185abce36fd0ef35d522d4a97d8a123e93a45f315232475165091f48c22c973a8bb1d5492b0f51c52249854b2c714bc7d5f0324e4b8bd2454e2448f93947632a1578c51278ea56c32ed52ff15e11babbbd270e679c7d4f0b)))))))
(br 93
(br 127
(br 158
(k 7 12 0x12b3ec8f91f5787997b1f28ecb4f99c26a236333b2070f929196595f43e56465f62c695a4d333cc274a93595f4d8fd46597031965ad63379f6b38fa1c476560f27caf5f64643f5225e8c50e3195693b490c61ec63818fd4649f79a563e972565e835c8c87cad9617a9f10eb33ce3ea7)
(br 144
(k 7 10 0x995691a4eacccb1971926619703a3cac4687913e995e8792569d658274fa3150b4d5236926aa29855f0710e4b95e20659d253a2b4912bc9d3083e8d363059a5e7632ec64ec59997639aa4a792751b1f)
(br 151
(k 7 11 0xa8b1c8aa1d1912e2128343c8ea5c81996c7a8a8f2b0bd3cd3e0f3359966124a65a350e21c6b11a9b63903232f30bd18c8cbccd6610e24aa352f1f1964652e2cf151971941c1c21cbd17b35536121974d8c85ea5e3afb)
(k 7 11 0x276cb464212bd40cce5451e13584a3b5165cac11b358c88392c1c4c53b4d5390b7453093927335079dcc8e2dd151b1f049c7ccb9c9079abec2f4af29c8f18e476cea3b2e5626a4550ebd32df617b3526632e631508d9ac660e48c23d2a65a4c49bec4a94e8c9397ea363f4b))))
(br 131
(br 151
(k 7 12 0x31a2641a1c418be931221dccb5692630c54a4d06c7083818569dc81c3de62b5863ed268f08f11ec387861d0d0b0c34e8c35ecd4fd232cb41abc1ac8fa129a89d2b692630fd648cb9aa0d0e26aaf618772f450d1925ab44d4d6b50d646496cb7987720c892d4a8a6a8cb2d26970d64d49a9ad7a12f5130d133b84088d9abcd960fa973ed269f)
(br 133
(k 6 8 0x2551317a7aa9c559264a94b26b2153c7c568f28992a0bd90cfd4e7f23e20e7e46479a59314a44ec64419572d4aa3c8ca5220c959681f633351664192b2da58a5a872d8994b2aca39432ea0e42af)
(br 121
(k 6 9 0x9f09796c7d0f2322766a2b49d9289ac65292768fcb6b29525a27d0f8c8349513bcfd0f92d2c43e5296c4c28b1f469353c88fa34ad2f67e12a5697e5a43c9aa1e971528c91f9aa7d3b21)
(k 7 12 0x9d2f52d51c8fa1e35c9723caf9d8a1a071fa3aac5493f40d566181de6a9d15ebd15f2d9da1c4b95e0af81d1d5613a3eabd87210afa3c4c8187f23c9f998af18c8fccc2f5494953e4ac2353e235332d1492be2a526a33515a5451f46c950eb3a5883059d2d0e559353252f1f0ab96966819fc20cbaaf186999669f9087f1254b52955abc57cfda3a7e2717))))
(br 107
(br 139
(k 7 11 0x87a3ea3136418ee57cbc7a9299292d3d6628f88fa8e8e2668f4bc96a767a9f68fa8e6a4ed0314692a6a525fb1f40a1c4c859c7ed647848d47bfa664214b4e932678989d47d2d2be5e6f24289889c7caf338f50ef1f5188c9eb4b28d1eab)
(br 151
(k 6 8 0xee9d2bc57a6496a1e146fd0c651c263e47c37cb626871fa848a4c65f613a56c6484aa4c513a57bf62693)
(k 7 12 0x51bf5030ba4089ea0c9d9ac3c8f895a43031f228e1281c7c47d3a3155e8e89d2bc4e95efd7cc4e8e9327e2bd3f898fd23b091159dbe63e2871d2873524a899134a9eb530ba50e6b3b87aac425136293d12b0909d2655f139f9095653d44e3e254456867111f92a7a7aa361e256a189989abc9e89989c7c9084cabe270f37889abc84a273f01cc631de869528e1289c7c5783bd0e3e2873d7ac3d5723)))
(br 135
(br 83
(k 7 11 0x5ed0c32e3a51d5632c469ee46112c112246905e71323e0bd9ab0d1795a261352b2b38fc2e8630450cee9d79a1c4d42131f39c2e868988f12b98a862a4afab2718f9ee4628e9a9831f79a54659237a821d670b13a60bce3ea3)
(k 7 10 0xf30b38bbd459af49293b12b232b6f38f8a34bdf6466267715726a8ca7547276919e7513bb2c27d962745593e790ab4e93f1311347d3e55d4755a54ee11f254ae2e1868f16718497a6b3d95a0c47a4ab325297c4d0eaf19648e8622e79acc79b2e321966f12a32e5f091064553d3c8388c69d4acd65654c4d63a94d1d170de425355e9972f7d855d1d3b1461c52b2313d4744acd4f221c954ebce3e97))
(br 99
(br 143
(k 7 11 0x25a7dc5d0b0b38ba16276f91fa5692d2ace30baca1c25303a39099d8fd1f6ab2127ea7e463f62e52c2da1c931473b8beab85a5425afd8b8a73f4469324a9232d85c844cc2d92f03438a91dccb26d2624646c24fd4fcbc8b8fd4b61612f48e5afd4f92f2af0b4989325afd2af0b50d5713)
(k 6 10 0x7abec4fc4c256958487ad0e1645df622e91b1449a3a7a9671565f96c2c4752d8598af389cfc1e65aa471940d1e40c5495b094659619624d3647c0e5609341d9c42d5a0d66f549de272f))
(br 139
(br 87
(k 6 9 0x1252327ad6c20c8710695b3862b0d1e1868f97cac2753e438979092109757cd72f8183591e9591c7c52e1662853d4c4e58a859848c9397ea162ae5277ab88fa043bb265f13)
(br 83
(k 7 10 0x56c9f9fb1310927c849fc8ecfe26bd13527c6fada562129f166629bc62c8e26f50274fd4fc8c6093af34a8f390891d5c9ca8af3898515fb23081a5a1c4c9357e87f2057a297514251a42499165194e9bd471f)
(k 7 12 0x3d423d2a48cb35e89b7acac518772cd2f3891d2f52a11aa8a3226d2a3bcb4bd7c87d2c6911211de927111e16c9748cd62a3234da55fb1f0fd2f63e4b535a58c39792d47c2f5872f3882dcb4a8bd451af491c7d2afb17a0fd33d1dea3b88e89b96d7c64a8a9c92da4bf63f13)))
(br 83
(k 7 11 0x2cc7ec4c51e1251e26ab0992ac23446af53e55c252a0ee6f518774fc469527e88d2667e7b1fa9f2ae272309ed9e46090a74de91bf626f311a3f4a5a729fc7491a8e4094b4fd5737cf6263cc9aa8eab4a84c9bd4655c466b27328c408fd234deb315737bcd0f0b)
(k 7 10 0x3f47ec4c59c2c24cab4e93224c629faab4ad1c0bd91a44de226913d92344d3e2769aa46a3a5556771fa48d4781a4248c93127039792327d2a9716689a0651c59cedf2097359970344e5e226772ce1687))))))))
(br 83
(br 81
(br 139
(k 7 9 0x14910244cdea10febd23a87bd4073409be3a28afd79c7c205423048d2063e28494bd49b9021fa81a5c7d0ed706510648cd4186728143890cdc476722f6524e58b1323b1f37abc264972366a408a12f4af3d66e4953111b3522a812528ac8ddec3)
(k 7 10 0x2bf1379b5c7e8ad0fd3b9be46244918de771328eace1609643843bf5024b90b3f4deb379c7c8991d1fb471ea60b5c6f9188cbe48ac8d864d49347c90a3b4725290a3a2b51d91915133214768ec385bbc7785ebbcf647c4cc64a190eef08d4c88d2f50eb385894a841a46f94b14476334327a85d9c2751d50865579ea23b435ebbd860bda39354f48ea84bd046d8c871f3789aa8e8d43acde70f))
(br 74
(br 101
(k 5 8 0x1470fd15a5ec263e50d1f234a987c8c4a60e8fa1ef31235789348d8e2be7aff)
(k 7 11 0x1172470f127093f43d4919e7094ea7a16cf5284938e91d23af323b177eb049e90b8986f9191b44d071de1848ecf63f0b0bd30a7aff49abc3fe3e48cf389a1624689c7cf510941d0b94a4c42526f34681d52591a167fc7d5a3bc48e3f090931ee3eff15e899de2731311f377a8919ec16d3244cea930ceab8fc2e3a48d1715623a757fa2e1ec33aae471f132555211eb393a89915e752ae3a79c2dfac7))
(br 67
(br 127
(k 6 8 0x3cc41a1e4551f11b195acf48fa2a20cad8c8c541c832ce4221f254ad1f09d4195b199eabc15b3715b278a8a19e69d2be3ecb)
(br 133
(k 6 9 0x4fc3063ef311f3d51a5ec3c23290cfe0e11a85274f5878489544a57a7aa749eb05dec309cbbd0743e5216634c1e422cc7e95a9ea4e3e2d49d14d9ba729eab632af)
(k 7 11 0x3bc51e3f09186122c346837b0d3a0c5499d4835ec1c41d7a2bcbd1072b32bab9bd870f24e213478f8a186f61919a9a8f3d879531aea18f665d1e26f909f8989f32e0e3f63e2844695d549831f87bcc8ca524962a1872b1671f11a8f3ce1211a5eace0e4cc49e93150814e5671f7e8c32a49d16683abe4223e3facc13b2941abe2717)))
(br 137
(br 53
(k 7 12 0xef08d2a63e579df2923e77be43be8e2ccc72f4cb7ca7c32e3e133477791f0ef3dabdaf23057ce49ea731d8f93947423a8124e72af77c2c13f4513f4d848b34e84a5254ad1dab8fd9c9bd5f1704ec9521a39179c99635d3daf93e07f4eace3ef3)
(br 32
(k 7 12 0x20c5797a4d8af65846ace2e11ab3859bc4e9822846ba755e51c50ce6167b0ad2f5963e51759a7c3d98e0de850679e93a810de25a3487a0d662d50923e9d65bcc5a8fe4fcb54692321f290ef0920c529fd3a31d22ab1de0af628af778c12bdfa2bd7b477c8910c78f9de57d1e522728ec7cef0759cabe164f49f23660c7de693)
(k 7 12 0x2cc7e8af77857aa4c53be5215ec53f457bbdf29323a116ef3f4879df29a3aac579364f8c15591f43c9f65c8c15f293150630557170af908fd98a7a47cef0de47d26af9c889182c71164191f49abe3b0b1964fabe2f4cb8787ead459c6c49b063ef3)))
(br 144
(br 53
(k 7 11 0x187470c377c8c8fbcc8c8f38fc5c19c9d28ec713da3abdde2ce3f0b037d7d861224ea7e2e2bc831be161968d2b434af4619969d79c1c42d3d18e57c7e7247d0746c28b2cf3549171d432caf568cb4e8cb469449ebce3211ab330c7e8759eabcbd34847d3ab3246af09d8fb2d32ff)
(k 6 10 0x30c30ddf2323ef3091628f38fc5c1525ebcd6617af36594332c6746c65a36a91969161c3c15ebd61841b0e2e2b4bd79c1c83833a45de5991f6391f4655f0b))
(k 6 10 0x14749d1f17b2324e8f857bbc65c7e4647de6fd0b38f893129476ae4768ec377c2c918932348327cf3598a91193e5429d0ef91a56af61854c6d271671f0ad5493b19659393e57aff))))))
(br 98
(br 87
(br 145
(k 7 13 0xc722f3744c8bbbc26e563d43dacea1c95ae286ab1edde899371392b4c99ebbc1ec9b64c4ede57256778ef44e2e3bd176b9ac2127b2adae21f43156a30d68a9edde28c14d1641aac425ae7b89d1c63a6e898a69ec3db1c20e7b3777c2c4f4ea318d7378a1a5ca3a1e6ba546492a8f5583bc714b9af3d1af133d8630d74a8f235cfaab0bd45d226f0ee26d136b9ed471f)
(br 156
(br 139
(k 6 13 0x52c94d707f42d0659cdc42d062849161bbd2b11e4d8a559c7caba9a2aea71309ba3e51dde899e4a120cc9438955591f10a4a8fa48c4cde2454aa3)
(k 7 10 0x27aef9084aaae3f0305ea443eaae8f130ef47c4ac4d5661c3c4ae1e4f4499473b12aab8f8408bd3cd1e26f921e6b8939587ea06938f89497b371068789cbc55cc78c9199b859a1c932ae2612aab1371324c818bd21cab3ba8c5e86f43ace3e14224cbd12664cf5232913d2b523210a33d881214911e5265588143cb5df0b))
(br 46
(br 158
(k 6 11 0x13b1272f2ac4655a64c2c51e0644df2242ad2528332616ef1528c9f208741c2c54b0cab9a9291872f1670b648f91133bd5729a3c3ca48ad43d524ed2b7c89ba0e320b39ba6c9d64bfc44d0349956d7)
(k 7 12 0x17b2925223f0b3e509ae87aa13174ac84b5c20e127a90b4a6db0f4e92b21294c3d7b3520e25ead8fa5615b518c9132b4c92768bb5e921473522729b6c549d89321e5e10941cbdfe0fe51a1ca58b852d138bdb4549f223d92a527643e524543c9072b97c249084ad0e8397bfd3b252569792b0439ac9341cbe322a4a3cac7fa2e8322ed732642fd))
(br 178
(k 7 10 0x26f294bc276ef9089bab632ff1378c8c913da3c85df0b13d948ad8c859bfe4b0f024d932f9292f8c824c6b4e97b2f9490b4644e94a48b249bca643071561ec4aaae0621697ab4951365692b3d4987f9265e9e46495a87598d751c87cec84a072f1224a84d254b3a392d568771ec8777c2d471f24a1ae4d25475948649ac831063595aa38fd6ba4e5e27a9b92d83b2490d1e1713)
(br 35
(br 189
(k 6 9 0x23f0344c55987071870f226878932ae3ef90c9899031af134984968e35c1d872f21e64877c846192725a3a3eff09eab6328f841a1e64ca52177890b0e0e4f6270b)
(k 7 11 0x41c35cef8995383a4c899038f8a3c4e0eab20ec321e51e2617a9ed1c51cee3ef91ae8f82f6a6932a6c38390f3246ba4e272f11540c59ced199b864c85de24e0e8fbfc0f243ab63224ca38f9152932d21e64ca4a39932177a2612648586912b490b260f0b))
(k 6 9 0x6b0a14392626cc312e933acac20eab4e9355e935167479ec3c438877f94a49ab423ea35591342526d70a28f3210eb255683b90e611e53ac9))))))
(br 99
(br 86
(k 7 8 0x23cff11f8bc94798f61fd572d22e47c55bbe161367b7fc84285e648c634d9032128d41cbc47d36859e61de8b1e67f55c4c23f2f84889a2aa125e142a58ac7df24bd3725f1316639c7c1e65aef8584d967451dc1e53641a85fe87)
(br 85
(k 6 9 0xfb09591a2ed741c3ce2e839fc42d666b9f63ce0e0bf0b0bf4735c98a4a50a5af389cfc929fa242306275d1124a8f2fd142469294a99e721fa8748483a129544daf1f21642e8e44d0608b7cc4daeef)
(k 7 10 0x21c979fe932168b89389ce44be0e8ba26d708b8383fa4e26f315911f49cbe12858979e69389843a26c11e69a20cf31ae419e6871213a906465156b913465e6937eaa424c8ba16a5339173fd061fa872167f92d89a95e6b3)))
(br 107
(br 85
(k 7 12 0x13324c0f2ef9ea421cd234ac7c44d263f4fb1e64652149c1c24de7139f879a1d131fa8997c3ce0e849dc89c5e3e28491bd51f8790f23e49c4c50d0e4f4f31577a748aa26a68f509383cfcef43c55d413bc7d3a22a8dbec91c3e7a1eb177eaa48a95b8b91b0f949c4ca3c5dde1a4a1246f587825e4625c48cf25faf98c87923849dc7cbbc21e2aa0c5e3ea3)
(k 7 11 0x12b1723e79a2e21cf324e5ead23e4252691909232fd798a51f66f1f6878baa4a6a5a4b5821dc5b5154b66e7f5291f4248fc0c47e06a5799033bc40e3ef33d87da128acbc5be5f130571fe770f2627793721f3b2b95352c98a2b3b3f8a129296bbe8f1721218e263f50f9d9e67787ea273757c2e99252d2e2f1f43889a0677a3f292068fcec8c95f899038fbcc8a9374948f8482fcdc1965afb89cbd26a3))
(br 97
(k 7 10 0x12f2fbec7d95ca19f67f0a92965e15b2f47c1c5686b1e53a2f49597a59cf4838c959c852eff10e21d5a4a48bcb41dd9321528c92b48aa1e8b9fc3c9927c9562b2794a498be57a874e90b45c4bd0b41d172121e8b9fc41d0f94a2e4f4914561687549474a4246f956c543f5223e55b170bd45c874883ccb55b0b13517b472870b4387ca52bd3fc3d46ef)
(k 6 8 0x1466f23e90aac8fa1c928ad3050e4852f0702e95a8754919232833252e08d2f4f24188d64a5e42ff)))))
(br 133
(br 99
(br 137
(br 73
(k 6 10 0x115534484ee359d4578abcdd6647d561f4af2ad2227efd2ac26c6b3eabceb391397e877aae5ac90759f8af264aba391f3bed61664a4d6611deaf1d1662d4a9978549dc20ace7ef3)
(k 7 10 0x2d496896d948aa1d42ad07d4895a1dc6b3aabc2b51a2a4af648b522aad43a6c272a53388aa1d5a2944fd2d37a85e610e3799c37bcc8f8dec944acc22a96d955a23e6724672285e617c77174c93cc8f94cea1315768e8e9d4f325a8ea448e88b96b2512ab))
(br 119
(k 6 9 0x23aa90a1c8586af14d90a3a8aab44394390aac21cab488b50b3a565aab64a3a89132255215791d548875a848c85569329a9487d2b642292ad8a9590aba1c863a75)
(k 7 12 0x12f3fc97a3c2934b7aacc474f38c95943857a4c57a6d2a3ccc31e69326e5f3704392a7b4783251a89057ce5fa8e9d5361dc2b686870eb21286648fd919129555856a1ca1912ab5991d132558fd3a89aa42fd1572d64a3a4d0ab4899271152579569549c7c2acaf2b65a8c89bb0c2994935a4e5e2a4af0a5284fe64acc4b5e664aac1d496bcc993f956ad9087eaa4af262ab2b52b07)))
(br 87
(br 131
(k 6 11 0x8a8fd2f642166508a12549d23d265a25e96c652917a2f49d2ec86aa83156455214a5064bc4183a8fb4723c85865aa4497a424852f8a8b330c9396ab44be2a9492f44e5a1069d24caa9d642c9)
(br 119
(k 7 11 0x51c94cdd1320c94a5a4dc8ed1d7aa309ea8e8e21c9ea3c8a8caa39b9470d687a1b0c244595583baad462534341843c656a0faab14390a267b648419e4a39aca1a1c2f8d6a361a7494919476b214d7aa3b3989a4230c8198641cdc3d8d641d1c61906879e9d4899292f67a4fd0e0ce832428f91e8e21c4182ba6e3e3e841a1d1e2aa8323cf66e93)
(k 7 12 0x8720d0f1218bacc1de86f510328c5693ac324d1e4753d146439869d20693418879469d59841c744d907177acdc8ea4294a5a10252acc4d9fa8e9d673130d626cab2544a9acee0c93baac9f8a39d4ee7b89843a748f12a47aac1ee6e9b1ae0615651d7a2f455b253a7728e23c9b9bc0c55a263f87f2f91e4d86f35c5d462273f40d260bd3393d56a1c264de9d0ce44e6e438870f2bd9ea4d671f)))
(k 7 11 0x21c2b48343bfc4dd3a15a3ccad97a3e0e2b41ae7a22c9390aa43595a45c909dc6b549567f22e244c935850a74ab3ca3c274a5a8ea1a45561d53d454915488aa5a7f1039ea749356a1c52cce45c5e99cfa2f5175688a8c194cdc1232d3d697174794752c4895b43438aba6f1d244474fead3ba8ddec3)))
(br 138
(br 73
(br 127
(k 7 10 0x9b2328f0c30709b5a93f1f11b9ebbc54c4fc860e7d8a92b4bd20f210ea4c97b2f77b0c4f8913bc41cfa3e67a9f5e848a1d6a06554a7c58dde276328756b2c47d2e20c1653a5ea7cf22b50e32cb1c1e42b311f3be8e47e3ac7)
(k 7 11 0x35cef15e7787f2bcef90c1c7e913638fb44dae48463c4c28d964dd86fb77c749593e599353f68e44d8e13f2727a51c7c59d1dae0ad2f67ac317a17b1f186fb51894906af31e274777be427a915e95a3bc2647977af477ab60e2a42f4ad2a60eef6188cbe4fd26a2b63223c7d7ec1d5e3bc41ccb3bd1684ad41926d47612a907eb260e3f626af6389b3f454ab45290954b1daf2f))
(br 63
(br 97
(k 6 8 0x45d1e3fd1759abc4a61e49d377fb2c7fa5a3fd96fb1177c856b2cbd24a4866eaf7f89bb2c8bcb5f615f4b54c7cd0e1eef)
(br 89
(k 6 9 0x52ab4c92a287a0ed71ae44cbd092a8e3f3b7ca7c87a0eab15641d3e47c54c944f9530743907908af13b43b5c988658fa4a9f51c5c4f97a0cb3cab4428a92eb250e13acb41e42ff)
(k 7 10 0x117146286838388309f8ba8dde13f2f13f478988f0837fd0cd709f51c7ca989f41c1d92af0ef5683e55a41d92875791f41c21e5e20f2f648831f2a3a3ab43e5de18c8383af53e27c43ab441abdfecb09b8f9f6779ae2b59622c50e0eaf90841aa48fa0e7789921d9641ab65e2b497a7ca3aae26c7)))
(br 78
(br 87
(br 143
(k 6 9 0x3bc978559967912e6b9ae7b2313e77c4c7f889a7a7d226812327e9e53eb30fd4f87cd1d2377837a6cef3f62ea3)
(k 7 11 0x8b841cbe0e13f2f6b9749b9ae3be2ea31178393750dde870ff65a260f65330c838387b22e8328dae2a56614227cfaa307d29a1c1745f509ae7b252549f28377d1c65943779ae598a1b2e5e32cff35c23d861e646ef2ce7a3bcd72ce2608f7e936d75195c44d2f4f8f94bd258b89ac5d2322e35e46f9778b31672527aef7f84d6431713590bfc27c6312d0661cbe0e6b))
(k 7 11 0x1569724247bfc45e3e242ff0a33ed27adc5d0a1e57a9f12f958bd7d8a1106bd8787da7c8f7f89f17b2f83854a14978812527ca5f4743a844bd42bd77b0c324c3978978788730dde44ca3bbc8cc8c2a5198784bab60f2f4f8b3083568835e9211e5669f0c95a95a877fb2c4d93e117449371f5589ea6ca32856a0474dea39e63eab22e224798f893c5d3b42a7d66d7))
(k 7 10 0x28d132264b9471f1174391f44d564bd1710eef1177ea131f51ad443b2c339fa9687ea1ca9978969de8faae26c71f6838c752946284cb548a527a43aa425b4743a8ddec312e47d136389ec3c47d0e1fb1f51c5c879138faadae1ae7ea8d3e27c54a1dfeb3))))
(br 143
(br 78
(br 87
(br 81
(k 6 11 0x35c84884a269f7c8f9778f97ed1c9aa32849fb3b09b466128184faf5fb2f1034da327e87b77c8c1749b466067c9195461223abd245fb17)
(k 7 10 0x44c89c752f242ff1563dc8c4797a5992f48d964b2b2948632ce6a242c925af920689927297791d8c98451d56979fe45c92bfd2f25eb5818ab4bc55c5e260c7254bc7ca542ac7ba19254a52d779fb13918a52d441e769f3fd6677092c8e1e47494d1d2f1521edde7ec8c7ebe6262527c92955d1c49cbc35c793d957238189123264c75ff3d))
(br 107
(k 7 10 0x28c81a2e9b077549094d87723b137e891c3c8d8f6abc4ddeab06f91a2e284f9798a54f84990e3cd233da8546c12263992f45c81bcc79a1d3645cf344d5619c5590e4fd5d412127e93e3ce067b51ad4949079d93e1f2791f313558a09bc9f4851328e2e4943f6b2529192aca52e93f2128c3e6aea0c4de6b3)
(k 7 12 0x1e63ce42970ad4ba42ff14b4862e43cff3e5194847fd24be474465ff3d1197fc84e228f0f3e5093fe4a49d1789a7c4bc59a6af3135255e70f4b8971fa93206877788f1093256a4f55a877f8f3233230a387c74ff1593c9094aaf42b29ac3de67facd3ecb)))
(br 73
(br 99
(k 7 10 0x41c4ac7435a268490944df23bd0944e3a1ac55c4cf97ed1c8391d7ecec818a9848772be5a15309077549df038e894d7484abaa924aaead51a1d4468773ab04af0ee77a26b57ecbc3a8772128dae83bcbc57c85fa0a93aa563aff)
(k 7 11 0x49438a4af30ad4b84bc6e7aff15a7e80b396bce4215b2d97a5e0e2429ea7cad166a910eb57fb2c549034254642454c4d561fb211fb3d20683a263ca12a9599093cc8ea7679a7c4ee9640e7a3ce26b32127e93e3ce06a360b5c8ea0e7e8ef3f68e978b34d42563a56c6423b47899feef3093520719103a3bbc9ba8e6bbf54651cf90a997c0c17d135a992245f2fd1de8c8f95e8ad59bfe7aaf))
(k 7 11 0x7ec4c971137ea8c23b0343d0923a9abf546c11fa9e87ec4d5640d091df1d23a4091d64bf546b50f34b84dbfd0ecb1131ae44d927f8ffae8ff325fa875a88e9ec7ea1c4be4689a7d52193031fa8e9e49190364a5447453a3a471355b1c31c37b5d564753e4b4fd3e47ec5d0e3cc52d3726efd8b9e6d723a469fa9f51864bcc65a7c79b5c4fbfe7a3251722e3f5e6d711a7e91d60a7e26b3)))
(br 78
(br 153
(k 7 10 0x4f51eff12f4b8bd2ac6b1265ea0d3e09341cbd1f072068b90740c5d2b51e25a90a5f1741d3e40d0717b1743bbc2f65e09779ab4bd4f8fd08761c0c244bd97c1ddecb206226934f9562328ba1c20d0a20dea44d269f60843c0d6ad7)
(br 107
(k 6 8 0x13f43c24e2687bbc41cd651a26af1f684a061ec77c0c4387f3da8484a2681a4d46c11565189b508a38186b2267b2ad5eb513f79956484afc4d26b3)
(k 7 12 0x17a0a154a1d8659c1c07f87a8c143473260628e6f24cc9838bd87a1d86ef137226a68d6aaa8650d1e060c397cdc4be132b3bc5094759c4e2e2cccb167190cb2bcac8cc4caaab645cfe1f4cba3bbe1e2862ac9330dde43e6b2106f359261ad872f21e3bd43648a19df4da3c4e0eaf)))
(br 131
(k 6 10 0x16a559668d21c6b9de57c4c59465aa48498eb52be5e3bca92ac65accaf908b331caf89d3441877c85861dec7559135985292a4708cb5d4a4a9225d57cb4979de14789bbd5ebd)
(k 7 10 0x12b978b315e5991c8f0af419364856737819472bcaea3a35a4e8ccbe26c7051b044fe3290acc8cabe062acb328caf4be121fc2354654cbc8cabe26d704854a548fb4dd46c32568c93790abe06156c70418c92148e7da3abe26ef))))))))))
(br 126
(br 100
(br 123
(br 87
(br 145
(k 6 10 0x7584cdd2b03b94cf60a67723ce213228d3e6b5cc7c10aa33194328d3e135514d641d7c4893a51d3428cd64e4ee993dc4c4f98650d3d27313444f6ef)
(k 7 12 0x20d3d8bbbc4989ea0e2f2b24307083a38838bc4c298a1314be42d2f45cd63b93b22695c5d0645c89a3e6f2268ba0e7222f131138bc7c45e3e6f0c54892b4ea0d7625f1f46d111de8fc5d2f2d03ecf62e46c41c5dde35c30c937794c31926619461159da4d726b0c65191761b2e3e3e4519071789d7c4567620c4191e6ba4e5e859ff37))
(br 93
(k 7 12 0x48ccb1267f99648d0945d1f2b08b9dc8ba46af9ad3f1309320e5f0709f23e2e4448f9184393f1197bec13a54a1c38972970fa48d1330ce29f358fb12d48cc695a5c61b1c44ebe7d89991a7cbe22e79a74a31e697658f345c97a2f4b22e30e5efb48cee28c93173233cd1f1f)
(br 97
(k 6 9 0x41c8b92388bbc9187720ccb12f4393e1dcff498bbec38939525424448bbec77c8cef1f035a463e7d848cd71f0d622f2f3fbed46b9)
(k 7 11 0x20c3e93b41c4425d267c95f88ae479843cbcf35a92f26e651117da7cf35ca8c49a2a1267d22a7da0e89a0d3e2847da269f1de9322227c933e9f6227390613ec851150a0c95a3e9b9de8391145d068f588509174bdea832464ad233992345d068f22695a3e22a8f2428ab5e6e9354b1c1f68f8b8ef28c7f9e62a4a38ba3c1271f9d91f8b91f79a5d6a47cf311f8ba8c7f9e62a4a38ba3d62cb))))
(br 107
(br 98
(k 7 11 0x42c26907173cc4dde6499072f27647c2fa2693978a3a1e2e47d1979a8c3c91245d3f22e3bc7c8ebbd3a2271d45c8f0838b9138ecfc44e3aef0f23cd0f1f54879a3a5f23c3b9131f51aac1e52625e93379560a989cbc2ad3b90c2eca1219dc2c9b8de4194717152ab2e92f42c37c5c2267954aae72af)
(br 133
(k 6 9 0x44d26a909ebcd6a9b20e9b8549bc42552938f93715283109549bc9b9529397acc1666f1dc489533d13a49c840fca9499221dd3b138faac2cc9341e4245d1f9e92f9b89ca4e26af)
(br 138
(k 7 10 0x89abcb915e9326e93a6644d260f251a263e47c8fa749323f11a3aac1fd6647d465788f11249c7d561671f438909471d2e53f3b136599564f89d0834ec1e422acaf2ce7a27c7f26ea5c7d47170b343841a753e13a48abcb315e9dae5272f)
(br 143
(k 7 10 0x8b89779a8c2071727af34d93b45c4bbcd46b50a325d0e9d8872d4a38b8a312f566369779acc45d1da588ba44979e89aa46264d51d45d5f44546ab1e63cd3651933242f30eea325a1de6a9e877939531355a74275099792f0713ca1297212a95993d44ca315f4dc973acbc9e8389ae5e51ced5e1c4ef13a54922870eea31de22539a3c4d562124bcf34ecf2972762569997abc485394451932a8d7293)
(k 4 5 0x11741a7cab1561ad3eaf)))))
(br 99
(br 88
(k 7 11 0x24d67191fe2cc8f8bcac7abec8b8b323e7624e5f07121242610ea40d0f119583ea0c6b0be57a86262847d1271d15649c4c498ab24d43117789d156a108389a7df74707d96647cdd13c2897d444595f39b6c549ba0e15e8b24e270b07d2247b5587b44cbe28491a5ca6358919ec3bc9d2be46634781428797a162beef9d9ac4edde8f4989b9fc8f25e2262e1e4712255656dfe9713b3ea4d671f)
(br 93
(k 7 12 0xfb22e7fcac7f8155454b567174ee921675facc7c958ff27e0e2755b8fc843596640c932a2b30aa8493a832a28f9594b25c61a0e0e4b49d04ba1d664989d61d6c88a322d6a20aa5ad465a57e12718fcbc4c84f4d8439dc9b20c6b1f53a4bc96a4c49aae3e22a8f8fa33a6c8f9ad3f13)
(br 133
(k 6 9 0x25f4315255cdc549662ae77558b30ee47b0c4ca4e5e24caf2cc4c93a49aae431f1665589397849932b32ae43070f3509322bd1613aaf2a53615257a6454966f34989d23e9304f8fa255713)
(k 7 11 0x439138ba6c7f89ca64a125a9743acc40d0e1e626ab0a9439237f9032bc81a46a93d98626c7d0f6870f72107dabc4d569d11d44696908713bc1deae2969b8e2b332d64564ef5aa265e4be26932a24e86b12661a3c8ca3e9ba6c888938c8af83a0c83a3221c939bace5e1ac8fa6c95a3e24c8ea0e0ea1132b39092323e9f13626c935489359cbc41859d4d2f49abe2715))))
(br 87
(br 131
(br 144
(k 6 11 0x24c972ac8a88bc645dd550622a8ea85561429d1d47d3152f751269b9431ff551f49124c8aa8506244a91431555861b2d2f5b0592cc3fa862a554a11f5622cc7d5d8509758b41)
(k 7 11 0x315663151535926314b32ec298be9315b54d266b4b8c542c8aa4e6e2ed0b1228cc55072f0a0cbe2a22eab5d8a9c644392655d058a85c4c2a7558e86b2768f969173fca6897aaab33b1272f1fe20c9397d463224c10655d1e2e8ada44fa5e4b23a8ad4e82b1))
(br 119
(k 7 11 0x1134847ccf44baa6247132064bc863e1f43591f48cf29723e35aa67a9d276919217f84bcac2b88f1ad2f232228cbfe7a4ec1ed2f231458189729bfe3e23a0ea7b2ae47392262e607212be44d1f558ab91c468e4848310647aa48fa669723e1064b9ac8f07a7d9ece62eb10a944e3a1378192eff45c2b8ee4bc8e4248491c4c898a925c919ec5e72c5)
(br 143
(br 56
(k 7 13 0x1bc8727d235d83a9324b9bc4c92e870b95da7d661234cd44753158627d272f1665d9265a9372be91c4449c655230c21d764989748cd6f948cf42ac9f21d766293727d271303e99c88c5d3645d1e2866348d034b926b1)
(br 173
(k 6 9 0x51c87226772271728e30cee28e2f7308f32cb34388aa8e2f5f28e4388f8b8a355ceeab0932c5722ccee18a9122f1551cdc2ccc316693978498ea62ce4cb9094322e6324d6297)
(br 43
(k 7 12 0x2744bcde559dc4889d0eaa98cabf3d22e2cebe2748f55a8c2ac9198c939e94645c4c8918ba8d3648c3dc0c4ea8cee2a49959cdc3d9263588b88121547371023e90a565113ac8d365989115242a5a91a74ef1303ea6c51a3d623fd171868f13d4ba067d4eb2c478ba1179bc554626e4bcbc35d1d2622e45cbe47a14499f562b9)
(k 7 11 0x1acb144c530df2f09f58b2c30e7a58a3c195021950a6295f4dcfea30f6379564bd178c859a7cab17293af840932bb13e4d91eb19182662aa327a753141f53647ac4214754d92f59a4e6e6709bcf4ea27ca911391a4576122a3629dc48d8a27c9310a489273d35842ae56297))))
(br 139
(k 7 11 0x1accb08547891a3c6b4cd96b10b165aec20c979628f10aa39bb149e89111eb165875146c511ea0ac66ef517662837a6ccb266831ac9cb1430d1e37aee7a23c53196630de31a0d632b0cb42d0314235aa53a20c42ace6b0854f8a3a07674d9f440a0642a85621524893a770ab675d8ab1226f21c10a83509574d93948cf42429ba726f42a8d8b13)
(k 6 9 0x8713d4852e4450ebb23a9e89ba5c8790b1414c3da0d2e1071143ac49b8830ee4b90f5b1073762895a1d7620ccb4dd6319)))))
(br 119
(k 6 10 0x934ba7c4b926232874ead47f90e4ed2610a9f22e8f5493b10f3313643cf44384f9852740cfb2124e20687a38a99ec453ab11522423c91643aa58a27c870878faad3ac3)
(br 127
(k 7 11 0x20ea916a54843ad53a02762f3d8ca3e8f10741a7d62cb10e4f8b111f5890962a1d521e42e4f33d45439912c51119eab640ca12163283826ae47946caac263eb14bacc4f90e4b88ba4e8f24e87658cb24e8f21223e2281881a75968703597c8f4e89da3e12979584e9631719c8b92333a7c167091e69d3592340cf32cd62970cb8183792f197985542566878f832d3f4b11e831663490942a5e0ebb)
(br 131
(k 7 11 0x85aa42ace241ab242c55c5d6297aec2765ec3196166b1559860ff1547cbb0decb1972111f59ac62e20683206931266292d154a89c4b98f8b91562ab3172c397a5c658cb588a49729730c58b2e3e25ec332e2a48513292658b32e499b2d620d63bd24cb90a27170b9525662cd0a30cee17d3b49cbd769f)
(k 7 12 0x12eb309e9fdf61fe3f151f68f9969d23e4292e20441a1442aa42f90647cfa9d65ac45ca7a4f5ea25eb317261a3e561f4910811f56624667358eeb908f1ad864f4156934b2c566718f9111ea88ae459cce4e93d0eea30ef2fa8d25f62cc7a9acab8cf1f25eab946778982aa048527a8d2444f4d6545627d23e2cc6b9e92b47d620aafb47d4613357e127d0fa9d89d144e85546c6596bb))))))))
(br 125
(br 103
(br 136
(br 90
(k 7 12 0x1ae8f1ae2c51eab23a51c5ed550642443a25769d01f6933329222ddf43319493bce64251d0d73d9f626135155c88aa3c999ec6ba321f51d3c9734303ea149e5ecbd069f0ea3d8419d65e3bc712128b8d28358832c8399d1d1f049425072f438d71ae630d751e66224b9a1a0dee9715b9797743835a247927487a38bb0a92f8ee77d1dee93)
(br 88
(k 7 11 0xf721cea9b0c63998e9f0bb23e2e27c39a558eab09fa750e2329d8b8bb7b93f1ec9da7e8f0d34363a0c2752a12a6b4f9761df4311f031ccea3dc9caab2f45c20686ce5354f4f2aa97f22c2987e348f76796d1d0697)
(k 7 12 0x1090874ba24a587acd545071254e7495553a22439a54a3a2e97a0d2e7912a25f1725af711924a5d3abb176254892ec1f5ee4a820e976722d3b3ca5d3eb9172177134e91f2748faec3d4f217d12348771ec738fb1d2aab12a4f9ae3a82793a955589728ec70c384a3a5ca7c2549b639d45cb5cf208f63c74618f75ca7c2ac935cb5ccaa9)))
(br 142
(br 88
(k 6 9 0x16a3ca331703da55564f8f5458f540d063d51f40d1ec723e7a97a224349ea5e92ca645d1f3983591f198193745cbd3d53b40c40e8e9b92d40cbdb3c8d0697)
(k 7 12 0x1490ea9daa41c4834f926b512e524f25249d5d893212459941ae936289325d86795488197a970c6565069f26e4ba4d6b2f0f22329d5d84b47963a64c118291079a4a329d5584f936499e55212d41a7c33a6e935ac4c52cf226b495652e25c28a329d5d89730cbb236a883cd0c6746c9e4dd1f40cf6c7559371272f46d314e48b92e63c655295))
(br 139
(k 7 11 0x51d3b4dc4896a35c9155839d1c814f86f51c815dcb42969f2aca915b96a96bb8981e4915e9729f2aca961cd41766f1768196a5e4fe4719186418b52a5964b503152cbb685595220d625319c819872f12e4fb2c9e13e548b14b9e4f78a8b92a4ab12e55ad44f9524ab2d2339)
(br 145
(k 6 10 0x1525ace444e122129f12aab33d1c244bd4d8831ea9155cdc5a952464b3c265e4e4f246d194a92f06b14ecf1f107370a6425074758a5c8ca2620c8aa3d62c709b2ed159c8b944c2f53641cde12f7)
(k 7 10 0xbb24c4fb0c25e7303096ad498a12bd6b9394d8b54e45c952d74989c89320e128727277126d75dc4c16a934b8851233529309a385ea6daf1b1523b92e4987725e7207740d9d762e4ac92eb52ec5ca4daf19)))))
(br 107
(k 7 11 0xa3304bd2ec2bebb478bd24c51a26c577aac5e8524f2bd8aa7c5d84ed336091b4cd3b5a93b5c9335ea7def111364f95627c9d0feb951889aaca3628ab1467f2063aa3d77170935e851c6c24d462929f5a88924d72524a1a6c935ec45ee126a910e44d26a3628a31bc8ca2626ca928e228726644cee4649723465a991195a4d772f)
(br 99
(br 123
(k 6 10 0x39a2641a7c43976c310644d1f5253e47ca8cb576958b12a6731707b2a5364e51e44c214a12bf11a191e8310939a553e23d7723)
(br 88
(k 7 10 0x1ea81d7c505ea81d1cef0f71f23e9f09f1deaba389f28eab8fc44779763bd1b1de7b13ecba384f9ecaf93e8f8fc8c20e829c8839f85d907414e4fe25c5da1cab8f91102aaeea26f18d1e32c20d974745489c7d3f17)
(k 7 11 0x88ad4a98ba1c48d2a89aac9f10e5591d4469689a74338b54e88faad2389c544384e62643c5d66109a3a3e89c8c77a3e47e271d55b14069a8a3c4b566619971f8b861c9d2345c91909275871f4a856e2e91c7e26bb)))
(br 123
(br 93
(k 7 11 0x18651d2539186978bc7c14b31a571f848448ea2faf62230e2e47c61907170ee13d062fc450f2f15349a4628c589bc758ba3c8f8425ea8f8bf5f0a389a66463d51312a8fce48992f3591e25e493bd262e1ac3b87d1dd6a4912a8991f4be92750bd9797e229f)
(k 7 10 0x1df471469cc5c25c77a8cb914248d1741848d05494c4eaa9a38910fe47d174b91145d0ea99c884a544ca12445350d72fa4af41d6623583d62f493b9171eb2341aa4272f547cbd91a2e45cbd88ae53ec3))
(br 119
(k 6 9 0x22e8724c49911147494eaf44989322ea34f88ba8e2ab91264f90e27c4fa8e2eb10753c82a62f491531110e4fc653a2a449ccea32962a67a9d8a897ce5154745253951c5d8ac3)
(br 131
(k 7 11 0x559871f15661a3c28e30e3ebb4a88facc54b2d629f16661a3209f3face2a6281671f43d2d760fe4bacc9a89f5465abb58c5c8e8438154f2974fd244bae63e25c4ba74c5618c324c20d0329284aa2b34398646509256b149a5c9983bd456647c254ef516194949a7d772f)
(k 7 10 0xa318228c889e52eb30a323e9244c958974757b49598a92f5969d11f1fcf21115c9fd4647c20e228f85123e79a4a758628c9d65c543d4ae4462a12eb98f854632a32a596b10969aece3b84ec4ca36583ac443a92f28ecf4932e7a5251132e2a52c5cd153928aa5ac71914b59986898a3b1d263e17a8fa651911f8ca547aae45fcce47896a6b4b518a30812eaccc397d24466962e5664b6a62335f91b2ea2bb)))))))
(br 140
(br 103
(br 107
(k 7 10 0x1654b5512bc46aa48e89720e5e8ba7424d4623a8baaca74e88ea5d52c52062ed034e8a920649a8d1ac1093578bb2a55623e1ac499e676f34444f87d49cbd2e25f51079498a99bcf51ab90a39d8a38ba5e0a334cec51c5c41cbd0211e790699da3e81bcc4b94641cbeb225cab90c438a34bc7e22b5)
(br 121
(k 7 12 0x7729313093898935388f29d97270979d8a71dd03a193b49d96ff08f5a829d8e25b0d4bac4a90974190d53ad4d22caa93b8a912e45ae447a1ab5498a92c445ad597370a3608770de875d843a4ccb26e93a3cb393ea75a8a713abb15935ad40aa6ba886b8d83b86b4fcecf2b912a12b034793653ac52f1f)
(br 93
(k 7 10 0x1369731c7720634c9c20d8e17e4e1027d2b66b8bc4c1624a93a832344a94658a3e2e07558a3c8d25e4ecb22e2ce45d23aba54ee16245d468f055478d665a1d6a1dc438d6710ff48cd6b91fe19e469510e8bb2d1a1dc4793a5ad241ad6a4e96271046c8c91c0cd6b90ce4e95e9513a28d234ab2d2f1f)
(br 142
(br 90
(k 7 11 0x23c8b137498934195122281ac51e7912f4592f4b9131ad2624c81996b1479d4539de65a2607b24d1e419de790de4194ea310677996b1aaa74818ee9b881ac4a325c938f89313aa327281ac5de24e267d)
(k 7 9 0x4ea9caf095578579ac8f94e26ceac554a5c4d91e4188351849b16263bc5495e4ec7c8fb1c8f8f622c9d53b152aab07d779174d91e538b3c8cff45cef22e63c0d061fe81a3ca74dcef14e4d87547c7d2eb1))
(br 156
(br 136
(k 5 9 0x2bca92e423cb629cef4b4af4b86392e579166d0fa7941ac49e8f227f313a85b21cfab5)
(k 7 11 0x831725a95e8116a9311a2bd0623c4b96a44d5e7513757a0cde2a25388358a5ca314e51ad432d2e41abd03170a755d5f5949f8a784d9e3e2aca32e4ef818b111a29d02b56589544c3a92e9b12acb0ea40a9c0d6b9315024a89729d628357c8c40d6229d5e25ca72bc2bd4e47ac56a2c4af126b5338b92c44b962b516a58abd06ff))
(k 7 10 0x7fd0c2d4b18bb2c48d0360891c44cb5889fc8d2f14e49ccd6aef0b52e85a86b4bc7d13499270a5a5e7b1f8888d20c2d4b619657ccd0618651c7d2e8127aa4c462e48d271724192e2e64ecb0ee659268891132e46ef0b64beb20b9a58b94bbe526127a1aac5c86b1c4fa97888a307746aa54b0d63b9969791c7eaa9f))))))
(br 93
(br 127
(br 75
(k 6 9 0x49d2f1219da4ea71210af40d1eb112657cbea32b0b39dc1c1e66b5c9620d6b915e953292f1515cac435c853213b212c5671f)
(k 7 11 0x27b1727697c1c4f62e4be0eaf1324e92a2749958b1c9da5e1844e8c35195a1c4ed0ea71264f8a8a829e9c48322ecb478ada3c9b0deb308f4eb2c59a9c978cb95a0d0eb513e13b3d13ac7033c7d7265a7c1e661d363e9d89da3f639ea9cd605b8f9969f05b61a9d2a10659ced1140c4eb2c819e625e6f59c7d0e8d))
(br 143
(br 85
(k 5 8 0x56d0e772928f0a94388f589c422ed751962b9049ced1748cee48d1747a540c288a750e48d2aa7)
(br 75
(k 6 11 0x11d10f110af599432cca34f8af49cec518af5983bd0ca32cd3e2cd264e49f61cbc51a06162b340cc314ea3408a2accc388c5c28c4099c9d53bcc28c95538b12a8b1254a784853a553a264952c55f23)
(k 7 11 0xb61675f889633784d8c29591a0e9f0c324eb66589f4ab1cd706b222879d8b328cc31466f8b9e659c33a542762ea391a9c638f613a53d2c4ed7d0e10ea71665b4f8a329c2da7d0231d263cc14e81b5c5cde2ce8b91751a9e46b5)))
(k 7 13 0xd723c9f2770704f56a46b2d4e4f5ae2224a963330b3ce4b532d0232e475115f6bcf51e21489c44cb0ee23597510ababf118988d65cf53e1629ea046f227232266baac32e7a58a5d5f1717295a26256975789713b150d2498ef51638970974fa04a4a4e0e20c6f06f899064b84ea05115aa1c899064ba4daf2f)))
(br 98
(br 107
(k 6 8 0x28493097438f33784192f2f49aa48b92f49abc0de838b837a3ea179a9c2763e578612648faa6b249d1345c79c7cde47d132271d3cd26ab)
(br 87
(k 7 11 0x11f0b34bcbc2563e267419b8ab8994f17113a292330d4e48c91c5c23c6bad92a538ceff4bcac619fe91a5e8984ac7d0726713558409272f096b14bc7491a5e0a7b59749ca049e8a751c8e2e4bc774f5fe83)
(k 7 10 0x25c418959069759bfc214c38b861c5d231524e96230d471d156f38f89512aa924243952832568ea5dfea711748c53bfe562471f4bc7f92f44d26a106fada3eab8e8538ab9fc8c3791f170a11dcde919272f16250d2f5981a676b153bfd06049942b129e6e8f0b12a5072f16653bfde6c7)))
(br 88
(br 99
(k 6 9 0x4e49f0af37a0c23ca11f6564ad069314e1f6732326232c839cbfc3fd235092355849cbd170a14992eff0f7239587b16a9325c3daae3a14e889fe730b525e76930a12ad4e65c8d3f1f)
(br 87
(k 7 11 0x123091bbd134f9130eacb20c6b29e7317206498ea4f88b90c8b9ac9329d06ff24683881197232569cc462f3314e9792f48d431965385116507397fc5445d2f3fc4c8b925557233392f45cff24d2312697958b525e3a48c28ddeb5136ab25d3f1f)
(k 7 11 0x47d0701d4851552ef38f8a90818fa22978ba9c1cc42a7c9eaa5062ab2b0be53ce4889423690a8305f2e4558fbcc42a7d2eff079cdc5ac9c378833ce7b1710626c933cc835aa1dfe20649906ff0c641c5c518ff5a89d41a1dde2467992b7f9518bad54e22e83a0d3ecb)))
(br 83
(br 158
(k 7 13 0x6195f171665c96aff0c32acaf91859923579d5fe2053f0c32cc8340abe2f3913a30ca9284b52ae2230cb52ae4648dde081b5acc54b2e2e30ca92d5fe9f142274b5658a10ab1bd669d09350b0456566b511b27566978f86f20c6594241b0c59a5cb57fbcc12f1f23f119d84f89d304df2713e0de85205671f7988321c5090a579bc4e98210f1f5195e814462ed7)
(br 138
(k 4 8 0x93a3e50430caf50a3f4d77c8c0af4cce642ff)
(k 7 13 0x8150a22274972d597171174691748d42ef0c348dde8babc12643a858222e45e22875ab5c2d5027f84fa74c11664fad6222d45a95711276d716af3ac8599bc31caf21532348c32729db1d1a4bbfc468aca74de559592b25530c0aa8da8ae52ef3908236468b956c722e558ab23ac12753e474af1569d091d9e3ac125cea1569d25de6c34a9230818b917265871d10e2d62ed718621c8126e6f59bcd471f)))
(br 78
(br 143
(k 7 11 0x21cc312eb308719dfe91b1c7fa4688abc618c3638c331caf25e5e2bcab4a9471d0499ac95638ef1ac8f618811c4ab057144e22f8499c4d697598b3095619669765a7c6589730c5ab2dfef312f4998227c9327aab22b375987b25e79a0479d656ad7)
(k 6 9 0x8bbbc839dec30ab5ab5c13f1741865c5d078188332d524ad1d1de9f4b9aeaf18e41c91bbd5e3fd6620e43bfd9614577c8c24d8e57cbe5616657cec598835784187eb349cbdaf15))
(br 138
(k 6 9 0xa35cb5c152ef61841a84a92d58e4e45ccad5e15e4acf94bae5af2f1861068725d6620cb957897a0d8e2a477ad49dae53eff)
(k 7 11 0xaf31c25d5e63cbc619666395eff0a5b1c977f8b325caf1425ab1e5f2b22213db18cba5d35fe2bd0731c59a5e5e31c1e56657a5e769f18e2ad2a166971deb5978c32bd471d0f24f8ee4385c9e52e65bcc5593b4bd52284a95981ee6ea16093b12e9e946f30329ad2b4bcbd72d7))))))))
(br 90
(br 145
(br 119
(k 7 10 0xf72c460a7c8f883589eec70f25193a11e5718e6f58b2c3e9399e82c49ccf55e7d23e2a50c8f28e3eab13e898aca248daa63a1729f047d667a98879aaa0cb0aaa13145d1eb31d88893a8c88a2c51c0c44477a18b14788351aae72cf)
(br 137
(k 6 9 0x57dee3cc79956414763ea7115459363cc6f4188ec7d5647c7ba0d3ec713e1f44497d46425313cd391131d5384e54ebd13e53c4506cf13d4ad0a3e62a2c4cf09167aae72af)
(br 143
(k 7 11 0x19e57d642c69a2beb3090b1559461d4b131d37370a34f9ee27d5e1e42acf28f12e4f9ad9eb92b29c9512a53910d3a93e79d645562267c25622ecf37b82259f1d06f34aecf351a9c4b95e45d4e0c79cab28f2bcf226c81a3c4d833a24a679a9d621bc5d96733b3d46cb)
(k 7 10 0x31ccf1461a46795f5942562a70cf5189b10967a0cf358cdc519761e6a72bc47b1d621e40d28b53ac484976a367b2c2bc6592f4dccba3b1d6212eff11e97b1d761099fa2e7fac54e25e851a44b612c712d84abdef2b))))
(br 155
(br 103
(k 7 12 0x8a94c55c4c8692f8f898be626930932be27390cb3191b196aca7a97c7d260ee934e626910939788f588891de7d518910fa9389c7432ca728e3e1393ea8c63a9e26f323a23ca38b8f716251ca8c253951c5e1a4b4f94e53115e7d0af9cc36268314e4b857cbcf34591355917027af54e2755f1341847d15438f640a1440abc456924491d45d1541917539a546d7)
(br 107
(k 7 12 0x147174bc4d845d1d379e556524814387b22e798f68151c7c8b9e628c7922f498a8558f74942479d663e9d11328e2e22621eb31f79a9c9a9029eab211348aac6394e7b27aaca6c3cd5640d3620453d6566878f879a6c204ce2050e214a137ace5e4bc3d93a3ac4d5f0b08328e2a23c41abe1644d0d0a728e2749425e6f7)
(br 87
(k 7 12 0x4bc41cf44186f4dc4c147475574922651922f98a88abe6069d1175189cc2e26a70a38f88abfd1f9e9150b959c7e5e31d0d11d85acca3c7e26930ff4be2a1de4da4c8322a75a388aced2f2baff95bdc8184790d45d06978490b0593ec5c8592e72b1)
(br 99
(k 7 10 0x11310e2a4f94e5272f12f49849d1d1714949cbcea1ecab226938ec7ca49594bc4d91f19d57139c8b324c2ad27138e86f29c8f79c2c25693afa0e23d5f798a147ccb1093ea4e3a4e477d1d06b10ef4990624e5614e47c35e6f7)
(k 7 9 0x9342c9788323e7543bfc3ce3e45c2046f8fbcd4622e8323ef343a9c539ee424f74793b45c899497bbce3e23a931622c547177788f1268729c4e50e53cf4819261e75b40d1e3cd4eb112786a3e8abddfecb)))))
(br 165
(br 103
(br 137
(k 6 10 0x1261f50ecb1464f9ac3ea623e5314e5de156671468727ece831351067ccc68e2ae7227c938e9dc888831d662426727983a953310d3494e63aa704249e9faf47b5391d1e6834f8671dc8355946d7)
(k 7 12 0x93c2c7ca5e0791965d488735c8d613f353e834a0ca36bd262e1d45192fa1a7c96a5e98a0e22ef14640c8ba3a731493ea8dae4747340c5ca4cee1445d16c2ac631ce9271146ef2e51e25c77a8c27d72933588ba3a8891da19cc93049a263a475aea35393912ef9139339771112e4e5471714e2247d51c75971f))
(br 107
(k 7 11 0x44d1f23e53a7c4c4ef8a91f4553f2f12b97853a051e29dde14e51a063e23ca4a129d4f853a7c8f3bc339471f55949274a725689aec5ca7a2ce129cc7cdf1711353896c35eef32624c65e09d29d02870baab0a1275664d87353913112b3559be3f0b)
(br 99
(k 7 11 0x969971719727196538ff5da2a1ff0d45def2b22a8e90b4bcff1eea9988f742e930712642d4e262c14fc4c7b8f78abbc96a22257112162a6235919689be6624ed271764c53f11a4826c49a2659a1e622e2afa4cab208fa679c9511d43ece49792f1e62293d263b1f)
(br 101
(k 6 10 0x95d450941c8bbdc7ba3c17648a1e761094e502177494e6228723a7ca129c9be2f1f07b9bc34a1e2eef01be2e93ac4499e622f2b41bdd1e45483a4cf720ebb1317ca129cc7d0e1cc3de56933cd4eff)
(k 7 10 0x12f4f91f2b44c11f2f9589f89bdc23e56ff14628d72898b97f823d26b944c8bd25ee10f332168bc4c1be2ea353c7c4392624d1e227092e53e20e5e106b110684a1dff0712b44d7644d2b53840a234914940ae44f9564e6160deb9223098b8558ea9e3e25f1512f47527a49731f23a98c2e0eb3)))))
(br 150
(br 103
(k 7 11 0xb912e7991741b2c2262223c4b95b44546891eeb910a44a2e8386b5c176f91e7392f897146d72064992f319dc2fa3e9223aa323c40d129765849cbd731f09713ef98d89d09351a263a2ac44a8c833e49ece62e0ab6b8b94f9074313e6b90642cf622ef1261ad3e24ca31aeab448af24c9f11aab3b8f745c56e736713ea1a5e9fb5d0713)
(br 93
(k 6 10 0x22ed722e45dee83a3c8390755a7c9e98e6b852526832129783cbc9c92f12e4fae4ada8e9221c8ba5c44cb997a7cabb3840d2426c9728e92690818bae6a22ac24e932f3ccbe21697b1c79bddf31f)
(k 7 13 0x793e606af1094ba06d70976b85192e811666f8b84d92e6f7985193d44cded7558978918bd244bc245789a77be53a21c65a271d08540c97579034e49763cbcf349c7c08749c7d075782ae73136389d2cc97a6caf23e4eaadaf0b1591061070747d2f092268fce55e20e47c2d1f63ac427cde24cb14189122e834b89f3cd8e1df4712241c5c8fbcd9627c9b1bc859e68349c27e224350979a5daef7)))
(br 123
(k 7 11 0x10a793e489c5c3e4834292f334bc4bcac899134f843c4d174bd067985091b43526a995b1c938ff98899c5d0622eff48841c5c8da1a41bfe562570d79b2c8b90d95a0e45c9f89aec4f88aa22631dea3077a1e228397913435e6d7)
(br 138
(k 6 10 0x49c2627d838ff86ac422eb329ccb7f9ae122af22ed777cf44c60e24cd777cbc4f95e27c8e9aeab7789f31caf35e5f13)
(k 7 11 0x206af24e81a26d70af3bc41b5c41c5cab89927236ef3fc2451254c5e7aa720e89a568eab244d179c9672237f256a715617c9cabd071310649956ef63857c5c57c1c4ce2eef083b38892a67aff65ac40b17f88331cd797c444795120e5e2c597179582f4cba8c5e1a2a52f8389f1ae31e5e4fa7626bb)))))))
(br 85
(br 145
(br 119
(k 7 10 0x83a1b1d3d1060af299d463a0e8ec527a9b98e4443e91e62abcae15e7d15ec515e63a868e226a153c543c8aaa64ea1ea99418f518a48cb6729884492e2c5163bd0c5192e7d1821e5628f88b3c31e6214c7b12e57a7c448f231d531d8882bcfca314e9125cc712a1f48f13e7b58abe731f)
(br 143
(k 7 11 0x9c89d3145cac53612ac52ec172791d672b147850d2abb1394ab1489a74eeaf14733a722a4af27c2ba44974d9171622ed2a24572670e25c92a974789f44c59d59aba54eecf039d0c5307b3aa6d2a1de26c70bb0679cb1c9127463c252a31d62a7)
(k 6 10 0xb153b1c5d87529e8e49deacf18a63883041c3642849099cbd59f3713e2ed5e51c9f04ea0e8eaf638770ea3183495ec7419392733715f473bd0c4e4fa672224b431672af2fa8d9f13)))
(br 155
(br 107
(k 7 12 0x1150cf51c5d0b079b14cf8d8870895ca8e3e31c8785d64146ef8b84e98e5324c3790eb310e33972a38fd2c8a91f2be163cca351e2e3ce361531f599171671f5ccf433e3647de609d246968a9525d15f398bc84998de24cb90a1448b343926a91669d11762a8c6293a49b1e3e106a324cb96788b20c54a7422cba37b144d50637b3c42d151fa4d5f13)
(br 121
(k 4 6 0x225824ec7c22f0d44d8a29c195579fc4e16c7)
(br 142
(k 7 11 0x10747c45462aa4ba47c25513548acc7d133cb1672af1094e5592e8ef49857c4e8e44c58bbcaf8a8932cc22caf9cc4e164e495166b144e3ec729290ab29c8acb14b17788f1dcb3ab2952c42451ea38f83cd64a90c12a692890792455e96ce626cf)
(k 7 10 0x22a8589ac5c8d8838588f20ca38bd559e911078188943626488a13148943506226af85d1c8a83cb3c918f857b3e26077a3ab2af091898af20c91acb3c10e57d663e23f092be2647c55e3e57c4ccec785857954ef2262bc972463e4b5de6f15e2bcce51d1e2f39))))
(br 150
(br 119
(k 6 9 0x47444c5c44d3e45d2245d1e12e9f22e918f9aecf272095399129c92c226b29cc7c9091f51d1e3ac5)
(br 143
(br 124
(k 5 8 0x4f44fd649a84eb5cde49a1c2849d2246bd6cbe35d72a30bb578184eebb6790b25dae95)
(k 7 11 0x28f4b25cd703b91eb9a8aec2ec4b99c8f28d733911e26c8f6793a4d512910a12c49563851e06af0c347b3d220952e6a28f172770c7a397d7631c73286a5aaf1317a5d98e931124eacdaf0b27225c9d13ab313951b15aef30b59dccfa488f35c13b493c93235d125f5187158835cc744cc4194c54c92235cc744ce6260ba2753e33c9d314e625d13491624493f394252b1d))
(k 7 9 0xcf49c45c58c2d8eb30af8b817de65dc2d8e2ce7749d1767c4c33e368590b18a67977177a8518a34cb145cb3e1a12749b150b2ec448915c976cf89b5c5898a30c57d1d7609fa4eb62c495a3b163a2be1707)))
(br 119
(k 6 8 0xfb1d89b1e8eb11478b9392727922e24e26a90a98383cce457aa627478eb1415f1d899494f4af8b83cb5e4e35e3715)
(k 7 9 0x9c91d54849bcd8b132272718a59848962a78684f95f3d4cc6393e2ecc557d1e271722a8d93351c5d95e3ccf49e9470d8b8bd3148baec5393a9f050d1c9362cfc2a58a264915dabe26d70b1a383993f479091510ebb2c40ee579f577139a8c528e8ac4c5e95e52d13629e427d3231cbb448af54ac63b07)))))
(br 80
(br 145
(br 99
(k 7 9 0x10b09b4fc7c4d93ef71ee5053a4e58aaf039a666247e721a4254e641a664227cf389861ce52b3cdeea722224288cac4f9e71313e79cc6d222677a3e4b49d3215f133bc1f6268fa7c899de8f9967992c8f98e72b1)
(k 7 12 0x25c2763ea72c47b81471f3bb144fbddde146908d2255213dcea234a0a4275242698baa445e7a2731f7bbe43dd21609469953b0c8a8c5a3a16455ee29cf70757b9622154f214c853cf5133dc5393a3ac4434877b14a7274f64f87b1dec33ac85523dca2a2a2467aa727428b1595b15f207577bdc0eaf705f3aa5586a723e538631be2eb10ea778899d5ee23ca31bcc38bb1672af))
(br 155
(br 127
(k 6 9 0x484f70309b6298c4861a830fe4e94e7b96214f210378cf039cac49ca2af757b2c8a91f4acf39e88ec551f908272553aa5d62b3)
(br 73
(k 7 10 0x7b9debd079a3b1f53acc979e64fd4e42c53c4d824bd213dd135e88fbcc9e93189c2c4c6168acbd66d72267c9390a78fb5d1d3dc475479883ca667235d39a6c4e1635c9cc2c9c9f3152d21f672b10f7348f745682a997889b148ea5e1fc6f29e270b1622626954bdde6c7)
(br 121
(k 6 9 0x7f14d989132c63b1f0b38f84b9630d7bb2c988a322d4e11f2ea8c37a9d82116a75e897c2c4c51d379394f5031f59b5c8999641886a26836289cac40ff134bcdeb385858a2deec7)
(k 7 12 0x11f1aea3c545ea264558e28c455ee835783fc551f59cbc04b57a0c18a5d57a8c12d5ecba38c732c5799629d672b166d718e1555f39408ef2bc524f9434cb163395783fc548ac7d6681318314b15792115f1353a0c4e58aa3113538af58b2c538af1fc2aa3aa78a8d78faccdf172728e91d28ef910e226979d567395791326c8988197a3ab3638bd29cc70f6af10244d2f37acdaf0b))))
(br 87
(k 6 9 0xa4a227ca0c4c9f26f08ea058a58895a8f173e5117ba5c4e98a32d630308f9bd474447f7b88bcad1347d620df0b10237c5d8b39)
(k 7 10 0x51c931271f1de24c44d22f74faf427c79a5e3e21c9706f8ba44f37b823e2e79bdd62cb12f47c9693a2244d074aed22228bcac27cbf1323b1f9cb1c778ef3e53a6291f41c48bbdeec304e65e6f0ded78588727c27cf34b858ce58e8122e9793e1fc9d6b9bc6b92e42d2f63a4e3eb3))))
(br 145
(br 75
(br 143
(br 132
(k 6 10 0x2c451cdc314479d5862c58e07cd0ceec3136635da54589861acb1678633dc31a54a310ab15dae45d986588912ed462c58ea70c71bc9f1674e8eac34a91727d46cb)
(k 7 14 0x2c45e8bb33d72588aa32cb92c4f212acf12abb19eb9172b19688bae4afa54c37b8c51eeb9196618cb59d9e952c43c8358a631acecf3152a7b83aa6d623d57ce4548a912a58ce55e30cbb7b8c32bc4553eb90ef4fd14aaab31d0cf1d4b157ce4f3111965c8f7538a3254519544acb49d14e4f52d5c9514abdd764bcf7038aecc51d6aa2ec9d96a544e9e55ef9))
(br 119
(k 6 9 0x50e2a9eac49593ef70c6484a93e481ce4f6c50b92f62acb162c70b12e642888819eaaa8f2b18e8b92c52d172589435ebde72cf)
(k 7 11 0x53862abe6f171760eb099bbdc1a47923d625c87940c5e9732745d9617a62963099bb3c29dfe25b474f493d642d26920cf353c859e2bc4d82f642790bd90d55062e4bd106b179b3e6e18ef315ebb0a33c95217b215cb3d970d0bb9781e55f3d15e23d762bd8a9508f57ac62e3149ea9c58a5e11e53abe7abb7f8631fe831174251e2989f4251741abdef2b)))
(br 83
(k 7 10 0x12144c9ea3e89aa41e6994244c8b33951af4cb0f71ef094e81be3e91518f72649ec5ccf2565f0d64252a7b9d552c3256899431329f23dee27a2f5ef2b7f8478f679bdc1bc9e8ba8c7b8ce84a548ba2619d2a1ec6d2629ca64f37bdf63ebb0a93490b33d1f899434ac9da23310f661c7dee2ec3ac44cb07554c7d2ac7)
(br 93
(k 7 12 0x47c9d26c19d9644d064351318f1f4db3c7b87ba665607d4a9173cd72673dc255329b1de3e1331f0b3a3ef74ca6c77898b928c2762651d149565a7c7b8ff45d9607cd7e7b171ea84bde561dcaf9464f4a34ac5c4ab1c5cbde3e8f)
(k 6 9 0x47d3e9d08f3bd3a0e26b11f4453eef7bb0c7bb1c9da0619d098f8cb3bc84c7c419331313e339364346741a8d7a0ee4bcf32ba4477a268f865a268fcf5229f5c81de3e9f0b94fa3c4f87761b2d52cf))))
(br 88
(k 6 12 0x22f1f09397a2f0702e539445072b8b9692e60e13e849039ccbd170638bae63eaf12f8391e8fb1c8ba0e27d3913f173ce3eb308ba0e6e12b1d3cc4a9726b26e3ecf)
(br 93
(k 7 12 0x4bc888cf86c9c86bdc1bd9619e5cb2e1a1669f2bc8f95c5c4f84ce129513f218b8a8d244f9ee349732110e6193e49c265f0719e33d2a126b90b324d125cd2444a73030bd246924cecf099785f7982cca344973351229ca1281121246929c8c328cb3848cc25489348235664d1c53240ca306f4c902b330d73518b82257a4253b49112cb12f318c37b91751ae4619471867999f5981824692818ba55f31f)
(br 89
(k 6 9 0x4bc9c9031723a1131d13a5e9729f0bd44926d79793913a448894e5331d1724ea7e2e1214bea221d12990f27ca75e71f)
(br 87
(k 6 10 0x27cd72f13e4890623e1f288a15aeb949bdc4f909658cb8f8d77ba74172838690d6b84c922c326c81926b90cb61a563ecf20e8fa2e8e877a3f1d08340c5e7247d1d45e12c5)
(k 7 9 0x1ee6293f1f1ee45c3cd129f8fb2c8d88924e3e17c88bbc79a55ee62b5c4d8f96589b8f88fbe4c57791735c88bbc779961f31b4ac7d3ecf22e61897a4dae28c9327647cf94453ed723ec37b9174448308b9adde4451b6b8792546b8fa7d9eb9))))))))))))
(br 132
(br 100
(br 123
(br 101
(k 7 10 0x2745aa3c3e8c34eabc4bd298a84b9f44bab68a47d29a68c33cd2f9684bad41f51eb1097269173eabc4b95ead9a9c48f83ea449d5789d588933cc97bed1f569fc11e9d0fe4bab62a0fe930fe4787b3ba766a44d1f22659d178fd7c8fcde9aa9)
(br 107
(k 7 10 0x7f42d26b10f347ab411f3749aa4077269068797862c7e4644de6a312d26a8a91396d7e2223f4d9792d0b99698c4b6267aa3f4d91a7c4a53589a56445354f87113754a4e5e02c6869725a9138831d7d8a7b91896c4e16af)
(br 87
(k 7 11 0x20d0f2f1298594d9192341cdc18d8a0c649d752d3897225a1f4ad9a9c47a93a56aa4979fe8bb15072b1524b4ee186779b9720ad3168a94d741aea227e874d4b4e31f1214a69a3165a24cc356c49986712766194d97a0e6b0709f9188313a6b102359f45b4fa569c66a12345d0635d349aab55213b354b48325a6b858969ad0b45d8b13)
(br 99
(k 7 10 0x11f3ec4791325425e4d46a0d3abb10613541a7576b51f61ea7d1ea27e76fb4188f830cddea7d4b485a751eb11f6419138887f0d69f23e5a11543b0e3ead10e47893419111f69bcee6a44c9ba471fa689ba4c8f1373b90647a35eaa9)
(k 7 11 0x9544d3a6b21e146c58f9f62a6267722e41cfb979fe8312f838951c43bb163e9710f48e267d828ebf1f2228fbed0711757d1b1335a7c535524b58a28a9a9f48fd3458cb4e213e8d5c9072472b45d068f15221ea91063ba5c35a7e0e2a4548a33f88ba5f4b0e3230915cd7d3e6b1f22b4ea2a5071462474d549b6a24b58a778f8f512f43d0f1113e4a6a262c7df6c3)))))
(br 107
(br 98
(k 7 10 0x9d0de3cd2647d5a24e3aa90f254ac457e3e3d51f4383bc7c94cbd2656d1f25a7aa1e2e23c92a273f25a7acbde6a315a47d2a0e2b111d8fa552e23f1d5490f24c254ef1f4eaac0ea276534714658a271f9184e9ecb11d61622658947294989b28e2e25a791b4309f41e63aa914689a7556af)
(br 88
(br 133
(k 5 7 0x6f97881c763e9b0c7978ab8fa4c2748596a627aa3c418834783dc0d362ad26af)
(br 77
(k 6 10 0x48c81a7e97888d1d23aabec275064acc44b667191524bd2e1747d57831c5cf3ad92b2b1173ce062a5ea48c95a2b1757cdc4bd23a69518e95d8883dcdd471f)
(k 7 11 0x2468ba3c3e90a9f0faaf43c4794d47497a1f2d2471f4b857c7497a3eb3cb53e0854fad427c49cbe0e87a5c214faaf9a9c44a6a241d1f4f89d0f5a8a7c9ba8e2e799fc27c51a1c9397896a3c2165a9f13e4989755abe66474499474d126710855192eb98fc649189525e9328e9a2ae8aa0d3a24c2bc9338a3c40d11839f6832563aa9)))
(br 78
(k 7 11 0x11f2ca4fa4c4550e4f89f499258189b28c930f723226499469f8fab427e964ba2a25e438ee9b28e3e26ca31be06b51364a90b3b9261529524c548a94aa26778faac2ae3a20e2e91a1648c55c2e4a4dc830f7259086f20c8592535a4e5e1371f4654642c41aa626af)
(k 7 12 0x47c47d4717046aa5664855e16a56a6c4dacc254918faac23c9b56abceb0b12259972226915792f44c6d475520fe4f95e5487f51a27471522a55b2f8a8c715a5c93628d1a54d1c15b5f468b98c857d37ae9d5532f8f89492f79aa48faac1ae5255abe1693))))
(br 99
(br 88
(k 7 12 0x4b95649a5427cfa1cc7fa3e534abec47cfb3889f152933ec49c7d2a23e932bc9f899ac1b4d20ff99c1c57caeaa13aaf25e7fc468628679bfd2f25f130ff3489d57c1cd613b691133d53e41d3749984fa4fc9f3fdf68311f9b91625b2f3fd1f4b842cda3ecfc1f66f2f0e29bc7d26b31e63ce0e4ee2e0c3199784ecbaa94a87aa3eae9f45acb4e21671f4b4f50c648d0b3dabc194619da4e6e8f)
(br 93
(k 7 13 0x12938c7c5489b4e8599368d2764a41c4ebfd07210eeafa5a4b52b41c57d23a6a5b1f3886f137239284dad4a912dada75072f04d1ea5763f514f81946b1760e1ae3e7d95147a348391e7d8ab1ee3f1d548979dc9327cff216549371f4ea54a6a460d69d9684e9be7e21e3e26d3f13)
(br 78
(k 7 12 0x12b47c2be6e2a49b95857a0c35ca60e24a6b0ba9b2167f9de3f210974d89b48e4a1268f1dc9b9b88cc1c54ca413e43d0e22819261ad5f1541cbc8184dc7d563ec8f1434d8d67dc0c7711e930f643956619271f54a548f95a42d5e26c8cabd1f8189f106af54857a0c8f87557a6e2b13)
(k 7 10 0x4197457e3e9ba4aa52a441abe21e6ead0c3479375993608d5993725908ad2a4ab4a8af89c2c4665e22b2f95854a5521054ace528acbe6e2cc7d1532f152954560e4bd1526e96c2e261342a66f2f4851311d54a5426e7723d524dd2544d6a2329bcbd1359a363e93))))
(br 87
(br 131
(br 98
(k 6 10 0x11ead25a10eb330c939b843ab49d929478991c294979b65a0ee35c9435c4d3b650ad30d1e0ef3744c47c953a5d)
(br 84
(k 6 8 0xcb08f5d92620c8f58c7429aa8c5526ad12e50d03253133b91e1b42c8c29f4188326a9daaa27cffa59ad969d)
(k 7 11 0x184853eac43eaec2387720d3e56d969d2524b43e92fa1a457609f24e5a6b23c4996a429f4968b54b8ab18d1e25a834fd0d627103090a7d588854e8915d9678a87fa3c8aa4441a74a59768aa7e861624953b4b1264ec0c4756248aec1ac2ea3e9715a89fc5d86b10a9f0b5214979fe8b9b5069725e9da4c3087d21572a9a3d623fc7f98d3b19)))
(br 143
(br 56
(k 6 12 0x4baec4892ec524c9da52a6a5a568c53ba224a6b2870872989b81837a5c9f15a3165a8759848aec43b158609735ae5272f28aa68c596c4c4ec4d92f2345cc626ca62bb3b27d26b1)
(br 101
(k 5 6 0xc30a356a1c23d6223d3b1911e8b92ea90ff9b92e28e2e9b)
(br 137
(k 5 10 0x48c59cada2a5a59e9b5f45ca689356aa445e5b0b136c5)
(k 7 13 0x28c8e8a9a68c596acc51a6c28e3aa6957969dc24663588b15592621d862c49d42c7f076c5518b10f6378c68ba8d361267918a8722a62a8d6628c9d12f81a46598872458624546c53bcdc1dd3a27497ab6a212240ca34e9dcb3858b309d43a3c569234e9dd521d4ad1233b9469d4d88725e518ad43a3c9b14a5687b3fd234e91d275227762c94244d647966a1847ac4938c8488ab49cb61610b2d2b536b9))))
(k 7 11 0xb113a658c347966bb0c39b9670b043a5f250ab42d4661cdd1e28c0db5d2a4ad97a1d6689b14439624bd66658a2b150b9b84ed353b4dc629374ea1c6293b219284953abb09b4e87126cfa8eac49b92e4950ec595bfc5898a08f5898b3725e23e66cb8c8a926c47a5ebb11e97b141f5363150618d1eb19584d9f4968fabb136549679aa7456e6a96c2c2b52d9cb162717)))
(br 127
(k 7 12 0x10b10e4852ec50c547c8fab51d4bac497a1615259a5d8a25488a0c8f4eb0c2a53e4388f1fc2b53a878a89d4742751e43c5562cb27647c9523ab18b91109199e2e5354b83c7c48cb38bb2d3e12a3ed1f4d9f41074d839668892b818b38fa34a689b9290747cfb4a92b40d0625e9b65a750e18a4be068ecac88c1c4d8b13888d4a831d357259c7d2ebb)
(br 131
(br 93
(k 7 11 0x11d45d5f2ca5a9971f1864b5e70f11a4e88d0b3439c56a4d51965cbc2758613a9504fafac49faac418e24aa1e764a49dc949fcb5e659c4195679d2e2e20cb312596bcc42b0c5aa4e5e8f03baae8eaf94b9d95f4ec59abe9dcb42ce962cc6b4b91f7dd365e2be444cba5cd42cd61a5cb465d54999198fa2b4d23e7a997518b87d25e589c41acb39dc9430cee49a5459b2e3a9f)
(k 7 11 0x27c58aa497a3e47c25aad438a92b4b949cbe2a0e6716283698b2d4741cc9f47ce2ad58a5c2cd2e27d5212f3892d0ef1d4aa5d8a12a9f12642a3d3ac3025ab32b62b2f2771f4991f1fc35aa53a0ad3fa74a923254c7c488ad4e8fb54c553ecb))
(k 7 11 0xcb45411ea965ac413b19659113d53b4bc31966cb958f54b626bb057d1a8ad3446a332d25e519964ac757647451b2c21632b3588c3255130d654b2d3b1f0cb58847d1e59a1c1f597171f6898f532ea28f9dd7628c8f92b5da3c3897223e715891727696a3f371c58ab30b328cf35db2d2f0f)))))))
(br 125
(br 103
(br 123
(k 7 12 0x5288f32c83589371c56b351264e94a8d26689a6c9d996a94bc6287aa34ce20d490a9a49eb374784e90258cd4549dc9aaf425d8a25c794d8b946bd44d98b2d97c8c1624e97b2fa487b8995232c56a0c2f65f4927ea3c4e6b11)
(br 151
(br 75
(k 7 11 0x16b51126c50c388cd4a68b3a0cad96c645954726a6291a7ad9e462e4bd31435e33534995114ac5819acb6a56475522354d2324dcb5722226320c41b2d035682b4c7353157a791169184b693672cf230c55e845db65b533185256796c647ac8d0631606b1)
(br 107
(k 5 9 0x2229693d6a4d57a83019d7a831dd3a21d52bb149999371c6462c5069b11a568ad5c89d5d95293)
(k 7 11 0x2a4b51524f2269116a3893a35854b0cbd3cc742ee270f03c9c48d15ac54981e4e2930e2469ad3e1c4529522a4f25ad24549764dc4c4d49b316924d626833bd1c4457a5895a11a8523246ce5035a88d26aad5494740ca998c96a922b4e2c316a9320d768715248c48c4c969ea8308327af53621c8b0dc5c952569fc4f4987f1527721d8737)))
(br 137
(k 5 8 0x55c3c33997231364d67e16d3ca6d35a3c445589f2d4ad1769d9a98a47d370bb13d1a3cd1d36f9)
(br 88
(k 7 12 0x9aa220e29735ce6172389298fa5e067b11f4b8976bc6c458892ec48ece9bb5c3168e8fa6ead4b94c123b3c7d2e0e697a38918e747222716b88e98c8dc8e6e9b1236b895a0697152534e2c78f8977f89198e6e8f26ecb13588a46878c77f8c559d235ac629367ba39394cc65c8e6e83)
(k 7 10 0x9d27c8784999c8f8f9dc4d926274a961cdc24e3ad70c643d06658c55e91d5489b98c732065ea0c88b2d5a47d1910f9ac457297292389061fe88ab4a91064fad4f626eb54791f6592b12d56c7c234715a88d54ca454c46b287)))))
(br 123
(br 97
(k 6 8 0x13f153a1c3d1f27e25a7f9ba3e1528725e1f290bd888cb3d4bd153a1cb61f2f0bd4b8f512da188346d343baf53f23)
(k 7 14 0x519272f0de51c8c4552d26abd888f51d410ab1969eb4d11a1cd36bd91a7c21f2d4f9530eea320c17b11a985ec451f51a7c988bda4a3e939789d1ae47ac48d23e7a9d4bd05fd353882d4fa511d53749a686308da6a221f48d7a9aebe2548d26d7a9f91aec1cd1e41896a275312d41ced3e47c6f0a91f8de8f23e056c55075f88a7e46c70ad3f91f4389a9533943e5ecb))
(br 107
(k 7 12 0x4fe0e4dd134a5467f05c96a5ec544b48e9d4bd88ac68e9f10f5d98a3d49aaf49fa1f1124d624a62606f94a3a454bb9aaf49ba7e9326711af86f11158a7e8eab11e08f28d7689aae7e454214f52f68eb14fc8c5e8a1a332d3d4bd25a25d7a9b25a4fa8d6221ca3628bd17a888a32666396a1d762e4bd152519514652eb131444d7a4669a0f3492f63a96aed272f)
(br 99
(k 7 11 0x314444f932d7662c7c10e61aa44faae3e2a48faad8a2cf3f1294458627cab91c7c65bfd769503ba233f47d562ed1f4fc4c9f8b32b63e23e8f9189bd7d3f11d448e25693a1cd2b1f5584b667111534ce23070e689a471f4f8832b43996621d07110e621d671f246a18ad27c839db2dfeb1)
(br 127
(k 7 12 0xa697a9721c5e88795a9743b1447d51839074f841c350e4dca8c7c1d6924be76c515a4451f3a90d9d89aa92c55ed1d2eb113a2f5194f8f91667517a3aa552e8a8bd2558ac30a2aa53e438b115a58a1e2acb0ce1267511f4451d4bcea47ccba697a9f838498c70747c9aaf431a54a491fa689b4d41ad3a59b157b2f1365eac52e111a3cac8a90788ccc2ce8e4ce9b1f2228f8a3ab7112f66aa6cbd0ebb)
(br 131
(k 7 12 0xb123e8732cbb23e4a881c7ca9c3d62ab1118f8474c5a3c7d2ac32568e8754ad0f2b50e296b311a4e97a5a8c544a4d766588cc7c21d665297ac52ed872f054a4d0e5891f979031272f5d856aec8f89d5dcbd868f11f24cbd5d8a3aed2a276b332d624cd1f14956c659fcab58c56224cc3fa3eb31514bb0ca38cba888897a6b618752f52629a32e3b5131aee5e9f)
(k 6 9 0x2f65e1433994677a3aec88a3b1f0a3acc51e3a8cb0e3e0652f66b47588adcbc5188ec7cbd4a8f52f65ec3628c3083a191d26b114a54747041cb50e9484aa34c55ecbd7697)))))))
(br 135
(br 98
(br 85
(k 7 13 0x5987117a96a54836b8b353ac43d54e246a7a185198643506af14ebd3d66e25c2549d92af4f56b857947254ef1d83891b5c61a46a7147518aea56467728eb38fd2c4a63e51d662bcbd8390750ca1c8dae2531f3d44a93a46af54f21083578a9ca53548dae272f511a4eaf54f13)
(br 75
(k 7 9 0xb314e6b851962b38b9bc2bd064d5ae4bc8b8f597d1c1847f9bcd5668717617b2121c2af0d5eac566ff0a36b84291aa3538d725e295473712f5e8ff439624b497bd54b2b41b3c21443abc37af52a15e954785e94b371764e4872959f2b4183fa3e7926a87598bd2469aa528d28c8bbdc8f88d5ea554ec3)
(br 70
(k 7 10 0xad0831dd0e478899fe870f28f56aec10d5ecdd9e4787ac5c56b3daea31feb3186439238988f90ac37b88b30d22122f513521ac330af451d23369255148fa775d309a48f8c31864b868619fc619a66a116cf918599a49137a1546087388d2851fe7987f61851af4f3379394d53b43984919ea9d9e67fa4576a7)
(br 65
(br 103
(k 6 10 0xa506d9c88722695a5f4b226854e87bcdc439ef2b28f1348abc89856a450e58a9ca383de473f8989aa46b16b8af25e8bbd42ea1a9caf457547097355891737a166ea3)
(k 7 12 0x8705693b2d3fd0ebb1eec301de1a879d8bea1cf37a81bd46852757a13af52f586a70bd4e85ec2d235391751b5c3fcc628c9c9ee7f8f791a17731ee3ddfe85d7486a8645cbd9ba27473784ae73171767bcbc869eeff26e5743bcd6870b0b3928a350e1a89d1d0e13b2f17685a8e7910b9ba5430a1c9bbdd86af))
(k 6 9 0x23e8f09d438ad30d1ebb10e1ae89ce467aa5162968f61abc10eaf30d1e21daea318637847b0c9a856a8e8e8757843a3dfeb3)))))
(br 133
(br 107
(k 6 8 0xaf2eca1aac458bd5d84389d90d0d56532962ad19a988729c274ee45aae8673272979194c4f5a58f52be6e29caf21c5794ebd26a45aae868304eaacf22756217a2d51aa711a56aa50eb3)
(k 7 11 0x9d51abc7a90e13ac310a7a97aa36787d0753dd1616a9d11cf73bd0d5e8324a7aa3e61821caba1a8c3de868303aa2e6e8bb0d5e8f2ae2b68623c51abe3a106af137a585da34b5b388d1467bad686bd9291b4945e8c32f51b317a85313a5a9cc59d1ac323a59d1aa38fa9c0da5ec950e0de9d28c5496a8757816b7d4688d5ea1c3785aaf50e2fa871bd1aa32c54eb3))
(br 103
(br 107
(k 7 11 0x1ea972bca324694a5e4a5174bca348ea28d23a4b65f1915e8ba5e8e84b9471f2be4688aa4579564b85ec94e62ae4613ab105896a5ecdd2f6325f2341852e5220d3aaf898898b141a1446bd442abd4735)
(br 101
(k 7 12 0x1254343b8912963de569d15a2ed134e9e42ed3ab5b3830d0aaf28e6e0b1aa95a1627ba0cfb2b44c4f92f0d38844e97670794e9464bcdcff350794e898a75061473729d1613a569e45295aa34bc64448ee5683ba2e1a22d6a4c451c7c9d9ee51c352ea9)
(br 83
(k 6 10 0x4ad13162216270d1062b70d7994625d5e8fc640e651c356207386ac5130d255d0aa35aaa49497a618f330d0e2f626151869a448e3ec30552ce611646998a3e1846986af5468d)
(k 7 10 0x4f87b262234fb2f15252d4746bcd7628e8d55c4c1f5ea25c9da8e1a11cbd08e3ebd4518acdad574bc366a28c97277518c87b9ec43871589ef5726255d65544fb2f09d5d92f4fa3413ac357c66563d5190f57b87a97a7da293117a9b9ee7da584f8e27d434f50eebda3cd62683))))
(br 123
(br 70
(k 6 13 0x5a9ec60a8c25e25b5b545e70709f79c4cee4bdae48ca30b99dd0c2b49d96a0ef347943117438dea33cd4e48d1720e18e871114386cec29cd791a2ef541aec13f07418889eb314351f1fe88d0d4ec3)
(br 84
(k 6 10 0x9cc3535088cc53515e65c953a4d61a83186568bb1fe8bb2c3d50650d96c3869942764a50c8f32cc310e61996ad9a87f8839aaec8b9fecb869e435ccb9a91f35c252f3a8b2e1ab5)
(br 63
(k 6 9 0x25e7fd0d3eaf32c3ce6e444f543479cb686c308fa9d8665a5c0c68994641ce55e3cd96286cb47d8679)
(k 7 11 0x286830a541b0c3b91e89858d0c7d2262be3da1a7430c3506af15e25d6ad703d4e96a0ffa1a74c357b2c868ad27491a569713a1ec9f21d5a790634b996256ad5dad68a14ec309d88aec3093aaf928af1124eb0c51ee227e22bb9685887fd0d5ecb04ed0c30c35066587a9970d53b0c14c4e98e8607b4b90ead2750625630c9fa1a742bcf643ab4f2bb0850c641a5d5e29c8f25d9620e899dd115dad66a71))))
(br 93
(br 168
(br 70
(k 6 10 0x106b34ac50e1aa725f0725291c7c4190d20d25598871434352530c84434c234a8d4e48d2f6baf41475994f2179a2ef5)
(br 140
(k 5 6 0x197174bc65a3e9788f1969729e771d0b357996ff)
(br 90
(k 4 5 0xcb21a8f9967121a4763e23d96a9)
(k 7 11 0x19695cd44ae6af517b251230d0ba1c55a1d4ad1755212a589c53a25c27c5798d2e47d56950af35d06254a19e6919c52eb11ed545892a5689521a7aa4a2acc38fd74fe15a7115a7f48865a3e5e9eaa31ea65ac4aa41cad16251c344360e1470d6baad526508b91da1acc91a2ecb86843acccb9284e96647a1c38a5e5651d2305ea7cab3bc763e4ec599872f1ea65bce0e45d2f21a92c8dae79))))
(br 143
(k 6 8 0x1468f35c8998651a9c88a468eaa44368e9695d514a3c962230c3b9ae53aae3a29cafb5e474327719)
(k 7 10 0x4943d52e0f2774f890c352543d0c56e1a9289dc8457a4325a1a9c2f4ee23426a8d79bd54e287230ef2f57c4c2cc2acee4f9c65a4b5114bd1a4442ad5f1d548870eeab08759a5c898ab908ad43a9c898bd59a7e6b072568992f8389dc1d132bf2b2564b5ae277595560e459a8838d74e88586d54b512f6ba355329)))
(br 143
(k 7 10 0x28c9b89738854a354eb3196286712342c63b3b59a7c5483da9ca36b854a5d97230774e854965a1c8dae25ca712e50cfe25d1a54d1d66ab0874f85ea5a8e9e4a32552e32cb323246a3c3899623a91a22cb23d2a974e9234451d286af9fc4a946a946457e522a4a391a354ec3)
(k 7 11 0x476863ec1c9ac4c3f9530d28686a9c44c55c1c5e9077ad4417b1d0e25ccb496c34f54bd0cfe2227aa5ca754acc32cb34b8899fca9578bd6b89732c3e91e196479fca986abc09d2bce2ab9a952d7588439630d17a86889a4abd0855e9970d3291d27465c36aa7f18623a86ac48889528d96c3aa82c5970d5aaa461854a1c438dea35989521aa34ba354f29)))))))
(br 140
(br 103
(br 143
(k 7 11 0xa31461cc6b28e469f25e870b18ea5e4bcb1918758189db2d468f29a8e91d97a4c24681ac4a347926ab24220562205461d4bb2b5fe07956a8c2b54eb1918b2cac24cc33bd343c9032d978978c55495a7914a62a8c3fd234d86f3fcf648c38c0d1eb18ea5c4dcb9a68ff4385dd36421af3712345d5aa7518b3d365e8d)
(br 107
(k 6 9 0x588b128ea3232164984192f2310645c2d5f3702055f3511b2db589b2348fa6820546af40ea3171064b8771164b9e41de6a8d9684d54d22a9d40a0c20e46975789d09db2a5a8d25d272f)
(br 101
(k 6 10 0x5550d57a940daa38b88ba8e6eb10d68697645d46ad26e14658cc48f8ba74438a758a5e20c28cb14bea23aa3e2e146ad4348e9e68f9bad490a3a485e62b440a74a8a8caac862e1ac96a3a4ea3e5e97)
(br 137
(k 6 7 0x10653539859e737139498ee06b5dcb51a4b496d343598b4941cbc9ca0613aaf9a8ada34a5ab683968812b6832369b17)
(br 155
(k 7 12 0xb14bc868594d89347cac47a5e5188b26c25cd28f58c7421c931264b91aa3538a32ac9994691a5d3616a871e41a52eb113b34a8d1ead0a325ca9348b531d2628c468a35aa4d4e25d362a42e4f2973bbcc52c971625696a51886ac41f69a8ea1ab54b9a67623a8aa730b10d4bbce5a18e6094b4bd6af34988aa948aa744e69a8ea5e22a5db39f44e8978e88a9752356a72c529a9cc355e83)
(k 6 9 0x15a9ca3b0b23620c4bbce76ff04355e83589471724620c41b1c970a925e4258a9dfe23c47848d2e2bd3b5741ac62e04eb0d06af1064ba4e5f2b))))))
(br 143
(br 85
(k 6 8 0xd70ea276fa6f15aa518e4e4bb539ae2ecabb5e5b0b04693ad751831cbb53d352a1ae53d344ec539d52f0d58c8c4e94625c4bcdc4792324d2e7129d622769727caf31c4ea9d2b1d)
(br 75
(br 127
(k 6 8 0x126b90a756b1cc30ad9090d2b51d58acc56a3a4e61a46aec5d9455555a8682cceab14be3ac509d4f85389f24d3b4d12627c934e98b3b568b311d4ab0cea77)
(k 7 10 0x7728c58946930274a740d7c539d52ac32a256893176618d7499de9a4e4d71764f9af2127367968b328c4ecee9330c5992661d9c16a93a8ab32b8ecbc4bd6651859ac4bbb584aa344aa9c3c92a9d23a86a5ab1408cb28c51b0d4b1711a5691d4a88ea554e0bb4aa74a73b93714ea30758ea5421a756bac58b23))
(k 7 11 0x1629b1628f1ae3fd768713e498a715a5d9af0b3fd0e274bb18e5da4e5e7713e42d261774d24e5eb912321c4ec5d5e1768ec2d1748d4e1031713f236ba8c5d84dd0eb322e2cd0ebb7f89d20e4eacc12a8148e2e29b1741dfebb4f87faec535fe97d6c56cdc1267fa474d5da558e10f0b48d2f6b92148c51c5c519fe91c34b3a4221cc38b895277217f8bb918b3c8c59e471751d354e8d)))
(br 127
(br 133
(k 5 8 0x2ec5888d1069bab50eb310621e8626cb311da5a0e6eaf166c7242588b15a85dced1aa7)
(k 7 11 0x24cc2b123a951178694eb910d588a74aa5c4988f21d96b511e5993b8392b818b35792152d2f65a744794e31d074996781a34549374b8f2234d231c86abc4be3a975888eabcc71cc24d8e5455f0d18e11e53ced768d15a8e861d2ca8a76b186a5eb6c510e4fa726184e96a87659075d9370eb2312e418599970d4f85460f0d5d834a5d5b3b5885da74ad139498cb5dd365f15))
(br 107
(k 7 10 0x25e6f15f2325e9309d234ab918af8b91721caf24e5ebb0b12ae467982c53f2d11f0313e55abe2e2744749d4fabc21d7658cb42bc79a7d064752d4ba4e5f3315e53413b3543cb42474d4fabca896313f13a6a4e5f15040d6b59438758b881ad4c725b175885ad6424e2626c6f24d634d22623c9358aacb591f17578bb11a1dd3ab308d4285da34b196a6c274b1a6abc1949ad5de61dc2b6ae8da6a4e5f0b)
(br 131
(k 7 11 0x58a3c4e841a9d5aaf06b57858a0d969f0af32d5b2f0c74789313a4bb2d3ef31354f88d4352d11e57cd62e10623d434bcb65e10d4fcec24e771d276a5c5c2bccb24e9a0ee5a9968112e5aa4e3b2fa8aec3ccde25e5e15986bcd1d15697c945da5442926a74792f2b51d57b1424caf32d5a27c934d57715)
(br 139
(k 7 12 0x4ed032bc57a9c4bd5f2b0de5351d2970d40b2c63856a7d9655d2b578c7086ce51d4ad1eaf5885793f1315e4793ecb5d861a1a8514b47b2c25d86af53ccc3792f4788f1bd4e4dd1329c9ba57510ad06141c74ba86d6d5ec50469bd664d9374795710a8f5385d92d0eb4d9cc4c536728ecdd5f0b)
(k 7 11 0x1e6a72161e6c509d79c2eb22772323b0b2664b616f358a3c8e91385abc2ac9daed339191308f58c74ad2ee173f2263cd9632d622c4ad13711ab349bce162b52d47424d06f36284a95a4ea767722695a4c59a2685cb425c87568774ad3acb5d88f15e9f1023ea56932565d95a8725ca6a0e2b2f)))))))
(br 90
(br 155
(br 103
(br 84
(k 6 9 0x97a4d1310d79886bcd6247c9389879a3a6951a9c3b8a342886bcd1d2b5268f09728e3ed70499d423dee89bce1a2c4a38e8971133ba4d5acb)
(k 7 11 0x49a5a42a3c24c8f1e8913cd0a24443ab62acb1ee3dd2f9184f2149779a26831222252e25c8aa8d0ad712e428d744c1af2f9192f89a0d5e164979f48f25c7bc3479c4d967116746c6bc7d4647e5e7ba2623e47e4b4b1ee35d4697a8879a3ca744c29d7ad71ee898a728c9e4a50a839aa34899e635d1644d5644c89a9c45c8b6babd062b48f20d470b))
(br 123
(k 7 12 0x7709da18fa86a168317a3aa6c438f64da16ad1133d90625e833185ec8cff4bd372b10e3d8c649a162467b21c934d8770f71f12f51cf392a9a86a4d52c70ad4ae5e10649ab52b7f87fc35e6cb136419462bc5ea6c15e8fa6e2a7b918459372d2f441abe162f44bcb5e6d7)
(br 88
(k 7 11 0x9b23c47a3e7fa9c54c20e8e23c8b25e3b4338a1647c7d20c5151d435557f9d536af0833cce223e1632c3d926a720c8ea3d52c711e539e62be1642c5792d062f49d23e9723d561155ea5a81da41ec6f18d5e81d4d36215032bc8ba4654c7d46d7)
(br 83
(k 6 7 0x9d8b385c7c9f95e455fe42e3f4b1ae216672b4d78fa8c42cde26c1edaf0b57891d0d5f2aeb3c2e3f13)
(br 78
(k 6 11 0x35c89abc9723e24aaf31cd785c0c47d173fd0b579ae35d0e13643b1c38a161e536af0de43b5e5e15f9594d1676da3abc85b5e2635d4715)
(k 7 11 0x21c47d2f4db5c152b326e5e47d1589b1ca588326e5e45626af042d153a9068732dfe12d42d1f43cbc858878fc4d8e17b2f42c3c88d4395151c7dae8915222a870878ab2dfe1fe89a5e9b0b38fa270b5782363e4e4f385cbc2db474d9525342cc77a6ce4f385c4d8e93))))))
(br 165
(br 103
(br 137
(k 5 8 0x3e4f32720d6f7798889c68e0f679af4716bcd43ce9a4555aa91e623e7b3cdaf0b)
(k 7 11 0x42c3dd9624615e7197cd4a942daf2522eb387d15e43d9d9645c9710a9289d65bdd1e12f41c4455d2f41abc3e8f74788f97b2ce20539350a20ca75e927352ce5391e6bc951a1e6a720624e4a8f14e4bb2d532b17228d4e59e4a1ae4b54d35ae4a7af83aa4a8aab4928da45d2356abf4d0971c692658a353a4b1d549031cc53a8e171f))
(br 107
(k 7 14 0x12f24af3176535254b5ee8fc8c4393e176b9968f73b89f0f7919ec2a70744d62ab57cd447c9f9786f4ad1f8b84ad2557d1c3bbdc53a4a3bc7c3b9bc435628faac7b9629f91a6c4350a818871469f0eeab8faa49289f998bd5392325b1725a92cbd7624b2f1069f13ef37b92f0a3a8c5c2ad725386f2ac9f92c8e3e8d04d96725978750f64d4ee9d09126cea25e7754d034ec955e0f69b2ac55ae481a363f0b)
(br 87
(k 7 10 0x12b44cb13fc95bdc8394789856a1d4e13e8991141c1d6241d134adee2471f162ff0ff95bde86710b19584e5631306358cae2e51c24d732b7b89f4bc3abfc8e8a7568a71d4935c9475f14e5c94659d463e9b08b94f3924b4714653c744987143ab63f0b)
(br 101
(k 6 8 0x6f22e88c7c54c1c8fa2e24a7754c47cae5e10d47ae5e6f723e47c9acadee41cbb256f72871f4388ea1ab123e95bdd4eff)
(br 89
(k 5 7 0x4fcad1308ba34a906fa6a3b0b53c7c978714f88727c93a8897aa62a23455aa63f07)
(k 7 10 0x25e292854451f2b0f34fc4c46952a890b22e85a228710e85a8d4f1f047cbe863cc79a7e2614e9f10a49a3d2f95897a47512474357e3ef7053af447c465609347ae4a78fbfc4be2212e4793f1113e979de6a22f1f12f2f22e2ad1788a3c899e69787d1ac7188a7c20d0eff4688714e92a9b1f11e4fae42e9267715a8ec455307))))))
(br 145
(br 137
(k 7 12 0x136f725227d3f7b8a2aed398fa9c2729b8f81167b27ce23192b18c6f27d37157babc1de5e4f885ce55e27e3ec70ee4fd4e22f39b388facf3f8584b6ce831dca7468a71967754b3c7b8a36788faac4eabc9fa9c20e2a9f13e4555f35388af19ea72ae161d46794d53ce419f3f41aed1a19ea719e771bc41a7d52d7)
(br 123
(k 7 11 0x9bb3abc5389b4f896d34f347aec429579a846b3e5a23c388c64fd0c59d5e5e93e9b25e67a7ebb0cf3baa64ad7047aecd733e5a2346b99f2d4286ba6c6ba9d7a1298aa5a5b48525e6a7112d4b86bd1d6707b218c7578aa6d5f2b0ad4d856aa42b5529b6388d152a314e0de4fc56922a64a9b6b8a6aa49b0b929c713592d4dd7d771f)
(br 151
(k 6 9 0x176c719ecb065aed8e0bd40d1a831112d88d429968f67cac518ee12ecf3583a962af24ac74d867a5d971f1722c53541825d9e5eaee560714dd263e09f33d061d5371511f468ea20d9e5eaee4ad7)
(k 7 11 0x20d9e2eccf29e1a11acf92b5c92996495ae35d3f27f0d538494d665b3c8591aa7b3c7c45d9631cff11e2a54ecf958a3a6c137475799e7129c33ecf311524d857b3d7f388a92f4af53c35ae35c8f08ec442ba8dae9b1ae678972b2d7bf9c44db2c6b827e922aeab1d8887342d9e51a9e3eb1))))
(br 133
(k 6 8 0x176f71ee4be4ad7037cbd8e22f395789fcc567678a9b3c274df2f6bc4c2b6064e50310e49aec89aad8e1ac81a3d9e26cab1564da06599bdaf1f)
(br 77
(k 6 9 0x2272f25ed721a958bb89c5c25e5e4a431ece31cd7a4cbc819628994717146f9afc7c2871f9791f4ad138b8d724a89aede6f7)
(k 7 11 0x2ec35d0e4fa3e25d3a21c9f5dcbc13e55abe0e4458e51d116bac4978831af114f84faede6f706b9964ed1f1733c5799ef7959152ec3591e27dae55622b1057d2e5da1d0679bde0e4cc35e5f151e66bbdc9793ebb21ab38856bb3e273512f44d8e40dae226c709797c1c8b837c4d2597b5d7612f639af5f8f83cd2ed7256898f31072f0d69fa190747d13afaedee1ef2b25e5cc7c273679ac4d9e8d))))))
(br 85
(br 155
(br 103
(k 6 9 0x47c91b5c85a0c106af3d6461468923e3eb112e5188330ca3858c32c46ba8e3f4b1ae518d78d9298f8f591c84628ea0c74dc7c931dd5a434a91470b14e41b16722448d4b49312249abdaf13)
(br 87
(br 107
(k 6 10 0x25441c4c44e169313644d8e9d1353893622e91a0d5220c8f24e16b111f46d2352d2a23c8324d6246d239089522a9d51895252b5a729322e26c5)
(k 7 10 0x23ca5a429b2468ba16831522a42f58a952269d3b863a7458913436d2434f2754d90b2469d2068a91c919f491a2ec518a45d0758c35074714d85a8e4362e106c518a4d8ef1fac89b21aa903a9de3e4555d3ec2c41b1627390b186921454b1186c58384e92662a54a32c63f1d))
(k 7 11 0xf512a5898221c7f234b34e89522f2148c7c4b8fe22b4b2c51f070b1246c542cde1063d54eb13f82554e6116653a342b50e778f86f20640d8a4a61a7f09194c7e423cc4b6173f0779195d859235695904f46d768f1f89b1c22a54c4cde3151e10b49ae459a743091346926c718e59a469712e4392624d8e21c8924d6624d7246aa41a49362a8e3ed7)))
(br 150
(br 143
(k 6 8 0x2265ca6c389138ba46c50915795b55d8e52d576bc2c35d8a1dccf14790b1c3098a4e966d785c944b8716b84994b0b126ac9c50e1dcd72e5462bca189385b5d2af9)
(k 7 10 0x859771333c27caf26262b3e271728e858a38bb2c4c5a5c35318b8af122cf13548d8b3f89b5c1fc88a529d2ec9d89f2be8e57d3f13e4795e7188ac6861ae1ae9594a7428eafa58d72cd2eb115550e76bb10d35cb315a8f58a27159a8d74fc7f24a4aa3c389474aabd8b07))
(br 143
(k 7 13 0x9712e8f1126293a7718a38862a364a5cb5c31cda1dd3a35cc711eaf0c2549dc7a15e63c2ca93284e98a7731c7ca4ad73c8d724ac74682ba633b8a6274c54dabc38936628bb46a9c2a5723154339b5e969522e3b84ab15aea30952e55e25caf4784b9c4b90a92bc4d9ceaa956b844b1d4eb1053a44ca19cc71dc53672d73c8c729c92b5d1b13)
(k 6 11 0x13e578af638315063bd1d9f130bd588bd9094b2ba2bccf3ad1dea17f5ccea9fc84a317a20d5eb1868af33c578795ecfe4a27ca3abc338af51b3e26d7))))
(br 145
(br 70
(br 107
(k 7 11 0x1eead0b967a5c62a6c24abd2e51367892b04a6a5ab9256a189d928854daf5ee9f09d1ee8525d8a1ac4fbdc21a6f8f99e975e98ea723e07cd0dee89d7cde3dd1e2748f6792b0de9b1366313a8397aec8f9036786315c89a4acf5d831c7c8f26e7a90392b3d8aa3)
(br 103
(k 7 10 0x518a341cec538a720d46bd0b94d94e2f546f509719c2f54ef3908c52f50312ef59782e65a4957a2e5ea9b15a25aad25e9d5da0def2b13e4b93623c4b9ac9ba4a1dc632a2975ca6e5e2b42b8cf2515aa751c7c20d3e538639392ecef2f18a4e9821d50a5dbcd3629c571766714e29cf7b3c954713)
(br 99
(k 6 10 0x2b4bb096bcdee8f2423cdeea7085a3e073718a1fe97a0c8f5d89b25a8f7b91153cac4fc4c4a892bdc628a927d769547862ab4bb4d8c359c50c5dd154d3d986f744d4f1f)
(k 7 12 0x8583aa5e3eff057d1759cd69f8fbdc7b8a914d4893e534a6aa55af728e3ea70afa563e47e2612f1f7f92b13662c7cafa3e3b94347d369f2ce27dea8f87aa0e568f7b8a191e3cd43af89dc94f562bdcff2721471711e338f69cd9e9aa2a661bc7b62c7d4ebb))))
(br 143
(br 98
(k 6 10 0x1ec634e9e4a31360f29b225aeb115e6194630ca33b8cf4d87b6bcdc4b5ee19ed7589c42f4de1dcf61ae7b5888524546a707b18d762f49d8eb558e8d759e5a95)
(k 7 11 0x1d5864b4635da541ed5a18d767918618d76f72ba96ac45698e5d8a72ed7228c4a972a1cb57a5552d588b928c2b4ea790f21ccb996ac55167a6c4f8f609f449ee5899479146588f2cfa889f33c2c58e7b28c51b2e760eec708ea54eec332ceaa9))
(br 107
(k 7 13 0x17af757c0f295a1a9bc858a06d0ea3caf58b4758831d25370c72b7babc2c65ef317235835af58a17ac50b4a6d7a3ad1d620c55ec841d58a3157ab15382f6572f5d92d17658bd495abc18c4dcbe56bd7b9bc8a947589ee9f17a9a8b1628b10b14daf43ab166218a5e92f3cc7158a6e562a4a32feb9ada3ceceb186831906c51364188362ac41e4b1628853dcb14daf66ecf)
(k 7 11 0xb129cbb3146298617a7527cc32ee86f712f4d8bd5b53509b3a8b14bd06c59bb3c5883793ea32c62e7f83c8bd315460f29b58cdd9f0d14e2c4c50eabb97862a5423d5eb18b8a725ebb7f8c50f3a38b9314bd3d65e6b1524d83acbd8a315ea790534b5360c641d5c2f5067acbd8ab16787fa0c5ea6cc50c55e87b27c3db15062ce6b08bcb506c523cc6af18a4bcf34d87d4d44bd62c541b3def2b))))
(br 98
(k 6 9 0x94b5cf72760af4ac75870718694c7c16226eb13cc763ecf0b32b62ce6e931762263ac383921574598872f4cfbed245e99f678fcbc2eca32ccde5290d0a367a5f370c320d9f2b15b61c1e6b17)
(br 154
(k 7 10 0xb16bbdc9bc5c4dccb8bc3423d152ec5991eb18b8870634191eb1678cf7bcac24cf323d766186b35cb30b13de1a2ecd66bd7d3e1169da4c4e9eec30b124cbb3de768b98d5e0872f5664cdaeb12cebb1e66bbdc35eb6a1c565f07)
(k 7 13 0x2c55f174bc9790d8b9173ce56cf12906330ca35dc5c2e576f91768f8f83591e9daee0e2f497aec97ae5ae18e81c7c6591f5dc5cf321a978a3ac6560e71d4a499946f98fb3d375f1ae176c322a16367486229f3cc1669fb3859987152f53a35c88a8eb3588438c6814ed772f8384fbcc83c441e66ba2e427acbdee4bc4eb0c6b859cbd3e61be63f43))))))))))
(br 124
(br 138
(br 123
(br 100
(k 6 9 0x4faec4b91ecb15a274c624697a0d8aaf0a36298e315761fc5795a710feb935851926ad2e5ae1873550d971f18e42d5e35d3f13)
(br 90
(k 7 11 0xbb1962eccb8f8af32e2606154cfaaf11e2bcfacf95cd448d0f18f374794e51ccf89c2c227474895a2e5134f89348e5622691ab4919069b89f89d1d8e1272f3fd9613f4344d2b4343192691a6b1f5da6c31887a6ea34392312335a8d3e2a72d4dd2610e49d1d8e2a628cb1a0e5e8726e9365895a5e832969584895b53a48b924469a1cb4518a4a44a48daad4990b2c69341cdd9eef)
(br 80
(k 7 10 0x13710eef067cdd3624c9bb3ddead24644e167793727ccf56b1c9b89189824526245473777897149679fe9113743d4628c9348bbd9612691bbc9d13627c9b137a4a4dde916baf429e1649d232472527228c91a0c7c33d5a4f89f919394b61f4308e6586133d073777b0c26d9e35cc62b4d751857cbc31cec9795acf418836184ea0cad0c6d7918a3095a0d0e25e8331abccf30e1ec5)
(br 135
(k 7 10 0x30d8aa712362a86d732c5e85357996ef04fb3d72286ef6183490a62cad760fe67ab5963153544c2b59e21c4eb3d8b2b0afc8e7a95a6eef57a0c3bccb5191327c62a3e89a75761ae41b3c435066b91ebb0a1da5dec312ecb5691f19689cd50b1ae4191ec523e15b3918b35b6969274c5146bd9ebbd5e79)
(k 6 10 0xaf33c2e59e8f0cfa18cf65c3461c7c2e59e57bbc678bda1b5c9785ea6c97b155e31429c7134972bb30e3e1edde2e4629ec9f09f2867b77af5af23)))))
(br 137
(br 87
(k 7 13 0x94d5d4d21d233bccf4bc1ae41b159e1ae6f33e161af0b33c6bcbe3213ac70c6c591a840c59cc8e3e4e5de19e4891649cdca5a46ef6baac8fa6e2bf1f4bd3633d2f8c947272a3cbe162ac9f2a651a1c439274777ad449a5e13b3515643b163e25f191570b0f631956c56bb24779355589bca5392a64fa733567862ce64621ccf19f1919e43b165f0f)
(br 103
(k 6 9 0xad2e4a11f655942910a3568a35e8bd0cb9aa8ead5d8ab24d6a790c79b89155855b1df627c49e322926331e6e935ac6c2f61e2f4a1aedf65582a8a348af542106a114e41a4455946499f56a9d)
(k 7 10 0x9791f2f68e9d17a4eaeccb16a55a461569d87a9cef14648849aac55a8c55aecf217a9f25ea32beab458c5142b31f61ec8787aecbd23e4f9232f5deab4eb5c8fa5e284fb27c15aa12d68eef15a65cbd162d4c91f69f2ae361475aa4c49a7c4bcde4993e5d0c92d68e2d4c997a1d3ac7)))
(br 81
(br 119
(k 7 12 0x85156a11f6931561ed0a49ae450850d144190a499f4569a56acf0a51e67a4892d0fe79568fb4283cc9d374990f2444392621d3a4b53767ab542c30fa275561f4f229d42244ad0832466ea10fab567af44f90e21ec33f84bcbc488871b55b37498914dc3c9222866e8cab44188756ad59ecb1454e8876291742d234187b21c87a469bb0d4213943cdc4e8ff1713ad7558ab27c2966e8fa1ca724d6aaf)
(br 107
(k 6 8 0x7f50a1c9f122494f24993abb14a5587f5788cabd3a45c9d24d5ac90f64f91f2ecaf558fb324ab49ae42855e678c921456a850e2b4af246a1559033ed2623eab23e97a4c185561b48364abd4ac5)
(br 103
(k 6 8 0x1372520c87a9c4365a87841c3e32cb18a65922284a726c3c8fecb5691942c5461a62c5d073705a8f2ad349194dc87b2cfa2ad2726d231f)
(k 7 10 0x13747c3f98a51d175dbec9b86f4362eb30fecb0bd598bd2925ec5df62ecb324c5caf63e4648687d8f9fd1765a7c48d198f88b47c859871987a9c53859cde16272c948d8a4dc50b14a78687f26ec50832ce6e2b659907376294f19878ab172c916a2751764a6c6596a2b49d649573517221c59cdd3a53c644395615a69508a564b163eaf))))
(br 151
(br 140
(k 7 10 0x21c4ea7c87a5c4bb2c5c8935ab3c4d8d66590627592c70c94d90627c938f8cf23e939599647c3ab252b08785c3d66af16a4e8b532d5a214ad2d49d358af33c56a1c9f2da2b596973caec48c9327d5e5989f33c4eacd4209f358c6af52867a5c93274919e55a25c9327d72d7)
(br 119
(k 6 7 0xd709f659aebd0fe4459e49a46ad18e658cf1264e54148b2d7aa108343939498bd21c9ba4d9626e8b25a8324d9eb5)
(br 143
(k 6 9 0xbb2bc5d97a79091295961269116658cc649d45732d0b331c67d7d3624d8aa117267848d0492c44b94dad42bcfe2bc9d27d765454d44452cf4b94d89aabc529735f315662a262a1d26c9)
(k 7 10 0x9bb3c56b1c2ce1662abc85885abc368913ab1d36b513e6395e27c8598aaf1065985d4db1ed2c90915e98a5990b3155e18aaf09b57a7592d701bd665b58a4faee1e2ec9b14264a46c55790f28459926c96b865935315070f2d59f2b))))
(br 158
(br 60
(br 72
(k 6 9 0x419decf09721d9ecb106498fb3bd8665861bbccb1ded74faf47799247cef61aac196fb7f865bed9e28e91ab5ae24cbd32d3ebb21a4793643c9b95864a6e3e26c8bc2dae43c879fccf6583ec3ddeaf)
(br 87
(k 6 13 0x6ba849bab4b0c8d0f2322764644523879f4314cf2e8fa232ff35cef0ef96c5c64cac3f99f371666b99633d2e176870ae3fb0d1e4fc3c659de6bc8d5a4ad234edb443e5643e322f5df45)
(k 7 10 0x24cfa62acc3f820e1eb335d8a2addebd21e7f891b15ae6584ad114d6dacb67ab4558ff13f0f5986baac4f829bbd56c31fe6b91749d0f0fba4c7d3eb33ea741f69f5e8445f6ff1f6cf1061c51f0f4e88f25c4acfb21e7db2d9e3eccb7f88f6bdb55abb)))
(br 67
(k 7 11 0xa1142bd2942acc95290b0bac550abc4b8af64843e32af50a145d8fb17652b5cef4b8bb2570f14b2d1763bd5f194191f1f68fc3c87a3ed712da1bbd560cf6195e5523e7d5087faecaf295929d0cb1872715e6bc2d4213abb2bd9291)
(k 7 12 0xef35c2457a33d5a13a9f5dbec4f89153893af4a73ed9e3fd1f45d5ea11470de4fc8dae15a5c9765ec8e3e09f579275ec8dde196599bc65a7e2e3bcbb2cdfe4b41565a9167a5c5c94a18d2219c2ce3e977f89d27c95a3eaf8b8b31238f88f8babdaec9)))
(br 60
(br 107
(k 6 10 0x28464a46ad0ef559664dcef5e89f246ab24ccf579f419291a5ccf5689d599762cd2324ccf57db45792324c49c9cfb33d7a43c55c9ccf3ed7691)
(br 119
(k 6 8 0x418a2bed3ebd2d427d7a10e4f922bd4eb0c27d234b867a5d5a5ab2c2ad0f3f83eb0d3a1870f2ac47c8d8aaf)
(k 7 11 0x106bb26e444a1b6acc61b2c959f626e3e65847ce2b320c5db2e1e9f1f64dd1e1495b51f3391f24d1efb5d847ad48faed96ff062d9e4a8790d4659611ec50cb1868f5dc3e5642cc518a3f8b385c3c20c6324e1aff9b8c54463eaf08ba0c8f958389ac9b8f8bd12d2076d5697a830ad5d89f5e9c5f6062a5d7a5796a830c356a3e6e5b44de869abed1f0ff56c6596cf)))
(br 78
(k 7 10 0x1fe6793647cdc8790f57887a0d9f2b24a24eb518ac9479371f0ff5d8ff47c61cdc83638a1891baa0d9efb142818fa4891f52b5c2bd0630d422bd6a2f4af2ac61a84f630c41abcb5478c326a52a22ab2d686ef)
(k 7 12 0xc32cc6199f4332c558ef618a132596910f665aeca18c9639763252233d6a2b4a5464c965d44559665697a33cef658ad638ad5d877af450ab52211965bfccf1fe9b3bd6a6715f639ae49e3e25cc72d4619967f778bd09325cfb48ab493ad59f2d03fd266299f3741885cdd1f050c2cc530d5d661ff1942c1070d2b54264b151e465961fc50b15deaf))))))))
(br 90
(br 123
(br 134
(k 7 11 0x2be97292563094d504ea2bc4ba4f3711e4d50b57d2e53690ff658cf44830b2ebe3fcf34d879cde162ee4e33ccb26d2742e535d2862825eaecaf95841b3c8dabe6e26c4dd26c70f35caee3e1e647d763fc8fa5a1e184679e6979ba34798a0c7d769b65d4441936859433cc79a158e2568f21695897a1a0d9e1e71f1e685a3ca1a0c3ce7e3ce3e9b5d8bb26e47d0e2b59e8d26d972d)
(br 146
(k 6 10 0x1131e70b1e64195e1e70b9ba5a612228f91e7791713677d1c85bcd8e22335106ef42d9e4d488a2eef42d5f4b1264dd4624d1f2709f33c4fc8e8632d2d49e2e13e7999f4b1364fc8e264b616bb)
(br 150
(k 6 8 0x2ed2726c33d0665841d0d770f1e632c9b8bc7c2693a5b4c26390f1131765810b494c50717083a1c459eef)
(k 7 11 0x33d1f4989ba3c4c89a16a8cc44c62e32e1e50d1109f5d99e57ccf65cc457a564c53e7984fcc5769b1314f99f27898cf45d0f0cfa18c733e631177d142bccb87865a4e8733c9195e67c2d0f778afc445197665c3e3e31caf42c930afafa7c2ecaf32e8e85a1ca4a3e15d52d5f37a3596f307d4988d9f55e1063ba7cafa58cb87b3e2735))))
(br 137
(br 103
(k 7 11 0xa3d2d194344893b3511a4fd278c93349d3f24e9fd2e4a46c5dcfd4b49e6a4dd334fd2786da44952915e65cd68e79824e8f357d89abce6e4a46595f3587d7477a16a68ad1ac7d9a93587855cd4ef7d90b15f0d9bce487a6e1f49d2f4a79385193e499f4878fa418ee53a76321464f9f495a7428e96bd7781f5466f0fa931470306753b2d1b45)
(k 7 12 0x9d166234ee4648d26c9d8baecef28e7788fcd499c6418666ef4e93526f3328f4b574434eb3985abc4655e49d3e2329312f51d26af9484ea1cab27c938f8a5d34ad24ac93cc4d91f1dc45a255621aa6c7c60cdd262ac4bcfa9357ce616274499571f08d559264dcfc4bcea9f5db1c3790b9f945266a2a729b4650b8b885cfc99a7e4e24649d3748e8e79d744366e91ce63e0cb94a3e8d87848e731f42ddea7))
(br 81
(br 103
(k 7 11 0x40d271e61e71929642a730b41cdc0af92d66162f469878f321aa1274ad1268d8ca9c4ba96464be52e4a1e72725c4b551aa9e6650be92a6f5747846c3c7995b1953c7c8790345c2b26f9bc3d1a08d8baecad11b0f8cb2c4f95a8d9398f8891069d8b92d2b45ece616ef)
(k 7 10 0xaf046c354f0f23277843bbd121193bcc281abd3a2b50f3cd4f1f1378fa1e14f371254e93953c7c4ebbd5f0b2328591f1f68fa7e2e2149d2e42b63e32e1a50c8ca86cb28621e8efb1731f96a5c46843a367e4ea9e1ebb))
(br 151
(br 103
(k 6 9 0x13afb43d2725a3eccb20e2e0c681906fb87a350b0f3b6a9a25cad43c4b95a4eaecf396c644591142d0612d7dc4526ef)
(k 7 11 0x1253bcaf1196391957ca44392e10343a6d8e234bd1932d59849606c72329aa4a96acd3a4d4a6a5b1912e63bbd271f0de41a1e20d0e4944d90659cdc4982bcdc4e49a5c9bd671f57849c7c4793625a4e95f4b59c9421d664d88712d47bcd273710a4d926ef63c2c4192725c4799646566445f64cd032ce3e877f859a671715b2e5670f27296c7d3e42c9692d599971908796885cb64a25a8765c7d8ebb))
(br 165
(br 60
(k 7 11 0x3fcef23277abc21ac74d9663bd561232d4e89f51c65bfd271f03cc939ba3c9ba4aa4c7c4d85355bbd8e24a2cc9386cdc24d671f3bd5f0b2567da3e87847a0c43b2dfe28665c6465c347fbec86893c94cb96c7d8ebb222445f62172d8f88f42c399071177877a744ecd43ce6e22f2b4dd06659df4d0af9597620cef4f95a79cb632cf)
(k 7 11 0x22e8f3fc45e32af3bc8b91757a1f2925a4b5964352d5985325a92c0caf4e865bfd271f060cdc50d1f3f3fc3a9222755b1f26639bbd8e13a4990d4187559cdc499671f106ef57c2c85865a3c79a7e2e217494948cb2e3e878889f68323ecb7faeca490b9287b50cee47d3725681a1725478a1c3d11465f62570f42c43cff7d90f3ce6f194184b5424dd2d5455b196588350c41a3c8cb2ddecf))
(k 7 12 0xfb5dc9cef2567da8679c3c49dde26f27868fb40c24e567794f278c84d65683232a726afb87b3c3996681893a390f1764994e8795f0d9d90d43c4f95a4ba4e5dc6492a330367843e6a4b632cf79c7c0ad3cd1f37638299e641cdd9e2b4bb2ad1920659cdc5db3c81966af1668ca9e3e2bcb329d198793343c47cb457a3e878579848996ce5df0b))))))
(br 96
(br 125
(k 7 10 0x23546d70a3778952cd3e6389b24c9f126a36ba74157136389b0f649a8daec524ea38f527b11151618a3a3cb496c7e2e23c954bdfe28c6f11197a4daebb1364344b54577c453e43446cb44366e20e2e9b5c8a3a2e9f09b2367a969194aa75764dd1722226e939cc4d56cf)
(br 85
(k 7 12 0xb318a67cdca6a1a1de5b1f0629231f57845e73371231f67cf4465114b59e628cf9ebbc42e6e93852cde2e4dc53b0e1e0bb3149347abc88862a349dacb1c36888b0d3aa78f8a1c3c50e1e9cc2dde8702961ec511741b3e6e31448b3c9f1de3e20c9d3148bb3ddea315e6791f27ec77990d878cf14e3baed3e27c3162eaf1238583ec7e522bd1f62b1c6294f0f26a9bb3c314a791bbe7313)
(br 80
(br 150
(k 6 10 0xaf1e6c707377b5c8f91f4650b6ba4c4398e2548728dae9d23e6b8c37782e93d362065d1af0b26d5e10f42d1741cdc8c91a4dc7c45d2245d06ef2ba45e8e77b5d46cf)
(br 140
(k 5 7 0xde33cfb4d2970d10f53855679af3d0d743c53a967a86dd462887a754e4ad0f27d9f45)
(br 135
(k 5 6 0x2f49d19e3bd1394d1430d4a19f13a388fc2e233d093ce59e0a39cb3d8b0d)
(k 7 10 0x1af3d052ce67b0b27b1728e31caf33e72a69473cc9333ebb130ff818c58b8f70f7aeb5c31cb333d1a5ece6172524e628a74891733cf7418f733de614e91129639ee67bceba2bcc718e931279ea9c57986f713d4a5e6227294f506cf15e3cc1bcaa8367b16730d04fbddde18a4ea8c9f6b8c5638ef13d3ac2c86b155e35c5ece4418c34ebbc86b154f23))))
(br 135
(br 65
(k 7 10 0x4dd5e2bdaf0b1662728757b144ac446969ccf41fcc59cc355ef7042cf50d9ca9c4f83e98a6ba549a8d796a455e4647ace489c0d4653b3c96857a1ca726af7959358991713acf30e324d49910ea728e1abb)
(k 7 11 0x3cc2333d79c4cee47aec3151623d861dc8f9ae9520661a3d76af0bd185ee35d9e13f1323c955d98aa3049d1927b1342a7c995d98ab30314cf34b5d460f389a7c51a3c51b5d7613ad7012d0f5b44cb95da7d668d))
(k 7 12 0x9d18a4ea8c15d9ec45ee9f08f26dee89b1c8f9fe1ef2b24a3dd731f0ee8fc4d3e13a6f6baec27d8e05b24d729f6786289f11f4fbcd26a511f49acc6794b4dd26a36b888a3e5512a4f8b343bfc1470324d1e274ee47d36cf24ab6a265cb5d7617642a9c53976af14ec705793f33428c524d0ba59174bd7623c8babc48d7649cfe06d70959aeafa5889b5c40c5d7612aaf28e06cf2162154e67bbd0719)))))
(br 78
(br 150
(br 123
(k 6 7 0xa1779aebd0c914242c3ddec323e4da16186a10c242b2424e369777abc43dae083a1c3e5626aa1c3e3ebb)
(br 93
(k 7 11 0x12f33c989eb0f22e3d61eb308f24f19678cf1869195e67a3e2e25c87286cf2cc4f9864689f4a90e8f87cac28efe9798e4bc97c6426cf24ac5d9e28f4311e51d35a1a54a3a8c13f6d2a9232f87bec4b95e9784c6a28cc5c49d470fad9311176495691a491742e4a33c87a7c8bb24ab2621edea974ac7c9183c946cf4be322ac979be2e286872548c91aa30871be868ccbe1e2347a9e420e1e8713155a5616d7)
(br 89
(k 4 6 0xbd1ae47e5e6b0ab27ca0bd63e7910f4f9aea3)
(br 97
(k 7 10 0x33c19ea18b842b3e1f3710342d8e2859e8ba1e8f1924a9463d4f215e63b24d71f0c726a93a329f8f90f1fd1967bec47ce69388511f274a8611928508f87a2f279e8ab8c947c5c41c444895a2ad930ba589f2b450a4e42c3d46ef)
(k 7 9 0x85aac959368f849946a177820e22ef26df613e55c5c55c3c43c91bbd570b6baf4778ab25e3e43c55c2dae2324be16d707985bbc2ae464952f8191724b0351c7d92af0ef47d5642cd73bc7ac7d5e23f171570b1259ba8650e3f034391f35c48ab65ec7)))))
(br 168
(br 140
(k 7 11 0x2548799e43d5ea318e6b9763ccbb679fe33c4c576ff4984a947318f94b1aea31ae67d66061874b23e972568fa5ebb15928e6e33e570357d3443cff598879af3b5d8ff498c512e5393ec3040a9e62bb2ce3e2ec5dbfc8f9f6cf16d5d86f59b5e062d74b23e87a5c599236ba3ebb23e878796bc0d5f3d)
(k 6 10 0x48c559e6c98fc2c2ee564dc21d7667cadea30cb30ee57a8c51a9c5599e64a563f0f14b8fa4687819ebd48a8a5b5eb1743df7290bd9185da5e51c5df617aa38788ba1ed723eab10f8faed9331))
(br 140
(k 7 11 0x7993eab21e7f9337788513d87a854ec313e7f879a9e1eb304a533a592f17959133fc8b9df336488527ca787abc14f0f3cd8a3bc43d42a761913055d064da552f2b57b3c48e2644cfb6787921ccf93821d4e8f0e6cf166538a74293d3ba7c91abe2e28c4acbe7da1c11d9e7909528d4e730ee4467a9f87847d6cad9f6950939e5667dcf5febb)
(br 135
(k 7 11 0xbd1f6778fb3bd7a18b692854ec318a27ddeaf18a27c8f7d8a19f671316d227c7723d92bb18a2233d1f677ca5862bc62a9d9e18cb4992c52567da268d5da1c6788d9e9f627caf0a15eb3e2612928942c377a8c27afb3be22790c550d7618abb8987b25298b0ddef7)
(k 7 12 0xf7023d76578af7bc8e560bda5a0698b166e18723325de17a7aaec5e8cf95977297dc5c0c37bbbe4615eef64827d7acf1fe33e5ebb7dc4418ef324e62aed5608362abc2353e57aee4617a9f09f6388d67aedf609b6393ebb0f79a861215de45cf762abd9313)))))
(br 72
(br 150
(br 133
(k 7 10 0x25ec733c6388324cf7578ab26c61a0d9f37136619262ac8bb2576358a109537aad9e15ea12ad8f1f15a5c887ab5763255e0938fa1e8725556d717a6798e32423e2e5e8934399ea1618a13255e146931ae6397a8912a51b3d56ef)
(br 123
(k 7 10 0x6795f2b0a36593d4d8618f330d969711ac9a8c7c568bd2e59e1aca13255e08533a8586ef0835d883618af30c4fb5d7257c57e2f1f2bc7f658c323e1febe57b2d430d051c5cf333d9616d4f4c2ef578cb07fa1bbd8647d0d25627e86711ae658ad41a35770f)
(br 103
(k 7 10 0xb932cfb284ab1545ca3432ce651856bec4b9569b1969ea5e51a36a235e4e2f41cd2eb92acc30b1ab6a99bd7aa377c5c9a839ae4c37d8af12abb2e5ae0ab2b5f67f15651a35062ecad0ad7da6e7f27a51a35970f)
(k 7 11 0x27c45d3e27d2e27daebd05e9fd3e77b0c8b9726198e5eaac6395e2bc2e4cb4b9571f86a4c5783ee4e48cab8fb1c9d95628e46d78685cc7c4fb2cd712f6b8cb4f8649acd725efb3fd441469f7d8ab6bc9c192af318de25ec93ed3e9b8b93d4accb25ea1aa6a3bec4a8cb50d471f0c3388255e71f3b8a3d0df64bc6327af328d969f2568fabc4f55a2354648d4355b5e1ebb))))
(br 100
(k 5 6 0xda35e16ab1137b88bcf616af1174f95e2acda27d1abb)
(br 125
(k 5 7 0x27acf19ec723e67b0c1947a8ff45d968d2a8f2bb)
(k 7 10 0x3dcc733c7b9ae45d1346d9ebd236868cf29cf7859dec319e7785399e3ab0e16af22e3bc77a1c6b9dea38fa2629c61c7c44d8e24d5f0b226cf9baac1aeab5e93d44d4e2f5ee45c3d51b135d8579d49915ebd18e6b8a731ddeab85c8c3f9de33d5a0cb86bdc6b996418a37ab3d7a20c7bb2c9ea1aa715a1e67aef618ad21a652268f83ce3e7f49e1a79067ab59644ca8a1cd73dd0653a35770f))))
(br 150
(br 60
(br 93
(br 86
(k 7 10 0xc33cc8f9af0b10b6baac95a4a8f90f2b31f8c9344d61e33d2f43df64bc818c8679e7598682f9274a9a5598fd4491887cac67bec7d8d733d1a4b923478874d956da23e93c35190cf2adaf0b2164acf39dc3eb33d)
(k 7 11 0x45c65c3d251174fcac45d3f1f10d42d1721691b5d1f4bc4dbdc9a9910f45e3211ef51eacf3de861371743c7ba2e87abe5626c558a3bd53f0f21e8bb3df625ccf2bc2acf34f8abaad5e4650b67d6442eb222e9fa8bd63e21e8bc7c87a2ef52bcab6ba545990f19e87b2e1a2ce562ccab6b86ba1a32c38a561f598f91725f0f04f9c61f4309ec5d0d4fc9df6bd))
(br 103
(k 7 10 0x9510677b1c8f9de1cd0365827c8dac9552e3ec4dc7c4366e5663e7dd458ead136232cb1368ccac87c7cd74a82ec650b50895a3f0f0d78cd2c95a3f031369756abc3ed1f4f886bcd1f569117787f21ecb127acc7cef5195ebd)
(k 6 9 0xc931c13e9b2e87ad7d92b32f411ab32f5ae2ad8e2f55e931122647792644aac9383da5a06ad638ab1ecbd17a9357c2c4f8cb51821cf34bb2cc310da8b1d5a42c86a5c85b249e89512abd30c3d5ef7)))
(k 7 11 0x77a8c32c8386bdc45dee3dd8624cf76b99eb90f74f865bdc4d88bcdd0b3bd06cf51af40977993ea30c963a4e3e04d2265ec785acc8f9de8ca1621f351070b6791f4ac525de879498593422297325de85cf450c35eeaf08cabcd610fad9969f09a469369912e50df6bd43845d9245df69f13523f194babd2a232cb12a325960f6b91965c9552f0f1968fb3c1ed7267b5d4621f2b2868bc7c4b8975cc35eebb))
(br 100
(k 5 6 0x8598ab310b9e98aaf093a7cc59e88332c4fc4d1abb)
(br 125
(k 5 7 0x7f0931427f2363e22ec762acc4686bbd61a4a8c735d8abb)
(k 7 12 0x15d5353d18f0d21ac314e85acc77852cf6160eacf0ff1ecea3fc2c51dea46eb23fb161aaf1767b98a50862aed1a30c62abc29d1abb9e89f29c77a7a975ec8c0731be7e8da8d9e33ca71ee29c8367a8d7a28c46d4618b0d7ba9d8630c9f11aa742c8d8874bb15662f48d314235ae4f827a94a8d0e8d53cfc29d8a10ea746bdd764347a88fa867b0b17a9ebbc1eb0d50b155f0f)))))))))
(br 122
(br 150
(br 78
(br 148
(k 7 11 0x45d4b0ba91c0d5e35d0744d66a118e679ae618c759bec47cd726e778b12be3e7b818b1186af12658ace0e97137679ae8f9de898cf3be4e41d2e089a463ec726e8fa0eaf226cf122ef81aac8b8958f84bc7caf8390b41e7641c6b90344e3e83aac83a5cbebb)
(br 164
(k 6 11 0x67c747799f2345c97a2f0724635e5e14793aa29f314f713ebb8b85dc4c589771767beca391367a4627cd711241aec579274fd0467976918b85db5c9b8796bb3c6bbbe16ab)
(br 76
(k 6 10 0x11f519622edef0f1622edef171570b0a3c0c35d06bb878a58d73be8f072ec77c0d5647d0f23b0723b2b4bc8443dae1f70f08d5d98b07a3855c1c8bb5e6641d0f17657c4e3e30c898fb8baedef41)
(br 68
(k 6 8 0x3de470f06f5dc5c85a47691e63be1e2ec7b85d641ef0f41d8613e44e2e43c9779c7d6641d0f20e89c7d5640c2ad3f1311f4b89f55c1c35d4620e89bcd0e1f7177bc3d7741)
(k 7 9 0xbb1561af0f5d9ec89a0e48e56b107bc9c63a2e7baee2644ca39475dc5e0e49c7ba5c79a4623c8361943a3aee1f410f38197633c6ba3eab48c4dbccf648cf3958d747c3cd8e7bc4c286be9d935315e647d570711f819355dc3e8359)))))
(br 96
(br 98
(k 6 8 0xb32bc272834ca8c1ec935198e67bec5199e4e58e0f66790f3957a8444cef9c86399f3952820d3926b3d32107ac9b512ab)
(k 7 12 0x7f979e6a11e6ab1177d877975421e49ca4e9f13ec73bd56891465995e18e24daf39509271df3924c63a25570b14625499578c351d3e27d2309fa8c5df61dc7da271723eaf08744c1d56bb1ae26e6b9fd0b41881a175907b1be163090a52889a6cef15f0b2ece54221e8bd4489a2e9b7d90b3bca509b28cd245d0b3cd444894b3d10bac93747cef5182d8db3989a2556cf))
(br 72
(br 93
(k 7 10 0x33c9f10e679ae2655e2353f0f146112a8c5d3efb0b98f9273dc79c7e1a8388d27c46ae4998b917133233ce1e9722643c4bc7c89c5c4a64289c1d7228f274d42be8f0b28f294aaac47e1618f1f0f38f9ae263cd1315e4c53ecb1ee1574328cf3a8a3e1e42c9f2a247e9689aae0ec9)
(k 7 12 0x49bdc2362642c7dc4d36cf2164983bc77c4e529321644e3e8963885a552144c08f17e3f039492989ae59eab1565c8949759211f3bd075586d64ca447d075c86d64c2d264e4a122e918b9309269721e0d72389841bbe2e07b479ae54d4b35ca616c97b9032924d6731342c81a27296783190e43d1367ce41ad4a1ad2f2920683a2631a2e11343cbd2342d1736b258aaf))
(br 60
(br 93
(br 135
(k 6 10 0x25d624a933430a3da687350ee59a34c5172468ab27c3ec8f9aa352a2267bb15333913248cada86b34f89f3ec8327a8f61891c7d2b1e7430b379d6d2f41)
(k 7 11 0x19e265af2318e51d236b846d1d27678cf48cf38fc0c639276789f33def131863ec992553e47d56099254c52faac9779c1c7da4e4d98a929353164226c8fabe8d15f3251b3d13e26cab27d928912e4da76b120e9db168225426cab28e2ea7c7d9be82b90bab114b83b26a3170c72bd9233c5cc7d570b))
(br 87
(k 7 10 0xc90ab2667249c2c2e499878c35090b45c3fa6592f710f273131af033f9134d8a143c8335e16cf05d81889a1f2f23e7bc8e8610647c3d4b172979a88bc0d3635e16b12d244d9242d1345e9224c9b14967a5c9a48c919ed42c5)
(br 99
(k 6 9 0x1928942c4bb1445cc944877a4c565ae64a261621695678ac926a11ae79a358aab0fb49d3e27d562068ba176918a85d654222e979178fc1c5264f032b30d1066bb152eb1)
(k 7 11 0x43ca8c5e3ec308fc3d0d4fb3c2e4c9448fb21eb9678d73244cc9348dae9921e6ba358aab1175c84186f326b70f62acc6291f8387f09ac5878978ab91b15ae26a35d8a8326c0e6c581d259eb110343d176b8b356cef11a24ea245eb6d762843d629f0ef3161ec30c9589032ad1762b5e3e858b1246d721e85b0dee1de45d066bb1426c834b90ba4ac59ea3))))
(br 66
(br 93
(k 7 10 0x1eecf28c9f0b98f8b119e8fa6467ae61a3cc9098b1724e0e97186678cf918c519e1129fa0d9e2efb23e31cf747e1631c9f10b7ba2eaf8984991f4b90b47ac43162e26616af27e0ec9162315414486f48c59907410fe4688362c85325057213e892e4859123dd8a999c89532cad92a958f73927a899ee1ee894f4c55187158d05930f)
(br 87
(k 7 11 0x58ae477929264b97b89b6796262a5c3167214a42cde26ecf3da0e52a111341e5225e8b8979ad1f89a1f355883be47132730f14677c5dee2732f2272345d8a45d3906f1ee93278c741c35942f73dca616c9)
(k 7 12 0x1fd06f70f761835c0d0d43d9eb90fb35c4366a62a0d9eb123e10f0f6291f25245e925cc9c5ca1a7f21e8bb1562b30c324e8fac464986c542e1e7790f21e64b0dee11712d2324d8a2b70f64ac5ae1ae226f335d423150b41ac59ea30a1948f744864c2cc559879ca4948f38192986a5c94bec8988f2cd4747e4e24c498de8f85b2562c7)))
(k 5 8 0x33cf731431556af15e252c35293230ccf5c98a9715610794ae51a50d32bb))))))
(br 144
(br 135
(br 84
(k 7 10 0xc32cc28e834f94745d5e20c32a5d66b115e5986bc8c5463a65558ef61b1427596274ee1bc8ba1cab6b8c345c1b4f64890d1b4caab21a3687b4e9e55ebb10d1ec4f6468ba0d5e0f69d0ee8d22e835d89ec5d9632c88d0c419ed86f70379d499618b327cc38891b32c7b0b13da3675236999188d9969d0df1d1063794230cb30decb46cf62e51c8691b5451a4ec7de6a7)
(br 92
(k 6 10 0x29ccf1561ee915789120d3e53891c352e7112e22e972ac7a2f4ca4344f92e7b89767af4f27f0af30cab9ebbc618b32454e2aca719653a5d9e0db513dc544ee3cd072a2cb4f89f599e5768d)
(br 76
(k 7 13 0x9d0836095e1f50d3c9fc3c93a8d22665966a1a4e77ac425d764d497599271865d89f4ea354f1f1865d95d48e8613744ccb3e9aebd14e5da3461996538e629ccb4b9769d9a8c377bdc5897a146a1538b123e9386ba0c971ae79a1a74e220c6b9e45ea84fe14e9d14ec32ed1acf0a367883619668b8a51561de796199f478e9133bc7bb5c8da9e46c5)
(br 60
(k 7 12 0x30cb3147419ae24e20e8e9f6583fa4e9f25d66b109e97b39578952849d196bd61bdc4198623e6ba552e2ac839969f2c44f92b4b897a19ae9d12a47c4bd0cd74ed64e22446193e953f84fb2ca1aa24f93a7712eb346aec09da1aec25de689a86bd3b8f308f351ee274bd1630d9bd0d0650c5524688a5dae13aaf1461e69ad0d3e86af451d06b165b3c6b8971dcef0839eb5e8650672c5)
(k 5 7 0xa52549728430dee14ebd679768d12a5292229ccf50850abc468c150b3cbb2c88d18655d058b39)))))
(br 145
(br 103
(k 7 10 0x1374189d3bd0cc514e558ab4e8bd51835d9d768d0ab4e89b609435788d2f51d24ef351a8425d27659ae25e65a5ca377c0c1dd27a18956b83c972ef23a4e89b5ed0c27a79588795eb5d2e1ee4b93b4310b1349cef50c440f2974698a32e4e197271821e55e7713d3ca5e870d)
(k 6 11 0x13d89a7c65a26af1862bd62023b334b9ee06af6286192950c454eef1625d8c52c4bb07b62abc28d8aef81857a7e8db161ad70c377854cf5ae0fa4eabe26f7))
(br 85
(k 7 12 0x6bc9c3cc9f599ae2bc9e9769f89c5c8b8a7798c78186b94e912bc5c8f260bce1a2e43b9366384dac49d4f9ae7988c7c5891d89a06ef05793f331331f4e835d1f4e9625d98a795e929868b13143f95e778ef57e4f298ec1c3cc2765262abd1f638a1a731d678f317a9ea2eaf13aef8185eca45ed1cf32521e4a962c760e252c70aa79c7c2a479628a91b652af1278eb3e1b37)
(k 6 9 0x8eb1427536bd0949762eaf21a8b841ac4a77992f07f58952f31138e8a986ca526c715241d3a4a5ee3dc3b906af628c50f386aa54e4a517475dec30c179929139aec744a53a60bce26cf))))
(br 96
(br 125
(k 7 12 0x25e9e8bb2a5ef170518a941bde6291c348f8a8a4e54a731f20e544a3ce61ebb4f824d46c5126bb6b84e5531f156c563862d244dcc75587f1476299cd7052a6e26c750ce59f1d0c37b92f678c735c2f5aef71aea3a2e5565e1edee5588ec4d395091d4f4f2cf4d90723ec735c20d398693a30cd79ebdd5311)
(br 135
(br 156
(k 7 11 0x137226a735c48e7af70a367a167b97c7b93735d9f2f23e77885a22892a50e26a91a8ebb1dea7314cf89aac42d234467a29cf714f0b08385b3d7a152a78690b314cf07b4a86f51a9e3aa10ab153859df119e8599ae1470b146f777c457a47ccf868bb31423eada263cece775da7c4dd06314eecf21667b5e3a79)
(br 136
(k 6 9 0x539665057649c77a8d563bd2750a24b9186558ef35e1627c42abca37b8d7678a31433b91e59a7c4fa55767927a186873dd3aa9)
(k 7 11 0x49c42ae4779666187f21d561e67f3bd462ac9f3cc7c2656655b145788361bdc4ad5b8b8f791847e6a918771e69a97e8f135592311eab28c6b9ee62a644ad51869758ea7cf2bb067b5d462248510b4490d4cd2d4e42d660874e94e51a244a99e29cd75190d7ba65764750d4f4276d2f754893853bcd76892a477a8d564bca3167471472323a314f786a645ea3a859df5923a86aa54331)))
(br 85
(k 7 13 0x2ec4453940e3eaf26ecf2164e622ef081a1a88c7c8ec1d5e23a88c7d8e67867c45df4b09eab3398583c913418b91749c449769cc7e2287085b3e6e18aaf33e3e4442b3379cc2ddea311f2bc224751e63acf9c92715e7783ea859f3991893a7c62abc31672939274f8c55784fa2462ce58f1f3be8313)
(k 7 11 0x10d21642e969782ea3b0bac8aec2d0d7bcc431c29d8acf89857626cf0c56393d44d9ef3868ef0f22e94ed70a7618a749b1c434f62e94a434deaf10d0bb593794acf85ce42730b539ee2730b17b117781d552a707588bdc9cb155e1362bca79cc2c1367b17a9f7b8779ed4f116b8ae9a45ea650d112a2817b4b41bbc9b49ed31112719cf735ca78583b94f1d8989b17aef88ce59f23))))
(br 84
(br 100
(br 142
(k 7 11 0x146c50c735e762555635e1687ac41768f962c735e0611fa5b1c39b5e16176791265da5432d264b82f9951e1cccb4aac60e314952c61f5118e6b8d7878a39b85795f4dd8e42dae6515e57d376390b6b9b52621eaf2bec75d8792bcef0ca3cb5d8b39)
(k 7 11 0xaf4450f2ec97a46f71ee579af0b217511ee544af26f0709323e9b9df3957c4ca8bde52314f7046d56956b8d77bc2c2bd7612ac735e161264a9d5ef11ae9b488889b1e5235cc785849907294e432e2e47e5227b119cb0dee1cc872229f11141e962a28f4aa26c725243d139cbdd768d))
(br 135
(br 136
(k 6 9 0x254b11b45890e7b8b330d2e21cb12cd5610ec350a74262832cd6216661a3461a763e166b12ec21d1aa79ed144763e8586bc2c57aec46a9e7a23446cf5ef39)
(k 7 12 0x42c619571d23b1f146f30ca4e8f71e6a72cc1554630dee79aed1b3525e167179e90b14ec32eeb230d0b45dee6f0aa2cccb4eac4588bb4682ccdf1748e7b4525e79a161666190b3dd0655a766a3cc7bcbc2cd4e2cdae7bc2cde29cc52ec275aeb11763bd86f791d748d95e7b8a3bccf746821caba394b0b1965794eaf957239e856546898f31f86853b0cc51e63b39))
(br 125
(k 7 10 0x1512c44e93d888a3a8aec5d85dc453a2ec4eca494c34618bb4793f1da8c1c2269d0b19fc36524ccb122e9faec4689544d3b1f88913065a8ac49c9e63ac70ab58824ea29cc749cc358a1571d445230a39a8df175db5c4f62e949131873d18e6197636d76224c5390bb4993f1fc752ed3961ca46589f5d93561c5e1af7)
(br 145
(k 6 10 0x13158b5d570b1630d186508d755c4447cef9487795f29898c32bc41a9c3bcb144d4e45caf8fa7c5395ebb88d1414ec377855b14a70955594218b1d3cc7d5e11abb6b861a35ef39)
(k 7 11 0x12935c44d0d3dcde4a444e731d11b899297bc3526c710b45e622730b25f07216f7949398e841e528bcfd1f252af28cf786b0c2bb0b9891f1af0b41e5244e3a0419e6872c58e2c5af51868af3cc578af8fc3457c4c5651b6390d47486a3b590f23acf51357c2e72ab)))))
(br 78
(br 168
(k 7 11 0x83cc4838af81ca435e4e0af94cdc92a531f818951e458ca60eab0bb8b9412842ecc735c5dc1ccfa49e63a4bd1f05e99f6ba596297c5c17c6f1fd630794bec438c3314bb51846a044bd1a5dd66621e6bb1760feb330cbbacc74f30f)
(br 148
(k 5 10 0x47d435799e51dde50d1f5d8ef81879b3caf15e67aee272319e31ccf559662268bbdd0733d76fb)
(k 7 11 0x25e33cbb9e9ee2ac979eefb838ef3145091a610629768728de63de476908d5188f2cc8332d62246bb7ba661f310f73bc7db3c938bd918bd7da7c6787bda58659c3c4b887a263edef692883de47692d30f46aed1249d0747c23ebb7b89b578588ea5da6d9e27c5595f4777c8c5989f33d7a47d76fb167a188fb0dde49cef15e619435dbdca1a4ecfb4c3cf311)))
(br 72
(br 135
(k 7 11 0x8308f3be067557c2c57bdc5ca9c8e89ea35720ee1e5969f2bc4dd064d596a35eb3c5188733d4e06f33d471d57b147992a42d1d0ab355189f648d711a9f11aa79f891a5cd71aeab23a1f689c74aa9f3c91318b2342d5e42deebb)
(k 7 11 0xf34bc33d7a5d9562f52f4f55f2918e3ed9e47cef57c7457a462ec7792f62abd927d82be52c715f1f094cdd5ecf23a91bbd57130d7226539731f558f77dc3451a367b8cf5e87b1d486a1ccf578c7126678ea2967a31e26af5585db5caf0bb29ca346b3c579ae679deab918d711355b1c1ee6b9de35cf71acef3eca67a1571f3bd378eabd930b))
(k 7 12 0xb32ec50992af1de3258e6792318a778c597a46c957c4c578bb2be46176f735cc70f79eabd930b1665d891aee7b0f1ae679de87891d0d137b8bb112599765cc3c5d8bb2e59e7bbec859762ecaf7bb26ba2845da34294a728616778bb46c3c5dbec618d7598f75d849a6c91a9687c2cef57b267b110f367894bdd8607b3aa530b5788da9ccf2ec53b161e35c5cb3c30ccf5cbddf70d)))))))
(br 134
(br 123
(br 90
(br 148
(k 7 10 0x4ad470d31743c47827a5e1ef321649a5626c93a3854a0c65a5a8f79b1c7992629a7e8f8f387aec20c38a466a2569ba6d262268328c9b8ba16af196898a3a0c4b51e57497419512a596f39b846a86832a254926bb7d8a31464bcd47d8ee65aa61ecf0839a88d51847a0c8fa8d5208b89906af85899906970af9b8892365aa36784bcb49ac7de6d7)
(k 7 11 0x44cfb11a4d9732d32c2ecd74786bcb59f0b19e5d85889334aa596ff0bb3c8af06f4db2d7223ebb15b37b2d520934dae444952c723ebb17218e8354b2dfe214bb1761364bcb44bc7dae89095a3e9765ae48f8a1638912e59647daea979d049e89f2ed3149498bec5c8bb35d5341ae875106678a5cc4a5c95275d8cf6ba26d2216af33c5799ead1729f10bac8cf4489f33d72bb13e8590b67b5e5b11))
(br 125
(br 136
(k 6 10 0x20cfe67ac4bb2e415a61b1cbb9f94330cbb2f45d972794f83ccd54367cb42e53e35cbb1724ed5f9ca7d1a45c2868ea1b3d36c125213d67c6c33e6729ae84b87b99b3d172268ba1e72a9)
(k 7 9 0x31c48947549ae5da4c638fe2a441a867e196a914254a1c7f87b0c50cc7529422845dcb45cce50a276a5285820b946ceca132d52cf1061527318283678a995b51cb576252bd04fd6e3651cb58619f2d09146ce44b99e47aa59717))
(br 135
(br 148
(k 6 9 0xcf30c67a846798683122cb12d4e50a30d22608bd25a8517a41ccb61a452f3517229c29d22cb6197619e6b976a360a348b84b8feb1b2de644c57b5c46b2d9e15950c1c53c7ca5b2d86a9)
(k 7 13 0x4c415e8f55d072b13946952cb2260a697286a720d8612f071461722e5828d4f92e21c43a35527725a8f09dc851aa75d896852a347f90a5c5d94e2b4fe9126249446a8e8bcc6a228f379c8971bc2e94b3b1174790aa596f30bb4793930cbb1724ad5290a72af418af106a1b0d4e14331091a8c8446861a44ff390e649521798a1a2d864e521272184b1a8a3c51e4a7f41aa596ff))
(br 150
(k 7 12 0x1e621506b10f2bd11e3ccfe67b2c2531f27d22c31224f8cf1e5622227956b1c3147f9c87919633d1789ce622246524e44a62661a441dd179ca0e16af186678af23ec3488a1c1d1f5d89333dae20cb905e95a5cb3cf2cb13e5d9870713e49d3367b5e2209ad4506cf47c3799e61b2e2e1365eb3c56b2c658cb52b0c2a35b8faede697)
(k 7 10 0x83122548a963a4c27242b0506cf057c1ca70decb488a941b0c6199e948c313221c6fb8a52af09b3a906cf9cc2c1215792315122c1b495119661d05522bc24c6354922cb12241a3e2bd96c39cbfc639861fe8fb0d222f44bb2cc30853fb1e4227218c7794b3cc76089cb14cb091129ae9a526c719e5048fca4de7fb0d52f3)))))
(br 144
(br 127
(br 140
(k 7 10 0x31cbb12b41abc6089354d2357a9c20d9e2e63e33e6e4ad1f539ec679761769759859cec4bc7d4f6b1370c7418a8aa4c153ced9e19e7721c60a9c5d8cf2aa5e3ef30af2ee7e3ce6f0719e0f334a2c4f51a55538a929cb1638a733d5e234af1e576cb)
(k 7 9 0x2ccc533cf3690af4da4f3912641cc3628873cd4e24cc312661b2ca8bcd9ea91372764ca9cf633ca779893b3c5484f4d2a946a9d97230cf15167cdd061527b2a254bcd4e31458976f359857ac493aec5d95ecf0cf3ccb154a9d970f))
(br 131
(k 7 13 0x2bc59d7cc54bcb4629760a949cdd4223e43a9e1ec323e17343578910acc0e8eaf9b85caee5a51c3f94f5356e1eab0bb14ec387825caf40e8e54ac415f415495b4dcf2c513757a072955c74af9571111f538ab25d7629c1e61ebb166558cb47d4e25d6221e795dd44fe12f2910a5c90f94a9c27d5651e1ebb4682e63eab1965d91f53c3d5247e32f306f2965daad8e176ab578639773f15941abe330b)
(br 121
(br 135
(k 7 13 0x12cb9a3a5c59cee2cccb17259947659e52ebb04692ebb3b89ba8ca8a5d06116a915251c5c95a1a57b593ca5d96cf0cb489166088b304244a19487732ca14cd44fe5048b23645d7c2eccb48d451a154216b252cee32033cca469a4a1a8843ace6e306b73b12230cb32a9831f0b145b2d52a7)
(k 7 11 0xc1091304a950cdc30d52608a32ed1a558b32b2554bc640c35f588bb2c4566270b9fb1c2c429c5287b53926b98cc7d2e4fc4652e2c49354c7d56d718e20ccb47d2e26c6392e429396091d26c1266960a9c3cb2d52a19b8a90cb2e5362e4cb5489b2a4799ba5c89897658a95385ea56975c8779f8c72e4bd136c19ba36462a42a54e8d0f2036d657279172559da5c152b7acb519d82c4da97236a9accde32cf))
(k 6 9 0xb332c1474755a1632cc54752387abc25a7f142af48e6e122ab1570b8fb1c8791909babe46c54b89318b2351b5c4a63e23b0f8984197297106a36b887d1c48cf245c9c8792791a5d96cf))))
(br 137
(br 125
(k 7 9 0x1771705dc5e7e2a4bb4553ec712311a3ca4d462722d427aa6233f43d564b5154fb5c8a843e872d5d849cd49ca356a4e4888f73f2231b5489b2a440e8e8bce457e7e2729ba3c4499a729689ba0d4287ca582cf)
(k 7 10 0x4450fa38af63aac1dd565794651e5254d4324f1196b3c47e8233c2858f419f9414a61e43c539531f4a56a23f412833f14e67a8233e530f6086b86baae3f410c18f9ae4fd8e15d60a859f371358f95956d476788b2aec153c3e722aebb45c17c1de730b9fb1c5590b5ab5c9f9599bb3e5af3))
(br 88
(br 90
(br 84
(k 7 11 0x26c4395183a3c4da7c839f61e43fd0749cfd061a43ccd2935393f1e51ec711140df6222819c537478730d2f353b3c7984fde64b294699d84d94ef38f91b88841cfe06d70f30d2ff4598e0733cd4e8b6788b1e51ecb)
(br 140
(br 168
(k 7 10 0x19e9708b38a9c348cf52cb44793646d4f1f13e0f28f799064dc9b98e1a52e8329d9ea11e68386b23c34a9c839fe8363a4c8594a27d1d4989326c9e99e837fabc83887a9cc710e53b3de623c9326c8e94a814c5fecb)
(k 7 10 0xd783db53d5355e610a6b3cd73e9e423ccb20eaf11e41b3c42d06d7308798d785d64f32d1269687fb1d163fd5e46c8b2bcc645cff35d360af8ea042bcf640867a0cdaa50d78d8c74593735d5e7d1c8f33fc4da6e31cd741c74f339))
(k 7 11 0x11f6ba6c9692d98c2c41d763cd0b6bd444b49b445ae6792726e0626de635e17590d74d8c70e2cf4589b42d5e26c6919e33ccb879e623c8326daea5968a51273ed8e3cd9e47cbd6ba24418c611657a5ce24d9a6a32913732e4e20d3726ea714e47b5e1645c1e5961d55eff0fa46d123cb5d3739)))
(br 84
(br 125
(k 6 9 0x20e21dfe6b8796387922d9f3b13f679fe46dae33c41b1d1723617cf241b5e731120e6388ea46796b99f030a8c1d174f89f6399ecb)
(k 7 12 0x206cf2bcd713f3cdae8b8934560e263390a59ed45fe24c67c0c67bcc4193e79bfc798b32bdff392467fc552f1911b5995e07f9e75b5da3cd71e67facccb3c829d16851fe6b977031474fb2c545397fabd070f1ae093a8b5e3e26cb320c5798f3781834c7c47907031764189fa3e651b5ae9305d47906af4560eab))
(br 138
(br 60
(k 5 8 0xff21643cfb7fce435d0b176ff3ec647f84dc5c4bbfe821af0b09f8395e17659ceccf4bbfe32b9)
(k 7 11 0xfb25e82b91766795e87ca46bc6467a1e859197f91b22df73928242cff12e20eab12eff57d057222c25dae67a1f2d1ae43e0eaf9490f42cff067cb4cb8b9fefb9c855c3caf33c57c8c8399f0b0bba88af9cbfe326d057bfc2866f0b9c835d079690b50abe5243cd72bcab33d2320f0b097459351073957bfe3261))
(br 150
(k 7 10 0x9f35cc722eaf15e67c3c3150b4655e27cf363a8463a1e679116b91921e2e5772917613e7188d1c5dc5e0e11f599af1979a5c177178798e48d176b88bc653e0b99a9fc35c834bb159efb20e49c9b6789b9188398e6b99f19798c72bc41b3e16106cf1e62b2f39b885abc56606cf41c64d22bccf216d721e465ae28e9ba5d9efb13e1fe8e2a2978b8af85c1d7279)
(k 5 8 0x3fbfc62bcc31cd78591747de642dff1923e31845d06af3f98b0f11733cc62e48bc6cfe33d8afb)))))
(br 81
(br 125
(k 6 9 0x1fc96a2265aec187173f98a13e4b6534745d770f18240c4f8fe49ae62a4fd23223175d855cec1acbe3f83fa965b170bf2327e9ba4d8ad7)
(br 121
(br 107
(k 5 8 0x119156a95c98217ca75ac7c233034188d2a5195ab3c3051a47d56c5)
(k 7 13 0x5ea9c9ca5a0469bd671900dea12ad8d1b3066e12eb9132305031d8cce54f1f05cab6775d8466b6bb315660ee5e9835b0a8c656a58c3492c6f5486f608b52a4c10c5219bc8c98a548a96092eb62b2871be3eb353c3c25d2529e3e4b44d94ea914e41ad44e50a42c631a5195a8539073960cf45a982a8862a0c2a96a3c9831f9cd9e6ecf))
(k 6 8 0x18689166c50de28f1f94a46bb1376292342e3eaf23e2471f25b4716a96c9d96cf1263164648d251199f9199d8c591a0d9ed7)))
(br 67
(br 172
(br 90
(k 6 10 0x87aec4dc5dcfd0f94b3c24c87aee5232c5d8976b9434199654ca59f0323e0eb1f5799e47daf0b0da9f9764fe166b84dd1253b5e3e23ea714ebb8793913785cb42a54f0f21e47d3796c659ef3)
(k 7 11 0x15f0b18e67bccab10a79c3c2ec55a4652fb081b0e0e41e1612b62b1c4ad3962b3de641c859e63ce831f558bb41c6bc2c67bce3231493a0ebb1399bb3df629c7da0657aec83b0c598a130d4e6788f15140e4a795dbce1ea910b3156631485a855e0fb2f996995d8d732c6ba1efb1865dc1c30e3e5d98af30ab6395f0b488509f6cf10743d7631ccf62bcc2edae6399e1070757c2cf32d))
(br 165
(br 127
(k 6 9 0xc5136b518afb22a832224dc8316aa79c8c529c3a95a932168a91562a0e32af07920e79d6d6a2a3077d86090747e2a711524995e831e6a78caec579761199c95ea71193caed6a1f65ace45dc662acb)
(k 7 11 0x47d8e879af2924a2731f6391f6bc2c11e65c5cc522265aed8e4fd176b8c3186c52ee1efb1515d9358a8b5304bb4492d304af6288fd4457c55522d4c131415f339aaee321ae2a4ad578af204935dc66160af858792a43ac6576b510653976c188c1c8c8c1948b56ba0e32e2e197174f86292985b1c5dc1cd79f883aec20f3ba8850c64428ee50ab72960a9e1ef3))
(br 127
(k 7 11 0x2ec8cabc91057ce54243cfb3c847d4256abcbb8cc544655e3ed763ec55e6240e730f0839ca1e5dc6566a90a73cc8333c81aed124c52b20c49ab50f15acf22281aed52196fb11f5999657cdc536ae5792765a235b40e724dcaf10657996930aa2b4f3658ad57a9c47d4e65865abd5a4d50679b3c43d1f21aee32b5)
(k 6 9 0x33cd71ae85cdccb21e314bb6b8a916a54c459efb16a14eb511f53b052d8b8c111f8591f53ad5ae232c11379489712f378cad59e2eccf1294656a2848560a9e1ef3))))
(br 60
(br 165
(br 93
(k 7 11 0x2221bc59a7d97170a9559f61663195751167358b857c2c4fa6b178c8c14b623070cb8b84bacc4bb2e1e197514b51983bcc798fb41d112a28ac64e2233074188f3ec579194fc1c47e2a975c84e5074f95e4731d96ff)
(k 7 11 0xa93d93ec72cc638496a2772e51183aac31d524658241d6a8891931ccb7fa4c21eb34b93e41d5e48dae126b932dff1507fcdd170ea5991949c1d5e0deb32ac5591949abdae26c37acc23c9b5a9ec5093726e3f2447526ef35aa4c8faad8f0b1824b824cde4792eab6b87d9ec42cff3ce32930f69c87b96ab4499e6b30839fe7e8faad8e35c8f50c1273720e32ff11d55855927378cc1d5ec5))
(br 107
(k 5 8 0x4442bc9b3dc8c8f95f0b172cf246ada6efb0b33165a0b98ca7d8242c8cb3d6af3)
(br 103
(k 6 11 0x2172d23aac88fd5d1749d37609573fc65c5c65c9d375a89bbce5a4dc2e5fe978ac643fdf628e8bbed06079d363f1943d7228ef324eff45d961525a8b1a0ccb57bfc5abce6f39)
(k 7 11 0x1e6b316625ab379aec8f9962e55b32cfb0adacccb79c3d769f09327d6a173154b888c5c4650f3eeb64651124d729f1f68c9193ec5cace2a975d91511754893c645495d3ebb65bfc91a161972342e3e43c81926b526e6590f5c89317662a5e331507585a1e2ec938cce5feaf))))
(k 7 10 0x12e0b38cad54f1f0fb5d88fa36b55395f171522e582418f34b88588cc7d4ef35a8837db5c549820ea9723446a4ec18c85ca5ca13065a1235cc7c23d72d7091a5e3e93b2c46d2d4b92d4e68ef35a85a91b54b2c46d53177db3c25d5e489f63ec578c54bc662a23d4311acb0838e97625e2a22d119cc646197665bed52ff))))))))
(br 125
(br 138
(br 123
(br 119
(k 6 8 0xad28d0f1709f91b5cc72864f44b939458b141d0e46cf05f4f95a2a506246a1a0d4213e41a74a1a8e1ec3)
(k 7 13 0x29294b3c2ecc7359066ba5a9f18e618b9679fc5a8fa2f4b50f28797664a74be2768743c8f0f2cf6591719f4318e5aced0619e33d0665ac433d0665ab4fe24c5d9ae9f0bd3cb3ce33522e0b56ba7e4646c2e4bda4c8d9e9b11f9d8c39885254394a6b6d1423249a25c7f23ccf65907314e93513e6197265907315689f33cbb30d4932c91a0e7aa9))
(br 119
(k 7 12 0x32c56b1c4e850a7552c30bd4f8b512eb926a969354baf59e25a9d619e41e58610e790f2975e843b0d5221c34841a7c9322cf254b3c1e4a967b5d6b3d087a384fa762e04ec3d0f470793f9494ec5d8651c3f926b96ba8c13a8f8b90e45c21cf24e91747083a5967a1a5d9e25ca324625e567946dae15a8b14794a758eb1)
(br 84
(k 7 11 0x35c6bc6c4b99e33c4b8ab4fc1cc72928db5d6235d471d23e6b84393e1c59e79a5ab44b84d21e7fa0d0e0ff41cc764db5629d18620d9630ccb20c8e8cb4ea5e1e106cb23c9721dfe0e27916a50d241e52ecb678cf22e87a1c22ebe87b25af3d)
(br 77
(k 5 7 0xbb31c4f85ed262ed710e589722ecb93cb3c8fa3621d1f45d762c4b91e59e2758eff)
(br 154
(k 7 10 0x96ad42ec7fb2d1243d929d0bb838bb7fa1e2f4b52b4b9679e417643a253a5256a43c59976ff33cf221d1735d933d10f172cf9689f31c978d90f16aff21ea3b3d1610f5da7c4fb3c474ad2f5662e59e973c841cff43ccf3e9e463b253ab128e1766597255172794b8ad91f3fa7e2e0b9324ff1743daea3)
(k 6 11 0x2ac5da7c51d3ed713e55c3cff1629e8a39af493cb3c25a8d883458f21e53ab1678870b196a5c67b5e1e32cc308358b1dfe13ac72ee0e7f))))))
(br 150
(br 119
(k 7 11 0xc331e8e30e1e9d044a1d6a0f2ad10eb56598e10aa32529d61bdc1e4a19b5720732b676509e57a2b58e0ca41a94428ae41a7cab6092f44d6551c42cf44f9265e506f70618c8d228439a7c933c8298ce8344a1d6a28e87156955a45eca49facead883a5c644668a8e9e53acf)
(br 103
(br 140
(k 6 9 0x23c830f641a8481050a0c479f8a59965e871422949b4092ac11629e92f27b3fac93f45e9612f674fd17ad9e4a1ace8ba7e97858a5eb62565552b41c5e969d)
(k 7 11 0x2c4bb27ec721463b0460976450ad3ca1c1e4f69d0835897218643ab44bae4f20f27b4e8d74e50f45c1555ea74aaad5124e4f25ccbcc7352264288344cf21e43c977132729493d2c68e979ee83a189d304b3a2e2c4bba391679b694728f173dd729b))
(k 7 10 0x97b5c4652983843a5e1e63a7425e1e51ccb8394743d2f28c9a9338c9474dad5ae1573f27f290ff4763ac49f8d7978d705ecd65f072f9192873d1559a9434fd1e1ebb17631cbb0bbadb0d139a8c716a6598e18d768707f21e1ec30aa2ecbd448c39c89d97a795ca7e86f7)))
(br 96
(br 158
(k 7 8 0x2ec4e5455dc5c45d3aef0bd4f82551346a7d76f71565a94a5e88d8cf471521e4834dbdec65742868f131429516a54bdd3acf1765188513346d0af74f8bb13ef71064ab3c67bbd362728da7c548794db3ec6d7)
(k 7 10 0x31c2db3c5296af717626d9e7d1ee5d87baecb647c7faed668d077a24f711abb4f96326d9ebd17633cbb898c733cbb4a8ef51841a7cc733cbb7ba7441cd75d854a329f2264ab1e3e232549d435d36226a1226ad895aaa927954a24526262a5194aa759f1d))
(br 90
(br 162
(br 103
(k 7 10 0x21c97a5cc709f278f65ebdc4bd0e27626225ee274f2524e33513d0f28f22c973888b98e794e90f4fcad27e7b3fd0f1907b46c8b3593d2b4f23fc6d0e2ad43aa41d51625d061e556498459ee972ac93278877f89711b39a7d7aef)
(k 7 9 0x23c970c97facc19c89b251a8eb1c47d6632dfe77a4c7f90f10eff0c943bbd963fd1363a7445c2365f0711f338f2c72790f26a9f5e89f31c8f88bc667a97a1dfebb12fa1887a3c979a84993cbd7784f93c4f8793255a7b6384393e4993c4a51f4bd0e4faf576f7))
(br 158
(k 7 10 0x65a5c65992ff17a1ed96f70d2249299ab3c449922ed1a4db5c32dfe27e4595a876789faec89b3dae0551a59e7b7baa47f93f46cf76b84912e692a59eef1768b8bb32dfe7789b1172acf22ac9f8d9deb16b88fa04b1055439e46b889954a543aa445a568dbbd9f39)
(k 7 10 0x3254a4d1fe7d2661edef7d19e13c7b7bab49985d9f5eebd0b98f8879febb33d5b390d73e97643e5235cff9993f2274731e3e2a43eac498a72549732f27e4ec4d9e192ad294649f4328cb3dcc5ef5d04fb5cc7588d7998671929d8f9353bc9a9de890938d916a96787798e892ec2ad8e6bac4448f258b3e731d)))
(br 84
(br 162
(k 7 11 0x1666198e3684fb1c43a1e7facd1a09f6198e798e84bc6c7949c7c3fd660f29f12a9721d861ff3312a2ac8727e271f63a740aa8d2762e1e41ad3e43a760e11f3a9e489a758e27b170eac713d3c93a877faec878439e57646cda1673cb0c9712ac78e8874fc4bc6c1875b4f6c63895b439e55a284ff0c34b98e7b21c6198e24dfe30cc73d9e53acf)
(br 174
(k 7 10 0xbb13a2ad629710eff12e13a8761bbc9f8b18d94719689a3b1f23b334eb1c46d621573f5db5c2867a22c638c72aa9758c6e3a25c8ea853acf12f19f13b6861a34afb2497a0e6211abb083106874689f21c8350b0c5d88fa1e8761b267af7)
(k 7 11 0x155766791318667955ef6d0cf2aab4459ee33d1735c6bc6c8b0c3438851ed92f7988cf21f1b19e6ba2cf7528c3266cf2ec618791068d5da1cab3d0efa399e2c461962cf4b94747d1b638c92ec58b3daf1d)))
(br 78
(br 100
(k 5 7 0xff3bcf709f899eec722e6390e7bb0c63aac5062e47c8d7b91f27c8f638c721dfebb)
(k 7 13 0x30cb319ebd0bd2891abb1333dd1f2ad8e2ad865989f33c979eeef5e887cd48d26d767917a50976474c72cc4d53e6789f10a3992ecf3dddebd0cf47e6a4daecf349077c3d8628d6643c4b98655bbccf5e88d5dca414b59d2e79678cf44c81a26ab6383cb3c2559e8faad8643cff19651c7d6647d1741c55c3ccf3fd7719))
(k 6 8 0x2e4b32c4bb172599760f2f758cd4679625d8c32edee1729b3bcdb5d1768d1863fd6635cf723246bfd773d)))))))
(br 123
(br 100
(br 119
(k 7 12 0x12d2a4b50f62744bad50e11fa2ad45a89aac32f47d2f5f1535acb526cb09d12d91ab4a93d92f439454b526c71394296a5693a0938fa46b69f43d926ad1069191347d262873b0d7233da768a24cb5274a909d3d9270b093afa46d79e89d07b3087b4e926ad061428a5c4c3dd0d3b6d0e213e43ab4f2294934287b4ecf65aaf1439695a294a1142855794521ca510f48e8a96abd3a1a441cc552c3)
(br 137
(k 5 7 0x2ecd7126c70d64186b17d7616a54d7dae9f0ad10642cfa9d9a87142ca99e93542e5aaf)
(br 131
(k 6 8 0x32c9320d210cb9882a507311864790735b692718e54cc4499873556c5427d0b9989aced0b0839fcc5264fcc70c6af13b398952e4c62bd069fa195b13e57d0d872d)
(k 7 11 0x42d632d17256c544fad45684f90e49ab62a9eaa445d961867113a639ac919fe7732e8632cc39382e546499949d0c393835a7e86ad8a8c32b71743c499466b8a324d975f9a85ca8c38972af12a2beb94684fad4e254aeca1b0c24ca3af8a554b2e7b1f))))
(br 135
(br 119
(k 7 11 0x4f90e318b95ad0c1e6867b07947eb60612c6722e62a79a1a8c1f4b59e93d2d6868309728cc191839906872be16d732c54d43519522b4a94393e274a95393d1f45793e43c7c5793e1524e9644eab50f433c90732c1cd4e13a6357d0d4209da5a843ecf452d53310a943d0d06c3)
(k 7 11 0x2a6b62d6862d41b5464d506a99da1c50d770b1434b95b255462c4c12d506cf17242c8727d7642c27d862a5ff435384d68e30e96a90637f8a92bca7618a967d0d964fc54c8c1dc8b2f6160f2bb216a9438b92a59f436bc945193e23427ebaa991943286cb61c7c0c641abca1aed0e0b9a19528311a1e4c6bb4f88aa6aa9262978bd9aa2a96d0d8707))
(br 90
(br 107
(k 6 9 0x8a8f22673d54a1c106a99e97a9f2be4d95277a1617220d535d92854937252920c667d8e7aef8ac8c42cef4399e22677d64f244c28c9743bbc899decf44a5227d732d)
(br 93
(k 6 9 0x11ecb2169794b6793e29c8f91d0c43a863e8919ac7d57d3e20c238a93bd2d2d67c4c4fca9439264f9251272f10e2e5268f27e9623c9f96c1c89a8624e54a4e9613f431498ad7e471f)
(br 86
(k 6 11 0x24c4d91324aef419e449ae42989a9433be4a7922aa941b1c1e50e2a526cb0938988377b3c0f29f4da16778792a58e146ef67c8c32c20ddecf3c89333d732d)
(k 7 11 0x217132269b3bc8989377b1ccf08e4b8579df2522677cf696cb04b46d8aa1dde28624e6a85c4c96c1c52e4a9189396bbd5e44c24b5d4b50eef639430a39193150e5aef67a0c06177cb6b241d1347c274bd67bbe8a22aa2bbc77b3cfa2273d548779f477b3d729f))))
(br 145
(k 7 10 0x51c27ccfaea7ebb13e5781de869b17aa367c4c2ed36548a95084fb0cafaed1b1f1420f6ad639392c4a1af42f6724f8a356850e2ab130506a167853a0c51c5c4faf433c9d568bd4f92933d06a161bbc4563e1435ec552d77844d625ecb42f5df150cf26e7ac113ea95084d95f2f53e13f5d92b045c97a5dcb51ad7)
(k 6 10 0x41c30d5eef089a6cef57a7c44d0718e6199eacbbcf2ad0796389b42d5e31c30a26af77ce421c9310e7963b5c20d625d97a6197227cb9286af0cb2e4cfa1ab4a197ad7778cb172d72eca1b0e0e97)))))
(br 131
(br 150
(br 133
(k 6 8 0xef18e5d8509ecb324d5f4b11e6185567e8f5d89321ca599250974a594baaad55e830bb2f8bb478c3287475791552ddeab)
(br 138
(k 6 10 0x4ed4705b592832e53e59cb69c44f95eb955d0c3beb6a38b3106bb0bd418f20fe83648319e5729f30e872f1de0b34b9562bd262ecb34f9e57218e598ab478b34fd7c43cbd934b)
(br 148
(k 7 10 0x1ecab30c77d1c5596661c3c61956c918e287035781c5672f167174b94711e3fc9c6ba5d56b10ef4ba0651d3f648c16ba4c4e8c92d4972ad6223c4babcab4a8979789d324b518697a5c4e92aab2f84ea0cb31672f2aaab30e1ebb)
(k 7 12 0x15743196619435787f55b245694b64c642bd9215e4e95ac950c2bc9f9d89f8bc65064bc64abc97b5d2e11ec935d56126af35cb313e13e835784ba7c81abd5743143578b34b8b3559fe8eb11924bd2e23d56a189f93f3b2b6aba97174be325e464d5425c9f87d0c648b313f434b8b1559fc43d2e5644c559438aa89262c9166b94fa368ebb))))
(br 138
(br 135
(k 6 10 0x5787f2a5662bc31a069d5da1c0795c9fd061e4a965976274b9324791766313a494b93c9fd669f13a494f254c2ccbb3cd0c9d9084595f434c562ab0a7a9a8628e9d2ee5ec3)
(k 7 10 0x2a454a1c54ac45c8a2a7caf3be8e2a5276b8a5d2459aa4ef8e9e4475de548b93bca99784793e790f29d0f25cabe96b50794c43cd26be0f33b1622bc9727c8f3caae8211e35ccb4b9e49a85991e27d067f21693a5abd5a27c8709a2f9969726a830be41aac2c49f24d0620d7620d575f08f176579ae922bcab9288f31c92abd0623e9726aaf1069f65d2d3ac9))
(br 144
(k 7 10 0xa923a791454747d3ca744d5273bcf22cd52b115e2847d4f9af331593c83ca5d72275531f0bd41996598b3558469535550d76166ab08d538a94eb0e3e2f6530f0b1568c32bcbb2ac554fa1f6821f4f7354e8bb04faa4972bd621ed3aab0933f95e4ec2e3ac9)
(br 162
(br 135
(k 6 8 0xa3b0d3a874bc14e875984a8a93ca24a192a9d61c7c1254ec0d0ea592997aec206bb2cd0e4753147d3e1c4a91069d13e54acd56b1)
(k 7 10 0x5d8bb608bb54a1c23d761668bd2e3e7924e2cd1d54ac4939de49cef3c9135c85dc4cb1548a93bc27d7a568795d8794eccc5987938972474ad54c7e96b513a45c27d3aab56a5227452c972ad3aad19659859ac44ba4e7613a95166b155c763e13b17d569d10e2b44192e9d9d8a193b8fa7557591494eabe7f9338bd2c8bc4d7719))
(k 7 10 0x1270fb331274e95a5ecbc938499565d9f67f130579f6662ecab2bc439569d2f6174b297250d711e4faed1a11abb1769d4190b8e84f8c749d7c8310b4993e8ed2d6a0afaee6a8ec4c5da4a8ed2d5610e53b0d1f0b34f98655aee1ec1)))))
(br 127
(br 140
(br 158
(k 7 10 0x29c6591f5da1c6196665c5c57966770c353917658871dcbb11aa759830cb34bd256745e3ea909729cea9d99e8b88baec47926cf3c8cf2ecb34c4b3a2f1f43ad424cb129d5e5d86797659a1c5899e971664b91a41a9d17548a1b3c4997653acd6b39)
(k 6 8 0xb18ece4579861d51d2769da582b50e932cd634514e2b58e2bca73a93943c2c47582107454e81e68aad09521e79a2a74304ea25c831e53b1da58474ad20e8681d1562cf))
(br 100
(k 7 12 0xc7286af0cb548a1c3d5f3d15f0b11a2a596bb15e49c8b88f9390f1565a744798e4955e0b54d88332c43acd533d589214744e83cce5214d91721d533d5dcac1334ea6ccb2ec2967ba1abca61ad2126c4eabccb136bb3188d95e4e521aaa5c21cf21154b9e67a15e8da5e435f5994b45d871f19652d2157827b17a5a758612e41cf420e7acb31d6220cc730e16ef)
(k 7 11 0x454bb12659c7c778af9de795c8bb54cf49c93d54939126a98f8819271d4f5deb10bb33d062ec5cb3d1e24cbb12649d1ecf658b92a53927254a1d4e2865895250d0b9ca9c9cb2cb98f8631cc98a7a4c62a53a1627b2b4c59e8377d2c09f3cc5572286a728e67b2c318792353543acd5211a54aec9c86954a9c30d4e2733541b3e570f)))
(br 129
(br 119
(br 103
(k 7 11 0x13a8f24e6ba4aa32ac3c93a8aa562a458a7435ebeb39e67a9703ca8d7a6383d90e3494a836087927abd1ae56ae52e44c2b48363d0d572d15227693ab452d5b2d4e8a5cb53d60c644991631d1e4b89307d9ea5c4ea7a8ea3cea15551a1c8a9679ea5cc741896a5c43a8c518f28f5689692d43a8daeb5)
(k 7 12 0xc94994331d571d0439e61e8c96a6592348556242792d5af3d1925597a9e890952c9064abd0b2d49851234a120c8ccac6595621d870f0b1639431ed5621d864b4284f745226a19f55ec94eca4272b516ac79784babcc728ed79186390ea161863c8ca3d0d57150ee43d0e43c2d67a1932113b2da1d1d5e08f9199349464474b3cb557436389328eaf26daf0b))
(br 107
(k 6 10 0x1771902a4955dcae1e870b18ca4a20c8d2d48cac67a8ac5c44d928ca4c0ae494bb43d0e1f0b089c9e5a27a970b92a687258782c67ab527ac116a2d5423c88323c25cf35958cb632cf)
(k 7 11 0x9d4b5772b28665a322ee561625a99218d0651d57138babc0bb3250f43979178c82d6523262b2f958af12996cbe26c716a8c85ac9c8ba4f19658275064b91eb508f96c9c4b856ad51ea90a1a976596c6656156284ab93cb452ca5a0e2e10f2d93c6626cf)))
(br 135
(k 7 10 0x48c7b16a73182831526096a9194327443ad4e6162b530506ab28c3d95616a56cc28aa1d4649443cf45e95643d0d06af0bd338bd13aab53854d9c4ed544e953590a9b3ab3432cf4b146509393054e448794e91554d1d0ec3)
(br 100
(k 6 10 0x2d428f4b3d87b9194735d0649abc57b0c4982755f2d948eac707b5792155cee48489962b5047ac63a46d579eaa5ae126b54e45563a4ec841e5261e5124ecb58eab)
(br 90
(k 6 9 0x17a930adab94ea3aac27b392b6962b65a871261d4ad4391d1163c90ead55b1c5694e18f234588b23d5655d1d10ead51827aaac667ea725b5741b3c2ae728a815f5d9ec5646226ab33e5ad7)
(k 7 11 0x51b3ca390ec32bc2da96c70c735e522bd7a27ea709b56845cfe3ac735d9f230ad35c8315b4b968b11d441a1c41b3e73190c78e9ae8d98235c639af1d3067229c2863ac7152d7908d727b478a86baaf398c8870c14195b5709d20d0e50d5f4713a2755ac708963b5e5aab)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [104, 106] [118] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
