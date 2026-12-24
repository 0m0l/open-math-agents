import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H1.R1.H4`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p = 111` and all cells strictly between blue,
plus `104` red and `130, 106, 94` blue, has two red cells `217 - 2d`, `217 - d`. We add a red cell `217` and refute
the resulting colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied verbatim from the merged proof of
`Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert, and the generalized `closed_to` bridge
lemma is copied verbatim from the merged sibling proofs `Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H1.R1.{H1,H2,H3}` (targeting the
merged parent reduction `reductions/Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H1.R1.lean`); the branching certificate below for `H4`
is new.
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

def rootR111 : Nat := 0x2000000000000000000000000008100000000000000000000000000
def rootB111 : Nat := 0x400007400400000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 ≤ x.val ∧ x.val < 111) ∨ x.val ∈ ([130, 106, 94] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 100
(br 126
(br 98
(br 142
(k 8 15 0x7dd9c87ba495ac4bf0fa26d1340d6e116b729d62568eb09f3ac9b58954898ca91578912ec74a7c5888925d6e9b09b589259c9392c29174abea68124641da616293126a3146cf50d232fdd65dca5cec34b3c3b9ae2831733cd35385a3c9d8a6a7e564d87b15e0aa7b22d46658988b08b4984ed5e651cc545195e9dc8d0709357a122c4e6cf7d88f2fc23cd245ceea31233d89167abc8b8736794645a769375cdc378fe3d8fa5f8899f453a6e221f69f147231771733c3c9d30b2fcee1a69b33cbf0f637a8e062267d892a576d28313405378b9bc44d765190667a7d0b24627e26748898fe5e26c834dd9e7b57880a967915a7da8cbb1ca8ba16e93bc7da16bf09f6ba2e28e0e5f92e67c4d269d23233e264849b906eb176505371342d5e4851949606ff)
(br 127
(k 8 13 0x14311e2573d1dccf41abc5086b0a154a067b53bcc2227b6b883ac52e44c4ce0e27e6b89d6d0b4ed5ed310b40e428b8cf0b19bb4c53c0e3274820e428cc0cf322eeb958cf282a1a670b0d79db4c4dd5eeb2e3039288745c8babc888834dd0a56d5e48a1eb7206154f6a72424466ecf06b5b95e9b87b5394f67a2e9789a6c8a87b539192243dd528bc8c84a2eeb4465612557bc51928491c844acf64f8d297a2b4d08a26e2e338bf410d2224f7118991949457c860ebb)
(br 133
(k 8 12 0x1131362468325454499174d9f63ddae4949126e273911793a12678bf759076b89dabc2fa0292bac2fe0ed727292a4709b0a3c518a323e7d8a383ced5e20e4fce4378ce4eccf29d4e264ccb0cb5154f5d64e49cc1c80bad156b95323e97cfc9292d89b3d2b48e129d0ea485222b717106cf22c2bd122dd9e8aa6c8ba7e91a462620f17264f36bc34519414989328c379f63b8fb83a0269ced5e2bc83a86a3404832fdd61f47522e45e7679d04b2a1a79a773d24e47d6e8b94f39159228f3b2cb626f1)
(br 121
(k 8 16 0x9da47195845d96e16ab713b21b892fa8c7b2ce28cbebb3bcbf4389d14288c8ccf538b717ea322c4eaec34a9c51b3c5d9467b4889d2222ede24093a891e2539ed37131265b97e0e6b72849b9f656d2f86a3ea34490d10a4e8a34bd36b53d94ed71135196e2a4a15f8794ad4e3dc5092d4bd46479b448937549627b9f93729cfb14e89a6f3b4459f0907797a7a4dc8fa6d9e09d43c7cb3c4d7620c575038ccdc5094196c4c8986f1ee6e58c7d4647d2d285030509ce6e4ec657eeb)
(br 145
(k 8 13 0x17313ebb02dceda64ac92a568fc5c7bc1c9f5d9461ee9b99e2fa2c27e6e5ba1a1c50ea30f710b6540e8a837dabc889765f96e2849ba14cf12f1f488b708b35a8c7d90a10d769f1464f87dcdd071f88b539ecb125d5e0a7698995dd142b92f10abba2aa68f9469d14b55e8227a6b25e230d276545765194e8fbc50f130ca1ed3a1ec8394e876984dd16af21aa2a8cbf2ddf627c5493a512328f90d83843a76267b5dc242654625c2fe6ea305f9ba8e4de3e77abcbb3d841cdd1f44d9e49447c644797e8ccacfb19eab95e5fc4c8991351c7d0eeb)
(k 8 14 0x3bc4395e84b4c1ed3e5b8898694d24243cec276669b8cf97d155e28a9bcfe12fb1465366e28cb12fe8a4cc51cddaf0329a1a451855266a6b72dab4a7f2f10e4d9f6cf8684bd045167e4ec874bcbca693f3ea7c2a92ecf4ec4c24c37a6e9b57835cec3782a92f4b2d878b5c86a44d69ba8c9c8258ce1a56caf096d44d2f12043788a9d4489d4359e9b898b5147130d66b889454939dabc4ed2b2773744d5e439629b425a6515272449588326634c9c8865e34c4e9a0afa0a224e90f1349eb68909f89c1d7640c9320c47d5244d6a58b3c37a2640a6e25d3d47c4f6a6ef0ca9ec4c3bd21ad937374993d4dc998459ea574141abc21e664988fa6caf898774191ebb2ce8c8af1e32d83897a762625c4bbc63e1065f1dc9b0d2cf18c8f04497eb693062b19ba8dd717))))))
(br 90
(br 142
(br 88
(k 7 13 0x1170b26904baac9344846a4ccb33a7347bac4eccb29d025456d22e7f84f5595512224288812eaac9d47abc0f50b47881c5ca69dc7f4e9477f82e9e4b68632aa25569b11e32cbb4e83f3ad3e44cef4dc5f1dd1734cb732d2634c47a6e69c5cff2dd3615e9d0b633a3c0d62e9b0a665a4d567d)
(br 81
(k 7 13 0x5d13ead0fe4d8ab4788f499e426c3fa4d1e3ade28d03e384eb1730b309135562a276770e69332d032be02811d67d9031dd0141c1cb5cf63c427bed6e0fe1618c57926478e62e11eeb6790b1972511f0720ed715efb0ca279af1f45d56890cb03957997171b857b2c65c7c91becae3848f32c139033cabe0e0ec81539011ed1f24c41dc30b1768fc5cee2bc29aadae9d)
(k 8 13 0x18ecf20624e170713b85c952b10b4d9592c3395455649c7c699d64d99e1265355c042c84eabc9715e67a0dd61ec2358e5bc0d36538a7455a64acd33ed232868f9de419f65d5d8af26cc729c4e91f759ad272f1962db0b2ee0e538cb1555dcacfb0617db3eca48c65957073bd3715e85bed1250c1e6872b0b25dc9baabee2a23422a9b24d12469ac499f64d9e6032127e639020fc9729a63a6d120deaf26c3592e7b42c2bd0669a169f4e8632769fa9a9b53835a9cb71c29b45c3e87d20e91ced11359f69f5d84b86b4693acb0eebb13a1ac9d75976836793518e659364499e5dd0c3493f4dc7b1f26efb2c2a99e22dd8e9b9f52713)))
(br 112
(br 138
(k 7 15 0x9d25c44dae83a8c275765189d8195e27c8769874aad26a7075cd53a678ea2c8a3429358892e8989d28e0645d3744d2683246215765183aabc9327dd641c49c96168f27e35c5cccd0a1d55e13453aad1f43ca0bfd131a64991f44c7f373c88fa1649d6d4144d3a9b)
(k 8 14 0x274ada3cab0b77b91144d4e15d765f24228c6b17699a74a724e264cd1340e3e2752b267032427dc2c3ce2285c7c4e96e53c4e7e1068faec5ca264191e9d24a8fa0695a9e467b15627f038084d956f348e3e16c3fd4e9b28c6393a933de269725623c4f6571118e5465e8bc4d7614196cbc9a92f7dc46022976754c898ee47d0e161f7332722bb1c45e6e80972af10b4d91eab8fbac858eb42e4a10e97bad23266bb8f843a0c4faec2ecfa35a3e9ba4c9ba8e2617649a7b1f13e1553b1115a55c85f6cf1172ab23998932be162cb4b8f913283231ef1f9a885dd475956698ab8fd2d13928d328cab1f614e169340e4307))
(br 92
(br 85
(k 7 12 0x13d0d621d3e7d10b6790e5d9f29128c5386b51a0440490c54ff3f9233fd0740d4e23e911968f679e40a63d93e4206f489035391e450b54d444f20ec4d9a41d9ec8fbe50e41c21c5488c0457c2c564ae8393b439116bc7d4689)
(br 79
(k 6 11 0xa7a26bb22eeb1d62dc2d01107858a341dd611f430d71326cef247075d9f73b048bad3a3ed9e7babc7586790175a0c7da26bb3e8cf13aeb1fc9b29cf311)
(k 8 14 0x20ca71ee972ec32df223de685a8c448ee216834e91e4b897a1689c5cf325cf94d87723c57a26758834ec5c8fbcd466f2226586b2ed1e0d7231cd2e3cc7cb4d4e0c679bac1ae2e63a24a725d368d0f96781f8d397abc42d5f133cd3a444ff42cf34d831a6c4e89a3492381bcd4e226cf0858093af34b87713aa725c3b91128cbd0b276818d78f92ef3519ec5792e518cf196ff3ec495598ca0723b287d8fb2eca791a2ea325c8f9178a92e9b3488c89ba9cec406568992e25e3e87bcc4e92e53bfc479075195e2063b5392f233d85d22279a06a72b41c49e318793da6c9746889aec40a9cfb2228f9597d94e91a8c8885f2228fa249e3ba6c979787b40cd33bd2b23e47e0669a6c5654e5190a11f359353abb17667a2a4ad2d7bb2df287)))
(br 127
(k 8 12 0x69539ec42d3a226589ed0b4fb4c58907216835799eeb0fa5786741d061a5ae07d58abd1e3a44ddd295c0d1153aac3e89f4289d44e22bb222435134444952181a22a79991949488a273d24288ccd620fb11215764ac558af20eb68909cdb64af92daeb858a18614f4d36d10a81a4425e8686a07138aa6c7494b1d3392a91a50ca18e92438134a2415cd28d5392b112a1ac4a71130b44c484d3154d87108667d1c81478b113ae913745d11cacf5133dc4dc84fa48cf941c47a271513abb2563a4c6a72863eb3c9586590bdd22cb)
(br 117
(br 72
(k 6 10 0x1ae2eaf1d2cb44c4d9174e8af499e63cc47be5571f15e1ac4eba62e2adf22249b97a271515621ccb0498b9dd3abb25e8a9f621e3245e26cf13574857b5e4a9e878a6c8f24e3e3c6270b)
(br 62
(k 7 13 0x5a51f7ca1689ac32d1f22ed3d4acb1865c0c7e2e54432c5e2641ccac7d1385ce447c834061625a2c72ae921697bc62e4dc9d1e6a8e0627352764b59e62e3e25e430b18f99eab1de8b9f29db7893126b19ba0319015d0f819e89598d623c93e8c95d23e54dde871e51e0c71f35d195593553455c7f9589a5f11)
(k 8 14 0x450f9495267914658a04970ce3ca028589ea3c9342d5e751265be46b8915a6899c5c96c2e829d09e38913468cb0e24d217010c723cf275cc8350f2750afa0c05024048182f984754962e85ba432d378b91349617414e8f3133898cf9bc5cb7830dbe6613d9f1924a272f12328f1f2ab278852c48925a91a74ab74c7d0122e45cab31d36398732acaf6bc2c5b5925626c8ca76661dd07465761acfb67a0244c44937254e6163a45dc9433e6e4b4cb30c645da4667c4cfb12d89c2c1757651912638c73c5360f69b1e4a355c7eb25511f8ba0e85a263c4bb41c8fc2d134dcb19a9352c28fb1e2261456ba4a8889bc8ab4dd7174e062a4ec5492f4d95ac70e949963378c9411174d9f6419ae85aacf19e874aad3747e4a69)))
(br 107
(k 7 10 0x6951c4d030f73dbec32c549eaac4389ba6ab68397726ed38a88fa251555c5c26e023de9a0fb01222a7274558ab999e31f4492114f130f655c7d194452ef313a5393623c734b46b20d5615641abcd340d118a8830d257aae0f0b)
(br 137
(k 8 16 0x33c434d628d9e9f0f116e8114e7b51a24750ee3591242cfb4183f3da748ba5c5390785a4c9190da09e641c679ef233cc1129d31eb64459e2a739485112c3355050d91e04aa29c8312665892a1a2d44c5c50d3a639e28687b32e3f23ac8cf29c93454972a68127a196a7282bb91a2ef1049b3d06c734a1c45d0b44897249174453a20375638bb47c505130b2821a51317535e21ee2a9b1f61e6679966e17677136af246cb22e67a4d034e8cb3ccb6a829eab30b0a6bb788cb23ef325c4d91f4bc5e1a911114990d42cf14d82be173f534f33d84fc5c85a4e0e162af0f64bd3ebb32e4645c5ba6c88b2cf34b90b444f312ecb0534faec979113d93e4698ea9a4d9e7d)
(k 7 14 0xf309347d3a4794ebb3ec8b8499e61691aac558bb29e4642d9ecb18377820d13171df23246cf6588324aa324c47a568faae16454f72b30b7d88923e778ef171ee47e222049d25c8f286399364792eab8bb2c558ab4d9017794e26caaa4ca79bc0c5b9ee9bbec8f91f519419e8fb90821d46ab0ee9d25c464823ea3ca7589ef230de28c37a76a61466f7891e49d0723df609c47c1cb755c2e76af))))))))
(br 66
(br 92
(br 88
(k 7 11 0xd6495d85d95d161743b8f62f9255e33cbb1cd1e9d0777994308f91bac35bcd163cd172568986345e3e6b69a5c38821e2e91b2c699dc2e9ee3e1bca1a2f1303f8ba163d89779c7cd632c65c5c9bbcd2342d1e0beb74bc2fc8d0b23e8cbcdf6a3)
(br 81
(k 8 14 0xbb3ec8b0c63ee46b71f689a3e75bcc359ee455765b91591865445e60fb5bc8c8f9767bbcc44c46ca6912d1fc9d3acbb2262e404f74556e1329d0bebb91d4c758108ae991bde61118fa2501384f75b89197c9743cbc466ca3dc655d93a48d173de2a5b912f91134d6025d91325ed7889f240d134ccbb79a461e7010bf91c55f60879dc44274ee18cd65fc8c2e9454e8d71dd125dbce3e7b0e14547da3e544d6992b888a766b1131f5b8899ac8f41c8abec7ca0f1f3793b264fb31ce141cf70b)
(br 77
(k 7 12 0xe10f6f318cf911a0ee871e67b18e669d12e256895b8e143889cbc4fe5f1106b5fbccf7013fc40e5e7ca26485137f889b4d033ed0f150d645d0e3ade6bb0f65bc2c35a5e7985d1ae4a1d6633cd0b4be3e1e5f61f7334388325c7b12e8729a494b2771ae26cf)
(k 8 12 0x33c22a919ada644c7ca46876590675a5c20d2224445e027ba5cb7358cb47c819067da459e22a6f20e7b0c6875dabc3f8574b8f327a891f6cf4b5154190b2028a9accf4582fcf639a247592f1ed126788b859ee6b0671bd7e2e90e1172f35aed5e991e645867a0c8b42d763cc3fcae6b4b8c715e5fbac4192ed3143359f68f9175faecde0aa8b2ec97116479075f9ee1e66b4b96418d2e659e51a0594b9ac6390169a2c2c85f33c2ca5caecb1a63191a2868f9adf2bb439130775783f6b8546467f9e7774b98e6b0c6308bb3287d4b91a8719607ed318d5e639e4f69d))))
(br 88
(k 8 14 0x36a2c4fa0e67a7432ca1918e91aca1a28cb196a120e679dc9a9f45d9ad3a33d2323e8a9b58e8719e83828aec14646cb4e811a56bb2562b646cb24af31b4d33ed0e284fb1235f996571967dc1ce70921214ca31ad5a42542126cb3ec6b2fce61965326632d0ea11962be873cd7e839ac5d9264f9f53a2fc43942bb13791a2679a2c7341c3ea4d8e21c3ebcc931e68f88ab2d1f3be4628c35b2e2e571de45d9667ccd0b22b0747bac37909508a10baa33b923358bb1ac43b2d0b1239bbece632c93029a1c6b2aa12a11a648d76659f68499e3d9dc32c6b228f9424a27d4e9471d65dc8c5d850d1f919d6cb319271742d1eaf1e648e560fa4bb4caf0fabb27e2642c99a46a0aeceb8387f1092a6555095238abc50d5e83a7c48e127d08d2ba3d96ff)
(br 93
(br 127
(k 6 10 0x133043c8e325053b21d2392b2c32c909cea6998eb3dd17419d245d0b4f6472b1d22a257a0e430710ea28332da9e9754248545748fa05f50c8d0733d151ecd713)
(br 99
(k 6 9 0x41d230ee872169b0aa27e5a125190c24945b590ae748d7452327d4ea42eb2164550b928872fc6b958a1748998f9411166d08b2fa649b49467a0e26e1)
(k 8 12 0x4f946912c244cba749463ba843ba265062e9b1c4679f28393b3dce985884a8c6b202873de2e21ca12129f2a6462848ba4ea324509122257477095ef71224955287a9a3c2a55e3a5d63e5364494126b611433b2b68399e8ac4cb0a5a11974986b2eb2a8eb22f0112f439ee93c4491c64fa26a979947b90e49507b0cad1925e3e90e419ee1251c8591fa9a564052baacb4b0d04809117d9964183d9ac8789cd4409d31570a74779ee8aa1e25f1f26a97c3d257088fa5efb3bcf78891949c70c7cfb3bde6464798f6bf10e4fbec9391975a1ecb2dc3dd0e17d5e5bcac2755e5196e4cc7e462bc8f20c28612708943786f509524c9366b25623ce227c9d65a028724615e4a3868648e3ea315e449424c91abf8b89b285151e63d99e4f90e1ec9f0ca8791a762745)))
(br 87
(br 78
(k 8 13 0x13f3b1f68193389a3e7bc4443a06f91d667e267db3c7088fb85118189988735c45f624c7b33e267bcbc3d9154d9a62272565a56ff0d3258871cc8395849d04bf4dab63844ba6ca31aea08b2837587092e5728a70d044b8c6418fa9f65c5c8f9de8987b5189f1edf61e47723e7b0c683758a319e9f2fcac8aa849c2871ed97231136993b1ec3daa49b3e96d0fbb6974e9495351467b9d3592a8d745c679d6a98492f4b5c30b)
(k 8 12 0x16e65d14ff10e264f18ba163dc043988abfd961ccf123e022b248936f12264f5964dbfc69a3e167522e2227b22c830f61ed42739b9171470b534698fb91946997891e0fb2103aa864a1ad438991f153a4f77fa246b91799835e6f3b26e068989112f1f4053d54d13759ee4847bc45f61d241d4c7d93b83a864f626f185a4c1ddd69b93742c7b8988bcdd134d8ff57c40a272320c971cc51a429e9f27b9d337659350a94590723445f6cf))
(br 91
(k 7 11 0xf30ee3dd065fb852742c79a6eff206799033ce3e858a18ab5c6b926204ff85a561eeff3c4f612644b5c7d3dd16146c73c49589969bfcd71323e1ed021f58e789238abec4ad124ccf18f8d744cff1ae2a1ff136783c51533ecb1335d25426169b)
(k 8 14 0x6942c28d9e4d1264b59e1ad0b3d8870ea499e5d7011064da747b8831e69b22e020beeb26d3a123998ae9d1bd0b3cc7b509370e72324c7089b89c5c25c89809ee4e91324b1f75bcc4c92517dc24d92284c2d46bf22e6b9157f885a028b206836388ba829d6587fa1cf302ca1cff4ea033320d0b4d90b12ef348c849ae4d90b70a044dc9d709bc8a82a9c32341c28be53a875188ab4c85a2a7b9a67f1ae48da67090628cd7759333fce142d969d4f8cb13a45c6951bac9b117839f28a92e78b5c758657ca0e4bc2451a2696a4a8f92e90b852624ca31e67d8a344cfb42d970908728d9627cfb498d647b851509d658ee358e63a5067d8f925ae947bacff18e454e944cff99a6d9ead))))))
(br 114
(br 78
(br 87
(k 8 14 0x4f449c7cfb11d89a223ee3e20cd31ff1347cfb9f9ec25f179ca228f9c24de3a7da2421d962771f6995647e06970bb8e9434cd1347e2e44dff0710626f173dd9632d1f8188edcc972329b89b3c6995647c8bc4d412acfb9f81114235906ab8389b20d9f0b12e99a3e1de1644c70c2d461ac43a0df63dd1f3ec8bafc3d90e8f0ee43c4c3a8c6438f6835d9170eea30454f8f7132fca2a7a386666793d1ee3e876593d21cb110643a12bf3bd5723)
(k 8 16 0x79196bf12e31d9e03f58a47390d632c83591a60ee659ad765f99f454384baa44bd0e4fa16498f667aecfa48c4c45e722c45dd143da6c5d9f507245421ec91a4aab8184be1b451f622ff1964989f548a33a48bafd227f9624ec85aac7fa2e49d34858a765b3d371d1075da162c52b88858bccfb42d2626e3ed0e4dac448e0ebb508fb1772344e3e2471f146cf4f50b65c248691347497a3e7ba691744d9e2231322e43b2cfb2a289c7e464bd1f0ef136392726a4d6468ec1c3e8f32b3ec84a473d55b84a5a462ecfa2c92f1bc97a1c631e68ec648e976439362ecd33ccf6778f88fa3b3f11f51c8d0b8190912f531769da167b20e1ae2e48e163ca7d96b9))
(br 70
(k 7 12 0x3dc549ee32cf72bc34709cc8f31c3fde681a56919ee26ca7859f6b714221ae11cc4098e3991f233fcf61ed1d44c90bfe0e31c63a6c4da22ff2b2a8a42308a12275b92b84919371d448cb22e9b41c63a1b133fd9ebb1fe5d94669a0623c83c24fb39892a3a811cc9712e67bfd36b1)
(br 58
(k 8 14 0x9b2aca749c67b844dc4c48d075d99e246bb7b94e4bc8697ca785a061dc7d24c3da6e26af12629ccf40d235b8fb1131f29cff196cf242436823fc8b91c2d5e212cb29674c2c81a9d56911c23dc7b4887b48d6e34c8722ef729d5e7f98e5587b38444e0e95bfc4191e7f9073fcf689c8c9b5d8358835d936ff424e144c479ee54e268395648cab90abe16a119e385173cc43c8c5d916cf2464be830b26e1a1ac67a46bb25d077f8bb1e4872fd56a914e478a1898a723ce622697116a724a8f7f9250554491ea122c7f9569729d5e0f641112af44c89b3c9fa424fe5688bfd36b1)
(br 54
(k 8 14 0x419234d0b7509566113b268fa28242c729333c611e68491d8fa9d22144ff2ad092262ed0649907709564893542242559767d11f1de42b92da869e6a74cd942e47ba169312ea7156cf4885c9ac8f29cff15e8fa165599e42d4e394c91347cbb42c992aca72568fa468bd35433d0bb86891748399142aabc1f88b2bae4ab9c886a1c4ee2eaf284ff29c931e68baae4211357a64ab888a115948532af1654e53237ae451a4265837c860e53aae161269911f5ca6ea321667a9ca5ab21ae42ab8ea24409f612363c4d0e113450be24d4e35a045190250aad5e12f2b15e53c4dfe22c359217d9178fa8c699e61e7394863e55a5d72b1)
(k 7 12 0x133210915583dadcaf8fa4c798975f90b578af65bdc3d889a7e2e44d21858998e8610613da2c53c7723d3eb90510725f57a644355e709fe899024fa8646bb1961230b559362655e07a992e448aac0f532bb229233cc41d5e2db0749c7955c2c2d9425590e156b930aeeca20eaf2465caec5c8f2ab2fe3a8921616d760de9b40cab5789babc74a32ab488712b71f41d370d6cb08735c4d52cf)))))
(br 78
(br 138
(br 101
(k 8 13 0x2ec4f4eaaf2fc870ffbb9365c62e8889dcd49b10f133ff025517e7b8bf082af26b13918af0bf20d049f8b8597fd14448d644ca0c5cff1ed361163e06b91a2f419aa44a28fe13635c4cf64d48b8d48cc8d0eb926a21cab4dece48c31aa64fabcb92ad2b9e8a78988fc8c91a2f3974b842bc9b55855c05074dd1f5183594e7b898bb2add31d17e1452e466354394224c8f0d622e6b1aa1cc21fe3310e4d8ff21c31c5c83451d621d3657954ea21cf2b1)
(br 87
(br 42
(k 7 14 0x1110327d92f809238cd547f9f24047cc64f718d1443a265882f94e4da049922489906448f631c098144de2928870debf11737a0ca71fe97a2e9b48d044084347d124388fa247b3586728d4e0be810a2339ed3621b2f0def72ace919e91a3b1341ce4358b2398871562e90e6b448ea4d85f29c51a6d0247c35ae49b156893d9354ac8ec4cfb2469799e7fa179117437ba50751)
(br 58
(k 6 10 0x2732345d0b4441ccb21c93b24a3114192ce4fb4051120d14278794d8c653a44359ae539364ac3dbad0b9e9eee1)
(k 8 16 0x7b05123cf6419b428c6d5591f3d93e09e5313dc1974de890de0a71719d3619d061ed1e5388921a6ba6c594447e20c37a6c8f24cab4b8b14ec7b24c9f18c995c54123e37a6a86b84ab359e45182b449350dea31750635ca345d368110e23c931622ca1cab3686b097bba1c5589b289ec6b84f4d97e89851359bd12544474d745142e114669a9c9126e4b85d8ba6d0248d0b136698c7394051121c378d63d90e478be53926910d61ecab28d122f94e40c81cdd414db84aa8a08cef288a564ec4dcad0b3ecaba8c74f2350e63a52f3d88f21c0cd3b18e3a5ce8cb22ac930ab2ba1c4752fbb9ee3e1ad1751450d0b15a44a8875a0e5ee13ec5fa6e7da5650539899d31d3785dc5c97a46eb3dc5cc2c8e8d6fb0f24985c8fcf643c4e6a65)))
(k 8 13 0xd4c99f319226708e148d175cce470a2e8e86b29cbf476463ace155d443597d106599590f3ae3e9b8559ac91c7c27c875c9d6fb26c44919fe6b9f24d92f8e8a327625c3ca6e5e7b02a11f97d946a875c869a6d623849b88375ba4b11069b29d563ac7da9f2345ca0c2c4893748d1f75aad7f03087758bb7f84d9ec2fcea32a1c758872acca2053619a283a89b8b9bc7586b899f68890687162439d6ff1f293858d15d67faacaa42c50cea8baec938e949d3985a467faad224bd1329cff4351f21648dd241aadc2a122e3e68a44c9e93641aac85a26bf1acfb48875c04833a47dcdc35d5a4dc4e3a20d130a11aaadc293)))
(br 146
(br 103
(k 7 10 0x91aed0b226eb0de759773b07b4d94e558eb2ecf348cef1f1d626e26489d255a4c9191f758b10eee98586f24697a0d5f1ee26af28683a3e5590703206469fe244a19cc8f1fc87518592471f436261dc43c7c5928e8f589532b257c5c87c2cb296745eb28cc75d2cb)
(br 117
(k 7 13 0x10147c4199651820b5ccb4991f1472343ab40fcf64ec8fa8c9f3b91f65ae44d91f2a28fc5d0b3cc3e49d1324d1f284de08f2bb2d1f918cb1968742c23d9650c5d06bb23a9d87722e9b2247b24cde4cc95c5d2f0eb0b4194744d170f71f4be46af2ae8fa5e859032671f285e6bf1035f90b40c93748830e6936b91d09a5d48e3e3e491c7c4886f5fc2d42ab)
(k 8 12 0xbb22644d72f31ff0b05749d9626e26799fe5cc5c8b8b9799fe34c4ee068fc745194281a3ef33dcfca38d36ba2634d0335ca3ceca59569dc7e3a51dfe998cb1225c95f170f628cdf3b0918e8bf6b9feab85c1c5f85f0cb55c75091ed2247c74a7a32e3f13438b14f48baec2ed0ecb7f9390fc9d939176518663e439dc3b8774f90627c8f3d96528e8f8d50ecb5c8a71ecada8c99a7a8b9138fa12cb13e319133daec89c2ca19465890e86a3e244752257eab57c8c4bde634cf38c8af0561d55eb18b9ae2bc8ba463fd4249aec5d8b150bce8e5c5071aeab24ef3998a7c651d5152b8192340cadab2f34263e3fc938af16d64939765f95e911e62bd57090ae4b4ee57ae616f9)))
(br 154
(br 50
(k 8 14 0x40485a2e9dc1c32e0e27701938a8c1e2e3ac5ca1c918fd9c849075c922869ae21a33c933eaacad29c4fae4f241c7cc444fc5c83a672333d0f4b146638bb4994291835bad231f70b33ca75784dc62eb33c679d6fb48e3f2f28217e3a2a3419188ec7c937ca2223eab3cd2375afc42ccb3ee4e3d90d88a3e0bea120e7da6eaf3bd1f91bdc34cbb32e2e5061621c4fa16af1471f32e46147111014fabd0b48c99b2c7dc7dd61238fa8ccb12665a3ebb20257c7bc8d371fabcf632c8692665c242ac459f13)
(br 58
(k 8 12 0x38441bac21d5a14e8d5d9063ad7e589dc63870bdd765897e35d092c556a12163ee2241ceb8b86bcbcf78f97e9320e7590d7c8fb34d2b88875a0cef4062e2c439c047599e3da0ca734e1618c83a2e859ee5f20e7da2e833be46af11193857c463e2bccf858e141d3b282eb42e2e2729eabc8ba7ae13ac2c59f0942e46cb136539231d63dc44a6c7cee1ec9726d42284ad102bb4984bc5ceb1ec6789b8ba4653658adcbc4365e1a6758d683171ee5d88367c8c20d9e498d73dc2d5f13)
(br 34
(k 8 14 0x4bb4ca32ec6b97e75aac3f8ce3d9618ea6c418e6358fe0d6b93d8bf3e8b11728d1615c9ec699767d26c441ad2e23a6f18d3641879be5465f8792fca3759010d38f9aca33d88323e911575c8532aa344d906811f5767721a419013ed07848f94d8ab4750b45dae22f072b71f3ec58bbdd635c8f9af8319e914347b89a4c418f61dc4f05541bdc2c8e6a319cab2c44187b7d9a67c833919566b408f948c45d239e92345e5e6b176859d6bf33c7da16f71a6758c69184f2459e59cf7133e8ef277171a634c7b29c4c4c93b13c2c9f99efb0ee24c83339131ecd62c91748cc6eb0bf1cc6319cfa19f174d86741aacf2af22e47c424a71744ce107d93a2e8eaae0e4743fa569f26689a3f177590f0f655c7d5b42e4652c939470d3ec9cc7d1d04b9f481a2c4d9ecb)
(k 8 14 0x16281136519bc7594e51a468712e51976539ec4394e5faac438bf26c7b468309f23325cfa2ecf94194e2c43ac328d0b1559f47f1110619e19f2dc2c4c1ecdea35c8489ac28dd66f20ccf10646a1c7d5d8a72457e0f6bb28cfb11a3e90ed3589dc28cd343a16204f979893a3ef955a8406a6f3b8350fcf634ca114ea32ac51a6c3b86f248ce858f68313926cde3d92331c4d021ded323afb1624197f0b2eaeb0f656d0e979ef231818083f9cc4cfaaf0f63845fab7171ed0b24e8e9c2ab838438d69f2131747dd62045da3e8710eb142c43afd139187bc345590e51c1c439471f11a25c8da2c4d9ecb))))
(br 162
(br 50
(k 8 15 0x89ced2f2124255f2b0eb959f69190d4659747117b083dd34f948e7248d2f3cd1744ccb3e61a226eb15653be5238c8af32c8ea5e9bbec8b8d357b3f1388ccc75846c9e22959c226686a262e27ea3276eb13f8b8f7138e9511f62be1a84d3488a061ed5e49bae5f0119632dd286a5e246877d83b9f6af11d56a4cb0a12cb2e71129e26cf2460debb1ed4245d1349835ae6224acfb07584c8d5e232cf65bdc2bccf44cab888f71ec88c4ceb79821d765197e8d8b8772120bf65a1cabb295c5390e51a34559d28994e579ee7b918a5d3489aa323444b3bae5e2ec8f29c15cf637a8cbf11775a7e67a4c2b87d5faae3b1f)
(br 42
(br 101
(k 7 9 0x11710e3d9fe892328ea268f821c66b128d138bbac43513888f728d1f2c62e45dfe09f1328ce98eb3c7488d438e94ad1722f135d8e928c876789712e7b2ca4692b5f95e878f88b1167d1dc4674250eca4451a95a1d6323)
(k 8 16 0x5b475d54589567d1e644d765597f0d0bb53956475133ad365fc7c2c536779063bd564057e2ac7b5391367843a8cc733c99a3eab0eb2b98e43afc5c99e48cf6a718c0c1fe91a5c9f699011368351891ae54e5f8bf759f622293bac86c8c96c5cf95d85ca6ce9106bb29cfb67869bcc8728ceb33c358a75d88d589467b8f9dc5d8899d71737851ac491afd0e538eb2465713677ac4f955a849d9367fa2e8f8ef26e8fc0d56124e17d8ab226ff45eb6106bb1629b40cab1c28ebed9e34c9b8fb19435f21ff1909313106448fa5fc749588989c5c3da2e88c7dd623b512b27d9df3333c7dbdc409de3dac43b90e538978eb773dc7e46af))
(k 8 14 0x44d111561ad2f44d5e538fb26e8fa5ed329cbf2227faacdb3f22e8fa5622eaf386064bd2b47de615f17658af21b033cc86a3e4fcff99a6c43b2e269727a8c8cb0e64cd9689a7b198b97e22f331f62fe7f2f5cc79a271f88bac79906869117da0644458c5d965389312f173fca723f1189b3c3be4e0e6eb34cf340e3220cd322e75a850395be45f94e17e3110ea781845ab4b11d6bf3b875a1c2b906ab156539ed420af3d24e53ba4bf1135d95647d091da1c3e86b43a12b1658f94bc7785765d644467a45cefac9ac1f55231afc6987b5d9071323e20ee6f710e2f8a66582b47ac55f23)))
(br 58
(br 178
(k 8 12 0x7cc9c85c7c3b9813865644e4627e24683132167cc9cff12ee11fe97c267b0d1fe554fb43e4e41d0f8592b1970749c17d62af176539970991857c8c57c2c67a5ee13ce3e29af327eff0e14ba7e5d99f2f19e83c2c6994e659772389ce49b93349cff3ea122f3134ac84937bcc7e722671316255a09234ac658f74de264b9567d2165db847da268f94e79c267b1111367a4e15667cddf223f6f14289cdc774350949de61de2c4bf9bbad271f70944e461eea11dc959a689abcab40c9194d95b2dff19)
(k 7 12 0xe1207234ac8b90b32cf33fe1a848a9c263e506473d0cf1ff07939374ad072ec4ba0ecb3be2e4ac5655e70c1ca9c2ca8a1703426460cb91c248593d1ab849dcbe3f391ae7581ce6655bad0949e2e32cab9deeb919414bc45d96b17fc6491a7e19e7d939194f5fe4ec919967d155d63ec9794e25f3f57cf5c22c50b49d1f48e1311))
(k 8 14 0x4ad2f0bb70c8c0870743666247415957d85891a774b2068bcbe3f391d64349f919fe277332125cc8d4633c91748f322e45d5eeb3fe5f1905cc7ece10e2e5331f33e963ec91c7ccf9790b5fc444447e3b8ab49880996859f7274cd510ee3ae96ba9071dd965c94f3b233235187da8c9f23ebb1f61ee3e53a6eaf23e7d9de939789d8ef5dd1c8bcccb0c2dd21bd0b20f173ac2172783a7e2bdd64255191aad7f1d))))))
(br 70
(br 146
(k 8 13 0x162ff1067fc5c9d8f345d36b923e0a1a8aecaa3cb848198e2dd4638458a26f340cff3dcfc32e164f43dc7d0b10e5fb2d4e4242aae5623fcb90a1a8b8473196898912e63e245427b5dc8c4ed4645da6384b9659fe24cbf17e63a8c918590921b23474b944c919a6ff5dc1c7989128cf38f8611d4ff246165c88ea24753fc35861849733d5d8479cc20a6d1d10e2ed3681bfcb958be45688f6399642d01519121e70115251c2d7e224778ee8991345d2365a0e47a7c4d97e4792d65a8c31c9f2a9fe1552247a8423c6aa95dbac26d765c88fadc9f29cad2124b4398c50922a8cc2226bb10b32d168fa6c50e0665a9c408b641c9b20ca7348814359681a8caa2069eae4b728ce9488e121c913acbb1e2cb31c43a3d52cf)
(br 58
(k 8 17 0x11f2fc5b962889cc5494e1ce4e29c90ab453aedc247e130d0b15da3c9ca3e49a164d9ae26c33aa5c22ed1f42d2384b1c2b61617d62285762851115b03538bb2c596ff1a633cf7548f72c4e62ec564549f4ae2ed23130b779b5c5694e5db849b1425bc261a18c6d1e51e2a447c9b899aeb72b5e244c86a2695bcc5d93984c8c758eb5dc445f96e5490324d4e56c2d8e152b72329b0aa4d9a6b132c3d9034593665a9c4193632d4e1b4cb44ca731d42bb7fd9444ca14890912289a857629c8691e7918e555688f4256232cad12232caf0d17649b1cf154cd48988f99f134d85bbdc7b8f7419de759233ae26bb5085da4486b850926c19d76ff5390920232dee61568831fe6387d1a5766b14e5d9068732c9f9d6bf5485f0a965a0688942ff31cef4051f23d6345)
(br 154
(k 8 16 0x10d1eebb216245463ac8b33d5a146930f6a15d98444cfa489010670922dd6a90ee24c759366987326d2e63ab4a2ac4a71f26784d39aecc226c7d3c84b9d6d706b5d9967d548651cc7ba1abb48886a9cbb14e4eccf4d93e659e572450f342d461aef730b010c23990665b3d5a3ac06a9735c0426cee8f92322d96cf5c89b246b9048877ada5de6438b9678d54e31cf910e33e26839ee9f13b83a9c8f99e7c9d6a3086a15d8872847d04bc5ccf40a6c67869c5ccf4bae56255)
(br 162
(k 8 14 0x21cb728c5389475aa4758915384fb2c93284a35d8731231321d9e273133fc2857709385117b984544a15d8cb176a128cda89109538a728cb72b4c24245fb849bbad53010f34b9233ccd38f8a325c6d1ecbcb4cf912ecb7b88726c89a84a31d65fd3e4354f23276d6832a84c2f95d91f14e873dccb23e6594ea313b1c90330a1b136789718e69adc69a9c7789f7b97e4391121b235389b1ec9f21d0d33e26bb16e43536709d6a3448eb33cd30e63c4f35c86940d6e2e57e971121ac9b67a22bb09b409413995a328bf75a8e020ee639555c9641a903404732d89b45d232ecee6b0d30ee9b3ad2e5d9471f1f41f89b8b90e39a848ba4629dfe5cb2d6255)
(k 6 11 0x2645d9725187f172bb212a9b28e44199632d9e1d667ab4b72fd2624251b2c833bd7617e2fb853b28ccf1fe87539843f9215d9427497e1d71d51a248886ba8e3a84a42484909557301)))))
(br 58
(k 8 14 0x8f26c558d726e2a7f0d7558cf4190e2067f1d6679e536c713b4d99613c22ecf34a170d3c526a914e0ad362dc58a9cf9818a7455260deff48d968b1e66991944ceb34c31aacd22c47fb4d4245c6bbcc22c4ceb49879a269b12f26e1a47b4d2309b759aeab8f869454f92c52f35d0d44c8aa2695a66ff22e2c5157f915899c3458195310ee13e4eb4551348d96972824f67615389a6d031534b90ecb19eeb8b89b26e65b3dfe1fea733ceb9180c526eb3ecd312667a6e5e26c67b2c49badf21b43c53615d164c86d498ff479ac86bdc5387320d364c9e616af)
(br 138
(k 8 14 0x491ee5894132c4a71184918d232c9e9a5f22c6827924c2b8813c849946810cf163235c9e46a284811424909f5c9e493328811ee28483450af2ba5e588a38f9f2b928a6924cda28c23f23226ff32cf2971324d95e50a0c28903196b93c8ab5086b4ca2c5599628ceb918cf285fe872ad944050226caf24685ae4f214645ae54524cca0cf57a0c9921a226975c9e4a128a65a2c1a5d665a26872acd4458459ace93686b055588d3519fc7d95189a2ce21470347cb122651a4ce92bd025449b1e26794eaf0cf899ae83a5703179809799cc7cf31d)
(br 154
(k 8 15 0x20c25dee3484fbdc4f86f4b98e405566b10644c6f65956cf1a621a6b4ba4cfa4083fa056249126b487f1a6539d2a340984435264184d94ea312503250fe125267c88b2bc439d67915e45a4ca91c88f0a383a4ca1309132ad0b0ab9d9263855e65bae0220c519e4612a443946cb679947ca0e4c8611a69f2bdee41c1fc9726e154e4ec659e75b173071e61ccc735bae021f43caac7d93655caf659469f0e18089a8720241a659e12347c8fbacf29723a65a2ca10eb5598e7da1d6255)
(k 8 12 0xe31d23a978611c3073e666a702d308551f4b9384e9b293f48ca8c1e3b0b25e1864240c932bccb8eb3c808289ac2e4daa7918e94bc475468990f0175965465510af899d251c759e232d328ccb12e36a9c44d652ca4ee3b3f4b88e9add653c0448eca1ac8b38850a2c9b3eac426ce24c8ab26d8e0cb3ec4c873a4b14b87f51b3cab4516575881228810c265107518ab41cf20e5f29e9fe1621cf912643c1d4e42c9321c3c90b3ccd6eb8089b1468113648d1655588578e123f09519149d87f4d926549c59f25))))))))))
(br 114
(br 142
(br 129
(br 81
(k 8 14 0xe129f1948c6791533e2633e0e718e327694cfd078c8cb222a8c4c4ea531911267c94b36714e718cf1ee4a4bca5c5e262760ec51124a5259f8af13a39a9ce36794a8a88ca833b1c73952e0f432768a9ce918ab156e348e0efb0b3ca50997a8e52c94c2ce72ae7e53e468390732c8ca9d9f0d1154a9072ad3a548a921a7dadd194883baa54a2743ecfeb152d720be6f1c6b739d373114b5b97e8987b32d0b52862a248142cb7578b71eca5c2d721ec37a971742d371f)
(k 8 15 0x51c83b3d1f2e49899e51e0e24e3ea7077b4d2e20c4c9e56e6592b3ed1f0a9275967d9ad5e5285b13b73a2ccb1167b0a7a3f4b35a4ce353cbc33ccb4b831696d34d8e126c9303db9d36489fec55391b2e4e30daa70f68a8e34ba6d6e528e32c2cf19e50522a89524d1de4d92e891962b2731454e839c61ed3125d367da7495a631555a5455ce76991723e5cb4c7194acf4b8a925cc54989b1527b24c99a2ae7122cf5393309b8bca5150f64ed26cf57c4c4587122e7fb4cb74b9261acb93bd5606d4bb4c8b1de935792543c4bb8cd31c6206969308b5caad4e14e7b0cf1545c24d4ea52dc8f8e35b9569722e538955596f314dac4225154d8a53791518a9fca5ce4b88326c975b915122af295071079d9ce8b92458add2614eb745c5396f3309183c5556bf))
(br 125
(k 8 15 0x1471472f45444a2b2727293c1d130fe9996e2c5c68593731d07262a689518eb18aa0e9f1378a9c699a164560eab29a122958aadcd222ab749c9c9570749ceca68c7919078593148c26c994ac556e3bca512b1528d0744d271f0a68fab908e831dd3d24cef939151154ceca5747e6e245152e4991f56e45427d570b47c59d473b83abc939312aca6a63334ea3e51e165d8a3a3e9d2ec8b9189f156670ab3fcdc9e9265fc9e2a24c3faacbb11551a430b83b2c2891f98851a750b5651f9190913b9cc2cc58389f2749517ea52662ae7)
(br 127
(k 6 10 0xbb137432825cd33485772b4dc83b4c8694d27290b3d154d9670f6a741d77130e69889b19f2b41d766994514d57d3669cce2652d074952b85899aec9bac44ea56ab71c44b990d698af2be8aa6e26e7)
(k 8 14 0x89a16a334c3487d4991224d22ab2cabb4b4455a62aca09574b46616af19695a2e16ee348e3e4dd4745ce722e2ee7a71c4c4e53232d9e69c7e1a38c2629b73c4c918a733d6a27ce348d565fb2e1e2bd3b4553f09b6594e1974f43d474fdc73d0af5599e33d968b9c70d25abcab290873cfd1548e7a256c249dd32b1c6254e94f5519fa465281ad3657b3ca5518ff1f27e5453d18e73952954c8a8cfe2e94c4e16f113338d9632d4346c255c6699434b8f65da3f4d23e5da373f8491148ccb2a649a2e2c5139d9674b52155b8e0e1572d18e22671937872d8b741a7650d1914f3d3a5573f17649906578a1cb49d2c5570743c579c641d965bc8e16ef))))
(br 134
(br 127
(k 8 17 0x9d33c1f6563160ebb1d22ae564860e53c2c629259bb4c938d62a50e83a6e1063b2167d90bec4b8fa4c94e7492f9c87d937652af0b94c4c89a4244dd214341c2c90c8cf34dc43b4ca689b42ca92ed06e32162bd52535235dc4eae49492cc4e92a72125e748c509f5ddbe434d27e20c4c8ee4292a6e95a2ea18e37bd06e65396110f414c4408f64399e5289d0d66da6924a290b2ee4246ba6caa124e908a729e1f60f4b9994152ca0a4299a0e1612995d2cf70f33779927177211533769869cbcab1065b94e4bc85c62d44cd8a85b4c4855e5a94e85a6ce30be9888769aee271122a224ada16835792b08390c2c9c8af85a8a8ac4d364dc62c4d1542da6e712e44cb7459a68584a5ee97a4ab77183dad4958a93dbcc5796e9b831d2d1542e868b538b729c53d2d561e414b4394a56e914ea18af999c7134553703)
(br 121
(k 8 14 0x10b0a3699371f24aa08a394a46e74645f94e2dc52a9dce2471950d4d2de3f45083549a64443a9225f1c64499e529a462a7a5fa427b18a9e99ee74d85192ea725222dee4dc0d733108753862cbeae14ea6cbd31485234dc5368f255089ba862e65f2933e061a7292ddcf090e74e98e1473327f0b5585f5b8b2a8d8a142fb15250c7cb926d761363d8a6a8522c50935193650aeca55f92f47c92875ada244be064ae6654cc44ea5d0b1724cd7e8fa954ee114e234bba185ab8d2947d36252bf29b1f2969fa5abb7085fa9ca5a46bb176cf126969cf29549113121ed52a3016d1b454bd0ebb39c3d9764dd467bafc515096782fa451128662a7628a715b2aa94a7b3c978a396cfe1713)
(br 129
(k 7 13 0xab0ab99b84a996f3133d1309ba593f4c59e33cb7234a3996877097e5c94389ca450e260a9a2abd293162228c1b43da75969b9f6af07b4587b65a9c7d94eb770cbc3c8af6791b4ac96c4dee4e5418a963286a725e5fa6f0914e4d9225c94731169a594ba1a6f1394b9c38484a972919670a633315e43c7d3a42441abcbf62897b2d9f2313255941129a1a9ea352dc30b)
(k 8 14 0x10b10e8fa2a6299e34d1ba093123ed30a598a4ee339c15f5b628d38f97d99c4d1b8b913226bb454cf07d5d98a71cb48ab9ca2c7c8a9277190721d7667b2e4628c39e82ac9d490aac594aca4e424fccb33e7a8aa5b27038e0e7a172accf4a54ca2e5f4a59cc4e16f10a157943126465733110e67831a94cf4ce2e2a4b973c9d9606398a95c628cbb296e714e49dce2a4bb67c442d48d2a467abd96718572349f5dc5e262bc5d93d51d972724224d29738adabcb52e6a596a66a5c4e16f71476588732c4397699abcb79782c8bba6dcc4c85ddcd4d2ca1294abc534b249e12cb38cc79189f01d55f2183b84455297bc4c9784cd65219e86f4fe52a395b1be732731e1649d39505134849394198bdd1528228d274c85cc85c30b24e2b649abe7e8a89b98a46425314548951ca5cefb))))
(br 150
(br 129
(k 7 11 0x24c892c4b522ec511162b9c9c8e341c559a73188a944d95392a5683874d1cf79b88c9b474a327da2abc2c5d22bdce1f46993662b8e222a458a94a99f653131ee8984cadc67ad63228d56e1162919c289a5245632b9)
(k 8 14 0xb6a87214653d18e2ae7e4f54b3b1762ed8f131c226470c3e422e3252772b38d31889111765895c90937678875db8c812165a94a49d62c789bcc52a3e3bc2e53657cae761bc3ea7c4daec0f53262abca912663a9626f10b928e761332b70a4e2ec77cc49db8e2217247cac5cbbe161729712e24ca520de6bf22c33d1765abc9f2364c494c650218aaf235e21629513e7d718992469f5caec528af315e22342ee2e3ba6a87719c24545f95e4d4092a27b2146485a47155ca8e26f722e28c91aedc638ca91e291aed113e8e33c458c2c77aad4a3a43e94644d4af10f19daad5e4645366289bc41564fb8de250d772322ee70bb2ade27b8f75191f0b2c57307))
(br 158
(br 132
(br 54
(k 7 11 0xb742cb91c6ab0b132c34962ab8b89315ea515eab85bbc8f96e27eab2be164bd2973bec41848adc35abdf613b58a5c50a9cb2a16ab71bfc5196e5f89d29ae32ac858c553a5e5f96f6549851adc3594eab226bf24e1fc8de254a34ac54234c5898a4eafccf256989deb70f62c54a5c8e69592233e16a79d9132fca72ddcef3)
(k 8 16 0x44ca1bfc789697faae579ce51a2e510b748885a6c71a8cbb2fc9327d0a23e3fe63651de2edff4d2152a26c4790ab127ea90b2cede67394d7fab2951fe85a44ba4547db84abc2d1328c3b94e55bcd0f39d3a38c5d956f3126719fe8d9ce898ab79cfcfa7b15e34dfe738b716542ac49329de665a3e38c93284b93ccab3e9651846590a7f43d3a9706395850adcb1274ab718cb42c3e8ab27616e378859542b729c7391e5098ab179b3c948a1958b11c64e849942b139c575f17e832ade621671b2cafa4d3b2c51f1a685abdde24ca10eeb1252bf47c589ce85abdf6a5))
(br 127
(k 7 12 0x26db491286899132bc3bc2ca72ae52f11f64ee364c498aece73ee26718b3c945ba36fb1f6e326226dcf13c28ab14269c4c9197d50a62e38b84fe16fb12a9b4dc70936858af62c4c44eca5ba16e33ec847186f095488ba9b2c4bb24298a8227df6859d86d0d22152341385314e54234c909232524690a72fb57854e269b08357bedcf15)
(k 8 15 0x4accb16e535272962ee3139918e31c6c53bc39d72e1908e71ce71c5c50c8d1b8c88fa87210f71916a25d72e794c4c2e59649d9e32cb97396924f2909b899c68fa6255c843149d9891326d9f1979c3c48e262e53b4ad137993f0aba1aaa8f95ea548dde71857bbdd2246b927e4a5c2ef3ce3248d418a89b4acef1578aa53131c651e428ac9c4493b8aae5e30b2ca44e168795b0e78d9e218af191c4c57973938af7094b0b9084bcf6e142c46de624dce71cc4a1a3e44c79d14abb7a521cee18d9c7238c9272ac6294d938f189a372314a89a36e74c62afb)))
(br 166
(br 136
(k 8 13 0x2671349c4c5a6559764a51f2ec8bc4d0713b83a368f9679b89f89b8e12ef12bb69de51cef0829bd155e2c43c9629d13a99a5267a96622ce67c9507297318492b70871a6317266cf89c0c09d26ad59632d37578bb709c61acaf891d153a18a779529d98a1c32c7b24d3a71a951b05f5d8ae8d8cae189bdca2a625b531b28b13bc46b169649d372fc52e2649d4b98a1e12106316bf132ae71a3699913226b14ecc5363144a6269ba3e999ec5195644c98a568f9ed3b6524a46d29898a72ee3e95a35c22a48fa76899428d1c68fa7695a267b0a998820cddde2fe5634e3e29cc728c9b89ac54af319e4ce4274835b4e0e4cc59696a9959ee2ec8ba66e94ac6996e4dc85c657ca934c9896526e966993ebb38c9f8874d92e10f4b538975793e9bb1626ff)
(br 132
(k 8 15 0x48c32e2f532528da3e2ee463cd23899ec1567f789f67fa7cbf0ab7187f819f626f1b4a5274952379ac42a60677894bbde615e7b7dcbc7787fa947b7da0e9b9171139cc8c899033d96329bc871c9c8ac8d2107b40df69bca6aa50cf32ceff1e667c0e4a44ce305648d766794e589f697cec93a2ecb14e679c68997e4ac0e6229c9d20f171472333e3e5d24216e7d942a1c8513719278a8ef48e3e44cba97f651f6899de8f9ee5224cfb2c31f33e5e4c469a3e89c0ca38a391bec6992728f314a5e6ef589b45d8a1ca5de18f3741dc619e5dbccf140e261c6b1207297d891d5c58c0d3b1ff071427fa06cf929173ec81c8e3e8d)
(k 7 11 0x1291ff5147e2f0327e91857a67137f8a29f67fc4e52f11464f898d5ebe3c5579195e6582e63ef31ef232bdf6294789c7134d42e6ae3c5963ed5f23838e31442ecd3899137198b3b1a65b8e3226bb41d1aa1226699f6266fb44cdaaf7fc84748e19595e15e5d97f2389996172f1838a0c5c66e568fb85138184fb145fc9c5c95eb77d92f10348853cbd3b250e390c1c9d95efb0c55785d4d8a15dc4dff15)))
(br 78
(br 146
(k 8 14 0xb187bcc21cb1889e70327e79a1628a98c0cf343c4c3d867c0cf342e269108cced222672333e8aac8e78593b13b9aa455983abc22f3b48e0e5f4bec560679ae45f90e789112263ccc527d0baec8ca25c44562291a3f032064ed1398bbc5d956489724d98e73bcd0b3d8b1196e7838912a48590689abc9b2ecab09b79ac59f090af7493b163033a6ba0a18aac471a164c606e91d25a66313b887b3c478e36822bb6d2b64499f455043a576549560ea9b58a5f318883388933e23452e4b3c24978af5c9a71541efaff)
(br 138
(k 8 13 0x948917dcecb93fc2579d4d50b093847395150529818b97bc6440dc240dff311c68fc444a6224ee16e90fe215367f84d9f67bcec89bfd35216e9489391f70b25e7dbfc9cc651f5c89aa529ba5e8544495a6f552268ca168ba5f398489b232a0894c65462e627031358ca569ba3ef770df470a7642d17384ff25e74c8ea21cc9dc0cf745d234bce92ae91a5f1321697a86ff9c8fb173391f709385119a9394bc819d3171c62960e7bc4489a22ff3ee636d)
(br 136
(k 8 14 0x7b26d092945aa7f131e63cca5a58bb588b589a5e5b616ef2364de7652e62939694cca389bdc3e937528226078d103c6a966252c42e72f325295a63034bdc23ce4e1c7310e1becadfe4d5672fd3128c988cf28efb4b84d547b8cb246af818ef09b58b8cff276e914a57bde6e26cf73fce913638c9b81a127f8e17bdb66207d14a49c6bdd098f8ff0facf2c21f4c5246497ba06849fea996155d5398e34b49354b89dbde464cc195623f10ea798db627451ee2aca7708e10c9033cc29e073b0a23fa1e63c252725e54bfce99581f54af73cd098f9534a4cf29629607092eaa58e358a3ef3136384a995bfc5a87d52bde635d)
(k 8 14 0x42c8be343b9fe57a3f5d4d45c6ba1fc40e5691a635d2fa25ed6926bb619491b2db17a28b921ebf2c51315d7da8cbb9a9354acaba8a2ad8e7194689c8c9b91f6788fd560e89a7f7d0b1958b17d92f39e3e3ed2f5664698d76730922628d137d92e3ee46424e11c6872fc89a16ef8399e988518929cc4dee1ed2327639d3b3d8e1918e198bec858a370a4f0707b5c8a320e9199f334a5c2594a59766274c0c2fb892e8415f67309aa844c4c6063bb68347b8f7206cf4c6da4916517289df6062e5137d8af2eccf32ca77ba643aba68a15e99a06e11e6972720a93da153979cc484a06cf1562fca35c851ce4851edf6214fb2fe13230ba48e724c9224e52384c2ebb19))))
(br 70
(br 174
(k 7 13 0x74ca448d0342cbb1469499e1970c64a51e638e764d9231e72b032f740dc219d2b7fc444465646dc691a3e8c91b2328fd6c9c9398fa6e2fcbb2a4a340e4a8ccfc7d8ce08758bcd7e3e953233d8fb0572a8a72524dbcac483529391e281cac79c644bd0e58942549261c70351c959f09)
(k 8 13 0x1591399193995d148990a2fed33521631dc2264859f69b8e971cd6264d6124e4739f7557fc845966a504bb061b2b3d35a289ac4dc674c643160e26f3b5293938cff05bbfdc685c86aa18a314a571cdc4bed23de4713a2c44818a92227b79a164fd231cecf41c9dbc62618af320f0b70921247411a6282bb83c45ff250fa42c94b841636d3a66b131174c92b16307aabfe421f7450994fe8b138c895a0f5516d0c85dcfc5fa5cb547e8b1315b8c8a98f90b47d29aab86221df791112c6da192948f9915b51938a23452ca444322569bd6d1f5291f17ec52ecb13ce7e4dd2b40d1f678fb3fcbb83d561244c77851b15e709113339c6ff1337f9451632128a4ee42f33c6b689153849c2276bb7fc1c908f33fe2638c81ca4e742cff2a61270b3e4b7d))
(k 8 13 0x43ce495889ce64673d145c9313150a9ccd42e6ca564c219f170af40e4673d968a21474939b28666b191122466ba88fb3fd1362824c250744d2f142516caff719ce38c4d627457b8e15d4225c2992949da8689a0f3585c847190342ce39ca121572b4de4219e7bcdce320e98aae6a13b57bdcbb424ff1217f94ae30bb7f8cf3147f13a2c444da164c4ff2bf3a4bd1f48cb2d148599e71cd45958a67a3f310f673a46296a92e50e3149397a1729848c53dcb2a52e11294be62f310979b3c50d394bdf638606679c723028a56130b8c8513852710397a329c9c674a6b2b15e7b9e71f1563a5765f9de4263e718ef1dea57bcc6235d))))))))
(br 134
(br 90
(br 123
(k 8 14 0x14d1ae4d50b5796f11087539032dd2d35d06f32065054e4fb8c4888989fae4d6e71cf0b2dd4e29444cd73dc4453b9d0b4fb4c27c7d94f315290342d5e152cf4a4a59f6949ceb72d68dbcc29c2e26931ce45cf310e799ce579eeb651ca3d845290ee77d93d53c8b94b134c616a322e234f3a289f3e8f3488f328c9f1e651c7d2d5c851663137faec679438b9434389aa87174bd5e2749706f1f477499354392247a966251c5c83491e6321d4a8ac5c8bb3c6985f49946e707711e752b99e49c2e4e28629c97888970fa43d7e6ae71454995e43899da52d4bc5c8bc2d298989d14a33d3a3dabc5290e48a9c4695269931445295364e85a3dfecb)
(br 116
(k 7 11 0x44431be457a56718a30ea938590e41d7665c9c918e3069b6aae0e2de064a457c1e16d726632c9f95f1739c9fc2d1578c4c0f7034d9964a44a54381a6c52b2d4e1d42be529b25699a7e81a46ab8589d2ac9b09726cab9f9414e8f303719231333ec4576ff)
(br 81
(k 8 12 0x10b45d1d2268aa16678a2c0cd34748ec2c29d9e4b94a8ac4e02e708110e89899962de161371718a46c8ce342c85a9a67c753af121e45da64cd15918812959647444a95c6295171373185be48590e4bc62c8d2942d5e5649796e83a471d8185c8f98ed1c9994f43a5298cbc16c8c9fc2e224845c93644ca456c55cefb2b64e5ce9fa064cc99a9cbb4068a444930d6e7272790b988a3f3f29610f5b4da172d8993313fa0a431f11a718b7235125293b2d29e9fc0daef3)
(br 67
(k 8 12 0x22aa72528ab2c7f8afa6cd389c045d89fa6e2657889b9d96f10892a92344495bfc935d90f1770729da61d480d14ff65be457d154d913405a7031564d53a49ca6bfc99c8d1519f2924d5e33e064fccb2bdce4f462a8f3940c5ca2698ca494c049c95d51dfe4e6266b93f16eb3cbd13a2ac62e51398cce22fb14b9494b29e222345dd0c46c6439d3a3ca6c53d4e5db4d7214f111a680c0d2f0abaca5e90c7dae1a452e731113a3da6b1f136e70cf499764dcb626f3)
(br 60
(k 8 12 0x33d1d19e979562748ba6c8f48596ff0add7e2645596a3a1626d13454cb80860e27154050b33e06e71764e51e49939126cf2b267c2d235789ca8e5ba031d8188eabccb22a9b7387507d5b956bb1570b4042dd5e5c9fecf88bec4cc93c7d2223eab42cfb579011febb42d1f4d99653429e4e4c5367523b1733e5ef912f40d115391e23c9ca7b1f16353c4503485ae50499a4267c45fe2ec234f641a9c4da4e26f3)
(k 8 12 0x9b40ce7216889cf3f1f63e93622233e3afb49abd2d14e6b8b77fa5af315e0e367a5d962229726aaf419761c7173fd111113ab9d0b23ef34d85293a4b9f4af26c4d95e4097c678b79fa5a4b9dd261a648abc3ba9c20df69f0f65b91f789c6538bb79a6c739e24767e25293bed5e85a5a31d2d4fde69327c4c486067c91f27f03202f93ec32d2997a42918e90b242e72165d996f91a7031cefb1671cf2f5384bc7c88a9c4f54e67b9cf9a2bcd7209b97c0c4761665bc4a7a16f92066792927e9373a4655bed07579212429789f26e22fb14e8fa1611b1147e7a29e5ef36b9574b4a59418a8cb4851580b9c0f8836b8af5b844abdce63bec18ebe32e3a4fe4626d5985885abc9d8bbc446976499365b94b19f1b4fc3ecb51f4bbce266b))))))
(br 82
(br 78
(br 95
(k 7 10 0x1ce4b25b0b1ce2bc7740ce785a8c3f8632347f7d92922b254443f9152fa66169306f79a2221d0b818610ea491fc73499451cc7f2367517dce9b1f27d91b49a067987f24c7d12688a0d0385aac21e8a81831c5dee3de168487ba0c7326dcecb)
(k 8 14 0x3ba2c5162273b4c7984fa0d8aa90f169881a0c7b175e63fc1246d17506f310343a161cdced35ca9c538fe1ec3f31e2221d1331cfb3b8871732f10ef342e0610ea70ba378f63b8feb9206c773a6c2171f2688bb130b3b89b42e060c29b3eca3c2dcea30a344d0b3fdce1f48f7d8d328c73a3deecb24c858751745227c5d0ea872a90312785bdc8744d26224858f7131f27da1c858913d91e538e63eba5a62968722633d0e39bec318e64d4f64790ef70ffa2a72e9658e92267b20e65a270b07797a4685bed46af20e7da063e47f32d03418ff246570e18195e7f8a94b622659ed1712d47c9a49be50e1bc7d1ae3e906af28a53c0c9326d1132c4d965d2ab))
(br 84
(k 8 14 0xee8b2065758a9b19e42d267987d11b40cfe459e69b32cbb2119649857a0c976283ba6d8f1315615efb3ccea44cf33ed2624cd71fed33cd8a11362a6d036789b4243d9572d34cfb22d0371a1c1de1638d367d8571fc1fde6789f68f5592d42c459ae20d3647a16f313f88a3a91a4eaebed8a65a8c1a506132833a913132831e642e5a7f80851bc4fb0d239d063da12f362996bf0bf3d8f31a67b42c62bed0640c2bd8a834590b24e22cfb88a3ec551881a0d2628c40dfe67a1641abd96f7)
(br 72
(k 8 13 0x34c9321c2588b43a261dbcc9a88b32cc228c8b1ecd344816c7098dfecb5383d90e73becf73fd176287b1f68b34d1711270a2ea325237a2e838590344d1b11573bec6ba524cc2d26af0af1e31f4499622a2bd04ac9ec47caa69be50e112fb0d221de2a73fc27a4e4228a7111f81b84ff1fce32427ca8a3aa7ad32523c63a24dae7fc2dd2ab1c229de6519f66591a3cc1949a7f2368d49889bec1b90992932a6bcd8a06f1711a17e8af33e5ee2bd1b1c24fd327b8f779a53211261fd3265a4a81c5616bf)
(br 54
(br 144
(k 7 13 0x830f37094d1eead6985f5598a97069a9d0e3b859404f709270b3c7fc2cab29d063e8e134c124eb0b2ad26af1263b8fb2fc773f91a4192342d1162a8c7b897a1679ab54639c33ce76290113bec81a261eefb40ea70b57893bed0b558ad1d2cf658308b2871ce5597457ba54e8b)
(k 8 12 0xc70fe55b4c5c97e22cab40498c2d472d1162b5a63dc8b51b9c3d916558e38d9f625a89a8cc7858a318b31475a6930930e72b172cb1ecab4b97e21c939c2cb14ed32ac54df6558e944e1670a4d5e3dcf90d38baacfb48ce71c27b15e157312bd4f47c2d4617c658e753cbc97a46819cea31a6919fe54e171324e34dfe94a724a4cf8598af714642d5ee945c541e68b079a2d4e65cbcba25c29da6ad31465abdee14ef315e4bd06fb0a757b4ce3106539c6ab1ee2e5a6938af70b2d0e38479b1c973157e34cf345c39df6799fc2accb389e68991a93196cf19645d1f55b8c919e68bb154709))
(br 120
(k 7 10 0x4dab4a7242ab2b24f936e70ab969262ad0b2fce6c717e45c43bcd36092f73a4936987b18e8755a5c3a8c235cab1323495449968455a685ab5ce8b0935f8859c62a4b58a4750921673c5418a8d84917450895c889558935692346cb4c2a324e48d5648cab39c8745da619f237d849e438112d3e9848e9323a92616af)
(k 8 12 0x1c4578b451d5e5fda41d64a10e518b4e222cba4bc048992fa6a4b292aa3ee9a9492f210af7c8d77b9ce39e262ac69abdff3925e1d5ee89a4244c4e5ce859d516ad25e439ee21c4d9c67f638cb0cb1367156a1cbf4b83aab4b92345d10353b15161016788a9c4fead2fc20c7156b144d2e54626c81a9cf7156498872fc933cce6c71a6658d34397e79a5c2e8cb1ee7d5c89f39c3a89e7b95d1d568a73dd8a8b19632cc621c933898a29da6af15a4d91e11c8f2ac7f38c7b26ce21f6ad18e9b46a8cc309))))))
(br 98
(br 87
(k 8 15 0x12181a169b27e455a634c6999e8ac4d218093925a9c9b480a2b4533c4591224d22509154dc8606e721639d162b7173fd0b5dbdc2a68ad0626514ad8614bc4d1b8b95b0753da2e43b4c1254d89a0ebb91883975899d61667bc414d22439462744d6469124cbe21323454811468b274a91468729a97a52859ce910ad42e7e8aa9a93368949b4425453a90ea91457088343a469d1c21c66a9791594a463848e93523a6a44f63fd1528af14752922a8ece5111261cf394450642c7fd351189a6e0ece1474bb214483cc84a104945454cdb09508849b54521d3a8303cc8506206264ea6c3c939485ce438a91e49d97a4d9efb)
(br 84
(k 7 13 0x41a9c44e2e42dee8191f0aa594db09798f70923da85fe8e820b4c8b1edce911ce34d2325e28646958f6f3848f12ed1133d231eee714624ca33699e3d916f324667bee261ac4bb4c90aedfe8725a2449f21da67d9e65f89f10efb51916216f341cfb49b5c40c7f739c60d21d29a1e47a751425d04930a74f63fc3cb9d2e42c50a6e08b73cbe62f323afb3fc9b9f6274797392e7fc4d9e9b)
(br 72
(k 7 13 0x296f342d033ec89a0679a84849397991342489bc507498369bc9327c7b49484bcd42bb1ce23e9b788242794da26e7819461264db9c45a2b037d9451426d1e29b0e65146951942897987d9ec978490339c38c839ca85eeb70b8c2de2595fe2163849b49917032628eb4dce39c84c0c0f52681884a4ce736cc5e6a7)
(k 8 12 0x4244c9e236843d129b13696a6516b70f233cf7848d7789fea701bcf3154d8a727e6d07973c5523385160a17fb8ce11e239cea10f89a06e73ca6d2ead06127d1a3851f4c88aa12733854288aec7b9ae708fb8a84ca4c80c0c283590f646b843d86ba0cc5e72d3c83ccaa690f3709b441df679ab47186117e7b798a71e6fb36a36124b44b90e710da2ea2445d098f826c8c6933e5a8d78a8c3cd3645c24de6d75189f24c87089a05a644cff67a6c288f326cde2850e4fa8d5a1aed328c919ae7f9c28490940ce15147739cf6f30c61067b7990320715739e29b53849c247991a49a6c24e8a1de5a7fa2ae114645d26424e18f8f33de227fa1d769d))))
(br 78
(br 138
(k 8 16 0x2ec154b2cb19655976738f945d2351c24508a12aca728cbb1f6a1a46cb40e120e728a6393ab4bb4be26871a63e50b49b5c21d967d92644d358592732c931430b3fd7614265c9d093fce955a4447de27d92b3ecd77ca26818a111350ab4ab7f85144c978afc4e8a2bf1317612ad73a6c4a4da4d5463326d22e3de26a31fe3e4da4bc99c9d3551e04aa2ac630c64d9f6a3849910f63aa6d1919469a467f9368b904568ad504621cf173e67255a29171fe379071910689c2c1d4be7ccd47b22e739f6899fe9b48abc9187ba1691a66bb29ad32264cbec859f27da8d5e3fe0651d2349c9a91391bc4f714d3abfc85c5d96b910b4cc6597257cbc5cc4dfe34c55c6426e521ed5355c0dd2e1)
(br 162
(br 58
(k 8 14 0x14719aeca0b8c538575dbdc709262ee2e1c2af29dfe24cbf799564bc718575dbfcf30ae53bdcbf989b4659525f911539565786b31c4dabcab7fa5c9ea2622257996877d85d9dd034bde62edd32304ba6c82579112bc385f6572350e32c8cabc468637daedee54cf774b3c7f9033ee5e40de638d0115657bec6397655bcd0e0775cbce263fc67abdee749ec6591fad9033ecbf9fa4634c659a6977b888c4c26e26fb40c7d996f767b9c4d93d3a5423a49b4257626d7e5748897ee75c891a564daec5fbec9e8fb43b4d5ef9)
(br 50
(k 7 12 0xbb2fc8bbdc5dbfc4ca2633ccb5697e3a556265527d1327988d47d76284e9559969119640ce724ccb5690949d5632d1a699010ff91b2c933e576870539774b4387720cc72b65ee1055ba4b38da44bee661f73f226028f9ee3ec4d632f73a59eaf)
(k 8 16 0x12f3f15e918c7679cefb07b3b9267399e2b43dae47d24626f31725595e67be4699766794e57bdc1694d98479a04a9a68bb468cf2bf110f91e75f4da4e809a7952265189b5fa348b2511a2e446bdcff3ee22748698f779b9d1132caf384ab3a52e143173ece140c2b68288bfc8188b146fb36b9c7b9465f91a5dbcc519e674aac39d2f4391f3ed462ee26749c6445ee7b9f8ab15fb2bfc4ce2259606f317e2e4ffb29119abde6228e5fbec8f93347cee2fe22f31fee939e4605f7dcbc20de67d95e0f6f3445371328c4767288ba44c9135d95a5193542596f767851c44718cf50aec80afc4cca6ab26e5f873958877dabdf255)))
(br 146
(k 7 11 0x20c44662f314128655ba5fe47c9fc0c43b9de68388726c28e4eaf35cff39df3390a92bcaa3cc79906b244d0b0554dbe66280901159234aaf95ccb44ccaa1dc5fa4caf32ce7488bb2cf1f44d3332ccf5c8e316549ccccb9887b262932bc91c7ce7146cf8ebc4a590738de28099e0e74d9527b18e51b3d432fde67f8932bc43946cf47c43b8df309)
(k 8 15 0x48c67a82f125e85a4e1f494d2ce97f8ab391e60f70124729a5923247295f99e71c244fc799ce159c8a96b95941e4e29a4bcf448976e9216a692f2f7f9c291839e534b1fe798e173cf49131e1222331136f325e73996ff564248aa98bdc8f8912e646998b924ccb13242c72af39e7a49ccb98bc4978c715e49b08fb32ccf48d13142f33e69b09b29d421e7d898496b83d956f3709f2226970c7899aef33dd27283232e5071aef92a8cf35c679ce4bc4c8987922273a8e0e17663c4d9efb14633c91899aef70bb2ad222adae146cf2ae3af99c84903565942579948d8e77d8cf798838999628c41aedef391c639caba5ef33dd2e3cc7bbed1329ca36783f9ee75194557cab61232d311278f9ce578752be9a3525e1147ca455e52d56266450151a9d573390f23cd0b5f9760d4358eacb5c81ecc69157a65e335))))
(br 138
(k 8 13 0x6909f41838d96a3438e745956711a65152f4b9f275132514a09c4aa05b519744d91384a623d4089710ee73e50b28a90abc4b926658a0c4dce85972493abc4595063285d0af4fa0c2aa2c5787a933894509b84a8cb91134d9467d9ee85abd0226c424ff41a5c8f24c858e973a2c33df6459964dabcea612124a4ffb28f914d7cc2481bfcfe33d2339c659f6ff4263215ecb3ece72ac7da468b996a319657a4e4e4ac49bec8b29cab5b897a4d4112e55bfd23212e76987505545bfc34abc2beaa15e8bb2ae6166d14623e4e406261697c9a74d0977fd052d4d47fa729a885c4cffa095702196ff45c12a830b4d57238cd311681c2d174d43c5034d95355e26e79887fd3426d9673be52d48c969f632d2d7ccd61279)
(br 58
(k 8 13 0x1e46595ef90b6498794bd8ecf1e65d5ee31d5712f8092b7b9ff45554aa4e42acd5013ca5c3c93d739f238420ccb34a1d132a6979cef7a29b426cc76788f9552e14e5c93680c0caf3c83fdc646c6b699569726442e068b10e679c235e169336c844d8a2a5cd32d8d325ef33e50b4988710ef96588f1f4870afa9d2e69a6dce25ee73e41ac2d2157bc448d06678d31c2cb5395e40c47cd6e30d2709fed32bc7bb2d2e21c819ce7ba5d1648442dc2349ac57bdca58e733df645a1d2621cff1fe47de61e5ce970e38089339de610e697fb3d36a9)
(k 8 14 0x1351c6194da4b497d1662a90719568a929ee29d4598bc47888d26c789e6938f92d0db218588499474a1290e35c65e4bcd15ee1799caa449c852526a7d9fe1272f3def309679843e8f72b3399aa4a7f8651ce431460564a3ecf39ab3c3dcaa974be124251d36ca4328f32a856dce554b83ccf284895c4ca3679565a18f0910ea99284caa52114e5503cd368d9ace328c872829a9098b9ff5b2aa5c1953508d4b946551b61212f659aca310e9b24d52cfa2c053d)))))))
(br 98
(br 120
(br 150
(k 8 14 0xaf0a925ca9a8c632dcaf918bb7989dab443aecbf2dcaf8bc4c2b4eb8985967f1346c3bbade64fc046b9465d92327c4eaecaf11335846ab5d65da8e2e34caf7399f070a33dc52d5b51c4c8aa0ed32eca991aeb8b85793446d1450d5eeb33cb724a6162698a0ea34d64644d2328d3545c9ea4b2f79c24568bb3e8b711313267312b5364ec44a0e91d5c83a26a333d5e2bc988564ee6d56a8ccf5289b0be6057eb3a8c9d92944a46af33dd70b)
(br 158
(k 7 12 0xaf27657c5457835c852989bec8f867bae465444e90b29798b7454f33adcf0f11569a26799433ccfb5b92b539d65d87d09790a563da7f130d2489d71557bfc579671f68b4ac9f9d87d09b9892775cec4c6cacf90820a6c4693a913ac899767d089b9cfa48abe530b0a38f9f68d88da777d1f7657f92755c67ced134ade64ecb4aaf3f14e519b43bbad1515241b3e1709)
(k 8 13 0x4dad50129d0919e4257641d092035d2774d5494d0e2bf5296d45d0139c486764a6ba24dd70b579f4ac8d78b87d938af28d4d948b3abcad8afb6a16129d0a342a7610a9b2ec8f7fa02798bb2450903dc4d6e515769b11f87a0e2ee12a319e73a9c38a951a26c7b17e3cd173fcef3b0c61e6775d8f34d9093dc7c5aa12931a68b96a48d4633d173fdd6af17e0c6eb5794ee74e8ff2622de265f1a61ad470725309091a2e8724d46739feeb116908715190ea556c9457885106b5b694a3dc429273b14a8fd74da12b1726292a9a52a4c850e944d25488d344cfb518cf48ca9a5f1775abc898872bd1375b9d3a51571102ced041e6a220652a0a625d252504daa52761d681579232469f42d355b15)))
(br 132
(br 142
(k 8 12 0x46d0b2162dcaba4e073f2362fe070722e5b94ae312aff12a9d8b1288951ae2456e7b918af2fc718ee22b3b9ba8d4a27cbb26e94a8e0e16e8b2449d20c4be42a293aaf67bec2762e0ef235f81be3e9d5d89dbec9bc8c8fc2ce32068f9c69bc5d4647c8f26c1c63e95a5c836780f53abb24a61672a92b5267f82e9f42d916711523bc8f529847f92e47937499e4196da4e4fa34a444887928cf6528ba4197e49a755eeb)
(br 150
(k 8 15 0x35c55e1679bbc17ea5368b142bac9d9117b8cf758519d7374ed5b17f2b2ec7b79881cae4650e16731766989528c91b4dee2ae6bc2c57846a8caf9cc5c95a4b23758eb1d76d34d232eccf2167b28a67cade68f0da8187b0df030ad8997685a8dee14a9b2eca306a4bd0b52afde62caaf0e18fa2e3548c9192bb28919ec591dd765fa14399539199f250f2ad75a745d9312ee228585d9074fcec25da6485764ad6e45c8c5bab610d77177b88bc2c2950b9cacab148cbb7590b16e9b2950f4ad230f6bb0b1ae93b42e7e8ba8de6e3)
(br 158
(br 117
(k 7 12 0x92906cf2164d62ea3252bf25e4942fecb2f798bb17ed728e16106cf7f91319e51963738ba8422ee35d90f38d0b51892bcc875f9df3b17b549c238d138b8bf252a32ee171f226978d785a36272e34a456cdd1b2762e77a4c9788f54c8344e2e4bd1744e5228d1320e164ad254ddfeaf)
(k 8 13 0x1132a6a334c9ba2ee30e352815e6d5293125d2f54b4c8daee227086d14e57a94e385bbc4ee221eca9c4459e530b9f8af4ec9d07b9786d498d34fc443993a57c2d4a5b8af1594d927371364ec4cb293a8367bec4889514357a0df6223155d84fa2afb69856a6c9f2ca8ba56a126e2a64a4acec33e4298a57112edc6ff1de5f9625385b252a31f437a767e08549922b725ea312a44d4238c8f5193a56945274ff46d2b53cc4da08b2764a4449377a56a712624d22bf0e67193a8ba8d4a1368527649a8c56a84a50da3ea4497a74489194ea2695a9d9ef3))
(br 154
(k 8 13 0x4945f9cc294e2650d2611e6792daa2c44798870e67592ebf518e32faa324d624fa1428828a14eb33d621361913620ee33ce236d5494a2a441bac91222246523bd1e39db55e7d216798e311af30e3137479c6a342baeae3cc8a94ad324ceb0e627cf39baa69490b45dc6a39d8ef11b6794afb22e48e1654d0eeb4a55ead176164799290b5697e55cbb176a3244bf4987b0ef1a9845d99e77c9428ccaad2fd4242c41e72f72763dca39cbec85841c9646eb5787b0e328e4685bdd0133c0f745918af67a16fb246514f6f31262bb3b5d95a5f92f42d230a2919ed5eeb4293138c71bbc28a1f3dbcc3fa5e51a26fb256229d)
(k 8 14 0x5c457ca47f99d94974ca898df56d262252a35797e852e97d22ef79c8f728afb88a741b56244c719ef174a47bbfc2189d2ec2ee2ad107719c29197d1a6550859da06cf798a30eb0b3cc934ed2f7591138c4885f9233f48cf619c9340d9ef316e53976ff0ff0e6bf5095a3c839c8d470bf42ca52f51bad1a0f70b057b3e522873b8582feaea3a1d1f4dcd733e46eb38c26854afca32ec93758872359e184489dd4a33c468f2a7244d73dbcd3b25)))))
(br 128
(br 150
(k 8 11 0x11340cbb2a71b12e24c9fc2d5e5290eef226226af2945fa268b8188389d4b93f1369945474a533c428974ec4d36e716e44d264bd134d8791324fbdd7644d46e11462ee2627440c4d291c25489d51d34f646d9e0c22312747aa54af315e51858ab40da04f2909212c49b9e685a8c439e6bf3989790ebb0f2af2fc9b88d4793a89a8dc21aca1a3c358774e92f44d294991eaf0f392aec8587d739e69b23a8fa0e8991944de685a8d6aeb)
(br 138
(k 7 12 0xff236899fe7d9d60bf51916a52c4db4d1d615e75cd5414091e528f78b841bec97a429b7fab45793b3ddc22ee2e26f1326dfe54cf72a695bad1740e5e49c57a6cd32da21e6b1305d5fbadce9d0e72055a40ce72bc934449b5a8b72bc9b95aeb39c73bfcf227cff16749a3e89baca89d6899f669b9d3b1d)
(k 8 13 0x28dd6ad2daa6c847089b28dd6839452da412bae146ad43fcf60c2f35b4e7147451e4ff758a688728e8a6152a7445d0b4288f0a347bac9b0d34f9764d8e7759f552484248cf3aca35d0e17d9e624c44d26cf28dd64d9a6ad1d68d5a8f7104289d6b50bf799f62831f39dd75122623ee129b1329e8ca3e89cccf63ed1328d4a13779c7c5fb9d0f75d153b3529a5ecb3975d62ca4be36eb3eca3a89031df3f236cf5342b4e24a8cf19f7b3ebae8a4fceb1a67d9611c27b01f57b9cff75d44a692a40d7e8997651897abc9315ea375d153a1f6cf24e174714a962eb1f61acef9f8bb24c3b962af19e4991aa375d149f8cf28c3ca4dd7515a9070eb3287b8d9fe3ed5e49aa47d8eb39e6e3ad4d7f9e6431d)))
(br 116
(br 138
(k 8 12 0x5344594671a94a6c4d2d2bc27496a275346cbf42d76e104e5269d858a371888a94af699764ec54c96cdd47170afaac2dd657c7193775a176d15e25527558ec1c276761a4a6c7e462b45bc2e522764eabe2226b131379a836d16521ce76af73893cec5bb9d11065a293761d3a40abc698ebec978790b770a2e2bdd6899b69a4c54d236e14a65a85840abc85a6c45a955a2fc9d926a544ce11c2498eb8b8fb2269b7392585abc859ce52a9d3b03)
(k 8 12 0x16911b9c87dd155d5ac64106da20e42d22af29a71a7cfa247131c257c1c71c2c9b5694b211c69b9ee15e9d2449d9ce5f7d94e127292324ee16fb3dc7390a5d9375794eff9088315f3b16d36b84e317669852c841255e9d26df6136fb38dff4588cf43ad3a26c5a94a8d2765462e85a4642dd69d8188d27a46912b519e578f645dd62faa6d15769d7fc949497607a9b489377593b48c56b3ca51ecb0a9a67a45f615efb0a3579265dc1c534a6abdf623e49aec466f2af83a467239c37abc931264a5f6a28b3a26af7f9c69190c74778b516ad309f88aec4ea8caf89822e976987b519271309f88a3abb0892d62eeb838ef07b3ec4c2362e58bac7584ea8cb71ca6c25e360e6b51d6851c65240911136e74eabe072d))
(k 8 13 0x3eca329a8513619e4a0da4ba349489b9c9f67ab514e5da5e3ee2651a0e1b4f72d4af29ca30d677a37459ea744188589f89aedee39e0626c4c94615e26852269d79cb4428af9e8af9293d1229ec6c3d9f625efb222f342e7a9d9c92515efb15e42bfe422547f9394467a8d0ff3ed6a36ab42edfe595f639c3dd9e91bee6a9da2913226eb113518835dbdc7b8a32fdd698bce5b1914b51a425f8aea5a90c2dde3bc5b94ea2a44899d6b5256898af759de9d20ea38191b19e4f94633c40ce52157a444bd5e4dd074f8734d8af51ad451976226cf28d262049caa2834dd453bd5e9d7dc748ea5e4762644c41a6eaf0b55197f07759532749da1689a8c36a562151fa9a3621496a051b89a22bb7b892a0ccf1d6899132be7a3ad134ea6ca786789aedff15)))))
(br 138
(br 86
(br 124
(br 77
(k 8 13 0xb11629719e43a8cc704a4a88722cea2e90239d46164aaf1106498593aad48e8ada3a35408b11d36d15f3f98f093a9729d10e3a93b3a47194d505d67fe04d227a5b9ac4f4cb99a1ca35c8751ae7f24ca35289e9ac9521c57cd67584a149b9fe2bf631d33b26e8f94374a0381348a313d92bfcfb286a39679b8871967520baeda4f4758a6d0cd781a3685c9475a072b3eca1c7e1225aeb43d331571f39caaa0295c0e3a79)
(br 81
(k 7 14 0x75c7c4ebec7da3e21487065a1e3e7dc247d93b7194ed70e34393eeba19c49d88b6b843a133b4748bc7cd77188fc2596475f650d0f3ece7276a1c7d2f0d317759fca98cf24e6e23e24cb73b276eb2ce9eaadc69193d1729d08575a86509fc18e6ea3a4df72710a40c67bac36aacd22c49d29d731935e45d274264a7493b7da330b)
(k 8 12 0x1172766b8498c64650ea745c0c9e93d678509cec72bd162148733caf49bec1ad8e6b878b5c67bed2b398ff31c25d9f37419271ac83232af35d26eb10e23c37cbd8e23e7fa36cf4b83c9fd0b1c4849d6859fe9da153e5b475c7467c24a542d264248712a24dae7f85b84a14c72d56ee33021a63a6b834ad57252843c0ca124c49b5cb95888ea4c3c9372e63e52a5a970fe9d9e8b52751d35dd2ab09375a1e5a9014dd2b47c439d629452a7d0a1c68fcf52f3dd2f43388cf4f4b13dca724e32254ab24e1625c1a53eeb04bc7e128711f4393eb942cff2acfecb)))
(br 120
(k 8 13 0x2dc989a675c5c6589d57bfca51f629d96698899c4d312e45ade462ac75a0e8fd4e2e5708365a261fda61c47b9d2d39187bcad373a4d7147074c62e9f10e5b8405c669d362e3ac69a144da4e69b2dff2f1d63fd170d669a74a75789726c6f286ab3ad1734e3e3ec718de8b13d558eb4f92a7f6593d47c4aa3e194d7010d74867614b67a38a52bea6fb49c746594644c63bae4e16c5194e49a95a65b8cb0868fb4d1b4ac848879454e80927134db9c57828abca1cec9b31ccb7d852d04368a3b6ca493a832183828b2cb8cb465abe5622d211329d94b5111db3d062644c1fd5626495499cf1d9e87f14a408ea4f94196a144db9ca72ac22d4a21536930995c8a74db2e630b)
(br 116
(k 7 11 0x8b1ced309f91b8c3588ba6f3b71931475a623ad75595724c4dc969fe6b1775c1c43883ceceb26e2e28c45946af03594f3b89a6dcf0316226aeb294b791849bacaf26d1f2de3a20c28caa5babc46cc728a6ca573bec81913041dc663034d855c1dd62751b578a8cd54a4c44e956fb8e93126c45abd1d1466793b24cfb36a96530b)
(br 132
(k 8 13 0x4ec9b13589c0426e2613675296e28ec0c96a064de2e49d3d7fb8c519132543f98eb10fe73a16a352885ce531514858a558ca458d353d0c62ad6257e7a40d6739d0b51c74da4d45adcf451ce8ecf4b131d9efb06b518979cf03458a3276b77192b48cff39da62bccf2d65b946e77d898c5c73cd54d0b2979cf29658a315e6bdc445ca436bee16f7175af88fc5ea28ca4685a264dd2f11fa8c5c2c6bb23a681a60f4347c545632b19e49cdca8a872f14a36a6e47caf3ccf63a287074dc96a6f174bc50e5f232330b26e5d5f6838fb89b9e6aeb)
(k 7 13 0xc2167a0d0d7223e4ee3256147457d93b4d8a2abc93bed1f8993d137348ab3550489a3e7dd15d63ec89b1d4ae71a67192134d333593726ce30b9a0b2caba1890b2ca6a142de9aa0abce77dbfc81a9e5193b0feeb32cab40ece41c55a0c9b3fccb0a39d99645875d9d2f96926e3a18a3146559c66326cd32c51e26c49956eb8f865c9d3731d1f2bce709f239cf3b23e73a775123657b3c3caddf71d)))))
(br 78
(br 112
(k 8 15 0x41c698a388c0413683a8e06af2ce20c9babe5647ca684d906af95cbca3819271ce49d47670d620e86137038fcbd3d80a1629a88aacb91569da6a8b9274c46bb3a8e0e47c81ae435ad626eb24e69a06658759a665c64a1c065e50ceb32cada864bd9673c04d79e8cb0855ca6c508c733a02bb89bfc42a06202a75a90757883c0d1348c8b28689c2d4629c419a621e4696cac37aea429271325e1ee471f5dbdc0deb551842c4d1f23c33a9d760c2bba8ceb31c4cda65193354dd695abca9977579429da568fa22ab838d30dea303d308f29b194285961ee6e28d4e39d0b4ac52cbd06af25257d4f41d2b3d9072eea70f69ba984da9e168faae06e9)
(br 116
(k 8 14 0x5552d13b39ccf7c9ef5d29a8395d889f6515118e94d474a529caf4f5f26323a23ae317efb17f035288bc0dae658a297e55a5af94a51d445d67f196285f6838a149c3ed3bb28baaf738559f6eb44cd79187595f6d29a0db3b2bdd745142558ab40caea85d6a287b20d5e49a45f3190ab48cf9475ae1cc1fe2e8929c8352820d6b0341cfb1f31d1f31757b4c262ab83a7a5fa8650a0624ca72adae2ac51976285566f488a31066594eb5057518de1b494a2e7f49afccf20632c6f24cb2ab528a9a524e49d9d729544ab6d11e1cd0a3686f2665941a944acde911563ee531d57c2c8e9114398e20d13738ab1568ba770b226e77896d075aaabe451d69585fdb4b198c449486faa93155a1f0b0b5112a357b9e0614275db42adae8b906539ce91266419d6a51d65794e40dce87d149e8af9cc75f29b)
(br 124
(br 158
(k 7 15 0x1d621c6a8f2545da6c7511ea524449df6bf12647c9112a875d86127288c7435a45564d1f6294fb58b9c4d875d1c6b4883a9fd0b849a6a123eb92563fd1f4add691873a6df6938a14acfb85895c5cff3ec8b9f7451e5a6af17626dd63f8fb09284aecb1a2869abd4a1241ad765198c759fcb98d70b0b2359ae57b4c4386b3aa6d7285)
(k 8 14 0x24c81946b92aca126626e069390a5897246ca3a54e721d2349e9e1725592739d4658d9e6efb24e9a909a18e74b6a2a28a15151d25e5fae4f7a69535a5891d657d3434dae5d95f390afb48fb9aa9a9cc46db2b15142a728e852cd54124e42d4433c87938b92acfe2124d255374dbcc7c8e903ba8aecb49bd1447f025e4c23ccd6222bcb92c49a94b2d4295134c579354ad14328eb26d0a215a630ae69b01282246a225a24ae50aa28951261911f5a9563ad7e5183557a445d95e1250ab9a6c64939ae5c8af34ca0c2c419af032065b491759ae8497295b390b14fc1acea1a6c7fa2e8595691b5d1f5894d117bea9aa2d0428e165cd0b39d361726b69da65e0a155c6c88bac27767359ae12341a1c0c73c8c4eebb0b47d7f25))
(br 120
(k 8 16 0xaf0f75a98c5f8b9659fd3d26a6993634c89a6d35578d45f84251f48aac9f2ec8734c9ba6d9626cba89b52afdce32ca323e89a6cd325645cfb4aeeb0b57974295461cceb245761229332ceb146e75f8a31fc899465f9ee43b2d721546314e859f6a33ac8f57a64c99174983dbacd357a262e414e337fa6cd349d965f8849fe52a6d2734dcf250eb988a32630b3ed4a25e73a6d0b11226d0b84a8d5e26ccb2bc9ac8c518a369c5c32d7e5791751c2d7285)
(br 132
(k 8 14 0x2ec8e89b9ec9f42d1d9ebfc4d85fb2e022c4145368ca16bf41c5fc4e06e72469d9198195353457cd54325f19659c618c579ff194b5695d8ada8c5798967c65691fd3185bdca3a86a891d9e849ac4bf0515d95e5fd149ba46a3428e74f43f936898f785ca428cb18ea7b439c840c3d962478cc8c2c4ff1d2bc9b3fd3da684fe7b5f2fcb39629e97f351eea3a769598f0b88becbc9f6b3a0e27a859b94d89a8622e97cd5430e649996536a2a1ac4ab12573afcfe27b4d0739db9c4d70689a4b232865f441d348f2f8c88cb5c92afce325f138595328f0b44c5f9fe8e9573747c8ecac2e86395a9a8fc5c238a65783f338d62bcf6498832bd5345d5f37cbd36eb)
(k 8 14 0x32cd3031b2c855ca4e6bb8c194c64d9c607b9d89b97b8cc0a7cf75c95e2ac1ec9f95a5f352bb1f758b9554ab17e5c95f5d93c4426d7638c47aee764f458b4e22266fb3ac9b578a188771c945c941aec9d96ff26aa8875d54fb5449a95e7f9a689906da206af3fc5895e9aa22eb3ec1895f4290f40e229ba288f1f62ac9caa9357da769b52b9c99b122fd324bc35db69a264b38abba93399a095538cab0937d8fe97a7a73cd457972d30fb559fe979ce9b888d30be490eb44d3d318453fa5e4d4aa9926c39dd67f93b2ad174d976a31d))))))
(br 82
(br 54
(br 105
(k 7 11 0x4dc96cacb144cfb095d16ba3c4f99684da08a315f09a6de42cf2d958932c5f68fa0f55146444a7215725a92629d63311fe2bd173fe1215e5a65b2b1fe25d56e37ccf47d903539110b23f94e719f35d5356a46d291269ea9c6525562e9)
(k 8 13 0x8fc45791e3413a446e0222dd633dd2116931fdf755302b49674aef298847c05414c52a59cf1aacb48ea223ec88cc6127cd747f9f68fa5642465bdc4263afb3fcc74d2425361228f812d28bd049d9558bdc6023acb88a5477ccf44195e5d4993a5165352d0cb7b9c7091267fa2f01252e91d242be4c622ca7284932fc8319e7fbac4391e2657eab3f92d0fe83087759f6a329c67a2e849d238cb129df2cb1032da36658bf4a5f69327a1f6718ff098e89728c4ba4df2ab38d0cb69472ae562566228c899f6f10bf2beaa9cba63a257211d3294b541129588e95f93255cc6ba12b5797e8f2e4e31f60a5f2ab46e7b0b106106cf75841abd2623d07255461373fd9eaf65896c2c80baccb3a57e20e5fbad56e1))
(br 142
(k 7 12 0x4f49512a1851e29d227317e539364a9ec155e21a485bc5d2890c23c6da329394494e5f8494a9324f5d27f16209555b3c1ecaa897888b0e28926cc223d6a15c2bce24ab3c15f0b37a3e31a2441a9d2228c9b0c24aac463afc4797e9089174aacfe5d0af2a8f10615cb8c933d8af2865198ef144863afc424fb78a8c95236e94f4fe2fc8fbc457c2424d565787f8fba5224d)
(br 150
(k 8 15 0x13d0b951c945197e5b4a8ad3254e54d30a248095117e51dd64a173519ea14b3a54aa85fa2428d5e65a0e8f2ad0138cc23dc70a3d6a0528f284b10f7709f2891129b1f2e34287f4a844d9c449461fe16bf2167b99eaf789745f8b90ab3fafcf744c2aabc448b924a8de21ee55871a5cf6711e23c54628ce6890d72ace2449427f308a31c4f71a56a28cd71e2831c27cad41f2874d8f142d0151ae4a10e6708eb39e023ad0b78afd0a4d)
(k 8 16 0x2bc57ac4818e346e2e889fe7d9fc809038b8b57fa6c8ba122bde27db4c2fccf7588b7ba02224ab7f8893dca73db84749277d9a634c425d67d9a6292768495e185d65a9a670a0353478af404f73ecd38d8f9214538cb20e02b50476594e478f97dabdfe46ce97191f216fb122ff08b30c055634cfb3ac3ad5e5a8bf7d93653c6c6b8833ecd329d5eff196e320226c4dc0509428f98fae49a9118091110ee17f81c52e917caac9b3d))))
(br 142
(k 7 11 0x31d541e5c3391013c880add1238522650f1388e6478ab28d4d3c455851e75e271448f11123e69a9cde424aa3014c5023d14e1c4b74446f448ab2033d47839202af385266d0e1479012028f0479c6029b3c8eb19657bc48fbe5225d19e7d9f28089b28dce1a7013ed0322626ea254503136e7809c39d388e33ee9a3e672535551629a96e4f5370112b75b862295)
(k 8 15 0x1a6811023c457a7d063fd3622693ba52a690e3539560c6f729d5e1d64abe4fb4da4415e062ad0344dfe226a32bdee75b844adf23ac7cbfcd31d2afa28e92daf9444ff1f28ca54d249c4291934d2af95c84abfc44d46f73a5c223ea690a0d321462af748e3452223c52ab69a488cc4215f24aae48c8933a66e28dae95b86ba6d10a44447abceb45dd24460240493708b94a8ab1ceaf3dc888830122618e9a7da62574cecd431d3646214e98592673bc414d2bce74dbfcf23fd2ae1268f74444d9044f8a1a549b789a4758cb2149b47de2910f229dee2fa95244af90629d5e73a6dfe8fb84bb3d1f23a4f24a82ebac9da22606067ba6a0c6eb26df2e9349270679a52a44824aacdaf95c90339e6228c2ea6c9713744c3593f2f75c0450c835192e4fbddc32d)))))
(br 90
(br 142
(br 128
(br 103
(k 7 11 0x1e48196e8d276718eb41a7c1cd622a4890aa8d35846e2632e066b3ea5c8d91b3c8eb14acb58a3c4ecbb27696bacee156b938496bae0673a54858cb40d0b5294340c35c7d134ddd653a8c2a454a55137591352830904953e8e11f4f2930f22267d4b8a516ea314671448eb46d133ed26af)
(br 117
(k 7 11 0x11f206aea8c528e21ad0b7885d54dd561206949117f8af05e9b7385b1ae5798d3e15e63196e315e4a8f24d9243cd45275f18e5d95e4b437a8e160f6a31455191e6b7387d28a4aa744a92d979ad3e235132c2792547d49b84478cb4b8fb0ef0b23e3ed0747cd6e735d4649cd72167d9c6a32bd3e38d071129719429546773ed273b26649d1f2d895282971e6069e844a8c248f2b1578b11e4838ce3c99526ab)
(k 8 13 0x3ed2109371a067dd7c44d4628d9681927170fb51aac738e3ac90b09b49bbc8daaa92b8c69b9e7625e6b0e381a8d1f2c6522165dbc49291ee335e2e13685a3ee770877abc790e381a2249a548189777ac481a8d2155cfc55855926e305151926e7968e345c96974ad90c1c255ce818baac54b3fcc61c7459788d89b81d747d80ca56c34511fa5d4676146610c325136491c6659ce69a3f518b8ff26c368ca3eac49695e5ba8c49c9b2da5556f9)))
(br 124
(k 8 14 0x3ed251f681b3c41a4abb2071f1433ed4738d1f288a8aec96aa265b8c49512a8c7e2e20c9d0837d9769f29c488f29367cbc8f8bb0c6e3b3845de325535111d64893739448d31a6758915d936770fa34d36932ad3a38ca18cb072bb276562c32b71c5d0f1960d2bba5c1c9d926fb21e919d67192615d958bc7ea295286839f60b92bdf69d29d1799892bad9e13eb92664ce5a5451934c9b9dc5cfb13f759174dc0dc645c445125e45c995254ed74acac3392068bcb43f90f7594a5793653d463ea32f22bc999c73750d03b0888d864a3fd1f44487bbc7f93124c9519ae9170c27d1073ecdc93a5471db65a40d074dc9b8e383a07611a64d96e43ddf3122e4ce0657c94585d66755e4dc7e7247c4ae5a8f96c2562e932bc8388f7f88f1f4890ba8d8bb2ea2b1)
(k 8 12 0xa32548992a44c34a56a29309d13b3989a7a9092183bbc49875ce519484c225b1323eeb94a62256eb3bd1f1d69cc4c67a8d3b031518385595f1f113359472949889a4d76918d720649cc457c8c9f39c4dcf655a8e4f9ceeb253074e87b09d57a0cbb1114aa06ab028a75514a84ece62646e429367bec19d2657a3e0eb44d3a770ce2064a0f7233bc7c4e94e67b9c275ce919564a6ce1fca725ca3679decb878af0e74aa9c1564954e9565b3ca3aedfe12b6d1124ecc48f9deeb14a3ad3fc3ca4759438987f5448998c5c5787b9893d9194a7594655475a723ecf5678faac4f95e5387d9764232cfb2731f4a8af51b3e16f1)))
(br 150
(br 124
(br 92
(k 7 11 0xbb47d0f1de11b075d93b49e02679318fd2c80965b3901b4880b3c9d19e4f83ec04e355d9c924ac98c5c8519655ab6a29526685a32a889b2365320e0242ccf2ab17719038fcbc83898c1d7610f0f41c75c9e0250d0745e1641d192ce42c5dc60daab42c4ec5d2f8fa8c10343a768ba5d962869f5d95e45c8bc651f42d46f7)
(k 8 15 0x17516299c0c95a3e4ec3d5118b8faea275c61dcd33a563170de419565b98f0b13e0c69309a89085b1e7693a3c8b86365a6c975891726ed37b9030e6cb0c2d343845e4a83cec4e913310de217252a3318b9e6e35186d24a30a1d56a512b4668a49426e6e92d145159681d1d6232d9e77888d152746d2f8088cb2dee41c3b9de83cee1624e3eaf11a56d2b4d90327474a324dd3b17999253bd19131a3c450f2ad7645c9588d65a371949d9e40c23e232717551a5e679570f07b58c6e022ae8f12a97bbe163bc24dd23d9e623d9f3717621d3611b1742d26c70c242d174791777aae3e47c42c0428d9e59d570b48cb6a4a546328f88947d2a47cb6cde5e10b1926cbaa35622beb6a3527162a88fb1974c5dc6eb))
(br 128
(br 112
(k 7 14 0x1032871b2364bde75b2061de6d1ec9b4ae223be162de3e2e44dbce2692cfc439ee8985cc4d0b51956a52362ee26cf08f88a3e2cf2b47d0e2571b28f0b9e835abc972ec9f97885a6c87a3d4631c4eaec9726c31cfa2ca4c4ba3e9f92f639ae26eb)
(k 8 13 0x4851346c1ae265cb8c4291aeb0ab5c93e5054a6b9039788f0fb0346cbb07b3ec4cd31a6d77b88f27c9e94124a6c4698183a1f350c25ca36a2c6423e56899ae55c9c4bd2652d3e55bbdd71113f295079d9290b9368cb83cec9f99e52c4c94a0ed7718b9294a33336d14652d1e719af3b25e47a3e89946cf0395c9473d84941c4a8e4fa52aadd70b1114d81dca551cee1647c9fa6d076990b23e9d99e83ae5276589307b3b8d6a333c5290e49b2c528c7ad9129b89828d970f09f46a53072829ac7c27d9e4a546578e263c4c41c8f5193e899270b21e4ac35d0e268fa6dd6e71a644463d6cfab6a4e26ac719f2b26c8f9c73f899130938991ec747c6ba3f0311e20d8f2b7586ba8c972ac9e89d519629b22285a3d4af3))
(k 7 16 0x44c498937590b81bbc7591785bcc468f611b293ce264fe16f719e958cf739374ad1379875aad3115775aedde6b86bc64274fa6bc4c1ed3b317bc44708a36b81dce11767d88a745bb8d298989b46488888bad4d5853148d414eccc55a5e91c7c579968dbdc5d430d36328988d445d72909b898b175b8e0644c4ed0e499474a5564fc448189f232ab6b8e3898e34a499c45d71739e0ee9)))
(br 78
(k 8 13 0x32c35d575d4e42f8ab919ce24d29446ba2951139e8b0323254527988579bc8d18c574488d46c2bc2c659ce9b2ad4a2a6cb39d113d8cb22e9b136af2ed1142dd6ff11139d727f8ff1728d4496d839354a4b49e69de74ccc445461e81a5e9adb47995746ed2aea57591fe7992b4bcffcea227792b45759112b245f32312160ce3688da4ac8e73cd0e45d0b3cd475152c0493a0e29b3b39e368892713b4995f0b39c3ca171f0b999a4f111a64da1657dc642e3f03ae90349c23d26268a33ba9442e06ff22e23e167fabe722c475c5ce71c626d470304915f3b8ba364060673e74ad8614d9de75c468af91c652e3e2bae746d17808a32c693c7c67a46cb4c61e3ac919974b28e0e27a97b2cab2a6bb7f891b2c51b9d272bd1f3bc94a4e26f1)
(br 86
(k 6 10 0x10724ccf23e48c73c1d4e49bc46997d8f8d638cff3859e1e4a32548720e73a168da3c79a166b2baacaa31f75c04272952698d21d2f3a8b95648c8a7acd7602f9)
(k 8 16 0xff22e48448d45292bdfee92ca1d4b1aebe47c8915d9c6f115e48ceb12765a769fa367395eff749211fee18891113e70b3c4a89b54572eb2d25cea28da960240419d230f44de23ccc4c4445e365b4559c6a57fba41dcb22a28da96860a342a95af011ce899272370f48bc49b3d14a1cc2962ee31c649bae062662a8cb918f76d0a742d9671a949f136eb7f8eb1294f5214fceb88bcc26d4e5d9d6ff23307544cf7082d2e44d91b40d1f3dcfc5cb3c909730713633851a335d9f90b3c8cb41d1fa8a36eb05d53a36908e611e5d21d964989fb8c8f51a96022068dbacb949c5663646c3491252e6462488f35d0c240d0b75889286b17fa4f3914b1d6898ba069988bbfd624ce364442cc6e03457c97d27e7f8f98fc5c539d65d8eb48d9651c3c5d92671a4665c1c65936518d650d7649c4c3592a4f8cb0d6a7488e952c6de28d)))))
(br 86
(br 146
(br 120
(k 7 10 0x2947593d7cc7c8788eca4be39c8bc7d298387f4cdf241c4253649d4655c7dd69d22628c739464648cff838cb28df247c8b52a9c2ae3e47d238483ac860e65a5e22ca34bdf2e32767f851bccab529072ce4251d3cc8f4313b739fe8f25e8ec7dd701)
(br 132
(k 8 13 0xff206e713742c719e67a22ce31167913d2ba156240cf32aca5c2d3a55c58a161e5c68b11621cfe9d2bc38d624eb1c858797194ea313be4438e139d2615f0732c4d8e73cc4aa5eff23d0c87a567fa3c9d9571f8093b2771d10e276b32327aff71873cec89bcc9335c7395e753fca398e51aae16eb151859c6142d314e8b32d6280a3e4c51f0e2b11654634c1e6b14591c5947caf23c7389338dd679a8cc21c687196809c6a32ae6986339d967fac50b42a9441936059439c475a028fa354626c41926eb1d64db1c4b5e623d1f808b3cdc8f75a8cc228c8f1c6931c63fcea8754851a0c1bd42651063f8e6811ce7992f759d53a1d609d26cb26c799367c8837593c20d074995e11caf4d91e6b2c4809e62ba160fc6513d0b758e383a8d0acf)
(k 7 14 0x1074649684ec1d0b759e6538cb20c4fb9c8586f54b3c5190b1c6a96794d10b45141859c279cb487a3aa9485d647a18f31269dbacaf0754edd639d0a9d20e2cecf386167986952cb51e23aeb13719679d15d6a910e799c32d564d31d7218fc0435d6242c55ac94b48e6238c4dc0e3a0495c94b014f45c8b9b4ac44a86907365718e380842b5d627919e758589250a2acf240a765af9)))
(br 82
(k 7 12 0x2bc94a4c3ed1657c0426d8e2c52e0e5168f8b20eb9b9fccf2027da3ee3519561dea711e1a52ae30723892a930fb458474bac4cf3688b14e2347d2ec846987d459967599eb10e2738eb11f0b40e02658468fc632adf6a330c242129721655cb4b61dd1f216a327c80b9cab3a4fe132e75395e1467112a4860284a266d11380877484417d98526f1)
(br 74
(k 8 13 0xcf0e3a8be471835b3d3659c31ce34f8e5d655c04519161d7433ee020eba19f7013cc8426875cb60229e7a8fa161d69d8eb8fa17511c64d60e27dd7010eb38d2e45956b12a84b8d2539273d0e629cd30108b1f8c64984755ac4db0913d45e625944d86b25ca32dc7c7cb2dc62643caad4e424a8bad2644cab0d66d0fe49bae02f1136708ff26d4e4c46bbad074990367873b84fb0fe19546eb80aa467836a5c39ca2a312e0259e144ba9b1ccde1e43ed72e70cf154cacb4f875a06731f228dce9b32d021bc4d9e439b2c3bdc27ca1303558f90beeb1b4510be9b33d269d)
(k 8 14 0x5d47dc84e90eb14e167cbc45599e1ccf948ccf296eb5190733c1abec4985583ca6423e44fb2ceb1ae75a4d630912e25e3e58909719130d281b8ce72aca347ce99f91f09f7191b0938444c4ba648d3594658c04e9758830fa28ca74693b091212a4d65888d51937011f6e96785794655c050913a84963232120febcc25c6126e94e8732756215f2f44cb12aca1a6e8f87f73a8e02eb089a75f627ca3486027f849a426b0d6a32c48f84b3ccb452a2236023e88b1f48d588351f651c04ef0ca39caaeb3093b1ce3e6bb092023e419e9f2658e39c065a1c6b154473c04a784954f21ad0926e33df63accf24c33015491333d07058b3df638c67ac5d69ec2489a3e2aca38384acd6589469f0a332a4c811e4ab75c044256220c3b9954618cf29ebe53b35))))
(br 120
(k 8 14 0xd23fa6c85a269302d91695719f64e93b22e267389729da644d0125e8bb8c59c71c5e630b51ae43d8e61524ec2d367d89d07f8fa270b3ed463190927644c2d1b49afc7191b80895c2ccf12ae321e38cef3ece9858a3a8c9780cecd221731494e93ec4ac052642c71a02499129517223c1325ce21fd12a312e9f9a64eba63eab1567d9262fd138f88980875a0d9e538a344c4eca23a59e6917e779d27daae16af)
(br 132
(k 8 12 0x94956ef0fe5790653955152fb1721f5567f0ab77a9e425d063aa52614448aadc61450153a5426e061c48391eab759517c83f1d647aadc651c369fc51d729d206e37da8c42ca294a2e31885a0d563ace711f73a7406cab75c2cfe1deab5388da0648a16ef39c518af38922fb49afc9590331863658368ff4b93b4511f0f0c648d1ac711a15602a37189ba6c9524ccb1165798e5f9f4958e25366e80a3dd618c4f916e309f3ea3ed32367588b659a681a160ee8b2bc7f3ea4dde41c9ecdce313ec713e49aaa28c71719473fe7a80d7c51d39499fe85ca44dd16578651dd4663d341dd163999657b3df6b1)
(k 8 15 0x25285abc3988b7791a1de8b2e87f2fca74cc0428e3e32dc62af071de4f66b0b3fc538534489304d38d0cb2c2cbccd557391567fd15d2910b945c44aad465f89b234498e63f86c46d2657a063b9f6635895516d8895558433812c2559845f86a0825f94655c443be2399188af3093345206112ab39c7726c8f5180fdce891ce4c9657f518098143c88956fb136ff0cb448fb1c64dc7c7da4cd30c6cb58855106d342d5f3974a744c89b639461fc932adde136952be117111c5d6b12ac8b956bf196559f6a3a28bf28c1fcba5f95651926eba891b0fe49bac1b5263fa644f9555889b5597642a9))))))))))
(br 112
(br 90
(br 73
(br 124
(br 142
(k 7 13 0x5fb4c4cd363345166e96c9e027ebcc59cb39b9378b88ad9c80b353b4663eeb1554b60283a3e4a53347d3b515478cc0c646767a8f5969cf1b2864962e8d8307434796159c9c9da9f032fc92a869bc6e0234c4ab3c8dc060e5d4a8c0533203038fd2c94895819390ce9520d1f839de9b8cd1612b6bb332eb2d46c54d6799a375151602fb)
(br 138
(k 7 11 0x5fc6c46e9e5fc047fa1699a064b4b38dc647fa2e7b8a72fd2d31e1631c2eacc96a9abf8dc942ae4a94a7226e664652d81896c048cc94958dd0c2fe36999d62fd2746d1796bbc969355053b51dd65c5515847ba73418dc7c49d179d88f122ab2829b8186d20c1b5621b59a4195e51d9c2996651d06e9758ab29a12e72cd14d59afc9da6a2ce8e5fba4f733e3737)
(k 8 13 0x1552071f2b24ce6229e5f406528fa6f1b0958d91b0838cc0d170b38da33013ee8acd20e4e48bcde3efd1e617e3e7792910493d168e9d8948f79b93741963191671f819fa0b32ec644ebbc5997677c7cb59d27e8e98d8eb46e72a2cde2e47cad1f68318e1771a28cf74ea82ef8594b15b431ee13fbaca4ba46a6b190f24ea521948f5050a3350b19a58ca5359c820d957556c7c2ea8e1e48d1f59a0cb75215625694f50dee9b9475fc6e032d0bb31aeb1655764e7fc66024e54556c9bcb44b66ed31a13aa52eb8b9478394352d270c7468670f28da09a739063d96825d4559e4d3a59eefd0a32c455d2c2ecda46902bfa9893c7cef0da80afc772358f2d85818a8659a3452d2a7493747d633929650e035d0a1a3f0b5897151d532fa5f4b34180cb63725)))
(br 140
(br 127
(k 7 13 0x3ecaea367b25c56d4e7dbac9f8ad4f6029a95f7bacc599f60eeeb2b6a3c6ccf9a8b309d9bc0cfb137759f73f42c7dc85132d2adc6e7ac50f759a0e4e6269f99e56d451639bcfd077590729e83cee37251a68193f89a367b858893394e8cf06a854952746eba2ab252d3394d59a4945050b40c925d9e83cced1b40c8350cb394f4d81953c2c9f8839cc4e9b15)
(br 133
(k 7 13 0x25a999b51527e8face47d2da5bacf3394a6a0e759019fa2a999314fd7f8b0fb3dd3a18eef3947b89d77ab679cb4da4cd1d83a4a24ac7275d640c55bbe2b6f2ca3ae7a929750ba7b7294d0fb80cfe5a226f740e2b2928e3bdee4960f1b)
(br 121
(k 7 13 0x29cc73dc7bab64a44ed033698f652029f2c65a47e3a53a5c8da3e93896a3b0123640c933d3c97e7d88bcb53931c93c6e269089ac4c80a272d4dc8ba268dc95eeb32064f566ad9114b63e25b0189a36eb)
(k 8 13 0x8dba44d4b12b6768b94b8ebac4cc46c4dca4444764ecf13f27f072ce8a47e6e9ccedd64b43dc447796d4f5ca96cee3701147a5811a5dd2d9f2925b174de26096c4566cf51e36f72764ddd22374111e8d122166695690745669432ef4718f74cee2a22e5b4d37522e9ba0c446ca46c04b19688d2ba8dc449992da2cecbaa868987b9eca5ca28f3b4f51f05d4e89528e8a5d652e52ce41e7667a26eb8ec0c51d9a1ed1b2365a5dcb6d1c4b4d24f8f7459a89d4b43bc75406ca4b49d4f9390c49d46d16764f415b7767a762b82fa368f2d2b65992e89b94b19490144cb39de8fa8e83dbca3a769999e20e614ad163afb))))
(br 116
(k 8 13 0x2073d3ed1fa3b3427c8daedf64de0689cb485955819f629a6511b839039e9647942d8a25303252fb2ee5b2115528f03909214cd27888838b921122599472fd6c88cdc958da5a4a4ff46c7faee26f52764d60e1773b14b98bfe2629c90c1e161d69747ca0a6b078bbf4598a58895b759fa31cff1ea7fce6261d68d9fa98d0455b9cd30f74b85c94a3aaa6991b2a7137a814d771b34dee54c9da6aeb44e0e1644a4b39ba442acae3da0e0609eb9d1f53274ab0a7aaca61715)
(br 148
(br 128
(k 8 15 0x6a57d57467a0ead156519f4b30eb47966cd0da19b114e502089acd0740d955a15ae512e595ce2ba1623d0b9f9072d474fa6119a268fa1ad5a3d4cd2b4598635d2ea449a8ea2be759ea3a0f63b18c92accba5949eb94ad86bb295a1ae168dcb51d322428e7569918ed14445ea40c5facf1144d0b96da4c23156d5a473c945591304d743e93747c51c4c88c2cbfc88bb2d12dc8c748e8f685b3502394ae91396a15624905a2b47b2e8a723c9109a6146849428ad0baff31cea2b51b34c47cb431d3621d1e4191d1ec57358e4b2a3aae85990c675a4f734d9a4f4ad1765a493693511336cb448b34a532aa445cb392858907a2c96da46c67c4eba9a84ee36899f673a16e51ce85c967a05fe24bb5d2af758e95d0fa5547daa4bb752261f493612b61ac5d89a3e85ce65a59)
(k 8 15 0x19b5b29e22f30d7031ee3fe1629699bcd0b3fd3788a3b250b38a84dd2dca59d7613972a7a39e361ceb33165b110f71d505e613d495e654c989674b4b5cb11141c3c55ee2af152ea2835f55dcf1d043cc4a72631da5b96071318a16d90bfc9bbdceb8a8b144c90b9e3a56c1c21eb60ec658994d4f4899e6a3aaa51ca39bcb62228f0310b90a0d370afa7b4b50dce4b56e4b66f138ebec47da652c73a969e9219bc45e620e0e50c4457ed352cb38da5a8e8a7c8413d9fbceb654d07112429cc1c2fa431d395f641c8ebec7283ba5a9c99a0e831ee626429c94737818bfc6c61cce52e3633d539693a19dcf390ce5b52d90ace4ea9af307f8f74ba687b5365a4e824bfc9d9eb9453cd64b8249f4ca535024ea0e2dce78dc7626f5))
(br 84
(br 142
(k 7 12 0x29c66accd341cfb023988cf358be0da7707741c76657d865599371b0f588a064aa0e29cef256164189b2c459a7e8da5acd0d6958087721675405511361acf2599068dd2c3aa37371632d89b1c9b8be1b4339e5362352a1b4eb2cd06ab0d629cf65999e838eb1fa4b125404968d0eb4d9013bc969e974f24043f9065f4a93d1065f1f63ccfb80b34da8f)
(k 8 14 0x11b1ee6d22e1b6272d27683c944f67283a5b211554691f14526689d34db657a879d159a23d373fd0b3ac44f138d9292510b9290b8988f4ddf76596a361debb0f29f44c9510b47a0c690da7529c2697633672ff9ec448b90b92896c45f645c9ca430b8384141d33156fb4b48190379cde3e1e7650e59894b5d966ff21679b1e26fd13b6688bb36d22341651ae522244636cd22699a3efd9c88bbfc7aa229da6f1b9e88fbf66a45c8fcfca54cc8fb4c35c1c4e63e9d9feeb1d65f60f0b26e52e768f872a0f3ba0c6e4a3359911e12f377d967112ee5593b9fc2c1b58f1314a59867cecda3c90a85c6e5b01))
(br 156
(br 60
(k 8 14 0x13b14e9dc0d271768ac6c27b152831b7f94f27b1585c9496a664dd273fe2229e16255378b93b2233729e9ba2e3da6c4dd9a19e96b38dc0409fc751b9bc45e62bcd322f377e885b474b4de0613b7d26ea5bf475cb429dd615d66cd80c7c222eb455173ce0254c8ea3f414de064048fbad151539e99aaccb616ef05cd36c72ccb640d065b850bfd1b0de14dd659b1e8221ca9c5ca719e42de662c837e9eac72ceffa58771369d46c405d6c74c429bfdce2cd1b22a9b3ad039bc4c5348fc05ca4454d7a8a09d76716d73c4c5742ca6c862a4042964b80df64a40c49557210ea92a2e9da068fd2c5f697137e8af3ad3b47d0b20c8db4ce744c89cdc8fa26858915392a41d2e3b072764d454e6b13808ff8da163f53b908e719b1b3fd671cf1f0678f9139699f3741e2215c9b9ec9bacc4abac89b3ca8a769bc1e3afb)
(br 36
(k 8 14 0x11f24b0b203173fc81a16809018b91720f333acf30d70323afbb3a8ca9a361ac81a3e8d9862221c80b9e2e29f013ed1f3be161f6612067d9de6b8ecf4408a10bafd9292d7784dd43117d859c6c3391f2b91b3da168180b347e9f6929de26c658094eb120e4d4f646e828889b3ee3a31c67276165887b23af339cbbc2c8dbfd3b0fa3d8ee3a8b78e90e41a0f5308233d3a55c85d2d4139d8e5054b7f97f49d1f8de74a62dcb291bb4a6ae72628dd2c8fa4a8dd04368208453a49e365b836c2c9f20d8f2dad8ff131a5a6e96a827b1ca8ab9cb118e8d91fa0c760713)
(k 7 12 0x12523f1d3f436c2c7a88da3b032829aa3b07bc8bb40d174767a3f43ac1cfb3bd2585852abc3eb4e2b211378ba2a50cab85951216e52bc55b4d378390b7da8c284da31ca717653a3c9b2ad1a474969de430be83b4cfab116e314bb23ab78d91d12e25d4ba98f39ba164339467408a70cf729eb4b087370cf417f91d16c8e91b9b90c534a6e514a26d1a670d6208ba33cb58f13)))
(k 8 12 0x1030f389cb44f49ab9626fd22e8d859c6c31e169d9671396c044887da17557e83abf54d4f5cb2113e4de065d93528f414c5554860e2ec2ec2dde2048ddfe2646cbe87398b4199a5b613f603152aa9b955908cf41d37554fb9a8614dd159691b226e53f50b1464eaca4fcb4cd1065dc56625854f276b0cfd47554819f659cde03111f6236f326f172da2065b13495ea4d4a991759c96021531d72580c7cad8c73dc2c59c5c4b50263a63137e95d09d98b943d91398bf4cd26f2523eae8fd9bcf4799f61b5deaaa6e92cb62359)))))))
(br 85
(br 88
(k 8 13 0x3342c8b61c5ce48dea8ea32156068d12e8e896a1c73984379c45d4e8451152c9741a9b4799f6369a681a1cf219d4710b43cce5d1ce7abfd1a9b23e28dde7fa6a3f50721e38a02f51ae91c7d033bd0e0ce5d027438ce4d1c4878fb2ca0e8e97c91bbd1a1bc4fb9c7a8694fb5c1c5ce8f9ea2da068707a3890f809f2673bd367d05d30939389031bcf935c4d9f26727ce71527cbd4fa27c6920e8ca3e530d242c83c8e3e7399d0e474e506f33a0279c7c1c8ff549f2f506f4d94e729f674c0cf6952467fa0e2a49741e364a47ea2a8e9e41d91b8085d779f4951888e9f431a56759e7013f44392396c2cff2d91b42c8a98c75a0ea3202f37385d2028c85d1ee3a96a3416d1a710f31c66e7792a4b45b80a3a7d02f57de64f495c54b27293d464afcb60220e3116e3a798181763a338fb6ba021651d819e55e8f)
(br 78
(br 116
(k 7 11 0x83c8c918af3e5239cc7c9182e8b662174919c6524f622f51478c9413e5231f6838784dd070388cb44193d42c39d4cba3e90320e4dced1f04b81a3f2339c87865aac44f2216af06f94953919f285c0ce723e41c44c220c4e67688a53651060bf23444f62be1673974ae88341e7288a94e315)
(k 8 14 0x394fb3d4819eaa30a248815e068351880cb4f543a2a1071d454f510741840a631143cf547d0f4b0c22227b1f4d6174858a788a3e6143cf6724911a1753b48d2a519fe43a6a40c3d93e85d9c5785d81b94818779850f2d1c90b0f685b9421cc2206af40a8c1f4721ac41984bb3d3fc93190fd26883579ea3f44a91f20e5a8a984814388303557a0546f90ae938fb4660e739ae4751110e319f41fafb578a3819ae4e5ea7382d27c179441f99e2295b389593b8fbf491a3f3123e4044dc7e732d4d41aa0226e91bd4d72bd1f9cc7440e3a2bd0396c6491a0e858871fc5f19cfa1347b25b0b988f52d3015991d8fc46962027ac54fd10b8a9ea8092b47c73df62239cf53bcfb8ece47788aa9e068f88d88c667a21698c4488c642ce3220dde535f32d23e4b5318792313e8dcc622f54d49190f3ccd7404918fbf6b279))
(br 83
(br 60
(k 8 12 0x3d51142c4dc54918e740dfe7a9354e62211eff47c4dc2c47859419cb032ecf41850141e222724d2233d7a83da470b41c30a7b1120e8fa230192a348f91f8ca4a1d2ff88a06135759ff073e42c93d48c0e2a47d1149602cd11a4f93b22b237a891c552b4f50b56501819374c52321680cae221ec87a16a585f9199c959779aa16919f2918fbf479a0e7a9391257e93981d2ccd308cd19b392e62a3d477c2c1d7392ec0e7a5747eae4f939e031d)
(k 8 13 0x87043974cd9e88374a941c8d2859193d4ff39d03908550aaf53951539d0e23c80b4c529f2676688710b7e9ea551254d44ad34541ce3e6774a443a4c23e433a44e624466c64e2404f61192e8916684d56a1c2e9ed3d474d2950522e88713d3f905721faf907b2a9a633ba4e5309031d28e9ec83394b240d0108673919819d33f14a2e6222e5ea67389453f492a4610ce33f10e91d44d30eb889fe9199cd28d0ba7e8e50c249632694552a81))
(br 93
(k 6 10 0xfafb51a1c3f63e23a5d1ec8ec7cfa910ce28c8e21dae3ccb3becf935a340f72333ceb3e51a475228310187a3e77a364747fc6ca8c3c80c54623bc3e527859e72d3d43c8bbbcd0f1f3fcb68f)
(br 103
(k 7 13 0x41c7ea6a8ea4417d6635a3419cb673880b9e068f10120df61f68fa5e0685859a3441a3e7d9ea9139c4dcb64051d455ce8f3ccf4359033f4fb39d661592cbed032947dbfd234691d4b92b256f51077aa5afb0af48c0d0721091a360e4043cc0d0b47a8c81a460c781cad061d67cb9cf547863d448c95e88a470b46c52e761f26f8ea2291c0e0e222485394f5fa4463b1f2a64463a20d5f3546df695)
(k 8 14 0x46acc9f91d96a332b0b6ef26a2573f889338ebec14fb2cb67e4ed2d3363251ce78a9f253d3f51d154f63b0323a475ea24ecd4f65a818cd4753d88881a3459c768f1b05b408fb11a59e5a8e9b4f99fc2c297518e9662554b7e8f996a2a504b316ef94549766c7c8189742c3c9fa2a63a95b384ee8f253f5354447cc74afa593915ef966c1c2689b1f6779b6624c53d25b210b72552879c7cfb3bdf24cc35a8c8f20e0e46c7da375b09b3e9f68f90b518a966a9447d9a26e93c451d2971f3c9feb32164e4f540d111731da584d66c1c2063a1e64a8587aa3f39082ad96a36f98090f4b477cac9b8f92733d96c0c27ae73fc874d9470f973b351e51b4c39c2ea3cf31b20e598f98d89111b48cdc8381869c1e1677ba62a7f))))))
(br 93
(br 79
(k 8 13 0x7ea3c9b3bd13454464fd478f74d9de2e5131177facc468f98e8ff7ea9c8ebbcd22ccef3e47cbdd0f11e40972fd2dcef3b1fe1df153e90b216879672544dfaa123627626167133e51da09f608f74c544e9d2f98791b1a7153e4fb7fbd4879667985b1674b1fed33d50fad9193f4f522a74b4e56455de46c3ddcc7fb4c8d93a8e972204b97e9ff4b89947226a3acdf7110cf8da16798f342d1b7c8749ccd33dceb958f73acad91a5cbe4f34d95351c8ca02f92025c91ecf7d91b2ce7b9d25109a4ad1a4e9d250be43188f1dd464ea66eb778f61dc45536c70f646ae443a74284d62998a3d8cf1ecee818983d4fa8f0ee9d1fc88a2e7a9e67b9f62e6268d2227e9f255c7780911405193e5257ba05672d)
(br 67
(br 122
(k 7 14 0x79089bfe2a43c1f4add4cd2a0bfc34bccda174ae9e5f29b2525757289834ae4f23ea8c9e9fa9104d918fa24695a267dc450f45d0136aa4888ff3d853944a2c947fc3c739192d495f267a347da3e8a92b3ce1e174babe62e3a41deb66b9065d0b9879f28d91923446269d)
(k 8 12 0x4648091985a1e899d32511e1b53653c5415dee69bf4948515c8fd31c7da028f5490b35c1b5015cc4c399024797291bed464047e9f2c721e3e6168b86d8aae4f34d880be5133a4aca6b194ecb45ca26919e61ac2aa447c8e63e6468f568fd404f94554e455332a7133ed0b2023e572f34d85d3ec811bc36c8c247337e93f809013cd238c931247337c9353b1f1720768547842c8cf30da8329a8fa263cc6d3acff929f68d549231ee85a9c5cc4cf325a97a7efb518750aebfcd285869bfd0b3ccfb9f9b47e9ff1511e7fbad360fa4927a1dd1924872612621de3e466269584d7d9e43de5a7eae53b11))
(br 70
(k 8 13 0x2b242e32808a77cc948ea328790f28f257c89c9ca25ef98e99e778090b4ad1333d0f227237ecec6792f3e54e3f41f94ef32264bdfa7b33cba1ecfd0f6a79191d09b92a3b0124af93dc47bf4df1f09b18eeb85925485ee48ccf7d8b30b654a3c1293d54936b92048fa75fa46c1ddd70b166f324e37902cf808949de80a8c5c83ba3cb937a6cc70f28fa75f32d24e4b61e8988994647a36b32521be4a5c906f98b87c8de9d67883172fd11f0f1e6a713b1391bd44ad661f7233ac838591717e9b0ae8f1fc48d13599d6a73bde6102a70c7539e43d459bcd4eb921679a3623dee89aa4f7112263e4fd0f94d94e699d8d30f6a72749b889f60f6a9226a726c4da267b94eb343ccf3e5eaff)
(k 8 15 0xb3166119495ee81256ff31d067d9eaa11021f2a12267e9f7111eef541a741b48da16ad7b8851f2a13ecea3d9ea54a3c2cd1340a8c368d7518730de3ad3a7f9f53646c2d9430b15251b3c2747aa5a8e92df2f31ecff05d928e28c8ff1c413bf6be35e3b2347ac4a2a52898f91ee3f6a67ca047b9f689ca445626c711195a2e0bf3133d151ee26ff0ea03fc4e9a3ebd6523c8798c8ef1028d97c737ca15421ee830a94194e5f1fa20d5af905d549ed223d4f70f54b50a1cc5046741bfcdb3112d638837fa3715244214e610b33639f67fbe536b7))))
(br 77
(br 91
(k 7 11 0x40d130fa3ccd6454ea8ec043594d7d91f819ee79b143aac48995b22b334658a1ae4307d16ccd6224a8cc4c3d4fd89925ee534808ce4913f8a9ea7e9cb033cd4eff097808f95898a4063623ecd20210e6ec50f6b10859f9caa7819cc96a6e4543590af58987a9fa8ec4e02c7)
(br 82
(k 8 14 0x8510e9290a5345aff20246d0b9492d495f28f009a1cda3bae40b64b1862a22a6d1112a4daf7ae881c042e48f7ba168dc9469a725cc567a21481a3c8aa7b0142d9a750ff438f5184f642c42a5a617c8ff07b38a3dd240473a3c8192d85b1d523dc998fb38cb485887428e53a9743dc7b97a2e3ed1f7387389672cb6166d5c9fc4a49cbe48d22ae91250b3991524ad31f6f57f8cd1d27ca351f27251e027c9d2779f51eb125247c248b92e9d67a1ec739cd9a202ff2e5113a51aa71397a841c4c4cdea394f588984b12621c6220c27b2c4837aca4924e4610612e87b39d0b88cb4439ef1526609687234da3b8fe41867394f320ce2f55c849051ce65a4cc97ce5ea6120df22527110b8783b73c55d29d)
(br 79
(k 8 12 0x2cc3dae4468e747a36639171cef743cf53ec7aa5a1ce8fbf9727dbe473472263e4fd5898a46d138a8f31f2fb45d1543c63c4e022bcbaa3def3523646cd72cc7f808f37b98a46e166f2568d8ef858d326f151aef73150b29c7eb1cf64047ea9cf3758f31fc5c89247c042491e9bbdd671116610f253a8579ca75858699ec20a36b37b898bf47d588445fa7b3ad19538ad1f48d89a7b629012fb39464859a657bf46993999a168d9f62aff)
(br 67
(k 8 18 0x6b95bcc7998a7bc5c1acf979c7c30875316a70b04d1c84b24a6a338ea17c378a27d5091125a56dea40c3bc451f3d4f325ce79c9243ce06888ee1b436dbe17191ae35e5e45616455cee91ea51ca1a8e5a8aa6a8fbe4c24fc89a3efd1179fbd469a5af91a6859478184b738cf150672292d3ba3e29b2d81c644fcf625a831d66242e2b113ca747e898cae2e1eb2f22b0139e26564968fd406b32f2231714e95d1d1f8183d53a5197f2f7d8750d69d222a73dc92a3ef9798a7056a1f2d519b42765af920696c54e585ae44ce3e1d6e74544ba2af512fbabf62644d1f4544553a96c060617410cdb130a3cb5df3331480a2b0339616c7262445f63f52145519819432523958a8aa03132668ac0c8a90387a9672c2d8e4cc4c4f68ac4c4e6266ba56a1c0cf322281bad4e2ba274e536cfc3d53b313e435e66a9c55a6ff)
(br 70
(k 8 14 0x2cc29c675c8598c51ef313f81a16e712e7ca0622681a750129cf72070b3d8b33e45ca7a92c052173d644787aa3e8e29c7e11e4e94f470f7275661acb1275f3173191f0ce3b98f2f25a2171e8186b0ce3ba74314dac797d64f644c9e91396c0456603254849f93f3ae8f1d28e47501494daf9739744ad667587311e791a45994eb9798b30774e91e791a49729c258d380a167b94eb97387313d4b4c2e91d65dc63a7433a9c7528ae423dce6b98e7b867274c7539e4f7111f20612cbccb3809171cf472cd1f3be0628e163a45898a7921e6942ce60b3250d3176026b5c819030cb5ea7eba4b918a7a9033e501969fa1fa818d4f98ea16794e9bc9283d9295992e7cbd4fd4e87cb4d621ceb30f64320733628d78589f92ed70f388a3281accf97b894b9c9ea26631ea316267593d819ed4eff)
(k 7 12 0x4741dcc64b43f97479738a73d8d728c8d9fc9525c7b379cc2e8951d5ce3dcd719c7725caf3d87922612cfaa32bc490fa2547117e2e3db4cde31a742bca38aa1e05d0eb4731c0e2e28c8e9466f8585b03cafdf24b1ede68f0fe2747d1a6337387d22a2171581b5caf378f307f3de76d329c1f53d6b89553c0c81abcf6ff))))))
(br 89
(br 79
(k 8 14 0x222fd3d4899d6ff1392062241d1b7a84ec4519205f646c8993d7dba5fec526e39c9bbf6261ae3613796a37113f49ac843b9cf137db3c294818993746c57bacf58387ac4ceb7e93713b1b3adf20ff1b232eb7fc549683e9248d9c97214b9ca329d0ee579ea88c6c7313a3e91b469ceb93584ece5190e73eae473a2e2746b8995e6987f7da05460ee8d1f41dd111ae723e65a811a691668f545c4e89d57a5a73cd420d724dc53111bc939f7470751fc6b2d841bed175792f44cee811199ea262062aff07b5782d9be5a4b5154762219deb1b3cc0445cff79961092b91027b26a73879ae49d4c6234b898811028b94a5b0b632a84244b64551741abc40a26e73d445cb6ff958af25b134bdf645450c944687b2032744d032d22ef50e280972898633ce6ea5c4636f7)
(br 70
(br 103
(k 6 10 0x12b2bca453a04b931c3dcff9591d25a7bcae06204ff0772eae6265b13f8ca3e8e91d41cf7958f514eb9276267f9ec929fe819ee3952b96a3b1b07f5c85d2055a48d3a3985f529fefb)
(br 128
(k 7 12 0x3dca5a3f0327a35e5a9fc4c2b9af1b12e6987f9583fbd6361ac81be451bd4df1718a5151d12b408af2d2d86b9ee8fcb4fd12e2b94f1d819472e4792048f1ec2b92f1b7a8a92048f29d1b27410d4e4bae622f32229c911728f79e8812e43dc7c93c465a1f23cd84ad1c496c463a28c8f9eea792b9c6294e2a454c9622739ca8985b1ef1346deaff)
(k 8 14 0x297032063d4a32323a4760e4a6067cb9c40913948889e67aa8bcc3d9d640c7b444e594bfc889ea20719096985d25cbd47ca269ec7511396523f43d4563dce5190971ede6b903ddd65ef91363e9d0798e85198f137a92929c7a8e98b9d66f1138eb9d1146e0625c7b7da4a27517273130be478df1914634c4525798e514ef5495110eb5395a41c65fec52368985f4ac1dcae4e94e47d1f233d92b13b1311f1173847b952d29af9485253f429cd6514f68dc45e629c159eb1b15235eee799edfef7)))
(k 8 13 0x3eca1942830ba4ecee46cd69109615c7db9cf28f0ce7f8b91e425b2f81a0e4b5113d6267fa0d3a1f429e628d8592d9e51e4647ea2608f294bcc746ed65d20e898f91f6398dcd43e9139bbfd227b096738fb17415ef792ab52244d4e3dc97bd52d11395c55421ea831fc3d9061ed1b0befb2ecbc7d8793d8eef71ce4acf7134e8ad44d0151a047b8f7678f64ac66894b34eb012565162e7987b46dfe1ec54985cef707166a9c2d8fb2a673cadeecf478f50ca7f1cc099ec7b8f68aa022828f1fc7322a809ecbb3d22a40e0253b35222bc44e72f50ba5191e1bc96a7b1110241bd652491d63ec7b969ca3ec8f1edea73ae446dea134f78aa0ef927248ba53aa5)))
(br 81
(br 78
(k 8 17 0xbf131623787f79a3cd729c7c883c0d1e1e50739c73a3af9468a0ced154f9aca59015388ac8d0f6b87711da5c0e0e284953a44384f92622508be41c8781a0c6b22ae710ea70be79b5c14881249d277899ec48e6e2870345e321ce8f29e02405177790343c8887773c062627d194a4e74760eeb0779688745c7727e3221d4e20d1d3949dbf4f98385d1fa72a3b1109ee707e4f94a771be262bc9689f16f21a0c36873cc6f77c2c235e6235ce29497b5c773d891c4d0f3cca3a6b1927f0b09acbd2341c450e40519040cee6a529dc8e9f2e73d41e438ae4f674c453efb)
(br 92
(k 6 11 0x3cc379e70b14a4fbecad0d74f91114b017d85f3d8ef0e7839f69f0964f906405ca7da947b859fcb6830a544d13f889f6024662a44ceb3e4ef859ac3f4f61741abf616a7)
(br 71
(k 7 15 0x3148899f030d78b8ef223230d7468df0334e966b24e0eca705295d6239cfe6291d6792c8e8ba1af2d4fcf7469026b819a64fcec4386f27cf35889f0aa35b9d3780880a3ae73cd4e1cf012770345d9eeb14739dee25323474f358bec808a739d072794321cee6787cd0e2e4fd198190704ba1a0ee70a580a4a39e0e3b95c404961b55a25a4341a1c41d0a2d90773a7ea70b)
(k 8 12 0x20c58a8442d5a419428714e29e02798cf4193f21f2d294877d90756a142226b798bf206a79d88ba033750c73c1dd64fc8ec1d2d40e1610e7117ca509e837da34a28f629c12c7b83c0e76234ef14e5899e550f6469e5d613e3d91ac51e640e4639c9f9bac5f61dc8741ca714a83859cc3da2646461544f5495ee3ac89984531d6a71ad9e44c7cc951d858cf1ee539ec2bd9eeb1de4194f0b23a6b8a9133ec3edf27f0eb42d06cf0f9569394651a8ea9c2b48d8c8cd475f2969ae024047720c568ee7f07f4051a6b20e44cf73ad06cf0f91a51a5095e4388d75a9e5281))))
(br 105
(k 8 13 0x14d2028f11a3dc7b217233cd1ea525e25275858578092a8714a50ac44f49d8593d3f4fb1f248c049194b85885a3c59e2e47a0e5642df69d4384b2367b1f63953a871f248cee439fe9558abc5f86b10ef70fe830927c92943ac54216c830fb014891b0860f71d32ac4195f27f3dd2ab7216729d27a89d4ac3f9d27b91e4eb5c2188ba16433de56838a880c6c3093a0c243275072b2760e6b1969eafb7c91d13a7ba0c20dfe8d91b3fc8385a02d70b121cff9989d8593742d197bbec4a8b71013fd627b9de662229d3dd0141c4cf69f0fe4084f94ce60e641adc7ca7c4390243cf33f507404e64192e5620689b9c89a7c4188f738e53dcf9439fa8093f2b2d8146467ca3420ef53f4f99183a945013e5ce8711123b2b46646f328ab73591d24a8a944429faf910394972799f2a527e16a7)
(br 117
(br 65
(k 7 13 0x4b410f2d3588b9de89a1d3a62b1c819fe4b51914b2345d0722f1d4dd3a3fd8a50d073be16af0f640dfe4e9e61ec81c2c85256ff468fd4441d93d95bfd073bd0b21ea38cd4f64679c0d0e4550b2969ea2685a67112153ea724a49c9296b81a9e8649c53c0c57a5af911192bfe5615e9514e799b840e2294cbc4fc3d233fd377d89d2021ad2f2d28443c0e26cf)
(k 8 14 0x40c871f6951dc808a514a12d42b147b1c1ce79ac51e25480bcd1143afc42d62404d623d9e9f1224fdce1e4b10ad40a549d679e62524fc9b3d0ea48b349fab4fd1f2244ad268ee73a750e45423dce8790a8cb34ad2331d274fd4fa9c39df640c2548e298ee35bec315f67ea2281a5b134b83bc7c73a6e67891c0e3e8f27d8e1ac1de022fbed371cf072e4739254dd2b91a3d5e2a687079a5ca93a95f010a143b146395e43a1615f1d9184bcb4fd79ac57e42c25c92b9e6621e0687a3b0720e878e743cf3474773759c738e63f646204918ee063f5e71f21e3e44fc1cff3f666162fd91888b9c8ec8cff43e064451d79cac5466e26f1d3f502235724ad034050f27cf34ec4d4e7b))
(br 121
(k 8 14 0xfb3dc282a15b97c7b93a4f95b53be480a2213ef70c72750e5b9ae962ddf69742c808bf27cf9959f624aa785a9446e0225e32909fa8ea165c89d0b1218c540d0195a3c8ea3281a2255e16d763847aa44fe0223d8a870a92591f4651391ac4811628090131d0e3dd0b4797241a957e284951119190344519a69741e43cc94c588a06809f20f3394850343cf97aa34529116294b2471143dea9d099cae220c68389a1e9288d48e3efd1130fe224ec7a88e462c4d27cc754e7b)
(k 7 11 0x4049d1ee4ea227fa5c859ec4b53a2232f09f0b48d0e46432c44ff13a4465a809eca54fabc40d2d4b9297c86b4cc50a5b2312988a324cdfe87a06976289090396ca5eeb727a27c5cc744ccf74f93afd8892915a4ec760644c4ec444b96f1d16e4fc85ea267110b27ec8427e6b19404a18f63a96f1d5788510e8114a21cf74dd3aaf25e20935438d29742c51d0f43a4213e6e7ba164bd371a51989a7e5acf))))))))))
(br 102
(br 85
(br 88
(k 8 14 0x2cc3eed6f91f2a3c052313a3e4b612efb42d268395f1d08f3fe32235f27989332d1f29e03450f28791b43df2256cb1c6120674e9f4659e63205f8fc3c8492151ccb8cbfc7ca3e3495e47dce3ad398c90f42543070d21f59673942146872648b25c8f56becab3509fd1c9348e121b6021a487a1612e46599e4a90352a59650a34937e84391f2326691c1c166027995a4facdff2525643ca12ccb4a6f037590b0eb9aa46670fa34e72a0c3d1d7e89913791cac73a7287c7df24e440d393393e59c6450cf3257f881a736911f192a657cdef91264ed96ff42603150a19283cc942cc478ee4a53c25217f91d25337818294851d7d829e767925a2cd268d2b602e5)
(br 83
(k 8 15 0xad08abf5964564614acb2b4b77c9cf0f04263e694449d919a648c9aba5421e49da46fd12a529a6f92759673c1c39839d0d8e23c80cec9bcad664a49eced0720e4699bfc868938093b232a17f9532033b83a1e17f073fd0f8888b739230ce80b1c2749141e76b339e3eeb0fe3fce64989322c48cba4a4ca8a92a912947f5f94348c1a5223ac7b4a8954c9ca3ad0f4054a730f2194a548a4d8f0b232474f94894246459a74a12b68a1fc1c506c70761758e992a6a12d27c8b32e93a9ea462a31c5ba448e91d4052b5b9e48d4a8c70b24ccac4c88d59a0c38ab474a2a9ea3e7ca447cc054a4cc3ca2a84cad1d1379da23190a54891b2942dcb03)
(br 78
(k 8 12 0x3e429a3e8192342ceb50c1c949d27591f8091f40df272a6c2672b79a0226f4525439cf99ba5715819fe2072383a0c2f8974553614d2a3893e3e4ff08e5dd2324c0c94933249158593391c1c4451d4652399bed06af21a83929568a387b54e2ac77493320c8c92e84ab5f631c2a8ca52ca450d0348d8f157f872a5c54a9484c548cc1d1d80b2c75819ecae946541818a1d049f7f89bc0df211195bcc0de4e4658e4bbfc958cb20d8e5043f922572366f0320640c50e0e6e65c1e524a448c6d073fc38a1288a9493a227cc551d8088ca12fb404f30738a94a83be63eb3)
(br 73
(k 8 12 0x23275c6c46d6641bfc50d662944da466f031f2938495e68dacc59a36cb7f8488b7419e73781ca4295662cde614acb26e8cacdfe2954353c88a3337818e523c245cab326cbf286951965991ea58dc045691b464f94752a46d09529cafb29e3e5963e5011fe80b2d8e24e52abdf627f151e6954943f906a55fc2c3ad223cd528489924446d4139d224c8d62a4e426ef359aa46597e3ccfb40d66910f3599d2758717cab4ca216671157ca447cbcc9d8e24895263c054a1f63d1f68188eabdf2670675bbcceb2b52b1f)
(k 8 12 0x2cc9711e468a0c94da4b8faa91962fca2be4ca166ff8a859ced0372a443e63e4cc83c2d1b47c95bed5e51d078198e9507facd1a1665d488cb1d71f4b48a5144592ea91d640d0e91234ca2133b40c59c45ca21a8196c799f2a0c7d11528a119650afcad16747dd69893339e0e69c9463b9450883109a3bcd0147d7ea5858e7095a0d033299ce517e7924e39cc7839fe8f92d2de063e4ff65a64389014d8ca478811c49159a9485a1e2a6b332e0e849fe256c781a862a7f)))))
(br 89
(br 73
(k 8 12 0x9cbaca2a2af910d44ccaf33dc89929435e6819064348fbf49f0e9a3bdc0b5354893eff0fd9287b86a6af320e6ea128e4b9f247c2751b0175a264d448c6dee15c9d31c569caa120e0631c9f2b4328ea2458a63a342c73775a269719629b3775a0dff1913b10148be636245ee0b63d9fc7946c971fa7b9f244d013e6369179afc47d3746d018e9ca46c62a368ecdc84a37271132d9118dc7de647c4ea5c476028cc9cb723e5a6128891d5152d80cde763151b4042c6b642677274ddfe2131d23b2d0ff848918c90186c9c4e62281a3284aa71f2729e91f0ea490de8a47d2275c6e8efb)
(br 79
(k 7 11 0x88c4cf33dcb4a127987322e9ebf4a3bfce53cc9a8733fe568dbde6ea111b628ff25d2222aeb15e4698425a453a509622745095f2b11b1b7bc6444cfd9e91726ef90feff2762a25692c5c2be8b1b13a50636488feff8094e2a68bcad133fdeed3)
(br 91
(k 7 12 0x3bafcd30fb5f86534e068fa94a717e28d62226571f6ff0d26529d525692b44cff276889eefb52a2c628797da6c1d4a769877315f62b4a70ca809eefb2024751353b4e061fcf707f549368cafc8da32fb8fa447f9f62b65a1e7013ed131c5158f9190fb2d246809f640c7cb64062297)
(br 70
(k 8 13 0x4b51f3e49d20e3a66e65a3f033f44e8405f68dcdcae53919395014adee63858cdca741c88a06f7919ec1d5623e53a6294b4adee46492b4e0224739065588754e98b1d2ab0137c5c4458a3dca144491b16563f44ec44f98f8f74253d0c788b14fd898c526ea147c948a97bc464a244c51524b8f68f23e4ba7428d115f92e5780bcc849a63f545919391222c4eb458c9f6445ca212538e991a842454f1934e4a4244ba4b19629192334529484a367d858a4b458ccec2a4fba294a92c4602ff)
(k 8 13 0x7b147173dcfd1ca4260232d3aff0f33fd47479464d4849fceb4ebeca38d30df2d8b8fb0e5475125b919190e21d55a697fa5c338ad379237284b916ad0fe1ee2ae57f89e92392c25e6a10f9297018b889227013d86523f2f25af93dde64dd4715e889371fe579ea8ec512d9b8af93a36a3a23011f31f3ddf625e7b246e922a86a0e95be51f25af73ec899478a86d589eeff698650da8b9e67f2523ce124dac4144e6379e645484bdd073fc913da2542a5)))))
(br 91
(br 125
(k 8 14 0x9b28291c6426622810fe26d1244c89a04a29cb1b40c32be5271f12a4b4812231b434ff09b3acbd1d4b96912ea94b5122361963a952eb2d47df243d272fb1b1025a481448ca54a732d4451f52c045552634ce522e3621290a333d7f936b110f868954651120689a691b21f2146496c450922220c8095f6997c3456c752e06596c44504f344c350125b09528990c673a5c9524448bcc2be3649c6b51e1a7ba2c5065a88a8e46c5)
(k 8 13 0x2fd013f48fa030f2d2e712680a8c588738a85062a969f295a6c3d9f29ba4628e9b95c650647451a86a720c455ee3fd4f2b18a21a43236939ba269587350d1b44dee21479075a18a24ad4a7353a6dcf0311623eef20c94c4ca596847d129b8790343439cdc3586b629ee58c4c4fe371f1574ae22849f247c948f24894ac586a6dce24cf74051314b2b47c12c6c730898e88fc34f7425ce4b5f29b5fbcc7fa96404296c3159588ac0c3ebfc86a2b010d64ac6b94bde260f64ed4701236f322251532f75f86324c40d018d9dd1301b6b6f345d2652d1b4b9ae3e16c98912529f235895c0caf291013de763e4f7252aaace8fc0e56359cc808e7959f235c354ed3))
(br 95
(br 73
(k 8 12 0x51c7ba031710111ae51d62e73b2c3a94728248c04e765c6c809fa7bc4ca2a8e8da1286a228e8a512a52cee02fb132295062647e98ea718ea53a91527f0d204a54a4f746c8aa328dbe5223f49f98a4aa8caf25286a96030b2160dac53961a0f27b25e2218b1b0e7294b53525e1252c31d8b133ec7392544d8e3161b0b3e5461c438a2484a268698e7b23644a12e705386a124950963c2c96a3e5152d8dbe54af3)
(br 82
(k 8 15 0x8920c398f9699460ae8944cd33dcc71720e26dd611f7ca0284a24a76589b1cdf6870b3a1b01879de8d8c57d9a618afb438ef3e4fb919ee7b0a31fe2a4554e112eb8391f7d9ee84b9c808199ec53658869f687a1da621ce706d99b1d364944b58e40c0491518891022b8c59690b2915e969cf0d41c2c2048f4d888c0441c2c853a91744c4365a8fa23012564d9070b3f8969338691f0127a99c7ca139c3b90d439368d9070b4485909b978f64b5cf0d05994c444da1616c24a84773dc258af3)
(k 8 13 0x39b4c48c731163cbac7caaed348a9c868f3808e78f92d44429e1a39eaa7525616a908ab4dfa12307759de0e6c57d929434eb3f499b1e1642c4290b3164b0d425e6a120e26dee1e7093ad8a23c929cd123f420de6f70ae63c2c4186b0f69732888bcd1e45c055225479c5c216521ad8f0b21626e91c251d445e6749f6c55187b11173a16918f90f6eb32caf2910b3db1d4e8d15e21ce719634d4243c7b51a262a454af0ee3d896a30a186915409fc868b2a0cc7549d6160a979a3d157b89b1ec1fd36f31de8590726675bce1aa362851c2c9588385a26444cb91c354e99)))
(br 87
(br 125
(k 8 12 0xa30d67ba2c274ae809ee418b125c95bdd07919eca9a8a2233386a428f86b1473311941a22f72c481c7e46870a5418e921a876284cc643ac45ee484a358b9c4e436c05626289d4048090e8399bfc88a5a4752714a4b50f334e89d2848910a3aa56992aa28e5aa547541868d34ad234444c9061073d4ac85197fc2c9f90eb392e9b877cdc77c9c88bde764b51f1a645c9cf7859212428c907390978c9f2ad21690a66e5475ce93)
(k 8 14 0x8093acb028a7596870ef85a4c3d8b15188390653a8c9b8594a7f93e41c1ee6e89274a71de40e5b0b2564f8f61ee32ff11228b19778834acad7f844a1dfb2365a847c9238392d809fa971fe475295193f11e42c9b869d34f1154dcdc369154dcac3d92b4852945c1e06e710e53886cad1d8592947d07112589276913a58883b9d4e43526225238fd14958a54188910f2b74c860646c1626d81a2f1927b0b10e478e75393e4192929e172b2460a29d29e8a8ec1c4f88332ca752c35f241ca72769327c8fa1b0b0ea9ba3eb17e90d28a9d22ab122452d0665963372520f69d9993346ca1588cb27e86a4a6b20e17077f91f0e495a1c8d8a0c7e2e53a4c7ca7c7b13a8f94e2a61a4ac2c25c4ea1e0e24e9f6591e49bfe02d3))
(br 88
(br 105
(k 8 16 0x9f25c4ed4e7da4c5390f3dc25c8d1795873a9e0e7988092679a6ca78f895a7c7c93e52a6c9741c7b32cfb23e475f681a4e6e731f241d014b8f94990b1ca932848385943cad2895272926e753880c0d2b23ef34dca43b87393e528de8f9cd361b439a6c80c7cfb4991f242fb44d2f1b1424dde67b89712f1d7da0e25a49bed2b7c93e26c37a5cf9454395f64da4e029d112116a105739cd7132268cbed2e194772247d24a8c8678aa4d96ff)
(br 101
(k 8 12 0x46c4d66689a7ca748cff0ff818e68f094c05258b8f6495fe22eeb1d6ff117a2926f98c8a31167e9297fd547d47c51e327ea1e8ea3e468d07b27e2a48d0309d85a471510e49c25de4953d26a9ec644f6464f91387c55fe02e8d6d3152465521485c25faa126e5188f3fc428caad475262b50e83bec399464f89f4948f7f89f1d622e468abfcfb8c89ea2a8393eff8491723299926519f72d266879298ca3f352362360e28e71266334509b8f86d26656999264fc55f2e7)
(k 8 12 0x43c4b895a0e8f404e6eb113919ce42cef2770775a2c758f31df375093b2970b40e3244c9f39485bcdce932329498e4dce70b6465fe7ea2e0624d368787fc3c1ed1a4bc8d1f0f29327c4ae461e61e42c8abfe32a122a479fe41d033e422e0e7fa071543ce649b9dd6a711e29c8f42862c6523396064052625aeb0d64046b63c4d2e4e44e61f1542525212fd13749612f35090f40c75a6a72c1d252124a5ca9ac4dce13c9aa4681a1e51d1f3721e8e9471ee129d465f6a3)))
(k 8 12 0x405131067991f9ba849489741875a354e85c8c77a5232e027989f28c9b85c3c10b899dd263da56479314d996e71de3bc9310aff29616146919ec4687b4cb9c50a6e52c8522c9173a4e0646448d1a3dc2c91a1c8c8a6c0cae2332b3dbfc9da263fe6e93025d0d534a4e64588ea42992471924e0621e4c96995c344883c81507197fb9dd6c5126106eb233037386955c7d9dea1276a50695087725df69327d464643a9069f3fcd306f519074fc2c8ca124c90739d3e7fa743fc16e12f97392ea70e57d8d3242fb4054a20c7fbece7758ef06989e3efb1f696a328bc052e64c4263ee72371923e40636fb7ca4d96ad)))))))
(br 114
(br 140
(br 78
(br 89
(k 7 11 0x101093a39ce91c0d1f18a8f9358099e48c80dec7da029155cab8ab1ed2249c0e7a790739e5f6245097998f2f04fc04f340d322459e4691d2072946d1131d271325e7d8e76783ec053e798c533d014a51aa30917393f44d1b3d83f444970791691179b9d3224612d33454693728b114f8fb26b6d20c1267a9ac4d26f7)
(k 8 14 0x790f6830cb85a22ef2170139c13701898cf818a179b14988a38382bc1c55c8ce742d0e4f86b4b99e1ce9b24ca33ed8aad08724df68192f1599193d85a5e87087858f683aac83a7c85946a58f6cf65abc2adde7b8a10ab85a5eef25efb4067e156f34349c8f31263336bee6244418d968fbec20d0e46bde461471326d2b67aec1dc7b69880a8cbb37a2a19723246e74181b9ad2e40d0702ec0e62f32960e6ee20ccb3ee83231ee4cdf687cbc7d90341a0e8aa1f0b20691946839237d996e74387db9c8325c455079ab2d3eb9))
(br 86
(k 8 15 0x2ed0b28c2ea4c51aac628c52dcbb798b77b873890adcb979a064adef6536cc44a9723ec1a51aa362899234a35d8f35599723404538b78f85b92fb291a9a9acb2a4e024a44f9455bae5ee24680beca344d8a97146558ab135a293351c059640c39a1aa362c1c799090e741bec46c0d8a43486c8513499562349da2697a8a6b28c8f8081adce8d0bab70c29f1063ce3647a4deeb32362462646e164b89eb2d2b1070b0d697acc4d5225dc4c41d1765a26a380883156970cba2894b2cab11a444688d40a1655a8e06cf)
(br 92
(k 7 12 0x40caf12a9f2cc146fb5b93d12f154c92d4f89a9664592e7d0ba851564c87d409b6026b10e204ab5190b4d8671465b1de7d9b4854c93ebb10e2dde6a70854d81ed0a9b0da954391d1f70d1ce42da66d1f53223aaf2ed3e75)
(br 76
(k 7 11 0x4543ec041d59e8a94580abc8f91f3dc80bed2e40c49cee2a9188fc0d9eb70cb2359e1379ec0d4e1d44f4ea46cdc7d8752826d4b91b1b7b91b08acd522639f431e5a49e7aa2a5e6d28a55a3602b30a38a850acde6455457b83e86d3ac8ca39eeb37d96f0fac746d4528a8d80aec46d034ba2a4d99e40d0d42d4e404fb5d9210b62352251cdc27d2e468bb1b47441b1c8d92f9b92140d0653c3566c5)
(k 8 12 0x3ec79c944edf6638f7277235d84daec4a4ae47a8caba5c0ca4489b1d664a545252a2c04f712688bcd4e8d1073ed2628a4708d819e6c553836d1481c755e1373ea04c75b861266a718f1513b9ea230116ecf55a549c8c78a9ee9b8ea3dc999676545475ae8f70fa6384d88d945b976595e67db165a16e0f703a29cc7b8755997e25d252556f1b2165f5f6ab9e86d2ca490f3b28538b3313aa161a28a5905942a22bf27e5150d91aec5daccc72ad1aa1)))))
(br 70
(br 89
(br 148
(k 7 13 0x47d1328d2d494549464be7e90c34798f346d218891b2b69cb9cd30a3adc8e26f524a1a626f729691a6e495ce86927092565046bd2e367b89793b4e5ce5789c042c4e7bda8a0af09518b2c24e7909ee2c4a924497a74ada5e48e765789bec498937d9a65550d0ba9c9469da6e56a23137395621b3791c0c4ee4a8d9091cf0d978e73d43ecad37909ee5950d1a681d3626ff)
(k 8 15 0x91c243f58e55e1a96c4c92926ff0a3888e74b5ea435097d93b505117f873a43133fc3cd330d12356c2525a8b148892322325799097d9fe4445fa5a88bcc519ce49c0d213fc5f91d51a5afb62849c7491945959233fe4b094b5634728e959397a8f54365a32caac0d1331e469b858a27237fb3c89955888791cf214c92f20751444fd44d522fe97a269bc75251f72125ac71f620eb19196b9799e49bf672514a5836c8e26fd2468ea5efb84c7c8387fc4dfa4dd0790a0623f233fc8fcdcadcb52588bdc44d1b9ca5a2c64a2ac4ec7dce47cfb4b493a7496c6e5e126bf34c9d0da5faac81a5689b9e224947dcbc97a37133ddff01))
(br 93
(k 8 15 0x3147d96938a22791a4992ac4b626a14945f9ee8990e6b98e7f92d5594e494f346c85cac5f94f1f3dc194964394e4ec4c55bfe9a7b10d85a369794b8fa4295a2e275258992544c84bf424d63011430d4745593350aab115f8a922244d6254afc8d9deab1263f6a2063c4c336988a865a4b4a88e3290934b43a50d348489990a5b3f7da2455b3c7d97e3da3e3b843bec3aa3c772fce21af0d1fe7bcac939eefb418a3256fd10efb47d96222a321219d1234a84aca52ad22e21dfa7f9eea99287b10e5b1fe990da54cc741a84ad13f43a74ab8bf35cf663a8e2723)
(br 95
(k 8 12 0x44c80901aca547e913968fb2ad01acac46918e3f5335898a31e3e7ba021e6c5222f7405468910195a361e68322c539ee809ecca32cb14051e43c1fd971155aa4919a6739f624c49a2248d42f3628a128afb8f87da374580c243ccb21ec9f8c791bcd0124d175188b1f689a4c8087338a5c85588ab28c73b2c32d129f9567b14679842971ef2354895a26f3226f721e2bb3b84becb4a9a0e887beeab01090922932cbd48fa02658857dc354b29)
(k 7 11 0x52bec52844d9f2981c3420672fd20e103293489799553012424353a20d9e24c0650e9d948952429b35ca0c1c48656a1a4a49bbca785b1c27f2909b9c9e499738971fe51b3e1e29c44d36cf0cf848b2a33cd5ac512e4a481a3d375191339cf54d92d3d453c0d568f8a722c931e617df6818fb41ce61447947a8d8a2da2329c49c2c51a561edde49894c8c9389bcc7a8a17794e49aad8eb1))))
(br 80
(br 132
(k 8 14 0x44d371461b434e070d41d1f44e9b1516233cb1918a8ac4cf95891a1c9524c56917bcac63f452aa126ba44c3fd633728afb113ae8b1aac8d3a5284519e811b55a2c4a3bed0748c408653692f48edb131a67dc7e9a2ec85a5f1f23f1341dfb392f22367eac68e12ead6289d8a94b67cd4449622fd158686d544c556a162cc8915158c8d7d17d91c2dfa67c9427cb19b9a6738d34de4a1a72f15b2b45c9bc7e064950b47d137e93713769c94bb7f8b11fa48c9d2b0a69b56262c6c9da165bc7df73d)
(br 156
(k 8 12 0x1d636aea9b314b45465b131655b4fa3de5a48c5bcb58a8f87b102492a4bb1669315e870f64a90e51a16ab4ec441249a22ee71fe56ee3231119b90b44cb191d342c51326ea38193723c59c6dee63cb4da26c7ba6e44c6f7f9563aacc4b492c71ea7b9febb3e8ab0ea5897635102498a35583f97cef22c4b5890e494ec5447d5a29d6e27488a46f75998e26497c447da47135d8bb2ad078586b23e8391f9b9371ff23899b426cb225d326391e7502136a5562fd)
(br 172
(k 7 11 0x2750f16e8b8bb18eb12a62687cb45dc941346d264320893ecb4998fe9d5485da74f713b4d137b2cb5253cc444c92d3ed134bc4b68ea88f72349d7625a81d447d95e5fa24518812647b79a06796285dcfd0f25a888e791c0d9e3145dbcc6597651bee170d)
(br 84
(k 6 9 0x7d1765bcc47fa1e24e3e45d3d42e82fd19e1fd5a0de4d429264bc329453a2463c90e5fd043ed765fcc4eb0d07f99e859f495b295d1fefd0cf2ee6248cbfa2c34ea1eeb32ed3b11)
(k 8 13 0x9ed343a9232c5fa176a6bf6a331166164eb110fa4e91514af59692d45cbf13a7e90b2386822c343519e52a149186388402fd9883e90ca526e1b69a3dd1396e442fc459354a428874e88122aab368662225a2760e34d237ac545b8bb2fd0b0d22e86a16fd23691a2e32a4913a858a9150f3b28b72fcea858684d67b1343dfb3107529e1a8a8ab4e9fa3fc499769d17efd9a92b2df232fe9a3dc7bc544fa242d96c44f3692064dcb6bfcfa2142c51fbccd5fa4ac7e99689c8ca28f39683acf64769868c727b2d09e9e45d90377da4db151469e8bb0bb3c9d42ecf251b148718a2dd766594f3db4c36821f54d12386937146899b4fda6a6a3e8b6c4d2b3150d96da62299)))))
(br 60
(br 78
(k 8 15 0x6f3f44cbccc732c7b23e445fe44d0b45d1b47e023fd2344dea1eb1b23e809fe8aa656632c42c0485a2b0321af55c8a30fe83a167f9dc12d2e1fd670324d62d30a340c48d968fa1c65a7d721ff3147493425763d497c0c919ea7fac47ba029f32c1d6368fa3a49e767ba4d66fb162564a09139aa7b014757247c48c55592b28496988cd436946435014ccf4148da63a1249a3e8e923475473959b9c4d9463cca3136868fd98a1d7207b2f91ea303fb4d729b58c3c419667d9012571533e063fc69c5459c6cc9afb234d44e566639631d43dea47495accb17390b23691acd96159988d6c71ceb343e22ab)
(br 88
(k 8 13 0x1368b224b916624d7e2e449afcfb4c52131d0a2fcfb116404fb34c45b9d360fe8b479d67a5d126166932681ae26a323c932fcbb07b173375193e4992e47bed0b2d10f25e36328f36391e3ec26df64bc7c4cbd45cc0ceb1d1122cdfe40d1e6383d8d48f1465391e972fc25d727fb4d0b0b70f6a35cbed0afd07117d6639c119234b4fb2dd1614d7dcb50eb9518771a66539d3d035348ee4b5ce3dae4818e759bfc2e60634aad2e47c7740ce72dc51c8742c9647d0b3789712f0f5b9254f5ceb910e3ed2eab2061a6e740e7aff4d91339c1a8f740d073bc964d91d7dc6ca08d769bfc4057e7789759aad266d)
(br 92
(k 7 11 0x1671514640d1b4ba2a59c051d07b42a9c6997612d5d845449b4495414c61a754d869224e71231a65d449766d215464954103b3d0f6879a63fe2a8553a1c519591ce98915120ba890ff152ecfa4a91542c92889479364b9b43f4d6951473580aac32dfa0c23f602972cc9ea25312ec87c54fa224fb2ccea9f)
(k 8 13 0x166930d240cfb5b89d9f681adc4db9ccf598598b70ec354e910d239d4e29d1b09b29b377ea04809f6ff31d6e455011038a99e34e027dadc67888cad074961644602c755a547992746d2d80848b9d8a1271f3ec3590d40d2ec5236cf0ab4ac7d47e067fc54418a325b398a99f015b89f18afb2021df15404fb3eaad7627a4f556cf11ebb27a969569323e3dcbb1ee678e67a127394848dbde2a7d05f368978a8fb4de3a34dfa6393d24efb869d47a9213fc245270d7d9134552112d639230d73b14368b73fda64349347df65b53d2f30d738c72ad1b96c0566991f65f8d32ecb32fd0f0fa5997e87996363ec5daccbf4790909e96da6bb13d2dacd253f5fe23ccf27c992621125b5d8875fa145b90b14eb748ccf2d8fe7ea1e2249b5f9d61a2dc47446e7b01598f53ed013bd765f9f556a9))))
(br 150
(br 84
(k 7 11 0xb3ccc045995111b5fc049d87b6121a1ecb4c057e69c450f44a945c87f5f976252f724c9a39c6f20ca69762dd7e7b8085d0ba5183d5fa949f44901116bf3f56267a141c90b3f8b713d529fc52a245b956b38097e00188afcb921c9f236b77b8bf40423d0e4c97c7e95688a24b35d86b15ae7166ab3dd9e7d)
(br 92
(k 8 14 0x4c97c5887d8553538a5c4b8a311f0b10ef725c3f947150d64bd0f014093d28d2139ca6885c8472349252acba87448b2ac2ac80113649a68ba92a2562434738115d8ff3d2724744b1506a17485d65655351f90a2444dfa8f9ee1956d585f6b111b9d96597a1640c05326d1562ac91956bb4c8c72ecb34f97e09944c2c42df6bb21673bdc598b33597644c054614635c04b2bdd1d2252e7d15e1ad3612e7f5185dafcd3136ad28c2021534a5d0e534b71771528e28e46ac92326d592ea2532246bb1fad32dc7b2027e87d855169703792e6b8990f42c7b48df66ba8d628509b429154583d0ab511ea494854621a44c9b81c549e8a0bed4639c519ee27011f6559a70b3f88522c4d8973ecfe85a8dee44cb315a972fcd310a21c8522cd3c58972144590b2136bed62a5)
(br 76
(k 7 15 0x1c8ef90cac5dbecc523687bd454e4239d8e40c4c5459e11236bed76428854858b0d1fa3f490c4c7a886975767ba2632e16119e8a32bc7a8f789acc34cab36aed1242865c0c4367af51eaf74bd138a8a310ae71768695afb0f73ec7a976283591efd3d4654545663663c4d63691ee2ecb1101699f662a06a62c480a8caf34e6e1f43d567152c63648c778a541a8c59ac556404ab2ec4bac58f39)
(k 8 13 0xf69316e4786d44c6b499249710222c59c04b12487dac9131370b3dcab0e2629762ee46125664852e67c345d8cb1ce656785b9c5661c52f0194ab47a8b38a96263956204f710255962a30ab80b1cb224c8790149b2c15d2e419a6b731c2487d2c902ab2ca18444e2a493f91315389a2e8d95d4149afc1c501368ad3d492b194a942425fa4d5e2bcbb4f81cafc9751881c7c90bec49865a6ac31317e34cdb012265f9f631d2e4798a4c422c8448556fd12e44d1b498c7a3c045d36da47e8c7899f64c41ebf4da62d6562216cb12381901435217d886da5ceb30f358b1c42d4690aac949297d840c4d2146dee2146389d8050b6980afd4a89))))
(br 160
(br 76
(k 8 12 0xc72568bce4a2a168f8516731f7d8b746c8fc5da65590787c0485862e14ba4ed0729b1f32d5a189a694b0b9e9073edfb211ea28c9569880b2d37156ef0d67bacd1f9e8ff4055d106ab17647cab819ee80a173d2e91720e6b62f670e73d566b129b2f246f71669191f69ad255cf53b1505dc84ea39c559eb218a9461663d1958a4e8953f48fbed0f173033d5621df150a9818fb348f67b1d2068a92f0ff62c8d2e2570142c578cb91aecb4b14930ea2dd6562997217d88dda41ac9fcad1f0aa1ca322a6294e79a3f2f14e28ac51fc761a527217388a906a30938ac85570d)
(br 84
(k 7 11 0x1795fac50b1262fcfb589d44aa74599252ac52cf4ba0cab92ecb12cd3a878b72cd5b010ca21c5190e7b13b2341ca514ebf42961159574bb2f0bb28a1c8094abf25ceb0d1f65997610eaf5f93a659262fd56fd)
(br 92
(k 8 11 0x1f64bc8469836b4cfb2cce74d9d4b08868a324854e21ea819ce1261a7f22a699667dac4daa513d2e82eadc9f294ab1e89090428a1cb72ac928ad288d2b136a54b687dac4a5908b11630b2d30114a58c569aae90114e1b47540515439154b87f1d54a1586a1459a065a4519e665a1683878cb3d4135631d2761bd5e6593f017d8a31fe22e3a3fe0242ac42e883c04921c91532d033d53928a1da621507294b3196f52ca14a5dc4c3451c75ce9d)
(k 8 13 0x23a311b428ab45364280a942cd62236b3808fd34cea5354a1b4ab3ec598b1455a67da3a714e9247da3a8692121abf4990e2fc690ca6d166ae8fb40e3a7558816e4934c342dccb7d907211461dc58acd2643a1e0b72cc852e7118a0d2971f6b34994e85a469156849a449e8b348869aec8facd62494e93913a5697514a443a852206d33ec9d3dce216ed35894d4357e490ab3687dc867a3ed5a3ed034061a5952ca559))))
(br 50
(br 170
(k 7 13 0x31c69a7d0b39cfb0f6859722e60240421572fd4a50d2125dab4158d35794e568fb42d761ed234d5315ca750f4b0ba8a911202a6a6a34e229db692548d31272fb2cd117e90f569110cb4e95248ca49986cbc454bb4c8fb2e4ba47c57c2cbb7ea525e48586862c250b2e447e5e85ca49956c845c8a715efd4a952bf1e685893485f65589734cfb0972eda649c053a34c3ed6667c255ab1)
(br 180
(k 8 14 0x121157150d32ae2a990cb2477d2ce5892f2c6dad38a9813d40ac447ba0284db68a7d8ff236f5444f74bd099aa74848fb2c4838b13dcfbb6a63219aab4bf04453a80ce6da4e511a29232ee623ec89aeccf43d2f9abf42291112f019797e13f51f1321a891117ea99890354d0b1a72f484a59271312ebf94c348d903589152172119e3da5e1b56250dee97918692029542440526214bab12a57e53c99a430716285cac97a16276bb7fc4c9da269591394a230125e909525fc35a61964cce50d424809ea6597244d3a85ca44c88516299b6c85f74d)
(br 190
(k 8 14 0xb942458979406120fb210cfada0309b6ac33526e9a9f685a2244c42a4ab127612173151233ed728915a4ed3284ac6434d1322fd8988880a3eb8ac4bf84856c7cf790d142b4958fd7b84ca76265f963799a8bf06b53379426269d8a9138687eaf256ae5092c50d2da7b9f68f962568ff86a64e7908839f7210b97dac5614340d6c27eafc7e8e75c85cc0cf33ed33138ed443161a4553a4cd854855a10e5d55ae742d15476c23dc84ab5214768a34cab17213afb2feee549ec52da67dc2e9a584933ec2250a224a92ed3442ab454933a891fa6923a2a1e9d58ca45884ea5c2bd56b19190b2464fc4c4cc8454901275729520689a0e3ce3e49ac5a628a7b29b090958fa26fd15e8fc8447e462c60f1d7d881166994545d5325ca742cd3ab12a5cf39)
(k 8 14 0x1110eb0931a4e9252290352e3b290a905f2cd225497f2986ada7e9471e6e721a435ea819fa99d2c8ac3c819137ea4b238ed44ce8992a4b1d69111325497f0d2469797efd3a92f2c4a392b0948481ca5118ed147e961808ad2a22745d5c952fd47515446f22b6521669d19ead2ecc52fc73ac61335222948ab24294a22869534b5f88ea42b913a809629913580a22a920689895c0d0b3fd13a58b19bca5a66042e63a86d44a1877db573212a47b8bfbc963295c6474d))))
(br 170
(br 40
(k 8 13 0xbf4f40e6890e9030af859621473d73a24baa51e6295f643cbf17ea5868fb11ebf7ea145c86123e588f69a1fa65afc47972fb42d3914622cb9858fd58aac8ab9cba950be0c2b725eb305749afd0b528ab4a9172021fe530d4e51f2529cc55727d1fa1243ed62fd9c83d156493ec678e7499770d94952ad2066589513e79a16838790b41c8fcc5010af43a16589472916620d9691c25f62523d4af32e4687a1c65839b2d02a310965a5430ac5562233912780ae415689ada465999e58a2b29123599968fc25ce9d)
(br 30
(k 8 16 0x869c422aa42ea24b92662e8b355a469d29a6793e4e8879ec428b92cd1288a948121e2ce2a69a22992ecbc558a39f4c521a5d4c82169a5d52862a648527cab25d5b2122a678cb314659258599e5b8f6838794d1969d0b73d93e65a167d1acad5587b3d4f31730b6990f48494c2c9f7d85ca145997235a0e7d246578995ca7494ab5cea311f5691514a395b98e6288bcf5210ab2ec54c54c9233ec7ea02c731512275523ecfd22e92c05155ca54498f61bc8a9fd32424fd06f1367f739a6579752a24c4bbec27526153d44d95a4050948516e73893d0e73ef3a950e2c54a51224cfd29a56a427ebec80a127eb4d0ab122a12efd589263e8892ad012e44c5152eac52a6289ea4c891f642515a69743dc054abf)
(k 8 13 0x1c424a242069afd12224c4f9c4948928151852c252a0ff0925562ad0cb358a7196a3229651764fcf459939419a6166a594a8c249017d82d0652e69ac495388ab2120ea54859fa3ece784ac4c29d0b94e95a40c4ea949342c314b14c8a5448b13fd2a2cc7740caf24d3a6f7d85b972a5212954a497c342c612ad27a265464a92943459c550941a75ce2e42c566ad25241d3249a744a9461bd3a85972538b93f8e658a95a61fc658af48d4658a74ad484454aa8486f449525c8af58a55565d)))
(br 180
(br 30
(br 115
(k 7 13 0x750499cc55352529abd4ad202405ea2cc890499c9f62a266424e4849f4a92b66b6d22227298c45293e9298a95a4cc2c53a3eca6035d0ff8d8459731322620d2eff9089d06f25cf559bfd1b2acbf8a85b966fb848a540c33e530b163132dc2e65eb33ee033d12627d6619f29202692055a27a892053a2ad0b5c85d1d52f2fd5256451a427fa5f3d515330d)
(k 8 13 0x276a33cc9d20644d325bacc2bd9ecb1964f9034a8b9315465b9e6515153d535588c54bc4d5eb131724556f0319e97b2d0b41c3c94a62569fa9aa4228e1a22a81a8c9da229516679a06b19b828e2a8933cad07b51a743da546598e6bc2c4553d448af4c52a4eac646ab109436462e49ca1f0116e9ec2485a6aa69092dcab9ec867659d294dd476585ba1b2f21b230f65590158ca4938190d4c462973211722dcf729113949fa98ac5eafb10222572549012e56e1747da55262ce5e9a8f70feb913d3ecf73d92679a254a22491abc809f6931f6850ea4a4baf51f657a2e49bf562bf))
(br 84
(k 6 9 0x9c9d459913216529d1761d566988ab2ec443ecab9ca225fa1e2fc4ec4d0f98bf414c9a4453a2e9291f66b19e49c4c79972872fcea0e753adc69aec892fd0b0d)
(k 8 13 0x5f42fd0d2054a6d14a4b93d435ce879569d0e212671528624a50a4084995efb1e67d996e743cab4e8643e90d196c89f4c54e8aeb3c21d96499770d20f39568d339c7388751ca44f62a2145fa4e52538eaa50932bdf627da64f435ca5ce9d3884855a6d174fd0da853d45690a738b37aa2a9d58924629264f5621261bcda2dccb33cbb42ab652691faa6880afe1a2cca68e75287fcf562559745753d529f4fd249233ecc52264fa3688acc378f527da6bb098b1d967a9159e9ce59aad3a89080a8c9f3e94a2bca520220d2e2cd0d3f5154d4fe7d1889729a21ca59ec042b6030d2722ed5a7aca5311239cc54da42d233ec808fd69b2cb290d3ed0e5893ef50c4cf6022028794b9d3ab9)))
(k 8 15 0x4953d123c4aa42c69a2fcb192a42a284fa94c0ac4c51469d0a9a96428fa3afb9ec244ce1609d9bc468a3cd1b48e7a0b73d96249afc5c952ab20221512d39287e8f558a26435922653d3b4fd2b50df6455219b9014361e3149192655849c350143ecaad3489305d4f61aa92e46d23e3d64621d1369a6e87a74f63bc18489aee96d324b0f21a3161287a42fb8590343cbf3ee3a2948da4c9190a9713d819fe80b4cab2b44486d2754d8495b909ea8ebed63291968f91d2073d1035192a58cdd563f459c04175627529480858cdf0a2c55a4745cc067a9d20e8fa2a456027d0fe80a168f952956990b474a6a42948fa1f4958ee14a694d84a3a91cf48d8b78fc05f739))))))))))
(br 126
(br 70
(br 146
(br 145
(k 8 11 0x32cc7096a8d7e558a1096ab2ce3e891371eaff2e56651bdc568a8a448b598c751b3c54854c34c72ad7e3dc9eaa5662a4f95686b4f4895ca9ca89539c859cf5f20419e922f90f73ac2551508c2ce5512257247c44cb4c0c248b3dcff43552bb166116b32ecae2fc2ed42b339850a8cbb0b2509d2cb47c67a3eb36388b0aa42a9d7231c2a9eab304b54946cb2b2286125c9527baed1e21c549532dc7c2fc6d2aa8431ccecb3d556b1)
(k 8 15 0x1410cb80c5c80ceccf161a5a7287835a2507a0c2c809761435cb3e1689875cbc41cf965c2d7e1367cae4ad2cc9f6988fbe454c83b2e165d55d643e53942551968894cc63c2cf38784b597170b928df2839d663c2c84a5a8f9091a51f7cbcd7e26ebf2c442d127ca0eb969880a12f343d0732c2830b44850afd377599e32cd38397557471462257628d0b558bb17665b3e1e8116651de612b4185874acd0b2ed1306ab1508ad162bb6995911f79be45889544a0f0b2cd135fa4c7b82ee174155859ac44bd177caed096995110a5db3e1eff))
(br 122
(k 8 15 0x51c04a743493246ab1138fb1c1034b99e91c3d174ac67c4e5a1d4f39082259680d554d504a3d463ab112b5891321a45e7b234759e2228bd6c5be73138f9134ac47a567fc8d217b8bf44cbcc751780acc798ff898a122e5065645e5a2ae435b4491121af325b174ed6628a9cc3d9e0a45f851accbf1dc9b5b09d439ee45e7a90a0ca393a7fb2c22e1a4ec4c2761a34a9e46bb21a43d21a383de5b130b196c3c25e27219d93908b9cc4c81c849c8fb67c3e5e43d012ee2e2f296c0451c9b3922612c8244c69c1cb30decf3cd463a43dfe3cc8f901799fed31524e9767bbed1743e222eccf139a6a8a19cbb9e93447d562ed6653a241e6b2b11528e91f1770d4f6b240ca5cec29cd68b9ca7646b9)
(br 74
(k 7 10 0x14f030d224ca958b2c508f3284e62a4b1479163eccb2849347d56bf0e96592367865c8c8927291c1d138590b26e9344d0317e658ab2c4f7238fb1c8ea0234cee2ac9e85d2aac50b4060631c4bb3c3388b2aac596404a8ce5210b14b956d38f81e63e891fcf722e22b9)
(br 66
(k 8 15 0x2fc5d97f2b23e798bb2e5f72128e216bf3ecbba6c4428ca15f92f5895a43486a64692a5766144bc0426cf70b4eccf5ccb43c97e246bf152a8aee82091d443c90b86d657284a74612fc5490f5ca23013a41d31765a128092b6392b1331f5cac65a3ecbf2a4959f6b1162b990d545692b0fb51a5e539970d3dd112b24c9ee84c7c75c057644496c7cac8bb40491d461a40622873dd723cc3ecf6a39e71145d0719621379545767bc8d7e2fc5fcac809014263e7ccb56345)
(br 58
(k 8 13 0x23e3ad52c72a210391a9cfb9e8fb808699bca5a7b2324d114863eb32424389d389112432343cff53aec589525088921a9baa622bf13a0353ca75660be79246e94cd1d549235f95a23ca889d9cc8c95bfd62cb1762fe1a33d3a6585dc3d8e1e6b32fccb9b8bb1213ce3ebf40c8f8bf37acccb2593747d211531d498908f231d3754afc9d02bbce3e7b8792a67ab3888a943cd3485ff651524bca8854a9e7b230fb48e7af75998e29ca38b36988fc5ca791cf454a1c8fbdd7623a8fb4c5d9970f19e1dd03599761173965c8d621e61dd6658c7ca13e5110f633916a924d7f45)
(k 8 15 0xb926450a5e908bf659d2498bf07e99284aa891095d86b12790b2c933a5526109f97865a2245aa57f01020ae67214e3bae41f8d6b30a93baee5e32dd29d19e5991f5398e40d1f29d01089222b91bd3a4895b4b4390945c48d7659c7d117b8a111780a3e539e6a95f829c9ec7cd64b60245c8bc8deeb331c3b9ee3ed46438fb28615e567da8443c45061ad2b3ad11538893e5964bc51c3d1180aec4493729e121430d4b55940418c4532bf0cb8ba3a8494e16665ce50983859ab653a6412ea28909a53c263e2648980ac497a1e43c79c7c964f5590d2659666f8b8bb27229e1a6b16622f398fac4bf9190232c47de6a727cab88ae4ab45))))))
(br 78
(br 85
(k 8 14 0x6452d2bc5a53d47cf241d3d84b2c8793950a226595124f3d446122cc9e9d31f4444263a204748065acb162849d2449f2a1a29545790b6596648d331971fa28d728a13241d54f2438d6c719eb320231d0ecba59949888965865c352b3e4d72471f9e885cac38926196353cce495be4995890b23e8ecdc4cd42819968ec3c5554e598c7658f32374c5495a4e91a3e112bb32d15438cb48d468e91148c88a3ec722a52e3eb33c8bb2563dc8c87c751f7491d264a909897c9b87895da62a5e63a7958bd423b0f4dd3510b33c7cf325683a3f2335d8e21c44854c1d5e8315e87822abcf247e1247d1d48dd26724e8a9fe8888387a7cad659f295)
(br 80
(k 7 13 0x45cc71ea0f3153de6e7dacc9a8ea7aa2e8aaec4d9092167da46af65a1c658358a895c543d4ce878eb693c88ac2d170aa1557d17120ce4eaa6c8c20a8aff24dd226c5dcac5dc7d0742c937c92a4d465a6a55254f324c919559ca7a1e66a289d612b1)
(br 105
(k 8 12 0x434894389f74abc8fa6a1f4871dc9f3cac491a627a858944658a86511e7b1b4fb4c83dc2c32c54434df23748550ba378a43d50e511d297a62654492d21f2b45c8329df2bb22e7f88b4b9572064b6467b0af3791f3bc5c3ea2eff4c92f4ac9d8bb95c5cff0cb154fe6bc4d3eb30964b8969dc3ca14af379fe7988926a18d0a4bdeb2d22e0d6972267b22e5e10a971dca77b9953245c4bc4d0735cfb26a197698a9ea87aab2b14e65a0f230978196f88997310490a8fb0f713404ca7acb50eb9)
(br 125
(k 8 14 0xa313e91abc5195e4c8cb0a2f54fae47ba1648c268afa1cbd0b438f549aec3a93e222f77aacc42d5e8f889ac59e23b0f49d1f4ac42c2c59e5b2f13596a3e7ac8d7628c4bcb1aaa8a750aa57cd49315b93a0ef5599bc4f93524d5a1326b21c88a54f7215723dd66748770757aaccaf215629709f24c4aa46af659314d467ac425d0a222cf7a9ec950579152a9f5c87725eaf32c39881579267511d8392e445eef5599e427ece24ccf48d5a22c43b2c20e2252d1365a7c59d063dabd724d53128e859ae9925e65a269f19e7988fcb4af97897c250d91a268726285a4d761e448dd289b3cbb097bbcbd2722291a3e97bdd6665)
(k 7 10 0x21c18e8f58a8c2158e4ccb133d729b11e28d9e114519727f4fb2c5189b819e64c6164051563899a1656a7d964acd744cf505765a26cf07fcadea6ba1d768321e5889b24cb18186b31de6578b11624f91391ae5d61046b22c504eeb10d691a760ef23589134f9174ec8f995272d5989509f67c4c8e8c72b5262e50e878cf26a99c4d0f4fcb42e48308aad43c8d9697)))))
(br 74
(br 85
(k 8 16 0x21625df6b931c7da5692a0e878b711657a0c8ec1c9112e7f98e83b2c98afc5bb5e2a4444f9aeb90d745a7ebf1f65fabc5f90eb38736389f83b2e162bc48e3a48e9a8889f90caf244d3be99430909548b74b996488a92ee9157d543784d111c19469a21e3d244d70deb7229e63e8916e6b85fbed07808af31e3e35c3c927b9a3ebf18ecb85a4c25d127483289740b1cc241cb7212bf225224c88b47c50922bf28608b2b495018590b48e3ec73ca9c8e9969296731d538fa6a2e45c95ecb9b8c741c7a99657d4c8394b8f99657c764648465cd4a8a6a45a76909d29cc752342df6cf0a21e8fa1a493d0431ce755052cb2bc22cbaa12a94d3ec358f922efa515044ca84da17e0ac044d9233e99c873cd52b1)
(br 95
(k 7 11 0x2843d9e6c723caf28c2bd12b923e3991e1d54226c19d5257a257287196555175c91e32ce60f6eb22d0f0c722ccecb918d310f919ec9b79ac4958f30fb44c44f50c23d9a71f5cadc52da67d91747de649450cc61689888a830b32d8e93)
(k 8 13 0x11549adc2bc9f65ac445842ac5965b82bd96cf2dcf718e47de6b14bc8c3d90b4d84fa8c8fa6d724ec3cc0c8aa2cf32a212e898aa023ce3e53a6d6e16e26de69758833c7942d729f13e3dac5970f0eb9b93710f1f212ad12647ac5962bc79c0447e7298aa27b91248e128ea056e256af19627d5f0b216226228fbdc516229aa3e5563b0110e4596e2b5363d8974f888a149f32c37a6aaf41b3c578394bac572fb09b1cd6227d0b2051f5794e4789d96c7b404fb0691ee3e476022773754e2a810b1899aeff5b87f1948591530a1c3d9ee359ea7da3a2bd1d8fadc40cfe21c369fd36475031a52e4055e42ac572d3)))
(br 86
(br 58
(k 7 11 0xb7136588b7166b191a5c959d22ecb12a42ee1a15a08972ec4592e57ce4692a4a233c67acc5791ebb42d01212cb32bec2028fa5d6e40566133411fe5158b4c698695b89b5891e1629710eaf1d22cd134caec8f2a8f93a50a0caf742d52a1)
(k 8 13 0x2ec48853551654ccb4809625121a16a843483d202589c4969f4812484f956813084199655d552232c69ac48094121d2e7102a911a62c52e1a50699048b2eaa23eb11a65aa0aac9e93e5890ea12acd44390f419a6488d32ca4f90ea125a2ecb150aacb92ac94a28f72175549443a4a15be88113730c845bba50144e3a4ccf747c9b9565c88b1f4a12ac5987cae722491cd444f95647c7daed26611f644d7265865a5d0f43957019a85dbecd31767da1e8f8bb97a1c699725453254c849c88b34d731320e9b92569bdc89a3e3fc50c4d0f5da16e9b29941450f34ca12049a544c21069321dd225c875c8d25a541135849732d8088f2e40f5729716e146150f572d319632ce647a856285))
(br 66
(br 88
(k 7 13 0xf32060f54ea342d2b0ae1ed4e4fb2c51e6e1332d5c8a9202b924cb73cbec8787540606758a744de628df69722632ca73986b22645e027da8c5ba9c1ea5cbb5cb4c5d9164b9e608baa92b216bb1ad1796a6469a5d7222ce645d0b3cd1e23c22d8ebb12d63bcd26bf0de438534f8cb2ec8ba065dadc5bbcd0b27ce613e8b12b4393ecb28c4c9d222c8f91aec42e5af3638958d3a3b2cf30d3658e989aedfea1)
(br 92
(k 7 12 0xf54042de471542c318d32e90214647e4288a2490afb15405335508797e8b53843abd2e2e880d34106d31520234d4f350255bcc43ed162ecd75794f214c9944182ea26028f8d328d0e67898d4426e3e7b99e1957633d0b41a245449264488afcd3ccc05322aa8335cd48b7349023dc052f2d21e7b8571ec9780845a8c9b8a85f0ce7b3cd4e4cca310b1ecb2a74382dd069712d62c834dc3d9e79)
(k 8 13 0x3d8cf86adc2e8ea6790e47aec40d9e22c835b8835dc3c4061a1b41a9010a8a30d23d0ebf26a9691309b67a028aa3f0f065539ae41a267fb4c80832a02cf86902fb5b8a326b133fc435122dd454bd064dbeca293653b4d761d6a724c448b78a9233cd4e2829ac4c51bcc95bae0221ca71ecf345d760fb90da49587590d551550444cb6170d0a379844cb576458a31ec53a4c8b85b1d7e9913e578759ec86bccd30f234cfe14e85ba4a93aa1d7e409ee3e4928818aba48990618f0d7990b2fd1f2a31335cde34dfe44cd729cf64fa65765e4f90d31cd131f282544fb4c435c7e5e264a942626bb24a24b093e68af718e1cd124ac33c4cbf2a20eb2f1eda64d93e891e6d24aca0cbca37cc556ea1)))
(k 7 12 0x2dcb32765997e3a5271507959bdc093513dd115b96689106157157491234aec34e2a4b455b4c2d9f655a5d01272915b91533c69c04f7598490ce89a026521b2d5da64598652ac44a272d3fd762fcb37b89acb487aae02a90aa31d7e054458f44c9555622b515089ba3c4fbfc67996c74048389de661e90a2a8e93780aacf2b1))))))
(br 98
(br 78
(br 115
(k 8 13 0x8ea7c43a06931197da6c918a7c65112671d6789e9253e4e54a4754306b83c0c475d23c93d8cbed265143c9228da4d360f30d4051d10e2ec65d6af11a5284921a45c8de6454a533d36234aca64aca271975a9c249322528c9125d18e758913acd699978991694ca53150818c9122e2eb4c93f2d13e1ecc74c9224091a22b5756e333989969224a29224ae2a99106369224d441a648da2c65ee1d76921a9aa7a122998ed4451c931919e4c9d71511589913819f68395722e9323603393c879272f50bed15f6516072d2444d9117a8a581a0f151f683c75d2b3)
(br 125
(k 8 13 0x8b224eb0de4494675a3448c80bae5a4b5ea20e2287024a3288a533f36a4c3b9ea9f13233d0e518eb35ccf0dea349840926cf28d3ead1466790151433e5a8ec0c1fce24093251c449a244792654528c3dbdc8daa24bc4dea1c433e5e4f99c2f9f46786f48dd227d472d1327bc04ee7596523a9da4f4b23612d2e48c4c7aa3220e22107452463ae949acc599094194685837902b31cc3d9d28ea22958b7c65ee83678912ec4f64697a1295a4e85a0c848f3014381944974acc7f9192227bd14928324474a3222506a34f89f21c9528c4465a1ec818eba45365a9a8eb4e5518ea367f9e526af)
(k 8 14 0x4ec86c0d1f3dc639ef11146a2bd44ca8a9ca2222ceb84a9c47e1a4ae12445ee44dea7faec8e8af2b5d64743dc0c75ab475913226eb206e9499134fa46b32965a9704fbfcf75993642497c04ad7587b2ec3dc8c57c2c4fc0448d4e27d66f315e5da2695a22ff0ee4287fcdd1349bac678f38e8a2bfd233d89385c0d0647c80bacff1dc488931489917461418968fc938990904b3ccb602b327a4e63e3a53981a2242a9d1b1910e40c454ff42dd6990e941a9441a1c798a3759ea74a349f53842a8c779117f9d68322215dea42c96bccff272f53ca1c638f591885758ee8d27d770f21642d360eb41abcf642ca302fce50979a9caf14d419194254e56bad0e0a49185244d12bb468a31fe2bf1396aed26a1)))
(br 132
(br 125
(br 134
(k 6 12 0x234850919a96e4049128e5e9ba529194aaf1472de520f2b733e5e48647031765989b246a327d121b54a9a87128e8d48cb72955b2d0a39b867a46b724ca527c87418ad21eb72ee26a1)
(k 8 14 0x3fcec7495321ee6910af4b893679d68515a2c4a3429f494a8e49a6a888932529ac4d422dc88a8eb324cf32ec5689127648da47a288a317e81a451a4dc8350ca4ae51c9fc451f49d2b3cc2b5227993e95cec77ab70b398b35cc8d90697a5cbb15a5d93795abdff3d0e25193e5b92a2bc2c47a33ca3a29cc40d1b1b30849277373c857b3c39a8c809de5193b9ba4c2badc9f48c742c4834f8cf47547499e62c4a528acf126b3202404ad36abcbb07b4b87b1d659a5c43a2cda142b72bcbb4288911a8521e6b911a395a6d5195e52404ef47d2349d0f08720d1c9596f919268f9e648c932949fa3d1451921295114753e2c4af2cd9e79cdce72d))
(br 95
(k 7 11 0x93126ef3dc1ec88aedef232267b91d405270b28e1468e9065dc8cde44c488852851a58c8cf644c63a272f12257942969065dc8d0eeb2464d83da850e2853f4d5170ef9fc2d1d4992d09392b1d6213618ea39d9a412c5d36a844967e59a4c5089b92a5a49a14a2a5a42c451a14249c95354f5110e6868712264ae4a6d63cb54af3)
(br 80
(k 7 11 0x48c246b1799ee75c94639264d8a32154e5d8c775a34498cf428ff2e6f314623d0eeb92ab49da168d9e61b47fc0c67946eb46d139bcf49b93726f1714e51a265dc8dd6226bb2dc9f28e2364652a9de70d2062351e9b90b216bb77803e9358b1cbb1ec2c6ae3da8de615e5892c579bc89a4c58a95d72d)
(k 8 16 0x4dcef4ed011d313113678b121aad2362e2bcb32b65e9dbac3a4ff598e944c3dc7dd612eb11162150d4dd1347dd6a713b53aec31c9da45e67b9feb325a23cf34b431bae4a4dca8bce1aa346c8c8da2627aff4ee061ecb34748eab4368e93a90ab1758af1f55d4351d2069519e48ccf308937595740d22ad419030e68dba426ca38ba3a9795a8594eeb15b26e639bd66f31393c91b7489dcdd0729d2544d1b42dd693157928eba2a1b2328a2430315b3b9e97d4f55d92bfd1b19091a9de62949748d461114fa257667a0e1d2972c42355aa323e51aec43857252854696252a9dd70f))))
(br 138
(br 115
(k 7 12 0xaf122ff1fe1b480c351b0a0bd56ec74a429e1e80bfd1d89a6c474d641a2633c96cad1323a95a9d164dc36ac48092251e5689add1d0f28ea9d37031390db0141d62264bf44c2ecf44cc754e20c83cad014e51d57bac9581658f395292d2564fa3a893091d2760f516993c8795744860e809d289c74be879b4a330d3dd22b3)
(k 8 14 0x3fc931fe3fd3d4350b48abc2154e5dd6e59c0d2d1220769919f1d538539d70d23d0b519130ff4d92f153c5a6d2b81adc225ea2de5a88aeceb42d070f14a4287ab1d0d518ff1122de272d132869ff2359893276919ec4e65a8794f2f10a4650126d0f36ac496c76064b4879fea70791b5018192642ac4778b13a65a5052f2c632af75a5c9a94d206852690f40d0b246f514652bae1a28cbb1ae28ceb91a334d11620d035796e23d463fd763ae1e792e875946cf15e499ae77946b10f635d46092518d6f53dd36b7216224f73fd0f5baecdaa127643d368d891a36f52562456e8bbdd6647445d2643bd447bdd761332f758ef142eb18ea323a5552d4a5de9343616bf))
(br 150
(br 60
(k 8 13 0x810f3b4c343d9d67da1a7bc640f61a2cb0dac90f40dd28921a42c89a4675a170d518f307622c343ce32a15d851bbcf743445a1a51bec44e62f32ed6e26ef7236fb0c7419138ec0c1541e935e65d9eb0d23655c3d8cc0566991d6799663ccfb233033987592f192cd014742dc929b1ea215e68ea4e3610b79c6438bd5251661675f4b91942d1d49947016390124ca347ac44b90b3ad8e4d82b85f5fc34868977ab1c759e677a3ce9518fb18e95c0d0d18e227414661a92902f32269ca328dc05668d)
(k 8 14 0x1648690e26d6e21d4659a242ec8c95d468d11143cb2a52c4888bb24648de751869d6083009425f8b43e9443d2c512086abd26284bf1eaa35b8a34f8b41eac489946589a4a2a364c45b946ef2360f57e5dbee2210426de60f546bf26679879e36cab786a66d22fc5d9e643a8448576af0513d83d1a493448a896434aed1aa304979832925f64bab481ac4568bf2c46219417f1346d2651ac493019488d24cb113236cc4515f65d8497996e7b2267388313241995f658a5c248995190d5695e23c5fa6562eb8c8bb17e579763ac234b32156bec5896557c0dd285))
(br 144
(br 60
(k 7 12 0x1470fa9ea3a5b9cc1752615f1d33d0f35d623ed032bc7da4d6644d195bc6c778a3819ce1470f7ab1c748f5ae824cd69a12ee94667aff2ea0746da6a4a1ec8712f7d8fb73a3ab71067fa1693495121d643caea72cc751febb47525468fb1fe0baeb24dce7aa465da9c40df6b728e7f9268e88b3ac75cad1d73acd330d)
(k 8 14 0x16e970868a682af2ec41a8c9ea5416e830b2973a89749ab4288a3ba5699ea4a56a1aa511692ac42c8b14b9461cd768d0748b63a0e694c74575ea1ce5f9d61a9a95b691e9291321cdf65b9eb1d11211692a24521f63d4cc368212ead0a2b9e0e7a84f819450af94d55f71d17544941116e74cc34ca41cfb1ee7d92681c6c46e76494ad57a06ff39cc71063fe067dc36322b449c352523a8c89fca48ec6d0d2b9073d58e5341ad27257f96419d4e5d8739eb231eaff59a645385729d169b98e1237aace36206b37fba51a911fe2c4fa09319a689b1d2830b2145d2fb568bf164bb2ae2baa774c951a29a914a4739fe578ba1165454e8d94964739464f95e174ff1769327e828908326cff24cbb5b911519d640ceb53a661a85))
(k 8 11 0x5042869a2fca314e519a51a28e02f511a87c94808b719e9e9adf6166496530143d7e4a83aca5d31d1420ca25a09032068dde5320f4f307a46a66b30d23646dfe80893acde62bc9a97c99a0c3fd5e9547d017d8a715ea3254e9818fb1f6872643fd668d9e7252468bcf5ef191ee10e3cb9d35808792821765946ca5ea50880a34ad42d070e78d8fba2cd49f87b8188d85a2f3d8c8f540c83a5c4b8f381c645399e40ca375c3c83a06978b3898b374b9c25ccf5b97641d1346d664a9074655e51bee3b39))))))
(br 122
(br 78
(br 93
(k 8 15 0xa747c8aa3e779151e70d2c43b87b679e68b91b1350cb4749135890d44c1deb62e4cb4451fa29ae6d2451a35ca755c8ca3a46498f648d1f7992346c99a461536b9e6373d7f86d2471f4adee2669f21e26d324e1f3474fd279e824e7b271f31b7f8234da99d1e22519627ba3e4b52907b234451d89bec558de4e4f69199e4e5412b6a0cc420e72f925a3ce3e4c4cf958834ac96d6e47594386ba1c9f1f68aaac7b33c969f267a346f2b323519474d423f23ac87726c8f265f32d405410f291aa3152a48a8851f499ad9973158843c54418ee43b3c99898acd4d470de1dd9e4fa8f3b266ff263111398aa631d21a4362a9ca62a08a9b5ccb23c7796c8dd30f)
(br 89
(br 150
(k 7 12 0x11f2776922680a248ea02b911e7990680be4819ee8983cdf60240494a02a908d80a3a4f902791ad8469852bde2a23ec728e067d85124c7b9ce69a9497474798a53f98e51a34085729f89ce4328f745d13ab88d3ccd7474da35c899e6e7226d33ed46990f722f5b6b9031470d257174193e8e9f65643392946ce497c7626e9)
(k 8 12 0x73c45014741f7279aa521fcfb8e8a516289bec9eb9c92474fb0c78ea1b2728f1b15594a028b88dbece78edd4ba1568dca53174d449e8a9404925f50d2353d4053220c65c6d0d748a328f1b11a5a48da393ef788d14658ff1aeab0fe9f69899202cb23b1322e9e9328888374cadce5a4add05450e73a8559bd06589ae49106a31f29191c542269f23e74a7aab23663626ff6994b223074748ea031f2d2a09695051d1ea5f137396d25e4bdef111731f1268fc748f89794a3b137d91d44d152343c9ee89a2a74a7a4928a45513474de40e3e7b9b48391537a8e4739))
(br 92
(k 8 14 0x23a31e060970313f134751b6589ca3acb3ce469710625b2f4d51d4d8830f67fa6c8b33e0629d1f79a3621a7b0ee1e52ecf23c4aa269f28d970f2a2968a533e720d644e1ea77986b083a1a1b135184bccc39a1b0f3fd1b08635c4c6328c67a672341d96e725e5191b28b013e515444ff3591f1371328cf723d4a47c971233591d969b48fc3d1a3fd0322b23203133cd0f127888ba96c350ed3043ccd2e14a8ea5c4bca296a1da611d41a2222c8387a5c8fa3a86a229b678754ac44492830db1d5792f11d9ca22cf2c4f74f89a94b333dd46fb)
(k 8 12 0x26e1e96bed0312d475371312d2024fb9cca1018ab9cf22370728294c54ff48d56468e727c33e5a98ba4468ca992625193626e2a479e61e21d1d4545f6072d1fe4762a888978d88ed060e4a45f91aac91a0e8d887405fe4fb4c2a3298695588867c8e3afb57b2c508a143e064b496be50f798e91d30f658a110144ca19687b7388387bcc5293712ee789a6c4f9338793324dce58b2d52237314d47cc7440cb1a8ca48690f81a3a1c63695cb47c8892530351c544c5531121e45499c3d964b4b5c76068da3f39098c748d999fe0d5530a7331ce938d8f947c9d9f31581ba556c7))))
(br 84
(br 70
(k 8 13 0xbb8bc3453a2622669dd69a31cbf294bb42ca51d20241cff699079b88987c94a688fc8eb220e8bd664a809230d38dc050324673c1cfb9490f24c5c9a659a9c438d346d7f012363ed0e519335fa1ebb88d141cecb3f8d33cd4e39c25a227fa9c3da36445fef72ac5593d73c0566252936387facd4d1fe54cff46d1d36a8b235dce47998e0a6b3498f305369ae4c732d0f1e6899a691acd4e4e4959f656646b32fdee3fc1d56655cacf34a51d5891310d7f966d31727fbecab43c4c8d3ad8ffa2a3655c8d772118e04f89ca489acd2620cb97b9965fa1e2cc8dc4c89c5d0f22e5a57389a1f235d8a31572312365c0cfb21e8ea525da47135894529b6923a2fde651a26879bc1ed6689a4c3cd7e5991f55a96032d)
(k 8 16 0x5a4ab2c50127a2e5ee5954d809b44c87aaec74b4942286ba10e5b9293d91273a9c4a5ce9327c4396e4987fa46754a4f60a2894faee1a45c05af75b9272917639d265ca2444e9b0124639d12b196a1457489875588f6d2485292363da52808f455994da252938689b1ec81966328f328d132ce027f1ee8998e931013d8f72790e890fb44ac65aa51d20f655d456e079aeb9c26566d343e022fc9ca847916ea8994a37b8ab0ab2dc7b8d9ee4cd214c5fe59b4c7f8ab34a3a4453efb45c4447b476630f083264872b890d74d25750d46cf68ec8d762646353321475011354c50a74a9a3d195621ac55b1cb31064a566f72263ccb34b9a646d5687c04bf23a0e4694393243556598a1264f64049da9a894faec2a8995f9f681a024748dc05565645f5d28923a7b0aea587ac65a7d))
(br 66
(br 150
(k 8 13 0x404a508352a0230afc8a889a0c28e271547d124adee20cf910d22ad32e946639ee895281be43595a446ed315147014cadc8687da8c41c4d6e2a3134f8f9468e907f188f30d113b4a428940532bb21e1f72b7b83fa9481a26834ae2a09941beccb079879131750646a6d9e0b732a64a5234a396e3591a32d9e9b14a1063d5ba8e0233c8aa64a35dae49590f0b980c4d4615c8bb1cbf43ca325313798f31170f7d863a2e9f17f011164fa664546f48d463d99f0f4a59622ef91264a4c750c4c5cbed011962dc9f8d8f31aea3638a327d1e5cc3d76b1)
(k 8 12 0x1d30d29abf0f750a345c83c8c77397eb13eada19eb7176679e4448ba29cf299116a5869470ae3aa6428ecf3cd3643c899e6bf53ae4919e69488b172f32ec93beac51b2116e1f2b731d425f8cf5c9312a2b10ff87aec49a5ebf3e5233e8cb176174a39ba84899325ca36bf0995f85d2d2d720c97cad6e4f85fa65760f572d3a682254a28d1350adc65a36bf1175f9131d3232fd42bb14e4859e43cbf1eae61b15))
(br 72
(k 8 13 0x4743ca3acf23a53512c7156bf22a156809769a24379283692867a4548f8d3418eadc638aa9765fc545189caac9f5d88fc8473c5501599e53220689ca4224a35b95548d662a7235d8bf4dd231e49555c55427d2362cc51aac7ba36bf8a8bf22b4111b5997e28445516ab46cd32fc7a5d9e83297e9919f293e43dd422bd2680ce494c84da19639d66899461fd7f1586a9429c7c9177fc96522d33d4c84994ee91fe5d8cf1ee45d774526a6642294898fa2ac90a95262369980a3ab31f248cff4caee728d)
(br 60
(k 8 15 0x34c8da4cab03a9b55ecb1fe4762292ae420251a6566146bf558ef20c931a691a1e4f8ef55a65765a53743d23589f49ea465a463a8cba28c7bacc56cff59a2a48d56bb4c89f05f369d49e8398f4e2156ac955321564ab11761125dcfcb333d364b96249489558f307a6753ae51a28c4cabc2354e4f59eab1f68a855c459e8eae52b212265d8cf106bb558c74f98d146b31398aa029aa3abb4c9592b280d3428df2711595da656208a570bb7cc04a885da6c972ad1243c972cc2eaae02b911743d1e1267f16e363e48dc3d4755851c3c9344d2b25d47638715cac51b2d)
(k 8 13 0x512fc5193d599625792d1f52e4b47d4a57e0ba53adcb4a4235d46b32fc2265ab969a94a694d39c48e9a51b494d32a54146b32ee722ec7ccb6d20d33386b419aeb70be4f506b32fc74a524b672bb508a3196af0a16993651adc329814e682b929a10689a09424caad2a4a44e4924e572748934cda44192b1fd66639560627543d7ea11724f49eda68e3e602918939cd04989532eb2f2ad419c89cc0d1b44e5228c69afdf225c8095669906959fd732d5287b9772d044aac655b97e1124adee8ed05729504b9c4a25a4ca2cc4d8fef717e93a086bca65aa5112528971a6f71664752ecf5c97e51845ccf3fd36b9112ab5da36426d))))))
(br 86
(br 146
(k 8 14 0x15912a558d342d271909346869162f90f728c872c602b996a147794b39d0f80819493019cab23ad0b3dc7fb3c46acc439ce5b90b4055642c254f77fd9422cf473967010cce42aeff94a7a32c73acc8d80d16320bb46c8c5d92a9eaac65b9df29121e43c5d96649bcc6a642ff868a31ee59b4e02a90f7508a58992355a026989326eef2529e96283bfd231ce0daa158a7a96be4978938fbad961469189c21d1f468695594249bad764649bb2c43cff5da347faac859016588375b9c7c92b7ba261dc97a7acb758cb3ad46a1678f319f2127646542699ce5593e499ac4f9ce67a8c9792d2be322523aa86462dda63ccadc8d1373bdc478378fe2946851b9cd34b4ab3081fea550a2c9336ac56709)
(br 142
(k 8 14 0xeb5457d21e0fe652c6fa163078ca744989321f7d54c844a497aa6a21844e91eb14648d2a61261457a065caa64233c43d629d17214e35c0e5f5117623c96a4c32c9749a75630904a21b754b552546120c2b3122cf12665c1e5224d632132d540ca937d95567a5a8088ca5a6109728d9e166972ad625584865196485325524d2233c5c9337925af927e7d9f3190a0c1d1944df73912e46546126fb2ad63094ecd4918bb778bb15e4987148b3df648c4267ae713a5dbcc245ce13ae79ec0427dd62ee464996e0e30925ea905565a459e24e0efb35899a741bccf5986f5d9564e872555193d0ea166970828d2a8da69c242a8b34b9a69d58855bac20d9f0734c4e8bb2532d41a6efb74d1467849956cb848f911955b3d225c89b926652e48099eb7548b124c1f71965b3c32d3e25d6251ae4812ac9ec24f93a53a95)
(br 78
(k 8 12 0x12da5a1c81976e926250933a0a8eac8f34a45ca1ce9a884f6a284a1c59ba52faa9d4508cf0deb9a8a128c8549445da065a8525228576152cb2e4b333df64a6022ccc0cadf250448d72659ce55a1c6586f5c942a304cda5d66797232cb973c4ea23072d2bc3f946b327a0fecf25df6808cf21dd6cb84cd422824c65233a8659ce9997848d5e49a0c33d425663212e654cb2c3ed0332ceab943845196490eb22c24b95188312684aedd345)
(br 132
(k 7 11 0x1233e4b73ac0da759e85ba5caaaccf91b4a594a4c4a4a53294510ea59687546c0424d6624c65a94da26c3594aabb2d2e0e73aa4c9b5488ba5e91b2d4625afb15944e6a90a5a4852fa2b2d0a46b3c51dd62147d8fb5090f53678653aca147d1a14b65ca53d1d5f2bb)
(k 8 13 0x3cc74a9c8c91a7daec73c042c8a5464c242c65b9c44ca34991367becf30b289aee522342499f2919ea51765054697be60274cb45b855632613294a2965207f6792674a945792e34d0b499d4da124919d46924622dfe42c49b3cbb7dca43fd4e4b846bed9eb93a50b2113221e5a32c36aed0119e3ecff3590e8da286b1e72d11a21649becf3909d3551f662491d4642545d3453288d17633d0e3ed266587fb2cbb46ca45197528d9e36c050a28499a5e5052f42e63655544b9339f967290eb0cf7d93c5d898e711abb439d35105c99f0341eaa2bcd325cb333ecb211fe7d8fb14e8d33c9327cd622c7daed0e2edd273d14eaa9)))))
(br 82
(br 138
(br 150
(k 8 16 0x4ac41967130b718eb381859da459ce62699c0423c80c25624348f8a32c602975c84260295a26e75995621430ae4b3a57095fbac4495e28d6e12e875ca264ac8787f41c2d015fbbc3f93a04e9d206579665d97812f3735d728539caf3bc93172cb09d73acd4610b550559ccac4e5cf011a61654325589811ae87a028da566d256928a3809857ef916e57881a5c3fa149d4d926256bf06db4ae5a61ce5b0d3b4a2c2d9167f2d29d5985f96683276206270117e5cb5d46f7)
(br 78
(k 7 12 0xa32aa8544420903919629715e3e47d45ca3206f75990b45c65a1aaa9aeff3e572d321241d01658496392b40474a268305d9ea1a38a2648d04418eb518495881bc7b0374d541cdd27ba265899566e708932d463bc819ce75acdd2ab)
(br 134
(k 7 12 0x10a25c37a15730f282216ff90946ab2cc1855e428852e4cb7fb4c42e5e24491a1d1343dfe75a84216064f541899f28d8a3639960ea6d122893e50959b9c253035b84d4ab488db37256e748d662890ae9246738912ab0b46c5094173bae0e212e7808808eb3fa16919b4613022a82b9746d929090e71b32a45f2bf)
(br 54
(k 8 14 0x216bf10995b4cab40494c3c831062fe8e6b9729c95680884cf5ce878b719697126ab1f27b91349afc87874caeba1d2759e90680b9c7b6912e484928893233c7bafc2e4936ba56d34069a65161948c79c8f73322c5ef2917e4ddee899df0927694a16e92761fe8a126bf2c4f792be6ba096b11628499f3734c898b181a16e9a68750b77b8e72bdff391a61973981ba45896e4bce75997f090d324d7e5bbe4ab9ea84585de2fcbcce69a2d27cd1c59c067b41)
(k 8 11 0x48c75994611622bc9bbfd22a120242cf7107094290b3ad22bf0ff42b4c739015897e23e6597f092025597e69a24f93084994144aac24dee225fe4be121ccff7ca85223fc119cc5f4a2610af1e91b2dc3fc749cd67371f2ab509090f99ba845a5127cd057e9126cf4449095f8b734cb920c43e16849eebf1e90f26c65a7cd722c83509031ef230ca43d46ab0f788a9abf16644d2b7b9f265a3ed32724ad7d5a47ae7214c27d)))))
(br 78
(k 7 11 0x84a0c7fb4c7daac971ae1ce9b24cf32ad52c70993e65a3ec80b9cd327d098989b92f94bec4c917a89f2e734d462473d2472934dd2b32a27382ea0c519bc971133a8a3a28568244443d14a24a41e65d43d4436d151a42c8708375c0c26c94a8ccf44d064453e6bbecc08150628d1bc974285d4cc065ab9)
(k 8 15 0x7f1295fa4c20e56879d2cf0bf448ea4b92620cfb252bf28829e1e419e6b94684c9fc798832fe168905ba576d7db3ccc8e72825d449f24c8055464d9067f2245d165730196a142fcca2cc85995d23fc5b97f3325e839e71f0295f91a51c068a91111599f62aca8bcce74b4599e6938f8ab1f6a332c5594144dce96b1c39ea239d3f4cde67d94728e4cd12f396996bf858fb0fb738cb26cb32b0e74d91651c3c9f678295041491aa33223ce7e578f38dafc878a2bad7e8990a505274d5cf51169126152350e224411410aa64615186f234ab2ea4a4f45d2147d9e68d9fd7f2d80aa463836bcd7e1f29118e598915f9d2898f8511a6a11ce245d2b331c8510259abc8392975a5689897cf5e6bf53854e4687bfce74bc4fbac43a56fb67842adc89a1e7da9687089acccb40dce245f6a312624a8d799ce8b8f31f72d97afe0309)))
(br 134
(br 138
(k 7 13 0x10f0a1759cef942d0322e56e1654ccb2e5d673d9c8495635c8194340cf2b32e48ca6e50e46cb7f899a5a95a46af47c2ea85f213eeb1f32b1d695abdcf3d14f8191b10e87942bb09973a36b37c89b40cb30bb4393e87b2dff2f21e40cbb32ca17f9414adcf1315651cf91f323638eb1431740d2f206e703b81c8d668584ae1e559a620cd34991f91be576e9)
(br 162
(k 8 13 0x284fb0af7d997331731f39c5986d265ce25cbb7dc043892d157194c923206659ce994451a3fc1e91a54acc659274caec29d1a29dce69ae4a13acf45564627a758c9324451f0ea41aa58e11923496850922aa49889d57226452de67c9fe88a34539fed323eab19688849c9e9648ccb4465e87bed768729a3ecf9408c70836789923602b30ee50996bb132b92a8f315f011f2798777daed0aa31fe32c75a0c449223887121e8332aad8e2ac839ce4fa36cf5986794255926f924e20e46a0926ff47d76e9)
(br 154
(k 8 15 0x47d130b3b2ca467947465764649f5c96621ca394bec126530123238acabab024cc94a8c5d44ebbb4a5656c5cc7eb2f91655d850a26871c9751f63ed6651d272aeff3cc7b5d9cf693c85d46a75142166e7ba974ab4b4508932ea1552126d33ec9eabc114f2b320240aadf252d1331c53996972ee24ecb4b5762cd5efb12665aad321f634d0b41051a15332d1330eafb4393e739e573510ab8c8cf44cca55c89a02cb1d632d76559169a52ca321e41aed0b09)
(k 8 12 0x1e6b32ec2e8cb438fb10f299691d15e8784d2c918eb998c714b3aea3295995e246eb5da2285ba42ec932bdf6798a92847d932b49723ce473d0eb40d6648d76e9a893d17638e240d65691ba61234c3dbec495040d63a438c7749033fe2650d443f9ce3893d74c26ca752463adfe749013fcf348c73bad8e5043a8f394dd5551233ad1a67975a8aa4858fb1327cdd4ba0f2eb33cf946a472d5c93134c98c3d232ca52ca37d8ff2354187a475112fb2c251922e17de68092f7d8f3147879a650974679597ca36ea1f7474a47cc2c67cbd110932891a37932f3b2cb57685))))
(br 85
(k 8 13 0xef1fe8591144b1c0bec749dde6b887c0cf942d07b3a8c598b3818cb1969f43c63b5cbb7fa56256b326c8cb5df241c51c2d0f40d237787f1e49b1271aacc195323c9f602b112b8192d206cb77873c0cef4ad1b808cb46d4316227d664894e5dc644ed66d77f8a147c7390181a56b33bdf33d26e4ac949970b7791b43ce74dca694dbcc7c8f9032b1760d4b691543237c89b29c58b2caf90f6392365aa68599c8493751d5348d1f4ad8e912bc4dd2359891cdd314acb2d1d8e838189b90f9da3ac70eb94a36959ae8eace0ee9)
(br 88
(k 8 15 0xb911e7faec479fe4f89683b2c404af27c9b7588c9bd66465269719632c9b1ee6e9192351dd6638c70de67a4649acc1d303919397fb2cce12c3f91349acdae51817cdaf708e24d0b1e4de4e5ff191167ba267fc8d7631ccb2063a5f35d87a84378972ecb3284937c831214a124dee8389b226bb0bb4387d4fb2c3eacdfed313e3e5360d693202a36389f4249c90b8cbfc2ea3e1ccd61e4fa54c31ced1f01658c71f283cac19ceb38895924eb478f23e9d495a269f1166992b1c4de23cf249c0566e7)
(br 93
(k 7 10 0x21c97bfc7ba16af2467fa1499a16930f93fd32439013bd132e443bfcf30f0f6424f93a4ff4199626c4da047b898c7113378d41450b3790642def1949a844f65635c99c05fe2572d24dd28993b1b46ba4deed3)
(k 8 12 0x12d3bc3fc4fb3c8742d07190f27f91f424ef3fd0ea10dad31112450e6793ee91d64d94626c51a7c8721631c9b8183c90eff658de1050b19418cf06b4c93eeb0cf758834fb2d2e3fc41bdc26e5683a026b9968769ae44ae0675851ee6ff658359bc9ebfd011fe1248bbae5a9f0ae4f9d67c9d21d2eb1965a934b8911fc7b8677ca0457dee7f9ec1d4d789a06758577ca4d4246ccb103749fe7ba3e99698f940d01206cf212958791266d819014647975cf4948cf27e322041acde9980a8c80a460d69f079b0a649b95bdc918674b4a2be5079593781926e913b81a6a7ba827f9355048ca66021bc3defa9a89981a467f8fca79cc4dceb3)))))))))))))
(br 124
(br 102
(br 85
(br 128
(br 150
(k 8 12 0xb129e839ae8a6511e4d8611e4a246ad45aa543e88b4e96a4d8939ad2a4741a6a70f0ca38a33372a71fbe9bc4b8972b442e7e3ce56951ea8d35adc1888f3c838994f54e8135684516e6b0b1b29f56a1e66b29e4764e9bc6d2a19495222b546a4c698359f44a2b455672b1328497a96e85885abc53d1f5b91b93a0e6b06e3390e934a91123c2495a4f91a49e226b08f1c9fc6123e23cfe3191b3ed6e6991a935aa041c95a2b4bba4cd246cc2204b2081329fc9346ce2a5)
(br 122
(k 6 10 0x20e7fce44e4fe29d2f0f1412833d8b94334cff8accc4e6ba1c4ff8aa2e20e9ba9f4526e46d0623274a44e8a0d362a948eb9cc7c93a22948b79b9070e463a3e9b1c52706b5aa34b74de731b)
(br 138
(k 7 15 0x3ec9fa5626f458d89bd3666af0879f7373fd4f99859cdd4f8d85bbed0f45e565a48dd064f1150ca19338bb2c1271b4666e27f4553d1999c0c45d374d91b476868891b4ccff24ca743da624cff8c847544c14464f3b29a9d96b54ea24ec5bc9e821d49dd36331f)
(k 8 13 0x32e7232ccb550ceab68242c34e2ecb47e720b42835d1c9d622b5069a0985196370598fd5447c52719ca944ed5e818b7888cb2aa6f15a57bfc1ae16998918ba4c9cc44ea50487a2e97122ad52cf4444f22343cac49988d49a3e578c1819d6aa46c6464f7524f5115e5b9fe88ccceb4a8c10cb7523751528fb1261d0f28d2ba4923e658f281ab4a5a67115ac7423a8d0df192ce46e6ea19f6939d91d46483a2ed316eb9a7626da693c6d5e1830f14f4d9a625e0e4ce320e2a753d1b1b11b49ab69594d0b540926d350d1999c5d9620ea1a9f1d4ad0f2ea194b9cdd3b4ae9b198182ddf611f378bcccad8fb9c85aa6cb72548d9ba771b09746e6e41ccb3ed4f99c656d0a5c1ca76997379a36234a523669ad49d59c9e2345))))
(br 133
(br 101
(k 7 12 0x1552071f2a28aa6696d9c25b3348e1a48e3e22a4f9d4ad8c8acb4d191072395d5c4f5194ae9e2870d2671915b2baba6224cabc8d1b4663e15cff27c8d46e1ea72328d92dab8b1878872728d28c932c6912663ec72a69594f4650d999552b29ac8cfb9c88d0b23fa7e5b070a1ce448a94813a9394351f4c52d4652717)
(br 73
(k 7 11 0xb285faaa4496bcc59d4f86881d3e3296a6c948aba67418693d2b45a95b358ca4ea70ea4d91912d4dce45fa5aabbcca98b535ab6b65552d0b735ce4ad4a83ad8c4d523552f7393f54f1f16e8f88b4e4f3938e6fb22e45517869157d96598955273418f853c5632454a50d69522cad20e5ad7)
(k 8 15 0x1351367f24ea1aae5460e9e92b146fb22a3fd0735e6a750fd7f9199aa9e76690be4a86b2e4b53f82b94a735389b0ea3f953295352fd6c939623fae43ca544ae861227391a9ca32d931173410eb3d2551907f52cb4ba8a9d6cb9254e60e707919322fde73526c7c5f8754d8b16b93e5a92a1d4289cc288b529c8c6714a4c91ad35391522b3d1f65360e5f9ae6392a751a65754a8c96a8f92a8da9cd22d45a96529682296730d0ea2dd2b3d0374196a4acb49c9539ea831513a4d92a6397e2c5ae0ce730ced35392b10eb541cd49b112529f929a1a9e1678aa9c8aafd2d8c84c54b3d4b453a563e10c5c97e6d20c41d5cb724643d23263559e9738aa9ea795c0c359724d92b4e89191f39a5410f1f359f72b27cbf26cea13a8103ecccea99092137334544fc8cea952948b6b87dcac3ed0e6ba3213f33839fa5a9d506af)))
(br 138
(br 83
(k 7 12 0x1330cb4bc3c9b8ad9397b26a49cee3eeb26e465d6ff0e735a56464e716f534ecff56c0c819ae9ca5612b7ec0cd64651f4452e7a9a65b91947ccb0fd9ec0d5b2329e34d4f50dd2634adb9ccb868ad13757f2a93d8c91d5632294a6ab5398f99b54ce70b388d7e571b)
(br 73
(k 7 11 0x3a46bbfc389437f89b067aad0cd38bb2c588b1478fd2b4715990d47d364a906eb12a8f8e914a5bab66e8ec0c69a869fa3293873d8d558f927245394451d9bc6c2de6e5954f93873c7d332a6a8cdc99922b7aa84da6ae73fd332668fade7212b2754cb716b5baaaa18b7a9cde3a22d3f4cdaefb)
(br 63
(k 7 12 0x3d44dccc8790f749174ddea73bacaaa1e0aa56cddd30310258e6e4e5d656e771f1ce4462e4ed115985866f5f55c84ade0693a3f2b23e93881d0c4bcacb398f3b20626e233726a5bc7d27269530473731f333fc7fc9c9ac7c4b92d2391f3b3495f4cd270c1419555693681cddcefb2224d66e2233b878a9a77358f91f81856cddfecb)
(k 8 14 0xfb2472b25a2bdf625c3a9ae567124e579ea8c9f66b9ce698f51324ad1e5b22e6babd1938d6c8ca0626c36946fb5789f7aa2219457d549ecb443c663eb91ae23eb32bd2e4d5274c83ebf43aeaa0be79939234d632551ea48e5687a72714795f47d1722f1139d034dcdc18f3534c8ba6cfa4cc35a7d0e46c8c9faaf246819667928d1ecb18e26d33959d221d3731d2b22e4398e4d8192335d2b4cc1f4ae58cd68da5699c9c37a2299a6cd37a92710656e6a8cbec35a6cd37393935c8d8597d867958dd5e28671464b323a9b0f538875ccd3673d6c39a54632be3e9d))))
(br 143
(br 83
(k 7 12 0x184e70311146e3232cb387a6f3b15a27b03aa89ac6d1d87aa35310d49a864d50954c87a3333658b180b98ea695a7f35048d4e6aa0c3636e72062d4e641c8792b7e96e9fa72734887e95c2b9e52e0aefd1c45b12c6347834a5c556066b3d51a122369c4b72350312211ead3cbf50f23)
(k 8 13 0x26e791232d8a1a048d969570fd27d645785b46c8ceb550fe084490af9ca3298bf48bc751e1d536b505b1250250ce2379324a64688bd48799657aa62348725a7eac241e7323c18fb123b1c3c7dc6caf4b4a9a664bb9e57350fe1d46257831039969f5ea8c85fa943890da896b93bd47995383a228c8a373cd6b60fe32afc1feca9a9f519234a1a6a9b2ce6e444871cca32668e9aeaf4aa7446541bd8b346d53869413ee7239c9ac6c31e367d967390e284a2e7eab496b5c86a724e535a08c8c5e5a7dbceb64348e9625aceb551d6475e7351369c9ae40d5179bd44791a2fd353894359936a52721fc8d7988de0d410be914d9f614d66b59b8a9bec5bc0d3946c3ca8693a6a7ebcd2a4d45467299a3a96a12e715752e8618275244ad9991d96c5d9693))
(br 148
(k 8 12 0xad10f73cacd712b516462e5cf072cc5cc0c4ca36848fe4dbd487a324d536519170ae3f9f5322a33516a0728cf546b2cb290f41e6a7f92b0d695a0d378193526c24b5cd3578ad9acad9f41fc5fadacc8ba6c93a4683a06837aa74a785f166eb7f88347606658eb1d6b697c50de6819314da333734c4091a69b2e2e17c4db2d198da4c4648ca5683a36569a6764dd232470f294af93b2960e48dfe8d91b8d6590d04234c770f24c41c0e233439fc6dce0a2c65fe919d44ae8ab541c8da7aa5818992444893a4251b8d35deaa7)
(br 153
(k 8 15 0x1352325b13616656af29e932d287a56f51262564697c7f24c9f3e91709b0f4d86524c95a328392b7397d1f5b038abcea88857c1d194466a4d52d545eab925a4742be3b653a87f15e4d9d68a2228ea5a8f26c935a91b0ff317acdc4f89f4ae222aaad8c88f27e368e8e723c5f48e1e3f446cad19222f54762e49b2c7393d232329374660f451a638a5af515e2bdae3f8f544507466b7353e9111f6c735c438f58bd6c8195e3d94b374d91d2567dc4523465031f6195453a8e79a87dc9dea91b1c738d74d851938249d632af4183acac839ac2a8e2fb3a4d74aa748795943434eb311958bec0ca9b4e3a4447393534d970f41c8ea77038c90726275c44319a66bbd49b8d7032b2b19a6cb919070aac1d2b9aa3ae715983cec9321e4fe1a566571107534e2225d599a92648bd636a7)
(k 7 10 0x43c32e320ff0f95a4e5510922f0f659ce48c9acae228191132c7ec8cfb21f038c9d449895a362248d3526a659c57511b1187bd48c8799d93b2770f3d511759a6434568e626a97599a70f958e707973c744d91d3ac660646426b8787b2c8cc0cf51d62de1e7ec4646a7)))))))
(br 88
(br 105
(br 125
(k 6 11 0x4f4d72668c94d1af53586768709d35d5f0b46cb78b34e9324cd154b9aeff1372be2a09942ae51b2965a9eadc4063a0ee5bcdc972765af324e9d939534a24391549d196b93b2663a1cd1d46de693)
(br 107
(k 6 11 0x277552950324c554ea88975425113fc87a071942a733d1262cb3713a1ed46b91ad0b428b34a54a4dcb48489b29e1e839197f90729e173526e26e061131742d5e4cd3b42d2715)
(br 89
(k 6 9 0x8b2ea8521e57d3b4f89f8b93681cac6591132e2e5b9197fa0649c2368a414b50b010949bd17919ff07)
(k 8 13 0x5151b47493a5a85c04f33bd170e74d8e753a2e5bcac1d62e838cb8594f7991742cb7959fe45456e02cb2b70726c45d5e4450f5392e20499a1d0f3cd365bcac53937192cd9c27e5a2369f959014ac0f649cde3217656732053643d1b25717196c5c552328a5ca364dc65de0ea4ad32af839f446e9e4ecf345d3614f1b42c9ca5317658a288742d1ba7a9c87a2e7f93e8db2c7d8c8871129f1ce2e49f8b9e69b10faca9e5645c3e8999e4ef3b22e48d4646c774fb2c9b87d4f90e46c3ba049b8babc979378da4dde45ce71121f4774c946af0f69988539d12970b243a9e0f550652252e3b9351ce2050e4fcad364989f1374fcec8ba4dde2d4651e49d8734f8ce8523a935386321c37a8c43dce3d90e9b24c2b8ef40a7d9731))))
(br 125
(k 8 14 0x266794251b32247ccbaa9d407465ce51a5851b426aa7fa94639555799646caf49aa2b513749cf21fcaf26eaa1469d2573724e88a32ff4286f0ea3d2224467238a128d2dd4b3d1e62cd5a4755146421d8f0b519334dd26554a389325c0424d1148d46d710e4993b2a34d32a56ad07f93a16f34290b16e5b6766313a43c828ea66f321e2ba6650ea68752863202cb28c9b2dca9a1c63bcd6b2d24e4ad331373d8893349cb726e6241cf32670f96bd44dd465986f918cb26c91a8d0e27b6d738ad26ca3858a9b5cad49893cf485b1ccb264af24dff3513628d0129e93c8c49e5b0b4dcff12e439163c88b4cadcb6136b73fd23265ea22c16ce2a37386d16e9b28cd7578a518e73a8c4de4673a3caf20228d5a876593b2dca18af2dca243c044792e3f8ff438e6ad13a9ba7e7792e57b5d2715)
(br 115
(k 7 11 0x28aa70632de564554e9b24c8ca8c8f91f4dd4646c1e4e64dcac8ac7c4d9464f51545c649353bac46d43639378f81cbd5361eb1195bcc539462532b04cc563e7fa8887bd451cc72b4d8a3a5698c3cff426862231f3fc4f93651c3d090fe4593f079a89f0ce28e8596d54ac8aa91ed3350ea4293e2351651d149315a2af234794649c5632cb)
(br 90
(k 7 12 0x44425d3739891cac43912429cd4eeb07f9b875c04f38f91d778eb2071953a4c4660229c87c7cef75883ca6163d46b3bde6a32b640d1279857d6c47e5aa28ef01216a712647d035b93f373990321caf47a6c3b85152d8ba468d246ef4792311211f23469ec9198c8ca1d4e089234b31721d4611273175464c68f2370b21d362328fc743391b45d0b4ecdf0112d26cb)
(br 75
(k 7 14 0x4444f8594058f2d16e7fc3c8f82dda442d165a3069f2de1f2b23e4552d47cb62ddea1fe6f12c6342c8c2da8c5988d2471946d173bcd74cd0a22eb335e2228c4facca77a91705542a8cb38f87f0a7359671949bac3d9664d888cacef14659bd64611b959c44d88f8ba1f3747c8d8eb8fc065af3)
(k 8 13 0x3bc8190b399aeeb0e63187b18d3e1ed2347b2c5691d4e9125b95f41d1d0e6a74facc819175989f65a164bd358d96e79a6c858a55b98e5391f23eeb2030342d3929d46554a7d1d3d2068d9ea4e65b0147c3bbcd6625a37c5ca714e59bfd9613353bac9aa6c1d68a9a8ff2dc9d42acc43d01428b6a30ca555356b8a2bae3a931173983ca3c8b4c8bac0d4e3fd663288751842c0526cb8c88f0da55516a72dc3d6b6215d68194e85a8c32b0a25aa32d90f0f6a73cd1f42828a9deab311e23d322528b23c7f9e51b5386f51b2e468d))))))
(br 91
(br 73
(k 8 13 0x20e534b14ba19069ba2e5989884f40afce74d85aa6e3f0306b8084dc5e522fc4a96a9b8f91693bcc56d316989bbcd362444dbcc994757e245665cd1912279afc9739e3e4051f77c6c989658685391a4a50685454958c9010cb0d46d7e04d4053661dde5396cd3122bf25286a0c8fa1af35ac2c3c84dccd278a8811ff1512b1b15a48c7c5690926d1f8a899c6c4ac551f809469a15e96ccd2f12d56c9c96c7d0e21b0b1368e89b419227fc553247493cdd1f0b51849580c6de6fb)
(br 83
(k 7 11 0x2fcb543c5290f8fa6d1b15f8788dca51ab30f6418a25ad4625291a0ce72fc46a1d165a8b52fc4194a8785118d6a7317e879ceb94dc0c40d1627a22e8f0310d28b9cf52068ca1e86a5285959154a5111595ca52858594510135bd4e740c225ea4c9ce889ce36d3)
(br 68
(k 8 12 0x28a5a8959e70d42cb45d5e6e716b032bc878b57990d6995e0f70f4752b8182156af334c4b5eab32be3629b0329a5790a52a732d7dc0443da68d8b37a95e739014f443d373715e51d3659cae0626c5d16653487969a49ba568da6703136e7246146952d4a2af1a6878674d8e722c7f41a65f7152560ff52cf5154060621a25656d312a51bed5e3cc5192a42ae4799ae86a565f9f6a529a9ca56b51de95887de52b7da1a46a665b0b23a0d2b94b8799ac7990efb2bc5f8d643c5cbcdf77951826afc8db9caf0b94aa5c5186273a34468c73195e36a3ab5245371f)
(k 8 11 0x2d45fa8cb312a20c3ca6d6a4b57ef310b5192e8db4c9594f514c79694712f1112aaf998d3938b58f899d1c96c7d46fb1a620d665144c5728dc64489e6e728ab54d8b50854b91ab311f4b50a4b52a5150d5abcc5f92b4b92ad335bdc8a826e5b8797f2b59886d2c435ee8b90e6bcada647c96a528323e434b334e5645c05e61114c94a87b5c5c92f889314ae5a93afc5fc7e164e4951a64190d51cb495852cad2f8886f21ca792b9bbce5a8fc044a89698d4a5694326e6f43c954ca3e59c55f67f))))
(br 82
(br 90
(br 83
(k 7 10 0x4549b1d67b40cb334c24616469a61a70b3fc40da6930dca49a87b23839778890c29339d034d8fe2dee721a930b686a7da6751112bc9359a064d8912fd0f34d2365a3e630e6258ea8f8ef32c9b21ad3308cb1ef0b3ad2287)
(k 8 14 0x34d968f1293d8eeb3042c351e9b09f5989f698d34450d6588505986a3d361dc1044d59c9c8e85d214b29b808770534fa0c30a6e16750c2216bf699015187996c4ad03014547fbed66454553dd367f17e3bcd332869c3515418d323e7d97c8a89b86b2c26e3e5862a94cdc4468a49e3a4694594a5b0125a9a9618abbcc24351d122770c646acc328d33ce1a7da0cd29321a4ecf324e027795d5147da568f9cf1524841a52a2c344d8671a64b28d0b49cfba397177c55317490f216319370d1174a68b3108098f3a4cde72d4288fa6c738eea30774351f80a2a69acc8316631d36699069304b3ec936988385abc9482dc2d1f45e5a2bc2be6ed326e2a8eb2e7289))
(br 95
(br 150
(k 7 13 0xb3136799cc80a3e39eea578f31cf151331f0f33d9070b51a242c901478651dd0e3047740912257173cc7739d1f42ce24c8959ce3741d032230b41a744ed2b8b90680837a65178586b93471404734388bbdc4ae22a8c049aaa31f22e8690663c2de67f23e418fb21b0b6ba3624efb46d0b809014343bcfe51c2cfb12f1b47de693)
(k 8 15 0x12921e4d21e4eac224a173d515111f642d0326a22499cf151238a8ef809ce5388328e1647d0342c1c9a71b49d5434d0e49c97cac42e56374190b09985cd5171f7156b818cd53d5452909d9ec548590b1b8e9445a70d3a8b6c449ea2a718088bca42251e06a754ecf43acea3fa1ea2c35010920aaaaa64ea6084d4888f92513150ad041de9347e52809552527fa8a4e3dc65b4c98a370b49e1a42c69d84a18e920e6e48cd395a0351063389a621e16739512374342d2677d543fa167d88f8de4e77d062a12365a061c5ce50e768b983150e965a0729444f32c260a2301a2994498cb8f9518094e4dc545e68bc748099729a28f729c9d216939a8eb32c4de3e47602889cc40d26808499b47f7b92e8f42ca71ce2a8c24051747d0b38a767a8d))
(k 8 14 0x7f1bc7591f3fa5ce7092a0aaa25d4e43450c6586b9c8a8979a9defb42d26cb0f34ea2e8591d499234f92d25c77a16753dc96a35961a5030b6e725d4e1a51139c45473a5d0610e854da069d2569ea2a8ba1a41bdc86c2c94a2a1c47ba0c8f8683ac55f693129455d22835995a368395d86a9da6c11265044ee5a9a9c4ef071ca899a1d070b7d88720c96883869ae4b416c7a6720c738aa249686f4487b2570b3ed069d0b68da1620d0b7da4c7390b4987543906a769abc454fe9494e81996283270af24cdf1547c657d8630774eca4476471f3ec8da4e96840d3b4513f2d87c0448a8af71e693469374b43a6469da568d90d4accb8bc5483a2231a5a8b996f722a9da9da6b3)))
(br 79
(br 90
(k 8 12 0x13b26d0d1fa4da32eb122464ef758eb498fe51d3b1de43536931368d9de4aa9da71510e8aa229da2e7f94356c88a5a31c6cd324e1d431a2e5957cad6603759c35e6f72be4de228ca5a3192750ca2c667626c8cabcf54b49ca1e96cee5609b2746cff4bc77a4c3ca368ea5b3b759331fe1d63695d1c3b93649c5c3be6e2cd023dd1e0fa8a9d459a9e367fceda62cc8d26e93ce44dc3456849174ad49c749b92b93893a3cada6da71179c04b991b6990622b1b31d0d4d8a734e56779464360f0b)
(k 8 14 0x10b147419365cd1b65c3c3f88f46cff65b9c8c9472761e4ac8b32e461fe163de1a144479d4994549d1ce36d30f34190f6087f7393d1239eb9c18386c3cfe49c543f93d8ca5b0120422b1941c2d96ad04925d9619689132144d780a169525620dae1edde9d699eeaf2561554635de61fc5513b3fa47156592343c287153fb2c88bcc6585526ca78cc2d0623253a027abac28b333d602cb3cd1a11aa726cf373ae43ac609e61e2e51a4eda614d45e57192aed31458c9a6469fa48c8dee21421511758f5514ff95a6e4ee3610c759fe5b0f1274294d22e9d9d68b191454de362374795893cf51d9db4cf3808579d71922e49d1775917958cb9d94f0f0ea2763323276d346e2ab3))
(k 8 15 0x4344ec7c63c2c952a21eebf4d88f1f6a310a973d44466a7aafd3ab9106ad1239c92b7b84adee9b13d699175fa0e7da3e9d5c8951069d51881a744290f1d51b445d648c289648f69ae4215358d99d8ea1e7aa3e88ad54e26c9598e1f73347d463aa74959a6f71d63dd360fb8ec549151afc22c9b8a89b65ab4c11a623d3a4adeeaf22a48d4648d110bab9305d67f92312b8cb043fcc6ad2359646c7aa2a5d23665c8cb3cad3169a9d320e9136cb8d8d310b1947d82a70758d89bc660649c4ca6df6af3cc8ba2a28ae91ef0d47c4d91f659a67dce4ea17c69a9c31c829b48848c7cfb34e3a45c2fd370d79ad48ca362d299abdf67583dc7fa1c348a917a1c7c7d8638da2e99c659679ab526e7))))))
(br 90
(br 142
(br 88
(br 77
(k 8 14 0x29457a74e332c948ee46d4e9309b9cc498d91e9f0fe71a064dccb38cd33d8ba945265d93eff11a4e481a345a40c8d8fb81b8c4931adc4e52e46d4e17c951ecaf9fea7baaac5f8e32348f1d4772e847b2c675287317f0328c819768fb2c659ded3236818cb1665ae33792d2bd3e1bc4686d37dd5564cd1b19996b8d6e1048f1f42266ea59a68c8fa35296699dd0111e659c6559a65b94533a35271724a4b496a6e317a85f98cab27c3cadd512d94e29c5bcdcd31f423d7e559a7173ed26f3)
(br 87
(k 7 13 0x38c51a7453a5c8d85118d4e931c6146591ac932adfa93895aadde8925a38cce2ac27c922e9ad1f408cb3ba543d87ea8d120d6ef4f91b0c2d30ceab32d2a41c29b8c75a36ef2dd267d0a315e2e2b3233d8bf4dd4b49848cc735465033fd0745c91c9c8d91591bbd568f1562ac88956321dd0769849aadde67844ca56efb)
(k 8 15 0xa71567da4c772a27da6e69926cb2369689bbcd1b4acfb93901455de469962ac634cd0f28c51926fb3cea218446d02b725a7dc9caca347d8bb2f8319fd965395679d44e6f511a2f877a5c4666e8093e1565577a3cbf0f671893a3d765fa543d91939a9cb60ce1bc37a562e8f0f63f4e6a7658fb1ac4ab2ca7137478d64dd4e225de6588f7d97d26eb26e29dc64b479bd4772dd033d8b70e63fa3c319dd46779a61fc8dc5c40e367598c4797e77bcc8aa4e27546fb34d2617547bbc49aa29484acc68f8ba34d365a941373db1d1e4f87a8f52fcdc75c04ef519a638d112971f40ca6a22f5558f303979a5428df67596e575e669cdc3c9a647cab88c043f5d6559f69cbbd2607346bfc0f723529563f9fe7ea3c839518b8eea30319fcef3f4d32c8ab25a4d967d)))
(br 95
(k 7 13 0x274a8a86819037da6d3549ca8a4e0c551306522a2eb40d2d306028d0893d92725f034991f11e818fee748cd313681a36779a6933a8eb3ecae9017d9552aa758da4e5218d1524e81c0465c7c698cb202758da4e2e3d52b3ec979518da2e81c044fe6a43ea31f79a947d8a38091b53a3e3591b12d8fa528abd5261e681a248f91b81a9c7da068da4d36b7)
(br 81
(br 82
(k 7 11 0x2ea2aaa3012722bd2d1f6969855180822aacf311e631dc7b8fa2475863659f632cfb779a6930b22bc9340c329f6773191f34e2e739271367db9de641cef0fe8355a744d881adc8d34cef495567993b23f3734c9ccb62ee3)
(k 8 15 0x3acfb1fcd313a8f9176592a274818c669a3c7f80831a6ceb53a343d5f61eb378a85114b4bdd669cec759f6f345e02348b91a475bbc5c9f67741d762a3170b3cecd2b91f6af71a7c7d8f352c9ba2afb7a90d40c9696d8bb8cb694ef34dadc349114488f404ef499768a93a47c9c82ac7e5a24d1fa88f2891129d1030110234c55ea1a43f915289f4144968927e2b45dbf6a28111ed35c836a04839015bb8c165020a2593e92a930814f8950b277a04fa38d069d1c649df683a3e47d0177a255eab1192de066590341c9c9434eea28d49cb77a89724c2b52a44b8c2ae4e8ca068f15634a0c1edfaa732c809372068f8e51e09e931a5c61a5061cc5462e396586953a35d6cf))
(br 74
(br 103
(k 7 13 0x1a43395acb29cbb0f30d2eb4183bcedc61dc735da7c0a90f3b8c18c9fa538fe2e5967a91a7b1679a8af7f8891e433abca22a3273f4d2196ff46aac418ad2bc8faad037da361f68dabd1f719e6b70ce49dea11f670898f9f65f7589f2345d3e8fd2ad1b076fb5780b9acbacc47d4dcf31d6719e31f23257becd293)
(k 8 13 0x29cd31967994547d514da4c959f62567db4c3ac9b79a9d159991b3ac4dbed171a6f38092d24e7ac4430891408a27707f4da4c469173cd023c8ee3d9a57626c6989b969a469a4c1f4c61f77728a0eaf71a7c7a8e346d366995e14e69244d31ac7d2ea9b2bc4895940c1143f754d8612366b57b8cc625a9b3d448c7de6b70c2499f63ec44aa227f03444f5aca9c239064d94e9d998930ce0a667499175d8de610864452e378f52456e57a247392624d0222a763e29b453c4a68b7b8cb4b0ce4839fe96d448fa2f59718812cf110816064a8885ba4e77d9c9248d141cf6724aea2049139d5b51809433f4ef2dc7788a3d4fb408f49b9f696a3e2dd2d37c9e2aab))
(br 151
(br 53
(k 7 12 0x831e641a5c4352eaf15e4b8397d9969329c25cf632c4053a4ba3eb30b34ea6c88a3680aa2a7468a7acd1f3ec9aa86cb49b9c95879c051b4556648d4e3cdde25c0e506cf7d91717277cb4af71a7c40480b8cef4d89b3ec835794eb7)
(k 8 13 0x9b0f6a70af4e889538eecf069538af4186110d2298d36b71154047d599763d88d276754d8cf1d4fb0eee341a7c808e33e925404ee448b71d506244af538751f64938d3b4dc9d3cd369311759951404b9538b31f6529ec59830b8d5e8316e41a9d223d441abc378ee2bc7b1dd4a24a7524a7a9ed9eb32ed3a2ec5da9c7d1dc2359e2e4af718abcb6028aacc699c626ecf405f6798ff38dd6834f8aea74719763b93b53a6e9f0ea34d3a1ce753ccfe3b87b39cf31a54ea512d47caf1f5c6b74d8bb1a680d3c8197380a4ab31fe69a9c7f9738db2ca89e220e32295a6e322e809558abbca3939948ef8aa033714a4d4cf7595e53891659767786f1d6e74dc7c41a6e659de3ce0294bed265d))
(k 7 10 0x24a41a7c4daac445064e64a7aaec758932dce792c7c1a68e3ccb39b8af2561a6eaab1267a95e9d41b3c7f88f2bc9692d46a6dce1f496c643d966499a6c11fc8da2e9ba6d3e244418915998c83966d31feb0a2292a344b5ce8ba369ba6d5701))))))
(br 122
(br 70
(k 8 14 0x13320eb1a6c4441cef46e665653b50d3f143acc6cff80c955513f8b86b19e8586a4a1754d14e5b6aab18dca4698bb2746a11e2ee374720f3392827cc33315f99ac6225548dcdc9d2064e9a62c637258092b46ca08358dd346989d8b9692fe372594d1447e6621c518d68a4cd554ad6d41c318b21bd225d9e71b29a3add249d470d94d444394b3a64a28e94c9424d2f94a031b25f0fb68b710e51d6e894a69a0d4a59473316e79c7d2f146cf25e518eb32dd32986ce4b49597491710e8bd4426c47b2e2e5461e83d1d6241d1b3bc9da0e2b74d8bd445c92a0c2950ba9b58d1d7628f0705dba90a544b3acc3c2574da8c5d9e41caac354d46ce926e2ae0f399489caac2ae1e2acb19596481a5e77aa2f319e46d2a5ba4a5ca46bb8f8b4cec5c9419cc3ca8a825bc7c2de5e5fc6e032d)
(br 134
(k 7 15 0x3d2522bcd3489148f8adc7c41a3e5da1e962671743cbb3fc8ac8d1f445d21e68924cbb51aaca38a69a56723695cbe2a9f0cb3ccfb3fb3c34d263ee2a53a3e3ec96c7de61471ace944915768dadc759e645c69aac20d3629da6873ce6652ca32fc2050eb092d428944ce8ee99488913665cbc20d82bf166759964ada691ba62aa5)
(br 150
(br 46
(k 7 12 0x23c5fc04308f61e661438ee22e5941a747da362bc8315110ccd3a34d1b3ce0221d1b41d17454c75da7c8d8a33f9295dadc949d6819298383ce5f0127e36534b3adc2de9a94cbce74ee2a27ca8bccbb8ba4c808eb28cbb3187b1f6a3236bb2a2cb3f8933ccbb5b92b27d013cd0f23e5366e95c5d36b1153759e60b3519065dc3c95c5cfe4ac8abed6ecf)
(k 8 15 0x811261251246cab3c93a4d20226c3393e21749f42dc9a34d0104aa764a74aacb7289023ed9e2beb7589593a480a7c9bb3cb110651939448a3589395d8b180adf2a2d2721e71f33c7226e2a33c42adcab2c421d3646d2a589d225439a14e91152dce52795269144555622455a4cd226d627991741c4f99e799a469a04b73e91b24a58c1c1471f559515893e9499f170de4e56e4e6ce9797e588fb20cef1353f151cd34318189b4fe41d1222b39404f34e8248e5290cb97c544be2a83c04a885b9563933c7c854389d5d52509d60c057e5b44921562a5))
(br 78
(k 8 13 0x55054558fbb2c9c518af55bbc498ab808ab8aa6294b4cbf22280a2a296ab33c9f125939a64fe36ca4944ac542052a574f28f9418a982ab33efa511d251424c3e621fca8d862a4dc9bdf499cc62221c99a6c5a5e691d964ab122a20cb1596a267a621d64de2b5156446cfb3cd3e67a5291ce541b688713388a362bc9121e2a9f07f939de3cd36b10eb93b3eba5d1394ceba5448d90f8fd766225e91db65280a2e4ccb9a376920f3947c0ca1d88d764a40459a824dcbc21dd69da36bf584a8ac4939a687a56e93ec4da5e51ce62aa5)
(k 7 12 0x1469888992a07650818f88733cbb0121e29d4a80976679571523e48d1b2771f98899ac428e731f33e2249c8fa6f3b23665cbc74933bed162a7d0b1b492f1e683ac49f8d9078f9470673f96e3ce3693ca5318b844aec2edde1766d55c7cbc8f35bb3ca2ac6221447d0ab348d349849a36d33ecba9f33c958339748da7e6eb12fc1d2838192f8d9291273759cb128cbf7dade2b4d)))))
(br 134
(br 82
(k 8 16 0x156af24e3ba24571fc6932c42e2e9f43d1f0934a5d62ae4e8bc0447dd6f320220506499e63fd2712b999117da7449df6959970141c969367da222bcab83c2c939254e4eb1fa58a31369594ed32229594e4da5b0b20234cea49b2cf347e5e43c7dc9cab9398895e92898cae5a65c2c5584dbacea14eeb799971faca1c49cea6592b3eccb3ae2a22a2594893bed1b0eaeb808968eb60a4a8724b174a61647c9686d8fa52a2bade6bf0833d9453fd960c71b42c3fd318b8e346cc6cba383db4c51d671b14f0b4f89ba5b1b0634d94b7fb2e0216e8325e20e2e7facd0b117a294b7fb2ce71278b9614398294b4e5611a21d3688d15e6f726a41d5650c2ab2c2ae830b14265b8d2343dfe5cd4b51c599c71b21c3a875a5a470b93845d2653d5c8b91749b2d112471f2bc5fa5255a2e8fc2dd6e9)
(br 117
(k 8 15 0x40493a4c56e66154633ce0285a7c404938fa665da16ab0fb0eebb4f89f558e724e3e405964fc939cf4319efb176222836795f2b45ccb11a1276329c29977436795b0be49a3c288d2a755c7eb28724e0977ea331f1068cc5ca1a6e4194f2714341c2d9e19e1f5268f2bc85a0d560e747d0c8bb8cfb48d3e1ac7d27473a3cb320c8f90f73a9ccb46936a312b5d8a3a0d257190b50d4e5789322ab312ee329d0b50c9b94e48ca31f55ba4939258fa52bf)
(br 127
(k 7 12 0x88ccc5589f41c2c9587d55c04405f611eab2dc9b85a5613e5cc457665a1c2449b4f8750ea93a68a73ec1e56ebb29ed3202cb43cbc445766592613649a0d2529ccb858aba7cab24ccb71ba4b985b0f6e7958aba662da7da6678a724e1655d115d92b127372a249b9d96f7)
(k 8 13 0x1174a4a6a168b871934837b9ce53a7c494838592d7197653aa273adc9690ba5aac8f837534449154204d139d4598935dd5d3e34c1353e49acdce47c49a3f4b55c9c1c75b46d2b21d9e42c930d624d0efb19e51922e35b8a3041bde568d926b310efb4f8fb21621e034b2723ed3e22a8d5645c8b91b38cd29f03ebddc67dadc38d012284140aac8d85bd650e2cdee51b3c7d87b0d6b328ee334d3e5652b38d9e9195675a2abc9490129d0e5f825de6b3222d332dee1d5112164b57657a1c44473cacf359a16f72022be16919e6a34f94f13efb49cf31ce2bd066588315e9f35cbc215764ad665788765bdd9e45c93c2cbb2ab1f1518f95e809ce65a235926280a3e5da8d56b9))))
(br 126
(br 152
(k 8 13 0x2229b1c6445fe6312b7fa1c48e1e3fd0f26e8e838d32fa839fe3aaee6641d3b26d2b7b8bb09d985fe4d8635cc65c62572d25b3b38c97c44d385a7c8ca562fcbb28e464fa16538e307347b2cd3196959c6bb24dfe1d4aac442eeea99c653714340dff0f4dac43fe32878ff4652349c95c46660ff7481758c65c64ac7fd9c7fc1d3f49e1613432a545d94eeb08733a6cb7079a8887308baa9a454493a9122252e16246a6919d63eab21642c65a0e81a5481cbc92bdd72296cb40c8cb8dfe4b4adaa319316b1ae6999c64bde31f4ddd6cf)
(br 127
(k 7 12 0x15b0e92c60f2343c87a2e52ca590b5095f2383903216cb38e5697ce4b1a671125e7bc54719235d85dcacd34eceb12f3a8b99d92ae34f84add2e34555632d9e4ac6128e9595434ce3a89f563191768a8872833b978ab51c2aa830b7499e38cb322e49aeccb7b85793675254b090b45e7234d431dc9bc09556325)
(br 117
(k 8 12 0x4d93f2b187919170eb2324c81aae6e45c585632395c545c88f58c450b0accdd9e28c9d89da1a7c53aae161d2ab2ce9f8ac942d92e2549796856c566e24c9728e96888672ecf313953926c727433cb4e31e737589172471522e2055a5dcb4aaa465554b85a768bce49c92d3c61735297112cd571f26e50e664cce391a2e0c79dd443a9e74d48c5652653d563e48c5cccc77c549da5e95b8d3e2ec4ee3ea1a676f24e4fb8caca4649cdd6250c78c7d2d4bc59de73738d9f19)
(k 8 12 0x56b2cb326e8cb8c8b8f64dc8f26ce342ceab105323ceaab0ee839de5990748cef465c69f25a47d0b92a6e8a8f340e3248ce34bd0b3cd3e232719ec8ca1ecb10ebb0bab33dc4652241d1956a4a41ca75da5645e2aab12b2e307969230ef072e30b9281acd2bb1e697b8e32888f78aa7e76b919e33d1f4ae164f871ce52b59d5619ef342c4bd9ee32ec1acd249a168a9594663eab4888faecaf2cc4ed2d5d92b59a7c495358fa225791247c51b8e5a38e2a53aad7327))))
(br 150
(br 82
(br 88
(k 7 12 0x276959e627c5fa1c79a4c771a69b26d6c2688bcc5279c92b3ee233727223c88a1c29ce4ce4ec47c5ca387b2c0c5358887d2349b2a685a0e71a373b03951927272de7242c0445ce39390713a9f9888f26c1551e2162d2cc04719a69f9d89f08d5f9c6a1cede725)
(k 8 15 0x779f69f2728ba0d4743c639c6f30eb31a7679c0488a4a2ae0e94855cc497d0c98956ef32c41afa5c9972b41e164962a1d6559726599e3e26cfb32c811363bd56499974b80a1c125123bc9625255a747f454870ca46a250626f1513b0b51434e2e4ee16e34f92947ce37991f42d2943d2f3cd1113588a4b4510a739e61de164e5f6719572728688a1e3ee4ea89e62236715c7785cee02a310f24a831662a21e3e0f665c3c92a628385955498c70bf2947de60e665a1c7d98c9346c274a30ba932cc5925cec8891f75bce02bf2362bdc6a18b32769b13656e2e85a0e8e18d1709a8505f9d8d38b96685c965640c59c9c5ba23450b28d95146d0a1f6233b808d3256b317e80cede6f7))
(br 92
(k 8 14 0x1fc949ee8fa6c97accad08d5d82edee8d0775da1d3a3dc46596874b88710246a5c8c88d4b91ecb0a2234812146956aed2acf10e3f877146872e8958e45d9345d946510af4e8eb678fe7b86116d235d9741ad432eb8d2a15e8304e8c4a2348c2a33dc7bacc1a4953de9ae33e93b03975966cf1fcf71ee80a8c1a8cf2e95ae305530aed0233cb4aec10639679195dd442ca744456671c051a9f11247d762343f90325c048319c9f20ebba59070ff4d039409b40867f3eab5465657501a9f5034d4d456646378511a502ad4452aab)
(br 117
(br 88
(k 7 12 0x38c47c3d1140410a7d808bb27c934a8bccad5550d3725288a3f019a98c32d421751e23d2a4f8811312ea2242a54c66644aba4a2c44aa3cc7da7c93405113ec644f9194a8bab8d1f214bf80c2c4b8553a51219cab4a85f4dd2b0742fdb43585533a54b6c051e43c93223014acfa8d1454c5751096d24c3c9124d15624de67d2028d9c86743c95c5dd219c8bd4c33c6d293cd372e8a398c4ea1cf32ae229b)
(k 8 12 0xb29d28a8fc0488a3e8da2e9311112a4da28fb3bd2628c512052f46c93b1e02146ef202fb50d2b4e8e928cafa8f2f0ef92a62534a69d35b5d6331771a7cad8ad779f647d012ecef101a19de8892687a58fb1130b454a5c042055a79a031f08d8f9f677aec47d1a19d2745ecee34a880a3cb3bec5790b49bbc5da021055b1f26e564938bb8d4623e9d2668fa4c8ba328fa46e31f643aedd2ab0bb95a6e8f84fa568fc3d11454a9a3ea1a5727318870f6950f6889a438d3e949469b9747da6e99a369310f406ce32c9acad1f4de9628cf338e5e5153738eb2818c89518e55c7c4a95b4fd2741b8e1655c4a6328db2c27d2541a0256b8c8ca0247cdcaca028194d2b632fb2b25d86956a523ec7c20d3e4bcad1acf))
(k 8 11 0x695d91b7b91771a7c8d91b8584d5d9ee18c2cc5dc6b70a22596e20c69498678881e461aca1c8da5616ab176444ab8da3e2ec9f4acab858ab4ec31d1d37878590b43ed3423dc69ba562fea6a89762eb109654da65ad1f7da4654e160fa85b4cadacd018d94d1424aadc28a4c20e168db3dc60734a99c831a7392369f2230155869937559c6b1162204b19a88a0da5525c048c8a3859c62aab4858977d880b4e6e216ef1d2b38d91b0ee16637193bc358169ce33070d63bc2dc69f9d8839c7471ee2555646483a2e929656220d9f2b1627b830ac4fb3e8d32ccfb4e869719829f02d20636929621f48146c4096273236c188c068aaf))))
(br 146
(br 70
(k 8 14 0xd32168ba4c8390bae95ac6cec85c7ce72564995642eba24cf72fcb11398ba06799293dcbf8d8cb2730742cc11627bc6e036d0bf252918588f8893f5d9da9442ed245d03359e234d0b1e65a617333c4566ba2ac9d3595b0320278c7d0e4052a8d9010ce79906a55f8d332cbea2229d4a9b38c65aeca19c641a7c4f9457399eb347deeb92022aa99c2e5e2accb24c46d9655a3c499a681a1699a6c47aed624645d9368f14f4338c51c95d0d67a2a6aa0a9acb23226e068dacdee504208a58dda44f86994d7450494b9e3614b4185ce5d2ff166257119984f89fada8f177188bc659e4648cc5c576330394855d7481861a2c651b808a750ce30ab29e870346c81afe160552451bbece4859ce564bf80d754d3c63eeb)
(br 86
(k 7 12 0x1592068aa6c7f4d421671ced5e26d0b38dfe4cc4ec2ce30d31546dd61d471abce75ca7c196b93f91f2b283d2d1593883858146819dabc65ae48da6aeb0b37bbfc48a4e32cf12a25849c2d0347c80a8d15759315649a86939c9340a464e3044d9d495455722e5277faac9488aa02919392f24c95aece32adfeb7)
(br 78
(br 82
(k 7 13 0x115252506db450eb79d753106f448fe439069898d22622222731ec79a6cab8f9349388f2cda6758610ff4788c4d164894db9c39880c2d463ad1b599060c3394d9dc8f93b06359e364e13eeb7795623d4b47e161d4871ec8ba168369abc1e6655884c57e6520c77488ef0cad30a626a6cb31dc630d4c218cef24ed32ccab15e55a0cb293)
(k 8 13 0x9f24cbb1625d942499667315620488843c659e73d645a1766342e620754f9dc5da84e72abac0b5d6988d32eca39a649cc5629b2162c6024f90b49c47c6ed247d0b9c8b30923fc47ac68e2cd3f5d12a1ce9b34d624fafa59d57392a89f1ec9b2ac5882cac4ea4f92a448eb2cd022da2abc41855598eb1c659a7cee16419f26250d5262bc931ac248e74f8cf499566503949a84ea2cc798e7599269f1c67597615f0741926cf26cba911061ddee42cf620d0e28c7ba2224e49164ba7712741abd3eb9))
(k 8 15 0x2eca724c7b9424a87f8e393a44c6af28c7f1ee22a919387b2ec9b46d2b7fadcb48f12167ba44b93a90b1ff693c6ca17669bfd2b38d1b1e2eb8aa7c256206775957ac48c9fe7b9465cab2224208f34b03934a5559559551373128e26e56af5656e22424a6d62172226b2870d32dcab44a9c217015788f216cf75a8c28d9e58a848592751469578e92c5fe931fe81873224931a68738d621fe832ed6e758b1444ff559e65ca6c1d6444eb8aa3685d1cea4cc9194775c54949570b4194623d1f2370317ea5a4f0b79a96ba6d))))
(br 86
(k 7 13 0x25f192364d9f69f26e10f1f5b9ce55849b8c8cbeca33bd0b57c9c73a328ba4e1a45343d6795673a04934a8e30759b8d649b3ce726cef9789a9a51f274429424995e9f74bac4be6e1eeb340cbb8c9ce65956465f6ff0814a9ee59c7b8f771abd3e19d3528d56b9)
(br 78
(k 8 13 0x20c4669ad69d2eb1deb10b239dd69b24e3a46226833a54e92724aac55e2d10f4acfb678af21e2bd02955584aa4c28859c88f2af39d3e7482fbac3393eaf26c3ee73010e94052b57a72ef589f44f8eb27e5e535ee38c7bcdd267793655857a7c1d5d6ab7497e9104aabd3e43ae43ef224bcc125e9fbc93b47c4be6f454a5d21744add6e94e5612e51fbe8d340c932bc80947390ba9c946a2becef1d61bc9b9dba6daa5)
(br 62
(k 8 13 0x3ed014ac67a329b857cd4e77588c95f3515e48ca6765d0e37b8f75c89597ea59d9fe40440677532e4cf97b042595f4fa1e4648c9f745579294d4a3cddd6e925e749f61ce9b4dd0b7591b4bdfe7788dcdc589233099f2b3bc9bacefb57ce48f911939119da524ccb0cd4c4c65514a443d9630335809de8ce0d6224eb0bed1f464b71f7115f81753f1911b93c051f4a5ee2be4fcdc4f9623a99f194ed0f1d71f9792928a3ee7675a7c9ba868cc3d1f245d35d03d9ba3224c57a54a3b391b4adee106951d6e955859e5620cfba2abc71a5eff3bd6e2ac4ae6e8cd144aa8f270ea4e66e8cbad6238c57c6d3b0eb1d2e334d5e5ccad430a2cad27b391949dd2fb11b2e53b45cf75789393857b8dfe99cdd3f4d)
(k 7 10 0x392577912a26e9f7f89f2549a9624be36eb135b3a5eff2dc836d15e7b8a74bcf78c9f61ef193a474bed3e3ece31c69bbfd6e911424647a2bd625b919236eb1622c49516abe8a142b712b2b176ab348952ad7218126ada6912621482808eb405195899f4519eb91d67d929749c6888318fa96ba6d))))))))))
(br 126
(br 74
(br 91
(k 8 11 0xff1fe465374f25a2e632bf1034194e57937371472e5e691bbc4c6664560679855c95111572d85b5c6b9471ff0b4d858ae5e657853a0446962b96991723269942815d846ce43490b57a2448a9d572b087c2d4623479a0453bc53626691bc57628cbb24499abc498d7245e681ce44395f2355c7c286224564e11b11918ab49d2340e6e4250b216e915685b5e4a425111af0350455915a687d8eabc8e90b1286b90e8d84cb65649cff40c7b95f2b14257c8e3225c9c92e25266f1183475573746484a3a5dc8e3ee3)
(br 88
(k 8 14 0xe65cc8cd67fa1c3fc65a1c7b33caa8f24c2a8b9246ff359d23e9268b13643c71c0c38c9aeb3fcaf67a5c5793e2bd0e2c723132ff0f62abac2153eaf5da844387f458458e723758af659038591f12f31a1c7b0f60d457a3d0e50c8d764988f11ebb14249a751d1365dae5e6bf11e23d722fd0724ce611e5b24d071731f4391f2068f92b38c4264679c7cb6b94b8a74443e9c65b0e6a141c93458bb17e8e9fe4d934934e9331c64fa073742c85a6e719de4dd398f8759ec8d190ce1d63a5d8a14f89441c7a1accb3a45d8065a5097e8c9cd5eab2320fecb8e89187d2865673176e32ae122848a8a18ba33452461ae570922e379271d57850c1c9b2460ea731ae4a8c88798a1ecb7f8872bc45d764ade66b2ee0f6aa2163219c8796cc572d3)
(br 85
(k 8 15 0xd72bc4c9bc9315e7584ec7de6730a775a3a2763e848752255f2311f2bce6185110aaaf20e4d48d9ec8dc64b50323aaf1464895f1f4448d44ae42a9a629c872188d84a326b89aa1ce33bd1735c2a261408a19866a6996845c9c24e739ab5d1727b091ae83a2e33a56ff5090b3bce313d5fa2e8acae2221cff1fe93a0e4b62ed7498ef49d071079accc359634f88ba05113fce72b20e508d7235792b11f1709689cbed70e61cc4ea70c695aa63acd78b99c328911ce6a8885fa98eb15f0991a1e3ebb0835c8f24248189f4490747dc6b94b81bc8a891435ca042e4cecf4d4849fea71d5222d31741d371fe48d224fa6627d2b1031d12b8cc190735a3e890799193d128ef8a91741e168c99e26e78c75098f9d55ecb)
(k 8 17 0x43cff1d67fa7c4b52e47d1d7885c67b23256456464ee168b99e254fabc4d90f2164550b719e6f108ea333b0fb23719e6972353e1ac4e9bc8c93e4da0c8d098b2cf338e323ac56b2c9b1ee3e97679a6b90b926de2699424b4a59dca5b2c659de9594e5b0e6544e30cb919e2849fe6b23d112a8871a421cd2889966b30a340fe55759751c6ff424e62155e52cf348a1ea121232d5e4384d4d9c64f49b7fb4d3e47d071e219a1e8f9367fa348ca0e2e59657a0d9ebb17222546bf))))
(br 66
(br 88
(k 8 13 0x4dd2317c872bc719661c723568f728aaaa1275c8de6b924a2ec4c9ce8a32ca29972d19656c8dd625a598bba2c8e1213244525799555d82aa3ca756c8c2dca71e8e32ecad116a8a3ef3aaa4b195ca3448e56256cb438f623cef4f8584ab8116f45578b34553138c9aa629e92ba2a2b231663e8e31d455a2a4b197f9e632ca2c94838ff659d679cdc5d8aa5b94e21d972384a84b48b3a89453e90e5d8a323e1e5967321cf38486f3cc7b06a4251e05f4ccf51f59a35730f17632d0719717a29070cba2a6e599cc92a0e95a16e384871a7c1967350aec7d2cd0f7f8af29c53a5677a0e65c3c7793a1bd66bb12e4454e95bcd72d3)
(br 91
(k 8 13 0x204acc9440881b28d746906250d716c54ab95b578d316653c643ccdca2cadfe8f8890f33d113556b9de244f74b422cf42ea1e4bc1ae2dcad447194e789df3d12d5662992068f97685a122b70b2ee96262890fa48c5453977454265e49cf13fc51c247921c7fa12a70f14c8a2848d329d0e35b8e7a12295bfc69cc5094b45d9c64d896c5e5643923457ba84959c6599368c9179288ab4c95b8c7191738d325393647d1979cf4d6069d651a32a9c42d1a9592ee3438a740d1f23e79b8d4b14e8fc2d461344b6569713225dc655d2b79c644b65648b4deeb9)
(k 7 12 0xef25e465c65d8d77ba4653acc6b90313a9aa3f675191f4351997888d15317b8a743cd3263231a64e84b1754f194467ab90759e8d712591b8c43a16235c651a2acb568130ff9da4e95a4715151839e691a5675b8c6b84b48cff958a14dbdd6615e9d09a3fc47bad3a8d1d6488572bc913fc9b7b892d15d2a132d769f0cb5695e264af2161ad06435e6b932de22b49123f093fc2ed0743ae61ecf)))
(br 78
(br 85
(k 8 13 0x2db1722ac718e2fcaf371fea741c1ff155989b5890e5cd254f57e838d74c48e8f348e6b798f8588b1a2955151e68eafe224d1e642e123bd458a9451ae43944ca48819d02e918ea323e87212a285f212a328afc379023f8ae439253acff4e4ceb12a835cf44e4aa488fae90fe3eac491a1c75a624d52329afceaa1086c9f264e4598d4bf1366b92214c7320c8b93929190d7931256ba6e8e97e778d62a28a59d2c8a91da2ba443616bf3288311741dd23589eb30fa8fb1c246168eafcea930813e8a1112e9106872c57647d0b2564d616251cc4890e8fa3a41c8d7eaf)
(k 8 13 0x47c9e935489d6b32820eeeb9aa8abf23e978d74bc9a44503a2ae425d7235c75946650f620ee39d9d6b30aa174ca0b25c9549121d1abb3b94b3ac40ab448aed2620c7ba5c29af7959c6465d6b32ec59a56d342d5e9f1722064b8bab920640d06b310e41aee322868fa1c3cd0b43ae4b328de24449a88d5d9dca2c0e1ecf0ee4ad0f1d64f4599345cabe8a5515e754552e04d59c0c8e9195c9dc3dabc93698f34744591f2ed0e799344392d5ca3a7728a8e97675936af212515768ea4d7e0432cae49e8592b71f26954751721fe593b850cb33ba2255268e249d142e44d8181c9e6b921d093fceea38bf2124549c951a21cbb0ef3ec545d85d944de25845afd0e55256f31764d8bb2ccf334d312f89b1ee6e2bc5fa6c87929d542b1))
(br 70
(br 146
(k 7 11 0x559e42463219622a455647e1278cf48f8d730ad21b43a9363ddfe55c088b9d6bb136f7a2896aec3cd0b2aadc9193d2fe16ab848858b7a38ff2acf47b956339d50948a845b9ee84956072911762b23919e31489e2849567ab927665a063c9a62ec91c2ca382aa84935da73451371d7f8a32aca11562ad2631c858bb1367255509cc2865a3fda69b8486b1165da3e351361889b8495572b1)
(br 154
(k 7 11 0x3dc7faec2a8e33dde66784f955769921a32c9b966659553e0f30f67ab451a3abf15b5d9c69999621b273a52b85899176424eaa124ccb9e85f93756bac5197e48ab2d71d31d8faac538bf3284f8d348e7a6b0fe79afcaab928a284ea444453c93715584c8c479df0f4742ac5f9a66721c9795c4442c9dd457275c7c2ad237f90e75b2caab1)
(k 8 11 0x38d192fcf74450d2762464f3d0e3558bc9556e59844954599769f7b97e1ac4faec5992b22ebb5b956559ea84a19224cd2349d2b22286cbcbf256719a69da2265bdcaab90b21667a444971f4c223aef2a284a3b0723b1114225b7926cac2e32d40e566592388cf4c483ea8503308771d7372e6a21ecff1432b47597192aac438cb628c97b8d4248c8ca5691cf5725f93d03248d732d1114d9dc9ca565da84465fe3fd3641d5651b2d62196ad17eb9172848992e4aa8914e29d1261156913288f8eb65ab429cd6748a771acc56848cf542bb1e63cd42bf2226589b96c8cb2dd628463cdca784845c3cd348c65943197fac4eb55)))
(k 8 14 0x7f102a324d1d23a0d6b2a644b5121e0691c9e44adc67b9553e0f30f6786790f4b23ee91d22ecaa488e33ca123912232ca11a5412acf5560fe47d2e2568496ccb55821dfe79509556335232564b7348799a88c8ab48e548a1e4cf0555ba8479bc419c71228922a869232674891628cf2abb292d176811161663fd0e7950955632509eaac81da4f22c5232accb8c8aba093d0b94fabc51b2de22dd0f24eab0eb589d3231ee0fab1918ff18e58d467719123413c6ca60459887659729f33c3e8f27f8e948972ab9a858c8c65c3c932aaf18ec542cd5e22a2bccb2aa7c65b3c5a606b14b8bb06b3dd3e424c75895542464638a0a4d7645a1c5098ea889322c92e918e31d4265916b15584fcf49e89224ccb55a1de20ff1e64fa46a14bacc3cdc6495238599e21eab48e3ec71eeaf13d4f9095595e2ad0f67b2cf275)))))
(br 122
(br 78
(br 85
(br 95
(k 7 12 0x22b3b2b71f276bf92b270478aa1a889f631f530e657878471cc39a86e78fbac9b9094b62e304a7cb63ef326e43d366452d4c52925337a89414de3e4551d45d0724b1fa1c0ca892949e8a2bf4fa594f3bd0147e7647e6e47ca8c5529a187320f1f9ac6c9491f20e4562f433888b4a46b9152ad6ca79388dd15090d73d47d1a29c9ea87154a5df23)
(k 8 16 0x11f1de8f92509238d4488a3e67ce4f34b10250e06103677d9dea3038d0cea0aa8329cd717d1a24499c3cd7474fb20d36e914e2bd2a1333d2541e5062bd2a5398e4e14329e7a6b0d62bc5528a5441a8c3aba4e243821c6f87b5c4a9d243a9da62024446f9e9e43aa229528dde18ea31e4a711233a1d1abb0be1375b8f854e6b39808552344b4929927217cfe14c493a91a14ed34c9e67a2450f0ae7f23a9b41c83272968fe8d74acc8aa225063e8ea464882911f3e94e4192d779444199449cef3aa850e1948a9d4a0a049b74b049688dcb50f48e0e43c3ec9c7f17633cfa71235f61c48d6b8c77795b11ac711b0f1243d9fd66256fb0ce24acd36b1))
(br 88
(br 150
(k 7 12 0x33c7110af32cc2e9464996692925528c72fc37aec971695fa4ce3432ea4aca3116b3739755091d10eeb5f82eda55d545f7270a35d9668484aec45d9c49987a028ecd425cf633cbf4585d14f52b1d2680a56132b921e71405255d867a854643c8797c5c532b9323011e695a472559a3474846c945f9ce71398fb51cd72fc43ce7170b295a02e74dcba9b)
(k 8 13 0x4cc9b09b799d624c8ec0c5d926f3a5afc0eabed157e24ea1a6abf3bd1d75a66235472325626cb327ca8caca2c05d6166a1a349b544a189bafc25e6e705dc8d2b4ced228f5d0b92ecaf3d8490916651976650bf7597659a6a4dda45d8cf3f93677a844ae129a95988a368a2fc5d994759767928cb325646ceb9a8b98ea36a30f27646c91ca4cf9aa6254d375b67a47448e876115b3892a88a6f3d8a857cff1524e8dcd4ba9291d65db3cd721cf3be9945b51d3cce23a9159b9e45f6da3ae6a33cb98ea36a2fb))
(br 95
(k 7 11 0x43d1d46c5da3694d144690145d465d90f2d0eb106b34064e28ca8a2284bad1a51cb34990e14293123494a784a36136a396a35e6e71264a51f79a4629da634c8ba524c9a63aa4e3639c870be245478aa3e933cdf61cc832029181d41a1c38906e710d948c18fa4a96bcdd613b87a3e8739d1b09347e07170eba892996bcd36a5)
(br 93
(k 7 11 0x21ca7a2a34793bc77b4c75871518ef0ee8727a1dcefad92a79879351544a8e93a932798a2710919ea35f621a9112a1dce64acfb43c3da69f22e2a812b354198c419c4a10da284ea9b0e215546438ee8d8794724c4988fa5a9531cd4514954398e9b0e243a35f6cf)
(k 8 14 0xe713273bcc5067a434e94fb4d0326c73879a5ce7439d27d89b29c4cc5232a1c8aba5a6a507b21e8725c11a7b739ac957989198e6b255d61e621d1b0f19e4a90979b9d361362352d1374b438514b52acf7d94528aa71015390f4db9c56495cb50ea5698fb106699414b5f69923e34c5277a9546b90d60f6fb6792b28d3eaf0a73192d46a0211d4dbcc26cbaeb20e1ee1e28aadca51f25f011e64e990912035b3c93943ceb4265e245d231c91a28eb20c9129d468d73848a1e8d21ed31fcfb1239483f9962ae92463cdf67391aa352895c3ceb06b21e6334e4e2570f3ecff15146959271470f75a37014f9034ac86a4e4b48aa4656e70fe4bde6236b6544adba4259e4ff95c3c9885f7491143e5e83a3e5cbed9eb3)))))
(br 70
(br 132
(k 8 14 0x4bc9716ea31ae45d221e6bf0d75198e5986b9b477a457ea194a4ca69371a6919062cf2579afca394833ae4b740c495e681afe7aa71d696a1e27df6558fb31c51acd42cf135558f33ec799de91a8cbf5093d1f68d9ccb905a0e4aaab48d2abb0759cc7d1e8559c52596853a7b751768d90f12f2931d1b4bd23ce9c49a8739ea3f111466392d5dc94c20e679cf51f28c5c936638c7519743f98e519235d9af252a86796675a5c8796691a9c932ec259ae5da8d0ab1)
(k 8 11 0x51c5d0f48c5cc6d0d20e8b8ab92a1e91a1abf0bf8b89987cf45093d29c83a4c8dc056643ca723e93147015b9294349e855869fe995dce4808ab1573d5d8ab13524c6755aed2a29b1728e9bc3ca397680c6c15899aad37afa6b5917e31c63a2e1538d45624a441a841cca167acc4c89b2de02b925210d28ed3294c972bb0978097679a466b8672cccb142bb8b8cf2dcbb0bea31322657251e02b30be388ee2951ecb87ac50b2d))
(br 66
(br 150
(k 8 14 0x1292b6b312a47ca1912b32bd32e703fc556643d1b0ca9523699284ef5da7c60894a649524d762044da6566254255069b25d72cf26e699f648c39a1a91a2e5ccf4d6194d32850e47c4499e0ae5d5da84cc92748cd323efb24ad29951a363ec9b9731533c69c04f348c8fc6cbb4aadc4b94620c718a841d4445d0669a8d1220cb349a944992e12c811694a1f432974811ce9325ca50cb2e8189bc937d89f3cd2f513f93702bbad1e9589959b9c574aaa11763892a9b972fb9392913e28efb5d99e73c1d0125641e6e254cf21f3a32d3280c3e6a0e6bb2b65caccd717679a1e1753257bed6eb1)
(k 8 13 0xb12dc67bcc2dc4a4bab1446128f80bb093fac4a3093b3946b78abec27d822e6122569528d1b1692e9469f8ab4c8d82e9d58224acf29b1f8494b808a119e7d5885b8c751becd329a2aafb58942529f4979251722952932509b62b5d0ea1b4a522e509f6730a52025daa8cf1eae58225c8fbecd31e6878a52c5f6255a62c6b72ed4273117589273ed9e52a3c588878a46daaae61221e2eac4c1166a505d1e582254939ce7d589425d94534d6e73162659275d96e163272ddf61fcbb1f6b74cda6ff0a5368b71eae62b3d14223f550835b93767a8450a94938489f47cbb33c266514f93243d4e3ec25679273d6082e92e7da7c3ee8693a647393e2bcbb0ea84b916628d2714a94359461773d91adc99a5691a3646d0f97b4e2b0d))
(br 82
(k 8 14 0x17f5516ea10f331e529304a1266d14e3d34aa19e8a313eb14a4f334e5a610ca508fa2d3473bc5f9f44d434b99e8978b11e8fb558e8b7252b30d3409de4ba8c2ea4ab10d738a4abf968951a6a329cc72da22c539aed328cab3fadc932bca089721d4e4b47db4d1b45ca32ad093f850ebb0332c3ac6d26bf36c5486a4a47c49542a79e897a3ab331c2acf353ade723ecaf1d23a5f63a55651a36b72024988e994e25b8fb4f4fe91a1abf8aa449e93d23e8d8ef55cb435c87cad3b46cbf698ab0c695156bf7dc54fe196e70daab156a10f49722a47de6659f69392d40636bf1fe4ce36d34992526a2ae2b0d20234c7b1d0ab2e48f0b92e95629aa90f45503436821d50d2aceb50cf54ec1)
(br 62
(k 8 14 0x4543cafc1a6513092d84adc1a64b5b97e33d01189598ff153ca644c84dd9eb72fe1219eb30f2ab2221ae1d3686394620c3b4d30ade2aa10e92285d59833c49ace72794c92a236935f849994109d21f6cf24cbaa134d6e911420c6bf4c8ab34d1b5b9661fe968fe1fcb8cf5569980857b9c25e06698517d9e6b727a0cb8aafd4b489a67f9d243aad2621d031421ae7a96bec2ddf681abc154959ae7a4547da85d293aad9ec10a1458574f7122fca2c442ddce43d7e22c9526d4277a3b15308551569bd74aed34c704a57d3615d1d458a895655519df151964d91b286c7388a34ccb4f2b1)
(k 8 14 0x236912123d0ff4f851becd346d6e58c547986f1764d9de69a571555a122831f33c49df68d8d74ada7155b9b43a91f9c97d2ed011ac50a3e7d9cc8f608a2aed1f1752eac4ab848d30a7288d31ad76ab33c578fb26c7fb4cc4bbc97559427513e2edfe5c8b95b849144699de8f9e5564d2822dca17f8bf2ed1e5d8acf4678cfa18b121e799e83d4548a99e4c9e5821e44dd1f4887507a5455667926bb3cc5433c7595134c9a9f264f2c1c8c7454d6224c3ad5e4bac4a9aecc23693d0cb4f94d1d657975629c89722c9b0baa35b9845d94d5586946d6e145726d8a840526bf10f8d92715e93a4c83cd556bb3c8f309a49c545b9e7010acc6d3ebb1351767f4f8a1c3d174d8b940d6e50b3d832d))))))
(br 86
(br 138
(br 85
(k 8 16 0x21c3c91f8ea6a7f972bb2322dc5d9a4f2911229d12734a6a3acb9409ae4b5265285523a4266a499a4244a11a5765ca048f99649922a5baa8c4391628cfa4a91d14275ba83fcaa84b9c439833ea12a123a934e850a04ff26d192e43109950a072332c65a4cda26cff1d67f92e4d955092071d3cac45c8eb288c10d65b954d2519621f41e5fe991441fe79489462dd6d4252a692e69a0a3304d39504734a441e576609727399684962551223ca566a1446084ee3e919ad32f11c648cb71363e43e062ddce798e89f9b45515584a5c5ca2ca10b340d629d0b943b04509ce254e78e8d73fcd226c93bfd3584996793a8b910922cda1fc7160922871c642596a352cf44dca76085517679102912953542dae24448dac53c8c9317621cf335295d61ce910d2739e55513a60cb63ae9)
(br 115
(k 7 11 0x142b728c9b88363bad2b0c7588cf4d8b733d0626467b04b1498b129546fb21257848a65164d83a4b76931c31a8df626c7b94b279588f0914ca749ba06cf1fe43d4ab19d86324a9313a2753f3d28c4e885938479a89e9f632b175acc5191b4988dc952b0a5869e249d45364347f98e51cec4266e3ae1acf4a66a48c9314624e5e58bae32cb)
(br 91
(k 7 12 0x16c57a1e9b12324d1f78843c7d2d87848b5c3cc24ff48d42bb0d625e362450947656b307bd3d728e90991841c9c2164f2d1367fcdc7bc25422a71f212f71438e9ae93cbc8593228cf5e2e326e45a36878e30ba71a861247d2b8e848a85af030cf9b8912bd4d2144aa18854991d2a7699689323ad1b8c2554b2d23f039e871abc968553cc75d222ca526c31ae4d73fd62fb)
(br 103
(k 7 12 0xcb46d031324d962eb0c0a6d0b7592593a6a2568332ce384883212759227f2129b9ba8436875a3caa3e996489264ed0324cff4b8bb3ad27216ff41c649391f284a720c8ca1acb7596626e65c65fe8ec3c4f936578a7ae50e499fe4b48ea5c8747ccb09dcd4f3379e84751c8f27cb316647b1ca3a5c4ba6d621a4eb0af374edd2fb)
(br 79
(k 7 14 0x3fcc11d63fcb98ca0c424105feeb598b971a3677a5c3f8c728d0a26ca32cce357926f10e320d8e46ceb20c9b92b3a9fd66a1166162c72cce327499968b3499235789b0f2405fe718a30d27f24e6e4dacc15546b921c2156274b1e76fb0a196a461f6b9434c73fd8228437a94511a4af1fc7526c6320d0a19c97b8c719fca724c3fa8de238c8d9c69194eeb1e27da470921e8c9477dbfcf2cb)
(k 8 15 0x6f32c870da65a4631c45b2dfe2e4bb0b92ed0a8199479212cb3fd0e4d8d721c2ed0e6b99526fb10e22e552d87d9feb92cd0a49a5c84a46426161967f46465a326f7f84587d42a12c74386d49a84519960fec709b5ca8ca72bc719430e32d43b2c9788777a4d2e162518b3919bc65bfc429360b6a363832ac596870ca22c9719d9660a4df625af7136c10deb331c6588559ac44bd8e42c9b65a1c7d96693508aba9c38c71a6d0ec72cc38d728598ea32bde2a5))))))
(br 146
(br 120
(k 6 9 0x52c8caec5d967999c6751ce558935da74b723e3ce5e126e7295467fca44d929468a32cd3e136e32cab328d4a55d655bbdc54d6e4f9e673a76758ab24ceb2ecb74cdff3d)
(br 150
(k 7 11 0x85a955925442d3e24f0b559e44a8eb3c9ee719341b52a38d0a13ee31761aebb2aaacf25a45093b55d66133d1d65c91b33c938c9565b842b9d4b0109b2ad461958e22c43a94a1137518f3639c655a34aa424b92848b857106125ca3519428852ac63a346b90e55c2484a6cf2b10aa424870bb6b8cf84ac5423ccb32b2eb1369348c8173827051b295408c9322c25569d)
(k 8 14 0x434791ee52c8c8b9ee5d66685a363acff81893a7aeb19641973333dc934fc64498b93fd9652d66938ff40d1747dd6e72062ec49cab3d3c9011cf3317242c93a5c0cba9cf2743aac7b91781a36659d647c4f96ea19190b1d73d0ea01a1c22879268a39489512b41809174dc799ea44af89b95531245429d558451970129c9321af716675880bad273fc06c123a2455e9d2dcb173ce48190b658d206d5884b3ac2d422ac53ca41e471d5ca32d851ebb5963ac51a10a63946b11264f92331ccb26d627993a5b8833ccb32c4eb67a841a4a9c7e7a67a5228cd747c39a749358aae6e4a4b1276ada9649d6633d36f315f4d966a7a764e49dcf68683c0d1f09b58c6c498ffa1a7a8fb2c4bd9e8fbadcf09)))
(br 142
(br 120
(k 6 11 0x27c1ae529912997a4c176658ccc34ff24eca6b9e8cb27e5e751265d546a51963046596e6d5384d15647d6f097182d926ab27a1fcaa36a5ab75d8932ad3a95)
(k 8 14 0x1347491aa525423e28cd6fa09bd29d4953c90f0939adf451b9c4c8ab694ea4a9e41c56233c58ae52b19a8a743ac43c7280a34ab274aa156738e72bd3e7909dba9fe74a523ad57191d6ae9d23fce99aa34ea2bc5cc646793a9f1362bdce931fe719512aa352a12aa712a931563a5c68d52b042c66a19f5151d29c88bb15e5d963353c93d28caecd43ca549a8bb4a9ce5546850c2a65046926654d5464ad44a89d43686b468bb2dcf33d077328fb26e2dd2b1f156cb2a8da49ac6ab091265449bac4f226f1954458a02404b133d365795438cab09072c11464bcb12a8a5a64932ac7d926b132a569d9a8144ba46b3c91a6a2dce3b29715460279424559c6b10d758851ae4af4f95640a752a5448ba545187112e5558c254b2d))
(k 8 14 0x24c246a2eb122ff05594c24249d224c98b2c93a3e27d0e7bae5e221c358544f6b2eb35c930a732d5625d9e7392709aa9d44d9d63c5962e47bc251a604426eab28943e9029d1d6849d53e26e3eeeaafc24eb46c84c9d0b252ba8511d6811a4b9b2afb2d678939733d2cb3115e989732d06f0967a4b4fb08329d1a25bac256e850654690132d5649c63b9c4f90a28d26245cf514e9373ac32caa42a7c48a3e4997265aad8255c4c90ad705d6ca553c97524f4b808a31e53aeb08742ae65a1e665a4c7992371a7c24e7a71946ab2ec3dc3c9670f959f60f2758d92b2b72996b3e13351c649996739ee8092f0da9338c5519673bde1238c931563f94e49a1c9b91f55ba4f76087f14e5cd6424a8d2f15198bdde208d65a1cab196a30852e50e38cb951a12142b32e5ee7f1e250d9649cab9568760a4e5aa5))))
(br 82
(br 138
(br 150
(br 95
(k 7 12 0x1f71d20d0d092474d719d121477dc752b24ad73fbc4878892026b96d5e21e7f24d2e5587b8fed71562ec050d519841c45a2bc9726d6209781a1c5d39cfe419033eca19f6632acef24b0b46d2640cd328477a4d326d069c2c69926fb46cfec12562bceb37837a0e1618e9b276eb25675a0d0e1c475a8c2ca6c83738ef2af2b2de4ec9b0f1030115ed7222835593b0b2fb46c86c2d269d)
(k 8 14 0x1c5c644adc3085d388fac12a21b49d00ae4eb182126d769a068f8b731ca1718e3658a135cd3266af1a6cb10a55cc7448feb71325089d419a6b32ecbc718971fd721f659da67f25e8b26cab2bd6e51c308afabb8c285a67d936499fd1b60a5427cd33ec8725e4393ee31ae418631d64dc5cd27f0921e8b29d5c8699ec7d84ddf74731a7c3891222532e70d392a3e3f90717598e348d0b216d339c3190e4cbec5b5b8831266d0dad743d011f66b9722e5966127556a327608369cad0127c51b5d721de4dc25275b92945c45a57275b431b5d66f70b3698b393a86a8a162ccd707a9716ea38b7a7e76fb3185c8e235cca6d1729d439424dcd71376587f59cad1f8b82db4d0b0b96bdb652b1))
(br 158
(br 80
(k 7 11 0xb71662dcd31dc94578915997e5b8b332cbf34c749d4770d10b578cb13ba2b4d8210648d1c7b955661fc499b50f2457e45cb342d6e7303d9b5a648885afcb1659828f0d769936938cb579661f44bc5d6ee31820a45f92255268bf368faab)
(k 8 14 0x632dc5b9969715e49e76fb39c4b8a32bccb369220c6af39d3abf246052bf3196e3f891abddeab0b73891216e85168ff0de57b2c719f673b04ba12a751568891769ae48badcda2e45c9fd0b15e45c933fa16bf3044b9063ed0a5797e73adc38e46819fe5adf62fe568591d1df458b9095449330676d3172448b71979d4a8915f97574982ab1ed5487a4e9d9475c9112fc71b2c93101b4abf321c4225feb703a5447ab30ef35da64bae50a3dc2e9a63d09734d0ab923e3ad3bcc9013ed0347c52bf4e8cb1069d2145b9f64b9563d488590937dc9c7d9c73b2ad0d059699c64997e7db5d8341))
(br 134
(k 7 11 0x2bc55c7c9339d0b1fe3fd17698f134dc63c4a1858579692ebfd0965a372f23627c4fa56e346d0b788a132da649dcef715e6089724ce7328eb1a660567274e542e92164ad1b3ae3e03b270bad35784ecaca9c6d233edce4247524d960ab1bc9c9b0feeb42cd343d42bf)
(br 142
(k 7 14 0x1612f2b0cd48fa6f392235d1ce48e3f510fb81877cdcfb2c551404e945d963a455cd55143e3e28cfb73df4578b79b8b799a7625cc12bc30974d3978ab2dc1273a2ae223d518a30ea94a76fb1de5bdf68bb4d620f4665966d16e917486f3bcb7132698fe6d154b085d848a99fcef24d22889823d5fd54578e32e45b95649d9d2a2e4b32dce7166af519473bd1f126fb50d7ef1)
(k 8 14 0x719d33712f5e66e58e87455041a6e99b923778e92c4bf7d8bf8fd545f9e2284f110e5f94755418ab0ab53afd222dc58a16d33c4ab1ee85a46bf50daf250c63a4da35d35328993ed1f50aa238c6092351ec31f788fb10ab12a2bf2868fcbeaa4e4b10fe5b9565f962698f4a117e24d621ee971f6d32ac4ae22bf1e888bec9ccac5d3bd426127242c7f38cfb2acca2bcb72ac9b24c439567f31d42c112a24d7e15f2b7b9cef1b69f44edf64b95620c77a16af202935f8fb7385f9a61a6f712514afc9b7da08919577d504fb2fad31a63edd223e6baacb318c81a0d7e4d0d7558b6ced0b1aefb5fa4c5f89adf4e215541939a6e732893252b31ae4cd832f12557a8ca38b3959615763e46d2b92afde29d)))))
(br 142
(br 120
(k 6 9 0x47ce32e49d1124cd4e34cb72ce47d6f0971a54948772e47f0ca799d6898f8205e655c24b589f2e677172bdc6a321a599f65b8a8a6b0f798f34acfb24b1f46e52bf)
(br 150
(k 7 10 0x47d7f2908345cf34ab8c3f8974a8c71e68d9fd7f010b94acc634d371821c5de93948b728729146ab305178f87f2e45798e155a6b11170d8b7559e6a3305c7091337d9de8091f40469abc19532b9112ab5188d24631df64b9349c87759926651f459b4d62444c094fa8c04a19f680ca45cc7d7e9d)
(br 70
(k 8 12 0x2cc74a4c599174a4948e6715fd143d84b518bf0e24898e59ca52624a05eab48afc9553859a8c917185540c268aa3698c87c5c4f62281926f358c241eea251d5d598571e6e731d464943cd664d0fb799dd1724d6224679957250e650e0629dce4052642623451724f5352e95640c7724d1f38d457e74a7446e8a34c4896f1de52bf3a479c7d3a0cb94b4ce7272ab2061cccb9491b80afd2626c5b996952eae931dc6c1)
(k 8 13 0xb71571f0d347d66146e734cab11f75a06bfa8a74638b2d457e4dd0f34e527189d43cd358c243fa3e5389317f01a284a5a67dc0c9339cab3a41a6939483fc0ce724ea2bf4e8fb47d5138c92ac53584df4948ef29ce32dc5fc040a9c6e91e869b8c4491f5b8249b42ea4465718aa952863226d948a705d48ca4154fe891eafc248675a636976ea4d471b4cbf88a4ab1848948e34a9b45765e4a87f29d01419749e93dce9518084ab4d2657509545c68f8f58355))))
(br 96
(k 8 14 0x12d126fb27294b8ccb45c24e2e4e94ed3099a6dae53bcc6b8d3284f13cd2634cab4e92d12e9d4a48343c949c653b4d01212cb9782ab8c43eaa9692e46909658a47195d53a867a870a775a16285c624d17698831fc932751f55ba4418759363e51420e027993b2d1e71f1dca13f83faaccb1ec6326cf11e250bcc83538d347ca58c7859f6d70d751e167dc9d4549afc4d9171aef35f89311f9aa8af342de257c49ca443c94cb49c5fcac6592595c5da6f7)
(br 120
(k 7 11 0xb7216085246b2e32630b5b89d13a8539d72871064b45cc7cb344842a24c71e6b3718f352c96a3e73ae53a49a8cb2a5a3ad890bab929c759e7258fafc51a5645d1b425e66b892b4cd7131514a373bcd7238c2249b8bbcc9f5b84fc6c2249f5449d2be2f2b35ca889b8ba3e8dbcd66f7)
(k 8 15 0xb9092891a65060203180a0cd344a8c5ca1c5195e34c874052b5b996e324c5796e38cd3418d32dd3e2ce0238c9b2cde66bbdc29d0193a369999657869a343a996a17b88721e195ce174f750956b321e3ddce0ca893dd2947d1b50adc20d6e3aabe7291156518cb24abf498f327a69a1c174da489e6bf538ab3ec508da2855e55a1dc617e96cac95b8ce708795a5e1972b8bb4c1cd6e2857e5cbcdef090d743897cb425f2d51bec25b27959f6799d6e722e22e4fcb50a73b4c8d818ce285519177ba3e74a3449aad6642438a151f4443ad4621e8b411662cdee34c29438699f685a1480b9c6351cb57239c631af415788d1d61dd33511e685a369327a50603110eba093d1474546b9caf024b5e168da56808591f655a1701262f3888a3c9d0b1ae419d695a027f4ccb57e9d)))))
(br 134
(br 85
(k 7 13 0x22a44e93cc3c8c151448badd23cc49cea911f57e11493a1ebf21679b1d0e531d21f50e7b24e4c52275a2243a8c438fa488aa468913d9273fd82123351af27051bcbaca8c763e25aeb273351769e9275fd16224d0f2748eb3ed8e455355fb9c20c9b1f58e5d8b31ae7a22aa2a44a2c75d235c22b050e5188bbcc8aa031b12535d230b5fa4c8c92628e163190695841912531c49921d76af)
(br 103
(k 7 11 0x84a84f107b9f4fb848e70de7bbcc3fa1e754dacc1bdd623e959bc4da6675a0e324cc8fbade207996a151f0eea1878870ffadcf5f6bb0b9c650624df64ad1b59abc4d51a2ecf33ed06106bb1e287bcc9721296bed0e1dc42bc451536e725deeb9)
(k 8 13 0xbf1669303cd2d6623e775fbac4e52d59b5c3d8753b9570f1ab9bc31a5c9a86fa2a350ab903de4b097991526aa2a35d626d5e26c4dbcc248913cbad4310f4d9017f8552532523b4529dd6096a32725d1ece948a343a842cadfe4acfb489e651493c55d6995988325a464ebbaa1437d1425ef35383ccba9b20d7e25ca71e2a290af76985167a6b122f759a3572e7041d5d0a444f70f6731467b88539c793ec243d957a5a56d706b3ddce912224543e9e50a49d264043ecf495d2d1773bad6649492bac1549b1108d1e5d615e1269a147da4d7623475c444aceb808f37bb9d724741dc833190b34e2e5d0b3378b90a3599bcaa42a64598f1418f74b9a63c9d55e9f)))
(br 88
(k 8 13 0x5b54521e1f5ae3b1366bc05250973d91e4dae4265666b8f213e599f4afc2433d665d94691ae5f635c45d664392eb93bda6851ae4e5665d83eb5d7e35c6b9f5f64b9a612b1f0b375cdc75a666ba6efb8ea4c809f62ac8f1160aafc9524c9e9459a85551632b37589f2ce1219c59aeaeb4db9c59da62e49b25cab1e666154408042fcfa3a9442fcfa795144068a404fb193685d47d2b27c933bc55c8c5d8fa1bd73197589f40546af1764da1e9c85dabc95adaeb0753093b26b61c0b5d1143c598bb578b37fce4aa31caf2cc4acbe4ab5cef28c9b3e888a4e4dcdc639ae599465dc9449bbe12a1)
(br 85
(k 8 14 0x270aa48a8433abc71124338fb8ea4c1af75508a123b6763a8c759260e65524542438249142491f488fe4d9ae6b5983ac251d60833a0c95224712655f3d0a72686f5998e49819caa3ea84936b8d7579110b39ba4ce72be3ae92765150950919579ce1ae3ac8aa12bc51c7c95c2c5195350dd64fc8fd0e3a6ba1684a06fa146af25628d5e3ae3e85a1e3530480a5619c399c5f6e72666a4ad0f0a30123681a571d8893514f48abca7c247db5c739458dc752623b1f217030e935e324f64e77a849f9359b9de93a2eababe46bf)
(k 8 13 0x489f68eafc8c9f60bb2f75acc24efb20241bad7e0f6af3fc4764efb4ac48a5e60d2f93bad669907da12851f64aa4d761f44093274a143aa4c9383abae7a7ba56699d2e7598515c8d33ec1d5062552e59df6b910249d2248c4cbed4627a97965d6b357a7c859c650841a4c8511e4d9fea107175849a0d0e63bed762325926cfb57811e3257d36a10ff7bbc51d22e81b9d0f1362467afb5991f43c4bcf44287b288ea952568cbdd72cf))))))))))
(br 115
(br 142
(br 82
(br 116
(k 8 11 0x14118a91272a908fc4e729d0cf65b04898cbaaa37151a64eca32ad9e34c95e455546e2a8f8d315ea316160a368a946ab85c1c32d4e9985b98253aacc1b2e16ff1124dd8a47cc515e1b4658ad7ca24cc4aeab1522a62a37214c89310285adc49afc2762ab33a8a188399cad092aab35584ea4c8b12a235064552689b0446b2c9b1558a93d8491a9cacd9efb1a68f95644d6628e84acd9e27ca71564dadc518a32ad0653afc41b3e16f1)
(br 132
(k 8 14 0x511e68d1d6bec949a92d15f5ba4e49d55f7152ee51d565f6769187fd3c9d97755d0ccb92c2c819964998e156c12aab732cb99090726c26e870b09b63bac5b94ef32aa5c8b760bed2a0b397bcc92a9654676a7c0ccb0f397bed270819fa8e9dc2d7e3ed030a25160693cec9dc5cf322e9fc2d4701137a593d32c78cbccdc190b32c51996a1bac4485491a8951accd39d8951d6cb50cd38b89fbc4225664a946eb32cfb34d571f1552769bbed0d1728f98f2f2e84798ef332c9dc0ceb42d46cf)
(br 128
(k 8 14 0xab5046d0bac10e2175661fd7e44cbf60bc48688bad4a096aaba8a24bc91310649afc388aaa34f6a22ab7917f213685d28a8a99685afc4587b211cca089d32a8d220a5035f41cc7b596087f0a2c11565b93633d665d0ee9396649afc3ad7e59936a378a6426c9725aa37889b44c3f91e5d48455a8d6a196418febf216a344c974e885bcc5fb2c3f8baab60ae47999e4b5322bc41adcc72e48190649b052a122770aa8f2ac1e9133ccb33a9127b1d640d13b7a8e2425551e164ac95b2e668313a60a8e7f5f8cf27e4fd2e2a9c46393fa2c454611a78cd451e43553522aa99bccb493a7e2fccce7e5b412f23ae82147470aa518ff994ca7a3c459916498f19d9d449d163b8fe9911e4d96665a26cf23e1ec8b29a7aabc4d44baa9)
(br 120
(k 7 11 0x92b3c7989d5992b1f166b292351a5e3cc9b972bf4bcd38fc34ff1ff150fa7581dd12b310d75a4cd30eb79932699ec6384b24e823d94e69a6e3e4ec72a662b131722e5465849fa657e1725d0fe50d8e6094e951565fd3f79afe561563d8e631d26919a6950e54a89b2b572a38f89b0bba6f067517ba7a76a5bcca5a72aca625d6a31718e2e57e5b95e698bf1dd4645a66270b)
(br 122
(k 8 13 0x1511831f11a2356acf25ac509d599134456a5b98a2dd2116e4edd511166e516eb54b6f28907dd04a0923798a8a7445ca12a25453410c528d65822dcbc94428b152d90a645a83f8a38fa74a7a089730469966a790ae48f8aec7e2256642a90d39ba3e2cccf7d8a741cb332c91c5451d9e34e2a62976422ceaeb146394f3307b5996e4998e275364bc7c3a933150b92cd1a3f936cf898979f65453b4492613d571f0d355933150598fd1a3fb3d4739)
(k 8 12 0x206a71e6cf272485e70b45423d4e25503678ff1e72185a2b2b1725a8b381c1c4fcb5889731f0c14f4ab85a3e8a94f42e422cd331065ee0e91c2c96c567298bec28eb55553d8885ccf4c547e8a3033d13f266070b47e8252c929fe27f0b81d06a22d45abcc4c91154b14578af54959312a9584b9559e618f410d236995330b0f323552146895a9ca5cb3e4228cb5207472821e713a8b145a913819f6274b55398b3d146287134bde71f20641df651c81d0cfb32e42282ff3ecf3669171e75789c2e730d))))))
(br 76
(br 114
(k 8 16 0xff454668499eb214f4cd559070ea910ab81b354ec12164a5f64794e23c4a94f032164dbed9aaf27e2548fa4d2309520df6c18587f1274f47e2a9b848d0d1f2568fb0435c554eb70af06591a8c9b15e334af20e7e20cab23d82839d4968fb44d827f8590b21a2871981cfd0753885a8c7d8d34663e596172341d3ab919a9b86b29e5f0cd419fec17da3e40d36106d326d52119819e69312266b4c2e99e9b53b143cde248e32122ff40c949fe7da5a879298c9765e5951918a9bd2c43e1a7fa067dcf4f28390f48d1131515246ff1a7070ba49a2afb9090d3cd3b0d30716b8cc0c8cbecb726d4626ca289ca8b8594a2a9d10331cfa7aa1e90aa2489217fb14359517fa9d1121a4a4ca43c914e98ecf12da7a32afa861ac35ddd07a5a4e26b3)
(br 122
(k 8 12 0x40453aa4b90b753bc4cf1a634d4e67b04458f1579a62dd8315126578af0c72720291156d35990120327202d3608c126e24cda655b92d549f45c891548b3166551a6799666d1725987faccab0108b59b3e42122b911632d9e2454e44acde258451b3cb92de5a8d0cf34e5e3f8d3578a9147072b2435e2eb247155f8e911aa32a4616723ee5280a2b2f0be1e522879d6ab599130d7270d647e26d32a43f90154afd829d0d6554b3908658a93909b1512197accf2454879d6b34e89348d214e4919f72d548418a447aa4489067993a39a9c759fe90acd82c5)
(br 98
(k 8 13 0x113256b30918a96616715958b72ce42fb035a9da64591559c1c26d66539031f640cfb5fa26634550ab213cbac8c9132ea422633948453d44f29b548a08835f8f2eb4e81dcaca76967913a234fb9cc4d19246a2afc25d6e3ac9b53881d456721488831f64d93744d52c7141799f6b72624987920e7775a9d9b0d19e59a2a2dca712b90acdfe5e52145496aa5362cc4694f2112fa88fb11b5990a2a790b31a8c1454731306b599361ee1abf488c70e64893aa70638f239b04aba74ba48acc24ea2a094586aa5d701)
(k 7 13 0xf112fb28bf3c4eb5511323213602bf759224055e4457345049cbde210b35bc4e912f5493123eeb2e5e274d94ea1d648c045393c89891a9e1a4bc4e922b380a0e679ac9f99e83ba68aad20e41e8a40c948419970b18d545594f4586b347fa0e5e426d53010859b4b998a4675a02f156a54bc9134f5e22dc9b3c5d23fd1f1461f669d570249caf0febfbcc0432e16e94e92d2c29095e83d559b15))))
(br 70
(br 103
(k 8 13 0x274f51132e88b32c9b44c918f344d370d2e294923749f689bd53ab31d62752231c3ed369d09d38a4566c530474854c05d625301489363ec9eb043c8a33eacc63a6e12ad10348879a533d44e1a29d0d28ccb245e215c731e27d28aac89fa8e52eb2ae023ec909a490a24958a380a0e7da27291d644eb241d1349a469fce5eab528a5492226e1247d0f0cb4b9590e7355593e1755148567015a83c87b89a74898f3358f255ad61a2426d13e485564b9e691ad4565363ed56791399789789a75eab9)
(br 98
(k 7 12 0x10d69a443d8eb499a621ac717e7fcfd36b512e1d52679895c0d36b724641d2624474c8c485ea7499b076989d4d9e616494a45192745aab27975a9c29c971ce5244890a6c29a5dca3ad821cc878c22ca6c44a3260bad3a1831921a39545898e55f8712b25990ca4948350a61b394889b06313af39ca430d14eacbd445c63acc04ff3c8f52baff1079ca45d2b3)
(br 128
(k 7 13 0x2a292a6aeb0ab9295297acd4524aa2ae4ac87190892a7eb3788b996bd46855241d725b897c24f10f1359e4a928d66ad0937d9e2909a681a264a49ba53211115ca532d838ff21626cf3590f1484d65197eaeab32920629c75888f15464a56ae67e157512da496bb290ba56aa429c6a794b5d6b508995e522cde232d7247879558359e475a244b897a266b1e5665653d089acc85565fae56ac1)
(br 133
(k 7 13 0x3ec5a9f70d3a4115725559a2ddca1c45ba6c951111ee1a8fa9cbf41d6a56cfc5c95d6598e5f94b334e92fee32314e8998e17e9d24a2aca79ca26b586a12eb26a16e74aa52a2ace932d5a3ad6a2a4a5aadcac1)
(br 83
(k 7 11 0x2e41a6971340c5489d488e5272f594a7b850b33c63e2d45aaae3644495a3259ca466c244e89b5ac36073f13b908f52e42f9d5e27f971818a5a430d3d5e684c8c4895627490bd513334e994c1c4a4a98685d8485d1ac79252f5598555683cc79cf6730d226349527fbc4899514e61b2940d6aeb)
(k 8 15 0x5fb9455ba4f53ac0d6cb2ac83a8d6a26d7260872a133f0b996a0684c1c929477aa12eb5f8eb1cce93fc89a0e849f67f9d21bc31f2f7aa04ffc195c327137aa1217437b960644d437f9ac7d86b3a5568ca8a8487139607473056619b2532d133a486925799f6436060d6a5b94f528640cb8bd6969bdde26b321a4943586b5f96b4381a367acfc59913869f684bac436868991b44d6b0749ca44d89cbce7e60996212c17d94534e0e4e4f1079087a1a8c35097583c596a92dc368f175a6c3c8b91e29b25d6ab326e60c7b5a92a0d2f526dca66a12a312a26ceb41d6aab448fb41ceb42465aa40d651bad1394a224fe72b509b75a0eab1e665936b921e27e75a1ef3868b8a4b0d7893925a97c4dea1cc92bae12b33053b1f))))))
(br 64
(br 85
(k 8 14 0x4a632266c109a791470b5cb94849093a89f1fd4642ca722ac174ab449566455465450b224165ea8a9ca78ca440e1b191018aa4b095f8c11eab34cd0b2da6992b85c55d29d107868f599a3e2e602499664c485c1ceb0b9406cefb32d46b51193ad4e4c4fb41e3e464a5c1d313ae16848b514f3f173078092b3ec3ed7f093a62a9521a848fb8f8fb24a72ca5333ad3a4ad250f283883758369d5730d1f683ba5098587dc244989585ba62acd)
(br 73
(k 8 14 0x394314aa9d55e53b0429e527a8a71cb0d27c3c8ae9e51986ce4839f6e96289f669469108499abf518ff539d64d8f11578aa2462c1c8a8b685b04eb57a541f60e9f8bf1035fa873f206fb10b94c1ceb5790d21a659f6630f29b122758a23ccf2c559a7466816c2cfb2cd5e24a453152225f19425d617c9fabc57acceb3144a612c12d929166f121a18dd291424a327e84b34ca2bca333457862abdd2c128ab45b98a8593123689bd4afbecf142c8f91f42d13a09e27dbcc244f301ac8f522681a0e7db147a9e67dc7c538f389a0f0b147159c94b3acfb32cb6966539968dcbc404c1a59f66590185afc5794e2b4fe3d50d494e5629315bc4c9fb3652b5)
(k 8 13 0x44a5c9514e459154c5370b0fb40d8a62c89c6d331d32b8a92316681b149ca1228afb74c548ac06e2631460f14d9d6163d503449154254e598e5166e9628b9426033b2262fd4e2cd5a44d2e3c474c547d9d2c514ee521acd4d9135a8a7226b5335472908b2cd220dacd518a74052a42d571ca539b4b312a894d92ef321e799394653a09d7ace50933444dea8389d7dba62a2e40f2c7759668aab4425668ca7479966b58083fd5e6096e79b9491a123a62a75ab4839ca849d2cd1072033b518c179ad616232e53cc7987d9e6599c8b3448af8cc4c86b34af93b8aa1669ba58a9f)))
(br 58
(br 73
(br 90
(k 7 12 0x12bc44d9cb111ca26cf2343013c4ba4c4a766aa43591142cff41cfb7292123f370d63cc32c0cf29799aa70d6cb49455dd71386ce44c4ba2974381a167d996494496ba66c0c599d73915f218691306b4c6270b78921574c128aaea4249c1c8c5826b0922bd82bf80a2b29)
(k 8 14 0x1742e95e793342dd9a7a8af62a12c11f67a8195ca60ca51903d89814cf3414a61b3914ee962903196ab119729d2a766a44368794f839a2ccd4247f95584b054e3944db1d562ba33dcb193c485c255e9527e137295f8c7182cd0da1662abf22a7da0ee9558913ac79096710d64557e0d6673c9d29b59a748f9e24347497caf4e8af44c89acc7972832bac14cba4aabc434ba9b3d45067279244e9629130a79f9d63ae268fc3453ba4cb11b2ad82fb66aa409551492c18c895549391192eaa48c9d69ca52cd868c118299bfd07748cd19a651e6515f681a1719182eb84931152eb25c548cb3e95ec12dde2ad))
(br 103
(k 8 12 0x832cd032971315a20d5e548af13ab94d8a91d29d2d5663910fa18733a6364050d425d61d27350df61f6f516a3cc050959a662e42cd6b0d395091459ec66074721a5d4484bb898089d3ec1cbd486bc6723c45ac34f548572304e53c6321acb30b93ca74e5848a2b144dab4b374cd4868fb2b489ae50627475ab44bad596748a715e43552c5458e93d4e52b418e72394e98ca74b559c8c628b9304e54a8a596679554eb464e94e9453949554885a243ca3d6b11)
(br 85
(br 136
(k 6 8 0x39409e9f41916cd1ca42e2a53a029511e5489e9e52144ad44363252e1243486b3552334bf3ad152ccf231dd29d)
(br 91
(k 6 12 0x2b480a6c8aa5c81a1a182e585a2a7aa12809d259a441373d1e56a890da40c95a1274c2d019f8f18a91295)
(k 8 15 0x4251f29cb9465331525cc048911926d4e2263e34e2a4251980944729ea12b1f4e8a980a2a44d047aa1a839f684a0615a792fe024553d425d241c479123ccf44056b211434653abf1eae928669a06cdc495120284d544a9d2f119a4ac64b51525a90923284d95799e909ae8b9274cd3a4a92267219b092a53121b19aa9445490d819f6839d27a95180a2a44d0426d5a729015a8151f683afd3d2aae95d53a44ca4bb471ea4f61a84878c7d334e8e98a84da7a79484bf1729580886c6475ce531484e92542fe7e839827592a74d04668cd1cb43398e5406667495a30507699094c45aa63890f19898275d05e62785cd44e8a1c2d072021fd015acf4f2106e521a80ad64242472ae52a41c839f7090a79f9d64bc359a46c609669d42dd2ff)))
(k 8 16 0x89668892b54e8b0ee29ca92fd162a4f60e6a759a4489862a0df679a3e11348b1566970ca42c2255f157d90129de67890147c8da9da69519a81894a9dca908ad44de20e5a1c2c4849185bce7e23e912b56642cf1226958a8a70f3033ec949018590b81cfd155aa6c69996899f6758f13d40e6c1799964d96632cb37599a23d6b3d5382468339242a92d5190e579b34951f648ba58a12a8916f091a67d966e98a93d1e2609d6424599828acf4f2ad3d44d8b35cad4c5182275f6759a6951458c96a3ecb35cc4e024acf314e7b19a3c4f73110655d9632d13336e32312a849d315227070a74899a5c8e533596578f11e6b94196ac116a66bae169f))))
(br 52
(br 73
(k 7 12 0x8911f3051548865549d6cd1f43955e3a4cd14e949d24d48941244809e552c509a31dea23eb72fcc533dca233093a59a39462a0e67d3ccb54a5448946244cd86a5a122c57492a4a4658a86d06b4899a650da9584ab45386297e223fcf13d511434ad548ab3ec2ad1b88bd49288942d3d8895b0d1132ebc6b23c46293678c95610351247a1ec7f2e98266a442f90b314b789ada9b9f4a92b652b5)
(k 8 14 0x4c459b14972123edd3151f6224ad2554e809098a8ad224952d58b7112a569ca136e9628b9809e25acec4b91633459936c5405224947d16ac5335132915a4b495335123f8952d54e2b49b2d58af30e54a8c12d4e53f8fb0fae919a74a262a0d33c94618e609e49ec24d6ad27e75a56023047fb343f92ab5538c11e69516683983131a6cd4546092285ba58a9f0a328a914555a1523ec2d151828a99a41dd2ad22ab53f9031222dcf2ad10d48ad46696a955385c9f448865c55ca9522a4356e889ca7fad512ab1092bcc13e85cbd52a2242da44489822ba5d255527b6294512a3c8911e49747152848f29f568ab1111ed46890ab90a26911ea78a4637a556acf))
(k 7 13 0x48cc125430602b514ec52cc839f651a36898eb3ee6646c62bed133ac699d7333190116aa7182c52cde75f18a6087d59a364dca95a872936950c5579669d080d64f2b50a23153666aa6be9302daa5ca39515628f52bd092e5391033ed66794b53a23ca91e6b95ab3c5499a394ba97254c05155a8c71ea1f552b54a872a6cf541caf334c14f5091ea26dd23ed038499b1523284bad3aab)))))))
(br 136
(br 102
(br 121
(k 8 15 0xabcac93c4c86afd1f0b772829eb99fa6c57682990a9b496aa5869d44b513869099281deb699255310797a952b50a17ab04bf8f91323e4c532b727e4fe1ab527ebf306529326e24c9b47d6e212a5264a913208d4a3da6d7ef71d623cfb5491f699463ec8fa12c15593321299a949aa1a4d63eeb1d7235fa741e66229f25849271560f3314db94be0f595a6c518e27ac7c51a3f134b91323ee55291f26d2b75ac4699255889316a7b5f8b104dc3533310bf232549f5b88f21ad30a2bf5485f96ef56096907f5b8a95f8cb2d56cd32854ac5)
(br 114
(k 7 12 0x25292886cac9cc1d570b12e273214960ed32628a883a2b33658b189a3e9198a4545594e50abc454974c8651a55257b15a6f51335385fa6e2626447aa44686952afd96f710d95a6e4cd1542c52ac65a3dc99c642c68f0744e8a26c565573342d154264a2dd09464a909b55ac4c598931041d667e98cac9fa2a4da633744e5303)
(br 79
(k 7 12 0xcb156eb196848659a68987557dd6f553cf414f2b46c7b7a9314db141971b3ad4f15626c7f69cadea83c549593744ebe57dd65186094e58d7d1765858b2cd311569a9d573316a434a5305077f8a775c2c42c8f20da62be2054b134da66f7)
(br 135
(k 6 12 0x65bfc9581d54e4eaacb7699464d853a2aab234b920e8aa46b165bd4a989d519068abac419314da0f03)
(br 149
(k 7 13 0x1030835589b2069aaaca93ac2c52a4a25aab8aa74234992960620d354f5f67fb141524cca54e494a52645b8a752a6a831034e54aaba0e0da5ac0cd39fa4e75858bf136b71f645a7269a958a8fc344e56e0eb46ae4af4ea2a234468b7549d4eb53891bec4dbad330ce49d1ecb588304ea41997331a6a70734ba0eb128e5b85969a6693c5556f5)
(k 8 13 0x56c74a0e4dc2c48ca59371f7a835c852983a32d30c1a5a1649e4620e1dbd6664598ecb1359890b868938fbac47847d57531d3333184dcc49ec6d1f465233992f2171521aa9c6ca99eb333ad3f49bec27b0b538d3464a2c366e4360e1154dadc4eaadf70320e5cd07759a67f9ee2ac22ee2f741ceb8596b1d33726707818c7314294f791a1631e669eadc9e90b96a32ab7da0c7d8fb31d4a13657a4cb72a49d2523dda662a645763eab7a854e2a9a98efb053add4a94c342ad3a26d325c95231cbcca51af50a57d84cbedeac54191311afb31c28f0b34d137f95b27f0b7d8fb0d352adcc52e5ef0d1360eb63a4d521363ca6428a354e124ada655e29d1f1414cbec46a6d6e20f3346d1f234eb29cb955bd4eb39))))))
(br 134
(br 114
(k 8 14 0x17ec540c4de36f708b2ac9b81abc2d4264d6aeacd2318a2a4c549cc696678a712e67ad46983e9d48d4daccc707d59ab667abe722848d0af314933913657a64404eab291aa9a2c4c405662cd2b818f7314a7ca62629d074ad1385bfc898892a49949cbf8f89cc4dee2735b24690a72b313943bcc9b89733cb39cc4d8a29c5bbcc31566699532b2432326e2a6971394bd4548b32db1349e023cd1340d9e25a8dc0c2269690a8a9cc4d2716a93b2dee69865c9c63c4e16a5)
(br 90
(k 8 14 0xd33144848a6927e16f5b9ca344093f2fcb346956b90935b98a9aa8a5c846d27954d49b3489d1f5452e51b13095a3e67dd66a55d3f85abeeb0d20b985a745ccf521369130b6f7afa940bf5975a26a28d30daab2fca71273cacc975c92913524e540be891e6264e52775d64b4d14bc88d9cae50228b810be892cf39021439eea952c0444ebe22640cd59e3ecf333ca71fe75c1e1646cd32ccf30b9afc4dee514b92d23aebe8d29602125ac9a58a9f04c6be939e5726665221c94bdd1b49d315490b14b252362ce4f3516e34a4f2929640e7e8d8cb7ba2731b490b10b959eeff13d57d3779c4d279096340cb33cd2b1f64ae1659a5eff2568f8b1d7d0b9ebac7f99e85cc4d349cb48b967aae529d6988b4abca7dd4c5adaa7139c8c8b3d3d47cc50d34397e79a268daa4819356789cc9d2f808f38f89f7bae4a3ba68a75)
(br 78
(k 8 14 0xff1722fdd73f46d13203270eaf52162fcb3405274add62a42fde680a6a411f4548549fde64fa962655c4ad2575a3492a7c3af32991d67b85180a95732d12f2bc40d0e97ae4ea0f73eacc4687f3aa26b99a8ca96920c4d8a1529915e15f7b5c99608d3a97b97d6d664f5566d0cf5c9fc2e91aa316643a5e55b1dea3dcf342d1310e8998a799ee6d07db3cd35c9fc80a1679a0655b1c468155ca8d4b3918a5f862accd4996459c9d217d1923275a3e93d953229c5396699464a923eeb1d64f5392f8566023192ae51a4e4a93a49e8fb679137b9d6830515c8ab54a2e4cc042cf135480c64a2fa3572f352867aa4cb08fa4e499c81367d24bde3274952b32067b89980afc26ca25b424bde821e69f26c878c8bf46ae4eb45)
(k 8 13 0x11f0ea8d0d23ccb94687f1699c9327514eb933cb3528972da2ea8453a3433cb2a5628753c9b43ae8e19e9b234b7958a733d1f798832165be0d5f166f733c9ea7ea2972f35293f2bc7ad1d8a2561e7134ca6c33d723cc9a554cf3dd12308c0ae602a596a14242a73a93f949213ac5b8b3515393ac7c438a714ed390ca51a3e84c8b928d1b397b883a24799139685ba0cf3449261ff5d0bf288cb213ac2c4d9662cde65191657b3c819034187fb18329d4831fe72113394b5e6f710e9387b9b465955459c85d28cab2fc873ce5b0152899049d14eaaf28a690ea4c57e33c50cc4ba9b0af3d6727ba4e9685569a1ca2945b48ff3de8226480a1d2b27cf396a958aa9))))
(br 114
(br 150
(k 6 12 0xb340452c4660e4d8b19bc0d23a2abc31e56315033dd373103eafcaf26a69ad4c142c24d5e4db150252c67bde36112566f26b08726e8ac52cc578cf4d8b55195752d667d94835a1c858b34dc058f13)
(br 78
(k 8 14 0x404ae87d34c83a4a26e3303a2abca59191054b92820db66a52840df42d54ab6d767241cad9ec3594262952872724cada132b38c9527d46c24d663dd9e9b11a5a552a5a2c4c5b62655a0e9289b5290114b2b2ad66ff1364a6068589aa8af389a0f0925615967ac4c52fde6314958a14db3cbf41e26918992a446a722365252ad5a64a499aac4495b94ad491aa4cf6592711693c8c1371fa5b4c4be8a9ca4f131253ca724c95294cad66f5)
(k 8 13 0x19e80c0c5b92b52cc490a56ff4247f8f7a98a9132f7152c54068b130f757931958adbce3e3dd1f46cd32ad157a9fe34d3342d038087533d3315e5156a813fcb304d92eb54993254a332989d746064a42e56494459fe639366089b59d16261664dac4aac2e122672527e4ad3753ecaaaca4c51e65a52e32e0e2c6461a653e472959d14948bf54a13357a84d65692bfc999ee8098a4e52f59bd47b962859454e58a19462d6d0159c4eda2170913642cb395bfc47d295f8655996a28ab37f8a563c4eba8d)))
(br 122
(br 78
(br 154
(k 7 11 0x3f1e6aae244f9943e94b5544cd1f3a8eb589ef89aeaa430901adada0ca75252b1144a1548491528d2c573450875b6963ed5d9791f7b87dad3455054b89ce48b917799f62c5378da0e7b94b4a4adcf62709)
(br 174
(k 7 10 0x51d0f46c9ccac456569ca375f23e47e6691889ccd012271f9c89906d59aaa2ad42752967aa92c29589929e2cca9ccad275a28cb23f134ae7232ca3cad3f3ae4b270759ea4a80a1e156cb44e6679889c04bea7f3321f159593917259a1e990be60aae3ed3)
(k 8 17 0x1334245aa4f612ca3cd474fe122af2b213478aca44cda61a7151124cda6fb4115b9f95928ea62aa56eb2872b71328cf7b29154bc59c4cf3202404f24398e7992914ac526e272bb6ce49b90f0cb67b68f30f31e966a906a2ce499484784a04628f32521532a66fa2bd412847497294a7228d7c3292a5f9f68990e7497d28666288ab8faa459942aac9ca98875495e5cb4cea2725644dac4b3290bfafc247598a59a642cc41afcbe3ad0ea91a69f9e69192f20279afdd622e6b2c50f59ae51b450b9cc92b9ca1251d371670f4ac56657391f65e6569ca2679d7d363ec60b2d231f6a2a1e95acc5594a469623cbad522724fbecbe8e987acc679665fbcd8a26446e7e60a474523646c6b4fe568f8b521f2b91a27390a224d012e8c13a8794cc55a73d)))
(br 70
(k 8 13 0x4fecb2909fbce530927e5665625653c7eab212523ccf784879ca56a2671f1072924c3aec669c055262d1499a0217d622e43cc04f79c8d315736a8aa9a6e4ae9f2929e59bde424d49ca6ef72263ee468d93551dd72984db40c4f3949815c9234fcb31668094eeb5492b2569fa3f6707344adceb0a35b8a727f1f5c87959aa6723ac9fa8eafaaea7ca47dbfc629474e67e759967317e8989779996698792a566b9166ab909172944a4ab59d6c9acfc2c4a75997e8fbae133d)
(br 158
(k 8 15 0x44b1434d7258a145b875628b7304ab2e54a6d0af62855b04b92a4ea3144292b549f5621d4c533cab304890fa55aa4b9528f44289b2dd4a0fab7608894558a5c8c5549444c85c9749b96e699566d9085cb4cab4d4c560d0460936214c1628b11a71516e8d9a689c25390f35b9569ab043aaa4fa0ead315654acc698e61fc938d929798a555adc5299e26cf35bb14daa11822e4c1268b3304b94844c9625c9350a3fcab166d34d45f5624faa4fa792ca255365b8c50ce9fa43653e89b3142ad6e4d22a453485899cf711b79adc87aa45590e4acce4f9e6d352880ce4b94a4f70ffaf9e65c847e727955a52d322a9c91e38b14bab5)
(k 7 12 0xb54544c6e22e5395ad948083d4a89b2029333d6a5d1062729313679a9c9a26d9ea52564bd134aebe9c8a52ccab9385ca95a61ac951724aa271f272f75b8a7404f716739549d47d8c148cfb46e722caf34ad0f2722a952754d63e304b567874d1487997312632b8a879ad49392b98a6b5b24214d5284b2d135892723e89ce459cd6027d))))
(k 8 16 0x9b1369f127a39534cd137f92b81c9426e8a23f59758c75295d27426e8aa52be93974478c12888fa4ec10f2b340d3faea34815c84e465d7d274ad0b7589d09281899f44d48f4086d26a8124d14a924e1d73944a9485843a7c35aac9b2e8551367f22481529a6494b34d5271eed33ed0b44d1ab996c043a9f619d5e3fd35516023ec2dd070910695898ba6da7d06d1f6b5988fb42c7dd547dc6e1280cf49c93293855c949fa46fb84cb54a34c819fe939691e5d7012aa74a4e8583adb441cd4a3a7b0b7da0f094ec5454840c953a4689f14581cc44d9669591ba2bfe7a1eeaf106fb44e5a4d4495029d29685a56ff15ba28bea76731349c9588c8fb94d155e13b4b55cb2b1cb6d4d4110a56c319499f5498246ad34509d4b902a589cb602c5)))))
(br 148
(br 70
(br 122
(br 137
(k 8 13 0x38da49d93b7b8b369c849d2da24cb79ea6b0913a4f56d428f72dd33452ce5b73a274b12a6c24c8adacd6f2d0b96586b246c528a8da6eeb539235b98e2a2eb21af71d721242cf3c5363dc9ec8437845bc4eb42a4a2dc857bd15672b24eba92750c81166b74d6122c3432c34f52c8696f5796a365bd4f33ca7a2eb3d6ca7ab64b6ae53c8e8a14e9728a9ba96a1bac37a6a49b3cb72ea928812e86b104c542acea2f319e48c40a8ca726d0d5a8a348ccf5893254834a1b4b4252f49d210d65a5332d069be92d30b233fd334559b944b8992458a33c274be3ea4c79a9cd3246a32d23aeb249a6d6a13acb34c8fa1ab38daa713a4b8da9b5c835cb51b34c95917231ee6392651a5d6e2ae51954612a654e7a53edab4d14435f72f2a630ae5244b586ada5b53a314b528c612a49d96d6d6739)
(br 131
(k 7 14 0x752c6a996324d4eeb1230bf2b53b4c918bf29d6a22c9358972cb12280a7232c9d244cd46cd3319254596a2fe2e46c9dd4d4320cacb4e56ab2024057e1d50109775cae4274849923b6c8522b31d6a1a7633455a457e5a962a3)
(k 8 14 0x12b4baaccb0be16745484d3be9613cd4396c043dd2b4cd964ad66519e31709b29cbf7993917ef38d89d27eb933df63dc53ae4bf2c4799f6a3918ab0c73192e55ae479a0253afc79aeab1758a92ca9697e9e95c979ee9e9d73924e56df647dd613483918d28517d91c9567090b92cdee146e5245a628e7be144996651d6c7b97e51cfca8b3df625c65c853912e7dcfc4e5ca48aa25496a749694fe42b3959432972f4dc29d2d9790e45d2f51d6d2b15b97a3e7da565ba6f3f79890d1c56e4e8ba0c4994e9115156e3ef327e5494f2b758ad8c541cb451b94ac97f0919e4ad4e79a6e72c86470d)))
(br 114
(k 8 15 0xaec050d05d3dd6636982fb18a25d4e5195b5a962639452b2498b41b68a9d31d665a43dd01a2cd4b3a1a62982639f7590f34b9467d97f234395d0c16599e91ab440936b50ae2a55a4c8809ac5abdd2eb316a48cb3aba8cfa28c918cb5394663a5c5a95d18b1956b3c20526c123292a1a15d013ecf11e22bbdeb246460c066a49caca4b4550c80a1b4b49acd23131219589fc2e02928d316a9b1231ed3ba28abd160290ace2640cab34d2344ca712b3ee5e4e6264adeeb386bfc89a3e0e6b144d8e25d6e2a44ea1b3f15258c8d7e51480a277d0829cd741c4914ec342753609c2ce7523251a45486b8090d4988f58ab567092264dc9192358c94a78491318a5195653c0e32cd)
(br 134
(k 8 13 0x8b05d28cf77dacc3ed667b99e55835b4c96a72fb3cc1e6b35abdd21a7ae44288b488972a32d12e67966a956859d44a92eab90b99a98b3948d3a056f740c1b5ef2b43c40c04a587d96a1e90bcc4d9221e7755c9a63ece56b13166166919c854db4928e944e72156dab310fa8925206b39cae53a628b390893484559434e94e49ba45389b042ab3a95a8713665a2695bdd6aff14222d2296881afc96d64496b25512527ebfa8a5ab90995f946914e83ed1f55881bfd4e65a1c42a4abf07ba893b1327292aa23ea8d6aeb2aa9aa2626d9e33d01494930d642a45668383fd3675ae4878a3aa9034bd4b92a6ab32ac2e8eb428ab2034b41d1392afd3b09)
(k 8 13 0x1a4c127260ae45989b1c8155eeb31a1488e626f109b31cab28d9e27aab608359ee9122caca8d670927243eda516262cc6797f3551c812ad72214b344e424f424c69599464dc4c4d61e89bac99a16574519642ab053f758a710eab3dcbf26c7bacd73012728793f2cc4e4ab6d7fba64ab50c159a7a40d2d2b6269384ebac5989d44d2211635306723044896a5990cd4678bf1f6264dcb60229c90acd2713d5988521f3d2454e96bac8788b598b31d6a724cb7928b32de5b1378b14898ab32d237f93724b3f156c18185195735838a713d4d5e7131032ad0b418c7112bf2e4b72ade687c9612cd))))
(br 58
(br 102
(k 8 16 0x34c9ebcc9889b2c627151968a8af8994127f3d0b798d754548e07191164f53515a24d6b157b93d2b444e2a9b2744c8bf4662aa781a0e41c2dd07a2c649ba56274d31fe0f1555ba48aa0e568abaa9e70913612ef33fd8e18d232aaa3aa57e3fd235389b5793125e54bcca982d662a7a5af64c627031158997e15b7fcfd3153c2c2d5eecb103638435abad264c4ff256d313f85a6cb3a8695a260f7b492272aa25acc5094da470326244d5b499224c51656c28cc536297134ba46f35b85ca0e69bfca1a6e4c82a6ca6d2d67e2dcbf4ae2a4c60f0305aa4cda396624bbcccb04d5a9072e8bf4c840c2d72eb55c34538d311e4dae489a9e8212e14672c7226a71a6af4993344c45936cb3cd624e50914e8fa2ad31579c95b799a691c4d6e09975a570d3fc75a3699c542c66a549a64cc1d56f5)
(br 134
(k 8 15 0xeb2629316e3fcab214e45faba56cb305f2715eeb9c9013aca0c4d032864269a4449891152c59c87f18a9fa46b70fa42932b31f675a269390879a1493849562bd411665b8a3add0aa18abd41f45b92731ae87b95189cc47d2be2a9c9721429327aab84ab4578ff49d134896e2bc9fafc4fdee14a4447922ab5c8911664195749bdc98c4cbf21d523cc59bdc4be33270fa639415c891054909956655bfcc881dacd4332d23a0bd44d8b332c4d32e51155f9271f4eb46431a45661fcc706b3e913145362f865489d6b32a23ee4e89afd264fc2cdeae94f43ae4e3ae2a81afd561d6bf232b35ca747f8e90d73115f134d9e6242b90f626e42ff494a1bad310d2e95582bc722cce4493a42b5fe899e6759a42f966124f77f925093393dd158993f759d283a444888652cfb44d0b7b97572cc526b5)
(br 122
(k 7 11 0x29a242dde675966850fb11713b4b94578b7899d6f123646c7fa149a12e4d89aa4588cb27e59add0b090ab285522bde27d0d624e54d157e44d272a5668a8bf2bc8b8518986531952b34987322acb15e9b31cf3085265d663acd6222acb0eb58acc59ba428f1b839078aafd569d)
(k 8 13 0xb3126c122626e62f1098adcda24d820529b2bd67090b756a7a5149eae49d2460246c4391b7fa75d2b51133e99516a9113626d6289c244d926e949d3a32c6593749c4cd31ee788459f49321e26e9166498b11eeb392a0e09bbfa84f189c255b1516d90a4a24460ab4092b5182ad49cd60246c87c2c92bcc4c67a808ad899229378b144ae2a21e0249cb98ca12092b53051906f5995299898410ab5f9152fd135996a9115e093195996a7d167092c44c87ba6566b94e89b2d49293f4d91980878a4c3c4fa9926ca7898930a3213c5ff451ee7f8c11fe510d6b5506021b43ea648727632b916e17251588b959c267ae5))))
(br 88
(br 114
(k 7 12 0x242890513ecb3b4a1489a36ac8b35ca62556125d0798f57249c9f966b98096511613671448f612989b43cc932cc9b89838d14a38a342ae602194fb1f71540493a65eb2d15236ab21b4c733cb3848cf117232cca97a838acc9b1fd729d043a0662132972cc6933e0233c971468524c8b2cc8784ab49184dc54512aa8948e4a45503958f38f88aa4cd325c98a2a91a8c408f596a6e26cd)
(k 8 13 0x195103bed156d20f091122737d36857a752d4c56d8a90b2baaf1d64e62642ca905132e54faa2cb602b527a4b67215f5d2a4758b5266261d6b2a149926e8b2d49602c51164d98a5a60257c9caaafb26b0707f146aaa6d9e5982a8d2a136c9612ad0fe44c8ac1ca325d5a34cabc4de687b345a8b53e83d84864e3eeb0fa2cd0a9ac4e5a424515965993713226eb4e8a92028515226d6a7d11b559f654a2644d36405663ac678aa7457899658ab26ccecd959214b4bea4e2665a1165790a37133ec2a543908b32082ea14cdbac25e6f5))
(br 64
(br 102
(k 8 12 0x11326eff17e2ad2b92a27031fe2aca18189b1555f92b9b94589c0c69c1d278aba48a9154d52640c285565695e93126b79289d83a3f091e628d7e136e557836a84a315a53e16adabccb20656de6b53ad2634c2731385a4c41a8c988c54c86b44d464592ef31e610b033cd2643d124b58a9b5b8af3ac45606799d67f08381a16194bf2d5e69355c343955e2fc92488f326d1b34ceb49896bcc4553679a57133fd095b99622e84a4c8a9d683a7556f5)
(br 86
(k 8 14 0x11b74c6423885809e32d10e0493ec4c51ae65ab509b7b8a2c0d0b579fe3dcaf1362cccb52c9b49c4de2083a1c8aab14f7999689a06cf48c78946b32de1325069898af1f53a3149ace5225c8cf17259c9c4fd0eff0cf4994669c4d6a10e351b43690a4eacc658fe4db3e130d23e7d9064d90b559a65187fa06932ac5b8937b98a6d98862a6646206af32c85bc4ab6084052713424af16a29d96a312b899e69b2ad9ee50b326e067890d3ed4616efb26c7dacd2b7b8b325681a164dc837dabc819f69b2add216e8318a4e916b334ca329ca997b81867b14b72d5f653835d6c10bed6651a4c728c529d6e514852445b4999e9aa6e2715)
(br 78
(k 8 13 0xac048590b4989a9d64e6262ea4e023ec41c95d2c51360cf39578af2fb55489190a375c1cf743cff21f13788f717f251671384c54939664055e1e675acc5fabeda44c4dce43dceb67957592a8b31673527289ad4fa1563ae2abf32c4ca32b3489654d5552bc57e4a1b51549afe130d12228d8e08984aad7e18a155a8fb11981aac8a99ec52d55ee51d68984dc4c4bd0675a4d5e28c899e665a4d7e28ca70be44cbf1758a3f87769a4d6a25e595321072f514c7271d24e6820d6935a8f3968a278b145f85128d9e9b0b2d3598a31f651b1c8db2d072cc54dd61c60e59afd56f5)
(k 8 14 0xb715e8a922990b9848bf26a0b2f14cc065a850915783eabc359064da0253add322247b8f7266032d11228c29d3648adc5197eab368f717ea742c3572e51e25b5224b5013d5660e53e9ea8922a3c48aba6ba915794e508b313643d0b150da53b9429c57c55394996e9186b14498498a85fbc409262d96023162b5d3e8296872169aa8d279c8ba7d51455ae489b94a99ca798d316f1380bd65a2aaf51617287ad865a6116e0b4b9809ca3ac67ae5e76919e3ae1e2eb7d728eb25af52e5e75111224c3694e6b89832c7224a4c22aad0e40457c4c72bd527112b951ce41ecd218aaf4296e9ca461ab5))))
(br 114
(br 46
(k 8 12 0x2b6fb29c99a1a858fb3dd012330d48c9c959033ecf78c93f2cc93abac1486022cc5667e136f33ed674f2872386ae457a5640d432cd23869a65588534e7aff2a65961a5f6b228ca92bcc12b21ef5735ace5a33c4db14c7112b930434e5a4d89b78a32b3ae923232b321a5a5e626e06809f68d8b32bde3599ec4c8aa262ba9ba8689c660679a3e7f8a72068920689c542dd072332e1acd13644d12919136698a48c539f7155b996678f71e296c4c2f921938fb5b94616d3655c3566f5)
(k 8 13 0x49b2cb722a97a1a90accab1ee29d015995b2745bc05f62ce1aaf2161b4b32067da8e9d29e321f41456f655f445276022cc1e6859ad6f4f1e72386ae48f8a37d8af0de93a86b312e0d72b59adca195e5196f2386a36f51154eaba8089704f8ddf67a24ca1bec35c0c35acd2386bfc4e8c52e52e5796502a9d31441b3c629eeab9ad661b485a2457b3c5742a9d518a1b2c3dd2eb92a4c526caf0fa7a8b29f58a4482d8cb0d12e7d28cd628c359f4f54eaccde31cd3286a289b9eabab37f86b304af1f4be86d7b8651229d1b456efa7d26cd6b318a0da7d26d6645965435228aab527131fe568b7959139089b18e48d6e55bccff0ff9593f9ba270322acb8690d236ab18a48e5b1332dea24c9b2dc9b8a1df67e24d8291c0e32cd))
(br 122
(k 8 13 0x552fa4861aa90f13ce268b95522ef308a44d212e4bb0146e5a2e47ba0cf3244c52aa2c9231516e5f98a3acfb44d2341cb4a986a14428f1404429472ac9d665944492d20c5a44e02855b98a2fd522dd227d06f96a2a46d151391528b230cb13566ca2fc5c98a599534505b2d456fa868a322c51c915995e5ccbc9c9fc3ad66c517e3faacba9d05d699562ac5c95659136b7958eb3fd0716e95c4d0617e0db3989d05220aeb716e56d8a55c35e6cd)
(k 8 12 0x598bf758bf25aeb2bc40cf3a8ae50a9d262b289326c7d2bde220cb322cb711659936932ad223a43c4f74364e9121a83bac488e95998e6097f1316697a26ff4ec548c919a294741c2fb55488d441c9e2a24ca398e0b55a3549c8308b26d2b1aadca3146285e64d8c60fe2abac9b3cd7251d0b1172b0931fd5bb2aaaf35b95e8586b34be9367588ca748a92153b34838fb8aa45d21a49f901459665d2a297a26909552d0b24c53648496d6531758a8afb6d7fa142feda3acaa9d0e64658e3596e5942a9956605a8b2757e910899692b27e831271329c91819fe0baa90b248906a775b361ac5)))))))
(br 154
(br 88
(br 132
(k 8 13 0x46c8b9d68da46274f7899669f0ebab88d53a470f28650ca1d7d076586529e27010ea3ea5a214cea2659a7c83ce475a267dc053b15166249722fccf2e859c4c63bed2342d3a4051326c59bed1ae509f7f8d34ba468a8f78994718eb6a2ae57d87dd1e0ecd0b39da268d92f7d95644dd6a18d325d1533c4054a67b2c7facc638ff8abec8da32ebba89b14f1332cd328c7dbaebe32cb350cfb44c51966eb48e0ead)
(k 8 14 0x5147d9fea911b2527a2360eafb41ed2b5184fa10283c4c4394a8556c547d8ff8987bb347f94f7ddb67223434a3655bec98866a3672ff14666ae642e5087aa67a14e796680f359cecb483b9498b368219a4b4b972aaa65c1c2e4f246c4ca9a8632e264d93d4b56691c3e425747d8cb152b395cb5d2f512d06572a5b815c8973152d1137a93604b519570710ab35cb94b68cf3ec54f25a87fb95211ca0fc1fb14fa469272bc872acf596de4bac65522047911e23f2d13b15659b6c54d344cff5a9f47598a08f2ca95ca8d0e23fc7f95469a4ab9314f2ad1ca1f4d332e0e2d54a55d663fccac4cfb8aa767301))
(br 82
(br 132
(k 8 15 0x1e72509d435e7133fcba95f1b1d6748c89c4d383a7a2b4af2cc48afdf61263fbeceb4e53b89c548b95b28e763fc55c3d15485d611727455f620cb310645e1abf29de64b46397f0d234a72ce27011d292a861f73b202ab44d17101a1a26659d23fdf65f8aeea1cab9202c12fd06156cd2fd5e78c2c2a69bb4caf60844e1af35f9f6244538eaad2fd961f69d0f1a5c5c4195af359bdc798eb53843ae536245f6559d283853982830569b8994626caab04419224bab4ab0de38a8ca93a59649c789d27bc8c83b2c38bec48a0e578655188d41c4d66cf)
(br 116
(k 7 12 0x51cf112b8590b216b546c940f51a4867af508daadfe4e42aa7555c1c65956ff44d1790b34838ff858cb122b310e28f5f3aad5ee678b333de30d2b45a8ab4989ca5656b4c9667913519661065ab4cba8c141b2c98acc568cd8d92b4e61b137b865a145f8fe62b340ecea3f93e59ad5f642c69cade315)
(br 92
(k 7 12 0x1e651a744f642e51e25753322739010d066667cb53a9ebd44bd9e4290733d6a41c8322697947394e92f13a97c7c14d7f0b52ca378c346267a1373d7a8a772885568fa10ab54e443a1675bc61a1bc5aa1c5d2565a15f209e272a6c67a0cc115241aacfe2b485cb50d3ed4620c25e7ab8c4c4287f39906bf1e6418734cd968709f3fa162aa8d3b01)
(k 8 13 0x851eb2116a66c3441d8a184ced461a87bc45689130521468959e70d78c044b5e243cb3226c57a99a15b133362a32d4b0af67a3f2f15e2758b13136798f1244289d47b3cd6665bdc838755698a57b361a3346589d66c5418ac19688d18aab9472d4ebd40a59a1d6913eccf274f36290b13aa344d6b0d22a489822ac49a8d135a8af226b58691725679a1757182872ad3b012cce46264253c44d3d908f33c65ac521e43a7489bddea3347bad4758599c58a334877bd042ad0e31d465997e418c53cc34acdeef11d68595e41a3e28a753cc8762ce61a47c9c88744cfb6d08f887122ce829d21f3d11f0cb13bccb44188d1e72dbc8211d689d067278c3602a9))))
(br 64
(br 132
(k 7 12 0x7d1014b572f52029511a50c35153045398e41c7aa3475aad7e2ad5e0f31319644e730124af7214c128632e02679f6918a3122f7406270d2d67589f4ee2697c55669d18e60851bee162fdeecd0911d4af4956650c4eb0616086cb0b94364aeb10a1d4f792ace022ac20d3ec71d289a469d946b33362a24af348c4dacd0b079759eecb41c3ae4a8696674c4cfb16b4ed6615e4dacdf675c559ead)
(br 116
(k 6 13 0x4b4899239684da447dcb55e3c54ec5434a28b4835a2a4459b058a4acf70932458a63beca334d0b0c57ba6cab8aab48a8c55697e42c3fa0f1555946cd)
(br 140
(k 7 12 0xeb1fe759665fb1428d667d8a2a352d0b348ab29d628a2859d1522c51a67da76514aeb14c789c555b0106148a2a3dc59bfc5fbad3a0d37b97f453cc56bad3962c34628ad5798211aa714562abcc1057b3cc1455ee12251b3e02839f6ad89856c0572e5)
(br 92
(k 6 13 0x1251fe20e41ceb6697eab3a875ce51f53889ad59f0d27211342bd65a50d072ba8d028ce5753ca262cd5e699470d113838eb358cb2ac7367cb56a4b447ab5cb01)
(k 8 15 0x314488b58a8bf2d59a335136295a2b457e2a7bad48ab16630d05f15a2bef35a8b313eb562d061a1d6b50b52461ac5789ca2830d12af139602161969826698af50f31747599b414e8f32458a87879d056a2155b0d062a15254e8ab8af209e25ad461a1cacf26c92bad5b013cd647d95e60841e4ac57889107f8c691083899137d9e67f925669d15a5153a3acaf27c8d2b522c50b29384394f4b0c2a3455d62bc62966f3899feb5146898af20eb585a3e7b8b534d8acd8688990d5395e912ae7f957256b357a269d16d96a2a488899042358a913cab433e4e7f9073ed4620ebaa8c1670f41e4a96d2c28e3f2f7593b126cf25a4f95a33c514d6493e94e468e4868af3ea1c9d89ad6022cc46d5e41c4be1e28e2683b3d1f24e4894691bdcab59a742761a126355387915796a029d5994266b1448b05eb39)))))
(br 132
(k 7 12 0x43d135cbac7993ab333479889891275e70d48cfb59bdc638d0c8d9a2fd830b3949b95672a1a29d0d0f6f344cfb34d7244ceb085759e689bd4e524a55ab5664dd830111326ca35695226d131d617441c4d3b0d137799f63aca725e26f55c8710e245dea911f49b0ca7292249536ad1cd663ad82cf)
(br 128
(k 8 13 0x9b13644d6a3032d0fa86d855d3c94455d3a868eb03f855a8b34dcf14344d8af130a359956f52c64f4afc36a2315e260a42eb3c8ad08586bacf544cd3591fe28a4e89d5395aeb16690bfd8a72c64898b0c4f42968696261a0d28518942acdeaa927205d42ef29c94418d963d863242595587b7988723da64d921564514bd67255a92d2a492a5a792fa9131232cb39cae29d31aa2aa29097196a15ea1e3596243ac92a76be5670b5113f438f3979d689ce61ab9)
(k 8 13 0xad31d8b132da4858aff0bf7d8cb27eab7f8a30a9c8616ab83b34798697f9f666855bec2cdf62b4a2accc17ba17138cb94484b33fd727492b43cb5043e7b19565d6a7629caf117e1e2f759897848b15ef39152f3898e91ef397f8a90692d4b3ac94654bc4a889119f795a81c81ea46b27962ce4bf758852b21d4859c6f2569071f6cf47d3b3913d35835cf4874bd3af15cc3462827d0f86d656627aa721a5a61ecf2cd7229c72d64838a742aa4ac9131d70f53ae64229cc52423c65ab374851a74a92441e53ac714e494ea2b30d44d1f0ff334eae474b1672f5))))))
(br 160
(br 82
(br 134
(br 85
(k 6 11 0x4dca1c3d1b0994d8bf5b9a71503fd15724ddd67d9fe8bc04126a92cdd621ef569a371f2425192b133036685fc94ad4e45fc84cd759d23a53d2e72152dfe4fc3fcb51b52e630b)
(br 76
(k 8 14 0x202bf28c20d46498a3126cb31c809cab338d0c808544be3ba14cd3a83aafd01394fe44ccb02ab9539472cccd31d269b1e23fc89afdee2a72b185c4c4d2d80aa49588340c7748d164b42d916f748df68d82388bb5a2481a9d36b706a24c669cc8375822d9ab72fc937d9133dc3ad063d829489514e8bd66c516e579464ad4e33478a2b472b52d48426f2b2b25b010ff3ab94d2086a922641ae441a2675afcb73f890d0c4dcae070b)
(br 139
(k 6 11 0x2cc418f71697b92d672b16669898cac8fab656def13259269b46c44e02674693a489ce498aa5eecb15224d1362bac59e6258c4dcadee8391315f0775a030b)
(k 8 15 0x570ae4ec545c828c96831cd12f7256698f74051589a36a70d25491ec50e6459065190117e8327ca9315367f1961a5366998a2ce7227d5293236a889f8aa424549e9745abdcbf42c95a067d9d685b34c5b491f23e51cbb2116e2cdea40d5ef742c24dee8a8f11b49d2d7071314e7d85bbed0b24b367222405536a8a141fd7eb5394d329e89c2caf841a6c2dacc73429a6f703b9fc854d8f639895bdd134181b64a9b5fa75724ac958cd9cb1465a42f721640dd6a292b6688db35ee4e42ac04f746e2783549212271f19a496262d656f719b0b749d419aa731cbf75871498832d5a613ab54d94612412d12b52bc89b4c3f88f9256b0b0a6194539f691274b2c59c90b1ee85ad4bf32dd2544518a70eef747e26406069b48c207070b2265665672a1ed35c8af2272f12b759f669b1489a56f724295c2c51c7d5287))))
(k 8 13 0x10b162fb41c3045594f81b367a3fd3d21629e1e51c89bdc9cc0d3ab51fe818a9aad174ee16cd92ba46993b858a989a7242dca4e43890f3ad125aa752d92bc49c8c5878b916a14eb92ae430f45e7a47cbec4d3a839392c475b14fb112182c52ce5631cf79ca3f132862dd1332d622763e9c89d62c3e5af5113bc9714b427d479e8fb2ccc54eda5ea41c658cb16e9edbd2d7da0ee50723ed5d4ea5a1ca41b4c9bbee7af544d3259d53103133ec7d94f266991331f66b9673151f61a64a728b33d4789695aa242e62e1124ef3ab5929ea93a273925e2658b154e87f13aa892522f6944ad4ba8998ba4ee51254ced31522e93aa67a1ea5aa74639566d1154083d2ae43a7672890aa2c44d8a27f276761e26d2d49d438a322556b93149393a628c5396a22e4b342de299196838b98f82cd32c589aa65b01))
(br 76
(br 134
(br 98
(k 8 12 0x2865f8cd0936697c66c4c90bfd6efb0f622c7b6391307dc8d0645b356e53bcc02ec4c8f155b93f5395a5487fc4c5bbcd1598a6c7b89b02d7296c91c844997e917a897bec5a5ee90cadfe2a44e4bef50de1ba428793e63a6c4d8551a9237d93a9189acc45936898fb3cc9344d52484a39e691906a95f879043799ec486a6a1a02799cc3ca4289a3666a4c90a0d4e50d3914595afc9c95396a3f134647f8f242c8566eb)
(k 8 14 0x5bc7c2452195996f72467d8752ac5489aaa244930b389c068a9e8ff1ff2f2624e523138aab4859234b485ab2ebb28b2c4e2a2fc8c9524557eeb24459abe8a11428d2d859fe851234196642dd6755c91f7aa749090347cba17185c0cf710b5f95b3dd6ef343c91b282e6caf7a28b4a429188948ceb46eab0b16e559d71f27e0b798afc97a2bdcea16f1f22665bdceb7a8ad2067da6c919d62fe0719131538a789c2c4c60640e364e49340d1b898891127524df6b78ab344adee42c0d75b80cad4313b237f82ce567daddea2fa97091166f7368e435967012169e81b686b37b9d5230f78c8fe859fe9d5c8f33ec4990b3a87b4ecfc3ee17232069194f85c559ae5))
(br 122
(k 8 13 0x44d0f3041761e80a1443eb63c662286b911253c3cff9098a21ed348c9bac2fb44d018acf43d88ab94ba608788b49e93d224b2576025d428f723ee527228d73013698b2d0b932d62628d3538cb8b91f2565895340cb6267f851c4c578932724d90648a056efb32c8994e4d996d309bc9df669aae2acd143ad8b3167139c8eb49d232562fb5d59e864048327da7131a6175965592759c3d1721ec596844dd6b30b3919d65e6267dc9c6095657b4e2a9d)
(k 8 16 0x274eb1219eba42d298c4d5a26e25eb3b3c645fd74155199cd1429d22c50b1a292754d22ad2560315206858fb15b2315a4ea067f9517ba1f458cb341fe0e27b2b13f85a7afb2cc57c1e4213a53abc819033695a2cc99bed0f42d074eae442d829190b0c728e469d2b6c57d849beccb26deecd8c81a5f6af2060decb26c96d3d632c73748d1b26641927277db344cd2366a7a90bfd078a91504ec6566af2aa1669d8c8b39e89742d0796ae485bfe02e5)))
(k 8 13 0x2467b98b250ff8389b5696d16b133acb996a7a3acc507fa7673458ac04aa8b99ea5a22e8fa5c9d842ae61eb342c1fd0b5c9ff07808fb40c81b349e99aff0fb1f67966ce62ae50ab5a885909724c4b518a91c85010b7cedfe55c54ba4040b25d5a9e4112c7b4889ac98aa297d7490f1462d5ca165a27e93c941e816df45d496d221e8bbad232cd721c42d1963d74cb41c64e4dc553a172f34ac44d46659437595f4d98b0f3fcfb13e878cb3ed133cc559af5)))
(br 88
(br 178
(k 8 14 0xd32267faa44e465c3d6b2504dcc49ca94fa26c4fa1e9c937132bd3a2a231cfa4dc4ca556c546689b568ad936fb41c98bfca89a7139c844e76fb13d898937d9665cbfcab3ce42e50a5a887dd462a454549cb3d0ab878ab8ab366228a09ae589cf487a4648ce57f9e697a8e5ca35151ca3fd125c95279a1ecd90bd4aea3e44c7f8b997b967a2653d0f28d3148989946b964221eff3cd03294b992a321566955b392727fc65553d4a58a84550f75a4e8c8a1cdc9cd4d452e6272f2a62a519a28eb454ad44cfa286e55c8b92a7392a54b3b96c04ba9d21427d1e67a4f49e8f39295479d151a47c89d1457de691c953a06d24f5396a94899fe4e65e91a4e9d8a90f34d231ef130e2fb40ca19f689bcd9a4549da2721272988ff9ec9c808a37dc7c7da3e0f24ecf5454e6272f2264e5f68fc8dcb09)
(k 8 12 0x11309b2cc0cc515256c644d8a2b3eba5144d94b5d7997527aa515a79c959b091124e909214795692162c047d8fb2271b9ea8a10e28b3d232cc85c0e4a494f32870b2a22e616fb247079093b45c97c24959038ba163ecb393cf45c89b6796642e0f2513b39c8602e50f272889a3e46df55d1378d8eb46cf38bcf6124044296a5d1d226e129d22632e0248e128da348da46cd9282ad9a196539371b9ec3e624ad0f40475956799f6cd18e8d9564ee565461e4ee022ae8e8d908cb1672b48cfb18e54656799512cdd31322644ca3db5e70908bb2cb3748eb4ed2b4ccab3cc51c5eb3afc3e5af5))
(br 134
(br 133
(k 7 11 0x66d0c939013cc57cae863cd011d74719b1b9fc84959233ddd33d23e2eef389a7e3aca5bcd3f90cb41e2aba38f10fe31532831648595947265220c2f15689fc849f87f66a84b38c79fbc44fe56a5cb5e73116e5399e495463145c9525aa1c459465ab3c5c912668a962bcca653c53cae0626439532b710e495466996e67ae4fe16ea9394c718e910fab523e928b943a426d1f6cd2755739)
(k 8 14 0x15721095d457e7f1ee518f75f94e5c9393dca75aa6c519217b8f14b63ea90833dd12256bf53adc9c9e22fc5ec514e58dee44d2b8095b2031340ca1a06f71a6628b93ec5cb2dee5a489ad5093c6028fe550e142c50fb90a360aea195bdd1f3c459c053210b2b10989a6d1b1437b91380a1293b2c908b320e56fb678599c445a3ea90be274a1bc5724f57e4e5015a9169b0f129dee8fb4c20d52489e2c579cbc668eb264f38f9471e7313c58a2ccb522c3951665aa4759f68dd0c7894790b152767c8c639ea7893d748f1226959d7394b479b4e3e25b312a2f1628f315341969122a2acc972b0b4b4e5647d2b5be263c5392d45cab73179a6d1b13d958b9728614bd459cb2dee1ef273cc515964dc4cb489ca34b5659e6173454e56655cae0317))
(k 8 13 0x13b22e8dc2c7b887c2cf76685145d8a48d2b43d3b032aa2e62642df683b943dc4acbf859ee6903fae6261fd1385b965af113e5453d5761e2469d27687ad67215d8da2f3d9891f33d510fe3dd9e62db47d05ccee275d51e424848f98b1713e728cf909519c9e61e69dce4f162c4c4e889ae4c72ad9f0f96bd47b8f78f92728a9ec4d077295d1554ece48f897a9e373d7a83dbec65bd65a3cc899e681966f715b1f2ac59a4ecf19a50de70b92c24b298921e44d3b39b697d2da4ce2e93ce49c93bb6c85ca2730f173b4c5d092569385cc2c9b2ae2ee59e9390f736ae4f504dae459d456a6095685a348b96a13b8ba16b5449171445fa2e799668f8f6b55ca75092124251a28ab64b01))))))))
(br 103
(br 142
(br 90
(br 88
(k 7 11 0x85abc71957031fef31c638d4a7f996222c0e644922252e8aa9232797583eeb28957c047194644952157030fa19d4ecb2edfe1c69ba8c38d129704f469551a5124aa9c9f103405373ecb649c6745d968f7581c94e0f66e0ed567fa24394378f5123ea549d57bf42ae627f8ab88a263ec448f35392ec72464b8fd4a91aab062889313ca3c9dac8ab25c1c47dd44b28f0fba8a243884e97ca52ca3652f5)
(br 52
(br 120
(k 7 13 0xf54fa0c9319649a1a7d95e4a4acbd5312373d2ec847da1a3f4fb32ca797829cab4695244c3429d224fc2c932de7a6b23e599964190d3d5ca57912a3196234b93393e418ab07fdd6a31919685a564adf7593092524b199e8fd44a2a95)
(k 8 12 0x10b2224bc4c958ab4b54b9885d27b4b4b65214649b8c57aac978cc0c446263ca421dd26ff24248d19226ff7292b2373779923232a344c797584ce275d12f35d15512b24692e44aa3217dc348881c8e24f48946c857250cc51f687a0689add3d11789a1e43e6351ac92118990a06485ff4b0ab2abec518a324e272d94bd45652da79598f8b95657b9ba7e1721ae5b6709f5c95671d0c32cb337151246c7a78b92be6efb9086b44c719ff2112e4dd2655aa420ca7224956389328c9f29dc61468955d643082b4a95244ae6622674b23ea3a26b692dbcd34a3d744a89fb8c792e45b590a6d2cf257626519137291396d94b79727da661e69db1e266593b2468fcfc7da5f67718cb7fd4632fd))
(br 82
(k 8 12 0x166f51e681cad0b41c72b2c0c4a5a0ca732c2bef5418ee59948f1548fb2028d5c83bc04fb32c4065254a4c32e06799d6404b97da0e5e5d1523b94e4483fa443fa24869ea8d5987acad0b2bd032724492eeb3129c9392ebed0657c8693c8689d46ce4890ee32912a949c4c3c4f538875c344196e38bd4b20fa711013e8cb47ce2391e675a021f4831c5ea8a9665226e96c04e53c493548a38aa8f23e55a16659cc0b9e67f08e2b8b25ba0d12a3)
(br 70
(br 122
(k 7 12 0x484434f23ece7590ab12a73728ce4e8b71669bc8cff2a8a325e899f43593741d468997c912c81faaca324cb329c63c4c913cce43c6020ba51c977f945719c9895c6a251e4245c90c4d2340cab3eeb2b9156127472b2ab154ba4b4fb2430312f133587116e8906b2f8aa839654729)
(k 8 14 0x932549c9394a42260228e32e305b7ea1ac7899f452ec228e4a8994b25b133ed1f32c954de3246417e069b85565cf49cc4e1a24c2af0d42e7a6b05144a5465a8de21b4ae964184724fcb289c6451937aca24ff08db2d032a9faa8aa49a8ee49893ac9e602eb27a242f10bb015482153478a7a2cafd40627595c63225f030de498a92ec042ccba404d6f1948f30ea4ebf40b5268cc04f29112e38d664049da26fd5da1a3f485a267d94b80c7c899271be032d2d8ff3ec4ebf414f592ec06060d62ec042e88ba5cb389bf4950bb4a8d63b9664bbc596b9))
(k 8 15 0x7127a8f0115c8e69528ca914e40d5246441ae53a31ccb1d6773d52a7b1017595e31dea549135947d87d79c053d5ca7c7e9ea3acff8c93744ca720cf29315a3ecb94e9521527d2e43fb2ca7195221e257a5c9315e3f5268908980a063f444a33011ca448c875c0e1a2e4e3808a9435f617465a5c8f29c9f10146522af152932dde33d3584b880becf15796d26e93122a727a2480aa44485d48ae6422223ac7dabd3a830eb41a24a91d62030d31ce33ccd6970719663980844ab2e3275fa799769115e358eb09d7ed2c2de1afb9c880a45520e537072acb8cff8ca4e2648c9f14e17311418fc3114e0d6a781a442cdfa1c64711986a750624ea744abc8f0fd488fb4dc7ea9d5e0b50647a4cf275)))))
(br 120
(br 82
(k 8 13 0x1432172b10d4ad3631c95dd52d46df6578ff404babec5b65b1b59871a2c5c83bae4b731cb69b0f5758b77da0e5e5d04dd663e3d5fe256eb18e5b972f320c60972e380891a2cc12bc6394e71aac838588925a54adc90916b946c95b04af0af95923590c24cca5d95fe4895e8fce5f69511e4dc9da16e31231f5b89dbcca5c3d1759a8c26e1642c44c24af71845a0c41abd0947c9b7d93b15ee314eeb0e21c51e53aac425c68f8a97da4c3889d3ecee4a94e9b21e4ccaf7da168360893c24ff59438c3c42676498a957bed66e9)
(br 74
(k 8 14 0xff1122a51f639595b89b1e6719dc44b2d513fd72fd09b5d8e95b996404289163d1e572f50215b8b72ec2b29126dfa4d8f8ab2eca1bfcfb49839936bb65972234b88ff74ab2bb3042f9f6b71fe3fcc63f96e2ecfb4dae5ea124ff24655d967dbd4248cb3ed52024f244bf515579d431c5babe167f8bb28c9d952770be5ba4c8fa46719237dabdfa1d6af1438baecb71764556e57bedea9922a7f90114e7da5624e3eab6391f22ef539485c8c7ea4c19df687d1c57bfd761bca1bfd230675593e7f95e54bf57214f85a6e9b101798f328e171f15e5450b7eb8ca195f98aa2ac9514dcaecc48a883a8d3dfafb46d6e69)
(k 8 14 0x97b2c8baec1e55644b049c8cb34851b2c710d6539361d30b659d55224c4d93b3d4bf6d1224ed6737126a7166cb093798af71956419ea5d848c2d967515e388b328e6e256f541857c350b659f532e523e32c8fa661e2dd0d0f2c14d8a7849fe1d737404cb1455b9665d8b780a644851f9aae451973257e8b31ff231fecb25c9792efb0835d8832edf6659d6518f222cff51ca71ad0145d66997aa34758cb579ea1969f26caf38d721276d1ea47c72cf4f54cacc1d5eab93c88314720d968f936751eac12327f8ab7a9593d43fbfd1726d1b3ed1ab31667eabdd21fab324a7aa35469d)))
(br 70
(br 122
(k 8 14 0x1130c3231f6918cb2ac899172318efbacbf42e52e2271f28e23c9d30d65d256474986532d05d44cb0cb653511435e532ac98e74913968f32c4a3286b32ee4694855122244ca7fadcb10fdaca52c77d86d2461a4da3c97429c89256b2fd244458fb2a9222b3073fdca2ccf2991223ed6e63ba55619c6b27e43e8e1acfb4b9b4918e23ecab7e9662ecba795cc8423f03559771667fc0cbb1d2cb4ec2d8ff3c977a8a5a2ceb932cb34ec4ceb8797319654e1f431731f14b599463fd7665c1d370a75c93b139189d09f4a93abb20ea3acc458458f7593c9221753ab930a3a455489fa89aa296addf739)
(br 114
(k 6 10 0x44c3f66eab27679892c25137e848c94c1ce6067fc8c9291f59c86a4b0394a42749ff0f2729689d21e9b2ec59c4ccb7e899a969ba8c84cbc950779aa4649c4de6296b714b48a26b32ae0719)
(br 126
(br 74
(k 6 11 0xc72064d55a54926464fb44d7625c4bc0d6223ce33a596eb0e323e064e48b65bfc25cff5896e5d889a32691135bc7c89a4d8e9b09e26c1ad1f9ca427dac4ccc04793691f06b3ee72891570146552b9)
(k 8 14 0xb90d70120284a8c2893281c847f92265ba44d9010ee65c6562978930e62c632cb74a4238c84a270f1d25b9528493afb23e2c4fb9c9d289a4281c8cb3a4e9ca6661e6e9793a74c66ca751722eccb48cb71323ac724dccb919015b955462e445e762ce659692d9fc6539899132470919654c6491a023ac9bd654714e65c8c65bfe325558d143a6267da1e8089bbed264245da0c4bc04a90be4e4fa4dc4cb9968a8bec638eb53a1e969733925a7d86758ba63e0ff2cce489ae4e965cd44e9d62745cac4a31fee94261e2748fac4a31593ae3f092a665ba6468085155cb3acb3b13a5c963030e9458b14e858c0d17a8b2e3325))
(k 8 13 0x1f6a925e9bb0454951305e67d9ff1925e899137586f0d6cb7dce4568eb48c1554afb81854ab5972114a304a28a29fec175ab6322a30321a1ad220a94abad83451fe40ccb4b89b5b852d4b4f9d8c128aaea6b3b9bc85f626cc1252464b93c95232ab4ab95216d60bed72a596c04498a5808ff4dc92b265d54556cec978a59dc8c4ee6e2c6572d43de648d2d0a781a5b2b0c79d8c528e5a58cdc80a6e9294631d4e25c569e491274c162c7dd624c60880cb66a8193b27a8fa066ba2ab45b921244971e4c7568715893ac527a808e227c97a6cab20c932ea95f7090a9a95f64648d88fa7665ccd82fbae92324c4a8609450d65bfc5293a226779d8c131c9d8f93725d96fb9c8ad166609dc44cad7da4c7f8ab60b2e4227a5393d14a931a66e3164b3b0eb6290b53a6e92c7e120f25993afb3ac3ac9b7d8e384ab65ae9))))
(br 125
(br 82
(k 8 14 0x3041dd07909524de129c98e5d2123d5094e4deb115e4b88326c3fa5cb393e4bb14cb42d822accb2cb3754ba484856c24de52c8dac455952639113d47b2125290c54ba4844cc552a32c65858a2caf8a90b849b48483badccb1ea441e95ea90ee0daf5419364a9070ba36945264a4a965b04949098899650c931dd09106af152cb14a75d3552221114eba68a2c45b88b5796265ba62a15ee9244b94a4b190979196222c59bba41fd6665ac6124c50151431494a45358a9132de8ae92465d55231d2a32ca9595d258c845489715562cddd21fc9758c26fa652da628b194a6290a6a4dd152e2c1072958c7444cab0aa489808958b33292e45ac6132d)
(br 74
(k 8 14 0x2b2a94e521304548af909824e962ad0f224cafaac54578b7349620d2ad8a86f19c8362cb446d32578c7548af1e4911322dcf3212cf1518e8c84d9e4734c9632d56c045ca42485513285c98e9b545593c95d5648ace55196bd49b8ab2a4ce4dc5cac49b2a5164e53a58c9ca5c2bcdce91dd5e4549bd14889733508bae93b310d22bd33513283f27454956499d2eb1d254a4551222b92ceac9d24d53790aa2afaa8c713eb907b63a0e748448e4e91ed2e26c3a61e3d37ac45897263844add0731d375588b1ea55418c715444abca932a64bc945a89d254ada5d46295458976612a6b2b89a65a13333dd48b2bd2f151a7a665796e8f8b9a3a470308b6385cc446f4b8b131d565d9511564dcb48b5b8ab4ec6f57d9e320d2ad0eaab3d4c509a4b4d24cadc4986b22c9320d6eaf27448e5a5bae4f2fd)
(br 98
(k 8 13 0xe90fd579e46b0ca2727e95e9b3ca32750ba26d661945fd13359d460974898b7418be7957a245786548879a6cf210341a5c145829326c2b9e4eaad0492ccea3cd3e21a6f4d9221227741c794988b2326b1e52ea91069d24222c56a5caa1fb0347cf5489131ea1dd22b34e82ea0d8224c1af0a913fd134b47fa6d5225c49aa448a8e8393b4e52d63acc80a4244e5a8da7286adcf2991363fd520e63f5c69b31cf23293e1c471abc1ad373c9123a9cd130f24bc888f66e89a6d2eb1)
(k 8 14 0x1e46095e5b8ca4ddfa99137156e97eac43b9722e4f526eaf419351727508e3b98e994645ca5e26172653d51510d1966a7aa2a9912620d5e54972753c95631caf2cd192a41deaa3c9432aafd7a9828c9d511575d24249a996750e92ad961f55e4dc54148ca4de6288947095d56eb5131e52f5465629d18f12eb93c85baea79748714641d37d489968a2a49d139659019690146441ba4b7a29544ea6e0fa48d1602868792464225a6b1e4af3a473247217e99480903aa85bc4e5b154c89d13a25cf213a7f23c3ba5cab35132638794b93a7f96e4dc55622c4e91d248427bf4a9be94458a42242fd126a92129dbe9943fd52126e94e982163555161319031a5ca3cecd225d092e60627c97579e4eaad))))
(br 85
(br 82
(k 7 11 0x75c84a3286f51375182af7d48bd642650598a894972f5226424a95284d5451903207217a921809d6849532d07f26e7126d822bd52244485fe83df5093290f2441d5824ebfc9a89d59c1c4466e5bc26aae9)
(br 122
(k 7 12 0xf275a9c8326c6096251b2cb912a4e98215499abd21394c165cdc56662749317298293a2a3f49aab2e59097247c2cd3ba59cc8c5198232d010f2b1304fa4845bb9440e3e83996fd246794052a136e90837ea4e9aa653b2d)
(k 8 14 0xeb1fe991d44ddd31523e96834c7e12869264b49088f58c250d7189acdc8c85748c1cff74ab44889347d2d74891518970a32a9f56240d1f22ab11d4bea32ac9a4f217c4ca8c8f9173aba43fd664d96d1c73732cfa3cac53a47ce958491a6e791794e63e7494332e6238c57c1c588654895f1f9192324ccb44458abc2bd9675a471f9bdf44c9238195e748a91d59626e91c7e23551d29ba2e2e60e42c4dcc43dce457ba63f2d0c78f82ebae6612e45ac4b73fdc65ec4cd5118c5d9647c3ae3f5d9189110121a3eb90fab731c479fe6595eb181c652afd26e87a1671a622bcb111957a2249a5ae9839092327928c9d123658e348a544aac6061630332281c8c3292b88cddfee5)))
(br 75
(k 8 14 0xb3a6c4a962519d73720626e9b79c7c758a751a763f490bd5371328e9b8f32e63e81b8c1d5fa849ea74b2c959130f595a2de644d468f8af4ac0eefd35ced1b718fd47c74a120d709073393a4a93a9033d532c51434dc9d2bd137e91f4ae12b17590d1d6819c457972fd3a597231461cc2bb15d67a95e2bd965c84c9f484ab4a92e44f8f53f4e95b95275a54d228c39901255d68f1dcb9079569ca50d371733b7eb8c0f5fa809e63f5ca7a8e53f4e94aa6d6231c4a9970326b0906526e265c996f51135c88f54a130152cb4136594eab17e8a310665a644d4cab13a48188f759094d99675569031c62bd960f6b9246b717257b2cd21a4f30f647bac3da2679a6d62fd4a858a27032269da06e315280a0651a2625448a9c7eab453a1aa93a9032649ba027f9e49558bad8a136b70755796efd0e32dd2238c609ad5e4ec0dcb19)
(k 8 14 0x610e53d9fa499d69d15e3c874a4c268a59e5fa569d284b15225c83cc045bb945c976578bb52d6e62bf52a690e53fd5e2ec39b04e9568ad2227e996bb15eb33053a5c9d4798ff4e92229d0d608819d65da745b976952263fe06126ad7596645b15fa2ecc7093c2a449b72a647a972598c12e53e27cad28c51a443d8fd5b9ca95348b3222952b4598eb3fd9681a2625f557aa74ea28d13254e9222e53050d1fecb0b37fa1a296b34e9825cbd53218ae921274a86cb1d703115aa8ca3a49130642a8bd4e51ea75cb54a55481c348f9034c96e29d62c54549513e4589dc4ca7518a3718750ee2d8f73b22d660b985c7c63a5ae326aaca5b134dbf498ab28591952d11565e674959819fee507b21aeb22d4e5c84cb149bac4c723eb94d84aa6c8318f134c57627a86a6441a269d222b959bd4f30f)))))))
(br 136
(br 90
(br 126
(k 8 15 0x14b2aa89abc86bfc4e89f9d61a5a4499064a93e7907a288a32acaa895784a91efb29ccb27416ac263c7c48ceb0d75d643c9392ee44a74c719465bfd0e47c1d5f6b14bc9f44dd7312161e53946676153614349f4652f7590d7f84b924a92245d2c41eeb2536321f70d16ea5cdcff9ca06267d113408fb9792f2763eecb3909f9ed3a4991e43cfb4f974a68cb29c91a3eb2b13c94d1133ee5e79ce499937a6a7a2ee42b144bd486a627f8cb4650d3ad4e31d1943e3e254bfa7cf343df63fd2313d7abccb3a42fb9b93732cff24227e6e639fef31febb899a4b29e62ad76878f244c9d29c2a57653966579ecc490b47aacba23c20d5e952769740937102b325e9b84d99a462562a90becb28b30f24ea7a832e8d25dc4d3eb9)
(br 122
(k 6 10 0xa706b41cad1f21a9cc4c349299ea1a31e72a6962fb13e589294e69a172690bab14e52f27eba86c9c869391a566124a6a7a69204a6ac5e64f849a2453503391a499a7df6c5)
(k 8 14 0x93b2c9496741e8b0316683a94499060da96ca49fa750e4b49f2df0b3e832d02af2ca4f8f65dc3dd965a7d26a0fa498c8f2589129d295ee296c525a4fd1b3dc660713058a754d95a161e649d2e26ff2163de320ca2054b579fee53e8479195ca8b259e88ca5628c9d92742f52815793746e267d1125496522426a4994ad27d40d14758da0ca20dd69f2acbab90aa1b52b54a965b012164e43dc668a1f485b9485bcc4b9e61e53e5dbee264643ec4dfe2270b48cfb758a727d724850b152449334bd2343c4c46e32465ca203454e5f6af26a4fc79a3f3d8cbac3cd3a46c9abed3e549567ba42b93a82ce37470f6508af4fa8efb1f6eb2ee3de328593ee528a3ee262a5fe9689ec65d6f33491326a7da7c7b9357dcbca30e59693917741a1df67bc2d4b0d)))
(br 126
(br 85
(k 7 12 0x573cac49199653a3245e6ee509b638af9e8cb5187aacc8c9f67d0ea9b58a7431df68ca0632ce326a4dbed3e4051f4c4fb8590f03996c042e4eb4b98efb13957c7c91bd4ff29c5d8aeb8ca77587d1555e7fc656295)
(br 75
(k 7 11 0x293a1f471871439d58aa903c9ed3a1a52a2769d2544386b5492a7562abc1ac9b316261a5c681841a647a95e957dadc329013ccd240a1e264fa1147d9e44d91947e024b50109a791553e694a8e344c89bed554eae423f194b5e691a06628953144d98b2d48e261d48fa54c51d6166272d2b65ca127fc3c7291675a27237189d13eeb11591a6e8b0f61ede69b28e53e668f93b4d66e87b8df6b1)
(k 8 12 0x136e50f675a264f89b27d5e9d12f32ae44d8f64f95e951364394e9b92a659764bd663fce311f849ea6589d3fce34dac4214b28f99610a590814ac7d363eae44d9197f9ea1633120572b33cc3c4bd5e5c85c8f75ba15322e43da6c9f11234abd2a4bc28a043dd1940abcbb31d470be145192eae53a2bc5988aa656e4247b2bd6226d728507326e8acc566215724d43eacc3ba6d620ed5e9d13642d5e5c44fa0572953c89d1cc3daa44a8f389adc554a96292a9b932af106116b74c9664c53a174f50fe4ea55214fae4cafb)))
(br 114
(k 8 13 0xb325a8984fd155e952ba4d8752eef742d5e97a74598faaea3260a5a1f509166f51c72d0b34ebfcf30f0fa8da56819962a45bb8ccb918e303bac5c665a942573179a6c27d823cc71a6d624ece36298f139694f38c54903a2c4ca331cf38ca5c9598a8592726c89bd4ff9b91b38cb30f78cc4ccb0e38c8f7899fe44c89bfe6f6d3e846616af26c791764dd5e7fa1e7a9d487887858799ef374dac53a242b749ca904fa6e264ad668d89cbdca3485e73711b7b93340d5f1942e1a28c99bdcbb8c5438fa0fabb2c5ee83a071323219681435ee38ccb4ae0685abc4396609bb6cad621370d7ba06a596a844050357a124d874c3c83c8dea274a294712ae39bd95fe14681ced093fe161370126eff4242ea46f540d62ab)
(br 122
(k 8 14 0x274bb20eab146146459766d4f50d306ca58adc305e6c50535825b9629b1825b8c526d6226e42f35092b49d2355cdc59a3e3fe5628b093e88530420ce61ed7255d549a8857fa842ccab4d85d5c9e67a0cb5594241d743d9664cc41cacf3afa6cc514bb48beacacb3ce1255673354ec3c5986160a2a25eeb4286d4a9624bc97a66eb4e8bb2e4b11765c96279095639ee978ee89b045c9627598e9daf8791135894a5cc24948f75998e5d8bb4c9135c8b3588f29d9a825e12428ff4f5827d27214aa184a2a6d1562852faec844de429cc356e48442a24484daa5113a68fa9eb04b11821b67a4853986a849991559982a2a758afb)
(br 98
(k 7 11 0x58c4ce31c63ce1e254899e69d8ca0c9c89f9b8a92569ba2652cc4ff79a463cc16251bce6f3d12b21de72d84a842a60226f010a54bd3e20c4dce61a22a952a603455792d18ef30a5969530110620c1b6b2a128aa55361b398982768ae9435fe0cb3514a9d12e4dc95a0eaa1dc57a0d1350cf44b89b9b89b18ea92bcb134853d62654ad1352cb612fb)
(k 8 12 0x4ac34bcc26c6093ef350cdc44d6e4ad554289b1365d25232bdd8213f2e9955554bec5c8b2799130555ba5c97a849f4292912e7da17134f5820cc43a5cab54cb43fe6a758f33a4f726e8a40cff2e4eb172f34b9452cc7baeceb0a9428f356539208872a9749c87b3ae8a75509073ad564b442dee97cc49ca6a5957697c4ceb09b7ba262cca92e65f457da74162fb4d8e919675a172d07f9a8cb5892320e16fb848a143cab136eb40d0b48c989d24ea7a2da6927d36142692c52d5b8f7162e985bed4b15))))))
(br 148
(br 70
(br 122
(br 125
(k 7 11 0x12f12b979ee9cc84ad8f791835aeca8a86ab54cb390c1c0ba832ee5a4bcb59c89b2ac6250a5aa0c35aec2aa86f390c3497956589765986396f213dc874bcb341841cb4673ac911d696977215cc242ccb7848b72ce5a1b4b714d5b9669112eb59c90913620c77cf954639ad7713)
(k 8 12 0x484107437fc5c3de5680a429c85f0e37d7292b4e4bb4ec4c45d6a2ac51c35d647c908b786a85e67b9390a784e249c99651ad627372024848fc35e69999626ceb8b85ab2e0e2cc5cc7d0721a43686cb4ee0628c9cdb4328655da8440ccb2d602729e69789cb48b917849fe484b328e0ef118a4ac1ad6e837991f22640d16a775845cd71302fad506eb518a33dc7b90928a2f890832b6854c89156cf35194e6b256818f33de128b5991744d214b503226e52c59640d0d41cb54b5092745ba8c3eac55627b172430d47c95835a8eb228643070b31092ba85062cc7ba45464e8913bc4d7723))
(br 114
(k 7 12 0x26b0f3c6fa96c04e915d80897c050d3dce952c9c8fa6e26e7b9690d1432cd961965b1948dee32c56ad4318773dcb432d4e4dc3cb38090f0b596a1f012563dd224394f1981c4c869212273b918a338cab8095b167254dd2b12351c7de281c241d2878e39ba16ae1672b21f3750ce324687a6f139da06ff)
(br 134
(k 8 14 0x12f3dc979ee79ae48f95b4061e4bc276a3652669cc0df6918799776d13a4ba1cb69f4ad0b0a16daa52e4e996c4c559337d8c14854216d116f79bbccab42c90b8eae44cc13dc214c152c847bad5964f495bde06ff0852a54a0f389d453a9682390ea544d825185544d2d5d8a714e5da1c808a781a8c87aa260c4d6aeb0f73fceb508e344cadbce5a28460c0455d0651976eb2d6a396397a26f3878bb11620dd72144e4655459b14a525e3167e08657650eba3a5e9fc0df709)
(k 8 12 0x146552727d0f61d67b40c4c4fc591c82faba9497a42439ee89ae424e3223f0f2067fc8e121c6465ee9cae47bbfc53a1e8fa6eeb20e2868fc05d6236f77fbc56b2515a46d394889b3ed823ee5a4e8b52725a98289a43351325a91360cb60203d9da948089d5a89d5949ec7d4e96bac9d8b39a9659e94eff788c120e2165680d5c43a265194e58cec43c78a473b7995909ec1759fe81c94799d61363fd4eeb878a31d6a74acb37884b9267116f1320c9b275f73d16e2ddf658a0e0f73943e2621cb34e4b180839bed130e6c156cb612c5))))
(br 82
(br 120
(k 7 13 0x87a8ce92cd074849ca1e80bec91bdc0c583d35d24d44adeab37ba423ed21968ab5192d1f68718a41dea4295e72ba45152b59bdc7190741a8caf53106958e90f73a64a6dae8eb20e80d4c425cb651157481ebedeef5a69091eaf74865a6921e8d8c5798e5719f72f2daa693a29a9143c9dcae2a4ad1f728fb4065b0b)
(br 90
(k 7 11 0x10b3fc878e321ecb40c9372ada28c2e91451a427ba365727242ac4479470b96c0480a264f47b873578815191e55d0ce210325ced2b3ec81aacfe2067da26835bbd465865a0c7aa02a30b651d2b7d946f7a987b90643b2c808b77bbee5e3ac3ae7279cb6170d)
(br 150
(k 7 13 0x226f73ec878a1798b17db1426c9756915424a18ad418c587c4d0b7d9651730f75850cd285c4de70d2067bb948786d305f616d75c853d4bcf33dc25f5e216db131470b869cb010b726d42559130838abecab4091313640d6f2f2c52ef5)
(k 8 12 0x10310e758eb89a06518f565d9481a2a7aac438ccb1629b72a2a21c65a8e1a748514ad0b3cceb12b3ae1b031d68a9cacb41c3c2bd964041ebd4418ff28b9642304394d2ff166f574aac2744395b3790648cf61280955037a76aa56cec85b2c15c9dc2dee58aab098a93d42c273138aa5685a5e512263052f2e8aaabccb40e4265869630ba9119425c913a6ab390de4d8fe1575374a27152c4288694f52f217abec1f5f683a1e41c57bed5a42c9196144d377da5f150499e91513745cf4ba3ccfb24d5ac58488514d848918a9742449b2ad6e1758a6d7a83fab43f82ea2cab091f6899ee166f73a52f8a8b742c2c9668b25e426d045598575b856bee16851f63ecab32d5a424899166979a160aefb3ad0b3dd1341b061aa1))))
(br 88
(k 8 13 0xff246f7107578af3ac9b5099621c9b5695f11e4dbeca7a469b896ab5f692a761315101424de3ac215d67da5a80c24e94b88b3ec1b536f31a451ab542c527a092895165a15247cb4fab523e818e39183d937139682b4d33b40d2d558af1467fc056ae51373e9352024d22695863cb576a125a1fd76fb4284d7295612b4d8fea12a21bd7679bec3ee56ab3953a5a52121423ca1a6974519432d08f40546535567d24a1687124a756af5)
(br 64
(br 90
(k 8 12 0x12d0fa96bdc9d9651ee27030a3089729f6ba13985a441ca8c934bd5a15b4525e3d85b9ec57c2d462e9f447ae65b010aca622cd225da68934bcc5394fa39497c54cb2cb254ebc40a1c2dd7594390f14397a16a992f2d287038987b2bd032a640616eb5190b31e96c4c89a567dabc47ae5ef0d0d24350341d462cc93b2c5ba1afb7b8a728c599ca690b75094e9b9225192e7b2762622e80c7d150b3ce4e5969e695c4c358b0ce5f665c365ef5)
(k 8 15 0xb32444d9095ba844b52e3c52d4c8a6cad42850fb25cf79aa4a558979e69b0fb5dc2c7f50a322cc832ac41848a0cab5dabc26d661d289954a9a6d2f4247b5da862a0f68325e318fe4dacc4daadea9d1264192e5585d1e27a9b47f9ea1c465bc55e899f5320f157a0c65aad3ae51e6488b3274913790d14f031caaf3a457cb496922f54189d1157dba42a68357a1d2e1743acdaa71362aee9488ba1ed3aaf1124ea1eb37892f29a96c4c2e885274f38990f0d10a43e5ef150b1496885808f714309929394b4495423ee6b09304ab86857942e90af1290b868b726d42f70bfc24b97b8b3103489424d9a50b89bee2a32c3de2665a0610e69579fe84a0dcaad))
(k 8 13 0x20e7da442a8ca1966554c3475a267f893c3d19418b287d9ac4cb93fdf6558a32cca1a577523225b137dc344896649d96858379c50b57ba62a9d09dab5f621c2165b1340c81982549f6eb8687dcd42a6272d24602c5196558935349d788719f4a28cb81a5c0facb7b8b70d72785bc55e314a32bc80a32cb0b3969198198285976838989710b9dbc50348dfee507998a5720e41ea6ab9191318a89c5414841adcb32ee1b214e450ce262a75f60aa0ba91c364285508ab1ca6d16e2a6b72cdf63ccbb50a145c9569d9692313abb136b322e7f08591adde2f5)))))
(br 154
(br 88
(br 122
(k 7 12 0x48c3fd0a15687c8ccb2ed1b2121ea2a744c8c6c5d2398899a271709ec3d1a7ec8cfb909e443e2e808fd91ae48b9172adca4b491aadfae91664de260e24ebed0f0e21967db2aacc5284898772cc8f5d9f6758b387a364709)
(k 8 14 0x3fcfb15a50923216fb42c54759157d956968a51d67d4f40fa4ab8e732d5ac04919c62147d1ee1fdf69d137968ff658fb44d42ad8a830923428ee8d10a75a5c71abc7ba846388b2ce7622d4227d5e4dbed8b091152cc9b4ddee3147191a529369bc84e97f89b272a52be02142294af91bfc42c04ab84b944b5c6519360f5968f91738d1f2264242d9cd665c92d11f1f75847c1d833fd762e444e0f393a59723468538eb22dc651c8c9b4b8919723ad2326c7c4253a4db2c264fa2667d38d013a52a72abd5618ec1a2ab94244cc4c5c93b9c9d2758ad2fa9be0e1298c8df627491a264915e032af1e4ab592f23ad1347c2cabe727d0cb7f8eb3ccc56afd))
(br 70
(br 122
(k 8 14 0x3a4979fe3ce46c51ee275fe789214e41232344e729d3c85f28a8091778a14a2a8d2f10d44cbe9d0fa898f190a02914c840a0e48c8c919e2489fb177492d43c4dc5c28eb67b86b8991e53c8e12b31224e438a54f226c3ece645d224d90e92a76120f744e4696ce445d223cc8413b073de460e69d8bbc532bb0ff3cc9a96a024b49195990a02fd1fe80a7af11e6596469ea43092a887133211e478c048795b91c25225453d0754cc8410c248122e59c050a0f1289e48710e32e5f233ec9190fb99394bc4d3ab9)
(br 132
(k 8 13 0x3ce56b32e479a5685c3c435726294656d4b4ad67231662ecb3919e228c75a9cac8a24dacd8a1fab920e7eaecba8e9839e2b3304fb1e61e55a1c4389e51740566c53bcec2b4e544c2c8e63cd22c58c8c5232f32e71b789fa2433b7da4c5488ba6c7d06159982a5868ad0917494689acc3eaedca38d130a728bccfb62a8453df620e0e2ee263ce02275015c84d594fd17679a567d9d62ccbb899729d10aad4061a3cc4d906871e6528e6b31463e8f242d3639ab58b2d)
(br 126
(k 8 13 0xbb32c59c8ce914e928b53a4cb869373a62e22ef14dc9cad48b9d3238f9f6eb2464e4bb2a88338ccb3a50e3ed3659871aa4c190247d8f39152e93e93a5cc5a8f2814dce948c4c166a99094b48d250ee65c4c999c83aa45d2ff10f244f378893c2e0245d0f48cfb44c44e2e42e4a48507919de761dc32a1a89c8c90a4e2ee270b9689d2173d2169196615e27391f62ee5b211568b9212cd1379c063e4f49ec2cff2963fd2a3fe273913e42eb3211e296c0596b9)
(k 8 12 0x934b47d84ca45ff214947f92718e7b9d3131234c89dacdd2ff5664228c9318ea2bcc4e93796bde32e50592a5fe2144ab2d728f8a149c48c95ca4941dca78cbac508f274bfca562a5af10ff608a51c6ff2ed1972840c4c20672a5464a2a16eb0729c93f8cbfd6a1e23aeb2791f6994b4498b5515d6182937fc658a102831829093d25f51484c12556b255cc047b9d2788b4ce418f2d47e72f33a62647c54a3323091d65e33d0c52d63e65a8d133a5d632d51152e91ef397f8fb1e7391f70111f9e8f33ee5e659d6f13fd730d))))
(br 76
(br 122
(k 6 10 0x44c86a4207db2aa6ab7ec8c74889bf67290bec1e6c198a7222cab1e4fb7e9ca1e65d90c3c909ad628f621f394865ea9cb43f642434b49c49eaca5d8eafd918b917659a7e2ef1)
(k 8 13 0x85bec9da5b1912d3ee26859d6465ff011429b923122ad7da0e3fe0227aff106eb0a365966af27ab912a5997280a5aa578c54246a17b87512ef79084f61ef341d0b1457babe3216628d1757cec42e5a9ec9de244c89a7c96a3228d2778c2e022a685c04858a156c85fee50d642df62635122e3acff42cfb152b275cb4f221e55aa480b04a8cb54a48c9347c79a84fb1ee75cb58a257233cc305e63a9070b7893907998c3c7b9d7192ac3fe625c95e7bbec7b887a1d727594657bc53b0d05b3993621e16de29b24d524b5563c51f21442e26fb5d90d49c9d87d0eef37dc4c79bfd6625cab38c830ee95097a6cb3789f64ba1447de27da75721665dc8d0b25c4f976ab20e2ed3791bed5efd))
(br 64
(br 133
(k 8 14 0x10d21e13b5a996fd988af14ec5245e3591fe4b4628a59255a49c71c4e5ab580913226b52ac57bee1a15eab25a6591f44c89c8d5eb53edfa1557e92d3f6761f61aaf23eeb3fca578ce4083226e396ad4918091f0773cab4852bc4393e539066591357ad5fab909fa7689cb56a6287bad4758835a94ec57894f2bceb28e1a16a7198f1372c6462a1a2be2a18a7d435e21e2957eba428d76639131429d8a8837e9723fc3cc3cab4b489bec63a855b09)
(br 151
(k 7 13 0xf30f5868e580880ad5fb5924631d1780a1a7d8eb788fb25b237aa2b3921a3ed2343dfa7aa5ab91ee436462edfae9101799e23cdd67bc6479915569ca4b4af32d2e3d4fd4352d4061e3acbb32de24dc7abcdf62332315af33d54309)
(k 8 14 0x10d1378cbdc9ba325dc4c578fd849ea8c887c24e520e86bc414cf25cbf6b2226e53d4fd1667ec25ee304c50857dab5d3230f2425e2879151fab91e27ea2a86ce450c24b29f6e922872857967137ece4f14347a8fd25e267bc24628ad7eba48790f9c94221a2cbc4579eb093942c287abbf6b21fb392565dc25ee1e2a52ccad285d25791d4c869ea29d8a7e8f55c9135a862c65013d4fd4550d0fd5c8e52cf0f9c94d8cc4c4a98ae97f9ec968e93de367190d7591921274cb6264dc5a9ee84c650f3ac4e56a4a8913ad3af119689bf478bd7121f71920ef74543e95a86ba4b910a18293a961a729193dd5a50a5b0904ec24e262bd47db522bcf21567da76122b5727a93716a7dce531898ad74bf646494abc350121b0910f9dbf4b91665c98af521a4050d9c8c544e325c9137a841942b32ecb984eb5e69f)))
(br 133
(k 6 8 0x4547b87d96c348790f2aa5a56c0438e1e9691311641b15f709055a8646e916ac4857c352d548c54ad318482be2a72b05d25652d47d72f1)
(k 8 14 0x48454c3c9c9d2fb19695a26485f632c7dacc8b9d884908f19c90d548eb24b133c49cbdc91848711f4ad74c8c509217889cc84e97d8fb4348691552f1339242485f7093a424df646d66f122865c24e92a43dde2869d2509ea211ee3961290a1a74a7a51242484b978887ce5ea624759f689a1c75a8c2452b59bde1212ec12cccb285d25791d4c5c8f53ad2b32e123ac41bcc43ce2cb4b92d3d421cf784a42455d3237d90d1224d8f33fc24e95089c9470d394f75a85d434578c143891accfb7bc241c5464daa495242b916622eb386ba5e29f0cb84a1a2fa96c25397a85ca12f310e89bd5153dd013a52e21e0ba6531d1b84bcd421e70d5a9091ea21e12f37d92b45d1b0a1849525ca3e96bcc4c61a5cb8c8492b91bede32f))))))
(br 88
(br 166
(k 8 14 0x3ac47d7d24eb57ea032d0af84c642e498c85091764dc4dfa4cd098abec8987ac2499bf48ac066e0e574bd5034250b155ab9d289bf65a3a475a065b6265cbf5098cc5c899317a903394f52163d612a19691f4856a10b8f8978996afd3d5f6034a5d034abf4c526e4b626b528632f31133dc89c65257492d3dc575d644d377dc5455de68195657b96120f29f0a34098e71a1c17df6718e9898695b537478bb0bb47ad59627298ad4ab2348553bac25ae33490747d371695ac4d459c89513eb5274a313d3eaacbb8cabc3ed0a0fa7546873729970908b0ce79a5c65a346f4a90ab97e9174541e5fa8bcc43ec97215fa5b9423cc5ca14a2b947946c25eb23)
(br 178
(k 8 14 0xe31ca1743ca3642f51c612e5ac4e72fd097c4ce323d6a7dc04899c62764a1c6c59692d4adf70925a38e4a3160247c598973ecb5b3a073b0d284d1dfb1910f80862c9e120898791a4ae12e516a1c51af5909fa1d2848e33d6a70f928cb2030f242fb40e2a16afd4550318a8a846bcc55a067525cbb7ecee32ff09d8a8aea749c8c78983985179a364ac5849390f389a0f210e22db455551b0972872cc4728e52d51b211214693b097a82365b133fc35887b2dfe40d153fd45578fb10e53ad4438fa8d514978984bab440e4a8d5cce42d48d83a7a9b8a725e263acf522ab97dc848f89d7d87d55a8a3ec74c7d2e44c5763f3948472bd52d1e6558ff5dc951b0918a21cad08d84c7eba2d5215794515ab93acff81c65fb23)
(br 126
(k 8 13 0x394f54b4978ca8b65a23e758ca5c4a9093d5133cbec8f9197591f26e63cee26b522624b27267071c627d5eb59693b4b49ea731f4c61e1c64fe631f2765797265957212765ca272d7dc2c7a874b2c5d9d681a2719468f5272eb4b851a3d132a69bb2d6a2672d465253d5371ea59c0c2753e568f5808af424eacb55c5c3d4e53c83ed5e951313ebd441d2ae55598a2ac89a7c465994aa9ca32628ca3d6a2145dbec87a267a839a7445a1456b14e516a5c2a8691752a4e88ca555e242957aaac8f95e1c73989ad6fa29c9b8a923cf537bec848af718a71ace3555d689a5c758951acfb57a066589bc25211e5ea53aac8b853e95554f5d689ad4ea18e870ea1c55b44e8a728a98ee732ee4a53c2425cbb23e3e8188fd5d96749554f51953bac9285164b579ca42b924a50e1e43ca3ab69bd16122ae429ebd51b23)
(k 7 11 0x4ade6a11c6fb3a44dc422850a25c91a348f5692374cb471851a842864626de6ad849d32524610b89bce4243c9ec5e020f30f2ac2573d10f2579a848d2bd0384b949693d13b258485d9087f5aa021d64accb87cf455c8483921468bb5b98a4da1f2d8b90f226e52b62cd6e62c245c8ab0d6b95854746c84b54c646f5))))
(br 82
(br 166
(k 8 13 0x12b3d43fe2a92846ba4839d7170ba46d6af38692f1d7173fc7faae1245e027bcdc908ff06383a1689c85ca2d4206a9799cb2118265ba61a284aecc42acb58ace48d7a8832a43290b74ab2ab12f106ab5ba84a8889bace98695b4dd13728b72adea8d84c8c122b78498a4c498a5f3911a21ebf09212565092e4da32d0a5ac84f786889c85334dc7a8e908b74d4d095bc8c4861a84c2e2afb2267988ac8d177a861494758fb1cc54f384855c2e032d1ee46cfb908969ea62a4b071d229eb77ac244ddee7dc544fa5e90966558ab519d30d918599c65d18a1430d7192b274af59ba49189f20e56f7276405094b5c675a8e2e2421072bab92150c352d79841ba49dcaca3142405cb394853113b95a0298cb616f1)
(br 133
(k 6 8 0x46a7ac510f5aa7b010ab9eb94f1071a0d131ef25849071e69cb15e32d065bdc5bbce5a2276d4ac4fc7298cb5f62872110b3117339789d30d)
(k 8 15 0x43a42a10fef52d5013c4425425a9e23ed0f4b4b53c6ca2852d3c44ae5a78c34fb1067a9e220e1a809f777a39a443cb6cb4b5485ea25ca1849e22e450d6653a8447d72f1256b586cbc65a0643dc6759094de1a748989830f3950d26f0925f217a9ee46cb6946759d30d3d5e216a4ad964dc34eb1062af31a8adaf510d71a3675bc65b170b31e32172845947612728344caab9612748c7053bad1ac53a64a4f49ba127892f9689548484a1f5355adc84841c25e298a42c52862bf39968b53c4b9908afcb6128d7a851b94fb1e6a91d618b4796851bacfba2c24b28266a66d2d465a15ea13f95d95f6215ca568b32dde7211166249911a4c93e4222cb94384193d46f121278ba61b23)))
(k 8 13 0x20c75cb47b93b18a5bc8df6232ad8087d0b9578ff65c2c7f78c548c9214c47598b198591522a3c87b42d3a4858b197f89ea42ff44cb90c5909d2eb91842d96b978c34aa9134c421573590c743626b77d890a0298a15e2628f10b99bbad030a2a3633138b88189340cc5c4c645dbc5fe1f43baccaaae4bb0ca5dabc8ca3e819450ef3b40d2d32a34558ab63972459034188f9a4af5da542e51a51c915b9575da1438ceb4bb1646fd093abde224278abe2e17648bf4f710b57bc503919771459c85bb8cb320e43230b72cd2b90bc5fee51138a87eba4a189b59bc62e2ccf11762b2c2434fd988c4c7e72395e2b71d67d93959a1ac512b4f5e241c78cb6728d91a02f5)))))))
(br 121
(br 88
(br 122
(br 132
(k 8 18 0x1292ca54d2c8ba4f2d0f6a8a7a3f54f0f1474a92fad8fefb0a198a5696a4e4c4fb94a4a4449ba367dd3451d291fdf65fa5a8095653acc8d93d87a5aeb1462fcb3022a72de8f2313e43ce67eaca1fb4516f2991a5f164124228f4d12f292ad2b96943285310e6285122fcf6535d78b9b84ba634722275cf52d8788da6f3d485112b6544adc8717297d94353d2717e5754e599655156d4954d4b4a6a3743479195c97a4ea387b92a564053d4ac286b72526e9289d12e8f2ae7b2d3eeb2515254c452a7e75a633d8888d91b2bcdcfb4bc9ec9c92cb69a0ae8f22e95aac95a9cd791d7c7e8fb23646cde7a44523a29139689ba5aa110a7da341ec9342afe52c5)
(br 148
(k 8 14 0x1032428ba2688b348091d7291766a4207381a22cd2766eab24e9fa0633454a5c5d91b28d9a4ea34a7a28b31328d25ca344dca0ea991f454a865ba347796e59b36432313f9187d13f90aa28d5489fa66819749fa351d2a5ca45c3be8b112d6546969ba470344d3abf09ec6dfe236ffa893d214a91f459c7642fb23e2fe6e11a55c7d1d46e02317378b85528c47e42fb09942a848bafc5b9175998e97276272d2428da5a2ae2e7d85bc04fb445252027d8fb8894e81a4a2bba93f1365b60317055d0e2f0319a53e4f11998fb2229b24c536224fe36a8a267b1268da26eb06b5191e53c8d8a2fd3752c89bac92cfcfb25a7dd363ab5)
(br 136
(br 84
(k 7 10 0xae2745f9f6b23349d314a5b48f45f8b3668958e9f6909945347d7ea3a10f314953a1d72343cfb669e4729332fc2bcde9a90859c3c3ecdc2663e1ae6723a2a3a8d2ba2364a0f68fa34669f68a5288dced3718b3f49c66a4b33a693316799d663ab5)
(k 8 12 0x214cd0629089766d04a10e5a6a42a299a9e91f4dd3f7ead40854b8f456d0aa12b68d7e969167234ddca3951b26e8f9372ace5c0d6451d217eda56a8911a9e8ff26ea11568d7e8a1067b4a34ab728970eb55a84519568d668b32fc2368f695653a990621cd7e2364248487a35271814851aab6683d031878bb2ac8b2ce467da35fab9091d1dca1733d9090f4cc225caaead44ba3687855d353d46b342367aaec86be48ca6da5211657596959a6ecd939271572b2629596952e6e7dd1c7da6255e6e17f599fc7c48d37ac9fe19b2343d1f2ad733d17e2b6bf2ce9fcdcfbac94627e853349d5cccdfa79))
(br 144
(k 8 14 0x3f4235573d44d250979ebfc25cc781937879f68986690a45cf5fe2668518e7fa26fdbca2421f37398e533556126adcf5fe992663c97511a5fa14e59e92343cfb66ae444dfa394ba9faa39e45ab36d243d1f3ec7eaac81c8d5299881acd1f4dd553ed7221ea3aacb939455b353365166918a51af5f0974cd0a52d465a46cb31362cd5703404fb668a72fc89a6ec7246b92668f96698a46ab3edfb5911aa09fe3f55144855d0d521fb3317f5ac06b22a2e53f5731d)
(k 8 12 0x3347eafc1e48dcf6b2b514d0f33facaf22fcb5aec74a1961548bf12e1263769a6cb4baa262ea892028fc0ce5175acad2a8c3c59a462cd3f48ed2fd9293d18f2b23f032fe639668ba4b0f257010bcb1d1215c4992b2bb1cf24cc4e5a40472c8ceb25a4adfa890d24948bccd017e9814e887ad49ba46fd4b4e53cd6445892d453ab98ed048e91d23eb2cdc44a3b411455498b2314d4ee6f2d819f612e2fc66aae3f037e8216b2e51691764915689a08ab31eb2fd15651463d055944b3418ed29d147668beb3491bf52da0a3a50c2fe6e9b3bc9b98efd29c85ac9e49788da6496bf4a3c94a7ac9594951f8eaa61f31)))))
(br 126
(br 136
(br 90
(k 5 8 0x8f4dc3e98f131424052b3d8a94ba26cd1139f92eff1472757e31e264ad1e11f612faab8f9feeb)
(br 98
(k 5 6 0xce9b26e4993e5b1361127384afc9b8e37f88b3fe261b42fa659a26f3f25696cc49bc8e12a1)
(br 114
(k 5 8 0x247093fc4ae122ddff3708d9bc7c4ae128e8a1505555a52d4dcc421e5a9197f13)
(k 8 14 0x11917e9731248e72272970774b9760c517234fceb5ca128d09a1353123e82166974e87d4f51317e4787d59c648095225ca98cc7d1a134548a426e9b269e44b8f29d1d60c5120d4f25499a1361208aa9184fa8d286ca1663f0eb3ca849594575a4e26d8f8e8fb0e73784a36aa7512b638988e7378488cb8dfe0f531246426629f8bf90d6c98abf195c96934c9714263a6f1313d71c2417f0163bac93a56ff30a9e8f22429fd6eaa29a798cae6ca16c8ca265cafc2fdd64399a42572970c24c8aae0572849528da2a147d9362f91e0f4c77597217e4dc24873fc117555dae42ee3eeb5588f424b905c9b64675912bb0da5c9d68b1d6a94689ccc47fc2421d7eeb5086d25abb8e343c248c87b5fbacff13a474ff5ba6cab1452a9f61f64fe3f83406aa1b63298ae52e95))))
(br 142
(k 8 12 0x254fb314a296a918e34ae12989f44866e2062e38d375ba6c5a97e40446c4d372dbac5c9c66392b12e5a8972d71e692165ca32774091319ae39192d1361f4ee8d34cb516734a5ca95bcec878a74acbf464eb12e53aae662e61620497a4b592dcb980c0c6997e8c8ab34c99afcfb4a8fb2fd8a44d313edca31c5597e8925c9b87d89d344ce6eeb5aa4c2ad5216a55cdc9fb4eb25c8952c2aaa6f595e4e512a72ae66244c4bcdcbb87998c3ca6bec3d92ed31de1ecbb89a0675a6e5ac8e7213a751a6c5254b50972fe8a2a30359d17558a345e6eeb13a4bae6331f)
(br 160
(k 7 12 0x4dd8a315531928a31497718934e8bb216c7204b3942e31c61f6c73c97ec52d50f1324245d03929433144e4aa34a84b389850a0723097adace321573cc6462c4d0398bfc50a421762853a7520634ad4932345f966639fe851021a542c58c863d94afad42848b63b1626eb16618e7dc4caec3cd39d863c4d174995643d1722e3fed325051ce58a929ff13509252cd313be06cd)
(br 166
(k 8 13 0xa922f3d25a3bd2d8b8ab0f2cd48c5ab4c5552ab98f9372e4614a78fc8c1b59a72a852d13a4b4e362ad62739055a6e6e2e52d859574b49531426e91b1672a189cc47590122657639131cb232d5c61f71f12e5fa1573212022849bcbe26172fb142ab9093b938aacec908e598a6ea19192124e80a544ec4e5b092e6594a12053a514186470926c47cc2b923e5497eeb0c25b9835ca5c24dd650a622e655b1cb78483904d4b9771f5c9b52a2fce317e7d0da274fa49d3739c245f98eeb026a9d1a29cf22d891a54a728da654490cecacd5d2eb94289717e5596d9b98eeb5a9371c64c58ea2c4c4098e26f95508a126d7eeb34d8b19)
(br 178
(k 8 14 0x2751918f09484eb1094e9c65a99a275d67d8fb5c8b52327d98e4b4bd64449668c94e7585a9f67934c3d95b5a859db487a9d2e6992eb223c4b98f1324f0940c75c65262129734d192cc25e323eae50f5bcec4e49ca5b018fa1e25b2b49cfb43ceb849098cd1c62e269095b8485097247da453bac429261e44d9728d0ea979dace32ff2561f52d0ae56dc6a18991f0b31724d8f9731e4ee31c8716a7d27543130b575c0e723149d142284fae310a5b656aea06ff16f9b8b55398eeb15a4e52b4688d2d33b9283cb4c22d4e5d96e59a348fafc959663ae3e7da867ba5d0ab98c9192fc97226929218ca8b3b1f631e560e73f92cb4ab25a31ce34e62631cff928c553a861323)
(k 8 12 0x1193ad314dc718c59e8eb8c96a90a143ee265150991975256322422e4c73dbec72c3cf242cfb09b3ed73196991348475c656b3b24a668be8a3259896a7589d973313ac25573232d633032eaa28b99298a4fc33aac908b928afc909312e47ad3aa9392149cb152119a556622fd662ae47253c93727b3f19b2326e80bad6a38c16eaa5f68a3cae44bd7e2752e27b6f5abae331f0bf85a1e2fcfb22f37496122fc8bad4a298e978991744cc52d5d72d))))))
(br 114
(br 136
(k 8 13 0x4dc2de561433711e38cbf3d8db251c65f95653cae12730c55a90917f134e869d54ad8c591c94ff0c59197f1347d1a1aca14c65a872cc5596d9ba1e698bf08dafcdc6d31612286261b4c52ce5a4acd34b50f2b299a7f378e8ab34c999a66d5745b4975985f4cd7e9d23f1d12a46cda559c72d98a6c5b45d5f859a746daa8c738d421749d5aa3a0f6bf34cb32a449e9ab6a3b3724650c4c9c9531f46937262478c7598c771cac9894285c4e5aa51564b8be26c858ab34eda5f246699c65626225c9b69d6e3e28d273149691e629212a56694cac4dc7e6e43c98a3ed30be3d9c647aac47c8c11f0f3c89b50825aa51ab392851cb463c8c96a5e26cd)
(k 8 15 0x1432aaef05c94b5ba2c7d2519ab48e3accc49da625cbec3be9a34cabaca4e34cfb5c8ef15a93beca152c2c638cd4f54594885cb6b252abe3ece331c7dae69b1322e4edf61433d89a5698a4aff2ce9ba429698e1573f29447e9afb8591f48452ca5374c525879133ed317f859a574143d2d48c12e9b1ee831f0a94a4b94968296cc6071d1a63fd2744df655955077d565238c7797f55988d3172bf38e7a85ab8bcaaae312e4a6270f27aa687fcf5555352e5355532a3afb12b6293d153559894d56c977db4ca395d9483fa54790e29726c9d236939e8b98eafc7da4695894a3afb28b134852bbc89348e4a8d9d92524a95b4c1a6acca64b3712594a8f2381927257754e51319b231376688dbed0f44c8194b379ea421b4b392d6434d7e31d3146df67193d49d134966e4951391d354309))
(br 132
(br 98
(k 8 13 0x12765136498a569945190a56389b94a8414b5950ab4be8a326c4d9ccbf14a9ba1e91b1cda1ec730a728e4619429234fcf28d20631c6b9473750a1e4c51b48da6cd0fb718d343ca73adfe224a73ad192cafb0938dafc46d4ad3ac8a30ef0f14a51b4c499571cd0abf1a453925699574fceb9b9f6a19488d8891eb4c529379fa628797ea106d5290f598fb9fa36233d063c957e879f66982354e51c0e464f53951485cfe231d256152bf478bf1259d9cc5ae7e23c7395c451d9b891a8c87a3451a844050abf34c8f948a121e46acc8b226879f64fa8dc619444a7e3cbec47912224aa24cda3c9d61b4691ad16a10a94790e4952650afc8892b10f6d464da3c89fd964a26a358f2d)
(k 8 13 0x1291435f2629687f509b42b83b96ea124cdab31d64b446d152524d66154651d49dc8d2e1dc23e5a971df0f0f6404ef3fa16538ef1c46d49afc3eb4c44477ae8b73f93b858bf49a56fb52c747190f222d39e90320688a1f3d2522cdc62269716efb284d32e67a85b28d34049885628e7b5f12e46966888b3509b44b602778659b9a71d5287dcec4ac93ab8fb4ae764ed433d156388855366e94cb6aa062c728c3ca230f09328c7b14336acc204da9b9b87b4a50b878c791a8423ca13d8da8192621f4720688cdc889272759aac88a5a55a567788d28e55a36492e5367fb4e4acd))
(br 102
(k 8 12 0x50ca1d14550e29ca95110f294a143d88ea228f0892da4d8e2274b1d73716d464b4ad9d65b103445ae5bcdd360899ad268fa2428e3e88a6d2eb50b32369b3ad0b81859ceb451691ac944d92e75ad622aa8652ea49e4a166a9a2d063e2a49f92e8fa4eb5494b396aac998a593a4249d3f4851b9e9131168927e8ea82a914dae9119fa4f3996bec2f83b1ad461ccb9126874d90b4dc3ba8f1b1fe46d364b5f73f3d8a328a7713ed73bcfb29a8fa6d122771b45c6b9f7111264286b0ee889d485a2c7d2ed3)
(k 7 11 0x2fc9d25a2cc8f5faa4598654e8f21b4d392ab45763a6990a44c3c94d8e9ec8eacc5fbaca596b144684dd156d9f88914b94a349d5294562895a5c3ecfd2705d444b74a67ed723e4e6ba9fa568cbac15913548236d2898898f2db3f40e52a59685fd152d07d8884994912548f2eb282516224991122279ac92d28b2594cfe3ab5))))))
(br 82
(br 142
(br 120
(k 8 11 0x2567db8c5f9c64fe267dc2c95913485352dcfe4e92f71c044b44dccc9a9fca3809014bdc628c25656a1a26c72264c5677da86b785cec8b94e0eed729c8f38d8e4dd012027da548094e85c4d8246cb3ca44dd5794c4d6624b2926a7dc043bc2d7e930d32b2ab2ceb74a8b52e469cee9b8ce53accb78994513693a7417cb31deaf514b4d311255cfeb751844ae5254dc3b9514494f0f3129f8eb0ee7ba8a570134c5bbec9fc2d7f1f)
(br 132
(k 7 12 0x8d1fc929f70b02b9ea9c182953366e9589591b8c778c50fbd5c04fe18ebf13efb8583bafc699de80a354e16f9ba4efb71cec52d4e21a7f21aa74ad0b2ef5f1de8ba569fd557e10e47031de4f5a629c80a5d172cf5f2869fa4a55cc79dd5446e7a80cdd7e718b3a6eb328cbf25df69309ba4df626b374fd4355d274ae022fc66c052b3ee16166c716e9514d9ba8dc72d)
(br 128
(k 8 12 0x3048fd14c0b342e49347e8a515599090b122516fa2a6a26528a5971227572949268da5894aa5811334508d07389549335111a4c8755ca52c11824c9655491321aaafc6099188a762364e30460cee428dbec7d8b92a44496e2211ab92a4897a8eb3051b22e305ae4b94f4b8195119c556372922223cba51aa4c149ad412f3fb8ac2a894f16e1769a5996aa9bc854bbca78aba1adb3f5847794d55d61a1c86532d)
(k 8 15 0x3ed1f2fd032422ce72275522cc60a6f3b21f1f40e528d2523ed2643e3e818bc9f622b516a498ab2232b44e164dcc744cb32ddc72d0d713fa5afc4ec3e529ca4210f27c844caa298afd23538a715142e524beaabf13f4cd396bb4c978cd99894c86cb3746c9b92f90bed2611abf17217f3752d2334e7aa731453d13a59f70b889c61733f554aaca466a261671328e1f398fc345a85d9792d2bb115f8bf2d43066e9197e98c842eeb99086d2262ead6733d5395109146ce4accb58a4dcfb40c609cb111a634d0f3ed1a44e5a4bca8c4d375ace63e43462a42d31a61c50d25eb3a9f4ba897d72afc46848d367290bec89a4223c5197e93a5aaa7d94e554bab50ef2d6267dcb652f5))))
(br 136
(br 133
(k 7 11 0x3344c64a89a564adf64945fb348793a71a373d62c245aa1ee529e9f8ada9c2536741ae64fe26bfa58cd27e6ba9b69555a653c95a269fce5f70d12b699ae21a8734cd76090d1f73f40cef4ad6a10d60a8443bed0f28c669aeab6392b253133ecf7146262852d61a891f6c521ae35b96f18a86a633f4ac6396d4c55986d1d7f2d)
(br 70
(k 8 16 0x2dd01027546e55f99a1856e5386d169575823d6430d14eb54947b9ea86b945bb34d32917e4ad1317ef50b249b34b79493706d59b35c62ccbf7bc2472a1a334b5226c7498a325489c3449652cd7192d21ab52ac2dd565a9f6cd08f96a36185eebf8087731c873dc318eb19d06bf4eaa44867a80a124349a34cbf3ac3897e80ad489bd50f4253ab9175549134e88fd152d2be5a68a9ca761a22651acc89afd1f728f549428deb4d29aa285f226b712c3449e02435ef2d17210ef56996f3d5aa244057e668a7334b244892864ad94727f6192b3438c7ea3a560c2bf28ddf2d3d43f866afce67f9c6609892ab0f4ecf612c5)
(br 79
(k 6 11 0xfb05ba5e5b0121ae3246f729c3dca760b4c5b9828489bbdd9aa12964b4a595b89995f6564a310996bdc106a986b353d6989e99a86b0542c5121173335383aa74a5aa6026688daa5eeb5)
(br 61
(k 8 12 0x36bd48fc34c534c718bf7a909628b32fc92b34ae884c954566e26d23d07d4255d0ce89a75217a8c134cbf0ee5157e7baa61a24694a1e5f86397f0db4aa42fe1ac566994868b3668e317ef74d85f1eec1699de21286b043fb358aa10b6a4e523ecbf809ee28cc734c8494b86afd8a3ed2b405130f74ad7e4ea6c435666392e3357ea91eed33bc519662a5a644d0d31d7ec5b2cb4808a7b29ee0e524ca4b99a91f3dda6106930afdde1a96c042fe1a9dbdd52b5)
(k 8 14 0x33449c34ae884c94e3668f551431552cd15d4c57e9099a929461b6915d608e372a12928d366a8460a1a84cf44f5ea47cf757c971a6a786ad486872ad44dafdee0cb0d808fb106bf34ca322d8b2d1013dcc554a120d32fd530d13f5761a22e8acd0f5a69213dcd33145fb0485868f74ad0134cfb126c566946d24347bb04acb950931443cbf3f9a662b35424a4c4cf56a25c5f8b4c34ff01063aa52766a26e3224d316e2fd3645bdc28c5b68e837d9423ec6519a375f83fafda6c52d65b65)))))
(br 134
(br 148
(br 133
(k 6 9 0x8114f0323e24ab3d7450cc696bf19a336ae4fc98cacd781a3ed3182fb23e5f94318b1f6695b4cd4b6b95717e63d2d4322e272d)
(br 70
(k 8 14 0xc5212c12b46097e35df6898a9304eb9ba4c568c52fd829094e26628d069d1fc51b8c84a9ceb4285fa6c17cf74b22cab3ad27570da26e9b8992118b5175c7c26eda31c8729d4309b9bbddfe30447982bf4f4c528dd61a72b48d432d24da96b19d6bb9473784c0c10f394e8c52d49d3893f1069d4296d29a9cddcbaf510625e7a21365518933d642b693729642ddd7e51c62a66adb5d0950ce3978bf7b8b2d5c3b98e4596f4f18b4b1425bd0e272d)
(k 8 15 0x2cc96966fb1665b0822da5653b4c668616990950c56b4d39554a2173214e56a50c5a9825fdb4d396a6c4998a54469a4c5fa1269862b4d275d1c6314a59f656d3769d952624d09395ea50c3f9439bafd23182c543c35e9653656d381946d23dc48b4c928ba56c24539778986d0fe9329d7e26deec10935f982559a662b35422ae9b3d51f08924d7e668d37bddd6a50c4f1a56697e6992e50e26931420dd7e69b14f70fb5b95134eba126c73049bafcf734d2e10b1309355b355b6516650d7e3ecbf6294b56da663cbe5a690859a9a6304d32ac34cda66afcca34c7b8fe53afc438899b54ec52cd4234c99d453f2a45989743d363dc8735ca74192334d3799d5c4d98995a97032bb1f5a94b0febf18a546ff5d1f689921335132fea247da62debf31d8a7bddcb7937698599ae4bd6eda63cbe5a7b)))
(br 172
(k 8 15 0x9d8fbc48f88e7b9ae53acc78b1cd30eb8faaa50a5a4ad1b7bafc9c9395468e919a64f5013df12b52124b5e233542c528a92a7a33523486ca1239295b0916f215096a1c6851277718aa1247651d6958bf1467bd966a90c7de22fcd3226f747c4258a48487c968e9ad965a6913a1a493808b7272b528cfb719372d4898b395bc51b34dee2a48b92d28b4c5189d96bc49118e488ad3fa858a9f1665f90138cb54b478c7cf79a8b52cd1f2fd522fc2e5e3012f71f3dce30f18da7e3c5ee96843ce5254ead5361065fa9c78bdcb569909256bf0a2d32ae8fa5a45bc4699093f8bf4887763a858b2f20640ca7242d34e5572884c9f7211255fb34e55091312757083a597f0347d6a1432113224367b2cc49aae53917e1f6731f7889caa4549f6c729619aab2868e9fa2662adc448d7274899cad444e7e95a4a5b42fa3afe5b0b)
(k 8 13 0x304a8cb4274cdb4cc4abaca47c9d10b91c4bc485a3e2147bd45ae23499bc435e5a44ea379808b4d5e627a99aa911a5a9174bc1a6a31f78ae48b8d719b4fa1687a591f4b5ee08185cb51f6693f43d1f2d62624c6bcb5132aa87a5af52865f3917e4f54e7192f2af0129634ecaf73d52d38d06136f7202bf4bde25941948d2fd3af504aa12b545145978454facb2d62c2447ca8a357e4c49893a45d2757788f724c3a8789a6027bda6422aef117e14eff2af139098b695e4ab951516f3314492126e4ec7ca2a42f14c5722171314e42e26628f1226b54dd275725e909ef030c5958fb89bd4b90b5314d39bc7e7257c3b2ae9b92144d1746d7e7dc044fe26e329613149c4de269a5ef748e134d)))
(br 122
(k 8 13 0x1573148498a9a09f98d653b330a7276b240ca88d397d65359c8b2a4c8990c7c5c9a61a5425557e97967091f6878d30d2bf43e625753d274194fa9691a0e28d3ec46afd3b3584b1446a4256499cd497a3623e4b0927b215f92f2a33d27d6a425132fc1fcbf89d3455c6e5b0114e3953d5f9097d8490da8dd356a22446d6a5fa4c32b14d3968a114eb5109b491b5a9b45a9f4bba1226e62ddc4b917bbafed246ca75acf42391b4991262a9e2fc8d98e4ba4c8b34c36b16ef2d34921226fb3145cb4ca10c53bcaa94f4d84afc898fb4d95269ad48f8b531e4234c4bc4cef316ef2d3d90347cb716a53a126389331ca7909749993a4254e6398a870895b87d9744f59c4c40d135a98e5b8ef62a8c90a5a47ceb46c9b81851cb51b8998a7d8a6de48f2f2932eac584afd1b29)
(br 132
(br 98
(k 8 15 0xe32fc47b4d2f207451261ec97a753d0a26951c915f89dcdc6992253a3c53b1d43251a61a54214287246a306391a3bd74da4eafd379d8a725e4ad1abf8192b17f3b24c81b4c4993663a859a34c77d5c28df644c49bbd2b5f8a769cec3bd375fc0c4381ec957e7da26a19eca44e9a634cf1252fb44eca2b4639a632bec9e83d6693abf06f2fd3af10bf608c7334d22c94e3dca32fd2230a36761a40c8c1348b230a3463ab46087f5f98ecd50cd4b7ab6719467ba022b6c789a724bc4fb066e31d374f43df3648eca16f2785a6f2b2167193b131424bd0b5fc96b2404ae9353d8cafb34c7da96a18872fe16ef0a35b966568f629f5d5fc4e532d)
(k 8 13 0x2ac41d34429a73b072accb485a8446a4c8786d4bd7e25c8d40c598f19da069d2ce1ed2f2357e63a4cb7948a6a54a344ca12cdc64f4f10ef5b972fb44e16e51de9a8735f9c61b41a646e3274f740436abe26deebf9d8899318d8aa88e16bf29a85bed261a645d3746d7f3d0c749847afe022fcb37b8352ced385c960631cef12931cdb0b06d9b92926d7e69bdc9ba6a60906e3508ab38c7b9c64ad29216e32ad01496ea2b1563bd0ba6a6a2750b404ab9487f71a0e5acd))
(k 8 13 0x14d29695bfd0f3bcfb1ee8791b1f2862865643e3e2d6261d4b92ac937dc2c1f460a1c9dafe164682e48989d35352869894338c5e62685ab81f6f31316f0b1a6764ed0f2fc568b32febb138fca5ca29f3b08b949432b4316774d7bc4c639132763f0f92849b151f1ca092b3152c52de9a2ce52f718244d8e4ecfb4c51f3ac5fa529cc4d8b0b96bc49c85d5f9171a539788a2b145667646c9ed660626f7d8fad413b358fa2ef19292111b5a5215faa4305f7390ee45d2142c928f685ad4fb44855c943d34d644191e3da1646d1f42c555de62a174b5f90347e6f29668a90a3390bf4493b2168db344bc4d5290d345a84859b6d314f749e362fc1959a8d4bc7b8f88d287218992140c6695b3f3bc66a7ebf85ca65b01))))))
(br 76
(br 122
(br 148
(k 8 15 0x405131f440d172fd0144d1a9111b9e8bb55846a9da64ba5e898572228d5a54144d7e445137da745d91d3e98a47453a46628fb59a35224fcfb14e51c8c972ac9e9137dacd3b390bf328bf5093f4dd23282fb4bd0a2fcb72cc59a248d86d6996ea724669a7e3493f7daed1b2116649c93acc9721ab77d9230a790acd5646c91c0d1169838aec25e26b329d1ae51360c551a1448d469d276a95f8bf44d173bd7622e832464bd6c8fa43013ec50977939012252e3dc4d663941950a05285bbb2a690fb1d123428da449528d5bcb420c93206d35b9720d25a67f0d46d1325a8da4c5494628dd655a757ecd)
(br 128
(k 6 9 0x2551d26623efd4866a2aaeb2433f13ac18eafc9f8579b9452cb1f27b2b49e22565212b33f8eb4c5f88eafc59aadfa57673411398f91f9a85bde63b2d)
(br 98
(k 8 12 0x10f3f52d08d878a7699f73921a2a545879911f70d9c95b96cd499a2e2735b29c20e634523aff1465fcdcef8791f13b2d8987da1c8ba8c2f8a16092266896b05f6b71f61dd13878d6b318244e1e3ae46a70aa51dfa28cb34e96d44e5a43d6944d1f60afe1b4110d5190d9c832bec5d946a134c4350abf7e92334cfb10e2edfabf4e90d21b232cc7d475520beb72a4a166886a849eb4c651653490da08f6bf4758311)
(br 93
(k 8 12 0x50cbba7e50e473d113919f696ce43be7a8bcc48686f13a878fa8e21f3d3ed1f44ca3c6e421ff3d4744fbf6633513d27a7daac3e93abf44ca213b6527c8fc74d31823061e91cf4fb3c83e9a44aa1b6507d9ea7d4252c2a68abf1558fc845cc4cada7e0db2145e473d46c44559f67f8fb49d174868e5948d1570f45e3e3eca708d5f94390d1c59d1b1f8688d11b0d8996322cd31a72106d4690a89cb43ee1ae52865c956c19e8fb1f6b323cd311a1cd56a721a5390e15e2ebf11f46c4d3b41)
(k 8 16 0xfad30fb8888351ae43ed4618d0675926bf1060577e97c675faac43646559d64450f4749d34d824dcb3c342763b315f88d2acd346c34d3a4295609d3599d1ab909d236464ed1b2ac8d87acc157237e8d346e42bf1a64851d87a2615c9d34cab88836add3586b067aa72c25996e2dcace4489cb67256cc12fc7e9312361ea72aa146b348d0f9ca766a4355d1725f89d699de7b044bf56e599ca54937435822ad9a5c8d32ac79067be8bf328f2574ed94ac8b34e972645829cc74bc972598b34f475afd4e43c35ae4bf4e99a8d8889f982bf1a686956b72cc1d679909ca12b3d4750d60a9c9e92a468a31a6b766a5a55a243d84ba9ca35c93b3ad434b57e43c2451a75cd52759a76831f)))))
(br 114
(br 142
(k 7 14 0x2a4255e28793d06b4da3e952e5f64b9294dce34ad06b706b4da5671aac8c86d558793ba9c419729ba3e18ec58990d40c4dcb5114dd3d2e69ba1e4bc7eee232934b5034449ea264bc7f0ab325688a5a2aec56991f1268fa270b3fde33f1de1f73b40d8a4ed7644dc68883bcdd572de3f23)
(k 8 14 0xb2a3f794b46693b5c9663edfe23e53acc969f6bb2e6272127a4ea16314f742e27192163ee324ddfa22e7dc8443a067bc35fe1de8fcf460945819f685c6491895a0e06246f18f9570d5c893156e30c124df64b55671a06305424ba3f0d66d044ee1e8588b8914290f81c34fb7f848a9ca34b4235823ec8b1ee46bb27a314a79d887a7af14d63e09efb0d2f14986f1063791a4ba5e7d96ace260ef3b27b1f22627b0f9d90f8fa1615a2453b4581c6443d068192f0d5c89344d1f16e49a3e2ae5b0d66ca4958e39ba527b93793827e464b52350aeca725c3488d14b7ba3e973eace2631434e3eb72569b90d5bb059b11))
(br 126
(br 154
(k 8 14 0x4c434952e31f6445570148c8f8858090121b134ba464e9573dc87c7c899e30b98851cb4bcc444694ea88a34ec7dd6bf1462152e10b312773f48dc62445517e4c523a89a685538971ae6510e538450bf32864ef1f13f9cc44544ca4683da9ca32fde2854eae48f9de5fa26226bf47cf13ecf72f90d143133ec5c90f1f918bf0d65f94e91c7d1375aec285ee8f9768083d1e4752ecf71238fa445d8bb50921404bb8f9551a1e3013dce312e7897e878f71f3ec48d318fa2218d224f45cc44919e23d9f65fc7cab2288d21e7b2a934a5a5e5f9ee35cfb89a4d3a35c1ed3a53c7c509f65faec4d94e5cb8c8895923626f724e47de2969ee26ceb5fc050ab3)
(br 142
(k 7 12 0x38c44dc62cd765f8eb53a028d08d4649a9d0bf999237190313aa344d512fe3e2fc8fcfe024c43c8e454aa28d25e5197e35cb32e4ee9daa9949c9e2668930a4898f290ab48ca34cd3689317f1f40d11989d48f90b26291a8a7f98e5c936f227f0b3129c8abacc7ce3448ab156c72fc638935fcfe02950be47d6644440dd6a8a47194188fd9df6246598a932cdc9b94e448ee9d20688a6291b1cb75f9a6c5)
(br 160
(k 8 15 0x12f12656db42fd2d469552762216c69568899236525a445fe2edd648a3448976266eb5fa74cb4513a5d95b565319e87735d7e90859923132028ca4288b5c499135d8869228d5fbaeca1265b97713232f709d75afe8a222bf0ab86c2ce32b59a7520226d01334868a324dae48513465d69199b650eb809ef455f90d4c491a62a72b64ad0d2fe8af7077015b85fc4cff14253bad76274bb113868bfa2bdc4b626959223c64f0159a1496aaa0da751ae899f8cd17755919114f42de8af725a1d58f0b136465febb98a5428d7e21abf0bb8b88595d6d12232a143c466aebf34c89cb45b9a65a489864a95fc466210d38cc72fd0f131429dbfc5b8a128d7ecd9186f262bf17e8ca45662a2930795697651a8450a5a4b55786afdd6c5)
(k 8 12 0x404919733d17e96a2496a7a0f3794f48998dd449e022fe3e34ce32729ba7e2ccbb3a9ec4fd729191f75a36ee34ceb1733f4c52785d548096f2289713b334073647c9fbec438beae50a970ea2e475a14f6bf336ee2aa9e8ea0c513811ee7588fdde47391197bab76946d14268adce4eb468b9233451724668a9d328eb0fa23eeba2a343cb34ea48c9f9f496a6c2ce1a7198e4bb5c4cd3f4b57e59976eb2d2cd2aa0c6324067ab942d943ed522dcb4a735b448bf272cd91a3229d0b21e53a0cd325a4348698e6921a9b9eeeebf9885f9f566c5))))
(br 134
(br 98
(k 8 15 0xbf24cacc7d0311a2ce063dce42f8b3a88b30f659a0c81bae321d6a7206b3879f644cabbac14f03759ae2cd2643d457e9d28a13731262bf3ecf617e912269b3ed662070f02ba16ae0dea38fafc9375aa41747f96998a16ae4e63e4643d5091910731142eb263131036b94352d3775a26bf9495d25e23331323453ad0a234bf89d5cb691902d4287b6998a842a345576271fa08a74dcba94e46b5cff28a4ddee9cc4e221dc8ccbc3ccf5133ed1123247d03ae8a727a53c0c8ca4ea2bf8eb04ad8e66093da0859847348d685102c11e47da1e5bcc131a1e2616efb07bac96550662bf10a8d6b8bb18313564791375665251c8728477a0afdd72d2823052d418a3169b2adc0fec15bc45f6505591e5421dc8928295a46830f29b07b9b91141aa4498f642a849d1f61ad0b4b6625046f0af47758248ab2d3da8d7ecd)
(br 102
(k 7 12 0x1fc3acfe7bafc13a5f55b046325aad1c488ae431dc67ba5a4e954127350ff0b5184ec2d72285363dc3de968d936305312532d85afc99bed0f5ba146b8a92ac936389889b49aacfb5b8432829d2831f1e44c493a08f6f71674c53fa093faac2d7e75)
(k 8 13 0x2a4a08f18e951093549133cc847591f8ebc4f72e6ca7515244c9378a321765ba4255c7c2a4ea934b6834523e8092324d522cc7996cd47f9ae54859bac6bc74ff3b92f2a2b956478c7446aba17f513c4ee10b5fd44f149d94ea20647dd660c650110e23451913329363e23e59bac26ae6062442099527411721f487548adbad370aab98cc468a2d2eb4c4b91463aca75d8f125ceb2fd0f598ff1f13e0fea35f95a35c2fe3eeb3fc915980cc7d72771e24a566608bb35d7e939a88308353b047d91abb28c9691a43ca93e8a2a349f75acc3e8b36b8570c6a32cca721c2f841a286b43a35d6bf12e0af195f8a289e97f41a8a6b19232f12a82e8b32fb04538d65fd44f146ae50a9d)))
(k 7 14 0xdb0b1772d0ee5d90b45d6e59c7c7f9664aa4c1568a9a9214b496c4c5d1e45da567e14ebb26a3aacdd62fc819524eaccb29518cbac4aa5e515f68987b1dc832dc9326d7e888e6c11525f91949d662a5397591d2ba8d14e8eb4c4cceb4eafd833523a0f2abc4d661f45fb5c9b18e94c758211b1917ea375cb58b01)))))
(br 70
(br 91
(br 148
(k 8 14 0x4707580acc1eef1405672527e4ed3f92840c752580ad40d6ff44e7a9691380937045a8d22b3297230d644c734db0612c5126628a948e4a065a2aa49b07724d524da2447d2da296a9b89b47eaa9714555a5ab331602cd17e4b56a4847b8873deae88ad5fe154a0bdc8796ac122c5acb626242930b590947038e855166851fe4dd82a5b16125cc347d92b52c95bdcfb29dfe0c149afc92a8ca78e85497eb348d2125e1242c9bc7c3156691c959ae509b5aa5a9b89b0be2ba4d7e34d3f1469fc2435d56485a67daa44d8ab20c734395b8994b117adaacd64b440cfcfb51ad45191f69b35124b4ab06b3bc8b51b1428e26bb2565d916a79185193654afc5052254aaca70d64494e48a43230938991f51bed661b4a34b4d3272cd05646c5496ba12ba3b0111f449665fa4d2ef5)
(br 136
(k 8 14 0x152b523eab285091721727a9ac8b538e51eea97187dc24f51ea6d5d99a0db09212cd62c8c2d45abd4549f6cd12a4e5fa7aae60221b133fdee849090849ad72899fe4dbf50d71a5c8483dcfaa90a932ae53d7e8a7405ea0ea8dc04f7202b9668e51cb191c663c258ab323a5d44b6ca34d1f3ee8b016693d4061a3dc8cc74cd729451c639cf439ce41ff451cc658ac118e1cd464d8c19e86d86889ce47f9373e989a28a58a71fce63b0d5a81fae442552750da44c5c9955345034aadae7f8832ad721f6974da545495b4ed133ff024fe3ab57e8bca029ebf4919a626c33a36ef4ac9e93cc75ace4ba93789a96a911b9ec242ecb59e91b2833f8fc85ea89)
(br 160
(k 8 13 0x9727247e4ab50d2c54b4549035a8ff628794b53905b5ca7249552b3145128fe518815aa5a8966c049c8b30f3398e826d831d8cb94969394888dad6da14f4b14f2116af77f86096a6909712f6956aa45092d26d6a890f25ace6263050327e629829ec7cad1ca8faa63a47d730d0ea28436aecfb06d50a5ae39192d10b01474934b850c6444ccd809eea959891ce41acd6cb56a24ab510d5ae56d269127452f254c744aa16cd44bf4598da2ec29e429c9b4258a7405564d838c350135ad43598a63b351219b1f40572f5)
(k 7 15 0xe32764b51f554f52d60249a5c66a127e96a89216394f54363f393143d672848514955699a47d727ac042b6125cb8d2e11f7ace45cc050d0675abc434a4b09315134d18a71834b8cbb9d9217aa0621b3d44e3f230f59c8cd4994e3942445a46cff31ea3096293d718a93149b9feabb34f14b4f580acc5163252c8fa27394861a46513255e20e671b16125c8ff152559d4c5464c4ad602c1))))
(br 79
(br 136
(k 7 12 0x16aa718ee3172f722686aaa9eaec39612c513a3ec91b947798ef527576156792a47ea757248c92c249d62a24718cd558ab5a98e9714e4e98e0f2ab8ead74ac9315641a9d6a2ae50abf135dbac8999a284b9274793367a484b924acd35dc6274cd047b351d3c8479e572b5808a1176ff35c6296acd10d4956ab90c646cb69b7bacc4195d4b435c356a3fdca424d726c8762909167013159ac1)
(br 142
(k 7 12 0x951d70b1cabb274c53349a98a609525ac042d4c180a1663976172bb1ae5db04973ac3f94e3f576b33b91321ebb282c526b0b4f475966629830929c4d566629830134ceca68bb44863977137589113abb16ae325ccd13a3c8355a99b0159862acca8a6c731a4a918ad733582932a21e459c85725493d27a892ccc521eeb9c92e2e602f5)
(k 8 14 0x3f47e9eb211cb1943444d4f5d8e31ad8b092327f8ad63866b5d727a9ee972324656a2270d5d97243ca77a9194b602eb16a404f50a3809fa7896672314429d70d24a6293b0139632272f55c8a8aec569464eb8cf520c568fb419e30108391a329b9e2f70854d8fa2159a21451e8522c584acc12319728853fceb4b513868bb16677a266b936c510662b361224c1cc6445c3444d8a86cb602c116a629120eb498eb96ad44eb160231492bfdca35d0b0eb34926b50d244d121add6bb14227491286324493b3cacdfa1a4abacd232245aa72126973055231513131424b849a431959a722cb333158244bfc3f5424d523ab9254e65aeb8690b2cc85c8423d6a54c059a405721acab0a22cc87ae67aa73422e4a723dd6242b95990f434ff48d12bb19a5a92b4b62701315eb41)))
(br 136
(k 8 18 0x13d23e31c5717d7eeb2563fcef3ad7623a8fbac9ec257e1527559897116651237185f44a5572fd12a90834a4f6313aff0698fbaf0213d75c368a1e417d0b9ea425d9013ad4f0d16613cbefd5c92b14f0d47c59e7f0142c4e6e33d8ead426f21255257f97e2ec53afd3784b94809522425f4b91647cef129959df4b12e5393a80a4a8ea9a28e536712e34e3f212422e53977a5275a2f3d5a8ef45cfb5d94b12ea72758e152511eceb31d7e4ac3ca133d0fe53c844eafd66f51828f8f54dd1f3ed262cc41c2459bd51f4e87ed349587584b0460c8c4ddca9ea4ab3718a29f66b0da7522e59d1f3ee7eb52fc3aa2ec10d23c8bf7a8ea2e42f9e47f5aace02cd)
(br 148
(k 8 11 0x809831d1f68f88713d35c752d28e02b524284a5a5181ca451d09175a3abf24a28d424d5269ec253a1d653cd73d1aea33fd215ac349b8a19590f0ff9bc0e4a22e9bc0c24b45a0a6f1f27f2d3fe02cd05fa45093fd266693f424cd4dcff81b9480a1220ca72e61a22e96ad5091235c89d598912cf394b56a6b9e84ba24a39263958d155ff391d6449764211735906b526ec73ed462a417606eb212b345c4cd3a53c8d7e1730124c45e8296a12b348d9af5)
(br 142
(k 7 12 0x10b4646b99b012125da166910d5f8eb3fc5acf54e8588bdae030317e809e27e8b90b7390be44939758fd669836b2e89512b7d33486a0266c5d024dcbbbc4fd91c7c9e972112a79093347cb89777fcf4a5c8e7252c7faa602f51715a8cd3ac2ba3eb325cc135d5221675ad4c12ecb321a7ec7e722d4b325ca32fc5fb06322ca4ba6f0142ce319ac13ae1293)
(k 8 15 0x1fe84c34cd2164ce1b6507b7ea3286833582512ce12a10eb869e2466025d90d1fb0b406132d0bf868b97885fbac80ae52149dfa5459b1f0b99c8bf8490f48d1f3bd764251780bd47e92150a3e16a2fe3f0d11249bf5ae23e8cc945a8b552d0e5191947d7e49a430d16a31d424dcbf81a2e59bf5d6091122b59e976fd13a539334993381c34f1405fe0ff53ad5251e24861b1f5c893494929258f85aace5b016691f2745d8bf86966808fd21b1f40672790c77e8d731c5f4e829e570d2cf1f1267fc5d6a09b3ca9d1f90a248f871869454052222481a9cff9091f66ae5eb41))))))
(br 136
(br 79
(br 90
(k 8 17 0xc510e80d2cbca031310135b3426e7d7ba16999ae8e81f93b352271d5a6031911d334c21551d21a6b91eeb1aeb3809e4358fd2dae43e91b24cc250a3a1eb334f45388d8a19bbd67a85ce569334f713d7a8eb8e96624c7f668fb013c8551fe35dd691c74b307e124f6759f4a18c82ac043d9f5524f4125763ca7efd1ea599021adfa66c04419253592347a75725d10d8c859a170d3c82a6264bc348f35c9d2a9332331352c734f63a21c8dc4d370f64baa48697649a0235d134ddef193e87d3147587b418f75991e79095c050662936a96691d0b6b33acc10419ecb348c7e21cb70d5c9d45c8eb869821d4d7242594ba4adfaa73eccd999372f28cbf4ad9134dcf66091959c35ee21a870d743a268d90d7b92a4ac9bb5d9a7b21ab31eac16292d246fd0a77e91b4b61a7bd645d9ee5994eb93067a69)
(k 8 15 0x48c9e81ce7a5d435821a42a4f22ecba40a85fa850ea1f5760ef3e936bb2dcb31369bbdd424742ea1582e50f290a127d8c11debb3dca125dca42ca71461f52e6badc71891c2542bb13322602718555d9eeb97ea544050e21c3d4d343a9c96becef3ad135d8eb44c779a654bd5821ee755993727af50c77d8e31dcf541975729d202216ab4a8c10ab9aacd3a0d2e3136f7508c721a69a5692c2c3ab8cf7182968fb0154840b8c71a16879d49d5cb341f5522a58259851a24c108b28d1248c75548b760966fb0e59185d60967194185b4ac9d1ee26d9a7b176334f754902c10ef4394689698bb2ae21509539ec3f576891362e8899a49b7ea1296aa42689b3d4ba84a5ac109a35d822eb3542c5))
(br 85
(br 52
(k 8 15 0x1e4226caa125a3bc84b8d0b508e310d439d552e50b310649c2c419661352e47b8cf51eaa0a5a1fc9723ccb01549351ea92a4c96a6ae350b345d9097186d4048fa7b21424e57a86d3ac5d82eceb314fceb18dec539315d9d67325c0a8a7a0a3b230a242e5aa0a25fa1ec4b52e3ed412dceb0124ce366a544dd41465291ae4b9654392a898f85bbbcfb5d93f335273ac3ab5e162669eb5ceb09a9e86d44a52f50b1a1d12304f30d2cd4eb5)
(br 58
(k 8 14 0x1aeb50f25653af52e422c9580824bd53acd0897e9ca4dc53c8c9c9fa90c7d3313a90cad277a8972e493a541e5ea9d2d59b650ff1366b82a9e489a0ad61a4dcff176952329d2a5fa849312964866eff728a11767d0ef47d7680a54609669d7a8b927e2d4a98d8b52076595c04548877aa759a7b029d1247dd69fad61a565313ad277ea12728eb2749f931a0a1e9526ab910d3ad36b552c9eb059b0b0f21e53d4e89d5489fa6ceb5a9724dc8faa4b52e4549730138d9a2a4b92aebb079809f684b1c97136334f25c95244add2b1d)
(k 8 15 0x3ae1a9d29e56dd66bad5093945aa627593a60b344e8975183ebf4e53d4b94252a5f8951af0b18e9d669ec0e689404bcb34bb4a8448fc8fa022142d6a60863a54a32fd092b284b353b1d1592fdea35d2a24c47bd49d5a84eccdca16b010f53ca759a2ec95394848c13ac892cdea9d2e46b893a56599e5ea494a75cad44783ead5263d54220cb34eb36ca1670108b4497254a543cb34e52624959a7593d4051f7aa740ec8f539763e84396d5250912112e52e5094a89ebfc34eb233a1263bd499b34eb4ed94f60caa911e4dd265d94eb5224308b916aa98091f44a7a71a54538ce29ebe334549135f108833d4893acae9d8e9090b3c7dd70d13a4c4c72e64acd1ae2fe122a57275a546099ae51677597221d9a6bad6165d)))
(br 52
(k 8 11 0x9ba52a12d2306822e5fa8513612e7d3fd5226cff38d374b542e51025190128c69a4c435ee3d6029754b349681ebf49690d4257e32a8d124b4ca86d44bf43fd1236c2436a5a43b0542c51060caa32ec46d423dd066d98883036a8506e322cbb9184d8a3148cafd44889bdc7d9fb013948e88948dfae34ba547787d509ae505291cd3610e3ec6b51b14bb256a7918899eaa10faaca6d825151d5a428c9b9b9fefd24228e266b9fe8e89f8ec9f9cd5b4b5370d4488987adde529314b0d6fd89bdd1d4ad2eb5)
(k 8 15 0xa312a62cc4c107ea858a3f52a0a19fc4d6a25a9b66df412afb34dfa66982285ca434d75ad343950ba6824ad6021658a36862bf43d50b438e66bad5134105f146894052a0c31f126a725d015ac744f5163d54266869b34f52d52e2852a4c4a70417eb5c42bd4b910625d16cd04d7289b2841c9056a7a92a609525c83c9729b12641aa59a45a08548fd989b43149fad4fb34e1a84a24c18588309645aa4a720297136305f63057e4052e91a5417e434f2894d92e60ad63a75))))
(br 142
(br 91
(br 52
(k 8 13 0x17919425d725497ee512949875808755c8b310347d2619603411e5224a51f5952544b34514cda08434f2bfaca121fa5f8c8cd17efd30451c2512c51592a6828ca5a84862a44f24642a52932d152ead0fd5d94e628a72ee462fcf117645c8c8f9ea78cc4da0a4f5405093c5123f48f9192828c9ae9b0113f9da5ae34ba5442c25e830d3c6b223ebac34f59483e937292269d88d9f69bca526971ea24d79282f51a9517ea269a2acbb29c7a8fdbca249f918fb09b5f8d70d44c9e9ea89d6582b5)
(k 8 14 0xf2c5182952b456860a6cb63959b2d19a33489b14a3489125a82ecab9892e5f3043349a894ac7c2551228cbf2d54e2d8952d6022cc8ca6d8b0306d2b59a6084dafccd166796289b136c14a87d0e6890da89cfc488e6c15aa4c9c913146892e63e5660250410ad652f50de2a5e2485a66697e2e466879334be36982910ee8919a202cd26a5c9f89199cd31373f7e89b13148bf5e21c68ca6dca60a563e1caab24266a2c8913d4590680a3e952d4970cd5591943c2e1127921a72a457e4b9551cb4d5aa6e061e4bf059afd22c51a61652e54ab43c9823ea548f832906a92b4955584da257e4ec9bc7cff435f6cd13617cab4486b44d2e1643ed12fd2070d39519a689497f0160ad5262a4485524a9949ea525cd05ea75))
(br 79
(k 8 13 0x7333466b14b50f65d9826286f334951fab92b4c5306767712226d766095a34d8a668b307b488e666ce47eaef19216eb5aa4c5a8c10599cad66627eb580972f518a2a5765999a5c875aec4eaccc70d739922c1152cd2ae4dca73d92e2449b598a760ad5264e49509d5d9827922690aa4ae8bb7293ab97a9d42ede22cceb5a9316992e1e295304cd2b4908eb8cad6ca1667918a729734118a2e5ca599c64bc648090b305caf1216504975c8a8bf4e58cad67627f351c643d76952a4232e3545fab530435dfa84a0260b165a3044aa421e47da8aecaccf444b14ac95269c05ea69)
(br 52
(k 7 10 0x404369525cb94202b3498b2a02930b3a08cb1f48972cd03cbfd4e55d2628c3c9830d3f63e2033596ab46389ebd52d5d90911298a4e16718988bf8cbf63e334f13228cd3466cb49ba3eeb3fe029525a4dd191e24f6471f719761fc7aa4448a5c955395948c718f527c84aca54435aea34488bb8cfb11f4dcfeb326c22536a73bd26b5)
(k 8 13 0x28c89394b5092c3501668a2bf52a21680b34892025da54b71f252396162263e868bf2d4c753e0239417ee5bb8fd4f0309b2295a136794259a1369d728913356a448eb2249b4aa4c2cc49a8d6a225014a8a316a5f8853a60bd46392b2fe16136b316b3f53e02778913049553a462e42d88696de33d2fc858b928a912543ca5e024e91ecd8f889212c12ae609ca56c84869ca1bc4dacc8f3ad6a609e46b922bf0e56397e952024dc4d9064ad64f23ee122cd3747c59bed52cd4988931cbf1253f459ce4f224a74c10bb5fa024aaa49c917112a772ae5ea75))))
(br 148
(br 85
(k 8 11 0xa3141438455fc34759ae1fe8fa5b0d43ad4848872fe067fb94508d69fc4948b4113a7b2de1a25a451ee0255cb523f2555460b9616cd14e47c24c8a875a86b1662cc759a682936693af50f1438875a965083438eb2aa5d5fa749f8eb1d703438d6b58695721a6942c29e1a4f613037283488385c342b6022b61b650834de1a16b3d4349bd5603031a693890ab5395d61b1f668a910ee516631d0e9d11f4eafc4d8d21a47b5060217e574eb35ea75)
(k 8 13 0x3d472a8cf744cad4b4519ea25e02cd18a2b4c17296a335ea2b4b59693705b5ac34fb42480a132d464f1a6841c3466c94babd4628d75a99a96891335134b5ea78d36826915a535e22fc5356b5747c56e272d8690d21ac172c2c5c912508e54892e404973959a214977a8b90a2a90fe4854e912247a91f6695a971e28487d7aa86ca142f10bf3695b250d744d522aeff44d6a84c343e8ff24d52464b54db9459912488fa63542f505b4885fc049354883569415ab34d21094fde29299b3d2d254454b3512336630d16a60b961675))
(k 8 13 0x2ecf51fa4ec7c334ff8690d5081a59b0d968f18f97229dea3c52d80d04759422e45ca322b21af18fa1242447a86eb96c2c3f5c6858f16290f1667185aa165638e470d18a56527010b34287550c244d843ad45987149a761a09160b5c1de8aff62c66ae31487b940af5f89bf43f5765995a609e30924e8cc067648cc12028c98a7d18a9b256406268cbac7b98a1e682cd1012756653d7660c265a43c55c05ea9f))))))))
(br 127
(br 88
(br 126
(br 85
(br 131
(k 7 14 0xa8c8c59a66116d3a3c85152cf1907d49893b8e6e1274b42d33699310952f9c62985f45a84554fa4a972af13985b2cb3919eb351962d68685a567a8e3544cb91c7471a46998a12b498a46958d6d21773338cb3938cb27255266f5468a11e439a65311ea8eba4a915a4a9a5cb41)
(k 8 15 0x12f434ac75898cde0669ad410cd63171581a167595b1173d4a7232670351d119b88ca7b0342d33959768f2329587321691b1d427aa3a88874bad2650447cac8ea328ad0e06a71433a9692722b68325287191f62a49c3393a9bc0c9334e6245c872068f256a727e46cb036d064a0c44bd963215a26a7f23c4f172564ae2249a5c9591a7293ea79eacc59919494cb478bb2333143c23eaf234385f16c17cf22dad45c87588a2d4e4648c8b58eabc87a330324c99a6e95c452e47495a5d3f4942759681cc43e9268199688943371774dd5e65c8ccee3))
(br 105
(k 8 13 0x991653ba6f3b25d1728e4de964c4979da2e9b1373a90e9db2c9884de83159da2e27e4621c8a9ee84a2f3b4d8b39dc28cdcf709f659771726d672527684a462cc56d32396772148c91c766e594a0d544eacc939290b2132316ea993f114851d9884ccdd2f15baec8d3f1693aa7e5dcee32e3131b497215f391121dcb325ee39b0b59ca327d3a89cbdc2fadc5085b1ed3e4d9667713e62966979d88b25c4592e6b0f6445ee9b16e4bacc668b39a92a729dd324c44d8b24bce49ca62e514238d8a65a7c65835d3c5f45aed0e27a5dd044fa965dcd51d4ce2f132625987f15a1ad8a970f6b35090b28e5da1c1dee24c9ed5e38d4b498a3a1c2352a50aec5462e932cd9707)
(br 90
(k 8 12 0x5981a3aa7123465114754e73112758a20b71942e761d4731f45493e1d73b284eaa73db8c395c67582dcee168ea2e9316e2dcafb8833c4c8c8e5a5a1ea7438a08999ed4f3116e8920689c545b8e571952979d903226af8ba6c1d691a3e562674b10a2fc8e0e20e9d97c9da6e262849b2469f71aec398755391e48d762248ba3c39aec7b8738ba6cde23c5d90f2ba0e57cec9891e3e9424d9d4f644c57c8c448a15391e4d9d42da2639aed0e57c44e6244a0ebb1478bc7526cb)
(br 80
(k 8 13 0x51cbb28f2b2daaace4315d64d8954559651495718ad2356657c59a357627471aed3125c9c879b6a62b33ad0493915898eb38d131a6422ec29dc659bae57650c2c4535398e30e362abd3627d16315d6499450eb3915ae340c39b94214fa8bcac1d682eb5985122e67126ad0f657936750b615c7f9d8ea9f65cdc5da260f7031128a9cc9b658cb2edc645c5f22e50627530fe5d93f3b14e7b59c3c24f393a483c25961d47d11eaf1cc3997d764b82348b2b9cc5f1f4989ea3ea65665151522aeb0cd599c76f50c9a93b249254d4f5215d28c898c9535394eb454f37116e255135d94e56c5f59a64578adcf4f75988f5d9d717a081dce50932d1909f449d234a323961224a72ce5211771916cec1cdc612e3d9cd6627c7b6588f20e7b2cd767511329dc61552b41cad65a1ecb23)
(k 8 12 0x10316e9b10a4ec7b4787d0ad3e4db2c4f936459c6658b7cf4e33dacca087d38c84a8288cf56638ccb13638e828ecfc11f2b719275d926eb1553a8959ef45a08e38e92b0de3b94e3e9d4adb2ace322e5032dc3d8ee22f3d29dea81accc72822cd0a4951ebb0772ca29cf62d9d89ece48ec65413a88f8b8a720e6b14cad43b2e468d13b2be3229d0f2ca8b24e062bf2b2565954e8ec65d61dc552144db14950e65b8b913ec54aca723d5f230f70f24dc61bc7ac4d0338c396b6486568189f21490bd5039dc8c4ae0615cc58893e8a9261d49f42c656697)))))
(br 122
(br 125
(k 7 12 0x544a88b539c3c267414c5caa8c74598aecf6365a498aa6671105150c4e99aa1ccd230f31da089998c54999335484c9537d468993146bccd9a12f414d51b44488aa67a1e455ae42a952998ec8446d766b90713fb695249a3b1b44ea20fa4753b678a88b4ad6d2273d35c89a6659c76424842b755be8b59ec6ca1c54505518a96698c75cb29)
(br 85
(k 7 10 0x12b09e9ce2b43094a4d6b1b4848e88f297074d577331ca0f6cb4dca7988b9172e50cd2e6830f2531d8ac0c80898dd4e9b2854ced2b8891b50e3a4f4a8b344754340656e525249e569da0acc53a62336528e935287152aa5ac84e21992dca43c9cb21468131966690790aba8e90c90acd5323)
(k 8 13 0x26cb68b70c5668c58ea5c9592524b2b35d1d2da349d59889adc9488b90a357627b2165c8c35d134d9512a250ce681a22791219ec8d964cc90c8c43c4d7610a97056174de4f9e4e90f620a749090a1ee4a7495b12b9d9ee228d222929d31d079394a99e8793e8ba953213951a1ec7925d3a9959c3c44dca4a490a4a8aa62d74ac98c3c94c7488a7aa0a4a4048d9493a8ea2b134d89b22688a0e6728a8a89ea9507a5c040f6768bc3c49d21456531d6588bd041371ba5a4c15dae4da0f3312b4a6964f6828ec4c749521968f94c8d76b5)))
(br 114
(br 136
(k 8 12 0x3b26c5d89d89a6223483a4e829ba3ab50c52a70b4d8509edc640c66aa4235c695c05670f216217414982ee622360f4143e664ae0611b41719454d5310f24d895c055b54d056640c4ad9ab34766eab19a719274a56649d29aa82fd6e62137314544ee0223552b32264a19a5a64a98ced330adc852e2a4974856698912e352e6e25c8eabe7b19a8711a93216a5a6644aae0e57494ce42675db4cfc45d339aa3b4b12e26d8a94a625d9014a5664fd1626d3)
(br 142
(k 6 10 0x1445c8754cd1e4daac4a92962b4c36937a0a66fb1561d512949a6b5092aae8218b07495a68990725225e264ad95f69316f4d9562a49e86998aae8235c6bc9494c4da62cd318793d4ae4703)
(br 148
(k 8 14 0x8d1570b1aed32028590ba0931918859ba1ee316a4852669c4c808b3719765a449ca309454b557890bed150a57dc4d276515e215664246d1264d8e663ab45990937cf5f61cc1373f9bd6697878cd25ca926c71abc3fa4d5626e9b22a9fbec9fb5d1321244d2e4d9dc4e92e4c9252b4d211c4cadd0ab36990157480aba9b2029d5a8226bacd48421f013bd15251a67d87dc04e3494ee49c251b3b22a4966e54891c252e4949ba2715699233351a26d6b03)
(br 160
(k 7 11 0xb51c655c8d31206b320e42c71c5eae2cd1b20e8bce483c9676b2c047da562644c926ad8395e9d8e35a4b99288ba5c931260ee1eb39ec849e99a61491b34928aeb4cfb40e6215669c959a79b4899becd31677d1f6bea86721662cda61b4cd2ccd33b1337d956af0a72b49d92c0d7315)
(k 8 14 0x97c3c7d8e35087dce4abcf64e574cd91c24838fb1372e4d356da5099893115399bec99cdd239cc549ca2a09343946aa55842a26a12bc93113226d22b6fb849733b212ab9e84f6d33b13619cf2a124d5a24d552db0946c849b9f61a5722cafb48e722cc59ab42e8c521c9b56cc4568a1468f257ce422669568b346a6e142d32ad373ec9366a643c88bced5ab990825e767909290a64a90ee2756a4ed157dce602749214ac4d93b59c3c3d8c5142755995e85c8c286ca50cbaa0e49ace761272157bec26a6e2ce4a0d68ba15259e89b202b3468972cc83c5d5ad326e20e2ce6e2929d423355e49aae1335)))))
(br 138
(k 7 13 0xb50fa4d9ae4e626d30e22761e2cd432727126d56629732774332c9aacab38cbac336e69da724ed212a739b2889c656109d4995f399a93f26a27e733388935223998ebec8ca464652e19b25465016982b41d55a979ac65d627a2750e55cd427d394e99a754042949d6595f1d35cbb13a8e99a9ec44ae8a1da66a4a54222d292e2949fc50e6a8765ab5f709)
(br 142
(k 7 10 0x3abed23222c50fb52a7432e8a23446c6454a32fb34d9a2547db34a91e643011d63a4eb40e324dcb3698659d6464054714a85871579393ae22750a2126a565ca5f64f52312690a1ee30b365ab55709175718794a4a975a42b5)
(br 102
(k 8 14 0x1c4cb0f3112ae3152bb2869a9497234c54fe52e323254c93cf441e422dcdc5a49235e6f2342d2b06bd5cb719156959970f7187f31c2a4973aacc8f26e1562250aac56a4c3aa1ecb2bdf735166918b369a3211a6710f43a7cad16648cce4fa1eab71c94629c61eccb3ad115a9214455645c89a2e59a22e36983123423ce25988d4295b411d64fc972156662c46324a4236eb88d1490893b2e1e8884bb8da6a2d948c87912e65c65d632ca1a4f65235f65952969a14425c62122364365445f6a527e5952e44c4b94b117d895a22a724cab75ad67a504b534c1ecb3016c45671946852b2c9f5a95e21c8d22c9369849cec87c44af55b8e4b01)
(k 8 12 0x37881a9d6b190e3388af09759926717d92b2cc932ae75967299b8e32431112e43df671255a653a330907d5a869aa47d91ab58089338ceb34c3c92625469a7cd7429f4698a742a340deb3428734b936438fb49ab6133508d1ae8791ae3849d2508d314a5988b94c2426ea123459cd612f75686bb4ca289d52a7e8c8d383b8c6c65221d1b2333f05536a2493216215c64d926a59e8a51ae1b4de9b12a7b2ac98a4d3a11e43b2ca08cb9caa29b19620aac9346ba56b25)))))))
(br 82
(br 116
(br 98
(k 6 9 0x2d2909d68d075a75662dcf54192f0f0cd889ea2a4adc844989d88c25665a466c4495841b36aa48c844993318251a694594c755efb0eb5982ed355e1f53b2ce6a53489ca5eaf1)
(br 90
(br 148
(k 7 13 0x14346c506069b21a41b2d230fe50c41bacab5995e1668d1c5963d8e5494f1165110cba59f678bd5369d15624a7aace361ca9b899117593543cafc8c9b50d962dc86d0e06a72a25461e4e55115e4e6074148e1ae323686957223659a94111b489cab33f93d19c53b94fb4d8591252ca0c2694e3ba447894ee546a4c4f6422af0359d2b0cf5d929512ab8914e15e55a0d761a4349e94e899f671d75cb0b)
(k 8 11 0x8921642dcb212067b8f76587554539859c70d19644de281a432527a2daf742c8da1608cf6422a31b20640e3651d96f728e8789343ea29cb8c57a3646d264392b31a8d55c2e4a206ab12181a9c9088bace564ad96f727e24e2e2dcaf95a4697b8c4da566593f4853348d56a6c2e1b4123689a464f54e1414693f17718cb858cb27aa70aa20c932bd9a92c2e4227ee3282f74cd3929e1b350ab40cafcf54e26c92a27414dc81b2dee7d90d39453506959ae72d0492c3cfb0a93a9264493a53aae1711))
(k 8 14 0x6738d372848893342e3a90bec43a6e5089d7db2c65878942a723a4d54eab998e51432343cfb1f69aa4a4861a24ca78eaae162ac9a895aaccba0c3429d57251f66595f1d718711269da9caf234fb20e435c60ce8d394fb499364e8e553aac66a3a19c9146a4e0de937db2e52c110b0e587c0d164ec9288d4853d9bc0c27f2b4190f28503539370b558e51571d284af7d92312f1115e548c1396470d2072510688c75c6b72825350f46a6e7590928321474a1c6cc1c8d56244a09423ad1acd3d51d39436bc455872a45f657872a446d7890a930fe46df626c7f5588bc3c3ae1f511ea914683f84caba0c9178a765255c7290991a848b8e588a4684aad1d206395294751a4a5430f135728938e88d88bedc61fd291ec16c8b1ed1b23095a73137a95a495358dbc5eeb3)))
(br 120
(k 8 15 0x2bc9d090cecfa4eaa44e9670925e217652e42ea264242d2f12b42e9b2113959c4c95808fb1f68710b80c852b3dc4ed3615c6bced6669c4e52e5017552c590a5e15e2853659b145156693898a12266bb4c22e268ba36b37bc94252d3978578af75c1c2655a9a9293125da6ac25cbed254c64224ad7236b37b8af136b916626e02246b3202b7315254486260226cd33b5cd349d8a124dae26cb6a1415d6693568b32a3317295f2989c542a521599a67d850d73151721a6028d17244d667da768217298a731b0b72b13e97a36d33ec9584ca6cb38aa73132ae9a21cb2901b6c84a720291a5669bdc404b7315366991b29a9112bc4a0d671394bd46b89d1f69316624df698a565cc84ba42c225f653a02f52025398e934a82eacc5c98e8096e253014556653bd45798e4a55759a4e271d)
(br 132
(k 8 13 0x11542c29e56eb0da2da4a4d6564fa3ae31164a566f718a668f7166e3468b312b7b997294454d26a2dd2a49c46ca51766b8d4247446b94508694451d66b8d573708d599565093b4750d75888cf44ac7b59a16156c165b35c70f25222f4b1264d93e59c95ee26a4ed173150f43cf44f450ab62a5a61af747441a72555394ec7f9289ac8e0e4ec49c9d171c51d9e8971669f2bccb9bb35c6d315e38e1a4c62a49890a7aaf6298e2dcaf12f80c3494860c050b90c74a138c6088720d5e5b98ec5263152e891c2ce30b79ec549ab142dc3990631c44cb15e93aa9571d4a8af2033d0ff1531ccb09a638b36294d4855e2b597351660574dca32157890a4d971d087cd58a8ea9a8ac459afb)
(br 128
(br 125
(k 7 11 0x13b2bc3faccc732d1d1664b9ae932727293b8a8a91cb692cb392de5e2cc2de9a9ececb3912cb909742de762dd5e888a0aa4b98ea54a293f24f4516a2bcc72de233915e94c861a16aaf24dca0cb214ccb54462a87216468b725693d046585b57ce51216b3d10e9dd1499a8a2be1a8dd045c68a57e831d48552cd)
(k 8 13 0x718cd41acc314a2b951b3b1c61cab366c444d4889065d59bd46689ac4c94b351acb1ca25ce55c98e4995e38c7a9ca5c953414393b43e420d25067639459c3e2265ca4418b372888a1eb32bc9771aa59aab2961c713a093d19621a32e7b69a0a1c495964995e4288db2c9db8e72cd44842b8c7b8f589a22b31364f5117ba1a9ab2ceb2ad215c824c733526b7127a66c44728eb4384313b8da2286bad9a037c5e4a86b2d117ba265c63b4154886d0416dc6658949a92692a3a7a8f74859655974729d63dca1d2d968716549a767ba365786724ef7658eb88b3652b5))
(br 122
(br 123
(k 6 11 0x12946a072315f46d216ba264992508595d05662bc45e8e8325254936599072b65ad444cf645889a2d6643499a5292ad419cf69c93f3744cb92cd36223472452144d96d3)
(k 8 13 0x60b4c832e434d0e272c789a6c88aac2d60624721559232ac9aa82476464d9976f24ca09415c91321e72b59ea9c4745a5a67db05320d3b4c8552c52a244df616b2f0fb1359da62637916ab91211f7135ace63a26e9e8cb4dd699db4c9989757642fb46e222e4cb24efb16e5c8b715669ae48943cf426cb3818934cda621c9365cbc448a89828ea6e062ab272ddf64e4b96998b2113633889a193e50c938e94334e7313a0c5440e6e26caaacccb6985ace5f643488d2c35da751097a4d6a444a3becc740d3b391a69194b7db9435da715438a89158ead4a59965394220d6631d672ddf64345a92e9d69a473913a3ed8e5794ee5899332cc506074725c2a2728fd6b1346c538678d92f230912cd8a082b32d526fb28e2a58a1072e90eb549b4e4329))
(br 134
(br 123
(k 7 11 0x56926cb26ab314e858b9cad66718a1296164d73968229c85b5e53031ae89c453620c8b837c0e6f4710620d5252e532b65ad45496e35e962dcf627d164e47b40d66498c12064a666d713e49ce4b94d939126ad2cd96d3)
(br 102
(k 8 12 0x179264698e32bc57b150bb4897284832dc7294e719064ad96ab4c90b1c6699f6931337d956af22e85b2d534103a98b41b4859b4c7d994b50fb34e162bdc65993362d0553110a9718877d8d30932bcaba0b8eae0eefb21e2af2769942e3658549d43f8832d4ea9ec2ca739428865719337da762339166658c515ae3508af4b93f42c8195e49b8d6a38c858e5aba4c41abca38a5a9d37729c70321e48b2d11558af4dd1129e32d5249d2681a2e99b8da729)
(br 144
(k 7 13 0x16631e66eb1397d9d61a699a4efba6c542aa466983ad346162287264b97d8c72669194ee526649becb934d5665c2c508625531128444abdf6c51f6284aeb04970ea5490a3fbece523a2ccc135df67298e93b28999169f9ae60bec4fd557db4e22a382ac2eae2bf3732e0729)
(k 8 14 0x2647d87db969b414c44d8b7698b37dce4306ba8a8831ae9bb4dca32c99b0459ce4e57dca46b81ed6e65b4c81c3dc62bd1109b2d6233932df627449aa4859a64a441b4d23718af15f5b7dadc5351254a823ae52818a0bad4eb510b9c932cb1aea090ab99e85c853cadd67dd04938e595c448194e85ce45a8d3126fbad9723acfb35e163ad035394765ca69687206be942b4a2a5cca90b599a1e8a996e3a088ebec225a69bb96221665793765c5469a66ab8a787b8c13d6a6394e579267db965225252e16b509e5fc4b96e57da5a62d4cb87b8c2092918f0b59d5388bee7313))))
(k 8 13 0x4cc595f655ce45b92b3ed9b4105d89ad485a826993926694d95f6932522565634d0f8992921f1398a470313d4dc4cd5efb40e720a2aab8c28c4cfb9489eb4c9e8ab1a7318189757926e341c9e8af66bee8215ecd0fe5b84abed8e1b4369fd9b39225431529a27737142d32de4289950becfe2ac69c1c5ac4c349424e49e9d4892abee16285ee614a0a84af53847626b534c939a68592721e52fb49c8497824e96aac2ce38390309dcd96d87c2cb327287b8e56253031ee28eb32859a5bb8e6e4d459a16b50f627e1671b4e2711)))))))
(br 85
(br 142
(br 102
(k 8 13 0x1337da54999073ecea80a0c8f0fd409334e9272e5391fb093a52a13ec0a5532e313d53a2a29ea7106fb35d07859a60b999bee0221f474ad273ac4ba6e6bccdc71118e85872a334353d4e464266824ae32a745dc703236948c7304a741e168a84f4feb3486021032368695a6ec127b1541c9bc8dc6cb085b8da64fc8ba172546c859c69eba53335d01a094b42ceb1c7038c88d52c94d0d339b8ad213153ac972cdf693)
(br 116
(k 6 10 0x1449d1f6950fb1c737b2aae1836555e1631cfb99a4c75899aec99b8dcb111459c9facb25646d4e46d212369d9498229abb2fe7db0666f5)
(br 74
(k 7 13 0x9d25683c2c5b967839157daed011fa1a67a4dc7ed0d2bb3b8cb2973839337d88c9f66d4c4895b8eb41c83ce4a9224596cefb5a8e535d8e932469294e8c9192133d71c0c858b98aa46224a6a6283d9dfa84a96cb22a27ea5cad197ea124ad314953772c444094b2633d538931f74d4c49ea633334c95a67235da86486021f73753c4ce428ba073d59c2e4cb27493b3d0e2af5)
(k 8 14 0x3d42e5a74729e6b8b935d317aa2250478aee5733139868933f60e6bc2d371ea5aa230121215ee386849d151555d5a34c244b995bc445d3b157a8488935493a75057aae818a682245572bde299728539524cc0c88872c0d1159a744ce56b3a6a98a2e13aa74e5665045da3572f51262361a29a8d7a8f588a028aad4ad3ccf43a98224c9ec04bb4c8504eab92224ce1a91a567d9334a4a7a47157aa65ca0d3652aa95c0c504d2cb5685ba2e892a44c537499d45490d1f7113a9e434894a2a7f38d361ea694885927a692a5265d4056a41c869f69bd948396a86a6e7dc444ad5a5ac0d012027e9352d5012eb2ca5a564f52b598bb53e4699bd51b21))))
(br 136
(br 102
(k 8 13 0x405151522a4bb294953d4648c9029d09d2a9257296a4acd4508834e96a64569285012d5024dc54c8419553291334ea024ddc72b3a8e529ceb4ac9bc04fb166958b328465549724ab8cd36518e1666bcf52b538b3c962a4cd2b3f51949c59a2b6117258c41599828a92b357188f035c9c669d1a6b946463a5436875c94ba3eceb2cceaa980d0441d06277014551b599419984ec05a6454a917256e6f35266d326a75c65c69f24a21e9bacccb1969ba4e52394933ac4653759a0695cf475a6f335386549483ae492b049526a17d2559b95c6267174ad271673f1c63964e8d9f66668b610d3ae85cd864a494b7a2a9a9e964699974b80a34729f62662dd072b29c92a568c9c6405f74d3d8e549582434e3759098a90d3ed2b4660f0b)
(br 70
(k 7 10 0xbb4f53926a998fb90a529384d8aae992ad428f2b4de9634d379096629684cac9ba56e345d199ebf4a0a5234c99cf68a29b2b46cd32ce7229abb7e8a0ccd1b34cb390bd4858f54dc698d393c1c4cd772ba589b126a71a685c1cb32822dcb39ba1ae3908a0a1ee31130b4a5d2e5)
(k 8 15 0x2a41766950953651fa54a7c4494210da0aed0b3c8b4879369413f49cc34eaa1024e1b413a8fa69a66422a50b1747d74b945d84ce826d8a83c9534142dca054d0656bb26e5868284b8c9596798c2dfa950bb394f5a5886aa67a2a4e5748438734ccfd53a0ebb1064cdea72a2ac74dcc12ccf614ebb59c7ed2cb31c6e94f87d9fabb31ce585a7426c9d4f5012e4f24a8394fd989e4ea176576034b40881a54262879ea422edd28095d4f4fdb29d41d60223d075d9032328f2554e1e499ba53a5d3d94b0fd9ea2a4ad075d9747ea022cd659e9d2754f9253f43e8f5a69217eaec49ca47ec547e8fd5d8e9172fd53cf4d243ceb24a3eb949292621d214c441a9e98d2cea10ea740c342634195a96fd45616b5)))
(br 148
(br 102
(k 8 13 0x80ad441a74b7065549221fc83b2ca725cafbb9d4729ea992848a9ea2d30d2cb01494cb3a45ca02f540839677014543ad2681932569970d166245724cbd4eb411c63950140857b8c18dc6cb15a38e2a92c0c69a6ee54045c8b96996af5bb84cc350121a4362a49a4a80b944194e5c94280bd6821fc9124c48994a12d4288ca5c9225a9d6ca690e386a125c89124dca09153c0c719ae932bccb3a8579cb0d26ae94cc2c242699d90765848ad49f90790cd471891b2d035386749850c3d3f41c95d2304aaae6120c134cec59a13037291b48422e36a718e9d24dea8d)
(k 8 12 0x2aeb509d6b88153a5681b946585accd274c61a91bd44955a4ad177a85daa4b9244505ea81a65ca32c86bd41730b728abad4b94261a595ea569d50f3d142122e3206b58683acf53740442e0242df62175786a4c60a1a43532af7286907b359f49e899729d418e95a26b614263cccb583a0611253aee462d4499ac4f155668d7ac844e90f2730321e690b23d982236cb4ed0359a451a18e3ac4192a3431d1a85a447d13548ab419777308c125691b2c608159ca430346ad61a264598f69d11b3388dad5264351740d234ea35ea1d4a1a046093a5a9ec8190d46d265d9a46096b0b10d495262cd378194e56ca0acd237aa35cae9))
(br 154
(k 8 14 0x3ec434578af3ca767b15296484792e55a21e83a2abb31c794a9d2fd12b4067a1a4930ba751067da6e809f6422ec3ea172174b941f47e843909d48da428bcf4c15d879486021345d9e53af5133236f5538c118321172fd465c615e436829cb8d0715efb19671c662a41cb94f44995ee5434cb18f193a616cd2325a95a45d1542dfa0935d93185bf485c3493c04f546696056d96464ae16fd434f57490d1d21a4a1848b97eb8c49491c1dfa749f62bcfb84c2c72a1a3ecb9a08a12be131566a047d921749093c64a42d07425fa809214dd25405ca3353320e41d8f0b0fe39582e329a0c29583a4a425ca86aed4223ca71fb3d22e92a546396a608fd39567210e35a98272a668d98ee91218ca1285b35263f459bc44ac63c8dfa86c2c485fae324b016591b0f159cf4486461fb4b1a68da47212760ebb09183c05ea8d)
(br 76
(k 8 15 0x12317719a8cd54ea45c6b98991c84e915e27d77194abf43a96d2da489d6ab0d16d7e92386a360bea12bc71cf4b9a7699bed0d4ac1acd29cc0642e524e216ad2329d21a809e434a02959e91919685ab49186d7d942e5908e30f64fc649193d41e42e566c5407d3dc55239c93d8093d98bd449c4895a7499a4c5039e95f55216718a14651a4c45dd567a957e8af40ccb2844e99b4586a025b450a0614e4ec0e568bc34859c60e44a9c6754cca73354242d5e3344360e754f5272127701728fd2e4a6a1ae5071e04da5c8869ca809a4b91e2cb568cb1bd3b3d1377e85d7297265a54718c70afb3b8dca0b9a1c0ce33ec71b2e1acd8a8fb17622ebb90a633322e4ea6259cf50106f0f2404d653b967a2bcbb3ed2a49d0313b2332cd366c55eb41)
(k 7 11 0x752c299919a2c042d5d632de238d0b25640d4e32d0371ad5d3250e324dd21648189b85ba64a166cd80b945d92b858b2de53d155669cae99086951471b3471a164eba64a3ad0348c485262ce0650996e31d691aee32fd19681834bf5033a95b3952b2cb33a584dc2cc0a46e32cab6ccdd21545ddc7030f2cb0795a95a5da4c3cb96430d2464356f4cd4e4849ecad2506b99a57075d92b45d274ce02f5))))))
(br 136
(br 70
(k 7 15 0x29c62a06466169b16a9ba4c9c9eabb1aed31fa2069b5a94221d762be9baa5a61f4e5314952e4790c2b533440e323d5a671a6ea9a69ec7d85d9faf5698f2152bb1d285a6cf746cd328afb5aa12892023edc6226c53dce34da5c7d9291297db161a2d4e372b0474a6e878f59487f3ec9ec258a34c69b95c64f42d9f63ee368cb360222c62c65eeb3)
(k 8 13 0x12b1fa6289ebf6169b1fabb0c595a36b310a25485bdd9a05dcf55b41c4d2b2564ad2f41b8dfb1909d93638e9b3772a1a4cc89b14bb3dc9da5616c9b1e4848f27b9bb8c3cc2dfa7aa849ea2a1a61a112bb21ac5132c11824f66e8dc55ea42cada9a8aa0c84a029ca4c5cacd9afb2d29ba2a9891944d324f5293dc4e5ee9e8b4c55013dd327d7a89f9d44e5c68aa8459a65ca252971069327c44cfb2cd525c9d48126e7da659ad30d7418ee215135089c9d51309f418fd21acd1cd4f0b34d2627a499a43493d6b8810fd169a626a11420e6893a88dbd4fd34a9c9f5d89f142d31315093e2bd2e8309f99a368a99a2a63a4a4f59ca4df61f4890924127a869cae91263f4e5989ee80a2a792ba1cb4d36892ba67a4cd2b3ed1386a2a4ad0b4cdfa8e9a536b5))
(br 142
(k 8 17 0x107130ad418899d56a4ba6c4ab4d37095419362248b25cd225c819489b1124052a5a8919ad2e60d94ea22532fb13f368652544a9b5f68c83aa25295a9820b635bec9b2d52ee317626313569ca5995715abb2af0b8c8a1a6cbb09b2c9374c5fb132ca16e16e35a92e2534b42ce36983dd342566e395338126622d274cd0226cb512a5696a69319210f2892a5314e4f124f0946413de280ad4ea3143bad4a90daad94d95f68da4c5a89ba196691a5626d154cc95c2dfa4851312a89c64d371c0c4569a1a489d45fa2444b87dad503154f6720754ac550134d722cc3a91a3c67abb17669c055274897d3d3750c50e83130bb0bb91c851a25dca44c5dbecb334c9778cf444da7014c9131065d848b152654bec46926d34ad0324229c9b2ead652f5)
(br 148
(br 70
(k 7 12 0x40c33a7ef113346de22ee2774f4dba49dbc56a1223dde284acd5b252022329374b346086d5089b2147bab4c548eae1d21f5ee9cad48b81c34599c6216b534c789097dd95262cc91c250b4867642c5056a87a469bc3606e511b25cbb8992b4de0646c89d35f61525aa253f25da61ec48636f111b49bed6646c4fc8b59a9c95bdc4fd063de265a88b53aee46f5)
(br 58
(k 7 12 0x10d142fb3a44244fd426d9ebc4c11523dcfb34e1a3ec85a8612749314545795c44e2b0b78ab42b53f788f70f7133a5039287bab4918a871bdce91d25a5ef5786ad415e81c8d2e0b941d95f62a4fb2cc97698d32ae8326ca7788538fa930e312a5c48a6d6ae510b22d062152e2cc54b94d769b341a48b0ce59a8646142bb788bba431b454a889772a2a9cc35f6106359f6a92cc8a96789a645da85a6f5)
(k 8 11 0x7dc543dd5b0d33459901699e22cd0b454cd9d88345606e51133699a142852e94d12e69a9a5110af1284214f1a688abecd32e99b4134913236b340c8ab4e5ef51453c50a454c11422ecdaf1629231f6628f13eca736d34595f621d2f0d729010838a913226fb7ad340844a3d87aa1c72bde9b0d5a84c626f11269ca130d1f659503418915a86d69b944588b2bde2216f1126d397848c6485bc5ef15568832d46ba2659b4d9a81)))
(br 76
(k 8 16 0x49b34719132ccc5142e3918bb11291c2d17698b32a2bb25e48d2a4fb8c973dc2ecbe4b966c58cbf4aa84f632857e9312b650a07194dd8a7dc35013c471939868c51c6255a73d4ac30616fb9090b2431b80b94aa8e5918fd436728081dc4c3ec8d0b12f3b40e323f457ab5e2247211217288580cedf7150fd919f6699e24f472da48da47398a92f80bd48c8b310b9ea5642df649c85ca4c443f372b4dd1714591a1e6991b131761267a515c62851362c65fa25c2ed0b7e8fb38dca7ba848ca161c6bb42e475723291c0e1a534fb0af7da025d1f6c509772c348190326e3220dc666e26fd136899ca719a6789f605c9b57ab4499f6cd8a8fd2564699b211665fe2695936f70fd91887dbcada4d0390a633d257010554d645a15663c5762466b698830e59ea15f64dc9bc4d034dc55eb41)
(k 7 12 0xbb5a8bb62c94484736682aad449b364ae91126296566c04a690b748b52a47189b85ba5399292580b948192b25703909034ee4a5155f24b3b0695d966a927293898a90dabb28ae38c842acc4daee2efd0a95d8a985a024ac5534cf730454b944dce5424e56d2423aa2e8c9f6911ca394ea8ba026949899a9c5a53695b8d2324635d2b2b69b0b81c348192b629237b8b3699f65443996a2aa257644e02f5))))))))
(br 91
(br 136
(br 126
(br 70
(br 145
(k 7 12 0x27f1f3dcbb0bba2b8c868f771a1c256a1418fb2c27d4a8e38994f0902a556518e6898f8735891f7b87daad76f50f5589564a8ab53b349c85919c792ad4e2acb34488327d2b03f44a7b55718990d64599d62b9)
(k 8 15 0x50a16a73dcb11322c572d327669880cee0634cbf8584d40d561458999a391038e99a6b9e4593d4818e3899eaa91377da161aee389c24214e34d956549a6b9a69ec5a8a14ae262d6164ad0355851c4cd72ada651490aa4438ab548f2750d28486d425f65c97e9523a959a6f50558b51f6b93631cab8e8fb34deab5a685d9f441b8c9b156338951cce3968f29f8b52ada6d709a25552b91ee5d92f47d2b69bd6b68917221da634d330d6519ee49a074d7d8811949517e8b1629b1ac2253645ae4c7898fb1f64ae9ab92131d1534d8d71371a5c588855c92b0b984bec1b51253b4ce58f91f2cb2b19a5cc0c5cc4cfb186024b4c1cbd1749dee1a6b935d273dcbbc25c6b3))
(br 58
(br 85
(k 6 14 0x24d66cd1f4bf07953a2a7da3e8c8fa72aaa990a738dcaa110e8911d498cd4b90321ccd4dad45d9f68aa3e718809ed1547d3f21f0b9c89b0fb47e3aaf21c694486921c53a3ef50d65663e84abe4695)
(k 8 16 0xcd59c8cbb26d033bc23a41c4e3253c5dc4cef918a1143134648969859a644da5424a25097d90b2cc959668fc8c49ad44c887162cd26caf9cada2548aa6cb33c8a184bec8085f95a3ed3a9a0444c669ae8b1474b94217cbf25d3139a6e061cc539e4b121ecd2a56627c4b91259a6447dae84a26a10a7398fab1699131e4cd254225622659a4a965454b33c91f84a05f73712e5f89b19a3cbec2f966bf0a9bddf6974c88cacc33602fb42cbb5487ba6d131764dabc79508f5698971f64e6269327229eb2d349cbb0923c9134c5129b5ac3426e065d91f8593740626474aea3b4747d0b48d1518ab37db1c4c89b1365b12b6b8fa578794dcdc3dd138487d226674dd5f235091f44c57a267bc642566b5791f84c8d2e152d710617c8342895c7c4ba6d2aaf3dd311559ca5690a769e96698c25f642c284835790e6ba15a6e3))
(br 76
(br 66
(k 8 15 0x1eaa2d6ca2da5314549e9728a8b91733d314811e44d40515978d3176a1464bf1e51558820e6e73226c7246b4a628ab8cb922e541f721acad23d6f24c4cd2b2508ca2d6285ca5ca11e4bf58953555455062b7d202938a9a7f012ec59a472b5a62643cbf34cfb38d0b6b8d4d059a106aa994419812ce026bcb480c65736526244e464b481a2b690fb211e54240d2b1acb9256e34b84dc4d231672b5f89dae52b22ed74c4f513e606026b97713699010b944cd72bd94a2a6f414ec52ef24ded353172b10e36b9368a9ea9f7d87d9ae98c34919f6e331c44849aaae6174d)
(k 7 12 0x50a8c9ba5c57aac2aaec8fa027ba26d32a4538af588f725c834dc7bc04fae52825f4aa1f4830f2a72e62acd0790ca2acdb391573d988bb1773d919c617d622aa7d47ce31ac26ca2368ca5a4f2fb2862a43cbf18e5f9546d0bb2be3a45aad12950919447d97d061ea5535d425f91619448c7a995f65f842d462d509551259812e267d21ce31ac733352ec5))
(br 88
(k 7 13 0x1f6b9071c24af224b942b4c1542923a59a058a668b31726b1c62e47a89428ae8873db8c8c9c67da6d2a9712e165099c88912e9b28c930da7b628f54a8fa1c709109a6839c245b3b45d0a11242b147d12e9543a843ea1e7d871a6dca142671f6226ca8ac04e31c69f394b3429e4669a644cfb0637da573710ebb4087daed8eb5)
(br 52
(k 8 12 0x2ace34c5ca7a9f45967a8514d4b47194f3d0cb1511590a250ab9123b28a97a8ab0d726b94daa110e1475f21c0950a657d8d726d7e106a32ecaf06d30a24a29c70950b149689f35d4621e8948e06286161066b3152324cc294d328a2897d83f0a28a86140a0d7653432a25190fb0fd065c543231364ccd64cd2b4edf681a3e977190145471a3e9ec8c7a83132a9a8955a548ea621f531b489dc4d034ac969698abed3d3069b9b8a718afb44c48eb30b34ca913621d4d3dd0689869030955da0c93247136391f1ed0b48ca74547a8d342dae1963a4aa2556b5)
(k 7 12 0x2bc32a5c39495c26ca4251222e42a6cd73d4551068762a84136972491926ce313e2b2513c9567b8087dd343ed36578972aca124ce62a2ac9721c33abd12950be50a028a95644d2e24cbb4052a28cab20c9329d0d3c8d726e7d0fb1d8c95914619e267d0ce0ca2ac4d06871cc519a67db5c519697da163591d55abd12b508a855bea8c9f3f8ba9ec669233ecf3154a8fa29ab2a2a7942912b9))))))
(br 122
(br 125
(k 8 14 0x4251b23646e8e87a573d2365344c95e7ab1169516364bca3d4c3065e89c352b31e7254c9bc34a592f8d8cd57e6e9dd6e4257e12c508d53449aa67254c8d2274d8486d272930aea52c40dac59ca568d2ee43292ba9592f4f531535378486334ca38792f28e9d97b91d752b536724dc59ce52b90c7c5768e5da1a48d2f4a6365fe4215c508cb1b204b92825cb34a7a3e8d2b653e270d9cbdc26f63a3856e430f21e8ec7e762cd4795a362ba7d4f4aec74cd918b52ac5c96b1d16a4f5ee0be9320d2a4d90e6d2c495a7a9c93d9ba527d055145325592a49b36a715)
(k 8 13 0xb510e63c3c4191547d56638ab8bacc95a1e2965fd4c9b8c15fa4c6b5587297ca38a980d5422f5b5897e6293d4e6030f59c6c9c97e2054b0a59ca3a80a6c338639a48da5aed6b1318a314f79c8cd28e3058a5894abf10a3e87d448850fa9962842b34b958a5c46cda2947d4482f9f5ee58a842d889a9d1645c734a6127295b14fadac49ea42a78d86d2b7393951b7ba3566334c11deb547c9e8b58a8a9152af305098fa255627a36ca453c6c898eb0d28b0f2524a444c6cd2b51176ba568faac399296ba3690a5689a35772324e4e54eb389dce63e5fa02869062eca9b5c5dc7c56e7a10b159b8bf809372b666d4ca9a351d8fcec848c180a2a02ecd8fcae1e2ed290469af3da39554a65eaf9ac252852354e52e3e6bb341ed1a56d2611d324bafe361d43a9394351b9ea9c90bdc8daec9391b9dc04626569c92b97ca626d3))
(br 114
(br 129
(k 8 14 0x34d011371921a809251373147519404399254753659ced09b3afc4d846ced2d27f19949738d93f46d0b86b5c8c8a69b64a4ed292c5ae8e94546cc52ad2998a12ef1ae5989db5c22d9a4a9d60252c59c249935d8a21acd085669ccd75392516692b3445966a51a65b676d72bd6233466adaa71535f9464ab14369334084339ac537371558a90d454668cd4da9a6ba3a4ac2cea0e65fa6c972558a42d0d235092971d4bc8c9a62652985a5e29676cd5395f28e4567634d9a84cdc33509468cb294cd632b21a8e88bcc53b4952b35e5a4c44967757203472569dcbda622f314cd1d23b3b8c9093a4bba5e7d262296772d0d7238e9424e6b2a366ee3)
(k 7 11 0x2ac4a8a6db48d50b8c8ca1e918529cce39d9211572d43d198ea130b12f9d883938e312f60c2d0f10f9790f58846acd7f1b6b895166bf43c95a172d2d54a0e669c3c2328d1e49759854a349535d571b09b608c15592d52a3f0b66c044b59a5d92585839b36462627d2b626e7622f3150cb44cd3719235c6f7))
(br 102
(k 8 14 0x4ecb35cc559150bea72ce6f4714e4352385b5d1327a26d8a454a53fcac53c8cc4d368187f10d4dc057e11abf22651e371924aadc8d6602dce61b5b28abf0750eb0d9cc4d1f2669dc05a6f71d24242961a5c9565a9fcba84f51b1d8493311669a961a639d6165a545194848999361a14a989670d3ad1dee204b913b4ded296a541d556106811d52a5a54a6384a9e52d4cba62a234a2a5a46a1e8106748e5a45b1c25a8d63c24204599c86b28e48c85a0a56832d220e8218e56974cc358a2772d2e48d4f56214551ae4c50853486b3ca54254b196a1a27655d4eb62568dd1c34a7353a6a5c43c4dd153b3a88d62acc2a48b8d88d1d572869564db04a092d236724e430cb49cad257cff4554a94c68a9a04b12a6799c89526cb1102a35cc5602fb)
(br 90
(k 7 11 0x57cf46bcb48d94b1d22a1d49e8ef4dcc455abd1324a34e6e86b5e06e910b5293b89a36224949f57609f98c3536f7162988714f54a2248ab02a28f72c70b52cb45594b1d808bbc04f71eeadcc49ea1680c744053199a369b88d2965a9cb5c07b9cc2cbba79294e65e7b8894a4f7afc4e1afb)
(br 98
(k 7 12 0x2c496c748e90289093899ae2edee2bd0f10f52c85d26d092908d71af2d7d813702992274523602850978d75fcb5f67b89b2fc1f84fc4d0120d365d52d4e49b485ae3dd4afb86b046090f3a452895a944b8f4fa0833aa763d8ebeeaab4838d4aef3dc1c669418e34b962fb9684aa94f7256519ee14734ca5f65dcb5420c785976ef3dc9ba7691b8d1b14a909462cc60a94d72b92363bed1b09)
(k 8 13 0x575210a3859c6748ab1570b1a646ac4639d251b8df70908b778e360c045f9c64e55634d2d20638cab96a36ef84854ce311737819ee6d7488504ad561225709428c27d1c63aa7a51c749475d12aaacf4b1849b47486252a5fc247a2c4cb1d13221d370e33b48d4f84cb5417dc5454843aae0227251aa4c1262908750da8b3069ea38871fe5b0b25a4c48543b8df625c46e02bf0caaa672d325a4be62b893144e721fca980bedef0d)))))))
(br 142
(br 120
(k 8 12 0x3691f24c4d9265f3a8245f61b5d2938aab405f49a6cb927ea74c8911678aa6c1ae7a90ae4ea1b474b04a746b943a9564c515226764c47b48c89454c15c8c70ea6d0ea89226368aacec997ecc43a9574989996c542ee769eb05360ef1f2249e8871523ec157a5433913254f64fc2c9129315a8a9127511a60912694d893106c12721acea34a255eb50ee5e4a19fd32719138b95638c778a37d8e9898bf2548998a02691f6718e60df4d5197e779d820d12ab112fb0ee74b8c71a2f135793b2523fa2ed316a9b0f62447f7497eab0ab448fe8ba8e3ea5)
(br 126
(k 7 12 0xacad4d335d0f0664ed26418f689bec5aa1e276a344df649b1caa9a628c8ab4d3f1012bd1f7d895455a74d1f89b2262e242329b436a25154cae4226829d95545457a273f47da64e446aaa9588d8f93b9696b4d4c5f61f689abe46e309fc84bf969794fce9a0a2a4fc57bec1d55f2b40eaa2570301fa568f2d43e62929551734b4b425a894e5314a99a5ad344a96a96a033f20695a7ea5c8e3eab)
(k 8 13 0xa52522951246582b50d728f418691b92a5691a1e4e42d8f69fb4d0f48e3e4a449aac8138c47c8d6692a7191f51cfc8fc8e32e512d5f9216291217e5acb54a146a50f71917255afd0f848a52c20958ad0c4ccf682ab22b0f10655975564db19119719411ad2d559472372bbc87a462fe522a49da951555ba490a7259d1551cef99a1230515939631072b22655a4e425212aa8c9565a94b33b2d3d5e3944552372a6484901a3a4f4d14a1a60228f4372aae5a055cb6a695b044a94b96a4e748a32d6734d213234c63e43c9322639495499a67198f8513380893146a52b6126289ca4ca524ea7d052d7296b4d26687cc4aa8a7d052d3a5ca28c96a54b984c5676fb)))
(br 148
(br 114
(k 8 14 0x334789067d9aea915e29c8560a4c9b2d42bda64d87b5a99a26c7d33556911ae4eeb22ac1b69ea35c8f13ecf740c4fd5b3b28d221b48fab61234cab66a04a691f27f036989348d157dac43a5c67da3e3ec7747c3e9157d9e269ced5e3bc4186596b05ae1f4a340480a0c36b4c455c6519a641bed720ea9b0c13be3295a0cd347d9a991823ec81c8c2a65e74b05ae2bb3f12d4d956c118a8fc8d9a4bc8fc8d3f84a341b5361029b38d1a4254329de23c4809a450d4e719df032bd5611f4ad4f036985894c84936e308b5cb4c26877588fea37d9013c44385d1f6873aabc21dc72d3a4b3859669aea1c0d06a5)
(k 8 15 0x1622c5c67d0aa2c5c6a51a6808a51750a56bd7606e95ac94305039085ac0e4a2da52cb6022950f38c4d8e352a460ef5295e7afb849195b4aca128d23e89a025fa9456a122629b2bc850da84ab50f12744cda913acf5e2c52a235c8114ea0a95232252b81a7287887bbc15b758ca43039e85fc952d0a387bbe1226c4994652afe02cd17e1b4819d56a2bb03276fb52817d231948d0f276fb206b55689129a754ec8b9df5543d2366856cb53115aaabbc4ad42556763de5afb8487dc2436c4d3143c3de6293a129695e7792d286a124e0ed06932be26ad78c549f94a35dd214f712ed394b456c4c2c93181899122ad2d632a0cadee2da406272f0a5ad95ba5c9c6b84ca626d56869ab48986590abc89a4f2d52d95f70d))
(br 82
(br 166
(k 7 10 0x14f40c939ee77d045c8ab2e5de7bc847d8cd20715559157193b27b032be42e90a3ba53181860d9432a2693abdf70d22a0e571c0da65f8ab0ef90a4697b94a3a769e9df157dc24266e55589dc8472c7df7010fb90a124244867689bee2a44c98a2626e72aca847193989abe1a38cbc839aac549cb165af1)
(k 8 14 0x19b5519a8d9c612b46e1ee580cf44ee12809c60a766c0d0155c947b8ef1427db1cab1f6e38491347de32d20248d257494b22f2d7b8d3093e0672af27297a8f2d7d834e4e89cfd394c43edcb2d78c3424709485ca3a64a4ec62c265ab127a1d5de7b8e527a40d9a71c95d222493b95e243d251177285abbe4b694fc449e2334a92e4f143927225564ccb6023bc66a5a9ebec5793b98a26f18a86991f89bc46bbecf73a4a1137031a6788d7819f67194b3dca13a496bc46ba6303caa1c147134c5e2509130fe89cb5f681a644ae621a68328e266bc5c7da0698aae1b41))
(br 88
(k 8 11 0x1091d32518f2d1424867e92b94919a64c5f63ec3bc8d316388d27292a62d30d34abece55c857a62d3262fb23e27c9cdc55f2371bf41c65ca5b232062fab924df7157285aa26023eccd21e98a6c3b9f6c71134d85aa252357b8dfb4124a10b017d84b5f7155698a2bd6a1ae2bdf62657269c842db3b4b5f674c547d8955cc048fa022348fc8df70972931335094048f8933ee26c709510e57c8d4247d13698af215f626c9cabd6ae310a698951acfb72ae5fb4d)
(br 76
(k 8 13 0x968cd2e43eeab211af2d918489733d0fb9e99b213c582e511626c83729651ca7dd659a25afb6b92d3ec919e36589885316630d21a436265b4869a4cd1364ad9a27295d962696d6d1215ecd10e4bd5f139185d27f3b08b2d40e62fd1f63eeb63f66238e4e4a8e315b0d4b572778b92a67198efd25b0d8994f44c1a4af3793663becb1bbd9b15079142fb1e2aa98aad86923668b90988daabaa866c8c63a251a751225a4f190a5a8092724f314b4ac9ae9897321aaa14519554b498912aba98cd48d8e48dc62428910a8327d1f25b015ca549c9132858e4c61a71b15fa4fc7dcb434e7a958ab1c641bed821c65cabd2d91c84ab8fb6b8853ed730d1721a65b017295b10aa71f612ae30befb46676af21a3dcef12157a5afb728857eae4869e25953b34d573c5fb130d3748a9abd3b7da5a8cb362b4d)
(k 6 12 0x3f52312d788912044db8c2b50ec77e94d2733f0ea628da5aa1c918f13da44c186c4c40dca495d240503868731edfad724ab92ce48d5646492aadca46c3ee9a7b809014853d495facd)))))))
(br 126
(br 85
(br 131
(k 7 10 0xa0ced1f28431e3e479432d16a49a1c234a9658d22773550b344691e1a52a45a2a72ae4aa8932aea9cd64e3a67654c5b50249ceceba08146432312aabcb49caf3413a474d563a22c9f07d9aa4a9d0762ecbe339d235a543983b5db96b2af)
(k 8 17 0x5042fb8c66bec659554fe02928bf23a47d2ba6a82891d3154d4eb13c5c6699611a8fb344c8719ed158e899b2c4ac0c7324cb598a129b27e3362a8485f23e46af24680a3eeba388f48ccb454bf9399c335c638ccb80a2a2b35b197234d64a504a695f3b22a2fb3447c26561d4a3a2b3b424b0a468ac9df616a9b0da2fbed2538cbf0573525a0bead27c75a3b2e621cd2315e548935da5440e47252ea57ad43da47358fa1c65896a55238fa4a21d7e48c7d9ce3a0da2fb2d15669d6c712a23f23246eb639a622d7232c98a3e4993250cd43d88b91c9434e5715669ca4449899a439ec8fa0274bad6aa7))
(br 92
(k 7 13 0x510d687087918a709b98a2a873cc3c4553e1c6952568ea2a3949da6944535ee1472d63a649b3788b1326f4689d3949b21425a6d72a2a4e88b4a90a6f18e4aa350efb18e27501254de43c229644ab1226a9598aec5343afc0fc998389925a4069b073dc4554683c5cde1e428cf22892cbb4b453a343e92d98a5451cb235b950ed3)
(br 99
(k 7 12 0x11522a5aa469f0795aa4c254f69a91d9192611f2329a3d93efb39c2432d1a519f6196a3378a12d53e19c89d2d26cd126628e3226ada3e9323d012e60fe96a75a91347e462026f5fbac44dd6152cd44d6a4951314671a84b532e462b7098794d1b51132c51b34b6a8313455f622296a57130da49c257e87)
(k 8 13 0x75a8457bec45d262eceb43afc518fb0fb50abcbe44c4fabc44d6a69a8cee1e44aa46a10f65196d49ad48d0ee8ba0e2250e2fb4d963950f3ed3651d1721c3ed7662c245a8277dabceb107759474d9268bafd1f5315e21caf7d9478793e48c918ee8d0af9ca12a15d889997591464d9968bce48995e75ba465a3a7588f5791521c774dd4d6a1ec5da1c32cee83abda644c9b40caf4248e932931764553675a0289a12875fa7414d6584fb4d5f473384b4b5b3a8c3349fb3b4caf43c4fc8cee2bc4b5464b4a68eab5579bc5681d58a6f0e29f57bec9f899518f649b4e0e5cc334eb230993dc3c335262fb4d4e1bc29aa362bec66c3c2aaa732d9a62c8c44d46578af4c50765851b14754d50766b4d0ee3))))
(br 114
(br 85
(k 7 11 0x454e307b2571566a12a723c58e5a2e422eb969d3512505034452d23e7f0128652d5e81844486d791926ef3a4a391566a4e454a692b63ceca3cb5273493f455261cc8712b6b90123c9d5efb05f2d6762db2118f013a5ae2426d4b480a424b64a695c8af28496c059a23c2f9211fd72fb3a63b07)
(br 125
(k 8 13 0x1031396a1c47e26c7172af35caca6b272822bd3b4e91e11350ce58e5349d93b96d05731515e05b596288726456a8c9b6695915ad711643b3445a958e4045193f3b10e9a94110a439969aaf08b379464d93e17937d65354c94b2d5cc84ae9751aeaf9a8579c68725ed749c22cdac7a6c244c9271c7212d6e641cc78f89c8fc35d7263a665a5f43787ba3d345796d2e547079dc7444cee6386f4f4ad2948d48d0e2d4f7146c735caf4f51d9d91518ea50f7899ae9398eb956493c765b29)
(k 8 14 0xc511e89bdc4a5ee24d2980a0e8e86bc0c2bcdb3f17635cdf0716d8e896ce4a9809d2a5a090110189a8c2055e9327e8d91e9b14e2054647a9494c7696b516a7491315f077187741c8f8a188bbd4681c8c5d54a4449b7788aa9e06454a7a128ea52ef0cd44c05470f1768a8bb8e8e34ad7b12ab50a21ace347d26a78197913f45d46e34ac9327cc513f379271f10e5c8cd44a9c25471a4c8727cab93e7ba6b5c47d9a6b89ca755e968d71471f5cc1e02d3)))
(br 116
(k 8 12 0x1a4579ed5b207231ee4e4438bb5d534da44cc48da068789d46c9338ed24ed299caa2a51f64293915f254a4eb5a8fb234ad43e12c517e4e8c511aeb849571d0da2bda651a32879530fa8511b5f9966d5284a542bb569562ac4fbed0f119578d365a22bb222578d781947658bb0a4a6c6526bf06f899077587d6b9232ae1287a853a46c1d54b4d018d76526d2468da521f6af55a267d0a598a7a21c3a8afa8a327d2951149e9a32ca12bc9394a756b15)
(br 132
(k 8 12 0x1ee6d12a234c775917126bf17e2874d4ed8efb34d4b1d09d8c92f898b9252a129abf7b84bd354ec65de5d45f9b51d2bc5d836ca55aa308b5693a59d9688b1df71514e8789f24a89699292341b54ed3465ee32ca301947546d34f61b62b19779561c69b0bdd35aeaf0eea308e9bd16c71015798e51a1c5c9239aa2a56aadf6cd0a1878a58092d2b44d92d6394e8d1462150f0f08794afdd624ca324e439ae730af52a469fb8c529425f9015192d4453ec77d9eec5)
(k 8 12 0x622fe4246436c855b1d1f646e3a29aeb3ed5243cb694afb96b144a5d6468af103a0a942abbe4a21d2924f3f15757a4e283076bb8c8d953c089cb8cc0d4e6aa09392d22ad127d94bac1449ca24a99d843a24a9c6c9ca0652a5968ab2324a65ae3222948549748cc46baeb3ee3ab51c63ad4e3bce35199624ca327694a7a1f49b96bacaca7e2d325a095b2732996b8d6a11ae3103518a54454eeb879555d52513e7b11a96a3b3f1469cc1da621c9d0ca6567e2249fa1e832d47490a6643a72a3844cb58f4d7d8a0a6ca713996b8cfb0d73d832a4dd683d5483c9556cd)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [104] [130, 106, 94] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e2
        · exact e3
        · exact e4) h3 h15
