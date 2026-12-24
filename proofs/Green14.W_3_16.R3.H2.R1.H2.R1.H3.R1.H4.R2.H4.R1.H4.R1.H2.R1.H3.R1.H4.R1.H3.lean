import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H3`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 8 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn; left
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
        exfalso; apply hn; left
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
      exfalso; apply hn; left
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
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
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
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
      let p := Nat.land (Nat.shiftRight code 1) 511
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
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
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
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 e 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2



set_option maxHeartbeats 0 in
theorem closed106 : ClosedState 107 238 ((Nat.lor (Nat.shiftLeft 1 106) (Nat.shiftLeft 1 144)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 131) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 102)) (Nat.shiftLeft 1 138))) :=
(br 117
(br 110
(k 1 0 0x0)
(br 107
(br 148
(k 6 12 0x2cd37286254ad89ba9e37d2724646ca482bca11662224a82649550c0e24e9416740a72445d9590da12a4e8a10952c55d314196a195d6352b)
(br 103
(k 7 15 0x29c246a784592309d29c87aba04198a40a822ba5051d1794b53704e8584a751cc51621471bca485754729cd18a3a8218abca8626c093564c556c5da561650b75253728e56cb4a2e0a3a8626caf2f245c2924e96e2ec628a7a729883144e9430d2a49270b74e525)
(br 163
(k 8 24 0x12326e56ca998e2cc4593f2f60b327eaf8952ec7f12326e56cbd9531663889d24a46c0742ec4c44fcbb48c8d8b212a248792dc2bc5d92550c9789301fd232aaaf94325e16e8d85b8aa5892b050a6250c4e8790b493a22c589410f265898a72495270ad3240c72044a82d2bc5b8ab15a2ba48c8d9310df53456a7224646c568c22ee31c7111b24e0de5644fcbb4ac13a5d8b7146b48ab27216132aa498149459056896a56535492c4504a68df22e12215a3ea4a1be5055927212b56445d231064e5371e42bc49c9d1312b491849a6e25445ca31312ac4b453cad4ac4dcb1324c5)
(k 7 16 0x5b85b83ea9216e9ba2e50c126928b74bc16429c46d591920b29c8164810e432428c591592b4164a122d3708b25a26e4e9411be534791370c92b5550c912a2d212a6492d244b082c9812b5251252729881e49309d9be60cc3853a1e5b9431565244e44ec3e8ad324a4a4a0b74951b0a10bb0b728c41953494192a4a628bab662837863cbb3423249895914e6289f1669581f45192d4ac5683e8951322cc4f91b22e4d87f24e50c0da2b4c54dcb1))))
(br 137
(br 104
(br 115
(k 7 14 0x518cb2a449828e5593a938a38934a42749b14150cb30fe12915957c48c9b11f5ec4cd4912949c4c93a1462be4e94e5e855893926638918532b22acaf92b1374a4a191b09ea5248d3912945c24c5589e8a11223a86391a2745955f0ca9525249c846b121392ad596342844889d1454a4bd51c594a089e94113d1e54743cc5)
(br 111
(k 6 18 0x4b4bb2724cc4e45da46272538638831361925189c95e25a2bcbb42c2bc2ec6493345c5390e2462bca495b2665ac9b95d139534af95316623e5d92617648c64a8218e958968bd24621649a3a0a14f49f)
(br 145
(k 6 15 0x51450c9e89eb0e5949495e49c4f4574b28b2a7a5485e91a49c2bcc516b4a4a743c2bc50d3f31c96850c50d3f2d66391917a5fcaf94f5349b917)
(k 8 20 0xa905cc8fa8e9489e9525ec8c92727c6285e8c0a8631407f27d1d09f63c8f96516b0bb27d4557c6449e89f54c9294e3024a42862f51d2ec14ea2a3e0af514c52ac1765389c8bb23e03da9a29a51a7229a1752d2bc998628a697653c534285392bd650b5a5a29a51c4e51d2bc8745c2d65396506951cd083b9924a53d14d23a4f429aa3857ac63248e8f61423f97f096a3e439434fc146a38ab49c1734e41a41a4af1929ea8e5249682ad471171262bcc98fecf8a3b1e1475942caa395e5249698f1bc595330ab50c272a397525a50d7705349c51d671430bb2ca5e43aafe324a3939139474a482bda1050aca3492d2920911d4c94f53f00fcccafe5aca1a9a31ec88a6aba49d6f1392c24a4a48b185954b1654fd610bb69d2d1492b2156a3aea2feae85ad3d50d1f31d0b))))
(br 101
(br 115
(k 8 16 0x5e85ac795042f42dc5485497a5385387e0a757c9384a95f2a4a19620bd2c44e8b32654705111a0a957d3d444166538539412725ea3a13214e5e95f03c93e2742a50f2729eaca24e12748d3d5bc222588a70b321c931470b314e5e84889f256588afa2213a8e88c95f24d3307f02f57957ca713225a50ca093724e5884455f68c28e53b2a28eb78968a193aa7823ca096e4985e8a19622cc96a6694831848abe21c26c538b14a4244a9045a52918488a90962cc5949b14e0de959392f4c5)
(k 8 23 0x11f27a25649c27a5ba9e25649c9310e52449d1f4a49f85d4988d389496e28493a9a2b4a1819d5352714d24e62a9e5e4a094b27217a2dd432ba0c92f2ba95d29aafa7a14eb096743d2313d31c9b8508504aeaea53c54829d7565c49d3909f5353d1831262ccc513d1dc2be21d8d1624a415aaa843a4a8f85055512a494b70874fc21caf094aaa494c70a113e2b4bd1b307d07f53c548a7306af92527e31c49863a862825ba7a88850c4a4a731e6dc4c8a295e2729f822d4f534b385353d282574c493124e4fa1e4dc4f4a198e91a8e30a16eaa88fa22116314ae849c4aaaa2b45754912749450c2bc9f152494458d34f51151c28a5e49c9432628796718e919375ac03794d2cea3a861434f45d96e5ec63c48cc089329c338a396e6e40fea3ae6af816ea394e13e2dc8d87726eaaa528784393d31c99a3a2aa09390e27ca789396eaaa8e2ec92828e91a869e85895e57d53))
(br 98
(br 146
(k 1 0 0x0)
(br 115
(k 8 16 0x29caa92b1164cc15524575143162b889ea565754117543c50c9e97f28231a4f42aca09712b2baa9e13a50c998a1a925655d1791525256551c1564f4408752842f42f4af14e60c9114f0a79425e9334a42ac5e89e9334a4792829c8a385e8488539592f55d2829c85ea522a42820f2418bca1e5e8b18a74a57548c53ca092312255517147045a8e28a106245472f422c9d2a44f5410af8834f4a792d2aa5148ba925645951913d1560b424429cab23423451c9113614e47cb89425e95910e9c8a398d0bd204ae94315257c29cae94154cb78a3a3e87828a9b93d58c4f53948d6b0a709e94e34cc78b715614e5e92b15d13d2ac5390f22c29d3351d1b)
(br 111
(k 7 19 0xa494d2ba8b85e51727aa988ba7e9c95f2b21462bc8b9920914e4549490b73248caaa12a232245170ce5d85949105b95e24eb991723e14b19cc714f2f4122b89892553912d1314e559045a72418ac840a724f549093173262aa8792a429a6548b1492aaac89c98e2042bc9193f2a4590a30931025b99225a22e57976858136b2af21c4d493325a5244993d5044b52b)
(br 135
(k 7 14 0x17f4f428e5748b2dd731562e6ce96f06496b0d6294988baaba5b96728211e4c52704795e16e5e969145164288ab29d6506713714d11f4f4b9a8e27a16628c459265389ca5653caf17623c30215d08d29c935cc529162cc1454f41955d29e2bc8b14f27a37aca06a294a114f28e2cc57d3d2aa1164897a5b82ba504a6a7a4ac930a72f45e4a10a72d653c4f55d03fa8ea695e9185995f18128a2f45287d15e47d4f2ad29)
(br 99
(k 7 19 0x16b47c948a182bc575ac1ac5c46751c47c5f18f23c50cab29a27a3794e11f4e57f1475bc07e9e9165dc4b56708b49c262bf93d2de9982e25396350ca688f08f2dcbf89ea729f82bca6ae61762a6aa936127524ad14b14d0f2968851428c8575551552325cd4d09b2f451d1f4e517)
(k 8 20 0x51c2ce23ea38bd126599530b367c4585989e2d6c7859abe29e558339761a72cca395e538afa6616604f29c5994d0c6a79791675749983a9164782a4a708f49d3f17f1491421225e822cbd5154f2dc2f419d1f0bb2dc5253f16b0b5a9e5b894aeaaa88c84296e9689f90e0ab0912965b89e5bcaf92d0b725a16e5e8be27e43a9a2ba5544fd2d1422ca2849696e3784884196616e5d8ab0b616e5091e0ab534534232a6a9e2e2a9864a8a36e2e2a7b1e47c29ea28ab12aa3a72146146274a6936614b98ad8ca2352918933a2dd3f11916b5952d14d28a06b2dc2faa628add8b5b4e11611954c811523d853d5323e0f85b94f6ac554a69c13562cc6705f23c5e4b988d65415a194792624646492d28d752bd17))))))
(br 89
(br 115
(k 6 15 0x8313e2563c9a626420ca90692dc2a5531334748b9192740b75d49d2866248fa5228e2dc34d39087a8e34847a6647c2dd2916b2648c94e25a4645b845a1e21e5e89487910a26c8c93e4acb1)
(br 133
(k 8 19 0x17a2ec6480fc5e87f0de57c8e8af29ca10672dc176538538ce14e3787f1362dc49c51d391922ed4f254055a3e2654723a5385797a3244d8b74c423e3383f26650d3f06115e568538254a71428f90e16e0e29893f11f1a64a91e4640569465799323a698578bb06515e8f857ad61dc2f8b58fe4fc670671764382b44395e5e8569925fc47833896a3a3245689fa3228e5549699f5245e4a497a5ba2e13d51cdf82aa5345a53d06f6043e8fea3afe59c4e45ad655bc29c8f08baca52527045c8c89515a52d993063383291e2962acc394e14ea189e88f34c1bc4f47f13322c0a145c7f18461c932dc29c284b12653f0cc8d345c558568b126419c968bb29c29d3d47cc7)
(k 8 18 0x2ec538bd07f15249d2943c4a4ab0bb45c45cc716503788e94e4950f3362a6c194d2d657d3d282252285472664b48b9492dc02dc95116aea9251c3b82c5491f5452f224e2be1429395d4a49f806727ca11fc4994111e17a53a3e13e45cbb05d31d550a147428a8b82c47d027c4d962a2a2e8f8931520fe2dc8b0a92744b5331765684fcd309d1522dd4712614a6385b99222e5da4a17747c2ec2be5d8ab15f2f463a3e04f94e8f94124a22cd327ea38a796e9e89e8a137d11)))
(k 8 17 0x8b12a15626627c9d34c28c4e93622e5785789e9361364e89e91608b26ea3850a7a13e8b857d594a44f5232a447d3929c09f116b594e1368d84da861365592709d284b117908e95204289e2454f0fe0d64f90f51ca711d14e4781d4a724c4d822c504a74f4969620bd0c09529e9392322c4a70b11bc4989e93a5084e88b067d47246514a59395e42f54f29c61c9b09d505292dc2de9983f89e9292dc548a3a4e464b10a195623c548939628f81f49326cc7)))))
(br 133
(br 104
(br 143
(br 83
(k 7 16 0x492ec6f8cf12d14711a4b4548911194e49331c2ec6395a21e30210eb393f2ec6f98314a33c2ce968c08ce464c709eaea1be9691b12425a64cc724c7308725261caf89d13545c8782799e24c8d8a915a5186787727e31caf03494650c499350936a49c97a11a2f45489d085126338ab13f13a57c21d3d25226a5e8ab43c0aa8c8bd4e4b3)
(br 74
(k 7 17 0x9a97a578338a51562bc4c4bb33ca328e21c60cc99be31c26c5e8bb11733c2f86b0a6146b385191e0ee14657a1e51c23c8712615e27acc98eb182b42593513625a558a90ab294c70a58ab31c930ad45c8d89d13d58c31caf21eb981fc5d83a8912b24d98e18c5190f0c71764fc4d8632bc176ae89f90e43ccf07d23c0632bc771462ec6f88f5dd43)
(br 164
(k 7 16 0x27a27a59865459a7a27abe98e2f42fa2749495e8b88d93d33c6445d848af65f45ed4715a3252d13119e32a9e8c72eab282d66395f58c398932862aabb8b315518e5797523615a4a464a5a27aa3aba29666cc989e95650cdf)
(k 8 17 0x13b05d4331991cc3d95d122638df5cc4993f2c628c14311cbd95e59c939170aa89b5dc5296715649ca38529661668b85d91ec889495912d28e19c51d5912755473091152b18264bb0c4176c895568c554ac8ea0735644c9892b4234568a511cc71c411e9e857828e9a95e2ac5d847a7ac88e20e226a1e12f0aeaaa1555dc5f49a89914a63b22a190f1c45199e0565472bd550c94b431c5542bc9b25a33c2ce43d6301b9366392708c630af18e358628e61beb985590f2cc33c57946c18a18710c709ca861d8ad26c31c732e60ba498a310f0a39464e49f9732bc638be4881d49695e2346f86f92618e18e598fe14631c8f21e06b2bccf1942ac2bca316628e8789a99e4a424c7d2f55b))))
(br 152
(br 83
(br 179
(k 7 17 0x2b8284c325a2f44b4570e433c4f50f2924b52309914d23a4b52323225a0df4b47331e53cb2863a92ac8bd2ac31c4b5231231a48b9a114f246c789193210f5657d0855ac5e86393d29a25a8b8bd1bea382a0855d44590e27a474a692d2925fc9f8aaab2186b58aa92d27a2f48e99e27a5fd270bb37c37c9f98e24e43cb28bd2924b52312c1325ea6a17a31c93)
(k 8 19 0x7f17f45c4e52713d43c9a88b95e2b25ac4e50f26a46c30e2091d21e4e45989324e9f9a7056a7e52c8e98e096abe52cc716518ea68afaf643c2bcbd51c4fc9c9be1492f64654d25a4742ad3545c5d461d2717a18e3596b08f2d61bd17063a324a83796b33c57d1b0bd43c2cca317337c7356c91863c2a48b16911cac8508e68792d07331cb19491a751c4f4c495918a5253914708b48c2a9872ea4b49f9bea188c955087aca4d53d0cf63c368ad0cf574a68b99be04c93a26d7311929ab286d14d2b5170ce8ad534ae9b926a6a45946927a664bc856a32c0824837952254ce95d15a52c34a920a690a5546913252c4d9352f54f))
(k 7 16 0x3ba7eb39491be51c524679354bc28e57a1e2764bc8794915c2b420c5189518a2924b4bb33c4e52712737c284a493921c2ed0f15e09d4d51723c0a19563991d2722b49198e122a78a30390d25e8b38c71672f4bb12f0beaaa474968a78ba5249c97345c45d872465785d89137c9b09d2ca53c156ad8cca2e0caa398e292278cca4e0a498e4749ea7e49ca1b8a22e49c51caf43c274439492f4b3))
(k 7 12 0x5241424e4c717f2b65556715b2cc8f0bb03da86568b326c30c9c896976418438bb99e26c50cc71432ccaf057aaa2aaa792d2c62925d85295a538a9897ab615aa782954f2b61f54d05394a17659a5a0419862cd5515a26a5dace8b852c9e94e09d25e4e55515a4f4af12f27a2cca11434ed0f)))
(br 143
(br 111
(k 6 15 0xc19712725787b0b11cc13ca194e22e6494718e2965d89313d15215e9c94312d1cd730a91925cd9314f12a0f23b8591922a4a3)
(br 139
(k 7 15 0x1191713246749d02c539654c395b13934235264947554549650c2a72c48d494529294aba1221f4a38a49025e8b093912912251c6493a192ce83b8a30ad95e1b4c91912aa9c929574638ae9292324e4cf19114f464388479920b33255b17a4a48d4d4356234811925c45c5552b42aaa58c4a8a51c15e649474d4a484d9734a43025151926a4fca38915952d)
(br 83
(k 8 17 0x4a4674b295914a51c9d1191522f58d1390af2a48c9295142a48c8465754d4a4a7a27e5684f529058926294409710a14a5391394d44d4b898925254898ab20bb1556053d2b24e54713532a624acaceae89e8b109e92a2aa63a526644084c41f4639229e8ad17a2ca4095b4e4c489e965252549590a9102634ba96546443c5cd2932227e438aa93d33c18e9eb5e10f4c4bd4d414624c951662f4564c7091262d39474b56b07714513a8796318131c20c1364a8b31645557f14558498ab21425e881129031c911261e9310e62f456a7a26a4a54509f95aac95228a4c58903ea1e21e4e95f0ea1b4c688d0834b421cad46587)
(k 7 16 0x4d89485f0ea4684d0a927451c254972b6878418a31a92cc69b0e14693851c38a1e0afa7a58498a724646492a0ce8ee5792756c4f549094a1eaa85e825cbd2442bcb10492521643898e2924d48109e931204a489b2ce2ac1dcb33255d1f42329e93f11e49c2bc2bc25c4d98e2049a8c9574097125a910e31c15daf2cc7d5ac1dc23c3b92e6792d))))
(k 8 20 0x2dc67823ccf5342549ca7aa785787709e94d53ccf0cf5bc2dd6750c23c25d2f57c2929c94e09da7214e9699e58c5d8ad04e45baaa6785795a2ed434fc14e56cad1764bcc716614e023ca50ee4bd49534534a1021563176654cc9492dea6aca4ec1736854d276dea9e2cad683eb1a27e3129c82849ca62a693b51431a29a9c95e4ed350b1aca2c4b882c5550812b4a71769689f86982c91a9c834caf2b42b4a90a72ec534b12cd17011ec89a33061463b8a153c830b702f9662949da9e5ad5b0b308f13c950af29e4ed43050b0661811e0fa2490223421cad146578514a693d204d49950af11a6041e98f4c43089e93a1f48504d14a604204528b7312a289d27e63caa9422e6284b129d0f)))
(br 136
(br 101
(br 149
(k 8 23 0x15e548b12ba1225e97933c12253a3e5086d09c9423e8bb09d0a95745e92aaa93309d0c3aaa5e495127187155574c697951c23d3328464a3a02c44e8e72a425c9b53c53aaa644c68c3266136bc8d31555d4c288d4a427e51cc689d2b650a5a08fa522f28785047939d630aea529d8998e71869c8575291a42763e93327e30ca399214e18629d29266504a90c94753d0c39334fca395d29e4bc2a51f24e12a574a08c355417933c9d2ba14e9e8aa8fa4cca7942a4818d49c58a8e4f5550a713327d1f0b1a7a87893a3a14e2c4c70a74b4ad07390e10ea393d0c74ec1432bc2a5271432ec9d2f24b49e99e32525)
(br 143
(k 8 18 0x5841a64f95a5381c5551f49a84bc538948fa2ba4e8acafa2b464aaa4a85389f504998ae8b5a9e1e46994107d0b1aea4cca107d13e2542c4a7a8a28a1f4934a429c438d20948faa79411e456abe0b08fa2bea785047d5ac9993e21e4a99215d1923e9431a60d317a3e92e122b384a95e31ca0a761332549a99e14e27c6793b2a53d053942063922538d4a6625450d814f4568388a393904683f88d1e49f1bd4a430e4f8910c62045e872afa7a3e8539415641bc3e94f2bab0af21295144bd4f2ca19e30e93856a8e53827c4d8fa29c548d34f419527c7d50499a9210e04b9a69d88707d2cc1273253b2b45d89b27c6382cc4d8a197613e604ad1e57914e04f8a14f49114e514a90bb33d25)
(k 7 20 0x29ca78548510c651c438939925e52509d176978a396224e15204a93a54a1e4b5252f22aaac87927267832456a4aa485da4631a94853a3614124a30c632e233c2486905ba4a30da90633245e8bca465249c8bca522528d93b26631d3d)))
(k 8 19 0xf28f9252542524a97b28612a4ea5643c255172ec22e5d92b2a42dc418388fa2c4459561234f48f14f28428c2a49d16e22c5285493f0a628c5b88f2544089c92359c2529194216e558a39625389e94328e53c478a114e57858c49d2b2c4494106a793311e4aa8628c3b8958af13a5384d8a314e4a51f0491426348e89d0f2528b194315e24e459561351be0d29292a12a3b9172eccf05b94e6985744a53d09537d1f23a23e4d85d89b23e4a4478a90a92c424e588af2852b11f1522351731c2924e49492729e2be4a44ea6651c57cd312924c0fc4794e9582c4790ae962ac89d2522fe699252720a92ec929292724989c84395253a3e24a2c41e4a943c23e5d8a745c29e494bf943126879292dcb3))
(br 141
(k 8 24 0x2a53d10626a51c3c96531427a1661262acaf1ce5e55d1f44f8cf14209ea526281c44098a13a39c5e89f2a5350ab2ccac94e28ea789947c618b725604999e54c9b8c31329a80fa53879315171353244d54d0c528445cb311f505250a92f25a46492b27a534ad07389aabe27aa989ea9a53c5898a2845692f46451ca19592be5349d8a1a464bc39d310a90bd29c8c94d314096a199e14e6195b26e11930a67a3e27aa094f0cf4ac4f42aa58d3d51c5652b26a2dd290aab164c41524f4cf232c089f1ce27a618c0a820ca8fa4a27a8e99618a23a32ca09532769e892862a7aa18a396622e9b94f14156c32c5099e0cf1dc5bc9a94e20c59848d5d2aa53cada7a9889d8a999e3151912f4ac29c152314ac89f2324e87d0e72341acc919613e29c29c9d2cc5549c97a4f53547c51ca99592b657c1fc5e85dcb1a3e628b1a6a28e9eaaa475293450f)
(br 135
(br 104
(br 103
(k 8 20 0x2bc298632a60adab24d49ca62314928990f24a48304c53520c5f15b13d4dd190584b185daba3b84e9464f5350a3176948314a305f64c9c98313550cbd47c2bc1221ce31877232264af1162944685798a232618a950c6b048c832ba9d891b1e4947391f4ac0438a32bc3b91f12a9a8ab18a4e8618a9156468a10da0bc932989532824f49597a2562ca9ea46039314e70c791f5d5290c08554c51d29c11d13d48cae8911230ee2e8de5785793a15e1ec6311917615e8e8d20c62ce4ad230fe20c9391914e4f84e8af23a4c85184893a4689a92723e28e6241bd3126e47c47c9e9314d4a30fe20c51c2349714e4fc29c3487322c5d88f93d275432f4594aa84ea6a26aa381a5312729e8c693d494595191474742a52930ccb)
(br 98
(k 8 21 0x12e9e89ba3226a1434d4ab2d616625255a8e8f811e9a8bba525592309d91723cbb16c4d44e93d2144ec4a48f30c4a45acab047a8ac4942059a3e558c30a148c8b94e26247c47d292f42949584d55d4948c81743895d4949e87927624a4886492947c8c93a27ac086a4bc9526248c8c94c445c4a894895a5e48c8b8ab2759d28a33a2469e855a3e6348c8fa0b2b1a4a535134256a2848a4a4f49795a2460874a51f2625e95e13927a51c830a91c42345e89d29ce7)
(k 8 22 0xaf9272862a455819653a8e59817a9a93915239c2f45e54351c23aa39170a938e9a9661524e5b50b1a8e48d6529c0a218cc909905689117a8e93530c17a61a7a5385e9ce4bc61d3b32c29c49c6f192bfa6215e5945593d56c2a49a99511a17a8ba6e0af1394d49e8e729d250691b92a4515a11925049d9274ac2a432cad8549352741fc310c927e9e8a38862be152ad95d14750c2a4475434f44f4ba9452ca5644c89d4d4af4c4514790cb0ab1694f53522e9297614e2ac4bc9d9762b41f4c316b45d190b328251c1ec5e82745e8ee23cab0ab13e5985594715e4f4a713939c166578d605793a5184e96629c4f54332c21c518518488a393e4e8af27e9d84b9432ac4fc51d4313a599769aa3e1590bb0cb0a32acbd55457d450af2cd1f0ab67458c5db2630ac489cafe2d69b91d27a056d47554ce9792ca5e95d26a26a9b91d0d0a3e9eaea4bd29)))
(br 101
(br 142
(k 3 4 0x29c9e850ca95e451ccf)
(br 115
(k 7 11 0x9d2ec29c950bc9761c53d23213d29ca90a911a29c1bc53ca90fa29cbd16e628a092614e13aa192726424e50cbd04889d29cc533c2a45844a8a72f26785383f93253c2756115d1321bc5951c5a47d25616958450ca28a95e53d083464b1)
(k 8 19 0x1370a285529d6f33c0d5a9e5cca594d57cb719e286c09374f417629a628a70b315e30c99272a3827a52d4d51cb59650c518c4cb061311dc4e4911a94f44c91933d250274952ba6787d1022cc4649f1190c55746517a0cf2ba1f5633323253d0bd13d57d4f47c33c4c8c30468630c9534c51320ee678b2858c69634bc87d2ba3286055b2fa8c856cc5126568569411224645d93a928a388c96533c464c517a9881944ea4a2c63155d15a2f5370ad2c52f1252fa0eed582f662ac6ad8b14ac29a47c53d3d28e0bd5ac61a6227a3e84f53718aaea6a50456d2b4ec2aaa78a683784994e324c54ac93812623e29cc5282959350b193e4fcaa93551c93aea5353d02cd474f49a8c325e5ad3716e9489e89ea9a2b465c624a19611975bd4529c2a58714d59d23)))
(br 98
(k 8 26 0x5753127a298a591e53ace16b29c9e85e95d2a54f0b20a3906598f20fa27aa094750c4dc5389a841a8613a0c95751724428cb316527a5395e135594c7a820f226e569420a10a928257a6e97a4a0c945c5982cd1760c2bca71655049eab628248d2b2522c650c3b82724a9562ec21c2f4a92e6106b58932bd4709315d1f42ccab16353d2916b2861dc4f52923c28eb5894a7226a4fca929c2a44f4b0883286504cc85eb125389fa4a1e45053933c4e49f96313a1e4cc83e8a7624a09ce126156948e72822a53b47c6243c8b29924ad4d12b0af01848d595352f250c8f89dab622e9295514f26a45ce7634011a9886d5954f13a16e9387d296294262b2a724fc9a99d29c56d8f45c56d3b28660c95a9a2621754c4a724a13b30c928fa2c53d12b2b65952f0a68a72bc5353b25e24c8f93d2b519)
(k 7 15 0x9a93929c4692716b1d49587f0b350c51c19cb3274282a1868d6b4d455a3e27e152a393d0aca6a13a5491929c2b2a183c91723450ca92325985e89592a28e5995e5d84d51f24e2ac8c8b11764ac2ec5794109520d4333c4784a8549730494e48c94e166358918ea1664787f0a729e5889d9415fc4f5431262ecb7))))
(k 8 28 0x1472962ec60d5b00f29d94b25a8f8a508f95e2a581116629461cca98c345c5553502559925a8fa662b60a318352c8c93b3144993347d2f13953c39d43037ab645c8f94f26e9393d11f4c416527262a32918ad91f4ac19e50c9528e5549484aa568e8a385a4e74ac67965252554a493d0c559ca795b24e50c9a91f29c292464c50b7554939532b2534a092926a4f49889f256474b305e8c70ce0c2649331761325987547c0a34e4a3a3e6789329e29ca18a184b4a751d2324e15545c538b586f2ec604832b248c4fa3226e4e53d0bca8e47c628c94acd1))))))))
(br 110
(k 1 0 0x0)
(br 115
(br 135
(br 143
(br 105
(br 157
(k 7 14 0x53c8989511e1fc8c8c509d08f14f2cca90fa07d575390a795246859afa2ba9e94e23256430aaea72a0819eae8a52843499d2fa2a4910a72ba5c829d470b35e4a79410ba8b94fc9cab21752f4628714c44e45d9273043044649d09d2a45746d294990a707f5dc5f42f49115298848b0a1d4608598b933d09)
(k 8 21 0xbb2f615d264608b350c304a18b94ac53c50c19e5c8a10bb3052b5d45ec7b64c50c60b0a12b2baa9867d7f0b94acbb3065ed770bb12654d3f0ab2b21725da4a19e2ac2acb9182898284b38bb226aea7216e29c6785c82e4cf18255a8614a29c67aa61772f629c952be264e599b0a63145c8b31435cc3d97616154caf96730667ce597324e58c8999b64c13a08c92a5d99e1824f8c730aa19130ab13a508a198a23c53b1630a30a4f51313d2f24b57704b4fc14a9f87b1cd1b51c27433c79182244539270898ab0c546d8d35a5753911b4641845591b2e4316a1860a36234308791225d83782586346ca94d414e1422a4b314a1663e8c119e9587b12b58c4acab0bf9391f5430bca7e3051b03ea828482ad4349511))
(br 93
(k 8 21 0x6bab246462837972a0939159172ae8b594e2a44e45985998214e5c8a90c10974fd4f444282588b905393a8c85998a234464bd1524c89c97504ca32b593d059952bc84d45f0992f42f56b0a7114298134bd1f49e9822b22dc598a51595f5410bd2440951f54f2d62ea254b58d727aa09621325c829ca9172ae85cd8d2d6153146489271622a55d2fa50c18c18c9d1432a4b30a71472ccd191a0a74c4bb8cf27e2ccbd0992825ca129d82be549461cc488a51731824f8b90a3212ae8a99091c42a484896ad61bcae9931dc14aa997326429d2512613ea182d65487b29cc28730be25c529312ba2649297718e418608fa0594943c89f9522e44ec3042753f20caf97514a49446a120bd425310a7444171644912323e8988a3a324c92a0fe2125b9ae17227a304a93151b)
(k 8 24 0x2862ac0b7095465411a22a4b314309d2345b92726a02349533c488a52722a4d110614c588a10b31f4849568982cc614a944cc51391569884e4d10e2464418a91ecc71131561ec9889115229c4c8cf18a2e4930688898831262546298e2e44c95635c5393f46c2c44a85599330a4c48c9420368951a28493d4eca913b2e44ec4e93514e1ecb328c2742dc8c8c51524e4b31261568882ac2e5275049da7a14e4f44fc9e95f0a727a42468a7651947041a7aa985192527aa184184d49f84529c9294651c6b97a0a7125274a30a71ae5e8539063d8a887515614e9e8951ae1f46387b14c2ac9346c50458d1b3261412cc852de28d2d0a3a7a27aa58aaaf62aa8d8a0ad619949d5f2b22eea98a08acaea4f53b125054ab24e49d0da13a3ea6a3422a4c989da7249c4e54107b51c57d4b0a32ccbd0b31352ad2d44cc1)))
(br 103
(br 107
(k 1 1 0xaf)
(br 101
(k 6 13 0x3183f83f89950cb12d64ac22c4ca4e099116588e22340a3132c5af225a04e966a393f2648ba862863689d9514ad1904e8bd464938914240fe5889ea4e23484a461474fc50c929171434ec95aa204ca869da5a424b9)
(br 137
(k 8 18 0x2ac27255a3a0d11b55d17a09f2ac132498a72725fcc14f4156b585b0d63029e93b20c3042645586f4f4850af42415627caf2444b42444f9561569e8bd5bc1cc3152729624c5eaca0832ac0e66895e29c8493a0ac8592723054303c959344389420730be418a53141cc6924e464ab2126389e88d0ab1fc1a25583595e1a26084197a508469191824eca711913229c2acaf254a316517d0d256452c9ca6a688a1a4e14b5046f23228e1ec9595e2962ad2512b29c2bd092cc156a385e9650bd13247541061494a102828c932599021bc464a727a27224e4c9820c2304910ab1662d6539721724ecbc8a7424d3)
(k 8 19 0x2548b48c9287b29608b83c9324a89d0da1bc318c70b91474644697f0c659810658a763b97622e558d124a17660857951011d472543b9760990de1dc55972284a8855a4a598a08c14f4d350c62cbd84f53528e34caf0d3304a709d1271660b32741e4bd34c53893a325089396217a274990ab2444b8a592717a608a98c50d324e4e8bd11a578ae8b32225d81e4d10af08d284b3127464498a0972276142a091934c52c2e4973042cc504b92ec0f21a62cd692745ca22a885d8a70d32cd230bb2ba1662e44c8528792ad410b9444315390c5176918508991724e4d34f52b))))
(br 158
(br 93
(br 92
(k 7 17 0x26a92a863044680e9322a40b490648d1b18225d430771acb394f45c2a424ccb3141461eca929c46c590a314e24c9195327c314388a94ac4ec9187912311a938c10a8aba5cca39522469588b8991414ec5040fcc148c53895aae628538a512525450c9593b14a48c9934cb3)
(k 8 16 0xbe214214691232741c44914a0d212e4e81a4510be25c1a449184950b21790fe49d2314a3c8348590950d257c0d6a199f1e425527079544632cc46c4fc1fd2317c9d8a30f61162626988ba3617f09aa1a46418ab943051b4622c8314f0de57ca98a2aba2769aafe12350d1713b1a653ca395729c2c2918ab9a6c896611d264cf9351472be4e54f14345c29c4b5314ec17c52a362f253c46c5f48c1a46991b25a50ca8896a62ae99616629cae93b4aca90918c64d453ca591b18950caa92b2a425654aee4e51108b88b20c26426435877282a188e84fa5626479254505671911415a448c378919064c9390791a628654939041a4634c995e412a9da2e2864ad252cc1231fc9916653c46c9193b2562aea79522f24953929cc1))
(br 105
(k 7 16 0x13a14e8ea7250827539264939810a74442f218ea79254e4a098214e2849303d9112cc5e8a51963c82b89915705f4b34ec2cd2315e2e44ecc15848d8609131bc9594e13a50c9d95753ca905e9422e47f0a127e142172538c214e2484c55d24e2a84f8b31164c82ad4f3926dc5383ea826082048ea724e860a220612858117914753c24c8b0899322b85843d13a07a3794e14a29d1b2a4c5)
(br 99
(k 7 15 0xa92722951314b28617c3d8a511330446cd111eb4850d134ec9f89d9411529582a4282b49452cc9c9a26586582dc9a82cc7945ca385f32c32cbd0ab504106598c144c3425f4794ac49c348b2b481964c49fb066892b2360ae8b8932a4b10608a583ca6a474a3ad28985594b4e42fea1855a268d89682ac795a49c93f32cc5)
(k 8 18 0x62c60ca9ac62c641893018d3524c51c50c9d24a24ea093516229cab0939a22e44e4a768429ca1927135314498b127d13135062ad22264e8b794e4c4a79569d849824c4087b44ca710614f1a48b0a7a3a22c9aae629e504a30b4a269d868a865b82ac3ca8246ca98a92724452b0a729e0b726a89888a9e13aa192728c52cc52569183192b16311652c4e45ca5629ec885c876628a08be25492858d2316e2fe628a5a9e4d448d3b29c1a4958b093b29c938951236d4505252c42464c81f4995044f84f9a20fa45853d391520338a24282889e4b4549324e84ca4a2ae50c49c9924a5889c850a3a5049a89ca4614626845902684a744cb30958958b9314272629351322a4a71231ec10629d2322cb316214a8d8588c5262060a862944e9068d94f2ac27c4585385e51b0a752c5a52b24cc108b1ec2f49d14a29628a5a4a712a04d2a422cc530414e609262ae9589d2cc3143154727224c3049594a55a26578cb))))
(br 163
(br 93
(k 8 18 0x2460c150c9883985389553cbda4612ab99062c216e9185884d5432d68489918a1524593f0a75cc834eca589c9232128d82124a925132a197218e17229809720da34ec4c89d94115523a4c972a185bd4f29c305250378a70f65ccd373c0f226aa66ec474bc94124aab85cdbb0690992542e51d0950af4748307d6145bd3b0c1212574bd50d232965983485492a09550c54d2534cc88a72962aa1a692a360c146cb994b5ad6705993113103653a761bca183c97a13b31659d6b23648ca185e8459754ed4f1235049296207329e49cb11731629d91b57c09150c5144452c9d97214f276268379a65ccaa94b236152a192523a09a4744b49f2e417c0e54f2868c8a58a193e4fd6b264cb)
(k 8 20 0x17a27652c2a4ab12214a07252c5293a5f4559960d2988465314b42a4bd27e2268d89331c4b92300fabea262f4419666088995e14f4ecc597b04eac20851ec1754b04e96e57c4949ca6a4642dcbca76598918c9a965e85b8ab26a2c4933051309a9552f25949792d2ac2f855a4a65c9d98b1528d8cb11311b2844fca90812e44ed3109d11608d584a92a6276c586f0d60a26591113b4242a4810752e4b30398a92cc991090b32845c9562720ea2364e88e4c4be92d12a609a608c9821524d4b32468995e5381162f4b32bc1524649194a2cc5ac4d48e84ea82559822f5130b311d25a60931246a18899732369d81625585995224c6348e9822f51331c2c4ae85e95265854ca72d605329c2a42cc8b27647a9e1665c845a4646c1664c49d906a189d8529430732cc3c88b2a450c6d236444264b932c2842324c84c9432a4b31550a16344e51d2944656b08b3666083e8c146d1334cc5))
(br 168
(br 93
(br 96
(k 6 13 0x45ca9ace5849291929ca094f0474b314614e5c8c504c59729c5851d20d4f4ec53ca081e48345d4314f09d5044ec348a093a5388ca4a082888b94ac11cd7)
(k 8 17 0xa18538ba23488967046d5523a4ec2f5674fc5285ea626583ca562226b8c5053c13a8494525a45d4320c45a761c4928041ad69d92a57492916166a086f0f29583182f859ae69f8a50694c40bd0d44a9414255d084835a824e93122e8c88ca5a6589d8bd35cb111d11731426a5a48ba360c52d69d91153ca994e1612e657458498a6a50d3b11754c8894b2cc4444754325a2f4ae9310bd5ac4fccf95d45c698a786f442ad61b48e96125a988b4a863153b02f9174c4b389894a2aa8485285f50c8ca366582dc53a7650ca98b34ac6b9520da25a24c4192e2a427650d2d25625a5394a22e4ec9a8b09252aa5d49a8b15a4b30111661664fc8bad2ce85054f09d8b32225d54f4fc565434744ac4751b684464958a09434b57d1552864ac1e52507153d8517d22213b5d434c3fa86a0aba28245c9294b5dcb9))
(k 7 20 0x15ccb13f1bc459522e40349191524e9312944b45f27e6589709d2cc564549775745742f8972f45796218a093b061acb10c514a55855926638599720de2bca94ac2fa0fe9f8bea6217aae996196558d709d93a598af42457422ca909d972599a61661a631a9598a28c254bd2fa474c10558b311b4b4c11725741723048889d2cc5498a32c2ceaa98d0de584a7837a562762495323269828ca9424a7))
(k 8 18 0x44ca784c4a734ca90af4e41a2528ba17931cb113211e14f2a4a71ae2ec4e4b30a96b4276598be1232855d14f047a9e6991b1aec889d8635552ba5041e4bb4ac22c5da4646c6b9062ba2642a4a722e5043c813cd353c639961a22cc34d2344c9d09c96614a588bb2223042466094b13e46c558cb2262c45d9323e814ac69422bc688792340499666349d20c5049d8d329c2751b0c69526584ea268c82ec2ec830bb22c4b95220408b2a4cb2442a5190a99525591314f34c598a11a213a24634ca9264bd))))))
(br 137
(br 105
(br 103
(br 92
(k 8 22 0x578a10419274ac2587b01ac8f1857b25425a12292ace0da4c813a12102bd9360af4ac43967023ca192b24457ace52c1d8488af1b49387f1095ec9b08f284bd12b17a2784a83094215e5e8c6056091264732121420c24c91e20c4384f1dc1845ec9592a13c3c94a1362ba2456b11a4f45794e0991b4ab023d6b0f630823c4749b1bc2565091911a2ac4aa663c84b41d0da4f446932136264b58830ce8483393927a1b52509585b1845087b11a12a3689b09b424af07329cb3)
(k 8 21 0xa10a14e4a587318a1611cc9393a4c81dcb3132314a704ad3324e2ac638af284928a714c29c9115d14211e27c0792f48e91e27ca11462989686d0952f43b89593e4c89d0532ac23c5089c98e52c4e8ab3142762784793e4ac31823d4726652c6d0ee2922649529cc103987915e2946293a0962764745e4bd0b352d5d11d4ac23259b3e094a825e8d648c20c4f87b11e1fc48a8e1232f49908d29431cc50b31461aca706b07b2968e89d246579420b22546290230829c9d25a37830813e959822bca5a664943687710226c5584ac349822845594e0c221c4091d2cd11051cbd24e16523427c3097a13e9492d2aa5993229c52812c8130509))
(br 96
(k 8 16 0xd62661064799f1525087f2be07523c29e2c9350722a53d2cc12a2848f07d13d4713e14f4f44f9322962044a84ac4707725413c52d3933e9e8c3a6627aaba9e07553c9e8be12a3f89e8a78be0d622c29eaba6660c918c1a8e478a389611e55822d4726620c7f63c1162ae439521fc28e23a7211b05551c4713c3983992a27a4759927ca70409322557f0c715d1772648f0c71fc2648e93e08e18f23d4b29c08f264b30c72ac508a785491e53846ca727c53c278630a923c4f91613e11e53a469e8c28b4a3a29ebb92715928e3129d92726a18e22c3d89c956c799f0b35ecaf91e1524743683893a4b44b49c84e8b2ae83aad226a445271472649f13d1fd3331464c2ce538bd0a707d0951425547f51c5dd411d55d1354b42f44d13b13b29c9388d9529e89c8348259522729d92d282538a38a72c6294992744e42ac3a97b29da111b0fa1ec4ed3307d2ac4c84c87d4f45052d3151f)
(br 89
(k 8 23 0x612ba4245d4990a108f15e205330564a914a20533342a7850b2623ea09250a91bc2a48b17508fa8e5493224e53c57a3208f0de5489f15e5fccfad248c1428f87d1168893a03224b5b553c9995f2a45dc549424e84cca91e48f8549322e53d049c8b14227c8f82a48e8af27499282116378b951cc49094a41331bd47ca10be464284af274368508f222c378cf95f14253c990a11365c9091ac5d41f5190b58a30e667c41899aaea789595e27ca119f4442844ea3e069284528951323268c9111164084c8da0af11f1cc994241cc1cc36a9e2341d45088d2bc53d0906147cb911d11d1334d491845a5209ea3a9e2bc8f9525384c84584593a2660eaa39231844f4990830ea53894a3a54813c2f8872a4ab0b28bd0832a499a9e2bc96a3214e0ea548a788f29423c830a72344d85e9325c85489d444c5)
(k 8 18 0x50919073424b751c4c93329c6383f97207907918427c4787f14f0ba2bc79122639421b440985087524276a384184788321c5a53b0de9995225a274991354642ac5397262823c9e8a926c5194f13e0fa53cb71292541ccae94b2122925494e1324e42768493726c23c51c6d2765384c8a74f41b45792d4a45297212208f29d3d0a92645c99613629455c6d88b53c2046d89b14a07a4a4a903d09b2443e97a1b61785388b1d48f088865a72539190968a75142f51914f4a4a90a12949f02f4b9504508a70a72a43e95e62a4612a3141e4a11721325485495631d1f))))
(br 132
(br 96
(k 7 15 0x1411d44e84f853c238fa29c479622a4688b92ac23cbd0be94b2c463847afe24e5f89f15e5984984594e1345a429c28cbf12745c24e59a8e28eb4aaa24e5852527428e36e9a8a92758d0b7927274baac62c2504c69752f41acc48aa90296a6612d2bcaf8a315529613ea3a66172938bd33c4942f59128209f28e28e938ca27424e518c750428c5b97b2de418a39660cab1aba14757493053917274a384d0ea5e42758d554266b194b4b51f)
(k 8 18 0xa58a59355bcb2a461a214722c5bc9393636c5554b48d290b94cc0d11b6b492d2fc5b94a1470470d65597228c49ca39332cc5394b028d2352c2cd270f60e6bf88326ccf0cf00fe48aaa494cf0ea4cc6d89513e286688b727427c5d0a51f585185045864c9d19d4709d946418af2cc13e2a84ea8e9182bd471222c66597a5482bcd10aa95209d11e22c3987d102a3854ac6418a392a05494f27547075106aa84d08f90696962598bd0bea8e0fa4ec558934cc488a923e12216f245691665dc49cb13260d12ac4da8e47c5493a28eae8bba5a16626ccf294c7))
(br 96
(br 85
(br 143
(k 7 18 0x8311b07a4cc9a94125a1a20f49aa4e2723e85d0da694b7b420c73142dc5483f8ea31c9388b98ad08b11792729e82951726a968239171f55d0d114e4e85397a1354e4aa89ea362822d8518ce33ea98548a0a7293846c7f2c6a38a397f4ec58d175dc49c6844e44c8513145485487d1e41f4b12f228249c9d57413750454a725655535a09aa72aa9a134a5c4ac87963585)
(br 153
(br 156
(k 7 22 0x2644ea820b798ab393729eb49a16143a9610a15d4214cd9630c75d4b096f16946c2bd6b021569282264d498a28ca4b125ccaa80eab5989504b092b49c5cc5acb99891d5112765e463cb49894d44742cc9d2aa54aba1693143144e81ed69122ae92550c9d8ae89d2b23445c8651732965648e9429a8acaaac6853a3211626a5397a11d5ad3d)
(br 57
(k 8 21 0x27c474d10c49955643155d292584ba8296ae98aa397d17a26a51c5e89f2c40a1164aaab226aa38ac8d249c4c94912719e8c93a14351c8c87d1552f496af206893ea391d22ecd85e5350cf51c1ec9f1474ec2851122ec6b260a1aba2c8c758c0c989947541564938510c7554a48b915219e3c853d1d2aaae84c84e8995645c8a90f24f83c89d6345744986893a2c4538be8a72cc554c558c19e096538b32751961428e93862a222e4314af4ac2fc51c958298991164d51d09f574c506b24c27ca70b11a41324f85933c4f4444c507d0daa39a21662565487f07e22c2649f1350d25f89a97d46451d6f11733c9d5a409a9160b2ae93a1d4bf15e1fc678ae849a6a33c4f5273446383a89125a2cc6647d15e20c8b9621662fca7ade23224a9a94e0e22cca904c8931522c8b32e5a1)
(k 7 15 0x1169594b15e15e0cf1263c87f1692bc8c89d6f45d0af13a4282751d2a413a548c52de57c8c8cda6a15227411c9117e26a11e5491611d152ae9460bf31d6f0cf215930b92229588e96916157cbb911256a585754717a4d5270c52ae9da9e1322a425a6886d0994744e98a17e5885c899106314244b10a10fe548358b31324eaba29c5a43687f19e5742fc4c86527629cb38639422a88724e244478b32149f)))
(br 158
(k 8 19 0x1630bc942264cf0c724c5249d13522c2de58ccf12651863aae141524c48991724e467a4e13a55d1b2960b3163524264c52f2d088526a5bca588b9525886f4b1a8253cb78b793e4e429e6381d44e941284d10290922748b055264264634ab91658a8e18a31c4e92b29657d3b08b08b1f49aa3a14712b5049d9a252c49c990ee678b78a199e8bad204f834a6ab4a36538238b1b2206f5916256b16e1fc6f55728657d4b08b21426ab7a3619e11617452cd151c9295f26a45d2703f972ae83f95222e3141ac8d8be0d6438588fe132678a70a32365c93e126312524c72ba27c4594753c52c8d8a9054ad26451d07954c939554e577)
(k 8 21 0x1390fe23a57ade52d4309d49c4e5353442754104ea4e4c89aa2e28e0a7946b794b07931c245435748c92d5e46744652712b46c52c9906892b09f17e45a3608eb786395555ca08992c6282a58b905549d5d03e88313e1d48b1a21b4548b92bc31c1e4a095522ca48a9095896688458d144409c9914f5645ca3a12b2de24ca59270fe508aea2e1a24e89933c474154ac84587910a5051d08b1b4256ae8b318e3e89905549d4707f18e33c3e88b2745757960c2652d3140d205ea6a4589c8fe17a3984587f21457c5fa968da8e53831c29e2cc238fa5f8de98a27c2745d11ea38bd25a29cb1))))
(br 89
(br 143
(k 5 8 0x64cc514b26a0f654a662965b82bac28e62dd3b07b276272a59460fa18a24c991392f527)
(br 153
(k 8 16 0x27651c958870628349624584583d8690824e81c932398589464784784793a6381324e8e62c48b93e18e22c930a384c9191720e654ade106474a323c256458be5384f8a39520e62f5352320c52aa4c94f49c27c15c8b5bc3149a87ecf89594711e09d12a3d93b16229c04ea3833a6a4448f1cc10a4e8631620993144649d2562c4731264ec9f13b28d5f07b0aa18c2d8264c54ec18c51d3b2744997e0c55041d49588b1468e9191275f418a458a70790e62dad2116d089a93d1691262a45c98a18a938f603a8f627c33926106538731acaf)
(k 8 19 0x49c53c4f93211949c7d05527663452c733142324e8931521742764e98a63863a3a116344af05113208f2bca92764645b94e12722cbd11729e13a14923cb118e2fc9c89f26a9382e95e29c0591f48b86326a08b2dc6902b9163d89927422ca383e88b22e939622de57c6354726a4988b93e29e5385486887d314af5a413aa584e48b18a53c498a18c531c8f06307b3145b845a4e2763397e57c45c9f13929d7703a9162bc589472564ec53c5e83aa4e2bd4b13917b2bca712745d234f447449c5b8bf13e24eb793527452cb113b2a4a3)))
(br 73
(br 103
(k 7 14 0x13a20c1ec952643b89f18e0d628c5307b0318c51aca386d17ea589d25a1670af1ecc51461fc51d4b0c6ae9a20d12bca588f0fe28c638b611e0b5aba9998a52c4c84ea4a1272845506718c49c9291d1c48ca562962bc3192b146464a7)
(k 8 21 0xb72baa59412a650c6288709ca9eb885498e13e8d82561d56b30e574a1925282b8ad21552868e911282d085554f48c5aca7923282c188d8af2640f65792b296af857850475554af89293e18a958959624d5270a713e11b60c2e41423a95253a3a04788b314a710ea0823c8728c13d2bac7a824b452c938a957c0c6ae92d5640f221cc527a2d22a4aa92d1d460c3ab428e95e2d218a0e649c9c95ea09322962822644e51d4dc1ed4f23208b505272fc11b18d5f2729aa6618e0de94f1d4af11917e4f89d0a931d330bf2dc3444f87d1722a45084884593e5f899054b066384cae26289196227210a4f9350ca8a929e23caf8ea1191d4734cc27245a962325794ea38518590ce236282d0888879282ae89d1410bf1e58515552c968ea4d429c5f94b21d1f))
(k 7 18 0x24e18c1f47f1411dc20c9ca325f84591e17e4a85f87f2843446b1624e8a903e895274b715e0ea57c0b72851d14157c2968eaaa9e8548b493a4e5350652c40b94d41fca94f49c85f96e418aa8834642c49129c18c3f8275351621d54b1352964e53d025a961ec0fe3da664ed431550bd4e51904a8d69399e0a72dc9985393b16e27c7f053a365485498e32655448a9629633c5893549d1f))))
(br 103
(k 8 25 0xa492949c254ab146588830e24d43f88d12623a4a4a38aea2e27245c328712529a87712a1fc14d271272449288d13a16f28c5d5271ac1ac4d4af24e1dd4b01e8a6498468558c62729396611a45d3b0ab4aca10ab1291172522288e8a623aa09424d84f411d15d4f4ab4cc792964ec3589b28426d1713a2224886116662814c5ac2984e43913e5054326cc585b13307949d2b2bc2544689125223a5744698a0a69386289115406751c244a096764d3503f5fc9d09d2fe58c9c94b3122725041dd4b0e68e89c9470aa9e92d13d18a1742444e49b1411dc9d25a1a456455575432ac2741cc832c431407313ca08af50c93a72272b189d8ab47449d2b0a3a861f805c159069a83184998a294672cc14c4e46b13513e2cc5509f49c2cc9b28cd113b0b32c45583791a4b519)
(br 89
(k 8 19 0x1352323381bc5f9424645288d1963c88f15e68442881047ad214f4a52b2a4344959416141293454711d1835ac2fc9b129345431432525482acd10be1065f89394223c57a6623a2a4b7099a826645045f8af345351470d68c85485489d97e998af2049d0af1262a48b8a51390a914aa78548a51bc30ea791e1e84a587444504968a95145148112b23a4b5710d11262fc4684e8fa22c888852ac45d19314272629752aa20c54857419c3a93a5f4d12aa20d850a39a2498c9b428f85dd3d0ab0674f494a8e0b7152a3854aaa3a8b18c4935286c382c8319063e8a482ad471e45d5741bc4cc8f4ac53c2322f88f5549583a92b1492dc418a18724d455ca951c4ac4ac835fc20ca393b2525f8c194147c9d08b0ea282959634b4b1)
(k 8 24 0x688184156a09a523a2c9a29c8871022663c88e95d4448c84989d0de54895861d474ec5f45d0a25884d48e8a9282126a3850b2a9998307e022c558a61bca107e3c87111a4b468891222184c51110fe15249c489561a48c93a15636c4d8a108ea921e4508a9314510a90c53453b04f92b09d4642448732c2829592636cb15a4314409191a214654847c6295250413ac291f2444587d2ac27c5492b2c413a5a487655a11690b146453cae8d22849c89c9222a57104f8d1274634c52fa4b427d3d1694748fa2e1a236c2846d98a1a23148c8790c528414ca92ac53c4f8b71022448b09128c5881acab0b117e0fe55a8218a8885889124ab885f86751c2ad1b24d77))))))
(br 139
(br 111
(k 7 17 0x63419e5751f4cc574a51615c447d4b17e2a22d6a49412ae07e4f49b96b54c4ec84a96166b8ace09f2d2aea862864f5232ec54c1769ba4650d7f0524bb2cc1436756b0af2ed2315722ca994b136aa8679432ac2aa5d94926e4a467a3a26e0bb31459a860a48e626d732d220cc597f2fcdb)
(br 132
(br 109
(k 5 14 0x4ec18d2357311e57898afe32c2351f0bb28c2ec7d0bb57457ca888d26a464bd0bd12e2cc688cb50c4ccc7)
(br 93
(k 8 20 0xb92de8c85d4a547c47d4b26a09b11f26e5153b12ab78a30bd27e47caa94559411a26ccf58ca48b3aa619ea5ad63124d52912926e8889184fd232aa9a8b2af6232a995f16549c4a4a495f52c549962468d81964b8b30ba9611e4a2a469493b2baa189394326a6a413aaa91f09f93a659375f4ba89b94366c12359d492aa27e4dccb035aa68f8afa6a135124a49610eaa1b1a12e2a69889b94b2d6c4852abe32c9aa5a23e5d45d4af94e4d42a4cb2f46ba662ba4d4a484e94a26217a52cb884eb1a488b932c27431ab59224449a8b94cc17426a4897a30a3c87131a2e51b16b13b296ae82eaea28688850d5d1ae5a49fa3628646c5eb1a17a2949aa665885e89d0cb0ba5756b14f17a9a8599692ba888b967429c2365f87b12e29c266aa99623e598d727426826c659225e8b95f468c4c5372d659c2941726243904daea349715f42a59d26a9d8aaa8612e2a450cb393715252854a628d8bd23551)
(k 7 15 0x15d17a0a58bd28c2cc9d12d32d2318e9484ea7615e1825e87d13f04baaa949492742ba5897d5e458d6f15512e4a56512929d1b14b13717e8d8c71724b42a4558c717eb18aaa862465882d6b9a920b5aaa50c5793a4184194e59c4f96607115248c9d14e65a662322ba5f8b396626c488ab1966782a241955286b196b2968f8d7)))
(k 8 19 0x14a588518a18a3294948418a313632cb792e2d2989b61432946d9762865a56314b54c2e6659430c59963586597323c33c8305da229b84aa3e9984f465962599192761432c65ccb393727a03197659b1a35c176a185d98a918628bb22d110b92ac4c919276608284c710626c558c519e29ca98bb01431f53314e3145c97624635c6d099976314b31566088d13a4a5112bc54428491848cc501a4aaad22869487918a5d8d1274244468fac682ed493041235245093a1f43cafa286ae841858a92176949714f42ac4cc5553d26e14326e675510ea2549191a5d825cbb2bcb94451b032c32cbb2ae29c9d0ce8b118a27e9493a8d91f0bb0a4976ae8598bb11e284c719635d3313317648c60d8d17d3044d0aa9762ac18a50cbb46c6585395e2360525d98e9e8254cb09e97625d1b24646a224eca9)))
(br 141
(br 152
(k 7 19 0x1630d35145c4bb08d5949f857cbb0bb29c6889554c31c14eb18639762555317e4fc8315f2c62f2ae93e15d5949a8bb08d15211f25cbd5f40912f4bb06588d048a6a5e9764a85da3e4bc68b360bf0bb1625eafa02c45d574322288cb2f4469769a863a5e05d5745f8811352f46892f16253afea88bea6619d57446aaa848be9652ba55d2325a4746293d)
(br 132
(br 143
(k 7 15 0xf22fc538d134a464aa848a5e1622f45384ecbb08d254888b129428e5cd51165514af9551451765945549f4a44ed53133444b91a235d7708d0a92742746382449d1324645b92a0be1eca19520954647d2ec28c6b8a19765ea7e05d17a5d89d0d109f27e5d828aa61761fc656440cad28b7322518274614a9933594bb15928c2dd2f1ae8c82ed8d146575550aeaaa498276ae8ba2764cc9294535a3a98d09a28e5546d15d1f48c8bd34cc1)
(br 148
(k 5 10 0x2a42bcbf04e945123152aa8b96741724686384c97611aa293ac689a84b9622ecbd50c1764e8a929c2f4d7)
(br 153
(k 7 19 0x12329c5589a83888d23257c518a915e538c71a22ac9d0ab2e41161720e22768c93a11a4cace0f6a197613a31cab2fc5d4275554dc494aa99602a5492ec698d159c2be2ad5532c28e1764eace344b9a4a169524aaa6e0a52ec638a91a225c8d5f41ac0cb464bb6349293704643e95126a2a4bb29d4717e5e8d7)
(k 8 20 0x4b8df1524d85798348c4fcd70653045745c8d728c28626c5493a2f44ec4fd4315d2c460c9b1525289708d0b126c20c1f44685497a0fe9d89d26d230771ec0af48c9b25c13ea186b3049f8a18498c127cc88b193b48c48d3f2fd47025d8d23409f51c5d574b914709b17e182498a503ea4641a6e4fc4b82d25552326a5dc5e92512ea384dc953049f8a898d2e5435bc2f44b8a19826b84d4a393b2fc5446b95327692aca5d814a5d89286b4d41ad3b25e4e8d712e276ae9960488d635c5497658c17634c2ec2e4d362d3704dc8c97691839ac62ba1364647d34c34c4da4a2a60af34c8ca4628a34d251ac15f1d4d312e2a49359c54c609aea38468970bb29426c4c8a89a65c4af8609561769f85d9ae2fd470bb28e54c176b9a6a48d65554a7))))
(br 111
(k 1 0 0x0)
(br 140
(k 4 7 0x17608b27e544bb14228d25)
(br 96
(k 8 21 0x2ec29c14e14e3a89d47c3e9492a22c55d23a18d23a2a4d1314be82045494e156314539a29e81fd5d1520690a2548955acbb09d1620ea8f8bb26a24ca18688fa37a2213d14e28e9a89a9760c6a3a4ac9e95662a222560c529d1126a1761524f4c55ad6505daba35c5193d0c5156b59371a2a8916286276519321460fea89471164e42a8710592dd2505484095d09115d1f13d1029b82a5874ac23ec393e069204a529cd30172509692ac5f87d2fa2742fc9588b2e659da31ae254139314a19565453704a85786f4ac8317e18a9b8d714e2e4bb0bf15950c62a920afb72ae9351428f8538bf1561525da7a1420872844f94e2e4d344533)
(k 8 19 0x13a0c52753f18b47cbe93d344378af93f14699828c5588d4cc11a629262be58855a3e4f4a5025d335a55d04da863145893309b4dcaeaee27e18a5485589505ca3e2a4a184698a35d3f0910832a51d4cc30a5a533172ae82c465a665546282997235c972ec04aa86488a511623462a665747d04898a2a4aa9432d69181335244f9291729f92232e9187b06296b4fcae91f2a44a44592e5380a65491f1769f9490a932c25c5d9720c523e9f9290438653144685acc52bc5b95216e2745589595e508134469525c84e8508c517c4bad25385388faeeae84189b91f14c7b06388d4cc3c8539422e4196af9520c52a4ab294036a3e2bc2e5674fca714a14eae8294a732c6f03a8949525395d19650d2313319627c4e4ac8690f25ac5da7e2947d34d11))))))
(br 143
(br 109
(k 7 16 0xa72a2599310f60bd2dc5d89d8da13b2f5310bd2e44c45b95d13aa384cc9d0a1a8e4c84953b272264a113b1b45d84ec51d7d2647903089917a9d93f2e40c250c4d8792843ea6a5982f53129e4cc2f53f1ec2cc424bd4a4d313302f97a51d3f31c25e848468fa28ca5)
(br 105
(br 132
(k 8 24 0x9f0539224a8991332e42ba504ac8464a751c5ea762824986b1550a3862c7512ca764c988bd52c5598217a4d85c81fc41a7627c9509f10629cc107b24c558a913631ca50b183a8fa12e28c8d4ec9986b14752cb304f84d97a29caa8912645581b8df0b32fa1532441cc4b9064084b94a9d9550792acb918e08129cc10519822cc26c24481039a8e599724c42458552c2f53333c0a5574599825f41cc52a5a25a3082549d9821849994e09246811aa989712d4a4b3222348598c614e3b80e4c105f4b45987d27c2cc968a71474a4888baaba5481824a9590991bcb316e2ac5497a0ee25a6088311a388928528972547904ec9508a16431931574c68712fa1dc2cea39294b44c8a926613e12e5b97a23413e25c951f412a5290633c9104f92a294598598f22a4a1936061294294a3879061252969661474b4c111118c11a598ee2ee4b4a92e4bb)
(k 8 26 0x2cc5644b54733caa92f13b4ac5553f13b4cc006d5c52b4fc4d95f204998bb12b5dca708a1e416625c811bc57ca5029c6fa9640853a5650ccf0791023b836a4a5c8c712b0610a72743c85c52b5fccd9252cc504c719e62c16e9f92752c4d8ab0df3145c94218a2ac5b8b314e30e9493e8889d8538994ad31014ebb89e64c519662be52853a7e54814e4cc4094b26e2822849d4e4638a19632962669e840ab2494b313d1663c84ac810812969e97b1762acb90a713a2aca9444968bd1324ecc1))
(br 93
(br 157
(k 8 21 0x9905385ea62548be9662fc4a85e84aa8e2cc5296b30429c5d4bd2521ec9915d0995f42544d97a0528fe60951136c887104d97a294a91944fc988638a2afa598a397e28e4d8a3834952538a3a4a1c48d175182352b5a82849390339be2745486146087214709d1c5611625f454a8a5d42c4608b314e4cc4b16328a262ba93f2dc5d4a54249aa320b30c717a4185495d1192cc4b92a26ca0a12132609351e4141028a3049f97ac88a2262282b898d28e50c51aba274b70ca1e49504b1752825b82f53151c9b16b33c04e4d84f8bd1742584b96e1ed7d057c5f2544186b0e21dc6398d1521e44689d0715f4a50a518e13e4e8772ba29c1e8988fa2ba4a97e849352444242cc3515d1be5286d1824f4b9)
(k 6 14 0x424b596329654c9493509fa8212a3e8a71be07912ad194112211a84867a6e27e5386350949437c8484391a57ca097213e2742a42cc6f0fa3c9829986f84e98e1668496327e12b19e57d9313a4f4c152d11))
(k 7 20 0xc14e4b186085dc999829e8938da1663e86891a0ea0fab895f19e4a4558710c120c31c932740ae599369584acb892915654c31499a964e4b30b326c528912ee33c499be888888df28c9d86f82762a20969d94e959392c2564df12a30463966274a9a32044563274968bd0c72348313e35d09))))
(br 147
(br 132
(br 107
(k 1 0 0x0)
(br 101
(k 7 17 0x544b126225c5992327c17a4ec9f09d48c98a6613a2a52901acc727caa8590ce1fca30a52621ec5186d13a25c31a4ea6648c1f52924467862d650b70cf17a4c45d09a1c43c8a90911434fc4b8cf2745caa22ca918b48a514f26e918cf2629985f4a512e4c47d0244888d64e8cea6a5d448d434a4bb03e8489311325e9761b4d3)
(k 8 26 0x24a2c21765c9312aa5f45f4c68bea76554a5a921821824e89f11a2bc678a396b2ed254ccb302e6baa924ec5c966cb80608bd16233c67172234638a951c31a2a5472fa3a88893b2825f4b589896b51cbb4cca59711a729eaa9661dd8b13f5fc5cc51c5ac13a4c4a32d699ae60a36354f125266a595d2ecbf1512ea2a211a17e9daea54c889765545046faba13b2ed2950c4ec3e9552622224a5434dc58c4a55509f05e9822c4c189f0a19629d92915e52d472cc2cc9b0b0a861b52de54c26a8658c50cbaac2182be85fa624641295fca1b2aaaa8e2e42aa94a9e0a385cd47274b316e4ed7f0ee37e274989a12fd6513108d0a7b1aa48b92d659a660a9a86555292ba4c45ca6e5d85185997613e4d99e91853c15e5989f2bab58b9b4e13e3b95f16e29ebf9761251d49485daa21665e8a7a66a188f14908d2e45e94b0992ec6089133c33c2f5291292e499a6e698db)))
(br 105
(k 7 17 0x1725d9250609662a413e9299e19e2848b0fa17262a562ba2742e467a4a23a628610faa1831a62aca495370c713a0ab25622d5d13a13a9296611e4982ccb92ec3042a4b929262a661669482ad331722e24cc27c872ec9485995517650c6295265a22264a7919)
(br 109
(k 1 0 0x0)
(br 99
(k 7 19 0x2d21d4b19491765985da4a23c9b84b8c50c54cc678a90af88d1529991d05f2660c2af8ab274474c504e88e679661a21e4549362864fc4d8548df19e5985498a5da560a48b34ad652de51ca19912fe9c85d946166948ae8c51522c44cc4a4999a216645858aba4e8459335f40e61663d88111621d33474cb4449d919)
(k 8 23 0x222628598889232bc2a48b2ec2ec95a8e0b34cccf051ccf2e4628750bb2a51d09ca6e4cca48ab1364eca1a524f4df0bb23a1475249c95f14f14227c28ea792a28251d490b4b6aaf96612a272a491e0b353cbe94314223cab050d9b2ed251430d69b8d70a1a9235ca89391512e42742544eabe24a12a2ba548854cc2a44b89511d215511be0c63e84946f274bb2cc54459823c931aca389d2ac11c51ca096907d5f4b31ae58a560bb272494b30bb2be5a45088711e8e8d7156518998688931ac5f99e0b96142e28e99d554ba9652664e46749d31411e4e429e8ea662eca30ee0ea5995528629262815d1523a9764a8b951d23444474a8a7612b2751927a608cb)))))
(br 111
(k 8 18 0x9c85c93355414f68ca1aaa2769589507519e4cd1119529e9e96609ba665c89325622d1d0a796694859a1251c13e2f4a71792764f43b92b119554a18a193114e5949e9292aa419520cf252a791d2cc4642648b3144dc424952fc33c579333424649d857aca12a8493d2525c8578b9141254911291721c45481095e1a5110b313319e4a8af28e2325f92b2c4bb08493214e4aca116612b314b905291e29c5999e26e99859a524f42ec538caa5688850c958bb0ee5c8b3474d3)
(br 132
(br 93
(k 8 20 0x518c693553c548bd12a16b19cc49751525dc3d97f2cc538cb2e617532c6ec518658acaaa5d54f464c79770cb5bc5857317517e28d7b0c68584a319e9688d53c5f8b3ae6c4817ecfaaab59354cc14f264c79772de5fc4d8a92f65cd6126a948554554a2ae64a5614fc4fd111670cb17a17e4689d4cc6245ec5eaea9495d4dc1522fe6349b2e627453d851452c29f85cc9d4dd2904fca2ae62344b9414a49897a5754309b16e2ce1624a47d0f64c4575894dc1f44f97e136698338d31365989887716f26c4c44ec2647b26e8c99716f2964fcb729c4dcd3172232312bf9660b91ecbf5842524e8cf4445743f93b31e12a0831fc4f86f26c96ade13e5f85e8af12e598c495917b5a44d17f2de64ca78c695d17a64d3b5d4136bd93b29e6acd350d47)
(k 8 22 0xaa9291674eca929c5f84c88b2bc4f81169f85bd5517a58c5ca668c94b26a50c5f4aa85382f6978b722c9d8ea25e4c95729650d472a42a4a307504b4a929e3a94317aa395e14b2f64ec555432a45ea521674cc5793e5985f8bd0bd25e9a8b736c11911a5e8a18ea6d8428fe59c518aa8689661625488b1062445193a1724986d94e4dc9b12d2aa4d43689308c91e5e84fc9d09d27c49a522665385b8b117a489960bf98223425d1928c22ca7966136a399e19e0998a7a8e3a8bd14a27ccf2525987f1261f44a85c8db25e33c458a925213b116a385c97d4cc948951b6234548ea2764f8bd94b2525b82ce5c94752caf14f19e4bc4f96653859849972a18bf9572ce4bc594a399e4d85489daba2f4184cf2669b85c8bd32cd3))
(k 8 17 0x19f06b14e2dca18a306b22d4f09b0a72dc1ccb9176348ba80c2b094e4ad872860c24ac5dcb0a9e4e4cf933296a38a614b06153c4b94e2eca1a7e0a1132bc8a199f0d2ae9332cc2dc4d8bb15d14ca7a6e13f25ca5867537574a19331591723143145094e14b17253b662ed4f0f415e26c991fc29ca18bb0b39666285d96e18b3142c4b708e88b59c315472c612651c53a7e9e8254b71394f40f4589521e46542547d50cbb06f15e3145f4bb4cc750b717614e09d654b993f26e5b8bb1d42e54328c36a519372d65ec958a7116678314cb1762829b8358538aea5627e9b8379729e8152c594e2ecc189ca6ea38b5847a6e52c5da66282a18ea26e2ce3ab4e27a116524359824dc13a314c127a2848128626c204af1760c25986086d0f24749b9430369024dd412e4cf34c29c142539550a92664eb1a5142753d17294a2228e2f519)))))))))
(br 135
(k 1 0 0x0)
(br 111
(br 113
(br 133
(br 152
(k 7 16 0xea38ab65f84d2844b420d231232aca907129c122508ca0aa95e47cbf2960da558fa093284d30a109187d1a65085920cd08812a25b8cf0a72b61d40a76d429d951d49d94d284b512d1322c225ada942544aa84d2f45c408a5e93d03d1842ac4ba3e2a25aaaa4ec47c6514223e03d0ca29cbf16a284911a64b52b09182faaa9e89ea8e0b551c2ce5e9ab0b51568f9735542faa3a5aa89060451945092316452c9584b4bd13d5c5475e4b9)
(k 8 21 0x1231ae50c16a4ac6990612e55ca589b1a629c5b8911950b88bf132a3a564d5092ee17e4254311f35c3468f98d1aeac92aaa8a792313f0c189948c1acbd1474454f13f17e1bcc31652844fcab18f2d453c53d8f2ae444d313f4b52b3022aabb95927649c0b5564c090913f2fc9a92f15115e30d2d55494853c0e4af212aa9a91792ac2b29fb3a2f2be8bcae64a491050a5a53c9d8962f228e5a92916412e25e5a8ab25aaa8a7aee49cb993b6440454ad555851f2e417e17e244950d233d4f25a29e554a38aaa4628e5a4d325a28e9597226c1222bc27a9e28e9692330c51c48c9149d3d))
(br 145
(k 8 20 0x15e1561771f53713f60c1649914704f55d43424445590b2883564da9a12a230c2ee5584dca3aaa2cd2b0c24ecda9433422d29489f80fa1c4af10a9b9560eea18bb28e28e4dd295e50924e15e14b5551117615514e9584d11a5e93b13225694842a86a79721862e4418bf93e24e51c2e49f4ec0b32e5652824fd2b2aa8c827c5c92713b30d1916153ca103ea8e2e4598498b760c3a8ab0af4dc51d1927e2b6116a3a4e9e88c84c83e8e21324ec2bcbf2e49683897aa88849471d44657927a4e531)
(k 8 14 0x12b5f44eca597724e4dca10a59ae2ac35d5913526e5c829e888ab254c30951062e4a15542f450a622d4968254bf2f25fc5482ac710952fd4b0bc92a644bf8794b42545fac212a1ae5b93b19e9b8be8558aaa562aa4ba965cc9d8a3a6e15611ac69792529685549594752ca693725a989728489d8a698615e24e5c8938679729d93713630d4709b83d544b882652f29a2a4a5b221d53112f2ae15ea3855a762dc2bd272ec055aa25852b0d1a56a389b4c4998a3b024184a85aca1ab20674bc67aa22a2564c32e451cb594d3025797f2eeaa8ac85da766ba3228e1569d92729e4dd3d)))
(br 133
(br 107
(k 8 21 0x3a8c50d1424408bd8adaa618cbb8524a6a5a398832523d86285098e2549706ac950771321945e8a48af0aa508850e422d8504a95629c2f4af29e2d4508beb0e12a9685ea72268a7aea25a38af22726144b44e48b6cc4e5472922dc57815499344ac98a1392849105e8a795e3445b98a21440854c955e5090a708f92228e4c92f0910932647b28668851c99126509590a12041a4b50691322845b881122564535091871532ac61a3e2e6136a98f653c2845112e4aaa205d8e650c418bd8de4c8c52fa2dc2c85544a92206f254990911326297d25a8484a9022d4534a115156414f15eb991f10a284d125a425791d5310508d156cc9)
(br 104
(br 137
(k 8 21 0x11d0a14b42622629fa565942be50b1a24c14e28d5f0af88e8e91f29e5f8959222ae57cbb0bf0b74ac6d8269362444b4bb2d49c84ecad9570d62fcb9ad214e2ce54c2b92b0ce4fc9eab613f1dc53aee55d5f16e648f635e27e24c09aa494d2628e84fcc92ae458a10524b509924d3f0ce27e4c48b192535391396a48485a8c94b47b0c68f65da962564e426457cbe8a59653248e9751672c2b4b129f89cb3e272b989fa5a2e61ac8d2ba02555f11c9c97e56d4d11f04757c96a623681ec8ea5a19212b2725648e87e0a5870a120c468bf4fc988be08d1225a93933c26250c50abe4e457c4fc0aa9f95d2123da5650ca59a913f15f50d1d1894e46245f19e5386789329a154b709f92b5e4508ac98a1929e853a86a789fade12622cc706155b4e4488358a15842b6a69612ba2be1f4c94f4314bb0bf14d4e450a6293814245b125349694b0578a7475431651852ba594c508b10624cd39955e53955d23)
(br 143
(k 7 18 0xbf0a326209307554d3f2fc39943153035993554a997e60c3994353449ca18988af2fd731b42fca10be2a61362a64fcc99722bcb98aaa125f85f91a0a32fc499423d855457851cbb2e45252b2763d96a2aa3120da55593156172a99834fcb994332416a50d5533c28c51cbb14d1471475cc670732ed31098a569f82d42d4bb4c5770bb5644fc4c99233d2d)
(br 149
(br 145
(k 8 19 0x4c8538a38b519251953156c38a38ce0a32fe584aaa62b782d2a394f20cb70a74fcaf04c94f214888bc9312dc5882f8af04c95ebd93f29cb90a8a622f49694d67c2849f9a92aa53428e57a621f44884895619d8b1793222aa5c96155c6381ecab8558c911c51d3f0a76dc31a5854715c20c2b85a94ec385d8ce1065b95e25a55c63b3e14ec58af8b753c51c5549faf22f2b0a221322c41acb92f51d0a30a31222142f94e2ec2348f0b70af22c15ca308d0a31eca720c17a518b10572bc5d8c70c65f8352654af38e584d98578b14745553107d594e9a8e15ea183381e4af2b64bc9f85b0af1a45f05f2dc638a70af10d510aead2234a893118e50d9f2ad09)
(k 7 13 0x2caa797e0a94b428e524c8a3aaf85799f29ead853d5f3242e6ad9572be9d8f62ca4cd2718908e93b09932455a8e14e1ec9dabe25a234508ab1922a84258960ca31554cca1a7e0ab1cc52463c64d4951ca18bdae64e49697e272378558b11762e8c7851cab4b44b5730a3a5ab496e0765242bc4d8910b1554418a8a923d8b92d531))
(br 161
(k 7 17 0x1bd05786b09917a28a8e31c2aca748c28ea797d2d2023b3ea396f0775dc63a462baa497e17a57c9685ea721a85794219317f5bcc395b25e9188718e218288bd2925a829d2333c2f429d1d17616ab389189fa7253d7705131d4b4c457d3b)
(br 173
(k 6 17 0x49c9f8a116a2b215949d2316a159244849465f85792301986386748cb597e68c8b04583394e9187316a55816a49922c989693d2aaa985a8a997e51a8e057a46302554bf2b2a695d4e429a9694b19e4da6229e6493b)
(k 8 21 0x5a42ad4b05f2849ca621569685483d94624cb98a11225a88d19217317b2a64ccc397d2d20853145884716ab99390af0991565385785394d22d7f04188b5fc75084afe4e44c8bf9725ea46a38b7845a8e9781d5271725249788752c24c28e918538770832e4a9ae65784990e2d61165a43a98b1b5270f6af8a993323a20cb48c9a964e53f04397a2665c85a8aaaf65e5491334b5674c44fc22c848aa8a897918a328458a25781621c836932aa97a1725a8489429889894d5254f2fc17229e51cb98a38a30ea2b85d8ce5f86f14728415c830a321c122524bf172938c705d97e28d67067a46254a717705397254d6716a162938bfa4655a624784ed31057a621732a698a9e5f89dace17e968c919e4d8284284a705794e5a8c9a5a1162aab985cd552660a2285231392d45fcb98b927eb495e0bb2e52d2fd310a74ed3d))))))
(br 137
(br 98
(br 105
(k 8 17 0x2ec2ed571622bc518318910b10b11b418ca522c244cf1325384ed3d2e68b84781cccf29c951b622e5e8889491912044a8a48f223ab49551b62f42641e9914b4870a50af5cc30e43852aae48d2b29e14a24621d4f03194ab984586d4ac4c89514f33c6d94e45c45c5289909529cbf6d40a70c6529234ac1642462ca565dc588abae630a8f9022ae29d3d052a7a8b8b98872f429cbf12b36d8b0329672562fc8708719e48c8f9576742e4588a315e2fd7108714655c37053c8759c21d2b2e62fc8f88e0db11628d7715c2842fd5523e57c919732564ec98b0e1161645089d82bd85142529731942c45285e1042949506d142a782086517c254bf19e36ca70bf45da7)
(k 8 21 0x12b27e2564fd552621429e84fd3d49c55cb996f0a757c4f416e3d8870a691652865d5f4c52b0991d4a112b474254bb4b42dc264a761455c9e93f23a4ad4f02dca119e2ca5182a98e12293a463c85545549e90661463a46a583a839a564d8528338950c74ac48c4aca51e42645917124605522c994e44e452ad2144a108b0ce4b43c923022cbd55491093246578a512d26c5ccdb2c423e49caf9335cc22caf25a595590264c49425655b25a3124aa922722464885547b28452a221894fc9194325a2aa31e9f9494c5092fc27e5b8509490f6578c309348c5d82f83d03d8ca2fc4c875136ad8c2853c5faaa3dae2172276a486a0a11ec4303f14c30e3187524e9191614e1326545ba4614e17da70a71f4a99570911729fa7a12764456d4914459c4b5490c34f42994a2922924581f8172b895e408bb15b30c30ca35546d0538f627610249d3f2bc56c5549148c6189394a548aa86d14a8b8538a536cc9))
(br 95
(br 152
(k 7 15 0x292bd848cbd94912322c5cabe5396f06f12d254a490e23a256538870ea5e81d4952725b8b995f0a12648f8338910aaa722f495ae626c1165797647cb10610bd4245f43887d1722d4b1292d085e8ea938a99b6099284a489ca3e48cc7050ae21322f45651f272aa9690bd0daaf8be9752aaa48588b54b53f)
(k 8 20 0x534b12f25c89525a1792e464ad217345c9394f27e57464aaa29aa48da25a9e8aa83ead25085248f8b527a5945ea9a1c4154a114422ca58d317a0b753d4d25a2f62baad817a5c4a6ab66fc9994f49c3f31e0c3ae6ad94925abbaaa2aa24e5555b0b117662c53a5635e9989393325a43abe10eb78ad8bd17632427a5b9a64b51f14b14b4e48e899aaa26a4249e8b9292ad893ad22ed1703e81548b4f44a850a92c48539725553f1ec12aa484aca1574264b909c92a8b85511723a61816c5511e30cbc9b6528528af9421223e8b997212b2aaaf82aa7e2f422c64d731325c94e17a254b707d31c4444e44e49508f2aa5c91122c6382c875122116649421422e4bd49d23))
(br 90
(k 5 10 0x9681dca32044b4bb1ec29e1848133c4745d8612941dc2bccf12d2a4324a545c0f6438cf5e4b9)
(br 92
(br 105
(k 8 19 0x1fc5d8cf03b8af33c5b85d8cf0a65885b88f4fc3d8369464a88b94214d2dd2314e03b96e2761a427e9890e538da1e44784446d0988da9d92325a5188d0bb1464a83689112a0d2589110b148c3506b264509160a70afa62318a313230c8b16e1764384aa2e52829c1ec6114ac686d0aa88f8c91943f8bb06520c55c8f29e3687707f256218538652940ca4199e06d28c2eca514229aca2e69883683492d0a728457d1114c1d84a8871dc33c368d65890211d0af33d792e24e42685b83b87f28c611234ac06d28c772c4bd)
(k 8 20 0x9e94a5e4ad93f03594e2dc61a464e41b49114d27e08b0a716e1c8bb5e44ca461230e4a513f63427e91a7a41825829cbb48c4d05b9462643d8c22c448c34eaf84b16e1629183d9061ad2b09f94630d39122508bb92308d554b889fa720f62ec2aaaba460c24fcb7a7241845a3aa58528518419769186b12b2465082ed23184588de14a23422c1f8508af0f65e86308328c2c52748c1069191d52c7908b05390209b0a315f2c48b1ec3f05aad85249eab64c85395513228c6303683b8a116e23c4d96214e30826a920c24c90214e9193d4fc154154b12942945da2e6480ccbb14e48ccf))
(k 5 11 0x8115534c2725b86914e2ec7b0bb1b429ca5262142294418bb336644be95523c4fc9b)))))
(br 145
(k 1 0 0x0)
(br 143
(br 95
(k 7 16 0xa79432eeaa8c30a393214f12ca58c325c5784c962699721221e4538711626285249109110e49cb90930ea6194213129649ca12920ceac82a648a6214257848ab226c61aaa2aa88898851d5d52c5cc3146d048ae23d8970971e421d1129aaa8a19628484888307b222262a597625c20c5d94a5c92a2aa5cc4aa2e262142aa8b1286638aa8c73244242e419c2ed914c43a88e5dc17a51cb9594588c916a5652d)
(k 8 18 0x1522ca10651c61c7b18645d551551b53f14a2121864c4554b28aaa8e525094b44245d2725ec1d464b22146a793b25c4b45c89129e20ca68a50830adae2604a693252454a62508106618ab87b26ca90aca7e4ec81061952528c88c8aca9683253f24e614a68aaa6250a96212212a593d0975dc50c1424ca625652d5cc4bcbb0a50992e42e5552920792854b041244888508792c45cc5c8c332416253d552724ec3c92f0a652d590830c31724b9590ce0c35545d8931dc53852931424212538af2c495098b4e159254509091cc254312ca96829a9d8be0af4ec7745c126508bb1021220832854722228cb9098922424b10a7aaa4b4af2f4d3))
(k 8 17 0x11d3245294d1425394b2ee30cad95904788493f1422645294e20c2bc9b3242951d13f52c34c529862ed4f12b14e988264a70b113664850cb123a2ec474d314a30c5baae2b64bd490d314a95850cc32844298a2be5344f55b186314aa93f2d22be5294b14f0498a54d5732564fc24cd34245942bd3927e1732d257955212244528c516ea7ab20d3424a59550a530cb48a7992a4834ca585f2aa619330d31ec9f95328430c2944ca9e5a4188998a50a2554af02a9162665782a9a62a652c0d29c9a6c094214d2be2a9690910a121c4c8ca2724fca79752d252a92988958a79475cc2bda7474bf))))))
(br 137
(br 98
(br 145
(br 158
(k 8 14 0x17e2849d896845aaa4c824cbb11718e4dc2093f554a9083099142115551972ccb909117627cd30a11723c84f8bb2222f26245d9221042a85494ac6852ca128612652cbda7e1171725095b1e409f2856549c4fcd315503c9264449faca9b8a691708b4fc575372bd390d488b0b31a25b8a695e2ec8308526e3c93b13f28457cc315f1874dcd307331d2b08b0914dc11630ca549c22cb708b14a8b83cb2a4642081223d9162140fc7908b45c27c6b03c9463197234422e5784f8a5127344930b722e6182d93715e698fa22e294938a72a4c9)
(br 105
(k 6 15 0x27e9b8c58bda6eaa89bb0e13f4dd2b2b64c42b6464a78aaa6e2ec4dd2b59456caf13733c96af21852aa2b87f29e36e30c5d8c92fe4ac3789517aad8264af8aebc84645760c68d3715545d57)
(k 8 18 0x5541d49d8958b71a22ba4acb12fc4445554114d4ec5652d3246242e4c90ea29a489112825085e8d392b2762bcae96f024d7b5359930eaba720ca17e5795f04590a31ca5a9a424ae845c911bcba898a5a5dab614e092a582dc5555753452d4f1592aaa089598e282554a1a2e30e9cab64fc9b9062aa2b69c82aeaaa9e4e48309110431cbb13903586186f2becbb0e282ce983176bc850aaa30a2f2a7ab69585b8bcae6284555851794e42e40bd65c50b0e60c61d5b5e4aa8bb0836752b19411618c619720224f849942644c90959552844acb10914245d8ad9925f84aca0ab62f2ce895b0e4b44dca794b27e56cc91421413259134415f4ac654c9154534b90c925652cc5a12564b781e4508a72e4285270bca96caa7237a1162bc4c85797655cbfab257d3746565)))
(br 139
(br 105
(k 7 15 0x3682bc810b92c44c8a10b90de9cb1e0f6b58c91b61b64eca589c8c1ae2b283da3e2e622c61aaa2aa2f6b28db1924745f4fc1ed3d1332f261426cc2aca0875c4192889162bc5da7a1163688e9852040c928414c3fa224b49da7a5e4a490927ca506da760b65283ea222225c85890911f2e52d17a12a579662322c448852d2d0a52d69d8a59554444e420488aaa8f9360994e427d554f4cf)
(k 8 18 0x2aa36c1761725e85e89f1025790636cb309c95e0af2e46d906368264db4ec50a3213317a418a113d4fc5d8aa85da7a4ed5b1b609128484848ab62045985d3424442846f5047b0c32942ea5953f1b62ecc285d966555370750af20ccf04f8419425c8bb082424424791712948ea5a13326c08e22c5eaaa0961fd391ec136264952948e8aa8a50a11ecdb0a52ec2643449b2ba22c1f4848a52c428caf1865989c95509b16e588bb1b62946d2fc2ae2eaada7a5248e93905791f6444e55525a27c4d82392d5245c4ada7a2b68ca9a2be4644cd55024abe9e93714d17d850aa8be3064588483e9162e2504a531234440ab64cc31230d5b1b42fcdb4fcc9))
(k 8 23 0x11664869a7e2cc26c51822c116b894a2bead85f4f4b486d052d5b0635948b5242dc4f8b895b30d5513d292688424529861d4af89ea761aca93244fc9e969322564bca5a27a5249c93723e2ee5653f2b613d30e4589f2665649691f2729d89f97a6982049e9621024899e09f1066796688869a9a25a61c52899ade0b657c618bd19e444d34740911422c84f93b324594bc8ab9672f64aca98b2a9ead85292726e64d331ec6341a264aca4ec99a7e2cc1649e99e88a820c317a3d95f15f2944e51d0da0b89622f48496e5985988894a4dca086d5ac9889685b88898647d3f29216e288ada8215b27a1e44c92a5286d0b12cc98aa6192a684d8a51732c4db2fc1323c869a9a28519)))
(br 104
(br 103
(k 6 14 0x1230b52cc4644f420c598f25a8b94e44e49b13f1494644e5232344c41fc5a96622e4da5a09c9269192208348c5a822e4f457d8d23ee58d65bc2645ab6a4cd2d08c92a579392ec34209baf63d92d5e45896a26d1d)
(br 143
(k 5 11 0x1924dc8889687b1924fcb993714913f52d3945c5ac930bb0bb4b498aa622e4dd3b)
(br 153
(k 7 15 0x5ba3a45c6d028d3f053946888752dc14e4753f4ec4fd170fe24c52cafa9a3d84d4bf36c45ca1845caf2565349b864ace3d97607f5044d8b90db2bc23424c8317e968588bb52c2dd370a7284624a0a325982443a96a4ed31)
(br 142
(k 1 0 0x0)
(br 158
(k 7 15 0x598c909593608b2cc2cd2b1f422eca89c92b1f4a30d22325c8c59433246d96202c53f324ab97f2723e89c8af2cc349262440e60754e4af48c4f85c8348bc9725189b282958911b62469a94e0fa1165989585ba5a91811a599234b4445752e448845896a462f89d92d05ca5a1d43e88b2ae8894d13b45d9918b08b16e49c2dc7d2769194d1665797617625a95895a7615e22d392ae4fd31)
(k 8 29 0x29a8c835848c146918b51ac6f06b67c1f5731575741325987e0a348d7712312c5345f08b86725a21c6f1b422ea59270ea53ca492b28250d5f0938de5749696754c9d84b52308b5049593929e55c45cb28b54ec12a2690e3d848c750a91461c96e36cbb56c0bf1571791344c8489091d4244af48c48d191433255b02a52316e19257859946adaca5d8a115c0b917a1f42a49116e2d4338951165d8548eaad85196627c508c21229f822e4b4a0ab64ec5b9761b64443c8da1763a8ad9062449c8a113e3f84289f14613e3c82fa4d4af25a4c8db2ca2cc4a97e27e5a8a12c42cc17e2468497528212250c4ed5724e1fab607eb98848fa03e9572be91ab662c88aca5d8a10d649891823434eadaf2166505572ecc59372ce3d93f1422c4a7065c8324eaf89397e5bcb3896aae4ed31))))))
(br 95
(br 143
(k 6 14 0x4f4294264528fe509091922ed17155176a482ed1708b942528509668888b8499222225884449507b285351925b84a852827aae9762c47b1364fd172d616ea99720b920c1fc911921d4c316b26e54d31)
(k 8 23 0x1554d4988aa94d0b28b714eaf850a7e2e6698b31556748b85653f4dc2dea7b029a89f8a14c4555572926d9410b94440b12e453823d272648b0ea31c1ec2c4990992e4950b945c55c5c8aba623e84c5573025951948c1dc17c2c4bb2962942ec244751372c465c5393215e5954d09f9261765796549c7b0bb24e28c22c9314237822cb1192318508959325984acb107529cc748c2442222e55b1460920912bc8b48c598a52ec15c5f09b1763f82488b20c50888869142154488ea0772ec529928b88b8889764384d87714624c5996e30c4fc45cad94222e464b318154caa8b9a622b64d48c955262a69b6246142588bb232a0a7a2aa3251d04c9422aa4d445c9f9312bcab9391551174e54d2b22aaa781aa3a524db1355044645c8a10ea2dc2ed1d0b11fc950951728885997a09557cb58bd29c29a2dc5d96228448875282264af8bd222498508c91b655c2f51122e0a136c7530d33))
(br 89
(br 80
(k 8 18 0x6f14a27c5b83e8850fe13f4ec9ba322949895336ca08aa8464574e422e4595f1fc9d89ba569185c9394440b948c4f496a2e4fcb15bc2562723a9711b69e82bcdb2464fd3b0c72645e891a825385c82dcb129e919530a74ec3784d91936c619410b145d5b13d13d554ad9690ce2a45c81e46d8ee4e44d89527d35016a9c95513e19c5b8a94f4a71624982dca725a26c34cb126e4642c414a9b92d26c2e46d84f9391a65ba3220d170b724c3029aa8227a13624d7f152524b88a74441d52b26299815d3907f5c496841a6a2aa4d44e5172dc4d4c31174ed1f)
(br 105
(k 8 21 0x9d90907a56c48c2128b99e15e6da324c91f0990990811174f5571dc1f48b14607d0e23b93604d8ee0fa4f8994ec3f15b25456c2763e8ee2544d04d2324252d13d2944e48b93b0f28f84a97a5883ca221764442224d42c52d132378af2321dc458951a115c2aa8f88b08b4f53945c2ec4c9061065b89c94e4ac2dd1d1351172ca13656d1f4e45f400e4093514a8b94f2be564bb0772dc31a5d9354ec1552ec9b4442dd1d33c29c0de1dc5394f56cbb13f1766791d48cb9)
(k 8 19 0xa795219e4ec4f88b9765c89880de4a95e30ca911108306b27a28d1713e5d8be93906b27c8e8be9764eccf08307f0469165f55b19e5d8de5ca461721612e55b0678aa8aa93319eb299d4b4d0972184a487d12a469412044445b8679232561f48d23e3c8b104cab62f42349ea2e27c2642dc8d0bb0bb272b2a4622e4a88317a678264cf29c2645da6603095b45cbb0f22e22dc53a7a15e9997213e0cf4e5232569d848c9d93e1d4959621326da320aca4645c2d656449a3248d812622949a91d23e4c8988a523e29c4995244423e0cc7f09c95352c56d1107b232232ad8666784b4cf22e5d88ba7a4ac1851d0850ee4ad230bb2ca4f495896a3e29c1d09f1764f45392b23a9d97211f06329cb91f4b5)))
(br 92
(br 103
(k 8 16 0x1551615f4670911544ecaaa462aa5d90915e12a9b811a5da2e0b52ec58a6a1528e8cba469684f8bb26c30c4892316e4dc790bb06193e25a5d85d9062f41525d95e2aa5aa2e8c81855516e134a68bb1110742bc47cbb25a4a8b285884892a2b6255390951622bcbb4d47705d9392042ed3d4ec17604d59c810bb2aa24459d1f27a2c93612a4184196e0b12043d8530d65783429e936122b28831352dc5a85d8912bc2aa8f9323ba2e27645c594bb48c30d1d0770b15848e84b1862dc419192f4d3)
(k 8 17 0x1a64ec2d68f8999a626c2669a92b4ec4453d29c34d1d2a626620c8e93e03d9a6a695b14620c36a2e0ee1029989b11613b1b41ecb713b0c945d1f0810814ed8534c5cc2dc7b5e41e53d11f4c41a69e89f13619227d1123a07934c9693d12a9994a1462946488b09514a12a5b92b34c989420f68c96225629c22cd30a71fc488830508a71924643f88328c7b12a27d230d3122618699650a989f2c5612924642c53b12d26a464b3834d1711a32434d3b47c2760a9234378b545d2d08b34c64ab609693b45cb994b081464ac8d356d6913527c7b08b13e4ec5249ea5a1928893709907b25445887034916889a60654b46996a528c294d47426a9da6208ba2215e3d8aaaca2be9691614e132be95709a916116a18aba5a8b84648b27a29ca792b60c1165893d08f59422d2d53427a53c8314e32e5f4771a624ab62564b488b2627a22e4f48f13e4c53b48cbb))
(k 7 17 0x458555732be9a89918e21448a7e18b0aa23d3b2949889d8ab937324bb16e20c324538699171ec17d3713d26e1e49c9492d25345b94a19213d29a4e4b115e528c34ec26e4f44593f4ed312844dc1492762f95f2853f46427624463a7e524428a194a20d1d))))))
(br 147
(k 7 22 0x619ae17e2724fd551a29597714a8894d19e2aa599370c34a49aa3e0c51426ba860a529633c9d94d2aa4d51f4cc9e9230a189c82bd812ae5d85c9611862fc2545c98a60cada86918cf0679764d813e999433143153d0c556c4f49995b2c41724ec9ca4617e9997659a2e1766b92b464988db)
(br 143
(br 107
(k 6 12 0x1264ec2dc4ec5189124ca10991fc31cc90b513b2648892d212204bb01ec579a250c6193f12e324508b34ecab)
(br 104
(k 6 13 0xb915e2ccba97627203d97212f324af09b33d3b29e5da3228e9a89da2216a9884c416e9d966324a5859a9e978914ac524ad855a9654c6489faaa0cf4eca68b32aa0a345d191925d92d0bb50d09)
(br 95
(k 6 19 0x6f1462cc558a5316262619734aca184daee0b3465334bca982ccd30c30c317299a5e4c464ab22b29493522e02dd192969594d4bc4988712f2ac25459a225dc51d170d3252a184c4555432445544ca561ac498c930d09)
(br 98
(k 8 19 0x25e4a4bb94f2624cc9d98609b4ed1707512b4bc4ad312d625ead89da9625e6484c52b42412e5ac4c49d96e24d2f2ccac85ac2b69788ba12b89865654313d0b3192a79592624ad334644e537084884a7654828d311664ec99a321374ed172ec564564bd19e0cf2b60af4ac4d97b2ea988b34641668cb02286bb85dab20c319e8ca762764c53715b54d2f0614a52a65dd2f1662ba9887b27633caaa12059a964b5094a4139584244a527a172a3949147464889374ec51c8313f028c588af1dc4da764b88314a64859aaa12d294bb45cd3)
(k 7 15 0x12d0d69a62ca4f4a68a3956166699760b125c9f9929d869829c830812c414e41b26598598b105396620c2f9a61fc5553319c648589511a610919c9887727629cb32ec2ca99aee28653c4e45d85f4ec16e2ed3110e62c2ae9895616ea7a5607f17cc35342622cc2cc1665895633a5620c1066993b1fc51cc325c564204d305ba9a595390a704aab241a6616b4cd5509b976a194733d2f)))))
(k 8 18 0xbb8a51422ec9f8b31562bc998ab8345694ec5793950c064936b98b71763153b26e1dc2ccaf1066989d986057966698c94240d24245299214a9b84ecc93144ecc30ab2cd5b0770529491623b88527ead8b995e4cc9b8a12fc52c25d472ca4fc2cccf13f56c688a889f0c6995554c51412ec9b8a697a2feb286899e918ad94336c1392845a89f1562ecc32461810f6ad856ca127e6d8bb26c544504a1936848324a393916e1ecc326627a69ace1920974f44f8544d32b648cbb50cb9048cbb09736d4334448c2ec26cd3314a38a385ca862dc918a333c558a38c91764786994217626ca1877344284629b69b8286619421a64c89f0fe2a42126d9620722bcd117233c246688db2ec2ceb286da9250c59c67a9a9c9669da3217656cd7))))))
(br 99
(k 1 0 0x0)
(br 113
(br 105
(br 139
(br 132
(k 7 13 0x2620a94dcc08bb4b411a4ec32d2d25c444a9028cbf4b53113b262a797212d2ae3b85189f32c2625ca9e4455d09728a276ae93109f53cb298a28a2762f22fd111965c8ae98a2551313b0b92626592d5342c2a697922214f316264999290ea1dcab97227c32cc555543)
(br 137
(br 103
(k 7 16 0x16c51c5355527227ca105ad3d284aa92230e2ce204a6a7664cb18ee14215d28491095274938b58b926d650e604893e1e45c87f16b1d43989607513e3d84f8fe63cbe8ba07b26c83083050ad64889f28c5ac518de2d642c51d3b2fc42c5c85cb1a5843996e5e85053d24a28e4e4b195d55511)
(br 95
(k 8 19 0x4084fa761ec658bb0c5aae6354709e875285270cb1bc5b84e4ae8b191a4c55515712a08d054d19429e84a9271bc06d194c6aaa929221791828c8bd2aa0b24a85e49e93e1d41ec571962441d448b465dca1155494730ae8c21cc534252ab91a254770594ec88848942155574468a10ea14e5d9274f4142aa85913428c4c82aeae8a112aaa9225e97213a5949e83047b63413d5753b2aa2c8418272b598b634b0a222222d8690ee2848b05968c1575ac1646322ca6aee0b70a151c2d1022c29da1613944455c391115ec2d873051a1627c398962185e93f1bc63437848848a7213c3684d07b1845a87310c2e45932c62c55c5949c7d)
(br 79
(k 8 20 0x2542f44fc5a87d22c48858cbd5dca1050a9e5b8ab1923145d88716b26c53c5ea760f21f4315970be122ab85e93618a4f4b294d0916045e55528a9f8628711021e4c688d2a4cb09d8cb60455455a7231a5483997626c772220bd2842a81698a0aabb8658b22324f49295506d2f4111604a928a1fcc526c1642849b1962ec51c95244284514b5276274308a323225492911032c7913c49461122264bd0ab324628308a10de1fcb71f57f0488b5192508b712a1191dcbb13b2d6418c500e21b97a2045a8c909a548b18e62765d93614229a5e8bea7a4942a4c51563245b8aa1362546284d8951cc5f03d0b09165ecb593b2f4338c9156314184b71f41844c41f4612dc204244b75742ec351d526c5149e85eaba2baabb420c2278585970be1364087911a5499626628a9b850947554515254459f)
(k 7 14 0x9d8b08348fe3182721faae26c1f43245728c18ccb4fc1fc889561390a12ac910d620c2845ca161423984897611a1f45c89e21655c5d83999613a1423987e9f96e2fe13b16eaba7e1065e81c49132c4d8c517c18a2844c9964ec5e85094f17a4ec7f2ee26c870ab14f11a1cc5d94e5742544197a4443b832d4f21c6f))))
(br 92
(br 103
(k 7 14 0x1422ae575550ae89b2445b97a17a284830834b420c20d2512255ca1841aba08a9e84d0910a3966308c78b75745497aa784192527a8885a92d1250670f61d446a8eb58a19220ce26892a7e9d8628bc8b511a419771361642caaa8184a14b41cc2fd5516e2a477245311471612f42453b2c644527)
(br 95
(k 7 16 0x2640e4554911841a54705613c27a4c906091252aa8c6a8e09e41a8a14f29c15ca11cc50c53cb0a8ec981cc7b03daf6302b5a9e42d63091181181635474ec1f41dc9125c24485a4e10e0de2d48d12232c119184269964f4990cb254889760bb16edc9510b5aee4b45eac61760a74fd2d17a378a2a462a24f561151099163246ae8a112ed6aaa12e2ae5d93d51d31)
(k 8 18 0x4ec4652d14d06917321c9b8c5a4a20d2d2864f45349e9422e6ae92753c51460a222762ec5548123625a5555d2620b22d49492d2852f04b1532ac7713b0ae0ee1a45d24e2840fca308d0ee20464815c831925089e25a24e9ea16262558409310e637a7e1760b418cc925a17d05d58d6125a4444f12202d02d325632fa2447f06103b9223f89394f13c4303f8860821688317c27e2849690608153c870830fe19c57122324559360fe1969889f93132433826ccb13230448a9e444938de4b825c8304304324420c7f0a94bd4512f49c14e2f83d8aaa360fc0c2a99962628586f20c13d4707d1061525e8696854f13106d6845449e9066484c5634ccb7)))
(br 147
(k 7 13 0x50a7e142464cf0cf13b26c950ee12a2849897e0ab4fc1429e97ebf81c4a12dc50c5086791126c2853129c48c8885a89b0de51ca709125c29c3799217a5b8fa23217e2c29da4a4c4122928c5262978a1a8a17a2c29d85f12e63cbe86f1922dc998a14f487)
(k 8 22 0x51d79176a297305d8b3952a69b73021810fa1cc1c93e1fc979232f416425ca11922cd2d464a785fc58c97a6ea293303ea9a9f94f5845e46289d13f29eb287f12e12d7044693914619727d7f2ba25c4b54f51c5e451cc51666782d54718a286b1b1e30609a4f99213e29c679474452506482f98a284a90f263c4b854a9e0a2ad65487912e678bb4f429c2ec1ccbd0991ec3148108117c28e5e9063240e24f8ce17a1744b4a70ce13c458ee2ac4945392f21c3146492e548978c92741924f88d1325a85389e82fca7192bb85a8b768ca107717c0319428d95517e4f4284ab29c1dc5f25a2ec5e8862ee16e5090634665825d3714e4d84389f17e2dd2502ac648b74f4a88975ccc086113a1322f56514f48c2c92d1bc2ec2ecbd25e25a6582f52d2fc2ec5fa8e27e18c4f4cb17a51d73037a8e2fd231c49112d09b922aa85ea322aa9c87318a0652452533d31)))))
(br 133
(br 103
(k 7 14 0x14e2d444d5514b13f27ab18a68a5a7a5745e9255544f42dd134e54f0832b28c8a289c93b28aa785ca324b52b1550c0aaa4ec5ea9e4ac5551916b05c92265d712aa96a622aa58c53d2b29610e302aaa622624ad191314e52f181296575090928479222e5690aca4a4245c93f4ac4ec5ea7a4c527)
(br 147
(k 8 19 0x9297f29e51c9e854d2529e2cc3053d5cc285231724c417c29c444498bd2962cd252ea5849891e1265c8a12dc23c888de24a24a43a5e29e2229292b25c1f45a82849d931584a74fc27655cae84d5595fca792f494a38a10a7a4aa689c85b92213a264539256f45c85c9574ad3d04c83a8b717a2a5af49497813a4f4bea4ab8847a760ce5e8b551c2e2a38b29590bd0b2265390e22d52517258d4f03b8ce0ee9ca260ee05396a3e88f494915cc0a127ad792219c5745e93d26a2dd4f2c69889e81223e8714945c8644549a519cb498a2841251d44f44c5cd3127ea385a94f24a24a62ac6a5829e98a8a4f5232bc5cc2e64894d4c4272a795d4f419c3a97f2a64ecb184788b0b51af1dc911af4e4628574672cd7349459c4c45e84c4674949eae65357d2562762fa4ad3928e244ba8a5aca18aae98514d222898b90bd15d594928b72769e884a6ab48a394548cbf)
(k 7 19 0xba8a3af213d5845a83ba9aa589885ca96b58a3a7253c2d45096e2aa5349d89c8b9232c094e13d12a2849125a22c5789a94e4b8172aa8bd2962742e5731792853118a17e17ea58731523149892b166928a582a4a72dd190b94ec2ae28a0952e4b329ea38a3ac618d2527e4ec98818c2e53f604a78a905d46368d3120c554538a5a7e63c910e494e2c292a5608314eaa8b72ae51c0fa3a96658d5d1550ad93a988aa92a9c95e97909)))
(br 137
(br 103
(br 147
(k 6 12 0x2dd3314e2d4c09110e626c4f488a721424882844c8b54acad8bf05a896518b39364e43d97a0629569586313660caf)
(br 155
(k 7 16 0xc69550c082d45d584a10a14c4b286d0a13155d27228a4e85ac4089115546c5d0e24c4284c51550ab29618ac0b1a4c45ad7d0a94d45753b23416aa28a5a323149d2725785649c97b2525e499aaa2364d8a3aba4ec265610309612ee26d9d0d2aaac793b0910914e4278a92bab2ad62ee5a97a28a55511141048ad652c9a9321112a49f94e4e53d)
(br 159
(k 7 16 0xa313e17a4e8b51551364d49e9420de5793329a07b17a2bc95a8e46ca58ab14717a346c796560c494a59692829d8a38a58a926c5593b15ec3826d5506f264b293527abb8ee2ee2f4570a9073152534b2a3664c285390af4f4a70af0af09e8c63b856c7714e5ec55b060f62ad8f244296508af20cb7)
(k 8 22 0xc6bb89f15d16b2bd671691812ca5755527a494b7159099af621d5513953446d412f4326b289b1562aa2ad8129c23643a760a121c0cc9d95e09c238bf16e29c1bc9b0671330ec2bc4cd3b2d6a58578872f4b18b585b8b295ea58a71194ec4f59c04d9322aa3090e5e83385191b08e1d95e0e28483997e1065a89d94e4f82bd9b3165ada302d94e2d41221d41184310619c5b89f0a627a35ad663c3065551b11b66cb194b16e1995e1322585a8f63020f621c52c8f0aab02db86e10652d8f08313c136b586b2bcbd02b06e2f28d93111e61d3b1dc1610dc5796b2f4336a589d17ab293b4ac1942441b4a72e49e85e93d28427a5488131418a4d5412c24e96944547))))
(br 147
(k 7 18 0x12b11117ae585952b66c5d8961421997e18c2f835819a8e47818cbd4fc1462624e96e2644d8a71bc2f421c332bc11e1acb760c28456cb727e3d84f4bd2ac5149c8b395e17a27e3d89eaca2bd4713f3242525d96e13d262578c94d523)
(k 8 19 0x1041c42ba3183097a2747d2220c64f4a127c27c5511912a368690a92e44389e899ab24a49a86586d48c4cc36aee3f85e89f3064a49e81dc4f8fe1a56b0f64aca39060772545f0548da17a504918ab26abb9334fc16e22d232565dc18d4b0a3aba52d3b15d13d48cbb8276aea4652c8d9110f44ec4f1314e45749c8a78c546ca5a8e4f84f52328a4949a97129a07719f2dd710cb5341ec15c3b93e3020e65a96e5ea8e1252965e81e49f2eec68b2a9a0f6318539472ae5d4b290226a91a769f8338574bd0ae8fa4c92948c27291b024d419d4b12917c8486909f18a2449892b4ec27a3e9311425b81ec45923574a5972b597e27a16e2725588734e63cc084f53960c2f69195252c0c62526588d035a7ab889d17146c1acbd0b52129584a88d1225596eb593b4dcaf)))
(k 8 24 0xa68534cf51c51d512ca232629852f28d95708ca3652cae9354dc51d250c94fc1322e4aea6e15509929a2d42d53713724a2d4bd51c418bb464918b715d12d26e504bc9250bd4fcaea8e5c4648bb2e42849146c15546d374bc15e3788d9434449e936a2814e4949f8b925e5757933cb996702bc5da8e27d3f2fc4654324612516a1f4af0af2f42bc2d45c84e93267a8e444488c92465753727a9d9630b59232bc48cb928e4fc9985799e9894f01474dc9f96b514398a91452dc918bb25e8c95e029d4724a678bf2bc9790e14527e25ccf12d4dc9184b537444236aca5e27e9897258c9d94f4ac2ec282a3a8a136649391224d4aea4e04d547276ae969494be857a5626228e62815e6798a34e51cb955409496e57aaa918950629792e609951c9d95e32c51d5b5745ba4a4cc2542aa92816e3ea4aae85789917232427c7d314bea362a58d025d8d2352b4dc51d4d24e4b509))))
(br 132
(br 146
(br 133
(k 7 18 0x16e6b8a58cf55c4686b9523245f8a31822d44b4b994f19251c9d833cb50bf4ec6482c64b8b933d2d0fe29a584ae89905ca5a3155514d4ec5695e12e4c4568aa95e51cb70b735d4b0a31ae54d4306dcc99a7146a3a5a2caa697b19253c2caaa8a6a8e3246ba96aba3e13b1554c51f28e324b4a3626a15e29a5682c2a6a8e134bf342234308c519e16a4b8a38ea16ab18b195618a64a964ad27)
(br 137
(k 7 15 0x93812b24d272761ed470b52aa6197e0b52fc9f05d97e648a705a8bf2aaa69830c51762bc872dc11f3124d45d96ea58af1772fc539562ae05da22648af49d690b288d18a29a4e89d8ab11a2fcaa8c52b42aca3aba0ad2d4af52ccf)
(br 149
(k 2 2 0x4fc56537)
(br 143
(br 150
(k 7 16 0x26d472d60bb1aea384f95ebd8234af1ae5482754d17206d274468b51066841c56554c2bc15eab8d658c9f8cb9225ec4d87b09d2ed4702555318c1854d0e21c96e3121aea986b8bb0a9b124a8ad17250cb72ac29ac4857a8e0af2dd531726185482689d2b4cf)
(k 8 19 0x2860bf2ed472ae28c3153102358d4fc5ec56afa4c428eb2a9a57403d97662aba534bca86aa93b0a90ea1ae5d854cc90629929d9592fe35ca3aba19e134a196a19218533d272e65acaa88d06d16a55c9385a88d2743096e13aa18b9b4aa680ad274b51565fc64a4e09d24e5a8ad1725b82b5271340348e24e922194bb12718424e4e86512254898b4216abc8bcb4a1562a4648d76257d52c10613e568a30ab5744695233c6b856435c2e8ab93e2aa5c8910caae828d5d6341ae6298d2b41ae2e89f5f44695209a6592e0625f8c684689e0ab52c8d8cb15a6285593613b13d7b0612440fa4889d2ba5b85656b55c938bf2bc2764e88d19d5c45c8ad09a684aa8750938ea55dad2d537))
(k 6 11 0x27615517d51d3533c50d572e62aeb485fa9e16a5b82ae57a6a17160ca38cb2dc172548b713b15e2e44698a304cf0a593a1d4b54dc2fcbb9472ca4ecc9)))))
(br 152
(br 93
(k 6 19 0x23e19622e5751f2765cc5794b17e27451d4d54445d2d08ba5a52c648ab13e25a48cb92a4a193511f09d2b4b7022e8faaa4d55d3143148f9ae0bf53527)
(br 98
(k 4 10 0x26a03690a8b8af19e35d552a43e88d)
(br 87
(k 7 14 0x54b3a61424ea68244b551c7d07d4dc2ca38a5648c2655501cd9d2d49692729a29a4b49d2465e4ad05f8b71c4919ae14b42c968a3855a562ca51ca69531651d5550baaaa4ec5f8fe8f85755546c535271474dc4dd230b735cb9)
(k 8 23 0x2b611f2b4ad8cf27465a9aa59232ea296a2846d4b55402eadebe865a9a4ed512f21284eaca08314d4d49d26e514aa8b20fa3a864a5a0aaa2e5389a0bf5442442fc9d19645d4d34227c3a9320ea1555445551f2764b4bc95a32845c5385694d33d5125a0cf4b491aca22e3a83aa4e1355449d94d1321b44692d2fcb904e88d10b22e969560d45384109a11a328ae92d48c45c4695a15523e28e4d59d2765343a95a5141d52d2ca5a8a695525a1025b8a8a2e6843a99235ca90c908d179172308c9674b286456529a11456aaa15ac284b4b92ca1042e8ca2aa1724dcaa95a5a8a885694d25a8b8a6a4e1842b5a116533c6b89a15230c7504189f1ae2b47116e3245a88f8fa4e81434b4612a2548bf0a91222e4bc95a14d5447d28c97))))
(br 98
(k 8 18 0x2565142a4b098d26a1415148f88db1a1649a95ec2857b2230430491917256594a2af216151425c9585f833d550bf51c4fade24628a9b92e5789d16128c9382fc9584d99248d5511f1568993527649cbb123097097305375e58d2341234dc2fd132ea50c2fc41842cbf2bd1f13a28c9d8f206b9170415e4b0a6e4b9521c4246579430cf2a5350d70d745c93935324ad018555d432c64a55545c5782b4bf0ad48c48c8d9822742bca31520578b925c568990f223451cc146cb099e2aa585174dc324918bf2ec6b8055a824695e2b44289919215e5485ad4b2c646c2bcab91b1529490b25c2ae549290d752c6bd6328c504a391b50d5504c88d5048996723658ca594f2c22aaa389d2ec9da3e49d5d)
(br 92
(br 188
(k 8 19 0x3a88fa5208faaaa8855d3f28a858c113723e2aa2aa859170ab4443923427e85aca2269aafa50c06052345ca917ea18679472764a4a986ba461968ba6e0a8ac250c8da6e4ed1f11f2265daba055a462fa8b82ea524444fd8d302aa89bb0a67415e3683d16a674c6ae2117545691555d4b0857aba16a3a88d85f96a28c889434d4ad1431ae22ea393329e0be92e35d572de2aebd94f17b10b554be98f52c998a585c4b1a96b582c6b5aca9f8aaa8e5b89f8a384bad6aaafe28ea18b28b5a864cd751292c6aea3e1955aca38bda2e4ec2aa8ba664ac88a6e2aa50d231234d52d)
(br 200
(k 7 15 0x32c4ad0b0ab48c8b89191728e0b748c8ba6ebe89682ec64aa22a496a3e4d409a8da6e44d8d0859434b442c8d1ae3a8dc92d0a18a30ab16e57a965d452ca1ac68f84dc45d2d146ab9a56744b58d0cb14b4b4bb4a442c51c51d0b0b510b4b53f2828f91326ab2aaa18d0cb11b47ca1a6e55d552764b49a9272265955d)
(br 149
(k 5 14 0x16e4fc6582358d47cb28a924617e141444a9a3e5957d28623e9691313f0a955c51a16aa927)
(br 155
(k 7 18 0xa288d89f9170a909195252d3f2b45f47d11b57447c5751b1bc2a58d54415a548bf28c968654af2ae50c9196322e31a999134a428e47cbe92354450d2d2d455c08faa25198d2a46343d1322143eaba252968c20a30a96346baf63aaaa0bdaba2d69692324e50d2928a2aa3a9853425f4c1)
(k 8 22 0x10b09f8a3b1a5f431abda822a2998a3a16252a1aaa0da2d5650a88ab5555d02dc3a97d554c6a164cc59527252129555430a1a524eda90da8d716ea1a825454d0a8a8213f51c2ed4318d5049393b2fc5442b5413425a855d555759d1553251f013f50cb50a94cc94a3e5743a89fb1a16a4288fa22aa96510b094aaaa1957276a694545c674aea462ce48c1528b8bf05a97d4fc47caf42c2fcb7055a7e678534b516e2bd3314d19e21cb392916e9aaaa05f91f42c54aaa23e5b93514133d9d14b49d13016e32e94a96a68a5afe53cba82a4b8a9aab85ba8e28e5d82dd812c69f85b8972a6a1a3e16e99935246968504999575549a88b8444ad29aaaa8635d85)))))
(br 56
(k 4 14 0x2fc9d15648cde83134a1b4ba8552ba0f4468a9)
(br 188
(k 8 21 0x117051c9716b2acb718328ea184b8af17e85a3e48c1b425c918b52a45dc950921749a91105d9434b48585a8bda6e1776b4a5b720dca962ed1f4b4a90b74d5290b50af1b42502d54717e1ae91b5a4d48108312e19e2bc3496a3a95a19e47c8b9111372545f881026e5496e8f9430b74ac4f8b32462fc2ec0822e9232442ec3d0320a412881092568b54b425c2862dc4a45d29e8f9354b4c12342fc42d1719e3281a445c91a6e08935067a8e959115f42ec6082bc2bcab16a3051f046a3e8ba5a5f4590a191f6e43a9351374a55d06b91f2b45a8c11f555)
(br 200
(k 7 18 0x858c328e58ca79b531a8f83c82362085d8ab192a0a3e3058d2349a855d2d09aa5a54a6e11f4a543091aa22a22fc5b8cb2ae16e35d2311b45c5aa6e42c2d65055126e35d4307517e2dc2fd3544c45cb897726a51c46d9d19d26e35d5713763496a525682d5511ae47c4c8c10721341ae56a523e88595328e2fca792322228e8bacaaa89d)
(br 86
(k 8 22 0xc093516e0b51cd0b05395e50c9b82ee9ba465ac67888a2e2ea5dd1f0af0cb1e42088d17616a11f25c918d254a521ae2162e2a1a3e3a83c8a925211f3253303257b2a451854923256a8a6e23e5db1aaa86593b013d4b2d51f1430f660ca90a93065785793b28653a9a15226e55caf5756110b14d15e2d4468c91525d4ae95108f88891748d511334a41b50b0b521689aaab0b3a05d97e2a5550cf42c6b809909915241aa24b45042ad5125412e858ea0bb2c6c6a52aa8cb104346be82a4cb634969750c92c22a2584b55fc2c8bb08420c129228f8c69612a24ed850aa952244a8a9a49c28212647c5d9112fed695b04aa3ea685aa522455525aa19350918bf10b2d42c254a522ec88aaa2444ea26e08a68c91521221762d4192b0815eb0a6e3a888a8254857a5216a5baf611b2969ba6a0ea4a49aa162522d543554d08648a9275a9)
(k 6 13 0x44c4dc8d22e04d11a548a698218d234bb47c504648bf0c11974dc2bc2f65ba3e42c4109b95e3e8cb6345049baa2e088f811a5f91f12257b1a30459089b1ad48859432521811058d2ca48c2dd2b26e6a52d)))))))))
(br 96
(br 137
(br 103
(k 7 17 0x5e4272ca86192256451c959723148d815e5c89124e9e9392b2a082ce2e94f4dc9c9110c6a294d0b92d4a106549447c2687517a11f11f22e2e8488b72f57b22216a9a942aa8a584dd35053314af08fa964dc4acaf49c244a32ac1cc85892a360e66293b0b51fc47ca5a4e5f85783393b4ac9e8276a3a9a2d64ed8d0b94f475099a8e16a57afe145047a4a4dc9ea8e3a97a0a151c5e9370e64189f851cbf87314e2dcb595ec791755519)
(br 95
(k 8 21 0x31a5f56f16e09e9a84ed350a72bd5d2aa14b55c2bc4f31412355cc54e40a689951d8f0c62ac3b8a716e4999307316e3145791b28416a4954712329d3b12355c4f4ab8c52b29ca7e14f282628b7a6a88828c9fa1655ca083eaaa1dc28c1cc7d1252369f8b52dc5645ca6a03b8faae83ea6a26aa08b54dd1f05ca3e55c628a72ec16e9c88883d8732dc8591928c1dc8f97b2ed17045d3d2ba1b46d8c555c2bab095e26e5044f4c535a9c8628a11412e6a28abababa82c2aba7a5757d02644315ece94b15d315250b8a968f8a093924a9a854d5711951c2ed1714b2bca0a9a44527)
(br 91
(k 8 18 0x244504bb27223242c554ab1192ec2ed2355c4fd7317f4445ec42d5753c4f4b5855c832729f91b05047d57414235eae8fa504629232329e89ea662325a9350952325e95e2ba13c4fd3914e45c549469b82bd1b2964e499842d3f45c52c398bb29eb9852c99a6e8885d91ea3829eab8559232bc5d42eab994b13c15c619332bc4783e8fe508258bb2f53d05053d2848c92507f2223e8959174cc6d93a08f15729a4e4a14f44698516a33ab0a522c2b388b81b4ab2223e9231761392ac8895d494c549c27a3e92515d26aaa81f53728c8b8bb05c98aa084dca092715e4cd3d1414d414c4d4488fa46d55284618998bb13d28cc904e55526a574a12d51f)
(k 7 16 0x2e4c49250ab0559769f9331331f42eca308517d190a91563f8559362f6a78b18c942c28e9e89289c8a089d4957332423c9530a2e44d4a6ac2169324a295d61c30d3705ea7a4d52314529a2ad1914126e2e4275192d5270ab13d6244ec55a6a5ec51cb521629614151ca105e88fa969292954c2f49e94d4642ad0b1b60baa7a3154716a2ac4f4aea7228a5d93548c0c35f4a11724646295d26a36d3749caf))))
(br 147
(k 8 23 0x214509251731631422ed570509929d89e9652c64ecb917aa0a2e52c2bc2ca8f836992a68ab91f07507528e8f8bb2fa2dd4d2e430c5baea23e0bb45d3d7442d213ac8a9a624be9756a428e5c8bd494095534be9922ec92b2a186aca320b92bc678ab2c231412253850a2e4fc8f81f4a72769299229614d2baa58871725f5252fd0b03782fd610bf56c9e90b2a653d471225c49ca2e57451d4b0a9a2e56cb397f29e52ca19712724acb503ba32594ae93d12552cc90b2ab650c9593916a232648af296be9735149b828e1361f53b0bfaca3249d8bf2845ca7a55c0fe5097a12e2e4c50a194255c628b953d1715e145594a78bf1472bcab8bd18a859370bf9611725d85eaca282ac87d13d324584978bf172274bea8e8c812e2ed171729e92f16123c538af0b714729d0b26eaea461725a49c8bb2b25149b9234d41564cc9d18a4dc5e8b924628511)
(br 97
(br 145
(k 5 12 0x28a9f93926627ebd89f85ca8aa18a1a7608da8a3f94f4dc4fd1945cac8af)
(br 139
(k 7 15 0x2765d88b0aba762ae8c95513b2ec5b97313b1575ec9fa861252729da164b83f84b8c914250d4f19e8d8888b50a12ae47cc911108f2ae64a7626e4eccf0c92ed771a31250ab4653f11942c1569289da322e4bb0b70abaaa51d3f14722d5b15b50c4b51b11127e4e49d94311133cb7a6ea284b8a74cc50c28450d3f1515bc4dd4f554555610c912e5ec8592d1669289294d1975551f0324972aa11f25ca94fc5d8b746563)
(k 8 17 0x6789b84d2855544403884aab212e538ea0ea5c99ea387d2ce1fcb1a3227259d0b04b5632b24644b49e9412969595524a4dccf29e2569d867a669f8888298b702b4ec4797727e0b72224943b8a5992b192e3e89b8ab1a42dc50d3d244444cf0418a8919286575631764b9721922ec57a9e02bd574b42bcbd14d286da8b713a26a3e8969728c86d4950fa275610b5a5a9b92556404d17aac89713a15e3ea320af26e8c89133c4b4b927653c92a360cf0b725651c51c4a4b74f5634b451c95a3215e928c942d1f)))
(br 92
(br 157
(k 7 18 0x47c92a3212b19e1f4928874640fa4951928653ca092b2fc15e9594724a33c975342d52d14b2324950b0a387d26e8ca7a5740af1f51f2564b485a222ba236678bf29c51c678910cf2ac438bb0a0a86464bf04188d08d2ed19222244ae888a821362cd2d25d171191174f523)
(k 8 18 0x11b6355524a4d4be94d11b0b723e2a25a82d51f4ac134a74b49a92508b14e2a25aa9a11f634b294126a60c5d11f11f5347d2fa8c855c8fa9a11a9280972d51f26abc8a723227e978b8a8e96a1626e28e28e5f8850732dcae896a362322fcbb12d12d1222ed3f0b71fc244bf1064b8b7846cbf25a2369baf65951145c2dcaf04652d10a3a95d14307546c2549745c58c671066786d8cf4ac1cca1a5e2564bca38929672328b84b97e5cc51c5ba9685a8a22e0992fc465175f4514aa8af2eeae8b788ba7e42ca592b4f45f48b93d4dd230ae94105795627a5f94319e495552664dc2a29ba5a17933d2b44450c88a462d6544918c513f58c4955732e151222494d09654dc628751768d89193d50d170ad89b8bb5eccba2e28445cbf2823149594b26ac68c996f2ba4d54d08f84b91f19e29cbf15245cab9474f45a94d42d4f))
(k 8 23 0x11114e09a28e8c88c8418fa4b4ae92e2321922ac998fa4e84188c8ab495790970975149512d33c4b46794228e2ecc505d92e61cb7a7a8b8166a393f18a55c33d450bc91f2c6a592b4bd0b01651d49b8b50e667a362fc0b299e8da8e4f54b10a5bd4525e26a8f8bc93725e47da910b13b46d951768c811a8c9952fc4acb70d224451d0b48c27e27a8597e33c4e4b8a3e2464f53729a50496a9e09b8fa504919331769e82fc50a3e23e5e92518a4b54f12d13747d6313713d3146798524aa284a87523e5146295d2768da2257846c13733d2b12d11b2f54729a2364dd3b25e8c891a9e0c548d1109d8b1a5e33d1905aa5e2fd2529e8582ba9d9372aa5045ea4a4651f2bd59)))))
(k 8 17 0x2bc0da5c8ac95728e29c2e5314bc4ed4546448c910af2dc888234a6a9e58c9292d28a15a08509f1632446f4b4bb84292d5555112316e54892b1250d3109729a62a2e1110a7a5a15a4b55518a25a64a622d25053b09727692a2e2bc4ec5ba324d80bf565672e44c4af0b914d59d3b2225dc29a9da8e2dc9289129e8f82f5232821113255524a0b94c52d09692e5a81c51904fa9a28e968912542dd3115a12e1b4b90b92d492a3e6189a84d49f2ce16ebb85c9861dc578a393b2d51f23236d13))))
(k 1 0 0x0))))))))

/-- Zero-based cells; `true` is red. -/
def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp

private lemma redAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 0) :
    Fact 238 (cells c) true 0 (Nat.shiftLeft 1 p) := single_fact (decide_eq_true h)
private lemma blueAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 1) :
    Fact 238 (cells c) false 0 (Nat.shiftLeft 1 p) :=
  single_fact (decide_eq_false (by rw [h]; decide))

private theorem one_case {q : ℕ} (hq : q < 119) {A B : ℕ}
    (hcl : ClosedState (q + 1) 238 (A, B))
    {c : ℕ → Fin 2} (hA : Fact 238 (cells c) true 0 A) (hB : Fact 238 (cells c) false 0 B)
    (hs : ∀ z : ℕ, q + 1 < z → z ≤ 119 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal (q + 1) 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, fun x hx1 hx2 => ?_⟩
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega]
      by_cases hx : x + 1 ≤ 119
      · rw [hs (x + 1) (by omega) hx]
      · have h := hs (239 - (x + 1)) (by omega) (by omega)
        rw [show 239 - (239 - (x + 1)) = x + 1 by omega] at h
        rw [h]
  exact hcl _ hn hA hB

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 w6 w7 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w7)) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) (blueAt w5)) (blueAt w6)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3.result
