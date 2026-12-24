import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H3`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 8 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3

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
(k 0 0 0x0)
(br 107
(k 9 26 0x5b85b83ea9216e9ba2e50c126928b74bc16429c46d591920b29c8164810e432428c591592b4164a122d3708b25a26e4e9411be534791370c92b5550c912a2d212a6492d244b082c9812b5251252729881e49309d9be60cc3853a1e5b9431565244e44ec3e8ad324a4a4a0b74951b0a10bb0b728c41953494192a4a628bab662837863cbb3423249895914e6289f1669581f45192d4ac5683e8951322cc4f91b22e4d87f24e50c0da2b4c54dcb112326e56ca998e2cc4593f2f60b327eaf8952ec7f12326e56cbd9531663889d24a46c0742ec4c44fcbb48c8d8b212a248792dc2bc5d92550c9789301fd232aaaf94325e16e8d85b8aa5892b050a6250c4e8790b493a22c589410f265898a72495270ad3240c72044a82d2bc5b8ab15a2ba48c8d9310df53456a7224646c568c22ee31c7111b24e0de5644fcbb4ac13a5d8b7146b48ab27216132aa498149459056896a56535492c4504a68df22e12215a3ea4a1be5055927212b56445d231064e5371e42bc49c9d1312b491849a6e25445ca31312ac4b453cad4ac4dcb1324c551c29c246a784592309d29c87aba04198a40a822ba5051d1794b53704e8584a751cc51621471bca485754729cd18a3a8218abca8626c093564c556c5da561650b75253728e56cb4a2e0a3a8626caf2f245c2924e96e2ec628a7a729883144e9430d2a49270b74e52533c0b34dca18952b626ea78df49c9191b2920af2845988892a0992554303893a5059d029c911765643684a93a284254b1574c5065a865758d4ad29)
(br 137
(br 104
(k 9 22 0x1520b991f51d2913d2a4bd91924e4f8c50bd18150c6280fe4fa3a13ec791f2ca2d61764fa8aaf8c893d13ea992529c60494850c5ea3a5d829d4547c15ea298a5582eca713917647c07b534534a34e45342ea5a579330c514d2eca78a6850a7257aca16b4b4534a389ca3a5790e8b85aca72ca0d2a39a107732494a7a29a4749e8535470af58c6491d1ec2847f2fe12d47c872869f828d471569382e69c8d23495e3253d51ca492d055a8e22e24c579931fd9f14763c28eb28595472bca492d31e378b2a66156a184e5472ea4b4a1aee0a6938a3ace286176594bc8755fc649472722728e949057b420a15946925a5241223a9929ea7e01f9995fcb594353463d9114d57493ade272584949491630b2a962ca9fac2176d3a5a2925642ad475d45fd5d0b5a7aa1a3e63a1614514327a27ac39652525792713d15d2ca2ca9e95217a469270af3145ad2929d0f0af1434fcc725a1431434fcb598e4645e97f2be53d4d26e45d230969764e49989c8bb48c4e4a70c710626c324a31392bc4b4579768585785d8c92668b8a721c48c579492b64ccb59372ba272a695f2a62cc47cbb24c2ec918c950431d2b12d17a48c42c934741429e93e6f814632ca91260a39564ea4e28e24d2909d26c505432cc3f84a45655f12326c47d7b1335244a5271324e8518af93a5397a15624e4998e24614cac8ab2be4ac4dd2928646c27a949234e44a51709315627a284488ea18e4689d16557c32a5494927211ac484e4ab5658d0a1122274515292f54716528227a5044f47951d0f314e7)
(br 101
(k 9 23 0x8f93d12b24e13d2dd4f12b24e4988729224e8fa524fc2ea4c469c4a4b714249d4d15a50c33aa6a4e29a49cc553cbc9412964e42f45ba865741925e5752ba5355f4f429d612ce87a4627a639370a10a095d5d4a78a9053aeacb893a7213ea6a7a30624c5998a27a3b857c43b1a2c49482b5550874951f0a0aaa2549296e10e9f84395e1295549298e14227c5697a3660fa0fea78a914e60d5f24a4fc638930c750c504b74f5110a189494e63cdb8991452bc4e53f045a9ea69670a6a7a504ae98926249c9f43c9b89e94331d2351c6142dd5511f44422c6295d093895554568aea9224e928a185793e2a49288b1a69ea22a38514bc9392864c50f2ce31d2326eb5806f29a59d4750c2869e8bb2dcbd8c7891981126538671472dcdc81fd475cd5f02dd4729c27c5b91b0ee4dd554a50f08727a6393347455412721c4f94f1272dd5551c5d925051d2350d3d0b12bcafaa617a16b1e5410bd0b71521525e94e14e1f829d5f24e12a57ca92865882f4b113a2cc9951c1444682a55f4f51105994e14e5049c97a8e84c85397a57c0f24f89d0a943c9ca7ab2893849d234f56f08896229c2cc8724c51c2cc5397a12227c959622be8884ea3a23257c934cc1fc0bd5e55f29c4c8969432824dc9396211157da30a394eca8a3ade25a2864ea9e08f2825b92617a286588b325a99a520c6122af88709b14e2c5290912a411694a461222a4258b316526c53837a564e4bd314e7)
(br 98
(k 10 24 0xa396747d4717a24cb32a6166cf88b0b313c5ad8f0b357c53cab0672ec34e599472bca715f4cc2cc09e538b329a18d4f2f22ceae93307522c8f05494e11e93a7e2fe292284244bd04597aa2a9e5b85e833a3e1765b8a4a7e2d616b53cb71295d5551190852dd2d13f21c15612252cb713cb795f25a16e4b42dcbd17c4fc87534574aa89fa5a2845945092d2dc6f0910832cc2dcbb15616c2dca123c156a68a684654d53c5c5530c95146dc5c54f63c8f853d45156255474e428c28c4e94d26cc297315b19446a523126745ba7e2322d6b2a5a29a5140d65b85f54c515bb16b69c22c232a99022a47b0a7aa647c1f0b729ed58aa94d3826ac598ce0be478bc97311aca82b4328f24c48c8c925a51aea57a2e16b47c948a182bc575ac1ac5c46751c47c5f18f23c50cab29a27a3794e11f4e57f1475bc07e9e9165dc4b56708b49c262bf93d2de9982e25396350ca688f08f2dcbf89ea729f82bca6ae61762a6aa936127524ad14b14d0f2968851428c8575551552325cd4d09b2f451d1f4e51731c17f4f428e5748b2dd731562e6ce96f06496b0d6294988baaba5b96728211e4c52704795e16e5e969145164288ab29d6506713714d11f4f4b9a8e27a16628c459265389ca5653caf17623c30215d08d29c935cc529162cc1454f41955d29e2bc8b14f27a37aca06a294a114f28e2cc57d3d2aa1164897a5b82ba504a6a7a4ac930a72f45e4a10a72d653c4f55d03fa8ea695e9185995f18128a2f45287d15e47d4f2ad2943c14929a575170bca2e4f5531174fd392be56428c579173241229c8a929216e6491955425446448a2e19cbb0b29220b72bc49d7322e47c2963398e29e5e8245713124aa7225a2629cab208b4e4831590814e49ea921262e64c5550f2548534ca9162925555913931c4085792327e548b2146126204b73244b445caf2ed0b026d655e4389a92664b4a489327aa0896a566f85395525622c9982aa48aea2862c57113d4acaea822ea878a193d2fe5046349e8559412e25657553c274a1933143524acaba2f22a4a4acaa382ac9e8810ea5085e85e95e29cc192229e14f284bd266948558bd13d266948f2505391470bd0910a72b25eaba505390bd4a45485041e48317943cbd16314e94aea918a7941246244aaa2e28e08b51c51420c48a8e5e84593a5489ea8215f1069e94f25a554a2917524ac8b2a3227a2ac16848853956468468a392226c29c8f971284bd2b221d3914731a17a4095d2862a4af85395d282a996f14747d0f05153727ab189ea7291ad614e13d29c6998f16e2ac29cbd2562ba27a558a721e45853a66a3a3673925)
(k 9 21 0x22c4a85589989f274d30a313a4d88b95e15e27a4d84d93a27a45822c9ba8e1429e84fa2e15f5652913d48ca911f4e4a7027c45ad65384da36136a184d95649c274a12c45e423a54810a2789153c3f83593e43d4729c4745391e07529c9313608b14129d3d25a5882f430254a7a4e48c8b129c2c46f12627a4e94213a22c19f51c919452964e5790bd53ca718726c275414a4b70b7a660fe27a4a4b715228e939192c42865588f15224e58a3e07d24c9b31c17629c5e83f8a924e94a1e2525585da2e22e638b281bc474a724a8799b15360ca696b2be9e941129142a393325a45ca496e016e4a88b5754928e1dc162a48faa297912715f0a149caea524fc03393e508fe24ca088f0bd29d1f09f22e5d82e98eaa850a3a14545c1623e813e26cb15151747c498a907f16e4585493a25a998bb2b427e6984e8a916ea38930a531c2dcc91172ed250bba3e17615f2ec558af97a31d1f027ca747ca09251166993f51c53cb74f44f4509be8885e8bb1920fc5e87f0de57c8e8af29ca10672dc176538538ce14e3787f1362dc49c51d391922ed4f254055a3e2654723a5385797a3244d8b74c423e3383f26650d3f06115e568538254a71428f90e16e0e29893f11f1a64a91e4640569465799323a698578bb06515e8f857ad61dc2f8b58fe4fc670671764382b44395e5e8569925fc47833896a3a3245689fa3228e5549699f5245e4a497a5ba2e13d51cdf82aa5345a53d06f6043e8fea3afe59c4e45ad655bc29c8f08baca52527045c8c89515a52d993063383291e2962acc394e14ea189e88f34c1bc4f47f13322c0a145c7f18461c932dc29c284b12653f0cc8d345c558568b126419c968bb29c29d3d47cc742c08313e2563c9a626420ca90692dc2a5531334748b9192740b75d49d2866248fa5228e2dc34d39087a8e34847a6647c2dd2916b2648c94e25a4645b845a1e21e5e89487910a26c8c93e4acb139cb3))))
(br 133
(br 104
(k 10 22 0x5241424e4c717f2b65556715b2cc8f0bb03da86568b326c30c9c896976418438bb99e26c50cc71432ccaf057aaa2aaa792d2c62925d85295a538a9897ab615aa782954f2b61f54d05394a17659a5a0419862cd5515a26a5dace8b852c9e94e09d25e4e55515a4f4af12f27a2cca11434ed0f01dd3f59ca48df28e29233c9aa5e1472bd0f13b25e43ca48ae15a10628c4a8c514925a5d99e272938939be1425249c90e176878af04ea6a8b91e050cab1cc8e93915a48cc709153c5181c8692f459c638b397a5d89785f55523a4b453c5d2924e4b9a2e22ec39232bc2ec489be4d84e96529e0ab56c6651706551cc714913c665270524c723a4f53f24e50dc511724e28e57a1e13a21ca497a5983f8bfa2e2729389ea1e4d445caf1592d62728793523661c4123a43c9c8b312649d3f34e0ad4fca591d31c12d57ca598e2ca31d4d15f5ec8785797aa389f93937c2925ec8ca9a4b48e855a6a8b8ba8c3a4e2f431c6b2d611e5ac37a2e0c74649506f2d6678afa3617a878599462e66f8e6ad9230c78549162d2239590a11cd0f25a0e66396329234ea389e9892b2314a4a7228e1169185530e5d49693f37d431192aa10f5949aa7a19ec786d15a19eae94d17337c0992744dae6232535650da29a56a2e19d15aa695d3724d4d48b28d24f4cc9790ad4658104906f2a44a99d2ba2b4a586952414d214aa8d2264a589b26a5ea9e0ae0a130c968bd12d15c390cf13d43ca492d48c2645348e92d48c8c896837d2d1ccc794f2ca18ea4ab22f4ab0c712d48c48c6922e68453c91b1e2464c843d595f42156b17a18e4f4a6896a2e2f46fa8e0a8215751164389e91d29a4b4a497f27e2aaac861ad62aa4b49e8bd23a6789e97f49c2ecdf0df27e6389390f2ca2f4a492d48c4b04c97a9a85e8c724d6729d3113b05d4331991cc3d95d122638df5cc4993f2c628c14311cbd95e59c939170aa89b5dc5296715649ca38529661668b85d91ec889495912d28e19c51d5912755473091152b18264bb0c4176c895568c554ac8ea0735644c9892b4234568a511cc71c411e9e857828e9a95e2ac5d847a7ac88e20e226a1e12f0aeaaa1555dc5f49a89914a63b22a190f1c45199e0565472bd550c94b431c5542bc9b25a33c2ce43d6301b9366392708c630af18e358628e61beb985590f2cc33c57946c18a18710c709ca861d8ad26c31c732e60ba498a310f0a39464e49f9732bc638be4881d49695e2346f86f92618e18e598fe14631c8f21e06b2bccf1942ac2bca316628e8789a99e4a424c7d2f55b13d13d2cc32a2cd3d13d5f4c717a17d13a4a4af45c46c9e99e3222ec2457b2fa2f6a38ad192968988cf1954f46397559416b31cafac61cc499431555dc598aa8c72bcba91b0ad2523252d13d51d5d14b33664c4f4ab2866fa9204d4bd2bc19c528ab15e2625d99e5194710e30664cdf18e1362f45d88b99e17c358530a359c28c8f0770a32bd0f28e11e438930af13d664c758c15a12c9a89b12d2ac5485594a63852c5598e49856a2e46c4e89eac618e5790f5cc0fe2ec1d44895926cc70c628c878638bb27e26c3195e0bb5744fc8721e6783e91e03195e3b8a317637c47aeea192a0492ec6f8cf12d14711a4b4548911194e49331c2ec6395a21e30210eb393f2ec6f98314a33c2ce968c08ce464c709eaea1be9691b12425a64cc724c7308725261caf89d13545c8782799e24c8d8a915a5186787727e31caf03494650c499350936a49c97a11a2f45489d085126338ab13f13a57c21d3d25226a5e8ab43c0aa8c8bd4e4b329d1f)
(k 10 20 0x5b8cf04799ea684a9394f54f0af0ee13d29aa799e19eb785bacea184784ba5eaf85253929c13b4e429d2d33cb18bb15a09c8b7554cf0af2b45da869f829cad95a2ec9798e2cc29c04794a1dc97a92a68a694210ab18bb32a664a496f535652760b9b42a693b6f54f1656b41f58d13f1894e41424e5315349da8a18d14d4e4af2769a858d651625c4162aa84095a538bb4b44fc34c1648d4e41a65795a15a5485397629a589668b808f644d19830a31dc50a9e4185b817cb314a4ed4f2d6ad85984789e4a85794f276a182858330c08f07d1248111a10e568a32bc28a5349e9026a4ca85788d3020f4c7a621844f49d0fa428268a53021022945b9895144e93f31e554a11731425894e8784d89485f0ea4684d0a927451c254972b6878418a31a92cc69b0e14693851c38a1e0afa7a58498a724646492a0ce8ee5792756c4f549094a1eaa85e825cbd2442bcb10492521643898e2924d48109e931204a489b2ce2ac1dcb33255d1f42329e93f11e49c2bc2bc25c4d98e2049a8c9574097125a910e31c15daf2cc7d5ac1dc23c3b92e6792d12919d2ca56452947274464548bd6344e42bca92324a5450a92321195d5352929e89f95a13d4a4162498a51025c4285294e44e5351352e262494952262ac82ec555814f4ac93951c4d4ca9892b2b3aba27a2c427a4a8aa98e949991021311f4639229e8ad17a2ca4095b4e4c489e965252549590a9102634ba96546443c5cd2932227e438aa93d33c18e9eb5e10f4c4bd4d414624c951662f4564c7091262d39474b56b07714513a8796318131c20c1364a8b31645557f14558498ab21425e881129031c911261e9310e62f456a7a26a4a54509f95aac95228a4c58903ea1e21e4e95f0ea1b4c688d0834b421cad4658729c4645c4c919d2740b14e59530e56c4e4d08d499251d5515259430a9cb12352514a4a52ae84887d28e2924097a2c24e44a4489471924e864b3a0ee28c2b65786d324644aaa724a55d18e2ba4a48c93933c64453d190e211e6482ccc956c5e929235350d588d20464971171554ad0aaa96312a294705799251d352921365cd290c09454649a93f28e245654b5170c19712725787b0b11cc13ca194e22e6494718e2965d89313d15215e9c94312d1cd730a91925cd9314f12a0f23b8591922a4a337d1f))
(br 136
(k 10 24 0x3ca3e4949509492a5eca184a93a9590f09545cbb08b9764aca90b71060e23e8b111655848d3d23c53ca10a30a92745b88b14a1524fc298a316e23c9510227248d67094a465085b95628e5894e27a50ca394f11e2845395e1631274acb1125041a9e4cc4792aa18a30ee2562bc4e94e13628c5392947c1245098d23a2743c94a2c650c578939165584d46f834a4a4a84a8ee45cbb33c16e539a615d1294f4254df47c8e88f93617626c8f92911e2a42a4b10939622bca14ac47c5488d45cc70a493925249ca78af92913a9994715f34c4a49303f11e53a560b11e42ba58ab2274948bf9a64949c82a4bb24a4a49c92627210e5494e8f8928b10792a50f08f97629d170a79252fe50c49a1e4a4b72cc29ca78548510c651c438939925e52509d176978a396224e15204a93a54a1e4b5252f22aaac87927267832456a4aa485da4631a94853a3614124a30c632e233c2486905ba4a30da90633245e8bca465249c8bca522528d93b26631d3d0b0834c9f2b4a7038aaa3e9350978a71291f45749d1595f4568c9554950a713ea093315d16b53c3c8d32820fa1635d4999420fa27c4a85894f5145143e926948538871a41291f54f2823c8ad57c1611f457d4f0a08fab593327c43c953242ba3247d28634c1a62f47d25c245670952bc639414ec2664a93533c29c4f8cf27654a7a0a72840c7244a71a94cc4a8a1b029e8ad07114727208d07f11a3c93e37a94861c9f12218c408bd0e55f4f47d0a7282ac83787d29e575615e4252a2897a9e59433c61d270ad51ca704f89b1f4538a91a69e832a4f8faa093352421c09734d3b10e0fa59824e64a76568bb1364f8c705989b1432ec27cc095a3caf229c09f1429e92229ca295217667a4a8f80579522c4ae84897a5e4cf04894e8f9421b4272508fa2ec2742a55d17a4aaaa4cc27430eaa97925449c61c5555d31a5e54708f4cca11928e82c44e8e72a425c9b53c53aaa644c68c3266136bc8d31555d4c288d4a427e51cc689d2b650a5a08fa522f28785047939d630aea529d8998e71869c8575291a42763e93327e30ca399214e18629d29266504a90c94753d0c39334fca395d29e4bc2a51f24e12a574a08c355417933c9d2ba14e9e8aa8fa4cca7942a4818d49c58a8e4f5550a713327d1f0b1a7a87893a3a14e2c4c70a74b4ad07390e10ea393d0c74ec1432bc2a5271432ec9d2f24b49e99e325254accb)
(br 141
(k 8 23 0xa94f44189a9470f2594c509e8598498ab2bc739795747d13e33c50827a9498a0711026284e8e717a27ca94d42acb32b2538a3a9e2651f1862dc9581266795326e30c4ca6a03e94e1e4c545c4d4c9135534314a11172cc47d414942a4bc9691924ac9e94d2b41ce26aaf89eaa627aa694f162628a115a4bd1951ca19592be5349d8a1a464bc39d310a90bd29c8c94d314096a199e14e6195b26e11930a67a3e27aa094f0cf4ac4f42aa58d3d51c5652b26a2dd290aab164c41524f4cf232c089f1ce27a618c0a820ca8fa4a27a8e99618a23a32ca09532769e892862a7aa18a396622e9b94f14156c32c5099e0cf1dc5bc9a94e20c59848d5d2aa53cada7a9889d8a999e3151912f4ac29c152314ac89f2324e87d0e72341acc919613e29c29c9d2cc5549c97a4f53547c51ca99592b657c1fc5e85dcb1a3e628b1a6a28e9eaaa475293450f)
(br 135
(br 104
(k 10 23 0x2be49ca18a915606594ea396605ea6a4e4548e70bd17950d4708ea8e45c2a4e3a6a598549396d42c6a3923594a70288633242645689117a8e93530c17a61a7a5385e9ce4bc61d3b32c29c49c6f192bfa6215e5945593d56c2a49a99511a17a8ba6e0af1394d49e8e729d250691b92a4515a11925049d9274ac2a432cad8549352741fc310c927e9e8a38862be152ad95d14750c2a4475434f44f4ba9452ca5644c89d4d4af4c4514790cb0ab1694f53522e9297614e2ac4bc9d9762b41f4c316b45d190b328251c1ec5e82745e8ee23cab0ab13e5985594715e4f4a713939c166578d605793a5184e96629c4f54332c21c518518488a393e4e8af27e9d84b9432ac4fc51d4313a599769aa3e1590bb0cb0a32acbd55457d450af2cd1f0ab67458c5db2630ac489cafe2d69b91d27a056d47554ce9792ca5e95d26a26a9b91d0d0a3e9eaea4bd2904ba7a26e8c89a850d352acb5859894956a3a3e047a6a2ee9495648c27645c8f2ec5b13513a4f48513b12923cc312916b2ac11ea2b125081668f95630c2852322e5389891f11f4a4bd0a52561355752523205d0e25752527a1e49d8929221924a51f2324e89eb021a92f2549892323253111712a2522569792322e2ac9d674a28ce891a7a1568f98d2323e82cac69294d44d095a8a1229293d25e56891821d2947c9897a5784e49e94720c2a47108d17a274a739cc50af0a618ca982b6ac935272988c524a2643c92920c1314d48317c56c4f5374641612c6176ae8ee13a5193d4d428c5da520c528c17d9327260c4d5432f51f0af0488738c61dc8c8992bc458a511a15e6288c9862a5431ac12320caea76246c79251ce47d2b010e28caf0ee47c4aa6a2ac6293a1862a45591a2843682f24ca6254ca093d2565e8958b2a7a9180e4c539c31e47d754a430215531474a704744f5232ba24448c3b8ba3795e15e4e85787b18c4645d857a3a348318b392b48c3f88324e4645393e13a2bc8e9321461224e91a26a49c8f8a398906f4c49b91f11f27a4c53528c3f88314708d25c5393f0a70d21cc8b17623e4f49d50cbd1652aa13a9a89aa8e0694c49ca7a31a4f52516546451d1d0a94a4c332ccf)
(k 10 27 0x9a93929c4692716b1d49587f0b350c51c19cb3274282a1868d6b4d455a3e27e152a393d0aca6a13a5491929c2b2a183c91723450ca92325985e89592a28e5995e5d84d51f24e2ac8c8b11764ac2ec5794109520d4333c4784a8549730494e48c94e166358918ea1664787f0a729e5889d9415fc4f5431262ecb7015d4c49e8a62964794eb385aca727a17a574a953c2c828e419663c83e89ea8251d4313714e26a106a184e83255d45c910a32cc5949e94e5784d56531ea083c89b95a5082842a4a095e9ba5e928325171660b345d830af29c5954127aad8a09234ac948b19430ee09c92a558bb0870bd2a4b9841ad624caf51c24c5747d0b32ac58d4f4a45aca187713d4a48f0a3ad62529c89a93f2a4a70a913d2c220ca194133217ac494e27e928791414e4cf13927e58c4e8793320fa29d8928273849855a5239ca08a94ed1f1890f22ca6492b5344ac2bc061235654d4bc94323e276ad88ba4a55453c9a91739d8d011a9886d5954f13a16e9387d296294262b2a724fc9a99d29c56d8f45c56d3b28660c95a9a2621754c4a724a13b30c928fa2c53d12b2b65952f0a68a72bc5353b25e24c8f93d2b51931426e1450aa53ade6781ab53cb994b29aaf96e33c50d8126e9e82ec534c514e1662bc619324e54704f4a5a9aa396b2ca18a3189960c2623b89c9223529e89923267a4a04e92a574cf0fa2045988c93e23218aae8ca2f419e5743eac666464a7a17a27aafa9e8f86789918608d0c6192a698a2641dccf1650b18d2c69790fa574650c0ab65f5190ad98a24cad0ad2822448c8bb275251471192ca6788c98a2f53103289d49458c62aba2b45ea6e15a58a5e24a5f41ddab05ecc558d5b1629585348f8a7a7a51c17ab58c34c44f47d09ea6e3155d4d4a08ada569d85554f14d06f09329c6498a95927024c47c5398a5052b26a16327c9f95526aa39275d4a6a7a059a8e9e9351864bcb5a6e2dd2913d13d534568cb8c49432c232eb7a8a53854b0e29ab3a4609d2ec29c950bc9761c53d23213d29ca90a911a29c1bc53ca90fa29cbd16e628a092614e13aa192726424e50cbd04889d29cc533c2a45844a8a72f26785383f93253c2756115d1321bc5951c5a47d25616958450ca28a95e53d083464b139c29c9e850ca95e451ccf474cb))
(k 8 27 0x51ca58bb18356c0f29d94b25a8f8a508f95e2a581116629461cca98c345c5553502559925a8fa662b60a318352c8c93b3144993347d2f13953c39d43037ab645c8f94f26e9393d11f4c416527262a32918ad91f4ac19e50c9528e5549484aa568e8a385a4e74ac67965252554a493d0c559ca795b24e50c9a91f29c292464c50b7554939532b2534a092926a4f49889f256474b305e8c70ce0c2649331761325987547c0a34e4a3a3e6789329e29ca18a184b4a751d2324e15545c538b586f2ec604832b248c4fa3226e4e53d0bca8e47c628c94acd1))))))))
(br 110
(k 0 0 0x0)
(br 115
(br 135
(br 143
(k 10 25 0x14315605b84aa32a08d1152598a184e91a2dc9393504692a6789114a4e4549a220c298b11421663e9092ad130598c29528998a2722ad3109c9a21c48c8831523d98e2262ac3d9311222a45389919e3145c9260d111310624c4a8c531c5c8992ac6b8a727e8d8588950ab3266149891928406d12a3450927a9d9522765c89d89d26a29c3d9665184e85b91918a2a49c96624c2ad1105585ca4ea093b4f429c9e89f93d2be14e4f4848d14eca328e0834f5530a324a4f54308309a93f08a5392528ca38d72f414e24a4e94614e35cbd0a720c7b1510ea2ac29d3d12a35c3e8c70f6298559268d8a08b1a3664c2825990a5bc51a5a1474f44f54b1555ec5551b1415ac33293abe5645dd531411595d49ea7624a0a95649c93a1b42747d4d46845499313b4e49389ca820f6a38afa961465997a16626a55a5a8998206bab246462837972a0939159172ae8b594e2a44e45985998214e5c8a90c10974fd4f444282588b905393a8c85998a234464bd1524c89c97504ca32b593d059952bc84d45f0992f42f56b0a7114298134bd1f49e9822b22dc598a51595f5410bd2440951f54f2d62ea254b58d727aa09621325c829ca9172ae85cd8d2d6153146489271622a55d2fa50c18c18c9d1432a4b30a71472ccd191a0a74c4bb8cf27e2ccbd0992825ca129d82be549461cc488a51731824f8b90a3212ae8a99091c42a484896ad61bcae9931dc14aa997326429d2512613ea182d65487b29cc28730be25c529312ba2649297718e418608fa0594943c89f9522e44ec3042753f20caf97514a49446a120bd425310a7444171644912323e8988a3a324c92a0fe2125b9ae17227a304a93151b2ec2ecbd8574991822cd430c12862e52b14f1430679722842ecc14ad7517b1ed93143182c284acaeaa619f5fc2e52b2ecc197b5dc2ec499534fc2acac85c976928678ab0ab2e460a260a12ce2ec89aba9c85b8a719e1720b933c60956a18528a719ea985dcbd8a7254af89939666c298c51722cc50d730f65d8585532be59cc199f3965cc9396322666d9304e82324a9766786093e31cc2a8644c2ac4e9422866288f14ec58c28c293d44c4f4bc92d5dc12d3f052a7e1ec7346d4709d0cf1e46089114e49c2262ac3151b634d695d4e446d1906115646cb90c5a861828d88d0c21e4489760de09618d1b2a5350538508a92cc528598fa30467a561ec4ad6312b2ac2fe4e47d50c2f29f8c146c0faa0a120ab50d2544453c8989511e1fc8c8c509d08f14f2cca90fa07d575390a795246859afa2ba9e94e23256430aaea72a0819eae8a52843499d2fa2a4910a72ba5c829d470b35e4a79410ba8b94fc9cab21752f4628714c44e45d9273043044649d09d2a45746d294990a707f5dc5f42f49115298848b0a1d4608598b933d094ecd3)
(br 103
(k 9 21 0x12a45a464943d94b1171e4992544e86d0de18c6385c8a3a32234bf8632cc0832c53b1dcbb1172ac689250bb3042bca8808ea392a1dcbb04c86f0ee2acb91425442ad252cc50460a7a69a863165ec27a9a9471a6578699825384e8938b305993a0f25e9a629c49d1928449cb10bd13a4c85592225c52c938bd30454c628699272745e88d2bc574599112ec0f26885784694259893a3224c504b913b0a15048c9a62961724b9821662825c9760790d3166b493a2e5115442ec538699669185d95d0b31722642943c956a085ca2218a9c8628bb48c2844c8b927269a7a9585584e4ab4741a236aba2f413e5582649314e4e4bf9829e82ad6b0b61ac6053d2764186084c8ab0de9e90a15e8482ac4f95e4889684889f2ac2ad3d17ab7839862a4e52c498bd5941065581ccd12bc539092741590b24e460a860792b2688712840e617c8314a628398d249c8c956424c713d11a1563f8344ab06b2bc344c10832f4a108d2323049d94e2322645385595e4a9462ca2fa1a4ac8a59394d4d114349c296a08de46451c3d92b2bc52c55a4a25653857a125982ad470bd2ca17a2648ea820c292942050519264b32043788c94e4f44e449c99304184609221562cc5aca72e42e49d97914e849a68983183f83f89950cb12d64ac22c4ca4e099116588e22340a3132c5af225a04e966a393f2648ba862863689d9514ad1904e8bd464938914240fe5889ea4e23484a461474fc50c929171434ec95aa204ca869da5a424b932c2bcd7)
(br 158
(k 10 20 0x62c60ca9ac62c641893018d3524d4750c9d24a24ea093516229cab0939a22e44e4a768429ca1927135314498b127d13135062ad22264e8b794e4c4a79569d849824c4087b44ca710614f1a48b0a7a3a22c9aae629e504a30b4a269d868a865b82ac3ca8246ca98a92724452b0a729e0b726a89888a9e13aa192728c52cc52569183192b16311652c4e45ca5629ec885c876628a08be25492858d2316e2fe628a5a9e4d448d3b29c1a4958b093b29c938951236d4505252c42464c81f4995044f84f9a20fa45853d391520338a24282889e4b4549324e84ca4a2ae50c49c9924a5889c850a3a5049a89ca4614626845902684a744cb30958958b9314272629351322a4a71231ec10629d2322cb316214a8d8588c5262060a862944e9068d94f2ac27c4585385e51b0a752c5a52b24cc108b1ec2f49d14a29628a5a4a712a04d2a422cc530414e609262ae9589d2cc3143154727224c3049594a55a26578cb05493914a898a59430be1ec528899822366888f5a428689a764fc4eca08a94ac1521415a4a29664e4d132c32c16e4d41663ca2e51c2f9961965e855a820832cc60a261a12fa3ca5624e1a4595a40cb2624fd833449591b05745c4995258830452c1e53523a51d6944c2aca5a7217f50c2ad1346c4b41563cad24e49f9966298e04e853a3a9c94209d4e49924e60429d110bc863a9e49539282608538a124c0f6444b317a294658f20ae26455c17d2cd3b0b348c578b913b3056123618244c6f2565384e94327655d4f2a417a508b91fc2849f85085c94e30853892131574938aa13e2cc459320ab53ce49b714e0faa098208123a9c93a182888184a16045e451d4f09322c2264c8ae1610f44e81e8de538528a746ca9314d305f10a10a3489193a0e2248a50690972740d22885f12e0d2248c24a8590bc87f24e918a51e41a42c84a8692be06b50ccf8f212a9383caa23196623627e0fe918be4ec5187b08b13134c45d1b0bf84d50d2320c55ca1828da3116418a786f2be54c5155d13b4d57f091a868b89d8d329e51cab94e16148c55cd3644b308e93267c9a8a395f272a78a1a2e14e25a98a760be2951b17929e2362fa460d234c8d92d2865444b531574cb0b314e5749da5654848c6326a29e52c8d8c4a865549595212b2a57727288845c459061321321ac3b94150c47427d2b1323c92a282b38c88a0ad22461bc48c832649c83c8d31432a49c820d231a64caf20954ed17143256929660918fe4c8b329e23648c9d92b15753ca917924a9c94e60826a92a863044680e9322a40b490648d1b18225d430771acb394f45c2a424ccb3141461eca929c46c590a314e24c9195327c314388a94ac4ec9187912311a938c10a8aba5cca39522469588b8991414ec5040fcc148c53895aae628538a512525450c9593b14a48c9934cb32e4bb)
(k 10 22 0x8994f09894e6995215e9c8344a51742f26396226423c29e5494e35c5d89c966152d684ecb317c24650aba29e08f53cd323635d9113b0c6aaa574a083c976958458bb48c8d8d720c5744c85494e45ca08790279a6a78c732c34459869a468993a1392cc294b117644460848cc129627c8d8ab19644c588bb2647d02958d284578d10f24680932ccc693a418a093b1a65384ea3618d2a4cb09d44d1905d85d906176458972a44081165499648854a321532a4ab22629e698b314234427448c699524c97a02b99627e3788b2a45c81a48c8a92749894a25a2f93f32c4b84e9662b22a4bbaba2ba17c4b97a2bcb10c5049d830d6588628a52ac2ac9331c2ccb906f15e54a5617d07f4fc5f5310bd574cb0cb2ac6b84ec9d2cc57a122ba1165484ecb92ccd30b30d318d4acc514612a5e97d23a6082ac5988da5a608b92ba0b91824444e9662a4c5196167554c686f2c253c1bd2b13b124a991934c14654a12538a18538ba23488967046d5523a4ec2f5674fc5285ea626583ca562226b8c5053c13a8494525a45d4320c45a761c4928041ad69d92a57492916166a086f0f29583182f859ae69f8a50694c40bd0d44a9414255d084835a824e93122e8c88ca5a6589d8bd35cb111d11731426a5a48ba360c52d69d91153ca994e1612e657458498a6a50d3b11754c8894b2cc4444754325a2f4ae9310bd5ac4fccf95d45c698a786f442ad61b48e96125a988b4a863153b02f9174c4b389894a2aa8485285f50c8ca366582dc53a7650ca98b34ac6b9520da25a24c4192e2a427650d2d25625a5394a22e4ec9a8b09252aa5d49a8b15a4b30111661664fc8bad2ce85054f09d8b32225d54f4fc565434744ac4751b684464958a09434b57d1552864ac1e52507153d8517d22213b5d434c3fa86a0aba28245c9294b5dcb9045ca9ace5849291929ca094f0474b314614e5c8c504c59729c5851d20d4f4ec53ca081e48345d4314f09d5044ec348a093a5388ca4a082888b94ac11cd7304bb5442f44eca58549562442940e4a58a5274be8ab32c1a53108ca629685497a4fc44d1b1266389724601f57d44c5e8832ccc11132bc29e9d98b2f609d58410a3d82ea9609d2dcaf8929394d48c85b9794ecb312319352cbd0b71564d45892660a261352aa5e4b292f25a5585f0ab494cb93b3162a51b1962262365089f9521025c89da6213a22c11ab095254c4ed8b0de1ac144cb222276848549020ea5c96607315259932212166508b92ac4e41d446c9d11c9897d25a254c134c1193042a49a96648d132bca7022c5e9665782a48c923294598b589a91d09d504ab3045ea2616623a4b4c126248d431132e646d3b02c4ab0b32a4498c691d3045ea266385895d0bd2a4cb0a994e5ac0a6538548599164ec8f53c2ccb908b48c8d82cc9893b20d4313b0a52860e659879116548a18da46c8884c97265850846499099286549662aa142c689ca3a5288cad61166ccc107d1828da266998a2460c150c9883985389553cbda4612ab99062c216e9185884d5432d68489918a1524593f0a75cc834eca589c9232128d82124a925132a197218e17229809720da34ec4c89d94115523a4c972a185bd4f29c305250378a70f65ccd373c0f226aa66ec474bc94124aab85cdbb0690992542e51d0950af4748307d6145bd3b0c1212574bd50d232965983485492a09550c54d2534cc88a72962aa1a692a360c146cb994b5ad6705993113103653a761bca183c97a13b31659d6b23648ca185e8459754ed4f1235049296207329e49cb11731629d91b57c09150c5144452c9d97214f276268379a65ccaa94b236152a192523a09a4744b49f2e417c0e54f2868c8a58a193e4fd6b264cb2ed47))))
(br 137
(br 105
(k 10 25 0x2848c839a125ba8e2649994e31c1fcb903c83c8c213e23c3f8a785d15e3c89131ca10da204c2843a9213b51c20c23c4190e2d29d86f4cca912d13a4c89aa3215629cb931411e4f45493628ca789f07d29e5b89492a0e6574a59091492a4a709927213b4249b93611e28e3693b29c26453a7a0da2bc96a52294b909104794e9e8549322e4cb09b14a2ae36c45a9e10236c4d8a503d2525481e84d9221f4bd0db0bc29c458ea47844432d3929c8c84b453a8a17a8c8a7a525485094a4f817a5ca82284538539521f4af3152309518a0f2508b90992a42a4ab18e8f83095d2122ea4c8508478af102998ac95229440a666854f0a164c47d4124a152378549162ea11f51ca926449ca78af46411e1bca913e2bcbf99f5a49182851f0fa22d11274064496b6aa79332be548bb8a92849d0999523c91f0a92645ca7a0939162844f91f05491d15e4e93250422c6f172a398921294826637a8f94217c8c85095e4e86d0a11e44586f19f2be284a793214226cb9212358ba83ea3216b1461cccf88313355d4f12b2bc4f94233e8885089d47c0d2508a512a26464d1922222c810991b415e23e399328483983986d53c4683a8a111a578a7a120c28f97223a23a2669a92308b4a413d4753c5791f2a4a709908b08b2744cc1d5472463089e9321061d4a7129474a902785f10e5495616517a1065493353c5792d46429c1d4a914f11e5284790614e4689b0bd264b90a913a8898a5983589984191e67c549421fcaf81d48f0a78b24d41c8a94f4b304a8a123c1f44f51c4f853d3d13e4c8a588112a12b11c1dc9504f14b4e4cfa7a30e9989eaaea781d54f27a2f84a8fe27a29e2f83588b0a7aae99983246306a391e28e2584795608b51c998831fd8f0458ab90e5487f0a388e9c846c1554711c4f0e60e64a89e91d6649f29c1024c8955fc31c5745dc9923c31c7f09923a4f823863c8f52ca7023c992cc31cab14229e1524794e11b29c9f14f09e18c2a48f13e4584f84794e91a7a30a2d28e8a7aee49c564a38c4a7649c9a86388b0f627255b1e67c2cd7b2be4785491d0da0e24e92d12d27213a2caba0eab489a91149c51c9927c4f47f4ccc51930b394e2f429c1f4254509551fd47177504755744d52d0bd1344ec4eca724e23654a7a2720d20965489ca764b4a094e28e29cb18a52649d1390ab0ea5eca768446c3e87b13b4cc1f4ab1321321f53d1414b4c547cc1050850a7252c398c50b08e649c9d2640ee5989918a5382569992715631c57942494538a614e488ae8a108f13e03c97a4748f13e508a314c4b43684a97a1dc4ac9f2644e82995611e2844e4c72962745598a13b13c23c9f25618c11ea3933296368771491324a94e6081cc3c8af14a3149d04b13b23a2f25e859a96ae88ea561192cd9f04a5412f46b24610627c3d88f0fe2454709197a4c84694a18e628598a30d65383583d94b4744e9232bca105912a3148118414e4e92d1bc18409f4acc115e52d3324a1b43b8811362ac2561a4c11422aca706110e2048e96688828e5e9270b291a13e184bd09f4a4969552cc9914e29409640982848578a10419274ac2587b01ac8f1857b25425a12292ace0da4c813a12102bd9360af4ac43967023ca192b24457ace52c1d8488af1b49387f1095ec9b08f284bd12b17a2784a83094215e5e8c6056091264732121420c24c91e20c4384f1dc1845ec9592a13c3c94a1362ba2456b11a4f45794e0991b4ab023d6b0f630823c4749b1bc2565091911a2ac4aa663c84b41d0da4f446932136264b58830ce8483393927a1b52509585b1845087b11a12a3689b09b424af07329cb32e4cf)
(br 132
(k 9 18 0x14b14b26ab796548c34428e458b792726c6d8aaa9691a521729981a236d6925a5f8b729428e08e1acab2e451893947266598a7296051a46a5859a4e1ec1cd7f1064d99e19e07f2455524a6787526636c4a89f1433445b93a13e2e8528fac28c2822c3264e8cea384eca320c5796609f1542754748c15ea389116332cbd2a415e688554a904e88f1161cc3e88151c2a56320c51c9502a4a793aa383a88355426847c834b4b12cc5e85f54707d2762ac49a662445491f0910b7922b48b32ee24e5899306895626d4723e2a49d1475745dd2d0b31366794a6385047513a13e14f08e3e8a711e588a91a22e4ab08f2f42fa52cb118e11ebf89397e27c579661261165384d1690a70a32fc49d17093966a38a3ad2aa8939614949d0a38dba6a2a49d6342de49c9d2eab18b094131a5d4bd06b3122aa40a5a9984b4af2be28c554a584fa8e9985ca4e2f4cf1250bd644a0827ca38a3a4e3289d09394631d410a316e5ecb790628e59832ac6ae851d5d24c14e45c9d28e1343a97909d63555099ac652d2d47cc1)
(br 96
(br 85
(k 10 24 0x4e43f88e95eb794b50c275271394d4d109d50413a9393226a8b8a3829e51ade52c1e4c709150d5d2324b57919d11949c4ad1b14b2641a24ac27c5f9168d823ade18e55557282264b18a0a962e4155275740fa20c4f87522c6886d1522e4af0c70792825548b2922a4256259a21163451102726453d591728e84acb789329649c3f9422ba8b86893a264cf11d0552b21161e44294147422c6d095aba2cc638fa2641552751c1fc638cf0fa22c9d15d5e5830994b4c5034817a9a9162723f85e8e61161fc8515f17ea5a36a394e0c70a78b308e3e97e37a6289f09d17447a8e2f4968a72c458c2f25089933c31c931492744d48b0b796333c4994618eab8505493122645c93919e9384e95746ca582cc58d49099314bcb422149a96f29622e549621bd2c6a094f2de2de4f9390a798e07513a504a13440a42489d22c1549909918d2ae45962a38628c713a4aca595f4ec22c22c7d26a8e851c4ad412766894b1272643b99e2de28667a2eb4813e0d29aad28d94e08e2c6c881bd645895ac5b87f1bd55ca195f52c22c8509aade8d86784585d14b3454724a57c9a91749c0fe5caba0fe5488b8c506b2362f83590e1623f84c99e29c28c8d9724f8498c494931cae89f11651d4f14b2362a4152b49914741e55324e555395dd3d045a5652c57857833c498f21fc5a4af232275bd1742bc4e90a09d474a904e952314b795f2323369a85489d0472445f89a84795245847454aba5182fcc75bc33c8564c2e488a5623a5a45855f2ee44495a9615d51c5e93549c314aba76a784c8a90969a21b42651d13a6285f962172264418c50912c42843f9520d62cc4c93aae8a71690da1fc6795d0bf1321949d8a72ce18e508aa21c9389111e2cc8527c27c474d1312655590c5574a49612ea0a5aba62a8e5f45e89a94717a27cb10284592aaac89aa8e2b23492713252449c67a324e850d472321f4554bd25abc81a24fa8e4748bb361794d433d4707b27c51d3b0a14448bb1ac98286ae8b231d630c989947541564938510c7554a48b915219e3c853d1d2aaae84c84e8995645c8a90f24f83c89d6345744986893a2c4538be8a72cc554c558c19e096538b32751961428e93862a222e4314af4ac2fc51c958298991164d51d09f574c506b24c27ca70b11a41324f85933c4f4444c507d0daa39a21662565487f07e22c2649f1350d25f89a97d46451d6f11733c9d5a409a9160b2ae93a1d4bf15e1fc678ae849a6a33c4f5273446383a89125a2cc6647d15e20c8b9621662fca7ade23224a9a94e0e22cca904c8931522c8b32e5a11cc09913aa082de62ace4dca7ad2685850ea58428575214cd9630c75d4b096f16946c2bd6b0855a4a0899352628a3292c49732aa03aad6625412c24ad2717316b2e6624754449d97918f2d26253511d0b3274aa952ae85a4c50c513a07b5a448aba495432762ba274ac8d11721945cca595923a50a6a2b2aab1a14e8c84589a94e5e84756b4f5394cc20c46c1e93326a5049686883d26a9389c8fa174369a52ded0831cc50b71520fe3a8c724e22e62b422c45e49ca7a0a545c9aa5a08e45c7d5743445393a14e5e84d5392aa27a8d8a08b6146338cfaa61522829ca4e11b1fcb1a8e28e5fd3b16345d771271a1139132144c51521521f47907d2c4bc8a09272755d04dd411529c959554d6826a9caaa684d29712b21e58d6151f)
(k 10 23 0x49c3183e8fe2823b841939464bf08b23c2fc950bf0fe508688d62c49d15207d12a4e96e2bc1d4af816e50a3a282af852d1d5553d0a91692749ca6a0ca5881729a83f9529e9390bf2dc831551068c8589225383187f04ea6a2c43aa9626a52c9ca7a04b52c3d81fc7b4cc9da862aa17a9ca320951ad2733c14e5b9330a72762dc4f8fe0a746ca90a931c64caa89152c52c678b126a93a3e2dcaea96504a994318a21c272a7ae21526384fa360958755acc395d286494a0ae2b48554a1a3a444a0b4215553d2316b29e48ca0b062362bc9903d95e4aca5abe15e1411d5552be24a4f862a562565893549c29c4f846d830b90508ea5494e8e811e22cc529c43a8208f21ca304f4aeb1ea092d14b24e2a55f031aba4b55903c8873149e8b48a92aa4b4751830ead0a3a578b486283992727257a824c8a58a08991394753707b53c8c822d4149cbf046c6357c9ca6a99863837a53c752bc4645f93e2742a4c74cc2fcb70d113e1f45c8a91421221164f97e264152c198e132b898a2465889c84293e4d432a2a4a788f2be3a8464751cd3309c916a588c95e53a8e1461643388d8a0b422221e4a0aba2745042fc796145554b25a3a9350a717e52c8747c13a20c1ec952643b89f18e0d628c5307b0318c51aca386d17ea589d25a1670af1ecc51461fc51d4b0c6ae9a20d12bca588f0fe28c638b611e0b5aba9998a52c4c84ea4a1272845506718c49c9291d1c48ca562962bc3192b146464a733c9312714f13e4c8465271f41549d98d14b1ccc508c93a24c5485d09d93a6298e18e8e8458d12bc1444c823caf2a49d91916e53849c8b2f445ca784e85248f2c4638bf27227c9aa4e0ba578a701647d22e18c9a822cb71a40ae458f62649d08b28e0fa22c8ba4e588b795f18d51c9a92622e4f8a794e1521a21f4c52bd6904ea9613922c6294f126286314c723c18c1ecc516e1169389d8ce5f95f11727c4e4a75dc0ea458af16251c9593b14f17a0ea938af52c4e45ecaf29c49d1748d3d11d12716e2fc4f893ade4d49d14b2c44eca928c4eca392b10e0c50692c48b08b07b0d21049d039264730b128c8f08f08f274c702649d1cc5891727c31c459261470992322e41cca95bc20c8e9464784ac8b17ca709f1472a41cc5ea6a46418a5549929e9384f82b916b78629350fd9f12b28e23c13a2547b2762c453809d470674d48891e3982149d0c62c41326288c93a4ac588e624c9d93e27651abe0f61543185b04c98a9d8318a3a764e8932fc18aa083a92b11628d1d23224ebe83148b14e0f21cc5b5a422da113527a2d224c548b9314315271ec0751ec4f86724c20ca70e63595e99864cc514b26a0f654a662965b82bac28e62dd3b07b276272a59460fa18a24c991392f52747cb3))
(k 10 25 0x1a2061055a826948e8b268a7221c408998f223a575112321262743795225618751d3b17d1742896213523a2a4a0849a8e142caa6660c1f822c558a61bca107e3c87111a4b468891222184c51110fe15249c489561a48c93a15636c4d8a108ea921e4508a9314510a90c53453b04f92b09d4642448732c2829592636cb15a4314409191a214654847c6295250413ac291f2444587d2ac27c5492b2c413a5a487655a11690b146453cae8d22849c89c9222a57104f8d1274634c52fa4b427d3d1694748fa2e1a236c2846d98a1a23148c8790c528414ca92ac53c4f8b71022448b09128c5881acab0b117e0fe55a8218a8885889124ab885f86751c2ad1b24d7709a91919c0de2fca1232294468cb1e4478af34221440823d690a7a52959521a24aca0b0a0949a2a388e8c1ad617e4d8949a2a18a19292a41566885f0832fc49ca111e2bd3311d1525b84cd413322822fc579a29a8a386b4642a42a44ecbf4cc579024e85789315245c5289c8548a553c2a4528de18753c8f0f4252c3a222824b454a8a28a4089591d25ab886889317e2342747d1164444295622e8c98a139314ba9551062a42ba0ce1d49d2fa68955106c2851cd124c64da147c2ee9e855833a7a4a54705b8a951c2a5551d458c6249a94361c16418c831f4524156a38f22eaba0de26647a5629e11917c47aaa4ac1d4958a496e20c50c3926a2ae54a8e25625641afe10651c9d9292fc60ca0a3e4e8458751414acb1a5a589660a492949c254ab146588830e24d43f88d12623a4a4a38aea2e9c9170ca1c494a6a1dc4a87f05349c49c9124a2344e85bca317549c6b06b1352bc9387752c07a2992611a1563189ca4e598469174ec2ad2b2842ac4a445c9488a23a2988ea825093613d04745753d2ad331e4a593b0d626ca109b45c4e8889221845998a05316b0a61390e44f94150c9b31616c4cc1e5274acaf09511a2449488e95d11a62829a4e18a24455019d4709128259d934d40fd7f274274bf96327252cc489c94107752c39a3a27251c2aa7a4b44f46285d09113926c50477274968691591555d50cab09d07320cb10c501cc4f2822bd4324e9c89cac62762ad1d1274ac28ea187e01705641a6a0c6126628a519cb30531391ac4d44f8b315427d270b326ca33444ec2ccb11560de4692d464cf))))
(br 139
(k 10 23 0x14a588518a18a3294948418a313632cb792e2d2989b61432946d9762865a56314b54c2e6659430c59963586597323c33c8305da229b84aa3e9984f465962599192761432c65ccb393727a03197659b1a35c176a185d98a918628bb22d110b92ac4c919276608284c710626c558c519e29ca98bb01431f53314e3145c97624635c6d099976314b31566088d13a4a5112bc54428491848cc501a4aaad22869487918a5d8d1274244468fac682ed493041235245093a1f43cafa286ae841858a92176949714f42ac4cc5553d26e14326e675510ea2549191a5d825cbb2bcb94451b032c32cbb2ae29c9d0ce8b118a27e9493a8d91f0bb0a4976ae8598bb11e284c719635d3313317648c60d8d17d3044d0aa9762ac18a50cbb46c6585395e2360525d98e9e8254cb09e97625d1b24646a224eca915d17a0a58bd28c2cc9d12d32d2318e9484ea7615e1825e87d13f04baaa949492742ba5897d5e458d6f15512e4a56512929d1b14b13717e8d8c71724b42a4558c717eb18aaa862465882d6b9a920b5aaa50c5793a4184194e59c4f96607115248c9d14e65a662322ba5f8b396626c488ab1966782a241955286b196b2968f8d705c96f4642ea52a3e23ea593504da3e4dca2a762556f14617a4fc8f95528ab282344d99eb194916754c33d4b5ac6249aa522524dd1112309fa46555351655ec465532be2ca938949492bea58a932c48d1b032c971661752c23c94548d29276575431272864d4d482755523e13f274cb26ebe975137286cd8246b3a925544fc9b99606b54d1f15f4d426a249492c21d54363425c54d311372965ad890a557c659354b447cba8ba95f29c9a8549965e8d74cc5749a94909d2944c42f4a597109d634911726584e86356b244889351729982e84d4912f4614790e26345ca362d627652d5d05d5d450d110a1aba35cb493f46c50c8d8bd6342f4529354ccb10bd13a196174aead629e2f5350b32d257511172ce853846cbf0f625c5384cd5532c47cb31ae4e84d04d8cb244bd172be8d1898a6e5acb385282e4c487209b5d4692e2be854b3a4d53b15550c25c548a196726e2a4a50a94c51b17a46aa25d89d831a46ae623caf1315fc65846a3e1765185d8fa176ae8af95111a4d48c97a17a25c598d1196a189998e6da1218d06795d47d3315d2945857111f52c5f8a88b5a92504ab81f93d26e5ad5313b212a5859ae2b3827cb4abaa18a193d48cbb15305da6e919435fc1492ecb3050d9d5ac2bcbb48c55c8b2a652c4daaa19e50cab0aa9765249b92919e8e89b82ecc5166a182923989b5ccb48833165fcbf36cdf)
(br 141
(k 10 25 0x27418a4ea7e3168f97d27a6886f15f27e28d330518ab11a998234c524c57cb10ab47c9e94a04ba66b4aba09b50c628b12661369b95d5dc4fc314a90ab12a0b947c5494308d3146ba7e12210654a3a998614b4a662e55d0588cb4ccaa8c50532e46b92e5d809550c9114a22c468c54ccae8fa091314549552865ad230266a489f2522e53f24465d230f60c52d69f95d23e5489488b25ca7014ca923e2ed3f2921526584b8bb2e418a47d3f2520870ca6288d0b598a578b72a42dc4e8ab12b2bca102688d2a4b909d0a118a2f8975a4a70a711f5dd5d08313723e298f60c711a998790a72845c832d5f2a418a5495652806d47c5785cace9f94e29429d5d05294e658de0751292a4a72ba32ca1a4626632c4f89c9590d21e4b58bb4fc528fa69a2217614e29ca71d44ea3e1f4a4951162ae91d0c691d1526898a5f41022a4a70ab18a29cd14f40feae8a90348512a44aad65d84e8b107547c5d93512650c3447d1bd1109e8a71474d44d4bb06351d2564f4ab3151112b06294e889350bb0a927a62ad6b282ed5d1ae28c9e8628ab5ac9b8d15448b14313b28c990a307f544a388b2721543882c96e9282a4204ae8488ae8f89e8814dc152c3a5611f61c9f0349025294e6980b9284b49562fc3e97d13a17e4ac459732ced18d712a09c98a50cab2a29b82542bc37a56418bf0c54dc6b8a71725d85f8aca8631549057db95749a8a147c29c5f8ab0a92ed3d0a104394227ca717269a229998217608b27e544bb14228d254646f825c6f8a926c2bcc1a4627e6b8329822ba2e46b9461431362a49d17a27627ea18ae9623064d8a92944b8468589361060fa2342a4bd07f4ec4e9369183b8f6057a464d92e09f50c359824fc50c24c6093e64458c9da462469f97ea3812ec691a04fa8e2eaba5c8a384d8bf0c124c5281f52320d3727e25c1692aa919352ee2f49289751c26e4a9824fc544c6972a1ade17a25c50cc135c26a51c9d97e2a235ca993b495652ec0a52ec49435a6a0d69d92f2746b89713b574cb02446b1ae2a4bb2c60bb1a617617269b169b826e464bb48c1cd6315d09b2323e9a61a626d251530579a6465231451a6928d60af8ea6989715249ace2a6304d751c2344b85d94a136264544d32e257c304ab0bb4fc2ecd717ea385d9472a60bb5cd35246b2aaa53848ca715626a0e22348c95f1462a45794e31c688ab2742acb904585c83889da324e846932b383da865d84e8c72acbf17509d555371252aa6580a9524bb1a6345670af8ab554cb0a385d93ab38d12e69285a5492aa9b8294bb18e2a4688972357d06b032d192ed8d24a4dc1190fa5449a8a92eca751c5f97a35d330a90af2fc13a51448c54aaa2e59d05c91a18e1325d846a8a4eb1a26a12e588bb2f54305d93a2a4a70bd35d2907917e29c689a52325542452f0b117a29c2765d84692a4445894a1472e6a88b2a8a57caa8a28bb2ca2aa4fa52276a9899a225c8d11aebb84685493a13a31c1224e8992322dc9505f0f650ca904aa323e97614635c50cbb2f53f02e8bd2ec4e86884f93f2ec145530bb0fe32b220656945b99128c13a30a54c99aca5d8ac94616e978d7464176c68a32baaa85755524c13b5745d13b266494a29ad1d4c684d1472aa368ae8fa4645e9a660a3e84858c34d451712ec2356527e15f2ec2eca71a2255530c7053ac618e5d89554c5f93f20c57cb18bcaba4f85756526a2ec23454847c972f57d0244bd2ec1962341229a97a5d92a1768f92f1a2cd82fc2ec5897abe80b11755d0c88a232cbd11a5da6a18e9781755d17e2044d4bd1a24bc5894ebfaa22fa9986755d11aaaa122fa594ae95748c9691d18a4f531)
(br 143
(k 10 28 0x1829c9630c10bb9333053d1271b42cc7d0d12341d41f5712be33c948ab0e2182418639264e815cb326d2b0959712522aca986293352c9c9661664d8a51225dc6789337d111111be5193b0df04ec54412d3b29d2b272584ac9be254608c72cc4e953464088ac64e92d17a18e4690627c6ba122125acb194b2a64a49a84fd410951f4538df03c89568ca089108d42433d3713f29c31a84a4a1be42421c8d2be504b909f13a1521663787d1e4c14cc37c274c70b3424b193f0958cf2bec989d27a60a968884c829c2f5312a45f4b317e2542f425547166294b598214e2ea5e9290f64c8ae84cafa12a26cbd02947f304a889b64438826cbd14a548ca27e4c431c5157d2cc51cbf14726c51c1a4a929c51d250e2468ba8c11a95ad414249c819cdf13a2a430a304390a384e8e2b08b12fa2a5452ea162304598a7266258b19451315d49f96e2ea52a124d5190598638bd20c2a4ae88c96625c95136505090993049a8f20a081451824fcbd644511311415c4c694728628d5d13a5b8650f24a8258ba9412dc17a98a8e4d8b599e02726c27c5e8ba12c25cb70f6be82be2f92a20c358710ee31cc68a90f22344e838afa528528c709f2743b95d14e0f44c47d15d254bf4249a9222121661a8ae8df294368c127a5ca765d8598ac896a8e6795525e276958aaa7e276998036ae295a7e26caf9024cc5d895aee538450f20b312e408de2be52814e37d4b20429d2b2866783c8811dc1b5252e46389583085393a1e42e295afe66c92966282638cf3160b74fc93a9626c5586f98a2e4a10c51562dc598a71874a49f4444ec29c4ca569880a75dc4f32628cb315f29429d3f2a40a7266204a59371411424ea7231c50cb194b1334f42055924a5989e8b31e42564084094b4f4bd8bb1565c85389d15654a224b45e8992766084f829c912544c89997215d28256423253a8e2f53b14124c358aa851c3163a89653b264c45ea962acc10bd26c2e40fe20d3b13e4a84f88314e6083d9262ac5489b18e52858c1d47d09714646a764cc358a3a9659827c26cbd14e554489322ac0dc6f85997d0a99220e625c8320425ca54ecaa83c9565c8c704094e60828cc11661361224081cd472ccb9262122c2a9617a9999e052aba2ccc12fa0e62952d12d18412a4ecc10c24cca704923408d54c4b896a52599111a42cc630a71dc0726082fa5a2cc3e93e1664b4538a3a524445d55d2a40c1254ac84c8de598b71562a4bd07712d3044188d1c44942944b92a3c82764a8450b218c98aba6343897d0ee16751c94a5a2645493309f0972dcbd11a09f12e4a8fa0952948319e48827c9514a2cc2cc7915250c9b03094a14a51c3c8309294b4b30a3a5a608888c608d2cc7717725a549725da1269829ca89664c43d82f4b71762763684ecbd4c42f4b913116e5744ea8e133274286a39321254ec9c8992844ec6d17613b1475f4991e40c22645ea764fcb90309431361e4a10fa9a9660bd4c4a79330bd4fc7b0b31092f52934c4cc0be5e9474fcc7097a1211a3e8a3294db)
(br 147
(k 10 28 0x222628598889232bc2a48b2ec2ec95a8e0b34cccf051ccf2e4628750bb2a51d09ca6e4cca48ab1364eca1a524f4df0bb23a1475249c95f14f14227c28ea792a28251d490b4b6aaf96612a272a491e0b353cbe94314223cab050d9b2ed251430d69b8d70a1a9235ca89391512e42742544eabe24a12a2ba548854cc2a44b89511d215511be0c63e84946f274bb2cc54459823c931aca389d2ac11c51ca096907d5f4b31ae58a560bb272494b30bb2be5a45088711e8e8d7156518998688931ac5f99e0b96142e28e99d554ba9652664e46749d31411e4e429e8ea662eca30ee0ea5995528629262815d1523a9764a8b951d23444474a8a7612b2751927a608cb05a43a9632922ecb30bb4944793709718a18a998cf15215f11a2a53323a0be4cc1855f1564e88e98a09d11ccf2cc3443c8a926c50c9f89b0a91be33cb30a9314bb4ac14916695aca5bca39433225fd390bb28c2cd2915d18a2a4588998949333442cc8b0b15749d08b266be81cc2cc7b10222c43a668e9968893b232638db02e4bb24a0c12cc54827d2533c33c509161f42e4c54ac5744e85c8cf494474c50c21f5430634c559492a6e18e2741564ac45aba274275252cc23c930599725d860854972524c54cc2cd29055a662e45c49984f90e5d9290b32aa2eca18c52a4cb4444c94f2326984945842ecb9262554be8be98d17d4ecaa94b5243043049d13e234578cf1472d65da4a9996605cd755249d8b92cd9703045e8b119e338b911a31c54a8e18d152a397d1d44449d9412fa5ac4c4b5a8e5da6652cb88d394f554b30eec589fafe2e628e2d609d2625196b4cd73051b1aa789293352cae9765f8a897515108d0bf4ed752a6444bb2aa28237d5d09d97694a862761f4aa931111252a1a6e2c6252aa84f82f4c116260c4f850cb14ec948af296a39661664d8585430da96f2a6135432c62865d5610c15f42fd31232094afe50d95555471721554a54f051c2e6a393a598b7276bf8771bf13a4c4d097eb2898846853d8d5245c96b2cd33054d432aa9495d2622e5372ec28c2ccbb09f26ccf48c29e0af2cc4f95d5ac5cda709f1dcaf8b714f5fcbb0928ea4a42ed510b32f453d3350c478a48469722f4a584c9763044899e19e17a948949724cd3734c6d82a25893112e2cc9193e0bd2764f84ea464c53309d1529480d66393e5542c8670fe518529310f628c3689d12e18d275332460fa9492233c316b285b8678bd2622e84d0e21e4548488a1a7e25c6793a2e55116548c5a4528a793748c679314cc2fa528972623e81224446b274675352ea246a1a525d81f4244988992f4bb0da6999635d09)
(k 10 24 0xcf8358a716e50c51835916a784d85396e0e65c8bb1a45d4061584a7256c39430612562ee5854f27267c9994b51c530a5830a9e25ca717650d3f0508995e450ccf8695749996616e26c5d8ae8a653d3709f92e52c33a9baba50c998ac8b918a18a284a70a58b929db3176a787a0af1364c8fe14e50c5d859cb33142ecb70c598a1625b847445ace18aa396309328e29d3f4f412a5b89ca7a07a2c4a90f232a12a3ea865d8378af18a2fa5da663a85b8bb0a704eb2a5cc9f9372dc5d8ea172a19461b528c9b96b2f64ac5388b33c18a658bb1414dc1ac29c5752b13f4dc1bcb94f40a962ca717660c4e53751c5ac23d372962ed3314150c751371671d5a713d08b2921acc126e09d18a6093d14240943136102578bb0612cc3043687923a4dca181b48126ea0972679a614e0a129caa8549332758d28a13a9e8b94a51114717a8c82aa4a459d3b2a4a717e13222caf13e045a7e16f5545e96317299a3252c9a94317d2aa14e2f6978b722c9d8ea25e4c95729650d472a42a4a307504b4a929e3a94317aa395e14b2f64ec555432a45ea521674cc5793e5985f8bd0bd25e9a8b736c11911a5e8a18ea6d8428fe59c518aa8689661625488b1062445193a1724986d94e4dc9b12d2aa4d43689308c91e5e84fc9d09d27c49a522665385b8b117a489960bf98223425d1928c22ca7966136a399e19e0998a7a8e3a8bd14a27ccf2525987f1261f44a85c8db25e33c458a925213b116a385c97d4cc948951b6234548ea2764f8bd94b2525b82ce5c94752caf14f19e4bc4f96653859849972a18bf9572ce4bc594a399e4d85489daba2f4184cf2669b85c8bd32cd30a318d26aa78a917a2542d6339892ea2a4bb87b2fe598a71965cc2ea658dd8a30cb159554baa9e8c98f2ee196b78b0ae62ea2fc51af618d0b094633d2d11aa78bf1675cd8902fd9f5556b26a99829e4c98f2ee5bcbf89b1525ecb9ac24d5290aa8aa9455cc94ac29f89fa222ce1962f42fc8d13a998c48bd8bd5d5292ba9b82a45fcc69365cc4e8a7b0a28a5853f0b993a9ba5209f9455cc46897282949312f4aea861362dc59c2c4948fa1ec988aeb129b83e89f2fc26cd30671a626cb31310ee2de4d89889d84c8f64dd1932e2de52c9f96e5389b9a62e44646257f2cc1723d97eb084a49d19e888ae87f27663c2541063f89f0de4d92d5bc27cbf0bd15e25cb31892b22f6b489a2fe5bcc994f18d2ba2f4c9a76ba826d7b27653cd59a6a1a8e5da122721724cd55053da3286aa89da562541d467933444654a7a7a59826e9997224c9588b47429e59a521668494704f8bd29c5e49d93d0ee4ac465552862864c45396527a4a4aa90654833c94a9e474b311909922cc5137109254bf0cf15e4ccd091927615eb284aa124f49497215e2e4504952444a45c871152042578694442cc4cc6792a2bca388c97e4acb12ec2124c85392b2845984acc52e414a478a71666789ba661669493d0bb14e32a95a221432562ec3b9722cd1d34cdf)))))))
(br 135
(k 0 0 0x0)
(br 111
(br 113
(k 10 22 0x4ad7d13b2965dc939372842966b8ab0d75644d49b9720a7a222ac9530c254418b9285550bd142988b525a0952fcbc97f1520ab1c4254bf52c2f24a9912fe1e52d09517eb084a86b96e4ec67a6e2fa1562aa958aa92ea597327628e9b855846b1a5e494a5a15525651d4b29a4dc96a625ca1227629a6185789397224e19e5ca764dc4d8c351c26e0f5512e20994bca68a9296c88754c44bcab857a8e1569d8b70af49cbb0156a89614ac34695a8e26d3126628ec090612a16b286ac819d2f19ea88a895930cb91472d6534c095e5fcbbaaa2b21769d9ae8c8a3855a7649ca79374f42bc2ac2ee3ea6e27ec182c93228e09eaba8684888ab2165106ac9b53425446185dcab09b94755459a561849d9b52866845a52913f01f43895e215372ac1dd4317651c51c9ba52bca1249c2bc296aaa222ec2aa29d2b09a234bd2762644ad2908550d4f2e430c5c88317f27c49ca385c93e9d81665caca5049fa565551904f8b924e27661a322c2a794207d51c5c8b309316ec187515615e9b8a3a324fc56c22d4749d3d11909907d1c42649d85797e5c92d0712f55110928e3a88caf24f49ca62918918d72860b525634c830972ae52c4d8d314e2dc488ca85c45f89951d2b26a849770bf212a188f9ae1a347cc68d75649555453c9189f9831329183597a28e88a9e27e2fc379862ca5089f95631e5a8a78a7b1e55c889a627e96a56604555772b24ec93816aac98121227e5f93525e2a22bc61a5aaa9290a781c95e425553522f25585653f6745e57d1795cc949220a14b4a793b12c5e451cb52522c825c4bcb51564b55514f5dc93973276c8808a95aaab0a3e5c82fc2fc4892a1a467a9e4b453caa94715548c51cb49a64b451d2b2e44d82445784f53c51d2d246618a389192293a7a00ea38ab65f84d2844b420d231232aca907129c122508ca0aa95e47cbf2960da558fa093284d30a109187d1a65085920cd08812a25b8cf0a72b61d40a76d429d951d49d94d284b512d1322c225ada942544aa84d2f45c408a5e93d03d1842ac4ba3e2a25aaaa4ec47c6514223e03d0ca29cbf16a284911a64b52b09182faaa9e89ea8e0b551c2ce5e9ab0b51568f9735542faa3a5aa89060451945092316452c9584b4bd13d5c5475e4b94c50b)
(br 133
(br 107
(k 8 20 0xea314345091022f62b6a98632ee14929a968e620c948f618a1426389525c1ab2541dc4c86517a2922bc2a9422143908b6144a95629c2f4af29e2d4508beb0e12a9685ea72268a7aea25a38af22726144b44e48b6cc4e5472922dc57815499344ac98a1392849105e8a795e3445b98a21440854c955e5090a708f92228e4c92f0910932647b28668851c99126509590a12041a4b50691322845b881122564535091871532ac61a3e2e6136a98f653c2845112e4aaa205d8e650c418bd8de4c8c52fa2dc2c85544a92206f254990911326297d25a8484a9022d4534a115156414f15eb991f10a284d125a425791d5310508d156cc9)
(br 104
(k 10 25 0xb4855a960be509394c42ad2d0a907b28c49973142244b511a3242e6bd95326661cbe96904298a2c4238b55cc9c85784c8ab29c2bc29ca6916bf820c45afe3a84257f2722645fcb92f52351c5bc22d474bc0ea938b92924bc43a9612614748c29c3b84197254d732bc24c8716b08b2d21d4c58da9387b57c54c9991d1065a464d4b2729f821cbd1332e42d45557b2f2a4899a5ab3a6227e116424554544bc8c519422c512bc0b10e41b499554bd0b92d4244a14c44c4a6a92a797e0b914f28e5cc51c5187515c2ec672fc378a39420ae4185190e0912925f8b949c6382ecbf146b3833d2312a538bb829cb92a6b38b50b149c5fd232ad3123c2769882bd310b99534c54f2fc4ed670bf4b4648cf26c1421425382bca72d464d2d08b1555cc2e6aa9330511429189c96a2fe5cc5c93f5a4af05d9729697e98853a769e849c9f8a116a2b215949d2316a159244849465f85792301986386748cb597e68c8b04583394e9187316a55816a49922c989693d2aaa985a8a997e51a8e057a46302554bf2b2a695d4e429a9694b19e4da6229e6493b56c37a0af0d61322f45151c6385594e91851d4f2fa5a404767d472de0eebb8c748c575492fc2f4af92d0bd4e4350af2843262feb79872b64bd2310e31c4305117a524b5053a466785e853a3a2ec2d56712313f4e4a7aee0a263a96988afa76a182caa797e0a94b428e524c8a3aaf85799f29ead853d5f3242e6ad9572be9d8f62ca4cd2718908e93b09932455a8e14e1ec9dabe25a234508ab1922a84258960ca31554cca1a7e0ab1cc52463c64d4951ca18bdae64e49697e272378558b11762e8c7851cab4b44b5730a3a5ab496e0765242bc4d8910b1554418a8a923d8b92d53104c8538a38b519251953156c38a38ce0a32fe584aaa62b782d2a394f20cb70a74fcaf04c94f214888bc9312dc5882f8af04c95ebd93f29cb90a8a622f49694d67c2849f9a92aa53428e57a621f44884895619d8b1793222aa5c96155c6381ecab8558c911c51d3f0a76dc31a5854715c20c2b85a94ec385d8ce1065b95e25a55c63b3e14ec58af8b753c51c5549faf22f2b0a221322c41acb92f51d0a30a31222142f94e2ec2348f0b70af22c15ca308d0a31eca720c17a518b10572bc5d8c70c65f8352654af38e584d98578b14745553107d594e9a8e15ea183381e4af2b64bc9f85b0af1a45f05f2dc638a70af10d510aead2234a893118e50d9f2ad0948d2b0bf0a326209307554d3f2fc39943153035993554a997e60c3994353449ca18988af2fd731b42fca10be2a61362a64fcc99722bcb98aaa125f85f91a0a32fc499423d855457851cbb2e45252b2763d96a2aa3120da55593156172a99834fcb994332416a50d5533c28c51cbb14d1471475cc670732ed31098a569f82d42d4bb4c5770bb5644fc4c99233d2d47c4742852d098898a7e959650af942c68930538a357c2be23a3a47ca797e256488ab95f2ec2fc2dd2b1b609a4d89112d2ecb527213b2b655c358bf2e6b48538b39530ae4ac3393f27aad84fc7714ebb95757c5b9923d8d789f893026a9253498a3a13f324ab9162841492d4264934fc3389f93122c6494d4e44e5a921216a3252d1ec31a3d976a589593909915f2fa296594c923a5d459cb0ad2c4a7e272cf89cae627e968b986b234ae809557c472725f95b53447c11d5f25a988da07b23a9686484ac9c95923a1f82961c2848311a2fd3f2622f82344896a4e4cf098943142af93915f13f02aa7e574848f6959432966a44fc57d434746253918917c6794e19e24ca68552dc27e4ad791422b262864a7a14ea1a9e27eb784988b31c18556d391220d6285610ada9a584ae8af87d3253d0c52ec2fc5353914298a4e050916c494d25a52c15e29d1d50c594614ae96531422c4189334e655794e55748d13)
(br 137
(br 98
(k 9 21 0x4ac9f89593f55498850a7a13f4f5271572e65bc29d5f13d05b8f621c29a4594a19757d314ac264752844ad1d0952ed2d0b709929d8515727a4fc8e92b53c0b7284678b29460aa63848a4e918f215515527a4198518e91a960ea0e69593614a0ce25431d2b12312b294790991645c49181548b2653913914ab485128422c3392d0f248c08b2f55524424c9195e2944b49b17336cb108f9272be4cd7308b2bc969655640993125095956c968c492aa489c8919221551eca114a8886253f24650c968aa8c7a7e52531424bf09f96e1425243d95e30c24d231760be0f43d8ca2fc4c875136ad8c2853c5faaa3dae2172276a486a0a11ec4303f14c30e3187524e9191614e1326545ba4614e17da70a71f4a99570911729fa7a12764456d4914459c4b5490c34f42994a2922924581f8172b895e408bb15b30c30ca35546d0538f627610249d3f2bc56c5549148c6189394a548aa86d14a8b8538a536cc90bb0bb55c588af1460c62442c42c46d0632948b09133c4c94e13b4f4b9a2e11e07333ca72546d88b97a2225246448112a2923c88ead25546d8bd09907a6452d21c2942bd730c390e14aab9234aca785289188753c0c652ae61161b52b13225453ccf1b65391711714a264254a72fdb5029c3194a48d2b0590918b2959771622aeb98c2a3e408ab8a74f414a9ea2e2e621cbd0a72fc4acdb62c0ca59c958bf21c21c6792323e55d9d0b916228c578bf5c421c519570dc14f21d670874acb98bf23e23836c458a35dc570a10bf5548f95f2465cc9593b262c38458591422760af6145094a5cc650b114a178410a52541b450a9e0821945f0952fc678db29c2fd1769cd3)
(k 10 23 0x204554d309c96e1a4538bb1ec2ec6d0a7294988508a51062eccd9912fa5548f13f26c27a529792b64fc0d6538b71869193906d2445349f822ca716e1c8bb5e44ca461230e4a513f63427e91a7a41825829cbb48c4d05b9462643d8c22c448c34eaf84b16e1629183d9061ad2b09f94630d39122508bb92308d554b889fa720f62ec2aaaba460c24fcb7a7241845a3aa58528518419769186b12b2465082ed23184588de14a23422c1f8508af0f65e86308328c2c52748c1069191d52c7908b05390209b0a315f2c48b1ec3f05aad85249eab64c85395513228c6303683b8a116e23c4d96214e30826a920c24c90214e9193d4fc154154b12942945da2e6480ccbb14e48ccf07f17633c0ee2bccf16e17633c2996216e23d3f0f60da5192a22e508534b748c5380ee5b89d86909fa624394e3687911e1111b426236a7648c969462342ec5192a0da2444a8349624442c5230d41ac9914245829c2be988c628c4c8c322c5b85d90e12a8b94a0a707b18452b1a1b42aa23e324650fe2ec1948315723ca78da1dc1fc9588614e194a50329066781b4a30bb294508a6b28b9a620da0d24b429ca115f4445307612a21c770cf0da359624084742bccf5e4b893909a16e0ee1fca318448d2b01b4a31dcb12f4d32e412d03b946408969763d853c309026788e8bb0c25283b85799e25a5486494a8b81ec8719ebc9725a814d2c4bc9722549685e4b9192b485cd1724e53c9f95d192aa8a6a9236896a7a2aa0fab494214923e2d49e96517aa68710552845108b29634c5e82dd4f534968bd8aeab605e97129aad9bf26653d270fcc7830eb9ab652496aeeaa8aa89395556c2c45d98b14e958d7a6624e4cc9690eaf843ade2b62f45d8c909e96e6992d47c52c52d3923a266aa89a90927a2e4a4ab624eb48bb45c0fa05522d3d12a142a4b1214e5c9554fc7b04aa9212b2855d0992e42724aa2e15445c8e98605b154478c32f26d94a14a2be508488fa2e65c84acaaabe0aa9f8bd08b1935cc4c9725385e8952dc1f4c711113913925423caa9724448b18e0b21d448845992508508b92f52748c292bd848cbd94912322c5cabe5396f06f12d254a490e23a256538870ea5e81d4952725b8b995f0a12648f8338910aaa722f495ae626c1165797647cb10610bd4245f43887d1722d4b1292d085e8ea938a99b6099284a489ca3e48cc7050ae21322f45651f272aa9690bd0daaf8be9752aaa48588b54b53f4c4bf))
(k 9 20 0x8e992294a68a129ca597718656cac823c4249f8a1132294a710615e4d99214a8e89fa961a6294c3176a78958a74c41325385889b3242865891d17623a698a51862dd5715b25ea48698a54ac28661942214c515f29a27aad8c318a5549f96915f294a58a7824c52a6ab992b27e12669a122ca15e9c93f0b99692bcaa909122294628b753d59069a1252caa8529865a453cc95241a652c2f95530c998698f64fca994218614a2654f2d20c44cc528512aa5781548b1332bc154d31532960694e4d3604a10a695f154b484885090e2646513927e53cba969295494c44ac53ca3ae615ed3a3a5f8548b28419471871ec619175545546d4fc52884861931554b28aaa8e525094b44245d2725ec1d464b22146a793b25c4b45c89129e20ca68a50830adae2604a693252454a62508106618ab87b26ca90aca7e4ec81061952528c88c8aca9683253f24e614a68aaa6250a96212212a593d0975dc50c1424ca625652d5cc4bcbb0a50992e42e5552920792854b041244888508792c45cc5c8c332416253d552724ec3c92f0a652d590830c31724b9590ce0c35545d8931dc53852931424212538af2c495098b4e159254509091cc254312ca96829a9d8be0af4ec7745c126508bb1021220832854722228cb9098922424b10a7aaa4b4af2f4d3053ca197755461851c990a789652c6192e2bc264b134cb90910f229c388b13142924884888724e5c84987530ca109894b24e50949067564153245310a12bc2455913630d551554444c428eaea962e618a368245711ec4b84b8f210e8894d55450cb14242444183d91113152cbb12e1062eca52e4951552e6255171310a15545894331c554639922121720ce176c8a621d4472ee0bd28e5caca2c4648b52b29697e8f923))))
(br 137
(br 98
(k 10 24 0x459921a69f8b309b14608b116b894a2bead85f4f4b486d052d5b0635948b5242dc4f8b895b30d5513d292688424529861d4af89ea761aca93244fc9e969322564bca5a27a5249c93723e2ee5653f2b613d30e4589f2665649691f2729d89f97a6982049e9621024899e09f1066796688869a9a25a61c52899ade0b657c618bd19e444d34740911422c84f93b324594bc8ab9672f64aca98b2a9ead85292726e64d331ec6341a264aca4ec99a7e2cc1649e99e88a820c317a3d95f15f2944e51d0da0b89622f48496e5985988894a4dca086d5ac9889685b88898647d3f29216e288ada8215b27a1e44c92a5286d0b12cc98aa6192a684d8a51732c4db2fc1323c869a9a285190aa8db05d85c97a17a27c4095e418db2cc2725782bcb91b6418da09936d3b1428c84cc5e9062844f53f1762aa1769e93b56c6d8244a1212122ad881166174d09110a11bd411ec30ca50ba9654fc6d8bb30a176599554dc1d42bc8333c13e106509722ec209091091e45c4a523a9684cc9b02388b17aaa82587f4e47b04d899254a523a2aa2942847b36c294bb0990d126cae88b07d212294b10a32bc6196627255426c5b9622ec6d8a51b4bf0ab8baab69e94923a4e415e47d911395549689f13608e4b5491712b69e8ada32a68af919133554092afa7a4dc5345f6142aa2f8c19162120fa458b8941294c48d1102ad9330c48c356c6d0bf36d3f3241b415e4085c9622645085c86f4e58f07b5ac648db0db27652c4e460d715941ed1f17311630d5515517b5946d8c923a2fa7e0f69e89997930a13661565043ae20c94448b15e2ed3d08b1b4474c29020649420a61fd1125a4ed3d2f25248493e52836d3b05b2941f5111112e42c48488f972968bd0952bcb31191622442969685296b4ec52caaa222721024455547c9b04ca7213eaaa7a679a68b8aa83a93b12b16e344574959625f8888aaa8229a9d8aca5a648c485c9921d453491222504a10bd1a72564ec5795d2de049af6a6b3261d574e41942fcaf2be08b2146394b5348495d08b922379751314b4bb56c29c1254b05b8aaaaea68a5a9e2b25554112b31c504aa94345c61d3956c9f93720c55456d39055d5553c9c9061222086397627206b0c30de57d9761c5059d3062ed790a15546145e54f56d2b0b71795cc508aab0a2f29c85c817acb8a161cc18c3ab6bc955176106cea5632822c318c32e40449f093284c899212b2aa50895962122848bb15b324bf09594156c5e59d12b61c9689b94f2964fcad99228428264b226882be958ca9922a8a69721924aca598b424ac96f03c8a114e5c850a4e17952d954e46f422c578990af2ecab97f564afa6e8caca13f4dc62c5ed375544dd8709fa6e9595b26215b23253c5553717626e95aca2b65789b99e4b5790c295515c3f94f1b71862ec6497f2561bc4a8bd56c13257c575e42322bb063469b8aaa2eab9a617e2849d896845aaa4c824cbb11718e4dc2093f554a9083099142115551972ccb909117627cd30a11723c84f8bb2222f26245d9221042a85494ac6852ca128612652cbda7e1171725095b1e409f2856549c4fcd315503c9264449faca9b8a691708b4fc575372bd390d488b0b31a25b8a695e2ec8308526e3c93b13f28457cc315f1874dcd307331d2b08b0914dc11630ca549c22cb708b14a8b83cb2a4642081223d9162140fc7908b45c27c6b03c9463197234422e5784f8a5127344930b722e6182d93715e698fa22e294938a72a4c94f523)
(br 104
(k 9 33 0xa6a320d6123146918b51ac6f06b67c1f5731575741325987e0a348d7712312c5345f08b86725a21c6f1b422ea59270ea53ca492b28250d5f0938de5749696754c9d84b52308b5049593929e55c45cb28b54ec12a2690e3d848c750a91461c96e36cbb56c0bf1571791344c8489091d4244af48c48d191433255b02a52316e19257859946adaca5d8a115c0b917a1f42a49116e2d4338951165d8548eaad85196627c508c21229f822e4b4a0ab64ec5b9761b64443c8da1763a8ad9062449c8a113e3f84289f14613e3c82fa4d4af25a4c8db2ca2cc4a97e27e5a8a12c42cc17e2468497528212250c4ed5724e1fab607eb98848fa03e9572be91ab662c88aca5d8a10d649891823434eadaf2166505572ecc59372ce3d93f1422c4a7065c8324eaf89397e5bcb3896aae4ed310b319212b26c11659859a563e845d951392563e9461a4464b918b286648db2c4058a7e649572fe4e47d13915e5986924c4881cc0ea9c95e9189f0b90691792e4a31365052b12236c48d3529c1f422cb312b0b74b5230234b324696888aea5c89108b12d48c5f13b25a0b94b43a87d11655d1129a2768bb323161162dc9385b8fa4ed2329a2ccaf2ec2ec4b52b12b4ec2bc45a7255c9fa629e91d02dd1d22e3681469f829ca34443a96e0a723a9fa7627e8b87f12629657d4d1ec26a5f9b622e50c22e5792b29a4dc325671ecbb03fa8226c5c86d95e11a126418bf4b42c45da9616e9b853942312505192cc1221d4b527698a661924dc8889687b1924fcb993714913f52d3945c5ac930bb0bb4b498aa622e4dd3b47c48c2d4b311913d0831663c96a2e53913926c4fc5251913948c8d13107f16a5988b93696827249a4648820d2316a08b93d15f6348fb963596f09916ada9334b42324a95e4e4bb0d0826ebd8f64b5791625a89b474cf)
(br 95
(k 9 23 0xaaa6a4c4554a685945b8a757c2853f17334c598aab3a45c2b29fa6e16f53d814d44fc50a622aaab94936ca085ca2205897229c11e939324587518e0f61624c84c9724a85ca2e2ae2e455d311f4262ab9812ca8ca460ee0be1625d94b14a1761223a89b96232e29c990af2caa684fc930bb2bcb2a4e3d85d927146116498a11bc116588c918c2844ac992cc2565883a94e63a461224445cab628c12412257916918b314a5d82b8be1362ec7f049116418a11110d22842a8911d40ee5d8a5325171171112ec8709b0ee28c498b32dc6189f88b95b28445c8c966302a99551734c456c9a9192aa4c54d36c48c284b1176465414f455464a3a0992845549a88b93f262579572722aa22e9ca9a5645554f035474a49b626aa088c8b91421d45b85da3a1623f92a12a2e5110b32f412aaf96b17a5385345b8bb2c4508910ea5044c95f17a444930a119236cab85ea2245c1426d8ea61a6613d0a509914a3f942424648bb45c5545da920bb45c22e5094a14259a2222e126488889621112541eca14d46496e12a14a09eaba5d8b11ec4d93f45cb585baa65c82e48307f2446487530c5ac9b9534c51f)
(k 10 23 0x1161555ccafa6a264638851229f862c2a88f4eca52622762ae4dcc92ec5b8830c914e1a645c7b05f4dc4f49b879272524b494d16e5286484f4a69392c45794a30d3b09b93d1164fd3b4c4a113705249d8be57ca14fd1909d89118e9f94910a2865288347434c9d85ad1f13334c4d84cd352569d888a7a53869a3a54c4cc4191d27c07b34d4d2b628c4186d45c1dc2053313622c2763683d96e2761928ba3e1021029db0a698b985b8f6bc83ca7a23e98834d3d13e26c3244fa224740f26992d27a2553329428c528c911612a294254b7256699312841ed192c44ac538459a614e3f8911060a114e3248c87f106518f62544fa461a6244c30d32ca15313e58ac25248c858a7625a4d48c967069a2e23464869a768f84ec1524686f16a8ba5a116698c956c12d2768b9732961028c9591a6adad226a4f8f611627c9d8a493d4b43251126e1320f64a88b10e06922d1134c0ca968d32d4a518529a8e84d53b4c41174442bc7b15559457d2d22c29c2657d2ae13522c22d431574b51708c9164f45394f256c1822cb127a11eb2845a5aa684f4a790629c65cbe8ee34c4956c4ac9691164c4f445c9e91e27c98a76919761551615f4670911544ecaaa462aa5d90915e12a9b811a5da2e0b52ec58a6a1528e8cba469684f8bb26c30c4892316e4dc790bb06193e25a5d85d9062f41525d95e2aa5aa2e8c81855516e134a68bb1110742bc47cbb25a4a8b285884892a2b6255390951622bcbb4d47705d9392042ed3d4ec17604d59c810bb2aa24459d1f27a2c93612a4184196e0b12043d8530d65783429e936122b28831352dc5a85d8912bc2aa8f9323ba2e27645c594bb48c30d1d0770b15848e84b1862dc419192f4d333cb90a795219e4ec4f88b9765c89880de4a95e30ca911108306b27a28d1713e5d8be93906b27c8e8be9764eccf08307f0469165f55b19e5d8de5ca461721612e55b0678aa8aa93319eb299d4b4d0972184a487d12a469412044445b8679232561f48d23e3c8b104cab62f42349ea2e27c2642dc8d0bb0bb272b2a4622e4a88317a678264cf29c2645da6603095b45cbb0f22e22dc53a7a15e9997213e0cf4e5232569d848c9d93e1d4959621326da320aca4645c2d656449a3248d812622949a91d23e4c8988a523e29c4995244423e0cc7f09c95352c56d1107b232232ad8666784b4cf22e5d88ba7a4ac1851d0850ee4ad230bb2ca4f495896a3e29c1d09f1764f45392b23a9d97211f06329cb91f4b509d90907a56c48c2128b99e15e6da324c91f0990990811174f5571dc1f48b14607d0e23b93604d8ee0fa4f8994ec3f15b25456c2763e8ee2544d04d2324252d13d2944e48b93b0f28f84a97a5883ca22176444889350b14b44c8de2bc8c877116254684570aaa3e22c22d3d4e5170bb1324184196e2725392b0b74744d445cb284d95b47d3917d0039024d452a2e53caf9592ec1dcb70c69764d53b0554bb26d110b7474cf0a703787714e53d5b2ec4fc5d99e475232e4d306f14a27c5b83e8850fe13f4ec9ba322949895336ca08aa8464574e422e4595f1fc9d89ba569185c9394440b948c4f496a2e4fcb15bc2562723a9711b69e82bcdb2464fd3b0c72645e891a825385c82dcb129e919530a74ec3784d91936c619410b145d5b13d13d554ad9690ce2a45c81e46d8ee4e44d89527d35016a9c95513e19c5b8a94f4a71624982dca725a26c34cb126e4642c414a9b92d26c2e46d84f9391a65ba3220d170b724c3029aa8227a13624d7f152524b88a74441d52b26299815d3907f5c496841a6a2aa4d44e5172dc4d4c31174ed1f284b3))))
(k 10 24 0x2ee294508bb27e2cc558af2662ae0d15a53b15e4e54301924dae62dc5d8c54ec9b8770b32bc419a627661815e599a63250903490914a64852a6e13b324c513b30c2acb356c1dc14a524588ee2149fab62e65793326e284bf14b09751cb293f0b333c4fd5b1a22a227c31a65555314504bb26e29a5e8bfaca1a267a462b650cdb04e4a116a27c558bb30c9186043dab615b2849f9b62ec9b1511412864da120c928e4e45b87b30c9989e9a6b3864825d3d13e15134cad9232ed432e41232ec25cdb50cd11230bb09b34cc528e28e172a18b724628ccf15628e3245d91e1a65085d89b2861dcd10a118a6da6e0a19865086993227c3f8a90849b65881c8af3445c8cf0919a236cbb0b3aca1b6a494316719ea6a7259a768c85d95b35c4b435a698b293d29a28e558599a65d82c49727e64a761a60a720c204b1053906c99661662c414e598830be6987f1554cc67192162544698424672621dc9d8a72ccbb0b2a66bb8a194f13917617d3b05b8bb4c44398b0aba625585ba9e9581fc5f30d4d0988b30b3059962558ce958830419a64ec7f14730c9715908134c16ea69654e429c12aac9069985ad3355426e5da8651ccf4bc25e4a4bb94f2624cc9d98609b4ed1707512b4bc4ad312d625ead89da9625e6484c52b42412e5ac4c49d96e24d2f2ccac85ac2b69788ba12b89865654313d0b3192a79592624ad334644e537084884a7654828d311664ec99a321374ed172ec564564bd19e0cf2b62bd2b1365ecbaa622cd19059a32c08a1aee176ac830c67a329d89d9314dc56d534bc185294a99774bc598aea621ec9d8cf2aa848166a592d4252904e5610912949e85ca8e52451d192224dd3b14720c4fc0a31622bc771369d92e20c52992166aa84b4a52ed1734cc501bc518b3156294c58989865cd2b286136bb82cd194cd2f2a60b334c30c30c5ca6697931192ac8aca524d48b80b7464a5a565352f12621c4bcab0951668897714745c34c94a8613115550c911551329586b126324c3424bf05c8af1665d4bb13901ecb90979925784d99e9d94f2ed191474d44ed110b54c42620b74ecb319252c2cd4f4bc48a5629256c2ad4b2a63244fd55067a7653459955051a2e8c8c92ec9685da86849a21264ec2dc4ec5189124ca10991fc31cc90b513b2648892d212204bb01ec579a250c6193f12e324508b34ecab35d1f01866b85f89c93f55468a565dc52a22534678aa9664dc30d2926a8f8314509aea18294a58cf276534aa93547d3327a48c2862720af604ab976172584618bf095172629832b6a1a4633c19e5d93604fa6650cc50c54f43155b13d26656cb105c93b2729185fa665d9668b85d9ae4ad1926236d27))))
(br 99
(k 0 0 0x0)
(br 113
(br 105
(br 139
(br 132
(k 7 12 0x2620a94dcc08bb4b44693b0cb4b4971112a40a32fd2d4c44ec98a9e5c84b4ab8ee14627ccb098972a791157425ca289daba4c427d4f2ca628a289d8bc8bf444659722ba6289544c4ec2e4989964b54d0b0a9a5e48894f316264999290ea1dcab97227c32cc555543)
(br 137
(k 10 22 0x4ec5841a47f18c1390fd571360fa1922b9460c665a7e0fe444ab09c8509564886b1061422e50b0a11cc244bb08d0fa2e44f10b2ae2ec1cccb09d0a11cc3f4fcb717f09d8b755d3f0832f40e24899626c628be0c5142264cb2762f4284a78bd2763f977136438558a788d0e62eca72ba12a20cbd2221dc196a790e3784a85ea7e2d43e9162442c65eaee5082854f2dc558c918a2ec438b593629e2f53b0790fa18acb85f09155c2f49b0c527a594a6848b022f2aa9454fc314388810f2634469526584ec65b022aa2ad3918d2a41ccbb1363b91105e9421540b4c50555dc32c5911927a494aa83697a088b02549450fe629360b21424d8cb17628e4a92214228a5a93b13a1845191912a4948881963c89e24a308911325e8559923141845086f0fe5b8fabf82445a8c92845b89508c8ee5d89d96b20c6280710dcbd1022d46484d2a458c7313b2ec9b0a114d2f45f53d24a152628ab1922dc5509b12a31426c4a8e62f81e85848b2f65ac9d97a19c648ab18a0c25b8fa0c22620fa3096e1021225baba1761a8ea93628a4f42f55d15d55da106113c2c2cb85f09b2043c88d2a4cb1331454dc284a3aaa28a92a22cf93e10213e9d87b1962ec316ab98d51c27a1d4a149c32c6f16e1392ba2c64693155455c4a82341534650a7a12a49c6f01b46531aaaa4a4885e460a322f4aa82c92a17927a4f87507b15c65891075122d1977284555251cc2ba3087314d094aae468951dc1653b2221225085555d11a2843a85397649d3d050aaa1644d0a31320ababa2844aaaa4897a5c84e96527a0c11ed8d04f55d4ecaa8b210609cad662d8d2c2888888b61a43b8a122c165a3055d6b05918c8b29abb82dc285470b4408b0a768584e5111570e44457b0b61cc1468589f0e62588617a4fc6f18d0de1221229c84f0da1341ec6116a1cc430b9164cb18b157165271f4bf05b14714d5549c89f28416b4f4a12aa488c38b388129a9d9932c63b8508574a12442549d24e2d62e49b5943981224f8791721fc5ac750e62581d44f8f613e3f98f2fa2e81ec9b20c20c142b592227ca316b146378b590b1474ecbf10b172172c69610e65b97a1414f4928a39392c657555444cf)
(k 10 23 0x28ebc8bb514b982ec59ca9534db9810c087d0e60e49f0fe4bc9197a0b212e508c916696a3253c2fe2c64bd375149981f54d4fca7ac22f23144e89f94f5943f897096b822349c8a30cb93ebf95d12e25aa7a8e2f228e628b333c16aa38c514358d8f18304d27cc909f14e33ca3a2292832417cc51425487931e25c2a54f05156b2a43c89733c5da7a14e1760e65e84c8f618a408408be1472f48319207127c670bd0ba25a5386709e22c7715624a29c9790e18a324972a44bc6493a0c927c468992d429c4f417e538c95dc2d45bb465083b8be0632851b2aa2fc9e8509565383b8be4b45d8bd10c5dc2dca120c68ccb04ba6e29c9b08713e2fc5ba4a0558c916e9e95112eb99810c22742645eaca29e9185925a3785d85d97a4bc4b4cb05ea5a5f85d8bf51c4fc3189e9962f4a3ae606f51c5fa463892225a137245550bd464555390e63140ca48a4a67a620a14fc2848c99e19e2764d92a1dc254509312fc1569f82853d2fd7f0389425b8a18a10cf2224d850a62538919110b51361bca394e1224b85386f3242f4b71f44642fc5853b4949882452518a4c52f1435142f45853b0be25cc797d0de3245b9331429e90e9389d88ca5a29a0d22e64393718b49441a5a50c9e8a693d2845cd5d24ea78a28c14444ec5d8aa90246c4b4aaaba4c41645a92925a50a5e0962a6558ee27615c1dc348ba49c5081f94611a1dc408c902b906324a113c4b449d3d42c4c4ab0812621cc6f4fc2ec168319924b42fa0bab1ac24b48889e24405a05a64ac65f4488fe0c20772447f12729e2788607f10c1042d1062f84fc5092d20c102a790e1061fc338ae244648ab26c1fc32d3113f2626486704d9962646089153c889271bc9704b906086086488418fe15297a8a25e93829c5f07b15546c1f81855332c4c50b0de41827a8e0fa20c2a4bd0d2d0a9e2620dad08a893d20cc9098ac69996e1320722aa488c20d2a382b09e13d264830489295546354704f20d450a794e0ae508e628629e5854764c0e63d81ed7b1815ad4f216b18488c08c0b1aa3a760fa0ee4892e12242d2708706f16a4689119608c8c2134cb27a4c86592a444bb05d8b76e4a885ad7725a2f5630bb053a7e968bd1bc5152315127ab08a884c8b1923574508976b5550971572ec9ea8e9897e1422ae575550ae89b2445b97a17a284830834b420c20d2512255ca1841aba08a9e84d0910a3966308c78b75745497aa784192527a8885a92d1250670f61d446a8eb58a19220ce26892a7e9d8628bc8b511a419771361642caaa8184a14b41cc2fd5516e2a477245311471612f42453b2c64452733cb9)))
(br 133
(k 9 20 0xba8a3af213d5845a83ba9aa589885ca96b58a3a7253c2d45096e2aa5349d89c8b9232c094e13d12a2849125a22c5789a94e4b8172aa8bd2962742e5731792853118a17e17ea58731523149892b166928a582a4a72dd190b94ec2ae28a254b92cca7a8e28eb18634949f93b2620630b94fd8129e2a417518da34c48315514e2969f98f244392538b0a4a95820c53aaa2dcab94703e8ea599635745542b64ea622aa4aa7257a5e424494bf94f28e4f42a69294f1661829eae6142918b92620be14e8889317a52c59a4a5d4b093123c24cb91425b8479111bc494494874bc53c445252564b83e8b505093b262b094e9f84ecab95d09aab2bf94f25e9294714214f4954d1390b72442744c8a724ade8b90b92ae95a7a09907516e2f454b5e9292f02749e97d4957108f4ec19cbd16aa385c5471652b217a1644ca721c45aa4a2e4b1a9e07719c1dd3944c1dc0a72d47d11e92922b981424f5af244338ae8bd27a4d45ba9e58d3113d02447d0e2928b90c88a934a3396931450824a3a89e898b9a624fd470b529e494494c558d4b053d315149ea46578b985cc9129a9884e54f2ba9e8338752fe54c9d96308f11616a35e3b92235e9c8c50ae8ce59ae6928b38988bd0988ce9293d5cca6afa4ac4ec5f495a7251c4897514b5943155d30a29a4451317217a2bab292516e4ed3d1094d56914728a9197e938538b511355452c4fc9eac629a2969e95d17a4955513d0b744d3953c20caca3228a2724eca2a9e1728c92d4ac554302aa93b17aa792b1554645ac172489975c4aaa5a988aa96314f4aca58438c0aaa9889892b4644c5394bc604a595d42424a11e488b95a42b2929091724fd2b13b17a9e93149ccf)
(k 10 26 0x29a14d33d47147544b288c98a614bca3655c2328d94b2ba4d5371474943253f04c8b92ba9b8554264a68b50b54dc4dc928b52f5471062ed192462dc5744b49b9412f24942f53f2baa39711922ecb90a12451b05551b4dd2f0578de23650d1127a4da8a05392527e2e49795d5e4cf2e659c0af176a389f4fcbf11950c9184945a87d2bc2bcbd0af0b517213a4c99ea39111223249195d4dc9ea7658c2d648caf1232e4a393f26615e67a6253c051d3727e5ad450e62a4514b72462ec97a325780a751c9299e2fcaf25e4385149f89733c4b53724612d4dd1108dab29789fa625c96327653d2b0bb0a0a8ea284d9924e4489352ba93813551c9daba5a5252fa15e958988a398a05799e628d39472e55502525b95eaaa4625418a5e4b9826547276578cb14756d5d16e929330950aaa4a05b8fa92aba15e2645c8c909f1f4c52fa8d8a96340976348d4ad371475349392d4241041c42ba3183097a2747d2220c64f4a127c27c5511912a368690a92e44389e899ab24a49a86586d48c4cc36aee3f85e89f3064a49e81dc4f8fe1a56b0f64aca39060772545f0548da17a504918ab26abb9334fc16e22d232565dc18d4b0a3aba52d3b15d13d48cbb8276aea4652c8d9110f44ec4f1314e45749c8a78c546ca5a8e4f84f52328a4949a97129a07719f2dd710cb5341ec15c3b93e3020e65a96e5ea8e1252965e81e49f2eec68b2a9a0f6318539472ae5d4b290226a91a769f8338574bd0ae8fa4c92948c27291b024d419d4b12917c8486909f18a2449892b4ec27a3e9311425b81ec45923574a5972b597e27a16e2725588734e63cc084f53960c2f69195252c0c62526588d035a7ab889d17146c1acbd0b52129584a88d1225596eb593b4dcaf04ac4445eb961654ad9b176258508665f8630be0d6066a391e0632f53f05189893a5b89913629c6f0bd0870ccaf04786b2dd830a115b2dc9f8f613d2f4ab1452722ce5785e89f8f627ab28af51c4fcc90949765b84f49895e3253548d27031aee27c5745acaf59c5a4604b295d5549e9252dc564266bd8875544e54d11b504bd0c9aca26c558aa8ab604a708d90e9d8284870332765782708e2fc5b8a706f26c19c4cc3b0af1334ecb5a9615e21cbd2c62d616e2ca57a9629c4653b13d6701364c8aa8c24397a0ce14646c2387657838a120e65f84196a2765393e0af66cc596b68c0b6538b51221d41184310619c5b89f0a627a35ad663c3065551b11b66cb194b16e1995e1322585a8f63020f621c52c8f0aab02db86e10652d8f08313c136b586b2bcbd02b06e2f28d93111e61d3b1dc1610dc5796b2f4336a589d17ab293b4ac1942441b4a72e49e85e93d28427a5488131418a4d5412c24e969445470a313e17a4e8b51551364d49e9420de5793329a07b17a2bc95a8e46ca58ab14717a346c796560c494a59692829d8a38a58a926c5593b15ec3826d5506f264b293527abb8ee2ee2f4570a9073152534b2a3664c285390af4f4a70af0af09e8c63b856c7714e5ec55b060f62ad8f244296508af20cb74fc634aa860416a2eac250850a625943685098aae9391452742d6204488aaa362e871262142628aa85594b0c56058d2622d6be854a6a2ba9d91a0b551452d1918a4e9392bc2b24e4bd9292f24cd5511b26c51d5d276132b08184b0977136ce86955563c9d848848a7213c5495d5956b1772d4bd1452aa888a082456b2964d4990889524fca72729ea6e0b74cc538b53024443989b13d2229c8509220a11322d52b2b62fc16a259462ce4d9390f65e818a55a5618c4d9832bd2733d13)))
(br 132
(br 146
(k 9 23 0x13b0aa8bea8e9a99e286ab9731575a42fd4f0b52dc1572bd350b8b0651c6596e0b92a45b89d8af172234c518267852c9d0ea5aa6e17e5dca3965276648a182fcbb51cab8a30c54c408d6353f17b15abe9310a3acaa695d00f65d98aae94d2f2a1aaa4ec2a43a86b97615332418a64a76564bf8d728eae86784d2865a8648614cf49cb996b2aa2341b45a95724e16a2349d0c25b84ea862e6d2a9a0ad274b51565fc64a4e09d24e5a8ad1725b82b5271340348e24e922194bb12718424e4e86512254898b4216abc8bcb4a1562a4648d76257d52c10613e568a30ab5744695233c6b856435c2e8ab93e2aa5c8910caae828d5d6341ae6298d2b41ae2e89f5f44695209a6592e0625f8c684689e0ab52c8d8cb15a6285593613b13d7b0612440fa4889d2ba5b85656b55c938bf2bc2764e88d19d5c45c8ad09a684aa8750938ea55dad2d53704da8e5ac17635d4709f2bd7b04695e35ca904ea9a2e40da4e88d16a20cd0838acaa985782bd571acb193f197244bd89b0f613a5da8e04aaa631830a9a1c4392dc62435d530d71761536249515a2e4a196e558535890af51c15e5baa62e4c30a904d13a5699e96a3e27e2b29ba5624e04ac9349c9d87b51c2d4aa9865f82d4bf27c1765f99229c16a2fcaaa9a60c3145d8af21cb7047cc49351765ba962bc5dcbf14e558ab8176889922bd275a42ca234628a693a2762ac468bf2aa314ad0ab28eae82b4b52bd4b33d1305b9ae29633d5711a1ae548c917e28c608b512d2e653c649472760cf2d42fd3b1920b192e2e4cf4b43f8a69612ba264172968c55545353b15a5784b93115a2aa579472dc2dcd752c28c6b95350c1b732669c51a8e968b2a9a5ec6494f0b2aaa29aa38c91aea5aae8f84ec5553147ca38c92d28d89a8578a695a0b0a9aa384d2fcd088d0c23146785a92e28e3a85aac62c655862992a592b49d0b)
(br 152
(k 9 25 0x15b23e5695b19e4e8cb5354b2465d452d4508da96aa805d5bd7d0cb5349daa25e42509d59410629a9a93a4dca29551641f4750c94b415545ca713417ea884885f93a32c8ba9a6844f8752641d42aaa88aaa3e4ec969792b46508b8a70ad29a67aa24b419e9692359445c7507549c26aa893b29a2643688d25a5f97209d11a21645d2d2ac1a8a70821342346515d25a9188b88d2b42aa47c51c9ab3a4eca68752b4a283aa5a594b514d2aa4b4204b715145cd08753246b95219211a2f22e461192ce9650c8aca534228ad5542b5850969725942085d1945542e49b9552b4b51510ad29a4b51714d49c30856b422ca678d71342a4618ea08313e35c568e22dc648b511f1f49d0286968c2544a917e1522445c9792b429aa88fa5192e0a9674c2849d4d04896aa38fa0fa9b8594714ac9184caaa039b3a5a92d24e5345349693a48cbc95a0bf16e3892335c2968592d1470ab4ac594a394d2a62ca3aaaa1755549d8bf1fd1f0aeaaa8d8a6a4e28e9b89ba4616e6b9725784d406d2151715e33c6baaa5487d11a6288f86588b95d47c9d97315e52c5f89d147535511174b422e9694b1922ac4f8969232e4a92864d447c274ad2dc08ba3eaa935574c50c523e6b82fd4d49cbb)
(br 98
(k 8 17 0x2565142a4b098d26a1415148f88db1a1649a95ec2857b2230430491917256594a2af216151425c9585f833d550bf51c4fade24628a9b92e5789d16128c9382fc9584d99248d5511f1568993527649cbb123097097305375e58d2341234dc2fd132ea50c2fc41842cbf2bd1f13a28c9d8f206b9170415e4b0a6e4b9521c4246579430cf2a5350d70d745c93935324ad018555d432c64a55545c5782b4bf0ad48c48c8d9822742bca315215e2e49715a2643c88d1473051b2c2678aa96145d370c92462fcbb1ae055a824695e2b44289919215e5485ad4b2c646c2bcab91b1529490b25c2ae549290d752c6bd6328c504a391b50d5504c88d5048996723658ca594f2c22aaa389d2ec9da3e49d5d)
(br 92
(k 10 25 0x21613f147634be86357b5045453314742c4a5435541b45aaca151156aaaba16e1d4beaaa6350b2662ca93929094aaaa1850d29276d486d46b8b750d412a2a685454109fa8e176a18c6a8249c9d97e2a215aa09a12d42aeaaabace8aa9928f809fa865a854a664a51f2ba1d44fd8d0b521447d11554b288584a55550cab93b534a2a2e33a575231672460a945c5f82d4bea7e23e57a1617e5b82ad3f33c29a5a8b715e998a68cf10e59c948b74d55502fc8fa162a55511f2dc9a8a099ece8a5a4e8980b71974a54b53452d7f29e5d41525c54d55c2dd471472ec16ec09634fc2dc4b95350d1f0b74cc9a9234b42824ccabaaa4d445c2225694d555431aec28a288d89f9170a909195252d3f2b45f47d11b57447c5751b1bc2a58d54415a548bf28c968654af2ae50c9196322e31a999134a428e47cbe92354450d2d2d455c08faa25198d2a46343d1322143eaba252968c20a30a96346baf63aaaa0bdaba2d69692324e50d2928a2aa3a9853425f4c14dc16e4fc6582358d47cb28a924617e141444a9a3e5957d28623e9691313f0a955c51a16aa9274ac19625685855a4645c48c8b94705ba4645d375f44b4176325511524b51f26a04d46d37226c6842ca1a5a216468d71d46e496850c518558b72bd4b2ea29650d6347c26e22e968a355cd2b3a25ac68658a5a5a5da5221628e28e8585a885a5a9f94147c89935595550c686588da3e50d372aeaa93b25a4d4939132caaeb220ea23e94823eaaaa21574fca2a163044dc8f8aa8aaa1645c2ad110e48d09fa16b2889a6abe943018148d172a45fa8619e51c9d9292a61ae91865a2e9b82a2b09432369b93b47c47c89976ae8156918bea2e0ba9491113f634c0aaa26ec299d0578da0f45a99d31ab8845d515a4555752c215eae85a8ea23617e5a8a322250d352b450c6b88ba8e4cca782fa4b8d755cb78abaf653c5ec42d552fa63d4b2662961712c6a5ad60b1ad6b2a7e2aaa396e27e28e12eb5aaabf8a3a862ca2d6a19335d44a4b1aba8f86556b28e2f68b93b0aaa2e9992b2229b8aa94348c48d354b579)
(k 10 25 0x1131372348b81344695229a6086348d2ed1f1411922fc30465d370af0bd96e8f90b10426e578fa32d8d14126ea8b8223e04697e47c4895ec68c1164226c6b5221650c94860441634b29230b74ac9b9a94b46049a8b705a8e685829caf2864dc1774dd232d633c445171752ee8f8578658f2104468bb0b508f92e48c692a5290d710b17150d1f1d41e45492908f992998192bd95228c2a49192b5453711f2ed8d55432c9d809ea596a8f8a187b306548549832bc2bc9d94329d4d0a91372ae57abab08858a68af16a234648a92ea574a8847c4448ba46a8899a520da8585a90b44d555859d02ecbf152aa867a1635c04c9322a483544968a0855aa24a825d0b1d417658d8d4a55519620868d7d054996c692d2ea192584544b096abf859176108418252451f18d2c25449db0a1552a44895153493850424c8f8bb2225fdad2b609547d4d0b54a448aaa4b54326a12317e2165a8584a94a45d9115544889d44dc114d1922a42442ec5a83256102bd614dc75111504a90af4a42d4b75ec23652d374d41d49493542c4a45aa86aa9a10c91524eb5256821630ca396329e6d4c6a3e0f208d8821762ac64a828f8c16348d26a1574b426a969529b847d2950c246a88a88bf16e32cab85b8d748c46d1716a9b90b0b59415449b8d750c1d45f8b70bf4d5131172e25dc9a94711b6746749b8d755c4dd8d25a9495a0b55446b91f1323041c84d06b95a948fa21654ca38bf29e48c888a3a2eb2aaa2759108b828e4b8b59565b8c194750c25c578bf42d1f2460da12e48c5a9522ee4a8490ba4d48882eca1a5a42c2d45ed370bbb5a52db906e54b1768fa5a5485ba6a9485a8578da12816aa38bf0d748dad26a408418970cf15e1a4b51d4ad0cf23e45c8889b92a2fc4081372a4b747ca185ba5627c5992317e176041174919221761e819052094408492b45aa5a12e14316e2522e94f47c9aa5a6091a17e2168b8cf1940d222e48d370449a833d474ac88afa17630415e15e558b51828f82351f45d2d2fa2c850c8fb721d49a89ba52ae835c8f95a2d4608faaaaf20bf2745592337a0c4d286d2ea154ae83d11a2a471)))))
(br 96
(br 137
(k 10 22 0xb93124942ac1565da7e4cc4cc7d0bb28c2145f4642a4558fe1564d8bda9e2c63250b0a3a7a24a272282275255ccc908f254c28b913529ab085a4c928a575870c34dc17a9e93548c514a68ab4645049b8b909d464b549c2ac4f58913b1569a97b1472d4858a585054728417a23ea5a4a4a5530bd27a535190ab42c6d82ea9e8c551c5a8ab13d2ba9c8a29764d523030d7d2845c91918a5749a8db4dd272bc244504bb27223242c554ab1192ec2ed2355c4fd7317f4445ec42d5753c4f4b5855c832729f91b05047d57414235eae8fa504629232329e89ea662325a9350952325e95e2ba13c4fd3914e45c549469b82bd1b2964e499842d3f45c52c398bb29eb9852c99a6e8885d91ea3829eab8559232bc5d42eab994b13c15c619332bc4783e8fe508258bb2f53d05053d2848c92507f2223e8959174cc6d93a08f15729a4e4a14f44698516a33ab0a522c2b388b81b4ab2223e9231761392ac8895d494c549c27a3e92515d26aaa81f53728c8b8bb05c98aa084dca092715e4cd3d1414d414c4d4488fa46d55284618998bb13d28cc904e55526a574a12d51f2dc31a5f56f16e09e9a84ed350a72bd5d2aa14b55c2bc4f31412355cc54e429a2654763c318ab0ee29c5b92664c1cc5b8c515e46ca105a92551c48ca74ec48d5713d2ae314aca729f853ca098a2de9aa220a327e859572820faaa8770a30731f44948da7e2d4b71591729a80ee3eaba0fa9a89aa822d53747c1728f95718a29cbb05ba722220f61ccb7216464a307723e5ecbb45c1174f4ae86d1b6315570aeac25789b94113d314d6a7218a284504b9a8a2aeaeaea0b0aae9e95d5f409910c57b3a52c574c54942e2a5a3e2824e492a6a15355c465470bb45c52caf282a691149cbf17909cb2a186489591472565c8c523605797224493a7a4e4aca820b38ba53d3727244431a8a5342e4b52841952511f09a1d45e847c47c8b8ba1222dcbd5ec8885aa6a50aaa2961374d414cc52bc23ea593712b2bd2709128cab07321624a8d83998a4ec2d47f11f2969397e15e0ce4ed2b27a09da8ea68b593b6342e53d1d4266a385a95ebf851411e9293727aa38ea5e82854717a4dc3990627e1472fe1cc538b72d657b1e45d55464cf)
(br 147
(k 8 22 0x851424945cc58c508bb55c14264a7627a594b193b2e45ea828b94b0af0b2a3e0da64a9a2ae47c1d41d4a3a3e2ecbe8b7534b90c316eba88f82ed174f5d10b484eb22a69892fa5d5a90a39722f52502554d2fa648bb24aca861ab28c82e4af19e2acb08c504894e1428b93f23e07d29c9da4a648a58534aea9621c5c97d494bf42c0de2fd610bf56c9e90b2a653d471225c49ca2e57451d4b0a9a2e56cb397f29e52ca19712724acb503ba32594ae93d12552cc90b2ab650c9593916a232648af296be9735149b828e1361f53b0bfaca3249d8bf2845ca7a55c0fe5097a12e2e4c50a194255c628b953d1715e145594a78bf1472bcab8bd18a859370bf9611725d85eaca282ac87d13d324584978bf172274bea8e8c812e2ed171729e92f16123c538af0b714729d0b26eaea461725a49c8bb2b25149b9234d41564cc9d18a4dc5e8b924628511)
(k 10 24 0x888a704d14746446420c7d25a574971190c91564cc7d27420c46455a4abc84b84ba8a4a89699e25a33ca11471766282ec9730e5bd3d45c0b351c9f8c52ae19ea285e48f96352c95a5e8582ca3a93716a1cccf46c5f816533d1b51c9ea96214b7a8a4bc4d51f17926e4bc8fb522162768db2a2ed1902351932a5f89596e1a4488a3a169184fc4f50b2fc6789c97147c48c9ea6e534a092d53c1371f4a09232662ed3d05f8a147c47cbd24a31496a9e25a26e8fac626e27a628cf30a495450950ea47ca28c52ba4ed1b444af08d826e67a5625a2365ea8e53446c9ba764bd1912353c18a91a2213b1634bc67a320b54bc5fa4a53d0b05753b26e554a08bd4948ca3e57ab208db1aaa92526a5f4a688d85b91f1512d416a8fa5609a53a5a4d4928458a71512d54d08fb1a594a09353062e88f88fa9a3e97d4642ae47d4d08d49404b96a8f9355e45391913f4bc5c5474b50b1371471472fc4283996e5744b51b11917e5d8968968911769f85b8fe1225f88325c5bc2365f92d11b4dd7b2ca88a2e16e578232968851d4ae8a183aa3612a4ba2e2c63388333c36c67a560e650d2f12b25e51c494b391945c25cbf2e628e2dd4b42d4511704c97e2328bafa28a554579775745bc45d3f21652c95a7a2fa45c9ea6e918574a082bcab13d2fca18cf24aaa93326e1514dd2d0bc99e95a222864452316b2a248c6289fac624aab9970a891124a684b2a6e3143a8bb46c48c9ea868b856c4dc5daf665d1714222e5f94118a4aca593563464cb795d26aa6847c25c8f8cf14e5f8a922e55ca3a7a2d4a6a16a7847c92a3212b19e1f4928874640fa4951928653ca092b2fc15e9594724a33c975342d52d14b2324950b0a387d26e8ca7a5740af1f51f2564b485a222ba236678bf29c51c678910cf2ac438bb0a0a86464bf04188d08d2ed19222244ae888a821362cd2d25d171191174f5234ecb9033c4dc26942aaa2201c42555909729c750752e4cf51c3e9670fe58d191392ce85825ab195923225a4f4a094b4acaa92526e6794f12b4ec33d334fc44414c5b815a7623cbb93f05b91124a1dc52cc958c971f44dc558d216e2869e92222267820c5448c9432bab18bb25cb90c91762bd4f015eaba5a15e5e8a69436d45b89d1351f44b4b946436a4a87d13ab085ad2d4dc92ab20268bd5644b89d0af1f5190579374644899e25a5c93b29e4951b06785b92b28e28e2525ba7ab1a5a28e4ad190af49464a168f84ecbb1161574ec55d192aa2765d8b72e62762aebd93f50c24a4e53b42c9707f097192284a1a9e33d1b11116a14255c8f99222211e55cc94ec4dc9d99e1925daee34624a1568ca7e2328582ad2513b4645c97616e157554a3a7e28e45ab62b6a1896a362224fc9c93b2862226796f4dd4509714e998a18508a1a7e2a2b789ba9eaa8aaac219225cbd90b25a2cd2512529a32eaaa3e06492e55423e4b9529f8bb16e8cac68b828a9f93926627ebd89f85ca8aa18a1a7608da8a3f94f4dc4fd1945cac8af48cc3)))
(k 8 16 0x2bc0da5c8ac95728e29c2e5314bc4ed4546448c910af2dc888234a6a9e58c9292d28a15a08527d632446f4b4bb84292d5555112316e54892b1250d3109729a62a2e1110a7a5a15a4b55518a25a64a622d25053b09727692a2e2bc4ec5ba324d80bf565672e44c4af0b914d59d3b2225dc29a9da8e2dc9289129e8f82f5232821113255524a0b94c52d09692e5a81c51904fa9a28e968912542dd3115a12e1b4b90b92d492a3e6189a84d49f2ce16ebb85c9861dc578a393b2d51f23236d13))))
(k 0 0 0x0))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 w6 w7 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w7)) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) (blueAt w5)) (blueAt w6)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3.result
