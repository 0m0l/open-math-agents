import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3`: the innermost unequal reflection pair
is p = 105, the pairs inside p are folded, and 3 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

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
theorem closed104 : ClosedState 105 238 ((Nat.lor (Nat.shiftLeft 1 104) (Nat.shiftLeft 1 114)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 133) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112))) :=
(br 97
(br 136
(br 140
(br 134
(k 10 24 0x49d3117f4a46b92d1062e656caa9271275140b73653f28a54d7f32c33ca997118a52d3928218a49cc59670de53c648bf51c2d6a78b58bb514b195326228a9393f0578cb97e658d918ea58c18cb2e29c9414dc0975657b09729c498269529781a95a4cb19a5154b14b29cbf96329e59d170939968f8a59272d25ec0bac183fa4e59d5d28e4e433d4516328a62d1f26e2ee564aaa2e678b71372eca596728e5dca79712aa50453d2f11758c18d5d0bda62262468a92ee53d2d17147c17ec18ada8a33ccf85395e93aca12e2ca5798b19a09a2f60a20fe2ea4e4e92d20c13a8b97132412e2688530419eb295ac684bc9f8bda8a49c9c93a4c8988275633064186515314b564a79272fa2d2aa86652729eb28b60b6968d78bf8beb1aac88b2ce51ca994f1694c4b88bdaca2f6aa893a5a3f8658a72c62bca30d296931aa592d14b25a4698e9485ed2723e51414e9393917b1775149ca6228a9fa2e097169144a728256459851a5e4c84e8bf1666785649714533c938a2a5a5c45c5390b38cd144a2a6227222c6797d18ca0a6e62a862fe56c5987489bafe32ccf98f6fc13c4395b27c29e598a51ae978609bf14a8f84e453829139614a5045afe0b717c51a9e32d311d25b45fd2d1631ed710a70b6514a0a7e09f0e44fc7b09f5b42cd2f23e2b6a78d7183173574a584ea2e5b5451d2c585ed4f2823362febda8658c53c4da6e54c5fcb69372a65747b0672862fea7937137154c6a9635c2fe53d4b0fe4bc608b327e538678c595345c4397d29e1315fc67ae22a65d4a296d4e414a9ca5e10e58c69ccd5055b01243709e4988b31263c2b8cf05d2741a4468609323f84e8cd21c4fcb711710e5799641859c9399329e2c6c28a2ab61061f48b2942746589c91a1f53102e87d2a462c4f88b294b33241ec2742fe658a917c17c5489b214218b718b1ec214cd05132452c50cbfae262a621652746299e19a4fc2a89f8551ec26c2aae226e17ca305515d4fc5199628a5954b1ae528b59690d75b4418b72ccbf0cd07b196196a596628a8f84686635c11c2153119a5383049889496635c22c6b2346584c9921ec678b615b1ec1ed4b08d3041eca196619213ea5ad629e23e598af13e4584685132c67a6e0b30bea78598fe166c78cb15e1969f82f84e95e3d86289d25297852d292f221c2e8cb30432ccf20c654cc2644b8318bf0a70638196041469887b4e41c4144495a57117418c5f8a95ec03c970065812d22895927259832c5fae226d4715b1063241fc970ba4c93a1326084e8658a52fccf06794a0f6418cd12e083294710ca1a42747d0144195c42c91a0b893aae9413241064e8bf12e664850a52822749885f99ebc8a0867b1a608679522689895515531c554648ad5c411a3044b97b18c20cad5e42fc4b99e020cb331c53c5f96d4cd7119e4e82b4cf514610830a729e4dc25d1f1362b2599321469885f99e628679713651b)
(br 141
(br 150
(k 8 18 0x99179132ad94521e184970a22a69896916629410f4c4b489714a62caa94316628ae204d2ec518bf14a184575331350c2d08b31332a4cf09f0a98b35648994f26425cd3a8a5541a44c99e11a9898a0722f24681c92e264d084b92f26243ca798a30652843cd0ae207f25c87b062fe43ca7a62308528a91b9314b30a914a678c61330fea789b0dea785994e1664b859996bb8bf2860999675dd4f17e50d1307f49c665450a7aaad085f9451ec49ca2b0a18b33229cab8bb53ca2ad22862548999e948d9)
(k 10 26 0x50d7956423497a825241b2105812f225e23e49c632864c45b4cf13128247cb494928e50d83274295290c089d33c7d03160a2c1b4a4eada315ad0c512914b4c44c5832744a4c12dac6853c9d19533a949811a15b48f97924652435c98b1a2d258c9190f50c27494a4e12913ab8a5e314ad0a4a52be8679852ce2b53955429408ab685ec9d2345a58d10a11a6289507d1412f64e94aaa84d05c4679492821449d5545d15527213a679692b6beaea3342642340c8d92743024e8d91640f6328921544a52325d8319e19e264652aa1769493a0bb4a5850c91557d0991a405960c33cb317e4eada09211a6c84c8cf0ca48c34ada184ca8450aa324710132634b35b42cd6727460d550cf364c28be8ca1a42a8f20cf1462ec4c93a40818c69cac9324e92909d2042a8651921e8949820cf2744c8d9097182949952542745d96d10f12e518791822545b89a00648d2d248d29274678599235f4234c50aa1a43c96d182ce8df84eb1607c5d52929413233c1c43db1a4e8a309d2ec5b8b38d6ada2fc528a304a674274390c22dda11923044a8948992342dcd90cf31448c5d85189c96e2ec970d709d2fccf1293044a4308d909919e4e966be8fa159274878309632fa644cc9694a4176be99e2ce18294b1a2a619e5f49d63c2463052717d33d7b09924633cc52b45fc4c9950f20bbace94894aa68f8d08b3aee6149b89943c2fa58d29262a78bf335450949822c64a420cc50e244c9916318a33c269132a4988c594a1525b59d08118d1131432ae31b0654d310ba294ad8b30c6a62604ad9555c425cadafa1961025f91314a678b898b5b429c4f8a31452cc20867a26294992742742624e95b12e13a3387d09d2a4630a2afa6283198218a27499089afa94843c1e5312b65389895b28c5b818c9d2d2314949662ec60b1a2f23264e9292948d0c518d4a44c48f96d64c5a4c697d2e25b462aee4bc6349914b13ead83098214b17c26440afa0de8799e5684f91f0fa31a31aad93212e948b68993045b45dd292cc134a18670fa2a4629294c4cd4d41922e86790f1065680f2b888799e5689705d0c12349894a11a6486792a2a44d15911a5b499049af2272134b485124624c5489894a4689515a33c2517b0ba32647cbe84b916318cf062ccf1e4468572b43250f18413e1844cccf16e2cc33cad1823245d463063094254678ad0e40c6c190637a4caf23e818c8d1d215a0cf1e4691312540ba4194a3241069894f28e135185332344cd395e44cb6a04bb061ec599315e4da8a50635c44999509f14a3085133429c4bc7b11f14343c6594a14e518bb09796647ca18214832da29c27d1323e28c65a6226229e418cb5a42b253cb325e49c8f9550a997e14ea7899a3e17ec9860c5d43c44c539552ae52daf14f23e97a622882fc998572fa2887b0bf20c1fc9756d710a39272fd2314313343c978a1a9e31a8f8a31b932c5651326464c2b2bd8cb0de26c89afa30e25d350ba29416c8b14b2864bc37a1e0a78be388b6b26196878572925f407a459465f99e4e813647c22ccb43c609132923789d16648c4c82a42b87d43c15c5d8a71822cc48c5b5145247f2d223e35c898a707d3349914928c970b30a743c1665ed770ee54d4f1ae2a653c27d312921bd13246418654c2a3e2cc539920528832260b5690c25f451c9716628e6793a1a4a485983e8a51c4a90a513a91851ca521451d85131324085295313343244e8a51465f4918cd254bf051d591674cc288c2166548bf8fa0a531c998598cb14e87b2624e188ac8aa94ac28a7913316265691352922649708f87a294c10b314f62c53c41aee47c4c94912ea282dc539660c24285f8f62544b89910f2a46099a11f52c659132f6514cd889ace58cac818c87a96bb8a2a4e4cc316bb8bfa66a7841aa619697a6224e14a27d7f48c8d4a55d))
(br 99
(k 10 26 0x43c9f8cf4cc5dc6788e2663353709d104d082f87b19e4185b08313245c8fa4618233d290a78b9a3e4dd331061aeba89993e22e878992342343f8cf07928c4189f44c2bc0ae2888991a47c145232b421e569660255949902891a48c6494a2b26783c833c4d05d4e4ad14a2142cccd3421431358d0b609a9188b91a24619aa181c44a8672348707133c19ea18b720c6126c28c19e28c7922e294599361bc6489190613e8993ac582cc7b07b33c43c4cc7b5e4948598ae88b91a2549993621c4982049b10f25e604b32744f8ab84d8f65282cc9d2bc611794b424659859a6650c3b8950998b32744a913286304574a50fe20c4c49f26c1fc2348793615c4e95a1369690a1372fe3d82949b166a18988a544c50d5306f28a27caea4628648caf33425e5f49990a1233024a49a955184a295a43cb482ba5a0b353ca1841a661666794708319e918989294bc44c988978af2cc8503da868788792326c6baba0f611a9989f0952944a5230952bccd22d7b09490f04c45991ab996722e4d8a74cc2ee33633c5b26ca38651921bc55d8b106898b991758c6b91f1331ec18c8b862c5122c2e24591766c608cf0c10c5a2e4693619a22c2cc850e6c683344daf694a861160c5ae221c8b2cc6b8a713944c44d2954c6b0c10998a245c6084f8999366795a10427e5389d2642ca4e824c6793a4c8308d210a274928ba4b4274cd182598968ad2dc66c5c54f34e304c1937294b487b166b292316526e978358918c28f93f08baee4c445cc10f62cc918899434fc4fc9915547d790c114a2ccd092623e1822689914e0ad1353f634226264c186329c1ec4bd370d624cb31360be4fc9192545c4393a46846859a9e5fcb393713719160d4318347c0d63c89b0b61944cc9929d0f053a92104ba8b715e3784e84c5130f645c879372b44d93f00a2b895a2753129c1365685694e60827c8793f2b48b923136306a78be15a44c24a5689d50c45843d4326ccf0b2a86304b70b28612b466859c468429329993f12f0ad0f6998ba19e9b82ea4644c9d25a5990615914e045a6208a48c9fab2408678511c4ad09f1a42a8ca869214144c10a19376b44e91726224c9520c2b4348c10aa2144a932294274214b3145033a665153127e48c5395a2b20b3574a29554c49193f0ad5a4498a716e0c8c68622ea2b2569821772624dc5751326a51533246684a52341452b5770929683499904693a2546127e264918a5335290991651994a4a509891a2542947329c29c25245c8d294610a5274c952c1bc2260d64f8d71062894f25e9881e441a622f83da2e47c16326c5245f08d5151f2862868986f1924bc50c830a31366ba4613627444c49424a8622c2b49b20c2552d0a18ad20c990aa8812746f33cbb)
(br 148
(br 102
(k 8 17 0x3d89713a0b646839ad249cbd93a8ba8a55c2489790607f25d7d08d28a20d351454b543097127514235752a62d2968b4aba097a4a5154314549c831941064bc96a860b61fc9724e37820d4317f4944d8a484692a8f93748c4fc4b8419665ec8ba1e0921311843485f12e6585ba462b243ca28f65f8294bf2c61324e88d0ca29c5983482544e84190a5f94a17ebe8348ca0fa4c8328a72ce2d6598bf13646aba06510a22826d8b28621426eb48289522fc4d8852cc194c12352514f15a04d952aca7e5a4a285fd5d33a17ea288d2952d0b31630ad53cb394a29e4684c88d305354cc25c4181fc3b90625a52c9753c1572b4608395fc4b9af17f1949f13713a4d44c84194a578658ad15e3783d8988b32464284293a0fa5488d2fd13)
(br 150
(k 8 15 0x8ba9e2f2acaee5541791ad7732ca515925c5653730a29e5545d90f19ea28196a792f26e5295913333d690a78a797e9993714f32ca294b4fc26a9994550c514468ad1522863f8a51b29389b8b4af20be6784394525c25c991b214e3245798519e14a5f89210a28c5d8af051945254428a525c294ad17e2b82a49715e29c569451951301cc192342a4468d2294214468650b452c5ccb491312ea78732ba234aa899ab215920c469a92aa328fa1962b44d8a513252d2708d0af2b452957514b3)
(k 10 24 0x15e44c2157b0fe4190f0de2fc32a5ec899761fc8792e32a4dc89ad626e4584c99216355ca494f2b208355c4aa86106998c92a410289853d132fc329c70248732554916607125c9914f2261825990609f08725d1321e47c6b8b717ebf85fd732ce53c6b82f29f90a1fc598951465f85990f226d182d8b38a344c6f0a5af24b94a0995fca48bf97e254c90711230a544ca490607c1e83488e1132946f07b26420c5990f17e0d23885994a2b8918e622632899ac626664952ae80d393743c2d8b36bc6ca9628e29c4da8648c970975f45544c4a3935204145594711464d47d24a0a39335143394f19630698b5e5655d0578a76bc338a367413cab8a38cb1230be51c3387d21e24c3fb3a26642b5e5297d2fc4189994312f28e9888fa46648ac94f1ad29ea284a81591ec830646507b2041ec598671362fc519371f57d0cb4c44cd350971961bc5f88a1575942286714627e3d9350ab97eaa85189a2fa928bf8ca0712a50f07f28a52c6c92ec685985992e4dc494cb2644fc27e41b1a2fa5f8a2aba648b98abafe52850c7b052aee2cd83021d455dccb0390cb1ed3118349c324988caceaf60418e25282f83d8a594964d5d0b61065756726a22c518fa0cb0f653ca514e28c2961eca508a32c51b3a26820d650af0bf9062bd651449ab1a12e2bc13ccf1bc204951594944d46519d0598e22145189b17c144518b322c9297e2ae28a678b314525d7d0a526251455d233251327455412e4a8b3132a28494b48320b49d0821522a84a8a91a444c2ec4ba8a3e84e8acb5e1f45282aa9891f2d659cbb93a44c9394927e54d7504bb0649c274d92d213a294608bb6bc26698855132294a751474b3a0a1afac18218bf1ecb48e62fa614d69252d217604d294649770fa6159d1b2305450d22d298b322aa2049b91329e28a29653ca183daf62ea5a5136745ec5a513294d693a1763eb7a14a25c5e4c11795a458cd90a51555e42d83214a388a3820dad514a793322614632d3107b56418b2943db3a0ce8d6c5a8a14e53c519232269891f134664515694949d029513182bc8830bb58c7d0b322653c8f9692d616e938d90e21ae316599162260a922d597444bc2cd135ec25e4fd332266586c8899523485509f13a44c5384c92e28c608d951444c5188b1ae47c7d1941ec60cb324647c0ca47d8332c748598a58ee166a385f94a06b5148f99611632d310b35ad9911f2ec7357422c2a531146166152988d61752a4a703d9523e9a928a26e4fc9184297e15d4cc9194315510a5fa62196b18988bf44c55527352062a28bd8e24e83286bad24c84cc65b0613a4c454943664264291991dc748e6262408ba8a93640d91953f23e43cc16348d03f89f90a10232c4f9021ec979162cc9fa6624613e9994609f0a555d333041cc5b92349c4cc65b422ec22ca911f0850b31853314648c9f8126288812461648b5a44cca91823283883099922d4923407f32c5390219e4cc6543c152468bb2645785d8ae2743262cc5291614f31648ccd8cf44d5d06087b19c1acaf05f0af49444c9d14e2dc5b08993a1b898840a262cc919162143322d8250851661b8671372464589d025304650bf87716c45c91a8a398a793128a87a9614b11648cc99272d24088513a4d8294989161ec4c49d0a28c2294ae98212f22d2732c48c4fc55d2316c184c112f0dcbb1430fe02d57453c97aca4d53309d0fe48dbd0fa1834cd0f03d99644c91857654a920cad)))
(br 155
(k 10 22 0xc104c98a0a760c4c8cf5941f5355f452819eb28989454cc33d351e44c8af18a0952bc5d88b20c29c5d87f234ad12718d3152502bc4c48313219e93aca0514c45147b31433c57947132bca8653cac8a58e932c2861f4a5165306988b299e1834c46798a09760d3f13f18a25c67b1a898428429591a5594612d233d334b4634b685d8b308d4b4b683d0ba0bb2647d0e45682544c4ad10e43c4f8852fab294e176668ad82b45b0ad1eca712532c458919761f428c4f8ad23421ccd1343a407d0356d0e94b5650f6504254390955f4cf096a66286296998b3a8a3025d53114548d6508b29632cc993f43c2da4b53328a2da9197d14b5249ab423346105691a14f2c6b5828d4514e1ed5b5f42b4bb16552c1654cd7d5d448ccd16708d51456971494132a293f0cd58c46a6a15929eb589f95307b50c2b48b56c514b8a961065da5a628e63460fe29c4d13512d1ec1fc5389aa3e26ab60f6d08250c114e0c129c2589aa586684faf209a6791626629e50d8115b1169894b0a92fa6040b6a5a264b5350a593529e49d2d08d4c4569416b4605751a312e1444f8a709728c57a8a12321ccd3145d4ac96d08d0952b54519a07b5c4bc8538b321c2a4cf4b46112d0610cd2b2bcbae658ca14a2fa2fc8d24a204d904f8af166295452f22462bc5f47b05b2ec598a50a527c17e42936b2827d4521e29535064a6620c28c4189928aa183d8a90cf26cbf0cf2bc20c4d97618a0c254966166262a19960c60c6a18cf3422646594a2e250ca79350c554c14ab493117b33d650a314a1285288508b3143c8218852543f44d2d0cb04d0bb21c1fccf1d24181dc22c5b0e4608731522140e4bb1232e233c1c89a1167482cc391ec0e4cb1e44e4548ca1062464584593e26c5290f1841162ec831466295a04193254c9a98a21c99889af2294cd08b364570993025b4988a08bb49452850c8994b5ac8f9310bd90e56d2351424a2883732c17c9b058cb34d4989236e41664c85f56509fa8a2ca44c872d2c68a21455ec4c55327ede8a508712f4c56d0a186e28a0dd134d414ea29132ea4d444c8768c10e44d6519a5f48514310f565250a98a90cb2269aa62494be8495432fa2d6b685399617e899661662145492e2ec528c6c18b18b49430c6aaead89ca8e4bca984bc8328659cad29e98816c87a9655d3513529448d490993344d5751135f4ac88792727e635255c43022ec511162fca38598832ae0a2378bf0b45ad4b0bf26c26ca507914a2f6878658b5a9619648c5992722621ea5af6133634a5b1e2822c8a20a52463789b292b883d88308348c898bf59c59c50c83144a48a908b50498959634be85904c8f2d18898de296878bf0cb2941d59417e1b94f113174b68a503732d35123123564a394f26652c9a8a3ada92831aa59062fc918a316b44c9f33c9d)
(br 162
(k 10 22 0x3e8954b45799d09744c99943254ae8c799e58c4b48705f31404a3e93218a10e264308fabe84197d30460c20cc16756507a1062bc59c4e429c60a962ed170e222c0f22f88b21e47c8704390647c878de1764caca568262268990aa47d65020cad2ec5788b0af264608610b433d5d08a1065283d6d41821065d89705dafa2b4c50e28b85daba4682ed1712303911610e33c4d1463c85d91a1460c85954b17608a67982568970c10c12b45f8fa11a302568af3158d02895a1ec1ec12e24e53b064d54321e18a8f93251c0f6c185785da6a4c8b31354c51309c9324949391f0995dc989830f6a5811a988be14e5984c92e294cb0810299664c85f19628c14d310a31ec0f8a511323eab8d3976226438c623e15e0f629c6292e0af1ed311255644e45ed255a425c539774fc674a550c6fcad88f90e2f6c58ada964e53313321e20c5f94b0bf5ed530ada96a38988cb2b20b22ca989675a44c4ac85da6aad85286b26c49c9c93514aa5a268b83351f0438af45c4bafa2fe9288b93222e0be57a2614a4d8579662ae56cbf11691802d59cbe8338be13e3e87f2cc4082f9361965184c9763c85d90f25c25ca500671445b2cda70ad5fc2b54308b96750c879571ec44c9b11609217c4592511752c938aba465d85999617b2ce3894a4182d8a09460710de48c93892528388c218b2ae3888b2fa288452fccf27429c28c21ca791a11315b45ca32465f89707b2cc9d16e102529b214623420c388ad11a0b653813e2d932144b30510ec1444c8cf12c52d1f09910e48c6b2741324e8d722c25c9c828c310973348d0832b42484c8ad146288c90ad20419c56899274c50ad10f2744b84a9821c43c84b9170ce3044586296e2b48d19211a408c219a2b4518951320f62cc5a49919e4e99613a28c918cf1661f4d91941061163c82698322e4695a0f2668c90611463e83c90219e4a8a594a264166468720a21322cc4b84c85f254250ad1a40944506115a1ec5519212a60822c8317e324a504b92a2cc608721022945d89718214a4b47d13421c3f9330a394622d8b097182308a58a62625d91a28e15aca8a096d14b2fd1748d650658972cc5d86b18b2fc28d232742cc4b91f21e12e3188705f0832cc3d84e8a32353309948c2465999e19e5f98a14a2fc598a736473)
(k 10 29 0x538b319e20c87a8652450ccb08ba9e928b49175642c69a99a3264fcbb94f116978564ab95d50d5b1415b415924ab88990fa5981945d0a25645f91724a1f53f15d1362b23e99e24ab68599a730607960c8ba7e2fc0f6ac8950ca1045ec7d33c64b5e1665dc3d859aca49420ccf3153314908b20c5d8a193656c214bf099af6b689ca3e918b68aeaee45c4cd4f12e55c33ca78d39669c83f8bb94f2ce9a81f5bd56cab9494fc4d4b6a4a09f8cf4cd5d564594ad8872da33c2b2525574945953948d13155063056a6a4389957444d7d0a310a0c26089917445c43d5d23444c2b44cc8988fb5a18d3108b174a59555c43e856899a9644c9189712a438919322660c6b888990e264a5a5a0792465688d6742624294b23e8b89188b982beaca0d217e12e53a5a1f45d8af1311170a24695a13222696a6a628469b20852d255d311743794b0af47c50cbf9912b6c990f1475655d0ae94e47c870a714b32c49d4323e3184cd395d4be8c59315b4a488792714eaa84c43190f2ae26697923574ba94910e2daaaaf6131554c50c5aba5dcc082890a52cac8870bdafe19a9f9674c44c56d2928981f5591431ecb28565711945957510f5042b2dcada47ca493216619a23ea585ec2d99aad90f28eae8aeaea15d19a53999292266a09960cd57417c870a72659d0ad92751c89ada2ba5d8658b6ae2aab4e0cd4fd3513102ea6244c9c8bb1331322ec59897099294cd0a5a625659309905b25c8b02fa264cc8721eae88994f0de62c53cb321e59c8f8c50510f652c8f90f12e4399d132505ad14916944cacafa1694e49792709f96699aea26644d6d089a862fcab91f21e52c29459a669a86592f286aa8bd94f23e27252ccb12715950d5b17631b062aa15952c898be296554be89233a47ca09135d4b38b2a1e3344bc53941226b6a2e4e88f93f1465949a8989234e45a52d24e24e24e659712d21ec8b8fe0632fc27493ab61714c52d159314565670b390a5fc458cb296b282fab8ab632d4f0872ca274262669671162e8c52fa5d4a4a3e0cb264ad94b19a9a8d74cc2fc9186f36422c53d4316d52d0f1cd53)))))))
(br 161
(br 107
(k 8 17 0x2da2da5687615c4a88d0b129a3495a1d89b2b4572ec518972c56d16d234b2a922c649ca28e60d2234c114a0fe27e8789f25e4c82b433d2d29a234d487d5e4a28ca1614b422a1743c8c115c368655343048d1611cc2642695511a3e815c398da1744694d5248912d0ad25aca82494a948ab94d057634b29290991f4634568ca24e534a29292345856d5641744682683b91aa284a8fa28a1ec4494d10a6a4588a75f44ec28c5d8711f59508b11a10a264651490ae46c208f21f4ad06926e4a44c94a8f82ae3285850f4b4b196f1272b62ed5915b246398b693b5253710f24e4dd4508d4a531)
(br 115
(k 10 22 0x5b929182598a6a8216e5f93712525e28a9193127e4dc8b8bf03f06347c3f8a516e23e5984195e146978b897ead89916e2bc6386f0b318c9ba9645c5185194b1dc8988360c2bc31c852c61fc52d4512e334ae8a314b4cd4d0b719944c5fa5208307f4bd5b0ada5ebf93f29e15e8985297e12eb590f5ec5b0c713910a2bc9f87709d2fca5ab604b0ce3892615e14a19e5196f19a52d5b62c2948303195b214608af18a5984983894a1fc2b6428c9252264af08528c66af613219e24aa69462bc3b84296615462ad61664bc2f2ada3e5ecb71ac6344fc54a6e262c09992ba19e59c9baae054afa4e89baae2dd611570ee4fc81272272868be89aace494668b751414159ccf24a2a4be83b87118a4949915d5344bccd21eb592908993a2d219d2912a166678899024fc13a5992922620447d170cd1dd8b18b1315a50d091ace13a8791f22e3984e91f14a6393752c314549660bc3b2bc1f85983b33c4b93a16e4087f1452fc62c6787f0af5fc2cd2f4a428a50435a5e8689183b0bf1fc6789490d29655d772ce8989f89490d2fc2a52f0b32dc8783e35e112598528b708e418bf0974a4868ae27e2bc928bf14a12a3f84729628d3705fd2f2cc8b8951462949b98e08528c5486112625c668cf14a3baf63d855c529451463f93924207f4a5370c625245daf16712e2dd6f03d8774a523086a2e1462947b16e0da948b485711a4c86309d2cca0828d292722245045731d1f04e94545c45cc72922650f0518f64dc4089d117294bf01b85292e3886d0238da5189905292e2fc850239466384c9666793613609744c5349b1a32923046318e3782a449162162198a51dc12e3044d4a5136182beafe28c5b8fe0a51dc4f1351312da8b8b697f262524b38bfaa69193323e878184bc8c90a919a4a8c51ec5889d08d11728c4e9670a25297e8d8c58338a90fe25e2a49288d25c9d0a526c27227e3f93a2a44b94611a2743d854b1a13a234a694a0692944099e268b288d9526084e84e94a144468a69524c43d97e08ba66548c20c19529887b13a3041cccf1361c81cc1e89728c1c8c105293a548548f644843c9d0ce25c4cca92cc43c1ccb791b2742956107f54c59af20f64cca68288fe2242a4b319e25c4d84e48912e51a5212925c368a523621eb29792dccb)
(br 100
(br 116
(k 5 10 0x1764ba3e1063f85316e12e5385d85392e22c4293f1bc29c9907f2cc1cc4589729425cbf)
(br 134
(k 9 22 0x1ac1fca711614e0fa4b9064e87705394a948538528aa1942756d03b94e579120595143588b1766281ad291122caa28b698a29c529660972c427cb331a1a44c8628aa08d1764b84e43692e588b351441a7659c5d87f11611a4989f06a2bd810971f45a45108b12e5484ba7e162162b385384d113184359372e29d81ad4b0b6264a2aca06b0b653a520b11b453d65504a5055016cc729ca5069194b68b12247126215b29a4c4378a90ca2749f8511761cca70ee1670a698a9d92e22c9f8e229a4c46b02a93129c66d832e614e2ec4ed6d1169b8538ca2da359122b64dc2251329422c3594106b29cbf28c12e4fc328e20e261ca58630fe20ca706a2fc2884b96628a0fe629321661b47d0b31320d24683527625ca92dc47c5f87f27e0d618c4cca91461fc2641b48d29c1f45285480720caf27418c18c2894a60c29c3191a1f4534a905293a25c9959425c548992cc2cc9884687d11652a52658458a5a6258caa8b39210d601f916b7a96504aa890a8ea692f09d18a22451054a260aa459632643181f9832ee15c0756325ebe83884bc71169275290bf1fc628548a21163183b862a7e2bc6387f264490512dc1614b48dade18a4dc949314bc31c57aaa2ce31c4b8fe2722eea292147c5dc9c93125a46c58caea5ea08398c5145194bf4ec7b)
(k 10 20 0x1695149184cb024ec14e1da3624e52826415c2544c949655290bf1668dafa3e8a2846894966be84c88d10a5549391211a1689b8cb0f4268be8ba48c296a299524e3691519415e18ea487d4ec9389d8578faa2846ae20a54e428a639792343e932ae859828c2cd1b1a41e82a537134368ca0ca2485394a1275dc32d3715c29d610a499b1814dcb9a765dca7aa63069489b8650971764a4c283da4652c6d51411aa2963276276a493731d4d155031ac23e8a911a2aa2e83e88d0b421e264a716332c29cbf0a70faa794a0990f6c098a1161f41f48a8fe1960fe5394a17e6283e8a553d950459961965288549c10f2645194e2fc0c622d9525e54cb091732c2929d91723428c3d98aa293a14a10f135651371cd1615b4a90ca4e84e9121655b4aea4e13a4dc5d94b3142a46296e16e12a3da8a18a0af3143788b1443c83c91a25a28e998af2a432c8d92d1fc3145193e26e26628a8d97e1969387f16f2bc2a523145246bf896a9e1f83981f84d46c6385f85a5ba9a0922c2879a90968214492dec9a6e4cc8d86584baf61ec8da1ec18a793724ea985d94b0f646c65a9a0834cc4a91b21e17e69d3713328c15c20c3e9522bccb07b11c56c1cccb18ea386b22c09a60d1b18e1f4b718c32c14ed18504a72aeb78318bf43c28c5bc6d28229e3f8a4a1e65a3621e6385251b18e9188aa5e2b6336ab887a9259ca997119569c4d455c8aade26a32d0f634c28125570a518eb095b2a6968628b7a36a692f4dd3b11b04e49d1451cc8a8c75b569053a1e12ea2b1a2a6b9817e8da6aa088da9a28a91a2e2ca026a6e4e94b63428a46c4a8a7196d8a9a28a5a43285c4b4945634a5917234a6a6a1468aa529888b96f2d65849880cc6349a89226a4593b07d5f49d5a42b6b4ada14a0415b4584a52624e84e931194a985f49d2fd4d09a85bd355b54b08fa964a49d931242a698e05e4416042a44b8d229a5284fa622fa3ead26151b14d058a2eb685356b52c252b498314b116a6985644c682344ea722ecb694b5f5451690c70bba6a56c9d2c2c698508d11f514bc8b7b0a5dc514b35f42d2be8c71695156d61c6344694b0b314b276b4a8a1614d4c2ada2360f6a2a6217b2de9885158328ed797d09d5a44caca1452653f1b314a49d7117e47d9930228c638b2a7e16d1bd6909d0de6fd450d4a8a5c41bd6b366b7822cbf15ea384cc5183b5ac5d93e54c2c2b791f2d65b49888dae29da9a9b81954504caca4e8c72521375b41c5452424fc28a3889d1ec47c471692a54d1570a3194638ba2ca3e8598c713f1dc4b83297e46a4616648c15e31ca6ade2649d9a74dc29d7737e18e1663066395e4edaf23619f2de638aba361dc5393e13e13e63859a365357f05794d31d4f0c74fc4ec5f4c991b15cbf04a8c38fa6759516f0a903d1f4af13e5282ec6f5140fa14a389451244488d2fd294b513)))
(br 95
(br 134
(k 8 19 0x314651390ca0caa6854a62998448628b71a4b889d5a45a44ea8a4a4909062bca288b2761062a45307f494b882bcb6971214515252741a4b892128a0e44a5a532c46d8b5544cc5487f14b276c58295330fe4e8c5a423145191a23652c6289ca665a49d8cd5f44e44a45dd310b3aee45c9290622ebd94527ea593b1332f65542dc5349c22e9998a4848fae610616945d3116949490845c534ec2bc62a3e22e34a98a66a083191327e5c4938594b0a265545196927e10616e3fa4e948514939666793b1134842a51b4b42a42a4cb0cb234194852762ca969551d21710dba7e18cbd8fe379a716b27c564cf05347f242a392730e2d24fc9098d5644c52d1475542a4536c46c45192d4ec224ac8e95142b15506f27e928cd0cb23628da713e2ca678c1b262369d81f95ecb8ac93b13b4a44b49b0518b20e49991a11a628b115523654cb594b0f64ec891d22286288d9392a652d5914d4ec4eccd5f537)
(k 10 22 0x9a92115b55429e9a8af1464e8b70f61c4274a701f644ad9495559d0a55941549d9292920a231448d3716562c999491f44ec695f44e4b08a49394ec5952933460c1024589d08a95ea989f4ec2769ab02ae816e52aaa3162e2a495d1494853b13b3349194b266a68c6824d9d2ba224574c6a922763c93a0c64ec948fa08d33a4e89713f43c9b819473634a308d1ec234b712129657448c9d16613b2465193f4dc274a75f4322b49235344e43c92930a524cd1292762945346318b45ca9996a2854d490c5153276a495d6344a5211492aaa28b718d13b485411374cc4dd730a6a6656d4b49c2768d95313b4b45352308ba3629cb6a1e11b43d6f0b351411aa4a522765fc37e2882d1bc31487ade0261162490f0fc1bca692931a14429a528b15b457099a5a67a6e11645c9480332a5415ed1b09485b59c9d8cd1169b8968c689ba5a6fcc58fe1e4490bd8fed8893a9648c2745053b04933c408630fe08b0dc33c5c4579614ed2d1832763f8cd4dc18c5b2522524d51755c51c2f629acdafe0f223496b7e4fd372525dc8ba661490a28d86311b33c409471791712829d8a493b51ca59594dc4b4b69595848ba1e4281f49524609546d4928a4a425ab78879524fc1944a91a9b82b84a8ca1cca99455b42da1488a8ad9122a4952525282553710f12a0b622d37144529232740174b42242891a9b89692a29c26e5051b11a4b4a2a9a0952249d314a306511b2a4948cd0810a21ec8d0973144e425c6911a2a45fcb6af24a495039aa611a2da96a365fc48c99a521486956d29a4b46294e0cd29a8d88d8fa4a4a2a925b8c589d8cf4b43c9411396946955d0b2902294cd09719a1125291a0730ae12a1f4a52822344eccd4dc695292a42fe49cb7a6e574c397328a52c2a52d53417b29626c9b8a0a8e25c8d04d88d20ca55b41a85d1022824a81e87f0c63e85499d0318b21ad6d0fa3c93a65a620a308343c99ab24ecb68cb05a15e18343c9d9235a56f0791123884e94d05488d214274548cb08c08caca4615960c4fd5b2cc830c1ad22d652d590a951d331710632742a54d19a1a4af0a30a31a4ac8968ae2742248509695228e6694b24e3898a9b82a53105a26233569266565890a313a0e222425a628d20a3274629172345b4b10af0f229ad20052ae4e84e8f23355951415748c87ab249c0a232cbd93a2c462a8a069514cd131535490a30e210a524a59450d2c689504ead2152ac91529ea6829a5b87b0fe468850650fe5484a8920a24e99a28a1042a45bd4527434afa2d25345491555529494266bb8bd9690bda4a13ab88be8cd13a5bd355dd29133252b08448b4892965534535794a4b6894ac28b8ad969514071275450a91969999e46c64c658ab8a6a7e2aea2af62f6458458458f6c58a68549168d81161382b92e1ed4d28aa59612da564949652cc9c8b4a9214d4cc5a545614124cf242b584cc8b2ca484c9a8e24e32c235392fa485531690b4ade60c9896b2a6a6a76236236bc84f8cd5a45493f25252d354dc4ec2748b1390f608929a0ca9491626c22c810f60fa2b8e2a285241522893a28a598be945146949162b63d83da2eab81949d0b49461948b0714ec144850b4a9a3347b09d1e41e43d85d10a19c314a326c214314a35f44903893b2749ba429189c8cf2d20de0d2bb88913e0c69c8cf20412a3484e49394b0712144913b0cc9994a162be8cd4a44cc3e9b71064684e467902224c509702b25224c05a49a7210a2294a5f41464496925227c3c8a506f2bc951792d21a4c50b14945712913716d13715d3b0663349288a2763c95208513b25cb113e28c5e428c970c208e08c8925422412cb12a4534a28cd4a42a46599e09f1a44088da7211654945314654b5130cd016d4b09f55c29ccb4c4334a59215b53729e12952d1728a2ae4853b14547ce9))
(br 135
(k 10 25 0x812555d1835b460db908d5145b5470a928e31d2d18a26e2dab288b15e25d372de13720c4dc652ded294517b08315e658a327432c3b07b14c20c5bb4631d8303d8cb16ec194e2f65b4658d615914e9bb360aeb4e25e2bccb16ec189f2365989b8e38cb5ed470cca6e4d8c635e12e1522ae4596320c10a3048327caca6e1062f24dc628955a4c284ba2a1714dc4b8a315727d2d2dad181372a4975ec5189b95e106d189b93e4e84196d1ac53ccb8b0a6e564c706398920c6353728e2d2b88c3ab208d31c6b52428c22c4d5791714dd6909d26e468bda82116968bc91b68ccb1a91490532749ba8226e8a93529d3b12d2ae0a232e59ae22e2b786b0835142157f1369185295d15d28a594588c55a432c32d410f228c5a4315411bc32c3c8a24e82b25a4a28aea464d87a144ad0632b23146515d0428a54dc8915227632c45041af23ca5a1962941fd3715231c4bc9f13646cb333c31a2251b07929c29cc72ca23629cb08b0aca18e46d6d26c2a48d9961125b4638a945413ab4a8a8b89993705159122a3064b94111a675692f25ac9929209952c4da4618526ea296b18c4545e45e5490a522a4e9210a51c46b08d4dc0c13344ea821c45288d29c5f4d1854c4294e6684faba22c9702b51522c4e96132d3b0992ca4549095506f1370f45147116f1362b8cb09f2953b166b1a3e14f25c9189f02e2bd88b0649189b564b5afa169565170b327eb18b8a622da1524b829d595f45651713148c2bcb6966cc80655922a12f29d6f62c2b24d96b1675bc658b333c6b42c4274b899aca826c9d296be82909d06593ad392322e5c44087323412e4e8570972c452c810e6448c49496342c52d16f11752c2049b2d662a8a28252c9794730655caa8b499e2ce136b68a5831a5e58d694c42aab494b5143364e9472d62b46686796252d594dc112c684697b0a752c4d93a1661e4b114704d93a2644485716251c7945c1ac6f0a704f9324e89b09d45c5c44d0710c64bcb120c8a8a48358c626ccf31d25)
(br 145
(k 9 19 0x62d1318b09313a5990a4ec0b89b04da2662819d4b09d2144d93231c9f16e28a112304514b308b4a45149b26e4f8598732dc1dcc749446c638a30a62dc2dc8d93627c6f0c726e2652f09f04f90206b6049d44c28cb884eaae13e1cc4f08b0a31c4650f6a284f87722e4ec494b331c5c445a5e1822cc2cd453341454a4ad95d2ae2a44cb5e0f66296e27616ea28de22655ca286f08e28a59aee8f89f8cf12504f89b49438a8a46c770a918a4bc4d89493e10a2dc97a624fcb319f0c55bc9793f28c4542c41663985755b276328279361324eb3215b28c7b5144ed770629362144c99a8f822cb30a613e15c1c84f8ca0e22789b0de28a28a52c6547c9f8b615e19e0ca5788f8ae204710ce09e4286f27e3682982c47113a314238bb14a3689b1ec26c27c810f615b5151f27e51a2613a16f5349b28a2cc3b93727e9092e2520a92d25c496a766249494b5bcbf8ab865d575fcaeab20638ad4ed5709d2b23684da964b4cf27e08b3140e64fa522744484f9661365d8b113729a27c288de29a634b785ed7f0ee9495e13a1664c89495a4b41b4c118a67a8a2962e226e54c6395e65cdf8a206c16813a6944494d5c49c8a2b7851427d255a424a4f98529ad285146f13c152b495e948b784e94d15eae863a5a9d84a48d93e8b815a6393667a624840fc2423d93a14b5bc4089e2485291625c26c598b60b3182a5a8a4849f93e19c52c14a288bb05a10a3d86d07eb78de15a2c44d93f1666384589b8ca0de1395b13a04930a204a28de2a64e8bda6e09e54c2387eb783d89d03f1944095726ebf802e0fd4b1ac4593e2fa1951705b31caf0bb09d1692ec4289215493827936176098144650ad20413c9d09d14a26d6d1b45bca297d25a9082ba9d8e252c8b93f2ce2cc3298e67a2609d4945149919e262638a2aa62629b9214bc83)
(k 10 22 0x9d08d4c452414a9d93a0fe988c19534fc2354b4d4314a302d93a5a5650b293a294349590fa36892b0a24e23e9d94730633cac8e95542762648d2aa56474a8a45449c749550fe4543283a4b491515c329931f41b4a2a620da4d4aa92728a9d89d96f2341625646d08d3148a89f28e9285888aa4a978555832ce56ca38ca89f5bd1b07f2364e4a28525832b251ca992f5a48a818c6d2762a63f85b13e2f642a6213b19e05a979535a48aa424eada28a32cac94e9091527e07f1e40ca8a4e84c8aa13a1682cc9904193a2c8ac98a1e8ac85b545274891524a5251d209f23e4849d2528984d91b1a41134fc5151f0fc3a45993e23e524748c11bc2c6a5832a8a978aa94924a28aac9133148d0a30a489f4eca99131368f8b31760aeb388b1134a4678e91f57d11b04fd832fa28ab58662d846d6728c46c7f07f64c5d813e268c519e19e3f9450b68d91509f49d3b04f8b30945791607f27e938e925252cb79590c893a2b6aca8a24e8a829c5d8469122de58a8a455690c528ca3a4a14527c1f8570de0de3189b09d2344ec8d91527e4947f01193a15e0caa28a60fe0f846976454251461e89895903336249445a4e52c09947d995148a89f8749492aa8f82c46f28ab794719e3c84c57b276514610c523e2ce9d91b2a651c749132aa1043488dada24aac92922ab48daa689083b95e4c48d8b48555211694e4a6b622d6be9311314bc8b09391646ca392f242bd85344c91611674a8a1fc33ca30cc87228eb68a2a5e2825b4cf29a4a42649794e242748660b8b2e9791f29a5bc4bc6599e66c314b68a2921564588a2ab647d6b1416342f697a5251d250c09411322fab194d28e2c68dab24c463444a8a14654893a529da1a18a0d24685d93f0de288628ca15e5bd911150791bca28b486f2c41bc4d0b12cc57849caf136d38379761622352f13b3146d022ac6b4e584cb0de47cad89b25e4ec7f16907f4554702527c5fc528a72762ec5882cc9f0b35151f0c50e25782346d19626ca48c510a1fc4f8de1715149493b22a978b66686692110a0fe28c33c992c44a8a5051af234858a5e14632c890996a4928b28b101ec554a68e258a4a24a4c82c4993149a82c55b14a5849a9472a6b6a6e53c8d83153b19e5c5315a44949888686513713e9884ca363f9522e22f29d84dc67b3e5a50d4e449c6657b1462e29d89da42334b4a5213e4dc3787f27e2dcbe83f99a7484c92513b0a50fa264448a9434cf09b0a93146f02d4fc46c9f02d1852769489f19e2a4af0fe1961763145b1360b65886294e0c533c14c991b42c47f0690e219e4c94a13227ca32045349b81e44c8578e229d3b1b468c53d3b16c1969d8fe0b116ccd09922c4f8669662a414e629463286793f13f20c4843b13e0fe5283d95e2765185788e16c0a69d8c512a5d84eccf0b114a2a43f85b11459d3f0c61529297d26c2a48b0a50712bc5499607d264628b12cc5744c4a4549331322f6938318a9a9a152428bc8635bc5353b1691691fdaf4c40b31fd2767c22418ca68a38fe9b9271329289b87f1314cce9129133252868c72762768d89e30e1771947f29618a4b84198b29c4a5af16f07f6bc4f0830a55bcc713218a1fd9f0a5906106d7b4e8989d983027a524ed0d24a3a453411225c519251fca5aee8984291b09e09ea2a4e09b4cc6591b51c1124184498a21a2a49894a36e4b98b1bd4f12724a15549d0d18e2a649c868c74c421a98a6616b49486a8a13718e1f81943f1bcbb8a2a1a89a7e0653344c42a474aca288749122763352913f2642243a4b33144a41ac599311a45949da1a0e24494a0ee2cc9727c37624256d255a4d28a79692cc5a5370b10d1a9e4ed296643c8b49252a52f2352d)))))))
(br 147
(k 10 24 0x3f84d84f8d946d37027d371370cd1b0d66085bd371b29d8434492cea78a298d47c1249b91f2ec14a2cca78cf13e9b9452a62368692f22c9889d8678b7a769b93106f0621021027489786d1942650d1122363c8869762a57b032a6e434ad9530894ec5ec4a4b314a224c6a360da408fe4684a51b1240652649f8a522621a34889234988af1d20c294a8a3652d10d28a4dca6a424cc20c2964f8bb0b693e46a2626e578b719e4bc27c46c5b906378468b3a26226588a916e1ac7908d8de2dcbf846d3727c9f93615e46c5b92f09b22646ab604293328a4f841a529893f15e33cb3059a6e27c979ae9199e1bc4492927e3a41d2cc83152d44c4b51b6441c4434310a4494ad80218a0c4650898ae1cc8691b6940d2cc91a24aa095511f13f0fc278cf1e40e28991b0af27e9ba461326b84c8e924a4ec8689482991b1969b8e916e3085b8e9064185c914913b1944a44343e8c514a0c9311d29689789f235990a6a3654c2353748c24a36245a264ec4b50d2464c474b0226221a8d9231d2aa874a8226e12d2966593b2bc26e6591553c4a49ba7e1e44340e51333c1e45253755446c9da5e0ca5b45b89b1664552312d5046d06d1326baf62262fec895529253c5650d2965048f8cb1d259c928645131832468d93b13f11f46c679232644ec8f96f32c334d098216274a6e2aa5b84a5b10f212359453cb118a2bc1c44ca52cc8748c20b726444c868aa3345285891a12f264c55652d514226c988b06091a4bd3b027c8d56d2516d5544dd4129a2262de45a462dd2105ba1a5249891f2822740a69d859ccf95b2f6548a732d3704f8b34dc4ec94a5aa289b896196a984b4cd24a56d1305ecc18735b5370cf4ec4dc9d89bace5fd8d13723e32ca7a822764c48989d9131962cd7b4b427cb746c7f09b0d74ec919b24b89994f14514552c52d8d2662da9b99629646c1fd372141c45984ec1f4a527452d4503f93a4dd3332c26e658ae2dc4ed290b306d1662145486f13e29c29c548fea687d04c94e4e8a2aba8da3e10a32d2d0b394e04c94eb59670a746c979734ec1c4978ce14ea7897845a6e99860c4eca75acbf89ba368f84196e1322dcaa84c92e4b45796609714e5b4a50fe22c25cb716614b2949995e1454dc9094d2521fc990308da12e46a5a266549968685b92f28a918a783f9661969f86f23e29ce909f15b2bc8d92316713f1312bd7b0cb1248d8bb04994d124524616a41bcc68bb6c44dc5792d0de4585993f67c63432d0d5cc2bd231b459c5789709f22c988c197b2a624c8bb2215e599872e609f4c52d14b56c2753f08b48d4516b23e53c63c578b323e53d4b2e60ceada6627e48c45a4289992242089152929295aca98ad8cf28a9994f29209987e494a2ad69b8298ad8fe29a9da3626e4cc6714b029aa2a965997318ab889992d0e408b2cc668a718ab883919e9b84b82da9629a26252116a2a462662968988993a06544d3711345c22d2917146c52923292bf8949ae2fe2362d94b07f26e8981f9374cc52c6707f0ca13614a59c3fad6998bd886ace8d88b69452c16c6709f0ce9b827c3388d2762bc548ca2368aaf60ce4ec52453d7b2264dcb3a363f84345fd292a632452d9308b4dd332361fae22260e6d2a420fe1670de3f854a1a2f68991f46c1fc9b09d93a435211151ac45d4b14c4a44a53148c14e6293b3421040a62d9622a4d9214053a52a5898a9299899af656c28aa0a7611aaa92d17b17f28aa586cab69188f8968dfa2e4eca5ace48c6ca362665049691753c20499a4a35e10a29d4b2da0c95b52d24a2a50d2dc34a998a7a3614a33c28a98832a1a2d898898a1a21aa68cf4ccad88ba9e25254c89a922665152552c2ce5b94b2ee5c51f05b87f21a4ed7b33e5244ed1f08d17132452a8a3649084682da9692aaa1332a409c2a53b69c25ccf14e2bd3710d08915e989251523652d32cbf)
(br 154
(br 137
(k 9 18 0x46833a8a0b65ecb094d46c52ca2b362a4b7833d1b13b2d211ab388dafab795329e518548fe19660d3f057145274132275535f52105187f534a28a913b15254c669315a45353f2424a42744dc5a4329394a45b23618a0f24e8b32620b63da8aa597e052a626386389d4a48d84684ea62a284c5451f45b4a6853545252448ad8f6998224514b68ca0ca988449311e49d152236348448e213a5285505398e1162a46501ed31634514652746a57d1d213e5fc274bf5b48d06347b2fa45c3393a27e4c8a5a521c427cbea363ead20c50a318e26a9a29a4e8548a68652341d263a9618e28c5293ac687d09d18a53d2116929a584275315144c4b4ada9b99217f2349f96729e58425209f4a47d18a2493f2da648b797e2365354d19229a5f95d1ec1ed3f0bb53c25c9f87229a46c4f0a7a6eb689f9d22eead85a4948fa2ec628cd1d22b54515c2d294853d292a44a4b7a8a4e429e2cc3e92e3144681a4b4a6ec0af23a42c41687d2522b42eac20a34dc22e4b93710eb488d94b29e548a5a72b68ca0d62cc27ca78b38b35348d09f1e42cc8306b4fc4fce919e63853c7d0c54dc5c56714e11a2ce4b82bcbf31453b2212eb08b386a29a5dc3f8cf17e53c1f56111c4ec8b844a52358569d240a5a10a1456bc5893a294538a594519d4a432cb314a29e8b91a2e235e67aba0af17e3d8c13344a42a45a56f17e8d8948a926e328448d614663a9a11a4cca38cf0c7534274cd2a64dc2fd1b5b4e7)
(k 10 26 0xa4a62a2a6e09b0b709d18b574bcaee2d2a3a5228a31a620ad4a4a291553c4a54906316f5e4a7a6e0ba2521cc8d0af204204cf49428a318aaa5229e9b8cd5c42a49943c39c13a26c6789b8c698894a2a2650f09717e92898a5e4b45b0be9294951714d0ab8cb4dd6f15e27415214c850af1ec5b9060f632ca713753cc914b58c1695bc639535b4a585d0fa3351519e19311528c5d54d11628ca49692a42347b0b61cd8d07b334334cb4dc0c386e234852d2aba965f816c65a6e4b865a7e5745a46345b49d554b1aaa58d8d0a368c11a548c955c630cb18d5548b05f1361821d95a0aa9522fcb78c955c324ab8c1146c993e2c627ca58b4aae66a6e2521929faba2ae51c51c62d5532d610c9372584aab2e1925bc9b8cd29217b4dccb53c0a34dd6f31c2925696135d0f4c49086384e97d15b484a48cd149515370992b45148d0a757429d3f0575545f53904dc6289ab494503eaba2d29894933a14a5254d27451412e3e93f03d1ed6918e29ca69155f42746399d2624685f4c519657457937554c9014d63634a282c628c5b9456bc64c7b1822d2304639452a656b1a0f230ecea2aa485a5492aa4fca2afa22a4dccd09713a3345693f1c4ae8b786f376076c98a519a2de5b99b0b72b44fc52ad611a3341ec9d2a4a705543eaba4e840a9e5244fc575612aa52445a5214eb7845a6e16f5a54532d0f47c12955c2622ae62a6e5f49491f2bab493f1c952cbf292928a6a5a9d8348669690d4aa62cc4e8cd18231d1f14a2d2b684ed5d5150f2b627e29267867867b22a788712953456d1f14545ce711713f09d93a5756916951431ce747c53c8f96652cc9145504968d74cc53418c5f85385fb468baaa17e94818cb30cb29ca6865ade4bc52c2dec18215175fd572b62f2a08ab9172a65b5691571572b62f99e07f59c1fd6930e63c54d572de06664a765f85ec63cb3a9619e978a72826588b96d292ab88b97727625c978cf68c62cb315765c22429d4b2ae2cc33c2a5172fd7f43c19a948630cb534e74c431e21e3782a42fd572c2c782355729687843d875bc152879829d8c181953b5bc5f8bcada2a571065b06978e70878c79832fc5493a6780d8cf35a56a625f40f2a499a19e11a1fc629792fc2fca91ce0a91ceab9756a42fc4c4a316631c4f992514b4a9a265370992921f4569ae04d25c14d4ed6f4dc25c25c0a3524974ed371f412e3e8b611a25ca48c55542946084dd6f0fa4bca992e3782ec7d1495bc668f204b8fa56c4e8ad14a334ab9314dca91792a605f5a45d8b31f418ab49522d25256f0a493b25254ca294d336c68a933a5753114d09bade9895d2762764a47d554c9060c4e8c6c697d19a265410a992e2de66c25c4f8b71f44e85395529456ad21752de60d3b2ae59cbba621362523e8893042a63e8b8b3659a1e137152146b7a9a2749487d39c292274c92ea4cc2921689d87e2764b8ad14d55494ad213a4c94124c1375344494914d1123489d07f0f63ea761692aa9d941294668a69ae276a29570b7a7655d290a283baaea68cb16f4eca9a622cc4ed151710b760cb5ab65fa3e29a96a360aba6211aaa9452de51c46d3b2fc6593f29e45c5151f24a054a622948d0ba14a55ccd0cd514a793b13b28aa68b7846c8d242398490a915ca68c714b4956d06291a334234a912e065265454b453cad4dc16d2343b86b23e5183994a11a538b693214aae846931137294a2a9a12e2947d324e9))
(br 98
(br 189
(k 10 23 0xa90ca1128692e3644ed4b2660ad4c4a2a4603f4c4ad92329664821ca939c1124e8c91311ce13a10a45a462363f88912e43ca92628d85d19a1124b8712a652c9988d11b26446c9988915286898a4611a9296209890f2a48527c4944bd232625d8988a9246234ad20c26e9184f84c51b29e4348d0b71464b8be1fc4c4cf09b91a4346f09da6e2dd0f13f39c9b045d4f21e468d61522642da484a294d4cc9d12e4942b825e9b8ca29a0e24f93a14b5149914533d2317719e8d8469d209092e9b92d0c94cd0d2cc0f66692d2d607e9d8670e20de45406355d3b2664fc4f88d13748c850e21412aab09450e253d172424e8548d904ec85144338390cd0ba3884511a4e86c8d20a20e49d9834cd25131051a6219cab8aba764543893a1ec9084c49d48ca2aa626e00b52d1a4850692dc3d96d0648923e81468bab65bcbf91a162128324a488d2150f19a10a4ea628d89181a41f8a92965dc8511b091a92ab93f1b22928787b554236a68ce3348a846a5a2ce22c5cd3b15729a4e9150b394d56c9da36177534b688d524a308d25a334b74c44c451a8a3284f8b710a25c4e8591b24082145a421537224a30f620c25c4196e2cc564469691172245893616e4085195e05128c9d13b26607e9884ea4a14614d410bb93625c44a5a54a1a0a093b19a8d9494c4a29253a4bf12129a4c40b68d84c84c93129a8d8a91b24b83f89f1022bc6790610a998224974fc2a64b8d94dc03296246d6925c6c8ad5142483685188a26e2c433d1b1665dc990af2a4224811b22b86c816c9916d2c46c88b0f64b89b1762b45dca915e86825c891b22a46f4b4027d81194678af5647482db322a46ca5a1244ea962925f45253f13f09f15eaba6e27e4c52525a13e13e4684f92e05925caf07b12e2c41ec8d1bd450acb325a43d88d20420ccf48c08b1a43e9522540691944a854a96a6959051494365312425948506dd492768d89ba96484b28b7a4a38821428a9a4c4a30651164ec11232a8a0a24e8ab90291825c892961ec4dc8510d236485591b2468449591790d25646514d23654825d59152114570a31652a50d0892046ca5a5f84f83b0a6a365dc8b86054d2e24c4b6a5a2b92329616946d5308b0b2b28534a593f236429211321042647d07b51448ca32744dc998b69315c4ce91b14b56c2744c8a3514651452962629b851a664841bc5883d91a2a52d434c90a78cd17e2a53312e2cc54d2339d13)
(br 203
(k 10 22 0xbb44c51417d8346c6788dad6494302484664a2a824c955092a8a14156d21564515490a32a46ca761323342648f94d05f3346511327427e2d96626c2a65b8b113a4084b8268cf1312cc9d09f2b69b84397619a274a095516e494810bb13a4d8598e64181941949f0b3275130e61131462cc4d93e365310a2a262fa9d889936554b38b30e69f92f1690bb514408890c227628240957145195390a2a725246693a8f91a46d23023eaa8762c6a2a7659ca784e96629c3585489926cb58598318b347cb3a3623e9996516b24692a1e0fe1523482c90a044a621c44da6e2544cc9b95729634839ac20d22a51b056c851955908d873554b48922e8269025145549d88fafa5641b25c490aaa54c8b94f5b48983a4732260e90946513707346c8553452d2511f23606544c9717122e2dd3113136425d2551425cac86928a2246c9024688f88f84da629da6e584909231370ee8d8cf22eaa8e908d5948984488b9132354509f2047d05b12a2cc5789709f2344d9610652a424699a3609f1a545334052c891953121416c2246b14d23e4946683189f16c851444946723610a1640e68f9121848d0d9204644a585245128abe8810a68d9214a4889234b4a2623e1525254d2ca28a4685d08b93b52c9ba2614d49446ab611a8d8e24e811a9d8891ec29c54a361ac2341ed4126c5057314d27e47c8b844a66a5825c8d0a7214b702e952b4826d132a65049d89b91746ca3434bf0978990f6918a70d60a5b4eba96d0875ac5b51708f932a6a662ce0fe9b91323e2fd1b0b31321664284093728a8994126c46c264972dce700ca621494ec918a704a8692fca782985f47d1b534b28b28fa0ca2741495351b47cb291a29a2759d0a78c092a20c53a36be89dada0a794643c99a623988d9d224615352cb8a625945353f1534ec998c0afa1ce8da2611b4c49188da2652c262899764ec1464e85797625c4e46547c25c53489a7656c5db0a276b58275311cd450732360e655c9091b22a9d85d859a3652c52c8a91b4ec16627c9fa9a264490fac989d89d89d8a929d3114b17544c8d8be2365f82f94d1311251f2745950f14b18128a8f8a5a7656c8a92f5f537090a7652c0ec0ed3b2ce05f25c9b83da9626e9dab6539730972768f8b397f2e656c448a6276266a58d607b4dc8b89ba362dcbf0a692e598a78a689ba8a8f9171392d2998b294d48407e5dc7b4c513434c9)
(br 182
(k 10 26 0x5a23411a2f97e266a796529254c7489989d9452b629aa397e17e9190f4c40e705691a28d2306d325135148a94125a4bc48c4cd7f0a591a5346ca8a98844d4552415a89a9e32849489889ab6595451d2be8272898d92921cca785346529d451390e643d3b176b789b0970458f62420f625a51a622e658a765f83d8989664554b03b0f62b4b58b329c16625c6707e4ec518458763b8968672760fc830f625c598c795a2ae1d97308519c25ab99469889da5e276324468b315a458568c94549189904383f91a27c5686721e988234a31522cc5691633c54d1525e11628d23132c584cad601a4854cc2887f2dea689988b5145153b06c88b235311830a313155d3b08d5ad2d44c650a318f1d22ce5c525242454bf0972cc5ad2309729c25a74992366418968ad2c64e4a991525e4cc0f6d9a46164a58caad8918832ec0b625ca78e756c1ec770a324227c9697e246b58b58bf16b4b498a260cd2fa0d29687d2fc55d0f4ec25c5789f0ee5d8ae1132fc988e70a325c56851a1e4da6e12d4cc09a1d23e97e2642652d092153242969629b86506539c4c50f0b4a6264ac211a1ec0f69d828d3b2fc918448d908932429c16c8a89f2fcb28bb214338324a71ec5109f2cc4d8518c910a4684195a9889193253c17148cac9152662b29094b1b29b891a1e26c2d2288a92fd250bf1394dc48c389121ec2fc391b21454dc4c54b22e26e908a5a662880f5372662fc4504f8a348c990989372142152314d26428d450b4a623d9922d21172fd4b4944dc2653339d13274054d3156cb4947534bf1662f29d92126614d2fc67a264bca789898f16659c4f83e8cd2fc089534bf23423453466a26348a69ce12e4ca6e152a0828ca78a90fe4b8bf16633c4ec18f2fcb7a762728b8d923467a629684c49697e25a9b9453a44dc4c4ad94729259c59d371316549d97e2cc6792f1329189893729287a360d2085016a9a494a31a4a91622fa4485189d8be4e85888a2425ac25e4c94708b13244ccf46c9d89b8a31521ecbf25c08d92e9c925039565372622241469b89725e6c86902de4ba36565372961a4999315042965f8995a48d16907f26411a5191217e228468b1032ad21140b444c3d2349925c6c89995b16621c4c95213222652ca91b2b2a5a29650452c1672bd1329651ca7ab62262cd774b44856913329658ca0a9a11356d1703491a2664e93b1522dd310ada76276a7a5e6488d92f39d0d)
(k 10 22 0x17d23423e27646afaa28aaa2a0a2162276514319712fca78772344184696629c730970b35f4418a7031a8f876469152268d88f892368a494f19e44c8b8e915c04a4e4928d91131848d2041924e454a3e276a498111f63417e0855f4c90e28f86b1062cc2299d1362047d1412365154f04085a928a4ab21125a44685f91f324a287b4c49d0bf0bf2341444693a07b48c7303da465a49709ca8aa0874a3613b2fd1519523645cb89ce0d22a50f33411a1a4810b22a41064ea1e11a48c732b42d2298a926615b29e4c48d1521523489d131236b489993f28a899921522728d9ce8684c4262a997ea58e72825548785f91f0aaa96988bb054a3e4d89f94b24a4e51348c17129a5f91f2625554b0fe484b314e53c4cd6b1d2a98bb24a398a58a71762cd2d053474aa65f9250e92728f8bb13640822648c548c927247c9d524a68e922a14b5652525abe88f8b28ac852d4d24a2546692d1b2205311d25f88f9ce26264a66b0848ccf09d18c4c847c4b4b313646819e98a9a046a62a69165f90f13339d8b0cda46b189992317e39c4b8f611a17ec58918ca08d2a6c5a5a89855c8515a1ec1061948b13a26633cbf21e4bc91b16e584b51309b08b16627444a2633c9f9232425f85fa9e58c4bce704d89d44c9292e43d6b07311a654c59812b253c20c4ba265d8116988cd24a9994f05e49c98d235314b4b1854cbf1474ccb49492ca8986d06d25c2fcd91ce43c97a969b89884dc5fa965947396b1372969688ba9e47c17e9c947484928a58695351325e58ca086c826ec583d84296ea5a622628997e2261ecc914f1546696b2c699a1a27253c6682645fa6ea08a7a9a4b4a495922a5544e414eb389b96f60c8b97753418d22eb39532fc4dc9f36a68d8f1675fc8792f051a2e4bcaca9e12f4dc6308baae52c2fc8b21e53ccf4c44b49b9d214b2ae4c52d2d251ca48644ac97e1fcb38349314b4b48c9296a68e744c5342624e499a9a5f9532ee139534a9933324878e70a9a62554bb91531a5f486a824bd1f46da5))))
(br 91
(k 10 24 0x27e1360cb2354b14e988398a5ae611a659660a932d6308d46ca993b17f09293e4bc878ad90e5993b0de9182cd5b2e6262a78a59964b84a48d0cd1452042962da52988aaa3628abe97e11a11a31c598734954114514b14b3222883948cba9252345e54122a6695504697e18119a918865845254132aae89d81021cc8d10c4a5af0de91afa08b90255c9da461366388618ed791a15c4551b1e4236a094b12915e9192e25211b1444097e30425ca511a3e819a4a9252aa24ac684d9252048d0fa368219af2b426c0e63c853902292348c74ec294630a55c42b446cc291a5fc6147108d1f44b9250a715a658588cd2fd290290ad584234732a50f47c57428aae88329e638a28e607d2357d32445c5051b26608d05a4c4b13250d0c924a5544b94b14147ce914b02a48d11f3354b4a4c195b0c60b7a52b3866a3e56c334632ba8d90d39c1332fd312c24b48b95b2422de9d848d3155487852d332b6262534c190f22e524bf17626c134cb27636545019ab395b0328b24687d2fc1069689b63c9789da1e988b39662640bf4c56716667cc794128e4bc878995251b0988c94ec32c51432d312e25349d97e152234598c927c57a664841966486592e9782625f96914552d6716650497a3614e1fc19258a5e2bc4dab639d0d02ccb117e8d92f19625a9986110d59487915292a782688685fa6648c4d9624552512d04c5331ccbf3a44bc87892a9e63ada08d93b56c52d0f12e2762765398314d324ad95313b192a589d94d4cc43cb353c32a59a461522cc91ace9880672c51b0c259425d4513636420c468951f446cb09029883d1451344cc8d90f246514cd16702cc8d29a1526695552c8791714b29a29a66a460832343ea364ec5a48d93b0fa64a629497e2aa21e3599604d95731c8d0b2881235af25229258d3b2a60862a44284e4b49021ec3285497e16663a46252514ae9157254b095296ca81d8b317e26c5d8cb2365a4971af067daf234408639362ec8aa462a62cd1b0432464b8ca996aa8594c71655145f8cb14d46d41054aea4cca48b15841652fa91a9666c2c411a5f9554a44d84a5a32040792546b31d3b08a97913f4a53b26665853cb346d0f1312ba276a68b306d12a166a48bf1968d8296bf8da248918bea363e8a693b2fa0da8d83685f16652c8d08d1f424ccb194c947c52c3169d85654c5342cc854cc2965288209b19a99ae614b2a56913350414e4685f95225c4c88d9660e28f81353b25265992868998548b12fc45ca516625c5051f3a409b59d2304354cb090d18e1968786fcb788318e63c31a624e4658ad90d4bc878a5a3e8d9cecb811b56c2528a92d43d4f2e65b456d7f08d27d3111b5244c4266b98714a453c3f95531c2b95b14f21e8d96627e1bc4c4919664ed670998bf8c743c1d8572ccad9552821029d84d96748c2cce74942c4ad92909997323453cb99924fcb31ce8682fe9488114551c56d1712943d3116d13128a41aae59ca393f2662cec596d5fc53407b23458a5298a92252be828a98afe59cb692d2824fc2ba5157f5356f14d56d231294ec25a4086c84aa52166268ca0948a28d6329a148c9991a9289889fa6652c0548d641a621eca390f27e22e99afe53c51549276a980761261fc832349d94f0168c7a2ead94f27696820d5b1f42c44092925531091a5253c2c54d09a3354946c53ca582c517192484948b6a369d8c596716d53c9f854b229985488b0b124c4bafe8697e0a907f2c4bf1667489d84ba364cca58ad1291b24689489d9326482cc1043b234368878d908d4a45f94a0a92344b99216143c5e4c90c94a4205731655543254108152c26c4a4811265f92a10f2b2409290d24545481d8ae5148695a988989d22363248786552405f8d6a5963276948d9494454878b3a36484e732d7b)
(br 84
(br 189
(k 10 32 0x9184bd49246598a493324656c7d1170bf46d5511b11b25230457aaa54ca587f2669b83d87d2763343244cc48d490cd1ec652cc48da30cd25417eb38ae2aa4d8bfa9e34a0ae6499624656c5fc0fe8793f19c26c5248b15e56c8b87f27eab93b2fc43d4f05d2b42d29989d9732c613f5953343c2fc43ca507d3240e48d4a42fc4193f25e56c6c8af11a11a4b8c95bc17e99aa66593a4b406f20c266429923643f89718d2663349791543c4ec5d09719c48c2ae29a765f8234bf12e59843c5994d144ad27496851883123106ab9752d24b4339152a652c57842a665f87725e4584195a304234b313356c0ce9989612e11a334bf0bf4b44e85789720c1dc5688345448c3f8c921e598f63285545b58d18d52c296b6a2a4e8ad29a4b4cb09994d0cb274bf04a169164c909194d2752909f97e66820cbf266968ad18208b13e3786507f1164183f97e4cc60d6543c25a25a3da1e364b2867146534a993f2b648c9715d3710f12e1e41464b94d25a306419230378fe1dc8d4dc26e3f9290ee33cb309f32422c5847f0de1dca6822494a1e4b915115324cb02e9922cc68443c8922a3243781f962196aea5a112528d09992b24a46ca9a0b12943eada0de0ca4291a15d21427c5889b0de3642c47f6f44b9812744b43099a5fa369882146c97e0ba4fd6116662c9982fd335f4364970b8a6611a9d84685fa66b4826c7f25c5a49d866a9a9186a4cd6e42cc1664e99a19611a9d897043933274518bb2d291a62cc8d94dc52c0cd2b2b0a662e2be93a2622b84eade2fa91a1e16320c2aa234b4a6e989590cd25ca584e87f09d1694cd371360f61169996610e91a1e29a334564668d22aa9883485189d2ea32d311314cc6691a5fa529285c4572de2e299846a620fa5a565123029252c9d86e428ad15e9893f098a9a9baae3644fc7f0c1a6e26e649592ba998e727412e2d22648d1b2329654b40831252312e1fc99a4a26217e28c2344ea625949da46262b4848d4d4dc4dd3312e31a14f254cea9a648a683faae73814b266acb22322668ca2944a8c89590692cc7d0cf166e0899864ac2da85298b16659d9d053c7d60c12aa6852a763d8656152d4a45bc4ed5d2b653c9b89da525d4a482fc4b47f26659896a62a68e746d13053d2d11a989133a44bc12d1dc650de554a089b31615c999462bc4fc8316d0f60b34b44586b09732c6513a3f8a7a961240d20f619445c9494d0f53362c0f41f0a684d0ae3483d912674a309687a4dc390a327645c8d8a626e0654dca0a6207c26c571962529d8a6a2e27e54ca795d29a8988b94d1374cca0a362aa22e8d93a3f97e09fa264b56925e25a9d81ed31045a625b49696652c9d91329e2829783d97e998274bf46c4fca792d03b8ca9b88d08b2fc8d9466484dc9725e2344c51b2666c8a59ce868d7)
(k 10 24 0x4c42fd7f13ec584b53159cada661312fd231235548794f1ae2c25bc648282ae96f2ce98a1e2d28a89da924e41954c4a497e918b095322e4e46489895313117e5244948c4cce744ca7843d312764cc918b329e97825d670bf199534a088791a36499a62928a4afa4e8e912d14a1a4a492f2a648c6c90f08718d144cd12f0b249555028a4643c998879320b4678b28b5a9a898c69472ca29433c4c96696ace0d94b47d1571462661fc518cf2262d210696a761928a8f611a4582761ed570dc524cc9691243f8b4828a66658ad2742fcd908922a52c32a51cc1a9658c52d332750f10f28e578bf13e1164394d0bf33d330cd0cb43d3b13356c4ccbf94154c32c2c9610de2c4608850a656c7f1762924ccad95328c0f699a462666c8e61671e41fc43c9f20c19e3e89d0cb144274cd2fc43cb18a4a2a4e46c92325c25cb11332d2648ae9880a6134bf0fa504b18e611a20d2d3a46ba6e08d6d44e49884c45128eb48992742b65f8c229a1f4a309b92d55cd899f051a624dc2cad258822e5f8cf29a988585312744c5494cca781fc999311464ec3e97e11a11c54cbf1a11f4264b34b4264e744c29660c99a624ec59d37137504a392d29e8783e8b305fa62b4a2a08d26e968973a411a9887d3646ba3608910a2b82b06792e4c89c84a2362682b913634b284e8c912d28c2743708d13ada8d089d09452d8d04c449634a692525e2744d5a44e49895b2a650405894ac6a5a9d89daba494979630d092d29434899146262588979ce8d8fe11a3a49c84e852d8b6b418439051134c68a6aca272c8898962648a594f282534534b0896a625a4a08fe05a262a687a29a4c4b48d22ca3357d04eb165359d1ae5fa662724c42fd3728e2d29989da264949782b92e6ca1a26617ea091727223e2929d9392742969d8a49ce27687a521814ec47c5853b27447c9da52aa899ada292ac89d89da9251cac9172aa5049c92f09d4cd4f01962693a22e5fa760e74a44ea6613a4fca4832c5698131a5b55552c554a495709d58c5982eac247d152ca2c299a1e16d2ae52d531412da2755548d311ae3222342ce11aa5844a7658c2352312a9894f08d2b4ae85f8d22ba58c9d83da4666a521b22e887a825f40cb3349d15a5044cc5f8ba1556149474873a2613a4a4668668335492825c443d295751f062d69246504429492ae4e97526628d3108a88788797e54d31554598a0a9253d6d0aea52276aa8832b65248b8cf5f46b8aea263a51b09c85fa824c4469691fc5192f22616150443a6611b1fc505331466484e51b39c4e4d943589))
(br 182
(k 10 25 0x90820ccf48c4942ccc107d0871b4668b24b84c4a5146254bf1131ae968369ce146262528ad1328785885f89733c2b4609ae12e4b5130cf14f09733c59112364a515b45c4c41469894a33460851962264255131312f28782645939c490a31b2304ac86784495943c224588528fa5fa621410d298a9205a0c633d3744c7386b9322b85f9d28d812d13135ca59712824294a22cbf176282272588850fe2fc2c4691d20e46c88925c294e70a512e608cd14f2650d01ac6b85d906988d24948990d1ce294c700675a4890c2989412261c4588d90725f9250f210d1645887b1370e43c92e0379121ea1e2aa0bf2949993721e16419eb493912e1e43d4c41621ea26494450a526e5c48d86310e7393a0a316629c43c9c9824b88b0ad12e308cd0c90d2264c690a1121923084942cd132242c891b1a0e4cc86b89a0be9c92e13c66a8a25e28c898bf0fe4cc262264974ec2782c99a214b109ba626c845c515334c4a48b7a761374c52f13148c59853491a621372fc918d95c44393b13217e8b898ab616632cb7a9219697a8e25ea792104b8b4a96d78bb3726a40b252c8b93b246d7ab22b2296266878bf13748daf1e44ec999232652501466497e2cc3d83c99615d28c8933217e54c65ab205f2765f92f3653103c8b32de32c87a62166978918bf2244ca9253c9085995913210a5f85999629e2fd3b4957b04c93e2cc2e29193326e14cb7a960de538bf92e26ea789c925266738738fe13928a2f2262a9a9a4845909b92124a389662628b97e8993a0b21594dc5355b0588b22ccbf08b8f22fc0de26cbf5ec4183c9662b2166bd8721965ec3d9124e825c6589b87613a214bf1e4c485a15b29c449992d2304348b8966328a28254891945348b93b2c44ea729885053107d13a43c238aaa769b82625388e5f8a692f2cd49149264a781b825c894b44c84b49d8bf1953705c46307d4ed2d0ec27c274a597ea682c9ce8982c54906556425c891326b82f69d9ae056989b28d82fd3129217e6694f3a427417e9983f89d196598514bf4ec274b78d692891a9254c8d87d0871332a621e6593b1fcad813485123304338a327c4dc4395b0ee45d6f0a294621419c9d13e2c45983e89f29a2c442a6e1dcbf4c413e28cbf28e53c53c77196748989ae39846c64a6e49452ca784e4b49452628d8c9169484224c14dc928de1b22788dafe192999170890973243247488506d28d4f05f28abf93304e45f2c45d9323652d042a5a26407a8999216629c4293a4f8968648ee5653b2d22246089f17628c2764b94e9b896966166999650972ca658d90c913e1325393a2d26ba5e12d1125883e8b314e9b89914a0e66483797710a4e8fe272236979ce1120531645193a0b205128c9d1629c89c8520e43484b9d203d224a588b2ca2c422c610a3274c90a3364bf4344c4132b3887896a1a21e98898ace598a79369991712d12553d3b08da1e535231672aa48c0774bd2329627c9693308343c43c9b4c410f4c57f25e5acb310f27626496a361834b430a9689b2425653b18239d0d4dc53c26e59a5a27c309d210d14a2c474ad226e0892952d26614a4f9921695bc46c7484f9465152d4c4494ac96630431620c3b8de5ac5999f48c1c42f9ce15d2729686b28e53cb593b1823fa2608da769b9531494c497846c9f48cd731c8d)
(k 9 23 0x1626785897e26e528b348c3f90f1232828b8ab843c5f9965054b2c64fc8b84089ba5229a3c96913723453443c9b81ea52aa88aad233a46865aba4ea762525740ce4289b94632cbf4cc2fc55c55c5914d4cd37316282a28aba5217e0ee9b9451ed23089089584ac9691b251491a5a98833923027d23296988bca5a9b887a9e638a69672623645342643d10f12eaaa5223425c3f846a1e39c2244b97e4e84e8bf1aca797f13e9b91710652c9f85d4574a34ecbf2b617e998e707b43c1b4275670bf0f69898b13256c35a4612e12e5f9964082c4bf26639c39c8d21e5982649ba1e53c4f87f1ce63a4a17e2fe2ba3655b0bf50422e59cbf97e3c851996282a781e5791829b8b38aea9e32c9ba1e312575691171171969d894a8a17e2828b89f5345146ca6e18c8d1990620ad2b225d171462c49d8b30c615a678f2454146588a5352448d91335a52d4c51b05197e5744b48d05908d4c4124368572b2968214bf97ea589909897e4196709497e3344683e8cd0d64f8419322cd2355c3045888d25c33c9b9ce0811372c42b89d2464b88d09688d2945891b19a5f8519ce2b42fcb31ed13031c3e9312461122b8c8a5abc9a91233645f5494dcd70491310a525c25d13204e900be4184731e3da5a33c0a54a4852fc1372943d8cb11628cbf072118ac85553b2963d852ad23644492e25273846d3715b56456d1729613299a821162ec294973a50d)))))))))
(br 139
(br 137
(k 10 22 0xbe8e915118aa6859c62a4a12e4a45a53943474ab22be32c1fd270992a421aac91a49829aa898e2e8569292729a851828d5910a36415251862932468b9494949210992b425ce926a5884086518e3c84c85493910d4a4cb1064d415d4d1392b4ab94a18e4a45c8ab84695a19e5d87b15e9c897031c992521b44995f234a30c72526082e4970a918a28a2e5510f24c8a2a6213a4c53509b16752c2865ed57176418988972e61065d8ca94838852da92b68f847cad2045644890a162c7832b0231c23e63ae618e9d8af8419622ec3d89d91f2645493a46a4a09711a18e989392fa2e52514a4d420d294b52315b13948c0ec2b2868b9214be8988a32d211f2149b4a45853549414d564b29694345cc295af1574948f94f19e948534ac9474a44a45353314b50c5452527e8685449f9451722a50d4c55f04e4a51724950d4b42342e450cab9394a4a548452c9492d4d4cb2fc48c4fc938af96d1454d4a89292e649d212ae24e9699619659cc18c49525cc32d6d24e3144f52110a48d390988afa4224e4cc9f921584cb2ae13f434aba5a48d7b15f56c11a4e50d3a432c30a515212a24c53925a9d823e2bd432da4eca2857a664fccb0e94b4938c52a24d54b3240aba4abe93a27a132a197217210613232cb907d25c13625c9e87b0d65b44cd7d32c9d2942747959426209894a1accb2756525a1948d1651391824b852c9283c9762fa10c9692eac9322865f8408328932ae2ed592354512512614a53d650f22b2968af31c29ec09392ca09906589720428c99274274b395a3354318215e32a8a14a176be98e18e96a6a17617255c565451215f4cb13d5b455c6384eafa514b38a5ada1325da7215932d35098996968e93246ec20d3104d8b21229894a1dcbf15729c4389895e194cb08319667855c8348c19e569321572bc20ccf17e9280bf16c6785c9226589f05b24a1f4af0fea192e27a2344c491aae2ca5d92d28c296ab846a4a33426ca58a292e9e898a6a6082153125a12e17e28ca517648d433242ca988c13a5294642ce2a52915f14655c9a88508526aa885cab69293b15914312e14a3d96f2ae51a4225221a5f8971352945445489e14a90825ca333ccb121304e7)
(br 143
(k 10 25 0x1310c151453ca18919435141223d9232745146913d1d53515728aa98a79720638a0aa2a2ab6919292be05b93916256d2326d8b1395cc26d434946594f07348486828c65a7264c5492f25a13919a6389d0cd32d3517316557c9fa9e2b61335159b50432d294644944e8c715728a5d4a692f1d24cca9ab626665827533484465294c427c6384386b0b70c550cad8a313a24c2646b49428a4086d1dd2325a29c90894a1a246a99760a531eb28928122c29790b4a4aa1a5256c4ea8a918a7a1a28a2b65e52329aa092d52c8d05d87d4d4152ad8a29322ea28aa192925e8c8a2a663a45150d2344d491b162522720b74a54548c8691552c16e4692915e6584655b0a7a32659152464c45da5a3284e52301365055b5149a8a09724a52305a54d27e50d2326a4e4b0b1608508126d2326a252b18a713a5d851529282a58cb4947490d24228a13a9a93113254c2464d816ea193654d4562c2fa9aab6097a52a18d952c13a9a97121a2e423498a522526689ca96658a2a828c84bc6acc58d585a5452cac59961225154b50d1911956c286484cb2b6a9a9e4b80915454d28a4b8790b713a2e4535512862b663a822869a9314ec1554ed4324627609aa4a9d91a11a258a08b627628648caf9354548c94a24650c9c90d15b22a434a526c949460949024d54366c5149d90d25212356c2153b4947b3162ae29a94a961430694944a93d1621752728c86d19a2c49d902282a693125aa28abaa613b1e498a2a48428624619a1946d29e92a964c52916928a232514a72668684280dd8b26c0811cc3f9435053b09b096a584b89b4a421a1d9625c96e2a6494949d22a24848684f4be94d19a4ec1e53120457d2d09ca8a8689d84b24c9091550452c494498b7125232a292e12e4845105b92e2bc7b0934c5290b92c2434b28891314648a8ba1291195143da864c49da6a2a6514515210e92329484a54326a53419353d435dd8b050d7d4658321a56c51486a9623228d33039a3252c8699a161286a0a762969688689d26a4b45c85c89d52d150a0a664ed31294cb2fc29c25e8aa76514485532be52c9492d05154b50c2452931214e5d8a92be86890ab62c65151912f276999230505552c253d43090a76a688d28a22a9e89ca6a057ca748463a8654c359762769188aa624a450c4ea324b458ca2831454a729da1a2769994613f0daa09352d2276ad91919b0952fc25cb90d657d153160d65d82e54d25a4a54b0a1a1aa288a93b296b193106d296998235192524c49d85c963176a6a465b8869d213f25cb4852d45534465770ad92ea78275192945153515f23229a5c8a1a8a90850d452244652d0970975145385f14f1ac4988714552d290a31525449a8b70b72e51511915223299a626599224224256d432be4cc918a18a0a764a52529612950c5193229a4d46694b304e7)
(br 101
(br 140
(k 10 24 0x21e48450d330a194a9e8c0aaa26664ab209d4bc2b53d06b4b41024285909890a4e94f25a52ca193a4fca582e89e8992748324e2b46689716d2342dc50cad143335551574b490ab21770b250c9d25a53d7d2942b253c9d09d4c42753f0a7a7ab692f05192e4084e91a14a9684e8be64aa627a4e4988810aba664bc4e54f5f42756d0aaab248565159495410aaa7e5b4b487b19e56d3502b29293aa0867a6a324650359023025a415b62d4b55c999794d412ea19792d25b58909aa86be81d49086758b4cc9393d0ad235430668b712e2bc93857b162b449d3d50c991275555906689d1352954315a4f49397d18b27a55d592a64b499afe13a55c674d592e2349992d324a08b284693d1353245694a334a0a7209d296aca4aa2898852d57093aca4e89725e4e42754109d0c1564832940ca4b9320bf274aaada2aa2964c44c53925e9e852a666484c4a51929685295a5c8087ad2605591825552f52c9693907499d2da49c9e93952c5ed412fe5294526212e17b49cd28a30cd262b48aaa7e544a294a5049c89392f1c54314525e62cb68e92822ca988a2b122824c97d4cc0e9564750c0ab25293928a0a24e44ba6210f52c5f3250d015a20d552aeac896af26249e866a4aa597f12f3a415762c1cc5faee2aa2aa4899e3124b8418cf5e474a9654c6093f53c55c1ac5a55562ccb93f2a65fd4512f29e98812d5e4b9ab2ab82749697d19ac5a5e2fe939454cc2b45283a95e061182a79310ad49cac99e34abe83ba1a2f624e56925035a9e5787b2742948696e0750e22694505b05b294a393a13abe8a289d334a8827e93b4a14a2dc5b09b56467a1a2a25192e12e05294e4e87e13a67867af255c8d0ce8e60baab25283aa623349f9252742942945b87521414a42af23a49285b8e29e8488cd1ec0ea4e84294a868544a533c16c2d266af21c49889fa1a33c6909d1d251428c71234bf0aca1a214254af93328a988be93a554a895704c8578971464293a434a894a21a3a44c83f234c950d29)
(k 10 21 0x6682dc54a36316a18b4ada64965046c9d32535064a3696808d5551b53457d351432be05f57c8d24e2364d55508d1725b99219219212e5cab25952d48448408d4ecb0a4253c11a5649ea42585434d428a5bc8d8c625c5488d3245854113b4b499a1e28219a2b51b0bf54d2910213553c5b9512b226a33cb09591ac2349aa8226aa185394128614e908b3850d35282538c6a9e988a193133c2824d5312dd1b08d94b2740d424e23434a36a19670d611aa28239555842362049d4c541262224549412728d94f08dad22a55b08d1523493b296276bea6a29a27a5197229622a2b2228aca9a51543048a9aaa82d846951535310a906b234262318af2049d4a4bf1451675052d08d05928a0c150c5b8cf564b886b1434d4275291672b22969ab1687932928b092f1524941724baa210e988a0a7213a296a885185c9361d4538af19a0a32349d5042dcac8532a414146c999312aa2c92d27a594164a28245412a45b4af9272624b55913912429a54acac38a285114510aa0972266504988d224e131534b92364e41c89c943124b0ae25297e24e17e2946092f15929a4b4978c12442456952c52c4914633a998b89274c44cd414a425e98850c4c56913252aca4948d94b09d4cc4c4a59772a25bca393f2ce4b44c52516d46c5853317f5149da8224a5852943c25c5294327256c87825d2f1614b429454a72535591591390b746c97139294a1a8a1732729da7e2c2152a18a54a452c1224b83a8b8ace52aee64c52d4d2b6938a095b2d229a94a2a05918c1644894d2a468c430b711550c48b7213f21ea186305d54c9db1a2821528792d2be2868d83696eb08578579529984ccbf2b64fcb98af28693a6264a1a0429924b52924a17e2350d0bf14e4d84c4488c909294864a1a5282350d2a4e902949d28a46c8d14321a514a9838a964cd4119214a5053512d11a434a984694633431a6228a4d428ca52c20b28689b19aa882947130433c4ba5215909d90a4d94a5a425428ca51cc3c846879274948cd2fc13a324a99331329488691a136a08a6839a6a4a4869732a64cd311415b44a464aa253850d4125e4cc2952119212e9484d8721822385515521a192948504a5132908e25c894824d2925a46cab8920924353125e0bf4a417c5f8a74c44a52f4cc2fc2945728c10d29464a622650f2a4e7))
(br 95
(k 10 25 0x13b09b0c52ae9d97f286a085c8b128e48cbea9a09d5f53506b2342a450caa94111a4da522522c4468a91ec13f272a0a764a4af90f25a14d50d4b434136314b10e612525c8d0691fc25ca509d93925d0d0739362345059f13b4cc8795214a488a1935089136b6a42af8cd286ac82552132455d7115b2fe29d3524e2b229cc5152988d91431232a49089aafe49ca7a525049c8a786497f5043269892756ca69352862629493945414e9894309d1b2564448a69729489f09b4d40ea9495215f2740fea686a0fe1186d1394b4b696219a2a89c8a92340b653999272162548d931525073ab2172276988a7b0265c275435048a8a7a9a136448a794325a9ca1a42a362462822522524081d962234851b231446c9493d4e42a4474944a5510fa10a11a9c9294b44949c94d2ca4a5211c41594a4ad8b9122365234642344d421498a425294d102152948909354ec4852d11b4e41a94c51b2e626a205432465351512d1722bea197b0f617214f2e54111a3251b11b644276b99290ec46c6496109d50c9494d0d6bf8a192913450c3251b0f609753424d392349494e868484a68b3a5a2045b5154c55b15925a0afa2aa196529a0b950d0d4c44353926a236948192a1864a6a989394853d0690c521454813640ace4c44f48aa862722146c88d27446c9dac22a4274c50694354108da8613929a4544ba86408a6ace13a18d310e723426c4b04d9022d8738912ce2a47b09b2722a4348d64352911b0732744e46c8891391123649d2045c8ba10227439c8d0814ec0ecc5097585354941ec17c9b05c94a2524347b05c92955c4692326c0f657877172398cf12e24d431432464c539464a314315913b26210a6285fc8d29a919435040b0a9a454472629d88d246314a1962167504629611b2be935494554534b495750c55d5b2ce05c92e2a49c9621d41694b4528a9192a096d2724d51516d50c24aa78a6a861a4c5a76988409b28d8b8965276a985a43c9023645488d810a64a622aeb095120454a2a0da454b9272294a2a7a2362e41cc9c85952d2e4a2823696ab2514c90734d42e429c214b111a1ccb9a5a0b9545530b95154d4c43249a8fa17246c529354f5210ac94f26248c17b6948527a236214cd1524e42154b55d2524259452cd925a62d29055c9495962c0f9530e69994b14b48c928c594b09fa96498b2ab6a1a322525641275ecc5aca4cc9b24a28604bad2534534c91724554324d4b23614127227293864aa64fc8335629edd8999361ac53d8b11b52c53d252fe5cd2d14f28250c8a951016d412944c4b13263248aa724fc92867c9293328aa0a9a9da1a5b814a14b2956526242a522caa996113f29a4c52d12d2c214358d0d3023d8a788156c09b4c52930256c1412c55b2969290d46ce9)
(k 10 26 0x1974ec59ccf15e4c415b55ca2a4abf96514122a9e95f27e2624945c97312512552caf13d46c46c565312a29da1e12f10a8689922a46cb9846d0f4ec9708523622a5cc21a8da76a09510af55cc917114b27664892a824d4b291b4e409d15a52caca465f4a7aae4f44b85ba1a5952904288789ab0e56c928b912e9d8aba465cca688d926988af2aa2aea0a4213f1ec13a528ab8f624655cc08970f62e486a96096b98528d64282446084e94a48ca29572be1ec9f89e84b0f6678c752c930678b295a4fc928b724c4a45488d21a3b97614f1761654344d53d3048110a16e52ca513a29e2aeac8408bb131275352e656814a568cf25e4354b176948569352b65144e94149448cc92bd191250cf4ec534988aca1e8d84b8a91ec5782a47b236609ce2ae748a6857c5c96e304ba961091a5a8dab61122646282c446c9891a2a45c93b4b42c4a088d55d5b1270a32822dd1b29a48c9a92e9284b52543c4c52902b68d92e5352d15148d1512702648d5051b2c20a31fd392521410c4a829da3658ca59292e65950f2668684088d931234e905c8e90ee4944bab64a4a585c95f48d1908d89a94a989232a2738928af93f19e19e46a321fc33c4a47f13e1e58b0830949061e4338b908d2dc106a795f31c4f12908531c5c8a527c01d91a8c93e0f246c6389d10a67a4615a2944e852a52106678cd0f63faae0a50ad14a13c919261ec0c10e24192618e4c8a50ea28ccf07f1222745d87916c33c690c109327c6789d2342945c84fa1a2744348d296296a7863a4618e3c87b2151922ab28a082655926a928b2a322b286a1e22a11b33c98a4611a86a7609d21a58d0f13911943c919151d2b288c91b1dc970428a51fc3d8102172528b11fc971292a4a306949728ccf0a90bce750c9b04bd3b324a589724a3a415f192aca36514939512761d67494d24214d27c564648b719a5c4a093322a3ad5f09f55c7493f15e9885b82283c88921a468748c526443ab21622365ba9a14d1d21c4be92e29aa08b7026a9a468a0b761d64ed8f10e40a4a4d52d02caaa852a1a4285695e282aba6625c50431d593a42bcc926a514928eb4640d405f53486945296af93d2de8d92f2a226a264a094b1d6929ce13b2622d92929624a2622dd0d086a824d84349a95e5154b2362b24bca8850464ac65e4b996d27a54cb495726a545154ec2b24c452aae2344b9731354ec28cc94850f09da1a3b84c53b24c7486087b0b652c0a527ecd94b20c20c7b0661312b23d88692f30231c4e94a2d811a98aca8786390d17660856c7b2623290a1411ec4d4c11572647914b17b43c9709b1990990832949b12e54c855cc648a584898203989d2645b2424b8568d61325d83d89743c2b44c8ca27a434c92bc0af0fc4fc4f15918e97a9626c52c9f24d1950c70c131534a2ab22625b97d2528d94b1314cc9aa5a4f4a1abe3a43ac50d5f1432bea083fa522beac896a6a8c89888d8fe1ac5d9732766496f19f1d62663ad572de52caf89327627646c759354b46493e15b28a3f93311b3044c54d15b13c4c5572963ac9d96f39c3ad8f0435432ae1b46694d3040731651ed431d68c93524e14550d4b2764b8a30974b44cce7051a72648999432765695e11b4cc54452caf50c2424f51b252ab8ac850d312d2286a5aae928eb43d6702524d557494852ca10a9d88789d82649746d2504718a15b46c02a4b156d591128da4a9891a17252887a2a4d494a5a28628a5b86702d95f4851b2526485295915913652d0f1792344997129a25a1525b8bb29624c49c990ee6498f0aca5a5543250f07f07f4b414a648974bc0fe8d92d2de87854982a0896aa29d89daca4a50d12d24a748648bb0c12ca12616d4b05b0852ec970d610a1821d9360810e62740854518e4349fa9652a8614aada32182738eb53ca7)))))
(br 115
(k 10 20 0x25254863aa257c1f4294a918226c2a44da6249491a6e064aaa9b92f18e3054b08358ccb53cb79234bcbf89b1552fc398bdac256c6396e16e26e9798a0990c9544b493124a29a9c8a093a4849fa765840c7146a8a764c4a598d2d2484b596154d1f1d60a48bea525faaa2b6988aa82c9926584c5712fa9b8a48fa2e25351f0c90c9276a49313151b058a4a2764c9332a65949b8c912d0a6a5a31651a863049991f544495231252a2a283253b18246cb29474f44b465a9a3e8d6a69462746384914d174c4a9204b962a4ac22963342cc7b4944dc850753053508da7648d150a508708dab6b884b55b4ec2365396d5a4598b699e9a854462a5a2e4a3a9a26a2052312d1928a85445d10260896867a464c852d3524651d254e40fe272272aca362361ec6911b32c6094a3144a89c8b4846b429a8750a24e8b911b1465889a8cb162b28528b126e2b291862a8e46c9948410a10a235670f626a8f8b315f265250c98f61520ee4b85fa460f667a7662c9985f8b312e0f6678af5ec66455c9904ca4a3da96a183e95f0a189aa8aaf95347c64c8f8fe5fc29a47ca915f1165ec9727215255d7f15f09eb7ad20752a4a197e4551b0b315211228c538fe1521322f87111a50c5c8a353c2be548b306517c538a325c29c6f14f4542a4448a714657c59ade2865f88a8b333ccb4a5131311432664c44c53b12513646c98a462624952f17d1d644c8d955063a76234aa94550c9293109da869185f47591b2da65a5e24614a9d92f4b5215640b74ed4313b46c13656490a8644c8fa462aeb284593b2369796213b26648d3129e18b32ca492f2a648cbfa5a59c8991f05ba5a48c8f8b3132a18898cb46cc912d2c212d28c1ad1f09b48c2e4c10b72cc9993150c1621364ca863ad250b31022e4638a34bc4944d8b72fe0b0946b393b2664c4978b3a4a2dcbd8b350ccb5042cc5b8a515223632c63549262c48389921924289693123e0c71d475a5e08e4c45a4a18c629c8991f46c3344ea4ab888985299617444c8514623650c979771962cc758c62d22d28d8ea14332c8993309d46c18ccd10292abe0af8a946c1f99624222659c8fa36236428f60eb57c57ccb28c0f6505432dc32c18ca314e2cd2f0408af91a4ea4adc89290e11b4f46699507519a4098200b84735ea190628c44c6b04732e4d85f11353c5383188da264849693f32c29d1f4ec2cc28c890518b32244087528a6584ea921963c84b8a5304cf4d50f00a928c648f652c52d3907b2dd292a65acad84d85ca5e18e8f87b11f1c41ec8307b4dc26e4d94611f16e639772b258c9897b56d4109b10f2dd4750c56c6288992d4e40fe5391a252548469361212945492916233d43056c8a93f47d410898b9262a192d564b2847d393244e52904691f57c4c54308b2a435a5e5189c8a30b1544a3959262a68534b38c7042972db8a913f29c09890b368f883051ab653498a8608329d6d0b92fc47d0f2dd3b1d60c54e49889692118529a9d846a6212d5652f0ea242be94a20418a2b6978a3abe136a696f4e450d2127643c8f9321392ce538bda6e50c8985197e17ea399212d29a988c90e2264a39628d851c9e9321472648d14333c26e4caa621cb289f89694a4e44e52f2aa6253b09d94abe852898a764557113125e2724553b0491694e4a93244dc25e4f52150c7594b2c23248a887a5a25e98a8212f4545e53153429454814a46a423253b25a8985454727615113289a7258c9f8bd95f4bc5b84fc7f26225c5986783ba7e978548cf28ca0a862be0afa5ebd8afa262d94152d2932d0d)
(br 145
(br 137
(k 10 22 0x146146428518c70ca20caf0de26a9f8bf0a333c19e41935132568ac89b95e5249f8991290ee19a578bb514ad9391575ac5647912e6082955d09d5245ac4b8cd4a42949485287b0c7234ad1292bc5faca2529e8a5828d455253513f2ae6486484c8f633ccc95715a9c8a897914a2a2ac866b022ae5255d27a60a8629209b15c5fa5a122a98ac9495b4ab94506f0a6638a2a6e0fa324ac89a94509da7e2324f87113642859d3f13e498a697e1465793a2b25cca696524e948a286784ca9a1324d94327a1f4265590a34d4528af08d3256d09b664c74e450c5249d99ea196b0994e4ab84193e2bcc704d9574a44908d09111a5ac3d9394a46f0b126a162a18f22521294d5434dc24c5893a2ae4e5191351328795a08d1362954d25208d31d350c75144f5370a4906272638ae2524b9820bb55c20d4d122324305191434e4b948416c4e86ad3f20c2749705793a5352106293a1f46511905b3148117212e4d490a521b420cc71190bf136528790772324c8b10d6152648648b113a6288c8810bf1365284ca9a2c413a8c8554a45b49d93d32426e6483b8c92fc5c952136878298bf0de25c4d8b13154328c3260cf26c2a8a90eea18969395fc4ec2a5391ac13694aae0694a4464a52cc2444da9a12d534c520c5885292143cad1290a94d426c9c8b9252be8a68a210610694a3226e26e9a9191e4879828a852cb30871666393d18a2bc1228c8c50192145493a13a40824c4d98e25c0bb31a3284f8b7932214c70c7625512925f48d18a2ae27e4554927454a9a12e5c85b5710d2ab2988af29a302a482a28f85dada4fc8d15e1465646f16d1e48798e23e14947c7115a19a59846a7215a988ac9362b2a68c55141bc8791517e5c96208256ca48cd122464878b4a62272524878a193947c57859d4327e5bc830a5a928c98e9a852d490b4a8a292a591550c1b466aa20e2b993b0654d427651936056a3e55d6908119425cb10ea3784d85343d13a4bafa2a22babd8a8a962ecb98aba760ee03395a24898a1e3484296209a3a8912a44ed3513b5f40b21e936418a1855c6797f50c2390629235813a52d5f0ea33d492ccb9a3213a0ca3483290a464598b12625f84f85f9221224e94911f0ee3d84383888f9664883885d8b327c27c8b6bc2443d97e328a588f92228c9d98e16623e6389d8ad17629247c6b2ce06b2ec7109b2cc9f0b118e2cc2f89f1020f4770a910a47d0f11f2622ccbf55c8d4a525)
(k 10 27 0xb381d45c9362a44e91b09b28caa8408fa1632aaa687d1a5290b7272468b12fc2c4528408a51554a44694626426cc125e9b826c4e8b91624dc9c95b25e4b97114a0bf28c464b75144947911a8f85351f042a4a2dcbf11a2326792f4c446c1c45b84280e646cb75345c8da275292329287b1821164c89f8a596b47c978b624a3285b8991e45296605989b17b5ccc59671462ce608b395a948b393217e588ac9810974c426d732da252a08a48ab8cf2e28d97317f09ea92548598912dc575514a4bf2141162fca8a525784d858ca4b164f466d454a455d413560a0a8a55c54b0a59c10d5d163524c09510c2a522745695d4c44c858cca8ad3162a5295f54b1492e2b5a3e928bda5e878274634564851d65b54115e19a0a92deb8846d575648515e5144d9629293d23e294b28c9276a1812e19eac90a0af89b2d22cc56a365f4aca92a18be9292bc59c1634f4ae8ea5b51b2fa11a2ae674b38b8ac642a5203aaae2a4b4a62564b7a862bcbf15109d4c40bf26caa93f18e2cd6311694a3e9293b4d40cf16f152a189b17e588c5172b8a1e65431626c5fa1e46d452da3ac9d80b15cd0f2cc6291b05896631c6793b59c40ab29296514a3249a94d2b64a52d11b26a1572b29d92d2922e5430b9324b2859d1b2fd21049932126214b10b32bc46d490b99661769ba5218a57c5bc2d25554125caf9391852aa5252950c4dc3b84f936ad8948b729a5245897e9d85042f90613a5f85f92958c2fca1962bb8ae8b4991534555410a0aba3245694d13a31c9aa8655c9285c85a4b9136a69575e425c325635c450c5c8f22c62766484ba6e31caba921326685245249f26a31d4343c2dca49630f655ca99370b1494bf13b0b9505770a30b714d58c28d492862a4b90ad4dc5f55718e3353947c19aa6ada49c2fc4e4608a085b84e96642820d371dc498af2642829b9021660ee4c94a2ae4e51f0bca8237826459a6e26c5289323e2a646d3524a4b846d35075504bf081272274c68bdaba26e8d88daae6482149297e5949ba52b1943046d430c911b4a4915242b42daca2e6908418a9aca978978b72bd2746475a2a25218e28a568a184f8cf3055315b4bc3052923431c9b1350c70bf46c9b0e206792126d1b25e2621e48d151242b2927056a423890a2f250ca691b08d90a5fa76365370550ad29a264609292a24d93125e50d3d1510933040bb1cd7726e2b61325d949296575450912e5431630b90ee2cc9b94950d6b14515d28694949172ab8a88654bc2342354d4c51f09107b145524ad07b264594c10ca1765c8a28a99768f8bd860a962ec31ca307b4dc0fa3283e98e22a4995a978358608f62965685197618e4d82d84197626d4355c26c1d48517628c5682656728665c9495715d4bd4901a4911761743a89711aa499e3651b464d7))
(br 103
(k 10 26 0x1594844988ca4e15a8a88114a44c4c8408c74b4b3a321dca596510a524969964688512e20d13302524579574dc9391513a3ad3524a22a4954d08a9ae49541266242a384cce91410eb5652d0e94fc5052508ca6e9c94d1472662c4ac89315e9093122a25a8992743411a2148c92d35caf9532861369393327223250cbb95329a9093124a51c2c4468909ae56ca19711323650d14923250cbb9274544541126ba924c4928934d415f4652d2a6294b894744c65a3608da862c4598a515923656a6e26e988c143c1dc8c8465371623a4791065fc4b95b29e1660599625045d9332352d11b25c87a1a12d4dd150d604ba2a9b8234b34b4a482148d43c21a31d0f22a3584c84489925a878e907594b29496a320759822650f564175490c10ad4544284649891516257b02264265491d248496a6a41a86043c8d494a89392ca10f2cca5a3221e908b2a6e24a8a8e92642368793711945421eb2846a328694d1374b4a511523220c464a511a08d0e228c972364650d04cd0d234a892523265c13c5ec5481c91611a528b228e598bea96102b0a8687a820b7ab23ac1d68ca6e5fca2a1e16613a13a5854328a3ac2351b2fe8788a94a0591128792e988e94d4cb01da926ba5e0b143c25c98a2a3a44d8bf023a1e56c92927043d2f5044bc5292124a46c93ab26594d2ce53c2a47486589691a3142f84b8ee54493ab29b89092d1625f846d2d26d0d14d44c31d354ec2923651b25e254659311312865f93b11949c4192d26e49407d25ca6a6e2cc1252743d8cb2928d93731a5f4a697e2b4968418a9820db328e5ac60a4ea186585ed432b53112d46c294bf1d68c84b4ad35d150ad484748264930d215a5793d07f4b42048c88caf25345e427653ca49195e4a8a5a1c4a689d50c2a28ca9609914330450ca99968aa6e26e98896ace4b85196209b96228c5292e4ec569d20a188515c4c8e94b44ea4214625a0ec6f1024e4609471622cc5286c82cd1b2b42b4651460772b446c7132c50ca895d3042a22cc4e996b58b29d28c831c428974b43d95f13a9091a07110e0ca598c7234408b38b32742ee53d4920c9ea4a13e2325a46c8a68854b51b0a522a204468248fa6585bc26ca307732c46a869082947d2429c865846a6222a58a4a0d2294236548f65997e8980194cb11a5489d1fc4f8bb1620fe428c68da1150ca6589f8cb26c448d728c58c89ad218232caf09d94329450d9513b1bca389dab29092e4cd37065850c28ccb4eca995103f8f689865a66568a393228644d392820de7491a065b32469152c220ca1a4e0cb14a4bc234548ee20c99065932224a31133a4974b45fcac82bd594dc4dc25d4308d4bc378ac906938d717324e4bc99a628c804e6583294128c3e91a2661c86588a0a68fe2141f49b2666585353706512ca31a428c811430b499d4cca991322a6586b0cb4eca513b2c44dc8c9d25fa1a11304db1616b44c5995f52d4926e92965276151232998974bcab8eb02cc691252143ea265fd1b0bf1ae4dd2d0af96728c18259ca34d452c4f1251464353f12522c11a5189b27422c899330a34fd190670812444e87f5ec4d44944654b2345fc3fa360f68984c8d25982148b0d222a9f9672fc0c1205192262b43e84ba1a59c2148b0970fa4c8b32bc4fc469671252cc1634954b10d4ec4ed571d65841f498a363782625692d1bc450ab91a1bc1bd592be2b20181382a288565671664c80eb282a3959226c692d15a46899899a265850d10d0de2357d0e444c99896177494245311d64ec495134d4a91471155849e9412ae2769b82487352ca28a388b1664dc9fa3221a2ba8ca5e58c2d68688d4cc234988970fa2fd1b294cb43d29)
(br 148
(br 100
(k 10 24 0x4d4635851434f432d1b1d22687b2fa26a59aee0a31963a57f2be2fd310a19451d2529511574c49a87a8c96922a11b1963a44d27aa6a26051a868a93b27a3695d0a18cb14617520c5f8a70a189228642875a4e4d4cb0cb0851fca34c4be832c9a90a9b832c63146a685ca728a8298a52649e82266594a4fc5653112a2e42ae8d92704294610a5fa262bc9f82f850d1508a916989550d65f8518fe2869f996ba850ca588532d2f1151b10a7244cb152286979328c93a29a8f8024a58b353c0b49908d9491495e48513d08508d94357c9b94ac288d8519962360e2658992943586748d2cd770b2b92265154644d42e549534b085c9532a25c49aa720be1bce944c5151f4b42ee57c232bb8ab966514a49614b498a364e4659691f42fa2761dc45a3e4b86b1661f42784591b0d61f45997326e428a6a2a3184c8a488dabea691a25a2355103e8a518c29c8d16613a8a996055d3d26a319650aab494d4e5130899969392f12d3a43f8b74840968898752cc8503b16628ac2a3e8c81c51f11c464531132fc18512d44c8516e5844c96647d4914e4ec11a8983f8a9a6a4f52d0b32dd210bf8952145991314e584a493b4c51b15e2261514c4358329666c51912129660c9f93b47c1f4524448d647d6b089ad605a23452c9991b275190afa329e93213a4647588f96719d2756b09d46c4847d12424289852ca893327e9889f9771ac598bba7a8c9671131f5750185191224688ca7a4ec4b5130fa3881fd3b584cb13709899d1668c92d2c24dc3e99697a1e03f91f27e584b9a5e4cc5993715225e45abe4641765391f17e518539372969389b9391464c47b0bdae6a69130468a51325dc93a5a0d629c11a1b49909929c38a5a1323d9374bc07e24c3f93224ec89375cc1c429d3926e5dc5d85d88b06625ca30b08b32962953944c93a3e028d136149b927294264909274bc132b287b45498a7609906b52c98a5e2ec8982eca59325653911513944d3b2bd4312f045a9e4e4b38bf2624ed3329a1160b313e22c931769393114b5642e411a9690625a53a5e25e25e4b9314ed431390e217c52c5d94e8f824e4187b2624ed432bcb708ca5a4ec5b9d212f2d68789eaee59c0fe9fa3e4cc44c262534a912e4547f05354b44d9d05493d4ecbb83164ec492a4a6a624dc535631372352f5ec5a452cb322a4c57115316e4ccb19710fe16e4691f6942a408d4bd7f52ccb97333e47c9b98b14d14d47c3f9372e6b18b0aee2c212143c97a7e18b2a4a51375d4485391334c53b0a929a0915359d16689abe2b2594968564a934a5bc62d4b2424552f07a0deca89faee14b4bd710b79154bcbb9394ec54ca693f33a4bd1f0a94cc25c25d690a21ec5982bd7109ca69151522fd1308a9222744b8511721224cc351020491fc7d14a362a688d4c54309114b07710e14352c50d7f16d7b27616699a5e2fc8f8a1961634274454634b32449d8a6057ae22fc4cd2f2449f84e06125c3d15f4842ccaa8aaa861729d898a2a286968fe9385489d0910c697524487ab231a2a407543146b182cb624c82102a92e0ea58ca503fa5e598e2286286ac96325ea98bb8bba4e99848a6214a244454d88b2aeab185c5434c4491333a51932d0d)
(k 9 25 0x2b49685442952726a6083289a98207f2b47b0912642b47d0a525cbe82ec65182294569461721bc598a715a9ea868f93112abb9321d4589472e62944b48144c20493a961cc9f92f2aa504e912d20c25e54d3b29e564a588f97f0e94b5512865ecb49412be03f9d2a897b24e50d371522dd0d12f0a326a27e4d4ad0a30ec4d4b5b66a18a515d31c47ca69022cc9f8b719a4ed2d05993f4b527032a9a1d8c70e6554a09d226e12e89844d37294939412b24c50d1374844e91a3423044bd511362de9aa1e2c6928398e91331ae56432d370bb8cb16e2a44e8914cc5c95926ec28b329a5a498a1a49c879132fc50c53d130972264bc44d6b22c2264694728620c9793f1ac50c898f613f1465a45792d50cbb14310649ca392f5ec524a495a4989925e574749a115d1d2564a51062049a94716e49453d1352c23453d1332c26ea89432b21963654b25a1594bca389f15e57c8f9665a49893f24e8687497e21a35c9b8a79824c43d95f15e27c899691664fc5fa6643d191d614b2ba3645dc9d94315a26a608bb9662e44a84c9351665285c8a515a8c8a193515a5747f04c94e2b42a61cafe254304a52345fc5753526c30456a4e8f949097182ac9ae49447d132623aca6a360ad2928c92d0294ad4ed370a530515))
(k 10 34 0x242292ac951262286bb94b1d25c4b58524a6a6e4b48f9392628d827a5344b9432724c452ab28d893a3e4b50d1514943069b94946415150c8d94f151514bd96d24e6b959052a365dcb485da7e5644092725a8c9312722321372655927229a5293124e8689b9592ae24c578cb26649ca685c91b29a286434bf26e8f88d48553053c9b4dca8a2a1195649289290d4b51316b052a869b88d052a6e569592a2242564a8aae4f4392455434fca58ada623a493855c8f93127a54c4692d266a18b71964e440a3226e4849c93153492817e32d1f2b2454989375347594324e8691b1372a68988c93f1d24b49890d2724948d91322ab8abe11b1124fc264cb4345651351c28a4dcac9311832b2514b5a4ea18e9242294a3913051c9b94f1d65549e9452b2748bfa5a8c874a425341332be5349b94a4b4e92968f91509744c9892743440aca05ed532d6a189b2ca52d3723e2b2a89312be87823e93831ab58d90fa9386cada2a6a1a3628623e8d88d9469e93f35c9988a91b4849c811b50cd728a48463a3e9693110208d1ae8d94727250cb9865a6e1ae8f89315e4c48aa1a11f4346289524e46d2509727a6b95326e25c4998f13a334a29312fa2dd1f14f57c2cc23eb5893304988cb2b63f81944b8fe47d0d15910d51c5b89317c236b5a2a23655ca50a4a364f8af27e136234684ba94a524c78bbabe2bc9f8de08d90a9b9272ca524658af27e418869028c8528a311b47c74931121236968cb16e4e428d150d949c3a50d24a204bf0a4a3647d0f504172169524ad8b92ba4549eafa5ad4314549ca88c703789e94a17eab95f28656d4115a43c1bc5296d31e0b93052745414a8d96d15a57c1e5272b643d612fa4b447d5114325a49d5907b22a25aad8990573041824546f2a21c4ad485370289322245c91b099236a08938a5564236ac95a8681951f28221a969590758c14351b24e7485689b23e4b4304638a343c2951521a18e4994716e46c40a6217e929134ec2360f62b450c214ad47c6f0a090a364a88c72941949311b2640a8a3eb5a8646c50d3b14a09747d2128cd712123e4553124a0a53a46c9390a69d2564972620bf47c9b9252b22949891524215f4b42e8a516e63d1b27624c57a821bc4b43a412e74a3e4cc4c88211f3a4a528a49c9095926246a1a1462868da1e12525d1304ba5a4fc2fd1b26249c89a8e5882b4a4a3e0a3484a48ad159051a2aa493f4dc9e83983051f4dc9e9494654324e13d5a45a48a8a1aee54c54c23e1d94355c3390a2ae3b84189726e30459b1e2a65fa3258444860845aee53444ab205b5834dd4d16652c5b45696b45458d5b11f54d491372322b52102251f0912de27d4d0892fc4ba92294609592ee9d89084caee4ed2d46c1494dd4329a988e910215a23629e1fc3a89f195191192622243a94931c29c969028989d24a9a84d412e59a5a4e49d8a517c3784ec8d4fc3687d08d5348f826448a3e4b43e8a513b25a282534a785993b4b465abe29a57d1323412e469135ec27612ea08b357c6585048d0fa968e20a547c6588311f29c52c58a2623e998a093b4b429cbb1372cd4312d0a092e8fa3212e2645388309732c54d1925a2ccb74344b48c98d29a47d3124e6485345884ba82564152588204975652d1414ec13912e46a5a14a31e53a3e2c68c9928683884b438838a425c88d04c8caa8a3e29287851a2a4f48d81bc569372928d84281d8c747ca509ea36a98ab84294a58cb2825c7d47ca98bb2e4594b68a1abaa58909268c927137049b66525434c446462d3d24e4ec4496126257d0d03e9494644992d1772de50c465632b654cafa3e4c53535c19226446a1a0aca32538c9204598648764c49293524e28a9085289221a328a09591324d4a932d2f)))))))
(br 117
(k 0 0 0x0)
(br 106
(k 10 26 0x638bf2b253c9d850d2103897ea88a726a4c4ac8a929e49ca50418399166397b2be49c02907e5f8ad0d64ac57a4211617e9099b15f10e9a92b4c448c98a4a1be538408bf25a0d6524988a48bf25659496a969199e0a115a2bc64a9248515064a2a286918a49235b43f98e12b48c8a94b192a381cc54a4a22a1474954b0a5324919611be9a92d4ec31ce912300c64f8b654cbf0a12662d52713531c468a90b518e2bc538d621d4b0918bc91a5f89d15a2d411a39853d6d31d4b0a296230456b0233612c7d10e18e324af12d296678a94ec10a5f8af1ec13a29627c5a8fa4b4c583495e25ab897e02d9422c4bf16a29c578a94ec4391688926898d716e155149242534c90971942423197e2429a84ba5a9187911a2d412a0cf50ca892125a49c9aa921644b8992bc3c8b511aa282a4106b494125a92896a4231b0624a5144b5215345345104b8d22d8534831251d41d5211942424e8950d2678a68693065fa46222648b511a9894f0d197332458d7b26e1aca2852412e4aad2304568930ca349410b20928d2498389272625449aa46454bf07d264124a9097a2a0aa13a24818d431b467c5b444454993242f655cc9434af0732343a411d112d53b02925653126a264549252769189890d26a6482422b44a906919411922645493b4b451c4d53b2625f9272bd2b23608a92125a20d3516a2fd5f15e2422d45f99e192a38454c916a9d85fa4a2ce25a514ac96d2ba595431674d42429a846a5a2a43eaf212649c5689f292274448b515223464a6213123454a4a3a5231371653242a44fc988c72926489887d286514b50af4953b03d95e50c468c748c0f6398af24e5f8939432464b41e43e8e62a42fc5a87d4c41f4af0a924e21c2a4c926a52c6b27c0fa1cd4309f49c5499e88a26054a4a24a27d2d28649d2322a21c2d28a92328224a98a762768681314b59530a1d44b96507114324e3194553417750c632c644d7d0712b52312312350d412360e2a3887484b904181f87725e59c9f92b24c2bccf1162464b88f12325e4c848c951ec25c5550c5a8ad1430b90b948c632364ac67a4e21c24639893112264438530c620c8d35cbb03ca2a14d2d4648b911549c930a156c67410f454a096e5cc52d5f0ad29a5488d4c42bd5512556c8314b26ea98928caa625152b14b1834552d057a1e16e2625c860cb72a44ed5f08758c4c55920c172a591525a32e9d92614b4545aaa649d0d05caa2292938c921e0eaa0a660c908329a2c6beaa29589897257ca792748443c52416aaaa66484648b6a824dd2728a242c192d0cf14d1924dcaf86489351d2144c2fd3b0af09d1cc274831835442d289a424ac535534c429214a5a5532da24d3b16d15e2445b47d0a921e56a621225043252d26e9382b4a11265242749d9924b427e3253143d134553501a4c92d40c096a9d8a112a64aa616e998590c91e454c89079564254bb15a18c0274908b2498692355909d97e22c6309396a648b70b51265482dc3493522c9389d0c92d41eca94cca51270a52a63245d9262a42844ec5494a5b89d94551c14a4589d12d2a5330c91f4294cf1cc18c07124e43b4e2a5530a916e1ec831490d25b49b85b9920c252c52cb728a45553098a1e4b4a94ec284cf10f020d3b284528972b65b94709291f4ec730e2152a988a8fe1922a44c55307f19e5ad152b69a82dc87a76ac818e5b9065b42a5352a6a7b0619e1425a4968c92dc2dc952da14a9a8508832a43245489d8f64ea665785a832421d2552ca2857d3f08753c578a94b53b0af4dc52c549372daa38bd89387f2be2a4b50af4b449cbb0f26783d87d09d0e629c57ca50fe276968a9a4e498af2fd13444cb)
(br 100
(br 101
(br 136
(br 137
(k 9 24 0x25c4e89909d2247b0cf62425c67819e4fc2792619d270aa18c4588d0f65088d8a2a1a1941ec9d0d25a898814c9d04f2649388933cc4898aa65782bc7b1322345a89d92e4cc4595219e2da468a92a6598fa13a0548ae2a68692e16a1765f9263e8548b56243b8a30b523453a2e04aa9a5143ea5214e1ec1648d0a31163184b95e266534a92740ae0923da5296815c5087b25c1ec8b099ad2498c391a11a09e25c508710f63a81c49724e33c61272a28938b68da4e83d8930932fc46ae2868118cf11a13d1b2940d63eaca1a44d4893121124b83e8c61323b95e2548b8579160694cc4b86f31249824d6528c1f4548df2760a695e17c37a763d8a327e24d5309721a2743e88b5dc15f2a49f9772861bd3b12645cb294e23424c2f84999e2841dc8b0de29c37c678f608b2623d9172bcbb05712a25c1f86909762425815d5305746417c45c5757c4346909d06914a50895594930a19269d88c8a91bc2861253b1ec2743e86512a0fabb8890ae1eccf0a30a124c1261bca12245287b234bf10d0fa598e616a26257c4b42cd6d1d260c9726e5cc3594754c3d8252275450af14c5b54754cb88a29371a5350b50d227454c570f68c82d44e99e26aa38232198932745986f8e6a9893a1a28a09d28e0fa98a6a54cb091f2bc0b257a32075464bb12a2b83990d1a56503690d2bc5089510d2cc5a87d26ac4817345c9d29c4485a92e254274991454a45b4a314229457cb316d166398a38ae1163291a438868a51662349a84694e0be5488b14612e2a46f08b2fce7)
(k 10 24 0x5a8972343f89957c4a48d82fa9a342869525b421e4cca916a2c6af854a9e0be53c0dd1b21a46a9625e56c31897a9622c2369896a43c4a53f29e5b84b8349521522364b8962fc4cc5496628208d4f09728c25c5181e2da146258bf29e2a8548b307d24c5186ea18a590e1662965a8434b310611c4696f0c62a63a53b22e4e84c9662525b9761fc0932754b046a1a1fca49374ec9703e9665084dcb30fa2545391711237d3314b262574282a593714b4c49d1d22324c44bd3326e538748a719e14e86a760cf12452c34a622249509d0ae2cc274e925cb521c2d51b17e266454a595212e0925aa869385b8455272364b8bf12a22e1fc2353321e0754c48793346c8a95217e518938599762964e93f26e45c5190e1769d8e615d0fa1c49683083a8c659c38a1aa281c47d4d414e435451d25049a91923414157c4e91a1c413d350923a53b08b0fa2ce4789704714e23493286232a089794120c23ce949c0f413a18a6a03d2962492d46428618c2a89794e24800b0293852c9a8c6b48134692353111b12923605d4ed8b4348f9190950fa1dc2d4e709489d22ab491e25c23c46cb51150941262493b0dcb883e08b0ae58c7311525d0f11508d953252c5aba20ca690d11a504a34c411e1371a423c5733c4ec7b1ce989414cc5045c44353323e4dc7391b13c4b84983e45527022c7309309533ca987b10623c73a662524b88d92922a5189496a98b4a548469271274a454822d2723c515370a953c5151b08a87504924c4548f2a4938631425144388d0b62253104701d91a308751b41f41d43e8a90612344bd2d23c1d49791f0c214e9383aa8a8684cca924e2b867a365a84dc235312a48d8e627221a678771ce5196624e28c22a23220c4693a1553113349da505183e4b84c5a526649ca90a31529d94509d09d5149d88d1732868782289209254833ca914e1ed330a911b454a35c411a4e84b48f13a2343d8832a427454a761122a89d8e2232a2813c9d0b648453a4ec5886855284bf2941128b8a18274948f63184ea5e25c51a7653c4a44b8de27654ca589a93b57c8713311750cb191e15b1f4b70b72522824ea4e22a294548b511210626618ccf2a64bc4d48703e90e938548a291550c99a2e4e83e8a503ea964cca92860cf266a583ea864e85a47f225294c421e4a4b78a309d4cc1f5450d2678a5aa612e284b713b1bc49c871271532a4a086316e1a5171cc0ca9d8c68a693525e6784eca992f4d46b40c66793a54d4309c93a54ada2ca54d2d15f296439274c5370ada86614c988baee5b42aaa18652da9389696d4c452c4b4cf2cc274a312f58c4b40fe2b86933c33d2f22e0da5b84e8f616e98a668c85b94329a504a395325a0a313a97a8a1314bc9c99e145272a1a2e26e8f82d4b70a545c1cc6f898a72678a914519e2a497ac69981984b54316d554af99e52c33c1990e19e4cc5096e29610e5396a2da9ba4e1371ec60457d5d15f4e47f0529314cca914345c33c870751332a4509792dc0d24389799e4dc54d4d49d3b434af))
(br 115
(k 9 19 0x5bc23c408a31529694354412246846a4e23654c544bf146548a692e23623d6f07511a4d4a708d20428d450552a229a468a92d5310c193329a28d512e40b54c45f03e95216ca2850ca32d49703d11a1f45391212e28ccf13115128cbf4a46245192d4c4aa88f2925494125209a28c529415ec5384b4938e623c23d2f1894c4a08cb92d4a4b713924eb6854c7312d4a41cd4b12b23d51085141252a596f2cd150af94a1ec1b4af894a9e294b504b8de294af9272e40fa5297e0972542865f9460e65299e0b22fd15011a67ae22a52907317c4a53914745433c4e5290a512433c6514513d3517259a2613b2d4548b30b72e445c95a6225aa3896a9205c8e22dd4328a4cca592b50462c4c451a864aca58b32669782a56128a9a8a1854a2e053a7a54a6a1b45248d2fa11296a364550f1650ba952248528ba312a68b894d49c095a8a4c96e2fc5c8a506f2a444c4bc9d95257d5709db4651a722ea16e9c9650c2ac89688aa364ad69057d1b12f50c969274c5610a18a1a9a6249ca5616e87852a6210f5849c97757c2651526ea081a4368791022453112713d2a4b515f29c4c87111a2e51708d22612e4c95707509724c5a92224e2be49d2f09750c245132cc2d45b9722fc4ac8994e22a2d4a312716628c50c3d8208734aca98958be3f8518b30b317c989151435344ad174bc346488a592b14cb483d1461274ec7f674a94a50d)
(br 139
(br 137
(k 8 17 0x16b2ce53c9a94b19e534b495907354414a1726f8cf10e2ec570938ae4b49709d58453aee3a421c1a44b8a75dc7497d1315cc4f52d25252d0d15f48447c9894b2da49ca884c92914e968e91274840be2fd3f06f2bc67a3227250c50d2914d2a29685d84352d2bd271312be544949521311312bc4b96d4f42fd4507533d1915c57c55ccc96d464b486510224e2a50d1a421a938cf1452da4c494838a1ab4894a5a2a45f46fd3d26228519115530711314649128a5344a50d2d43489513228a434434429212fca51211cc24ca108c89d0b6aa64d48f92d28a9088121a21a9497e29ca304e92e4382fc6d14514e4844b48912a43836a3223e9885192d33c2d2a28d21f4bb07312e2948c89d2a48d)
(k 10 26 0xd21bd0d0cf0da2751910d1542ea21454a32454bf1194d433c5089d0a929c5188718c4549488c8e904190a8aaa627a97842a9a2ea14eb0a1a16f22a2290d1d42844985d09a33c692dc2dc4b9191522147491a09d434538891d24542d53109d21a9588513224c9091523617e86827a5e5388f19e2664386307120c1a49513222a2a68c8949154b429c5fa1a13d2641d50d03329d2f08f21a348a688da624689784b8d24a96e0932622f84999e1b48a93a48827a514b711a27a4e846a364b48692250812298a1a2867492b1f418cbb094a324ac4f51b04992e0ca8aa1a4cca902a4369261742fc6911a37c4188f1320be3184999e21c25aa99292822a68a82fa1a2323a48691a27a264cf2dc24c9d24452cbb1cd2702a42a48687345421e8685d51b21a8a92f2dc5348113a4d45448d4c48f9229d82dea283892e8c91b14f2369090d09e94521a8c92d1314845851b49c25a8c9451274354b11f21a9d815c7313b26215c8f95f06b23ea588c8de0e24b926232126869062a64b4958a998b2c24cc4f52917346c5aa6247c46497a1a43c8f086a2a47c8d8a996f25e4e48a88d29a5848d8b094d4342353b4c427646d3129a2354f28ca912b1192a6469210e923213d2e28c98d22a27a5552925a242a6aa65840de8c896ac25350d4c41c43182853935a1c48d153115451451311312a25151954c49d1b1a44c4a995126a4b48aa761754f48c94d28a276908af94d26286831ac2a08a18a9141051a72bea3227e465591454d4434a2a524b411a86a4e286ad82854521aa58989191195153309ca8a52c4ea9e2527484a53121a4e4a6a2a21a2ea584a2a829daee5f94a0a32a62a6a5812225d7d274c295b50c99a3247cb082864b850c972662b83b89e9020ee4e99e8c87d29a1410ca4e9511125a43494d0fa9a825d191128f833ca6a564cd2d25ea282754f4542740632751554c50d450fa4b49996129a9885554327a0a553d7d18d4cc52d2d0a347c3e94d13123295a5229e23ea28a1a6228629a2dd312b228693aa690847d410d24d49e8275534c497839a429d82a43989729a27a9ca6209d6251523e4a450454ca6943514be929015d191532dca69435148ab12286286a2ab20ae1154c4aa91950c54aee26246441a5e2ea5345054522a34a562a6464c1a96099152678a54cc53455420caaa32a1897ae65bc2568cb1206631e259734cc46455543296454a68d29389792d1461529888a89cae629a55c5147354c4c5331462aea1a8249d3b434af09ca7627609d5a4a5a864ac13b0d28f9770ae5053d5445456d1410932dd31024a6293a2a272a29590a29591265b85d1221d45a8a313a294174a6a6216eaf85153929a1394f44b8554c40ba989552964fc999456344c51550c1394cd5f2aa52d274342722aaa5a1a2862dd5929e514a8886a5647d2914515f4c413118d5311f2dc93a760932dd2f2369082749ea864b456c47c9caee4b44b52f25c2956d139177282564973264b52b08f92f2729e92b08f5b4ad8a5a5aa789c92f08f5dd331450bbae654d4b0bf1be2bcada864cd2714313d25a55cb693954c438a1a5e14a93834a665053f0b715712e19855c851571745715112b54d39189504544691434bd31464b9))
(k 10 24 0x54d472262345b95127a9593f29a4cc5348ca3e1190b32345da269085da5a13744c99a1e53c97850d0d2bc2751510d2724b45d8b709c81fd21454af1d267a760b3294538b70b315e58487a1a05495e8795150c4294b10d46c7484589e90d1465489b8b310ab28ab87f10628c5096d27a578418a314a4ea2a15e53d2115f5342b2624d1a5646c7d02ca1a43810c4e8854549087d29a2049133d2f226988133434af9652e69084ea724b49e94f23652ca89490868a916a244a599e2dc434870a1a1a579594642ca8a91b4c52f11944d2704f40e2a18a5013a762bc9995221c5ba1a3a41fd2111521a8c8455312442624e4af236244749192a2ac94f10f16e4b48d8915144c52733d2f50402744910a43cb08e933c469210fa5353128a49d2f23e4ec29a59a269a8b90e912d050d2154cb28c60afaa690a4e14a388a9029a421f4528a6a8a2cc4b4ce8438a61343e99e1d24a91a5dcb8a265049782dd0f4ac44d31059a6244c438a285716613a3d88d0450f62921656359d35a468b28bb5f413ab2a6a0f650d3d19d2ea274146488874f57744ccf13d50421c67aa60a51ec19d54cbf27454ccf09d134598428488e246926029e378b354c25cbf24cc9a260a50b316a2e89544ccf27e968468b92dc1162cccf0f6504578b95741462e659a6224446d3d25a4cd2f4640aba3214a232678750e61fc43852aa2225311514ec5b83fa4eae89117414c4aa2612628e9884894f4bc17e8999e33a9d82825f8c64bc3f85289d97e67a8607f19e9889dac66542954f2265485c8a5922484a6a4e4e85289117210e49c2caa191b2948985292a0b9254994640923da760f62261eccf28e4bd374b51509912e03aa5e43c958550ba0f6999220f64e88d4c44ac0a9175190912dcafa622568791f17c13357c2e5434c473028697aca4c97507f0ba952978978ba21d311f413152ca196e1660a958430aa1b62362ba80baaea9650c4914b535314bc256ab94d21e6785ba66578296464455434c45dc8d0af21c29698b162f650d630e2979331611d22649c8715c4a50b71332be5489785b9310c61c55f1222ea17457c9987333ca90b525c8a95e2662440fa578fe4389f91509757c2dd312e4316498cf15e1ec998a32725284e4a91324685a9152f6454bb8cf4b45a98d326234b194a4845c4b907a55c9c85dc468cf4b48a91f6742822e4614cf2bc288971fc6753150d3b14b0932445645ed312aa15e13112c9114aa18a9aba0ea21c454935ad2f0b915c59c4508704ca9620c912345345fd2f57c1d412f17cb552c228570c659d6309309104992259a5e17ea98979314554712f10e07f244988b98bf294934cc106a987f2c61cc99857c0be25caa877685734bc4bd1502389924452871114930b518c25cb70932353b0af03e8ca0ca99b3213c4cd6515954c8a99e9385c8af033d431432bc6314309228c3083d122388a592757d7117117119e2fd43048ae2af8b5234548a38988cf57c3d8578b91c41ec25c518af33ca912722a1ed7114d1343529))))
(br 93
(br 137
(br 136
(k 10 21 0x1042a84b49d91f56c5b49d96101dada2a84e15b1054d12d4850d0c0ae22326044a86b15da91371240d627c8d16d4d4c705884c882868968aa31d9505492a1534e55b2c252456d3516d4649d1354a431c31d4d0538f629aab82354d4e433a9aa7e49c9d046a9a94826e2f8ae9683d9872e286a620ae4a44641ac4711916c9d0c74b449c588b543445c4f98a1be1ec518770c74ec5991a0c723414e468e228c24e869312c46f8e9096a7648c2324e93e3d82754712660c91833a523a486aca21ac487ea284b49a83a52d54c9d8990ea1ec1ed7d05a8d88d2da09f24651c54c4aada9b87118a5f45989307b14246825ca10aa24c9912928e1dc2495231a5a4679472725242857d2ea13ea2a362b89a850c4644fb1a485351ec13e302a9a32306938c55145143a9350c8a6a3dada09f27e8c9695f44642a56925226a98815c9f33c11498a46d683d93f09733c152a992718a9886b0851494c43d8990974fc358cea520eaada4615311c5493519d2da62a8eb28b48b68952fa48494abe19e5a56516548d7727428e595450991c45b4ab87b23454833c469174b49893b56c166938b51772742cca91434a433d3161d0d1f40fa918b699e0fa9897d14553451c1ec7712e5ec4986787624623e9d94754c0cf50c2c8ee246a989309e988588498ae8b847c199373142f8b69314d49383ea321dc4c43b83e8d65493e4e898a5a25a23233a5f4428ab9524e84ca5a3e87129a94852d471314ec4c49da5233c2a5171694844c52715b26233c9da5a8695e0c728a46863afa08d23263a5a2fa4b4b68b10b44d446c5703e6645b42d076076a28e90f6a989aa9a28a5344915e0b105790e9184399e46ca388d15c3d93b08d31c19e21c5727631c3d93e9b8d213a3145484c89513a28448c67a4e13e54d1912331428469067a4e0d6a68c517c5487207228cb313b0cf27633d5f2fd1b12d48c1f53f03498a1f8968cba462f20aa1fabe28a9b8af94d46ddb12d15b46c9084f85b76d4302855f17d4714d0a36042fc4aa8a2a427cad9231523eb3215f28656c9f29654c32e4dca5ade30a0e267abe9d8a611637c67867a7e21c4708d11911aa28918fa152349663d85982545513b46c7b22e53817c9f83c88b142a285196613e298868921b4b489d8a329c7b18e988b28448851322349312a0fa22e24c8d2620de2a94227e2fc4a88711a628438cf2cc51421cc50fa0cf1bea287d0e433d1b07b4c49d10d0fa5483788724e594af94ec189389399e4fc1f53518a74851c98a6e5a4ad94f0a18c698a9186293a2464694f5145150d09196f2b653ca3a725a54d038a8a8b845d45123524a9a3228a57ca78c72c233ca693121a54d3b0988a791a465454d428633d3126e1c45489893b2be1b58d17122e54ca68a9ad29184c54519754d191350b3234c752c0d65cd5308d43491863a7217333d371532e6af813e9d91a655310c726aa581ec918aa1ac254cf1664c54513b18aa1a5a2a60da9b848cdf21a50c48ca1a9a3a450ccf1664c54549c50c9c93519f14548c3f25a4dc48c48c3f49cda84989f5cc4ec0fd2331413e6288d1ad215b473)
(k 9 25 0x4e82fc4f8e613e62839a929091f27e55c0af2645ca321194d452c465352e22c54512126e4288c9454c41b42cc870fa63ada0b126a56ca3534594465a309961c9885cae22a4ac94d4f46ea721ba4f4bd83986e9a31624f48fa722e5890588a595347ca1a8a5657131a2844eae2684b496f2b254ca199526eb682e55b13954c9b94313951415447cc1a8a5a45c9435c430e54d3956434aca2ca145594813121cc256b2a6e5c45ca3218f47c9e8c5286a680a5531432e49ba4223e2f247d4533a1456455126e4f45e5592429a9be28a484a188127209f37cb918e96a4643413b1cd2108d1435146e9271890994d427caba7a8c851a5a5dc5a4968c514650c93a1a24258a7207348c48c872761ccc2967514be847d452a6b4848caf2e5390810d69685789691286844ab61794e5351395846e89393b0734b42bc968fa1a4cf01cd536249685c8d690855d590b9624bea326f85a45352118a5453923298a2e46c0de53c2745947d33d1929a434e908c8208551192e4ad8e60a31191058101ccc728d6d09d2bc464b94e448420ccf23234a468a8548dd0aa10a4b42365f92627a184b907b10a3e88daae21c57a321729c96107153414646c3e91a9085188d2964c428cb90a3959262a195249d0d02ae36a8a5652d07a0aa2e93121a2741dc7d3a529))
(k 9 23 0x27423c5889d1734dc4b84b9667495b44441810a5991ec1a6e26e8cb5216645a225445b8e92764f52314d454869171111ba4c48691922e4bc418b311123e45d5329c87047d3b1be4391952c45c869154ad272860a4a725048f26e2744095127a4d44dc1322740be4e98163511099154b9a8a28a8b93546413a889274a49684dc20c8f18d2744dc5d14d0a920d4903e8f61d423c9d0da2f84a47d2dd11060c9d25215c9c8550e68882ba2c4a6a224e497aae2490a98893ab2262909151ba09d454b694917e4dc2824dc47c6307b11f18ca729e0f6418bf0831810fa4c47b13ea18989264e85b8e68884dc9894222450c9d08345c978249522222744491717420c25d111022247111112f49c5b93226e94a1a2624dc9494525a4f49091548c6ea761192a686935053c994344347128a9792324212f2524ca2a1323d84848ca5e42804399e8691920d2f0bd906484a28994a49188f1570cf514a895b1ba4d4988a0a5a4a4918a2a328b84189311510d4c49d9454a4918be5b8438a28a2ab68b93b29e374df4acaf0a180ee8a95f2724a4454a094525238a3e91a764c49384ec1412653b50d1502c51f4e5451154b49495906fad2909271ba27698a2e13d24e4dd2313e54ca082bd2350c9794f2524fc5993112345519028d2b1be3192f1432522529d8e2256938979174650d2e421a256a19231154a450d5f2325c91f1424451b))
(br 89
(br 137
(k 9 21 0x7b26e2e46391508528a358e728e43451c4657b4a44581cea38a2a52b592b0e752c2655b0269ce4853523214639c31d4b01e93295945050a56908b682b9461ad1916b0994856b25a4c44b863a2a2d83b05b12c28d1929606798e17c8f8af26225c5b0760c72bd2b61c5145c8d6ad890873a2a4648b0b597e21c4c851a523da469c8042a5a4f97e23212d2fc8513211a4f92628a8fa5201cc9922a1323e8891872152d13528a90a521a4c08a133d1b04c4a3a961ac1b44295e498968930ca3d81ed291f407e52cad88b2fc9f8e60994cc51523051a3e9a89c8f643425d290992529384a46d0fa0f62648d1470f6868c752ce708b0af39c3384b0be12e8f95b2be1ec9f90e0a50f65fa361372149494521a2342143e8a546c214790a528c434949ce0d6438ad9324f89186519f10d6247b09927264c93885152ad814286ab6988c38349451ecad8c751c5942654516a28abe8b698e4a428e9b8c75354b0999212143690d28a31c5a8a307d2644984f94a8d99e888438b112916a2684fc870990ad90a132a588b244c70a30ae3491b2343283d12d1744b44b51918528a949471b425c4a49153433d111292942b69f94b26e46c95929434e9)
(k 10 25 0x23e020ca4ace47caf137295330c22a6a29814444c499826a9484a4cf2be2345eca54c43154516e14a5b4a2a32998266a291e4a49b89b86d54c2fc8d17f2cea692d49d1102dd8b0af25249d2f08314e8887b4cc4cc88899a5e49c7397354c09911e28ccf4cc97a6e868978e747c8b094ace4649092f1492628f93758c1194cca7893a6e4bc4647b444b1888aa62229086b27a47c23e4bc51893a224a5330b72e4a7a1ab5825d31127434732ba23c5494910d4dccf10e888b71724d46e91f088a3e7389b91f16e39d0f052816a1a14a9b86793e26a439534445b8b94653356c13124e47a2231c3292d0a984787b0e2a28398a9a62a484c54929e94843a6e1372a44687129422cb704391a2dcc7046a8a31c5295326e15e15e638b9a6e54d6d0b695e9689c8ae95298a3218e49c31c5aa8a4dd1f4453308888889149d3315e39d0d0869272625349ba525ca960528c725a2929488b26e26e31c0965299e51c5ba620fa8c851447aba51c3692f2520ba39d4d07d4644bd6d0c713728a67a5a47caf4cd1124226e25a52c2dcc70b74444c47b17e041ab6578a533c2bc4f8a7a5e51a668688c85140af4c47b29ebd88c93129e4dd4b4cc23d5b4444bd0d24287a864542a616e6e9492a21ba9c8c70b72e44bd271468a81325c8a10e65b9ba534b6939454878a32b25154326a18b454a594521e4f52926e2865349ca6225249c1ac94a9a23eae893ac64b423436ada29211e29639887234ae85b9270e23e92d51423c8f94a4dc5145b8a98cf10e52c2f916046a96c685baba948b68b6a96358ae8530a5514a98f628652407d11e3d97e2dd5356c0b133c8b4dc15e4783da6e152948870cf2969388d16ebda6211a50c22d8b0a547cb598e8884bc2b6488dd2dc4ca1e445211111114a4e90949275749b84e53718eb6831ca50fa2ba31caf18a2d431c8d5148a8911724f51948c262518282739272324c84c98e2fca3a1a242878a093523228c8f0b68264af33d0d067a628a898919214264265192e41721ed0d10e43c434cf23c5b42f65b4c09892b243d0d2625494928214b23c9c91f314a89351352149184c9290aa31d1539d2f09489fa9a8a90f2824d49694510e22a5c84e4a11730712e452c5487f47d2928a4b45acc192f29a282a3897a5209e09a98b1673a1a22a6784a51528a9183752921e48c8a848a6233d2101f52921e5c93926a33d19073a1a9396e3a52b09881a58127a2440c6292679522c44e4a125e989ba4d49694d0a92329184bd194a5150fa51474826a48a629091108a92910f48d3123e49c48d191d219e3a43a48a818d1fcad90a2845f26e15246aaa26ec286d08519e3e84b4574a933c9a8d4a9a2344d0bf0e624ca792f1524186798e29d3114f25e8fa2252827219e638a344425e67a62528678e619eac82a4cf1f433d27434252428a51624bcae88fa325343489309396e9689f2460dd4a44994d2329090d2e51b))
(br 81
(br 137
(k 10 24 0x1234544dc27d2106321e27c2d92127620d2321a0991c44ecb123688886a2ea183584e89d8ee5888904d1c49ea6a0a9b164a4af0a195ead92b2368c82628c89d54c8a8368712c4a71151431d226a4648888895e4284f9234552d073434550908869d22768897b2362229a8be29c5291923445422d4d07b16b215211355c45ac5348b4e43152b1571454ac2592d45c534a8818e4684d22aa18a189f2748f809d4e52127e3998a918919154f4286172a6a4298891a5a9d91b09326212e0c69d89694d4548d88b0a6922164578a50a6388a922e1162a2918bda2a0e226249a368ca8611a8fa522764e4b585a52b2521a44591a2a48d8c543416f55c3293e09731425a4d53112e49844a7e29c2ae4993915252a7616d4c44b89d91229c52ab609354cad95e0630c527cc49771cc5795748c14a96818a2552d0c5234734ec0e8a103152d1cc3281fa36262948be25a2946915e08d1cc529651742344fcc5126868f618a45a225f816c5784b22222245c69027d110bc4d53721d3b0891422552b02863889c98a9d89aa5657857821c8d08d4d53b08b91aad8a290d1111114345b2564dc8a98a588224398712c44b00ecaf4444b8f621a5a90604c49f22e31d112a223454846a1a9d88c854a2291842af62429585093b4542a4909515844d48c97b4a4314e917c464464812424441954518e07b2a4be8a527a9490d11a0e6628b51ac1c424c27d111974e49f9531cc4888d042831a52398692f63d813a39a22ad898a565f84a52d1524d4a39812920744b50f08d0e23a486a761a403290a2c49f1d23997b18e888a146ccf01eca154ca693717222c5351f2ee9c8276b7a7223e4ec4590e5dc67ab62a69e95f03d887284c994d58c4e5591394fc1cc26a9b89aa8a578b116a256194b914323e408b68b94e55102852b54c458b94b47484ec578e62e4b98ad937314328e90d690a4613b4e4242b6a5a0b148d2b0b916f0ca28647d5318a91aa21454ac5c9af2f65ac3595b3322e64ec8695b194b09590654856912157c748a28b39728ca2e15b43491854c554dc56c1947b21c1ec9d07b0be398579231ac1cc043ab6b68a71cc3491f26e5886516a2a42c25259f139154a9891b1257a76889be1022de46d2930214d46d4912e4348a89482fd434ec1953510d2da46a72086b1256c4ba862342348b04694e8da22032a725394307b444918a52a4e7)
(k 10 25 0x6387314e584438b715b06f8515191ac7485146b18e5bd3156c47d3b05cab62722dc6fa8a4ec6385ca525fa2e4dd23046ada4f4ae95f4ec628a710e31c969d20d68c96114f2dc1729091f50c9789b9195ad0f11f15b2947b04182fd5b23e4a46b11e21d2309d1d20e94dc2a65f93723e988af4ec7389898e52847ce91432323a46b14e53d6b047c74a764d48c94f1ce33ca528629c9b8871192bd330b6857ab69196b12323ca78bf14e2d81d24c4a52fc438464bf2bc2bc6b0578c748c2fca504e95ead9062464ec274ad8bf2bc294470c717e998918af1ac05137caf16e2f85790e8f8a71ed1101396749d27a8f8c515233c5b84f87b1ce0c6638574a49725ba9a55c2fc5ba2220c94a768a89b813aa18a916e8a88aa6a4b4949211d220c978a74ecac94529e172988ad937286246ac95328e33ca793525e4a4529154649981065288f94d2da50c4a5312ba1749695e25a2344e86928a5f8988a526e9da460be438a729e8891600d25ba2a524a09294ec9090f17e0c7454a4856d15242594b926e272a28a2a8243c9495e0578832fd3b25e22a678e92945b45ca3225aac85f88317247c545194c52329e958958cf43423c0b725a8ba2a25c910a504ac445372322344a94a16c62a62524498a123ccf024cb712e314549225249b8cf4ec1434f4948c545c8792329a4d4468e913a4642a50d2de08d2b688850d1111126e4a55f21e4648512322e444970d1a765153909743413750d312328a813d4c4854544a51f2a4a52fc48c2fd17117222434444a91621521528888897e2149d99e1370e26791f2328a94a17e5b8d22763a48c92b162088a524b4a524217e8c8b118a2425b88b94e11127a4a4bf18a2c41bca713d2dc50a2a12286a623988a8a08b70a71292fc86a6223c1c4c70b74ad1723205ba2e98a465c84a87b0da2349c91506f035a222728aa3e23e8796e2be9b85b906073122539230a7454529372a410688a860b720cc713523c1894c49c92313b4a51511a50c9a82728aa768681ec73444bf39d1b))
(k 9 25 0x8b82f84298b4443b8275650d225c4453124c24d5908f58c2154f08507f5144996b2364ac730750fa2be2e88521e16d214731229d94a092508c710e2d429c9f88301c4bf0a5464738a94a425c8d8a927612c0fa1cc5b236234908e70962a4850539ce2986b0831122545ac43462cb594b295430af14a4fc6d05f8a74ec3591a388258a614a8d818c38a968c98e8881dc538751725442f8911c4548ce0638b60b653a7212c358a92364c8379d249a2608522220c484888a71069d83b11e514868a292e5280854a45355312e4ec235110712bc9197e2d4748a924c2a49944c638f610601f47113288a760a6958b50b114b2564b9d28980be549268d81391c43190d15228446a2631c5a9260a924d1b1ac25d371112620969192111146c8c89091121a4649694913a878a100d22d9214444690a8997e15e1c44a88893a0ac23a260308fa8896a15e9587f11a498498ee2846284895211916a11c8a9264195b26e2c47b0a51112fc8f33c13a2851314e0e70e72325f857831c852c449ce707123425c9d1421ce538a50a11622bc528f62d429ca90ce8885c9323a51324c9785299e4580578b11529c8e911f20451440a5a16a2a43288146490a4611f0d6578b517e8b8a29172c254d3521a28a2fc4f88684193a578578bf1cc26a4bb1217eb9827caf21a2c45f87e88a26498b92566f852c9892243cb7)))))
(br 115
(br 101
(br 136
(k 9 23 0x9a8399353045a85e55d29a9382d5272941fca70a493a5984c93909c966b68a70c249c5a91a26a668131234291cca689896726a57c2354f14f335290979664e95b0b35844bca79392524c85fa6e11a62c1354d294a903185152706343c9787d274b30398c6518710aa04e834a5259a6611e8786f2a42a49b8fe334152274498732cc8b8a525c294c71362720731a4a50a3266bc92903d8a54cc9c9522424949993a1529397e0de2ba2497d1360f646826e3d91a575670552042beae955282534a504b91a9284689d43c2be3186f07d23c5189706f1fc5347114a6796a24e27ec68555274a4639212d25744bcb2a8a4e45945489924a4850f12725224e66af25ba8628a4bc9f89387325c3358d2d245c9b88914a4cc294c103e88d4cca91610e60e6b18a92668784c48b92f29494879112304c70931524e84992f09b4944093121e4dc998a50e221c24c3064d93350c24d5f10e14c8d0692525b9272d428a2d454a4e2b653c97a6612667893a7e159494678a522a4c50f0a924e09949c978c62954312f14a4cc9488795250493a6a14349c49ccf08f2349793f04e95213231a1e2389392f1b9264b712f2624a42353f434b352c15226217c8d2d42a4690a914e3785390214e23497050c2324e5a94a4543a82345f02cb0a1d4a51170a51d42945111a4a56905394aad89887314616a498bc92912a4da9a49c295152fc18c5a9270a52a4c10890ea454990971520a7234aaa6212e5a87d0b52044c49492a0da4c84c89545413c20c8b18e2d4a52dd1b0631521332a49309d2344381a46bd2913c3c88949c930f61c4534a911a5a85984f22c2cc3885a91a4b89b09b0863f825ccf28c4cc9a9390b533c9b94a02955f2cc9a8be26c3f90d2de53846c93abe24ea29431350651647f26e5bc6798211a11a5998e09b07f33ca7a864e49a8de0a92742950d07f19e21a4688b5341ec590a314a3e8bc89a8fa334c12fd13)
(k 10 21 0x9789da364dc4ecaaaa22d2a3921262060a924b54d1664bc9093204a8911d42cc650655f4aa83d5341f4990524988ea2d24c84887d55425c4c451254b710e2fccd0992742dd2d4a449c122b0a9654cad8ad93b26297a820b94945382d4892345446915214328c46863d4d31a4f4b54c43a91524208d29c12ea18468309364c42782fa4e25c932d416a4693a23650ca30a71d4234534bf0972e4a914313312e5184cc932869389b33d290a307b19e1824097e075304a718e9a88d89585b4694849aab249c4b4a922a11a15367ca895229a608af9512d44085bd4d27a4b4c724e9880a9534b54c43888322a4d49091224250c4aca193628250cb8a4e2a4a6972528242a1838a5211e4d84ba5a5c838a4b495a825c915294468a71524ca2e0a514d2e49b9450d21d416481166a88990b551c2cd3d151454534a3a7213218e2d45f91a1fd2102d44694a14ca287f4856502f9530cf1392747518e5989b08d926548a308d2fc1a4548ac982274448639332a69c94a18240a6ac28cf51c8d24c911723342349714625417c9a93a26c234a710213237823496966548a687b11b2344082f9660e21a44694d1452745199e5a82d4972d22641dc9d0be63c57c891460fa28c4a89d33c2d4a922a29c7f1430b51bc3f98e06f0fe1224e4329461224d87b33c3a85f22a5fa52898548549510a52dc638b915d1a4a489d28a14a18c264b748429c598b74955919e1d425a5290204d84d81ad3d4b5432aa529252e43a8a718218c678b307513158c18e1d4a550c5984549952cb705c9321025b8fea08264a884e93b22e42ab2524a2896ae213a9291a11a0c4ad23494a14a5987911224231ca093a11a294cf09d2365485b902047952529829aa1e16109d14725e4ca721744c495aa21a40472155145c02caa21e4d090a51c8da5a4bc4e8638bf16e9c96528a46ab211a0a94ac4c51724e11a48833d2b12b4dc1a5272d41fc755444ad690f230e4dcad9723125448a852852aaa9d8791724f53913b2640854f4454a54e52f5340e4594326ac8be8d24e45c8b54ec2fc624b31322dc938ac9724e547295210544a69613124e49785c98e528a71c40834ac8a9210ad9729694a244538b526c3f84184ac832945955f2dc294295892d2585a102dcb927257c8a85ba5e4c4a51d44ec9584b8b313aa184d94a0e2518598c613d0812863a87f4ac43d7903948424d152dc4ac9d89b29c995045cc5b85ccb720c06e9384c52f68cdf893b6238a2c2bea7e57ca093b50c45468ca1a5ea98be9912d22347512712757ca196712716a55d8b2f25049da961521465a8b910e9b85ec9088d49c2f6485272cc5387f1462e422a5ba7659c9b93217e2e412e1c44da865845188d2d42654d0b94bd170548b524c428910f60d2468a890e0562e89880aa7e408548b71045fc398a89662044d89d25e31c2a424c8513a5c90613129a5a84d96e2cc570a925e2045bb4212e16e9f9151664c84c99e95809d204cf1432cca688d2d42357118e29a5c88a8cf2fd134a50d))
(br 89
(k 10 23 0x5492f24e5b45f95d094aeeb9a925a4a6a9608b29caeb3614d08b5b466c8314b1ad4f5ec574a5a6211a4c56713118a3d89794906792f5254b50c53d1f11f0cf18a2a41b55f24e4e93156d1125a0be83da525148d14b62cae82bca7a9662d4314549d1115f1312baa19392a249c4454d1114d55b0aa928a493104685794f50d4b10a14752c42ada88853d1123e28ca88ada4a22c52aba25e548a0a5a14b57c978a199e9aa1e0494c72a6468c512549c8f8a708d5251125ab5810a23e9391611a47c50c8524eb5a222229ca421411261269c8a54344e54d29225e9492d13625ea182c44e48d2862e4a888795215294843a6a9791e49c18a9790f26a8f84a4498a54bd1504d4638b92b24859525a8784c50f272c1852a2a22aa682aa488c6b0ea697d1722c44692127a5152914d08518e60c24d4d0d20ea23e4ca8614258a82132ab82f8a79870a25c853c692ae4e429afe29e8f8a74a44e4a08a7ab22ea94a5e8696e10e22a4c9820b71622824d843a6a25e2929a91a8793904bcb743d2128e53426d294952b133029ac4997264589362946092f04e48f2d2bf9212924a41894949b17b29254d573364e4b5ace2d22fd8b14d4acad96e2922c4c51391624856d12949d1528a50c132a18a49520b897e4bc8b14b262b391f286a985354917d24a4ead607a4bc8f8f626c4cca99252c60f64d8beb1649c52515272ad84bd492e266cae96b0bd95257456d432d6be854cae9435254b14b62c23d3108f2728f8a1a4a2824db3209d2fa6295d29a11a49d6d14d4c49284ca3e17e18ab985357f132bd8c1ab649c9b13908d28447c992dc2341361cd25274a68678fa13a2688315908d274264cf29aada86a28bd95513a0a2b22469b908d6945a95522a2aa514c5afaa4849d4933aa685b846a8645426ca1a9a928bd8abae641a528880e6a9a86312a286e89915256c2654916e978a0858936141264b70b14d437496a621432649a91a928b9850d8b26c2755b28c2824c93d30422c47d5316703b50c628b752c52d4503d16d28647d4526c2344d8c528aada2287887821e1cca5a822752524225c9393259421e5b94a534949392e523046a6a02ea46ac9271235344854714d1d44b48d08d4d53916209095948c9952454d5103365193652cc58374991622f634b1251d431164ad2909b0aba524e43c91a15748c286a5a524ac4584689b22a4857b2da286484b126416c4d92919c13a4a42b6af943234992da5447b02bea2a524d9712a2132a1a9a13650c2464da52544a324e04e07328c25613a524684908504e2e84687a0915c4671291ec214694d52506e94d2a25f4535491354f47501ea6ab889a8d24545ad212b26088689c92724a484b0a862b29989093621a09d291211574e456d3526621a29613a521572664e86d0ca4843d0c51525c43389b1cc18a29443b0e6390a18e43422c4da523481a4b893613a4cca988d56c2fc8b1525182ba4d55b2422baa499f274a694714326ab08519214e44842718b16a9482a50d1a47b0990b58d650c53c6752c1cd8914613228cad892936ae8918a32524b8ac8a3129264264c54e411a92a4ea2818cc70fa11f2644f8e62a4c144513)
(k 10 21 0x25229417e2942c55b26ccf0bf2d5111822a49a859d4343c5c856c45a222ee5f89c8bda524d84d97223e9d8524bf454b706cd432fcbd8534cf454ae8c116a252548b926a9b8274a990a2c4a28b916a30454c5a8c107b5145cb025bc8a8971292a5170a189b9430e659c9493623c2756d4448b9150a192618c4d97e5788b94d1624d45484c9113343d81e48d16225a2349931458c3199743cafa862568f9671162641b48789929a43488ae60f613eada4624c1329495b23e4d44c494a222528a90f1292e4445392144c44542c8954a42482352322a4c8b9272668a4853a524896e0ba08d4443188888b2569496e0712dc2dc632c45284a4b727c0c63da2e5a81d48d11f4a43180c646a225a88108d4d423e5b86322e6289d11527c5088b94a0dd20ca4852ab25c98e1112c4ac9712be4d4408169630b722ab388888f2c42dda311163c20423c889622148b11131c1f48a82925a4fa5214d08522c29a8895f59c4f8c70b49d86d23412a8894a2622729d8a54342e42dd1513e22a528a49624845a50d0a913a13a0997b11503748c3b1491494548b05f31c2a4a5444444548294c71ed351d422211a9490a23c48c48d2918e1fc7b054886588235291b45648894a24ead91505f1261cca191115b0ec1524290629c4f5b51592529289391e98a2e5f821a3996221a4b87b0a94544c4ada1e3049aab65ccb78910de26c2384ca1e50c4f8978d60e22762649b09929c264a90a94a44a49524a8f86bd4332e4196e25e2d28697213121411242a2213b2dc60a724a48a98e0a69621ec608811262b64694e50d1705498145c8a80e52109ba2a2e54d2942a42349b08d0a92944a4695342946089f1cc514a1a2e2741ec3f44453411a548948a92151713d3049da6a5f9468d85085288516a09f2fd2919a11a2044298a2e51b11b18a2348b8a924a4c8449621392b65245c8dd2464fa8626a294c709c8929ba286968a12642647b26a5784085785b5395a43c88d13e15e5093231c50cbf1626784e8bf10e5b416a4f81b91a2947b19a10d29cb10a68a90b527c7b1165b46705f93e294850949622044285896a57826e4a4af13e234548b10f66693209f1c42fca531c2d20f60724c9422541b4290951c4af0f210a5f85096267a2207750cb592b2da294508a914e14b2565798b035a86b48cd1724d9272648f85797e4d44685f93e132538b50214af18eb38328b219c29d1f2c450a4a1392e41ec8a8a51ba5f8a916a16a908a69625244ca360a1ad2578a916d2fc0e4368b499e6383596b08c2a46523614547c5f94e0cf1945f88d89e2a41b4a72145a82d49b14a25c4e84d94e1365787115229a2345499a3d8388cf19c18c3287f1622a44597d1362942891b13929c3c8a12651112715218e204a4869236102284bf07529c54a6a29451d1511b11b16a284bf0a15144b89f19e2bc18c6b0f631d113049309485347329c9c897264a88c122215e9a88f8af27622c8d89b13a588154b12a43489c94a0aa2248d0810a744429d250da48c608a52865a88b8a513b0a50972ba2756d08319442a8616cb116a2f64ed2915126a494869295341624d85a95d1ad1122a14a2844ca7226a444c133c444194b110226aad8408b133c544c106b1394b4a513b454252578a522255c9b11a638272a68a112913a918ae29a3f8575432460fc26a63a724448b94a2226089ca2a29c4d41cc4da2222e52953252454276a9a726785283d87d276234cf27c20449494a3622c8a95d24cbf28d13)))
(br 103
(br 107
(k 9 17 0x3044548785995a2a6b68a389b95e0ca5089328a9788a90222aa689090a12f2cd0d04689510a454869432ec46481086976514932526084d4bb2861768c92125e47a561622422429b850d2b51452551054c632ec4686254d27a978c4a8a988988d61312b24853710a4d8a2a325185d88f0b34dc5249392b11e62ca585197b24255c37936a183c92b15912b525375340ab936b696325e9bafa0610f21768c85d92e176a5a8628652c9b98155c2cd2f514ad14504a92124ebc8b326e568938e24b52908c92b2524543985b28ca2895a6e52c4d8a28a113156455d2106d0650e64688115a8c88c8ee2a642828444aa657857a525d98291816627c8c92d2625149b1260e62ca2aea185149fa86a492f2b29b81b49b23c948b689b95a2d4ae8b2a528c97613e232b292f1ad2321a8882c451cb35245242cd495049b1b248426c2b5495656d04292d26c950851b23892917512925417ea3a92292ac860d4962c5246c8e2a1843ca58bf12e28d492529a8234a11412b23161124d9355b5110969595e450d6d26a9082ec2fc691112cc9b12d0919475b543111514b10892345053511129a5041cc24a6a53dbf0b6a6a97a929b85642ec2d4b3445371b24a527088896962624ac82ba824d9571b22350d07b02ba8896f0f4b514a454a312e0f24d82223d966234a105912e1464f8a508d26c28c5248f11a5097e11514a27cb99661cc4791114625cab95a0a15b41b4ae91512e518410a34dcc102cc46ada063256aba6e50826b1e0371660be51921285810508922b5490b31463041ecad444bb4651b)
(br 137
(br 136
(br 140
(k 10 24 0x1762866593704e9660b62ec230a132c1f4bf5b42641194331c9484d85f8b30fe1024d8cb2741f52918e09b514968a918a2b437c7d66435e56b2a18e2a865a622920ea1764e8a114332c5f8b5515830cb0df9964e94a09d31a5d8bf0d617e6585d98e26c31ca55b44f0b315b2b235ea493f13c51849ccb09ca9e8dada11b14a20c5993ac188d98e051a66b685b53513310c3784c936a284190231c948118119969b856c2326e9c85da860d62fc0ad6b2b60fc3380eeb7a865d8df025c9d50c2cd3732c2929b9312b64d4ac8a2a6628a4cd3918eb689eb28ae0bb13a26e114ad152294274a15944b9d213c3595b102252a396f24e7144cd1b0c733298aba292be9831d211b5756d2864fc29625d1b08731c46c9b0a356c5a54327e96856a4a18e18e18e4d89e14b31c231d210616626464cad152b68419d21bc278749451e45f8e614a17626c5089713c13cc720425a2b4b51d25f45f8834a56511b0a514331d590cb2b649c56d232864fc18a4a8ad1cc5751b51446c63a620812b52503a55d1f413ca50748b31845a83089e5a4ad4a5891a452c4b8c70999264d43f88112a25d1b13a328a18a382cc9317ea59434a42969495b2664d8b789b15d51c9c90217e2cc2756f1cc9f8a193927ebe824ca10a128c3c813d4b26c3789746c51c4e54307d52c204268a18a329256cd08ada8e18ab493a15a5b461d5b2ba9884185acb31461cc52c9b2745f8df4cc15e4ccb58bb0bb4d49d0e625c5f8ae06f14b20caf1472cc60cbb17e9ca8a2fe968a2825d456bca49872ba266af8419a92ce10212a2496aa584a97e948658658b35ac0c2bd93326c50cbb0bb18d5ad2d065ad651d4b16b2be5645ad4b5d426c9994b4e5375944dc4084b54b2721060491765090226415c75514514b50832babe95e146296574af15f4b4928518a59372bd455bc26c408aa04094224c4c95e3481312b4830d22a44085992626c4c95e2fd290b328a05f4a4998b3274262a29430514ccbe8a58b3a6250c5d89b4a42fa4ea722de5153f20c1764e94b2d65645484190228c4c89b28e9b83281c9022b25acbe96f16f4dc5753913715a28c598bb5945493a50852d2926e5b4bf1f40935144a8f24b41b898ade1bc9284e83c9369b89b8792044dc6525239828cb517e2ec2ec770b505747d1442e8b52744c9668db36059a963e93128616a16a4aa8a5b413624d2912a21c4b8348e61e4ad0a30971465aa362365e4b286d15a50b123d8598a304d935134be94534215ab2851d1b3145f41f55d1d428eae92d4a425c5742edbf152af93a236bb8ad8999455ec8d85b0aa5aa62948bf0d22a44c4b306f966a2856a6e1668d898902a587310e13a16a2a44c8fa5d86f8bb26e21c3988615e304a28508fe4d85253515f56ca3946ed8f631c1ac2bc4e88152c9b83e88d8ea5985990e0b6528b397d0ea24c7901955d2cca10579264b825a508970f20f643a9631cbb11b26a1ec15eaf85b2462849314c1423d8284c118a2ed1b0ae16c284c72524d8388ae82f2aea364a47d1ec5289d2fdaf06b06b14b514932b60932d460a3613a304bb03c95a4d85141268d876a588daee3821e42a4bf26c2cc0b93a0ea5d8a384b8bb26ea58aea62166bb854936c68aea4a3d85698e29413aa58b3aba0b65993a1663d8c106926c5085751426d7d0860a126c9184da9650ca38a593a56c8109d5bc52c6f82bc9b1ec37c2984d8f6b5a6e12e25a5f8b346c6344e8710a126cbb11b1764b4c70ad4944f09310604e8ea5981c8ba07a318438ce2a421c71182a585782e31c650a49471ec8d8b591b10c5d95b14a51b320bb2745485698a31c508973a42cc28c5d9321d42749515213a568a50ad3044dcaf0ad31c0f6a595b03d97d274bb9662f69b89b18231c8311b26e304970be93a5e45984e92a1cc608a51424b4bf5b49f)
(br 95
(k 9 19 0x11b01ab68a591b13c1c48d92623627cc109332c13e9d91b28c2c43156926e514236b48b483d89a4c54d0a41c85885d1e450810a4089e12a314448a91ec1757728a10a8d8b14b426296858a36b681e896931254664a54a41623a81e4452425149c9425a47f09da424b8484854b4272629463d8af94a1332949087b28a5a4204508a93146589e1a12844492118a30439434332518cb0a1162b293a4d865183054b060ba60a9a1525dc24c50c951742ccb10b15146512908dad24a42ea9a5146287a15207146c549235349b945047254791170f22cc314655b4304510a6a8631459afa09e30609eb28ae0e413c9f0ca0e25884f8278f22c25f57703c90a3a84f87a194194b15b49d0a914529ac894f2fa0f2534a29622cab484f8c993b1e4314548f62362cc164cb1365c5690c55f55f0224a366c6589309327cbb8ca868938989362942c8b2a1a2cc2ec4f8308f6176bb9522524482ca3d86510227c6907220c4b83492a4e4448453141664289714a26cb11650810792545732d2d1cc574514b68ae8f6c486513a026c4f515894ed1b27e49c434428a28b48b54347b13a988ae87b07f5f432a52af8a28ae8f6d693525a1b22861ed0d07b4a450c2cc1ed2d434a48d218b5754b0cb2757715f2da9b8a2a4610a1ec258a90508810e61e438a664d8b50b52ec57c31834952314a313b26a49c62863136a293e14228cbe9690e215221a27425c51952509961422a4629291ec13cb48a32da1ecbe8c514a0aa508a20494a44e96a07127c548a10931a4795947d)
(k 10 23 0x7b019aca3157d0cd8ea26cbb11b64c5180cc48457aca294cb07926c51ace05b0755bc1ed2126c428bd9061365d8651465883b8a92520b487910e2957b0ca1d9629d84c4a314a1f4628af0ea2ec3b93e29213ab485789c962524448cb1432724ecac8990578f64c59b24e568b68b695e2868d8550be1a45d9271b42cc8714aa284d8fa04e430a8a2649b1622a4ad0c62cc5d93e18a2622722f62dea2a624e85eccb49c4c53513131c275215b44081f56d16b09b1347493a13a62b1a0b126c548a503f8d22645482518a2789d24e3a449c812b56500b24d8bb4849f89ca36ac83189b24ecd85daca2a4595690a3a72236ac82c54349c2953f15927e53c8db7a684b4a8a16b2e25d5392be32cb29694cc09f4fd5f16551466d470b19591ecc1a721765893b4c50d2840cc628a910228c5282ca3d89924a5791b14a0383983f8c520c4943b8b795a37c748748b61fc909360f614f4949493f26e3a49b28c242314318a51124da36588b682895a0512b4548662fed683d8ad66c9299611b0fa2144a88126c46d352ec1ec1024d9762bc13613656857c9b2ee4dc7b0ecb382049b10d5149aa2e2ec76d3f06d1763b9620aa1fc9f0b115e5489f82c88910a4d89f0a21f44c8a915e62a760fa10d09b2ec31cad152bb89a1361025784d66c658790ca3d8bb07b1fc938a90bb4d45291216609b2bc3c8930ca2948909b2ec548c715a0fe1293e17617640826826cbb1529b89e0f22a50d03ca86094338931462ecbd89926a638e90bb1ed650568a9272868bb28a1650b44f8bb17b1662ec2a47b15c4e44909f46d370ca30846c408a28811ec518851324d98a0be1ec1fc832962ec036a1a4b8811ec5d8314972ba2eca303d88124e5b55906d15c4c95a21a7493628a3286298e07b25c4f87f1d228d1b06d0872b44296602490ab694a58942968628a90a356c3b8588750368ad2c43d0f21d2969361261624d93a14a2bc6b0aeb12274568cc93e2a45f4b14a415e2d60ad5954331c5883a93a18e0e4a31d24d85686d13a628a907d0b6b3628abd936286b58644609362d84da769b94214218a12e438af2c4498ca14231409b3146395a37c9f0ad0af27ca314329424c2d262936284c114514518e13e4ea965984d811a4e1c4bb07302309b31d6d18a0e61c8639d21664ec6509f28a15a749020ca3a5290a485698eb68790c1a8a1c9290b33a5890b6aca0e432a6e3480e25d8a15942ec9b14327c26cc505693e6082e96508527c7494629431a5d8a5312598ae29a0e23145687a18e968a10cc9462b4389270ad2842ccc506298e9687207150c2313f13625cbd85b2b62d2a59d209698e25ca598a49c318af194b120d2305993e2c46284a84fd771628685d93a3d8c70a30cb12d1ed7726e1464f8ca13a31c1ec3490d5dc595ad18a15ac482ecb327c4f05d8d91522cd650bb2c4c4b06166314548509629180babb8c54b49a81e45da6e2922e8a927cc486288912a364548cc97620c4982cc38a8a2542e8a91764fa9625a0931ec3c84f9775253509f1741442d0cc1752302489d52c4982754927c6c8ea0ba1b24dc9892d0ba2a47b306b28514a589f24e665291124084b4812625244b4989451790a94c55d46c1fc24ea5b2a514c88aea629489493148c25aac862a8a0b32964fa9225a3143aa629b8be8598394b50d1a47d09302cd654a4629591431a493a962521a4cb1463644481023e92757456b121451ac6393b1469189483d8d29b86596909528e4ec49a5228c59427d294dc5f4890948d628d231b2d68126278c7106348650890931a4418f613127494966252126a58c727c37ca31b2cd8919372c4af13705993e29a3490d13c968a3294b5)))
(br 148
(br 70
(k 9 21 0x12d11d432ce10e1cc4d966ed86b1ec348a503486b50c534c716a12d50c6596624e0f6518b561c5244b46928a8d849cad12e31c418bf13224c2cd1b1fc1aca6935304910b3093162a48b52762d65145253b13a27cb52e631c4da960c2658a48b515232c9703b94b11c4d8a596648c9d97e28a5f45dcc4a922fad685697d5cc54a1e4881c8614b32865249110e2ec32c932e648c2fd3b1942ccdd4945348d96508d96613b2b5434b42b4524bb0910b146cb327618f292498f692859859a3610f5252526421424d254e44ec358a510e0d65d8a4936608a482cc7314918d0f2422fc5d89b14a17e59d5f10e4dc2b45a8a54b4cb6bc2d4878a592312526c52ace2fc3124d5252cc9b8dd09d5e498a561f41471dc499660f65d8a794906b62cbc85995105995abea866582a250ccb2cc638bb2640f626c2cccb544b395d17617ca30a88a2a866598216695848862c912ba53cd78d61645ad73256122065152d783f85f2449599613532c7706926c32c932cc166bb8568c10ad63c9359d2512b2d229213665aba2ba878a4a6a166969250cb17d30a5a417456b26968b4a1e1b45dd750cb62c674be98d4941d161456a9649d4510f4c4910598b62d6176568d20c61fccb1b20bb5142cd2517d292ae92d24c32c0d21996b26d930cb28e312a4a1ed7a368c8588b31434dc5ac0bb194cb4b44b44f2ea052aa249d2d4e460b5e53435e9b96a4941946bcb28f64b4bf0851969584c9ba1512b20e69893b26e6592d2a687a1a04ed5124e5692514d2c5231311822a258a1e15a49919021cad31c3d89312e26c48a5a0a89654b4928a8ae243c4b5192444ac4db2a04da46a4a6213a5296614a43c9689b32ce9)
(k 10 23 0x4c81458907617427696851232b29252bc22a4945ad1921a578d216b0d25794a0d210a22ab2a5626e5494612d0e57732ca982b48c9466387490e24a5880f62a6a19660e24095a0811f49b04da865189598e15e608608af294166969d214b2bc4d8b99022d29d82bc42a964f84b49b09b10a264969462ccc709b08a95e534ad2722965988c9d2b285989b1022945711954c28c50d2510a194569311d249c318338a32ccb109b0e927ca99690a493e8c9829185eca59d2464296a489b4942929297b57c2c459a6a8789193b2ee10a0d2232b288127656a860ca588af9432caba9610514e445492a9a11950d2d069304bb20c0570e61941c4931a4ad1020712653910a06543c50d3724c695a454cbb8ca49cad10f1440f49b10f27443c810c98871434dcad03595a54d5d0af275190af1f42b455119194429325dc448911362552d32c4dc5ad0f10e5189f0710b493a2724b4af1f49b9592be4941f51928c9085189f15ea288c88348c2bc692644d8749211461b4950870872761ec4292d26e28c550ee0da514348a31f44649b2b4bb06b0510ad0f63285682886543c990650ad26492a32232499961964d9520932b4144052b2a6a49c4d88aaee0732b51932c43ca913e52843c9ea6a4343f8cda8607d43c43d0d5a421abeabe0a515c568810f62924fa322d2276a991911926a878be95a3288a89ea323648785a4692b54b1492fa4ec4953d0692b52330426e4d89b88a88b936a193928c2b54b25614a485232362569290f15128626c529d210646c21ca321e2ec652c4970609362560e2a982153115c968968f619446426c1cafa4b432885244a301e9364b48c93e0cb50c4f896a322a45c491949232928a6969286304b293d4c41464883290a5989d92d16626d0d11b25a0492fa6251928c328cb1f46907d0a313e4e8851122cc4a8a914413a5989727220c4d96225a0a193a8c89894325ccb0cb4e43e815ca99968a88316622a13b0b28a93115c34891a5605932c32c96a868c88c93e5183f89690a8685f4511314649d89f10d5ccc1294bf13d09d0b2b1a2b44925a5454309346c43846427a8c88a6588311928ca514d2862a50d0af49416c1ecaf1225243b852925152498b31251749f0124b32b496856815a598c6a8624835a1eb599625a908c701f4ad50c50d75434127434cb304484498bb196a684653d0fa5749694d46c48ca583884993b2a42451913e56854a7a232ae86d0658489662e87f0de4c4368a921c868a695d21a1683fafa928d22365896a15e50c2862c4ad23614a42b1207f2bc1329d9362fc5891b1ec1ecb32ee594dd))
(br 139
(k 9 18 0x28a147284a293a26d3b0a12bd594e49f94d08d28a5bd514942ed652a62b24e4b48508914d415a15a5d98e2bc2bc7326451427263a6a3a831d3b2ca5bcb1039acaa989c89909b2b49d48427648d51054a9a09931c468a88e637c54545565250b154c2c5651394d4564a28234988e626cb10bc8e631c991794d5214b42b44b4a317e50c4ecc119652863827691ab218a96a725c44e56514a12515e5952317e4b5351b2a5826c9296509b2c45fa72294a6856a626e8d692514532c19650b121742624e8ea27c2b46589d2bc9686385dc6fab29685195e5cc5645695132c2349d26411a6594a14b51496aa609d50c1322b5390732346354305793226c3b83f94223451c285452625bccb05ad454e42ed4328c9d4d452d5313917e2f208a235432720d62fc5089d15ebe84b9451462bc571315bccb2943062bc2d92d1269a98e15e6faca8c89c8a50588a512e5cc659451429c9515645a832d2d2fc295691395350d)
(k 10 28 0x4348a80af26d5f3749c89d93951ca4a4a49c9b8bf25a2761ba2bcb113e234a38b493721e46c5a8bf24e4c50d2924f41ba50a1e284378651062345989728e1baaf8c71462ecb113e2d45f94b2329282ed511665e46289d96296827d4725a24a4b53b0b125a32c5695115e2fc5a8c524e4c4a3a1a2349e902485590af17e1ba1028a8b517e43d53232166968a999612d232304628b495a7498924a25a9d856b024682348c8bb1593152d24a25c3a93e0a12862cca293613698962262bb9494d41371961a44d52d4649c9313a44b4b12420e92329b89328e23228c4c89b17663831ce91cc4e94521a5648d13145440aca232256ac91b24e4cc9893b059aca9093d1194d4969152944c44b857a4a0934d4b529624a5f9211965248a890a5aa68ae8a995a2921793713a1462b5211454e46e82b69c9425ac498af2a65cca48c15b413d3d0b31766f8e90c493b23414230259877234c705d89b31c9d89d126cd8524a58bb152c499b2a243c69494544314544b331ca98e924296804189b2b56909b5f42444d8f28a9590c74b4a28dd11a4c9310831b150c1432d6638a197624c5ad53189514ad2342a6398c730431c514b68498730ca4b4305496c4525bf06b5ac31c9123416752495939235530912745794613e1764c8ea1326fa4215a7484b427c99152a893b15e09f31d4909faa2348e94954d0ad125534a99312ca09f26292a5a13e8c8929d23028a90227624226c4c4b495a4e54d2e246450c54851a322144c8488b5932214bf8a32cc4854d59427656521304204e92941462987728a21459828c74b021a4b694907493abe8272b790f2964e9495644c54d09d959284c497d1710adab2afa9217637caf29aa2816c3b89513e9d8b30bb18a439510b318a544a11392bcc74941464b85255914d3a428a1595b53b28c59851976176a18af31d2514a54d2d12d1d2b281322ec274a309931d6d0f216662aca0ad18a5182ecad26498a9a04da7618ea496b15ea693950c27639859a6e6fa4229209b09b2ec6915e1363c85d90a2a4bea8628636231cb4ada2944a9874e415418eb692d16d5256504d8af50c9ca9a4c8a4a4a0f25a46e8a12fa90a2a5884e8294ad06382493951433891242508ae24c15ca346416656a624b452c1422b939292a1a2a2a26f8228a53a42ec6f8578a112d1149c9490a31764e414c6088a8a94b1394ac991390571ac9594a0a6a728a95925a4c4810b2a7207d4e41329c95a1d45289128428caf16b1494e4c146422a5fd390bb37ca1866a992505b13b2744b5450b31dc578a10419364ed370a30831cc464ad1d25283c8519066386085d9be3a41cd150df28a2745b1361be5ac4da6e4942ec4c8e931c750568bb464244a31824ec9694d0bb37c2bd251d24093e24a2cc6093123213aa18a19392ec0a528d431432a2568608a315a9c8c494b13a928df09098e74a76122a982ccad13928c428df1d2b28608158831d29d860aa62323a56524c2fa928c124e4dca983ea724c4a68e952450c9c9491d29691a1be15a4d8578a107325a90895a4a15b4ac5790a5189293129a24aac92d0a34544949b1be2d85982749b2b43384956d2fe2daa68650af50c96820a2a519061b12f2a299d15e4c44c457a4a1548a8df2ecb14d523))))
(br 147
(k 10 26 0x9b82b65292d266a189110e4dc4590628691852a36119244bf25614f2dc304624a094224a31e8c8214608c62449a917284b707508ca225b8ad9822b44f8f229e4348d141374504a495b2322224649f1ba1029281a51143428a98919234bf46c12e9192513a284549d21e51122e4848a8bf1433744b45f8dd24a24a8b915242988889232923755b111434b1123232b38305110bd8a92928889197e588319232764948aa824d446a6e017367cc6a4aa0a36508a526a434a493b29a594909154ac999362bc28a21a9d891a6e578b50be2863e8a1b7669c3389b9be4bc4382468c92d14254ca594321a4553723ca791b03a52d0a0a86595194444688ca2e0e90a114d50c588371d2505450b64851148c4a51512d286868a192359c1654652329a0c6a465351110650d4124a2868692110d4ec48d1526a23494a6e12e45c0d2889152964fcad8832ca45d1911b50d4f1ba4d88b860d25286a297b026cb145c8c9374345a93522a4852b022e92a8a4845cc2e81c54548c1f4c10b688888888a4a4288a891a2221a95af64d97e5d88d8a10bb16a1428d8bf4344a45894129248cdd1d211b3748ca4a10a1a45092d2521264b45d8979428691a4d49084ccc1a6204f46c2828d88f2869894a1c40868924294a2a41d49d1765089b8a08a151494a464947488d89283c86946c9b89f18a2b44c83f94a4d827479434274569371521fc458a52842649b8a509b16e5085f1f413d290a91320d2528e68c89b83990d464870459423284dc2624e8d9252435192949684e94221a5f88c9764181164385b4cc5d9430a590e9189f0bb24aa091b2d44bc286a596a504aa8a29422629b92d176071282a18df25e91837d331368695e8884dc3757346c9e891a864345d94b24a20c9085283ca360f2979254651506ea4a294a394b2624b4909192ca5349a91517e959660b2a1a46c909152965288a92108da325288d2a6a08b529a4ec5f93702b24bd552d411621cb519454d3711a1b24cd9922a868912965042344544344f294329411225f89b867cbda2a6344089b2b24f4114bc92e106869370af2825aa861224bd4b0a52fc098a1a5d44d8724bca598d664489412351905aa6e1365fa421194551b1d2949351311730b6a82ac89926a9292912916a2669ca1a06fa82455732a64c48688691a2b2504a694a4a52d05489922aa094526654c94a961022a64b8991332d64d88689d2a64a4328a9a82ac89e89d15a50415a9794f26606615a5b95150d2912b5bc9115109e1064bd6514f5ac50d5904a53d5944b57713a5bca988d12911a204ad2442ca515335b450c1c493106958a996f4e450d412951945c20c5b457d0d0b68728c85f89e3a48a8d24dc968999552be4b4126b6a320d223ca193752c8aaca25a0ea4e8950a129646c25d6311950cbb0a12642fca9081305410a10812624b8a58a162c4649d02752f053469514652cad7898919504b50a15bc08b4c40b46529ed785db3225c969152769484e8973a44644b53b0ad14220c5aa66868b59412769b90e0952ec548ad26e4b41143490e15c10e568a925c2fc7d1cc25c286418d25b49b92f2c657c26e50a664ec5b49b92f52c8a8264971792849b8b34b4266a28a1a6e262b0a820651a41a48928236459422c654a49b8418172d635e9994b26e1742858d464b52bc4342cc6ca3200d28ca1a50a8a36490b3215246541069282484bf0274831428c93b14f46c4b5431452f648499a1a282152349192fd6d12d29a2a42764cca18cea9621a9694102f93a435196bc4f26a5a8464a5827a8658c4cca1ada366afaca4ed3722a3a4a5444cb)
(br 152
(br 82
(k 10 27 0x9b9191361d29185f85150f4649d85faaa2845a94114323c9789488b15259ca196f18e9184fa6e4b40834dd2311e1bc358b529e13708b26c338730d609b48d3b20c99a8609f25291891aca13e4e97e51a222320106ada224d8bf2a6518af25262d2345c21e48d1922e95850c50d171d24e428cbf2564649ba469090d22a13610a56c4a52b43c12d5b4444bfab64ac9b1264b84b90f4dc2c43122153b25c4f8609371bc498c71dc1d49691926624c2f92323c0b193356c56c60a462251122a4849d93515b0d24cc4493945c4986085695b04d22a60a22bf8aca564d89182c5112b4a09354dc4a9420a32464ad5b0a32222f88ca6e484b509b25a28490953054ae656c9a94f0a35fc4b5190ee08528c28c931fc5b84455b29e2e656d4137e222c484851722213aa0890a5abf8b126c5f16325413e1cc5183a915505110ee9b97e3751b0518ad43c4795f2aa52c9b895a5205ba6626c95a524e51904985b9425345a9294bc535212a62fd1b12123650ca6929272918b29194d4214909d20ea284a685082e13326c498a126a12c3592f02145087d28224c4f97eaf97725e8d8be15a15256c5b8be9182842fd5b25e1429b8be8c88b09d0a91fc518b70c72843e88b0ec31c4b4a0a3622c5689a2664b49182f89b46c22ca143c11ead94b1290d23197f13708923ca92d42bc1cc16c9d4644cc7f10d2c24a4b712f0bfa522748693725ed885f22c9a9068883482f9522362152f042a369488312943d150a1374b30868a92b2878b794111550c4349726e54c8d887a968c8565431752b252c50d654644348d28446c09e24a1a52cb51d221e1528a91b1369d8a0a9a08f08316a54c9d0e62a68d88115a234a2a322253503485720c52d2f14b57437a2a8c9412be25c3e88ca6e3a4c693d29a2a246425e8c8af4ac5a455d194cc9da1a15a4bcc693d29a4ec998e926eaa80aeaba2a26652c4ac74aba2b51911943422ab0a822e615ea58a92c64ed2f43c0ba33a23226e6090f2a42cd8910f0ac67485434464ad29aab8868722baa089115d3a4c691a0ad1142b4598b654cbc91513a5340aea997e8d855d0f19543455d8d0a9584a68052869024f42685d0971a43e89126a6089ea365aa5223250c21450d5928e22439a1e4542353531a4f4a6a424b41431a56925a4e44e896ab22d425eb09812b245434aa19825d54110f286b894d12d2862249c94d484152878934d4564b695126a2a49caaa21a2f68794d16a4d4aaa5202749a9522e9452eaa184ea565b49683992f2b455d331472de51539465171432ce4dc2ca4dc87a862de4dd190894d5711550834649b85ba1e22e5f886b12c58b290e12d15c348ad28408c45c6c97950c2968c88b97e17e12a968460ae1a4a109dad2464ac94b43d7708b91b14b43d7726ecd88d93314246486b12b684ed2d13306943d5f12d08a10e5689d46443d3515f26a58cc18c593926626eaf8732ee28a8b822a1e58d43041a869faca2ca0bf4cc43d1750c9d8a19654d415d996b450c9f85b91b21e4ec46d5f5dd9b133057136464d69992744650d6242a44cd1926e0d25950f0a92ca5fada2782b89ba8652c5ec9b8d28a88c85a8a128aae83e89d43c43dad15d16943c5b8a10b34658326e09d4dc8cada106284ad054a1e8a90d4bc534e90b710d09b12edf89513a2d24083e03184b936349355a48a92d284284d2a320924385491936541444cb)
(br 87
(k 9 21 0x8a88a08ca2a5549295a2d44655d21e48c6e89d08b9024949b94b16a4541bcb1840a6648d0f1ba2e85a90f0dd2a48b848c9b2048a88a948ae90d2462148a82dc5da324bc46543040ac64cd0f2924dc918dd4a4b0921272b28608a5a5e3a8374b32424648b84952948c3a88c929129434909762ca1252d4aa8348a890d13343cad1828ca522323a996ac8434408dd4a54d11508ba862328a840a9654c94996196454b3276040a324a51721e91a6a04b50d1ba5b97637c9b90f087a864ac948b521a454a793728cb1016cb302751915f2f69b9524644654b28421c65086a322e8a58a1112274498af8fe37cb52cc7b0b322c0823a9360ad8b51ec4d89f2cc879469986f27606913708b3145b8a1a7628256c6393726c8314343ca32961ac3b8b51262521d46384da6e2d4b348c4b80924355725a20d371260fa13720c4d9021cc0664189b27450c971574a52313753c464b32ec4dc4dc25cad0974a41bd2d43c25d190ad4342d8464ad0812542547320c106408750972964cd3710e106174998810ae0ba0a6288f62662da324e82747b04e80dc9d25a3d86915aa1a6e14b2054507d1021434641eca90fe28c9d4bc4dd0d10f45c60c4650d028aca9b83d9029989984925a266878a326a9d94211228412a9489d13ca094509d1d463413d291a42322749488950c2753307f4ec5190228626e9993b25a868a586907f2245b8d960cb532d11)
(br 77
(k 10 23 0x5544342252d56448d392f25247495f2964dc6e845c25a28cc694908dad22146595926e8791a3484949445cb793723643d190813a41614ac9d8c529a0f25a51b2668b8b34342dc60a2a2a5410918dd26e8d8a929232c0a946ca489f1663a84e8ad0ba91a4a4ac74830255d452de8ba3214346c9b82ec89494a58b30c4a365a4a08b48891422362ae87ab29088baca9192b02ed2317913aa1a2e8c9491d24689d854a36464518b32568aa6a12b4345980bb2750d15226e349552fc1a49588d12b5bcae937464a599612691891a365242fc0573046913a574214ab966468929024ac9b82365a4ad4948c85f92b28c494a932c9d816355d2b16e6593324a86a1e09732c878bf04b82b97e409762cd150215251a41665f90d2a4409ba94891899a1a24a878a6a4203ca5a8d90d11b11b4ec9992b0b72ed1716c1254b45b5244a51512d10f1bc418750f24ec90846d2d1768b91508da92564b292b22e0b68a9ba25a868d211a2864b8832ce4a41069197653c9b84696627648cdd1dc50c418a18ac88ba428d8bf26e919330ad4b49584b88b266878b18f614346d1510f22a5985683d12e4e48a93728c236ac9412728694258843c8317e4a42742fc34834a1e0ea5089f48c48c8796213a9f9661bc2868796125c8b85ec4a4bf042aae2c5370bf62c0d25fa829185fa1e4fc5151729e0b110216245cb395a314214bf16e9193f2c250c86ab621e1745f87b2cca3058aba4a428c5495d13e31d2329603d93a588850851d5652753725a4343e84e8ea22c638b71460fe429421428c94d0aea1e2e85882a50d13a23c588ea27c464a098a10a9684f8fa5f9662464e46f94b13e41a6615b43cb78a11414dc6390d25a45c2fd3312e9d825a5f9374ec4f8b32e658c4dd4304a9371829d85ba5aa094b2322d24dc1a41491d460a822de348b160c4dd691696645a45fa522c64a4b355c96824c4e8478d22321425195a4b5650ab8a30924188cb4257c2d29a0fa274755140a14dc6913e5044e87531d232ec0a10ea1ed37282a195525a139594ac95d2aa5bcaf947041a86bd93f0d28c89b9392ba26e96ab658c1261eca11822546f813ac497e548ad16e9985f93727e09d1ed1952c4dc971610575332745050d0d25f98b2de4a44b820c7b4dd3b026620c9d1e46087f08a2844b84cca18f60f2348a32044ec9b87b1bcad2821d4133274969292a44cca32fc2b4b743ccb07b0b31d41d4b70b327c1d48b09994b56c4a9350998f25754309511c5741624e85d1e46fcad524152304568f2b685b87532c2cc589414dc1e49682ccad13aae85b9962da1e03193a5889ba3224c548624a085655d22e4349696229e2b85498ad683da6e1680f61e543275490a90696b4a48568fa2c43149d09d0c22145487d4d44509d1412ec6282baa08bb232869522c42ec8f07b1345b87d1d41a41a5ad0ea2dccb28458c2042462684a8d2314b709196e3147556ca182b50f524304548c54dc14f1349d1461541347514950c2243a8a931443c2902d29a1fc952c41a443ca332c97032d0d1a44cc27456d6d0e9514751822540664eaba21a34886af213aa684aa5a1668a8408b4942304a685195262a820451f45bcb9a1a0d26093e276286a695d12a072968cb13a2e83a49d21a4dc9684b4693143149a90d2841ec952c4bf46d11)
(k 8 18 0x26623d0d12b12b4a49c8ad2343a9352cca593b22e48c0afaaeb8854a922d52913a4d43aa4a26a509664ad1b14145414145ccb054a9a594bf26e4ac8791908d09d15748c234cb26e8c84691946c4cc5188da4a27491a1e3a41248da2a948658ea08789590f454ad20c149412362d42528d82ea324ac7496510f48c9691a5349096623243c5184ea2e4a40bf45c2828b9964688f11624d1b08b9464ac94a461ba10f2528d8cb2344bd1912f454b34d49102fc87a36929370d6518ad0a34ac3b88316a2525344689695a2325bc4292d1735351732c9110e12d45c5689d1be3a48ca462ec810bd84783d93a2351b2cc3982928d8a14948691756ca593b25658911))))
(br 87
(k 10 23 0x928624a0859a721fc9915a2dd2b1064d4528b122e45413686865a824549a93714b09b9968880c65986390688a668c806920ca132d1708b8a5052cbb45cb58c72a64b490a824dc465352852b0cb08c89d4aca126e3788889583593d16654ccb1a44acbb14b25640a52031d2f465332521ac26e6644cc4652f194a0a2254ccb2561431bc46432d2520ca98931468b830a422568696a05a9964b52512626ca991504e95345c20d2f13624d1908aa5611750d192ec1968aa6e0b12525d89b26e8688b9370d622cb092917624c86a224ba9e09ea2a56c9b92b29a564b32ca4d4528b148c32c32c1dd2350c5993726622e2529194316229699a1e48415a2462ec9d21e16613687a66a1843c9ba866581a44c9362b41669190f1c46cada0b32664da5a10f26e659331fc4a43a8b10a148c32c99146364b71333151100f603d1eca314b1a42893a2b41ec61146508df2cc14a14a3496628cb54cc378a186fa6e142146419372cc286a588b12631c9f48d1112e1462650f14345c13a2949a83350c3a8a193222e27250c52942998a59332522950f0a18a1a7a9484cd2943c908d216d2854126e045c9d50d4b02753550c9492d43c50d370a11324dcb28570d20f620c3496699850a82889960a19374444c8b348c9495326a0831dc50c41935282658a1a9e59d172ed190cd95f2ee4648b90f0d94bd4329e02651150c9c95124265ac603da6e53d1156c45d5328e5345894102868c9962324e4509668894d2aa4dc928b121e4b48b8df4cd0d10f14121e978b125a4d45d86588c9062c44d92d26a13a4344d4bb50ca68a1a5216250d252c62969984b92628d17087a4a5989491748c29a2ed2f4852b0869666ea8a04d44ba4a14241a6e1368b84dc399154952d1430831172dca12522529b84c8e22a50d2ec5a90f1461370a1256979294940834552943c444949532665a82745aa4a16aa5892a5a24a9e90f2a68b8368528b718f13250c548a545ca11374a4294418aaab2484a09430834bc2a48b9428784c8508ea184bc9294442221029496e5443f96a8699608a96245c40937115284a08589150a198944425234a2a2ce8b93520c4549f041a8626c6b494494b528c4b87705b91120cb79451374842de92a2e22a2b6888b7242509762ae87a463753b)
(k 10 29 0x1494a4a093514224a292a19622824a53d13931c5485897e4d8605432e62fd1546c0a91431225149a8a92645152946cac8ad862448834932c09a927a17e9a99528a28a6552946c4a55927e129624878a1ab24d52b5241dc5648554410aa48126d4a524d51b4cd25050b029c93701a5250f6282a19372640d29289ca365896507d4a51504c9651412849ca56252ab915434b30918a18a2a1e27a32d291114cca792b3a44a4bb18e4dc5a4aa8a69391821494a4588588b62fc3c8a128d2325a8a8a282823484e860a6e8a8459629189708b22a5f93f28c9a8b38275452524fcb38c726e9189b89ba224fd412ee27c50c9ba5a2ce2229b8a327e4d4445292fcbb12d4cc26e5092912e222a09960a32b44e93925a31c9b8a14ac19b4dc284bb18e88a42235250949371712524095929a2649a88d49488a3624628617e0c550c4ca828d84449c97e1632fc2044e976a094620c50c9c8990a9286555410b26584e84e81bc9d0752049ea824b450c9a8bf484bb065d432e61329e8a9504a592d26a8d94213a17d4e49a9592ed2b0ac96216d2869c8bf0d22a450c9912d0c55155b16f59d411432569a8518a2a8631c5489f4452349487a2e21e504928a91821025f82852b17e2a4b11414cc0bf20cacb461c44dc2ae27e5195a879410a316f43cc113a15a25ca90a911a5f99694850c658c14dc4dcbf1521d44c8791425d8508bf46ca682a29691a2725886bcad8b1a4a5d8a90929761e4548732fc19616ca32e6968969592562a4970b74cc0bf5b57314d09a2dd430e21822a4cb46d4117323687a2e14333627d37312584b99552ba4e4af8968a918a304c695d27248541141060a825c4b095528a45cae9a350c9682f93753c116a19968d82821469ba861cc38a361622248312d2e68b92e282998b9814327cc7a3632cb3abeb688d8cb5f45151709f5549482fa5a1764184e94118a50caaa4a07346ca285499628d372fd114341414954f0b118e4a5431434e450d153749b4ec8c82864b4bf2820b54cc418972422aa2d41996116115d0f1392340c12e225a5243d411421422fd1b0274b4cb05f8a08bf32c96a3650ca8896832cbf5b5330e216d4e4830c14ac5450f45c28416a94ae261c4a4c10a34ac468219811fd3712d12d544575332424e49bab614312943c43c8d08d0b525ca90b74b49c8a126e65a5e8682525045089d43cb494b15a2f24ad2d32c50c979410868a932cc11624d488a6e14146c4a52b26e4d48897e8a812a8aa5231c87a46099a522844dd2b13e57c5b51b26a5a4a597e4bc27a2dc549514345445ba524450f0484bf4dc8d90f2964d48d11126e919d204e8b6a6e1b42fd3921e45c9f92d444a988da8609d45c8782851726e11e95b024088a09e8895d27a4b49ba860da19aca286ac895a8e25a5648d047a563489ab1229656490aa62724d4a393746c2fa95911504cb14b02749b1165986d14209d5745099616d2865988f1362fc568cb52d1105a89f5dc4d8ada6a2356b14b304444608c706d13a5988d2a62fd3903e8d90da59a820da958aea3699a324ec32d2f02de958a18c28b8732ba4e4cb26e4842dc1a45b88d32c50c970a14e451a5e12d26e4f49592e08913288850a322353904b46916222511142c085b8610b74e52f46c5042324d8bf14620c4e45b9962d497a224b49588ca2e9984d95925e12e222569171822fc444b52f2658894ed0d05ac46d5532c3e97908d23cb394f18e2565f84190f0e25985a89d50c32cc109708795332c9992b52c52c9b45c2360d26589f13d114644ed214a413613a5f8b704ea225984da2e31d1927a4d49090f25a9184cd190b70732fca585f8ad464aea2214d2fd2b0bf23232c9b92e4bc5644dd1146c4444e91b25e2229b93d13b43465888a4216632d2943ce95144acae8a128a4e4879370ee132ab893374a5))))))
(br 91
(br 136
(br 102
(br 101
(k 9 21 0x1ec59a8a124654831451b423e9498e28a13f1952908688e4a5470f63a94722e61c56d412a657dc913507f4a4290790e426c4a9291345144a89fa52494528af96d18e54da1185330515311d4948948a28ea59a3610624ab1a861524c426626c8daee4185148d1335b452d0d2363a83909a0d256894932c68ae8ae9292348699515d20d7914b1791b49491b04689910e2547505b4a44a5435146347f25c52c49c54c9f9294cc4a51b08d252528974644a53b0a7af2a185a4512deb281c8a908d15211a232a98814ccb28c211a3783f92e98849c8d3a45152522a9682cc4ba5245452c296c1846af241841a3617f5a43c98b29e2e2ad828a360e646ac60c7234b309b0a711e3c8511062ca5e49514a5245480e48d08d1ed294cd310a097917923423492b1a3c8a50d22a41e51550c4c84a463a765ec31863a665942355f046abe59a3e0970d29f8a294a1b4598a93a412e22e478e631641845c4c8988daa281fc8d4a53314b47c1d4948a912e2b4b30a950c2642652926a505794650f02343985725d0f0970ea2d82992a22c45c7910f08315c1ec8d26c4985294e0732344a87d0f21b84d86114e24c4902292e49c8a87b0d220457d431fc14a15c9b0750c2478529190b64947b13f24c5387d12a11e29c2b8690fa204790731fd3315324e07494d1cca49190caa988ca529984789225287847c8f1c45ec5348aa628d90d2a4bf)
(k 10 24 0x1d42528c8950c50731d4a691756c8d08f2324b83c94e0c6a7852a1a8d81792323c93956ca19291324351b24a9693608c88bab68d88d88ca9e3782c44a82551b2053111b23c3a52329e31c7926c26d2543c2322324f8af27e4ec9b018d1b2529891927e31ca9a1e09893e8d8af48c04e27d1b12e4fc9d94b25a29ca0ace49447843d1b11b0a54645157f0e94ec9f43d2d46c3f8af2fe53d7b08d93e1fd6711e24626cc72a62529f89d84da4693862a4a4bc09f46c9b4cc46d0d50c83059d192764d88da4625c930234478c50be4d55b1cc12643c43cc129a8d88c8f206d43d2322a2ce45c8c92e4da3e0125232868d83991a236099360941cc51d1b24615238a1e54c29426ad212948c11443c4293648d3129e21e8c90d24a49c8301cd1b26c13e8d8632a6418690f62d8ad8fe11e182182468950e24fc304a091929423479057d4d46c9291f2fa4a52326c1eca708f2a53308d88d86e4649296928a468490852542d8a70fe25c932fc13e91836836a3214146ca522a23248c5792e4d891a3e29c5f92f11b2461ec5fa6624c8b0a517e23445860d25058a1e4943486150f17eaca8a5f443c26c268a752c96a521295dc87a9214a4b4c709f30a26c21ca502f94a24c5696731c52d712fa09891aa589293694a3229643c56d1947c0b622c4997e1ec2fd4103d97ec589b08356c2fd2d4353302fc5c4d3a322b22dab62f656d7f15953c69d490bf435331332b693809a9997e4fc97a9606b2fc9f85f8b68f88ca1ea9828a5f818d2543c2fd1f062ab64bca397d3165c51916516217e3aa1a14a29657c9693694a66a185492725c23e312588588751945ec7d04fa726289c98203cad292949272568a5514548588a69690a397b5a5451e45286d5471624b462a7225aac89988f25e57ca94c474810e4fc27ca5abe26c8d32a0c256a8a8c8ad8ad8971362f8a91af0af98aad963464514832da3a57d0b485fa4a5f4968e923e2357b07372c50dbb02f62b8731842c84d2d22b5250b61824b9362e647dab0bf28e08d2fd2525a24a8c898ace0da22ce952d29030965252314879360611a4ad045906234b1119294c748c17e17156c87a622924c42110f6355f1455dca392f1450bf0bf1e53132aa089884c52926a87a962f617b67d4d25e51523029d595349c9710a2968b882fc54ada29cadabe18d0d008d56c5117e59ca7949684610628a21730290fc628c218a5382f92e07e1c89b234318a957c11ada818a29d451855748d0c52155f1823a854b2a2620ab92d23465292dc8671362ae6093528a9482da289292341ec750610adab23a9792fca503724f8a20b4a788b1845488f14a28a4b8a4a1e1c43c95a8ca3659816d3b2360348995051f09b2829888f9d229a4a45145154d08f31c23d294945144789927e27c9b1691c42884d88f1bc4ed1f1d2a1a4608f48c7490d23e3c81b416d2912704a94316c3886f27e4da8a54c136928472766386392929202da825bc3592926c431260e25047309b11c0952654123d1f1069188f896ab68d91a29c46d4f0918918ea8f82d8ab8ab847a8291a3e46811a1c457a8a5752311f5e5431431450f65b52320c2654f06d11f11e48ca185b514970adaa64bca7464bb))
(br 87
(k 9 18 0x1f51f11f1b54525215c90a4604949b514b0ab654c8321a24a12d51420ca096f252988bf89b15323d1948c4850d12347c48c6f50c23ea092529623e17c5f54c5694347c9290214345c8f04096356c4791f2424da4623ea78c7a1a509762d48793303ea620871594c4754348a81482046d14b1ec1eca51a426286a82292143435291246c96a0b2a625089515250c4ca5a2d20d22629496a0c296896a2a9284953b21a27654c2851f2c6a084352910d1b29686c8e6284a08484b547d4311f14d4341d48fb0614d47d531b2a5850d2d1b22d42b5290a14353125c51420c971254549983694a1155a4575330d2b061023aa964ec1a4a0af22965c49493b266b1a622624ed2d43c12d15aa7893ada52827a1a14b54c14a5655b4cca196307b2d24a4ad5140b5184a50a295a15a5153359450c6c91e4a49a8750a107b4cca1a1a98815abc90d1271c4b1a864ba326584642a69886b13b4a44c50f16a4645754550c2f8368514948d63147d29a8fa4653ca3)
(br 82
(k 10 23 0x4a44d0630b5534cb0da0c732c1cd29152468282ae94d24e6591629a43ca30a2929234a6a461452524694d15b2fcb30b309932c509272b432c279412de46c21499ada0cb2d52d15d11e282a98afa362ccd90968a72c6948468830810874a4b50b51b43985a5652526382654b10e4a4a192e658b194615d28d2304685cd6d184c714e252418458fe2ca518b297e598458cb1663a821c8f06a1f457d4307d2ccd95151905f93349c0a9094a78754cc5fa3215949cb293916d09729622c63a8a50c7504b8b224e349624a49b0a72722653b1270251590971346b11931c4c8a959463d3b0b517e46425d2711922c638a91d424e2663589a265790388872d44692124e5652912f093a525a94e65857d3b15b4b48c9468688c8574b556cb681360e68fab6919a32da2525f84d98e434a329616a234a708fa4629c5fa76053c8791513e2fc8328c508ad14d2554336a22c29a4aa3e23c45c5e4184b12d28b8d20b42493956c53d3b08d2541151902fa1a3a856a5210611aad87522ab1830858a72a68d926c1821b24693621a364b51161b2a694e0b7a721a44790f29a0d25f82d89f05f23c5f90f092ad83aa323649b02d8bf20cac93911505f2c49b1152a4879191b251ada8d84795325e1295fc47a46584868a282f98e2fe948b6a3210614622d2356c538948b109a8691a31e31ea691f25e03f2c41a5790a26d4bdabe4a40b123448c9f57c3f88f15f4644654f1194bc8346c46c53c9a93f28a52ca1847b064bc948ad94348c8318e8789c8c728a2368c88c8fe1a4a1087a365849494521a1fc2be54d1b0e649ca28a98feb681cc8525230a41a662525197e5982b6c68a1aca282594878d2b498122a2ca3081852d17ebc80f646a1e948a2a722ca2863093926609e0da10c975a429654c8d92e39a322322489483129a2d225c418418ae348368c24b425213c29d274343087d0814b4492d41348a88b0a10f6309290a115c0d2309292724b418429234284868ea2521a41b4612d4c704cd6523612a9491a2523e82358b434434752a406d2d45747d23c3988b8de342979b265a620e643c2d25547314348c5f8b55145143a8ad34249cbc8d94640831cc8b21e2fc518970bf53453c9d96a2ba2b4814a45541f50f15a4a56108d2525842054507a2329386d1235341d4458fa47845cbf434e9)
(br 77
(k 10 24 0x3049988f09996623652c998f2254434b52865242d4cb22a5f8304286278b12d50d55432c8d94214e2be5f8cb47c64cb992511f50c99a8214f18c438992521b225ccb1665348aa5a28a4fc408a2a52504478508234974a4234c10b326456c598ea8d85f94b0b33044355b33699860976047a829f88b0c665865a2e8c81022f8a191e2fd450af91a5b4b385faba8d85f8b3167286c189f33294a4611e06d50d2d28257c1d4a1143464918bd96674831cbb0a283e81c976ae8ad48ca6a924cc8a8282348c122a624a2a928d8124b517e524a713f1292d450c9722a65843c22c8ba46a28b556c0812fc1cd1f0ae8b12ce564a32869496d48c56850c8f8a10a12049689711f4a44fc575145a94f2ec12d2ec4f87b15a40ac22824b4409961962528f84a45da3e9184f13e63a4a16d0af9412fcc12ee8d8a699656c50c938304a746ca095b08306d24ca19962ce32d292d41829084f9292d4bb0cb27e13e45cbb23696a1a06928a9f873087a8a36836a5274a7646c9d9332462cca08bb2844284925231c2b89f2ba0b895f1e45a91746c9d8bb0b532c949391b20f62483c9391650d0d921aa684f8a11f4284c50c7254134428750da3044f8c512312325a2b96523e1424f976434568a790f031a320752847956c568ad92a2e248c96a7217e538868a112ac481d55b15a24c9f04195a94a3612d1b42ecad0ea22c4a996408d0822e408b311e1e523040a46b484796316628c43a32a28a681e4b523ccb1450f23042c98b3649d815c21e929492ccc10392b422c8c97612e1eccb04b8c2748609b212e2ec590bb05732cb54a443c1e41e4b30cb4649ca6645c2853b1462ec23e2b8b328223e1b4bb48c2b48c8509962c98e0751e432c1ca322ec2c8bb94d276164d94345dc1231e5b50b3164750d68951e4208a11ad184a48595e42d13e17914648c398c11e577177684a0a760ada9a5b4ba8a126a164308d6a5abc860ab28b82e25682b5171345a8f22848cb1a16d45ca693b095524c5052425ccb0e45a8ae8a70da1ec9a8b30a461095346608594a423cd946c8d08b9762fe1964685d85da46332428d92b425c2908f91aa682662ed5709e469820b3234bf0a31232ec6596a9488f2b4cd87511a2544083994632c48d4b1be043b469191f29e246a18a59965d8ae91616929217cbb0e637c59846916628574a34cc2b4d90e688722e5348d30415c4a94d2d5450a58b691929a9991503a8da1e45a89d91a5743da1e65855d2328632cbb10f10f48c8c9661152cd2d31c296658bf12519627e49c999252d57714629e2fc92966196af865a824ec1d5170d94b50d0aca9216d2345b44a49510f32c96a761ec4a4508968bf21e1ed591335a51712318dad03a88d5255f04503eaba2d2868ea08abc88d26a29e47d8f14953423c5fb060951762857912d3143aa2e2ae29ab783a97e28687a464546ca820aaada37d3b15516d4d51716d60c5155f06d1421f4630c69422d48ca1a4a48ab1219625453c2b4cb0948cb5749521a4b48a85a56c21a246ae8a11b2ad85091532c4d4850972464a8ea18a4644589527637d6d0ad9792d4a096d252a684785f13353c255b508f21e53da31be09a598a6a3e06d22ccb18d7746c6901b52311e17d451162fc8789c86d2c21e43992e12e9d98b050cb4af64ec974a4998d90bb2d414147cbb0bb50c47ade25212528623eada463154516a518368a28398f2468a12cc1974fc93a9628caf9172762b65da1a05a89ca5a2fcaa94112318d5b292a685fb0604b1d44a96d14d48c8788697e4b449891b6a2ba16aa689c8b54349a8c6af8a1817ca78bf11e2d21d92e2ec5aab621e28c5a88d1764183c94e2864a93945c6c8d18b50495252904683496aa48a4a1e4b45bd6d10d2fc53cb691f6d4254a74ed1b2c531)
(k 7 16 0x5a84ec8f96a5d89482ca1a23c5384aa764cd0d292a594e10d24c9723e23e1b4494a991f25c651d25a8368950fa235411792524c91532c132a59660ad25ca988d1d24c45950d0cb4cc56cb328411a9495f2b647ca295328ea5a6662c4988b07f1532d46c8b988fa9653cb796325e54c971292a69f99617352cb288d18228aa99768c923)))))
(br 139
(br 101
(k 10 21 0x48446a4a12d5449c875434c293f06b0ea0e66689306d2964b443d334fc4d82863592e5ca3212e0e6205310af049902286204af25c9382049733450cad91a03491a2a58d4c525028a9d91a3352525a9f8928c73a42e4245190b09228785c848a364b8989422d433e8c90f1455ec879452862ed5b25c9913f172288c491927e3344c8ba0b61262653f05f1363a8c4a623a4690579422d47b1451432c2174b2a620b6514990755b42bc7b27eb481d4851592f22a53b13246a1a13d4947491913b235215042a2988a88669451722a54108d4b46ca4a4e423c909d20b52aa26c8d091282988b915e86892932a685090f23e066a1a2e492a824b53b10f59495a2a14325c8d94525a2661433349746446450c9d854a3631c8d4c408d272a28ea3d829e26d1950c8d898b264eca692d2663a4939022564c5154d433451449c8c89b1193349994517c87a7e05b1a48785f46927e484485652e426454d4f28a1c8668a261427e43866a8a4081cc5b1d424aa295916aa683a936034a8a5688c99a54ca087d16a434969210b5534af049a4a5347491a23253caa88c94d50c4bca6a7a4852725c46c9985c434a1a55457c86933534bf1332368784b9d21222044b855c91286868a18e90f65049782daa69e8a18a1af2578b918f3343262ec54aae2ae669431d2468958469d24bc4bcb521d194c428698927455291331591215949995329a2a6aaa621420a11cd3b26a51429d3111a43c99a82276a58a68692d426287a5608f17211a8d94d14e9894127a4bc54d152563652d0bf16a9485f96904b97e14552d2d54c5a90f04610c2fc296a988d4b4878b520c282d294d2962844c50f50c15714d50cbf272264a296f2b64bc4f48f5051b05a8a111a9d94524e282b08b0a624e44ec93a9a4a53314308515e41838ad21064b8c796a1cc2665cc4a5532fc97a9a21c2ca5058f039a72438692847509125a06f264aca1e28a5f89996a53a1a11a21e9890d3a45444c4b985ca5e332a094f24e5bd3d11a0c229cad13d282b682669eab2be85a497ab24c50d05ca665e4418aba56968039a7ebca8652d5333655c389395144bc2350d12f4c49694516913f514c28b9046b0a21aa1a4e27aa78515431d24bd3109ea8a49c968e2a9a5215712d2424bd4f4f453cad21a1ec46814e66448a7a1b256ad22568684da5a55d450b9187514979575b45fca792f49c4f420ca1a5e1ec96b0a2722ae4cd3d25e31654ca292f50c4e43991a3a421e57d4326655c978832b455c0d622a8686856a422ae96a62b2850c18cc71acb78a712d4a535464a5)
(k 10 23 0x47ccd0a106d4c49b0bf29e41825a668a514235ab606926c630731360d825a668e636431825c9b0d64188515e1589584d90f1cc4ad732c629c26d1f12b2fc1ad5b06b162a98760834ac4c51f14e24e4d896136a189586b26a136949214cc4ac5084da322d46e80c14a4cd26ca29271725f8959191ba50423c9b1322592611e1ac95812c9328a53c938a52fc8f89b52c2c2a792b0973349988c92122a434a504855356c9a8812c24a46390d3169884892b1364fc8a86692b4c41ac95a4e498938a5514578b62b650d3b0ac8a09364c5292a631c0d22fccd2962848f0bfa629588315e49c5c9452769182bc4d8a70a6aa6359612522464b48a846ac62bca6a56435312d6026d5b252989ab48c2bc6fa561b224c911292fc15e485235ec08f8d68ca4631c8694a246b584da6629d45052815e4dab2358262428d624cbf03589956d1f08515e47c988934ad2302525f8d6918991062c487a6653cb909c9352b204d95e4fc2c51f17e9286391aa084945f97218e2c51f4545bd3148c1aca526618e5bd2121a9d9460af0579460d64ed1f2fe50c90a8a2fc2325194a23d2312604e49b494b39532522729083597e11a9588f48c53848ca324d3119a3d843c4eca50f624d4309da82a790627cafa862d45092d0a522a25c9492313e4885f28c08328d431ec12251926989270910358bd89dada2ae1a46b29496972a08c54349082ea4a0869724092124424a4f4b90fa29496a5214a9a8b68499791b21f5312424694649cbf19a3744545652d4ac4784b4b109326a3c8b90b145455c5352d098a5a90896ad20cf97e5bd3b4d42c49f1722724ca4a0cd21e928b512e63c3d92d4a42c412e29a4ba5a9292716a5883e8ea16a5285893e98898a7a2648a84c5254a469040a4a2e49e8a529a26455d293741628a9254ac29a25a4ed6913205f926989852d225d290ac8ab88f4a49c97e1c52312d56d250564b11422149a84798a26abc9394c4a289925290892a561ad4c49d9791622649c9ba46835a56d2d1262d48a9625a44c97d13b2aea6a1a27a2620bf33424d4f34643c5a8a128aab9970b956c24c5099763d2504c5231325e49e9332423348a94f56d2d092867cbaa4a5b4908c52fc87a869d85645a84a53116223c418ac98a5f8b68c1284284468750a32726292925c53455c6297e91811e4993b2fc3789f2be25c4c4a10bf48d434942e5215cc29a4c460ae629ca196f05c90a43c4ed4355cad8b50b92b22649c969131266628a716960c8aa5a0a6902a182345c97eb98b11322d4930ad847ae6c7834b4a37ca1434262ab93931e5cc4a49c89917314255d43494999ba1424b4988584ac94f4b4b48930975146094d43494a56a09368d85044848316711e2821025349488f5149da3e375232bc37487090a86a7828525063a4a25a86a762b28c8608af13124a478246cb94f49441a764345182bd232fea1ab62822ae4642349893d5044c52d1634a52322a53d1f1ba106494cb92d22a59c2c692a76a593625a374a709694e43498919026d1948c868a750d27028a0d68fa4a54c2552925c58c4d55708f91e55c4993b0b1a3e0daab95f10a4b4b383892611f16cbf96f232ad9369291a4552321a53c538dd334246374949362862ae53ca1a6213926d27494868c1a5a24666a3613b27225ca08dd14648c872324a41bca6886a7609e23d310974b423d231234546e9362a60ea48c8f0c606d1ac730de24c23c46424a464a7931504a107b2b44a9025340875652d1394345496208151498a5241825d191322c410d25c60a82264a122a18320c8ca5a4d8dd2bc2464b89195e12946424c8d22a478a088fa464ec5791525a5949b14e374cd4acbb))
(br 154
(k 7 25 0x2c44ca2a4e4948bf46ca792b21e060487a864ac6911b2844ac932b62149b29e3344389124e9291f09e88d91f2642a5312664acdd11a2944552921e0a18ea4a42c55f13216f27254450a9295983374a5843cbb8d219a8f8a14cc16768c3354346c4a4a4b1621c4d8a4ab62de8798355c54a6233446d95066a3ebb88d8be62c47c7313915746c4cac61322a5812da5642644a46943c55c4c8c0a1e4cc8748c37527122929664845d8af25a28c65919)
(k 10 33 0x1d50f49493953017329247c4b8751328d88f9421164da4aaf8198a143d7127e49c959532ccdd0dd24a2e2af91b434969621524e515242464564a5098ab213266927242a38266459ba4b44b487ab245490a760598a94c49c93d11a23e4c9ba32c9992b02c41d42e22a4bdabe152289622e4b310218c50c1ac2e82384227a2a46928a598b12645c4a499506911529e498b12656346cdd196928b500750755fc9932a1328fa565c4af9ba2fcb31462ec988af22a32c8da1a09b19692a1e02a50d3349729e1b4598a2a6296846ca1850caa93946d252ce56c9b1462ec9393323e32c9592d21e0bb14643c9991f196244668b90f69f8972624548da1a9d8284a1a66604ab8abae65849f9312944ec4c90f4844c5195044ac4ad1f0a8ab287915098a2a8da5e19a2944b959023ea19592c24bd2b1165ac9ca1a0f65aca195f55cb19272924542862d818d4f15f50cb331e0b69d812e8f8cc9695cc95a8213357ca29392d658855cb16942341fca903faf6d2a9211f126af97317b694b5aee16219a4689911f5a454b12131134668731726154317311a624a08b127225c2fc17e95ae62c44b9662ba5bc2153314f4ac9cb1e1455cc4b8e24d8a18a78e263d3b4951b15e6e89591f2c627c5f95929e262a2a3221a4eca09462ec2fc4688692e4fca099609f84699a4b9960cd32ca0865af61acb325e196ab9330989964587b0cb0529964b8c1266134a58b326c42845aa64ac14b122598d247c3d88b13646412e4d8a923e244a58cd4c4234d9a562565449789f3125849e9572145ca9229e0b10f6599335251b05f4a523e2fc334c115d4fce923610632d0d22a4ad3b16b1932ba9d9462bd0f05046ea1a47c878971969d810e8788f3a44ed0d2942328f92121a938bb13b46c4893115e5a88793b4b529028657c5ec934a450945434ad9592924f4dd16a0b58cb0cd25c32c9894a2d6a29d214f2cc4d94552c3355310a2bd2943c1ba11f14f4cc6093f2ba6ea5221c509530a552d0d21e2652b2722fe43c5d8958aba1a13132c50a1e5294146414a868b116a43d4705649489511a4b931334589194b44ad2710d26290854c5048f8a52e652caa9214a4639d250c9583991f121504ac850a560dd2425f8b912e94822ca532c98a1a4b45d9274ec2828690f16b25694a5e4556501748d05681990a1721a499157093932a09362764085dcb30ea2d47b01fcb9214548cd16ac482a5310a2a523487b2d628a398308a4a524d830454a526691a9295346c9c9ba4bc90847d41256244948af1724c49392f02629293f4cc12eb48bf2be498b280d22352924c528429329596b09b55c2d699a3e256adae66e9272cc5d8cb12b23e49c9782e6999ba94aaa1baa591b434969155340b111b2824c85891a1a52152911b5bc3789f15e4fcbf93624c060a36949362345c89119a5fa4a2ec5189885f8a34948da1e1361369d9410b19369895b29625245939098a1e9287b1262ed1f054893056a525345ec879524e48d16f26c5cd591290691d41e42e46b0ea8f893265250aca4a2a449824c8b2721cd2909333450962049a922145254d141264132cc8468ad28a308a90b19262a4a4899305294949c8a10928ba9ea362944a4939d25985049499a968588aba820990932c45041a52955c50a4a5980dc2d88b162a087b47c21d654541592a22850f27a514488349725991f14628a5294d2824e4988bb25a4552b03a529162564a0a1e4552111f46523))))
(br 88
(br 107
(k 9 20 0x52459826ca49271e52311f5a4908b92a20bb28c276276939762cc93025d4515128a578930af4a49093127e1451ec5ca1e5186f09317e2bc134518bf15e3d9769182bca30de0a348c9323c23e2b45152d056a3e9d8388aa5194b1363349f50c234968ad12112b18e28a9b93148c18cb921a4a4a316b52c0b91952314a2525688691a2564345c90a08d28c949432ecb324e07e234524ad4ed2f00caa1a3e2b487a760bb4ec24d2f14351c9a92721e9584f8a895a12154537090a6e5a52f13711a4b46684b4a347c4acad0a326c4bc5c897a6e0c6a68a19365d828d2f55d4912711a94a462568693209a840a8611a1324a4248c60c627a6e1374c48f91531c8689b09349cbb13e9d84a45b53717e0f6af94325a3781ed315fc2789ba5e10a5f93f234bb0e226e50c43d3b046a62ad84697651818c4a5312ec4fa4e26e10e4c89f0e21ec519360cd2f6a189b0a2943262a48a1a6e5180eeb4aba124c08e28fa4603d8bb18c2385d82145d90f4c4948f64683188d4dc1450eea1a3e5ec9889bada4d84989b49d2321a59a2212e09754c9f0fe5ac4681eca31369d82886702cd3528229a48d2f52448d790fe11148c969363d82f2a69234d45e53b25e2e49f4dc12947c9f49ca7828a29288a46246b89611b2246909272829b96329e5dc25d5311523e29a146146a28a51368f8f613ebb9234ed4309d89714948c9686726c48cbb2a626e978de12727c26c7b43429211a525351ec909294ad1b)
(br 87
(k 9 19 0xac8992a621cdd2be136968de24c26d2d10615937cb52e657c28c27c9b2424348a8834dd3b28e093102968c745ca582228b931434508810da3d81651123e3891526c42850c1fc9d84587b22ea1abe49c4b49b4442144d87b21a4554b098a221648a9251122153524cbf21e89814d2624289d14315f47c7144c1c52724c0e29d91726cbf11e43d1113228d2925e02f844c7112d49c9d89d0965f92620c3b95b11e4dc0f68991f16b0c724a9d95b23e6288fa1e1125a94614344c8f93105d1ec9b4452304987b2fa0a92522b8508e614224c5f9029684ba6e17e28436a8e1361572142a47b2fc0f62fc9a92707727ca114326c1ed1310e9b83d8a6a1a4184dccd13a2644289493724e3689b25d3b0a125e17ca48a924e22e5f85fa3e0d213e938991362a53750423cc495d1252844b89284c5371291c4399061544c88b91e2a445d2713711e1c44a85d07125c9b50c26450c7109d37c252548f60f62649744c1c45089b47c4c426244ca1a9a49c5d242226a28a99294b41be2f93a5fa468897613137d2b)
(k 10 26 0x2562949d8b509f14a554a49592629191f0e626c1369897e226a184ba4e059a5616a8fa8a4bc4dd2908da1e252968b544c2564cc8f91b4eca796d2b644c9b4344dc5352329616a2264da1a2fcbb3a44b43a45691b14686a2e4d474a625349a81d4dd25a3488523e08d43d1b12e0f64d8968be51423e8d8e65f96617e8692f08d9368b83a48f89726d3b09b27c518a710e31c4b4234c718a50c5495f0c75343153b22e11a638a328a0b6a692922e27454a4625c498e64d40e24997e0e65385f92326d1311349c12e374a1a26096ab2534948770de52c5fa2623e869364bc3188d26a45c93976928498b34549081364d4b294213648c92aae5341366ea762143a4690e945c43a264b49091f37c1665d825c419764ecada460318a28e22342623d8fe3649310616d0b23884a90a5d8a913a5f83b83b9261fca102fc7b2ec909330fe24c9f14605f28c5d8930f21c43f93506d06f17c8d02148924c5089f0be5f98e17e1eca70ad93e2842148314e1fc468c72cc11f1943d9262842986709f2cc368a325c02fa8a469462cc498971371ec1bc1cc37893a4617c3d87920c9a820454d0d0de9688d25c48ca92ec4ec9a8b3073314938970f6508939352be26a518868c74b42996a09396d4b4ab97647c54855cbb23e468c51661662da938c548c50a9629c8744c2d612a11624ca126e1bc4e85091a2d4bb12e12e4f84f94e14e20425c5f0974dc3b8690ae2740f629c732c22749b9422d4a309d13e25c5f8632cd1337c50c50847a5a11b4c48d0a1125117285270e92625a94b10e4dc28615757d1f2522da8b8e911f14222e3795a049a8aa48692b650c8f4c49fa461422d409347c6d2e64dcada4622e4b828d451450811a4970a62246f0970b524c5f14f06d29a2b44690d47c47d3721d3b2ec48c096b323b8571321c93f09760c24c5f10d09d16a234a321c4dc1bd2323e11246851942ab85a89192e74976898435132524c47f05f25a23c9f90d1422cc268ad27c11e4b8a943c11f3a4a485f0e94344353722a25d3b1330e62ec3a4890862764b86711e4543d8b349429a12694a4624a8b821a8b88b8ba8d88d1263d89689506921a5a88d126af85493716a9d82cc9d0ea1ec5488911a174499d29882c91f16621a04b96a868d216a4684b94221a21a5a8732ae4cc2489a24c7b0ce0f621a21a2496a0f6b682697622c9f0468931c4134b513a918235570b51ec1d51b21a2745d44cbf05b53b5145d93316a2cc4e9412aa53c5f83da6e51c4dd1f37c0f60f64c49f11b2268b9152fc45c3d82265f8f69d86f25c8794e4d826e4794609782fa469898e26e50c9192910e41891a262aa9396626c4f846896a263786393b0de53810a639665089716a04babe3f83fa8a0a1a7642a261541744b5131c410aaf92929e2be3d844c7b2364e4449260fe44d6d2343162d53b13a2853513b2362761cc3894f554a924e0f64dc8685aa2613a3f81fc4f3a44344e83d89f46c3f8ce0b23982851724621a7492e13744c11e968d22764e8988461122688da4e54936152234499330a948c898548e60afa26284c59431521cc91a3651c2629495b26e1cc12490a463d81fc932b651d4f21418d2714309d44c4d831a4e4f8949410b22354509ba6244cc72ccbf2951101165ad2313352c8d09347c508a193723e87850ca12620a123c49411e46ae62529396604c91e4689707326208c4b90649c9d892936a1a4653c1ec07b514938691bc5149295b0d24793f48c23428438a7697a6e09b11acc891a7610eab8508a1a46a0a3e5d848c48cbb14225c2465988f18c938c515298891a1e1174c49b46c45c0ee508ada6e9d8c74340ee378968f60de142638b30be49837a6e0de4d87f44c4dc9183c88126c9d91312610a5982d92e4cc8793e8882848996645c9d94e668494bf1261fc264b322a20cb9)))
(br 139
(k 9 29 0x2343140acd0888aea18cc58e666819aab96511b56c852e610a4fcac8b5444204a10cd2b68f94b0cd50c9b11b2224197e514938b92764cc0832b45b13526c5f84da528986380f62386332c4f86391a26c4096a08d2364ec939452664648992224a46433529304494a10a14446589509122626c9d16a5f8b91522b49300929264697e204568c515248a6221c8889b28c0cb2329e96329a948bf8a991a27c4d93a2225ed6d0cb2525fd8b16d29ab088cab646c11aa994d484bf4c4938dd25a4342b229a52d1126a2a2b88c129625c9792732c4f84d2262552912948c444a109897e549d24b48c99a0a693527a27a9099646c869d210d32d1113e28cb518e2b48a8b929409d08a9394a4d4a0852a224c41530f64a4e92364449d92b282529130665f88998e08c94a4a49d9332fc9f04f97e2528c9272222b4628b518e5149d844496a625149d9271968d8b925644c81024c46c9691f26c3d852a2214a6592b21a9895924e5f9452762b4628c719a44c8d13128c1822790e5385295e13525263854a5a25c538af22a4848c856a2224c5193213e6f8bb)
(br 82
(k 10 31 0x15544423688a6e4f42749e82751125241824c9f5bc54d4f25e8c88989481c4831363351127c4392f48c4644dc3f89491127c9d10e4682a452c8d1124fc0fea2875464674a696a8891e0da2324e95113f2860fea288894546443913151222949062965aa1e049444a102f6a889b27698a523344c5450a101ed5d4cc465231235348d856c4547d450ba2da4682748ca8a9b811a0eca92244b85d28a5341d5652ba11912529026c8315b46c9daaa4dc0772345ed5313e4184ec450ed6d02e8a310a4683113627c3f8811651245f2753105b54550c0ba4e8478ea21440a621349491b15b1456451f14266a225f847d193044c44e91315d11a059aba9893a21eaa97d46421e4a49586926e8c88ca264bd4509d0878bf4a4af9592a64dc9992f46495a7a2329c894a4e21e4eca995f25e44d1f29a0e69a82628793a1bc2322a50f1272d48f11f2264b8a10e612947c9b84789312e1f42286904ea1e54c8d4c411aae9370ea21eb6a325f83985548d27481444cb3a42ca1555151124e7493d29e08d3a5312662228d92b10f22250497a3e28a8c813e9c8bf23e598599655bc9391119625d130659d24a48d8b6a3217e9185fa2228c3096a03f966879191464444b95a305210a1a6e2a6445191422346693b15243d3729e4fc8791f1964c4938a9a5646c1fc16aa2a229d88893362427c5553b2a653c469465f44448f88d2a24c493ae21374eca28a30dd47c8893124ea69132fc978ad088a3246c9e88d2722a6958dd0cd5f49789e94211b13650d59232b885a8bf5348f9660bf4dcaf94b08d43c88832cbf1368f89f0a88854eca30a99772fd1915244c6e8ad25e28a1d29589924226e8991923e49c9888ca224ccb35943042564dca197e21c32c9b4ec4dd4f15a1365985a943136898dd0bf27c3465f85116a519194a4a0a1a28a2769089d80fe4193a2cc9a91a22c4c4970d912e2a65149b93a8c8a14444452711121e2851301fd2129a514bf2d2554a585fa3617e9b84dd11464979134344eca695926a49c8984e8974442352f32c4dc8d90f24e4c489886a3221eac9353046e9410a8a1e4dc9a82153d1822324e94326a234a6a6209b2fc88a8a49c8988990f21a5984bca9a1e434971ba94853425c47a422a68c84b8cb2328884449d49c49c49d192424bc8690f2cc4dc4dc8c9964d5133a4a0931050d2725e53c9b91b23e4f44f50f3a444d21065b168689e85f9455751900a9d243441911232d088692f1660fc318a9a2224c3747b2822344389f4cc2343d92f1b4afa525a8ad29c5c8af11331c969150b525623ca58ad0de55c4acc113e256a189b847c15d371374a4b30854c42cc6b2b6888b905f90a11f5445c95925210a9baba0bf2154d12e02b8f61e89b8b921449a8612f2152b12912950d1528c12b54c8c91528cbe84a93d4a4a285197217b25e27ca320c4546c92b0c21d537262608454668269465a44989915c4088f25225c378b92b523056c0ae5f81c4573053718e4ac47cb928c50c932622b5234ec2645989790625c4649b02fd3b2da0d68c9464bc2ba47c3f93b28c158612965a8cd15a11a4649798e23c1ac9714e1374d418ec091525247c6ca3250c444bf0fe598624a08ae246bb89489ba461fd6b17751c9b1ec2146087f0aca22504b325e2e40ae2152315d2d43f8a70852cd190215232e6224a12862cc9693b2529e83f85aa5e62c9da3e08922a2b8b512e51844416a88a32919531193044b87f07f28c5c92d04493d1a4978b94ec8312703f96654d1927628d0d08c96a2e48b27c04ba32918246508185234451925a4ec4486923e4f93622c638b92a64bc6f46cd7)
(k 10 34 0xa6945152a092d1124a45d91b0c10bf4a4cd24e48c8c93126a0b309d2342ccb50af966bb88923e535270b34c4224cb14e29a21424a59a62284bf1650bf14220c3f93a07f274b312311b29e50c9d9332fc4b91f23465846a5a25426c9195a2365499a14f2865998e19619a5f8e61312ec26cbf1f511094a1a488538252334989452b226c7f17728a434692cc40a5a28c19a3f84683f8d25a98e0988fe244b30a79666386f46427463a462220c7444a10c4a324b94d0974a4bb44c19a29cad0408aa31c53823d111112849499a26c2850d0638fa29c4da325d8910a7176628a908884ba2626c335412848c90f122658488969292b216513c46a1e26a9f82b93603c2342f44c4792f2cc9908d835849a3621e3d94d0b62753109d1524b94544443d292422228691911b08519a47d1115758c4453f0cd50c3356b13157c9b94729628246c292948b6a364dc86a1e2369aa764549b24e22c12d2d48d87f49c87a2251c8f9372864d84b0aa54ca58910e61f42520fe87a5a3ca1e2f89b0bf54c4a53f4c49294305b2349a8be11a4e87b28a2b43fa6e0fe5144ea4e26e494a1444e91294348f9152326696626a11a26d0d21e9982f64c49b0989272142144a4b31291275349d1434b449d451652844a84e95a6684b51b13a5484a4b32d5113a49a8ac9292fa5149b8a0a3622c44427529087a525f866a9a4d4398a1a3e18a8d96619a2744592926a2453b4942827491124e908a1a324552304d8c509d8be1eca28890853144e897444389d22364986691b4348a888a3249c9988b2044c807b0ea14c2b48d93b20c4a88b0d60be4798a285110690e62248d0fe26c46c9321a4548c93323e6698e0445312522345aa365142a846c9b2444597e49c4c8cd26631ca71722bc304748a92724b43a5211431d246c5c81cd510fe5692718f10643c1c46b0968b51ad6b17e1fc5ac7b2365995f1231668c8a90434a18b33042765f8ad106929ba1ba5a93723e5249685a8bf18e9195f2324da520568c1234e92324542345a88518226c8fa5224a5f8a911b17e52412e968cd1362fc8da526048f96615a2fc4d9029a84d4752bc19a2e457a4621e52ca491f28e5949d95f24218e18e94a464dc9691926c0ba488791ac135244b346c2587b0af22c4354d264046c8d252968349421e44949d28a6689912d2d44b9664644ecb588b10a08331cc513a2d40b3315233344b95a1f454a220931361668d86f1024888b0e653a260234ad2323988508692e598a916a8991f0691f45f94600825a90d4445d2621f46e9361434448d8a70bb94121447873314314af95126a46c4087228a938551321314449b232668b915e12e2ca5a89903ca322222be1329184ba224c5191111dc7d05a8fa265270e4264a919a3142844b51921a48c9b09705a92e388cd136948dd0dd5351322a234bb02e42461eca588b26a4ca724c4dd0c0965292275352d44092d44c8c91137c6b93e0899272d44c9264dc9686589924622c126329290fe89847936434444cd1112269896627e518811290c614f44c44cb54641531943da262262b89d1114649792e4ec4453100d2898b32d44092623c9b1134346697606d044a6e4a51325e5991a0d61950f091a26226508a796a2342350d11943c4453131c24e8c84a417647a22194e927a57ca392f2d62628c91521a2469b87b11154c26e8891922a19a8792756cb311123245487a3e2e447d3b12331c5189b90d01e5191528887496a5d8889021764685d91916b4d44590f2462765182b5111161824688117c28c530bb2644d98e26e53822c9191a0e25d8831ba2a45c822c4d9d247c518bb11a57c2ec96a462042ed110ee5a85994e94a2610aa593327c5785c9be35c87)))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro c p hlo hhi w0 w1 w2 hr hb hs h3 h16
  have h1 : 105 ≤ p := hlo
  have h2 : p ≤ 105 := hhi
  have hc : p = 104 + 1 := by omega
  subst hc
  exact one_case (by decide) closed104 (fact_or (redAt hr) (redAt w2)) (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3.result
