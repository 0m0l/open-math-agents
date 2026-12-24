import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 5 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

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
theorem closed106 : ClosedState 107 238 ((Nat.lor (Nat.shiftLeft 1 106) (Nat.shiftLeft 1 134)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 131) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 108))) :=
(br 115
(br 102
(br 103
(k 9 21 0x24610229c898712625c4d309f47c4992712e0da4eca734c0e226a4f8b624c93a2614625ab622608344c44d2728c9d9571ac1fc544a314e3d95a13e4d88b18e16b26c9197624209d8721064986f12148c55c968ab96d49cbf464bb0389568984248f92b1232ae47ca18532569397620449c90a264d85f841a2617e8c8890918ea538951232ec559460951bd0b264888518578a34844589ca1654427a4aca893b0a345d2721655890a7e15149c949391128c822ca0a422b4d30579324649c88943ca10212445271fc424c709b4851312e55c9f90f03187f28635c6b02053f24e18c2051358c2d684aaa35c9b0ad2aca302ae4da1248456d2707f43d234ec21e5588ca4249c9193f4ac0aba1220c2c929242aa93645808b2ce4fd2355c2985ad0928c3b891a860a355c2654348428d1f26c0b6969214ac28d0f1ae5d8464418bb22c93829d2d4a44b44598e4450b2c415622236816ca09292221eca1936222368ab17b1432ad212bc4b41624457b49c5052131620c9d80dd272ac7f0b5a4e1fc49d5b10926a558a743d1311711929c2bd132a255c4444991349c91a5624e858df0a74fc2542424fd2312147c2781d5234b447d0f2724c89690f45c2641329192a4e45902646d1ac0b64c93f2724d8830c29589584aa2e3184d84849b48c1b48b89da3ea188892106b5052b1412fc9f09b42447c959171dc45d0b2ec44c29c89a425449c890a3e42c15e3084294e878908a70dea784d5232825948c803b44c9b2052f1411c4949510369028f81d49b48456d0f42424647d091424fc959131369389492f22248cdf34cb9)
(br 145
(k 10 26 0x51c5b88d89f17b0b3a362f41d89f1229094b1094fc96a8e4ac4f55b0fe4d846c9884fa424d86911b244509161212a49e890a326582189094729c1fc2ba8da8e28e1fd3f1310a227a54a1e25aad90915d28e9399608c8aea36a389e94343c93917212658be22e5788b92e12726c48493a8e1929689ea1e19215e84ab68982f8992361324d856a8e4996216e242444a91726989384f8a943c4ec879490ea624152d49892925889f48427c930f614e22e265410a7524939920953251128c4f428c24446d3132434d4129c44d092324486489f16213d32446429d4927c27c634ec3128489f9922aea09212544888965449c90a2217258814e64b06444589214f414e6493d15a2c44f13d32a2c829c956e425a6492769c32484a7619227c631d44c43240f63f90f4254723246c27ab0a4e0b90848ea4da8e0b951c7b13d49c4256f1475952107f1210a74251909b49c5f843d6111b2869088912108c951272429e93e0c9254632641194845052d51c51d1b0914442fc4d8a71128491623624e2caa095d4843250f1b40f2224589925245c88b2228b80a2b497b2aea3826d4749c28684a1e05650951d8d0ac96129ea3962162b2a42244bd1552625648889893d2b2149445271324d449cc90b12ae45d192560c6538649a64f8ae86488b49caf0af262a58a49311fca094f026d410835242f853a9e2bcc9172968648cb05ba6253a1e262342ba84109509f1840a24a91950417c4a8820a2232a097a4c8a089b1e45b4b08e212a584a184f936648b197f2e41463e8519361c44b8891722b44196222d0956cbb053889b22605870c250c25c5695505d99214654b0eb08c8b2a12a2d2c484cada6045888b0c915a5fd615042ca162aaa8229e2ec504b150c4eca90499722a4d30958b155cb09432fe51d874842e45b4525352c4d09812828b8a78c92221965c94326e2b64d84f86591e56c9b8ad936484b10ad196898d30bf1764dc2c2ada26498898fe22444d8749c5a449c48432c612a42a44a89b2626489894110a698308f2b08b91372625889891202c254af65b465cb71365389f28c1922246d2ea698518d32bc5f85689f96220ccb55c116b08bd12a2965849a8994c42654109b484bb0b112127c136aa95a0c25045899207f32c448af5fc2c54714118d484988b109b2f4bb50d090bd17e14e5c9be9489a8b09a637c09528d29083129264bb2b220428ca918b1525d4d34b456c1125b89d9a624c43da15042245ac14687a86a08d614134c9b09d96e5882dca1a82099505612ec26443c5ba82276698bd564089505c918928258aaa1622ec4d85122634c5fca589f2ca5549fa821b5294242fcb08389412ec358df0df24cb78a10a326c69a3227e88a3e028c4593f4a44a94ec38b932a167262aea364645e82fc9917a52c4c51123eb584dc4c56b3245e92949c4444a53153d0b)
(br 152
(k 9 19 0x12f46cd30aba3688a7a27a558224c913245ca309922e2448c90932ca88968878a2286544658911631094d4b88c91442850f13d24d1b053a7a4b85588c9964b4908a88c914455c484ab13220c4992e95849820c5124e22ca0996a38a88ab16e2b4a304f4a71924d90f15a24c508c7224b115119626a64845962ad863889192848448a19928b89946c4fd2b0649226993915123696884a420588649224e511112ad935064a3646465a2e2361129aa122652708b9924e46993528248422e64a4e4453d10911932c9591b14345c9382453b34c29d3d1694d50f0504cb2c4888b4a5624e649090c719641a8e5d81969393525e848df256948444a904d96e2bc26cbb2ea6484c864aba588648b1a223f858d5d31c4440daa782656b4dcc916251856c890ac9521320fe539170a32a4b12d61715e49167cd885898e112b4845c51a7e5bc224bc822a7aba815ead936b88ae8acad69b84f56b2f25f829cbf6242965384dab62fa9fac2648b4a869682dca715e192548ad196464888a134c0ea4c84c9024fc265270da2142ec5b9122f46389e942112488b48a134c624a92229c85d4325650c2224a713245ca89b10ad135244574991522fe31eaf864a7e3d8af92e3868b88909b15e2fc6593767ca313714617cb104da2e17e458458ee32cc746d0b)
(br 159
(k 9 23 0xac9322c45ca4260c2824d51f27209747c1b4a3a3290841a569d85b85c9465d49392b306a893d0a89350a35050909ca2295ab611149c84a9624e96888a6e16e08314e8ca7651ca593543c464a090945c55d530398c196237c8312113b27235c8baa21b4a309b946b98489191d45f98b4846f8b12a64dcb993514621c14653a7a4984ed091be0950c619215a888da2769a94637c464be8e62a62880ba5193527a32450afa4e48918317ca70891364d57319513221c1be36a2225c9347c29ca98589465cc8b1351512e414e9a8a32ba2722e551444222a88b14642c49911145c2c44998122e54c2485893528d090ca9092e64e4b595146451d3b1472e48889116e909768d85852722255c9b92d22e94817654d5d2be564448b12124d46fa364bc94a8613208bab69382451146c9690f28e22e8c88c92728228e9d91726449c87a125d8879522229e8a492726a45cb19530a9a8e9090928624e9e9412c44b41392ed2714e505091629499611f4ec68c32a96a3e5bc4e48f96f2ae5ca82276b29492422722723a82926494e5044597657d111111211be4451f282a886546fa361522852b17a57c87a7a2229784456b0bb196254508a91724f497aba938222bc84b9be50c37d4f47c9d93728222c97a5269849c49d5d29e4a51109e992538992b224e56c65449d112f254444aba53c2bd290812641d42b664af25ec244892a253a7208b574a78a71321444496225244405129c50a725642855146c309721928b829c8b8c906445f2b4448684b094e50c9719145c910d09912b4448c2948648bc830ad228c8b857d615ec63a52c082f230ac20c23d8892ba2e559102968368aa84ecad0e22c42c45192e2e4449814b41629d9375445aca129c1595e4c88308b16852d31a5a4991512f29c825c2f89a8da5387d34c8b94f4650b)
(k 10 20 0x49ca0853a261925185da861274a4a892b23229cd314743c5444a4a795212264848b022850b129056a5269a12222504488a102bd1b26c46ca308b0fe5595122e1464252929c658d304c84ca8245d0f1a61ae9391b2a21434b424d27236132389722a24a48b90f24432c8d8af0952e5112ec25a5794f08b24e53c4b4af142948939a61728d85e4af29e8c89b95f29e1bc3fa228586494702c4ab96284936285471462929ea3630225aa0831d134251f0ab96231c4d4a32a28c831d1f2365446fa8623e31d3b08f8b118e37c9b27a14ea0a5627243c2769588796328e8fa3223ea193726a1092929d8a8a8653c48884a729388c94121e50c3793529249d1711921260421258a6a4e42e55122e8d9760c716e89889922284a88588a122e5452725637d2908b08b31c6b88f9362362dc6388ba5253ca30b914f4a52742c5a415a969511be94889a92276145190b91c44088f89ca1ea088791b2ec4ec4b450c9ca825445483aa762ed1f0812f4b893511f0538dea0a52848499292844a4a492d10213914e8785ba524f447cbb5045085391946cc934c8956c2ec256445432962852712929e464a1a16216538a1853a566982eccb43c32c2c48790958c9d8832864a424cb184c8912a24a464a7627650c5192949c264cb12b4440965887128e52418e43d3b5049492d26a0e2196a189349c50d172968497622249c575630afa224649caa25cc6b84da861565cca18539462646f90947c23e29c6bac6162a1a8e32c26458ca70a31928b8465112bc47d0913943cbb46c32ca787f15d1170fe17d2d053a363792715e146a7ac628e4ec1fc498a311b47d6316344493b2612632c8d88b136b989591f146418b5a868584ec9594f2ec538a78a592f142444a712b37c848bf851a12a0827d092ce9da3e14e9e8a791f0fa14e8da1669ab625243c53c830bb13227c6f8ab47c8b89394b22e53c31a1611f14b42c9327645c28e4ac932164ec4d8d70af9268fa36c9856d1b25614e8f8cb2824248784588892129c1429c93d21e52c9094926442d29212504930990af91f5e49494e2964ed170b788da3ebc95d22249d0b28223e848c6b182c52b12d10949ca09172365d8a111e2364d84252722e6590b1bea185bcbb1112420da3792d1be31a4850947c22c84a4e12119629c64a124ac888a10de22c6fa522764b4c597329615e47d5b1964ac3792711b1f4b594f42cd35dc97)))))
(br 111
(k 9 20 0x25e51c4b4bb07b0b71692a25c8bd2244b8b31474fd2907d1122fc9e84aa8e4bd271272524989492f33c2cc2cc4a8ab22439888852d1f2d221c9e89f4a44a48547c4d84851f2ac4f887122539721472ac538949665e8af04f48347c4a98e2229384a54b08738454c59983444264548b923e9e85991f2529097622213d2e51f04aa222229e9765042ed1945c2a48b91911f27a888a393949c5098a9585d91f1193150f12f0a72fc5b85fa7a09489117a53ac62dc4f90f28c2545799e31456c53909163165282444c54acb786712107552c628ad8b1912418958ce948931215544a453ce104ca3244470aaa2e4cf051a825845096527a8785393e598aa91125243ca38444b94ac4fd1910922243c2c6112258f61ac87946222959068f88f8b187323249ca313152c2f21d4952a429a52ac24f414e8c8a902942f88326429c7119ea384c8754f495484424a584c9464f417ca922417c57a220d6232548a5112174c50a6aea4a42554b24231491012a84a8e4c4489324f48888ca52314bf0a3a5a07aae9550c5464c093529a4f417d2905f155464bea2243cb905994629c2e4bf384bb48c3144acb317a2944448112a5e4ac87909fa221064fd2927214e2226295325aad8a1aee2525d894894a86679720a34a427a9585593952c5da220da488bd12a44852cb72fa294aca9a22215b2c695a5e8c85c94b16e56497848aa6848889591434e53513d12952c5e8a31222540b34aca148484888aaa14e2ccac93d2325d8254bb0b717a2545da561634a48ca9a33cb948c33c33c53a122848f93d43cd3)
(br 105
(br 132
(k 10 24 0x5340ad4b50f29a50d592722469894b26a46c12ab898123215ea088da624b448d430954ec48d0f59c52c91a6e01e8850f2224214a959c8789b8cb4ed1b282a8853c2250f2da24d5b296246b4a4e14f2ee4dc4b887a4e9da4208f136648c717232c4b825e5c91e50c31c9b16d2cc24d5b22429667d752ec90858d412ea58428c4d8af1526484997212a146659224841312c2ba9412b22bc952962cc2a5210b353cbb036a82aba4606b19258d4b26e16e55c5792a1214dc98aea0af32452d4f28ca70b78bb48c13e91b3e57c282919124bd3b05398110a1121bc6494b2beb182f4894e54104f86f14e26a13e296ab96eb48bd0ad2cc2dd5922464ae209148d91091091324cfac2485134a452c4e45991361420c54448b0a14317659b42a084d9432ce53c28c1d5a117a44a265bc50c44a96a0889b12296226a0afa226af9190ab55452d510b8a8257cb094f5944e411289a825449b89ca96acab614e2acb393715b5ecaf84889550c5d9215dc52d1b0bd143112a08a0966a982441fcc916358444d414bc296a0a7233ea89275340fe4bc146a59595d55b17b4e45d45f19344c368cf8850da3245049718ea684486b0b916e5594b0931924d8cd8892ed4309109b3245d82e4932962ec5e8518de29664ab62f6bb9212263d8648b095216e144568612b244966948538ac96e2b214d3242dc9159c908ba8b75dc3245693e30e6392e0c9282544ad15612e2425397209129cb71520e2244bb29444c534ac8c92542449b0772e47b05b8909762043a8a088112a6490609f2b253aea1922083a8ae59864d512b25f42b2ba96725ead84aaee0952b2a8a9a1662e45d8af883544a512f0b72a2a69790d24e4949220a092a12a4b8a89665b8254a32045655b02490662ca68850ae634a55c4894ec0c6c19552ca5649b86d4d095a28624c5752f3244bc60cc94b4aa8bb03a94d2ce899591134b50f5046848983d98b2544d8978b729c598bd176b0828d610ad2445e8b95d42f44bcc91762e414e4892d26ebab2291a3e08756ca492704f95a5c440a2622c4b89304084183ca263095a4c4a30529662e28991a1412b44b97a14929412726a43ca32ccad54c030a825987126256a4612e2ccab03d98e28d3711314a07b2b4c723c4d8598ad2ec184a708fa5e2421fd7d26a1dc4bd2312143c4bc6b1410948aeacaa08208398a218494ae225238af6136c68a0ad2102112a0a1e27690a2603fa728990f21c56c59d0f12f47ca8941026c81252c094148d532e4cf)
(br 84
(k 9 24 0x9647c9789307b08fa96545291691220eaae8c1aa28591910b4c5271134ac44c4984f89347d210c543c484948879212cc21c8321629a8f8ad2ec21609110e1e4bb2724bd5d0bb4f44bc8990b0f2629922264749785da5a1069c8934a42629e84c55d2326295143c44d1113d18313d2465daba24e53d512521231dc932269082b28797649c4084ed0f48421e5d99212b4853d10b2264f51105da4e43c9e912123484485510908ae87891af25bc2d24dc9ca4e9e88788756c21d0b10f222485133156b22c1591856112304a8489461442451f584979135e45e5490b7224caa5227642c21c97a92408192b0a523885689764448c245132e44a55104aaf231442ca34c4276518870a34c4b594f2564bd190a304f03f16e519064ad1f11e4745d8a59161460b9661162f85984a11e1996909493d1b527a9f8af6cc28c6284ad3f13d872324bc5da460b747c4f523254256948c508311e0551d4a313624462a3e32c9708b21c4f45792f14698a420b498a1b4969510ad9922b6369762d2544b929a06d2e48921c3244f51128c4f51303a93b11f26ca304486d2e456c9e99243888a26ae8ae93d25a1d49513b1692629e8afaa248c8fa422ae05f2ae27d592ce5d84f1654849790b1468c831421c9ead242cc909594b25e4393d0cb28d110a34648f84f48715b42c28d2f12f47d3913d44c4c48c92a29627e9e89da3e48c4aa42c388586591f16e908908930b2a424098a2ae26247c27b025a421c51226254c91672b627e6291324247c9109da324749c88c946a88a88409210a22248723e44c224a32465caf28d82724ec9a98a2248713909591d4e4874f459d5123e1394ec9e92328c4f48c95d1225449513d23e8989d8254b347c2ecb0a464bd2143ca7)
(k 10 23 0x1672564dca723e505112520c927ab0864902214a893109aaa25c84380750815accf2844ad1f29c684da90e44ccf15b146bc8599760ada265398a2b24bd6f50444c8ea7a1414ac9e829ca0a564f48fab214e51aa25c87d1162c22ba3e88914206119e28410a409260c22bc558933145d97227618a2ec3146156cc90faa0819262ab6204a88cf22c7926287864a521924bc0faaea26116378b9444021c5f284bc852875204b92149885385c9466c4bd9690b218c4f83f8de18463a223251b0bb0c511247c4f9310872041acc929c4dc518b942c28c3e8baa224bd2711322ca085c88b08b1bc3e93111308b4bc5194e2cea88a8976878978b94a4914e453c4ed510878438c24bc185135048585047726a2941416f49a93b43c519025388f8b38378f6ad96908125e4b84291248a7225407118142d6b23e276a894e3684bc17548c0fcb726abc94e254911661222b49c92317624c4bc14e48a724fc91a3ea088f88f8de42d514a416b2057112a10f504bb04494e1bc439414c4204988ac94910f14b44d411694c55b31429644d4114153caca3e11f044a2630923504469754a41bc4a430a3e13e2b6528a08871bc9892931421cbb11312a4a48b2162960fe5845257142c8f84b8368d62c2a7a5217647c47d2f25643c43894a26a08224bb4c444c4fd0b2bc1b44587710e2828991f314a72449e9929688995125247c21e574cf1192526282ba528b34e48c95127a4a541047c52a322cc234491841253d08b33c2b28f9234a42ccaf1562725b94e0538c29c8fa5080c233d4f2d65743e85744b94e33d1f2846909714a3681062ac9189712618c3b92931448cbd15e47c5984181e8438aa22c9396625c13e91891a825e89c94f26e5589195e6787d2845d8f20bb9768785d85299e8f867ad648c0f64b8a523e629291290772968f92613625c2469592721e678678ae09528244444c9b33c750c51fc26c2344d96646c3b97607933c3192627e33c5b8a09112cc2eca52364bd1f1bc09da7e8f88709d855a228d9761229188788d0ac98d1c4bb0c210e4898a14a474cf091a523148f8b319e3a8da4f4294a111b036a362842fa7e5a45990f11b23e30913129122918cf1dca72e431412b48d411132465384195112e49c3c8594959395049d8c26788992308daa21235049690f1b4c55e40de14a5984b8c58de6794b50426d3f06d02e89120c2f89f8961ac630a32cc878a092f1d452823c9702ea76444a09532261d46d0d66794e8f84ec4ed232722946113f0f2234c519e9e9721f4458419131262cca120521)))
(br 99
(br 132
(k 9 22 0x10489564908488a8a9aba8a547c12a9397e17e6585d51f2629b820d1f3245d4524ba8a919251a2e106122658a08892b22a4649468797611f11f20c5f97622c3982b65256b2ea5344653132c28d1f54447d47054a3e5596215d4fc4d465a6228c2a48912e1212ce4d8772ca16714a9a93f0b1564a699612a1595fc831369d89fa8e22e1629d852a8e28cbf2ec162a38488930979263885b8932c420c4d8c612224c5894628e4ecd1534122a68d10a5544ad89da72c285885cc832ec3686328e24d3f47d1b1752ee2fc6593125e948518a68a694656d1f234308a314a17c2992708311f1ed0f17c5651f12e41a7626a298ee1063984dd470a091225498846c7714a2ea8f9620a547ca34ecb395a5d84dd1f34429a262a896510e49cb78a6a3e4fc8b9765f88f0bf1761372de49ca4a9a56d3b26a45c559361761d414c578bf1365586310e4992f0ac96756cbb94f17e9481312c50f2d6a885da4e4d4a085885296b4c45485daea8b8a88fe24c97812a49a4e2ed29129344cb50c50408d2a43a8a547c2325d9623444485484482c57532452ab60a950d470da8780baa3e564a4b8a43cbb2a4464c1912504689575453b16b0a8996c197517e3448f88945c97841811f184989529d88916245cbb4a449c932cc20c4d8b10b12cccf01906f2a4499410c21522ac1621625490624c11254b42242ba8af4a413b51cb1594b30b319308913eada521fc658be1662c5850d112216f2245715e325690a095a15a388c915225a24c469a21563f8da1810449222a4599a258458a5228e2a95d5342544eca9136234908499a2152c29750549a25046d0d1166324a088611e11e51b2616e2f84a8a21fc2444b451cad5c4a082a43916e5982354d2fa4a4969a244a3e29a0671fc468b715b49c5049b0d128236893962136224b347c5794a1272c4224b309394a1fc559a22f44689b33d13)
(k 10 26 0x48842c89922458adae652a1633c58d3544c3144895618a97842c9128c42c28d5f2cca193b0578f24d52b1966886492b4c42264bc891965344ba5215744c51c2456b1a233c949162ec65943256888295130b31714ac10b51c5c5110c54a4af44c9d82cd0b2fc42c7f0cf4bc659a2429190bd85786291615e598ab34451cc9256898bb53c1692164e48b22e88850d174a4216489420498a5166214bf11217ea593d05f0754f45194b28458a1627ca189ea56688e1232a884d44d51345c08944c599312568b9924e40a5a162c5313246593b28644ca8ad61621925a49ca265454f0156488c94a452894a6a2c44e4cf44c8b94713d4c44e5510b34ec2ac55d1310a2fc578b31292349e8958913142255114a2c50b12932c244588f26883251746470a5a04acb30f63144992927a4bc51a9e096385131bc0b332429a8589aaa295a624ec3251912b444898e113519253ca185696944c65889a229488c91125258c8998a8b93901b51327254459a524ec56d2b1960f22262bc9312213d2a24447927e2cc5b975224478498fe11e2083a89ca264382dc64a7a0f24db0623a44c48a960da2722448911e32ca342c4ac9c8888b30aa575131391e4c51112529785ac2cc3a8a3644b1955544c083d0b227c6496122638496896a52444b1344a90c91650ca2d617517e5d8935a445d7927242d1110b3248f88f8fa488e1232169296196518af3328588318a10a42c17cbf11f44c3086d12e32c216489462e20fe4289329431479024c418f61b45f92f3145091314a28caf02f8910c48ea628831461423e89309142c890390c534a3c8a31062848d14a55a722c4d1028d1742c9e91f0489174c4b12b2116a8885a7207912e62851a62146528a1a8e10b12e5593124c564a889f2164c45191218a27242a7a2a22a2448c92c418c5e4629592ac58a3e689191c29681c2659620519762555132a61cb595d2261765753d0cb2c51128e24c858c923e4649c8054a8ab24f424c9b8a8a86858a307932c0ce5189b8a326d1f1c216942c498c544418aa682b66288d1462953908d5e48925a0c55345292d56426a9c8a55a5130cb4c447c88826d39276ac89c94a2ce9693f26297811241aa20ad893262a893e658a31c2444b1344a946ca085d818a958b323650ca3a5a32c5082ec45c6f1560de6596251c4995233d3113b12d2ea50c97a2e46ca0a3203c966648a94e41269ca260a14e42148f867a5a9588f8cf1132a4890a92c447c1623c86295247c1e4cf4ac4b423e51c469591e49e855224678b144c56c912ac03c92d224488a947cb4a262826795128c2ee4fcad9312a4a099668a1e08996643ca10a50ab11324c599421666791609316626c5593b11322ca15044ac44cb327646c7d08b16646d190a0859a3e4dd2b07932c9383e837a9e33d130a0a2624810a9596628c978ab1765041e50f1964581e55902cd7921e3c95122c51d4916eb591b0295131e48d87f16e49c2b25248d98a33c5dd2716e4582cc791f498aba2264a4678971291c4bc8898fe0f262927049d3b2ec214cb2368c8c212e2364583c86f2949892258893895a261ec9492f2a43144c44b8a524e27e8f936126678b102ba4188b2849d8710e6678898be09f44ca592f26e49cb123e1ec4bd1b09311a5292914325c47c912ac44c44cb128c19e2be8f89324ebf84d94b14a2dc33d271520d258c9394124c2a4ab44c09b1e4498ac91a1845483094a10a94a264bcc52cc09faa2598a525e4c41445593113f1c493a8e4a4b11311fc1048d13f244cb34521))
(br 132
(br 93
(br 145
(k 10 22 0x1591212ea554a697b464c384eca69963f84d43d12124e8c89d8fe262a6aca2ca26c5bcb30a30fe5fac21620672c43d2962fc0bd26c9b87a48858a4209b2c4b708da4217a265752da5042ca90ac21c5273422a4ac99111232458890a5ac6849d432362829b84d8c91069d833244a6849d751222da8db3e1654849d852819d21264af29a4fd7b0a18ac95e5cca08972da5987723659c65ca743c9505782c4908935bc9b15a0895bd3750c2ba548ce35a0ce2657f19e5f8574a495550cb68a1a9a2fe93a3624e3d85bc56a6e5b83d91b16e20c908bf136538fe17f2c49b85b2860c250c50d612d25558d1614c4a08ac9553065bca197924e5ccb18bead2504b282a44d8cf17ac68852f2b0a422e6564b393f1211ec50d7f14e4dcb19695ed1951c16c50d2113129a5d491049c91296c89810b4a8651cb1a821355a4cf94d4c424e17ea195929653d692ca5052125450c4c4b31432c459cba9732fe20c9109553d8714b09912119c1221c43c87d50c1e49926c950418af2fe53c50cbf14e4887a0b70ce4a97b19609b254a32a5610938f64d44d8a305f59c04624d4709b5544193f0d193b0896d49b6344c45b58d6e46149d94b5fd430a18cf59c5d4a184135e68d6f27e12e1524c85359f10449ca35fc10449d755cc5049d9432962b8b09066580a89913620ca717f28258c9a8485750d6624a0aaa2aab795927e2d2a68ba8a1991554a69312c693a6e3fa5214d5b4296b6ac2296a089f8a5856a7eb084ca82bd8588589065b85842c4834ec3325059f2d60a320d8d16b282bda7e8c8ae93b2962445f98d50c1b12c69485b89b4b4a1896a1e58896943584555195d51f1290914b41d5430a96049a8a1a622ea2ba0feba9694c4c697b093a6287898a962f66356125443ca59352d6a084ec411521f4568951121325283e84c8c20c244849c991525048c8829889d83d8a710698895282648a19722c64d89393729e43c49d312824d432c8face12e4d922518bd92d2860c2a082d912ac82aa29a9a92767c5e49bb1a4c51b1665fc6346344d49f13149c9119f17c49c9a8915fc264cf32c24e0be1d53767cbf91f19c59d4311f296302a197f5ec2cc5484f8b32e433c5fd270fe6594309f4ec4d85d53b14152d1f28c50c17d4c54d31293898a5a5050f2c55b)
(k 10 20 0x27e4c426a4fc5ba5265c4fd6514aa58b30b727c3256f14b56cb589f94b54c4a42b63a89f93114b49d512ce25d431535bc4fa2e16b484bb93f1512628b9592724b49aa1e33c15327c22ccf5d427e51b0629a4a54b12930a908a68ba996a184d55304f96f534b74dc48428d5330e19e9f96f2865fc9c82c55b2fe2d833d2117cb30730a313f16c20aa22cc17c9fa52146679212fc2fc54c770a30ac2ee4a8b91362a57312750c54c152ae94a234195271222ca272c69924642c4850166294b2a7eb0a42574488484731225ed6351c57442a860e228c2fca1a822445526428c192cf85b87f192a08ae93f07a588715640675ec5b0f650c184a32fc07f5849cab22b2a88516342fc9114708d0b75dcb79430b3614a50b325c4645656b1626e5512c653ca999518d4a5731615eca0a7e16667a4241859828e59a421c95b29a28629a1c8fe242534911462a628c908209592b629c485472cc36251a9a146678963265dc50d5b17414e28d4d2dd7547c1364fd63052aa2a994323e1192868f93519ebd8a98c19755fc9a88fa863f8b094d04f5ac20ca4a6a05994a5896733c184990309328f97508f922292a08a912c56c5289f906649468b8484830a190651890b6e54c50d8b02ba324c41744b4a520d5b151286b7890ae60a188cab6418eea385449094a12c9384c858aea564c926a16233e90898aa2a39661512329895929614e909275942e68c99e0ee0ee4b8908ada6245c2952d60c0c94b498ab61065286324e4d4b31210974645fcb75cc0fe51856519264cf1511754b49a820a4e594d692150ccb0511661216340e4a39664c8c91220c244871046495242259470ba2dd7504ca42504b90b9132a58a68534955d42eaa19662824c96224250c448c8ac25d4acb1610629aba8a5a72504ad0a315123259852b262dca747d0f4ec262a18b4a7e4dc5f5552da63425c488498a4aa64fca1ace1492454b15310e20cd0ad213e4fca34d459d390428ab2c5590b88cf8912153553432c0fecf8be92262c52b3e6583fb1a9f86594629ca185f8a516e2c64f98d4dc16227e3722c531244448a58aacf84fcbf17159c44b1a322ac8a488328d350c6ace5c4439910aa2e421457a9628cac8895a456ca1828d4d4dc112bea620894c41d4a1a4eb48548294bf58c64d674d44ec28d356351754452cac8bea9a24cb39391732ce9a95b13b2b24d54343c5cc0a35d44b1221622324a8a31525b8ae992a68b5aee1065299117114d5d4aca728f8ac826ebe96b2ca2fd310be92208332c4d98b2b228cb10ac90a634b2a3e9f971172a889f93205bae64dd51172bba420e24fc29a17eb188f93554cb108317d5355117750c544730610ea5e5691fc59c5451f15150d0f15308926e4a84d88350c5384aa3e3624fca18a19935a4bf1712c6a585f9514e4911830b9132528bd12e4ed2151d1b))
(k 10 21 0x162a98bf2ce0be49943051c7326c9a95b2321326786788f12926c5290f28e588948c92b62c4b784a8b151c879260b94a413251824eada5ea399e5fc24e2f95a02d91a67a1e09b4a43c99259a462ac52c4c8bd1270d152c5348b0688da66c2f96928e5543243254b14b51d230939922e55b1235bc9304f85b9162186d09f1ec558fe0c91d4458b92cd2914a1325ec9a826c90932938a51412b4534b119317b12756d2f2fe5c8b08811ec0f6af8cb93928e9393543c34427c369725599e06d26c2c53506d5bc10a48c9b55c56c5f04f2461364584daa6a38af94a12f26c3d88d33c234b329d1314d0259534fc529622ad5105895e0a74ec43c52c50d3b2c45799548c13c43c5cd572c54d123264b30ba83d1921b448937226538d11728d829a1696208da5e4d4a744c9311317a5582949a9170294cb1464d51b09a996465170cb2ac9f29611b56c9084ed8324252d3f156aa814a9a89aa622e6155294ad9062fe3192715b28d3b32ca788943c2628792124e59824298843c8b9462768d94a6589b15e24c558989272cd4313f14aa3962a8859853d6312226c89853d2352c478479311669d8a6abe33e9794622648ccb090a2652c4a95e04894691a7e18f1ec1fc5b8cb2447b0af16c90a264fc07532c68a462465b94619698889889992368578be2ac3449094b2864fca893119659889a5e4982e614659a266889127e604a891211315e0b32dc57a4ea386895628c11e919964fc1f85181c4c932ca3a6258a5221e2f45884ed4d2ccc68589224842e47f13e29c49c29cb10a721c9b0bd07f1ec498750da21e1029d8750fe0da4891b324528890c914e294b112312d204b913b50c6cc8d8918b108924653a76162a79272dc20cab28c1662b6a389119c5294d0b746c2cc2c4b70b724ca30d116e28c918fe27216e948af989534908a5966538ad8588992cc4ed4d0b348c96a1e89a3e548234a714b2421948b93b12a29a2b653832ca592129c459430750952c4b30a316224c7f12127c196539550f223c9b0b3224296598cb2dc57a5221e29a162b68368812ea8c9461665ba3e918ab2a44ec245b121e4849393f12315627c64a8e2dc2c54305894e57826ca914309b2acb104994e59ca193528c2a4b754465a3633c97))
(br 135
(k 10 24 0x1430cf06898a908c92625988f15b0ba538b10c9152296ad8648979393453d05c98a4984d53922e1514e541262678aca3229e4f44c9652ae2a44652f48416246468854a2ea889313118a2424e4cf4f41068b939062a7297ab655898867a429184186b46d2b047a464849c9461430992ac14249c9918a9082869c935344b333c2652d1262823142cc272a099e9084c8c556c2acd12e448824c6887f26a244a390a0d131448965484a7121087242254484c52cc5595228e0409412cc296ad8da9c923314519921234842869099e58a260894c44e429d1f2c259491013226a625849a91723e29d2d0cb4c44cb326a4dc9892ca5e4b091d18a47ca3aba54895ad2065962084208610e25848f9812d25487d14e1b55908b22e0d745c8d8cb13109522d6b0658a1a2e98aba548968a692253aa21e412b286a591d146564565350c532cb9246a08ad8919474b4146ad8b126a315410b167c56d9114752c5a5650ab9412c21dc504cb14e5c52d332604248612ba9e8a1a3e2d209d95298a5aac848c915d456c584634a956456c6591b26223ea3a9623615b29c50c6592718498a765193d4e4c904ac8b96214eac943544c089d93546c56430616e518599872fe28d592a6ad8116c19622b254aa21712a24194f51d3b1474d451d434b450c96ace0832a628cc8ab64fcb089da6246ca1aea5040410fa192504614ecb391b28c5052b4e51909f8723149685994f51ca1847d472628d816660c5e99659ca789da563148b23e2460fe27ccb2ce5ac51d430b3246a792b13b1472551f2646b88d94726232c4ecb313b4ac2bd2329ca912b5041064c84191624c2565cca5867aba458a584fa764c9960be2ba9daa653c1960c28c99e4fc4ba820952649384a9529188c92b0831192642e8a50fa9d88c93b18c2552324e598d72c40cb51c5953b2a61969186598a53ca18b2a5635ca92722728f9410991e4911230b396f4644646f065a864ec368e251c3152309da8632c7f50450428e504954644fcb30e223410e4298a24447ca188c99e368af24e4c8c998511946c12ea891f4ac3152329cb9484bb)
(k 10 22 0x2220c2518c926216727ea98288e620c5186b8a897e13ecd858ca9a962725fc57b062625f8bc851a72ba92329c2fc538fa888b10438a32162e24c4528c52fca70a727cc909a83c84495a12452ad214b5549b99f2e511088a92cc8ba8b12cebca2e05216e2ac5189b95ab483caf27092203250b262bc8538c208b5e4c524427c42c42cb92da26c6d17ab58628f22168c93217226422c9593905f8a18a29c8792e459cb895b06d28cba99236222251a6212b444445172c491137384ababa098af25ac992922763689da72544ae89102fd31244524224a4ae21462fd31071464a70518872446f042c6d4c4d09322b64c4b113913929c5f959162308c08f264829c910f25742b6b89354e48c8adaa248cb915b048a622fc528b91630cb49d5b5244c4c527a5451703c94956c9193110a28e1496347f146b78b48a327c5fc56d6f2445a4112b789a9722c44888b1fc1464493e13ebb9315440fe9197e2d29e9c29684fce111628e2f89fa225348c84394e2949c92314b17225448cb12622641492c46294b23e4e55d10e67cc9111292709224b41c2a88b116709ea6230648d1145c5753f0e15fc4c49927219227e8883792226e4e418519262a894e1c2089385511922924c93963db107f0b38c22445ad1126e538a513145c9189967c5444c93e11707f48d7f4b414e445392b24b48c89d97927258c4654d544588a547ca313d07f16f4c4e113e2bc26250d1131e222bf89f95b2fe70826d1127c4749895eae856ca725a5c835d1111145c4fc5fc9f8fe1362f9c21c25c88894ea888888b26e2225386593d13229d4918a4b45755932408317928ca994e116888b15451955c1966492328e5644c4a89c24e45e51908b30e12a8ba2210b09527a45c51992988ae852a2e5ad110a38fe7088883f95b27a45d3107f385231395342223f8d71372ce5e5192861ae70912b784749a9174c4a992349c9a90b22e50d1108ba624c93d15d1e414e889462561ae8b86f14e2fe3f9595442baa4844aea264e11392e45acac82514615b0ea889472a253a320d7256c391708595b29c95ad6222684ac96b232a88df8b957448d671321515fca39c236a7e0ee2228b81b4e11464488b13210e4d8c511129c9f0951110f6295172721bc2443d916264bc8b923257ad25484d92313711d17915154d3f29c4fc9904a885264a50628a712abca465494313f2d609960ca996313f152b5a8e1320a90da0e624c6109922d790995943884b5791e54718a544a50992c414ea8a6205649dafe58cb49652654716213eb594348d1913731229d110a88bf18a47d6b13f23e26e4e51129ca192206d12a48c4891d5ac3065c4438ab0bea889f8f62d28c84195312d5e44f94a28e4f52329ca197209f93209512359424626b1a2c4990e2a3875116185192224f4a18fa0a38cb15e0ca629325491d14e2ce55c629534c42760ea2549d8a72a54701e537286c4a7a9182c4a54444b8968369321e4b957521)))))))
(br 144
(br 107
(k 0 0 0x0)
(br 135
(k 0 0 0x0)
(br 141
(k 0 0 0x0)
(br 101
(k 0 0 0x0)
(br 142
(k 0 0 0x0)
(br 109
(k 7 20 0x3d83d95e14e8997eaf95b03f8bf2b615ec393157c2bc89942544a505797eaa8618a52fcb486495514e5084598a28c5ba9e1429885099a4b8244bf0a894298a9618a12256c57ca5a6229c52c97256226ab94269a162acdf26e4ec9191f)
(br 111
(br 133
(br 110
(k 0 0 0x0)
(br 104
(k 8 20 0x1ac534534b394e54c3fa8e2ec55d4319e4e461c5c857aaa4fc2dc20d471532e45489918751d2b28c498a3922106aa85c976918264348b92bc3e88a9224fcc908b08b2fc8d07510e2dc64942029c931723d8432bc678bb0af244b506795b2bc9b1231764fd4b53c48c0fa1692f4c792d20d231421232bc4896a52c2bc0ac8d29195e4b57f15915e2ecb92fc1794b59529a4da8e32a2fc918bd1230b50992fc54a8e0d62a44d94d2dcaf042a5a2d4b94ac15e16eb997e29650a72988a393f0c3a8e648a3ab6144575152e605797e36abe2d4988cf01592457f17cbf2b61266484885f95b2bca705595e5da4605fa8e9f84895b48c5d93152d2711115f15907b126afa7e2d28a99227e4c464a961924fc98a5a262324bb03495211613f29a53abe53d2b1436a420d9b019cc922c4acb724ebf87d0af07e4986493127e488bb48d13)
(br 95
(k 10 23 0x2bc3905f0e45293f15e45434d7115f0a24585289744452d294e44e55914d05122224959252a486d2444c43b9322aa48c0ec4c4938be50847c4c54b2444c94e2564e49695929229244491922898960394e434c3d869a5226230c48d1322c4c46197a246638952840ee0f61bc62916294948992845782951126c284c3124670a512b1311d425444d31095294269150a527e2fa7222625452ad21222944c94e2724ad29284115244aa8a528498a9214aac8b212a1220d32969c89ca622464c52b29ca10888a54e41d49c9325e4aca2615f4f4bca920a31a65289c8be5c4369235fc24e4a891057d6953cbc8992964b44e5770bd4c4a705093127e50d5f524aca8e3489c89fa9e4a48312b0a1244418a304ca9e24c368972bc25444c254690be1f42452328527097564122509360952843f95912b44ca51e45d89e86122a0531a63d8a38da0351ad230919a64b8618d324625c5705b8f68993f24424491a562561dc4fc8a91609b1b4910ab116cf8a512e5389f8d31232e24e41b4458bd5541fcc30773348992214e14eb492d4ac4b0870a1ab25454712349c2642e69395e5248892d22c0fd1314d1dcbb096ace0fe4b83b96e4fc07e5b85a53925648caa92e08b48caf87b15e0fd4710e15c5da9e44c10e2ac6d0f62941dd110852f4a720c09614e969510c2958950fe5245e89e8a70a3a5a308b520c2d421457a5a5d85a9222e24542583f86b0c22944a8b250a625c88a8578a49162ce5252d23e5c85791f24429c8a8c318c4d85c94a17248c8a8a72fe4fc7701b53f47c084af3345fc5b89704592326657822ccd284a708314b29c910a126c2bca513f15e6188a969524256458508af4541b52314a2529f972a78284164a712226c5f1a31ec2ec1dca729422c164a74544f49fb2214729c4d0b9a4629c5293f2e41269f9290ee2be8aa92938334a729263861c630a214226c538c39223a8bb89594e4c8b709931c4f57144cc9)
(k 10 24 0x8f99226c2be5785797f29214eaf94a1064891f0a10a70af2a44bcc92945d852ab219225250879245230ad91ea5861936a7864a5a0af28e54959025453b1254a5a52c489711765249ca62055d2b19250864a3ea795917629c284262509022448f9592bc889a613129a5c4a5891ad2509492b218655c15452c9114a538b72e2648a4a720c92445e89514615e508488a129cd344c2442be5285515b26440830d5f5641dc2b6af91e17c5392211eb981dd3f0a529d4b0a526c26c56499352284ca981102b49929385a496896a8e192a58b710e25c29c358c912a558b526c4b44b84192312e5384ba860993242526492e4d84d92d0c923e454a8a86614c30b3a8625a8f95f5cc770970a30a728e55c8329a544539552145a8359861652b2ee9193908d0a3aa2419672ec11e51d235cc16a116186958a705baca5195925242810d4768c214579765dd230b2a56af9395a428c4ac2644444c946244851292dcd18959865dd23272508218a8a461e445a9606312327e2845914a2646191624630c3d87952c5b822c4084ba965383191e5192b15b47c294bb3240a514e4c98332425c27e6495152d2928e2dc4385a571554a68cf26c244919551490ee2be23c9717a3185e8af1ec25c25c64ae68f8b492306b2d231857abe958368508a525cc30a708f1dccf04094e4ac8704395e5d829d1f1222522c852a9610c5a47f0a748cb996e69a9e29603b94929cd34e44f45454f292a38a597626c28e508b5176176c789b4ac0be9e8664ba9950595e5471471714f4a894e3152b2b22b22d4bb4b5311550770ad98a4d85b8888a11fc26c51c8b29d4f0a347cc90c3136468649232ac244204c92d414e186af992958919769380a529c4691630c5ba462465a8a686790608322d23554186919152442ae91a9615e55c5a8aba5a5d8aa8bb5c41e5390af14e13f20c2bd5723e5cd390b706d29cab8a54ac1ec9593d14648829c3f19e5d9a60b98a34ac4d8b52e234c2f44ca723d84394a09b1ac9122a50818c4c9231ac30d7709906b09b2647b19d2463184f4a4abe8a99f14a53831857ca32e24099f2e630d271762dcc944cb9))))
(k 9 25 0x1190c6aa65c49c85ca8609b2965cc64972176325194bcd328e3445c42452f0b7294ab8b34bcb095127e5ad2b2a64b49b89b85dcc50c91b52f12f2fc2952b19e2ee599a6252a395542425e618a586196b4bd432b625ea98a98f617230cbb0464c31192dd2f2aa5aca992d4ac34c554c314a50cb995b2d62aaa9a9a2324b54753c30c4fca797233c30d770d33351147c14b17656c9f85b99e54c969551555342dc889668f92b26e57ca392953d3326209b8cf444a391929a8f884a864bd2728248c0a32fca68991722baaa8a78688b90a724e57a7a2625555704ca7a9686897a5d853817557d2d654a094d33a1894fd652e69e898aae17655c5e98e195594a995f4dd2b0af132324af8a0a562b2968a09592f4264af8d30418b94ac498bb14225a24cc917e1e94d0a785bb36a0ab60c74ac1469596e49c5305c9763faca0834b4578c312615e5d8d3063a5650893b520f22458d0a52b65345c9929e98a0b324e254698dd2ec4f85d9722b6b599e19204caae53cb0a56256699a961c4ac5c89589322c53051a561d44997f1ba3487f12b56c29a9594326ecd8af8cf17a1e468b1a0acaee634c924434cba89ba561fc9f068ab61fc3385355b3245e8d32ed1548c2cc5c8dd18648c5e81223252313624c0452e55f2921f8bb0bf27e56c598ea4e42e49f05996eb8a7a27a57c8717a5383249c9265c45d96b0a312614e59abe375330529522926a413eb881f92648c5c4c32942a4753244cc3253d1a69c864b022b64e55904e46d324918af9a62cc6e8bd2e4c505c5772dc599551762aaa983d90e2b254caa92652cb5a3e14e1392cc3a85c94e5a8811363142ec9c9a2374cf44513))
(k 0 0 0x0))))))))
(br 142
(br 110
(k 0 0 0x0)
(br 156
(k 0 0 0x0)
(br 90
(k 0 0 0x0)
(br 107
(k 4 8 0x384a0a366094b15e4fc6390f)
(br 112
(br 132
(k 10 22 0x19ace92905ed6917a584ad9672524cd2f04490e4f9760cd146a384bc5ed691661fc4782245128d472ec465331474a58f0c31464642ed496044a466a761190cd2b53309f2ec949962be4bc5495b11e315571291294ec4ecb334c4dc668498b109796212e4996f2be949a622432cc312953c52c658148cb0eeb494f286214a683d2ba949194bca49760d994b4bc25ccb182524bb18655cc50b11460618a4a465d8b35a4668a914629a8ca5e12e48cb9a6625ea58334bd2961fc9327655d472a22a22cc19a998999a629e5daaa1762aa2ec935a42ec5353325eb78a898a14919a2f4abad2162bea8e17a6446585a55f11e53c979a694818231458a92a3a321663147949cb70ab8a68aa99151cb131a5a4518aa99a939790a69a648c5188c82cd5114648ca68b124c334a749c5a48913b16224ca0982998ae94931424c5382553b30465a5226a25e2cca194d093982518938b32c691a8e52c65816c599256841a9265d97e0baa664a42b424cbf18621c56c54456d332c42fd695d425258b223d9a629c4494718a0a682dd695d4a71061e4c69252f429d5b1693146888517e5d8ad8b484dd352f458a8e4ec6599a09308b1961263b8852dab98a9ab65d846456d470b119a558b716b2ea29ca08795a451c4cd354bc2b54d2ec5a4669861125f97a4ecab8ad8ada5251c589524b82ae4cc932fc314998aaa9a5bc585472b69d8bd0a729a2fcbb12930cc143c16260821e5f854a8e1e42fc974ec659374cc4ed2f10e52448c9990f0f24dc48c26cc10cb4cc5e54717e152c18a88e643cb10919473052f55c2ae5f97525e12f6054912f32d1b1490cb4bc26885024a92b489aa6614f2fc9315110a2fc498ad99658c958b61962f658a6e11b5cc97a1e5d855c4ed4f2c455d3710e29ea489313b292979a60991a646c9ba924cc4d50f0498bc95a2cd3709343c9784aca751c1ecc18c1a8254c9595126a51c5a52f1dc29d7f12521e4bd991350f64bccca92ab856c4b88b55cb185854128e23cbfade5442aaa3a6615734c20d330e2a794905bc9714134d5728e2cd3724a4bd3b334cf)
(br 135
(k 9 20 0x4aa6258858a524bc4ec409572d689850557051282194aba6225e2c4898a8996678bd2ec142678b11ec4b812a5352905dd2925c504494975e42e694ab65d85d952a892219e16d15244c244d324d731350c1ab659c59ccf29644c5448d8cf51c4a9522845f8c555c08b29ca92f41ec1761763b89515a989523144cc9711333ccb0bb18a2fc55ccf1e5690898b911e5d85c99e34c4cc2d289a8e50ca797e49c3882fc2155116e1125397634c2244999e05f97658c8994e12a6782fccf6d47712563434c464bf2c433c92961127544c555c19ea88a322652c2c44f88c88912e4bca899e23c14e6792aba80faaa912306b9b0a5b44aa522529894d0b125216f214aa99e4c55114f2a2554a6a6614e2c2949196045045dcd2aa2c697e25231a29d75155544c304cb12312a08a8a522e48c98a9d8618b48c0a5219c5d9125445b8771625e9820ce9572824ed3129cae84b829c9712646c2f57551c751190f23685489a1ec6082a4264548c125ca76340d2464a71841192825682a94e1e4bb0bb2f49d8a105a4bd29cc32242248c8a92c42ec2aca70a19965b9530cb1829d8659422322eab48a5a622ecbf4cc232584a084b8950d324c1dc8d8bf5bd571321475e5691625684c89a0971763b87910e16e5484c8a91821e4319262d8b48a92323484c833aae13b1623b9822b63183b9522762dc2dcd30ce18c9329c604112264a75a4c490a0bca62554ad01ccd3464951622a41629d84d0932256110ab9846c5f8c322458895095464a133ccd)
(k 10 19 0xab9765989526624c9709314256811e2d8baa5e28c4587f224488ad13225e19c6086f1662763b897ad223c1bc931492845243053d4645a45a4ad8de5d42a55111923cbd30c4642f4978772244caae53823c5482e8fe0ea4b8598a91169783f84c8a923247842a5e2a245a4607f22c4b98f1eca702d89122c998b10b30389165887b031a462cc589511947f0a923223c339262ec558972dccb029d33224b39612aa21c65ad24ec4c8438b324c2244cb321e5511694641668c855ca71965cc59ad29e8b4a9214e15624d490c1214659762c22d22d2a38a3a564f5730b49326584ca768597e25e25e2ba9d9821423c86090a1824884ecb312f29ccd0bb19aa78498a11824c4428b91520a15855d2522aeb4854842ad24a41a5191829784f5574dc25ea19692ba2f29d957444cf0549662e4428548b9285510214cf1423493110212f464c114f4a44bcb90cf097304791225f81a5491494a4ad825cb713e11e27c1bc47abe1669794e2d224c5d95b14eae85b89f1b412a5996911e12e498f65484649706f2665a4a70b11669e893059a2e5d8588da051966284b11ec2a50b0a71261e48c97e668b08b0a52a681345893d2fc1344295225414e5496617e3c85385f9764cd1909d8b35543c84a97e5a52905384990b4cd512d252419d291491ac5d97260a4e698628a49691575dc508cb45c1965d9471120ad1314bc8b89b9a25d92729228258898aea2b622e5d96726651d512dc2ae498a12222a25d9490d326a28e9b95f147574575811695d51305d869aa22547710a32cb106519634c508794bccf2a445c9194d2fc4cc4d825c0f48b936a48a89410bd45c8914949c4c8a90bd2cc5c9761722dcc30b688554428e5a5172825bc93a920951623ba7a292534931692ba889332fc17e12a2ba588ee0b167c8525eab89b92f12653ca38a388912a8995b12f226628a397e262494a7aa20ee9ea9214f4bc959430c24dc6293127a60451d51444cf3045bc5b8af99604d8ad146378bd1968b8a494f06f224b71172642b6a49314bcbb1372825444ca6609bb0209194f50426c656341a4b31b5490f203c92a4f4a4af62fc56a220b2304498951522f20e65f8f21764c84d8951524483886d0f22824a84bc6d5245d83c86e598d4824c895e4888992b5570b10568b12244caae0ad08930c5b2a455d8d2840498bb53d510f26044f54155c0aeaf25449a8f2dc8691822145697d4442a4a14cccf3351b)))
(k 0 0 0x0))))))
(br 88
(br 90
(k 0 0 0x0)
(br 99
(k 0 0 0x0)
(br 87
(k 0 0 0x0)
(br 109
(k 0 0 0x0)
(br 112
(br 105
(br 132
(k 8 14 0x17715a9794d2d654c256a889315129d350b898d2aa5b92b4ec16e26d2f2ec09a5faca2ba0cb16f2cd5517e634b729a16e17a95895a6e4cd774a42aa9494d09494e166534bf1469d84a53b5945355f1762921494eca785fabea689d96646460a662e22b44ccbb4bd2709f2bead84bc5b97ea695f2a62b4224a70ad14ead84f83594e4bcc14cc32c32cb706d12f534bf17729a6089790e112ad8494a50cb53496860ab653a5225213e5f44a5415344a45f92b4ed5143c26e0b2aae2d93312e97a7608953c4f8a70b614e5686915717b56c949334dd2d01fcb312ea788d9372b41ecab93629c25a9b9295ec7709595729c3f90a0a52b44b422c22d5d4ec4389f29c12d05ba5ea094d574a715d2a48543ccf)
(br 150
(br 84
(k 7 13 0x112978bba2e4fd5516f05ba5e3055529c29c99a562ec26ead93f13329c9f03794e4ac4f9362562ec21d2b1d57b45c5b814cbb1dc8908b0b721c3da662144b8a489fa565383693e6784bcb7062551584ac8c5a5265ca712f33d0f1370a4982a896521633cdd)
(k 10 27 0x49c56c8508b04512f2fc8515a194518710b2c09120944f42a2448ae0ee858831ba488458bd0f41662fc8903faa2b28711510e42fc9109f97e49d0b025c772241f88533c6d0a506d4fc6e83699e18827e5f8832b6c884894e216988c213d21650443d331741747714111425c6513e2f4c113d6c431a6090a5644ec4eccf21619a4dd170539a363468555304988dd544890621858904195b244368cf1ba2845bc20c2fc43ccd3426789e922216c5ab215a26c5192f24e43c498bf16e368c103b93715b2145051b24e2441b5255649e825d8d30427660aaaa891221699819a20c9589f10ac4912988691240b34ec8b95324e5dc6e90f5443f866a825c45ec5190f0a895b15a25c9791208916c190e20c42fd0b1b40da1887a27a29c224bf0ad43c56d511ba4883f95b2155910f24e0da5f8c22764f44dc9ea2e5049990b2ea608608b391b0834f492aa20b70ac668a10e21069e83f99e0ad25e24e8d9123684f8cf18431a5090aac86926624893a62ec82987f27e504988669332162481b50b0418771b4cf067c6d33cc690b14607733c42c6d1462491217e21e20c95892428ab9712b646c66aa20ad33c615645446915d31a5d4b88a0a66594a8982e485389f8658b342c29d5b21e21e42c2249e9225d8568890ee67833c5b89320c26e36b162f5510a71814bc8556434820d510831ba28d0f17662c9990b2ea60854425e53a4e45c4d91243c15a564599126799a0c5aa2608a095120c9997527a42c16e9e8dd13d56c49d0b12719e43ccd26210438ab212f2fc8505f9124bc25ccf1b434892dc83f8124b899e66817e3b95742c6e83687733c0921b4cf0cf42c38887a2637433c4286d13b43d5b0bf13637491225590851a442d3366417e42853ccf25e41841ae21062c93d052ac65045b90b3042d6b195129e2169382fd0b14e2949a93d45c5c445cbf2dc26c659ba48848897a7a56c8b8cf0cfa2e2369a9410b74bc5c53d12f56c4cc368c133c24ca32242945fcb88da33c4ccb194f2aa29c8517309b3749113319e5f893ab622e26697a7a2493e0a5126368830fe22e0971b4998a514c14d7b2ae2dc890e20f40b242cbf1ba2dc910a50dd2243a8710a4294448dd0e21c82cc893342a66090a5da920a543c4884292e15b2155515513c56825ccf14e2445f8ad2242fc29c891362b41912f1121485f8d21642fc48832c910a61a47718c2442fc8912e1126784b96e29421e9f8cf1591d44b8ad12449c16cb764c8b15b11717e4897a2cc13e59858c890d221431a3b8692b4cf0b59765f85996e0a52dc5f85699e878da0978b25f82945929ce08134bf21459871184106b18448a533c5989789624c1fc599172dc9381dca724427c59d3f25e5f86784997e5d82ea4494e53cb9844ac2879829482fc6590b2b63685699e2cc5384b81c4854a452c429612ae21e9fb3216ec993105b8ad4bc5093f14e1844a5272a6ad93d0bf0c285820d9909a678d88388ad136369550f4190970a756c598cf0c4664998858c21fc4ac5d8ad12e20c528890fe67825db127a1842ec9e90b22c2dd3317a0c90f33433c458a306d2944989709ea2e4f83696613e5b92700c90a13e2ec8914e5f81ac9393129c368aa912879828c806958c5d82689726c438b333c9384284d4948d22945d92e21c3aa2e4ac10a25cbb1121ec4d8ad2fc5b85b9460a32dc5fa1e36815a678bb2561d45b8a31b416e36a4e12e5f8a718c19e58c10b19e5d90e4ac598972944dc5f95a28c6d0ea29c498c225614a87816c5fa1e45c4b90b02f21c43c8b90b58c14d2b21429c29ccf12e1b43d0a516425c1e8510a54cc2c8890e21344d8930a543c3f9760958da518a71d4569162f4b9))
(k 9 18 0x1dc438854fcaf9124cca494e25c4f99e10a41895a4e2ec0895553b2561763b96619e4d81644a4770a65b8a727a6583229885b8ca6589991225c49c4950f37407b32d0f1ba4fc4b92a0254a71dc4f856cab94e1ec8943ca499e0b9aaa25d272565986793602ed3f2fd290895642569faf205b9962f41125ba769486595227e5357943c26a4a53f16e8b8929ba04f97e53c8baee1269f8659baa4922a8813e4889f8a945d5125e054a822f2a6aa24bcb709b33d1b09fa92cf92f2ae5389516629255cbf0bb1b49582249128c29c5f8b327c27c2162dcbf09796e4f93719e428928bf2322769392612649d2b1490cf12c691312f53313b05ba762f44a86f166979060912568b9370a09335249f0b349ca681524d97627ccf09590a9791946c4ed2922e4bcabaea2a45d4850891191194a5752822a53115108b975225791654644ecbaa525f8bc89da52b984c4a72a22ec5488c9291524ab322a229c4ab1a252226c492514e2a5810953745ea1e6089997530227a2cccb4cc2ec8517a28495a5e04cd552dc48a5e4ad3b056a32a084ed272a653c9891942c2dc93a6e2328b81122a5171594d49da4e1fc67aa214108ca4e5255529c8b89b0fe24e568524b190b0da9392e24e5da7e0cb1bc8b8a112f08ca7e2cc3f29c4bc7f52c2444d8b31421265681123b95a136a49330ea4bc3488533c26c5e8a14ad1b09a94e00563baca4bc890d2464a71422943699e32c0ee4989122e21cbb43ccd)))
(br 102
(k 9 19 0x147262ab87904d898a928d87f11212228d2d1dc9382f92621451c05b1161345f15a2451b294548a721297896a2e5b84bd2d1fc05489948c7f29c14e3f9221168d8a30a721c4c51717617629c3f88b17d2709124e2b53f32c3040b2938bb32c2dd091464fc8f03b81dd5707516c224a30da5989792d1124d89910a8b9332124b84b4a710628c58d3f0fe23c1195051b14725a46425d091dc2944199623cbb05f1765e829ccb4cc262a386d14a45c5b95228e50a1e018c3a86e2a42d9364ad572662141062d825c5b106a3815551d3322c9f94e2669581b9761fc1761521063c8ca1344c91b26c448ee17647855d471334ac9f942968398da0890f25d85b0224bb16c1164d8a49522ed331594ac1d4448fe968a1052a662848c9065981b84d9061240836649b041a7699859a5e46c5b05b4ac26e2d976136052a5e4dcbb524ab93b07126e4b8aba560bb5251b08329c7704589729c4cc83256348225332150903f826c1ec9746d570972ec218ee25e998a10479764fc0c455c490ab8622d91b1dc2248ca669695a0890891130aea124b483214548ee538a108518c20c8708308c906328508e22241ecad0772ac4383b8e64cc970772dc1dc5b8da0a51dcbb43ccf)
(br 93
(k 10 24 0x21426e6894115b2b45c8dd5444a57505f8b91ba26a689315441e45f8ee0d12a48b2ea465570750774fc9298726224e1262f8dd262a886e8861ba2a48b2326586e97a22656d51344478410a2302c48711590c46586114a0e456c18a3211225c1c48b2e427c9585055b08f51c194990972e425d193445dc5442690e5f85c93f1444ac5f8b71065284a48c951744dd9962260991942e9a20e66599e3c81dccf133224418a510e5485c919085172a09994c4464ac833c21c996642dd812b4a889b8f22b2418a925204125c679192240fc978a0a4a19e898cb13f464bf0970972dc558438891412644599e14654d17344294564bb843a262accf22e0e64f84390628c10e4192e5c83088b15227c28d17086988da37412eb0821d5b27e0be5f84ba6e23c294cb4a42f42242c8da16e5282d99628e5fab20b6548dd2452d08712e4dc9385496e1ae0cf136688d72a42fc5b9263b88789a2462dca68d707f33c598b906895211667aba0de33d3132c16e33ccb12e2fca487d0d12243c8ab0ab8cf3448b94d2922fc38aba35c5c90a2f48c8156c48d72245689110f2a45f42cd47112688369722b69a8548bf1776246b84c8b32266242646ba66678678a7a2e91851d8d14629e878bf09910e1e4c489733c6b972a08112aba2e43c1b46651750450436972988368cf043a824d45f81b541132268971265c82685c8da09ac487717a4486655b4c448ae2056ab6c68132a093515b12e978da10e3f89eac6678c792226a9389794616e9b8ad94f15b63c33d3526e4c4a3a1eac88b8b71ae0cb099134518a9972a886b95b2a41ae54557126b785f523152a38da15235d330750b20ea13e5489a2e43887a09417e8b8872b62b65b8d706d06d2641dc7f33c3102258d2fc5444489bb02678a8aae28c5b8ab9ae2a48518f22e1645b95b245490c685954f2922f5334bc1332a6b69592ae67a8e21451867a1e4c493a3296a360a94cc5f86783896e20c4ccbf0f22a46d1460650912fc248830ab13e44a9215117eab8f22a48c8ee18f4b50f09f16c0dc39826ada2a62f83985f4cc46d2714744c8504f8bf1dcb31251231362cd1b24e4a48593716e4988f12d2326b8bd1ba608918a696512312246d3f28225a2148992309a97a8e25e32c9182fa7e28e48c574a427c688a392650c9682245990e09aa3a5e32d3302952f2326589b0d110a4483e9821225696e10a25e5f8978ee13e488a325c56c51d650ad11327d2d10a09f294cb0a52a45549a91903292e2ba5553f26a2dd2d19668a1e28e2ea494a097b14107507516d7b4bc9582d82da529b84c89a0b65ed3f0d12152d12f67c2483044d8fe22c1dca907f1240ee549664dd490751134fc3f854ace0a54a53707f0dc16c4932c32c688528cb15b15c4ca2620c56a1e26a2146589ba360b64fc9494d196b292309a97e44c8c9230c620c548891362cd4912d4942fc51c598ad4b421c4f89932c214974bd3333c4b451d352a225e4b41ea5212225a4495a534608cb2f509)
(k 9 25 0x12b0fe9f8458b787722c850a725c25c3b03e94e278458b210a53ad622c3c89714a4f84f8da0f20a18964289729c2091213e2945f20c25c4ac8b097116538c607f26242a2687828e5f452a760b696816c4286929d0922c2c805b12ca720c4b95d14a4fa6627e4784f92b05b256999362321165392a13e2148782943c93e13e4491921e9683b92a8d82555512f46c22c22c24c574fc2147712e2554714711b1472362dca0a668482d88509746c3ba5e4f88d812c6792908b245094fc46d334ac13ea48488e64c43da2e25a16e16e4f9175249884aa56464590b705d14e1dc2548b07b4b44283d8be3185049514e252a38254a695728625c25d7f16c4a53116f4ac96a76116179262664a4214ab94e2c69692f10c55c17c934942964c53b25e08b2dc98a52276a395744c0ee429932ad0f2fc28255c851714b48c9ae0968b6c695713f22c3f9332cc1cc5242e2a3a124a491256151252a68948c6093225332e625a8983ba4a8790b1ae09659a4e1131ec318ab93609f56c1cc27d332945392309b05392e2d86d0651fc2aa5cc504ab89f51c9b10a9983aa3623c30a4f9962361d4d111b4ac25a4483994e18c1dc538b7116264b999614e99a1e67853832a1e93848cb714e4aa1204587f33c8d83fac621c47822ccf29c1fd2712e8492b2cc6b9520773044b89f22e29c558b30d143ca3))))
(k 0 0 0x0))))))
(br 113
(br 111
(k 10 20 0x4d8794b49395b0a31ecb512f10e52c5089f344254a713315724e5e453888aaa58d2f2cc17112d2bca32965a9654ac19c4f92b2ca24459952097a229c899ae25544b54b544548969425d44444d2e25345781f4a1097295651114bd2b1651554b49ca7e12b25aa595727e8c82ca508b514a2344aa56225272dc2560ea9692a2969395930c4b44985f8bb2562965b87b2a614b2852d51c1b14b4ae987256a391960c4ac489565dc6782bc68a5a1f4b989113615e5a8a5181524a5a9e2c62a45a8a592e2562d5270b5564284ca9594f44885793f05b0d61065a8488fea597325a5f812949c9f95152c4baa660cb5850a5a5dcab1611762da5089f96355499810ea3ac65ac831612aa544b5a568c98612730c968931a22724acb7095061ad64a54b25a5f85daee33c584a8a8e84a3e18622c1ad0907629452c4b17a2bc61c08e578a717e152254c314a4248b0b28a54f430ca8ab22da9885fa12bd82589695f2526184597ea5a8e0d64f56b0c32ac2bc2bd5f17e0972be3a9862ee3189908305797ea094b25a8486197a09527a4bcaf2ad5512d14f28e504af04b8b725452cbf3226193d25e14a2bc509110bf4b4a785f8488d655d4b16d4bd311472ae4b4264bf1611a25551f0b09315d4af4252b0bf12917e5281523a95e49c9885117a2ac4ca5e28e49c0ae48a5e1dc49d4b0991cc264bf1ac24e52812260c6353c204b728e0c6938a797a2ac4c95e4a8558968ea2645f87710a47c5954b4242546e8a393d20cc32ed230a696e4b42dc4bcaf10e9595914b58c67814e5794b1465a8ea2ac2d4bd0af51c4bd391810d2544bf02bcb512b23e5f8d30832dc9494b53c9105f86310e2dd4f1565289693625e16aa38948b5132b8851ac648c14696a560b54b44f5232bc28425a9c92b0a7284a386d2942c6a48524a1444919225f89c99e2da51ca883d2ea2bebe8b517d2bc4e57314748c9697a988b185296a1495c4a384d08715e15e5385392209a0761ac53922a4abe5f857c21c57942264bf0ce26d6913f09517e17a2bca14e42bc730d11025a85f85797aa38a5051cb716a508508f22343025097e2c83389c8d12d4679369682f53148c2dca39ba9385b8106a59230ea1f42697e5a826420cb52fc559236440f4288b5246be96908f8af2fcac8ab2c244453d2326aaa85589514b48ca9095159156918e237451d2d12713d14759c17443a569689692a2ceaa94f16a374555230af2920af254a59232524882696a25c9897e5085786b12a3748130d0b)
(br 105
(br 147
(br 100
(k 8 17 0x12a28c9f8a4a7a1564f45191114a2f84b46d2aea7891174348a306089145c6f27624c5592303a9468580e2559220de608a91264a87d09115d2ca184c12721828a86096a5284b49da2e48d091311b44d92b17557c2ae9c94360c5a51527a2be998449464ec4b51945c4790e102246ab85a8911153054926246c88a2653810e13c2cd2f46c8594e11e9985094f12f5242449c94e8983695704394e488e608927a4382f9224551718d05f27a9695d0f213460915114244272488d20ab45c770874444e513087122398de113224b507911144c5a8fa12663496915424b7)
(k 10 22 0x10e4ed1712942c29449aa253425e25c1269eaba5389e9292fa444bf3044b4af046d172fd091132ac49445c85a522e69e8164a711e1f4a9a120faa881f4a114e3b8a893d11e31818d2d142534369120c61dc4492d22e11250d1b14d2a25392a5b82849296e24a968af2f42fc0ec53896a6252d0b0af1acb505783e96a5e88b22e1dc2aca7045c6f28c9294f2ba25a4382543b88b204a707d2bc19ca112d24c0de19c508af42c4ed172d4bf09d97e17e8ba122a414e9e8770a745c8882048894ea8853a5224cc105097e24c4d83789529c578a91564bac60af29a678af90e067b1e578b518231a5e94b2ae19e538bf44c266678bf5dc4b4930cf14f14b5dd1314f2eeac92d0a594d2624d51b0b292289abe5b889a2229a9d95302bd5f16a5385393165496896a4a24a3149729e27629ac392525a25a5a97e29e25a9299e25a4f4b742c4c4a689d8b09511434c4a5063534544792fc0f25f92529a4eca30950a316e5f82f94a17e2be6094e13c57c6f4f427aa88ababeb784a8bf25aa780bf55d694f51310933d174ac25a859570bf1534b49da2e22289812653aa22a24b84a94a14e948ab31a2a43088904529a16c5382248746c5fc2244342c27a44c5a4a714aa484a8a893d25243a5a2365e8de0662625385e12a3e8a112f13f42c9691e5b89289317a5781e52f08944cb51730a692f2762d829430a2e43a362363d8a89532769593d25214e24c8b0770b50b429c5092a14e458bd0953725744342cbf2446d4104a48538b516650b42091204204bf18ac884084dae6b097104109117ec08b30c23145e82d58d0cf2142189b0433023e8ae897a26d08dd2842f4598cf0912d462ae21bab0ab22122164896124c166548910a72fc22e61d8d2f45a4c5444750a70bd2bc2365b8cf22444cc52520af2f42bcb50ee24c33c9d91e2ac2d4a705396a2543b89145c424c517307b15e24d1b11322c9492b27a5f8b716c44c2842268b91224433c610932bcb517a2266088b98a14e44c9597e22e9493d58c2445088d97e2ac0a72dd2f44c2bccf09129e5e85098a16e6089588b4cc17e9585fa3622c558c492a16e608958ab10a5e89d94626c62a2e4381425396e2bc4a87d29e2f418d1d4af023c812bc498c2142529292d42525a8d205f85fabe5292d2e25a91214224a29c8b89696e1997308908944c3086b24a5a85a9024885a85095e142644b70915c4b08510bf16a604610af16e2448107d10e679111e42e628d3d2ae3145a982858b21530bd2d49995e1ec458a31362168d8a992625c284ab11b4ec53d1710b15e44c45d3333c214b31225783a96a30446cbd0f6122498928b514e15e9789b23c29cab14f25c53cbaaa625e14e37a2e0488b52bc888bd42c9597e15e1a45e9a11265642d499942266888b39812928991733d6901f5175cc848af0b9a16a9855d0b44c998438af22214e4885093d252b99512ac4f52b17346cb705494610b2fc2ea5ba2e3049111714e152928b624a45d5704095e4d48d96a15e4d89da1296859d3b2b66e8ce9c81365294b11e254970972cc548ab0b61dc5a92f04aa7e2664442624382f05b29407e968ba8b9234bc4784388d88a92d4bca52462d46f11118255837897a2e8994e25a1822d4558a52140593043888905929444ca9214a70489092141f9691094cc5292a0ee0a94bca707723d5709995206d2149994e152448b50b553421c950e11dc4d04092a11e4f4978952a438440a9212a3b8b516c25a528a72268896e0608da0e112a2243ca2e2d829d17444a51112cc21c244951dc22e5392329a2cc2453b2d4bf0b72262542ac870a91564488b22e3145989b2f40b711e99a124543683a93b29a12a4386f204102379250812e2445692ae1849c98a2f446c9184394e266558b71134242995203b90e8d88f1232dc5589ca26374912bcbb))
(br 139
(br 132
(k 9 19 0x2729892925a25a4d9632762bec781f53b14e54ca18b75fc4ec3d88b27c09720c554a7304488ab1660b25b85b95232421cc513e29c5b10e5390a10e3b8538d22446282f95214e4d8a315619220448837982214628438912ec971711220e42452909a10aa884285db0228c810871223b89c9291222084a487304b70bb25a3aa429571460abb6e28c852cc6284296e4f92aba84f84e45b8de3145d83799212d2d22acab8a318a5e45b92a21c6493e0be548b55d4cb0a518a28c2ec6086910a1dc5197b25409e4a82147f14a2364acab8a312b57c8703790aa798232ca70538d21024d99e12a21ca909d96b33cb50c6992096184952ae33c2a4c510a0bb21c790a928c5a93e08925421c4289c8b6266b5a5a10aab84287b1a412e438a50fa358428f20fe27c398ee09614a438a932c5196eb384585549694a0c52953931e9d89c8b1a624a42d6a4943236489230b5a722364b9234ec2aabc83996a28c50d6509e4a4591a44e41a53b4ac1574e52d28648c4e53b13b4ac4d0b512b07f4b45b2ec2049f09f0a725c28c1cc95176154890c217627c46c3692a5745189724428c4f8f212e4684a8439022345989709128cc10a33147703688727c244244244612544ec53129151185711391a43743ea625282555712e53840946146244b532cbf018267a9216a2dc548c1192a6a66504af9230ee53c9492b0770fe27c2765389f14a5f8c5123524428af97f2565049c94f0772fcb755c1bc5349893e2ecb795d05f0dea484fa72282948ae8812fc9192b133292574b79312e648d3b32d13)
(k 10 20 0x9f0952fc214b71662d42544e49e8a8b1a16a1648109f5cc20c4f47125c28c658a725e2cc850912ce6ea760b21226e98310a2762249495159c214a30de53d632942d633e33d2f09f12a488aaaf625e1fc6590e06e5182796a5453b24612f4ecb3a9e1229e93605b8de3665e8ab0dd156509221b4598428dd2a43246b09e8fe14e5193617632c32429ccb14627d3d0a30874f48589f24627a9586d2dc1fcb32942c65c43f922284bf0529512fcb54c44bc4ecc10a71769e8cf12f0a9a5e5ec8327a5b8978d613e518a112f1465e85485d2cc25c2949117a2843046d2fce113906096b222594b094d292244a729a5cc518871ba16aa4aba062acea08b3aaa9c82452d1829e9360aaa5ab3919292065a824f9ad4e4609554b4a09191023044a8c69391824385096a5383f84a9824e42792e14e554ae8ae93e9e94a176245510a8827ca72448c853a5a12233c4512d2722a84bae62d49b2febaa762c62a62ca4f55731215332c9f9631ba5256b4b414a95aa204d90a27a48abe524678dd4e41962145185526c3086d08727a1bc9f95f05390e3f86b2457516a98809e1bcb50b532c21c85081262648988b52a42d55f05aa5e5584fc3f09127e2f82fabe10e2ac518fe6094e1692a42a4a107e5741d4324a90912ec468a512a18d324508a91e4cb05d8a54e4af8832144c44aca12d410e444a92be2ba5298a0bf96f4e44aae657cbd27c284294349524c43e810ca917a18242931244122948892d421c6093129215d2a49116a3258102ec894bc4f8b5a9a4a455d3d34a9c96e17b16320c7d1394ec3a82594e10a5585593e139304204a70da4d84f9524accf44d330bf0bf4b49c82c97f0c91221e45a8629829785d96f67ca88184bf28d8d0b314e0a74bd2d2145548889c84389e5245912f214164428b527d670a709f4e4b39515dc2ca168c52ee4b8244888a927c554a79972e69785a8c11f45184516d0813046786094a32c6492316a5385192e4d84f821c7f59c4e52f0dc9125f827c870873245d8b50b52a24ac60d392fc294508a30fe3584386f16a2157504496a2ec16a44a729792212f4e429ca319e4da6212b4b42dcbb15210e2fc5e8711664f9c28d809f3244bc874ec4eca304f96b0a721d3b2be1bcbeac61494eccf03ca76a7936091b2a3849b4f45b8bf0b5827d2d21cc18b527e1432cea097127254c29d4f4bc384a311b2560ba21d2d25c9184189589fa5a2c89f07e32c50897aee13e9197e9d8b729515))
(k 10 24 0xab89717e2dc16ea4a46544a69414244cd3926a42c8885a85a8528912fc2fc870bf0bf5049515216a5e8b34ec52c33a660aba765f92e13e5b82f4509812a2aa8b748d2d02f579212b884d13e17eb28c52465453104fa768c8ab82f4b72d462a261230a623ca995705d94a13515c1d4930f62ec4fa3658c5452b4ec4ed311c213e14e8d9232168997e16a2fc4892b14e09297e246539574ec5593d294216b19552562ece102d57542c9192b0a3216ab95e9684f895a362ec6485fa722bc2fd2d2dc16aaaa669f82d4548b74b48c85783f93b2d2ac93130659c5f93d53c59c2729d93153d0b1594ac2a4609c21292c60b516e8d85aa6a9c95524aa795b2622729585dc1f4a727631e8da9e13953c9596e2564ecb39292225059505b87553c95abe4c53344c4e4aa8e12562aa8591b13e14146c9695e4c5570858b19063845f857a56968608b744c2bc0fa95a2626d151410a921696a722264f8ac85185b853aee89a7214e1c45793e2261825389726c2bd2b1394c470a369f818a21c5ba262aeac85496613b44cb50692ce60a9e09f46c8997e26251a126785a89b1971630672ceab88b1929c83194e02ec612bc9f3020ce559525dc2ba214b513e2d213e2f4b515e5d82784fa9a444408449924f5392dc2d42ac9d95e5dc4d8b733c1390d63e84896a5b85586329c4589b30513028c5389b27641894922609c20a753c648c148c5bc17e5aaae52c658a50b52dc4d85a8a9166294378bf42c678a70a594f55cb38c69792665fccb81226053f29c29cb32e64950b27a9d8a796e578518b31221225f8a78a92ec4d8a719e16e2cc3893e70a5a385571661c2cf870ace3244f96f2c614a5f93b0b742c4589b19e29c42caf0bb2b6113176548af1132445996e33c2bd6327699856c9d8630299564f8b399e8988b2164ad3913b3049890e146030a764394a0bf2ae43854aee2d4b3a2613e0a699710e489570da5f83198289844c2696a9882ca5a2a4a707d26c53cae97914f17717d10217d53d772229c9354cc988488de14109a3c8fa4389886d2d42825c4b510e31557013ace10ea7a5a29e564d185083a9229c828ca11225a8899792a42d49ca625395e0ce7084e44cd113022a5131135642d54f0548b544c3489310ad092d10b0aa98219211243a728992d0872444e5590c13858d0cf1822242245114a21c55ce125abc814a4496a16a9ca625ba3614e2d4504528b684f9672824385a94e2ce9189c96e16685a9e2169582d52b58caf0a710e58c9b09c8a796716727d1b2bc2d4b70af4ac2d5235642d23045742249f504b7102133324b192b0b727c5e9425cc9d826c8716e4ec9585b97a678b982dc5a87318a3245f88b6049182d4cf5cca11363384fc5d92b29c4f8468bd14a1025a89594e141134a90bd1332a4c68e22b22957108d8cb0672ad390ab0ce4f92b0cf2d4a159c1964f8bb0da2f432ca9063204b72bd134552f)))
(br 132
(br 93
(k 10 22 0x16a9188d93e4b4708cb4fc5dcab07f53c2d97e2140a71565f92b0bc97e248914fc9991b2bc438b7089a462fea585b8a310e14e296899562261e4b52141ec5597e3240a71dca588548d3b1ba17551c9d831a539695d45a84a5752ce5b85d4b71acac84897e918ac983296929394b406b2ac9d93352c0b64cc6889111e2b28d87f1e41e4488318a72349506b1611e4ab16102dac24fd6944c46c5597e918dd2bd270488b50a916a276a58122b69362a44ab620fe558c51dc2da17c4c96a33844c8d0972864aa6626630c25d771563748727c93869c3b956276439672ee51c06f2344f8ce1dc5584a92e32d231ba578314a89551ba4b4378648e191a2a54727c5589b2a649ca31530fe0911235ec6eaea2ea48d6f12367c9f91b25450c4aca09231554fc939221222491b0a4a5a5046e8a7a463f94d5642724b5672469985596a28e4a4a98dd12d1ba505590872aca312d16b10e12d531610635acc90c951c1acb88438a32ca6489553420c5aa523740d63f89548c67c2aa5fcc58fe2bc282438a336e258a08912955329e5acab52c51c5a8ab12930c504aeaa627e51c998a9a82a5894a468996e1324a4a6828c4887f25cbd891a860ce27cbd8915dd3b15607f1662bc6292b0318c259c258b69d8ab0ee27c870648dd14a50c5a8a30f69d8ab49c1224682454b1ba938bd927099314a351cbf47c106186608c9634971464a8ab0aa13325c64891956234912fa14f48d690952dc8f9222342a94f0a716f2dc9b0b794f1a25b8f218653c4d91e12a4fa5a13e398b51ba1751ba4a8cb29e30e9f89f60c096a46504258a52dc4892a1dc3781343baea4f8ab09b1ba4b4971ac0830832665b89392e27d2d5d46e90e05451f1512d253c9748c43aea23e5a8dd67c32447d5129a276a488714617b17b32c2869998a64965292a0891ad224e0a749ca312a2ea54853a665ac2357b0950f222a648a994f21c4cc832dd2d097081294b51bab385284c52d256554a68b6544a18a1850ca5122a485291a246938a4a5a16a2556d14131408e488c521c770b50771fc9f859d492942f6a098a2451f0c9055294cb2fc1965a89193f2624e4a094d2dc53c618572761bc47c6291e6486294f21c47c6492327c2dc4295624e314bf44d17)
(br 96
(k 10 25 0xab28c5547092904d5248d93528e45493a7e2cc3149391559c9492b4ec2452d0c62563789d95525a236958b724c5597e16eba8a7849d4905554746c5b88da4e498632fc5588f52c57c24cc921c2564e5272bc27e5f862a7630c6486489497e2bcb728212617e93893a96554a0a8e13249c578938c351cb50c90ab97e2ac9da7e53a260af4a425c9119259c03842f16e25d5502f19c0bc915e40bc4a4af13229c5a8e124e2dd4703716a1fc190178e1244338ab63d3f06307b4ec25c9303695f29d270972dc559920248cea39352ccbf0af16e28e49cbf1061fc95a260ce2fc6b48c1525183f8a3324ba82a64a4ab52cb384d4b426c5d12912b454518c523414b1fc4e51b3245192a27e5546491b0e689819c899a228e2c83387f134b509548c55cb892b09c92352c899472cea08bd95f2561461468a91352c1356d12b49cb50b714b2acaf84f0ba2a44689d88d254b385a9461a243aaa2520ab52c911754ac2ac51c8713628c832722525aa5a578919571232ac5a84ac950a992719c5a8a308709a64846c9592a3449152c28c5c4649292543248759cb725c4ec0fa5585791a0f64babe122b68192a5a769382f23089da524684688757c24c4708d50d4712b0831fc64a4610e17b4e4a3a8214a5583794712b24d4b12b48cc508d07e4a4a6844ca32543252707f21c4a4b50a32cc16449c912ac49c49c9525cb72fd1f0ab07f2d4938a782f29f91520c2c63e8811329c96a2769592744c2349d85593b44c47d270931328d88d93912e2be93a565f85f90e6785b83094e12e256524b7272534a0864849d751522dcb595725c9f84d91a9684b8c92cc5d5832545a8ab049c9709720d2d2822340865a96e2acc188a9925186489189984b94e49ca4832454abe1fc1848d28d2d5d42342446192e14e4544b91b32425a8f8468fe2dca359c5d0519922525a8a4a4649d13046a5a1065a99e14916b2dca1a7e4ac9d8aa93b2464ad1b0b71430a32dc1fc734fc4b88b04d4ac9d89da36ab84e55f286318ab89da7e1342549713b46c8d0418a08b25288fa462923498a16524491864a5a4ac9c8a498a4a5272fd17)
(br 87
(k 10 19 0x11b1470a307728e20a364c49492b5046892d2d44389713b13f4ac2a491266152b08aaa463444e551141524a68438a34c428c5287118a2a424487494dd1412ac26430c1561789907f18c544451254d5232721260a7264c346c48cc54fc314534948994fd472fc11caf89594b14b186a397e23428e49aa62565b8cf15718610e2d53b16e22a18a5f8b29690bf2d44b98633c3aabe8d8de8850d65581a2bf8951e44d5132a24c456ccd85b8c31224a89895752c2455951c18c19cb32fc55a4610e2d5390a892226ca583aac231e959811471469885a9a22b2544bf87924a389ba0b7244309251314ac244ad0954e4c0898902344b8a5a9381e418a1486d11a1f43f8996a4a8a8212e11a3c9270c524e55821cab29a234a958454579036a821a52f2b08b348c33d2d1231a4302a59ba2fc2ac17e4392313910e25cab50433c5b87518a2284a89964458449cbf2cc20c598ad14121c504c56047914117e1335049515a4b46eae20b74543a96a1575041852312b1065f8dd07d2d452c5f85f8c22fab094926456aa220852d294ac235470fe2eadc93312b266d28a49255f52325a15228e2f6aba464ac44c3c95646ca6a821962aca5ae208d48c9914b2566e8e21862dc1e4658b7095a2a49cad2a21f4b507f28c2dc9510e02c9863f895a4651c15aafa4e5f84a8bf25c4e4bf92b4b41965a89711a11a5f8b70b51572b44ec6589b48c5e4b709314b2dd4d18c1465a89733c4ec9690ec0902083544619132fe49454c9d92714157c545232ac5442a4cb37421c8d1394b42342546eaa25f8a88468dd2824b494882164bcb42186156296aa8fe1c44d8b709b17e4b8a98564952ad2d0a515a4683f92b375710b88b6534949791492f2a896a05b8b616e2296a37444cc30b71c448c33a4b9861561ac831ba4a8a312d08d52c9d8dd21c5744a86b12d21c5184d92e6582da360dd0fa9388d8fe254bf644911270a32dc554a50a30f25ec0d6a58a32dc938bc94d2728996a0874b42ac358a995aa58b525c5345a88737425cc53451f)
(k 10 22 0x8d11e5040b64692b48c4a43388fa5a12927e96aae0be4992e0338290e28f92a558dd04b487254234530fe2ac4894d0932b489051a3e54c9713928d4b11f24cbd81b8290feab89591f53c2462ad1f2561e53f153146a39132364196e0e64fc6189712748c234ad14646c8994e16e25c338a30518ce2b51f0b729c3a96606128c4d80e42682664389145404a518ab5954147cb709fa3e22c5192b026a3e4b851a76b089194e46c89848ca58b094d2dcacaca6842dd1515f16e5cd390934d496a4e0afa2646d654c4c90c30792dc4583fa2646c3246e94629c9f02a64b9332551f09505fd1f1fc559950ee5ba9622c2ce4f94612a28d1b0ab44c254a732c2966e8519564fc8d864a262969892315949cc50cb25a2dc30296864a62594a696159c4c5132a201fd1f25a648cb28c4a855c5f53316e64acea085295625a16e4884486294644d312c25457517927225ac085b8a712ea088f941584a8aaa12a6e84b53322650c44c65aae12a3c853b062cc4586443892d0c24a881262ba91b27e91a2e1ba21c19c21d2d49c8d9331311ba2dc8d9461465591333c4941664f87715f0a8a360e644857c3f07f144318d6a59291565b852cb74fc1264f92e0f227a3e0632461492568a8910792254b1153242b54d0791595244f2525b8a492e93815a27d4146c9399e29c8b8495611274c48a92909716e2b4aa8a75441fd4107f0af8fe5384496e25a2f8224b760c19253a7e8b85b8aa8658b72ceaf93b0a393917525d5f27e96a2e6888b8892524ac14e8b8de2ac8f03aa2e4549f842a362345b92927c5544fd3924a2829a9332624549485ba5a2a29392b1810112988d2938b71529689993b065215510831541445f15b504534cb0b71f51714713b1272da4eca88d21f465a2e6899e0fa073236d9832c7f62c9d8c18be16e4da821360e6929a202252827c7f13327ece951192b083f83f8de3258704b8e61125b8dd2041f41f4b724e17cb882f8a550417c529a20a911a6787f0de12e4f8b71cc530659a25580fe2dd5522a2b48112516e688678d112e4a52d1921d46947ca304b9472464ac368ce14b246374672640ce4c91f0bc09a9587a0f24f81f4831965241f45f14a13915a29c7f14b0fa0feac8a509c8904104147c528a608b8fe61932a080c18d25451b5249d89305ba8e9689da9622e919120a2949794c424c4784c91714e3f848c7f19629453abe0fe24e4c84714e3b83d83f9324582249325c48c8b8535151dc8d117059534165292dc2dc9f2444fc9d88fb020b647c8d85694714a18c58c8d2562be419351812625b8d211aa0816c59034a2e47cad1fc89048abe52c0ce2b46912714c4accf2dc49c5511708947c65b0e0ad0e458c1a54d2248d11b1275249c8919065fc46d2b1969a847c91a7e24693845a9631857ca08932965692323e13265848cad19422e569223faa22362769388f92627649d2d2460fc1223f89f11f4ac3e8ee8a9025f88d8a394608149c674732522ac324534c3a964fcd12821410aa95f534631562f24892947c4fcd11fc2be1a4559291928f84e515344a32dc256a58c94c457c4e4659292562828d96e1124ec94a8e2829a8af9810812dc91a4e30e147225270fe27cb19394c4bf08d15f49c558918bf55c2925f96e2149d8cb29c1fc9989f8bf0bf57c9987254d2dc8914d2be50439141149225a113f13355c478a31d42fc9991f4a455c6483b8ada92afa4e8b826a44aaa26645c7f22a684939312360f24e424ca493b0a94c49491f11f4cc730548fe61a82344cf44cb5))))
(br 138
(br 112
(k 0 0 0x0)
(br 96
(k 9 21 0x5b52f027285aae97a962c652d5f28215625e958572fe29d230870872845a8932465448589746c25ab695f1532562d4a6a3e23eb884ac874e48596e2564e4b190b4fc47c9590b33c0a09393241dd1b0992ecb1885a5e236438b29514ac0f60f68d92e4949192f15607f46c872ee8f97e5284d814e968a31565291f4f4294558a19924388da5e27eb981224b94a4785d95125a1648d8b1a86324bf05f91f2664fc479765fc524c948d17041a72678978488538bb58c5fb1e25e958232b1a1617e958bb19e9f89fa6a1462d4505b30ba2049a8b385aa562ed1947c6d85d895a3e9195e9d85785da9e14d4ed3309196ea58cf2da46c47d631b61229f98627226a26a57cbf13b4ac5ba7e48c2bc5286053913924d351220872fc50436d5758c95abe15e31a9fa4627e57c4acb88af10a2ec9caae2ae9188d92b2f4c796e9782dd3f17625e8d93312f53cc90b72762bd4b0b094d2f6a082343b9560c3236a096e0a32dcbf5c42fcabac60b728c998c311e6484cc6496e0ee4bcbf1865d8418770ce67830cbb0af2dd2347d1304ec77244509292c227a4ed7126a0a15c45349e861a6a4ec2687713d55d4923e6489a93f29a122a8a5623e99855c5f88f22647c2acb724422648afe1295c4a696a09325e5a8c315636c43ac62ee54cb095126a9583449293354cc193b23636c978c32ec14429ab89993222e2d196e1dc54d1f14d6f49d992a58958a4a166445251712b4ec2c8a4b020be9a98910b0a345c5a82e96e64829d4913d45cbb25e2fe8593b574b29732ce5b48d92510b15e46d5b256236276ae91f24a45d5708b8af4ed532a213d0a728c4784897e8b8cf0c942c46c8f9761225a8c3525710524b70d124c26cbb2449a88b94a2e2b6a52968c39531922a65d8c315319299a3207709126c5fcc511323c538bf099afe29cb32ec5a88b8a72264bc6553d26a464c948d27)
(k 10 22 0x24a0de5784ecaf156c69392c62c2959530bf17310e8c8c904683a8b69322ad232bc5ea9e978918c50cb9232dc15e2f44296e324ab177246b686593b2fc14aa09234d52f296898c3125232179264c6a822ac4cc9f1324648715612e9195716e16e3798125e13b48d770a9a9e29e4b48c8e2b689a8a8a76b181bd4b2364ec54957564af0635232bc9b03249f4ecd109715e1ac3b891aee091106a596e6182ad4115e4ec276b38912ae2dc9f04c8fe132ab86189927c4897b48c27c979232fd1347c5ec21c4f84fa5a4bc11a54454a5a538a882d8b8882628bda86324bf12f0ad4b4ab186282604a889b17530d234ecb4a2e0345252acc791b0bf324c19771b630c97a961a28b82944f40ba53a5e488a31492051708d0a5244558ad2fc29e9795e0a327a2fd1718650d5104105392e2dc9117a2bcd10c324a8fa5a1332dc5f8a71a260c2fd2f4641225b8d118620447cc930636c5392f44c1323c85b8b353c8c8132b08752bc5293b17a25ec0a6613d232579a230c2522e8db29c1221a2b08db14ac68688911ac538c32ac4ecc914f2fc0ee529513023441e4911368ba469384651b0a347c58c8f92315146c46d5709197ea58ab9469f827d3f23617ea58ab14e42c970a095128c23ea192d2e64fcb690b2fc91a2e13923e14a5195705fa3e8da762e653c29685ada50442d1911b57c4652b26a216534b711916e15c3ba3e978504bf0aba5e958978b723ebfa460b72824ed2f33caf0770b3a9e5792316e29a29e2dcaf52c5185386494654491a2e4d8a091f04097e4b92313655c2fc912162761e42328597e095a3ea7a465783c96e0f247ca799e0fe0ee8f94321633c09f4651b09111b2856d26a27658c4b4c8aae5dc5ba1628255d232bd2f5642e20de6494b2e6488ad1660ad52c5287d05b17c5d8a109a324791710d125e648a10792b41929691917a5845694e4d8569511ac4b8cf09fa5e48c1369295b25ea582b2245490be3c8ada5e2b212f52c914945395a14b2163ca5657806895a8d9634b455868a1657868936068a4a57a9614a649460590964085386b0f612d29c9305b25a2f84483289316ea485b8822652517a48852c911f448d610538528f614e535712564882909a264a103fac64ac294bb246398978a4848a4a8591f24657842d8125e302918498af8b648c5b922144b08329425697e9382dc26a3e27c418cb2ee42c42cb191f0cb09146c0fe8da7e1228588da5627e47ca5aee48c9710b09915a3f92345c25c5647f2dc2362465687611e13b57ca58bd15e1f49101d922448992c29283089a9397e618db0b7085a46534b197f2720b0a6a3b85f94e2dc4d45ba72a0861c9a8eea5a7e32429c204ae94d2365b8a908da6a6786d957056b0229d4110a2825e885a76af8afae615e6045b9571264ec6717f28254ca789f8bb4d523192978b189f2461231235b4af93e3b98717e09f93e3b91b5dc1dccf18d14127e4d4bb13f13f52cabafe15a3255f09f976918a695e192296a6a725ba3e02b25f922b1abe4fc999352462be2465b8a712629e0b648d8d29a58c4d4d11b62dcaf1491a30d65788f17ea591f2b448c8d8a717e5d854d6116117ea68a726a9585b9590b7604c90bd33d2744cb5)))
(k 10 24 0x2453b13e02896e21c629551412342d4c944c2f2324529232dc9123231a9d85e53117a5492d0a495b224598ad0c21d45e4a93852f0b488c8c68f22445b4a926a969394bc464b72a225caf08d06d0e115297814e268da3f83d08915a26c5506d1852d08d2144946894f1e411a3792312329c4b4c924414a37a7209195d5444b4a9232469392bc4ec9c8578870631e42bd690de0c32bc438da28c0fc7f16e968db25c10a5b88997a16e9692327625c6d8c32d44b45bca38a398324a9c90e24a9d8969512d42d5231b65fa4e0b512230c3793e2968989c93b50451c8701e51314a9c89c9862442dcb532496859ca3a5a2d44d92e296938469191865dc9d95e0c521c0c23ca762d44d51311949c2d56b2fd1f0bf09b13317e2a44d98f4c497a5a5dc2949899216d4bc5444d84da625dd835042940b55bd2d4c45fac616733e2d53b0a555497a9e5a427c548a52629184884a84b90e0f616a2697e2dc1d4a88b7a8e3789b16753c56d2f4b527059c1352f29410e4f97a2b41e4bf4b44bca93844b409e4b89f1525049504d3249f8b530d1706494616a20c1fc2464656512354527064a4e4394727eb38175274bca71b652c8f8b389da8e60c2d42729d8c516a23263d630611dc91906272a3852d3b25a5d92b1232452f048a960a111a29c929224e52d2321a29584896a23297a4e16a16a9389da32518db2bc0bda4e4aa5a0fe8c92327e23ec18b299f2d24e43248729c14e96814e4892e3247f1428b8db16a61811aa395e30c938c50f636c43a263841dc648b325652cb38c7864a265344883911311318d7911331443a5e2e25345e859a3ea38534bc8c944cb29511469f91704b08bace8891328e12ab48db0ee4fcc30d124645c92859d2d25c34519272284648b38a312b28e2ec9291712e96851a3236d650a72d462a4e149282574a684298a97859a4e7096e16725c3b820c571412be3da7e13225c93046462ace4b87e19291849a5e36c1cc9796714e55c4b90e01390eb380c2a790e10eaba5e1dc234958bb0ee4b859d3b29c09724c5d8994ed3f2bc1762ca2e2722bc9694929a24422e302af8de4642554b5442551f0612a242c4d25a524ae9195448f92527225a128390bb1344646115122e0e4b892f1422162685d8c2d08309922322c94a25a14e294ae8b2244a88a38a392d3246f0c948c8c83595d0914954b1511f45746d84ec9124a8595eb284948b97623e9c98a1929aa4e0ae10e8f81fcc54bc21d3512f1324ec4392629c6d88f8a696a1f4b706118a93a260b20ee5d8519227097e6083e89c830d39504af86f03153944cbf09b4b459232384cf)))))
(br 111
(br 133
(br 112
(k 9 18 0xa329c55853aae28c539122aec28448a653c4b9065cc8728e48c2a4ab12622c4b88903b906419068989510e4483d8954ac14d1ed2b28c1944492e5380a31ed2b29c4b8ab2e4bd12b01ec8912e4186b28c3f8539564d812f4aca72e43389334c2ac1314b48889691129a5590616493972688524a886112a5192208b0d21242c895952554a70f266851d111554f4b8898ac60be5b453a5a08b14a2a655a8e11251ca719c48c3a89609525e2853d13249c24e51c4da9a2264bd3f524285512440ee53a5227e1420ee2256703aa622254717c5283a92a2622f4b1895116538b184c9469382f4358b249cb94acbf15712f4b4cf02c8cf077194a90e225e4acab9120cf4b4959312644445a52d12b2229894d51c0b63a8710a50831d48910a14a17c1e9022ac2049929c1b440951152468234a515748c9109b0ee47813d2d1134442e86d12715651807e9490a2562694f112438a884ac9390229c97a5a2d8949112622f2a49525c8a4844c8b11a544339125e8b48378b919e1062e4ab1312052d0b955416d510834f42e48d29a152488bd1472864f4988989465449934410e5c92d085147444ab12629228e28e9192f4b415c932642149694a29c244772fcbb)
(br 104
(k 9 20 0x25a48c9e95f27e25aa38ac94320caa9724cc8a809158d352862eca3a464fd4f22e0a348c968bf4ad51051c8315b28ca98adae62fd2d2ae50c4bc15e5a88f97e1fd5504acaf63cb988728eafa9e09691255cc6ab24cca68bd52d3909f8ac8ab9121025653f4b45f8448654894b415e204c94fc4b49797e52d6908b27ea685ca2a2fa2dccf4e46e9230bf57d130968b4a7a0be8f8ac98a57c288b195f12f2b22d55527e0aa11617d5919536a9f8ea9729691230255c62a9a16a22c5599e9c8dd29648d27025aad85494eac923176053a5aada725c91f2664ac2d4508c9172554b989b2ae52c9c8918b947c4fd2b1baa784fcc916329656c56d2d0a70c918c6547517691860d236053d0b94cc4b45dab20b8a5e4ac8fab69c89f8564894bcae94f2964ac91ad214648ccf1ba8984b45c9234fca79332960aa5652d2aa2ac6487d1362b65ca7210ea393329648c890448b90e626c8d03a91264889a463146d19e375270cf16925a3d84d9ba9aa221760bf20c2fcab0b908326c5094e888b1888a72898938a12442263a89595e2e42645087d2969c85f4538652fc5092217e17e244a703d94e578870bf59c44ca120d5f019c891132eca896a08b264438af89921428cbd0da106204544852d4b908113d214498e61262be51c7b16a204678438da2a4af0830448aa2ce20c6f171314990c6544654349511765c4b519e4d8a38a92a213d51d691952fa27ab895f15e5453928426c26ca9044906264b90a92bcab4b42f450829c832225c82fca19725d8488fa29e0bb28e132acb3a28e5597e14ec38a386b56c4f4a30bf0bf20d9f0488bb29ca19474bcaf0cf888a5e5789e972958c3845abe5bcbb8b71265fc2d52709397e20ca196f2ed1348c10ea392b37531)
(br 110
(k 7 22 0x1692d4629125243a858cc51a6488cf1861125b84b4b51e44c4aa9351654fd8926218458d811315e48a8b2a6a0794457120c2c94d0b8a22594aa92208915f1362249124e8894325aa48314835a4b90a126230ca4ac20911462dc448b50a74b5110eaac8969322565e4a9127059d4b1834fca3a2229214695abe14e44c40ae250caca5a2e24c9153244ac5b93312d027e8888729a18d8728d2b2e44b49912a31d51)
(br 92
(br 136
(k 9 21 0x5acab8284b8a7a54ca784c4a114a27a4683d93114a69a7214a14a6998a116678b22ac5f93d5c45596314f15c9f8ada5629c1e48907b2d453c27ab894f15f44d3123e1a6ad85d5314fc234a752c0ab52c93a620d31ac4c4a10fead893abeb98c52442a295844d2b4f44acaca6227e96a460d60698fe235390d648c590872fa2d4368578d325c2ac12e9e8d691891a7e488cf0f409734d5b0814fc4fd231731a62fc3589ea462c81fc3592214e95858caca5aad85ea46258cf5542aaa789995f44c0a74b5551b72462aaaca3e2729796e2665bc29d4b5c44b4554b992d2dc112d3a2616e358d398a14eb6a561552dcb995f17352dd713312314b14b53c594b597f2569f96d29da712333414ea593f4c44b55971c1ac9f93114b53d630acaaaaaa5eb19134b49a9492a65448f8a8a9e5cc29c54d2d4cc554539562624fcbf15b0bf4c54b59c13d2a6698112959a69fabe14f4fcb69312c626289a962a2262b1a462ce4ac2ca95a7e968bf8a792b18a9f9632e625657d5b13f48c910a5abe54ca79515c444c5cd5b25630c29c9729eaab0e2565cc4fc95a5a2b6aa94b0539365a8aa92d33c4fd2315553c55aae4189183d90658c2fc69c3595f18a4190e14622c4ac59ca717e9689625a13d4b52b16a1064acbf2ae2889192d096a469597a08b2fc3352b2c616322ca72ac57c2849ea462a24f54b0892d462922a38968978ab25253d3112f23e6998519e29eaa817ea394b25e5595723e53c4ad2914f33c5191348cbb14f07b22c25c1ec8b30a30c29e9e9332da9182964ba9e58d3f4a422ca50b693524e958bf136558614ab0a54a44f0458a553cbb89496e29e2dc4f06d17e4fc62a4e1465c51314430c57861ac614e53d5f14f5b44bc9499a2da48caf9553125cc9fa4e09727a3d83d98ab88ee0949163d8b694a3129f8b22461135dc919160ab0ab1b429cc56253f12319a4b8bb9230c34fc524691365c47718cc9)
(k 10 20 0x24416a968bf29e4f49f92757c45425c913128b84b93222a5588a81f48b2441165289722a2a94f28456451c22d3d2ae27a969331ed710a585f94b53c66a3e57c8a8b18ababe958aaada08347d5904b98a15e26c698979271dd812a20eea584d85a971192b984ac3b9a626c67afa4fd1f15111244cc097a2a208360464a3e226a482695e1465e8c08a896ac8aaa4088989709eaaa579570af8af2ae3b9922264acd32961511ec2a2aa85792e14d2043687752c56cc96049f94947c2be5f85789734c9f8c522a5e92215b56444cad8970c55c4565511812a21065455b286679022b214747cbb28649c2dd130b2bb93f4b427ea893d0c9064abe668959a629d1514a05906b4f4998f62952709127e29421d1512e308968b188fa5e6194b1a6628256978afafa5a4d304bae2204c914d554a5a9e16b4f44084587f29426856c4d46b1ed8d0814fc2946998a2d25351544ca14e420c5a489889889a929c83bae66992705d06f1445a89c9a64888a88b51c17aaf97314949c4f4629424bca3a962965d84b82bc509695cc539351365f8bb4ac58c52c9a82057d24451d692f4116a39272bc2f459091142624b4b0215124e1e97614e2f4b9a5691821c308b894214eb393f13633d3d1391025a829d3f34c17d59c4294b57cac895ac610a518854f4ba88734652caca8e2c64ad130c51125c45395126c59c2dd3d2961dcac9135cc21c4b84c94e5f90619e0e2428958de52c8989b0cf4fc5f89594e02f90e152a3a7a1a64ac611643d0b51592e2558184bf112ca976029d2b1765f8c49592d450a7a225270538bf20c958acac65dca989e85443d2e2958bd12b2fc5c44c8bd1654717625a5a9881764ac772723225eaa20ee648192ad9775c49cabe046a9e2254b15e22a2964546b0a59a64b97e08517aa59560ee34cb5025d4b14b55c7715e648cf96319f6441dc972562c6a882b9769181b452c7727e8f91510a2f4c324425c2ca0c29596d20c30cbb544289811924e4324af5a414b5c4618e24e4289274b434c5f9231360ee6486994b0c948c4d83d84b10e4589188b16ea8a9e0d60d61f4c904598a419860fe0aa67cc90d693822d231231ec4d85f12e48845447cd3164918832f40bd67c4b84b8ee668c515124619248d6953d2b14b29e322605232a4a10d30d328452c077245492d45e85f815c3f8c560453a96294a10af31eb4ac64ac24e508af33a25641a4616a214bb4c529))
(k 10 24 0xcd2aa53452913177169294a68c729c15b44ca122e25cb71491424a86998614ea58998c30f62949b14b2be98891927029cd32562f5294c49688984894e2dc6185485789895210e528c34b436a96ad21464b4a5a52524a104e451c2bd5f27254a5a9891f29e4b84acbe913244c893d2524b4b48898bd15e22661889973524a10a3224ac9a688828c1525854f4448a95e0979225cc8a96949d4914f22a47ca192356448d2d12315e3985083781d4a91ec4888922a9393605160caf91729414ada828ca757452c29650aba47c9b11f0a44fc4887e1234f45a52f12f58c49d5925a57a520269465094f0a5146c0817ca35c428c410c2252388a48752b22945d0508ba4082fac20a329e106a593d4a4b8a22222524db11716e359860538b75e53d32225ac096d2d24544bca9831ad29c848ab224e2249784f55f1445ba9214e2dc9cb2a14a6549e9591224c84e4a50a14fd1713925a0d2b4ae289992628296948432848989b17629c498af02aaa695e4c8da1321134c48b92b2844a4899172bc7b0c316e26c9584cd2b2bc8b95925c58c989131292bcb494a09147c3492f4fcb89853025a4584a54e44e4b4a6a48c8a96509fa4647c0f4af30e0af2455f0a20d623e618c25a52925a15f03e98651d3f12e5cc2bc9f8ee5549122a4b4b4a9212e2aa4b461d1f29229245a7e2aac28539494541161fd3908b31c4b89ca2ab492308b08b30c4d84595e12652817c8b3343343356d14a63a520ee5243348b14a2c8db284c902968fa5222a9c92d24e11549d490a26485b848939324c495d44c30853513284790a9899a9a5a4a5a264fc8a92b2ca48c5e91f14a3349686693323e22649864a92254988bd25a2ad39019ccd11634d8123e296a48bd25a9482ca3356925a5249489f9132448a9233244a93149c8914f12b26257aa213627e17a254c30be18691829c43a9e25c69891abe578af92344c4fc4d8a32240a74fc5aaaa4d494a4e0691125dc2fe37a725842bc5957c51c225590a315629c8982896d1949ea72043b56458d30653149fa92a583388b1a69482dd2b48d311131a5254699730bb48c5a94a4896912b0aa986a787515e18e528294aaa9e288698be29e3d9930a56145fc49d2b28e25661a7e0a34fc8916d1122d293a46171524ae93327e12269899a5648c9686992d27e4489593f5a422418a33ad21d49ea8e2960ab54caf8a612d5cc9317f34c34d2b15328c15eaf8c353c2bd334e53113f0989534aca7ad25245e8b48ea24421c9881f43aad29f897ae29c84e53f15f4c45e857c6852727a988791122f44913f4cc7b04d98e528b4a468994215e11a9f8a49861164b8578c636c29c5fd2329214e3da4e14248c9992d12d49d6d13f1695248903c93f2241d4afa465c51314905f10627e54cb9a9e3b913294c9444bf)))))
(br 137
(br 136
(k 10 23 0xb312b0c1aaeaf9710b30b326ec187b2de56d17284648c1931069b669584385493638459a5e10e0b327d5f1ec2be17ec28b92ee53c6495b21d6b0871664e4db0b70e1554b18c913e9185296e27c5987b0b92c6325231b69e8b31b6af82c8874bc5d4c9a466ac554e113d2be5f44a9675bc8902cd3d57c9185ca5e5c44bd6f0913858d12312f2ccbb96927e5bd83091845abe334344b712a16a48a7a13e48d6f5e46329c25e45d39142384648a913e56c4dcd109c9423846896636d3d0da538dd137179296296ab96a5c4a727e16ac88952724b450a7a988ea09887950469aae53c55c18c0d622d5f1c24f8871551d42e4911b653a7a49c36c9b9832e252c93844a2e9c8fe0ce1574bc9196f2c64fca594e13127e48ca58b32729e8919314dc750754b44c49790e04c4d14f44894e324968989525bc631c249c931370548c49725e42a44bcb95544fd590919721525e55d0db565630a5166b88528a5a464fcc929d3d29249c9aaca2f4137126a49422be5f898a722a4648a50a08932be5094b25a272548e12cc3253f06d8b713e26ec29264b46f53f1394c4d1172064a7a525710694fc48830ab5abeb1857a7204ab322442e4b30c934d5f4ac262af9b653852d393753304b42bcd11c291858ca561422409252952246709669e89194b24e4dc5e8e14c4b48dd0549c211a29c8b8db21c28c73224498b308722e5b4989521663e89195e6885494a1c24785492225a4a82d420c870892a4989a24d8dd56c112ad93929223c4a8ad9366145f8548e11b65982aea0aee9886891717e648dd4cc4f434c9693713725a56c8b1ba2fe4b4939632ae4dcd4a462b64b56f05aab6574a4b268b8458a52623748708713717917734d4b45c11a598dd6a5331c25c9760f61422f44e5174dc4e5410da27e3124e498942448a089317e5c4a51662564e45b51756c32aad9792de52cb2ad216928ca09490a358c2949f15736c59abe1722da5495b1655a42e5710c32fc2e24f452917285391769685c8a312227e152a089112d5a483137176ac841a6212216320c10a41afeb2985063122ba9594f41125d97e918b282252d2e25941eca914b27eb489156c4cc97845abe45ca516927e91862422c8956c549691332943069196927e2464f8a915f295655041794fc9101f91607e8b8c310e528b894225e9995b1a20a56249c9412a4225814f42b6979330b94fc3184f5793121b4be9753525b517524c916513f16614e91a964bc4b537064a96504b993755cac8a5a924c41366149590e52c3d89f98636d5b014a9598521c6dab627ca593722e9c8bc8b91412625f5491494fc5dcc913125e9c85c966262c28538c31b6ada6614e284284294c92b24c49f2e22664bc870bc9926045097115f5242e4b8aca8b88b9869e9a60509122565c85cac65c5652b617227cc90b94c4ac9ba62829c2bc4d84d9765c93f20c3c89e8ea0bb554a907f2462ec1e4b327c62820d231525c4504bb3449c84485389395e21c4e49f15226620c3487915227ca3344aa84f8599374e464c249765c96a0a70c514e30c3ea722ec26d3d0bb23c5b8b509b2cc2ec205392944e46709b1065797228c3a89f34c1065c955374cf0b5ac61222d65a8c919eaa8599a62c6324a98c3ad69182dcaaaf614e918c36ac1ec6797162c2d68b8a99925c54b07514b2468b8870b533c5b97626e54c2e4438cf2ecb886a4895544fcbf14b1774fcc9524166938831a62fc649334d42949f84dcbb0bb554bdaee2922d4aa89514e3146899e054aaabb97319eb582e462ae6ad94b4e51f)
(br 112
(k 8 15 0x5dcad93f26e13e9a827c59a7a0bd4bc4cd35554b190f29ca9896a462622b625aa9853a66bb85396e212379532145983455b15b2cd2d08716c4cd6f04394e28c5986f1dc2f49693e2a64b4aaa7a978b183f92627a1a222c930fe61c49cab8931dc238344931222b84297225a5b8a756d232ec9b16629e5b8a4a8629c9f8a0a6e57c5c8c395b0814dcb793d56443c9b96f54c2cc5ca9a08952496a6217213e1725da925c48784c8204a913e294448409662dcbb18d2ca5ca5a9784fd2d48ccf)
(br 132
(k 9 22 0x13e1a25c89b9652aa47d0f1312e257c2054f2aa6999e32425e6792b296564af8bb29c594ac8a185ca7220cb087521e6791a9691f2be554a58c912f19e4ac8f9a6ad897931049ab612f33c56cd114e16e8f8752c246a5a23e26e14e2dd2f33cd32cc4bc488890599652ae9796143c648d1534344bf14d03ab0229a1370c65cb022f44ca3e40819a29a5c902c093f33c2ed3532224447c29a3425da3e6490f1064d417a2a4bb21e679a20688b91bc53957106ada620615846897e918ad98132a564388a503497a5a5232ba5c434c9192d4c42ec9693752448ccf1711a28f98a2b62b69181dcb326e5d88f12a2b64d84bc69966538911920bf2b6126b4aca4fc18c2fca717a0c624cc70912dd2315b25a6985282ae0d653b06b2a46649370958d34bd3106b2466798a0a71341c8ad8c2324c68914d5410af0a68bb8c758c294c9594ba96f27260457c2e65fa9a2cc2cd0f0b74e4504a6a62ab85f95e9781dd5f2aa5a5491a66d833c5c9a6314af869aaa52c1a6598cf5044d40fe33d4129ab2895172345230d114b256106aaa462442e25c889057a82166a6935122918969a225a629492ec2f4628f2ad8408d34dc25a6299210a55caa93915e4ac5245993f2726285e94926e5549c93525a185832c21225349a9a217648c9393726a5349c92d65cbf0548c2057867146699721d43c84c8951724190204da5a4e4b95c44886998a13648cd103f92234424648976524244c52fc314c947d17)
(br 104
(k 10 22 0xbd4544554f27e0b954d7915b10f33d6f04099eac9572964dca692b24e3149e8aba6608929a43d6916633c2e426c49ab61366786795e2b2112195224629764fd5b1cb4f4874b44f4574a79532aeca862a9a9b8dd0550c9244678b50c94dcaf1572dc5a4b50489021ac9331ea682bcab942142c0b2a09b8deb997e4d4b8850a1e10e2bc5a8bf2f42e2ab9ba8a86ea669784c82cd2d19e57426cbf4bca58ac96a25e6485752f53487a3e18a284374cf0caa7a9685354b1372cc96a3e8b85d857a464cc5389198a13615e9982598a33c1ac9690e978358a9132b28ab84da5a2f45784fcada2e2cc9198a1763a85d8fe12321eb68c516a2a44689b33c20c25eada721766486498a498604bb3323242ec4d8990f24fc6252b19e30297850a72adb2a2084bc91a5a2ca15e9184d8b18bb272ada5e67818ccda4662ab219225a2ae2cc26c57aba979895642bd350c945d3d049902136508338923145e8854541fc4bc751321361368a8af0da2a69f87b0b695e9198a2b63255912f09ea5a4d8518e62bc2652313e53848c830a9ab68789f1362465799e07928c27cc50cf26420c9c88d1125386293617a2b64bd95454b312f14e2241924d98a18a9191624621e1128b8b309b33c9a8ada46968af08921456443d392f4bb1542b64d89e89994648cad98a18a2d4548d61523f85b92329c45cbd0bf16e29c26cc512f4dc3145e51527e9189b92f2bc5cc4f8850d64f53524c454358a694e0d627d3504f8518d68a88d0648d69ea5e4589191526a22a2c656464a462a8359160aa8b85e9172246e97648a821711534d4a0a2a2ae998c50bb4f41465a99e22a13524c4d8bb2d45f95711243c9e8a118a4cd7317315e045ac64ad4121e2be664a14f42d48797627ab79371ba0872842f2b1aae4e424c4e4a16545c8a09632b64ac6e95e13d504ab90f5c51519e9788795727e54ca684997e52c565412665e92d0b197a2be43c5da7a26e1722f50f15e679a915b12227ca592d16f43d9b041ab62440dd2ed5b5e450867a1e27c49d3d5fc282969574ac0d22a53d2ae2644ac29d0f0a32855b14d27a4898a91a6211205cd2f2451511225e599692fc2cc8d04c90a8782fcaf45cdb)
(k 10 24 0x6ad4d12b0f222c57a8215e3aa5e30e53c998bb9150b9a2a2b29883f94aab8136ab91611624c4c4a72bc5cd635342ae989731423a84ca6629ab4831d630f25a455d155c461a5e14230c99aaa5f80f2bc8b9898aae4c97e29aa4830cbf2342dc668bf5a45f445a6a5744d53357c3342344296355c2ca2e25352f294bf1393145a44bc5f8b31e42653109925e2a89791650a1e1426986981543e88928412b2044487b2844799a0fe528992cc6381a69994226c0fa50a6e2bc4895b089294b717614a6285984889c88b32e624891410555b4b3284244af0d25a429226607557504af94a5fa2e2662aa8f88d03fa9a2246e95b22a4888fa5a54cac8136ab8c51124885a8912bc6e8aa85db2a9685a8618bb1364085348a95b604678c314a2dcd347c1dc47c5e89119e6997911a2fc6e93d5c52f043d1f15e1069688d16a4097922a0911764b4610d32fa2fc6e96915e8a94b60535029a9a0fe1166994a37426cb30c51ac1ed530145954bc1fd4d4542d68fa6a0f616e1ecb329ca1027c5da8626c9597326e176a993f454a688786e95e6788909b2562244284bd732bcc503150f19e54d810a15cd3d15918a29d2f1762bc319322f43d8878dd27c5b88aabe624b889e8978962243196b534a9aae4b428458c9694e4ac29c9b97655c5e8579730c52e6a68ab9322f449ccf09ea9a5d83789119e44ab69184da669882ed2f09f1768a82d4cf05a99e4fd1f2b64f422e50ae2312208508a20c52b650a9a1125c49795b24456d310cf54c9a88fa2a9ca925c8534930b7186a086195b14a5c85288908111f24e4898a18a4d85297e4fc31417e499761343149b08a9162041b4bb2bc0dcaa8eea0a5e0c32e410218a26c870eac089912d14405f2bc27cd35344389921e112aa8c0a824888a8264504af2ec619225ac4d82bd150a24586118e5fa5e22a191454ad89b2922826292d23e149314814bd714e42ed6102f95e25626ca511518e5f84586b5241bc618b714aad9350a54cc4d51f17250899857d150f6a49411262942dc29487045942a0845926282ac824d1514217c6b08a89121e18a5084da821dc8733e25a4f8bc9261d539149256504bf4bca703688f912112ad9692e42ed6108b5049f8751420a695e1c45094a4fcad816c57ab64f42046908914a50a920a52ec2ed4927a2244c8a11368f98a8b829d371360bf14a5782a82fd4d1262bc9e94eab853a9211215e5393643d2f053897a2a4dcaf2b69982948b15e50829aaba5e22a57a5612f2665fa2e25e24cc536c6544dc3b8af18e4c863942312314a709930e31862a9a15756d1748c22c2bca31120c32bcc525a6e992087a5a2d5811ba08927a918cf26a2566e9334c429c978598a718a9c89ead2594a10a126a4bd4904bd491a12849198a12f31581324b080d69793d3122ae2bd2310e12d48c6e8a545c21c4f5172464f98a25626ca7504a9)))))
(br 135
(br 112
(k 8 16 0x5fa8ea0851d5933c4b429c5491229d2d2ec1129697217650cb98951dc14e25d471a25e8a997e2852f08917617267aa21260bd4bcbb12f33ca8a620bd5045059929a2e4bc854ac24c53314d1769589a8a1868ab62b6519764cc49a4e16529c4882fc1dca32dc53c9f0bf2ac2fcd3284478538ada5a244479312ec6785a4a795317e9692b2e424c4bc5f95616ead84b8be27c5185c8f61d420c4f8ab1a625e2185f17e28c2fc5184987e3d94233a98828c558f62fc2f84b9122669794e26628cbb2f529)
(br 109
(k 7 17 0x12b26e58ca988f2944dca993eab85cc39a120bb294428c51dcc09662a60bf21449a96564aa9510b494d2fc2b252966a094726ab288a92930c2248b965252668ab9a204958c99a824e41dc4ac4d4a49899a21c4888f18e324244b716330c1229882a94a54cbf0534d325661894aae51c6697353ca1)
(k 10 30 0xa88bb1262ac649412320a32962fcb30b35943344389117e5ea5208c972344b98ada72599412ce4b52f05f89f16617e2ad6d4a49785face618a8a3e14620c5380cf18e59845ad68c89897e50452c96a126185c95625a64a5e08f9865c9094d44bc6297625e68a860c34cc2ec2fd291a24e52726e23233ccd2128b89a82fc4dc5ac97a62ab875157335632a694829cb91a29989882c69aa62ab85099a8a84c4d1212ce82250959496894a3e04f8b74a4b92a62a28b8408948c52e4bd0bd4542945c8a726445ca91a214e314314424a71025449eaae1725482dc629432325549a8812a284aca18a6884f4b94548515b22a5449e93315145c9aae615713d252978b72e4548d10ea50884a5a2528f96611731417a598d1122325650b3284172629354b41668492d2625cc8912947ca302e52f2a62a4a09650b945c54509192142295291174b48f98a6184d5090b34a43151924e212146598488874c46197a09114a29c38881594770dd1a24c4a91922e42ea9795311945ca7aae2ca4d52d0a7a528f9769583c9871861c4539590d229460453d1f022d4f156c091f2561165f94e31455c04259b029494705f97a5597911217eab827d3d4b4a705ea5e52c9e9570beaea9698a25e4f4cf4c418a18a968bf4c4c315710a4a4bb0892044a454885112234aa96917515b0ad942988426a4285432aac083f8c547c4085eae6d08a7855cb31161669e8bb25a988c30f2388252538bb0bf29e50c96aae25244a6247d592e412719c4589725a59931186b084c42625e8aa47c6184a5572ec30c672e43c9612440a75a42cc4b52b15b2523b85191212b4b453a7a1126682f5291765fa622560a7285316844f43089697aac82846b1c4224629022ea8f8989225c93219a1e4618c514e4b5410911420bf24e509561266189394f3141261dc488a52fd410912825d84994125a25a1865cc9323e56c38ac2205593241165185992d12d2645e9721e4172ac96114249cab344042946344ad8912ca55c49b065d54f1850a7a6a6894d2b650d590bf30c47cac93528624cb2a962c650d3d12a04c8ab4b462852cc51565e82f43d33cb90a522428d291269882cc1725995b60ccf97553c01e94653972988ab27a1464a49114a24c4a4c312a509415444a45451f0989412242a2ab91f29ca19472fc47cd112d1650b72fcad81fcbd23cc509487718ec598f0bd52ca712904bcb75942fd8f22e4285e8ee33e96a560d1594a888f2b6b982c2a3a522046894d47ca305f98a12a4b51f08f97e538dd24c28c8f99e077126528a88e6044a9e3f89912617a1126695956d2909798a1ac4a8a929c2d2949512e44ad1f102262688b98792a208524ead8bd28c20ccd26a47ccf2cc53447d2912f05ba824b4a38c92fc17e24d412fe4c54b14b47cc519e618598bd17e0b32f55b041aa224cc519e2622f54725228654425620c5f90a24c264b35043453508512694aca0a3a9e6cd4115218a5281ccb320453c54a6230c51cb907317e564979a29685454328e28696a3e5da1291831498942334558a716629423e302a7a7245c4ac8baa21c491825aacaa2246ab85197a9484099222a4cc538c52a248c1152dd4f12329c61a5250831433cbd50c285290bd48c48c770bf27a4bd5712f5cc55c918b49514a44a4b492f12f2ed350bb6ad2b0bf2b24f52d4c4b908f83ba462f4b918a30c988a50b9262508dd28224c910a70a72e4224bb2a25cc122528c95945e8930a72622462252916617e55ca509325413127c5f92229424c5e946a88529311a459c968b314a254710a51e428c598a52e4294c93141129b8a733c48d1f424d3)))
(br 139
(k 10 26 0x11509112a19224625a48cc289590a5245449b2ec2468f9732564b4295713240f64b41eca32ec9793f4645f9723742fc7504a906598a114917e1d4508dd1668a8918142529474e49197229a4e48f93f26625e2f89597548c59a321522864aca15046e89197e25656c136a588747c4ad2d17e0be48d190af0a526c968918af4ad410a329647c2fd33524c93142e44a99eb19860418464a8a668f8d30bb0d32e66294b26d6304654b56c5445ca465a46e84d90e4bc246b19664f52b13333cc317e8882e44dc5fa2a4ac3a9a60b94acb328e0b92248c82cc892fc224c9222918c327a0d32e44642cc6489b2e4892229982a2558af48c58cbf1190b922452855aee454d318612912b4e4bb912598888ea8f82549b2a62244589716d1365585c51909f58c699666799a3443146e89e9151192aa9988ca924a45ad392cc52cbf02ed6d14694891a324e4a48c322a1565985dab6bf85face28e46418a508a39551765f8948bf585231194cc14a4a48a9861128c8dd52427c284812c22a43a96616628462a722724f4ca94d2c268a8617637451c1765847b15b2cc4496915b5554b18350d190dd4d42ed3314d1769c85da7a4552b49c0d31394acb318e0d256caf07f2aca11920408c30fe1a6448550fa1d4a10794dc4c96619a03b92b1accd2cc6895e20c468bb1563241425997e17e3685fa2ab1831ccd044942066949504a15b44188d2cc6285097e55c5794a6d8244aaa3e2824a4c90d61413247515623e598649763743445f8a58a896b14a6292f0c54e49b852a824d4296559374a4b305c90a47c5786295130a504a514b2fc17242ad22f426a52c9b89b25ead9a22961065fcbf12a2049a8af17a4dc2e4a08632724dcb78952d6554a988114a2ea8fa5a5997614a12d25cc29392a25041ed19166629862ca6ea561472f45c82f5632ee2bc31877544bf1020fec0844ac28f85c9161121125f92a17e688dd02942ea94a561065fac616e4f83eaaa254892cc51c56d4330c2cc7504b8a0a5628264866c8360c2f4b294115e8c946296186958af1630914dc7b2fc17e968b90bf2443891629610652c2a5614acba84c97e3444f96614b30c13e96946464953142cc4a417261a5a1065994352c58ca692d0e649cbf05c8ab1ba0c347c51906a58488a512d2e4bf095a962d85f8eeb28a892d12d2cc6eaea0912fc6895e2ea52cbd2ec4ac225293352304fca35544f89fa3e23cba851a6e67814a5843342ecbf256a88668e2244890955c51f05297e335650bd0a52cc668714a4176334892d24d8428bf15e112244244b397614d6845359311948d5147c2f429a48c95a968f8459764b5292e46e89187114a0a525a959410a527c5dd3911f0aa5d912296504bb9370a54e447d49136374913144ac31441a3e1724d99219a1765c8a333cd302bcb34ac62855c5a4a6a82428af2922569797e56c2bcc936d09)
(br 109
(k 0 0 0x0)
(br 143
(k 10 23 0x2fd0950c9c8be89996330c534c90ab2bc204bb2128c93505f8b314a27266a5e2e2489092c2544a9a56017a62922848892322842948119a14259a5e6982dccf10e2fa594cd60448979020a32b8a6616634ca693930c192534a5a9ea189c840a86ac8284d305d95534d3325a9a95314b26a14b336a78a7971122be94d25a554d08a7a6a9982b2649332e29793950d490bb0910672ec294c934c9ca120d30d316e618cd212979534ac33d512e4296464b919e49c559532b2424d10232525432ba978c5296619392a2a388495319a0774ac26d2d2a21428c82ed2b0bb4644fd2d06d1fc544cf2e412b20d4b2fcc312f296296618978a198633ca9ac625e968bb2cc9b82fcc308c92f50ca985099a16e2b261a96296a7852d511429697228617114a978b352c9b89baa2849a69486184bd392c68c8ab24e0b34649f97e244648448978ab2cc52c52d272ec2a24fc9c93d2da628b330a5cc3589ca4e554c34ac4cc20c2ad2b296106618bf2cccd067ac62ed372b20bbab25c8af14229c0ee6198a1765983256d2c61d49f8b30ab29ccd16333cd34441ec678958d12dc25e54494a565984885f9a24a4bb1a6132132b299527a624a6947119132244544bb1126882ed1933c264c90cf34c33e958b727a1225d89e99251d2905452b52c978aaa7a16e0b74a52b17a17a4b8a8a8e518bb0bb33d1103456317d25a55aa22dc5454704bd9b0b34dcbb3464fc5449f8d151d1914727e1474f4318bd2ae4dca5a22bf852d195541461123ca2216d51cb1aa22dd2909905f4a4c9564b907715212a0bf24c4194212b51cc50b32a45d8b19928c84ad191190fe5646792e2525b9722324ac25648a52324b18599562ec20ccf444c3031c611428c83181b4a71472a2679561424452b2e42e4949a62c6498509861510b94452b142222285292b206395229c24c508cf1e452c639120bd29cb958c145550b72560d688a9e2042e458c5ca32ac9065982ac911422a42e5111a630c40992668648a316611226e5c9760fa24c4485b83c8be5183e8af2ec5992b3443444a8cd0891a25c8bf5541569f85ad3f53453453cb352c6683097eb085987512f2ac4c8e218a3459105f10656c538714a42ca5f9610538b728e644c50fa5194d0791566892f0a70fe314449722542969faaa48818d18958cbf29629695b2229644a5234452d3f28e5542fc5c9375f5510acac61024fd5528e1461d4d10bea8e564a196354431cbb00512f48358cba8af2ee2c65daa2176a6851992172c0a6e14715958cd14bc54431653c5396352cc192f332b28b2b22654b09894ad1942523)
(k 10 27 0x83266112564a713e19eb8899a7a14e4cc4d8a113f0870abab22b21349f0834452f33c2c89783997326658ccf19cb91332f44ccbf4b42dc5f89f24c2960752f28893f161225472e228eb1a665449e89699e4bd31067a6e10e26e24cac8a35fc4d8a713733c9f1776344dd3f1224bc28c4f86d1160da4d8bb84f85494e4d8968a765cc294f1425b4b91110a14cc93097896ada5c93d33c0a12ac5391229e3a8224a722c51852c9fa664997aa3828c17a9f94d0fe4c53314e295472fd290a109f29c25e7093114e4f4b91113144e470a2a42452d19252324d30ab0a733c2647704b61c638932964fc97858c7927a0a34cc9e8cf444b88c50a32964cc9e85d0d625469a5a4548c845469ae29793e26603aa5a2a4998cd384a099e52c848d3232aa8999154e43448ca865983252f1262663f94b13328e4b4b382849b50c4798a0b94ccb319e6188882fc9ea8e4fc2fca50a52dc2dc518f61465984a48712a51c9e8b91664f9c226228628d4705f2f49e95b2c62bcaba5e146172968c19652cc6481512450930c8c87909128c4389b172578a592f2840b3262319723243a95f12a21d113144bc4bcb716669826698860d4f0b759ca58aea5e0b4aba88a62948444a74f425e53a12708c52248aa561470a50bd166448a396e2fd290525292fc91147292aa858c2f5474a5330224bd16ea386d0f629459926708c32a61924bd152561861128c8a909142464898a666281a24f9470a39264cc518b329c4c52b38451d0922a4e4648c34d4888cf49c1665d4cf0792aca5156264538a912a2845ea8e0bd51c9999a19e498a7a5252c6053d13728e518bf1861562520892f4a719e14e33cb909694e5f84a8935cd4718634c29cb319c2cc0bd2cce129c14214e5e84c8951165f8d151c578d315630c59926166334698a3156678ea1121422825391104197a94a8e3749e8d31862e4910b71460e651c2dd3d29e539732ae2bc698c32ca56d2b0848835942cd571654b450896a626282e4cf0b312a16e4bc9e94e1814bc2dc5c9115644b4604b74f4cf07514e6689689989524c245112fc2545e45c92f29cb49592f4e1232aa852cc1a124cc6893e04dc47946a085390656cc53242c68c8c94552303589882e44093121c359374b53314627a28c5c8948a50baa62968cf4cc222969a2a3826634c848b726c85054936152194418b995667828cb9344089504409093455b0949724685dca929c10228ca92cc20c2e48914e34428e449710ea368519664c83b8a714621c2dc5b2952d0831664ccb994f1a24c4bd0ad88b0a9ad23395213e678408a3112598224a72f42cc8d12212926c5484391225221cc89720c2208a305d1165994a88a5e25a29459888a6201b485222979722cc488774a421c949265f82f4ab1692224f45ea5e2c625eb4b0617a4cca8a9a0ce55c4c55121226696a8e0ab2244b421c55a222f43ba6216525a4448708718c4f87726e528224872dd5312f2cd2b3846181472fc6890a16c5981525c8a72b614e5190a16c1bcb32669784a48914623c28cb32f42f456cd106f2cc77022cbf2ac930a72dce12a61c24f52b18644527099a7a544ab8c506d0ee5f828eb697e4984449e9c22780be5b4bf1322dc2fca727a0a74bca91911554bc4f38461a5a59414e4197a0174a73845c8991924652f18a1325faea0a92cc5f85f93217e5589ba7a208a89290e14bc4bd1105d4f44bcb989e2a24f4a389ea9e5fc9485cab69696504f2f55912d27a2441349904d14e5f84c8913465ec9e90a1dc4ccbd16627cb29571ac2f42e649aa24444445e85eaa2b182e4e1132424ba89315427a938278a751cad8c34b4b294652d2315e254bb)))))))
(br 90
(k 0 0 0x0)
(br 109
(k 0 0 0x0)
(br 112
(br 105
(br 103
(br 132
(k 8 14 0x96936a09590a74bd0f26655d3729e23ca91ba25e24a9b829e6689a0b697a5a17655c7712f1a4b313314e1022eca497f4bc6e8978a72768984d99a4284d89996616689859b3e55c5390f2342a425a5494d276524478bb4bcc304092b12d43c9d89688990a25c9f10f55c4994a5f85053706916e55c5f87312e5442ae8c95526a504a888133449466895a6e3ba7626e1a48982a54f4a499889a1e2fc4dc685714bc29ca09350aa95b44d291374bc5b84bc8355c4dc5ba662da5a0a70ee53c49496a6e137504713343346b2524995a14e17627695a5e14e2ed1309299a14d2052f43c29c27d3723c2924b8a08ee2dc4d89d8b725e524a705392543d572fcc1)
(br 150
(k 10 24 0x4a4b685b07e5d8949060bb134a885b204b90ee0439724088323c5b84792614a4b89b89710220c9f09b1a4444750979132e4348a51171cc4649f12f1724b8932b425c4dc5b10e22c58c8b92b12e4d84d16e27c4991209b9572ecb92344a44c50f1424acbf29e25e21c8b8959024d8630691b4b912e20c5249493e12f29c3b89f2242524f894a1e2e43f86d30c13ebb8a72922e51302d8972044184389ba5e44c418da5d8958831261d4538a123409793614cbb2e4d08a110627c958a7021e4395712e368a70fe30949142172524812fc22c892940ee878bf11e24c4b875022cbf43c508971064dca79724ac5d96e4293d1572664a45844dcbb111554295294bc4cd0f2560b604d4bc2d89786e5d82d8bb27c248998694ac2524bcb943c8710f10f17225e5d93d1664388214e21e9b89da162aa25e4fcbb0923428795721c4a43aa922929eab210e06d2ec2b45b05b10aaa89993e9782fe5545b4bc8595126659c21c97a7a298978d22660da14e99a5e8789e0412b44ec29cad4cc2b59b1751241dc6d05095a23d7f19d2b6b185ecb796911e42c9eb3a13621d2f06d28658c3713f26e2dd330b756cbb013d692ec3b89b95a56c508a72664f84ccb718627c53a1e898878958da17634a21d8d21e42caaa5e1762141b50f2aa16c1b54944c9e85d95b2c60bb0da9791b2c619c5b21e26e2262993d2b45d469256b48d65484bca50b91521292ce979510ee25c1529ba7a4cc4f5572ec4ec2ed1322eb1835a564d844cbb13e4ac8f01944f27c1021dd131168793d14a21e3592b29c58c5284288108114a22836a324f8a08a0ac64a4888aba5e5d8a89a126695845c6d2662dc4990f14e25c4cc9f25e1784083688527c224a71262e45b84090f13e528b642cbf3041025d86111e2dc8c8a7097976102448b72320ce21420c8b29cc103f88b2fc4194202388722e4497620422d2b09211722ca10ea5982047f2b246423c2047f22445c55c9b8690b7584378fe26cb307513711e4489b92626cbb0a125cad0b0aae5a42049b92f4cc4bc2dc56cad4cc1d55755455c2d8ce13f4cd2b0870932dd0f2a4cd)
(k 9 21 0x4aca493d09a93d16f4bd2b2fe2fea4ad20da5757b09b5d426c9f14904446d2ed2f13e2d227d1312a09b0da5d8c693e5f9822b644cab93d12a27a9595a1255049a8445594dc182a48851422b4baa2ea8824c8895912e464bb0c10932043b8950a525c5b8a9166285571112aebd84989e976338548ea15955c9791115725e8c8ab9522a2348a12b426c528a129224c4ad370a91d45b3340ee444bb2fe2e44a8fe10a44456824cad2dc5389794f19c9b84289795aaa85052f08544d7f11358c44c4ed2f2820f2888ea15759c9b8b69315452b15d27c2228984448715a44cbb0bb58c44d3d12a2924a49e95755455c9ba5630e4fad225e09b444bb0a4a6e19d131262325384f92a27a4452b04294e13e4b849a9e126ab8aba562dcbf30446422d4110a2dc4644ad3724c2d2989610f2495650ea4f45da7e0f2bc949232888abaa615a5a41ed794d44d450a9e12e1d45551929229c2b54f4ec2dc222524bb2944a875152222568a14bccd4cc25e1844a84f87713f44c4086b2144ec9312f55ca70a709f1841261aca721416c4294a5f85f9761424eca0957236494b08b29592362529dabe282369830538a14a52f0bb16e998584871290b959d73036ab22ecafaca10e2825b91755c45c56d412523c894a76a88ab853a5e6083784493b102234a71422ba4f8bb0a121c4ed7344ca9061913102428930b72fc5c89f15708994eaf8dd09f12f594ab8ad0af90e5b88b2842b4a88d211b25605e1d55f2dc4f8ad2ce2ec771656841132dca14cc4985c8da548ab83b952285735a40a9224438548958ce4cc5b926538810ac92a428bb09310a5281b49a9262b60e64a8a50b629c890b214e2764983b89316ca90d25685f8b28fe4cc2be205650825495b0892b4a13350f)))
(br 133
(k 9 16 0x5685194e4ac4ac898cd2453f13d18220c438292889822f4bb2aa97848aae4dc54825d630c695a58c25e54854922538304911fc1fc2049720c2448745c2443a91e0a717230c5e8a51228b85395a0c329ccd11eaa805b4bc8c94e1b41dc4b8b91663f96f45c479764ac5acac8b318d1695c44f4bb091166aaaee17614a5398212b16329c91036a563a8538a5166aa842885204871221b44586d14e5c9631222249711e24c3b9761221b4464a72b53f0a70cd2b429248942276958b58b19020ae3789faaa4aca306094e5d8958910bb1b4a545cbf4b40c69522151719a14a2b4bb2664b88f1822c645c568c311e488932562be2be9889714a32c5981bc9109123cc10988de668bb0c30cd4ac23c910912b465851966256608bb4fc2a426654aaa52430c9105b2ec5082a48912a2045290a3052f29c2ec4a44acc12b2182368b95442ec48a6625214e4aca4aa2554304bb5a44a424434a7e2cc2b5310913040d24886d12f525690b314a2e42941b6352d0508b285da62b4959224658aca5a1663c869089494cd2fd27)
(br 93
(k 10 23 0xd65ba9621d3716909125aa58c145c2453f0c3a2e5c42d21ba1e8532a4b8843a5a9a8c149c15a2dc9711729ccd12f15a12f2444bc7f0a932c5dd5715944498a5a544a594f06089b25c488a916e02d8cd29c8903045b29c988a52a44b8538a92cc11266a32968224a712e464ad1310914b44f9968b845c23ccb29a304b716622e4f8978490a4a5e4895929a1529a94e93a7a0a7a4e9aa1204b54945c58ca730456896a4e14a1362946f0ea15c32d1b12d0a532c872a66689304484087524e5c89285b27c2249119a122568ba8f28b85c90e24d512125f84f94317e0b91ba9aab25342a54118245c56a1e0a70892322a4a518214e6193729e9693f0dd1524fc3b8930712b46185b93e2e45994d13f1750011612dc8ca9255d2f29a53a4e25a282a991924e13e33421d0909f996548dd17210e54ca08b92e64dd2d0cb24e5685b89f2f52f43c2b449844c499192a2294a695a8789f09121c9f897a4e2e44b8b346c15a25e232538ad226968dd2dc9fa22ad84884894e2fc5a45e98216e16e17a9784393e26c9129e26e3f848a7e1b413e9789792212712e978da58cbf0609222ee5a52f0771fc598458330971d4a894f0871224f84452f1b42945697e2de3045696ec688989116b27e29c88a5ecd85f8a78ceb1a2e96821c5f90a5745c89115a043a7e53827c60a5e45cbf2aa15aa7829d3f17e9a856a6e968bd1310a9294cb0c115217a4b4659315655143c10a32cb70428ae2a45d45b0b71042dc834bc2b4608971366185f92615224c4389b16627cbd425290cb16626c2dd4b1273349e87f10e29c5f84d84dc932b4598a914e27cb3843a964f55310f13f32cb98ad085464b98ad0ae65cbba1e9686d1162cc4d9492ae29e22c4d88c81b4668912942e5774b418d091125345990e14e5697e08759c5988b49c1965f92e18f0ea4d4b297e43c6e8c38a912e54cae996020ace14e8794a25c2ce5f98213d2d27c5e82cc19a244a521c14e6093e5f8a9444089a5a4484489f2144b51912d4f45685b29c4b84b97a21249c49c4fab65dc549960f222456a9a374b74bd33)
(k 10 26 0x26c4d4a093b5545c49f26246c8c94f15a0b893ea695d2d24c4668c105f06093e2b4aa95f2fca796e938112939312dd2b05685b10e5f85f93e4ac9ba7e1352765f8969271274d57505696e4eccd0b921c5d5372ce8789784fa2e1422f4b71271b425c5b8b48ee8482f42154f2765b81820ea5ca5e25e568b32dc4bd6f09d96e64d670b4a5ea78488b797ebb89794f0bb982a5a2e968a49372b6254598b90b72b616e5995213327cc149c0772b49995f10a135372ca84aaa18203f9460fe4f85198227e5f85f8d68b95327656d2d1521829989da12b185bcbf1114cc9f9174ac2f42f430d2d27c5289686d14a05926e26a179421dc2695229a4296e25412f5dd2d2fc1272b4bf09a5944a8850952f4ada1212d28cc10b718211718622c609462941bc619890b654a5a2544c45697a5ca1e16e0cb27c5a4bf1374cc5745f8c114aaf85c8bf53d5533626695856a7e023d37254a92ea12a22452a124b46084ec5096e17c63d2712b30c32c9f28c1425b90e18604f9822d84254f5349396e21cbf0ad17e32c43ace87926948aa9690ad1692b626e2a4ad224528244a527c584b34b41690bf25c59a4eaaaa21220a91ac4fa5a1062784f97e28c528488ba254c10519860fe19f4b49f45c5444ed2d2fcafac60bf18659463c5f8834ed552a60baaaa93abe12ac685b8cb4bd0909f0a92b42fc58d1725e96a7e13b4bd2b15f0508b2a5e2e5692246582e4891522b52d13f19d0894bd2d27632c9116142432c9693f0b72444a8b92941bc49c9d854aa2085224a99751974dd2d2dc6590956c0a5595095345744bd2b1961945682b55d142449694c427c2829789114644cb70ee25430c4a85b9610a49898f4ec16e27e5352f146b28de12a5284f8a9175254b388324cc143c2aa2b4cd29604092b5bc489822b41169799a8b86691e1822dc2793e1829f857ca50379862b65b866a5e2cc256b49824482dc978c129a4895752422e56a32122091304568b34b4c6a529382dc4389f45cb18608cd4bc12a0e69793b12e4a491146534534c149cbf12d08b90649c60aaa11749c4789f25e958abac624e4ad3f29254a7a056a5e938b31092222b4548608cd24e2a45c8ad4bc3305fa5e4fc6589b1062a459a7618225849c6f18c1354bc5495f0bf1524d5130cb2b49f0bf18c5ca1e18229a15b22d0f13e17e28d3f0b91c53b24c13f15d2f16624c548549724393704d8cd4bca890915217e5c8c102e0ac27c3f0bf19cab8b326ea984ec891870572766082a59713e44a764f48c8ad56c56d9f15512243a5e2d25f843c8713b3055f0c153422422456ae2ab856860ae2bb8aa89f17c9584bc5f90a07f22c4299a528848c110908910a16d4908b32c8c93d15a2852f2560ad22454a6a2b6182a6a769384bd552323346084f9064acb30a92762fcba92719a4b4bb9532ae9884ac48895a222f84a92b27c5d50f4dcb74cca7))))
(br 102
(br 103
(k 10 21 0x16e4441e559053d5924d65056825cad16c1b51944444449088916464a08598b69585451106d4d44ac56a6e2329f94f14f5cc935ec48c4fc0c1214bb14a1122cc676346d5241192ccad937292a38549132b4a10598a91d44b873062c792941654923214a2324d9120da25c992ec12c16e548ea2d8464a48448ee246498255472ee53cb19562ee28e9a9525989919c191464712c62541cca38b34949b85489ea328888c8d20ee18c4ca8648c4dc51c889375bc5e48c86e4d4932b42cc2fca9943246a388513625c2c8498972b41664595650aae0a89111e43aaf20874ac9514127a568528a091915751c91926448465112a234825d572ca464990ad12651ca90b328e23288b121520853044c9111665d85952425ca14cc0992a4ad0ce09218c3f9060a90a916c65cab89a0b63c82d94a16416d2b51c4dc152adaae44cad46c46c52418d551064ac5b0fe4584083b91223c4584093225c1650ea3f91914a16c4d0b6608972ae1cc4587510a116529120b0af6214b283fa624448c9822c8408c6119292528ee4d805e4c8b644406720c891dcad02082d8268250aab4937302184a50935d4890891e4b32ec15b67c5fc59a262fe26889ac64949b8fe26e15aad8adaaa2d215a58d7507f26565097aaa9eaae15a0b6ad210eab89a10e3a8ad04659f135a10b30ec7f07f5d424ca70b318607f5d4ad0dd4708993d2ae2ae9b95a5242b4590a70ce4b83f9160ad2641325695214e5f8249663a8429490f229428e4d9322ccbb5ec22d2b4fc20c5b89e88c88130409a22cbb0f211c558a7264549360609762944287514e4d88b16e4485d83a93104b8ea24d8911214e34897849afe51da92a414e51c5b15625c34932464ad09914a14a5b5691562b4898a7052976a49192fc1122b644cc4952464ad14e2ac4588328405b4f4b285d94726e448a911b4aca52221a4020d2f294b8ad227650589224248690f226832832aaa26c276aa91228eb192b1d40fe4194225e22452873136151494ad844a6e5491b2322325d95a59a66968126528fe2a45384b8ea20c4bc918555191261269295115148c554a88d20991636847f4b53f07b16cad0a38e60890fc8316e2142c8ab1323045f89d82dd3b09755c969261263984b4b32ae9785495524a544692b53303f8598b18b348d5751c2dd330b714e2ae182538690f2a38ab12e2648322c1b426cab94f17e495334ac2dcb294709b9264bc1dc1dc674d492aae1a42948503a8932cd4946c294408a0aca0895fc16c610a559421c5b89a10e14a4cd472cd2d1631472cc5f91612d14716cb79412a2569651823b84d81c44493623d350ab132a090a246102978ab0969232041dc89071037141554b7912124b32941264d932a49768482044487b57c9693b22e4dc4b8968822acb788305d8832645b8ab05b25c25c619522540e45946110213244c529062dc0da4191221c20c969763b89889993510e0871dc83099952a0a5a12d5052503aa5aba89d93325a2fe20c96a6a8c8ad9352de0a92de5e54134254c34aca8d9260549125042247724c21cc31565095a0388ab24c7312e0ca1a421c6f09316cab95211219c8505b10a2c89a89589fa3223297a7609a2ca3989355c12e4995210950485044887214a18931525b8ee16310e24c41aae4cc630671125082a42d8998f62ac184831330751dc972b45088516322e1129d913152608569869694e25a4ec24c44d3b14ea384992a1125085589d97724d5707531a276504368b614e618a08c358c27653af227649ade0498ee44c4ad1b2662dd411632040bb21d2d14229c55a5e45c226448994c444c24c770815fc2656d0891322b2508ab14e2263b97913535159312302bc9094942641844990e22434879255652fd0f)
(br 93
(k 10 21 0x850de12e22c4793f14618cbd0a486a5246f05b23c61d752f43f8a512222c2b83f8912ad2305e8894bc458ab15a2448709fa464bcc302c221c52a8e4645953d52461d7509115d2f0fe2ac7704587717a5648942c4c817a0fe4bc5b146a485e85644825e5d53d5245258907f5452704d93f1bc2b6a4a5e14a3f84b4ad5d51905391208130452a360b31bc9792523626cbd0892b48884886f32c2ae14e5e91228c488a50a511256a5a4b8968970448c115a5994312228c4d82f48c8b6244a72da1646f23c15a36881264264938389363ca2e126083294448750224898de4652f2f44248c92b05e95720c518ee43895a6614112f2f465ab63184fc969412242251930c2244657545c4c94e12d0a32a68b81475ad2d0da4490e2ac77020c9686d5054724c25ccb266204ad43c11b3044b54f26c5bc40a125fc23242424699a5a0b69e896a224d836a361e53d4b44293625a4494b2b61572224d840a5a25a2da6660826c26d2d2aea38b2a3614e9e982448a34b48d8ab246999312b65ea5e1572464c51b2a25a48c8608fa10a0710dd2d2251708b17a28c2da4e08922c7f04190a28c226448a32f50f08508b2f44d88112e1022d90f0814243c8770da4782369e8de1fc1dc27a44a5a978a3af2089236a497945c1364491e1125255b0a75442de1fc6f25e23cada9612f2248da6611693896a1e4884650f2464dc9690902aa5a1b4938930b2067225192123b83b8b611242481117444ad00b2ac9790395252f16543ca50792f4524a70a54641c50912623248c4b891212544ad32cb70888992ac1191b53f112304988d2902978970ad2cc2444bc8c94a25c518ee053c574fd570504855b4aca8e32cb189748c5b428e42a9232c4393d45c2cc2cd230ab21c9308912311342c6591120421c1044c8a49124083c88a2b22c865a7a978448b324c5589990b07f2cc958859462ac2da4386712e32c538205335fd2f18c5eca09492362d244c9588725e9f95708714342c5589351c770b0ad212644897a320eaa484386712e4c9162461665244cc4d4bc898b1a7aa781650b2ca10e464488c5ad24483a93d52451c518630a490248d3d2651704095d0eaa48146448ad204995452d0458870a514e428438ee9783b956166918cb14724c26551424122c589926611726a0d89f9512922922aca1a8e96b760c606a4399625e0ee8590a13249842dbb22629ca4a46122102518ab0a48414b436933294134990a51562cc0d92604329c0caa48a70048512d0a70da3b86a12642c51996d0828c929434b4559170ab44c2ac59852a2ea483183912265b0e9384b52f1562660da3985192608a14a3b95632c50d1751c4bc6343cbf)
(k 10 21 0xb315a31e8786f10612e0bd48c8ca4e0895e42124b889a4e598990b4a6a2d9192b449d2b15324e524c792213f26211d4715654c16e17a762f216ca092e26a93a1e5f843c7f09a1bc71046c96aa616d46c87943196a397e2dc15a658a5169424ada4e43887a6e13524625e9d89d89105e8991d454a5a0ee3faaa27624cad25693822e51a5a58c12225e3389e8992a44783a92a4b81d85ed2f0911bc7725625e4a91727623c8912d161112a4a4603492e19c4f0a30ce3792b11e5e85e83b899244518591524acc149c2a4284106a093122645c9297a131214a08bd2549d9121125685e8ad27e96898ac217a12a9785eb1e1642553b2c28ca1e07509a92f5eca588f5a41b825c670932a45b49c24c2d96e4ac41966a382ce9d92349c5e851a562f297893a2e1424ec9296905b276939190a112e1cc9faae232348918c31568482d92612e4244287314224c49c5b52488837a2e93ac64c527114c314a1865b82d8b7424358968e60ce558870b7156878931dc19c28c16c19d6330c4988749c16c19d2714696815c438be4c41cc464672250f2f54716309eac61ec5b8b48b621d2709f90e15684a5e24e8b9160ea06912e48a4e12456812645a4e4fc890ad624bc86093243c2464c460a4e4fc958c0a1e26d190cf8692b487a1228e4fc13f51c958ea448612120d22244ba1e21e21ea39425ea665f82a4146918a91235849895a26256419d494d48b88ca5e276116528b30d2b8a4e12d18f0994b52312322c338b09194ec57c265592445853549c9b89388c9692b45489145d5510f10f27614a9792a12a2b4bf2a60ea4588792215a548b312314a4c49b90f2dd3313b17a27e2cc4ba5e4dc9e9172c61191329e83b87f2442dc48c7f2b45545f21e93ab622e26215f0a41d4569324c53d2b22844cd4909e8fe4fc4795293893a12a88458a312e14a0e21dcb184b10e2ad3f08716c24c25cc35ec2dc5452312645a4e12730c899672a6a59370a512e23c3388c95b4b449d4b0de15249d3f45c4dc2dc9889322c9fa6612a033aca3098d2944fc5f0d2232264970711421a4bd09692612e618b72a50f13d0618871263a8952320be508a549c49c4b1614ccb351ccb29c2b4618568fe169464b095914b2628b848851c408ea14e51caca5645c2249128c11251c4894e32c970a315524419c3ba8e3f83785199667c9991309722cad4fcbf0568911469f95117a558142224bf1962b53f11655c2fc6592e20c999664dc30c1d43042aa3a92e61854833996598339120ea28e658b22be4fcad1590972b42b416c4ca8e28cc34bc2b42c26592d30c928c111648827a56538208225612a24c84cad215a14eb0862db5065b3ab08554994b4b2ad203e12a32c3b156ac8a389144d3d15925a2aa4f44b56115a634994bc09156429d474b45a4b996515a898951695457502d24c92d17aa38ce12b4b44a89317acc8cb0b312d4ad5918722632cad12d0cb0428ee539322f4754c41b4224ad2560c12f69693263499891494bf49d0b)))
(br 132
(br 93
(br 101
(k 8 17 0x24e94b3e166998ca2523b8ad0de539374bc4996b2a625c0b633e9989985325c22d231ba9789793321c03e52a262d6266979231ba9383b8949a29b84baa25b83664fa662669f9512fc44c29c2dc61c3b93716e4f88329417cc50a513eada5e0964b85284192eb58931ba8784fd7b07f4dc1fd8d10e1244b816d2f2364fc9b8372ceb484bc872325d4295131a24dd3312f13f44c9984196e25d0f043843a6e43c9325e29430881152544ad0a513e25c2950f2fc1043f8c38b65444b92308995a9b90f264cf)
(br 94
(k 9 19 0x2195a29a8c946186a58890b31ba22487046902146ac86e9a91844489a9492522e89225a898978d49122a461d5b0771ac23d1306128c95823d355c48c8b6938a18a34dca71221291692445246b25a122bd827ca7a5248ca0a669b86e90e2462d8315472465183c8a693328ea796f14e37453cad11e93828628c959795a43045b1412b246c93a462f25954d51c4b45e52313629c146c79795a45e4c10919362a45689f14e2d81ac4292e4383c84d2f22b54d4cc51ca6862a4620c1bc1744f982136314a992e2f251ca9a4699ade37453417c1a22f87d29a23c568a75fc95ad211226cc108908906f25c911521e52d4a52f2dc15b1866893e2a456851ca315612928c17d2f34443817cc5194928a990609f09e68854d2f5fc24cb71064948909ba4e0fa20c3a86521cad25c31422408e3287708952cc527c0be4b89798a518a915a9f84b8a327e112569411064785d4890c2a68c1097b0a17550c21c378b709eba82f8870944910606a96a5e27e5488511e448378813044fc2b40dc8716e20c4fcc32245d0c328c24e30c44a5e4b94e3750f)
(k 10 25 0x2460b60de6089f98a5f89a96e50423413e194494a511a244bf16e26c224c551c54a5e2c2ad88da6e1521241829793716c294bf33c4a44fd2710e46c0b61dca70c51ba5b85b8f20b62569799ebd84ac8997f5ec5389f1565f83c9131270e23b8628bf2241dc448c60892dc678bf10e1c48b18b204464949820b64643188b26425cd15a451c1dcc51a22045486296e374374a528c29c29c9f0cf29e0a39350ccc193e18c5fca54bcbf1520bf51c9b14d13533c2fd2f2a69f8dd0899524645194d12e2fcd14cc4d53325e29c9585b8871dc0e22253522cae95131429d1908953414e3148993e5f89791a13e678a098216e1464f8a71825643048d17e94853423297a66539290e24aca088329430444c8926a5484191e1124d422454a7e2da4b88d232688dd43c1469180235271dd6111620432a8e0cacd94e9789391e14e1dc9712f53c16e21d271464f8bd84fa664d84d8b789b29c97a6e1472d29793511e2dc2344fd3316e4dd1b11348ccf1ba09391b4d54727e26ab696b07714a315230cf2d6c380b628cc99432264481254714a59d6527c10ebc98a18c19e51c52aca244814bc1344c8c522cbf5248504b99e19eb386796e52c51827cc50ee23d0f16b2ce5f82fd333125acba85b44fa6a56d1b2aa1baa88c6a4a34256d1929aa385b9250b71c4a695b49c4cc8d85f91b2d69f94b2860cf46c91a6e19e8c84fcaeaaa46ca594313e5bd2505fa364dc628a32969a8214bf49d490bb851a8e28e8994b4fc10e3f83f97e17e998ac8b628e59c46d3f44ccf02dcaa8ee10445a524cc4c8c50bf1252b53543c43c8995b17e495275cc930102978a4ab225256cc515631e5f4c326a2b65552349c1494bc269431635d52709789a438911364dd4729c998448898a32144dc28c4b85b123244528a90a72ca6094b1230b6bba5ea383c84790e0855fca599328c5dd1304b8ad3444587731a2a42b4458a910a52a5e11e91a5209b02d902214449822a4224c5097344568dd4bc498a79694dd332dc51c63c27cb310e214c9a5e5dc51d83095b6a2c6b3a4604151c478935bc28c3712f24a4fc5b12f2442c250ca089f59c05b294870a52144b842a4609a8aa3049189a214a712310e60d474bc558934cc2142157f14a2cc1dca714344c45a525f81dcbf11908b24a59c2bb4a9789716e0994bc8704509a1f85b96744c21c228d121459c1dd2f4dc20c4c8ad182d8827c4d0ca2cc6e8d109ba5e5283095ab489b92628e14a17e26c87166978ad11324c9b89783045f2925f9371a22b567059a5e92a6609b1472ee1365baf627c688b34bc958b79294dcb183a9254fc28e5252f2c626a91aea25e0bc9f8bb937605130a38ad2b62cd2f4cc51cbe99312e2669297e2d99e2b65940cf5054759c21ca197e44cba851d4156451cb3aa6286b78a09534cc9b867843a9e4cc1862fd6911e33cb593f16928d4716b5653505f85b294214468a397e4f85f92217e584ad9820c3464710bf22c56ca90a984896156ca71523b85290628e478549a209927c528a916e4dc3047733c1dc25ccf2b46e8d08dd0d156c1a2a3aea14e2fc9906194e374689060772b48983b9064dc6899e18b29c3897307e374688ad12e2b651c5b4cc8909708992756c9b856a8e5383b99e23c6e8ea15b6942684d44d282388850d10bc21422471ca51ba3090e2a650c42ade0b88c2a3a6e027c5f09f2948718226843b7227e3b8ad861a8210e30d431732daa386454128ed2ad6b298a978ba8628a3a5e428628772e64b85f9824fc2b4a507e14a2b4cf0cf584146568bf24c25c3149f12f0a325e628ee25e608208832a42248f1260831dc25ca30832a4ad17eb5856856ac225e6783bad623c4bcb597e16e33c29c9f5d45845f98a2b628c938b72aa25e44c51a6e4ccd116d2943d2d)))
(k 10 21 0x2dc4f821e97893136264c5039a8e4f96713c20c4294a25623244cc517451c2e9132c655c9588982e84f28e25d3b43ca709798a28e4f88223c2ac8d92304fa1e1cc41a2623c25e9d94e25cb39631ac1568788796f51c5952724621e4bc5e513034a5e22642a5e4ac4989751c4b50f4ccaf8a389992229a4bd0f2569d8a39131334bcb1a462aa246c9848d472aaaf92b25a9394e12210210a8792d0ee25a4885b29c7f10f10a51c16c25c878b75cc4956524c22644a5a14d2dca3a5e09f21e2ba9f94716c4fca3ac613ea689d9555e4a7052d4727687855ac61260f653a7e3f84493b1134b457ca749d290a484551c5e52b31e2542d24293e1dc57c5952f12b4ec9186449111327cb192f04f9463783793b19c4acab51c2be25ea393e2ce95a669f899892a8e4bc12296a524ac49a4e14e08d4b4a30bb93b2262d9272324981a4454bc604504852ac4b52543cc513f15612644c51d3b0da58c9f0fe28e8d89189f9261164a5334ac2c69689d88114a12ea3a6655c5dc9d83d94e4949343ccf2fc4a44fc08521e16c44aca1369685d4bc52d130ee081174a309711e28cbd05e9124ec555270ee26c958b72924aa8e10a27e51d3b0654b4224bd4a449c1fc9f56ca730c28e4ac27c25c5589991aa392312a6287f09f24cbf04cd4712d4a49b9121c44a8812dc41851d2729cb312903f92f02da52af8992924aca712614e9b8b1947254688949662522dc870a312a344970b1a524fa4e25612b30253851ca74b44a97316125ab284dd295453f2ee3450f12309726623c25c5b8dd4dd0f31a2cc43c4ccad0ee13315548d2925e4b49f8dd2922cd2729ccb0870b310e9f84b443a1eb59230918f24dd1b0932369288d8c596e23665aae2ca12d25c2cd3351c9d82249987f10e42877156186969571333050f0b310e55c4789714e26cad13f52430c4dc9910a23c5988b32c26e13b43c358b66188b0e630426d1b2664fa5e13321c4cc94a8e27cb19555d410e1964b50f09b10e36986304b18792ae4cc4ccb759c2ce236a389baf62dc7f04395a51c608b714746c32c9f4cc15a27c3d8b6053a5e2d9412243f82d99658c2aa65a6e1292b48716f1dc214659a21265b85b96326e56c999472ac16cc143d1333ca9))
(br 135
(br 96
(k 10 23 0x13e16b2a4254898a327c9318d1b45a412f4c493ad2b28930894ec9298d15528203d9124a96925e28cbd02ce4aad68c8a904b16e4488c946b2a5204c88351d194b42ca5b854a7628c4b49328e205611652d69594e2762545181ac4aa525c82dca70b928659c8d88f2e61054725a28c2e64ecb924c2e912a889793b2324b44f8ab24e1162144ec2269d90a15c54d8f1ec5584645382da5a9d896aa62eedb9670b749c9305f14e0a75d496a762ac93a8e10a4b52f4cc1ec5b89325a08529c4492f51c7f05b45c1472664f8538f62ea2aa1b42f0b65ba760a351c5ba5a0ee254a50ab07d2dc4ec254a705d44f1229d96e14e308bbb0213e4b8b629e2aca3913534934a41470d64f8814b44bd5724e5192b14d5ccb19532864bc1f83308b0be998530b71ad3b0960ee2b84ec4596e3182dc5390a25a13e42a5216e13c53a9610a178538948b61e84f8a724a4b92724c504a8845a5a25a94a2e0854a496824d27252b0894aa210aa09566297e2b623c465750bf0b4a828990a14724a3b98a14128d510a0b0254493015294a8e4989489493e214c517e4bd730bb96e0ee5f95312551c315170558bf2152f12723c2a42fc6190a538dd594282a9894937226628a7a2e11728c53d292e42668c8c50a75845041aca71522e48c90a252464bb88f15244c7705c8c35b44797716c9ba5e3744a44a45192726644c9f09f0b6318a39260bc53d172fd2d089116214a19a12660998a34a52f5d46e8830a3106478a38d4a524c5130f25e97618607b29c61aea24c24ca0972042b0222c2153f26653822c9716f29cb7119294a3862c9594eb486a5370c30c3465a52ee9689d84294e4a9730a0ade4cc4652d2e4282715832e651d574bc2a4282c08aaa5a25a276549815845d9120b619c771316144a49dae689818445a762764b8630d602da8209e9dade1294ec9708b0bc930a713e25c12e4f84494e458a50a38b716c4b926968458771265584585382f24c22c5387f05d1ec4b9292e431849a260970b6499772dc5289d9572ce51c44c7714e64c4f9564284b4abaee62c55c9328644cbb2fccf)
(br 150
(br 60
(k 8 18 0x1530b710e28e25c9bab2ad8438389472f55b22626a9b9120b626ad231e8c842844c5188e22c4b9125c813527c2d9724488d03785b2e55b12224c6d1320c21124ac5b2940e210628c6049321c50c9ba4e53c970a312f25ca518b64c03f24c975dc2951331425c2949f1134dccb14718f10252809a9a9124384992e2cac997e0b9122438631264dc10e5193725cbb95308108921c4994a1125484383b97e1c42565c91217e4782d22f82fab2b2843912688cb26e4f84d45952f252b583303b9a2268134872fc9b9562ea28d174fc22663ca905f29415227c8728255c21c9714144c8b97217e228438a89a29b889996678dd)
(k 10 24 0x17b1e2265b88f0a731616e4190e11716e178584a721d5b0a886f2264ccbb85615929c5c9069b84f88222e28e4dc21d674cc21c991291dc6599e14e33c19e9988307e4386788f1062d89a8cf4dc510a30ba1a233c9ba661046588f1062645f0208ac85193e44b1625e678679322a634267a260a72c217d2f4cd3f020c99912a085f08733c14551159266a3843a6e9881549f1064dc5b8872946e8538a507228c204688b926425c25da12621451909997e2e40c46b1a20dd21cbd04649721cbb8558d6374c50689122e46e946c084b8890ab59cbb89897e132678dd5442042e4a733cbf2ca4c44b865204990c6374448b685290e4f8358ee05f89a27c993442fc264b290e344388979721164498a2d65e8448bf14a2e83b82fc9912e464948c53445e86e90251ad20ab1832e48b97e1722fc89051b068c810e5951924e374a5169314d48bd08119e5bcad972978458d11462f529054cbf54494b5a12f56c2e5290a34c46e8cf5d42322e44cbb227e4489494a3743142e5510995049b975252b485c8ba14e2fc3445c92e374a359c204538978872fc20c5c8a52ae46d470b94a4658449a210e5eab2308264958731314cc4186b29c26e28c890894fcd10b933c59ca505b05526e97996374a90a515216e5849aa6637498854d2f14f4ccbaa522826280c563cb72244393f04094e528cf56d1321456c27e9796114f0632956b0a70b717e2b2226c993e2ac4594a366ba9ad11e2c819816ca55acbaad228e13e5283214e11316ca50e5292a214726ead844c9f1462b456c8f17e29c314a54a444d330650ee16c5f85d1562945e85f95a29e4785694eb4816d690bd64c832242942b6d0ab2544990a711b2b64fc21c5190623c5689ba664489905b294a90a50a956c3a9510c527c21c8f0899125f8991474fc2945b89793f4dc29462ad62d65f8adaa294aee1335dc53c2acd10d12b4870831ac2e84f8409265f83b8418379a23143a8890a44c88128c2d21dcbb89e2b49386b09f2fc3925c6e92213e1865dc971772944cd5b1ba1866782d9430ee9f815a4b88d16c63ca505b2a45d05c8a95046289997327e948b093f2ae8cba20b61813144f8a919e949713324fc4a44f0a08d64c8c0a32d2856d530ad30ca1a6e18605b30c5f29e0be314448b927c16c9589723c988c18c30e68b82d8c326e178529372dc224264d111e12e5688a374a305b42d9590c69f8be4c45585289f08f1262d8a3a522e47305c8b5b1e4f84f8c645c558a3926bb8679170bc16d2729e5f8688b299e5bc2d867a521754a537094aa64fca18b929e9a81129bad23749f98a2d24dc2dd294cd1313f2324ac50c8c89714126a4995a11e25e0b6a395a15aa08ab22ead823c9594f4fc850ad4c4528c69292325449f14708927c4d0932264c4b705b91244c8c8711dc0931644c95a03b2b4958d6056afe11c5b2242f85c8990c42a47712b1344299e12e2e44885c94a1844d4930cf1dc2c8449521344790610a2dc262a3946152558990311062dc3b8ad33c27e5695315259c4ca2e2ee2143792e16e269a211210a4f84492e09325c16c9f10a9484f8b214a5c98a26619e51c899334d4a194f181147226aca7e5dc4bcb2ac2172a88a895319e34425c89089132b4a820e68b85283997244d292625f8dd21c6d))
(k 8 18 0x5688b84c97e322c1853ca32ce44849ab2ab84f88b84f8da146499326580da18a44926b9a522521e4bd1ba12622697aae62c8b933256a08a0aaa126565311412ca2ca9f90a25eb9849a5219e16e5e47913f1542529f83ca6649c1e52503e27e2a8b62269b8b0b0e1260ea5b88324a27d1b11722ccb05f1121b4bb8cf0f222e22e3b84399eab833d355cc33c5ccb924c28c989962ca56c49ccb52c6eaa20ad95ab28b93164cb0e4fc8daca1129986d05514e4188f1723748513f15b2624195513154421d3507908f22629c7716c67853828c89a825b91726a54c214cf62c3749308711e4caae2ca2caa88792c29482653125233c60d4744c399932ce24ca58948b75cc51c67a6613e45ca35e45043c95113268494894b16236998834dc146a893f1064cca183ca262d996b48a88a891214e224478832a22f8dd2f4a91790b3a6a22e9b9335a432c2f8bd0da2e668a5237575)))
(k 10 24 0xa39172462325c851aae25e48c9391709f35c45c9394a122111314930b291125a1dc499193149f0dea382221dc9f1ae4acc512a9e8518fe2e4bf093885266a387f122558979112cc232226a4849c772326b85fa2225c49885314b896e30c2ac22e5f8b22a412c9525e0b60bca264d91727a3144f48b5a44a82991330e1dcbf14714744c97a664f8ae89f1726b89e8629ae1869797b2ae4b81691dc9b12a2e45f89692e0b61b51726635c9f02d1ae2581323b93d1ae4f8b25ecab8e61130974bc04944c9b27a3153707945c4a8d727c5f8fe67848d3d2962d22222f48945c1e5990cb2641264c8892fc2645a4bf49c26a5b9110b729e9193f132ac8889ae03144913632c970da8b85fa4e224224b713735d4913719628c4bcad82f4ad0ad4ac2b59b4dc24c3baf213751c989965b84dac6013c5e912378930fe5b90e2cc56426e8994726a214979114cc4bc4446d0795445253d08728e58c978fe2ba998a093524a5249796327ac0aae51d412b654ca793127e6845440fea093217f595355642aebf91133656cb191322ec589a86f52458c958379110f255d4722ec183c89b8a4a8e4fd135d466c344852220ee2dccb4bc2daa39492625bca783ca5e0fe9ba661492ea1964c8921e4998aba569e8498b92ad6933c51c958b4a2e48d271ae548ad82e46d53c9e85c8fe0991b432c269725249893e1460871463f8ada5ec690a11254827c9791125c12e448a5196a49231524884447f10a0fe3c92f55c52c32c4c9462cc58c9f0974bc6f12309b14a1864ba5e45c10a978ad17a2948906287f294428bd1e4344a9030c8925644c4b9435a498a6e08b95b2266883b88a25c4389b224408bd14a2829892328c54c4bc4f8a083ca5eb78395a42c862a92256548b494a1990872252f28e52428ca4a2e2a422eb8a6ead8a487948c912dc1720da3f8ab48c1562b44d8a312224cc7a4644828c454bc4bc4bd6924a49ca50b48da5982cd6914749d6f0a7a5eb28659134f427a22e59b1a07345ca7ad2c9828c9190a9897e2d21122945b822a4664c1d42c8e20cb634a4ab628e4f4ab94f2b6bba5e2cc98a6608522410e55ca88f225cb916309f2940997e0872e4b309734451c9915a2a40953705491121c8b89ba2616626c5fc852e26352f1474f41d4174134498ea5c85704d264328268b922444c8d089294791fc2e453cbf2261b8598872924d4b18b48874dc2cc10c398c31664384d91a196344528a7972172448f24dd2f12f1375a46b07915b25e4cc871594dc8b8a4ac6c1861c872ae58c0ea1056d169322b1891a864ad470b92325654f2fc50421c99a5e4dd131b4cf03697e4f41492255127a51d6910e5dc2b4518ab10ead937089a824dc3689ea929785186d1962923b92e33cd74b448c5042ae3b96e4ac4fa6e2269f8b92ce52c4f452ca78cf09b27c4b53d4dd1101dc3711a3022aeb493113d444524a3a5a1374f4bd0892141e49199e5b85187929a6dc898a4ace54d33018d3308b44c6196e4f8c09490395a4488cf1322b844c6526e3f9369786189e89e99e2344884d9522e89ea9619e3c89906d04d89e9793e1361f4448bd11a58c419468b83c8cf022ccf4bc4bd1129625e428b717a17a359361722f4a325c9381654bc7707914a8b83f13e5b94b0a4896a325b8978ee2684bd1725c4bc3c8911562648990a1692dc95a4e09f4dc933140e654d4b08312752c970c993e28c45a5e5981b455d3f226428b3889855a7e33c8515c4b8918a69572ca42a4e28e02246f172a8a5a4bc214cf2caa48a48a990a2cd410b94c451d2527a8b845c9f0a308527c4512e13e114cf0cf03f90a2295624610a528a35341bcb31dc59c5354714d49c9312f0a31dc51d3f0cf25c262a4a2e13351d13444bf08311a1062249b0892444284492e29a8c8b904d264d7304bb)))))
(k 0 0 0x0))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w4)) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3.result
