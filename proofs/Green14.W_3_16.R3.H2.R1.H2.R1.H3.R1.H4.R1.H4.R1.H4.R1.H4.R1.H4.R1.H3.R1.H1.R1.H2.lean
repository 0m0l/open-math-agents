import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H2`: the innermost unequal reflection pair
is p = 108, the pairs inside p are folded, and 2 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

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
theorem closed107 : ClosedState 108 238 ((Nat.lor (Nat.shiftLeft 1 107) (Nat.shiftLeft 1 117)), (Nat.lor (Nat.shiftLeft 1 130) (Nat.shiftLeft 1 115))) :=
(br 106
(br 131
(br 139
(br 98
(k 8 14 0x4b54f2824fc9db3657cb6849428e558a60a64d9425b42ad3b0b125e48452ca3929494af54c3361095752f1623796708e23ec385b0a157d5b058c6b2bc3d81bc5b54f27e57d6326c1ec5788127661c3b9762b65592a35e2acab16e10a2e85f4840be55b3e21c56d6730608f31cb10b752c0664b49b11e31c0ccbb1564a8b391f044a3ea5ada9984a99d2ac25a5a2446086495a04d22ca512d5cc5485586f0f64b41191845d12f59494b2a12a06f275651165cc55aa601b5948d153296bd95e0d60894cc1a4224851192bd650af4a48b03794b2bc812dc12c40842855b72464bb91621c4a4430fe29a18c5598e0f65b94216e1ec4384b2ed13)
(br 93
(k 9 30 0x8a85289793a10e349194ec1746f86612a1a47b1491a2ad81753b18c37d6b03ea4a254b6892a764645883ea428882a29d95b31e4d4908ee4456505888d0df2546306366ca595e04d12a8889f8df1a419d1f05296951c0fc3492124a594812222964ec5d21c4fc3391f0c63b84b4cb8cb91aa59211ec27643834a9627618c8887e22252c7b75c11a8f9490461dc3483484490e2923195244416d0fc5703f21c6f9361ec47c514814659b08d1021742a5212ca29a5887b29657ac64182faa58af1af25e10eb1ad62324554b60c8f8af4ec52c9d87e087152cb89b09ceb84a82ea423d95b05a91160c9d85bc8722423b862762bc1152054b2422bc2eac6d189f93b0a90bab195b18c830962dc26cb692f16313f18c4bcb3a7608ab069da962c63d90625e0f62a44bc6320c5b8cd08c2dc4bd4b5ad9b09b2da4643d8660f62760f6a582bc9b0ae23ca3b36b18488a9256438ad96e218ad82bad63981dc4a84691f2a447c9d05d2bc8316e12c19b2614c5b0ca83f91f15e4449506b0fcc99670af2c447c9f8c64181f8e62dc66b0e2ac2329794b13f12f15d13a5356908f12c69026c870962dafea489f87f61c37c5948f2ac21c4842da7e52c5582555111a3445fd1916e978689be96852c529561ac6689b09e1fc14a2054b0962c4254cd21c705210870a918e4188130ebfa3e0ab5248c98710629290a229981551ac1f47c1f85b0f62dc9f8df57c234418952222d619b1fc276a892d52c570cd58d3f31e5fcb78234888951fcb192b57c1fc1fc349114b452c772de4381522341f21c13457c7f44420c6929610e20c3f09519a2d8668ee8f821c7f02555f24a2648c8a90ee43a3e12a2d8570bc2968f896296254df09514a2344c92b2bcb30ab29229228e5ba4a4242ad312324ac4952f03fa8e485291954cc2941562e95d56c56cb72521ed2d16d28e2522552513f25a4687d12b25a449330ab15225e4b55f2b44a51944513)
(k 10 21 0xa503c94a27c9f9662d44d99a2a697828e2aa59a92574cd14716ead88328467cba8a396657ccf99a26c55a921662ac871421828c82cccd64457c55a5e25e68a5a12d254b68b50fa5e4509194442922a5332322da2845751111a3344cd2d5142dc469314251304fd2d2cc2acc714a2d4e91532262542d4a119227c30e5b87333620c4d8b51dc26251c89a925580724aca9a9246c9299a504899211d25985588c93e2a29a88f0d213f242a49812dd731190b744c3a4b31a23052d12112a4bc5a85a9d2578a688f27e2320b72245493505bb328ca9216e4ec952563a4690ab06f2cc5241564d549276448952dc504c10b7534850911d24ac8c9310b51660725baaa5085691904f9124bc3689b079464568a112a5b8d105ba825ac9d96616e608689be96a664e82a8978e92d42665593628426cad1332a40e22844648120c548951a2578a08390a6334c11211833349597f03899a4ac3c8ad2eab685b54b5044ac952cc32418eb9a9632a485330a914aba84a841ae64ccc10488c74cccd03591a15cca88706f0ad27c4e83889fb065288d14214b3248c8ca6683289ab069089293b13a29668a8214f4a4269650c2424952cc748fe18e087304b315a18c4b4554344558c718296b2a10215a52a32081464a09091a2468638c91822a44692aa5884832aaaa32a593560c2ac20c5598e0a930431cb52224d8b1b2626652d834bc27c2a2988c486489f5b52d11a09f0a5190a5077524234954d4b30a49292622a25149fafe4d4b312a14526a1a9824d99a156749128f8274578b38af1365a87920c568ab16e11e34423ea585a93e438688f22965ba6631c4d4b1aea01acb55444c4224c92c2c185a9a2419350e60fa224c715a2ac5b8b0a6657d2f0d10f20e613e5a90e09f1ac6388720d7315f2de04b0af27c6b068852a92495950f24e81c55126a2dcb08a1151494610ca9124384d49d933344439255a431c578b513a46a965984c5331731cc578d11063124d460498a66494b196629a0e620c4d8b32662dd4924a1a2328a7a6264a420b31362ac5a9922244f88b1520892343f8a91732b65798e0b52bc5993a74a2a09a83d96e15e4d92a5e52d0958c92544093a0fe668c88c75b4182285551f44cc4cd151125042fe4fd1f17f0ce99aa89422dd290b74241924e92a14296857a6a0fa31c66a22a482da888b7149484cd12a244444c72b44b4aa94128e4cc949513a404244d13636a922bc32ada10a4a84a93a548979731024fc21496a661424e8b68fa102444ad02244faaa1ecbaa925b4889353344d56f06f040a665bcaf94f2964ec9f98926ab687b51433297a9a14227c4b40fc598a12a24b4cd4441acaf050b1e4b44b51126a63888952948166a29334444195503b0be20c888816545541cccd18231d7f0614b51f464b1)))
(br 136
(k 10 21 0x1252924649e9832d609716e3a890a8e3f8639561a71566381ad3d304658b31bc478a38bf9475c49f16729227a438a492a5649aa7630626a464ab12e32c5148c88ca7a21c608c92a42a4ad0ab2dc31c9512726a90a5e0fa4f5535b54514555cc192b34a06f5b497a2625e8795149428a92a122124949d9351b428ab693d2325249a9216342d645a5a0a91924a9090898b71c41f53d082928c10aa9161132a44bc714942bc7d182e08488a55e449465a9208757c4b4c132e26ca887d16e50aba11a51496a66057c978b544cbaa8aa48608439452d45b4c38af8faae89f95d55c2cd0f10f27ea7a7a0c75752d14913d574a785ba122d42689e8fa18e5152f15d25e2dd2d554894a42cc5cc9e843cb321c908fa13e4ed2515942426a1849293e99810921d472cc6f0f62761661669d9962944a8484c951c4289108d2bc564494a09474f4c103093e2d69298e15d07d4ad5121251490935232979260e207e5091915a0c24a956030a5e9984f84f966378ab2669e94111a2b49f8f21824cc8712f15a5dc6093b6b432c4892f1f44bd9f3222662ac9793f60c4f43eaea2c64ccba92a2928484393f25620451484a5e1ec6396a44a3e26619616a2125b95a164a90ca196958c912131c242928e20b35242cc4ec999525b93519208327cc71fc106494c72429782dcad25e2569293506495a4d52115f18e4cc11656ada4d53d24c4bc9e9352423e897899a920d64ac57d490b518e548b696e2922ea64a6a9e9128a855ccd166379215ed531214d42acb190630658d5109550d3d13d12a13d27c4a8fab68378cd0a918e0fa909630b728e5993b4f43708912a1f49d96d05d0da26a2cc938fa4f88a07f1662dc408c712a5653d1842cc1f53d18e4d44bca946450d2d0cd0cb10614926a8c8ab1bcbe8638b730e508429129e84ac908b31569e8599823e89a91f0de0a133411c4d8811f44f16d08c152b6872a285086d45412e31d1912a2852d4cc4d416e2cc4d0650f53d14218e9682dc58d2f25a37a9e0959429999a0ab31c610999663e8a604fc872a4228911024d44f85d1632263e92b08c93e50a7a03e9494649f142204cd2d430a6689f9451664ac8a9551023e85598e2324b8952b44fc31c45456951252254a2851d2b5546d5b41924a8fa4bc1f431cad5f426a4aa5a848568aa98e584a293512103e9929a83e96626a638b70612b4165594f41bca925aa096208d51c1551f49527a4952104dabe484930ad10f494b71254ec16e489560b71691844f49489497560c7d12f4244a57325444a6a46413549495071136292908791f4568892322d46d07930e126418148306a38b649443d2f2b49aa122340b69788496e1b8ae93d0afa7e26c3b95a27a9a8a39834acb512b12f27a2b4b54ec24a5a93d0b5524908952ac1c41ac44aba2da8c92127a299522764f44f44a9330b9a9212e9ea7607e1fd5f21e438a389515c42447c4cd2b21c9095a09721ca8843a7692815d3329e4951908723e2bc8789608314157c8790e26ad38c65985a825cb512116a568952ac2285a8a60c2464bb95f2762549312f12615c24d9b2ee13d24d3b0f692850c9795a2544692512f24d0931cbb)
(br 148
(br 104
(k 9 17 0xaa84b2a63364e88d17313a13a9d84e95e21246ada13ab2863846976c680c454adaa28b68c7134276d39450bb212b689d1f427ea3893039ae651c49c9315eb589f2c62369da5a27616d5c4ab09da5aa28a492b274ae83d9332ec488831262daae95624e1dc9d4d45b42bc9d135575530c927c464548c52fe2344d43b89328eb694514926aae85c53b27e4cc8fa5a4384f8931423154d56458c284578aa8a492b2fe2bd4d2664fc9313e126aeaa61352bca195f14228657d4914547c2bc8f98aa389994326a2ec50d5f4b5210c10a2982b2a8a3789f21e224b318a2d5530ab9732be548a29822d4a18c551c11a27d4529a638bb0c514728aa995e08b24c508508a29262a6a381dd15112514aea923785093e09d50c644c50934645d95e15e879560af2be2ecab4b51304989f14a4ec9d1421cc4589112b31c3a84991326a2948923e2d4e903154f63c4c8b513f06b2bc6285db3a2849d0ba18a13f29a6293a18c2751959424c2ac4fd495348a9451b425d3b0464af14257c5d8935347d16529a4684fa3e29213b0c6aa94d11f50487aa2174468498175a52bca8849a3e57c57d3b3155d08f9431c45fd2715123449d3f149464574c50c515624cafa4218a2824ccab1262bc234bb232455714b52f)
(br 99
(k 9 21 0x1770b12bc4ec20d771763d81f82c4bb15e1ac7b2eec78464b127613835abe19a52844aa6136294570af87f27aa99132564cc0975fc3f69c4cd771be47c1529e93d0fc9f9622be6f8af24a25457c2715912e12e58b1e5dc74a7623c1fc6f95d24244c8494124a2d824ac7a7623ed38891be418294548b108d0b61f858b1e23e17a762ba4183c9be2b9260589210ab96f51490a264995109894d24cb58b549c6faa615ea787b2be0b695d29a4f4908c554c212a991355c4c55f2ee4988f1be95857a8637849c92a7625c5a915049a764d43a45095e106659771355acb10de0379965485088e26c3e8a51352542664a9822263347491224a2249716a1731f4748a114d6243684cccb3349e8972c55313b24e2d48a8b612a0fa588cd27a49d1f0cb23e5cc2826591924c24c9e9522d55f27c5444489396213e8c8bb18a07124a09a2349e9512a49389917609a5889f25c478af096aa25249089920c9309750c0992ba54c3f12a22c4790924c554a692d0c64f407ccb58ca1abe0b298a25ca512a20c4c89f16b32c52418a4b82eaba6593d2a45752d12d2ba6081f4468953144649326250caf04b9424f4a884b99a4b4b11bd2f12f0a117427a322a49312842bc97a4a2664bc89a3222623e74c978e63e89693d2ba4a8a4899906324528912da2328993124a11a4aaca498499d2060d3f5ad3d13d5749995315d13e8984cc4ba924c45053f0955752f1d22ba4f5352241f49a8a988fa9224e969120551f4419194f42244fc991894cca11d229e4a8424892a4b10425570f64a83d8790de4bd590954f42669694d27a9084a93d29a5888489523e0e23e94106f4cc22c4d24a498978514a0aa649c54c3f24c5752144cc508983187e50c255594bca78a1a3e2869a82a29785eb5847d6b17c47c376a18beaf8df2ecab)
(br 89
(k 9 22 0xa79251be51ca0a920cd324608a94d49094303342d51f0fe5049990e12a2b8668c69d812c4ecc912a438634f48985a8de0438b546c6592d12a4fc45a7a42410e37a2608d2d4cd51c4b45093515214a25419a4a99645933065a3643c4d92d50484850549212575132dc06f095524419833354f1834cc25d7507d44c25d410954244c8df27c3245a9d244821c5bcafa26a489a9d2226959214544646686581f49f0d2a4ad619a9a84642a89b26a559211bc1512249f0e2285471512641bca503893e5a86689530427619aa484599644925125284285590891ac2847115f28e5fc87a264844a96e24227e5a8992567493a13e196b78378348cb0c22749d96ea784e83799647d1909d04f8cb53c3499a3e832c4b912a08e90ab08713e99853ccd1f41bc9716e5089912d424b109a8fe12a4953b14a0cd34e4949e9634ec90a3e26a8785453b21226c3e8ee5d8ac93d13d2b2a389eabe07912a3f83f03c8c24f96e1321764a90e13e3589e8b7142464b108b15e4ad130a989592ad3855c9559451c43c952244f48c9492c443d130b10e244c4a96e1554245094927a5046f8a2a4a2be8993e6084b4890b692d3043f88d0fa4a84492e2ae9289295e2ea1f49392d4f4c915507d325210a493d26227a25d2551c26a116a891909093d4944722c3fa8a37951212534a913ab79731130fe4ed5f24e0fe9faa628e8f8b708309ea82424972661069f93e27e879963a493)
(k 10 22 0x972c44cc20c9989289924d3b1625d88b09326c314608cb2bc4cc48909127212d48990bb43c9288f8930e64b41b46309d2443b9921261b4389160ee47c308993347495610f26668c9893d14910f24d7322c4c424d554244f5250a4aa637825a2fa12525432dc2ec849430cb3144686f13226c4b84d8a39765286595e13a588608bb4cc16ac785793b51c4a8a12b22942bc9d98a15e498cd06f3048b4ac2742949319a32c3049b3120952946584958f54c668b55b4448b69622264f444cb557c54c4f4a992f232136b195e5ccaf89288b2e65b81165b91251c6491f3342bca509d2ac5a8e909314d33415f1f4a1112a486593a5942652d04196a9e8951d258a7e0b6058a329d9470e24183bb4615e2c427658ae668caf8b71fc2c46305790927658aa60fa8a81225888b18c968a518247c2d973156448ac8c199699849d3d1332c422ccb24c74a6a4f8af8a796e54c9386489f1162ba12a6296e13e1224a95e2ec27cb14f44c8274b71763882ac5b9162c4a489f02dc9122c558c913e15e3e8bb1629e82748b13e97b0a09e857a5a26c65897156274c5292458cd1322c57902455d0fa1a45daba3896514f4b42dc5d8488fa3083e99a4a84fa7a1764c8558c516e2ed91282126136658af02449b1265049989d2dc5598a3344c8a522c2ec1564aa9e2dc999411040f21f452916bc82dd331622ecafa92aa85785289513a5589b1960951bcb704a996264b10b1334a10c93a52112f10e29a18aae93b49437d1f11b46444858ca2a5e988ae8aea4a4a84654d2c46e45a947153286298b711f37c458b14f444cb58b74f4134c10cb274368bb1be2d4890bb196ac84485a8de22c8709e93a9284e95129a51492a5e09d0de8991f4c42ba3787f29a1122682dc8a88714c9d08a37c4583c85b95f4f4979821125a94211617744c7711354c1cd7f1452a29781dc8aa2654c9d15325e938225331be5049292f1e47106f16a27a4496215514f4f46f02dc0d5b4558af09e4592aa484ed6d10e16e12a2ba21c8b29eac9474c4274a6aaa24ea491924a1532b65249d8a3906929431be2d4236a98af29245a7a13b24e4a89f11a9985a8b6919136a98a4a4e2242253d2c5350b10198e627c9995321c2bcb699f2de43c478bb18a57d1304493e2b88a8c60af2343048797515ea988789d2c451c658972ee3b832d0957c5249fa7a113304588450713249f24c544494848a68c527a2346f13e6594329227a8fa5e1322d45054309913d5745891f24c92a769584589d15d4cc0de5b9422eca0828226a9a1b4285550710da5555d2f20af22d3d3146f899484a9))))
(br 154
(br 98
(k 9 19 0x32c25c54d831962ec2a49d0cb1b5252ba5ac58a9a10eb88848a09092a4608a994a2ed5f24c2889f90f18c1cc1ac1bc4593f21c4646324c4791f29e998498588a554c7b03350c0af4942bcd111611f3448c88fa4a5492615e3d810e4e9762bd4311929612650c9529427e43a6623258a7611f29a4996525a3042a53307d21221cb105d10e5d8c195e12aa18498a989560ca1a1e10a26c25d2d18e1533065488725a658a183588492b24c65b0614caf1bd2f09e8454871c44bd5b13b0cc208574714841c40e62e88b27421c6d25e929520b0a422e82e84bd0925a48471644b684983990e4cc54c57a42929a227a1c42a52131c2a4b696224e0930c94cc84ada0689b0731262bd5304993d23e4cd6d25e21803498887a12b692160c1ec9992d2423185791f50c5a48d8a1a6253cb993321e47c47d2d057a3684aae4a9560b209b3248c8b114a2bc2e90204d9960b63184312627e9da6606d18c5589354c4242153315e5cc49b061ec9511919222c7308daca4ecad94122a4649992d50cb7)
(k 10 25 0x1be4a90f07d4842426484d8af16e4a82dc693025485596692846d31242a1860c9f08324a5982dd832a43ea322ca08312a6385952f494ab1960fe464908b2a7e37c969662a4304464a92424ed3d04ed3d2a46096e2de9584586b1253049d9211d293838824cab1694ecac92a2929791b10a12a658a3a560ba3062ac9542496892a4227e0e2334ab12f26455c874644ec428609260d6524b316a6893a998ac84a92732422ca90658ab30e4fc2ad570fe53c275494949591b2764b53321e3a55113b05989d92f3042acb709d32d3316a8c92b13d49c232a794143cad84f48792d2755128e44850c9f91b13b276608b5524e38214b329eb68811960ca5484f8cb0fa4e82acb331d330448654cc6ad2d5951909fa664a95b12d54412a5492d51c2bd2b12f2568784aa4e2aa5841963e91925a196d1a66505212c416a438af84a85999a9d8598e61064392f0aca762553327c3d8599191a21a29783e90e1922a43b92a2bc4bcb52ac4ec18e0ba59ad69e89910f276ac85493e2e6af89e90e27aa3896a5e2be4bd211d2498978978b51665593b059a6266853d3b25e8c85a91928e16b236418d4adac18aaa66166a48c0a862553d1d24484f424c648c11a29d892a42334b318e26c306379330fa276928928c90fa528999a22644f4a918e4f87b092a76578e91fc09f3344cc3094f27a13e5aa762765495f1334bd1912a2665052114949cb147c2fa5b5832862cc3f93b09321c192438134870874f43d88b2d46381349d9662784985990e22cb709d9492dc276d48911064e8a594a31c5d0cb11f4f52f2244c414a44a5e21c6514348432c548b68da588224c70b10b3224b509d4247d14f2da286af84fad610e598548892862ccb713324221c711434bc4bc13a4f96a4242ac57ad616a5989320c276998a5a5e65a3227657c56d210af1524849f13b31c27444a5e126106979561122cc4884e9524384f93b15613a4396a688648a92b65249089f0849262d4c715e2663f8a53a5150b492a1334fc4b52119b47c6f90e143254908f610e12616734487454968a595b49419b4fc874cc11926246ab217b21e599434f44cc6b1192c44f4c71a71ec69c4a99a8fa7621e35623e469660b347c90a8e27624c4a9215a4a4849a7a0b990e52cad93b51dc308f926d188ab0627647c689090e65ad431471ec46450d1527a24c6357c12a87863ad617447c6588aa564948790e08d60d4b10924aad834454b865246394b27e99a5e11e2a44ec8f9494cc4cc9698e24a47c9094968c174770aca42096a4884a6221287a8625a4942ae4ab064843b8a492523e6392615211f2543b98e4249688922a5257308d27a1626387746425a4c49522a49447c8c9154cc21d2f14725e43c8ab0613a1224aa4230613a2352525a5cc8f884a8622a8784544a952908ba689561562d4455090c21528784a84aa6612a849190e69297325a1834944951925a505212dcbb))
(k 10 25 0xab3452d47c8983251f4844cd191332565248c91f4f4464999412c42c50914d1135f4b595d192594ac8ae94515d29e4b45aa762762a53314d4acc705a966a3863a428a8a68306dca4a224aea7a232214498b12ca44c658b74cca29410931625750918313319514a4ed252ba328b5ab2093284a88a55248f85b91f10e5d91f4944f86f0d62244f4b10b154c4f1d227e3145253323e48815aa4a4a24aa98c523e2350902b44693d13daf18aa2858d2518aa095215118a1169e94d18347ca94c44c48793323e122314a996523e274498548ca9292a4540cb4548b11506f32cb50b544c5449913b504a485489932a5051f1512861763154504fa623151f282525090c504d88995e2b4c505698a18c4389b13215a5089f24c5a86293a1525d9965242bc0de31996bd93b4952b0418ab4cca3a5a28615260d1f2ba22c92816352d252865b87d2822c51504b4a112a5b8a90b74645284545589b19652cb72b42749fa8647c2a44e96225d330af8a915a2dc9d1252628a8255332c4c912511925a47ca1a66204459470929194ccb733413f232929025ec24d5f0578c653d431432ac2d25784999647c2641f0ee549760ad29a8c85654d15a3c84591908b564589960b732cc91192ba49424cad0811f44e95e15b196a7857a2a5e450d410adac6196a9a4a1422ad332a457418c499522b48ca3e145286bc8912b29682e95925a2ba648930872749592a62a42106212a18658b088993e3a55b07510c1563aade1568f889a5615e90a2a2ba112574529712322a490a2a9984b85581f889524279131492324f8e619c27c3191e2545789e95212e41841996588464b114f0b1204ac9330b147c2044591f2249f115162648a51ac232a88574b50832a4908af1628a82c5212920972c5272a2575331bc0d62ad8312d1152acac88caca4ec65a660850de998af0d68983586328628655835a260de52d335bc4b42452525642415e37a2a0de89ab614317490a3e11f4542ac6f15cc501e4ad0a61644889991219c16aa18ee1f8a18890ee1228985e20cbb115109494a993f12a07d5745c42a6a68f21042d8951331bd253063a4588a5a2a2124cc4c8c11622ec8311523e55aa20458e28a90957c2ba32d151514952b0ab2a612d130968a9314a6a4208d292558c51150b28c51e53353418a92a7a29a9889e98213258889a5a938558991634f4a69090c10ca26525113454749314649331c11964cc72c621c4b85315a1526486328609289298ea892124ca18508c746415263a3e13a56a660a927460a8e11924caf08fa4a5a8234389091528f8b52aa43c939121921925485595e0ba27c25cad04b0ba2b4af24c09a9687d2245c42863a85595e4647114d49c4ecb19092a4b5047c4c53b2a4959921c48c93a8a80f24993a2262324e91a11a5a8a4a8608995a4395f0934641749d1c42242e82ea3e51c1c95219150c9984392e20c630612bc12d1314545d08d565432be22aa891908d121262a098322a2868c8962324cc224b2aa2499565d8254af13a13a549650a594a2ba5483b97627452cad03aa962a22583f1194ec3195e498126cd95f142274168de458b59132664384295d1164ec568a143c29418ca90a91122bcad8ce94d122424a295d11a4b5912ca4988f95a0ad21cbb25c08c8491f0c624a90951125464aa8929212264b5411411794b53313309350451d1325ae2844c99a4ad78ad91350c53417490ab621c5745052d44c5f49694d2ba21c8997b4951512506f08ca89472aaa98952acc53452f)))))
(br 132
(br 139
(br 143
(k 10 23 0xa4825e4a8a9314ce85483b98a368614952f23eaba0a917d612325443144c8950fa2c42ca4487d46417d6113944ca8ada2722beb697d444204a3aea31a192b0825464ada146254a90a33453129612a52c6497d0c94c4c522217f226bea5e22652c19298a5e4455d00fd6348c5dd372968c91a1a22045a8b3234518b11520895d458a4611a62824b42c98272b6892a384f89522651d611612be102135751622f92f0c515e1fcc90b081fc5f5b51316d60c5889b4445d4989192f25fc9795d1d42c6979130ab4e4c730a3146892b2ee4cca38a92ba5249f94f48c614b699d3125d54b18d4457d1332da5bcb08c92fe4445995b2c6a895a2921126285cc2dad6584888da0be26ea3854896504888c92b409252ca316d2c41255d1f42d6ae9892324447517115f26e4ccb983686495a599636b429656b3a15ac68ad9470de444649635741b5915441e4a485745d1524c4268ae87d1b460c598c92b44e54b28c07d314689462c25d4b59330e229cad3765fc87226beaaa11952cbe862a26624bf93a0493444dd310950fe26c302be83d8ea18cbb1920e6638b108d4bd5f0d4864b265f48d33e6442ba4a48d5d458824936b68344248b113e17d6b04ca5ebea320ee0ab3249796b01f12ca30490af2552326644c1dc588c615a2ac538da0ab254538be22628ca397f1652e244caaad615a9785ccbe86312c37aea688978c4949254649551d451c2352331cc54b40bb5854b05192d5ac57ca0b06a49911510a8a9231cb095a33d7512d2561465496b26631c2a4b13140ee2a4c528a2fa969794bc5849b92f15125e2a4bf93728cb2933051aea2a2b5a9231aa29a20ad1a228254aea2ba1063142a444aa234429e2ad631c4a2afa4dc569414bc156518c71cc5d5731664cd3145452c2b4a30b6a965549b05da964ccbc8c9056a965d5555442b42b4beaea4ccb59522669785996b12a57c5445492b0c64e43249b28c9785452f4ccd10812662c23265442fa724cc6a55527eb597d4651d)
(k 10 25 0xaaa661a22c231427e51d89554978da1893444a93a0918b1946be98a9a99d05193a67a6212f5f4a28b68a291a99a324540a3a26464d129c679155342c4a58b7a6e4643b8be85598a13e4644a8ee26a9b84097d5147d0c512b5b58d16b0772d630697a622c44bd2b1354dcb093a091aa2a292f13a504a395a0c55155d14b2ce28e2d69b9611834acbaada14b4acad123634aea2a14b4acb084e54b2ce146ba899a5e5957d12b4544ac4ad552464bc3eaba2c2574a398d3224bcba9554dc25e4ea32348454ad8cf0f24bcd109a9a2ba8ad12f46458a9a2be4644e8af98a1a24ac6295b0b68969990a2b44647715b5742da42a8a89a920d1037a964d82998a3245f5235849a94705d88f2965fca6a662965983194b14757c1a2b399e1875aca796156c9494637a2928a8af8bfa72a392927e6448715b0b74552f4dc1fc4552f0468bb1562dc648d21443595d16e6248d0914acc50a716e428991152b453cb313e2b63b946077182678b2a9e2dcaf92f13ea589484d98a51cb98ad053a8e2b4d10a74acb09492ca4aaea18a10604f58c62a8e5cc3153705d56c4c86297312c58c59a562ba6494612a14f3144f89919eb2a463122ec57c4f8254753143149bab629e3186299e1153249b089077254b728c28e4a89f08929e5b8990d130453cb32bab28b29954cc2248a96507f2a6a385993e43ace988ba831cc51d453c62ace256aa9931331465b9622fe13e0b757c9f90e9985d8a498a9785d99e0ba29e52d3516e518678bb18a31cb146457c57c5b89193f156bf86f2b6282978c90b75acc50464b72744889915a254688c716216e97897b6616ed08488ab2be16c59830962b58978d12ec2b43785689662862992998771972e609a4e56d0ee2e6aa86296e94a2696815a454264692324cd2d0b62a4c716a544464b10ee2741555b4b513a4749690a748548324a32e61462e93923662851a5e2a658854d47176454ad1472542ec52ca492d34408c298a32ce6284d55125a4a49516231e5253948c46c519660c91665186794b151057192b387526c388a93442dc6b02e62343c8ae54c8b08d26a678a384b1ec1ed4b16e518a9246628c989198a2ea2b63388f23628c631292dc4b46f0a3946a589493a1660ad5d52329c951230c75cc408a3123524b118112b30a344a31535844d54910697a6e0d104a91a1925698a1a267946095a8a4a84aa5a53467a46135254b30a315a234544a395b2ec2b664cc52a220c5985da463185d93a23628e5194e05d56c8d88328e16ab992b45412a9196e27c344cf59c236468b58c513e51d671232dc11a628d10c51692aa6881056b2be1dc95a6a4e8aa9152b4a360c4dc1662a6969760d2629292544b4ae8ba1292546b0c93122ccbe8bb2b5910c519326a4e82758322a46846b462b4a68a4aa697a6225e14953425a6793552c58841a5eb28b313703e8c72c5732aa0cab29312564747152f28a3155146414d2a42ecb7272a38534bb252b689f98a1552ec2b4c55744c49593f25ead8a6aca4644aca6962179046aea5acae98a0b751d8d2de2da3145494e2561dd2963c25694b3a2c434565232a284a8bb0c916548cc51292dc1fd194b5130638b11664ad471314544e9d2578af85d9514d454d4702dcaea8e675292728985ba5a09996e16d0cc514b70ea5d85b9628997911b554a894f16d454ad0ae8574a3236aaa562265693927e4cc4cd4525e0b51f53552511))
(br 104
(br 145
(k 10 21 0xc10b3a4a4d49895d314a18e9226266314a290a1251dc4295928e0ee9a851c4d0a92663a8ad13aa6a9214d53c9b810a9597d52c9795d14d4949b8428c51921d56755c574a488544c15a44d49192c08b39135cd1514b2b244d290518da24428e269150a692f2d4cf1123244d4c521444c9794d5743149d05d0ab1b42ed150bb2742bac1a5212552c5252f1d26788c8c521414b31e3a4cf28644d572347759444c978790a93249f8950a90a932474931232524254a74cc22a23ca927412c539820a922618253aae15344cacaca94857c60a524bc8c8a728c44c998a32b40a32a42e87d55c9f93725e6785945ad3f4949b9150ab06f2b228c2a6a28beaf8928469464dc4e8791566784a9134fd5712504e9522ad570aea4aa483a95a978928254a70ba19e4e898956ab835a929a8b391327e4d57331426c4bd1334615357d7307933c5cd3f2925d9260ab3149895f1d20ca898a18ab19e3a459c6296d2863a464a62a382da67a4a4d93516725e3a5330bda4a18ea18b098a44c9aa2a4a52d15d0831564e98a3242696d16a929451314b426ca5a9a19e8c85689707b274498ab09d09f03e93e2796a6784bd4526a24a8e8ab2545195f3065689d12a5b4b295d09d2ac9a8cf315510c509d33ca71830832b26781f4679462ec2b48e92aa8b1a1022744744aca693728a9794b1461024a8a75441f4c525abc8ae92d44c1d444c524753142889295f50c1ad4d09313a25c4289298a324a913e23a24a629563121c4314548794ac23a3ca6e12651862a6267a8e14b1749b91311313450c52d2526e44c1c54d27496a520c1a8e5352512b50c28e9595f25a0cf4aca78ab25257d570a350d4b0a8a4a24a535672fe314afa5e2ae4a4a1a6a2ca52ca6a9225e4d419e9a94d286b3a320c60c62563c98f4bc4bc2447513c63a6e167314318afa5614657d4913713a52c9592f4643145389d1675254344d152bc24455cc522650c4a834951286145250cf2042ac4095f306568bf842afaac850caf881306568512c25954515f1f450ca5a2a01db066257b0ee14525aac8aca5263c95067af65446b064864929146c789e24c28e558c7a5233ca48ee31ed184b57b2a257c6b52c1ec4a84a99212a5193e25a638628c91392861ac8eab23185589f0bb1366386398a2a23b8af95133c14c24c3793668c33c24cda8ea3584d8fabd818e0e95657d431630751262ac54b7a1364f86385d68c27ca30bb1ac634bc18e18e1f5432ac6247713e286bd831cc54a4515950bb57c31c518314c72344f85788d2a46344d5d0ab25a1560ea5249698a2a51323a23a075254a89560fcb297d25aac8be99515913e24a464beb123068e9563c84754b25a2889b99e25a94a7e0a30954bd910c614e6785652901e47155ccf2c250c68cc89612fac18c1a5ea28ae86295aa4833d7d05f5652d15f15f5849794319160d154ad1f)
(k 10 23 0x5cc43854c950c52bea5aae4949315f0baaaa5455d2862ca928ae93a18a3264aa5a8f84e85d5a93264aca88a2b3a4951f0ba92627ca79572b2b6892b0a1932e65655718914b0ee62895aa25640ee1749598a2a57547d5d1572e6a99460a35acac95f2da54c5b45195e87a522524948a91f10a525330314ab4a428ca38c92a6aa857a2a59caca3624a15ea39672ea464ac8e90af0a9a5245428ccf28e2da8a97d12aa59671d23eaae15745455c9d524146214b189d33d4f0638af0fa2cc648af8b615e34aaeaea5628ea185cc2b66796f55d6d0932ae55492aba163454851755243a4aea369b81462aea38cf30652d292323a49329e1468d91a1d29f8a581dd291021a44694621443a1e02555727c678a5a8e95855cc73a53308a8a313e54cada56594a389527e4a52d4d423215e9ba6a4a443967296a68b78a38629475745756d2ca5345c55f2a62ba1524f9432bc5e4b695326e50d2d14704925a4955716d0a693eaf854a4a15647ca388b3155d1256145b422ca92664e49b8aba5a2a622c8f9253157124c2de3789f0932bd2b4a5131590bb18a2e29295e2ae3b892a921455c457d4924a8f89582263b8c555c5d855855a4a57c948cf2bc2669aa922ae2ae8a96514944c9304fa9217ca89612be464989292b24ad1f6749d043d355c4b0939252514ba8fa12523ece9bd10a5d4a291a062aca4a4af92650ca8892a920ee5bc8d92b1256940922969292618d7b12544c21c68cb7956524aca86296a889898357c55c92a6e8f85c4c51761564e8cf2520f447cad11f51427495aa257c3e95e30244c4dca292519518a2a55147c32e494c52beab9431512d257ca589d59444d2945443ca192b1d215e9283b89595e304c099e21e5da6aae88f88fa5629244c525512b46448d21e10f4ac98a6a21e4cc9d062a3e56ca8981574274214c546447ca489d13543c749195940d2628c91026841062564998a16c3b8498774d499862a3e4e8bd9a515213a18aaea3e2ae9a91a05d24c3b88f824d1f2ad7b16a368578524c517b5c452d9747c26c8f9764ccad055a922b4595354652509309355c56c17ca30ae98a9282e87d18d1f0ad9468d88fa66262418aea268aafa2322ae898ab99e2269493311524c4dc8ca9216a5d864acaa682e2928318bb64c06515ad18558ee62843936292a189f28c5ec675712be176a1ac613e31d33062a924dd1947c2b44e86b1460de24ca197627c314c909f13a608194c52f6286af89f115464af44c9aa5a9782f852ca892f4a42cd1555c5bcbb24a182678a3aaa4fc8c8679290cf04f8cf24d57067aaea998316650d2b12f1564959d03d8a9aae23c519261264a48aa5e2cca1b1e57895897830a5229c5d91924c55c5792f16a43ccf16c09315715ebd8870e65487d09795e28c950b32252b1922d433d0f1a44bc4dccf28ec082cc6092f55d330949190952eca1a1e3b8608bb157067a562ad5f4cc8a92928e50c97a5a29613912a1ab5653f5ac565710935dcab14b2beba8770ab15f5c4a304a8a912b28d932b20a921d73156252c18518fe2ba60caca862965453f51c146548a39590de608ab0a32b23043e95e27e4ccb533c33c33caf8ae92b2a25195226c0ea54b0606521c574279564ad431514cc4cd194bd1f1670a34ac979812e650c9b8e946d1d))
(br 99
(k 10 21 0x1970c54a55710e196a7839855c9f1575d4931290a927c5d51d0a94444396250d5f09889498a494932924b4a08ac9350baaae5494311a495110abaaa2b51d51c1269291923a0ad2b65d9471455245795754c1d44948730657cc50ababa57d290a917644458a2a22228ea4a869785145498a5344f89a89595d5449691d0bb59c2ed2504ad312c2ba91d26e52492a8e25651c8e96760c2be49a6626e2923aab24a8a8933464658511564b41b93112a524499761bd2ec4a9310bb2b45257b51c1762893122459c8c9494cc4ac99b461d70fa234370af0af256c1b4611a2892d3141e4465152564fa5e1794ac1b4578c50974745cc578fa8c8499532249680af1f515464a395d18a4b44552b5244ac658559263084d52b2924b49504c87f32ca191528e4dcad22258a4603db1227caa85451118a4dc8708897629c1b5232acad0874a44749f94346451c6b12925a5c4aa894896abaa385595547451549151151474968628ea4a4aaab215a5551124a4a83f89f92931415d2b56d5ac1834755d16b4a55504998a95865450d834449687d18aa485d4ad03fa46a48c557c055896d5a468c9620c54cc2b5231232d624c4a88a8da08d15aa29512d69897918358460d495745244a8c54b428aa4ae228a5244d94f26e0ca4555102a5232acc5062ac6b8862a660bb2ac6293750d2523228a11a574af9269588c8438934951d4bd1f14d15a1964749696713548c9f8caa929984cc934ac29e6589792692829d2312524d471231470ee32ca915e09592524ca90a955cc08af25a2ad2f13325e4acb112b2922bcad454e912312351c1dd2912944448d2b1234fc64c9f97b2e228a88a3e08d5ec2e228e94aba4bca6a4a0cb0a6929571235ed9712f0b151ce90b8911574aa91215e56c8f8a3a224bc9995a0ab2a69492b2924fc17c47ca3a4a91891ace1472569293328225644895a928889192953421c8a8bb2b56d2a41b30cd4703a95a1768884bc751dc5384b52f27e4495622215aa3b0e23e9b82ba559572f68f85354951cb395311e4fd230894a5430a496745448c9b9312ca50c9c856a7e5252f2a68c813f1cd231161bcab08d4bc48c548bb32c48d2d14e1294ac3195e1562cabe847855a5eae891a4a5544ac469730ba1b4cba5208b16f495295b42ac94a5a49832c870b62bcad31513)
(br 89
(k 7 18 0xc92ac47c27e8fa22a38b71110a2a22a3a2624a9482ad1b13324a5b93715e53ca3a6a2528785a85bca726a4cc9486b56f2528a8b113a53c578388990891626093e12955c4c92615712526294926648bb51c454634ac126a38e92624648e93327ca493124a444579292feab894a862b22c47482753359c3f8af0ad2923a54746c9f855d2927e2dd371110559a955d2912d4dc29d3f2328984aca39265d89495523224a5b95b43d53)
(br 149
(k 10 22 0x28e444a98578c50608af4a50f1964fc3792619224a6593523a11d32c5689345424d1113a28aa48629493052f0cb0495492325aa5e16a538ac98a0b54944c8651293049889aa321121825798a518628f225a7499e026a9491a26c4c92623e08d26a50d254a52310e608ad0c125258815f28c58a52608919122b4a891f12e318554b10e20b148ca98c64a4998a732c24a9192f15d0929494bc4bd110c615c23a514ad14e25e1e84c8fa2752310e38aa212613a3da8e2da32a4a53125a2229295f26a46897815e222978cb0652046360cb89532b2a892926a4cca3815cacaa269caf9472523da8614b2bc11a978ce0ea1451265695f26aa885454526a988a2a5204d1324a46349523094a5e439365d82bd252725644952308d12924a97894a8e57c6488f983252252929512be91aba1312ae15e9299d1295cd5d4d421c2ec55caf23e9493a151162214a39732929183252347c47caf1230a30792bc1c4a71512c52924d6d1234b4c525446457412e9a8c62920da65a323a4b12624943a4710e90e90d644c588a307116499a322249d09b0632bc518932664a84984d9626482bc51a3e25ca996f2b623a99889a2a146318c913651cad09909309795a8a9330d6254c92341365891329c4442646b2260a48da44c892c444caf12d136928445291291629a91f2540c6af94612f2bc3b9110ea33c5151f2662748c91a6086788d05799e8c8464812b416c1c47711a4e814b1ad57146679114d45249b0468b6214a704289b4648f91114e5896a4f823c9998321c8d89f1a115163c63d4919219e9a8a8ac25652f097a4a4d5291952b4a09752221512b49a8524b88b89494d49d4bc4655923e1674d45444957123e9795912548cb0b0a161494525594542b24bcafa9225ea8a222b229291aea50494b1a14703bb3a654ac9411621e4a399e12633d291922b49d0a8a8e88aaa07715312665b1a12648cc507910e5d8c95142bc2e65db1a19e4a45d833d8d2bc4e8ee2145151f222468a5925062971494af8a8a3213a98a5e5d4a0805d1349293a0ba62a5e12611a25e4786355c8716228d3509293533ce928a23e23e658a48994941763154513e918a7266568292438b12b24e941554555115f4306564af95322a494870588ab9961965197515e67a6a26a46865844d5324a454aa8acaee2a66a55f12551d571195d4b09262622be14667a324a44a52527c13a9aa822b42aaa39531550cb5245549525249849a4a33d110544274cf3142ae67a32176469294544a9310632b44c859d5126a2a288a4a11a2264c8a88b0a3e4fca39292eac184499e19e588234cf52d4548d6d15f32cc5324438c115f4a455cb14bc4c49f06598a67947054c9355ca19615cc28a97a3e12915723c3494723e6293148c5f497a922ae16755c6798a22433c94a4a16265858a3e10ea493a1764943249523451c1b52519e1c445549176888578979154c456c4c529131454a3aae2fac884549198ab0818d4527e4a51f09492626267aaa252226b889a82ca5233ccb49418aca897033c7531559282a4810e64a4a071494a39762c4126cf95355467a222e858897935454e90cb1763143148f92618aa389f28221c47ca488a9962a292a5e24a454439471928895aae8b689185dac251c09551cbb19232d5524c37847c16a5694e4dd4721c24c2bd47146928948af049992568569964f85d8888cb23e56a5e0c155c888cb33c0f252d23176654998c993319660c5d4a593526e9199e23e52ca30cf266a981965d8cf162a895726a5bd2f4642c42bc23ccb33ce9474a9)
(k 10 29 0x578b5544b125a4949882440feb39964b43051d494474b10b744416a2dd2f0a695a5555f44c98a6612525a53c6594948caa9112622467499e0ea2a2588ab0ab157514aaab211aa088c99e11aa38a8a222ae89a3e032d4b26661cb7494ac8b111294825e2beb69373145b529087aba29ca99472fa5b53151432c32c15662aca4a52319e53420d4726655c12648cc294d1dc298678ca19e196a893618a56a5e252286bfa3e46c4bc8711f11f24c5389193a25e6293344d250a586596f4bd4d1595148f96d4640ad44d452524c54109f10e2ce52cab8cb26626c33ca3865a6691838a3e929731122a24bc43ccf26e5bc998278ab8f25cc24c32c6519e588aca3e0f2a2a468ca3a16502ec4a8e291aa24a48fa4a075495132b22c5110a9a4a28e8f931226aa82bccf2a22d4a39d217d24a156a195b47c588ad3360b124a5451f52cac99557455c9d2be9791b2a65b49b919038a36a69412aa23e99847c3ba5e54c8c91b2622749b92512f51c998ada825b4aaa262628a851444c9faba4cd1f22a0ad44cbe856af6545251135b51102daca4549b88a86589f99e3051f13e3693108f8e92625649b8da5056d0ab9191d236afa2ca2ca2e91149411528a28244533654ae8ea24a2ec8f8c509f4544545d8c50d622a5a8c6c188a91113127c27c8a95368d5f2b42da3c84fa2612a2ae978314790d6be8be95a2f65955d4945895f2742823593f2863a4978b124a2da998cf0e925e989650cf16257ca796327e4bd1953523524a90449674c44dc4dd2528e2625589ba5e4a973097316455192220274cb1460e98516229d4f0388cf1574cd192524fd6d0678890e212699a32545670af1f4115266b689d464388578fa5454909993a06b2d41644c95e678a749427498852d2513e57c3042ba9896d2dc5b4cb55c9f92d4a463496a864cc4dd491624a85dc2ce15ea78c6c18a79569297330a5242525252550c448aeabe167574a8894b064bd3131452499822a978c146432d3312a2c42dd5127c9b94308912a5f4b694d4c48148c4945445745da625bd972e629c314891622e69b8574b98ab4c49ba522964c42a630691a4aae8a5ada4dd4f09311b2625b91d2beaa8ae891a9ea1a1e19e74808d18c4c89d29a54d2f15721c58c5199e4fd311622a24a89baaa32e25eb2833ca32b28aa3229a2624e851a6ea489fa864a4a3852d6d2c65f413667850d2f08d29ab38a696e2745357d08929a274b14651512a06599e50cb9aba5b531046a62176a68a4b1a475510db95115717d31286644c2a5291859460c628b296329a1c4a499e19e4ea5e08d594a3051a96948a8a7e1291dc1043b8bb53c28c5d9365249548c48c97a6e51d2507711232e6291116324a4dc4c4c2aa26789184486d614aca5203ba62a592312359cac8a5b065bd731250a5a4a9485898aa7848d2f2c62ba32cb694612a1a91dc6529e0368a593a3bb2ec8a4ab28575312a6a182caa58a327e4dccf15318a97a328788c88d11954c16749457d1d54c5b48d48c27e5889291b4bccf286445330af11a10a3689323a2ace92a535))))))
(br 135
(br 139
(k 10 25 0x29c55851952274be855b028c8912da628b68cf12f2424654d16a2cc3148d4c434515089334588ed12f0c29214c446a9a334568b10a68b34c53913157414d234aea623344c4ad1314e458a8a14e1972c6538b3534b686295a8c82429896d53c56d2f29648d150cf146246538ad04e9521745e56d11a2b4295192726286285694aae84c49d30428c9488715a5a8529662f64bc938a8a628a8cd49476852c528cd0a53144092316253829ca52cc1525a94d18a8a8ed2b62aa1628c8464b129c908c51da5b85342d48124e4548e94612a4c4aa96e48c9599eb989494f062af28a8d12aa16e8e8b6867a3a1324bc59923534909150aaaba4745d0c1335310c519e1664546291a1341944bc8d5342d47d0cf474668ed4941468e8c48b5ae6948c52ca252668ed46581284314454d10b0b125ed1d0d14d46452b051a964745d92b30625466ada4e42425e4a9a6e2eab6851a564e54f0830c514260c81192574679350b73146884496a2b4214a94543149aa9a5189aa4611a274b312f151454598ab21c3462057526a08328d830b7946439230b65d8a68b71654d45749aa2a908518a8a6a3149515b16666a6217519a4bc56ccf199272624c5166988b11da4ad550830474812e6418b754420465c832e6264458a11566780ca22d4d20c5b85da3a4dc9a8528c51dc1356d098ad62b4408b1284429462da20c2dcb118a3185d9663b5194ec16e33d3705199e56cd10a6a6e29e8a8832464e49f98a55412326a9494654c5987b4ac29a4d4a30c8aea9492122a0cf28c831669888e8544544c513a5192f1232ed3115b53c4c4146988319a26492f1621e4534a92f28a8175324633145d93912a33c58a563b53b24a10622c5495306283d94e94828d4b26a1464d57533c20cb1242b985d8c611d5ccbdaf23b459a320ba262b48989190a918a27456cc91623b45b5292322e82c52f4ac504189515ec11a4196ab1859d514e42c42c4cf0cf4dcadae625216d4a5250c52da648ed0ed29a174494c916d2522522ea6ec889b85355b645d30554c5174a8a5626e1554dc5d69c4a4468b723a4942aa9499e4ec589311da9c8508c9252344b528c4c41463445485192a2c45d8ae11a3da562a24184c5515cc4c495b4662c76a4622a1bcb363c242a7826a4694629a90a620b322a2a48d58414698a3a0c5192458b31f44a419e9485997615262a624a8544cf29eaa82e9a219e29e29e1dca34a45d8978c5454bc85196748c23415d2354b2541ac3ca5e0f2624bc946475511669286296d094946538978a333cbc9210ba8c8ed6044844dc90ac25046293925213929a3b5375542aa909294d425428cb38992742752f13525e18a519395743154d05d15529a4e8c54843145195a988a78a5a2a29e2f24e54b31427455a5e2da29eae92a13a254b693929ac28548c291a1462e89091529aa78ca13a26a4dc3b8b330aa59911854bda90632462cc235791324e5610c4ace688ed058d2118c45462a4628c5995a92853833ca71211eca2a9a0a75345d91a1742342e89d6343457d0458790d667ada18a18cad1663b519594af04652528c54c4955b4bc908cd056c60a564a83ea32334cf18d11916d25e92946484494598cf3342eeae912948538548b733c8c942145146a88cd2425689a95d2c44ac9787d2be544509792da1832824a49092b4954f1124d49da2a3b511)
(br 104
(br 103
(k 9 20 0x1163b82e89889b89e9da5e27a508508830c643855a3e0e647c418d625e0a15645292f4640e53b0a149c1f5351351292248d0a12a4a30c79232a620cab11f10e4841dd2f12a28c9d0ad93b1dcc19532ce28d8713d2e63482742192f1dc0e64e9230d62a8a31431468faae08625e2a4a58991562a8a30772741dc9291f11a23eae93d26e0ee4e86216d510830870831749d12a0afa3e2429da8664cab0ab54c10ca35d427e8f91911f1dc918f209d12a1e4770d22ea44850c774bc0ee1a5310fe4dc1dd1920c4fcb99534a5652ec2749a88d0da48c48d1d08d23a1ac918d253811a2629e9252848f89da4659c232a996723e8e93528c464438a923e4d49194e23e2d8a98831dcc104bc9aa7a106608a30ba275312424284651f2522743f87310622c28ca901bca9214a988fa461a49494e1dc20c2a4a328428c2948b1822853b097182214274a94bc4a413a9aa4248c22c3b848d1f4d44a490a764a8508b38d254c929461e42d650860d3b4645745753155d2f2acc503fa52115574c526a1e4a191913510618d105210a35f4918918a34bc2625492a146ae89b8f24e84bd19152063246254a90a95649caba24a4e55b13115d4948a8ceaaa2bac483fabe46529155020ca54d55d15948cc08696344a47d1748d95528250c9892b0595744089930648ca313559c464c195556448c8ca9607d4a48c84d1ac3cada15325e1029b9211428c88cb322a64accc8794ec1d4a91195e49c9410a907211c9c88c8c6ac89a84e8319221fc508f694822ca1a6a0c6595531063785ccac83a952b38a0af61069f9530a34ad234f40631744c8970630bc8c65587f0860c64592aa183b8d60908c64f5430d648d5303ca46b989b92308c8f2a989e8ba252908a617346448d5925226a4a88c8f24181fc391322942546324611ca3474af)
(k 10 21 0xb513d14615e20d2912e3243893a1fc0d63191213a47cad09d09547c3886310613a4588f30420c4851926e13c4653f2560534a55309ab1e1a4a992b28cbb1150b528c2d49d0a931447cc1054a2a15920c9ba3213a4fd6d12a11f28ca5b4627e9097617f26255c26ab7a6e51834ad623c28c6286b13a9583f8348d64b89b88d13a4f51f15d27a16c2587723e5fc18d6b2ec9ca5211f2242cc970a122c478832a61374545751f28c47c6b0ea23e4e8c789a93d4c44f53714347c28d6b2ed1d21c7681d4131324c52324a53d14a26412a948fa0f28e8548a51768a8a98770b61c454937119594c79431064e95e23c22a358319764b8579422ba2043145fcbb09d44c458ee2762d86b12e16a42810ca3106304a121d2f1131352ecc48a9b4655446c2ec62aa645428d5b5bc494465135dc474908c505192f68d151a313515b1a48e9464fc59a5208331a5f48e8ad15cbf96d16610c4fc1c84b2ed1913505d8ee314909532868c97f12a324ad89a8d29ea7613a27607510c2a4572261924d53d1743e81e457274c509d2265a8979130548ba12f1756b12f5654312f57c4948caa605d4bd3b0928ba9a88c8aca2694976578a71210890f256c5396612a166afa860b34d4ad8e613b2cd410635ac13aaa92527a08d2543e8bb13a9a94627a898ad89da864d4bb8bd8795ac1dca315f286898b5a7e8ea3e13a2ba4fc9789f93ab584594a0ba5684e9662d69d93d09d5648e9423b4ab06088f96a0d65d94e2843b82a45281d52b4a41d4771ac4195e0552bc5aa6a2ed2912a214a195f05651f2ec274af242388a10bb10a2848d1ec14e8f9210af4a4508770e612b2263888d2423d85d8ae324769321351541348d1211c441a760a74c49d8af09d0712bc398a110a95857a4a47857818a9e95e4885da3e2141a426a409291325788523e4a8b511a2941ac2191e2841d45a8ad1922a45288f4547688918c4ec428378568230665d95e14c2b4579920c61f8578bb12c2bc4e8bb2d43985d9060d61789094e0af8d69e92112a3d83c8a0a7a8f92e1822d45d86910a2bc3b83b8c518f25694889a2a0953151f0c515e2844ca4a3b46328c2864f4949152760fa2745a91510c15c89226c189f84f4a331412a378af52cac84496a1e42749fa268f8ed16d11f5fcc882a49c96550c41a4a262ab8a1a7609d254ab91f0f2d189083b91f2a46288d44cbb04f18a284a72ad23))
(br 144
(k 9 20 0x26e9ea6a5fc2c68f8a9a7a1622ed112b61524d5412ee55859a2a5344f426a535730b29353024e4889269e94f54d290adaa650c8a8afa7a4c51d07d0b117617662a6a9e916584455311312a427a94a564986288b2c2308988588bb4f47b137116a7aba0fa8c83248b25224cad88aa3e2ecab06595b18a49d3d0e218a9b91d50429e9891923a4ca763b42a49b825662a2a256aa91618aa1826a64915315310a90fa5d91902b4af2ec50cc909349c4e91926a33413a32d1915d2562b48a9520cb2b4c91190409411964d4a9232498658ad3247707d0b29924ac930c61e45588aa325798a9288a8a92c44ac499320ce8cea8262a5694a5e1520dea794116914e19654889a820dea7a7a28229c3ea2a2647687689e8ed4ac4c94112b2225494f4a5230ad0658899262745844ecc54555d1311373148995a09d92a2be8991157456a7a458a109ba522be23a94894a6e5093511d4c4a082899609caf654d3d13d2a494a46444a7091a7a56c1c51526ea7822c13ab294e11665a6a8c85683b84e942254648274c9314334650931832a4a98a68ab2f26295a22a2b5194bc5384ea6a2229ea4a3b4b704aac24dc40854a562521960ee578654c44d49498a26e9e84f53b1394452b0af2648b12912323a3353111f2be48ca9a7a2c24749493d4dc574a98aea469594e27a14e5488b0cb534ca93b4641529a8a18b29634bd5d2324ac2448ca7a33432c9a93d1425948ca9a2ba15d50ca92f28882bd3554d2511f13a1534f52508b1292464ec889523352b504cf)
(br 89
(k 9 19 0x5441622554f28223e9894b4d450d5d050a5212b4453d52ca9594aba3222caf8305192644646724e9492602a493925304934a42528c961256888bb29c0fe304a723a574a796225227a49557222a083352915d282ab8a323650c4a424c9eaae50c8d8a30fe928949769a89e8bf926ad8928ab13d4744dcb9a52a8aa612923256c9391124c1628e898a8210e5855d4fc23224d5318c4f424d1122a4649883e89ea522b49ba829582548704493914a1c52922a3ea6a1290d39372626249ca524555d24c5191616233447d412ac54c4ea9e12b04689889ab6a3e1ac26a8c91d2a69b8668e211154450c51a6a4fcbb21c58c9a8671162bd1513a5aa76046d53464a780d653a3228445a6e25422c24d255dc4951314f26e495550bc94e53c4fd5d4c42549c94f2829da5209322c57c4649491b286459254d424c10c8524e2848994e5044fd1d0932361dc9283591614eb9829c929269a89b90a04508724c3481690a2aca74749d844c89505534f429e9d8a72828a82321aca715a46cbb9412ba9e8a994f19a494aea524ec8aa225b8ed)
(br 84
(br 149
(k 9 23 0x3245d89924a51862869d250e629d29112ab82e84a4379264648a8628ad63ccb0931141bca13562828884590e116282628af0d665c5d9ab14cab813a499712224a4c905317b2bd8f2ae0cc2ae4b8c650c32d1311e1cc6f09321c32ca33145ecc10930cb1142983795e10e8897618a06f0b23a86326a658c110e22a8889d22d250a89762744286595e2c4990891160e217628c9faae4388c9625aa5e47c1649a8a68c122232ca731e264979410a703aa2249844c54493314454bb16a17639aae14e2eccb1bc584505112868f82f82981e4bc2ec50ca595732c6f0cc0aba2a92892a522229e94124c8f94f0fc0a6578a711e08f1145389293218a1f9262d44b0990a3314c78578de0de504ae94f0954944c8254c51124c52932c4c51f16a2b8588a098a2864a42a2578a125232cc51110dec1862a7a2ae444bb49431e9293212e28c5896a31a460b51160812ba4586f0894d4cb18c2bcbb2e629c564408a52e647c122928c12a69a94624a4bc31e928c65e54312903b9962bd2508b4bc29cc11762f64c92612932c32d3524a2bd4103326596a9e8554a18ba92892afa24ab685a85a504268a70b51b5110538aa5449f89d18216a3b8658a7132498b104c8d61e44a8a114e57824d252ec3044c8a716a51a466785185696d1514dc8714d031493192ae8989820169265855d10a13c19996978304930b0aba5345698a5188f0af50cc381269491910297af2192284568c121c224438cb2d48b15529a2ba9a8ad2641625a828cb55b43889532224d2329e9d8ed)
(k 10 22 0x19e1dc5593713728214e9498a2d40c3aa66795f2465384696a246a0a7a18a4dc9ea9e0de2f62d453a7a12347c9550c4a4454a589531471051a3e146679151761bc8a89d1264491f50428c978ca27a6282bd4127a27a629162542244ec9489d865a7a3188307728c4bc9322c5542ed6d0ca5aaba09509533d5d13a2d4991830c526e9784545d1c4ac94b11f21c224224cb2d41129492a0cf254995ac1c4358648c11964ec4c89496e2ec9526ea7847c6589515e24d7b04a99e4580ca679165186094d16a12a628871764556729d310870585511942c84d31a1220ca104952ce9e82d93d0e624c264951dccf19109b8b6b2ec8857a6232845a9e948b886925229c9d0188a695e2869b9291823289d2ec32c1814f55d0872742684e8da156a788206b32c578a310e2981bd6531e54c13a9ea5e2964bc2bd4333c182a594f55c7731455c1dc57911296a883ba52388b193d47d2508f94e2762e6535530498a719e2c8c5276438a18b6aa62ea7a06790ea191b15324d6709368c22247ca75ac24c444a999e58c5591f27611229ca99251568d83064596753459c8d1824748fad651810e9293a28c10e9283b94620cc115ea5858c22c539460e64e94b2dd4f054d590aac394514a1b48e88d8ab2d46749d0b753cb10cb13d09d3155712529a3284ea2a97a329a8a115a021c4f2ec5b48916227a2c446d2929d1901fa529b89e91f5742529e89ea5e4591311b0a8aba9789aa5210e284948832b625e5d91f2d416a9aa762be0652d61c53533c4194e44d3113711954c9893b53c226b295b252a08156948791354ec8f8535514bd19129254569132644a41562da5d84999629d1960c54430618d1f2ba67a8610247ca12b62b45cc24d2f05697310a4c92a2a2a1a622ee9b85ad292b650d532260a722c57846ca732c2d44195b55c8fa7a8e80ad564a8a7a8e93518a918b591f27a2544d49491f2465394f0ab574a0a2214b2ee15d4f4a8843a969a99e1e419e9e91d2dc5954d087504594c7aa62a6898b28275654f45a8951320a263ca71412a252d1f16119912a9e99e91839817428a7a2d453a4629ab58cf15132e4f49516b21c56d534a40ba24d3d15a29c3c81453d2545da2209d2c6305290ab2ae628b51292b64f4cb0388c51424588895612a5785789524c4391933c6fcaa96b23250cdc94b26a2862997697a4a3b53f))
(k 10 26 0x5ad1f27a26e5ccc29390ee19a16e9ba9e112ba8ae853aae9e853a36948aaa860cb22416e488458b22342e88112914e25e648cb224252458c2ae8558aea52208ae93209329c33c4c95e304648ca09909e5389e9162246f15d23e2be678539762ac9316e274ab86f09a29c264850bb32c2be4ca3e14e2d9122c220ad60c510e5ccb719e48c8f84c95e2ec7708b14e23e4c8b5a522469da9e98818d830e22be9ea2219604e91e628d22aa9491f19e1910692aeb491124449c812c212922221cb715664a7a0ab19ecba720ee27a9484e91f32447d392c2c289183b9924448fa9e18a1dc55c4e9921842ad1f11f1fc16e4e8af1a432465926129314558934e4252488c11026789e94e20838851a52304648ca07733c5d91f29e4ca4a3b535254508ad23205785798a4f4252c7a825740ba578891822746f1429787b029cc528c3d8c15cc4a4870890c124d111da18a15d0e26292608913a234ad86b28cb509d126314c10b515e146979963b53b09e8ba1424649a94626a19631832d3528c18c9ea2205f09e4f4cb2e62bc5643ea2222a2ea865a85092529428c464888552d43888729c4981394958f11127a5a8c6234388515194ecb99820a728232d291390a332d2f0979969298a6791648c33c9182ec60a4a53c24624caf12514a29cbb08965c5091a9497b09493d13d4d48d033d57494712b2a8838853aea2649c8baaf253d5f0aea724f53b13550c54d270bb1232bc5182bc9313f27a1bc4ea4653869c659261bc4788722c11614a9d9230fa4fd5d4e429d1b15717733c102574cb0b6a52aba4621c4f4948cb1929aa4a24aa798a14555c4c85e5510bb19e2b4cb19214a9485da8617d314658cd15ac7a4a0c51f49e8bc9169da5e1291c4555351123346488d1292ec5684fd290cd1e44d4c11922b52512353c33ca712549d1116d2fa0c55e53d2aa22c1ec2bc4a44989929d234d44382ec994bc4e412697923252578991453045d99e988ed2552b))))))
(br 136
(br 140
(br 139
(k 8 19 0x53c1125aa3e49ca8b062a253cbb25a2521828f92d27e4cc266a8860a5a4ac9493f23e5390e176182949331e4102bc99e0b547c679272a64fc5692d644176294469651494d4409762d4559512d654c91a8a11a948a4a4e518cf25aba8ed08f8cf514106aaaa20bb20423cc72aa568568b31f42ca5456d2664d56705687d31a20467a8ac88514c88da4d52d0a292d5b5751da588aa83b5531354cc6f1460a89024ed831da4b4e28408ed58c66c96a66418519331daaf85184cc518832ec58b3255851a569782da29cb5a8a16d57cbb11631294a6608d1acb5a464ac9793f1454b429d252aa2c64b5531da8989c94901f4b158d3308f8c254409f4cd892a22840d43e84d8da569621332c48f8ea27e1ac8f94f1495443d8fe15a5449984788d1e458976a297905d49fa6a2d44588d1f43c8a28b228529099a8a67854c26d3f0c1514bb145284938cf4941424a5714b4cd)
(k 10 23 0x29c8b1264d4182528711b40726094223a65876ae29585915e0b522c6093d5240b54ac8b1dc9a99e1163048f93d26a408ad2462ac5b8b109780e2b9a6a6793b2b2544a7a362ae2ac578b54d4c895925eb18b192f3054f2aa544949452760b29989aa7a5657302bc7d4d4a313519eb8a3e1734d55324e44c9184cc4cc204a72d4928cb48c63c514524369851294956323a1422c58f48cbc99a21c12691a5e0b548c979530b75c42e297a661822d4162cc98125a584b48c0a8a99833247a664bc3dadeaf891a4a16a6fa261772a648c524b11be9e87f13d162ba8890711969a89eaaa8d84f45a84785888a66a460e248ca495546c9699e2e616233cb50cf1cc49855c3f23a0b12d47b196918ab89e99a5645251b28a32d3347d3f0564968df26aaf8304cd22632ca74cc9193b019a53aa24d55f2464bc29d1f1490eaa787d276588ac8cd4a4304af0b126a08d94ea99134cc48c998a347c9793b2d424a998b525e2c4494a312548ccf1da9593e2ec16d4cd3513553c27a4cca7a36a989aace5644cd4524644ca8927056a3e0f2154b6887226998cf2522c45145d113093955224b11464bc165591b45946912315a494998872a22ea44c4595111448c43a364ec46d2f04489317629ebdac629d1f16b10e59c3b9251162d88f9be9e8a51daa4858c5652f0cf0b51946f5830b129c292b1a4a91899853ac68f89988923e4bc871be9e9270ba95947c2b2588874f43c88b1be49428a2e2aca66554b792530654c91a261592042b240a4622c6fa5e053ad6a892523e93a3a162544b78870a14f414e67a3ebe8678192ae14e33c3688d1a421c552fa2944f5352aa8d84cd130792ec8f95a3b53f1330a747cac8ac99e24a49c9f93326a14eac9134744cc30e5a8cf1354cc2ca3a588b68a52b2948ed4aca90664bb13c8d87f15e59caf95724e37ca78b124a3b415227e32c9315125d1f24e55cb395f1be53d3315115947c458af1be53c58a560a715e49c931134fc7694f236a98b181fca72c413508e66abe59d33066a6637d131534f453cb8a3612754c8d9335ac49453c6f93d4cd3b15715e28c9d83095f4cd1f13d22637ca98afad65a8ed27c27e14e53d1f08d9629aad61334fd1309ea9e27cafaa613f3348d89fa263b4b5066a6647c27c9f9255ac44a4e1332c53b2ac0a9a529394301fa2621d3f29c9d81853f03f11c5585f0de06118249cb392944c9f1be53c9d8ac8ab54d331530468de27c5593f29c6f93b46c4cd351da5b96613f133334a7855a4a5944485d96713e4ed3d2269184994f24a1021025da2601d48d9f1232b52f1331ac09348d331be21c7f0ac9331be53c3d9232ec4fa5612f4ac284cd27a26689a52053d3d2840e291a6666891a265384980e25399a9992f0df2252713917948c958a880daa8af291a3a59455c44ca4a5e27eaf89fa769982f29e959055ac6a48b3aa29192f2aa4b49aa9e15154ca29352ca4f49194f29c23a99a4e0da4f496866a7e2be44c9793f4cc959354a4b1094a4613d48cb8a9e13f4f411a9199a5a8871490508a53343ca46ca84fd1d2da594aaaf22464f53313f0b126a2929e8cd2d53b09a96a4ad2f13d27e6fa3e3b4c7))
(br 146
(k 10 24 0x33d2b14f1768b95724e0433348e895544242575174d448460d2b4cc22e5d96627e4844cc67a56498979172a22ba90a2a3b448c9f8a889f8fe8f92116e16e8a88aa8618e0e248448cad0634ad430872ccb689193613624638a2e0cd2544084396614c3686f23416c9186f2dcbb1da3c84d848c9399a544a1a3e1d42dc3aa2a1360a6a186f16e5d8490408b514a268999422459d0a28558551e490831d635444554126c6c53516e9e81513343907f1762689189313e998f21768a99d19e29c3a8e21762f23e84d8b74f4679655f4022a88a289594a335435743340fa19a5086d545171654844ac3889b12723ea896619a0cd544bb15d29c2566686d33c4d92a5f4574750a18ba1f51517b0951822453516e48d3d1a418e1565d87f0c749c1343a96e0ea2468a965574ad1822462265b87d0fe9e9350bb0ab11f1762697150c22e5d96e4d429d2704394e1e4508bb12726a8baca2461bc418d62861825b99e668b23b5490c185152f57517024d832ae51d514ac9f8ed12b4f44f4b693522e2dc8a895aa2c393315d04545cab93d13e2866387148c0a1a7e8f8cb92b54427d3316e45d8711f27ec892f0c716e16e244998c126c3045a8b727c4fd4327a2a25b52b48ccd030aae95b182644b29690a655c9e83c8c154d6d234a485996e50c95a269484a45512a2d4d48508ba31207a4a850aa28e867a2a23a0e823e9e8bab682dd490ee254284750b2454af0fe23e4a48a98e1265986f4912d45d13d074624b4a3aae84f42e88a5d8a703489110c2953f0f20de8e8da0ee0408aaa2999302474d4a7a2d45288e8da1744d0cf09393f26647d1d392151665152529785747744c0da8988ba52b6810c50caf454da83d116908e21131dc244544a54aca785b4a14f45941d23460c4ec23d8316629c9309ea768f89e825d1d2ba49c9aa5e2563685785aa7a2e89e94615e9099e0da23e46a2e27e948978518da4844853d1172351519431c0144894e16e4982d91705b2451505b12244c330cb13316c29cc710e2d45502d9264bc5b89e90e5d81145d8b514e2554912215e8b88993d4fc4f5811151e44f56d18316544c9e879155230bb0bb14e47c9ea468e8538cb25cad1da548549210de27e51426d2145c15291a7a2463d89e89e94649c9093327c1512ca4aa7e20c4b8ab24e07d49d2125224e5bc9f99a0a951d1304d9694cca38832469785692f28e2da89a7a34627a15290a764fc3045196315e0de14ca92da166a88a893ea382a29e952918389232761664a98e2ae58cae9330a94852f47c9304848ba8a104750e223422e3a92d1172b490a5e0911d465045c504654858715e544969231fc246ae83a88ba465692d28c2b415291a924849586916d2453d454c9)
(br 137
(k 10 21 0x9f334659432c44088d2722865a8949490fe6084999215648cb2a8a2aae68aeac26b464d8d1435f4d496d24e8f832e47c6d2ae1f5450c388b2d6a29270b745d6d4a40da8b8b72ee0fa97a66256352b6a8e3b40a72dcb3126166468948870de5994e24cb125623c1bc8b09331c18e5a95614e37c458ab25632c6393e18e4886149f256524c90a998e08b515492563b4998998ed4fc10ea49be54a7a44831a549951b43489118d2522d55509a28a5285b8b3324768e20ab27251d5515505d2aa4741d4df224dd89fae68f88b8694a285baba3684d17325e9688d225290968c2aba94890a7e28e8f8ca2da474948a3976958a396505151f2249392b28ea4ac20415f4c39734cc0ab4cc8d059a66a18a90999264584586f25255ca396e0a90de1ed4708724c4f8166288a94fc478a993f55c4f8548de5b8909562be0de54a3e23e31c4e53f1024694e16e2ba4985b94e47cdf4f47692a2aa4e431c9393f14945c57d210d49125cc91a728f92b04ac57cbc8ab4fcb693951ca7474968104328892ba0f22252d15f4756113f2922ac51cc70ea45c8fae625a95a662663345384d0aea921c4a18fa6a42e644a5a4ac46a520b35143352725a24eaa8578cd57c9589996e588949331522d4a189096e05aa862863799718c4847d2da16eaf96223e16e9996b2523f854846d6d242a393f16a5eca191618e6f821c90a8e54c918958b323e4852902a55b4fc4849496621c4fd750b3292a989491613e21c2cc8d4ad5f08b1472dd430c72aca74f47694224e16e0a2a4e2d8b751d7325e054a7e5392f2923242aa4fd271550a74f5210b14754757c584638b10b125e9e956093224484c913f22e16125a53853a7aaf86622e51c324932865b45b08913e334638932ac27216e6499a31c939621562dc549735253314715215f1212dc8715e1987b07524c2342a48716c21c95a5e12118727e9992d57d1702c9434fc5552f0b757cab2ec45c9e82b84fcafac252450caf51ca70a0a7a8e84f4750c630a8b96228e45c93ada4b523027d2157c2ec5a8b598e558afa5e4fc5042a52f2da2ac9c93f45c45c5493f29257d23054a7e8ea3e3b4ad)
(br 143
(br 158
(k 10 24 0x2cc99854a421522ba99854a7e1524f8499660b32d446a562be9087a292545751495b42925b54f1262cc6f07f2562a22a44ad5f242ba895a8653820c5398e1d43f9be1622d4608574c72ac6785393e2a25491b0648092562926f8ba26a59864895ac62cc6fa920c6648d2162b68770692046c4a915130e2046fa8a2689f151054aa29aa3a23476b522ae1663b5491335e44d5151795445ac63549176554c08c0b76244a95049f85386f89fa925485596627e4d426a26a921564ec359662448e96a24632c24c4394e33d2b28216658c959231021829a8de0a929ca495d0cb53c4693e3b57513f26a2c4518910b326a5a8958913241da5a85d0f21924685f1962446087696227c4d4a731c174378aea8a15d5149593f4a44a5811221668e8ed14537ca915c8913b19624613321c4da924fc2a52b1565a96d0b795621ca70256a8abe5396d27c2d41fd492cc15653a42065a564694315d19609f32d2b31c908c23b4ad1212d646cc994326a48c27c5985d8c205757c1e93b1fc2ac24d2b27e3249a91a2a53302690a27e18e428ae156ae89099a1564fc8d054ada2be9593f5d421c9093f1fc11257c7510e19a558cf5444a4a48ab08d334bea6a5385cc2089da8a638af1226f8ed25416327d3f2ba2d45d8c104a85926c608b50b52343c8df4ac34832c9f2240f24f88750458d3513532433432c7927226a64a422d614103312ed990e0875ad5f51cbb8afb3660c2344b09f3063789313318c2eabc93506315f505494ec5d45a87909b324ab2cc4d42ac5ad73306ab92f1874ecb192304aa72af8658a1484485554a41662289592a091a7e5749f16657c2ba65a569c8598d26a427c9c86915a2ac66a424d41225d84a95e1e4568b1053ccd1645516a09b27caf8afa421c8c115f1565985985749b4ac3faa21512cc690b312a12460a6aa482f84992a32c2cca1857a564d4b10ea16225456a42648ae8a78b527c575354a43d0ab04f99a0ab3353909f0f267962162244ad1490cd1e46f9662242049a96a276254c109f09f21c318b69561dc26aa396615a51d2132411b27c3c9622bc13e5899637c29cb513b0fe2bcb31353052915c7d)
(k 10 25 0x29c45cb316a0baba85d43d96a33c918ab1f44f8ca85592713e3e9910c2aba45d451512aa0fab6945674e486455d6b417d3503eaea5549ab3e182268248a28408a91d4488a503a22eb6836aaaae9a916d4ec45c4d0b31f5830912ba2bac1848a6a0fab6afa588ae88ba8a28a3e9354bc768998c28bb37c1a44d0a708b9362fa9985894e5455d0ee3681d4c988bafa4d8fa09195f2a4306c9ac64e4a397b5745f48b92933e5656d2a24ed4f03eafa1631b4baada9a85887d1835b49a97d2cab08af97d4ac5649d991095aa214f1e57d149312348be9923e81e54f0f44841d51717425253951008aa226a176598e2a89214a49c8c914909b324b11f41c44a4bb19e45c9c8b107d18c488d20b129c890a72a2548349511390e23e8c21510fe3684a4af32c1b42c49132432ca907d0f46f0b32fa1a14a4608fa112308da9290832c5171755d02a29f9125395947417618e558a90734fc599122443c95937d5511a1821bc57ca8a2e55c5385856516529c53d294d445c7706792e95860aba668ed2542f21e4a2a3a306c4876a420588cf4e43a8790e22429492713f242548933522e84f84509f08a2cd1715d0d21243c92a13b4e53f2423e828c8903a94e28ca947476aaa12b55476ab20891beaa82ea2a16ac283a87f254136589595b4538306305171175d42d49f5149785a89f0452cd5512f16245c598814ac28d1515d0792c5211f42c66396d19e2da6089a3b54900e461425ea795716a1f48106a588599261dc2a28b99e2ba539610c725d49514bc99a5085a85d89f08731c46c9f96aac87d15f45c2ec8b92a10e2b258b3e2a255d2f1da0911da29ca91592cc27c4bd391522b28d8a3b0649d2b1591431da52457a5e638a894312a9f8a28518ab4bca8a2eaa88b89f91b1421e41f4c95545554f2660a28eaa491b5740fa9d95f0a945d150bea8253c8b8595e476a4211d61c5795d2c63b49d95524e4fc5243c8ed05398e45c5ab064bc4bcac93f2a44bcc95141f458933053963634ae987454554c91da9089194912a4cc8baa2b0850c50d3f5141c44a8a2926649391590598faa492b12a45c184a0aca3c97933432c3b5590c74ac5d8c90d624c24cb31520f24f8c199a13e35a58a2e0a629cc188b9832aa454448971f47690e23a45cac8ed254334334b31522ac1651706124e334c91172eca35b4ad))
(k 10 22 0x812864d42c8409461cc16c3c99a2ec4289095e22c26cb311a0f61624d426c3127c30869166204b50a496623c4d92f24615e2d4cf0b35b453982266048d3f27c908872a64bc9b286588753243045a83328e53c6797502ed8745c2f8930c927c574cf15157c470b525c325230a71330a945c29c6d5749384d26a29e20427c6797d0b648c5b4815d43064daba3e852b225884d8ae95254ca192326a978ed099922524b52a437a5aa5212f2a4cb2725e41ec8b0470de4f8df16619e51c9f8df25e5d837ca913e2344389116a1844d46f88d13e3d98e2b651c5989f1414bc9f8df3042c426ccb0be1dc5a84d11a16a638a396664a7a448768e20b11295d56d18729e6688904895114a5386f11629eac85883c917192b6893024c4fada2494e29e1e86490a3e8276a895f24eb6b3a0cf1c44d44a4a919e1c46d09483a88d8de5499e19c5d0599162bc2443499e29c12ea89621512c41bccf1f49b04a45d22c8b84387129c1d47d51c4bc4b94f19e45cbb5740e2a38cf192564bc838aa296aaa0970de678bb19219e50c21d872f254c4f95929d1d15b0575e428654c9b55ca384d8b688d2c25ed5d15d544a18fa2369a8468a761c27ea395204983299e9793b166ae84a55d11a4b54722d3d1470a34f4599be0cf0cf4fc5d86792607aa98df4f44d54722e998ed254474146a18a933cac9790cf56c5749316209532c639171691524bd4707111749c4d8a933c96aa219e5e52109304d8b15745a98d1f5291da19910e4a4a916250cbc8bd8097ac66796a5484f8a90cf22c9b32d5d0a91264a96d04a88761cae94e18e14e948751124542cc7d2342b6678cb2da27e4fa661462ccdf4f40fcb982c48bad22b2998d226631c790c710e54832cb3224196588a74542c421ca72d47685a85a9270872a51d0791f426d2d1da334254b133d6102d4608890812c55d12a1223a89317416abe8304a532a4a55d1265b4539330cf08b2d5152423e84588916a2cc16a679524541f4b116d61c33d331be29d3d05392645434829c978d2565a92aa2c408a608fa2aa678a51341665899a3b5492842769f8a38a71570930790932a4a1866a389eaa62f82d4bb1629794f15e23c76abe28e10eb7854a7e0612c41cc6694e1ec518b50c74555f25e22a9d8ed27c12755496abe176c38b11da8b815721cb79530f6a384592d4ec5f09e2be1624393b2869f8af29e14624c31c5a94e19a28cb10b54ec7693e306335170a4a2a4cc768bb13f0bc91a2a5471154ed3d065a4e58858a2e23a4f4cd61c07d26cb11da9788e2762862664f93b1660f647866926b985d8cd45c126998548c729c27cb10b32ec27ea088b16a9d8ed03991e8babe22a58c76a5e2d824c9f0b14ec9789d92f07522c2a49326629d151da0952ec2cc9989f1268a8a70a72c54725c2eca08b111527252426d3d29c4f4a08ac96a1f48e8ea0a9454a3a2e3b5232b52b)))))
(k 10 32 0xa989f25e604b985d95e0632521ecbb1da9d895a6624c9b831c932b212a52c97a6232618e4aa8e03cac24a92f2ac31c7d0a3ab22a29793713728c4e44c8959121e44e8a925428e4394e68a3e2661562aa4e49516a8f8b71da4a5270ac8628499a222c4ccbb09331d2f16625eafa9259c4ec8f9331029f84ed1f4740c5a92a18a34bd2b1291272d49f02bd494bc47c2ec9ba5e23e4753b344a689fa52b585986c4a91422d49f9314a4b71da8c8949330c50992ecac95f29a8c8b31922dc3b462a4e9089789f12f2ac9093b1274dc9e8871350628f64853b0de16a31c9f2ae13eb382d4911929e84dc5daae4ed2f4ac2944bcc712f2ac4d56b13d0794bc24c559926884495951c4bd1d13d2cc76a3e2424bc9a96e8a845425a5d8c7254285852e625e2522845d97328c9084492aa48a98831611851943a8c28952e6284b70da2a4a30459461fcad8830de4d8a5896a429998a2762b6314af03f1022646495b12115ca30c9454b98a118e28e5485d96a2cc26d333453702541dd292ec254b31924cc215151daa48af12928e3b4b093915e4b4aa933284544a98a31921465a8518c92742757315214627cb314b4ccd10632a6149454690a52ea968851422ea4bcb397b2bc14a2bae6176998a495262a5625a1da2cc16a51983152146559330a50de5987912d4bc63912a48c48a15549085d83ba9207b1dca30bfa92599791424a851992094a5e52d632e625e485330952742bca118e0a51dc1ecbb12a256319462fe2c651952628979352c2554a481ec4394b2725a8b998a0d60ba439762ac15ec488112a319461cc4845594b4cc28c408ab12b52cb33451f12f26e06291f1bc408ed52c9b85dace4184e9671492ec4bcc50bb1da3149389d52c2a4558f2998b38e62661325da4213a2d41ecc55cc1dc1dc6b2424a47696602189d2ec0ee5d96a2bc810d11740f652c5d31428a594c52dc5fcb5a523b4a3465170a909924aa389193e22c4c448c928871164b5151255c4ac8bb18a4cc9e91f31c524ab1252724f49892d2beae8a39a22622ba28e91893a4a4b49ba2a22a4b55b1a22ec6293327aa68b892328ea0849d412464944994d2be2c45d8c52664f48ca7e2dc48d5305518e2c46293313106295d37cb08ad5248c92705798a2ed3f28e176999521064dc918b72322ad3913d1492ae5e4c196f4c46589328a2c4a39194ac18e6f863aba4f45496b2824cd1525a22a4ad2508722a3149184f4bb0af20c4391f0bb454508418872d4528de0de4dcaf9160f24f53123e5793f25a2349393923249431cbb0a12644e9151822945692610657c2394627a3245295b18e47c448ad1824f9470a14cc559a297850c8a9a21fc8c8b71522cc2753312323e638af82ccb72743f8ab2465bc538bb4fcad9531624f4a3a3a0495151fc29c9d0a71c429d2727e1968fa8e4648e95911f28e4954111f27ca99231622ec9e93318a2dd210af0c5524c78bb0ee13216627c5ba663144cd7302dd331cc4f97b27248d793124c4ae8ad4b44cd6f02dca10d22a4c510a584ae89d0c5554ad9410408d130a464c509a18a4e49f8fe5f43155d0da4cc5689d19a908688bb2b6a285289f15631c57852976254ae8ad4b4929315942ec28d492aa2843086898a5b41fd730bb1dc3a85d95224a554a493a2b41fd5f47c2cc5b93f23254c5544e45a8b313aa48b3aa6b2862aba2ca4cd451392eca085551f474ad85d8c52822666888fa922e63a419cc556c569712ba969312242754708d1212a48c92d24e538b145c274a18a984ea86688b112d2863f8650a1aa64486888908d1fd8911730a484a48969a219727c7716293831d2729214e2d4a69a22bc90ae64ac2aa34517286514ab86388954c31d2b14a28c1ac9d0af2d44bc9593732d194a476a261271494a451d2b26e1274a5410d14bc464ab1474fc24aa3894a5e5cc9f8c527aa992129a474768b744d1b)))))
(br 118
(k 0 0 0x0)
(br 109
(br 102
(k 10 19 0x5894e8e8a8a822869d8468558a18f22ec34a3a1669d8b949450d2909b1462ec2da92a7656424a5da5e31c7111d0a349447492a762829795f19c25a5192f4e424a8e89b2be51c94b06494ac8b128a57ca392d2925b447458a52a18928afa529c8c18aea5251ca897b2beab855d4928a49499a5e6081dcac9331125b92f16624a54427d3d12d4bcc923216e2cc1465b92f1665283597213b3045c8ea276648a753447c9d9332ca50c5b8a52ba29cb103ca4a2864fc6789f25e1ed4d14332458a8e13f0cf50cae91a1662e458946116286b295727e494b719524a434ae92d1c44cc50c6355428c294b75444ccb1a5ea0823e4f897464464a31560b64b4c914e2cc5cc998574ab93f494b9a76156a4837a9a12f1bc35e378ea2acb98a54b4b74a4324304b307707717924a29d970b35ec791752241129992506f214bc8978eec485ec85564b70b293324a4285e53715d51d3b50c24aa18a188d304a102c5790e23c894a860a664a5a8ea360b70deaf97f2de1fc4f48f23e28e8d91913308f0c24685d8e22528c85c91633e27a5046928a5344cc2ad410c2428504ab2ca55c772dc464388a29562ec7d1291574ccc10a53452f11b07111ea191904fa3227e599821fc19429d191411dc1a5690752241dd292dc8fa3a898494528c94bc14a274588b32dc2dc9b14646c8fa8229a48464ada1fc53c9294546453c2a6a796e1f42dc4d8a3574624610b74941bc2dc60a4a1f48cada13624a8c9a294a1e1123244295f25a524869392b22dc948464af94113628225a44c2193929c1ac07e1194e205330815240c64b51d184b711d08d504a31a242b0a25a18223a464b70b746d330b74349c8428a15342248c9290899212321a4b714d2c250cc2a5aa493923e284a710d29a6894a10d0fa4b54f0ab3249491d0b90faa0821446d0d2c49c91d29c25a4288119429d1f14211d0ea5389b102324a792a0b75248f9392957507f11e26c46896a7a2244692d0fe474518449364294e05ca9a0de8692d2dc3f89b0b755ca8a8214e2364f54123e475430814e42725381a46f13929cb712aae82dc6f4bc2345c9a21a22c4648a523e4348e982b28624690692e25441e4539292dca5052a3e5d94d046a762724291f504544c2a3a31c274234a309b12a5299223613e6487f0a31a4114318a30fea086794d0a65b97226e2e25758115d4a51949523)
(br 134
(k 10 23 0x55c9d83b94f24a6149e9452724c49995f2261322760b753caf4941dd1509d15e29c9b90a1d29ea464682292511f05da4a30a2a2478bb53d232be18329692a7616d48d7307745448d3d1125148d5042468a89932a5d4265652aa13b4c4454909315347528aac89c92a07f09908b2dc08e5b93a18c2dc8d17e8d81748d132236a0a3e266afa7617629e2a23b8fe22428c6310a57c2b24e94113229cb748ca5074a9e2661d2b98b62724ccaf96658ca68265332745b8749334549693129604fae633c8f85786f2255727a042899274518af15169c5cd2d2dc58c13e5dc34aae4e8a8a3e4ec13a35989282428234af276d2a4a2c6544a592d5d409d4255715ea6a9e91856d1f34a5344e93b51c2bc8fa6e15e5044188f176aba464dca58b32a624c9d8abae64548f88fad616e5182d94d4e50f4d43a41333a51f22628c878fe0a52e48aa360a795e3a44e89e92e29a518bb2352311f26c46ca389526e8e88494f2760a9a364b4a08de4542990948c5384a8c289b12a91884a3a2ed3311b2121764a83289d95e8a85c88e8824294523425453d3b21212a5149943c4ec5391321e46c57885294b713301ac378b9a1229c2742926e9183f28e5b91d55c8fa6a5889182c443cb748c2a8930994b44e51f08e9a87489a8f63f87110f1971629193623e48c57aa208b0fa2dc5d09a90e8485988a1e44d4512a28e88f87f26244c8d88fa464b43a484a3a11c4d4b10b11311dc16d351351a40de4d55716211454421d9726a349474742c52d2dc23e4dd1d26c624348e24e84b49e821458a36574a595f23e4b53b262b284cc8f92a8e95116113b53c4d9091512124dd1d23e92892b0a23aa282ec6793b023cb713226c58a9e18c5d8d62bc32e176a7aae27c55d335cc4cca7abe918a88b5874b2e1f4551321d24589cac21329282d8d60d62aec4b028f8cc8aba129893715329e2ae5944ca4a29a2aea793b62453d6118922455c92a3e2e6b588fa728789684cad6494a29092624749ba8e9a91a05ca4a266a69490fa9194527229a2dc9982e42f2b293227ca496e4cd230b2a36a88b5a1e28a8f8ababe9d82bd63036a92aa22654f48c48d611731a4a392d157132c4805323d4f0fe5ca6612355d491575ac2662665caae4ec2ae292998d22341c9255851f11f0710a6998a32c654c96a7208b53c919333a5350a787f2763a4468fa0fa3c9392c426626c8f9d24951d294c108f8af2462a87f28226c40827c559721764c84c9664691d11f10908d23e2a2c492d0b913a26c4282244c91a5d8af48c16c84a3aaba6a608429251252756109a91a28c2e4851254ecaf8af136a69130c110a14d234aa9594ec8ea3621e236266608991355651f29a44d3915929a23e9c92508d17291848c4c9393055f12323e24627c47d2512543c494a32d613ea697210f304579532e658c9688fa769c8890935653504ca462cc47d3926c2251d294d1)
(br 138
(k 9 19 0x8d93523a11e2e47d1460fa74858857c9e9625c48da5e28c2dc5c9d213648d3523e8483a85c9d2458af8ab23e31c2dce929c13b19e21cbb0f611f2ecab4745f885172689250549434eca889290948c3882e92d1520ba4b523624ac83491f4eca29312b2ae91321e4cd7d0b895250caf9594f44d82ac9b1622a52f12f1d29a8548459464685184789da5e68822ca346c2286f2121ec4cc9a90a8e99204d8999522993506913b12a3796e09b2dc918579d28487d2c42ae13348d2f23e9a85b93b236a08e924a197574126ae8b72c4978c495216e4cd350168b723541087a6a28858a42a697223e26a095424378af2dc3e91f2c51d14d04ec6f23c3e889a125887b24a47c388810b128cbb0bb047471136518852045f8b93444944d8578468af1a29289293657c588ab1092a52321e23e9a8499330af21e9293b23e12547ca34bc235130a68fe2b22e4979230bf474850ce544214a48a8a761fca191e11a3da3625e55c3f85ca66749924e81c48f23623628cb9044a5e12f214b90b95356b099a6a4847d14e2ca2541b53b25e2a2649411024844da4a0a349411647848d612329283e9464849a97211e998712a45343489292d1722bd23091952152a8b5abda764b4a4a3626cafa8214d1b496aca1ec2ae4ec968af2426488997e1522fc9d051952274b94bc2366496d11b2a51d0a31729a9a212f2ca518670f629ca0a3e23e9a8cf0aba464bc8f2e433c8e88925e5789298e2ec13608922ca36a45ed2514723e25a9293511f4bc9991311f2ce8d815251af6146b39132361ec9aa3a68847c28d2d236474d112522c8993365c22c48c28d1f344c396b266b9992a18478478429461743d8bb18e3e8a72c41524ec8b17b4944a9332422c42c4a72dc2bc8d93326a57ca496b0bf55c4cc9291d1625251f16b1f42e4a73a4a5)
(k 10 22 0x8f9522fa0bf674a598d274b693b0854cd3514211ab28aa96929e4dca0a362369688f96513e54c978b725a46d210dda9e2c29b8ab0532fc9092f26aa6820ca193353c9f92f26a8c81ad0f0cba366154d0a91355f51f14d4645085494113223619e42ada5f42151f2eab28a3828d6529e8fa5a9185348d23227412323c48cb690a29a5788343c4fc9792656ca99331ac9d92d0b693536a4cc6b47c246b689d0bb8aa0d665d2347c5949aa5e2caa681552346443c4d51f1195345944d51f13e9492d0fd9f16d1712f691a8e2ae66c66d2937e5dc25a9190f6b44646ed370532fc1b4348a687731ab889948c276369854b45c5295942349692a8d98208d1292749fa7653ccf9190dda762e96735aa689d8d2252578a0a5a8d848d7b27e4b51f11f1234b56518914f50c8ca4217d2a26f4d6899b1a534b90d223e4c9392525b4235194d448c6088d2329781524e84ea521724686955c4d42ad2347c57a1e6884d4a90a92ca47d211662dc8d9d229a25cb29292365b418c6788712f18d10a9aaca51ca291a097152498832b651ca193a12955c5796d286c793306784d8d6ab8578ee15e1dd6514f15e2a51b48c43d210219432f613a348850a967460d8d46c286a79612349992f2da4d53b048cd150cb08bf242968b6826c8512f484a894516d15250d4709b674468fa46c3042f6469451ac2e91b634544550d11692a41f54313f4d4624be961484468b68e95444d4a893b4cc0d607ec49360d650442952152136cf8262348db1a4e8a185855117150d2327e5b490a5a8f99211e03533c4787b2d631c7d16e125125584a92660bf0a62bca90ee8d84583088b1e55912514746d291250f668c26d6b17e13346c8b4bc4b460d334640a391b10438895136928af2a45945791f464aca4613356447ca925226e26e9993f5cc535191912fd133044ec22c18429a3e1574cc4d8fa23e919825e426654a3625e2a28d94613b14654a8217b544c29672a629a59ca99351231554b26e07d2144793b4fc09b30455a4623e42a6611f33c9d8bf2522ad2f0bd87f584a894346d2532453838b0e5c4c188f13725e8c8831516649498215e4a51b11225c11e2d88315e24ca90a295129648c59d7312e51857854ac28d99229c01c4af51cb39464bc9989b27e6489691f48cab08d95225c5797e05623e52d7d2cc1524a45f91930459a266884584dad61165b9251122ac578b319e26a1894bc9991f1255acab8af1125486096e5f84d9621f4539d226a29a2145d83796d26a5f91f4cc2fd091461f407e5481bd1f50ca88a123644c10a52913555332464d44a51f1611bc4a55d0fa15546d0912901a92ada4dc97850891a1210e286948751162349a95147c4a44d9614b4448f61354cc65cb0a4a14a1d4ca97121ca197b49484a3e0ea2256b11f4bc1368492505226a5a4691442a54d27624a948b081d4a947c1f4890a94a4a693b57469c4ccb724a48c2e6424b724a4f8424b75ec51852850a4a5655128609f4945291a8d8c287d44d573044ec948bf2ce4fc9b94d11f276ab85484f5233045f808d232bc1568f8a617448c608ce1ed2514d2762bc8f05788950c5584498226ca313b13f15e13e2fc8509f304a925a8d855d3326a1569291f4bc23e2bca92828999216e25e224428399231125091f1265485f95e2aa0eac496d11a214a1845aea05d2fc4f94a608555090c122c5294124a29c558af5ec2fcb33a415e2ec96891a5e478a715647c07b1dc712361fca312d2fc47c9a9370f25984f87528e4bc9f821d5747c3d88fa12144ac9291432a22a51b0954b4c115126a498234a944cd12751d))))
(br 100
(br 102
(br 131
(k 9 21 0x175133166149254c11751172544c96e968b514755c45d3103bb225d497a761660ee5b8a516a4ece90b92924c4448b513b494aa84689a9461125987496a948264894b421c751890852ee305350519829484696a1469a966bb95524a2b8c70c10992542549295a2e49f08d34c7f0ad11235828c28d3515c638ea0fa0c14b47491213e5c8b518e34a2e25a4a52f1568f94d05b92a276524b50ca0b31fca786f14f24a2249f16a4bc55a3e222998998ea9e847c2ac2dc698a314a4ad25095304770ab16e2da520954cd2106089795a3a4214b94b49889aa7613612a559350a33044f88d14a1a64d5211728f85b84a88d0955252d4a415a6149d93514a998e9172a684c5352042548fa4a8b8254928a325613e5f89296e949334f49d0568569668887d14a5544483a82ccd31112dc4d9510a547c2695a4d40fe23d3515627cb90354a51708508545cba96526a0de1668b92f13525a4f9725544d52904b52924254c99a92594aa93d27627a97912a784496a5889885451707b4ec9484fcb726c4ed274942dd55155484d9)
(k 10 36 0x1dc9d93e4dc348264ad504195a92525b8568e216ecb93529e32e28d2745c5f89b494aa8e30a08a984f95a38d4d2664a5174c4a19612ae3047492b0b7053d2500b9360a49592704caa24a93e6c95a112a082dca792b14a2c4a69b24cd350b14a45c898a423047494348c09f2b5230ad45caa8b91895844a5572424c445c9189190a2645ca6a3a460a3e4bc9c85183325e525264b71662144681dc3c88117e1c4598a5494ab84090a3282d4710da5345289d55427e312c2a4a038a4aa89415741655715150c369211571512869f9172429895a14109a93b2dd574c4891c622e10e4c4af93b15624cad040a4a45c651255544493925e3051f26e5844aa3a4b44945b5212ea24a364712aa4a4364b72ca2344ac71a9a13f2a29295f182224a693925e5844aa3a147474a68b1266a18388b74b469a264f44e45043ea524c425e9496a26247c949321c64a54d0b99291b2988e345c1bc25e4a8b317247c9c96a2523e8908d929e4ac8f84aa524c8948d945d3509c82553524245cb711e28c6085a95a2cd311624a4898e313147c12a9a9214f51d11702a645c9d1dc4096e0ad45c9916a2944d9b24ac365351174bc2ca1dc499212920ee1051d14356cbc9171b26792a05696e6ca4624610a48c4992b33c90a7a02d44c87114a9a8c1254518b915a91a3e11726a254b29b259824c468608fe25e2ac9b1664a89a96e26a8b85b9b294a4a87816e1bc9507d13522e47428d3b12550c9533d0f2522c44a4b306792a8f92d12922c4fa360de047a8a1d43d8c2568524478752b51716a1452b4a88b511a23c7d16d12150401f156568b92dc12aa4a4e235330b92a24852d24c2c51d13f28e27e34c4689983f1263e93e31c4fc8b12a1d45aa7a4a44f4528a4a2e28e10a8b865149162474a54ccba8b5013ea08b54f43a91715a5888b1f43884f92a04a9615444d442a5a1d4b909f2fc18d3d09526c26a5a92d132518519822945899e0930b34f4954a52b09fa9e25e999410a08752e52109307734cad94f15f0a8b5ab68fe234254909366441fc4cc9f94128ea888d0ea33c2bea4962c2a2e04a88b4bc0c60bacaa4845a821464f8b68871fc2da594b9182498524a892a13e3f89358421445d2b2c535018c5f1b4528b916a242c289b1322344bc710b90ea3e9911492549a8294b15844d4cf57412a95a3a2fe24d7909f10e1f45f84f97215610a2cc4f9720fa28cc107f09b27c598952b49303f8d311a26c7d24219c518a196513f166a28752b4639622d41352ac5a8559722c48518267a7a8f8b28a095d5b4d9090935063afe4d5912d2242b7a4e14717222c59b3e9585b8d34fc5a4569214bc31c698b72da9189d94114712a4385989f9a62d68b93e0b345d5b0b593e9989da8628e11734c4b8c713627659af60b928c3043f33655cb493e43c13e28c950e2c896524c4ed2f05698e0a53042a28b95a4f8b548c1268b87707f17e6389793b22e9089093e12627c5f8c24c84bc8b12f2826392314145c26cad01b2ccab47c47c04aa7a4289947c1345531a5442665449549c308268b90ee28c608b213d2547d018d3d2549391623e38a6a48c17e4a8609161f41fc0e4992e424ea893f21e12e9a96a958a19332dc534c892b1160ae0c2348c61264f8498a6136398c394607f27c30a468b826c5c92712d2fca18b296e4a81a49514a4585294313d2dc65484cf05a8fa254498644599260a8a3e44c771134f45f860a56c3a8e0b512628e5b92a1f443cbf060a2e8f8c767c1fcb688b96e524255352a2ae82cc518cf25424cb7082126328d30d316e4d44a8fe358328a30fe2ca5209d95a4f89309f1464fc87a2e13e6784f96a1412fc568b310e4fc8795350c2fc9b0a889f2b523051b0a27c4d85749188a38818c4f88b5749904d2143224f8b227e9a8568852d49096e6ca4a38c2b424a44c8b22e23e1163ba6a14a959262421fd3d25216e1652dc9533c638b33a511))
(br 98
(br 139
(br 131
(k 9 24 0x2765189b1a64cd35019d214d51f1b227209d484469914d44bc710ab2e48995e0554adada272ae926b98a793a8482c4bba6a2728f8d94a402b94a518b710a14a9785191e1bc4384993a16e4d8bb851a5e5592a50434c5c8ab0ac95d1c53929eb692926608e52d5b07121c4d49891248424c4a4a31a62f86987623e146a78892721e4b950428e5fc2e51f0aeaeead94621c6907915e21c8d08f1362ac5b92a2962ac99a5e3b8578252a094a52c198a094f2b4a30a366c29e28d412b6266b68952ac129294a3336282569ab14134c571ab1a42944888f16d0712b4899292b62aca31392bd770848a394a56c8f89328c8d344244b14b44b41bca98d61462588f07715c1bc3b8b930e2a44092610e3659b0af0a32b4408a59521accd8662540eea58530532043596e15e24c630a31874848987f25e21c4708f0d221c4a89c92614697896a2654cab14b0c1a3e498578a5946969531564d852caf0af26c55857a262d83b8a783b95e9698312d5e45056f0a0a968f88f85292a9785195254c4bca9a5269a4a14129653447cab1874ec13a9d8d69983184729606907c2a44a8fe2141254b0668f842b3628e47cab19330658c770ab4eca30ab10e0870924ec1a433156518558a62c446a3e1564785b0d6b9852c19c3c86313a214ab1625188d1021bcaf0891560965781dd2f2ee234588956445c83881fca08d111a2c57335e238448af2ac1e4a90365192608d1261262f8ab47ca782ad1f4bc19c3f07713c274468a90ee3784682392b24ca78b11fc28c4990e0fe12a28292a3e2049b0851262244945d2da204af34d15)
(k 10 28 0x51cdf266554b88a69510a32969596d2ee15eaaa722e648513162234a789d8d938c25e6244bc18ca31069c897a8a6f89c94544c55a3e46c2940fc2a55d12a3492111f15e4ec3b92b1c634d2f14b2e2518722e89315e6558312f30627891256bb85289113415d6d1512ba1466caa625628c146cd95d624b885c59b25452c9395d2a2978a992f14a23d21153312b393a0a3aa6a583656d28a47c54c5728c10a4e4aeb125c4a38d328a9092f2b454c5b4ab1a612638c69a5e254b38a4a965f47d09f95a51c38d770d24bc2a2a4a56087156a496d345131452264acb68a594f27e484d95344eca291a9281b55b5212a24cd371c653ca489094915e4bd1304eca338cb399d29633ca388514925e57871a2654446a4a1468fa8215e4cca586fa7651ca094d14515a5b4c097313b23e6f88f19e31657a6e53c137484999be4ac58a922765b8574a2871a829d89da3e51ca794d11f54421d671415244a9232969291b4544942faad84da4a9796d2e653452d2b12b1263655309b242a09152aa53c5dc5189b11e5053711a44c58a520da534a092f0a995a2743649d9832aa624a3a423063497d10e3069792915b5344ecd31222eaa083face25434c558af29a8988d4948d9154c414723e6f8ac91310e9c844c892421c92f1a6244a088d22c2252b0df11f0fe574a4a722969588d25e2ace884b1dc28cd114112f2dc4888d126294588ab2562391b2625ec9194f12a4552d14d11a2dd3511f13a0ee2ea5b4bca9e3448992b26296846857446a722c51f25aa2896860cc4a3e504bc86b2a24ac98a5eb08aeaaa26e4c53509ba7209ba5e56caf5145ec26c9985aa26a2896aba17f226a2a720e2b6844c46a8a98a3e08d2bc6151f4545f4a0aaa568a79390d11524e48995e5848f12f3021154bc89a5a5b80a58928f94623cbc9291622549a88996e96851aba555730c695d15a1f4a99164bc588d146d0903b8ad0a36042ac2b4934eca797312b52491a2a22a90895a1214d4548496e5842c69785794d28d350a895f30a604c6856aba514275350a6946a4a5e1465348d145585311490518af4c4a4aa24a51b12b2524dd391c61461749086454d0fa2b690ae252c59d233162ce10e9188d93133e59c6b45295a0a7aeaad9295f41a55d0345671715d55b056a828a8a08ae8ee344692522e88aa9a5184d8b705d28c95153189505211531222bcc98a98b54aca0a5e2462964ad772824849793924d4914b23424cd94950f))
(br 145
(k 10 22 0x14325e44c9e92d04f5152264b92f04991e6985591347c2148a88f26c678af1132dd2506888d5b44941c49b850c9744c25c23ec495e53c5152f4944ad1f15e9789d2ce5655d0a2aae0ba8f995454d10a2ab24e43b8b127eb982e821c55c754bd450872ae929525685492a0972344e85c5652bc558b9162968548af0fa4cd350a922a12a0ee5a833c9d0cf1f4a949456815a9789295650c4bcb555c1264e87d2bcd12e615a9691e0428e325457a6a11a38c7725a5ba120a893516e0b916a9a93a634aea12234968b1097a864951508496a4949aa3e4a84d494aba212a284aada25e8f895a2a2c4a695223e455130a92049e92132c08515a0ee8aaae25e2ac67a4a15a968b8897abe08a274968f61263492912d33c2e8ab2bcd102754f0ee04f55d2b12b4b40ae9689311e214d106332d092542c21745685b52b26a8a8438ad4950929a5481395dc9788d2541521dc624ad4942354525631e969a222a13a4b4494ad22a1c4d10c48ad11a688a9574a0af68494926a8f93d2425182acd115a065a4a51c8aaba54a361524f42a29889ca7a1c647ca0a86688610fa11f2b44a8a911e15a97a120a893d27295a8a6591b16e0fa59433c71a829088f82a5452426591b16e948584574849390fa525512545b4a91b2484196b694929e46d290cb28646c94a7a38c28ca1a3e16a2ca9793d102624909412dd3511f2925044ac5692f10a68a2a11b16e9489fa7a16a89915042a8253d2153429a2d48483e93a29ea684ea7aa484ea6a23e3e8348a34ac55d6d14c1362bc5190a4242d53f0fa2e8134a7a9a174712ba5484d4228a916a4e84b8fa2ca28c5d0e24a88d05793a18c14a4e8630af4f45d1892ac3884291a688548d110e23454c2a5652145447146c1670ba1f4a95242a49d12a03b92626c578a32a53509793624d3f01f54d2522ee9e96d2a4a0a5623423418ca32d45c99629211a14a2acab8872553515702ba9a2365588725ea48d12a41dd290abaa232c29254a7a1964aa7e26a3444382a53524c1525789508726d7b0229522d468a7e29a344ab5940c65a84989706332c949412a418caf1833452b23c0d660c3068f8c190ab2835a820ea579a224c0ea10eb2b060661f46890908aca9521411831f41acb50934bca9534ad01dc9d13d204c5827495574a18b2ada2353529a2b4b74950f)
(k 10 22 0x24ab592708f9a249c6324e17e1394f18f4ac49cab0ab256bb85ed1f21d2512b1a2a69330851bd3b11f1911121a22e9410e6518958439165689993b49d2f4549c89796e27e16b2ad3909327a524998a4a7297897a8a22a5b82fd2f12e12e498428631b25b854d3f23e116b5851a5e55a4a8989c825c9e84994328d1f27ea39412a624a5b822d254dc4954511f4cc9a892a2a4ad090a325e1960a32ae54d2f49454d1b4ac26e49428c2352547d2f12f23cd106d5544bc46c579a21b415e9796507532ca90ee24d350a34b44bc49c95a4a2fc5c89996e1570d146d2f2824cc9685fc9b8b926620c3ba5e8f822ca3a3e9289791e2dc4accb4251515d13b4952133c1211311a25244986895e2ca90895935424a30959468a89e8930d12bc4f4a909d08b59450d3f01089a4fd5709312ab588d13d2ae146469a24284fd212dd25015c4f4d128caf022d3d28c9091524c3b85a90912b4f4b589e9a21f4856041794552b2a65249f9390a34853b09e94922c9f8aba5654d1b13d0934940d69296302128d3504ea4a908a187327a24d3708b09d1dc278468ae0ee28d434accb33d2f43c8384bd1523624a47c12527a2751f11a6895328c9f8cb12523c32c3441522c49355c1f43b8b502ea7a1f4a90549a6be8a3126274cb13d2ba8fa5e15e2a624a5499615e6893312625e196928ee67828caf10e47c49a8e958b742447d2124e04e9160f6688b14bc344930d146c4f48f15606d0fa2750911e548b729253490a2615657c9c92f0e6097a564549a94d24a3b84b0ae24aa98468c627a678358559a2579461bc5ac928a99522c455845abe23e9d85789289d09222c3695248433a5e1462a47124c08b1523194b58c205730952c49084aca90e628c9fa5e4ec4949e82993a2343e92665819624a4992a2c43894d2729a8a2937484b743c12e28c4ecb527e2c4952421db63c23e1dca34ec9f85197e1bcd108fa8255c589521b2a9828e4a90e6585891e0a3344af13606f2541dc14a699132863d857aa668868a7e15e16a928cb1252552b27a24a09b0d63793b0ae28c8fa564849f952978494951464bc226909021dc06224440965534468950a511a4ec1e9461b454c2bd2527425e4842491329431a5a688a08df27e0da27432d3d1bea98345531beaf8c88cb4ec11e4e84944d53436a5e5483d8999022a4b124c1f422a4849a8ee13aa991308149421c3e91327e5a9a21534948f8ab91f5743e81bd5304093a28c930a347c1dc714d43452109d92f1dc4e9214b49508492a0950ba224a312d25cd10f21f423c4d8772bc9f8c60ae0e2534d127e484126a9ae611e2c4a995e1464851f2a4ab0a18930ee2753510954c9994d0d948428d25282135204530914fc4d48a94d2d4b741d29)))
(br 138
(br 86
(br 139
(k 10 23 0x5cc2b287a7634449ca09454942e6b68d12ea495371374b48f89b9252a2aa89ba4a43c4f94f4ec4ed1f09b554a593313b4ac578d34bc26e4952f25a24aa6ad62a25644954115938c8fa9204288d4950f2aa5ac96857a5e5b85184689325e9b9332b225e0c651a3e156438aa89da3a908398a494647cc1a4a6f91b1d213b28c399254c45886984bd4d12a26e2f6a69232662f695843a5a6884596ebc99117946c2eaa6aaa08e926ba93333a52d6d1c61265ac504af16e65496a628484d89337e48424d33096ab24849590a0811840ea4cd4929e2b9510a7a961a2a4a5abb8ac97723411a37c2f8ae0be254b129e48492b361512ee46a764c42a22e2a5a3e2e22e52d0b74ed2f0448b55b4c78e926249452d2f2ee52458b5a09312d4bc370575dc53c979a225e9d8a7a921490dc639622125aa9a0ee344a68931525642a49d1590a35445b8632bc4b468a122b26f8b527c37ca684ad6f19f16a37caf92527ca38b15245b46fa42292c793109f09f37c6394b4ec5243449f09306e58858a764944693147c23c5ac3c88f0ee468c713a2c44fa5a11a4c492892a964b49095e25a2a2424aca964ec4ec69a6297b121a224a18e6894a564494b9063aa261c908a916ed29310a5524276988ada3e4bc6742e54952c5752d62425aad893098b268f97357c162a493b17247cb9a662f252453d63044a6653d7f049ac6928a7a3669a82838298b10c489daaa235670b1534a333a14612a58b2261411a9d9335e41a6aaa5e0b115ec1a921a624c34c498498a921d672920c209315c3f84591a27c591671a6a488795251866d2f0bba1eb3923255250aaa5e25e9d9470fe24ead96d09327d2104aa4a2829794938c4cc12a4846328c46856d554bc28a4ec4389560c5ed2f494146a28ada42234a9052aaa574469ad54410a6988d2a24bc0dcb92c4514a39331212c426c9f1496542c49291a24a485ad2d6256cfada8f84940dd2b2762aca32662be34c84a5e0fe4f89790e1460a41b8d32c41849996d4845aa0e2da2c4255271332344ad2d3a511)
(k 10 31 0x18e4ac9286116a27c548aba263449085b2ad4f0ba4587189e4ac588930df224898b52f61264fa3e1dc578cb4bcca9092ca2be2264943b96515e32c549212ba9789f2122d54d038c9b90e60c13747ce32ae2bc4987b57d2f055d2b099a3e4394d4bc31a1215b47c47c848c70ee214ab96724246d432ac37c3452f44c98a3a25a424b7036a544c8a3a1dc871965a4ac8af10927c49a564dc929310cb48447c6592d4bcb294d12b23a8997151c23eaf92105ca3e49449a5e4dc24c8ea262dca388fa124c48da8208113a928a92661dc4a89f052a4a5996725e184458b523a0df24a8f871ace5c4d105451d37c588611261ec5a4a891d29a5c44992f344474b52b29582e5251d2909312369d8ac9272664dc9594d0d11be1d252d1f26e9d91b14144c5b89f16251d49055871a5e688cb29a24c5b80a34c44291f50c8b0ab3452129e2d4a492b24a8788989baf618e286928930854bcd10d14ac3b84b92a2d49084d93e2bc2dca90c20b512624aa095225413d47c752562922745b5654948e84d8ab4bc719a22929082944d89713a6899523a53c18cb52b25046143c15f2a497a560a34ac3b9512b250454855a3a5fc4959529a1489691f2ae1fc718b131c5e42bcc72e44f82e2958b118caf8751844acb505453747ca394b2661dc4294505589d47c428af05455d1d463c4ea4a3d80ea5751f286979133025ccb38aec492d09795749496a9a15723e2752f1ac4f8e311f22625a9595f26e10e15e3a8519522ac4d8d6ae2534698b3a5a979261674dc24d1f1c68e9a284a4616a16a63a0e14a14ab393d1625143021d42cc7f12f34c4946309507e58a3e11f49533058a462fc5a869a66a484cc6112a2c4978a1a12838928ae891a8a9e8bf5c42a25fa4e12a2fc4484f96221c9eace6384f523027d1f21ebb9650aa5054910f59c8395227627c5b97715515b28250d2529e1495055f26624a08b2ee3daba4cc5b49f2829da3e2826445c812e92a8657d550b1a8a87a5e01691624c589410c224a3aa3e4cc8ea7a28e57d072469089d93d266286af89ead61164f449d254bc9184f92317e849c62ca23411649c57484589d214727c4385dc4f9721894ec47c9f574938a48574748f65c89313b5b55f0bb83daaa0da5dc234416055d0c09a65b4b993ea384689f0bf51d3315d1362aa5ca5e4582aa4991614722c8704127c3082a45348c60d2f49418459c51d2117e43d250e957c9782346111218e298bb8ae4cc22c9f25e2c55d0e912a15c978c71660fe4f8e31624cd4f14948ca508f8645472ce53490ada27c979164f51d11d06309e9c62c445899ace4f943071ada91abe15f246319555c4306126af8bf29e50c998c6168495231d42e41e44f4931d52f0518474458b2554a88790291c56d1261ac3a8b115f14c4f85fa4aa38b38b148c4f52f21d0906d0c665423410e8e8b950ca49272244d8a921227cb54ad11))
(br 90
(k 9 21 0x31c8d25616626a558b71164bc4449a9d248d3d10223a98857cc72e443c3224d8a3266958b318e41c5ba7a514234b94447492a0cb13d5e4b48a304318e2e45791b1169585788d16e83a2227a599315740b35746d09b18e2dc918b34f445836a52a484ad1d25e59ca590f2262542688e8da4f4949a225247425e6fa3e25e9b86d11a1369884692a0daa58369494444448f9d225e87a2e04123a244b39a24f44bcb908b9251dc4588905d2549b08f936a1843d1749c2bc6594727627c2e94d24e9483d88f8a50d2958650b22245591748c22e5c91a09d8ba4a8731125b822e534a312a68a6a3a49d111010ea198e8885916e2ba918814940771c4188c71029286d0b95242e45945c9a845c9d911534849520874942a4c713a11f276445252b20baa58ae90e274c2a2e4d4650832661cc94894a1e42421c4249b91f4bd2312f44cd10651253444688898e9e80ee8b88398e204549551c4ce88b8ca1b4688175172749ea620c713d5251124652c5c8a322e44c4087104d4c4688639172148909706d2261749e916274e91d411e7492713d4d45b8748ca1d29589b15227c23a88909226145445492da3a42a4c726a1364e88d051c9da562dca8a222224f84d511524174a910931c4445593b0a29784acc8a228ea7a4a96209892a1949e8b93125353506d23a145524b3a7a27a5ca222924f89182554928c4f4548a19514942a2518a1a7a8e93524e14aa6a22027d3d18c952e414697a629582552511f29a889370734c42e54f45c4942148e83113a134950ee6886891b15723c1acb913132c888468a692f2a2234a9494494b7424cf)
(br 78
(k 9 24 0x2ac908b70810c08698eea089f45c5053b25610a9aa0e4f4898aba46a48a497e1572dc2dd1714b2bcaa82525489499625e67854a7692857a2e21c45ca311695841ca929433c4953b2aa4a45788523a5f86d051907494978b719644caaa422c49a8ca12b424478cb236123494a393b23a4a4ae93524245c4596e23a4bc424b72469e8b116d24231203796e2c51724a2e80ba0fa2e21cabaea59445d355248488527a8384f9170928449492664ecb745c5f8bb92f2a442a0e20e89897a42aa92a29a48c47c9195d2122552f1091d4908928df4ec48d350a322c8384f84f84aa0e20e4994619c41c8f04b5252768386d11638c429372dc34c1fc9f2bc41c1e54d25e84a2e2ea12a4299e5c808909b2dca3089484ac85b92a8b8bf0952a495823442a2e505351892e5070b726a2fc5c88b95259c9589aa124852f22633c8ea622424c45c92b0a49728b8a904c51d246a189895d4bcab90722e4a80a332ccf4bca4830a461892eea486545d2543c4a423c4bd572e647c8b9074244bd1b23a2468791307b23633c8e94d2521fc810ea34ca393b4ac24684a2e1bc19e5189287f1ec3782b91e87826d2324220c930a944c4949f09f03f94605d20d831a68b96b11724c4bc7b0a34ed072bc1fc9285d28634c4a422e92907116879520f68d91329428c14a5191b23e69828ca688341d3515226c47cdf2ac28c918919a62bc4f85728e1bc0fe4f85192650427caf0d61463c847135484a592f0aa49c41cd345c46ccf2e41d48e8870df2ac4f93b09f4a48397e6882ee15e978ad91a2665c85796215e5ba2e0af45d6741c2052511606f41c9088b4ace9)
(br 74
(k 10 23 0x95a7a25e0d22e8930a320e4448d2a42952d04b93d38cab12b2e42344f4a92dc4f849849a222767196625e0a94f45ba22908444931522ac8998e05491a2cc5588541c2346d08d1725889f046858a5a215072dc23457458a5a47c5c9790ab4c52f08d46c31c4b4ab16221458c46952152368969721521b451a92888a4a1e1252dc2345b892a5a38c494e90e947c5c854a928885185b9352ac27cb307f2c44bc5987f1626988f8670b716c27c311261dc2a4588895c48d12d0e962c3d09104d16e3f8d3152222588ba8382351143c4545c2224bd2d0851674b49589191706d4441c6368529aada095aba888ea0b745c8d16d1144ac4b4998bf96e24c4288fada4dd1714325a5144aca1a5288aaa0549112346592d1669596b17e2ac5b85ca5e0752ac2352931d2512911f0b74a48d0ba11a96a6201d458a862cd3526659c8d8498af8974bc3d82293e9584383395663a225653d42423e5740932a458a2232c21d2f246959174248990f2628e88382c49710723612695a7a256bc85b8b2ada2c6ae8912d2a4a221227489798e20e6982350725e12e25696890a3e9aa86aa97925a41c1b5495744ac8391a0b319c5b92d0f24848da7a20e20ea4867a565489591f38d112621562cce953c4a5130e30f64a44c4b743c4bc41d3b0ab0ab4b45448d0972cc31cbf03d2dc4b48505511a54a2202eab68cf32c8d4aca4a529288d8d34744b41b44948d0b74b47191f1d2888968a4a6a26c1fcb72a20ba2dc6d15d2a41b45b89a24a2a45891a8382e8851070e61fd2d27669888a1e475170214a3aaa838cb25e12f28e46d3d0870a94bc4fa560e241cc714745d110750c62ac445172e451c4f8aea5e4a45ba4a22e4ad314246f12f1d253c9289294742494894aba097a4a96a2e1434742ea5b82a5311666592b23eae8b902eaba9e89e9294950f0a912632c4ec969132dc5c91b1d24689582569e8aebb89e8f608727a4b45c8b75752f2ca10e2e43d8b72340a308f45d5d2a45583f83fa2e5985f8ab31c4bc53d174b44ac9699e1474ac2a52f4f417467893485250b70a90a94f4574ab1665945d52433c4d4ab22e31c25d2b16623496859a7a2dc6d02a555212958a50932cc5b8ab1332129a9214744749688d24a19e9e86b0cf4ac1125592e7185c8b3156174bb89aaca234e94448b06792528c2ca4754343c2ac8b957424638929092a40e251815b2624f49294655926848c713613d24c3a95225a42a5e1891b425214a9797d2ca6044a5712a24c449956968ae9528384ed0721223c9287519e5f82ad2d46cd1)
(k 10 28 0x3a408541cd108fada1662ca1eca092f345071342ac598948838ba1b49699d02397b4bc4f9235e44bd67094a0ea791d10750c8f84bc6d2824750f236688e209a849a2e6889f0519a22cc4f9111fc58a0e38c8f9060534419a24b52902bd4d34496a2e8388ba220ee2691d55447425e68a9a22c468df2824b4aaa26322146979792aa2149694d4dc11645c276a69a233c718ba1a21e8252839a2104598b2aaa27c6d08ba9a17745ca319e48c7490f222268b10af9352a283a5aa494a164294ce842aaa0b62bd6d1165545d09f08705d28c5faba3888f9c612643d370719071748322612b624888b6a765948999d2154906a16e445850a55f42da52815e9d88d95614a8b8791742ad235245b89a1172be4ac639350ba2760e29491308ba920f6b689a6895141c88a5a0a343d1d11a166748246578bf10f474d116e2c4468ca1260d125a38c89956194344af294c28e911a2c45b8ea2224a4958c71a22ac6d22403490a8b91225c6389f1560b293567408b28c978b1575112fa2146d1790bf4445748f913236564a4888a2eaa9354b409a36b6a22222e2cc4d19e48c45d2b2aa44d4d00fca31b42223692126aa684d11224c65042a0e46c28d4d22648c879a208b1d45889310a25ce9044c8b1948d09695128a49d172564dca388d2ae53437d3b14d4d487943022d2b27c7190710723e498ab0b120e13e9084face38c9392d0d34ad170ab50d1119e12b4452308b3a56d294b902bd17234558bf04f9170ab17e2cc4d1162222222986f0572824bc2bc5d27609f0a31fc5d444711165485987a5c415e525173454d1230d14a4a3868a0e45c2cc578459521526989144414604328c69a220a91171dc4fa2238d2f2fa0ee1a697a52252a58ba252444bf1c443c2bd170a94445dc838838ba0ba888b313e3888b1a2a6aba0ba41c5445c4a334408ab3a220ae9c63897e44d2d0479525c4718cf1361791c624c652cc8d14d0a395e45c8faba1ec2bd212260ea558bf3a4a505244285a534228839a21a40e84b5491a20d2ae87a5286509794a3a4a591a4843c8912e52502248b1564cd1113e9e931)))))
(br 90
(k 10 28 0x3b9550b211145c3d9655251f1024494d28200ee51a9231c892228ba521d4033cc1272958a4a3e5350f4a4b092f17223e0a329a4e9a22c44a8d91128b88f822c548a492a6796d09a06893a5f4cf2da12aae84689ab28a4ade07722455c9d4a44a54d11f1b42dcd943c25e8794723e585174c406592910a6789493a1b53123e25268a1e51c998b146c4a42a52f1314aca195505195e688952662c509133026aea13e32c9d23e0e2aa87d0af2c4254579a294899ace52c5c92f41c1f42e43224acb12a62cc4ad432522e4c6858ace3eaaa2b68387511a1292540831b4519728f98515541c4691201a44ad331333062cc4ba3e1ac388512557d1124a42258d1f451a925346ca2209d91f4a4c6888ade594ad95107d51c99a0e74a6a1110c61643b9532824cc4e9272241829484cc1b51f0c647dbd0d23041046d0ab0f632c470cb41c1a49b16e5882091a23e5c92a8886126213b08527c97a5608f2122bc97a562225488313e4cc9399e19f28e8892b23649d0705885890650433d3309550c2a4cb172888b347c7d042a3647cd10c70cf2a4688ea07d12e11628cab20e234a3a222dc31cdca5e49c13612a55859a7622d1116e4dc838d146c1464ad1133c20e60a624483044494d1a29493a0634c44484aada524a68b9161345231113a5352269e8988aa84f53b4ac9189e8ad31ca590f0954c4544879a2246444a393b2629fa3e252898b70554d11068fa2e27a22e8f90909a847a7a879672ba54c9f83b9a24a89f0b08c11322b50909b48c3453b2360c4425170d29584f90f44c9d0ab0b2851a7a16e3b95d14347c9504fd434f48b4d412f1a4579466889f8af54c4bc5486580c603a38aa249ca32464cc954ac27a95a7e8886889a8d14ad090519a24cc41a2e6788b94315d045aba27c4e8a595a43821cad1965484d9469882b4a3246958aa85ba62899b20da2c24249b9522046390f2260c6554558b724628626a9e8a903193e12e9d93324627a67a5616e50d7913d14326648d2b31d1111f5b432d3711f43c0a94453d2565b432d6144c950b20aa860a56888c72548d9132da4dc4091245cb14742a697848c23a9e8c60c63b89789a082b5a6a11a2464ac774a44f46918347c950b18b72a24bca189aa4621c954fc1043e88d0a34ac8f86911640812a659532924586b10e1960c625e2a8ee5b92b04a99646c8f92e12a544a32a412f2344587325c9495d1564742bca488528cd10af12a4bc51a2e2861c450c9989a861256cb84bd33246b0a3a1345c822c2e8870d65488f92708748c9f08345c11d2a5510e249c4ac252fa2a29492a3e891a9a12a2a24ad1d22e134a31332862ee878bb94727e959512462dca28a88a893f6a41a4651435145851d2a45ca7a88828c18c9e8714ac26a6a22211e65847a7a2a64ac475231dc1969794b0ab2144f48f11121c7d05199624647aca2668f95217215e9591a1462344f4b690a47cd114d2dd090948ee1290bc27c2ae4aa6a3b89a8cb2044ac8b12334426d1f4240ab424d12bc44c4099d11627c4a8cf45c9d94908f13d11f48cd10ab2dc458658a30cb2dccf08b4ac16d1dcd108f16e0f665a6a1365788d4a40912dd4924e2345246945d0f274106a58b184a94634446a520a34a4578cb0a6a9847c9aa2e9791313b4cd07026d232542ce6599e12a8b89f1232dc1529188ea764a48b8cf13a0f66594303993226cb7054a2e4a4a189b13e59a9609527c8f88e99e5184fc8b9332dd1336525)
(br 142
(br 86
(k 9 28 0x4f93d57c90a262acb58b72761569795d2a63442a52324e45c066958d113b4949d23610ea185b8cb4dc57c928b727e48c8d9172864f49b8fe9989b8d109b15726e99899a8e4bd2b15613e12a3449348c2f29695125e8ba120930954ac639434cc8b9372241969980fe0fea188d21c1964f8a1b22afa562ac979230b6a5a63a120590da30a2602a88527c60921102958a5226274638fa2e68b9624c4126344494b71564ec589451129e92122e87845ca30a3152a58bf1514ec12692a5e2ac0cb1fc9789793d266498a54ad1116219f2fc9e9661164bc9f8ab1624a84bd5514a2549f93e09293d1fd111334fc358d316648c5891731c4f4b089faaa27ec28ad88893e08b1fc49996222918adaae28aa184aa5e9584acb6af21262d64faaa2acb1069b0a5145895545c24618c5fa7e2ad254242be4bc4e8254aa9253428496560c52aba0874253f12521221297a2e09342452965155275590ab4f4d1044a6e4cca589ba5e31c24a91a222acaf8b144c2a44989f9434ed0f47c17e99832c9f05f24c91a562beb5850d55246bc917036a7232d1f05ac5ad0f2144d91f16b5548b17b1231949915345d310322a8b3224e4d9432464ec59c184792dc5935a2da0b218c38887acea893b28621e5baba2a62dc2dc452fc52c5b93b24624c5d4b38b5a1e22c59c5b9434fc8f90e16e8b8459465484985ba1e47c8ba26929b227e4ac1162556b276276aea3e4dc91897a4a3444b451c5554315f13655a3e256998a3a7e4dca984a98524a91a120ab13e9988f9a2495131131b25b82dc4e92f1169296d26e4f46887d49c28cc289cb4a4ac4e57516e262a68a6aaa26e2aa8f98224e3652545ce3)
(k 10 31 0x1612824a4651370cb0593049a96129a8489ba365d41294ac4f8b709b13e2a45bb8a5545544f85490e2dd6115684832c9b90f21c948ab25a4ed1b0c145c950d344c4480992dc578ab5d4892c25348b92f18246c1824849513212a8b957282879554c433c4c93b2dd3f2ae51c9b92323e46c958a5a2e4bc16e8b89f9164bc8fa1e4f42fc9d8ab99e5344c9232361263648f8428bf33c47d3543c29687a2e27e9e9520af1dc9191b10623c5f90f28c45c9f04fccb1232dc5191717e878aba521528f93b25443c57854a2e2fc3d88712e27c51845c2fcd91946588f2dc0b72649488712a32a8634d130a906f55c9d98213527a4a437a1e22c9d9172ac3229a89190f4fc2682fd2b12a43c26c27cb08549614f4952149aaae2465784a867a561c62bd2324c2869489926a33c438a31822dccb027a52d3f594a910a15648c1269aa1e4ac9509fa5233d8f1642645f85592a152bd95d1464bd1f424042a5e439362bc67848ca927e8f83997e45c3d893087a6a1dc2148f853485424a91262bc8b95623e24646c699272264ad5727c21c899961529d8544a91966c8fa9293a02bd0927a43c898a304f4a91364e96e15e43d171c6928ca31c608878af1162a4898c14c4588b30af1f44a91a1263881f45fa3e27c0fe26d0f2aa24c8b857a260f6848959792822461cd0f12544c10e92a12154a927443c6d042433d252265786788711a8793a514368a928c2a49507710645c3e89521238cab166689110aea2211e11e5787f14152c4448f90f11133d6110e0f638c8797e0d495e1487920c27c6792917e31d9109195233c8b9361c6364b302fd1118e2cc7191b1111848b8a9a1eb09290612522bc4e90f64458454a263647d0b282247c09a123584cf382a891f3228892922e38c9549444c4c86782fc31d1f1c6635111b2328ab11f1b24a4269132a424c184e325233c26cd91f5255e42c44a41bd1111321e1568883917e2a4ab8fa22e444cf11f2746ca4a0d922e9284a4a943c8885498e2c4598ca208ae888823e13e1f4cf04446a2245d5109522e18459a1e21e1c811f544a94448b89a1131841851138c4ac8ba52928e222255c8900eeb2a4a19e15626a494cf28c4d5232f64fd1f12523e24a51a5203b99e92a5e38d0f12623c4951b2561534a513344a5))
(br 146
(k 10 30 0x6118c55846a2e226235110ea22e4e889a920cab284bd175741d4a78bf08f45ca184fa5e25e9194b4b42ca918a301f5230ba54a9a24e8b83eada165091b1a594752a41d450d6525450c3a47d22c4f83f92a22c4397517e3a42a447574a29410bf27cc696d54413e3e8c2888b28b2ade55c9aafa15e10ab291a17e4bc4f9214b41561524d8c14bc3e855a4628c9d33c8d90729419b2941a4274a524c4f941041ca513e4e8b31d23e815b2948341c698b31074ecb58e91fc5dc52a268b90f0a926a91909222090a222425dc5044f86b24d1709f174b282e50726a25c9d21e52888a46b683f92a0b31a648c504bc92313e5ecb598952c4a8e92268ba5a22224e899c62226782a2888611f4a1a5e134b28e30cf17445c7f07f22e38cbc89313e4d4b295128c9689d08893545c4bd472765ad0703e99e2ccb18438fe5f896a4652c28c2fc90a222cd0f1d246ca5212ae8498598c71a24d4888282c58a341cb886322215b27e8894744c6890f26a4988b9c65285791117231c8393521238c4ca5e15e3a84f8c115e28c6593a1366784a9d246a3e08ba3e4e85194b23443c1464bd0f0f22542cc2cc952348f92646c4e843c32846a222224a92627517111023457a8e43c9323eb69491a650d131170c588b946468a8a5e1514bd4d166498c892f2742ccbf0a393924cb894d038aa2549491a689a0e087a5e0eea58bf27647c9d10f44c5445445493a49847ca30ce1ec3891a688498b33a444c48c4fa222223f88992e46c3045f81c55144c5252f41c116499130a927497a1e3e8b682fc9f25e5942ea221824e85791a14d54c5f91123e59428c8d16345c4fa6a50c8d99e529094a42ca0fe0ea548d304d55d242c697913e2465a55118d1847d0e925e468a48478cf13e908e95342da6392125696891a528885493a46c51c4f8df13a4b49f91f25e8988f8bea26254a588f2467194a4253307d13f27489a7a09f093a2e598fa5744e8a30b31943d9b229a27e08714512e4852f2a4938410c144c2a49512722c27cb312127e27a958d31fd111571a24e91b4cca08a990725e5949591b4ec8b89f84f92f24c6384e49312f52d17236068a46b8a2659412654a1e126be8519171fc345410a34ec092184a30b616d152a589524ca88518ea2743185b54b66c558c596334c24d2f41c18c4384393e4844c89087b4ec484a304da428b8698ab13b4f4bb84ed2160cb5856d472769f9230410a0a423589545c484c190e498a085249fa863d97e24624627d1724e48455a262f629254869a2e48d2f4451f04a899136ba8a68658a093628d5152c26c5194f59c25c4d89f146548c48a68fe50421c5049f26e22c519312a517022ca927d6d0a349ca184dc4854545c9f82a91765448d3111759c898bf2dc48c4844f96e26ea981cab630e939332865943da7610e27e4982fc9d8aa54c2fd452dc4ed6b10f45c30e9087f1362a4459632a228c9f16748d1136427c2da9093325e07925c5f86313b2ad274442ac9b2460a65b84bd2716e2924ec55846ac64ac5b146242274268952eac38c39b22764fc968d94dc91a2e27a12627c919524bc9386c96e11a48c2756d16eb8893a2e24e55a2609083da7a23e5fa762ac4f496a5e2da5ba2248c98a861531234b4873061d448ca994744c5b44f46305d2f627ca914b48d1f11f11348cab0b75350938cad)
(k 9 26 0x6386395621c3a8931528f86884d49f2e41bc558579a214a4e8c70224bb9162b88d0de2ac639722a51f02e4bb9468f89b16e3f8448ea14a5043687d13315e688b713a49a2e3a410a90828c57852d3914697a2e1d43f8a291a5951f13a2262c20b393e5543a8c712a4ed2b133484b10b94bc4bc9f8892a254caaa260fa74a2227409524c5188541c030a92a384d41c2f95b2cc4e5371d21668983988f13e21c3f88531c4ac898699135b4b092f1d2256ad921444214a688393e4242e84288a1d24a83b8ea09d1be22c7315127c44495869a0e5284289522431241c9f112212a9aaa4985851325e56cd28e90558d35fc6153f11e2a297842aaa839370b90b7555092c40b15849b95544c9896d2922226992b5153345c175424b11a2524445172ca46c4451348c085505131390770aa296b681141bb2a242988bb9952daaa92a838b697930a584aaa122aa4bc4f8d330a899410b112f1fc698be1244bdbf2621a684b0a242458bc93123441c7512f5544251321428c6145dd51159344a489c89f4bc2e4a49622b2aa88914912a3a83aa428389591644ca5084a5e2c490897a26a2a2e27e1169091b59414524c978c72b22544e87f424262848ea5945295148d1f13912f0c5a5ecc8a792b5344ad592822b2b689caea8b8b708d55c0ea9195550c2f245c5556d59c97a222229085d51749ce34b4ad1b233c22e09b91f224478710ee5786120e31ca50da2225f87f1172745b8a9524329350ea23529012a13e2ccb10ea212639454446884252b38d2d26e4c4444718a2962909270554b14444cd4528e48c4a86544cad09d92f22c568d11524b48390912a48d1f12b20e94888a6a33c47c8493a2262549192926a42483a3643d3d)))))))
(br 103
(br 134
(br 136
(br 102
(k 10 24 0x5887d2f216c5285887d14a5d86092a21c53c254a52fc16cb90971a4bb8870990f65dc7509923cb507b514169250b911e2284c87b1565d83a92616a4a84a89928c10e348590951c62563b932132254750f28e82eca49390d23b8952941230bcb50a608a3286d0f22944c94e3889184acbf28c5884ac992e41725dd2b0a3474528349564847112b55c4e44c8459728fabe09291f2d42828f972388a0ac62c46092d0b91822d42d51f06755c28ea09335cc53cbf4ac53c0b63fae62ad171390992e4518a72c28d85244c8e238c9e8771261320fa2823a88508a15c8b0991641ec6d2e42d44717e3044f8b10e40a61dc718e227c538c11622fc870364b292a27c608a70b21b21342c97e09a3e93215620c928b514a3045d9023a454429cd91c416327c2d83d94e0e4b28711445a8851321346c8b189916327c1d84f0b20fec78a88da0f62ac7708b1c4752e45512d28e236bb84fb1665cb791d2be162172af8a396a958a0a4a59c46d3f0e90a34e49fa9e13e28c7485a8e22045d85a97e1d252a3e0b261c9c8498de8b8c69a84ad1d0ae026a364092b11612120c4ac3d845a36268e5a4a4c97e266558a713f0f20d41d453a361329594508f294b10a314a4941b45889526428ca71560e2a089f48c5ac56c16d3514a588a70aa28c16c6524a2144aa2e13526410539052ac64d42c4490a516c928a8a2e21d4908b146194a487910a0e42e88113e16c16cbf1232ec588b232a0f2264525412722c4a52fa25a4cc9f95f5944e4a8a2e2a292af26093617d2d49691d2ca6942d525182194134a504589910a5c8c10bf28c5283d94e1464ccb523a12e38cb10bf14e2c49b0918c629c6089b0b528c71b1e1783f88305893e2541322c84a9825184294e0ca52858872bc83196a0c1254538b51540d29183a8ba8b554492af25c84c8b90e30992e4a7099294304a30a31b25a86089f1fc1fc5c96214a2c45c8b50b5364636944504b96227c538bf0632361ecb50850f20f65a8aa1fc4d8a516c4fc4585ca6629c4fcb14840da5c81d589204498559161643125c94e151474c492a2944d8e29389a8229621a41c4791330b9162229792641f42504f8470831b423c63146588710b12642e44c9762fc750bf1770751329a8792e45506304191e1fc5193e1b4650228a71e41541a9322e4c10831771344cc711165282ac1dc9714629c710a709a5883887b3120e28e8348fa18c6c9160fa1a45247527c11e2464c88a0ea2d9a50991c4b908f2ee20c236388ee27c5888b294b54644941bc57c4da7e2fc559734cc24d19242266a394f092a6620418d4f0b12c22042e468d1d5453f0110ea4a8d913f1623645c85c8a62045149093212a968ab8de29e4fd2504d5056513f14f16253a7a16114e32849a7a53c5ca8e9184f4ab98314e519330538e6bb8ab9335bc5ed470abb469182545c8731572acada660735cc990b548c04616a39a4656ca703896a31a7e8d81ac2994e28c31858af212a5a89da4a2921a48b0319463d89292611614a2e422c995945949318226c58a6616a2ce4a95b09fa4663ca395b29c51d25099ace56cb98a322d1d49c0388d255a820d23782044ab4a4644da460d25945b0952ca2041d4b514626d890268b50f21b4990452543308106d0f24d96228e4ec7b45cb7)
(br 90
(k 10 21 0x1525441cd1f13b46458d1b1192a22bd231232dc10222c9594e2ee54829d3f23c2a49f091a3236430a5cd1f2c246432d2b123364711231412a44d56415292802e548b75841529993d6346242d07d16e42a4618948c48c1c53f2be8e97746455d2b26ab390e49c4e4ba85d4712663baa21544192b12725620cb39122a4991670572ce20c9916ebb80e64ca3aac84c8d916e5647b08ba6a49c2a24caea4f89a859c555443e9792b21126c90205702b87b5dc63144228b72461528ea7a0f62a44c823aba8fa3881ec53a4e4481c4b1afa4755909a3643093d09e8d60c6135332dc692545648e82244aa3a12a3d8d918c18c40a320850d29394927acd83e88127c225411321120fa2951723e051d5d0c49ca3a15c6584089a912a0aa2364584218539163484181f51f1a4428d927c36422d1d2a20943999b15127c1a46749c2c29d89da3e4ac9c827d1f2ce45d35464710428e20e22760e2246b395917c9eaa28e89585e2c222d4d13b58c5643a8892ae59ca493d504282a8895a6a51493817d234743304aaa20e28e8a8a4e2b8a08538ea2ea4747d0870ea2053d1512541d44d02fa3a44a360430d23e87527ca9046ca791724e24ebcab60d24649e93528aa491229c2241a49548c53c2253b1ecb728c4ac318ba92b08f4fca395205f2a55104586327653d3307b57c4cd5111d28d1f0a089993e28c8e9528d85187b23e1544705ac8347c265331334ac28d1b4641128d93512a4749296e0f605458929a2e46911e1024b88a2645282296127da504f89520d1d09523a114a685849949427d4907b2e5790810f62941949f16d272fc5446093f0812242243688a08a32c950a516c4f84489510632c14a2087d5244e49992308913e2557911b1462ae28d4f09e27eb08c197e1ed4949c6c8c626413f089076112418c6a497f13329c2f865ca7087524392044c80723d8a31f44c87505618c9f0a332c292518c11121821eca713232c6d0a30c625c4789913519027a5f9331cd1b0a71ac4c84485d8fa14a0e617c7d13417c650bea36ad91e0938fa1bc8f08f1cccb05588f24629c4ba3651823a2486d224328cb27e0d22189f0bf8fa1ac398a516313f32c6523c4a899544a913f06d0872a45cc5791b2b6519170f6448448349463585190a1521a88b8a51044c8cb08910e1232249990218c658ca2fc264448a50c647810e198430af19631a461ec952dcb1)
(k 10 25 0x2e89a91709b07d1bca90ce0fa5d8972b20b4208b18e32462bc29c9701bd630e6514a94d42f24e2dc3f81947f10a1a4938bf13325c4505d8a92643084ca8a24e8e827e398972a4a7484b10b184516e11c4f8b14d415e9a82292e1f42ac8b18c09a4c84b93e2c411445c8b2dda505788abc825c4549c06f2a227ab28750bc4483358ca90fe1232dc4aca924e1141d44ac6924e45893a4a909720bf10a5885892e1d22ec9b13e4944aca716e22c8713d1161bc9591b0c66040c69e8fa2e42669a8aa22e4ad670328c25b4338852c415c589520bb1622a52313f25699823c5f95227c3daae13d4cd350b12dc1cc4ac39a7e27a318a8a468d85387b13e1365f8bb1628f90e49c23a27c58a461bc4949597e38c32a9c9250be99526c7d3024f4208b913924e32a9e8aa1835f49e975545790511465cc4f5750de066b385d162b185386f1164382e4470b11bc3288d90e0aa26d730872fd350719332644386f12605115724c8716228d1d2a41dc4588122e0ae4c91d16221cb70bc5941f5510c212b48cb98d1833246938f20c64d45b87a22458857cb70fe312a28ca08b95e2465baea2e4538de1271fc46cb70c65f85245902ab4a449631390f20aa44af20ba5c88e2298224e5443c87f08f2d621c9995232c9284c97622c1e4a314e15222cb936436471054a4208a13e11654a4224249a6611b12a27c214792a56305520c0f2254ab14124c4844a96e27d2304992b4847f053d2126a4643caca544971212ec11216d13e329631021344d9060d20fc56c7f45c9592359c1e59109a0d2194a91f4a30791842d84649a8891f41065189545caf0de29c9984fc1f5490de0b68d8952a48f0610de4cc971170971345393312720c5c90a1461b44b8950de5d96212a20c5d88d92725627cb91465f8c992509693627c19a6609a0de5493908f4645ac55d332565f8790549192765885890628c6504ac8ba7658858a3a124458fac88a48955444ac8d91f11d149504bc84d8a4a824d56528c4644ccb189984291e26a92136518478ca146ad825691886538a881e5511f42493b20c1529192a58b062e41515342c52720cb1893a662ba95887051a4eaf84d92b10e2d81358d07d0951845184d31a4d8851651521e4da87d2c523051a562664197eb39822ba2a42fc418532c44c85494f1469285894e0c64582a5332dc2c4af3a4a5)))
(br 142
(br 102
(k 9 25 0x14a4d94524a11b1264daa21dc9910a1144e95f0d2174a38710584991d24d82649b272a894a15f2949f083136518294b28a326c6330451c0de8f9365f8a89561365888f88d87b2564947711e23e5196a08509f504c127622c95822427499162aba662d4518aca2e0b52245884d9321469d93946c13623c8f899a564ca4a1326c8529d29a89989c982071264b522e10a2746091f12627c5a8711b2928608ab9262568f8d929c12a5a8792ac3049b9620a996a3045890a16c91a369385184fc49a6a2ae528ab8ee14a9c8ab9174ecc11560da68c9b97614a5aa3206549c2550f28245c2185195314c07114d531dc14d3307492a9182258909914e1e4555992828d891933494165691235649c90a1171dc29cb285d1b4318538e92543a9260ee18c4e52509388529c295252b24a88da820772245286d0ea5a8928ba2360ee2ad3327628c2153713b49c2244e95148c0ee388e910a0ce4a88924c9955c2ec3d8a316a22cd90a707356c3186b14a2744789b2c4b7)
(br 90
(k 10 19 0x2b216eab83d91a47c4782746932c32c5d49ba7a224a915111a4dcbc8614942bcc101cd1b2243088d8bc99623628ea98e606911a6591948c418d91a223260a7a0cb2a43a88327236438ab2358b989fa462ec2ac3991220c225330af4dc062388c2196ac9321821d41c4991234949d8d929a5656723c9c87b08f46c26a608971529e8608449321160eaac8e218c5444490f2361044693d2a4b703291612e36447c584958da4cab21043e84e8711dc1f53d0c665823c5b91a32c8f8184184cb276a891f071564449322149521c20c3b8b72725648f94a0af13a46865aae2dc196b39752724c84249d4942dc578ea07132c2dc6591b2a40acaf1b212a2c2aa932d8872c9d85647ca508915e2142125b919272348464711d46c81c44a8cb106aa9321a223c4194a11246c9c94d1a29e88a11a0d21526591b48c0189392312c8c8aa86308d2545d96e0854f451c224b755c928ea28e16e16e344c7896349190eac88234af08d2144e4cb1b29a88c84b11248c554b726428e288851b22744484f9251d43446cae22dcaa97312c8d83702a23432d230632dc2ae9194d24ac088d9a2348aa8b70b24d48c89f15232c41932ba843c55d1b12ca988d04389646d4713d1a21a5390af10a1d46c82a10a4f44e8af23e3644c93748c364b75645f1671252ae958ba8a3aae64573034909544308b4ab65e452ac22362722544195f5cc548cb24a55c00b1a5512f223e2bc60912b0b0625618432c751b2ac85791f1b26886c8891a203490e469416944aa7abe9460993044645bafe09a9b24c95121208b2a4288ea1f46089c9a29284c84c90617c6cada0751324291f4dc1dc950a991b2dc2944e95949c17d5f046d3b17d511270a32a49510626e8c8d25f82f89f15229c4185494607617c418c613346c95093a3612a4683913209aac2504852a2564a92320652a4208590872fc2548f14a10a0bc438af224b755c2bc10a3689d85b212548be0834ec578d96c54d04109192a5b8958a318c2dc254a706328d270a710e23c4e89946429c1cc8f02f88493f23c6521427e51d4d12a4dc7d2a4cb04f88508d08e8f816c894246d1962bc22495304b1)
(k 10 22 0xa528c28cb0853a4e2549c854a6611e1465389548c578579332768b96e14148c25413a2f88b8b70c64ac448bf1344a83994e0ea55891a765490a11714e4689d0da5182552313227c298a32bd1b0a50bb2551f0a69362ec2a20c4992542c81947f14e0ba4d8ae93f14e24299817aa2274952a40292c2538530fa11e4e85ba125490a09b8a62148d1091324e95e11b2a4278548ca5185048d18c4249c841a320fa548631464f99606a4dc60c4f912184b284d24c604af196228658a3135224871511e49e89a83b89995227d3d24a2dc578aa0e20999412e6cc97f55d5101c454aa220c544691f48f9462721c8bf0830711525191913423e5f88caceb294a14a0a90a947ca51f42c89f2c40fa104b11695949e9310e2164448872141142245183485111a13651a4ab38958a35541691a484a4a4d4410b703528c5d0b70a24289a8246348b21a12a45d2141a834a8228d3d16709f5a45494a2a228c495270ba4f487845a2eba85484193228c49c4192527c0ba5d8de13727628d1b08549cb70770d228c2089f09b2a4a52fc11b1b454a6a27c2685494a5893a14e2ba4c8a295d262b08ae93d46c1bd350930934ec5384990e47c0ee4399612359c4e8b127a1e55715713a2284d4511c459caaa6e51533026d231264f4a715d2d2b0aea2ea23e999274e40ba2347716211a6581ec8726e4c84c8e329c2ba58a7208913a9192723e4f4ba93924d9501c47b2562b6554ba93f63d733362c24c4ada1e1262bc6f10616e9b91b45c1320995d46590e26c5faa22ca26826c4d4dc3889189b92b59c388c227525254c109910e16c47cbf29a1dc264a915e1320ca5189d97e8d85f8ea11f2643888f13f1169c8930549461572ca28a3226423824c3b90e4186f11f2fc5fc5f91f1461a5913042fd1b11f5642bd21294272519250f213a47cbf2ac2645f819c873043887b2b21e4908a32ec2a430656c5293347c23e518cca7a4953b0528448be4dc9a90928c5452524cc11252ac28d1b2b2469a214a13347cbe899a4646cb108d13b11a5885892a132494a54fc17d3704fc9d0ab93a998b9a6e5489989b2545189994a22c5796e13324a5493d0529352a49995f5944944191926a8f97e12a2765053f10a12a5884dc8512a4e89f8998a7594a50549354cc274528952dcc797d0b726a848a710948ca0aae15d5144593b27a2ba9f94147cc10499462fc1dc4fc4e9821828f8219191529b94a29cd13a4274664b68a715d0538e624c3d93aab92108d2c4b70712ec5b4bf0b728c1532dc9a97e29d251354e4d9)))
(br 139
(br 141
(k 9 18 0x2b29a8b91362a6214548b518c398c1029a8a9652343449d1022542bc48c2a4635045298aac8991823c93309a9232bc878a90879234d48509f0b55053b0af26ab28295411234d4c50c50578953148d0f2292408991411612344f9492ca26ca556415ea0826a5798a4ad59183182b2b3e0af0713148d2a6594c1899182c88ac83888908e1a49396a3142bc5055929420591085234d10529a22652d04d98a132689492ca13e2344e86894e16a558a92ca2dc1892bc9691a2245498a9aaea51823cb508d16a314a30a61cc1464688911e318538c51124289c93513a4a8428478c514e1944d92b53415e9aa125482bda90ca15e28cc50c55344298126a4256514917b2a423cc524e29aa88328a7156b094f2542929198a292584b188aae69d8b92140d6bf91e1944ea4629c398b618a4d92b14706354c30295ac626eb9819453902518532bd5926609b2465782bd8f2f216cad9120d22663784a83591215e4da460c5112608b515e2da922763284a8378b0a4616c8916119426a0feb29121949cb2e42851a56c185b88f0f61cc26c6d0c615e4284f8c528c998c14b43140d628d3b065214a91364b44f89507312d26cc1058d2313f5cca98a326c2995e0990a6428331561e40e64a8d215e4682a48d16d6113b09c95e4ed612d41024689a92a95b2258850481026dc55049a9321326089898a1125289a9620ee2821dc1dc8113e6a53519f53c1dc2dc9a9022284f8811741b44f96215953c448771a467c4284f8ee3525cd830535642149b2954914f0baa9ed18a78a314c53c6513e0a3594aa9312a22a248d411554d427c5b5cc3b85ba669d85284d8f20a209b2dc950b71bc1cc772642645294e27c1bc9a8a713e49cb90b904d8ee27c992ac2e4304a53141a4b14b4cd)
(k 10 20 0x5a88d0ca1529d8af0da5882693613b2c44d8b21c43b8294af08d1622e6498f24cc2142c54912611a0ea9d8e214a5794662848d590ee5c8624555694d4594a509308d15e4a8a708367c554691315fc5049aa922925052d13547c24c265355d4a30b994a2642bc9526212a468f25d57f31256ca489a9550856248fb025745959f32a0a716ca50952bc13b2156715e3e84f81d84f9062d827c83214294a715e10a4d4a49472558314106d594c18d258820c4f87d11e13e2a4a511a254b114612d2c4a8ac61c59112b24627c282a28a52124cd6512b09ba8e625992829d8848d2106cf84288f16a4d45787309f1ec3144f282a485a83e85b89a2d4234c52bc4e85289a975234930af26e29cb10b5524a3534c119a0950e65a9590fe22c9689314e23e15458972294688790c697212a2e55107210f2e45389f26e294890852c42c47916a6684995e28219a5288d14108923493851caf2a29a82bc9f2828f84fa92534b508916a0fa4d46d0ab334ac8138a551c294268ba16446884853aa210626c690f251418c4189b16a57885204b115114129429a2249314a468528ba173234a0b122822242e94d4d40d22146d26a0545292d15e5898a5185186b14d045941234a312a6281364092d54c1125a88f15eb98952c47185aa660a5564b913b25a4d44ecb104d962a499a5b843d35047a6a2957326e12a1065cd3514a50458d3728c2e614e41a6a43c9b9450a2a6e35e4dd9121e0da1f5730af23e425955c4314848d210623e4d88f17129c4f8952944dc1ed73276a689da8208ca924188fac635e3794121ec19620b8a925885cc5b4d447d410e323e51ca78bcaa658c6f0a54dccd305390ab0854d4314b7054a6a59cae9313044d430932139304a51271510c12bc6285c4af3445d906282256a889928a918958c51525bcb59272a6878a494126a5e45349a96a292304bca72292628a096514f4eca908d2d20929c9a209b11a6088512a2d49959c26a629651353445a89b95216a4caea5183b8b6a6a21423d2b2e44d45245949924ea784c89365c2a243c969271a42a6a0a7226a1dc499325282f226aca1648f8529415249b11f1944d52b33525))
(br 145
(br 88
(k 10 25 0x9d12d1b2538478b98428d62bd571125481aca718a2bc4496b13a408364a706910a36821557204a30579024d82bc4d8d61b45489d254254479092ec1523346f08911e5a8b92c215e4a862a1231823c8490a2ec4c8a30d226c5382d4690b20d226c9e97516a269350c527a42a9214626c5495e1061649f08714621416c428a491e10e5395220c4ac9a8852ba534a4842b0659c6d05491e2ec51a762ca29c26a5a25a1f4a09351522c8968c625a2149f145099214950811192d44c8a48c650484840aba11a4651f28e12a02e4d9521364f95e29a2e29985b8a498a29254a82594968d2ab8528a90215450fa4f46b23e15e4cd730b751cae92a0762ca2143e92a5c4a68630c42a43e93529a5c43345916c51c3595d04190a2929693529c4a8da03691226c4e8a50faa49410c514e548991a5613042a4079282c498a14e4a84a9320c52041d0c50dc6249d0a227c9b02d5595cc152b9a121642ceb9a8226e2e627d412da1f484af22f2b28315092824d8ca28e4549f9370a986289562460af25b484a8a1029aa5633a2645e57511a29c5a8849828c846821d4913a4655928a27e1bca915906512aac9752420a45aa8a2b2d497d2e2bc84a8b24c8c1ada27e3482a5351f40a423c9f9521192749f1195c4a98548b73642ec4fa8e26d3301aca916aac87d03e84396a35b0e4cc1489f07d3640a4358d9254a704687d0b22d41acc513f26ab99522c64cd6d5045b48cabab084d8418ab9492e64ecb093d2be5455d0c51522781192ab380fe54ace1484a95d54c2ba0a64d9065045384d95204d3f0a91362ba4a8c604746413a148fe26c318a927c26c6094910a5cc4245d09f46446429c9b04da662d98a05d3053d2040fe12a328595844cc5d0fa6cad61360b52748108116a3e82645a8ca11e2bc4c94714e1ac378a328a3e9521612a4a483e93a49c2384509e1fc3690a043214021664a923c5d8b71062bc63147132266939192124f82324f9065c8a39792320824cc3c9450fab089906b1611f4478ac8ba464a90992e4a091a07914ea28b50b5564a485386f10a2b22095216a348b93154d32c1126084d89693f23c3045316c3389696e28c1820a923c438893143a89513a0de6689716aa484b95607f13c4f8528b507d14a5942c95226c13623ca911262a92518670a30a91cc4e89b052936368b912a12a3196e1822552d1a413a348b512a4d4990b71021822dc8a93612e1824d8a725428c9f0a619c5582553f264af0a302714724e4b5971ac2284492a21e49c55b4626a4f5730b99462242a4530a72ac2ac950c50a70c5424a91ac4f04aaa62a65388f204294314ab010ca71ac5787f2a42285489e2e6098224b70a92ac2a44494e1142344f1cc2943e887156368b906b1564aa7e21212e28c57b1609562d3d13d4dc15e1f444949182358531092661f48ab462e44aa9e3181fc7d12a01651c5f14e4f90a13f594b89410a327eab90f054d4926c6a4b6ac2cb865d3f26a5058f16118c2b2a3963232c589fa6e2a65fd3d09a8b6aae2daa68b6a829f8ab9461352129f94121e4558f5cc0fa548a716e2ae5784d9462784fc9d0ca51c14651c9d5fc9f32d1b13313a26427d090fa5f44f48508525a4684cc9d53420c534518fa29cb295929410a274a9504e9)
(br 154
(k 10 22 0x608a899a12a9989d1522b26c8439a20850ee4ccc106d274548b29723446c8ae1968f80cd5133e59cb50548b19829f860ad6534ac91b14634421c8f0951726593e18209a438b72b22a25194d23624a172b28b28a3304a68ae18224a548b9a362e44493e13e18221553334a509918236409a5a83f98212a6c89d5d42e421c8c98224a12a1945a9824c85a996b3814c992564646c86313e2ca2e4c10991748d99a228172b294a2a42b8cb0452dce90d118a19647cb511523e52446d5911b2244c946132668e95049e8688999511a260851a362b23584c99a2ce9288da7a1964ac5941c45191913254c4caa2454305652dd57109495672361462d462aea0ee4cc65860aca4a93d0710ab8b2a499a2ae494d9114494194658cd14a2a4688d918ab2865862aca15e6093d1b24cd53159165544938a0aa665c5cd0f46c570a4a7a132228d9266a68ab828d094940aa5a91e0ee2ac57a36146548cb1b21126693e3a4810450a75945c82dc5cace334428428a3132b2aae1721985184c4cb2d45c93d19a34541016a5185c92aa8ace132c18d923e0c509b28c4e9522ae5c84a9b2b2a4a0af1965189e9724f8bd82784a8c69b89bb1e1dc2766294143c9389b94124a9f855d7327aa98518d119a4fa360b54f46889293e27a62854553087495672b2a68294b93a4750950b5494494a919610e2644e8a510223e549655642d2928b726e224ac97210a6888487710a32c548b48a92540fac49722ca8c98200ee928cb2ec5bace14e6291523e438b96440952d4b705b12a214c123647c3589e05b10a608cb16e06159c6292a47c5d0584a932c4fccb92726e8d84985d0a732c3445aad22768c8875353d1590ee314256171495572365c8a92b20893049914e15e2566591f09a5a92a45429c21cb54f575057aa24644c862aca12646424d09132608cb14a1253448d89e99621ca904c99646c425252da4ecb50a91964ac32d571514951f10910246454a2a518109594b70fa5488f05311e24c9589f2e44243e8fe26c4a8990b90fa5281dd5105547c9725a17225c4c90a152538549a2182344a33a41964c85a92a28c5c94f3648d)
(k 10 22 0x14f4644f851a120b09091c4a30ee0d260834a7a5a82148494616a9e95210e1825193a1573044991b0c1212182b39466884ccc11e44ac46c2e90a32cb908109f93b494b90b953c24d0914e28c688c13a412e29c518519960cb2a53d1a25a8b091530a5d43287510a21c5493a1e453c578d116a2dc65972ac865879146344d913309329c1bc558a72745785c96a09d4ccc1146494304ac925344c505dace13a13e5aaea0ee27c5194509ac884e8ba16a28ca909d3443047924213e5c85a9b22422a6668851523440cc2a4692d428e19af210a27e5a8cd27c3a51f06909f96ea99b208514647c8d96a2542dc5a91f3645c91a11b334514e90ca464468a91a21526cacaac932085304314a88850851251a515136518790a29a24945394915211a1a4b89727485ca4208d2d41dc5a96e102234a71a21724c85a8d128c2e46893e47c2e4e95642b231466aae25a4851b1824955309912514d06114e14ea4ac216e2a4a894949434853a326088559c5855923618246c92972054a365ca4203489b3054908126429e408994942548913e6689d8534c110a4b5671562bc448b92b2484d105c9711251448d0c1146228688d229c669591321525b9d2b294a16a0c12a42a45189909b2dd6729427c2dca556459c328f216e5c8438519526282941dc4ca365c98913e28c65a424f42a4e90b933414a608c51761a43042a4c515e2643045a8c51a4a32b21d43c92127a3a4d10b527a294265591722763048f8bb09321247ca30f22e4035a365ad7b1bcb091f1969e9520498752e5651360771d43291f19669460952214172b28cb25a28c633a413a9281843e89913a29455b065188f96a2da2a274ace5649e89b27c2b23c83c96e21c2d49e996494c50a90439122a45c98228e8d83cab226426c4988d90a47ca31d26891a29a10e6085b99a19a16aa6957212b39930b1a7abf8a319a514c10b71c57b17b19ae0829a9b88f94e609092b2a8859c84982b68ac8a91461e45fccd0988a30cd5fc5393713359d5730490b122ca10ea684385256719a4dd573044dd3d2b2b58608cd26406328cb527a0a721c9092b1a54f4c532c51c6685aab20993356515945422a2d49d8a72e6bd97f15343c6594f4f432a4c4669825643894d314214668539522bc4ca428d819a19a345675a459cc51a4b6979098965292b38c52a4594994942dce920541)))
(k 10 24 0x304968c51629c93d262be8538792dc2dd3327e46c879371716841822bc5b94912a4f49f98a49824a62a4e24a5149889598a2dd5712b24e2c53302fc810ba5cd2b4fc4ad3721e46c5aa9a09997d26eab92124a2c42c5495348f91b2940454cb3a490a9a2c4bea661822c463c454999735f45294f0a54dd4d4ac8f90f236bb86091f1b22e45f4b119a2d452932052a9e999212ae4c424c5b98f25a9b8534b70c5494b993349c8791f5942365246c89325aa993122a25a46d5729e47caf90f24eb58548af11f28c5f8b72724cc2dc5388f91a2124e96224e2a4be8d111a3645c8d21d23a89391f1623a42c48d1a23648119a31e2bc54d272ce4c49f89395228a958609622dc9998a1254ac2564698f26e5cca49653a490a9a1824ac7492d0b147c688d9172334992362d415254cbd95f22a515652664ac5cc579375345b94aa385f4a391a4acaa9450a921447c9ead65f4b91022dc5f9d211a6880932e4594af1466545b9d246955132494c1147102588909251722dc9b892a5646c5899a2d64acc516a29487a820952bc4e8a91564cc4945945f9331463445448c84651f2921fd65236608608d229ab894a1965b899919204e90c10c124a4c4ae9464acc50a504a98222c6897d2a44694d1962ac5d8b72646c8af8a691a13e234a92e424a5299a0c232c15d2348cae2534b583fa6614a548fa49c628b7095172334a684b2644cc6f2c45a82ca4551f2343f846a362c424a4b56b3425548a9372364e892a562d4628b714a43d414ec27e929330a349c4c89996e16257c5791f1462be2d8518af20c47ca09335cc28cbf11f2ae0a347c95ada654968aba124e9820c128c9991f10e6885c8751020b927cc88419a217ea98a71252bc5b89994f16547c8c9825284c8f65041dc4a8a08504552bc22c8514a0a64ac8f895a82534a912b14f47d252e42bc9908f97223c5294e28c688958308952da0be4495e2a4528b90b94f447d651066085393b1461342949323e9b82e51f2d629c504c132c1265c84291e26c4f4a727611e6592d4cc4b4b7234e916a08b46c205412ee14a4cd472be59c46d2514e2d43a54f074a9e51d2b0b94dc9884c8b297228c9289d14e2ac5d8b518a8f91924e2c4cd21e9a85286884c9622ed2b1b22565c88d99a099152a3a3e0e925646c5c84eaa22dc750991623291514aa082fc5c8bb14632c4a952083264b11b211f3a4d10b117e2e4850a511c2947119a2dd3b066a3e13e52874a56424688d91622753511f116514ae93b1a253c989152324fc4794d3145a88d21e49d59)))))
(br 132
(br 98
(k 9 24 0x27a9589b9460ac9595856b24a8f9410c654d3d26a608a392526a9c854a8a4544953311e2dc22a15e52465a4a1dc4e9414ac9696527e1a52f0be832ca48ea458ab17e4cd3546c04f52f2ba45a56125055a5e4953d0fa25e608ea5496d13a25e46a6a2dd0f09f95254c8d96d11a1165183e89d02e9422bc6595113a1bca92da30246a5611615232c8d8870f623c5b9394fc46c9792523e55c1bccb05dccb55c54d2f181494a94ac17322d2b23e46a7a139234549331964bd4509785495d1169296d11a25e8da568a860808b4acaf234a316e46c65a6a4b529141032caba4a9aaba274b6a4602bc53a7a4288f13a4b49c8a34d48f923008f29c852366052527a1462ad2f25a9a91a0af14654c9aa7a4cc4cd2f2466084d9251a413546d7509e8594a7234a30aba46478af093275250ab91f4948d8e212f2ca478af03e897942142928d22249a9465b44e81f4a311f2d42ac49a5e468ba0c491a2aca311f46c438bf25e9c82964694647c2848713a126978368d22fcac8538a32a611a509650a324d3d0692bc27a34aaa27a9682351b25634a9b8b2ada20c5d08d4d4c14a4d1025a609195848d236564aa897896a6e09795e46a6213a8c895a969a82e95525e4d5390a31354bd1512b2da08d4dcad897982969312aa26e4b51513146c4e53507726e2a45ba9694a2e1822dc9a832d2323e2ba9785051f4f432ca291f1575b4aea52196aa85f49799650494a2a2c64a4a9842a7e55491a3612b2145449496b2324f49799610a2ba659892d687863ccb0af4dd1b4d4a911f11b4551711a4b4b1)
(k 10 23 0x2bc3aa6a8d9a22a4478a69962362fc464b11965847d11b0ea988978b12845b83e854875025a4faae8c9894d4224853041621f49f152658958959828d84f47d53428c7108caaa1c4ca98558411b19695aaa4644596522a45ca113515526c41923126608508eaab87b14e25e518ab1762aab08af05d4544bd4d03d95e8d9a28e8978ab8a723e232658bf0932ec10624c3b859174af0c11365081c48d5445b826a4396d2326093d0bb174a9475250791625c8ac855c9f91b2a5550773448c9650479628a895a7a1629688d08b26415e284468932a468a4a204e90b702bd2f1a228c344852352323625625e4f42352b142548549a20af23454c97a9aa883b96e9485b9894444f54909788c8633065cccb065865a7a9785cd29234a309d27c2d82e53d11a4289e812e4590f1469eac65cd1108b4cd2b0af2ca91823443a462fc11a9e8bf46c2ca0b948c5791a08f48c9d27c9e895a369784fa2215e878ee1122ae478558a68da4c8958929491294c48ca9a08128d6d1620a346458c7d2522e4449334f4cb05ca4a1f4438b71122648d13d16e25e0fa9e8b946c92891aca4289782a2979473065cd3d0239734f43287128d2b29a889520959463891903d8a34bd1b0812a291855c3591e08f55d1b15e1ec3050f1dc18cd089e91a4cc918a305d2041ac5192f27ab28890fa429a29a8c184aca311a29a10697a62464af139236146978d62564288c96244517046ca94d40e225619691a322144ad3d4d450a5e4945b45b5312e2535290a947c15f4f49a83eaa2958b729a8881728f85ca565048c93126e4ccb695230a48c45a6aa48204a6a5e6884dd2f0979469894b23e2c5174544fc47d1903891a1168c813a45a4a32c428b14d52b09f18213f46422d2b1c43e8ee1624653d11122427c5f8a328411e12332c5b8ee8c91f11917e46c9e8a89652664f53f13d28c32c27a9f94b146abaa62468891f49411f2153d2242144594219623c888444a32842228a8fa07d22c5d8994cc097284a31c452c508cb48c44421cb12f25b4b088d2461c48912f133495194aca9057895942518b111f11b2852f45c27a57823c9d4648f855d1f15e15e8d8ea0971d4a11370ea28847aa21421dca9054a564dc8c91b1a40389469792547c9a87b08c95147c3f0b646c4948f234d1474b5))
(br 135
(br 102
(k 9 19 0x2322328893b0c638c4751f2624dc4944951123628c60a7a0bb96e8e8c12362ee8893b25e3b8285252ca3145a8991644f4629392524c481125524a288f96a4944e8a31822643ba3250448cb91022246287d0c69a84fc5da221dc4088916a4e46091b1464bc91a562224949c92f14624a4c93f2360bc8d91c48d89d12225e50a4a314810888da4949c8a313a46ca7484314132126978a6a720e68d8ee28d3112b5145b4c1993236cb89b1494bc958389834d44ad53153126628ee49d2512915b13926c2345d8fa364b28a10930b75245098a16e32a4a22424ca48991425cc9d9591491422526283992f1dd4d14125e595354c48101dcb725e4acb58b5a223052909d97306b1361ed4b2563b8264534c12563b92f2d6495535bc51a3238c292284629252049da6e8b86092f2362645b894a2e27aac89594a25e50c8da422564bc718b94444f490917262aa84289783b8d94a4b51822928889888d92f222ae8888ab29c35a9888d2ee54c5c8e35ac990a71292d44dd5d1f44444bd3145d350b714e38c8f89f8b2911575350b71bc4bd171312d51d045cc516e9488ba4e50c1244bc54d2923e408d917226455c978d94ad3504f4591b2b2855d2b27a94a4624e45c690a11574ac24d3523e4684bc55c95aee5753513f56c9196d28a25625e9a8d9246a186c96549d1109a8bf2651d49495)
(br 98
(k 10 24 0x1810f24c497921504b294d2da45c4a879274a293d2049c83d0ba1b44948b840892a7a9794109189e97245d251d4057495312da4ea6a1f446c8b91a29a58823e4dd292769c9230a748436891849923129295392545482561269ea524d4909192629c91605d4e452894a6aaa88c9372628b84a452895a6a9c923152a689aa2a12b22c4a4b50da1269083c8832944543e93516a4a9232d608b26ab19510949169e952052845a762e923454a2894a7a2144d48d34422a95935142274274a6aca5248ca2e9789b852a3e2348b846a622924d4a98a72425053d0b15ac2729a89b952a689ea4626a0a94d5294651b08d26a09d292529a21d4122285650924a824d350d254846845a6a2854d05948b2448f82bd2b1c42bc4648d34445c14aa48873444991f093256508d206927a4584f46946ca94a52528c22c6245c9392329a8b1092a5e9f897a8211a11a4853512f15326cb0a4a11a8a860d3546448458c5ca4a4645194a232454b145c29c9289293704da4a4a892a964642bc3494623258a2e1224c53d2429496e14d1624ec9ea321492d6548b50af246524c79552d6294be9a22924f44e96d1415345052f12f1465a89793d5542051b4ac5349ca2e94825248d2b4f48b84a48b534aaa6216a272688a71b14ac8d92313745c979430468a315268868a5e2e68b8b91172d453a3225e1524e83d08ba524ac6891a98810e4e88d4c49c8b914a2c43ea829a84382829ea4647cb289d2ee9a8918d22ca22ea688f8fa2464e94a16a1522ae8c8b92629a89aaca29a28424c9d2952f0535654bc535230954e48d0a91162d45d52312a09354c8115315c0d25a8baa464e4b6a821532d52f0a30bf155534a91a25b44aaca131254a584aa2e1466891a94a4a608468950af286504539021bc14e2552924c28646a761251d4498928ba0609312d48d24a11a5c9652541634bcb518226c3582969492a5790229c205414d4256949622ae0454a5350814bc3a8abb361a4252959621121656548c1f44e898812e2e91616322c464a32d44e81164b89d4947d4bc10297a822c628d771411bd351251a41463e96224a2e6348928951232c52b1465c424c27a2e9020ba58a9207752c458348b14ac4f53f57427ea596d09327e9eb220408934ad634bc2c42c49eaba494182588de24d354a4a909491649424a5945894120437a6a29c2c523484cb)
(br 138
(k 8 18 0x14a9a96e05649a946978a49524591d2461654bc4bc4acb09465252545cb509482fd2528cb510a4745292a24623a9793a5291d0fa094a329796a5791f0594a5116474af50c4a48e94226a4a4a917e14a2d4851292ec204948978bf1ec2052514a4a946688908a922e58848d251350f61c51f0a19621c45196d11649452a5612745c53429aac8d20e29493d172958b72d41565a84d44f54912f06925e51a565a85a94a4748b13d1543c8af0952c4484b72a5110bb8aca5e4a94d28214e063254a90378a725450a5626a5c9192c41dc22c11a262ac9164f45ca6a0a922d114bc22c6b1675242e42c8692ca1bc5b8398a32a49509548c2a418c51a569489ea3a26a2a4b12d4214a0925484cb)
(k 10 21 0xb38b78958a930a2569e9962142e4af0cbaaeac81dc5793aa4a5e47c5242a291952292688d95943445b46891ac488d92f12f2a251a2e1ad4ec48d570c797746c4688d962958afa622624c8b70af4dc1312bd1b26ec485495f5ac4ac4488d0aeaea9e8b2a626589593153454c595554e5291290fa0a34ad49022d490ab0b128c97952b1991095a924384116e1952a48f8aa9e858d3d12f4acb9177535110468a1a364e4d108b25e518ab96e2c44c85b92f1b2584a191f2a44a46091f4ac236948a30959434bc8b2d62c4c399612b22c9e81629fae628aa18a331a0874f43e87122ca90a91624ac3da9a888c193f26e4a4364b2a964bd1746445c2a425640a2e344d096b5043649792b2645444f43ea821523448d12a9181231954d2648c93d11a5242a44e9a2255650a495e2564c83aa7a2a4152b289521454463d652825344e9962922924f52b04692b29265972594524d1099196595890cb15e8c85b923312a88912622e4cb10a2c6b2919065ade545492a52f054549232264af10a8b89e9b208d2544393d47d350a10551522c64692f32c438bf0811c42a2388a90d1234a307d0e235e469822a63044192f08d25651a3205512240840a6251423432a2e5b8959510654d41acb711a11a25e5484a96e3b851a324c82a45d12314b2a495b2e2963e89d1a211753454aa22563448d1232ee9e8a586894646c24428da95ac95a3234a5212251420c3892b1351dc49c2a45348b1c4bf1741524892f2844bcb914d12b15128c8125e4d42865448b26aae838897a328b81a57716126a9783aaa25042c2a09290aea69523e850d7d0d23422e8a1aca4a81a4a312907d1725155d0b95e52f097aba2545156721c28d4d1b42a229255ca0a6a0a94d52f58c152b2941172a19192f22c65944ad775353d44413a214a904303b9522c641a5e0a913a3e9460fa28c8706b1465f96a25e20c5c8b702a46915e47c7d28c8b12a0fa4bc5b4458218952052b04715b1024a4149655342ca4a59f5b4a907d45c08148cb295245c8d03890225e12f1acb0a463225183b97e5487e23e2fc9d0a595221c2349492a2745512346cc111f2229089484a4c12348b92f0ab0832fca489b0bf304464a323e4e8b2923123106948b90af0af4a420d712a648c1753528c252a9a362355d34413a4284596e6c94a9289a828c589821dc3049545ca0925049aa609513260a461cc539792ba45ca903c9322fc15e494991531ec4388d28c4ec8f8872a421c5197609b2840723a9232522344c976132538a3304d109b9a24f4b28a91c69089a88c8574bf1c41c422c398ca24c50a4a5b8b123e32cd900e23ba3256c8da2e22e1dc9491949428c14363ca327e8f8578ab14631234857a52928928a115e28d190a346c4ec46553236312a184d8af4dc1148c86b5cc2652312347c31e1c4af28cc134430417e68946286344630d15ec1dc578630951251dcc110aa98608444b28a315e6091f4952312524c449521469088c9b21174dcb1294099262284c19672325f93d0994ec8b0cb07714322cb72742862dcbf2e62228c8cb9622246c4cba7a32e5f49da620a721c5f88a9f832c4947717e224990994e49e92a10a0a7464264712dc2bc9554c5653704c5431354949bade5ec6592728a1732ae32c448952dc574bc93d0a74654313d23229d11014c87132214770bf1b2458a71569284f5430cb4c4265192ae97a7e2860851964447314e9f9252a62851b153077055a5e60d43157276a9a7ea8811a21443a7e9291b13f47d2308b08b32c5751f0cb54422cb9a221968c9465488d8988208ac9524aac215e928b98ee1622548911b25ecb83585295926a52c4bcaf28c2a4b14651713706912f2362e84e84aab25789eafa23e9189b8af07147ca528c0ba5192314a928438a323e0ba4584595e22422c4e8ea24e1c4690a129c1a48d304d12d51d))))
(br 136
(br 102
(k 10 26 0x9b09e92a908124608b925e21c9530a5842c65184aa529e8499320992e44d9852c2908a88e29a80c69094325ea287128452425e5c8a34d51709547429c304ba885052a529a84f96214aaea9204f8a334a484952fca084d94e06c8c69a96a16a3289a96216a5089f8fe9e82c4850b12842c4a524e4d52d0bb1c42542144a8fe2d49e84c87f16a5b45889707f1269994907f49d351330c158c3c9230fe50c42827a28a6a4a89313d284588c60a74d45b49914245c712e429415128453ac22a2b48c12549aa3a9589f87f0a31c45385f8652dc1465fa4e16e5c82946507f1f54117e9f93b3264ccbb96d2c655cb89672ba4f89b0a79322946dc9392a12a519632860e2255333225042d66c9770d94ec4ed632524fa6a13ea482e49f2922dd2309f51c27d2f0a3a6612f2845d8b914a12722c53d5125a51822d774cc53c3d92f1352d249cb525428c9993e5f82865a8a512629c4f92a13e608b92da364948949369184f94325a48c6c88e12a27c538990c68d24f4b51514a427ca09724ba562a21690b24a84da5213e5c899b22505352868f84ecad96d099292a184a9b25f847d4327eb18664994d42ca4c8938d25c853c12a99aca938b92c65b86ca5a9084a95117216e11e1c451a4627c2b64eca892a16e2e4b68e2558518fea7865d5b29e2ac50410a5594130e5bac61fc9d8ee18324c398532d60deb183194f2acc88a34d428ec3a4e04a9825052316e2465593609f48d2b45d250a716a24c518a513f0934ecb394f23e55ca191b23a3b8588b215697816a95895a4a50c45d4527a2de9a8f627e16a8b8a71172e424a959171a44ac3d97e46c3051f16ebb85452b26a9784acb514649c8f9350f2294284c11562dd1d22c11e2285526a01988312e3d8fa46c48923266264b505a962208a503d89a8b5534bc8fa4ccab15113524a24c7b07b4f42c52313247c48c4b8470b6999722661365081148f2e4bf08d96228414e588831143689b0831ec5c8494b689323d2b1941d41369288b0f245c5c8ca0ea4c892865149106529424d4c11251352a222c4c96a2fca3041847c834d42d8398830da1fc7d12e106328538f2588910992fc928a11649f464718594b928a4d41365f892a4e1844c8929421fc9f0992dc2641e49b1424a8938bf28c4acb289f294e9)
(k 10 20 0x13d0b71d4548478cb1352560ae548ea0a25bac615224a8b854a563483689593d1d52112517924e58c8b89f15d27a9a8fa0fa54827d352862845495d5b45b88a17215e908a495212310e3e89182856316350c7d0af48418c6d53c2ed334ac2b2a7a5a0c62a41f499a569e895a2e588958aaaba8e84f85751d25a5788e9422dc589d225612b25c5348507119c25c3591e2dc11e958bb50cb905c952256458af0d20b927d7705d594152634a6a9227cb13a425460899a6a07f16e4a8ba8d62fc20c438979292544bc918fa1065181a52b2fcc157428445c5c8fac689a96d48445c45d2f25649c4d0306329466089597e14361d2153427c5d01b4a917e4f8693a52502e52b0919728ba4a2c49a9214b430e494951425649c84ac9f464464b1021c95304305192a447ca18950754945888b14e1525785493e74858a428e94a0654744947d12a2ba5c88ca9a6c8ae95905f8a094617e3895227c2fd51524938ba8a50ba09563c4488752412a4a444828d391b55d292aa84495d63419648899a920cb16227c5245890a548550b63e84a84d07b08b18cd494905d32d6309116c214538ab0ba27ca92e42e6c88cb29294a7a9a8ad93f0870b69e89e94226aae9792c28e83884a93f5443a87d16250543023eaeaf22863192a5a48913e364b8aaa4f40a7196239994f44f49992a142224712a44a45753d1632a4a88a693d4cc4cc9ea9205fa364ec8ea7a51817e9994d146be825d1b2669e8588a8a7a27a4b8bf07d5255507d11b28650499a7a1bc50cbf177534b918c5745c8d914963444854a3a534714d41f405faa25349daaa5d46094128c99a3a2e527060d492b2ae8ae8b188b52494838972a1853d435345851d1334f40ea9e89e89552494a6a3322548e847a7a0ae1175dca11234bcc48b113d043146ae92ab182548b0e22944f51d29a1884bd632e42c625c6317e5cc284aa93d28c22c31a6612a5ca360fa2e40cb4bd5d4f44f51d544a90b90a35348e93349d154ac46c4ed1714547c5dc1f49f2fcb28aeace0b620cd18b719613b2563ea9a588a796518150d2f129038b0614eb38c8a5e0aa658dd972ae8da1390b1544b7891a7615232d1f2669f8a30c8a3e59ca18a90890e265a6a1a34fc54a5e0b11529fa4e25e25e6583694e1961969f9332a429c9993e95a3a027d572868d82a53347d3529a48c4748d92f24614ebb89aa3e5253f13f5e53d4644cc5c85482a52f45c4ad336242fc19cba9464cd270a49412a4c492f0f60bf5a43794124660cb3a564d543020c438a4a460d68ba5e528b092a152a28548a50ea5c81c51726a518998349872521231c4b95442a299847a4625422c4a43aaa20e29a9465489984ad2f21c2ee5294614a5f93546451c9793f26a48c2a51f50c7d015697ac64fca91612ce9a84acb0a7e2557512f4644bc9f84fd3547cba89a8ce464bf1431434548c9462eaba26a4ac2a4a893519922a644595831274cc3d8ba116232349571825449394108b1ed2b04ad772825489a5f85f93f21c21c21c5584f95148c5f94a5145cace24e544549352562a28ca2e05452327c2b8b959c3d9771b54d15709f2329181654fd9711654a5e152b088f94627e27e25c4fa5e13e14348ca928c37a560e25445289791f5741c449d1927c2142861471d52b664ad8e208f1b2388ca27ebf961029594a90695c428ca12fc5445451f24e2d249d351812d206b48c658a326a549334ac4fc1c461286155792551d02e4aea668f92904fcbf252bb9791792e48e98750ca0895a5e27e60ca099b25659c9d94f0aa6c88fa921522d64bcc1a6aa882c29f952918919574641025343a8a12a4459352dd3d494b5))
(k 10 37 0x17e04493a1212747104993a52d3f2dd3111f4e495855417e9f8a71462c4b50b549cb70b74e51909096e55411e5484388f04510e5b9592fa9f88c93a27e47c519165a9962722845b94a6c817d2d54329a286a39611522ac5f95726e48ca317668852d1909885196a194b75346892b26e554b0a2e10a978574a6a324f4b69613042c4951d204397648413b07b1162ee644bf27a9f96e27c116284b70b696e252ab8ba32ca90bf49c8f8a714a8e85b9464849d08f23232c918fa0de141194b710232c8509096e8b85184f8a513f1ec4fc27e8c8a52dc6907b47d29050a464c828d194ec48d410ae8b6894a8654afa1525292302948f27a1ed5746421c4e88b0bf08722ca911917e3682ea7a27e2c96e0d10f4a194614650d1f474a792705514b27445829e8c946ba96716e49d172d45b45292a6c8e905b4ae8b72949791f27a2656529a504b911a23260a4a09e8712fcb69712b229c6581163894312e274bf1468e93927a928812b223a8b9612d402e96a92a3a42949252234146919170b506504e95223e50ca98c7aae214712fd2547416e5a9120b696e5a91a23a13d13a8e912494cb4c4474614b7294d91822c422e9293d2e4748d10fa13a09932d2911a24698892a2e1f48e93725417252a420b705ba96528194a528cd907b32c748d118223a588494274658409465a8a51222c444851865a3a494528892dcd90a52e4748d11822e89911705513f22e2d49d14a48d25132162658c11d25349e8ea05b933272a585a9620ce5194f14a6c92517229e8b8991a23047491a4bc3ea329a899893a5e4945ec4dd2724a5aca30d11a74952b0a9a4a5b89885589509d28c2424e96e9285156d2a222d39092aba2c4c684a93a5548f8508b1464c1045a424ec5189d98216e97973292a6a2e068a56518b72d64cd35314294608952463a4428b918a9684f850a5612a5c83445798912e26c388811524a88d1462fd2511e1432d624c95a3e534938d10931272560fa2e90a156378518f6146b5a4a12b12622ca908b2ac8f0ab049952928b945c4cc928a4a2e5b98a8a85286305396e4ec99894a4a4e46089946413a5b8ee24a4594f06d24693881129254a3828a494628951561dc9fa864e5291d23049d92347c49491a561232d49f24216e4fc3b93309f8a51dc36859494b08494b74f40991263b96e9888c8a326291892a3e13f2d52b04c9762fc468b12844644651f2762842d49a88323e9285f95f4cc4954d0b751c9596115649c8b1474842849f272304748954749b8069474a0a4a2d4528c2ab6224b713e1f4508950a52145054f0a516e5054907124a988929761252dcb98a70fa2549915111919c449312e622ca31622e4718c12aa26a8f92b26e4e51725e6691b)))))
(br 136
(br 91
(br 102
(br 108
(k 9 17 0x4f5211331214f43787144c44d2725248c8e93504ec6d27e6645f95a126348aa2d44584fc6d2b44f923091b0a3c8458de4c81a4a714623c4d88515a27a2d46d19423c5183893648c2444113e408bc87920e3789b07b43c918ca0ee1a850c41266514909356a4082878220312daae81d08a4d42912313f2828786f16a4d44d29443c244ad13e10e909350fe1a4378710f2136408b212345c2445689f12628972928588a52764cc9e89f07c5149e917276458ae8a5494450a690a2941943896a3685cae217216a19c45a7e9a91d2f25453f25210a9e93b0910e24a49ea9a08a1d5452e213d27e5ca6a2189e94503491d29ac2a4a704494368a52524edad2e23c85a80d4714d42889a9620e23a8a295a26a9286219613e2283ca4a08a5684696224a328a29131d422c234a75d42465387311624a5690a2ca3224e51cb089e8de50caf89492127a83892a46748a8848a4a13e11d2b44ed2522c26c534fc5889f8ad2d42d44fa8e1363782896f1232ce9f94e1360cc0e292947071585230de08b4fcbf2424c85153b08b464a895f1254fca3a0e2f230a2449a8a8aca9982fd534945a4b549d0d)
(br 93
(k 8 19 0x2c6928408468810f22641e44c8932b494a4a0de5e4b686d0770e22ca268b96127a0ab44cd1aa2178a31291dc48c9b21e9284daf22a2b69330a898905b4a52528e4d54525a28a0f29295a8b8b0a861464cc9092d022a2e2356d2c24fc24a318992869aa0e2261565ecac9391214fc3ca0e9e92a25a29e09e2828baa24f52311e2a6b780f2569731322a2b083c9369193d2b69f85586253f0a4a7e54d4f17f29eb4a46998248591dc4cd390479215fc1232b4990ee0751c4ab22e4853f44c23c4b5731652ad0743424a9694505284c97f2d52307b1dc5450743445d3527a4a519)
(k 10 22 0x45c0ad27c4fcb35145153546423289ac21729085e4b956c5b49513507944d4911307f2cd2509389957cb785dc991669f8471272ac4f84f95f0ad13e8999b156458a096526a26a594cf93e23c4fd6f0ad09f26c2b4652324d55f08f2ad1708b13e4d45592534d0d0450ca0da388ad172254978306535514fc97a4a4852310d0b7a1a8b9253a4172928bb9252922144a8ab44cc195715f2cc495212de226979354f4234031a1e9292a4cc26c748ee5cc610928ca2988b09f26a48474a7a1d24c83ca329489c89183c8c68d2329612261611a4a7ad22f26153913207927e53d232264e44995a86821444d4529e568b30ca5b49a9612e407921a3a8b52b45983492a5849aa920ca5848e8820d22e44c827c9909f2e429523292568a989fa2648c4101c9232e4438ca92890a8612d12527c2ee4fa321664a83aa1a0ea90a7e05c9664345682cd794653f2860692e5211194755f1352a621a2e4544a19914e49a8698ab4645a84faba9f8ad8de2ae478434d35bd1b10d0952cca1a9e2a6086ae228829e3ca1a3a96329a4f88d10d2b24a815a1149f11a2547907521a494911560da43886a422ee1d4439829fa462ea12a92a1e9e851447a320b088a10a8b82144cb0a2c83c95a8c83787513d464b915d53c07927a1bc2d8ea8ca924f9430b9484052a7eb88a2264c188715644d2509f27a4fc8da6a113494a79532be45c5284d4a9abe28a2a28b91d27a4953f23622e93893a9e8c96607f14951d130bca7eaf94f2a64d44852724645c95060ca7a7ea98368de23c524264570531a40e29fa320d2c488ca3a13f524c492a91834ca789e938a38752be2322a2939472f246dbb046479145a517926457c4ca424f80512944fabe9388f1a62ac9f88722c54c4f8a7919156939660791322b44fcb90ad49d5f15f51c1d46544c2722e49f019936a9819a9214a2923c8995042989c8ca13f2be3585305b26c59a322d227e8c8d28ba1a998598a684d8c092a51cc8a2e4d44595b11743c53cb32864cc89a4a0b314aae9450f20c4234599451644c8b52924d5194a4a716122e4842c29f9212922721a6a495aa68bca5a4a45a8b68b925a0ea37a0e4740ea328a5075029c89a668b891a9a4ec655144cd49022ea4aa2a295a01e53314ac28911944288b8b29689683284ca8a2ca5224e5e51d1170ea4b44c9728c85b4c2a329a8b083685923a574b38a54ccb097351445d354644cd6516156c1728ca9222615f44d172b48794f15f08754543034d3313e8b899a6a53c4646f41c45c5342b4a2a2e8986f28621d4700f236a8a32a525984e4a4a265e4ae813434d1345c299214cc8e9412044fc06f13e53a264ecb326a23628a34d3f05388a598850790a71d4428ca10a5aa3216528a5992107529cad07518741c814f429c514790a72d42d83c93613621c6f028c871d44c8b20ea3f81ec9b1041363a8852b414a0b6478a609a0b256a2e0791349b16a4082c89110a22e2ca1eca71e44e437824c791361651716a40869045ca7196a28b52a28c8ca06626451c6f099a4651ca09352e646cad93b31e2d82644295a14e32b4a27e51c998ad04cc51d17614368f22643aaca0d329c8993b2921bca51192d57903a91b20e1bc42af21231945b15a9e84e4650b29093e07b1c1244908ea4d41d49914623c4982d90a5c82e62a6bfa2e9988b8de2369d95724e0a9a2e26ab997719f18cb09574cc9f093a66a788bab61392324d41bcb94cc17299a264ec83abe159172a283c8692949aaa2056c6557cb990709a8b82149f1bc1e4ad51cb3434b1)))
(br 90
(k 10 24 0x4f421c5d86d07a3485114a92951036a4a2952913d1d41d4a693b2b4748891621121072ec319492542b64ccb1a5e21e9491b4f446d19093943494a704a91b29c8b11927c11a5344f94327a539d29a8329271122c51d025489a4a1d4af94e27a14e14e89a3229a92a3a41c4f4254a725e2fc589194d474877097a7a448838e913e45844c6513d12521c23244caca9a3289188ea26388399420711443292a23a5894e0ca918c18e64cc4594e5549d92725e46c4f43a8bf1564cc92a3a4d54706541c32c44cb12244f4594ad21cb193b1475342b45b27a41c424b09569289e9120434951909ea4a8784496212a9a9761351628c8950bb11a2fc97a4a948e92a53f024aa68368753a44491b162548955244691d028c9aa0e4244d53323a4bc53d232a48da7a1251494cca925e3a49191b575150a683b8a69523884692a9284c95a1760bb142518b48ad0e697a4a56515038a5e4e49d92911351499a3208d13f44d2512a2325693329c25e8c85d91512a5188a8ca9a8464b09765544a94728a41c465291494545691211a534b112513313e0daa48ad454574b13a51711b037892a7e46c9ea8e28e9c810aafa7e2b4b096724a8ea2609e9122f21755dd3d5241ad1913d10e1d4a90a504f5dc5753d13623d514fc379170ad12a4648b8e92fe4f827e2886b17f54d3d24a49ca08a31d2a7a465bc2261164488988653c44d3d1d228d472a2ad844cab22e03991209f544a91160eac8a265e49c84e55149ca791957c0be2ac47a26464a786f13ec384a8a3a268d8bb854abe4e4559194f42acc39d211e12a5448c8a910a10e2886b2be1523aa7e27ca78558449492fe1368ca7e9e88b9d291a660870f64486306d14e17d2311a2649c9352e63987b13e41d3f1352fc3169186b2268d88d85748748c1ec9ca2616c9511314e51821d3f32c2241bc952bc4ec54c8b85b2aa4ecab94717e8d88da825141ac6582bc4a88627c2f84784492a12a4d8d60d6a684a8438d6658a48ae9f85345f1595e44789f29e2ea8b94e28e1d253a829188da6a2768381ed7905394623c4508116c16cbc8451364a827c815352754417ea994f0a4aa206511232c750cb112318950c38d6438a495f5753f48c28e91a7627e2be5745494506f21d2308729a8e95b44c2be236ca94d2b64ed1d55c18c51a6a41d3d09511e19c3782545385b4fc2548f1450823385389e10e3184494a14e2925f85f8b653c3784f13f04289a4391e548d614e11229c4785b2a429c4508f18c408e60450bf14e398ca0d21ac630650d41cc4127c065a469f89e27c9b4ccb10928919465cc9e88baa6a8933226023ae62ad132b223a9e855a724649a93b0bb8870412955108e8415448f13226c4f427961564226bba8e0c6244208bb91e0b64d92a1322a25649e8862f84d89508f23a51c8927a5889e8a38bbaa28989b29e1f8a48b14cd234fc02253f5853324a1bc6fa264f49a93b13d2a203f2c22c2a893d44c4d82684489e17c951329f844a66918aa2e68397686812543c8716244d630999674944951722c41c4eca3aea8688689991628e898ad2328e857c4f5230af891b2eb393d27656d1d4346256125213693889aaa1629a89ea8614e2c49a84d8b115265847a268c843a0e19748c89a4a24a4d456832ea99572769285f17744d330ad56c18c572fc494e94fcd9)
(br 86
(k 9 21 0x8391314315541c1651311248832a322128e89992d05913913d4646508c8b652922224294a282292a1d48d0912645fa1a0a61540ca05729c52a1ab2829aaa264848552443a8f22124340a51911242857d174544f81662beb6a6656caaa5a13e51455459a3a8c8b0a4209f4854711350c4cd0711920444c5152d2129e94913b1270a888987e40a7e05b1d49f29c83889852a9217c224930a527c123115450fe13e52aa28b88b8295170c624d330a727c9e859504266af95756d0d14922e8a9a61271a624434d1724643c1231d46b11a59cad95122643c8b9529282a28991945c4a88989348414e8b9a62e20d6c194d22629c5f93b24254a6611624c8d8950750791a62445153d2265392506b254590a70b424c99853a7a1d44a89994a218928998ea1165289912a2fc7f0538450b615c8b17e1ec0b622c3894e468a52150d089a2e51c4a8498c6a8e2545f849a7a0791d43d8bf2150d09541c8913324e4bc9d85111a4242549792145c22e3a87f22c998af0d6244698934841c88b8a210f484bf11a22e53a4a10748428a7a8a8245252264249e92d1132bce30719224f48a9625c89f8bf0bf2be898991c608ea469f99b2fe5bc4f90f1872a64fc44c4fc28aee27e8391613e9d97e92817ea994149456d1724617e9d93928e44ca2a4227e09f0852fc514942d90f09fa4a9195f0a751d3d053a324f4ad84855f44c4c96213f08b05311322dc54cc2347b2aea2987099aba534a288e95d28a4f465032b0e938855942663a89932abc890aaa09f23a132a997e23a919214944f4a29252ce23489836962264a7434d91330b12a21521a6538954cd0d0d34f429c8b12747407f1652a5494cc9391d25a27c5993d12713341c8ba428a8a795e364e9)
(k 10 31 0x46a26af95328e4ec9791712a00b69e8b30ca288870b31122291d29c1041bc2c89c94ea2837a3a05b45c45ca72440823789109222e5390a0f6ac96214929d2511709194e28a8b89ea266085fa4a71871871835a2e91844a262ac499252bc144719460510a71e5232664f44481b9625cc5597614523a1a41d4a70b309116c2446f45c5f96227a0dea88a2494a91be14e45858838cc114e44c6f11d2a41bd591761e42888e8e32b25f83225e44d1626548e8893045f9590b40ca2686f1c62fc5506f1a4559320a74cc589d222e18237c45a660dea78bf27a5c92a3642665388b844c8909a518af02488a23c438990911b456c891669a84495220e29c7188b8824644790a0a31e40a82528a1641a62bc8ca8a1324288f11414ca95945d429cd315e23c28c8e821d591126984fc9ea3a5489eb52b2821d656042a4ac8e923226c2cc852442769394111945c8da6a0de23c410a90d30a69529f94e26604528d5145c2be698de264102518ce0b22244c9194b451caf514650429461042d8cb044c9fa8e539522bc4889b11e3a82d8b32362bc2292a58844c5387f4cc448852b226a23c51c34d1b014c790d63aa4625a2a94526a464a70b32246fa7a25427a368931322444fc6995f2ccb12e444c23c4a88a1bc32c4a8ea28a9a823a0e5d8a284d926016841194b33024744748f2c42721948e96244828c4d2ec0beb6a6a0ca928514998bb0b424c898aa4f44cda90bb24a2082c441176c089e97938c132998e30824f445925474951132e4c1038a26276439231332a49a8a317219626cae8b92c4d92350d04d48391a212024d254bcb3ac68b89294648caa89a96624a90844a862660d29284526a134b6a9207548422d352661169786b23648d3d084a864f42351738c24ce92e4408184468bf13326a9ea0e26a4a49ea120debe8b189326650c7493d4b45395d23a5892a8a81222a2538899760f22bc4889b0204872f24484489f2cc269a626a5d8488bb16d172c42244f86f1172bc53844ca70b145c9d91b2465c8578a31045f8bb0bf14e7187751c16613e4fd132cc2048708910e5389397e1ac0de5389a6988f136588df12122c1e4bb4cd0d045c06d1e57904494e9c9a61124e4a30695642242cc9c9222fc37a8e868488a338c51caf2c4650e20bb032a2e488489c629cb12542c4a12860a70328691e429c4490a0bf4cc194b311e1ec91172868a895e2925196221a5d8991168c84cc598a313f1332e4ad92734cb113222d07013444c21c4789a2989505f88f0a41d81353311e46c9092344c46c8baba2546f14912a12a8b81ac8f1343ca9e11722414c4d0448de2ba29a92a0a1a5887128601bc4384397e8689a0ec899628c9521211d5252520654341e4434bb23a50c1e45da4a29e54892a0e4a886a3209b45ca1037927254979350794b45451d0c250caa8b683092a474868c7b1a5952510d464554a138c45c5492d0ca94825453448c8729c1bc549392321e51729212a4643c835ace228408a614e1a86908b92a208d293b14e0fc318228a763c465791390daa689a27238c9197317e50513434b11252e4c1018c9514650434c524751628b89a9332cc575212e41b555051d2722caa96721e48c1ed1725e23496a4a06b12523427c752e48e95222e71a2a22e0539624851527e4d4a98da2240a906b41d35454255292a64fc8d08b8269a629c3c88b4cc9d9132424949a8b94342c51d3a42be13b1bc879234946511323414e34e92a3a2688ea6a53449c16d3f3a416cb9364a5))))
(br 88
(br 102
(br 134
(k 10 20 0x498c14cc4cca386f29c9183d85389f24c19cb30ad0be2cc5b08528d1715125a5583784294e20c558971d413e24d3f48419cb50790a7b1e45c53c6f11445c2296a54c9f29e32c418a312e272544990992d455af216a11ea78830b51f45c8cb16c28c418930932ac4b96628a2945a84b91e0852cc2d8f211e60a6613f2652115b0b5644b085991b0fa13e8d8b529e3e91707d41c6911b1241d4595244e4cb095ac623c65883041b221145aa724c8d90b30214ab53c2f02f1bca093306f10429899a7a2828d92b2e53518c29453c41ca3a76a2837aca0ea23e4ad3b4d411419c3c8ea4c9390fa5fc5189728226452aa226648ca721c2fe4fc871734eca79830dea9814a3c8a48b24d49c8b9132a885cc349875449c8b911c428a88de8b84389a92654c8b92312ebd84ac2e51f22e9a8a50a51956d05446545c304992766541bc4f88512353c8b88b94e1ec45c6551431e4c9174d445c45cad2765285389911e25c1ec632421bc27c831464d47549c2444c83694105b2b41f53511429c14e2c93e25c5193511e0c63e8ea0a719c2e46f27e4283c9392461335e410e5388f1262455932c5145f10a1a4898659b2328a48bc83d95a4e4a494e52abe3f8a993f1724e4b688e8b9063afe2647183c9892ba2b51709f25c455144f45151f1c6558478368fa2e4ab18e428164ab0a40ab19c7d2cc0fa4783e1321985151729e2448d88a0f44f48d92e10a2765c8b69a8bc829c2762d93e3c89706394e32c5992613e42a8a3284789109a93e3e96a172246ba8830b625c4786081b51705b32c6393b10607932cb696632829c650cb2b42be598fa2282287910e4ca8a0b62663e88312e9a83c8538328f22764193e19c7502906f0f6538832947f0ab2ba13f58cbba3e4ac21432c12cb3156af9834cc133256af94e4982949eb0a27e13f21c5ad3329e4f8c751427c428c75d52309a8ad0cb24c48a662c24d5952f22942cd754ec0fa47cab13f0ce2445289718e9d96a14e2a25189f11f2e45d85c98e18e27d330528da0a55449f2b428a3293b26a53c4ccb92cc71a2e2389e93b0e316d4cc9e88fa9e4281d43518238ca8a92106ca83a827c7558c525a50d95b40648308f12e2d83e96621c24c4c8a306123c23d171662ae5684289914625cb91154511705f2ba25ca78835146514f27a13f2362681bc9f1563e8238992e53311f27e8ba6a04d4cc1bc831c65280b6a48fa2642086514923cb50488652d4cb18d1901bc752be102b686516a3183694e09e55cae87f13347ca090e0ea4c8a98b58991c610c399532461ed5f03c84f4870c61bc6526aaf9964f81ec3c8da20421c0fca71662365b45b19429d3507f0e327c7515f1331bc645452e64d55b09f2d434a4644d0ba1e446c999411d43e852a6a04d1d42b4a50d41b49996aa4a2e040a7ec187f13e1d416d1f34e418af8438da082408b30c61f44c93524c16a232268320ce244391021e41d45913516a27c9915a5593613629213e4d4c28ea194292919412a241cb58e322649d4510a3e8b287d26a5ac6108fa762564ec568a50de25c811660792cabc93908fa6a2b4529572369d89593f54c4ec428de27657cc127c21c32d3b2be918a48ad12610a1bc8385324216c2f8871263e85d17226cab4cc54c55c4fc9388fb125743988503f1f407e3f85f0e65693e13e3782143f19659abe0dac1815a4fabe5acca98324649847cb30854fc2c85693e5594e021c751f55109f29429c4995a244524a286b1852b4851511492b4359592040f652875151194268812da4d8b90852fe29227ea8a8a4d45cc9f959292af96606726a26a95ac644c918a48b94ec2c6a295f2ba4d53304fafe18c5fcb315614c4da7e8f80da21460a92664c48f223e41cb904d95a2e4590ca2464b493ab2b28e345cd3)
(br 140
(k 10 22 0x294bb15a2844789b0be44c5189719631949093050b4a5292b32a22e9a93b28a3692f15613f2726144c93315a1f4450621646c8a488b8a72de2f2cc9494fc9d80da3ea7e0d29c8911322525093b2d41bc32a3684511e32aa22b4a7106524a507d3654d1c647c1b23e891046c4794e2d4518ea32c378a15d45680c4228b50da9f93b194525334f429a3e84e47d4f53f25645c938d914d5d585032a3ea7e9e96a5b4534a114a15329a195854b45690a2ae47ca786d2922be48c9d8428fa1132aeae907079106658654cb13d5acabb0a308b19a60da2768f95115d54c9e899b0abf8b995d1736146c8f627621463c53ad657c29c2acad0fa4ec611631ec0a4b55253f16d13313b21c2e89988a2662da922fe625ad17f0a758c698359468f814abfa6653c4cd3f5745b4a49531a653cbf96b23e28d6f1c607d2c6a486515d35ab694f4a46ca2ea281791658529cae89914206c95123e4394d4fd45038c7b1949793b15a5286f0ae8ca5aa3a1334f4304a716d0314a49907a1741d44509912e45c4786a0ba4888f93f31e29229c0da438ae14ec79561461e8b18b58e32146f0a4a3e4ccb5097a3e16a4394f20e4185188f2664a42648331e2282e6a993b46c8b92b1c6a68fa14e264cb13322e3647188b8a347cb914a9a93e25223e3283510a294378428a50c231854ca724c2a63e88514a1bc871354ec0ca53c574a9abe2954513b214185351c69986083e91f1424283e8c110a2e535145142214a3085087544ad0538851f4508b915a9689984ed1f5b49f94f11f214650518ca226568a726a52a2e1222ea1a646c9e85328a4751f2f228449d331c64285915a5596610a26650822ed69725246d23a4b42855d0a10d625c9d87913e2c809312ed683d94e368a111e0ce2855d10a53d451940d68b95313e24665847d5f0f611f57ca72463288b89686b27e25ac4a6642814c538f25442c87b0ca4b81731148ba66a293222620c8baf219623ec7abac28039574430990723389728425c4711a5a82ea5c90a4b40e64294216455019d6d47cb795325e0aec284d27a38d3504746509a5b4a292d5741c63288a1e45346d0ce41ca4935166214a513322e0cea488f2ba0da1e4515491224b41494a2929e8992b4c7)
(k 10 22 0x38c5449f11e11ebf88a03c9490634e5850da699431b20d3115752144d84f96a059102a288f9662ac9585523409f41c591c613e95846d4925634827c948a71a42c8e32cd3505a8aa09f4a425ead87f1642685b1969a95107f1a4468ea0ab0fe27a46829a4e2643298e12659828e9fa7a0d34f4a789b5245189913f4744f452a428f81e41d053a7a328a52ba0d34f4428a523a28aa4a3e2922e8b513f1a63d89991e2644bc9b27c14c5284fa8a18527a266a2a922864cd211bc10e599211f44fcb505518e4c84fa5a8382942154516a83a2e13330a8b851cc291b2b64f90a4a54911a31cce94e264076c286d1f429c650c72d421c5e57516a9e92d0b54752b2840875144509ca2627a8f94313d1591144fcd91320f236561514183614608b229d491fc0630e43ca863648502923c8d908e428e320ea689916120e2652d0194591b22651329e50c8384c9390f236463139133524b594329e41ca089908bada6145b44c88a3f87223e214475152712122e38c8392b26c27c6147d14e25c45c2661c96525629c9e96d21490a720fa2c8538594a69072569ca2e0f2428ca264d30a729a14e21d3d0c6226284a791f45c11351c9991f242938504c750c6c84ac2291f052a49a64280da18e29aca9ea3a264550792ca1f432cbf9515e41a61e517165484538972560b1a264fc8393d242a297d2ba53429a699070a74f49381b8610e329c595943e93e28a49c23c6327a63a923644c8ea09992b05211ca19075242995105991747c8393951479051d494aca89435e414505347c89a9213e538f25e56501d913133534790ca93e0fe8991f29d6d25a57414e3ca3a364a52b40b211eae9490b334d3d24e2644bc13f20e47c7f25e50c69a7aaf8236a490a234ae85524227cab13220e8baca2662f29397b1a654445c99a0e0a0a2646d654f471855a862a25243ea56a684f96508d1a68b8ab17927a34c96a5638c13e09f1ec378ea2aca725e0a61bd3304b4755e51713289844c57d3d12b48c9789ea866389992b1c62424ad3d2cc09198e90a865b49388b9669682acb325a6990ac285d48b89f57c28e899330655448faca09f96647c851264bc2a87534d9503aa2629e4846394327a45c598c638c50c2429388e45d1f14d12648c9d95d22e18e8f833a922645248b8d2a423a8fe30a38c9f94f1132ccb68c2a0e47c41d1723411f2cc9f90a4849192f22e166228931321d4d35142921354f0a31f4b996d09314e5249987d22e13e2d8d34ac10a34cb324219c5189f0a74ac47c754f44bc598a6156a182ac8b92225c5187b03f8fa1bc9993e13e4cc9c932838e34d4b9)))
(br 134
(br 90
(k 9 23 0x3e88f8bf8de2244d0e62048b84923c4fc992a42646d0890fa1125195b18c11e5492a0a72922945146d1468c9822922929a8a757c2322a446423a47d5d1321b41f952a897612a4b8a715e1588b813cc114d48c6d12a0be9972665052325645d511b2d1823a4a85da9291b6a12a52591151182ad845c6d29c5593611e2544da4e05d8a71472a251a2e1469d897156368519021824a8a6a4e23e548af11c264515192924f84a8239022324aca995f2a20ac2391328e43852420ce9464464630953049f06093e18c419360b62a22369990e57c21d530de1323a49f04d51b23a44caf95121c3a43e93e218645471d2086bf89a9275254d046ce9112a4816c27c2b46c21c8d89709e0643782b0c4a692720c0c4bb4eca92fc264062548810f61b53f0ce1466085486711d26413c7b04f3043792a0c49765651756c2551b040a2e57812a5d86312e8f95f0224a92ec8f15e8985f14e46821c950c623c4084a8a312b23d3b095a7e2bc9b24e1b223e3649b08f49c4082053f24e4cc4c88d09a2be36a3291858cafa4606348d3f013631a7e9183f0ae41c378865499615648ca68918bc98232d470249121049c8a528a5648385e43108930465846945265270a512aa48e90469123a4a4872a884481120f91a03e31a7e304218af2c6bd832c32c73234b19230c65255f11d1233a42ad394f44f48e827d334fc9c91706b2e645c4ba762765d92b24e04f8975148e9061735148eafe112538658d252429ca554458c19641a461969998f15f60c32c2444f89920ca48974ed1f4644cc4fc4cd490ca3184712a28a2548d13329c0c68f8c1a2eb184181ad1f21ccb4d420c478cb13312a0bc4484f97e0fc538cb08523d3f0cb49c2669f9761d20924795914f0b423ccb0831a452aa213e21c448854f401f26414c854fd1f2a4c7)
(br 86
(k 10 25 0xec4a84cc25c2ec5b18210e5f88a25421ca788fb1e18e998ea0b61e5170950cb1b23a93622ea691d0c4881302254890c222eac8308f2264b08d92354508109683131c8f8ea26c234ac8b91b202c91a4c92d0c25d89725426c608ca07507560d230a292a5cc5ca2e46c664aca3a17296845c748991b2a28d4ab2228748d91947f594132525450751f41fd1d1721124aaaaa88089234bb08d12e0b65989f1e4184bf09728c176a491311331c631260971b4b906d11a6083043b1d229c9b544a510a13e0aa853a8a3f9464cc3189912a658ab07910e1944c81e4298f647845ccb27a214a748c998e30d61cc264872344cc2647927c5245c8c612a5581ac9f05b11a38c7b1560dc298630c22398e12a4d84f9b21321491840fe918ab29cc70b918c3389b25c12a2351708713e658658c62145289b2cc11a8b9491124ec4992308218910a3f9390ca12a468795144e51d02d8c894e5244291f09f0a4898f25298207b1843e8b32fd5f09507b2fc2e45392e1224c86c99645c2ac1e4470ca2344b9461565985593f06307944c9d93e1ec918e314729e9684ec990992ac99848c8f0a70c62d8b31568b83f93e22e0a845c310f244c9984622e29c3d8ab0fc05945c5b1235e459859a6630853996a898e06529c3e88d0310470fc3e8718f68b823d5f24653c4f8c6112498a4a762fcc149c17c4b46095529c5f8bb15532c22e638c165449cc695d25a2fc5d8992a2ac8598fa1763a842821533594b9074a660ea0fa22a9210a4ccb902d9822666394e04529ccb02292e2ec9906394e644a48ab0f22cc518b91670ea428499768b832c48c47d1729cc112e2648e8d90cb12326429d1731c3e8caa2807ea894e28c498b91222cc13e998b327625c4387b246638bf02905b45c5c97652a3227e27e46c9594e236a090702f9262f24f8ab060d272ce56491a8a06d304449130a731c4994a18e5ca2e2fc14e1664486d1d22e4a513f5955d06114e10222a8204687f29c9f85313e14a3098e276658bf1551f4755440f22f84f8b309b0cb27c59a8a5e4558851f410a1f8ab29c2baaf93b19416629d591595245c89db060854fd1345c22e2465398e2042244b8da14e5c8539960fe3e8ea8f8558971262e4368b316305f2145589704531c4d94d166a288b89306b0fe63881166d281b49365421445ca716610a4989b156b2815d170c624c6517e0b31f40fabf94d5143085ad4545c5348baca4f8a489b12e2fc55c8993e56c15c4f94e24c45cb929414a3f82d93e18e5c89713632c754ccd3)
(br 82
(k 10 19 0x959521b451847cd32cc47cbb11328e2a4c10a91829180fa5d8c70a63d83a8630bb1823e83046f51d232ca2467195b07d1663041f4b927c18e378bf0c12ec1829188314c450638c624248d3b13e30a9e0c724cb3875047c7d57c9d93e534182a389f21c292608b954c31d230b903aa8e3e97623e51d6508388394f5b5831592e42fcac92d172cf891ace0de4ec5306f56c1763e9230ce1ec60a26a8821cb318e27c3496107d07f51d491491e427d5b1854103e85b0b5a924083f2fc1b84503f0bb23e14da502941d4907d0ec1243e92a0fa34c3053534a23c83083a3e3a54521d3b0b957c0c64d96709e0a6638bb48c09a4393f1761fc4d92354c5f8e91822342290e254308b90e925c9184397617e59a8e0fa17634c638fe18e276608b91a65451f13b23c9311312a09d966428fa2e49f0951470b349c64d2b17e2768fb2218217e8d8c7256c189d860a463385ca4244c4849f031a461222a49f23c27c4b9531532de49890a8e838de998a68608c70d310608e3d89110a2e47487d1364f87e0748b95342d48c27e34c7486f5443f8e323e51c4788511a244870c713e21c8c8d31d4a70519361128c8498fe2260ce4b4a32340fe408b611a2246f07b11a4a820c0fa3f88c9064f9460f64686f2e41fc1fd5f0c69da3e5983f90e5bc7194624c3d9a63a41724cc408e334c8513f17629c3789f0bb2244a92207f23e5d9520f61bcaf11e15226a0924d89529e27671a920c6124410a91942a4248548d229249c4d1a619446ace1492a5130f20d2524aea7215213b48c9591f26a49d83704194614810195512ce093544a71b44f8f225434c2908203c8da5388f12a57420941124a484d5e41b429d5d053afe68c8136a2661f4b2879524d684f94967d19054a3e1bc4fc38c418de2143389c946268418fe2bc2727194e14629c8f02a5734ec554e31f40924e5670f21ec478534814ec9f0a926a4e495644c105392627c488850498269c6539736444385fc6b28e5989506b17283847c751c61944a95167c1344a9822ba38c38d911732663591e2242a20f22cd331c6af81ec958b6305470718f6cd84ad5d13b4cc1ed471bc0f6ae92b12b64cb599f0ce91829dcb12767cae9a60338b618223c4524c224870952cc3dae6c18224530850fc338c18d62cca886512a13f266a88e323d1331d17)
(br 74
(k 10 22 0x4da3e4fc2fca90a94f426cd913d152a381647f1b20b254aa21762e4748a912b3648d09f1360b947c46871a4e558c705f8de5989a8ab2ec0fe4f88a0bb1fc31c8d15226d2309187d4ec4f85247d514c153c3043647d0632ec32a3e8609362ac74aba3085f83788354423aae843843a3e2bc8d8a78af48c558b35d44b483aca468afaaa17eca89c84fa561062fcbd8ab4fc9b0d949c46c2a29588917e3f82252d27e06225a338ab06731c3f85595eba844b4a38c8d0c117e2465d936bc88387b4d42bec892111d5847485992153ca9019d391752ca2a55147c968718a948c235070b311a93814f3052751c5d867246318ae8bb26c2cc5589f1368d81788717e3f8d95ac990a492224c21c690c72ac4ed6d0a94745c82ccc12722444985b4c1122de8b90439962e46d25a3e89387f0611723187d27c2720da3eada11d23643ac24b44b4691722ac2144516110ed288fac64c849851c872c63284f25a2ac584d48b1b224c84d8b916310e4c83f85ab68c1991083a92b686506505960c6c882474610873062fc41c49ada27c558fa15274a8a1d215f21c8f8751569a8448b92341721828391a11a8e8438fe484349320de2345245c8c6238544ab0b3305270a9843a466087315625c488919762fc9b0438b185a46cd4932484132d48e92428e8658d2244a959441c4789c95f0c124c7f07f27c558598ab1b24846393209921c598ae98e18eb18cb11b1bc4ec8e982548608ab26c30441c9349d954cc242196468638ca4c81785a11c2d81947b0cb1bc4f8ea21c0fe438991525988e84c843a4610ea38de3223282a4870b4c107b25c5594e11a12647867264478ae18c8308f4ac3d8ab0c18fa0bc95a6a04123c5b04f11cbb048c3d91a5d8830de5cc7f2be49c48c9b0bb2cc0fe1c63785e0b48d97315d2364d826c7d41c164651391326052b1392242245955126a6a4a393906a5476244d9915141350a54552441304348a28af0a72a44d45b0ca152238ab2140de5c87f13649c9109c85a272a289582d6c9a3e9c93f12d4cd5f2920822445c88d4d430458d0715e53c9192b14547ca9060ad64fc2347b49c2641ec3284123407b0b5751240682484a18411a4c8da28a6084c88f2565483d87f41d5131d17)
(k 10 19 0xb30da06d22e5c8e323e698e90ca2bc0f25987182bd4709a4983c9662aca72e61a62bc830e307951c438d66386391723c474c10b91190c714d32d1d25a2444289b112112544b916621c9915104186f1342c88f112638488719663295b1828b83c8599a62242c85652d0a3a7e0ea96a4622e9c8478e349c0eaa38b34acc70911526594e1912a410e54af62ac4893d23649c6992d1723eaea0838a6a321044d31c60822eac85d9522c91d09a224a08af83d9122648b97314753c8398e196698749223a81a6538cb12e2ec6d28214e27a2247512d10a4651701d24cc70ab18e2c82f91b2ccb908718e8ea7e23a9e96d08e8ce4fc8da6650432c8ba5a10ed4863b020ce0de0ce4389332c8d92203e31c8b9662b2362548e934c06a464c7104608cab283a93d0a68a315e34c7514d31c40a2e0c72e460c23c190c653c7522e1364cd4d48c1ec4b93b07194e428b632214e5c9661662ec658c121c30458c3e8b91d45988709429c6c4b90822cc3092622e2fe21cb313656c8988b95e16665828c598af3043daa60cb1125185993f25a4c8d915225d47047d3b21c1b86f15e05a5482f94e6380b68fa2e1f4539a61a628c6385391316c599261961961d45b0cb21c26465a7608f21cc704798e53d170cb5352319427e4ec2da9d8afa7253cb9aea22e21d1314704ca2e32d3b0ea53c9fb0628e9ea3e0b086f2ce23d3b60c2ec5389c91924cb3a2e0b92a28994f20ea38b0a7a9986253329e1130fcac9672b68b89728e3652d0c11a6694226638a717234d1713332d270d90ae89723c20ca71732e4a384b8e3214c70bb1b4518d308930451c8f86d32c2ec8b8d90de34c609029188a15234c20c8398e09a59956a282d8b32c61471963648c9915ac8715168c47ca09191b2c388d88ca0e4acb69af33e28a8f847abe0c6172d289fac625a5994d24d33051c2656d60cc8ad64f47b0c727e46ca702cd330b958ca69261d4a38b790e264c3899a7e2bc49ca71332821d44cad6a985c93d53c2644787520e29c5991b10a0351b43a9725589d95b09c8c723246d832e62cc6990617c31ca70a89a6cf88c9821475144c87d18256c5d88c8eac8821429c6d236694450992ccc8842b5a132cf857a9a5c851cc115621d6745d35)))))
(br 138
(k 10 26 0x6e4255931c21cc189317e0c22464cd0931c57c2ccd345d4912729c31c9d92f32c29cb90a8884a7a30e9989193350c7f08498e18eb691a26c4cd2725431c14e45cad10a3f89b0fa133136a496649c9f06388d574b513d09310a4bc8b92a54887810e9d8f6b685f90a5f48e82545b4cb10a2665ca92234d484a84a99654a7a27a51a6a25e50c999170f62ba1f48b83d9763383e95e0631632ad4324e45c15f31c6761c27c9b14504498e13e3c8be56c6582e8fa0f2538b934cad48413e5c8b508b97212a639351ec4d41e4598a91f45393310a09f2e4518a898e36ada07b2e48d01e4b35249789f2420fa5c85c94e5689aa3a5283e8a314e15231cb509193e2ec4b8c72e403f94e5c8b52942d4a11ec65818cb91264ec25a5c98e27c8e88116a2a485045cc72e48d15922e0de27c4984684788527629e51c60d6d2bc7d18c2c24687b45c9988b951424b90ea21c948b18ae83d83da8e32c4d90e29ca785a55d4bd4313e45c51c93843aa24984391713e59aaa2ba04513b4d4bb1f4d681f58f2422cc5d09d89d947174a790f5749a8aa8bb16a369960fa42a924a82d5910cb1a69789313e2cc12aa394d276a484aab21643c86595204aa8e2cc2552f4248912f16a31c8504496a4689797201bca960caf89a9724a8930951962d85a90e2c60a38f64a8cb21d0913b27c90854a9a152598318b529a4ec8504a859112ae9a9212469951f40f29194e4cd3d09f22e184a793d09f0c229a8b8954cc26617e5986993e3e8938a31a646d1752427c498952e4544ca85254316d48d830bb45c5c84791f17e53d550874f41849f0174bb17e4a82d8d3246524c716327d5f06313e97a1218e12334c9f03d98e8b94e56a561174d445c6d2b258c45c4aaa21451f5210558da848418378672545d92a34c5783f0a629e338a31966542e4891f4425690b92c634c2e4528fa42a920a5212112b292aaa81482c667c9515f484b38fa2fd490ca0bf254851740fa31d175342925c9422aabe8a696a0afa5e61c5593b2d653c5a92a09521c4f8b929a9a8d309f05d23c5195216a2cca690a29a63858d5f4853d058436a6a4ac6649a819c7f255172e42564a9095544ad3d4b427a958ab13b0954bc43a6a02bc4788a5356d2e51716a46812d64517564d483e912112aa93d14f09da4e1962cd2106131d410c74ac166698ab09310ea389f27649d335241f4b911718e19529aa489511a5989f04fa665592f424ad41c2ce2662929392d2b49d93d11a2668395d31c3e86594926618e23c8f90e5352b0a694e1f4b902da561a69987d2fc25441cc72cc2a241c2b44692d1725352b31d1712708d5741d4638a4a5654821cc71b45749512745c2a44d93e5a84a82e83b23a2d4448952a459917294e9)
(k 10 26 0x9544c8385c8e312a13318d3d2ba5455f0d34242143f90e156468468c71724c85c8b31c62348494128ee282aa2e21244c838bca7a58445c8492a26445117132328b0a9a099254838368af857c552a2244154595b4951fc45c9b0afa2e534d30d32e4063332b68e31724aaf2ca80a72e5791b22643eb0a38c839131d40311fcb922615d57c5ca66172bc899a9e28561089972ad8284a8a56b68a99134e4142b6a8ec28574b922614844c9f14e2ae44cc71e45845cb4a3644cce309992f6154309512f15145c3a8a1614449a50c28394a06153331c29cd32b21b4853a457445c5387b31c654b31b28c895844a7218e2cc9909f42451cc09d227a256639171512cc5e44ca8e21229ce91b44fc29ca892f31c45cb31172ec27e3aaf225ead84c9531720ca5989e98e1668d92f51d5d04f4a8a562128393b1fc29d271362647492a2b256d2114338d5515f14d1b2a991b24655c979552b616119f5b5513221195452f2ba5e4ac95729a56d33185504a3899a9e26644d3d0cda664f53f0b91a69088c92327e2cd430c709f2e44a8484995b451c6994f1595441648d1368b88ba324f45b418ebc8d9614cc93d5050714338c2a645c8995d31c4f89516674aca08704c25e07d28c99a5625ed28c118e58c1f51f52425e4ed2b56c31ca719119442458c7d32d3d13b12b21c4ac9f1560874ec2c69788494926643a56364225290439814ad470afa1230a948d927c31cab4f41a46646c84da126a44f8ab4f46d014a562a46a427d0925e2ad3d14920d55043a1246826c2d6a19532669e85d9522348707d10ec7a0e0d9163555951820634f5bd020d556545a5612668f84a52b6055d2546445f8548a993e2ec63a7a22e4682668bb222455d0c729c2765345298e2443e8ca1525342448932d192d42b26245c96d04a9331515b5170b34f445ca898e8988495959c56c9eaa6172908d94b42544bc8752429227c5c8c745c45ca905aa66b289494a2cc6c95127a8c8e30812328f827ac292728e639d2a286389789f16648c4fd1311f5b47d08f182538638ca16629c44cc70f62eca11551824a94104d44ed3f47d55031819643a8e13f2a24395350c28ea19594bc5cc9f5542a2aaa264cc95246958558a3a3e23e07d44ca921c2a55311f13654d792ce4d45e4918bc93e13e2a650c899233324cc32d79254ac90e10e9d8448ea95816ca9694a6835a8996718c959429e8328a10ab26657c4c88d091af22462ad1f1514ecb392b0a154c5d93d12f1954fd130cb0ce21460a6640811ea891f26621c8110acc82047b13235a448448cb574608da1964ad3531c27c2f8fa0da1063285d8fa29c518276918ca659528c96a1830955b4aa98e4bc16c53828e848522648704c92a4ec938a31a64bc3189305b0538cb51d7923e4f84fa9a0a659aaa0c11a6848791b2428c28610fa2cc4a8d92952b09502d8810892550929a332615791b295853aca5153d027ccb10a2554714e1969e9331b290847c50d0918c2652b14e4bc5852711a71847d6d28a54431c918951561565993f242a180fa9991a9e8a70a8863a7250c9093d51c25c932462b23655f27e3f81e47f5542ac9784fc959212644293e28a4083c8992cc9c9a689827d5d0a88b2891a3e4cd5d2644298e0da59831d6520413f47c9925616c264b3184226598fa0ae98224c558854fc698a689f0552ac998a531ca704cc9f09f2cd651564ec4ec5336a6541669993f32a4287d665192b455c2fd3314a49c6591f3a51d))))
(k 10 30 0x9e81f5350512542e8a3266af94d15526a9d84cc9547cb294524e05113d1a4568750ad23437c4686f4ec4cca7a9a958ab22e49c25e5692350c1561344693309f11a3e8df2544cc5588d09f4bc286978a322c57c2ad2f11a1f4938f612f27d3b07d48c25490a2e56a3e8a847c4f13b28c9988d0a32b4919172262548501bc3e90926a1d52b2544f51525e27a2fc908a32b6554ab22e4652d04888991a1fc22e8a952568690de15624e07ea195a3d856aca15a23475049c338a713cad15e1bc1f8972152502e9512b42687d25a34c2b52723213e44c8d26a214930af2da4d4428a79352760854bc90a56aa91915a2a2519132ca5143a9325c91d04d0c22fc246b29552564ec9a9392f22f2a892a8684cca3a3a50c898652f212b4b4ad28a4d4a4808e5a4aa94169c93a5e44c5f97b08ca5a1b47507d6d4a782fc89af62541348e832a323a94f6845e4ad020a8ac685f927595250290652aa4b57923252420c21d670c284a1942094544ca4aa2146b285789b09328c950572c61ac3187b16324c9d89a30647c4949d95f292439132fd0d0ad0bf49499856ace5642b4938894bc2b24bcad09450d55097a564b4b294307f5548caa224a2ba8ba8a25e268a8a6a2b237c5d422d5928c22caca2e12b28d6707b48c2aa2551f09f494958238d325a51a5e23e4ac1f5252fc0e28f827d2f22e9289797e21458c9594635a2a01f9a6aea265c88b91f24a5994a08f94a4992d02341d4529525cc0e28f8ee0a50995151f2b45449f13325413e56a4213315e27c8d4f4b916615124a2643a8852a4c724d0d00af4fd1d0d21eca522e2346988b13e2551f1fc5d414c851520e62ac11a86a8e4f44f83a89f1325c863aaa21a5795a17246d350a924e4a8a7a4a2ae8e8a10ad2944349e96628e6594e13d09f09f47c939192869a845c569722a5331170a551c9e919494a71330ab4d49291324e638bf1325a82122928b93e244234a70b28b691a2b49523a27ca931c5284984994d0950ea5347b133594a527a0511ec958c71520ccad12509309351d1715615222d350932cc22c9527a28e6384a8ea468938ae91724a29c3a83d0a31b4a501d52b52449d3b2b49e93e5c823ab284fa9e57459925294494b92fc0c724cb932c27c0fa4f87b0c61b44688f14622c56846c9f24649499a2e31cb911b4ac27c574c727a26c23e9a91a1494d493a2e5384f90e14e2345494a27a1271d4549ad27a5c89b2ca0c62948d10e358578c226a4488d8a894a574638b32fc6596a8a85f49f23e5745293d0ab27a53899196949d22ba53c9184d55d29a5a8bb15a4f48e90d17e6c82643c8ea1325156512a11714548495a3e494a684d499a3e27c95a1a13e9e8951270a29162656534c8e95125645d1f12a1024f88f0939022647f2b45249b12522e50926022a921351f099514a694a09f47c3b92727a65840828c56a1a4c97e0a123cc716612724d2916a09f4949e84a9661c42a84a8fe10a4d89395a07f4942a9072942cc8709f27a26cc497b10e28a938712d424a3fa8609f2d44ad352864689189fa5624283951286294993647184cc5689b11a23c0f28f8ee38c4a9261844f8b317e26a6392916a558c117629ccd)))
(br 139
(br 135
(k 10 23 0x165314ad84e84e9622c25e48d454a9a5e08d14a8a95a334595292da1828e9390a30b92cc8e8b518a564669390a598a33529212a68a8a3612f28c6694508e99a51424c5994294894857a364bc8ea6a2b45c82c69784692f28c90a6a26a669552722c64bd292b605c99a4992312911a51921534c515b1425ac9d85aa524751508d26a2768e9413653114d0810a55241e48d272628990b94d48e829256ca310e1ac28d8112a1365396a22a5489314b01dca3306c492365c4a8c1a5e504a98a589553cc5065c771366299a9484a4979422522d6a693514b25291a9215b6049316160cbb02744aa525a8534a313694894a4654c3d96a5b4468a523a508284bb2b45249787929e0f2568489830c5a922b6498918a654d4b1dc58c4991629243856c5354f0d626c6911a0eeb097928c09d1a52909d1e45288d2c25e4951372a648d393142041e4a548454c4a98515a1270a6628d21631026295317660c4c8ee135524bc90a2cccd594614dd8dd8348a516ac293752c2944c94926a4a41dc69102668484a515a15b52c4ca3ad48ad89fa924e4a886683b8e62b54b65cb09b2928a281464694913708d091274c1a4a29ca294a28aa68a29626296d59405955d3148d07716a50852c91274b6a4a0b3153525252945254515218a608b1058a6a26a498af142162a2a9a94814ab2a4a2e4589592b410215e5a8c11665cc49a524ec56a3a0ee0d29292f112668a5892935534a886685296518a2d443a4a9484ed4d474294b996526a65cc5ad64e407952cbc9494952117926e29a9a962584d94642923b84a9262b4ac8af11b0a34ec28caf1720a34ec57a6e5fcb585b0af5340caa694924c23a2bc950954d4a294d584b10baa4a12752cbaa9a5645c91b56c594cd05ca9a162126d79992fa5c4b689c8b91612c492b06a889b89dab6a08544b1282535490918a4a369a83491b294589531260a9a4a5284a9625d561125282464c494908d16251a9ab298a1352d4a6854cb111911613614c3592607948c8d8b62a64642949aa4a46c6911b4256514956cc517653853c4ec2be9aa92918930b92cd4d14d58460d412ca8aa1a5b92b)
(br 91
(br 134
(br 150
(k 9 22 0x28228e53913089a822822ce5294e6082e4898df4cc931250a5885594a50d32369aa2a2e20ca295412ec1351c425485454b9919132ac853899a825684d50704cc8da824d456a8e1d4a713908994a3b9252eccd1c610a5d4999892d648c28e8486b27246cd88cd856d532e6b38b3a66a0814b495412363b8a312a919132340531465754b1dc1e4998609724656506918c504a599a2364e466a6a2a62c2a58cd0b0acea0a461364e4b08ad15324454c51d731c451d235642bca0a265298a26674851c3a416d512b2328855fc194a292614753cb294b63c53d5b1fc719330c99371fd152cc278c50b21222948389a884aca5654f08d20e2f816c74ab22248397107c29e4284d0d23261fc6f28aa9853cd32e495010abc85b5651b0d341c41d4b1594e47484e4ac8fe29e51c9da0e3a42685b5fc58483a6a16127251c83a9e644898de368b9854cb31c69c98714b41c504e916b12610a608950c58b324c6994f41c272599070b234849d3911a2d85688991a748fe093aa254c2cd474e429659a0e37abe0e95645658915b4cc5cc999610953a565133272585411c69f8304264bb254274b90c64782545b0e611b34d271262fe5689398211b49c5fcb333423624d6120e3a49d12712751c99b2a33e42851d7114756451c49aca2a2ad8b0a66a98294890ca5185291515a5e4b927c0d32e4a392a2143c8a518a16c1fca391a454224a32bcb1)
(br 87
(k 8 18 0x5f1a624ca388d91328e4a84993626aad91a2f22a22924aa7256c8394d54c14a2d442961224205070c6534a32c43b83d8a509524c54c54c9515144c254a50a094d54452a465d84d946608e90d311a5c829a588379721c44485892a495510b151c3b8e927456806e3891a1ac3b94b01fc8d28c918ba18c2443b94b29448c810ac8a5a46a089194a1023182349322c24ca31e408d1149308d48c48d1b2c45044e4b994b2922e6525514dc5892314b4944955b44c2465881c48d12627491a6a2a64892a12a24a1463491929412528d351d452c254795642469a90212628d4d056a9a8985195908144c1dc8d0591952921dc811e5411132464d4b084aa3658aca628ac89b88115948d4104d9464689509b96a20446d234d4254931a6126568a903c8d3234b91d223611a9a92308128c254b92c515)
(br 164
(k 9 20 0x2a9821a427e4cca69821e49d0c5131274851122b44889c84ea2607190e32a8998a22652cb509d105410b51be518a906c53f22a5748da820825a9092b42745692a11b3145d99a3a48105aa36334918e917253493ab21090bb335650a345429e918933145481dc1dc6f5bc518348c553c6fb1214618a4cd4b19aa088a8cd27c7488a8a098a11e18a34b125941dc4093a2362e44e92a312504a9107334274a68518954549f1153a4754d40ae8ee2e4c55043147b0890a62b2236a093f29644cc51a4a8856c772a25d8448ad27c29e16c44a8e1dc28c4d88b0de29a558228791be2ac3786304554c770c10d25044fd7f16c296918a319a0de3b8f644cc50c1215650439824e4a68951d20a999a8d8a9a0e4e4a68e95bc3a489a7e22629c2d8ad12a14e6693e172314df4cc08759cac95d296a083b88511223ca58955941e41a46b2662d44a8d30b62145693e06b27c929d28a8608609132b23b9c6528bf9730b34cc49cd303695a3142b4951824643514b2fea78534a9a460ce1ac0c60de358fe52c5bc9f54c398718b69982b4a9a9a46444a6e4d42246294628a236518e34e418aa68529c61a6568a7a361a6b991913908a534534b558433452945305272142244fce314e1372540f84aa4e244510999a6272a295a04889d5352716c3c84ea2a13f0fe4888f2126285144d4c55c4cd07f28c9304f8f21bc4a86d0b30da1bc9d83f09a544d32e432a529392aa668e92c2a88a8aea574ac80b648a8e4a82048911325427c9b2b24fcb51355042e54d0e90da2a2ae8cd1072142a4952822a29aaca0b25346093a2c24d4a095d27e26a8dab62ca1721d47f03faca5543ab1265454c8384eb2a26c2d8b8afe4f8bf91e22634d3f0b52263a54d16514aa0834cb911e9a8b797f29a93a6613a29e1268392a14c4d88d91212a5a8e945412629816c8d9023d8369361723184896a1392d49505f28cc51a4b1)
(k 10 22 0x1092462e44a92728214d296b694126e585350305352545049d19a6155109c92a4785c8955e452c4749526ab789f92756c4e5550b90b123421cc111d3341a5950cd11a3287511d2541a6588ad93a16241ca916d33412a4f8a0ade41cb914d19a9fa6a99828c568fe4fc17c2044e8a31fd4106091a4785ac9f8be1463f85591e9a84e53f2a209117c5353f1b45448f2c20da608a98a341c0a64886d1641ec952c4c50c505f11e609c62b26f8928a305e54d0ba3293514d23453889145304b105c4795e48c9311222da1822fa0e2f223525314174750a5a0e314534751465649a8a688aa4a56441d352324e8c11325c8718c52b22b25889a89924a5c92a1514749891908d1620514cd132e417d0712a1152e44aa4a5684749a92a0be6280bea6abe112254539822beb796214e2246287e14d2c452c4d575304ac9130b12a53f01654d26a494a093a2e6254c11594c48f06523a4f8474992b561007d3323c194999150b32b4608fe27ce91be12a09b12a2965ccb9274448a0a26998a32b229a23a23abc9892e62e4a795949c9b88eac254c16646b32328891456246248dae62e484a6646413f2cd331332544785997256c51a0e5888388d08920e2c241d332c45c9251be498534a7262282534a2858a264c53323a204ad0a5972554a68a915a51c928a689a9629385ca6e4c429a41cb14cd150a2aea04d534b138c29628d4d08d1464dc8d94b494538518c12c25895921223624c609232c24953507511a458458771122e4ac91b5046f98a42826a15aa093146cbf9751695ac4c4c5214a885c89949474846d331d249c928a523a3b83b97666aca161049a725845aa961a6bf81347f1762724f9073344c53f4ccd798f29e12612a9988928e2cc5189d56c56454ccd14629a918bf8bb4cc34aa20b608f24d3f0de0b99662d53f0329662d57f08d23c51c919452b45f16d15a1d8a381fd512a69c84fd5146c8392a1232554f17f0a6a725e4acae653c254272b68d324c2354f0951a5515bc53c5cca8a9a12647a6e19a12a4e89308d214b91372c247493ab62fe272b685e49c92a14c8c82d89323c34cad172c885c99a1a6b394b0b311b254268bf9395cc5c95b1975356f4cc53c4e49526e5d9620b153c236a797229e44853cb90b12b44489996ab78a7a0e16741cac9755fc46c5ca4a8a85882053f0ad0792c44e9261261a48392a26a504528ee2d409d1356d04993a294589722991e13a17809128249ae61262995b4fc5f11616148c630ab14152d530a69395bcad8de19a1392344a95b23c9f8479622822c45f14b156b3a6628232613ab991e0fc9bb1e17611e1bc6b2e6544a396f2b6a78a30bb0b28f24645b0d210a16cb10cd122498299160710a0a463b8d654c428691231ec2349327411a498228b126e9195a16748c5893731e318504770ea116bf84491a08a5898f28c7f3153b))))
(br 131
(k 10 22 0x27e56d4b0de2eca514b5344c9b24d44a869a5224c1028987485793a14644d251132ed2910a2849d84289fa324a5331412526c8a591b2724248c95115f22694933534224b1089976232998d9252a296a03983093a0c24282343096656c9101f27cb115e22c2c44e9320732c44e94d1321323b8a508d22cb92b418cbb26a4a4608d94b4040ada5048d4c4b89591534844c41c4a7b5e226a09550af56c2be61d13242b6a520715cc9d89dada08d0eec8828c8d5b4930af08528cb94d413a578d911325e26d290a12e429a4d545464a514b1021b46f13628c28c1f06b5c4318319162962394a2422d8274a98a31e42e8750d22e44ec2e565235410a98de4bd29052913282b2850b024ec1dca32ac0ee51a6a928569292c449457535050a8a4d5290931464681bd2926a2144f16230e08d24d732a64ec2bd250930a54a56510a2c56d25422c15e57ca792f22d6713f25e9988981243791a465b915516d235090a322656c608ea23253c9b4a414f1c45c8ee18c929130771bc1b828c910b91465648999911315a1bc4d8a30d6b891a11e3692122d4d05c96d2c24648d0af9460f64a8ea9a85744942394f2264885057f2269890915d30ab68b6a6a15622c6d1592548d0d222808a2bc8d0de2da948ee18c2448993325e5944a44f2545105794650428c5586f11a3b86d03f946255930c6090acacd94b11a50453ca358c9785c87112a9982554b1168994a15e244b14b4c502991a5648c92126a2ec4d45649892f4ed330b2a6a589290d31254a42269288ca6a5d89a8a983325e0ba34a524484a4892c42c49a90aa4899848a6a534b191305c88d14a9993a03ba9a4d45c93a1724288912a4c809ea788f27e1fcb684e93e4a89993f13e74844a5e226468268b5a6a195191352ed291290ee2944d84594610a3185292a1554cc9787b0c69a98a166134ad88d13623c5c84490a172568c52c52d0a395b2964fd4d14724a54d291254ec13ea6a6628a9089294526411a98ab2266589b266898844902534928614b905997228d2525a4685949691a2049508115e4ec318b3126568a112503da9612d1fc3b88528c978998459a62784ea425c95512a172508a595a528448b927615f18c4d5334bc28c7b09503895f254a329a58c3b853019a5e2241193b0a623cb7a664683f8af3024cc81314274a68a68b511a50834a5a5b44b55509798a529650c5494a48a94a42d42a5491352e45693125a7482be568568bfa6656921252409350a4424890ad4b43689f524548508ca25a17c949d215f0de598b511a1943695b13e3a41713b1661a43b0933142cc252c484252d6747496104a3083503f95e2141aada12d3a48d09493a252b6ad22b25c4ad2541b42ca584952829688d12d07f12612a3793a598e905306f27d4d0952b4b92c515)
(k 10 28 0xb1a92146284548954944a4632d408c8d22bca31421cc4d96a5cd3704a8652d42997351c54cad1661fc2d4949374cc4989c9250931021469286326654c2a6654811461441fc5d0ea9ba5214618c15a31a6e4cca512a6281468e84fc3ca9aa592108d26e26e9481fc595b45691d2f26682da4dc9499aa6a6a8c8b906293515a4854d524ad82fe4644857327429c0f24698a23247471132668668a32d44846695aa693f4c429427e0fe29ca50de27cb30a504f8ee8e93a11d2b45489d16c27c7301b45c8f22989f1ed4b16f1421325693514123c54c6f13e908a689a83dafeb293f252628a596a14a0d29f94510a3289113f5044f94d26a2e58525218a1672749aa3a244194a546414a1c9370a5504c48512b42b49914b0ca5142d902668282b395b52cd798708e48cc78919375fc52c9bb5204fa963fb2e51a4a232146628a59211464d525584d91290458b928c28cb54dc4dc931664ccaaa2a15a08b314508b315b1943b89d24a5844a8ad2945484a9722640ad14aa58472fe929712b26c85c8a5182334504c54cc3648d15b1392b6584aa8a152c24a6caa24dc9793312a3051d14b51c94a260ad4e41735e53f15f19cb1866853a725249a866a6ea689f8cd16647456a8a585191725894f044ca558419452896a5e8c8891612549881654b54d2a29b9212825849c9312b415a1563ba9214a9692103913a4984aa3a2a52511d26e24a9c9452be234d905949193a899212720de97897976364518608a69311461fca124a214468d95144946ca6e29249444892aca8c98a0379614bc4b5252e4a4a2a7188a8a118128a2e69a98a0a1454b98b904bd3523426e57a520ea0934d4b091ab2973314a6a6209d46c28e224588954d4b513531549014f534850ba24c578b9524469612964bc62a6e5644c9732b42844a4b515e15a58a3a23a5349991518222a5c82352922a4ccb29552c24d43a94916262a5a0c116d2d462a6651452447462a669a88e89d544a6a3209d2c4628c138c2829695518225216215e9ca8a5cc3b92a1164e8a295a292a696144d0913704755518913e234952b6544b295a969290ca14b2328e94744c11353414d44caaafe65ca493f4b44d94f4a4cd1132940ba3356510230a46419a5244ca089511a474a3a4a2325a819ab998b32e6745286530a524195252c229a8c9b224c9689523a9a815a9696253c4e88d454e9)))
(br 88
(k 9 31 0x1d24641369b96d2a24ac699132322cc5d94706989f20e608550d318c4d96d2a231c26c69aa618e8c9271769695a2e42322828e87d30211f1361fd7123a594549272542144a8af15a328693041745482f9a62b48c842a4e6384a9722ec0fe638b91d50d08512a4743a8bb0e95345c91927202152d3a49c89515a41c3795931c5744b5652822ea2551d3022ea3e842b0a608c29722ca3a8bb4344345c93a4684ad4d0952925345244aae69c88fada62829a4a49c92653c50894a5e6281bd0d2725b4951392649691d51428c2b5371d24ac5d94928a1825443045953727e4ec93a924b447ca492d26e49c9b2766089693323a47cd315e1fc46a72183305452b22cc4e4bb43421a6987f28a5c82a4698c7146868a125e6282e51f266595070bb4a4a08978e92724dc1829994b24e2bc9c95927e31c9d8bb4349694917251462a321d21734e45686f13e594474e915e8692f1494a48c94120e4b51305786d434a48751b228483929166a692129434c52c5754908514256869af62be4b50d12d20eb682b50d5445498e49c94a2a21a0da528a92d466935)
(k 10 32 0xa93a412f226494939c66888908d454ad0951522844e4a892d2524f89da8a4d429d2530415a8f929095454af04e92538c8a8c70ad16f0ad38c57a1a1468f8a6a2a1f4d12cc09508691f4749aa661d4a888694e13547c56899a3a96982182949250750d129c4f98e16531c3487d10a5648e92912228423a6392a275153a42b47490726a18e28c579334349924c15a8f94511f494bb09295a6c82661268a939434ae92a23e27c3f8891b22ec5386513259c4a94b25e06241156524d3526629c8f9d24dc9784f92a4c49d941454ac91a05b44cd0d24cc28a72825c442857932749312b2469492324844a95526a4e94525a08fa828689526a9284289925a25a4f85ccb293324e4dc429492765051525a2ed4d28a13e48d252b4b905449d23429d29149252235151323644496a11d1824a4274b30408b34a44c94d41c4d44a5270c628c8388d2326c87197251c998c727c182235510c11c69388eabe1c65689926a4646989b16f31c26a2b51f434434b90d326a999261125a8a7176668c518308c98249c5c92760c47869a5e4dc5994611f28c5d12725a182978c734425e5c8979a6644598bb2ea3584ed2f23e25e4798a11a33e2049f98a4b47911f25e3141f53921c314234969822e45992a9289cace5642ca0871269b88f14e28e519a21374bd552b6266276bd8418ba644b2a322c22c250a5612f4ec4292723e9298214659a3a3a418234cac92913e29c598bb0fa50490a9227e57449c6292f5943b8b3176504a88182629c68f8a491f4a450a4a534b98304d115f3a51d25a8983687d2ba1466288d172474d912ab3a6e5b53911a49c9589ca26524a08b09760a307931d5117650493a5e2f6928d90518d94b4b308d2e444cc51d24848c94d28a568a391f1365a8aea6a04949a8fe6c8b2a2613e5193323e5992f0a13045689b14e31c5d8c52aa5048c94523a4b4cd057c1fc89a4a62834d1306928cc11392cce304d89f15259cac8b338c9d0b0a764cccfb02126167304e30e32b44f8bf99a2cc638b959438c4288c9354cc266748cd172b28608b6314a70718a323c3153f13e5346f87f0e3275730ad2ec0fe594c09772ba2745c8b5544568524749772aa9cb0626a2caa49394cc4d53f0e92543a51d28215151cb997b2ee5ac8e96f2ca554ad83d89f1d234c6fa7e57c9b93344c3a46353956415a748d318a464305350a619c27e6993b18a4649cafe64ca0925334a294b47c13663444ace96a1a16a2b45246683fa6a4e45484e89f11e4fca69722d45994711286a0e09f11e2144b451a5e718928c54dc20c5744dd25314638e912f27c688d347c1fc4f89b1221d2518d32b4538689662d414e14c6994723e2cc569250534b95cc5aa567493b1a24b463a1a13e256bb8698a313eb292f16a4a50705192f494bb4542928a8b2a668d85948e9822244e8d92524948a8b52bca514d0b94544c94505ca5e25e569912ea4852527225e23c53c2429d91e29e97a4a0ad13c13d1f0de24a698c886f29e2249c88f4bc8509daaa56ca489294953c4bd6111e5351531422a3892511a8e8e909a92f5350708a9d2598af0d122a4d4b50b50a94d45392523a63826a5c89d4545a8bb18a44ca291d23e8484282548998a47d250564c51468fa7210a698990b513303ba3e57c6703a94f16b2b28f9894d44f9254543088f9321165397234426a8f91d0ee24c8913a2cce913905aca3315254ec11e6286295a5d863a5a26a47c4091d14a57a1a09988f3a423e7491924e4d49d2728691b24a31c9490716a314538bb334ab))))
(br 135
(k 0 0 0x0)
(br 142
(k 10 28 0x1f42765da5e4c8a312a12b47c519731424b48d0bb0a347c48caf14209b84cc71174959254bc25e4e9512c2142b292548d1928e254284928af0c689828ea5ac24e4b3913051a3e44c87434a53044ec14a8f8c111f1828990e49c30434492a2645484a465684682a2898b092727e4bc94a325289593f2ce4f44fd5310e1462bc9195d12b47d3b03f0de21c2749951ca6a1a424c124c1268688d071274508ad09290e49c9c94a598276529766c828e5985991f15144cad11f2744a9a24f89c88fa4a0ee5184a9be4bc8988f95e2b2938a52ac14210d2d649d3b1be528574a54bc4bd133045589f2fc0c755d3302cd372749a8ab05ac9d55c9d8c705f18e2b43f88f156498ab8c132d3343408113b294968a12b215668a6627cbf1662bc60a7e27a979270bf0a743413b2fc568b592355d0d1a2234539354cd1b13315a16527a49831c294a757c5acbf13e2bd570cb4ad0d09d4bc93a3209f31c5f8ab9524d51515d14e8982942be6893e6084192526e28c5788d0a291612626d3327a126b594114114a4f85294e27e4e9820bf2664e89312a2349908d11224c3e89b93229c304a9157274d11252ac5144d94113e2fc26d3f14e2ac578991a2564ad4348aa3e0ab96f2ccd125e2ac578cb18e47d293a42b4055264574d32661945d93a32d1928a5540c147c9589695731c6595a2a4469354243a45686f28a8982a648d430c73a5090de1a64c95d254424a713f15aa089ea3623647c10caca6e15f2325b4a8a6603f95a9e8a911a1bc4c9612425348559432cab93f13f594225372544cc8f869a7e5b4234a915727eb29376142ca99899aae1bcac92112b4fc34d1b2a244c8faaa049a6626cad09547c47ca911a23eab95151411a748cb15226e8c82824e9d25f91b2a22ec750a749c4cc3048d51c47c9c9274d50d023e60aba2a44f8a717e8c823e6089f1f4908a91668991b0bf0bf2ae3e86115e24c55c9b95b2a22461d24cd3b47ca389f30413e6094e86848c9998229c6f04cd61304539752d650c44d2f31c5d94129413d4bc55d434245992723e29d152c41621d28492148c12a24c5296f2be2c49b8469965cd3310a2bca3a1a2620c60654fc9910e5695f36427e2c449a669d84949998251c274a111627c085434990a329c379412c42c52116627e6c894aae37d1304e84482846593a848a0a764c53f14e24c4345091917e2953722a999132a414e608a5272182434304a74646c860a4a5aca09151be22c54a4e2262852f2365b855c2fd3b2dc9b89f89b95a28c564ab2722fd1f0a513abd8204b72241fc6089f13a2cc4ccab13f2dc1fc4f996af84483f94a9a86081fc4f9a22ac46a3e2dd131570814cc8f93517f2ad3d13304d88b15aa29a632d0d11a8f8699562dc598c724259c08b57c69899a56868c71669b82951f27a52c4c8b74d497927252498e30ada7a4cd1b1b22ec53919162668b5)
(br 91
(br 141
(k 0 0 0x0)
(br 145
(k 9 27 0x9785ca860c51dd2513e2a5152424c45242e5150c09534bc2ee97aae4dc748a32ce27c3151529e9288aada8c83a49509a93a13a928b128a24a524275433044c44e95e10e2c55d3144087495227d0929a0d94d48a96a09f98a5dc3788f26a2bc9796728e53ca69410ea2345489f12a929154f41b48a84e8ab18229c4889912a1b5250578a113a29c4caae6048d16212a4f82322e47710a25450949494315152941829295224aa684fcc54f4494b5242898055a2a4a9710ba5c8b138c989212269688985ca1231421231a4a12d425530b924a4f45894d11529457d1312a4bc3aa9213d49462a7e18a408771151d25487490927c3152116a464ad09f0d94fc9093d09f27e9494f12a66884818ce34945a8a704d2641a49d95319a31455c850871c63153f16a0f6276a7a8e278428770bc13d2713f4dc29d5f0a08e338c9e8691725888512629c5d8b2b523141526589535224c9daa29f8a78718409622ec6299b149126a8a7e61dcf0930b11c69f94f25a5259f0a70ec93832d5f29e4dc6306315f4fc558a913227e4992d15a2fe4fcb155c2944cd3f13227ea792716a3b8214498bf8c54fcb49c62ec9e91524e4ec3b9375ec8f1370b3a8ecf82c4e9196494ae94114e9f8748424851d2af9691461dc4b4748775fc57cc51b22e46684c91eab84a84aa7e5a858a4e2f8a79b716154cbb94724e4dcaf8abaf63784f54f0c62e6bd83a458a661624c92518a36453a7e1133055314959c32d3724e3f816c3c96718ca894b27a23455c2940d2849352549e8c61573055f3145884e932578ab8a511533e9a9411322a24f4b11c62bc38d3f28e3649992727d0d)
(k 10 33 0x2a68c8c54dc9f90d11912d16553cab8df26e57c9891924286a665640ad18a2954d11633427e7195b37c5aabe042a9e12a10a4b4b129c52d3317210d4ccc51be718b519a13f1653045692d0a52e4e314224c53933196534a8a4a3655311921a57d211332b68a96b49c4541564649ca4a27abb9670fe27c2c62e531242af8b519a4b5531451534c49c862a664dc968a51664854d2861534b49e921266588435530559c60ab38c534424ab1871ec3f98a36465aa666c0d2a697e0c11b27193234d251192c4af8629215645a8cd25a9f8df02c29f95f434668610de4b462af205f90d28a4e4c79c654553494458b51594cc6f96b49d1306c99a1668a8595331624b50d1328388692518a52c55d530b92fc314950a529a5488b2ce6ac3145f95763c5989f13f60452cad1969280b9265254fc9e94328a4e446aca4dc314a289914a908b519a89899a2a242ac89096224a24a57cc5056a9ab28234b2a26304810ea2645a8cd2b241c8aa6205645f8af41c3797126e869212c452a5a12659492899a9218224aa292a4e43054f1122843053d2620a2968b912d2b474828d25314a18494214994344fcc527a2b44f9951165ac99a263345a8a4a2a93a8e0b143412d2652127a204a28b14cc4693124a20e9388516a424628a50c52421d4428a500ec9f93a628b90ba1943a8c08b0aae594c293d23424e3b94a09f24cad10a32c24e569b259c83a4a21a998b519a4b458a2624e4cc3b92d4554114d23241c2e2529190632c4a393f1072b24f48a88b4b415a99a822669c8a3a420a6ae24e54f27e929374344948aa4e9d886816a5481a47513e5c899857ca7a0e1853b16a55c6591a748854546093f25a4dc6c92113a2c426e6c99a31416a23466a3237cbb96721255ca79472762745d8c520e92830410a5895728ea7a1a29e528df2824dc98812a4a364434af98a3a46693b13341c5a84aad6485274d40554542951315e2a65052d12d2b44c97227a0c2428bc8ee10a8a95d12724c5089c95e53cc51624852f044c9994f2928394133411627a9b9072664fccd2921c5211422c44ccc515f27a84862a322a4464b5034ade18a1fc5a88f13e2a44e8b344c6693b25e53c9f90920e9280de62b1e1dc4589f16a41c598b145529)))
(br 88
(br 102
(k 0 0 0x0)
(k 10 32 0x1092664aca992729a18e44ca994721204fa12174bb96b29e184998a7132594ad1262ac839132828fa5a46c2b25ac4986f13a9694546452849d2d4ec5a8514599132722a4aa8b526ea08a38cb51d512da34c628a5141514504409771ec0fea397d2ae2946297509341d5f1474b49ca56102514256368424872822e29c91a2824dca951c498429a626c21cc547c2342154146c2cc27e2fca7a6611a5450714a4dc4d91b4b4898a0a3e3140e94cc62a8e2048fabeb28a88a294147caf85054716a6fc9c8a74ac0fea3a5aac829451d3314e2142a4b529e9591b18aa685552b12b51c51c2fd1b4cc4f53f0cb5049b8b689b1a657d2d0a92be898c51261fd530a913334c2a446cd32be4383ea6e16546d411592d4255071261555044a94f1322a25aa5613234c7b14d236266b29410a32d4a291a06955d4e4ba8752921a6a28872aab88990c22a49994116a8f8c54ec2d64cd5720e2ca9b93f23e16a4cc4cc5194d1b4598528569321525a8258c22665ac4c8cb12e2ec598720963e90e2d62e89ba9e2b2294638f62664084cafa132498c54ed1909328e9382651b16a15ea08811262a28388dab22d624ca3a665344b51314121212616a9daa214a09924c9516a5487b2da26c62a560a516a4cd3b27e8c89b85f9372de41c9d94f4ac3f93f1414b44ad13236a984789693b20e5f94728223244c7f2365bc870514999752aab887b2fa53d3b132276b29592121525a854a823151f24e107504628a526e16a53c968991c65046c93318a9581463e9454eca093318a4245aa3e1964cc47cb518a41ca48b94644dc9993b20ea9896a262662564987f1965449c896a6e2a44b50703f95e4b43c90947c24d1318aa384c90e49d5f18c53ca3849a4e44c478de10734c31c8d1522828f8b518a53446d1911f44c9d9272ac0fe8f9451414e4838a92962b2544a98a92be9f896a260d350447d710cb26c3f96d4ac1f423632c7d2b25acd307d1fc34d2d1321bd3b0294b54ec8393929e4fd1913f2265049e8d9236a693324e51c9f434315210a68b531c256a6a260c74ad5d16616a4cc1fc5484ea66a389993b41c2d51313329e8c8a396546c1a62d57129e29c9995f47c9685481ed3b46c8385fa3e28c5c85aa7a4b55943412b31c4cca911a5344aca6a86a38a48a4a9a838534c74b48c84354d4f457d1305aa924f51b4251504e4af1422ac47a12484939430c147ca691926645455c9396a2748d86392b41c96a520b54540c20a95448a94f13e25ca391f2d44d820afe14132c20467234234234cb34c4acb93a45191b17616507f3561c6bf95308f49caea8a2d42092a534a083e8992662d4a69412ca4686930428253c4a84aa667491b1824543784a96a2ec9d0930ca214898b90ea25434d7513214e2be34c8524e47cc70d36145651517632cad43423c23c23d330b511e8a846a7e1263f88113e748b91150a912b3a46595916a235452a24e49492a1425149c94110d5345d8cb23e5695d08d07512a5644289b3a45183f89f14512a6395a454454cb1432ec5ca5a29a2e4968bb16a57450d15275090998af13e694638a78de13727e4b44d95324e6094e13e5c8a496a2ed0d226504a5032c9d0bb26ca286594d0c72d4a09651b22e4ac94523493a1a0d30d31f434ca713649d0d2ba2caa08bb19646cad2862a4182748b519646ca194d27e8c9392424a409f5050d2369685392a44d3d026e57a124f5452665848f9211452668c8aea7215e2f2a7a1a62a460425434545a94f26e47cc70a8a12584a68991092d4bca5649caa832d13464a993f2925049c83142d4658c1282264c744c84a5246c33a8496723254c9f9492824e4aea4618a093276628fa18e2544f9192b43789d23653c31d092822d53d14f2662a50711922a44c4a85693e4a4528c54b490a5e25629657cc89334644cc9f8428af25aa794727212693848c1ed4f1266095947d0d10d534465431334bd35))
(br 85
(k 10 31 0x26621a2668993923483846a5a46422646a864fc90a9a1332ae2cc9ca9a4849f892a3e29a8391925a52851a4e0314ad43496a3e24e6f8a5a9a24e8a82d65c8c52ca9e95728a534b39492724c54310d24e4653f062a3e9992108a92d24ea6a2641c435475641594354724e5345d93209c871a622d49387194a424acaae4b51313125a2fc9389f4346f862a9e02bc3155749493a26719210474645da7e51c49c49ca54cc83aa608691551ca546c27e9287488690a554a292516a314a58a5074a7e2d4ae94b2be31421a3889b11a9c95527a21a969315aca186283143f2a224caf95a8aa3e09b11a2e45495116a1524c8894351b046a3e2b42d49d19a4f54713922a4b50902e4a28b50de8f9312fa24ca392d242868a518a45489a660bf47c9e88141c4f489a4ea088f8254bb092a3e13e6f9721764386f8a31e51517e31e24c56a420318774552529a4e4c50b315b03ba968f9392ce4fca79150d12b49891926662862aae17ea6a1a9d816a2e42d42a43b97227d070b51844cc934549285c94e2de2fc5aa364fce90a723641cd11762749d814a6f88d1222a4698bf03e92a83a2a2746391b16a00bc22d07454c78950ee5042349313e5c88927e748bf05388d2d49e85d10e24c5f9770b557c2d5470fa688af13a2cc638bb27686a3e0e347ccd0972320ee8a842a4a62818a92a7654d274d40895551f27e49c5689398a08f23e4fc929a71126289ca8a2947492d13e2d64cc4a8a515226468871a4a5ca264d418a494e34842b4a787713e2845f91618489812ab591634c4b08512a34c9695d1bcb906f2bc28c931522744089291315e4ec57c2b2ae88115a23a3e0af23c3115723ea798a1121be2b4a7a3e18cbb1d225a12d2e4b085c95a14668a3e23ea795b0b949431492a3211e898af0772fc749210772eca50254748d12c253cb91525ec4f89d089314419a32b68f9272629aa2a1212e50709531c44ccd135424454b510946d2f052c54d130ba92a10a89a7e47c9e8ab94911e978898f662891172275251d218a4e4a892f2be49c748b92b22544f92125a51429662a1a56821a262624b69572baa58b5a2612e5698a23e43854976929590ad4b4a0a1225a4c8c704ea1a31c538bb18a66821a688c7212525412d415e214e328e2ec5a808f314e329e59c8f9472a2928b9434668c72424b4a5055d1f1a24944e8bb43442421d4b3145181a4a72d497a6a1a950c9a8db92f04f10a21c9e8ad1574bc0b64298f47d253142b4b91d2075077294b91462b4b094109998a2b4b296728e18aa789f494578d1176868c71352d51508d16a29421a27d152e46689d53408d215250979134949e91e27424a629763a44f85d8b9344a68c715a2d4848cd1354351905ca2a3351b48c1494bc24e9ca7a4c49f94329e2ae92845a3e13d23e97a3204b47d09314598e913a112274b50d141c2d51b1192264f496889a2a3a44e8b514646d2310733529)
(br 82
(br 141
(k 6 15 0x3342b65a8688b29824cc7f0cd16a2cc8924654c1a235a6088f4d45985bd3551c5792329c17e5c96a48c752564dc9c85994e4fca98a8a8eac83045c8b315eb292111947c34c548b54549d43446529)
(br 145
(k 9 23 0x52cc503198a2152f0ad2e51504952f455451763049c8575150755045389903056d0c147c1d56d0de578873144c8428c134c21c3155d524e32865452544c28a62ab218a18a544ad1d23056505798a3a40c155c8f9492ba345130af29e28ca39374552513a94889874a2a5944e8a28bc84caba9784bd4b21c9b8e914b454b38a31451834fc5792f22a544b296744ca7a4a1293045c9395b456a3224aa68455132d4908494e317225c8a8a308723e4cc8a9a6564545411335342147486923e5385384f8c13a4ad03195144c5fcaba965782964d9c61d253874a3e2444b8a915a0e2578a32422248a9a21251322b51309d98221c548ad52c3d95931c5141bc3aa965c42bd83063aae08744c632d615e379821ecac98a06f3043d97622a2744496a8687489f90e4544a88aa3e534518b50a7821caf982ab9612b2718609761d2a8853cb945451814f1fc539825ac29cb90f626e689d22d64cc950e95843a52547d0d062a2a32e92a5e48535125034c4da4a1d4afa965650d2864e52d0718d12662d490a1a4bca195d2824e4a692914d16a8992514e31c628bb25a464cd)
(k 10 29 0x514af0de89893a7e37c9329e50c9b810d464e9595330af0af44c37a56226ac886a5aa984355321c9091f20e45457441d3327220e498a72324fc9b91324a29e6c86c99aa688f8a911f59452cc52a24984f0fe2fc3a4628de1d231487494ac94d16a3348a88aa42089a9a9593941c9684998312d17e9594d29223e6285ca2a17e9c92126e4cc9389593324e47c4943798a15e3da260a93a49f91512544c96927242b28b2a0e03da8a4e49ba3e2349092d24e3155943547049ca391f0c621d2524c96895895821cc147c5bcc551c99a1a4554110d03a49310e4dcaa91551d1f1530a194d282928bf51d1312522a435191714b41168a91941c455275ac51c08b4554d4ac938a3893a2a4cd130931474547b02d52b4550710e10e9c91908c92117650c6288720e49d6529aa9895a820bf4352d57c24a8691512525a899212321574554d24e41ca993e024cbca4e3642c293b0625ace8ad19a8c849ca35c49995b17651c6297d494a081e49293715e24c4f94623ca785d4a3296688628968d150c9b89f2b40a3314598bf1492b65ca4a9380fc49a4a21c4faae2b247c379be3a4998b54542cd4d051cb529e4cd152ca83939055d15564b08bb18a2ca53cbf8a89323445a80ea459d22d515074aa23156b2aa52d1f028d1f2ceb0a8208f8d138c7f15d314be860d1f106345411a6235390710e920c5c9492728c86089949c24c5f8608c1915314748aeae28f8304bf4ac49d39183504be89c92762424c2964fcc12f23a51f256514aa893a725f452d415b424e629a6928aba9a0a4aa2b2915112274468a7a324e4a6a0e07b3049ca5a28a0b95147b24a235370454bf23e749410871263152520e27c969274cd0d12705484ccbf34d0d11f465654853b037ce3256314998bf1829d8cd242022c7d24cb288d2e460a0e2d496823e24c99a0e234538c13a52705c9b24852504dc5456b0b29269987d3044cc4d0ea0f65f860a9e106448af16a2ca2e4a747c04194652cd12669c8df38c28c1728f8933a4669372ce52cab97725641d250a903aa3e4ac1dc9f26623449972344629374549689f87b49d0d04ca7641c968cd03051f3a42d5150bf182a793727e4e45d92b18a868d94641727492516a49c6292d01dce314e6088b13a4ac0f68fa8a1876445c925544a589da7e23e9b93313314e8a92d0bf49d0d24227d4706ca3251c6289326e0e355d2b1574b42fd271be27c9090754d35011628c8707e18cc513e2bc5f8688aa9412c227cad44c748688a31be44caea562ec2a22b2ab93b5e41f55523208b2b5410a3344b94549f8b529233457446457945174a08a12922ba18e2ea3e11f3145694917e2ec958c164415d3059118a292499bd15e2845051f44c1d24ad150dea797b0e32324f8b549408738caa8b52662ec8ca269c86546885698e23c5da2a2bc60a5a15f2e47484ad15314a492d15d3045a8cd24a49d350ae8754d4c089d1424eca493919a83889aca1122752112b29e4845793316a4e48c8cd24aa6a5e12f11924c4bc448979534e4b2a8a27d131d24d44e8929b2534224b520e4841432cc8f8951821b224c8f8c149ce926e284166748534d12341a274a4e28aa19531a657c97a2603fa0e2425f8c13a449a6a49462919334968146629652422ed2f27653c6f96f0d149c9b82ba62a5e37c4fabe51c838b545529)))
(br 148
(k 7 25 0x1125a816a669d24ecbc96d152304968839a257caaa3e4bc9192523219a8985a93a46c10731c5392324a264b513a3446085b4e924e1426088f9121822d5130b32742d52524216a9182cd1332c6387197e46c539193345493e12a93966484958990951bc478598a325651c9f14e4bca995f2328999a146285231b22424e8a915e4545d90724c848c5)
(br 64
(k 7 19 0x13a8a93d25e2fc4a90957d1503e6885b1a62fcad26a2a46593e304534ac91324246c8390928a3049a9321d22bc5d899182918304932464945487512a0a3304538a9132254254af17e74823e5989d344578bf1152a49189527c23e4f830447d45504689152b2748bf17632cad43447c9e925023e69a8a5687b0ad28a224214c126a4f8e30ad1824c813a699332be4943895124e5693548c59a1a23e13a4ca0e2eccd125364628b5)
(k 10 34 0x434cd074926494a391b20e4d49190900de52c9d826a3e296898832549313a608c717e085254870af13315e32cac93a31ce91760bb24c5f8771965682541e4af176608c715a3a465a462665ca1a24a5a8d911f1b29680de5ca3e5949995922646c8392324a4246093516a2ed2f04d45aa0e4ed1f24a504918928b51762b44d8998e31b23044e8a716a9a8ac8fe49d0d08692d16aa0a2626a274aca364bc8c94d334990ad08a8959091829993124e0b7a6686a4a4b46692610d4546688528a2d462afaa684ad151462143453d2325749893912a08aa2844ca6a1a46c8c915494968cd18a2d5230a68ad494a292d16a5948709992b2461728f8598ca4950d10d047c6594e86842a664249888fa0e5742cd2d3a4990775146c88696a334629155040af51c9192d2645d8ad1b23345a93d29a314b2aa61322ba8aa5e0c74348c88488f063a6647c3b88b0fa494488a712a3444c89b1460a724c6091f15e658b301dca91bc2f88f94e23e4ac9d91b22a5789991e0c714e23c931d49f94f2e50d3a4668d913a2ec47cb518a9a95923421a6880ea5c95aa38d910d0af0e92e45a89d1821a22e4c18d913a304668a20cd084289263a8868688a91b232c578869723042d46099a1d229c498c110d254668d910a1089d1d5b908693b0956244ec47c658af10a3650d0846087499a14e304289263a89d68460c4e816a5c8ea4cc938d91123044889d434849070e447d7704ec8f8d93a46586697e23e538af1152a4334c11d4434839092364a89d5ac47d4128e5c5350ad18f37c4242e4e324e41c6c9330b91822d4b892a1be4ea6a51c89abe1be027a5c9090ee2fc538cb126748d14346c95d25a304668ea27535014e8d93324249c83a6a454568eaa0810d2e4ae92d1a2334751822453513a1be568721bea3ab222a0afa6a6f8852264944ad0d2d6212a393338c6c889a821b222a9a09d92d31e4248aa828f9270d141c38c55d092e4438a31a61165a8cb13a8a8a73064fc8d92708691b20e5c8d11823344ea3e5dc998d94d412547c899090aa5148aa8225653c838d119a4fc9d89d24e0a93a4454b547c998d91829a838c3a8d926646c8aa8221d7704e12d7d0b91bea382a4e91a2364494cd10d3045a88708b10a32c4889713a31c688a316621c5aa3e41d0d21236425d3324e51d3511309d6b0236548d118210a5a8a71b27486099a49d3504d4b69513a4cf84e8a760ca593343489915504bb9471bc1d241c608b51b23343044e92d16a45453a3e4fc99883a4e9a88987489da5a4fc24d2b2624cd0d0b549c8aa821be2594757c22a7181d241caf8b545460a564e49896b4345392721212525a8a93d44c14268a8e46c998d953437d592341822e44e91b23244c5f95919a8f94d0548cb12a2845991a8a837c8f9664fc2b54712a44c44c8c93b2e4e30df4cc6c84248d2d45d00579be53cb91122144894b21249c8f8b31528a8b557c8391b1b230535047c6987f12632c4888517e344e9112364548c113a9aa1a0e31822d45393324a46c8ca6a6682e423ca727e7484998249c455071b22a44e8cd2ee19a16a8a8e35344941829a92513a38c548b54348aa8212cac91a1c61d23050d16a08b1a2869070df19649d1516a46d3526621a6ca7651c6908490d22646aa615a44c9096b10d51c8484948399a0a9172a09471822250d10d4d484a3e21a998a71b221a5a93211527446415a4ac2b4472e42e8958de20c2e4568a12328985695234c28cbf454e32360cd5350728e04991f2e4e316a9a89aa1219a4c9334bc29a1512d44554d2ca46c698cb18e3650d234578950b52641252825249093b4541492d12a1842297218e494d128a11a86892aca34ca68c119621a5a8992b417244c8d925504a68c116a668264ad22a2346094d56438c1725a8a91a634422a47ce916a4685a9464948d8cb13b3050d19a0ea6c8af13a2653548c9f))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro c p hlo hhi w0 w1 hr hb hs h3 h16
  have h1 : 108 ≤ p := hlo
  have h2 : p ≤ 108 := hhi
  have hc : p = 107 + 1 := by omega
  subst hc
  exact one_case (by decide) closed107 (fact_or (redAt hr) (redAt w1)) (fact_or (blueAt hb) (blueAt w0)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2.result
