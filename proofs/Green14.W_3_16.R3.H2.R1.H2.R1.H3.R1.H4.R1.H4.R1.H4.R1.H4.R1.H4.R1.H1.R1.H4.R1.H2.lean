import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2`: the innermost unequal reflection pair
is p = 106, the pairs inside p are folded, and 5 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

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
theorem closed105 : ClosedState 106 238 ((Nat.lor (Nat.shiftLeft 1 105) (Nat.shiftLeft 1 133)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 132) (Nat.shiftLeft 1 107)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 113))) :=
(br 114
(k 0 0 0x0)
(br 99
(k 0 0 0x0)
(br 108
(k 8 32 0x30c9ba5253c5f42ba11e5343713a9387325211e9a94d2525bc4ea3e23eb185251f252b39552322de9594b15d4ec0ba688891720e60ec458b7a762e4445450892e69885fc3e8da4c45f5731329391e32c5743f97d3065149493532e18620d732a656d1f4dcb708fa6e49c262478732324ac9f19c32c9d95330a56c5c90e5292f4945689582222229a91e32d4d27e304b729e0c34dd3b28a1f42841424953b18649c26a9392b2760a695d5a4ad8a1186929494dca291e4fcb70d64bca5172314b503588324e53c18a98a6a528ad0c530c5c8b545c2dd1514d15214f5340d13153724e98898a2e2c45d853c8f454a50fe22a4393b0931565c85a44c4a6ae65acb1868ade4a4a994a0fa5c82b6479532945c8772748a88d2762b4b743c2be0b925e32c10c8f495731254ac8c94a2b4973a4678bf23a4346d8dd)
(br 89
(br 135
(k 0 0 0x0)
(br 141
(k 0 0 0x0)
(br 85
(k 0 0 0x0)
(br 138
(k 0 0 0x0)
(br 112
(br 144
(k 10 25 0x15e88a3e27e2b4bf2ae0862521cd1f16223c4399604f99694a4e2222d41965551719e2ee88aa61962ae529591828f92f02b51f55415e0ad5dd4b554305494bc4f53f11f1552664ed2f27e4f4a4b1a94a5a065a2e2fc8915702049927a8f8ac897a524455515556cad256182a4a5a17a55c95a321125954d0bba5a9886592a4e5450a715e2a4568c11555342bd111654b427a8b89eaae5342ae658c91572fe324ad47c47d1154c1122a53d0af45c53a4e4bc6249c89882ed1713917b2ed1f32c4654d0f60ae32d2f2bc12a45c939126594d27228c3d8a90892744b95e324ad01fc812b4ac8891315348c97e1964645f8564bf47cc108719228c32c528e65385fa22a284b4aa82049111f2545b42455b12a3983b93aa288c93954c09525e5789ca761dd4525a8b95a6799a0cf12f2bcb512f2ecb90988ad0ad0ad49c688b9262264af0b6a9e2b4988d29c82c84f8a70688b949caf32654d6b2ae19a379960af5ac5ca9a0fe29cc904a5172b4cf2228e82244ea9a05a1020c252a961bc9685741852b2945d893b42478b28a30d107523d273246344399611e4b8254a519656c6482e2aaab22b664a4e11e4b95a1a2224a484886894a4389715b2b495a229785dc4790e4ac4a8bb0bb4fc2ed270a509706f2bc952b41bc5687f0ee444a3127304bf01943895e2245181223244a9122ec3295ea5851a569784a9620ca6094e1b913aab8574a51523341a42ba52a221024a91e12a1dcad5dc0eebba9a0d4a9a56a9e2c4cf4346e85142b55f10e1bc3fa2e23c4b88ba5e14e2be0ad57c4a91e2925c48937e31ac38b9a5e4ad2714b08f4bcadaae372272a5a2e54caf0a52fc1dc0af25ad7a96254ad1624bc8888f33c2fc33e5f8a719617ed3a4e0f632c54d176bc29c12c5286f2fd6713b33c6bc61d270cf15ecf8cface398aa82c8892f2c382d12759c5cda30af19a3797b0ad16b5545ea96978c6afe33e2fc5ad2f23c4c4295491962245e89f1310de53a4e15ab385eb3e5ec49d8709ea928b9530af14e1fc44a7633c49d4b5155f01bca713912f1bcaa94d2bc2bc43296a28b12fe0b20dea28b12225f4cf55c650a50cb13d196328ac99a2f464832982a281cc624bd14aa2a2214a0e6192c2a8ad38b986149c8caa28c966432c2d4735f455c2aea293114d27a5396a25c294bd23c0ba4f4888e622e9d9310bb19e3346489f12a49c2a45285e57d1bcc482e8235642ce5299a4447303313e478528478de4c4888892fd450730668de2b23347351488b3256a3e37422e6788f2ce22253857a4e2e68f8970af2f46e972029da92e656c555571731bcaf05e4ac298ad0af25c58a5e2765f8770a58234af23c58912176c2851a5611e5f8478c92f45cc710bd30429ccb0578a52242bca92d6324ad49c2b4cf43525)
(br 147
(k 9 20 0x3295e27c5c88f17e15e1964e4d10bd684810de5f4a38a70689022c45e8b514b16221cd511f51c1aa5a97ea485789e84797e9286694e17a27a8f8b10752fcd54ac28c4f8b53345895513e3445c89513d2f4cb0aa94f32cbb95a12a16a4f9820d128c568de09c8ea4097e1722d417a27c7564d2545c29c8b99236d1d27e4c428c146648b95142fc53828d89554a52bc6e8b1172968969292b42b65687b10e10e28c4d2a4204478a293e25a568b0ad632469048a522e4989491021294b4a519213a308648f25e814a568539925786917a668648578bf2b44a4a528417e548a712a08d2a45f89f2b42c4710f228a6685f88f0f22c44f8f60da2b58d0af17e0d256c8f3423246e9222be998ae8891ba0da122a4a5a1122c4a90771ba2bcc295b2623c89696129c56415a308951224acc90a72a45f99a51a4a14a2c45649495a274a49690ae93a97a9a1222e2a28a284949f1628b84e94e19a2fc538c95946908ba8a2c412e8ba4a5e84f92a6081d45f27e0912947512e0e6468ba25425ccd1460f62b8124cd14a12e0ee2486d1222e8951464e95e13c2748f0c621c4b41d49683c93a3056127c1d41dc668d1554dd079129292345550a5146305172ae4ccb109f08991a27c770cd2941949d12a28a54418ca90a51e46083c99a15e4e84b92a9e8588578ee2944a82e5399615255c9988f0a94ac568c13550d)
(k 10 25 0x1b4ad47c0752b4a3a5e2ea6589785691e48824443a2e2ae97a4a494489571465691709132c204a1132a2851823d610ea1252443aaa6568fa05ea8a8b858a3e6085797215a32633d2529a4bc2c53905395e308b929519039a4a548514ad1464681391d4aa8cb0b7a2e9785f4754fca395a1622b4baa3e196a2855caf2951914e4e8578a5a2e1174bc4f95a29c54c978c12fc6788c853519514b28a54fc9c9374a42721968f85e93a15e5184e99e8c8c109e8b112233d1949415347c47d3f29a1ed19146304679591524bd450cf4dc5f8813346e82e445cad2ce47cbb95710e1132b4cf14e11333c5fa4a22e14e9c9461a22742742b4cf17e8b88bace176438a728e11e1a24e4af2e52f4642fcc12d41fc5549713f21c5c4aa8aa8bd24a4b856d3f172ab95e1764e4d115536c5dc4f55754c9589583289f8cd1d49292e5fcbf0892523446713b0bf0b8a7a4e42fd551d4659454fc5795b2563b84e8dd27c4ec264948ad15b2fc1d49709f514448b90992753f296344a992b59c54c54c4f456553172b88aaacec982953f172c08949b615e6694b1762a454d7f1124e4092328cb27a6892b4dc2ae334374db4dca596710e57411e5a88907d2a44f83d93a2946e8374a29021ba988a92641341d85ec5aa6e8995709d1226686688e19a6e89b9b609a5f95a9f8439454bc3399e19a0873744faa617e308bb112274a292f2962f46892b1724dd4715508f28a5c4979670ce574cf24a36ca994729d1101dd852fe9b857829832c488b48a94455712e334af0c295e56c835540cd55c52d112bcbb15912e5fcad08727c2b22e26154b2bc13a9493e1932bd7f089176538b14dd2f00cb2a48d09d0aa90e4886d0bb104a505291e5e89b9572b411221c49334af4bd77021c488bb0bd13a10e5d91e15525ccb15728caf19112e5685793e97a7e0bba6e2b89f13705693a2a52f06d44c6d85699a8882e8ce0a54448714e678aa85788917614c564ad4bc9589f08f0b14dca48a733d250a29372765685694917f1132b4a8a7624a9bade0a364d2b2a62aa2aa5689baeea588989d9462ec2b5932d69f8aa82a5252b43daae12215e27e55d550b15c42bcad464146b788c8924f8569554a42bc55d5514a2c4b797f08d25ca917265a2e12215212ea285d14529cb2a2e6085689d9532964ac4ec8995a1822b45da7e8b8670ee0974bc529552a62da9fb2e1524384392f03aaee4ba2225e6797e8682de2b4b092919a3052f28a25a659390cf49433d4f28e0cb33e668b514724a509493551926e3742f44a4a2a5a17f4bc2f44bccd25cb38668ee9f85e8b527c4f5570cd29c07128a669492522e53f33c33d250ae90e6a84392f2be4fc4f92d13f17e27c9da8a2e44e8a751c4f4a2867a4a15a9689713e2f53714717f27c1fc772ee0fe9b81d52513a28eb28c115a4b8cf375110aaaae1463046a8ad0d518d2b53f1760bd3049f25c9b8cb03a945444770669aa438bb94e0b4897204ab8bf851ad2c7837aee324574a59570713342e8a31528894d4bc32d5f0a319c2fc7b0970ee56856a9e4949b95e13f26e26e56a2219c92888a5e21c53854955354cf435330515612ae2fc578652aa2d4a686585399a0ea588bf16a18244d4d1b68fa5a4449284c89b857992444969972ee19cad14b47c8b99e35423e1461465788711e29cb511909744cad95d2a621c669471134dd654b42c254cb7a5a5f813a5a92512a5144795a5244c8c9222678d54e51d)))
(k 0 0 0x0))))))
(br 116
(br 138
(br 139
(br 101
(k 9 21 0x2561629793f26609096e242298bf09925c2dd9d2e4b886284ea62544b99692425584cd8b10e0995c49aa9e2524749a87d11a132274892bc0eac38cca52132b88932fccd09e828eb485f54f43c9f9332bc1125743111a104b74c42bc4f5211849d3247082bc438b726609caf0fa384b0ae24fc4745faf61335c59d0e111d1c2b894f2528783e8d20b643cab2742fc9314e5890d1dc0b52dc4f12767c62c538ab09899a35e538b90f6a784c4a496e2ac3989899a3ba1e0b64d44a5270ce4382e47919ab7852a5e1275bc9714f07743c86a7e131224868a390f2ee10f614b0a6628eb998f27e3b83143b84342f2c499b5e2852b02954949c9582c44c9722fa958cd0cd2955912b4745650d1c2cb8c68c685b97d172878ae95631ab785896ad68ae99f19f2d498a565e416f2c47309d4a44acab16d4f15321a274a72bc95012d312fca789311d2ac2fa4a95914716e1744c8a794a4e8878589354c4ab13109d4ad1d0ae90f29ab491d31a13a90ae65783b85787511a5584484c95e398879261564b83b97e668938988ab5cc6691d1f41bc16912c9d2fc3b89306b11a5b84b8a21512dc750b715624d0f15e5c84fcb9434709520cd2422fa565312740b58ba29531142a784eac25251d0274872d204ea7ab9b3e1f51d09f93a53caf0a888ea725345cd3d27e4e99aa98e112f5bc2c42ba19a2da9e554a9a624745ad3f13f524959211c29484853d29a4d4a482b29893a584c094916b5a4c6a9e2e6c993f09d54c95a4e4349f)
(k 10 26 0x1670c12422a4b48b52e416a5ca4a18a8e84392e1fc4f824a4f836a520f20da2e48b16a4f44f97753c5594e21c4b87f12b20ca501b94a4945c85c902434bf12b12f27c3b895334708288d50310a9274554ad11a17e2883f9aa988b50d5604172988d51c44d48eae20a52fc2d4a7304708958710cd25433525106152254b91310772e4a712b43470926b280552c62049aab267ca75cc2e65398621a2d427c9e9251735fcc309aae643c3fa9e5f84945c8a921a0da2056d2fc5b44d53d12a4949f8d62e643c3f98f0cea785f13d24a3b99a21e4182fc30d65266266e3ab26cc20d9f15917f2fd8b1655dc16f25c5fab24ccb94ac24227cbf96b2de43cb195f26a1694f54f252b9854d3329a53d2b4744f48794f49c2e42b29784e44352f30d4f052a9e8794e1fc5b89f025ca511a2743f9714f41869792924a4cd0d09d1dc4f97e21e4185ed2f17e2d43b89789f17e61a561334ac6aa3a1721729584f57f29e29e95895b221728685c53d5b4265250810be4f97e66817d2b0a70b953c4f91b4f5276047094221a12f58c929bb24e33ec598318b46ca5858824d8d2d2368a582047f43452c7718c346b191b16c5a88692a1d89c94b1f54f10605f49c618cd1352b2654c998b099a4eb58ee2fc8e8e113d5dc51d4f4ac25616ec88ee2d41dcb914e5b4928bf1c24342e4668d512a534a590d28e4bc9a92b53c2b29590f3222e41dc5fa6629c909520954ac419252da2dc9f5941dc1cc0feb493a354558c592f34686a9e20c0c39724e8a7a4a434274c51dd2b13d262434af955093b464c4949910a72364a47f1a316c5a4b90a728d4f10605f13a2dc8310d2e44347f4ac3149ea1e40814241a563143b94f27d81012ad795f0da958ee67c24c324b498d06d4946329c29cb507731a252928a720c4bd2109e93129c9492728e1dcb092f43c0e229c418c31c23b92f17218a02729d0f10f64443d9307116d5a487921334334b90668e22244e89094e2e4a1106408434b128e5f4378931c22942c52f4942a62a6b892f5a45384ea1e4845c9525fae65780acad6256a99625cc7712b2e64195e1fcb18186b488e8ad49cb99060b94ac618d6b796949cc58c32e64f4929392425644f87f0772bc9891b32658d5f0b50fe4cca71270febf94b27e43c2c41a452d912622963f88512624e1fc1fc755cc4743c81dc2b493644b927a0be35e628b723458ca9a4e878878369862521b4b93242a25c8b9a4e5084a54b1720a12e50f1aa21ca31511822969396a0b130c43cb91923545a89ea4eb494e03b972b4a5614b146316b483686494650864a1e0ad43cc504992a5a94e4acaf53c16343c15353c56a5232a9a97102b5892e4bb97163d2713315329e93ab205c94a878fa24ebf8564b957c53c56887856ada2a4b49725743e97f2be988608b529e4f811ab9a4e2522c25cd270ab4c42e53d43c8729d6707f1862e4564530ad0b114c09ca9e4fc95a3a5293112921c868429863f8b0842b3a5c8299aa3148106195a21c5c8c51dc10a43c5327c4c4434852a42c4618b08af2b45451b03ca522b51d08d4342bcb510d35571052a5214a4090d0812e4c12fd49))
(br 134
(k 9 22 0xc096553c2bd8714f4d4b982bd354644cd212b24a41b52b0aa8a2895a766185c8c315e5dc43a9e5749997e32d3f0578c328a24ca793b2fd5f0c302c53b2922548761c8714c3186b25618721c470e61ec458bb06e5c823d3b2dc11e27c4587d12a9d92b0bf5944aca119c266c391b1dc1424a4bf3344ec9992b30d4f0484c35dca48b2b0e57c554970bf29eb3a7e063256a795d2c65148d93b2be2669f89f986494af02849d8409252bc568a34cc1192bc6367c18c4cd8b13e6184e53b1725246196914c324be89daca5651b0d6a794e6780484b92fe4f4a511e2b44face2b21825c9652e24282d9869d97e14e14e1fc47a7610216a5f8172b997e4b895116618204bf14e30c4590e18625c9f2840a753c909330830d50b60a55a55927e248958da4cc90986509450a705094e14f2e48f013ace29c1d89f25665c29d772fca50a730d3b33c28429e50850a5627cc309f2ca5394514f0b119c6197317221c95a76348908b99724ec9301b4b14ec608b91452a45399617756c2ee4cca703693329c4a8be5cc92853b0ea78648b132c25ca282fa9e15c204255652b2514af88c95517e2b69d9451550a91452c43b2b62b54f0b1152484a28835858f29c56ccb18c25db713e21c514a793b326958aa85a90e4ccafa7e578354872ce15e2846a8b907d27c9285487f30cbf0619422bc95843a9e678a28cf1725b4142b68832fc9292e09a90e5f92616a2fccb3352f)
(br 144
(k 9 26 0x23a28e4785c861942978958a293b2e60b929d5b12b18f28a6a95297897a6652c4c42054b2563b840aa657823c98a5eb38978bbace4f4ad898a8e54c99857a564ed5f0284c357cb284495e32d3f18727c2942a4cb0a52bc5089312b204b88a2a6a28a9488889592e15e4445093b61c30d4b08759d3f0991c230c59d4b1dc15e4fca51312048893b51c13225c204a516a9f8e11262c64f8528ce29c59d4757c52c2848e88e5ecd52fc29c65898a6a4a49513113352c2844a53b4bc3b899897ace9584ac444c31dc1dd332d661d3f08e8a14fc5798b2224b8a592f14559ca733c14555466856a7628a618a2a5632c555314fcb71426794a5cc5793d11a3344e8b52e4204ad1492a43589f85c95e3b8678b959c12633cb90a95242848893b16a4585495e5b4bf91e4944488316e14d0da2244e87d11a222568478a4b225c8e159c5352f16a222524569522bc514a694b1160ba509492a64f45a873354a714911e33c5b8af25429c9293114d5248887710633c5793e16e14a9287d1822220af274cd13f15e5cca9182b085848162c0c32dd9111115e398e12e4111224af54c2bc275735142224185291e11e4e9451852e4cf15f1495ccd54ac2aa28a5496e5cccf83e8e11553349f07d17c4952f27e16a1f42544eb0a1443384c9760d7a562284f8c213a4bc990fa5482d49529caf32d2702a55316e5ec4f9a709da8e3858f098a762ac9489daa6584aa92561c14d54d5b2924f4ca97b5fca725e22c3b8a2898a8eb393f05294732a4c4a4a76029d734ecad152ae9671314bc9f85789e99a4bc54af211151d2502949f444579291c25a97e0275255cc5696114929a9494e2ce988a125e4f4a393b15e9381494a48cb1e9d96b0cd29a3242a4a551c11e4aaf628e12aa292927a335670950a52bd2f1791495ac5aa7e2c65ecb595b2ce4bc948ab0994fc9f32d0f)
(br 149
(k 10 24 0x6e03733d5f16e16e9d85f1c22ca11ea485dd3f33cc38b730c3989d888a7e5ac2dd6f2fe2221dd690be5cc30d5f04cca497228d9118a6785a90a24c182174cf0c323ca149c4fc1ac2f9692326790e1fc0c51ac2948f2ce1725b99e2b449a9e1261265c98f302334a7830d5919a1fc5a9424ed2f061a7e24a3341dcc313a1f45a81dd7f24a52418a30c8113a4185152518a10e3e99613a5a95e18a514294b71672b4730c323c30c4e8408ad14230c328889491424790667a4e24a16a2dc949450e159d3f12e27eaf97e12e0204872fc659555bc9f95f1734c44ed6729e15e4c4570cd19d8708333c47a5e4f9470af015aaca8a4c4a48baa76aa97f040b1e2945085f0a9b1e0c31dd3b2fe54cb597d13a5647753c2c45fd3b31e6595eb485ac8333c1351454edaf16a579612d60ee4ec4eb1e67cbfae60cf2b2b595325d2707d15e1ac7f0874bc1592a6584a495e05d2c2c7aaa15eb994f49c16953c8c99e5cc6b0c795ec3841a5e02e94920cb9a4e4b82bcac87d21c338930fe1bc4b94f32d6f06796e4bd670b88308a516a57810e679725f46597316a25ca11734c43245249d97d28ac897111d584528ad0712d4b749c14231e5ba4eb38a79674bc2dd191c24782bc338579612664c47091e29231e5cccf1464ba4e0b120499893972276c388b12659c4b87f11e5ec770cf4bc55abe30e1060af20c304a3204368a28922d420c730e127454cb395f1dd270772924a4cf97b2de59c9d96525ea78ab11e10e28a939964f8292c88a523ca79872fa16a07716c8116910e398419720ee4e84c94616a534ac91e28a23d2f2bc23d6505642887d2bc870ce1dc3787f1262ac4789732d4704b9612624ec63ca4a4e59c2d547156af84716e21cc392f1960771963845088f63c5c45794d2bea493b0a496e28a9d92715e272618ac90e678a495d2664b84b8cf4bc0af5845088f2625249da4e2ac9f5553f25423c0835a432caaade29a4745c8888b506b2956923c23ab4a9e5b847ae693861abe032c9d1b4494c51aa0618ee1f492b1e1322de9291e13230c7096106f54daf1252d65354f51424c5684954531450b1a030c775146513a2e42648f262073264cb1423849549c1b863c23cbf94f2dcaf858a4a3842251109d285271564653333e57816a2e44eaaa28c608bb9490e1262544b095e5bca79672d6534cea8a93825d2713eafa7e13230c9293b29e2d52f0a50871729d84099a284618b78b90acade61c478b951c988aeaee10656cc32bc172ad99d30e5c4998aaac23042a29d965196a289993a9f8978bbab630433abe15e1715553f53cbf0b713f0ce96f10a5f53f57d7717763cb397313314927c608b912a175271491aa4444cccd28423c5a47753c9788885b8ee30c1469f8d64bd6513f16923a222528b923c53c2e45b91ebd85294630d3b05b13f30caf17711d2845b85ba920a52e461a76444bf33ca9)
(k 9 21 0x27c678c323c2dc6b5249d8af0a492ab9987232a7812a1b45193353ccf27a09f18d53d492c20a7a8ab9a624f45144f57367c27cb514f4cc51a4e0a527d690a9a768c94e56c5fc27d4927a14ea79962e628a5c54f51c59cbf05f89524ca884a99611b27ca110213e12ac793d2bd2f06788e97e14a0ea5f95515e32d490acaaa43817eada7a5249730e29249c66ace19613a5b99718625c4792719e07d2dc378e118625c2645288759cbf4c49f10f22d3f02e4a88bf10656caf18252c2bca163cb38508c12c20569265cace56c544af17eb993b22232c2e41b45f89f2bc544a794759449c538b732c51865a224ed310a294e1f42626a86a95a5c84289399e618a51912bc1cd1d0b92dc23a0f227a4e6185c8339866794e08d33c4cca29aa1cc4c91e11e528474aea4e4386789390e2949f145266578478530931acb708f13113349cd528a59433d1d09d99e534a55a54f15f16e24e47906296ad811d294c2ad25b8a2853a3a5342c48d2bc2bc7d32c30c5297e1392fc988ac94d276998a6a4e17211e5285ba3a28e9388e8ee0a2234a711d26426249c5ba3ab884944794aac8a284697e58a9e0b3972a684cd4d2944c493a3a15623a24e529675155d32d0f52416e29e2fc5fc8f0ad59d331aa46c9c853d1d2baa585654f1969385fabea493525e2922928e8329aa3842fc7910f2349a97d0791670bf23628d4f186aa85111a29e2fa8791e57c9a8e159423c6785c97b0831729982e56746c43caf2fc274878b932d3b052852a1e5f45c96b59c16e87afe16e578ab0c309d5745696b15d12e314b591e32d5b0532fe67927445314fca9)))))
(br 144
(br 106
(k 9 21 0x15e30d551652d60bb19a9795ea694b0464af4bd4714b15b14e2e4a14f451c7709783b96722e61a9a8f8afa920a130c868a4abe52caaa7e24c4bc11697ae64f45c8934a425e5497114a33430c678b99471dc4d54b0c319aaab2213518654afa2e4322569552ba4f44e9021551dc1222a45e48130c4ca3e1e847823cc32b430cbf173296578b91e42b45296509d4f42bd4b46427e5d8bf17213a5446d1223347d0932d452c24c5ca5e4fc2e4cd22d450b91730c8aba5d57327ad099d36a2e617e8b95d12a4e827517594594335f4554b99170da2a4099594951dc9e8bf172192c099a15554c5c53325e514a696517d2ba4649517c52cbf965544af0be8a29535cc5954d14d4649f89d25419aafa7a26a368a68a293a2be9e90222e574684ae971174a69528f88b0beaa219515259551555494c45ac5455d15f30caa855c5093f0ae8daa4aaa52c73093066aba13f6456b0c4648ee1865fc2bc71049aaa2846191f29c5c8ba2e619a634184948ba2ae3981845d684952a29a83684b8c315e33cad0bb0d61d47d0a13341ccb4a9a27e47c578ee238a489326a55caf86f11e5a8234610da2aa52d5106b2b425426830aaa5145d0578ba0d85c8ea12623c9f91f2d43349d2a413a50a7a29a29c3a94505d15529a5393a4f43164acaf1722bab48c314261c8f9491cc4f53313536ad39029383b8a71562fc45ca514b24c0e661aae0ee678bf99a0a719eab83c89352433c650d25c89f8a711e52417c478cf30c498bf26a5085cc13854aae524a711e5144d4aaa4e1f49e97913d30c1bc4e8c34fc14eb994b27e1fd1706693230d2b2bd1d)
(br 102
(br 95
(k 9 21 0x54cb09352362e4aa8e1222614265450ea9e93b26227a9a94120419628e578692049893b0ee5045a8da07513a594aaa8a294cc8b50ca1025c9612529584e93d2526889593114532ca091127c1a44ed1116a12e4442aabf967222438b52945b5294353f0c397313b59cb8a1a1d4468991c22964fd292b6102a6830c4ca8a5545a86594d2945150d4ac132a08c32b658c68a8e2ca9a85c90d4952f08692565c14ac38284a557c9497330c25cad91b030d3f20c5c836b0e4953b0ad986518369262a60a55344d49595b64c57d7b25c2224d5874ec8db1618f62d9f0a526a24cb9ac611215241875057c0b62ca317b2ec4356312e33ace1262049795e18626444456ce12ba1f494899514b28d11110832950d1722d57702e5352a6b495f2ca4444d456cc32364945a89d2942bc61a820b9204a08ee3454706703fb26b98c30c35a498897019e0dc835ec3fa763459f020d4516a30c68a769f81f48113e345630b1ae62e5772dd1f0bba7a27ead8aea364bc2825b98513b27d1f16b4c447d250989252dc1dc5b93124a21c57a8a474a91252622044c860a82a384fc8fa522d42755524a46cd143c0534a532c9d0812e5310934d48d86581968e93a5b553126132182408752e45b43049346c0fe4095e9e84b89d153534528b6a36928b686097229a274c29028f8a593f4a517)
(k 10 23 0x408a2a7e0b928447447499aae142514504618ee9da7e24a5a51133d2b028a6199e2dc3ea7ead888a8e092a7624c8312e9781865043b132958972e651c2745142749596d5f4b08bb1dc4ac2f09586496d2824d489204470cf1265c85c9610eebf92949c32e4a44ad4526a4948313e4352f01f42546128249488a4e95895a5e26287897a1a2f887897a56ad95e15e8b84f55314d18692849a6a0be30c35956035aae4fd6d4a43445fd4124a11c12a4d4ad14a264928409862d483056ab620c4c8449861862565286f2542ed2525c4d4609271a22ac6180eab2849a6a5685695226a6086520c928b515c2523695f11a20c4c8a90a292a54cb99655349aa825756d09926ada81569aada644548835a40834fd355fc2ed3108d494770a08ee3449892514a304ad8991522d4670c58be14a9e9350ab4c51727c11254c3082389351c9f91227c5287d25c2d4498ca28e9e8338fe12e5689d20c25ca10ae04f04093e4493f06f54c2246102724a4e9069391705f45d92a264970fe11a369251060bb25ca105148121a2e6949862645b45524a384434c9224770498ad94a4f87f0891274d4869452045b449d251dc1026187d24a19c2e8a321a41857c7d14d504ad05f54520451529117294928959c20ee224b0a6a4a8be1022825591709724c4c97257826a4aac254c9e88b9721a29290d1450a295a368c88ad55c2252710d2522984358508113f25494840b024d49395a2f89296565c151435854ec2e444a7a09daf6419472a664c93a560b68da568c195b224958d63444a4398af1654eca98a2925172345272ba24eb481f54529a5a459cbb5b47750424e4a95b0ad1451269490d20c0a2be9b12242d493152418290e21f4370930d625224cad22e1f5ad15315720d970710a2aae418a295ac08bb12734420d2506d28a176988a9a523b88b92512e5cae60a0a8a4495d14a13e5a8528b54f42552506d2e4494d143cb70a115f2648793516710625c49caf16e5a45ca4a12abe8615692364a4c30186afada56cab92e05db16a28c58be1452049a9862e56709f906099254af2dc19c9e9256041dc614950775141dcad8ce4953b095a8a0cea99291729381dc5b91151493952a099e8f82621328f847d41204bb14a45c9f09f2a413e608de2e417c3289f2ac2624f88d1322a40e68b9564fc7711f1fc5a83295706545c1ed250a90772ac4f8810655149712a1412b6a984fa8a07d27d4d09922e9a84cac223e9491211726a51419ca2a4a12a4c91211c4b8b529427c3e8939c22644a8988b91dca39760ab51c4f8771fcaf06508903ba624f4af45c5c8b51761ac11c7f1174fc29a4749d27a5844f4bb28a4a45c8c116a938671264384fd2b14524a49c9593b0da4f44ecd147c2c6a685ca6a47493834535584928b095b256a990d5a45a413a9fa561fcad90d61c6bcb3895b1e2c2bf9970fe56d550a989494a2fe98a4e1bc3fae611229a9e93109e9a245ca511f4950f2dccb))
(k 10 23 0x22e299162e6328cb2562fc45c4f84d09723623410e9d93a2e4bf02da7615b17eb187312e2e51f24e4788b8bb23233c478ad9125789317d14754c27443c2251f2a24654d5149791726a1122753115327645d6532c444a28b2a5e9595217d23e22e9e845912464a719e56c6592b15e6485b81c86595615623e5baa698845c9d32422e2a443a62c585b94d49c8d88f8ab30cd10cb14d0e65d8a297e45c1b4b938425222211259458d732fa52a8a504b486585cc8f29cb38a2a3230c46d474ec29cb90952bd1f057afa27c4788927a27a534499a22f65ba761a7514670e609f15d26a53a765a4558731852d25bace17e3454715e8f8b911f30c59ce104fa226245f88910e5c4a08af153384514a38a39724f497a9a87a4a092a3e61a2e13551459c2dc5788d6bca3a4a448d10d1554569490af4ac5c85ca7a4a54d0528af0890532944a93a928b95a4bb8948b93052705b89f22e2bd1f0b94eca59554fcb50194bf196555172b64fc14d45c952764fc5f8878ca9885f99e0329969ea4e12722c3e83b1262fc33c32c4a8da19e5c84c97e548e11823452b1170c7a9658ca291b276a488f2be55c2965f8af0fe43d3d10f29257c12eab834517262554a711e22e5f93332d8b13313b26287afe33c45c2a4bf4fc28a4a4c127e23caa827cc15cc524b915e2a527030ccf1969387315e5741ac499523442a4bf0755cd2b068a7661c196c385e46889d2fc6196e1969e854a562bd3f2ee55c43ccf56ca5024c578a595d524bf26a4ccbfa2e17e9d854a7e55c27c2dc5f93f43cbb853aaead827653ab64f49f99e27a9382d6479732dc4f85c8cf2bc608aa9270cf5f433d991564a53f17e9595a8e80c2bb8b930e5cd6317327e2924fca085051112652cb951430d5f12b27e578bf94919625d1d2fc0a52fd3f2b62bc17ebb9872b612a56d4147458ca733c3245f8a49290875343451929652821d7b2565785052b0b90594a90965fa822ed671650692954b4fc4bd5b09f8a72fccb4ec1dca293b0ada7653aae0911522924fc6d29429c952ea15c3b92516a1020a72bc6089116a0b52bd1157c254c30af46413a578578ee22c30256cad30a5cd11029c452745c9023042e4950c112a618578b92d5410a711925c09e92eaf92532454b120aea5641825ca717e63d5f5942bc6494d5cc5cccf93f2ca5b859d5f29a16e30c53aee56cab93f444a551430c11a6198f0ae8ee8887d077244498c9054abe3048c85f8892d4a505f8ce238678c315d6715e15e0d2222a299e1f45a8459721675054d0b53044885955f15f324c397d2b64a4a6894a720da3994a5385153f1652a45d8cd9864e4ae8a28c364c172c995b5cc22491083272529192dd3b47d0d)))
(br 135
(br 104
(k 9 27 0xc1262098823ca91749caba16207a194bf1924e8594bf0bf4a41129896e2c46491a33a11a8896a4f4a50a90a54e429527315250fa15d2953b1c20ab17e585312a617e8d89fa6e2b208d5945d5111634ec444b72fc2ad1f13123e3b852845ca516e1fcbf09f284554bb0bf2d4294ab32d2909d2621fc3d88907b1114c42729484e8438ca9b91b29409f15c4490e53c8d9325f85f97611a558a78659172ba9b898a3e0e6a98358a52acb7494cd09d92227652a320bf11e11e358cb2943d8bb14e12709a54c5094a14a188528fa1532949d85f922314a55dcad8528e64c4708528fa162c2898a4a1e85284a14a2ac5b8a92342ba2ba5b8b12942492a9c81560d65ba3e1626594a0d63db1a0b70910873155d0911d43f8ac94e2c4a5154574610588e63684f832cab24e0ea13f13e6593b4e4694c5139634349025282aca55940aa5292a608558f22ba2dcad0658204c10ea16e8b8a72a69c869162528938da2ecae8610f21dc88aea14e2fc9f853865823ccb2a6ae89fa76444bf2943d829c6594a6084955d10e27e27e8f8ae8cb4c45f1520409964893b30488823eae8731374e43710e49c2722fa2e444a527c0fa9c86d1c22a42057509f96203732c32ca7222ae94a0a52224f9171563d817e27ccb4e48c8a13058d2741ac19c4193f1964f85b8de1961965bb0a5dc20c5b85f0de45d310da176294338f61964dc2c66591f4c45b9770da3b85b8a522e2b42f8bb0f63f8558cb1461ec3787f13716e294833042ae315370c12de2ed3b21c0fe0f6aea6e22221d31008d3721cb194f26247c65a7e1824fd9705293f21c142409321422b8a35dc2389b87f19c4dc3d8991dc4fc21c44435aa6102ae94a14a6096e1964fc284a545cbf3351d)
(k 10 27 0x11f2b29482228f95e15d07d20cad043a6247cbf13732c59c6f0891329494f25e668b11c2295450990c508d2652915b2bc2b688a629e9510cd3049c955056853c429111f4c51822ea264cd38e05f2b4a7b3e9b83e8669972f2ab93b2c619e9e94f14a8f84186699623cb70cb0658eeab88f6140c51dc7d1823345b97e19f4dca795718222c874744444ecbf0cd314b507d13106f2bc17e6285c84c97e678cb0c51b45047b33416e9b94a19a9d806786e988a30f64ecbf33457a66a29552a21591325f8ad13b17e14a1dccb53c1b4678c103093e2dccd05686e33c911572e43764f8b71cc306a7885294179264bf29e2582642147d0ee5f957106444874dc0a559488a6e1ccb193b15e17e658a78ca06e5698514f65c4dc1969ba9e5b95756c13a0b11944194a2b45f96e61c53c7714f2642dc55d45504505370a10a13357947d1d05b887334b505a48d11128a162ac8e157424e529315352508d4e42bcad09bb921a5087314315376ec5894a14a6787b04d1b429455d5b1d42942c252afa504508fa24a17e62877604236ad95a13724e494a50a52aabb849cc52f2b495b11f33c444ad51429c9b86943ab1a0ab4dc9892731492827c652c4a50c513e6781f4b11ec264a295ad689f97916515aaeab207514f24e4dc45b76594928b1294294cf1429c8678bf15a10e588e10bf106528a13042a6494aa89a0fa589790a55943a91a0530ca9883294f1310da478a75a42954515a1ec6786798216211e29dbb4e44c4568ee4aa3a0468b2aba52a4a2b4a696aa49524644e45c98118529a938b9a620a12ca9b85b85592727ccb1720be1429b8528c52ca2eaab8408ee27e2845f84693eae9962e53d05753132c9b850a9aaa85b8579964a99a17e0c0a4e2fc9c8cd0659315f46693e9e98a59456895304a884a49ba622a45c827462aba04eafa1cc2bd1b156988b909d49c7095218a0b9196ac8e12a49e9854e4324418c516e4581e45314f2a44492a5282dd3129a26227c13eb8827d3114aaeae61b413e3694228e578a69525f8a68a0898932b485ac5ba62948691c216e2525f8af1c25299666a4a01391638414e529375343d9930e12fd251293145348927e5dc22cc12d4192be9292a64949b8e146414a4e8488a50ae2ac4c45293a628b995e09d4dc5f8a52dc262a49291371252c254a9e55c99941048979322a796125255d4d05295242854a7e65812632d372824ccb127e55c2bc04e0966597e232578ab0b117e1063596e1265c94a29c5cc658418c3919131494cb2946d02c4a52dc5392a54ad209d4c49f8b714e12615e2fcc512a2dc5084597212215e5f90614e4e822cb121424a578b9106548b093716e1bc5f84f95e4a4538ab09d13e156548b717e4085890a1525c85492a6594a04289314e9b827d3f32c53c793142bc7b09f0194c55254f1424dc524790cb21426253972528be9c8428429960b48a6604ba8bf2041bc810f61c49f0921f45c883156658538450fa2746d0d224e274931420428be6049394e24c3e8a122c32ca929453c5085289f1261f44e51929c0d224c9d09d664b89492fd6509d0b10fe5f8752345d424c9d2542942fa9c87914107953c930aba9e8c89c8d25386590610a13e4997e6285f89394e5685085094a5d4b730427cb99570d61521734a45595e18ac5937126126274b70953042bcb932c438518182b2a9e4dc9f04f93a3186d0a694f1dd7309f54c5344f9422e65c8659ab30214a508c52042046595e15e284a92fccd47517))
(br 141
(br 95
(k 10 22 0x5eca713b16a3356704ec570cf1026189da4a11a1684c4528cf2443b3340fa48a325a4244c1052a7630cb54dc97819a98a224eca780fa2649d8a513a5045a98a25caea2226e26e6193b334a7a8a9f8618be66b6a29535444508b2a722742847d1264ed3704453f335310a12829295313f272a481dd3753c608a294e8e8142438334a130c5a45289c8eea48508969b8295494eca9810e1dd374fc4fd3b042a7ea989fa6a25d3115e2d229629d310a710e2ce6689889f99e19a4fcc514a9b86693a172294b55144c55311f5744fd4905c95a274aeaaa1375040975a4a299e6195d14e4cc56c9989f89fad24ccb893b2929ba6257d1d44414a4ec8898a186568af46429456461823569169314518b496a9ba6a292a98a4a8e19a5785751f53c4ea4a548334b48b915e928a902c4214a929424c578a3152294215870a666a4a2b53110229e4c42049f99a9e8a781fc9318609327e488a327d6509f19a508284cd1821354c4b495514a4fd372040c15f4928a1594c7850b0254831a5a43fae6604998834c49f8b9b2e578102c598213f15e4898a1b44c4771692a4304ad5251d45c49429c14e2756923a2ba988c10a94d4a4a6e4fc979471391220a74e446a4a2a49aa2e2ba47529232444a504894f5248f8ae93f2729d94111d4d447429d5d4a488823e52aba2769c9174944749c89ca3e6198a27e26e2b95511127e9894f24a19c3b81dc915cc9789293d47c0a34dd350c356c6092f27eb385cc8e93524d171174a4cd03353725e19c8b94a4fc949192d4d1057a724cc9a96516d2fe4d42aab29112b2b3858abe26aa08335352722aa88820cb390e9db0e23a2829c8b3a76cb84192e08714530c4cc61a3a235112da13367c33452986235650a1266a7813e438c3306218ac8c8a8a474910ad1dd494dd3f0514833469f8a704cd114fc538a625cc59736bc13f4ecc08b995e524a51265c42956511a2c4a0a5e0a29392929b9864eca782be5394a5b44e525282c2a3e1174fc538618bb0f623d3727625cb998b64c30c22226a5aa8a11f30c538499722ce97888b0e45c57ab229e30c5caca2222bca78a71425851d29430c22252a3a1fc5797125e46ad213e1262ca8e99a26a5c8594932345a85148e88ead29b84dc9f5942389b92e1492143484723e59c4b93b4fc25d2f05a450a7a2751d19a54424d6545ca50a52c4c101dcc361c258528b913e276282b294921c21c8e8ee03b29cc31553354f01029f9421dc9d91161d7f0a9b0a494d0ae61864b8618c3a7613a4cda11460ec27c2bab5a8a28c5954f16b4cd3f02ea3a20460935222b4851969029a6610d3f1025284f8a2a765a49f8cd13d3733d0d)
(k 10 25 0x1651334342b430c2b4c147414ccd24a1462d414ab48b52842b4528b518aa493e5cc24d4f08e856986418b51fc13e5089329e4388e87f1ac31430d0d0b90ad4744354f14f2225153105330d3f0c54941355145d95a4cc5c93d04f99a152a298a276a4856843ae629e2b40ec9f18a2540ad30d8355d3f1694ec0fa4fcc32f227499a2213e27254a928e8aea321769285d8a29352b25044697253c3f8db90e4ec2228e8c78815149d91e1422b49f18b04bb0e548a4a7215a2a46d0766186ec3d95a30c55c6194215a4b88713327455c4f952142266494972e4cd4347733d3728e08b9729b8c519a59c989294bc57808ea7e27c434c30853153713912512e54b2e524cf16a59c8f28ead85796b099a9edb95b2225cc26e05d4dd6526a869112e63145ac7768c4ec6057736e61d7b11d21a152435375242f60d6a98bda7662c54d5b17b5250d222af8a293727652413d3527c29eae83050d10d0aeb1626a298634dd1d27c4357b2a6ab815756cd1a9e14f574266bda72304a299e31a27d374345a931252979671a251c4c44d52f04f5391725286d15a2a4a880854f4a52628e94125e2745698205f4c4c516a15d16a629552a216a9ca5209d2941a25289d30228d3916a9283028692926255cc32254f11d1690c32956511d4d4988c516a17218a988974940da4999312e284978cfaee27d730c101d4c1162b48a912e4c456a3a2d462a929ba2e53815a26e9f8c34749a85493b15e444c516a59c6891e16945c514b4817d1713a608974740c118a24cc994a4fa6a2ee54c8b95a16953cb50a51a22a44ea620c0a925753d4a40529a29296a25c9885a98a51454ace19e2d4ae8a909d4751129d2702b455cbd9375049f51417c33c9882f93e568b9515410cf1414fc77054a824b84fc9f0d64c82a5352bc5144faf659ccd0aba8a13e66aa6146bc85494e13515256aba152a48528c50ad1944fccd1122bcb50b6a6a4c53d0ae96a4f44e93109ba62669a224e34429449c609570a519e6284f99a2e4ad85395e9aae69482942a29b93d2762a2939394d45157b1625c426a9889b858a4e11e9a94a27a418668eeae862862a6a2d458aa64f947024e5a95d15616a5886d3443c89528a5289d0ee28a1a2528b5314a70a312a4b86699e14e2bc334c52fa0cd4c46886b2943a89d1625485a8528c553c9e89d927262504629a2a4a4a060aba5b4a51a2254048a7a9884f4d1294a713519e30c8f1390c12725280e6ada8a4e53127a28a9d95329e4f98a2722d45495e8c8182c587716a66819a239060833349711e19a2d4888ae2ce5a47730c2c54f09d0c3304ac8254469864881b55914f1654f56912f26eaf86095a2b26884f89a8da8c8a796515a5c94a12228a528a91822d48929c32412e5caae14e13a1bc274813249f8aba82495450a98da18c4f93f2d45dc9f9862ee106b983b89329e2545aa826684bb2e57829c9f1370bb14957ca88bda722be61c9c9825f459d3729c09eace1924194e595772722a48f2949f8774ec0b153c770972944785148112a2341b45794a2c4a724a29e61c9f8bb13e23ccb9374ec0eea082b6c588f1592bd412ee304ad27615a2823ba9e14e929721622b41bc518468ee4fc5295227e609862222be2b6ab83ba6ea08c924a2942824b8771ac1f577334cf4351f))
(br 153
(br 134
(k 9 20 0x33453c5b977162a28a0a3a2dd2b08e9352fc284b75544ad112924a53f24a52c8c825d2b57cab8182a78a78da1f51d0be9f8892dc0c14745f06e62c4748725c4ac8e91128a618182b783ea7e16a6196e5fc30d4f12b21c7f0b7095a8a59d6f2fe16947494a7e2924648e92b53ca52be13f02a5114fc49a3a27ea78c12dcaf99a29e4acaa94f4a4b494d282b28439962ba5352514b444295190b2ad2162958a6a4aa281dc931391822ca5b83694a5083446093f0a6438438fa658574ba9a2a78334a130c28a4b8a294a54c2eea2a7a50432eb4a9a88a3a524bf4dc16aa095f4ec06d29e5b85b94a29ea285b98657c27210a60a3a152658c30cb514a488e8a5444bf4dcb188c95e4eca71690c30aa8c32352927e5a4bf0c34942725f97255c4b817f63c9f876dd8aeb465782fd6729e668b4a8a2765149f9969788c86189799a5f95f28a4742dc94a7e0af12ab29492520cd59408f6251d25e205692765245309494e55c2fd690dd8a529d250ec2941bd1d1925dd5f04d4a92bcab93b14a23c4ecbf1861dd1953c0c95a54f12e2dc5a4bf2ee5bcb3853a5229e8c91111d55c4194162c4742ca529411294744090a46414a94810294b02668a91811392951d0c58834755711d2725451928457ca094d4441520cd10e5bd652d231ec5a3a8888898653c92a8a5253711d14a1353044749a941302549391812944dccd2842c453cb90648ee57cbb99a214528a313720d5714129e5789b857ad2888579375152b33c2fc26a4a4a51561dc4fcb70cfa7e9b8ab8cb0ee4b85f96558d6d013558d3f2bebf97e25c58cb2ace0ec41850a6e61832ccd5dc5b41266697e2dcb903597e59ca71632bc9584b89c94a1422c2304c592eb2850afe13a302af94e13a126b28c1052942669392fc2dc3045748513514a9c83443694a2ba4999a2a4bf09729c4fc6f0bb8beaf9963162fe2be4ba56ab865858952334af47517)
(k 10 26 0x8c91d12749423c564139255592ee9b8b2a9e2b29389289498ac0866aae678334ad1862845a9492824e4954dc9e85249549cb71271492dc2dd4f2ae5053514f4c41421fc951371dc4785b83b83b92a2ca52a6e28a4792733c49c478ad2aec0853d2732d1d04ba3a4c44798129226e679020cb12e8e84e8ad33c5a93518a8c814a49ccd18a67856aba2d51111d0b108914a57c294cd63ca49391aa23a9a8e12c22a6aba4e5048c93125257893a8e9586a9454bc1451775bd1d0874a42dc21c5b8d9aae51455c5b91632d1d0b7445371772bc6aa564bd3f17e0b933c6691d196444a384742e55753c41822a4a1425f89319644410eac8ac97e11d2fcc30bf57c17e8eaee3542fd451c215916eb284755733c65a9e12e0cb0dc4297e278a284456f12e678b71aa47a6e222494a79452824d4988af51d2b13705a4aaaca4ec5088896e5f820cbf0f66585289b93a3149d91e2561965f92e12a2225c9572a61591592856514f55c6cd111869b99e17254caf4744742dc8885ba9e5f967088a6e584aa96733c3225f85f81dcbf1c266a6e23c5b8cb15e9893b16aa28d526a9f892a5e0a8ad2658c12ae584a091102b4a691e5b939097494af94f05b94a25c2c51114d31430a92912354af1821111814748f33d2b14f29c98a4e0cf31411ab49312a6534534b9156928d5524a9017e9b9961652aea69774aca59673348c8274b280bec594a1dc2046d0554b487b21c4baa64a4cd32c5497e1522942e4568c517e2741864590a13a3b8ae8bf334116498955c417e50952b282fc9715624c5b814a3057513f5548121c6289514e57ccb4dc4fd5715e04e95e548204a52fc294b909d2b46282d6af8be5fc4385dcbf32cab87f1572dc196b49412be5784bade66854cb782f26e4d4970fe1265f98295a3a2624a4554cd26a6aa2e23a2d432ccd053404e5aad24c48f05f052ad2c797f29c6142fabe928cd1354a455426e5389d29460a3a9389ba2e0608958770ab32ccd22e5b88f2929b8fe0528c12ea8e8cb2aa23a9e93116a23d374fc978a992b26a574a481962ca4991129666a9a4eca49552ce948a693745c97852a322229e8658a78912569f96f1650a10ca22224ca50a51d45d99a1b4284791821264e46098a9b84891e19a314a9065819aba54c2b93f16527e439114dc17c7714e0cb4e44dccd45c508bfa764ea3a2de22229e445310b299a54d4d11130c21c619421522745a49894a0fe5a9962624e495850aba8ea6e615252fcd1))
(br 106
(k 6 16 0xa488f94a684b08af245732aa2842445855729e1ccc08b15a42d2c6858a8aa48e12a4184549613344e82a49907095225cc3093142458b4858a8aa4a568e93d2a2122988b5)
(br 142
(k 10 19 0xb9961524a78911622c25144f8b114553d6916220c9b9626595212a478b4aa64a55d08fa9e9f8a722e4f416207d2c4cb5249f8a114e0811734f4cb45c45cb91171e5390204b71860ea15d1f4b111e658b922254a5613e2045c8a127a32c4f4a7027a3aac24083a9728b832d174a4c11252aa2943053d11f30a5549ea7e33c2e42a4cf0a919e588529021722a48b08b0af11e478af23e4b88894a1263b8a799e548be8b914205f1842447d11624c6792a5896e2d28b86582e51f2dcc14ac3049294e04ca7e294b10614e44b8a693f2725a4a918224a4ac2c53d27e8b815e21c70a561f4b12542948f0c129c9f27423e05ba6e5cc9114624c58a721b44e94a14227c4a87509b8e64e44089d244ca84faea4d4c134422e589552522ae3449d27e4d42ae30aa09824a434464491275750b111f5d46786513a2e4478af28c304122678349829a8b89372be5ac8894914153caa93b4fc19e5484e92238422cb127a0b133c9f0cf3052b5141624f85e4cf0c25486793f27413e9593f304214a704f94a68b02568a4813aae93929e4f8d10ad23d1f10e45c08ea792524461ad227e3453910612a5781229c9968b85508f13e4dc2986b19645ca90234910aa9c93529c45c958f252828d1f09251432c9109f0932a42b4a527a122688a78a345c524b129c14a41a566085a4a68a98a6a9e5fc9ba7e1066093e21c15d4fc1f45285284e2bca913f2551f23c8b8f611e44427c5749d09115d2748f1491ad2b09f30453820c2648f27c304950c1575350a313f27d3909f2ba29c15a9b8e624a9c8958a507d4d49fa9e22229c6b2a4cf31432c4ac6189a98a2ec1022ed351964a44e9821222844dd570ee68850a2e4f832c9f21c13a20c9b89b8ad276bf8c69424f4aa83ba9e18a6593e21d3f09f86d32c5c9531465141962fa3e20c24c9f8a518a9583b84090632d352bc23e0f23452b22ea6864c9d88fa22a0955122159445374fc17227e9bb1a55c2f9732aa27ea288faee6589591f04ba3e53c2e46d2548881389a8a60ea2f95506d254a2888a4a65ad22560532549a8d147cc10d1068a3e4084091732c27c68a522745d94a5b85494f0be4f429e29e4a8d612a418a90509162e8474ac12b14a9b92912b47c830834d49f33ccd)
(k 10 22 0x30e8f88fa622c213f27c47d4d161152678af51423c30ca0a3e15a5cc9f13729cb5169554244a09690a6a3e2b457952988a28c296a65a6a16a28a2d4a927e544aea9209114a22c4f8b92d427caf26225c67a560a996e29cb5344106a685f2c214d4fc834dc4e8b914d2a4cf13f1dc29aa095e26a26aa0a3e017c9f09f33c574dc16aa6a5616a328b954452ca98628a55353109a827cc514d1f05f04f9373144e9062d52b5a413a17c4d5373141371324084732241a56ba856856902b6814ab0a6a5b55d0a693f13a2a49f0ee2d46145844d19e2ec5282049f93e2d44d5532b420d5d47c5ca8a1322dc1325b9522ba1312dc8fa8a13e488fa2d4cb09f8988a52dc1d4834dc4e82dc9f32c23e4fa56102439a266834a0da36240afa8b9825049b89b9a21a24fcb50af514679550c127e33c658a4a3e1a29b88b95e5555d14f23e4dcaea9a09ba9a53c6153d2ba0874dd3f2d44dc6794f09f19e53827a5aa6e16a2ba9b8c33451f0cf0cf27e41a9630aa898214f19e5757329232d450b509f4dc19e53862a3e2e4c12b4aa86148d4e5351350ee27e9891728a08113e8b93527e9e89f95e33c3440ab982689312829b8c6a7e4f89fafa33c57945054d3f1572ee54d4d4dc9e897172514578ee0ce25ca094532c53c68ae68f84dc6593122e21ca292a25c688d616128ab784ec28cab8b527c13eba9129b8d084fa62b986195e1829ea6a26a6582d53727e6890666a52047a56489370d119e2f87b0f22a44d44dd3157417c6793a2ba3684d458a723448b91202894e1226785495e30d691722354d0a69312c488a8a12b4dc28c8f05b9514ac5bc26ea895326211a5396e324629a245c911721166141224f841962ae829cc522e6893a0915a4951552a2644648e10b49224aa8a1c20894d48d13530244426ea7a620b108695b0aae85b93a1af15e95945292a684186b11e6882fa4e86732c5ba2e04d2548889d17216e47c579964b82551f11114512a8f84390a478af33ca929416e29eb78b10d1274870d154c53c959865145c8e109591e2744ac6893e4bc23c0ba5349e96e24cd113a13e9594715213824cd129c09d1701493e18b29cd164c5794a05528e1bcb73262bc62912052ca53449589503794a8bb0a2bc10e6585489514a478a9a3e10e4445889114a514a714513a57ad2d785289d15e3d96a07095ea28514af2742bc2dc488a1234274a52224f827d1f4d425c9897213b16e2e42e4a113e2bc2fa562225494f09547ccf027cb715c13a8f8ca13a528873445344b86594a3241964b8af2e51733525))))))))
(br 111
(br 104
(br 92
(br 91
(k 9 22 0xda5e91111a45c1bc9923a0fa08525a4c8bd08d2ac6d0bd11a2f80940f25a518870da5e8b115a262558589322c646ade19a8b80f48aa3a03f28c8b88d20c2653153428c558951321513351d2424e4968969814c5231692e65945849a97a22a8884bd31524968a23593b0950ab1fc5188b15b4fc218558b15340ad2543f8ee234a68a22e607728cb11ec11a2889948c07a9f84292515a368928a245ca683685124a9882f4a32621cc4087f29a2f87b01e8e617c988af1461ec409561161231dc5587f0da22cad07a5341552965d458a7e4943d2622ea5688b4743d92a358534408771b4918610950af1b4b10be1ec558910ec12325e358358a24c817c5784087a3587b2540be1ea9a2444747c26420c1bc2148326458840a2243c9da5617a3b89113b0d61f4888530ee4342155908520c4699244822e01946146588329152642385692a24422c518950c909559c831624ac890449321124188d15e1ec518ae07f28c588c20648444c9215a72725e87d29a0f61b483042a7ec582c54d11515a5e92a12a8b8a691227e2c48d10e15a48c32448c44a7a4297526215a48c951694546e9352646b0b11122345e89185887f254ad12229a260fe45432862c990fe3e8348570fa3c82650f04fc5f22e264a32261b43d88b20c850850d63082624c8874ac2650f22410a3691a09622cb107f106224264448871628792a244bf0cd2464945253b1122224b49284c9112248521a4d421c4b52b23e2f84486d2ac3344189105f9224b41b52b2341b51d53410f2c485171222614ba9324749a9254c41624289893220486a2a0b107f2646d1222342445f2b4a7)
(k 10 26 0xa69232d24fc39851d3b25e33498807a35a3a28e8783585f2b4308889128f8ae59c4d40c6ac86d4741592b4488be4089908d2242625da220890ed1529c08928e29c4691e04c108530d69590e15e1fc1fc572ce06b2343090e224cb14d0ad0d68f85453f0f64ac5da3a49432d1545c1612d24a92526a8f88faaa2429e93b091a3e5a54f0af0e64ec0fe5d99608132ca30af2ac25435a9e988dd02aa9888922a1c8271024aaea24ad485f0e211523a0be9a92528c468966582ce06a4553128c8992532c5d88d1162645909912a2ac6b21e13a2ec2fa2743e8850955543ca62234898a3a564fccb21e13126a2ca2228e11c2c93525e44c9f90f4b40792751511a16c3682c95e494968965f90e14d32c2044285f26a1ac6e92521d570cb15f2ec43c0950a2baa622244581455f29a5f84a91a5d89a915164454a311f2b57711d0592fc53c5f97643812aa69760fc4caae3744442420fcbb2549a84d5774e42bd150ab88d1442fd2d0f28ea2621e2625d85f8a359c28cad23a928ee11d10a2245bd3547c0a20f49510aa68c9a4a4544d52b45c1b49282042a8368c64595a28c4c91510e26a26a4684ac6d5548a89933443c8908992d23e25a958964294e5882887b1131254b48706b15c95889a2e10e55412d21ccb0f6b390d0d62f822a2b47744c8b824a9591d22e4548732cb10658b222a8b889831a2a3b87b1fc2ce9894d2b653c9583692521c3d8a7906a382f83d896a6a1747722248ca3a3e06d24a2144a8a3a464544bc7b11d45c6b09121c1ac8909d22e4183589d12a20c5f12313a1063d8bea6245444a2608a9323587713a23e258952c4af0af15b08325418caf2749094b00944890e1dc4193a5181dccb1fc21c8911f1211214543da8e55c448ae4789587710e458a384749588318c9d09d23c51c8504b2244688e84789d51c428832bc06a2243f89d51c9109106b11d51c1123289590a2228aa6226247525098b0e86896a262449d21c1064e92a10f012829a1e1653116945487043a1e2393ab38449150f61fc4fc8a9468b8bb82ba8e21c4889c83fa62224b699a26a8b88aa3a11216445444a6208951d1f53c262368419121448b93a23e4c51326422c3b859c8b0b24e92b01ac270a644c454592744290e09d21c928892bc4a9172c4bf0439960d621c5711f10e32c5f01ac9147c92895a2a22486a2e23e12147c0f4568915d4a5a8e479565e8b3848d4f494435151174fca484e51529e9d85382ba1a14e9dab609d91e9292d0fa1692b69289a94e2149fab245d3d04e94e4b43e8510b094e4492306e45d2b0919154ac4acb12b252d1d0ac8ee2b22d455ca39561472ad5b22e22e2b6539251731dd3b22411229ca58b4a765a8650b10be9a84e53b55429c56c7b53d3f03dab64349e89d9594fc888da0f228c58a3a15517c879251590ae2ee1464c8ee2e2538bd54488a468f81cc891161444187b09f8b218c2d4a705647747c1dc3d8d627e3783b86ebb81dd3524a2b94609948cbb16714e8a82149a8ae1ec418448510c61ec7722a5784489295e2ed1744cc905daae176274484af15a328a3096a9a10e9f8579120894b44cd4d11c5350d10f2562aa4bd474c485023a1e887272a388e2b45795725421c21c7b2d4e1))
(br 134
(k 9 22 0x12525e5e9672442f52b14e17a17a978bf14e57a621d464840ab20928812b248a621d447c454979261b43d833a421225b87727a3a88a93918cc91355341dc242488a32dcbd0bd17e29cac90e16e4f8959b657a9e05595e2f5314442ac8d0a12221120a72448d08128c244af0428b529c7502bd411d4ad13911a0ea256348605392053505a9024494214e13e518bb00ea9cb2a10e9896a2145a5652842845391a2b61429f967116c183aae28896e1461021222aa7e17ea6915262079262438b991216e2fc915e40f69c83d8890f21a53f14d5dd170910aa4c42622353912227445ab61a473057c8921c27e3993109f57ca10349125783995a22e4e4a3624bd03d83a9572bd5b05a8ea538baa2e0bd56d850a71962ed770bb912288224c51b417a0ee3aaae22c519670751225b8af94e0ee2dc510b506d505174fc4fc48862a824949a84fd4117a5789693d2828882dd2125e4b49a8fa9189e819caf50515324444649352b66da260a127215a2f8438aba720ea4447913545ccb0ad29cab1120752564f8a70812444e447d592b44496e11f224b485cc988a32aeb48cb16e2ac57a560f22262fa989552245a4cb27c488c49252aa4d452c9f8be0f6b98aab0a2f24d49298d5a4495310a31962fa958b72268aa725e8db33452c2842f4770572b44384397e9f84bc795342ec59c9f0872fc4fc9792b2bc890894c4e1)
(br 169
(k 9 22 0x6491d4949183488f15624215523d1d14716e669172768a8911670812dc9d844aae45d4d0bca3a91a564fc16911e2c49193d53caf93f276579772b2ad88e8908a885792d4848f19a1025b93d13a958ab27e2c5311311dc6e85652309f95e9d93d07707116e51ca69494751113f13f4ec9e9222d290827e90955246578912cea7859c4096e4445889917704a9225b9111623b83ba3a15e2f5474c427e5a45f0558bd1e5310acaae4c52309315e28cac8b12242dc5893266a3e2220ce0f29899a1d42142542d4ab1029892321c569672422ac3b839a2a14719c4fa4a66891931274b12920ea48850428c58cab334b10439352c488a7627a1024e4cd13e988910ab2352b02ad594c4959172aa16416298a728e80e69883385f1222543895666848466a6244949139474bd08a8932c4478b52466e86689316215e4b424457a623393b0cd45c51c8ba3a8f845c95a3a1e4b388ea4a4f44fc8a93d2ee56cb3a766499609d4c48ea8e4ea6243c2751d11c32d7709d0dc23d670ce09123c7722e11e1474c48e90e59c8ba4a0914c42751d47c2bc4e89211f2bca38ac89ca3a4396722e5882bc9d26423a2453113a45c57131087474651b62dc6697e14747c9689692109d4ac8912123e242449872ce3d84e91f2cead81488f2baa682b6bb8952aa479874c42622546d0be262b48a3ab61575cc98a9a0c92bc5d912112b385a8b12763d8e615e24c07724c7b11e5a85a93e1125d8ad204e1)
(br 176
(k 10 23 0x17513524531052488b3e15e8e97e4ec244224488d24448ea4215e5257551cbd1472562428e99223a6d8968a3a3e2b44fd3125615aaa9c21c22344a8c515a2ec384c914f36c9189f1214746eaae0894c48888d1b6b391e0792264f96245c2c4ac82a91a0fa4f91704e4b12925655725624c2f54709545c8895e2b244c1620bd1dcac95e8993b12b1cd572ce29ea39173240aa4941e4138952c4af2b2438ad8892722b22b29c9622722beac91144d3105e858a623b8262ac9624394d19251c959172922628aa3a11744c9d82bd132763145d992534324aca3a1714e53114b1922fc930892263249f1391924692214f19257889912474db12d0bb15ab28648890caaa898a8e169195751472264ac8e8ea7093a0c636ca693b11215e36c9d19a10e4693113e2c4a70b109f0d2508ad2dc10e1eccb2ce4544d42729f8f253434a3e13e057a7258ca58b731622ca692d28e91a3e5cca491547419645c53a3e4753b00eab4a224d427ec395714e57d2328e474cd1155246483353f4ec44423d1f16e44a56292444dd1670539624749ca5616222c5089d15e15e4a8890792451f11e0af25429c888af1544891d32c4e421c4f8ad11e474488f229659c659125ea625585648890f1062dd3114e4b48a89122e016265ab22dd712ba98a3a59c4e44ed750bd05ba722ac6b06b18ab693b1352226599a139222314cd26a1a43348929a66531123324334db13b6244e49123a9588e93b26a4554900f69aa76222ac89ca625780fa58a72444c49491594c51d11d0892729897a11d1563145889a96517d390be9355a5310d20be2ac34ab218a3685b8b1224cd1832b22a25651d29264a3e15122e53c9893f4d43a82b549594448a4a2a07d4d44b5490ea2249c94244425a4c4954fcac91729a504b39314d4cc98909587b2bc9c98b5a436853d392be8a8892c410a5b8bb0a15944889195a29c2249f2342544751f0b2284da89193f4d4b38a4a2a2724493113522ac497a1714c44d4bd04a99ab48a4a2aba84e48f967292475650654fc0fa5b8c093f2845451714e59d350da27eba8893242ceb291d272266c287536d130851652f49c8c909d154214bb13f1d4569c2112524568b137481)
(br 183
(k 10 26 0xa48bf29627cbd1923842f91e334cb828c8ea8e5e88e96a65cbb84a8a31b624cad8992bc8f162439870af0ec24647aae2ce2fc59d2b1623846483b0a783187b2fc8f0d611e6584f87623a648379c22c54730e2384ac36caf19a3854705791e439872ce4082bc8f1b665cad84749f931276a3a5613119cabaee61cb38921251474acb388e9b627c4891e324708ca11e324ab8b397a11c588a38db2bc15723c8765c21d771023991f22e2720c5a725dc4fd4917d1d0fe4ec578890ba89f9173349884893121c6b276958a4ab613f27c959970ea57c15a9882399a375472ee55c59c3585f0cd1baa3a4a15a19a438c915e0b82bd3b45c8f99625612b51c4723c09199a2fe98a5649443a8e45c2568bb2e0731ad6712329a196988be2926e8b3ab623c19a989172465dd1f19cab08b99a1573343352b2623595b0cd21c19a5593125628ccb11f264262558af27c4188108f956478494af10e5f8ac99217e708db15c0e10e123a29648a3e1964397a276ac89f0e1324928db23c20c47ace61c8b8ee2a22d4988cb15a8985d458852415698ab2239961964185791e09511d1d17553c162578571b65fa8e47c2bc8f8a117a1b65da2617e25627c6d91f27e2fc5705c2562fc17e1bc3997311caf51c2f95b23e1384ad7f0474af2f46d97ec385e8dd59c1311fc4a92f51c3d9c21573848993f5dc38453c59d3b2664d48a93f15a29e51a262928e8899ba61c27d310e11b64784b4af149474c38e147c5f81d4af0898cb1132fc7d0bf19656caf2c421ea491324428c564af3246e851895162708a59b6bb8ee0a7a56135524958b6a72245130bf30e28eba94b2ee292898a498959c255694c444cab889a7226492a3a5e8c389c9590a356d1313228e09524a4d4a7a3a9884ca5659cbf089a6212a579965884c49f2565588e9b64382d24b56d26a89826a4e46497a89a922a2aa889ae625ab383685595e65819296a2644889a4a45444c8ea568b93a12f05e84d45f14657a6245d1f29621c2b42bc26aac97517c9506b4ad1d13113904aa3a9f86d22227e98a3e5b4cd1ba1124c49192b4942ba2626691147d672ac3b88329e2fcb7)
(br 190
(k 10 26 0x13151c5785f1312048b8b714714c2bc6b01ac3f4c48b8a34ac27c771062fc53828c3c92a4ad1d05e5631154749d85686458b48c30a919554741a46d2768f8a397905f0da8f88fa2e6584082851f2761266591105f0da538f2988dd2aca7859112668448b1ad2564988b119689808927d3132c92afe2564c43588911c4c49d90f56c4ad6714917c524dd2ac2eca729e1dc8985b9062fc87046a3a0cb47c5683388b29c1b4930a74c44c49f08d2562144196e224cd17e15a898db1022b813b2625e99a21c4494906b19a32caf12b23e8e8b494e558538bf112284578c517a44d111941391792e65551d24a48456d3b0da8f88ea9219659c0b65e49a8be8f86d4c448c369394ac6e956262448928dd1121dca792b2262049f1b6488569112b232c0be2563584d52b4e41e5590d26689592214ea48ad96749444812a988cd4ac5a525222578dd08112a2f213f17d392424ec5a49ca621b4cd0b107114e2547956422e5d48e8be1b4911212ce565490cd07b2bc690af2251f2ac7304fd1f1314ac4685a80d4952bd1d09529cb39561cc22423abf93517a1a8ac8c223a4f8771462fc911b6478e1059c2fc892f4398ab2b220453a6236c5886581ad3921c0f23b8aba72588439220871222fcbb97a5a4ac8ae1126d8a693f45c53a26032d312c44c5133125249590e2446da3a12f139494409224ac8f9592222345889c84397645c568730bf24453a261622b2988a723e4ac8b9491228e8be24a17e2ea53c8751c2fc5727610ebb84e5771dc53d5704b53955d1309fa268b89585909882492a9c87921c8f83c9251575c4ad9131dcb10a3a625549f043a622c48e95913e498448910891ac2f88ea2e558ad9b65784b4448b5524959330baa8e9884c489282c491d18714d55d393849d04d48e92b4fc27e8991d1cc9d11356c44d150d223a478558e12b223e5649092b25e44d3f04bd572747b0b4a3ebb845c9d25e29c89a2a22a23a5591e07707725eab93a23c9586716e29d5b2bcc9)
(k 10 28 0x48869262558a48ee2dc2228990611111a4f97115a32c32cb12922641f0b709f44407927ccb2c4a4866844a6219a37424433a626592b06691f1314ac488894e46b14e47423a17d1f2b632c1b46583710e27e21d310950ce24c92858a62454a73341225e95e07f11f17ccd15e5b4a384aa624ec2988714e958f22560914751f1412f20b1505253346e86589190e5a42b46b16e12253848a56988d25581ac1d48a81b92a29ccd0374741b53b1ba5591317e20c3b8c510a4c88f851a3a648589111322b20ea0f243a621a4cd2c48b9570cd10ca489123a08747429c2547905b95e4c8908d26693b1229585393f56c265770668be16e988919312bc45d3b05f24a53a3e1126e956e8b16116564a489113215a2265885a24c32c8b8672ce24423e59c6d22a224a71ba047c673358b1121f44589156c2452b2ac030cb1572fe13e889312dc504ad29208f94e474448870668991ac3e89da3e2252b05f24423e4c46b2bc6eb1613f262538af56c2d22543a889122928af066ae22253123e594a493504fa6247d1109899a8e92b32cab192384491111632642dc5c5112622c49f19651c4981229883382f96e8e89d9472bc2446592515e8b8a709309910c538498992c419653aee37405f1e52321e5a41fc9947ccd62cab08313208f95e13132ccd2b60be958449220589326694e3758b2ac491c21d823a122988a72ee10c5649f93b16a16a9884689913f1d51d47cab10a1dc418bf62c2b44689110e32c2b4a144c708ae2d22c4658992aa5244989f832ccd0872bd310cb4ec47d4922a10e47d1d019a578862c48f8d64752b1ba5584f8b129224d4f0668b544c8309129c81059d2504aa3a8f95613e3b843a5620c5385651d1321dc3165593e14932c4192b14e2245793969c1566591d1061dc8fb322f53109f53c5f865a263849d1312a252492814e9589588656ca489085189f96924c468693344749147c0cd47ca4a3a21c578988af2f57713123a928dd62cab0ab16e9a88e992384650a12d22ce9282dd3b4c4658aba4624c23a05a14ec6853ace48c4fa622761393353123a5880fa8e9671ac2544c8a70d22ae9c99a4ec48a5624a2ae1671ac9593f51c5b99a2564fc5ba3a2928b8b9a761221b4a747d8b2ac730b512512b09911f24a4c4bb95ea38958ce59c4382c68f925242a39312ee8e8929bac582551d29cab13a3848f)))))))
(br 112
(k 10 25 0xa69160a15744fad206a91622a62053aba5d8b511e2524c4ad1572225c8af17e5286a95d32627ca5294b9162354648cd16a2bc478ab95a1125fb0a2c84582b84517e20c4793d0b926209ca724ac2858aba14a568c613d13eb494d09f1aa2d456a623b85c85f24a2b5710b515e32415c4bc5294e5c8cd2042844f8ad1721724b45788911e439571b44f456815a5852b2b6949551654f48b04fa5255caa90202e48b29d2b4c459ccb12f44c2d4568cf17e2e52d0528c928a2748b2ba1b43b88119a32c9e8af16717e2bca116a8885156329e8fa7e28e02e9625f8a513e32420cb515e10e5c84595a95881196a989785f93d0b90d52fd470b9204ab8c916a958af1961dd4905282954511e568a115e2745882bc872e42c4b50a127d2b2264949516717e2925382242762d94a538a30fa21c4b9720ad4a45397d2aa3a814a9d94e15a4b96710e1723989349432c08915e4b91d2562fc1d8471bc25c5d14a5c8478ce29c9505a84ac5b2944b97214e658750244a733c54d572b41944c95315a3341766796a0cf2d48f0eaaa82e55514e614950a70b932c578ad0438a52e4b54c48104b8929124c42249508133cad15332c538ee2ce15a2c4cb27d2112f049a922ec4b8c94a4525130a3b0a5b49fa5a25a4a4b68b14ac5954114710e19aa289494a355310ad9922621cc25d5b2ce4484ba522ae59d4909f4ad250891291123b89f08e19c23ca52ce2524b8448b151cad03a849a922c4a12d22748e9211124a825c21ca508f2bc891251e41462848f15a5ac6b16b14a12b24a508af1462b4988568d6c3821ca515abb8a492b0ea888974a425c448c212e254d506aa52588448d508e8b25248f0a7a1e16a3b9254a41e49492e4997e2ce44454c0e6a9a8e9884fd292b41134c4895544a4ad8792ae9289d89fa522b4b484fd772f298aba14664848896ace13a2ec4fa2628e4a42b9422c251843ca51465fa9224a24a56931484cb04449d1474749092e0e210f21ca50f65f8a10ad11e2545f88e90e57820c972422fc578d612e5189889589f91d25d472524842e9625c97a0852bc9593d0c61924587719a3541dc55c5712623c5188708727c4b897897a265384f8f212627c354a312e29d2905d0a33243b95e1922bc2bc53912669422ae14558caa89499229d3f32c2565e95919e15e6592a25a32444c0ae6691212a67aae0cd2261dd575643343b88e14a2544fc5299a4c40d65799e538458cf0cf29cad8a559c29e5dd6714e3246706b06b29ca78674a42245e84849292f224cd12932c3492e5682ee25caf2ce5e83292a0854ac3d92512a234a48932e2508959aa05b4ac3189592a5284684594e19c5289489314a4b95a11a294569765f84cc5d8ae08352cab92d2664385d88717e9793f0458bb21c4789d32e484485571469584595a15a08152c8917e14a204a28bf4aca70538a512c4e8204539464182a8812ec29c6b1925cc204ad59c19e2f4ad25cb94344344ac5149486148521c9889492e11a10e94aca5f89305f29c4a85fa4a5089987323a4b4bb88d2620da25c990af204ad13e28c2b451c4acaf4fcbb9690f66484a4af2b64e8494490e624a4a55325a5885784b53f23a43c8995a53ca988f33cdb)
(br 100
(br 101
(k 9 20 0x12902095e9d9352fa5552111759c489630b495e2454509729e28a4443194f59c2ad47122089294a7a425e84ec40a2e8e84b84a5672e42b96307f474578b38ee29c18a2b4329022d481205532fa4a44ec9497256c3151d156579150ab23a4b4bd0a797a52a4222a2ce2bca545d2b11513b15523a2e5212042bc9f14a588b49210ad0572249197214ca791d122ac8454244a28a2a524f92117295a7a0c22844d4b11411623b84ba3a244454b9051972908908484a322a294a29722c23991d1225e89592914a12e5ea461724ec908528e62455b4944fc224a30a495e4083baee15e0d612c7725c5d8a50ad0a70b11f448c8a95a0f66293a22e22e2045389e15e518ad0812c54513f23c9f0568a34fcb389f9350449722b555089314554b8a461765a90210247a4214648cab8ad0ae29459c5bd4f2c2102142348d614c3d8c52e42249d17713f57c22511242b38960e60b23d87e09095a258ee073274628530be958af8ae4b8504971390b90e69f87705f2944b45c5d84b93e5ea262462448f93f0a30ee45c4084b8af8ee146a495e4e429d4151411728d4517a5281dd3f48448c8f834a6659c0751221f4538b912c2b46f27a4b8810c627c1b440b0615e2f44f8ee9f891ae2246514ac8568810751dc314aa87528a28a968810d25642f54125d3f05158544533069282ab89faee28aa4abe0bd2564cc27e5ea924b96913e5045a8bb13f2b212ea095e13a2442b5412951744d0d)
(br 98
(k 10 24 0x8b85c89914a908578b91862049e88b27e36c2ee2b47729618c2391e11eb398633c4f82f4509724b8998ce13f56cb986b0170b23c85ca7a5783395720c4849285f1061e452c6728a28ca525e86a9e1252e44841023aa8a0d22fa4944848125e5786a94225e49a9e2b2458a7ace0af282a781d52f514a54344349f1b65380a7ab6b0a421dc8f22e9d836ca70a79b64789fafe14eb994917a45d1d14f0a12224f48ba1a12953caf14f2e43e8444c32424bc589225241b615e5bd690b14554f246928a78a79392824848ba4a2f430d0d5b412f53cc36042c4b89392922929489917a45c4947d0a52445389e90d2bc15722e94a4a5849c972a2829c9706f56cb78430a22248a88a8ee0ee5e9174ec36d1d4ac30cb38a494a16229c5ca5214204794a9d8654a42b85943ea765c896b32126a9829cb90ee30a61893564276ad82bc3b8b2a76ac92d2e44ec5c94b4a4594aa9220771720ba5885325cc32044b4d54848e82ee4ba722924f458a7e23a4584e4af33c146968da0af0af0af2e4b10974bd392040ee4ec5c4cf2e46aa422962721069f8cf56452d1d12294841861162484a545c16756cbe9552a65249fa765dca291d4444845c40dab883a8a124a909492bcb0a9e0a313a3b8de24c15eb492309c8ada7e5c949564a59021592e4690a722c45c225112d2584585590af525450abb525249c9170b94a4b08792b229e9094a2522e41045ca42524be8a506628ca59452440ee9083bace294918ac8a325c1023a9831744fd170a322e97986868b38a525224445ca38ad9491e42e48ea72a588e93b2568882e43b91728c5d019c5f4444097127653c348914bc2e29795e0a20be2e4579174ec48897852a76b995525a9097a8f82f49702b90a9589594e04453f29c9c89c92e4f84b89f5244fc0e6a492e4ac5197aa282f44ad1106797a2744ad11524ac8a49024bade07d1624b8a736c3381163492f0ad112a28532744fc8e8ca116bb84e8a12951724214e59c8b84789588214c4492e22e25c4845311e0a54ac8a95929c8b0b2a4230a4597914f1164b55508b5145c4ac9454f46d12d04bafa95a2222e2564546852525a25a4ad390414fc4ad1712b22e90890891224972f4b908125a45c9e9aa14a17a2463a9762b46783a9861024ac4f95e28c0fc1411b55f1b627c4094218c8f85cca10632bc444d1a5615e56ae206d2e45789a07e1025799e29225e4fd4f19b2244857327231a4b5411b705312d1113f61468d2b2f4970af2962848f8c28ca13e25a3aa7a25a958204b91221024bae20d22bc4b51f2965685691f0ad5dc5045914919427d3d33ca70ac95e27c5295f2ae52c5088b12218612e528bb5dc6242b5414fd1743513)
(br 92
(k 10 22 0x121047ca704f264508b12e257c8ba424ac812da4f409708913b58425444554bc84e96e29d4906b11e28b0a14e272db8a516116221488aae65d2d0b110a0f24e45294f292b08fa0971dc27e968b112c478288ae508be95126ab384b4550ad4ec3e9570cd0792b46308a0761123e8ca19e56cb50c598f2ae284554654fca7867a664ed5f18b26419e56c5d9572d41f4ad8ca47549029aaa57d150630a7524d50a706b08e14a478b8a3e444630ee24a1dc2d142276a4888aaa05b29c4b8fa0535545089da3e25a1f55f0fc19aad932458aa91f0a54b53d4841dc15e9a8ceae220c7d0915e41dc311352844fc4d48b1128f86788913c2242a2aa83888947c2247d1dc1c46d11f1121b4428af25e1e4519220ee50a9213a0a1275a708b2ec5a8b229233c1dc1a43ba72214971490ee2784b8b211a368d60ee33c1323089c88b1c4488a525c22cb106f1b4618c62c225c47cc499e284b88678a291263430a9215a554b123a4084e815a2bc4e93d1329c89710a3b99e2725dc8b045292448aa9351b44f43bad2294a8ab216222c1dc1ac458aa194408d516a9f8555770a64485886d112265691760ad25c4c8831552bccf14a90a2e22e27409d45d392e259c1345e5394fc1e4209852ce222aaa6a256308144b992b0ee2241e5611551041a4209424ea924849707b1731dc25a45d5509f9068f9121644544b9425b8cf94603dace4e48a9460ec4582449c8aeab83187b08513f57c22a9caee4bd510421042b63d9421251449a8210824ac5701d8aa488a5829961554c2951112246224c290a2aaa2a224b829e56d9b27e4b8a32ae9085088f92e59c9984949752c615551734ac9f91504e4514fc4d52b48c53d210568aa1dc4fc8524a0b24d52b4b4b714909f8e61749727228a448b745c6b06b0ad23c3d89d14a20c18429e909730af5846b13925a584429171dc2b6b0951316a4852835a42144484999452aa145672722989f96723c292908820611542752510ab88aa84293222491099204224584b9aaa25e4fd8509a8892e2ce47c4e49a89112128a8baaa61425d250555e455447d614440e61d88309d1dcaa84f27e28a8b842a5aa496e6797a898c489c89c8a715628c892562a8610892d414630a6a35419a53c4bd1314e35539139565152ca2b628c8a92b0ba29e9785a915335290ad14e28c494a286925c18494ab228a1451dc974e4234b524635425c0772d54f1855645e92b19a5d529123684525652aa354a2902275710cd11312d2f4559170575cc918a7a3e2a8a784a09d4e5710551154d52b09aa72b485cc53c9cae21543b92e45491a4a0a7055a5666a2a097246b8a4a9493d1aa226174a52841f42728f87725a29cd98aaaeeb388911e2bc2bd5b1553168fa7e1554fd532462b6a5ab223e95835257949142295291711a423c15e2581f942354a757c1ac4b8f62d21aa94a3e2ee5b85282953f24623e979495640b253b0a67a9e11f0d6a78bb30c4b447c5558d2ae3062aa4945299e448a4a2aac93d09f95b55456d492964944fd2d2564f5651252cab8a2608f256294971714b44b494a3e5ea4207b56c9792b1122b64bc9593d48452c90a462ee9994504a49d56c358a70d522539029c8baee9a9591124f4a292924a11a3352315b2ee908909293549714527a272958268d52522245e83596a908359420d661a7e4884b97311208929c57822c8915451822c1b4cf17a4486781f4450d6cb8a32e63b93aa2829c478912e625c7d4f427a5389e92e52825cc28a656ca993f11e28c8f94b12f4f5350b730c13f44c9a8aa2ae529532da958b9833c5388aa299a13a29cb54450d)
(k 10 24 0xaf1131291aa5388b25a274448a30cd1cc49859451c4b53f112a28cd4aca793505392d29e9fa662568b83488148414ea2850a9e9495e19e15e94a3a09d25c5898614e5d9b614e2bc9f17a47c122538ab176514478bd09e94128a959332a627a918509133343353f22e4bc48d590cd47c53c832bc528c34342ae0cd51d3f03a99a13f2bd4525d2b2ee12d4fca70a5a7e8e86699e0a4ace9f865096a7eb78a116162cbe83684b53f23a4cca792e225450732de23d7712125a67a2628227a24614e9c94636c1ad7312b25e454918c384948448c959211d436c909231264784f94225e284a497d47c2aa5045f1065ba9e5781d445c6b2bcb189495f15645ca115f25227e579452724fd4f2822b6948a7aee282b193928aab9351294bc3885954f2828a81a4ada4215724d4148c57c9194126a958acace5388b8c18a153ca2923139121584c092f28a48c9a93d5642b25954b4a45847147ccd07307d45c1a86317a9a84515b07d4e47512b23ea289689aa72c292e12d47c9983ea721542f83e96125a4e46917a67847c9795f27a1c4cf1572724b8539172be55c50a92578a283293926a50a7e2562b25ccaf4544e49592f26a66817c478c2292538af142529230ab92b5544b4348b18da48cc09394d4086c696a0ea22e9aa8a26a2f51509711e19e17a4b88229c1b4711425283a8678e63784d4b094e5fc48d4f08314e9789f82099e5b8448cf12f5cd1715516aab95e2b6a5853d452c64cca595f27e204458b72ce45cab99aa083485395e2ae3b86d88b0bfb6a19ab29755c41a53f1d4504a48a7ae2b38b895714413f09caf14260412e9e93307a3e8c38a6294584579411a427e3aa5a52415e2b8a10af1dc6dab6af8c19652963069ea3e14a246c08a3115112578528a25e8998a7a824e4b285e8a74fcbb96715b5240d23993d0972942bd3324696853d552728f99e90a268693b02f94505f28a9183aa2605144d151151b611623d135dc16147ca5833451a7eb797717c2888f9491b4b9a2e1292823aace14644ca5434c32b428a0be28a53d6928411a4b91e578bb0f633c23cc323a050844a3ec28909150e25c450850a8264ca4a2614aa287d0cd09744c5391f2bc1462663b89f44c2bc66a3e0e64788994a6788f8584a7a2652d4148c294c34340972be55ca09672464ad131b64bd0d12b23e2f414467a262954f0ab8930cf47c7715666825e28ca51131540a23b91f3350d2da2be36d4f10d0ea0fc558fa458919864ed5b2b525))))
(br 92
(br 110
(k 2 2 0x55448931)
(br 106
(k 9 24 0x5a457cbb1592442452309a99a17a5948f9572daa29494ac19a959174742ec5c55923a9685251d0c51632a21e8b12545357109551444c2c43d2042fc5389612a418af8811652d2a62261124aa920952c4578ee2d429c2c45918a244a4942958a3b3a60451c51c51d355ccb796314748c5454f2b217ea99492968f805911245862a3a96a5612a418af33a47c4894b4fc2fc19e4588719a4183d1421322c8af05a49712a8e947142588969560510514d491b221422ea9187a4897a0a58ab2ed2d19d4fc8a9231221514b52b0912f50d4c45a45c53d15e5cc59d2d2664d4a588f29202596295848ae208126ab992d6e4a48caad2988508b560452cb995f5dc12a5794b0eeac8b993528e52c91a9e08112b21d312b2102898772e2434678bd12a28e3f90629217d29ca9a622ea4892326a2e253c21d7d22ea381629587f16a2453115744d9525228eac8b20a6a622e6999475242662faa38be96152c52d4d2e2988c309192a4355916a1dd2d0999311a41a4b553c124989130da578585472ca55c62d592968f97633a23c5257913f25452cc509503b87a53c5aa92988bc85e46933aa48c50b64584a8ac8d3a8e2a251d231514ac9fa621494c44cb6a292c692913127e628af9471315349f95762c1492648b0652945aaf2968558b118a244bd47521)
(br 98
(k 9 22 0x50a420872042564b8874450d09708323ca523a1169288e90d25416a408a52428b825c811162542764b94a14a8ba2617305f1128f8771134f53924a0ee0ee22c7911f29c4a4b884e5592e2aa8b251c2b248a4a474254cb25a9090f15525a23a4b407a2857d4444887d242458b492a12e4b44849881d92e4a437916116618a315e1224aa3e252485251312224a4b394732c1429496145d2b2c4484898951162c41864b9171dc5393212a0811629c81dc8b18b1064b92d48445d130b117c25d0d47c224871290ee4f4928889134844450d2bc272869552264748797310d47ca701dd2147cab8a723c48443452c8689094e5251f4e448886a264754f33c18c288ab8919228684848b90d30a29891a9e6586591219411e8694b23a3b85084b4a324a484ab8af20c08520d2f0b9a62b39112422464852525c5a48890eb398729225459c012acea790e4ba6230e1f8b12ae4e412e55d2d484cb09884448759c58896a426586b11630c57a8e14649428ccb10a4bc57025125242b091d21e1062188523c59d17043ace1224a921162494774ac4c4a48a52722de12e958a3a5a2623b891a5245ca308f0811dc08951c3d83f146244a5a621648e92e3228b92a04ba560af4ad7129e41a5e0be28cb08288ee8880ec8e90f1dc32d390974ac8b9472c428e52c4ad2d342989652524445ccb4a7690a3e19d15720d391490408b2292b99234e46511712c222276988ca8e84109da3a52d210a124422c4784195e4489c852adea78ad8ada9a29a96857c4ed3f2924ba6216455412e58aae4bc4794f4e410696a4245d2b44cbd)
(br 94
(br 134
(k 10 18 0x19653c2849884aa7e0aa88915131294bf09703b8872fd7723c1fc13a2a8ee2940a55445089d45cb8840a5e298aaa2a1715244d55115e5554f44c25e4d4a693f555134449494f0a245c0ee2251161444445d512fc25cb78a88529125b96325a2e24cc2de8faae2aea583ba6a8988f82de89a9e6147711f2258714b2e230e4bd3514c4d44093f23e2851714f23c6589f82345131621c5baa2184b89212fd3904e96725a2248712e2dcad8afa262ce65a62418a783597e17e16e2981d8bf14f59c298a79294fc6b25c27e1fcbf15c15e26885095544155652523b8518bf091ae24a4a118455ca787705f2fc2dc3b95548c9d139111052aa8511111e4890a6a965dcaa892ae68b9220a628c25d5f05728428cafa464cc28d1559c5b8b494216e289510a126a9c8518e22628889f95b24645498a264e84d4a293f2d24b89aa522229189f95f1512549aa622525cc9aa2a3589a8429354c49c88114a3084086184b90e5084395e102226508b9a625b8a885ba625281fc9a963544989294442725089caa21c4444a506314a44459c874c44a5172742741311749d1029a8a3184830af16e47c890b592d27e5443088112ac68a7a3e22521096a624444a4b692d28a08514aaf8874c47f1314e44489888f8cd25c9c88d0f244453c9892d21c6b14f2522244c55f23e45c58c669314e44c5112fc27e9c8c3abe25a9197113f4c51307f23e26253cab91f10c92a422582889784aabe17e3f8afade1354455525c4e82f89728a9f85bc2891161c5f92113a55c5ba4610a44842a2e48a5613126a4e4255210cf22a2256b1131864a4a5890a3e32c5f88b2d6bb84b5311161c8468960fe1442f85f91233c51a463b842830898aa2919492aa4e44689882555119e234514d42462629a8c6246948ab2441843f94a1041544c4aaa460c252a422a2a292e13f1352aa2953914f4c5512920e48a84ad3117d53c890bf4a44b5452dc4ac58c545352529c94545cad)
(br 137
(k 10 18 0x618a315e408958ba48c15a919674d430eaf93526648ca585f59d2962453f29212b57d2d1355dc2569fa3a438bb8a2a5e106a491525a4cca5852abe26a8e8475550ba29456a7e0aa88559c2de9db0e2fa8aabe06b112bea5e2949a9234ac9705923e2b45dcb99231554bc4bd6713b4ad5122a4cca58b09550516153f12b4b4b70b7161132bb85b9874bc2642651f177475232662e69d94b0ad95547c9d9730cb96ea593352414a5f97b11220c870a5a3a5345ad7d2dd5161c928bba3e5bc5e54b2c2149296bb91528433c2dd4d5545dc874d54f15b29e25aa4896935584c385854b4c42242bd6148c05d5bd7d05897e9a85690225e9684896eaaa7e02e91e52cbcb0a2f6aa896a46495571872b65545cc5f4b7061cbf25c44aaa97896afe23c22ac3a9e0bcb1a494b0a5a2b6aa8adade0be8b22b4af48d574ac61432a5e5bcb28ad27e4ad3513b2965cd6113f35a12d4d417573095534b2af23d847c952249294505683e14cc599e04e8ee0fe5faee0ee13a298c333c32221d7d11a5dc8909d256264678895341224b8591125884b97318913f2c57911211267844a9a264194811065147b55455c508b99775842c94a8ba722961dd4b2664ec5b9552e24d419e63444ac29f9492b41ac56c1ad3f59ca484946b65c58a5601ad9725d5f474284b384096124629e9a98b2fa4b857d7715c578256b3abe2b49a9774b425a4194f06b4745692b2dc3b15f2960a54ad8732e26229430c874fc1fcb704496e14a2c49747cbf0b0aea654b284492b1948f8b296b246aa8b2a4aab8b0858458a7e12244aaa09aa7eaa8ad4e4584b2906494528594a594914ab096b2ce15a9993b1651069699e0b10611624a8af8feaa8aaafe106a48a55344fc4fcbbaaa62d1d45d210bf09a8ee2dc5508a2942746501caf2112aa8555671164e85cca59334d429244a5ea885294b09d4d53920c734ce89a93928a4ec9192f2ce584abaaa0f621444a7e26a289220914d49689a8a52fd211454fc9693914a4c4cc9951555d49d2c2634555511554845882fd3f4d51d02c92e2342c49911e13159c4e4a69310ec0ba4e4972fc918979671b42dc4b96f4b55505b9122624e8a1294555354ad11)
(k 10 22 0x9ca8a246106515395f448c8514a5d42da9caca0a12a251c4b13912a48894a1ea6830cc894f134cf9514d429443d454b412a4d53914a1c51d16d44405151d1122dc6b4fc9593926a8896d2d22ee66844ac615ea7aaa0a7a6a9496728e45d2513911d4ac5148ea6a28a8885553f65c29e94ace26a4acb3a8e29a2728ea2eb08a590f22251c52c889471ac5dc9f94d28e545391510a54451d15122244a920ad92e5a4a98a527e4ac4d555135584a585a4b74a42b47753c2958b4846e411ea78a386b1462583195e65c2b6a493530c28e258af2c630cebb0e2384854715edf8370a9a462244d49fa3a43c8893910f1757725e1471b43d8a38c309628c494af274948610a50f661c7f031a8e448ae1511ac1ac928275f409c9d19a2245f49a9775a4a5a8e4e451ca8aaa26a8e853c8329420d2512c56c12c6b0cc1ac4188b0f6df83d8334bc4ac16953d2b51ca593f0915dcc304189618c888259621843d87e0488ba578c308e6449799707f5dc545391122b85dc6b0631fc18cb995b1dcb392b1062ee6184187e1b92e0b21ec20c6b15a14f25c3b89111608b4ac9d12b1161d8359060cac589611612c2307913a514194518fe12e5685194a2544886e14f1630dc830f615a264a683d94a5544b2224496e988a88a99351350c654c484baae668cad867c910972b428d0f59c8ea8e1dd3125245c53d6922a0bf4c49c9212942724b898a8e1dd23021c9d1452fd6702845292e18d670ae2ac2d2b394610e08767c18c1a44b59c21cc096361cb993a5fa6202159f2fc51a8e644cb95752445d3919a11e908908284870da2244a97933415c6692117e146334908bf21d470ee00f4872fc87a6232228a53d3121e668408ee55c28e5fa42c382c95f0da4840a3154428bf4c4929151154844b043a623188f0972ad671fc18c5182146ad150892540953b1569892d21c494508a34849c95722e58a5623a27427413a43a8e225310aface25a555471129d85f96258c25c8a9351dd1104192e1121062343d8cd14a2b41a42b47f28c2fc96a422424492e12e09aac65f93b1fc8b88e55c4b04b1311535dc8e96f2b64ec1accd25c51c25d2b22e5195715c1ec4e8a323c23c518c60fe15a4749d92e2422b88ea2e43cab47ccb)))
(k 8 18 0x4ec50a6a554489250291423ba4214288a2651c5588708e84389714223a45a725892945c5f82b4814340a2458af1961168b8ab12349425c558a72224a51f17e46810a8b8a744c99065902474958992544544fc2244a91f2629c89193922ea884a9314ac25c9a889262262959164351308f9029484d44ed1d11512a4c84088d22e5887d44d210468b122ca70468484950954ac8b9292648ea3e434bf04ad1322c4e495a1a43d112dc4d488825c4084b92a1fd3910659c13515e4aa725b80ec4ed171dc4ec950488ad45d1f4842bd0d222898871561064588688d4941a44352129ccf)))))
(br 136
(k 9 19 0x13e434cb0ee29c4589891f11f27e0be5f8a113e30d0d24416e8688144c0af14eb2a5620c5b9b619604d479081252509964f9131161cd2b23e5889910d2e251c16e4885284e9120b286aee2bc4fc5f12b21c2946510d25661a6228a4a4cd1614740b2bc9390891344c87108923c21c4b8459124ea2616a4340f22d42fc894c44b94a4849a898a8a23e4a49c99a47428c09a8692e21c5dc4b8a32fd1332c22432d1323e25cb10514cb29414a3281d44492227e0ea2749114a9c97e10e40a2658c272898e617344cc38898a54c4a38874ec14a44ccb8295312aa44d671130bf226528755b421c89ac665a560ca2fc418770bc9392ac32d292da9591313266825d2913a28aa38870ce618154910ea4d432ca515f0892729fa2608733563149272a2889898a923352f07730caba1a5097a25230a584b9986554a984ac4ac509869491d094962be85faa65148b08b524554cf0990ee25697851a960972466185284894609130ca14c4bf0a5484104af0990972fd1d0931322842049117e5897a08128e14727d610da959450ee2c214a0894c5670b15d52b2f4cb0948b131654d2b4f45bc55c4897913215721c0b24e89f23a24468d4525d4914959cbd14522c5884c8a285097e27413e4ea5608f264890972ae4897a0d62fc4888127a03f2742c88b4acc30a72c53f2428985f84092e0d227d6717d2525e8a08692945a88992909347c30e4b91f4e44bc4b88999727e25d2f2c657c874e494844c392c29897a02fa7e48c8723e2946928447c52828531244890c30c358c2fcb984bd132f4658b9a3e9c88f91223e5daee04b432a725094915e6151355c538cf4345dc4c42c52b2b66688f1762fc1322fd330994ac57cbb162898989862b2256a4a3a6d98a1422622924a53d27c25e0ea5b8cb0b71fc618c50c52444bcb11121624f57f0449428693e2b24bc9885ba1aaa861916898b192956cdd)
(k 10 26 0x27c5b99a56c4386788d26a2dd13056a565182443a825c67a9e0d2668a14a433c8ea26628b713215a4494e23a5f84c91d2ec13214e2962051d03ba96b393321e4ac5091328ea498a22696a620751730478bf59d491264b4bba621321322052925c8e98a61827a4c5130914744992929c508226509225944991d2fc28a50986334d516121a0ee1a52914e474af06a89914913215a618ee629130d2126314cd1294b41a4af0b292953c25cdb0a4a820c08db23e48c48a5205925ca50a5524c30f2a7a1a2645353b2a62962fe08997e51cc347c31525102b088f84b9774e41dc5ad3910e4b4d8a26272b689cad20c519d2911f2be5ac91829449a721a4c30b5a722dc792525fa1a19525c4399654c22e0ce65a3e0b094a8f88726a5f4a991e129196524c53162dcbe9534ac3b9134ecbd11f2ac08111e27289afa14a5588a8ca8a9a2a9c92543424411f244c52f29c95522a0d20793156128e2045598618ab4ae25e8629320f22fd354c42722b69497e29c8988f9310a55b436854c9590d4e44ad2910d44c47d312f4254a70b265824d0d30c2fc8f894a724ec98925226174c5095a526d899334256898ab15e18a28e20cc30a744c991220bd11e1dc9e8af2d28984898a352295771e444c5e8af186a484c99a4a4d5284040895840a624555332c5581265297e20444c7343444c276a9889a1a5ad89314bd073234315410cb4a4a12b218a44c9915e0730b0a4a554972f44f8911462944a8a715a33c5b88f97e44c27217e949422bc3a88114627c4a8a715a33c5b959282868c51326691212917e0c314a0d2669132f4aba1a21a5b89f1b6508a70408db29c3c88f0bd2fc8e9aa0bf27636c12648cbd15e294ab8a716e86929284679121471b61dc479aa4c84a4a12b42849498a2acb54844c49484e5310ab2249104b9425349f881048c284408ad4ac9f0b3a4a5e99608115e15a65a563b89f92b19932cae9351162aca74a41565087727a2b41cc474ab4ac32c814842ac276559391122b44589902953932c814ac3b85594e17a2ea4d48aa5694a6266819a4a4bd011255922334bd4c49e99629cb5094a620af4844c44a4ab2425e8908da6689514e8f890825c9c9b61692f4909392b28f8ee51c3588712b29c62c928528989b629c989b630c4c889116244918a51241bc52a7613e5789197a95830c24c48cc32f4538ee0e61161cc578ee9584ac2494e2991747c1cc2bc6197a4949e91726236c5f0db0249b69592d1ad2912b090a4a4985ea8a0488af27d2b12621c8b91f4a4cb11d0c307715a225210908ee1224ba5222c4a8cb0af29c25c25caa86728e9084b91629c4aa720910a54514b03ba5a948af1395ccaaa2e8f86192d23a2544f89105085a49f0f24e53125228a4a91714e5789123a0f22425784fa5245ca532c1292956924214a44894a728f86b4ac8131425c388930ee2bc22e4849f92b30c5e81b44845e86722e6289218a8e8a747c24a45cc514e5788714a948cb2fc4ac6d8bd1965645a43353913f13936c9a8bd514ac9022fc27e9c93a8988e88ea562aa3145f9b611636ca110254420425c0e28e89111244cbf09a16444ca12f42853508729c284db2b2988544b98958af264448b8b0a15ebd9672a64fc33d3511d226284308992f44ac4ca3e26aaca624a84a45798a8b813247c950fa4f4a705a8508af11c91a622d23e89114a564bf0bd1e49485a4a71162ec5ea9e23a44c29e2c87714f4fd5911326452889a6223a9498a12b284cd484d52c41961694d41b5252462663142dc9944c9493e26aa988b4c4dd))))))
(br 141
(k 0 0 0x0)
(br 138
(k 0 0 0x0)
(br 112
(br 144
(br 110
(k 0 0 0x0)
(br 134
(k 10 19 0xad2e232c9705495a5382fafe324bb1522f45c8950a71d4564ad95a1b4ab85699237268a7e0bd4643245191253c6889e12e09e2545294e338888bb19625a998279575ec9297121c55c55c5291e2ee276294a72b419ca306d1121728890e9584ecad25659c2965194e3021625d8af82925d89158da730e17d6b32c5dc30eb39496340ee32d8732e12eb38568a529d551555fc056554a74ad11088975097554cb0cb5343a89511e4ac8701ec4890eaa8ad1772ec1d415e36b0a2aab58aa8af19c162ac96b17ab888113f0c319c4092205f304568cb2ce5d92e10e958568a32e214a0e4b894b4ec2b4bb05d982254668a90ea22c5c48d5dc0766592b0952b4b1088ae26188729d2f14912f17a4b8870eea797e02ec549969f86714d14e27625c588b68872aa2ed3f4bc3ab2e32e4644a94d25edb829c53a225358b27630c43856a665a4b18a34fd670672ce9297e19624a21c3b95f19659c304224ad29c1686592f2c4bf61c5342fca311ea793e2564fc5649485d9522e4535550a52b29781b53f324ad14d0ee3465682c49f31e9293d32c28c5689f8ad294534cb3440ac95a95a9a4bc65aae04a9129286492b1722748f0cd1c4a684ed4d14d2bc4f93f15b29a16d2f262568578932944ec569250890c92b4668a524cc10a51622d64bc4f8af2b42953d32ca705c92a5544fc162a692a5a49896532c0b92520f644a9a4ac953041724c4cb292644aaa8a1d45ac654b2ac615ac6857a5615aaa865946528ba96513f2926587513f5557f0b3a8a4fca794b14d524379590a52b29d89895e978a68bd12e2c4534a49961462ec27ccb4c416b61c4b1260de348a52b41721e49309352465834962292529829297e9389d8c12d65245f88715719a2ec4b89685d81dd7714e57a9a5687522659cbf84794e27cad0ad3341049d0cd134a48568e215a15a2c91214a274449728882bd4d2542ee888a7172334588a511a2546097e9f9250b38ce15e4b84ec972fc25c57b460ad25cab88621c5384b85492b17225c57864a222565d84b84ea8a28a3684094a5684452b2fc5ac5792abb84a95710c1705c86529e224a50a52fc19c4b8a72b44b43491a15a4a85ec25c5da7e5689f24a578b22562b4b14bccf)
(br 102
(k 10 26 0x23a08115a9e88c8ad25ab595e21c474cf0af06792a56a9a19e608618c11571575342b14a32ca70cb10e68843d3922e304528cb28c5b51101dcb512a4c9692aa464688a709e90221c878cf1a229c29c29d172bd3913f13a25a2c84ba3e29ccb09e95a27a6582753d3048caae13d2fc87a2249423eab85689286316a2ec3a8b11824442244c9112951f1174fca707e1ec2bc1658d126096132294a747c1dc579626589c9110ee68829c950ad1dc68a1e1961dc538fe13d4fc29c9921e43853845852a2e5698f0af15529d3f12a22e1f88b8be1fc9709506492a0ea5488108f9024e4b593f534ad08f8ce6087b33c7354c29424a1ec9e91246412e4492a21e37893852a2e3583ba7e262112529765784497a15e3f8679251968b93b09522e9f92f07313a24d1f03b8cb45c9914a4b8831862ec51857097a4a4582b8b6986224c895b27e45c4a90224a93845c9719620c498a311659c7f0cb08b8de24c528679324a89c88fa4a32ca907314a1952f032a2e0ca4aa4e0a50f68b8a916422e398470921dc6d0cb15c14a9c8833220d22249f92a56c4fd1108953429a56c98a5a6583b84929a32d27204af00e62b95314f45c812bc518579520a7a2e578de59c9385782bccf4e4928a308132c888c91dc22e5786f30c49c8b92615e06d47c8baae59c7f43cad09f8b249c1dcbb21c0e60e62253d262494ad0b20ea11208fa726783894a22447d4d2b47307e126608618aa8c92e25688f9829781644c87129443c9310e234cb0c928c9508c8710d2274c114614a24cad22c5dc8f847d5708919eb584aa9a0991868fa4a5683b125444518ee1962740ea398452a452871124294254cb0a94c48c8710931963b94d04a95a2944487149424c5291608b0fe5298b1062242248c8ea2a4379820b2888ca1391393045a83f47c978cf11f15a28d2513944415aab93107e32c7715ca70c491210eac8590c15e4b69551551c432c578f64c4564ad0ad24c8884b45accb2b44a8691310775548929a5640eaaa893a7a3265b45b465a6223e67a2e9c8b3a2240815a9c8aa93916a4c9592224092517a2b9192fd45)
(k 10 24 0x5dc52898a2e21c479750609516354f0256c49492525fa2231a8ba7e06717e1dcc3a5223c4385691f5dc4ea9a1552fca48218b113f17357c3697e5344a51f32d270cb55c1112b4bf056a228f9172bc043cb921d554444c91f09959c2051705ca22524a314e0d14bd570bf25e5247d1824f410297a324c411f1025ca5e1dc4f85f9a24c455c5c982a68949670c99552b265c5656715552c9f8409728f85782053f15359ca72ba25c47c9f46468a9a11e2aaa296713a4a45c8d14441595b42c5192aa32ca70da1dc549410889021025345d162678d155c204688ae8478e60e25d86795555cb68ee2a42ba4a54d152338c107732c19e6054d27e2ec888155550ea2c4890bf172514658bb13e528c129d0f0b9a325fc898b930a1532ae59d452aa2ba25ca532c4fd292968b8515452ee45d4b0b943c9993f2aeaa84f945102265d114522ee18a2b6a16b129514c0aaa62591064d5522e1b5293126d58501224cd2929488aaa625a712947c2aa55c184a72044b85655551416aaa93e0aaa2e29c8113e1b52966411222c6146423cd14bcad049ace2bc2261c468a2228c6584ba3e5f8294ad1a228a14b555292fc8c8a2a3e9782952f55c4ec2d268a7e0772ae5693153410e689191722c52f1822ae65a1e0a2a5e54d6b172129554659532b432c97aae8b97a96819c304a545c5888d02762e99e192ab8678f62244b84a94a0ba2ecb109693e60a2e56861cad12e64ccb0a705795a2d54b12e1791572ce56ca0ab22aa4c95a11e13224c55d4b2b4b50c12c4730cf11e27c5297614a15a45cab95265a3e2fc1265f46502fd1f33c5194e4c4a68a68bf222a889c91f11ed182d0861822c84789388d29a4b4c10f20b22ecb50c125a2651710f17e36814e20a921945d8975249897e28cac87919246429c590912244903294e2245f8a315c176174a716a1b47311704d2fc47832912574224730468ca2c8358391124a8968ea5484b4c12322248b29411f5e4388310921324453d192464cf0c927a6848c97930427a635272ae43d5b29a4c415233c6f0e22441bc69091174d0836926444528498cf0de174888a526427c5da322686086912f1265488ba620b2634a68b9a6293911192a884f826834849d8b2a4579195f5790750cf2a4888772323258d0bb6844b835adcaaea883251f1273053d23c27c938a922415e2969d8770af152658a5a5a4c51713143c1aca5a4e1114bc2a4af13e054a5a8b99e15214a3a84d43d8d0bcab22b2122555b32542242084a12a1bc368770cc5646b1391795645d0932fa33c4f82fa6793d5e425c931944c4992a4264ac9390932442ecc16842ec6094a0ba1ac4fa228f8e656a8a15a2bc2962fc658ca0ca4446084f95a1522fcaf1928fa8a1570c949c6095a0ad47c43a1e0a549cbf23c2b4b12f429c0a707e308a915e8f853a1e5681ec47a3e43c4599e14e2fc30ca949c43c08b14653aae25c2fd272b49798b1f408b24c618b11929886594a07b25a5499e8b85f8328a52a48b8af0a533c7503f09314a5f9672ae15a878af01f86925c294bf0fe24c57a2e21c950a8875055224c113221c578a70bf09745c224a716722e67829c9792e258a504c4ad2ae8f8cf10ea99522c43691a17622e5f85f92710e28c8b05fa4e4786795e19e294a72d42ae49caf0a526221c224972fc2b45f8871468b8498af2c4bd2e52502b45e97e0cb4f4aa8b92ae4bab628a6797726209c92a938b92622ae568bd1966089e8cb2f25b4aa8d117209e8952d4c109732c0592d4648af4f4b695a34453c6342bda3162a9a629c825c60aa64a4a297d14929e9c8cbb2657cb184ba4e182a5829cc155cbbad68b82d65685f96a2744a44b95e939572a65154d0ad027c9522e658a314d2da568f605f92aa485fa4e6089d99e3444e4a7a62878568b54451d))))
(br 135
(k 10 26 0x5d53913258cbb88728e55c4e90a1d4a295519130608f21c5c89f96f45d2f2ce55c2622aa97a2e0ae94711e5f86b4bc274b11292f451a7e17aa985f9594ac5d4db0aa8a54fcd12b42fca38988a9a7e8b92b1b69ca3213e09345c518bd13e569493042f42642f44bc731728c836d99122958464ad1622e4614b4a887927225a2f49c98217223c27c224a697aa299312f2b44b55b08929a2f4db272106679310cf12d53444aa214a6090a2ba2f48d06d19e14a24467a3215a6092a0225456145f8459722b42e4c1060a8a948948b92f5192628b867867a6e56c43952928214514ad2bc15e0ad1dd190db495452de54d1702754d1b65bd190276ba933098a2e6094e21c19e9c9250aba2e3995e0a715e95a7e15e6da32a292a0448c92bc96867a7219c6195a9b8448cf2a45e82625792d1065690223254cd117e66827236c51a8a09f2dea684fa724bc146cc96f14e15a9485faa6515170b90af32623d292a64c4d11b6968948c12f422c45c95066ad65654d26651c534a506d19e4f82ae4e48509f45ca519e0da51b0a0962947b2b625a22e4298236c284bd495192d46e84c53700caa2a6257850a3e6d87d10654c2b4a70af4ac658bf021d2b0b95dcad91617e2e44ea622a410a2a52b06194e256bb854ace14e4f97e1674fc11e9597eae82bd2b1ac59d53306568538b09529784fca2a621d45a8a53343b89919a26e1b4932ce568831161fc438a291e27c534c311a2a64e8bf2ea554db4b40aeaaa1728ca5e4c42bc569b6112ba8979963342a49496d04990a33519172085464988429724397e0508be9f821d2929444ace0b211917cbf10e4fa5a5e9490a5046a925482a54954c10e548da0a95245342a4a3a925a860a6e4f85383999e3b868c578b21424f8bf0988872fc8523e5e85352b0c32fcad16128a6684b54d152334515310ad33c5f9b69282d40ea4397a2b49f0cb03a8ee5e9460a327c8b1b6334dd05c4af0af0851592d46d1b659d3f0b527c2f969064d3f2744f8bb2f42d4a38ad051acaaca6210a448bb97e25225659c9d1521340e22bc4f9372d4548c22b44494a9685a454d190ada5a94a7e4c414a8ca8e17e56498a7616a549491474e55d12d11f2664ed5326e51c988a9a721570a51522653f4b44c53928eb28bf334d14441612bc4b4a30fe21c25a66aa66888b1111a25f83453724e4449f24a17ea483d89527216f28cae96b051afa334b08b932c6b41962724f8cd1442fc7b53cad28229e5ad552c62e6334b2abe19a2c4b799117e2e5471612ba28e9c9554dd1709ba7651d110b5aba5c4bd15d4942222f4bf26e4e44ea9298827d9111e2fc5757519aa681524c48c9464942624a898902538b90f2232252b08a28a2ac25c8a3a4a5f832c9d2c44944e97a262494cd45c47854a926082144c892892aae668791822c51713b2fc4f91133d1d)
(br 147
(k 10 26 0x32c9282fd2515a53cc7ac215a578c901aa5095222c5a94d1829e8b90619aa304a732208b12e6aa960a72a4b109514e4f85145aa4a2042d4d528e4e46097ea482d62894e2fc2f45cac214e0bf2d4951762745684f56124a354a917a6082fc4a8d513a4b45e98253ca314921c354354a717c354524bf172588608bf3340d52fc47b220bf494bc860a9227450b3e1aa5893d1b427a494c127c5245695e95855c9519a6445c8abaee2b44e45142b4a78bf32cab8b0a762f53d1614ac4a5490fa17e2d4958a72e4c10b91392fd2545c15e4a9a236d1d26259c9f82254513a25a14a3744a93e5146689d89d8a60893352d13b5c470c968bd4f4a69495542e45e89514a1ec5485c8ae27cc90468912fc4185f8ea25a5145f97a17e5c85f97632411a5494e14e3243186d12a25c518a51a22e4618bd2741762753f28a5791e2e213f2a45c8c92aa2941b4cd262c6815e53b0a2a46489d89d94e9f8b90c94c4a68acae2a2825d5b0cd28a9f94d0cd1429894614a998cf8ae8a30af29498b1a4cd292b52f1450dd0975dcad96929a192a485390e2d25785d91e97aae15e336a28459490db2bca299f2fe5bc2bd5f0da15a5287b0a723c29c6493ead82155945c624515592fc514152a295a0a928ac690a1121e49b94b2b2324cd1452965245f94612d5145789baca538b98a8aca99a6217a15125642979514a4a9a16128c669ba9281dc9d25a25a29c9989d27c4b453ad22a24781765389f2622f8950860a74c4ab9691443687b14a5480be5389fa7a1dcb99762b45e8b951424c9792e05396224c528bb564b484b9526689882e81e545122ac8ba9465a56112a10a274528b153425ab08b195268c4fd8f0b127c4aa7a55c12c4384889d2b61292b252a5a4f8a9023ae61383b04b13e648aeb1e978b08514b487b58451a7e6684e9451522145f44199a29a8e89f13caf09f09f51412a3245397f5aca495516114e9d8c389528ac585e8bb21d3f2ae0a3029b3a9693e5544895712f5a425e4f90e2542ec4f4c9336a28cd2945cca49512d25d4c58a28bb8c94fc5dd73326b092513f4c4af05a55559cab8a90be2b2554555774fc538978c5a7e5d8569722ee5cc4688713e2ecaf066aee5a57113b4749745c0ad5653d27e5548e84293f0bb63427eaf933554b8a5e27ebf8b58b5a7e4ed7513f54425a42a92097a7a58c1b496a7eb5a621222ce5e91713e23428aaa93b2d65fcb1a7e2d628a4cd771265684f9454c445caf8aa93d292b38aa89113b06d3f1452aa1769693e1a14bd7f03aa526886695a30eb194ab08998a52762b2a2a4a23a2a21e491534bf32c06f244979862c4658b915a04097e196588ad0b12a491172a88b4895aa2ab8548b91b45a42fd514cc24c4b84a97e3c8538cb17e2b44f4ab8855641529e9374742d229d2b4c4cd35404988327ccb17213e2e45693a15a5885689f22424a2c49f1724aa2e23c2c62c49f15222c5c84f91e13e519ba14a093294491572566a8668a52929289f12a2142c213a25489324324ad12f2ec5253f13d47495a8a1694bc0fc690bb17c5952b13e32d3306a8d2116354931962141aaa48b21aa3785293e0f22246492a4884589295a2964a89d1aa5194e2521969894908d1340cd6cc7905f11223c4293e4ac528b1176d98ad1220d45c929234931451941aa584a69261a56912514a96829e4ac9336e6a4c392d336d985292f2ec61d6375c35427c6909f2243544a94611a5c89696228a548474934a42524894ad0823a6597108d24d451894b4948498a72ca4b5690a512514a4988112a51ad60ca244b993b0cd14a6588d0cb2764c5b11490a6afe5245d92b214498ae94929a65a6624a2952d12505c8592549314a354a35f4bf3050d)
(br 142
(k 8 23 0x19a304b11465aca39571725942324f8ea14e32c972aa8b88b8584aaa2e65a6e2b610a9895e060a2e2f5612fc5a847cbd2d628c6d8af11f1a265a9a4452d0b08c94345d51125a45c4ac2e5171bc1945351136ca499e2ca2caab86096a0b5304aaa2e4ccba91112a4946aaa21822fc8f94d11754c08f3051f4ac678db2662549ea8a19e19a2e5170c128ca6813e9b8bf089a2e1d4a396d16a8f8d12629694d19e1372ae9691f22e514db21a569251aaa5809d304614614cd2ea1953108b2e45844b9310658c12149f15e1543295a8b88b9a20cd1622642c4c145cb50a9a625344b9492b651ca596f2fc09d15a3793745ca989f33d2d1aa25539)
(br 153
(k 10 23 0x1aa584bf58c5f8ad51460a3255ca68772f45789f14e3440b517a969652a25f896a8a55c9e8cd027d2f17a5151914e5794d4fc0a74bd2d27a898dd04bd192f52515233c4652b26e0bf2529786585f8988b52a49b844c5aa7a4c4cf0ad28e27c9b97a9684f42fc544a299e2d4ad2a4bc867a62464cd4fc92892a9225a1529b93d17e51c5ea560a919a928494a713d1526786d1025a45ea560872f5450a912b2f45c84b95a9f9aa0a399a4a4bf26e6880ee9f93e334679491721821824f92d1aa10a528b52f4dd0bf36d110b9155374a88952f45695d28a2742b46e99a4b81124b895374c105197a2842a492a6e2c49f0bd13e2a47715521c688c90a932c4fc9785899a256548b929c5d8aa94f2e22b432c0ec258378d63344a84b8ae9f94e28c3d853c9713c5dc6705fd2d2ee9f90e08732c5694f27c146cdaae534af06693b0c152d2f2a254cb1892981296464979132762a2c39315fc4bca496312f3349894d1294aca8aee30225ebb8c7ac64ec5fcb891112627c958bb30427a97ad2b3833456a22222cd94d2aaa28b4823511165204524a594a292bfaee5552d17304baee554898765a4578872a4171304b497f59ca68872aaaf83396327644c4bcbb8bb94d4ecb396333e4b8772beb780d64095a076529222c44689505b27ccb1161763184f9261025182052f06525e5dccb2c64b8c68b3aaa3b8c5894aa64385fcb19552ce658334a7304c3aea12f30489a9a2566a8bb92f0bb196334a8853182bf87b054d6529c3b95a13e4654517f0bb514b287766c59ca3256355114fc14a948978899824b8772fe21d4f2fc17655ca4a6e0a6528bf059d652764655704dccd594a885da262fd7f4fca2815e3da6e26e2b5574943394f0a29762741c4cd14e08890a6852d111274444cd17f1025044a952568a297f1572ecb895549419c22ca73252f15d28aa684eca797e10a53c3492e25e9f8254ad55c15abf89f4dc1844bca912e25e66866abe6dc25c33aee25ed386489725eab93712a539821821111425fa562b4d533d0d)
(br 134
(k 10 19 0x872444f8a90a312f1462451114532c245251632a4bd125196668449720bb25c346b795b5dc56cbbaae2b6bf85385682f9523445eaaa0a929cbb0569522442042f9762f4971552b643a7e2ae56c94a6e0a34fca28b4a6e12525c2f97f26e24a44af62782d2ad8974dc508ad27caf16509f514525253042b4524a503f8b9176438aaa262b45148f18228c2bc9701597f5aca7444122514a505daaa29cb18ee2fe58c9f15318d4441b49f36e1631d449aee4b8b08949222ecba87f21c182bb8465a30a529d635ac5fcc68a4aaa2b56732c4fc19c57856977042857292408cd29444cc14fcb594e0a764cbd96f59c5645246d0409454fc458a3035614b4aaa122102c6b4216959c9f18d2b44446925c5a425c668c115abbae2978cba4a5f89b8ad036a6e5c8429525244dc2ea9f94e27c418b924a608670bf24a4781724784e93e2844190a5c40892952517e5d87b0bb304376ac8a28b3aae4087f19705d55c5dca526e5fc634bd88527e55d671b4514c693e32e4dca28a294ed095a9782e45789f1421062764b8bf14e2a45782093e5697f17b14555cbb4bcb192b0ab8ab94e334ad18d14e5084d11e0c32b5130a73041fcbb02b94e1fcbf0af08717edb9752e46ea7e5444ac668a518223c0da54842912334948db2b41521b4ad1b65c8dd4dd1133c3345f9492ca15a2322965f897292b081349f12e548bd2945244504185f894a265692b5846690a2e44ec2f45282c453afe9f8c128c44cbb0bb2b2294b90a2982b88a118d2765fc5dc4ed61252aa86858944cb8852a8213733c5fc518cd5945dd551552f655c9e98d4fd590a50cd5c4cd8c10b926e66ca9282a295a978468ab95a19f564468af1620852b43d97228a66b2628a335a129217f0ad2c4a28870ad335531594ed3102488917a06d33c5f972428cd1525283b8668bd21415a6646d2a22f4b96144880af5bcad4c4a30b90bf0bf225490b9214538cd17a2b4c1494284588910585532e6494b393b2fc978830549594ec8992927c4fc2a57529c1029f8a52bc25c25ca0a7e4c452b36568b69492ce5449b82a4c114e27654d1958454c8705299f27c43a5e5c4abafe29213e3687510eb5836afa544b7967167306978a9a4ac68bdb522f62cea2b3625e5d4a895318d5142a236975292b59252449b85284391325c60aae12f5dc1b531182b897616f25ebb96927612f4653f0a555d5532d17)
(k 10 22 0x1650ada9a2724895721447d452b45184784b94a51c4e89e88993d2e25dcaaa7e13e2fd2f18925e1c54732c2aabb9172bc2bd570a3a5ea680965f89327a2c44795732c32c9f15e8f8baa7e54d172d627a5789f13f344a385193f0971fc204a709724422c4f8d1294ad9474e436c958bd13f2ba5d4b889d93f32d1708b945204ba8da5f847c5144fcb90fea38672fc5782e4bf25c36ca7534054d3d4fd1717a5789c94d25c47aae0752ca8b8a528a36c36c6d33c4a414a224244cf205171292f428e5e91e13e4e86784ea7e5c8368a53452f2b41452fd3f13a55c27c5e94947c2c4978bb0810a7294368cf12e2522049f0ca2525e95a0a32b4ba949514594a29728b9828c8658af0b62443f97f23e25d190bd51422cc11cc46439ac20a715e1965e8d14645493a22e9788126e1820db122568a51329c8a925e678bf3346e827c53851d3f11755cc114d33c51836ca38d14fc2942e4ad14e15a2e4cf17f1725bc588a73041825693a14e51a2e1b65bd1f4e414a15a678aa97e8b88b9a221c2bd570c114a5388f28e22e4fc1028ba722eca39721175bc6097a97a325a8a28a285297245821c7327c478db1522ae9b86646d0af33d1f04f860a8a2e25c8a28ee8b8db23e23c9b8a92d46e88b88f11727c5491f15e4dcbd4940ad17e5e9992325649c8bb8aaace2ed2913a15a57aba29c6784c8cd10e2845c86d14a2ae5e93128e5482e45f97aa985186096a1322d4a90b522c4e52917216a958614a107d2a48c84dd1306d12e27c5f85f94e4c4a92b427c8b0a74ac2a4b933c0a12fc1825f9191964dcad1124f85c952528152408572fc8c85d4518b52a4a733409f25cab88126e0538aba6e9e853a5e334a91726782e4a94acad14a2d4af04088919a11e51d690b219462cba9522e4309292fcab9372f42d230489132132cc95925210a5c9ba9f84dc13e5489b8dab295a1f43348511e11e29cb90912fcaa9250912f44689d0bd374db09faae1765f96713f27c3b8448b551c1ed3734511)))))))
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 hr hb hs h3 h16
  have h1 : 106 ≤ p := hlo
  have h2 : p ≤ 106 := hhi
  have hc : p = 105 + 1 := by omega
  subst hc
  exact one_case (by decide) closed105 (fact_or (redAt hr) (redAt w4)) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2.result
