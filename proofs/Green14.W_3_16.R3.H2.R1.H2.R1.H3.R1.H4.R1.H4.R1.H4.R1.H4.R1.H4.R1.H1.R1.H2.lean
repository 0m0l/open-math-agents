import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H2`: the innermost unequal reflection pair
is p = 106, the pairs inside p are folded, and 2 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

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
theorem closed105 : ClosedState 106 238 ((Nat.lor (Nat.shiftLeft 1 105) (Nat.shiftLeft 1 117)), (Nat.lor (Nat.shiftLeft 1 132) (Nat.shiftLeft 1 107))) :=
(br 115
(br 133
(k 10 31 0x22c26a2dc6a92a1aa41889142a78990950a123c5c8c70ee999412b611e36c6695b2b421aa78cd18e56ca08bd31436c519a2064a9e16e8689c9a2479472a64fc6d95b1292f4638d60608d553d352825549894d28e544a293f27a0fe8d90d2224ec8a95b25ab388d97f01325e8fe4182f46aa9e2b4770418fe6894617c4383b8c107b344a096b02a51d304874fc1421461ecd12b24194b1b65044c95e0771423f84c8b913c2f9412d62bcb70ad27e6395f057a72678548549160c94cc234ad0a522c5b98e12aa7856a821726d90d0a50873043049c9292aa2bc254c9146498c50a931cd10791b62dc9923d3702883354f222505551354e4b706d2b4752be2ac4389191a2724591d12a868990832944084889ca224a4988ad11a2645593e2225489f99e2bc474264568cd29a2324c4c597911c254a118b21c10e4c5352f2a488d91e4f89993509b8814fc4f88f4743e8992a4c109492a6a83548728e2b44e4246a584f0961a44187526a4f443a9a868cd31409e9294fc4a4cd2144aa361292155f13e53c5588f04c49f46c9c95b14a13e96821d374744d54f3045182e51b2bcd109ca465043693325a3441b4ad36ca71290b71aa13b4a449d3d21a2e45389492ac19471274d44e55912912a999190869463145394712a56575129272a591553c3245c849d3d2322aeb598211229c99064982518a7849c9aa9e5dcab98f2fe5bc2949f15e518358f20a31acc114e3153913f56413953c578911ac9da9a2824e45195a27a888a69b609e29e5785789c94655ca69a213f1dc5f11d29c264688a512a2a44e8b914e314608dea5ab62be55cad95329e14f564a49531e42554724e27251cbf95f0c14748a9114f42723988891523a4a46883f1324788752c6d8a59152bd7311126a455672cc2cc8e85291d0c2639790a529ca789a9a213e4c8ae84aa6a26a6897a13e1ec5fcc917a9f89a88e829ab21411921f90d3357f1351ac334a58689323383c8830794349a95d1ec52c8691e1922f53d0bd14e4d44f84c8a111e2e4429666d82cc9b8b926a29cd111d4345689f0ad36c2b44755d03bab627cd10672cc5c8ae94b29e1d4db0b91664b9352f4a34e430e2e2408a52b257cc118a2e45c42549e8c918a075304cd4d4325293442ac568c519a3e83455914a464948a915a2e25c9320a52e466a1a1a22723b8990d11324f8569560fa4b97a8d819a4f93d306504b898213e868ab19e32459859a6a08d15228c46c558991dc2794e132599720cd19e2ac598598de2043e88b14a8689f0cd3043049913f182ae8599463257907927a63a221321f42cca717a6aa3e2662f4889452464f4968609792de1412f441a3e4b43048f06088f4749f112142888b329e9c85e9521992f24ccbd45414a9ba3214d4b48c89f28e1922e48c99f2be4b53329e2649191559c378a705044f91e29cc112a2224e49696614a25a63972354355290ad1664549482b5335bc2f8a912927c5795f12953cc91292665ea9223a5742ac2041acbd192b8840971055ae23a84f87f2f4c129e9c82728e982a687115f5242341acbd4a43244690a26625a2f43e85ea3a574146b78a715e53c6b0ea9c93259c8a9a205e85c4ad2045b9572c64dd412d69c9272ca48c146504b91272f468a9a09194e5ca220a096b28cbd2ba29c56a3a8682e4464b725a4c8a688f8af2f42e4b723a5685e952166688c936d13)
(br 137
(br 98
(k 8 21 0x21a12d2b5391064ac48a8211e0ea448792b499a8215a8a965031c8b266204ad4640da568f6484a508695a4282565295a21443a4611e22a4cd2b32425e324a4a2a1f449c99a8255ca19392f431c5492b29a5a46494951c03fa1a5e88107f234ad0de2e44388f0bd26c4e832515232484a908d29c2b44acc912b2341fd2127229d4732c4ac2bc3d9a228e17a568cb11eae8a746c31c1ac4b48f15220c22ca7294919473041521bca0a42242ac94d25e6a86a8958de2ac2ac2a4cb4cc2a46a96629ebd86a8b31065384293925e355710a70bd06f51cd511f46d210468de6386487b34529)
(k 10 27 0x2e45985e96e32415e5e85996e3088f09188612d504a78d6474a295a27251547023539196598a796e2a45c8ad18212b494c6868a5a3343e8ad3244b4d514a4448904c8ada5a33529246282a38ad0fa444528d52242f8a514626c4397f07e0870c6c195e1bc3346093e23c978c20ad23c12a448b34a43444e4bd2bc16e9486da821f55f25e3582f53906f2ba448d124a4bd650bc2cc578c904642bcbd265392526d90d5bc4ac9c84acc91421666a8cd1522f5290ab1729089caba59d3305ea822243688f12a2342b51d0c94a44a42bca314a2f4a691d18268aa22de1922f45b86f1a2234af08f25e214528cd0fa574568af21a448ae17a28415e15e958db16e524c91562e4508a91823346a91122406f1a22bcc910e448ab1722a48e8d517a178085344a08b72be53d291aa448a91822e4668bd2ba2183446d90d2bab79410d124a2cc548bd2bcaf8ae1f499a7a08f2e4688c90d119a2f5291212cea381a227c518a115244a522ac6a8bd19a3045ca7a0688ab12228c894a4548d514a3345e8c11722b4570a7a52444a092521a4f5510894cc7509b0bd2825b88927a22c3e93324a294568d519a304688fe13913931cbd1922ac1f5392649986398227c9280e4a89592f4244b2899164ad11e17a4aa3a4446daba2e4668fe0ab36d670504c92b4b3152172146272a897a46d0d028c29657c13c3ba8651933474bd19a27c428ab0bd46c9289c8ab16751cc10ab31c7f1666882b44e44f8bd304475691724b42e52519a264147474b2a72689291112362f468a1a36c7f1922a47514709f25228c3a8a51564c8cd1395044792522231c548b34842e43249912d2be24a9496646c4942e52f1a22ac9498e282ae84e4b92369082e24bc55ace574c74444a4db1412228689799a18e15d2ad11192609128f851c9182bd2f13627c519411661412cc631412643455f12f1a291813e9288f2cccb03198e5b9921924bd29224b0864a362f42b4524c92661e468a9a2a412352415a5494d32c32d892f2152348a696e15a51d7f14d1e49497a051c5b86f27a5e4bd23aae952504449192524ad2f11e2145c4948d146c4c9250a308f0978979166389959c9595a02c88f31cc5847a3e568a34944951b14f25e658db06b17a31c368cb27a0855348f952689923a82ce2c88e9460ee20c2649b15d28d1b09987d27c4d92f2964dccb0610a11455644bd412c223499141524504958f256856897a825b97a15e928fe8a86591f0992e43e84c8cb090a4a5c84ca82a38b71522825685b84795a47c578cb48c47c9e895a8e608505252564349099a04f825a665148d94757c26695b1e5bcc115e2565c84f8549729090d08697227c548c12368fa2209919668855891a56484868689664f86f11e47c568af16e8e8658518489961d450ae22548d8ab19a166549492222dc3348891f15e2a5211b694894855a422bc53ca392b2ccd529c3041710a757cc1093a22a08a09324f92f1422345784c9720993048b4ac4a85985b8b915ea0a422826d847d1143413e12b21d1126e539650de2344c9521721065990d29425456c4c8918b71bd4322a132658308950fe99899a36142474a4a5e2c24bc264a914645832d33304bd02646132c4288f222362518a106f2a4b88ab16e2cc0308e2a186f2f45097522222c54a4216e538db24a9484acb325e4a454848857a8e20c5992b4842be948992ba55c8d92f2665e9aa0bd23a2cca304b9472cc9591d15628e578710f652494a4a171256598a32144bc9299a08e9464a44c8b92f51b12f2662e2a887514127cb392b12f51ca485582e28e8b22a49f0ea9e88ea4a6081e82c88e93216650d292f44ccc112929c27ca907f2e4cb3449d))
(br 134
(k 8 20 0x752c6a6a465e92b23609a937554bd09f534889412c61a230d1d0a193a30c668b929e9185c81e49d172534ae9964452b27213a504894f41352b25351b34456926026a5c4b955446a3658ca088113e9e91d14a09f46ca6939344057c8d444499720772e5391022a53d1a232d2b15a5380af56d352568d82b4a5a9a4d49e94348c1393343ca565acb095729a4554111b49c1e42b42b65ea56a0848ad62569a95d23649ccb3144e4272528a195a5c91d01464995a27434a8229ccd18e5d4b081e42e419c4f91d11d1acd107d2b44d48b246518fe53c4e97a05c9a21729ea6a57424ccd2f25951b0ad57c3a83a8ee0ad5e48d13e538810a618c24c610fa126458488a095a558518ab2cc548c74442b22f4ad11e5f4b89650ad50c9181ecd14d4c547c11f14e07eb19728889f29a4749d85051f2f449d372461411dc4f8810fa22cae84798631c52a56314cf)
(br 136
(k 9 20 0x2c64cc9f26a8f92f2a6524075494a110e24c47d2f31c1f48b0fe0ea63925097a4a17c931662a45b49793d224a10b310e4e8438cf03e8754f4a587e0f2c98258a613c55c6b11e53a5608729ccb0a10a32a40fa9e895895a3a1f45290e4e4358a329c4cc2569e95251c8f92f4d51b04844e9661329fa3e0a72343a89093224c618618f295829c791468d92f03a94d13295859a8e23e9ca6633c06d29a2bc1747509a0ea9ea5626ccf17147cc72e412b0d6998c71664e55912652c4ac35820cc74bc9f8b347c519152b432c32c23a3c9520ea27243a561ac5194e0f25c85c89f1465692148c4f45c8494c724a9786392e1dc9f95a2e4264b315b28c28c9317127c54a3e21c0b34ac9791f4944593315230d2902be3595a2cd2b0c712b4bc5193d47c2b49f0791465484bd2b1526583a8ad525150a523e1724d89f33cc91711522ac5b8cb19217147caf83585d4ac4cc870a725657c33a4210e565292ccd51431961162b52b027e5693260c948ab22d1f01752b10628ead8bfa7e2448b19250ca48b91466786789310e2345594e1822dd35061c9fafe8f89591915f1328f8958a751cad0409824789b01a4a711e14e2469fa3e19e499824a49e94227a165530750593054911f3245185396e2ce90859c8f8b3a361f4a7102234938c913628d3508d94e26cab27ccd)
(br 147
(k 7 19 0x13229a52cad0b30c95242f4a491d4f46385194f28e52d5332c29e152659a2978db16b17a2a453d2f11e284518ab14a9086591b0cb51d2b022c4c97a6588f2dc324c954c8914a1324e92b2cc50836c9f25653cad053cb327a52cc951ca692f15692a2a33c5046d921252474568c127250c95a3e4649f935)
(br 138
(k 9 22 0x15d3252f16e23c908db0c318a2f4d14dc484688584585671fc1fd2f29e25e12eb58d12ba3a84598a5e8b38359925b9960618db28a254c928e32c5ba6e17113a478cb53d250c529c2cc27c1fcbd08f15e6d8a3abe53cad0ad08d53cb38478d6628d10794f443831c8f0a505c46b2621264c9161164786386391e619925689d0c308d264a90ad28423c6287d2bc0a14dcadaba61c33d4f08330c2f2568ce0992b45094f19e2749507f17c3897a1320972f54f14f18e5743e95a274cb0c9054992478c30af2641c465a3a2524e8479422e2544a50992522845797a68a5e28e1a22cc99276274508a3a5229451cad02cc953254f05349d91e544a98b317151cc959c08f0ad59cc90c930d711424a52f16705c49496644a9e5344987f11e2749b8b3a5e31c5399692a561511666d86da8213a6892114e2ac5086494a48c14f3152b04b8615745749b0d64acc71122a44995a33c15a4d93231423c294c5344c91414845584d8950c732a17cbf8ac8309922a49b2b44e84c91a4f4678ab2f52f09909b3242551d0795d44f81c49299227cd10d136c558a715224a1f4ad28c23a23a5197a2ba569252d2464548c55851f08725e19626cb597a474b889f0a497ab380612652f12a137264a314d5a49e88fab207f2652b2925eaba29226c4bc2f5474ac53aa60ac92b26e47d330ac89b1fc5792b1529796b0fa30c564a498a5e859c97959574a32b44cc2641325fd5d10e2664f9961328f85190626e4d8c52f42f5491335e4b5847c97a66314a924a30cc9065a7651c20d2f03f8a32f51d14e256578a9047a5e618a698a17a9e89893d14a11230ca311d25e5483f8a31965e8c494d17a6283f8a914a28e8f88f254c904a8bd4ac51828d2f32d293451b)
(k 10 33 0x504a792b2be344ae9b62522c68f96126a27c23e52cd54acb586a8991a24bc3e8c328222462a86908af9590a7aaa5644987f256949aa1aa8f8aaa5e57c4fa425ad3306a92a3341aa4a4bd1555f44cd2f0d5264314cb13e252958cd2da2dd2115a9f84d4b32ea28c9797f2c22f45685ea86a88a78cd28257cbf9432d65846292f52414e5549797f3549a8948c50d55043152f13e3245c8a31822b51f2d64cd4504dc9993f4a44095d0c5266979aa0bd4a54113ea9829e5995f1262ac578b705e8912a4b4833ab2628999350c526aa79414a42cc5e8b75f40d6658a10de14e5b99a6a89f894a564dca096125e1aa9a8710d51ec2426a945264265431822b51f51c27e29e1524a4a70fa1162f494a822565fcaf92927ea984a4a95552126624255535135324d525e9e851c29caf91f18a909aa28e4ac4faa625e6488fa6a1aaa0858cd519a94a620574812f51f1924f4a09310d14a4b79372c65453b05e84d8b92622b45794630cb3a964fc5ba4655ca6826e4c88f146918504b904ec3f94103b87f64ca31840924d8a10fe358ab36c1fd4727a276908752f4538a51925c51f05ea3e4cc428d51923045292b0fa335350851aa4494d16311f28c5b8851aa29ca688911a32466a522825349192631497a72272282324a326655c5b814e5b8af4844ac26521292314b3354354609214d4a993b0ad2ae4fc618af16e4e52329a968a592109917f16d52cbe9712ca50c2148d2e46389695d48c508d515a294668c104c9b61b6568cd0ae932282a5a46166a18a08cd5942b45102b55b36c1dcb309952ca1a8e24627e568a518e504751714d4c947c4d49196b2a6246a38874dc1926a9354f41664d4d513547d3306484488515a15c4e966284558be9455051f4ec4852f29a0b33552914724254c354af25e4a44f94f27648d2b4943440ad3628f95728cbd18621499831e9593f152648911421e4948d1534166648a695a13b3251f25227450a4a2dd1d05e864ae24ad351334b40fa9aabe26aac85eaa610e5486293524a5e41e53d23e4cd2104a94e15e92854a662f5290bd5351b14f14627e4acb292d2724cc9923e8c8cf)))))))
(br 137
(br 109
(k 8 25 0x1dc4588719f27e5b97ea68bd89e8ad4fc998cd4e43785b8fe21a47847aae13622c22cbb88f14d5348d9574ccbf0c22cd370fa3442f46f0bd1fd1d05e8d103a94260a3ab7847ace0bd5355f0ab91b15a5944fc8e91b2f48a97ea384cc86a6ea780b14344789d42c308d12fc9705ed3f22aa089948c03395f2c44689d0ee2a409e469725b8468359622162d95a21c4ca6e5385693e0ad08a9325b9434dc8d8538d1474af01fca11825e85645b97a8e88f1412648a885832458a169694f2b2262a38428bd50442ca6a1a2662fe5353f2c2266a385092d15e3e8acaae0c95154114e8e8a391d16223c4fa2a5698e0a705e8c12fd3324231ea18668bf4e453cc715e9b88593246d290bf04c8bf2f52d11d434a18cd22a2ae0ae8a74545898e4354305f3343348f143282324af13e0bd3444c8b119a53ca395942c42cc115d2822654509989f32450ca9474ad05f97a4752907746d1f)
(br 133
(br 106
(k 9 16 0x13f3164dcb727e9f9425753f254668eaaa88f08f31c16e0fe5087d4844482dd2d2624a51713f0a14b48892926258cc7244af83e95e30445c8309b93d142bf87717a9898f2de53d47098a8e4dc0d6418418a71243f90e5788f165222534b892126e4b45559b2fe9f814f1bc4fca389e539062dc638965989f8b70891dc478af32417c2323188d25e4c52d29e27ea28358614dc1fd3306b4bc9896e8b88f0a488888b911524592ee1525e96e2c48b0b311e3243f8fa0f623c668b10fe2f4990b70b711e2bd2d0a9444a708907f13f22c1d44591e5341fcbd4cc449652ae9f9491495bc5ea2e29a3e8479322de17c5b85bb1eb581f48f0ae8d645c8c91626455a5e22223c3b94e0c60c68b85d2bcc72b44c41bf4f49f94753c5088b0a39422a453d5f15e53a422cc428969310af14e8c8c91554a51709092225a568999924785784a4692622a4594af244244a108f08f156508a915e5698e0af1d451c912f4c5)
(br 136
(k 9 19 0xad08b18eb593f4bc2d69797f2ee9984b89f57cab9410a69f9674fc8b2aa162b58bf14e2ac5555d063ac25542643eaba2aa17e9f9452840914bcaa98eb395f0c755cbd1550fa2f44b95f14e3049f0ad1552fd210c716e554578bd14e59a5a15a2aa4f4638a70c12dcbf19227a31cbd4742c41422da554b32b4c719204e4a1474a498e38cbd24615d5152f1121165ca8e17e0bf1f53918e4a4a088515d1842829f8bf4745ca3e0b925e568bca7e93829c428aba7e5984fcb32dc978e309f0992425c8a12ca294569190b32dcbf33416e4b54112e5dc919732b658cb796709c88f1390b15744f91d08f172b19169f8a0a465bca598e5ac5345345853f2944fcb5a8a0f2b2824e31cad594b59392c65c81652b53f31d674cc13349cb10458ad49cbd2822bd5f09c85f99a9f8a51465acb188d2ce27e4786093e266af8af18e13e63c9f8af0bf57cb129c29ca4853a725549694505315a26630813e3a8ab4fca72de638554b15ac5548eaba2bd5706695615716731ca28a90c72bc27c7d2f45385699a0c729218e3395a07e538af2c447a822841561542ae588ea15a478a529c5785797a5c819ca70972f4bf0b101d4891774e4559625645495a3355d47d0d)
(br 151
(k 9 24 0x1169493f02d88f0994cca682da822ce12e3591f14620c4a8af45cb915557416425cc91461463f8b715e2aa5fa920c914a17e5898e28457a7e20423e284b127c558aa96e5242dc5726e3f83f03f83f132568d609e3d84715628c162298359395249708b47c5788315516b524554584aa94a2042e2aa96eae9410850a516e5247f162bc97e14623e528c296e1d4488c91561854e59703904c8aea88750b718458859cb71fc59c5b8b09551fc532b42b49b95e8b97a968a09572927188f80ae21c6b4b428cbf1560d64f52912d27c2fd312f4639a20bd18e2ad3129e4cc17a638971929e863a5215d2b423d2914a5f815a5e8408ab15e604379929894f051aba12e5ea528b8999394640b12b42b4c90ad2bd170650245172ba48cad25cbd0972fc4389e97f11a3125e8a497e2bc8c98e18e6088f4b4c51471312dc0a65b97227c8c8ad1c631451cd114255c0de5b8e318a2851709f47c2c42b4c505b97e5c4b397a4b99a0a3b1e5789713e49c13e5e93114a2746885f9c62e46493223c25a5889897a31e549650bf2bc6885f8ae95e565850bd5ec6495a0ea38c5096515e2e4b7023c2142823f97a568a12e423cc931c5588314621cae8649a225c6289f59d15)
(br 156
(k 10 27 0x5ac938a70b35042142c412e5994b3243b85893e8f84fa7e1d427c7f14e06b4fc1d57f2dc254af0c7305170a5192688648a50a7a4e0d616545c45d374fca496b16617c584569292e65ac2cd371fd2d2dc0b23290e0b14b43f96f25c1fc9f03f95e6882ad1706b34445c7f2ba22eaa815c9e95e5985992d27d1f13d29e03fa2e5c4a496e5bca79212e42bcd15340fe9f8b123e55c5796b0ee4f4c70b35142dce32f45ac5b9490caa8e53c9393f0772aaae89710e31c4fd791fcb195b2963442b51f28249d2d13d4a44dd311410ea4c49494f28e484999272dc53c9393751471896947252214b12f4bf05b96627e0ac87e21455ca125a464b115e5949e96656831e8b8bf0ad22e4a9711fcab8578b71ac2b44b8a397e264a097147c1fcc70b286b4c53f03096e23e4f93f0b715d2b49897e5087527a5e8589920a395a5ccbf48428c594b30950bd2d656c4384ca6e4fc7f0ea578599820531d44a8af25a14a4c98e2ae5385197e132649a28e82525e86743294607b2b49891912aa28a29562c4af0bd53417aa78af5bc2bc8714e5fd1727a4fc25a58855a7a0c91ecab88b8339172cc4194629c5895e11630a0bd55cad0d1a52504cd9832de55d4f28e8b93d25d1f019c9e9552b290a3e2ae2fe5892327a1629b9272d69696f29a0e625abfa7e6382929096218e969290a313705318c970a349c4c418ca31ec2383e8a295d2622598e2822b97a17a428872fc2b49b91e0ab2c42ae1f822cab14e4c51f28a6396f12953c31c8711e063a9247cb11665f9826284fd1f0a348411d3449fa3e4f813e8e9a22e47f12725c9b822c6f0b1064a3e534972b42f47f04b4b111f514b287514e5687b17a38c9f0530725c4508a789f30a5fc8caae1423f8a68ab93e2856531e19325d2d14e5188c85e9a28e8465572e613e8f8bd305170b915d26e3444c94627c53838cbd49c9f8851822b4bf05e9661552624644a8a523a8b84a91d29cae94112d16656a7e1174a54f08915a4649e893ae20eeae92917a4f84f89f97a29cbf1171729096e66847ca71562bc2828f97a2e229453c6292e2bc298a787713e2545097a12e2f4b905f2ac7185e8c5344204a745c4dc8e95928229c8f97e08d072ac8668a720431425c9f85f94d4dc2fd2722c2047d0a14cc5bc284939492fcabad611f2ae27c75292292a68639565383282f98a0c713eac95502e545564638ba63d1f25a2545648545cb1016d1727c45c4b8bf18ca69490a793e0c68f8a697e5082d82f0fe5594a2bc5f429a5f414aa0a3e2d66292e2c5170ee2d60b9916b5a4e1dc8e91f27e504bf0a52bc13745c9993f2ae5280969b97e07e3fad66382b87723e49cab917204bd2b40fe5fd172ae49c14a63a7e1512f422ea296214e6385394a3449f05894e1624f8684ab2dab886397a8f84a89f1272948e8a123e5f9820409825589f23c24e1625254d29c1ac968a7a924581422f57f4ccc727e13f29ca78ad5640ee5388b47418e969371574cd410b10b14fc5f8af19a3789685685328a508cd0ea1422b4891592544b4c113f52415aa08ee04d15a2847f1451d4bd0568a30fe588c10ee4b4a705e87f5cca48aca5a17a9994b2ae4fcb903b9725782f52738d172dd0d)
(k 10 25 0x5c9171022cc1e4c718a22e4544552723a28e5f91908ba1a2d6315490c72ae5751d13718e8a831549464a10a49212fc9f84ca2e2be629231212e52d2c45249f8968a727c28ea48a4a4e4fcbf08c966ab8ab11e528af049ca096b524ae854a7e28e2825288b2d64c4b915d27e4c97e15531aa48174971564fcb918a51c8ea2e12e1fc9f84f8bf1155bd4908b5fc5ac9902b2a448cbf8bb87f04caca525472fc2fe86a2e17cab93f1562998e5e8147294a11492b415aa4b025997309fa92868af04f824af2599290ea2a44c89b88e93a1d41d4ad029a925e494927284312569325f89f87f15e3597a27e2fc939312522f4b99653341325e9c617a4b42f458a1a19419a8b88f15e2429f94f14a16b1cb604752925cd0d5541ad1509e97a3354712d09955421a18e45d7f2f41d4a2a5a17aa78fe10a478434bd1525f86395e5697206b2c43b84f97a21a0e653c529624f9452aa63c15a4352d23a2557f13346453d2945cb328e31c2cd37159096a6e11d28a2668c88962c21c4fb068b96617a298588bd2644cc0ee275174b4648de9f88688e94f33422e1cccd28e4f827cb12b4a715e23c15a428c91220772f4a484721a5793727a48ca394f24e4cc4b40245334b4532d65694527a6391e25a2446f0af46448c2cc6f12a6697221a71aae5b91f0a390d49c3449491916e4743a87d15a38c5c8a112d17aa286690d1425d4a70ad1a252a2e27e6284b4ad23a14a5e8c531c0e64a42642f0672c45e8c947c29c19cab17c4187b14618e43855a9e042a328e96e0294b1434ad19a21a5e868a3a4a48c8a110d2324f4a09331a21845089d086a3e4649393d1a24286694e598525172325b8344a731c9f08695a4746291eab842845d0d2c42ac8e8a512a0ad4348f9172c4a70ad3241324e97a12d17a2951730e5dc1a28e8cd292a38fe17a29c8711f1924793711728e4344351d14a2e4b702951d43414a14a42962234648a111e5682b4b58b710e8689f2f4c758425a2c2868c52c4a391f0a6a5a49ca394a29a5b8a12fcc1)))))
(br 118
(k 0 0 0x0)
(br 106
(k 9 20 0x15a2cc2a42bd212d609594e1fd472cc2ad3312b5dc8702cd3f0ad2a45ea8e2bc51cb111e5b8ae8588598cb0de2a4a70a713d504b74849392b57c2742f457c274cb17a5ba9231405790e19c4ea923788f2cc16ea48af12229cab018aa3966af94f0b3147314a70a72bc2544585795f32c598c92dd2105582852118a48ad658c6498e14915e57d9b11695a5204589107f2c4b732c958a509f962658bd25a2ba3f86493a2568a895891162324c72923795e16214124a6295e2dc4490e20c4ac8f0bd0c521c10e65a564d82a4c50c513222cbd11e2aa639421a531c5e9560185191922ac3ea2a4fca485ba7a638579524ac6295a978888318ab09f95a5b96f25e1bd3313627e438af8b787f19a4b48906f53c5b8c907e948af0b125a4a44d88724a4e88c82b53f0a14648928215a8892129a1662aa4c4908b34fc2e657cb71fc10637ade2922cc4c8a1222668c695a1614fcc151c31218489122234585114b427e888b2a424b4b11572662aa488aaabe1429092b25a948948852ae2849f937232292968aa842a8e558ad53c0ea2cd291224ac594871625794e1574a42cc4fca74b41569489115a1e4448a92841569497a14210e4693614e1192b5650c22344b44a4754cc18c2a46f2449598e14f4a4bd85d0a391ab28810d228e648989524643244c565184af31517)
(br 112
(k 7 14 0x2dc98a3e224aa94d16229c2525ea5aa489292f25a9f829d252d61ec9695f25e56824a9392f12a5b99a16e8e89e84f4b757ca78bf27e47d2102c4b757c8e8bf1414fd0d0a12b206f08d27d4727e5389d17a172584304aa93e568b92929c85493e2e44c95a14a5982b89733464a4a09f4fd1117a8f829d254a425e2c4ad08f95a15a53a8e2f44bc9d1472dc94a3a43517)
(br 136
(k 10 23 0x27a5c8ab256979170970ad31c9e8972149f45c51d7127ca511e14a6396618e978d6a4627428a9093f32c31c7547c3f8a3a520a395a274918b327a9f94e13a5f82e45b8d61723e88f2da71821cbf16e2346389f1924f49491f30422e4bc4f8b318e304938a089787d45c9580651fd9f2be8b8ab2cc9e95b2422fc9f84bc5c96e16e5f84583291914a5993f14e17c97a2e99962569294b414e508ae84e89093d142214549792322324cca52fd3f04654d00aab0a8a50865aaa4c95a04f95aa38a91d429d3d0a5214468a38a52ccc72c45584e8c7324142142aa9512724f52f232324e304f84bcc718348d5d152294b12be5c4558b347d1d11715f12527429d1727e47445ce313e9982b4a74f48f84e44f94e2ca294569270a515a2724f421c2a51d4cd3f2dcbf1562bc27c18c558af172ab82aa9e98f2ce2e4ad0de234a70ab25c2b4658b91ec5fd2747c13e8f8af48c2ba246a88850ad4cd3f0ab47cc70aaabe31c91ad632e2dc998c105296609f2942f98e05914a1f49f1941645283f933194b72b431c4fc5b89f5447504fc9c87e2ac2249f852a725355112b564ad29c5944e58515f27e5fd452142dc294428bfa563f80fcb74fc579720a52cc4f8a71772be2be4f96524625c4e559020d5731d3f16307f5dc1e57f2cc25c5387f13a5c95a8f8609c68b96286828aa38a28b316513d28aa489e9454855f27c17286a460ab5145042cc9594e2728693e9388f92325627c9717929246451cb9065027d392925993f14e312614a8a1a569195140ad27eb1a1a4e44fc8f84ba1a5c83194205596b5248692d132568a727d6545c1368b88f8428568fe0fe51a2e22c3796648c3d89729445d2f2c44785990d086aee15aafa6624232c22ca723c32c928599729f85c9492325342e40224f81f8fe28aa395a464b105953f232122929722668688693e53a2e16297832a524f4b71c609f15f434b716618c4092905c45689f9724742b5475948c92f2dc948991294949d12f24a2b4509292943d91f2fccd02aa97a7a2bc8b9721522e4a51420aea8e28e25cad1722fd3d12331c4cc63a1a2642fc9189f1324e85549c820c7f14626c9f18e86a2e03a93e5693d18e0c75050d09f2fd1d47c2741fd3d4a447c9c82ac2bd172e494a5a334a484bc5e47d2fc5983783a8f65c8a084fa6642a7a13d5744c82aa5a45ca11171171721665590a172918bf43425e4f8c70b90aaa3e86a2e133614bf08f9422e4579321491f45c8ea3284189b2d617f45c4a5571335ac939661ec9784c856886a662e44cd2d25251d1725e4b81568b96b03f27c5ca1a1bc4cc9931c4b48704bc9f31caf9872ce18e4f45ca8e1ec51c9790e658142aaa3a07d21d3d133434bf0b90b94f4af514b1041a6648c9c8b7161256508a2a5e25eaa899a922bc4e4a88a398e2bc5b8852669e8639332e42fd2738cbd)
(k 10 27 0x31c22c9b93e8e8991826384f8ae978770cb09b98e1969ea5e27c5191b21c46d5f2ce15e1964bca11a22ca9e84752f4dd470f62ac27d5714725ea78aa8d112f4f43d8ab2369f97a29c12f15d51c5194228e1465fd2f55414210e3e94132c4a897a9e9e97a2e46089d2fc3045ca4a0c14f527013d246554c72845286f0f62548d88514612a578439a25ea5e49448cb915649d15025c7d18eab88d2920a131c3b97312f28c4e8a71623025ccc124a8ea2e0a32f49282c48731c5296b07557c3052711e18e4b8438a317a5f84e52f1392f44b92748c4e4ab0c11468b98a05697a0528a612e3d881014d3725c4f9461571468f93f0fe5ac4dc970be1fd592ee204b58f612e378a090e31cc513138c14a8f98208fa823f8e34ccbd14e9c8272628c71422bc4eaa25943053314ea6860a4a07b09714c3b8a34e44389f1c613e6086295e494539561232b2204378af2f405d534bd14502ad450722cc4fa3e568850de38d5931e20452a7229cb145c2fc2b28b92302c4515591469ca2e50c918cb47c548ac93a23e5f8b59c65e85f94e8ea1a11a0c72f44ea3a5248a93d18a64817e54a6624e27e4744a9472f53728a43493a661372d657c9394714a998a617a12a0a15e55514a9b9192645154113d2a4e31312e449ca709ca661792844aa7e2722ae2e49ca6611d27258aa21662aa5c8a7274172172a49732c4266a6aca38c5794a042966589520474b32742cc7f0ea998b92725ea1a0bd5354745c38c266634a893938c5fa3a1d41128b93e51c4e48e88b2929e83496260853cbd21a45d2308e82553d06127aaa89d284bd11e50498949112464548b916297825e2955510a29ca111a4649e826e8e92722e5e88f2552909c971122554ac96510a584b11822f52d14109522e8e8b932432486a4a01fc5544b2645793d2f51d15d0bd324928af4bc47897a9e2929381424a97a4f8648ce4343a8b128e8a81a50a14cd392921275452d2c45387717a8b95b22a56849c55d2d2c403b966ab91d1390ee5685997a8b9774cc9195b334b7)))))))
(br 134
(br 139
(br 116
(k 8 22 0x14b14e3029585546b1a35949a8a11622144b92d4dc2dc9d15624c2c44998e3f8638de4fd330c7256b98af04f94e4cd671330d64b429d354544d429d331dc2928a941256a785c91512b4cc9b04d54953cc097f07f06716514b15aa48fe2922794e5bc2853f10e25d3709f29241871ca4941236a791d2fe4ccafaae2bc53d7342c4d42549f1712c4a089fa3a11a1dcb909595122c2946d09d1dc970b114a54895852a6623a9f95a0752224744084094a538b127e2a44f8952ac29c8e9a211d26a4f8b2a221265c85694a668588772bd1f)
(br 81
(k 10 24 0x13a2e44687711d2f44ec2c45794b2f44f8ab0a730cad0c526c9588589a84d4b9966474b110b2e4b7256ab842cb30b318a2ce85a9a15295ac233c718ed23e0bd0a72c51f10e314618e112b14a678e31da0cf0e34ec830ee2b42cc9591f112256568d127c4ac8726e2565388f8cf47442c4391d23e29c6789a94d262959412460e34ad3b55d5107199e16233c4989527c3b4ad09f19e8ea4e13e47c708a791f42c7692b26ea583290b23a1dc7196e608137554bf857a5627cbd14e1554dc5994f42c7695a4d515052aae42c344e315a3148a885a3e18a4accf15e96849a569594a6287710e25c4d4af14227c6885296652c1351d4c514a304c315a2e4558b70cf3342dce123e3b525059a7648c2e69d92312a2762822ea5054938ca99672be216a79235fc9393e0b3216bf8cf1423144d8a702e2b6a764f96709f524e317296858a6e0570571fc4997a274558b10be26e6185893e26e858a71da5682b44da2a314678a71c638476a6209f5ccb393b26e9a81dd150771372cc9a96742c4dc9b0ad29c0f23445894d16e2a49f2de57ce319e3b55503f89311527cbd2f22244e88704b18624caf14e0b797aac8618932bca784f0c315e8a85494e6281c453937136ac8b1112334cf1c228271a561591425889d85297a304538b72b249caf9c62bc678ed4751b05386f0e30afaa2514aa8850fe538be588598b68a488338cb127c38cb715e0b91064b84b8aa9352c6136589725e84acad29c4ac9f04f8a2a6a4944e87758c958a529629c5796615a2c4ab47c2765885ea5649c548a71562dc20cc124a678ed4440c621c3788311a5980be8f95a28412e8f97212e12e3443499714a26a2c47b47cc50688f63b82ccc5059c2992e9d94f26e15aa583f47c7f1a5097097624c512b12b47c59962378628645892562c418555c5926e3584aca28b91149b92e8f9260a53143787f1264397a0ad47c0be8f88f9068885e9262543b8389a24f81d4b911f2cca70294834ac3384196d17f14cbd0be0bd5bc4dc752564d85894e14a0531e4bd47c14a4593708b5ac4f19b0531365e92a2d62f49a99b2822c8358c667831425cb129612e3f97a0ee578cf2ac1163455113e1dcc309b8b924a24c3a8a711a2844a8bd544b717513515e598b10de24c3b85794e0ee618ab02847f11255c5896629cb796e0b15c49f13733c29c2c4ab9661664dc53ca993b0ea3f89f2dc67afe0b32f424c528972b46084b98a08314ccf1a203e24c568cf29c166ab93e0a633cab47d0b0c514a14a5b82beb991b26226246d2b27c6297a29c1453141671e44b0de17c950610ea3e8c11365e88111213612ab088910a508a70c52ac2f4b707518a51453962679c63b539)
(br 96
(k 10 24 0x9586794e26a5b9650b71668e82727189d2dcbd0e3136418ad0b731c29c718958a759c569c205959c38cb71064fc7690e0aa8892665b8a512b1c65d4b08408a5314cf2364a87915a2e84cc5e81e4ad47c951da33c9f10b0bd47c958a71393142cd1111f222254c70a78a793e4dcaa9662168e96e30c708ed52c13a3b44648e95a0f617a3392a4f84cc7690b32647c3f85311c2b9570ce4193708c949272216ab8a28a5444ad1663b4a705ccb327c8e87b26e4ac5390e2222cc2b50b31c2cc4a96e21620c3f92b18e6284a81cc768a52d64ac9f1111da4d81b44487910a8885297142c7694e2164449ca363840ca554a72322947d2b4438e310b314156338b589c936418c313e678b759c4fd4925a46429ab191120c4445905951f246b1aae15ab89350ad5543145685694a9c856a561da2551b0ed12a2ac528c315f24c6729c236b2a3a16642c294e318a2164451f31c0ce628314a51492c647c9b16338c6190609538d55256474cf0a52725b85e85392b1c242c7695a2c22325993910a4a8a914526a3b45927d9102949c89b10221d491da234651121f47185398a08517a4f8e32364a82243e8bd4e4590539360ecb989516617a4f8c71c25688f85396638d1d0ad1da24c4a87f26a30c3b4b30bd55c3b4870b34e48891b1c6314338a890b23e4445993513f38c628ed29c2cc568c531c1025393927622c7191118e30c4f99e41b060b59065c4aa936254718ab1262cc438628e331c0cf20cc512a538b704297a2245389a91f2547693e0a2a165391f2ca3b45acc71c2568a8837893584a693547431447c8888f88aa2847d9533cd495105692a8e87d1da18a71a72ba9620156bf95524a2f92314a4751f01141e5650792951111258824cb142c7094e2663b95a2545e8a107f0a70428a295a5949a93e889372c427cab1c259830ca517a688959671864dc8590e0652164f93326e2164cd1d139254b717238c4d4c50bc98a0ab2c5391421254acb92aa4747189f33ccd)
(br 91
(k 9 20 0x5899e27c928ad0b12e42e25549c85787912a4544e856a365e82f54b4cc678e14dc4384e50b0de27c6799a3b88884294a09f49c11427ca28b612293a6610a1fd3705149993eb3a1658810aa4a164b48e8a6a669f824e5893111a859651274b54f13914a222568468ad139294888afa663c81164291118f4e53515a4dccd0428ad1423a8349110caa924b53922c22c59122589720515372c4ad145584928525712fe494ba94b05894b2e55553d1512d24e4dca5925384a715507f3345691d03391d15a22c2be1797f23a23a2f9351fc2b48e8d656b36c891d29619c4584449c91d6457f30612e1fc4fd4915a1f8e985f11165c9f4cd7304093e22c4695506b2b44e47f53cb10888a128a4d49984d12a234b1133334890a785ca7227446aa25386688e9510451714b4b78852929c93b13346cb11332753704485f0fe4dc4693f06918560c60d3911a2e2cfa9e13ec88b9a3a58885284a528a254b119f27ca79190a4962c189d1125680d25892227c1a48c81a54f5c45f4bd1394d44692a17a55d1d02f87f13a1e44490a1dcad5d413e554b113553c2c53902f53f5353752c474a917f13b13926aaba9e46c294a713f2725bc5657f4dccd0468ba2f4b942c554708a495a5fc9b887296495152cc2225883c8998912c57f0b121c25a48ae20a995f5d4c19332ce6844f889254ac8a10bd54421ca54e449ca9933159594514a547427ca909f384e3)
(k 10 24 0x19a474468a533c618e31da08d1414ac4a8b323a2944fab209a9155bc4acc530659459ab227c25462aea5e8859150ea4cc4989d1424dc528a721c29cc3013e4a87d2622947910e5e8a914229ce31da23a708719a20b35242169b8ed4e44e4a09122162ea9c88926e4cc5c8c51da33d73027d3b14e4dcb396142c67aaa19e3b59705d49ba16224999912cc618cf5c409f42c769668e84cca70cf314584aca2a27c59a5614e2ca49cb310623448cbd1da24c5289c98a719620ab0ab26c5399e3445986785594e628628d1166858598de216438588a796742c9f1c66684e45089d38c4697123a4d4768e115217a1da33c27c4384f99e25c9514a7188902454d4dc528ed3066285098609baaa4e49b2e4b103fa6e0b92c4aa8772bc4f91511518a4d8ed04a9722a24dc76a7227c8e99e18a3b4871a208309309d27c952f4768c512e3842c4a91a271ab202f49b1d44e4972e4558d109b3144f8e33347b46c20c708912aa27c9c91d1563348f8ed52c12e1624e88d2e41726389f19e2e4cf20c4887d2c4a58a115627c5794a21c4d831c719621625284189d23e4f8af2cc4ccc30679725490a16247c1e4a593319e13323e5c851420d1f27cb32c4850870e32c49b0719625097a16733c5591f09599e14a8f855966588871c6538ed1c2009f29c48a3e5944cd7309f21c2ac9992e5896630c850958c294e5144d9652c4b904ac4ac7528a5c90a19cb289f33ca88e333402490e534e323e1ac136a5972106b385c95e334bd12e29c145256669552e4cf186384768e288829c19abf94f504a68954e40ab97f334308b347d3947429d1b0a79060be06d19727ea298514a889373343f8952c28f847d5909da3e5fd1104907d0ac94a5091f0850e615c15d1f445490a52224182f8595112b24b5490fc37647d4916c9f0834dc4a96607b47c9588f93e4d80ec9f0ab0fe5bc1fc4293e2c6114294295330532969f99a5551f0c299a95881444b084fa361674454d29c24c8f849a7e6282f8ac8b18b9a7630629caca72888a4ac22222e9232ea8f85c8558b310629d1114a5ad7f29a15947c4f9334ac4e53729e639622bc28a888b908323e4992308da2a2de4542ad1f09b1ecb102f96235823e5592b0ae3c91b0d66282855524d5905890b23a12d3907f4549511f0598f234e55d1f5648595e04b98a1ec49ab23b82ac4aa3e42c8885643da3e534a78ab26e5889b31c4e44dc55c4dca4a3e1fd391391371e4c52bcb584990b254888b152c11f13654559296534998fe42c4981f4564a6a8a4747912a5881e41fd593468f820c7d14951447c4a99128aac96216652d0b4e452ca927cbd0af17f4ac8d8cd1a729a052a922054d0a54b45453f2c49289299a0fe24c688811520a521449a5a1dd1b16744423a339112bca713327cc31c23b4ad)))))
(br 147
(br 109
(k 0 0 0x0)
(br 118
(k 0 0 0x0)
(br 103
(k 9 22 0x2dc9fad6a1906544af8cd0ea51499a2227e4445e92b2d650cabab25c844450c58ad646c5b94f2e43144fd4f56492820ca52b2204a74e414e9c88308c89b22c3189c98e2f511256b885b84cd394441d52b15731425830d1118e2f4628a324a41a9a272a9858853823d4f2e48f9112569c855c9c91123e46c7518220c95aaa26c92a6a1512b6186959352e499899a3e4dd3b13e4741829c850d3308b1425ba3a23a4f8b890219a294a304f8a9916518a1a3a5e88e83048fa162dcca8c34e4b582dd0b2f4969574d423e608a117a30d2b04b89f53c5888f94e2861626197313e8e861a562169aa36027d394cd732ce4dc959572865ac8da761521a466a4a14e2049588b05393e13e5286309d20429c7d15522cc109d30c22cb90c313308509c27d455b41629988114630c830850f64acb92f429495889172474c1a4a023d492329994304d30d7112b29c5c84f86932a13ebc90b1869c83c8a117a8e82849f494cd444bf2460852dc958254a74744788ea2222c51851a4a085a7214262a9e274468589530a74ad3309da7a8e88db0e08f28d253043049d8bf11a314a9099a7222c5191d2f4e3)
(br 112
(k 7 16 0xcb4f49293327cac94e23a50c2be56ca5a3a46ca1824caf86596127d1d5ac58559119534c1a7a599612be5c4a192511d5345288eaaa63c5698329e9996e19612a17c0ee328998e227a4a85491e284568b92742542f8598de588998ad2fcb727e1623044e85ba86494894ec23a23a4e8a52dc928751064ace3)
(br 133
(k 10 24 0x344c105e9a28d82e4568c52ac0b33357118a38c27c5648fa7223e8e95a0ad4fc1bc672ae23e458a65882c4568874fc2b49f30c2b44f8c30ad2ae27cb153417255855a9a23a618e206685595a428870b5ae24989c8d258858a9a15a8f96508f9629a88fa3a1626184385123e2725591d294c129c3d8182538428930b947d7910e05f29d8715f09eb588f8de588ab13513510a2cc5291b3444a97a09e6194606093914d4f4c310e254484568952ac234a329c8f04f8b926a194468890a295a2f261cad3355911215a30e6688152c1e44f0754842e4b1056af26099518b4ccab09f2940ce558772cc4fcc329c438e317a888204568afa362b68885686f23a4983794a2b61568da3e2ce618568b923ca725c1e4306aca922d6514bd145292528a913b47414622c9a83a8a35ac515332f4ac8488a285e92d28ab58b922c3e96216247ca70a29625286f10e34428c3b85693e4fcc34e42544f88714f2940ea4f97a4746884297108510653d7f0ce4dcaf84f88314a09c5888759cc30bd14a254254b108aae23e8272b4162ba8a50de3da361461725687b10e27c8f02b44eafe69c8d85388b18728a56ad61454cc7b2c45fc1d42b43a916b58a32f428c5696b33406b2f57f0a7116588bf97213f68c3597365c19a4f844aeeb388f14661a221352e215a968bfa7629e8f8528b395a889622768e9825f8608ad13e2ac5e89baae2be1562c57913e1112ae564b109f294ad29c17a0ea52afe4dc558f615523a13e60860a72588298b30318b307e13712d732c44f95b11a2948b14e56ad61592b4b58850599569c9a213e618569111a24798e17a1dc4e4334234b917ca715a186111234528a6aaa25a07e4e5110cd2722ac1f14a56888a3a2cc4394e9f89bade05995553ca72de4746f0b894e1110534852b44589307ead8534ad53ca72c4508a698215a3b93b17a30c9f01e49d14e29a5283d11a14a53c4a95a5c8b3056af230d110752444f91d10e4782951d08b2144480a69d830db3182a4a9a5cc96852a360be1025388b44427d712c42aa2c4214a507aa6859133444b90b108746c9504a8a727e5e4a796216253c3a87922c22cb91869c84493314a14a2896b29e17429c4f87b12d222459621169d85c88f13e1dcc32b458414a9ca5a0a889d1e5710ea888999114eca799a2a62b4b583589a5dc328952f4bf0a738cb7)
(k 9 27 0x55846c14a23ca71774fcad12e61a460de0b12b4c327e08f2b54d0954e4b70c316e9d84693e0a34e40b29c96e2453504896e5e8a797e2769595505697e125594594c1162539730cb04b9865f89f0c3266458931a25e88d8549191822b45898656c5593a2a219a5682549b97e5e89309332cb705089e97a2c4b714323630e5094e24c9d8bf2f2276928d138d1d019a27251abe1e4930ad2c49f2862ac63a3e12e2dcad86f0c322c2cc5f92b31c4f81f8a28bc96e568cd0de31e09f0a496af23a8a6a4624c16127cad2a6b5854c60abe2dc9194d0b72fc8703353f2b4ab1790ad4e49591a15a4acc329c4941dcb74943a97e26c5986197220c958a909096e334409232b44689302b49d334970b72242dca50618812749f0a997e6082b4b911e234529231260b91532fcb752c9089f0bf08c8a219643822c791223a84394a07922c22d53067d6754c771865f96e6694e0b91165387713a27c5989b2ac1265b97a14e2f4c704495a4e4b992b0214559613345294e464b988903295a4d92b26a08729cb31064f85b9721962e627c3584f94e4ad5f14a6380be4f966378af829aa286f13a6957f4ec1661bca510a274b70cc952464b994347454c4386330c9a85285296e28a2949f08b30d391390a293e4287526a5e82f452aa69597e58a6618e2dc12c48883294494bf0b114e4e8a917a7186689d0a703ca664e41e49a83a8cd29c319964f86f09f16129cb317214e27c970bc94e5f86696714a4d45c89a9961965fa7613b4cd8314517f15f32c4d86f13b2cc4b8b914e99aee5892547d11))))))
(br 143
(br 118
(k 0 0 0x0)
(br 109
(k 8 20 0x1331723a43a56719a3b8b1504126568cd1629b828a4554129e9d8d12eeac84794e55c638558678b129c4f8c107b162274508d12bc63a4628217e3345c8a093713e58a7612316220448a822744a8cd29c638a226648c4e4468e9172a08c71744e431caf8b295546d4118285821433d25146276599452344889f17e33463815e3392a1824e8a718e588d20579252e45995913a2a89f1462ac5883f09b85529e469821d2304858c71662745f8af1a235a6a27253c48c9c8e929c99829c469722fc74a6a3447505948d95e6888b26609da3628c9ca6e59d4113755c9193511b33c608c72f455c344568cf18eac9890bf494bc82fd333a51d)
(br 133
(k 9 25 0x3346780c70d645a720fa8888312e5691b09c8952b2568c108b444bf2c43344a85fa3a116444be93f294ac8612ca748588971bc5845f9713142965892328a4fc9c9570de5944e42bc5c9d25dd3511b0fa4ba9e04b9d2568911520ce608b907931c2b4c51492fc9b82cc4b809642afe63863a925686098a3a4444b90c71060c25c8672fc3345f8c71f417e4b8931463a53709713e5784b8de58825cbf1394dc5780b91131c6089b8531669d8ab29430413d23535075554b919a11b1d23049d2fc27c9c94a3146399ea081668d94a07928a1e47514a244ad056aba8c99a225111421a44085280a51e51123a5583c8a50e92054112a568690a54d4274b3304578c713513e5f8a911a28216528a468752aa4d42784494a116668b32ac07e56828a568894448d146c39722364645698a15f126a097d0ab956ac89c84a95610a10a55a824d51b0aca364d4a28952aab8857cc509fb5a654ad23a2545248e94a608af83c95526a9c94627208908e134851725584288a27a328a54446b4468ac94a7484680fc2dab263c918a511b27c18eaa8558f211232a4fa7e09652a225686f05c9165185c9d20de628ea5886684aa72272608608ce1c44f45f88c8e2305110c12364f83c91e28c8e85945648888929e5894a4849a93d28227a5c8a793a28a11a9a95223ce9060a7212ea08a3314cf29c0679469c8fa2e222255ca29615542a51d0a31664dd390a4ace4dc9c95718e2982fd1116645852d393154109dafa46c56c1d4a913d2e45e45c8b246c2225c46129e22caaa9218e16231c7d049aae3b8531164dc31cbf12e9ca82568598c7304bd0c11560d23341565295a53833451879112214c10ea234530d618259823a4f99a3b84698a2e4578ab828d3927cbd0791663143b91d0a73045791e26a294ac88d11e9b89a93723a17a2e4a514e5f8608a531cd1)
(k 10 26 0x14a4957105689991a4589d59422d5926a282368a92e44091d0d10ce4f8688fe26a2ae2c46712a10a4184a842a3aa2a3a9993913a284b395113e5288eb4265428c8eb120a52146885713e2ac5681e5452ae5244f92d27a4989d5945944aa6a04290256a820b09a2274a50aa1b45887d112214a08d253829d1d0539024984fa6a174468ee6084f4b90a52c426d3525c19c4745844cd1d6043c9591a25049a94e2e44b99611d2b48f0b90a708e92a274528fa5895e0339124748a809a1a535344a70a72e44553b0b92c4a508e88e9025895929e5685293a09f2b466a825f84f893146266658bf06399650c50a4624619a48ccb26e2fc559a20d11dc5f89713918e658a326e9d97a15a29425ccd11a08b29cb90af8598fa4f8af06108b27c970b90b92949e80363c9962945f8e901362d88b1d2af87e568748658ca99a2459b1d49f11a538318de588568bf196224578815c41724ccb10572fc47b0611627c7b03a460abe1bc3f9830c65888f0569165c84695e498528498a527e2044695a1fc3a427cad2c454824c4f94e4945c996304478af48c1424f8af17217e45a7611603a9969d818ccb0bf2955f0bf25c04f94a16c5984f866cd84b306af94e1bc25c7b1262bc2b5230459724696214e6080498f218ca0831aceaf830a765893e25c4792517e668ce09e93a14e5696327c578b91dc0f24f4a714a2a43787f0428ce08d0428f25695557c9f94e5880b66683c8b92144e88129c6085524a29523066abe26c7492e03c95a5c89d1dc9d88f15e5582745593325cb38932ae0be266658bf13d09a856afe1ec7910a18c52a664b84d53355c4cc5f8ee4f850465a8a5d4528b948cbd0bf1960ad13e9d89322c1263c94b48c1e45307b24615a2944ad2322c57c20c2fc3d8cb22cad27c32c532c41d44289329c2aa2f89982d82d90a539621c4598a52ac9298e888274cd2922a42c4a50a55541dc5549c94e2942146730408528a4184d5049597a4942f4928a70ea1f4304a5142b88a08a70a71dc2e84e8f6276928c7119092a7e4cc85163304478b18f6418485252ba4cd710830f217a5f844962528a28b12ea27a1423a97a0a731ca50bd1642955d4e4141334bca725c4aa93324a112528ce09c8d25644293d13d4d5773365e456c52a8228258a565c8888888b120cae8a726e0a7444cd0830772540da5284a93e14a588a329c4d5373042a4304548d24ed25474445230cd26e25c9a8474970de27c3394a04b89b2953311a18425c4491610aa094f2c412527c3493a102508ee1522ce928a52bc246029889136b188888a99937272528a913e5887915e4d44794e0969392921f45789a574116998aea3a52826a9e13e9d8998c64fcb119a4d49508b06912b56c8d16233413525c8b14e4dca50515331a44687b22a53c444b1276494a0846a6a3682c54f1364a84292526a4441394515d2825948a93a0ea4a8ee5c8ab8348a54ccbc827c34aca274a715153c1dd3b12314a46810a474a529c2e93b2c44084ea820791724683394a085294a74d4c13a4162a195d314cf))))
(br 155
(br 118
(k 0 0 0x0)
(br 103
(k 9 28 0x186ac87b11e4f4518c12662dc4e42c519058a3a08b4b4518a4a329c88f2fc2dc1d42a4508b21022a4588f610a3f8669462dcbf13923c2c43343688d2e45194e8d88305ba3a5048d8b926a60a1613b11e9585083ea3a10a2c44089523a538bf46c4ad3536c0b920d2516e05baae549434744754d11d4d450427a54a3a5ad1b3842842352b14146c2e51b214928892922843e8bf91e15c348872561c42589d1022a4528cd0b128ca705ba4a2564d45194114a46ca71d42e4c105ca565645e8b12d6b182c51b4752308704494e4ac4b92d1492724b4ac91b23a18e9592a588298ee23c5184a824a438ea26622c498a7234a92dc0928ee22c478b12dc4987d2a42843488125a24c42889234958832744b44082665b9524951d2fc544b297308555c518a929217e9d84291e1625b8932942842845388f2949698612b246594548930c4899a9e918832e612e5d52b27646949534858528932ae2a295a6a12b29559123256a0852923276588a0a4209f8539b630c8d594ba95526a5644a85c46d2951b2e45545149504292a5888e8d2204a69350b394e5cc28d2b149142204bf294215411350a3254428a112b2948d30423c458112529865089d0a52ca608950b71dc2426190214625d41172669d21391395651b2ca50c6097124a0eaa093b1254d44b4ac90658cc5)
(k 10 28 0x4ac55453429d1d165274a504ead6a0a6610a2053d26a2f423a2d64ea3607746c29d530814aca0a6619aa89863148a8528b5ae214aa09651330afa922e4ad2aa2829c81ec7d53c554d12f44e4514b289c85d53924442ad65e85d16b2a42c4a511e304294e911b09114e52ad28e82829f9622cc3b8688772e65051d116ac8524a51412f44785e94616260853a9a9a8688a7a766349c88130231a46d491592d6b88285652768e858a6a2bd1908ea3629a9ca6215914e588d11332ca8d8c126a96852850ad60ee8c84588169c999310bba9abf88e87e2e29682924385708714d3f0a914e3b8af14a0ee14cad07625c2f43b84758f14a4283f10e418138770ad63caf96b19d1b0d10aea36528c523c5c40ee8d93b296504bd23a23a10a8da9a31e9a9461651674eca50ee504b98ad13f0ad1dd1d135524e930c63c63cbd17f16746ca54550b12b1621693045c8569332c51b12a0d20ad5bd3b2f43053505883a9552f43447b2ca2551b11b4c4478c126a27296a166d829ea68669162043349532c5388d0bf2a4608ad02d29f8b15549d2a6494304a728429c9347452949165292a092d23699935276186186186588cb12a16230c9d4f40e59d25c4a99a35348d0a727e0d66196218652a661254fc2748b186304498658952c457a3a9185048d0a689d97217c8d15e91819d1b2424b45793b16658819a254a0a468dab20c11629995928a46c2cccd4744ec57a6a6d814e26a47a464ccdb45436cbd02cd390b31552fc6d93f2851d0748bd4756528229a9889f94f166294a58b155c4749fa32246a4859a2a4b405f9770fea6a3a2541228ead64d4a791525a5e88e8bf1262b4b108a9232aa4fd4d2e453c534bf3042b48f11d3a48b08d08d9622945954111b4cc9a93111b48c2322f8db246ab8b8a2aa792d052a3259423d231494541fc2851923a24c752ae0fe96afe11a2c4870454b119f46d4909d28411b294754b4182b2a3a5f8564b10919491424cc60afe5948da9a4d414aa688d962aa8234a0a724389c99518224c2c4569655351d4fca713919a2945685357f14a4783f9493a42c49c9350a3294548e90ad2e422c6d8b9274bf1651d221c4e4246bf955296474ad1d2a692d4fcc315e8589689085bd6b46c96a7a15f475332fe7096e1b62c4a889294512a0d124c30cb11b610a36c6595a1625ba3a998a8a762ee9a84a8b10950c32b4a713315a6da4625652850d2326a4ec5f89316e32cbd0b1256344658bd26a8a8c504fcb8a5a21c5b9624cc98941030d774644388d2d624c5fcb726a16eaa93153491814e30d8115ea68a69a28e82f88716e27e5388f0b729468aae23a4e4db02949f94b4749c92325a569571825ea16384c7)))
(br 159
(k 10 29 0x2dc55cb492b47446cbd26a9980ea1fc7728646d6517a22c4296e204ca9351672953325626622c9299727d110bd25661852859cb2a2228247421c9da22ab827d334f4a78c30c32dd1b06190e2f44cc9da22959622665042362dd112565891216e16e54c4ccc304e8cd46c534c32be9ea22538b58c32767084f8b71824ace318a13e344ae98b09f1115dc4d4bd30c8e814a304830a52aaa48c52c44f862986083444bd07488f25a30c832923143041d2ae96225aa08d12945eace11b0b23047493a1ec628bd17c61cb392a438b393553c56414a5556714219a9c89517a909352621651bd1b15544459ca48bd62c96822d4f04291122d390b105359432a295213164ed1112a9989c9114b422c5c85ea5a3054113913b4b4669864c57f05049d30e2a45f18218627cad139294134bd1162551d2dc0c34449a8619023b8a507f0b930cb72c62b814a4455521c5689682d91d29a27cb71492b419a6189f05329428a221a72151b5fc4644e4428a22bd4f2be15f2b459c2c4ad2724d488a362924e48892d02f25ca2220458a5a484b5890a9a25a99afe29a5951d2dc7529c29ce342c7697e48c2565c8b11824e41b4e90e91725487b0bf20c494af1562922827493e2f4234e318a3b4284474474952923044188ea4a4e446c959390bd20d111da0c15fc4791d0a54e48da165f89988e92d17346cbf0b117e9585fc95a663788b09d504644b391b4942fcc312b2bce91252723b4c521c4ec2e48f26a11d17a3151b06693b21d55106c38066a3a8d90e222bf88361d330c126626c578889652b2304be94d12a2349aace74844460ace0b291ab39d2918608a11d224c3a4a913638c7081f4a92bc444bd15613b29e8d9720379724ace948c46cc51daab859d111673a46295b0e953d0b08897e26674866a362ac46c27ab7a562549a9721d2236a7a160af4ac5f97a2367188598a3b5771dc13a4589f102224558a915e2947689a858a3a4c44748593e4b4919631574ac4193902e4cd42ca181d51b4d49989f0cd474928b795b27a18629a5648c708ed444850aa93912b24666972294768871523844a88d98a47850456cb393912d4d4a69064cc98896a2246d0b05fa220bc4455f07a2222ca56096708ed0b948c152889231262951d02856b0ee5f91b23a0fc4792327cc129c29c4689524a2f44cc5245c91b2fc929430cd0a799a26a4e84594a254548468bf2c50b24a538ea12512514a5fa661ace9009a3344aa162f4989572865f9412764957f2365ccada3a12a474999c603484091a5054f1824798b2869196e67848ce90ad0a09d266c2fd7f1725652d2aa4e48c9210515434cd1d26a2469d95b056a46a88cf166588930c31752aa5155113d222ac95b08d08f4741fd1133c15f19ec2a222553314122433ca50528bd4449307495112a2f49e972344568cb48d2b123061a46196af8ab17e88935052a566794e24a6286092538c7084f95b23a2344987912a2b2474b1ad61ac2b4770f62ae13b1ecbf03d8872fc0fd1115630c378cf14c0f62f4bf1ac2b55b04397e3bafe1864782b55b2cc2448e9572dc71a163b4c7)
(k 9 22 0x60860a6a504909592763845b8ed4d4db494a68a51da2a4588bd0b9304304c50ce9184a8e1232454a69211da1d55503898a0c52c4a725a58c53525029d4348d352763043395516e5184d52b4cc182384ba9212b2958a312536c76906266454518a8a468587090b17a4f88c8628e32ae9d89d98214e28d2b13549476a720a94ac8a92d1353042a49513a5640a12dc8f136172958a72945242954d27a4ec4e89b25a5884693b50459c22c9a94329ca084fa8a4b4294b104a88d29c304a51524092b042b124b49b0504b9234544a29823b84698e01425c96eb289f28219c8f08d31c968c115726c58b3e9184ec9296e5dca189b25655c3b99a0a494e1fc47a6622a3b9412ae4e50b3a410b0b6538539c64f89694154c29aa4a7221631854d9731e27cbf8588e317a2e55525c2f438c53a7218cb708d2762fc2b274a825547707714e57ca98974ac2e52306916e284578952763a43b94d0282918b12724b48529cb91822f49585397e6d84a9c23b51b33d4f))))))
(br 133
(br 110
(k 9 21 0x969332a2534a2888a7a22c4b52722a17922c4c84548b1326395a1129a89508b2a409893e4554f14f2a4b712236c454d1091314608b923c0a693ea483f09a16e4287718aa78912621ac23c9895a8c91d0548a7aaa9a82dd3f1825685285095a11e3b9a20ad3545e449c774b44885189996e8e893a6248c9492f2f458430494a9a2a4668bd16225cdb4dc4b4bd2226a89913a2b4528a319a2a46291926236c4f8b91a24185d49911d4b4a48b99523c95a9b95d13236cb394926aa684fa5253c8a8a684295a8c8ac93d4c423a22cb728e518ab898a3a4640d65b88e8b121c3f9474dcc113314955c47843ace15750443a7a1bc51c1dd331fc23a98afe08f4f55b0910bd1dcab94753c2ac528ad4644cca78992dd1b09e90a266a48a4ab628e9a8a5141555112cc2c48e8988ad05495a264db11929423a599352dc1d53b5341d41ac1ad272b4bd0609664d4474bd2d65182525ea6e262b289f2762ba9e885131252a484b5354641a423c4390a232528bd344464c74bc2e66d9490bd292bf95b08a97aa786da3223a9a8474bd16736c9a8c54c436c5288e932548528418952f4d146c27a2f499aa62ce554a09474d41869e8bd28e294aaa9227a63a225f827ca093253ca391d0a8a6a1322e251c549454d438aba17e63a5e1325683588f0bf23a2543348e92f5444c57f12f26aba9822624285752f2b423d2734453cae85055515d51d351472626d8aa8db09551ca78de26a2fca39a28d88b04c94a2820cd544992964f8ad9552ce26aae8a0a365984f5512965057914124e52d490a51224a43c8b923a4f41f5492f5110c73551f)
(br 106
(br 116
(k 7 15 0x508af0c314e2f8c526247c3f902388a72922040ee6295a2844195e14f2a28a9492aa64a2e18a292618da2ba3144784795e2b4a906484694e264528a94d426a62a2e464a48ad2424a85488514a25c558a7126458459621922b4cd)
(br 98
(k 8 18 0x4bca6890a5a1529e9171692b28a9350894c44b454cb39172ba1172ac5393f2ba968578a2b0228a9694d12d565210a92525e8448fa3a935262aa890890a5a45c6849ea9e1334b4485690a731c53ad630c22cbd22e4cc9b82bc8f94e2949791712f2f5654a4548908792b214222c5ea524dd4f55422e968a52245652153cb14a422c890f22424388f0398da2c43e92a25a1265392e30c47cab95214e45ca112925a4d44a91f1625e8ad82354f48445d2d0fa57ae215914e908a927a2f44853107945d47244514a693d24e4548c8509562be2ca978bd25c5988ba3e18e45c7707d11945c25ca92bc5749088b23c2c40e64983595e9094e2ba2bc599330b5a424fc61898a2e8c85891214e224414b4ad04a453c998de4aa6a16655d530b309525d211860de2b69095e12112147c8a8de0d62424b9865485894f25e4848a95314b25e484af45cc9)
(k 10 24 0x13508108153c668734844585498218225a04aa2e4f49fa5a224be84caba534c70954643e88b9863355505349f82731c5891110250863a7a0de8c8cd041050b0a348cd2dd211d401b5292548c8ea4f4a7aaa09e8c31562bca11162945886d29eaaa423046693519c2c4186908ee0ee448909024f409e908af26a47c608a6a622c4a913115e2dc0d65ba424aa8e04b450a7e5256510245c27e4a9125b84a95216e588af09692a5244494d01bc954b488aaa2343e8b58934c42aa1f49e8e69089088958cc70410a12546685b95647c57854986a792203329613c254af27a096288288fe09622c3f29c2b8ab15d1120691fc3c8890de8b89b9324cc870a594e14e8da3e06f2241bcb11733268f84395e4b85883e8874f42642648b94e21d3109d2bc2bc2bc870af1bc3f92a15e15e53857a9e12e8f87f2841320f84c8de15c3353f0c623eb785e921262be88f08f0731bc6690e22e0d6438a90de2745e95e4dd5520c2a23786b09d2bc3f81bc669124841f88b85790e988a11150694848891712ca709914929e2bc8f83f26e4cc3b8a68af12c22e4483f1fd4709691722a4849b9330fe2ad475c4638284b282c8692544c84c95ea387304a8fe2848921c675fc2624b8ab15229404b4a48506f47c1fd2d2544b43e8832c44c86109686693d53c45c1bccd47c53d330c24b87d14a264254a484aa661f445cb127a6388f224c92cc0b12ba9692f13125e4c98e1924bc58c5547715e29298aea4a87f524979792a2c18994b416e4bd2d59c0d61dd4906b2354b0a5a5a2ceb8825d1f262aa957142668309491325887945c5545651f2a44c54d0b593123e266a494531c31c9f95254d270aaa9233445cb129a54c9fa360a70ea5349788b03f30c9998e54c4c51b4f452c9e81f84d13229cc708b2dc224c304ccc716e5089311f29cb119a15916eb88b3a9a2c4558994bc4cc9509ba960594fc5086b13f2c4b383fa6e52c3351f12e38257a5a19a9883f83fa5a998aa8a69424b441a5e8b85346b12a15430c8b8ba16e2048b85d514a946422e2c4b28921744a96d27a164296d09794c43c97a14725e45827a29297916639531494fd330449565381ad2f30c49c23d2f23e548998a91865ea2213d2326385643a94d57426663aa60e2978d615e30c53a922645247901e4c3524639522d6116888b314e588524791421749692f26217c58a2e08b1861f53d15f2c44f5311325ea2a1863320752a4a70c329e4cd5913d2222c43c88f94b28a51c979655655b5542e25f57f2ca5d4ae91525a514ac83cb6a1264c8498a91324f4a702aacad1af262422ebf8990a7afe30d590951593345b94e9885fd3d2aa0a94f55b155254c909115213224cd494a49c648cd17951432430d7919a9e84aa5a624296c497d192594324c70b298b220b729c31c5e91625e4fc939864cc5fd1713d1735354f0bf97d2044f4c96442ba358b10fa1863c82c94e4cd110a28f20a28b95926228a51c528792b24089e95d2442dc6394e325655242b29685593322ebf8bcae222e292978a7ad618e54c52467565551334545ac5791f4f445c1e4c71172045997104b12630c9959453c3352f27a5241e53f53519484ad)))
(br 113
(k 8 22 0x1270bd13725e49ca088f0de3452924624625e9c8adaae88851a4229c5ba7a8b92716e1343699d3025cc3e88f1322343245e8994bc8d93b4c40a34bc9c91b1824f5370b727298845ca116e304ba8715744f4d128296819e9ca7a46c2dc22e9b89496e46c9e8d128296845ca331422d112f5491310b74f48d9212224e8968b713246ca50b70418428832f4a788b992aa8b3ac61125ba5e17a3449f0508b92f4438c916e888aa8b72c24444fa928a8295472c64c4314c913e4b49ca6a11527a4b4458639a29789f22e4dd19)
(br 116
(k 8 21 0x2ac4988d2624dc1dc2345292929c6882148d2ea6353f14a59c5188b152aea2e25245c6d47c17d2f11f49c4385792727e4bc6891e0a714a3e86d07d2bc2bc20447afa294a92da5349482991a6782768c95253433c5287546c9497e9a85788514e49c13f22e50868a765289302fc9d2a44996e22e58a6e08345c5492715e4fc4d4bf13f17e68a3e8e82dca9284588a50fe22c4aa3a9ba7e2be5385fd1724e5451f11f2b66894f117464889212925681262fc569273146492f14227cd113a13e9f856a429e8a489382bc938ad2a54953caf95528e4bc2caa79293020c54a49aa924cd17053a9e8c93d11119e45c979194844855b45409ba525341d51d344a38b39374fc4fd2109f444bf04d5294dd4f24e1160a54843e89084f932568c9156304628b95144a89f9a219e1372fca503b97e4f8ab4d42b46885fa4233c9b8b94f51f07713e53c9396e0ab05f27d1f45ccd)
(br 138
(k 6 15 0x18e01664dca345cc1a6223a5f893a7a6894719e8d85c5372dc2bc5b9bb2b63145c8834ec51cd127a2325792d0ad31c1749a97a5f8648639172b4a388c8c928e62a6e97911)
(br 140
(k 9 22 0x4e813b13abf8af26e58814e529629ca7e5f97319e15d4451f063a9a8b804094a5f9629f95722e1714dc4bcbc98e25e2952128a5885c98628a9b97e05ca9a9f9b62bcab8978c745c45c639a227e27c4795715e31cb32b40bf564b123a8fa5a15722e2951d0284569452228ea7e1628f8cf25e53cbf11d22247d3d08fa3a3449d0d12e4c109f97e2cc47c0751325889b8c616252a5a304bf11d36c5595a4a415a638c117e4a4d12542c48885b91f26e45c9d05f94a4aa6a23e344639370a34e4598a6a8a46c3d86785789c91714a2245499e4dca310a1a429c5280914b44d4bc8d85b1521dccf0751a48f0478a32fc9b84599e45cc34d44d44e430c12231c5dcaf23d3914f58d3508f4f52f11b2148111b052a5e678539569485388b88fa6a678bf2b24a4c10ab1a231c5995a10e2fc2cc28c47c9b92d33d170f61464288715e25c5f89a98e9c81064594631ca68bf4bc14e8b8af55447c33d3915e4885981f51f2ae30c438cf25e4dd3546c0a74dc9f8ab27655cc716614f5651f14525e53d172b4b13141460a54dc3449a91d0b128d392ce8b94e20c438538cf25c8d851966059a2e19e2c4a74d42eeba95a13d29c9d8970d14d51b47c1354e45681d44ca3a8f8cf1352e4a712a36c599821570428a1304474ad2da2551734429cb310633c26a8f94f29a2951b27c33c4848313e979110770cf0539b61dc4a8992fe4a45287f26a9b89f4b429c932764449796e03ba5a2763496e13e30c8514a4dc25a9c9a2186a785b91b09ca6a9699e09f29a2c659c20cc34d41353f26e9689a90a4a421cd14bc04fa724ca6a4a48e93f1828f89f89fa3a5988d84c9a24842552909f19e4dca516650859c2157f0b31dc459450b314e134388b90d65ba7e47d112fccd)
(br 143
(br 98
(k 9 23 0x9c98e17e518d399325e17a15a4186d1521dc2c4b309d8a66794631d1705898e2f4498a51921926785e8e214a4b8568f6458678369921dc6f1470bf22c15a4853912651d170ad121041a5e2cca328e1dd172ca1161068b99e6485694f30a204a4851ca34bc91aea17a4dc5ca82988568b896253817e5197a12f11a5194112a52c9f99229c851890a30ad0bd15a6486f20ca38bf484638ae96514a564a7a7214a5389790a50561139090a5e6791e18e12e1590ee2994902992e60c37877296418b30418de57a2e518468750ee24ca705ea5e31c9f90a948ae94918e5b43568b8de4fd570bd18e29c1f4458d114e14f5c4ad4842f4a79272e64ec6493719ea084e4688bd46c6494118e1bc45a5255c1926885f9292f52f4f44a41a29ea7251c5698228e3b25e8578c705fb1eae9893265a57725e61c25e8b855b0eb19465cc0bd20d172822e4ad8d118e2fd6717729e9d8978b31612fc53a8e90867a4e4fc24223d2f0a65cc7b09c8fa146324d11395044ecb391e0af32453a628d89784691b32485067aaa066aaaa78bf2e6614334d10aea2e5ea7294829e678af26e5249e94631c4786893d29d5716d106524989829a808b2b5592c4b28b0a6a04f5592b4b12ca11e33d3515908f4d4b34e42c451851a5e55c8da5212a484c912f0244a32e29c8c91f46383e8bf0b2324ad2f42b4162304b895b2b2b68b326a52c4785e9469c85e85e9468d85899a11697829cad19231c4bc714854108b14a2045987b17728e16627251c3489d1dcbd1714dc508a395626e51d2f2bc5383998231cd10978a485f272195610a522420cc11a2518931552b4598ab8162c298214ab0a723444e4554b12b4a70a31923b81069c8215932ccb288928c4a84199e2ac5895e08d0568be285391722ccb125e254c745d2d)
(k 10 20 0x4694e27c1724fc4587f1424c97d19e9c97a29c6489d19a272272aba8215a60a5a19e9a8504132132ac9494bc9c91b17527ea09629684ca622429482e4991554c4948814d433497858a364d4a50b136c88848425e5ca6a4a4a3054a221162221370fd3525e519724c44e4ad5041724c49493f1351355547d07d49c668a509094a969375051b055497a8224251a7a25e96af231e5f41f44a945152a396114a0592aa5052d2b41395153d152554948a50a9285110a92229a84b89e84f5315544f5111472ce968fa53c94a36ae85753503113ebc8bc9ad1421b6569310339b6af89899a09aaba9689a9b6aaa7226a32626a969275551b29e1292842a29a89f4c4588bca5a2b5450c5a6a889325e97e01fc5884dd792b5392f49889c82b5392f49e8cd4fc4fcc11b62629a97e139146304bf29c8b9574741162443a81d51b2745087b1350d62144a49889c91b1474853528caf12f1354e4cd22e14611b4a5351394c42456509526ab089a92957446d5725e4f8a392f09f4e4484b195113a4bc58d3126e5f9325e88f0bd0a705f2f52928e36c478c717e60864c8d8992f45388f1825246494a07d26215e4c45dd3d14224d1b05197e9784bcbf26428d1709095725e9e89ea624f85184d51b0e25f899334bd0bd099484a511eaa8325312b409791b2942949f13918e23c2949f0630d68d8db21424c18c4e91e4a9925686694e19a2443099a23c908b3294948a319231c978af26a55815a5295627cc117e0bd8db51c249511b6a393764ca3049b2658c1fd7719c2cc3b8491352424a5772a28d82363b9bf5dd610be07f46c5988b019c7f4e42949128c2449d2fc0668ee2cd472ce5186493a1ec4c89c8b32b49f0b313e03e9263b84f58b1ac370ad17c29aae12a52c2649f45c2be8b95b0ce14c5c55715622cb3822d475dc2f82f93e97825493304bd4b414e2b66387b0a618e3b8a311e22e648b314b194ad15e09a94e1fccd0fa584468a311e60815a31cab13e0d651a72528bf1b61564e80be5182523b9264a829413535123254a327a57845c6b06b28c5989f19a4c83f9272e20224a97e13e3a8c14e4bd474d1))
(k 8 24 0x4e4989212344e48d9624b44e93528e046c9c99a099099534cd1393149493549d3115e618c712d18a304ab3445291d29c04283f97a8b88f15e6895b29e3353127e3142b4c72222dcb325e13f47429d29112254cd2921dc548a129e2e4b71321661329c97a23c2dc4798219a53c9695a07729c5e89513203ba3a284548b112a538ad1662f44c88f2dd1b05b97a4d4af08e88f2b49a98e0534cd4c48e93530c628a50791921465e95e2624389a98223c324c734497a6e2c208da826890a2c42f5290ca10a08d92f16549ccd345310b71554d13329e2dc75098a36304ac8b125422c548b92b42524e4a384c9a25e8a30b74dc132b298129246c9ba5e3053528a1721472b49c85095128e4cca08c30953449a92946cbd1823341394c4d11822b52725e9684e9370ad17a8d96111e2626884b4db15a6089ba7217a668cf24e8e8a51390692528d98a444bf))))))))
(br 136
(br 118
(k 0 0 0x0)
(br 110
(k 9 21 0x588cd2c22dc2762a24ea3e2ba8a8b108913a4a45893928e9994b2fd3504a4b19551562bc6193a245351622b450a7a23e8c88caa617e2c49b11f08faa2a393d2e64b4a582bd291822c42c5194fc4f51513f54c4f48c94916e4953b12549ccb066a3e384528b709f54c23e5284c91f2fc949155248c9591250de9e8366a4a765193e0f207951c4894a4f432c811353844689920c17e1591e53d27ca191954c27c2dc4f919204708992b49d10e13a22a5b8d607912e5f97327a49c0bf55d1f4cc17e8f89716e21c94a8626aa489aaa609747c47d3326a54c439291328a85694a26a8c9620c89832864ea6656409f495792924e53d1254644944949e93e4e5294fcb30a489a91f1fc4ca2a13925e3f93d07f27299aba08b1c24bc61a7aa988fa5223e1464bc438791f4a988b02f05d27c459530ee26c47c6b4cc26a9793212e6192613326d3f04fa6647c1394f4b92920a44f5290b2ae84f8af17e21c7d155264619625e89a94b133162a489f2aa24c9485648b0ad0ea24c2c49f1562663f97a08912622c3e9621dc559828f85890e2ba26a999291626689b02c53947c439612aa2148a9662529284ed1f13e2b44da328b84889284fc894f52916615e264558a517232c2b422eaaa964bc4c8d512f2e46082e956448ae8790aca66979752ce1324cc1ad5d06b45cc7a963fa3e25e1129e90e09794a8f89b1163044b88713223e504af1725f828459d590a11a48e8b94bc5984f48917255430d2f1a551c8e8b31ac4f48704f8991d4bf454c7)
(br 106
(k 9 18 0x13d2f4528c10912dc3f91f11e0b10ee1ac61a2e22e27e224c313d12223cb72b22bc4f4b12a425247d250b14accd05b873284284cd0770c52113d0a504d485250ab2841acc331ca7021cc145c908af17a3e8c902252512e4389294e47c27e27e278b20bc1e8af06f162285170969581ad251122c41f45788911e4389f8b14f48308fa4a0fa45c16444a4a439920fa1620fa0fa9e84b962449920fe509561622349293f1525b9660b31628b85498e23c4d841827e419332c51729d1903c8a382bd1527e59822d4714e589422248705ea7a2a40914bc575552f44bd2b05e87e1623fa8e162538a928493025e499526388b0a72cd250a909697a2a49114712248459a4a1526496e1062dd1932c2ac29c3c9662865396e14e22c5e9869e9190b317a96853a561128b8548bd0d64992725e145504b692b1554b414e908a096e4bc95a7a1f48b9620ab15525a8b92b2c42c4b304ea5654854a8ea8845d2d24a48404496e244a95245888ca2e2f52f08311725e324308fe6385991e11245ca706694e136478c711912f4f46492b28e58a7e998ad94715f1f42aca70c64cc2ad2f24a5dc31c7b20cc718cc28ab2322342c55524a26c4e8494c71fc3b852cc71562a41652129c4cc7b14128a29c9592f2bd1747c1171fc6b0b78fe4ac7914722e1e493abe0f24b4b893d2b62f4ac9430934acaf0638a71174949e88f52c5595947c1fc5b8638bd0af45c610b72b2458578fa15249ace152294ac85e87918645c3e8a552445cc948412e8f8b727a266484538fe0be184c92c431c5492b0c708b5e43e92149459c3ea2e3252f454ad)
(br 102
(k 8 22 0x2b47729c4da4a46440a2e4f45f8214409425f93527a28ccf1261c253892a2e2b4648b14ac11d27a678934ac92892a4210224cad15632458a3e10e2dc2b51f2322ac589272cc28a4c8574cf4643787b2464945584accf04fcb151497a3e8b8b719208fa2e5893d2ccb9051c2825c94533c5097e17e8ea3e49c5991716e5e89388da7e4f42152913f28426423e2562c82ca7e4c84109d1351f4910755141844c9828c89594910a204a108324a3292133c4ccad05092533ca513f24e5b83e97a4f891943053858829d3d252574650a488a56a8a1544f4750b14748c93e14e9a88f47c284bf1c20ada329792716251c5c96e13327c9a93d25e4847092b25247d2532c1869389a85c89b2b626a5f92b0c329422d3f33c2fcb708b16e93a420991162924d451a824951f18623e9482821064ca3e17c4381429face9289713d46cbf08726c9199e24c2b5271562dc9f05ca4a26c94a2e748e3)
(k 10 27 0xa9142658264aa99e2ccb904851f2a45b890a4e0992566797254ce903ba5647d170bf38c3a427ccb0b760424a71823c9f32c47d170b126c6927a19613e8f871a2eb6847c8b0b715e8b97225e549923842aa17e5540cb1d4bf10a959651664d44ace346412f0fa8c97e2851f2c417e0cf1554ac9e8ab1d4428c316e2c8b32ca0678a72fd1f4d432cb289a8c88c942135464e33043885051f05f93e2aa54a7e7482fc2ca71a4e48cc10bf2569f9470bf47c3a49f0e932c59a4a19e24e47c7d16e64a3a0b127c2865888305f97949d1938c3051f12b3a43882c4618e92fca90bf2cc64849cb904accf2e41652743da7e224bf4cc4b89b24649c579d24a4a90678c115e24c5595229d1f0a39728b854c95a4e2dc4589715e29c8b9c623e38c6191927c1231d4b925633c8f98e0b931c5489f25247c6799217e5985f8499522dc11e2845793e1362fd2115d1725499e17e53810e53a2e599c29285c85381a5210b930c5b99e2bc5f9470b90588cf25cbf10e2dca90a927ce918e4bc598e312b1c614e8fa2e05c8e345c971270ba678a913e22e638b30b9224c91c28a94a0c728e29ce90e945c9392f027cb8a8a11e25d3b2ae29c9e84fa7e2cc29cbf28e709231568f817e9f9d24bc3851f24e45d3307084fa3e04ec4ca421324b93e4fd1f3241725ba4e1471126496631d251624ac2c49e8c71262dc9787093f17e5aca993b24e4ac638b74955532c31c97892a7e0c7204ae96212b2e5171254f48fa320959625f8c712651c0a72c49f84ea5e5fa3e48432432406d264ae9624e492a3e4645493e3845b88f96625e9084cc2aa4c9330ca5051f0991d417d2b2c41169594e494c732c106638bf14e28a8f9d28e82425f8af15211a2649589748c598a747c4ac28e4bcb1095916484484990a3a565549984598e16925e564a092b31c9993229ca48a493d1d4b147ccb0a48991922bcb595332cb327c2766492614e528c31562dc8b899827cac89715531c5ca562924d863a464845fd2d45c478b706193e23d2727a07f13320ca298e2a45ba8612129c5451715e8f95b1330a947ca48a516e27c27ca71865f9d20bf2dc4f89d92f16624c91a3e92a2a5684e823a0a151cb798e2e5550b94f49a82842baaa98131c990bf2e42c47d4542e5411154a431d27027cad1729393f4cd2b13a2dccb19e45c033cbc8faae97e17e998bc90a292554baa820852c4b68ab28a24cad26a9e84f457422d45177264bc811d351321ed4133c5541bd35276242a2a5e5f9172e415a142aa89d1065f97b0aeaaab8899a7a17e6389d93d4fc9aa3a0a113d15528e3da92146294508971361ac1f4b113212e6792b2e44f44ccb92920fa399060bba5e33cb924e3795b0a103b5245245490656c4c8569622749f2fc8ba2a05895a4f86f1722bc8b966027c9732e97895a468a93f15d13b4741545e45e55d4543288a8ea2849f0de0a922a4e494aba49aaa17eb682c454aaa48c3283881fc50932aa8a9454358568ea11d1624c9266384189d89995a51c9f14131d4907b1262fc2c46712b17e3f86f12e5c85f84ea5e24d3503c8c91729d923024cb90ea26c8b0a293e999411232b4c713b246bb83c8b91ec504296a087f1262e44728a2525eca094b27e0aa9625c98e1421f49f07d32430abaa382ba5049f1f4458de08a92128a4e4bca8e1972aaa3aba0f29992927c3d84f98e1265c8ae0fe2aa1fc246a497915a504791550f23a822d332ba5092927c2aa5098e2745c92e9e9968f89e8378b70b74f4418cf2b65245787d2aa978bf04c99e5052b050a66505270b92924b51738cbd)))))
(br 138
(br 94
(k 10 30 0x6792b1c624615a29e57476a8e55428d2d0c70b35ac688ed49c4dc938e20ad4dd1d14f2dc15a4da466e8cf0b738c3746892717e25c344ad1414745754f1da8f82921d4358b110a345650e24d4dd1da3243d8db1471b63b45b862174678e14cc33c3451f4ad4307d12729e29e4191d0ee48c374b717e23e3b4ad12338c648a7a56345432648b82764fa2e2bcad87694f1171466892a50c938264165171a29594231c264919720af1744198a0e618e1da679422465c88b98a15e6888b9929b8a79431ec1869b80928e9672769b9326e84f91d14a045d2b2649f095a46579a23244dcdd1631ec4ac519721a74acc52aa388a7a7a1461323b49f28e9886884c92e31c28cbf47c12a9593709f28c6e82652b2e41069598a1a23754327a1da8f9310a32fc850419a254c3586893623e26c9917e27a618ed2b419138c3a89547445cc913e13e3253d15a4c4b74bc0aea4608b5acad4f4a18832aa51c53d2f26a2649491d37413253c3598e51c9d8a19a23145f89d1923b53107d045ad658468a8e2647084c95a4bc418262bc9ba2a41fcd12528e88ea463b46489718e9b93301426386b4752f19258caa93b17e718518a3a8631c498ad14727c4bd1d09f48c648ed12e5851f0e11a24bc768c949c4dd2b09b9c6a699607713327aa38ed0ae8ed5552f1863f84ca3a0fe8b92726e0831b6aa94723a4dc9e8e321c2b8ed12630c830ea4743392713b2ce53c8525e1668f98f05e274a69370f632c8b92e10a2b68e83748525253c769175543754725e1ba4c8b39c61ecaf0af32426e1375551d38c474dd2dc14f38caf12e36d2b11f0b91fc578990fa30c4c54f24e50447d370dd48c979171da4acad0b11651725649b9b64bc3d86e9271bc51c7d1a25043751d13130c9a8aa9c64ac948e12fc256718a7a5e51c658b717e49c5694927a4c48f93e14f22e51d2b0958c938cc594313b1dc4d86498a5245f8b12ea9b93d26247ccf46c4c42f24cca6a4256828e50906164a9824ca90b20d64c95a9785648325e0ce9b9270ac96b51cb0a5a26652c9784dc971365a4b12b4286a7a7a6e89e8a99ba0c222c588a90a90f26053d0fa5680f250a8e26c548ad10ea48b35c41e43488b8c712e5698a12f51c30c9e85ba6245ca495aa08e10b318a3753505092f614bc850a6210e20c908751c5291290be1862b44c4ae9969788b95e0cb3149888329226d354acd5)
(br 118
(k 0 0 0x0)
(br 110
(k 8 23 0x35422e51cb11024a4468990bf1969a8b91c230c832a61d4037252a39331c29a92f1562dc8b92a0b297ea39a20bf30c8b9491c256458aaa23632c709552cc2aca38e11aa638948e126a12932c4e8a14bc1312fc4a53123e658a13444d8c74bc448174c71fc0fe97ac24c8ab1861325980892753532ca4946098932659171665b8509490ea12f07f4c4992ca1e49e9a245c70a4a2324bcb59624f8464b118e166ac8ab057102a48c30b125412f23e3f875264408c32922c49f15245c09e25e3581ad714f4c70f216e8b8b135423e27ca29326895a09bad6a98d1068a6e9782ea598c32f21d5993124f46892915631d430cb0a112697a620d113297a3e1814f51b22e8e82bc9910e59c2c4bf0589665188f2b20995045895a28e50d1d0b34d4db)
(k 10 31 0x8f853a46588264e90e92d65ca6a16246d1d36c091a3e13547ca717e57c2b897264b916232c618b7274508214748ee14c3591b1062544d93a2cc3385899e8f8971c628e638b71966486d814336ca696e28cb948c36c9a87193a8d8a08639928f85f82dd232548f96232d3711b11b09516e5c99ea78678c909d2365b86495231d2f0cb05793a3245052513e46d1f06491b47c658579522cd3709926a5f88d98631cd10bf13e2bc51d2b28246c4dd1d2760b69412bc2bc9926622cc914123c68809319c9f28e5dc478751d250cc94ec504b923a2c448ca70e9133474bf17112319257c2694111d23d4331d1f08ea365b95a13524a8f89d14729a7489f16630c2e451c9b8264af1dc8e88b12a33d1f12515c3a49d10e25cc911b04aa6e2c49d92d48cb70b738c1728d93d246a784dcb916e2ac54a5e32c6391a26e31c5f8998bf0af53c65a566284a8c50448525432545184a8b91532dd251253145944953b2a4e31532cc639922fc2651923e32c7486d9a227c588ad49c708106aa82dc9792a5342dc4e8ba90a9299215925e5c89f4ac2565c95238427c929a210a1925488718e2cc3d8ab314e326247c748ad45c2e48b8c72e209317e5188f3144bc8bac61664f88da3a26e13e9287b24e50c4782e4c74bcc91c22c4618cf16e2b47491f2944cc2bc4991f2ca19224a628cb0409592bc6595a14f2051f05495a368a69715952f05694232c4197329245a422423b8b992d19220c324ad2b65695e4b48f8cb4bc3a44b0b215a338548ea15a418c95c42d24946593118a97ad60a995d604969d22ba418cb5f453d4931209696e32caeae224a558b88ea20c4b4e914e5256508d1252b4ae94927a90890897a624f43a52d292af8174a1041a5e2dc1d4c32b4648a50a59d24789b1962a662ab216e2ac15a578ac82a95a134468930fa5089995229224e4bca115e24cb13a43a49299232d4d31c06f32c25c8b4bc4bd5f12f31c9989789318a61825ccb2be52463aa629d2b0c30c34843a4204c51962ac4c453caf12547ca90af1fc2a44590e15a5ba5e1dd4716611a2b215e65a563a4588958da14e2c474a921d230a62a420cb4ac4ac65a922cc6493a1069684bc6d2425742b2a4a5a25e6498e94815b30c8f8ab2b44d883196978a928e52422c6581529295e47c2b4cb3149e87d29290a820b33144c86294e18e1964b48f98a4bc4bcc31669585992f20c2cc11a598a513637861132314908c3061ada4f41bccb2a4c923208529c3e86391a1a431e6389326408d2a4a72040fa4c88723e448548a722c4d862a5623e5245394a1529085b4999491066399274a6a384112598568790b732429c9b0c758451c9594215a063274af18e24a5383f90e15a44966a58b08c92c42b416e12e5895a2aca113630c52c3b99216eb38458f221c1623f829489324b1853c7f2b49582c48914b21c6f0c91628f966a4844a620fe494988750c720c10e1426194e5789b0928a7292166a395e292bf95f2b40665387f18e2c51f059a6264a4212d31c57857a3e9782bca498e2960c74b44d52953ca384c8de47c4b44687d2bca705098e0fe5795a2944e8a696b2c44d82744195e21c2b4c714a649d22562b40a74d45b53125e52ce92f22a42a47495a2da9595e0b12a229ec0931102748a51892b43a5792569685cc4c4c88ee4dc604810468ad6444c45d26e52d6d0774b4af14b25a5d4589212ccc91210e9274588a515228429c9b0811524b852cc92cc448c747cc545cd5))))
(br 139
(br 118
(k 0 0 0x0)
(br 113
(k 8 20 0x2e44b4439922ac598971821832cc978ab1822e4a30912dc5383289ba5e46c33d2b272236aa8b2aaa1644687d1622cd370a52324a92b2762326798225e928e126214a31c59859946688166518b7494c94741c45844e49528409c965285372425d442ac25b81c51b16e2549f139262b6848424d2f16251c4f89b9465085144292f4dc9510e2ea4c49796eaa8519312726884a84f9390b3a36514589752f29593728c4dd2107b13128c870555392542e5311425b82dc2e48d8a15553713e3452f0a116e29405f28c9511626c428b315629555162344254873052d07505152f2729b8c1474418710c15242847d1212e4c72f44c453c2ac648fe9295f27e4bc464c105ad372ae54c9d85ea5630455a720c14ad2913725e1b4a6a42312575190c108d13a1266094614697a4a27e25e938bd13f55c999290bd2ce564978a11629c85598246c8533cc5)
(br 110
(k 8 23 0x26aa786aaaaa3941041912b28b92b25844f82dcd55241335fcd52b249c5c9655e48ca5a5bc4d8298b71825544e44b93646d1d2c49892503ba722aa4dc8c89b29220cb1171274988b1a9a4948da520d52449486187751c5988331411d2dc3352d03b96e0652dc994a44757f0b7584baa6e464ab92523612926cab96259c6288324c07704e92a0b93e0fc930a608927c4e8f62ac2b4b10b12cc5042254518a1fd250358a12f44187514a22c498971722ac638999660a5a3a24c951662aa25a5c94523a5884a9120b1474aa9591e41331fc8e899255312b407f1ac2f88e8ee464ad0992e427cb33342824f8a117a11613e339621bc24c24c7f1dc1dcab08931c1fc53166608558a08e12b459a4a9c8639193551f)
(k 10 28 0x1920f212629c55c97a3a2dc9530426d450a54d43052d1621160930fa4c9490d20e22744287d29219c328de1d45283491617747d190b98ee2541c4a491925a52c46557131194cf2dc1f4305572324fcc329c47cb1334022c67495471865aca719247c0ae8950de3392d51c3a96b29cc113a0ce5192f2362c452912146304bd0a717a2545b91d1192c22528d8cd2745282dccf494a10968890b71791422254900ea9696ea49691564a82852130c284af51c0ce92aa21221630ab334770b721c5481fcb715e4a92b51c41a6206084392d4fd251253354726a484af94f15e5254b00b2a4aaa584b29511321492dca14b4b11330b124241a3253828416e908cd095224484a11c2aa9250cd3349684aa421b4558a95543584fcb74c4554c7186494910950da186668ce20c9594e08b25a5391918e1954b49515e2f429c9b2c4978c94a40950cd306494a5a8e25a254b1304908668ae538a11062442aa5382aca724429d2b31c5e8c915e8f9aa25a2f4668b59571624744945893e25c2545894f2dd4713a2bc14b3264f97f0f655d250c914a5652f0ba1ac52d21093155254cd12f14a4b824cb197d14a52d2525e968a38cd14e55cb1093242578bd47c16231d330bf8d627ea38588bf94e9988d063962264a14b425a2253316c5247717a2bc4845380d646846a426392f15c4cc950ee18e3184b8f6119294968c92c4242648a72bc29c5599a15e5ea3e6a95a0ad334a58328a79aa0c29985957f254af85f13e58803799a538af524d51622aa4dc4a9792923249995aa3820c3f8c913a2bc5085891219266858828e588ab142a78ce55406f0ee294cd224c915ea49aa9480de20c6485e95a588af03f8a119ca735444a422aa8e84e41529085392a334d513aa389fa662f44886699227c13a53a3a2b531013ab797f1bcaf8a135456858a5a4743f89686aa52284a785f15e4744f93329d2b0e1020c6f1322344fc872566a8968d52dc8e89f156538ad19292825cad025d2b2aa3186691226a5885898e1623f84c89291225c3b84695e568668b129c2c42c5212961dd4735429d1d0a584a84b5752969586b0834846694e24a1322592e6a91d1bc296569560589355449987f24209499a2b4a792e484163334908de4aa5a19a92892a961dc579aa474c906723a4f815c379aa5e8a347c3342dc10a3f86f2c43385684092e1bc2b4af26a8f81bc6b10e2c4a71912ea949aa49447c66a3a8c966025abf94e55c3f92f0a525d1f28e56822c6b33c5985792a2742b48d8b72f4b912d167296b892f1222c45c4a902e88fa8e4ac54912a884acb3a4a15297a821124bc2a4954c42aa548674d414d515470bd2452109287512217aaa92b171535791252a49a8f206f63c26a47d211952aa58a8e11259430a0c32bdab53ccaa422c453490aa629e469222d627e2aa2352d24499a5e03792a4dcbd2ba53463d2f4ad2909b8af0e257499af247ca689092f0ba28e5485794a9292d14e4c4ad0a90770928ab31c3b9420d62043f95e47cad05495a5381bd2d2551904e91f14a1fc9515a11f12153c4d27e1a4b30ab16c2cc5890a2a42cc548ee2da4dc2052d24228e166a589d1222a252c9087d25a4392f494096ac6a3a4224a1746a52152c948ee5782f94b16723e53caf2ea10a948b697f2c557324c50a88b7a662b4a38988a7a5252caf29c4e86496247c55c5f4af29a0af1574c49a8eea88b2a6652c54457a3247cc507718e2bc2bcad02f95e0ee21c9507122cd584698e266bf8579364dc5698a2842b4cd0ab30c29e948a12be2041b44c4950951164c422d6b1a42553504a89a4083b922628ad0771026194e12a31c1848129258a5a748d1))))
(br 140
(k 10 31 0x238a92a62bc9292610653cb109eaa62ac9694d2921062ac9ba6a4fca731c3a8c10cb2dc599aa4ec1628e8bf2d60cb3552f0d54a49d92d13e938aa8509d227445899a424bcc304d4a71262ad3515e4a89d0c72a4b38751664fc2a5213545f89f98620c9d89127262854cd546c2652b11d0c12dc9588ea6a5144752518e9185f846c9797e9292323a2465389113e07a4bc2e52518a638419aa23a5589592724658825e8e8b2982718892da274a692d2dc3a4c32942a66380fa639621214b4a6916126156638cb1866285b93a26632c579251869ea5e16e31c5392a13a4944c85788f132498a72a45995a0a913218ea793d2924d52f14e4a459a3e1794745396b2ba514aa93512b4b44cd1b143051a5662895952928b933c15a6a8b718633ccd090a5e2424fcab93d12627e9a8b312f38c94a4a15a9389d04b49493315a22c4b9274bc9d1664ac538bf19e8e83049ca3a8f8458458a70ee678ad1862dc27a5b87197e47c53a421332dc5392727e38c8f85b8a71c65f89095a4a89d966668d53840c147d1d2464f49c91b29e23aa689901452ac429612aa33ca710e25d4347426e8fa5214348cb733448c46ccd4949a9b60754d419c27d51053c9b9355d55d5c4b11510861b6358d1594544b888526a2b84c8a8962ad9251590754d4a29650ae13235a9a1512c47f13527e31c890991624984c93a13a0b10b14ed430e225a9c88529a458588de13a2c4c31264953d052c9fa9a9b85884c9572e630d3f126a88c71a24d42c53d24a8e8569aa1665288d8b89062ca25e2dc608cb13f58c4991e29e4fcb327c32c6b2620c720c619251a21fd430c14dc52c26c47849858af2659312869f89696631c4fcdb47409ea4a9f94b060a7e3456b29a2f2978a7a4649c9893e4ea520b29229287d1632c46a8ab1866289c84b450c97a9e185630c495d26458a729a85754336c26463b2a1b64d58709913936d7913505189715236d351391dc59a9e6544599730e49cbc8de2c627c27d3918e2a427cb32f236c7d08b1390b11f4304658ad27c46ca91b631c45a9ea491d02723a9569a84989ca6a8e88ea521ac46cdb0b92362645694a0ad27c9d3446aa3e6e8ed)
(br 141
(k 10 28 0x11a3844c4355254d4495790b74ec4ad2f05b95e8e9590d517a6488e93e2e4234d12463a426c598658932626a88708713524ce108d27a4792323a1aa9b83748e93a32c688e94bc4fa664f466893142304619122be2a54926a4fc499aa5b81925981bcb72a4d523a658988b337437459a4213f32c6e8b329e0de5b86589d27a30ca194f1663f97a14237416e6a8c932d2505993f142a38c34ac24c658b33445249f04e9ba27a4495e28e4746e92b1262aa32cd14bc74a5212909d344989ba2b42753d17a4743f97e0d519a9a8bf0d50bf1aa5986d0753449f94a2540c7871574999ba5e85e935132224b311e2fc958d14b41aa4b83f92f2f45788f2562245fa6248412e6e86e9662bc74825cbd32c5f85ecbf2252913e19a3749e86692609d2f4909312be4f84fa4a7084f9470a39562b4d511e4ecc947c214968cd0cd06f4f49688104b49e94f2cd4703aa525b92a1f42cca11291292cd2115a6a9230bf4741aa90a6e0e12524b93b47c284af12912955443896a7a15d1664a51f1292f49ea6a0911965545b8ad2cc182a38d52aa4e4568c32f5491352922f5531531472cc811534744e4aaa7e2ba549ba0658199669492d15a2bcd523a4bc6186197e9582fc509272f48f92d16e22425e8e95a2949f1d2588244b31332f45480c90bea0a6a90832d214cc24d3129e6a86aa520a3244548770ea24c08a9486489ea8e9a894a566a81929a89351ca98ab17e4ed214944846e9372624ec12227e53ca994351ca497a0ea549311924e5291d226a92843a5620c479862aa30ca08aaa6a978d12466289e866a420a1484334488ab254338835542426189523e958b308916625462816e54a7a9f9251252924fc1ac6f1532cd2b14f4845b416615e90a7ac8844a825749295f6042ac928b347c2cd2d51c15e282495474ac6188f9562dc0da4b43296e2bc4985b9121f410e5498a2ac618658ab3349107d16641a6a5385b898a3a2fc4a93524a7183349b25a224a489097e19a508a513e09694aa38a3a3e4dc618549922dc578a123a928b933c4ec2dd4712e29c9188f87f10621c4b9232f423d1d012cb74dd3f16514230cb79312824fc25aaa9750b72f414c618a751c13a9993b28e4aca98bf8de428538c31a22f4a3aae5951d0618b12be53537276264264a097a568075304579472751d2ca534a08549a22e42749529e265250488a12f453a3e5f85b91d10e1a29482dc8d1924a49594f23c5344b529282474a70a72465549da7e25ccd08fa4a2644e450853d654a49695523e1625b8691392349294e3a425a9d8504488790ce2c4a71821ec29cab126669720aaa764c97e1292f42765e9724945f8a72540a190aab89325a28429d730de504cd2562fd1d33c65c2b8428fe32e55c0ea618cd23c4cc2b82f2cc0ae418671613023fa8e18630647acaa18599475fc20c59ace19a2f45049921c2e64293328e5947709709723d4f0bf91d214479310752fe1065885e8aaaa83a94762c2c56713353c4a4650693122c48e92a08f30ca7aca5f868851d2957499846a621854a52d05990aa08a0aca8f9ba6d8ed)
(br 142
(k 10 30 0xada9a494969391964994d2aa4c4b59254a41969f8bd0ee23c2f4932dc36c9708727c1ba24d292bc494c18928d14f498935030d372e627cc136caeaae1964a5510b12fc2c44e49f8933561fc57a6ea9830c949394dc6589b9620db56d5717e27c24c5895e2dc92a960bf12d2724fcab9624d4dd15e27c1b6494dd15e948b751c196498bd14a6389d056c26c989261d43f93530417a30d374e42729b9621372c44796627e1524996e29a26e4f4b12fc27a9ba4a6e89d09b95a01aa5a2986f2fe55cbf3a465a660c723c1822b48f18632458b02594668bd15e3743f8d10d10b727a9f93524c6595128e918ed011e66a6e9194717e538e30668a12c21dc578954dc5e99e10e25c36cb10cb0598873749685b92e2f43b8af36cb7a6e1ba4e4578d12a257490a8e1334fca39251663446595f14a4dcc713a29c6782b53f1ba494a38a71a23a465a4613954cbf1da38d4303ba462bcb988316656c48cb74ec1a231d7100a9345350d62c49355cc109309e8955c4a5868c5598231c66926688a30c7504bc8b14e4768a28a917a56431cc90950ea06498e3e854916ae85e9431526898228a054abaa1a6e4c4a092d5d41554cc950cf654305752ca17130476a8a1821aac22b214ea19411da428344a093b17548c29c769414a4255510ed2825752d50ca3159159143152999823253536c1662fc508950fa31d5719e2f42f42bc63a862fcad28e08d1e4a74fc08d1266495a09d304688ad15e156648b88ce4f8499ba1929b8970ad1926386694e0db1292749e8a327c6693b1325f8a51da3843346499e92827c2a493344cb09293a74a3e1251a230c4992d14229ca193a2c4518ab9d23245347495a33428e609591925e4a08ed33c304bd0bf2bc1dc1465787699e4a49da862667485454351d1f0a095a181614ab89f4cc23cc326a13e9285692a29c23d1f31d2b031a6e1c731c9ba4a32e9897f09313513531c9f17e0d11fc658a30d1264638bf2f51f0c32c419658aa63b52f0db2a64a46586d93f0dd4f4659292de23d371a23a4928264b147c6392b12638c4e8cf1da29d27)
(br 118
(k 0 0 0x0)
(br 106
(k 10 25 0x4ac988629353064a55d046a6a5049e8bf93d51430464a925484a8b18a9306988ee1414f42a5352044ac70a964cc26aa38988932a53f09489325c9f94b2661fcbd129049a624cc9aa5e6389789315612a1d24c84c9ba9a9490992524d4bd14915629e554a48dd0ab3a5351bc2b46e8e95042ad3f0c709498e2b4a095653899a56968544c92964ccb313114b0e94f44c5512b64cd350ea2aa9f8628c71352a4c916b1324ccb3058a5e2a4ad0c526ab8856c8f88fa624cd5515a5e89e91f2865cc99a9233655499aa60ce93a2445b4c70ad98a26c4a97119a2dc16e9799612a1265089798a47c912f5550b125a7493d0c529e47c668a893230c1562a632c6396eaa85498612a7492208f254558c316447cbd09519d3504d5710b8ad69e8bd29a48a7e2cc11f2ac2dd3327e3786113224c4cccb25e23e638c31d264a521862be29c70a6247ca9a569382bc62a8e18f254648c114a5252f18609e99627e9489495e24c4184e9924bc4d92b23e28e608438af31454c498a3a3e524668b715e5592a9a818223c5794e32d3509d59c29ce114b47c244a584d4914f455810e5593d274c915a1d4c51810ad106244618c904592625ccb4cc604af13f1811d432cc93143144f4931568f8174244cb11e62a56978a38a289f90624458d5d2a66353d047d3f4f5711474d4aa84a89e98a6489784999629d2b4a4a91350a731252452caf27e53c4fc32ca494f4f4508af0fe10e62a5227e70a8e47c4e8b72cc2440a91d52f0a9534cb15606f169554126549222b52f31463ca713f16504516e658554c50da534a48de4f52f16629c3d8ab186948304528c515a15a55a5e29e648e115b2e69a87b2528f98e9289983ba8e24c9f8538fe15a4e8dd0969925945e8a747c658b32b231415e0c33149891f5640da4f49313d23e539522643e9220c311f24a5589309306d30c998a3a3e5498a13a5b992064a4a578254c92ac5b96614e32c831ba0a929c9f91f3a53504a84a8b48955842ca8e2665b862b0a18a3e8628951529e8dd4d456979142524b116b1420488a92849306112a5b8aa8a12c53304694227457a3e13a1165b8af0fe92849a6216e2ac24c968cb1922f45487d0c726422c22cb1525330931cf2dd2515e0c249450c4d98e11a31a3e256988c32b42b65e97f0ad9470bd53c8b0bd50456cc356492821d4715b0de89d14a3caca5755524abc8548bd0548811ac2989551c30cad8b2a82ac8a997f2862ac5fca6ab62b2b2892896c095e15526a534912ca16435237858916ac8ad32c504a785698e9685c47917a32c468930e23c9a30cb2a4ae93512aac9253726a496a662aa05e8ea2b42b491554a924ab482bc7911e21c998952ca1969685492626a4c48132461425c9517a2b23c85041f2a463a3e628578578fe274e91ba978a38b716623e5584bc57a8e2664bc9304593a29c968771262f45796e25e4d83796616e2cc3b8bd15e24cab5542cc2665b9961169788d6142bc2ac5784698e2f429c8b1864882c53d15247c750a394e418a39661864bc27a539264cd2b2841c447c1905a1042547908b186508588a713d2542551f03693d254254bd554104a28c328455451ccea8a548ea2b22bc4f4554190a90b4750b31522089d1641522f4751544b4a5021d2f28e10e4bccb11e4594f0cb322254116aa8cb096aaac89854bc6f13d13f15e47d4729e5382aa2aa238e2284bd30c9112f0bd15f50457547266aa8ce9862aa4bd791474f52b02755527a3799113d30cc931431c5349e89d0da5ec4594e74859859a9e0772dc32c9109121c1d493256538aa94f4cc16613a5b94e1142cc8b25e1ec498a98af08b4bc27e5396e6594218e7494106694224c458bd30d494a521)
(k 10 25 0x48c638b1094868a6a2652d0d1554a893f13f25228c20c2bc770fe9a9374e450c9a98e1426097a28231c8f0c70990b92dab884c87561c4a8ab3242acc11414ec5fa4a03093b0612acc9132929590ea2c49f00ee919929295906894127e4cd352f49d05ca46344a704095618c3a9590c94ec588bd059aae13e92a52668598c915a50427e648cd49455cb115e13e9686694e25a5f8c726aa284c85894f0c7264a0a7209c955574bd1c2504c113918e59865d590c1505491331322ba53d671595244e5651c214aa0a5e2aa1475441fd4b17d14559ca4832c4d07f4dc598a359539068acaab8c52f42644bcab50470a620bc99129440aca2c4a4852a82a1853ca30c7224224519412fc4e4638f64cc2c42c49f18a2e428cbd18e978a78a094f2c45e85897e659731391892725cc9f09f0a7a72aa84fab22e55d28251c51d8130428ea8848aae98a6a25e32ca08524c157425e608cb12f264bd09d0d612e4782aa4f9630935155717a60827a55d5d24e4f827d4b07f5149e8995c4cb34414a6889929e1513454750c2c43045c54f1835545558727c41860a8e246ae86452d50d3507f027d4f32c6085197e2f41826687f3453503ba9e2646896614a4d4c72f250419a17e608ab27c2acc70892bc5984c97a19a18e4494a18e18ead8fe0b6a8e459572821124c93727a5e4b1575394a42440ce1ec93a6a2a24eb324c4bf0fe284991352344d4af15a28e12e264cd0af27c11e68a7a182519560ab09c9125f8b94d48b04d49927c5695226215664427d394d4b885fa8a1a254a5204f8bf274949394d4358468fe59817e304628b94d4755242fc4684fa5e2729481fc9f264c70831320b92ce2bc751222b4d11461226284799a0939a25f8519522b49f11613228c66848a6e0bf274568d149cb304f8ad1325f8470a624c2fc1d4931acc72944d44bca9385250c709a89a8b14cc265291334b4a183e98e60aae504504ad2fe0990ba2354534a5b4265750bd59452ca31414b44ec2857f146aa868a6a0aba52ae8a3a7652c2646152911a2c54f2f20b34d5331590aa4d4b693115a5e9829c9b66e8508948949825e8b28c9494a093b13b282a28e917e4d45399e11f15a4ac47c518d11662fc9994d26e4c8dd16e4bc6597a13547c15a9f8cf13a918dd1d232c97a5a2863749a99a08fa52668dd5141472b4b28cf47ca092f1c29289514a31521)))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi w0 w1 hr hb hs h3 h16
  have h1 : 106 ≤ p := hlo
  have h2 : p ≤ 106 := hhi
  have hc : p = 105 + 1 := by omega
  subst hc
  exact one_case (by decide) closed105 (fact_or (redAt hr) (redAt w1)) (fact_or (blueAt hb) (blueAt w0)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2.result
