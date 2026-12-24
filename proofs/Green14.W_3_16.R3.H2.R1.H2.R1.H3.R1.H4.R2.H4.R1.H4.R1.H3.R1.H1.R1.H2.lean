import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H1.R1.H2`: the innermost unequal reflection pair
is p = 108, the pairs inside p are folded, and 2 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1_H2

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
(k 8 15 0x4b54f2824fc9db3657cb6849428e558a60a64d9425b42ad3b0b125e48452ca3929494af54c3361095752f1623796708e23ec385b0a157d5b058c6b2bc3d81bc5b54f27e57d6326c1ec5788127661c3b9762b65592a35e2ac2ac5b8428ba17d2102f956cf88715b59cc1823cc72c42dd4b01992d26c478c70332ec5592a2ce47c1128fa96b6a6612a19d2ac25a5a2446086495a04d22ca512d5cc5485586f0f64b41191845d12f59494b2a12a06f275651165cc55aa601b5948d153296bd95e0d60894cc1a4224851192bd650af4a48b03794b2bc812dc12c40842855b72464bb91621c4a4430fe29a18c5598e0f65b94216e1ec4384b2ed13)
(br 93
(br 137
(k 6 12 0x2aca48a48a396e929090ab4c48c92b1254bc0fea39214a4655330a50558ba5755b15b2dc9487b4b45b4a38948954944fc9691a1f44ac969124cc2ac5489792d57cad12946511)
(br 89
(k 7 17 0x8d106254888b5866c7f09daa24b54b15c335634fcc797f2de08d2222547f2c64ad5f07f07f0d24452d14b1dcb790e05488d07c8704d15f1fd110831a4a58438830fc254668b619a3ba3e0871fc09557c928992322a43b90e8f84a8b615c2f0a5a3e258a589537c2545288d1324acaf)
(br 175
(k 4 10 0x1551ac1f47c1f85b0f62dc9f8df)
(br 153
(k 7 13 0x1194bca589f8978ae89d29ab48478963481364384b16d7f5244fc3fb0e1be2ca4795610e24216d3f2962ac12aa888d1a22fe8c8b74bc344df4b4296294ab0d63344d84f0fe0a5102a584b16212a6690e382908438548c720c409875fd1f055a92464c388314948511)
(br 85
(k 1 0 0x0)
(br 195
(k 5 14 0x19507f23e2bc8892a0d61f9932ce15e5888f93f18c8303f1cc5b8cd)
(br 45
(k 8 24 0x2faa58af1af25e10eb1ad608c91552d8323e2bd3b14b2761f821c54b2e26c273ae12a0ba908f656c16a4458327616f21c8908ee189d8af04548152c908af0bab1b4627e4ec2a42eac656c6320c258b709b2da4bc58c4fc6312f2ce9d822ac1a76a58b18f64189783d8a912f18c8316e334230b712f52d6b66c26cb69190f61983d89d83da960af26c2b88f28ecdac61222a49590e2b65b8862b60aeb58e607712a11a47ca911f274174af20c5b84b066c9853)
(k 8 16 0x1150a512f27421c692329d82e8df0cc254348f62923455b02ea763186fad607d4944a96d1254ec8c8b107d4851105453b2b663c9a9211dc88aca0b111a1be4a8c60c6cd94b2bc09a2551113f1be34833a3e0a52d2a381f869242494b290244452c9d8ba4389f86723e18c770969971972354b2423d84ec8706952c4ec319110fc444a58f6eb82351f29208c3b86906908921c524632a48882da1f8ae07e438df26c3d88f8a29028cb3611a2042e854a42594534b10f652caf58c83))))))))
(br 88
(k 8 17 0x26a0f65b8579364a9794b4256324951024e83f99a32231d6d0608a15547d133133454449410bf93f47c5fc33a66aa2508b74a42dd0906493a4a850a5a15e9a83e8c719a88a920b6a222dc525213344a89111131cad12d2aa504a3933252544e901091344d8daa48af0cab684292a12a4e95225e5cc4093f08525a9985093a2da3e8409112b408913eaa87b2eaa496d2224d4cd1355bc1bc1029996f2be53ca593b27e6249aada1ed450cca5ea685089f12d03f166284a892d3351106b2bc142c792d12d4449a98e22254a52059a8a4cd111065540ec2f88322220595155073334608c75fc1852d47d19)
(br 138
(k 8 19 0x4e8af16715e26cb50f2418ad1562dc23c68847d4b0b527c870d11e452cb74cc6389a9635d403596aa8898844992585830b53448326a1cc1f44498e2b4558b71614ccafa5e1a21e41cc27cb521c13e358c710e41ae62be5bc09615e4f8d60d10a552492b2a1e49d038aa24d45b9611422a2928c21952248709a93b2666888724ab48638af16a2748d52cb3098a662e6398af1a220c6249a8c09314cc929632cc5341cc4189b1664cc5ba924943446514f4c4c948416626c558b53244489f1162a41124687f1522e656caf31c16a578b3274e9)
(br 143
(k 8 15 0x1544bc7496a1332ac9b14213656899952071142232409062a44a8d12bc5041c85319a608908c199a4acbf81c4cd2561e4569755b42daa5a822564a9661920c75cd4b195242998548a55d425420d7326660824463a666681ac8d0ae6544383785693e2741c44fd83294468a10a5992464653341944d5834844949d89d14b345410a7a52134b28612124a9663a47f0c7043982598ad0c625a2aa1a22ac638c14b5950810ad29519040a32504848d123431c648c11522349552c4241955551952c9ab061561062acc705498218e5a91126c58d93133296c1a5e13e1514c46243244fada9688d04f8528c85283ba9211a4aa6a5985249493115128a4fd7f26a598950a29350d4c126ccd0ab3a489)
(k 8 19 0x5281e4a513e4fcb316a26ccd1534bc1471552cd492ba668a38b756c4194233e5d41472ccaf99f3344d8ab5242cc5590e2843051905999ac88af8ab4bc4bcd14b425a4a96d16a1f4bc8a123288852454a664645b4508aea2223466899a5aa285b88d26284a2609fa5a5985598e2945a9d22a644c4a85a9423244f861cb70e666c4189b16a3b84c4a3913524ab00e4959535248d925334a09132423a4b30ab11927c5453511e1a427e485493025bae623216e8987496634460a5a242254978b50b53a4af14d11e4fc46416e448a926a0b7665195242dc9d92a4ac748d21560de598a482ac9aa924ec8912a5b8a098216ea690a1223a49591926216a2cc0e4b7554a10ad23209f2249786d1360f28c8ad142254b71a20b7504b593b2cc2dcc10d137d2d4cc9d))))))
(br 136
(br 93
(k 8 17 0x2354705547d2549e925484136af92124c2b443d252dc4953b05b9225582dc5a46113d2522525d5831f44bd091295cc951129a91904d5252541c44d8a4a421e47d15a2248c8b51b41e4c38499060520c1a8e2d92510f4bcad26a8488d02da5e2125b86e2ba4f42be9f89b0ee5689ea6a28e60d2b2d44ac4bc9e8ad2d53b09296a4f42d549242254ab07106b112ae8b6a324849e8a65489d93d13d12a4cc2e6a484ba7a9d81f87f57c8790e28e2545710911f1334ac8724256825c872a210e9da4a0574cca792546421c8f8af21e25820c5055f21e4389ab4e3196616a0972d44845a95a254ab08a16a298309192ee57c9d89524c4bc4985709366cbb84f4934ec3da4a14325e5689511a4944bc93424c7)
(br 88
(k 8 20 0xab99a0b31bc242bdaa62429a85596320c60cb1aa212aa1a7a27a25427a4f8951f56d06f19a15231c1f5212c616e51cb32769e86e1122543e93b2da0ba1b44d4599271f49f1140fe2cc5b88118e254aca7a3085983ea7a31c9a8979528c8a1a5a19a19620c2924d5191563797d0c716e61ca10852253d0959211662ad3d0b33047d13523e1bc1426682389b1023e89e2da1182a56d0e5450a10da8a825c63a3225450a5a9989a82dc5989a0ca1ea7a28431d2d05b8b1a5e4b46f53c12b28533334156638c21332cc7d14c09f90e548451222049a89f0ba2c644c7d25611927ca14f407d2928c93e2844099a5a8614cd13f28a2cc959152aa2047d0ab31c4649712a5689f86388a8ad2a24a44a9450a3a56aa8dab68324951f49783e86395abe84d4954b5090ad15531cb094526a24207d3253507d2cc4d4c716e0c25682cab29e8379524b541)
(br 138
(k 7 15 0x1330cb0b51092dcad0b2548650cb4ac6489098e12149471059a921662764cca92dc9a8c904193e638fe08324a639214bc16e5692f12b4949a8324ad26a908af8c726608b2b56d26a9e92625e4f49a9211f44bc4cd4906b2562bea485a8c72a45b4b7149175325354f489)
(br 143
(k 7 18 0x1662e64f421e5990e4847d09f276928aca121350c24949f4cc08490ea39663787b13b0b30b34eccb14a25424264a8e2144884695e2b224a504a3a7a6081849f16b494c70ae83ea56a890928a4849a9194bc9307103f2848c8ad061254ab01852f4cc27c27cb31bc5584cd3d2822345693f1e43049990e25e2b4bb8c1276d686589125e3e897b3e6444cc5592f27ec189e87d5d458c999752545250908727e4ac408a29094bc3d8c72d489)
(k 8 18 0x494a491927a60cb5825c5b8ea242a38fe18e55869c5598e06b4f4c11962cc6f11e28e2fe51d7127c59ca489e90e2924a95926a9d8c189a9192ac4b8cb1452322329e887182324a90a92b42acb70c725449c9aa429783e93d15316d514515573064acd281bd6d25e89897a1e545250a2a4a848849252764d46d0a2ada4f48c94926a4858d0b59169682a46492a4242262dc7107d4f420a4a3042aa45844ca912f1c5250af1f460b8212229579125196a4821d5f12d304cb89b2a21f45b942ae84694525a99815f25e2d5132eaa2a9218210e514b516d30e2be3eaba27e575570b343c43c9fa9e9e831d5d4b45244f55d29e16e848b509a27a3e8639454bc574978b74b55522529)))))
(br 148
(br 104
(br 151
(k 7 15 0xc553d8f1322d44fc1acaf18a176ce8a12742e86284fca698a4e86309d465650930ab13f5254d22a5146d0974ec1192bc5095f17624d4d1f4594a691a13e8f8a484ec31aaa53447d4121ea885d11a12605d694af2a21268f95f15f4ecc557423e50c7117f49c5448d1274fc5251915d314314558932be908628a09332ac498af08d2ec8c9155c52d)
(k 8 17 0x2aa12ca98cd93a2345cc4e84ea7613a5788491ab684eaca18e11a5db1a031152b6a8a2da31c4d09db4e5142ec84ada2747d09fa8e24c0e6b994712724c57ad627cb188da769689d85b5712ac27696a8a2924ac9d2ba0f61332ec488831262daae95624e1dc9d4d45b42bc9d135575530c927c464548c52fe2344d43b89328eb694514926aae85c53b27e4cc8fa5a4384f8931423154d56458c284578aa8a492b2fe2bd4d2664fc9313e126aeaa61352bca195f14228657d4914547c2bc8f98aa389994326a2ec50d5f4b5210c10a29822ca28a3789f21e224b318a2d5530ab9732be548a29822d4a18c551c11a27d4529a638bb0c514728aa995e08b24c508508a29262a6a381dd15112514aea923785093e09d50c644c50934645d95e15e879560af2be2ecab4b51304989f14a4ec9d1421cc4589112b31c3a84991326a2948923e2d4e9))
(br 99
(br 85
(k 8 17 0x4bc2845d09e8c8a924c4a10af25e9289992f2268c88988f9d325e398fa25a4f4ae92a292266418c914a244b688ca264c49284692ab29261267481834fd6b4f44f55d26654c5744fa2613312ea49311414fc2555d4bc748ae93d4d48907d26a2a623ea4893a5a4481547d1064653d08913f26462533284748a792a109224a92c410955c3d92a0f61e43792f5642553d099a5a5349ea4212a4f4a69622122548f8388fa5041bd3308b1349292625e145282a99271530fc9315d485133142260c61f9430955652f29e2868f8a1a6a0a8a5e17ad611f5ac5f11f0dda862fabe37cbb)
(br 151
(k 7 18 0x15111224e5884fa322ec6281c49282688d27a544a924e2645d82696227c9711e2bc25aa89492422648324c25d430264ae9530fc4a88b11e4249315529a4b43193d01f32d63286af82ca628972944a88313227c5accb14906292e0baae9964f4a915d4b44b4ae98207d11a254c511924c989432bc12e5093d2a212e6692d2c46f)
(k 8 20 0x1770b12bc4ec20d771763d81f82c4bb15e1ac7b2eec78464b127613835abe19a52844aa6136294570af87f27aa99132564cc0975fc3f69c4cd771be47c1529e84f43f27e588af9be2bc9289515f09c5644b84b962c79771d29d88f07f1be57490913212504928b6092b1e9d88fb4e2246f9060a51522c42342d87e162c788f85e9d8ae9060f26f8ae4981624842ae5bd4524289926544262534932d62d5271bea9857a9e1ecaf82da574a693d24231553084aa644d5713157cbb92623c6fa5615ea18de12724a9d89716a4541269d9350e9142578419965dc4d56b2c43780de659521422389b0fa2944d49509992a608898cd1d24489288925c5a85cc7d1d2284535890da13332ccd27a25cb154c4ec938b522a2d84a83e9623349e92747c32c8f9730a09964649309327a548b557c9f)))
(br 89
(br 73
(k 8 22 0x2b24f44f4aca8e27aaf81e44a8fe0fc0f23093e5b84c85d92a4384f8d627a2dc509192c422c5792b44c2a62564ab4e1572556514710f2548913d232524b110f44c2c43891312a5b8555091425249e9411be28a928afa264f98212d2242da4b4c10fe2343e92a1124b8aba4a24a578ba87d24e4b53d3245541f4c94842924f49889e8974954709a845aa24642424f449411c8b0fea28de5448494d2a44eade5cc44c3f93b57c9383fa7ea98a3a3e2dc20c27aa090925c99841a7e4f89fa1e658e9)
(k 8 21 0x14f24a37ca394152419a648c11529a92128606685aa3e1fca093321c254570cd18d3b02589d992254870c69e9130b51bc08716a8d8cb25a2549f88b4f484821c6f44c11a5a99aa38968a126a2a42944a83349532c8b2660cb46c8789b25aa09090a0a92424aea265b80de12aa488330666a9e3069984baea0fa8984ba8212a848991be4f8648b53a4890438b795f44d491353a444d2b2428a88c8cd0cb03e93e1a5495ac3353508c8551364d4ab2423782a24493e1c450a8e2a24c83794a07127cb50cd12a6084ec3354908b32c8924a24a50850ab2112358508e22be51cbf90f44c908952dc4844fcb51324ace927427c32d6f06f0691961844e93b2dd4f09d06f32c8fa3213a09f196a78693347d065897225411d215610e27d330a799a3e83792e2dca113225a849621351fc25492a7629419a69c9293d2c69d92147c4d50f0a8a764244d87d1dcbb))
(br 84
(br 144
(k 5 11 0x4589d15d4cc0de5b9422eca0828226a9a1b4285550710da5555d2f20af22d3d3146f899)
(br 149
(k 7 15 0x5880cc7313e4cca990e15e5b4cf96f21e23c5d8c52be8982249f15c4546305791a18243cba8af54c43c4e96228e32c4b9771dc19684abe2924fd3d0899822c4228389924f9262a224a4245346293d11a3789f32ca194913d47d2f09916a282a184c89eaba2c48f9264953b)
(k 8 20 0x4bc438a6862aba4ed250df47c46d1911216328a97a622ba2ba9292a119534b11b916a51c54ca18a62dc47cdf1162c53d1132d60b74f4134c10cb274368bb1be2d4890bb196ac84485a8de22c8709e93a9284e95129a51492a5e09d0de8991f4c42ba3787f29a1122682dc8a88714c9d08a37c4583c85b95f4f4979821125a94211617744c7711354c1cd7f1452a29781dc8aa2654c9d15325e938225331be5049292f1e47106f16a27a4496215514f4f46f02dc0d5b4558af09e4592aa484ed6d10e16e12a2ba21c8b29eac9474c4274a6aaa24ea491924a1532b65249d8a3906929431be2d4236a98af29245a7a13b24e4a89f11a9985a8b6919136a98a4a4e2242253d2c535)))
(br 144
(k 8 21 0xaf8a796e54c9386489f1162ba12a6296e13e1224a95e2ec27cb14f44c8274b71763882ac5b9162c4a489f02dc9122c558c913e15e3e8bb1629e82748b13e97b0a09e857a5a26c65897156274c5292458cd1322c57902455d03e869176ae8e259453d2d0b71761223e8c20fa6692a13e9e85d9321563145b8bb644a084984d9962bc09126c49941266274b7156628cd1322948b0bb05592aa78b72665044103c87d14a45af20b74cc588bb2bea4aaa15e14a2544e95626c6582546f2dc12a658992c42c4cd284324e9)
(k 8 18 0x12e5889984193312513249a762c4bb1161264d8628c11965789989121224e425a91321768792511f1261cc968368c613a4887732424c3687122c1dc8f861132668e92ac21e4ccd193127a29221e49ae645898849aaa8489ea4a14954c6f04b45f424a4a865b85d9092861966288d0de2644d89709b1472eca50cb2bc274b10c11769982d58f0af276a38951425645285793b3142bc9319a0de609169584e8529263346586093662412a528cb092b1ea98cd16ab688916d2c444c9e88996aaf8a989e95325e46426d632bcb995f1251165ccb7022cb7224a38c923e6685794a13a558b51d212629a6682be3e942225490cb274b284ca5a0832d53d12a3a4b14fc16c0b14653b28e1c48307768c2bc5884ecb15ccd195f16e3f8588c60af2124ecb154c1f5150244b11163192d14a3048f85b2e62ac8915918332d33093a7a26658845996498e94d49f))))))
(br 154
(br 98
(br 91
(k 6 13 0x2c826cc92322c4528af0ba4081366582d8c610c4989fa769981b46315624d531090854cc57973126c187b2544646488b1cc236b293b2b65048a9192664b543)
(k 8 19 0x6584b8a9b0632c5d81524e8658da9295d2d62c54d0875c44245048495230454ca5176af9261444fc878c60e60d60de22c9f90e2323192623c8f94f4cc24c2c452aa63d819a86057a4a15e6888b08f9a246447d252a4930af1ec087274bb15ea188c94b0932864a94a13f21d331192c53b08f94d24cb292d1821529983e90910e5882e8872ec60caf09550c24c54c4ab0650d0f08513612e968c70a99832a44392d32c50c1ac4249592632d830a6578de9784f422a438e225ead89d8661042ba38a420e20731744593a10e3692f494a905852117417425e8492d24238b225b424c1cc872662a62bd21494d113d0e21529098e1525b4b1127049864a664256d0344d83989315ea9824c9e91f266b692f10c01a4c443d095b490b060f64cc9692118c2bc8fa862d246c50d3129e5cc9990f23e23e9682bd1b42557254ab))
(br 93
(k 8 17 0x2d24a84cd3f12d48466d1f1be43850c952423d843849859cd121d1525a29656d25066d3f21d3304649891aac85ec8796650d3d1331ac464b113d31c69c7b1a712a66a3e9d8878d588f91a5982cd1f242a389d89312a485692921269e82e64394b2b64ed4770c23e49b4622ac189d91f1a24243996b50c51c7b1191434549e89318d5f04aa1e18eb585d11f19622a9592521e4382358352c42492ab60d1152e194918e52c9fa66978478a913b23e5253313325a6389291f242525a305d1dc2b290825a9221298884a1ea18969250ab92ac19210ee2924948f98e49854847c950ee6390925a2248a9495cc2349e85898e1dd190969312548a92511f232455330874bc51c9790f22ac184e84892a908c184e88d4949697323e212a188aa1e11512a54a422e9a2558558b511542430854a1e12a12a9984aa1246439a4a5cc96860d2512546496941484b7)
(br 138
(k 8 19 0xbe96d60ca18b30fe4ec24c8706490e04d21c21d3d0f622cb518e04d2765989e1261664388b2dc276524b709db522444193a296528c717432c47d3d4bc891310529129788719450d210cb1522da3696208931c2c42cc892d4275091f453cb68a1abe13eb5843966152224a18b32dc4cc908871c450d2f12f04e93e5a9090ab15eb585a96624c8309da66296979968c89d95f15b4842bc5492127c4ecc709d11297849841a5e558448b312213a5490e13e4ec5584e90e5a9a21922a4ad94924227c212498b531c578998fe294e9)
(br 143
(k 8 17 0x16a438af84a85999a9d8598e61064392f0aca762553327c3d8599191a21a29783e90e1922a43b92a2bc4bcb52ac4ec18e0ba59ad69e89910f276ac85493e2e6af89e90e27aa3896a5e2be4bd211d2498978978b51665593b059a6266853d3b25e8c85a91928e16b236418d4adac18aaa66166a48c0a862553d1d24484f424c648c11a29d892a42334b318e26c306379330fa276928928c90fa528999a22644f4a918e4f87b092a76578e91fc09f3344cc3094f27a13e5aa762765495f1334bd1912a2665052114949cb1)
(k 8 23 0x1be4a90f07d4842426484d8af16e4a82dc693025485596692846d31242a1860c9f08324a5982dd832a43ea322ca08312a6385952f494ab1960fe464908b2a7e37c969662a4304464a92424ed3d04ed3d2a46096e2de9584586b1253049d9211d293838824cab1694ecac92a2929791b10a12a658a3a560ba3062ac9542496892a4227e0e2334ab12f26455c874644ec428609260d6524b316a6893a998ac84a92732422ca90658ab30e4fc2ad570fe53c275494949591b2764b53321e3a55113b05989d92f3042acb709d32d3316a8c92b13d49c232a794143cad84f48792d2755128e44850c9f91b13b09d9822d54938e0852cca7ada2046583295213e32c3e93a0ab2ccc74cc112195331ab4b56546427e9992a56c4b55104a9524b5470af4ac4bc95a1e12a938aa9610658fa46496865b4699941484b1)))))
(br 151
(br 104
(br 98
(k 8 17 0x952bc4e84e952594296528ae9520ee5d89d14b2b40eaa58a88960fc4653b0c657926049b3657c5089d05a379162d644c9990e10a5744593b15a2850f0a50632a42a4448af2b633a5344890928a5744692d644b292623e5682b4872ec9702321247c31892a42544495192aa24a4848992d5045045e52d4cc4cc24d4114744c96b8a11326692b5e2b644d4314d05d242ad88715d1414b51317d25a534ae8872265ed254544941bc232a251caaaa6254ab)
(k 8 18 0x232c998e58c438970a62b42a4c90c650c12512531d51242499430a118e8c82a4c747c274ad4cc1524e8c151c2324995e11f494b50468712122a51f16a55487927224324324a90ab2bc1744f84b95a0961745695e4981352d0fa448b8850c750ab2bc8c8e229a9389d9632125496a08f898a765492b324389192751501e49327444c4649d234234b514950c1132b4872be1268c82e93a3884485d05d47ca38392a4322a193308725c418c60c257825a2628a8ba11aaca8657c4555123211a2424c54130645450d1912c46499844965544932acbb))
(br 99
(br 73
(k 7 21 0x454425252a64fc4a81f55d1710a9a9a3c8410b62544cc6f494c18e91622968a884933132304588bb20c4548f956a8811638a2a4255f0ae8cb454545254ac2aca984b44c25a2a4c529a908234a49563144542ca314794cd4d062a4a9e8a6a6227a6084c96222696a4e15626458d3d29a4243043289949444d151d24c519)
(k 8 19 0x106212a18658b088993e3a55b07510c1563aade1568f889a5615e90a2a2ba112574529712322a490a2a9984b85581f889524279131492324f8e619c27c3191e2545789e95212e41841996588464b114f0b1204ac9330b147c2044591f2249f115162648a51ac232a88574b50832a4908af1628a82c5212920972c5272a2575331bc0d62ad8312d1152acac88caca4ec65a660850de998af0d68983586328628655835a260de52d335bc4b42452525642415e37a2a0de89ab614317490a3e11f4542ac6f15cc501e4ad0a61644889991219c16aa18ee1f8a18890ee1228985e20cbb))
(br 144
(k 8 17 0x50c2a4c1a3e5744592502c6a5a4a50cb70fa50458a2a096942254b715216e8c8a508a8ab13632ca596e5684e93f50c8f85489d2c44ba6615f1522b45b93a24a4c51504aa665899224a2324b48f9434cc4088b28e1252329996e66827e46525204bd849abe0af18ca7a862865585a4af09332c8f84c83e1dca92ec15a535190aca9a2b47908b232116ac8b132c16e659922325749284995a1023e89d2bc2b632d4f0af454bc8a1a8215b58c32d5349428455a66548ae8318932a45691947c28a50d791225652d05d2b24b4574c912610e4e92b254c5)
(k 8 22 0x14d060db94944495d4f446442893162594898cb16e999452821262c4aea1230626632a2949da4a5746516b5641265095114aa491f0b723e0872ec8fa4a27c3786b11227a58858aa6278e913f18a2929991f2440ad5252512554c6291f11a84815a2349e89ed78c55142c6928c5504a90a88c508b4f4a68c1a3e54a6226243c9991f09118a54cb291f13a24c2a4654949522a065a2a4588a8379965a85aa262a24c89da825242a44c9952828f8a89430bb18aa2827d3118a8f94129284862826c44caf15a6282b4c50c621c4d8990ad2844f9262d43149d0a92eccb29215e06f18ccb5ec9da4a95820c55a6651d2d))))
(k 6 11 0x15668a5a8f913064a3e90899a322664aca491923e9e88c93328258858a1229a226be96b2ba324b295915d28a2ba53c968b54ec4ec54a6629a9598e0b52cd470c748515))))))
(br 132
(br 139
(br 143
(br 142
(k 6 11 0x14b0ad28c2daa595526c176a59332f232415aa5975555510ad0ad2faba9332d654899a5e1665ac4a95f1511524ac319390c926ca325e1514bd33344204998b08c99510be9c9331a95549fad65f519)
(br 138
(k 7 16 0xbb5854b05192d5ac57ca0b06a49911510a8a9231cb095a33d7512d2561465496b26631c2a4b13140ee2a4c528a2fa969794bc5849b92f15125e2a4bf93728cb2933051aea2a2b5a9231aa29a20ad1a228254aea2ba1063142a444aa234429e2ad631c4a2afa4dc569414bc156518c71cc5d5731664cd31)
(br 150
(k 7 16 0x493444dd310950fe26c302be83d8ea18cbb1920e6638b108d4bd5f0d4864b265f48d33e6442ba4a48d5d458824936b68344248b113e17d6b04ca5ebea320ee0ab3249796b01f12ca30490af2552326644c1dc588c615a2ac538da0ab254538be22628ca397f1652e244caaad615a9785ccbe86312c37aea688978c4949254649551d451c2352331cc5)
(br 78
(k 3 6 0x232a597d0c544cc497f)
(br 170
(k 7 13 0x524224c50b985b5acb09111b417c4dd470a912ca0911192568124a59462da58824aba3e85ad5d312464888ea2e22be4dc9997306d0c92b4b32c6d6852cad6742b58d15b28e1bc888c92c6ae836b22a883c9490ae8ba2a49884d15d0fa368c18b31925689ca965180fa628d128c584ba96b2661c45395a6ecbf90e44d7d)
(k 8 19 0x52412f2545498a6742a41dcc51b430a4a9791f55d0548beb09192a218a2644a87d1621652243ea320beb089ca265456d13915f5b4bea2210251d7518d0c958412a3256d0a312a548519a29894b095296324be864a62629110bf9135f52f1132960c94c52f222ae807eb1a462ee9b94b4648d0d11022d4166468a31622a4112ba8b148c234c50496859304e56d1254709f12a44ca3ac22c257c20426aea2c45f25e18a2bc3f99216103f8beb6a262dac18b1136888ba9312325e4bf92f2ba3a858d2f2261569c86398518a3449597726651c5495d2924fca7a4630a5b4ce9892eaa58c6a22be89996d2de5846497f2222ccad963544ad))))))
(br 136
(k 6 14 0x2be1765453515351c0b72baa399d4a49ca2616e9682665b85b4331452dc3a97616e58a265e446d552a253c5b5152b42ba15d28c8daaa9588995a4e49f9331335149782d47d4d549)
(br 87
(br 116
(k 4 7 0xc71622cc95a8e2628a89d)
(br 137
(k 7 16 0x534a90bb2dc9ca8e14d2ec94ada27e628554bb0ad3155d1312564fc97ab629ab291912b29a5885e411aba96b2ba6282dd47634b78b68c5152538958774a58f095a52ce8b10d15948ca8a12a2ec324595233144a4b707f4652d)
(br 140
(k 5 13 0x25e14953425a6793552c58841a5eb28b313703e8c72c5732aa0cab29312564747152f28a31551)
(k 8 19 0x2a4192519730a31749c91b31428d2f1532c42a6a38bb22a568a392a176296524969a204614c5196731426aa892d2524a8b118f2929ca4623628cb30648b328c33ca58a882b8c959c3a9361c4549a216e35817311a1e4572a64584693533c51c258f60f6a58b728c5492331464c48cc517515b19c4791b1463189496e25a37851ca352c4a49d0b3056aea9194e4a891863ae620451891a92588c08959851a2518a9ac226aa48834bd3706882548d0c92b4c50d133ca304ad452542552d29a33d2309a92a598518ad11a2a251cad97615b326629511062cc2ed2318c2ec9d11b14728ca702eab646c419470b55cc95a2a09548cb713e1a267ace11b2345ac6289f28eb389196e08d314688628b4955344082b595f0ee4ad352745548a95a51b0626e0b31534b4bb0693149492a25a5745d09492a358649891665f45d95ac88628c993527413ac1915234235a315a534525534bd31))))
(br 116
(k 5 15 0xad22a132349192669685b152638b52a22325887713a0aaada5a89d23a4b485)
(br 150
(br 137
(k 6 20 0xaf8af8b712327e2ad7f0de56c5052f19216eb598a08c96e4e8911322b44a8d118e2c42dd2f12f6cc2dda109115657c2d8b30612c56b12f1a25d85686f0ad12cc50c5325330ee32e5cc1349cada1dc5cd550c52dd29)
(k 8 21 0xd1037a964d82998a3245f5235849a94705d88f2965fca6a662965983194b14757c1a2b399e1875aca796156c9494637a2928a8af8bfa72a392927e6448715b0b74552f4dc1fc4552f0468bb1562dc648d20510d65745b9892342452b31429c5b90a264454ad14f2cc4f8ad8ee5181dc6099e2caa78b72be4bc4fa96252136629472e62b414ea38ad34429d2b2c2524b292aba862841813d6318aa39730c54dc1755b13218a5cc4b163166958ae9925184a853cc513e26467aca918c48bb15f13e0951d4c50c526ead8a78c618a678454c926c2241dc952dca30a392a27c224a796e264344c114f2ccaeaca2ca6553308922a5941fca9a8e1664f90eb3a622ea0c73147514f18ab3895aaa64c4cc5196e588bf84f82dd5f27e43a6617629262a5e1766782e8a794b4d45b94619e2ec628c72c519))
(k 8 16 0x555330d116118a13f28ec4aaa4bc6d0c49a22549d048c58ca35f4c54d4ce828c9d33d31097afa5145b45148d4cd1922a051d132326894e33c8aa9a16252c5bd372321dc5f42acc509f232254771354dc204bea8a3e862895adac68b583b96b1834bd3116225e9589aa6e5849d048d515149789d28251cad062a8aae8a596714716b4dcb08c1a565d56d0a5a5656891b1a575150a5a56584272a59670a35d44cd2f2cabe895a2a256256aa92325e1f55d1612ba51cc699125e5d4aaa6e12f275191a422a56c6787925e6884d4d15d456897a322c54d15f23227457cc50d1256314ad85b44b4cc8515a2323b8adaba16d2154544d49))))))
(br 104
(br 145
(br 143
(k 8 18 0x911573148994312a0d2544a185149433c810ab10257cc195a2fe10abeab21432be204c195a144b096551457c7d1432968a8076c19895ec3b851496ab22b29498f25419ebd9511ac1921924a451b1e278930a395631e948cf2923b8c7b4612d5eca895f1ad4b07b12a12a6484a9464f89698e18a3244e4a186b23aac8c615627c2ec4d98e18e628a88ee2be544cf0530930de4d9a30cf09336a3a8d61363eaf606383a5595f50c58c1d4498ab152de84d93e18e175a309f28c2ec6b18d2f06386387d50cab1891dc4f8a1af60c7315291456542ed5f0c71460c531c8d13e15e234a918d135742ac9685583a94925a628a944c8e88e81d4952a25583f2ca5f496ab22fa6545644f8929192fac48c1a3a558f211d52c968a226e67896a529f828c2552f6443185399e1594a40791c55733cb09431a3322584beb0630697a8a2ba18a56a920cf5f417d594b457c57d6125e50c645834552b)
(br 87
(k 8 20 0x15d08305593a628c909a5b45aa4a5144c52d09b296a6867a3215a25c1ec9d1262ac27427c0fa4f89e5a99e12f5149a892a3a2ac9514615f3065689d12a5b4b295d09d2ac9a8cf315510c509d33ca71830832b26781f4679462ec2b48e92aa8b1a1022744744aca693728a9794b1461024a8a75441f4c525abc8ae92d44c1d444c524753142889295f50c1ad4d09313a25c4289298a324a913e23a24a629563121c4314548794ac23a3ca6e12651862a6267a8e14b1749b91311313450c52d2526e44c1c54d27496a520c1a8e5352512b50c28e9595f25a0cf4aca78ab25257d570a350d4b0a8a4a24a535672fe314afa5e2ae4a4a1a6a2ca52ca6a9225e4d419e9a94d286b3a320c60c62563c98f4bc4bc2447513c63a6e167314318afa5614657d4913713a52c9592f4643145389d1675254344d15)
(br 150
(k 6 13 0x2acc526257c74832a262862ac678e916718a5b4a18e919298a8e0b699e929364d459c978e94cc2f692863a862c26291326a8a929)
(k 8 17 0x60859d2526a4c4ae98a50c7491313318a514850928ee214ac9470774d428e268549331d45689d535490a6a9e4dc0854acbea964bcae8a6a4a4dc214628c90eab3aae2ba52442a260ad226a48c960459c89ae68a8a595922694828c6d1221471348a85349796a6788919226a6290a2264bca6aba18a4e82e8558da1768a85d93a15d60d29092a96292978e933c4646290a0a598f1d267943226ab91a3baca2264bc3c8549924fc4a8548549923a49891929212a53a6611511e5493a09629cc10549130c129d570a9a26565654a42be3052925e464539462264cc5195a0519521743eaae4fc9b92f33c2ca2d69fa4a4dc8a8558379591461535145f57c494234a326e2743c8ab33c25489a7eab8928274a9156ab8575255241d4ad4bc49412a5385d0cf2744c4ab55c1ad494d459c8993f26ab998a13625e899a30a9abeb983c99e2e69f9492ec93))))
(br 142
(k 8 21 0xbe14b2a24bd290b34555716f2ec9286099e28eaa93f23219e4a433c13e33c9355c19eabaa660c599434ac4bc559256740f62a6ab88f1464984992922a978b3286c795e25625e0c2948a71764649315715e4bc5a90f33c5b024c55c57af621c399521f425e578a32542cc894ac648b50cf43c6912f13733ca3b020b31824bd574cc252464254bb286878ee1822ec55c19e958ab57d3322a4a4a394325e968a584e44a86ad594fd6b1595c424d772ac52cafaea1dc2ac57d7128c12a2a44aca364cac82a4875cc55894b061463f8ae9832b2a18a59514fd4705195228e564379822ac28cac8c10fa5789f9332d4cf0cf0cf2be2ba4aca89465489b03a952c181948715d09e5592b50c545331334652f47c59c28d2b25e604b994326e3a51b)
(br 151
(br 150
(k 6 15 0x5c525063176c980ca2b5a30ab1dcc508726c5254313e518bd8ceae257c2ed4358c27c63a660c55249ba328f85689d0d628c1bc499432ec4f86299213e274c103298a5ec50d5f13e22a8c95e89935)
(br 166
(k 5 9 0x11915744c55ccf1134a49988a92626e465490b52ec32565)
(br 190
(k 7 15 0x11f11f4ac524898a4aa2568c891a43c21e959314d443c9993a0c547cad951302ae84e84298a8c88f94913a26a878e9232b281a4c5192204d0820c4ac933142d8770930ee9a9330c547c9d17b34a2a42743155d47c55d352340ba4987711f049a3e55af62d46d0af0a498a2f6b88a5b2e8f84d91f2ec9995a0ab524568b2a6a8ca4a126126ab8ad82f94615d3152505d0fa31a3e15b28d1b11f4cc4c48315d44d15)
(k 8 17 0x2b21763145c5252bc55c7712552428ab88afa924951f12b044c7718aab8bb0ab0ab494af92919e5784cd3552455c55d152ca2928992609f5242f9512c257c8c93125256495a3ece93a087a6ab89612724a4a29751f424a47d9d37a214ba9452340c55949495f24ca19511255241dcb791b25624ad2812452d2524c31af624a898438d196f2aca495950c52d51131306af8ab9254dd1f0b898a2ec2ac9d19e4a41e88f95a23ea284e92b544af87d2bc6048989b94524a32a31454aa28f865c9298a57d572862a25a4af94b13ab2889a528a8879432563a42bd2507712b2bc6098133c43cbb4d55d))))
(br 137
(k 7 13 0x2de28e18a51d5d15d5b4b294d17157ca98ae85493e50caf1792da54c9b9434b451c1249692555c5b429a4fabe1529285591f28e22cc55744958516d08b2a49993926e2ae968a988b23e494c55c4930b78de27c24caf4ad29)
(k 8 21 0x2e621c2a64a86295f52d5724a498af85d5552a2ae9431654945749d0c51932552d47c2742ead49932565445159d24a8f85d49313e53cab9595b4495850c99732b2ab8c48a58773144ad512b20770ba4acc5152baa3eae8ab97354ca3051ad6564af96d2a62da28caf43d2912924a4548f88529299818a55a5214651c649535542bd152ce5651b1250af51cb397523256474857854d2922a1466794716d1152fa2554b2ce3a47d55c2ae8a8ab93aa4828c4296313a67a9e0c715e1f4598c915f16c2bc6955d5d4ac51d430b9856ccf2deabada12655caa9255742c68a90a2eaa487495d46d37028c55d4719e60ca5a524647492653c28d1b2343a53f14b03ba522043488d28c4288743c04aaae4f8cf14b51d2b0ab98e74a6611514627ca995b4acb294712a4fc94a5a9a84642bd374d4948872ce52d4d)))))
(br 99
(br 137
(k 8 16 0x48c48d470774a44a5111234ac48d3f19327e5ecb88a2a228f82357b0b88a3a52ae92f29a92832c29a4a55c48d7b65c4bc2c5473a42e24455d2aa4485795b23e28e8892f2665682aca9a524aca493f05f11f28e92a46246b3851c95a4a4cca0895912256a4a222464a54d08722a2ecad5b4a906cc3351c0ea5685da2212f1d47714e12d4bc9f91255888856a8ec388fa6e0ae95655cbda3e14d525472ce54c4793f48c2252950c29259d1512326e4c4b294327215a9f9494bca9a3204fc7348c4586f2ac2352f1231522eccb1234b45384a52b0c6578558b2afa11e15697aba2469295512b11a5cc2e86d32e94822c5bd254a56d0ab252969260cb21c2d8af2b4c5)
(br 116
(k 6 13 0x5345686591d25a59c4d52327e32aa4a6613324d2b0a799625e49a4a0a748c4949351c48c51c3b8cb2a4578256494932a42a5573022bc968ab4bc4cc9792b2c44aca48af2b515)
(br 143
(k 8 17 0xf6c489f2aa1514446293721c2225d8a706d48cab2b421d2911d27e50d191471ac4a4969712aa25225aaea8e1565551d1455245445451d25a18a3a9292aaac8569554449292a0fe27e4a4c50574ad5b56b060d1d5745ad2955412662a5619514360d1125a1f462a921752b40fe91a923155f015625b5691a32588315330ad48c48cb589312a22a36823456a8a544b5a625e460d611835255d14912a3152d0a2a92b88a294913653c9b8329155440a948cab31418ab1ae218a9982ecab18a4dd434948c8a284695d2be49a5623210e24d254752f)
(k 8 19 0x32e18a94aae21c32d4f0730ab93e2aeba9262521524f8baa3a152888872c4a1abe131129314929265249694115926a17555ca928623492a2215755456a3aa3824d2523247415a56cbb28e28aa48af2aea983a89290e60caf98a157574afa521522ec888b145444451d4950d2f0a28a9314a689f13512b2baa892d23a176b385da4a095a625857523a4dca492551c4aca391d2cec1857c934cc4dc52475564951512668c832c288ab25a0dc9889529224cbb0de9762549885d95a292bda8e0bb144989122ce464a4a662564cda30eb87d11a1b85785792b60da308d1449698a0f22328a92b27d2f0bca560da2bc6284ba3a2e62bc7d46424ca99124b40578fa8aa3251cae8c525a22a95a9225632c2ac9318426a9594925a4a82643f99650c8a94726e569112c523))))
(br 89
(k 7 19 0x324ab11f09fa3e88a8e2dc44428a88a8e89892a520ab46c4cc9296e4dc5794f28e9a894a1e16a16f29c9a9332521ad5bc94a2a2c44e94f15e0e2264224589824f84a55713249855c49498a52499922ed4711518d2b049a8e3a49891908e93327ca493124a444579292feab894a862b22c47482753359c3f8af0ad2923a54746c9f855d2927e2dd371110559a955d2912d4dc29d3f2328984aca39265d89495523224a5b95b43d53)
(br 149
(br 84
(br 142
(k 7 15 0xb689185dac251c09551cbb19232d5524c37847c16a5694e4dd4721c24c2bd47146928948af049992568569964f85d8888cb23e56a5e0c155c888cb33c0f252d23176654998c993319660c5d4a593526e9199e23e52ca30cf266a981965d8cf162a895726a5bd2f4642c42bc23ccb33ce9)
(br 174
(k 8 20 0xaf86586299221c608afa522ae58a5e2624f832cc533ca382a649aae50cb0ae61454bd1f0948ab91e1a4a391f31498a462fa4bd491570b3aae33cc511219e4a5250b132c2c51f0875249d0bb24a1924a91a28e0da928cf0e222aa48bb4442bc4bc8aa622b626294898a2a51d5717d64422a48cc55840c6a293f2528f84a49313133d551291135c44d41652919e65a4a0c56544b819e3a98aac94152408732525038a4a51cbb16209367ca9aaa33d111742c44bc9aa2a748658bb18a18a47c930c551c4f94110e23e524454cb1514952f12522a21ca38c9444ad)
(br 182
(k 7 17 0xc19592be54c8a92521c1622ae658659465d45799e9a89a91a19611354c929152aa2b2bb8a99a957c4954755c465752c2498988af85199e8c9291294949f04ea6aa08ad0aaa8e54c55432d4915525494926126928cf44415109d33cc50ab99e8c85d91a4a51512a4c418cad1321675449a8a8a22928468899322a22c28f93f28e4a4bab061126786796208d33d4b51523)
(k 8 18 0x8f26660c8723627c6845458f18f52464867a6a2a2b09594bc25e929354a4654ad2825d4888544ad26a1492e22e2525352752f1195648f859d351511255c48fa5e564495232c2c2858525149565150ac92f2bea4897aa2888ac8a4a46ba941252c6851c0eece9952b25045887928e678498cf4a4648ad2742a2a3a22aa81dc54c49996c68499233141e443976325450af0b9976c68679291760cf634af13a3b88514547c8891a29649418a5c5252be2a28c84ea629797528201744d24a4e82e98a9784984689791e18d5721c588a34d424a4d4cf3a4a288f88f9962922652505d8c55144fa4629c9995a0a490e2c4ac93a505551554457d))))
(br 79
(k 8 18 0x2322ba0974d46314906d32d191d25893124a1d23887487486b2262c4518388b24cd191124e84d83195e28c4993325424c26cb132415e28d1f12e54cb795b11d4cc44d150a318c6489b28e5684c84984bcad4549986b12a6491a09b2c48994e2221323591305246d226449622265789689b494222948948b14d48f92a06357ca309795e1dc8887519e28a8f93313a4648d30433c4682bccf4642324095a0b60e23b88d2740a58d6ab8a333c88a6a2924d82345b10a5382144da3247c888a72c4b5)
(br 74
(k 8 19 0x26a9491a26c4c92623e08d26a50d254a52310e608ad0c125258815f28c58a52608919122b4a891f12e318554b10e20b148ca98c64a4998a732c24a9192f15d0929494bc4bd110c615c23a514ad14e25e1e84c8fa2752310e38aa212613a3da8e2da32a4a53125a2229295f26a46897815e222978cb0652046360cb89532b2a892926a4cca3815cacaa269caf9472523da8614b2bc11a978ce0ea1451265695f26aa885454526a988a2a5204d1324a46349523094a5e439365d82bd252725644952308d12924a97894a8e57c6488f983252252929512be91aba1312ae15e9299d1295cd5d4d421c2ec55caf23e9493a151162214a39732929183252347c47caf1230a30792bc1c4a71512c52924d6d1234b4c5)
(k 6 12 0x14722254c2bc62830457a52878cb27e1bc930c912532c9a91d08e9962b449a2a1268889d145524314a498297865824aa49192d52f0b529c564c505aa4a264328949824c44d5190890c12bcc528c3147912d3a4cf))))
(br 154
(br 84
(k 8 24 0x8d18c4c89d29a54d2f15721c58c5199e4fd311622a24a89baaa32e25eb2833ca32b28aa3229a2624e851a6ea489fa864a4a3852d6d2c65f413667850d2f08d29ab38a696e2745357d08929a274b14651512a06599e50cb9aba5b531046a62176a68a4b1a475510db95115717d31286644c2a5291859460c628b296329a1c4a499e19e4ea5e08d594a3051a96948a8a7e1291dc1043b8bb53c28c5d9365249548c48c97a6e51d2507711232e6291116324a4dc4c4c2aa26789184486d614aca5203ba62a592312359cac8a5b065bd731250a5a4a9485898aa7848d2f2c62ba32cb694612a1a91dc6529e0368a593a3bb2ec8a4ab28575312a6a182caa58a327e4dccf15318a97a328788c88d11954c16749457d1d54c5b48d48c27e5889291b4bccf286445330af11a10a3689323a2ace9)
(k 8 19 0x892ce9889b89ba4a51c4c4ab1374bc952e612e62c8aa3244404e99628c1d30a2c453a9e07119e2ae99a324a49fada0cf1121c424d33464a8ace15e3e822a4cd6d13a8c8710af1f4a8a921332740d65a82c8992bccf14e9284e9310a5a4a27caf8608575312da5b8b6996ab93f25a948c692d50c9989ba922c4950bb859c2bd4f18d8314f2ad252e6614a484a4a4a4aa188915d57c2ceae95112960c97a62628a493304552f1828c865a662545885baa24f937286112254be96d29a98902918928a88ae8bb4c4b7b2e5cc538629122c45cd370ae973156989374a452c98854c60d234955d14b5b49ba9e1262364c4b723a57d5515d12353d4343c33ce9))
(br 84
(br 164
(k 8 27 0x5f4928156a195b47c588ad3360b124a5451f52cac99557455c9d2be9791b2a65b49b919038a36a69412aa23e99847c3ba5e54c8c91b2622749b92512f51c998ada825b4aaa262628a851444c9faba4cd1f22a0ad44cbe856af6545251135b51102daca4549b88a86589f99e3051f13e3693108f8e92625649b8da5056d0ab9191d236afa2ca2ca2e91149411528a28244533654ae8ea24a2ec8f8c509f4544545d8c50d622a5a8c6c188a91113127c27c8a95368d5f2b42da3c84fa2612a2ae978314790d6be8be95a2f65955d4945895f2742823593f2863a4978b124a2da998cf0e925e989650cf16257ca796327e4bd1953523)
(k 8 22 0x12f15f5b49b98a2da94843d5d14e54ca397d2da98a8a1961960ab31565252918cf29a106a39332ae093246614a68ee14c33c650cf0cb5449b0c52b52f1291435fd1f23625e4388f88f92629c48c9d12f31499a2692852c32cb7a5ea68aca8a47cb6a32056a26a2929262a084f88716729655c6593313619e51c32d3348c1c51f494b988915125e21e679372de4cc13c55c792e6126196328cf2c45651f079515234651d0b281762547148d5125247d2503aa4a8995916288854d2514747c9891355415e6795116a51ce9))
(k 7 14 0xaf16aa89624b49293104881fd6732c96860a3a9288e96216e8882d45ba5e14d2b4aaabe899314cc24a4b4a78cb292919552224c448ce933c1d4544b11561562aea29555642354111933c2354715144455d1347c065a964ccc396e9295916222529))))))))
(br 135
(br 139
(br 136
(k 7 14 0x119494a315312556d2f24233415b1829592a0fa8c8cd33c6344645b497a4a5192112516633ccd0bbaba44a5214e1522dccf23250851451aa23349095a26a574b112b25e1f4af9511425e4b6860ca09292424ad2553c449352768a8ed)
(br 87
(br 178
(k 8 15 0x4844dc90ac25046293925213929a3b5375542aa909294d425428cb38992742752f13525e18a519395743154d05d15529a4e8c54843145195a988a78a5a2a29e2f24e54b31427455a5e2da29eae92a13a254b693929ac28548c291a1462e89091529aa78ca13a26a4dc3b8b330aa59911854bda90632462cc235791324e5610c4ace688ed058d2118c45462a4628c5995a92853833ca71211eca2a9a0a75345d91a1742342e89d6343457d0458790d667ada18a18cad1663b519)
(br 192
(k 7 14 0x242a7826a4694629a90a620b322a2a48d58414698a3a0c5192458b31f44a419e9485997615262a624a8544cf29eaa82e9a219e29e29e1dca34a45d8978c5454bc85196748c23415d2354b2541ac3ca5e0f2624bc946475511669286296d094946538978a333cbc9210ba8c8ed)
(k 8 19 0x5b8cf4dc1466795b34429a9b8a7a2a20c9193927e62955048c9aa52519531661ed2b0a693528c322baa524848a833ca320c59a6223a1511513144e9464bc48cbb4c456d4f131051a620c6689924bc5887914d2a4bca2a05d4c918cc51764e44a8cf162958ed4ec9284188b15254c18a0f653a520a352c9a8519355d4cf0832c490ae6176318475732f6bc8ed1668c82e898ad22624642a46289d15b324588ed16d4a48c8ba0b14bd2b1410625457b0469065aac6167545390b10b133c33d372b6b989485b529494314b69923b43b4a685d1253245b4948948ba9bb2226e14d56d9174c1553145d2a29589b855537175a712911a2dc8e9250aaa526793b1624c476a72142324948d12d4a31310518d11521464a8b11762b8468f6958a890613154573131256d198b1da9188a86f2cd8f)))
(br 157
(k 8 23 0xc51153442c2c497b474345351914ac146a591d1764acc189519ab69390909792a69b8baada1469593953c20c31450983081192574679350b73146884496a2b4214a94543149aa9a5189aa4611a274b312f151454598ab21c3462057526a08328d830b7946439230b65d8a68b71654d45749aa2a908518a8a6a3149515b16666a6217519a4bc56ccf199272624c5166988b11da4ad550830474812e6418b754420465c832e6264458a11566780ca22d4d20c5b85da3a4dc9a8528c51dc1356d098ad62b4408b1284429462da20c2dcb118a3185d9663b519)
(k 8 20 0xa71561465489d2fa156c0a32244b698a2da33c4bc909195345a8b30c5235310d1454224cd1623b44bc30a4853111aa68cd15a2c429a2cd314e44c55d05348d2ba988cd1312b44c539162a2853865cb194e2cd4d2da18a56a32090a625b54f15b4bca592345433c5189194e2b413a5485d1795b4468ad0a54649c98a18a15a52aba131274c10a325221c5696a14a598bd92f24e2a298a2a335251da14b14a334294c510248c5894e0a7294b305496a53462a2a3b4ad8aa858a321192c4a72423147696e14d0b52049391523a5184a9312aa5b92325667ae625253c18abca2a344aa85ba3a2da19e8e84c92f16648d4d2424542aaae91d174304cd4c43146785991518a4684d06512f2354d0b51f433d1d19a3b525051a3a3122d6b9a52314b289499a3b519604a1))))
(br 104
(br 103
(br 87
(k 8 20 0x3fa52115574c526a1e4a191913510618d105210a35f4918918a34bc2625492a146ae89b8f24e84bd19152063246254a90a95649caba24a4e55b13115d4948a8ceaaa2bac483fabe46529155020ca54d55d15948cc08696344a47d174236554a09432624ac1655d102264c192328c4d56711930655559123232a581f5292321346b0f2b6854c97840a6e48450a32232cc8a992b3321e53b0752a4465792725042a41c84727223231ab226a13a0c64887f1423da5208b2869a83196554c418de1732b20ea54ace282bd841a7e54c28d2b48d3d018c5d13225c18c2f2319561fc218319164aa860ee3582423193d50c3592354c0f291ae626e48c2323caa627a2e894a422985cd191235649489a92a2323c90607f0e44c8a509518c9184728d1d)
(br 98
(k 7 15 0x11947c9489d0fe1cc4188b0a32a406f2a4852a623e91869252538770830a928ca10a30a522c608a14ec25c6088509d2a52f12904ea6a9092308b0ee12347d351292429d92a1422ce3495324a518790b59421834ed1915d15d4c5574bcab)
(k 8 18 0x22c7705d13113713d3b4bc4f4a10a110618c870ab47c1cc8f8831ac4bc142ac8a525e8c81ca761429383ea6a26a2524491a1425494618f24654c4195623e21c9083ba5e2545193a15b2763b9832a659c51b0e27a5cc6904e84325e3b81cc9d2461ac5514628628d1f55c10c4bc5494b1322ac551460ee4e83b92523e23447d5d27a4dc1dc9d0c42daa210610e1062e93a25415f47c4853b50cc9956156a9821946ba84fd1f23223e3b9231e413a2543c8ee1a45d4890a18ee9781dc34a621fc9b83ba324189f9732a694aca5d84e93511a1b491891a3a11a474359231a4a702344c53d24a5091f13b48cb38465532ce47d1d26a5188c88715247c9a92329c47c5b1531063b9820979354f420cc11461744ea6248485)))
(br 145
(k 8 21 0x6088f96a0d65d94e2843b82a45281d52b4a41d4771ac4195e0154af16a9a8bb4a44a88528657c15947cbb09d2bc908e22842ec428a12347b053a3e4842bd291421dc3984ac898e2234908f61762b8c91da4c84d45504d234484711069d829d312762bc2741c4af0e628442a5615e9291e15e062a7a579221768f88506909a9024a44c95e2148f92a2d4468a506b086478a107516a2b4648a914a23d151da2246313b10a0de15a08c19976578530ad15e6483187e15e2ec4b0af13a2ecb50e61764183585e2425382be35a7a4844a8f60f22829ea3e4b8608b51761a4428af0ee0ee31463c95a522268a8254c547c314578a1132928ed18ca30a193d2524549d83e89d16a4544305722489b0627e13d28cc504a8de2bd4b2b21125a87909d27e89a3e3b45b447d7f3220a92725954310692898aae2869d8274952ae47c3cb462420ee47ca918a235132ec13c628a129cab)
(br 85
(k 8 19 0x44c4d4bb3122a6d195511b0bb18aa99150a356d6f12511944d7711d2423141464bda345468c4d456c6923a5193f16694820cc697d23a2b4572fe5b45984313f07212cbb4644d41763b8c524254ca1a325fc4a8c92b626a34a7a9d84e89d81d4430a915c898649354f45d0fa07915c9d3142748996a25e44c1522e84bc5d5ac4bd5950c4bd5f125232a981752f4ec24a2ea6a2322b289a525d95e29c4842243c95b14e5984a859abea182cd352b63984ecb350418d6b04eaaa4949e8234950fa2ec4ea6a5189ea262b6276a19352ee2f61e56b07728c57ca1a262d69fa3a8f84e8ae93f25e27e4ead61165282e95a13a598b5a764f42755923a508ed)
(k 8 18 0xb513d14615e20d2912e3243893a1fc0d63191213a47cad09d09547c3886310613a4588f30420c4851926e13c4653f2560534a55309ab1e1a4a992b28cbb1150b528c2d49d0a931447cc1054a2a15920c9ba3213a4fd6d12a11f28ca5b4627e9097617f26255c26ab7a6e51834ad623c28c6286b13a9583f8348d64b89b88d13a4f51f15d27a16c2587723e5fc18d6b2ec9ca5211f2242cc970a122c478832a61374545751f28c47c6b0ea23e4e8c789a93d4c44f53714347c28d6b2ed1d21c7681d4131324c52324a53d14a26412a948fa0f28e8548a51768a8a98770b61c454937119594c79431064e95e23c22a358319764b8579422ba2043145fcbb09d44c458ee2762d86b12e16a42810ca3106304a121d2f))))
(br 144
(br 103
(k 7 13 0x12ab09371021529589486583b95e195311352526289ba7a13d4ec4e5114ac2bc9922c4a448c8e8cd4c447caf9232a69e8b091d2524f53715d2a62ba91a565389e85395222c32d4d32a4ed19054a6a2862ca58d2f5748c92b0912329e8cd0cb26a4f450965232a68ae8575432a4bca220af4d55349447c4e854d3d49422c4a49193b222548cd4ad41)
(br 91
(k 7 15 0x2b41962264989d16113b315155744c44dcc52265682764a8afa264455d15a9e91628426e948af88ea522529b9424d4475312820a2658272bd9534f44f4a92529191129c2469e95b0714549ba9e08b04eaca538459969aa3215a0ee13a5089519209d324c50cd19424c60ca92a629a2acbc98a5688a8ad4652f14e13a9a888a7a928ed)
(k 8 19 0x26e9ea6a5fc2c68f8a9a7a1622ed112b61524d5412ee55859a2a5344f426a535730b29353024e4889269e94f54d290adaa650c8a8afa7a4c51d07d0b11761766289a89e916584455311312a427a94a564986288b2c2308988588bb4f47b137116a7aba0fa8c83248b25224cad88aa3e2ecab06595b18a49d3d0e218a9b91d50429e9891923a4ca763b42a49b825662a2a256aa91618aa1826a64915315310a90fa5d91902b4af2ec50cc909349c4e91926a33413a32d1915d2562b48a9520cb2b4c91190409411964d4a9232498658ad3247707d0b29924ac930c61e45588aa325798a9288a8a92c44ac499320ce8cea8262a5694a5e1520dea794116914e19654889a820dea7a7a28229c3ea2a2647687689e8ed4ac4c94112b2225494f4a523)))
(br 89
(br 118
(k 1 0 0x0)
(br 91
(k 7 16 0x236a9a3253c06b29d1914222d3712a11612692aee24a898a793724aaa85e4a729e27eaea6212a4e4a79414ed290499162be2324a48d94322c92a6a1260864292714244ca728227e8e84991b0ee4941ac8b0a75cc14e494934d44dc850228439261a40b48515653a3a4ec22644a82a9a7a14f4ec539414541190d6538ad2365dca095d4f454ca78cd24a5752927645511)
(k 8 18 0xa882c44aa9e50447d312969a8a1aba0a14a42568889e8a59522ca55d1911657c1828c932232339274a493015249c9298249a52129464b092b4445d94e07f1825391d2ba53cb112913d24aab91150419a948ae94155c5191b2862521264f55728646c5187f4944a4bb4d44f45fc9356c4945589ea3a26e5cd29545530949192b649c889260b14744c5410872c2aea7e119126a98c627a126889152324c41f44f52915a4dd414ac12a4382249c8a50e2949151f535094869c9b9313124e52922aae92628c8b0b119a23ea09562a62754f09582344c44d5b51f0d61354648e9534dc33471088aa228628d3527e5d90e2c64d43388b15e8a89d2d53b)))
(br 84
(br 149
(br 118
(k 1 0 0x0)
(br 157
(k 7 20 0x28c2b4b68a8a6e438a6818a498c95744c4c100b4932c2ae88509e0cccb4bc1824985855d29a2b4c528c47857a8661c0934a48c8814bd790c91422b46090e11221c6596a458aa94d15d4d4569320b12d41465aada1c44a9911269194f)
(br 103
(k 7 16 0x5a88b04095d22c37844a6a658c615e5d97314e2b22045297323e091494609534d4a312525e18f494632f2a189481dccb15e92845a5e14e608bb17b264930949961969a92515ea0819932cb54f42aa50c5d4944957d1255b42d42d2821345385a8da88829c552a24fc4e8c10b51dc32c5389924c5882646b0f2254508a72bc12692976182264538b528d23)
(k 8 21 0x648bb132494a30c50d3a4a1cc53a522255705d09486f24c8c9150c515ac7996126228379426ac5051108b21c22c504c515e1accb8bb356299570274932e2444949920a62f6578c795706615725c632861968988f0e63784990e1965198a2f66084986588a14c1bcaf087444bb0c50378591d43193532c608871154444e916928544bb13a21432caf1624c84488b0710bb1464fd5721c464b12d52f23e0b24d4534609111965398f1324bca085381d51124c2262a24998a22a5d8b50bb1cd570a7176658de2c22828894347c17c14c0f25e17628652cab99637866055d15494495291114f4a092647ca787e0532bc5388f04788a29c494990c50fc9316a2584c85198a63c2bc6f06f282574a784aa4a26412a62889262949962628f8b515c2c4504c51432521512bc509291966288886f60c3153d1572225da4a18f494990971462c4b518d23))))
(br 159
(br 118
(k 1 0 0x0)
(br 146
(k 7 16 0x2965dc2ba9e95108752d3533c3c833d3d23a5b8b2a9a10ea08b298f54c54d1316504eaca9e8b512a264144c794e282544a5a3e2c23322553d33d2307302e8514f45a8a748c5356b19e2a265c9e92a2d6438adaa694817449a7a2b453879028a7a4a8bb44413a58c60a5215655cc516a25256c9e99607118a2848b1112ac254af0af12a49887232678df9552d6464a19b92964d450c532ed2f)
(k 8 18 0x10e279762da448b113d1622369494e8c80fd294dc4f48faba1294f44f52f22c8988d85455d4bc4d5290871424a44195b12f2ec8f96a0b54d53b15f03296b0e29a99e20ca72269889b88caa64c49da9e113594ad9295040ab4a43c89aa7647c29aa8a5e8c89492a2b4899322520ab16d2ec24ccb14e8cb062a21830c68f95d33d4308123e5095b15a2e61269782b4b98852649515150d311774dc2d69495b286a99130539162bc2365399616a20cadaae47d3d474056ab25453d4749a8c548c5ac8f93d12a26a4a48f92329ca7855aba50511)))
(br 86
(k 1 0 0x0)
(br 80
(k 1 0 0x0)
(br 154
(br 140
(k 7 17 0x11f29c4ec5cca6aa609314e33c5918a4ec8714316d54c5d4f40cf21d432362a649ace126d184448f94eb584988895333cb18ab23e4ec2245395324a2ad1b060c8b2cea68b391a3048e91f5aca3021d2527451821d2507728c419822bd4b0b18458a728c1cc9d2965ba9e0a9ab21558728a2943691d11b1565a8ce93a16ea796219627a13a62aae24a5346509d4552f)
(k 8 18 0x678771564dc4dca0853a52628b5030ea999e57c9194e11a5a891a829e86293727aa78378bd8b514e9e848d1f25543129115296254c51c41468f85199e4545d81bc8a89d1264491f50428c978ca27a6282bd4127a27a629162542244ec9489d865a7a3188307728c4bc9322c5542ed6d0ca5aaba09509533d5d13a2d4991830c526e9784545d1c4ac94b11f21c224224cb2d41129492a0cf254995ac1c4358648c11964ec4c89496e2ec9526ea7847c6589515e24d7b04a99e4580ca679165186094d16a12a628871764556729d310870585511942c84d31a1220ca104952ce9e82d93d0e624c264951dccf19109b8b6b2ec8857a6232845a9e948b886925229c9d0188a695e2869b9291823289d2ec32c1814f55d0872742684e8da156a788206b32c578a310e2981bd6531e54c13a9ea5e2964bc2bd4333c182a594f55c7731455c1dc57911296a883ba52388b193d47d25))
(k 1 0 0x0))))))
(br 149
(br 74
(k 8 19 0x33c9182ec60a4a53c24624caf12514a29cbb08965c5091a9497b09493d13d4d48d033d57494712b2a8838853aea2649c8baaf253d5f0aea724f53b13550c54d270bb1232bc5182bc9313f27a1bc4ea4653869c659261bc4788722c11614a9d9230fa4fd5d4e429d1b15717733c102574cb0b6a52aba4621c4f4948cb1929aa4a24aa798a14555c4c85e5510bb19e2b4cb19214a9485da8617d314658cd15ac7a4a0c51f49e8bc9169da5e1291c4555351123346488d1292ec5684fd290cd1e44d4c11922b52512353c33ca712549d1116d2fa0c55e53d2aa22c1ec2bc4a44989929d234d44382ec994bc4e412697923252578991453045d99e988ed)
(k 7 18 0x15e15e6293d094b1ea095d02e95e2246089d1bc50a5e1ec0a7314a30f63057312921c224304934447686285743898a4982244e88d2b61aca32d4274498c53042d457851a5e658ed4ec27a2e85091926a5189a8658c60cb4d4a306327a88817c2793d32cb98af1590fa8888a8baa196a142494a50a3119222154b50e221ca712604e52563c4449e96a3188d0e21454653b2e660829ca08cb4a44e428ccb4bc25e65a4a6299e45923))
(k 8 26 0xb5a3e4f44dcb99852721dc3342dd3753c2257515d0a755d3d0a746d2915550c1964482dc9108b1644685d10225229c4bcc91964484a48b1855d0ab15d4a44115d264126538678992bc608c919413213ca713d22c448de2ba47c57ccf0a72ec156498b713a55c3784d14e1324285d99615f2651f0a716c891611056b0628872e65b8cf24647c264af1763b8458a711f2645ad291234ed4f4c40c6c187115f4f5110cb02748f314691554a48f8cf0c88349575a48892224e4096109491110e5b8ab3253d0558cf65d3907713d4a42748f99223e9c96161448c1dcc922247d4f0c50ee2ae274c90c21568f88f8fe0b7274578d219232c9309498a2ac49a721292446088133c4f4a71041c428d291823246503b99e2ec8f94f265251da9a92a28456919)))))))
(br 136
(br 140
(br 139
(k 8 20 0x14f04496a8f9272a2c18a894f2ec96894860a3e4b49f933099aa21829692b2524fc8f94e4385d860a524cc79040af26782d51f19e49ca993f15a4b59105d8a511a594525350409762d4559512d654c91a8a11a948a4a4e518cf25aba8ed08f8cf514106aaaa20bb20423cc72aa568568b31f42ca5456d2664d56705687d31a20467a8ac88514c88da4d52d0a292d5b5751da588aa83b5531354cc6f1460a89024ed831da4b4e28408ed58c66c96a66418519331daaf85184cc518832ec58b3255851a569782da29cb5a8a16d57cbb11631294a6608d1acb5a464ac9793f1454b429d252aa2c64b5531da8989c94901f4b158d3308f8c254409f4cd892a22840d43e84d8da569621332c48f8ea27e1ac8f94f1495443d8fe15a5449984788d1e458976a297905d49fa6a2d44588d1f43c8a28b228529099a8a67854c26d3f0c1514bb145284938cf4941424a5714b4cd)
(br 99
(k 8 19 0x4fc4cccd29e1569296511217659c4f93b4f489a4612653c928408409768980752367c48cad4bc4cc6b024d234cc6f8871fc2b24cc6f94f0f648cbb13e9584bd2b0a13349e899a2694814f4f4a1038a469999a2468994e12603894e66a664bc37c8949c4e45e5232562a2036aa2bca468e9651571132929789fabe27e9da660bca7a564156b1a922cea8a464bcaa92d26aa785455328a4d4b293d24653ca708ea669383693d25a19a9f8af91325e4fd332564d5292c42529184f5232e2a784fd3d046a466696a21c524142294cd0f291b2a13f474b69652aabc89193d4cc4fc2c49a8a4a7a334b54ec26a5a92b4bc4f49f9be8f8ed)
(br 89
(k 8 21 0xcc9762791b0fe2bcb395f2ae49c6f94f1624947682a44fc659262a24ba3e49cab9672be37ca7a662a22b28f88b15e37ca78b14ac14e2bc939262269f8ed29e46d5316303f94e58826a11ccd57cb3a660cd4cc6fa262a69e8a797146c24ea991b266b58928a78df27a99a762ae2bc5193b0612be99a3e27a44c6f95315f5acb51da4f84fc29ca7a3e11b2c5355ac2669fa2613d53c4f95f54c27e6691b13f44c7696a0cd4cc8f84f93f24ab588949c26658a765581534a52728603f44c43a7e5393b030a7e07e238ab0be1bc0c2304939672528993e37ca793b159156a9a662a608d1bc4f8ab27e538df2768d899a6a3b4b7)
(br 84
(k 8 19 0x5b5334d44d54f09e93329e8daa626ab3959133514919132a249c15a8f83c8552da21c89a6633c948b114517444c24e554892c45192f0595646d1651a448c5692526621ca88ba9131165444512310e8d93b11b4bc11224c5d8a7af6b18a747c5ac439670ee494458b623e6fa7a29476a921631594bc33c2d4651bd60c2c4a70a4ac692a4626614eb1a3e2662248f92f21c6fa7a49c2ea5651f0ac96221d3d0f222c6f9250a28b8ab2999552de494c1953246898564810ac9029188b1be97814eb5aa24948fa4e8e8589512de21c2853d05399e8fafa19e064ab8538cf0da23469087154be8a513d4d4aaa3613344c1e4bb23e568ed4fc4cc29d1f2b22b26789292727e4cc9a853ab244d1d1330c396a33c4d5330b28e9622da294aca523b52b)
(br 93
(k 1 0 0x0)
(br 79
(k 8 19 0x12f01c5734d4cf276564a894f46c55c1562bc5aa6a644ac92f58c58c9798229e554a892928a4ec165331354f4acae60578fa9a94626a33d7147c2e69aaa649c8992309989984094e5a925196918c78a28a486d30a25292ac647428458b1e9197933443824d234bc16a9192f2a616eb885c52f4cc3045a82c5993024b4b09691815153306648f4cc9787b5bd5f1234942d4df44c2ee54c918a496237d3d0fe27a2c5751120e232d3513d5551b09e8b508f0b1114cd48c1c4919492aa8d92d33c5cc2c46796a19e398930ab87e4741625a8f632d2315713d334ac8a4a3651465a668fa7e0ac92d1be4d55f06099a44c6594e999232760334a75449aabe48c97853a3e2921d54f0fa4ecb115919a9486095e1624d411b29d53226998919331468f92f2765a84953316a4bc5889294624a9199e3b52b)
(k 6 19 0xa722c499350608528711b40726094223a65876ae29585915e0b522c6093d5240b54ac8b1dc9a99e1163048f93d26a408ad2462ac5b8b1)))))))
(br 146
(br 100
(k 8 17 0x1524843789f94509b48517054a469e8918f627a27a519272424cc9f0544b292a9f88312e2ac9381f5274849489396f27e6682a54744c1365a53328e20c91a5e15a4bca38b6a269e8d189e854a429d93f0c114658c578378532a4b6859aa22a24fa8e0a8a7a54a460e248c9d85992a638ab9632ba4cc2a5214bd1f24c12122ea28411d43888d08b8ea4b445cad242978244751941171411952161c5795125a48c7f091aba0ea22e9195a4b4a30ad054a46a49212561a45b4914f515)
(br 84
(k 8 23 0x948aa2545a9a90a11746240f4950a15451d0cf4544741d047d3d1756d05ba9207712a1423a85922a5787f11f252454c70932cc37a4896a2e89e83a3125a51d57427a174452ec5381a44888614a9f87906f4746d077020455514cc98123a6a53d16a2944746d0ba26867849c9f93323e8e9c90a8b328a9294bc2ba3ba2606d44c45d295b408628657a2a6d41e88b484710898ee1222a252a5653c2da50a7a2ca0e91a30627611ec18b314e4984f53b47c4f412e8e95d24e4d52f12b1b42bc2d53d1744f4a30af484cf06d11f2351713f4a44bc28c6d2422429e88b91a8a8ca18e00a244a70b724c16c8b82d9228a82d891226198658998b614e6388716a2a816c9325e2dc4f4872ec08a2ec5a8a712aa48910af45c44c9ea7e27ac088a8f227ab68c18b2a264f43c8aa9185d85d8a723e4f52347429c6592e568ed)
(br 148
(k 7 18 0x60c28a97aba8b8126c195728ea8a564fc76895a7a27a5b49a91716e4544ad5161c998ae822a2e55c9e89f14331c38a46050d3f47c65c95aa213e998b722ec388f93f644978638b70b71224cc609361822d45b93e27ea193d1512da95a46668185574ad8c1322594b48532ae4f41e460aa6b691a5242ccb72864ad13)
(br 164
(k 8 18 0x13612324e669512868f8750b70ea8a84d829a861bc5b9761241022d45289a2665089167428a156154792420c758d511155049b1b14d45ba7a0544cd0e41fc5d89a24624c4fa663c85da2a674678a70ea3885d8bc8fa1362dd3d19e5957d008aa228a256528cd50d5d0cd03e8669421b55145c5952112b0e226c49c8faa2598668335512ec574a709599a1b4cf1364a97d15d1d42862e87d4545ec254608914d45b9234f4690638559761fc31d2704d0ea5b83a891a2a5955d2b46089188996e1f43fa7a4d42ec2ac47c5d89a5c54308b9765b9350a749c10e538791422ec49c9aa2eb289186f106358a186096e6799a2c8ed)
(k 7 14 0x67a5629e2ed172ae49c0866691d12aa88484aea2e9a8908c1a5699845cbb2cc4fc908998cf4ac9312f22e544575214547689193f15113f1fd1f2422dc2dd1511550c31c1c49089195a0c695a8610e5996d12326c26c48c7145c19a4a8810872cc2986d0de4682d9230de5b9763b479)))))
(br 137
(br 86
(k 8 15 0x9385b828a938b62dd475cc9781529f94e4bca48c90aa93f49c55429d3d4842c51d51d5f16118e2c42c497a7a55824c891213244fc8b85849694e14e9eabe1988b9470c924ca196d16c2244f8cd18e24cab09c85b992668c724e588558b71525cd494cc51c54857c484b721c578661ec1d49308d0a921c5b08725697848461c9fa664b55f45c0b250d3f1554bc2dd5f2acbb11727a0ae13f2beb09491432bd4729c2829ea3a13d1d4318c2a2e588a391724eb692d48c09f4855f0bb16a2d6639562be9793f1410a94bcb68ab2724fd171171524fca495f48c1529fa3a8f8ed)
(br 80
(k 8 15 0x5549c86392727e2928b8afa421a9224b99234e51f2560958af9791569f96d272a394e8e92d0208651125741e444a5a2be8eac227e524558a398e1d48b91f5cc4b52b4cc4cc668a709a15d524389431f4d485cc894b49588d4a4166a2866a4e4b449d550af19aaf92b1332dcb11292662a45a9431212dc0b550c50c6f32e318908fa5b42dd5f2c447c2dd332d64a47f0a908dada4854727e2d4bd94322c31cdf04392151ca992312b16647c90a52054ab69f8909292cc4389faea1665255312922c27c4385991a95abe11628e5ba8618e5594e9e8ed)
(k 8 20 0x4f99a32ca1962204469391432d44a4a487f30424cc90ab091965514555cd15d584d68c9b1a286be9a92da49d1f065c8f8da55c3ea8a1871165ad4524e16e8bada9481b51716e5dc1f52f4cc4ac6a56d51c76814e5b96624c2cc8d04a44386f2cca71265892b11e0de4584998e0c72d4ab0a71be22c5592b19631c9f0c724430a4f92b29264854cc7045a8aa492b1da4cc4cc76a7e087524df2a53d22418d2a4ca8da1a4488c692916aaa84d1452942dc599923b47105593928eaa8aa82e95523a0ea6f9126ec4fd7347c45c34a5142dd5d1b4268b992f4b4469129484b46155d4a44853f14747c6516d23a4a451cbb4ac51cb2828a8f91249c9594752561020afa61cb9a66055a664682cd3350c5484cc9322c22c379292ae51cb705486f0f6a384392627c0b314454a7e23c54c9faae27c2a46f2dc484ab15f06f2a51f11f18e2729f881234a70b715d24c2dca723e6fa7a3b495)))
(br 143
(br 158
(br 62
(k 8 19 0x58c9f4fcae8b517630412a1649b1822d42d48d0f237d2b0d20cb27c8903c93e21d411634d44d4c90cd0cb1e49c89a992908b585040cc4bb6643821d6b57d472ee2becd98308d12c27cc18de24c4cc630baaf24d418c57d415253b17516a1e426cc92acb31350ab16b5ccc1aae4bc61d3b2c648c12a9cabe196285211215552905988a2564a82469f95d27c5995f0ae99695a72166349a909f2721a4568ab19a9093504897612a5787915a2c414f334591545a826c9f2be2be9087230457c5596616615d26d2b0fea88544b31a42cc4a8491829aa920be1264a8cb0b328615e959352c43a85889515a909922ba29e2d49f15d4d5290f42ac13e6682accd4e427c3c99e588588912b4524334791be5988908126a5a89d89530427c27c870c62da5587709aa8e59856947484c9046c9f0f2588af04f962658df0a72d44ec3f8af2cc4d4c14a457)
(br 74
(k 7 13 0x1212d646cc994326a48c27c5985d8c205757c1e93b1fc2ac24d2b27e3249a91a2a53302690a27e18e428ae156ae89099a1564fc8d054ada2be9593f5d421c9093f1fc11257c7510e19a558cf5444a4a48ab08d334bea6a5385cc2089da8a638af1226f8ed)
(br 86
(k 6 15 0x4ec6589184cc87136a493f0a94ac5596a5b42de5588729c095aa2af94e5b49f0b507f524b305594e9081969591a50c57465827ccb4acc7242308ed)
(k 8 22 0xb3266152908548aea661529f85493e1265982ccb511a958afa421e8a49515d45256d0a496d53c498b31bc1fc958a88a912b57c90aea256a194e08314e638750fe6f8588b518215d31cab19e14e4f8a895246c192024958a49be2e89a9661922562c62cc6fa920c6648d2162b68770692046c4a915130e2046fa8a2689f151054aa29aa3a23476b522ae1663b5491335e44d5151795445ac63549176554c08c0b76244a95049f85386f89fa925485596627e4d426a26a921564ec359662448e96a24632c24c4394e33d2b28216658c959231021829a8de0a929ca495d0cb53c4693e3b57513f26a2c4518910b326a5a8958913241da5a85d0f21924685f1962446087696227c4d4a731c174378aea8a15d5149593f4a44a5811221668e8ed14537ca915c89))))
(br 86
(k 8 16 0x16a17627c21cc711b27e5aab21f457d170bb22e4a8438ac962cf8a89574bc768244768a72a4564b309f12f4e4548aca3628ec19274ac56450c7694915e9798e2a250c4aa7e28a1462ad2f2a28baaa22e27e46c5087907d3255515553c99828a3aa9246d5d03ea7657c2a5174542faa094f22e165791da9084758715e574b18ed2765549393f1490f23b414e6391716ac192f12f2b24fca912f3254507d1624cc14e58d8d2ba61d1515532476a422465244a93322ea8ac21431434fd4507112a28a499924e45641663ea924ac4a917061282b28f25e4cd0cb0ed56431d2b176324358930932cc5483c93e3066684f8d69628b8298a730622e60caa91511225c7d1da4388e9172b23b4950cd0cd2cc548ab05945c184938cd32445cbb28d6d)
(br 80
(k 8 19 0x1790f25151d1836243b52102c467a721d43c8711214a49389f9212a4499a917427c2284f8451668b8ae8690921e49509da729f9211f41464481d4a714654a3a3b555095aaa3b5590448df554175150b56141d43f92a09b2c4acada29c1831828b88baea16a4fa8a4bc2d44f822966aa8978b122e2cc40a561468a8ae83c962908fa16331cb68cf16d3044d1daa4807230a12f53cab8b50fa408352c42cc930ee15145ccf15d29cb086392ea4a8a5e4cd)
(br 74
(k 8 23 0x26630a2ecdf06913429c22e4d8bea66162539515743b8da07532622ebe9363e824657ca90c1b26b193928e5ed5d17d22e4a4cf9595b4a893b53c0fabe858c6d2eab6a6a1621f460d6d26a5f4b2ac22be5f52b159276644256a8853c795f4524c48d22fa648fa07953c3d12107545c5d09494e544022a889a8176598e2a89214a49c8c914909b324b11f41c44a4bb19e45c9c8b107d18c488d20b129c890a72a2548349511390e23e8c21510fe3684a4af32c1b42c49132432ca907d0f46f0b32fa1a14a4608fa112308da9290832c5171755d02a29f9125395947417618e558a90734fc599122443c95937d5511a1821bc57ca8a2e55c5385856516529c53d294d445c7706792e95860aba668ed)
(k 7 18 0x5388b9662d4175750ba87b2d4679231563e89f1950ab24e27c7d3221855748ba8a2a25541f56d28ace9c90c8abad682fa6a07d5d4aa93567c3044d0491450811523a89114a07445d6d06d5555d3522da9d88b89a1663eb06122574575830914d41f56d5f4b115d1175145147d26a978ed)))))
(br 149
(br 86
(k 8 20 0x2769f8a38a71570930790932a4a1866a389eaa62f82d4bb1629794f15e23c76abe28e10eb7854a7e0612c41cc6694e1ec518b50c74555f25e22a9d8ed27c12755496abe176c38b11da8b815721cb79530f6a384592d4ec5f09e2be1624393b2869f8af29e14624c31c5a94e19a28cb10b54ec7693e306335170a4a2a4cc768bb13f0bc91a2a5471154ed3d065a4e58858a2e23a4f4cd61c07d26cb11da9788e2762862664f93b1660f647866926b985d8cd45c126998548c729c27cb10b32ec27ea088b16a9d8ed03991e8babe22a58c76a5e2d824c9f0b14ec9789d92f07522c2a49326629d151da0952ec2cc9989f1268a8a70a72c54725c2eca08b111527252426d3d29c4f4a08ac96a1f48e8ea0a9454a3a2e3b523)
(br 80
(k 8 17 0x474146a18a933cac9790cf56c5749316209532c639171691524bd4707111749c4d8a933c96aa219e5e52109304d8b15745a98d1f5291da19910e4a4a916250cbc8bd8097ac66796a5484f8a90cf22c9b32d5d0a91264a96d04a88761cae94e18e14e948751124542cc7d2342b6678cb2da27e4fa661462ccdf4f40fcb982c48bad22b2998d226631c790c710e54832cb3224196588a74542c421ca72d47685a85a9270872a51d0791f426d2d1da334254b133d6102d4608890812c55d12a1223a89317416abe8304a532a4a55d1265b4539330cf08b2d5152423e84588916a2cc16a679524541f4b116d61c33d331be29d3d05392645434829c978d2565a92aa2c408a608fa2aa678a51341665899a3b549)
(br 74
(k 8 18 0xb11295d56d18729e6688904895114a5386f11629eac85883c917192b6893024c4fada2494e29e1e86490a3e8276a895f24eb6b3a0cf1c44d44a4a919e1c46d09483a88d8de5499e19c5d0599162bc2443499e29c12ea89621512c41bccf1f49b04a45d22c8b84387129c1d47d51c4bc4b94f19e45cbb5740e2a38cf192564bc838aa296aaa0970de678bb19219e50c21d872f254c4f95929d1d15b0575e428654c9b55ca384d8b688d2c25ed5d15d544a18fa2369a8468a761c27ea395204983299e9793b166ae84a55d11a4b54722d3d1470a34f4599be0cf0cf4fc5d86792607aa98df4f44d54722e998ed)
(k 8 19 0x10250c9a85908128c3982d8793345d8851212bc4584d9662341ec2c49a84d8624f8610d22cc4096a1492cc4789b25e48c2bc5a99e166b68a73044cc091a7e4f92110e54c9793650cb10ea648608b506651ca78cf2ea05db0e8b85f1261924f8ae99e2a2af88e16a4b864a4614e2661528b8538daae92709a4d453c4084f8cf2fa16c918b6902ba860c9b5747d0a5644b109b15d2a4a99432464d52f1da1330912925a9521bd2d529097952659392f20f64582386f27c6f8b30cf28e4fc6f92f2ec1be5489f11a21c488b50c226a37c4689f1ecc715b28e2cc4f8a0a5e4fc6f9821621366585f0ee2d42688d0b531c51cb33253d2243b471))))
(k 1 0 0x0))))))
(br 141
(k 5 15 0x49c525291474ac9b849d295043452f1192ac51d3f092a8e2529797327e3149eaa6484a691d1da2dd13)
(br 137
(br 118
(k 1 0 0x0)
(br 148
(k 6 14 0x274a18a984ea86688b112d2863f8650a1aa64486888908d1fd8911730a484a48969a219727c7716293831d2729214e2d4a69a22bc90ae64ac2aa34517286514ab86388954c31d2b14a28c1ac9d0af2d44bc9593732d19)
(br 139
(k 8 25 0xaf0c5524c78bb0ee13216627c5ba663144cd7302dd331cc4f97b27248d793124c4ae8ad4b44cd6f02dca10d22a4c510a584ae89d0c5554ad9410408d130a464c509a18a4e49f8fe5f43155d0da4cc5689d19a908688bb2b6a285289f15631c57852976254ae8ad4b4929315942ec28d492aa2843086898a5b41fd730bb1dc3a85d95224a554a493a2b41fd5f47c2cc5b93f23254c5544e45a8b313aa48b3aa6b2862aba2ca4cd451392eca085551f474ad85d8c52822666888fa922e63a419cc556c569712ba969312242754708d1212a48c92d24e538b1)
(k 8 28 0x2a426492a8e2464f88b13112324a21c4592d454495712b22ec6293327a47cc71492ac4949c93d2624b4afaba28e688988ae8a3a4624e9292d26e8a88a92d56c688bb18a4cc9ea9a2e248ca3a8212750491925126534af8b11763149993d2329f8b712354c154638b118a4cc4c418a574df2c22b54923249c15e628bb4fca385da66548419372462dc8c8ab4e44f4524ab9793065bd3119624ca28b128e4652b0639be18eae93d1525aca09334549688a92b49421c8a8c524613d2ec2bc8310e47c2ed1514210621cb514a378379372be4583c84f53123e5793f25a2349393923249431cbb0a12644e9151822945692610657c2394627a3245295b18e47c448ad1824f9470a14cc559a297850c8a9a21fc8c8b71522cc2753312323e638af82ccb72743f8ab2465bc538bb4fcad9531624f4a3a3a0495151fc29c9d0a71c429d2727e1968fa8e4648e95911f28e4954111f27ca99231622ec9e93318a2dd21))))
(br 139
(br 140
(k 7 15 0x12f26e06291f1bc408ed52c9b85dace4184e9671492ec4bcc50bb1da3149389d52c2a4558f2998b38e62661325da4213a2d41ecc55cc1dc1dc6b2424a47696602189d2ec0ee5d96a2bc810d11740f652c5d31428a594c52dc5fcb5a523b4a3)
(k 8 19 0x45425a5d8c7254285852e625e2522845d97328c9084492aa48a98831611851943a8c28952e6284b70da2a4a30459461fcad8830de4d8a5896a429998a2762b6314af03f1022646495b12115ca30c9454b98a118e28e5485d96a2cc26d333453702541dd292ec254b31924cc215151daa48af12928e3b4b093915e4b4aa933284544a98a31921465a8518c92742757315214627cb314b4ccd10632a6149454690a52ea968851422ea4bcb397b2bc14a2bae6176998a495262a5625a1da2cc16a51983152146559330a50de5987912d4bc63912a48c48a15549085d83ba9207b1dca30bfa92599791424a851992094a5e52d632e625e485330952742bca118e0a51dc1ecbb12a256319462fe2c651952628979352c2554a481ec4394b2725a8b998a0d60ba439762ac15ec488112a319461cc4845594b4cc28c408ab12b52cb33451f))
(k 8 20 0x15313e4bcc09730bb2bc0c64a43d9763b53b12b4cc49937063926564254a592f4c464c31c9551c0795849525e558638fa1475645452f26e26e5189c89912b2243c89d1524a851c8729cd147c4cc2ac5549c92a2d51f16e3b494a4e1590c50933444589997612663a5e2cc4bd5f524b389d91f2662053f09da3e8e818b5254314697a5625224e5a93e057a929788f85d9374bc47c8ea766894d13f4a56b0b30d89522845a93f2629496e3b51912926618a1325d9592be535191663245b8768c549d2112f13e25e5592127624e9b93d10e26a0c51ec90a761bc2d46393e55c27d6705a9223253d09b8bb55c9da5e9585289798e25e5589aad627a0f2978498ab324d10892b2a3897a3a27a598ed47c484979352dd15))))))))
(br 118
(k 1 0 0x0)
(br 109
(br 102
(br 145
(k 8 19 0x1123244295f25a524869392b22dc948464af94113628225a44c2193929c1ac07e1194e205330815240c64b51d184b711d08d504a31a242b0a25a18223a464b70b746d330b74349c8428a15342248c9290899212321a4b714d2c250cc2a5aa493923e284a710d29a6894a10d0fa4b54f0ab3249491d0b90faa0821446d0d2c49c91d29c25a4288119429d1f14211d0ea5389b102324a792a0b75248f9392957507f11e26c4689689e88911a4b43f91d1461124d90a538172a6837a1a4b4b70fe26c2dd572a2a085388d93d5048f91d50c2053909c94e0691bc4e4a72dc4aaba0b71bd2f08d172688688b11922948f90d23a60aca1891a41a4b895107914e4a4b729414a8f97653411a9d89c90a47d4115130a8e8c709d08d28c26c4a94a6488d84f9921fc28c690450c628c3fa8219e5342996e5c89b8b895d6045752946525)
(br 135
(k 6 14 0x928a51929782944e8b11665b85b93628c8d91f504534908c95b43f8a792528a8c8a7854d4f2dc3e85b89b146ae8c48c216e9283785b8c14943e9195b426c4951934529)
(br 137
(k 7 13 0x5b86f57cbf96f0fe27a4791f14746c8c8998478612342ec711294642e48b19f13d2823494529a266156a0861214282559652ae3b96e2321c4514ab1763e8948aba66608529a29788d83888f50c8c827d1913f2ccc10fe0ca14e8c8a08ee0d2b483a9120ee9496e47d1d)
(br 141
(k 8 15 0x3b959266224b725e2cc494a884fa7a25a979924642dc59828cb725e2cca506b2e4276608b91d44ecc914ea688f93b266594a18b714a5745396207949450c9f8cf13e4bc3da9a286648b151c27e19ea195d2342cc5c8b128c22c50d652ae4fc9296e32a4948695d25a388998a18c6aa85185296ea88999634bd41047c9f12e8c88c9462ac16c9699229c598b99330ae95727e929734ec2ad4906f53425e3786bc6f1d45597314a9696e948648609660ee0ee2f249453b2e166bd8f22ea4482253324a0de4297912f1dd890bd90aac96e165266494850bca6e2baa3a76a184954314311a60942058af21c47912950c14cc94b51d)
(k 7 16 0x2c4a7474545411434ec2342ac50c791761a51d0b34ec5ca4a2869484d8a317616d4953b2b21252ed2f18e3888e851a4a23a4953b1414bcaf8ce12d28c97a721254744d95f28e4a460c92959162514af94725a524b688e8b14a54312515f4a53918315d4a4a39512f657d570aba92514929334bcc1)))))
(br 134
(br 104
(k 7 17 0x23e2bc918aa1fca089b10209f1565c85d9321325991a47447c4242348f8a8b124b42e44e89b10a089132469762bd2305b2128eaae9a98210a4944949d58426a468a30b92144953b2be2bc4da9a44c3044285348d2aa5653b23a8d88788d8999822644d55947ca69134e4564a688fa724942345ca461231324e4c157c48c8f89189f11f4944950f12528cb584fa9a5c843cc115e54cb996325a23e9da7222424d594d4132918b311f4e49b089474a5)
(br 96
(br 82
(k 7 20 0x5ca4a266a69490fa9194527229a2dc9982e42f2b293227ca496e4cd230b2a36a88b5a1e28a8f8ababe9d82bd63036a92aa22654f48c48d611731a4a392d157132c4805323d4f0fe5ca6612355d491575ac2662665caae4ec2ae292998d22341c9255851f11f0710a6998a32c654c96a7208b53c919333a5350a787f2763a4468fa0fa3c9392c426626c8f9d24951d)
(k 8 20 0x48c16221e5ba461544984ca5a2728f8474d43a44d47b1fc388878cb8b148c9b11f2462bd5104587d16e2e84d4874242cc450f226a2895147447c3f93122646c47d2325a1d24251d08e26a588588988ee0b69a89a8d206f26aab8b108a2a210ecb9351a4a3a3a1629696e11f26e8e9363121a47127425a4f410a2c51b2ba52caf91f25a9d93159426647c95474a88b089da9e26c848a890926e8e91f4944958511d51417633c9d811e5b8991362c54f0c62ec6b15e1970bb53d5713e2ae99ae626653d5f48c5445ac3a5970fa2a8990e922c4e56109949416c6b06b1576258147c66455d094c49b8a994f1572ca2652514d15753c9db1229eb08c49122ae4951f1735ac47d3943c4b42656b24a5148493123a4dd474d48d))
(br 88
(k 7 16 0x1d20999d28f91314643c7f0529724551b053caf1d22744f49714d28c5d91a9188f93623651c4a937474424a793b054d1b25a5046f22a14c84a4629c2546144d89548c4251d1769988d9090bb2541944ecaf4542e447441214a291a12a29e9d90909528a4ca1e27629c8990f2362bc4294a5b89980d61bc5cd0914e13a1493748c1f9472dc8eaae47d35)
(k 8 21 0x55c9d83b94f24a6149e9452724c49995f2261322760b753caf4941dd1509d15e29c9b90a1d29ea464682292511f05da4a30a2a2478bb53d232be18329692a7616d48d7307745448d3d1125148d5042468a89932a5d4265652aa13b4c4454909315347528aac89c92a07f09908b2dc08e5b93a18c2dc8d17e8d81748d132236a0a3e266afa7617629e2a23b8fe22428c6310a57c2b24e94113229cb748ca5074a9e2661d2b98b62724ccaf96658ca68265332745b8749334549693129604fae633c8f85786f2255727a042899274518af15169c5cd2d2dc58c13e5dc34aae4e8a8a3e4ec13a35989282428234af276d2a4a2c6544a592d5d409d4255715ea6a9e91856d1f34a5344e93b51c2bc8fa6e05794110623c5daae919372962cca98932762aeb991523e23eb585b9460b65353943d35))))
(br 138
(br 82
(k 8 19 0x1c48f23623628cb9044a5e12f214b90b95356b099a6a4847d14e2ca2541b53b25e2a2649411024844da4a0a349411647848d612329283e9464849a97211e998712a45343489292d1722bd230919521522a235abda764b4a4a3626cafa8214d1b496aca1ec2ae4ec968af2426488997e1522fc9d051952274b94bc2366496d11b2a51d0a31729a9a212f0b294619c3d8a72828f88fa6a33c2ae9192f23cb90cf23a2249795e24a638bb04d82248b28da917b49451c8f896a4a4d447d2f26644c47cb3a36054946bd851ace44c8d87b26a8e9a211f0a34b48d91d3444948b2264cd9708b1230a347cd130e5ac99ae664a8611e11e10a5185d0f62ec638fa29cb105493b22c5ed2512a4cc908b10b129cb70af2364cc9a95f2925ac2fd5713324a4745894947c5ac7d0b929ce9)
(br 78
(k 8 17 0x26c4cca914c9a83489d8951bcb704d96e48c2bce94243e962157099a469791f4d42dc9d91b504749250cbaba0935745b9624bc624a90b72669a80b45b91aa0843d351442c521534b911f13504aa121bc5796e1f48f9628e8a682763791e1f444d092c43d92523e1c4408589465d85d823a3889b28c429022fc5c9a224a26c2bc234578d14944949b2be2c4558849529190f11f4d424c9985790f4949d91f092a3e51a5e11a8985347f1591724bc9185fa3a428672a210a5245453b0fe50c8f08d1ed1b12f2ae1fc2e5333a4c9)
(k 7 18 0x11b26a47423c5c8fa28c1f4e90b10af93d2c4b891b4bc5185b8b93a426c91a6a47d090750b93a48b15f15647c6385b9d253827633c439761ec23e5d9568e8bf10a2e4d124a0a92869d9511252129187105d25a2a417496a46c495901a48fa76514989595748990f266be85c4a928657caca7a26c1564d8b1152978978e94d42a422ca323428c23c4ed2f34411651a36114379090f62664d485474c9)))
(br 142
(br 78
(br 104
(k 6 16 0x578bb25a2469791e29c5591f01ec771c48d87f28c4b4bf11f26a4dc3c96613e1d4a392f27e08755d1f0f623e848512b24a450ca88a946c2552d3045449a92608d2a513)
(k 8 20 0x9a8a68851760de5b49a97e47d330bf4245187d01f95206f47d432a22848d913042852913555332464d44a51f1611bc4a55d0fa15546d0912901a92ada4dc97850891a1210e286948751162349a95147c4a44d9614b4448f61354cc65cb0a4a14a1d4ca85c4872865ed252128f83a8895ac47d2f04da124941489a9691a4510a95349d892a522c20752a51f07d2242a52929a4ed5d1a71332dc929230b99092dc9293e1092dd7b14614a14292959544a1827d2514a46a3630a1f51355cc113b2522fcb393f26e53447c9daae15213d48cc117e02348caf055a3e2985d1231823387b4945349d8af23c15e225431561126089b28c4ec4fc5784f8bf21427cc12a496a361574cc9a855a4a47d2f08f8af2a4a0a266485b89788910a0e648c4494247c4995217e578aa83ab125b446885286116ba8174bf13e529821554243048b14a504928a71562bd7b0bf2cce9))
(k 8 21 0x23c06a6788f0f65ac638fa2dc24a24ab09524cc17e14c579521dd1b08b0611163cab224a28e8da5224a1ecd184dad62fc2668d916978968c1a668c81472362087112a26d2515e548b28af23e8c95948c266ac88f9524a44dc4dd3327eb98a6a323225fa266089d84583085347c2ae9989b1f447d23304bc84cca946c4bc5451b28c27628ca95042f6a89852ce54c534b395326a2462aa964dc0fa4288f2769f8136608ab48c47c854cc23e6793b17e4a455a5e17b0feb09512868da4a648a70711872e260c4789b92f464418a8b324a4c10af2528d88912e08f16c418af126548514a894b2462ceb989728c2bc2a56146cc914e00e257a8e59ca325e4cc4d93f3244b48fa4655846ca912e2bcbf02b11f296be9660a92522fc8c9822cd1334422c26d6b08b2dc928891562bc598cf1350c4a5e4cc8f892ad655c578892a4304b72fc26cb10fa29ce9))
(br 100
(k 8 16 0x5344b96525246cb68318cf10e25e31a21535594a394523412e2a49310656ca3943274252ab8af2da50d8f2660cf09b1ad570af1dc2bc3baca29e2bc54a3691887a420432865ec2746910a152ce8c1b1a8d850d4f2c24693325e5b49aa760919a2a196117e4852d16d04d90a25e9095128a2da2a4a1a8e136ce88d1f48d86085ec8d28a3585d236c68a88aa1a22d25483ea8627e9a8c497d2c29088d16d1d2a889a9512769981ac0fd8926c1aca08852a42a426d9f04c4691b6349d1430b0aa22e2a1a464fcb69214b51f)
(br 116
(k 4 7 0x9a9521525948fa422cc5b91b)
(k 8 20 0x47ca917d05fb3a52cc693a5b49d842a669a8a108d594554b494f26e5051b11b4b447cb289f2a64bc5b92d2369086ed4f1614dc5582997e4849793553410650c99a9e4fc979354640d687865d1b30aa685489aafa8f8a6a322842a4a089911b0cf2156d2fa10a8f97559451c146b294f47d2d48c29a4691913a09191e2465b48514d2bc41a1e27e4bc932b654c998d64ec9685b49a9b526635a3e1235b44e85dc5506b32e91a3e2ca4d52f1655340aa91a3221e26a8f88ca9a2ca26a8f89f4a49687ecf8b68b897b48d47157336336949bf2ee12d48c87b5a2323769b82997e0da1a45343b98d5c44ca4613b1b4c2a5a2e294aca11a4b49546cc104689493a13f4eca799f2321bb4ec5d2ce6b54d13b1a44a4af1414b51b091af64fc96a3e23e24696aca31229ea19194842fa544de9ad133634a69721a447c992724a4b6846a329a8918c111a4652f02a49d09d4a42e48d0d2ab89a855a468f8af43cd1)))))))
(br 100
(br 102
(br 131
(br 108
(k 5 9 0x26215145c1ed3b25213f2dc9b13b49d250b755455521)
(br 88
(k 6 14 0x2b42b4b34443e8a52aa2241d41666988896e26ca8852a3e134ad26a07f11e9a8ab13e5c81aa528b842842a2e5d4b293506f0b345c9789a92d27cb92aa26a94825a949212a64cd492ca5549e93b13d4bc8953c224b5)
(k 8 20 0x175133166149254c11751172544c96e968b514755c45d3103bb225d497a761660ee5b8a516a4ece90b92924c4448b513b494aa84689a9461125987496a948264894b421c751890852ee305350519829484696a05189a966bb95524a2b8c70c10992542549295a2e49f08d34c7f0ad11235828c28d3515c638ea0fa0c14b47491213e5c8b518e34a2e25a4a52f1568f94d05b92a276524b50ca0b31fca786f14f24a2249f16a4bc55a3e222998998ea9e847c2ac2dc698a314a4ad25095304770ab16e2da520954cd2106089795a3a4214b94b49889aa7613612a559350a33044f88d14a1a64d5211728f85b84a88d0955252d4a415a6149d93514a998e9172a684c5352042548fa4a8b8254928a325613e5f89296e949334f49d)))
(br 136
(br 116
(k 5 12 0x2b424a44c8b22e23e1163ba6a14a959262421fd3d25216e1652dc9533c638b3)
(br 113
(k 1 0 0x0)
(br 146
(br 108
(k 6 12 0x4ecad27c4984f8a327e43d1709f33c27cb50a097e2b45988727e43ca9a8617e4d85444f95a91828d8513e26c2ba48c451c40c627c45aba4c82690a19127c5913f4d42b44296a484b7)
(br 148
(k 6 13 0xb51f44a8930c88b324c15147c898ee2269e8bf0c14ad8751c16a24c51cb72543e88797e0c145d1f18ecf83f96d1172dca484aa6a5455d0598a319e4a84996e10424c651a61a62dc9a8951fc6b0651461fc59)
(k 8 21 0x90935063afe4d5912d2242b7a4e14717222c59b3e9585b8d34fc5a4569214bc31c698b72da9189d94114712a4385989f9a62d68b93e0b345d5b0b593e9989da8628e11734c4b8c713627659af60b928c3043f33655cb493e43c13e28c950e2c896524c4ed2f05698e0a53042a28b95a4f8b548c1268b87707f17e6389793b22e9089093e12627c5f8c24c84bc8b12f2826392314145c26cad01b2ccab47c47c04aa7a4289947c1345531a5442665449549c308268b90ee28c608b213d2547d018d3d2549391623e38a6a48c17e4a8609161f41fc0e4992e424ea893f21e12e9a96a958a19332dc534c892b1160ae0c2348c61264f8498a6136398c394607f27c30a468b826c5c92712d2fca18b296e4a81a49514a4585294313d2dc65484cf)))
(br 108
(k 3 3 0x2ca2825756d)
(br 143
(k 8 21 0x4fd4f12f4cca085043a9729084983b9a656ca78af8545ad5b47f11a12a4849b3220fe2664fca09475444687519e15f524b161517025445a5e06305d6552422d410a327c5b4438fe16d2ca5c8c124c2925449509f1fc49ac210a22e959629a80c62f8da2945c8b51216144d89911a25e3885c8751f4c88a492a4d414a58ac226a67aba0954ad1d17f126bc84f8870fa2fc27cb90ab08516627cb907d1466083f84d93e2cc4a95a4981fc6988d1363e9210ce28c50cb289f8b35143a95a31cb116a09a9562d42acb9162428c133d3d)
(k 7 16 0xde047a8a1d43d8c2568524478752b51716a1452b4a88b511a23c7d16d12150401f156568b92dc12aa4a4e235330b92a24852d24c2c51d13f28e27e34c4689983f1263e93e31c4fc8b12a1d45aa7a4a44f4528a4a2e28e10a8b865149162474a54ccba8b5013ea08b54f43a91715a5888b1f43884f92a04a9615444d442a5a1d4b909f2fc18d3d09526c26a5a92d132518519822945899e0930b34f4954a52b))))))
(br 141
(k 5 15 0x2dc3792a0fa26a45c8e851a7624aa192a67a1e4a4588949660cf2551f25a2524589f)
(br 135
(k 8 21 0x2722821f52926212f4a4b513123e4a4990e3252a685cc948d94c471a2e0de12f254598b923e4e4b51291f44846c94f25647c255292644a46ca2e9a84e412a9a92122e5b88f1463042d4ad166988b125244c71898a3e0954d490a7a8e88b815322e4e8ee204b7056a2e4c8b514a26cd92561b29a88ba5e1650ee24c909490770828e8a1ab65e48b8d933c9502b4b73652312308524624c9599e4853d016a264388a54d46092a28c5c8ad48d1f08b93512a594d92cc1262343047f12f1564d8b32544d4b713545c2dcd94a525)
(k 8 34 0x1dc2764f9370d20992b5410656a49496e15a3885bb2e4d4a78cb8a349d1717e26d252aa38c2822a613e568e35349992945d31286584ab8c11d24ac2dc14f49402e4d82925649c132a892a4f9b256844a820b729e4ac528b129a6c9334d42c529172262908c11d250d23027cad48c2b5172aa2e46256112955c90931117246246428991729a8e91828f92f2721460cc979494992dc5988511a0770f22045f871166295252ae102428ca0b51c43694d14a2755509f8c4b0a9280e292aa25055d05955c545430da48455c544a1a7e45c90a6256850426a4ecb755d312247188b8439312be4ec558932b410292917194495551124e4978c147c9b96112a8e92d12516d484ba8928d91c4aa9290d92dcb288d12b1c6a684fca8a4a57c6088929a4e49796112a8e851d1d29a2c499a860e22dd2d1a68993d)))))
(br 98
(br 139
(br 131
(br 138
(k 8 17 0x504a594d11f2ac61d3b04ea7635a660c611ca581a41f0a912a3f88504952c19a3e10acd8a391f2ac64cc19631dc2ad3b28c2ac43821c2493b0690cc55946156298b111a8f85591e16c35ae614b0670f218c4e8852ac589462344086f2bc2245582595e0774bcbb88d162255911720e207f282344468b15ccd788e1122bcab0792a40d946498234498498be2ad1f29e0ab47d2f0670fc1dc4f09d11a2a43b8de11a08e4ac9329e2c47f0a31264383f84a8a0a4a8f88126c21449889125174b68812bcd3)
(br 146
(k 7 17 0x968379531ac28c4b11e0ee2b83787717261c5488124c21c6cb3615e1465688114b2a43599b0cc4a81dd4b0a60a64086b2dc2bc498c614630e909130fe4bc4388e11e1a44389513924c28d2f12d44ca995629618347c930af14b28d2d2a62ac9b0a595e15e4d8ab0af44c5b07714f0772bd2d30625abc8a0ade14152d1f11f0a52552f0a32a4a98979534a4d3)
(k 8 23 0x2765189b1a64cd35019d214d51f1b227209d484469914d44bc710ab2e48995e0554adada272ae926b98a793a8482c4bba6a2728f8d94a402b94a518b710a14a9785191e1bc4384993a16e4d8bb851a5e5592a50434c5c8ab0ac8574714e4a7ada4a49982394b56c1c4871352624492109312928c698be1a61d88f851a9e2249c8792e5410a397f0b947c2babbab6518871a41e45788723423c4d8ab16e4a8a58ab266978ee15e094a825294b06628253cad28c28d9b0a78a3504ad899ada254ab04a4a528ccd8a095a6ac504d315c6ac690a512223c5b41c4ad2264a4ad8ab28c4e4af5dc21228e5295b23e24ca3234d10912c52d)))
(br 135
(k 8 19 0xee2b428d810ab0ad24d3b29e5cc4ad492468a88aa42256848535152125b9610b1a5e15e534a34d42a257cc298131a15aae94509d4d429a51a929785194d234515614c45241462bd31292a892946c4ac949374e47185185d2421915343e8ada42b894b16748cc58b3843a462364c4cf9671ad14a56829ebaab64a57d0695740d159c5c57556c15aa0a2a2822ba3b8d11a4948ba22aa69461362dc174a325454c6254148454c488af3262a62d52b282978918a592b5dca092125e4e49352452c8d09336525)
(br 132
(k 7 18 0x47c4e83b8ba96d2f2a78d12264ac98a5a11a15d11a9c8b147c96a8a25a1833128f9412f21aca892b26297ac22baaa89b9314d426e9c826e9795b2bd4517b09b26616a89a8a25aae85fc89a8a9c838ada11311aa2a628f8234af18547d1517d282aa95a29e4e4344549392265796123c4bcc084552f2269696e029624a3e5188f2f24a45889526a2265ba5a146ae9555cc31a5745687d2a64592f1623451b)
(br 154
(k 2 3 0x534468b7)
(br 150
(k 6 22 0x51c8f9be2b244c43a72113224908724bc698912822348b0894ac37c47c3f95d2929c8a5a56234978ab3a212c770a33445044bcb7122234498a51622ac9588e46c9897b24653c4a915)
(br 152
(k 6 23 0xda534a092f0a995a2743649d9832aa624a3a423063497d10e3069792915b5344ecd31222eaa083face25434c558af29a8988d4948d915)
(br 148
(k 5 17 0x9285f55b09b4952f2da5cca68a5a5625624c6caa61364854122a554a78bb8a313623ca0a6e234898b1)
(br 138
(k 6 16 0x15e4cca586fa7651ca094d14515a5b4c097313b23e6f88f19e31657a6e53c137484999be4ac58a922765b8574a2871a829d89da3e51ca794d11f54421d671415244a9232969291b)
(k 8 22 0x28e6f9332aa5c4534a885194b4acb69770af55539173242898b111a53c4ec6c9c612f31225e0c6518834e44bd4537c4e4a2a262ad1f23614a07e152ae8951a49088f8af2761dc958e31a6978a585c428c39174498af32ac189798313c4892b5dc2944889a0aeb68a895d0a33655312b1460a366caeb125c42e2cd92a29649cae9514bc54c978a511e908a998959c9d051d5352c1b2b694523e2a62b946085272575892e251c699454849795a2a62da558d30931c634d2f12a59c5254b2fa3e84fcad28e1c6bb86925e1515252b0438ab524b69a2898a29132565b452ca793f2426ca9a2765148d4940daada909512669b8e329e524484a48af25e898276519c659cce94b19e51c428a492f2bc38d132a2235250a347d41)))))))))
(br 145
(br 135
(br 146
(k 8 21 0xa68b52120fa4e829ea684ea7aa484ea6a23e3e8348a34ac55d6d14c1362bc5190a4242d53f0fa2e8134a7a9a174712ba5484d4228a916a4e84b8fa2ca28c5d0e24a88d05793a18c14a4e8630af4f45d1892ac3884291a688548d110e23454c2a5652145447146c1670ba1f4a95242a49d12a03b92626c578a32a53509793624d3f01f54d2522ee9e96d2a4a0a5623423418ca32d45c99629211a14a2acab8872553515702ba9a2365588725ea48d12a41dd290abaa232c29254a7a1964aa7e26a3444382a53524c1525789508726d7b0229522d468a7e29a344ab5940c65a84989706332c949412a418caf1833452b23c0d660c3068f8c190ab2835a820ea579a224c0ea10eb2b060661f46890908aca9521411831f41acb50934bca9534ad01dc9d13d204c5827495574a18b2ada2353529a2b4b7)
(k 7 18 0x5493d0a8a622729e87191f282a19a21843e847cad12a2a447856a5e8482a24f49ca56a299646c5b83e9650cf1c6a0a4223e0a95149099646c5ba5216115d2124e43e9495449516d2a46c921065ada524a791b4a432ca191b2529e8e30a32868f85a8b2a5e4f440989242504b74d447ca494112b15a4bc429a28a846c5ba5227e9e85aa2645410aa094f4854d))
(br 141
(k 4 6 0x559a22b40cb494a3915574a9)
(br 81
(k 7 16 0x428ad0774555712f15633d250ad4b45c44bd5f04513a4b47b0931a49489699e1745595e68813aa7877027aae95895a5a0574b44988f10a688319968492a1610ba2b42da9593545421c56a4a8494d2a409caee4bc4692a0a90ee31256a4a11aa292b18f4b4d111509d25a24a569150e26886245688d34454aba5057b424a493547c9e921)
(k 8 20 0x14325e44c9e92d04f5152264b92f04991e6985591347c2148a88f26c678af1132dd2506888d5b44941c49b850c9744c25c23ec495e53c5152f49412b47c57a5e274b395957428aab82ea3e6551534428aac9390ee2c49fae60ba0871571d52f51421caba4a5495a1524a825c8d13a171594af1562e458a5a1522bc3e9334d42a48a84a83b96a0cf27433c7d2a52515a056a5e24a5594312f2d55704993a1f4af344b9856a5a47810a38c9515e9a8468e31dc9696e8482a24d45b82e45aa6a4e98d2ba8488d25a2c425ea19254542125a92526a8f92a135252ae884a8a12ab6897a3e2568a8b129a5488f91544c2a48127a484cb))))
(br 148
(br 131
(k 8 18 0x12e28c4ecb527e2c4952421db63c23e1dca34ec9f85197e1bcd108fa8255c589521b2a9828e4a90e6585891e0a3344af13606f2541dc14a699132863d857aa668868a7e15e16a928cb1252552b27a24a09b0d63793b0ae28c8fa564849f952978494951464bc226909021dc06224440965534468950a511a4ec1e9461b454c2bd2527425e4842491329431a5a688a08df27e0da27432d3d1bea98345531beaf8c88cb4ec11e4e84944d53436a5e5483d8999022a4b124c1f422a4849a8ee13aa991308149421c3e91327e5a9a21534948f8ab91f5743e81bd5304093a28c930a347c1dc714d43452109d92f1dc4e9214b49508492a0950ba224a312d25cd10f21f423c4d8772bc9f8c60ae0e2534d127e484126a9ae611e2c4a995e1464851f2a4ab0a18930ee2753510954c9994d0d948428d25282135204530914fc4d48a94d2d4b7)
(k 8 20 0x12f4548d89291f04949e89d47c469a254ca327e32c4948f0cb0d10548b124d5707d0ee2d40ba9e87d2a415269afa28c4989d32c4f4aea3e978578a9892952658579a24cc49897865a4a3b99e0a32bc4391f126a3a562dd0911f48493813a4583d9a22c52f0d124c3451b13d23c5581b43e89d424479522dca494d2428985595f2724bc39825e9591526a534928ee12c2b892aa611a3189e99e0d61566895e5186f16b24a2a6548b1156116af88fa7615e24a2742488b0da549210ce978518a91c493022c548c652d630815cc254b124212b2a4398a327e9793b12527a0a64e88d0fa499960658929264a8b10e25349ca6a28a4dd212dd0f))
(br 131
(k 1 0 0x0)
(br 135
(k 7 16 0x1211311a25244986895e2ca90895935424a30959468a89e8930d12bc4f4a909d08b59450d3f01089a4fd5709312ab588d13d2ae146469a24284fd212dd25015c4f4d128caf022d3d28c9091524c3b85a90912b4f4b589e9a21f4856041794552b2a65249f9390a34853b09e94922c9f8aba5654d1b13d0934940d69296302128d3504ea4a908a187327a24d3708b09d1dc278468ae0ee28d434accb33d2f)
(k 8 20 0x24ab592708f9a249c18c9385f84e53c63d2b1272ac2ac95aee17b47c874944ac68a9a4cc2146f4ec47c644448688ba5043994625610e4595a2664ed274bd1527225e5b89f85acab4e424c9e9492662929ca5e25ea288a96e0bf4bc4b84b92610a18c6c96e1534fc8f845ad61469795692a2627209727a12650ca347c9fa8e504a989296e08b4953712551447d3326a24a8a92b42428c97865828cab9534bd2515346d2b09b9250a308d4951f4bc4bc8f3441b55512f11b15e6886d057a5e5941d4cb2a43b8934d428d2d12f127256928bf1722665b855c3451b4bca093325a17f26e2e4998830ee97a3e08b28e8fa4a25e478b712b32d094545744ed25484cf))))))
(br 138
(br 86
(br 139
(br 136
(k 8 18 0xa62c4312276aa88d59c2c54d28cce85184a962c8985046a764cd79069aaa9782c457b06a48698930d31261262a48759ca4830824c570fe1164689f16459c69a9221e5494619b4bc2ee87ace48c954942aa97897a7651c3f893ab65b424c9f48412a928a0a5e524e313304a92118ca311a15b5552f0a293b10e2558317b4bd25051a8a2b69088d2a414aaa95d11a6b5510429a6234a892f0372e4b114528e4cc484b109b27c525950b124a468929216b4b5895b3eb6a3e1250374ac9d8ab28c998af8d32129783f93e25e4385182906e34cb10612665b52116a838b68b109549c4cc8d12b4b4e9)
(br 131
(k 8 19 0x26c499bf2421269984b5592424ac850408c2075266a494f15ca8853d4b0d15252d5dc564bb91a08d1be17c5705f12a5894f2424959b0a89772353b26215117152d1f1711729685ba769782245aada63c7493124a296979772922c5ad049896a5e1b82baee29e4bcd112f4ec53d490a486e31cb11092d54d0771a2534498a92b21524e8ac851aa22dc3195e25a3450915937c5a93e1be534256b78cf8b51be57c9293e51c58a922da37d2114963c9884f84f9be31ca5a762921a24f8498372c42c53b24a23498a3e11e2d61e4478772346389d16227d2d08d2624944954b25a484af12d1512125654b27627634d314bd890d11250c7344a52b224a5c831d5130e484548b769498852a9213b4c456d1f25e33a172a4a962ba96b1212d56c4984c59347cb9abe0b15249d8b923e5cd3317929229eb182253329ebf824d6349453d1b34d41)
(k 8 22 0x2e615943d3b1a224e504a2a4a1735b46897524a9b89ba5a47c4dc929515544dc4948789f29e9d89da3e136aa94b266276958af1a69784dc92a5e4b44954d5ac544ac892a822b27191f52408511a92a1e554b592d0af4bcb70a308d1264bd372665644bc18ca347c2ac8715513b4752107314928c8f983494df2363a42765187324a988b10d3097a9a2544dc5ed4d2464cc5ed2b0874b4d108b2dd793222f28d85d54d55411d24d75266674a5ada38c24cb58a095e2dcca92d4c509)))
(br 136
(br 149
(k 8 21 0x14727c4385dc4f9721894ec47c9f574938a48574748f65c89313b5b55f0bb83daaa0da5dc234416055d0c09a65b4b993ea384689f0bf51d3315d1362aa5ca5e4582aa4991614722c8704127c3082a45348c60d2f49418459c51d2117e43d250e957c9782346111218e298bb8ae4cc22c9f25e2c55d0e912a15c978c71660fe4f8e31624cd4f14948ca508f8645472ce53490ada27c979164f51d11d06309e9c62c445899ace4f943071ada91abe15f246319555c4306126af8bf29e50c998c6168495231d42e41e44f4931d52f0518474458b2554a88790291c56d1261ac3a8b115f14c4f85fa4aa38b38b148c4f52f21d0906d0c665423410e8e8b950ca49272244d8a921227cb5)
(k 8 18 0xa50a559c9e8b128a1810ea1663f8979a624a3184a83f2c51f08fa4a9982c52317e2d434d33524266308951624bc50d0941c49457448d454f45fae21512fd2709517e22427cb110e4f56731c27a91813e8f90f5dcb2855282a4887ace41ca913b13e2dcbb8aa8ad9412869294f0a4a82af9331250459771ed5d2662da4f9414ed1f1413222e4097495432beaa858d4543d2f00b48b1262c4a08611251d51f2664753d1472be839234844ec9e93314357c4f56b08b27a24e92a5e48c27c918bf424e316511a08b24e2ba422c4e9))
(br 131
(k 2 2 0x2d42d4c7)
(br 145
(k 8 20 0x1131375ec31c50d2512610a979a21a2958770972545a92109b27c5785b95218416a24c495412a44a827a8f8ea4ac5244e8b6aca9291d09b156978e33445252105289b12e274d132a474a783196a564a08c28782be5492f4ac146958772a2564a08a90ab474bf892b2a5342912d23e55c3f8e3162638bc85798e5c89f05c52b1623195f0ea3089596a0a8a6e8f9472964cc3b88528a0ab13a8f88515e0a8aba3a8c789d4947b01d4aea3e50d2f226604b996715d8925a12f2ae9292d5342ae47c4ea5e3589f1c623e44c4b52b2be4dc21c2bc750a32a45589b1ad5c4a68d31674b52f24c2ce9b849a3e38d1d34509)
(k 8 29 0x31c959250c22d44f8a915744c6892102d855a9e1748b0e313c958b11261be4491316a5ec24c9f47c3b8af1969799521259457c44c928772ca2bc658a92425752f13e4245aa9a07193721cc1826e8f9c655c578930f6afa5e0aba5613347c8729a978634242b68f88f90918e1dc429572ce4848da865586f868a5e899314744b48496e06d4a89914743b90e32cb495915e2124f8934ac9b9252621969088f8cb25a9796529a256475132e2a3847d5f2420b947c928934bc9b84991d44c5b94711f4249891b504102275251524cc3b89513e0a5494b32ce4bc3088b16a4741be4951f0e359cb89a20a8a3a6f8b10c224c3d8b495123a534b889325e6888e96a5652b05ca4a3a52126246d3b15924e4cc9b92b29a1a237c3a4a5a3e4dd3b236282898b713e2c4a3a920ab0e34bcd1196534498b701469888523ea191615668a4253c5a9492564950f)))))
(br 90
(br 103
(k 7 14 0x2624a86527a2e4c494d4d41b48e8515492ce9e89e972888a493e246095524a313d152286545250a89462869ea3a4d493852a9a88809f4f463254b9051a5e98a5609549447ca6a224dc1cd310b953d1712508523a0c44e84d2543b9a21a246c55c8f06b2e44c4cb22211a29a4bca888d2a5251252dd09)
(br 88
(k 6 14 0x23ce924e27a9a8b70e91943a52b1362a44f84751121244c28a88a925b47485498e4d426c9d11a0a393b4ac5b9514444449f09aa22a482e952212638888ab2761452f0959914451d4f495)
(br 58
(k 7 18 0x111010ea198e8885916e2ba918814940771c4188c71029286d0b95242e45945c9a845c9d911534849520874942a4c713a11f276445252b20baa58ae90e274c2a2e4d4650832661cc94894a1e42421c4249b91f4bd2312f44cd10651253444688898e9e80ee8b88398e204549551c4ce88b8ca1b4688175172749ea620c713d5251124652c5c8a322e44c4087104d4c4688639172148909706d2261749e916274e9)
(k 8 19 0xc72349585989a9562dc4592f11126a749234f44088ea6215f31cb910f0c884d8a3266958b318e41c5ba7a514234b94447492a0cb13d5e4b48a304318e2e45791b1169585788d16e83a2227a599315740b35746d09b18e2dc918b34f445836a52a484ad1d25e59ca590f2262542688e8da4f4949a225247425e6fa3e25e9b86d11a1369884692a0daa58369494444448f9d225e87a2e04123a244b39a24f44bcb908b9251dc4588905d2549b08f936a1843d1749c2bc6594727627c2e94d24e9483d88f8a50d2958650b22245591748c22e5c91a09d8ba4a8731125b822e534a312a68a6a3a49d))))
(br 78
(br 116
(k 5 12 0xbb857a5e2b64689997215e5885796e8b82bd1759d070814944581bd0724222d2b)
(br 104
(k 8 23 0x94847897aae5cc8f91720e84897a3647448d0f2260f646c19e474a69290fe408751a651c9da56123425170de0cf28c4943f8f61bc15c8f43c1369192110649854a2624a4f84f81fca302e906c18d345cb588b92625e3d851a768395e0fe4942e9431a62521174948388b43ca907b46c8994a1460a528c8d91f34c14653441a0e9a8a913623e6f95614648c48cd315e27c2b9470de07f27c28c9328213e5786b0a31e42389aa4252c9785524e20e69a2e236679720ea4744386f95627c9d84fa5241cbf)
(br 135
(k 6 10 0x2424c45c92b0a49728b8a904c51d246a189895d4bcab90722e4a80a332ccf4bca4830a461892eea486545d25)
(k 8 21 0x1564845b840860434c775044fa2e2829d92b0854d50727a44c55d23524524bf0ab96e16e8b8a595e5541292a44a4cb12f33c2a53b4942bd1710e22e5188b4ac20e5494a19e24a9d9552522bc4291d2fc36828c83a4a4bc5b8cb226555211624d465095a1223c6591b091a4a51c9d91d2525749a92122e22cb711d25e2125b9234f4588b692118901bcb71628b92517405d07d1710e55d752ca22e9aa924244293d41c27c8b8494224a49332765ba2e2fc5dc979522150710744c4bd215549514d24623e48cae90912a978848ea4844946fa762469a85191641c27c27c2550710724ca30ce20e47825a9293b41c3688b1c62149b96e1a60fe4f95e20e0f2a692f42517175095214cf2e404484d96e51844a425642dc9545c5f84a9524ac11a215172829a8c49728385b93517e2e445ca92ce4ac4d5092429791319e47531))))
(br 74
(br 104
(k 6 16 0x19e494a30b291d50d0f0ab22e55d0918e24a424a9038946056c9893d24a5195649a1231c4d84f4930ea5489690a9786246d094852a5e5f4b29811295c4a893112655a5a2ba54a0e13b41c8488f24a1d46797e0ab4b51b)
(br 69
(k 8 18 0x4bc7494f24a24a51d09252252ae825e92a5a8b850d1d0ba96e0a94c4599964ac8faba2e40baaea7a27a4a52543c2a4498cb13b25a44cb717246c7491a256095a7a2baee27a3d821c9e92d1722dd5d4bcb28438b90f62dc8d028c23d17574a91560fe0fe8b96617e2acc712f14f45d2d12b25a67851d2b0a94bd3d05d19e24d214942dc2a42a53d15d2ac59965175490cf1352ac8b8c70974ac5988d25a1669e8b71b40a955484a5629424cb316e2ac4cc84a6a4851d11d25a23492867a7a1ac33d2b0449564b9c61722cc5585d2ee26ab288d3a511)
(br 55
(k 8 21 0x20e0b125c41c8d849a569e895af216e2cab68b1aba244b4a92888489d225e638839a608d41c9784b895a5a2428f89a8a1aaa5e49690706d5255d12b20e4682cc6716e4b43c9212369e883883a9219e9595225647ce3444988558b33a54f12944c38c3d9291312dd0f12f1074ec2ac2ad2d15123425cb30c72fc0f4b712d214154469528880baada33ccb2352b29294a4a23634d1d12d06d1252342dd2d1c647c74a2225a2929a89b07f2dca882e8b71b4574a906d16e268928a916246a0e0ba21441c3987f4b49d9a62228791d45c08528eaaa0e32c9784bca391b4f421c2a52f13e9583890731c51d174441d4318ab11145cb914713e2ba9792916e9288b92b4c509)
(br 142
(k 5 13 0x11f2ba0499522c51119610e979234ac8ba1244c87931)
(k 8 17 0x2569e8978348ba24c28c83911234a90a54b412e4f4e32ac4acb908d13d2a4b713e1261268889d9c65989782a53d16e88a4211124c548ab226638152468b31562150708d1b42345c96227c11a1629688541cb708d15d1629691f1725e42ad314bc2351b0c712d2ac5888516311a548548da25a5c85486d146a4a22292878494b708d16e24a968e31253a43a51f172152a4a2214616e4d4ab09f2cc1fcb112f1661fc589a623e19c2dc5b09f0c4498770a9162225712344b43a58b0f42441345b8fe34c548889622ea0e08d4450f1151708892f4b421459d2d25624645c1b5110718da14a6ab68256aea223a82dd172345b44512b12d2662fe5b89310a23eb693745c50c9694512b28694a22aa81524448d1964b459a565ac5f8ab16e1729781d4ab08d4a4c74944a447c2dd292342e846a5a988075162a18b34d4999672361262be25d2f0f608a4fa5610e0ce5598e889594f509)))))
(br 152
(k 1 0 0x0)
(br 158
(k 3 6 0x112458ab2668889f)
(br 146
(k 8 19 0xaf45c8d1562fc13e45c2ac5f8b3134458888888a61bc15ca092f0af1749d827c28c7f175111c4459521661e97105794945cd153448c3452928e1a2839170b315e116548549a624511051810ca31a68882a445c7713e888e34bcbe83b869a5e94894a962e8949112fc7110f0af45c2a51117720e20e2e82ea222cc4f8e222c68a9aae82e90715117128cd1022ace8882ba718e25f9134b411e549711c633c4d85e471893194b323453428e5791723eae87b0af4848983a9562fce929414910a1694d08a20e6886903a12d52468834aba1e94a19425e528e9296469210f2244b9)
(br 92
(k 8 21 0xd242a2e4489718e27c5582ca4d59d022ca325e2c55d444be8851b45e42fd1115d23e44c8d9592922228baaa4d52d0268dada88888b8b3134679231174acaa91353403f28c6d0888da4849aa9a1344489319410a8391b0a35348992321e68822c7516224c428973a411322c6523425a544a292745c9593728e234ab94d0df4ec5353521e50c08b4ac9f1c641c41c8f9262ac2c48384fa4213eb38e324e4b434d2b45c2ad434446784ad1148c22ce95b4a5)
(k 8 25 0x3a408541cd108fada1662ca1eca092f345071342ac598948838ba1b49699d02397b4bc4f9235e44bd67094a0ea791d10750c8f84bc6d2824750f236688e209a849a2e6889f0519a22cc4f9111fc58a0e38c8f9060534419a24b52902bd4d34496a2e8388ba220ee2691d55447425e68a9a22c468df2824b4aaa26322146979792aa2149694d4dc11645c276a69a233c718ba1a21e8252839a2104598b2aaa27c6d08ba9a17745ca319e48c7490f222268b10af9352a283a5aa494a164294ce842aaa02d8af5b44595517427c21c174a317eae8e223e7184990f4dc1c641c5d20c8984ad892222da9d965226674855241a85b9116142957d0b694a057a7623655852a2e1e45d0ab48d4916e26845caf92b18e4d42e89d838a5244c22ea483dada269a25450722296828d0f474468599d209195e2fc43d1d3445b8b111a328498344968e3226558650d12bca530a3a4468b116e3a88892925631c688ab1b489)))))))))
(br 90
(br 146
(br 108
(k 6 14 0x26d232542ce6599e12a8b89f1232dc1529188ea764a48b8cf13a0f66594303993226cb7054a2e4a4a189b13e59a9609527c8f88e99e5184fc8b9332dd13)
(br 131
(k 5 9 0x41a962c612a518d111a94828d2915e32c29aa611f26a8ba5e44c4ed33)
(br 78
(k 7 14 0x948ee1290bc27c2ae4aa6a3b89a8cb2044ac8b12334426d1f4240ab424d12bc44c4099d11627c4a8cf45c9d94908f13d11f48cd10ab2dc458658a30cb2dccf08b4ac16d1dcd108f16e0f665a6a1365788d4a40912dd4924e2345246945d0f)
(k 8 18 0x2a697848c23a9e8c60c63b89789a082b5a6a11a2464ac774a44f46918347c950b18b72a24bca189aa4621c954fc1043e88d0a34ac8f86911640812a659532924586b10e1960c625e2a8ee5b92b04a99646c8f92e12a544a32a412f2344587325c9495d1564742bca488528cd10af12a4bc51a2e2861c450c9989a861256cb84bd33246b0a3a1345c822c2e8870d65488f92708748c9f08345c11d2a5510e249c4ac252fa2a29492a3e891a9a12a2a24ad1d22e134a31332862ee878bb94727e959512462dca28a88a893f6a41a4651435145851d2a45ca7a88828c18c9e8714ac26a6a22211e65847a7a2a64ac475231dc1969794b0ab2144f48f11121c7d05199624647aca2668f95217215e9591a1462344f4b690a47cd114d2dd09))))
(br 142
(k 8 19 0x988aa84f53b4ac9189e8ad31ca590f0954c4544879a2246444a393b2629fa3e252898b70554d11068fa2e27a22e8f90909a847a7a879672ba54c9f83b9a24a89f0b08c11322b50909b48c3453b2360c4425170d29584f90f44c9d0ab0b2851a7a16e3b95d14347c9504fd434f48b4d412f1a4579466889f8af54c4bc5486580c603a38aa249ca32464cc954ac27a95a7e8886889a8d14ad090519a24cc41a2e6788b94315d045aba27c4e8a595a43821cad1965484d9469882b4a3246958aa85ba62899b20da2c24249b9522046390f2260c6554558b724628626a9e8a903193e12e9d93324627a67a5616e50d7913d14326648d2b31d1111f5b432d3711f43c0a94453d2565b432d6144c950b20aa860a56888c72548d9132da4dc4091245cb1)
(br 158
(k 8 26 0x22218c2c8772a65049989d24e44830529099836a3e06323ede8691820823685587b19623865a0e0d24d8b72c41048d11f2e4954443093109d84293e4bd2b04790915e4bd2b1112a44189f26649ccf0cf9474449591b24e8382c42c48328219e9984aa86152658b944459a3e3e82151b23e688638679523447503e89708b1465590711a51d1116e18e6e52f24e09b0952ac2cd3b116888b726e41c68a360a32568899e10730531224182224a68d14a49d031a622242556d2925345c8b09a2918889d29a913)
(k 8 22 0x1dcaa859088a2e1ecb2a928f881224a6941007728d4918e4491145d290ea019e609394ac5251f29a87a52584978b911f05194d274d11622546c88945c47c1162a45249533cb684d03449d2fa6796d0955742344d5945256f03b9122ae4ea52252a688f8da16e6ca1e12f43ca391f2c28ba62032c9488533c4a49d0da9891f1293450f28e4cc58a3625215297898a5650caa828caf3444a9331628489981357509f1964e91f0715543e85796212a2bcd14a44cd672962e497a0e0fa17219125658953166256a19291726342c5671f55515b41c3a88d09492a0418da28cb947cc28aaa0e2348900d22569989998316625d1f0d61c42892abe889252112c68fa28d4929a3651104ec8fa526344456f2ca56ca883ea8e4cd073a535))))
(br 142
(br 86
(br 113
(k 7 15 0x9f92b0458955ac9d89daba8f93724625e928d112d14715550c57c4d9568f895a6628e9f9372a612a61492a468482ac4fa6623e6892544c44c6c96e0b713a4bc45a4a5b49b93d1a21f5270a330a272d292b1395d45b898a9a29aaa89b8aaa3e608938d949517)
(br 108
(k 7 15 0x2fd3306593e0be499234ac57d6b0a1aaa48d7922e06d4e465a3e0b58b5a1e4289b23e2d6aa9162f6246329322a68ba6206455166449c9b28648c9d8b38308f25b8b26b45b41643187110f59d5127650c43cb757454c5b85b88a5f8a58b727648c498ba96716b43c458b38b72869f91f21c2dd1708b28ca90930b743c8f91744d25)
(br 143
(k 8 17 0x45ca30a3152a58bf1514ec12692a5e2ac0cb1fc9789793d266498a54ad1116219f2fc9e9661164bc9f8ab1624a84bd5514a2549f93e09293d1fd111334fc358d316648c5891731c4f4b089faaa27ec28ad88893e08b1fc49996222918adaae28aa184aa5e9584acb6af21262d64faaa2acb1069b0a5145895545c24618c5fa7e2ad254242be4bc4e8254aa9253428496560c52aba0874253f12521221297a2e09342452965155275590ab4f4d1044a6e4cca589ba5e31c24a91a222acaf8b144c2a44989f9434ed0f)
(k 7 26 0x27c27aaf92144c5596b16e4ec2ad2f2ba54c68854a4649c8b80cd2b1a22769293a46c21d430b71969b8af92516e4fc9191b22e50c9e9371fd331371a21362ae4dd3313351c97a562ac27c254689269185e52d2a24bd1742412612a958c72869991726e44832d3301fc1fd4311a43832c9f1436455f4ac5592f24616d4b4c74240b21b46144c05510a4f8c12422052b14a44c4e8c71f45cd172c498824c6889296e2ac9d8b128a2253d24245d0f))))
(br 82
(k 8 22 0x2ba8884784795e1fc5054b11123e43c444cf5844383d8e321e5f8352578521e48309f19e4a45f8c7644246548cf22e4d8718d92cc0bf444638b31c646c4446122e2a687ac24a4184948af13a43d91161152898d91f42ca0891f026848d6133ce0aa247cc8a224a48b8e32552511313219e0bf0c747c7198d4446c8ca2ac47c6c92909a44ca909306138c948cf09b3647d495790b112906f44444c87855a220e45f8a92ae3e88b91133c47c9d1b29283648ba4a1292a50f222152638b1166328822ba22208f84f87d33c1111a889175442548b86116687887872047d512a51122e26844c61061444e312b22e94a4a3888895722403baca9286785589a92533ca313548cbd93f47c4948f8929469480ee67a4a978e343c4988f12546c95854d2944cd1)
(br 136
(k 1 0 0x0)
(br 104
(k 6 15 0xfa2fd1f13e07f1368795512645c2bd1307b4244acbc9411230e687892a26087495090aa5493a21e36821219e929132bc33c4388d43c9d28a1b4549461524a83b88322e1f44a9091c6558b3)
(br 56
(k 1 1 0x93)
(br 70
(k 5 18 0x57a124f48791314609e95226c9d2dc2bc87a2e38d25194638c110f15e22c54913182988b116615e3e895)
(br 78
(br 146
(k 8 25 0x19e2649d96e9f95728e4dc9191f2364ac52d1725e0b745c4fc8b25e47d0f27a17e4ec55ccf29a2649191b0931b247c2145f99e23e9aa1e14b43d1713f4f4a90578ee48c8d88311e2fc8794622e4f827e6589196e28c8b8bf43c55d290a947c9d92a21e2bc2a51717e1ec4389713e28c22e17e6c8ca32c4796e05b9324a443895195431a689854837aae4ecc109a93d2521bd0f1164ec8b9561914d448c87a7e13417e9589521e13613e5842a4b0a7a4a90a4d5571232bc25433d2b0e315e919261434a44c93519e21c518c116e65813d2969faca548850ab2460934d50f2564a84fd2919ec78b21322fc2ac950a95ecae8a325e8fa1202152f21c9b15e33c2465493f47c1ccbf22e1ec49843d350ee10a47c29a42a125489315e45cab11f12323634c93913256ab93e10e44ccb0a94ec2a2548cb3647d)
(k 7 15 0x4dc32c164c126a584a6a1226e8d97504a52b13e2dc26c4f8a916ee295515513e152438b758455a120cb26e43c872522ac9693b46c3051725434d131120264b715e2ad75224b094d22e4bc6091b0609212544c84aa2e55ca0a1e55531))
(k 3 4 0x1612824a465))))))))
(br 146
(br 86
(br 113
(k 7 15 0x27c2da9093325e07925c5f86313b2ad274442ac9b2460a65b84bd2716e2924ec55846ac64ac5b146242274268952eac38c39b22764fc968d94dc91a2e27a12627c919524bc9386c96e11a48c2756d16eb8893a2e24e55a2609083da7a23e5fa762ac4f496a5e2da5ba2248c98a861531234b4873061d448ca994744c5b44f46305d2f627ca914b48d1f11f11348cab0b753509)
(k 8 21 0xa689f821c5144b9214bca924e104305130a925449c8b09f2cc4849f89ea5634c7f44455c6893a46d332822a641c9796525646d3b22e27e13e4bc9318e13924c4bd4b45c8d81a291ae28996504995287849afa14645c7f0d150428d3b02486128c2d85b454a96254932a21463a89d0c616d52d9b15631658cd30934bd0706310e10e4f9211322421ed3b12128c13690a2e1a62ac4ed3d2ee13b485832d615b51c9da7e48c104282908d6255171213064392628214927ea18f65f89189189f45c93921156898bd8a49521a68b9234bd1147c12a2644daea29a1962824d8a35454b09b14653d6709713627c5195231229a3f94108714127c9b88b1464c4a945c08b2a49f5b428d272861371215151727e0aa45d951234c445d672262fcb712312113e5b89baa6072ad8c3a4e4cca19650f69d84389f9260bf2762a9530bf514b713b5ac43d170c3a421fc4d8a911658ca88a327c59d23444d9))
(br 108
(k 4 9 0x13e12745cb31f4ae89d1461663287b)
(br 158
(k 3 3 0xfa27e4e913)
(br 153
(k 6 20 0xb283f83a95234c13557490b1a5e44f891969544634611f43a49791a29211e33c4fa423a54d0b698e48495a5a24694a221524e91b14713e37c4e92d27e47c97a2623e2fa8989529623c919c652909)
(br 148
(k 8 19 0x8ba3e4e85194b23443c1464bd0f0f22542cc2cc952348f92646c4e843c32846a222224a92627517111023457a8e43c9323eb69491a650d131170c588b946468a8a5e1514bd4d166498c892f2742ccbf0a393924cb894d038aa2549491a689a0e087a5e0eea58bf27647c9d10f44c5445445493a49847ca30ce1ec3891a688498b33a444c48c4fa222223f88992e46c3045f81c55144c5252f41c116499130a927497a1e3e8b682fc9f25e5942ea221824e85791a14d54c5f91123e59428c8d16345c4fa6a50c8d99e52909)
(br 143
(k 8 25 0xcd94a0d213a5292627ca0820e5289f274598e91f40ad94a41a0e34c59883a765ac748fe2ee2951345c8785493548c849110485111212ee28227c359268b84f8ba5941728393512e4e90f294445235b41fc950598d32462825e49189f2f65acc4a962547491345d2d11112744ce311133c0545110c23e9434bc269651c619e2e88b8fe0fe45c7197912627c9a9652a25192d13a11126a8b897a8e4ecb5a0e07d33c599630871fcbf12d48ca585185f92144459a1e3a48d94a4255d0930b318e3449a91105058b146839710c64442b64fd1128e898d121e4d49311738ca50af2222e46390726a424718994bc2bc7509f1822bc518cb27426ccf0953a48d)
(k 7 25 0x6118c55846a2e226235110ea22e4e889a920cab284bd175741d4a78bf08f45ca184fa5e25e9194b4b42ca918a301f5230ba54a9a24e8b83eada165091b1a594752a41d450d6525450c3a47d22c4f80fe4a88b10e5d45f8e90a911d5d28a5042fc9f31a5b55104f8fa30a222ca2cab795726abe857842aca4685f92f13e4852d0558549363052f0fa156918a3274cf23641ca5)))))))
(br 158
(k 6 23 0x4a84f8b32c43a88498e515111a21094ace34b49b9311111c628a58a4249c1552c511133514a392312a195132b42764bc8b15a3445492d20e4244a92347c4ac83a522229a8cf11f2124e8898952464a49a90920e8d90f)
(br 148
(k 5 22 0x8b826e47c8911e1c43b95e184838c72943688897e1fc45c9d16e2a5490ca4d43a88d)
(br 103
(k 1 0 0x0)
(br 108
(k 1 0 0x0)
(br 86
(br 150
(br 113
(k 6 15 0x4e44bc31697b3229e4ad4d12b564a08acada272baa2e2dc2355703aa46555430bc9171555b56725e88888a4217545d27)
(br 143
(k 7 19 0x85505131390770aa296b681141bb2a242988bb9952daaa92a838b697930a584aaa122aa4bc4f8d330a899410b112f07f1a62f84912f6fc98869a12c28909162f24c48d1071d44bd5510944c850a3185177544564d129227227d2f0b9292588acaaa2245244a8ea0ea90a0e25645913294212978b124225e89a8a8b89f845a4246d6505149325e31cac89513a1fd09098a123a96514a54523)
(k 8 17 0x898b082ce4f9550ea31c4a93b4ac4cd212c42e52f12f27e224a89532aa8983e9d28889d0254931462150700c2a4a8e135070be56cb31394dc74859a260e623c4f8870fe214c712b2261a644d6d2c24bc74895ab64851108529a20e4f9090ba10a2287492a0ee3a82746f88b1cc5449f1112561a68394a10a254890c490727c44884aa6aa92616144c9795b34a3a415634d7f1854fc478a8a5e10aaaa0e4dc2e42dd55424b102c56126e555132625b4a48889a64ad454cd1705d5092c46894911145cb291b11144d23)))
(k 5 11 0x854841462bc2969c8a34bd170ea1fc5148d2ca8f89d))
(k 6 16 0x18e18e558870ea24c54a3e1a213527cb906f15615e6885293a31c0892ee458ae234378ab18e5c8a947c0b92ee51a3e26c5b8fe1123a8529410da1f44cc579a22dc4e9268b8e9))))))))))))
(br 103
(br 134
(br 136
(br 102
(br 91
(k 8 18 0x12506f15f1369f8bf1565cd3309346490899a8e53c24a9988106353c2c4b08810b91a3475514fc0443a92a3644fc588d9172172298811452424c84aa5a2ae378a793f494135415944fc53c5894e9e8584538ca1269e94f172a3a4613d2ae60c539464cc14e39aee2ae4cd6f17b51c2aed1a460951721cc55cab2b69981cd732642d52301185a8e69195b29c0e25a8c69fa3606b0a6538a30c6162bc84a96a276928a486922c0c6518f624a498458528b908b2656516524c6089b1629985a8b392a56c27e9198f28e56ca7147494266b395b2e628c8b4752700e234956a08348de08112ad29191369183496516c254b28810752d45189b62409a2d43c86d264114950cc2041b43c936588a393b1ed17)
(br 140
(k 7 16 0x9a8229621a41c4791330b9162229792641f42504f8470831b423c63146588710b12642e44c9762fc750bf1770751329a8792e45506304191e1fc5193e1b4650228a71e41541a9322e4c10831771344cc711165282ac1dc9714629c710a709a5883887b3120e28e8348fa18c6c9160fa1a45247527c11e2464c88a0ea2d9a50991c4b908f2ee20c236388ee27c5888b294b5)
(br 147
(k 8 18 0xbe96a4b48e96534a16a928c10ca09a52822c4c8852e46085f9462941eca70a32665a91d0971c65885f8a71624d848c6314e3044d85a94638d8f0bc1fc4182c49f12a099164254c128c214a70652942c4395e418cb506092a29c5a8aa06948c1d45d45aaa2495792e42645c87184c9725384c94a182518518d92d43044f8fe0fe2e4b10a51622e45a85a9b231b4a22825cb113e29c5f83191b0f65a84287907b2d4550fe26c528b627e22c2e53314e27e58a4206d2e40eac490224c2ac8b0b21892e4a70a8a3a6249514a26c71)
(br 77
(k 7 17 0x95a3a15c04d46c8125622c2424189587b08b46c4d1cb494992fc4ccab14e27e1e41a83a8a746c2652b28a11e52962146294928368b112a4c85194e2ac1c54113e918b58ad82da6a294b114e1545182d8ca4944289545c26a4c820a720a558c9a85889214a2d92515145c43a9211628c329490f22141c85d10227c2d82d97e2465d8b11646541e44c8a4a824e45894a5f44b49993f2beb289c95145c545255e4c1)
(br 154
(k 8 18 0x4948f96a14147cb91c4505631623049685c8c116a16a8f833aae14750499ae629e5fa5629e05b1fd731568b89c84c97228c5396146c292264711c64f43b89309907d1411d4428450ae4584c8b20f63697216a238bf18227c588720530ee38c7113e29c608b117e4381b25949513e304538590d909a164bf04d1f4990ab1064945a8a51822ec811d22a214e6c8e20b193e16c1eca7072594388a22d44289909a36458c4c8b193e0ec2785907f63c5446d07b1563b8458e23a9722a89694711b5dc27d8b32e5bc8e95f0b10b957c51cb54ac505252ce2369f874851a724fd4f09f1463a42d4711022ec2d4bf0e92951f05930e4e424c6f45c63)
(k 7 20 0xb10fa5e42d8a50b10fa294bb0c1254438a784a94a5f82d97204b8d25dc4384c87b2ee3a84c91e5a83da8a0b49285c88f1142643d8ab2ec1d4930b52542544c9460871a42c84a8e312b1dc9909912a3a8794741765249c8691dc4a94a09185e5a8530451943687914a264a71c448c2565f9462c42564c9720b92ee95851a3a2941a4ab24238895aae27226422cb947d5f))))))
(br 90
(br 88
(k 8 19 0x1511824fc204890890da228228cb2542945b13e112254418cb0528821f54913926648c2244f8955e446c518ab8a353c2789fac23065f87b525271b23189904fc2241d84490631a925fc4cca70be19729c21d490e48113201c8f628c7d1321d41586327c28ccb0a49463044486087b29c4c8cb1b428c3189711e2644d46409e97e4cc7346c29c6b1321121763e85283985f1f44d05f1942fa8dab647824e3e86f23c23c7332c15623c918a712e8d94608e8921b4890ca32c9f83488627c2fe3e86b0e629458c4fccb1948f12a265512a44fc1b421ca917315e46cad94645c3d9121120d2518d61464285486a22e2944113232c22443848c8926640863196328bf0991122943191e04386610c2bc658c69187b254b7)
(br 95
(k 7 16 0x4ac318ba92b08f4fca395205f2a55104586327653d3307b57c4cd5111d28d1f0a089993e28c8e9528d85187b23e1544705ac8347c265331334ac28d1b4641128d93512a4749296e0f605458929a2e46911e1024b88a2645282296127da504f89520d1d09523a114a685849949427d4907b2e5790810f62941949f16d27)
(br 81
(k 8 17 0x5648e82244aa3a12a3d8d918c18c40a320850d29394927acd83e88127c225411321120fa2951723e051d5d0c49ca3a15c6584089a912a0aa2364584218539163484181f51f1a4428d927c36422d1d2a20943999b15127c1a46749c2c29d89da3e4ac9c827d1f2ce45d35464710428e20e22760e2246b395917c9eaa28e89585e2c222d4d13b58c5643a8892ae59ca493d504282a8895a6a51493817d234743304aaa20e28e8a8a4e2b8a08538ea2ea4747d0870ea2053d1512541d44d02fa3a44a360430d23e87527ca9046ca791724e24ebcab60d24649e93528aa491229c2241a49548c53c2253b1ecb7)
(k 8 19 0x1525441cd1f13b46458d1b1192a22bd231232dc10222c9594e2ee54829d3f23c2a49f091a3236430a5cd1f2c246432d2b123364711231412a44d56415292802e548b75841529993d6346242d07d16e42a4618948c48c1c53f2be8e97746455d2b26ab390e49c4e4ba81751c4998eea88551064ac49c958832ce448a926459c15cb38832645baee0399328eab21323645b9591ec22e9a9270a8932ba93e26a167155510fa5e4ac8449b240815c0ae1ed7718c5108a2dc91854a3a9e83d8a913208eaea3e8e207b14e939120712c6be91d564268d90c24f427a3583184d4ccb71a495))))
(br 82
(br 116
(k 5 10 0x2ba2a42fc418532c44c85494f1469285894e0c64582a5332dc2c4af)
(k 8 24 0xa948411427c22ca9484484934cc2362544f8428f254ac60aa4181e44a956282498908952dc4fa46093256908fe0a7a424d48c879594a892e2425d82242da27c652c62042689b20c1a41f82b63fa2e4ac91ace0f2c884d0690ca548fa5183c8c216c2324d4448fa08328c4aa2e5786f14e4cc27e0faa486f05b46c4a9524783086f2664b88b84b89a29c998939062e4850a30da25c4a86f2ecb10951062ec46c9392b13e5c8a32fc64c9284b49b13e0cd3304d06f2a49c847a322d62ae9992b2fc3c82a48c93b2c42c48314632825645d3b2c42c51d09222c7d6445244aaa225646c8f88e8a4a825e426c5254126ab294623226658c4cc2148f1354909b28c23c650a356c12b48c4329c5440f2a88fa1249d9060a948c952c5831720a8a9a1629390658c49d3315d4ac43828d2757c26c9588716c09ac683e84a8c228c2698d26c428b28a90f26d43e96291828d2b13320cbf59cc1))
(br 56
(k 1 1 0xd9)
(br 108
(k 5 12 0x24e5443c87f08f2d621c9995232c9284c97622c1e4a314e15222cb9)
(br 96
(k 8 18 0x27a22c3792b23618cc0818d3d1f45c84cd3515445c95ace065184b686710a5882b8b12a41762c454a4627e4ad330478bf2a44f87b55c27a99a6a1625b8398958734fc4f46315148d1b0a70f627c26cbf1762c51f21c9384744f8b148c3789292b2fc7186553924a17d32a4d8fa6049e84117227249c6553d154306be93d2eaa8af20a228cb989eaea1bc0cd670ba2c5630a70de22c8705c88e1623786511b21c1544dae610e5fa6a0e32664c8870de24c0a22ae4990e2c451a3a5483b88b10245c15c9923a2c44396e178b283eaa2184256919731a306648d271e418c9a8b70f4448b10af96e1fc625451941172bc48cb75d45c8a71bc24e3f88d96e18cbf0a48b2055694892c62721e4154895e4174b911c45)
(k 7 18 0x2e89a91709b07d1bca90ce0fa5d8972b20b4208b18e32462bc29c9701bd630e6514a94d42f24e2dc3f81947f10a1a4938bf13325c4505d8a92643084ca8a24e8e827e398972a4a7484b10b184516e11c4f8b14d415e9a82292e1f42ac8b18c09a4c84b93e2c411445c8b2dda505788abc825c4549c06f2a227ab28750bc4483358ca90fe1232dc4aca924e1141d44ac6924e45893a4a909720bf10a5885892e1d22ec9b13e4944aca716e22c87)))))))
(br 142
(br 102
(br 91
(k 7 15 0x1952709543ca091708614654c5301c45354c770534cc1d24aa4608962426453879155664a0a362464cd250595a448d5927242845c770a72ca1746d0c614e3a4950ea4983b86313949424e214a70a5494ac92a236a081dc8914a1b43a96a24a2e88d83b8ab4cc9d8a30854dc4ed2708913a5452303b8e23a44283392a22493265570bb0f628c5a88b36429c1cd5b0c61ac5289d11e26cb1)
(k 8 25 0x2949b28a49423609326d510ee4c88508a274af8690ba51c3882c24c8e926c1324d939544a50af94a4f84189b28c14a594519363198228e06f47c9b2fc544ab09b2c447c46c3d92b24a3b88f11f28cb504284fa826093b1164ac11213a4c8b155d3316a28c5651705a9122c426c990a34ec9ca3609b11e47c4cd2b26525099364294e94d44cc4e4c10389325a91708513a3048f89313e2d4388d949430455c9312b47c6c94e0952d43c9561824dcb1054cb51822c4850b648d1b49c28c27e24d3515729455c770a54e455c8ba76608ab06d3464dcbb0a52d519))
(br 90
(br 88
(k 7 13 0xbe27c548a71061525181d85f1063184cd1b25424e8d84a91a0e44c826ab0941214a89592a48c8194a908216421cbf09523c5284282f10e2bc892dd570af0428da27616c849522f820d3b15e365b15341042464a96e25628c630b709529c18ca349c29c4388f13a265190a707323c0be2124fc8f1948509f9475344a9371f4a932c13e21423423a3e05b225091b4658af089254c1)
(br 95
(k 6 14 0x4c9822322dd7f04d4d9264a8909045952144750fa3044e4d1494264264830be3656d03a8992148fa6e0ee4a854c8d96e14a274aca4e0beaf82369d8bea88938519524a88313746469)
(br 81
(k 8 17 0x5789d23432d5716e0cb59cba9392642124ea4a16e2bc7503899616e32c8d952056578d9095161554996c43964ec2b23e528448af10a1092dc8c9391a4232388ea3640e225465883554990d111e20ca50892364e4a68d14f44508d0690a932c8da4600c49c918964645543184692a2ecb7042a7a28e1125baae494751470b70b71a263c4b1a48c87564411a5784690a272658d94d4464258892462aa5b932147144428d913a22427c928ea1a23657116e1552e62591b06e05446865a460c65b855d2329a4958111b3446915516e1649a91913e2a465883265750878aba362595311a08712c8da8e27a34434a7215e2143a8d90542149e89d15e47c6c89926e9186c96eac8be2ce24a55d2b17514755cc8ae6069212a886116956cbc8a558446c4e44a8832beb98a9196494ab801634aa25e447c578c12256160c4ac308658ea365590af23e364d10d911234406921c8d282d28954f57d)
(k 8 17 0x5642dd5707b2348f88f04e8d2658658ba9374f4449522a22349b9790c292857982039a364486111b17932c46c51d531cc0d2234cb232918831b2344464c14f4196548751064e46c8715646b17313f48c5d85587322441844a6615e9b80c47118432d592643043a838932091a4a4ec6c94d2b2b391e4e43d847a361353044b8a94f43042249908b075564710c62a22248791b0822349e9525b81948b0971b223e2c24ac6d265590821f4274388ee0fa9e86332c11e2dc8d19647c0c20c26593b5448f838ab22249910a4a90e1061dc5b9392b247ca5))))
(br 108
(k 5 14 0x9d1992da29c57414e398930f64eaae484234b12dc1c4bb16d2fc2dca3054cb726a5f8a74944d539)
(br 116
(k 7 14 0x14a13347cbe899a4646cb108d13b11a5885892a132494a54fc17d3704fc9d0ab93a998b9a6e5489989b2545189994a22c5796e13324a5493d0529352a49995f5944944191926a8f97e12a2765053f10a12a5884dc8512a4e89f8998a7594a50549354cc274528952dcc797d0b726a848a710948ca0aae15d5144593b27a2ba9f94147cc10499462fc1dc4fc4e9821828f8219191529b94a29cd1)
(br 104
(k 7 18 0x13221c2d88f97e5343b84c9522bc264194a313b2fd1b0bf1d423e4c87111e27e22d391260a928c2ae594514644c84704987721c830de23e5f8bf8bf23e28c34b226085fa3623eac857a425284e4a324a1e42748f97e5584c8bf03390e608710f65643c9211465d854860cad8a52668f847ca31994f492a760a508917c9b935212518a8a4a4998224a55851a365648d)
(br 96
(br 74
(k 7 17 0x14e2ba4c8a295d262b08ae93d46c1bd350930934ec5384990e47c0ee4399612359c4e8b127a1e55715713a2284d4511c459caaa6e51533026d231264f4a715d2d2b0aea2ea23e999274e40ba2347716211a6581ec8726e4c84c8e329c2ba58a7208913a9192723e4f4ba93924d9501c47b2562b6554ba93f63d733362c24c4ada1e1262bc6f10616e9b91b45c1320995d46590e26c5faa22ca26826c4d4dc3889189b92b59c388c227525)
(k 8 18 0xd49b830627c890c259426926302578cb11432c5189a912438a88f24f44d41dc4cca913e9e92516e2bc5507104cca0973664bfaaea880e22a5511062a2348fa47ca31390e45f8418388a928c8c89a11f2fc46567594a50a5054854a3e528fa1644f96207d082588b4aca4f4988710b22244390a08a11228c1a42888d09b28d2559c4ac51aaa0b48d24252526a2085b81a9462e85b8512144d41231a4590d09522e90a0d41a5411469e8b384fad22a4a515114624a9385d27a43c22d175d42a420c9914624e20c9293e05d2ec6f09b93b1468d842a4e5b83b8691461044f84d9525297e08d8da2a53513e1342a4a52c49d))
(k 7 18 0x5294614658429d2712a4e42a53308f0a329c4aa462bc2bc9993b45cb70a0a4612a09d17c45c5b8632562245f89a2541cca70752ac48d3b2a48508b8a72344e86d28c12a9189913e14c5195e8d85285d92a8f85349b1761510624c92a1640ca3f8a705d26c5749f8a71214cc0bd5113a4a95201496129c2987d08f2742dd092a48504dc5310a46884899274af08d95213c2a46528c282468c62124e420d1907d2a4318a327ccb)))))))
(br 139
(br 141
(br 102
(k 7 15 0x14120409b7154126a4c84c9822626284494a26a5883b8a08770772044f9a94d467d4f0770b726a4088a13e2045d06d13e5885654f1121dc6919f10a13e3b8d497360c14d5908526ca552453c2eaa7b4629e28c5314f1944f828d652aa4c4a88a89235045553509f16d730ee16e99a7614a1363c828826cb72542dc6f0731dc9909914a5389f06f26a29c4f9272e42e41363b89f264ab0b90c1294c50692c52d)
(br 88
(k 8 17 0x11e5a8468b518a518530e60a32344488f18c29c628892144e49a89d25421423c628a70ca26c95a9a0af4d5092a415ed48650af14662862a9a214c0935212b28a48bd95211e6292714d5441945382ad6129e4a852523314524b09631155cd3b17242806b5fc8f0ca2752314e1cc5b0c526c958a3831aa61814ad631375cc0ca29c8128c2995eac93304d9232bc15ec79790b656c890691331bc2541ac890af26d230628893045a8af16d4913b1942541bc585230b6448b08ca13507f594890ca4e59721428d2b60c2dc4787b0e6136368630af21427c629464cc60a5a18a06b1469d83290a5489b25a27c4a8398969366082c69189fae654c5193614caf04c853214198ab0f2073254690af234152468b6b089d84e4af276b096a0812344d4954ad91)
(k 8 16 0x5653517226c54c428a916a318731820535152ca4686893a2044a8578918548c6a08a531559132304792661352465790f15210f2469a90a13e16aa0a7615e4d565052a822469a98a18a0af12a6291a1e4524811322822c24689f2925944d94aac82bd4104d4af31495ab23063056567c15e0e26291a54cb29831323059115907111211c349272d4628578a0ab252840b2210a469a20a53444ca5a09b314264d129259427c4689d0d129c2d4ab1525945b83125792d234448a9315355d4a3)))
(br 146
(k 7 15 0x2ac215350c52dc1529a9672ba4c4c11350c24c84e4c129449c544304af18a1712bcd1176418a0895aa2264a2a462563145496f2d649ca9a1e2925049a97914d26a5a8a48c12f29c8a498a28259453d3b2a4234b4824a7268826c469822144a8b52656709a98a5944d4d116a26e5485a932ba9460ee2da9a88508f4acb913514916526493a9e13224d970a890f25a49c690a9a829c89a8771264c94a0bc89ab285923e14a5054926c47c651354accd)
(br 156
(k 8 18 0x2543996a5643f88b25a24c5388f8551625c8a51a21e431a5c84a8b95441c843cb914e27c9b8a5224214b10b11e45a99a126578a086694a2345042248d24e1472bca8a6a0af27ca0a3e13ea494d2d42245a83e9351b42accd2b204e295470a509a2e85911a21214ea884189b1a43c94506310626c5a95e214812c4544504a50a688924c5291a14a2e85cc8d282c48a08890ba535350348851b49a81514a4b457962629461461ac5341165048d28c4a98a04d9024b55304496a23c57ae6254b11c616a998295592e44ec9693513b2c413658a926696e10f4d411e9a8a55cc9b84a8419734d4529411634dca30b98539069a90f26e51428a9b8d79376448783687d5cc2bc8f909655710c52123484188f93623c5c4a713e254a513707b5cc9da9a276a08232a490623eb18d78de50487b065882e2a496217316d3511f50438c8f94729e2f2a99631bc29537334c1)
(k 8 19 0xb511a1942a53b15e1b4b104d26c2765889b1643887705295e11a2c45cc931e499842858a9224c2341d53b1c4294af28cc5091ab21dcb90c48aaad29a8b294a12611a2bc9514e106cf8aa8d2262bf8a0935524524a0a5a26a8f84984ca6aba9461732944c85792a4c42548d1e42eabf9892b65244d4aa842b1247d812ba2cacf9950538b65284a95e09d90ab38af1f427c0ec27c8316c13e4190a14a538af08526a524a392ac18a0836aca60c692c410627c3e88f09f1525288d12a588a3096962545630e2c889592313e14151452909266b289584dd47312cc9414ec4246908367c214478b526a2bc3984f8f618a279415242d41f42dc4d16a11a6295e2742944d4ba91a4985793714e5885aa9251a9a608cd))))
(br 145
(br 88
(br 116
(k 5 11 0x4cc4e89909f4243e97d13d2142149691a1332754d08314d1463e8a72ca564a504289d2a541)
(br 141
(br 101
(k 7 15 0x13f594b89410a327eab90f054d4926c6a4b6ac2cb865d3f26a5058f16118c2b2a3963232c589fa6e2a65fd3d09a8b6aae2daa68b6a829f8ab9461352129f94121e4558f5cc0fa548a716e2ae5784d9462784fc9d0ca51c14651c9d5fc9f)
(k 8 21 0x8930426c4b49f91e182298b619c4b4b71460c105491e21c4498a1d44a89d06f3344b8b552425cab03f89e27c2945a83e8a52ca164a913609b11e548893154928c338518548e62744d82949b1b45c89509518cb70c112a968d209d1a45a89526a4c85b8810c116e4549b0970c126c5392a1464f8530ce2ac12a9f932578518138a392725acb8d61142249510f24e2ada313527ab985cca3112152298539561564a862853862a12548d62782555315329c4790214a18a558086538d62bc3f9521142a44f17304c1125b854956152224a708a11a278e614a1f4438ab1b45c8358ab2553f1090971462bd8b04ab169e89ea6e0af0fa224a48c11ac298849330fa455a31722554f18c0fe3e89500b28e2f8a727c85))
(br 101
(br 166
(k 7 17 0x4d82d49d2042045a8fa09916a328478af13251c5386b0de28ca28fa548584a92920fa4e92708e1142787f0da42810c850085992a48f1762dc418af18c51c4c899a4e4648493e08c93e4197228e5e48c8209330f25143eac22641ac5847d11e2b22e9192a4264b92824681e453a8a2d42d55929214e1bc428ac8825485a8d22e4c5)
(k 8 22 0x5480f25058931429c9509526418a4083a18a1b8c493a1444f93605aab2b982a5734242c859d735044dc5cc4fa825b43e9095e45e565062a125049b19451c8a93f26e1530c512ac48c15e4b6909514205354ac6744c8bcaea234538b51093051908d043a922748cab25144fc379522b20ca095564ba9210522d5451596a4be9715e42545926460d6d13f1a41529a8fa05211e4fca908c93a4f88cae254c2a45b9b217627d471369980d6548b55643e81f421cb51ad872660a44f83e9b20521ac6c92a5382343e85916a0d66289f9355cca9163266b6a822da4655d58426c20c55ca49732765849e95f2a2ae8628a913c08c9559c07f2a5670a4254aeaa615d05326c8328229c26ca90269f85489b15d25463023a3209d0a47f13618c5493e136304a48852e62122e84fa3223214e4d826d3316cc502e9829e90207f0951942cac22662e87d3656b))
(k 8 20 0x2744b46c94e11e2e610a358af55c4495206b29c628af1125ac4e9020d929c1a4428da08555c8128c15e409360af1363586d1522749509511e424bb0548cd1bc2244796a2e4b085792a18a848c608f212428bb13228c3489b14e0b51a42c83489b27a5d45a89a4d43149e90aa485189b1525784185927c21c5188505b10a2924784394e5488312b26a214ae94d29210ac19671b4152478bb1469d8b28a709a9689687d2824d4548b225a3189688527c51426485254204464b513229231941212102ae84691947ca384a80b9365484d93e578a68b8a6616e292628a4952a096525a34aae14a2a40855143e93d1ac8f8579335cc2dd472ba4a81d8b28850fa4a97129a18c310a90fa4d4a69710cd1645b1470d6574106428a4a5a4d4a712a3680da4489b13a2943ea925043145395226469584c1))))
(br 154
(br 70
(k 8 20 0x2542d5251252a46584389913a2944088f952595590b4a4a2dc9b8892b25c8429a22121dc428cb1522d22a49503eb125c8b2a3260803ba4a32cbb16eb385398a4548f90e2e5910254b52dc16c4a8853048d91f0d627816c4298232c5b81856718a4a91f1741612a4cb13f32e49c9ba3612617429ccb0d116ab489da3221d4d4f45643b8c509585c52555c8d9722a4ac8224c12645385789599647c2696a4a9150a70872d53d5d415ea891913218ab28499190934244c98232c528494d123627a658872a41326591b109494b693b2d42a46592b0cb55c5452547c424409191528a9460425652dc3e95223c14c4789325627cb91090fa3f89b12a2642e43e94a0775441551f25c9685c8971324285494e152688608d128ce906593216a4a8a317253cd9)
(br 58
(k 7 14 0x11429d651720b7172b38cd10a10a28c4cacaab85c86614613132cb51724f4668d150405a9461724aaa2b384cb063648f831426ca313a548ab97212a6caca9282bc6594627a5c93e2f609e12a31a6e26ec787709d98a5050f24e26e50492a7e1575cc9eaa61463446693e8d82d53d1a224a4f89e98a15154c21d2559caca9a0a52e4e9)
(br 64
(k 7 20 0x688999511a260851a362b23584c99a2ce9288da7a1964ac5941c451919132153132a89150c1594b755c4252559c8d8518b518aba83b933196182b292a4f41c42ae2ca92668ab92536445125065196334528a91a236462aca19618ab28579824f46c93354c5645955124e282a999717343d1b15c2929e84c88a36499a9a2ae0a34252502a96a4783b8ab15e8d85195232c6c84499a4f8e9)
(k 8 18 0xc11513342553313a2a4564d908734410a1dc999820da4e8a91652e4688d915c32d1f019aa267cb396a0a91633053f0c15aca695923628c6884391e12a2e4cb27c3041348716e564544a329a46c4942e5651651466094d15c304494a917346c5c88927c27c30442aa66694a1323046c8134b507f304254d913aba85c843919304494254328b5304990b532d670299324ac8c8d90c627c5945c9821322e91b3344502e5652945485719608a5b9d21a231432c8f96a22a47ca488dab22364489928c264cd1d2a093d))))
(br 160
(br 64
(k 8 21 0xa684398216e6686685aa9a157212b39930b1a7abf8a319a514c10b71c57b17b19ae0829a9b88f94e609092b2a8859c84982b68ac8a91461e45fccd0988a30cd5fc5393713359d5730490b122ca10ea684385256719a4dd573044dd3d2b2b58608cd26406328cb527a0a721c9092b1a54f4c532c51c6685aab20993356515945422a2d49d8a72e6bd97f15343c6594f4f432a4c4669825643894d314214668539522bc4ca428d819a19a345675a459cc51a4b6979098965292b38c52a4594994942dce9)
(k 8 17 0xb506095215228c4c84d96eb394a13e16e52ab22ce194790b72e421c28ca931414a0ee2651b2e4c489f14632d2127a1527485c99a0a5304628bb0d2182152628af1321822d4628d2519590ea1e49093d1d26885a93d14a132ac8b913b18247c5d84990923e5187917201ad1b2d6bd8de5848f8cb4f4a9024c3a972b289b03b8ea1948f8cb34a304a910a0b95946592d146319d209d4940c21f44c89d14a2ad8328c47cb516d1513a5672b24f44d93e1591e41e4b710e16a4f4cb24a62854821c891522e4c114746c1e55913213624c46c8523e518e93448d))
(br 82
(k 8 18 0x10a6086295110a10a24a34a2a26ca30f2145344928a72922a4234349712e4e90b948411a5a83b8b52dc2044694e3442e4990b51a25185c8d127c8f85c9d2ac8564628cd55c4b490a3630492aa613224a29a0c229c29d495842dc54951292928690a7464c110ab38b0ab246c3048d9252e40a946cb948406913660a921024c853c811329284a91227ccd13b0a698221496ace2ac57889172564909a20b92e224a2891a18228c450d11a4538cd2b22642a4b73a565)
(k 8 18 0xa7a3227c28d090584848e2518770693041a53d2d410a424a30b54f4a90870c128c9d0ab98224c8d8609090c159ca3344266608f2256236174851965c84084fc9da4a5c85ca9e126848a7146344609d209714e28c28ccb0659529e8d12d45848a9852ea1943a88510e2a49d0f229e2bc688b516e32cb956432c3c8a31a26c89984994e0de2ac5393a2bc2e4b504ea66608a324a182564929a26282ed6709d09f2d57507713e28ca284d6442745d0b51465484e9a21823c92109f2e42d4d9121153334428a91a20661523496a1470cd7908513f2d46693e1d28f83484fcb754cd90428a323e46cb512a16e2d48f9b22e48d08d99a28a74865232234548d10a93656556499)))))
(br 172
(k 7 22 0x14a1a2132588bb4ac6c89597223666826454a8e8f83a49591b17213aa88b71d4264588ca45452a820bf1722ec518cb12a54820c992c46c847ce93442c45f8b9214294470a51c4668b74ec19a8f84f94a1d2959091a23645889d4d447c459452ba4ec6894f2624548c93f11e534c516a23487927)
(br 154
(k 8 22 0x13f49499851a4e2644ccb70b12be2bc8f8a315f16c28c5790623e50499ae61465f88f957051a3e4ad6d32a4b455d09274c10609464cc8f8873442e43a88105c93e64420cd10bf54c5389295e2dc4cca78b2a3e464c12942647b2820ee2545042822a95e116428a505325647c4ad4129a548958a7a3e9297215e4c847cb911e294a71463444ac1844a96d05f224af1522945c85ca7a23eb288330429c9d8a309a14a4991f4dc1728f96b14e282609960932e42148f13627a5393b08f32c96a6625a5b91a748b5045a36102a09770a5266a395f2ce236928a716a1d2a783a54f28e9585ca6e4c4264594b91464944e8a71562ec5a8c547c8c9271626690f)
(br 157
(k 7 21 0x952bc4e8a91564cc4945945f9331463445448c84651f2921fd65236608608d229ab894a1965b899919204e90c10c124a4c4ae9464acc50a504a98222c6897d2a44694d1962ac5d8b72646c8af8a691a13e234a92e424a5299a0c232c15d2348cae2534b583fa6614a548fa49c628b7095172334a684b2644cc6f2c45a82ca4551f2343f846a362c424a4b56b3425548a9372364e892a562d4628b714a43d41)
(br 160
(k 6 21 0x2fa1472349595528a1524288f93d5acbe9722045b8bf3a4234d101265c8b295e28cca8b73a48d2aa2649298228e204b112124a2e45b9371254ac8d8b13345ac9598a2d45290f)
(k 8 21 0x1824b418a2c53927a4c57d0a70f25b85ba664fc8d90f26e2e2d08304578b72922549e93f314930494c549c494a293112b3145baae25649c58a6605f902174b9a569f895a6e43c8d8b55341332fa4dd5724249458858a92a691f23652808a996749215345897d4cc304588c788a9332e6be8a529e14a9ba9a9591f21e46d770c123e3645c8be9623345a8a52640a553d3324255c988498b731e4b5370a696e18a929732669390f23eb2846ca48d91264b5532624544b48daae53c8f95f21e49d6b0a915e23e518bf16e4e49985b8a711f2344249d2c449c5497d1a22346c8b91a43a47512723e2c47485891a3446c90233463c578a9a4e59c9893f1272a45152b0c12c45b93331424a9584ac8d31e4dcb99492ca74921534304958e925a1628f8d11b22e46693246c5a82a4a997b2be454a2aca4cc958b98af26ea68b729547)))))))))
(br 132
(br 98
(br 88
(k 6 14 0x608b726a0cb48c8f8aea5e14147d3d0cb28a47c55d6d2ba94865aaa17d25e659412528a8b19292a610a9f9552468d84ac851512525ac8c93d25e658428ae996624b5a1e18f32c2bd3746d352a447c46d1545c4692d)
(br 139
(k 6 12 0x4b4c1232b091a46cac95512f12d4dc12f2bc8d4c42751912b52d3505d2aa4bc9aa7214626a97a2a2565b411a9b95b12f3052d2625544dc96a2a2628d89ca6a0ee4dc548b752d29)
(br 104
(k 8 18 0xaf14e9e90a23c4e92d27228d3523e48c023ca72148d9814949e8518ab4bc96a6a4682bc5195326a9e9331334bc919821364946904d51b5d427a16529c8d28c2ae9191e2bc24c9d4942ae47d252363884bcb291e2bc0fa25e50850a4a3488926a5196d13a07d28c47cb50ab1269791a2e8312468ab28c47d1b10e2fc97a720a591a5191f0a121c4e849a5e0da348bf2b214e28ca984694259428c934f41a4af09e8d2aa89ea5a08d46c958d2a6e2cab68831742353530529)
(k 8 22 0x4f52b13728c1590acac2b592547ca08632a69e93530451c929354e42a54522a24a9988f16e1150af29232d250ee274a0a564b4b293f0d29785f41965247522c558bf2669aa36027a9795d22d2b09282ad2f24a9e87d12f304752a4b689d12f2353516e8784fca92a646cb688d08b28c1f44e8174a115e32ca889d0de5496d1812352b08b0a919646c4387b11e2dc9ca7e2364bc9291f2ae0de6582ee65aae2a6978c0a4a54a560b99169591f2353d09c91a2a4998cb25ea284bc2a4ae88b494b688d12f46d2b454304045a565791a518b723632d3525a948a0819655d254d55d13a5b523))))
(br 90
(br 142
(k 8 16 0x4fc47d1903891a1168c813a45a4a32c428b14d52b09f18213f46422d2b1c43e8ee1624653d11122427c5f8a328411e12332c5b8ee8c91f11917e46c9e8a89652664f53f13d28c32c27a9f94b146abaa62468891f49411f2153d2242144594219623c888444a32842228a8fa07d22c5d8994cc097284a31c452c508cb48c44421cb12f25b4b088d2461c48912f133495194aca9057895942518b111f11b2852f45c27a57823c9d4648f855d1f15e15e8d8ea0971d4a11370ea28847aa21421dca9054a564dc8c91b1a40389469792547c9a87b08c95147c3f0b646c4948f234d1)
(br 138
(k 6 15 0x46ca94d40e225619691a322144ad3d4d450a5e4945b45b5312e2535290a947c15f4f49a83eaa2958b729a8881728f85ca565048c93126e4ccb695230a48c45a6aa48204a6a5e6884dd2f0979469894b23e2c517)
(k 8 18 0xb702bd2f1a228c344852352323625625e4f42352b142548549a20af23454c97a9aa883b96e9485b9894444f54909788c8633065cccb065865a7a9785cd29234a309d27c2d82e53d11a4289e812e4590f1469eac65cd1108b4cd2b0af2ca91823443a462fc11a9e8bf46c2ca0b948c5791a08f48c9d27c9e895a369784fa2215e878ee1122ae478558a68da4c8958929491294c48ca9a08128d6d1620a346458c7d2522e4449334f4cb05ca4a1f4438b71122648d13d16e25e0fa9e8b946c92891aca4289782a2979473065cd3d0239734f43287128d2b29a889520959463891903d8a34bd1b0812a291855c3591e08f55d1b15e1ec3050f1dc18cd089e91a4cc918a305d2041ac5192f27ab28890fa429a29a8c184aca311a29a10697a62464af139236146978d62564288c96244517)))
(k 8 23 0xaf0ea9aa36688a911e29a6588d8bf1192c4659611f446c3aa6225e2c4a116e0fa1521d409693eaba3262535089214c105887d27c5499625625660a3613d1f54d0a31c4232aa87132a61561046c65a56aa9191165948a9172844d415526c41923126608508eaab87b14e25e518ab1762aab08af05d4544bd4d03d95e8d9a28e8978ab8a723e232658bf0932ec10624c3b859174af0c11365081c48d5445b826a4396d2326093d0bb174a9475250791625c8ac855c9f91b2a5550773448c9650479628a895a7a1629688d08b26415e284468932a468a4a204e9)))
(br 135
(br 102
(br 74
(k 8 15 0x1824bc8d89916e2528b89eab2256528979432369089592f1c62e51113d24245c98aaa10a25e0ee365292d4608a4a222622364bc88aba2222aca70d6a62234bb95317238d6b26429c4a4b51375747d11112f4c5174d42dc538e323e27e2ca4455d4d42dc6f12f45c4c4b54741173145ba5222e9394304912f1534a48f9023645c89915725e3652b4d413d1646caca1574ac9ea52918939171a428455d2b0934d48f91a12f157256bb95d4d44fd5b2465b4a2895897a6a36491a861b25952744426a2fc9947525)
(k 8 19 0x4644651127618c7188ea3e4c49b892892a2246c518c14f41772dd1d18246c5dd112764bc77050a4a594628b51322c89e8c52724a49890224aa494511f0b524a274518c11321dd192822465c8811123143e8634d427e2ed110ee204448b52723048d8a325e48d2b11124a4e4978a31252649f91b05e46c8e246c4e89112f2852518a4084446d24a4e45189d23653a4218a0990934bc5353907346c7714698895a8a0b698332646d971362929792b0713069a895aa62a624cc51dc93a4a2522b62724d8468bb1f46c96514212616ea48a13142dc6549444849949132284b993b2b22922844a4c507325e3ba9a2824bcb2a6a9890203b96e4bc9596b16b44460a5213b2e60d626c3da964ac7704c8a69824ac7725e5ac92aa6b78a3464718524508c524a4093b4dd17))
(br 98
(br 101
(k 8 16 0x11a2542bca194114e4086f0538954a4930a191a9d84947512624a2e81824c4b52349284697259495058d2f2d46089b0d60a5a524a95e408a708150535095a52588ab8115294d42052f0ea2aecd869094a56588448595952307d13a26204b8ba45858c8b11928cb513a04592e275251f52f040a5ea08b18a35dc5046f4d4494690518fa588928b98d224a25448cb14ac5197109309e8ba4082e962a481dd4b1160d22c52b13d4fd5d09fa965b424c9fa7ac8810224d2b58d2f0b10b127aae925060962378934d5292a425245925092965162504810de9a8a70b148d21)
(br 96
(k 8 15 0xa68b12764f5190a496b2a45a85792329263caa96b14a5f4d114927a274b68a0a9a282978978a32d44bc9eaaa1028da5629a4e5174a412924695a7a45c25245a9a555310b5139344538d8a5646c9189ba2e4bca18234518a93443452f17345c5c88b96a29d1912f0a92741e845d292563448d4c408727446a624e45c8a51621f5414d421c1414f52323e5944e9774d448c6916511753447c7d123274a50b50a91574645c9314d44d56514d1421264e94a97829ab2a5e29a9184aa724685488b16a2ea91895049aa6408a98ae0692d45d5232725b5410a996a9785185f8aaa9a548d12da2556509892a52c255170a33448d4a525)
(br 91
(k 6 11 0x458c48b9272465351621254bd3f12f50423423490a6a25e2a64d961494235150c1a6a8c8908b18b94948c8a32944648a9628b85392512526e09b4949512552c8c85786928c464b145c24498a7a48529)
(k 8 22 0x1810f24c425e485412ca534b691712a1e49d28a4f4812720f42e86d12522e10224a9ea5e50424627a5c91749475015d254c4b693a9a87d11b22e468a696208f9374a49da7248c29d210da24612648c4a4a54e495152095849a7a9493524246498a724581753914a2529aaaa2324dc98a2e12914a2569aa7248c54a9a26a8a84ac8b1292d436849a420f220ca51150fa4d45a92a48cb5822c9aac654425245a7a54814a1169d8ba48d1528a2529e885135234d108aa564d45089d09d29ab29492328ba5e26e14a8f88d22e11a988a49352a629c909414f42c56b09ca6a26e54a9a27a9189a82a5354a51946c2349a8274a494a688750488a15942492a0934d43495211a1169a8a153416522c9123e0af4ac710af119234d1117052a9221cd112647c24c959423481a49e91613d1a51b2a529494a3))))
(br 138
(k 8 19 0x14a9a96e05649a946978a49524591d2461654bc4bc4acb09465252545cb509482fd2528cb510a4745292a24623a25e13a5291d0fa094a329796a5791f0594a5116474af50c4a48e94226a4a4a917e14a2d4851292ec204948978bf1ec2052514a4a946688908a922e58848d251350f61c51f0a19621c45196d11649452a5612745c53429aac8d20e29493d172958b72d41565a84d44f54912f06925e51a565a85a94a4748b13d1543c8af0952c4484b72a5110bb8aca5e4a94d28214e063254a90378a725450a5626a5c9192c41dc22c11a262ac9164f45ca6a0a922d114bc22c6b1675242e42c8692ca1bc5b8398a32a49509548c2a418c51a569489ea3a26a2a4b12d4214a0925484cb)
(br 142
(br 90
(k 8 18 0x99262284c19672325f93d0994ec8b0cb07714322cb72742862dcbf2e62228c8cb9622246c4cba7a32e5f49da620a721c5f88a9f832c4947717e224990994e49e92a10a0a7464264712dc2bc9554c5653704c5431354949bade5ec6592728a1732ae32c448952dc574bc93d0a74654313d23229d11014c87132214770bf1b2458a71569284f5430cb4c4265192ae97a7e2860851964447314e9f9252a62851b153077055a5e60d43157276a9a7ea8811a21443a7e9291b13f47d2308b08b32c5751f0cb54422cb9a221968c9465488d8988208ac9524aac215e928b98ee1622548911b25ecb83585295926a52c4bcaf28c2a4b14651713706912f2362e84e84aab25789eafa23e9189b8af07147ca528c0ba5192314a928438a323e0ba4584595e22422c4e8ea24e1c4690a129c1a48d304d1)
(k 8 16 0x26a0a3162608770c125517282494126a982544c9829187314e5e4ae9172a40f24c8bf05792526454c7b10e234a313b23e21ca90871465d826ca101c8ea48c9488d1325d84c94e28cc134426e6893d2ca2a471a4226a23215d2fc7107108b0e6328931429296e2c48f8cb3640388ee8c95b2368b88b877252465250a3050d8f28c9fa3e15e2ac518c48d215e94a4a24a284578a346428d1b13b11954c8d8c4a861362bd370452321ad7309948c48d1f0c78712bca3304d10c105f9a2518a18d118c3457b07715e18c2544947730442aa61821112ca28c5798247d2548c4949311254851a422326c845d372c4a5))
(br 146
(br 82
(k 8 18 0x274429520860772a458c834bc1522747d28c1f45190e0d628cbf2d44bc418b916e0548d22bc8f8fa519162541f4978b688b04312a40a5608e2b6204948292caa6859494b3eb69520fa8b8102919652a48b91a0712044bc25e3596148c644a30772fca90fc47c5f93a14b2a4438469292544e8aa2468d98223e445211290949824691725e1561065f94913617e6088c94647c9d16524624620d2917215e15e94841ae254c9182ea6a5184a55346c46aba6882748508b2dcd9)
(br 136
(k 7 12 0x12251420c3892b1351dc49c2a45348b1c4bf1741524892f2844bcb914d12b15128c8125e4d42865448b26aae838897a328b81a57716126a9783aaa25042c2a09290aea69523e850d7d0d23422e8a1aca4a81a4a312907d1725155d0b95e52f097aba2545156721c28d4d1b42a229255ca0a6a0a94d52f58c152b2941172a19192f22c65944ad775353d)
(k 8 18 0x8b85484ac8145c689a12d6a086c92f2564c8a889e87d5042a46891a25523024632a9a4c91927a234a485489d3444aaca1492bc4ac990754f45482a56512a428a88c7aca504a689d32c5245249ea5608d256524cb2e4b28a49a213232cb2b121962bd190b709198954448931172658851635948c832d6f2a2a49529782a2a49191325788545c4f4d904692a21c9ea3e9a85082a8a91632349799621c5f8408e21511c45486891a5183e8711af234c115318220c9784692b28d1902a8912042053128a11a195172dc4aca8832a6a0d65b88d08d12f2a4254b71dc28d192641522e8918a59524ad9714b1f44e8d108ba9a2a55112b1a2468919774f452c344a3236122146d4ad64ad191a529)))
(k 8 18 0x2ce2de2562a4c2895a7a658850b92bc32eabab207715e4ea929791f1490a8a46548a49a2365650d116d1a246b122364bc4bca89468b86b53b12355c31e5dd1b11a23658a562be988989322dc2bd3704c4af46c9bb1215257d6b12b1122342babaa7a2ca989962564c54d153165555394a44a43e828d2b52408b5242ac2c4a325e54ac6644256a490e1045b8654a923e2aa7a1634f44bd2b2e45dd4d44411a2868d93934422c979462ae5b8b113216e4bc6c96128647ca912918247d2b08da5228c25650d2f22cb58b130e6584ac8b27a058a7eb98a2a8628cc6821d3d0fa1c48b2a42a45892b0f6a6a223064fc9b9290d92caa592f45d19))))))
(br 136
(br 102
(br 116
(k 5 12 0x1652e4a293504d97e24a9386113224a5087f27c264b709907926c5092a24e2fca312b2ca27ca5)
(br 113
(k 1 0 0x0)
(br 140
(k 8 21 0xa716a24c518a513f0934ecb394f23e55ca191b23a3b8588b215697816a95895a4a50c45d4527a2de9a8f627e16a8b8a71172e424a959171a44ac3d97e46c3051f16ebb85452b26a9784acb514649c8f9350f2294284c11562dd1d22c11e2285526a01988312e3d8fa46c48923266264b505a962208a503d89a8b5534bc8fa4ccab15113524a24c7b07b4f42c52313247c48c4b8470b6999722661365081148f2e4bf08d96228414e588831143689b0831ec5c8494b689323d2b1941d41369288b0f245c5c8ca0ea4c892865149106529424d4c11251352a222c4c96a2fca3041847c834d42d8398830da1fc7d12e106328538f2588910992fc928a11649f)
(br 146
(k 8 23 0x9f87f0a31c45385f8652dc1465fa4e16e5c82946507f1f54105fa7e4ecc99332ee5b4b19572e259cae93e26c29e4c8a51b724e4a84a94658ca18388954ccc89410b59b25dc3653b13b58c9493e9a84fa920b927ca48b748c27d4709f4bc28e9984bca11762e452849c8b14f5449694608b5dd3314f0f64bc4d4b49272d4950a32664f97e0a196a294498a713e4a84f9822e4b68d92522524da4613e50c969231b22384a89f14e26431a3493d2d45452909f2825c92e958a885a42c92a1369484f972266c89414d4a1a3e13b2b65b4264a4a8612a6c97e11f50c9fac6199265350b293224e3497214f04aa66b2a4e2e4b196e1b296a4212a5445c85b8478711469189f0ad93b2a24a85b8b92da389561463fa9e19756ca78ab141042956504c396eb187f2763b860c930e614cb5837ac60c653cab32228d350a3b0e93812a6094148c5b8919564d827d234ad17)
(k 8 19 0x13613d255210248c11724bc4392a614b0858ca30954a53d0932641325c89b30a585211511c535018d212864bd450e2508a484bcb91469aa2e12a8e85386097510a0a54a53509f2c42955d52409f1466949092a5f94109b29c0d918d352d42d4651352c42d4a113f1fd3d05890a1625085894a49c9aa5a1763884a8428951fc5a93d0990fe2d4b68b112e0fe24d332920fe93a6a266182b18792461fca188504f4514d49512627a508b118c14e9a8b69322848b8e25c85282a2508a7584545691824a9354752b)))))
(br 90
(br 146
(br 158
(k 6 17 0xb92ba99a3e4a413f2fc94aee5e45e4b923a61d432822569789f98328266c9596727653c2a9b223ea48548b592f3069aaa20b0a7e54a4624655d1904094d0ea284a91164d4b7)
(br 142
(k 7 15 0x55c27c8ca4605953f65c4595297854ac223e5189f89f89713e9784f850d232a4a30de9583895114a25e47d5d0711274649f0850a1851c754ad992b638823c6c8e23289fafe5840a5652a41a5710a3284bf15115147c938b49274d4604b481ad2319628c9a9524cd2b13f071184a18555e495)
(k 8 16 0x4cc5c85482a52f45c4ad336242fc19cba9464cd270a49412a4c492f0f60bf5a43794124660cb3a564d543020c438a4a460d68ba5e528b092a152a28548a50ea5c81c51726a518998349872521231c4b95442a299847a4625422c4a43aaa20e29a9465489984ad2f21c2ee5294614a5f93546451c9793f26a48c2a51f50c7d015697ac64fca91612ce9a84acb0a7e2557512f4644bc9f84fd3547cba89a8ce464bf1431434548c9462eaba26a4ac2a4a893519922a644595831274cc3d8ba116232349571825449394108b1ed2b04ad772825489a5f85f93f21c21c21c5584f95148c5f94a5145cace24e544549352562a28ca2e05452327c2b8b959c3d9771b54d)))
(br 140
(k 7 14 0x46c4ed1714547c5dc1f49f2fcb28aeace0b620cd18b719613b2563ea9a588a796518150d2f129038b0614eb38c8a5e0aa658dd972ae8da1390b1544b7891a7615232d1f2669f8a30c8a3e59ca18a90890e265a6a1a34fc54a5e0b11529fa4e25e25e6583694e1961969f9332a429c9993e95a3a027d572868d82a53347d3529a48c4748d92f24614ebb89aa3e5253f13f5e53d)
(br 149
(k 8 17 0xe212a13f5443a87d16250543023eaeaf22863192a5a48913e364b8aaa4f40a7196239994f44f49992a142224712a44a45753d1632a4a88a693d4cc4cc9ea9205fa364ec8ea7a51817e9994d146be825d1b2669e8588a8a7a27a4b8bf07d5255507d11b28650499a7a1bc50cbf177534b918c5745c8d914963444854a3a534714d41f405faa25349daaa5d46094128c99a3a2e527060d492b2ae8ae8b188b52494838972a1853d435345851d1334f40ea9e89e89552494a6a3322548e847a7a0ae1175dca11234bcc48b113d043146ae92ab182548b0e22944f51d29a1884bd632e42c625c6317e5cc284aa93d28c22c31a6612a5ca360fa2e40cb4bd5d4f44f51d544a90b90a35348e93349d15)
(k 7 13 0x15d2b20bf14128c2fc712a44f85faa2a492717514a17412ac788910ea4825494889051a7236aba525550892bac6832c911335241962c44f8a48b1214a90aa16c7d09509a0f6116319a92920ba65ac61222d8428a71561744f9525c85cd91196525294f53515b27e10e16d3d13d2844d55d2f25851d))))
(k 8 19 0x27a16e3a8a908f19626a4ac15ca91d4144b758c2a4495170a94ac6906d12b27a3aa4224a2f249cb191713e2ba4f5351f41f4a904fa6a50c508a92bab68b71142e42bd211492a424621c7d123050ac62c6a18fa15e908318daa785da669585654f4b418c5483e9334ad3d12b45cb112b1555751d09f0aea3a4b4af11d2845b8b13a44ac2564b8a690a0e23384b86b23c5b823d2b176a19720b92a44ac8b15e1a41724faee0bab282a4c694d5244f9627484a8c11334d40fe2dc951751ac5f84188712f2524a8979231f420ca3034a565f982ae85088b8b91f58d1352da9088b88ba5e4ac9389a060c6528cc112b2fc286c3a42a684f8ba0369522fc9f0d274a4a05ca561232e5174945893524296861c9292a284ac93909593e8c88c96204392a60860a325488f94312a0ea928b111629c2a4af0a927ce90b14851d2940ca8e8928fa254574b9119534d9)))
(br 141
(k 1 0 0x0)
(br 102
(k 8 31 0x29431829cb72764cc4a5252723044ca3209d2dc7712522ca783692349c4089492a51c14524a3144a8ab0ee4fd43272948e91824ec91a3e24a48d2b09196a4f9210b727e1dc9984fc528ee1b42ca4a58424a5ba7a04c8931dcb74c44645193148c4951f09f96a958264bb17e234589422322328f93b14216a4d44191f4942fcafa6624aa685ba8e4acb08ab24e458a3a421424f9391823a44aa3a4dc034a3a5052516a2946155b1125b89f0fa2844a85290a282a78528b7282a48389254c4494bb09296e5cc5387d12a4c8a888c8ce22498973116518b117238c6095513547c959372728b92f)
(br 138
(k 6 15 0x27c2852b0952e41a22bcc48971361c4408a9254468a317e9288f0a196b1264ad1f29a49c6884989392b07d174850ab1bc28c7b0a35ad250958931165484595647855824ca94945ca2e266494525172dcc5)
(br 150
(k 4 8 0x14a3044a9231d22145c8c5)
(br 98
(k 6 12 0x99893a5e4945ec4dd2724a5aca30d11a74952b0a9a4a5b89885589509d28c2424e96e9285156d2a222d39092aba2c4c684a93a5548f8508b1464c1045a424ec5189d98216e97973292a6a2e068a56518b72d64cd35)
(br 154
(k 8 32 0x13d0e25f96d2e2564538cb008b1c4a189713a5f8a34749c93d4944095911d45cb096a0174b54951d214a492911a0a348c8b85a8328274a911f28654c63d5710a3897e92a3a0b72d48905b4b72d48d11d09e89d4748924a65a6223a30a5b94a6c8c11621174949e9723a46887d09d04c9969488d1234c4495170fa4749b92a0b92952105b82dd4b2940ca529466c83d9963a4688c111d2c424a13a32c204a32d45289116222428c32d1d24a2944496e6c8529723a4688c11744c88b82a89f91716a4e8a5246928990b132c608e929a4f47502dc9993952c2d4b106728ca78a5364928b914f45c4c8d11823a48d25e1f519)
(k 8 27 0xbf02249d09093a38824c9d2969f96e9888fa724ac2aa0bf4fc538a31625a85aa4e5b85ba728c8484b72aa08f2a421c478228872dcac97d4fc4649d13f23e28c8b2d4cb1391422dca53640be96aa194d14351cb08a91562fcab937246518bb3442968c84c428cb50ca5ba9a344959372aa585170854bc2ba5351927a5b4b09821624a8e9021cbb24209d83d88b1773225f93d4fcb713e08b1425b85b4b712955c5d1965485fa4e47c538a54742dca32424e84791919648c7d06f0a08ca5b881196428484b745c28c27c5289f8f627e13f4645296e3483da3e948285232641468ca76246a085745b44a5432a57d0a929491814a4793d0f6aba3210e2744585f8439165488c8bf1b41753d13f164b706887a50ca30a32868fa3a53c9382a8a593a22c14f464a35d4b38b724e8b96a2da294953647482da5745b94a4bc8f93d132b294d2825c88d11930525)))))))))))
(br 136
(br 91
(br 102
(br 108
(br 134
(k 7 14 0x2a21229284f8474ad13b4948b09b14d3f16227e2b4b50b513ea384d8de0a25bc48cb3a7e5384d833038a4a51c1c56148c37822d3f2fc909321454ec22d192a257c4953f28e838bc8c289126a2a2b2a660bf54d251692d527)
(k 8 17 0x9ea422662429e86f0e289889a4e4a49191d26a09d8da4fccc8bf2b424c6905516a22c27e3695a27c91848d851e422c6f2640d2538a311e26c428ad13d16a368ca11e28c1c49b2461222089f2045e43c841c6f1360f6879231941dc350a18824cca292126ad481050f0440625b55d03a1149a85224627e5050f0de2d49a89a5288784895a27c21d2126a1fc3486f0e21e426c811642468b8488ad13e24c512e5250b114a13b2664f44f83e28a4f48b93b22c57452a4a2285348514a0ca1c4b51b42e5710b90b50ce22d3f4d423a5e4a8a7e4a42153d2761221c49493d5341143aa8a5c427a4fcb94d44313d28a06923a53585494e089286d14a4a49db5a5c4790b501a8e29a8511352c41c4751452b44d5250c432c27c45079494114ad08d2c4494651452263a84584694eba848ca70e622c494ad2145946449ca396113d1bca195f1292424f50712548ce9))
(br 93
(k 8 20 0x2c6928408468810f22641e44c8932b494a4a0de5e4b686d0770e22ca268b96127a0ab44c3462a2178a31291dc48c9b21e9284daf22a2b69330a898905b4a52528e4d54525a28a0f29295a8b8b0a861464cc9092d022a2e2356d2c24fc24a318992869aa0e2261565ecac9391214fc3ca0e9e92a25a29e09e2828baa24f52311e2a6b780f2569731322a2b083c9369193d2b69f85586253f0a4a7e54d4f17f29eb4a46998248591dc4cd390479215fc1232b4990ee0751c4ab22e4853f44c23c4b5731652ad0743424a9694505284c97f2d52307b1dc5450743445d3527a4a519)
(br 88
(br 134
(k 8 18 0x29c514790a72d42d83c93613621c6f028c871d44c8b20ea3f81ec9b1041363a8852b414a0b6478a609a0b256a2e0791349b16a4082c89110a22e2ca1eca71e44e437824c791361651716a40869045ca7196a28b52a28c8ca06626451c6f099a4651ca09352e646cad93b31e2d82644295a14e32b4a27e51c998ad04cc51d17614368f22643aaca0d329c8993b2921bca51192d57903a91b20e1bc42af21231945b15a9e84e4650b29093e07b1c1244908ea4d41d49914623c4982d90a5c82e62a6bfa2e9988b8de2369d95724e0a9a2e26ab997719f18cb09574cc9f093a66a788bab61392324d41bcb94cc17299a264ec83abe159172a283c8692949aaa2056c6557cb990709a8b82149f1bc1e4ad51cb3)
(k 8 21 0x16122e4842c29f9212922721a6a495aa68bca5a4a45a8b68b925a0ea37a0e4740ea328a5075029c89a668b891a9a4ec655144cd49022ea4aa2a295a01e53314ac28911944288b8b29689683284ca8a2ca5224e5e51d1170ea4b44c9728c85b4c2a329a8b083685923a5742ce295332c25cd451174d5191335945855b05ca32a4889857d1345cad21e53c57c21d5150c0d34cc4fa2e2669a94f1191bd0711714d0ad28a8ba261bca188751c03c8daa28ca94966139292899792ba04d0d344d170a64853323a5048113f01bc4f94e8993b2cc9a88d8a28d34fc14e229662141e429c7510a3284296a8c8594a29664841d4a72b41d461d072053d))
(br 83
(br 148
(k 6 15 0x598a684d8c092a51cc8a2e4d44595b11743c53cb32864cc89a4a0b314aae9450f20c4234599451644c8b52924d519)
(br 153
(k 8 17 0x28a23d1905844508545c10a265851641e4ad4641bc3a89ea325c8aea9e03c93d0de16c754654927ca185ca4202953f5c45113260c438ab2269284f93d27e46d35089a4a53ca995f22e29426a54d5f14515145c8e93d24a9f91b11749c49d4f464b303f8a4a8e8985e53f57ca795326a2429392322e4a830653d3f54c1b46f11e2921322b8298d20714fd190696244651d09fa926249548c1a653c4f49c51c3a95f11915149ca3979236dd82323c8a2d28bc9322be2652127c02894a27d5f49c478d31564fc439162a627c53c8c8ab49cb303c89915a27e5c856a4eaf8afa8e0ea32a261391724f80cc9b54c0cd490a51491e44ca8214c4e46509f95f1ac2982d9362cd1916913f4646945d0d)
(k 8 17 0x13912307918d1a4652c244c2c23494f5a45e4c2a722640f24fca7a4644c9c8932b50d042889a8a53cad166194b69352c25c80f24347516a568b3069254b0935524194b091d1041a45c89904f93213e5c852a46524ad15313f44c918820392465c8871952512150c25a24a4f85dc9f4642cc950754341d5214fc0b92cc868ad059af28ca7e50c0d25ca422328eabe26a54c4345c8a89433229c9350d31568c8b509f5753f15b1bc55c8f0869a6b7a3621a12a5994353c54c10d5c451053c79434752c65349f11a21a5649502b42293e2344a8f20ea434929222ac1b48710d4845dc3a8873053f48c5d42552543d3d)))
(k 8 17 0x8b815a4f89f966a28a2a6a8c8465135842e5210bc972ad8b692a26a0f289a922260fe59a4a127132af96f0bb9322cd3f08e24e5589f09f2be15a27d133362ac8b1412ca4d44d4b299f27c4789fade15a13e4d8568ca4649aabe11e55a2e11627c9a8ab24a69a1a08a1941b47115a2e44a92f060ca6aa29f92f49490a4621a16f4351724a7482e52517724a52442895156899832ae2be59892a425bc44d2f26a9e846806343d252549984d8e91dcb98c21251945311613e4d4908e94f43a49907946529)))))
(br 90
(br 108
(k 7 20 0x4950f21c5891358c26659d2512545c8b10713b28ebaa1a21a266458a3a262b48ca3a15f13d48c2be246cbace4f49d95b4750d1895849484da4e226aa858a6a27aa18538b126a1362c45499611e89a3210e83865d232269289293515a0cbaa655c9da4a17c5dd134cc2b55b06315cbf1253a53f)
(br 134
(br 93
(k 7 18 0x12512328cb993d11754d5126644c0475cc55a265644753d0ab4e48c93527617710e08252aa211d082a891e2644d89e84f2c2ac844d7751c18c4884117723c16c9b254264544ac93d10c5f09b12a11e474a39124f4b113d1471775451313653c3f14916299a469f8044a7eb0a66494378df44c9e93527627a54407e5845855127a8989b04d08913c2f92a2653f0894cd231545cd07)
(br 88
(k 8 21 0x870f64486306d14e05f48c468992724d4b98e61ec4f9074fc4d4bf0c5a461ac89a3623615d21d2307b2728985b25444c539460874fccb08906f254af13b15322e16caa93b2ae51c5fa36236a094506b1960af12a2189f0be11e1124a84a93635835a9a12a10e359962922ba7e14d17c5657911e27ca78baa2e538a387494ea0a462369a89da0e07b5e414e5188f1142045b05b2f21144d92a09f2054d49d5105faa653c292a88194448cb1d432c448c625430e3590e29257d5d4fd230a3a469d89f8af95d1525141bc8748c21ca6a3a56d130af88db2a534ad93b475570631469a9074f4254478670de09514e16d3f09523c514208ce14e278438c6112528538a497e17e2d94f0de13c4fc10a2690e47952358538448a711e16ca90a711423c631023981142fc538e63283486b18c194350731049f019691a7e2789f26d33)
(k 8 18 0x8d81bc4953f2364f5471474e408557d3f15a584b39254751304f4891790baaee9ea920d68c89e8870ea54852827aee2ba9e89b11ea8a7e1bc8b85689523245c7497f27c13f144358bfaa69e92524e504518e953d232de11308b22444c4329e2269e8e9146a395156c2265591701cc8904faa25488b075645132f24e4272a8a4e53c8cabe05f15623d1323253c3789f61c25451d1346c5dc2a55f2722ac8ca7a15661ce908f0952a2464548850871443595f0a91d53f13e53c2ac224a497f09b4653f4f445ce948d33)))
(br 139
(k 7 14 0x29a0ee29a548e211a4aa4a1325685d82ec509462d22b439a5e929594540e2979392764a444d452668c82344fd134944a88c95a4cca7097a321764544a94622a32a6a1192c25d95512a51ca29071194a45251515a4484694d2c44944cc4f836a922b51515d2c4e9)
(k 8 22 0x4f421c5d86d07a3485114a92951036a4a2952913d1d41d4a693b2b4748891621121072ec319492542b64ccb1a5e21e9491b4f446d19093943494a704a91b29c8b11927c11a5344f94327a539d29a8329271122c51d025489a4a1d4af94e27a14e14e89a3229a92a3a41c4f4254a725e2fc589194d474877097a7a448838e913e45844c6513d12521c23244caca9a3289188ea26388399420711443292a23a5894e032a46306399331165395527649c9791b13d0ea2fc5593324a8e93551c195070cb1132c48913d0594ad21cb193b1475342b45b27a41c424b09569289e9120434951909ea4a8784496212a9a9761351628c8950bb11a2fc97a4a948e92a53f024aa68368753a44491b162548955244691d028c9aa0e4244d53323a4bc53d232a48da7a1251494cca925e3a49191b57515))))
(br 86
(br 116
(k 6 14 0x4cc2c4a885486994e2553343434d3d0a722c49d1d01fc594a95253324e4749689f1664f449c4cd0722e90a2a29e578d9)
(br 108
(k 7 15 0x27e2fc2fcafa2626471823a91a7e66cbf96f13e43c61ca993f11313f0a2bb89fa0e4584fa765fa4a05faa65052515b45c9185fa764e4a391328a9089f827c214bf145250b643c27e92a4657c29d474f414e8c93d2b612157d131325884fc22c14c44c8b7153308d1ecaba8a61c266ae94d28a23a574a293d1940cac3a4e215650998ea264caaf2242aa827c8e84caa65f88ea464852513d28a494b388d2260da5889929d0d)
(br 92
(k 8 19 0x24e34c48869a2e48c8782463a8d6234b395b2a244c879172a5250545132328b89511312690829d1734c5c41ad8329a44c538bf276484a94cc22c4991b12a0ea0f234c488a2a7a44ca724a0d64a8b214e168499330a74f43a895133294431251331d422ca51322545f8fe0a708a16c2b9162fc3d816c4587129c8d14a42a1a11345ca389509318d51c4a8bf0934f40f23a87b17e42a1a12a8391226649c9793b0a22348484a92f2428b845c7503f9164cc5786b12234c49a420e445c51087a425f88d11729d25083a421453d454122929132124f49688995e71838c9127a454b1)
(k 8 17 0x41c898a18aaa0e0b289889244195191094744cc9682c89c89ea323284645b2949111214a514114950ea468489322fd0d0530aa06502b94e2950d59414d551324242a9221d47910921a0528c8892142be8ba2a27c0b315f5b5332b65552d09f28a2aa2cd1d4645852104fa42a3889a862668388c90222628a969094f4a489d893854444c3f2053f02d8ea4f94e41c44c295490be1124985293e09188aa287f09f2955145c45c14a8b8631269985393e4f42ca8213357cabab6868a4917454d3))))
(br 82
(br 108
(k 5 12 0x2be13b1bc879234946511323414e34e92a3a2688ea6a53449c16d3f3a416cb9)
(br 116
(k 6 14 0x22e0539624851527e4d4a98da2240a906b41d35454255292a64fc8d08b8269a629c3c88b4cc9d9132424949a8b94342c51d)
(br 138
(k 6 14 0x3192a28ca08698a48ea2c517135266598aea425c836aaa0a3a4e459552ce43c9183da2e4bc4692d4940d624a4684f8ea5c91d2a445ce3)
(br 96
(k 7 17 0x1950d07910d2ec8e943079176928a795224a8392a21a8c826d172840de49c9525e4d41e52d151474309432aa2da0c24a91d21a31ec696549443519155284e31171524b432a5209514d12321ca706f1524e48c87945ca484a9190f20d6b388a1022985386a1a422e4a88234a4ec5383f0c608a29d8f1195e44e436a9a2689c8e32465cc5f94144d0d2c4494b9)
(k 8 27 0x244544a71132ec1e45789113604090e5e48908913e5984d34c4d4bb0911762da2e5884489f0de22e578a708994e1628b93b23648cb90af146208bf17617e29ce30eea382cc27c27e899661024384488729c49cbf0d606f29c4d34c4789b2c46f8909160f25da6686822e0368f2bc8224a74e4d308927251834ab21121664e49117e1bd47434244519c628e579623287105d819517244244e314e5892a162509430538194348f214e2248505fa660ca5988f0f6488b9434544af14928cb110d2ec4c88b4642662cc5189f89997256c939a65889911683809a22610e23c4d14c4a82fc478520ec09a9988f23648491a2623645d5d12a378a489509545c0d64789a1e54f08b9120a62682246f15d14d495050d2c43894300de21c21cbf4344d07644cb1464a90908ea92929)))))
(br 138
(k 7 20 0x26a41c8d109012692a5e59d6345c494a32465544d4b3125484225431330694942293509a5b54903aa421169a93308b4bc3591b2469e84254327a11a8b9c6126749722040c22345f8999354f5071352524f50906f5f458c499332863a49ea5a29cae91d2c495)
(br 134
(br 70
(br 108
(k 4 9 0xe28989d90e48c4cca926a28c5c86589b2ba2e4b1)
(k 8 19 0x2665388b844c8909a518af02488a23c438990911b456c891669a84495220e29c7188b8824644790a0a31e40a82528a1641a62bc8ca8a1324288f11414ca95945d429cd315e23c28c8e821d591126984fc9ea3a5489eb52b2821d656042a4ac8e923226c2cc852442769394111945c8da6a0de23c410a90d30a69529f94e26604528d5145c2be698de264102518ce0b22244c9194b451caf514650429461042d8cb044c9fa8e539522bc4889b11e3a82d8b32362bc2292a58844c5387f4cc448852b226a23c51c34d1b014c790d63aa4625a2a94526a464a70b32246fa7a25427a368931322444fc6995f2ccb12e444c23c4a88a1bc32c4a8ea28a9a823a0e5d8a284d926016841194b33024744748f2c42721948e96244828c4d2ec0beb6a6a0ca928514998bb0b424c898aa4f44cda90bb24a2082c441176c089e97938c132998e30824f445925474951132e4c1))
(k 8 23 0x2da7a2cc328a221c2cc4488a474a704106f0b227253a8a0de8e816d1711729c910208de2442488b94e4283dab2588524a749445c246538a2a2e27a8998217e929c61c61c60d68ba46112898ab126494af0511c651814429c7948c9993d11206e589731565d85148e86907529c2cc2445b0911bd1717e5889e837aa2289252a46f8539161620e3304539131bc474a906f5645d8790a223a38cac97e0c89791345899523a224c117e5642d03289a1bc718bf1541bc691564c829d331627488b8608df11699837a9e2fc9e9724a8d9))
(k 4 9 0x2351357ca99472764bc8b895)))))))
(br 88
(br 102
(br 134
(br 105
(k 8 17 0x4d8a484f93530a3a8650a4a46504a89072d638c89927514428fa2ca1f49a96b18423e9d89593b15a294378972045981e4b2af24e423e9a8ad14a55c8da762564fd5313b10a3789d95f3049f0870cb4ecafa462922b44984286f20e14c9085b0be21c498fa1745c89b2ad3315315713f24e23ec495d0e62140fc7d01f8fe17c3995a4f84f8de0850fc65966af836b0605693eaf96b32a60c9192611f2cc2153f0b215a4f9565380871d47d54427ca50a71265689114928a1ac614ad214544524ad0d65648103d94a1d45446509a204b69362e4214bf8a489faa2a293517327e564a4abe59819c9a89aa56b19132462922e53b0b1a8a57cae9354cc13ebf86317f2cc558531369fa3e036885182a49993123c88f9072e4136568b91643289192d24eacaca38d17)
(br 77
(k 8 15 0x378ea57c2056d0ca2d46306d29c13cab95d0fe2668f94121c1d49915316b13238c218732a648c3dabe07909e90e18c378ca4d55f32c9f03d8791b44084381f94e2cc46cb68b632853a6a0fe1c64f8ea2be266378c8a8a5cc9aab613e5a86948c89a1743c88d9332823a87d0a54d409a3a85694a1a8369332d54945c0814fd830fe27c3a82da3e69c8315f0871b41048116618c3e89926a4982d44644d06419c488722043c83a8b226a2d44f9322b4ab)
(br 140
(br 49
(k 7 16 0x9e93b0e316d4cc9e88fa9e4281d43518238ca8a92106ca83a827c7558c525a50d95b40648308f12e2d83e96621c24c4c8a306123c23d171662ae5684289914625cb91154511705f2ba25ca78835146514f27a13f2362681bc9f1563e8238992e53311f27e8ba6a04d4cc1bc831c65280b6a48fa2642086514923cb50488652d4cb)
(k 8 17 0x54c9f8b92725b44745c831d7f13238c1e4c495d15a8b84f92e22a8a27a28a8f8e32ac23c1b47d05c95631c8502c956148156338fa5981f48f07c264330a2a2e53c4891b1141e89e91b25c2144ecb916d3517905384ec5b27c7912e0c729c658b324c27c855146508f12213527c7d2d42e448d7510616c4b88f0c1036a2e0b6658c727620c0f26596d2cc650538ca19656857cb31f4450450f221c9951416c4cc7d10625d350790a70651e44ec8327c338ea0520de1eca7106528fe15657427eb197747c958428658259662ad5f3069982664ad5f29c9305293d6144fc27e438b5a6653c9f18ea284f88518ebaa4613515a196498914cc5849ab2a5e452859aea9d81f48f95627e19c488a512e31d3b2d429c544a313e23e5c8bb0b931c31c4fa660a51b414aa893e568514652764d4a7899972598e345c47))
(br 63
(k 8 17 0x528a78839474ed4506f5941d447c95a769a8228338791d49909c87d2fe28c4b941132295511332465390e17f27e438b9a7653cc186f54c0a51e45245926a4e45c8995442e61a4c3aa24e45c88e2145446f45c21c4d4932a645c918975ec2561728f9174d4528528cab682a232a2e1824c93b32a0de27c42891a9e45c45ca70f622e32a8a18f2648ba6a22e22e5693b29429c4c88f12e0f6319210de13e418a326a3aa4e1222641b4a082d95a0fa9a88a14e0a71649f12e28c9a88f0631f4750538ce1723793f2141e49c923099af208729c47893122ac99628a2f8850d244c32cd91945245e41ecad272524a72955f)
(k 8 17 0x1263053313328e1bca72460f614e27c930672cc2b42f8b316c214a345c544969560de10a5388315625c7504f8934fd210672d41e429ec791714f1bc4511708a5a854c9f29e32c418a312e272544990992d455af216a11ea78830b51f45c8cb16c28c418930932ac4b96628a2945a84b91e0852cc2d8f211e60a6613f2652115b0b5644b085991b0fa04fa362d4a78fa45c1f5071a446c490751654913932c256b188f19620c106c884516a9c9323642cc0852ad4f0bc0bc6f2824cc1bc410a62669e8a0a364acb94d463)))))
(br 140
(br 99
(k 8 18 0x4289994208bb5a5c9491b48e92d0a1574284358972761e44f8b2024c4bb5a0f6538da284478338a15744294f51465035a2e54c4f89199611f57c3d847d5f29c918ca22e25a1ac9f896b129990a05314e3c9510b21ec3292e05cc4522e99a8a4c88988322ebc86588fb1eaeb0a00e55d10c2641c8ce25ca109711c4696a0ba9724292d03990a508591540675b51f2de54c9782bb0a1349e8e34d411d1942696d28a4b55d0718ca2287914d1b4339072924d4598852944cc8b833a9223cae8368791455244892d052528a4a7a264ad)
(br 89
(k 7 15 0x4a447c6506a2145286f08514a184630a994e49854c7d10a2943790e26a9d8194a78ae95357c52a8a27642830a6a38d330c107d23e2848507d1822145ca6a28a2844294610a10ea895a0a710a3e8a11722b52d13309da3eb693f29e23e428ca0a319444cad14e4d4a545c2445d434c8d93d0a65148ea3e5e450893a6638c850b22b4ab)
(br 79
(br 154
(k 7 15 0x99a7a182538b6818a524c83d0ba0ea2284c89722e23c3505d24447c9f98f14914e06d21c570a763cab0a30f458c5ac7190a3785251f2665a84bd1f0b521ca790720c28c479332521324198f11417354c9da3645c958e35347d0a7132658999171b238c45c51a3e5c8a5)
(k 8 19 0x9f93930a264998ad0fa228310b236452445c5396f179664a4a7e4ec06d1f53f0694e4488991292849d96a0de06546d08a23c655445694e20ca494a0fa6ca9a38c8f83647d12208d88f29c5a8a31d46586f142ba8ad01884516a1b53f276328a4a669e85347d02723ea7a9f92b22e49c6c8a6aeac281951f53f4f4b52da29a508a50a994d0cac2a5a2b48515723e53c3694915f2464ec2147d0899575748383c88332c32a6589ead655d8518458cd306d13b47ca88aeaa64f44cd855fc5ccae8b9b0a3647b13b10a31e29d6b2be14e1565687d276308b18f60525aa929f8b689989d90e1744cc4513316d4917f312d68bf853ac634c1aca347c0a55fd3329e2669faba2da524a98d329e5fcb591f146b78e303e963524328ae9ad5b4a7a52365175140bc8b2c294e5744c8a10364a891f21ca6a7ea281c63d8ca4bc9d8ad294378574652d51d))
(k 5 16 0x14a5d8ad14223c4d85f22628c4b8cb18ca48498285a5294959951174d49d9451b4978ab))))
(br 92
(k 8 18 0x2c847aba5242ccd34f49389912f04fc8391f1fc979431a69eabe08da924288d2ba1549089f2ac4c883a2eb28998bca4e5ec699511172668382828991b5953d1c6156a18a89490fa95a9a13e59423469a2e2ac5e49e8d325a958e304f827c7b0de3a8ab29c9782986f4cc12d1d57945c4ca2611315f4f44ad2325e27aa198e2664ac7189092b4f4b3024663a42a196d24e22e59a5a0ab2cc969a642b0a17522e27d5f0a3a264cc1955123eb2827e5991f2144992f0aa1d4d36540ea898a792118e50c9e917166318e3143090a4e2391747c534499232765748b863a3e0cea489914922e34a908ea3f8c28e327e53c44cb32da30a8391f10745c8d047cb327e429212464bc8b85988a24c4c87534d450a484d53c28c7d2e65b424c539492661f48b84f8b634d2b0428d32cc9086714627c29d2b11f1d53d12f16629855a860ab22e488971461ec0fe3e86f2664f84f9332724ca0e38d35)
(br 86
(k 8 19 0x875144509ca2627a8f94313d1591144fcd91320f236561514183614608b229d491fc0630e43ca863648502923c8d908e428e320ea689916120e2652d0194591b22651329e50c8384c9390f236463139133524b594329e41ca089908bada6145b44c88a3f87223e214475152712122e38c8392b26c27c6147d14e25c45c2661c96525629c9e96d21490a720fa2c8538594a69072569ca2e0f2428ca264d30a729a14e21d3d0c6226284a791f45c11351c9991f242938504c750c6c84ac2291f052a49a64280da18e29aca9ea3a264550792ca1f432cbf9515e41a61e517165484538972560b1a264fc8393d242a297d2ba53429a699070a74f49381b8610e329c595943e93e28a49c23c6327a63a923644c8ea09992b05211ca19075242995105991747c8393951479051d494aca89435e414505347c89a9213e538f25e56501d913133534790ca93e0fe8991f29d6d25a57414e3ca3a364a5)
(k 8 21 0x38c5449f11e11ebf88a03c9490634e5850da699431b20d3115752144d84f96a059102a288f9662ac9585523409f41c591c613e95846d4925634827c948a71a42c8e32cd3505a8aa09f4a425ead87f1642685b1969a95107f1a4468ea0ab0fe27a46829a4e2643298e12659828e9fa7a0d34f4a789b5245189913f4744f452a428f81e41d053a7a328a52ba0d34f4428a523a28aa4a3e2922e8b513f1a63d89991e2644bc9b27c14c5284fa8a18527a266a2a922864cd211bc10e599211f44fcb505518e4c84fa5a8382942154516a83a2e13330a8b814730a46cad93e42929524468c733a5389901db0a1b47d0a719431cb50871795d45aa7a4b42d51d4aca1)))))
(br 134
(br 90
(br 99
(k 8 19 0x5592329a2462f2608cb51c09244841272294a295920e1790c4224c119611a5149949c2944aa923a411a448e92921caa211204483e4680f8c69f8c10862bcb1af60cb0cb1cc8d2c648c3194957c47448ce90ab4e53d13d23a09f4cd3f27245c1acb991712e9d89d9764ac93813e25d4523a4185cd4523abf84494e196349490a72955116306590691865a6663c57d830cb09113e2648329225d3b47d1913313f133524328c611c4a8a28952344cca7031a3e3068bac610606b47c8732d3508311e32c4cc4a82f11213e5f83f14e32c2148f4fc32d27099a7e5d87482491e56453c2d08f32c20c6914aa884f8871122153d007c990532153f47ca9)
(br 101
(k 6 11 0x4392a18c4788109514625647a7612b4fc5793649c36447c6c93611e93881040a7e49c9989911a13457c6d465230b195f48c0c691a7e026c634fd2307e15c8386f10ca9)
(k 8 22 0x1f447c5fc1bc4489a1cc409170924789f9325484c8da1121f4224a32b631823ca925414e524528a28da28d193045245253514eaf84645488c84748faba2643683f2a5512ec2549714e2bc2b11702798229a918da25417d32e4cca0a464ac8baa2365a30474950bb525236d4254a4b222a23055b08b8da538ab26c23c4a89b49c0bb14e28e544a345c28d3b12e2ac6d0a32043049514d49c47ca915e2384c8a2a325249f095047204464959532be5441584722651c870a48419d28c88c8c612a6093e0c127c3188326c16c54446d3321caf843aa61bc2647493e09aa364748995f2a24387487d27c430c8a8e3a410d7f13524ea4a9a08d9d22254902d84f8568d84391b12e13c0c86f0561894d24e418189769d9525f84c80c4a91021ec36a7e19c28cc10a90ce23a4c8278f609e6086f2541892ecaca2ead84aa3608145caf0254bb0c625d1f2be0449525d91e2bd130be29c8d)))
(br 86
(br 105
(k 8 18 0x9f89f91b2565388da8241c0be498bc93e2ac18349cb3959246a281b4c111244c29cc7126528639728b8bf0538599121b4748b92944fd655741845384088aa0811a1fca727e14c4f8528c26389d9962fc5547d1d55103c8be13e2cc26c32c9f166a29791562147d04287e2aca70aeabe4ec650598a756456549172276c182153f44d1708b89194e6388108912e3685397214e6583f8fa3aa3e15625c498b90da2cc58c17c8515625c114c713653459a8a22e24c1ac3f98e20459b4a06d24d9508511729c5984292626c55aca05745c318931945f82cc7d03eafe535450c216b5151714d22eb293e29226c4b8bf1572264f95b05713e538931172e4a50528fe0b64f86397225c4d8cb1d533)
(br 140
(k 7 15 0x2f8968c12aa538bf1762aa65845cc7182ca89398d2ba4b45f8bb132545590b31f42ec75085042a66b29720e94cc1d41f4455242149997205b3044ccc729c08a5399604525c5d9320c729cc89491561e4598a31722ce1d4850932ed1706589188fa2e5398225c4c91d1b21962464c853a2e6387d1954500fd5129c5189317224459827d331664ec4b8870f648cc717e0520b68b8b92eca5)
(br 147
(k 7 15 0x9507b2fc2e45392e1224c86c99645c2ac1e4470ca2344b9461565985593f06307944c9d93e1ec918e314729e9684ec990992ac99848c8f0a70c62d8b31568b83f93e22e0a845c310f244c9984622e29c3d8ab0fc05945c5b1235e459859a6630853996a898e06529c3e88d0310470fc3e8718f68b823d5f24653c4f8c6112498a4a762fcc1)
(br 175
(k 7 22 0x13e0aa853a8a3f9464cc3189912a658ab07910e1944c81e4298f647845c32c9e88529d2326638c3587309921c8d1330991e49f1491723184a95606b27c16c468e31ec558370a618c3088e6384a93613e6c84c85246103fa462aca731c2e4630ce26c9704a88d45c21c4f9961963188514a26cb3046a2e5244493b12648c208624428fe4e43284a91a1e5451394740b63225394910a47c27c292263c94a6081ec610fa2ccbf)
(k 8 18 0x7625426612e1762d8c10872fc4512a10e53c47d8f0c74cc7505b0f28b84a8658d91d49b1175348e86244098112a44861117564184791325846c91aa284084b41898e47c7513611a5645c8d901648d264968612ec4b92a1363046503a83ab06918514952e62e5172363325651d0b94b422e3a44c8d95146a5591143a46c8ca3faca099292a283a8fa0fe8e8b90892555554404491a5d84689705b2cc4f8f20c25f84b9460bb5248988998e3189304b8da5c83688d3041821d8e914e4daa252885)))))
(br 82
(br 139
(br 99
(k 7 16 0x5392627c488850498269c6539736444385fc6b28e5989506b17283847c751c61944a95167c1344a9822ba38c38d911732663591e2242a20f22cd331c6af81ec958b6305470718f6cd84ad5d13b4cc1ed471bc0f6ae92b12b64cb599f0ce91829dcb12767cae9a60338b618223c4524c224870952cc3dae6c18224530850fc338c18d62cca886512a13f266a88e323d13)
(k 8 18 0x519361128c8498fe2260ce4b4a32340fe408b611a2246f07b11a4a820c0fa3f88c9064f9460f64686f2e41fc07f57c0c69da3e5983f90e5bc7194624c3d9a63a41724cc408e334c8513f17629c3789f0bb2244a92207f23e5d9520f61bcaf11e15226a0924d89529e27671a920c6124410a91942a4248548d229249c4d1a619446ace1492a5130f20d2524aea7215213b48c9591f26a49d83704194614810195512ce093544a71b44f8f225434c2908203c8da5388f12a57420941124a484d5e41b429d5d053afe68c8136a2661f4b2879524d684f94967d19054a3e1bc4fc38c418de2143389c946268418fe2bc2727194e14629c8f02a5734ec554e31f40924e5670f21ec478534814ec9f0a926a4e495644c1))
(br 83
(k 6 15 0x29a18231c34c418238f6244428b91d21f44d93e1f81d22e54d0b52309f8d31d21bd510fe38c8f94711e2144689121c31c4f88723234c75)
(br 153
(k 8 17 0x1f42d85ad492041f97e0dc2281f85d91f029b4a05283a920fa1d82487d2541f469860a6a6944790610747c74a8a43a76172af818c9b2ce13c14cc71769181348727e2ec3f89b246a982fc748c111a1148712a1845c87492e48c21cbb0bf2cd4707d0bb1a631c7f0c713b3045c8d32a28f89d91e4988989504ecb32147d1724f84a8a3859a4e326958bf13b47d910c10bf46c6392b60c4ec3052319c2e5212262424f818d230911524f91e13e25ca98a996f24c4854741c6f)
(k 8 14 0x959521b451847cd32cc47cbb11328e2a4c10a91829180fa5d8c70a63d83a8630bb1823e83046f51d232ca2467195b07d1663041f4b927c18e378bf0c12ec1829188314c450638c624248d3b13e30a9e0c724cb3875047c7d57c9d93e534182a389f21c292608b954c31d230b903aa8e3e97623e51d6508388394f5b5831592e42fcac92d172cf891ace0de4ec5306f56c1763e9230ce1ec60a26a8821cb318e27c3496107d07f51d491491e427d5b18541))))
(br 74
(br 139
(k 8 22 0x4684984786709911e2b86320c23d2b0f62ac3063e82f2569a81048f16c13c472ec1230f64697620c379731fcaf92712326c2ecb303f8718de1782d2365cc5748d93609b1f5070591944e44c9814ac4e4890891655449a9a928e4e41a951d891366454504d42951549104c10d228a2bc29ca913516c3285488e2ac850379721fc4d9272442721689ca8a2560b5b268fa724fc4b53357ca4820891172235350c116341c5794f2464ac5151f2a4182b593f08d1ed2709907b0ca1048d01ec2d5d44901a09212861046932368a298213223c959520f61fd07544c7)
(br 83
(k 6 13 0x48432c8d0c71949902f0b42385b0328f61963789f1d44381fc871322a4b311d09908748c21d471bc6446505490e169820f64b8ab)
(br 153
(k 8 15 0xa492224c21c690c72ac4ed6d0a94745c82ccc12722444985b4c1122de8b90439962e46d25a3e89387f0611723187d27c2720da3eada11d23643ac24b44b4691722ac2144516110ed288fac64c849851c872c63284f25a2ac584d48b1b224c84d8b916310e4c83f85ab68c1991083a92b686506505960c6c882474610873062fc41c49ada27c558fa15274a8a1d215f21c8f8751569a8448b92341721828391a11a8e8438fe484349320de2345245c8c6238544ab0b3305270a9843a466087315625c488919762fc9b0438b185a46cd4932484132d48e92428e8658d2244a959441c4789c95f0c124c7f07f27c558598ab1b24846393209921c598ae98e18eb18cb11b1bc4ec8e982548608ab26c30441c9349d95)
(k 8 19 0x4da3e4fc2fca90a94f426cd913d152a381647f1b20b254aa21762e4748a912b3648d09f1360b947c46871a4e558c705f8de5989a8ab2ec0fe4f88a0bb1fc31c8d15226d2309187d4ec4f85247d514c153c3043647d0632ec32a3e8609362ac74aba3085f83788354423aae843843a3e2bc8d8a78af48c558b35d44b483aca468afaaa17eca89c84fa561062fcbd8ab4fc9b0d949c46c2a29588917e3f82252d27e06225a338ab06731c3f85595eba844b4a38c8d0c117e2465d936bc88387b4d42bec892111d5847485992153ca9019d391752ca2a55147c968718a948c235070b311a93814f3052751c5d867246318ae8bb26c2cc5589f1368d81788717e3f8d95ac99))))
(br 154
(k 8 18 0xb62ccb1851c658d92326456b21c545a311f2824646cb0e2362328392b2da6bccf8a2a3e11eaf83185cb4a27eb1896966534934cc1470995b583322b593d1ec31c9f91b29c0b34cc2e56329a4987528e2de4389930e2669f8af12729c4cca0875132b5aa61724f54f09911e1d4838a716646c4280d46d0ea5c95627656c27231c8c91b60cb98b31a64185f0c729c2a269b3e23260851d451321f46095b1762323ab220850a71b48d9a5114264b332210ad684cb3e15ea69721473045588759d17)
(br 162
(k 8 17 0x1d49e8534518af1a63a8a698e2051706397230611e0c86329e3a91709b266a6a460f625c9d838ca72145b1910a72e4b30b317632c6090e1822c61f45c8ea2cc4384a14e3625c8411661849311717f10e5989b2b644c45caf0b332c1462cc579821ed5306588928c2cc9f92d2646c8a912ea3823e9d90e0dc378af02d2a417ca731c05b47d170fa29cd30d314631c29c898b62cc930cb0cb0ea2d86590e13232d3b04790e63823cc729e8b865a9a918ca13f27616d4ec57d3929e5cd7511710e898a38265171969d87529e4fd831474f51f05843796711e9db0617629c4e48c92659d1705c95144ca790751c5853d4cc3129994f08987e564b395b45c4b9471b2968608d334a11331c538b91a68b8999969386c85744b91e106538b997251c25c7190a6385d8da28c6984498228e47c3699617645c6c86f1a63048148c450a91a610641cc704d2ccab)
(k 8 18 0x5986d0369172e47191f34c7486515e0792cc38c15ea384d24c1e4b3156539730d315e4187183ca8e21c6b31c31c8b91e23a6085c88c8638a69968e92d1222144d8890892a25c8b310e4c8a8820c3789a1644788931c24438cb3194ad8c145c1e42ccd31121642b296851d3f0754b5231174e423c71a4e07551c59a56638488a932ca70c89520872a57b1562449e91b24e34c968b91f575041c535190822698e3041175642eca91648e84d11250457c1ec8913245cb98a3a9e41cc70cb34c3a4911d40d329c65897176369410a713d1123a8968852328b80e926638558c716417c8d9665c810e31d1d4fc4753d2da11d19c9f91b4cca08659174b421da90c760419c1bc19c871266591b24407c639172cc5646c4a91d26980d48c98e208c119565)))))))
(br 138
(br 116
(k 7 18 0xb38998a4a4e4b4ad2764f446899a0e574c70fa1965249986388f23e4394d4ac29a5387d2e40b695869a661f4bf09510731cb30a89070ad11a4b45c94d4acc745c49c2355d07518e2929595208731c6d15d25449d170a91364f96a12a0ba0ec8e8b5112254a916645ca5)
(br 131
(k 8 25 0x45d351171b4ac96311712aa885147d48415636a121060de19c9505d92a34c5783f0a629e338a31966542e4891f4425690b92c634c2e4528fa42a920a5212112b292aaa81482c667c9515f484b38fa2fd490ca0bf254851740fa31d175342925c9422aabe8a696a0afa5e61c5593b2d653c5a92a09521c4f8b929a9a8d309f05d23c5195216a2cca690a29a63858d5f4853d058436a6a4ac6649a819c7f255172e42564a9095544ad3d4b427a958ab13b0954bc43a6a02bc4788a5356d2e51716a46812d64517564d483e912112aa93d14f09da4e1962cd2106131d410c74ac166698ab09310ea389f27649d335241f4b911718e19529aa489511a5989f04fa665592f424ad)
(br 149
(br 86
(k 7 13 0x4f9170c253c9e84f86114d45c4aa661330bf2cc34c9f1f449c518d32368ba9213e24c4a9722a2654292a18b6a46c185da2e2e423c8f8bf29eaa843a7a0c24f80ba5d8bf25416c69923292638b193eaf83189f4bd090c70919a64f81ecc745ca7)
(k 8 21 0x3e8a314e15231cb509193e2ec4b8c72e403f94e5c8b52942d4a11ec65818cb91264ec25a5c98e27c8e88116a2a485045cc72e48d15922e0de27c4984684788527629e51c60d6d2bc7d18c2c24687b45c9988b951424b90ea21c948b18ae83d83da8e32c4d90e29ca785a55d4bd4313e45c51c93843aa24984391713e59aaa2ba04513b4d4bb1f4d681f58f2422cc5d09d89d947174a790f5749a8aa8bb16a369960fa42a924a82d5910cb1a69789313e2cc12aa394d276a484aab21643c86595204aa8e2cc2552f4248912f16a31c8504496a4689797201bca960caf89a9724a8930951962d85a90e2c60a38f64a8cb21d0913b27c90854a9a152598318b529a4ec8504a859112ae9a9212469951f40f29194e4cd3d))
(k 8 17 0xdc84ab2638439831262fc18448c99a12638af8599a68ba9224e5386393b25e658539721511094f461d33123266a18fe10931c31d6d2344d899a4e4a863829c8b95a2147f1361f426626d492cc9393e0c711aae96a27a12621497917254a910f021d3b1ed6d0bf214be91d04a8b69962144ccb9524469a909509532ca94f44f4a34d44bca193322e1ec5743e91707b2ec6707d2bc0c62c655a8649c8b82be638cec384f93628a08931c27c7917cad8cb05d1f41e4a71726995a90827cb916a1172e4254c726a3d89a83c8b31523e8a726621413e5c8a315131c6d5b40f65c91a03c966a492f13e4841f4b90b929cad135474a5))))
(br 142
(br 116
(k 3 6 0x55c2fd3314a49c6591f)
(br 86
(k 8 21 0x1830955b4aa98e4bc16c53828e848522648704c92a4ec938a31a64bc3189305b0538cb51d7923e4f84fa9a0a659aaa0c11a6848791b2428c28610fa2cc4a8d92952b09502d8810892550929a332615791b295853aca5153d027ccb10a2554714e1969e9331b290847c50d0918c2652b14e4bc5852711a71847d6d28a54431c918951561565993f242a180fa9991a9e8a70a8863a7250c9093d51c25c932462b23655f27e3f81e47f5542ac9784fc959212644293e28a4083c8992cc9c9a689827d5d0a88b2891a3e4cd5d2644298e0da59831d6520413f47c9925616c264b3184226598fa0ae98224c558854fc698a689f0552ac998a531ca704cc9f09f2cd651564ec4ec5336a6541669993f32a4287d66519)
(k 8 20 0x31c4bc4f8b324627e8988fada3e8478c129c31c650b314e2266387b176508aa8c1254a0826a2769fa3eaa818c0cb21d4709f95121ca9a8614750caca5e2e64faaa151555132664a9234ac2ac51d1f11f03ea265490e152a988f89b2a6bc96726a2f248c5e49f09f15328644c91999266196bc92a564870874ec224754ac0b654b4a5341ad44cb38c64aca14f4194508559332be26446848d791231568f8a8a7659c95850aa62ec9e8978caa7e8986586710a3053320408f5448f93310e408856641023d8991ad22422465aba3046d0cb2569a98e13e17c7d06d0831942ec7d14e28c13b48c6532ca9464b5)))
(br 162
(k 6 17 0x1593122e4b68254998a8ada8b859a7a22e544c744c424acace2b64f5530b94846ca5a12a25e43a9214913e2e463a2e22e5482d5335944a4a5166364a893d4647184091947c13d6149394731ce9)
(br 90
(k 8 18 0x8704c25e07d28c99a5625ed28c118e58c1f51f52425e4ed2b56c31ca719119442458c7d32d3d13b12b21c4ac9f1560874ec2c69788494926643a56364225290439814ad470afa1230a948d927c31cab4f41a46646c84da126a44f8ab4f46d014a562a46a427d0925e2ad3d14920d55043a1246826c2d6a19532669e85d9522348707d10ec7a0e0d9163555951820634f5bd020d556545a5612668f84a52b6055d2546445f8548a993e2ec63a7a22e4682668bb222455d0c729c2765345298e2443e8ca1525342448932d19)
(br 178
(k 7 22 0x2be29a3655323648cab92f2aa56c2c233eb6aa2644232a8a5e574bc9592ae534ada6630aa094713353c4cc89a7a19b4cc9ea7e17234d211192464fc59a8618e13e5c895090932b68a38d329e2b2a882c91a26d171174649e8b6831d791b2c299927aa0a0e28671854c8b9132ba6389f12a2cce9)
(k 8 23 0x2551320e17238c4a84cc634f4ae95157c34d090850fe4385591a11a31c5c9321722cc7188d212504a3b8a0aa8b88491320e2f29e9611172124a89911445c4c8ca2c2a682649520e0da2be15f154a88910551656d2547f11726c2be8b94d34c34cb9018cccada38c5c92abcb2a029cb95e46c8990fac28e320e44c7500c47f2e489857457c5ca66172bc899a9e28561089972ad8284a8a56b68a99134e4142b6a8ec28574b922614844c9f14e2ae44cc71e45845cb4a3644cce309992f6154309512f15145c3a8a1614449a50c28394a06153331c29cd32b21b4853a457445c5387b31c654b31b28c895844a7218e2cc9909f42451cc09d227a256639171512cc5e44ca8e21229ce91b44fc29ca892f31c45cb31172ec27e3aaf225ead84c9531720ca5989e98e1668d92f51d5d04f4a8a562128393b1fc29d271362647492a2b256d2114338d55))))))))
(br 102
(k 8 30 0x2643c8ea1325156512a11714548495a3e494a684d499a3e27c95a1a13e9e8951270a2845899594d323a5449591747c4a84093e23c24e408991fcad14926c4948b94249808aa484d47c2654529a52827d1f0ee49c9e9961020a315a869325f82848f31c59849c934a45a827d2527a12a598710aa12a3f84293624e5681fd250aa41ca50b321c27c9e89b3125ec438a2a4e1c4b50928fea1827cb512b4d4a191a24627e95890a0e544a18a5264d91c613315a26c4688f03ca3e3b8e312a4986113e2cc5f89a98e4a45a9563045d8a7)
(br 108
(k 4 10 0x15d29e48c26aae94d2d45d8ad27a474868bf)
(br 116
(br 148
(k 4 9 0x2fa4f91f2ba2949e85593d29c4c8cb)
(br 138
(k 8 23 0x10914945c9f12211a5385945b48d15a4a91d13e5498e29424c24ca684a87529a3d899aca5293d0288f64ac638a906656892849849a8e8b8ab0a91169a8499661164a93d14731c2547523449c5748b92514e1d41e8518da5280ea95a9224e9d95a4f49f2e411d59427d4f2ba2cc9294a24a5c97e0639265c99613e07d27c3d8630da234478a31162b42364f92324a4cd1718e5c88da5613e2ba6393d13611f4d48d0a4a6a49d1729c27c870a711a2a4a513d0938ea2a4d693d2e44d96506314a468871ac2bc6113522446c544a52ba31c5997e32cb5)
(k 7 19 0x11f2949325a04683a8a52a4b981c51f1dc14a132a2a3e568a893e2664a827cad4842662bc4f91a9e9722cc2a24944c87510a5498e49a1a015e9fa3a1a43d94a45c468d311627c4aa3e3f8ba82990a2a41cc5582350d51c9e89f07513e264b90c7554434af2b42e48da6a15249c9514f49455d1d14215a5288693d2cc51ccb29c27a13e13e8f92723250d3508b8ad2e454a6622e14aa393d2329294e2661569a92522649cc717e264b5)))
(br 82
(k 8 21 0x99947474a19130ca5e42569695a5149a949011cb4955282d39274bc898bf2f61194b4368ea0fada94f05f9135ec4a82691d0654647529ed08bc95a0415158d0bf24eb2a4a0520ca55496af2464a4841843ace1850943284128a8994954428d650af1361265192a0ae58c358630f62c64993b13460c8f89293b2be524872265fa1a15a17e929330ad59cac8569271129785649795a128a1aaa12f4ac969652860feaa919544494575175144bc4d1514d45646f8ba845ab25184595945c25651ace0f69185544aa3e13e9292b0471a64b4a34bc47c9583ea4a5f81c51f04fa5e45d2512f2fc428b192b28c6b45403f34d5d44cb911723e494b3)
(k 8 22 0x13d03ea6a0a24a85d1464cd5f29a2aa4d53b09992a8f96528a49c0a227a348ad0ea15a4686f88d0de9d89994f5352b15645c9384bcad246a182ac2688d26613e2347d1be4a8998ab11a13e97850d2f146458af855a5e2343e9271ec25e4fa760fa9184a92145cad47d1508f89e2765193311a1465692322e44c4a90a03787d2124d43aa564a89ea2a4bc4f45f92114656caa95645c8ca5a0911132343f845d152a4ad0d21bc2ac49c0fd432b47b0ad5942b4468ea09386714e2795a2bc3783f12e42a4a05d2a25684d0fa4b469856a4e46427c8991a4d44292615e5b49a88514f26a4ec10a979214ad552322b4544a3226594a2875264b923a09a1845f848d652aa4ac9d9352725e45e5512550d)))))))
(br 139
(br 135
(br 149
(k 1 0 0x0)
(br 91
(br 134
(k 8 17 0x5247709524c5695915e2361469d85195e2e41469d8af4dcbf96b0b615ea681954d2924984745792a12a9a94529ab096217549424ea5975534ac8b9236ad8b299a0b95342c424daf3325f4b896d1391722c25892560d5113713b56d410a8962504a6a9212314946d35069236528b12a624c153494a50952c4baac224a5048c98929211a2c4a35356531426a5a94d0a996223222c26c2986b24c0f29191b16c54c8c8529354948d8d223684aca292ad98a2eca70a789d857d355252312617259a9a29ab08c1a8259515)
(br 140
(k 7 19 0xa281464694913708d091274c1a4a29ca294a28aa68a29626296d59405955d3148d07716a50852c91274b6a4a0b3153525252945254515218a608b1058a6a26a498af142162a2a9a94814ab2a4a2e4589592b410215e5a8c11665cc49a524ec56a3a0ee0d29292f112668a5892935534a886685296518a2d443a4a9484ed4d474294b996526a65cc5ad64e407952cbc9494952117926e29a9a962584d9)
(br 146
(k 8 19 0x29a10214aa483c91a4e4c51321729a91d0524ad94621c35851b0225426ca72d4454a912629603b94660d89246cb8951834bca095314b12aa798a0cb8ee26cc53352909492f2844a45ad4d26a2964a5235242b6c09262c2c197604e8954a4b5029a5189b4a44a5232a61ecb52da2345291d2841425d95a2924bc3c94f0792b4244c1862d4915b24c48c532a6a58ee2c624c8b14921c2b629aa786b1363488d077584bc94604e8d29484e8f2294469612f24a89b9532469c98a1020f252a422a6254c28ad093853314690b1881314a98bb3062647709aa925e48516666aca30a6ec6ec1a4528b56149ba9614a264a49352520ee34881334242528ad0ada962651d6a456c4fd492725443341dc7315aa5b2e584d9)
(k 7 15 0x165314ad84e84e9622c25e48d454a9a5e08d14a8a95a334595292da1828e9390a30b92cc8e8b518a564669390a598a33529212a68a8a3612f28c6694508e99a51424c5994294894857a364bc8ea6a2b45c82c69784692f28c90a6a26a669552722c64bd292b605c99a4992312911a51921534c515b1425ac9d85aa524751508d26a2768e94136531))))
(k 1 0 0x0)))
(br 91
(br 134
(br 150
(br 88
(k 8 22 0x51c3a416d510ac8ca2157f06528a49851d4f2ca52d8f14f56c7f1c64cc3264dc7f454b309e3142c8488a520e26a212b295953c234838be05b1d2ac88920e5c41f0a790a134348c987f1bca2aa614f34cb9254042af216d5946c34d0710752c565391d21392b23f8a7947276838e909a16d7f16120e9a85849c94720ea7991226378da2e61532cc71a7261c52d071413a45ac498429822543162cc931a653d0709c96641c2c8d21274e4468b615a226469d23f824ea89530b351d390a5966838deaf83a55915962456d33173266584254e95944cc9c96150471a7e0c10992ec9509d2e43191e09516c39846cd349c498bf95a24e60846d2717f2cccd08d893584838e927449c49d47266ca8cf90a1475c451d59147126b28a8ab62c299aa60a52243294614a454569792e49f034cb928e4a8850f22946285b07f28e4691508928caf)
(k 8 15 0x50451ca722611350450459ca529cc105c9131be9992624a14b10ab294a1a646d354545c419452a825d826a3884a90a8a973232265590a7133504ad09aa0e09991b5049a8ad51c3a94e2721132947724a5d99a38c214ba9333125ac91851d090d64e48d9b119b0adaa65cd671674cd41029692a8246c77146255232264680a628caea963b83c9330c12e48caca0d2318a094b33446c9c8cd4d454c5854b19a16159d4148c26c9c96115a2a6488a98a3ae6388a3a46ac85794144ca53144cce9))
(br 87
(k 8 19 0x5f1a624ca388d91328e4a84993626aad91a2f22a22924aa7256c8394d54c14a2d442961224205070c6534a32c43b83d8a509524c54c54c9515144c254a50a094d54452a465d84d946608e90d311a5c829a588379721c44485892a495510b151c3b8e927456806e3891a1ac3b94b01fc8d28c918ba18c2443b94b29448c810ac8a5a46a089194a1023182349322c24ca31e408d1149308d48c48d1b2c45044e4b994b2922e6525514dc5892314b4944955b44c2465881c48d12627491a6a2a64892a12a24a1463491929412528d351d452c254795642469a90212628d4d056a9a8985195908144c1dc8d0591952921dc811e5411132464d4b084aa3658aca628ac89b88115948d4104d9464689509b96a20446d234d4254931a6126568a903c8d3234b91d223611a9a92308128c254b92c515)
(br 164
(br 88
(k 8 20 0xbf9730b34cc49cd303695a3142b4951824643514b2fea78534a9a460ce1ac0c60de358fe52c5bc9f54c398718b69982b4a9a9a46444a6e4d42246294628a236518e34e418aa68529c61a6568a7a361a6b991913908a534534b558433452945305272142244fce314e1372540f84aa4e244510999a6272a295a04889d5352716c3c84ea2a13f0fe4888f2126285144d4c55c4cd07f28c9304f8f21bc4a86d0b30da1bc9d83f09a544d32e432a5284e4aa99a3a4b0aa22a2ba95d2b202d922a392a08122444c9509f26cac93f2d44d5410b95343a4368a8aba33441c850a9254a08a8a6ab282c94d1824e8b09352825749f89aa36ad8b285c8751fc0feb29550eac499515320e13aca89b0b62e2bf93e2fe478898d34fc2d4898e953459452a820d32e447a6a2de5fca6a4e9984e8a7849a0e4a8531362364484a96a3a5150498a605b236408f60da4d85c8c61225a84e4b525417ca331469)
(k 8 18 0x553043484fc9994d3043c93a18a2624e90a2245689113909d44c0e321c6551331444ca596a13a20a8216a37ca31520d8a7e454ae91b504104b52125684e8ad254236628bb334749020b546c669231d22e4a692756421217666aca1468a853d23126628a903b83b8deb78a306918aa78df62428c31499a963354111519a4f8e911514131423c31469624b283b88127446c5c89d254624a095220e6684e94d0a312a8a93e22a748ea9a815d1dc5c98aa08628f611214c56446d4127e52c8998a349510ad8ee544bb08915a4f853c2d88951c3b85189b1161bc534ab0450f237c5586f0c608aa98ee1821a4a089fafe2d852d231463341bc771ec8998a18242aca0873049c94d12a3a41533351b15341c9c94d1d2b78749134fc44c5385b15a25429ccd27c2e4629be99810eb39592ba52d4107710a2244794b12ab283c8348d64cc5a8951a616c428ad27c0d64f9253a5150c10c12265647738ca5))
(br 157
(br 98
(k 8 20 0x5882053f0ad0792c44e9261261a48392a26a504528ee2d409d1356d04993a294589722991e13a17809128249ae61262995b4fc5f11616148c630ab14152d530a69395bcad8de19a1392344a95b23c9f8479622822c45f14b156b3a6628232613ab991e0fc9bb1e17611e1bc6b2e6544a396f2b6a78a30bb0b28f24645b0d210a16cb10cd122498299160710a0a463b8d654c428691231ec2349327411a498228b126e9195a16748c5893731e318504770ea116bf84491a08a5898f28c7f)
(k 8 19 0x2c20934e4b08b552c34d7f0268fe2ec4e49f20e66898a7e999af31e53c24c2553311251c598a313aad8ac8a999a28c5352317f1769986954416c11e49a7e1bc1732cc5aa7e0652cc5aafe11a478a392328a568be2da2b43b14703faa254d3909faa28d9072542464aa9e2fe14d4e4bc9595cca784a84e56d1a649846a9e12a34aa2b78a78b995153424c8f4dc3342549d12611a4297226e5848e92756c5fc4e56d0bc9392542991905b1264786995a2e5910b933434d672961662364a84d17f272b98b92b632ea6ade998a789c92a4dcbb2c4162a7846d4f2e453c890a7972162568891332d56f14f41c2ce839592eabf88d8b949515))
(br 178
(br 102
(k 5 14 0x1350ad50498a365fcba8b4ad62626290a5442e44ca4a3a4236998e924e4945291d1dc1dcbb)
(br 66
(k 8 19 0x25413625452cb99724e88914144d33146564534474475793125cc5c94f2b2939370475612a60b323599194448a2b1231246d731724253323209f9669989992a23c2ccb92b628d072c441c4684490716120e999622e4928df24c29a5393114129a5142c5132629991d10256852cb92aa534548ad28e4945344d4b149c2e53726214d20e58a668a851575026a9a589c614b146a68468a326e46ca5a4a29c28c609612c4ac90911b1263049196124a9a83a88d22c22c3b8891725648da8237cc5)
(k 8 18 0x4945182f2a685d1949a8a691a29c448a29825882e23caf24649889116d0c117d0717911a9298a0ba3a852d0718a29a3a8a32b24d4534455252b220e9a919274608992e438c629591592c44d44c9252e4950a8a3a4c48c8468b1028a66899720be8389508a972255252b423a4d49505f31405f5355f08912a29cc115f5bcb10a71123143f0a696229626aba982564898589529f80b2a693524a5049d17312a608aca624783291d27c23a4c95ab0803e9991e0ca4cc8a85995a3047f13e748df)))
(k 7 17 0x21248c5c89524e50429a52d6d2824dcb0a6a060a6a4a8a093a334c2aa21392548f0b912abc8a588e92a4d56f13f24ead89caaa1721624684398223a66834b2a19a234650ea23a4a834cb115b2742c4839522da6682549f1415bc8397229a3353f4d5330518ad1fc9f82f84089d1463fa820c12348f0b593f17c28c7f0ab23d3509ca7e5441222f8a6a7e368a891e5841b4c115314683814c910da2c83d92a5898a18a0be23cc138c564df))))))
(br 131
(br 138
(k 8 22 0x98844902534928614b905997228d2525a4685949691a2049508115e4ec318b3126568a112503da9612d1fc3b88528c978998459a62784ea425c95512a172508a595a528448b927615f18c4d5334bc28c7b09503895f254a329a58c3b853019a5e2241193b0a623cb7a664683f8af3024cc81314274a68a68b511a50834a5a5b44b55509798a529650c5494a48a94a42d42a5491352e45693125a7482be5685682fe9995a484949024d4291092242b52d0da27d491521423289685f25274857c379662d4468650da56c4f8e905c4ec598690ec24cc50b3094b121094b59d1d2584128c20d40fe5788506ab684b4e92342524e894adab48ac9712b49506d0b2961254a0a5a2344b41fc4984a8de4e9663a414c1bc9f534254ad2e4b1)
(br 102
(k 8 18 0x14c8d2b24649093517626a2b24c497a76998595352c494869892a52113494465352ec4d454c1992f05d1a529224252449621624d4855244cc2453529a58c8982e4468a54cc9d01dd4d26a2e49d0b92144489526404f53c4793f0fe5b42749f2544cc9f89f3a42252f1132341345ad350ca8c89a9769489487714a26c22ca308518c294950aaa664bc3d8634d4c50b309a56c4689b11e2e4224850b92b46296296851cad94b27ea68a39252a694892a7609f53533145484494a293208d4c5591332c4d9)
(br 98
(br 150
(k 8 17 0x22c15e57ca792f22d6713f25e9988981243791a465b915516d235090a322656c608ea23253c9b4a414f1c45c8ee18c929130771bc1b828c910b91465648999911315a1bc4d8a30d6b891a11e3692122d4d05c96d2c24648d0af9460f64a8ea9a85744942394f2264885057f2269890915d30ab68b6a6a15622c6d1592548d0d222808a2bc8d0de2da948ee18c2448993325e5944a44f2545105794650428c5586f11a3b86d03f946255930c6090acacd94b11a50453ca358c9785c87112a9982554b1168994a15e244b1)
(k 8 19 0x40ada5048d4c4b89591534844c41c4a7b5e226a09550af56c2be61d13242b6a520715cc9d89dada08d0eec8828c8d5b4930af08528cb94d413a578d911325e26d290a12e429a4d545464a514b04086d1bc4d8a30a307c1ad710c60c6458a588e528908b609d2a628c790ba1d4348b913b0b95948d5042a63792f4a414a44ca0aca142c093b07728cab03b9469aa4a15a4a4b112515d4d4142a29354a424c5191a06f4a49a88513c588c38234935cca993b0af49424c29529594428b15b495))
(k 7 18 0x9f95b52c378bb29452d4d1326c93512a1a694893040a261d215e4e85191349444cbb4a4428a127610a27e8c9294cc504949b229646c9c90923254457c89a524cd4d0892c42265d88ca6636494a8a5a80e60c24e83090a08d0c25995b24407c9f2c45788b0b113a4c81ccb113a5344c84c8ee2942348b2e4ad0632ec9a9291823652d))))
(br 116
(k 7 19 0x4dc11d5546244f88d254ad9512ca56a5a4a432852c8ca3a51d13044d4d0535132aabf9972924fd2d13653d2933444ca502e8cd594408c2919066949132822544691d28e9288c96a066ae662ccb99d14a194c2949065494b08a6a326c89325a2548ea6a056a5a5894f13a23515)
(br 132
(k 7 23 0x22a284604a28b9a6a628285152e62e412f4d48d09b95e9483a824d352c246aca5ccc529a9882751b0a3889162255352d44d4c5524053d4d2142e89315e2e54911a584a592f18a9b9591325ccad0a11292d4578569628e88e94d2664546088a97208d4a48a9332ca554b09350ea5245898a9683045b4b518a9994514911d18a99a6a23a2755129a8c8274b118a304e30a0a5a55460894858857a72a29730ee4a84593a28a568a4a9a58513)
(br 113
(k 7 15 0x22652ac20ca2944b52f464448b092a4c40b2a5aa69514dc909412c24e49895a0ad0ab1dd490a54b49081c89d24c2551d1529288e9371254e4a295f11a6c82ca48c9d44c9093906f4bc4bcbb1b228c304534988a30fe5092510a2346ca8a24a3653714924a22449565464c501bcb0a5e25a9297252515)
(br 167
(k 1 0 0x0)
(br 88
(k 5 10 0x56a720b9af29f8af8ce58c33429d392924d4335375344fc668b323a2b5452c28c8b9)
(br 137
(k 6 21 0x2b4116628a11662b63287713a494b089515a528a90952e44c815a2954b08e5fd252e2564d90b914a304668a098a9986c91a2b627256cb0955142a58494d95449b92f26625460a3a296a3929)
(k 8 23 0x16352428c508a912a928948c65a81191a4579462843989b2d4b9a6e0950ca5a8532e6a38a995a2cc3f85a92926e9989313924a12620428d250c64cca9854cca90228c2883f8ba1d5374a428c3182b4634dc9994a254c5028d1d09f8795354b24211a4dc4dd2903f8b2b68ad23a5e4cd05b49b9293354d4d5191720c526a2b490a9aa495b05fc8c890ae64e85381e48d3144648e8e2264cd0cd1465a8908cd2b54d27e9885284fc1fc5394a1bc4f96614a09f1dd1d27423a568a913a2d84f8e60368b91e45313e3da962de284264ad26a282478a98de27d2114d13507b5fd6527e4a4c514b2d42940694fca28851944889fa8227ca6935172c29290c50b393a4d51d1220ca52a320a50e49b852a826242895a15a4c8a586528a16c8133414159cada966bcc384724663c48c9bafe2964dda9027d4b1fd9728d251190a331452c908a326a92ac26c894822c5c9461465aa6e26e498b326655515)))))))))
(br 88
(br 154
(k 1 0 0x0)
(br 102
(k 1 0 0x0)
(br 90
(k 3 3 0x21a0da528a9)
(br 138
(k 5 11 0x698a58aea9210a284ad0d35ec57c96a1a25a41d6d056a1aa88a931c93929)
(br 82
(k 7 27 0xa30ad4dc7492b176524a28609510c11654dc9f93b24ea492d047ca492d26e49c9b2766089693323a47cd315e1fc46a72183305452b22cc4e4bb43421a6987f28a5c82a4698c7146868a125e6282e51f266595070bb4a4a08978e92724dc1829994b24e2bc9c95927e31c9d8bb4349694917251462a321d21734e45686f13e594474e915e8692f1494a48c94120e4b51305786d434a48751b228483929166a6921)
(k 8 21 0x7491904da6e5b4a892b1a644c8c8b317651c1a627c8398215434c631365b4a88c709b1a6a9863a3249c5da5a568b908c8a0a3a1f4c0847c4d87f5c48e96515249c9508512a2bc568ca1a4c105d1520be698ad23210a9398e12a5c8bb03f98e2e4754342144a91d0ea2ec3a54d1724649c80854b4e9272254569070de564c715d12d594a08ba895474c08ba8fa10ac298230a5c8b28ea2ed0d10d1724e91a12b534254a494d14912ab9a7223eb698a0a69292724994f1422529798a06f4349c96d2544e49925a47545))))))
(br 85
(k 8 23 0x5342e5151325141729789795a644ba9214949c89788f14f090a76478a7a5e9282b44f04f47c378929a63221bca788927223d2f214276aa95b29224a5254f12f5844794d454c508a8e249446a3a3a426a4bd4d41c22a749662bc3448a9352d42d42a53514e4948e98e09a9722751516a2ec6291328a4748fa1210a0952266291f49415931451a3e9c8429a62642d44cc0ee8f95f19c0ea53c5acaca3e6253513e495150c223e4c84594e5c8d109aa3e4743b8932244e8b33a44e416b28cc54953b04798a18a5697618e9689a91f1024745295e86826623ce908f9d2464939352749ca1a46c928c725241c5a8c514e2eccd)
(br 82
(br 87
(k 4 10 0x5948e9822244e8d92524948a8b5)
(br 141
(k 3 3 0x14945459533)
(br 138
(k 7 17 0x9f11e2144b451a5e718928c54dc20c5744dd25314638e912f27c688d347c1fc4f89b1221d2518d32b4538689662d414e14c6994723e2cc569250534b95cc5aa567493b1a24b463a1a13e256bb8698a313eb292f16a4a50705192f494bb)
(br 131
(k 5 11 0x2d4568a48cd07f4d49c8a909d13e23c9f94d2e45a8b328e2250d)
(br 134
(k 8 23 0xaf83f913494c5069a260d251982272599c609b13e2a4b39591667193a1614ec9999f60424c2ce609c61c65689f17f334598c7172b287188511926a9984cce919a2e5650c116c6294e0e314647862a7e27ca68df0fe1c64eae615a5d81fcb29812ee5744e8b916aa88ad0a48e92ee5553960c4d4595492729989aa7e1d24a874a3a5042a2a39732f65dcb591d2de594aa95b07b13e3a4698df4fcaf937266898748c6a72ac82b4e91a63148c860a6a14c3384fcd32763148c9395fcc994124a669452968f826cc688959d2d)
(k 8 26 0x60c2326092705c92760c47869a5e4dc5994611f28c5d12725a182978c734425e5c8979a6644598bb2ea3584ed2f23e25e4798a11a33e2049f98a4b47911f25e3141f53921c314234969822e45992a9289cace5642ca0871269b88f14e28e519a21374bd552b6266276bd8418ba644b2a322c22c250a5612f4ec4292723e9298214659a3a3a418234cac92913e29c598bb0fa50490a9227e57449c6292f5943b8b3176504a88182629c68f8a491f4a450a4a534b98304d115f3a51d25a8983687d2ba1466288d172474d904a8b3a6e5b53911a49c9589ca26524a08b09760a307931d5117650493a5e2f6928d90518d94b4b308d2e444cc51d24848c94d28a568a391f1365a8aea6a04949a8fe6c8b2a2613e5193323e5992f0a13045689b14e31c5d8c52aa5048c94523a4b4cd))))))
(br 98
(k 1 0 0x0)
(br 102
(k 6 19 0x8e8c125213a59820459a52264a6a0e26a2529386314641c4691936438cb928e4cc6393e0c111aa88608e349c4755f0e32b44c93523234c4d8b798e13515a8fa1a21a5c8699354cc930892d4538bb)
(k 8 26 0x549d209791324a49ce334444846a2a5684a8a91422725449692927c4ed4526a14e929820ad47c9484aa2a578274929c6454638568b78569c62bd0d0a347c535150fa6896604a84348fa3a4d5330ea544434a709aa3e2b44cd1d4b4c10c14a49283a86894e27cc70b298e1a43e8852b24749489114211d31c9513a8a9d215a3a4839350c71462bc99a1a4c9260ad47ca288fa4a5d8494ad3641330934549ca1a5749511f13e1fc448d917629c328992ce254a592f031208ab29269a93314e47ce926e4bc27c952624eca0a2a5648d02da26686926614539412e22142bc993a498959234a4919242254aa935274a292d047d414344a9354942144c92d12d27c2e65949992726e214a493b2828a92d176a694509f2469295a5c82a24e91a14e948a492911a8a8991b2224b5))))))))
(br 135
(k 1 0 0x0)
(br 142
(br 90
(k 1 0 0x0)
(br 102
(k 7 27 0xab85fa765b93713f1372b4518ac9564e45fa3e14a2757b04096e4483f8c113e2745989995627e5b83f89f32d5f08907f295350c103f89f3445588d47c5ba262ae1029991f26a2fe55a7a26609b0458ad514d31968688d47c34cab16e2cc639212ce045abe34c4cd2b434638b34dc14a8f93d2962645ba6a4bc9392924c71856d3d2668d8d917629c8c8b1)
(br 91
(k 7 21 0xb10e942490a46095126294b795f1624dc234cb2e69988515e51d0d131063032a7e4c8872b4af9b213f16224d334ec24a4ccc128e13a5088b13e042a1a4c85194e1bca0962162908b313f3644a5571be89827422414232c9d4245053b2629f8a712621a2848c8bf14a9b9154cc899520a7304529390c121a18253a32364305252d65048a8df1162a5271131429791b)
(br 88
(k 8 23 0x2b4055264574d32661945d93a32d1928a5540c147c9589695731c6595a2a4469354243a45686f28a8982a648d430c73a5090de1a64c95d254424a713f15aa089ea3623647c10caca6e15f2325b4a8a6603f95a9e8a911a1bc4c9612425348559432cab93f13f594225372544cc8f869a7e5b4234a915727eb29376142ca99899aae1bcac92112b4fc34d1b2a244c8faaa049a6626cad09547c47ca911a23eab95151411a748cb15226e8c82824e9d25f91b2a22ec750a749c4cc3048d51c47c9c9274d50d023e60aba2a44f8a717e8c823e6089f1f4908a91668991b0bf0bf2ae3e86115e24c55c9b95b2a22461d24cd3b47ca389f30413e6094e86848c9998229c6f04cd61304539752d650c44d2f31c5d94129413d4bc55d434245992723e29d15)
(br 116
(k 8 21 0xc755d3302cd372749a8ab05ac9d55c9d8c705f18e2b43f88f156498ab8c132d3343408113b294968a12b215668a6627cbf1662bc60a7e27a979270bf0a743413b2fc568b592355d0d1a2234539354cd1b13315a16527a49831c294a757c5acbf13e2bd570cb4ad0d09d4bc93a3209f31c5f8ab9524d51515d14e8982942be6893e6084192526e28c5788d0a291612626d3327a126b594114114a4f85294e27e4e9820bf2664e89312a2349908d11224c3e89b93229c304a9157274d11252ac5144d94113e2fc26d3f14e2ac578991a2564ad4348aa3e0ab96f2ccd125e2ac578cb18e47d29)
(k 8 21 0x7d09d9769793228c4a84ad1f1465cc5092d2342ec28d1f1232bc50826e1331c45d2564952f09793a544b0850aca49523464a38950a124a2bc31a260a3a96b09392ce44c1468f91321d0d294c113b052a3e30447c60a26439270c10d124a899152129195a11a0a8a262c249c9f92f2528c94a2564fcb393d13f54c438518af2465744ad1f4ec0fc3788709d2654729a8690930493049a1a2341c49d1422b424a439272725296609d94a5d9b20a396616647c545132b447c9d12a6893e27223e9283b94612a6f92f22623e578aca4e294ab0508434b59274ec6f94a15d2952f12f44cc115627cbf))))))
(br 91
(br 141
(k 1 0 0x0)
(br 145
(br 134
(k 8 27 0x84818ce34945a8a704d2641a49d95319a31455c850871c63153f16a0f6276a7a8e278428770bc13d2713f4dc29d5f0a08e30e327a1a45c962214498a71762cad48c5054996254d4893276a8a7e29e1c6102588bb18a66c52449aa29f98773c24c2c471a7e53c9694967c29c3b24e0cb57ca793718c18c57d3f1562a44c89f9264b4568bf93f2c5570a51334fc4c89fa9e49c5a8ee0851262fe3153f2d2718bb27a4549393b0ee4dd7b23c4dc2cea3b3e0b13a4659252ba50453a7e1d210921474abe5a45187712d1d21dd7f15f3146c8b919a13247aae12a12a9f96a162938be29e6dc585532ee51c939372be2aebd8de13d53c318b9af60e916299858932494628d914e9f844cc154c525670cb4dc938fe05b0f259c632a252c9e88d1570a5034a124d49527a31855cc157cc516213a4c95e2ae294454cfa6a5044c8a893d2c4718af0e34fca38d926649c9f)
(k 8 25 0x12f0b950c18a3ba4a27c54a2a484988a485ca2a1812a69785dd2f55c9b8e914659c4f862a2a53d251155b51907492a13527427525162514494a484ea866089889d2bc21c58aba628810e92a44fa125341b29a9152d413f314bb86f11e4d45792f2ce51ca794d2821d4468a913e2552522a9e83691509d1563045389113225436a4a0af1422745389955cc091a2c42549f04645c8ee2144a8a129292862a2a528305252a44954d09f98a9e89296a4851300ab454952e2174b91627193124244d2d1130b94246284246349425a84aa61724949e8b129a22a528afa262549787552427a928c54fc314810ee22a3a4a90e92124f862a422d48c95a13e1b29f92127a13e4fd2929e254cd))
(br 148
(k 6 18 0x11326653ca4a0e504cd04589ea6e41c9993f334a4871484508b113331457c9ea1218a8c8a91192d40d2b786287f16a23c4f8a913a2cd1319a4ec9794f27e42483a4a03798ac787711627c5a9071662c515)
(br 151
(k 5 12 0x155150a544c578a99414b44b4ad1325c89e83090a2f23b842a2a57449c931422725794f31458921)
(br 154
(k 7 24 0x86816a5481a47513e5c899857ca7a0e1853b16a55c6591a748854546093f25a4dc6c92113a2c426e6c99a31416a23466a3237cbb96721255ca79472762745d8c520e92830410a5895728ea7a1a29e528df2824dc98812a4a364434af98a3a46693b13341c5a84aad648527)
(br 157
(k 6 14 0xa691920e1712948c83196251c9f88395927a45445a5a0ad4cd411334e451d21053571272a793f4949ba1a24a45527)
(br 160
(k 7 24 0x2c50d04b4994849e88128a2c53311a4c492883a4e2145a90918a2943149087510a29403b27e4e98a2e42e8650ea3022c2ab96530a4f48d0938ee52827c932b4428cb09395a6c96720e92886a662d46692d162898939330ee4b515)
(br 163
(k 8 28 0x434928314a58abaa61725f86292a14a534a911659cd58628bf2aec78b313e27ec08a595a32d2501724ca4a9f93d2865149c88d5949b8629451322952116a33513133454485591212c4494494af98a0ad5356504696544c609021d44c8b519a564839154c40ac8bf15e8386f2e24dd0d242588a54b424cb2925133524304495452549c860a9e22450860a7a4c41452d17225a568e9051a4a629430928429328689f98a4f45689f32a22cb593344c668b514945527)
(k 8 24 0x54d1918a9b93f21a23225a2caa79571be4dcaf9312324850d4ccac815a31452a9a22c6684fce32b66f8b557c08553c25421496962538a5a662e421a9998a37ce316a33427e2ca608ad25a14a5c9c6284498a726632ca69514946caa6232434afa4226656d152d69388a82ac8c9394944f5772ce1fc4f858c5ca624855f16a33496aa628a2a6989390c54cc9b92d14a2cc90a9a50c2a69693d2424ccb1086aa60ab38c156718a688495630e3d87f3146c8cb54ccd81a54d2fc182364e326469a4a2325895f0c5242ac8b519a4b53f1be05853f2be868cd0c21bc968c55e40bf21a5149c98f38ca8aa69288b16a2b2998df2d693a260d93342cd150b2a662c496a1a26507)))))))))
(br 88
(br 102
(k 1 0 0x0)
(br 154
(k 5 12 0x958a595f3224cd1913327e10a2bc96a9e51c9c849a4e12307b53c499825651f4344354d11950c4cd2f)
(br 151
(k 7 24 0x84a868a8b529e4dc8f98e151424b094d1322125a9794ac93955065a268c95327e524a093906285a8cb1825044c98e899094a48d8675092ce464a993f2925049c95d48c3141264ecc51f431c4a89f2325686f13a46ca7863a125045aa7a29e4cc54a0e232454898950ad27c948a518a96921)
(br 145
(br 98
(k 5 12 0x1372bd0927aa29332c247c908a2933464575390af17953d0d)
(k 8 25 0xb54540c20a95448a94f13e25ca391f2d44d820afe14132c20467234234234cb34c4acb93a45191b17616507f3561c6bf95308f49caea8a2d42092a534a083e8992662d4a69412ca4686930428253c4a84aa667491b1824543784a96a2ec9d0930ca214898b90ea25434d7513214e2be34c8524e47cc70d36145651517632cad43423c23c23d330b511e8a846a7e1263f88113e748b91150a912b3a46595916a235452a24e49492a1425149c94110d5345d8cb23e5695d08d07512a5644289b3a45183f89f14512a6395a454454cb1432ec5ca5a29a2e4968bb16a57450d15275090998af13e694638a78de13727e4b44d95324e6094e13e5c8a496a2ed0d226504a5032c9d0bb26ca286594d0c72d4a09651b22e4ac94523493a1a0d30d31f434ca713649d0d2ba2caa08bb19646cad2862a4182748b519646ca194d27e8c9392424a409f5050d2369685392a44d3d))
(br 148
(k 5 19 0x9c95e2845588f424909272861828f94d2324cc8a8ab9272d44e91b0c72568392d)
(br 138
(k 7 14 0x29a2d4c7095a9a89831d2b5745985a93307f15213a99a8e2664ed070b544c4cca7a3228e5951b0698b55c4a78a726657d1f25a15207b4ed1b20e17e8f8a317216a9e92d5650d04acc71332a44694d12b29aa1a8e292292a6a0e14d31d2d23210d5353d15f44c16aa493d46d09)
(br 144
(k 1 1 0xc5)
(br 134
(br 79
(k 6 16 0x3fa3e5145053920e2a4a58ac9512a62a4afa7e25a89834d4111f5c432c9b0fe5b52b07d08d8cb1f4ac96b34c1f47f0d34b44c86f4ec0a52d53b20e4e4a793f4644fc8994127a3648da9a4cc93947)
(br 85
(k 5 12 0x10734c31c8d1522828f8b518a53446d1911f44c9d927)
(br 55
(k 3 5 0xa794709349c8988f)
(br 49
(k 8 19 0x2651b16a15ea08811262a28388dab22d624ca3a665344b51314121212616a9daa214a09924c9516a5487b2da26c62a560a516a4cd3b27e8c89b85f9372de41c9d94f4ac3f93f1414b44ad13236a984789693b20e5f94728223244c7f2365bc870514999752aab887b2fa53d3b132276b29592121525a854a823151f24e107504628a526e16a53c968991c65046c93318a9581463e9454eca093318a4245aa3e1964cc47cb518a41ca48b94644dc9993b20ea9896a262662564987f1965449c896a6e2a44b50703f95e4b43c90947c24d1318aa384c90e49d5f)
(k 8 22 0x28a2cc899391525545a93750451c196a3aa25b4698c514a282a28a08812ee3d81fd472fa55c528c52ea12683abe28e969394ac204a284ac6d08490e5045c5392345049b952a389308534c4d84398a8f846842a828d85984fc5f94f4cc234a8a0e2949b89b2369691314147c6281d2998c551c4091f57d651511452828f95f0a0a8e2d4df93914e9581fd474b5590528a3a6629c4285496a53d2b2363154d0aaa56256a38a385fa369989ea7e196a093716d13634cafa5a15257d1318a24c3faa61522666985488d9a657c8707d4dc2ca8da822b25a84aa0e24c2aaa089529e264544b54ac264698f629a46c4cd652821465a9452340d2aba9c9750ea52434d4510e55571132184549332822d51f18a9d85ac99aae41c5953727e47c2d4998998a329a368b30a50ad2642a4b504b1844ccb589919625c5d8b30e412c7d21c5ac5d13753c564528c71ec4cc810995f42649318a9da3212651d27)))))
(k 6 24 0x2124cc9595324e53431c8995328e42409f4242e9772d653c3093314e264b295a24c559072265051f4b48d8564b58930de2752d28a8c8a5093a5a9d8b5)))))))))
(br 85
(br 148
(k 6 20 0x5252f093a729e93127e50ca78aba4a1168f84f48fa5e8c812d1f424c51663a44e84489d2d4345070b546c4648993d25a2268a8e913a2d45191b48c41ccd)
(br 145
(k 8 27 0x52c54d130ba92a10a89a7e47c9e8ab94911e978898f662891172275251d218a4e4a892f2be49c748b92b22544f92125a51429662a1a56821a262624b69572baa58b5a2612e5698a23e43854976929590ad4b4a0a1225a4c8c704ea1a31c538bb18a66821a688c7212525412d415e214e328e2ec5a808f314e329e59c8f9472a2928b9434668c72424b4a5055d1f1a24944e8bb43442421d4b3145181a4a72d497a6a1a950c9a8db92f04f10a21c9e8ad1574bc0b64298f47d253142b4b91d2075077294b91462b4b094109998a2b4b296728e18aa789f494578d1176868c71352d51508d16a29421a27d152e46689d53408d215250979134949e91e27424a629763a44f85d8b9344a68c715a2d4848cd1354351905ca2a3351b)
(br 151
(k 8 29 0x895551f27e49c5689398a08f23e4fc929a71126289ca8a2947492d13e2d64cc4a8a515226468871a4a5ca264d418a494e34840ad29e1dc4f8a117e4586122604aad6458d312c2144a8d325a5746f2e41bcaf0a324c5489d10224a44c5793b15f0acaba2045688e8f82bc8f0c455c8fa9e6284486f8ad29e8f8632ec7489684b4b92c2172568519a28f88fa9e56c2e5250c524a8c847a262bc1dcbf1d24841dcbb2940951d2344b094f2e45497b13e274224c510668cada3e49c98a6a8a8484b941c254c71133344d5091152d44251b)
(br 154
(k 7 26 0x16a2e42d42a43b97227d070b51844cc934549285c94e2de2fc5aa364fce90a723641cd11762749d814a6f88d1222a4698bf03e92a83a2a2746391b16a00bc22d07454c78950ee5042349313e5c88927e748bf05388d2d49e85d10e24c5f9770b557c2d5470fa688af13a2cc638bb27686a3e0e347ccd0972320ee8a842a4a62818a92a7654d27)
(br 157
(k 6 16 0x47c12a5d84951f09f37cb90bb21c37c518f28a8bf18f1262b521018c3ba2a9294d272628598ad81dd4b47c9c96727e53c8a86895a4c48c933314315570bf5350d)
(k 8 24 0x4cc4344cd132724690708d4b48c844c8d50c9f92153426655c599395349093f12547c535072324b4a50a349c06295a8692d47c49cdf14b53449d1505acb918a5953d2ae514a69672924e498a8621a49c8ca7e0c547d3324211525a49d4d44c83886a8eac82b286a8e49ca68bb2641390e34c45a9270e32948495955c96a262624b45f92713e868df0c553c057862aae9292744ce324208e8c8bb4fca389389394a9990754c10d22aa394a8d84fd250e910d214aa94524a2d46294b14a0e94fc5a95d29657c62843471136235392aa4f44352d262b59430c506287e5444995f2b51547c1362345c8a92a22d42a49911286a3608d47c5685a93a3349ea8e27245496a1205c94516a1bd1f2625f44994725a4850d14a3148a9134cc17e8f93d1028389e91349d41))))))
(br 82
(br 141
(k 6 16 0xcd0ad96a1a22ca609331fc3345a8b3224919530688d698223d3516616f4d54715e48ca7017e5c96a48c752564dc9c85994e4fca98a8a8eac83045c8b315eb292111947c34c548b54549d43446529)
(br 145
(br 102
(k 5 21 0x1c6344998b52428692f286574a093929a4a45345aa26494538c718a2ec96919)
(br 150
(k 4 10 0x4940d3136928752bea5959434a1939)
(br 154
(k 6 16 0x1d227e4391512a22a8f94d1462d429e0872be60aae584ac9c61825d874aa214f2e515146053c7f14e6096b0a72e43d89b9a2748b59332543a5610e94951f43418a8a8cba4a97921)
(k 8 21 0x29662818cc510a978569728a824a97a2aa28bb1824e42ba8a83aa8229c4c8182b6860a3e0ea2da1bcaf10e6289908518269843862abaa49c650ca8a4a898514c5564314314a895a3a460aca0af314748182ab91f29257468a2615e53c5194726e8aa4a275291130e9454b289d1451790995752f097a96439371d22968a96714628a3069f8af25e454a89652ce8994f494252608b9272b68ad4644954d08aa265a9210929c62e44b91514610e47c9991534cac8a8a82266a68428e90d247ca70a709f1827495a0632a2898bf95752caf052c9b38c3a4a70e947c488971522b41c4af1464844491534424a26456a2613b304438a915aa587b2b2638a283787552cb8857b060c755c10e898c65ac2bc6f3043d9593140de6087b2ec4544e8892d50d))))
(br 148
(k 7 18 0x4bc4649312f11225e54d392caa289f44c7493513a24a6c94d0892d483921050cb323e2546086c89323e305273a49b8a10599d214d3448d0689d2938a2a8654c6995f25e8980fe8389097e304e91269a92518a464cd25a05198a594908bb4bc9d94f1be5bc3452726e0ae98a978df13eaf94720e2d515)
(br 151
(k 8 27 0x22c5190e0fc3198a27c578bf0d11552825844f95a898e90d114637c8995d4ac5d854456557276bc83eaaa46411656a82146689728a93f16a524668ae88c8af28a2e94114252457431c5d47c23e628ad2922fc5d92b182c882ba60b223145249337a2bc508a0a3e8983a495a2a1bd4f2f61c64649f16a92810e7195516a4cc5d91944d390ca8d10ad31c478bb454578c14b42be5c8e9095a2a6294925a2ba608b519a49493a6a15d0ea9a98113a2849d949272335071135942244ea4225653c908af2662d49c91919a4954d)
(br 154
(k 8 23 0xdf38c958c52662fc60a7633490808b1f4932ca234b9182838b525a08f8932668388d14e304e949c1726c9214941371515ac2ca49a661f4c11331343a83d97e182a78419122bc5a8b28b929d1f01065194b34499a7237ce30a305ca3e24ce919a4dcb394b2ae5dc959074942a40ea8f92b07727c9988d1265c8d118a4dd1525a27e1ed274341329d90725a3340c147ce90b54542fc60a9e4dc9f9391764ac62a1a3651905c9d24945a92718a4b407738c5398222c4e92b03da3ea2861d91172495512962769f88fa6e4cc4cc53a2a4b42fd274349089f51c1b28c94718a24c9b838d574ac55d2d0bf49c6f89f24241d53)
(br 157
(k 8 24 0x932f2938d90b0a4ec1896b3a2b466a3212728d7126656c5d94718a5f52528207924a4dc5789313e5188f29e17528ca59a218a25a3454326e27cad028cc51662fc524ad97292a4e03f1269288713eab8ac91f0de6f8e92662d5150b35341472d4a7933454b2a0e4e4157455592c22ec628b294f2fe2a24c8d116a03a916748b54541d2a88c55acaa94b47c0a347cb3ac2a0823e344e31fc574c52fa18347c418d15046988d4e41c43a4831725249ca321822652709317e182306454c51d22bab8a3e0c12fd2b1274e460d412fa27249d890930a593f304bc8e947c959452aa24e9c97d14b5056d09398a69a4a2aea68292a8aca4544489d11a29e8c93929a8381ecc1272968a282e5451ec9288d4dc1152fc8f9d250421c498c54948389f25a49d3343449c1521332fcd343447d1959521)
(k 8 26 0xa295e1bd131274fc6f92653ca1937021a8c9d2b2a6615e15e8986f4ac44d5910d4b553086aa64392123e41c8a8ae883a664e441c9314e4649f93722649453cd90d93354d047c5488faca2966295124c2787f17e1d23146f0e918a43a4a564a68b519a45445521044d4d4ac9ca0e4b424cc18968bf4aca694911f3142e5150bf4e49093726649c4ac9992723e24a1bcc50af1ed130549d24fc8a892a264b4939215945950701ed452724dd1f11a4849692718aaca1aa3824e51c8f86310e929264b44ac4ac10e60a3e2de62a8e4cd0d22aa088681d24988726e5548aa8e8f8a9850ca69414945fa8e8989291521a8c8b8a5a08b4548ca0e22a93ad628e045a2aa6a5649c51c49d15266898498a3a2a3d816a95a2a838870874e48c8464908bb2863144390724eb294d54c4ad4105fa1a96abe1254348a89292d44c909190aba2aa692720e54c9f)))))))
(br 148
(k 7 26 0x1125a816a669d24ecbc96d152304968839a257caaa3e4bc9192523219a8985a93a46c10731c5392324a264b513a3446085b4e924e1426088f9121822d5130b32742d52524216a9182cd1332c6387197e46c539193345493e04a893966484958990951bc478598a325651c9f14e4bca995f2328999a146285231b22424e8a915e4545d90724c848c5)
(br 64
(k 7 20 0x13a8a93d25e2fc4a842457d1503e6885b1a62fcad26a2a46593e304534ac91324246c8390928a3049a9321d22bc5d899182918304932464945487512a0a3304538a9132254254af17e74823e5989d344578bf1152a49189527c23e4f830447d45504689152b2748bf17632cad43447c9e925023e69a8a5687b0ad28a224214c126a4f8e30ad1824c813a699332be4943895124e5693548c59a1a23e13a4ca0e2eccd125364628b5)
(br 79
(br 145
(k 7 26 0x29a1512d44554d2ca46c698cb18e3650d234578950b52641252825249093b4541492d12a1842297218e494d128a11a86892aca34ca68c119621a5a8992b417244c8d925504a68c116a668264ad22a2346094d56438c1725a8a91a634422a47ce916a4685a9464948d8cb13b3050d19a0ea6c8af13a26535)
(br 151
(k 6 20 0x11527446415a4ac2b4472e42e8958de20c2e4568a12328985695234c28cbf454e32360cd5350728e04991f2e4e316a9a89aa1219a4c933)
(br 76
(k 5 14 0x2b4899212d621aa39090929073341522e54128e30444a1a21a9a90947c4353314e364434b5)
(br 169
(k 3 4 0x10921a44c8d)
(br 52
(k 7 26 0x15e6f94f2e44488512252c8492723e2cc54a2a2d55f20e46c6c8c14d411f1a61fc498cb1222145f8d13a4448d91523044ea6a86838c608b514e4cc9291b2329a99a0b908f29c9f9d21266092711541c6c8a913a334bb86685aa2a38d4d125060a6a4944e8e31522d50d22aa084b2b2468718748c14345a822c68a1a41c37c659274545a91b4d4998869b29d947)
(br 46
(k 6 16 0x608b913a46c8c91317e56466a3e53415232c4a8a116646a2a0df23e5993f0ad51c4a9131132324ecb938c37d331b2109234b5)
(br 70
(k 8 27 0x9d92d31e4248aa828f9270d141c38c157424b910e28c6984596a32c4ea2a29cc193f23649c21a46c83972344608cd13a8f9772663653504951f2264242a94522aa089594f20e3446693f2762749382a4e91152d51f26636460a6a0e30ea3649991b22aa08875dc1384b5f42e46fa8e0a93a4688d9125334434c116a21c08b10a32c4889713a31c688a316621c5aa3e41d0d21236425d3324e51d3511309d6b0236548d118210a5a8a71b27486099a49d3504d4b69513a4cf84e8a760ca593343489915504bb9471bc1d241c608b51b23343044e92d16a45453a3e4fc99883a4e9a88987489da5a4fc24d2b2624cd0d0b549c8aa821be2594757c22a7181d241caf8b545460a564e49896b4345392721212525a8a93d44c14268a8e46c998d953437d59)
(k 8 24 0x10d3440752e4ad51c6c8868578749722d44e8c10d117260c6c89d18233451066842144931d4434344548d91962bc434b918216a304cd0e914e24c6088692a3346c8850844e8eadc84349d84ab1227623e32c578851b2868423043a4cd0a7182144931d44eb423062740b52e47526649c6c8891822444ea1a4248387223ebb827647c6c9d232c334bf11f29c5788a95219a608ea21a41c8491b2544ead623ea09472e29a8568c79be2121727192720e3649985c8c116a5c4950df2753528e44d5f0df013d2e48487717e29c658933a468a1a364ae92d1823347513a9a80a746c9992124e41d3522a2b475504086972574968d119a3a8c11229a89d0df2b4390df51d59115057d3537c4291324a2568696b10951c999c636444d410d91154d))))))))
(br 70
(k 8 27 0xad08a8959091829993124e0b7a6686a4a4b46692610d4546688528a2d462afaa684ad151462143453d2325749893912a08aa2844ca6a1a46c8c915494968cd18a2d5230a68ad494a292d16a5948709992b2461728f8598ca4950d10d047c6594e86842a664249888fa0e5742cd2d3a4990775146c88696a334629155040af51c9192d2645d8ad1b23345a93d29a314b2aa61322ba8aa5e0c74348c88488f063a6647c3b88b0fa494488a712a3444c89b1460a724c6091f15e658b301dca91bc2f88f94e23e4ac9d91b22a5789991e0c714e23c931d49f94f2e50d3a4668d913a2ec47cb518a9a959)
(k 7 25 0x434cd074926494a391b20e4d49190900de52c9d826a3e296898832549313a608c717e085254870af13315e32cac93a31ce91760bb24c5f8771965682541e4af176608c715a3a465a462665ca1a24a5a8d911f1b29680de5ca3e5949995922646c8392324a4246093516a2ed2f04d45aa0e4ed1f24a504918928b51762b44d8998e31b23044e8a716a9a8ac8fe49d0d08692d16aa0a2626a274aca364bc8c94d33499))))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro c p hlo hhi w0 w1 hr hb hs h3 h16
  have h1 : 108 ≤ p := hlo
  have h2 : p ≤ 108 := hhi
  have hc : p = 107 + 1 := by omega
  subst hc
  exact one_case (by decide) closed107 (fact_or (redAt hr) (redAt w1)) (fact_or (blueAt hb) (blueAt w0)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H1_R1_H2.result
