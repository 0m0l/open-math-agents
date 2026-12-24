import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 9 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1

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
theorem closed106 : ClosedState 107 238 ((Nat.lor (Nat.shiftLeft 1 106) (Nat.shiftLeft 1 150)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 131) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 102)) (Nat.shiftLeft 1 138)) (Nat.shiftLeft 1 144))) :=
(br 115
(br 104
(br 117
(k 8 20 0xfe0cf13d12a2655b2464d95e18e528678834dc0f22ad5b26e628628a547c244a70538992456713711d252a194610a14e2944e9431128e8992f252450c518cf09929c830af0d63398226e10aad89114a59c8f89532456c8b852d5b4744756702f8ca8f81126489328ead94313aa48a711720cb30b31262bc2869e8cb2742cca709b18e1829383599224426c938931821fca314e8f82bcb30579669c87f1390952bcc70ab2442cc2ccaf57c55c8309108e1bc499370ee17c529671165fc4491f18e64a1615e15e9582bc934e420ca70af11b15e9489b0af2524e9220912bc6098e2722b2358ada56528a781ba72558126428b30f620c4d8612bc244710d21e422ca51021b44488d324c544c22e59859a1651c52c51a521668f84dcaf0af45c8f99e25247c951960cf20c15744d0b05f47d3909ca163f95513957c4f88ba6a6081fc8995e15e31c9332509)
(br 99
(br 132
(k 8 18 0x534ada5e1120590d643d2f22ebc82756f1365991f33c5bd3b11f2c51328e1430cb4d50f0fe4942c51709793b44caa94724a2268b93a24c8fa6611222634214610e2ac51ae2369124895501b47311a17c4d8a51712448931a2fd3905914a51c9389a2c4226bc8a30f60724585896624cc9139099a4a5f91311f1464cc48820a2633847d393062fc105131644e4a922e23e1664ecd096316447947162555272740a35642a4872cc2cc8f0b32c42ac950a393b2cc9a97511ea18589160a191e588b715626a4ec5ad5528cac99687a1626633e0aa548da88fb3e9ca1611f0b2cf9431662a42bcb78b31622dc6b44c21647ca19132445989f1929394713b25d29)
(br 135
(br 156
(k 7 13 0x2ad1323a16e45ab615608d294b3089ab662855af2544cf0cf4f4a385648e88e946ad93127e51d1f13d46c5c43064ac2bc791520a91e443ab659ab20890ee54caeab6518256b689a4ec4792550d0b0ac8a50911ad0b25e44ccb)
(k 8 19 0x2f214320c890b4a661434cc8924a598a3028699abab48294b321453d2744c4ac2c49da26648318b49126588f889a6656caf8baa564ed59047d0b2ee5194f256058ad2448910be162bb8588d61523687b12e6583591f050ccb2248fa161526095615b2a428e564ab224224a5055a566088d925216162adaee4e81ad2b3141468f99e08942c5744f50b2ce4cd430ac93319eada5e16242cc916924a574bc8a92b295966a88294cb15b47c216348b11021526589a9925984d462a66a08aea265656109582b2c195249c9594122e204cb2c450c15228cb11562043d86d122156358b732c6288b42c42c2a21ad0b27e23ca093328d1f15b23e2b6998adac22b62a4b0a1605503195242962659252cc28c598ab33d31))
(br 133
(k 8 23 0x2a49c8588b58cf1714f45182cd1360c5c55f2762fc5ad4d4e4aa8a9a8e52c5926a17e3469ba3a256a88e117504a89d2fc9c8a914d296c18892a22dc52d57474898baaa6a482746b0aa94832c870bf1964983046b0a532c6785b912272929461461568f8a8a624a89c8449296b4574a908219e9589d44c911130528950e6a88599524c44c48b2c428d390a315c4d8318731fc4c4930554a4c9028c9b89312a11caf2ce1fc9b09e93606b28e9c85d27a57a861bc4f41e49104e936518ada8e0be60a3e09357c589961362bcc905311a2542ad330911824984689312a518b493a2c41029c9690a4922474988d22b22c94a06b28cc903689d12949c609460644a4122368c12ac931311714e4a6aba286158358930ce4285283c87b0ee22cab10a2543f8b114d5b2fd1b)
(k 8 22 0x1413148f8e29410c54bd3909313e2a529044a3e1122bcc50892944e8c124414f56ca098a9588f94d3242244e41b4429121fc24ea698a17f22412244ace684a905b8bf56c578be94894856d292246489f47c13b4a4895a425224460d1f2ac4092b27427c2724f9274a57714d11f13a558a323a4ecc11292922b697a7a26a0ab4e4c523a4ec9e94a8d81e49f2522924a51b11b3241fc831292ccb10af25e5ac518b31a95c44f89ca4a4accf44ca894707093b2a4a893112e45d33))))
(br 132
(br 96
(k 8 14 0x163087952598d711345d330a910f18cb694316e49d23089a665585e51301ad130fead90f24e23d352761134d53323e67849d2351c1029c8a911323e11720c4d5e42cc1ac3faf2a382544d43c0e4d70af1164288991f21e4e49114b10e0da20cb186728c4a8ac96712a87802e946b18d25c5791716849109551c6b9121a54e414623e9cae227298af20a30391b5396346354714716628da108b11f2621ac4d4b91312a4529461164aa1e2c66b8c227e49c2fc6703991f4e4a32662720a7205712442ac598a751c28d0f2750b)
(br 84
(k 8 20 0xb71431171626591f26226a898d74cc93856c4ed4f2cc659310b32868fa4625e48c134324b390f2cc48ccb1ae1668f9372264c53329c2c4a192f26635c9b91f12a26c93a8e1ae3246588791f10f10f5c48996612228ca7087966d088799635c23c5650f23e558879724488987a11624c5185b9962e4648fe1391662e48921e3244d113091a7e1928f94615928cb3a1e24643c65a66226578bd88f96e2265586499628e5c8fe28e1468f926bc832c47ca49134e59f14a48c43c9187951c48c5188709a49b1a0791cc5c4af1161fc8789510e4e8cf89393351c51c988b896750d0f10f47c10a554b30cb4c4574a50cb2621e9233246b96285815423c599432b627c499469189b26e33e15b154a1a464bc2c425cc945ccb1272ac8f84e4b0a3e50ca695542c2ce5848fb6a8989995b26e2544d91f51d29)
(k 8 20 0xc612605b0f64e96657c87ab60915e44e4aa8898835bc9d26c2ce4d8fe0cf48c878932261c53305649d33cab0ad94624c4d962126a1848c44c4e8b226a9989367c5588f24e50c59824464a9657ca18a5a9e5bc2969a94315713e4d96f0852cd231354cc166aaa2e26650d2f0e5a269384e9563589192e9486790f0fe2dc2fd2751c25413424c408951b4390e21e41b4911661221c44099221443c214c906d244a39721591b5c90950c91346b937122da82544d122d089b88322635c5c418d5b14a23c3f8b728c2dc6b92a12a49818ca31266481eccf86d126bc97202b1392955b2e221e1e81d0da11cd09663085546792202712706355d932cc479554e42b659a1e51c9d13f09fa9a14455a8e26248cc919e24633c2f88f43c50cd72c467c3245f88994316e5c89d1232c44a8d71ac9f9374a50b)))
(br 148
(k 1 0 0x0)
(br 135
(br 101
(k 1 0 0x0)
(br 87
(k 8 17 0x16212a4f44d4b11351621cc3593a959561624586094e0ba1525644ca5627ea182e89a9274acab0a1847af25448e89d2aa4d4ac946256156b8860ab214653a7a9ca161624cd4f10b35c4e44e453916504b394f2861432625190645c8da462721354e4ac99e26a5889a8ad8fe2dc93853a7251a260872265488114a18c1412fa4d4874ac9192f085116898a531422c2722da648814f43986d2644e410a26932324a715b294264790872a45c4c542c04ad592462697928e4ca724c4a886326a08e52829539314cf0ad95f15b42c8ea725142a29e9475c44e4b88995a4272ad89958448d2f0851330f6319350794ac93a820f20f22a53914644c9992f07b50559274b3)
(k 8 15 0x8d93523e23ca181a44e4a30a32a4a709c9464194342ca083291f11e50c970a335c4f83484e43589c94e859271ae5189f2562e44b99e08f14e9e91f13954c50c4e52b29e4189e86310eb388f81ac8727a4ba6608323e859464bcab09399e0c525659d3926a0d66789ca3e5585593d1024184e53d22c99a2625e2823149e94729ca1862a3e27a9c84c8890c529c54a260d291849489035823912518ab5442e485132286548358538be15929c874e462a162722ac9d9512b24ac49d0b274b3)))
(k 7 15 0x14d04c8ab4e4b4856cb4a72ac98a4f49da2651c9981fd1f544988244af86293127a4dcaf29c5e4b384e4a5a926293108358c59c590b3a623151d2fc09e31a5fb1e2bea98b1acea18272558a3244a9a3e35d0b05f94928c42c9894e4ad17))))))
(br 99
(br 132
(br 133
(br 95
(k 7 16 0x2ec23c28c2397627609d28c5994706d5d0bb1c440827982bd84895528e2ec948c9089af6588932c69385d84728624e898932c6d3817c24c4e94a488813022c422c519273044cc7b13f4a45d07f04f156286528c12c43113f0b12c65542c4ad2945c46d1291eccb09d0a30912742682f8b249cc10a52ec294791792b4134c92524c539)
(br 101
(k 7 16 0x4a41712b45588f14a488368d0922988791311675c4a909490f59c3cac24a843d672042625d83a887ace24ca911e5d443cba8be9712049488f224a30bb2720632050f5645c4528bb96113a48848ad22cd131310ba13a11248aaa24e57cad04708717c448499662544c47f0465d8ba95b12659cb592513b2ce2c629a2dcb48e6baa860a928c25a662ea4c52743cb1)
(br 89
(k 8 16 0xa989fb0627e5656b28e28a51d7514749423eaa8a521e3242242254727643c64aea2ea36628eb597523e33cb10449523396121ec880c4a9112ac847c92931292519752529cab6152176294b11751471341350f0765249291209a4a53950c1623247527e0da2ed1f18b262879291310ad2c42c84a976162879490529629282694715a408518733048913f13b4949491f21e5842d63a982c88b094d2d655c6453b1754a45349da4abdace1521621bc34d1f2b407e2b48f3241d43998208123c6084ea3e9c830464aae45caf0b133d13)
(br 86
(k 8 15 0x9b88f25250c29460c549362242248f28c2864d8489461922a43a8464bb152448a6a529bace26e11238ab208e2a6559670d622c4b9632663ac5195b2c4564588448c91392445c49b96224e9294617528d4306b15624e1aca334c0ab54cc191234c174a30b15642ce60c891a628cac83608954c2a4a328634cc686211259c698a311c60c448b38ba3ac59cd36f44fd3914d1f091056112a68679023245889c87a0aca6e54c8bafe2d68f9570a98d6579d611224e2921e962584a514d2a513)
(k 8 15 0xc92722040ea4084e922102648a1a4a5189489d1742ac6b048a9a3ac528cf44c2ec5f47511a274870a30af11e2eca392550c5895905d88913a2c426d2912218292a86b38bd851d7b252126b895923c4fc988530fe2c4a3b2214626c8905f0c18ee3f9769b8bf97543c1460a65d963192a9854cbb1cc1cc1aca343c21e3984d94d28d3f060a9a4a43a8c924c59c5d4b39590e6a994d51c2c68789f8b12dc92a860ea22429a54ace08f30498aa6152a29a68f82acb10ba16f07e49c5491e6489313a16e174648eb1d42748944c95)))))
(br 117
(k 6 15 0x22612a25e072448449715049f95908951cad18222e598559262c51f04a9624bc9f93523e948ac9671625d8cf)
(k 8 16 0x5d95f286ad858a8e9d88f0ad9670a94bcb311e2ac4bd350979352c4b09312822864d56732c2ec2ed5b156a9a6614709b17532cc185d9662fc67ab69d92f49c24c54d3b27e948478950a9ab60934bc50ca327633d2928e939a60a30952f656d410b751c0e6a98adac61664e460af633d2f15b56413d3334c56c5053359c5d93f47c5d414abaa324d417e2ea5489d56c54c54b0617e32d374cc4d49999e1768f92945c4a458832899912252a0939089244ae9712c2a684eca92941562b424539224599610a92c4408a52baad8162a0961152ae80f45aca957493ab609b505670911122dd290ab45d1f028293893ae260529224648da9272c45295b2bab488b84995628223ead9351563588f1352fc2cc8b276608568518b320411a598792941665196224c2c45989311a294ab13b23c162358ab24424e2ac569224d8c133d13)))
(br 112
(k 1 0 0x0)
(br 111
(k 6 12 0x47c47c950a919e8c8a49190aa1acbb1175048793913b23a9883acb309513d43c9a9412a645c75a56126628bf2c43ad29)
(br 133
(br 139
(k 8 22 0x1122329b89b963176534bfa92226ad8899662268f8a92d22920e28c87513a2056116b5446585485da6a94854a6228c9e8bf0b317e2049890f02eca926628c56891196988790815256b06650f1169893b24a58415260c9e9374c44e8bf23ea88a6af252858d3118943c4c5ad0e40bb2a4b1860d0f116cc8554a96241bc55292245310730f43c96913ad08c496b1022949590f17458c245132d24ec9590f2669a84089a95b43c95925464b10bfa1e14614a255691371272fd4915212a204890e6989821362249882e91326211da716d13f21e449661ccbd844ceb044ceb4dc8b2c654c398949192cc609692622d25190f23c52422458aea2bc4d8598954f489a561612cd1f052a362a6988b32fcc9)
(br 146
(k 7 14 0xb8859262292588b893946c3c92b0b11670bf0bb59c58b2a44c912b2131272a98b3029922a193357c1d4898b8a722924e51b14a6089ca766485885998254c9582bcc14f50f10f08f1664e4898bf3042c5490953251903385299243c3a8913049c8cb13a2b4d3)
(k 8 21 0x11e0b31794acc12aa29a21c56a269c895aa21132364acb3982a487104485988956c9b98224e95a622ce3045104e52b11226ca515e2cc5199e0c149c878bf2c40d6898598bf21e4ac2fd491672e2898ea12b3044acb8a621683aac25641664ac750bf5255109b97129244c7505a9c99209397e9c86092259caa92b034cc12cc2252721e156958dd13d294568511392442fd374c408e9890f2c44d82545881d56b4ac51a6226c6e8988a34dc5f89b95b4e417e4ad95524c91371270bf13b204c50a2584304912aa5e5390f21d6ac8b144d5d25246460c3acb32964f41d6ab9bd44c458648eb09543c948b4a2646c2cd4359c2bc44c7591e54c9fa6e0a943c648b14ac5249497e1a643ccb0a31260a943c59ceb2cc6e856a6e1675bc6795d44c4641ba98992524898b14ac25219e89ace5743895310f4aca493f1bad38bf11b21e2c4cb14d33)))
(br 135
(k 8 21 0x2ce1523151d4cc9d9710bb29e2a499a562f25655d0bb0a32c256458460a6a0de8d8acaa6286a384baea0ab14d2f08922c5bd3b4cc6783286788b4ccd781761193f22d8309e26a959628c84bc2bcb330525133095858d2b5ad3111912f4cd5b15b274a985a57525e584a896b4ecb108ca5660865a368b845844844cb79274d46998a2544ac4bab260a8202865d8a3224b1152182b3a621e4910a308b29e2a68998247c9e859a4a2453901171c52b162235331460f29288b2ec3b88f0a0926898498b734c50c998465332565041bd4313108b4ed7f2ec3052513d44c4ac4cd4113344c9314124a4ad1f2cc4ed391ba1621b4458d32b4c9)
(br 140
(k 7 20 0x5bb065887f3025c45480d675a9e2a49a9673025c43f8de24cb089794d0569592d2a79622744289f0b115a949391172a4c51173242149c9351526088b9295bc2c2948c10b49829a91d1614ec2157b0874ac8ba6626667a2619e2c525)
(k 8 22 0x2662924a426a16e75a524f4a5894a2e27ab589eaba274b79162528f8cf0458b15649494926a4ad330b19824ac13e4484489388925e60a7a23a3ad330c11248b0eb24e294bc9692da26c9aa2e11f27a75875a663c83acb723a2b499a52a082b28f94b25624e67a82928ac9410f20122498ab0d22cc4482695d1e4c51272fc8b56cc125233c5051f4e424ea48628952b22bc45cb326a24c36a5220427c12246d29129214569624483acb114a574959174f44bc94a725bc2cc58a66274678de1330912b458a5226a8d8812ba5485c459a520b31262b52950459d1f04993959c9d93d256525250ad11f3ad1714123e28cac9330b34a412a9491f2667585195a5899289931)))))))
(br 139
(br 111
(k 7 17 0x5d89904a8de1522c4a88ab4cc2cc5d9d617e1c8588eb2562e8678c527626c9b862a5640a320599762544f9d65bc56ccf1522e42e53327a2fd49089292a085c8a915147c47d352a69488f92b12a20454a4616147c5f81d51f2c4a080d65dab623d3b2522ad09)
(br 117
(k 8 22 0xc2037966ad85295662860a3e2446484d94629e5789182a66295e254c915694a260dea882e97613a22c5384648984dd8928c20414e44b121649514a1e446499474559492f260889aaa1062b4b112215f2d64c49aa3e20ca497f09523e9b89ba7e5d83045d2bc52c15b08f47d6d2242556116755cb334e1069b8ba95e1612cd13057c8991e5993f1cc25457af664a162a628c2e858855d1d1712c4951562bc5544791f15e2945586d26c47cbb0ee8584489120413718d0b25e4ccc524627ccf04aa322cc9a8d715a2bc4689b0c913615e5696315629d0b05aca309554c91ace5f447c750954cc9d84651f15e29e1993f1355f459d332765fcb31192da4d4a68751dc4dc1dd1f0b5a3e4dcb092a859762163265da5214e09a4586b13a136518539221e4978ab1552bc5d8d733d09)
(br 132
(br 93
(br 181
(k 7 16 0xb324612249c48d8328a64c68c4c58328a9fab658c5d55317b47cb38d8945196a584a8a5857ace599370b12ea4184c4a932c234634952fc152ca9a129aa48b3a6a35d330332fe4dc588d717e0aaa66c38872fe57c4b91f2f6b389888f81ec332fc57b264a84b9671661c4548b91623b86446f30623eb38a59921965548f8d70cf59cb10af2540eec494904bb12588ba3a8998b19ae59c8b42c2664c49f927119266ad8ada46658bea9e54d0f)
(k 8 16 0x2c69d8b1aa65e4c98cf59c918a28aaab6a58aaa522468f82cc2cca6a4635ca993111917e9dab659c0a9264a309b59cd0a3e06f1672cca30950b328ca59921ae5b4670c99663d85c49532c2a6b398329652a1605494619d232e22e265a52b08a99a127648c48c12756d232fc5bd6723e54c554a48bea9a4dc9fa16b0afe0b12b610f5752731a03347c95169524bc8a499e9185c45c4c92baad9232f29d85b4a092711691a522ee15359c8794a684574448438a529654afa2a62cd7113116664859d531664aa16ba8116465950d7232be86593e505492be624a6847d2306f0f611f2da9188928cb310635c2de5889f0f657c9f99613728c8f887294a908794a524918ba89b8a5584535311ae54864a1632a8c92a4d533))
(br 96
(k 7 16 0x2042264a8b3897262538245130bf58c9b893ab60c92fc590bf2ba2624dcc922655d6728c59c4ed3143c4c415e8997f262398892cc0dea99ae858af813f2049108152c59946166648d742d1f1370c958cc59491192c659828c830af17e64842cc92cd130a91892cc28d352be2fd550319661fc5488b27c54c59a1e35d3308f90b19f2f6b1aba25c599332ac0a727651b120b356d350e249d23)
(k 8 22 0x13319229412a5392748c3242624699e5985993a0b948cb104bc48a265046b93133c648555132c49b15d2ac15a6489b17e4cc56c8105d44c2b495166116296648e635d0b09b0258b0a664c45885b1161729d9462bc146858e62c23d842cc920c48c5c93621c978a692315e3251329c4cca594d2aa4fc4ed312522264c523048c8129cb910f56cc894f0751230b6648ad47c43c33912274b31ae0a65589f8a31232c42aa1469899227e27e399622c230258b1a2b459d0f0a74a46ba663022be35d313225c48908114a684c093a32260c28d610a3059aaa58aae10f12a1e56725c28c2ae5189760d3f0b12fe11e51aea16628d131312c25249d93f49d0b32ca9)))
(br 137
(k 1 0 0x0)
(br 112
(k 7 15 0x112a89362b4948b90a89292ec4193d27c27c970bb35c54ccb0b18a620c9498a12927a5f8971965bd231491ae3144f92f1964e8a592f09b2c46b95209f13648cbb11213e35c2e4a489b26e35d7f1fc4d4cb06b0ee5f92f149274a3)
(br 135
(k 8 19 0x12313d2a233c999825ec2cd3b1352ac65854c5fc534ac3d8cb13d28c9a84f4c948c32d332ec28c28d0b0890950ac24e12a5490b2cc1ac7124a1464f4858a929cc9065ca92cc830aba7a6288595a35cbb04897648c6299e2ac57c2665d95225428d2324e23c254438bb15e276624a342c2ecc515624e2169584f52b11253c9d8959925482c5272669185f4870a948cc52cc0ba598a335cc10a509104292a5c42cca95f4588be9511622a8518856c4c906f2b428c6d32d310ad95e4ec16208b55c99ace162419825fd0b10b2aca785789992a2665881566092e1624588502c591304a942d2b0cf1624ec2e456ca715e69c39a162aca794632c1cc2622c44b8a70a30a32ccc960c9a858865992baa761572cd67059aea59c9a8a88b10a632d0b0b326239859b0617160cba906958b3836aea16725432cb11064d56b16728d332ed19)
(k 6 19 0x3face2c5312ec4d8d70bb2ac6584d8c89330254c96f44c976162418cb4c4bf12e0a70de1765f8ad13632d3128c4e832411232d3714e57cbb4c4a91722fe9486485f93d13626e588991529895e85923)))))))
(br 89
(br 149
(br 112
(k 1 0 0x0)
(br 111
(k 5 11 0x4c9332d2544628b92c41722ec5892a1763153b4643c8449412a21e4a49391729e94b)
(br 117
(k 4 10 0xa692724a4ccab95123e50c8c947)
(br 135
(k 8 17 0xad8539133243153d2b2264535330b92a42b25ca160f267842d5118a33c9aa32087325311430870c5505391352c425457491932988544850615649e86e86d4c41b42092a27a10a4a8550c24d45115926a2baa88950a23c8a09351315445c5192c4c91510cb14e14c2c57f1435440c82c57f2b257cae9510cd3111955c21c8ca722ba5c9525d85d90b26a204b89132742b2a889984092a64864a7215114d464950a099248d674c40c24e5410da2a4545192e4544282a195714e1849c9924953d13915b272a0a26274d30c51394f4ac9351b52da5a456caf93912e53a1647c42c928b12b2648a6b7e6c413b4f45346b5752868584ca469892526abc86291f272a7861ca7a722a6ab943171495510d324e1534f4545275c45c55b0952ce2c46b95947c25c9c8812dc9aa822165044d4858a91baa195124a9989d86ad0b2644d4ac8c9af22d247c2595325423c23c5f2c49c94e0bb5d53313329a92913464c1)
(k 7 20 0x4a8da4cc27ab484a99211299a6208f3055142c204b908518253d4113a0bd8448734c4c115e2e50b2a253ca911313d22653c9a8c155d3916706d15904ba9a2044c5b95ac1b5954fc2d6ac95e27e59caba662ae358b8a2633d0b29e8c8c684650b304a0a4a2260da44c679331754c45355128e53d1928252d1d060a6224a4c5492a252ca791d23250527095262505230a69312551f)))))
(br 159
(br 117
(k 6 16 0xbb37e3149993d16e22c9d91d056ace23a9894911955ca585d96212a5b97f11d212a192727a4a468cca92930634ca297f16b59d1f42c47d25)
(br 112
(k 1 0 0x0)
(br 111
(k 4 8 0xaa91f2322869c93124e474464d3)
(br 132
(br 93
(k 7 16 0x5f8589325053b28a50c2c42c454af623e308c10a349c9a858a86918565330c6ad62c212969196252a192329ab397f15947c2c2514c884a5f94b0c115a23e988c78832c449ccb0379671d54328d0b04cd432c4b880ec9742cae9472b60c62352510b33c9c82b50b2f628c134c1286b08b0a625050f)
(k 8 16 0x1ec45a1e52c1e49b2864a49384e55b2c24c460d432528584391f12f246b097126249ca3825432d3159c2894b2b204d0da1e47512640859ca59024384653b0b74c48942c2b529055cc92860ce44a1628e644d083d48c2328596f09da1ead88b2464bc9392932cb12a41472c52329643c26d1f2b614343c9a94116247d3305395709e1835ac9513b12a4c432c75584438649625494b42c970588cb21e1b499843ccb584a919e2fc5181e5610a2204164a317e4c9411124e84ec2c48b29e4d457a4643c4d41674cc8b48ca995b2964eca911f0a956d4304bd95146584a198343cb58ada764d5190a6ace2b66493113950c3251f0c95fc51d7104ba3e55c9c8a326215ea1a1e8588595b0a347c9d94349cc1))
(br 148
(k 1 0 0x0)
(br 147
(k 3 5 0x9c8378993245c91f)
(br 135
(k 8 17 0xc547c65847cc134c24669a4a25e27a918ad99629e9d84f45c93227a53a169c88f815e47d0b19648d8713d574a0a72ac8254b388b23e858da85d89ca16bc9a10ea32c9eab658c0daba8c124a998b398a23a23a34cc150d3113528648c264458449433050b1725885d8caab6161182b3845a5e999531334ec25e1829da6654c628cf28e1822b65186092a2c4ab8b742ca7099aea584a69632a68f8c599605da769983053b5d458852aae3149c91f29aa792511d0891821749ca1632c9292f50c56c25e59d7b1764c41e47b1460f6a1853b7a2ea4fa66286a795e09998213aa7b3e29c26a9d94d154274ad2e215e4ecb38c528e58c4c94f19e68c29d9504289912a584654c16044e8519432a53320442c408b711d6842ea8591233c629474c44bd2534d19)
(k 6 14 0xa34643048719eb588eab608e1dc2b5671462628e8c913928e474c12ba146919320e68f80eab389d9468c88c8752d63045d8cb21c3055d2964f44e5231312328f94e0812aa8c947027447464cb27a30533))))))))
(br 154
(k 8 22 0xb909d305614cc918cf564659430d354447d410a0a862d2504678b92a2282a1a6632c33d2359c29a9993b2c50f0a71161629d8a0887a3e5bc2828f85855b29d39053a822745594d4cc102608185614cd1934c23ea099e1415c44650f29a1a6678c12bd130c94a44cc1334eca391f16f44d192965449c8545334a4d311f61c44d5d42c19e43c858b12924a51349c1a1176a68a692e176438cf10f26614929a329762681d16d2b432c5d93a588569a62ac52c52d5b16721e50c9394b17e858a5858a4e50c9790f44d710898b916249ca390f33d4118d03688999240821e44cb9204938c210e54ae22ecd094d13a578498a68a694743ca491929648ca724e22659d0b05351329c93849caba723244ea16ad8ad90b24e43cb89762e210b1cc9985d90e4a84655714e9d8ab054a9a42c49d4710444962608a69434a5091592ce47ceb10f246424949be1be47ce1)
(br 164
(k 8 22 0x648a324633c2bd5b06f32c23c8715b27259c99972274948538302859410c54f49990214eb09922745044f4a089f2b6538a098a4744e50b30467829cc94a5130c519e17b4ccaba1608f305472522665bd5124e8c803a946939760a94cd672ae155176999a61a50a334c2ed2756cb699e2dd23013948c81162678a956d2f05ec28d272d65d8d331e55c97ab6a185d85d9522dca192f32c29a56c938b712f34c56ccf15b1ec56c9b48c49d430bda464ccbb51cb786985daf649c679334948c8275392aa58ca59332462a5130a39121725795934215e268448a34c44e56117110615355d3928e24698899ac2548a297619e4e80cf59d331465fc24a99ade5d88f24e5881f81d5572bc3798b2fe4cca18bf16f59c2da5f957286266b3a8e60a16848999be24e037a5256d1318aa794b2862eca88b3a6614c27ca728e424116578c7ace8595f1be494eb)
(br 117
(k 6 16 0x89889894ae213931494ab62724095d50462509176544a3919276084a262545d93d2be52cad95e5ac5394742c6f933)
(br 111
(k 5 14 0x5d95b15b33d2324e4bc56d3b4249e95113d10948d39266246948e1)
(br 105
(k 8 19 0xa182245197550d5b26656431499a9e51c17215b184c950454a7a0a3a125d93314128c574cf2964f49ca4621297884821c4aa1e6093b0c129697a4a1755052909519e19e3044e8c543c53d2f29693843cb099e3142044ec6117662c5854f4cc19e84933182a385eca1a5e62c5d94d276a892946410e2ec9991298832a408a5b12112ac9c112f296b889194b64453497ac24a509094ac2304c905f0a30ea52c51d294242ecc927aa08a1aa20a3225310ad9472862ac5d94d4251947c4c492898898ace2b663555424204b92a216f59c1bd3111e4f4c11614a44ec21e518b72ae5ac9dace63c266b399e2bd190b3a1262cbf99628a123534a38732968493d47d0b)
(br 132
(br 96
(k 8 20 0xea24624653a6643d8930609948d6d15b50cab891a8e2ac0a347d334bca924a2b69d81595b4b194f2c25f52f1769994d28651d190534bb48d271672721022550f1ae56c4957124e11f081192878ea18423c87ae2296578a180c2bdae24e55b68428c2040c49543c5a533162c686b9392742b1270a347d5d0bfa1e14743d670bb1aea193114714d43c9391e31a2eaa18938d0a863095e2388f85d93928c8c93311f272878625af1831954317f55ca942c51c42d2716f60c42d0f091a3ea68ab2765b811e24d390a36350b13929c4489d2c623e5895513e43d13)
(k 8 18 0x2e55b2ae50c4e4c92964cc42cb08b099e2c210b2b66b5610da3a97212a21689ae2408a794350450c49c8589506b2e4614a460cca98d041a1e62c998af13b21644c8f94e29a42c55926b08c1912216c8855d130af23e634979022ae65ae251c28c56a5221635c49d4723e4cc104c92c4a905352315e548a391f42c47d274c42526593323e43c51829d5b33ca093a14e27694843c94a86a09471194cc0a959d234c426291943123184b8a3e2ba0d74cd312da5150b056d4d17b1468f94724e286948cf48c8c93b12705494632a1629a15242d3b23e51c2a52326687821e54820ca95bcc78cf08a21eaea1616b53c59d4348c48c4650f2544f2c4bb))
(k 7 19 0xc1018d43324a38cf2ec44c112899826293316e05c98a42d5b062a825d82ed612a44e86552321650c50c9dae2226a0889a9e60a720a90a948d3915b42cb68b15642b68593b0c124aa191f544326ad8b084493b3325444bd6156c60da30bb62d3319e494a390b1330a3a162a4ab9824e4a694f25eb3899a3e0cf2ed4302ea5e42cb395e44d19)))))))))
(br 149
(br 79
(k 8 24 0xf22664389118a5d93d1ae1065b9c24744b8c92622bc464df0cf23a758d30504c53041324a9331ba29c132358b92ba2be9e87719e56c286b38a1a7a64a822620e25c8a09928f819e9a95f5055911f0c926ab394315d4f4324b1262a89761824185d85d90e4f5390b38c121c98854a7a14e589161311dc6293924c47c16e4a933504478af2721320b894ea093511e6248911f2666489893d4e4c10c93145689d9526984ecbb0a934cb38c523e1629a8aca668c85a53318a266b395146c27a2364a824d5127a4ccb12ec314b927265a1e21e064a726995910f2a45c98a49c314a0a922c42ba4e4d34f44e45492746432434d194cc5043253315b34c93869a7a5788ca3628248c554cb3ad13)
(br 84
(k 8 22 0x4e499a2627a4cc29c204644af2e28c8d716e14e5ca1648c8d89e93316e898cb060a3e4f4998911625da1e13d43d2702eca70a70a715641a3224ca78724c1196b19432668788ca4ea88a193d16220c6592326644c48c9313612a2ed0b324162254558a704184aa464591f2861569987b29e09c94e35c55a1653c933046491b1960b111650c998cb0c929d0b04fcb12163144393d60c4c8c94ec08b42ca794323e4a8a727a9197687a6213344d4909985aca889725406d2548f11f304aa86098a538439514cd0b4642165d49523e3142ce8789f844a1e4ecba92a48c9391f073474c123628a10e216aca1e196ba885a6653d194c404cad68594526654ca39270c948c9508f5245c91f2369e89d85c97916b1725555942c8d9192ce9c94b0a790f15b4e49e982216388911193251334c304e11232921762c44aa32384df)
(br 74
(k 8 24 0x11b2c4099922184b10b126443cdf14e989490f21be8e91b2ec89826450c8585396e5d8a184896e2948585d9264d5690a79410b7224bb5644d4988b75448da1e1e4a48df1d6282899820ad90f33c50487a662744b84497651ca88b73048f8a0a3a46c85813c8794e164a59270a747c2649e94a4744d91b4c4558ad15e6981dd0f1a665854ca186d26a42c4d4a994e2344284996e1e4bb05d95142c42ca495126a14aa098226ca5885098a164f4a096e21691887a4a16743d1f34c2ec4f4d349c5d51d10b44c8d8eb32409314a878cb16e2c45589713647457a8242cb902bc428bb0539820e623c5d9322bc67ad61764c5330c14942e423cc125d0b2361328f9a62c4938578c106110b23e60864ae21baa89760be4e8b884394e2e2578ab1312648504593324a5d88f0bb2dc5384984b97657899a362ac898cb2c493a1e3ac266588b737d19)
(k 8 21 0x565191562dc9e8c52a20b58df43cbc8cf27a9d94724a48ca49410cb4c4b109d94118a4cc9a94724a48cb12449c815ead9d689856d130c543c43cd316e0d343ca70cb1ba27a9185053d3149a92729214e69919136474bb28e6484c4c907715e5892742c43c9a93d05ba822744c93b10623c698ab44c43d3324651c8e8878b1226858a08b110f44c5453b11b1a698925098ab6545191133ac33d2328e2268e89c8b88812ba9e93522621e8c8b142c44c5793f19e51c5d951262a594e21e42c988eb35c46cdd30437ce1))))
(br 84
(br 159
(br 111
(k 2 2 0x47523)
(br 147
(k 5 18 0x52c698970a32dc9e89b162858c514b18a4f44252928e6584c50922c578849822129194f0cb4648e8d7)
(br 105
(k 7 19 0x87a1610f2aa51c9e94b2ce538ad4e4a1862851a1e4e4cb0c55244f4859720cb4ec0992557909519655462ab60235e56742c0ea858b590b29d3328617f4c49c8af4dc4cd4f4642ce538c515b50c9ea5e26e94865a4626c29c9882dc9c8c112a56498839a322165d94e26d7929e4cd1f)
(k 8 22 0x16328c5ad3129c5787728632d0b060d3129ca994727a18a2c232d311192c44ed8327a5353305ad3129c7713313356c6290615a1464cd312a63149ea9e2b242d3913d48c32c5c8ad0cb4643ba8624654cad94329e26a99a3e35cbb05d8c1ab66453b0a751c9b89b29650c948b085d8b0a525342c47947ca4899a9e2aa658b3a6a25259d4328e918bc898860ab616ea185c55510f2d69894332ca318d1912629b95b09d08792a25c4f14d61c5b84aa465641a99612326256ca329c4a4a187321e438c159c50d4b04a9591432eca5ac23c82444aad65884a88796709917cc894b2ec4b85b8ad28c16110a24456ac62c66497710e518519761372ec649312545894e14e5c45d85f0f224c1b54b2e44e4a68419764da3e85891a5e35d09))))
(br 111
(k 3 3 0x1722925d8c5)
(br 164
(k 8 21 0x42c07122c932bc1a342d3126e474a388323227cad9552261462394e09a93944cc52ac17f07728c7f1ae3744f82ba51d7f1fc4f96f2965c9c2324af9190a993329649cb78b14c46294315e2ce5bcaf841b1e54c9915726649c57a6e123266b3916106b58d742cbb17f13353ca596f1360a726251c9aa4654c99ab635c2ec2c52716ea18ab26e46426223c57a6e2662c4cb08f262919790bb13132d6706591e4c4a717524659ca5a8635d0b25e0cb2660ea5e4b953442cc102e4af16285ab64bc23d2344d0902aa5c4894a44e909272898930813145d89ca7a19629c5d92f0ad44c6291b27a9184aa8e5441124aa620890ea314b894d0e2899294645a494a3a22613553c98ab65444994717693854c9895b29c14e4785c89518a5785396e89825484933040a262791e17ccb11311323d3d0a71391224783995e2ec4590e19611323cbf94e1d4a342cd3)
(k 8 19 0x14eb391f13b29a2b4b896113742c9c853a3e898910d091f04fa668c91d304a386093942d1b13911944cc909ca164ccbb11349c0b112e1813145d9829986591322d19055a328f86989dad247c4588f9764e4658698bb51ca7059c9529c9985396232ca1a168788791f29ea888f8b3957296ad939286708b396d28623e8589991304488d94e5c4b085544c11289a664895110b464d30c515e61c8f8b121693a5208143c4885d96214d53cada4664493853c588aaa264dd9129a50cc0a5212956ca193714a5346092f21eb88878bb51c31a5e452cac8c956c518b3a1e25d711672c450cc114368421c89b222e212243d6705c455535130ab294565a10cb226c88d096748c8f42d09))))
(br 154
(br 74
(k 8 20 0x17e28699825c3048f9768c85daa2232474bca922b4a70eb4a4544b911f5742324a4a730e232b595d17e64a1653ca088c8458c08c90a3305332ba11f304a71330c947c658b71722ad4134c4a5270d32bc58a2623e1768c834d4116e23e42c4b87b13b2eca711623227669a9e28259ca328660834c65a329789986794134c33c69a3e8982ed19226588588c109317233d1321657869aa28788f9be1621622ed231d643c29c29d1319225c4e8b917e2ac1466088112e578cb1d64a44ecad92948c0ab504d313a2c4ad1492865da6625223d2712f24ea382fca6a3214d14e34c3588f2668c929196b382c460a9a9b85684598258cb38831920c1112b88c934d130609221826484fd3721e53834d6756c43ccb55c296948cb2466846090f13744d4342d09)
(k 8 26 0x46c918df21e212658eb11f23a4640918c25ca3e20c6e83248729c2eccb2728784ccb1a3ead86594914f43cada12ac81be5c8194b68913844e8ad11229c6590e3249c8a6a322bc60a363ac699230a9a9e48c2d69991b27224c69a3e50c65a1e10e8482be50cbb43c1965da36212578df1093acb110f23e48c4249493723a544cb236374a359c1a699857a1212619e849722125889d0b928c2251f1c20b94cc9388f14133c588998c0a82878dd08c83f112266478c916e6989992610f0c29993946ca70ab045a6643ca728627509062a662e424c8d94e8f9821921232c44e93315a46c6295e94a260a19531923049d9764ccab88b2522ac8cace6444e88d94667c176a68a325247d2323a23e11928d3344c9f84251349cbf))
(k 7 20 0x848266af8146989968c8c58ee24c5b95318a4f48f899a8687848823509282324948c15b45b94318a91976246938af1be23e23e4a8872ea2c49e95f23249c6b9d602626092a2dc8f94e2864ccc943c5186495a3141224a99614723e87a464f49b89b25249cd3))))))))
(br 117
(br 107
(br 99
(k 8 18 0x54456c97812a91a62a893725644c9904aa2e524848932561964ac56a4629e45c4252b292928a9a6e0269321a531292494bb2265380b692a214c11225384956434850a921e4568c94f42eca892b2c414e23c379250a3a625454f1612929f93d053a8e494849574ad2310e4ec12212a2453148c24451d3124656c4c5a754c4c57f17313641891a568b8bca5e083234a484b27a4bca99594dc27e9e8ab2565dc5ad1713d48c6a52f44c25e8989ea4645c53cab1629398a18a49d29)
(br 139
(k 8 20 0x112988a107913f26e52cbc98a4a8ad3325743aa98a9e26219e1e49516d324568990c518219e5b9121313149d04a98a53aa227c59828cb719258848c9513103fa622243c96d2224aaa2112164cf137524bb03c95e304568b7035a721fc262524a133c5689d06929d51048a7233c609762645b4c907912a272678a70a8a6262af227c5acb349425456a264ac2da5085b95a4942624498a18a2dc106628a72a29289897616e315130c54ad491411662e889a2205d5b42546f2f657c88a120bb1bc9908914f5b49b93119927495992ad82554919e2842cc33c5090a4244c8ad1823242545b976988599621992da36971246574a788488b52453c95314146254a994d314939114ac0bb1dd4b0b353c4e4bc8990c953d8d0a59224c4ad49547)
(k 8 21 0x9e8cf15f08b2362ba53c314a708b12549c3194612a3698232c22caf17629e5899e18a4f53b04da4a918568a313f2bca78bb1dc49c424c52461b4116324b886d35a62853871197314a79822683046587b2544386d19e3c82466795e49c771574fc32cad0bc98a58857976a389e9470cf49c26ca715a19e5889e9924fa5605b92b49425449c9f29c6f96b2829e92944c4dc1370b74fd132865395328253c28653a2251c4e5254f49d846a5611327e9e92b27411329d3d59413f4f4a749c21c8997624ea885b5534a4b3)))
(br 110
(br 133
(k 7 13 0x2dc59c8e94706995aa98b3a92232266a4ae613d30cb28c520c9a8b29270baaf68ea6e598628d347c4ccbc8554bcaf69b884a62056a12a493547c2c41887314650c4c4a715d15d2cd1f24614e6189b264bd11f09909b50cad1422dc26d3d11927a304349590df23e2648496129223ea188ea324a94e13625448c2a24aa3a16b2551f29c278874c4262568459334f42b51f2ccc7)
(br 143
(br 99
(k 7 14 0x8c8770971171e44953d2b41e45e899a5e50ca104caa20ee2b4938ea4f49518215a1dca513d2e64384a93d28620ca88cb2cc16721c3b843a7a1eca59172b45289e93e44821c7715e5641dc52a1222e4cc8497a3045998a0b3942294579324944953d07742493049a96142a182d9191950ee3f9272541264aac631e1262d93309558c918822cca7)
(k 8 18 0x2543b88909926a4f4498b112309924c424a48991332363f8c62ba5884caaa29e9a9a6284bd05e9a623c4e8479628b84d4c10aa538388b14ac2125e8a30bd11945caf04b97a40845d234acc509f1091461bc4c833a9e4acbd0bd29c47812dab24e2325189d4d42f409d2552b29c28c8711e204c5062a5629c9295e6585e851c58ce126628eb5943232a4906106b294114f57c53c2f460d4f2864184cae629e8ca6a23219628d352ba11e998a49195ac9f09e8d317aa48a49622644995a4742c43885d549212564a198a5044c8e106292e146b392718d2b07910a2bc59c7f09f2741fcab9a6106254c545cb3))
(k 8 23 0x2722252b2c2524ac85252b14617311b1c295a9258844a6e1172c49593726429e598af14e52c619912369c9590a70448b11c2959436249ca22a389baca12a989252461312a20aa9589b16e53a3a1c28488e8aca568c84c4928b7136539195e41c2a493914914e1a6a389325e4ecd0853aca5e88915902497a53d3f0d215917a9f943122538894449385c4b12764e41665892f2764fa32196444444bd4ac2cd25092a7617127c13e6594f4645655509f30c929474fc27d2717946c9593a159256465111c263858a469e82ccb9ab217a60d492624dc13663a561664dca192f4744ad2511225652c9b92526453d2315925652d0909b14e26a958b145d330b193f2cc2cd5505392a2ccac93327a958910929662444a9334244652716348c25e8d8a3b125649193727a5e4bd0a488951c1663c9493064957904ac244a7166a3895b065e50912b5257512b2c48c93345cc5)))
(br 104
(br 133
(br 137
(br 111
(k 6 11 0x28c6289b15e5646d4a48b3ab25cc154510a74c4bb1492e21dc45862a7e59c831790954e4aca3a0ee10657967116214468931466484c8bb2924f428495192314c7)
(br 99
(br 45
(k 7 17 0x4fc294c50d618a2ad1f19c3041bca105f3145913911747c14a339712c6165a70a61fc165432d6538bc83591d14e17c3b8ce1422c95e2fe07f21c5380e9568f81ac870c62645395e13611a558870d6294c52b40fe0ce8fa721ac19d631121562ca5e08b29c4b04da3e24c24d2f14a2bcc914b2ce4c49e85f292534919532860969b86f0438a229c29da30de12a26c438be6fd3f09b4bcbb)
(br 32
(k 8 15 0xfca1ace4f452421435aae2d69e8b59714e4a1a3e26e47c9f8fe2e23784095e1362ac0749314e272378428ad1fc3588fb4e2e24dd4304890a2ad3f0af55ca10b295926c21cbb2521dc4f46b4bc5c46486496524414e21c9e90248c529491565691d0a523a085294a10372ac64a522485cd7101ca7e2a65398d0a70fe9e8bf98a558314511260e49e86b55c1dc4f49118c2b411a1dcab29226856ae22e262855a7a2962ac8747c11f2f2268c54e4989330bca72a594945d7d)
(k 8 18 0x24435826c911fc598358b319423e358ab55c45c4e51f29c23e35ac60fe6351d11f32429cab9760e2afe3f8c527a26e3140d17f0ae83284e9c9490a5a728b8ce50c17c5097122e2c8255713242ae5dace31a4a51d47c4dc6f0559924e5270af156314034bb0d697b5a32a048aba59c5d8ab1fd7f34e26eab8a194d14b58c214289952b2b899b1a74742ac2ad8f0c7956534c184b0bb1bc3301d15e3145d8a52444a85089533e575770a145d7f05f05f03f59c330512541dd5d142ab81451d122564874fc1566285585583a14a358850ee48819c9b3042acc909b2ed2f03587329c29c930c621c0e44089914e48c49849afe5781fd1d296598358b332448c6491d09a1924484892655848cab14e69c488aba5e50cbb47d79)))
(k 8 21 0x2721bc204a3129060a6e50cab93f4e428c4b0fe0ce428599292751f0c158c458ad1062442a6524ab859a7e408848a48be5641ec379590cc1455709197112c9b9591564fcabace2b29c94347cbb13f16b2b2b882f849049024afa9f93d14415c6b05e18caf8850511790c635ae2ab8248528492cc2cca70a194e9f8489424384f4b18319924e45daaea482b4c9af62ba2e29c9652b2598b88b5abe565490378be2947706f10e5093f4dc5ec2f43b82fabe9b93f19223e18a9b8518c95249e8b88ee1095f53f0c5285574bca98408bb06f424948358989712c640aca142474a529209a0bc8c2b598d04d54c3b85e8722f255ca4b1e408194813142552908518a25e20c6b295390ab9294e44e949324272296359491244e4c6afa3265249d0b307f47c4e46b17c4e4a104aafa5d8ba8b8a189b98a4595e2724fd27)))
(br 143
(br 103
(k 7 18 0x314b18bd0ab3045782793706b5ec4c51728c19c2aca748ca185184388b94626c2d94e1ec1a41f9561ac0952b6318433465cd630638d6a18ab26e0f61569793629c1ac4d84711729c439465783c8a12aa5e92207309b254c10f20951e4ab0a72444e8ac83c8c61ec50c872bc15e35857aba59c1f8ab28c5d4a597a8e8ab8578ab254a48a4ac614c4382889518c26ca315150c0eea19672c628cb9b4613655c605434dcbb)
(br 111
(k 6 13 0x5d82ec99156388b38a3055afe2bc5f324a481a44c9760f44e8af25415931c952ce2144e8af10e28ca70ab2842ec18cc914e4e49898a2721562cebca3a1a4bd)
(br 99
(k 8 17 0x931762cc2649e89b95b2929c8911e4166ac8d60a14f4adb061834f56704896b16b2b2a4859a6e3c8a707b2c63599d127262d3a961670f21263585122eb983285255f13c5396627ab18c8a46b085643593d5cc2ce9eac60b98d6ac84f57349c8e855b665992355c2c657c5fd1d52d4301244989896658da927aa59591732c62529e8be50c52c629595f57515d2b2286a48148558e25cd6714329229226b522922cda313f1550d638b222924f4acaa21c5286328d9aae1ec48848ae69b826e2e8ad0feaa86b28414210a328afaae5985b1562f90e2a22b228ea8a4612428e91a961515ad632ea60c2e658cab95621d7d0be8922e25f54b50c12c628ab2846d423d23123136b59752c6b385cc3b88719cba93d2ce08d29d47099156918c90279365d9264a8264bb1560f228ec893d1571224a97f58c2bc6b06b252d981ac9315a66455b462b648d831290af13d18a568bb5c45253550d2f)
(br 87
(br 89
(k 7 12 0x26e2f64383ca9623629652467cacae2bf9c103d0991e4528ad2eacaa7218a3045e89d1429e8a383293717a3f89c8520de2f82f8853144e82491d0ce538528328a5474b289d644a3018c2148756456d1d146ab813481252294428a119424c4f0932f45d)
(k 8 20 0x9b0ab85e8ee0951563b892318192318d614e478378eebdac613724c8b94717c21ca101dd570ae61db722ec1819c55c7727a21ca38a758c3309b09b1dc23da306317c3246b10c2ac1fc0924a98a3b82f0771650eead94e0ee0eead8ba05d1920ba8b864c774bd5b17c2f4ad8ab62c2383385f0ee2782447715a26e0fe3386f126ad808c3f8871265389b94b1dc2ac06d1756da307711c0b03b97a1928b86f182358524770ab0af8be19ca597a0be648a156c2842f1a311c56c8f1171ac630b18de4d94627a26d3f08714eb98978a38a70ee5245593513d0eec5af60664d829d7d4fc5ec3bb4617b55c6348c10c3592f0b2a5ee08a304749a8c928c508ee2ec3592304d4a34dca48bb0d60d6438c6d184a453981244389514f543))
(k 7 15 0x13a0fe09619ca310e0398960f4a314a19d1d051a3a4e9662b4488ab83b96b2ae62ca308d1750e2439661021fc2046f0f62441d0259461b81589e04b0b6398ab10e70c4d8b98a64a84d98b58c5d40815f45683a296b388706f5442347b0ee518a8a72d18848beb02a1809e4fc2316b59c398330764a83f1361bc5594348cbb)))))
(br 152
(k 8 23 0x15f1664e42bc59832614756d4d57cb184eaaa4ec5359f28cc79495d4c597307f10951cb091b59c19327649d7528c49d6723d1704f22e3244189b04aa4e5585ad672ec45c45d671925649e96603face32651a2e52cac93d2a6a3afe50c564378ac9472a65451d16723a51d5f2465249e81aca717f2b49c8c949c48caf22e6386182d650d6715352d1d18a232ac8aca4e2ceb298e2b249d3d09e45c2ea7e14610623a9f9632464e4a71760a62f65548d94b2a62b28e88f28c5645da6623a61a6e1594dc9e86b1595fc4756757c12a475372464f44dd675cc5645ad5b0244c32a62746294e2ac5eaaa9383791926e52491891976a199e17959c50c9b27a564a994924e56cdf)
(k 8 16 0x4e465171136ab96308f0c321c23ca31631d730c10e5cd952a656cb312a2ca1749c9bf28caf056a6e52c17640ace2f64dd1d272af861a5e8b84a92f4fc11c2ea8615b10e1749795a21229cab8b294aa185995b19c4245293d4e44a4498b394e2cd1d2e611e15a254234a756c5da2e2ce18d4754b2b223a538ac8a7095294ad1392b26289a8952ce2aeac9764f42865d9394bd3731c17713659d5515529c830594dc10650caf2ce28c4dcc112a15e3589b88714661a3a0d62549e93919c1360a326c99167275372aa13a478952eccf))))
(br 141
(k 1 0 0x0)
(br 132
(br 139
(br 137
(k 7 18 0x9b11213f234b309f1828c84acb31222b4c509f04fab612f27c3d8c957c4bd7b01d1bc3b88723494829d5f09f074bdb2617d31e2ad5b4644fcc52ec59c2ac2044f8ad2ed7d0be3f81928f8a726c598710b389b57cbb2da15a8c84a4a52ce192be852a3e1292e254c6b13967c8f8de48c2a69c8bb594c52bc246124949362ec5b456afa4641241246f06f17c55d23314c7)
(br 140
(k 7 12 0x2cc538b585d42cd6b20425497a6a306be84b86928c2746f56cbb0638b35944e42ed7529c5693725616559c2ecbe8ad5d41bd7f0a35ac2ec56a5ead98a14f28c18211a628af28c358359552955b0ad9361ac47a5e25e9999e2ce4cc4cc67a9618eb98be96b16b2bc678b296b3042e8a528c2ae13aa48a728c26e3084fad6438a58d611a18ab28ad0d6205752cd1f)
(k 8 18 0x14619e18a618b8a8e57d4b0aaab60528890662555b2e262a925b428ecaaf2ba8ba8bd95f52c8e93b58433caf97f14b4d5332722c231453828eb39762bccf8ad99e14726e5d8ad93733d6d1651b92fa288be8d2272649a1314a30c50af1664dc2fa6294e18a29cbb13e11a6844099e2ceb6946ba84dc6552b51c28e1a4c559c4d90e13e255334c49492f04e97356cc897f12a4dc4392f0be99e31d630872964bc4684d8570c6518a28a70812b457afa15a558c757c29c254af8a30c959c9b1242eab0b2616b24657c9b051a5e558c717c29652442abe31c678af95ecb8b31230874cc57d4b04e5a521cb30af1560b31924b8ab1931dd5b12a23c26ccf26e2ea5ecaf813abe83a1246f09d48cb394e272244568258af59c648be5185286f16558c64a5e1661a54e4aa8bb14a324a3246675293151f)))
(br 143
(br 145
(k 7 15 0x2546389596729c59d130c185e85191360ca489f6d459c5792abd8a483d85299e3041f8c757c559296742ac4e89f2b49293608d18e33a60d671460ee31ccf29e1464b936318518568bd2be25e28d7d15f5fc4e4ab2bc2be469130ad122c18558966382452f2561e4cf2526284e8a727e4944794912931d43)
(k 8 19 0x1a911304947f17ab896315a2ed432ce15e8c8638b8a324984888c976678498a494609d465630c14cc0c1ae2bd95d26c8d27d2f05f15d554143675711452b41344485193aa483f96b15744ca1aba1361365d99e97abe17d1392c613e89abe2c68c8b89494cd2f5642f24f9732c6574958cf1550a333c21d4b26ebd84f8e2266bb8b3ad62f217d5ecb38a5b264cc9b4bc9f8a584e93933c274ab25e8c85795f326a1a3a11a2522929799324aa189f19ea3821caf05f2ac4dccf05786712e31d390af2b421491055a4a648288372ed2f05f09364ca70cf15a2ec24cc72523245394757c15e44c63a5e25ea3955564c5))
(k 7 16 0x27e0311914d40a7946ada6a8c97927e49491a566782ce5199eb29130872ae2aec3818c558ad16721cc516550cc70bb27c18e4944faca9193719e9784e4a314f234ac8c725e2cc9b91d26aa380c757456d5331454d434bc4f8a72be5b529)))
(k 8 25 0xa38b33144485984394b2da10e99851ab616720d471452552b25e5d8cf064946254a385db2a9ba2e1929a852d5148ca78c0869151302524324a48d2146a38b8a564e51726a192544b192b32a464b896526aa292347c53d5914e50c465270324a38952322a699a564dc9797633c5445d85398e14e2ce37aa89765541c89195e4c8348c20b22ec288918f24e84a90226e29c5592b27e4488b9661264dcc947c11f2b24e8831e44088f9320c29c89b93951c0f22aa4c8c8ab28f88316650cb6aa25ea3a23e9e820c9584084c89d1490ccb39395f4bb044a922644753947c47c5d11f5ac2cc2eccc949205330439362bc9985d94631cc945c1768b8c917a4f80a347cce9432a6378932ec274a995e28413628cbb31423a8fb3e27c13e325792923144da66978a709fa3e2ecb0a4615f48d3d44c1675ac59d472be48d1d29a5049391917514759c899394ac9d93d2a652531))))
(br 101
(br 132
(k 7 17 0x13e176162898bd15a29c4bc9aa4626a959314cc12f595132566289195e0cf4ac98888a9ead8639332269b84aca325e23204b09b6548ca5e4387b1266386544f95e176314588ad3065389893209b2b45397a09334c6547f0bd314a198e9188e8918a72f4cf14317a5049b8c723221d3f1c22cd1f11905697a464639530bd232b293524a226495234bc6793126e5b82bcb7018ea9a6e57c2dcbd44c9193519e4fcc50c547d29)
(k 8 22 0x292979291661fc4bd7f11e27c92848cb749c54d1d26a4fc14f5545baa62aaa39352c24942ba1429e9352f45888924a9785d9331624d45992914e9fa2204d89524e53ca3a5612a1274ac5b942b08a7a6a4a51113f4946294926e4c4cf13519e2b48e92314e4fd1f06793f1422b48d97714e4f95f1974acab8b3033d2b252888c52ca18653d5327a52527097a22899370cf47d1909b24a2b4a99350c325e19e9a8b72a62cd19226578097a669f953070a7e9ca2625eb38979760b725e4ed3f4644f52b04ac9c895ab25153f2829eabe04cc4496e9e8e144c8c92b53c069a5e9993914e89889976465650d795d4bc91a525444ac5552949c09f2b4509554ac9c92951c1145384bc9d93f2ec1d4a724e4a85b8a729e49ca14951126e47cc7))
(br 98
(br 133
(br 137
(br 99
(k 8 18 0xa98b715356426c2dc8907c2dd2703d0a747c6f92f12c2246f09191624e538c187915d2aa58cab91f4a45c5494f40d626d7165c23c5751f5cc52494a2e3062bc538438ca14d0906d2249106517f04895929d3d112091112195974253f04dc6d13f0f55d292478378a75ac2e22ad3d2924252f15d1554251f24e11a136d495311f15ecb840a4e23e2bca99275cc19454c9b2941946f11f12d170a72b21a4988b994a12cdf4e411a164e09492e28b82c97d11e594979494245fc538592a625a3213745c0875fc5587314c245091662349ea7e11e9385758f13f424b396b24e11e8b84785b5fc5e9160d62b223cd313642491829956978478258e626c9388d27a8f84d88f122538ac8b71025744dcb292f22e61c8b2460d65395e568378558870b31360f86f11abf8575392ce2fea191728a554a4a120de53846a3e04095a29c3889123c29d1f11a2feb98961366f8605090ab45d5313714e5248f8df4f4bb)
(k 8 20 0x5689d4fc42412216e5688322d2f26629cbd13f54c5242d65385788113a2ec48aba5ea3e14e938a49be0408614fd192d614ccf9a932e26c0f252464a7e1394fc1a4bb46458c63c9b65c27e608a317c2ada908b5ccb709d0b72ec0d2274518912dc50936378379bd2e65ac48abe2e68f89f8a508f1165b8a4a3e5fc2055f1925684d8535192923793715d1945e8ab1372b52f0bb0a5a32424c195a2a615a232408c92cc4bc608a4a32328a9ae62ba2e6a9b062e614a195191853909c9021028c8a3081294294ad16e5cc32aca5783249b0bb0aa2953937c1165146083699212a37c4790a13a408bb2dc8f85b1421be518ab1a627e598ad22517))
(br 143
(br 111
(k 5 11 0x5e8754fc59d591462ec4192903b97aa485248918f352295390974a4b9a2e17628cc9)
(br 132
(k 8 14 0x419225794328e1a4988a71711610f25e84d99ea4852caf2b2254b38a74fc5245d4a4868c698be5ccb0ab2df852591149564989452c22b2ba83c8b14fd7d07528a50cb89474bc525a907926e6ac2924899e19e9f859a8e28e29c568912ae46869afeb398e0ea2e6c9821c44896d48588b092a32ea38a38ea3784b96559c5252f04195e26c3784786f28e096b38892cc678c75ac244244870891c41b45e8cf0ee2daa38f215e978c75f42922494a3062625797b32517)
(br 139
(k 8 17 0x52aaa304254a33262aa4c5730a62e614644ac60ee48823ca518c20c51853922294b99360de1023d823cb087725426d5d15a51c51cbd28c68c0eec188117a9c90616352d732bc17a20c28c6311eb194b16221c26a3b95e12e3249894725453864ae65581d48314659c584b38ba8a517a518518664b9760be6382588c84b8a54e45394659c272ba9472aa28eb3b220621469ca96272588a59920b125c47877224b304b90613514a2349110225246497112ba8468a328e2b4a70aa92a58c9f99e2e6554c193727e2784285399e1124b89c95e28cb108c94e102448298b114a648aa99eb383b8b08af147514953022cc58a96102232418ad17a2ad2f0679622244694b0c64bc5987b31cd3)
(k 7 15 0xb104aa7a5cd5d0752ba1dc2e624a721262ac584cf2c4162b09a90ee2ba4da922ce33c4e401cb1574d49991715253d0b6ae61629ea52638a493921c51831c64d5d2aa6a4be9675cc2ba25d3958426d494d45cc4e53d2c24c4d494514928a3497a0a5176598989028c8ac8ac82ca4650cc70bb2cc17651d3521c1554d495166948a30bb2f587))))
(k 7 14 0x1090a71661d45c4ad2dc14c21c2cc5f0ad1124783caae2c50915e0be378ad9370954cd2f040962538a18a72e62a69ba7263850c9f92a4dccf0478b197f2e2ad95a2241d4294a70de4d411211d5b11e41aaa14e598af8cf9572be57a720de1665b931102604a28a48ad12a529354dc20c99841ace2ce598a30c34bc2dc892ed17)))
(br 141
(k 6 20 0x24a28d1715303a85b51d492da494a18a792f2b24ed372be5b9351392aa50c9e99e1c29593123e1668c870a2629c57895)
(br 132
(br 139
(br 137
(k 8 19 0x5acb8857aba272ab94503f8bb116272c196e14653aaa11610a24457a9e16e15e648912ba274369362256d06f04d92208b0d64a8914e4224bb29e6644e55d2dc5fcb307f2ba60c988b3017aa64bca7916234af594a48a78a79734e42441ac531365b854d2931a5cc1acb76445883a94e4c4958ad2925e8be830ad61460b65797f1762b52310e23c52857aaa11a3186d0a514e598c947c2ea08b5d54f0a5594af16612c12220c6114618c2588f192ab97f2d6ad8b582ecb75942148925e998aa85554f1575b57f0b72d65cc5291a2ba5acb6955282514a797506f29e5fd5725eb28b295317623d230b314e0b6528ad12c19c5292f1555ad5b15725e6f4134b5b4e2f53304b24614e2948d47cc7)
(br 143
(k 8 20 0x27421ca70870bb15a25620c568950a32248706f2c42c44c459d612aa9c9924b8a52cc1464b9752ae67cc884f0f260ca58871dc0b32549992e5f42554b2ac2441d4ba88d25c235670ab1dc3f94b06f1633245387f07748c529466982524a8910b31752ec949464b84b825d6d644b12f414e11a649660ea5d91e1660b2468418ee122382598a59a605b4e4a392b2929192a17506f52c648a52cc5587b02918c4384a9063c84dc4a8ad1244e89b97a21c17a48b6a4643242c8bd10eb383b8ad18c4ac3b9820871922543192b0de9c864a9e3041e4a52cca30bd14928cb12bc2da2444689d05f1e43b89b2f45299e15a0de254558d30da2f49719e3252f0d31662c42c44c5231d4755831495acbe92f14a6a4c7)
(k 6 12 0x1364a86d2c62cc2dca703f92e2bc15e25ad629d5b05d8832565f498ab64dc6f0791622cc58caa8b38a7aea9596b25ead9394d456ca58b89652c4cf1391652729a8bb2564c4a49822d655c598b28892c42554b1574bd33)))
(k 8 26 0xae8ad15f04509d1e4589572f42ba4621c55848cb597aa38898954fd1f11f4dc2daae9234a4a988b2764948c891815d26d794bca983cada505132625b9350b70ad384b302f55f10e2cc7094747ca088b26a53812e274122a4a5e4184393629cbd2a617a9f8918ee4dc9d8baa525e4aa9351754649892533c2b64e4a28bca9e5844654915b494a1a5e02453f2e2bca261dc21c44afe5b4495532c22a68c955594a095f2624dc678b095908752449543056ae28c8c493914a0a533c91058a725e83b95a14e46855976918b385fd614bc21d4957c5743a96705da46a49315051f14f26e2dcb99412465b45ac9192f47ca994327e94824c919492ce25eaca3e29c3588716d2c44bd4105f4a4599372624cd4704783d92a37658a3e5e489a562569d8e11374d4c7))
(br 99
(k 6 22 0x97a2649c47d2b0830b14bd19117232bb845d1f5ac44d5913d504af84199e22ea988ca9a384a386fa7625e1768c895226949310b693d2ce2445692b2624a51312a47ca4a465749a925)
(br 154
(k 5 13 0x19e16628c58c4896ea48b2a72292a384e54f4a443a2e4fc2c4a70a348c2cc5e8ab14e2c51f)
(br 149
(k 5 16 0x151044ab689847cb6a72b891915b5342ec8709551c48c8cabe54c9d8c32626f88b94e162464cf)
(k 8 30 0x9488f82247f0de25c17d26623d6714e5d8ab2722bc292b39668f89c8f24388fa521ac56c458c310e47cc18a708f8ee9b94b0691392dcb311f2f4a3044936136c489cae658495077324bc828c5b9120812ec692720b347c2dd4b19e29e519c216628ca546452c2b4b30f20b25b8cf0b328d2511914614a37c8f93325c698ab15518654c8c97911959492851853ca31dc568c91362555b2c64ccb709d13628c4a93723e4944896333c5788f4bc08325c294a493619c4891629c9b88f12a47c20c339662da4085395a324b145c9889180a29ea5e48c3f8a738427291a7e17a01653926cae8bd11a2944e91656ca489115a324b71192724084088c89b37c4689114653c5697611228452a662664a85d8bd0a556d7908147c4786f91f06f2ec9994f19220c5696634c558b291f2bc47c8c94e8b85e89ca5e47c5d8b34a513)))))))
(br 137
(br 99
(k 8 22 0x5892924a37d111764cca093723e53447d0923a38412a494a78ad1928f82ae69a3e848a709ca12325290bf8c92c45393929e19212a9caaa4951125603a2fa199768b85fc7f06f0be22c5791e54c15a17caf1624f42bc8b11228463c7f1172dc58412647aba5345b54315e266a584f56b5ecab82c5091324f5535fd371790ad10e2e221c990c667ca691eb383f82a9551532042322329ba72444671434c4649492242622ae2845baa644ac226212a449760ab0ce136648c397698aca0fe13211e8b847a124495a11d11923aa98a995aab8b6a8615aca8d591e2aa65d7f08e9421165683e2b2574b0a2229aa496214e22c568bb0568bb574874f53f09911709928a5756d2b21565895a674c888baf22d60ad2849928622e9f9675542ac156b2932989490d32622869ba124f42ec55867161474a747c22c1bd1714e4e49f93d49d0b2cc9192f)
(br 89
(br 111
(k 5 10 0x6f45d5b1c229c444b723a11727ca091d09f0b72f470911274538075832ec27c934cc2ed1f)
(br 87
(k 7 21 0x17d17d2f50b10952414e85ad6474b394116b176324594184c99831322349b93f14657c52d6b34c4e4c11393242329c86f292554b08a529c64c55c26447b260e976858aa85da3294817685902294928a12751709493f2722951915a28469a2213942493)
(k 8 20 0x7084755d0b589e860a72a491d1128f94e2ba0b74e42f4bb29a474a708729a475331329f8bfaa6176afa165049388f86f09523217c988ad42447c7f11f4fcb58870894ccbf95f0bb2be47c8f1921392dd2908f95522429447c6f5848c85da7e1452f29f9290c12624786093f2a62a64fccbafe9c96e14912a448610d66485fc8b29634cad0bb0892055f42d1705d95714228c09534d090e156c810ba15a5884251f10a2eca51091a6b59290bb3251716b49c9e82328b87f14eb585d1924fc9e91d2a649cab05e8b14cc9f9272dcaf93e14f2ec938aba7e21c0332ed1757c45d5314f14f1922b4b091924a2751723a5b8930a70529451828c8afa522c45d95d0a78358b76a52927e67d550c9494464ad45c9f2164f511)))
(k 6 14 0x14947c4f97a0ac9765ea5e17a9381123596e49414a8f97604ca4a5d93116224a4c4c1232538bd047a7ead8524b72841768f95a8b8df)))
(k 8 20 0xa10a492523e51c464a713314e47d0915a4fa7e17630c33c8894e2b45ea564dc27d271be09493a8d89b14e4448496e23619e29c61a329a8608294b11364e45d96e30c27c13e9497623c4b8a494256c61a3209b2c4a289484f9422ec28519186a484592f1e4292608b196e30c47a9667858c5242c8a89121948b2961dccf165304618a48772ec5eac211f11611667a322f55504b97616e1accf14228c61a4a4c425e5b840a3247c4f8bd2b434a6987113a1cc608bb10211e1764f98612930c5b90e0aa912588ad22c3b89897a0d31762b461afe2f4a329d1701628fa36a495d26a30ca993f24a4ec9b884a3a464464a72220bb2ae8f80fcbb0f22f46085d15aa589d05d91225c508ad28c2ec464a313e4fca70b70971768c85da5205b089284478ca2f43489d5245244d0a50ba2745e8b709aaa89c89911f464ad2c51711137cb3)))))))
(br 113
(br 111
(br 133
(br 107
(k 5 9 0x17e4493d47c25457827a978ee5b83c8b22925e88b28426cd1)
(br 149
(k 8 19 0x848dd0dd2924246892a262374a515e1a244410e12c4286f34c20ca90d60a50a920c8712e164b7156b39720952dc790a11721064a9491ba618b505090e28a03d20d4d04b5c42c9272e49d8d10c5972294b51561692e452887156af85c85c8965e87505ca6218414d5ad312dc2f4d10dd1565a8af8d10d321c810eaba89f8b393f20c8f82ca4e14a23884abe2ac49cbd10925c3ab065184a8478a314e0e6b38971114ec2dc8728408321cb73746983082c8af8e618c830595a420da70730c40c62e8d3276258508538e2b28ab13148cb90a127668a7a0a728e49c988a50b559c4b9421423c898a221474450908f8a54c4939090419112748714244820c22cb915e98945544bf)
(k 8 19 0xaf15949c29cd127a2549d85fa122924242fc51cac8b397e43a620d32fd5b11f212aa8284af1562fd3d0ad9474f4c319c4c5430578c34f4888388c30af2fc1425fa7298849d712224a8619ba3a8ac9230ac9574446888723e69ca68bd51c9c909047d4b554cf95b2be30e918278b38a9a3e16ac78ca0964599d0876dc57ca5a46a3a620bd2aa8f9a13221429c8812b63453f167050ada29654c284870a52fd312ae8f828d314fc9789505f892514508c336a172b3a7a1866e82f53156c4c4d1098aa66dc9a88b27e56cab8a72be4bd5558c424a2a520bf17a2bc61a3e131544b91311c4b887911f13152c979422b29e8d152483)))
(br 148
(k 5 14 0x2e454c5946bac66449c9272845288cb025446054f47c84941)
(br 143
(k 8 18 0x2a213152ca195325e4489e898ada2daa484c553604a10951562dc5982a9424c4d104995e2d62d638aa39064ac5d98601f28e418b18b19764cca18772565f42fd8f21c4dc5d92b2acb901949fa8e5653118307351cc302fa5ca8e98a565b89f8c31652da59c57a562ad271311a10b520d4715928eb594333c2ec55d6328e97a3229458ca98c3126172c785c8bf51c918a509d05b92a4b84697248c811231c42e4bc87514a1c5910b90b94c57106b8af2543c81ccb725c2e4ab0ab48c598919472744e4cf34509)
(k 8 22 0xb3a7617251ca18b393b5fc9f08113b5456313120d192aa4e413e2be5b8a715e2cc3caa225449cc30a32d49ea56286a08a10a108c8448409421425290e142b88508a2073224630a5183424954ac4f89b2dc4acb2a4e51c28d3b09510252c4488333c28c5093726256429420c854f42a259d2b19e52d4713d142294448b18a110e1b49f4ec4ad272e405c8a22557109525c93a5651c679868880892e4bf0ea4ec54a622045549504a8bb28e554b9276689591a90a2abe4ec2eca994b53d3d2ae04a93d53cb95e42964ecb928a5645e45ca12aa84f4ac97229e849573442963595714e2ae554a797e1862563588497e54d471a30d6aca6217e93a221090af14aa7a222244f4d124e50c6e8f2918254ab85b92b4f4255230b8a7aac95b26e59d112329984ed1914213659937272172aa94f08ca965b855a46524a194524e35d2f))))
(br 105
(br 139
(br 95
(br 110
(k 5 10 0x14926e50427a4ea224c40dc398b8aba2769c89724e2aa59d632445c458c9193e13e5b8b31c4294b9)
(br 132
(k 6 11 0x2c98112b0b21375ecabaaa5c84716607f12b24eb8912604609415242e42545ca563882aa5c8cb29c12e5c8449225b8b3091102518958448ca554b294a27c2e44889f0a50d42ed6d1c531)
(br 55
(k 7 20 0x256a486d14e44a4e0d22d42d85c45c43719f5145c5275b4aa85e8fe0fe13ada8b22e251d3d1794949104894a3282ec9d0e22f4874c449c951272628c81b5270fe11a32cb512a2448112509509549ca53042360871a54f24e5d82ca560a685898848a4e5185a86d2524f43083690e28ca5059254b903689f294538a3089244e1)
(k 8 20 0x44895812a4a4a5302a292250829ec592b284ce9721761536045da8aaa85385d8a12957909f2cc55cc7839b3e122c083690e49ce10609c206d10c0b45391a24449ca3036976244972e48c8a484ac6b4649b9252f216a1b55509593a27caa93b232598e12240a2886529272ce1a92ac693109d0aaa76514a784489d4c4a5155244554e1060891594529292e405724446972524a78550d21cc438e116627c224a51942624e81dca72e53d060a761465c9392541729e89e84a93d2e4bb13b604234e1272256938aa91216a8cb1a24e0a149d3d09eaf22852b26e28eaa893b0224e4ad6313f24ea78a792727a5c8a49551821b4e168c59))))
(br 151
(k 8 19 0x1190182538539028c84fa4a4d85da7a9d85515527a49c9112753c46c2d49f5141515c416a2eca894e4d957464c685a51949c15d4eca749446d37026e4faaa9d89d89f4956309ea764954f07f0a113e13e59b3e1ad4529409f4944f4850de529192dc0a88c15ac1d4b34ecd0840a9e276a297d26ccf13d29e15546c9994e14f554cf1760afaaad5ac6145554bc8bb4944f52715346405290a2ed551021062c94e14e509b7166087465330928cf0cf4655527a2cc509369d9722e62044882793e14e5d85995521c494494872322369384fa9e2e45096e16e16f5556b13e678598b54e4e1)
(br 158
(br 53
(k 7 16 0x2ae0a91c45d8a101babe14cb925c57c374a92dc10a2f8c227416e2e5452ae21d4f0ee03099221c8524e26c1465b902378648bb0a51725b8fe16e7080ee4d92e12e5089d14a10a558a90be29e658bd2441725985c93628c2e4ab12b2dccf)
(br 46
(k 8 17 0xa14c45e86e81b97b13b4cc9b09b28ca90951243746113124e4e84d84d9392844087f1541922ec6e952136598388a121d6d13b30409b19638976374164951462846784d8dd1452844a9272f40de9896e24e609221460dc4381b99e1fc244a70de0fe308554a2ad66c42457104094e2c8b30af885aa619227ad6136418b724e988679424285385f54705f25d6b12353c5ac67a7649cc109b14624417c2153129c508cf0518be9d84c4cf2a511054a22929720a125c4a8591450b6538cb05c90a5d87f14609529c4b92210a2549f0c12742ec438972a410a5389f2cc1c44e85092230454498a9e2e414e5da4e24e8596e52850925232374e1)
(k 8 16 0x131194538a10bd0c925c528a724e4949b032485a6229d9f24e4ecb91c228a1644e8850820c11649b052a8a1429381aa7616e4092214ab6833c9d9272841649396e5c85c8c12764e49396d0b92a433c4f89726c529664a837817d3128a26225c5d4999392cc6f276428a2a9e1542846e93a1723245e8ab02616c5d8a794e28ca906f06f2e4928951ba284910a2afe28c1c25daae4e46493704288a15d3b21608e998fe2a653c09157c6f0fe53d312e60be5ec65a660de4e5271c23748596e14a3242fa98a664ec558b327c87)))
(br 81
(k 8 18 0x754eca709287e4d8ae09b5ac77122294122224324b915c5f0648ae3f96f0c912e4a45289d8649722f47f21c4fc5c8912123d81315ac5f0fe3d89b97f42c4dd1b07b0fe438e115f49cb708916e2d45e8cb0894644a93e09b49c2dc42a62424cf04f94a49c304e114d2aa10608367c7092710e5b8cb2242dc224b513f274a74c42444d9271314248c865182385490678cb26c4392b1c250849c4f94a4244d92aba8156a48950a54649f31e13b2e44883f9c2424384b75fc1664f9190b92dc8707f57c1d49b24e12a0975249593310626220c3a945292af97227c6f02546f26c709292c64ec93805afe5382cd550a14c48492733d67)
(k 8 20 0x155026cc14653b29e059304a78912be504b6a1229e938309191223585294237455416f4dd3b26c4ec284972e44ec5c86f12233d630cf13e958dd050a8a0da9ba920cf0de8ca4e0fe14e2c89f166505090c11222a21bcb914249ca0a9e0b933c6e867a32548aa8135454c49c81c4c882dc611765c84bada1122ec6494e9889cafe3f89889896e6e89503f91b5244253309cb565ecc98cb2e654c8594757c41a6e12e29c5b83f8b714ebf9471068c846cb92da4241b5314ac2369595529a29e2661b44196e14f2165e5452660b953c7f46c5b4be84532c2668d8bb09732c2249998b2dd6f4c4065b3e514999129897f52429c5992a37414eb78ba93106d49c7088329a5ba3212e32c3688317a2ec1764b9362ac671bc262374372324ac2985e8dd384648aba121522544194a14946ca70a4976658989560dd4e44a9664f90eb3925)))))
(br 133
(br 103
(k 8 20 0x13b07b18c4f527296146c08b70ae8af4dd6b12724a2d51b03188b4943b94b222478a588527624a93a5e16a9f8b5a520b72224f4b58dd12a48893a5208b24426a4a24e2bd2f58c1632ca9296d2925e4b38a4942254c693d2fe55c49cdd24467049c2e493a4a1bd712449f8b193737452cb193f2ce49d3d236464751b32ae4ec55d4b2a646c172888a1057a4a15e518bda764bcae8849022dc910e14a416e3b8b546c254578359721524089d9421592bc8892546c708ea9b8a9ac616a9faaa0b549c5553727a38455509093a12928954e40b216b245314fc0ba2a4a712a5c89f96a15e9285f8b527a2e52709388928d091c215e1724dd0905cab22fd2521d2b)
(br 95
(k 8 16 0xb19c220c9da7e4bc22c2d69f85c9061c297a8e1021b429c835542bc674644fd311472ce5144eca515e25c458e14ac5bc51c612460af2cd2f14765c2744f2be13a4b92b27231a53a4a0b512e48a120830c25c884912284184949111162f25383593149433e555312124a55d2442625c881142278494509221d4c6849555116358b325c494bc8494b914222d551811425382bd252d44955d12513452c5e94d5ac12259d3b2a62cca551c2bc25cb915512e525091254ed2b0af4e5370950c11d4304671691b42758d0c15144dc21244a622e4385251ba5a8528891c21462d5310714f4204950af284424929729583889289e942a58b514e1422d58d14b0a122c538ca0ee16a988de0e229c21d311648483782b14a2842a6928860655242f8b225c8491224a4a8949720a5494dd24527)
(k 8 17 0x10a10a8488912a12e4e89294a0b3214bd087172548928ce0870252e5250fe2844a89d14a4249104894665851ca30ea244b196a1754ac182ae8b34f49b8af8af8953042452f06f14a11e84992929310b3a125c8aea7e24a25e5c96a5385c8b50e229c5093d05aa6e166a39571111554f437949514445250a72449c850ac61792cc9e93924a9d8284b52d65153f0b549d2f1271962d55d12526e4c45aa125789b92b28e27a2924bc2446d316928dd49c9884dd250bcace97972122204958228988c292892a4e0dcaf17f16b2bca492b24651c4789893724a2bd274245144ac4ac598af316928b7a629389ea523784bd270a31ba5a8978a7256b58954fcb7)))
(br 141
(k 8 14 0x2ae292ac8608b92fc524534bf53ccf12509597e5ba4e13e13e244a39392dc27c21cb333d2f12b4c413e6784accf5ac4c44ed272aa5f82bcb909d97e2f2ac99e26c2fca50c10b32fd270cf13a25c5189b0cf2dce105799e3849f51c1760da5f9c21725a89b16b2bcbc83242dc64b0226c5d97233c4fa660b3aaa27caf4ec2d5274bd1915728e4aca1843a6e2629395505fa760a14ecaf05f92b33c9194327616b4dc648bb4bcb915d49c4ec939231272dd3129d11)
(br 149
(k 5 17 0x21c13f2d54716e594449092fca99230bf33c17e2dd2728c33d3712a4f457911)
(br 103
(k 6 22 0xc2889554dc4453b0a74bc2d53f29e116284538af2f24dc549110731465a8912ba504a78978914cd4711117e2225194b25e9285a8a59724c499a1214b44451d0949c4bc5f93e09d17a2d45493d374225254e494895)
(k 8 25 0x4197e2ac3849f24a21c384528c92c62e4929472dc4b8988439c2ab85a82d436a765f8b74fc087384b38b54bc6f051c812d42d49f5e421c2556b22c54c2f4528b31422e53b23252c45a2209f4644444893949422258d474bc3f8b70ee1724b897a7ea18464b704ba22a38ab89b12a21c9f2ce4fd330b729c51c4cd3123202fd4725e55c65922888a54945493f16a5785b8af0b916e9e94348c4bc21cb74a4a785c91908729c5cd7115e48c4bc49429c9290e1ec4986716a8c8a5a8224a578b7246a3898a72324a7a4e2220c217a4591912a2e452cbf1c2b58ab25e2bc9d84f96a0658bd245112de52c418c927227d2504fa225b9272ba53c948a74dc4e42449b8419723044dc17e9b95f15ec194629c51cb707126eac92326652d2505e5370914944dc5f8912240b22cc614c417251a666ea224a44e42fc2455918252d250dd524374bb1472e4b69310bb17e918c949c49ca393725509))))))
(br 158
(k 1 0 0x0)
(br 132
(br 93
(br 143
(br 153
(k 7 18 0x4fab22bc2b222e4892b282cb97f10e2964fce3a9a04697f10eccb2e4adad15927e519432dc21c256153254a0a2e52d5f1c24b86715e19618129e32c955544ad4938e374b75d452c52c57cab1c22aabf9412dc8bb6e14b2ea2460cb5656b28652c9509f02c922254c6aa66649fa4a2922a6a58a9ab24384a946374b769c2ea2565048727c339231552928b84395ec384f8af97f2dc7085055f21c54ca4a2eb38d7)
(br 90
(k 6 12 0x24a3749f1e427ca309f1fca180fe4f9464b92714b102092a620fe409123846b0aca4a524d11490fe344928832a6518dd2dc292baa2e2460d28b857d171fc234911c249cbf)
(br 81
(k 7 18 0x12e5b9912722fcb393f0fe62563062d475d45f94132661d6d1251ba2fd270ce96e64cc393f2d695857cb692716b2dc5ac8b8feb1941326e18b584b28e54c5f89b1ae2341ae3f8a3896374b70dd25270d2752c374aa92529257c59993051cb95b4aa848a4a37432e489272daa485b8bf22e684ba90224e35eaf9a2b186ea821662d6cea56c68b5a8636a2ac8b8832be54c58c1ed470855ac8b855aa650d810b717e52d6709b32d7b)
(br 72
(k 8 17 0x182182408e159c4e4408dd564c88554af8a92545c8939a2155224ad0ad48c6eaea0b72549c9363229282e2ba8d758cac96730e5042e4688b71c29f8b68cea5665caf95eb584f8b587f04b8cb1ae3f88f52c52cb3a720cb1fcbf9296dc52d9357c30d3f0d115a56425c9289d15a2bca48b189b102db92a36ec984a84aa4a4c4b68c48f29f85792913a4396e07b2944940dcd12dc569490dd2bc2ac752520ad2dc9b49c2fce16c4a18aa85acab1924e44a468ace1569392a12a3588b89c902438275712723852513937212ab589b644a189284795f2dca392305b90e4085b936192659430b708d53d6b52c22e40823ad65f83f89b35d7b)
(k 7 18 0xce811ab3aea564a986521c2dcac91e494a185ba9615a274a19ae2824fcaf1432cc5d412aa994d2aa5e4c594929eb78a49635642552313959c5058716d2d6624708b6ace9f8524c88d13124955349c15e9193f29e58ca195f2a62ac938b583ca9621c4c4a0abe15629eb58871ba624988afa4a50d530af9292bd232dc344d70baaa659d175ec7f04691710e3f83707f296af83f9c250cbf)))))
(br 139
(k 8 18 0x17e15a9c8dd1a2524998710b797b6349997916d1ae548af9a25246eaea08f28c0ad1ecb31ba23cbf19159d2716f3065245a83054909511e6887115a04d2b423c9529243aea44449ca31ba5b84f8d712e2fc12eb1946122304518bf2cea284896a2c635d335ac29aa28b6af617b17b57d4d59c21dad1272f69c8b3b224441ba22567362102528d11672b421c915d41fd8305b87f11e27c8713a5eca696b4cc5a89582ea53a4e6ccb58b71aeaf860d2729a35d53276256b189593e04d94e35c4f8cb172afa662aa65cada7e5181bcb3abe1aeb79271672debd98316a1ae12e5c89f196518a2a9e3584fd7b0b511e9394505ca4e3081ecb5146b2828d271fc2f64681c46914d1dd631112725d43748f49d5f2fd31)
(k 7 24 0x18610e52d472a656d2714659c9894f2be50c9f8ab2524ec9989513e2bc2acbf1ae069ca70a74ec9489dace9f8b79c25f98728e4c4358b70c18a48b52b42fcb950c688af1ba1472fd312b2938494a39226045eca2a62384d748c0bf48ca19592d24ac928a349d11)))
(br 87
(br 143
(br 133
(k 8 16 0x3042342acc30c12cc518cb1d4159644912742549b8a68bf2f652c59a8e0ee305390b32042fcd7494c086584e97e988634ab97b24430aaa2e21020de4b88d12a1597f28e1ae2ea28ea58812549596e28e244871712d46586b8cb10e49ca397e1062149589f956519720230630e43a9025c40e4710c69a127eb89792442de989274ac1344e9252aaab95a06f126a584294623c528a593a0791465aab216a9183792a21c2542c82dc790fe67451922272958d72acd1)
(br 165
(br 91
(k 7 17 0x712da3445b4c88dd554928870c11221a2558b51ba04ab22605550d6183534af93151c1acad1234ac344d70e5790dd10e2684ad7917935c9c92711aa78244ad1ae24a4a8dd274095095245791824dc9c872375a1025c952da1c498830495235790ab164254d109a26268468a4a172345b52822741e4dd1842ea9c8ab85cb2265c65cd129eaa86895a534388aa84a92248c6b94714703b13eaab061ae38af250529)
(k 8 21 0xd119c24c918ab2e4678bdafe12a6588f14618201bc951d4c10a2274309415b4408b6a6233c2c91a16d1023a8910b52744dd292b46e82549b046ada5c8d118c5b4535470bd91ab884ea561fc6b8e20cb1563f92b36e0ae4e4438618b62ac469830911c495aae172a384792e3064d94f0cf35d5f19107f15726661aaa32c6785f5710614a4c0972252244ad28216636a5c8ad11a9884e8ae9726e9520752caab83aa6228e5c8b695a3064acdd0b513abf84ea9a0da9a119ec1849aca12d470b530c55a4a4a527))
(k 8 18 0x4fcaf813668ab25046e8f232c5ec5ec9cace35c504688c11412a446aae51caf92a2ae234bf09386eae2bd832c20cb726cab8acad64a86e94621c12a17b255592eab89561366baa626e29a11aac84baa6cb8a30952b25e498b1216e54c6792359c27c66498971554a98aaaceaf81fc9b0b725425ccb10e568d74cc15764cd292e5bc5bd5f26628c428c9af61724cca08ad262374a90ad4e455c5588d1ba1ba5a84797e2aeb386ea7211a51a4e376097152204b692a1ba56931274d086ec7113a53d6509507912a26aea09a31a4b89d21c2826e84ea9228c644d15fc28e989330c9aaea48ac94719e9faf229237468a722660b298895097344a09a11ba274612dd2b)))
(k 8 18 0x16eac80852dcd10ab07f29ea5a626b8790c8981182504b725523046abe5f8cf0bf4dc48c9b8bf11a2a4a782552b2ae26c92947246b7a224d42fc9b8a5a620f22542d5311312442fd8b16628d2b0bf48d2701c4dd10e2546894f27eac94b26e4d4b38d74cc94812a2e4bf0bf2b457417ebdaaa9485fa7e29628d570a58aa8c22745997e1d456957444554171444345295544e8aaa62a58bcab24fcb74dc344b58554688aa96b0bf4945aaf29b93132e1551e4cf5bc33d570cf0bf4dc5c87328cbaa5629a07e0ce4393b2fcba95751c1691222d55914628ea5a4a52449412a4baae23c4a4ad0bf28c08cb512b2e428ca584ea9213a9b929344b30c194623cba817e4e9465d5492b6c58b28b8a9614623cbf09a5d4308518ea98a4e24a17228e4882dd375b57130216f15a929a252c345230a3a4aa48244688b955cb295f0911a22fc59a8e0e2a29394ac2e53135d0b))
(br 96
(br 104
(k 7 15 0x146af84ad2708d12220c20cab22e1063094609128c970939334a49c965106256244419564396e01ad1f52cb723c1364cc938ab09125c43a3e45c4184e44e86524e488874dc2ac4b8b517252d2b33c22e5a94e48c09747c8584d894a4e33846a6e5b84b91f45c95)
(k 8 18 0x4b828c4d96e2a4598c310e19c398959c13224ba3e11f2ea4b8a313f2fc25c99a568b8549372864fca70858cf5649181ccb714b1fc9f83b8950b721c9747c23ebc89509b12aac85e49510e4ac858410ee2cd830cf164a305183792a9394e2162545e425c7147c2544115f1340e42686119451c8f93f20c57c51c6d2f220d2b09fa9e2be9da465fa4a17e24a3385b84881c45994342d252fc9d05f91f12a4cc9b93a3585f90e0b314a29c951641cca30ca24645c8f8ab296216678eaa48678959474dcaa8938a345c09b16542c3392a2cc9589490e4b9230612ac07b216abace8b894a4e33c25c08125c678720945583791a5b84b89a12e122554b72829487552d1f051a2e5389b891a7e15625c0965187307e1dc469068f828d1f45c23e5b93b11628c670a30ab48c8b89fa169584fc910914a5272fcb9))
(br 84
(br 110
(k 7 18 0xcb0790710b74953310e16e0e25989549c4cd795649f823e49c7f0e624e20cbc9230eeab96e12e4889b07f27ca2898a6622c5a8cb52c05b3242ea439312b25b8269661e45049549cbcace08f96d504185311c23f84489f848912b8a4a0b62f29b9432e21385b8c92544c5450951712244c5454aca3)
(br 146
(k 7 16 0x835649d8a30db96e09b99e5bd4b1b441a1624eaf85ba8e1464f94f27e26215a9389890e644b88388f21564a89988128c64421c5d0ab1924a922131186a585687156425d9114b51c9f15f0a34c4c89b71314cccf09383fa96448653851f0b710b2be9394e27e4cc25d311c2918d7)
(br 152
(k 8 20 0xd714e5c8cf2344ac939172764b8568a71ae648ab21c8588b0b70cf49c5c42e48704b0ce12e418c907f1a4554ab0418971222ac8913a4396e0fe21c9f47c6b88b52c9f80ad45c6b9272e49702d2ac679a11922340621fcb382906a4fc29c4fc970520d446b068b8558cf47c6b8ea0d2208aa82d4b91ae3a8ca13b2e43a89b0b722e5590b12729c5688f96609745ccb05d33c0ee5b8ad1964181cc5296e4685d51719e102102678931562096a23e3220feb693336a5ba9635c8908596e45c93847d372da2e447cab15542c89055a2e658350821946b86b99e12e598c251847c6b9331ad23)
(k 8 21 0x29e23eab8772222568b92211145c5b414b1c4709412dc5c4cb55d1f17111a33d791412d4ad1ae4b83a8cf0a71412d4890cf64410e40af235c26e8b8644478cb2446ba3e4a946044902112a08b70e23851f14e022591554a798b342184c0a3e504951ae15a505174fc08931a5e44aa3e5689125245c25247c915c5330cf175052c52c8725c9f92216e51af21d55e499b3a8f82dd1f19e95808752c16c9525c51a3ec88d7028c915e51710207a2d68b88d6041570d6252439c131a488b53024fc970ab1ae604a303b94655d175b447c6ba8216345ca794319e4cd110d72824ccc091111f45d232e452c12e2697126e16e2acb909495a3884892a8f8a708f45d27))))
(br 95
(br 112
(k 2 3 0x72b2929)
(k 8 18 0x20822c165492da55422d792b43b925052a4e6e89f12e4883f88b8499160d61ec9482c95a1dc52a4e0d222e3f88b1cc9109328c12218c6ea822dc3492e061a9612251ca6a4e4ec4eca30c8a8e24c5b92e858598aa8c628c1f94d47c25c25c3988b13a488a345c48c08d1661b4ad1a49712216c3786708b8de3f84b89330c12c4987f28c414c4890c309395a489251ba3c89888b02ea6229c3ba4e15a519a905223e374988b2262d089713b14d24e4ac555472762aa91819d6d2746928223e49c2589719e3f83f893836a7222c4e8d225d170939472aa9892329616d2aa4fd314e55b22419eb194727624631af2044a4e112338830414fc2ca6227c3289889f2e42e491044a62d0aca12e19d47c47ccf28c33c92a7e11625d2322e0af81a50b33ca695a45c9d93a104328b949c28e28e374468cf2763495b19c3749f87313a2349a9060e628c9185ca1622cad11f0ad2fe9384b12e24a679171fc8960481))
(br 81
(k 8 19 0x2dc6ea3e2949489285ba4e0731651f12629531011a25a621443da8e2625b8a545c47c24e5389f1445288514145cb906e84b83496e295311272ce2885682952702d4acaa8ad4c44f095a62a5885224948620ad45cc90cf1e42dc47cdd27633cad82349384496e32d1f27611a9584e8dd0a589733c2594726e27e9388f22447c5b8aa2e452a169889589c87f16b27e2d6569552ca34a62194528b945c26e85819e9296623c2e4348a399e9894349c998224358568831a4cf0fe1543289f0833745c83f8ea8f81f94a12e4fc9c84ba660e62593b0a749c9b8a51728bb024086785ba4a50c0e51f11e25c42c2621a4cf45c45c9b88307314a9c96e448c915a0852dd7902eaa5a3eaa95b2764cc33d0b24e50d2911723e4e82e41ec7347c9f0b2a4e046a8e44a2e5e445c9d1274a45d5332865385b8cf025042a4e44a2e4d413f29d6512526e4eccf2f28583993a959a224e344565252922b4e1)
(k 7 18 0x23e3247088108116623c3929394f2764b893a16678938cf04199e348e65141c28f8928cf09a2e5271fc2ac93a461562dc9f0cf24e1025b8e14dc03995a5b8b91c28fa66256458a08e11751fc47d3913333c42c918524670d10ad224b747c26cdd49c4dc554288d11568f8e12520fe4dc9f12737426e375272aa4a49599e0fe16e3744f141064428a18e69fa9624a49c569492823448b1e453917)))))))
(br 93
(br 139
(k 8 16 0x2ae2be53c4b89f106089134c94c417a988ca13663c538988a7294525472e429c1bc972b40468f653a622dc57d250b396357c7093e2be29dbf0736bc5bc344b3a624944f8de2de20c4c4b963c17257c9f25629d7f28c49c2b44e84f912306274614c4708246b39721c256828aa7aa20731fd5f091ab6515271c298856aea3789583796d1c2c888606f2927093b2f253caab461c211a15a709720f60ad134b396d52527276c6860ce12da57d252fc1ac218c324e2565985f8b22144d92a06f2dc3287109f166274d114f2b46342e56d2fd2f)
(k 8 25 0x7947c2ce5f90e60c8893113157c4c4a1a4604d068851152ce879224b70ca2b4bf856c47c63116568b30ee5256d037ada5c9112f25552f098a222d68f92e10e59caf87930c04486510a2d447cd14bd49097a3eb68a3051c4389a5c97e28e16a5fa4a7085a98655c4a93127c9d8988bf28653848d3117e57897809b13ce10d628c4a8734bc384872d64ac25e709252944ad4709788728e708cb12a8f856c65abe9889995e16757c92a8a5b8b689792521cbf043a4e2e47b0d10979722744bc58cbf0f25a96926628ce10a89672da52d5f4c45794527c21c5f8a896a3453b027c9509f2ae49c7f04a96755cb705cab29985b96a8f98617e4bc49c5994308e20c9890e55c4ed471272bc4f8c329d19))
(br 140
(k 7 16 0x12f25625e186a382be61ac629a97857d5951c9d9061062c9450c329693849d5f0bd15f29a5ad1f26ea3a56578618af83f8b51594cd1f20c47c30c8f95f2de95a8e256708ac94b09623ec1a4e0e65552f2dc18416eaf92f1162d492a4e10e8f99226e26e20ca714a28e12e4196a47c938a29274ac4ec93a4a24e14a9299225e7097e03c84d63c56451af62f69da8e1429385e5450b91d48f892a4e097254439861652b136384cf)
(k 8 21 0xb753c2e44ac5f94b53c459332d612214b2e4a117e6785fa760b7284c34dc2f212a309392dcd10cf1864ec51cbf50d1129219e2fd2502e56d1432442be5ca6e888c924a938a79270b94dc4ec618b925457d4906f24a14a28493abe5184899e25649425c164928e6574b91a349c9d8489c25f86785295524e4a9253451703a9451164e48b8b515d31ea78679174ec70a6e2aaa4a5e16e33c4ac5f9722451f08b94918614a9d830c3196d1d405c9455e44e885244755246053b24e16b32ebc87a1222c8514489724ec835c42ce50c509226889394532430d394dc49c2457b16a05fac65c8488951a21d52759c15e3a9668f82fc618b747c538a1a7617b2fd4505a8ea684122296a38ea5f84b0b2324324b731629d2714323e679174950b)))))))
(br 112
(br 111
(br 104
(br 133
(k 8 20 0x17221c17c0aa1b53917a2a4448b20f4a489182653f2ce2c90f13121cb928c61c4b09194621c1acbd1524185645910612cb502c8b54e45e94924c51c878518a69724c4919532b24f41ecb519e41849a4e558388930872f44d91319c0be16444a8e12c1b90f2ee14618c474932469389f92b15c13f0da9c92b1644490f21c2261aca119cbf11d24e6b89c94914719114d584c986559c63c5a4269160cabe82754d59ca8a922ae51d5312728e2c59d0212aa9e91227a17a52d1f30e35c9392b21e9882642c4b68da1324e93d4c57117316744c4384c9022662b88fa6223e3399e2a655c5b47748cbb)
(br 103
(k 8 19 0x27216291829e4c56d10959c5f1471269b9a91062ce9c8d49094d40b62649a85d5444bd9908b1349c9312e42da2e4b12a22757105d90e4bc2cc9d26ea4a3a1a148d5919109d4bc28e9793359c4bcb533263c56d3f12f5c459caa98d2e2ac829e99ace43a2213916e59c469062242b29a89788759cb912f26a0ee0e6e39732eeb38438d65d8ad93704289a5c8458ee5885a8b91555444bc9d1592dc58ae2878b88999529e8468b69321664e8a905485893e474b312609f43c59c5f23e5d93d1dc24c35854cb3aca5dc4e8bba6615413d1f27a5d85d96223e9890e1662b88485d8b916a409312664f53713d13724c5989b2dd13)
(br 93
(k 7 17 0x524c885251d47c2660a31dd5b27a4452f0a0ab6a98bb88124c5449f14917a5b85252f2d643ca69652a6444a8ad21112ad2b2242923028e94121e44443d5310f56c8933a4f4b6a8e15344c2a62ad1f0b95c4999474742744493d21e332a3a2229695a6223a4dc95856c9344c44c670cd95511f475b52b24442ae3793323e40a5e598ab91f2664f40eea98b133228c4096e4ac4bd4705749d23)
(k 8 22 0x2621262c2172b6817c5cb3e2a5312c41064eaa2cc9a9474585392b25a49f95b05b95927a1a5331372b69c96909d2245ca2249ca48b1858ae24e41234e53d17a4e82c49193b4f55b1314746ba26155286504a9842b3a2a64ecb3ab62662a2b39355dc2f5471712aa989628789b844a3a84812e588a90972e43b83b96e1021dc2c47f2cc1fc9b0b30bd2dc3994709713a558a914748c4b02587f1341664b87f1942244eaaa108b193330617ea985b91317e1525587a29a9781ea4617a3a23a13623a4996e2ee9793f08948c59c9fa8e23a9582cd230872f49d19c1128e889a625649e854a122c84ccab43d1f))))
(br 92
(k 8 19 0x11d29258429233e98a8e2a6998a6a1608b475270a69168788594a958c1a4647c5dc48d2b4444c4959292165b49392329247c9aa7e1122664fd652de4c458a2605d87242d6505389a9f8aa8b4a564499d1591844ad6d262019e8e89ac6b9aa488893523a67447c5aa929495201b4b1266545530811e451a3a11f2a2a4933040aaa89a5e13911f584a4a2612f47d514d49381fa522a21629a91348c2c29aa2225213e47c918892522c4cf4fc0da58a5613e25e9c9232a24a495942598aa82969591f21ea893f29cb284d49594e30847d1d26a44c6b032a2247d29044a565a451d5125212b225312a6858214215312a24d51d1121748789aab21641e49f2c432260d1d16652c9f9112ca23a8f895ace4a42522151d54c87ada524bd)
(k 8 22 0x2d24fc47d59116a98216b49629582c569153564bd089885a7e2fc44c54cbf2f5551992ae2169f8b71346441a8832961352b0959475a4a29612ea564408a967413121c4f8b729a5d8a515611a12f42c55485b6a5e89710b2ac5193f1a62dc9594e1572ec5299e1764744f8aa8971765cd2f33a28cb31ae10b22c114bd14a5fa924483a85985ea7e17a294bf02e85044f44da92c24fc4f8b491314a2649b052a5e598870d60b219c124b32fd490458d313627d9f1762162dd490f210b2fc9915259c43a56448ca029c4d90b2a467a922fc588989661374ad1110b22235d3f2244fc88ae29e84f8898b0a7e5e8b11472fc584b733a1690ca5e99d59c2165e84496117a88a56133256548b717e9e889827d534f44f52b23e5989384f49f8bf4e52f2a24aca3825c9597a26c518544bd2fc6b8ab42c94a925082d5292564e44e8b1292256ce889b2251c9182f44e54944cc892b47d35)))
(br 105
(br 132
(br 110
(k 5 11 0x44821c4b94942c8f88f92f10ea997a1fc2928f87f10e4f8858a32cc2cccf)
(br 140
(k 7 24 0x33c14e9d95316e51c8b08b4744e44d8ad0898458bb8b69799e05b12667a662665b82ecc79632241cc5d99e35e9c842aee5350f27d350c149c8f84f8cf04d94f13c4b8810de5dc479570b129c53cb74bc4745b8a521c5191312f2fc0da97a4e1624e45688159c25e678a528e85847cb14ac2dc5f9274ec29e678bb07725e4cc34a8e9a9661760ad2fcb10a4a5e8f88789b16649c438ca42cbd)
(br 164
(k 7 15 0xbf059973136538bf14a2f52f09f17e5885390b28e26c47c2ed2f0ce5f92b1c42fcb70a38a94bcab92b14747ccf14719e53c4d828e4cc5da4a1762c5274bcb326e28e2e22c45d8d4a8e9786b47c17628e598b1127134b994e32d0b04f8b147cbd19d19e4cc8989109f17a13e8fa5e11f2ccb1a160aa49c46976554bf085a4e54ca593329e1629b91f4ac4cc1225385d97e9385fa564dc4dccf4d489)
(k 8 16 0x21628e678d084394b33c89059a8e68426cd0a6e8886786785cc5299e2dd2f2cc47ccb54c04ba164497e25e8f97a25e5b42dd611610972ec43d0b5742bab692709f2ba6a4b08894955b08f85b96228e2da2dcb114a67aa628c8985897e5982cd532a42255514f162444c692917750c5185397e2b68990f030a522a42528999e2222266796616643c5f97608927cb155425e679292ae51caa90f4cd3516f26647cb094b0cf2fc19ea386d21e19e4e51f5b42cd254acad04f95a0a393e23c4b8810f642d1f0a99252c4898872dc2b4bf2cc71))))
(br 136
(br 139
(br 103
(k 8 18 0x10626c2968c94e13a9e88c9424944e5371252a45c82d5190449022e28c89c9661653d09d08120d691721394f44f4419021374bd4b5445acae848902a389c8c34d44f4a91252323682a52f4a45d04f96d24a2d83b8c62a227c9e88a22c408b31725f836818d4b22c2857526e1dc1142d97e12e5d4a91ac4e4aa85482baba9f8b5a6e26eb389b92958c4dc5a89ea7e2a5610b89395753b07f1362241125993a2144883f96520454a961190b35c45c8bb2c6a59291b513)
(k 8 21 0x2a497051b124e49f0e212e4bc4f8c107f4fd191ba0570aa94641b060824c4bf042a62c5856ace0c116a2cc4f87f20c9f841060819644a7e2fd4516a1fd8962c4fc98a7204196a5bd710b2305194f41571bc4f87f4f44f5650608912044597e27a41b6e26204888a2de4fc979520fecb91215232844aba1c468d394f4cc898ad21124c51926aba85dc304a912f2cd3d17217eb4aa25386d0978bf17727c9ca7a28a13719630c899122cd7732614e2a53d06d5b45295a15514e5b4b190f5dc5f87f14a5c82fc971352d2528b33264bd1909bac23025dc2b4a94f53f12f15527c5f8b9155134328b4a321b4c14a4464215312ea18213a5e8611771821fc5985e89d2ae4643f8c10891653f17ec49390c08e25aa7a09f9129e89113e43c4f4b72a46e8989725a452c29c8993f4bc4649f97e1161b45497227e5745e89f17e4645ba7a9486cc2e487186c984b93d2fe5b45485f9724dc8789f5dc4bd69544bb))
(br 94
(k 7 16 0x2ec4996f2ba51cb708c9531ba1222ee5d8c11664ec89a5228cb74bc9593f15327e12e2d4931665f86e8ad03d97e4983d85f919224b68c14a50f1290852242529f90f10a5f8369722a50b09b8a12325b81c459836a325b89b4bc9d)
(br 89
(k 8 17 0x3a85697e2a4aba7e4dc4ba1627c5b82529796e4483749d1554dd35021d532ee25c5c8894bc15a4944497e1dc4ba7e1b44e8a926e5d8a388729c27d2b021d192c25552f2261121fd370948b521c2e44494a284172369520ae9c85a8b91424e44112f2740ccad036a161529e9332ae4bc274a712f51c2245090e2722c84f49795a2e45289d2ec5d4fc0b91d4b507f2845d45d8ad1374cca912f09c9191ed1327413f4dcad1ba2e444ca14d44f1191425f84e8a90b91192d45082e9912b20ea3489994254854a7a438bf4accf)
(br 149
(k 7 16 0x1311168588f17613e2ae9995113342cbf2962169e89c919083564262549722ec2365c88b52c42c8e8a72ae18c3b8810ae232d097e13e266b386d24a564a5814cb92a53f0492325645f967106358998834f4cf03225495921ccf0cf2fc9e96e0b71ac19e52c9f86795114eac9521529e86796e5a4870a728d37)
(k 8 20 0x46443c469022b4a7053a1e4e86d087912374bb0438ca2244cc4e9025d4ac850a722323699e2d215a999610a10922445dae21b4b29596642d25682dc4b84e99e56c5da5e065112538cb176438a30bb2fd191ba9a8215190891ba10a8c851cbb14e9c88c9422b53f1643225686d3324bc4d41125fa1e1b48992f4649ea5215a226226448999460bb224870ad2fc43d294fc4c450a72ae8266568b94bc528508ad43c2b4448979729f8998a349456d3127a2b62b424a43a7e13f2aeb084fd0f28e2b5673062ee9e96d2620f64bd5929699836b4229611e4dc438b914229d3f44c27a618b51764d44fcb95d4584584ad2aa43c6b050a5e5551d33c15a9782b56943c4bd3f54ca9)))))
(br 140
(br 139
(br 96
(k 8 16 0x42c8f97e16e25c2dc5885893e2144b88b29c16e8991217716a4f86f1669783b8b328c28c1483f09f1c447cb712e294bf5244a451c4f8194388de5889d10a12e2156b0bf5f458c4594aa49362d61bc4b90f25e174518b72f410a1d45186d14aa497209e913224519062fc42cb904d2aa326b389d27a1892faab8ba24e9789da262b8538ca0c69728584da3e8e8978a29394f45185f85f8bb19e3a8892ce4f44ea8e12f134528a312e17e4bc8542c0896045b8a52fc4e96f47d490972f481)
(br 90
(k 7 19 0x11628c4d89f2525f8f617e9a84fa8e0da1a84d4a38bb2fd0f07b10c51c2c53121c274b713117c2dc4fc8129c0ca2525c94e26c4c86d05f88727a538b48611424e4169622ec9f13a204a50ad1472163982b252252938538c214e294bb05da8e4f81fc3d97e8f838856a264e9660ba07b44c3587f2641dc4e9862dc1864094215a5c8b10b30a1204bf08311325e52c5993a1cca709d2941cc538aba8e2dc2c4a51762748b0bf16217e2752f27ccf)
(br 54
(br 103
(k 6 14 0x2ec5284184193613e5986519122422d7f0b8a76928b4a9217cb105b85d1a42684f2e452c5d8185692cc5cd4916e2e51308305b22c5b8971ac0ee4c84c9161124b85993e29409a22ca9a164a41f91f2e4bf)
(k 8 21 0x2fa9fad653c9914a5fc215310bf23a1912feb49495ac4ec878c8ad6b896207f27c37b3e28ca585accfae21fcc099929251451a4a59c1bc9a9752965245a54709713e51c891472941164b84b96617a4f8a52ed2904fa8e1463b87f10e4e85144a54712f2ec51c4493ab485a4b19629896e28a1629889f1572fe5d56909f5dd6504b9622d65193f24a19129e5fc5ac612c4a593e59c27c2b4a396e13a5e89784b95a5d8a497294ade0a51765843b89f2ea5f8a7a5e17e162c98830f632c64d2f13e5986b0972dc2fcbe8b72ea1ad3147c2c40814fc4b8a3264429691472d225c989722c45297e0971a44bcb91132644e8a52cc25c5d99617e12e588ee09912e55cbb0972c45189d0bf4bc870a314722425cb113a5e84c8a543d0b))
(br 78
(k 8 20 0x19e27c5b89710e16e16e294678c329c27ccb18f5b44d8a116d12b5542dc588cb2b42dca32cc0c230c89104450224ad16e176208991621744518f1a44d8a11340892cc450de0372c497867a2628cad0742cc4f4771c416e9e90f0b729c0c4b117608a679161472246593f2ee33c224c309f2c42249b0b72842ec619320e244c51c892cd491290cf0d222c4a4772b45085993f0ad33d470891421dd1f4d41861ac518832b428c5b93e05d2cc358a51cc2dcbb10e25c226568830e22945d86b14621c9b12f43c16e4bc8914a25c188690c333c224bb1661045143f8e2214a710f15a47c2f88712e1125b851d691c4cb12f0972cc518ad0cf2dca120427c59825e4f99643c891360b5b624b93f284bd)
(k 7 15 0x5246199917a13e29c17ea485894b5b5472aa9f8bbb260bf0bf1dc4e4b12ce4a5470892f425c8112f5bd6905f9295a56508917a25c8992f0c8a8e9f851d3517a879653265d81dc5f9470bb2954909714a2648117a8589f82ec44a7e2943f97e8f8184bf0bf664594a31692c531)))))
(br 94
(k 8 19 0x6d0368312c4a284fc2c52f32d0f09b1248993d1462849f10e09a8b496247c890d6aa84d972089252d892628c28d0b0858731721968f9332b424c858ea2141162247324e0e24d885042cb92b4972c425223e569121128586a216928da4f4bf0970a99965d89792949c09224c6d1768f93d2dc02924c858bb06923cad1022141a93d15413d1ec9313e1b44d8878a38508625a4bf2c45b8b31765a88782f8939664c49596e23e12c4190f2245b45bd0f1064f4a11364e89788f96e26cc1)
(br 89
(k 8 17 0x2ce12e51cb112914a0972c49d11f1352664e93d0594a447c5a4b107a23e24a924e52f2dc4bc474b729c2dc1424ea8e47d2702e93529cb508114749c4bca389496e1744090b47cb398211f2dd2b060a5e21c2c50b0da4d53f01b44f89726425e38902294568872ec0592d53f0e247d0b0568ee1322d84d8d25880eca48c14bc9d9532164ac42c4b8870ee4f4a487106d4953f0568da8f91210b1fca12fc51c3382e812c992246916e20422ca513e09297e25e5897711c4fc5716e44cad23e15a2265d8991dc0b62245d16729e8983b8820c4a582b52f1a41dc899624e84d8a50ba44c204872e420c53d130b74bc5889ab6250851c5d22627e59c772ae1490ee164752520b21dc612fc2741a48b1425384089d0812b53d09a942474872d4cf)
(br 79
(br 154
(k 8 16 0xfe44a5e28c3d89710e2c49f844a1e0a3853a3e9f94f2ce25c5dd332fc2c4618bb0fe534518874bc4e88f88da2628c17cbf2dc47c14a2dcc0912538d29960625896911f4e42245385894a274bb43c85056c891965d97725224c5b80648910a1965b85ba9625cb10b72742dc658b10bf25cad1b404d913264892ec5284d8892c44b8c304b8891024e95a112538a133c21e24d810da27429d4b0a72ce15aa385090e274cf052a5e5b85892f19e5344ea3e08119451cbf2ecb5)
(k 8 18 0x16259c9384eccf18f0b714e494a4a4e46cbd9332c45d96723e52d4721e28c4384e4a5927146b88bb94714e275332520b6ae20da58a762748988733c0b89294ec6d09728e9997e1392c4b518621e5d89d087a525385ac1346d4ec8999ecc8a3a924f412726610443c992044a4a3a922c243d710851825894e25c1844288111e1022144782c9766085f18625c2148915a5f821c4b97e18f2fc0e25889b0bf4a45b196a385f82ec9b2eea3a662746d08f14d29c604448a727252c3090e14e4e84094225ccf4bc69ca38cb47d3f))
(k 6 13 0x9d899885ade2ed0f29e51c2669a82aea3a6aa5853d4b594c996f21604d13d3b1674e4cf0a999e4e443d6f1762b48e96e13f4ed27)))))
(br 92
(k 8 19 0x29c0cac68a7aa251c8599ea490f169182052c8124ea49552fd0b0bf51c25ebb8b747c2dd290972a45a47b0292b19932fc8595522c9b842cc68d62fd4b09b44ccf19f23617647d931866b454a628b893860833c5d97e4588745c45c989529584a51711b2524390b11716e4d4194a744c0a145c53a5e42d5109494e519661472644d83a89902709b28e2146f0a32dc569165ad1704394733c568a11465ac498b714e9588985988545d35097554b1045c972c442c0de58a2e43c6d1520bf43c9310f2dcbd)
(br 86
(k 8 18 0x2f433caaa2e5488d8514b728e16e1bd692ee166b5a2e53443c8b8858d21669784b8b3554bd4a45a52b26a3324c8d488baaa2c5710bd10f2a4b888dab647d4102cc5dc5b99e4dd1312e5453509f1571461325a96616b4a42cd5126a205690bb24416e6795226e2a2488cf15217e8584ca3e4ba2e25254c42c4a4b345cbd0bf0990cf5a5174ad610b09474d40ee5bd130b72cc5486792e2a65bcbaad21692dc5485a9352e22a4cf07b1442c4b892f24464c6792eb6a2e0b314e55c93a6aad94d4e46842a4519691321ad172a60da5f92b0544a397116e8bb325749c8bd2c531)
(k 8 16 0x4c9493422fc2565988f8a4895aaea3a2e2f4b10b30aead203f99e2cd292dc858428970fe5145ea3e2e25757d0b32045ac40aee8b8588bf4ac4e4bb84bd3933cb495b4d416e328348275772d41945b952598588bf07442c2a87f13413427c5b82fc6547c46d2f68449c5156c45cad85a9661a845c9709597e8588ba26b483284d256a68588b71660a8a6a8b96a1664e88b04d06b194275350825482751711e2cc54a8e26e4999ea484e84e851cb111347c9b8cf1254909d21e6d4328a31172262695216422e4293228e47c5b9532ea152a58bf0592c5394c4a1))))))
(br 132
(br 93
(br 110
(k 1 0 0x0)
(br 104
(br 103
(br 182
(k 8 20 0x15c2b533226de8410410cab28de89a0e42d6488deb1a1e44296518409f97f1a4498b50c22ac5d05a25e14a521e4a4ad21611e4214104610721e4192964e81134a44a4ad0d6605d90226347644d09d52419072184b295208516a23a34969064568651692742b49c96b152de9620b308316c1b88f274a2889a1e1dc3486501193a1942c90a04ea3a2d84da6643ca904d133234408fe11d0ca9484b90a634214b10f22044e84d2d4510ac94b1629b89ba1610e2ea89a1e26e8e9231ae1374a54712922648d4f1452661fc8786909d2b51115b0b52fca58b72925d56b01dcbf96526aa9a1e53c43dbf0baaf65b8adb26514b7885a9228e5dc6b89f4cc6a417d932cc54c59a9621e56d3f09110b5dc4389716e35c8b4bda1)
(br 50
(k 7 17 0x4791d2440b48907a2049f04985d244aa8772ac5983c894ac24bc3095226a2a56509a03bac25491a07f0558ba489332245aa92252252b397d15343cb78b3843866aa839102184ad06146413eb399315a46420c9704b90a2a57d15543cb1)
(br 149
(k 5 10 0x4cd4914947ca390f14720c22447885ad69b8ac8834442745895a23e59539)
(k 8 19 0x2262c29994b2162ce51c3b89716e978a3aaa15b51d0f0a593a55458a6e09a28a22687841a664e87f0ad1a42aa4eb3215a1345f85520421e4e87f28a07f2ea0f2998338b6c18552a4890a90f25a872016575534b495917517429ab48baaa66949fac2948998570cb27435045099b3ab08bf167275b502b52f5a45f8b4a2652c4bcb0b7a4fc4bcb593a2c20d51d6445840d64743b86a9487215d05d2b42c8ac961226a993f10a9483c83b8ae32c4a5330d5a105d0b3a5256b1a13a0ba21c4eaaa25e0ba438bf2262741d2242665484693e2ac5549d00a2661a91312f0d652c32d132b46109d0aa863674c68baa49222c214d27e51d376d452ca6b3a2ea10f2746749158513059d7f2751904d0510d4174b10d206a234268b108a1122e8692a40d49152416e19c60c5d21c235590d611a5f84e85d2c5550bd92f4dc4086113a2c44cca591f0c2899191473461ac8c843aaa2c4832b44f))))
(br 107
(k 5 7 0x12726e42c51d2308923a29a93923216978b286296d56c31491ac25253f)
(br 135
(k 8 17 0x8718625e54c6193e44c4dd3311317e2acc514f1832b24fcb38a39624bd3733a20c2aa5b92f11ebf85ba262aa122106174b711e27d691522f44e81ac8993e21c5f98a1062691d6444bc5880c6258875ac135590a351c4091127c0b48e8bd23d5b224146558870b388756d530a9ab261851c64ca3ab62f9972c20c29b88728697851947186d9841a9e2dc2ce979472b25cd271530118e22a6a798b0be32c2dc835ac9989a8628a330ca7894a4e0ca2f48713329e278aa9625fd37091205691530ad946559730634cc418519862ea5acc997f2c218ca98c321c28c644b12dc4dd2f5dc97)
(br 95
(k 7 14 0x47423a489120ab1364482c4891e4308ba2042245889f12e4285884992e28a918811661e84486527e0e43098d2ca0d45513313324c4d89a292468948a3a162da4b92f09348c1c89184292e58851c8589784f8f22696625d652d428e2249f1260664892316608517ca308526c224518ab0d22cc91a3a0c248c4d0f21125f41c4971160c20ccb3234c5)
(k 8 18 0x6f09351c4084387707707f21cb5ace49d5b0c30894bc59d47534193474b5ace2669792e059a96438b15f423cb7863d371774cc4cd6f25c5a56512713716f5a420d7f25d471371532ba4d4b392ea788ea3e19147c89a460861624a44cd4724649c9704d09992310e4884d152ce91209bb42b48b4a52b7844919594302919652968f81c49712213348c8913613e2446449b8bd2256915a6289193304ba66b485bd1f296a491964c24651cb11534a45dd650a91222f4135b522426649c970791330b4309122d2b298a2fa5e01d214214910972b42896509a02449708c8517c244890ad2325ea9a5b93f)))))
(br 98
(k 8 20 0xde19c8f97e4dc48d2709f85191a21cbf2665bc9b85fa3e85843aa624c29c2fd4923e23228a5e1492fca992e12b1474cc4cd2f2fc2fc7f12e2dc878d722c2569392f26e2dc87a6a03f89787f13c959662669fa3e1128986b146092a56a38ab1190b5a5eb884295628ea495d4fcbf04893f13f184525271565f9374d42242449709713c8991f09b304b70b5ace0c3134b5a5e4dc8989f8a7a5212e9991919126e46460d772eaa3a6a26e60888a568793e29215d5848c82d2979354cc5254b149296514a9ade4b92b22612e938475471534cd230b492e4f891a3e5b88f92729c29d5b0a9a3e5989794324a24a8fa7e0bbada5a4a31774bc29ec8a7e25e44828e56c93a5e28c974644951343cbd)
(br 140
(k 8 21 0x29c4e9472d6564b69b32a630c518b68a74cc6589b14717e6793e9f94d12747405b2a633cbaa6625e3894d04d13a23c5a4539121645254d0bf33d470cf28e29d5b04d99e3293e2b53514d14e4fc1122c53f0c33050f03294e9389296e2b4bd0a3a5e2ce4385b4cca8e10e2c89fa1647451d4925625e51c95a6a26a4fc42d6b0b596a16a528a3a6610e409354bd6733c10e9792e28c1022348912b294608b50892c41c4959132b4bf12f1c751ca704f93f11e5bcb294e47cb592b49cb3)
(br 86
(k 8 20 0x8890b25e49c879520ea5756f0ee9f81fc4dd1317e4bccf08b141152898cb2b62569ba7e25e4e92712e598b38c6a7e9485dc4dd5b33c518286449472a53f1625a45f94d08f952918a512e1470b11d411858a6e6789fa3e28e59c5f83390e23c4f0cf4ac4592712e59aaa058afa132185672cc6b8b708726e10e4989b85f89790e4c8b0a6615d3f0a908716617e4989a2c4478834ac1260d24395226c21c9d10631816cb35742a42c8598529a813c6910e13a548b11dc26654824c752d4309023422529f92b244cf030966458975b44bc22425eb49232dd61161087244518b125c24694b2210e878b32f448c6789592f2cc1125484c99e09e16f4bcae97e24c5752326e25c9396647d3f08798b15b4cc89030a3ed08b32f42f42f4598c22ba2a8312c525)
(br 146
(k 8 17 0x2dc93867a4635c23c4fc9b25612333c9b91125e44897a4e12f4fd0f0a72dc6b95203b86533d3f10e42c04d1123385f8eeb78874bc444858e20ce2242fc8727e1c51f0bf067a5e21c6523c2253707f16f4bd2708925c47c42d131494bc9594e59848c2a4b28b54bca292b0a3a5e4450f1465389b04db0629cb71625e88785ad612b225c1d4b33522c2a48a50a71360f25989a18458829d3f04c94947c939661534fccb1610b45149997a0992669fb2e44851d0f29226c204a3a3e2dc588e2978b58d082097105a966245492861474fd331944fc71046902b68a3a3e9789faba5f8878cf4ac9f)
(k 8 17 0x2aa4e8d497326a51c938a194e13e4bc24c9999e1965bb3a35ca927e23e4fc0749b91f0d723eb5b3a5fd2b09d2cc5845cc6d485843a3e10249d2f584a726a14e9588b0898b10c98b69795227c51d2b10a67812628d4727c0870cc458aa5997e1732a49596e35c4d05186608d24eb3891afa5486791f1d42ccc10331522a85f43a88129c8f0cf4ac4b8b712235c351332f41541fc1349f0b34ccbf13322c304cf15224433c33c8f8b31162384f8ce21c4b9361332a45d09f32c25cbd05f89e2f426e548ba152245130bf11c286bd8bf52c2048729c65)))))))
(br 96
(br 110
(k 1 0 0x0)
(br 94
(k 3 7 0x8529c44a5e44c5189b)
(br 89
(k 7 19 0x4bc12519c519550e625c3287f524225330c24a44984589f12e0f4b113903b8ca1395cca38730fe2684c8d21b5492ba13e448135490da0ce3891f4ac09f146b887f07a1886d234c506d0c527e9788109342d192fc2528994e0959625f8147525272fc418972243a8a913a54cb7)
(k 8 18 0x19e1621864cd2f29c5191214e1475244d91223c5580634bd331392264bc888aea8e58cc52fc17ea39332ac5752923e17e0e6315251364dc1dd1311e18a43c9994e22612e8fa921862051933c9f4fc1bcb706784da8e928892c26b822ca585929c58429d190b8a4a4f8b112321647c7108b26649c5390b23e10b1b44fae2102aa840b8244845aba23a42c4fd4705189f16e2c48b49c8fa925f84ec49c22d3f23ea497e10b24e55ca78cf28e5f93757414927c42d270e20ce49cab06312728cb709129c26c5194a5fae217143ca48ae94933c29c7326e28cb109d8cf0ae97e5b953222b2849c58916a391f1dcc5045962548c3033ca3953314c89612162248b35d2b))))
(br 84
(br 107
(k 1 0 0x0)
(br 103
(k 8 20 0x27e9794b0a4936588b325613f4cc2b621c9713e19c3986b2260f60a64cc459361fcb109712f244cb0cb2265584b96ea48919251494ac8e96624616252495913494208acaea4755522414e9790b43c49456d2f18d10e56d132aa10e10e10e3f858419d131ccb515b4bc4dccb4fc352399554d5330b096a2da5555916b44c9289a9962b64d52f43c2d461a562524fc4392e5689f8a5a5e0ad21c21d4b0d632c1b4791624b8524ad93752c2c44a52f4fc2529fa163f89f8b113b116a389f8fe39807a3f92b08b19cb307926e65858936166398448cb16e4b84384392e554ad4cc2dc0fe4ed3f2b44cc9f2728983b91d1964bc134aa9622a64fc9d93516e8984dc7b06d44c9795a12f32c554ad4cd0f34421c4b843a1e52cdd)
(k 7 16 0x92843850c97912112aa9250f6089524b349c24a4492e25e1129f92928ca712923e5b847c972b61fc9f90b34408934244c4c94e5953f11f4a425e538ca25242cd1106878524aa93f26a939250ad4cc29c24e25e4ba9244892a7e65c4754f0859232a69f89725e568928ad1625ba3e27e4a45e861d612ce5b55b23e27e92a1e24e322564274a527e8782244ea5221e9b9271264f84a4b725c27c8e8b312642c4bcb72468f9a26589f9492a652cdd)))
(br 110
(k 2 3 0x4ac43897)
(br 94
(k 5 13 0x12f5b4b123e6890b065524bf14e0812fd2515617e598b7)
(br 104
(k 8 17 0x12eb696212e1364cc51c939261ecb104d1622b89790f1ac2c51f06b10f28c3d8b304d24d0b0b28a542c4b8b712621e588fe21e4bc5b53f2c221e44d1f16742d292fc4e85b89313e07216d15c24c6d1349b9494fc0e62b53f27420c4dc3592f17e9492e1064746b84b89d52c2149f89d27c559620a58730ca4f8a51341c8b78cca9694825e948fe5689490a25210e5692e0e652c4389715a4e8558972521ccb111110224c5989714a2c4bf4cc2741cd1310a25c5888709b92e2342c4b188d10244c9f09721c25c9d20c1623b8870be27c8b04d26e44cb709709a2c4bf43ccf)
(k 7 14 0x4ac49cb30958e22cc2cd292fc1621261332c53f27c5997e15a93813e5fa6a5b8568bf16e8fa320650b10b119453a7e244568a4933216958812fc3a8b74942c22789d88b252a59390b31130498fe59824c9d0750e65990225cad05d22c2fc164b30812b44b89d1628ca7e08b09a1fc4089d2cc58a920ca19127c4b95512256a6a04d22c3a8a58ca17e5689d1622152b33c4acd7)))))))
(br 135
(br 136
(br 93
(br 151
(k 8 18 0x27e58450d9913f2b20c0a7e25c6095b1855313533256db32ca8c8ccaba49456c9b92511215b60c61ac20c5554928ee2ae2a6ada328b8a98438a722e2b53f09f09f2da55d1919e9a84f9355dc8b13f11722429467829cad4fd6105c9064d49f8ad0ad475552a43144d427e214519355a4c50a92b5550ad5b4565251825e8dd05f8be06e4b93313f16127e42c2a64b906b493321c2245a5b350c54ca18961571772f4ac91d2da4396118362d5b13328667842c2d655d696445c96d55445ccf10b5841e44ea320bdb52b284b90b19eb89170bd54d3730cd1)
(k 8 19 0xb92565749282564f9722b40da20cad13f2665c9252a4871ba0b719e20c2148711a5486796a16a4b84384389a4f8b295a27e949a21a225c3453f1122946e84795a3044106890e2b4989511252322149889f051c7934495aaa2665391232c6e97a15211e2b45c9331ba438a508725c1125494e2e8678b881190e4acd10dd087345531555d46b09993929e5452b1372ee53ca885c8a711e2b4aaa7e15a5e8dd56412eb497729e4ac52a6a2c24644188f26257453844972375751830b756c9f84cc9f13a5d44c4bb93563c9fa8e1124c49f92b30c2245d53f42cd128c1a25582453f048a7ebb853d3f25c5389f90e2b2958448d118a9a93e12e8597e11214c609bb0b5a9e2b629e17225c4788c912ad8a521c60b062fc366ba8e625256c2b64bb060a51ccbf5dca309730d17))
(k 8 20 0x29c62862a2e24a4cd2b25218a8597e1b40b920d2f09784297e9f93e1331025fa566788589299e2b2b693111e548bd1ba21608727c2f5292560e68b81fca53444a4c32fc4a49d08b17a2a46896e2ac2a48c8dd09fa661331612a46ea7e1723691d59c4190e1acba85489d4bc17209a5089495a1e49f03690e549751ba9a84f83d88b21c1790b2fc21413a4dc9f4bc3596305490eac8ac88b1e421c9715912e2744585d0d60f25b8f60be2e4bf03287b2ae4384b97e3984592f2acd10833261ecb18c345ccf05397e3746889d0a74a45b9465a8cb))
(br 96
(k 7 19 0x4ac5f8858da458c311904bd33256186a391f23a8c8b719e408a927cb8818a224a7018d531768c8a32d25f8b170420cb88b14c44c5ad0d6a6220c6d0a309f0bf0d2518c3474b908311e4bc589520cf2a5291ba1020be678c349517004f1c4c34644c513162374a724a2dcbd)
(br 142
(br 93
(br 166
(k 3 4 0x978aa96946553)
(br 104
(k 8 16 0x32248aaa53ca2894aa250416b45d295845f89903710e5c8a18a925e2dc28e4cb2216e4dd290cc9522c25c8a0a528989783090e50ccc8a18e630d551b31862ee9785492944d6d33c50c28c45ca3b3210eaeb060a3b32368b55d42fdb94c41b95455b0c8962574b698d04894637a5226421d990519734a44c9812e2183645411551474a48314f4cd7714f048a522e49aaee2b6938c3584087664b913a2fd3125c5b417eb699e15d2e2368b8aea3065c454881275310cf4bc58433d3144d3903caaa2ea4bc89aae514b394f1572aa2d6a28b6a72146988aaae23062f4b6aa6ad85b5474d519)
(k 8 17 0xaa8a9865861a8e2f4ab91326e504a8a6ab48438b114610e252ae96d314465350c511923e32c6642e5693149ba6a56c9f25c23e4c85b0cb4649b99e1611722c42b433d61225352a442c589754c428c29c631533143145c94714634293851b26c19770a716e0ad56ca30872e428c979354642991228e28c21ca086f56c730b90548a721cad17e34639a6208f60c18b224a729e2e4629930b154c28c8f0bd25c870e60b0a6ac19535dc8307333c14625c4a52f5a4628cf30d17)))
(k 7 17 0x22e8591f02f4974649889915a14e5c93956c45d9308ba322645caee1461429885892e6897e4d45588b91911717e4584194210e09120c5096e1425f84e8508ca5884e9132acd10771062fc1dcad1724c475ca127c2a49333c4654d))
(br 93
(br 139
(k 7 20 0x2dc262a7ab654c5f92f05ac92a8e59cba835aa7b064a4a39671b368d4525ead90b25651811e4388120c4e52f17e64c298b392f3462aec192b28d690a28c64bc4b05142b49d1026942caa296955cb8b06ad9390ab9315ac9294f2ca55547256938528514d69752723697e2c49793515b28e988831cc54c28c16d10aa9b426552f162ad94f32e14f56d8d0a3162d18528a34a468c58a8e9f84aca31294bcc30409862c4cf)
(k 8 23 0x32c204b90a712f2e4b510a2e24e82c8711292e46648729e44c44d250ca032a5ed798a12e658da28aa6854ca1967030879534528b151c9491f08729a679721721864b8e22dad091313a29e6584cd1329c65c5f868d9101e58d5b4b951c898a394e17224c998bf47c51ccb4fc10e368bf13a27e89844c8529cc54d44bca79130b5a9a9a85ad674fc20ca30b727e6584fd4723c0ea10e4289793a9f94e09354c8992f26a569312f415ab392f42c3664584f9692669a82e49f33d2b0a30e625e5f84cd2f2525aca986191305191e3152f17e43851d2f23e55c948ee2f89992f15916215954d2912f51d8b2e22ce938a3a9e10e54c14c4b071172618298a32d45ad4f4fc2f456cc515a2c41b5290979024ead24b8a184388f17d0b03b88b132d98b712e2264e89788d13a51456d4312e26a515471452b2ab8a9a2625e9485696e4381349d30ccf1874c4d1))
(k 8 17 0x8b94211611e28c2765195328e8b83d9161464ba1629a4c4a393e27e4ac4cc1ed293449290b22e5885ba3e30c27c949265f8ab08316e10e272a689d27c12e2751710e564b389320450c5cd1722c47c8b91317220c45cbf142a98898d68138c321c1cd45604dd89d29a13e4b9934d4053a7245b061325f967266564c9a5608a0a114a9a92911a438bf08722c2c42348725c0f24f8589131dc9d09d08b13a3b8b712e1a4ab03395620d0b344cf0bf0bf14e20c7b2de0b23692710b16245c518a726a2ca2492e12e4e8858ca13e688ab0972dcbd)))))
(br 146
(k 5 13 0x9584d22c4991f0972323b9230bb0b145ca09511324645448cb5a524c11022cc5e8a9)
(br 96
(k 8 19 0x35a8c8a0a5612b26eb6aba0628890372e4cf166959670b95744b8bf09f4bd110b935c2fc33a2a5313122e4892721640d712e2fd3d2ec67a22194628b48e215294a2e04d24e4bca685b88b96627c2cc8110a628598e209a498314939665b4b11174acbf2622e43142248b97e12e24e27c6292f2fcb69661129880a3135172fcb915208b8972249b2dcbb05da3e1474a4ab97e22c19497a4e8c82241a897858a2e2696d0ee0e65f85f8b94ac27cc5474cf52447c45c2928ca5e49c2cc5ba3e1128e9765e8dd)
(br 136
(k 8 19 0xd15c49aa6e48cb72fe53c4595d05493d2da2b4918a518a26a8c8dd2dd2f1660439729588c88926e97895aba152569311ba0d619317c458b71e426e3ca56688a29571022a42255d11929e99a7a1374f4a7a266782449f0891a2678a3a5625e5997e2da28e56cb489d3449e8dd1664c495aa613d1714dc97844ad2689ae13d1770d148d4f15b5c42451326a1368c8dd2dc988aca6e4acbd012e34ada2da2cca90ad4e4948688e20a2a5e734c6ada28cb9112368344b3186c5825d6d5d45bd310a29121645755b0bd4dc6347126255c5a8c5a72272688a94f42724a46b8bf2b40ccd10ad27256cab9513129e87915c05b90e369235b422c5ba7a29421c4f52f2246b81464bada5c93120c17a4a53d1352e4c898a37517)
(br 142
(br 152
(k 5 9 0x1751770b153c28c60cb156c6797545c2b62ea67a2eab85a4cf2d645c51a6e26e44d33)
(br 164
(k 8 20 0x4e44c94d2460ca2c4097a8e56c65126c68cb2a21694ac0d24da2e29e65962368ce92b2444e8075172566282dcc50b755ca297a0cb54432d4725256ca92241930cf09327c4d17a2a46d0a30d4629122745a966116314d70c788b99e19ea3859a6e0cf26c45d4f4bc5a5272e610226a1466596b27ca69232fc6d0cf17e1911b459a8e958a68678a997e28d1721454433d292a46b97219e16a22e55ccf2c422e67a5e3064bcc097d2c645d470cf4dc5452712f31a2042a46b13e1025a8912dc33d1312f03692e8b92326e518449ae0ab0c696d2aeda94b264a2929044b1a588b51b449c8b92218d48c51ccf25e328c52fcd1)
(k 8 21 0x488b38cf2b48b93531a5f4ae82524b8cf2b459ca79172444e87901724d8daa298d2246e44d14526449ca7b6a17295aa2286c085cae2166031e97a9e4d4b928e31aa093914f18626d6917e4b8272689664f92b45c4a45696e0b9545231174dc6b8ae822d5d45c2641849d1226043c8c6a824dc45d393442a25a8b927c244a8a562a24bc635415c435c5a4ad1724bcb893716945cab95212f166ad8618a5a8ea0a6a67ada1122744bc9a8b30b345c918d75b4c5)))
(k 8 21 0x29212f524918cf0ca5b456a2e2e451ca99172d24dc33d410ad96d51c59cb7a6e67559020ca31344685d0aa1221235b5511b410495a8e09b1b4c50912d54903c96a16e488b49631a49ba7a68816a688c51961d4970752ce5e85e8b592e1860bd44d4d0ea9784ba9e12f5352909792ea396e2b29585e83c8cc92b17a4fa3e22c8916326a1a22d52f256c9828c9712f12f1b4d11124acbf071d6d30623ea692b32655d35294186d585193564430cd12522fc52ad20de15b14d2ae5fa8e2e654cada5e64d1f15324cb30a3a9216a29251c6d1942744f32e25e6889714d2dc332b6aae28e344458b763c136a9957186b892b1450330c625e5992b21c4b8b70b355c51c22d6d0fe25c3b9490b747c5b45b8f20da5c93613e619134d4cf0b594712e949711862cc4f89797a4ad274646e931)))))))))
(br 101
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 111
(br 110
(br 133
(k 7 14 0xb38a94c413a64a2253831d710c30509624584091288840932155444b909e9722c53111125412a2621e94528c4c4830b922cb09520a709520d670c71920d68885498a1522753108b2e4a30359462e4c34252b0b108b18e08931cc912b19c12a638ea11641a2216a54a260954ad35)
(br 137
(k 7 18 0xbc9721022c519192162549590c9504638648958459665882cc2c56f45c4acb716f31c1862c56f6ac4445c91960c3245c97714630c1625996e192638d616e4bca089d1fd7108c8b72562bcb125418e2c49b0b12cca911912a444891112b2172598c91172a463863a3262a7a088a964ed3d24c4ec9584f8b09928b9351612e25c8b8ab226e4ad314cc2242644d49e95311145cb14e4b18619721392625c90643ccf)
(k 8 21 0x13f464a49231193154321e4d48b9864dc3141620772e2254b1545190a74f4a494108cace0aaae2afa7a2a493a62598625312a29182c53915213ab2a2e095315470518b310e254c54252b17522e9982c49e8a70fe33c9797259cb485c8b14e454499a9e5642e49e9672d25653b21209d4ac4f4b912633cc305ca5654c628cf2f22669d8c34c42c519099a564d42e4c52764f467a6e12b2e49a81886d3254b44416527a889332cca484d84a9661372c441a328b89fa9e27ea19231330b5aa69b93129e50d0f2124d4d3)))
(br 107
(br 136
(k 5 15 0x169010a5d9462545393f21268ab628454c8ba7a1e41429e9928990f)
(k 8 23 0x2924c456c989324f42ac539130af2643c91718e18e389711924f4a8a1611f524a114d0b1943534c787715b2b2a9a9209554cbc8372be9812b2a9a3e106b395f21e2a651d27042547185710990bc97629c8910915687a8698856d6309b2ed171275a42c65cca99792e29885122e5243da7a13e2bc292b592f09316e0c55247b56cb288ea822d29e94627a63c16d2f13e5aca71490ada92424c522c15b2dc4f98a15315e1ac9347d3105f09894e368bf0c527a264af1422a622c29d5b1ec29c5b9122d50b028d496643158114913216ec0ab618442c1ed5b1275656905391284851841a162bc28c5b92a265312ed1312e68859447cac8a716e27c8905d8935253d09f424d112a1c43528f9420ea27a8f8a713d2dd310892749c9664a404e90b4249944c8f94f2c25449e92913f0f6509860b293d3445a4bb21689857c6290b27a4bca38c926e68ace49c345172724a53b))
(br 137
(br 104
(br 152
(br 133
(k 8 23 0x534173285532c2534aca7258ca58a985a8584b79792da142b4b0e0812855b4e4a495916cb18a9a3a23a2e54b4fc1392c4af16a09c94650896136338de2e210ea9867ab241820c9596ab3820ca309585390621c9385128cb50af22c67abe0af91220cbcace24c4e89b17952449d532ec67414ea59764f45f53911d4fc1657147c47410eac8aca3a9f84753f2a6b182f55349c52449c872ec1741241b499142275395c413a438b720c49c4e55329a5bd2b02e8b20da8e8419120d23385a89389d13229c892ed5f2fc5849591d1762562ecbf13d20d23)
(k 8 21 0x58424c2be5a99ea588b13613347445aee14216a33d1d2c42e2474879592ae4aca4a6626e5bad61672926785a96e2fcbb06791d088a66b59065dc508bf3144ccb3a9a21e1525a949142a0828c5dabe1062eccf56c2e24e51154c2225c4a59494cc5c4cd94927e27ead85aa9667888ad616ea682c8cf12b2d65644ca3aa08274296af84dd335ac834648786f15f284a6888a824faf223a23a2253317654cb892b02c55f2ed5b09f31487a76054c830de172af8af17e5d89324ead820c535570965dc638afa1ead927315230cf13f54cb58bb24e4ac1cc48c21c57963232508bf16a2ec2e5534455f0af9429d8959235041cd0f4f416a14b2fc930beaa62544c8538a959cb89762b29185b9368e88ea1e2851f))
(br 185
(br 77
(k 7 15 0xa994922222eb28a983788306f4ac1192c45918a3da2e13d284a98c55c453d3b56c2246291933a369671350b2474604ac94514559428d333144bc4e45918a8585946d16ab3834961232504a2942a6825e45d4d14d5c49aa728f83d88b94213b4cc52c9d96e16ead8a28de6284c8b12ee4bd3d13b2743143153b24c1ec9d94e13b4cd670a5a728fa7e0b216e24e13c3b97627c5c91a31426462a3a11716e27227a3204f4649e93e5b4a08f247ccf)
(br 93
(k 7 13 0x858ad8c548c48d1f1260262d417ead90b2d248cc50a313e3585250b2cab3891a3e39857c9e85e98a918314bf1924cd4d12f62c8f88face2b68c95e12604c9094d45a91959c59c590b547c731192bccf0a48abaf2a692f13e4f427c4691921e13559d3724e678a6a3e276ad84e4bb9595e48899d2a627a47c6b48cb9)
(k 8 15 0xa691d4ac48caf18eab9770a9a469392f16959c2fc5382a69198a10249d0b0a74ecaf04113d514a107319e1ec4d45f11d5c44f8831ac0d6578d20af4d4a591d27e8f9260af0fc4e45f846a56139276629928589c99e59c54d1f21e848272534a48bf1129592f5e4b90cf0834ac468358a932433d0f1260d6588959172660f60f69991728422e508b627e28295a7614eb382d8958f62ce48d3b09da46b591d3142be9191d12345c4f49f1ac11a43d3b11756ccf1cc56426695ab64e44ad3f2d2106b283da7a05b8a73149393956c4f96f48c27c9d862ab66795e07b32416b43c734e4c594b47c48c2c46b2ce56c1a82c8da1fca689c90f47c1ac892e4a3)))
(br 64
(br 133
(k 7 16 0x9f8b683d96914917cac8b913b5853f324524b511d034ab60d2b48495243156513f292315592244742685c8ca5644a8c55345245a99e0b959cb68c544420c64820a722921714e4b2a7eb6942057a7e1465c96d2562865d9534e52308d14959ca1846a3e67433a6491f4fc59ccf1435b45849f92b48d09)
(br 143
(k 6 11 0x26a29a4485d9664fc678734c904ea729aac215e0c926d39212292234224c9246166195092ed17046a923259d064a928e85d88b935135154ca91d4e4acb2214f4d50f)
(br 153
(k 7 13 0x16103dada6482964ea2e16667841a5e3149ba9210f5851d0891675651115b13f1768b824d3f4ec1ed7705083c94612c2d4610932bd6d12b36a43c5d86a22e328c52cc09b27cb313b4745d90f4bc2ec2cc790bb20c8794333d19)
(k 8 15 0x2da2b28c9172222d24e5230b18c94bc595170c50f61721ecc901ad493248908d2765985185c8f624c4396a5d844a1e1112723985f057ada45cc504e8aa24c4aac20931cc8ba122da348b2972918324418871125d8444849352865da4621e9789329c16e45c9b2855b1691174e41128b9231661926288b94212b28511212ad86291723a8c96209f23420d5b0b4862aca9ca3216d4e4b515b11a2da2cc1a99d0ca314795c4136598a488b8b318a10e498b913641ab6b189196718a0e69aa1e33a28c45c5c906106b385b91a2ce8784645c9661668782ccbd17250c8d05c9665aaca5d8b1849a721172222ce41a721494bca593b2225da3250c15b4e4b348c13e4653b23427c9198a18a286b39531394d50f5bccf))))
(br 53
(br 207
(k 8 18 0xa14acb894924e59c538c711217229e2245c90603b992af8da2763d8adb0e2b6a588ea1e27a3788b92b48c45c67863a1e2f88f864a162165c8cf18e8481bc6796e48c4ac9193b45c5395e518628b199e0e69c91d12321e3153b11611a2654b1934ac2726790f0832e462ab60a115e9989996a3141348d29c09a5b47914258820d2f22e1cc8792b12b48d3d10f0e68f9660de20c1a52324c5bc1bc33c9f52c6386725607933c63b0e21652c379921cc9b)
(br 218
(br 139
(k 8 17 0x4cc8584497225620c6911f1ec3251d1392bc256a58670b51122854d30e16c9b08908926c9ead227627a4d91d26624662851a162f8418c90a32bc6d04c8b756c8f93b19229a3693327a26603a2dc8486f276ad91246409d62c8fab65a8468b50d235227659d5b2e4578f618b282ad8a4af21b491ad25d84f84cc9e93a4188913b109274ad91a2844751f162152629661662724d8650de2c64184a8ad9232921ec4e53b23448d6f0832d49e89ca3e5d846a32474cf)
(k 8 23 0xbb19e53c3da8247c99866d09534a596109799e25ea69694e41764489c99e4743148b0c527ca09335243248ea761461126491d266888a48ad85da9223a49a5e2b64cc629675342ce97a821725b88ea761cc475112cc2928e9392762728896968c04d04c89a5c99e09a8f8c92341c8678c227410e679062c42345f26619e2ec418b0a764744f8f62725089da1e9a81a12ec8956c8f8b31334745248899ecc8524418f62924491d346212a68649496649aa16282212ad8a121647d2327a17948c52c2dd4110e52431488a76ad8ad8a0a469e8599413069994d0b3266274b593b4d48e85e52313628c2252742d2b))
(k 8 22 0x117216324464c50830b92dc232ad8b72ec11728cb95dc2be9a90e22e4d857a8222e59d1113327a9d91d13e11756c4748f946192af88342c1dc931ec42c4ecb5963145276b39770a0ab6ab94f1ec9ead243c45c4ac53c831ec1bc498661762390f17c4cc8f93d02dcb390e4251716b4bc4588b86f26c9d90f56c4985253909b28c26d2b23a8591223e1323148f97618c4f89ca7a29cd185196522e23428c83062a2e43ca7ab655d2b21622c49a4607328c2ecb2a6a08d59491a2e0a59468b8bc94f59c83123314176a594f18a4bc3ba921469e89ea860992ec87a3e13e474b892616a8582354b1412ec9b33c1360e64fa7a19e41858a1209a5789583992f464c513d43c8e845c8d1232d48485f1361363787b2ec66c45c20d1157c45c5f21e4bc4994b4cc25e4da3e13210f134cf1591324459d0cf22445c9595912f5c53d1114cc2564691d21e5c44c9650ca22c4f48329c0de5d90f47c464b12e4b3)))
(br 42
(br 218
(br 89
(k 6 16 0x13d0628cf45c9a8c0a66bc89a8f2132578c0a92a08ad83c89f2bc4d4cf13522e39a722728e89c8b699d1cca4ac222e43c418b52c26e4b90cf2922fa0de4e8c50ba2c517139475190bd13a2764d4b10b12e509)
(k 8 20 0x990b25f84499227e5086392b1322163d9350b10c51ec8593d45c29d3b0215113145049a93308945ca10a1144314990a14ec42c8e89f2764cd674fc2b69ca3e4d8538889423152302c9066782d4cf21e23a858c904c99e08333c8893a2c42642d4cf22456d2315b62c5e488a162c827c8323a17e9c848d41212648a0b3a2824259107317e1a413b12d5b33a6485e4c92151112343c256b2a3214156d493149e817c5ba72272878c92928f8cc85048722e2824f4830a243d3929246426442c570de21cc9284a3034af20871324488492b31416e4ec48ca74ac3b8f613ac58b6aa6112a49350324891656702764488d2a6525815048c961272172918da26a31428d1708c314584a49121aab630e2393d09910926a91a3e21228235e9c92316426d1f1392d48891933cbb))
(k 7 20 0x2f9462fc3b87f14e14148c5395e4244ec28d232e413928d2320c42c9b08d1092724192316a0e68799e22e48c4ac2d4cf2469c891a122b60c519e51a462e5112924483789f01bd772921743393664d171392dc4190f2562329d826d814d464d1d08b48c2763f99329223a1e826d17276a292312b26aad88b86f46473037a3229c4e4cf2925c85c8c5424b3))
(k 7 15 0xc90cf314b291f28c4ac19c48cc51ecad8b114e2764989e92323a458cf14d11648c67a165786490f1122344b045863a562468bada1269d91f09ea5648c8c891a22a280b488ada8585988799e47d1d08916229a2649d87b3148c91f11d33c691cc0f6192475672868592319e12b29c5896614617e85a3e5c82e48912b2cc42d5b25e5dc52ccf15b119172678891695b4285110c52cc1322c8a68ce20c414e4224979173249b))))))
(br 98
(br 136
(br 139
(k 7 15 0x40854a7a112508bf16517e324bb15534c2ca508ab94b2aa698c9112bb8aa82954b0ae9ea7e0a593e2ed774cc139594b10d62ee9989d1911332465c90920c2c4bf2cc0f617da914a173645231553020c8912418750d25492b1628c8554b95e45f84d8b11528485288917948cc956c27a52cb10d32e4515192b62a4cf)
(k 8 21 0x4c42b6224a115531ca793d1590b131cbf2ca17e17ead966a99191a632429c3a89f09b0a925e34c8489b56c54d4b216418ad828ca91a62bc308ea0ea5e8a28a72722f46390618e2089c8aa272348419722624ec9f081112529421661628c8a947419e9ea4629e2668c8164a914a4e4348b94f453d791126483a8438bd2248e971192284bf4fc30c56c9997a33208b18ca91232f55f053a463a8a590e186b885c8a51521363d82c8a515e27c6389b22c27253c7b26e29e9f9461362dc5191213b12523284246458c70bd28c9d962232166254b109548c554b8a1230cbf10b0a095527a45a76172af8294b95c4598224872f49b9a60529164fd992325540f6ad84da7eb8856c5788727e538a52a40a748c7b2e220c2a49da1621c5b8b493e224593252b))
(br 132
(k 7 18 0x42c9793f1172fc12b2aa565191e43395327624c19d0b24608b2468592f22e24c5299227c6849789343c0bd48ca194f2d233d6523e57c5553b2b256c5c50b25e699620d4a461c4448c90b111236869b8224645ca9117254a4adaa08638be90f15262467a462468f9191a64ed31)
(br 140
(k 7 20 0x264638325592c44e419ec08419724086054b26e55ca493d2ee4e44e4cf6446493f45c5bd4d0d310f2c53b1a14ac4fcd09592d259cc89494740a9162348999724085cb021a61622a43c8851651623490227e64a2e2920c92051705a1a45112b06927e22e5c9025646105984ac812762fd3f4cd1d5c42fa4480fc2e5771ec6c489089605172842e29f93b3025e4ac89d95f33d31)
(k 8 23 0x2dc5396f31242d2b2b24ecb896727e1a68ea6215b4ad0f0f26048b82c92b1022560ea34d23276093a5621c5b9772be458851261166389f9a6859674c41bc535312ce4bd0f13d45c3c9620ea2462552b21e27c1792f57327a26cb397117112a4f45e4a519148d172d20f65c45c4a689b4c44f858a2e4ed2b2e49794225e27a5085285b8a509b4c4a142d4917130243c52829c63a46988508f2272a49592a429a9591d504504504528215410b71a6409126f491a2e27a524b8ad213b0da1ec22ea094ad39bd13d48cc0895aca54828abca9a2569f8b12aa12345c9f92f4f41b44cd2f5c44f56f1495a44bd6527c5244bc91952ac8ab90b2e229e4ac4fd6d2a442cbb95529a48d170529529e85092b5244f49f4e4c9))))
(br 95
(br 133
(k 7 19 0x13918e224590ea13d4ac0ea224871a634e4e425425837932136be8bb14a9384597a12a5ba569884c48e90e1d44c52b2e217121cbb31cb11554d48b8285110894c40da585392460b2474bd14a9a84e48894e2fa444534529110b14c45a8b29384453f2625ba562c203f0aa2c9628b9592e413257d2b22e1b4ac992181284224c693d2725841fc5e9425ca921394ac9795f09517a4c444a7e1620bb5c4b945c1a15f4ac912a48af91732509)
(k 8 18 0x8b9092721b4aa94911126a31c951660aa44854c7b21224c5ca6222e525191230c754c2cc91a560c7444958b92324a8464b10aa87e2ec9504a9765c9411920c9444665192751708b9764fc988b70a12324c49d282b884ea921421922aa8bae62cd2f4f409548cbb17a24c5b94e05c91e5545993d2ec50aca117464c30589310992ed191370b31868ba56142a49410598a357c56c5da2e262b882cd2b22e9fa221729a8c94cc324294588c70c72851704e4b12e4618a12b24fca99490e231c9508b85c82c9423d9494e4bd0952cc0932462e45e962a99494c51f))
(br 92
(br 136
(k 8 18 0x4a8a72562565497106310e4ac9d89f12b2c4448954f45e8324b114a9a84aaa609a4f4a28952725551702ca7a29c7f13d1555dc2c49f8c32cc58d230b156d6508b9772e2be8330aaa2e2c62bec992f12f4ecb34f45dc1929d9534ac6192f04688116a5993b1862c24797d08b554bca2e03daaa958a525e54c9890e13d45d7156c0de1ecb886d2c2ad89514a9a97609f09a5e53509b214528699621664493d13d5c420c9504d0a72249e9712a4464b8859ac25e44645aaaa29620c478bb26c2965d9a627aa2a2e16634cbd33c12a08321cc195f1712629dab62aec9a565dc918cf25e11e08d12b21c8b0894ec2d51d29c5889519e324618b2a6a9f83c84ac830e422c892f50b)
(br 132
(k 8 17 0x8588c8c215b2aa8b8bd14e4bcce86d5175249a819e6c555595711b122e224da9490c96350b20448c48c448bb47c9d8c918d05da2eb288babe2b6a988b89188947d4d1774ec810831672de01c4181d16e43c8133c2fa8f97127627c7114e0a210614e18b20d2b1a6b289509a1642fab29760328f64684d19ec69022ae34c9f97117645c3c8c22464fc5299285ac20da08b4ac325175544f8bd11f25413e64b3a2e23c8bc8bd6444d50f0cf464b10bd12b48d31)
(br 140
(k 7 16 0xb133c2c51d1672765acbe82cd610b16545b96b0955f4b8811a5d90220c2ec6116e5ac64b1aad8ca9711c450a2e0c94fc5e8554b09492ec9f8a12e25dc2ec6489f2c517014eb8a7eaa9592ee5844fd2b36a2ee44a3a27e98a6617d1550652aa5d89dad6408408e22dc5085b9628b8bd59416b0bb13e2dcb35c4548c945c5393b2b2176a488919e4c53d)
(k 8 21 0x8b88bb1a4f4bc971010b48d8b2ee33c9f9550c92bd6509191759447d1d12a5548913509aa3e91847c8333c47d1d18d5bc216be91226aad8ad8aaa3e4fc2f4cf594615842a44a8858b289b2de5cd17067a2eb08a716747c810309652053505a9b5225490b592a1a4ad8c95e4b8b020538c2134648f64fc25495a4619107f14e2cd791369a81854d0b748c9fa2e166a4a3e5084a829c918fe4fc959530a5246859429e82692f12f17945c17436aaa8f81dc5d8b715e4acd31424a82c8269a60bb164951173250b0579172545e90f0f226a54c9f8a713e2f457ac267822c5ac5b8a545c2952f28405955caaa2e224d321e48d3d2c53916127a38854c2aa699531922f4b10bd161302595352e24093d4e412a2c2aa9911924097927a6253f0e2ac899828426a920a12a53f42c2dcb311d4ec4f823a69827a538e62255f15f2d42fa50a4e85a5643c5dc14e9e90b4acab91f19e2a65e92748d31))))
(k 8 21 0x21e2849ca5659ca989b095942564139262588a711250a7a2ed11013650a7a2d4538bb13116a5285d95e889520989a65899e11d43c4d893264a48a4858a2e0a71365082a839ae257cb127624c989590a11361e4448a94453d0a90a92ecaf0b89426182c45da2e5149895909e9a62851111130ca6af20930991548128a32a624afa7a4c4ac94d0bb4ed6f0a902c4bb15e8b8c356c50aca4744ac1628896e25e4d82856513e5c48885b839a8a2da698552c456cbb45c4fc5d84daaa43d3b04284c97a399114744c45d91114e24caf0af2a424c2548b9522aa43ca11174443f98699845c4fc2c9a6588c315e0b11815c51727e4c826cb147426d310b11a61945a85891231c61a2229aa499e8c8132132594cf205191622920bd584a48a5162504cf22225489095a4698a1202254d5244c92f2e248c2dd3116243d0927a2851f)))))
(br 104
(br 133
(br 143
(br 132
(k 7 19 0x2fc5c85f0bf56c9894650ca982565385f28ca98b21cc164930a188d0a21cc9b0f4152498ce28e54c9ca1e13f28ca19170c6648cf13f2a6554a68cf48c1cc678890aa20421d3114743ca18a9a46324bb0b119215e3252319e4c40743985789217c21cb116e1532c49519c44854d4d1534c49197615351c2254343cab)
(k 8 16 0x21e27a9c8a8a4633c2053f13f19ea4856549060d49564b2995172448af02e4c92b2518ab12654d3f10f0ce54c524bb33d2704d14d15633d511230ab644205832ea5789314921c51cb98cf0b948cbb03d9470daa68552e2584b98cf1024d8c88498a3ac654d490b3a9a63c9a95326c9fab21912c4a88bf0bea7ea58aba4656448d614e51d03992a01cc672acb10ba0ce4a9362a64384d8930872acbb05248717c4c8730d62d42c89b28c2ac214408b18871271cc539565d9720a32e40d24c84d90a3d89d16a17227e0d2a48ab0b25197312656c8913909b12656c8915614c3d90e27218caf2fc2fc958a38b714e5ca460e60578be56ca48954ac2bcbf2965189314b10e33843956508b392b0a886f2561dca32e45c4ab43d31))
(br 149
(br 132
(k 7 15 0xa393b147554a311e14ca98730a70e65882fd653141769d9533260492fd471621624e50f15b28e55949286448a4860d6908150c5891228e9ab4214759cc19430c18b10a2649029f864d4710f4ec5d4bf19550c57cb19612aa56cbe85ea7e4ed672a6988a195f07331c2acafa8e55d23)
(br 152
(k 8 18 0x21c2d42b64445194d26c588ab22491a8e136638a8a1e49c10ec38bb14e31c16243a8e1522d42d45191220c9b0511569385a8a39111955aca695f24e184892fc2b65ca1eba8224ab29a52426d47044442912a393915143c28d272465fb5a13a2d2ba82057524e5a845a4627248c5b9276b4af09c8af943222b68c7943222ba95366432ab6b72544b08caaf22a2d682a64d9792aacab425a42f22e8879274e41445c96a1692e44c8e615210a5c939139264af5c53d0ab09949c20c2145a94e10e51c939762dc112558b19272fc4c9165c858d5b2d650c29a5f97351c58cab16949c12c379324d81acb50be15b2d49b11610e8789904d972558832a567)
(k 7 15 0xd618a4d967069058aa25f4b910e27288912306444b1a7e1560b62ac7b2bc1ac59c81043a2236a9f9551112e4a39461624457313918c28e88aa62daa4a4e17254449d3953412c544b3a8e5c454561032ace2a4ba96e1b4408205834fc88a3a17255d23)))
(k 8 21 0x9c8b38834440834448792759c4fc2ea8e90f59ca492719e2bcb512728420c11157c9f946b38b395618c9382d6a3ace87b462c6284931591320a310e5a8ab2e44449b1429982ce8796ac994e0ad956087224b51421425794e4783daa648c31c0832ad6729248c5094e2b2a990f5cc09951cab1060b914e2ea424224b919e41ace2ce58a1e15610ea3a9216aa98524b52ce9f8a127a48d430a48832a61ecada72106d3828c2eb4e13a1b53926c08343da727e2e69c943292848b51950931762965649b2e606326d6747419ca996749c5250921e4489c89513f1064449390f22422243c939121123693f132558a99430bb174d3831912588878550892642643d11d21e3694627e49c21d0f1324285189b2d4b909ca864cc50c2fa8e44428c4e4bb49c3d8b52bc2e417c470ce31c2ed2748cbf)))
(br 143
(br 145
(k 7 18 0x1922a61924f51712b53c45cbb27e5c9311261562cc5d8c8aa62ae2f2a88255515645e5550b35845458f1432c2565532e42ec5fd594c460c17ea89722dea5a568e81929fa9614e07a2f9551792c229a564b08be5551d35212a474b714714ec789f9922b2879561ac6455b0a30a19453225185197e5e99512a08928c578aa962254ab02597a2ac62c4491d2e54b4ac11ac89310ab4ac629762961640964489d2fc4a8671922c452cbb45d09)
(k 8 20 0x4ac16e598bb8224bd058aee558b52ccb90b72a6438398bf84b97216aa38952dc9f9830b18b3a9a5d42c4b33061629f8a3aa6398988ab9531665c9490fc06b12ea688726ab5b2204b4c49f947166538648bb12a2cc2eca70f25b956958598ab24c21c3c99e8e80972e55112a5351d4bc3241662aa9794d17e2555126e8e8a982c4b915e51c4496551410917259a924d4a393d10907325c2ccaf515931532661725985188eaa25d85c9d528ab0835855a3a5ccaa96158ca4a9a95812a2ad2b4742ca64cb34249fa964e51713325e10f2cc5352b28e49c849564d543))
(br 145
(k 7 19 0x11728c538b112e2cc5794b11729621e3069c976ad85da8e4f4176588aa8bb0bb4ec5f8c527a8b8554b153ca5aa20c528c6553d0bf2ed4115b28e0b914e176579572bead9474eca7a220a28aa93b2e51721258845cb914b424a197627a5395632a176ad95113a315314ac9391d)
(k 8 20 0x9384ac05daaa95a224dca19532a2ad94726a33d3b04bd672cc6785893b5dc9595326a9997203dab69d89718a33d090a30b916a598aa85797617759cada761372bd1d0b32ad3310e23a19e19e11a59a765d9361665f8224b123a08f2b64f450962a988495b28cb184b8da0d656c7b10615e9981cc4d8359725892711aa68a888108490616251828ca28d64ec7b05954c2041cc6b23d5b0306589535a48915ea382aa93ab6d0820c8491d225930b10b924ead91d15e3684da6611e07b112b18d651c54533534bb09b10e1b42247b31417202b25c55879136a88a0a3a5890905148491a4d8358a889f52c5188896a5c85c9622125f976099274264a317e5785954d21215e4255b314b34ad1714329e1332acb88cf28e0b32ac5fa3a0b1a5651d114ecb924e42531))))
(br 143
(br 95
(br 88
(k 7 16 0xa50528731762462947b1361234c4ab22e95959085a6234d3912316745c4993f1564bc0f4959231568e90f4249504990e1265d89494a23a3989e8ab48cc709524634c8b9294d40672e4989530b9224ab26610b24c628da0b91122547b0e64ac849a61721728e9190d34243988725cbd0aa884a629195310945c9793511d4a4b3)
(k 8 18 0x5932411723a25236a32294628c92649188bac23881554cd1729e0f695a324d4858a524610b3244d8b34a49394224e1422548c8c221e38891a3a544890089166bea4612a48c5ea8e2fa38a562d69f825cc55c4a6a1210e30d1d142524a9a620bb0bd474225234ac9f85da925c434c5d9170a792e0d342c3fa6230c1fc879462165397a22e24e858c94d428c4a91713c6102f5234ac9493f2924d48b8b223a2462d627e9197a4a48c92f1849a94922e31810a9886127e464ab132246538d31c45e4948988698e2858419120bb4c49509545c6d0bd26222420d1715e0c245d23020c308fe8591d2566181fcbd14e4d48b9a60c245cbb1dc01a6988969590f252859192f48b8c9284b9))
(br 98
(br 133
(k 8 22 0x4b8aaae24f4988a100d3265671365ca621c4d08a69832a49e839ae20e65084c4952c42e458d8329a4253900c25c92a48c439394c4814ac2842cab8899424c90d31091325ca9223a0e2619494a42562a628e2c52b152988589126a415298889644b28449235850914216b24651c6111d0518e62243d848ca320d2b12330d312e40b91954b10960c97a722c22da58a5216125e9c8b8a12a497a27e12f324810e20c9514a11392c425c6795b2d62dca393f1393250945c1461d48e8811524b8a1109162528849362ecc7)
(k 8 20 0x2ecb888c82cc57a325b452d3916216630d094ad1726212b0bd2dcbb94719e5c813130d674ac14699859ace4bd6b12b2c418695a968c85c8a325e5d90f1493241c4588c34249ca3a0e22564fd19162284998c9272a185ea521462f4ad8930a330c2ec4249b4bc19e0c32e4204589365f51d3020de948a12da3224a54514aa583b9921760de51c52895186a5a12232474b2a668b8a68a7a3a959a61611612cd831326c4cc8a58b716212a4caa61c45f469c2c4a399f2f50919e5348e8474b16442ed590a131c9ea622964acac93d18e28551161186306b68af1424f498a720752c42f5614fc648589511422ec9ea520648d31762c630d4b185090e2204509510509869493d45d23))
(k 8 26 0xb30ab0b70ab1cd4d04a84749510eb3a9a20c9998332615120c649468b85594e1462c4ad8ab2625d44a976958b5aee1026783f91d29a61818699a2ea48ada8e564044b1e171534bb4ac4b8ab05950929a95ab633d172b230cb588ea8e5254b02e258a9a2e20b1b1a5c426cb1474448b8a125154d292136d7a962e2c185a99e4f5171174cc45d7726256cd311729a5c45648b83388327a30caa8cf2b658ca796699a5e033c1cd6b2ccb116b0ab16658a5663461a3a4f53f02ad2b19e8e8c928e4fd430bb0ac9672cc64c9f94d45c4bc185171b42f55b34d29)))
(br 139
(br 95
(k 6 11 0x23a14730c51cb11830b2b4a564f49493f0b30b9186a292b4cc28e5454d044a8e445692ec18662828cbb49c18464a1217658830cb34cd5b)
(k 8 17 0x518519111112345896632427e5dc5450f05e9628e8a2a5223a9b89d9765984d85d8832c65992f56d3304a427cb12cc4da665585888e8bb2cc4dd29059a762ac4b99e20c2ec0f4369624a49b15126eb182ec9b95533d3334c099ae61dcb32fe0ab2c256c9496634d6728e67986132306a285985bad23251d2b616b474ab0448b388f56ca312a2b63241bd692c431e30d5b1925bd4b14b15159d4d2ec2ca3d9510a31a660cb10254b12ec88912285470bb14556d334ac2a21e44745c90f1862bc4fa6620cb31761320c92bd370b1424438c309b2c64fc998a28b9a7659859859a76b3972136bf8a290915e21c6189b20cd31451650c332228c471129d89e93b2cc8494b56c3265c8544a5ab66248e8b1222284891a66840daa28b32762a28ea9a24e2842cd1d0d221c848b11363d8598c9859ace5d53b29642443899a3a4b8b39392ea4ccc183114b10925d6513e2ccc34acc5))
(k 5 16 0x5d9832d65c45b9511865c9654ac5f8a88bf34c53d334449491d)))))))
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 w6 w7 w8 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w8)) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) (blueAt w5)) (blueAt w6)) (blueAt w7)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1.result
