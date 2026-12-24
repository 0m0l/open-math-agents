import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 9 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1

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
(k 8 19 0x3f833c4f44a89956c919365786394a19e20d3703c8ab56c9b98a18a2951f09129c14e2649159c4dc47494a86518428538a513a50c44a3a264bc94914314633c264a720c2bc358ce6089b842ab62445296723e254c915b22e14b56d1d11d59c0be32a3e04499224ca3ab650c4ea9229c45c832cc2cc498af0a1a7a32c9d0b329c26c63860a4e0d66489109b24e24c6087f28c53a3e0af2cc15e59a721fc4e4254af31c2ac910b30b32bd5f15720c2442386f1264dc3b85f14a59c4597f11247c6399285857857a560af24d3908329c2bc46c57a5226c2bc9493a488244af1826389c8ac8d62b69594a29e06e9c956126428b30f620c4d8612bc244710d21e422ca51021b44488d324c544c22e59859a1651c52c51a521668f84dcaf0af45c8f99e25247c951960cf20c15744d0b05f47d3909ca163f95513957c4f88ba6a6081fc8995e15e31c9332509)
(br 99
(k 10 25 0x2826291f1c528218a97a7212627c54a5208947c2245798a1125289d18248829ead9413152b11f29a6484489c8368852243f849d4d3142fe4482448959cd09520b717ead8af17d291290ada52448c913e8f827694912b484a4488c1a3e558812564e84f84e49f24e94aee29a23e274ab1464749d98225252456d2f4f44d41569c98a4749d93d2951b03c93e4a452494a362366483f9062525996215e4bcb58a3166352b889f1394949599e8995128e0e12765495126225c8ba661524e42c56b19e2e29e8a3059a26c18b8abe4ec5f8b5a9a9c95515351ca58b24d42fc68d374744ad511c22ea09513a5f93915229a52d831125445b8a5aae8e91317554d4904e8d61552906590e17e32c930608d614a658cf0b72244e52528c28c2ad1f1514c495139089252d68ae95210433d2b13a899222260a512a1cd510b32a49889891658851a721462b89b0630e63f8989260aa949920519371262542395e59c3f93613d26c0d651d390ba4f4af50c3789e83c92209d26ca315b51c17cc147c126af8b132c26c579920a62344a855a661223049308d126254a3169274588205392d21492448e9311a4564592940d65199206d13a252938c128c0c89482446d182559262622e29c94d57450c2b06b12619c850a50790f61dc459562144a87f16229ab65fa36858bc850c832242d299850d332249296628c0a1a66aead20a52cc8514f49d1312b0b1276899920c62d24499623e2269995b2be2ea9593b56411f42cbb94653c958162b49122442f858aee162358548da1ec4b9960d647c14332c8923e8585498255856ca90a39592ac890892941569598223649485858ab6bb93a06b4acc5051a3e6782250b15d13d42cb393350c2b24cc67ab69785890b3245a49295d2f22a4aca5659aa20a532c56d1f0858d22c44085499626a6496613518a99a822ba899595842560acb06549272565048b88132cb11430548a32c4558810f61b4488558d62dccb18a22d0b10b0a886b42c9f88f2824cca347c56c8f8ada662b6b08ad8a92c28581540c65490a58996494b30a31662accf4c40ab44c8e85b916ad8558234a52cc226ad98a156bc95133c33d3d28e15923a23a51ab64c49f94747c4f51b1710c192b0af1e45482a47910ead966ac82243b9532baad946095ada2693b11e4954342c2b22942446b42c9791332d3943c14d2b69784481643590f4bc8baf209d5bc4d96647ccf16f4ec47cb144ca3850c32d3543c3f9250b145c25e4ed132aa51c92889a2e4e89323e998448898d08518438ab146b88da4492255406d1cc4685f1362945c491224c68bf4e41645294724e268b1089af228c3d81c916162598933244e42669297e44c47c51933122082898ce11f4e4c18bf04144c591392a48b88f85993b34258c5911e51c5895549c9d028d590a921cb30b323c2ccb10ab25428e4ecb326a5d447a86162458286479622dc5589a93b16b554a32b265a1e858998cf82a95236a23ecfa7285847c2cb3e50c598a90af2de2cc588b71ad1308591f28644c9116627c64a4e51c4ec974a509)
(k 10 22 0x29a0991569c9690ad9694e5593149e93b44ca393303fa3ea893104895f0c52624f49b95e538bc96709c94b524c5262106b18b38b21674c462a3a5f813c634bf63c57d5316359d4304e4ab1464895347c6ba160bf2925188593129c95a2e2364d48f88f28606913928c28ca929c2725190650d0b2820ca47c4794325c28cd713e0d21390d627253a1649c6b94627c958b912e67823c53a7a47c4e5531431394aca790627a18c43ace23e06b21c9e92e99820c8fa165192f2ac24e678314959674e49a83599e2728f9561564f4409061394f48b266898978a08c527a51ca728618a8f89ea72132224314a715289834a461252240d608e449462ad510b92144c8a19520d614e2f8564a721d3918a8589c8ab276544ac92b12742c9d2cc16212a4f44d4b11351621cc3593a959561624586094e0ba1525644ca5627ea182e89a9274acab0a1847af25448e89d2aa4d4ac946256156b8860ab214653a7a9ca161624cd4f10b35c4e44e453916504b394f2861432625190645c8da462721354e4ac99e26a5889a8ad8fe2dc93853a7251a260872265488114a18c1412fa4d4874ac9192f085116898a531422c2722da648814f43986d2644e410a26932324a715b294264790872a45c4c542c04ad592462697928e4ca724c4a886326a08e52829539314cf0ad95f15b42c8ea725142a29e9475c44e4b88995a4272ad89958448d2f0851330f6319350794ac93a820f20f22a53914644c9992f07b50559274b32bc65a1e4a418c24c0b61ec9d2ccaf90f56c122bc89c955113106b793a4d859c9b1fc19e9190f12644c38a660ac93a6795615b28c4989b2c424d4309188989d1644d533126cf8ab11e49ca18b30488c952caf94314b53cb7852d352862ae27c9b2de10a59a4626a9982cd5545c4cca1a5e1cb44d2709d2ac6b12325d290cf21e1fc5b85fa4ea384a8269262044a8da1c8710f20da488b30910e2204c910a21e10a6483692251cb90ac8dae484a86489a35c9b8916d412a268916844dc419131ae2e20c6ad8a511e1fc5b94616e35c9509524c0c6518933240f667c368935e4b901589c94aad97110f0f40e86d08e684b31842aa33c91013893831aaec996623caaa7215b2cd0f28e4e89f84fd4d0a22ad47131246648cf12319e17c47a1e2866b96233e1922fc44ca18b72e44e8919622546b8d64fc9ba528585b8a188b8b132c8f93113544c6ba6649c2b6276a796632c9885994347d2312f24609a19259c87966246658d70b347c9b9132629994e16250c979331ae4dc8f89513649d470d719232c43c8fa1e87ae244cb309114653843cb368443ccb1ae11e2b28791f2ac43cb922444c3d08b12628c2dccb1723247f09c8b31724490f19226889848d3f0c947ca30ac94659d0f12321e32d331132bc5ec47cb71132ac324cb1472e47f1470a347c935e419623e52489a72cf8a524621e48c3ca8e24628c4384d24d8d03c8e62e25788b0fe43c4a88727467c49c99a8e28e4c45c4b3a8687887a3e0852aa59865a622ba528659310f49199235cb142c0aa11e2cca195b13e24ca348c4d93719f0ad8aa50d2325e16212e64a2e6589395647c2725851f286534aaa161672c247db544c4ccad93712a26c8fa8e94952163087952598d711345d330a910f18cb694316e49d23089a665585e51301ad130fead90f24e23d352761134d53323e67849d2351c1029c8a911323e11720c4d5e42cc1ac3faf2a382544d43c0e4d70af1164288991f21e4e49114b10e0da20cb186728c4a8ac96712a87802e946b18d25c5791716849109551c6b9121a54e414623e9cae227298af20a30391b5396346354714716628da108b11f2621ac4d4b91312a4529461164aa1e2c66b8c227e49c2fc6703991f4e4a32662720a7205712442ac598a751c28d0f2750b30509)))
(br 99
(br 132
(k 10 19 0xbb2be50d5b0b151d3b11e15b2ce1529796623c55897a6a12f26a5896126250450c9aace6585d85dab62ad534cc28e1362ea659830bb2cc5f8cf56d3b25e938498a9a764fd2908f12a15356c126978a19464ec67a5251d2734c14612a5ecada8216ea381cd5315b58c2cc9c8c15ec67a5e2b6ac827a66698ad8a0a66b38bb27e8f8ba8295754649a82fc5d4a913aad8a98a960c2fc65a6e9989a93333c2ed1f2528b8948b10651332244a5412721124895d2e25854d09d9525282ac56848a72448b32c21525888114a5755b02c5412c22a55d01e8b5952ae92756c136a0ace1222245ba521568ba3e0505271275c4c0a52448c91b524e588a52b6575691170932ac50447d5b26a2ac6b11e26a5f8599164ecc10ad0a3166408234b30f25282cca32c4498588b3126234529562764782c46b15648849c558ad2449b18267a2622612a25e072448449715049f95908951cad18222e598559262c51f04a9624bc9f93523e948ac9671625d8cf3ac3249c88103a90213a48840992286929462522745d0ab1ac122a68eb14a33d130bb17d1d44689d21c28c2bc478bb28e495431625641762244e8b109b4a448860a4aa1ace2f61475ec94849ae25648f13f26214c3f8b128ec885189b22417c3063b8fe5da6e2fe5d50f1462997658c64aa61532ec7307306b28d0f0878e6136534a34fc182a69290ea324931671752ce56439aa6535470b1a1e27e2c4b724aa183a8890a6952b3823cc1262a9854a8a69a3e0ab2c42e85bc1f9271524799224c4e85b85d1923ac7509d225132544dc4792928614a3062a49b1121124794614326c244a30c91521d42325d8a9224535294dd671370891c5590471532acb386b11625cb19331d628cad9622b22c42246489c9222e24dcb1127494a30ba946a18358ab1270d6519a6156a99832246982e946162ac859cc191234c5195906c112a985494650c6998d0c4224b38d3146238c1889167174758b39a6de89fa7229a3e1220ac2254d0cf204648b11390f41594dca99175fc5ad1f2ae1531acaf3ac22449c5243d2c4b094a29a54a26568a989fb0627e5656b28e28a51d7514749423eaa8a521e3242242254727643c64aea2ead9a8eb597523e33cb10449523396121ec880c4a9112ac847c92931292519752529cab6152176294b11751471341350f0765249291209a4a53950c1623247527e0da2ed1f18b262879291310ad2c42c84a976162879490529629282694715a408518733048913f13b4949491f21e5842d63a982c88b094d2d655c6453b1754a45349da4abdace1521621bc34d1f2b407e2b48f3241d43998208123c6084ea3e9c830464aae45caf0b133d132cc4a41712b45588f14a488368d0922988791311675c4a909490f59c3cac24a843d672042625d83a887ace24ca911e5d443cba8be9712049488f224a30bb2720632050f5645c4528bb96113a48848ad22cd131310ba13a11248aaa24e57cad04708717c448499662544c47f0465d8ba95b12659cb592513b2ce2c629a2dcb48e6baa860a928c25a662ea4c52743cb132c2ec23c28c2397627609d28c5994706d5d0bb1c440827982bd84895528e2ec948c9089af6588932c69385d84728624e898932c6d3817c24c4e94a488813022c422c519273044cc7b13f4a45d07f04f156286528c12c43113f0b12c65542c4ad2945c46d1291eccb09d0a30912742682f8b249cc10a52ec294791792b4134c92524c5392fd0b)
(k 10 26 0x2662924a49a96e75a524f4a5894a2e27ab589eaba274b79162528f8cf0458b15649494926a4ad330b19824ac13e4484489388925e60a7a23a3ad330c11248b0eb24e294bc9692da26c9aa2e11f27a75875a663c83acb723a2b499a52a082b28f94b25624e67a82928ac9410f20122498ab0d22cc4482695d1e4c51272fc8b56cc125233c5051f4e424ea498a254ac8af1172cc9a8930da9488109f04891b4a44a48515a589120eb2c45295d25645d3d12f2529c96f0b31629989d19e3784cc244ad1629489aa36204ae9521711669482cc498ad4a54116747c1264e5672764f4959494942b447ceb45c5048f8a32b24cc2cd2904aa5247c999d61465696264a264c405bb065887f3025c45480d675a9e2a49a9673025c43f8de24cb089794d0569592d2a79622744289f0b115a949391172a4c51173242149c9351526088b9295bc2c2948c10b49829a91d1614ec2157b0874ac8ba6626667a2619e2c5254642ce1523151d4cc9d9710bb29e2a499a562f25655d0bb0a32c256458460a6a0de8d8acaa6286a384baea0ab14d2f08922c5bd3b4cc6783286788b4ccd781761193f22d8309e26a959628c84bc2bcb330525133095858d2b5ad3111912f4cd5b15b274a985a57525e584a896b4ecb108ca5660865a368b845844844cb79274d46998a2544ac4bab260a8202865d8a3224b1152182b3a621e4910a308b29e2a68998247c9e859a4a2453901171c52b162235331460f29288b2ec3b88f0a0926898498b734c50c998465332565041bd4313108b4ed7f2ec3052513d44c4ac4cd4113344c9314124a4ad1f2cc4ed391ba1621b4458d32b4c943c23c1662f295982554534438ad44d3912b54422646c95967305490e20890b3112ad93730449d2b4c459c608a209ca562244d94a2bc598a333c1829390f17e5881ad130b317e43c9585fa922ce5c5131d4256608959714c42d075584ac82cc958ea17ea4aa21372e2524898ea0b5393241272fd390c1244b395525606998259844a4e43c2ad2b1ba27a528ad0a22724885fa6e98811d3121e5889b04a8b103aad6958a34c44d8dd1311469b8bf1372b69c82fc95b2aa499226e24e17e2764098a144b0860922554bca721e43ad5916289aba4a48c8c187596652c9e83ad5737a8988b0c91d612a8792916944c8d859a86b38578898eb23ca993f4dc152878c9162958a49292fc34c8799614624c152878b39d6598dd0ad4dc2ceb78cf2ba8988c837531324a49131629584a433d1359cae8712a621e9594927e375a717e23643c5899629a662e2164988a49622e24e51b0f24ac2c459c2fc2ed67162ca913244ac84c49caa62cc0a648a864cd5f0752262e29c8a493946c529822729d992162166609532560af3053d43c43c23c599392262fcc10b1524254c94640ce14a6490f0ea244c127232c4e8ad34d250891194dc4dcb18bb29a5fd4911356c44cb311347c549691490714643a89d102b08b5aa232c2a42ed354a42a5311464f45f8598bf1024c4878176549331462b4488cb4c43c840a92b583328788b4c49d9252c20a93064f49ba622745f91f544535792942c6988c4a1e262d687205d95258c3068788b6642aa54b120de2a9491229883987a1e4b489d684624b588114a4ac878ba2c6122899692764ac879334d42044d4ada1e4ac92a325885fd0f0a30a512ab489b89397ea48a9095102448734c4c109b1124c41748993108ed38b689f90f224b30e65ec22675822675a6e459632a61cc4a48c966304b493116928c8791e2921122c57515e26c2cc4aa7a44d2b0b09668f82951b1534c45997e64a2e8588f88f92a15233d191492321543597622ea090f2722764753107596612a27a8793528254c8b8eb4ac24cc517e58875a526f8e1))
(br 139
(br 111
(k 7 16 0x17626412a378548b12a22ad330b31767585f8721623ac958ba19e3149d89b26e18a959028c8599762544f9d65bc56ccf1522e42e53327a2fd49089292a085c8a915147c47d352a69488f92b12a20454a4616147c5f81d51f2c4a080d65dab623d3b2522ad09)
(br 117
(k 8 21 0x3080de59ab614a5598a1828f891192136518a795e2460a998a5789532455a5289837aa20ba5d84e88b14e119226137624a308114e44b121649514a1e446499474559492f260889aaa1062b4b112215f2d64c49aa3e20ca497f09523e9b89ba7e5d83045d2bc52c15b08f47d6d2242556116755cb334e1069b8ba95e1612cd13057c8991e5993f1cc25457af664a162a628c2e858855d1d1712c4951562bc5544791f15e2945586d26c47cbb0ee8584489120413718d0b25e4ccc524627ccf04aa322cc9a8d715a2bc4689b0c913615e5696315629d0b05aca309554c91ace5f447c750954cc9d84651f15e29e1993f1355f459d332765fcb31192da4d4a68751dc4dc1dd1f0b5a3e4dcb092a859762163265da5214e09a4586b13a136518539221e4978ab1552bc5d8d733d09)
(k 10 24 0x1fd671629897626c6b85d95632c26c64499812a64b7a264bb0b120c65a625f89705386f0bb2fc5689b196989462741920891969b8a72be5da62548b917f4a43242fc9e89b1372c44c8a94c4af42c9189189e95119e4ccc12f61669d89a95632c2a62fe29a561ec6589e9464d427a64a46196999761461468584484a8561270952a4859660d6389250a327a42c5494e64832e5496641855d3d31442cad1ae5d8244bb246314cf1562be1332eca912a1469192711e12a21c5d8af13b31251a16176628ab12710b4ac27a9588929e4ec4acc92a41629393348c2fa43854a466296605d2cc519ae608528488214952e216654afa2c45f4a88b115428c42b626483795a1463699698856caf2760b1045aae4cd670b120cc12fe8588595653c2bc4cc951332c40ab304970b122c428162c898254a16958678b12761722b6538af34e1cd0b15653ca31960e613116225c5385185196664b064d42c432cc95d53b0ab966b382cd752ce4d454458853196858599311cc2cd830b8b065d4834ac59c1b5750b392a1965888326ab58b3946999768ca1e044aa24d8ad2522e42a24a4bb1064f49f09f25c2ecd715332c2c6298832526284a49e97e25c6596f48c5246b8c513e4bc6593a2964bc26cb11ae54827c4d9232ec4484f8d70b929226c9b8d75fc7f13532c1ac3b97e4bc5249d28ce1226266324528254a724e9186484c48d33cb30b32741729196209789144ca08d7262678c90aaa26589362ba5582b4c91362fc998ad9020ba8985692a2cc22c52cc91cc6ba1613612d614cc988b10b622c2e53b28c57828d0b1cc5847b085992418918b926c4392f14d2462bc64a265389994b29a5549f89da624a444c98a460919025397221ead99129e0ea24616cc915a8f8878672244e96635c14cab13f14624658855428d313244fc4fc732c4584604b1634568b3a1e14e948d74cc60457c6ba62644b8912102294d0981274644c1851ac21460b3554b155c21e2543cace4b851855ca312ec1a7e1625fc23ca35d42cc51a26262584a493b27e93a166595210211325459c4b93129c1228985fac64dc49d5b06497e2c85f95d13126e649132aeb39462ce27698a1e2620af44cbf9311cc4496606f54cd742c57c09f90248840a962cca30b33246ba168f89b864ac662ca488c9632cc146418578bf32421664966898548c49661469a95f17eaa818cb30fe2a44593e2a62cd0f1ae99847c858cf97b58d5d12e2cc9995605393b28d89059ab69a87124e919820b1a762c6a997932633d6724628a2aaada962aa94891a3e0b30b329a918d72a64c44645fa76ad96702a49928c26d673428f81bc59cb328c2542cca32966486b96d19c326598f6171254cb0a9ace60ca594a8581525186748cb88b899694ac22a66849d923123049d5b48cbf16f59c8f9531552922faa693727e85ac2bf82c4ad843d5d49cc680cd1f2545a5492f229267a46171171324aeab648cbca7616d28249c45a46948bb854d6721e529a115d11210e294a5952be8a98b35c44c45999216754c5992a85aea04591965435c8cafa1964f941524af98929a11f48c1bc3d847cb6a46224a32cc418d70b796227c3d95f27e6584dca323e21ca52a421e529492462ea26e2956114d4c46b952192858caa324a9354cc2cc9184892712360ca29931a313160ca2a7ead96317554c5ed1f2ce36251465a9612a29615eb39664dc2c4ba9061312a4cb08d18d254bf054b2a684a6a922ce9a8d74cc0ccbf93716235c5f82aa99b0e21cbf95f12e47cbdace26223e07b0ccbf15ec992a12e59c598711522e4588ee1911bcc188face2966486595523e35c33d672c42bc9503bb1252412ec49622e8ea2662c66b96722d0b09993127e49c46499ab62b6919962faa795343d6b2ed09)))
(br 89
(br 149
(k 9 23 0x951b49984f569095324225334c411e60aa28584097210a304a7a8227417b0890e6989822bc5ca16544a795222627a44ca7935182aba722ce0da2b225d4d102262dcad60dacaa7e16b564af13f2ce55d331571ac5c51319e8594f464634232859825052511306d22633c998baa6229aa894729e8c9412968e830531125262a495129653c8e9192829384a9312829185349892a8f8ad8539133243153d2b2264535330b92a42b25ca160f267842d5118a33c9aa32087325311430870c5505391352c425457491932988544850615649e86e86d4c41b42092a27a10a4a8550c24d45115926a2baa88950a23c8a09351315445c5192c4c91510cb14e14c2c57f1435440c82c57f2b257cae9510cd3111955c21c8ca722ba5c9525d85d90b26a204b89132742b2a889984092a64864a7215114d464950a099248d674c40c24e5410da2a4545192e4544282a195714e1849c9924953d13915b272a0a26274d30c51394f4ac9351b52da5a456caf93912e53a1647c42c928b12b2648a6b7e6c413b4f45346b5752868584ca469892526abc86291f272a7861ca7a722a6ab943171495510d324e1534f4545275c45c55b0952ce2c46b95947c25c9c8812dc9aa822165044d4858a91baa195124a9989d86ad0b2644d4ac8c9af22d247c2595325423c23c5f2c49c94e0bb5d53313329a92913464c143c5349392526655ca891f286464a39d60992665a4a88c51725882e45d8b12542ec62a768c8790892825443c9492722e53d2966f8e1)
(br 159
(k 10 23 0x28d190c121c67ad623aad8238770ad59c51898a3a3244e4a391d304ae851a464c839a3e03aace27651a322321d4b58c117632c870c1574a593d13948c4c48ca3e538204aaa3251c09d11d1932c9e8c14cc18a8f8cb08f98269848cd34944bc4f52315b32c53d3b09e8b92644f4a742d3911f02bc8fa1632c91b0e27aae9414e55904a96711647d0b1b50bb13942d793421d46593d56cb181b5751824953316731447447469982a1a6226a50c9184c88b08928660a162e4b10bb19556c2c23056708b4bd332a62669d92f3053b4cca98c519e51c30456ca30c12545895716e8594e1335d4b094d2c654d1f18b32c0bb4ed33060a76ba8b10a555c6293923e5354f24a23a1123042e93942c6592525ea18ad84bcb3af62ec9883c8f628c1ed430a76f45d49f4cc50d4f2bc1333042754f67c5384d53b29a2a84e95a5c4af27659c629472c6264a78cf34614eca82144c8952c232a60b0227428ca1952999022162045b88eb4217542c8919e314a3a6225e929a68ca1e2720de264c917247d2725207b1168794b07926ca192924e13956cb093118350c94a1610e47c4bc91ac25c49892728e0950cb4c5670a252cac8134368791d4499021672964090e1194ec2dd312250b0ad4a4157324a1833912858a39913420f52308ca165bc27687ab622c9192f24e4a4cb2c4a9051cb148ca590f09b47cad850d0f26a5045891f4cc14e55c27860d6b2544ec4a9310cb1d56110e1925895252d0b25c16232c8786d26610f32d612a4678bf1460795842888105928c5f9325044493a13b0b122ca793515e9190f135059d3322d232a656ca593b2a447c2a55b50c12f6545196128660d0f2d62b69d93546429ab38ad9924c44e5430c947c3257f1475c412e8f95727228c98857a8687a1621656c28d1f27650d2730417e1624c9414eca29430b10b1152bd88f8c230428d2726a162a1a461594cc31ab58b084a5a465894a8648ca6ace5fc5651f0b09453221297e52c3045688fa6231e20cb112732c0de59c7550ca342c13350cb12e203b25d0b2ba51cad83188d49442ccf2720ad42cbd8a304d304a1ac22c29894143cbb4245548f9191434e49892723a232699be3842ecdf8c52664f45b88b27647415ab388ea62524465572961765884a96e5fc47484a8649c9e9291a332a4a4c18d328a5fc5ad6747d0b11f494eb)
(br 154
(k 8 21 0xb9274c15853324633d5919650c34d5111f504282a18b494119e2e4a88a0a86998cb0cf48d670a6a664ecb143c29c45858a7628221e8f96f0a0a3e16156ca74e414ea089d1565353304098206158533464d308fa826785057111943ca686999e304af44c3252913304cd3b28e47c5bd13464a59512721514cd2934c47d871135750b06790f2162c4a492944d271a1176a68a692e176438cf10f26614929a329762681d16d2b432c5d93a588569a62ac52c52d5b16721e50c9394b17e858a5858a4e50c9790f44d710898b916249ca390f33d4118d03688999240821e44cb9204938c210e54ae22ecd094d13a578498a68a694743ca491929648ca724e22659d0b05351329c93849caba723244ea16ad8ad90b24e43cb89762e210b1cc9985d90e4a84655714e9d8ab054a9a42c49d4710444962608a69434a5091592ce47ceb10f246424949be1be47ce1)
(k 10 25 0xc1018d43324a38cf2ec44c112899826293316e05c98a42d5b062a825d82ed612a44e86552321650c50c9dae2226a0889a9e60a720a90a948d3915b42cb68b15642b68593b0c124aa191f544326ad8b084493b3325444bd6156c60da30bb62d3319e494a390b1330a3a162a4ab9824e4a694f25eb3899a3e0cf2ed4302ea5e42cb395e44d1905cab655ca189c99252c9988596116133c58421656cd6ac21b4752e425442d135c48114f286a08a189390b12a0d65c8c2948c199531a08343cc593315e27642c8991f29c534858ab24d6118322442d910aba2615e47cc692f20455ccb5c4a38518ad4a442c6b893a8e47c99820992589520a6a462bca914723e8588fa4e9884a4cb26647c878a3053ab66794127429c4ed2908792950d4128e232998152b3a469884c5232862463097147c5741ae99a625b4a2a160ada9a2f628d1f28e49c50d2919e9191927624e0a928c6542c5342a485a7647ca3854a464cd0f043ca9041952b798f19e11443d5d42c2d6a78b3a869189188ca1e4a89e5897603aa469194e9990f624c18265235b456d432ae246a38ab028d1f4cd2f2a4928ada7605656d2c653cb097d4bc5da66534a194746414d2ed2349c59c9c84089543c6b95b1255c493847c20464a1e3a86108f21eb88a595e286030af6b893956da10a30810312550f1694cc58b1a1ae4e49d0ac49c28d1f5742fe87851d0f59c2ec6ba864c451c5350f24e478c68baa8624e342a18c25788e23e1764e4a32324cc47c9ca1e1896bc60c6550c5fd572a50b14710b49c5bd8310b43c2468fa9a2ac9d96e0478934e428d8d42c4e4a7112274b188f9625544f90f44cc142450c11228cbaa86ad9332b218a4cd4f28e0b90ad8c264a822a53d051d092ec998a09462ba6794b27a4e5231094bc42410e2550f3049d86094b4bd250baa829484a8cf0cf18227462a1e29e9794b49c21e584cf18a102276308bb3162c2a7a660cf424998c151c2f650d2f3162eca693b54494a320871764cc894c419520452d89089564e089794b5c448ca5b2229a4bd612528484a5611826482f85187529628e94a121766493d50450d5105191298856ca39431562eca6a128ca3e2624944c44c56715b31aaaa121025c9510b7ace0de9888f27a608b0a5227610f28c5b9572d64ed6731e13359ccf15e8c859d093165fccb145091a9a51c3994b4249ea3e859a605d95b15b33d2324e4bc56d3b4249e95113d10948d39266246948e137c44c44c4a57109c98a4a55b139204aea82312848bb2a251c8c93b04251312a2ec9e95f29656caf2d629ca3a1637c999d619228c918cf0af56c1bccb08f21c56c9c9672665c89d25214e0c0a165043153d26640853ac26489d14113d28227cad94e2826291d13942cc119e0a73252944c3146785ed332ae85823cc151c9489996f54493a3200ea51a4e5d82a53359cab85545da6669869428cd30bb49d5b2da678b748c04e5232045899e2a55b4bc17b0a349cb597634cc795725eada86176176548b72864bccb0a695b24e2dc4bcd315b33c56c7b15b26d2312750c2f6919332ed472de1a6176bd92719e4cd2523209d4e4aa9632964cc918a944c28e4485c95e564d085789a11228d311395845c441854d574e4a3891a62266b095228a5d86793a033d674cc5197f092a66b797623c9396207e07555caf0de62cbf9332862fc5bd670b697e55ca1899acea398285a122666f89380de9495b44c62a9e52ca18bb2a22ce9985309f29ca390904595e31eb3a1657c6f9253ad49))))
(br 149
(k 10 26 0x2b28c8ab16e4f46295105ac6fa1e5e46793d4eca3925246524a0865a625884eca08c52664d4a3925246589224e40af56ceb44c2b689862a1e21e698b7069a1e538658dd13d48c2829e98a4d4939490a734c8c89b23a5d9473242626483b8af2c493a1621e4d49e82dd4113a2649d88311e34c55a2621e9992328e47443c5891342c50458887a262a29d88d8d34c49284c55b2a28c8899d619e919471134744e45c44095d4f49a91310f46458a162262bc9f8cf28e2eca893152ca710f2164c4759ae2366e9821be70846cb10266488612c42c49910f37c53a625243c86fa3a46cbb22609914321614e5b9762861225b8a5216176499355a429e5042dc892ed591352622dd512368787929237c758a0a26608ad90f33c50487a662744b84497651ca88b73048f8a0a3a46c85813c8794e164a59270a747c2649e94a4744d91b4c4558ad15e6981dd0f1a665854ca186d26a42c4d4a994e2344284996e1e4bb05d95142c42ca495126a14aa098226ca5885098a164f4a096e21691887a4a16743d1f34c2ec4f4d349c5d51d10b44c8d8eb32409314a878cb16e2c45589713647457a8242cb902bc428bb0539820e623c5d9322bc67ad61764c5330c14942e423cc125d0b2361328f9a62c4938578c106110b23e60864ae21baa89760be4e8b884394e2e2578ab1312648504593324a5d88f0bb2dc5384984b97657899a362ac898cb2c493a1e3ac266588b737d192542724cd1313d26614e102322579714646b8b70a72e50b24646c4f4998b744c6583051f27a4cc488b12ed0f09ea1e938176538538538ab20d1912653c392608cb58ca193343c4652754450c9e8b110632c919332262464989b095176859920b112a2ac53820c2552322c8f9430ab4cc3d94f04e4a71ae2ad0b29e499823248d8cb05888b2864cc6586494e85827e5890b18a21c9eb0626464a76045a1653ca191f2545393d48cbb43d31099a26a484cc2d65444b92a03692a4788f982554304c529c21ca8a6685a3210b2ea4a91f18a16743c4fc2250f2765d49524649c8f839a3a6091b14508710b5650f0cb5d442d3329e8ca6202656b42ca29332a651c93864a464a847a922e48f91b4f44ec2e4bc8b58b92aaaca1646c8c9674e4a5853c878ada724f4c110b1c44888c992899a6182708919490bb162255191c26f95203c89990e244629764f46b84196e7091d12e324988af11937c33c8e9d634c141314c104c92a4cc6e8a704c8d62e4ae8afa7a1dc6795b0a1ace2869e992a089883897228264a3e067a6a57d4156447c3249aace50c5753d0c92c498aa25d8609061761764393d4e42ce304872621529e8539624584c47718a4e49311f05b92a4cd4111e2bc9c84c82e253a824d44798922447c999922624f539304324c515a276549a613b2ec2a4d32ce3148f858a6a2b299a321694cc62899ace5451b09e88d92a0935449e9332c4bb0c52e49c9968788781929c9a656443ca9172629270c5282a48b10ae93934d3d13915249d190c90d3465331410c94cc56cd324e1a69e95e2328d8a092315532ceb44c9f)
(br 84
(k 10 25 0x53ace47c4eca68ad2e25844dd0b27214e8fa2624434247c13e99a32474c128e1824e50b46c4e446513324272859332ec44d2702c44b8604c517660a6619644c8b4641568ca3e1a6276b491f11623e5d9391961a62ed4729c167254a726614e588cb28685a1e21e47ca7aa223e2ce55ca5ab64e4a19c22ce5b4a188fa1626644c112236539712c215513044a269992254442d1934c3145798723e2c485a4e9482050f1221765885354f2b69199124e14f1622aa89937644a69433029484a55b2864dc5294d1824bc87ae221e2ed470c697914b2b23255b1462ce878975c459cb114330450da1087226c88b884890f59c1711554d44c2aca515968432c89b2234259d2323d0b42442c07122c932bc1a342d3126e474a388323227cad9552261462394e09a93944cc52ac17f07728c7f1ae3744f82ba51d7f1fc4f96f2965c9c2324af9190a993329649cb78b14c46294315e2ce5bcaf841b1e54c9915726649c57a6e123266b3916106b58d742cbb17f13353ca596f1360a726251c9aa4654c99ab635c2ec2c52716ea18ab26e46426223c57a6e2662c4cb08f262919790bb13132d6706591e4c4a717524659ca5a8635d0b25e0cb2660ea5e4b953442cc102e4af16285ab64bc23d2344d0902aa5c4894a44e909272898930813145d89ca7a19629c5d92f0ad44c6291b27a9184aa8e5441124aa620890ea314b894d0e2899294645a494a3a22613553c98ab65444994717693854c9895b29c14e4785c89518a5785396e89825484933040a262791e17ccb11311323d3d0a71391224783995e2ec4590e19611323cbf94e1d4a342cd35242e4524bb18a6f816328c5ad3129c5787728632d0b060d3129ca994727a18a2c232d311192c44ed8327a5353305ad3129c7713313356c6290615a1464cd312a63149ea9e2b242d3913d48c32c5c8ad0cb4643ba8624654cad94329e26a99a3e35cbb05d8c1ab66453b0a751c9b89b29650c948b085d8b0a525342c47947ca4899a9e2aa658b3a6a25259d4328e918bc898860ab616ea185c55510f2d69894332ca318d1912629b95b09d21e4a89713c5358716e12a9195906a65848c9895b28ca71292861cc8790e3056714352c12a56450cbb296b08f209112ab596212a21e59c2645f32252cbb12e16e2b4a305844289115ab18b19925dc439461465d84dcbb1924c4951625385397117617c3c89306d52cb913929a1065d9368fa16246978d742421e85843caa94727a52cb394e2b53928618a1468793932c3154913d2165c832d3b0264955e42546595518aad808d7959d0b03aa162d642ca74cca185fd312722bd3713353d190b394e31456d4327a9789ba521969189b0a72620b72723044a9592620e68c8859765389b5e4a793347cd30a58d312e1465b93d1362c50b18a2963149e884a5251ccb098a12458af1093044252329e1968c91d1ae9384752337d3f)
(k 9 27 0x212099abe051a6265a323163b89316e54c6293d23e266a1a1e12208d424a08c92523056d16e50c62a465d891a4e2bc6f88f88f92a21cba8b127a57c8c9271ae7580989824a8b723e538a19333250f146192568c504892a65851c8fa1e9193d26e26c9492734c46c918df21e212658eb11f23a4640918c25ca3e20c6e83248729c2eccb2728784ccb1a3ead86594914f43cada12ac81be5c8652da244e113a2b4448a7196438c927229a8c8af1828d8eb1a648c2a6a79230b5a6646c9c8931a68f94319687843a120af9432ed0f0659768d88495e37c424eb2c443c8f9231092524dc8e95132c8d8dd28d67069a6615e84849867a125c8849622742e4a308947c7082e53324e23c504cf162266302a0a1e3742320fc4489991e3245b9a626649843c30a664e51b29c2ac1169990f29ca189d42418a998b909323653a3e60864848cb113a4cc5691b18a57a5289828654c648c12765d9332ae22c948ab232b399113a2365199f05da9a28c9491f48c8e88f8464a34cd1327e10944d272fc17e28699825c3048f9768c85daa2232474bca922b4a70eb4a4544b911f5742324a4a730e232b595d17e64a1653ca088c8458c08c90a3305332ba11f304a71330c947c658b71722ad4134c4a5270d32bc58a2623e1768c834d4116e23e42c4b87b13b2eca711623227669a9e28259ca328660834c65a329789986794134c33c69a3e8982ed19226588588c109317233d1321657869aa28788f9be1621622ed231d643c29c29d1319225c4e8b917e2ac1466088112e578cb1d64a44ecad92948c0ab504d313a2c4ad1492865da6625223d2712f24ea382fca6a3214d14e34c3588f2668c929196b382c460a9a9b85684598258cb38831920c1112b88c934d130609221826484fd3721e53834d6756c43ccb55c296948cb2466846090f13744d4342d0925535)))))))
(br 117
(br 107
(k 9 22 0x9e8cf15f08b2362ba53c314a708b12549c3194612a3698232c22caf17629e5899e18a4f53b04da4a918568a313f2bca78bb1dc49c424c52461b4116324b886d35a62853871197314a79822683046587b2544386d19e3c82466795e49c771574fc32cad0bc98a58857976a389e9470cf49c26ca715a19e5889e9924fa5605b92b49425449c9f29c6f96b2829e92944c4dc4dcb74fd132865395328253c28653a2251c4e5254f49d846a5611327e9e92b27411329d3d59413f4f4a749c21c8997624ea885b5534a4b3044a622841e44fc9b94b2f26292a2b4cc95d0eaa62a78988678792545b4c915a2643146086796e4484c4c527412a6294ea889f1660a32dc649621232544c40fe988890f25b48892aa884485933c4dd492ec0f2578c115a2dc0d69c87f098949284cf15a2741a4a75441229c8cf1825d89916d3241e44a89c99e29c2a29898abc89f16b2cd2509515a8992b0b694216e56925098912628628b704198a29ca8a4a2625d85b8c544c3152b524504598ba2268881756d0951bcbd95f2228482ec6f26422453d6d26e4c46649d25664ab6095524678a10b30cf142429091322b4608c909516e5da62166588664b68da5c49195d29e21222d4914f254c50518952a6534c524e4452b02ec7752c2cd4f1392f22643254f634296489312b52551d1715115b25e04aa4698aa24dc9591326412a8b94921224c9586592b15a918a79171094aca4a4a2a69b809a4c8694c4a49252ec8994e02da4a8853044894e125590d2142a487915a3253d0bb2a24acb105388f0de49428e9895153c584a4a7e4f414ea392521255d2b48c4393b04884a8914c5230911474c49195b13169d531315fc5cc4d90624695a2e2f297820c8d29212c9e92f2a65653709fa7a2ac9597716b45c4f5231a94bd13097a2627a9191714f2ac58a4e628629274a4c7)
(br 110
(k 10 24 0x13911295961292564292958a30b988d8e14ad492c42253708b9624ac9b93253cb315e29ca58c332246d392b214e0891623852b286c4939445471375942553124a48c2625441552b1362dca74743850911d1594ad1909892516e26ca7232bc83854927229229c34d471264bc9d9a10a7594bd1122b20492f4a7a7e1a42b22f53f286244a7112889270b89624ec9c82ccb125e4ec9f46432c8888897a95859a4a1254ec2e24f827ccb29e8c8acaaa13e6192528e9f84fa4e2f28d92b2742b24ac8ca22384c70b148d3d0599735642f4c1a924c49b826cc74ac2cc9b94325e8e895a4a2244aca593724a4c8a7a462b24aca5a1213629c4d52b1628ba6616327e59859aaa0a7254599592664f52b1221252cc488952668488ca4e2c69184bd1b147624ac92326e4f4bc97a149112a382cc7929260c92af209584894e2cd4712b60cbca12256a4aea256589192668b98a12a1dc4484c93527a24c5889184c9262125244c89991b1fc6315d2c42655514f4d4d31425e82f4d311e27423cb145c26a6085529c1c458a561092f45185e88ca2e57825cbd20422e91a566284f8848a30de26419d4f2565e85e94e23c096d592711928c4ea6a17a04e92a9594e1464388f1026283152b14e494af32c2f428e2c6709331475aca191952483083594a08a7abe29e17a306a794320c2657314f465351190cb1469a95d08f4cc5248cad64f84f4698bd524524b113224cad23a1621c42eaa49092b250cc5282264708314970a359c938c69583c88515e2ce3f84f93a0fe55cd308312a62a2e5988c8770971171e44953d2b41e45e899a5e50ca104caa20ee2b4938ea4f49518215a1dca513d2e64384a93d28620ca88cb2cc16721c3b843a7a1eca59172b45289e93e44821c7715e5641dc52a1222e4cc8497a3045998a0b3942294579324944953d07742493049a96142a182d9191950ee3f9272541264aac631e1262d93309558c918822cca731d1f0b716723a51c1a656aa62cea488c899a92b984f4c32ca3148326a2ca49c2eabda3a9b96618a34d1f1332f21552f2bda6e21298815a84a924d51f0b10621cc5194313129c574574b347c9185398626c992f447c26426d432b4508b709b4f44649e8c10d256437c8f899212584a488fa8623a8c92a5384d8951230a892a8e85ac9547ca709e21d3109895a1164cd3d0ad47cb331d0b)
(br 104
(br 133
(br 137
(k 10 22 0x2721bc204a3129060a6e50cab93f4e428c4b0fe0ce428599292751f0c158c458ad1062442a6524ab859a7e408848a48be5641ec379590cc1455709197112c9b9591564fcabace2b29c94347cbb13f16b2b2b882f849049092bea7e4f4510571ac178632be2141445e4318d6b8aae09214a124b30b329c28653a7e1225090e13d2c60c664939176aba920ad326bd8ae8b8a72594ac9662e22d6af9595240de2f8a51dc1bc439424fd3717b0bd0ee0beafa6e4fc6488f862a6e1463254927a2e23b84257d4fc314a155d2f2a61022ec1bd092520d62625c4b1902b285091d294a482682f230ad6634135530ee17a1c8bc957292c7902065204c50954a4214628978831aca54e42ae4a53913a524c909c8a58d65244913931abe8c99492742cc1fd1f1391ac5f13928412abe9762ea2e28626e629165789c93f49c24435826c911fc598358b319423e358ab55c45c4e51f29c23e35ac60fe6351d11f32429cab9760e2afe3f8c527a26e3140d17f0ae83284e9c9490a5a728b8ce50c17c5097122e2c8255713242ae5dace31a4a51d47c4dc6f0559924e5270af156314034bb0d697b5a32a048aba59c5d8ab1fd7f34e26eab8a194d14b58c214289952b2b899b1a74742ac2ad8f0c7956534c184b0bb1bc3301d15e3145d8a52444a85089533e575770a145d7f05f05f03f59c330512541dd5d142ab81451d122564874fc1566285585583a14a358850ee48819c9b3042acc909b2ed2f03587329c29c930c621c0e44089914e48c49849afe5781fd1d296598358b332448c6491d09a1924484892655848cab14e69c488aba5e50cbb47d7901f94359c9e8a484286b55c5ad3d16b2e29c94347c4dc8f93f1fc5c46f0812bc26c5580e92629c4e46f08515a3f86b11f69c5c49ba8609121455a7e15eab9421652b24d8439764a43b89e8d6978b88c90c92ca48829c4393d204918a52922acad23a14a47410a5294206e558c94a4490b9ae20394fc54ca731a14e1fd3d17f314ab0628a224c1c93d0d6ab83b89e9223185682343b9565244d0ad5c45c4c50ab4f452c5590e8f823e5e44d18a9c9312661794e54b2928bafa2084fc294c50d618a2ad1f19c3041bca105f3145913911747c14a339712c6165a70a61fc165432d6538bc83591d14e17c3b8ce1422c95e2fe07f21c5380e9568f81ac870c62645395e13611a558870d6294c52b40fe0ce8fa721ac19d631121562ca5e08b29c4b04da3e24c24d2f14a2bcc914b2ce4c49e85f292534919532860969b86f0438a229c29da30de12a26c438be6fd3f09b4bcbb16cc70a318a26c579591b52922ceac97305514429d312ec524b887711618a9f96720c5e4255392b28e83b84195e59c4588511a24c519921322eca493d0a1254648c531cdf)
(br 143
(k 10 24 0x4e83f82586728c4380e62583d28c528674741468e93a598ad1222ae0ee5acab98b28c2345d43890e5984087f0811bc3d8910740965186e05627812c2d8e62ac439c31362e62992a13662d6317502057d15a0e8a5ace21c1bd5108d1ec3b9462a29cb462122fac0a8602793f08c5ad670e60cc1d92a0fc4d86f15650d232ec26c2ae17a3b8254558ee248c60648c63585391e0de3baf6b184dc9322e51c5f08728407755c2b9876dc8bb060671571dc9e88728e29d630cc26c26c7708f68c18c5f0c91ac430ab07f0924a98a3b82f0771650eead94e0ee0eead8ba05d1920ba8b864c774bd5b17c2f4ad8ab62c2383385f0ee2782447715a26e0fe3386f126ad808c3f8871265389b94b1dc2ac06d1756da307711c0b03b97a1928b86f182358524770ab0af8be19ca597a0be648a156c2842f1a311c56c8f1171ac630b18de4d94627a26d3f08714eb98978a38a70ee5245593513d0eec5af60664d829d7d4fc5ec3bb4617b55c6348c10c3592f0b2a5ee08a304749a8c928c508ee2ec3592304d4a34dca48bb0d60d6438c6d184a453981244389514f54313717b21c1e54b11b14b29233e565715fce081e84c8f229456975655390c51822f44e8a14f451c1949b8bd1fc4e42906f17c17c4298a2741248e86729c29419452a3a5944eb225180c610a43ab22b68e8a355c09a4092914a214508ca1262784997a2e966578498bb1661324f44dcad9494e4488f20b35646b050a7a56d830c1a7ab38244b58b59595242cd371e45383d9631acce89393169d4b0b38790931ac289175cc194292af89e29cb313d58c645235842b21ac9eae61674f56305cc6b56427ab9a4e4742adb32cc91aae1632be2fe8ea96a1809224c4c4b32c6d493d52cac8b99631294f45f286296314acafaba8ae9591435240a42ac712e6b38a1949149135a9149166d189f8aa86b1c59114927a565510e29431946cd570f6244245734dc1371745687f554359420a108519457d572cc2d8ab17c871511591475452309214748d4b0a8ad6b19753061732c655cab10ebe85f4491712faa5a860963145594236a11e9189189b5acba96359c2e61dc438ce5d49e96704694ea384c8ab48c64813c9b2ec932541325d8ab0791476449e8ab891254bfac615e358359296cc0d6498ad3322ada315b246c189485789e8c52b45dae22929aa869798e1760bb264558e22ce28c156bf8af17cc92920691325d83d13a2bc950564c7254b388513a2bc438a329c2aca10bb063324539392626289c8558b3af28e8692f4df0c52c62f42acc115e09e4dc1ad7b13145ca30670ab29d2328614610e22e5189b0b65387b06907e5586b0254ad8c610cd197358c18e35a862ac9b83d855a5e4d8a706b13611c45ca710e5195e0f2284aa97a4881cc26c953043c8254792ac29c9113a2b20f23187b14321caf0578d615eae96707e2aca31752965ea3a2ae15e2ac95292292b185310e0a22546309b28c5454303ba8659cb18a32e6d184d95718150d372eccf)
(k 9 23 0x4e465171136ab96308f0c321c23ca31631d730c10e5cd952a656cb312a2ca1749c9bf28caf056a6e52c17640ace2f64dd1d272af861a5e8b84a92f4fc11c2ea8615b10e1749795a21229cab8b294aa185995b19c4245293d4e44a4498b394e2cd1d2e611e15a254234a756c5da2e2ce18d4754b2b223a538ac8a7095294ad1392b26289a8952ce2aeac9764f42865d9394bd3731c17713659d5515529c830594dc10650caf2ce28c4dcc112a15e3589b88714661a3a0d62549e93919c1360a326c99167275372aa13a478952eccf15f1664e42bc59832651d5b5355f2c613aaa93b14d67ca331e525753165cc1fc425472c246d67064c9d9275d4a312759c8f45c13c8b8c910626c12a9395616b59cbb11711759c6495927a5980feb38c99468b94b2b24f4a9a8ebf9431590de2b251ca995147459c8e94757c9194927a06b29c5fcad272325271232bc8b98e1860b594359c54d4b4746288cab22b2938b3aca638ac9274f4279170ba9f85184188ea7e58c9193929c5d8298bd95523652ca98aca3a23ca31591769988e9869b85653727a1ac5657f11d59d5f04a91d4dc9193d13759d7315916b56c09130ca989d18a538ab17aaaa4e0de4649b9492462465da866785e56714326c9e9592a65249395b37d31)))
(k 10 26 0x51c5998a2242cc872965b421d330a356c2ce41a8e28a4aa564bcbb19e0c928c4a9470bb6553745c325350a5aa29194f1810d22a2604a48649491a428d471714ac9ca2e4d4324a89632566548c9712ca4d5452468f8a7ab229ca188ca4e06494712a46454d334ac9b92f2ec678a88bb0a731c29c59c6f5512ecaa8391232bc990691841645d8511231e49d0952044dc538ab2564fc891172cc24c9b9928f823e5649d1063c88111f26418539137272a381e4554991915651f1062cca196d544bd47447d3d04192b08109913a29219967272be9760895244c88ea728f88f8ba23eb585985d99929240a6608726c579330bb28c639928b82ed171922f49f01468f99d28654c6f1265d84e9532bc50826c519766284751f67c4f827c64af25246289b4cd2f14e13f47c5d96148c2be91a7a8982ceb58b3a8e57c91a3a534a09272322ea28eb39132729593b27a54ca4a6227e0311914d40a7946ada6a8c97927e49491a566782ce5199eb29130872ae2aec3818c558ad16721cc516550cc70bb27c18e4944faca9193719e9784e4a314f234ac8c725e2cc9b91d26aa380c757456d5331454d434bc4f8a72be5b5291a911304947f17ab896315a2ed432ce15e8c8638b8a324984888c976678498a494609d465630c14cc0c1ae2bd95d26c8d27d2f05f15d554143675711452b41344485193aa483f96b15744ca1aba1361365d99e97abe17d1392c613e89abe2c68c8b89494cd2f5642f24f9732c6574958cf1550a333c21d4b26ebd84f8e2266bb8b3ad62f217d5ecb38a5b264cc9b4bc9f8a584e93933c274ab25e8c85795f326a1a3a11a2522929799324aa189f19ea3821caf05f2ac4dccf05786712e31d390af2b421491055a4a648288372ed2f05f09364ca70cf15a2ec24cc72523245394757c15e44c63a5e25ea3955564c509518e25659ca716744c30617a14644d8329227db516715e4aaf62920f614a678c107e31d5f1564a59d0ab13a27cad24a4d8234638ce98359c5183b8c733ca785192e4d8c614615a2f4af8978a35f457d7f1392acaf0af91a44c2b448b061562598e0914bc9587933c9498a13a29c9f92511e5244a4c750d2347c28c33c314c317151cafa9615556c0a51120cc4aab65c4c5524b6851d955e57517517b2bea591d276b086795f2fe2969aa664e4584628a7051d672ec5799f15b33c28e4dcbb15b26e67ada2ca3725f45117d1a44e4c93426294618a15e2cc9b85f4c529c3145397627c234d088133c59d6d28d7509b8caa56a3851c3498ab389b21c27c4aa669892925e09d2e6ad9912fe2549b88725e17d33c63ac610e52c9788d09b0ae18ca314514e102568af5f42b4ab18eaf85384a95f146192b39362485d56164c2d648caf9360a34bcab18e2f852ca488557c638cf15f2bd9716624610e998afa9609cb4a4396615e2ac166324971563263bab62544784d99e4dc5d4bd95f02757d074248de13a9196729c4e4488ad04b15eb38c917ca30a50de2cab18c94bc2cc34a9c9551762946494648ccea5262a3e16629c5ac2ea166b590212a4bd351835f425c3494613a37ab65d831c59aca272176ba94e2b49b92b0b2ace1765f456aea0debf851ad61762b52f56cc50a79460c108d314579461ac1acaa94aad856c9b0d623d2f12f4cccf16726626633d4b0c75cc5f4b58b595e33c594b59821745294615709d5245394613718427d6b21c52c6b08d0c55945686b102ba9668fa3213622427e4696613e305190959662445698a13e09f56c25e4f87b192af897af603a3787710e46929053abe13e0e97b64c2fa63c55ab68c89f98a5d8b385584089f15a5dafa17c7f03251f14e4d8b30e2167136af9765b42b51909494a59c3257d0a547c2525c4a98d6272cf91f1bc91854d39176b298a57848c2492926c5d8b68ad5f48c8248248de0de2f8aba466298e89a2e8491b))
(br 101
(k 9 22 0x5252f2522cc3f897afe23c4f92509196e938a9a3a4d49f829eaa8b754c5554726a5849285742853d26a5e8b11124952f0bb2662c49a8b325229d3f44409b12a49ca79474ac25424e958b72856114f4d494a2227e928c52924dc9899e26a33c5691d24629c9fa3e0cf27e2845691b2ee29c9f2be32e95957166067a564a51118a59430ca7aa64f4a4a4e12f4451326e19e8fa321364945695326a1864bc33d3516e54c59a3244caf04bd334fca983853f4e51312f59c4bcbb05b92f2769fa3227a9582564e44ad5928a9f9414f55f0266224b74f470a2646495a9e034d2f4cc9c8a744c44cbb232b286bcaea5e48d292a22562aa94a4e04f95a284aaa564e494a8e08a29c25e4ec9f9760ea539272542dc5394f24e50a4a8893723e6384f85d858a262f4568a712f26a9189aa564c53304bd6544c9598a24657833d2b262222a7ab618e4cc89a6e12b28c9788c812c26d952329790e1ec4998e19513e5785d8c51622b4c194e2624c826cad14e5e824cd31951fc2f4c528663a4623a24629cbd33c50c5e94126e31c8c8874fc708b347c46415a5e91918e54c2f48caca4d49288992548d2f19e4c49b96e0af2dc063aa69b95f0b72f5132464d46793f3143151f4a509)
(br 98
(br 133
(k 10 21 0x42429c598751712b4b70530870b317c2b44491e0f2ab8b14245782f8de2b64dc255334bc1025894e28629cb98a9a6e9c98e14327e4a93733c11e2c65fcb8ab6568890750a529c3793504484756c47906aa8539662be33e55caf95e9c83785996e4c44098128a2922b44a94a4d537083266106b38b396628c30d2f0b7224bb45c2c412a9e9735741d4ae8770b98929c8498ab16133cb1058ac26a43b8ae936a48b38cf1390072c55d3526645c5494f42dab9858a7a9498e2924e4871460c7193574aa9a92fa59d730ae8974e56109b525351731394f4b0931352514524a28d25e82945d96626240a322b22b20b29194331c2ecb305d9474d48705553525459a5228c2ecbd61c52aaa304254a33262aa4c5730a62e614644ac60ee48823ca518c20c51853922294b99360de1023d88f2c21dc9509b574569471472f4a31a303bb062045ea7241858d4b5ccaf17a20c28c6311eb194b16221c26a3b95e12e3249894725453864ae65581d48314659c584b38ba8a517a518518664b9760be6382588c84b8a54e45394659c272ba9472aa28eb3b220621469ca96272588a59920b125c47877224b304b9064d45288d2444089491925c44aea11a28ca38ad29c2aa4a96327e678b99553064dc9f89e10a14e6784492e272578a32c4232538409120a62c4529922aa67ace0ee2c22bc51d45254c08b3162a584088c9062b45e8ab4bc19e5888911a52c3192f1661ecc734d17020c912bca19470d24c4538b88b08792f426ccf5242965795912a59c53a7e2922ea52434634c5f2e6585596fc292c88a4ab24c4a29611595d41e458a7ebe83a9452865c4a3a5e292d483c937356149244cf0cf4fc2cd4714714e2b44895723434d7f59cc707517364c10e2244b6a42c45849519751c51c751bc25cb2ace29297820caf1361bc23c3794704b59c4496633c63ad6122122438448e20da2f46787716d51c790af4bc63afa149124a51831312bcbd9928ba120bd0ea9f8b3ab228c5d8832520772f5490a491231e6a452a7212e9497345c2ec519926fa3e0ad13a9f88482442dcad10645a5e4cc5397a27ea98a485aca70af1022745d891574bd47c29d2714937c20430a7e8c96b0a667cd49971360792923253f09ca7e0d25da322c631e4db2e13f304518be156d4845ae65b84e85b97606913a28c4896e2849b1bc1bcde9732d62455f17347c4fc5284788b2dc5251f2fe102af8c92b426c29a8c9491bc9b8ae8ca2f45589b95a9785d852d1921260cad1530ad1192046496625e3045251919454d7315d17354d831730a50ca8c8c29c84e4810814645184094a14a568b72e6195652bc1924d85d85514a9c9be08b28a3041b4c90951be23c8509d2045d96e47c2d8a10df28c558d313f2cc569128b8a98b715356426c2dc8907c2dd2703d0a747c6f92f12c2246f09191624e538c187915d2aa58cab91f4a45c5494f40d626d7165c23c5751f5cc52494a2e3062bc538438ca14d0906d2249106517f04895929d3d112091112195974253f04dc6d13f0f55d292478378a75ac2e22ad3d2924252f15d1554251f24e11a136d495311f15ecb840a4e23e2bca99275cc19454c9b2941946f11f12d170a72b21a4988b994a12cdf4e411a164e09492e28b82c97d11e594979494245fc538592a625a3213745c0875fc5587314c245091662349ea7e11e9385758f13f424b396b24e11e8b84785b5fc5e9160d62b223cd313642491829956978478258e626c9388d27a8f84d88f122538ac8b71025744dcb292f22e61c8b2460d65395e568378558870b31360f86f11abf8575392ce2fea191728a554a4a120de53846a3e04095a29c3889123c29d1f11a2feb98961366f8605090ab45d5313714e5248f8df4f4bb31d13)
(br 141
(k 6 19 0x928a345c54c3a85b51d492da494a18a792f2b24ed372be5b9351392aa50c9e99e1c29593123e1668c870a2629c57895)
(k 10 33 0x12911f0448fe1bc4b82fa4cc47ace29cbb1564e4578525672cd1f1391e48711f4a4358ad88b18621c8f98314e11f1dd372960d22725b96623e5e94608926c26d891395ccb092a0ee649790518b72241025d8d24e41668f85ba9633c53ca33842cc5194a8c8a58569661e4164b719e16651a4a23228c2946f91f2664b8d31562aa30ca99192f2232b29250a30a79463b8ad19226c4aab658c9996e13a26c5189526e47c928912c6678af11e9781064b85294926c3389122c5393711e2548f8418672cc5b4810a72b4649628b93112301453d4bc9187f14e7084e5234fc2f40b29c9365745e88d14a2748b2b6524488ad1925b88c9392042044644d9be234488a329e2b4bb089142295331332542ec5e852ab6bc840a3e23c37c8f8379764cca78c91062b4b31a62ac5948f95e23e464a745c2f44e52f23e2ec59a52898544112ada2611f2da9cae246456d4d0bb21c25547123232af95327630c989be22e5385891933d2b0678598a31631225ba922ca9c8a4a8e13953d2910e8b93f0b129c28d230b317a2ac538b147d35097a2649c47d2b0830b14bd19117232bb845d1f5ac44d5913d504af84199e22ea988ca9a384a386fa7625e1768c895226949310b693d2ce2445692b2624a51312a47ca4a465749a92531c2ba2b457c1142747916255cbd0ae918871561232d65ea8e2262553f47c47d370b6aba48d292a622c9d92523224605749b5e52f2a60f2b694144c9896e4d42dc2b4e12cc0bd57c438b31c251d1f28222c9a94e04b89d048a929790610e4d8a72f4a985ea7e2463b9372762ea949792aa4d45d519262494cf0ad93928a2f2a796111952456d252869780914fcb8af289877087112bf96d12554cb08a9a325556528257c9893719e2c256421d4912550c15ab8a323124e4528294cf2441629c97a0ee5685391a1565da462ce17f5852f0875255f15d0ea59c17691a924c54147c53c9b8b72e65049196d16b2464bd1f2a650c9fa52093246524b3897ab28f8a70d621c5b4b112f50417d291664dc9893351c11e0f64a8dd9628f97922695895a763844dd3531c1364a86d2c62cc2dca703f92e2bc15e25ad629d5b05d8832565f498ab64dc6f0791622cc58caa8b38a7aea9596b25ead9394d456ca58b89652c4cf1391652729a8bb2564c4a49822d655c598b28892c42554b1574bd3309d08729c21c2ec5689588315a25428c8921c1bcb10b1131167584aaa726492e294b305192e5d4ab99f32213c3c98329621c7702cc952664b97d09552cab0910752ea2349708d59c2ac770fe52c1bc58cc914e1fc1dd2314a519a609492a2442cc5d4bb2525192e12e0975b5912c4bd0538469925983a9764785982c91a1063b8488e096629669816d3928e4aca4a464a85d41bd4b192294b31561ec0a46310e12a418f213712a2b44913a26e5e88705e922da9190c90b22f443ace0ee2b46312b0ee60821c648950c64ac37a72192a78c1079294b328c2f4524a32c4af0b689111a27417c790ee26cbd14a6785683789515634c368bd25c678c94bc34c598b10b113148c751d560c5256b2fa4bc529a931d1f16b2e215eae89caae5140fe2ec4589cb065b85194eaa84584289115ea785b857992244ae89d0da4d8895b41bc13648822c3592a245390892eca7999139574b717f2cc1fcae9832622cc05ea992f29e4588d2bd6529229e29e5cd3909106b14c4d96e1534a4c697306b2dd911620ea539312562b4a497a2fa0c2b585182d95e5fc5d8ad48c4388f14a15eaa8468c61b4294539663251f0ba822d7553c295652bc5984b0488831845186309623c64aae5fcb5ab62d60bb2dd6508522497a662aa15553c55d6d5fc2dcb597314a468ae96b2da554a094529e5d41bca797f55c97aca2ca54c5d88f48c2cc5382d94a2b44b06714a4bc5556b56c55c979bd04d2d6d38bd4cc12c918538a52351f31d1345d09)))
(k 10 25 0x14214924a47ca388c94e26629c8fa122b49f4fc2ec6186791129c568bd4ac9b84fa4e37c1292751b13629c889092dc46c33c538c3465350c105296226c9c8bb2dc6184f827d292ec47897149284ad8c34641365894512909f2845d850a3230d4908b25e3c8524c11632dc6188f52ccf0b18a48591512243291652c3b99e2ca608c31490ee5d8bd58423e22c22ccf4645eaaa0972ec2dc3599e284518c34949884bcb70814648f89f17a568694d30e2274398c117620423c2ec9f30c252618b721c155224b115a458771312f41a62ec568c35fc5e94653a2e02c51f46d492ba4d46195327e4949d9371094748c88c94e44417655d1f01f9761e45e8c10ba2b54b13a0bb2244b8a115a5185d88c94627c9f94e16e12e2ed190bb4a40b61125088f1945e86913aa48a489a14a1744e8bd16e1355513913223e8c95a58a2e2226f9660a4a3e27cbd0564bb2f52f0bd49c0891acb724a0a547cbb0265252ec988b11252626091929c5e823d3f56c2925b9420bb47cad45c6f87084755d0b589e860a72a491d1128f94e2ba0b74e42f4bb29a474a708729a475331329f8bfaa6176afa165049388f86f09523217c988ad42447c7f11f4fcb58870894ccbf95f0bb2be47c8f1921392dd2908f95522429447c6f5848c85da7e1452f29f9290c12624786093f2a62a64fccbafe9c96e14912a448610d66485fc8b29634cad0bb0892055f42d1705d95714228c09534d090e156c810ba15a5884251f10a2eca51091a6b59290bb3251716b49c9e82328b87f14eb585d1924fc9e91d2a649cab05e8b14cc9f9272dcaf93e14f2ec938aba7e21c0332ed1757c45d5314f14f1922b4b091924a2751723a5b8930a70529451828c8afa522c45d95d0a78358b76a52927e67d550c9494464ad45c9f2164f5110be8be97a85884a920a742d6b23a59ca08b58bb1922ca309933062644693727e28caf8a5ad66989c982272648465390de524aa96114a538c98ab84c88f64c1d2ed0b1550bb4652902ed0b204529251424ea2e12927e4e452a322b4508d3444272849265780de8bab63845388896e47422e4f94123a13e16e5e8e12224e8a700eb065d84f9269985da3e6f96605892924a37d111764cca093723e53447d0923a38412a494a78ad1928f82ae69a3e848a709ca12325290bf8c92c45393929e19212a9caaa4951125603a2fa199768b85fc7f06f0be22c5791e54c15a17caf1624f42bc8b11228463c7f1172dc58412647aba5345b54315e266a584f56b5ecab82c5091324f5535fd371790ad10e2e221c990c667ca691eb383f82a9551532042322329ba72444671434c4649492242622ae2845baa644ac226212a449760ab0ce136648c397698aca0fe13211e8b847a124495a11d11923aa98a995aab8b6a8615aca8d591e2aa65d7f08e9421165683e2b2574b0a2229aa496214e22c568bb0568bb574874f53f09911709928a5756d2b21565895a674c888baf22d60ad2849928622e9f9675542ac156b2932989490d32622869ba124f42ec55867161474a747c22c1bd1714e4e49f93d49d0b2cc9192f31d13))))))
(br 113
(br 111
(k 10 24 0xb3a7617251ca18b393b5fc9f08113b5456313120d192aa4e413e2be5b8a715e2cc3caa225449cc30a32d49ea56286a08a10a108c912409421425290e142b88508a2073224630a5183424954ac4f89b2dc4acb2a4e51c28d3b09510252c4488333c28c5093726256429420c854f42a259d2b19e52d4713d142294448b18a110e1b49f4ec4ad272e405c8a22557109525c93a5651c679868880892e4bf0ea4ec54a622045549504a8bb28e554b9276689591a90a2abe4ec2eca994b53d3d2ae04a93d53cb95e42964ecb928a5645e45ca12aa84f4ac97229e849573442963595714e2ae554a797e1862563588497e54d471a30d6aca6217e93a221090af14aa7a222244f4d124e50c6e8f2918254ab85b92b4f4255230b8a7aac95b26e59d112329984ed1914213659937272172aa94f08ca965b855a46524a194524e35d2f151098a9650ca992f2244f44c56d16d524262a9b025084a8ab16e2cc154a126268824caf16b16b1c551c832562ecc300f94720c58c58cbb26650c3b92b2fa17ec790e26e2ec959565c80ca4fd472b2988c1839a8e61817d2e5474c52b2dc4fc618b296d2ce2bd2b156938988d085a906a38ac9475aca199e1762aeb19474bd1914a2c654c618930b963c2e45fa8e48c5284e82dc9525c234b9246408918e21725e43a8a50e2c885c85ca62b8835c5792a1e40e65b92e17255855a462cc48ca393a272679a284a3e0b91531651aeb199127249ca114a232c095118153d1f212505290af15949c29cd127a2549d85fa122924242fc51cac8b397e43a620d32fd5b11f212aa8284af1562fd3d0ad9474f4c319c4c5430578c34f4888388c30af2fc1425fa7298849d712224a8619ba3a8ac9230ac9574446888723e69ca68bd51c9c909047d4b554cf95b2be30e918278b38a9a3e16ac78ca0964599d0876dc57ca5a46a3a620bd2aa8f9a13221429c8812b63453f167050ada29654c284870a52fd312ae8f828d314fc9789505f892514508c336a172b3a7a1866e82f53156c4c4d1098aa66dc9a88b27e56cab8a72be4bd5558c424a2a520bf17a2bc61a3e131544b91311c4b887911f13152c979422b29e8d1524831091ba1ba524848d12544c46e94a2bc34488821c258850de698419521ac14a1524190e25c2c96e2ad672e412a5b8f21422e420c95292374c316a0a121c51407a41a9a096b885924e5c93b1a218b2e45296a2ac2d25c8a510e2ad5f0b90b912cbd0ea0b94c430829ab5a625b85e9a21ba2acb515f1a21a6439021d57513f16727e4191f05949c2944710957c5589397a2124b87560ca309508f14629c1cd6712e2229d85b90e5081064396e6e8d306105915f1cc319060b2b4841b4e0e618818c5d1a64ec4b0a10a71c565156262919721424ecd14f414e51c9393114a16ab38972842847913144428e88a1211f14a989272120832224e90e284890418459722bd3128aa897e95817e4493d47c25457827a978ee5b83c8b22925e88b28426cd135d0b)
(br 105
(br 139
(br 95
(k 9 22 0x2244ac095252529815149128414f62c95942674b90bb0a9b022ed4555429c2ec5094abc84f9662ae63c1cd9f0916041b48724e708304e103688605a29c8d12224e5181b4bb1224b97246452425635a324dc929790b50daaa84ac9d13e5549d9192cc70912051443294939670d4956349884e85553b28a53c2244ea62528aa9222aa70830448aca294949720ae4888d2e4a494f0aa1a4398871c22cc4f84494a3284c49d03b94e5ca7a0c14ec28cb92724a82e53d13d09527a5c976276c08469c24e44ad271552242d51963449c14293a7a13d5e450a564dc51d5512760449c95ac627e49d4f14f24e4f4b91492aa304369c2d18b204ad490da29c8949c1a45a85b2e2b886e33ea28b8a4eb69550bd1fc1fc275b51645c4a3a7a2f2929220912946505d93a1c45e90e9889392a24e4c519036a4e1fc2346596a2544890224a12a12a9394a60846c10e34a9e49cbb0594ac14d0b13109149ca30b50da4a49e86106d21c5194a0b24a97206d13e528a7146112489c23782c98112b0b21375ecabaaa5c84716607f12b24eb8912604609415242e42545ca563882aa5c8cb29c12e5c8449225b8b3091102518958448ca554b294a27c2e44889f0a50d42ed6d1c5314245249b94109e93a889310370e62e2ae89da7225c938aa96758c911711632464f84f96e2cc710a52e4dd)
(k 10 22 0x55409b305194eca78164c129e244af9412da848a7a4e0c2464488d614a508dd15505bd374ec9b13b0a125cb913b1721bc488cf58c33c4fa56374142a2836a6ea4833c37a329383f8538b227c59941424304488a886f2e450927282a782e4cf1ba19e8c9522aa04d515312720713220b71845d97212eb68448bb19253a62272bf8fe2622625b9ba2540fe46d491094cc272d597b32632cb995321651d5f1069b84b8a716e0fe2dc53afe51c41a3211b2e4b690906d4c52b08da56554a68a789986d1065b94f2165e5452660b953c7f46c5b4be84532c2668d8bb09732c2249998b2dd6f4c4065b3e514999129897f52429c5992a37414eb78ba93106d49c7088329a5ba3212e32c3688317a2ec1764b9362ac671bc262374372324ac2985e8dd384648aba121522544194a14946ca70a4976658989560dd4e44a9664f90eb392500ea9d94e1250fc9b15c136b58ee244528244448649722b8be0c915c7f2de19225c948a513b0c92e45e8fe4389f8b91224247b0262b58be1fc7b1372fe8589ba360f61fc871c22be9396e1122dc5a8bd1961128c89527c1369385b8854c48499e09f294938609c229a55420c106cf8e124e21cb71964485b84496a27e4e94e9884889b24e262849190ca30470a920cf1964d887256384a109389f2948489b2557502ad4912a14a8c93e63c2765c89107f3848487096ebf82cc9f2321725b90e0feaf83a93649c25412ea492b26620c4c44187528a5255f2e44f8de04a8de4d8e125258c9d92700b5fca7059aaa1429890924e67ace5184c46514e2842f43249714a29c9392526c0c9216988a767c9393b2e4708a285913a2142083045926c14aa2850a4e06a9d85b90248852ada0cf27649ca105924e5b9721723049d93924e5b42e4a90cf13e25c9b14a5992a0de05f4c4a28988971752664e4b31bc9d90a28aa78550a11ba4e85c8c917a2ac0985b17629e538a32a41bc1bcb924a2546e8a124428abf8a3070976ab9391924dc10a228574ec85823a663f8a994f02455f1bc3f94f4c4b982f97b1969983793949c708dd2165b8528c90bea629993b1562cc9f21c142988bd0dd0372f6276999361365195212a2486e8c226249c9d09b09b272508810fe2a83245d8dd2a426cb307114243ada27660813632c712ec6e82c92a28c508cf09b1ba28a5089524e5e81bd312dc49cc124428c1b88703733c3f84894e1bc1fc610aa9455acd8848ae208129c5916615f10b54c3244f5ac26c8316e49d310cf284850a70bea8e0be4bad6246a78b58cf4ec9398213628c4882f842a62538a119e0a317d3b09899e54a220a9445252e41424b8950b228a16ca71960b9214bb0fe28c12a538972442144a93e1824e85d88712e548214a713e5983889d0a1244608a893153c5c829cbb49c49d0b2dca50a124a4646e9c22e8ab82a47117628406eaf8532e49715f0dd2a4b70428be3089d05b8b9514ab88753c3b80c2648872149389b05196e408de1922ec2945c96e3f85b9c203b9364b84b942274528429562a42f8a79962f49105c9661724d8a30b92ac4acb733c6b4f446406094e14e40a3213e929361769ea761545549e92724449d4f11b0b527d4505457105a8bb2a25393655d1931a1694652705753b29d2511b4dc09b93eaaa7627627d2558c27a9d92553c1fc2844f84f966cf86b514a5027d2513d2143794a464b702a23056b0752cd3b342102a789da8a5f49b33c4f4a785551b26653853d5533c5d82beaab56b18515552f22ed2513d49c54d19014a428bb554408418b2538539426dc59821d194cc24a33c33d195549e8b31424da765c8b988112209e4f8539761665548712512521c8c88da4e13ea78b91425b85b85bd555ac4f99e1662d5393852f))
(br 133
(k 10 20 0x8508542444895097274494a505990a5e8438b92a4494670438129729287f1422544e8a5212488244a332c28e5187512258cb50baa560c157459a7a4dc57c57c4a982122978378a508f424c949498859d092e45753f12512f2e4b529c2e45a87114e2849e82d5370b351cab8888aaa7a1bca4a8a222928539224e4285630bc9664f49c9254ec1425a96b28a9f85aa4e978938cb16aae8929372622d5092bc4dc9594713d14925e1223698b4946ea4e4c426e9285e5674bcb90911024ac1144c4614944952706e578bf8b595e5249592328e23c4c49b92515e93a1228a2562562cc5798b4945bd3149c4f5291bc25e938518dd2d44bc5392b5ac4aa7e5b82c6708832769f92f08b0b5a7e17241870a5ea384086d0a720d550af19d1913f4c451cb394513b294578971163852b16f1471849182bcb34bc51d9709d13caf84e92e4ac9c8c694e9282d44b92284820c30972212448a1061252444458bc94e0d64c5250cf9554c484929574910989722045089e1251424887531a125554458d62cc971252f21252e45088b5546045094e0af494b51255744944d14b17a5356b0489674eca98b3295470af0972e45544b9494244953b4ac2bd394dc254304750c119c5a46d09d63430545137084912988b90e14946e96a14a224708518b54c41c53d0812542bca110924a5ca560e224a27a50a962d4538508b563452c2848b14e3283b85aa62378388a70874c4592120de0ac528a10a9a4a218195490be2c8972124489292a2525c8295253749149cbf13b07b18c4f527296146c08b70ae8af4dd6b12724a2d51b03188b4943b94b222478a588527624a93a5e16a9f8b5a520b72224f4b58dd12a48893a5208b24426a4a24e2bd2f58c58cb2a4a5b4a49792ce2925089531a4f4bf9571273749119c1270b924e9286f5c49127e2c64dcdd14b2c64fcb39274f48d9191d46ccab93b15752ca991b05ca2228415e928579462f69d92f2ba212408b72443852905b8ee2d51b09515e0d65c854902276508564af2224951b1c23aa6e2a6b185aa7eaa82d5271554dc9e8e115542424e84a4a2553902c85ac914c53f02e8a929c4a97227e5a857a4a17e2d49e8b949c24e224a34247085785c937424172ac8bf494874accf)
(k 9 27 0x20cbf1561c24f92510e708a519258c5c92528e5b897131087385570b505a86d4ecbf16e9f810e7096716a978de0a39025a85a93ebc84384aad6458a985e8a51662845ca76464a588b44413e8c888891272928444b1a8e9787f16e1dc2e49712f4fd4308c96e097445471571362544393e59c9fa6616e538a3899a6246405fa8e4bcab8cb2451114a928a927e2d4af0b715e1722dd3d2869189784396e9494f0b923210e538b9ae22bc9189789285392521c3d8930ce2d51914b504494af16e48d471314e46494f49c4441842f48b2322545c8a597e3856b1564bc5793b09f2d40cb17a48a225bca58831924e44fa4a09f444b724e574a792914e9b89c8489370832e46089b82fd372be2bd8328c538a396e0e24dd592464cca5a4a0bca6e1229289b8bf122448164598c29882e4a34ccdd4449489c85f848ab2304a5a4a1baa486e97628e5c96d2621762fd231929389394726e4aa12030a22555371114ec29d2f0b54fca78458a114e2bcbc9371524441cc5196a244ae94129e25e2453351c4445f88894652c97a4a16a2965c93126684852d111474252712f17e4f82745e8b51524f4dd08949539252254cf08704fcb551c5b965112424bf2a648c2fccf05f8b749ca30cf4dc4a93d15e4452b0ab8a4ab21822e4bf14914d2fd4f33c4942565f96e9384f84f89128e4e4b709f0872cccf4bc4ad3104f99e12b33d6b13113b49caa97e0af2e42765f8bcab26789b0bf2943042ccbf49c33c4e89714626c33cb738415e678e127d4705d83697e7085c96a26c5acaf2f20c90b7192c089b1765c8cf13e9982ceaa89f2bd3b0b549d2f46455ca392b28610e9b898a4e55417e9d82853b2bc17e4accf24650c9d85ad371922ed2f2e45752713b24e48c49cb74c4a74451b)))
(br 158
(k 0 0 0x0)
(br 132
(br 93
(k 10 25 0x6190e52d472a656d2714659c9894f2be50c9f8ab2524ec9989513e2bc2acbf1ae069ca70a74ec9489dace9f8b79c25f98728e4c4358b70c18a48b52b42fcb950c688af1ba1472fd312b2938494a39226045eca2a62384d748c0bf48ca19592d24ac928a349d110bf0ad4e46e8d12924cc3885bcbdb1a4ccbc8b68d72a457cd1292375750479460568f6598dd11e5f8c8ace938b79832922d4182a484a88f344388ad02695a11e4a94921d7522224e518dd2dc27c6b89717e09758ca309118228c5f967514244b51631ae99ad614d5145b57b0bd8bdabea6ace10ed689397b4e459d912220dd112b39b1081294688b395a10e48aea0fec182dc3f88f13e4389d2f6534b5a662d44ac17529d273665ac5b8d757c3069394d1aea993b12b58c4ac9f026ca71ae27c658b957d3315532e56d3f28c0de59d5f0d75bc938b396f5ecc18b50d70972e44f8cb28c5154f1ac27ebd85a88f49ca282e5271840f65a8a3594146938fe17b2340e2348a68eeb18889392ea1ba47a4eaf97e98a2e33a046aceba9592a6194870b72b24792528616ea585689d2866b8a093f2bc50cb317504aaa6534aa979316524a7ade29258d5909548c4e56714161c5b4b59891c22dab3a7e149322344c492554d27057a464fca796328657ca98ab24e2d60f2a5887131282af8558a7ad621c6e9892622be9294354c2be4a4af48cb70d135c2eaa996745d7b1fc11a45c438fe0dc1fca5abe0fe709432fc182182408e159c4e4408dd564c88554af8a92545c8939a2155224ad0ad48c6eaea0b72549c9363229282e2ba8d758cac96730e5042e4688b71c29f8b68cea5665caf95eb584f8b587f04b8cb1ae3f88f52c52cb3a720cb1fcbf9296dc52d9357c30d3f0d115a56425c9289d15a2bca48b189b102db92a36ec984a84aa4a4c4b68c48f29f85792913a4396e07b2944940dcd12dc569490dd2bc2ac752520ad2dc9b49c2fce16c4a18aa85acab1924e44a468ace1569392a12a3588b89c902438275712723852513937212ab589b644a189284795f2dca392305b90e4085b936192659430b708d53d6b52c22e40823ad65f83f89b35d7b2440972dcc893917e59c9f87f312b18316a3aea2fca099330eb68928dd17e938674b732661c9f96b4ac2be5b4938b596e2d645c7f58ca099370c5ac259472a62fc4d8d711a0d71fc51c4b1ba5b86e92938693a961ba554929492be2ccc9828e5cada554245251ba1972449396d5242dc5f9173425d4811271af57cd158c375410b316b6752b6345ad431b515645c4195f2a62c60f6a3842ad645c2ad53286c085b8bf296b384d996bd9460928dd27c7909f28c27c7f28603f93e5192e49c52c40824a9883f902448e11ac2b2929493445243f8d124a20ca9946374b70a4aea8b891834a2e15f45c7f08d244709272fcb504fab22bc2b222e4892b282cb97f10e2964fce3a9a04697f10eccb2e4adad15927e519432dc21c256153254a0a2e52d5f1c24b86715e19618129e32c955544ad4938e374b75d452c52c57cab1c22aabf9412dc8bb6e14b2ea2460cb5656b28652c9509f02c922254c6aa66649fa4a2922a6a58a9ab24384a946374b769c2ea2565048727c339231552928b84395ec384f8af97f2dc7085055f21c54ca4a2eb38d74cd1f)
(br 87
(k 10 24 0xb756404296e6885583f94f52d3135c3c8644c08c12825b92a9182355f2fc6785fa6e2464dc5f88d15253c12a95957136494a39235bd1126a17e4dc52d3107912a16a9889892217ec58b31469585fa469380e26e88712a344a793f564a593726a59c6ba664a40951725f85f95a2ba0bf5ed554a42fd3f14b146ab852c5546113a2ccbf0ea2b4aba222aa0b8a221a294aaa2745553152c5e55927e5ba6e1a25ac2aa344554b585fa4a2d5794dc989970aa8f267ade19eab86785fa6e2e4399465d52b14d03f06721c9d97e5d4aba8e0b489116aac8a314752d2529224a09525d5711e2525685f9460465a89597214652c2754909d4dc949a259860ca311e5d40bf274a32eaa495b62c5945c54b0a311e5f84d2ea18428c754c5271250b914724416e9badab89810b78ad494d12961a291851d255241223445caae594af8488d117e2cd470715149ca56172989ae8589f95f026cd1564a08dd1e4658bd8bd93959c6b8a08d11822825488d55ca395f25455c4697e1270dd5c57b06584196e4d9571595ac950dd28c4382542f64aab25d5712ac26cd754c4dc5342355909754d9714612a564bc9316242dca98cf246b384f8cc9312e2aa95315559d5f03f93616e4a84b99621cad1ae9982aec99a525cb78b7abe4cc518851935ec2e49994115a4c46e95215a9c8ab8ab11a374374b508f2fc55d670dd4e4234a349c6ec12e2a44096d254374ad2624e9a10dd8e2274a7aca12a0f22544d5d41346349713a438504dd09d524518c89a2bf851d3126619355d4915928e33d3f5e45246e8d14e44cc1653112a12e689413423744e8c25ba560d119c24c918ab2e4678bdafe12a6588f14618206f254753042889d0c25056d1022da988cf0b24685b4408ea2442d49d1374a4ad1ba09526c11ab69723446316d14d51c2f646ae213a9587f1ae38832c558fe4acdb82b93910e1862d8ab11a60c24471256ab85ca8e11e4b8c193653c33cd757c6441fc55c99986aa8cb19e17d5c4185293025c8948912b4a08598da9722b446a6213a2ba5c9ba5481d4b2aae0ea988a39722da568c192b3742d44eafe13aa6836a68467b06126b284b51c2d4c31569292949c1c4b68d116d3223755524a21c304488689562d46e812ac898155435860d4d2be4c54706b2b448d2b0d135c395e43744389a12b5e45e4d727249c46a9e0912b46b89292a3749d0254254915e4609372721c8dd684097254b68712620c12548d5e42ac59095344268989a11a29285c8d16d4a089d079374610baa722ae172c8997197344a7aaa1a25694d0e22aa12a489231ae51c51c0ec4faaac186b8e2bc9414a4b752c3042342acc30c12cc518cb1d4159644912742549b8a68bf2f652c59a8e0ee305390b32042fcd7494c086584e97e988634ab97b24430aaa2e21020de4b88d12a1597f28e1ae2ea28ea58812549596e28e244871712d46586b8cb10e49ca397e1062149589f956519720230630e43a9025c40e4710c69a127eb89792442de989274ac1344e9252aaab95a06f126a584294623c528a593a0791465aab216a9183792a21c2542c82dc790fe67451922272958d72acd142d1f)
(br 96
(k 9 18 0x4b828c4d96e2a4598c310e19c398959c13224ba3e11f2ea4b8a313f2fc25c99a568b8549372864fca70858cf5649181ccb714b1fc9f83b8950b721c9747c23ebc89509b12aac85e49510e4ac858410ee2cd830cf164a305183792a9394e2162545e425c7147c2544115f1340e42686119451c8f93f20c57c51c6d2f220d2b09fa9e2be9da465fa4a17e24a3385b84881c45994342d252fc9d05f91f12a4cc9b93a3585f90e0b314a29c951641cca30ca24645c8f8ab296216678eaa48678959474dcaa8938a345c26d6542c3392a2cc9589490e4b9230612ac07b216abace8b894a4e33c25c08125c678720945583791a5b84b89a12e122554b72829487552d1f051a2e5389b891a7e15625c0965187307e1dc469068f828d1f45c23e5b93b11628c670a30ab48c8b89fa169584fc910914a5272fcb9051abe12b49c234488830832ac8b8418c2518244a325c24e4cd29272594418958911065590e5b806b47d4b2dc8f04d93324e2ac2449710e8f91710613913a1949392221d370ab12e2d45c94b4accf08b96a53923025d1f216136252938ce11a9b96e12e47d17254d1)
(br 84
(k 10 23 0xa788faae1dc88895a2e4884451716d052c711c2504b717132d5747c5c4468cf5e4504b52b46b92e0ea33c29c504b522433d91043902bc8d709ba2e19111e32c911ae8f92a51811240844a822dc388e147c5380896455529e62cd08613028f9412546b85694145d3f0224c697912a8f95a2449491709491f245714cc33c5d452d4b21c9727e4885b946bc875579266cea3e0b747c67a56021d4b05b254971468fb2235c0a32457945c4081e8b5a2e23581055c3589490e704c69222d4c093f25c2ac6b98128c0ee5195745d6d11f1aea0858d1729e50c6793344435ca093330244447d1748cb914b04b89a5c49b85b8ab2e4252568e21224aa3e29c23d1749c06b8a72e46791a25649c8b93b25c2b4538d73245590e42c4585b867a4e2e21724382586709720c6483f8d22aa55820c4b8911564489d21cb707f10e4fa3e35c45a964fc056a2e35c939724b81695633cd08c911a0310fe59c1483527e14e27e4b82906a2358345c2ac67a3e35c7506910455416a5c8d71d46509d9721d44d85b9172ac8589394e2b447cb304ba2e6582e99e0772dc568cb20c0e6294b72342ea8b8cf08108133c498ab104b511f19107f5b4999b52dd4b1ae44842cb722e49c23e9b96d17223e558aaa164482ad1732c1a8410ca35c35ccf0972cc6128c23e35c998d691a620835649d8a30db96e09b99e5bd4b1b441a1624eaf85ba8e1464f94f27e26215a9389890e644b88388f21564a89988128c64421c5d0ab1924a922131186a585687156425d9114b51c9f15f0a34c4c89b71314cccf09383fa96448653851f0b710b2be9394e27e4cc25d311c2918d749432c1e41c42dd254cc4385b838966255271335e55927e08f9271fc398938832f248c3baae5b84b92226c1fc9f28a2629988b16a32d4b016cc90ba90e4c4ac96e09a59879141255272f2b3823e5b5410614c4708fe11227e12244ae29282d8bca6e50cb884e16e324951315142545c4891315152b28cdd)
(k 10 20 0x23e3247088108116623c3929394f2764b893a16678938cf04199e348e65141c28f8928cf09a2e5271fc2ac93a461562dc9f0cf24e1025b8e14dc03995a5b8b91c28fa66256458a08e11751fc47d3913333c42c918524670d10ad224b747c26cdd49c4dc554288d11568f8e12520fe4dc9f12737426e375272aa4a49599e0fe16e3744f141064428a18e69fa9624a49c569492823448b1e45391705b8dd47c529291250b749c0e62ca3e24c52a6202344b4c42887b51c4c4b714a8b88f849ca713e288a510a2828b9720dd0970692dc52a6224e59c510ad052a4e05a9595515a9889e12b4c54b10a449290c415a8b99219e3c85b88f9ba4ec6795b0469270892dc65a3e4ec2352b09d1ba52c4b99e12ca393713f49c4791223e2dc551722950b4c44ac4e43f8b593f16b2b4aa9651a5310ca2945ca2e13742c0cf494b311e1721a451ccf4c4a1a4e4cc1121ac2b4418d26787f0aa1944f8419ba2e41fc7547c0fca509727e4e425d3307312c9d853a4e4dc528b945d8120433c2dd252860728f88f12e2161310d267a2e22e4dc418398a54e4b7224648ad04296ebc817552d1f554ad93b26619e859272869488b91f2741720f639a3e4f859527023547225172f222e4e893a522ea9994329c2dc678128215272251726a09f94eb28929372766797942c1cc9d4acd11271a22b29294915a7094608208b059524b695508b5e4ad0ee49414a939ba27c4b9220fe22e1264583587b2520b25687714a9383488b8fe22c7324424ca30488631baa08b70d24b8186a584894729a9393b13b28c322a389316e4ba161662aa318a307e5351f0970970e622c4e92228d1712302345986d2b46925c4885b0de19c22e378fe12e24cc304b1261fca31053122430c24e569224946e8f226222c0ba988a70ee938569466a41488f8dd2622c898b4225c4ec5349392b15551c9d8aaa460675b49d1a4a088f92709625c678fe0fe24e0da9c88b13a3489745c24e51caaa6248ca585b4aa93f4c53956c89067ac651c9d8918c6bc8112938448ce20c1053f0b29889f0ca26227cb90b924411298b42b284b86751f11f33ca30cf24a9f84589748c8b82be06942ccf29a569172764e8410ca2e5270a38a38dd11a33c9d8d256c670dd27e1cc4e88d26a418398a32461728588b2b447c2b4bfa4e12c4b89299e45c7f22581204072b2929384bf)))))
(k 10 26 0x2dd4f0b912b17e52d4f1164ccb5848852cb92845f99e17e9d82dca130d370bc84a8c24e4b734433c6193b1472fd43444a48678bf4940b95b450c910af9729ba2232492a4e29e49c2e53713b1862e49515f5241bc928528a124eaf9461226789592509705924a3995d2e468d272761227097e19e14a5549392a494d145c0ea5144593922e2d4574c7a9e19e45d3b1c29b8aaa929785b8cf12b17e5c89147c22e52461852a760c30c65b47501725157913a214911d5491814ec9385accbaf21e8488b21451225c93b20d710b3943142489a224e514c90c34e5371270915ec5a817eb19721222546887549d670578ea59a3e0bf1862dd1f14e2869d85ecbf51416a3a9a10488a5a8e3a97e12c2c8c90c92dcc58a749c50c8f99e45d2542c4bc95897861a8e0af986b18a6a5e15f56547276418418b251430ca5a4e12757c2f457ca696b47c9ba8e9595e1862be0fe2d45653347c8311f0c323e57cb7a56a38959c22b252c2588fb06938399554bcb706105babe4bc458b524a93843a3e6489b89b88329c528a384b9065a91f24e28a49d2b13b24e92893852a4a648979c25f80f21358f159146bd8bda76a3850a4e1795142e47523e24a93825c9510e618594ac4d8e133d1903ca3e1672fc8730644498898abe26250d230268344288a96743c9125b86515a5fc2b623e3188b2b459877292b681bd6d2e4889792aa9784c51116b47c970872ce57c3c98602243288516a23e68a5ea484bd1f5b451828e21c4d2e4bf1470b52fd253842d4c32ae2549893e4ec4c45f94329c246988bf2bc4bc136279c21ac518950e69787090e5ac9584bce124a52895a8e12f10e51ce11962551f0ad8cb57d311332bc2ceaf925514b716d12f24a4397e08749c5c8f61a212f2e44e8978b197e1e4b52d24cc519c21512ce5b4a5abe988af28a4f8438bf1512d468a7604f92a13e55c938fe0952ceab96e0b9565330b72d51f30c2fc978938b328611c4193121cab89da8e24e5789f18653a322ae2be53c4b89f106089134c94c417a988ca13663c538988a7294525472e429c1bc972b40468f653a622dc57d250b396357c7093e2be29dbf0736bc5bc344b3a624944f8de2de20c4c4b963c17257c9f25629d7f28c49c2b44e84f912306274614c4708246b39721c256828aa7aa20731fd5f091ab6515271c298856aea3789583796d1c2c888606f2927093b2f253caab461c211a15a709720f60ad134b396d52527276c6860ce12da57d252fc1ac218c324e2565985f8b22144d92a06f2dc3287109f166274d114f2b46342e56d2fd2f45cbb)))))
(br 112
(br 111
(br 104
(k 10 24 0x2621262c2172b685f172cf8a94c4b104193aa8b326a51d1614e4ac96927e56c16e5649e8694cc4dcada725a427489172889272922c6162b8939048d394f45e93a0b12464ed3d56c4c51d1ae898554a19412a610ace8a993b2cead8998a8ace4d5770bd51c5c4aaa6258a1e26e1128ea1204b9622a425cb90ee0ee5b8408770b11fcb307f26c2cc2f4b70e651c25c4e9562a451d2312c0961fc4d05992e1fc6508913aaa8422c64ccc185faa616e44c5f8549561e8a6a5e07a9185e8e88e84d88e9265b8bba5e4fc2252316727ea388ea560b348c21cbd27467044a3a2269895927a152848b21332ad0f47c524c885251d47c2660a31dd5b27a4452f0a0ab6a98bb88124c5449f14917a5b85252f2d643ca69652a6444a8ad21112ad2b2242923028e94121e44443d5310f56c8933a4f4b6a8e15344c2a62ad1f0b95c4999474742744493d21e332a3a2229695a6223a4dc95856c9344c44c670cd95511f475b52b24442ae3793323e40a5e598ab91f2664f40eea98b133228c4096e4ac4bd4705749d232ec4e42c523053c98ada212b38be28e24d3735220c59d391a92129a816c4c9350baa8897b32116269392625c85b45c9625444eae20bb21c9785993a4dd4947434291ab232213a97851d2f266b389796a664c78ada7e25eb88b395531a5c559053d3359c874442722dcb388d20c4485653512f10eb397225e4d41dc1cdc72e65dd670871acbb15b26e085134b908b1dcb10b51722aaa889793a2b25b8b15c50f1711332a53d08d16d2642cc9d1520a90b127c8e96624c13e878b38be47cbb27a3b84986b0a9967594bb89d1774cc2a827a3e4f4bb0bb2c447d3121c2cc571090bb1722d4812624cc9ea6e27a26e498b31365ba266785c88705f02a86d4e45e8a91122c83d2922460994fcb38b243c4c4872e4a318712c2465188706b2f4549061591644184b2d40b22d53917a5249314721e14629a5c93124654cac93d07b2d467906126939560e224c21cbd13644c6702f859112a384b06e43cbb85186311d24c91a4e27e4ac5704fc36a724ac5911243c8708986b284672fc474939ae27252451c644535613261956718f16909a45832afa09d535672a2a48ab94754c49ca38b1674084aaa7a4489e85e94b47cc38d724e4ac87a620990b12da3684c93a4f5315c45cc59d1310e132408998ae23e9888f8ce678a995716d1dd232ed0b)
(k 9 22 0xb493f11f56445aa6085ad258a560b15a454d592f42262169f8bf1131532fcbd554664ab885a7e2dc4d19106a20ca584d4ac25651d6928a584ba9591022a59d04c48713e2dca69762945584692f42d55216da97a25c42cab1464fc698b725653855cbb14a6785d91d13e2aa25c5d9734bcce8a32cc6b842c8b0452f45297ea49120ea16617a9f85e8a52fc0ba14113d136a4b093f13e2d244c5289926c14a9796621c3582c8670492ccbf52411634c4d89f67c5d8858b75243c842cbf2645496710e959123280a713642ca919ea48bf1622625984dd2b44442c888d74fc8913f222b8a7a13e2262c29f97a2c451cbf1612dcce85a43297a6756708597a1125845ea229584cc959522dc5fa7a22609f54d3d13d4ac8f96624e13d27e2fd394bca892b28e0972565e89b1461512f4bf1ae2ad0b252a49420b54a49593913a2c4a4895b3a226c89472460bd139525133224ad1f4d4474a49610a48cfa62a38a9a6629a85822d1d49c29a45a1e21652a563069191f1771234ad111312564a48596d24e48ca491f26a9f84489993f594b79311628981761c90b59414e26a7e2aa2d2959126745646112b5b4988067a3a26b1ae6a922224d48e99d11f16aa4a5254806d2c49995154c204791468e847ca8a924cc102aaa269784e447d612928984bd1f5453524e07e948a8858a6a44d230b0a6a8889484f91f246224948b133d3f0369629584f897a7248ca8929256509662aa0a5a5647c87aa24fca72ca135256538c211f4749a9131ac0ca8891f4a4112959691475449484ac894c4a9a160850854c4a89354744485d21e26aac85907927cb10c89834745994b27e444b288ea3e256b39290948854755321eb69492f4b9))
(br 105
(br 132
(k 9 25 0x42c51ccf1a1087296679120b351cd084d9a14dd110cf0cf0b98a533c5ba5e5988f996a9809742c892fc4bd1f2f44bcb685bac22c212e5d887a16ae85756d24e13e574d496111292ab611f0b72c451c5b45b962294cf54c519130b12fcb3059aa654844aaa29e2c48898d2522eea18a30a72fc56d1321e0614a45484a51333c44444ccf2cc2cc878bf2ec1124f962aa84bccf25255ca395521e99a6a2de4cc8f96129619e5f833d470da43c33c9ca3eb6859a4a9595a09f2b414727c478971021ec85a3e15324a5891310e5b85697e598e217e0b32e626ca717e2945ea5e13e2fcb10a721651c4d88f85da5e19cbf2563885f96e1471529795725628e8f99e28e33ca789b051c998bb4942ec58a4e979664dc51c5c4588bb1a951d2f0d68f82ec51cb316224e2697329c65a1609f1628f97a33a33c9991312213e2f427d1f4bc23e5996342c1549388d2ecaa97e10b49ca994b26653c2c53723e958998244a70bb2fd270bf4ac9b89b99e9a912a4867829d3b2a62dca39161168e89c89b15a11308b17716d2f33c0b624ccf4cc4ccb705d98f2c6448398bb33c6bd390855dca6a1e4fa6a1829391f09f19e26ca789e25c4086f2ee23cab85894e29e5ba5e23a2dc5290e28c8989797e06d4bd270b12722b440ace12f33c5294742c23e58a5616e2fc93a7614f33c5d83b92f2661a5474d4b30bb05697e5885252f47c43c4d8b324e21c652165ea3211208712e5250b23e23e4bc43aa65e87f0a4a3e1fc4393e21628cb30b333cdd)
(br 136
(k 10 23 0x8c88788d2045694e0a743c9d0da10f2246e9760871944489989d204ba9590a14e44646d33c5a42b5332c2142124488bb5c4369652b2cc85a4ad05b89709d33cad8bb4bc0ca224a71962ec871461765fa3237535042a32112374215190a397629d3911928456a7e2c8644ad0da6649789a8224bf43c3691325e8c93d4a42b444c44c8913328c1764490e15a5f887a529f8988a14e55d04ccad172978a50a115a8785688912f2e53f133146928ada624f456c568494874fc27e55d6127e8794715ab39831774f4b693107b25eac94b4cc1b5a114b08f26e21c5c8a114e9fa2613d30c5a8bb26a27e5caea2c22c25695521e3582852f2aa8e99e0ad4bc15ab4a1e25e9faa65484c445a1623c5d84f8aba665444cd0b2fca5885a7a27246420d590989525c8bb08d97222d4b10b23a29cab8630ee2042b88cb425f84f899ace1b4929592960532e4a94fc1248c95917e59c418d626620d3d33c0c89525648733c33cbf27a5b82dc6b06794b27e19e54453ab254854a7a19e5b96921c29ca34dd2b01d42b4bf15255d3f26e25d0b13e2dc1294bcb72241ba4e8aaa6e9a810ea997712e2e444a5e0ad24a224bf0ee25d3f0da274549372ec51c4394e13e95810e8c9612aa979130890fe9b84a45a90e172224a51420b91b4a90574e42d45c8a12722089793a0665681b50b0a94f49995725e13a53897a8e1122848713916427a4bcad1722944e9762ea7e05c8ea5a83f9422ea2ec5689ba665489784e48c8f68993a09fa6e568dd17222650a6a2788c8a12fc2745485c88c96a284174c89590751a44cca12a42a53d21c5fa56679660bb1265bcae9472dc23254c6e8488bb9763045993b226948a32dd2f2564fc54c9f84b8b524c5997e1ba2b40f65f9260f617e464892da3052943c4a421489094a7e43c4297e0da5c8a942c26e2848c96e0711660da8c96e26d2f274bd05492e0a36249c93e1c425c9789f1820fe9fa323740ae15528c8360c1049897e0854c58b0ad59c1822d45989f0fe4193f0820c1032c894fc5fa8a2d43fb12c589f9314e40832d4b7ae216460a329e82ae3789f0fe9e89eaca0c11224088b2fc4f4836dc4c40911145bc9f92f2a41fd972242a465089574388d1a729e9991315a422498a324d5750bb86095225e59a7a2e42fd69544a70da12f17e2ee4f9394f451426e32c6191322459aee64c29c54a7a0dab68a52b42aa29cb696321ebb8bf0fe294b905f92e26a5a4a516664c97a32137584604bb8569529ea7e25e2aa4f8bf1722aa26865169464369829488c842a625d4304274bd0c22ee3043f8b30bd13a55c8c87f1821122ca7e2fd892721811c4b54f413f2253d12227c8789e96e548dd1312e4b48a585391327e9788c93f2fc22c368a92e44fcae8bd13e2fc8c8b74f5290d985c90e30d9309727a5fcb68a90bf2e49b90f13ebb897ad2a897610626c2968c94e13a9e88c9424944e5371252a45c82d5190449022e28c89c9661653d09d08120d691721394f44f4419021374bd4b5445acae848902a389c8c34d44f4a91252323682a52f4a45d04f96d24a2d83b8c62a227c9e88a22c408b31725f836818d4b22c2857526e1dc1142d97e12e5d4a91ac4e4aa85482baba9f8b5a6e26eb389b92958c4dc5a89ea7e2a5610b89395753b07f1362241125993a2144883f96520454a961190b35c45c8bb2c6a59291b51333d17)
(br 140
(br 139
(k 10 24 0xa48c33322f427c5382fd490b1296b6a8e5553f17764c17e17e3b89c96259c94a8e1125e84b90225eb7ad20bf252b4aca1122f44b91325e19151d3f0a3a6a2f50f2ca64cbb03b8bf28e17652a9212e2944c9022f50b13f05d8894fc5287f2fd1f03097e17ecc8b29462d258a6219e27c5b89710e16e16e294678c329c27ccb18f5b44d8a116d12b5542dc588cb2b42dca32cc0c230c89104450224ad16e176208991621744518f1a44d8a11340892cc450de0372c497867a2628cad0742cc4f4771c416e9e90f0b729c0c4b117608a679161472246593f2ee33c224c309f2c42249b0b72842ec619320e244c51c892cd491290cf0d222c4a4772b45085993f0ad33d470891421dd1f4d41861ac518832b428c5b93e05d2cc358a51cc2dcbb10e25c226568830e22945d86b14621c9b12f43c16e4bc8914a25c188690c333c224bb1661045143f8e2214a710f15a47c2f88712e1125b851d691c4cb12f0972cc518ad0cf2dca120427c59825e4f99643c891360b5b624b93f284bd2742fa9fad653c9914a5fc215310bf23a1912feb49495ac4ec878c8ad6b896207f27c37b3e28ca585accfae21fcc099929251451a4a59c1bc9a9752965245a54709713e51c891472941164b84b96617a4f8a52ed2904fa8e1463b87f10e4e85144a54712f2ec51c4493ab485a4b19629896e28a1629889f1572fe5d56909f5dd6504b9622d65193f24a19129e5fc5ac612c4a593e59c27c2b4a396e13a5e89784b95a5d8a497294ade0a51765843b89f2ea5f8a7a5e17e162c98830f632c64d2f13e5986b0972dc2fcbe8b72ea1ad3147c2c40814fc4b8a3264429691472d225c989722c45297e0971a44bcb91132644e8a52cc25c5d99617e12e588ee09912e55cbb0972c45189d0bf4bc870a314722425cb113a5e84c8a543d0b0bb14a1061064d84f9661946448908b5fc2e29da4a2d2a485f2c416e1746909a13cb914b1760615a4b31735245b8b944c20c16c8b16e25c6b03b9321324584492e1664f8a502688b2a68592907e47cb92fccf1b408b14626c4f9292fc7b0bf4d427d4706d0d426a51c5d97e8783d88628e1629890e13a5b8988be16e27e4094e0651292e4a71362643682fc4393d29c5a4308a12720b4b11764f89d102528568a390b1cc1592912949c29c610a714a5d82ed4727c0fe1ecbf47c1c42b513274b305d03da261ac3f9320ee274c316e0c3204a10ad2e4588598509025f84188992f2962cc9d0e65384e94a0e629c55d4716e162528bb13a4585f8b10bf13a9793e6796a10b23e5f85b8970b71621624f88512e22ca705ba264485dc5a93e1bc59a5e0ee2cca30a30520fc27c7111f2dc4b8a52fd4912914713e0650e2379622744284b8855ac2fd7d16311652a924d8b586f12e43c9785d1462dcbd0428751461b452a925c827a44c89146418bf10b2e4134aa8c9ace2749e8624beaae2e893a5e276898ae14e32831a5ca161368fa3a25e28a4e53d14617e17e2ec678ea224b393d13aa384bc4d14a28c4b85f92f2150b02258116e294bf13a5bd1f52425cbd204c1)
(k 10 21 0x13b13310b5bc5da1e53ca384cd35055d474d54b0a7a96b29932de42c09a27a762ce9c99e15333c9c887ade2ec5691d2dc27e9da4e16259c9384eccf18f2dc539252929391b2f64ccb117659c8f94b51c878a310e13929649c51ae22ee51c5389d4cc9482dab88369629d89d22621ccf0b89294ec6d09728e9997e1392c4b518621e5d89d087a525385ac1346d4ec8999ecc8a3a924f412726610443c992044a4a3a922c243d710851825894e25c1844288111e1022144782c9766085f18625c2148915a5f821c4b97e18f2fc0e25889b0bf4a45b196a385f82ec9b2eea3a662746d08f14d29c604448a727252c3090e14e4e84094225ccf4bc69ca38cb47d3f01fc894bc5187b12e21c5893f08943c1470a747d3f29e59c4b8bba665f8588c31761fca68a310e9789d11f11b44c5182f97e5b88f82945b981224a71a532c0c4b12d223e9c8448a70b12944e9768790a0ad91232cbb2ee4a4498b700c91221432cb70b752c4b96216e4e85b8cb16217e4b95a36809b2264c9125d8a509b112588971860971122049d2b4224a714267843c49b021b44e853a9614e59c2b5470a121c4e99e0a54bcb70b125e33ca689d47c102328a397e5d96a9a93e2ce12e51cb112914a0972c49d11f1352664e93d0594a447c5a4b107a23e24a924e52f2dc4bc474b729c2dc1424ea8e47d2702e93529cb508114749c4bca389496e1744090b47cb398211f2dd2b060a5e21c2c50b0da4d53f01b44f89726425e38902294568872ec0592d53f0e247d0b0568ee1322d84d8d25880eca48c14bc9d9532164ac42c4b8870ee4f4a487106d4953f0568da8f91210b1fca12fc51c3382e812c992246916e20422ca513e09297e25e5897711c4fc5716e44cad23e15a2265d8991dc0b62245d16729e8983b8820c4a582b52f1a41dc899624e84d8a50ba44c204872e420c53d130b74bc5889ab6250851c5d22627e59c772ae1490ee164752520b21dc612fc2741a48b1425384089d0812b53d09a942474872d4cf2cc1b40da0c4b128a13f0b14bccb43c26c492264f4518a127c43826a2d25891f22435aaa1365c822494b62498a30a342c2161cc5c865a3e4ccad0932163a8850458891cc9383893621410b2e4ad25cb109488f95a44844a161a885a4a3693d2fc25c2a66597625e4a5270248931b45da3e4f4b700a4932162ec1a48f2b44088506a4f45504f47b24c4f86d13621e28e142189692fcb116e2cc5d96a21e0be24e599312565b88f84b10643c8916d16f43c4193d2844d93a25e23e5b89b304bd))
(k 9 19 0x132524d08bf09596623e292256aba8e8b8bd2c42cc2bab480fe678b34a4b721610a25c3f94517a8f8b895d5f42cc8116b102bba2e1622fd2b1392ee12f4e4cf2d256d3505b8ca0d209d5dcb506516e549661622fc1d10b0aa1fc4d04d09f16e0bf1951f11b4bda11271455b1172b616a5986a11725c2565fa1622e89ad20ca13495a9a1622dc5982a29aa2e5a85993a22c1341ac6509d4d42095209d45c478b3152a389b92667a9213a13a1472c444d1f26e33c49524274879b50ca28c45c8989a5485908b90a4c8a391f16e54cba854a962fc164b14e53128417a19e555172a446ca296e51c2dc37ad25dc2cd6b45ca688791710b1a42cd2f097166aa97a948b4a564d4664991a911755458ae217a21e5497111b56c8fa820598bb8b733c9ba2625ca8a6a13e2ae28c264b52cc2d694859aa24d440ad21764882dccf2a44dc5449119e2a42fd0b09947c9745c4a4a98858949668b97a17e13219eb4a2e95ac216128e9a81dcb7a2616e598a90cf25c54cb79755a42d25b8a90b526a5c45499e0f62885897125e488c98cf25d6d45c16629cab9274d55b29a9c8d08548a32d226435a2e54c1b4bf2560a89472e22dd17664ae93917a58a6256829c0cac68a7aa251c8599ea490f16918214b20493a92554bf42c2fd47097aee2dd1f0b74a425ca91691ec0a4ac664cbf2165548b26e10b31a358bf52c26d1333c67c8d85d91f64c619ad15298a2e24e1820cf1765f91621d1711726254a5612945c46c9490e42c45c5b93506529d1302851714e9790b5442525394659851c991360ea26409c26ca38851bc28cb715a4596b45c10e51ccf15a2845196b1262dc53a56226166215174d425d552c411725cb110b0379628b90f1b45482fd0f24c43cb72f4b9))))
(br 132
(br 93
(br 110
(k 0 0 0x0)
(br 104
(k 10 22 0x6f09351c4084387707707f21cb5ace49d5b0c30894bc59d47534193474b5ace2669792e059a96438b15f423cb7863d371774cc4cd6f25c5a56512713716f5a420d7f25d471371532ba4d4b392ea788ea3e19147c89a460861624a44cd4724649c9704d09992310e4884d152ce91209bb42b48b4a52b7844919594302919652968f81c49712213348c8913613e2446449b8bd2256915a6289193304ba66b485bd1f296a491964c24651cb11534a45dd650a91222f4135b522426649c970791330b4309122d2b298a2fa5e01d214214910972b42896509a02449708c8517c244890ad2325ea9a5b93f11d08e9224482ac4d9120b1224790c22e88108916227c4b90a1621264b8a2a462045987a1121949f8390c2634b28351544cc4cc93136268a491a25228e858b692e4bc24d2307224610a4b96214721625e13e3c89a59897594b50a388927c4981992248c5982145f28c2149b0891462ac348b32468e8309231343c84497d07125c458308332cc8d314bf08718625e54c6193e44c4dd3311317e2acc514f1832b24fcb38a39624bd3733a20c2aa5b92f11ebf85ba262aa122106174b711e27d691522f44e81ac8993e21c5f98a1062691d6444bc5880c6258875ac135590a351c4091127c0b48e8bd23d5b224146558870b388756d530a9ab261851c64ca3ab62f9972c20c29b88728697851947186d9841a9e2dc2ce979472b25cd271530118e22a6a798b0be32c2dc835ac9989a8628a330ca7894a4e0ca2f48713329e278aa9625fd37091205691530ad946559730634cc418519862ea5acc997f2c218ca98c321c28c644b12dc4dd2f5dc9743c49c9b90b14748c2248e8a6a4e48c85a5e2ca18a5b55b0c5246b09494fcd71131614cca590b16728e1dc4b8b74bc51d550ada8e87852c9d2aa2c53704d14511343c20d332743f8568d2155275990ad09a2fc2a90210f2743f94503f9750794cc19c5b60c2a952448548792d43902caeaa69692b22ea2e85356917554cd293f585291330ae1964e86a08a1336756117e2ce4eb6a15a97ad22fc5a51329625e585bd27e25e5ac9d16106a8eb222c206b23a1dc354a4390ae82e95a164564b091354c9f8854a41e41dc571962529986ad082e859d292b58d09d05d10e2755512f05d21c5f91313a0e9121332a42349f1562aa4e8051330d48989786b2961968995a3084e855431b3a6345d524911610a693f28e9bb6a2965359d17508793a33a48ac28982cebf93a8c82682886a0ba5886903511a134588450891743495206a48a920b70ce3062e90e11aac86b08d2fc2742e962aa85ec97a6e2043089d16226652c8f86144c8c8a39a30d646421d551624195a2784cd4914947ca390f14720c22447885ad69b8ac8834442745895a23e595394ac08f23a488169120f44093e0930ba489550ee558b3079129584978612a44d454aca134077584a92340fe0ab17491266448b55244a44a5672fa2a68796f1670870cd550722043095a0c28c827d673262b48c84192e09721454afa2aa8796232815c2b533226de8410410cab28de89a0e42d6488deb1a1e44296518409f97f1a4498b50c22ac5d05a25e14a521e4a4ad21611e4214104610721e4192964e81134a44a4ad0d6605d90226347644d09d52419072184b295208516a23a34969064568651692742b49c96b152de9620b308316c1b88f274a2889a1e1dc3486501193a1942c90a04ea3a2d84da6643ca904d133234408fe11d0ca9484b90a634214b10f22044e84d2d4510ac94b1629b89ba1610e2ea89a1e26e8e9231ae1374a54712922648d4f1452661fc8786909d2b51115b0b52fca58b72925d56b01dcbf96526aa9a1e53c43dbf0baaf65b8adb26514b7885a9228e5dc6b89f4cc6a417d932cc54c59a9621e56d3f09110b5dc4389716e35c8b4bda15b4cf)
(k 10 22 0x5549d1a92e64d4a392714329c27c9784993333c32cb76746b9524fc47c9f80e93723e1ae47d6b674bfa5613a598b08b98da90b08747c20493a5eb094e4d429d2b11611316219316d2f2a44f8a3a56214cf024c51a8e4f810e1988b154b32fc2e65492b2dc6b89a0a30cc11a49d671235f4a90cf23e3a8599820662a4550be8751025391e19e9589716e2446b86a2665e82a83f82693e1669997e2664586099e2a44886786791f16622c4709f19c4389726c266548ba13e6584b97a0bf13c5e84dca91742a448a2617e23850d7b17ea584090e538ca16e49c33d231ae11e27e4d92b09199e4dc8892f2244bd27097a7e8785396e35ca901dc3299e9f88721602688919c2fc775bc43a5e22242c7106711217e4393f0e28f85f833d2f10e3291e1129b83f8b7a5e9384492e23e216898a4a5e4aca72cc2461525945aa5e51495851d2f222878a329c4d826d8314e5b8b12f443c2d6b095912e0ea599a91615245285389b0792cc4d0c22c414e9f8264a4a3e49cb30a9a7e658b085a28a4ccbd04c9334fd9722428e8794913610251d1f16e2c4714bc5ac684104b882d4b3122a49430a3a7e998ca27e388234815b451d1f4bc4fd5d2fc43c67a564fa4a08890b25e49c879520ea5756f0ee9f81fc4dd1317e4bccf08b141152898cb2b62569ba7e25e4e92712e598b38c6a7e9485dc4dd5b33c518286449472a53f1625a45f94d08f952918a512e1470b11d411858a6e6789fa3e28e59c5f83390e23c4f0cf4ac4592712e59aaa058afa132185672cc6b8b708726e10e4989b85f89790e4c8b0a6615d3f0a921c5985f926268b111e20d2b04983490e5489b087274418c605b2cd5d0a90b216614a6a04f1a44384e9522c4770999520931d4b50c2408d0894a7e4ac9133c0c25991625d6d12f089097ad248cb758458421c911462c497091a52c8843a1e2ccbd12319e2564bcb30449521326782785bd2f2ba5f89315d48c9b89724e5991f4fc21e62c56d332240c28fb422ccbd0bd0bd166308ae8aa0c4b1494ad0a713a51cb59592da6cca98c31462da29d3319626c51c5f99e4fa7e53449d1d016ca98cf2ea998978e25341344e88f16914e448591495342fccf51c33ca38a756c136678ca4f8ad4d45345393f0448b14fc30cc143c0ca53a4e24a5b8ad2f428e978b390e16d332a38438b227e8591d147524958979472569a89a93f10b5ac2d65a85a94a28e998439024d52f59ccf043a5e4b8a304088d2244aca51822d4224b107125644cad2fc4bc71d4729c13e4fc4796f2ca5391f2d64ad272cd1903786723e5f93712349c27e146468872fc9996f26e17e8fa1610ea98930a70bf5248f88c8a2978524bf2a64b84ac51d331334bcbf0bf1fc4b8b721e35c8b095a4e4bc9b8b721e9a80fe25e1fc4f25659899a7e8f844a261ac51824a95a8e2ac4642d697ae210a558a3a925753f2fc1224fc4fc6114949c5597e4dd3508909125c25c4f22647c26cc12dc2d6b3830c4d2d69793722627e29e9484ba664646449b9191835dcbaa8e9a89b98222295a1e4f8a48575612320b4a5e4d53314952c524a59452a6b792e4ac8984ba4e11d51c54d3348c2d24b93e2468f96e23e49ca70a756c2a68f96625e50c92892a3e9f82eeb696928c5dd2f0a7b229f8979120a395b24e978a325d1912544d0f2f4c5)))
(k 10 23 0x4ac49cb30958e22cc2cd292fc1621261332c53f27c5997e15a93813e5fa6a5b8568bf16e8fa320650b10b119453a7e244568a4933216958812fc3a8b74942c22789d88b252a59390b31130498fe59824c9d0750e65990225cad05d22c2fc164b30812b44b89d1628ca7e08b09a1fc4089d2cc58a920ca19127c4b95512256a6a04d22c3a8a58ca17e5689d1622152b33c4acd7025d6d2c425c26c998a392724c3d96209a2c45712f21e35858a3e0d621e5187b16609a49a1616514a8589716e24c43cb11fc43c978b6a7e58443c89a3e2ce85a525f89d0b712627c0e42da2b8498da269372929f81cc56a7e4e84189b86b25e2fd2925c20c8e8d709713aa584293f13a4f8ab2c414b0e61949f14a2683916f19952d2904bd291fcad1292144a421cad25c1cca588712e2b49d0ab12e4a439962222204498b312e2945897e9984e839a262144b8b110e13725c4685896311a2048993e12e4384b93a4182c47710e17c4f91609a4dc8996e12e1345897e8799e688097ada5891f34485832a925f8a704097e928ab0bf2cc5b97a25621c4b9ba24a10e14325e44844aaa4943d8225492cd270929124b897844a7e4a4a329c4a48f96e11f25cad87f27e42cd10224d0913132539654fc47d2909794e3289490b34441a1e1492aa4fc9aa4e4942b5330a709389792ea491224a9f99711d53c21648ca9a7e25c9795a24a2b45896e8f89f92917a187584b396d56c8f89fa4a878938c895909d2949fa1e08913a94887a6e49c4993e1292dc9709f23a2cc4990b12f2dc91a3e6899627e524a994b37427e9794b0a4936588b325613f4ccad88725c4f8670e61ac8983d8299331164d87f2c425c4bc9132c32c8995612e5ba922464945252b23a5989185894925644d250822b2ba91d55489053a5e42d0f12515b4bc6344395b44caa8438438438fe16106744c732d456d2f13732d3f0d48e6555354cc2c25a8b69555645ad1324a26a658ad9354bd0f0b51869589493f10e4b95a27e2969782b48708752c358cb06d1e45892e1492b64dd4b0b11294bd3f094a7e858fe27e2c44ec45a8e27e3f8e601e8fe4ac22c672cc1e49b9961624d8598e611232c5b92e10e10e4b9552b5330b703f93b4fcad13327c9ca260ee4746592f04d2aa588a993f2764d45ba261371ec1b51325e5684bccb1552b53343cd108712e10e8794b374cf1ae54833c2c430c99a5e538a322429c28ea489b224478ab00c697a6627244c9791115d51cb198a5f82fd47266558aea5247c2fc1cc62a4a26c9b83ba2623c3148793329c44c25d1f52430c40a326793e9f83796e0cf09b51d25112584d704594b0b2538b0853a321714949f16224642c8f8e21164cc938a721647c2163689f5c4205550817048908b5744748589fa8e0a313e2dc589169391f524bf09d893845a7e47d492fc21649cab94f19e51cbf26eae82924f885a4e1c419c939560c624e5196e1225384d8a3294bf5c42e28794915d292678538e64dc5196213b19e15d2fcb72a6445650938b122d4723e3b98a08b2c4a91860679472a6629912c242c449166ba5625e0928ce28caa87312e1943fa921129986125224c22c4f89707a5889c81dc6509cae651c3987f134264690daa495d09f22409aa486d0671c48fa5604f8a35c43f83d0c43691a6283686293f4bc40849a168c97e12944ca704acb12fc0a3a929397e20c4b9121d45489d2a65b96604294e2252f22628c4d97a374c1))
(br 135
(br 136
(k 10 20 0x14e31431517125266959290c542cbf0da05c9069784bc214bf4fc9f0998812fd2b33c42c494cf1595b49888f2a45e8dd10b04393e17a9492b07345c0fe529a22526197e2524e8458bd152344b71561524646e84fd33266b09523753f0b91b48eace20c870d65d42a44ea5e0b904d2844a4ad0f24f81b4872a4ba8dd4d427c1ec4590e0bc8597e10a09d26e4fa5e1acb182a487564564458f210e4b8ac89713a22c2e86b0792dc7b05f1725f81943d95721c25cbf1cc22c97956688419930f658c61a2e67829cbf1ba3444e853a522dca32d46585c92b2ba49412b27cb915a06d1065689f9332e492952438dd16e33c4184290e234a90cf2d42d4970870871349f1652b44fd293443444b868a7e224528dd08f2b4608820d121c569312a224a4644293113e0a38f26892b5544cca7224658dd2f42a423c568b92663748714a10e4b8224a929c5d0cf17102321c959a21ba10e68aa62aaba8d613327253ca8a5626e5dca79510b914e23c569554fc2b4bd1baac825d692ee53c958a54d45848c88311e4c4ae8a70892e46eaea30616ead93f09993e274ba89897726ac793f51c2249893f256618448baa7e859a2518344ab048a7e0914fd770a7a7e4b8a713f21c5652b0891a23153527c25d0b2fc224298c137616b53c56c53c2e44b88f1192255b14a438c160c5f86cd751cc4a4ad856c9760c14a3997ebb94612e61a2e27e58450d9913f2b20c0a7e25c6095b1855313533256db32ca8c8ccaba49456c9b92511215b60c61ac20c5554928ee2ae2a6ada328b8a98438a722e2b53f09f09f2da55d1919e9a84f9355dc8b13f11722429467829cad4fd6105c9064d49f8ad0ad475552a43144d427e214519355a4c50a92b5550ad5b4565251825e8dd05f8be06e4b93313f16127e42c2a64b906b493321c2245a5b350c54ca18961571772f4ac91d2da4396118362d5b13328667842c2d655d696445c96d55445ccf10b5841e44ea320bdb52b284b90b19eb89170bd54d3730cd14bcbb)
(k 10 26 0x8b94211611e28c2765195328e8b83d9161464ba1629a4c4a393e27e4ac4cc1ed293449290b22e5885ba3e30c27c949265f8ab08316e10e272a689d27c12e2751710e564b389320450c5cd1722c47c8b91317220c45cbf142a98898d68138c321c1cd45604dd89d29a13e4b9934d4053a7245b061325f967266564c9a5608a0a114a9a92911a438bf08722c2c42348725c0f24f8589131dc9d09d08b13a3b8b712e1a4ab03395620d0b344cf0bf0bf14e20c7b2de0b23692710b16245c518a726a2ca2492e12e4e8858ca13e688ab0972dcbd0cb0812e429c4bcb92d4428b893a0b21c44a4b919921ca79131134943280ca97b5e6284b996368a2a9a15328659c30879534528b151c9491f08729a679721721864b8e22dad091313a29e6584cd1329c65c5f868d9101e58d5b4b951c898a394e17224c998bf47c51ccb4fc10e368bf13a27e89844c8529cc54d44bca79130b5a9a9a85ad674fc20ca30b727e6584fd4723c0ea10e4289793a9f94e09354c8992f26a569312f415ab392f42c3664584f9692669a82e49f33d2b0a30e625e5f84cd2f2525aca986191305191e3152f17e43851d2f23e55c948ee2f89992f15916215954d2912f51d8b2e22ce938a3a9e10e54c14c4b071172618298a32d45ad4f4fc2f456cc515a2c41b5290979024ead24b8a184388f17d0b03b88b132d98b712e2264e89788d13a51456d4312e26a515471452b2ab8a9a2625e9485696e4381349d30ccf1874c4d10b7098a9ead95317e4bc16b24aa39672ea0d6a9ec192928e59c6cda351497ab642c9594604790e204831394bc5f9930a62ce4bcd18abb064aca35a428a3192f12c1450ad274409a50b2a8a5a5572e2c1ab64e42ae4c56b24a53cb295551c95a4e14a14535a5d49c8da5f8b125e4d456ca3a6220c731530a305b442aa6d09954bc58ab653ccb853d5b63428c58b4614a28d291a3162a3a7e12b28c4a52f30c102618b133d172ec11742c8f817a4ba324c44c8ad0a72e49cab622ec9845d191322e5770a30a14c42c497344bf26a2ac45c8c88b8bf22c20ca1087048906284b70a12fc274284652c4274899566883b88317e0ee568b92623ae5093e1524999e232a68aa8a9865861a8e2f4ab91326e504a8a6ab48438b114610e252ae96d314465350c511923e32c6642e5693149ba6a56c9f25c23e4c85b0cb4649b99e1611722c42b433d61225352a442c589754c428c29c631533143145c94714634293851b26c19770a716e0ad56ca30872e428c979354642991228e28c21ca086f56c730b90548a721cad17e34639a6208f60c18b224a729e2e4629930b154c28c8f0bd25c870e60b0a6ac19535dc8307333c14625c4a52f5a4628cf30d17064491554a7945129544a082d68ba52b08bf13206e21cb91431524bc5b851c996442dc9ba521992a4584b91414a51312f06121ca19991431cc61aaa36630c5dd2f0a925289ada678a185188b94766421d5d60c1476646d16aba85fb72988372a8ab61912c4ae96d31a09128c6f4a44c843b320a32e6948993025c4306c8a822aa28e9490629e99aee29e0914a45c9355dc56d27186b0810ecc9722745fa624b8b682fd6d33c2ba5c46d1715d460cb88a91024ea6219e978b0867a6289a720795545d49791355ca296729e2ae5545ad4516d4e428d311555c460c5e96d54d5b0b6a8e9aa326884bc554b4a32a9a9a5da3a12b17e2163691630c46412f4cc95861a8e47c8ea322dc679022a49f2e206288929c06354c5da3228cb497e2c5c10832e22c5311316b435a988831b428c27c2fc3494630d1d2e420c4792f16254833ca94a46e84082f99e30d2545c013c7130d1913144c588dd29c928b72f4c1))
(k 10 26 0x29212f524918cf0ca5b456a2e2e451ca99172d24dc33d410ad96d51c59cb7a6e67559020ca31344685d0aa1221235b5511b410495a8e09b1b4c50912d54903c96a16e488b49631a49ba7a68816a688c51961d4970752ce5e85e8b592e1860bd44d4d0ea9784ba9e12f5352909792ea396e2b29585e83c8cc92b17a4fa3e22c8916326a1a22d52f256c9828c9712f12f1b4d11124acbf071d6d30623ea692b32655d35294186d585193564430cd12522fc52ad20de15b14d2ae5fa8e2e654cada5e64d1f15324cb30a3a9216a29251c6d1942744f32e25e6889714d2dc332b6aae28e344458b763c136a9957186b892b1450330c625e5992b21c4b8b70b355c51c22d6d0fe25c3b9490b747c5b45b8f20da5c93613e619134d4cf0b594712e949711862cc4f89797a4ad274646e93109116719e5691726a634be95d04a49719e568b394f22e4889d0f202e49b1b54531a448dc89a28a4c89394f6d42e52b54450d810b95c42cc18f4bd4f26a5c94718d5049c8a78c3136b48bf25c139344b327c95a2e2522b4b705caa29188ba6e35c574116aea2e1320c24e8913021e46354126e22e9c9a21512d45c93e1225452b15125e31aa0ae21ae2d2568b925e5c49b8b4a2e55ca90978b356c30c52d475053533d6d08913a25e4d459859a2e48c6bada6289c89929a48c19458812f51cad8ca24d8d1965442d29581a49b45c53ccb2c46d19d2564889d00ea2e4acc505b98a16eab9452f4196a8865a8e4a4ad95244832619e1264f89a2f4548da1461a8c52244e8b52cc22c629ae18f11733c33d470b34dc19e4d88ba9e978b4a4e5cc2044d428ccb2d64f94d2465f8da19e2fc322368b351d2b14d0cf1532fc51a2e428a8867a52548d72e433c2d445cab99e58845ccf4bc60c979812fa58c8ba8e19e9b8a8a4e25e634408548d627c204b51225b867a2625e06d25d172464dca308935c15618d2da55db52964c945252089634b116a3689391724431a918a399e4bc6518a5f9a2a48ba8bb858a9e14630658ab633cbaa2e15b17533d1755c2d26796b22e28d3713722699a628e80d15c49aa6e48cb72fe53c4595d05493d2da2b4918a518a26a8c8dd2dd2f1660439729588c88926e97895aba152569311ba0d619317c458b71e426e3ca56688a29571022a42255d11929e99a7a1374f4a7a266782449f0891a2678a3a5625e5997e2da28e56cb489d3449e8dd1664c495aa613d1714dc97844ad2689ae13d1770d148d4f15b5c42451326a1368c8dd2dc988aca6e4acbd012e34ada2da2cca90ad4e4948688e20a2a5e734c6ada28cb9112368344b3186c5825d6d5d45bd310a29121645755b0bd4dc6347126255c5a8c5a72272688a94f42724a46b8bf2b40ccd10ad27256cab9513129e87915c05b90e369235b422c5ba7a29421c4f52f2246b81464bada5c93120c17a4a53d1352e4c898a3751744435a8c8a0a5612b26eb6aba0628890372e4cf166959670b95744b8bf09f4bd110b935c2fc33a2a5313122e4892721640d712e2fd3d2ec67a22194628b48e215294a2e04d24e4bca685b88b96627c2cc8110a628598e209a498314939665b4b11174acbf2622e43142248b97e12e24e27c6292f2fcb69661129880a3135172fcb915208b8972249b2dcbb05da3e1474a4ab97e22c19497a4e8c82241a897858a2e2696d0ee0e65f85f8b94ac27cc5474cf52447c45c2928ca5e49c2cc5ba3e1128e9765e8dd3042561348b12647c25c8c8ee48c2ec2c5172825444c919151232d6949304408b317a2a525)))))
(br 101
(k 0 0 0x0)
(br 146
(k 0 0 0x0)
(br 111
(br 110
(k 9 22 0x9fa325249188c98aa190f26a45cc326e18a0b103b97112a58aa28c853a7a524a084656705557157d3d15249d312cc3129895148c1629c8a909d5951704a98aa3828c5988712a62a12958ba9174cc5893d14e1fc6792f2e4b39690b91629c8a893353cac85c93d2ce5a4aca7642413a9589e97224c679860b94aca98c519e5e44cd3b18698858a321334ac9a85c98a4ec9e8cf4dc2565c9350310da64a968882ca4f5112665994909b0952cc26e588834651713f53c4fd4324626616b54d3726253ca1a1e4249a9a61792e420458a323242c4a92b2192a08c70c912b08b2ccb1059858ade8b89596e2de63830c58aded58888b9232c18648b92ee28c6182c4b32dc324c71ac2dc9794113a3fae211916e4ac579624a831c5893616259952232254889122225642e4b319222e548c70c7464c54f411152c9da7a4989d92b09f1613251726a2c25c4b91715644dc95a629984484c89a93d2a62228b9629c9630c32e42724c4b920c8799e8982ce2a53104e9928894e0c75c430c1425891610244a221024c8555112e427a5c8b14c44449504a89887a514a313120c2e48b2c254829c2548359c31c64835a221526285489d4c422cb928c0d6518b930d094ac2c422c638224c73244ac6704a98e3a8459068885a9528982552b4d50b)
(br 107
(k 9 23 0x524988ad9312649e8558a722615e4c87922e31c31c712e23249e95142c23ea494229a163286a698f0ee2b65655352412aa99791b95f4c095954d1f08359caf90f15328e938212a38c2b884c85e4bb14e448848ab43d434c42b6b184d9768b893ad21632e654cbc9714c4289172921ed3d09f15e1495ac978498b7062a923dab6594475411694f4a313d31e0b69789f2d6538a4856d49212629160ad96e27cc50a98af0d649a3e9882f84c4a71b45f86293d132578a115311614ead8f614e2dc8916a858146a4b3218ac08a48990b76055b0c22160f6ad893ab2b4829c8942428c20d0b15e1462dc9513298976898973442ca23e564538b713e4482ec49a929e84fa12688950e21a947ca107513d47c5389e96e9884493a4e4b3252027485a124ca2647ca79612a24f49489f87b284c305949e9a22d25d90b44c2be3148593d25e51c649373456724e1a28b9392529d85a40429765189514e4fc849a2ad8a115322e9e879050a7a64a2643d11)
(br 137
(br 104
(br 152
(k 9 23 0x1610930af96a67a9622c4d84cd1d116bb85085a8cf474b10b891d21e564ab92b2929989b96eb5859ca499e16a5b8bf2ec19e47422299ad6419771422fcc51332cea688785496a52450a820a3176af8418bb33d5b0b893944553088971296525331713365249f89fab616aa599e222b585ba9a0b233c4acb59591328ea8209d0a5abe1374cd6b20d1921e1bc57ca129a222a093ebc88e88e8894cc5d9532e24ac0b157cbb56c27cc521e9d815320c3785cabe2bc5f97624c93ab608314d55c2597718e2be87ab649cc548c33c4fd532d62ec9392b07312308715e58c8c9422fc5a8bb0b954d1157c2be50a7625648d4107343d3d05a852cbf24c2faa989513214e2a5672e25d8aca4616e4da3a23a878a147c534173285532c2534aca7258ca58a985a9612de5e4b6850ad2c38204a156d392925645b2c62a68e88e8b952d3f04e4b12bc5a8272519422584d8ce378b8843aa619eac9060832565aace08328c25614e4188724e144a32d42bc8b19eaf82be448832f2b389313a26c5e54912754cbb19d053a965d93d17d4e44753f0595c51f11d043ab22b28ea7e11d4fca9ac60bd54d2714912721cbb05d04906d2645089d4e57104e90e2dc8312713954ca696f4ac0ba2c836a3a106448348ce16a24e2744c8a7224bb57cbf1612564745d8958bb2fc4f48348d0b)
(br 185
(k 9 16 0xa691d4ac48caf18eab9770a9a469392f16959c2fc5382a69198a10249d0b0a74ecaf04113d514a107319e1ec4d45f11d5c44f8831ac0d6578d20af4d4a591d27e8f9260af0fc4e45f846a56139276629928589c99e59c54d1f21e848272534a48bf1129592f5e4b90cf0834ac468358a932433d0f1260d658a5645c998f63da6645ca108b9422d89f8a0a569d853ace0b62563d8b39234ec27691ad6474c50afa4647448d1713d27c6b04690f4ec45d5b33c73159099a56ad93912b4fcb4841aca0f69e816e29cc524e4e55b13e5bd2309f27618aad99e5781ecc905ad0f1cd3931652d1f1230b11acb395b06a0b23687f29a27243d1f06b224b928c42c56c62a462468f89301316a0bf56c859692466285189f1ac2928596559c48d1f1cc2be4f42f4c548c18a5f8c9266a6897b1647c47d6715b464af093026484a6a2d48cace2ce2c85aa3e3988c95e67852455d795349789f27a13e2348c90f09aace9b92733c5351f13b56c2725dcacaf2444ce95313d23e35a465c9762a65248888baca2a60de20c1bd2b0464b1164628f68b84f4a12a63157114f4ed5b08918a464ce8da59c4d42c91d1812b2514515650a34ccc512f13916462a161651b45aace0d25848c94128a50a9a0979175345357126a9ca3e0f622e5084ed3314b2765b85bab628a3798a1322c4bb92f4f44ec9d0c50c54ec9307b2765384ed3359c2969ca3e9f82c85b89384f0ee5d89f172468c509918a8e845c5b89c89e8c813d1927a4f96d2823c91f33c9b)
(br 64
(k 9 17 0x2da2b28c9172222d24e5230b18c94bc595170c50f61721ecc901ad493248908d2765985185c8f624c4396a5d844a1e4449c8e617c15eb691731413a2a89312ab0824c7322e848b68d22ca5ca460c910621c449761112124d4a197691887a5e24ca705b91726ca156c5a445d39044a2e48c5986498a22e5084aca144484ab618a45c8ea3258827c8d08356c2d218ab2a728c85b5392d456c468b68b306a674328c51e57104d96629222e2cc628439262e44d906adac624659c62839a6a878ce8a311717241841ace16e468b3a1e11917259859a1e0b32f45c9432341725996ab29762c61269c845c888b39069c85252f2964ec889768c943056d392cd2304f9194ec8d09f246628628a1ace54c4e53543d6f33c5840f6b69920a593a8b85999e106978c526ea4843d6147422459d5944456c4fc5da2e0934fd3b07b5dc1420f25184b0b518424caf5b44acda90f1761a88b8ca314b3026c9f2cc4ed1d17643d2f0bb0b31e42ec8321e50ccf4653313514d2242ecb327e33c39a648275394d5610af0649369c90914911a112649230b30ca849768b823549192ce8325494742ec45c9a89a8aa6548ea72565910a7a6a87a3e27e2da0f65a45245f2b22e44ed614fcc91492d44740d2ad834ad2125490c55944fca48c55648911d09a1723295912a3154d14916a6782e5672da315110831920829c8a485c5392ca9fada50815e9f8519725b4958a197654d3948c2345256728611a8f99d0ce99247d3f16733c50d6d16127e4ad234250b)
(br 53
(k 10 25 0x117216324464c50830b92dc232ad8b72ec11728cb95dc2be9a90e22e4d857a8222e59d1113327a9d91d13e11756c4748f946192af88342c1dc931ec42c4ecb5963145276b39770a0ab6ab94f1ec9ead243c45c4ac53c831ec1bc498661762390f17c4cc8f93d02dcb390e4251716b4bc4588b86f26c9d90f56c4985253909b28c26d2b23a8591223e1323148f97618c4f89ca7a29cd185196522e23428c83062a2e43ca7ab655d2b21622c49a4607328c2ecb2a6a08d59491a2e0a59468b8bc94f59c83123314176a594f18a4bc3ba921469e89ea860992ec87a3e13e474b892616a8582354b1412ec9b33c1360e64fa7a19e41858a1209a5789583992f464c513d43c8e845c8d1232d48485f1361363787b2ec66c45c20d1157c45c5f21e4bc4994b4cc25e4da3e13210f134cf1591324459d0cf22445c9595912f5c53d1114cc2564691d21e5c44c9650ca22c4f48329c0de5d90f47c464b12e4b305d8cf29e1ed4123e4cc33684a9a52cb084bccf12f534b4a720bb2244e4cf23a18a4586293e50499a921924753b0a30893248e93344452456c2ed4911d24d2f15b266314b3a9a1674bd410b92dc4753b0e623a889661494749c93b139444b4b46026899134b933c1351f192468390cf1844e821ccf20c588468be4cc33c5d8831614ec8e89f1ec4e4a113b43d3503425d912ad91f1662668e8a491133d990a48831ec5248923a68c4254d0c9292cc93542c5044255b14242c8fa464f42f2918a585ba8221ca48629114ed5b15b14148d3d0b328260d3329a1664cc4e96b2769a91d0bca4626c51844a4e85a5626642c224b912b1063488f8f61928e89c95e12b52c3385a889142a69870b64d8448449364f56913b13d26c8e93312331428d0b17c20c6485195e3682645bab647c9d8c914d1b49993d13301d16e4243793b56c8923204eb1647d5b2d42345a8691a913b2cead9722bc7b0c594156c525790da48d692ec27c2664f49d20c4489d88493a56c8d14223a8f8b10a9314b30b313926c3286f16320c25456c919490f62729d91a246b784196a4f44e51f2ec2351923a67a2eda82852b2e25249396714e31c4485c8a78891724180ee64abe3689d8f62b6c38ada9623a8789e8de22e4ad2311719e18e878be23e1928588597233c63a1206f19e5b92312b2464ed1714e5794618a2c667839a7247448c878c54ec4584689952c64d2b09c99e43c20cb918aad828457a662665a8c504d234a702696d1e4509620834bc8b87321e4ac4ad234f443c39a3e5983788306948c9316f06f0cf27d4b18e19c9581e4cf18ec388594b0de6487326d9f)
(k 9 22 0xc90cf314b291f28c4ac19c48cc51ecad8b114e2764989e92323a458cf14d11648c67a165786490f1122344b045863a562468bada1269d91f09ea5648c8c891a22a280b488ada8585988799e47d1d08916229a2649d87b3148c91f11d33c691cc0f6192475672868592319e12b29c5896614617e85a3e5c82e48912b2cc42d5b25e5dc52ccf15b119172678891695b4285110c52cc1322c8a68ce20c414e4224979173249b02f9462fc3b87f14e14148c5395e4244ec28d232e413928d2320c42c9b08d1092724192316a0e68799e22e48c4ac2d4cf2469c891a122b60c519e51a462e5112924483789f01bd772921743393664d171392dc4190f2562329d826d814d464d1d08b48c2763f99329223a1e826d17276a292312b26aad88b86f46473037a3229c4e4cf2925c85c8c5424b304c8592fc224c913f28431c9589910b1ec9a8588628f642c9ea2e14e9d810a8898a2824d499844a2e508508a218a4c850a762164744f93b266b3a7e15b4e51f26c29c444a118a9181648333c16a6790f11d42c648264cf04199e4449d16213216a679122b6918adb162f24450b16413e4191d0bf4e4246a09093245059d141212c88398bf0d209d896ad99d3242f26490a88891a1e12b595190a0ab6a498a4f40be2dd3913943c6494947c6642824391714127a4185121e9c9492321322162b86f10e649425181a5790438992244249598a2dc9d89194e958771ec2758b16d54c2254926a0649122cace13b22446953292c0a82464b09390b948c6d13518a1468b84618a2c2524890d55b18711c9e84c88493548d1f1091411af4e4918b21368f89c96a4448c99e5d84f418a33d1726a30299af226a3c84c95e302a4a822b60f227caf13533c4d48b8e69c89ca3a2722da67473292b088b90f1062d4b09b92e433ca48be83793a3142e8b145c4e51d4642f44e89d9352c42c4b9424b36d455)))))
(br 98
(k 10 25 0x16e29cb7989216959592765c4b393f0d3475310ada568787930245c1649588112b0751a69193b1274ac438b72ee57c8b10a24c22cc713f34d0b2ce988378a6a6259c97a1e27a8b8792c41d448c4aa5643c4f82f25eae64f44d9672e22e22549e8bc94a32291a2e5a41ecb88b894d1369889f0b145c9da565c92f2844bc4f4a10a50b714a1369894285a922e2604878a50538c748d310a11e44e5492b25485352b23aa08a08a08a5042a8216e34c81224de92345c4f4a49715a42761b43d845d41295a737a27a9198112b594a90515795344ad3f1625542468b93f25e9e836899a5eb889eade292b4897aca4f8a48979232a5591572165c453c9589fada548859772aa53491a2e0a52a53d0a1256a489e93e9c99213231c192ac9622720cf60420cb9204302a59372ae5249e97727227267b223249fa2e2dea68698879629d8d0a5627e684ac9692ce644a4a3a0548b11a44ccb92042e5810d30b11521e4428b28b11a48113f325171490649028b82d0d22889583493f1172e4812b23082cc2564093b17e9fa668eae217d22407e172bb8f636244844b028b9421714fc9d9812f25644ecaf99e98a322164bc9f88b97e0959552b28c8f219ca993b1260ce8592304592342c97917126294c913e3424bc49a1e05ea4650ca796919eb291f2be2aa9d9592b62e28592f34cb106a5230e2224648588891b434dc112322e5488b92a5256d50431c5f4878a931233d2312347c8c8d327698a1226215b112508aa98e53c9e8ac85898e5f9650bf0bf56cb354c8c8d319214e1d44f84d85492f1a64244dab62a6a590b20c56c146548d315e184750752f45145393917a31c830c71044e4551391a420cb91312764f840889294a10b30b146454a3a0cf4f52314f1334640b2548a52721a45ca7a29ebc8893241d421c5e912474b88c91425fa7e1862b64ccbd1990458c65489197aaf829d231d452c870c35c42e4528a909b1ec164528af13e31c4d91613929e3d93714f4fca309b16e28c8909d8929194212322c6385e9464ecb11190b312a5884aa462aa5c5091865f8858504aa93d22d3b0b957c14a5cae22cc1124397a4dcd302948b27ecc9192aa07b56c26d3f5c42b62bc4393f29c52952053a463d9711061524ed0b10e2dc5a49f1122c99295840854a7a112508bf16517e324bb15534c2ca508ab94b2aa698c9112bb8aa82954b0ae9ea7e0a593e2ed774cc139594b10d62ee9989d1911332465c90920c2c4bf2cc0f617da914a173645231553020c8912418750d25492b1628c8554b95e45f84d8b11528485288917948cc956c27a52cb10d32e4515192b62a4cf45d11)
(br 95
(k 9 19 0x1172124e4369552922224d46392a2cc154890a98f6424498b94c445ca4a3224618ea98599234ac18e8892b1724649508c9621550fc5d92a0952ecb9282324192888cca324ea2e1172ec9f93116e1424649893a5057109d524284324555175cc59a5e9e812a919762f4498b729c0b923caa8b327a5d8a159422e8c9860b12621325da3226e16630d174ac285492820b3146af8ad8bb45c4c571059a5645d3f4442e535192998648528b118e18e50a2e09c9625c8c31425649f9532921c46392a1170b90592847b2929c97a12a59812648c5c8bd2c55329298a3e13918e224590ea13d4ac0ea224871a634e4e4950960de4c84dafa2ec52a4e1165e84a96e95a6213123a438751314acb885c4872ecc72c45553522e0a1444225310369614e49182c91d2f452a6a139222538be91114d14a4442c53116a2ca4e1114fc9896e958b080fc2a8b258a2e564b904c95f4ac8b86d2b2648604a108931a4f49c96107f17a50972a484e52b25e57c2545e9311129f85882ed712e51706857d2b244a922be45cc94250b)
(k 10 24 0x21e2849ca5659ca989b095942564139262588a711250a7a2ed11013650a7a2d4538bb13116a5285d95e889520989a65899e11d43c4d893264a48a4858a2e0a71365082a839ae257cb127624c989590a11361e4448a94453d0a90a92ecaf0b89426182c45da2e5149895909e9a62851111130ca6af20930991548128a32a624afa7a4c4ac94d0bb4ed6f0a902c4bb15e8b8c356c50aca4744ac1628896e25e4d82856513e5c48885b839a8a2da698552c456cbb45c4fc5d84daaa43d3b04284c97a399114744c45d91114e24caf0af2a424c2548b9522aa43ca11174443f98699845c4fc2c9a6588c315e0b11815c51727e4c826cb147426d310b11a61945a85891231c61a2229aa499e8c8132132594cf205191622920bd584a48a5162504cf22225489095a4698a1202254d5244c92f2e248c2dd3116243d0927a2851f1171176349e9792e2021691b165dc6793f2aa19257aca12322eb288fa3a254aa91226a13547d2308f9066788fa3a31ab7842d7d2244d55b15b15547c9f85e99eb28c2b085489510b5944d96f2e68b833d17584538b3a3e408184b29029a82d4da912a485ac950d256c64af25c581029c6109a3247b27e12a4ad230c883f8a7166bc89b4d40c2a685ba464fd170b35251f28425414e48c7f27e4aca985292342ca14f4134978978bca2e0ba1b55547c0ee2ec5b8af256698a1254164134d305d8b24a88b9928582bc8b92a2f4878791352a64fc5389f17a2bd6133c1162d62dc52a2e14a9794202caae555171126990f2469e9629c8b093d1c42a615534ca98c917a5885e8b09812ca9a9712049ea72095161554c88c9204bc93d3129f8715644cc142135490509529fa1616e5988ea7627c11d34c13d29c73112af8af96a17d2852742d2b21e2ee0a74f485a5655c8f8cf1532f493a469882c4cf0b147459c9d96b2fa0b35842c59516e5ac2557d2e2046976408830bb1845b96b192c6ab632a5c4711428b83253f17a1552c2524bb27e284b89770bb19227cb145c053ae29faaa564bb96113f4acda8bb9128e89fa629985f4554194aa976276b5902102388b714216e58a2e2f56505ac2ec4f8b72cd711523251714e4ecac85da92224679314f51910b1191842b65551717a29c9799d0daa2ea4935033cd8aaab2ae236245c449b5292192c6a16408918918891768f93b19231a0bb45d6511757c56d531171231128fa9a2ee9d9021062ce5bc0388303a2dc879026785f51f2e24ec4f8e229c14420c29c31641a5634d6512a1342c85f5652ec0651ec8d09a33d8d20455c6993f2e22ec8b87918448c9f8a53250b5841b411695864a2eaa89f17a23e4a827cc96745c47917917ac889aa1e19e8c96217a25691a628484a8a72562565497106310e4ac9d89f12b2c4448954f45e8324b114a9a84aaa609a4f4a28952725551702ca7a29c7f13d1555dc2c49f8c32cc58d230b156d6508b9772e2be8330aaa2e2c62bec992f12f4ecb34f45dc1929d9534ac6192f04688116a5993b1862c24797d08b554bca2e03daaa958a525e54c9890e13d45d7156c0de1ecb886d2c2ad89514a9a97609f09a5e53509b214528699621664493d13d5c420c9504d0a72249e9712a4464b8859ac25e44645aaaa29620c478bb26c2965d9a627aa2a2e16634cbd33c12a08321cc195f1712629dab62aec9a565dc918cf25e11e08d12b21c8b0894ec2d51d29c5889519e324618b2a6a9f83c84ac830e422c892f50b444b9))))
(br 104
(br 133
(k 10 22 0x4e459c41a22041a2243c93ace27e5d51d21eb394924e33c5796a24e508418222af93f28d671672ac3192705ad4759d0f68c58c509262b226414621cb51565c88893628533059d0f2d59329c15b2ac10e4496a284284af29c8f07b54c91863810655ace524918a129c5655321eb98132a395620c17229c5d48484497233c8359c59cb143c2ac21d475242d5530a496a59d3f1424f491a8614910654c3d95b4e420da705185d69c27436a724d810687b4e4fc5cd392865250916a32a1262ec52cac9365cc0c64dace8e8339532ce938a4a1243c8913912a27e20c8892721e448444879272242246d27e264ab1532861762e9a7063224b110f0aa1124c84c87a23a43c6d28c4fc93843a1e264850a31365a97213950c998a185f51c8885189c9769387b16a5785c82f88e19c6385da4e9197e0d618a4d967069058aa25f4b910e27288912306444b1a7e1560b62ac7b2bc1ac59c81043a2236a9f9551112e4a39461624457313918c28e88aa62daa4a4e17254449d3953412c544b3a8e5c454561032ace2a4ba96e1b4408205834fc88a3a17255d230870b50ad9111465349b1622ac89246a384d98e2a287927043b0e2ec538c705890ea38548b50b51464488326c14455a4e16a28e4446556b29a57c93861224bf0ad97287aea0892aca694909b51c11110a44a8e4e45450f0a349c9197ed684e8b4aea0815d49396a1169189c92316e49dad2bc2722be50c88ada31e50c88aea54d990caadadc9512c232abc8a8b5a0a99365e4aab2ad09690bc8ba21e49d390511725a85a4b9132398548429724e44e4992bd714f42ac2652708308516a5384394724e5d8b70449562c649cbf1324597216356cb59430a697e5cd471632ac5a52704b0de4c93606b2d42f856cb526c45843a1e2641365c95620ca959d310a393b147554a311e14ca98730a70e65882fd653141769d9533260492fd471621624e50f15b28e55949286448a4860d6908150c5891228e9ab4214759cc19430c18b10a2649029f864d4710f4ec5d4bf19550c57cb19612aa56cbe85ea7e4ed672a6988a195f07331c2acafa8e55d234252b10f13d4e45452319e1029f89f8cf5242b2a48306a4ab2594ca8b92245781726495928c558932a69f8878672a62925d99e938268a68ab19ea8891855b22102c19752bc498a490e28e5cc6785ca465d81eca386d5342a9712c25cc6788126c64424c51d632a6a4859d4d31e4d4a99364fd590c89625445f85f53f52c55d232b2246b0a728e81cc9500e6339565885d0672549b15321c26c498439565d8292438be2643986b16a1644d94615610a20458c438938e629cab2ecb905197206926426c851ec4e8b50b913f0695245585928cb98932b64489c84d8932b6448ab0a61ec871390c65797e17e4ac51c5b8a72e52307302bc5f2b65244aa5615e5f94b28c498a588719c21cab28459c9585443792b0ee519722e255a1e9882fc5c85f0bf56c9894650ca982565385f28ca98b21cc164930a188d0a21cc9b0f4152498ce28e54c9ca1e13f28ca19170c6648cf13f2a6554a68cf48c1cc678890aa20421d3114743ca18a9a46324bb0b119215e3252319e4c40743985789217c21cb116e1532c49519c44854d4d1534c49197615351c2254343cab4251f)
(k 10 21 0x12709580bb5552b4449b9432a65455b28e4d467a76097ace598cf0b1276bb92b2a64d5332e407b56d3b12e31467a121461722d4b31550af2ec2eeb395b4ec26e57a3a16655a6621c47433c33c234b34ecbb26c2ccbf04496247411e56c9e8a12c5531092b6519630971b41acad8f620c2bd3303989b06b2e4b124e2354d15110210920c2c4a31465146b2763d82caa61020e63591ead81832c4a9ad2448af51c15549d5b6841064248e912c985885c92756c8e8af1b426d3308f03d88958c6b28e2a299a9a5d84d8870da1123d98a0b901592e2ac3c89b5445051d2c484828a4248d26c1ac5444fa9628c444b52e42e4b11092fcbb04c93a132518bf2bc2caa69090af212ad98a59a568b8a194f0999565c4679470599562fd1d058d2b28e88a765c92721298822e518a716225c598af29622e52c43c60d392ed5b0bb51c9e82ecb11551761769d8bf18a4f5170aa962a794b54418a518caa7a17e5da822b651c17229c2ecaf2ae57d5b28e9d94f4441451552765ca2e424b108b972296849432ec4f4a72ac6542ed5b2a227462a629592723a9189582dcb317704497a0b15dcab16a5997216e54c8707317f0972e42d54712a5b93f30658d67534ba85896660c2c53f14754c731311572a62ccb92921f80d625d4d10e4d56b6440969893f28e2cca70c91762545985d94e1e4b72ad2b0b31564984387933d1d012e5caa2254a6a3a9786482cc5552f29a2fc4aaa24dd1d1530589722bca38892caa282122e4b35249a94727a2120e64b85995ea2b262a64cc2e4b30a311d544bb0b93aa5156106b0ab474b99552c2b19495352b025455a568e8594c99668493f52c9ca2e2664bc21e598a6a5651c939092ac9aa861922a61924f51712b53c45cbb27e5c9311261562cc5d8c8aa62ae2f2a88255515645e5550b35845458f1432c2565532e42ec5fd594c460c17ea89722dea5a568e81929fa9614e07a2f9551792c229a564b08be5551d35212a474b714714ec789f9922b2879561ac6455b0a30a19453225185197e5e99512a08928c578aa962254ab02597a2ac62c4491d2e54b4ac11ac89310ab4ac629762961640964489d2fc4a8671922c452cbb45d0948d1f))
(br 143
(k 10 27 0xb30ab0b70ab1cd4d04a91d25443acea688326660cc985448319251a2e156538518b12b62ac9897512a5da562d6bb84099e0fe474a6986061a668ba922b6a39590112c785c54d2ed2b12e2ac165424a6a56ad8cf45cac8c32d623aa394952c0b8962a68b882c6c697109b2c51d1122e284945534a484db5ea58b8b0616a6793d45c45d331175dc9895b34c45ca697115922e0ce20c9e8c32aa33cad96329e59a669780cf0735acb32c45ac2ac599629598d1868e93d4fc0ab4ac67a3a324a393f50c2ec2b259cb319327e5351712f06145c6d0bd56cd34a42ecb888c82cc57a325b452d3916216630d094ad1726212b0bd2dcbb94719e5c813130d674ac14699859ace4bd6b12b2c418695a968c85c8a325e5d90f1493241c4588c34249ca3a0e22564fd19162284998c9272a185ea521462f4ad8930a330c2ec4249b4bc19e0c32e4204589365f51d3020de948a12da3224a54514aa583b9921760de51c52895186a5a12232474b2a668b8a68a7a3a959a61611612cd831326c4cc8a58b716212a4caa61c45f469c2c4a399f2f50919e5348e8474b16442ed590a131c9ea622964acac93d18e28551161186306b68af1424f498a720752c42f5614fc648589511422ec9ea520648d31762c630d4b185090e2204509510509869493d45d230971555c49e93114201a64cace26cb94c4389a114d3065493d0735c41cca109892a5885c8b1b0653484a720184b9254918872729890295850859571132849921a6212264b95244741c4c32929484ac54c51c58a562a5310b1224d482a531112c8965089246b0a122842d648ca38c223a0a31cc4487b09194641a5624661a625c817232a96212c192f4e45845b4b14a42c24bd39171425492f44fc25e649021c4192a29422725884b8cf2b65ac5b94727e27264a128b828c3a91d1022a4971422122c4a510926c5d98e8598a05932411723a25236a32294628c92649188bac23881554cd1729e0f695a324d4858a524610b3244d8b34a49394224e1422548c8c221e38891a3a544890089166bea4612a48c5ea8e2fa38a562d69f825cc55c4a6a1210e30d1d142524a9a620bb0bd474225234ac9f85da925c434c5d9170a792e0d342c3fa6230c1fc879462165397a22e24e858c94d428c4a91713c6102f5234ac9493f2924d48b8b223a2462d627e9197a4a48c92f1849a94922e31810a9886127e464ab132246538d31c45e4948988698e2858419120bb4c49509545c6d0bd26222420d1715e0c245d23020c308fe8591d2566181fcbd14e4d48b9a60c245cbb1dc01a6988969590f252859192f48b8c9284b90a50528731762462947b1361234c4ab22e95959085a6234d3912316745c4993f1564bc0f4959231568e90f4249504990e1265d89494a23a3989e8ab48cc709524634c8b9294d40672e4989530b9224ab26610b24c628da0b91122547b0e64ac849a61721728e9190d34243988725cbd0aa884a629195310945c9793511d4a4b32c4bf)
(k 9 18 0x17660cb597116e544619725952b17e2a22fcd314f4cd1125247428c28c8888891a2c4b319213f2ee2a28782f4b14745152911d4dc4ecbb2cc26c2ec419632cc97ab699825213e5896626d332ac2c44745d96626e9482cd3b15625ccf10617607a1b4b12524d8a893758c1764dcaa99e999a604cd730ee5997f0559612b64a4b31a6b394733cc30991835142cc2dd691928e95b0b5a3a55822459c47ab65189515b1920deb496218f186ad8c92dea58a58a8acea69761651eca88518d330658812a5897644489142a385d8a2ab699a561510f223a2e4878c315e27d33106598bb09906495e9b858a1221c6184d96327e4cc5145cd3b2cc2cc2cd3b59cb909b5fc514848af10e30c4d906698a28b2861991146238894ec4f49d966424a5ab61932e4a894b56cc491d1624445091234cd081b5451664ec5451d53449c50859a3a1a44390916226c7b0b31930b359cbaa7652c84887133474971672725d4999830622962124baca27c599869598a23a14730c51cb11830b2b4a564f49493f0b30b9186a292b4cc28e5454d044a8e445692ec18662828cbb49c18464a1217658830cb34cd5b2fd17))))))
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 w6 w7 w8 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w8)) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) (blueAt w5)) (blueAt w6)) (blueAt w7)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1.result
