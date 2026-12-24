import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H1`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 6 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1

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
theorem closed106 : ClosedState 107 238 ((Nat.lor (Nat.shiftLeft 1 106) (Nat.shiftLeft 1 102)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 131) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 108)) (Nat.shiftLeft 1 134))) :=
(br 113
(k 0 0 0x0)
(br 117
(br 107
(k 9 17 0x4dc204205470a089b4dc5ba921425251345c50a262ac418b329254448c9b2869f893a421661511fd370c66382aa5618f4dc9182dc590fe46a4a93a26494b705224e9093e2421c8898d224a22c27c4492b524292888da1a51702c9121622dd4922213e5240e53115650814232a724ad252cc2be60889a4e2b4990a108d2641fcad0a11324c456a720b2a48378d263a8e53831c58853a464ac14e8992b24a2752751c930a895a16a4d8af96656c4482055f1115e44bd4915f624478a489b11a9f8992721a52514e2469baa209b524929691321661dc895b42249884c95a1bd471470de112968a8a764dc44d112dd170b343c15aad887a4a90826c26d1756c63a565d8a191126c9184da36624a89250fe2dc988b6a2649c9f05ba4a1628d850a9244c126a491249c2562c9494c4b31232922a2524589424c48992731c29c48ca192728446cb74852909293e22427d491214c422c3894114e2220c6a496a1424684f9362465892117695854549256256aa85082c8e21762dc3b91248c4fa62147246a88a71762d44684296e9b8939490a14e52545ccf)
(br 101
(k 10 25 0x8d88da4e09489d4841234a4bd1024b48c9622b4e712b2429991d01fcb115f2dc499431212f253ca185eaa6948ad27273894a564949891d51c16e2464e457d4727a909ce4ad371492cc9f82f4e74bc04faa644a520a0a5a738991264ac9c92112951c2452f1422b427d1927e5891d24629cc717689889a3e1620939628c8934cc5d94712716651ca793f2464a525097a6651c8e92544c2f48c92526a9e82ccb8a6650c3a95f0752be958bd1432c48988ca52538204438a70a2a7e1471f49f93b4f44f5210792329a962102928338a72549f05391d1643c829d3d4ac27d192b45a8a489f9292729e85086f01fd7912aa38a38f221c21ca294249cb08fa29c9f2f413549410e24c7913a1422f44a89d19c21c1e53d26a588a5a523e89a8ad147495270671423782be9e94249ca492b26a4946994e0de494ac94920429d1927cb304a81e47f1020f21fc4a9452f44e8bb1f48c8598a14941f4ad27c06f4f43696524aa495d16a2052325c1022844a92527c5d91e8f89382854724e5384f4a14ac97829d494945684cc4cd5f25e4994f15a8c8a789396d2ba4bd2b2924d44653d11917a898938ad51cb109596613629c9292712b4641e54928406f284a71652904395a0228531e4954941c40a49792a2b45a83c9628c97627e1492844cc5392a2b4a38a093ea288c9495d44fd79094a92b68a4859142b284d89fa865e4a896d5742840e25084d94e49843a3215c2928c8c610e5685e8751762c4568811411e49f4f42d44fa6a25227ca48b515a29d2547cc709112927c408ad1332ba958a304192b10e2b48c8790ea4595f14f0a32261f824d2b57c91853d5f49c4fc1852b24e0d8948c623249c7527cb10a72664a49504ac8b06b49c418358a61bcb131c07d5e42c5434ac3597673a2214e13d0631152528e1bc5d87d1471ce24ca74d44c8a314227a5691f0a797628c4d4a71424d49d1261944d44c94e2540651e4b70c312329c89132928a112728c48cbb2269484095a2324a44c94124e44cb114f1254f42e2245291629aaba13503f9862622853f4a49792749489aca2beb382ed190c60949265ba4aad80894a4a689930c252499232ed2515a2c45b51308ea26af892a4ea384949ea6a14e8c92747c13529d2908d14e0a7234bba524fcbb1292c42c4284c346423239c97976ad84691947c2c52715a9593e13e2524f4495192625b94309495b5e4c39110fa2d4a3abe29a9584a4b8a324dc29c49a565bcb294730c11a9592759c23ea395f12b22251cc35744f427a4b9470fe49caaa522dc8ea7603589b8fe618930c3494a3a7a2eeb28bb04985d51930c890c314702330c8949458a520970e2ae86f24e61c3f94147c12524c8c89291930d290a25382551907d14e24c63c92947276948bb22429e495294ac4642c96228e4ac49d3b47c4f48127d352cc2c4928c393913953c619412f29e85893213e13944c92856932a3959166538a38b756c2ec53a3216627d1f13d26a49c5b85ba2694a422aa47c498aa94e2c44a4a104ea4214e4c9132821e48893923a4a43b937094aaa4a8a7a3ea385387d23e2856d14f2422d46192f14225c11a95a7247425c9a9414a49b84e43f8fa29c5885a83794e474a193b2843487147c5b82445093e4848e94316e8984ac7d1863ca7a050a569489589347c1f450a7a23e9c82653f23e4a49e89d2ed312f50f)
(br 137
(k 10 26 0x11f45c07729d172ec9389315616e4f42225e9471268f9275249f88b89691222e859211214a408e94a8b898a8e85949256af88bade252a7851d0b2be46411914a8594729e8baae50c8da7e05da324e51723a2be9e9530484a489cb0a1c23b9568f92b2c24745248ba4aa385753d42d1112d08b8de2945e94742d370b111f0ab19c529292829c89293944495a4e10b0830ceb5a3e14949cb7855a7eab91b256498444ad045d2527288a8e4f449c4c44c45913d49c8ca7213f45cad42c4fc2a62624f53f17a2ee8ca164cc9494f4e442d4728257d3705e8514aba2e5e45593127a24c5ea7e8595f2228e84cd1711153c2b55f324b714913d12157cbb833ad6272b6855859d4557c93a924751f2a62dc0fe29cab2a692824a4e4998fea48929762524e8b109293947c47c999625692d45c53c1176254524a4ad2912d4cc2ec5ba7e4749ea324f9664bc2ec9e89315608f8931764f89c92729cb327e4ac2ec13357d19514ae899a9247c23259a4a1891624f8c92724ad2945c50a2222e9b92325e4784f44644685388d86754c2255d27d2923e11915d4a4a72ac2baab95f5dc24294a8e12624a8e8fe1530fe2424ac9f24a94a8212b4a48f0a704994712aab844893162214a729e94894a824845e96e5992325e87815a4749c89889eaae3244c53919f4e49e95530e4cd57176154988ad46422e9ca429f88b8bf88b8bc96e32943155296584ae95328ab684f46f156ab84dc8eaae2eca74fc93a5a11d15a1e4a12d655d6f1291125745a84e55523a4c517053a2e9693747d0b2cc4794f029d0b08f89e916558e151c47d270ab09e94214e4cd1942c60d7723e2aea38511c29f83f9291265b89393f23ea789491e1621629c91f1924ac494bb25a8b9668892313e4bcc70bd0fe24c478255212dc4482dc554911322c48ca4243ca71212042be16253a423244a8c114646414e908b12dc444539424f8ad0ab053a9214ea2a3247c4689b146246445292163251709509509f29c4a51f09d28521216324448c115a698478d30d328e1a65089b24e2349f0c628e368a38ee20429c950c124c648699472b429c4d97a9589783e8fe22c45d0b064a165683f93e13e448a090b24a5b89489395a2662b51925a15a858b72c4284bd31ce7)
(k 10 28 0xaba560fa8f9762dc558958c922ce712b26647c528c11764088f98e1168ca224c44491d21609924647c4f921256525312524748897a16a034c8b1621628c92516a4b52b24228c5299e2ac618b6817c8fada644b12fe1c4928c314a1fc4994916a638bd44404c8998729896b4e4a397a8594216225c618bb16e25651c9c94912b33c13e5d962204518c724a2b65d8c117a2dc998b210427ca126d110a8a4a4645892926656c9885a8c3284650e711f2222f4cf2662c62ed5b1a62ac27ca10be31c7d12d17a2853709d0b726c2f4bb1c416e2444f8bd33c2aeb79112a24a48f95b0e65d8ab2e61ce518d30c3284770ab24a284398bb1312222848ca4628c61858a6647825a5d8b126c6182ed2d0da2dc4291d1222846199e1dc8901bc9b5549b8bb09b1dc31cc90810ee3048929e85a2e047c5893e6795d10253ca188f146739210378aea3e4ace72f461a1e13629e9a91709b42c50d0f1174dc23a4289308d92726c8ba224fc9b845a1623c8796e264698458b722e2164d91d21e4949594616e28c4c9174841468884689b4ac9f10b09b45cc714a03c8c71924da224c4478bb21e42cab12b21e28c9489d14a50819214c3c89593e5651113226a5588794646c609ce2846990b10b22e638a547c2560d611126c3589d1e4274c1112264bb04c976518d318e09b22e8888f2ace70ab14218251a1e2941368889f2a24a49e90b21e4dc4796e8c84c8aea162524dd3511f4849584c9362528d92d23a2528b961272554a49112f49504f891a6216e908448e113d2725e8cf0cf27c4ca6a0e713e9a873a8211a91a3e1392551d43c2f48791d2422ca12a1f5394c4524a889a8d225487826cb722c1dd1f0da27d2509ca3a4956908f9491dc3689f12a5e4490518ee10e6187125a2844d90f1761b44f8ab1622f49913105b86f14a3b96528a5fcb5a9223e2ec61a4a2628e8186678bb1dc5891f4d433c3d89296e4a839c9543c3689f22499a2e4a412a0524e122ccf0e74e4ac86d1a42ca5643c938348950bb1dca38495492a24cca3ad212a9c86d45c12a24851cb71a458a421624ac368bb0ee9482b25d92a8f81f48f85b9769489e9822725093e0594f4bd44445c6246784a8c11168b93d22445d291324e45889c89aa5226448c9a8751064a5312f50b052433c99a7e4e4e724e27e5b51f0b151496a224f4a691d25215f27e23e6791b2a648c95858a6612aad9ce22c9493727a9a83b827d2b1512ec4d47724a4e496a22164618b711d2222dc518ab1622d4619512661824f99e2de4443383293e458ad8b143c2c5291111b51709997608908719e60860a3e4a88b4d4aa8b127220d0b2428c8c729c12d2c41ce47496af25a4858991514e4bb2668b88592d2724749529213e1e511054d1726c8898e27e29c9790f11e1764b86993e17663a564f445c45c27ea894109b22e6498e22e27d4502c92531d5d14e0b29591d12b4e49ea222568788ba165251f049439caf8c318e99a5647c56d4523a4b5110bb1451454ccb89252724b51121e8b84cd1742c9ea32484ad00a2a924d4670a4a8e41a228f8bb1494aca694e0afa3e4e5352568e9531865049d84681f94e28c112c29190ee2d612cc188f8ce4b8de1572a2448c630c07e4653f0a715a1649594927212e55cbb0f28f90e06747c438be06f0ce28d4706747c568fe13715129cbb0bb4ac2c8ad23c29c25c2344b8de294bb15aad825d2d12d0a74d5192c41dc4b48916253c5688f2dd170224a485951c9c92b2b65389711e4649991f49c2748b89346cb3))))
(br 115
(br 133
(br 139
(k 10 19 0x1892362449a96226a136578c118e548588589529f84b4c10cb2a53306b8cb2c499a4e0da224358224a732c5787b1762ad0f05e96249c4a92d0ab0751ae58952b485586b8ad0a332cb116446c25a60ad61dc36899a4e43c4a8812642fc5385382bc244a746c339363189b91f1361742544584729c1752d07f23e4494f28c26d430a72863989b8bf25699853c95044aa650c50d1b0e64d93303992a4cca72ec1a346ca32864ad3501bca30a3684b99332762c4a743cc912d28614646c65962286a8846a62284999271132ae2262fd632e616258c518aa8ad2a52d1812a29992528617e2ec578b11874fd1b2569a8cc88d93325622693a6a2e847c972fe0af56d1b0da11293827a4da3647ca89274fc22417e1522bc5fab6188471128d88d97650c398a2a669899294850c57933182558988b132c29c4b0a70f65d4c08a11822e8c902a450ad64ec4c4c91634d54f26626a14c99ace32c32c6b286518578b90bb3041cc4cccb0b5ae25d844afa30428c65a1e378a889f9135c46084d9521122c42c5710c2519921922e8608a326655c44c9996323e58a6a96a3229a4dc33c4b89f902684bc86128c6b9630a31028f840a6623e6085c43d8ea304534588cf2b51312d05683799629c6b95214e608448babe8ad8aaa66146a78b2a7ec78574bb15aa185489b14632c0e4a70eea689f98254c4a9761b4b985fac61962fcc70c394658ca9aaa18ea18b785d97e998d70a79964fc998b4a8621c57a1eb58338b8829d75136c4946236bf96b28647c2b43998e2a25f84a88d1322c4bb325310a908a4c45a42a4b125a649653420b15c4648548da1924a8bd5442c45d06793f262379a125a5946129a94829a6095112c5f4b89891825344ca622c42669b8286baae25353113f47c29a5690f1762d69ba5a1721ae2aa989523057d1bc25c2eaa89434c44c52d13f5b4609928c832c731561649985793314e5d86714b2664c4ad0cb15a0bf20498aaa14e648b1131684998539822665d94617632434259c8d93b266a695717e538a78bf5cc4d82e88956c2fd4306d52d630b58ab2863243d8c15c5134d509)
(br 99
(k 9 19 0x25628489846d3112a1365d82fc938632769891322c49d113242f222caca624b4649622a49491910f0b11192244086f0892442c48d9274a4465390a31f4cb17e0cb46c46c5885492a2853124e17e3583792e05d8a6878a115e22d2b19e8885f93712d4fc4b8893244b467a26998988af2365449393912711f226262568bf18c57c5112765449d3308da729d91121e6483251f1965345089897e9482250f094889272ad93b26664a3213a2443c84d8bf03d8a32b45fabe1169d99296a4a08105117c39a6257d5b3221cd1f1d450c9d22224c28eb28e24d83f8518ea2b49509722212e0711fc3510228c4a9670f64fc7713625437926988b393a093262878ad08c26c888b71462c9962864e41961a85955427229aa88ea4a53123e9b828c1d50f1dc28e28e3aa620951c4bb07513112a5d8b7144144a38b206525a8f8bd26a4945b9024d8c184087b2861bc3c8711dc4595a10f1025487512a09d21cad1462f450c4d5512ec26c9984d90f1371bca912628c24c13d271464ba626591216e2a447c6790258488a261522ec55813c9f8cf23e4489d28c4585d92625cb117e1460be1ec16456c5fcada624dc7523e0fe2b8932a417c8d26c2ec5797e0a32546d16213f0a618c9b0da254998369465681ecababe15c5191f09e4b91332509)
(br 94
(k 9 22 0x2d69591b14e50850829d394941a43c8894d50f0409324a85d9ae23613d284aab42604c893f2e423e6095d09ca3e59cad9431322ac65a1e34ca90b9226b08929350998d7304b585ca4a8daa215230e5ac43c892662851b123264b10b71422a420491932162cc85091f07f44d3917293832c959721254d49893327e8d89a84d5332725ca4e09b4d447c92a36588b74a4142a981069a94e2bc5fa3626ab08a29332c449499aa21522849895f132b882664197f1325c49c86717627247c4c9335ac4cc7946cbc94f4fc4fc5d84ca3e14e998d759c32c9495328e2faa78af4ac53c20d2513311f54c236d1ace23eb9858ab60a1162418aa93956d3f0b10ab1ed2b29c4d4cb0a71821764487515232c1c4b914c4ca1e8c817435cc12d21472c4512c226435c8149411264460a4a8d858a3e28e4e55112548c2d621eb4aca98829c892d2544b88538cb1d440afa10f194a39395342a4588f229e1129b84d83fa62a38c5a1e2d22eccb0b22fc5cc698771ac2fc92af2176a58a3a2650c25c5d8cf0a31312eca883d29e5389b17eb38a8a729a8288a709a92329c28cb708b53cb394358c204205392e44a89c97e2722c44d53132c48c2a45888d28c4086092a2e50f09193656d47029cc10d22347f14322429d331431124e50f0b124e658589461e4082919325da7e15629c29c5ba3e2ac4c48b58cad9131121564a9372864183383f95720c519362c227ea3b1a0ea26e41830a52b8826628a622f2464c110250c3c8bc9729c8a89310b487f3169887d22659d6332c47c4d49c8289122d2988a3932539430ee0a20a24c9360c78994c48932c3c80d42bc7d26c8f88b26628c26c892c4bb0c111918f4d49c94e2e50f13724a33e5ad310ba4a4d754d09)
(br 149
(k 9 19 0x311c943c4b87b4b4c129c6589b15a19c264af1560a716e2bc55aea2642dd4d34c324a108794530a309691753242f624c2645eca753492857a8a8782e5ad13a08534ca724a96850d692ae4b4a29334d4c106d12d3245c8615c42ac4c46093f34c4b94223e2ae99aa28c8608649329383c8a10a99354649398221e6486491919626c408911429f8b92a288898a5211933c5d8ad19219e2c42645f4c92721b54c5594fc2bd5129d772bcaa8558b22b4a889b13f324cc89996219e9aa3235d2d1592ca5354f0a14a419e284359133045d8ad4444c44445789b4e41dcc90d34fc2ec4d99e14226cb149c8b058a622dc659331ae1311964d533098a32aa85934c3251f04c87518219658a622e40c12bc589161842c425ccb2651909989c9825ad7716e324398b14fc48c9c95e9893529c6b84c84c9a68fa5a2621424fc5787b19653c32d314cca191f44426a10e47c9aa221428c84686316b21d312ae5381d48f83690e12d0b4608a60ea3d89896e18c5894e35c9309310625c569392861645c853a326586b9560c94c4a18d715614e698cb0a99a311f34c932aa8c932878509314a4a9)
(k 10 23 0x27e4882ec968af29c929711428c8b929e1824b46792912d2442bca12369995d023e6091b2ed1915a2526488156434c52d1b5442b4998a79929386080c651aba4a44a545324325694c429c8c88308c88929c10e4c46794eb38af2660a75154f28613350c833045584491f2e465a1e1420d2b88939922e45c5510a708b5ac4391946c24ead95621e574b499e13324ea29694a51108d29ca191b29c8721e14c2f86b0b715e4181c98d53489982089aca538cb1362b45785390e388690872b24489daa229a3c8288c90c25c864864a624082865ba1e20c518b490f051644c106b5445685e52d11a5c89690f2042041443189a1c460835aa264ae20d61465a5314a45583c88d0ad1720b2144145312dc0441ec512ecc90c209a348710633043049890e2ac40a228481a609e61c4b84b95d4ec608aa919272a6a368f85095e53ca702c9962462768f89891f11f2ae28aa7a9a23e9da3232429e609714e453c2ce6090e888a7820962444cb29c32d431568789b89894e59c8987f29e45894894aaa4641648c86f2226593d15629a2ad4314d44d330698a326ea78af1560a12bc3b93122c6589b49c29a156a788712a52c32d6743c5794719250c9b89b04198208353c1fd9f16719649ca194b43d310d3286ad8988c11165784a53114e918460a72c4988554cb058996b88ab2322e50f14d0b12f66355515a4cc899575bc4d85892326221e539112723f85c4a71552469b9132bc4c455c830b91ec648af07b2b5430d44c46591329e0f6ad821a460fe6084a88d25221c568cb2245942435e23246c4c45fc554436350926c4dd3310953c5082ae4d9062848b2bc299670ee47c09501b15caa9430f641a1222ca303d823684a861322c84ca621bc9b1654cc4254f1425788b0ee47c5f0891720772642fa3e28428c8b34c2125c49da6a4cca794527a2320c14d4aa96743c5c89115126a57cc927a2361cca7a222324e5230d34a4a11394b4464968ad896937464948d312255456d1b28c4e56915b514325331092724a54f09d90656c5e4ad9a614f445a30891714e52d0d346c1468db1687867d09161222878b28325a12443b93b46c24c08ca313c43c0d51b0e65881496130433e8d96e2b21cd2d59d3105319334e52cbf87343c5b8988c6a9a4f4184988b1424ba8849190ad4d53907510e88898a525182984487e2dc0ea6095521e324918ad28c162519312524ba5a0312ca5fc1b4444ad2629c856912304a3027aa6498ba89b0ae39a360c15849895d06093127aa29752ba8d89b8c14e4264a6a5a1394655115d44461d2934d1f29c0de518b70e611911908ca711b4cc4cc28a5a49c28c1065ba1e4cd091092645e4999094a53107f2c426e8488da6a4f49392d2524e4489110b7056a123d89112d29c19cb11a62353107f15a07f1ec974cc351430de0e210f46c28cad22225a4089750d091550c249d4f2e41d42242dc1e95b20c38a122449989d14f212568b11360f620c99164cb4fca9)))))
(br 137
(br 103
(k 10 23 0x9f11904f4ac4642348ca421424255f1ac9594b4d4b913a8789b01ed0f304a709f2b42423d97e4991717a08c93e0e28489492222e88827d17155204b10aaa2e27c23d094841d426e5c93e3685c92a14223cad26c13e264b90da274568ce0a1242b58a3a562745689e22e2b43689f0f60fe26cb916c10922e4d8950bd2847f15a27cbf09a9393049090928616b2862391f2e497a1e93843c4243f9212e45383d92b2b64cc16ca73045f9265245e90602a8d611c3f88d0c61c4b914e0308d6a0835a4a29c4ad5b2660d6a587d12b2649508114b22e5045392515315545cb3ad64acb90b193e5081d41ecce85b0a64949f4849a817a2e1f44852b09f0990fa5e84f4948be8baaa938204b92524e42c5194b449c49cb92b42d6908b397a2b49a9390591322c49f4249b0470b92422564a91109b4243e9260fa588b79092f4509065782d2908ad2843993310643c9688917a4245898e2323045086086093e8893902c55b23e5686711a266266448b107b58c9f1328490f06f4a11824ec810d609b284af0aa94926cb114e908424509061322850f0419364647513e13a4888784648329c939825e8b18b122208893516c282448811ac1e96224e5085892220cad11a15a4d8ad8b121226caf31c14243d2110f13521e96911023932909822422bc4f8891324cc96a5221e13e60a322b49528c1228b8990914ac879330e603ea2225251414c3ea920baaa93d0595f4a0a2e2652728e129292589392320f61e4b197224a608b194e9a93e24a10f14caf0e22444e8b88a4ac61172bc608b10ce28c5321e0da24446a4a1822545f89b0dc4e93e2820270a117e6083f8764f82ab5624ac381cac624a49a8e4ec4e9172641428788f29653a4214e254589250b1119484489292828b89904124d2d0878fa2328b8912920fa9c83e92125a94848a2222e1f41f4b121e4b45331c0fe2661fcb90b108f49c999460fe2c46087d2bc2bc990b943c1fcc727d0913503fa6a1c4b907f4242551909294263863a9645c772ac2844c83085a493a6a08914124a50a6a9992d2c203fa6a999254e4c10a724412a6093209c9822753513688888a524f8464612562564489525a244ad0a092b08f2ad3324e43c609720c144405314e9c91125a60a6a2b45c86d0eeae89a81e460a6a24e8c92a4e48887752428c4f9020592b5090a12120bd8832643b04091f2721324892959c9293611e26d2b0992562786309b0992047704c92a509720aa2562442292a6089d09d9322769985792a184478912124f89d94b0da2042649b28c1cc57891142304889092ac13e1bd6b136234558b911e53a421410a34644c88f3043589d0a31824649483c87d1211853508f4aca10531321bc909720b9254af051c990771bc15ca14843e9360b91671d49b0832245190f13e305092f4d3)
(br 96
(k 9 22 0x484d3116284952222644988b9560fa9c834c9523c5044c88328e4ecaf93509f2ac27d172fc9d4f45c834c54a5a44443d351412f48b82a4830a34e44985489534c2bd2b095aae2589a8851264f88d93943d2103ba360ee46ca90d622c26ab5845a7609f11d1b15f52d2108daae5143588b11e52d2b10f10f16c27c8b0fe05a10922c4734c1161cc9f1ec2fd4b2ac57846d4904fa360ea579254845a53504f13e1dc52c7543c46cab24d4729c4ac5345ed412543f84ac6494d24c3da6a147254889354845088885b49330e4ed350fe19211b4bc9321e24c258e62249d8b14d44d47b0fe54861c24ca91d49a89148425eaa90653853828e5787f11e4d4a72a41d52b22c0c64984e54128e4d49da425f8588a912a2043da2e10f106538952f40634649a87f0951ac18d5528628c930408950a929c519261fc449720b6478399420ea0c65397e2c49d91727c13922e1064f97e43c20cbd28c5492b27424e45c1cc9f2fc368bd25623c5c82e87f07b2142124585bcb49164ed190911c44d47f4841724faba13e264b689152446c2e51921e95808e4587d4646d12b0a127d1708b0fe5e84283d8fe2f4a787309f45d5f29c2443a9260532e44f8b12a4ab09509284b192a4854a22272ae89e9492544e41fd4727652cc7827d4723ca785c9329085584783f86a1568d8a127c4aa6a5385097a69a6624214e07927cab4d44cc518bd49c1563fa2e1c408f29c15c950ab1fc4494627ca909f12a14e5484a97a5b84ec848c91321065494e2e4276a08a0a122a4951351524e848c4f942424bd13b2964b48491269829d4122214e9a8ab24d1f)
(k 10 25 0x8c94e26626615296a325882829997f24a5c453a6a8482e49118e2753912718e4cc9ca7a14112d164c70da4d450cd316d0b21b44aa1215295a5209a9525689317e17e09d4cc4c94f2a4458888912364948489517e2745093e5052909b2f41724a440947142578b74ac1524e9494f422c554a912b27c28ca11092f44650f29c42414255a5222253a2e0b10b121212233a6a4cc26c45a4e43c3f8a11464f8810b914e4cc8f92a12909688b244471552c443d1923e538a12a40b68d97a45c0b65694727a4cc418a111623e4d8bd1292a44cd190519921922842f87f0de949092c4c7094933116284a9232142958812122122569497a12a2525489d13547c4096e13525426a5b93e47cc934c8956c24c5c91912209c81729a92b5e4644c911694a365049121e494389191172928494e1191857110f0c91274cc4d4a594713545c5e89b16e84962184254910a72844cc49a7226a2e48491747c45c638c924a46495a822924d53d0259914b41468b89b13204594e8b84198e9689aa664ac49ca917a58896a7232226a4ccb118e31a92a3619146c96b4214f56cc08c23426045394204a91b6053501528daf249c5eab61fd9134c4b44a89397a4ad4104f8bd2825885898e2828b9a10c284a5244853853a7226a848bd22e11214249453961054922284934d429cbd28245c29d2b21294826a524c8a8e28cb094e505191ed4d05fa9607b29c25690a862a450911021a425c94926a32492858a5a9e9192724d84849b29262d092bc28e2220bd484889164d48b86749c96962424cb0af2c649c2bcc908ba425394608f2a44f84fa12698162a385f9424e4292ca89ca8e548a0a329084da124b49d0538d30a91632562dca396257927069b2e2644e57b26a1629393a0aa962b591127229ca3484648908ae94e276a489d425650849522ce53896a7a4d495ab61472dc52c4d892af625a8b92b2bc17a5d55513e324a315524265852d4f0a345ca0ac60cb29a50d17126296a79255141365b51704daaa16ea393b4849585194725665aae14b2422426595b256a7889121504929a605494e908d324a9c89c84c8a0962908a0a9213e324568bf08f06b27c5f9968b8a494124c2aaa7a6a9389b94117b1469089312158c48454a960bf24c5888949c4849c85193e5e84a8a90fe24e909961620fea6a6a24251c5691117a69a1294813e4c853853c9a94e9e95228434c3d86d2e428658946908c92128782ba1ad0928c9688894145c224849360bd43c56d2d296444d347d23)))
(br 135
(br 101
(k 9 22 0x4f97290853d5529c9c85ca8617a4444494324698829d3f12653ca193518e8c824c419750b1a422186727e49cb3a6252c8d89393f17a91891a225885888b850d3113122e1fc9297a849591094fc4fd390991a651c8b94346427e2868c93e5c8565194ac0bd2249f12a2344189131cbb046cb91a62869f9091232c4bb0fe20454a220b11325d84ca7e4982448b8990b1424424bd18e5d88c9524eab622e55c9a88b838a461171691f54315651c499325f42907a14f2649a8ab2f20fe54917145312c44c411b2a521112268484a967ca70f21312c49f8624b148c979174b429c16248d212a42a5350f231d6112d5649284b8be96148c2ec5f2e412b0ce59c9a9171174b531172588d30f2275410a315220453857ca18be589314442a451c8894e2e5394f4684a080c229ca08be589434fc36824d411ec2a49703f83a85917a8c8baa4e0934fc225172a449cafaba58a620892a48104325a0ea8d9221529c81bc4c4c726a23ca90a945c2a4a30fe13f2b48b82555f27cbb07522e27c5d94e0a629cab0a91561172ec5593e5c824ca920424e11e20ca90fe4d4408c4a462f9628885049794716206f464a914724c91a7e2322444a837a828b92b0bd2e49c88126450c57c8c8929114c4535434fc17a4fcb12321c4465412225545594d2769a82251904717a48cb10a6a622a84e8c71623889884b0b148ca90b111e25c8115b4451742533)
(br 105
(k 10 21 0xab13327418267814467a8e08f46419e8c982505330834f4950b90de18284952a1a6a0af13b2ec4649d15212533ca150cb396548427d5b11b046ca790e1bcc127653455a661929e8cf13d0c12ac0be8dab613d4d49986084a99251c4c93b56cbb13522228484aba08da6a9994111b48cad953156b393e11926a9d93d2d659c2582329a9232b662c4fd3d1354c56746ca915518214753c9faa658c53d692764c42ce9e84a9769189199e9094e067921262224c10c114223d191762a484a862e4bd08ca365045c8cc8254106c694e6097514218298a321654c5392829d854814e548b946c7544404f94e6089995207aa7a322441764ed31266494af99226233cc597b2be18d464aea7615255ab212213b29cc115a9c850cc127e4c491a822762acb90a72362e4359772624fc5da229a85489d93e4082e51b24a5044c87f0952c24e4a094e27c3f8a11729d83a926608608be132358509560c127e9da621412ac5389f33c13a212539391226088d0d2122388830a7264132679725da422861825b8608960965181d850c8327ca109290927c5192146c1224f9762ac2ec5f0a31565c828c558fe4797a8f807d27cc92464a84f9822e49c9110c68865044c48c90a08621488a7a31ab285a4c94d4a7088a7a4649d09548409f304bb2f44084d4a715d4c44495204395225427d3906b06b4d541304ad842a7e13e5054d08f13e13e4fc5594e8885582224294e5349f0932a5310c1222408bd4cc21c2248c9261d44e8af04cc9e982cf8464c15ccae8418a18ee9893e1652bd210770fa29d111561825d8811190952644895a232484b909f0530f2508b92322bcbd33c10656c9f0e21ac4e82a44c93e0d66497f2b45d8b704e93e4792100daa0a624f4968a0a6a2769c98230a5085148ca9a50427d393242a49ca222764452129c1112b49f2044848c9412e42ce4f97a1725644885ca5a4d4504a115212d14e57caea824ecc91310c9172a0864849a6a1d45d541305190b2a62325231414849547d2b)
(k 10 22 0x6093f27e439312a54d10227c92a6a16e5e821d2531d1f04d45b53d62c8b83d91f67c48d6329c3594359c57a362426794f03d88b860a22505674f4b989193f47c46d4352c1234f49f94e2468fab603694d29c54c0ee5396e4e4c10122228bd1b4a70b73053f13e14e4e8849350fa4484a98e2651f0a70bd26a8fa4633cada7615b1312f44a94e4fc212a5a6a2bc9384f44682f53546442488823a324c444498a2e2228f807a765494e8d89d98e106a189d93153d33059d3522e5389995e27c47d6b23c2c4d7014d6722e2224e490a7a5385392615b29c548b92c44844ec4649a94e9886d2b654c4c51102f53513554ca73051f1ae14d4cc5492123e1220da54a6213224c970464a747c8b823c3909a45c24cb90a71d5330972f43598205f1221724b93e13e6089084ba3e2329897a12e638a92c42444b8b105e94e20c5487d3049d02a9062b44889c94e2a64cc48a2e264265270911b414c7111a09314c1548311a244c704c8aa20c469170e25c823525484464245111192e44c893254cf4acab14707d26a48453c2dc11c8306b4d420ccf4ad1914322224c1849f1e48b891883264c10a32363b8ad091ad613456a1204aad212a13e358831e5112441090fa10643a862445198e588a9856c4694127c18c5ba7a13e8c8d61d4c904f84c43593e6084f9324a8ad8c113233c49a322c49c83084c50925621213a6084e24c5b891254589064480be59c3b97913511a9e93e9584cc9f53c9084cc468d626a132469231232663f95b29e4180e68c8d6b392a5c80fa27620c4e92d4cc4c50908351cc11472564c84c50948c4ac16e16e98a566086097a07516e5ea1218290a822664fc9a9210ea1e484a220fe4884883596e1820ee9687927e2be8893e424c92540454248c9392b40ad504499811624cd092241dc2985f324c706124226a2360e6a18d648c244a31194fc9f088884a764f8ee11946c1fd3520c24c13ea0923264418770e2959728f89d92b0908722a64c43323614c4c9474644cc7f09928c28cb713548cc10d226a4883052b23246c68c6091b26223e9d92311b26248d2b1794b53532418251c98a6a2664489905f47cad898a2e8492a27608b8660358660e49522eb58634cc90a322d602f8c63d85329e9993b2629a9570530f6266988e612b28e8c84643d47cba829ab68d8998890a646853d3548c12a18cc111242448436895aea9191b06362c244732dc9f13b2b64cc2a69d898a664c85ba461a41bc7125612522e998a389ca668f84c49ca3247c92ab613d4d51b1334ac4ec5194b12a5b89083ea121fc4ec8f89d2368caa629e23e9aa466097a538a0921272424425172220c12f52b35cbb)))
(br 132
(br 141
(k 10 21 0x18e4ed310af96f12e418df58c5c971038a62648a195a0c94c54d0ad1190a21953102ac65a6a419170eaaa8989921a82626589727ca6898851a2e568c91ac2f4518a69126b89a85ba421621361514dd552a41a6909532542765486093e54d351ae538589230539629091602310653859c3a94e3988907524ca995b08935d3f14316e35c5f87b11256c9d04dd2129c6b94312e534ab08b24612107327c9ca4658c2c43098b20c6094e34cbd18ea38608930c109d2429b9562c4448a69a622e27657c698aa93f2a4c919f27ca388eb389097e12a27c5e8fa22e2f46b0b389c95e518bf4c428caa8b78919462b4b1ace2ce64b161a622e4453f13e4845ea6e0cfa6aad9171114dc56d2f2aca712104997e5593f22e12651889162a18918aa95a18e1172b441b1a2a4b111703795234d55224242aa89a93e4982a48c9625384f8888aa162418224c72b42225549aade55ca693b0be262af92f2a5630c726a0a28ca72658d74cc4942e45dd55144648548891171922894e28e15515527ccb08910a53a6a1145e8a92c432d211552fc6b9110930952e44c8698c21ae449232aa53409f2255b29a17a91832a7e2b42a4c91ae588aa97748543053aaa0589361dc4188d2a456c998a318e4493e14e4a84f82fe4faae4cc5104fa6ab185487a6584d95a11728c69828d1759c4a8c73242342c4c950c45cbf4c52906d0b12f426c98854c9b10616e9884f982538d74844fc8909d9291312a4c881065e83295214c89544889211924d98e18e11126c9995217c4b851c9496326d21182498888c10652326149f9550c135d210ad2542664845692e98829d6313a5e8568b18ad29c5e8da12e638978950812b424ca71ae449461362f427c10653a8e4e4649331552e4a909f254569a68f83d8608ee15533e8b9294fc25425c4fc6532cbc893aca12e9483049b93b45c9a9292fc9f0c109f2c4bd06097a8f8a88a3828aa21642fc6b26e32c8f93e26a888a496229298828c5f91a05d59d3507b50c1c4cb1ae8b85249893529c47ca1aa21126587916235cbd4cc2349a8b70d235c17e4f8234952325c8b709518c8b89d9161a42147717a9f84a8e20bd26c5c8d72c41a44cc538bd2868c8951471c4554b948c19524634c994cc4b9516141628b93b24698851c59c8b1ae4dd552be2545b8a3a4a4c48f88f84aa6e4c458aba1554cc29d371729a89a8bf23e35d6509514e699829082544e8448be6593702f9125689b13308312e0ca4d91117d5f09b0b126e50c468a227432c5f0b21123083092a25c3d93e112276568224b127c4d9111e41362b64a9121c416e44a6248488a3e0be25c3d88d3241ecbf31cbb)
(br 145
(k 10 20 0x1310a709946420cb705fa66b58b59722c488a420f607b2fc3592a19c4cd6b45c2b68b94710617b574a593f2de4d52150c20c998a70bf27e22e949311434849518c0fe4d8a747c49c1b899a6a082ad8b59362dc2e41cc9b50c4488893329c22ead94708b9369b8bda8609526c8c8b11829093316c4c43d8b72b619ca18fe2fe19c358a727e50cd88b713f6351f27c1750731372dcc159c4653107d1aca712150c29a495190d64c8288830892621fc949320fa909362823c84fc3e8158fea1822ebfab61f467143484b101d4832ea1e44c8fe8f97a03da4e8b86b1122f42925e91709f1272656511267856ccf12a5385c96217e479211520af11e9b8bb1670954d44d5210b10834d4bd0c916108e9f8832b64e49795224a096549214dc2bc6491a538c119e4fc498909022349f0bd20c56939192117304204cf29a2f53503d9262ecb92fd33011620d5b2c42aa2b49a91156c9c9024842048933c9b08f1372b65c83251703a9624fc555212224c4a91765384d48b19e4fc2a52126c332ad88b2fc29c4c56313e4e4bd0469762b42823d992282444b90411b4308892552912d2621194ec888610751928b8df2a41d4419625044c4a09022ba2622c429cc12ec235392f42dc274bf15b2ec2665d8d62a49f47ca3031816d9f27cc697a53c5188b1870bf28cb7a2e2da1069a84c4a92b4152484b111e2fc4e96149c49c751111615b49084094f2769a8bd6341fc4ed350e216227c9693f1725489d89f5542c85493f1d449c9a95ab184c5494e44844f890a6e17aa793f2da59c254712ec26a5d56336e6a4238591761762a42c45493e53c9082b53f17254d615549c9314653316d26217a20c2f53314613317a4f8fe2662fe5ea2e2669f9621642829892a27e16d2f5611624c849ca09324b45b9354842c412a4f9212ec478bd2c64e4aa97215320c9f84b92127c584ad058aaa4d53127254a52658658648a3957146548cb29c26c658930ea1acaeab604fa925483a89895a324a72529986097611907518d276aea6e14ea794351c16e5393e14314ea39331725d84f9969084d4a71462bc5683a9726791f09892109b32c3091f0ea1a43c85f2ec4e4b915226a0fe15b1fd4129e524998612ec47899a3e2046091215e23c2e48fa721124f8a317653ccf2f4d3)
(k 10 24 0x5d98d4ec2f69d98d54ca586992e1b42764c8a38b75ed594ec5e9765ac2ba9da860bb64d4b0bd1a627c889411ae5546b3044ec478a714318c1fc731ae4b8698bf14e67a4213b484a90b937c0c65698e24231d3f011a2993e14e5e84398e1fc698a0a865da662b614e04692aa385d2ec12a6093e20412134c5c93f1fc6784494e2fc6397a15236a761763244089f15223c9f91125e2429da664182d64ec5ba426083508605d16e9d97a31c31c890c733c58c5c9392960a74ec35a42699460254d32ec40a4231c549260cf4840cf2f52104f9121b44bd2154c264409552723254b14e2b4d31be17b56d4309917a9f82425c89f126324538ad34c9f92a17a17a699462a45d42f4a08a21e43892131c9b04c8a712a1dc27cb92965d8b10c12f451ca918e5585ac1625188f8c64d83244d8b928c47c631dc99826cbd50c56a762424c428c4844856b4ccc10c150c3053f2fc23e0a24d89506b33c3da763245f98e35c29618ea19120862f898828631aa244850d5b58c1d44a972264bb04fc205435448909925ca30a58a95449304ca862c49d13117a56c24c4c94b4fc52d3516d44490a521355a431c9aab6282a68c68d72f429e4489c91e17c6baa60a9445310974853332c0a6a6a98898aaa17a359434a432d491491d44c44f8ad33c2b45caba286132a98c12920a6912b48c91829a9760da8f83049311f28625c9b06791f2964ec3d94312ea38bb2e465a4269a4e2622b65f8889750d63d83799359c64c3f0a8a9a5d51f15129a445a70c10bd47c9b8890bd2225394635c5d432451a661512fc8f97558c2c45d4ec13115a8f8b91ac49c8c8b912d2642f2989921464cd4b2fc28c4c93635d6b09514e4fc679111ae1dc4d8c9053abe2d68c982a985453b0a88f6029254c118e5f83da5225c304a09552ba4fc90a3e35d4304b89915b2c425d2928c2ec94aa62620ad15127cb12242c49d1ae296484c784dc9a912b58519724444c976a18aa84a976264988948ad1760ba4c4549354642a9121355544c94e1190e22a48913515a2f96235d3332d17)))
(br 136
(k 10 25 0x568cb04595b29c524cb23e57c439351565488fa5e14223c29ca94ac4fc2864b83999e26633cb92a6304bb2c635c0c11765387d4ac2ec97060976a189f8609a6a589f94b33c6384f9461762e45494b09530533063a56182698a92ad1f0a313d09f2564dca19a63a8b10409a622ccf09ea7219e6993616e4e422cd3136948a18b70b734ccb07d16915d50c910d21c42523e9622e4bb0bb196176a1a2e91a420a198e2b45f88105fa46254c10532e4cf28e0cf1ae55824cab1ac304bf4cc25c9193f16308b4accf063a563584b8ee35c6096213e25463a3e13309112a60899a6231c3c97e13f0fe266484c12324a87108ba7e4d8c750c22e26a45c98a664f89b18e35848d172725691f0ee1363045c44c433d430790af11cc1255490792b42446923e262545190459229ca5626a0fa918b712e2bc9584b8ada620ea918baa524d899a3e64822e22e6793e1bc9293628a4598b2662566391f2c413e998a304a51725445d3305fd2317e8b9252664fa8647cb90489166b97615a2ac4c48b0372744fc24245c3fa52918971560fa5b8a905154f4a4558a94c450c4dc6849983db16a7a52045c394c45928e1d4a8891a52252c59411230d63ca9227e56c918d2286505392ec479222da1768b93f1290165494ac548d6a8698854a4635c5f2c42b448cb113927481050c9f9768b9726584c467a562562e456a664a48f83e95105d8f24e4cb08f95a5092912932411e484cf3049f0918cb4cc23d1f136549a693847c9094748c8b89b25612e2569889319e559be09b2c42c4ab0a890e0f232475119304254ab15a2425897635c08b285391222a4a486484593e1163252b06327a2286f24231c5c97617635d5108f9921e4378b9182298458c91842ec48c649310bb3048b23e2e4548ea13e48445845992116378a90ca4983e89712148c1f53118258aba4a41371844dc9f1021f4908548c12745c9a61232e459c5c95231c2a53132c17c24ca315e21cbf1ae1261822e42e44e8be69a3e15231c4e88b2ac09f8e2464cb17248c578be15a4b8a114635c609621222e427c9b8d60d6458438b90954d43790613e20c2f8b947c1cc1ec6095f4d43897e11a1565c92316230521021d434fc23531192638d72ed330949362fc5589199613e60864832d7f286324b1ab64dc25d2b0975446b8c12c42c432d2b1ae99850cb917909f08d2fc9106b6e4c8ab605245cb0a5444d9222f23683cb4aa181ed7d1f53f032d29235310bf0c712a4d99209f50c9e8a1a5217e64a4612e12e4d9620551925f92b304524d72ed1702889f8512ecc905d9924b87b142046a9247c9c9222e47702dcc92324a98202ae4daca6487312628456cc125416e648b95d49c98d4ac9184a8c1484256608b11220d75453f1193244fc588998bb3249086495e9a81ec50a6a3049197e1514a44c4c91295b417e488c926d1722c0c916e9892248c8c8ad02f88b2424d9621843d8a1050a32608488989234a4cb0732e40a4a493508c8a21c83d99248c3e88d08f8c62624d88d1825f4919220148da324910f648c8ca522325c97608d192ba84d88709fabe98ab6131325350c930421519119192509232426993e14214294850a7a26610e50a6e27a2524f4b1acec585bd3d2924fc0f6cfa524dd311a912e1cc60894a7e8f89f8ad8aea7e47c8b88e1753245153d2564e48f95d4c447d1926c4ac4ad3d0af8afab699a621d426650a5251c756548729628c1c53115a27c4e89b12e1dc4683a9220ee5084aca5b0e9494759c26c21cc126248d3715f0c11cc57c948835dc57d331368f9a611a464cb1ae5494e37d1b)
(k 8 24 0x45c9589589596293824e95a42559331a648c5c829c284538b70509122ac58a5616e9189347c3b88b13e524638a937c5d869869a8e4cc4496f2b65449492303197a5da4e1be8b92d46424613e2a45c92f1169995b4648b89d19e5449e869a3e2c4558bb1825189482f8892c4cb121119196204991212846393512105f146494909621364a4498d3284494a49224f49aa7e2329c8b724250c4fc29d214644088c9624ac4f8464bb47cd71421765f93512a524c1129093a525e88112a31c9a91956c16213e9593512a2f463a324e54d15245c918b92628d8c9))))))
(br 111
(br 107
(k 6 14 0x2fa534a8a625b44c55522e44c9b88909f52448428c891924a43ea1217a59822ead9428889d89797a2dcb585053b2cd19)
(br 137
(br 89
(k 10 25 0x2562251714e1449d93105b07707b45ca10792c51908115e4ec3a8610ce4e4368b11572ba1443a88d1e53709b8504794ac4fd19284b084fccc95d2848957c0e6af8b188927e978670f22048e9060f2272294aa88311a254a28424812ca2829d9129793112f26e5082ee3ba762dd1943c4fc4e41029ca76594b891929a95895a1e5544fc2853914e9b8272a1a2e55c9ba422b6af856d2b0fe2c655cc19190fe65d17504615311310a14ac5391910623c2c48511a8881e495474d31492224fc9c8890a14bc575410891c42250f0d32425549c96e2629783d88891a9189da1e16a2349f2e44a8a513b29a1354c42964ac3f444449391114644e444a464f89f8af13b444db284a71391120fe46a2e1d411604fabe539350fe1f94218c3a9260909725c44851911213e36c308b22769a94225655c4853b22222e4d83f85b27c42845c8936c4c443cb957cd32c44d4af85093b21eae88c8aa3c808d444a748c4fd190a716a3589d942232879171865489f8831234e4e14f42844ec1195dcd32ea4fc379428b8b726e43c2d42e51914b44408d2253b25e6988884fa764bc2943d9b65094e0a74ac8e8811061d414e508810ea9c95e26e2244ac9b8952e24bcaa93b284af850a322dc878f22322fc22250a4e484285371120890c25a90f29c5b8af24c2843c94b26e2245a90f2a423a4993f384085224d312627245c2141eca334c34cb92849f81d44445934c2146d17a1b69089313943d191521422322842c89b34c464890e61b6878a906f1425c86209f0852244d9a622e4d4b08979724c436d1912724ca1154112508508b914a214d31394f48788b93b1262a45ea3213e5748e9374fc34c81088a2e57c5ba563c9629988489792322e514a4aaa4d4889211420a10b21e4408754445244fd2316e708919812c245c89117485390418de0d65b88889889f9129ca465c803aa2e4d8de2dc9186993f224478934e4b10978b708948cb915304aaf2a48893842e4b147413b17a30d5d4e49aa1e8f8a69710d3276b48a1139504c49792c22e228424c6183c8d336d3b1676045789c97a27ea0a320f2a49211212822322f4508508d65895310291858a6a47416e116379814bc4ec87aa62722048f88c97a9182d53121e9a88c93b5240fe13e58a461628ea425c8e14542a69892f0224bd03597a3ca321a68488f8de58815e8b93f2628c83ca125948f90f2a42724c5095242c4a49354f44645791d212204418d3484484950989620b22c48e89f4651109191d1ac3d88f162121234a708d2d419c4451d2a44ec9aa1e0b12424c48a83c8d68c87b1021312f50f0810fe184908792325a82bd212349f045c4d07f2c41e42bc5889522a4091d11a2253934c4f9365c85894904d0ea2929e88325420c71098a3e4eca49120895251d384cf)
(k 10 26 0x27c9895e24c24cc906131c918b50fe28c448a917a02854d12a234858752be4ecdb22442cbd15e13b4cc3250b1ec36c6484295e25e42c5f1522f4464b74fc53490943122214419310c92246d05052f0934749d916224c912220cdb0f62d4ad870a161b69985093e2dc4c94a27e9194e05348891629a2f89f1f4c913b1c41b61b53f34c2ce4ac5b01a53b36cd31522f4892b61264849e94a0db2726986987a4653124643c5a81ec5284587b17113d484a51211f4af2ba0ee4084582fa2e6393106385922c3d91214e34c7f0c70424988c8af07915e979111a614e9f87b27cdb284519620db1692bc508bd1265396527a0812c45a8bd18e0db4c49094a474998430da1ed3b0b14449a85288945c1b624d3b22e4d55b24622e4a8c323c232384474116358a694159c479622345942344711e5048e95e64899142538bd4546784a85093f2f4a9a3e15727611634c0f60aa4485d45c989421423b9622144188a91a244db12a31c1371926d962254a519e28c54847c792dc618b526c27c42c27d15324449170589151322844493e8c88a8da13d464a911125412308927eaf9922f45485392317a4889513209f9621ac8b9925780fca728449d311368589f26e2460b094e2645ba469089b0a14dd151154648b02893e5a90f07b1552dc2464fd0b11f224a484894e27cc90b74dc089214c90f627d3d07b1129984f4b1464204244589922f498a2a21659c3b84499213b244b114416e4189f27687827e8591532442d2321e378648458bd29c8a88b8a92244f86f11f1fc879191941fc85807e4590b17a538588de918958c90962448587f21e9d891a2e50885857a2e27c4496a5185791101ed770da51a1619cab83d87709b0ca67a762724fc9894e2764549e8679025b82851508b42c67a461622760d655c4849894e4444c8a10a2859230892169e9169583d812f1348111a27a2149126c3186d0ce2de8e99e1328592311207b42c524810649024492328c045111214772325886b048962448af11a5b828c7b11226c369168b84844799e15e19e9887b0a148d3d11d2561c83b8bc96e8583f88596e33c8c8c22249508307323c45c5b9230f622c7f035a622562693f24633d0b0a307f1552dd0b19e22c6107716e33d1511207a12c878710f22045083b922224459625e9a65c80954d55b16e4fc22263936126a5a3e11d255210951dc2bc8f8b72465e92b11625e09109ba562542b9462642e46348c6989b1c21dc4844a96e9e89e852c9348cc70a32f41722546996e9994e030cc922c5ba7a4bcb093109b0c316e9583248b25690890a82525190af25e1465e9722562f51d1c28a8909110ea1122da2e0932221e44289518e9e93105e8930a222d390a7324a104d89391624c648bd2849911238417a4ac894244c40ae36857cc923a11a5e8831eca70a71163252713125414e2344897a5b82dcbd224b90a688b15e4fd21091142184649724251742cbf))
(br 140
(k 10 23 0x12e0f22143397a5c4649211165c8a90bd13e5089b1062540ee678672662fc26cb108906111d07f444389312f4255211212c4649722420969d89516e28cb90b958ca1a2e22e4d8931dc45ca147c2f45b803b8daa688897a5893345c4a97206b10a5e9561d48aa5627cd311f49c0c90f222cb109497a4448f0fe2ae698bf2e4678a912a15650847834d172f41560d325c338b707a3597a958c90508b90fe5ecbd0d345cbf10624c0734ac950b12e4a30a38fe33ca903f95663a3e16290a4617e08f91122e589722552b15224c63a1e07f47c9091730c0af2464a4b88610e21dc698a8877474cf14b06d444a192109f0ab12e27d512f42c69194355c4443693d3169d8478a124217a889714cc48c0f24f97a4443d0bd10a8e9621124cc4b2e43a853523126524509172524444844cd4911108b9562f42f4b148cbd9672924846704b859c672acb111a16252c12d2f13b4444a923156234b704d96212c559111428b817a3c92e1e8144b720d2b2e40de508b209712b2dc9797b2ce6b4558a919e2564a8144389120f21c4b12f40da58a2e1fcb908952449a3a1d51f0ad81f5294acb123e2fc2e51519e24c63a1e5989f87b1461bc448588ee21c4686648943c638ab18613b1642764dc6d10a444b383689d8e2c2827d3b164164a12c426e4ac50a764684b822431073164909422ac8883588d0c228c478ab0fe1d4850ab1e425c0fa42a221e49088f13b242389391421641b91b4a0a7623c892c457a2e058c5f222358af07e8b8670a125c5b92a598619290b3444638b7156418908890f66482662cc7b15610ca110e1424684d0fe31c618b70ea29a0590da504b309a9d8a09454442857115e484b112a4d9b616605e9720aaba95625d2918e4241b412c4c4ab0d62852324210a142a488d1620da5b848c4ba561acb392f1424eca48cf052425d2b12c4190a21c468399425597a1669089194616e234908872a43b972156498639368f8889332d612b111524ab0b32dca387719e24d1f1164844f9a636ca7)
(br 143
(k 9 28 0x12b2121e43a85597a2a49502f51d5249f88d1a626c2a4b122425e9c8449361dc939a929e164368498aa92a54425481156328bd5249c8750a91515245449caf6988790a49092a43ca561455e4711622d40e2a4a6a8e96d04fca92ea2d4a49590715e5314441128eac2598424b31f4067106544b096651d1125624426226254a162449a854a925e858a1e5084a85e96d29a18e9488892a126128612a245412642c87a522549cac25089b932262aa829650d392c65092b2aaa48890448355f4b68518ca5543e84c4909325849508e912a4a121121794ac9a92a12b4c56d2c22562f54909a92a368698ee1f443c2f50b2844ac2f40f24a96e24c558b5474b338448c2ac94a1618c368c332422434c9722a0d614f2964b84b95e2840fe988a592e51a164fc0fe28c41a161bd2304ba1653891a2a262244892f405928c2723f92120c87a164cc918730d31221cd2b10e4a89b045c538732162bd230912423697a454ab2e4bf0859210888932944b92311228e45cac84da6a2aca49112425c92a27294848c878932843c937112554c7062c949564e420ca331c9094926630cc91c25f824c4ace14e4aa90f2cc142136285634442cd3f2a53d)
(k 10 30 0x23a4a821c56c7b0224a31dc4b8324a0a56256a5955141272445730814dc256444814ec102648648b24a55b26c2244f4770f61394ec970770aa2224d87d2055d04f49b4cca18c705928c8f12f484b108f147294ab0a530d1726224ca122a42436c0e65d414623c550f2b19b62625596219c13722e24c409463b88313e4d44a88f14a2ac5e9a630c8aa1e1b69392312f0126329125e87719e26499a3a11d256448992a2a08a38cf266919390a3a56112a49521334743ea6a4fc244988a94444ac2ca5488b444a1034a44a3a2a4ad93f2224acbd42448c958ab0fa2344aa7a36c2c49b0db1166994e0912f42bc55898ac212e034caf614db1463b9350b22641923b90219c36cc717a21c458ab2c430a565542842ee4b825cc9112306528588c918e50ad20c92ce5886994250c63abe1213242c45913f50c43a966d825c484c91124bcb394d36d5506da22484558b70772bd3126a1425484741c52b4c4bd29c36c5781624c4d336c12e6495e31c12eb88c70c9484879552461cc5586d1169593529c7d03785892e07d2c55b14a64827a8b86d2c4891522d455853a624d836c5e9554ac2248898f30259cb98b715e9890614e3849089589b15648d312550b0891411e4665390ce09fa924493913908522412c69d492ee26c559a69c8baa960814e459284514b6af29989c93d43c28410a509121842247105a53d30a58cc49129da6e21e0ee0fe449422824ccc29bb3322662e669a729d8ad97d0894bc4cd115b47945c2249ca621a68e8aa9c2087a728894e2624fc9e89ca926784e51d48c2729e8524cf26a8e89c9425484a80b29c8791ac2725146b17c2b94b2844b87505a5374ec2043d88d2848915636606b1dc4b82192a9d84d0892621841dc59284504852f28784a82da35a2e2bc2b8972849889c8ea8885a4d347427a7094e48c54a5610203c94143c4da761a60da8791d1dc708b52249891117a48c50a2a03b86229209b1ac448628b88ba22164a123a9481fc9c9429080854ac9520427210aada1e5445e91224c2dd612aa44433d1d26a48425e4aa622a4539372464a50909da2e2668782054127a9793b1a62acdb10f4cc9a93910f22ec88a693d2124d585242ad84e49492156d791410e242444ada22e2ae3b89310a1a68e9352124845eaaa15d4a56113b50c2524f51715d504408e11174442aa9c93d081444a8943252979610ce27c9a9152425094f055d5b19e54469a5e4cc59d2922a1a68894f18e4d4a994327e4853105752908903b942b18c3a768b959242474db2da13b43d6110f4c430a45cb18ab24229cdb116424a89431a697a6e09ea8287825c878eeab834d6344422e43c88aae24242af210a1412ad115b443c3326153909c8591dd6345c2daaea524d48a921284a7887ac2094a1eab91110a9889e88907d1e44f5410b48f24548895123a48461d171521414a5096745a4a69395f40a422e3b825c7726eb489ca2a2149fade12e358878791a6ad88791713438b2227a5a4be84487d2b65c4a88f20a438b0a1395056d040ad21631dd0f2a24a43893522a484a10cca1e1c45491d242285610a0a1e56d3114e9d95517a959232c49396613129c5b909042a8e48c5083aa224a88595929212b21e2dc8929223a99a62424bd13f04aa222250b4f417a14a4c4952465393d4d42aa3a9665f8b9)))))
(br 107
(k 0 0 0x0)
(br 92
(k 0 0 0x0)
(br 112
(br 132
(br 140
(k 10 25 0x13b0a709d5242a64499610aada5e28e498099a7e5385b33c569162ec52411296869a762924988eac246c20c96936678ad0a72540698b6679230d22ac8b10a2ec5913508e94e33d494bd47099a5a33d0b4ac17e13667a5632c6d02b50b19656ca31a646c4b89d00a734caa92d33c528a351c2c53f17612a4bd0b4acad8cb22c77051c224d329c4b89d92f32c112274a7089534b709307121425d53097664c34d4b78618c117e8595b43c4cc0b65f93f11d4cc9516230c5da4e15513a6095915a2ac5292347c27499825c69aae11299a3e06516a8fa5a176928919474d45353f1330894d4a092f1694749289a953534c313525e47447569182bc8b12de27e5344191d24a54d0b2b62769994e2d44fc6592b28c27e2c4cb2ac12d18f2669a89a84656c891592564d45903ea6a3494e5d8d30b49965ba1e012aa394d30ca724aa492b1624cc69836a9797f12f614c697d25a28eaf93f2ce16ab792529c9991f2565d90f49c29c25c43c43c3989351c45887a6653912097a1ea692542cbf2f44bc164cb05dd2f2c426a538b62f42c4cb135274b712624e61851c8e95510ea48cb2ec2d53f04e976554918379a630c4bd3f56c858a382aaab92e6151d0b22764cc33a4e2926984bd5724e13b24e8e8ad30c5251b025549474d32da4cc49cab89c9a629299aaa5b8b514d2ec0fea4851c8ea92538bb2669689693324e11e69af60c355c55c8e84e98d5249996e30a5dace28e0bc9965ba3a28e5d97a13b1fc658abb422ae968b51554cd3f023ca725e698bb4ad1f08f8c209547c9991d24c5e93512d2eca489992d09f92a8f88e97a25612e8ea920b25d8a4a6a4497e23614e4953f08b11a274a98aa89f95716e51d252ea20c772964cc8ea760a21bc528b52362ecada6a1254ec9a8aa8aa95b4d44689a9531dc4ed730d2a38b60ce16e998750710ca4588905bc6d55d1b1760ea189260468c215b51c1d53f5c5a105288a589350450d24e897816c5922c4d4898fe2ec1653309d0744d53f2252d03791b0a38b62ecb11f45a88d0418ee2e60b6a391b2747115525a3a8468b205b2943691d13a2ec25a55d470da52c97a6a448a395514727e24c95a4a4d48da66a484d97714955c34cb50da4fc998a395346d1f33cb3)
(br 146
(k 10 24 0x29a448ab25e5dc9f8a50a512e1ea8e21e65851cb2951554bf29c3c81826999e4fc9990b1262ac554c893f1f4a38a52d44699e42c8b2f614a9994e1cc8d8a30cf2ec9b8c305d94a305270608bb16a28c8589324e4590204c96a2545685b22c5182d83048b0b6294a70da2ed4710223a9990b11d27e42d272fc18285a1e9585249793729c4390f30a4d45282dc9792313f12755d1f29c47c9713525687887a16618ab11e2aa4742aaa492726e5b89fa1e42ccb09719334c9b0999120439261ec30a7e13f24c8faf22249695a2569c8aaa3a23a2b48f856a228782244594e1943f8ab16e2c81263695110e55c538992b4b2830c288c089989a5687f22452aaa445350968aa8caab89911a0f44acb55242d41b49786512e4b49f95a12e3f88b23c0ad55496aae1114fc969492464747f14a264369366795223a4ac658b526620c0f28593f0608bc8ca5392b146618619568780ca48c7d29c60856c2f6a3a4e29a5649fa1e4d4a711624c3c9125d85d89989997651c892dc2dc9b0b734c2224d50f21647426a42d0f23a44819d3f2669597e5e8978cb0d31474dc32d2f2dc9f8448731522342d89730c28e5e86510e2949a97642c1625540894bd6f0469869d851c8934caa94ea49731362b45844cc890ee5cc618b711e11212618ca71762c45692e4fc8d851cb715a26cd354d1f0bb0931761121763f851cbb26655c4d17a17649a4607b4cca4a769f891aba1769a85da562662928fa4e08b1761fd271550a244a3a1110449a6a49762b49a85da3a10e95a5e2561b48e91f42cbf1570ab83fa9234295a8e6989ca3e0fe9b82949c84b42b2b4468fe9f8aa97325a444bb2362762ae8f8438ca2344ed711a50a52ed4915527e9581646115a1022a4a492b22458a5a27e9aa660e2106468da07201c8da0723e9575441a833891aa232926072558490a229c24c538255942c8a511a12625647422d5111d23c568ca0da2c88711a548528e2043a8e0fc8d94a24c1fca901a4932a4ad134b533cb3)
(k 10 20 0x13b26e2be29d0f27e08ea4e1574743394d4d49f94e044a2650c8e94e5ac4e97727e87a8e0572cc4ed2b2a653454c52ccb17e43caba3a8f8af8618bf4aca990f42c11e32cc28618ca2565f83392b0994749c88d4bc9f93729c4ac9d14124e534695650134bf2cc29493091a565386183496e32ca95551f155047c7516eaa93511f20ca71270b724e8fa3a23e9589b11f24623e1335541352d26e5449a9a623e49c8da3a5b93f0a388fa5a0b6a69a668c9d91d4bcb304d94d0b7a8e48c898b65442464da6623c1bc4992d2b6544cb27e29a8f97a06f48c1274b4398bd26a4746f4bcb32ec25e17b2f4b09131552cc4bd3f0b323c95a8e1522f55112a32d27051d552a4248c28952dc9727e2f4398d3256ab8bb012c2ca3a254a71fd1f30c47409525c53a3aab87f2f606f2cc439351864fc8d8a311f4ac19c8b05192f29c59a3a14e49a8e4cc0972048fa4614a438459265d97e14e23e14e99826a3a1dc55445855d5529c26e5394b0f65ed1d16c16c47cd319c3687f06d2369595224608b51c1fd554cc6992f0418e652c9f8c2aaa8f897a5628e8d83691b474b313709a93a3b88d11623c4d49310e08e9989b8b712e2149b09194a3f9760294d43392b23a25c6089914e5f99e44a9211d4bc224aa92b33a222c891d34c3f8c8853a6a8791b33c19e9aa461915544c8d31961b4970cf26ac2827655ccf554adaf210f23a4cccf106b095210b04d12d1dc4b49a9265e44dcad8a3a265756112d4ec5f51133c938126b096d11e2264d99e614bca3e54887ab64b8b533ca891f24e25aae825c4e99111296996549852f2878ca8f92b13233ca94b433d3511f19e278658b219e43c938c619e4ac7707f30c4b4b5156aa8bb29c554bf4fca682662661f92e8f91b1624bc6194708faaa4448d9332a24d4b69a611e9395d0d34ac44caa95b5848898d30a4e4a8a7e5e45c496ada16144ca8a9a4742aa8595157455499a6a5f80ee88a8e16f16d3727e47c438b50a907308147c9aa5a1a413a9691d4444985b4cc16c8f8b516d4446712f2aa42c899110a9474a69671610a94ad5d16d12d20444a6a0da529a613f26a2ed23054a9e44ca390b1134fd2d1551a68e83787526a614bc9592725446991d4447f13546ccf2cc50428299a6a42cae84744b9134d449d2b09f93b14d49c14e919962cd351a617e959534cc2a42a426a699269996e10f1352dd332741a6958aba7e0b24fc878974e51f0a527e1465994d42d55254ad)))
(br 136
(k 10 24 0x3a88f96e09713d4dc3a95a22c4392b2321c43e9491822dc5d88312b24a5145693529ccf13f2fc0fe13a568a510613a538569165b8bb27e24a4c49f8a121c3d90b09793f1529e89e95a2325c42997f4ac4dd1d14914e16e959472745245d8ad5144642fe438439025093b16e16e5687b4d4cf2cc47c2564997e4dcbd0bb26a27434c5b84ea6a8c8464232389132729e8339420b20b2ad91316127a3485d9134e4ad0bb494b326a9f88c8b729c17692a6e03aa322feac9392fc2fc8f13a13922c8c94e9589986994e29e4995228e2145684e5a10d087717a2c63aa32a38ae2720d269b1615a5484c5392ba51c54aea0d25b4c89250e25d49883a8a504b95a2343c8a513d165710598e25e852a6a8c9760ee25c2a4ad16e1c43c81421054729c3c8610e22dd19275170a126a11646422c29d3f29e4dc618ab232508bb4ac2c22b21a69e85395b26eb09254fd3309f98f2b29999d3224f42756d24aae92b2b428440855c339429f8650a126e08b285610d329e98a562ec1a411915c3087755d5b1394dca3a7e20c7f16a0874fcce99127a5b42d89ba56548698ce09d22623d3f1063988c9350ada324f49c92b4fcbb2b44dc4cd3f494b30958ca2560b31026993f1391862d5a112e2445728426a2844d84f5132da464538b34e45712e56827a9c8912857506917546445850a620692b44d0cab49251528b99e968951191162a28b89791903e84da32978ad2ec4e45b86f053c9c92e3e86915a5d8528b21763c8a49528ba7a04aa329784e91926265a66059a6a4ac9d0952325e8a947c27a2f49a89547cb788f88fa8e5bc9199613c1828fabe23e5d926056a7e5980e216a3e8a2926a3849abe1263789fa621265684d9330712d4a28ad14625d2f09348cb30cb0598c11f5490f28b976052a568f92a25647cbd2fc12e548b72321d4958bb08ca6a19456c96991262664645a90be99127e9e86d6148986a49c9314d496ada5495a1f42562d48e93112b27410e6189a89fa924b82d8b519c99a7a12e4d86191312625c19d3f2b4a9156508a485083196e9585b92a458256475b9254c885b16a0a12554913d1a4c48ad12b4e451ca4ab226627e4aa3212a12aa492d28a4097e2b2544b295d0670870ea16aa38998b25453d2c655c34d2b1192ec22650a3aa48285452ba9885645654704952454a7a2ec0d34f48997613a3a92b4649889ba729f828a5c51913d2a4b2a7e4749c95a13d564b9a5a2560ab95f28a8c9132725d436a8e3396323a4dc9883385908134c475a326e5454909309d1f49c8590a3a325297627224c409512624f4ad09c86712ab69310d3524a94d4b305142a551284515312ba194c6a925e451c24419cc316626ca10ea14255c590b528e32814248a92388458b316a959311761422aea489c96a1e4598fa136142599312a53d05b4bfafa2849ba7227236854b3227abc95a0ad15cbaa5a8b99e8d82d256a6a49413525ab28ab11e32d610f625c1c86193a14e0934d49691d26257425a49ab60974c49699130a4d47b33c2744c43a89694e4d53f16e6586786d18b4fcc313f54c4c424ccf4acad1650ea284c69852da32898861a7e1352b4cb256474950479421420a733c55933047b1269a7e19933d2b5941fc269962620da9f87219e29c4a8c29295213113315625d791332745b88e98614b5e40e256abe55c2845693a6782689f93a15a678b726229415a678c22f22944b97e8fa6a1d519013c6194256c13a29c4aa6a9f9590714c44fc751828c80a1275692661e48fa6a26ac09752babc824c508f2565250970ca5b4a92f425a515311312ec4c4ada4a2f210ea18494a728a14217a4b85d91e0d31dc871cd2da4ab42182af98b0bd1b54704aa8e30c7f4640e60ae618bb29c4c45d87b2b49d0850569395b45b4a91ec4c4a113115261856af2494255190ad2eccf45d0f)
(br 142
(br 135
(k 9 21 0x284618bb14d0aa92f51c998b7464a7044a322ed2515205a50b16e5e48912a4cd3124a51d5d0a92c228447d1917e055c57c2755710e34d4547d191521254cd79034d795ccaf9632ae574ba99151c1c5552540b729c1a68c97e1572aa8f9852b4950bba8e58d2525aa08284890c78a65143f92f2b458ac267817533c6195718f32c2246f17e25c2fa8e1ec678d329d192824a9370cf0cf19644824eaa95a99ac22c45dad220414e24c5da3204bcb58b1554464cb2eaa39910a995f1735ad192fe5d57911959c9bad22328f912494bd018a325e422655455c1344a8a12a44c94e2ec58ad2204137225690b22fcbd0be92a8c8d3b4a014489126538ab1552f43886d13220417a538449964a8bf0892ec58ad2cca8e575314d4224a082245ac16eb4aea538164a74b42ae53a72989250c104aaea4b5312aaa0a8e0f217a968aa84b4a717a4c56912d2c6ad8d30c312a2fc264d33042f46d51c16b5a4ada8ebca320c34c46983b9824e4658aa9452f20255830eeab94e15a9c9675a51902ec8929c408a315a2a44aab62849d0a714f08f2aa494c308c9822ec4e9a6285475bc23c22451c8f32c698630da1765b898952588928968538ee2247b07b254618bf1424d40fe568a710a2844a8968a130c2ae5389725a39a8e2eccf028e698bf5ac304b1a9e2e22a44c9992f2a18b493925a1629d85897abaa6215d4c52505e92d5ac3186d058985174698bb1dc644ad85398232298a8e12a32c6f07733d1942d17)
(br 141
(k 8 14 0x12d2b426d2514625417ca116f1bc92844a7a5049893915a5d96612f2ecc3054c37a9e5d9961522cc34c15a8b84f24ea795f25e4e850426d172249a844a56112bc87927225e2728b9965d96e22e16a598458b34c445c9c95a5f9330a38a193128e2d5171794f49994322657d734d42729a82453551d251174aca109326a6e4c499916a27a09528426450a4a8b892a6a1175d531504958d483b88b9121a5251252845e531095142c4aa2ab84a850a2e4289c82fa2e4dd2d0770a096e4a83b95251496822cb124651c4989511709a254958b530ca116f04a8509168b8ab6045a97e0a12551305f84d8e28b97605058155c282c093a5ec3703b87126e5089b9260b2448b60631946d06d44c224bb08b2d4b3524cf)
(k 10 27 0x5c4cf28e4bc47c2a68f8cb0da598bd2dd1915212a15a11612a3c99e2f436a322323d84bc25d1f11f29c5fa321962845fa8e59a6a17aae93713712e51c5ea162662de52485899a6a1334d4a91164accf0cf2565f9470d4853a16549892720489765e898966a492b47c51cab89a8cca920d32c4998524971a62b51f2ce4ac5196e0a147cbf0bf5c401dcd30fe284ad2743ca6a0aa93a2b535224cc8650b503a9622848b1124cc590184ad4d432976266b899e598684a704ccabaaa8f9b52243c8a101c5470c4aaa8f8792dc5093a0448eaaa97e2c4bd4645a40b12babaa624e4ad0ca1c44c59d0519121622fc544baa3e18667a620c12e298913282698d6a72ab8c48204a90a305493a574409a62c4ad0b21524c871051b1244a62b188f8a119e1424bc2241521dc6333cb58ce96233a5f4618a11a68f83f8678aaa3e448b11941d45889d0b14c47155c9702fc6194e2d669a8e51a9208908933c4d557524ba8a49930e25c5990ab8ab99ea4b3a05bc3fb42274cf1462d5496a4a093952c2b42925e81bcb192e09b25d6b16b2dc6784097e4d55503ba920538bf55448a922e8bd1321541d05b14b0c1146ab97e2d22fd3513424416cbd19404d97e214539821dc59a922c59d1310cb2624095a2ae1c12ba5c55716f544a598106f264ccaaa102cea5e33aa0856cbd26aba9121e49c9760d34c4b4816e67c89524ad9710a497634d6904b8bd83a2645e97629269a62b5b22044a928f8b119e2e28582b55725629c3a87906f162388652ec29c1bccf5bc13a3f86110e698524b88a5ab628c6f0cf0b25b85d8ad4d40d35555728a312604b4a92a391605895b25c2d6a4a3e44c5b8cb55c5a4a38b4a924c46084d8b333c525991490c4524451535c4bb17142c29c08a379762dc2cade05fad24c4524cf51c9c85ba3e5d4858859495c42753534c770388538539122d4bb1690cb55c971465fc2caaa12e2ae448ca0d355cb11694bc195812f51945d2d012a4794e698a11122ec09942c8927a147534147464a75a4952fc146cc90204496e1473049187b1261bd992b6514274ab16e5bca708f4f4588d31730cc96951c5b84bd9948c092379825391f2ed492e212333253ace8c8a191f27a4cc2250b12e48cbf2f4162a484b87f2d61e4368bd09d34d1f2660b734c5a44789791f32c3189691f2b66193d0c30fe60a924cca70448de5d81d4664895249997e0c325ea393d12325e5d9335ec1765392b5c423e6192b0891765f93359c2fd0b2cc17a5faba1a6549350389ab2cca49770fe28c6082788f0fe304c30a396628c12c1d42591e1745fd3530c2245f1354bc3789e87b16a17c4486f2dc28d770853042923053d14757cd329c58c58d692ee10a6087b2fc2cc4bca316e1660ee2cc4594e12e2b8870da1ec22c4b96e0e2609a65881a49cad20e2a484e85696925c29cbd30a1b519053a322fcc102f4306aba922c692855c6f4b49706f17e31831946598b70a897a07f1431bc5faaa0eea086552430c851512b69683b8bd0752ccb8a32538a892d232568319964497615b57c2aab78cb2724b829e65a7ab482649e9472d24e5512fd0b45d27)))
(br 89
(k 10 26 0x4e42a62a69796e21c5db3e041aee15a979692625b8bf4ec9593f13f42ca38b51360d242ca39350ad23e16ea3a7625e51c56945284cf0d306996e30c5f9121862ec9d2660c313a2b451c2d82747f32c9a9625b81853316d4e4a389c89d52c4e44e46f0c0af652d472ce16e5e95334d1f0a397e19947c8717a5da5e044a5e112498751865f89d1624f53f0b74ec2ec2ec21c56c2fa7a146a3838859184449132fc17a5f92e9f83a853a3e4cd2b42c1bc978871452a65ad3f14a53c0972ec2ed7115a2e2698de2953d0bb15714632c3f8de14929c8751c28e12e136a28a31bc439762b40a32ec6f0cb12c568a54f48f1b50750ae14a5d95b4fc1742582b8de4ba1616f147524d32b65b8a289a9762aa1395242f48925c3c84b91a14e2ec7f0891764388f0cb2dc2ec9aaeaab826a5d94e5aa3e04fc7526aaba8e12e9c92b15a6184e45905248913652869069234bb10b0bb28c568ea0bd1c41d5490a51841c53d47cbf45c069020c8f1a4ad1131e42c4415c4450830454fc4f4d32664ac5682292b2c4a11692241263a86716a2b455c9d0f2284311490ad0979065d41d54922d570f215a26c2929f88328e508fe1570ce21cb3a5e4fc959172ec4f4508752d451c349491764ad3316424c2e823eaa95b28e5c4891624e40c8932740832243995a248b5020ca38ba4ac1fc552242b63086a124b694a0c22082b4892840a3aaa5d9123c86048915a2da5882b4892845a8b29a99e968b584e53f17625a2de2dd4906730caaa5e9e941276023a7230492a5e514a7a6627aa49863f8932661862d8c116a22c2c8a329c588aa83a8978de539a604e91aa4976a3825432c55469a922852f29c1a697a664381629c8979769e9412760bb1a45b85b8ab32c3b89306f16e4e8b151c8f041049865a7ea3a925d424d6f13d56c588d304485b2463797627a5b86d0bb1829992e09f96f1494bcbb091a922ac2585710e24c5b84bd3f0b661a8e12d5257129c5883aa665e828aa4a7a5049d85da66b3861866429d3929a4f53b09ca76a3a922ed1f15a11f34c61a5606d282254932562f45092d276276272a484ed4951c958bb47c1a456a5e5f82dc19ca70a716c5e8de14e5149c91e30c3f85e82d6aa92529ca48de32c2d6538b54b429c870771fcbb1252925f8ab85392f091aeaa48bf1494946bca78aa8d214529d6f25eab8919965dab61552962960d2378892ec1ec670cb2dc6194e0d094ea38928a70bb524b88951423792316e4b83e84a8bd55411e52ca4aae07d2ec6f51c3f86596e4e84497e07514e2198d037a925d8c14e41492ec6083497a2d4a712a2843f8c317e2c8b88bd0ea32c5b9621862965d8cb2b53d45d271330b632c958c3097a9212625c51cd313a9a89aa721a695a3e2564bd270c10c313519c2949596e24c53495a5e28eb19390932b51f01a52f21c2342d52f1dc2ae9f91f24c24d231474b4bb2fc61ca482922da5e2d4af8950da4cc6052528aa38bd89994727a495535c42aec686454718d55d4529a29ab885da7a9f84cd470b75253908fa8a524979252de4cc96a5606151c113604ad0871e4a12921429583392b4b419c1dca4a5621c39a3e0c0aae2d4771572741dd490774b4bb15716a1b41c4969764980ce3e89510e4b449a8e1625ba729a8285471474fc9a8571352dd2333d1b)
(br 94
(k 10 23 0x1366192712a2165083784f46f25e534a09590afa7a27a27aa2a92919764ac5884f4bb26a4ec61a5a08b886918a322627a13d2258d09d27a5ad4d22e6192509f986a284fca48a311616c8f06717c5d83aa5e658304c34ac2c627e514c313118251a2e4ec36a534c34bd2d51c176d0a162ae2d45542ec1154914715c93aae2d52d47c2ec8329c25e49cbb0bb51c4193f4cc8d83a92723604da9a8f8c116929a969230b4a5ead8a711345c23c56c6092d16f524a729a292979672825c49591f49cbb0c12ae4b5270da2d44b8a3524a989b12d52c8d94515729646d1f12d4ac2862194b28a28c8fa2e23e45c9551c25a5d84b92314e2462eccb4bc4ac6592512a93a665b84e85f24a09d1532661643a91709992e8f9120971d45d9260ea4a8449065b8a3162658969426989389e92712d0448ea25a1c49e828d3f1563391349c49c59302a482b0ae27eaf8aa93f4ad4729c28a4486d34c34c958c58ea85851c29d3f2563aa660a127a49a365f84e85f10e13a3489f98128a49c4bc8725a28e8b91224e45cc108747c12d0b041820c4aa3e4e92525c57c9f82f93f13f4d4a989751c076a38c122e54c1eca0a7e4480894d53f1824b54712e5d860860abe8f8535a12765046851f25a4c44197918226220d0b1044c416d4c496a8e8b8b3a9a26a53496844a4a9f92b13f26a5fd1f15ca730c10a06f3049d09d2ec1cc4d0c310a2342687d12a2883289525c3d84e96e538931625586193b08903d9352744fc932843b84e95628c2747513f5c4971760ee5ecb108593a4d4378b145c2669a92f2be276ad94d15f01791225d810af8672241cc9710a1d44909da66b4a7e29a45c7b14527e58cb885053f66405f112afa8e9a93329a4b53129c24c9984489751cb732c112508bb2666981964b89542c5b8ab146089216d086d04d03987d284890711b42f0710f428c7524c4cc21c24c428720d23a84cc430f64491f4fc16901a429121a450a5a2161121d45719ca72fd0f)
(br 139
(k 10 21 0x32c1a6c693f0658d355d4527249425c32c8b2c4a700f9863f819c2c89555445838a8a4481bc589a627e6193a0a7524658c682c829d5b5249c82cb1a29251d6f554770591960a4a86458918ad55d5b514bb0a30b617e1965693922c0b625c9d8d32549d0b22c45d82fa5dad20b22fc5da72305490a70ce508226ab94e2ae699430ad5cc4793b0b713f634bb85b96225ccb14214e51cc30ab90e2b644d492fc774f433c2a653aea23c5d4959672fc1bd1f0cf2dc2ec570baaaa6a55b18351c32c4d9271a6c58618cf18232d552ec4d8a10676a49c85fa562c43a851cd30c12ec6586996223c14e6089b2dc31eab99e2ca921a607b29c6095b5246782d47525c5682d44ea925d82c898a8e5186212e304958a507a1762c46519e2843326784c94e16b624624a3b32292c08a7aead088f8cf2dc685c109fa92d68b2274450569120de1fc2ec9711e2d65fa8e132132a38898588ad1474fc50b4ad08a49121472b49d09756ccf0971762e69c82eaa65549d853a8e13129c891472fd0b0a999e1a69f9672b60fe4b83fa4e1535ec4b83c9125d8ad8baa92b48a38a3a1651a7ab885b85d83d95a308a102fca7aae5ac56ccf2b45551f0bb2ea338aba564bc890bb12e1a6538b70a356c659629a8a485d8754f42950b0572b61772a62ec3995b1654903a678518b489b524524654508ad2d25889d4e5471470d319614e5f8bb16a515490cf14951cb70c41c4a38a10678b7624ad90b3020ea33c664a390b2c56d1394f45913a22856c8997634c5182fd4729c2a6a399e0b734cb191319619e5d8a30588b533ca716356d6f06793a2c45fa160ad5ec5a94704c45933d391495a42fca34f5710b18cf17619ec1aae1629c9754d48b4b41960ee21c3197e5d8951b42e2698cb0448a329411223450c5194a304596644b97610e17e1825d85a9a653b0a2e24e85b8609a61965d9620cb12d2fd7128a0a30f6264bf0fe21c4b4bb24a2ca1613951c32c5f9a65bc4e8a110b3042724c545216618538a118621665a4a09d32d5b08519657c9d96e4a829cab8ee49429d2d1422dc1cc7b07325c5d8c333c50c6596310a54cb98a12761712ed2d1620892949d8aa93105912aa28ee14232c6f25a05894a28c6786f1659902e8b11dc32c6f5c50b07715b2ec85ade3185d8d30cb2dc5f8c315709d96355cb59430b2448970b71765282c499157255310bb05f30d5f29c3169d92d14225c6199e9a82b4528b75149a86788f12a19e28cbf2e64ec588514bf42c771b50f)
(k 9 18 0x21c4993947c97a3629c2b420c49aee16425c1b44995a5c4b193913a2fd1b2dc1ec2c847c671572ea1260621a63093947c6d1574cc4b95a2851b0935542dc50906678a38b715625c58cc313f2846914a2b416312ca11bc264d306724c2945fa761865583d8974cc2ae6996e538b989d23608755c0e65597e18123644c4e95a13a9d92630c0ad2647313a53835855c7313a1e4930c54714718619c1284e89a5099e16e25e2ac498b70d625c06f1261c41c85122415c975a45283151c4fd3929ccb02f9860e630ccf1a627e0be33c24c4b97ebc94212e65834cc3224126698ab2942ac1dca712e19e25c631965b8538cb1a62dc3393107a14e678832745d425c690da0d20b644b0203714a498a707711e5584996e0e6618690890895e54d18429434a7203992615c2c99e23c2888709a25c312b51f43c4cc29c2ae4ec92943176a389aa6696829c15d3b4b53f33c0a14cc4994f1352fccf46c25a9991b099a5a5396e09fa76274478bb16e5149688751d2725e19e1472825393525e698a10a38a38c3634bc9394ecbf061a8e63ca4a360a719c33c9a89b16e20c478a70ad4ec9793934c29ac69451cc14e4992714d2dc52829d4d24eac860cb39554e42fc5685fa36a2a820d31532ce8da8a173322abb322ae988a2b0e5ec4c56313b0da9c8a54d50f47c33c55c698c147c9f92713551c14333ca995734d5524a9980a11cc4294e24c518ab1453050f28e1dc4383393b2fd0b2552b)))))))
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w5)) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1.result
