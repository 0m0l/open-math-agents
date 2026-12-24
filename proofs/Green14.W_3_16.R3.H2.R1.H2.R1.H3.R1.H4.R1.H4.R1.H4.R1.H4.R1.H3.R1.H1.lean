import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1`: the innermost unequal reflection pair
is p = 105, the pairs inside p are folded, and 1 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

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
theorem closed104 : ClosedState 105 238 ((Nat.lor (Nat.shiftLeft 1 104) (Nat.shiftLeft 1 118)), (Nat.shiftLeft 1 133)) :=
(br 114
(br 97
(k 10 25 0x146286908852a62529b94b15d097a924dc908a5a86286bc8b925256a4623e938428ad46417256a724946585dc246a5ac62929394f2b410a08b20c3f8b92a69396327253cad23e50496a8624692829450c54cb94dc4d82884a5372744487b06d294af32c9197e2864a435d191c24c49295317e53c659468a8939820c7524ac8b91234a44bd2707b55d3b266242252252242b494d32294894952314832fe1e4b588d48c5c95a584ab8549451729684a44a4ad16f51451479262918a32c29282152912924616c1165c854424a5a494469494a422c9d1152621955d0b92a4a350ca297e13a8c8468a488d1492bc8fa52534a9879172608c944c4c44bd152dc48431c1522145555713d20c136378b61445846511a9da52454c113b182b59332462ae2428f8458af88b4554902b4c1484458a72261828fa76089454af08fa2a0a2c59460c74545c94527a1829d96e4cd4314516122a4fcb74b48c8969412520328d63496f2861ccb08c71432144e8c5524246a2891891a8aa496126a484a0a3e0b70f62463046b08522c832d657a4a8785f9410548852fc468548f630422cad15e0bf22c60c7b13e16c834dc2349b8215272fc35c7b4b44a452c8d4bc1cc32a3e28e2d64dc5294b5c496a1e11a4dcbb085045a6e214a518a2a418e9796210a938af13a14a25a4484d82a47b1fc2d85489d22c112252484a51ec9395e9b97e0f614a42a3e06f2949f95a25a5b8c1007b5a5372942a4c12de4fd290a79554a4bc87b574a188fa925b40f613aa1a3e4dc9fa8a2da2de4a4a528a2149fa421521370a964c7b29e5297727e2864289496e96a1e9d8484514908811cca283193a9b84a8ee0632747f0f65789b0f224c4548b11a5f8c125e2dc568a323e6582d82d95e8c8939251314a43143e8948a34c49f82da4e262a99210ae5f894898a4a40845a8a1690a50fa9497e1e4628b4a8a9684a44c5534645152d2351316b0870c116d6d282282358a5a2a10631c528a914633c5ac2a4518a64e92926c4b4a088aa925145f4a2aba32ab282a44954c1e415c832522754d0af15d2cac58e63d85f84a4bf28c8c86ba1e07b2b4c7063a9231440894b325048d02787b15c15d451411671ec9d91531c1523d8a31cc3105b1634549895b27607d20c7b11a4649d6dc08d106274a52723d89f06f29a5887907b11656c3c89b13a27c978b17142bc5313115e2e8528c113a27c6707b21e54839939252664549460f2514468a50fa4a41cc692322a4ad06383e93a3d83c8e6143292639370731f454820c11c7b1e46786f15243c9d2b42a42b45898e3046291a0e651ada0af07328c548f628a4844f13b5044e97e26e8aad213a0f65288b0c726c4f83d95e0813043e88c91611a3c84188d5bca98af13a5689497e09b31c5285293a3883d87322a51b3a0732ce4dd712fa5bc2b83d92f11652cb596331c2d2419a70ce5ac908a31312fc63a9a1ae31c3f0790e66781e4ad1162c4608af169534528a6912a282a431c7b0e64684e4a31525f82bc548c150c2989b11669c831274552912c23420cad1461e4144bf03909d9265889f1122fc514a309d08715ad397113e46a922962fc4ec63a7243caf01854521e5686d26209d5146b93128c608418ad13a28caf4a42c45b42d90f2965689c9461061624e89f1123146087a12a2744f22ab4822c4e8b631c4e4a34646548d11)
(br 101
(k 9 22 0x4a44a4a52728b91109b2544c88898e49c518444872ca2c68a95f2a6111304cf0ad2224ed2f17620c399430fe24c458a315e15e5ba224d42dc4bc6793724e5d8af10e8a85b9b2a081822ed3b1262dca1a220bb4452712222257852a62909171171172bc1e44c8909452bc6c96e22a2bc0f29896ea784ec6510a6043e945126438564b70f2488454bb33433457a4e29e518444af131222448cd1222225a4428992422c8d92952d2845c816e54c518535532e52d24a4bd2b0a34d4af94105cca9a2e4e45d9454b49387f23e5053b25248433c12a57a5a276a285b94523ea084ecb7182988930bb25a938a3444454888304a50cf2ec578b720c20d170c6a2e28a889412d226e8a8d91cd4b12125a16e10e2bc2b4cf0d52dca990624c51a222228f92b039a968a85b95345ca1028c4d89114a8b9410b91328a8572424452d1822b409945c4988b92248441a5a075505110a9a5a8a96e0e61451065ba5aa582952d33c9ba364b824ca985ba5e4285d10e4e42dc988792e45781e49793225e264970932744a44c9722e2508a515e6689492f29651c57a4e16e46ccf09896f2dca589989b49c25c9d14619a5d81469c92e5c8ad8a12bd1704a8a515e264b715a23693a228c86789b82252d14b4a5171174844dca5a2a10a8c94a1174ecbb1170a0a422669491523252a4e0a29368b8d50f624e4ec2ed1128654c9312109d936888fa50812ea99450854a4a50a5284b70b708a93314a1f4448772746089715f266518b745c9d85b9aa5c824c50a564dca381b4931691cca28a5b0656c2a68c87b0854b53309d0bba5252a868b8a9a7666856455412490a5a3d84b13a2be242a18ae2668ca2e354af2fc2dc0b74b4a187d4c4948bb15305d8934b4949322244a40dd4d274349720c61a4a188908a2a62b91910e5dcaf0469222bd2145cc9)
(br 93
(k 9 23 0x9da421322652b0c620ca59532864a49689ba766b89597225666a5e13e9c84796e23250d2709b0a28da9c88c8498da2852f0b71692b6968a125c5a54b0f633c4b54d1312bc4e41ccb74ec4ed4345c3349da4a2766085089695728a286578834dc1ec8d0de33c5b92713611a2fd174441634bc9b8d72924b435c9b99e19a8b8464cd2dc4dd271c2094a324b49322e264609472925ca5627d1511116e27c0b718c9685199e5093b4c428a28d7713e8b80dd1733412e88a6e093132969452e41b45042652f13e54d150a30f25c87b19e49d191922ae4b418526490929534588ad1525b91713e09250845c5189f25e5149ba5a2a68c8614932d64dcb1a424b9c28d80c11534c49fa2245427c94a4a11a9d83047d136214cf52c5189319b1291532345c8429022bcc11934ec378a19260960d24a492926142a99462620d2594cf13145c24c8d0852c41cc9087d27d1157cbf0a106d0a8a9a2528d946a98468974ec17c2841cc54a761522b8f657c0d25089915249a2211b534889454945dc908a311b44446d5328a142b082864a97ea688da4a67812a889571a43c8a92522a6534949321945ca2e96898825a8d95b29e4fca494616c90a6a55ca384f8a393f0f6988968732ca46ccf44433c49d3145d1909d8f6534484970ba19c0f63e99e57c1ec7112113e55c8532513)
(k 10 30 0x4ec4f856a2e51caf1064ac27c24c4e4bf45c4395328c97828cb135c45c9b04b5172bc8889f0b135c22e162a283f1325089308894a0972ba5290f514458252989392324acb59252349b2c6354bf14521c4885f93122e58c8c9152e42725f9c215128a4b52f14511e8894314514a464a8aba45450c988e628a5792935c45c8798a51a4615745c3852f2c21174b4b909728ca59451454849122e5149c96118255ca68930a69c28f88b1364852927e12945d431172429d82e51922e998a395326a534b09171464eca292924295925090a868791122a3543996e29c0c697e26ca30c11221b2444a513a464294a113e52c4589310e988d718a2b45493b19249d2333c02943996b5151112f0e66b84c4419624a445919136314568af21e428b91c29182bd1124247c9590f50c26288a722568a887a66518cf16e4ecc709194607d10f08b91928a268a1a1e12e35a5a5c8a128c2944cc1bc3c9464289701d9465089691647ce10b958c43c25a1ac972e4508c91ccb70a51c204338425c509411c25196e1c2a78708444a5232384a319248c608c51f44b425d1913e45c9b8c9246488039244a350435850a3223c25cb9296324734c49d838404d29425c99085284294a9384638914b4384c192f22c8896e1c2a2873098822e488c54c4262269452952d1625cc26246458a9e888d92dc919460c69d90604c85dc0ed6b53c9726a1ec2c531384384a10972e446894a3258c3996e02443c8d94c4a112a1ac4c81aa1c49712a96972234b71522b45894648c6493b14a4985684b460a762e62660e6bb9414ec48452ac687888ab65343051722a0c630650418d632846c9392524cd3114118344494a3210a24ce12dc5482dd1916325c1cd0f1625c81424b4a69174c41cd0f1172e46c8b12dc7092328c9b028250898a464ecc125a4cc4945ba2e4d91908c9364982665081a4a12dc57c9c9334653128c5489b95a31c628c933c43c2321b2464a128a4893b2962948796e0b746443d3b12e4d8c929c2224d8732323144889349c0f62b64d841a5e14a4589329a4e460896a621368b92525207329a4a48b88326c23e4d92e8a887a765b8a13351b04b841a762464595b296888304444a5126215290851424e850838a22a28b926c0fa28411aa28a293e51d3127e88827d115344994611556c9486f04a4a32b6968c926a43c7b0bd96b2ca5245095b0a1204a3152514668519062e44ea46034972384a303ea52584408cd2143991611522c62d232ae1ed470a32528b94b09314a9d8234a33054316913124c5484709f28426c8d07328c588c549413e4591113a564a4896a566a825a9d858a2e5f828a518d52c49489b19a1aa608b903d92635422cb127626cbf03d8a9252265111223049748c09948c7b13e1443288725aa585ad2313b26c9092910625d0f1114646495e1aa494a18c10d60ca454b594304ba222fc5289348ca304549b2fc4994246c3d85f98a1822fca905f936a583151108124a54c949462648d8a91aa968508c52b48c8c933d13))))
(br 108
(br 136
(k 10 23 0x2b603610d3b0a54c44c96e20c9786593b1fc0c64d88715c18e959261622dc3e89524e20c4c97610e57c4c45c89e9824fc8d13154c11a438951d228a6394a16e07f28c5c96e21d3118953c9d89eaea172a291a0754ec1d4a528666c4398931c2e448492a762765285c99653c18e988b96b42e58918921c7b07533c2e56552c176a9a4e14724249450cad19e5b867a568982ecb90bb454b49131365891d13f262125304c72be4dc9d8bd1152625b84743aa3658c478831474fc678224c713f28c4b96e10e28c8b17a06d4aca38938a320c27a24a6260890845887164aa88f12159c3f93d146254ad2942a46581eccb1d223c790aa2f40d4988890f245446c5530423a368970ad1e47496e4d8528262a39060b24c51d1314ac50cad0c112e4d96e2c5131760751965144391d16e4dd3f1131766084dd3f14a8d8a38b712b4ec44d1d27a4e49399e2368a814652a3a1472dc6d0792b2254a59131d41d44a8a32ed312e5412ac182468ada3a1e425c2342949b0961d41d4790972b45190e5c85688e92e4c88e9850a30a3144b91315bc1d44aa4e05114649db1097614a52ac1bc28a4586d13a438792c41325886b0772ac4b85184ea621aca28b78a32ac8e90e07d51cad20c1562549b12f294162258264b38ce0ca1625291b4748d0672569c8558ea988615310b924c5392e13608c4983296229c2c449a4e4185883d85494a558730871672ac3c89326c2c4b91556bc24c55b3a2ca093196b191b5548d0ab23a4ad8b06090e1563c86592e9884d84996f2ac49c8eaaa2c48aaf213a3044985493629c831641264688e3a4c702b4b921c418418c70de15c2e46386f1a4b294a1723c8608cb30a2a432c5c8ae5585588d98e27a31cd19728e99e9180994e4608850ab32c870a91d5272fe07d57d2b02a9822ea9d8bc93125e1574ed5513148d2b12b19c09d4c4a7aaa5d411a2055510a60a7218213aaaa4e13b5545553151457d1326c33c5584687d2a48a855820c8719628c9d09726c1f5155541f429c9593a24a5543e936918328872c40e65b93f16208665a828e85148126e1264d97612357c558558ae2544d83046528225e48d5f0671562b84594545432c950918575548a89b12a2ac7511513f53c608829c86092917719e56ca293f2769c93d226ba8988a2a720bd5552324e5957117901693f6cca5aaa15628232aca2b29e84d8574c42ac6792a24633c5b9291554bd154ac1d455849946116608cf2ec2723e9431434fc98863846a8a1f5550890870ca9f8673626f41e9a530e28a4e8a2b1a2282f85d8439962accf2b616ea089b262156918ea27e146988a7a5e2aa95828d4f48d15474b92fc4ac4ac9e8b12862424dcba9391775542d24e43daaa94a765b9230919214ecc70439724854f12317e2525b8608a50e917e949391792aa1ec3588f4ac5e45dd2b31c31d234ec9b24a1822fc10e639562e410e908b10de5295b15548d2705c89726e27e55a7653c8a92124a49c378b72ec21c11a4d84ec8d294a191531c4583881ed2331c8a95613f2acbb0b1a8656c9d825c45a7a5289ea7e494b74750f)
(br 138
(k 10 26 0x3752f06588b2c64ad2f2fc4184da8e2365590f14f524528cd226292a19ba5f88f4e48788795a2fa5245096e32c8d92b0dd4bc525732ba196aaa3a2723742fd2f02e458ac646d392f25c5375142c4a98be8dd4bc5590f14225ea38cd2aa44d611ce2364cc3752f1ce0bb17e264738ab28e32d3926646d37040a72b0ad218e29e4741e4ab19a6586e8a5a925946597d142554ae9610f253c6693227242822c5c89b4e43c9462922e4c10b9196664979615a48da46052a8a584b1a4644d250b10bf1a54ac338bb0c71ba17e5c8a555448a5e20c29d712d62840694a12ec9914a2a653cb104baee3045f96e2c61432ec990b7075284498b9555b90cb1832448734e16e9ca5e0b12964b8bf2f4b8a6e065962304a113720ca58a314e31c67a8e1ba14654cbb8b58a250d4b1262fcab0b11552fcb1a3a39d31048cb18e7334334a5156a4a9a04b9765598326e5345352f08d95649497abe08e82da4a5d89b26e5597129aa986090e51c918a5022c3291d2c48da462463d8c11762e42e428c4b9672449c8ad0b1474474a5075514ab19b0b119a50a5e2624741d5532fccb05d8ad2ac5294e1432ec978a519a2e49197a17625c6e8569561ba8d86e8f60a117e1429797622c4394648c5392616232c518ab0ab0952946ea360cd46c6e8bf24c28c989826385892f14615603e94623c9794218217a5195648a620e615358cab16346cb89470a31472ac5c4830bd2ed312662369785592f14b58c9744c0e646ca111e5548f93725e2264b84bc25cbb494608a310a9893926c4fc9b93325e156989720ab21c51850a264c51d19a2621422a44bccd5544fd1323a4e4bf02ea3e47454c7316223c5c8bf12533444d332724dd0f2dc7382ec1d48989892f2ec56a3619643828c97a624788128422cb90c10e653c3c94727e236a28a4a4647c1062262b92252420c4a94a1e5312ac5d45591347412a8d9ba39c28c608ab0852dc20c98a9623a6597e67a8225627229a4e48b11d5dc5d5530855144753f182af832c2e97b4c4b68678bf44c22d1d2ac2968996d26251d6902acbf50cb095b29205591b17eb88b617617651c5f156c7850a3a9882acc117e15346c0b65099e51c5e8609565d85f96e8986085b95a07b44cab19a51456d1d18e4bc9c89891d1566588e97e4394d50426c46cab04d916a286944391b4c4a1a822825148d99a2ea2ac32cbf25e664c391b474a6aaa14a25e22c638419961474bcc108b1825f8a59561229fa629b85584fd2514155c9c96e2268ea1e27e19a92a4639d29097a821969190f1ce156142196978c29b84756324643cd2863833d632dd411ce2a8a38a71411764c4668cb2c22c4a294219a4c5370334bb2852f15f0a31bc898872fc0bf21ca10e64c4cf056a3a31d231ce338878e717e33c2946949908f2c45585d95a508588509762dc918438732fc878e70a51ce2b4988a319e4e45f8bb23a558a223a28a47447d0f17e4dcb726239c6785b93732c668bb1948b0a39562fc15633d432ae2ec5f869504a794d25e1569b8e7246608478a185ba265154126239c9192f1314dca68f237521)
(br 142
(k 10 21 0x113146928c28bb8a1a3623c491210592dcad0664875dd2529447ca19392e430a484a52c6658b10b59961228992514611310e5b94a2c53f13f24a5d85b8a30a532ca193924a2864949c9220b428c7b0b91e407b12eba8ea28ca2828c9114a47d2544ccf0898bb30623c65843ab228d251625753116d13906556c9f9751574f54508d0a1b12a2b0a1364c852425ea4aee329752ae56c264baa420bea9232a72b285f53f19e9286583696e0cb50c9784696e14632d75177264cf0a316e0ab33cb5996ac84e8bb9325d5290a310e2ae5b93f56c1369789903297210cb725c0c721c991369281f49289793621c990e62dc5ca62aa85d46696e2a49c9430b733c98823a4a2862ac6792528c58a825f821cb114e54c2fc24a5f95519a4e8a51525189c9722b43d8ab097097a562ce5595b28c494530ad1563d89885693b4949787528a9c897ac607d262518830f21d4aa851a4a2fc671652aa29456851a4a4c56b0871310ca095250929222385f8fa24a1a82446524a9789c8ea12e529326382ce9289294155426c908a32ac2aca531d1b01325148719421ca52b4358a305c9452b45152113214a514b126211f19539234146294b10638ce1452520c17213a5892b1943a85c8b15149297e1392341bcb146c4fc10c2c49293ac291b2822424d9512722fc21c5197213a4895665a46019ccb514ad0ea46c4c8589562a22c52519a2a45386583ea8a54c1562dc26ca349432c4d87d1d419623832c4733c33d7f2b6ba8a48ab2655f024aa290e3355f1321f4650124ac87551575262153194990919362743983696e12666a4aaa97e0ad0731752265696e3a8baa361960cf10e658bb0652362295a0e62565691f2dd4505b8c299e2fc408fa21c6689217428c948a325c4796e32c32cab17e0752dc7316226c2fc36a6248c2262b45583689e4888f0d628c28ccb17e6785899a92a820872dc5587f0974844586b2464bc5389199e2c46694a508ab96513b55423e484b72762ca495395dc2ecaaa860ad272558558afa4a24a33553172156aa96e9f84f447d2510e4cc54d3f2425b85588729c9d827e31cb72ad432940c72652530a554528b948d0f13915614a2ce4392f13d264ac98e1c4478bf1626e8e7)
(k 10 24 0x1465b89b06714716e9899616e51513276182938cd1750b6554a69760874c44a8cd4dc256aa9430a994aa284e94d116292294c128a0e68da624ec2dc8d8c144c28a4c51b2a621ca69492babb89e89ea2614546c98839a26c789d8a2a6244c5b08112aa68988c122643a822aa4c47497527a9b854c33cad28e8f860a261395055549cab0910914dc5c44bc244ab55495a62282a286584ca62508678cb49c3051325c57c3052b0712dc419432fc2364d8cf028c194cf29a608e9196aa8584a691b12ab79562f4554bf03aac246cb94c442811b2aca88e917a2fd5510a98846caea623a5776142a20b5aaa659829891b17a2e4568559d25282ba4f4cb59c624aaa3631211b55567534c18529d20c15544e56b2fd270cb14e2fccd05c8bf32c11f4e5ab52c988b5a7a3348d8569d2a2a460972ac4a8cd0539722ac8705d972214c292219a4d9231571d23343a54906519a9582652b25415460a7a2143a5854ec08730474aaa634b695d0bf25c4298549c0712dd5730a8986689d88b3a49194a878e74a40cd4ec25233c40a9a4c43d8cf46cbb09726c6082ec4d8b146cb70a31cc528875040a32dd4152c2dccb2840e9244aa8a52dc5893915a49c25e13f504b724eaa85bac62a416e4bcb19965694229c2dcc747c52c2dd1314616e538cb10e31c4a4cf20c534159555531625a42aaa99224e53104d8658658950f64daa60ccc480ee658b754c9b94f2954b1628d9270c104225c6789eac615c30411e4a8a315a14695a365285552721c46c9d9361592963a88312239ab18bb4c54105b92b4a40a31633043d9762c65942e88923e5b83d9634ac910911461fc93b1e15a16e55c2eac63989593614e43a822c5132ac4bc33441a8216e2396917631a2ed312fc59c1065385099e32c12260d550910a9a961e555132144c715533c9c8932ac4e4b10832f53117f12f18eaa8e90d68413041465598e5fc5e8b14c412e658ad1822c421ca715526263ac60971294c4cb14e2ac4994215227a60a765289c8539064acbf09d17a2d21165f87917a4c84acc712621ca314a2c65882948332c5099a918136448a09372948984b9331753349fa525b8aa97e1126394f021c22963286a096e264504bb2ac2fc4a48348c18e2442e89711e559531412ed2743c73a4a17615a2b65096e0b756c7b02848510f594b714e27a558929762fcc117f27aa688d8c148c1068789b16228c538bb25e24c514cf12f5cc31c8797e13608d21cc109298228cbf0971cc5ad7319e558215850caacaa49290a3a9ea285348756c31c5e5454f42742a832d4f1f49548c4ecad89b15628a3a5231769ba4e0b2a72919a512361c5094d2b24bc1d42ec9516528a3052308d0ea2884e8951e40d4a105f94e2ec4dca396e4289789b97e92936988635292362de9389d8c10b727a49c8d94d4ac30421cb758c65822cb71271966091b20cab0a12caa38b2841a4aa5828ca596e50c478e932616ea68a199e28416e5592e0c204390a51c45a825092f14d31ccb0cb2c54514729a9882657711f30a4cc418e95dc9592923e559472b212b214a12dca795b0a3956608515474c41d2a392925e6589da4e9b86385588d08d31d450ea51c418c5a5618e5185699e196988a71522360ce1275948334a2b49599629c4c4c730420c9584b95a29cb108d98e9da462861373a49e85b8ab50d3b0c756450d4f16248d0f2941065b867a560e604bac6a09312762829596e5588d96214b4a4a097e1820faa089ea862c5470bf2ec16e16e13b5b49eaea94aae50cb29250ab2fc4ea1e89827441a1e0c7294508b126c98897996534518469631360e220ccb14728426d2b0a129487a4612b48ca70b729a20c989232fc53461492849a625090f2eccd1ba39d21))))
(br 102
(br 135
(br 113
(k 0 0 0x0)
(br 109
(k 9 18 0x8908708e9f89492e45c624a989492e1614ec25c31a5a0e69591758c294ad86314c54c7b0731722829489faa64aca30a530c276418a30a3ae63d83852d232a98c30952aa56c629874cd392dc3152308ba7217a27247a462ca314aa89d5245651f0830690c34ec3b8af23e4dc8f13a9084e4650a91d44ec4194a694428c54a44a44ac645210c34a53b16545d4503494958c15e4e5694ec5c8aa8c54a4a39454b411a1e53b1394a4235175ac47ca99330f24b4959175d454c4689494629247c96865069234c316345c14f4a4a313a4dc969532764b8618f2ab98211f30c4d87b27e13a13a4d97a14a4f84193f2ec54848c4cc8f25c514792bc1a46188923228a548bb22e13a9484a49723e20cbd15e518b082893f54c54d63342282c293325228258c54c8f22eb496e0a254c27c6192309706f55d531069488d0f22c227452ca9879152a292951c4ac565534dc4dd173052502ee4194a2549c8b12dc30a54c9e906bb93311a18cb71624b8bb95e232948a313e14a0be518af1770bc95518a2892905b2f553020d614ec554bd60c318af12d4cc97035844ade4bac6a0828d7745c27c9b8a505e93b14a4189f2dc4ed3313345c4b42f4a9a9e234bb96328c0c64ec972bcc1053c12d6d25ca095e15e3389f14f4b45dd3b48d1b)
(br 97
(k 10 24 0x18eb59122ed2125612b48447d1d48c48d2d06915314708719c21ca758460d750bd2be50458521124a11492fd150b0912474a0ab229625a4fc8a86f31ca912728e7082fd3f28664c8a9331331434fcbd08d2528f89faee22a23a968bf25219c4b49497a10a9fa462464cc2fd6b1621024495e2965044d9ce9c89194717e2f437895a2a474a518317a5bc2822dea59122debd8bb50c4fd130bb51c18e4dd4106b286a494a2329585284ea26bb85f93917314213aab91f5a44ad774a42bc3c83c8b0867524254691221648711215e10ea4abe27228ea497a1422bc1254923e94a462866144dd6908d0f603591249d33282b48158a3a6652963169286a9ad65dc2a6a187b4544b419c9496f5acaf8bd48c07925a39d332463d9212c657c2246312c29c505152ec5241ce438bd48c454a2a52464275352b2958909152d22522c49c8e748c15c6f0e71e45d93647899822533282b485e95f25a08926d8b0aa8722fc4492d15e9c84e58b5c44b41a4bd50413aa5a5291811a9198e49c339432941ec9486b4fc5243289b16711529c28ea58ce94835ae28983d848c8d15e8983f92728e5f86394750c2853315f06329c4f9772ae14e2fca1a8e2a69388f98e35819d2326c1a42244b0ce73ad608565c2ae5394227c52850891ade1fd7717e49c63a560be27e368508f65d94692847d6b26646489863a56332464a48af4ec4dd2909da5261c8996328610a584224af0864e494857ca38a750c8992919d210f22f60d220c579750af18e448a90ba9d89da722264d8bb4b44ed190224c72be5bc9b9531411ed4325226c968bb14544d255a4504235570538a94a42a4c728a9d8430548af1391cd3b28a4dc8915754c2256307b0a24ac36a860834eca9929256a58ab890a761bc4194b294899330639612a6af828d2b21c4653317623e949134953f09093f50c959331434d4708b59832f654ca296329644c58d335041cd1901955f474a09470a9ae210eafa664ad391430655045c5532264ad250af4a5152dc1ec177136b7a8e4e891ac21ce49d4526e1430c8ae25dca3ac29184dade4dd151371d45ac256478a114750cab97a0fc9b87554c296a297d28e5bca98a992b28a92abe067571495232ea4dcaba7a2a63e8830ba1c46152d24ab8912234c69550521d4224813124e8468d20bb50ca5a6e1023c84ad63246286a285c52b2866556103c8a12f5530bd24a9991e9a8a495328a28aa185bd2347c9b88f8a2a2a234a59334d4a79270b6a465141462ec811235c56f2a64dc2862a6515232eec88a911aa3a4a145454555352c25f49b95f2a69584d52712351d2d4e409b4cd2529647c4ac4cc4ccb7a720f24e52b494a284e439c9d4ad2d26e9a8928caac811e54c4ea5a9c93727a9d84388912227c4e43c936093a8696957176256564cc96128a48c26c5dad2928b0a662f29d85853513f08748c5da4a4cc9d896af29c85ac7b0a126c5da2a4781f4a314a1255649d896ad25543ea8a6241469ca2a0bd28d4913b16f28a2cab1892ab2958578f62d68a8bb23c6515207b22aa192b4dd410831572842945189b02156d4ec439424e4738148238d20d29189f2724189d8de4787445153b0a9146918a268444949091a86c489d87514a495590af857565352752113714f5542852b12b0de4483288e11ab9837895912a5895aa60fe4f84d88511a13e4e8bca7a09d5246544c12b23c9f29e0f6214a10a548c294471120551a41a4454d4284510ea16c08728414aaa328ba95515e2145648f2e614a9685792d11c5b4a120c13a44d8b2f25cc2964389125a55cbb857a260ca4494223d1512d12d1694d4548a52ea22447a762968a8deb085141f55511a9d82148d4ac5789b8af4cd3913d13a0851ec1ec4506b2564394210e9981b442a921fca584513a47c8d11f2f6378b791319b2be26cb384296748cbb887176508898d62dc21d3323e2d84ad6d4dd254a4c1)
(br 93
(k 10 21 0x9f50c2541e49f03793ea18469462c4b709d947266968bc94326e55d752264c8488950f227ce90a7063a762c48528e06f3a4bd0e92840dc9f0ee45c9d14326644caf0990a70772845795727cb58b10f212954c8e96e23428c9994f45d1b11d13e4ac62cafa361ec5d48d89ba5a2bcb704e91d3a59b0af93762c3a59f13950446cb715f2bc6b87b63c3167493729e4ac3187b16ec184f8a094b3a5130aca6e49c9691d22626e748d754c232cb84a5572dd3b02529d95726ea99211ec4a42ea9994f2824ec96a72484b712916e928a9854d294951309d14128a2b29b9134b449d3327a25a9c9213a5690a7a362764b44a55b54c09aa32244990f22ea5ba729992545c27c3489b9421325244e8a1474af94b09f5045e862847a4a24a26e968710bd25a55c9493a748af0de04527c2f52b13d45c096a724e94114c38a4a384a7a36a989691b4ec2ca9b81e44ed2d12d4945354c4289c95e46cb7058a722f460c9493923a5d4b597f2d212d2523851b54c17a8d92d494b720c4e42e52b06b0b726c3d8771421361ed1717912c2fa3601ea5a132428bd46c938430b65244b57527c214236a79274b44b49f0ee1025e80bd4f3221ec3788d93ea984ad3924a8b8aa5189485c813a9693e2652946c2f22428d8bd24a948790ca5b8b292129274a26bb92e29e2646382992e12e8987312924244c6d12d38418e66cbb91d1620832eea98734e42148d9134841422143ea361c48d11b2f45648d91e11346d570bd3a47b4ec23428c5e88a2bc9b8b10451395cc42851a9e4ac9998b16b08a4749695f08c4ccaf0691415e5131532269d92e13213525c0d53b1a43b83f12d1444b48524a2f4710a712928c1068d8a325c25d490a307c44c95a5a106579434841468d847896a762b28d93725c46c2764a88d10a2bc97144a188625226e4cd1d24a0fa0fa8d9594845049d8aca524757907723a23266c511c444c2651b15e1d8aa96528a4f4b094923a2be928e96142d68e95350c6d2dc504366a39130bd5052d23610a949210a14745f4fc45c4e405b4ad392668b8a49410d21eca9a864fca312522e4e5470a31c2484710968a9a7248517252474a382da2f49f23a9c8a3a4a9986f14924a8993212a28e8c889a924a42545dd2d2929c8a191355c2521a4972440e6898af1dc23ca4957092a924e54518e58855c7326e23cb593309911ea18a29374e4bd2dd1509d2765043a54506a214468c526a26402649caa6aaa7613a468a125a19409d14e4c8e91429d90a5147b4a49284b55312525694831a9205308f4ad5364c46d8313950c9d93345c2341ec5dc899329d8bb8d2624265652829084cd392ee132a7a2a266504ab84e8a99415a4cc8a0ab29289697946c4ac8dad61254d4af9334e444c57c57cb950495a2a0a64cca18a494626e8da2e09d5242652526e45c9e9590bd4e496a8e1551941bcc52b22a6a29d209d25a5f85646f2ee25c77136284b989753c5e95728e52c1145312d4f4a48aca6ea985b5491422bca7a6604d8c614d5317a95847846c7753c4b44b17a518aa93d2f2274ada4e25a66cb38ab87b1d2b789691b14eaf94744d29051d4525a46d132ca25246d4126e50cac84b5134d450d1711e4ad2127c3a426c4b53327647899a2e11e16913133292928478761240834ec8f14644d211471255049d92b1334e48b8a294311e9091519428a4955926e1469098913722e4ec90a7225a234be9432721468b9532651b00563e86b25c5711e0576c48328213246847847a6618a8982d07605e8d846c998d23a5455f42664691313b23c1a48303e11e1d86f52444c5148f4540d29d8af0ee2ae5e89209225a4889f24a12e27c8990a1bc16c5191a2da90915195292dcc1)
(br 107
(k 5 11 0x9694348ca58948f60b950c87123172958a495b45c73946172ab93b)
(br 81
(k 10 26 0x9c94312319c258a109918cbb9570ee1631cccd96b0ca2521cc1cc5b136ad894832a8a2524da66046a5254d491292f44291f1362bd4b0f650c5c92b15f28e47c9992d2b64ac182908af25a47c4741ac7b0bd290690694a48d07b14b1ac999293360d6ad92b1cc55cad9722a60e64d86ad2d23e214304305214a46b05e11f10a3593f10c1a43989687355ca981bd772be4fcdba3ead83d97a34e9992e89855c5dc58c4747c9992e11a608afa6660ca19124e4998fa18c628af87e968ad97706344cbea3e25a7087095f46412e8f9832c63856b0a50a557c9f86323e56caf07d2f5410a0a3247cbc82f541564b085e8a94b44c8c79794e55309990656c1394b57725c5dc0bc62af21733149986b16c90afa2944853f09697723e4b8d095b0d62345791f30420ca511f4fd974a41bc56c4a4505135dca19554b49f85295e8ea365b831a4e07313227e26a60a362e42a68da52083214bd06b2369581d91a5b85b8c653810691ad61cc40851d2323e5bc49ca713e28a274939292325d53352c47828aa1a462dd5b1724ac4d90e12150c9c9250ad8e6514b717209eab62bd2926a494a19331d212d56c57a424e491a3611a95a2e03f0732525b8810fe29d4f06b1292dc4da8e0ce25c948b722a318329250e626c4b0b712d24aa396b1ec4a49f24e28a14f3052914f4f449539070a8a9091524e4649aa9610254c5ac4da8e4a493a6650c2f41695057151409b2dd5714249529102898b1853d292c626c9991514a204929394b4204c128a2bca1a2e22e24a358608a527c8a93f11356c45d332864e84b5432e444ca993928645d2b04694b1362e44eace25a0f652c4d88513a29c8d15ea3819c5388d0d29483d9022e49903889b51c5383d88e58c4e97a05e09c52c5796313a14e3585e936a38136c5a8e1f8c65dc5241a52925a2845e89903d04e3192e16312b4b45e92e27452d4727c26ca5a4e0a1a8a4a43989d524274a287b2841ecbd09d14a5789c95b4b45ca2e9197e24210218a4c88713a12e5b8895244a57305b8890b61ece924a26d2d15e47c529430ad94f2c64cca185289b096af91f1775ccb727e2bd1b22a13a58c5782748516c2bc748d22722c6a5a3e11a0af50c7b2523a52d14308e12ca51250a72349b04689b0631a43d8af4b44083794a132428b146d23042a4610ea492923e54c1335052d27e8da566383191b1412f4438992720c14e45c83e92d2c2578ada861550fa4cc4d90e15b4b49917a50d4904790e9085e8929328da46063504ad91b17a264b711b0a752499a2e31ce7)
(k 10 31 0x2d89488526e8b91d2424b44397b284ad8a787f54c25aa787722e25c4393e102a1819ca151c27e4ba462f64183a460937284a396b2f620c571522e47b04388101eca11fc4391a13f1ec0fc4b10e5288308716c0b6142218f64f89d3a47302848d17a26458c1fd3f2942784fca520ce90a53045c89d0ada6e49c5b094a8e49c6322e10e918974ec26e4a48e8bd3a423a7494a1293a4991062e44ec9d0994e41ed250a51526089f4cc06721c2a94a0e95149485098212e91852a4a3d8ab85255b25c2d96b27c14a4093225a4183a44f8e654841839a762849d1723589993f2bc50c39a364ac8980e692846ab64b44294a25a56c3d91216c4cd1b0478f61435a4a52bc039a4ab491925252889236232578da25a15e2369694a47c2bc8f8a556c9e9350b114a8e91924a14a46c8f93d24a4646d0a54cd8502522a94a132ad89f1250ec7315e16c3d91b5dc1ec2947315e2e48da262665dc1e41ad2d0a51345e87b05b4a49d8af2362424a513232ad82685b0f6b4860c89aee24ab48a4a524ec8325c52c9d8ab84c91d2524b53b06925c5e894a9639a7e0b64ec969824549596e04b8aa81ecaa8aa968ee4684b9327484b425477234999154e44b5252562768d82da461a48f82a44688952425c9fa762144ec12c990b63987b22a4ac8d96e2e4588a515e638e714e02d896a52ad8790f63049b8b92dc27c294749352324943624b4c10e60e63788311f2952912907555cb92dc3048113a8982e494a2652c9d8832722f2ad84b9d21131725b9821132b65b87f14a3d88722e2264faee042af24b8c14ac0e62e44e96756c5294e2ee0793049f12112e2a66093345c2323989725a05051f26a2b8661e423c4648d17309117a2e45788d47c970f6399ab11f5bc47c44c3596f25c435dc998066a0b6654c3d843052a5225a4a43c93d44c1cc8f9734641cd1d14158d7714128a5549b93916d2268c91d5ac1cd1756c2c6ad8999132be4eca992e1e4630448428e24b82e48d16c4b4790de60860814b25c52ade21844c9715c998b22bc832dd1b12924a25a0a5494449351cc9b817a5211f55cb92dc5842552948424a56cb746407347cb729d6912922e5841d29691954c45cc113a4945b84489494a2dc928c113a2bd4724e23a2b64f52d2522748ca7652c25a7491727a4d49c91916e49494840982999372560bd96e2523989d55c5092544c5c97e0672844b892a2628e264b3a5a0ce5e8275252bc4785b4972ee27d1b12915e8b92703f21c17a8d89929d2305f8ab82828f8e65e55305f92d55d292dc4e825cb913e1725f88f902274c144c479394542e4495412360b394e2c51b29223d2339c091a525c44d4529320b718c53abe96829d232669d8ada3e8d896a4a51c7388731c9b)))))))
(br 138
(k 10 31 0x2a6b7ac62a45c8b12be51c8c92f29e918ad9ae25e9f89198e45c8f85ca4e041a7e2448e9472721acc988b2de5ec63a46a195724a05c95115e6b8c717e9185c8e758cb889128e55c5bc3587f14e2c4a388313e45c8f9434e492a9612f2c64b4d74aca301ce9c94626d2324a50c95a662dc16524c4a4b72a645d2b0e227c9c9251325d80aa952739630e61529fa5650415273a5a1e48c8bf2dc9985b895aa652d250af48c5d9270aa9ce5194330c05ec48aa62bc2c92310227d5513a1322aa264b70a22744f97a0af2644889d29c44894b2208316c48a5a28a3c84c9522c42dc4198e738739424d85440e658ca896e4885e8b18d1a525b8af4e416e2f5392a2a685789925a2a45e8b127c13e98a2e7385794208f554418891394945484194e2e4a79432a2919465048c8bb46c0a29314ac49820d2748c624259694ccb108b08b49c9493e1cc4b83a8b10ce1e4488970b127c4a49512913e514369790f2a889d46c2aa5889528e2744d98e136618524690b1224a591b1324a46393928c282518b113e27411e58825d331064fc338b5a4e4e8148488925184e84e82a1463e89f0d22c40549908f4c44a55146c4cc9fa82aa87304a555099b12495272745547312e5f4a084b96e2721a4a309d2c43d019c9f23c5448b895a9259c9d1e44cc4b91b2822897a73822c9c92f18e4e87f0bd09d27ca309d0fe3c89712326c27c9516e50c958892fc5d8af14a2e48c8a132c71815f13e09f504ba92e5c8832a2464509ae4a4528992a62f4a317e26c6184b81252928c22cb90969190ba3287912e26caf1292ec58c5c8791ce2fc4ba5e4cc2be5c855c6528d3f07312b4a5532dc172264a32524c46190227471825694971133584e746c15e5184f94216e4892b0c32ce51d8b0b247d250a585c96e2ec1952302e52d28d2f15f15f106979232924986f0b91e4d714230c5f9252362654344c27c48c4e448c990e65195722e2ee93812251a7251c9ba96658a115210653913033a7223c998832bc5b826e91839a665488f09d2f45b8a709195223c4095e28cc30c30bf95218447916204274bd12144c4c89f12e2dc539274ac25e5188909f2be2aa32c458510f24c8b74e4579512268d8e31362ecc1)
(br 141
(k 10 36 0x5dcb76e4658ada422b60f6474474892dc5d94d27e4c54106d93924a4d47189b1969b9531212725b84797a304629354dc978b91c64844d8a31761452a45e4c52b21469c89baea4d4398b92dc9892924a27d410144db50436c498a096e57c9da3a4c4928f24b83c8a691d24a9b9350751314d424c9d8af314c292550423c62b7208e8db5044ec57b224b9061e823a578cb26a53452a824c4504bb04b36c4849e8a227da5090b125649c86d84b89c9265b89f4dc25c5151d1e4196908605212e657c9493b25c8324a3285d8c515e508189474b712a294aca7a08eab65b4b72c250ca794d23e4ad412be4cc50499aa64fc2dc24c5d93325e2665b89f23e26c7192e0549b62149713627c5e90623a65a6e2823c82ceba8cb4dc428c127e3148ea7214a615311424a57d0b195e55c658a10f6106378a08cb4bcb39270ee4ec4f82ecdb13e9ba962ae2a49c8e3554538548a50498995dc4a8a90318429462243991f0d224cb75344d8810db2944e85493e126538399964b813a9c8691125647492e6144c89b14e1e4ad89f14a5e852a621332a6a797717a58c9c93b3045c8564749391722443a52125c56d850990653a4948b95dc4e4c104c93325c608f22a6989760f63a45494238c4e45d8a09770ce282af894aaa4e48e89f1c6126a992e28c5095e1462a46284f57b29a53c0b24ed4d2960f22a57736c146bd9821b61b662a424b85ba6225253836c5652125cbb14238c54caf0c10a92b224c9496e2744d8a71c6252564bb1592bc509311022f44fa8a4cc834b41766d89b1462dc0d22a4db14a3a4ac8991462e44f8bc8b932cad8894b49485da6212e538a11c64685785784e88503688f0c65397a11e588910e21625185199613e608488f213b4a48903a95e14e94b120a71d4949526d85189314e628b925c26a23a6286f1222a452b1e2f42bcdb4dc25c36cbd18a2a44a44294e26c498b109ba725790606732c314a723428a28c4d8830c6579312521bc4693b13e29c24ccb49c2a4a11c6918c709895b13912a282c6957534b892b14d256528b189ca6a4896e38c4bc0b73852f2a612629a5baea4a4850e116e29aa982dd57122605314d44a9762565342dd3925e38c5d8f61222bcb38e348c9295527627c12223451a7e0daa685888d48c48416cb112217a5189515227c659061675342bd631634dc29d2319c534770af051a5a3d96e19608b2424196e1b427d331462bca50a514d051484548372bc248bd8b615e2a242a6615e4ec9531a13b4cc8d0632445184989129a5d8518368a32a23487d0b24cc664a5155146294912f426e4784795e28c5e9624b9b631d19028a4215e25c79262194ac83c9764e414f36c4d93b12632c971251e41464b96254c4f8e348c4e44b91d3224955f0589963045c93b14e38c5b91a1392c6578bb0931b632c9711a24a5e8578bb4ec36c57ae69b89d82bc5e85eac66d94509c9b69d89348cabaaa2ea514a11512b24e47187089e9322dc1c24ba621449994d1821ecbb0bb2842eca993923a494aa92b32c91828c628c11522e49716e4689f14e96a2e0ad96e4cd1d025cb7474988a529aab84c4970749c2ad94d1823223d8791062e46648e96e9685d91a1764bc2ec931628c8a289514a224958911062641765b97112f28d1924a4a4bd23e1c226a5e8aba5e24a498c528a50848498842ab62ee5081dc973042ae4b8de1e52d27c5053b14e38c57a2625226424c56c2442352b26c2358d4a4b196e09f12e2257128c25d6118218224cb093329a58caf163484e7)
(k 10 30 0x1571574e45ba3250c04b9b68c86d8fe4788b4bc12ea7a5213a23d2b1025841ecb928a38c4cd3708f13f50c6d8931364bd230e10a50cb0692949491aa29592c639c5084bca51468c8709451169188ca62172448c113925c71a3e0971c68c9472764c4465332860e326e8ca7e3044e453525196304bda5609753d2928a5d82ed2b2ea2dc32c9715346455d1f0b948c25c9f8cb2c21969982ec8f1ec25c9f9332dc38c7094697855c552647493947426c25c25cbb14a1aca68c15ec3d82dd5728a4944dd692ee2946094d54c15e12e5d8930e2ab99615e5a46094d5cc2445d9452a65355b09d1962ec5c9292a65186b8e91764949c8c129aa585d92f15732c609251314e53b1391d2494a695b18232d2b16f48c998e345c28c0af94325647561194ba86f24625c5f856ce72622dd4d28c4d85b9322ecb910213f2042c626ca49722ec7091d28d2f0d71761765ec9d92626c408a94942bc9f89717630c4d8738b90b49123294649428c815145c423ead93e4acc10910919464f92b23a4c45d93a12a0a105b25cbb27e07125cb995f0b61bca310623553029a0832f4891943884d04a4944896e4b881152a28a987728a6185bd510970972a2ab8a354cb0945274e92321ce14628a5b828c9f39d5714e2fc418a59ae2f618209d25d5b0975348c88d0f65c45faae1d21d2bb94318257c8b8c35bc56d692ec1ae2645bae226c5d95e47499a528981245249f9634bcb8897a9a0f6b49312529191916e6384bcdb02dcbb282284971949991d17e32c6187f15e48c2356f12e5ac8e88b2860db28c9c8c32fa4753f1323a42bd7b26e9187f2ae2ec27e6d8bb13f23a5187f1169582646dac628c4b491a7e2768ea5e25612eb098b11d4dca08831ce2853323c27ec486924a524608cb04ba5a152468a128239c57897a464791d0db1961764948e8cb4ac91a6e3a49ca8a18a1b63045797720c3146b92e2845b92b11a504738bf17630c48ccb27625648d3702b69689336cc38b725c468a11ce2fc658c32665449fa5e2c28ea5226e4ec5792928611e15e4e4a31324dca18e928a91835d230c5234418e717e2853312d4747305b9b632c618a3266504468571ce2844b88f47c11e574a69572724d56f24a4bd190bb1b617636d4505295e36d5708f1823f84787315e14d48cdb25c2ec6d839d6f16f2ec628c123c329462469989d94b2c617623d432461963984b94b36c99a6e28a94a2e15e36c4b4c10cb23a2c52314e09745c969762de8c84698639c508bf2740e7274a324a5345d84b8a0a527484a84b9ce5b8618bb17eb08024469194b710a2a52d25c304e751513013f28c974ac2c44da762952f2863a49c8b723e32c6191d31d2107389b95127e1424b91328e4c4bb494465231c636c6184ecbb24a26c8e92318609925222cd744c6d8e34bc51448cb923a23c4e8e71864a46d856c6d92b62cd396f11e2e4a991f13a1234a435d2f1860da73894aa61ce4e92144c8e8485451b644c44d2945d4305da269288c94518636d3912d2324948f91d31c7194609f44c6d98217a4a40c14a414925d530974a49893f2ec27d4515210246a2647d2d2424dc9191d3a45342de5e8c117e2bc2bc5d8db28c2fd4316f17e52c2d8bb62c99a2e09c88713e2fd1916b45c749435bd2324a47c624749394744b45d91d17e39ca092523e408b918e4a4a993732d27))))
(br 99
(br 135
(br 113
(k 0 0 0x0)
(br 97
(br 145
(k 9 20 0x272354272908d721420c35cab44428c908a189caca2868a83ca5a494478a32141ec6084595623ab38b113d16292892a96296286559465789484ed434846919317330e5eca998b14f2e690855acea189b2961255ec50d212526ac9d894b3617964d4b06713b1ecb11645180d84541b2ce3491e88a8e11e15a07961464b564d41783e98223d432729094b4ec53d250860a18ae5489295f28c5289e9255c40fa9092512759cab042a7a9d92913d4e52d03c8a9172274588691674a5550589061ec0954842308b4f48733e28c15d672960ad06a2553914a28c4485e05e23a8627a22a9094527605ea58b39722941c42ac7b2c45909e87e1063491e88ade2c253c9e8d50a92722a24294b08f524948d7495330c113b0a33044d8d20c122a255614b416d251aa25a52d39151092a862969087b14423c7525212c4d8591ae4281621a8a32521647b11e0b64184b2bc20c3381ed3b13d2ac3513d0a22c8559620b20b29da4228c2d65582ac6f272a5ace2960f69d88e2ce5552913b06f61c9f9ae0d212c3d91e8894e0ab4442724e828d392a4cdace4b45553b1254f428c28c389564ac5a44453b0969ea8a16124a5bca095f18b09b57c3ea724542c543514146a2a525ad4b14535c52c515112de2224ad8104f51126c9db260caae84291e24a9696b58d1f)
(br 161
(k 10 27 0x2ad2d266b3888ab2023e42a8221cc18e1141565212662de939530af4ec1e4a5925276276458afac6242baa6a092a72519272763549d0950ab4946a9654444e4274428c392a12a5ba4235499aba2de2768f8a9a4aa2815e929491ec445391224f4214b19651aa3854104ea429d851a4e4cca9224a882dc2dc4792a9d86d10e4f4b38a308922cbd821c271aa5585d53b2224e4c093513b39ca984453b51ca28e11ec5da5ab48234968d627a0a91ed214ec3285194b39c958a395f494504448d515a5589094908d1562ba2bca2a76495690ab4b45c814b1ac51912558672a41522aca327a11a4aae2888448a91ce1bc2a428c890b255a3a528474615112ea5292126a0a5ada9095d27a54cb295526a24436851a3e11f4eca493724e5288fa8a4cc26a44a4ab48444891754849291d0ce9cb2615e484a489e89c8c5a8a8f8a2aa62ec254614a4a8a194a98c1aba2d69ca3a888bda664ac2ac53c60c45a3a5a4a327a58cba9612924852d1c21392bd5f1112be524a8a4a2424e4969251111622951f26628caf95339c31690890912336969251ce4dc7085daa69aa7e0af494a493d25a1163da425bcba95528a2e4a48b7891306122a88a7214c09370a2a429391f2b211a5649e9129d8ac851a8e9c89693b5ec4852b092945484519552ce4e56b04f593276a3aca1213269dabe0ab565532962760a58d23c9391562244f44689cad2c487393923eac8b7a5a908b9266524958a793918b5649ba4a9a84e48b093b06a58a3849c871ac21c5714e05e8fad628a12721c8fab224ea592d14b4845ac5152125a5ed8314428a4b5211aa272aa93d4ec564564b590e4ed2b16d08d2246bc5194b49c0d6b6a42242c18c1a3e11a2949c95a4b41bc438e74ac274a72ad1102acaf0a325a88b4e5d4909370158d657c939332c2a5851ade2fa15c4f089214354aa8570a5494a927216f2ac5486948512d60448539296358a994723e156b7a4e036a3e448a910a0bc528ad0855bd2512d4cc2ac2149106b294575a44ec4f452a5a484928ab2be538c28a4a4a5549a8ac927152c098d2ea4e475504c1083083121504a383f23aaf92704a88e9522444e8851820f652c5ad214446b04e9064d52b1161062d90e2421165789523e3a8e10359120bc24ea093547c47ca912752447cc1aa602f23a51a8e0ad484a589a3062c49c8274892721124a9411822b52108307b25420cc12a428d5344408960c5d9511c21f4a32725252d2ad15)
(k 9 22 0xb4a529e8aaa96514a88b493d0488f618c8d08d1522bcb711e908a296f4b4c08968554a92b29f84488ea3e5548c92a2ea4d8b98b72b20f6b595a06d14b0ad1f42dca91ec0f656aea3320f656962252aca7ec982f8b713f224b787e11f5d417c852aa2924496f25a5648f0a38f627e464b711e112465491195557709a945484b688fa5249c10e94aaa524969829c853cb2a4252a7628c1520a94b48d24e15e4e4830f2608ad053c94a962548f8a34e515129295331212724a44a48f8e703e8c12ba2ed752b260d3b4fc47c4fc94982b584ec4f4c14e44fd2d26a448519212944b490b5e0854b414696aded084d48f92d4e5154ac29c27e1d49a90a358cb9ce10a6b9292aa042abe4f4a5982524146564a5982a38a523227e8e8a48a514694a660aaa962c48f8a34cd1549411607e4e8af09d4b44b45a4d72145484e8a92ac2746516d0468d60f65594a1940f25b496ad24f42c90a0a547c9518512d5e4832242a5a727229c4e9c709d65c5852119316e94a9e0fcb588f0a2ab25a4a59790e12742e6a2a424e51f1972424754902ed594b45891d11d1529ca329f84845b57927a4282153d1566151f14f24e47c9c86525aaa853c6b294c14ec8a8948484b1a4e24a2eebaade2aa1290bcbcaeea58a0855a7a565813040d6478d72aaae84eda114948458d5d112548306358a316e1ec26857176bb8ac9129689da721794b41528c85d5192aa9689690a4f58312d306908ac94f3065d56b0aab062aaa5892ad6608ac8854e4302106549491555d40fc54aba10a106548734b46b08b15c1ec4e8850a32a41c2968da5d835a72bb8438a939d3f16b0aaa9ec1953051aea2aaa5ae21565552914935c7082a48707b2ace74552b4440854a53b22224e58d2d25615e06b12d555192ba25aa09451514d425ac194514e4dd110fa152949794ec13b4452d05e1a49987d4ad5917b59cd5)))
(br 93
(k 7 17 0x12725c1532663852d2e64b96e23a2dd492220b71f4218c78c61223989707b6345cab68e92717726c6ba762722e54709d91b47413b2442d8a7a360fca483a47d25c3ba3a49d5b1c2444ab02729d8910469369694525cb70de51c559271ae2e5690e916ea795f28e62c7d0b7244bb92b09c8b92423a54f4ec4ec519252e652c9593352442846a222566b8e14fc2ad15)
(br 85
(k 10 29 0x27e04d4fc1d20e69c9830c69b89116e25c2307916c31a9ead9112be9696b0e11dc0fa2444d27e2b62d9812921c23baa651c2221bc5b95328e3d821c9fa5a5248904d0ee3e86d15b2454322a8e8a513635c938e723e52c9d88f841896a869d850447d4306b54c398830460e69da4e22a4d93f44421c518b62226b8e1153306152a19ce958af0a99ce13547cadac610639d770c123a4e48f8a727e9d81dc56c972c650c418fa0952444d222a784ec9698309d0c21065491218c0c24b48928c2dcc183da8622251a7e1222a4309823589fa721210c0aa650c73a720ee1ec909522a631a3a464326c7a5223ab1ab60a9abe08954c5714c3196347caf0578568990f631ad229e0c6a292524260827a31a3a23a94ab6086419361121122862252118c5482f8578d60488d6574a1a5a5ac4a51153ca30895ec15344447d41224132448579464a51d14ca51c28d83555b14604cb163982c42f28c60a8e24456ca384620c2246094910c304c491b1aa3e830430e595432929c92912d2868dab627aa3828c430f22a42ba224946a818a44823444a482781dcc121c06c889460fa28c92844b025f95218a1822c87d1aa5794a06a8c11f44388328e579223a54511124a0c11ec8d8608b5ab6578ad5149b060a7a15e5f82fcc12723552d1622362929ca420991aa5f8b150c254295551451552954115e0f6588d544444421cc113217e6a8b13153b051a924b405721c4c8914b4146c18b295322aa395e2ca9d8609152b54325225a2bcd504694921c2c446a8e05890e219495142ceb79971622b8578be24252c7314e0a6152265431465289b445271452862646085145195228aa491515a4a428d2521c0ad96225aa0946a2817ca313d14c7b12a264af13b26c2c5632d68f81f5210f62864389c8d523618a65c322a395f30e4fc1241e4ad21d4313d58492a921463544c8a1a2a132b28e629c4849b1dc2869094a2444841323e843a722448d8a550c0ad89ab39461cc908a72c226c52a923552d01e4488589324ed911360489122b44a9b32de1f42455b28c4689b27ab3a7260c10e2453915a0a34e525192a0a3e1462be151525392361ecb0851d432644e53d29ead86041e4a3af257c548c950d83099494286272ad9464f51f0b117e6a95e12d2642bc5923e28ea187312117e528d509d2b41e423ec384183c95ad69710448a950c8fade08647d6b01cd1f2a4bc8ad60c7b21c2943b852b161cc5694604687328d211320a1a42518ad1324b4a531511013ab79250954851127a5248709d4e43b8a712274a3a099444444a335d23)
(k 10 23 0x96a2215b2f643813abd90e0b61ec5bab6968ae9495ac8d86a8b72451d003c9721c608a70fa4b4850ad04c93a24656cb1474608bf07b15d554a28f63048c8ad9324395215a34848ca90d6aa8ad0f620c458c54746a810e3ba3a1a44288b2645f8e629c10e4182248329c3542651d26e4649f9161ec609221125ba763846b8b914a2bc7392b02b93314a4840ba07d4845295515c4ec794f4234952969186fd210ba2544b0af0325231e46088d1ec3f021967296495235dc4855f0a0a760c69e96b13b254bb825aa793910caf98704b8a54f4ad95f30e31aa623e54d4b0c10ae418b18af8c610c8fa425b8a99ce8d846cb74ac4393612d4745b9973064cc1c29687096e5cc56d3353c16e9691154c4452715e39c4d94b23e50c14a4449c9ce2a652c9f82c296aa62bd2928665cb182b2a994523a58ca1a5a5ac73ab629e286d58a9ab62455f14123a29e4b5532d6998429332642945c456c94abe4fcb915e18c4ca3e0448c12bc54a8a4a412ca511913f4441bd291325c8578bac196e3851b14e1c226c8a8a52861ed4703c8f60c62522bc588f6a2857ac61bc438418bf0a58b5ab623d452942bc888a746c4b0762b62d86a88717e1bc8b0458991bca08379112c417e948609152647b2e446c5791f1322e4910948c117e1f40c2a291f25c2e5632940d4af26c444af92124a4a45c85ca9229e1ecaf1aab686a921060c18d2150d8b27a2b62429ca924d494843ad64584396552c1bc16c9915e2fd15008e31a8618aa496f14e4594f4444449b49c494b584d94313d2345ac5b47c26d9b0831365788fa5a0af1e48f8888b3a3ec58469212442e52d13a2865f85309914a4d9151064584448b15e47c96915336d581dc2e52d222a38de14f15e5391113625a99a361912863b86288f0f6584aa8a505c46f49cb095f50c6aa5a2862363c9452c23545295e15a2944689721c25aa49d230608d59d3947c4e450d2d1d2b2ab68e85387b30610ca595b10e6ba462ee53c56491a5a5244b4292528851412528fa46a288888735c709274aca3)))))
(br 138
(k 9 24 0xa58733061ecb992510629a6083292d354569561754b5434ac1752dc5f97310a2652b27223c938c124a4d8a325e0c12bc8f89523a9c9561a45892d09c9564c94d1674944988511e4bc4fc969452d6126b994324a4e48e8af29247ca348c9981724992d13250c9c9252a633c5b9494acbb02aab39572965cc951734bc8f92d035926739360951065cc8f92d26c3286f1ce4bc41019c9b29620c7392a4bca189e2b45884b46b11f2aa2554306312aa98578e12c459c958b124c919560498948af15626d5511e1124e5312444fd1d12920c4e54d09147ce719e48c569462ed1b04bc5691f272495194ac418772922ac9695315e16c12f28c608ab534b08af2724944194948ca193309998208f95a9c9192524a83054b126cf82294360c2863aa5e2724bd233742a452c90854a5e5342a5290b74e455a5623e52c9092f494272978238ce519ce6189b92f2ee4b48c8384b117e4844a8a32ac4ad6b10e51c06b49d4b25621c24cc194148426d2f09312b1cca517e11d46c3388328c4e45fa66092224b49627394324665825e7391f12665839c3297d1262fc9b92d23a162aa8a312d4c44a4d71c255817c6f25a22c518650a312a4845895652c242288609562a4e70a52fa12aaa8518ca21c39d3715a4b4b70479ce929860a224c9697608739c4a92115552c5f8a325a65a560a539c28cab12612b39c9529e25e9b89596250496a3603da7e2e4948931366b98714f27e6188b1961865596f23652c26d2717e4e48ea462622e4a79390ce4748f92f2fe504aa94715a2ec6591b246a1a2209127220c13253a5e918a30bb464e3)
(br 147
(k 10 30 0xc315149424ccb1ce488489311d250419648a52525230d735c5395310652c29d4330c29ca8a5625c494991363143547494348c718cb0294d54ac2b26a99251c418cb122558bf0d52bc264bb17296804a8b6649aa19256853a461fc5788730c1924b4918791626a9563a4518831362ec9e9521561569685495e22c245450a91494b47082ad2d2ba9488f1463a4bc8da28a308a292d0a925a6189b14638c5d8e11e41920951622a4c92acd511e26c5d8e314612265aa28e826e8e9752acae92d0dd27623a4b4ab29e4cc9794b196a88e10c34c412a6191d06a8cb254ab10e52d2910626c5d8e311d1291964a88e97e21ca58b148c518e92741ba8ea72186494958e31968f84dc770d50558a34749115355c4995e4ecb98cb0aaa3a4e91f2622823242b4dd4a432c244dd4947385582bc3baa2294d525e2b4478e91462ec4d952131374850a59750c61acb19592ac4d8e30a50f24985299e2ec418a31d24f4a98e725e96a361323248f8978dd26248c678891e44945591f2441769796b29a4e4a18e9184578518aa2a46589d23a908aa9250c33545345293b1aa4948512f1aab28979251233554905590655c6194724a32446cd52bc8f8cb0498c314638d2f0578955743493b2da2149ea3647c928cb2441aa55819eb4a7656c4189b296574c32562ec5451b2a42548f86512632cca9550dd2146aa7219229c4c91b15e1f44388312226c24a488c925e718a517e2e45589797632c95a5a0589652b461a9a14624d2f1d20b624c519492e62bc99a4a32d214643742ad2d26e32c418bf24239c91855a3e608918d50588970832b462a8a5d42c44a94b15aae91917e39c8508e98618628cd70b24644d85292e08b28e59c9d92330c4d91d2723c88710607935c9c88714a5584a8d72bc28c6a4a714a20c9c90a2fc35cbb0a315e23a5289b204254890349291d24e4428891b44398a31a26c5786b898aa65dc2ec691b422d6518a214978a510e474990792e52d13f13f2ac21c4b9961aea684d91233c5280de6b9764284298629e1e52315e90821c52a8a4b42b4b90e31769b8af18603d57430cbb2565a456a3217628624c468a314e4b45da8a30c579061069c8518a59964ace71231864e4ab09194332c9597e14339c5fa424e81069691919e08d51d2313b24cb590e10e5194b0579aa55816c5191a2d2294ae93903654d1924612c4196b1432aca598623a25c25d1915635c5c8af17e35855a361ce1ae559362eca9052ccb1d432c830a548c8d85488b13a21c5288f08b20c538b92364b4ac8bf1469589b046a46568c330511)
(k 10 28 0xbb4eca593327a18448c8f9291922ac30a5626e14a48c9f9862b6186a4a961769891f0b297604fd231e4a3524ab88b0931491e452cc930c2ed3b08b186012be861a76ca851a3e959334bc1492148f8958f25641e4ad112618990c32ec294524c328cb99334945b8e91524e44e82ed3b2ca56c10a6ba56042a4659ca888b35c246b195728e618b292d23e22d4b2b617620c4c89312a2944da76978b72723a42566b8b29864b45797349499a32304a184fca1a5e1a11622ac969862fcc989b12e4ec5bc5d89d9472ac4b9ae0d24b4b695f2962fc52a9a1ce2accf1c2958252958958f20f225c969561294acc335cb588b04b9ae9d85595e5bca589d1c29180f25588b12e29447a5660a2211e2564a4b493950c9d8e10e14dc4bd452462b4488af2624cc8f9962624e49e86aa4639c648a716d2b45c8354ab1364895925e2ec9528a1771ac7388d15a29c5d8cf50ca992327497a961745193d1d29484884894b18112230aa24e4718a317626d2500864a8d5132174ab0a648d292660f2498b125e2964bc9b1763a4518a1895a52384a88419812e62ec8fa7214c9989311e2b451a7a5489c826c0fa9591f2864f4a927224c569ba9493524a4282dccb0f62a42544c54b09548ca9963192558931c63a49e92f14614a538bb1362e52d0a50850852446a84daaa4942749594a1aaac8554ab1964f4ae8a317626d4f54403f9065792b23e558a51222564d8bb1465483553117653c5589915225452a5a25a4bc588a5146254255510f22a4b905d47d26c9884989b2462c4a98e927a5593317628cb98cb23e4b45ca723851912d0f23a46589b1464f452d252524bcc124216e25a5c89ca462bc528ab13d29a15647c579431262e53904f4a94e49b03d92650c670930ab2a4908c116350d2b060a56b881ac659822c555046a72519ce1368c8e14451b02569b92e61430a4a8c548c978a544413a4b4951d22c4978bb0aa93a5d49793b26e0950a525d2d276c186113b634549414449e855ca193b29e505114851b04a95e4447381ce88a5656c8d9411924dc9d92348496a7e064aaa1946104a8e12b22943e9564f4978a094626ca912e39c48ca19670f24bcdd2421aa9696f0e62ed510274a49973526149e9611622345294318a53d1127e9192b0589aa3a453ca1890a7a88a36a280dd2bc4b86e8ee4ec658e70ad24a28c3c93d2b24bd815444ea361aaa284ba7e694146324ac8e925e4847392346d5d0549aa968bb2de1cc9101264d8a714638caf02acdd25a579870559babb87707957c3753f25e4858113a6746593b2222224dce746c8fa7215737496a664651d))))
(br 96
(br 135
(br 97
(br 137
(k 10 29 0x12d47cc9abe5eca794b27e49c9593311f0854d493a4625aac947276a49570b48ca524549351452e42eca595612d5859d1611272ac568b950c71a82286c482149a8a18562b5415fc214a4afa1c6b682e5411c6604a29434f410a2949a8a19725652d04fac250d4524e51c5149aa4626a25a359433121e43e97d2aea496d16115350d3d0429454b5415442149a9472a225ab0aea2a25056b04289fa564ecb6a826a8a5827869c792a6429771ce14e54a922d22756f0c08b88551e434a922246a94551c5a42a420547156a4b322ea545590274a11462056f2c21e429649cab2c21a54914954c6aa6a2d2286584c589387a2fa2795621422c47d270e724651cc6967092a58815145643c9692ec5a45a40b25dab255838902a98438192da15c2bc5514a548284a92b251cd55052514724647c999252c24b49a8b69710fa55c0796552328a5c4ba93325655c47c5159524e92b2223e30e51c794d450c5dd612aee68296a1a8a2c29a9270a5494719572842ac7194716e275531432c24d4ab8b92de96a920f22ae5c97d127514418a4a4a10239d611c628422cbc8b935447c15c8f8b60b647ca705e28ca38e705b2d615a5190e14629d23051a929280faabaf293956a0a2a2b24ec9192d15939c5188d1591156e429d3b2a439da10a14d4152ac8b4a76214891230f22920fe248a71355a42c853ab2278106a594e1e85789d94e5d8a087945421ca291522428a4ec87043a8e929571ce54851d4511f2de92a4e55a4214a2148a852a5a2766a9250458bb4b49289b2d652cb997d59c5e8a391f0ad0c215a5490e10e428bb1671aa47d270428d6338bc91f2dc8d0a51aa3e8ab857d2528e55c538a2a4e8f8a591f1769d84d8b0a3e1aa44a5a1aa3e8929790d51f54f0a092d47cbd2ac27c2146b0412f25385794615729c4d85f02a657af2ab8851ac1ac9f04104155c670a728c5b08513c127082ab8ae2ae5384f1460a529c49484169104328f6244448a32744d415d2512502b5d54b033a8a5489290a14658515069184938b59aa4383e887087454b728529)
(br 109
(k 7 18 0x2f4478b713e2a4268478d21523f81aca90fe2d85294b09e16c5e87a26e5d84b4a923e0f45d81845b0d22ec650870b916cab9470ce4e84b4b91346a81856f0fe0c2518bb23c8d12d17213e16d3907a2ec9d8a29372bc11e47d391761f4889752b41a44389e15a2224fa9617215a4793624a444a91e5512725dc3092d0fe5b4a28949526041fc5da964845144dd4b47c7185651117a4b48fa5610e2b41b9370a92dd3b0a348c4b44dca958c6f)
(br 144
(k 9 21 0x8f0a4a224e850a8ab58938a494511a5a49693d44451d251271145aca52ac47ca39ce30a4dc939931d449c889692fac18a58bb111195514be90e0af14f52cd095149460d452ac47c752c2ac8c18458574dc31ab795916f1d4c596d25a694ba8b49492da2c6aca4a14b2bc88afa27273956a085045796d2b25593f2fa584a28bb296af84795f04f22a2245d961272558c68e75642c6b5a6e156176ac96f0d2c18ac842912322ca8e72be4e5454d429e50c8724e39c50c52d6d2c221c8fa6e26e5b93d0570de9b96f55c438b713723c4f54508f47ca48508af1520bb2723d8855f493823d4126a1a42d139515431591591ceb493a14530a4d4891451a52905258507b2a53713a29423c9ca8a0d2225290872ad111f44dc2d2ab85a296be93911f2924dd6f1396643329caea1572ac28ea1afa2b250d3727427aab88f10e47ca49374a4252b69370ea4d4b285b85690e4681a9ce137234ab0892ea11eb28479ce9eac214a2742948f15688b3611e15e1762347b50c49c47a6e17650ca493a4a429c558af26e21c5b92953c1f49388f2869e85796f0ec0ea5d88503149c2ac791123262d22ad434e45718c50414aa196126e4d44ead22d2948b694517652d111253b02a4b4b72292c48a49561a5612de29e2ac3e92728e23d4515f2762ad3d05453522ab0a5229e4b445462d452ac524b69674a45153d0a49564a48f27688828a53ad65ecb394b0a290e294ab2762de7385156b2769385595f22a5849ea8ea1a461425142ee565a72c25147392311122a5158308d4a48f08710a2ec538a92724442ecbba4e9d888842b4225a24e9daee10e4ed6524a0a34a4c191f2be8a8a793b0a3515231ce4e80ea4391517612ca103e90e295111a71341b8565114dc5249495923e2345195f55c2848f91549c454e72ad2b)
(br 81
(k 9 19 0x28e073a825584e4739532ad5111696949096a2ab194505d8de938a096324e52d1f08fad62dd591612dea08b92da5157514959c504bb27a2aea592517525a354b696f28a4953918128a4e51f139565351830c590e558bb0bb49c4fd4b16931a52452d395ac47c93a2a2d62f49e8ab29624eac84395292a2213908716349c6aa8254c2dca485486121c5052705ba82a9a5a28a23e5cc874a577149052d49514c193d2e628abaa5217a4a4a4a8247c2c65e54114154c26a274aa8a524aaca922a52d6844e453d292b29f8af9530bd23ec1855aea2aeb18a4a4e8a82ea93a2a53c49cbab424a4504928aaa2a4a58318d22a4e4abad616524ac1a7e2929e896ab22922a65e82249d21c21cb91712dc6a8aca52bba229581a52914712b089495291aa508928f24f41363092908f2ec4a52754451c5e91f4e414f112949422524e575454454a29611aa24e94a8212d4d4e74cc0a10bc2a51f14561c870ce65c9986b12b15f52c5094e14b4944f5292ee524b694329e66d4708739c29250d4b2524b52713533617a57c505111114a4a1a961725482bc1848758c8b043b16559390ab2724cd27039ca753d6b59d23)
(k 10 23 0xa7b5628ebd89aa8a4dc2ad2709a9169989b09aa8649c4d98358c4cd6b0c0a923165ed6f1111562e4a91255445ad3916f49d230428ce494306a79752be5dd7b09ca8ea2892b362ac0f65245ea664e56b4a4719472de445932a226c9b9330611a44ed730d52a4a489d8a91aa1528889da729488892947c4a52514708b4d4a08949491aa9d92d49c4ec504a49254b563047c23e9389f2ad4512728a92a22544494bea820de47c92a724cc9a96150c5dcb18e708fa7224a6aca90a960c369163024e53312d2221fc3064597b5dd6f1111375dd2714301c5dc28a604a90ad4e48b0a90fe2f56307f4cc3709f8e72e4479391aa1585585082c95623e5c91601c4782b10c1775eca91451aa9389f94e1bf5ed3911f14eed85c91f13a5ec0aca714f10dab1a11a11165ed835bc2a44b46958c4f0d52524d42a49ca5a1aa888e719d2b1c616e55c9b8a08a929292953176bb9371455449c8b909ca6a54cbe9451774949b9af4b49f93b4ac4e533099a824ecd51391272a692a8611e2ac969531aaa3849c9b8b889ba7e958aa1392deaa93b2ee32847c892aa5242ac9388b176a19635146a8be9812ea5152517716f3552d444718f2ac822c5393e11120c444ab28627c538fe27648d5f0ab8fe5ac928175dc2f81583f0a61eccb9571565784fc9d92314c3d9430558554a70fa298834444ad572869385dcbb1060fc3d87f11c55c5b116378918a708894ea195759c11c494a751c4a44f84f8ea444116508a213e468ce14a25650c650654444ac47c8885b4a4a193326a0fa8a9722869296e0a752422c890d214e9c8b939c2aa949492c24ac59d1f13528223e5852345426e8a95923ea192712908fa52224548b72341684905491f234ab16715640846a6e0a2afe5643f1ce13aa1848cab0ab39d6b28e4dc5b86a49d2501ad430bfa7639d1f2cea293f1451695ad2513752428ac7a2a4e45bc654e72ce29c55855a4e1ce8f833a8e9182eea497b2deaa93b2ce5a44ed1f2ea4dc929594a4306bf93737639ca1833a4695a2238c87048ca38a390249ca0a8a8a826aa29512fa8aa862725241ec9c9022a4ac8538a1ad639cab0439564cc3f16e92937047d434549c97205397a17a408a3b2a60c93a8a4ac0caa1a6e1025153b0bd0fa24893856a764ac5157122a5c8b18a10b62462d6a390e4ac4ad570a291528e4948749c2d650c874dc50ce72ad111c63ca960b193b4452b24e5144e4850a2a722ad230ea38c998444ab2821d4458852f64ec958b926649c4456f50c48c719432664ad611511694a535016c6f152428bd11a968a18a189190223450c8f2c24a5ab3361ec66c9b139246bd891a6611250d2b4942ac57848c8f0a284793e2a52d50c850aa5543a93509196323c39c5a54308f48cab13947c47ca392b5149ba4a10a48c565551234e49b8e30acaaa4e52b1994945e52d444791490bb58450c604a5a922a493959494276b089daa6a88a9a722725449da8a11e51423c6313b15c4ec870a911a294ab4444ac918918aa50c14b444a1a56ba9331555845c53916157c438752e42b2b08b94d45149c88fa5628aac8338b649c5a4225751574b53b4a4718d61552722a84090a1d49a8e31753d)))))
(br 113
(k 0 0 0x0)
(br 109
(k 8 20 0x1492664a4302b2814ca50468ab0f232e56c9726c8f22246d231235cc2953305354c6aa76515454a4c09732ce5d4aa89da7a152b29251294b45e94a21c5d90609a0c23b86928c2744eca52660d520c9724614a25cab11f28c488bb1f454c1a49295329e12925c832942953312928d5918902641d4ab58488a7646ccd92931228e1f47b48c46d7326e0d223c8d977266b182193e31227cb2ab20794cd4507b28caf0af1aa02369d8ee4ac5baee4dca3888ace2989daae47d5308d4cc1552ce4cc5315746d530792bc4d51f56425a4453b28ab18aaa9e04f8d213a21c7b03d8a21a57751428a8f89f26651c9e92b0654a454cab0654d454c35564528d528cb9)
(br 115
(k 8 16 0x9e0d25e89608321c9d1aa17a5b8b184649c9983583c8891328d97d0508c2a284c8a5454b08d50a523c1b4b924e5781fd3907f1844e55b16e26ab789ca660c2a78a924e21d4315f14121c5e89906b2864d43ea9224a5b82649d14a5045ba4246d1301e53954cb18a989c9274f52b09727a9d84ed2b4844384ad5108fa5688b060c62220a31ada32b64ac2bc9289ea2215e9081acaf1745346d4b08893b0af2420ca7258c4e44f9630acc594f10e29e2782794b5bc2bc4192b11b0cc5195227a93a8653ca5a6a2968d82252547c4d5531354f455d2d02d296b78a291f26a938a912d28247d3b0a4a4aa386642247d27aab92e11f25c3d1612a53b199174b0a7a564a49452864ac92a9615e9389393e28a2fa9284f15725d410a5b161128d8449590c513d6f2c249d3548428e939612564951544cab)
(br 93
(k 9 21 0x4089b8aa5151717a4a49a8428c50ca9493312551c4e95b27c4cd4311a2649587d0a117a484ab0a30c623c2a25192220cc193309d2fca19292428b84e4a1a2e242559292229da4e2a64cc7496e2422a6bc89eae64dc05d4f52913d1e49c8a793746c2a635a6a5cca189b93d1435e52d0b70850ab13231855a8210c3488350cb983487b5dc585654853b03da865cc5655327608e4e4a1a422044e42397a2962729083327a4dc9f51416c504ac8f22522e9172769980852652d24215315c24254c992aca08c609914c9ca525142648126626e41a765f89b92112150d272bc4a449c49c8d81755557b272299454a41952d4ed5303c92d12d4cc5345c4ac4b5330f24f815922e4f5554ec45c93a564b5112ea4cc9aa8612d27c4445fa568a812e889350f695855a2e24e4f84ca665197216711b053abe949410ae4883f8790ee25293817ac28a12ae9495114b514749221291951554c0a61ec518ca50d4708d15e408508e917a4d89d15728628c4a43b92d23650d5307751c579724f813d265751d226a968a1b0a3d8488ba932275210852f4629454ec2aea995f2c20fa15e629472b228e8aa4251448451c9095e9a81d52127c28e29d3b14555c1e5151d248857827c4c95eab84897a2a6a4a4a1272bcb90a98fa15e4f8baa762c255d4f07d59c2bcc51d21222a23e8e92841f4bd4a44d425cab92753c5381ed4f0be29c8a92217a4f84b95724e578a483ba6a29c5d4b4ab1410e22ee1565153b0bc8f22a44d4ab2b24942be8da8a1d22925658f1942ac2451b1c5414b41f44ec4ed7727e50d3524a0af1e44f98a276a29470c5057a363e9452ad210572764d83e815692945504a38a2a764ac450714d4bcaa626a5142ad614544d4429150468fa4b8a284294555c9a851a2a136b08e90913152105dcab0961ec7d15f60c53cab97f28a9d855aea11ab09251d2178628518fa2a4558bd1c5292dd13)
(br 95
(k 9 23 0x7d11716e5186310695831a76116438939421dcab09da520a1276a79152225ecab0ab26c9384ac88a9e51832856450a565595328645445d25222b285197211c4f94a2bc0f612e20d4511a04a4a51ac9f49c2e47d056d4925a2e41f94a296938962841292649c8b91ec6a95e5182047494a49c5c93621c0fc08956c4e46b514872ce286a38771ec08629ea390e04321ca1272264572a63541843c85494a22451881114af11115e4b4358a30a353cb905726c1524689b1422785acaf146b186a88911128cb29351420ee52852c452ee354af1362222225289e939560a106317b2c6284a0a5a0c29488111220caf1724442bc53916558b182b29622c9b12e9da4613614a3d8b187b15c4b4908508c54a4428772dc26d2b0b6172264468d522c2743ea76050ac216c538ae2dc5c88121c086508470b23149f14320c14a252a292b1aa3e8ce82caf296828e3b8b72564b46a8fa58491a2a1aa11556c9593d07d4b55712d5843524a26a52c49c4d490a8e2829295e24e9689092d16c51d57276a18968870449525785794b294c50751aa2c2354ba90e2529a843a5a0fe21c2da2a1475ac3fa4a29e5289b092826278ab809a8e49c6a9532bc24e4c89d13622c5389f18c1f41f54728ca12ad1309493922a45c9193724e2e49b12d24e45429e4f48a94a24e5ca46518948a32a622c93a4a1231aa5195e4ad33)
(br 87
(k 10 22 0x14b21c6e42292149cb195f03f21d4b34e1ec49cb1b0e4a49094129e60d4524e5846a92d5dc6b17715c29693888845c7b484a0939252a292d56c494a1888a9ea389294b3062c65252159c8f8458a104f9062f44c8d552cb1813ea192d0bd495452423547909f2e40871854f23e1ac90850c8752c184318a3a963b8a5a2e14f21d632ac61c47d7728e29c6aa72063d4528e8893552c2ad512524e4968a594348421c909835dd2728c2a4a584ca7247ca19111aa9d8a2851479242a5821c3db0e4ec10ea2a8e2762b89d890a72495770625111d4a892d26a5c95328224a29688a9e057584928a358cab14349d3d09e8452ac2b84d47d4845c88103d9564c89f26c1ac2b45b8f24841e49917a11750c20d5314b60c2992315904fa8a58d210b924653d111234a55b09285648445ca995b2469c8ac8b927a308299232a44113b2424dc4fa3e0b62a60a1302a2a4a2dd4b25a1532ee29816d7748d3d13b02a53d5dd2316e47c48d830c690818ca992eb182846a85e484831acab14f0f21562ee065444195291aa2da8a24aa79171291255444453925a228c25e4908a593558c15613ec78c253c60563242038968a5852a224a46b14e4cc554b926a123252a7ada15152d630f4a346c2a63c83589b5043d94704d8a5a365196e2362365ba520d51e48b09096e2045ea760991e428d452420ce949611aa91828e3ca8a5844f9291aa4385b85e8f624a9485ba3616ea989b1aa41846cb70d648c5c87925c59c14a54846ca92c2a28a2b023540972255911f12e0ad6906a86d1362a83a94a5485294b1fd2550459c61099151077604a951c15347ca395114b21c54969494a49231aa938ac8ac969302a0ada2a651d3d0d6a924b45a449ca5ab22369692328ea0a6a2922921491155324e91821d434d42c254d4317a4b49f1aa24e55c1469395b246a99611aa14347c9a88fa466058924a112d48b091f146cc8c085b851aae54c528faa481f44883e94322441aa61125192512748c286449613520fac0a92d582a83c8ab9127447d07d2a4528ee043a6a2dca3a864fc52d270a7a4e57c4f9630b6ab8a9a5a13e6a972a0a2a062952a08d54ec48c2a5470c5093a8646c1f455d452a4891270c45288da9e34a9197d50428c1dc9283e9462a58b2fa0ee3da2a2c22a4504524a34548d92766c07d15c49c75224a792325c1d44b85147525a48ca922a4fa4218f27aa583a81211f48952d1514a28a62aae14259c62a4a0ba8c552d571746a828456d571d45e8a5a363549693e0a952d2309f2a625a6aa6a115142154750a12ce5288a9aab083a81e83a86b25c52c8714644814244a8a3145289290e5489289f1842e84fa4e2c225d2347d292ad13)
(k 9 23 0x28a14a195292824e42951f22e4b448427618826a9e2762a6ac8889462a658d1f2e4484a78c60c629418c9726c2f4834acab13b4cc2e40da28a08c9994aa781b458ca51342d8968b9252264448d24d4928bd1422594625a22e0c688a8a4d4294146146528969683729e18d5903894f2e4998834a47d0a30a32949b13d0998a98c69e9369d8528538a50d64198314650d21009e29c85266514aa91f4ec9b14a2521aa5c94648a3608f87717a4d52928c08fa365288b18a4ba5a07d46ca10f208d14214294821d455249a8bd03da52142928710528d620c1c82f0863152125c0f64ad2964c2829291b604a310a06910e1dd4b2764b44a49710a458ca08fa961491ac4d52d18a15f2a6a28c547c7d24a07b1948728c11a519161d850851a3e25c9b08d88d076144330c62f42c88d8fa2521294f142142278e925c4a4610616049b1521945707904a46925ca50ea2969a97209b0a31f52907d1945088324a0caa181f52922d151aa10e264948d512d2945e81ac8d0c622a4d4928d51062947710e2f54b07b28e355930a09354549e84388908747d256040ee1ec4685dca14941dd2952c52c9497a14250d151774b44545d13c1ec234a10dc2642964546a8fa2448912126a4a4135150ba189161060991f4278a51dc5092502788d19122c358ee4395214149418d2929e4ec9081d25e8fa21c5288d0f653c62a5a1ac972ad13))))))))
(br 141
(k 10 27 0x2763545792126a53c9387b13327638c5d8cb1d228627c6a9564d49785e90609736c9791a49c50a6e4c4276276558b186da76578cb1429b93124e8b850c9b8d52525584dc659352ad172625c89b0db0b92ac2e4751456145552710a4c4418c51422944da2204da22a592f454355130e309144d2b17622657889ad6296a784d55f5649796e176938898f607d16e8988993626aac92f33c52c554cf4ece30a532c4f9422524ec4a4af2ac12212b2525b88a97a44431a262bc559424c44f9463a49e855428454969252578a5256558bb19628c8a89b27a9292150425e252679712a65342dc25ca92529d9965143f8a32ee0f628d4f26e27cb1906264db0db11e1e45389f13b2ec658a326a5c9591424c49385082443989913a9397714210227c4687325c3d99e22c418a716e2e452a260b91291295149caa66d95906792225cb18b90b927d1309d9291726d8fa2262449a8c52ec1aa4ed134c444d2709732cab053cdb0f65349a9412b24f4908b1aee32c4f92e28c4186d89f2be0f24195654c8995e0a14d44688315611a2ed8526c29428d2713b24e1e49c9211d24685292725c2ecb92622ac57a2e12b294295850bb26c26c52a8a4c436cb922615e558c54442bc9380bd1325099e4bc4f8ab49ca32ee29e4bc2f293946b1897a224c489a2a9684a4a594d26e4f4568a128220caf0348850bb92925c5594a314468d536c6782acdb2e474a7629c27a11a5c8af36d1712d22e93857a4206aa766d8ab13b32c53892a2e49c9c8e92824849aac6514156578a54444449b12725e8a93148c12f13e8896e29c44c5b91554445488a721322f48b91324414d1468aa960ea4acb185383a8994e47910627d11058c8316f079165394444fab209727c488a2a4e52cb094323e4949683692d26a244a2a564ed130abac613ecf8ab8b25145c4ac94d1468f895afa0b2579132d25449d92526a4b53d2ac14b444418d60831328889f1222f47914d0c18928893528c132888889469789588888310c178572668b8a5aa26581375651109b93158cbfabe2fe4892b2ac444a30a348c9793b22e9081e43984449f44c4d458c8993d444aaa9a26e4f4939064ec15289a2a559332464bc4446b098a2a5342943487d444a30564ab27e8892b2664bc918889464ed2122ce71390ab27258c5c513252554af0f222c5385592909b44cb715a4bcdd)
(k 10 29 0x173374509434cc9f92725a2ac0f26194d24a186a18cf48c21c93827c1dc5b13a998a7246142262489632a29384496e51c2469c94739cc31ac0f21fcc326c4b88308759c27c2f21164f89d5c4dd0af1fc69450a8e20c9692314539c5cd271252bc9a92d19e47c6aca5aa64f92330e09f2bd6f0cf4fc494a593123e4a44fc55d4b37491a8e28e1222a4a3a824b491a4e25249c97057a964fc5ad2720cab05b9332bca389124a25c5585b9864d89194d26a1272ac9aa824cc98ac615656a2615615139c5c9612921ce9c929106a582ad492624e52d06b55439c4ba6e48c4da5613311f17a3f88b13939c22c50a561ce49d1308b48cc312e9789382ac1ce24a8e4fc8b15e25c3397b0e71fcbf85b2564cc2ac7b2c615641a265f84e49d1172ac5f8a39172723c89193e14a45c4b94b59c4e52f32c14b30c5789730659c5fa461323f9570c302d8528ab1423f8cb07f49ca99ce2c64b883246a589897e9586194f31a58ca28af50c4da2224655427d110458cb48c619112ae2e4a79314e42aa524cb12329432d2715e2e4988c30d6b189f8c313a3d89b0a28a493a7384ea22ad87389ca46246419111361ec12732ce727d531562aa5c41334bce707d19653c6192245c48d1f12312c5c9314e448c8fa2220c4fa9628248cb386b0d52442e220c97ace4f91f2fe4d4505512524c51328e50c5692b28c58c44c44caf0a1a9693893acea08b72aa4ac8b84fd1309aa26a59391454ac8b8b39130cf2a6958a0ac6938a5aaa08349c439174b4ab12b0b191f15a4ac49c95a9659d5310e4e4ab2d6554af93316e2c60fa2b4399571224aca144c8b9460ab26a2b51328a4e4aa857c89a965152b067a9693896850a265191725c14a44ca7a822b495a5e2922bc16b5149753c2bcb0a2612e998a722e29eb3865a5e12293a460c323e2ae50d2707923e4b92f52c45c93ace9b9c60899426144288101d2f4a187d15233c4fa8215e9692b1464444b8a78a29251ba5251328e4fc5487d2861743c8489464e49891725617a9682bca2a96889564dc5f976057855a769b8a5852ca507d2bcab1cc2948308d50c998978af0a28bca564b8469561168f93315e52a5a18a0c5294b98bb4ec579332fc27613b2ad6513b50caf0a395e4593318a919b6129156a295928c23c9a896a3e1543a92312d1761fc57a6e214418e71422acc328209aa52968a52be186a2852ad225a28a2a49389714562c7d0d221428a55a522842525093528ab6a82189515231232746e8af17e17712224e58cab93e6349d92b15752cab0419352ad6109e89a98b1ba578b795749c49d452ea15eb09252ac99a8e14126a5586724622cab84e96327ca339d1309189ba566183995650c4f86592e2465789b94b28a48c50d6f15e93849c5154707552c51caf2ad131a331a22c898ab27252ca34440ab4e4a3a4615695832c51a464ad6313714929e91a2256c316658b18cb4ac3a891a8e2569989f106a59430aba4e28c9593529a4a4bfa2614948c48d3323e17d2752b11e2ac6e83a8dd2bca186ea2649c519862b44d8bb45521)))
(br 93
(br 135
(br 138
(k 10 23 0x162a283c9ae2bc9b91d32660c2ac03e8e2968af525531490a14b57901ddbd2a6116a48fa6554b0a79562283ea8e09162cc19534fc15e54454a525852114f514252544a79451f43c93f25a5952b44c62428a174c58e349c2f52b5442a64ac8baa2508a88a98bad584e8a158457ca9a7e1860a0af23c889ad222ea4aa65f4525610ab2e5750b498b2ea2ea618ba584708d74b40952ac5c8ee29c348a4a2e2265e8e11c444c504a48bcabe54457ca4969156908ab85794e49c9b8b66185a4791723b858a2e24e30c9a9370c35141e4d72265e95a1ae1460a2a08d71834dc44c93a8e6186186197a2bc6b8f60bd44c9f1c24288984891349c16c559722bc709322921321e5352a24fc9092b26e5f461917030d4927e3853515f4754512128e5048b92b1c247817a9689f0ab2444d49944ca288f12a2c4a893f26e4ac5045a53560c70aa65ba8612b5d4c194b252135504a894914511e6189d1565f4b08a92bcc59690af53d2114935c1e4504ad49c49c28cd74ac524b950c384990b91ae49d331c6b584a4a285892d1461465e9452962be90a86618990514b728e2544795e11e25c4d8bd13a5896707b2645185797216e8e8a797e998e31c29c8244b08752be6042a54504e8579566945259162c274a12425154714705712e28cab59d130358b384e9422dca930a898bf4a42ce558b3a8a2742ac5055328aa18509364dc2fc3b9134cc59c2a4b38b744cab8bf4a54f054d132ac4c92111e1322daa193a14144c9f2d62329994526e9380b650a261a45ea56122515174940a71270b760c5895e16b275ab18b26ea384947b22c49d8711d4fc24e3c93f16ea9849ca328e96986a189f2be45cad849c4dd7711e618bd0b95ac0c08b95d5273064a4c30f62fd5312e0e64c85181e54f54c2f49488f30c9f11757c24e61829661a4e1325faa660caf83ca2e5585c8b89864b4b5861a9e0c630c9f26c26e3c8b59561468b95f25a4fcd709b92930c478ab2dc70a5638d11)
(br 159
(k 10 33 0x23629e2e63985f9a728e2c5192669d9431b61522524e8b9869d1954d3b2e44ec6d8b909e0bc1f87f0de1724ec5708e4882387323620c9996b08d8fa4dc468c93161a4578b92d63069d8ee2a64ed5713759c4eca7149156a383e8a1aae4449992d28e2ea2453b0791564ec5895e5ba3a17d2c2748a782a55329c29d2115361d1b24a50c4645388eaa62763b896a4a14ea1aae59c24a74a8e1524b49e94910a28a16d4ec5151d46d2117d28aa38a8aa628a46ca493d2a6505611594d41cc54d1b4641d4244ab494a196e8982f496a4a24a9c96b0af17a56813a76272a38ac8851435149293d1464ac4aa220a7a425cca3a2259c9e9b32a64cc719131491714454312b13b4449294314e13acf84792a2a69e89d9112a6bb8cfa6e286b39132b4570a31211061aca992529628c5d44926694828c73514092949435841d490888a764a49c91e11d50c99a6e10a3296e61818695a224ec8994314949427690aa216ea28908990d2b29ae3d82365594223a54c3f8911cc4088544c504c90ea1ec9d9d2314aa9450d21bc1d28991b1222365553b1f45883d83d83a47744c7d11b0ee4ec28a3b83b9d213292a26558548d20558e92849e8770d2214408ae23c518429322f49155c0e63a45e95b2d64b48895638c9993b0e92223b89da72a382223da7604ca36559731c64cc572bc0951dcab2e444c2ad4759c11b2ac54828496956488832e64cc1772aca98a91f43d883122324998ee8e8b94dc4a48896b28e5cc478a32660ee55c8991954ce1071853d214ecac93d55c51d1314759c2ee88a6e1572b4ac93d1114ac9b9252ce9c98616228e3d855c7b1bc28ce11722bc4704452130cb593b2266b84ccaf12535cdb17c1c28991d0af11d2262527093a11d0fa7492b4b4719560772364ac708e32ac5e82995e9c88e83b82f9131134b47d1225597329e1132ac7098b29e518d71062bd211132141ec9c815689a9e14c959490834e5771a3226af88c88308e2a69c91115c2268d8de4cd3b0c512d2847485e89da8a156969351f44ec7484ec15a30a3690890890a9e23cbd8ab1e44ec8884a9d296848aca3ea3a2ae2445894b13b1e488822623a4254d1b26657815e41a769c81f51b12d4cc14f26a57d2146ca483ea32594545531854b5132724296e2766d92e1131dc4b48e9512924e48892927a3147d1210994b4629c20589064cc69ca714f05729d1307e3d8898de0a644c748ee226465574ec4746295528a9b84b4e924aa38a78508e64cca58afa8651c2522b84505a1943d86f162264a195513d266488af0af13d1cc888418ea1f455d2946d1d2560735e474896a320e2aa96128a15ea492b4ec2a40ca46cbba3a51cb28b2ac29095d2564cc5253d0749491cc8da4a2368c8504732863a41951d1415844ca5a8996e0a28e65b9432266b8a983997217e8e9492422a6286554398a129e4442bc9147450c4f5115144753b0532865ca364ac4844c9c212e4ac5b83b97251ca31772a66b81252651d46c1f422c73099152578299222a25e96e24246c8c9530bd4944b8d728c07d1bc495612dd2d037a3a4b54344c7195609d142888af2ce44c4446f0571422542548990a2b224aa191e57ca71211134954704853b2960fa95a520e6a2895896a764748f05b1923296e23a2225e8958a74a4a394616e54c0ae5cd2b5dd37096a8644ca9890a564dc949ae6185c8571462449d8a99ae46c38c9736c6d)
(br 75
(k 10 25 0x45c4e96726e49c46c46d172a612d13e88a5612d384b71b65185b85048c95e4f8afa9e385330a291b2cea984ea4e25a9d89d96e136ab88dae615e9992114c65c594908afa8229e0c5292dc5cc9f0a79192562ae9096e2645689f60ccd95344c3664a45f06151b504a9a262360954dd2d12d2264ea3a0570c49b3a425a44447470aa653d3711d57c5147094615e15e8e8a99c226d670a3256ab84a53315a23cb9a4e2526d8555974ed3956c1c255d290a09c296813e9b9c288925127244175484ae93912a9b9672aa494a48155373844d89e92755d1d2be252a587094b28a1369388b85b9372365253b13e13d1728da721112e41ac27cb918a96a562225f84e89b3a42dcac8bf3844acd714c2725cc5308ea365049493914d5155c5092b07d2729d856d5116e3a4aa94f24e4ad810e95742562569389ea7635c708a69685693911b4944f8e929ea28db2443a44e44d92b49c8d84b1172bc3787b16e36c26c37a7653c6b90aa9825a0f25c89d88d9254b4af10a27c5354c2962fc3c88f15a45c8d8af23a298bd10a4e82f415a3788545c474b754cb294f26c26d211ae10c330a995e35c26c938e115cb984f4ac8b154c54c5151113b1328e89b1c28d8948a2a36385832dc2dc948bd1329284da5636c8311d1c217a4d8b729e0de8b8a98e127a25a3845e9224d44d95524a2229c88546c22e969114ac0558da969294e4a889688ba228d97235c6d9460969512145086913694894a3a13d4b41f45c8f62ae52d5f02644d4b45e86909d929484ae89692954454ce1214b714b13b122a880c5530bc9222e44725650470a5a9a83487709a96e508252bc8992dc5c83d9921bd3b4741923e89593e4e89a8969791dc4a4bd18a384ab46c2ac27c968855445b92929226c4e82ac914852512d153524a596513a74a2638d770a0a4a53c718a324e5944a49da2635c708d68898b716c55d5f0c795f4eca78e126e8d83851b23c4dc9aaf20db22e1b6c795e4ec70965514911171372324944ecb90be1723e84297a2768989b1c28d810a89a365ccb294917a4c87091e013adaa99252ba38d57274384595253a44a44ec24a5790a13a70a8a35d1102524daea9387d22246c4cc2dc9b4ec2369488c82fd192962c4ad95954d3b1334941555149d0f28885b93b5cc2cea293b36c7195e0bd1b69388ca762768d95714113727a9493b1b638caf2444444655325270a7209e97546c3513209b2553909523c46c5b9461ae26c70a2215e6d89c8a30951534e48981a5132645e4a346c6d92212244d2511b11b0aaa364c85e23c5e4450992669b8464af29e38c4689b1c288854c993242a670841a763246d8e34e44cd251e4132a99131c259426d413a42fc1929d93d2bc938b99d228c63cdb0b72760b711a4d4a2af254cb288107d1ec571792524f8748b61951318f17e6ece11ae38c850a990a08b8f62151b11e578bf04a95e2fd391360f6888db1273a423ce12752d05dcaf0ae5042bcb14ec6d92717d15a020c7d5dc2547b07d1bd3b46c46ca095b27a5244a5792fa236b0abe2824f89d93a5942b4ab1d216e9285440f69d8ab25a26d7732e59d1b2ca5d4939614d5130948ab26a8d91711e36ca314f1564a44e9370ca16e444a494f0ae4191338420cd748569)
(k 9 22 0x25205346c5f82ea9b9854eca2a22a994b0a2a36998db04dd2113728259458b6e242a3a7627c242a2a2e4cd43088a560954ec4c8b99b6398a31c64cc28a9698512a8b80954b511132274ba8b14ec99a860a754c4a49698b29e8ba365c81dca78aa11454c45d330865789e9292429d890aca2764a8852440fa44450a6e132969410663242888d2541e46488d0de1a44dca19424886513727aaa8518e927a4dca183e8e60ea9ca8a8d88b84f8b728458a6623616746d530795cc908c793350c5f9652bc16e13a48465594484732660ca7484e8a95541f44e88a2ea5544e88d1d41d290874a8a4882a9330ee0a150c5896e2fcc687314e4aa7638c0bf4449e8a195a4cd3b09ba76a99171460ee286968af46c719728e846c4b4772dc4f85736e65c2dc2dd2d2ca4f42ac94a4258474aee59c61c12a748af256a994e2d22c212a2145954555cb711d3a53b08e9212dc4e8e912128624274aeaa3a262864841982421885b8ba9d87318c2dd7314636c5e4a1a266bab630c7b))))
(br 138
(k 9 28 0x50c1e52b01223e89792a284c329245d431550a10d724c7d0ca5445952f12a2fc8c92d4ac9989785d2ca1721729789f15654d2d0b0926172619450de27c4a4ab2a6ab8710968f2a6836a92898524730ca4a48517a274a3045c4f97a519c61469c85149493550c19ea18ab2829091d11329a93855a324dc1e49b8a0a4e226b48b925213749c911ba2562151930c1e51709b92b1748c85c86212237490937256b294f4bca9933143296122979c64e4ad0252248328f21a454aae20c4dd1912e1c2559534ac092186948910a15e4968b115254d2b25e1a5430518e14ac9f95326e4cc978692522a54d272256464a592f38c534b489797a25e948a914d15225e8c855122b28a69262525792d0e3524252328691521e44b9530e6067284e31ba262262a889495e4fc388790934ac5491d24255855a5aab82f2aba52316514791521a4a9a868996e08996e4bc409530f6a088b95315f1c25b92f26244d2d0488af9425b8b91c218cb587b2a68c8b119e24c6e8ab26e8d8618ab1ba186a186eaaa0488a31622758528619c548932924b58b44c9b96717e28498a4a0358a12dcb58b925e8c94322e384a79552624744993717e4b49904a411e93a6e4bc5689d146618b122ea185686d0f256926242508951726b85ca4e53c8e8a48ad12ab29250b11421b44a8a925eaa9394dc4b85c8990b112a2492115225d6104baae94851a5a20c4e8518ad0f65944a9210952c44f91d2ad2b2a652c8d82969392b28a508518a5a4e5591725e718bf4441c21c24ba5a4c49393717e464cb)
(br 110
(k 0 0 0x0)
(br 136
(k 9 21 0xcf29a2824655d0b71560c4ca8b906d2e23c85c89b07944ca309b5a4234a909394612e2851309b1fc578a592f17a4ace11a924e4ece693d0e917a2a49e8548d21d23eb0a17a30a70b2a254384af55c854b45a4264262534a59371064d92a12a5c82a8fa96aaa25a2d2384850855743685a4518ab4b44b55d2549d08d0af07f3848508567c518ab169136464954e42ea709432724f49f896a6e52ca08a111d27e4a93b1432bd2105584292e13e9088d08d4e49f9c24745498a24227a242ae94d296242a0aea2424a84b98a464aa8235213626348c94118a555390a0a3a558ea1211d24e93f0da134c283697a4f40da3c9520a25683846d23414467ada5d4369c244c5793d29a2b43e87b52c62828c9d18a2b45488d08d4b4832aa1d22a627c498a9a5e126678a31392dc0ea569d27092e12e2e49c8a9106a08b183e93f4741eca68e61d43854f2624ec1f49fa2649c1ecaf1622e4ab0792521c24e89f95244c3a89490a6345892128545)
(br 137
(k 8 23 0x16929a3e9061e4468c91465e4b893d2c25a58526604b8fe429b107093325c2f8f29a87b14d4c41c25d4850e16142159d27a2e44688c89993514655c3a9c22e45793a25a32aba04d4ae9d242a5a4889484ba66252ab8a30bd14d0f61464b90a33c99a5a29a0fa5dd350c21ec5e8b91fc0fa4c87115e324538da25a17a1d229d634d4b693d12d27a2acba8e247419e9691d5e44e9222764748c8eaa8846433ca5ae656c3993b0cf53c4ed314b4a892a2c61932dc60ca992e4c52d31412a5584fd352964a4a10af93e53c469311572ac52c7b2ce5352d18a13129aaf93f12a314b39262ea3149a8ab849a5a4b96e0972be53d2d33c57864a769089089da5a20c4689692116e27c5e9332ae648ab0a5a5a24c9d9211564e89092d1cc57a4a136244558af94b2745052107d2ae9684f8ab11c21411d2be4893e9684995613a5e8af27653c97106234214a15142769f85b92733c928c528a534a9)
(k 10 28 0xc1a5e5ac62828c4fa5a48428d2f11d12f485354c427254c998be2f4a284a54d28a3696e1351e44b49494508555c3a93548455c2dd534bccf12f17733d3f05144855712d2149499e314e12624ec8d0f619e2444b4498ad13a25a55c4b4a31622e60dcb18a0a9e25e9ba4225a9890a2a624c278a332c18c484749263a8518948989d2968930cb2b41267487493aaba8a2a616ebb88513e2729798a06b21428a9795928c5889d0f25e9c215a9d89b8568948fa498530c638caf065a5e5c92e0771962a4498bd272504979530f2c286d28a126252518e91624b90a23d5724c4e89f19e908a992f32c5e8978bb9531d228c974b53504992e27c9f84ba52629c24ec0f24992913e1b612d36c930934eca98a08c638c972bc49c1e497276254b903b99e10a9885e8b725c949360cb1432ae11e32d350cf24d2112f2f44d45b93119e9685b8cf2724c5453849d8de12a468a692928292ad20ad24c675331c62e4266678a915e1469484dc56832aae678588c51b455c4989f2341e424c5b8b155c57a62909c205b8f25cd2117a4a49b032c16eab90a17d213845c89b1312c632d1d0e12424749aae619e32c4b91a1c25e9252764b46f57c2a44e89112927625a8e92eaa84b82dd5727e19667893a52272ba8c515e12e5e8c995329a26e678c50a992e5b8a094d4c52d3849da9616225e9883c92e1620af484588bd1464b85185189125c4ca5a1968e82bd3525a515311525b8db11a25a9d90623a55c1dc9685b9c229e4f55724e6785b95e1532825791d1264b4264cf0298ee9d8a716e3687097a09d1274d4264c509d2f4e127611e578b925c3d89aa62558b982525baee54c14636ab219e29ecda5e10a74a5a0de9f8115291d248842a6212d6cc578992628e819e9492d4bcbc8429d24e8969525084bc314ab55c55d3705090a4c4b70cb08f29a4bd5714267874a4e0cf4d4b38c50cf4bd1d3245b49e85d44bce1282254850ca2e55d13b29e4c4384a684ba9e4ec3d8c2a62428c59312e52d0384a693f2144d93b5d45d4b94e42727093d2624eca68b693d214750af163244969592ae5749389d262aa815e32d390b155c55d310a32dce125a07d4b425c912eaac8708978578f24b8a72621dc9b9724ed35012cb392e12e26c678ab07767cb1aae19e25e4b9312dce10e10975ccaf04b485384a087b19ea78952769082153f19e244a904e490a7654caf24e1ec678914951904d49125c51529131132314aa9350ba92b2aa172b09255149a95329e5189d92a0972f2a7a5e4f52d0b4a5a4c45e9552765dd3904c44baa24892910a4d45449d0bd13112e9784d92a2bd3904292226c4e5312b625d4527a2c4c912d1632e2ada9615158c9c8cb12d1b658c9326250c9d9334dc5149a95925a2644b44b56326e24c2dc4b1964ec24caf0a326c9992e32450a42085142968af2964ec988f62a42e44da9a0a1a422869a849b0625ab1896aa612126a564a5aae3a824d292ae2429690a0cb53d2f384aa88e8485634b499a6e25a5c9272766785c8af2ad17))))))
(br 113
(k 0 0 0x0)
(br 109
(k 8 20 0x9d8a289d24a888a784b96e2652d15a4d48c89d0a9485632964947302dd830fe47c7327e8d83c8bf12e9c85b92124a0e6568860b11392965c8f216c9289fa3613e2c4ab14a5183282f8a31e45586317e298ad82764ba7228c28a428a9224b117a29425c3c95a2fc55427c5887b4e4b705b92ec28b48d7494276588b74fd3307915a276504519352c49085c8ad4e42224b91f28e5e854a4a1111eca89212c64e42749c93219cbf1ae91847d6925a2469c83ca4a2dcc3)
(br 97
(br 145
(k 9 20 0xf64a54b284a18c507b47c4cc5382985b1295443d8bf07b4e54b02d94e54ca387350ca3043a260ac94963266bd8a183381a90e39c8524249c28e21c47d292ee39d25242a58a5af614619247c51a5221c7b073a965ec52ca324e4a5391ac0a250d4710e14639c584a299b296a390a49c8b0738b0a8e4589e8f615349428d6b50c8f02c87d0ea1cc3683f0b620c28c7b0d649c8716715cab27610e286614cd8b123c2a47b08e10ec597b1ec0ae5585612c2ac6b3360f62a44e8a1a4258c299454ec2ac8b1611612869096728a5549293d23ca5a8e28e6543c8a910a73821c7b17b51c4a48f17a16c670b3a96058c8b17a23a8e15643b165aca304316b23c3381b17a18b5148e93b1ec2e2338bd0a621c2d9462962594e34e5dca98a295351c2ad3d051902a58b1ace8fa2213a28ab585388b4545ad212962f4296284b39211ec5148b44452c9094714e2955f1391111ec898c94a44848f94f27a23a28a4d52150c89a762662a24cc7b272454a297714551c0512522390e45a4a56813b4b5472fc54851d2944c0d65f94e4ccd5)
(k 10 22 0x1615645648b15d25a22c3c95d4a42c9270f2ac8a8a8a18124e5f8a944428a5f8ad11e2454112912d2fc548aeab24a8c08aea522aa939754d42fc969451222a51d1591590bf49c9d0872a5194ec57426eae97e26a575591192c25495312750c2b299a8ab58948c18851295ac7b0ac9694cc5756b24e45ace2ba2ba5ec55c8b0a92ba9da520a95ac4cd2949460cac95728a50493a5a2da4b51944c21c398c18a915716d3b12925abd89b84a4bf2329d9592262265643986b2a45748c835a262ca8e0752545649110c129574a893a0d654aa65582729d9452dc8992726615651ca985598b2d652c9ba6a08724e5589c927504709374840a1485612fa25a9b9534ed430a31394ed290511375ecb588f95610a9485b87326e2f455a962869a8a09431734a449c4e4e7252559462524e4b5a66928c1860c9ba8a2964e52112157457452d4526e938558c18aa2f470a5aa189ba5218a0f623d45095094a4223d85069514514b12153b08f85894b514909251ec13a484514791ec73042a769484ec572dca9444891290bf1c2504a7b062a2a3a5a1420d6214bf1529491f12d4645b8b113722290864a7a2b53b05ba76a584f443844a5a47c4ed215a48c8f649577054c50a8e4b52523a4f41ac2743d88f14f20d2127a3584e9621064aa22142568419aa9d8a304e9061426aa26252226296359222224e8ca1212144e8a392926e92849d29354355132fc2a4358d52d2258999ce2224dc9388f02ca8e6a95612724a0691112242153b284be844a820a254a4224a50551614525930ab08f0a32ac51ca5a6e57d212a224a9382b8a147c2c45f8a313a16292a8a4cd691612a64453d16105f82d156585852a44eca39250a90bf214515614456923e9689085f9525742a4b123e1651d50ca5023da75ac4a43f91f26a50487137222568b18ae57c0439929496e274538ab28a1594b49496129625aae94928a2928e896a4213a306a29690ab4e490a3e88829d591112325a57512d60cd54ec2f255c8fa761574649b9474e46a8a327aa99250306b5a8a92892aa224aa48ab2225b4a598b2c22dd6b4e44f55911d2a214b565834845144851d4dc2152d13928a3069292d292484a5a3e2fa584a994b39c51455abe1391812c254c9b912b589c95652c70a6aa1854894892ac24599b2ba1255156b17b08728e459aa1512d2574b5ab2116cf8c0aea5fca98564d52dd3b4cc28a928ab16e15251ca295d3542049a95352d134fc2a6ba8bf0a352c908ab047d1311328439a960810874a5135ac47cab2aa1531132965088ca4e12c8514b47caa889916099ad6c58bf12952c8f9462ad474944940fa99ad655c5592123c51c928a724e2c612a56a6e1cc272b593551428c4e54724e4dc9295316b4d49d13515a4dd4b0870fe0a6178170d655cab16908728c7083c8b152424ea09450e624e2aca348422cad099a3a3853923d430294478a1a6e459292a6c5828e47a8644c58ca2a660ae4cd3708f1c24dd531574a56b0e613322638490a8a4dc5252952cb71430c19560792f2a09295ac2864656b16c266b58a0aca3da266a82c452cc18a58622bac0912162d48519275e4156449492fc2245ad492822c20795ad49312558e14842c452d491a451ca2828255a42574a29831c2b584956b5256950c51ca494b2aa39cbb92d4e41cc3849d0e152c16b282a291d29e9b8830a551cab8e72ac6a9712a40ab2fc8fa86a992944515))
(br 137
(k 10 21 0x9f47d2328e0f68d95b1ce2420ad90a52c4aaea5152904291f1ec9a8e71062840cc970c90f6574368a794212d21418d21153224971222b89993b1cd1b0488950e64ba4a0795e4b92dc2824cc9a83ea525b8992468a825a2b69091527e3c9292c212d46c112338991294552127e508999065b8a091b39c439230c2857cb152c5f92d48c52c3989b2dc284359ce0b128ac292918a10a5b8bf5ac54c9f8bd10a61452a3608947c4a46b18a4fa4a51856c9e9352664ec7b15712947c972dc5148aa8e11527a49c2faae4f96726c4193f14a48c24647cc9094a3e5b8d718a928872b42961ec651452a64f8ad95351c242448b3862c3d8f2285470652dd1508716e52ad608756ca385c85c97aa0814e43ad635c939ab28e13a22ca38c617a2c48e8a117eada922b690831a9603b8991e4628c62e46b0ada4e4fa460a0aa65b8a746c0f6a291b15b544909cea18d50918168c789d1dd472ce69c4397d1ae8a89128a23e21c739752a21fd2d09d564624249452fa39cba85893290858969058a8a14b50d512744884fd4b24e6143d8a912e9084ca5a1461425f8bd4552511509d2c46b8c58d712228c968bf4956103d96715b60c9727e32e4fd5f2761740ee3d89d8cbabe9f84cad2ab8909462b673a3623a23e908224508908a2a3a4a4474948ea54b1223e4fca09295844906a15227eae854ad22e8908f20892b64fc4b8f602f1242e8ae48835814b2447d4a45d1ae5148f847c5d4fc1aa2a1652c2ad82c85053f4ec4ed5b65c62d1f4b41423989125a122b48448ba0892822546d1210894b4c994ab081634b56103aac28e89212a2e9522929f84582e575504ad831ac252c21c67d7908751cb1a3e4fca882ea428aa8623a484a984482ea5a1eca2ad21191b4a50ae8f62944b9221069f8a293f12a29415c199212764a430a4492a1749fac254a362a611f4a48c8a38ae4ed5711550c90815d2126ab28b084a55745455c9726a22a9f88aa3e8e9320992528a82e88c8734fca909b12ac288a86b53c5448aaca3022829f82f14150c629122822a69f8c525c18c4542f23e25ab287327e1428c89729426a50860ca908925ca59ab1414844a44da2a3581221643c88a325410ba2d6908a0aca4d494a3e28a62ad29296e0aeac29492529617228e9a8a925213551d8f0a7a52b09654544d413e1d4369520f23e89107d2e541514147494a956428e49494a2a2a6ba93b46417e8a9292ba3249d13b0d60c51ac48a8229e4a47f24a0d68c8ad96e39d2d354ab)
(br 141
(k 10 27 0x738588e7133282282588a717a31a4612a5b89f0b117c0d65b8da2a62420463c8a78a71ce64a4606b0dc1d8118bd09e8b108cc948c4cc1725c7b0262242668b95f0ae172224b72ee4ec7382c4792822f499a4613722e999233241622753315a2142b84e8c61d4408e703da4645c4ccb715a6489ca3e2f4970cc9b1970b74cc3182c53345c9d93f24660c738a720c1124b499906a18a984f89d89f04ec854f48908f2ce919921925e93612326d211060c639c358c52545304faa622e23e1ac3685d2dc4f8e707399225a5b86d1320f244ab20f60d65b8e713ea585b8974841928b8e748c5e9361364186292a398444429ce0e65b983025d372ce2549b1ce4f53304b96e9d89193e20c3d94322c45c10a22e48cb90c647c9f0d22044c8538a211219c6a8be1b46282897a3c93f14a0992c42723ca2e3545281e4b927c5e8771ec2f4b3891a2e29c2590604cc69252529060d64493905e0a529e1224b533183384835a44853f2b647c2429f84fd1d0f6444b192156c4845884a8c556c4745d0f64fc399122c62251f1e4b70948a1894a9e475211214b44893304d5212144646d1220d64fd4b6044d488896a3a46453d29184224908cb8449c23d93f57414494a3e5b83546307e45c4ca465085b9391721622e4990b145c294bd39ca30354b112128c7f07f1ec1ccc189b10614c89073946528448a327e2959707325c9189f8449172be4fc5282309c9255dc8c8a653c972864fc52814cac9451e454ad21252322993d1772329c94327e295511191624eaa60454f4908a594f2224842313b29e8ba460b724254923162418123064c785b2223c8e74e44e89128c29414c970ee1226a8831212dc1dc4e88f0be518c2d58730a0ad2276bb88314645d630449532961624f5230892464182741f8910f4a36acae81dc89047a2e5fd2316e3089192e0a96aca50e658c58dbf74c25ac789d13e57c9082a254a3a4b44ed215dc4fd6713b5b44ed6308893b4f55913d25a5b82958f27e57c9196750c2ae54a4a16e7084b85304ba7a48c7b2861212dd2508f2863b80bcb713a51a8a39d8316909d1223188f27e39c54c9698f07e45c739461ce528fe358ac8e716e0b21cc39c47577564a58f2484b182e84b1322043d88b11e27c9089113a5183d8d514658804b8f23241e4b76044ea3a12e73a7224450c505531ce2be8893d4b4222a9a2e4640a6bb8a994616e4d8c932652c4ea5216e22ea1a4208f2dd6309092d23a2747714f23a57c9722231e53c88a2e59d231ac1ec0751ed3d2449689d07b52c2dd2109d2c44a8319232424c8184b71620f65e87393a4fca3096a466a83d8d512a58c224732a42f11d0b107b14d532c628250c29e9eaa65b8a2a461432a61744a8a609514c9b9574744746323c5756c0e6a985b88894b27a4d4b392954c9c9435144d5632d60e6708bb84baa60732dd4327e4e53b47cab)
(k 10 24 0xad89f94613eb984dcab96713647ca589513ea992110e0f651a222b42d20a326e3dab658c9ca2214652a2e1564a452885139054a22448a612a52c9c92e5b81ec52860d3b13a4b4a99391ac53cbd4443f90628a2424b56926a4742c29c85ba7645c5648e82187327290a6e2429382dd3b4b55b1272722724745292d2dc6b27ea189e847cc52a43148e96212a488d725a45451c12a8e8122454532ce8ea8e0a69381476ad1d04cad97b17252c938d69c835b06064a3a9c8d747c51c5c8e64c8939452ce096152a0aca1492728a8b909217a3c83c8832a4b10548192765e4225212c5830c893d16d530c527218a0232c5832a45c92d04e4b156d1547451c16b52cbfb564384488712151cbfa9e0b2a8651d172d653cbfab603e8bd152a2962c38155474ec2c4a38bf47467c9092e19353c5c858ab6b384f52d2762c4a596914b51429e172b390e0d65894b45461d8f242c18d71ec1dc23c2993d08f514870a925c4753b1ae8f83c82480a952152285171451e4b12741624ec6b89f18c2fcb38a912e49d1d13b1ae8f8b906d1cc994441cc3e8830bf2545148e96252c17e4e8c795251d1104ea8a4ed293540479628b8229632e48e82e2ee2e45f8558911724a5171dc238a58ce132738889ae22e39c5a4431724a434e39c928d513e35b86086478730a1a9624e27c6b888a96358e71aa1ce10d2514510e39c8b62c3543558b66c21c5c850c2708921c50cb927a938889ae1151dc6b8d655b0626c4f49c89394324a60cb38a29152c45c9db036c58938968629060f2a190e18c5f85f05f0c520c7708a9623146b53c19c5e93614928ac589b22c49c5fb3609d4449c9152a24845c9292cea581623b9563142acbf1168ea8e17e01790aa288f2c426c18cb1204264330c506d2fc4b07911e4a45c88321c4e4e7012c471cea585f86a23c4d97a354a717708751421cd58bb9830b150d452ac2eec1ac62729e83eace272a584891113a4b49494235d1f08f0ee51d450651249096327a28a8e8a190224e4748b8870f64e962162628bb84388f93e8896312a4b48e9720a612d02f2c5392d62728f8ee28ea19630a09151dc62a3a18a18a2582f12243849d431115140874554525a9c97214b5144c9512ee58c9092927a8b9560b61ac33a3154722e55a9e09d25a88939090a861728bb0e362bbac2093a2a544b12820ab35a58862a3a454b6941484169514aa9772c653ca08a28994545251d2c51125a4a4a104e84e94a8884c96150cbb8a191128205cdb9672ee5583d8ab45c49c9c96b2225e97e28a4f48e92d0b94e4e70bd2b46aab651a462b6062a3a4a421d251ae1392f4e71272fc21c73972918ad96b57c2524e58b336a391728c0bf2ce9194625c9b8e727645d6102f52318a5193b2b46a89496e50d33))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro c p hlo hhi w0 hr hb hs h3 h16
  have h1 : 105 ≤ p := hlo
  have h2 : p ≤ 105 := hhi
  have hc : p = 104 + 1 := by omega
  subst hc
  exact one_case (by decide) closed104 (fact_or (redAt hr) (redAt w0)) (blueAt hb) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1.result
