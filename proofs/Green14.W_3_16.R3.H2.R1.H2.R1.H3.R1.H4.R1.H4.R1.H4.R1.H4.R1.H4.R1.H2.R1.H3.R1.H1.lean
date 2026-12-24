import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1`: the innermost unequal reflection pair
is p = 107, the pairs inside p are folded, and 3 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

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
theorem closed106 : ClosedState 107 238 ((Nat.lor (Nat.shiftLeft 1 106) (Nat.shiftLeft 1 114)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 131) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 118))) :=
(br 104
(br 134
(br 133
(k 10 24 0x4ecc1121182a686093b49c8d92f19e2244ed290678834a53d139020c4da72509692264eccf0938c728444c93a722e55912715a658bb186534305294dc49c8993b15532cb2a2213d0992bcc12b249cad94d142a593b5b4c09a12ca5c42fa9cac214aa8833c7f2f693854b522442dc690b119e244d48df24e448a893248415e49d5b04191325e4e4ab95e28ccf0a94fc28c8915b29c0994fc2b9a10ad33d131772bcc70a30a32bcb75644f46584d18e22569028ca917c3683194a0ca6786793613c2b42b64e5790c74a44494a09c9292dc6594a2244c99e256548538ad2e62be5484290652c33c9b0a72649b98619e5da7624213213f4dca589b4a5592a21963d9221392946788b136256498890c32ed270448519529c8a10c313b4fcaf8df1428886195948429c5649b10e5c4bb1650cf2ba5c433c7b4a4ad44c8d1391522c42b49c95b112136588bb44c16289a421394fc284cf49c488488cb20c791721512244dccf35c56c18e9c857ae25953b24e264b0857ad28aa5a14d19e49c5395e1265c86096f44caf8678af4dc2bcd70b719e2ae5293f4ec1bc3d89b92f294cb0cb26e49c5a467a2619e6b867d1350d2d12906f93f564b912d1294ec9b29a4f48b9330a70cf4ed2b0bb494b185d93b53c5346085c996294294cf49c4ec4ecaea521846f894a4e2e4af09ba522a6969aea8865824d2729449ccf0f644c9d85653b2a25a45d8df1134a46ba5a25e1b41b52d2e460a42067ab25a489a4a15b5e44fcad8cf0cf295132e249c14a9b89d9361be32c5284399e89ab216257a5a14a24e5b8a193731ca78a7a262765d89391333c2944bccb19e57a528896a25607d5bd1315253c6f8cb16e23626e50c89a5a32c29d3d30c0a75a449976126458a513b196518b12e44fc52a4e2261f4638b72363d89d91325614a37c6593729e30d5b25e45c9395e30265415f56d794ec5a44ecb71865c89593b0a731d6d169296b1831d6d2aedc861b5a15b32c4b4c35c41534b4af27e53d130af625150978a32945a49f89389fa6e50c295134b44dca1a766188f0c307718e18645a8655c5188f2bc4b44989f8ee1f4579762965b8bb8ae8529869f82455914ab493732c2947b0b4b3a2ae53c50c548891225ec9393f30c7f04595e2866193b61c53c5c95f34266453ca51a958cc89274bc29461aba2861965cb0a05db0eab853063aae3faf229657cb48c35d42ca53c9d922b881fd95057a26969712ea9ca2a948898398538538e66184896f093184cb0c31969c865a4e528b4853a9e56c5c92755418e4ac5786191644ca511e37c5b8bb5dc1d49482e41bcc332c29d5b226af89d8cb11e1869692719b2be898b4b122d85d8c320c0fd554fc0c34a431c508af44d692fa49c9d85d5a32d649ca7a7a595154841cc9f889ab608d32c2864589324e5386392944ca794a0fa09e1061fca72da528459291462ec890555c4c3444c9)
(br 101
(br 139
(k 9 20 0x14a136172a696b2eaa88678f22345e4a089ea9a548c910f16a284488c30af3244d81b4971365c8792dc4b4505792e22d64c88a91b24a53414c3497e21eb5972332a38c95b4324a697550c5044fcc915211527ea090f1322866497215443c690b95c5890a08ad94a5483a9432a226c990811e56114109fa5a11a2845b97e1385092d0f4504a90a311a648a58c92aa4b4531154bca1a7219214abc8a9a7224a3aa222521412864ad290b72e49c97e2842441228aa865844ecc29612444cc8311e3a83a90212e468b91331ac25cb51765b99213915f4cc8d93b2fc5a44545d933504b926c5344bd8f03a95e25c478bc91a06f1ac4cca7244245611612ee61992548508294c92a4039324888875e46191a1522c85b97210e4d89da725452d0a913b13b2dcabae6152518c3064ac2235330529528d839961236af8b2842a6631e9daa228e22a1bc2c85bac26484688f2a4a896550d0f4c42fc2445a85fa66949311421e44c9390ce8a552c8a8a5a224c4c90b592927e4bc9117b584888a88da2d4989394b527037e5f94a9485c896ad22a53113216a3c89894217e2849e9272869c85293105f2524885292721c29d3f32513)
(k 10 22 0x1430ea59407750c9ba825c4b4850d0f15f46d5910f2f650d771a12ca4556d25a618ac8a1a1eb0850c8791b30d2105650f25a618a696e2669095e10f16157d6526e5349c8a92864f415e1525b95f0a92e42e49904b9723faca0b0aca5b4c923e4dc87896a866182943f8b75dc1fd5b0975342a4cf4f428620cc30971925c8a10832dc1925b95e4e5155053b15f2aa52c2be90ac293843c8aae60a096a5488d1732fe64a362c6b484fd4108343c51a5654c9b843cb29154ecb48a0a3654c1d45493b28e324a9a6eb6855cad9925044dc9d84599243cb28ea54c9eabe12e2e4488930a930c20cd09631542bc630b48a92e28793716d14a64a2a0a22448d0a934a11a5a9152722e46152c2a42a4c90c91525b8d193b03a992a08b4b2a2d267a2a21e5c8b499556450408687971324454a129a9e8379632d4306879954fc90864a96a18ad82963aae25349e96528664a4e988979370b743c9684992f16ea5822c8792d25c2f8a594a534678a59654dc04bd7b59492a6ea18b88a525e33d3307f12e5450f052a1e8fac616509b296b192d23e9b90f16e6259514121e25ca595905b9333252f2a647c96aee618286388ac92f324999860a556467a1e4b45f8b52bc504455372e2544ce9571731861060a08b6324b730cb1a1e25e21e6194727eaf9670579632a5371361ab26e9799d50d4b04fd9550cc997f2be55c2bea59574bd53052a1e296af95307b50443ccf08d30c2d53703f84a498534a517252c2d55d15f08a33aa69261722d45b8fe14a6797e11a2a45299299824c43c5f96e54c6908d33c2dc2965b96a97897851d7b5a48785b8a66485745fd0f4bd414ad3109b9860af30c9ba862fc1929786908d13f4b44bcc904125a2bd1552c52d372442dc6495516b4dc7f12f2e690829425c910be4983287f18cb512f0a516e5a84994d2aa5fa6625a04f6bcb533d2708d19e27a4b92f27e389bb2425e423497a6e4cd2d26202ba6e4ba8219e0c315e1fd2d242504971944bc2345852d25d4b04bc9716e5652d20c28e6197316e186aa8a309712f294294cf0a94c4ab91a1594b45655507757c30d890a5504830cf04592e618b0a7e4546543c0b894abc8b8ac6bb84888f92b24a1448d1729f85b8b894a3d8a08a54c451d1506933cbf05b8874c44cc51a8e5ac2e42fd3124226c930a22822625b895a8e5645f09392e4bc4383f8d22625b87b4fc30a2dc5753110e978bb826a7a6157106964c6153f2940e221c4694a1435549693749c3f99e5a81462a53f30c578578fa08fa7e1865b94308749c9724425ebd8af1672be4dd750a96c4a1a620b51324b8a31314fc1264b96e5c8498710ee61415249c38926266538a195e978938af21c2d47b29450c20c57922122618b9132294b88b393749d153253b02f99252c9b82bd470fe2fc7b25a23e0bf2357129421d1521e2e20af91a192549371ecc494310e9892d07f4553b04889d94a5f857c3d899244518af0912a4c90235312a48aa1e618468a312626c2944297e28e2fd0f33d134a431a25d5b0bf0ea67825c5f936bc89789b99e234aca5226652d3f2e2248591422fc9b9412b22866489693964c4a4cf30e09a4a409cc95e49f8bcab631a5485555d1a4a50cf28e28caf826ca109b4dc5292d0af16e5f83d9929982bd370ea58c64953276a184d92616a294d08a909b1bc3f85499e1851b05914b1a46490e15e296b697b27e46ca1a5e9882bc24c348c92d42d4a9294165294c90f24e46d0549261fca98528a721d3f05396a4843693715f10e16c5b87352c2951b03a95ea192e16a50c8d89da6e4cccf49c1523489d9291292a42946310e6488115a25a2669484b8a513b2a4519924681848d13629c408af2fcc3026c7b4ec3f89390e1a44ec2a4c90b524c21d3713b4b416a3d97e9885498618e2bc1ec17e3249357c9b8d21922fcc30af186c384697121ca503095e2a4498bf0872d4cf44d11))
(br 97
(k 10 27 0x22cad864a421924853750c8f9394bc04854356cbd95e35d2f09724c8fa8225e1925791f282a9850c454c92624dcac91f27297a9622aa3828657d4f2da45444a5e49cac9474b44d825d2112d3321925b44dc17253a1e12214a3f84895257cc94543b9529b89f94e4b55f21e5b46b864af610f214648590a731c3b8aea3ea18082648a550c16d5f2d6234b6932b2a8228213f29cb694d325610971993245493319943c25db94f44849e93724e43c4f543564448ad849d5b36a5345b8a93245048f8b7455394bc1594dc0b63f90f0a72dcc9052c5b1525391a0c920ca794b1ac0fe648ee35d2f266137324a1a424944d92d4c423e49aa29d85c97e44c35c595370b72144d8538a08932e402b5ac9faca2dc5187b2945797e1362bca384294e0755ad1f0ac9410a20524896959426c3d8910b752d1f0632bcbf057a6e15e4b99d16e4fc5ed2f1264188f92512711f116b5a6e09129c4192626eac820c912dca391a0e224ebd8a707b47c63409abf93723e57a9617229cbb09795929c98899ae61dc5f853a4e17eb5831c9fa968f84197622c933254316114f27e33c59c4d8a8a3e2dc9711506b5dc9999225e3245d9062a69b88a8cf26e24ebb97ea18d72b2968458468a524c26d691a91162664e41ecbba86468b399e9689395e07b2fd1f143048a2a22424d4d14c1e849d2d0b5926a184d16524e57ae21431595dd4b27a51c9894d2d226253452abece852d271274b4468a303d29aafae618d52c5da3e6489289994a2beb594716b62457d1f43d1315525a24a624270bf49c8983e94722629c2e48991519e9693124c0b925d2d1472fdc516125a4bcaa9250654dc5f86e48d4c55905655f2a21ca1e12f26e1c85699e0f6a894320c2f24dd2d1722860bd8fe5acb8a8629c654468a94bc6e49693156426d474dc9710f44c58c544273060c22e4224939370da9689128202f5ac510392347f14326e3497e5289f853a1e28225c3d93127e4549688d17917c584999065f9252dc2dc2dd1f09895213168c3d8b70912fc3f96717223e23ec58b6af8af92f65ca705311a898d185552d2ea4e57714145445513262a18a184b92f29c389151734fd2717b08b1523f88d11550c93a6e64a76948af858cc9484b894128649c87853c9896d4bc282325372ce44d7b31214e9093916e26c939434ec5f822a564a0abe1c4548d74bc57cb71155ec4d92717b1922649ea4250c98a5a8d89d85ca8254494939063cb92042722351b2944a4b729c99846d4f04b90a2c64ec830b74c4a3a8623696a1e2728985042dd290d22348517d224b482353b1dc1a429ab29391390f48514146cb912914146c25d3911b0b651a5a14a2149495e5f84cd430a72729d85fac24a405ba662bd3b0fe5f8bb2b6a085fa268f8a593b13112f2b64cc505314eca713b44c4ec98ae61274ec8989da9e4bd2d0a5ac22762c296a825f85c89ca8616e998aaac644cafa3e2822ee18e634a5abe969270c74e51b031d1f52c9992d4a4c945c2a426e2d22a56d14e504a52724b8529120fe1c4248af266328288fa069152194970a91c45b8893121f45f90601cc3f89f04d5047150c9383f8418da4b88b2940aa4a54305da264ec3681924e9691212e2089688912e2bc4b4a31a42a414b724ae9122a5434c40fe5788707f24c5f89f2822ec7d0a50c24c4d09790722256d1292dcc90832040d211216e52d290349364e4b68b72869697e2a4a50ca5040891291fc2886f25e20cada5a484a5931294a0865134850638b71165b52d12e1642fc6928209892e4845b4c705a5397b0a749c2f84b84ba7617c8988329449c8b1332fc4a43896e64894829c89226b68164a52fc3e86928c4b49b13710e2ee294348fe0d6519292c603da525399225ca923412914a2523492e5049c89f91b2964cca909749c25ca191a9b98227628620cbc8469295ed2d2b511)
(k 10 23 0x2724b4b393614e27228251ada5ec20d431392dac48c91225f8ab826cbf16d1365ba5a1f4a690f2823241525b92214650c5b8c9106244c74c45c426c5b426d372fd5f09b1f450d772a62722242725b5793042d5770b513e09b4e44497e22e348c919f1cd310c109b2947d4ec5482d531098a5a2765a8c95e44c4b12dc6f81629b82f97e1595cc2a5374ec5e49993153cc883aab61c49b16a67a220a94442fd3949c2dc2dca50a50bf18e9889716a67838a4e37c3d9161365c41424d84ec5b0b3a76bc8df2fc4bada644bf92614e33c8fa5e13b25a428690ee0455174ec3492d23e24c4ac4b517324b70a7564a314f4846f9722822f61626793649c9788b35c27c15e4d829e60a72484ac92d1372c428c9c95e6794b14e5082353b0469434ec892ca33c2345082783193f284bd99e1bc10a5093e2bc13133c8909a48433d39304589360f619e5186f08914a4f8b120c5643fa4e5f8508bf22c2f24844eca19692a62d8564b494a1e45083c982af97e1c44e5270bf2345492609f2fc438af14b14309d8d22355f2fc12d1a47f33c939262862fc8b15219e5196a18e18e4685f95e49c548468f621cc909689308d05291a4c48aa7613e146488b122d5f13b2566784692d49cbf15212728e4ec25a3f85f91a276a5845a4eaf92625a5496a0b518f2d4b9af607b574b7abe4553b3224ac4584493e16ab489d99e19e2ba8a9694b4bf26c28ea185aa5a33cc707f43c29616f2355f28e2969392631cc94a427c5795b11626c648cf37c1824c4888a5ad24d852cbf1322e42853924e146af8a91be9684da521822f22624a55f26c9c85fa9637c26c5f94e2a4568cf23427e9694b3125d452d292625a89689d97e64a2e8989c93109b50450c5b92510614e2dd2f1361e44dc8d0c91f44dcbf0e60a94bc8716a1214dc2d52f09721c4dd511525c85ac5b9371824bd292da604c48978b95c4b095927248527056cb09654b5512ce3248f943051aaa55d391532cea585c815e5c97e2c4811322a45a850caf3242d4b7505174ec4a42e5272361264d8cf35c4a46085f82bcad8fa5b49b0c14dc4a4874ec6755912916526ca094b4c41592dc9708a952205314bc063305170bf4b45a8d992608924c4ba5e27624cc92e44c424c564cf26c5c92935c4846355149d2b09b94726c5b91f25e4849c8548d7272938c911f1432b647c28d3713e2da678c126c64849cc912629c4d84ba5a25a568a92bc39850c9b936182b68b51922429397e1361369b8af18d5b47d16d35d3b44409f866968b48c15f4d0a2e53445d47059d2d23e2bd1713124ca395b32414c45d312425a8a3a6e11a4a45f99e25a2f64dca912d5b4324968bf50d3b05493b13e2c52d09d89f4b4b50a913f2d43eaa651c5c53709f0f62e227c5f87d4c411a98a760732a53f0871261b43e95e648a589330421c5789b33d1144cbb))))
(br 146
(br 133
(k 9 22 0x26d2712144caa8b70b398644c358da50c3d93b0c70a32a45d9272244785a4544b7ab2244cf0af44463819e204a30a3564548518f629c458524cf32c49850ccf44457c8944d2d026c2bd6914e9688a95288863a725242c4891829d82764d99e4cc3d96e508b90458bb122554bd82452b24c50d4925a5c8ab8ee2deb384899e4183a8c356c1431dd5715e9b8a192b2223c8578c30af2dc4684699e1ac30c7911e4dab2284037906b397f15e5d8579422de1622964b4bb59c4b49c94b27a2beac8a5a225099e0ababe274518de1ac1224193933c50caf0f261a269184384b43489d2bc4a53715223c49c8b17628ccf0cf14b21d1307f18e0fe8993613b26c12933ca4a7652cad95e2ec7b09385bc9ba4e4ed4d0f614667859d2d44d591b426c939133044b40d228c32c751b54d0a256c578931825c833d13047972444bb48cb50991721722844689d146b484c9120a393d4554f2dc678c70ad0a92bc444a70b39069b8a1845caf29d4f25a2ce45c50cb1a2a28628cc593713322e4dd6733ccb30d0f)
(br 117
(k 0 0 0x0)
(br 137
(k 10 26 0x9d91f027a761969f90e0c721caf0931361b49f9111bc13a4fc5da76136438f609b304af93e0a295f08d5344e92249871176196438498488cb10627c5d84e304ada6a10e2a45da226783d85d8cb224ad93f18233d17149186112274a69494c45c93914304f93a2bcc331e13a4d53b28e9484e84899e50855d432228b8888bd8c34a51f15b1863045340b93046187b27d1f22a9481a54933c4a4a29812baac813e234930fe051274c309f63c575354a4b6a6222a04e91a5a55d13e33a9a96d4c4262948461263885a45a5314a4b08792fa1a84d4bba528fa7622a08d6749aa622e452d5927ea38c4898a5247c63d6945c4c44f4aca6a9086793d117234485892843042769886928e33c498948b6ae844afa11aa196d1311171364493a1362343c869284274af4455f2fc16a8b828c21cbb4446396230c44449c9d89ca2e2e4b115f47cbf0449762225f8c211121cc78711324e4a491a0619522d4588449671524da2215957c6115949db5111684033d4365415f19ea186b2c22ab022be45d97444488c7ada53d691725258d1274f48a858a9a968ac85493d33c8f852c9489499e6598123e9a86586593533d4706191f4a48705a446a526194314233c9f0cb18690a1e0b518c19e3195e2e41ec1462589d15e4985342c44e8e227ca39262848b189244bf0aa25a0ea5a8ad0c2a52ae9731026244b44eafa8f9592d216a4b51104993a13a5a84ea9a22e96a6225a5086552d454285392fc2fc34850a7214288ada09d1694b4bf0da0c4a3e0b147c4e9115744b4a12fc35a9228c50d391e4182508af0b21ec3795f20c0af18f4b4830b395e1e88e16d25a23a6225a15e4e83d132304590d60a6296a18a307a454146b689d4e4a133c9b1490cf17e1065789f0de2e56905893a5345240a44e4591492220aa1e888b1220456a86b489ca5a2c62741643d4c483013d4333ab486a1ac8f9362ba3284f85f8a4a3e4d9391e407724c1a4378ce2244c4831464d8552d4bb013155c9b2da1324a54327c4e87b0de5d83049b09b27423e3047327c26c4f8965f86395a0bf2522ed1f2d40bb22458cbf0b52d22ed8d11f0de9493622c5509c97e5b412d252318931cd5f0888e69f90f03c9292fc6f11f27ca302397e262af97b16a2f8508518c1a3e17c378a126c4c8ad1a427430826c4f92628c5097e48827c4d9761364e8bf18208e26c949462d41d4308a30e64899e4684e49b15e43c8f89d89c9315245791f2fc31c2c427444893284a4a723042748d17e2d430e4992243ccf15d4fc5b4ac8692624fcbb4d415a274988924b42e4b513e1e48f89919e2342ec5c946284878912a42b42ae0d62ec3b84f5244ec94a22a18bf1c408327445895132578a317223838a3e4c41dc1dccf17e1ac8f85f93e0d2518ad26c01dcc11322d93e20c3d85249f132339761bc252569161b44888f98e17631ca30bb23e4e85b4bb35e2b41c49133c2725197e4685786914d1dc4c42f81ec4ea9657aae0ee46832895244678248de28c0dc792a41294d4af11a47d0f30d23)
(br 135
(k 9 18 0xa917233c19e45cb69152b4a099d0ad4bc2249d25a14333c1a4255292dc14b2a4cf25215250c5691f2dc2a51725a9884c45096e11667a6609e8d25b95d4ac50c2745b92145c9a88ba6216ea393353caf025ca5a2e4ac4c5432c645458c4885d4a49996e22427a578ea264b932c2a48d8b90b901e96eae93522a57a4621c539812ae4b4b988b2da5656b2f6123282514afa3e4d4b69592aea588309d26647cbd9352b258cbf08b23ea78445312aa47d3717b11752c609232b2262c191715a4eaf62968a8cf31a41a2225ab580f24ea221a4bf0691522a25042a5112b2a5897860923262164835ec1d56b1322fcaf16b47d43050d2d2fc47c6094e4dc41a360b691a2dd112b21d44c95f2a20cf4444bc8a854897544a38de3461bc9ea820b4c691f50c444a09511636a427531137266aca6a15a0e61164dca92345fa5212958c4f54f16d4c44098f1630b72da98a8e5f411a989292aaac8b6a8215e2b4254b709733d1107b19e224298990ac8a6948694d54b09d1112a2a289aa4228298a2e2ce1352745692d1022dd3131e02faae9484ea9e26a8faee1574d5170da12e90947131504316aa94333d1b32cc3)
(k 10 21 0x524bf1065a4a892948c9b9410b22ba0b7504b914931ca319e28209f504b92ec524af04ea82618535430579225ec5f84f5672e541186b481860f24d9062fd6d4e432a5695d4a5234ec12230cbf53c2449ba62056ca6946b393f504c5a5a04e93129ea1894a76096a76a19315049592325d2f05694125a6581412bd231232b4a34ec5051b28454450a4e12324e0f61065889d0deb484ea529194115d2fc24658a5aa189695227caf0f22345a82dd431260971292924188d50c35846a3e4fd232ae4e9372da2b64dc8d15726eaa91527e47ca0a6216e9389d9374b40c605c1593712347d3b09f246969272fc1a42c8971571169492d1572a44f95e0cf4c49d86f2c61e41452bc6393f50c831291521e49da3e2760b6a196a5cc5394f1312765f93752c9b04b96a142988565af2243c8652865045496a9389d8988f610e67a6e090a765649b04ed69224d0a62968408a113a1bc274cf16e5f85a8a093312e4d84e9272fc5f0b505d99e2d44993324e4d8ae97e3484e85f942136968e615a2525a8a10b512e4e82a56d5042a52d17e579960bf26e4ecabb1e17e678ad2521671429888b2c45481b825d7b27e9d97623e2fcc702684526e5f8b10ee2747b15716237850847d6325a9d8952dc2dc284cf17e579369181124093665808e4d88d05a9768f8592669d8a121ca313b2522da5041e84d25c5b4bf08d0f228a49d550bf48c2fd4119612e49ca714517e2343f8a72664182ec678bf48c9b1314d40ac97e4a5950ba51d432625ec93a6e2d248c04a288792fd6d27411f2344d30427c4cc9491a25ca90418f22d2948a199e568468988972465488ab323424a891ab22fd2d30d111430b14c42c52b11a2a44a4ad11f15b4c45898e2d40d24d89da724a4b711f2e46dc11298b0264c58d3922a5f888817eb6a769c89ca5227a2dc8a9720b956d311394d4af05b97233c29e48ca6a5a25a448a913949c2dd570b72e41b44e420c5b1122e45097e9d82fd2d29c3b8c59a1276262684bf1320e650d272426792926c26c4ec5f93d2469c92931d1b0579430b51554b4555892d2a88958b94a45a5111692dc468a288f8aaaae948a90aba3e448b6a7211f1b4a197229a96a629184b4af53d3926d1f09b26433c8311f1a44e52b11f1725a92104e96a2353114f52c26c2625b42b9361a46d26a5f85b49b16e9681392fd4316e4d92116d4b47315715506d504bf13a5144c91116d09b2753924217e9695e9d826d2314526296853c9b31613ea1a768d88885fa86938578a32c6439762624b4282508b6a5a9d85b86f46c2d4b91312fc2e4968a126216e15296a7609c96e9d82dd3b1525a85ba3616a5c89897e418a6a561224b42e45fb1a93ae614252c6389693120c49cbf64c4ac54821c9496a29a0da9d97e14d4ecada5a2829589d95e4d823e4389926c5f9725185f8aa8369152fc2c93b2722645495e1222bd4104894d2fd3104e9125044c8a949c534534544812fc0f53d15a5c84e4504af1524e8910b54842248d15a50a866589d91111125c19e4ec8885b93b28a1dcaf1692ce5ccb692967c2bd5f1114fd432c641811a11aaab1aa28ad26a145234a0a9a4f4be981056ac6a882354527a9c89c8f2141624a19354ec50d1115f3124d42aa469855449ca628f8b48aa88aa628d86b09896f2e6a8a3e1392622622a48d106449151414f491a761065549191b11f32c7914114f54488a969684694522a4c42d24a493a62244890b694d4c48a94b1224a44ec292741114a49d1241364493511a0f411a4896e49c3f8d204689d5045052d5a4aa8b4a2247c79051d432966592309193a9d8468ee27a96a72092254a888124e252489352bc4b40d2369152043a87913b2863f8910810d24c448c49d4b5449487553405528c3d4f44c45d2e4bf30d17)))))
(br 137
(br 136
(br 100
(k 9 21 0x2925a49f923049a460da519690a134248c18ea197318647c9d2b63193f15b0df17691a4e2b648c1f5272d22d4528aa24e0daa18e21c94fc5f4a499d2da0cb14a1ed4b4cd6911f56c27431d6d0ea9184e8c707d2ed8d2354508d4a42c44e46744491a49c9d4c456c0f22ed6d16a0449315a442ada6749f8b6afabc8c08c08ca1421ed6d0518b55a45494ac685155b1845a5292342da2fca514217632d5f0a51869f8268a2ada9889fafa09891a28a2245494a1e56d27e1ec0e8355a49d09da6213e13a5797d30c2164e976284634be96a37c2764e8bb11607b294af14211a2ec5784eab6be97e3e846c98ad229649d6d1450a92da28d69295374d463411ac6a460fa9f854826a42514a52621be176ad830d5b29456d810a94c42ec988a92542b6c689493126a28e48d270c32359d15f0c64aa8a4e85255f2ae11a9c84e53149c18657d315cc4c5931396144c5771352b6a58369452ae37c1d4c714630d235b410e242afa7ebeaca33a04d31c5f88b1461126585492a5290b124428bb0f22d230c2144a94a269390a54d42541d0a50d46a4618af6d414a13c9fad24d59d0c314a0f24a80a27e095134a50b42549c81aa6a20814eb4834b6a2689f83a2a80b24487b286268b4b3a4fc168b48d22864ab02bc8b488951413427ca19521652ec578892f22fd5f0aa069152224952342a45a48d6742d42554549d3113109a98e42c3687b10b2bc284df0a90b21c4a19765888d09511a2944104fab6152618bca6230691aca1622ca1a412579254578720bb2c4610b104d11a29d690d630c509390518aa4385894a184890548c32ce9186d09f11a1b44a91221c795b52d)
(br 95
(k 10 24 0x1fc22cdf13a28a1828d9774d490898a4e15d4c4d4a524fc16c27e286cd98d574228fa146469450e22ec5f52112108d13627e4d82f4c4a4af216c4fc7157433a989a92c22bab68852929a82c5351694c4ac9216041c45253564c1c4469763d8b98cd849aae9891f2924d49083e91f12124c28d5b51411298b02292c98c62625b45082c94a4ea760c61f42ba31a9250c2747703d98326a989214fc1023e89a16d2749992159413b5756924e5d49a86511b5f45a8ba14228c2761e4ac88913c1192927490a8a09313c4d96d1465299e15d4fc674468cf1dc458a193f1ec33c3b8a316924c4853f116c685089308d22c1dc458f6b6a8e11f5145b4326a18bb28eb4a6a08924eb6a620ea94a2e28a01a9362353106091a8faba23ebe8a101d5495749488d1123e847c24889574a503ea8649c9883e942b684496d05d8e23e93a4f84d55d13e4ec9a85114a5d45a8ba194a2a622be8f845a8623e4e4a2afa134b68a109f22e1c427c14a2841924c305172ca22d791be4684688b30c2766182044196d1862d44f0e208c30c3916d1cccf0a74fc1244ec89294144af2744ec117514c693a16a468a3aca2f25247b6bc1365a93f027cb557ca389d9860f62864f99e3162f25a87231e27c3d82789f284c88b546daf15f2763caba13113c49c252af850a4e6795b0a129460aba2b23db322661791ec9b26a2357d09f27650ca39392fa2ba4c49b15b5142956555c2624d4a113e30c608ca0cf274458c31790e24f81265086933c7911a1421449509f1ec5784e94a19e37c4193b1762bcc15b47d52c2f21424f89d2ca4fc28c4e9861362ec4199ec6846c9993b143615451865e433d6503ea925e53523ebe93107d04d9431f4938a489f1621e493a6a679530a31a44d446c9d4ec5785089d2944ec8d13b2e214627ccf14b5a4c35b5370a5a721856342be8f8a114908d6347d1ec118c68a488b13e6142849525209b1f4b514a30c8d13c57d3109394b524be8b12d24e56d0a5a924c4ad953050d6d2620689889e674ccad2272ab8ceab24a4524235571e49d5142d2a297914509b2fa1e47d07d5b5492622b626c284c28a50a2b6a7208345cd0959063524524294692f2af91a1a96346345a87b1622548b4a56509b15709d18d2922debc91a1c56d4ec9f8c99d113a4e4d28cdaf2a1813aa1a8a17950cada7213a98851d455b40c6a293f045a869d84c5575ec9b60c28ab68712961369f97b33c27462d490e293822c9d976276518a528e4fc50c9da6207d0a550d4502f13a9891a176938a297f0894c455c1e5690ba2484e9792d413aa294629238936af80325ec9b5e462c9d85e6245a47109d49d295752306f912684c68448ca12ab299114311a11a50ada0ca5b59d0730588e62ec6196550c6f89a067a8649c468b694a9885788e162c88db8cf2ca5088bb169c8508a50529121362864e53b2c4285172cab48cf1642c46dd6d3422da3c85b4b110a1343c858942645391431846449d961266c6b321122c22688d1af14a0449365090a2356d0ca2625b4a992115f6349388d67406d8b5642da528c322e33c4085b4294470639622c89a4c4469122d2328b486a28611c574294610d205d4c56922418434ae20e4951315645a44496a13e4ec518cb09d8cf22eb495926c5794208d1369d93f09b2624fd1702c9814ed3514314a6184199e9c817c5c48926c48c2249b1ec13e50a7e07f28517059085284cf1863caf2046c8b1a45293b33a585434a52d)
(k 10 23 0x1452762c4492753109d684c984d49d5a4448a71522946086389ab6846c3e99e0f57d0c12344fc19643a6202c93a1f43f9361ec938a909d2bc8588313928ccf2b428c9c815e2a9361dc4f9622944989485089b42c234a3057a163784d8a145c2bc4d99e10b29436926638a918b15a2bc3085084695a4e559252142448579526582845f0da0952d25799e224948a715241810a31ccf2844589308b32c548f29684484708518f27d3104f0ae98e214690de27c24ca92942f22f82a46310e3795b13eb78a1a7e61842c4b49b126588a929620cdf17d1162f227e98a7629e5697613f11707730c3e8a527c568a90a91765182384f9362b8a487717c30caf98319c8d0c31bc588af0b691a1422ae13d1f0da4d83a8632bc18c3aa16638548af15a27c528124af1f40ea578d61824999e0b14e49f87d2b21e4678a915e6f80ee5489d5bc09e4f94a4ecc7850c969454a4af17f1452bd1713b4fc06d26c6f028a862a44a8a1936578a1a7e5d85d8a927e6084d94606191a4f84f8be1bc50d3f31c0fa30c608a113f294578cc946859451451460735a52d09628a33a51425a86176968a292d28c39143146b286082b0e614c14d9313c9b02893a1e4588ad1495b47108598624c5086308c2bc588ca6784e8a937c8348c2a441867827c7b21c858b293649cbb094a1663826c67b5e9a8438a29122a4a707b13b1261263489b4c4df15d0cf4a43e8a92943046789b2bc112274bc8a94d433c59d275248f8c68bc94a9493f06784d89eae8a72a651c2f2aea6a9899627e56c27e49c5495b21c6f9421be33c6b0cf2bc25233c5489a2bca509f09f8588ad10206a44abe49cbb1964384d98e0d26f8ce94a2bd314b428c9f8a5089276614a294709d294cb1be1764f8578df4c460813a3e8ad0d22a4bb13e09d32caf14a67a6e09311f31c3793609487d26c3d9764f84f94629418c9390b15267845cbb19e96826c8b19e1849395e2b24b4df48cb5)))
(br 138
(k 10 25 0x4b415d2fd310d63f9670bf1f425a6482c97e388ad12d2be26ea994f0a94eca3a1e0584c88a254a1e2fd890c905c8a50af1490f49d32496b3a186328cf0fe0a50bb9924eb3a19d22c9da5a0449161d54d194bf05f83d3258509d97e3e8ad50c19630d9d31a58450d4d19e14a534bf0fa2b4aea4e29a12215e578ad33c28cc74dc5f89f1265084ec6794227c498bb1861a569028c55284528c30a127630d6d4e41942eafa18e2762fd4952c0d2658b10c317124496848a962c4bf1e450c1969b8bb186194890cb1a454a6203d8cf284cb0ad2645d8c34844b4b493b4a40af28d491791295a41f49891614e0a11e49316226294a922ec07f4c47d1862bc4884f5491422a8a507f4a4a32fc2fd2157c0fe3042c896a722d24e47d1294844f5312fc7b186534568b115e17e9892110e264678a925222c30d2d4dc2fcc70552ec831810c309881ead2528c61c4549493022453d0aa152328ba8534a930e52d49272b68618930579961311642fc16c8350c5a46b098abe8f9860be498c62a49d0b4ada05aa499d0551861a45289a4a52d324196b38ba93b25ac59790cb02853b106a195f03d0ca6194b09da8e2daa5aeab48ceb4a0a950c18d3d32531037ace2a6c59795ac28c15e65856a526784f9061464585accf21c0d21e81ad790bca76b48bf1e49489e99261a4287a6a13b2925184ed3930c54ccf0c35ac27241a5223e27c0dea18a30d60d64f91f30c20c4e8419224e4af21e284678eb2a41862fd491d6938a694909e852986595351352b4758aa9085f8b915e4ac2d24e53b1434a49589595e286909461ac4ac4994933c17ea1906146055d4950c94b3a56cbf22c116a185fa42af85fa4e3ac33ca918c07d172294bf0d2ce864b0e30454855ca924e0ee25256c9d1521a44c81f54927c2fcc150c24c1743d0da5b49e9925d813a5da865ac27c588a52fccf1d638a4623e1f44b539035e50d471b54ecc6a6e32256a922da14b33c5514a15aa4a5a17e46c568af57ca109e8b12b6b49a929a6249ca4229207d15a508a907a9b9a54c427657c61b6659c0fa134c897e52896a6a5ac57d470bf29a4c4b3a6e2b5290758c313b33cc48a1a6a5fc5255727a0f23e8a193d0ceb2aa6a422d21343e8ad30a5245752d4a40a6b38c10c115e3e95b4e44e44e4a199e19e948eb06719e618574cf15e638b24186b23e13909f19e0fa9c98e146af9270cf164af1522941326793d304204b114927a27458a423aca1014d496e4588a4b125fc574bca9a1492c5691354e44d4810b915d14d291391395e4a4929304bf48c9b022ca189498628c5e44b5431430a359d4933c33c6193f0a656d390349760b25c8c795e56c5f42c8c3a72618ee3ad2320c26c31626422c67a925693d16b28e4e449ae26397913f0a533cc115229c28c4b4c714a5e454996272b4821c2452d28c54c28d492862923b99e13648c6b1471cc57c7b051a724189595d24e4b4b899612d4e49187d0d25c44896922c13245a96578bc94913529214ab29711229695f296b0826c6788b2bc58a423aca109c8bb24232d3f2fe0deb794f029d3f50cc3050d2d13a378c71422861bc525712429f8908a117c7713917155c1e94729e12d5ac9c92128428494971274186ad8da252284590caa921345256d30a2fa4a49d27a0d257c4e86d29290a8657992858e1)
(br 144
(k 10 26 0xa1850d1f5343fabe09305bd492fcc888315aa6a869682ec3692623e1b49698627c16b50d2d33c8d12d4dc4b423e469790c915f1693253b11a11a32c8b26ea1830af6b7846b264e4a509ea8623ea69821962ec13c9b0c90bb4b46093750cb516527a5150f13d0bf534b986494a938eb15b13b27a5293f14d59c5f4288b495956ca691f06329a15446818c47c2aade618cb0cb49c5948d294c903d97e37c5d96a2862b6bc9674fd5f13d1929881ec3c88513e47d3d2b2276949821262d23d8c94ec4f8a72b2af89d1622b42fcaf306264438649be27263837d692d4a117d1294f44699e1862b24a40c250af26782c4cf1be32c5d8c34fc0bcab2498871462eccf27e11a9496a2c25642c41c8691864a5792fc1a45bcad2946d4c94b41921865d8af93632d3f2525aca388f98213d3053b0b517e284bc94505095a1422b494b6aac93d056a7a4c99e4c5370cf18128c5388713e1461e85185199e27d930349465dcb48c15bc2142158315e27e538ad0a515e2745692217d185a50612622b58130c2365e49f2d60c23f8cb09f1ac3b84ed1b20c438618f61864589e0539462bc4e8832fc588c70de0bf28c418c71622bccf10e22c7343d3518b165142bc95f3224a4989490469654c4ce96b0c62de35a9a2f259c3593b08d4c4ce9914b42b62924c4c8af6a68535855f44a44fd492d2ce85ed49262968bd8fa284524b299d5e40c357cab94d3229692b26eb593926c62c262306bc9761ec278731424d857c9b5ac9ca8a29a4b4a286b1570abace5d87d14d57c9b1c4594be9290eb2f2704c5abe1329c83ba9a136389314f42344f42bd791f427a3ea765349685d8df18b4f46b05ad6f56c9e89d9be50856cc0a7a564a6b3a2ca5e4a6ace1be565314d429230c9b0e62bc1422fd6b15e6782fe5f8c32622bc33936498618c5a9a458eb098a9a5d8594bb37d270b516922c4e97d13d43cac8a69625e4b385d85d99515e43c27c4d99eaf833c878ee638c6ace4e4a38ce8afa8aac85bd6b5344f4df04fade2f26045d99332a27a5e5a357ca69392fd3b18d06796b5ec5f9812be51c9fa9a2fad198716228ace97952457c4d4678bcab257c9b0cf15e519490bcafa2c44e8a493616b4ed3d2fc6f8eb28456c2724ed792be1843a8bc93a5a4ac99115f5257d2522b55719915f33ebc9810c36542345d99f16237d690b3a526a4c08b10bb635491671d655ca295b2d2e585a433d455e433d2927a35863458ad2604ad0a2af29a859d4953418eb494916298a5aa1a461964a424e23e3194305f234cb324418df0f61960244a518d4311a6496f1beb48659272d41b41c49a86491aaf8b524e5d8be9811764c49b0a31312d213d4c4a3324358831362b45a9421291921929e8df57c5aae613f32c2fd6b2b633c2ed7b0b51722e85089b294648a794504cb6a1ac61af23253515f29a98a5a14326c514ab94d27213655d432fc14c519390b49394ed431314b4cf09a94333c1369c97e57857a4e09b2bc6b13b17956ca187d37c2341eca18712145ed571652ae278a1a7249cc3056d57514988c89575342629da6a2622629daca27696850c7b10a4b53d07714d33c968af59cbb48c75a2e01e4184911ec458510da294b50cb67c2d452ae607331c578b799e15e4283d9be3aca10379762b48d09b14629c9f8ad30d2d0fa15f0a12553f09d61c15e49ca54f414e52a6a1434fc5088b15e31d5b13d15eb98538af0c34fd2d0a504595e6f8f63acc90bc9761ac1060d237976106578ee1065185d8f20d62f89f8af1434f4c904a976468a109909e992284af1260ee5d83b88d28c28c5304f0be1e446936638eb0a69432bc28cb10ad2345a8519860e626c5789d12a234bb33c0d6254af06b20c5a8a18a10d65185dae60d62ec930b133cdf48d0b)
(k 9 28 0x9f8b2ab229aab8b7a7626c93a465d44ed350ca2345095d2d5592862b4a689b11a49d230a14d4678d213b3840af37c4f9762b4608b49629184899e32ca92964ec4d8e128616aaca46624b897526a5344691216a5c8c92ca98817e9895b4d452ccf15a57549028cdf1761d65789b18e5652319ea28c3216098a969a8cf18618d256564b54ec57c989922fc9b80a9564b2aba624a289b05a9be938e12865345c8c94c49f94948d3d22e16937c428a115e29c4d83da6a262708c71961464d4bf04ad693245d8af42c618cf26e0508e63849d8990a330e588b90a114523e20cc917e42caf0b112616b2bc418499465f85795217e5c87a1925145f8498bf2bc4684a9065d82c4c594620c548af1722985d8af2160b10578f62b8ee22c95946ad8498b91764f9be26c56c4a94b2762a45887933c638c318291a7243c0ee0bce11722ec5782569c93f37c4e4bf13631c70a4624638475ad61be5c448d4d2ee5ac9a8bb14e31c5f93e52415937d230df26aa693b196a985d96926a26c6593b57c4ec87098a4667828cb38a11362b42a85b5792343f83589b2a49e92726a295391c24c5171860c916a1922c49c9121724d83d95e292102a69760b16d53f0c90af0be518bb48cdf18e32c618578b533d0b4b4a3929))))
(br 107
(br 143
(k 9 22 0x4454311102d88a962a49112620ae96231aa20ae4684d8d691857c4493f234d187704fd512f62b85faee4d8a8aa61fc0775149b929076918aea7e06322453aa61fc4456350c2461f54327c7b28c14d234588af172a49312a24994b05247444a99129aa1a4663ca30e249d2b0de21c2624ad234bc04c98918c7552494831a220cc18c4b0564d818d5714553497aa22bd230b1028c8d48c950be2e49315f0ea3d8a28248665455452315744448ca8ad60af5dc7b06357cc5894ac6a192700f652449aa21bc3a8af96a918a72341112a29189314e3198b11aa192754c15e4d8552b64dc5385682247b254ad89907b0ee9193714e4689185dd2312157c4551150c48d6b08d63c63c17d5f24c631494bc93818ca0921096a19729d814928d7b4ec205512a6146af86f29624c3990e11150d1b2ec48cad8498a70f6146ad97d0de1fd5108d0710a357c5fa7629d6b025ca348cbb025d2328c48cad04b06f57cbb14e2be14691ab64d8a884d97625c6084694ea591b13b13218294a4e12619525c9f8bf12215c2ba888c6518448be922538518bb14e4c8518ee27e2b42b87f17e29c2786326c5144f4c11224a45689927d4311b0d9926282b5a864c452d232e4c3)
(k 10 26 0x534850af24233d2d0734f4a0945252252ae93f0b999e29c5fade25ca5853559018c972f2a1867a1619e534bf48433d3d0aa116468a1a822424f44489727e94833d2d5b4224e12ec2764f50b49c2fc4d88725e51a5628615d50d4525611e4fc55da53265e45145daaec9ada5db1e6949b1c2958958bd96b63d892ae6dc9694b2a259cafaf2a182da55c9b4ad6312d5fc2c471025c5db1e2e4e11261c52f0e1535491a505699e1572ce565792fc9f98d50c61d4d25e9082ae4846792f2c6a485dd2d2aeb48bbaba958b6a9a0af484a195f5649394b2a285827656976575290564b51767088317203da5a2d69f93627e7089faa259c5ad5f5243852f2965fc4b54325249d3d48c1460eea2a4627a56891a5a1469789697227ca09861475243892129e09b5249089f50c2ed3d1494b4af85da4e4bc5840b92bcbbae62ee2848f14333ca7a9252c4853b12149c978b19694f441a1604d8b6a8628636ab6aae2ae9fa922da26c711c2958332a48a4b169597d2f2a68a4ab614642d3d48ca89410a194f1bc5d8a34a461a2a21650d0f22224222a034a42a393d2824ec51c892b24d94d08949c46a564a48883d84ec4db2609b57c9792e318c985f92e468b48736044bca6806e55d6d2fc478a299e2da3783796a4d85d09313629226cb10632d4aca5a2a62a8bb8b508911e33c4086d489304a29361462c91a4a455cb909594d26d3d0498d226c9495a5d858858a9a5a42c52d27a2344d8a115a29a398a492d25c18cb50b9514e10af049972a68b2a5e2b28892949d2314343c11a879270949491123051110f5654329a2929084288909718e54c948890ee518e124e0b256c4a9490bb24e0de4d8d25685193e2e52330d3114925e0a4a860b6a8ea4856ab24d99e3852b2162924bcc309b45459c97a4649c142919270e11862e4dd90b2f2968854f40cf25aa48678c12852b13e30caba824a49d91146c2362b24194705a8a715a52425cb146cb595f50c9b10e4bc4ed2b2a60244bf1623045258146c4c92115e4c4a89369185b4cf13e0c627cb116a31d1b08d4ec45446a564fc98921524af95325e322256ac818ca6a92a18e10852341ec448560b125c3d01ec9b4f55d07b1628aa4624646c9910e51826c45523524b088aaa254d0b0a493642c9591609d87b0c78c667a36454969310cf4ac9b027c850cf25c9da36282608a4a5643c5251509b484a893128caf95305f8c72b23049892126ca895f0b523c5ec1624b9361363d89f09b5743044da2a12e468e128c18caf48c4382d54919e304588a72a6584a8a162861464d8a4a164c495916bc86785194324e9192d14316a2344489918e29c569164ac88a520fe22a8592b123384939721434842868d99e4a4182319434542e52f24e21c286a49531594a4252ab97b3050b046a76276a188725e8889e8a89590b15248516d10a8a94504b831936a49590a8a8a4c95e10a2bc93a421365b4938a18ad525111432222b2a493d4a413c2348522212c50caf24e17d3b48cbb06f1c52863c82f91a1722e8b59292424a8b588d9210b22b5590e12821822e9721314ed2914d27e4c450d155245b04fabe9189909b02592e454a30de292918908910c249cbf12309b15c2f891a5e0be9d84d8de5d8d229211b29c4c89f1460b64b896896ac820c6948c4b44d0a194e3787e11a146ac82fd232545382e88d0f2608990a312148cb90891722d69695913d07a4c88d12c172538de4280bb5e4a298d13e454790c2215430792345381e54322450d5912d4a45652708d3051130d37))
(br 143
(br 117
(k 0 0 0x0)
(br 138
(k 9 19 0x9f09a84f98e19297a365194b28617e9380ea8897e0c66385282992e17c5054948c5396e5cc18d370294c913d2e44e57d48c3f8be9371369a97e13629226cb710e3c88d818caf31c0fa9196e29ca121e51a7603197e2a4438b912329a694c897d10e5b8ada2e4b4a325e53c93a5625a25aa791b0a1831a6e484499721432e42e5171261ecbf05f21c9884d42e4bf484548b72bc2742465749ca86484979722a4c94ec1115ed3b2429397625e52c31a15e295372842854b028d39132a0843a6ebe8a08f29d84ecbf2e452c575414c42865044bd3553d2d0bf1534d44d53749c0c69d89315352c4eca30a9a829888ba5a58c4452703795e2e493a6e648a8815e9da6a4c4b743ccb029d3b4d42761514d57d282444974dc4d57704e422e9d9361265b8a928c5049113a43c9748c4f53113553c26a4b9172469684484888b91126a43ca30292dc7909b8fa9c93115b1112764494a09dab69194125a4c4b92fc1125f8a4a7617e8894b49c1432ec5246b14d56c2ed5358c26a9894329a5242c64f535224574b917e4451b14332c282a189ca6a524ad953222a784f5412c64bc98a9612352443c9b8a71372445c8af937484989494f41514bd3d26a25e9894929a4455d053a860fe488a193d2944dd310a705f18d5f06b2a49d02dd792a2a69311b53b14911146c4f5210da2364894329693992618e1)
(k 10 25 0x2825ba9e0afb0a56c5c92ea294d46c14a27a4d43c8ad2fa618cb1930619969aa7e56d0f29a9d8931362ec97a42058cc930c508b50b551405fa765b943534a2a8218609ca765f8a12ee2ed410a2943504b1992be84f4ba94326626d415cd210325452b6a18a116a286286a69a132660cbd96b2a656ccb14358d5f2964ac56c31228a594b5a72519729182ec469215152d45c7092704e4534c92762d45da2e2ca969374844f50f25e52c709412464a53114b0988ea4f8970de10215b274a507b0de0ec18d3122e9193627c8d0a514303da7645c9b234c715b4d453831a26a463e8a928ca78a1a4e0a4a76468b109b04e48d4c4234a55751b15d49c2f291afa2b4b7011a5a93608d26cbf0b71f42fd27192ae89d2465f45692621c2ba5b84e97e5789c9be07527219d57d3115d17e2b45a88d4a426c26d4558c4c51748c27d2710e262a78152918ad0da28a192c692e1522a8c12bc3c88d16a14509e91846a8205b48c9712315d664b504496a25ca70c14dc9b0b508929ca09370a32fc64a629d97609889726cb722e4bc4c42fc4c4b196aaf85f9334fc10e5192e4dc0a0aa69f95b21d274ec2741f44e8ad284878e614545c2a49a8ad10e45c37a620648a96347b10212e4389aa62ad898a5e097574648c69422a45696e5789d8a90c914e5f90f0a908d0c911a52c548f69d86490e0e68bb1a2be1291ec5083d97e0f664a761bc4a4649391424389d89d96a5045485799214e878baae84e8c94bc2a4b70939923682dc5783496aae8318713240c92753b24e2dd8d11a059275411f44dcad294cb12929252c2964ec6a5450a749d550fe2a4c90bfa86b984a53f1312a50f11748c6044a4d0aaa28a1556545153f49c26ea28a294b49ca0ab643c0d6a2a464e8a18c96144cc5149388d50d650449992757508d0a549c9b141276548a289494514a19443149694a1864a4e14a1496e08d4ec6484e97e24ea084ea1e9ab1a0972542ca64a7e13b32425d3530a26c5e42924e4892ca64a864689a86319551450d812741128b86490f09d5053b5dc12a4dd452c6918a95f42349f82dcc905297e3e88913a17e9389da6a16b525435540a3224bf1e424e6496769452c31b220392964d4c90bf2257d05b93f26a5f9433225f4438de12709426c4f89d1fc24e4e8790b41e89d8772342349494652c97068d432aeaa9932fa0a4a7652d5b1275dc9897d3244c4a961c25264ae602dd3b65c1f5454a4998c2a620cb2ee9d84fd3358c4ed5317746d3518550d0f0ada721492fd651430b749c98992a08c094129225250d4516f16eca9b334a4c5235742dc4c452955246276a491a21ea1843a6e49cad30d11)))
(br 149
(k 9 23 0x11212329a514a32645c88d14621c4d8892ed1725e246a096329e49ca48325432c23249e94d1be9d96313b0734f457a1e53c29a5c90f5550b16f17929a5555927a918b785b8b928cc48af5145cc6798749d211231767089389b2422bcac83254d12e8b8a50a338428414623caf1428ba46214498cb4e421e9d852a8a2e49e8aaa9a948272a294148ca792712e9a84ecad0ab93d484b295329a51ca0887a5e518a924e24c5d89b1c24d494a622528d89a9290ea2a25b8b92428787925e6591b1262ec2da12f544cb0b29170914bd6d2bca49291b42e95d091274c90a899626a18332d0b4dc649421424d85a4af1264dc52c23cb910b22e48494a1e20c43d3732c0fa6594246ca50ad8c145c2dcb92fc60c33d351174e48da5a25e50c5f8b9055c9b9062d25f9362fa9f836863483484ab84b8d62425f95e19e2862e4bf26a2a45b8f29183d85ccaf2da53c9785f926a19351522dcc909722e137050a6ea499e05f26e3484dd515b4af14d09b304bf03583eaa25b8a903f50c5d97206bcb72bca4ab69ca464a49794609ea1e2b43e96e4b4a493701f50f28c6789a89696e5093710f31c5385c9262865d95e2ae50c9b42c2428585189199e4d85199209b25a5190f2dc2bcbf25217e5c92218e27a5b88593933a12d4e49baf22da1522e41ac69182918c926ea89460af42c93019ea8a46484a31424d92929453451c2849a85084187a52a1e26a4b82250f2fc2140f4a1325510c9195286a882995b5b40f53d4b42e4b397948443d2917919250d4932d3b06482e4c916e319731525d8a121e26a1352a46249483693d15a34ad215a4885693d2e50f0a509ead2a18b496e4bca595d15d4a427a5783d4d4c932c4a49b1511832dc4d9391395952d4c45ec122a4a5a4ecb990b10b4dc54c9aa62485271c28a8eb)
(br 133
(k 3 5 0x25ab99652ae28c48d39)
(br 117
(k 0 0 0x0)
(br 152
(br 136
(br 97
(k 9 22 0xa90c9594ba94506719eaa8468832c255535155046ad2a19332fc9389a8555a543ccc9332d217e22c87a8a21e5482a5694554b17b1465a49b07b33291821e21e4eb0631860d0f4ec1f49706333c141192a1a1e05d324a90a925c0f68791a0a22346496e658658ee1920652353505d1792ca6489750c5549d29c29cbda4e16e918224cf2524d89d94313b18319629cada6a33d1b2660cb50c6324614a4a49a889149272aa93619693829cc909494a3e96e08d50c93818c9d8ba4a45b169274124c9254bf57413ea187b02a48d2f256414a4696e6584a49d996a794343c55c8785901a4a920ccb14eb48468ca08d14e9492310e3795a11a3424a48a9525649c9274dc143196295352a5b52e24cd370952fc6091a272604b481d34250cc92f24482d0548c92244d28a1822820c66488792f4dc8d2a655491aca10f0419332ba879992a49c92308b2fc8d18414a4b8c92f236825c5a4448b73244d8da2fd1501448308932c1c9410920cb11a21c2ca4689a4189a94b2669b89519529ca908a9122da1e26c5ec679710d621c4d8de0ce4e421416445442a864489ca4e288151270592341c9391844e4b4892504bf08d029d371962888d24610a5f9121529c94125c4d450dad0115c422c9790f12f52c91853a762e226a9d97e19897853aea49c9990f13452c4685127222e5c54324e2a4cb1372722a48b9b924e4a84ec8793550c9383f91a208918a70632fc673249d051165234234aa8ca1063795ab68658658bd80854ec8319251c8daf687a6e5492310f12a2a615e43d3b1535942bc47324324b715a09b82e9928a8a760c4a93313b224a9087af21125a4bc992192548ad5c41068799ea183283069ba86324952fc10a3f852a1e27c1acbf192276112528ad2ca27664a8626e15aa184fada548b69796844e44eca90d250cb723417e5ec1b56d224ac8ac8d20952248d1152b45493628a564448a949d2d)
(k 10 24 0x96a764a42dc2f227467906b6a861dc478a90bf31c57c56c9d82546363cb384a9452ca8b9292fc3b88b91e1570f4134a109d504ce82682256d294548954b4204ad33c33aa4818cbf2e6b698e4d85285699e4ec4e49d98e2a5371be2be50c8b92918e33c20c5a8b108107325a3799e4d81063695d50cb72bc1231148794f2525b845d5b0de9194f2dc28c272428b492e5b8894b428d370971fc1421c89c8b24e8a904dca133cc112d2d42dc968a916a4f9361370cf0952dd2d14b2d44dd2326cc705b94a53845c2787514e4d82d44a8a104ab1e4695b13b13b0b6c7842af22e89d1552822840febd875274cf26d5d0390c249c1bc528ca97b12a25ccf0ee27c9d05193a524679271ac28c7b09d20c2769b8469063e82349b1a413a518e6b685196922a11726c8919249d2d2fc04aa524685d09733c3681bcbf12312e2d45196229c5493a2b424631812e2a962254528c716e678a94b49b22c6fa361164ec0cf2ee37c3b0af97e63816cbf27c3b9362fe55c5f05093637c7305f9363e8b685e42142d11a12a9689d2fc2747526d6706797e37d2715f2fe5049689553c29426cbf15a3246f94e8d9262b609548c56a8653c538a0a6e1444dd550bf286968108538aa6485f8b69554dc6f02784dc5f13733d5509d50c5b454a820ea4a44e8ad2342da9b95d1415146f1bb019eae906adaf263c378a94b5230a312650c5742900a9692749b96d48c2766091a12a292b6a8222e4ed2d2fc4ec2dd3906d25a3491b037a4645c4dd2928c46c2244dc6948c0d29d92928d6925c13a4b49d8a948c2a4831231d4948a726e13a8b8318b713e45c5394146cb526c2865f82fe5f97316e9185fa9649c5394f04fa465145f82d98e4fc8ba8624622e1bc4989f2fd1b26c648e65d89b8b514e4bc6490e26622a29699aba4dc9689b95a12d2ec0d24982c84e9423a86f25a2822e87b11a03d33c4e893254bf12d2dc5484edad2aa4b49489312d20c2049b91a5683a8278468d24dd3b15251c8b96a4d811a13ab6846a5a174bf1522b49b08b8ad2847d21e3247308d09309d22e3195d1021a43d1120a45094126c45cc70aa2344b97e26a324a1927136061224348a093b236324878c628229d270890d267855136ae96a04997eae8a119217e469376b42344e9520b507323417a520944394122a5b8648da033c89274454a32fc3488b16e25c22e31c890cf5645a4b743ca08a90318fa29c268893256d02698e026912bc96a2dc4e499aca08a5484486d4552d09d8b285b88d25c3da1e284234c72aa3488788d4a49c845a5a5694a03e83095a324b760c10618c5b48f29e5ba5e34e4e86795226a33d371362a69384d85055d1fc9395305095a1b4b714145d3309a9272662b2978fa45c5486d067a9645c9d09722e2d4ad15d54d5b0ac8a94cc8a9274b457ca30cf10f0cf2845a95a19e319530319928b81f4a09690de2b4cf0a913a5650f17945c5f84e99222e36ada19229643cbc99e4cc939535743245a845cad1928786d2525b8649154b5430a910f067a1e508b5192ae9550c628622a43d6d4dc1fd2f1552828b88701d2da45452c6bc5aa1e5696e2524dc43c9d10f12e2fc648ae8ba8a9171029a8ac8c94b53b2bccb))
(k 10 24 0x2dc27a51a860ad1925397f26e1a55f4f56933a27415f50d3d306648cf32c5fd234d450c9e97287953015a65a1e3259d4bc9994d12626c5d8a693b246284a18b282aa36a9a1864ec8da5a1f4bf02ecbf332a686548c878295652d49c9722362de4ec2e523534a18a1b3aca85fb5216513b2ca348b115a5c88d342bc93514517ec4832c48c26ccb05095a4891b2ae9e8bc91a236aa84ec7317654c91aca6546913a04da3648c538cb6552d028a7a9cad215e2ec14ea68a1aae618a112329a9d85349d05d59d2753532c174272a191b1063195326648c5d887848a6a2dcc3123684938b986193928c7f0ababe48d4d4f432aa893d4b4c945d211c250494826a5d85d97e26e2e4c925e9d90f04e83b85d95e8b8648ca1f4192605174f430a64a82306ae94b24e22e1924d4a394156c5c95d2fca48325354dc32452caf43d4315a12e4bca099d27a13529c2887d0d614a63c5a4b720d0f09d1725241456d2725f855c5bad24e418e9ea5e1732bc978b2abe4a49aa8652c2caa1aba02dad214a57a7a2141659d2fc2e626aa194e4bc5ca1e0ba0854d4caada9b9922d25749a8b68fa3289a95a9d9862844bc2750f11224c9c84483a8cf1a46557129e1951351a4b898f4bd37312b492717e25e4dcca977060d3530c5b99552c2ba2752f24e4f5533242d2678724c90cf0a952d694bd4714710f14f5dc978bb92eb485b415eab94f3250f4d456965054a1e61c4d89d27a508b49770c94d4b297e2ee43d7345c28645ca913d22e134369925254118502a49d24e1925fa96ce8d6828a1e56893a82948579372920b725c1425785084196e16e4b8c343c43ccf4d426a87a964e443ca58934bd69050a5e4dd411290a14dcbf0a90a916e3169aad22e4a0a2e286624b68c4887a864bd3d15725e30aa1a8252c9b8a88bdae25055d09d2869481dd370af089152618b743c0f4691229a85d56d1b4c94eccb03529204e97e948fa6e41f56904d5375a45a4708c4a6a5fada2525b5bd16d142504651296b41f44d0288fa1945d12f1b40931c25f84ea96b4870942ce8274126214ad85f2745a4cb17e618b9674c905492f5041412dc10a4ed8950d173425cc93829ca90912dd710529962ec4ec1a4cb30d35296648e14f4142525352b51b01466585e4b2a9e32c2d25fab6618649765cd572be2ce1969c9a5342a997f0b49920a919626d4f0c950453d39654708db85ecc920cafae227a4e56d183186c7857cc929ed0a368b832aab96526e9da8e584a59434b515))
(k 0 0 0x0))))))))))
(br 113
(br 137
(br 145
(k 9 20 0x5c9a84d47d27a524c115a2442229293131e3e9550e20fa9285696a9a94709291a0a14d4ab15c4846f2bc0c994252cc12ac398284af22c37abe0ad2bc5085589e4f85795215a2ae28aad93b0a15ac548931fcb91353245742bcb515d2e488a4e1822442845dd6d0912b47f07f1423046917215a5b46095e48422c710ad5ec4945c8af2a4bd0296608b52424c42d95622c379170ac2f45b45ea4a1bc1bc5796b2d48b88b2f64785797227c3d93604591a4844c93e24a5a8ab0909565782048891e3782351710623c5689908d2d4928f65d82b49f04aada0ad10a5587d1824c55f0a95ec8f8fe1112625494b28a1dc908e215648498a6a1060e29a82ad572d65495e156378418418fe27cb593615226c1ec549454c49a83f982484b517515e4445256749c4d4939926181bca5a6215728a989151752761cc5ed931fc4a57f1372524f56b57c9c81564444f8fabc8790ca47c988ad11216b22c2294b13a1768f8399150c10298fa4893111246af2afa4a09a12a4c456879182224244a1234bd855993114908c96242340c2aba620f21483d0a2194dc8c90ad5a411a989116442ba988a4a2a508af9824847116b0da13b52cb528a2aa9089098629698a6a0fa1222e4b513130c39e4e47b34e8b85951764c0a145d3d17230d7f49cbf)
(br 100
(k 7 13 0x5e545224aa8b50fa3042251124211227a3885529a234302bca629a89d89f13145c22c4e93110e558b69820c64cd3d28413d29c4796d5d429c4cd3d14647c2a891284469520a7222b692a2e4156af8524ab0ab1dc5498623c30d330c32d41f422d9318654ca713145d27)
(br 95
(k 10 26 0xaf2d6524a6a6a23e1565245785a8f69aa7613527d4707f0e2224c308b156938888ab25654c2842b4b54c48a8948ab1254442d5314d423eb6af626a0911f53b28e4f851d5d24a53c8fa4e262262938710aa61a9645c304488b51251111429a82847f4c4ab09893a0fa47c454612ba3f986276a38508b51460aa8f93e1221311fcc31691424f8e205d4943d9310a52848891f45c1f416a4455d11b29c3d840a2e0a55755729a28a48a624544a84f894956a4812a55863102182222178f6224388fa2768f83e89113a0491f4711124fa4a468c68a7afe1223d95d098a224949494d45c07b5848b51c2623d97f30c8d91f49d5f13f1312224a49b9212344c450a6a51c2369a8518910a71cc8d8bb1ec8ba7624a2be24a4fca5931182225351f40feb692213157c5d94b27a4e44c5352945c9560934d4c3009a92abe4d4449212524693e03091aaf82d48d1160c29a94b2722ec890318e62d4528ae95e5083e8af8950ca9289a942608399b22e40f07d45c4583d8e61bc5093513b24c579212344d4630a50a128e4984693145d6d09c89aaba52c7d22e262529562e41269a9861582f48926a322093304228811b2bc8890bd16c1153127a4847d15f0931569a9212845c88e26a45c5a83092216a6184695e2e4010185251f44a81fd3511a5085d84c4b51fc890ab1861316048d2de484a593d2446c83a07f1b25a5351991615d49ca622ae4d4929395b41fc122305255e4225312ca4e46cb0222e2624d4448d92349c863444535210e44949882ca98b1e11a2ed2912522e47c8da22af86192918c22230440aba64c450ab2ba45c618b613b24c22cc30c11425589f4d42342b5355340614d48d046a2e10615e9a8b0abe9d92b4944954928a14a9e9295e42ac61a42e782349a8a3a8a4c49e929242308449761223025b4908c251c15624c8d5bc5d89e09493157c4991a51c9a86318145c908e608d60418d6f0a52ec5c80219323446c908c34d416a36450b02b6844976078c989a8d914248498888912c086c8635bc5d83a2422d655839a7645c61857d57142484610892ec2b1351b25d422e185811fc4a56907d4843906c86126a4c49488907f16c9e8fa26a5094d172484471290c653539704534234235311b25948f91b15d4a49eabe29a3194b27214a4444693118263c5094d4d42daae98d15f444a2af226a57c4d4988c322e57c7f29a0c31fc890c3156302469221566c83a1312524ed5f0634d42285b15d25215d302c78c24c43983e91a302a69391fc6345b455c615746c9455e40f017a2222e0c11f4508a523437abe07f24c8d9474d42d4c31112524d4988a12ac2b13126a2c6c099915d039a7e58d8115d55c7f0a1364b485087d4e4390c108924a2525c89316b45c7f13528457c1791a23b1211214231a444891829a91708d09126abc86655d1fc18d2957c57d650b1af224a1fc9b898aba2f488abe5345752927214d1fd35242308d969403c9291b21e88957c5c8c3574b6811a4493b2421129ab0247c5b5792524f44ec9b93d1314a49aaba13e30d6f1841164ec8d186a58bb5ed55)
(k 9 22 0xa703f9462a45384cd112bc29cbd15f2e4870af27c2629d91513b12924a5e93109894f4ec50ada0a1564478a55dca905ac8888f4956d2622ecbb91a252a98c084cb4224a8888915a29e304a29862ec98a6a2a69382f2a79965acab83f31618222a508379725786186526a9893f13127d5f13504ca6a3f8a995e2424d8a913e2e42445353112745432d5926a4455f0b5a6a564af92727244429d315b412132d931355accb855d315b4a989492122c938cda6652cc307d0a12da5649a94a14a1c91130427ca78b6b5e2bc4c55712913e4c55f0f64453b4dcab013e49c916052512558424c558c323e4ecafa622629a8c10c11311f4114a6837912618ae92513eb094915f24e5c8ee07d0309829a92713647d251574c457cb92bc2b2448185a15e49498114a3b89358c6183f849aba3e8a92243483e9222e40fe24c89152134578691361524895a67426ae4a9a302535654c42be2e5252622b44dac209f17426a5495a1f44944491a40811a0c251d351f45c91718615f4ec9a94718645c9b494c15542b4a583194b0f69a9420a12de9aa420914a4a48c193f11b08b1566591f57ca38af0ae8ee29cc096115e9d88f8612962a44d47727c11f2c240abe1125b4a555d31182053a6a4f94214d4c4aa8b91824ed450a2a4e185214dcb5))))
(br 136
(k 10 26 0x918b682f97e9b98d22e5755530a01f4a32b45088f922274bf15616d254584a14dc4cc539362a4284bd0cb5241fc4e89511a47c3c8a31520d92f43c91f2b447c974942b445c9b2ec2ac2acbd1254b45d90e11f25422e55a4a136918a49421425f9820cb0c22244dca7152aa8a18a145c999929d88b89682683fa5a22e37c53c56d171c41be8d94e2826d89699648896a725089186f8a5282509062462848104e8a12448d2dc2453713a4ec912ba614c882907a144aa84e8912349287d0ca16e48cbb857c9147c8b93712d4ecae9392842944e90213a144245172725697e043a5a52c5f9372461229d9420392444e95a0a115a4893512e6584685f94221c569125582dc2152d244a908b97e48c2052d0490a28925f887106388972825d84e8aa92d2442b44e40e4910ab22e4e81ca5a37cb7284448a9097123234a097612e2a53726c25a448a293a1f4248a914508b89d16313d4515252d6d1a12ca2252d24428a2849d25a1f48701891228454aba194122968bf176574e48e264a6213b25a0950fa55a5e928a284e892a76524952ce23c2f29d906276ac8ad48c254244ab09da460db1563e86b0da928418b26084395a1552b4bd4dc25411691855abe9297e2460ab4b4a38c116145428aaa9614bc1543597e36c4f860a469b8b72842961969d8ad2842f53713349424cbf2c68f85f84893929627413a6da5e29615d6e55b0a2a82b68c22fc969421425693b04954b13691a3e12d2dc2ca36d5f1369193b0ea4085588d26a9b85744dca591a5099d1022fc56899a5a6582accb15a54820c9d1522ac568bf2ed312bc21c5482048d26c1434b4ad12d0652a5312dc24425ca4a8647c791b626211a9294e12525c23e40976578ad94f29252c224a0856a5a989232ac9b808f4b4a595f26e67457a4a55856ace48ca191f2f426245c5fc514a7a362bc4c4a2a9650c4da8229e9696e36c08f4c45394f2dc969561455841e46fa929b94214e11a37d3711e47c3e89709b94b2ad253042bc28425a448184971be5094a0a746cad94b0a51be53ca589314e3882bcab4dc914c425c5795928a48456852a62b088ba8607911e22c268a797a1566f94229e4a88915a57453a920af23caf91f26250d252fc12e488a104893a988539522241ec5b97e16e29c9c8fa0a094b26ab68af8916753125a254ab17622e04d1fcbd956156488a91764cca51211334c4a4ac264a4e13b4c49289da3e1524b42a49188912a1f42bc5494329e13e3fa6e9d8a792545c4949193112a8f92e2862949b80ae9694950c9518c4b43e90e2f44ec8f95a13723e4c42747d25c4b47915a2f46f024493b3a5e4ad12324ea48c115e2a4089152aaa6e1529985494545c4d4acaf249d2504f95a2556708925a2a4329410fa9895615e25c2c2524ad13b0f2929412744ec8ba622ac4c45694a092a764b4ad1372acaa84ea62156528164512aa1f42752525a2ac9509d24a2b42b51524e8b92212724a3c81e5251c43e97a15509f14496a86292544bd15623e318244288ab5249886525a22d2709d4d427497224bf05d93a2da5589b94e050c391f40e4a296e0944489189a1755524e24e2dc9d1370fe1ad2d1524a848c6d1c40daa489d58407f5b44e5272745b89ca5a1943893310a13a52c1152d2f2594aa8652441c42744e4890ca198192ca6155d12d2a531324c3)
(br 138
(k 10 21 0x4b5532be4dc1524f5372be5581829b92b13a5098b29647c468ad4bc25a5ba4a06317a5354314925e246a1a7a0fa9f8548ab29c4bc43a5a286908a1a3612e29d2b12f12b34a5a4a1a464b5250a7053a8652c9b95f09eabe8b9421534b4a595f0da4dc3f92e10e25cbb15e12b1c457c7f26e5f857d5b27e22eb185094b27e4ac929372a4ab01965086d6d54106f22e96850a3623615332c8d92b0a69694b2424b84884f52d214c91290974955f12b292282978a0a4a59c9f9565ba9e5c82ac5e4b394f1424fca1921564b90ab29450d1715f4dc4dd6326c4f49f83a8bf50c47d4f11723e2363f935246a0815a0fe5ca3ea786b2469684b44fd8b48cab08d9792e42e48da3e64826d792a652c15f4f47d4d454a6e24a4f42f54327e53c524c90c92368faee25250c9a83e89497e12e9a89b4dc1728f844a926485f91f45c2421224daf22ae9a8a931655ac6618538264bb2942b452a5a25a4889b94214248cbd0539252f41fccb0a14fc32d2f2ac22ea89810c21f4a097e24a29414e4da6e5245f8a11232b20a70932fca11430f428479146528504a521d3d08d17a4898214e1466084d47d2841525599615748cbb0a12465f82ca5a05ea6e4b4a68a95e45092f29247d412bc29c3893522e6482940f23e92e9b8510a919425d4b04d8fa144568890ca0fe1e4bf1252a52308912362c305792ac4f48f8a885fa8647c7d504286448358ab2b52d1432a2649860fa2f2a086515d0bf48c5045f8c60c69b88525aa18a483184fa7aa1992182192192a187d14238ada0630db29d4357c518918c920c5589b8b493748c4285f8ab1b748d5f0a72ce9688b8a72ce1868f99214123e9e8bd2465081928f92e48c45cbf0b213d504af93724627ca11232145052d50c7f052a6e156505230c30da2b4970a194e9688b9424d848c1d4ab102294328a192ea08c112d27a0cb25c50a822688324a2b4a92e53b0c317e25c2be5fa76324a19912fa07f57c2046da6e2ac6486489ba7a50b1a1492862b69e9251fd2d1710969563f8c912418625e3991b31a3f89ea2e9189e85093d47c9288f50414ec691724a17264830d4d2864946da6e26e45ca108ba7a4ac9293711e5585c56d2a2362a489294b4f4534c32869692309ea3e08d47d2509d2844dc6dace50d4109b94330cb98990a199230ca724a1532ac979252762864ecc34b44951713722e4f52367c9108f4f4a49252dc6d8c314e25c22c8b85092511e558c32fc57c929171863493b13d0a78de30d4921469c30c6d8de2dc339260a092324cbf14e23c6d8c917c5944dc2dd2352448c5597a14f24a4897e2864985e8a127a4942858f302a08b69252ce5c45095f1254dc9ea5a23659ca1a763f857d4113b1fc292489251323d89b1768f850429a92ae29685388d4dc9189b92d08e2acc31411612e44a4a49225f85c99236845ca68a1a8236d7f1561bc54d4b26e24a45ca09671429f8b383ea7a27a509250beaf8558b71222763e89d95314a292b0a822be5851708f286928a18d7a8229250537143494c32fc12216e9e8b91362ed4114161c92a3e2daf626a36c9e85ca82282508ba856cb9544b29532b24bc9ba4623e92a429382f69b827cc348c9b11f1291029d82fc568b90c261a464bd5f11f25e2be4f8525414ec6d95909f1722b4508bb48d430618ab2b44b8a315e2144685e9121c45f8bb544d7)
(k 10 25 0xd71829b856a862f25cd3b17e17e4ed312d22765c82f53728e2345f9435542b26193b1729f8aaa822d46482e4524524ad1724c93117e2524e4a883f890b222baa8a8614567531131176b69866ba462420d7485372924ac948a54bc0815456b2964e4d7151514458df2824ed231234d4a79311214ac6492f4f42629093d25250cb09491214dc9792b2be52c64a662461aea19310a0a865c94f1234a4545372aa96813a9d84992e2641ec9f07d28c2f55f10e2bc9785f95a06f4bcbb05d93291848cbb09b0fe5685f93e61818d2b2961ac5d9726ba3e13d15a8fa4e23e21c488c31724c490a4a09296a9385b8b51522ed310a10b511a9885a9962a4608bb15a5285a94124a5c8a092e16a61829422cb936c2e4bb2922f44984ec8316a214498bd30c939451369189d97e4b464a360e22dc2c89b11a6044496118227aa1941096a7a9489c9411f424a2825a8a528647c23e92a464d8a085443594a1643f8bf4f4b092124a304954ec2862c65b82e29e87f5145a94f10a9688d23e5292128409f26d2d17a2fc9195a09b2ec2ed43129604b795d05f89732c3592306b1dc3e890a86146574bd4941566582568f87f0c65f92e0912fcbd0cb2d44285053d2844f45b9922d656c504504a94ac346ada7a2d64d81ad2b5452d53c4944948fa462422fd3d19212f17e28453a7a4ad2d0a71422ac9189296a4cca94ecb90919474a458c60494a864eca2aaa5b413b48c648ab555390bf14f23e6495f2da4cc9d890a4628a94a7a14f4f4449454b413613a4ba7630450c4a5550fe5f45148fa465a88d865a8651c9d97e24616a6596e1814eca28b713b1ad2d13b18255a4a6184b4ad8a8a669e896a5611e204364256a791ea0a4a097a7a9699225aaf8484a893b4f4948b908f56c96a469386446190249c32cb713a2344f48f9770ba1812846f244284a528e1912142e42e54509a56c4bd3d28425c5b8a1116172a183e922122b68a31521b45748d32c1866593d09a2754d1531465b49c8cb47cc90c90c914f0be3e9961968f8ad0912844d96a1122940649964b8a713e2145296e16e55c56cbf544b911f2b418416e3e8fe508508c92344d8ae864ada136136568b7544224630892a21841845b86492eb68630b72b47d014e6497651cb7897224569210a21849488112246846929534b50b703faa24f4ae94d09a648ad0911721dcb513617e469561a111f2b45b8c92d4428a127a54aaa16a25c55852aba0b196a2ca574b70a52fc9e8fa5085595207d5745ec999432da49d3d32436846d792ba468302af8b52ea4cca10c95743e83b8a155c20d1f2743254d14d23e928142ab9274f455d1f0a91366585089a0fab686d13d534b95040d2b689d89d1dc4ed5d15f13a59485099a769e89d8ab16a27a5b9971972744689f28410613438942276528c31762e4ad1911425b45dd57186186388ab9332445b49b1724951f48c28cb68cb016c91196568a885195509a15a4b96e1d4b91120b51bd470b730c2be44895aa264a9a68c08a1c4a90ad8be08a30c831561424888d214214b903889e96e28468d5f214b68b691ad88ad0a90a9324918285912dc54d7111a1fd1f05b92b5e4c89650b76242e47f2722caae0a8965534ad1652d4998519722944b8a12464d8658a398624651c9d97216a2e45e49193647c37912112123224a3af6da8ad96e2b615a44b4203796a4489112768475494594448ae8d99361922dcae8a912e28c618fe2fcab817c9b5049cabe16a2e64ba9e14f1fc172308be2464490a0b50349364b8429922f8a15bc1fc1fd7b2dad185a8a11922dc4286b27c282af8bf14d07f5954f24628a2caa7a564cc6f46d2d4c517))))
(br 107
(br 134
(k 8 21 0x939411824f4a489927248452423ea897b4fcad8adab24c42725385d8832645a8931312720a3445291325f45a986608608bb09554529312174bc97d2b24e44c98657d2115b26255a7627246c9492752c292292bc8992424e51b1262522224d9560bb46d530a31fc46d4b11f544af9620990ab49d2114f4c4b49590ab4e43888d2529582e830c9094d14d5653b1754c44ed3949ca591b1465c849c98972658a6847c991729093d2824e49889ca221369491b09913b3045cada6d85585a8bb9224b84e454d3b29c26cbb099139136378309292ecaf093272618b530424e31d3916aa8860863849a526843058529a56c9912b0cd4a46395b29a4b4a706f2d414e9c9725882765557929e5c8a7a9a33c29e9d9820958de6087d11629e4b9262762aa56cb930d211472722049e94d1694a5590909725342f290a72242678908b156c485695250b)
(br 152
(k 9 24 0xa4851c930a34bc51cab55c255392a228e9685da6e30404d57c9328e9d85586f1372b415a479721fc2344aca316d2e4955451d2f60e29688d136284850b15a45449c8e60932ed4509c9261ec4d8fe0c651c972fc1d4274569762852f0932f62ec1c49b12e60a462f693851c55c931827095f0ab2a6379430b915e28614724c3f972379111566589091f36c26e6599e3ad4f12728632c7082be3f92732c4ece113e2acb91d621e1721bd1f36d4112b1963ac4ecab13e14624c65a5e1464ada10ab4442845c88905099a889b6538285211c236c888a1825d211b62446093611c4fc7f11a38488ab20e21a4ac836c7148c9e9115a40ab48c136319272ecb104b89693647d231963789111d2849e88113a234ac8c11b614332d112241a4709212b41741fc8724e10e3a8538cb1bc4f8ab1b65c89e9434a4b5127016c7f2e4a58bb0f609f2e47115626d2306332c03f93e918afab218cb94ec4549191f12310a24c8faae5242ed2d19623e43c27c50cb948d3b0b913f2b456491a764891215a18249c9307f2448e9a113d5643688d13a94816749c4d95a28a4eca99435b49105692924428c89235110b912d0692b47f0c649c4d95123a2752104e91a10f2247f11f26c3884a49d29c5c9b625e09a9d8cb9552f65cc57cbb27613aa4a4615a9692727e709861c22ecdf)
(br 143
(k 8 19 0x498bea860de2b44844ec618d9a4e5ad432e4bb05448912aa48b948c5ad1b12913f27612a11d27ea0972b598611a9584a84fa528d8a189b48c4a551155484c108722a4a4cb0a309332ca116d2ba2465081bcc32b407d54c4f923186a88c15e40ad14244b12276a09211e42b459056aa2349990951430ad2daa896504695a8a98627656c8a89332c29e5753b13e4bd1b1622ed490554ad30c5dd1b19694a222546694313252ca6aa25542c93713f5046252128a15e27e48c990af2841cc5e8468a32ec8913f0af2456129ea48a8861a921bc4c9371a4146a48c11e41423c94122a1eca4921246bc82ba8a937182a193f2465c8a793f4a4db)
(br 155
(k 9 21 0x1964d88d09a1fc4b54304da36534af85094548495aaa42c1b61f55b1d648c990c11322c49691d1232564b48e9424a854ca1a4230ca69232225684ac79162348e10aa850a823c9232a23845fada050a826089d9c29e89e89f84c9369090b143554b68544b0922264ad09b0792be53d550cb0cb57d6111d4f54f2223048d94127a36c75a4e19646c9591d25a1d6afb4a23427a4caa2222222a0ada42ca1050a4655430c7d10a70ab2056ab2284b0a2257460955050ccf5648592f25648cb68b15142851529a47470848ce1159304658bd4f4384992242bc5e84a89d9270af42c224bd4f4c125a32c36d111152465685692b24658a5215f2842545f4bd2c2334a28bf50c2843509a1f4c2861961544484ad0eb49c50c9392b1d628636d1b0c348d550c142c7084c8136859322165395124e1452244a95730cc11c29ea72046c6f484b121629e22c9c9211868a8588af9869184fd4329654c8e93b25622a9c890a4642ca1090a2a2860c628ca194225426c679432251b17606f33c539622429f8db2a60a189b2be4b8a8ada15a8a9223265093917633458a46888276545292429191d23632c484a12164c8afa9a09b16a285230892ec26c44a9a708eb5243049493915523632c48d3913b4846da4e24eb689c86195918251c5da4243c6d86da3603e9765346315a918918909232524fc609863fa860c32be9084fa523880fea99154e40de5653929a4182ed3948c22a9c98614e30cc142c4e448d4914925a4ad6128223a6093f384b9)
(k 10 29 0x10f15d4e4bd88b296514a084eca09c25c89ca364fc9692f24e2b42ae2e42f212aab8b927e54ce11129c8a8a2218694a462849091b55411d25a4e41869392e5c94111d2845693f22a43d5b12a5548884ea42b086155b28a2aa7093b23a4449094125a4a49396121e42d67055d1d25a33c56ca1584bc8eb27e46c879152222be9088e92a2b4aa92953c384058a5a4bd1d28a564e12e49189195a246aa85552329e5051124eb68a080d2b48b115d124585512242745c9862d4224a384ca46112b788d674a88b50742fc53cb9134b6a5a2360b12a22252d48ca10b4a5e48d451232542d4919631231232fc61aa252c5892f1452e4a6a7612f46d4105fa8e9f8a398528a2e63529795f30a9196129e859c22be17217e588a127e17227e5185f9620c63e89d48c538919761729785ca162462749f986708919124b53913927e8a822450a46888aba520c348d2115aa481763345e8bf30a292aaa7214f1766da824842d25ea5233d1b0bb06f22406f2f49d1823f8b105eafe26c498cd162554a10a12fc30c5d8b125430c9f0e10e11f45e9722ba578cf48c2729196d2b4514a4a7e2365352d2c22aa938a2a1629242d2f21ea182368e92e089474a5852d1d4ed69097a36a68284e1504385390ad4b42ec4ba161c223aa990b25a51c7b19e3ac59c8d8a7a1654c978a13043856307f1c2a193f0af94d264a188d8fa17e25c9d95d12f6045b4b507313a17e4885f92e0f65aa9225a2fd391820995243c8811822741195b112194bb3852309c8fe5c8708569122f44c8690f24e417e7094212a60999172938384244709869191d25a49c8592f15a28515061a4694894a1e9e819e5045a8a48eb246a1832ca4936aaa4250929050ca113229c50c951124d84aa521c4b127a0a750c132a18a1254c105d95d48ca085d9414bca388b053d212725042a9266591b2e4153484a393b2ba3045d96b5844ec75a72242a08c385c9562426785c8c7a72a096b276aaa4e23414e27221e2444d84997253a7a53c5a9821c4569550aa8bc94f4e4b9091a52568b51825884f41b86f2e45882e49794e2d86d18e12632c45429e8a92216c8788a92e19643d7709929e474c12e52958427229e5e5612e4aa8ad13d2455909189c8a725e5c94715353c5a962252d0a9229229c11e11e2bc9921e4b92f29a28658c23c50d6129a276659652aa5249753c43c5e45e51529c5f0ad48c2f24b91d29a5a97211d15a4c8cf12e524aa8910fa22c2c54f254474c148424c1162f46592e14329d1514f24d210b948c44825cb533c22aa495a19e2249188b126aa8485613041825e4c39729e942858a09432162343e88915a5256d06743e8ab5244c93d12a274a6817e2e5495a5792245a85c885304508a38224bb15a5545c9452729f86f028c50aae2454909fa92a2885050a925352d13f4e4bf0b1272292ab88514297a4629aa083682e4978b597ea491221c60a3627e9382e4979590aaad24791253c25e5da4625e5a87b13d3050b3852b)))))
(br 101
(br 134
(br 136
(br 100
(k 9 20 0x2769394b2c6ad852a5251ca491d0b72c6a08674970fe1ed5f14161416a938529865dc45d5f2c610e899414fc26630d2934a5749696d28250cb29794c425c25d1d1860f63f8a093347c52c1223d85f5846d03f8c6578c69616144bc25d1d1632bd6922626e296938b0abe17524451c4cd4b2924dd29175282d4b422e64a58514b134da8b0af22c246d654c423a23ab0ad24ec8992765c530b5152142b08b68af0a909a3651d11d49c7b3521464757307b14e8986c88b15e28c1f4b51b4650e21f45d88b11e28c0b49110e2b652b1a1bc216b19175a4295131134c4294364499521bc27697ada262a185a956a58dc889a524ec8e9552820b542d2108d4e58512d262484554a093b61493b5231a25a5248e9412be2ac8b86d29621c4ecaf8f6ad82f8de25e52d6914b44c10e24e4889d94a50c34b1a31a3651d17b14949c8ea9623a3786c9651864e5134fd970c30c32a41524a87b0e24885390e2b625caf018c3f9862bcaf94e2ac7d16315f09307b21c48a7e93889ad24741523aa625a8908c6a5a1848e93134209a2b6c6a4e5e42441869fa4e27e859434a4a5584770254c31562885082ac508fa255312dc06f4c4a11ec1ec4c4a116e30c4c4a32340b75049122e16e6184891a0fa5792e24e2dabc98d0c35942ec518914a44fcab294bf)
(k 10 24 0x1654949091d17e44cb09412625941c4755a41d52d0c222607912e668af0792b5793524c43908d12452c3c89897e2c824c529692263c9316640234a52fc6127e2c8250ab0e42f2538bca6230c4dd2512e569510ea1242b42f256a4a34ab21510ca1d4388d22b21e46191d0e4249272d41444fc5f0899371261d4a5a7e27e9380e49515a989562344c44c42f86949cb50148558f21c83b96a1432d47514e4ba9211a24e5f84684b4ad0cd1274b47f0ab2553f15e3d9550938c293f1c43e8f65a85a9312aa2f83c89314e12a074bf0ee20c262164bf0824683b8e22d4a517708a19abc849c552aa544ad0e20c24a83e8298aa1c424c49cb52b45583a96e2d25f88d0a416e278711b60c84684a96b49c1c44a98633415eb1ad211a9887222e5a4528f24ba52488b984890b2b42dc4ec4dcaaa526191d1410510ca6196b075252929172444a42b49da6ea592e0a49865b44894122e2948e92e518529310dc1bc1bc9113613f1062bc910f633c530771362544194b09b244c307b25a29248a162364c5172ac4c44903282b93609b58cb087f1264dccf09f9371ed0b14a5587115a9983a8c309703d26c7102a23292e184c30710c31264cd971163d91d2623483a861a6289814e21630d490e23281690605a4d816a3a4b9310b71ec910c282fa7e9486053f54424c4d894a624b95a13711d5448b07125ccf0ba8832824c4c309749c8985f19e26812622c4789e4c4469411344894a5a95204c4bf26c9b9731222bc7531a2b49088b933594a885699a2a2595632aa2ca3c89b84755f2624dc7513159433426a5a8981d4ad83ca7e2b467b6a0e4249271361f4a087319a52c4d15b5a449c668a74fcae8538a596a1f44891d1d422c976345753107329422c46d4114eb295109397e066aa292a6e4fc528c696b24a544b513f17eae8d2ac80692fc1225f8f65047515a9892109228205b2fc9ba62b2866aa227e5544fd4117c2cab48f209b1d4504af1552821e4b533c2ba4d9552763342f97311d5041d53f14133c56ab626e24c479550b561c5183aaba2bc9282796e28622c9b95314624cbf14e504975240cf0cf2fc750a219eb987b0bf25db50ca1364fc52d1d19a49c8984dd2718485b420c25689394a18e22e9f95b0cf95e6789709689251aa29c82f8544668ca2d4489311ec2763d9172b40fe29ae605316e4884895a15a66a7e0a994926e9394122e20c9126216a8e8a315e4b83f96126667867823ccf2ac2bc98a2e2a25689b9160fe42c4996a2ca26936549420a20bba4e4baaa12ea58555274fc6786186196e2acb697e13f52d1d03da9624a33cb544cd9))
(br 108
(k 7 20 0x9c93749c9991b2561860fa1943b8a6aaa5c4c92d2544575374a44a415685a4e4d8aa8b5040a4aaa96a22c4889513227e534b71461925593d30c325691594dd2f0a315a2ac4d97e26e2b2af92f2f62fc5b96d0daa5849d3728624e9494b1294fc2f94712727e4dd2f2e452c2925c4b51564b85f0b710e3d94d2b60652442a4712720f65083ea526484299e8e8558cf1924a513)
(br 100
(br 133
(k 8 19 0xa725c3d88983d9152bc45cb92665083d8af1691464bac20a95849e93d25a4dca191d2364b84baf25ac4b43b8da4cc1134f4b52663d92225a26e9ea2a0974f49994223624e48848a2a28499ae6a485a4ab9612bc11a50897184518772941332942d8c315e1fc5184747125d6122e1dd753329e9630714b4105712aa27ab98532564b84b9590f664cb789bae244d692ae4cc0e29794a4885c4b492229515161049c974f4b083babe194b189eae6186b49572441731dc91454244a5605290a527649c2945a51d16e44c93ad625213f1bc610af25c9396a24e14eb089396327ed1853a76ad8898a745425c2ca2ca528724e43089ca5209716b29c4f30628c48a7e3b8252488991569f9870a712252a7a25e5bd15094abe4545330c2aa4b4b996964c2bd394cd21)
(br 139
(k 9 20 0x12e23a28230981122528a089730ca90bb14e2823696e14aa18bc820c56c5095e0c250cc32942365487525c294ab10e06b25c3a96e13f14ac687104d5e4308da27e2945cd6d28646a829d8bba4e0b7091286939711464b91304c89149c2446311a2e22e29392f1c4a509714aa0a5209c85f96e09929436af6a08adb62152bc9892e249d3b2da5a494a2a15e0a32bc8f12e16e2bc47ab629c30c084b71561782bca3256d485b85baae2a4619272beb989795f28251c5313d13d55d8514324e2ecdc98114d2fc4ac111a30942e6dc8720e649c4d0b75e45b4509272828a8b99522c8469271294547713d27e43c9793313d18654c9996e08f625b30b769444d5f2725b427e5053d2ae5749993950c5ec9996d2be44da102445f10225ca9312bc844d5f49d6104b85745f18c18d150aeb7246a8622ac28972ea5749e95f25e5c4a087350c43b9e22a6eca98bf22615725e2448d2725352b5b45745d9395842442bc1e848a5e10246c530d22f84793f25c44c5113d06b2bc584771765295215e18c082978691cc2bc530af20c2bc6b1760ea9996e3784ccaf27e23c898ab823c9faae54d6950c5844113f09e8de5841bd2d12d1549f95243d7b175286534bc8a72342824cca194d2a695846b0a22ab9ada0c325c5385588221c46abe2be4f5270a1095186458bb12225c4ec8a91a2acbf5dd31)
(k 10 22 0x1412dc484a0a860a92be50d4129a0995651515f4e45648aa4214b5648aada618244c30e24ac9094a0b708b5ec2ee22d3d25c2788a8da152c7830d7b1dc22d5b0b72865b54d25615b58495a7ea0856d6516a2e4b786196e2bca68bb2861724dd154841320e230c7714e1325788d504584ab055a82ac887294455394ec09125cc3a924cc52899a9a2e64cca1a424552708b077256a081bc1d55d4acb09275941a350d0f23649d3d10f16d176ae8a61b930a4592745422a3b821caf4ac2bd3d24e538b08505812ba9e8498a729450c9da7e15d52c7730c282959713425844ac4ad4123649d3d13d2562696a2860ee8a85b9772a657c93a7a2e6a58295435842ca2a4a54ac50ca08a722a0ee3992723c0ea4556d28649cbb61d3113f13b09d8952825ac9743c999865a430d4d22a13f4ec999151610975dc9f8b722a13f26e9d89da1e5dc1953330c245592a4244244539261222565790f2765b87f04896e4685854b2e61dc28e878bf2dcc31462564dd6317326ea988792b16e186b99372962fd334c57b05f26e43c29658d0f2de4bcc584697e5cc9ba620ba9220ee2fd3f25c4bd3f266b09c10e25c45109717cd4843ca4a7ec08b98a095d4bc999374c41312a4972665783089791a52a762c24c45e462d312ce9d93756413d1755dc7f4ecb494d14a12ea5972af817ea5a6212626617957c99a9a618ab11e5480ee4a95252848a2a8985ac2a45f86312a52a762dc16e48871163159585a31374844e59512f5042ee979212722fd3b1532ee8f98608f94a6194d1721fcac9152bc1412d2a5a5e2962dd954c408b4c4c32729981c49094a06a9891544d430548b530c48ac21c44bd4923e122a193712d2be1845a8715dcd0848b220979615accaa7e5754b25c17b2456b1810bf6547b33e6c4aea9a12d5745f05b0c312a22c5a8ab244a5057b228a84b8b52ba1ecb085a8619225296b5c454c23eaf8af94ab59a31a35cc9b91548414a4854d4cc12f68cc33626543f829a66122574bf17750c54d374c5274a425c3024a5310b0a42ad8a0a7e12aae89f92918425d3d4ec4a4484b0a9a1229fa662660f64a8550ca13123c5d94a0a22b86309144c2823b8910fe14a308972ac1c41bca509a2da57c6508317c4c52f12e5781c4a51221fc2949724c30a4f5410c0a52b08a52360489414a49da9646c9709156452d490770655049ea7e1029c80824aaf22042c8b48e229643c9984d16a94848b4a1690ee38b125b53130ca909494d18158450a964cc524b08a15dc57d5b12956427694a6e0b5ac25255b2b253495a422c29ca4e2a625215e5d82ec7d0aa49824cb9a821c92e12e4f53f09310c4fc16aa6a965a4ad91b30c1392e4174a950454c4994229c4d04ba72524949472ba244ab90f0bf4fc5a52b5e416a30c972a64bc8da62282282b995d14e24e5749496954c504c313146c5f01f471122205791b40cba52a68f62d6c6894a7e5e44a53107b135332dd1d)))
(br 92
(k 10 21 0xad94357c0e4b724e14a2a21560fe2fd3f5044fd0f2145a89f92e2be2b246d4116a43ca4ab62a25d8a495949d1d04ba3a12ea88b72866044bca195156489ad211b504979512765944bd0f5344bc9d8a51432d64cd3f13f44c0c62ad5914216a929330a544c93aaa03326d4d052ab64fc998be8583a88114154417e268a118644c9386111d4f4a525a25650cbc9514fc14a2a223ea697e8e95525a9d88d9372a26849e92e25a24a509331372ad0b4e4286ac8ab02850b4b4a6a72524a58388b75045fa2a052a1e1062aca1a2a9d8a12966d8a08141534308da50c9397e13b2fc978c322649ca50bf4544ec8988aa1649d2d06f09590a334938552165a46d06d55c8a885946558858bf2d24ba722d487a2e24221e5a887ad24bc49d2d0b1b42a08378a924e2864bc549270e21764d96a09324e59c49d212ad3f04f10e26c348be47c2d4a0893a5a4bc2f88b23c2a48584bc711765a85120c0ee4ec899331514aca943c20c2a4ab1165b850c6306926c26cab16e5f94a096a8661887926286288b5861a86388a89210fe4b4878b5aee9d851d3b0a6b59791632a43887924c2d426527286a58b70930712d42885f92d1fc2b230a76286b49862969291704987749c494a91ac911437144ec53428d3b4f40fe9d8b72a24749bae62c65f89b2a626e58d435044ec0d2499170932aca913616aa188e96e9584d9371694b426455855559156132c785d16e3f8428b524c4b450c5aaee309227144dd2b42c9710f26e0488a209158c89a6e61917644077106488bf30c5295d1592648ba5a2d243c711171e415c4dd694841569b90f2ee2fd414552913704896e4dc1a4998950f43889e89284587110e9996e2baa984f4b730c4cc5595727aa38a2b48bf8ae94d4cca1855a561869ba8212709154c3e9261d4c787110e144524b887f2661a4a19531b34ac43d5751c1bc4ac972ac574a1825c5f8d2a694a5a85486691b2a60e60934acb718657c56a961fcab24e186a18a184f543156288aea360fa3b88d85c5432b62acaf9774f5411691435752b12928292a1e24e2b48d9532b624e1528dae61fc52c9b90f09a1854310f0ea9584ac6f23649d3d2d52f137055a5e0b74bc5317e26c9992b50416a97a9607f2d42e64dc57af650c5cc9eabe978bf16e87a760b71830ee1869e8bf43c55d5114b5b44d81fcab1252668789b57c1564bd294dd690ab07726e5484f54b2364ec388c343c958559361565b8288a693d244bf1a55b5410529362be9e8498a513d2042989b12227a26c752a40a23aada2764ccab9531334f55107125e28e4da5612e2ecbf2d51d13305fa6626c459a332aaf84589752c1855d0970b743d2505655d4f45585ba9621e95a5e25e9b8a582a52f2ca9584ac54814cacb42b68a522a97ae627aa1897897a7a9d8bf136a094216e0b7164bb8478de8795111518c4f54313326c4ed4b36c9685b84093618426cbc84396e10e5c45f94a1c52d0b8a5a26cb508d89114d2a57b09b5b446d5f25a21c0511d4ab2dc2a49704db1e21cb509b0b525ca38b71c42fc455a525ea1a820813125c52d25e63c1d44b8a907526c26c5b8e22368a84d84db4aa1a8250861825ca5186a181d45f941214298ad2561bcb709596e14c1acbf2be2c8a6aee15e2560bc9991b1bc298958b71642948505290a3b8ad2a50f45d31)
(k 10 24 0x27ab48c32a23350f1a4a0898a9221e3c897932043c9e93227a8da3a45498913113282a48db2842568e85fa66494aa8db29a3487948410f08fa1e3195e0a5504a126498814143ca5a5e488ad13221e8d88d9422829282dd0f4ad5911552430c4bc2946dad64949b9332922fc5948aa82624a10a51b66244d8f25e52105e44b9324689b28621ec495516e8b8a48c9949504c092726e8ea762de2144b98113b2a2ac96309b49c8a91d42c14a558971864c4474b492f2aa9088ea6e4b485a7216e0fe87a520a30ad24e85922053075254338610825e4910acb22b48564651fc2693130c27651cc3256a08a88958c48510ca998998fe2625b951504c88a08a88ca08ea9a329635ec5352707f104282288651648592212a10a678678ca256288a5b2225c098a663fa82b98a30f4294505311221dc8d161256097ac28e95952c0bc505634c48990b5a42c259d330a492258d4b0fe16350452936af809726c910a2544c31514cc30d4116b2820d6998a6133276a08359221fc9919117b11aa58c29b8c8866891186a09132b21224cd4b554ab02953b1362dd411e427658c5789b0978b08d620a661264cc610fe0ee5195606163c3f95916e24c9120c1863790b24e4ec3d8a511d28e3f8e215f0a50fe85871184b48a309f91542c9b8a504992f1375cc972a62352713750c998bc84994a9d861ad2156899220c21861c42353716b5e430c6f1062ac24c7b2d229449d17116488cf60442cb08b0a7624e38aa20e2a0a5a2820b7145311332c22820d2a5a620fe9d834a3a0fe24456a7e29a4c4710ca3d80de296d98ee14d26c7f11e2ac7b44c0931942dc1dcc28aaa9a4991749cbc92212650d410499221a84da6206f244418e228c2692e33c16458c5184d2263b93d1060b71343185f1c41311347727a20c488591a44d94a0292c093f244972b25dc939226142454d226c884895525ab09690348ee17c3119423a32a824c40ee4fc4c47f164244350c23d80c23f92217c5b96925e4fcad0988c22aa5699e0c21a4a51310ea1944d0a30772ac2c21fc9d92e28c2448b1941944d15a2dc5107b07f1431bc4b52f2620cc9709617c4bc25d310f604a2f86b51c282a399e2947130cb5012e558e629d6322e2dc1cc51cafac647c9309e9562dc8b95e12658d7309709765ca3825d3124c4c4a52f24541c4a695a2e6bb8cd09fa9aac8565314dc4fcb3ac6618aa816e388932c628d3f0b75cc1043b94a09e67ac22ba564b095131298830c9314aa08bcaae0a531ebd9474dd3b0cd0911943169d86504112252ca6a3a33424cb4a62b08b48aea9a262b0830d3133c9d898aa256a6612e0954c4b0831a5e26645c9d95109926645c592aca502d52f0a545d312442656b0a52665b82d53132eac8bc9633352b0d08bbb12594ac91a5a41dc478ad2d44c43c8b504c865184ab08b1444a91f58416a294c311d1943c8e21374c5810c30289862ae9da622948a8ab2451343ca9)))))
(br 137
(br 136
(br 117
(k 0 0 0x0)
(br 152
(k 9 23 0x26c9692508930c8e96a1644a846892a9657423a9ba6645c5a92d2ac33c9489d2b45b4296b6aaa0ad594949796742666942895a524448950ad5a45a97e034b0ea493324a5e43e9592d59d0b222428828ada11724aaa8510fe22e939560e64693a13352c184074a92d51d0388521522899a1122b4b28a90ad2d52d24426e568910892342352d13a5e42d4692724081ed3328e5e4a98c712511d24a5955f0b9a66b693517329c4d4b6af22c24cc93aba5585bc4d54b1a48e86784da76ae88e9525a91704d8b489d936348a91125a91711a5b455aaa1262a46384d9592bc0749384d952594bc96a286112af89ca4e26c3886793b0cf4dca92b52d1790114754ec5646109116a448ad1ecd096505f2f24e88b88babe2b8a38de2a619a17c8e92d14a2724e8894ec2747509dabe11a44835086294631471c49307d2f21251449d07f29231ca707b4dc31d470c727e9984e93f49c5e5172ac2745bca587f23a2beae9394fc24e1daf628c4d49396a24a4fc5197b0c21bc1f4b518c8b99e5f9422861422452705f2fc5484ed691172f6939612c62d2a59792663423428b8c32862c2b2a8ab686191713749cb1861a960fa2be554508a95859d3522d5350a5abe2be286a99172aa52cbf16d5cc4cca903b952254bcac205f45ca9a4e96846ca5a6a2d4998c3474c9)
(k 10 23 0x31c5385f9222ec618509592724a4ad1b22a411e2fc5087d2ea274c6aaa648aa96a2da0912b5551522d58502697e254134ad2c24a46c8ae95205698e50842c548c70fe4dc4f1861f445c8f10b09126c548ad0fe3795626e22eaa82b88d09d50c45d8b0a12fe24c57d1714a255791cc18c1ec9b09113a558710fe0a145d4304524c4f14714b2ac2b17615a6c97e4483644884ecbf18621c5598b2ce6441f4509431bc234a49435e44948f143152b0a962662de508ad4dc2a46189289a47446a5a448449490f6aa96a16f04d47d4749985d11b50d4925a1c489089292aa8a491a2a405712d5b4a5292aa8a11524a9921864d46c88d16a192b092d023c9532453aaa2049280de4d9350fa23cab15e26a568cd11a4887b1b56919d28647c346ac87f266559391553641892d55515645c9981ed374849c94b23a1555e42942d44f0a3122aa91203099ab09522be5548e95d266ac9394b4a115f15a30ca79750da2d48d0448d92ac9685595231c5d8aa95a4a8af89995f22e5681943e9211e4a2824ea2912aa8448d226650c9395d5642be4cd592b44b4aa9175a4a1272364bf04488d14242d552f24d40bb2546caaa2252d04a93a5e59d032ac2c691d32428e508c495f23a5649caba2bebc8a9a9e15502a104a145c4b4a9186365911531552d4ae8244ad2fc6491d6143342ad4f055a3a49ca195f324a3821c630859564887f1462f44689391d2fcc326623e474b52ba14b2d4a915526e47cca945266574ad0c90b514b57493abe24e2ba5f8c92f2a3849cb526e85885a9e4cca15240914d45aa9604152cbf147276a48a19b222e24c2243d8538449265240ce1cd3b1eca1044a2e3797e1422248708907f14b2aa4492228c554b50ad1b4ab0bf2aa6cabe051844893244bf11a0f42cabe2be938d918650d2d0aa91f2244ed2d1631d46c89d2a5254fc04f52d4906189e2aa9695a1292b51707d026ca5a9ea4a6e2de0631e54b58424e3eaaa0fa5e89aaba2aa12230a5a2724b493a2e50814225413a4a49126d4b1461fcab4941e4b48e206112d49c910fa2942840ae4e9361548587f0379229b95628c619122ec1f4518af2046c84082549d0c31494dd1d2ac53cbd1392b4aa80a62b437a66509171860de92a5a15a1569b8f25482aa4e92247424c15e3583504f152a4922568152aa9229684d0a49221c4650af1563e979050cad09d2ac9692221c4b4af0ab07f4a47d1029283f9270ad24cb083c89226a448569520872252d0ad4dc17a28a4e912478a32842245688f364b507f0910c21fd892245e452aba34a938693526642be4cd272baac8aa94b5a42753907d14f27449c5a94323a4ed5d15f51c378911274cd4928406f0ea1a4a10ee488670e61fc5a8a309b04d8d249c9a83e88918ca127494a4a04f24e5742692d2842d4bd1945243e8b5176388275270911463f81bcab26c9501f49d1465084d8f213a9c8952042664881cc4b4928c212d1cd43142488fe0890c222e939224e4552b4554a581a49d2d45548906f2b4d92fccf)))
(k 10 29 0x1371315b44c49d25a1344c53d0bf2344c811a48a762ac17e46a62264a109313d4c4712728a87d3245689517214345c0c65a48118621ca592d21e235310f624c1369895633c4c4a1a76264ac8a1292928514a112728a53c27a50aa6528319864942a6057aa631a7a234c924a9885e5532864c4878c345463c2be15f17c634f42a88d12a648b90b49275549a82ad85192af833234a7a2445a88d13a2e5312942e4989691b4136988992a653d2d04ca5a2d25f8f60bf0bf2e55f0b094357c5541f44d450abe2ec4a94e1952717b5a42a88d3242e52d07905594224e4a98d1726492d2440a1286af89d324b49329fa2e2aa5a4214aa93d2624953526e43caf84f48788d24a9a92d264a499e09c92710a678679612944e5692848a833d9d4c419e4ea4a30661ab20b4abe09d4fc6781a4bf5a48aa6a509392b252422e469920a126cb913112a6245c85cb324e4ac94949d470529310be97e3249e9721365685c9654b427a5c9328b90f24aa68a184546783255f5a53d2b25340795e45a49d262508bd29a07d3253d176b085a9332b25693905e43927a4e4a122a4c898a4a9aa769082bc1f46185095f2d53f05f2642d4b90af61c57cab09f9936f43d8af10a145611925087103552433d3d12a126568b90711653246d342968d78568c30a12d42be4b53d324324954fca52e617d13aaa8afa7a5cc0c25293d2e4928cf15ac284f4a49594b45845085d9933021a448a7a6492505a8a3294b919eb484b4ab535211524dc2ac5c9390a484ead22e4c90539929689bac25749295928429d214550b05f817e5686d244cf10258408733d592d49fa6a6c82aa19ab49910ab12b15619133c534ab63c1ec8b2440d2568c35a50f02454733d710289122d209112a878895546f4c40678d28798523e9891a1563c848898848863ccf07a3491723ea690b2b407f2f4b4933262489121122b4c32d475a4a294a926e4b43880654946f0f212543c8d2922625592d2a42a471038a1e4b49b8892922ac990fa8a8bf24217351c5a4968858a28a8430351431442449b2be5f8ae96a0af8bd0fa9290b24e559370ab4b412230c2886115a2ad250c31fcbf0a92d4890612942fc710ad17a2d42d52d0c99675554d21e9097204a85c8c60955a50b26a234a529217c75a421c44484689d4549899217e2d4d94a4276bd850898a2e5c8bf1563641174c4a12922549288925214a0b507a4ec4988ba5a5f83890e2bd310a516a36864d3148448424d29091224ab0908ae5097216a6c82e53f030c512e4448b5252988991b23ac2c25092924a4c4cf1fd5f19214204994e2e68b8b518664847877295310c9194325592e222492843d251a5184408710b54f45c8a119225203a31e28917276b48618ab43c9685a8558a214a968af22e5c85c9420f61dc24c1862e94e1347113a1172bca132415e2d4224ab5a4cf4c55f0c93642842553124a224b8a7202565aa8e15e9d8449150ee619174c44c571117284b92920618b943d6913124a4f4ab0a69569694914b18f494b54a4284d90a100bab4a2e9e87b27630cc28ab0b21262683b92a12ada88bb424553132589094aa61425c8538af11e64833a495312d4538af07712a2bcc930c4f49899e05352d3249f88f2d22e53119e8b8d95eca905d429ca5b0e2ea57ca9af2152bf85a4c0a7a5a9174c4c90564a994b4c49994f324bf8cf284b592504546c942495690afb026785fa62a485a5495c44c56105f864a5a5094b24a9c8c093f29e69427ab48428b0a2abc8b517e4b4ac85aa6227e15361ca3a62649422ec9ca429a8488c0855d49454525212c222a0af29e8aa92584484bb2b2176948a95a4c90810524b94dc324c5a7a33cb09424a4284c5a429c85acc90cf584a68584c92929c814a324b922ab08cf4a42856d4b452450890a525a92542d1d))
(br 143
(br 139
(k 9 22 0x9c89f89da22112489335542729da6229a14d53c888adabea193b48430aafa524ac6c89e8294a6a425dc95aaa1435156d0891861b53b15f1334853132444422422418e88a7254c254c92565f93155444464a520c913d2f65f97256d552222a2c393b132a182b5431921365e9424c46da42cd80b755545484928484af13d514c915515527a649863349892b6444446496d04fc8897e192bb94d50cad92b2662223253b55466afa0a2972aa92b266264548488a94446c85c9925b42a53b0db2569896a4545843253115227a6c9294742fc2fd4d30a56c5149f892a76888a89293642a2ad94d0a54a4c90bf2724751552c2863884b85ca524c49b15b27e136484a50b94548e93128448498a6a2422e4a689ea2a474475310b923a489292dc27a5b9b22723644d85ea4246825c5a8aea62534b90f62949a89ca2a23450d292a424a272484970e25c89e94a16e26cad9852da0ea4a96127a8e9351390a5484a10f6199475310ad9724c5150b914a9497e0a11524e452a763346194516a14298a2214627a5351d12f284ae88ab0a5b44a85ba724d425d6128a5544cd310a10aa942529314444c5290a1a9e29aaaa4264a8212b2c22a5410b72663269088d1521521511c52b16e234c94c4b594b272262262504b91868a9252523652d)
(br 109
(k 6 9 0x12b2942e53117a2623d86184c95e2525b8a52dc5795112623cb943c5454b08930d0f10f2dc4ecbd10f44443d4b25e2b48d)
(br 136
(k 10 22 0x53c4c4b512717ea1933099922a594112a2aa52c2258905e952a08988cd0a7455492842842453112721c52d1d3249715218c6387f0e629c14216a48aa62fc3f15e26c29412e1f85f8a92458f1d626c638af20c61c5f84c58f52c63d0f4cc17e4cc4d8eb63c0f0418c62fc1925f85f906a985f90f4cd770514bf1452d464aee4dc878c71d6a18ce8b186494154d7714b21e988b1a4a0a94c5331450c6a82a996b24a2a699ab63ad5f137031ac644953244998449352a21a5791021e45196a05926620c3ca821a45688907511214b2249b0fe2f61a57914b1e49a898b325a84c48a8a55e4a08a70b21463ca6e508a094f136225890a496a2b44a95d29e1f492a522829c83e853caf4c42448913115e5385094624e2c298976254c921c12e548af2861523196714604189e438a30972bc2965a8578bd1ec630972b420d6728450cbf0a5262454a18a331c57057c972fc52852a622621d657d290f2294b51024e416a4a4ad22a2949889d2a40a92b53f14e18c63a1e1d64a8194a91d6294318671361c42a48794e14e294c7053922439120a526226cb515a1fc639872fa2923ac988a914a1312d4ad18e29d5507596a2945e89f95a8782a6af98b24a4cc8eaf2524bf0bf29e29d39284524538972722c24942fd4916a3f820c5da924e58711d19a5b4928a52622eca928a2554105d9121fc548950a52fc24248887284c924d3b11d1d629424444992192a08284cd194142aa8474b51d64dd490b54a44c429698aa609e50895324870ad8eb524549391254dcad13115d29e15ea09330ec5698f0c926650ca089e052d5d54d312d41528a8b514a318eb1bd2f04e4af23a5089519a29214247498a825b42a41e4b5252928578a5152aaa9e2aa23618ea59430a18a12a4bc8c72665b43ca76a7a1e26215eae96d0ca474cb823a9d91b09357cb182aaa64cd4f2aaa49922b60a14744750f13f3346a4a52a4153286a0a4e334aa90f1e4bc89d84896a948508972ce15307b5754b2662a4b391d4c449d3f3256101e555018d5b524a1a824e4a126c4ec27e54aaa59c24e54a9631cad05684cd491269892211d1f460d250762f49707512e4d8928c9454408244a188eaa64b93308618c15a488a9a3a24e3c9391ec2a6a48c9454a10792525297e5b82f4568a526215aaa96a2542488e94616a469330b0a6207a29438a7e25413b4ccb595129650d3f2b40e22aa98b126646a58317a46d8f43c21e4a8b50caa084489f95226230e4c454d2712e27e9ba922b6cc8569315e4b51372969485a8b715a3c8569312342624ba822f22964dc790aa95a234988cd4a42244a9292ee11a29641851112454455374ed4908913f2b48a97a13a5e45ea825f82f53f05113f2f4890b0a769489289518c4ec9f97117a4a4a943c9109f844a624dc3122889fa4a4b9520a52b4792724084e85b8a50a6368a281fc4696d22555082454c285393f2a659c54a6e27ea788ea82a484d04e8895545904dc52d55274952da4756116d2aa17e5855d1c452cb69412aa32825c5445b9274fc22577524578a51f4624a58448879552369a88d6744ecb0aba21e504aa94b5b45b4a795d49d31324c3)
(k 8 22 0x652563d89728425cb914a4f54115f52ca6a3a324aa8af8b91924aca1a1e0a4a3a294a29424f49495527229a5f92d15f32498a6a48413a13f52cb5474bb94d2aa2346493713f0c94c44c4448b904953129a548b74a460c5448ea529fa968782fd251255249c87d15a4b4989294d4a192130c0a1324c1a963ac95a2a05c85c96e0f6509b224c9893716b11555cb09928e92154c14254461a2a2245496d053992285492be55494890a624e415b1512c64ccae89a94a98ac24fc505151412a2a49921634c4a4a9a5d49c80c95753116354463ac2624b5a528e84c418f4c53f2d68789fae22ea4c5290a8992a4898ac21929ca3a5c9254ec1523244a4649868793b10e54c26e9d89b9862dc3e8ad2728aa360a126246c958b5504097454b94dc968a894b17257c4c5412724b4aa961292484c90974a52f))))
(br 149
(k 10 28 0x14297a82026535294534af13b262a083e99a2b22652f36c5288f244c48891d62545689a9331d6334bda6259caa88d4a4244b9286878a0a7226c54853c668a78b1a825b8a7aa25143349911a3ac678a10b736ca1a1e1d6334678a14d4a39392769292d24e4742bc1229d8295832a2a2a82266668891522d493828d25474988369431434c45a89492e15615e16e94a828e9721454a4136b6927097495412fc15294aaa1465cc52d3308916e2bcae9350914a5310b73344c4b90b94945494343c5a42f2b9a6216ea98528ab4cd2d45c141494141284ab17e055a4a2fca10fa67aee0914958305095653d6b0a594216e5ca8e16a97a3a5549b9b2029aa08891c40388562f697897aa618d513125756901585f172a88950a95ec0ac894b5311291761b45cd312665b8a68a912e038ac2b495d1694cd311312ae9694b5b428c585414d51716d2c293a3a50caa85ba9213117e8e9792de49ca78b9286554a4a3643cc902bd592d2324284264db4eca681c4b7a5e5c9410326b18932e4b713294a1e3ac4d92723a908584891910d0a5a5442ae60c9da924f41954a551585693251d013252ac2324a10578ad82bccf27e4ecb5192b79422ed450af2aa4f492a1e21e2f464a9e16a16a9d92526658ca793629a15ea28286a2a7e654c98af1455352d15532456cac9252665356307d27a2f49994d0a2a9a64d2d5cc4fd3b1330bb4ed6914d53c2de4c8b513d0578c2929632760de5a92e53c1bc8543cb913f11e53c509a532616a32464cab94296a3a14d2d52748419a2e49d91d0830d4a18c916a9488105648f4a55125a284a904b84ba5a4fc529722a4a192913d325391373650b05c81443345c9225585c9121c45847d15a25d29053c2e56918e3795605b97255c639563e88b4c42a25591a03ea6249cb922e4d454942a582ac5c8558830a52e48f13b59c568b392e13b42c558fa9485c8ab48449ca48a92164d4a10a1252485394dca189285288f01569299ab086695a54a525442393b08b87126a288575292a41e8a711a988585291462442ba45cb90c69888911a4d47d0b094f4a45e53b2644ed4314f2524bc0556e450da52d25c88d56498a422b24ec5753119a4d48b9423ad0f09489115d4c4ab27656c9084c52943c9a97e05283894d14517132564a3972524a189da164d52d02a4a307715ea1844aa6122146438af087164a70895cc2848ea5a14e49c1d44894222855a9608b95e3192914c085224a50a9a2e578449223785791612f5a49485386d4b6ad2a18b69062528e8b692f54d1712952c2f6b4a9e1172522e96d30a30a4691d5742ae4755328e50d2d1c53110b4841312ac910a908d1225789488929c9e8e248414e5ad3505585787a538b591646c46c9d474a10af265491d614326428e2d2655434c4d0896a9e49cbea2e574a68a6a5e0a5aa25a47124e42d1d1314a427a2dd1d484b932515)
(br 146
(br 108
(k 8 22 0x5f85085b99e19e4fc652fa53cd091132227433ca12442444e97e5588705089b1021a45492952cb50bf1f4296a89728e8679110612ac5351749c22e0a116b1f491286678b99512c659d3f0914f4a6a4e16e2a21425e55f5cc678558b3abe2e65ba4e2beab94d0b7136ad833cab53c2ee5b94f19ea58ad8b9927284a7a3616e67cbb8a924e53d174754102e49711133cb49332864fca09352525a8889365344894b17e46d5511115f29a2be5c8bead285a6e2225043f8a587b2aa23a4448929a5a84c8aa8fa1644489506b2825e4b388896aa599e24e216aa826c7d10b27e4bd552d49707d1122644a89f9462e45b8971e42b22050b1614bc5a9292824fc275114dc2de54440b3a2525c89b8d602d49c52c9f94d2dc4a49b0d6b39552fcc3)
(br 136
(br 117
(k 0 0 0x0)
(br 84
(k 9 20 0x186459370bd15cb19511222742b42754f2bd0f13622a4dc2849d2926689889895d2925dd3f29eaf845ca7a1e4fd5513717a2740ee879374554113749c51c624d489b6944dccd24e9685444492930cb50490c314333d3713104958c0c31dc4b93f11e468bd091475370c3274ab18d4b409a2dc328cf30c18697a3a5a86184513a57c53caf45c2ee9894f09d1cc59c57ac64fc8e850caf0559262dc8b99a4b8488af12e4c413a9892a618b995d17a262284284790ee106b999a1a86689311750c454b09860ca8e8578ee3d82bc8e8e6564318b08ad30ccf11d2da2f447429d8b106619128786188eb1a1a405911e8e95f0ab2bd6326e489152f62752752c1869b84dd7b16b28eb3828a7e5589b89b9563349f8ca16a3c8559060ca2248d1312b44c453d3757c26247466a6e2625794216e30c1869895a26248830d314742dd5b16b25257827e56986474cf055a622f46242345aa6219ea18a71691acc32250f0c32da262578cd31a96a6613a2ce578998920921784eb7624425e5586793a156b3899a62c782456758c25e508a1831a50ac632a4e22e9883f92a2d5410938b1a96448af08a27494aaa112454aca5a2f615615e61a962966786194650c4d56318d2be9382853125a2faa0a2a9ba7624e11233c93a6e1332be5ec57a761363d8cd24e96855951051d8b2ceac9274b4a4a2a1362aa19a2be93a5a23c948a4a2a488a18931065248e8c31fc254a325c25c2bc3351553c165590af17c454579221ec2a24ba3a2b64484a83b09e25c3194330c50ccf43d0b)
(k 10 24 0x20c538af0a730c2b5290cd22a1372344d4630c319e4d8b996e16d5cc61a769a8af0f23344492928a64d1752c498a308d11512952d3758c20c454c342c12f6349894f043867524c3126292b1a9642d272ac2ce5e449c67ab24c432e9d898a5ea4956a083f8b715e03f9122dd3b14b49cab0559672249385942c4686188aa4e2bc9885693125c164cd0af52d594b40af15a2dc3cab649ca092e52543098813c44a961849f89899ac78a5a4e4b45ac3353f24ead95699850d3704ed371e49891d5e41e58909b8af1372354b28a9481f4ad5642624d91d13a1863f91252412650c8ea76112a582aaa3b4a0c32862888d2745cd5f13b4854949c57c26c33c4f186a593f07b252668610cd252988be95911a2eea4a4e9997e4889a88d17a04989d1612b28a8f212a349333345654505ea9628a9f8cf216948a0a3a13a4492215e1551f49a8490b72544d43f9121cd2b466a5248a620790792748a84ba16544216a785ba6258d290970ad50c18d4b5640e64a8632864c48b853a9615489244c343c00c64e93f52c9b91225caf92d49c5782d0ba2341ac4784d493a9644a3a12718650cbc91225c410c315e07f33c2bc974a43c88907908b225272b41fc2251d1862bc678bd9850ea484a8829657c278755157d13b19e57d8d282a48125490f22a2aa93316357ca0b129384992e12e4fc2744b986948fa02a8fa2748906a0e458429092266d485e882112569990ca5e4579291849103e82793a49c3488d25a2b4a492257494a625a81175a53f13b45417d4f0bf25c2669fa8a4d852c9988726e4d439887a1613313c678ad0971942dc7b131454af5a404ccb70fe4ea624744b90b5a41688d2444d452c514cf13b25c4854f27e455691914c44dd1d26c938d209326618d270790299564e8c496a2345e896875244a89360fe2fc2452704ba4e3c8bc9554c4309152a23e824c99a4e2444b5311312ac17c98af22769b90e21e21e2a2d686793127e43d4b32212e85b124dd1d11d2ba234b785a89b85f8f20f28ba764c49b09b4544b826aa592f4759104ab491215a4ec6789d93353c23c998ad4c493b320f20fe2b41692869d8fe18c9390b1e47b07b14443c26c4bc7f1432f413d0b5a4538af25c0f28588d24e5441e5434549899a22a24e4b8a392f26636c858c704f2accd0a183994b4cca284ea164d84cc9114b2664d8db49c28c8d03fa4e5689b94b13324e4dc9b15d4c46d8fa0b5136a58bf16b57c52d5b1334dc31825d0f42d1d2245782b68592f4b4449430244894cca18cf52c52c4da2a2864b4a593349c15a3d88592f4545e91d0bd224474cf43c27649cb4ace33490a6e2c8978a590b14b0c69396a08f22467a6611659d3702f0a619e328ab1122b453c59d5b65c25ccd43c47433c33d27262998af12714b4cd3b2fc695642bc51c58c18d2446695d4fd4b09d50452d1514150d3b14122a2e62d44997b52c52cb194716e454a8a86bb89f817eb9b1a59c555474ec9895b57c24d0b49c24e6796b4cc5cc16ea590628c2b5432164cd2f524a1)))
(k 10 23 0x2ac26497504449330cd43c2dcc336c1128ba620d21592be8799a2642dcc3286186a08eb24e978a084ca1e4dc939332762048da6a52421e6da2a244858272a085797e4b49b93314146c49c9694f2d219e9da1614345d3f26229e0e61a53143c4c49d93924e56449d412928a9420a7a1e5092d1412169d92726e244991863ad2104498626c759152162452923a1730890570a0a764b8a1aa263d3722e8a88aa362625a8eb020c55a9632a3a0a35cc9526612213363c63c66aa29ba160913344495126218307310648a620d2554cd2b4262288cd2b2131145812f2112b08448b219433456922618a7a820514c4498cd0ab16e58caf0aaa621cd6128208b30c669410ba4884b96b53c950910b23162d244ac24c4a08419411262dc9547414753c67a620c32e69889f8cd25ec795a0f6328309730ab4c56104598629c5189315623c4c4cf2253314f05688b4c4b728e2628b84cc9107a22c12a98967144c30c32b251c5f0c333c4f4a3a3a262a0a3612e13353408c912e25a44b99a0cf15763c914744788a98612215a5795511ea8a163ad0f4a4509522822762a41d4b714d093a429d8836845ed3b0b74a49395128e98ae627620ca395164c25c9d84a49b2a29894629ab589688da82131504b99064f45195156c4c45b92909da623a9862726d898830c9729a12e56d410ea09125d2914d4c4bf09727e2fc3696aa18948910da56c61848a7ea5a2e4dc54417c978db4c44a49714b11e1474a42524bc7322e12661a964b95b08f4cc266988be548af8da22ea18a1a420106c5a9630c2c25454b0d6b9a52504ad92e50c998a5822d1d2fc58d2f14f45c53cdb14f4cca1896896845a522524cca18ae244512b5312dd0f05446112a4dc9d94b22e29612a05723d4b2368795214d45d434a426625e2d4aa9520dea18558aa36d0f0c649c4d93b09b45c43c9d8b52fd3125a52419a4d92d15249c9992923a1fc9ba724480308de5450f0ad2d5292244094925a2a243d210a8a42ad8a10908b087a16aa8a1e2845452d26e12102ba426acb988953d0f28a4ec5e52d26eb484f50f26ec78a892d524938c7a7205150f10c43d6107f26d212aa1365a85aa924dd5b25d0b13132e5452f26251ca69672828786322e26c9c85b89094d4bd4324e14b45cbf052d694c49c92756c13145d4146c2acdb098a8236c5b52f4ec4ec5ac6f09db4aa397d24e9b850d4d29e51ca896d2c24f4585372725250b1432622629791b07d27a9d90b28446ca48509314ed2d454b9)))
(k 8 15 0x5544d9350a7a664ecab2942e4318da1ec2849709d942286668c328a97a8228626d3105f13315d505310bd1ec26c891172824ba222628a84cd174a40fe29e1223f9561c42f82094a50c8a85092e07f2ac8d5051b24219a2bc4c444951284518bd1860a154414a9d932224668c30f22f471066956112508bd0a511230cad1320650ad24469029a625083489225e4c95e468668af4a42bc9989d98629e30d312fe276b19670a0a6213a5793308930d4b4d4224a89310894bc4c56d13b1b44fd152e41e453d2927608b25c2523994ab98530ad0ad3341aca520c294575310b24a4334794cc58c09120c5115e22c47a62116528508a527e999720f614a274999222aa3c8529725fcc32dd0f))))))
(br 95
(br 134
(br 136
(k 10 23 0x49c4a48b87b16e4dca50be26e1223d92e09116e5285f0691273249716c0725ba629d8b59170164a52445ba763589d90233c0358fe488a8a5a9d88d2242dcd930c242324968bb8591650914a4c92941ed310ac9229f82aaa8a763244ed2d2245ec8bad22b2408cf30c1220b21a4a519e224c31ad430235292449b98656416ccd2be64c45d6950c8e93104a44a922122529170288c94c45b1122046c98699852464814c3d9222d53f1b2619371334c53b182a5817c50ca598253c9ba7622412e948d9112618af8ea1272dc6193129e47c57d4318c225171422946793614f0b72869d82dd2911a488811b233cc305b8c13649b28c25c2962244d85f0ad0be2d43248950d3109384899245c31a623d88112e364c319e4584684ed27065ca5614a4893a969b9172d20ca186b488d0c34fc4b4a52be505332443c86199233c508b1091304ab0af18204fa3e6092d09893e9b9361061f45799215e23e252ab9213048d1172422d5272ec2244e4a10509362dc1566488111d25cc31b2b489c9794ec6684dd1d49c0c916d192b488d2821649119a2b49cb022045084883a861912558489461862f8449361844082249b1565086e0c22be50c4691226e5084b94626ca504b89126ca99812c445cbb4c423a5187b0bb14419a9c8a524e23aae95524223a2dc9093950410626c892ca1845b8b14c4ab0bb136334a3933131504a595524e8b85b5791494c45058507d22e2d4588f21845e4c909b22e50c939122ce30a4db1a22e5d850498b0a474489463653b3042945cc1429b8a35b48b845ca15ec182b694a2f64a85eca153c9b0a1060936b696e26e04d26c5ec3f8a54dca11264845da861429389d89da8616d26c7324e2668e8ab2c46c8c333d1b03f85a47f11a5649c965284648b11ec5d8c3009488a589260ea2aca122e3f85107f18c1a4a357c64899856937244bc83d8c33244091a988348638b523422c7f12a30c6c8b10ac93f2523f9772d227c51893244890bb1261129d9651561564884e4ab284948224489562f22521e4ab234408469921be1fca357c1866495f1021fc6316252855890926364cf05b47d07d2a628cbb893125272b59475e4d08d92349491719e08d24a498929565a44a5490891269884988e0df2664fc949261ec588a719e27c184ab0b691a318e61310895248d15447ca309311b0f618c67a761120c62622c8fa184928b12ac26655a2e3fabe60853c8d93126614a3049992d2d24fc3f94716c67845847c4c47f16d3b23632422c8d09d8c62349fa5ad28678a4a7622d2105b236a59264dc5dc25a52c914c4b486327e204679860b630467857c6331646c2847f1923d8aa92d12d2524e464a6233d3b08b91a1fc4b0d91224594614a304bb50c1be0f65591224a3a83c99a2342552907b1be11709c3f8ae9692ac348df2242d20d23a83f912af97b26e37d3f131242b2942024c3d1d4690f2224489292d44c40ba1949115e3989f8be2629c81d4b51161e8449765880f414c8b9652143792515d5bca104d334398bb12a6785881fca1224225711564a4538952942661f4ab09b93f5249c85387d3465ec5aa969d853d3333c2ac1f4cf14e19ea197b1be2d48909caaa8b8988cf22e2ac555474a4242bc8b4839aaa2052526645c19e2ac7d0318ca538b514b45c8909283dababc91d1691695e5313422aa4858d0e45745aaba5c42257522e6354b30a53c9b898a92554b9947098a9653ca194716a4dd33242948b794b26222e1ec539575745a832ada58abe608618ab3649b0b112612a4f8bb1561925d4a495f04895637d8b2f62b25da7e27e2ad930a48d94fc6498626e4cc575531be2be648bb0c19224b4c319b0c952c3fa8e2be8ba622522da57451d551554dcab15f5dc57c3b096296a981fcab1368d858889252296498f62be5551717660826c2dabe554114c109b2d69b8609262d46185a976364cf49d13)
(br 139
(k 9 21 0x1471fc4c428e4b5291314e5131295049b0bb11315698a4e1364e51b16e0a09564d8b712b4ecaf9270fe1bea1850d134cc26c55822d4d2d22c4b725a49d1b029a7644cb482c49b5b42564ed7d2d62c4a3a862ac939760a32828f88a812e428691fd9f155294a38a0a6652c1fd2d4ecc30772ca1864892d0a25a45096e2c455c55d2d1975049b46c1dc6316554430d2709b0a55346196350c14a26c53cb996e1dd1b2a249ca39560a98914b4ab21e28d2b02bc9b504bb052aae50c4b57b24e89a621362c4244989152aca09511132945b8594c316ea182622949b2ac4c4b723e9584c52b13126cbb4a4b905c94221416e5185b8a528493a721dc4ec554d098d2d24f4bc9730af57c9b44c1334e4989361364c51320c17d50d5510657d610a0936959510a1262136136a084d92b2dc939722242dc468830a126c9392b15e55d3913144cab04c489aae14e5b9472ac1368995e28c2ba4da3e50d2914f11a4e49d84194f1414ec26ca308d54d5124e272051a72be94729a9d866a52a18a392744c4e51b094a869897660893846d5f2841cc5595722a5187715e2369d85b86e53b1642bd7725a6185a4ab4ac0c6ab92d2ec4b45089d91d2624b41b49da6629e50d1b30c23650d3b23e1dc5788d8df4cc830afa362dcab05b9562352b08aa762762bc8d2ed4103f899a4e559572861dc8f8af27611a4ec458c116252ca1a261432762ad2b25a44c4c4a08c12348d9272ec46c0b6408458c24c53b0d22bcc34e42264693304c5434ac998c611f50cc30fe2ac4cd5f24e2dc49d2d4a4c9)
(k 10 23 0x1b24cc24c558528ab17931a8d8908a144cb91310de284810ab2242e44c4c324429ab98ab31654c2ac61a366484c4ab19222c9c89719e5885c9490ab4f43244087b226448b114116a47c5193d24ca89822a21929f93b12e6cabe0b147ca3853cab0b133c0b15049b9829d89da628d833c5c89a27698a5605a96298a262826189889d92b505511b20c10b913959cab0b133c3a8d946c4cc51a7e47c32610298898a722e42e5851b28da7627ec489f2921565c8752f216a5888b4c4e08a4b221b34c46093d5c452d610ab19e0b54c4b1564b5a261312a25c8989221692e5390ca61abe08b14f5045385049f9261ec9b8cf5bc29c8516910a998970b11822853908530d5f1764ad2126c0de1923387d1614ec8d8a4b1a2d55f15f2a29986493748454cbb1734ac2454b49c4ec648608988c12e429e30d4114f1862c54b14126d970ab14f505890b91921673058d16229e19e4e498ae64d8498b930d5f46c2153f08d992938534c947c0c1504b9173484ab91b0559266491f4ac52ca88929825c46053b0be0ca3043c8a116a13b5dda511b5a45a49da922726495957c2c448a9a33cd911b06197323e285972da648c11625450f2dc484a093113624cab92b09d82448a90a5b8488b724c3b88a95e9595f0fe49cab09b13723429e559430a511a5b89113b2865791233c6f86326e29c378b91632e6559369588f82ac539362a25ba561fccd02e4b753d330a096e266499491362569d95f2864dd310b71762d51d24e608093115214b723a2bd2b0c72343f95657c295431365183193b2a615d03e94a2bc13e318af29c9394f50d3b14b2acbb13b28c9995f3240594dc7b1162828f8208a50a646949504ba9390fa9d8ab13b52c4b49d8a72922ad33050c971848aae22762889387f07f1f56103f83d94e2ac51a4252c9992a27624c5249da86143164208a312e22c8d4c424e9d9432244fc5580ea4b96e27e694a194b49c950d62864188fa1e0fa9b819a5b9274ec57a661064689d893898a662548f93f156368430fe0ee288ca1561fc8924410a938931274b416b4fc910c94553b0aaa4e2aa4dd431274fca682d53b26e289695444fc4d85545aaee28d3b47c115244b743c2d62725aca1a3e9d8a9ac61434ecbf92529a4fd7b15652c2dd0f5042769b84dd4352cb490f4c4484a18499165246f89c94629c16c9f8df244244a8858d412ee4ec48a424c41e90a1124ed2d4ccb930c1bc5384d8504a5a8651c678ab24a2d52b0bba7626d1f2ec2d5270934ccaf87f16e5889d861a6215d24cc119e0a22428a81fc96a2a488a393122426cb58c62940ee29cae9331ec518632d633c2d41364192618526c998a351c678678935ad3b0538530932d41e45b10a4d8a327c2ba9d8468ab9364984f87751c1f49994a559820c32d63d8910c32d61dc4a8a7146458c13255f16b0ae33c2ac5653b14a454a38cf0c10c1194968af02b2d4a39361594544d8c926245abe2ecb10411820519923da422244543d9252443246192d2962587f0932f615c378459465c89885188b12657ca59923042428a93725a186bb9314ec630c92ec10a618a52622d62aa9d9824d829626ca395357c0fe4855f2729d88aa5a498a39765889099ea188a93105284894e618af98d2665584893e6482445c8da1868a8a54842d45ad5f15660854cab0f614b2665596b22c2e49f17629456455936588b586688b554a5a8e1361266099e93a262864fc49c8e93b27c22c16c9b17249caa96e0929229fad224a55816a2d92b05a8b69d8c92dc9b96309b50c4685ba4e0c255850d3b44cc111d16a4954d1510911924b94d08d184c30958fa30ccf36529)))
(br 137
(br 136
(br 146
(k 10 21 0x1264842765bc339210be4d8668f60f6578735a45249096922c48c611450f62349a98d5742689d0ae1bc498cf5a4909462761790c2668a31ec4585258d0730f626d790ea1364ea463c81ed690668fe09b1ec9313abc927027ad26649d0f649c63c3dab24d87315e0f645819e4d88d0f426946348678670a214328e4989d0af93a67af219e2681c8bd0e6134a35245e4611240cf5e4c6abe13414b4c49d06a26cbc82555f136678610cf56433d211a4484792ac50c19c398ae93a09e33c5b06552c9b1350558c64d47309b27e1cc4f0fe3c83982ac8b87315752c3393a4d8b50f60f627c8b11d15a5744692614e15f5756d28c24c4d4ab02793a5e4398751564dadeb4826c8b2b213a24a4e1350c713a1fc732ac348c24482963d85f5241d4509550950ea334568d25b49a8e65643343a8f21260cf24c5243f86926c5596d1431d41ed350a15643913c57c52c668d21e41a83f8a31449d08f93157c9687905f0692be6793a938bd8351842de9194919a0bb95f525230615ecb0a962be988335455a41849889899aab867a6a08d33452d354cd290bd13a2ac5689984dabe1365dca3a922be38a4e29257c3e8aa09d1472f4b988ea6222e93827d4312a679362b42a81a47b24e296ab89394550c9313c33c1147b1863f82f45593524c4e83d8fe309124881272251713b22e5d936136348af09d95713b2253105f4fc930458e61125d85783988e976142578922741165d96a4d8398fe918484bb16a1422f4458479765785d95a3d8639271762741d4af2ac136514909761fc5a99e0399362acbd12a19412a4d8c4a4e9689d07f2b4912c42bc5889f15610251851826a44832254b684d26c2a89a8b493666af21463f848b4a49c2bc5d8249562441f4a318e14b27e3e9474cc224b503f1f45784d14b1941d8c72ac19cb512a27c07b5e53b15648c1e94604945cbb0bc1562ec2f00c8d09b15f1f49aa3a0cd2524d8948a71f4136194732f650ca309f82448952c7d19a9a9271272ec4511703e8954a4156af97b102448b11491341f56d26c09b1022ad4b17d4fc5e4611f53508915f262b4875352664aca3a13624c7f0498a32929a829c40aba5b49b0feaa8b607d5f4bc95509a909820aa93b57ccf08f0c30e26787d2bea582c4cf50c11ca18af8fa2ac47844a969f84d91d304d9)
(br 152
(k 10 24 0x1350e63185a857a760923e8df1ec4e46f11b33c1640e4af8a995f4dc1cc9d2342ba3e88d05b0c7234458e64481160647322e29427461225351330aaa725255d05b45c9ba4e55813e474492ca51d4905b1d430846817ca1aba4ea720e60fa51927224124b5044abe6f92619e1cc31c5a48ba6a5589aa9613a31c5592613a2ac398c72a68d8308f606324c289170f628e19cab22c1f45196a1266f8d215e27414c06757496a7634a6607f6dc3a95513a28e99a920a318c8b15545c11645c8daba4dc28d4525a2661170fa4e89f18e22d5d0a35bd6922417c18c4f8fa56ca5837a8665cc4896a4e08d2748b26e2e245cb4a669c84747504f22e4496a37c9b09d88daa6559431462d249d170890a652c26a4495626c519175e429224e44b0e28c4984d56f25a52c66af2458b492324e2764684e9695542b55922e24e969860a4a4ec39172d426c47413c694a5a3a2745a9365148911a524514cd14949d331650c313a18637b0e26645846af21695b5170ad11230c8b8b7ad249d2d04e95a4b4bc9170ca1d44496a06793699935474691791126f922155096ada4d86509fa5aa1a721264744e8cf14a052ada1d53916a1948e9365088e8e227203d45c2da8ba722d45384fa3a4d8498ae96d4e48b06792a558af9be12645c4a9351be5d83883f8ae88b14e4da3a4cc4cc9d045aba1bcbb15633d495a416a0be4e93629c57c4d92626e4cd2756416a37c8b83a09b4b48e87f1be22e5d8ba091174ab1351be399120c71c45289d1220e624c458fe5696212a26ca19350b4aba4e8b512204d48b2762e927574574bb16916a1449d186388b484893a1555745d6745541c49b95a468674c3266254bc8b522e3e83e88d1174d4328ad334574894a41792255f2462c4266468428bda763e85e47d05d42db6211ae2af2448750a311a0c61dcb54a4a18fa0bab88b14ec6d422b260890691122544d8b61147d2855f0508fa2ac9d85d04d9290c21d47d63cd289ca2e49d2357417557c9393506502da7664c508fa49c4691211258abaaa85244cc5a47d0a323493a52ae84694228658b3a2f29b827e4d43f8fa254b68a72243aa3a37c11a2552914e1643a8651421849c99a60818c18c94b0e2869992628c5154705da5a2745e4932665553b2462ac11b54d8728e2ec4f9232f69382ac2ec9d1274d467ca35b4514559233342ed2d30a8b845d5509d2342965542253511a4e8c605d2252d0850895b47112709314e4686525a2ca38935334c308dad227430d3f474c9)
(k 10 22 0x2946914a4d92715657c2d2398c310a6483493a0a52c44e464af21231565888214a5744689d2256d08b8c3324710c314a57c9397d13a3c8b68fa33c23457422464ad2588790c21929ca8a14a48c58858a5a9085d89d2be24c5390228a2fa468df1791f49098225a0b41cd6913a1563e8be992488ae9b211617718624e6494a18624e64a460be67a5a1793246088b2343047d12319e4ea520de4fc3d88b2da2861563c95509b17c33c6524449c5111d067986334910a29188d0938cd1ec30c66a46474c9046aba15529d291454cc5757909a2c48e8df3041f4518245690fa49c47829c9155449d3f2ac2d452cb124c26c3e93e17a5740faa596a91855491a4e14556c91885276a18aaa6a5b48e96930c2ac56cc32d223e0fa9a827c99ab69383c91abe923050d335a56d1390c5a6a1c5692464fd1d324156378b116a554ae89f87730ccf09994e19e5a847c9b03189b09e4fd5f2f63e92757417b26c5e49b8c950c7d6345f53507d1341272ac9984f2f654c7d0a71792ad4f07d1356d0c595d1f4478b51368e8df304895241849389d057d454cc5752704d1be9693712756457d1f048a5a122ac9752babc9121794d45e4a5ad28e8af91d4840feaf8af9122b29383187d0630ea4f823c892ac45c57453286679361222940fc4d88f2247306693645cae88512d2d46f8f61561ec2ac268df0911ed5b0be4589a89f99e62ca291f24e48419e9685647422c4fccd19e286a595724e37d5f11d296ac92628a16d5a4a2a6a474ae833a5a518f20932669d94b09322c8b95b096b2e4fc155692acc90c48c95f49084848b0ac4b41cc9d0892d21a43c8670de3e8fe12d2ba3f83f8565280fc57d5d49c1fc67d5f2d26253518c22c4897503f2369b89d127484af91a28e2465e93b19e1125645ac8da4e25ac48df57c22413a93a42ba88d88b1be51cc906319eb483987d2ea9c9260fa08ba6a48d5d23624418cafa9e0c11f48d2ac6f8ae29e246ae89aad22c46089d2bc5b44e4ae8b51ec6083789ca2e1829a8e62424d4276a18c5a6a2bd391f448c9f95b37c37c9128c1e4458c492d26a44850d1726a5b5391172d418957c2f23e8ae5d45e41d2d2234890e22f247c918918cf5a49d0af4b44e43489aaf262424e3eafa1caba29e20445ab209fa6a4dc5bd215a45e92713b5e44855951c2bcdf0ab19e8d936aa849852caf8aa899a6ab495619c2bea58c927c4cd7727e07d04f27c116a3956b4851aee2d49fa76448324155690fe2349b93f2ac3797714413e2ad5b05395628a23a9fa7627649abe4dc224224ab04689b16a9d94611a498aea7eb48f609b63413557d532764980c63e912574ab052c931563e8ea1124f8558631471344f8cd5e4c109b1471bc49c26d1b1564cc49c6709b16c214488f60c6518fa09149c3896a678448ababa4842246782256b22c2f8c126c1d87b04e9361f45751d1272424dc8b2d416a1f55d0e651826c93aba5584e51d07d08b2348e8326b6a7656cbd936aeaf291a925080b230ab20694845942da4e43987b4ec69093164272b689c86933c184a52ac7f2842964593b4a413b129564d09892d2aa8b2c281c89389d83d956508fe0fe26891a52a482acae87d2522cac20cd0458f6244529423f8f21421a42beb291a40812226a619291844b45089b89e275272920f6398a31fc1fc528561421c91207312215b22c2f8a12ba4e52711a4482baafa9233d6514b143564908c230655cc68a4aca1849cb2213749d8508911628c16cac9492d269491050ad29bada2a84a53b08b184668aa96d0fa4fc50949048ad65752324c40889176388286b688f33c5593703e94f33d552b62aa9f9b22b64fc24c7f0ab33c1fd2307f17c24c679231a457c3fb0a07324d491270c21c82ac730f622c2faaa14229c8f8e225a2eca52c4ad)))
(br 142
(k 10 26 0xc30b091510a5092912916119a1c426e8a93f25a48d215e448ca1129304c4864c7d4f4b91b21b29289eada47c478fe04546c9564ec2e8458f624c6192911b0711b4449720a1252bc96228e4a4c157c2d5231fcb6894a3e23d4915f2461d41160af2ad690a691b24c54c54d692661629f9252ac28d172e42ac214b122415d2c5694a45a4289862362ac8b8621561cd8109322a326618b514237c910a30b945c5a88b18637d210a327a20c1d49322a2c494982af8fe98898a7202f2b093d1829088924a0c156c5253b1124a445855962988c31fc8f8589b2af85e44ec55cab13b48d31098956ac856d31524262294ab4a4b58d957c48d2b2965c8081284bcabe23c8f8890ab2b62d46d4a14c47f2723658902ac45abe3647f24a1b2a48c35b4388c606093e5dc5dd170a499a4949d9715e44f45a89d915304298968ce0e6518c62ac15e408c3915244751696445a8b49912f29e97214e494122276b493e2ac5297230cc884f96a18645a5233656d174c46c83d8931b227e55d314c45a923494a491730422581057a622d5612f2b486cb225f46746c88b2f23c8651f41725a87d29e45ca49252360558b52253122e454c12d62e2b089d28427c2c8a528e46c6786922c8b88b97647c46c9309d2843d86514e11645caf08b1471c45d8591120acb51172453115d4541122762d5294c447d492fa1643c9593046c962af93911e276131224929425f43c84996a684c684ec56449a5a1223284e53b15645caf0932d45a44586f22e37c5a8d213a0c64591716a50a625884cd310a14dd3d15f3656d00a34fc529722c91b3022662d6b785290a454a105c8b24a8bb57c073284454b91161f4214c31693042ecb50b945d5f0a148c9ca6223d2126c524c90508c5ad29d8b1b021763897917a29654cae846d7907130ca58b50d245caea765fc52caf1174848f8df4c448456c9b9152669eac203918108b5bd3d31246c8a94222a5e92d1923c814f4b4c0ac25096d27a15e224678faac83e8968508508508fa4c48946c126122b5a76112619451c4246c08c127a319922d46f96152429c45422e0cd5e455324b6ad252c9187f136509214e414252426cb52c245c6fa622620e6266559421c44c4bb32426210a26939585212c40288ab0ca45d69182588910fa3485089f831c4896251c6a53b52d3121e2f4890f29281125591719e17c4d94229247892a7247cd94d44ec5257924a1244086909693316236892a524f44aa9a25a10250a7204a87b5249ea9a2c24d4a15a449428425aa68f225acc935122b08951794f42d696813e968ca4949e8c32be51d4d14d5dcc8896afa2fa288a1276a4827ac8865276a6b0a13528e50850a5a0ca589851495e427c9515b292292488a312a9d89687d13b1944a99130a5e4b915d4cc54c9693b4a5692245744a43cac20fa9c89dad21724a54904fa4a9996d0bea4a4a4951710c6a3e1a4a38b592646c5d8a316955c998a482f4e58f0a4ad2a68ab15758d3d3040329122e52d157534af9472c65742e4508509629c93b27aa482921b4b917628c5a4a483cb4a26850ada9c93d26a225790a3050af2525572da22428d3d29a4d52548c2c436a2ea2496a1f4428b68652c42e4396649e97907d1729482e52d1460a4c88512244a5b11b127a1893919a254124126ab8195572c42c47f1461463aa72224a1029c931d48b89f1024f43898227a1425254704fa8e2acb125a16f2c45c88da924e43e8751c925a2c4891be4987248920428427c0a4b113d2848909d9622846916a28e5d436972bc8524ae93b5e4284285794e44ed2d27a91823c9992646d290894d5694c4e1)
(br 138
(k 8 23 0x57c58ab20fa27a44828c4984991b3344ea760aa55992142ae8648592c4a727253c244b889323e61a6a2da9282849c837818c4dd794eca58449564b42849313e2ad812e23045b53127a5355f19f53ca732453c989622625c4c315a9a95d24aa48b9017a5093753c790c14f42b22f4b2975272bc94915a9189e94e14e989254840e29888911e24a50c1162bc4eaba989620ae8772b246a4a3345384955d33a29d311f4619210cd0c1262674a692d524c908f18627c588ab18215d51cbc83e98646c7f16114f23d2712d29e27c366565794eca38ce8bd0914b4c324a29430ca58bb48c60a8609b2ca668bd96949461a625c82e5690f22944f8891224b41941c4588f24b47f07f0e44695a948e1)
(br 144
(k 10 22 0x2de5a9330369222be186458ab15518624d2721e5c8524c91552c47b0954f54d0c317630457c515432e49394a0b4a7649c879822740c649ca53245e8fa1162941fc5290f2e4468912b415a5899e1920af9312d23e8ce93a43c5a41944fc4d564528c94b41f4bd5843493928419ea393f14e2668d95628e4d84e8bd2044f852867a3649931284948349310cf2941a465122588c35544c4c103c8938ab09d95622c633247d07d19411c988cf2f21643c9220f214f2956f26213a4c4c90c91842949889b2145bdb730213e51d2719e37ca1064a7622c61a522f53d09f94209e8f6508f24c4678bc9821869ca4a0590912ad5914a2ec9c85293316a5a42ac1cd6927228c692842442a8f21c4585292b53509e88613d57d7303d852c48c484ac431549ca925540b949c9a926234559491492c4ad050a7a408154ab2922885555f2860b92c57926a49c6d024c938fa9e8488a52764ac17a93936508a31720de5d8b12d42f64c43f81b49b50cb911a27a2ca2f4a49724c52716b4d4c30a50b93245e8b107b126509be918968589570b126c46976244244a115f2ae534968b124ac98df0ab8bc942a3826ca3af22a86f9275cc10a5090230c1cc6f9222f24946a4b498128a2f53d6245682f579142588f215a28e50d3d05142046914a5087d12a5cc9b10662c49c234ad2ac2848b14d3045945697630d554e42ec1cc5284f0ab94a5d8bd1be4e49b1563260572144327237c1a88b2763f8be8bc8a50ea4ec2953d48c5353111f5c5430a51862ad2717d16111f6a44957957c2ecb516b0ae2fa5d84d93e0669288f8c611661aaa17626d6904597a2582f4852ae2bcab2761762c4408c98df1fd2d1b42ec4f893956057afa9ea4629a9d9825c82d62caab8618aa92727236a9a0fe96972458510f633c528c10be15f0da49cb91d42e4ad4a422c22ca11720fa28d3b07d17d14a304a11694ecab94d25a5584697610a4e44588d15649c9532517)
(k 10 27 0x588448bc9c2162b4a62162ac8791220a11462f4e12e43853514d25a57cb28af1225653d48c619491920cf0c8afab6982564c489d0968ea07124c5589b2242ecaf8c20630e62749315608b2ec4e93628626caf2c42249cada0610e65c92225a334126bd95d2c4ca9422345e4bd94917911aa6831c26d7b5647d162334c14c408d2ba5ecb4abe4e4669121590891f55f2665080fa9887d4c45aada50cbe88329a1b4669121c5c90892beda857c8947c1f4af0cd07d4e54903eb022bc3091f6841123e8cd13e5247931a4f415a2d21225690f246348195a50a23685095e988792c40ab1462c49133c4f4c118619eb093f16d0cf18226c61aaa9c9b29a817a4e48f85748c4f936065534448bd13a2b4131515430bb13a2f49b1c49312b33c1fcab03f92630c4f92b0ab146288574ab18609f50c5e8c316a389120fe3689885345346d1943c8b52442ad6904584893e98a4617a2ba2e9624d9720e213612324d43272588458ab2861124da623188d0bb14623e4f8b509309316a468630cd28e918a350c13ea595627619b1765cc47c9f0468b527caaa3623655abe23c9309d92663d7705ed4d4c416aa58498695ed5d2729184999e07d0d0abeaa99709347d5d02d49f2aa11c559268dad62f6a18988a193e04f262af96a31c95a8e4d809e2c255b1e1dc13d1b0cd5ed5f2864e47f3041f4ae83199a47c3f824c558fa27c8d09f14e3885595e25604f4ec5791f26c538a319e27cb50510f22d41b45784d194b113a2b21a4bd08d1475348f93319a2bc5890f0c24884895a9a81c4cf1862ac4f49b0b11fcd94a45245585585697324ca498d23e55c968a489f0b893e5e88d9331763029a95655c96912a68af94923e4d5310894fc24c2928d9472ba28c99abe5ec318a39566089a82d450ab2156a48a59334a44a460a3e55d5f2723d84c49313928c13e278892449f8a499a6180cd5e4be96d584a585e57155cae860ab2af8574c14a496894a725342d434ebea7e31a519990a34e54908b0988f640815d4fd7964c9c8a68ce9a9291572723055913f51c55c9c8cd336498af97727e5342525f57728e61caf8e627e26a3989f64ca34cd3b15f25a1811763344a85183b8f62fa49982244e18668bb69d3f15b2ae9683345daaecca9217955c55c332ab955575490bd834916ab9726dcb1a6214d4b479017aae16d55d7913d28d39252919c292817aad81b42f9621c20e2578f61c2bb847ad21362ed572e2584384914a423e534938398e12f4b12764b4b8851a7e2845e55b3325a489050d4d07f48c302918792d24d8e14a49695b24e4fcb919e0a595557c70857cab94b48d1f26a50d29276284c11570c1060af666d5f15750d292764fc2ae58ad206911e4da5a112509270ae8349974b450936136a38ab14749c3353b0aba46a19722ba4b4a193b252708ae85a4c124e449231c24a5354c5251b232415e588951420da979342be8d099a4f4c13125c4b084f4c12ae2f5290d4a6a5893115525ab69270298d297155cb58a31571b4a5b4258c305b73841e49d49418cd94e517)))))
(br 138
(k 8 22 0x2824d49c94b04449b52492abe14e648e10518a72828daa64ac5c97723a45c12515a8886f0a48b915b27292a76a096328c64a460a34ec4ed3513b45c28d1113111122e9d8933240cd444528ad4ec6483197226e93a861252ae60855cc12e464a4618214a648b946c7097611707f0fe8ba7225aa1af20dab69721f4b889113b4f4b08a089126a50c92a9209faea4f4b94c456824a2929d8f24c4649222049ca221222224d49888d56c4c45187b1fc28d710b909a9224442352352444531324890a488d2fa8894125a57c9c8889928d85c89284197257d3b484709868f8ab)
(br 142
(k 10 24 0x2d41c52d05b55116e968bd2e493828ca98694f42e56d25a034ac6224a985c986aba628b8ba9790b95b4988a98a355ca1050aa22625ca4a0a12053b18ca38ab91e2ec5a52d45ca5a6249c99896a4627a6094d2b69c88b8f224a304304b9272a085a4bd4a424c4c43b892891af24c4932b629a9ea822240bb2da1765c9269893d5a45e4abb0229e12e32e45c5d8a9a46989723345a89109a9684993127a4953915b1721d49e81269e9231e4ae92b5a42c663d232964cc48c5ad5b2a69e94f1232e496a724c44494216a2624acb93024f492a5224625ca6838a520ea12e589292e4125644b492d534892f51b0a589692e30427ab483994254c2b6509575e45e8c3224494182539254c53945c2249d8b49422ac92a562b64f52713d4a42ae4b4214968b54c44c57701c92eb484d16913b56cbd45c22e98a5612e9389d98224e51d4d2e449898a66b083885a5532824ecb08b4a2e5c8a6ada29a4a8a998225a4ec2ee44855dc716e5b53b18c31e53a5213b2dc1b8a12ae5c85a53b51c5cc8f4c42f49696159c2f4ab85c8c11122ac5e4950f60c698a761612e498a5aad8252b3828573614d59352ba252c78b09410bd4a5810c6a9a61a8e1315cc618a29412f54b1474cc30cb1aae92a1e18f0618de27d6b2b654c2b6398ad9864c53509516225c5a830d6b28c5d0429862a6a693118222cb716313d0b11a41fd391532b62c69e97f25a44b021252f29a9ab2ba07b4d5832b614626d3928aaf84d58119f4e430244a5a2d5d90cd12d2722aec78cd6044bb8614625c1a49b2ec116388c197f2beb1a4e91a3614d0b746d6b4ac12a13e56c5591222c1424494618628c9cad20e6a989486193e366398b12a64b85586930428c10a6192e5b82ce269562a6489571761272ac26cb722c1358f0ab1462d4770bd30d2346c9885191b4ad4705e52309a50450854d6f09a27d690890dc504c10a316a29a4499f12e51409e4484f93d3044bad22ae9181e8cd10a25c715ac988bc85aa9a574a292d4a4092b48ab86d1464494519a09f1c4c116a1f4bb1be8d831a8d97124659d4d2ee3052724c9da920730b129a4896e15b25658c2dd33306bb93729622e29a31889262af8a52d64d83e8b92561fc3589b28c2a228c162a88c629aa48831722b6af817a9287516a142a083aa924d8af8bd2725c94d2dcd91c24c523099b16324a9816e3688911e4da965ac1c5171c249c9893e4ec16e51a1e092a1e262a98a5a2e1311023991221e99923384494c113b1829c88ba565244184e5172923049b1923d850426c1b47338517276136518b1abe5cc2c470a465d88784ecb91674a49e9252be48ce127226c9594924c06319a2bc3fa9237d232c24cc28c4fd3b2964cd2502a292a7e224b693106518c1ecc71769183aa962f29993926d1114918918511214427cc95245289fa629d8494892829993d17229a2e4b591105b8fe1ec9a858418cb714f4d53b30655cc94c50f091a924f45ca722662a22b6276a0a666487b13326ca5826c9d9729c92545c2e2989853125ad2904da962722b6a083e84d96b2e54b25ca684d94b2245445c87516e2b6afa466c852c989532da5850f2b612e45c3c89f2e425cb513648ce130d1f)
(k 10 26 0xf66cd4309349cab852db324ead8558a315b2244e42e54125236ad625c2729a83c91229659d2930c292618b72b22ac0da948b512925c11225d291291941e5890e25c45c894a925e92d2aea6a8e0ab14714750c934a45b89496b5ccab9822525cc618afa8298859d5f2de55ce384d4bd16e4b4a4b660ec28c342b38b3a92bc9bb1671c45cc50c6f6dd9f0bc8be25ca69b35ec1465e85e8766dcab986094834b022854959d6307b0bc8e626c525a522c61b4608b2c6574a698d122c097b2ae5b4a093163c362488aca5a2f4176a4931282ab839916292a289e09506d22c469560e6258518bb15c12c7b1261c42f84883994612a4b9861351cc3787b272cf8ee91817cb1a721623c84484c53915b6055f13919a1f5a118f1242c4335791e4a109c8518288f626d5f07915ca11a467c2d8a34b428c6dc9195b2e22a2afb025041e5730a12be9cb120fa08f1b4692e4948488c328648c5e4a29570da5c8618bc9463c8c38c08bca7e3499d0da246a2a521b75142f6b686d56d412f51713f0894a45dc0c352c9722e2964a53f2b650cbd15cb1894ae634296851529092224348b92b24d48b8618146cea525c4ad845972bb96d1295644a5632f46d14d55d0f048ca12f2224a3a362e4a58b3a7249cbb949052426cb5574574c12628da5299a4a16263444a760b702f49b48c9f94d2e4609294949893b21e1ec5140b92da4b44ea624da4650c3d93929e5ac3053b49499a2e43c6491b28c46c930ad9722b6504282ada2e1234a40da48cb72da53cd952c48d6b1232b613632a6a272575311394ec1fd0f0f61b28da4a6185182549d850c9b13312d26ca50a54ec1369898b10c57caa92d19212ca992e5ca2e1ec2e50f1314d4c34841621312e408f1b46f26c46894a8628666a4a04d8a195e9287928214a27cb90cd4e49da466089e9254851713b3244997603d84d856db748c6d17b176d083d89b57c634478b58f664c5d94507b2d64e4a2ac639a2e12e13e3684492213e43c4d8b915caf84d50f2d4c3494a993316b28255c932920948989864e49f2825cc1e45c93928a30c13eafa5255c9318305a93e6196e929332a68d9c20750b564c6681b9929884fc675450f629c639212545a81ec955253b1791214ec5883c8e220444a4a246568304a504e939252988989225ac5d8292a095d13a45ca1041a7e928ad1394c53b048a2e2763e9121122b4a50a53252329e518b684d42b48d07d28d3b294938cd0c72ce2ce3d98f26c26c59c7d15c3795b09118226226c508ad2941f4a327c26c26c9893e68c4ed8331e13616ac1ace2b4a996e8d84d98b067122262608854ec528a495e14926d1b0af3253308313b26a988514a18a32964a9a115e2769996b18c5acadac229630652c632d613a8d828c988a8a8a1e5550955049ba7612a225235242621121ed494ec5256b18546d2905ba6252d1708915a0950974945bcad0c2bc85114a12aa88388a4a4e1744f8512242245293a9d84957919a112568c91354c51704ea4a2962769195a24e4a84ed253342aa9da621554c46690f46d2912504495a275491232aa9484492e5e92207b4948130d1147c284b09510368bcb424a458d4d1472c2564891820da9fa4a4ccc5949092a9a24a55c49424cb7534a3ad624a5649c96d4d45296922e8d95327647ce12624852b)))))
(br 92
(br 109
(k 9 19 0x4dc4c51f02e4fc298ab89b1462646187d1fc47d2b01dc8babe4d89f27e4bc4ed1f50c4784d8c62b20ad0be4f4488a31365bd432562149fa7614d3344ac7d1a52b51f1b25b83052509093d1394c49b23e2564847d13733409b57cb1ab6334b38b71fd2312322ea5819a4d88fa7691891ab216ea9891a9612548d47544978528a705ea4614a27691a2e4d8529231441311dd1f29e26c9fabe1364ac0e647c7d24a4353127e2564f5231232f4b75040bd4dc91a7607f17c528c10578ee9181f4af1264fc4f8a714d731232dc4853d1232364852b09d94aa786088fa462949b1630aea8298939123494a293d2aa485170c1246a5a8650822e60aca15e3593b08ba5629a8b91e494b993f48c4f8448de326515172624fc958892a24796b52cbf936246b38528a08a5a2e4d92153c1bc5b899917242a794e2464549da6e086a6645c15e9ba464d92f0b720c3b96757c4bc2364193329c8a88bab648c7f2ac14227c618619061ac478a347c0d2418ae9422f4558af2661cc5189589293b15b5048313123c455611452fa56a3e15a58447041a7614a8f852a2e1421bc4308322e30c51982a78478959062996e4dd0f)
(br 134
(br 111
(k 6 14 0x26690939112968c92d24cd2912e2849b8ab2264ac192aa9290ac93d4852d1125342bc968ab1029c8aaaa225aa58368ac92925c4494d5250b0bb1212964dc9c93629e95a8e23e4a49689745c4bd31)
(br 97
(k 10 22 0x8ea3e5ac45846d412d6262485432aa5cc94894a3e44d3b094a3e3788f96d2864c411f5ac9b05f2862a48fa5e2922929791f2ec5955b0bb2b6a98635292d254ca38d9262a581e846c7725e3b897abe43c8d8fe5b4a78a92a22be4da822a2524acaaa51d3b04ec7f10654cad837936a097d2d25cc8fa3a2d22449d8d92da4541ea164ba6e0a5a7216b29d292422728d95328e5b40a74e55b4eca093109b2ce8b83664da362dca89532964a54f04ca4e42c9093150c252a7a3e4b82b23b8b294322a524948d953c53c8915b2363649da7a4b9274bd2d11b2260de978b39130a74850b14b09144c9d9391b256c64531242938489312a42144cd211b24e464cc12622628d81052d0853048d87a4d84bca788e9361360fe52a2e5384d92f0afa925fd1d46d411312424543592d1222765386ca16089a8e4ec5114a13f5ad2d16924228e6081ca5eaaa522661491dc9e81647f2da9da5ea089d86f27e4cc2892707a5a4dc99d2e642d1d4dc2b49789da262a415120ca94dd0f2ac2364bd4b0a516452c533460ee3785f0378b4a163b92124425c3913123ab683ba822625040ee1fc4088b5cc5649f8c142cbe8a520c4a52d22e2fa0b420c594ec1fc5041dc914dc498d6a18485492161374753b071364a1852c9392d266a1821d830ac3386084b922294244608729b8a315f26ea0a52216292a0ab61312951726c2768b91d0c98b5a86608505b35dcd08a0a9a9488126646c6c85ac4d93b4a49393323690a3e1314a44a449c1dca92246092224e244391b20c22ed2102454b0772948792d4a44f12112160c49837922858859316644c51744cb512112714942c28c590a4b1a4b44f88610237842c8a9224e44093152c770b68ee35813b484a4aee1dc4852d0b252d0b0de4cc9894113e0fe25a1151dd3b2921683f8b225aa585a8de25a4f83f89f2dd2f009114a8a8974ec7f0e249c4a52d14925e5354b1dc2450b4dc8ba8609713f13e449221125182522d690a16a487111524252d3712f1fc286a595b49c8e9171dc122af8430989214f446d4121e2d94b18d24252d370438ee27c4d16726e262a591210f25c5192612e50c3f852c770b4bba9e9d84fd4109e92e4549113224e2169e94a07f4a42450b0e2449314b4a705d8de4b49f8a489693e53c9f90f50c9d91d12109e08b14a3b8711122046f2e285a260b709750c8a92215f28697850d3b45c4fd1d5044ec50ca32be2ed3913b058c774bc7f14f2dd210a489150c52c8da8209753cb71c45045cca7a862dd6d04852929d2747cc9)
(k 10 22 0x28497a62262c796512f12f23c5349795e4e5411b22825383a8a71266489996b29e4d92d0750288d6968578a150453a2e29e4bc939512423655509ca2e4845451d11d4fc4fd5512f3253b13109db2e54d2f12f55d0f2ad2b23e50c10657c96812d53c832669589c8828b95912f4ec29c6490f474a31262b42ee9780c94bd5320c4993353c53d1d04612623824ca759cb981fc8784ac87284a708ead89585954f14e4ec569274bc8e8d6558558358988ea4b455a2e29c4593614225664a3e8d8035454a0829c0e429244aa8988a214e648da29a2089d8852729083c91708f1f45049d94e14e87849952608029304851ac4584294e5295606b1cc6c86092628c6488325d2b23e50c96a5211524a142a5a7229e608a89594842448a8a71594b4959214a4a189c88e81bc5f1392ac36a9eb48b4a7a5cca59922d24b426cab07911e53c94a4a0fe4b51725c14323c4ac8312526c56d1725c5381f4972844cc19255a9e45d3f29aaaa160810b12ad0b23e12542ca30b9a1697850c9398228e56489ad224e388b10b12a2c882ac28cb12d255c770b63ca520a71514a49792e9088594311355c4a45a49fa169c88113f092a164ba4229e2a4a1a5e9689d8bd9434dc3c8830a74b40971e430a521374a411e85956a88811825a46d092162182b8aaea5806e549562364ed374c4474a1831a5e45c4eca910652c4ac97a5a11d25d1b50442c5044ed5116c0a74ed3f0a524c12d16d0b23650c9392e90850d0b05b4ec25a90a261f828623c4da9625aa09264dc8ba6212155424c949514b44dd3104992f4c485a9625ea0aae26224c90889a5aa484bca492d2a29884bd2b22e8e89895124e45d3b13b50c8983087542c26e988a48511574ed51157276959550859575549fa4226e4ac8b947136a089fa5a26289a523b8859310a225eb895128245c4d11d097a524fcada768f96a13124e5a4a5a86051a6e4f48993e2424ec988a749c1c498a2e948298949572628ba5646c2864acb4895a82524ab8e246d2f049a6249cac93928223e4ec635b447d1d0810c19712ae4494922ab486114a4fc2bc2ae9ca2e24c969491390af55c8b2c453cb58102518ab14eb485296a3b8b495e4ec2d52d4850b324bb)))
(br 137
(k 10 22 0x2049b056a520fc2ba162a5250af07e6091d0c1023d1d24625a9295527e588bc94f22e494c142c939560588a915626c830ca1525789f48c0de9287d11e2ac8ba3a49c539154c4131102918de0de38815685a4626d7914e49ca79254842a41dc93015424cc14941554f42c549563c82b451c0c452a5213e27a37a464d8d093f06d06d5e523027a8e52a1629293a4214423c3589ea162a423c3687d152a488123e8e8309120932941888915f494276b4a5212548c948288d224c4f4a522e548af91713e4a54312149d312d416233e28e52a422bc5a490a5248c55c90a2a312408b08e28585526214d2fa4dc91a429399213f1474c48704c51710e2aca989309e1b54b48923c4b451c89182a7837abe15321d1f4744fca489fa5a9188e88f1469489f91729c11b54caf9494744995914a4a4a393e708948b78a512911713c9b2d43f8948a52ac6082ad290a52924c4c917a93842a1e12d1929490f4ec50c9e8a68852be0851fc57c5696f2724d89c93e3baae49c49c429221565ea460554772d40851fd5748ca506a29c4389f92d272214155214b3aae2445ea4624625a554b55bca78da12d1dc9e9923050b05e91228c28c4f87f1b41f4c10710ad2a42a4810a33845e8910a913e60a460a94c41f49e9824b457d210bd384ab1291311bc4a51f1c21828589891f48c49c671314fc2ba948e127a224609271b24847f06d14d0a94a5311821829e92127cb50569523844a4bd25a116a192143d2506f28e42c9c84f45e483484245811020831fcc103ca424fa460ee122304ab52c15653c6b4b409a9e92d3244e51f02763ea52af8c58d650c64a1e15a4dd311c28a8558268ab4b4a491f14b21e3c85296a3649c838979131525230a90a543c2965492d05a9524ed2327e27687a6209343c5a9823642d442a42bd85a8590fa47c2a4215912c2878549232964ec770774b4ab0e21231dca591f25a1824996a15221443a1e0772363f94e1561529184f4a927624cb514c16c1bcab0a7294630a525a48c4b4ab1912141d4919264ec8f93698820c7f07f1569192d16a43d211b2af8c90489563049f8b3a420369562d5211829180eeb49151bc1653f3250b09d93e11f2ec4388516aa6828e36a9a2a47f11f13b25a47c8113b51c28c934c40812faab912146b586729c29e3683f8a6a3e4488612d27c5183f23e2f453ab60a74ec0c5391574c42d54910a608a9a4670a3a6184c416c814ec4ed5314a1bc1624f9213245e4c30c320c1c29d96a2842720b1324a713625aa6912139324a289b23a4f53f24225a484a50a52d450a1602a94a1124f885122284534a315e14d484c31214fcc916a8b817622cc30c623c9d89f15e988b10f2284142988bd27613e5a946173142458ad9026484c483122ac8478a30c92945885193e2b6578578a52d42ae5298608b1dc270c91061a8308c91623681bc9e93128ca1484224e148cdf)
(k 10 23 0x2da12d4ac2849b0b11941463192615294a621362f4285311314b4971412a256c8f92908312e1365189c8a62522524b8ca98a2e2a6614a089b48c2725ac6d16b25c3a92912f48d4915b11603f20c6d12d17a4aca3584146b0842a3624cc114f2c21291534ed4f2c62a2b683294f5cc9705189f4ec25d2d2ae28531054d4f4ecb998217124c30423c3052925d5347d0f14d0a308704b90a37a9ea496f02f88321d2f05f16c9185b52316d21c859312c29681cc8b25249c9b8a48a6a5a9584f23c23ca792318246c1468d92325caf8afa624984184187308713123ca34b51702049754cab8a913623d1f05f18f24e51d2d26e56c8f85b27cbb12d0449469889d98243ca68ab12625ca7042a6226225c4dc89252a481bc499125acb693118d6d494a5a12e534bd11f0814c42dc9704b86d56c5187930a28e2255721427cbd45c2c21fc8512616cb6894885524c104492d1fd230bf844a5a24c7f0de5bc22460a9e48c292a78bd25d0b15116a2d24482c29bad60a797abc93b18347d2909497ac292e29e4dcb0ada16d29e9d9733041bc24c8f92d27c4bca3af625a8ba62879860c64ac2b41b45696e2251714622c4d81065b95a0832dd2d2521065244b5232be3050b16f2ec3a93f29222498a5a1fca312f4ec6909726247d0f09692e5084ac8f1822dc9d95f0fe4fc8f9261461ac23c9b23e24cbd04e4a31060a32848788b17ab09331265b85d9364ac5bd0b11248d1d0458931945692b1120b71bc44a460de1fc9b23e2de47c6305092b21e51c498de51843cb723e4382dd2d12d28c3fa2e8d824c5da3616e9685e88da824751f25e28c9d858cb733a4ec449731364b4398a345c24ca127c2dc5090b1265388589591b11d225490fe4fc878a110f2f442c931364ecab11d09b5045692d15145c04f8da8b92e5e83a91749c2f53725e1129d81fc8ba364fc9d8bd23a4bd2309703f12ebe92f0a92dc4b4948622f48d85f45d2a23048db1a2465aa3e25e23a498a0a3e25e34852d1d13f47d29063c892b231ebb8930ae112c294125c568b99465ea1e12953414e4b94d4bc25c5f04bace18c6f03489325c7f11d12e1263e98209709d2342cc34944a4594b989ca76959551295245e81465a56d27e534aa8518ab4eca4a564a52d04d8a34eca58a7a5e0ab2f4146a78a98a35249c92e58c419570328a489a20cc89122f52d0bc951524b68d2b491f0890892f48f9a50448991952d16a12a2889995317c4084a8b48ca2f23c8813224b46d53421451d2d26e0d2978a3a7610ad091f11f06525c9685f1465ba620c5a56968b6a762f42ed1f12b6a4545911452d2bc98526e4e5234741471125592d5349f8a516323a5d95528648c9891f49cdf))))
(br 137
(k 10 27 0x24623c8f89f25a45c9b12314e292988fa0b65a4136988ab08bad29eaae4d429c91a5a16927c96a3644860a7215612d2251700b6918ca2f827e32aae608ab8711b442c918fa04927ea48a9634149216608e20c11c5612b222c8926c51851c9f8be48c4189f8fa23cb50a30990da4e48f15b10c1bd9f08957c1b53f098a2e5351f2b5250a5ad22d44c4a58c88a5ad244ac24d4ae91b09d89dad24d45a51b2ba4480a56914e988a596aa48b4a1e0794f44fa7217b3040eea489d8ce1bc518874fc2a47f054a7eae89fa621173043f9990d24c46649915217644aae15f1523b89f5642f44c53546c0a2112329224c4409591432f4518498b895926a328a5a3a4f4a90c11271957d0a90f4276a493123427a3288d1355649929c6046245488fa7e449231554c455420ca9634ad09b13d30424ca915a9ca4a056a7e2729198d2921234f4ac90b26c2684c8e25352509b23a988152b0a2e534ac84fa7642c52d1d1b25a4136b595914d54c53d692625dc8592327ea49129698614a1ec2ec8903e8692d5312a648cdf0891474c427cbd9822b4529232d21821365248f8608b50de2a54b14e2968793949417a29cc10d22b48f90f5dc52c4e82796a43c4ecad24e9889e93b5a491986044ad65649a92330c5695624a296a39531562b49191e94819414e4989c851a363bad22d2288b48f214e1a4136518a91dc4a429ca90f22451f13e2ad2514d1220da9895a618b12544b498828cb513b5253513154c1ed231312c42f50b2725080af1bc9343c5a8a492909d8cf2d449ca593126648857a62594932d63893b23e87867a220b529a3491f15e4553707126e96a520cf4b44193145c4fc5aa16548938a794e5585a9022629c9862c22d4991294844445a94225228c0e211f11e1bc8919e18416a22222252439174c4a91361f4b52422acbb051a221334a4a39111465590f0e22ecb107d3650d05bd1129618450d3119a2148e9152449c921102021d1142ca189f0ab33c2253b2b48a93123a45c918a72844c81214b4a5a161568895a2164785692a15abd96d2c49a8c131c648eb)
(br 134
(k 9 22 0x1c428c55976262638b7097a9e25e1253049786093357c4bd394c4a99474dc8b8579395044c49792b564286989620e222e4c54107f25c4482863fa72528c109b22e5595328e26e9799a04294a1e54129222414cc11314dd3b0a89592bcaf8b119a8785455927227a5650f15926c4e5550a4a622821be9c94a3054f2dca112f2224ec578a5102264c30bb2362a447c45c122ada3e5485493657cc32564c429e1732be4cc6353f2a54330c6d8af4a44a52105f3642bc444444222a590654986b4816e4888d9361e44fd0b142264958b11b2a595624a2bc5a8ab04d9625d85798e1290832ac445332c4408891222bc494a1085956638a933426ca18cf29a4ec5d9294c419a2ed430cd26c334ab11a6d82664ec6795226d112be2ac4c93913e26ca68cf27e4cca914e2345791f05589892f2a49d8cf444529061524ca522229089f844952859869b8585590c72c44bd4f23e4cc26c6191f15e5d92110b2848b88da6216e4c431ccd05b94e4dcab14f09b4ec53d3301c9369899e19e5781fc890ee09e418cd0612d42349989b8a596a4194313633ca930c15e548668f220430c8911e29cbb4446ca5a095a5e5b85baa250c2625b9431868b847cdb4a413b24ca72a50f2b41760b713b4dc5395211530d2d15e33c30c8586d2ec4ccab4a4508244294a742c8f94326626213f2d44486b12d27e559221334a4b28811564d84fc9147cc303b91f30cbb0bd97658824d0b28446c6193316a67a2227627a5aa420388f64d9b236cad1929391d)
(br 86
(k 10 35 0x9b088847a2a3644cd2128aada4659c879290b692926687847a225248aa9e04ed1113f454549272364d92929248456430d1524224c8b9110274c32ba4f8bb09f4448b8c719e9d8af20c7584456d292479452169190f50c4444450f22a485611150c324245d2323642ca789aa1e2a46c89090f4a53d043ca50cd29e3889492326c17c5797a2ba4cc52857a9e4681bcb19061ac8788717a2bc2344489908d1e44d8711dcc336c678eb2da9b955022eaf95d25e384832424448a90f50c2364ec3f8b120c9a861a2249c908af14f26a11a618ab1c249c36d0f0c3484770b24a48aa6e0ab26e88849057a728b888a5249c8a91b0b24d80d28b85ba1e2ba9b8639366d8aea2a3ac2c91e2a53102049195e52407116e50a1e142ab94931c2bd3b05088f0ee24d0f2ac31c9b12326631cb11232f407131d0f52c2bcbb057a466684c92f26a4cd3736c678eb4ac0ee0ee91aae1ec4b83b85e9120891dcbb12e8b8ab87f24c4f816d3f2629d85cc6546c2468d84f9265b8ab9062ec4389713e2dce10e12f4579492720ee8d9151b248488ab617a13e9d8a20c322eaa897845d55385230db25c21627e9c9c2be830c8315e225a550c2524d93f5a40cd4ec444c325ea18f209191b2ece10bd4a44c89492211b30ca9123262ad8af05e9524a457a2e1368a9112424682a5171b62bc3b955146334638cf2842f45b89f27e13145c67915216514488af48c8f0c704a5112366d99a28a2465797a17a8582467087f13e12a8593b27e3b9732521c25e89da2a444908af30c67a6e0aba464fc9d9392ec5b93718e33c579292362844b857a2a5246c9214ac216708194e12161c2418de27c3f89108911b2f49d89f30c42c9091156c638b719e24e4794b0cd18633c5b8c726c4bc8b9151364fc5b8d918e33c90a565581b49191712e2dc9d9c21a45093110b4a427c378cf24e4ed1b15e5246c9212225a855cc312e16e5e89f08928c11225cbd2aca195b0e14dc1ed2b1553343b81ece117a2c4639424848889595e878eb0ab088a6e4d84c92926a20d0f186a7a4a0c31d62ec63a6e2d41c22dc63a4a2ec8a91145c8592b09a1173840872a4758cd4945894b15642c7725245488aae26e8d8930eb43c2ac948c35241868b8eb13649c859392364548897a12e908af29c43ca8891813e9da1e48c994d488852a8a22acc9310a1091986469120af1862224693548ca28588a14c549099883131574224c317a2642dd3b48ca294f4e4708a91b20db43d2916a5541ec1225ba4626c0f63f891176619a50da46c26c4c92908d30c669b613948cb08225172a46c949222be87093128646c588af16e48c888a3252878c70919863347908d9c249c588a315e33448cc71b2444a1054a1e48c979112523653701365ba468b8431265349d92f0e629c8d92e023d2345c4b89313e29c45cb714d5e44d50f384a793b15e49c5e5312923648896a928948a12ee53c43c8d0b72bc4d93148475a3e030285a9a1ec75a4a2649f92712f48c98969272161132928b09524d4b493945c216cc9592464f4b49395acc30534771361cc9397714e4c425c1b5231123ac8f16f13c48d3f494c793503b89915292a5e53cbb02a5232764bcaca4a534389692dc15130c2465daee8b88bad624a979652a65349aa3e13948c75a364a52d)
(br 143
(k 9 30 0xa292645c19d2325e28222e55c3fa72136535292922a4b72660f68784d89496e3044cd1b09b27c1950f13919a4a90613e48c979572244fc2a41dc8113b4d4a726230491829c892ec2a4aba3626a09493546cbb26c4a93e2361cc3c86d09f244bd09511b27c5383f9525b88d89e8bd4a4b509fa522645056105e9129aa1e61820c5da2e24c2dc38a4647a4a16e0fa6f94d2462521268788789886309556ca92d6262949861869e8990c34e44b4df29c2dd4913109893928a8b8892d6b19932e64f4a988f29224c919768e8db14627e19a28d230f624c47845ccd09f28616c519371269d88721e608aa91728228c910bd53c26e66a8a13252887a3abc93f2624b458ca913322e50d250db1529187305493926a8e92d29e2469e92b1b64188e9362624cd490e146c4c49313930430498a2213651915242364b704d917334428a508ba3a5b819a4d9b61dc5289725a47449a4646c518991b2588384878912dc524832222626687312646c8a92118228ca70e110f4748d8c11b2484888a32d46f8c928408b8750d24d44e8275392dd234c49b8a19415146c89903ea4628230466a722ba4ca7653ca116d43caf02bc1e4a499a30444866a6e13a1392bccd09d2f44ca466d89ba422228d8a09264548e9424b45a88d192638eb)
(br 83
(k 8 21 0x2645e8890762f4279294bc252979571dcc30f6102608969310833049a81e8548ba11226844a6a618b097a26a28d2945c1523b8ad97a2c45a87b182a485496e25e0a94bc4e53f45c6685b9822c430cbd16a9d83b8bd2ad290e22042c832952182ac94125a20c9889913f5845b8a6a561dd0f03ba164d49f94124e4ac9993b1564983293d2561f4a10c30930652dd3106192949496a2e24a9c8ad9321828580529d8854c44c46504d4b48906f0be0febfa922622624492d089524bb051a2e22e4ecb785ea5e618b516e24d3d0104a92564f47b126524a103b98655a3a12d08917a8ea922dc1ec951620e25a82f45b931525272aa1761ec4b4894f4294a137c07716d335114c44c92b063a72528890ac949272a08cd46c4fcbd0c748417622a0be4485a51122a9798622a578b112f33430ca89434e44446189113294a6e4b81fccd1422242453713209da36a094b13b2eca5058a6e2649d92b22e4d9566d8eb)
(k 10 26 0x5cc8b85e8af827849976a493513516e5e9171314b51b2764f824c5e96e9189712d0b72f427c932564cc1492dd1b0ee24c54a4663c6f094a469f83b8972fe858608b78c124c8b84b11709922e505450ee3782f5232869f88716e17a4f91e08712e23c6f27e15f2f51725a2549d9461fc24651838aae2dc514525b70518bebd88916eaf8254a316ec797f0c129a2522245497a4f8548fe0fe27c38a5a25a25a5483b9762dc4fc9f05f05f09e584a0a7e2a4bd45c2d44f89f9462dd3b02f523152af97f11221cbb8c112e859860ce14c53d472be4c40ee292988891bd2306f45c53c9293122e5fc13c8babe5b80971f42f8918e285825a37a160e24949310e4494f2ec9891e1fc4943e83e88951c989172664ec9f01a43b8de1fc448fa164a304fa9224cb98328de4ec950bd1124940975249196d1bc524770fe2be55c1c4bd1120be4fa4a5fc55ca487d01e4bb27c8924c2254f0b19522744f8b72545048506313e96a3607710aab973246112969474c42da4fa7618f22e0be55c368eeaf83fafe25c12ab48c153d0b30d1d03fa1653c9f9332564c459c1f444a4a13e9e82688353c5b84292504f2dc5892a8d9563ac4ec2554911242c126256a494d42c4f8b72625d9be097820d1703f8ca3d83da7aada4a23645d312d22c654c9d927266146adb5a268932a42a631a720851349d8f6276cb83d91e5253103289d2a50f02088318c54c4883c89d8a65188f45c28cb08f62764d83f9260a90410a641ac21a42a52543c97474b705e5172b224cb70ee26c558b129209b2de4bc4753d2dc518b105eabe4f5250ee8d90b48c28d3f11229422e544499590a943c3c9492d248c4c410e2f9252a42a51b0f25e42d631a9212e87923474b727e294b519a13324a53c9b22e43c4e4a8941292958276a0a7a13f24a1394453148c438b493113d4e452a2e4d84f52359ca285292f53c2450f04c5231730af4ed3945cac94924213a1591a4af43d2b2dc48c48d1708f43d4b048c9b2dc2445112311729490857a1e33421a56224ab09e892a862868b865cab81fc9914aa189f09f2864684f5215cc9f9369d89d88f59c11e45c9789f56ccd48c23445c9b53c2ba22e9da465146691b4ac2622669ea5622e0fa2352b2bc4accd43cc1058d2313914328a16498899505172424d87710659c15ea0a5616e07b48c1e4a287526225c34a2e2aa9093620c3b93a06693620c51a2ea78ab0b743cb108b93607f57c9f86f2c648495a4608926c8f23643cbd36c09d2ba2ba8792b4e44497125e4d4ac9552969e9414c450413a8795ea78bd0a089b10e24657a2e43ccd36c9d8358a092326c6687f1c24b4889561c24ac4da3642c8e91531c678eb28417a2165d86d93324a4389d8972165182995625a11b2f49da4a6193627a3f86681bcc12344c95d27a1346c89d0ea2c4af09092317a5088b09d942518239312ec176234284c126c6c89113a1765484d929242444bd21e15f2ec6190b24243c888d92d24a4b549412d46c9b2ac2b629498a865749e8988c627a878a32462745895e3b826a484a9933246609422de25e4d4a14952b06d92514613e618618db16a3785da164d84d8cd16a324328c32ac46c7f15e41842cc310b098a5a5e49e90b0f2494b09864a51d1b626a87915131444890a78a899a2f4a126245496846a1e4a493857a424748587d12510f28493a564781528e93b14924a858ab13e4a49f986444444af21e324908b12562ec9509a9250af444458ab0bd26c9685ea4219a9191b284949151864ec8e90b31c284df19e3ad37))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro c p hlo hhi w0 w1 w2 hr hb hs h3 h16
  have h1 : 107 ≤ p := hlo
  have h2 : p ≤ 107 := hhi
  have hc : p = 106 + 1 := by omega
  subst hc
  exact one_case (by decide) closed106 (fact_or (redAt hr) (redAt w2)) (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1.result
