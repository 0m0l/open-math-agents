import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.R1.H3`: the innermost unequal reflection pair
is p = 106, the pairs inside p are folded, and 6 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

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
theorem closed105 : ClosedState 106 238 ((Nat.lor (Nat.shiftLeft 1 105) (Nat.shiftLeft 1 101)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 132) (Nat.shiftLeft 1 107)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 133))) :=
(br 118
(br 102
(k 7 25 0x9085291f2561668c84ed230ee1f48b9262ba6e5145e95e4f9171474a439848a762944e9534644692d04dc9f2c69188c91e11948d330e6274a294b2a68a821d192525dca98810c623449a5609197a8c96b306534af93b25254c8ba6249c9785e88d47c07b13e26d3751c8f92b2a6514b123a508991d23446091b)
(br 134
(br 142
(k 9 20 0x12724227d690ad28c6915311b10e97ab20d224e568b989da920b2568950498971949d484275190da21498813b4cd2f2ea8c92115322eac8c891705948459931524b52842b44848c9420d22848b88894a2acb52041ac2d48713a2ac5197515a9c8e50911395645a8bb030951524ca8ac9560f69ca4e2be063a5e5655f27a5051b2465253112714a3145a8712ae9389fa5ea49310368c196aa485a941236bc88886157c6909793b14a1a5270e45d849d3b2662d42b69d8ab26e9f93113713b25e63a369ca420afa728d893a421b426248493a729f82c94a48c4e435e1dc9290e9388526245d491245d45a86d05d96b2a69c91724e4fd3308548c528a4813a30a66a99411274fc54d3957445c5d821c4893d48c10e499531762fd3f065444444a513355c16a2f97122e4f53949d51464b112118a94846c25e8daba5142c5271235d4b50589414fc4a93311b2b2988999362fa10e22e26d5f26e2b24f49746c8f82f8971332cc4dcbb116978588156ad9623d89749c910931662344d8ad0b109717c5598a1ec928c29c82bcb524e5246d13927e266614b29354bc92846d5d2d248d75139564a28a993b14262494894aea4bc2d2c09454fc2b4972469382728c94915a9391b2625a93a2621564b96b12728a24e43a5e10e4bcab97d28257c4bd3f0c52cc12e59a364c53b0594612b415693b12584244971611b425d7548c2ac5789c8ca082124c506518a1f4ad15413621d3704b8ba27ab087724427258b0e2362369daae2862c46293313b2ec56a4e4a856856d394fcb093708da729886d1665aa42394c907b0ad2424f87312f3245a85990e15f4fc9896207b4bc9b15f09e87757ca9843ae62b53f12e26c9895627a11130e9eabe27a9a9492fe5dc2ee43821cb165c93a7e4c48f82fc8708760c989214bd233644e4e9)
(br 147
(br 72
(k 9 19 0x4654b1ac1624d46b1b4478430b150c4f85693d56c4984785189991f192a58951624f8559362e20f2948f62228c8ad039479444444a30bd2c49983c992498ad89c86094b26c9f1260c11b24f8934a456a6aa988c8908693249c821cc11424688faa614556caaaae252bc9431926095924a2ee21d3913d544484a113f30a56d191ec4e42952124c0ba69c2706391a1f9770b791a52c8c90e8882724989cab64cc9e90e02fa22438c15e421ca51391826482ea8890e8c8ab09fa4225420c4a94a15518a9c98212a6484fc888968c8aa8854d47b2c53b06091e2ec4984e8a50528ca4644e55b2c49884e465069614c51213044646ca7a2325e90e10e1ec5e4a51b23a84d8c91192f45d8ad4a44c48c81e5112b4648889463644d88c87292621c4d9424b81049497517a1b29e90e1628c82764990e1ec728b5142304458bb20c2948f15a3183884e9822944389997a1b46c8b1052d2919498894b0a2f4c527d2f179060a9650ca88554714cc72a520d6a66608e51a45a44cc518bb3053916f0c515a5cd29136508aa9732a652c9dab20bd444728b546426c8c93d4c44e46089c8c14f454d590c117c25e4da6252c2a698a321b4c91550c94cc5294b30a2aaac856a324c4b145c5ac4a44d945296888b8a7a4bc2e260a6210e143304515112344f96525e908989112c4544ba8aa9712d44449794a484568529422f51913118228624c97a42182949921452c49e92f3642ce52c54d2925e2d456ad615a8c8a89752c45a48cafe12f13eb5843ad24a5214cd23)
(k 10 29 0x51850c2ba9182525e2194a5d44ed2509724c5589189484ba46908af12f54c5189322e2ad152b41e4578870f415c8aa8a0ad043484a52622bc8889215e17a21c55a322ec989292422349d0da21423e24c7508308712625ea291f1361b441a2254d950ca9265d807a621262ed210522b4b504f82c95a9087910e4c45a98a3942a645c2f52316a9884d84fca697690a922420834ed4922ab195509f149294ad15324622ea4aa229609b976528874ec559312aaac825eb989da7e9093522e554a9a720932b448c9f049a765d8a297326e17e17e528bb554165630bf2e646c9093e2b49d09f15a34821d3f26248c0dc8ca3caaa5284186558cb5043a7e0f23da728883285d933544c68ad11b254246c494d0a52b5211a51e42ec5290a0a55755504a882ba89f94d1562664bc9fa462bd1505da2e14a2224388524c579231565a83d9550d22aa11b4c4b517d39464b11310f62522e21a53328a1b49f16205a8ae588388bf2422149f4e4164ab08d1790b9a2e46d392220ee2b5292421b49f09f272558f213b4cc0b24c5692660a117e998a34a42c494a424f8484591ad0b9b428b8a311e2e69793709d25e235692629991b1692aa58c6397723650d6f05cc7d0ce2c8510f29d8852423144693f26e5893d16a28ca189f56c35828a286639252d22c8ae5349493d0d645cab4e4870ab10e10e418bb1cc27c2d24f8bb063af2568f22aa2e220ca30a32b45d8a10ad2e2ab85c45f9429982b98e94851462cbf25e3cafe2a256c5d8544795e56303c83ca2e4bc55ad22c80ad1e56948c9d83d8bb4a40f2bcac69085c4bb0998164bb5a4bf1294f49f4c4a500f24b8f62ec2b95a13d17e4b85f1360d22ac4b89d88b0c62521368898e4bc7909212e4cd172b44794a21c21c2b5332960b122e4cc478972fa54c5d8b54e4569210c51622f4484bb1ed3b08714a1ac5f8438bf2c45da5e2422c428a31c5a88f2862b84323e54d390d65584d8bf25e918b21164cc25d1710e222918ce0874cca585f9760bd14a9983d9769796308708d4cc28a3d97627a8fa7622e0f65353307b15521c8fa7622ea9962418294b8a522c42c94d15612f4cc87043a225bc51820a6617e98a2e0874bca9a72176036b2a52aa61dc5585d8949314cc5584317152c4cd4345c0ae99a46145153294652624d4b11e454c9794314b45c2184e458a2e2b4a597f2c628c529214cc8f8644b12eeb78998b12fc6927d4930412e0aa1422c48713515a285752ca29a92931305330c11244fc5b0811625785589c87d08b9361b9230554a48c84aa62998988922b25789892316c2b44d826d2f30569274534608da10e29a3c8136b99372c49793d30421c971912bc5a4162a993b286176979820b984a9dab64fc2763d95e25e91a922964f426ca99236a53117313d3046d5142c42c52f09313b16224c7b26c4ecad0c127c5d89d9564a422c4389e84e936a28b2a5e50cba84392a918a284ed4d2aeb295e0b9ab25796b25e62a4239429654c8f89353421c22c126a68da1c44a843956144b12a626d3b0478523152f08c9311b5170af14926c26d3119727a2ba8c96209b56c9986d15b2bd2148c45c2744cc4e56f26c27222c9b0aa38847a62438b78e62b4c12d4c9060b2e2aa358bb0b117e16a3a83b99213e5686b48c24658cb999b1975dc8729250c8f95610e398830ab1950ea2ac9f54cd9))
(k 10 27 0x9c83593345c5893f0f61924cd23139192558494b399212e27ca113f2c52115315f2668f9d2242285151210ab2b44294117f0ad48c10e978979492ee3c9531231a412e91b121769fa220874bd7900c56151b0ce2ecad1e4b08bf504c10791562d5590419825449b9232d25251512304398248d2124a7484bcc145c59c0e94dcc118e59c929515a426e60a921d2388a122e998e511b24225e0b51ac17a358b230a2b4790714f51b1ca8889192f16a748a0af2488ac813eaf92f0ad2112f2ec998a89d229a428ac92328231c31d492a68a89ba2e5894a36408730579141232588302574a896f30659c9e95a20cc11362c4444bb0589228c8a12940fa889191a413a2c48c8508b12d4a5564504a29921561dc8b96f03788730415cab25c325194e4234464ab10e087514c097513a6488885f4e42b23c93945caf0af0a518f48cad93f5441ed3903ba9215b26cab8872362cd3916a1368b91932427297a5203256728a1dc3249718e2fd4905ccb12ae31cd6b2a16724ad095754c4695b4e4a89361361925549c84397e97a52608246438bf0b51bc5292527e55d670b131ce94cc2cea683d8949562c4c110e2b6081304970b1106324874bc3b85586490e24c36a3624a4bc8d8bb4dc46c1111ec5f95711a569421065a82522fd2f2b48d9372ae19c438949226084892f23e10e9b96212f1bc1ec608608de4b8672ec52c9b9d252829494a221e44bd490914644193908f92929255825c5582b8f62c4ad2c6528833047498e1452b4234b512a2c41e450459d492be12613d792b48c8e92942f2b3afe0c225d3f05526e25cc948c2363253326e1ec13d18cc915a4dc63a461331ec232528ae4fd1f02c52324456cc92ae5595e908e54ec04f21cb112e30405f22a8ba66163305610bf4848884e9214649f0c111711946cb113f22e5f9763944cc44460a36484728ac845cac94b0b14bd1b12f484105694e494872a222842be4ed1b05e4a49995707319c4b85892f2b28b8e53243243243249f1392ac88a362d254517169252484a5935282608a62c6062aba1e91705325cbb9924a5230e6891b4220850ad2162c588d1061dcd958416f48d8b2720871265a87b20c52d3322e0852d448d510b52ca2ec52a4222e4bd39222588e54649105da365a40b4ac2174a29928d88d8c918a6085840ec5ea4664a664895916315124248a324a47288c8b3a5e9c82329c922614b28c50fa6044f8c128a8882c46d3653d0a1a420b12962ce909924a56127a4fc5f9151334e445c6494b27e5349c9214648889c8b515713d11546441ae22324f5390504b3aa64f976588628b088ba725a845d6151448d210208b24e9193251b1b25788b8ae9622661612c45348b9262ac438712d4c2a465955d0e66484290614a2d222e494b094d5c458cbd232998c927c4ec9ba5e17145d5709f0c924a2c6325212ee91a962d24644894b54454c4cd372a258cad93b2965d8a58b59171173245892529a99a8a15b2d42fc438a323233a5885a92a8b85e90a44492a721692f430450a9631c26660a2e2ad1509285288a8f2ac86945122a9c88a8d25896914544416927c5d8ab1e454427a8ba8a45455a7260829454cbb2c488a3212212645c1262c8ab10e4443685d8e22847914a588588d20d26096a272276908468469824942ec9107d285450a105d8b24e52527423c5d9252f427c4e87925431a2ecc12c24943c8954d42544e4792d4c946c7289b861c9f17e2d5230b11ec60c5889b9769784dcc91ca27cab99b2acd926d31)))
(br 136
(k 10 34 0x28e59c16a589be5148d8e504953724651cd92b60339b2b39a24a41b24bd673221471066c8ca2d42ac794f45093b02ecb11a22b53727ab089198a1223144c8728c52f2564a124a3445689f47c4f49b8bb12336448d2522a5648b9d209e95a3154513d3a41566ca4a47d5511509f37d49054cab27627d450874bca388aa4647c8b91b50c45d2b2325285849e850a3e554ac9623a4a594313713d48ca29292964e49f92d24a1d2628162629be2d455a3e9d899236364688ad2bc156246454c18bb09f4945089d0f624d534dc1166ca8e2f45a95f2762c25bcafa561be8f8c71ca055364928a11662c45e8c516a17a17a9192b0fa2745085596a156589be4b4729221392c44f8628bf1429188d132274688b51b257823cc12523145e8b121c20cb31be252378a315e26c8c8bf2c2a395308d0da15c729562ec2249f0e547c4995f14b4ec51c514559b22d419d4b0df2445dd5d25a9181cd471475bc21c9d2ee2ac51c5712e54d2b0e50e5246a392b27e47c4993b31ca506d2ba13e528529a2394af8bd09f21c26d392769784e8e51463045a8912de4e496a2e18e2ee122b3a460da978919a22bcaf91727628462a3698828a689250e24386c8e64648f94b13231403593a3294108e0a44483646d22a17320c9582517350c51c8a93b06d5bc9792334445493274c70813148722e08318a638891ec5588b0ce588558fa0c53a432843a323446093e01068a89691222c469892824385f05728e1324493a1acc7099099454a683593a4988a89f8da5342f8e619c09924c8723ce92d413a588274872de54c8d8810e65149896a11e3387d12e27c628ab2845d8ad0499410d254c469d20da508478ce4c41ad5556f28a19c3c9371160a48d9622445d8e50931452ba4e4909152c4d118224645ca98b10be558748b127c4b8ad14731c9b17a2a651ca294918a28eb785a8d610c2c451ca59435149b90e15c23c7b1760ca1b21b24096252cad8570571e44392128e4f89723613618a4f8ad12e23cada4616225c4848f4ec23cc708da8a54c5e92927697813a27624ac2a8a5e4a8915116588bd18a594870c527c2b88f25246c6395325e4984ea2e0f24843448c95b13646c919172764ac8723e52cab29408d06393711a51493119286495472743e8671162ecb10f24b490846922364e91ca31418a5d93e30410ea38e518a1f4ab09f2b421c4896a2f47709d18e18ca993b28e1cc8b87b126294bf0b10a52aa0a3a8a3284898e58b0a30a13e9698a14b224531856ec5559704388f2525144ea8e3b84e89116a4c49b08113a5041624494a3151f0b524a13a52a32162464bb1b22fc688ad2462acaf1469384acc503f962162489d22344c819491132274d90ab1262fc731423942ec588a31561d48a9a21211f424492a462ac4f95a2d427c588ab27624c508e91ca2b64c4d11312d431ca392748c9b03b9153a4628d91a22b4af09f921149454b109734417d1fc6f9624dc4b89b9a22d52b0499d23445f95b14651c558b52469392f2361a21431943451528a28a3e96213e5f8b31552d4d91211ca5090e0938ca48456962624bc925102244a092d27a1273a492ad228e50c1b5250b24ac989b224a2b4991ca2d43a4c514218e1b24b8af1461563693714524e364aa93a18e4bc9391b0b25144e937564364690d9264969a21d2a49192951d)
(br 139
(k 8 31 0x324588e52924942b4ab1924bc64cb113a46cbc9454843246a4af1669c8914ec325290914642c43245782aa32244918b30b1294a4a76ca890826cb104d9626489c9222cc11f2849b9194849294a9db161452bc588648b14848cb020b11391769d95e2764e4958a516248c9493646d7713d1624d464423252957484578c52ca574aa858a7a2329282feb4a4215e6493d2a6a891b28a4d4244598aaa329c9790595212849c93d2a6a4a7627a94ada14a324a48a6a3228459890a8aac8464b32925a51d22a264748d118253c98927)
(br 140
(k 7 19 0xbd147554359371668e84889593a2ac2fd1d4c407b2bd472ae15e5589347cb111f13315e8e92125652cc922a2762bd5910e4c4a3a3a4e8b7893324475370ca4a52322a09110e284b10af23a4e9291929d8c7156a787313713b51c4f91d13b4cc4ecaf2464d9532364bc938a5)
(br 141
(k 8 19 0x10e15d2f0b8955364bf94d1924e49a852a5ea284382ac8726217621c9f57c57cc70ee4dc4ba3a2bc9389493124e24e077272325312ac4b93617c3986c8fa24e0ce17c5993e2944b92d2442625892714a2cc6386b1574f44b8a34744752f15ea989392103c92932433864892ace4897f09297725e4dcd955459d27266988494908c9286a295a2629c843a7a484d92864dcb696112a31461d2505dd4f3644ca620b121c9793d24e25cc90ab3451d15e9184384f94a12f3651d0d948c579274544993b)
(k 10 30 0x23e544a08748d128623e568bb4a42ec588ce30a5247d04ad6b1247487d1232b4928c4a9a11aa094319517651cd588d4bd210a59752529282cd2947c47ade29a51c6144694948474ab224a252a49430574bca68e90c715668a2a6c8c125a05889551cd91564bc7493d0994ac45428e2acd90874bc3d8934dc4bc559a21b2958e926c6489102fd610b09562fca284ea9a2ce52a460a52562fd235acab868a8606094a4da5e6c93f1ca136648bd18a9492d09c91512217eb7a6e5ec2c4c1827d852e254d373365ed4f16f5ac2469b8d3860d2326c468a558c5bd4f0911bcbd96b12627d6712330666c26c570912ceb58c38de27c13691aa6a58c19151372ec728914bc2ed3f2ae57ca383451511553cc287717ea1a4a15628e9b8bf2c253cab8a59234bc455432d64fc48d2b2b25a49682ed2f1561834bd3725655c31cb093512b454b492d03698924ab195b0f64bc91a6e2565f54928a18e4198b51cb593657c48a424cc1292544114a31474825c274b10b1294339b239426e978ab0ba13a74874962608c71461565a8bd26c0ab26d4709b25c4a55709b1f46396312295854ca512b1925592312224c7485991514624c558bd1f4589122b21b41d26094a1564e87d142122469210ab4546483f87d0ce5889313e28c5e9a212918e558b50fa9ea3e9882c4d915613a688e90a792b1fcc798313e5fc2b860cab57c989554fc958c716a3145f84c4ab1ecb4850966a38a3ab643821d2b1a44fd530a526c4fca18aa92b2622543653f51c2c45f89b2a6688e94544ac5986f0f621c558c722a4fc7d12614a2ac4f89b0a313ea3827ca557d1f09f22a1621b88113126cb084fa521450232aeb189b1f4410372be26c688e92941366c83fac66384783ea8a274b09290d129411e6c98e25c5509f09f14a9486504b9023e9610d91662c44d8e92a658cc712c03d89731c9911551427d5f0c70dc4e8fa5849489b53c2c63e8345155cc9489b0329b21323ead20972b468abe22a17d554c710223c365290ad5a4b0aee34827c46a8a2ae948931621a23a4a52b650cb095317c4fcb48b30973449e85289d2048a88f26213aa182153113a1d48a8d116a25457d2518a3a4c70b99b22fd292c256c9590e978a1a6e4cc3242c243a4216227c1424392551451d530b331c2aa63827a58aca2b4508ca2142b45f86396214240a8a08f9625044d98e928a388718e4e8fa18524a1542f8a210e909566c80f6638408c721c4b89e9566c9372942826c89b2c25449c8284b128e54c5fa92255151d291816628a4385998e18c21cb517e978284872ac26c55a3e6c85f8a554c74851c9890e688e61624c44f4639592725dcb582cd4721c5d8b10b113a16292a4624624a58aa61424f830a9e9592aca98c70b347ca186387d2c45d8d612e1a2ac9312a64a46382e95a13e5da5e6c862a421622b4931d248a3a242121272919772d247cb116625452895a629d84ec61ca196718e5149ba4252468a4622a8f84744848a8c71f49d933112588c51424a44c8e91a2325312bc534b38e90a48e90e94f5230c11564bd73074a8e56c51cc129a28a28e94a4628e63895956528ab8bb4dd211470ab12a918919a22b4748732aa9c8749220bf2520a51422152930463a462465589196a2445da6215b142908b10ada46988ad1229a82ad2912127d1f04f8a09562b4a1a3e4bd2505f90e12e56c4792527c51cc7025c9927e50d2f54c65c2c4a192127a358a1052942a395315a5584bc68a9e18ea48bca72292ada468e9152762bd27)))))))
(br 114
(k 0 0 0x0)
(br 106
(k 8 20 0x2f8244b757cb10912fcb1aa28684bc56929434549454f48f89388684eaee15a4bd55335534645dc24d2724424e21d2f4942fc2f84b0834bc43a2217a2a4aa94d282b18a48a2a322c4274a8a5219a92893152a3a662aa1294bd490a9434334b10a94d457c2a52f1662fcae8b98bf4355114947d1d22e0a3897a3253d5315a28e498a9a1a99a7e22e504498a90b913528e56c94894a7a5b8972fe1625fa3a0cd13aa39714651b12f21a2664344a4a08ae9524652714712cb194f05ccb149c8f92f26651c51c3729e9a96e8788c92928e1fc2aa43a226c9c245496921)
(br 116
(br 134
(br 102
(k 9 21 0x8112a4b96e214368af17e2845a8c108889295e4f88717e48c47d37055a5245c578408ee12927c5743c5a49b93f0a543c8b96e0af1291024f95b16e8788b8ea9c88885052316925c3d84f982444814b412919492a424e43aaa207515611e528b72ba8785b9161f41d5410948b72052d1174453d02983a8911028e84384fc87195652fc3d9a22ac4594a15c3b8445412d24b45089c838829956b48a12828e90f45c5c8d085494a5041dc8ba22254af0530970f22443b8bf21c2184b8962bc2fc3b91f12e2f8409671165144aa4614a22d3b2dd33274094826cc115d0f23e4088b24a4d4888a50571d411f5149e830497aae2552926a23e9b9024452d27c12e3688710243c2fc238de2d445a6608793e9186d1332949c827ca54dc4fd2d09686888b4751f2424b96e5d85f84a850a4a2d445917294878544752dc13a1dd0f2564bc8f93508baa23a8d28a81a21bc978a14745498b2de09aa461ec2784e94a8b83451725c3b97e998252aca2e8a88b93e0bb050aee22e1ac5287f21c3ba66176c997e56c97a6e1330c14a4558bb20488a5a2420a54dd3322a47815d331334dc4f8670fe01ba3a3445f9450de4953308b9454cd9f03e97eb187325c1524f8949352fd2d052a2e8a85f91523d1f03f8974cc2f89e8971b4a588f8344970da99a8a26a9c89997e05f48d2d12311d4cd17129454b70c113716a5f87514a22a1822749f0de8b8671151dc0a524694ace478b743c93)
(br 142
(k 9 20 0x688a72949b8952b62dc2549798e09758cada4614eaf8689294fc1529793d17e5d818e5484d8a117e6085b8a9136214b924c9f8498fe2bc5d86084bcc115e2dc9f87b24622e4092a24a11f304a692a9c96218e1fc588c114e5581828b92e244478bb1720f626e608559a20b924a4988f0933452f16b2469f98e23e5ac8894e2a4444af05d11a0da25c9b97215d31cab93917c15e54a2e5b8a28499821455049b9551172222fc608da9f8574c71ec47d23075204b12748c91626e4189babe26cab87b11f1164b85f0de176438b493b0a91a230410d2123e5f9291629f85f87d1164789b9260b48bba326084dc8b4e417c9747c2744f0de15647845aae53855c458bf16213c9094e21d2f13f0b72a447c5393a578458b71522c21a254d192ba23eaf93708b2a49aa720aaa693f0815a45a425c5a47b1244644b1a91164986f0bf21c2d2af9ad29c21cb1097284c145ca54cc4640da9991f28a1cc2c49b08d1eca90a94e468854a4209605894e4aa72594aa8a90951545d98204088d0be4f9821825890a0469525887b2bc23426c5f92124c608bb2e423ea088f93309b24c27aa28da58863831cb11ecab8a716ead92105b95eb482a46d28427a2a49088d1b41dc932e45349491f2d218ead8a717c2b23d863ab61b4d10a90932e42ecb1242918638408b12145d8bf09527cc12744cc548c10bf06b2dc4f95b2ae1cc4288b89f2769b93a1332c4ae92159427c4e88f15e152116344b12dd1f064c22c732344293a634c08c10b74843aa520a927c1ccbf24c4f4578bf1725d8398c28b14e4b489c8214a69029e8b12ca4a4249822d64ccbb035863116b48d12aa1cc4693a1a2908a28d1574a72950f)
(k 10 24 0xc9049a564a88b94a508274a11c42fc31c97a9622e4fcc1aaa2aa9191f2c445c6396a25207745423c578b7152509690b88ee6484996a4e84f4359625745a9695044545889b2544085f88b1022c43386f09d2dca543c22a11f14e2dc6d13d43c50d15274534773244f8a904552f092a1e282979114fc25e8a9334ac22aae88147c9d14e588574b14fc928a6a1e4e49085516a4549d156090a1e21ea0895a3e27a8893a649351025c84ccb121e4bc4083b99229c54897045877324409724d49109d27a0bf0ee4e85f976205331524e4325151563a8156548648ee14e3695e21c4989f0af2fc9b0a685a92516e8a8b90f648cb126a30443cc925445415914e5792d2664e52f2e25045055b12618eb58c10c748c4896242825e44495a664f4bf05890e1cc1629f9672565f85f96729c4f93525e9b9390538494b114e52c5c8a92fcb48c112e978b712f1269593512f48d150bb55c25c59c2baaf8af26a5a8a69a2538b38ca1622d4b71674842d5152ae12157c5384f8af0e64fd1161c11134457d6127a5384f4a74848a99214e14e594bb92b11661d3317725c2a658d334d49c9212ae8c89784b8192bda5e3525dd5304bae220454c8aa6ab3897b0e53a6608a5b93f05784a9929992b2b29c82744985f11e0dc239a74cc7b13eb48152c784b2be2dd3327e58c5947325e29a9c89f4dd1f0266c48d25394d06889b27a918b723258853ace5944f423ea6a663448caee16eab8bba6e09b4cc13329d3d59c2fc9ea2a48cb985faee55d2f43ca551446804e8813042d5230b52c4465154cc3248aa4253a3e266ab854cb121c3b8115254c909d2041dc8d1151025894e1624597743c4780f6878589293049a88d24a4a8a11a22a45f93e0b531c4f416e5da424cd4d14d59c4bd5f0c955c2663693921e8f8a683e859c5bc5398e97ab22dc9996225e14e5a8773244651f26a8a95e11159cad91f0408454692d4b70ada5a22a17d330c74444085bae625a9582fa3e58821cab93a26c8788f91a22a3b99257a7e4dc11a498978bf2c49e9232ae4dc24c234b143c32e26cb11262469e95708d4bc1d48797e9982c4235152dc4d84895e2149ba3e10e5d89789312f2fc9182fc2fcb74fc9ea663244cd1f1234dc07b0f21a49331c22cb708b234648458459261f45fd331dd0f27412943c9798e22a5f93f10f47c5796a5c824c5382585549297e43a660ca4f829caf4844ad5726e9782bd5f0b530e09191569d892ce28a2ee8c8851822a88cb0e9988c9025f42155f1154842423044f5742353929c36e60a6e8f89188ca2a1169988aace266af8afa7255cb70555674cc9789192f25610c5795b4548fa7e0279262ba3449f4dc9985f0de2bc478b2813d9557c4549495b4bc12c2712f1a259427a7a17e468469b722c2ba9e93e5393f08a8d22664f4458d114e2049c95d0a92ba23ea2834af64e4b9b2a5884e9722524545391a0d12c49f2dd0f2953b)))
(br 136
(br 102
(k 10 19 0x1290a2976908c509705292949c8a93e24e9984dca50439274fc8b0ee0a549c1a51527a48c9f484295472dc12c4ac0f252829857a428a9452744845b8c22e63593f49c27e4ad331d4504c52a42a427d2109f14125690902152a381722749b85b8d6549352564a53f0fe24d332fc2ec5dc948bb2fc12c4393f24c374fc274872521e4508b50fe1dc1329b97627eaf8b72fd330bf2521262944ea66a380ea479765145a8a914a4a52734412e504454a928a28a6896e01b85712659cd127e06e95aee4ec24c1ac9d0a94ac2a42a49d14524c8b1154d44ac59093152368514d11562d44889d1fc25cbb2dc0d122c9f9530be2944e96e0ea958c52053309709593a9386109d4543695e09114d1b541286c6a4e56c5587f0a093b49d4504acc549c558bf61c2948aaf2136274615274945a4d11411a29b93e0af0bb27c6d0d62745f8930ae94d194b482a92927e9a86888b13a27c2a4af494116929764b8688830da2340d25d88d2044586893e16a23493294156b485a49d16e5494524e51d154851f05496e21c5f87704388126e5dc989351371025fa6605fa9a1dc5ba664c5290ab4549692724c1692ad1526e2fc9f15e0ea27a2dab293f08d26211a9e88b2945946512b4b53324a2d248c9f92d0ca90892a4e04f97116c49c2356d484771694cc4fc5b9160bf13ec384ad335c42649993f5ec26c9591f13e4fcab08d484a94549d04683d93a11a8a8a54cc23e2d92727c49c9116a62a2e16e23a235150ea27c504c515e2fc1521fcb71250a50f65483ba8e5049d18a18a4084f88e1732dcbb0a518a27d374fc4fc2a43696e51c47c9324eae84e8a297649c494a90ee1322d492a2a09d2dc6b12322a3f92915d282614814841dc564a195ecb8932464c42349b14a5cc9d0c61b44084e93e13616e3b8ea09995e1cc9d1362944989893e13a4097e1432bcb793713359cbb8989332deaf857a4e62a2e0752740be4e97e13a13e3d89f8da4c84e91a13e558a916a1250ea48c991562a4b713713e49ca53450f)
(br 98
(k 9 18 0x4cc2a4a727e0a91b2294af13e52c47c52caf4551726e23e0b094a539410fa4ac47c9b0949228b8949453649f12514e478b918d0418e62d2514a52a445c8114524a4f8d90b126a45c64a662d4af05d93e25a0eec696928a2045a95e4381525149f4d48a89d25a2d49981024893e8b877048a2e4388fa7e1029591693829d15282969712ce454a693d0fe22a4949f12d0312ac4f8d926e8b8295151291564d94e9884a515262a484549395e22c23ca92e4252a493727a9d82645889f14e54a8a26e26e514a093f2a51d43c23c4f84f8da2748e85384587b49c27c4c4a72644384b5310d24993d06923421e9988794e8e84c93a094a4e4f48ca8a21e989170a94cc2669f89f0fe2344c44694559569087a9a27c9193f544b10891265a92228e14749c8914e24e4f84fa2e47427ca29274fc1625488d22e3644e92514e9884f917454af11704891a2e24e93253443ca90932c457972145095912185330de2668b8b52bc399372acc7)
(k 10 23 0x55831c8b87f4fc3e91f21e2fc4f8aa95258824a54a8a1525549d93d0f24a50f5153f22e28627e8789fa661125b8b889995628e50cb127a1524cd3f1dc2ac1dc2353d0fe5886931d311170aa9694ec998c4a2e58a561175a51f034a862351727e4ac7724a26c131235872e25142e8452a42a47d14e2e20cab091f04695295889265270b69322352106123e1f45a48789298e58893a2e4f858834a4e5095e0691532869892914343c588b895663cbf96f27e12e0d4588ab26c8fa2e6489090f098a7e43c9384b92721e13350c9893d2565784697e06d2ba329335647745c16145c9e9451b449898898b32234991452769097913d28a30e98a660ca5545888d494264235211171a45f41a48d6040d446aa2ae98e15e1dc4b88f0fa24ca92e47085792b12b19749c9898e4944ad651232fc53890a6e57c4545784ecb71162bd3f0a92045385c92531627ea185fa624649b822a3295e548e131c26e32a4226e17e4b8a713649cd14cc0b74853f0bf3448aa7a05c8e14548c9653265dcb492513b4c55d26e2ec918b197f05ba86999731774dd3f05ba7ead85ca7a0a914e385151154f52143c0ea958958b09312da54a2a28a26e879a229d1f47445c2fc4f81a24fa8a2e50f2a24ac2a293a2e4e8a28b715143c2dc9ba661472c44b9372fc54d17126049aba53465302246ba843c9d1e443c8d2a20b70b743c9393a24c07b15ea28ca58893b1a5b44dc938af27646ad28f84fd0f172464bb2a40af49c5c8a726e9988b2f256c4f86880f64ea8a5a4a9089384514b90a909a93a3e112b285485c8a947c53aa214e2dc578bf13e5da4215d29a24e4e96e09f4dc9f9274c449c9fa8a6c8039a3e5f94b344938bb2d24e94926a4ac15e9385a5334dc11e2bc5da7e19ca492743c49826a8ca6615349d6912e30a9f8274b724ea289fa4616e4fd0f1192669ba3e5484acb293a2ec878a74851d05c84e9a2205212ba1a224a8ea1e2428b8688e14d422d511b29e848c9388f4cc45d6921e51405b9622aa8baba2343c93a5249a88f27c16e43c5d91623c558af17e24c448a708f325210b71170d65c88f92e51447816e9f91709a24c4b8ca4d44793e0b71c24588f15e24c538c94846d10f0b92dcd908f13f0961cc559631364b812e9a92116f4accd93f47ca384cc8ea3e919552dc1321f49294712e8f94b2aa5785844496e12b5c40345328a578b949c24217e26ca4a8a4ac91a3e2e45588f91e0ca5749f19c0ca2245c88d2dcb385fa8e2bc3648f13f1735744d8938bf194b393a2ac5145f849a422ac6743c08fad24cc8793a2acaf0de0711629896e1274fc9590f23e5c8234b9162262b097e27c70a2e54a2a5288f90f14e24a2fcd109b8a9aba9094b04e97e9f90f09d10f2c426e8784ea665f88f2a64d41a28794e0a92c4345531334d51f51423c2dc43c6713a4f5450879612dc8b08b29c43a2a13f2ba1b54526e274958a693734443c95a7aac94a17e22cb922e10e26651c2350f26e9d87308f17ebb96309d5649a8918a683a93a2351526a4998e2f64fd2d08f0a517214d11a47a4a5482425296e458534a3847a2a5052109b2a4a708fa2a17d2b05b92943d171174b41165b90e1b221c47829413a528ba4b4a3a4a4a49194e6884686d25a1f4a08a112614a28aa68a28fa4544894e0469a24549591e4382948f13651415d1f2822e43d95245d350969325144885b84ca2a4e8a7048a7e5889321e126494949230655344697211e2928a95f14e17d3531d2704a49293d1552d24cd1513d57c4b49ea1e9d82864cd1525a8787f08929d4512115d2744b44fd2b2324943d84fd4712d4544fc8aaba369492c4948a68aea2a9993514e9398e1251722c49a92d14e4f4c72ce8b91f2bcb5)))
(br 142
(k 10 24 0x5553d1314845d8a923e3449d2b64cc29cb0814d2923e8ee194b12626389f05395e8b82acaf484194549420af2a49b0af0c195b266588919266388f1312a424d212e4708588e128a27c4d8b93042444545d98209493730454a2e2ec26e58a7e408578bf14e4f4948e609b89a2c48a9172a4948ca27a2d6948730b74552115623c2c42ecbf2e4102232a297b22e08a4a4244ab11e1cd392ba27a23445a42538999526894a2ca45c3044a4ab0da5743994e23c45d3f08b82d98e588e10953042bc638558a211e52849a5a284a945429c8d2142bc27c5b81f45b8862ca7e22a0c227a8a98e22ab88731b44d87b0daae9232620d65751527a6acb905c96e2e55d2460da4998e1fc478bb22c2ba2a88520427e45422a638fa27e459624a8308588932465c9420ab1f4c107d294538e10b715d0f629c20d4331c498770f623caf1265945c93b09915626257a7e48c7089b4cc22a3b9760bf2dd1f05d0bf0b1234b98652dcab94a18e609521221769f81fcb108127d3911f4b418e9faba05f9629f8da2461564a8a92aa9889f8ab3041ec731c215d2ac9b09f24e2ba27c6094e23ca53442dc13e3da6e0ca2949fa52154988688539b1294329414f42dc9487b2544ec2ba6382e4992dc538e10a730450a864f51548415e0812bd2904096230449c9327c1825f8ae27a3585296eb983053d29c306a79212325ec2f95525a5741ad3f2ae4c56b14d27e2ba12d3727a99831d3d17e3563045c45d4c12c26853d27e9c94d0b95744e5791521334e498aca0d14e52150c12d60ccb96553cae93f26649ca68585734f416b2e4b13125e4508e112729e638a6a424c463c2aac7af6126c394f58453c1ec4195e62d73121090952554aca5e2ac61c4aa6214a27cc11c2bea868aa2e4e8a28bb1564dc4d8af14a18214549c558b08c24f9372ca1dcbc83b91f4fc1dd3312714e8a8b08a52bca909e94a30412217c4da52498571522ac26c6084e94a0ab4cc4292d2043053704091529424e529829484e849d2d4a403d5f5392c25285cd4f4dc9129c27c22a49d6b4a4204a51722ac585332bd1713f0af03e8b658a2a2040fa428994b422a589720fa0812ac5f2742c44c9522620de2e2498a229a27c998a90b926449902488214458ab5248a84895291829c8b11a1bc4184f48b962488ab13a1624f8a48d21569f8a91172e4c131cc508f0ea16e4984c9292820a927450cc51769b88a8b72823b85f9150ee9985d8de1411dc5baae0bb2dc9b88e9f8498c549c29213ea1932292b293126e55cae84f8b70ce4555b1151bc9e84aa8290808524cbf0ee948499722ac24cb715e25245405f2fc930ae49c5493e2ac13e2044a8865789ba661ac29e4fd151722049e93713e4a4b72740ae2949f15624c359333151713d04f53726249c9f2ec4d93323e0fe23c9909f1365281764e89514a5948f93e14a5084e91a6084f95213a5589386d0ee4dc9487f2dcd13350f)
(br 135
(br 138
(k 10 24 0x18a09545c949214c4255451294ec3f89491724e27ea288f27c49c8b8a92d4242538751262c45493f2745f831c5849d2645083898a22e524468524712541a53114294921058445d3114e1f44783d8710c26393a2eca4932314a903b93a1f42524696a56431c692dc5f4548ab06f4a4b283bab22849f1b2316274585170aca7e94894a4e2522746945ac564a3ac22ba9493a2865b8a745c2a4c54c49d816e4c4772ce2d4a393abe81523b8c54fc538b527aa282549992a3093b1dc3d80c29993128a4e90627c44827531112214a7a2e3d8f6328548e227cb585912a15d2545d0771cc449320ba5381549504f5312745382ab02a391a0574a4a8e184772543186722e1cc4f8892dc12a13a99ab215cbe8a704193a4f493a8e23415cb71f453ca194527e60c28a3d93f14520d331452b24fc9493325ead8a19494ec4a420d255ac264254832dcb509891a15d5c41dc9688d5343e8832544f98a6396226205cc9d5c5312a21c48d16216255869324af09d094a421446c85852122e52453c551820de9481bcc72a49309b4c48d0a4a526289488ba62514ab12556414d0fa3689308a116178a2850d5d1554f55914d4fc5352514d6240541eafa4e84e90a15524a4a91a11a29e92a526385783298e2b24949893a16e255291872fd1704998e6296211e31c5f9592d42a24c4ae8b52c24a412f545592622c517274a484e91a18e6283083e962234952424c8458262c395929e67453c8b12626c9d25e2d42c49545c479925c88b84a8b98aa95b4c49f2c2342304b897d14958438a9a24e2d4988a924a9091a1174a47503b84f93a8b921121254525611424c8a4817345ca90da23c4fa6216aa49810510e2b888b9424c8a4a9a22e3aab2668a389f05596f17e1525c89f28aa492f252b389489d07911c4f4938b2ace478a397e24e4589286727d210a914504b5944693d14d5845584fa462e5210a9564514b12525b823ca901f09f4f45844591a152558b909f4a4b70ac952b3a7e12a2ac49c9d9165382ac2c42c5474c42a5332bc2ac4999a49c2549985893a27cb709d2665256f06313e2aca712f12f27c53c314588731562542da6213e5b91a12a2581cc4329251c538632bd2904594f2c4b904d87b4c4a78b715e27c668732525fa2e528e1)
(k 10 23 0x126639722c42e490922246a282fcb912715b2646488929a2ac8f0fe3d8224c724212731ca29215346495e16216e3068ba9e15e4685cac626d3f0d924e09d2a4b728a11e9782ec8f96b49cb284f8ce365211214dc9489b9291c257c979234fc16e9f82ed310a95152151c5144648f1564a4192908e116248c949165385586f15223c274bf0b112929c5588f08f14e4e89b93ea28ae92927a5b8978c949cd10595312d25395113e2a25886c84aaba6ad2927a13e9396f1c2162364b945ca50a491945c478d12ba08ba9a5254f2bc4f53f018ead9624fc649172bc91a4a0a748c4989915e4d8589272ca534a08d119222d4513f4ec11a4fd3b484344224ad93f2c424e9291a1d47d4b403686116a63a9a294a0aba04ca8a4f8b927649c574a702f94e13a98848c992e424e9e8b916a4b4b10b91cc5582246f16a29c5895e63a5228a5484c4a6a325249b857860a522626492224eb687d13115d060ae65f49f11262ca394a9393f1312bd290a7266559370931324a4c712312915e5bc99a4ebb898ada122127304aea5214e06d2749f2949189b26ea7898894a4e5052d0fa9e8919728b850427c4491705d4fcb10894a445ca51925792308f15215657972049aba45ca485794a2ba2949f15d2922948d5344c8a6a82325270b113622e538156d489d2bc5c9372a426c9493713a4f88f18e16248c2ba5891a11a2ba638d928aa68639712642929691713f5154109d4a464a9e14a14a468b112724ca384e49f5c427d4d165162548b28578b95349498e0ee64ae698a4a6280734dcbb26448d451561762464f93a13a528a28c52664f4b392f0ee51c5ca7e1414dd4d13f28a18a54a920b92bc18b27c3ba7a51cb793a8b8e108d25a0de9e85fa4a0ee2389e92525a9b8528891420ae5f87708913e4d93302242b93e929330811834c53d2bc27a4946293e4cc5c53724c27e534af18248c9992d26e4a89f84e8469269894112d3169196e8b81725f86f0628bb97e498ab15e4fa2e23c5b87f23e2ec314498b71323ba9227e26e25a3b92324e4f84e82b8328772749f0d613a5d89e91729213e5d8ea0f62949b2fc27c4f4bb05b264a10a12ae51c5f8fe05254526e554bb14a4f84f9362245081dd494b44b43a91a1765147f3044dc4196a0ee5582442449f2241cca52465b9a29484a93b2aa28ea692728a22e574688304d116a654ae84093a2e68ba5224aa0a7a1651322d4a51c21fc2f86d2525041fcc105a94a4a46889d9c2165254691475045048113e44a3e12a2641324aa52095264d127a1321a86516a24e9284f94a384bb484cd))
(k 8 23 0x36ad24a44f52329c29d2747c29c970a723c4381689ba4654c1a28fa622469f9652dca517209724e29c4bd312941624dca553c4fa2e31d25014e93a4a12548c575694c51f0a792729517131252638b9314d9029429a5294e2d4225170488a50ea184a793e9384dca294a9a98a25c588c716e21cd902745889711e9389b18e6c94725e92a3216e5148b84d45153d26224c5d93f15313a5151f29422e5295b0fe24c8c8bb13a4a8c911a51d25276909330b905888711e27c21cb91564a4a54c42a62e43987d2328f88711a5b8e12762324d8af17e31c4e92745496816e254a993a4dd212de51ccd)))))
(br 108
(k 4 13 0x27ca749c3d887384a9a1a45c88925246474558b7)
(br 112
(br 134
(br 93
(k 10 21 0x1be9b94323617e9f96723a4989714e2bc37817c8d9292fc6f93e5ac8990f24e0cd5dc579130870960da12e908a523612caf0ad1fc8789e8875ad3712929a43cb7887887a52b58b3b361212ee4fb1e07927c9491e26a5784ba3a938dd2dc25c2ceac90e2b2968a926e16711954ca4a3653422ca92dc2dc2952d17a0be4b45791310e4e8c127c2745b8c126e6485794e2ce2e6cd92d15229c4756b08712e292bb88b05f10e22c539492323184fa62534b749c30412243a364b41e48d15a2a4bf4b4539b32ee59c3793f2de55ca5927014e3795e908c192d21c9382749690e0af2923292515a90b66242a98379574fc33027ca723a1043688304e25d275ac14e1164e88349c6309f1524841e49f49c4397b2ae24ea5854c5f10e908ae92d152bb94a242294af13724e464b789129655c971195346e96e14e0cc374b726e15c2dc5345b8662eea0b660ca1ba5b85f0a491659c2945f49cab8a70de1cc3f93f18c2dc579670af15c53b0687836821ca509e65c4f967121534b721e55c9b8d992e15259c57a4e8dab614a29ab497b10f137294a90a552c4382dca9244598dd12e1fc1271495d49ba1e52cae93e1bcc10294a727c4b86f10e9f85389fa4e4dc27c6e96e3042fc634b70a510e1bc4f95e4884b88d1fc16643b3613e504458608dd2e62fd4927e87a5a13a1bc5b85f9732b210e15257ace4dc2fc6346549ca50b72f42dcd11ba0a52dcad48529025a528b32bca703c94e14e8998315e4f8830fe25c2743e8a7286234c189705394a55c5a4b31820a715255caf4fc4fd9f1bc4b18309f9574b4b98960663e859ca550c8709f06f0d98b793e528a929a22c3329c60c8712e4fcbf15b0be13eb38a72ae13e61cab84392e10ea28572fc8e99f54c32421c27c378af2262262f8870cc1022a494866b38b389615e27ccf88b54ca50bd1b767c8e94d10206cbb92e5ba669783a8cd066ad60daa5a32232248669195140f2b5ab211925e5854511916266922296a48a28b49220a1294284d8852959444ba99a6245c56911a3c8368b48922d2ae93a8d8514192ba15e27c9d0a516c2fd8f02746d27c5284597e29d3f26e15e5995209f12617e52a4e0962325252725c2044f94e6082cd6f0a71532bca518225c4bc294a927c2a4aaab20af244548c11591b427c43a8a9f8668548ea33652971524694bf4b410e10e29652a4e4f87526a13cc785287526a9786f059c98a8a368b32bc5b99204f9829f821c9f1724b95704995a234bf1432bc50d1314917210e2484dd451372b45149d1455a46d1456cc0eabbae216e218b48a21792fcc146c24e4f85895e29c2b4b39430af0bcbf43c24e19a578f22a45c9660872625784b93e09721cbf21e0bf305690a92cd2d5444dca993f2860388596346351916b5a44dc3d0b5a5e5a4898a69691d2446755112f052a5e488dd2a44bc4885792e4dd7b0c596b5a44909688894a20c912ca214294aa8b65ec9298213f4bcbd93724e3750f4a517)
(br 148
(k 10 24 0x9d9132dd2f2a257c9a8af14b0b727659d6d22616ebb8bba963752d17730a8ba5e25e609512beaa85499205ba5e29628652d2f2bc6e88b982545554dc25e25eb496e21ca69512863051d05bb1a226137474529112bc2dd3b2ce57d4b1ba9088ba7e14d5542045b935097ac22dcb5824aea5bc1245ac24a5e3048989527c45c9796b2b456cb293531e0dcb591720d550b72be99ad208715527caf0c65ac8b946057a964ecb589f2b52104f8b094a5dcb708713e2dccd95e304910bb99b56c4854d2760f69f84794a14a8b8c13244bc648871331213460ca4fab615b2a423c4f89157cb32dc60917475271be09893f1ec49d4d5d449c9f15e37460c27d6b1754eca322e14a11e3d823c3f88b854ac23d8204a114a4285dcc68851ecad57422c22c7b4b4b700b85b90a3d8ae94a4f93f0951a26e83749f09f4dcb39170fe60a5e2ba49c57c2fa662629d898899a9a3b8b0ace2ba30a9785b95a9b81fd3b25e54429aae8a526e5b8731492a4b785ba4eb5a260e63752143c4848e96f31a45c5f84884894d2fc4788b98d23a25c9b88f29a21cc793b28c56c2fd6b276294c6a42938909174fc2b69087f0a345cc904394d31e50d2709f17ebb95327e998a99be18217a2dda52ce2844ecbf1270bf4eca313b27e4dd2143c9309388c82bd6926697a5a25415a93895484a50a5534a882b51725c30a2924cc56a5a2746f93f33a09ca52622cd8d0a4a5e05525e57c9106e28d270bf3169985fa4214a5244bc4a97e25e908df63422e4bd5527e37d9b30424e45cad1262444a89896e22e4695209714a1172949384cc244af2952f09325c4687f15296aaa4fc7514225e3048b82665993a2349088515a22e1264f98293a3a04998214a2543c85b1664d49f1310953045995221d2713b1854bd211331665b8df3242d64089891a2941929882324a8964843c8bf1166081e4bf12a484a518b05522cad0a494a5ac648a4a2e4d46327c2bc13e4a98225e568978952ba8c8de34a2fcaf8a915a4984a85f91312a1e45ad21294b743ca712712e24e3744b95f10e578a71be2fc2c2090ad69d94e8796710e25c5789d80b6b588b57c4394e13ab0890a869385282595f1166097e15e43c5f8ea37c9f026a9997e59c5793ea9ac609d49c9f89f8c69331271829f87f27d630c10a515f304998a349c6e8182b094349c5f9171ba1fd5155449c24e4fac615a4e8a913b24e5ac5b93725e45c910af1ba4184f96366c4bc15e524910af28ca50fe15e3d83f9820a52443f97e13a6e897a66aaa5a0b09252869996e304304bf0b74bc8ba3a13f2fc5b849d6b09b92f49ca194d5549f14329a4bc8304f8bf49c49d370bf4fc2fd632b415225e4dc7b0be5b8af17e24e60a3a9085042dd3756c4cc9ba9a1066e93104fa4e6093f0a529c8b84985cc7b0a92949f17745c2542a4a52dc235311ba04b49c5f93709f1dc3f9822aa12a2945186f1261fc11c939af0ee4fab615f49d4d09514a9b896a2e17c9f93112d3740ee4dc9f22e6083e2ba3049885f29da50aa92d4ec9f96714e23293896aea4dcaf84e93f2ce4cc939375444dc4b43749d2ee4fd3b15b49c5f8a90a529d6b13745c0ae15a5393325a4f89fa2e0a71bc9285d5d4c105393e90b160bf13e5446ea5a13a5b8a73321e4a143cb1)
(br 153
(k 10 24 0x27821e4594a4f8df26e4c43042ce21e4f88b2952f1be2ccab93126ec184fc4fd0f29a324608ad4bc6f93724e258464a195e25e5f90e24e0c193e1984b222528514a553412cb32dc19c21e5b9164fc0f26085f0572dc3f8974bc218b08cd27a4bc4b03348c8c112c9e82f13e27e87a5e378a304fa6225c5297e9d814a334548ad4fcbf16615cab84b1922325a4b726ea982a50f14b11d4845193e464989691725dc4ecad1421455dcb749cbf0bf2943f829a4f9824c42b69da1e5388715b05f93ebb92e1b70a68b0a7a9395f2624b49f31e19a92a764456f17721e1c48894110eb384385f55c02f2fc908c936e69caba765dc43a7e4dc27c9b8ad2e23249a91d54c2fca49be4985284f29a29c3045342b42a4c91ec9895e0538a95849f2941ec4f90e0f69aa4e161083087474294464d112a4f8ad4bcaf25c08723a97859b1e3241d8772bd571262be534bb85fcaf1265bc44c9f5842bd43053166226a6885149152324aaac20811ec5794d226568ad8a94f43123d96526a8c840856b3e2862a51d0964b84f48caaa18d15aad935604554c094d0dc56c9db2e44da10910a92324f8b929460c09e1524f8064edc311d15c27d6f0c691329a278b92b4534c95dc22c14a3aaaa27a12e5491927c204ad0b2aba484a29922420f629ca947421c9391d1925ead2979312dc09e2544eca30c926a4bd1327c1825249695127ca0ace1fc13c232161535972d22bc93845afe97842a263d844d754c41ec56c773341724587919a5296e0ee2b4214c129d0f07509527c648ad14e2ce5dd0f1269f813c578a0a1ebb9274dc4642aaae85b9694b5610b752c5854d14d4dc56c8d262304bb896a6a15a21d3f0598548be5b94e24d530c92266f93a0b329aa88cd09f09f166b08bf0bf3045853f26224e2e4a4a9a13f0f65faae9d94130624e27649cbf91d2a42dcb957c07b1614c4584a52ea5b8af4ec4ed411824fc2a45349329c2dcad8939825348e93e59c29ca6a6a0a529a5b896a6a15b2dc5785494d2ba4f99512a3b82c2ae92d2dc9ab3a34ac484ed6127ebf89d94d5d413e3b8c195e8daee8788c85493b06f12c5994e14eab85291921c27c378f6052a5a2a4ba93e14a5690f04d24a2829d93d12d19a8cab633e9088ca3a534b70b895b2dc878ab8963054911d11b4b43594d15a9aa5e0af2ae2b60b2a491915a5ba5e504499352a216e8eaa60a0aee5b9274dcb1)
(k 10 20 0x4dc4d54909f5645c85b9554842762c94958c4dc5c95a4742bc5b93752c4c42b4b71828d89697e17e5548ba7e10e15eaa8274a30a32a46093e0a728d9f0b727645c498a717eab892858c9f1823c9711521734d55515f15b14e46d35276585492442fcad0abab650c2cc60a762bca6a3a0ad92a5253b4852715f27e50c2a49393a16e548a7242db86312163c29d3f2f29d82dc1b0dd24c57c44c90a76a489da7e1529b93e0a72a49d8939253753509f16ea094d08e931135534b717e5c84f8930934fc24a54a621529a89696e2e517012c930428ee1d46eaf24f86e95e29c374b70852fc5c8f22624fc244dd29a24e2a5350a91ba504ad94d15a5b83f95b4b4255175650f0b989710e5ed2f29624e3245693715ca98c2a364842445691907511d5dc574c916154c56a3657c5a42bc4b8549668e8932de0ad8f6b889323a4885bcaf2b42629791d26a6494d49c474d19410af26e23d4b484b719713525a9789389ba4246c9a82b9351221fc93a5e0a91928dac25b93e1a312e55c3f89113e26a43a5e9f84985a5610aaade549311269382bd1d52465c4996f4642961e51b26a2a48c93e0ad12657cb296b13e4d5272929f84189f83596f3062e6b4aaa5788985714624c9f0af14527d494b428cb789a8ae2bc0d65790e1dc4d4b7325170609772d28b8274a5182122669570c14fd1902dd2f5846095248418214a8ca5a14ab89592b44bc54a6e58c8e8c908d0af1192c2978c111aaa96304bd49244b198d15a52c9f08c9822cd1d0b725e27ca912f16e4854d0b31822bc28d1d0a54bcc91491924748711d27e5445449f0cd4bd3504eaaa16b5543351d095305192a2169474a9060a32294ad1714c45c457ab225e0912948c9695c5491451824fc2f84a9352a42b91d15e26223ab58c14bcc945d2729c24e14a968b2982b891d0a519a19a13a4f9630bf2b42b48b8652452d09393e608c6a368c85946255526296ab225a9b824496aaa5349a9634fc25e15e2ae5ba4e305550911464f832a3a1828d95226a1222ea574c4aaa938aea321465489dac63c88e89d88e8795aca4a4e534a993f282909620484a757c9f37d3d))))
(br 142
(br 78
(k 10 21 0x29a4c4d111b4852f1332a45995e25e9b897a3e49c25a1a247d1124e3d8771be2b84bc8f1332bc8fa1e25237c6309893537c43897058aa657d1f152484939260df182524a988724c548b325ea38a712f12f344129444a2929236544d14bcaf2264b89793d2669b84d53129aa384a97a25ea48a492f2a609e2269a89306657c4a95316299a3e2229089a94e17a29c5c48d9a24d49095f49c1a29b8254d107b25e444bd14f51d3105daa21dc8fa6a03eaee1c53117c0a917aa3a6236894a42232484c112126e29c3e8a2aba2b54d43c9f14516d484a488784982e53325a49c3b8a7894a5e8caba54c9e8a6a3e5e84a50f4847b11126e9a8a988881423da6655ca59534bc9b9454d49c94904fa269082a6358a913e26a25a5e24d1b09f49c12d54c4bcb90cd63cbd27227d1925c4cc5550f1332364a88791f2a61b4a910f27a9088d93d23229ca791f0bb07b47d0f28e9aa6227a0bd26a8f897a668c93912a12f4b513145226a48ae9354dc2a2a493d09754c0c644cbb93513e9787751c99a360950fa2a4aaa924d499a4e1354f45895125249d212ccb712f15e2dc2cc9f0bb024e5d84a6ad6914f46c4bca7aee4b809353c97094a196e2360ae598b4a4232e46c548c95dcaf4f405b966b497f2be9389f25a538498b31ec8781f41549f23214b27c950c92d697a7a6084649f16e5888c8979432ea4e45796b1194b54524217d2bcc794f2cc2055f0b31192ec4a87b1264f85994e12607329c9095a1dc1d453b3e4dcaa9132324bc9f2544844a949232a78498a72324b8938be2e4c10a72322e50f052c2b4495a49089525c5389f2be2bc3d90f2dd29169093b3e44c2c287913096538571726098f0aaa4e44d7f08993e2cd5f16e21c67c97046cb327c2549710ea7a8e2a62a6b49130b34bc0f64b97d5dc29cc147c214254baa521554bc2144bd295444a5750a951c66a1e176161152a896506d2ec66a1e9a85885892a9c84aa4211b53c3b94714e4d4aaa7a0a321458a5a0b72151f4c517)
(k 10 26 0x12624a12e3794d1824ccad95328e090a9a4d49914d4644dc8d92e4e45496e0df4cca892717e43c4842fc9745c930d10f613725d171d44dc1249891929a304bb1371fd3d0af11712e3793728e5995a09aa422429c8c10418d2272498a11162b83051b1422c82cd1b264244368ca569192922a42364d43d95a4289684dc9511621c518934844b5171665c86f91a0a892a1828b8d12b49e8af16621c732c40912dc4f89512721e20498a6a1cc4d45f93d51428aa5a2e12a56ca697125a3041b4d11172a4b92b42a48c9170b10ad2fc5c88b90a2345492f4b437c9554ca4a3e06faa62328f8931521525dc2fc4f98227a13e27a5f9820bb53c57aee8d85f8bb92e968548bb43c2fd1f0952c425c7b08521e988549668b95a0b722e2aa6083292e27aa286b0b712e37c7f09316e304bb2b5212929480e4bf0b48912fd512ea2a428a4a8a32422fd330a90f62688da7a06d48410a5c839a32968a909f37cb10378f610a234bf25c9e8a314248456ca91221c4162568a115456d25262254930ad8f626825c8512d2c49892115d290bc8968df25c388b910e2a446ca312a498ea13e59810a26e08551c45a52588ae15a2c4909492322488f27c6f8973044a46f846d17094a2e2b8731524bc938650a929213e4c44aa52878b92c49e89096e0df2c4870b924e45c9710f24e37d1f0a49173045c8b712e3a8c20bf09737c51c588da1ec2fc9baa612e17e9391b2422c51724c608d622e1252a49091f10445c27d2121e2784b54f1ac21e4f93d12e49c9091e37c4c45989721c1ac25d211212b44a52d1420664893108f1425496e1be4a45488c87d2361ccc12c4bb2f4037a5260860a764d42a44a92e25ea98b70cf8ab8aba4213890a960754b4515196bc47d773042622629b8a2878459211324b8b48589af27a0e23257712e494c149d172b4a485f1665384d49996e2921a25b97b0d15c42f69b887a629a92113745c931170a9232999392421266faa616e1374cc934f424c2b88f0a93045148c88f12511e22e8c96e1422b96615223e8b93d16612a438e6538a9847d3713b43c57a2e2726f8599172dcb10df0ee16e5885b8c64f45986f90e54c43d1725e8d8aa91727a22c4e4598bd11a2bc5886d344125310598ca1243693517a9282cc4ba2e50898824c1c4ad106204359a222c46c8f24a07145ca125c4d4a6a423049901c45889918223c754b49e8a2a4e4cd192eccd))
(br 136
(k 10 24 0x8993b044c518af2749f3442ecc91212e40bb44c9f2940ee27d3b18c2943e8751763789990e17627c930b917ea382241669b83997630832a8a2e52108c9212cc4f90f17628a9984fa524881ccb31b42528b89f3042ec4484f93328e23c2bc3393743c4b91a1335c4a38c92522ed3d0bb4b4a949427c8783995222e4dc12617e225171cc14a2cc368ae2a41fc648ca9b89b82c95253a3e11a4dcbb0af4cd21048a1e21e54a520af4844983049722c3f97209f14743c8913b27426a9da6e2760f64cc2245549c92e29d292bc2422a4a72fd2f09728e5d85f9211a24989f8bf2c22a4448234a70ae5bc8d8de1762444495e0a71bc970c588d0c115ca71462cc6849710614b4844895e948578911ec1bc2653f21e498978af14b09928a57a7a4e82ec5f8ea14b2ed3524a12e3044694ea88378608970e25f89d146a385f9770572bc12c9309d4ec4f45186d44c4a457aa251c9f45d2d04ed374844881165d8b314e9785d8544bb54c5389aa664f49da422428996f09e8d644c98a2e1514d468a1e0fea3a5a14a2089689da422768f97e5b95a13d13d4bcbb9252dc4684b8c12d24d4a283044693325ca38ca28a9f8911772268d83188b23c26a54a1e4f80dd3714b1212a49a96e1cc4d50f1be3d8608ba92e64cb4a2e25e5d4a58bf2261e4122969551551843c8a9294554528a90f232825c5692248454a8a0df4b44fa9a12d2365b8ba8a3a8a13e6492114b2deaaa2e1213042dc8ba8a8fa7a08d93e8f88d97e4b4998549210e687a6a1372a4438970a92dc8b8c127e92a5227e324a385fa1e21e5b8a988b9532dc484df0ad07b244bf06f97ebb85f91a8f81828f8c911a9993f22e9e85181e4df14621c8ba8e23e5684897e22eaa84691713b37c5ba1e9485190f0a312143d3b17745c244bf0bb92145d3d0a310f22e908be27a0a917c24a4f49485234456a76908bf2368f93e498aa91f04ec9728e9e89da4246425a4487123e2369a92145c5dc9a91f2364ccae9a24f88f11323e21c38e5dd3528e1454f51f4cc9b955094a5e1229e9474b447cb4a2e13d09747c8925e525212dc2dc519670b74d44dd2123e8785191325a2268f9be4e84f48722609d21c2369e89610e9089493744c9f0899210c1294aa93e26aa2a3e25e9983c85f43c27c43d2949427ca391e09d54c9093718b26e5dd1b11f4942b92d08993e8b84e84eb3e0be11e4dd7708746c8912d33e4b9130874c52f21e5b8439be5d97a12f22e12112f2329a9452dc2bc4c89745cad0ad58c10e97a8e13317a4852f22e488439064e86897e16e2a45f89fa6a2bc6887f43c45c4cc28d174e4bf85bac622e5249f8bf51c22c2c95a22e4cd3503296e06545c8d12654817ca943c4948789e95a9094e2a611624c5389d14926a2f4910d129a4f492a4246c3453921e5b85b89f9522cd470a3aca3794717e304538b71322049f88b152498910ea1265696314709343c9d02b92637aee17a468bb86f27a46c928b4939484a3a5e2724d49e92545d1f04843a92e4c412e2b95a2749284094a5b8630de2cc9f84084d42dd4525c8f88b11e2345089d262688439669783b94e2fc2dd0f03a96e4988f85dcb74bc928b312621c0e25b94a2345097a0468791428d95123e5a54513d1664fd352321662329ea5a0ea6093111b15415c5f8508968ae23498a7a0e68c92123e5284c92126e92839a1e8b976668c481fc518b715d2bca493a544688b30ad4e45e84f94930529096a7a27a8b93513d24c4a4d11172245ea360cd2dca38bd47cdd)
(br 110
(k 0 0 0x0)
(br 140
(k 10 21 0x43c27c27c999294ecaea7e16e5984f92917210a25246c5b13a47ca389734427c2d82cca68b65baa65ec25c2a65991b27c754bc1a225c226369772dc538914bc47d2715351d7102dcbb14f2968fa5e534c994548427ac9854c9e858ad65859329464c9d0b117e4bc852aa14614643d934a425d470328b72742443994a16e2fc8107313a2046890a2d8304810e62e4598bb9a10b15a45ad3f1824e8428519021b4a51d42ca5dc6097e14e5184f8cc95e29c5f8990a33442ec6d5ac1025fafe1a2ba85553d484b0a8a8b81728b8a729a22e2dcb351c2cd2108f1762a6398b12369e8a9824c732ec0734fd5316e4bc5989f4f48d95a1214bd3308798245d2906d12d45c46d4d08d887a5223636a7e5690a9283691b25251c42818d5d4a3a2e44cad9330bb47d2d09d4e447d1b0a9a7e0af2dd1f48412e22e5d89114f51c16c59a669684b4af4842dc5f8972e52f0ae8515474fc9887a13a2791f12f1cc9c92143c23e4a413f2748908925c5293e13aad84e89714a688b28d16ec2fc4ec5ba1eb185651f21e4bcc9a9a96895214ad4d445c29245c890479825da1e27e9982ec99a1e4bd5d16222e9086349d93f5144fd5316214b27c978609451892744fd4b27c3dad655c92825c4393a97a2e25e4845754523c4a4b149c13a514b71828f82865ba5e9984a5452665f827d532d24bc594a2aba2fc90a369e8998d2a3e12648847c2dc8f92642a1e23e5d94b02150f2d625c9f2764bc438998bb93d4bcc089ead252cb727451d170bf23e23e4b89797623e4f855d1f45c87a429a89794708328e27a13aa393e2b4494978a2a5213ea39765fc24c908bb09f13c4846b47c0b6b09628b88f12f0472c444c588932769386709d9291292ec2ea8e3b84ed474ccab85185728e8b92123e8789f851c2b51724c2452f47c4d422e24c8910e4287b0d62da13eaa8ad08728e24c9108758ca510f22e1ac438ae94811b27c8509f12e248389262aab096d0892b52927a15411438a3e23e368ea15324c5089f12546c082429725897e1330a69128792f15310f14d2fc9ea9220c914a49086d0970914bc2445fa9648406e448da12293a3e25e2141b4a514214a8b89792227cbb0428712ec4cc7b0961121c49108751c1169791343c2ec5c84b04f43c5702f89e4f83289e87510a47c99b122293a5ba5a5e816b2764789329ea093f4f416e2ecae93f23c588d129ea3810e9e95e1eca38ab8a38a98a38bd49c9d1763456f09d25ab081664e8bd04aa8eaba7a10a4d4529768d9212dd2f0bb2fc10a2c4732820bb8af1ec5c45c52d4bca0935274155274b8a4e24e2b947272be85147b484504bb0912c42c415a58ae2286494bb17b5dcab9470b10e69c94554d3d45c15b2ec9f84ea2ea093b0bb4bcbb87b1628784d4b70af0f60a492d2755b04e89a9a82755b1942bd7724a5b8598de43d2f13f24ea28499532fd3308f08d97e09fa3643d4724227445a8254c58854d2129c9315e0b1b1e2aea992f48422411e45883294224225530b24b8a68a9a5e3297a0c628e20c3197a8d83a8a6a8a29a4c51b14a6896e149185534968a98a4ade9784e9214d451c4189746cb715e598ab82ae29c7315e2dd2d54c54c2bcbb0bd51cc69550d2505450b105f54d3f1454e51747ccd)
(k 10 30 0x9a81834d53b4dc2cc5244093e4dd332d629c4cc26a4fa769e86f1352ed1312617a59c27caca6e948948369311124f84fa923454713321ca989e85ac9f85c8b10a711329e534b74a45b53b43ca9825e5d8ca02ed2f29459a9e5a4c485db26326c597527e0a9555372269483046555c9886356b296594b8894aaa252304a54f5172b52d127091064a9e4bc9fa5225e16e9a89fa7a06525c529352620a55153d0e63797626a25213a60a7a043a7a328a526a1f49897606513f5145da7a4dd431354bc514968ae4f8ba82ba7a4b4b145c2c4df15108915524ca69634a4bf2b611256c45c9f94d27626e97a52065554b109d0ca2ca948569622fd3543cbd1374cd210c594505e85e9823285f8bd24e588a595f27217e2be4f8bc859b12568468ae2543da8a28a0b42b49f94ea98295372c40dea297a9e8578bd2e51712f56c89a42226999471474a52504e9262765e9531664fc09f83295e4c454c9d85382f25959f5f49a95226a5fa7e2e2499550a21eca593b1122eca94dc2a4af16639812c378e66091345cad04689317619cbf0fe0549268b92e4bc2a4af16e2ccb911e9290f02b4538af1521ac2a48904b2ec54c54ca71121765f8e617e4ed310730a593f194af0a712e2b93b4dd174944088f0b7056a4a5f9721728794a27422e4ed3d13b4d44ed2502249aa2637cad1065c85d9575140e69289faaaa989a93b4bc09f5345052557d0f2f521017e9ea9a37cbd2c24e492a52061428a5b85b88a2a6226b28ca2d252aae8ba4225e262a993d2c251559153504ad13e12f1a25689313e2dca49612a69a93929a15545d29089825d172eca692f2aa9089f2525c4b197a0398a2a925641cc9b822c731122bd530930c1194a92b42942b53f1665c827d452f5174842952f16e23ca6a4a5dc879474b51f057c1769aa6e13a4e51f2dc28a3446512d2b42c535065067162a984fca74dc408a98a28a5aa64482b9324d4bb13506b2bc5393f04495e524bb14555c19456a7217c4893a9e85784e45b541312c28505393042bebdafe2ca9893f514a984f51302044b0c624cbb0af26253d392fea286896d19b2ed5355c22652cac93f4e4969354dd1f45cada4213b2dd330224a48b70e624c568991410c10732b5550732ec9c844a6e15a578b71392aa2ba3e23e0af47d372c42ec112328a91535c54526e2a69ca7a8ba4223c99a4a2421264fcbd9672ee4b492a3e45d0f0b151ccd04f8b727e25412d27d1f21e5e84b4668a9a4a19a4e4b32dc6f8a2a6e012d254dd5f12e4fa8213f1bea984f93d4944f4948df5358f15312917a5b865d4143c6f8bfa6ec189b8df21e27427eb38ee25cc389484495305d8cd57cad17a8f8bf1714dcb711f24c39a6a0df25259c578b754c2f53721c2b42249717e25453c524534d10bb614cd2625b866cb72a65e825a6688f53c9b8c628a224528d127c5b4504cd4d439898856c892724cc4a99a2e49490e9780928ca5d97a2344e8af29ea88524b326e15a929352ca4c52d12a13524a4989a93e2bc5b96212d2b4689492942e2929311252b45149d0b14d44a99a0c128a5c4a51752ca28a96a5214a224cd0bd09497a5c489126176968ca08610e5a4c2a963342b4af274304334a52725883349d2524a89fa6a0bf6149f8b118292a7a8ba4251d1b))))))
(br 91
(k 0 0 0x0)
(br 111
(br 100
(br 139
(br 137
(k 9 18 0xb10de27c32835aea1024e9490af10e2f8428ae08127c204b1065c7d10a2f49f10c2f81f4aa8a12c417c6b15a4e8568a113a5ca4602b962918b90812248e9491442464dc3793b0c627443850c9b83f13a2bb06459492de2e62b4a493e528971110bd18332e2b93a13a5d81f45709f484a48bb17a9b83481f4570ba21c9f162b784d84f89b23a2bc9d28a1235145f18325c8102b92312ebb89f977474294b10c65c98a2ee14a15aa09160a54dc4893e2de15d450bf9165c815c5317725c438ad0689111f44382891132e5793e177142468d607712e5c83693e13e57846a8a13e56ae20af15c5686b504504568b94649d197045887275450de13a5789b09d5bc2fe1bc319160c51ac872de26c579720ae29457a6e14605728d230458d62bc9d137172a6831a7e3b814cb084489d5bc8c88715c15d4507d10a1e4578ae2444d9194dcab94327ec193e5881ad4d01ac9d1420fa21c9f65c3124f88a07727caf48c11ca52ed3d0628a128c1dc4f8b10b12ec50a9a13a2c45d95e2d627cdb89da7e1dc13826c4fa9a258328a69023791207d1b45c8b595e2d6588ae0bb27c5884490e274a50810ad4344d42841a242972bb8ad1362bc2f4a52742fe438c54fc2825dc9d1d4534504c527e4492e998172a28532745186316214a0c514a19d3948c0fa4e82a8868652b4224b929463062a464b91603592e2b95e07d2b41a24e8a32e44345e8693144b17626c1b426c8908115a4b8448ca0b21944ec9b0ae28c5789729425d0d1bd1f)
(k 10 25 0x8b020a5a25a4d95517aa9867c8b48c23422c25291a86484b12e6147073246524c2ae227234916555531532f52508b14c0ae1dc690a69b84951f2ac242aa953097136629020a512e379371792c24fca894926a5ccaa94317c48c872eea585d84689b2c426c2249714616a55a3e688558919021565ea6609e9471764ccd6a86c285884fcb1096a1825d5d087535233142de918b52f65ccb5887a66c48ce95728692858aaa8c8918bb12e2944f44f494aa6624c522a8682743298a2b444418a27487504bd087256588314588be3180fa33ea18baa564d4b12924585e90e399372ee17a1462f4588be8f85052b1b44f43284b038a5228458a562749f051ac201f98a12ebba222ed3d2b213d21d490874ac2c2cfa820e256a1a32e1974653d0a113d344a09474949b82e8d147c47c6889ca2a17b37648d770ac9612aa545332be51d89123504cd891ad623ea993a21a13ea1953314a31970a8a465a53d26647c5c51513d64428c348d1102504751892ed2b1150b4a52282628a99764f52b2d624aa19330a31112925044e51511528c3aa662825d94d4344cc6b23eb389485c4c2a52929350da252408494850da50c4087d3446149592d2220634acd14dc0fa28c9595334437a3e2a229a95a6624612b17c1d489674a6a325895e075194588731252749b845a1a47c498ab095a7a5784b8ee0fa6889f90214a519362221dca8827a4593a20c5d8af156156348d62962a218a94a5622a998918d652452d4308115c4fc8aa1a24aac85252509fa1a2248d4f456434a324384e8c510214b5dc2149d177102448d2286cd8cfa560a6a5648c8a9111a2cf868a4a1362746888147c1022b95e25647c8917f102bbaa62a61112246910226c4528c59c54d1f031a3e2f8449a2454b08a9aaa5ac4a44a51f2a234455a863161168f8bb10e2bc55a460b39a21169288a9e89e8da4dc14322d2329a8c9330d12729588c94d2465a481057a5608d15d9d0d62ec369332323b852857a561b5352c4b95142ce4f4a39765cc2ec285194dc494c50bb5444f4b39470f228d2b11528edf827d672561768c82752b1024945898a04ba7a959471f56f13713e13e4eb062469985a46f12e1c51f04091208c96252c468b51462bc5f1bc55a7e8f89f0ee0ab47c99943344314970d14f427d37027d4d4f45884b8be9588f8558b14fc5d8c51161dd25073095962524518ab2424f42ac690974dcd123e10e4589593e8a93612b03e8c512e9593a4f84e9251242746d0e618a1534ad3d0bb25624d151475448b266146274908b147c49454d1f2aca50870aa962314889211428a8a392150ca889285d8d121d3d0774dc15a21cb14649982944ac8c9150b21c4b109e33e4e8464b12b4308588a30f2449163445da3e28e18a2a65d8a347c9e85188d4ac1761a51f1534942248d62428d770a346417c0da45a7e5ccb394308b4ac9e8430a216947ca5057a3e4488fa2a2663b88c8a54941b4579a2588de1531149e8688ad2c447c5ea2a559729d88f88f828c5f26649a7e0a324c97048a4a5282f51905c92e12e9987d274a68a194a2969590e09d2768c8bba9649415352c8708f95117c9b9469f92b038a3e5298a14d2ee464872d25d84e51f139172c28a18ab13a5ac2c840a524ed192a62f9730fa23e92831694a3e504aa8ab232569374fc26c9f0b918a95818a8f86b2e627caa9374fc3ea9a2323b88f9a20b915a2664ea324acb493514a3696214623e58a2a4851d))
(k 10 22 0x232bb82753f28a6892114e1bc2ec458872564dc53aa213f17a13a44a6629c1a2af97605112b43425c53ade16f0a48f28aaf8a28692325dd373149f0a502949aaee0a62c2a2a6eaf89d92e4f85093b27e5c54d4f44cc5a43150d0dfa9a4ecb48bd2329b93e276b39775ac4946286293715a5285692e1372ec256484bb27e628a688caee9984586293e454455371a253a768e82be90a6e26e95829d2b514c5827d392225656f052a8229695a1a2be102102439a21029089f0a714a2745183189d27cad05390e4849b87b1ac24227c2e4d16242741f4d11422e4810cd8f63597610e5e825c5bc8714e9f84f05726e458408591194845bcbd27c1628ca8a17248426eb7843aae5149f0872f52b315510970d121c0688fa4e8a114a5693e13a5dc5782b92e3585c8a54844dc458ad10e2849fa1a09d3442748b12e3a84e92112e4482be9092b4dc3582b90e2de1acac94126e21d0d3140ea9b868aee43472c6b2ec28a3189b8ad27c358625452b28693510d1874dd2109114f21cd112e53a7a0c63441654fc959214dc4795e65c4e468aee29c11e4f92129425c12e594328a74fc6b11e172c490e2c6514b896f2b286a2a9181472aca32761ec2ac2a29d962162a5824d492964fd5314b1acd113744c95a3a4841465589b94709ba7a08e588630971bc518a74ec899a21532768e92616727a9da562962d2a38a71892a69b9132aa9088e82e42a6b49372952109727449826e3d8792944e88d23a28c8997a29d3b25626c8b4445150d23c5e91314a2ac5185f13713a5786890229c19c4b91617a19c5587e15e2781ac5185197a4b87f0ce29c4b0ae11d22268aa608985e94d1569b8f655c53a7e22c65d532528689e8b14ac15c28a57828ab893555c8b25663cd12a62961224ad3d11d5654708b11e33853a7e2b244d0d0bba8a5648c8d123a4ec9aa6e26e19cbd18c2962f51d21a2c49e92691a3e0a711509ba5248c26ca7294b393e0c555d134ac5c89ba3a256a486f1131ec4989595651c314475252561ccb39190a32e41dc9ba265e88f8ab8898abae250cae91f5449594714e505231120b948d1111d26c2e455d135a42565cab668834e5395744c948934350f))
(br 94
(br 139
(k 10 25 0x1761761763489f28244ca502b97731413e3150d13f28a4e9221cc0bf1eca147c314898898794341471ed1f13e4ac5d91309ca265e44dd3b314a129511088a7243c4891325666888a5218a4cc13e49929334518a5ad20972753b05d84898a89a2217716699902226ac89491f24a1543a82b98a2ec3149994725247c910a11c44cc815151923a15a1465fc9d83daee1dc204b30e65a421c3996529a5a4a38da8c91507314d10f23aa69264ac4f8a315c9f8b314750c919334642255308912428c509292ac40821455a8a4cc2b94d554cd044a4a4652108127210227e2cc732468c8c508147d13044d451132451915155462a2258827e99a3249421c11d2564b90e27c9d44c3482cd3747c47c3983d88c87b23e8e85596648c9d1124881421d42849708d2248e92623a5a828a9c89125cb31468f89984b9568c9132560a11cc1e419c931461d45095627c1dc5589f4dcb1099aaa4e50d3341cc1ac1a54d1121663992323e899692ec2920ea2c4a488f9129d85f10e276c588796549428d77149474cd13a435153440f64eca2913294aa86b12245415c8f847c95256339132cc20c12a41919564bb9132fc2343791101bd212b415d391062451f09095a9492e21c4545150d11d44c2cd190791514ccac8565332c2145454a14e412d191224384b90d22a3d84d513256554a9a220d14ac99a8e14246415d2b2ee2324ad1d21a9482588e88890644c1382c8d22b89147c9d03c94a0d61ec951594541cc4893b4944394525643cab1250da4ac49547024a8f82fa8a544949164888e8afa46232444998da20443826691a32232568d1214a312a378272444949331bc3b9222144691223e19c8990f0b23d843d4d13a2b8116378874948e9110a33441163791147c0ce45a6e1164747b45419c4649102708523e2346f47462d0f09550c22d3724a2664752b07b1dc19c5702c8de8996610a12347c911462764ac47c9114233847c734dc1cc470a313c2540de1ec671122858f46423a1b51f08c2345706e0ce4ac8a90e23a0d63982b90e0ce56a4a0532443c88114221c23491a562568a82662a9222663d88708a8c88909128c5f2acb1139119444948950970f60ce21c8784b2569d83394b15ca111128a528454b1474494464974840f206f60d192441bca512e10e2c84b56402cae62e65086b25c44a72464908b112289825838a3a2449d0b29535643484b9424748306f11911d1ec9292b4ec13a3d8be048a323d90f2565889087e23a4ac528ae1594848e8960574743da2659850847c91594464949214744ec4cc8754c44c8e90f26e47d7706f0b20aa90f23a1e51917c958b30ee144912c40f4474948b233e418949194ac60d0f15ca3314b9)
(k 9 20 0x1662b5132521ac8788991928e10e9f93a4aca982324ba264c41fc1bc970b315a18c95a3211911c9d1312329b83d8ce8f89fa2a15a1dd2113121d230a992b09e232669352b28f95605aa7244c0f65754713e2ad192422663b90f05f4a49104dc6748cab85713b51c0ce4ec8792b07744c8b1bc44c139574a992b51d1f2425f88f86f28c0ae23e33a8e25451d2b07f2324ad372acb904c4ab2722cca99290ab1464dcb924a8f91313e66848d512664ec8a90e5882e48aa6212a0630472c4339729186912616239825c7f13a24c358b12ad1f011a1a47f0d648cab09f95628c9313712658a3e66824c4881fc232ac2f8690e619a9d8328b12e51f1768c84d47f12a124349192469588707711548c48c9713e1151769190e09748d370b9266afa2668811d2313e57c13e2464ec7b314970a10a51e45891d1a2153137276bb9222726689d84eccd22c9f8339426689b92255468aa6a389d8b126654d1d24c4dd130910794642c8d123a5c85285f11a23c4e85286724c6309112e12e29493226378468a526e4742b84ec671223687b27e2248a97229428d1d51c15c4748c92b51c11551c7f06724d3b036a8e46424d3b0ea244b1334244454258670d65c92e5589582395d2a64ad1d09108a194aa89ba2a11e628ae8d12569d9721421462acb925c244a88688ea26e5a895a2a6685c88a99a2f81ed3f162334ae86f44c4aca384b85faee0dc5d8890ce3d83da6e18a8e94a91a3e04f93a9982e5332c4770335331122ec08f2847f1762243989d454d10ab0669512b63145da769ba562764981722c45719a14a23a760b14ec668ce2ba5255b2ce4ad1f022d475752343c48c5d8b12ce15f13a2c49f17e2ed3321d11))
(k 10 28 0x8991a0d128e4ed3916613708b13e9295a26cb0a862045789b8ee9497313952caa95327631a286b894709b9a25c4b58b28468928f26895516a9184faba0ea4aa722be2ca9ca96252a093b4f51703ca4613f4e55926e4d51312556c2b2a18ab90f26e919472522729f95325aa896221e62850c2ba8b859a6a948949122d2cc89d89d9414dd8909f44c9e9620893442c535544ac845c276688c5a8627c34585146928b30af4fc19a9292354c4a962276898505674d41e53d11a9c94945416726e3c8af0a192630a0b2b895d15c8b1712cd1711724626c8108ba4a52c91a6a52813b4d459c9da8eb48a89155649688aa4a2e29c8565154fc4dcb313548c135144a3ae21473455f43c21e9aa522ce51c9baa6588898872953121a0a398a4f40772826c44b59945cb498a10ea8845d3d1173142c8ad0e25454322a4f89e887902358a2a620470e613d45c772442b87f2cc1d41224fc6b0fe51c21eac88bae2505254f49889ea8a28e4c49f2b65448a91608b8eab88ac93f262ca8a38ba117272b8b1213ebe84f87f5049513912513d45c5453727222ea0a8614345c575375ec6548b8b227a1ad3f08b2cc505310ad08ba86929391474c427698a2a10259ae2688a1892b165c462c569471029f89b9171666290f4a4b1292434a6a32115252558b304ed1f23a4cc9e847d3715447c4509c91d15e8f8ea0ab23a8fa620ea8c82ed3b23e28a91a2605389195e3a91d09d2e449a3e1142768f9314d48caaa09347c4e89da7248c8e84489d2e499a2a0750ce47491a8e4dd2b0a3a7648c9b8a72ce4ad0f34426e0ea3f88ca266e86f10f2ac338a72cc116a3827617c9b0ce2724cc5c84e49d1369d95e8f90f3442661335153911f4d4d12a2244aaa262ba13947c28a9ca260aa3c9a24d49482ed132e44d49121e9e808948cd12bcb996b26623e274b483e8dd4dd3b2522e4aca2a2ca1ba28a4e46e95e28a898933445ca3227a22a9d80f5151152e45586926a3ea568b82c8b322656c9890f294b108989d4f48a84d44ed3113d0b21fd2d2a24642bc9fa52588b308c8e20fe464968894f459858aa228e559292741392fe4a4165372c53b454dd09a83ea8a89a6607d4542cd134ac28a3e93148c021a6e2324996f1466e8ab4ec4f52b23a24491a1e4f88a8408a1147040a3e19c5651345c44c8fa562269888989622e266275132ec28e9da1e688578c64742762bc8ea3e4e46eaa608f9562265791d1ba3a84b30a18d3f14721e44c4e4dd0874744c4772a64a55d01d447d394ec23eb4a622568991d34494a6a25647c94881484b114a2445c90d1665a82be899152524c44ed3313b47415c99a56252a389324601fc3506724d153442f8a5147484464b347c22a2cc498631168f87325227ca70b3a624f494868a3e4642cc5349f4ac4982ba5594e91a1e21c4a45a87303e82c91a24d1f22627cd105351514ab6929226958910558f24ec15d130ab464465452529e89e821d2b5b4ac8b6aca2444f545095a6a899192e4878a393d276464899ba8b9626682528b91d08b44c8c8dd11747c3996212202b88b1229ba2e22e9482283f88b15c43a5622622e44d2b2e439962c280ee01f1851162ba2e4fa6e22e28e3787b10e1dcb908b28ab382e52b54c2764fa7e1ccb11b4b884fc9f5240f644c4f9231721ba47c47d3745cad9621623ba4210f09da1e14e9f88ca464f91f1261414ac488acac20d28995528a374284285130cc9221ec6e9362d44dcaf0915651909122651c5149b93e13e2452b14a232878931ba09b2451f11f2323341753b15548c6e92b1658545c1391a4a2a2e375530a5a2e44c9189f23a22626d370ee10e958dd484b120407b0ee2323387f08a4a43a83b88ca2e3192226e47c2f94a29c1fc2051311315c44ca727cb12cc2950d31511)))
(k 0 0 0x0)))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 hr hb hs h3 h16
  have h1 : 106 ≤ p := hlo
  have h2 : p ≤ 106 := hhi
  have hc : p = 105 + 1 := by omega
  subst hc
  exact one_case (by decide) closed105 (fact_or (redAt hr) (redAt w5)) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3.result
